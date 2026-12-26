import Lean.Data.Json
import LeaninQuicCheck.Check

/-!
# C1 package build/pin and pure-core boundary contracts

The `leanin-quic-check` executable reads the repository's package wiring files and pure `Quic/`
source tree from the filesystem and asserts the delivered package pin and pure-core boundary.
The repository root is resolved by walking up from the current directory to the first directory
containing root `lakefile.lean`, `Quic/`, and `packages/leanin-quic/lakefile.lean`.
-/

namespace LeaninQuicCheck

private def trimText (text : String) : String :=
  text.trimAscii.copy

private def trimmedLinesOf (text : String) : List String :=
  (text.splitOn "\n").map trimText

private def hasExactLine (text : String) (expected : String) : Bool :=
  (trimmedLinesOf text).any fun line => line == expected

private def containsToken (text : String) (token : String) : Bool :=
  text.contains token

private inductive ScanState where
  | code
  | lineComment
  | blockComment
  | stringLit

/-- Replace Lean line comments, nested block comments (including doc comments), and the
contents of double-quoted string literals with spaces, preserving line breaks. -/
private def stripCommentsAndStrings (text : String) : String :=
  let rec go (chars : List Char) (state : ScanState) (depth : Nat) (escaped : Bool)
      (acc : String) : String :=
    match state with
    | .code =>
        match chars with
        | '-' :: '-' :: rest =>
            go rest .lineComment 0 false (acc.push ' ')
        | '/' :: '-' :: rest =>
            go rest .blockComment 1 false (acc.push ' ')
        | '"' :: rest =>
            go rest .stringLit 0 false (acc.push ' ')
        | c :: rest =>
            go rest .code 0 false (acc.push c)
        | [] => acc
    | .lineComment =>
        match chars with
        | '\n' :: rest =>
            go rest .code 0 false (acc.push '\n')
        | _ :: rest =>
            go rest .lineComment 0 false (acc.push ' ')
        | [] => acc
    | .blockComment =>
        match chars with
        | '/' :: '-' :: rest =>
            go rest .blockComment (depth + 1) false (acc.push ' ')
        | '-' :: '/' :: rest =>
            if depth <= 1 then
              go rest .code 0 false (acc.push ' ')
            else
              go rest .blockComment (depth - 1) false (acc.push ' ')
        | '\n' :: rest =>
            go rest .blockComment depth false (acc.push '\n')
        | _ :: rest =>
            go rest .blockComment depth false (acc.push ' ')
        | [] => acc
    | .stringLit =>
        match chars with
        | c :: rest =>
            if escaped then
              go rest .stringLit 0 false (acc.push (if c == '\n' then '\n' else ' '))
            else if c == '\\' then
              go rest .stringLit 0 true (acc.push ' ')
            else if c == '"' then
              go rest .code 0 false (acc.push ' ')
            else
              go rest .stringLit 0 false (acc.push (if c == '\n' then '\n' else ' '))
        | [] => acc
  go text.toList .code 0 false ""

private def importModulesOf (text : String) : List String :=
  (trimmedLinesOf text).filterMap fun line =>
    if line.startsWith "import " then
      some (trimText ((line.drop 7).copy))
    else
      none

private def moduleRootOf (moduleName : String) : String :=
  match moduleName.splitOn "." with
  | root :: _ => root
  | [] => ""

private def importsQuicOrLeanIn (text : String) : Bool :=
  (importModulesOf text).any fun moduleName =>
    let root := moduleRootOf moduleName
    root == "Quic" || root == "LeanIn"

private def hasTopLevelModuleHeader (text : String) : Bool :=
  (trimmedLinesOf text).any fun line => line == "module"

private def hasLeaninRequirement (lakefile : String) : Bool :=
  (trimmedLinesOf lakefile).any fun line => line.startsWith "require leanin"

private def hasTopLevelDef (text : String) (name : String) : Bool :=
  (trimmedLinesOf text).any fun line =>
    line == s!"def {name}" || line.startsWith s!"def {name} "

private def quotedFields (line : String) : List String :=
  line.splitOn "\""

private def requireLine? (lakefile : String) (packageName : String) : Option String :=
  (trimmedLinesOf lakefile).find? fun line =>
    line.startsWith s!"require {packageName} from "

private def quicRequirePath? (lakefile : String) : Option String :=
  match requireLine? lakefile "quic" with
  | some line =>
      match quotedFields line with
      | _ :: path :: _ => some path
      | _ => none
  | none => none

private def leaninRequireTag? (lakefile : String) : Option String :=
  match requireLine? lakefile "leanin" with
  | some line =>
      match quotedFields line with
      | _ :: _ :: _ :: tag :: _ => some tag
      | _ => none
  | none => none

private def hasLeaninCoreRequirement (lakefile : String) : Bool :=
  (trimmedLinesOf lakefile).any fun line =>
    line.startsWith "require «leanin-core»" || line.startsWith "require leanin-core"

private def isCrossPackageCachePath (dir : String) : Bool :=
  dir.startsWith "../" || dir.contains "/../" ||
    (dir.contains ".lake/packages/" && !dir.startsWith ".lake/packages/leanin/leanin-core")

private def jsonString? (json : Lean.Json) (key : String) : Option String :=
  match Lean.Json.getObjVal? json key with
  | .error _ => none
  | .ok value =>
      match Lean.Json.getStr? value with
      | .error _ => none
      | .ok text => some text

private def jsonBool? (json : Lean.Json) (key : String) : Option Bool :=
  match Lean.Json.getObjVal? json key with
  | .error _ => none
  | .ok value =>
      match Lean.Json.getBool? value with
      | .error _ => none
      | .ok flag => some flag

private def jsonNullField? (json : Lean.Json) (key : String) : Bool :=
  match Lean.Json.getObjVal? json key with
  | .error _ => false
  | .ok value =>
      match value with
      | .null => true
      | _ => false

private def parseManifestPackages (text : String) : Option (Array Lean.Json) :=
  match Lean.Json.parse text with
  | .error _ => none
  | .ok json =>
      match Lean.Json.getObjVal? json "packages" with
      | .error _ => none
      | .ok packagesJson =>
          match Lean.Json.getArr? packagesJson with
          | .error _ => none
          | .ok packages => some packages

private def parseManifestTopName (text : String) : Option String :=
  match Lean.Json.parse text with
  | .error _ => none
  | .ok json => jsonString? json "name"

private def hasRootMarkers (dir : System.FilePath) : IO Bool := do
  let rootLakefile ← System.FilePath.pathExists (dir / "lakefile.lean")
  let quicDir ← System.FilePath.isDir (dir / "Quic")
  let pkgLakefile ← System.FilePath.pathExists
    (dir / "packages" / "leanin-quic" / "lakefile.lean")
  pure (rootLakefile && quicDir && pkgLakefile)

private def findRepoRootAux (dir : System.FilePath) : Nat → IO (Option System.FilePath)
  | 0 => pure none
  | fuel + 1 => do
      if ← hasRootMarkers dir then
        pure (some dir)
      else
        match dir.parent with
        | none => pure none
        | some parent => findRepoRootAux parent fuel

private def findRepoRoot : IO (Option System.FilePath) := do
  let cwd ← IO.currentDir
  findRepoRootAux cwd 128

private def readText? (path : System.FilePath) : IO (Option String) := do
  try
    let content ← IO.FS.readFile path
    pure (some content)
  catch _ =>
    pure none

private def leanFilesUnder (dir : System.FilePath) : IO (List System.FilePath) := do
  if !(← System.FilePath.isDir dir) then
    pure []
  else do
    let entries ← System.FilePath.walkDir dir
    let mut files : List System.FilePath := []
    for path in entries do
      if path.toString.endsWith ".lean" then
        if !(← System.FilePath.isDir path) then
          files := files ++ [path]
    pure (files.mergeSort fun a b => a.toString ≤ b.toString)

private def forbiddenTokens : List String :=
  [ "LeanIn", "Std.Async", "Std.Net", "Socket", "PinnedClient", "Clock"
  , "@[extern", "@[implemented_by", "unsafe", "IO." ]

private def forbiddenHits (text : String) : List String :=
  forbiddenTokens.filter fun token => containsToken text token

/-- Build the C1 package-pin and pure-core-boundary contract groups. -/
def packageBoundaryContractGroups : IO (List CheckGroup) := do
  let cwd ← IO.currentDir
  let root? ← findRepoRoot
  match root? with
  | none =>
      let detail :=
        s!"repository root not found walking up from {cwd}: expected root lakefile.lean, Quic/, and packages/leanin-quic/lakefile.lean"
      let failCase : CheckCase :=
        { label := "locate repository root"
          passed := false
          detail := detail }
      pure
        [ { name := "c1-package-pin", cases := [failCase] },
          { name := "c1-pure-core-boundary", cases := [failCase] } ]
  | some root => do
      let rootMarkersOk ← hasRootMarkers root
      let pkgDir := root / "packages" / "leanin-quic"
      let pkgLakefilePath := pkgDir / "lakefile.lean"
      let manifestPath := pkgDir / "lake-manifest.json"
      let pkgToolchainPath := pkgDir / "lean-toolchain"
      let rootLakefilePath := root / "lakefile.lean"
      let rootToolchainPath := root / "lean-toolchain"

      let pkgLakefile := (← readText? pkgLakefilePath).getD ""
      let manifestText := (← readText? manifestPath).getD ""
      let rootLakefile := (← readText? rootLakefilePath).getD ""
      let pkgTool? := (← readText? pkgToolchainPath).map trimText
      let rootTool? := (← readText? rootToolchainPath).map trimText

      let manifestPackages? := parseManifestPackages manifestText
      let manifestTopName? := parseManifestTopName manifestText
      let leaninEntries : List Lean.Json :=
        match manifestPackages? with
        | some packages =>
            packages.toList.filter fun entry => jsonString? entry "name" == some "leanin"
        | none => []
      let leaninEntry? : Option Lean.Json :=
        match leaninEntries with
        | [entry] => some entry
        | _ => none
      let quicEntries : List Lean.Json :=
        match manifestPackages? with
        | some packages =>
            packages.toList.filter fun entry => jsonString? entry "name" == some "quic"
        | none => []
      let quicEntry? : Option Lean.Json :=
        match quicEntries with
        | entry :: _ => some entry
        | [] => none
      let coreEntries : List Lean.Json :=
        match manifestPackages? with
        | some packages =>
            packages.toList.filter fun entry =>
              jsonString? entry "name" == some "«leanin-core»"
        | none => []
      let coreEntry? : Option Lean.Json :=
        match coreEntries with
        | [entry] => some entry
        | _ => none

      let leaninTag? := leaninRequireTag? pkgLakefile
      let leaninRev? := leaninEntry?.bind fun entry => jsonString? entry "rev"
      let leaninInputRev? := leaninEntry?.bind fun entry => jsonString? entry "inputRev"
      let leaninUrl? := leaninEntry?.bind fun entry => jsonString? entry "url"
      let leaninSubDirNull :=
        match leaninEntry? with
        | some entry => jsonNullField? entry "subDir"
        | none => false
      let coreType? := coreEntry?.bind fun entry => jsonString? entry "type"
      let coreInherited? := coreEntry?.bind fun entry => jsonBool? entry "inherited"
      let coreDir? := coreEntry?.bind fun entry => jsonString? entry "dir"
      let coreCopy? := coreEntry?.bind fun entry => jsonBool? entry "copy"
      let coreConfigFile? := coreEntry?.bind fun entry => jsonString? entry "configFile"
      let coreDirText := coreDir?.getD ""
      let quicLakefilePath? := quicRequirePath? pkgLakefile
      let quicManifestDir? := quicEntry?.bind fun entry => jsonString? entry "dir"

      let pkgSourceRoot := pkgDir / "LeaninQuic.lean"
      let pkgSubmodules ← leanFilesUnder (pkgDir / "LeaninQuic")
      let pkgTests ← leanFilesUnder (pkgDir / "tests")
      let pkgPaths := pkgSourceRoot :: (pkgSubmodules ++ pkgTests)
      let mut pkgTexts : List (System.FilePath × String) := []
      for path in pkgPaths do
        let content := (← readText? path).getD ""
        pkgTexts := pkgTexts ++ [(path, content)]
      let pkgImportingTexts : List String :=
        (pkgTexts.filter fun (_, text) => importsQuicOrLeanIn text).map fun pair => pair.2
      let pkgHasImport := pkgImportingTexts.length > 0
      let pkgHasModuleHeader := pkgImportingTexts.any hasTopLevelModuleHeader
      let moduleHeaderControl := "module\n\nimport LeanIn.Net.Udp\n"
      let moduleHeaderlessControl := "import LeanIn.Net.Udp\n"
      let moduleHeaderDetectorPositive := hasTopLevelModuleHeader moduleHeaderControl
      let moduleHeaderDetectorNegative := !hasTopLevelModuleHeader moduleHeaderlessControl

      let rootDeclaresQuicLib :=
        (trimmedLinesOf rootLakefile).any fun line =>
          line == "lean_lib Quic" || line.startsWith "lean_lib Quic "
      let pkgDeclaresLib (name : String) : Bool :=
        (trimmedLinesOf pkgLakefile).any fun line =>
          line == s!"lean_lib {name}" || line.startsWith s!"lean_lib {name} "
      let rootHasNoLeaninRequirement := !hasLeaninRequirement rootLakefile
      let leaninRequirementControl :=
        "lean_lib Quic\nrequire leanin from git \"https://github.com/scidonia/leanin.git\" @ \"v0.34.1\"\n"
      let leaninRequirementDetectorPositive := hasLeaninRequirement leaninRequirementControl
      let coreRequirementControl :=
        "require «leanin-core» from git \"https://github.com/scidonia/leanin.git\" / \"leanin-core\"\n"
      let coreRequirementDetectorPositive := hasLeaninCoreRequirement coreRequirementControl
      let toolchainOk :=
        pkgTool? == some "leanprover/lean4:v4.35.0" && pkgTool? == rootTool?

      let packageCases : List CheckCase :=
        [ checkBool "locates repository root with root lakefile.lean, Quic/, and packages/leanin-quic/lakefile.lean"
            rootMarkersOk,
          checkBool "package lakefile declares package «leanin-quic»"
            (hasExactLine pkgLakefile "package «leanin-quic» where"),
          checkBool "package lakefile declares lean_lib LeaninQuic"
            (pkgDeclaresLib "LeaninQuic"),
          checkBool "package lakefile declares lean_lib LeaninQuicCheckSupport"
            (pkgDeclaresLib "LeaninQuicCheckSupport"),
          checkBool "package lakefile sets precompileImports := true"
            (hasExactLine pkgLakefile "precompileImports := true"),
          checkBool "package lakefile sets fixedToolchain := true"
            (hasExactLine pkgLakefile "fixedToolchain := true"),
          checkBool "package lakefile requires quic from ../.."
            (hasExactLine pkgLakefile "require quic from \"../..\""),
          checkBool "package lakefile requires leanin from git at v0.34.1"
            (hasExactLine pkgLakefile
              "require leanin from git \"https://github.com/scidonia/leanin.git\" @ \"v0.34.1\""),
          checkBool "package lakefile does not explicitly require «leanin-core», and the core-require detector flags a require control while the current lakefile is negative"
            (!hasLeaninCoreRequirement pkgLakefile && coreRequirementDetectorPositive),
          checkBool "package lakefile declares lean_exe «leanin-quic-check»"
            ((trimmedLinesOf pkgLakefile).any fun line =>
              line.startsWith "lean_exe «leanin-quic-check»"),
          checkBool "lake-manifest.json parses and contains exactly one leanin package entry"
            (manifestPackages?.isSome && leaninEntries.length == 1),
          checkEq "lake-manifest.json top-level name is «leanin-quic»"
            (some "«leanin-quic»") manifestTopName?,
          checkEq "leanin manifest rev equals pinned revision"
            (some "8fd028ee28d00368e40c2fcfad1c31258f4ef099") leaninRev?,
          checkEq "leanin manifest inputRev equals lakefile required tag"
            leaninTag? leaninInputRev?,
          checkEq "leanin manifest URL equals pinned repository"
            (some "https://github.com/scidonia/leanin.git") leaninUrl?,
          checkBool "leanin manifest subDir is null"
            leaninSubDirNull,
          checkBool "lake-manifest.json contains exactly one «leanin-core» path entry"
            (manifestPackages?.isSome && coreEntries.length == 1 && coreType? == some "path"),
          checkBool "carrier «leanin-core» entry is inherited path .lake/packages/leanin/leanin-core with copy false, configFile lakefile.lean, and no cross-package cache path"
            (coreInherited? == some true && coreCopy? == some false &&
              coreConfigFile? == some "lakefile.lean" &&
              coreDir? == some ".lake/packages/leanin/leanin-core" &&
              !isCrossPackageCachePath coreDirText),
          checkEq "quic manifest dir equals lakefile require path"
            quicLakefilePath? quicManifestDir?,
          checkBool "package lean-toolchain matches v4.35.0 and root lean-toolchain"
            toolchainOk,
          checkBool "package Lean sources include a file importing Quic or LeanIn"
            pkgHasImport,
          checkBool "no package Lean source importing Quic or LeanIn has a top-level module header, and the module-header detector flags a module control and accepts a headerless control"
            (!pkgHasModuleHeader && moduleHeaderDetectorPositive && moduleHeaderDetectorNegative),
          checkBool "root lakefile declares lean_lib Quic and has no require leanin, and the require-leanin detector flags a require control while the current root is negative"
            (rootDeclaresQuicLib && rootHasNoLeaninRequirement && leaninRequirementDetectorPositive) ]

      let quicLeanPath := root / "Quic.lean"
      let quicSubFiles ← leanFilesUnder (root / "Quic")
      let quicLeanExists ← System.FilePath.pathExists quicLeanPath
      let purePaths :=
        (if quicLeanExists then [quicLeanPath] else []) ++ quicSubFiles
      let mut pureTexts : List (System.FilePath × String) := []
      for path in purePaths do
        let content := (← readText? path).getD ""
        pureTexts := pureTexts ++ [(path, content)]
      let stepPath := root / "Quic" / "Connection" / "Engine" / "Step.lean"
      let purePathStrings := purePaths.map fun path => path.toString
      let pureIncludesQuicLean := purePathStrings.contains quicLeanPath.toString
      let pureIncludesStep := purePathStrings.contains stepPath.toString
      let pureCodeTexts : List (System.FilePath × String) :=
        pureTexts.map fun (path, text) => (path, stripCommentsAndStrings text)
      let allImportsQuic :=
        pureCodeTexts.all fun (_, code) =>
          (importModulesOf code).all fun moduleName => moduleRootOf moduleName == "Quic"
      let positiveControl := String.intercalate "\n" forbiddenTokens
      let positiveHits := forbiddenHits (stripCommentsAndStrings positiveControl)
      let commentOnlyControl :=
        "-- import LeanIn.Net.Udp\n" ++
        "/-- pure core imports no `LeanIn` and no `Std.Async`, opens no Socket -/\n" ++
        "\"PinnedClient Clock IO. unsafe\""
      let commentOnlyCode := stripCommentsAndStrings commentOnlyControl
      let commentOnlyHits := forbiddenHits commentOnlyCode
      let commentOnlyImports := importModulesOf commentOnlyCode
      let forbiddenImportControl := stripCommentsAndStrings
        "import Quic.Error\nimport LeanIn.Net.Udp\nimport Std.Async"
      let forbiddenImportModules := importModulesOf forbiddenImportControl
      let forbiddenImportFlagged :=
        forbiddenImportModules.any fun moduleName => moduleRootOf moduleName != "Quic"
      let forbiddenImportHits := forbiddenHits forbiddenImportControl
      let benignHits := forbiddenHits (stripCommentsAndStrings "import Quic.Error")
      let detectorControlOk :=
        (forbiddenTokens.all fun token => positiveHits.contains token) &&
        commentOnlyHits.isEmpty && commentOnlyImports.isEmpty &&
        forbiddenImportFlagged &&
        forbiddenImportHits.contains "LeanIn" && forbiddenImportHits.contains "Std.Async" &&
        benignHits.isEmpty
      let forbiddenFindings : List (String × String) :=
        pureCodeTexts.flatMap fun (path, code) =>
          (forbiddenHits code).map fun token => (path.toString, token)
      let forbiddenCase : CheckCase :=
        { label := "pure core code (comments and strings stripped) contains no forbidden carrier, async, socket, clock, or FFI token"
          passed := forbiddenFindings.isEmpty
          detail :=
            match forbiddenFindings with
            | [] => ""
            | (path, token) :: _ =>
                s!"first offending path {path} contains forbidden token {token}" }
      let stepText :=
        match pureTexts.find? (fun (path, _) => path.toString == stepPath.toString) with
        | some (_, text) => text
        | none => ""
      let stepDefsOk :=
        hasTopLevelDef stepText "create" && hasTopLevelDef stepText "step"
      let pureCases : List CheckCase :=
        [ checkBool "pure core scan finds Quic.lean and Quic/Connection/Engine/Step.lean"
            (purePaths.length > 0 && pureIncludesQuicLean && pureIncludesStep),
          checkBool "every pure-core code import module root is Quic"
            allImportsQuic,
          checkBool "forbidden-symbol detector reports every positive token, flags a real forbidden import, ignores comments and strings, and has no benign control hit"
            detectorControlOk,
          forbiddenCase,
          checkBool "scanned Quic/Connection/Engine/Step.lean contains def create and def step"
            stepDefsOk ]

      pure
        [ { name := "c1-package-pin", cases := packageCases },
          { name := "c1-pure-core-boundary", cases := pureCases } ]

end LeaninQuicCheck
