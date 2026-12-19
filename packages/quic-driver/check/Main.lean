import QuicDriverCheck
import QuicDriverCheck.Contracts

/-!
# `quic-driver-check`

The runnable check executable for `packages/quic-driver`.

* A bare invocation spawns the package credential runner `tests/driver-check.sh`, resolved by
  walking up from the executable path to the package root, and propagates its output and exit
  status. The runner generates temporary credentials and invokes this executable with
  `--group <name>` for every registered group.
* `--list-groups` prints the name of every registered group.
* `--group <name>` runs only the named group from the registry.
-/

open QuicDriverCheck

/-- Walk up from a directory until the package root (`lakefile.lean`) is found. -/
private partial def searchPackageRoot (dir : System.FilePath) :
    IO (Option System.FilePath) := do
  if ← (dir / "lakefile.lean").pathExists then
    pure (some dir)
  else
    match dir.parent with
    | some parent => searchPackageRoot parent
    | none => pure none

/-- Resolve the package root by walking up from the executable path. -/
private def findPackageRoot : IO (Option System.FilePath) := do
  match (← IO.appPath).parent with
  | none => pure none
  | some start => searchPackageRoot start

def main (args : List String) : IO UInt32 := do
  let allGroups := Contracts.groups
  match args with
  | [] =>
      match ← findPackageRoot with
      | none =>
          IO.eprintln "quic-driver-check: package root (lakefile.lean) not found"
          pure 2
      | some root =>
          let script := root / "tests" / "driver-check.sh"
          if !(← script.pathExists) then
            IO.eprintln s!"quic-driver-check: {script} is missing"
            pure 2
          else
            let child ← IO.Process.spawn
              { cmd := "bash", args := #[script.toString], cwd := some root }
            child.wait
  | ["--list-groups"] =>
      for group in allGroups do
        IO.println group.name
      pure 0
  | ["--group", name] =>
      match allGroups.find? (fun group => group.name == name) with
      | some group =>
          let ok ← runGroups [group]
          pure (if ok then 0 else 1)
      | none =>
          IO.eprintln s!"quic-driver-check: unknown group: {name}"
          pure 2
  | _ =>
      IO.eprintln "usage: quic-driver-check [--list-groups | --group <name>]"
      pure 2
