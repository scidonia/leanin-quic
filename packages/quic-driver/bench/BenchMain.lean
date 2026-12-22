import Bench.Stats
import Bench.Pure
import Bench.Live
import Bench.Scale
import Bench.Fairness

/-!
# `quic-driver-bench`

Measurement-only harness for the loopback connection driver. Runs five bounded legs selected by
`--legs=1,2,3,4,5`, with `--warmup=<n>`, `--iterations=<n>`, and `--sizes=<n,n,...>`. It prints
stable `BENCH` records and exits nonzero on a malformed option, missing credential, or failed
sanity invariant. It changes no production driver behavior.
-/

open Bench

private def usage : String :=
  "usage: quic-driver-bench [--legs=1,2,3,4,5,6] [--warmup=<n>] [--iterations=<n>] [--sizes=<n,n,...>] [--connections=<n>] [--fairness-contract=FAIR1]"

private def parsePositiveNat (name value : String) : Except String Nat :=
  match String.toNat? value with
  | some number =>
      if number == 0 then .error s!"{name} must be a positive integer, observed '{value}'"
      else .ok number
  | none => .error s!"{name} must be a non-negative integer, observed '{value}'"

private def parseNatList (name value : String) : Except String (List Nat) :=
  let parts := value.splitOn ","
  if parts.isEmpty then
    .error s!"{name} must be a comma-separated list of positive integers"
  else
    let rec go (remaining : List String) (acc : List Nat) : Except String (List Nat) :=
      match remaining with
      | [] => .ok acc.reverse
      | part :: rest =>
          match parsePositiveNat name part with
          | .ok number => go rest (number :: acc)
          | .error message => .error message
    go parts []

private partial def parseArgs (args : List String) (opts : Options) :
    Except String Options :=
  match args with
  | [] => .ok opts
  | arg :: rest =>
      if arg == "--help" || arg == "-h" then
        .error usage
      else if arg.startsWith "--legs=" then
        let value := (arg.drop 7).toString
        match parseNatList "--legs" value with
        | .error message => .error message
        | .ok legs =>
            match legs.find? (fun leg => !(leg >= 1 && leg <= 6)) with
            | some bad => .error s!"--legs names unsupported leg {bad}; choose 1..6"
            | none => parseArgs rest { opts with legs := legs }
      else if arg.startsWith "--connections=" then
        match parsePositiveNat "--connections" (arg.drop 14).toString with
        | .ok number => parseArgs rest { opts with connections := number }
        | .error message => .error message
      else if arg.startsWith "--warmup=" then
        match String.toNat? (arg.drop 9).toString with
        | some number => parseArgs rest { opts with warmup := number }
        | none => .error s!"--warmup must be a non-negative integer, observed '{arg}'"
      else if arg.startsWith "--iterations=" then
        match parsePositiveNat "--iterations" (arg.drop 13).toString with
        | .ok number => parseArgs rest { opts with iterations := number }
        | .error message => .error message
      else if arg.startsWith "--sizes=" then
        match parseNatList "--sizes" (arg.drop 8).toString with
        | .error message => .error message
        | .ok sizes =>
            match sizes.find? (fun size => size > 16384) with
            | some bad =>
                .error s!"--sizes value {bad} exceeds the stream send buffer bound 16384"
            | none => parseArgs rest { opts with sizes := sizes }
      else
        .error s!"unknown argument '{arg}'\n{usage}"

private def runPureScenario (name : String) (program : IOAsync Unit) : IO Unit := do
  match ← runBenchScenario name program with
  | .ok () => pure ()
  | .error message => throw (IO.userError message)

private def runAllLegs (opts : Options) : IO Unit := do
  IO.println
    s!"BENCH_CONFIG legs={opts.legs} warmup={opts.warmup} iterations={opts.iterations} sizes={opts.sizes}"
  (← IO.getStdout).flush
  -- Credentials are required by every live leg; check them before entering any runtime.
  let _ ← readCredentials
  let mut floor? : Option Stats := none
  for leg in [1, 2, 3, 4, 5, 6] do
    if opts.legs.contains leg then
      match leg with
      | 1 =>
          let floor ← runLeg1 opts
          floor? := some floor
      | 2 =>
          runPureScenario "leg2-pure" (Bench.leg2PureProgram opts)
          Bench.leg2LiveScenario opts
      | 3 =>
          Bench.leg3Scenario opts
      | 4 =>
          runPureScenario "leg4-pure" (Bench.leg4Program opts)
          Bench.leg4LiveScenario opts
      | 5 =>
          Bench.runLeg5 opts floor?
      | 6 =>
          Bench.leg6Scenario opts
      | _ => pure ()

private def fairnessContractArgs? (args : List String) : Option String :=
  args.find? (fun arg => arg.startsWith "--fairness-contract=")

def main (args : List String) : IO UInt32 := do
  match fairnessContractArgs? args with
  | some arg =>
      let value := (arg.drop 20).toString
      if value != "FAIR1" then
        IO.eprintln s!"quic-driver-bench: unsupported fairness contract '{value}'; choose FAIR1"
        pure 2
      else if args.any (fun other => other != arg) then
        IO.eprintln "quic-driver-bench: --fairness-contract cannot be combined with other arguments"
        pure 2
      else
        try
          fairnessContractScenario
          pure 0
        catch error =>
          IO.eprintln s!"quic-driver-bench: {error}"
          pure 1
  | none =>
      match parseArgs args ({ } : Options) with
      | .error message =>
          IO.eprintln s!"quic-driver-bench: {message}"
          pure 2
      | .ok opts =>
          try
            runAllLegs opts
            pure 0
          catch error =>
            IO.eprintln s!"quic-driver-bench: {error}"
            pure 1
