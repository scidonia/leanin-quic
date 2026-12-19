import Check
import Vectors
import Contracts

/-!
# `quic-tls-check`

The runnable check executable for `packages/quic-tls`.

* A bare invocation runs every registered vector and contract group and, when they all pass,
  runs the package peer runner `tests/peer-exchange.sh` resolved by walking up from the
  executable path to the package root, propagating its output and exit status.
* `--list-groups` prints the name of every registered pure, contract, and peer group.
* `--group <name>` runs only the named group from the combined registry.
-/

open QuicTlsCheck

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
  let allGroups := Vectors.groups ++ Contracts.groups ++ Contracts.peerGroups
  match args with
  | [] =>
      let ok ← runGroups (Vectors.groups ++ Contracts.groups)
      if !ok then
        pure 1
      else
        match ← findPackageRoot with
        | none =>
            IO.eprintln "quic-tls-check: package root (lakefile.lean) not found"
            pure 2
        | some root =>
            let script := root / "tests" / "peer-exchange.sh"
            if !(← script.pathExists) then
              IO.eprintln s!"quic-tls-check: {script} is missing"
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
          IO.eprintln s!"quic-tls-check: unknown group: {name}"
          pure 2
  | _ =>
      IO.eprintln "usage: quic-tls-check [--list-groups | --group <name>]"
      pure 2
