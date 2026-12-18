import QuicCheck.Check
import QuicCheck.Vectors
import QuicCheck.Contracts

/-!
# `quic-check`

The single runnable check executable for the QUIC core. `main` runs every registered check group
and exits with status 0 only when all cases pass. Additional contract groups can be wired in by
importing their module and appending them to the list passed to `runGroups`.
-/

open QuicCheck

def main (_args : List String) : IO UInt32 := do
  let ok ← runGroups (Vectors.groups ++ Contracts.groups)
  pure (if ok then 0 else 1)
