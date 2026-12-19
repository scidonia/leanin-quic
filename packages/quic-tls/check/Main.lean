import Check
import Vectors
import Contracts

/-!
# `quic-tls-check`

The runnable check executable for `packages/quic-tls`. `main` runs every registered vector
and contract group and exits with status 0 only when all cases pass. Additional contract groups
are wired in by importing their module from `Contracts.lean` and appending their cases to
`Contracts.groups` (or `Contracts.peerGroups`).
-/

open QuicTlsCheck

def main (_args : List String) : IO UInt32 := do
  let ok ← runGroups (Vectors.groups ++ Contracts.groups)
  pure (if ok then 0 else 1)
