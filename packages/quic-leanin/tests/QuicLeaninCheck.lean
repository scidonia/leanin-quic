import QuicLeaninCheck.Check
import QuicLeaninCheck.Crypto
import QuicLeaninCheck.Handshake
import QuicLeaninCheck.Loopback
import QuicLeaninCheck.Contracts.Slice1

/-!
# `quic-leanin-check`

The runnable check executable for the LeanIn carrier package. `main` runs the deterministic fake
seam checks and the loopback UDP handshake exchange over pinned LeanIn clients, and exits 0 only
when every case passes.
-/

open QuicLeaninCheck

def main (_args : List String) : IO UInt32 := do
  let loopback ← runLoopbackCheck
  let slice1 ← slice1ContractGroups
  let ok ← runGroups (cryptoGroups ++ handshakeGroups ++ [loopback] ++ slice1)
  pure (if ok then 0 else 1)
