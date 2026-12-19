import QuicLeaninCheck.Check
import QuicLeaninCheck.Crypto
import QuicLeaninCheck.Handshake
import QuicLeaninCheck.Loopback
import QuicLeaninCheck.Contracts.Slice1
import QuicLeaninCheck.ServerDemux
import QuicLeaninCheck.Contracts.Slice2
import QuicLeaninCheck.Streams
import QuicLeaninCheck.Contracts.Slice3
import QuicLeaninCheck.Lifecycle
import QuicLeaninCheck.Contracts.Slice4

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
  let serverDemux ← serverDemuxGroups
  let slice2 ← slice2ContractGroups
  let streams ← streamGroups
  let slice3 ← slice3ContractGroups
  let lifecycle ← lifecycleGroups
  let slice4 ← slice4ContractGroups
  let ok ← runGroups
    (cryptoGroups ++ handshakeGroups ++ [loopback] ++ slice1 ++ serverDemux ++ slice2 ++
      streams ++ slice3 ++ lifecycle ++ slice4)
  pure (if ok then 0 else 1)
