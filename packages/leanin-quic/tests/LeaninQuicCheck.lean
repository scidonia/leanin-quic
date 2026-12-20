import LeaninQuicCheck.Check
import LeaninQuicCheck.Crypto
import LeaninQuicCheck.Handshake
import LeaninQuicCheck.Loopback
import LeaninQuicCheck.Contracts.Slice1
import LeaninQuicCheck.ServerDemux
import LeaninQuicCheck.Contracts.Slice2
import LeaninQuicCheck.Streams
import LeaninQuicCheck.Contracts.Slice3
import LeaninQuicCheck.Lifecycle
import LeaninQuicCheck.Contracts.Slice4
import LeaninQuicCheck.Close
import LeaninQuicCheck.Contracts.Slice5
import LeaninQuicCheck.Errors
import LeaninQuicCheck.Contracts.Slice6
import LeaninQuicCheck.Contracts.Slice3Flush
import LeaninQuicCheck.Contracts.PackageBoundary
import LeaninQuicCheck.Contracts.LoopbackClient

/-!
# `leanin-quic-check`

The runnable check executable for the LeanIn carrier package. `main` runs the deterministic fake
seam checks and the loopback UDP handshake exchange over pinned LeanIn clients, and exits 0 only
when every case passes.
-/

open LeaninQuicCheck

def main (_args : List String) : IO UInt32 := do
  let loopback ← runLoopbackCheck
  let slice1 ← slice1ContractGroups
  let serverDemux ← serverDemuxGroups
  let slice2 ← slice2ContractGroups
  let streams ← streamGroups
  let slice3 ← slice3ContractGroups
  let lifecycle ← lifecycleGroups
  let slice4 ← slice4ContractGroups
  let close ← closeGroups
  let slice5 ← slice5ContractGroups
  let errors ← errorGroups
  let slice6 ← slice6ContractGroups
  let slice3Flush ← slice3FlushContractGroups
  let packageBoundary ← packageBoundaryContractGroups
  let loopbackClient ← loopbackClientContractGroups
  let ok ← runGroups
    (cryptoGroups ++ handshakeGroups ++ [loopback] ++ slice1 ++ serverDemux ++ slice2 ++
      streams ++ slice3 ++ lifecycle ++ slice4 ++ close ++ slice5 ++ errors ++ slice6 ++
      slice3Flush ++ packageBoundary ++ loopbackClient)
  pure (if ok then 0 else 1)
