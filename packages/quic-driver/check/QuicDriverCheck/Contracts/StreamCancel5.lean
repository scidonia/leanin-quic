import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# CT5 — immediate-data fast path without arming

A consumer establishes a real loopback connection pair over TLS 1.3 and calls the public
cancelable client read seam `StreamHandle.read?` when the named payload and FIN are already
available, passing an unfired deterministic stop and a future deadline. The call returns the
exact payload with FIN through the immediate path without registering a cancellation arm in
the additive `ConnectionObservation.cancelArmRegistrations`, leaving the harness clock pending
count and stop-cell waiter count at baseline.
-/

namespace QuicDriverCheck
namespace Contracts
namespace StreamCancel5

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def idleMs : Nat := 2000

private def newStop : IOAsync (LeanIn.Task.Task Unit) := do
  let cell ← liftIO (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let token ← liftIO LeanIn.Task.Cancel.new
  pure (LeanIn.Task.Task.mk cell token)

private def teardown (label : String) (hc : LeanIn.Runtime.HarnessClock) (pair : Pair) :
    IOAsync Unit := do
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq s!"{label}: server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq s!"{label}: client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq s!"{label}: server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq s!"{label}: no harness timers remain after teardown" (0 : Nat) pending)

private def seedAcceptedStream (pair : Pair) : IOAsync (StreamHandle × StreamHandle) := do
  let streamC ← mustDriver "CT5 client open bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let seed := bytesOf "s"
  let _ ← mustDriver "CT5 client write seed" (StreamHandle.write streamC seed)
  let _ ← mustDriver "CT5 client flush seed" (StreamHandle.flush streamC)
  let streamS ← mustDriver "CT5 server accept client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  let seedRead ← mustDriver "CT5 server read seed" (StreamHandle.read streamS 8)
  liftIO (ensureEq "CT5 server reads the exact seed payload without FIN"
    (ReadResult.data seed false) seedRead)
  pure (streamC, streamS)

private partial def waitDatagramAdvanceAndSettle (label : String)
    (handle : ConnectionHandle) (before : ConnectionObservation)
    (fuel : Nat := 64) : IOAsync Unit := do
  let mut previous := before
  let mut advanced := false
  let mut stable := 0
  let mut rounds := 0
  while !(advanced && stable >= 3) && rounds < fuel do
    let _ ← captureDriver (ConnectionHandle.waitEstablished handle)
    let current ← observationOf handle
    if current.datagramsReceived > before.datagramsReceived then
      advanced := true
    if advanced then
      if current == previous then
        stable := stable + 1
      else
        stable := 0
    previous := current
    rounds := rounds + 1
  liftIO (do
    ensure s!"{label}: receiver observed a new datagram within {fuel} bounded turns" advanced
    ensure s!"{label}: receiver observation settled after the payload datagram" (stable >= 3))

private def ct5Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let (streamC, streamS) ← seedAcceptedStream pair
  let payload := bytesOf "ct5-immediate"
  let beforeWrite ← observationOf pair.client
  let _ ← mustDriver "CT5 peer writes named payload" (StreamHandle.write streamS payload)
  let _ ← mustDriver "CT5 peer finishes named payload" (StreamHandle.finish streamS)
  waitDatagramAdvanceAndSettle "CT5 payload delivery" pair.client beforeWrite
  let hooks ← liftIO LeanIn.Runtime.Hooks.new
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let stop ← newStop
  let deadline := some (Std.Time.Millisecond.Offset.ofNat 100)
  let beforeObs ← observationOf pair.client
  let baseline ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let result ← captureDriver
    (StreamHandle.read? streamC 64 hooks clock stop deadline)
  let afterObs ← observationOf pair.client
  let pendingAfter ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let waiters ← liftIO (LeanIn.Task.Join.waiterCount stop.cell)
  let closed ← liftIO (StreamHandle.closed streamC)
  let serverObs ← observationOf pair.serverConn
  liftIO (do
    ensureEq "CT5 immediate-data read? returns the exact payload with FIN"
      (.ok (.data payload true) : Except DriverError ReadResult) result
    ensureEq "CT5 initial cancelArmRegistrations is zero"
      (0 : Nat) beforeObs.cancelArmRegistrations
    ensureEq "CT5 immediate-data read? leaves cancelArmRegistrations unchanged"
      beforeObs.cancelArmRegistrations afterObs.cancelArmRegistrations
    ensureEq "CT5 immediate-data read? registers zero cancel arms"
      (0 : Nat) afterObs.cancelArmRegistrations
    ensureEq "CT5 immediate-data read? leaves harness timers at baseline"
      baseline pendingAfter
    ensureEq "CT5 immediate-data read? leaves no stop-cell waiter" (0 : Nat) waiters
    ensure "CT5 stream handle remains open after immediate read?" (!closed)
    ensureEq "CT5 client connection remains established"
      Quic.Connection.Engine.Status.established afterObs.status
    ensureEq "CT5 server connection remains established"
      Quic.Connection.Engine.Status.established serverObs.status)
  let afterHooks ← liftIO LeanIn.Runtime.Hooks.new
  let afterStop ← newStop
  let after ← captureDriver
    (StreamHandle.read? streamC 8 afterHooks clock afterStop none)
  let closedAfter ← liftIO (StreamHandle.closed streamC)
  liftIO (do
    ensureEq "CT5 read? after immediate data+FIN returns empty data without FIN"
      (.ok (.data ([] : Quic.Bytes) false) : Except DriverError ReadResult) after
    ensure "CT5 stream handle remains open after EOF read?" (!closedAfter))
  teardown "CT5" hc pair

def ioCases : List IOCheckCase :=
  [ checkIO "CT5 immediate-data fast path registers no cancel arm and keeps the observation baseline"
      (runScenario "CT5 immediate-data-fast-path" ct5Program) ]

end StreamCancel5
end Contracts
end QuicDriverCheck
