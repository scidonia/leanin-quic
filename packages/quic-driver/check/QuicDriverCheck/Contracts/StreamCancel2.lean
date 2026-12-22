import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# CT1-CT4 — owner-lane cancellation arms for cancelable client reads

A consumer establishes real loopback connection pairs over TLS 1.3 and exercises the public
cancelable client read seams `StreamHandle.read?` with explicit `LeanIn.Runtime.Hooks`, a
`HarnessClock` clock, a deterministic stop task, and an optional relative deadline. Pre-fired
stops and already-due deadlines resolve before arming, a losing deadline is retired without
leaving a pending harness timer, and repeated and late calls leave no stale arm or byte loss.
-/

namespace QuicDriverCheck
namespace Contracts
namespace StreamCancel2

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def idleMs : Nat := 2000

private def currentPush : IOAsync (LeanIn.Task.Item → BaseIO Unit) :=
  LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.push

private def newStop : IOAsync (LeanIn.Task.Task Unit) := do
  let cell ← liftIO (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let token ← liftIO LeanIn.Task.Cancel.new
  pure (LeanIn.Task.Task.mk cell token)

private def fireStop (stop : LeanIn.Task.Task Unit) : IOAsync Unit := do
  let push ← currentPush
  liftIO (LeanIn.Task.Task.cancel stop push ())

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
  let streamC ← mustDriver "CT client open bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let seed := bytesOf "s"
  let _ ← mustDriver "CT client write seed" (StreamHandle.write streamC seed)
  let _ ← mustDriver "CT client flush seed" (StreamHandle.flush streamC)
  let streamS ← mustDriver "CT server accept client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  let seedRead ← mustDriver "CT server read seed" (StreamHandle.read streamS 8)
  liftIO (ensureEq "CT server reads the exact seed payload without FIN"
    (ReadResult.data seed false) seedRead)
  pure (streamC, streamS)

private def expectErrorRead {α : Type} (label : String) (expected : DriverError)
    (result : Except DriverError α) : IO Unit := do
  match result with
  | .error error => ensureEq label expected error
  | .ok _ => throw (IO.userError s!"{label}: expected .error {reprStr expected}, observed .ok")

private partial def waitDeadlineArmed (label : String) (hc : LeanIn.Runtime.HarnessClock)
    (handle : ConnectionHandle) (baseline : Nat) (fuel : Nat := 64) : IOAsync Unit := do
  let mut remaining := fuel
  let mut armed := false
  while !armed && remaining > 0 do
    let _ ← captureDriver (ConnectionHandle.waitEstablished handle)
    let pendingNow ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
    if pendingNow > baseline then
      armed := true
    remaining := remaining - 1
  liftIO (ensure s!"{label}: deadline timer armed before data" armed)


/-! ## CT1 — Stop before data (pre-fired stop wins; no deadline timer armed) -/

private def ct1Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let (streamC, streamS) ← seedAcceptedStream pair
  let hooks ← liftIO LeanIn.Runtime.Hooks.new
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let stop ← newStop
  fireStop stop
  let deadline := some (Std.Time.Millisecond.Offset.ofNat 100)
  let baseline ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let task ← spawnAsync
    (captureDriver (StreamHandle.read? streamC 8 hooks clock stop deadline))
  let result ← awaitAsync task
  let pendingAfter ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let waiters ← liftIO (LeanIn.Task.Join.waiterCount stop.cell)
  let closed ← liftIO (StreamHandle.closed streamC)
  let clientObs ← observationOf pair.client
  let serverObs ← observationOf pair.serverConn
  liftIO (do
    expectErrorRead "CT1 prefired-stop read? resolves exactly .error .cancelled"
      (.cancelled : DriverError) result
    ensureEq "CT1 losing future deadline never leaves a harness timer pending"
      baseline pendingAfter
    ensureEq "CT1 stop cell has no waiter after settlement" (0 : Nat) waiters
    ensure "CT1 stream handle remains open after cancelled read?" (!closed)
    ensureEq "CT1 client connection remains established"
      Quic.Connection.Engine.Status.established clientObs.status
    ensureEq "CT1 server connection remains established"
      Quic.Connection.Engine.Status.established serverObs.status)
  let payload := bytesOf "ct1-payload"
  let _ ← mustDriver "CT1 peer writes named payload" (StreamHandle.write streamS payload)
  let _ ← mustDriver "CT1 peer finishes named payload" (StreamHandle.finish streamS)
  let laterHooks ← liftIO LeanIn.Runtime.Hooks.new
  let laterStop ← newStop
  let later ← captureDriver
    (StreamHandle.read? streamC 64 laterHooks clock laterStop none)
  let afterHooks ← liftIO LeanIn.Runtime.Hooks.new
  let afterStop ← newStop
  let after ← captureDriver
    (StreamHandle.read? streamC 8 afterHooks clock afterStop none)
  let closedAfter ← liftIO (StreamHandle.closed streamC)
  let clientObsAfter ← observationOf pair.client
  let serverObsAfter ← observationOf pair.serverConn
  liftIO (do
    ensureEq "CT1 later read? returns the exact payload with FIN once"
      (.ok (.data payload true) : Except DriverError ReadResult) later
    ensureEq "CT1 read? after FIN returns empty data without FIN"
      (.ok (.data ([] : Quic.Bytes) false) : Except DriverError ReadResult) after
    ensure "CT1 stream handle remains open after later payload" (!closedAfter)
    ensureEq "CT1 client connection remains established until teardown"
      Quic.Connection.Engine.Status.established clientObsAfter.status
    ensureEq "CT1 server connection remains established until teardown"
      Quic.Connection.Engine.Status.established serverObsAfter.status)
  teardown "CT1" hc pair

/-! ## CT2 — Deadline before data (already-due relative deadline resolves without arming) -/

private def ct2Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let (streamC, streamS) ← seedAcceptedStream pair
  let hooks ← liftIO LeanIn.Runtime.Hooks.new
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let stop ← newStop
  let deadline := some (Std.Time.Millisecond.Offset.ofNat 0)
  let baseline ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let resultRef ← liftIO (IO.mkRef (none : Option (Except DriverError ReadResult)))
  let task ← spawnAsync do
    let result ← captureDriver (StreamHandle.read? streamC 8 hooks clock stop deadline)
    liftIO (resultRef.set (some result))
  let mut observed := false
  let mut remaining := 64
  while !observed && remaining > 0 do
    let resolved ← liftIO (do pure ((← resultRef.get).isSome))
    let pendingNow ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
    if resolved || pendingNow > baseline then
      observed := true
    else
      let _ ← captureDriver (ConnectionHandle.waitEstablished pair.client)
      remaining := remaining - 1
  let pendingAtObservation ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  if pendingAtObservation > baseline then
    let _ ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
    pure ()
  else
    pure ()
  let _ ← awaitAsync task
  let result ← liftIO (do
    match ← resultRef.get with
    | some result => pure result
    | none => throw (IO.userError "CT2 read? produced no result"))
  let closed ← liftIO (StreamHandle.closed streamC)
  let clientObs ← observationOf pair.client
  let serverObs ← observationOf pair.serverConn
  liftIO (do
    expectErrorRead "CT2 already-due deadline read? resolves exactly .error .deadline"
      (.deadline : DriverError) result
    ensureEq "CT2 already-due deadline arms no harness timer for the operation"
      baseline pendingAtObservation
    ensure "CT2 stream handle remains open after deadline read?" (!closed)
    ensureEq "CT2 client connection remains established"
      Quic.Connection.Engine.Status.established clientObs.status
    ensureEq "CT2 server connection remains established"
      Quic.Connection.Engine.Status.established serverObs.status)
  let payload := bytesOf "ct2-payload"
  let _ ← mustDriver "CT2 peer writes named payload" (StreamHandle.write streamS payload)
  let _ ← mustDriver "CT2 peer finishes named payload" (StreamHandle.finish streamS)
  let laterHooks ← liftIO LeanIn.Runtime.Hooks.new
  let laterStop ← newStop
  let later ← captureDriver
    (StreamHandle.read? streamC 64 laterHooks clock laterStop none)
  let afterHooks ← liftIO LeanIn.Runtime.Hooks.new
  let afterStop ← newStop
  let after ← captureDriver
    (StreamHandle.read? streamC 8 afterHooks clock afterStop none)
  let closedAfter ← liftIO (StreamHandle.closed streamC)
  let clientObsAfter ← observationOf pair.client
  let serverObsAfter ← observationOf pair.serverConn
  liftIO (do
    ensureEq "CT2 later read? returns the exact payload with FIN once"
      (.ok (.data payload true) : Except DriverError ReadResult) later
    ensureEq "CT2 read? after FIN returns empty data without FIN"
      (.ok (.data ([] : Quic.Bytes) false) : Except DriverError ReadResult) after
    ensure "CT2 stream handle remains open after later payload" (!closedAfter)
    ensureEq "CT2 client connection remains established until teardown"
      Quic.Connection.Engine.Status.established clientObsAfter.status
    ensureEq "CT2 server connection remains established until teardown"
      Quic.Connection.Engine.Status.established serverObsAfter.status)
  teardown "CT2" hc pair

/-! ## CT3 — Data before stop or deadline (winning data retires losing deadline) -/

private def ct3Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let (streamC, streamS) ← seedAcceptedStream pair
  let hooks ← liftIO LeanIn.Runtime.Hooks.new
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let stop ← newStop
  let deadline := some (Std.Time.Millisecond.Offset.ofNat 100)
  let baseline ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let task ← spawnAsync
    (captureDriver (StreamHandle.read? streamC 64 hooks clock stop deadline))
  waitDeadlineArmed "CT3" hc pair.client baseline
  let pendingWhileArmed ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let payload := bytesOf "ct3-payload"
  let _ ← mustDriver "CT3 peer writes named payload" (StreamHandle.write streamS payload)
  let _ ← mustDriver "CT3 peer finishes named payload" (StreamHandle.finish streamS)
  let result ← awaitAsync task
  let pendingAfterData ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let waiters ← liftIO (LeanIn.Task.Join.waiterCount stop.cell)
  let closed ← liftIO (StreamHandle.closed streamC)
  let clientObs ← observationOf pair.client
  let serverObs ← observationOf pair.serverConn
  liftIO (do
    ensureEq "CT3 data-before-deadline read? returns the exact payload with FIN"
      (.ok (.data payload true) : Except DriverError ReadResult) result
    ensure "CT3 deadline arm raises pending above pre-exchange baseline"
      (baseline < pendingWhileArmed)
    ensure "CT3 winning data leaves pending at or below pre-exchange baseline"
      (pendingAfterData ≤ baseline)
    ensure "CT3 winning data drops pending below the armed level"
      (pendingAfterData < pendingWhileArmed)
    ensureEq "CT3 stop cell has no waiter after data settlement" (0 : Nat) waiters
    ensure "CT3 stream handle remains open after data" (!closed)
    ensureEq "CT3 client connection remains established"
      Quic.Connection.Engine.Status.established clientObs.status
    ensureEq "CT3 server connection remains established"
      Quic.Connection.Engine.Status.established serverObs.status)
  fireStop stop
  let waitersLate ← liftIO (LeanIn.Task.Join.waiterCount stop.cell)
  let afterHooks ← liftIO LeanIn.Runtime.Hooks.new
  let afterStop ← newStop
  let after ← captureDriver
    (StreamHandle.read? streamC 8 afterHooks clock afterStop none)
  let closedAfter ← liftIO (StreamHandle.closed streamC)
  let clientObsAfter ← observationOf pair.client
  let serverObsAfter ← observationOf pair.serverConn
  liftIO (do
    ensureEq "CT3 late stop leaves no waiter on the stop cell" (0 : Nat) waitersLate
    ensureEq "CT3 read? after data+FIN returns empty data without duplicate bytes"
      (.ok (.data ([] : Quic.Bytes) false) : Except DriverError ReadResult) after
    ensure "CT3 stream handle remains open after late stop" (!closedAfter)
    ensureEq "CT3 client connection remains established until teardown"
      Quic.Connection.Engine.Status.established clientObsAfter.status
    ensureEq "CT3 server connection remains established until teardown"
      Quic.Connection.Engine.Status.established serverObsAfter.status)
  teardown "CT3" hc pair

/-! ## CT4 — Repeated and late calls (no stale arms, no loss, late signals inert) -/

private def ct4Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let (streamC, streamS) ← seedAcceptedStream pair
  let hooks ← liftIO LeanIn.Runtime.Hooks.new
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let stop ← newStop
  let future := some (Std.Time.Millisecond.Offset.ofNat 100)
  let baseline ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let creditBefore ← observationOf pair.client
  fireStop stop
  let firstTask ← spawnAsync
    (captureDriver (StreamHandle.read? streamC 8 hooks clock stop future))
  let firstResult ← awaitAsync firstTask
  let pendingAfterFirst ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let closedFirst ← liftIO (StreamHandle.closed streamC)
  liftIO (do
    expectErrorRead "CT4 first prefired-stop read? resolves exactly .error .cancelled"
      (.cancelled : DriverError) firstResult
    ensureEq "CT4 first stopped call leaves no pending harness timer"
      baseline pendingAfterFirst
    ensure "CT4 stream handle remains open after first stopped call" (!closedFirst))
  let pendingBeforeSecond ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let expired := some (Std.Time.Millisecond.Offset.ofNat 0)
  let secondTask ← spawnAsync
    (captureDriver (StreamHandle.read? streamC 8 hooks clock stop expired))
  let secondResult ← awaitAsync secondTask
  let pendingAfterSecond ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let waitersSecond ← liftIO (LeanIn.Task.Join.waiterCount stop.cell)
  let creditAfterStopped ← observationOf pair.client
  let closedSecond ← liftIO (StreamHandle.closed streamC)
  liftIO (do
    expectErrorRead "CT4 repeated stopped read? resolves exactly .error .cancelled"
      (.cancelled : DriverError) secondResult
    ensureEq "CT4 repeated stopped call starts from the pre-call baseline"
      baseline pendingBeforeSecond
    ensureEq "CT4 repeated stopped call arms no stale harness timer"
      pendingBeforeSecond pendingAfterSecond
    ensureEq "CT4 repeated stopped calls leave no stop-cell waiter" (0 : Nat) waitersSecond
    ensure "CT4 stream handle remains open after repeated stopped calls" (!closedSecond)
    ensureEq "CT4 repeated stopped calls preserve peer stream credit"
      creditBefore.peerStreamCreditBidi creditAfterStopped.peerStreamCreditBidi
    ensureEq "CT4 client connection remains established after repeated stopped calls"
      Quic.Connection.Engine.Status.established creditAfterStopped.status)
  let payload := bytesOf "ct4-payload"
  let _ ← mustDriver "CT4 peer writes named payload" (StreamHandle.write streamS payload)
  let _ ← mustDriver "CT4 peer finishes named payload" (StreamHandle.finish streamS)
  let laterHooks ← liftIO LeanIn.Runtime.Hooks.new
  let laterStop ← newStop
  let laterTask ← spawnAsync
    (captureDriver (StreamHandle.read? streamC 64 laterHooks clock laterStop none))
  let later ← awaitAsync laterTask
  fireStop laterStop
  let waitersLate ← liftIO (LeanIn.Task.Join.waiterCount laterStop.cell)
  let afterHooks ← liftIO LeanIn.Runtime.Hooks.new
  let afterStop ← newStop
  let after ← captureDriver
    (StreamHandle.read? streamC 8 afterHooks clock afterStop none)
  let closedAfter ← liftIO (StreamHandle.closed streamC)
  let clientObsAfter ← observationOf pair.client
  let serverObsAfter ← observationOf pair.serverConn
  liftIO (do
    ensureEq "CT4 later read? returns the exact payload with FIN once"
      (.ok (.data payload true) : Except DriverError ReadResult) later
    ensureEq "CT4 late stop after data leaves no stop-cell waiter" (0 : Nat) waitersLate
    ensureEq "CT4 read? after data+FIN returns empty data without duplicate bytes"
      (.ok (.data ([] : Quic.Bytes) false) : Except DriverError ReadResult) after
    ensure "CT4 stream handle remains usable after late stop" (!closedAfter)
    ensureEq "CT4 client connection remains established until teardown"
      Quic.Connection.Engine.Status.established clientObsAfter.status
    ensureEq "CT4 server connection remains established until teardown"
      Quic.Connection.Engine.Status.established serverObsAfter.status)
  teardown "CT4" hc pair


def group : CheckGroup :=
  { name := "contract/drv-st-cancel2"
    cases := []
    ioCases :=
      [ checkIO "CT1 stop-before-data prefired stop resolves cancelled and arms no deadline timer"
          (runScenario "CT1 stop-before-data" ct1Program),
        checkIO "CT2 deadline-before-data already-due deadline resolves deadline without arming"
          (runScenario "CT2 deadline-before-data" ct2Program),
        checkIO "CT3 data-before-stop-or-deadline winning data retires the losing deadline without advance"
          (runScenario "CT3 data-before-stop-or-deadline" ct3Program),
        checkIO "CT4 repeated and late calls leave no stale arms, loss, or late effect"
          (runScenario "CT4 repeated-and-late" ct4Program) ] }

end StreamCancel2
end Contracts
end QuicDriverCheck
