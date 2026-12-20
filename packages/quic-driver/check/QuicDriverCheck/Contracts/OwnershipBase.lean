import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# LANE and IDEM — owner-lane data refusal and shared-handle close idempotency

Behavior of the client handle across lanes and shared owners: a data operation invoked from
another worker lane of the scenario executor is refused with typed `DriverError.wrongLane`
without mutating observation state, and repeated close, closeApplication, and shutdown calls on
a shared `ConnectionHandle` resolve `.ok ()` with a single terminal observation, pending
read/accept waiters failing `.handleClosed` on shutdown, and the stream handle closed semantics
preserved.
-/

namespace QuicDriverCheck
namespace Contracts
namespace OwnershipBase

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def captureE {α : Type} (action : LeanIn.Task.EAsync DriverError α) :
    LeanIn.Task.EAsync DriverError (Except DriverError α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def awaitLane {α : Type}
    (task : LeanIn.Task.Task (Except IO.Error (Except DriverError α))) : IOAsync α := do
  match ← awaitAsync task with
  | .ok value => pure value
  | .error error =>
      throw (.userError s!"spawned lane action failed: {reprStr error}")

private def resultText {α : Type} (result : Except DriverError α) : String :=
  match result with
  | .ok _ => ".ok"
  | .error error => s!".error {reprStr error}"

private def isWrongLane {α : Type} (result : Except DriverError α) : Bool :=
  match result with
  | .error error => reprStr error == "DriverError.wrongLane"
  | .ok _ => false

private def isOkUnit : Except DriverError Unit → Bool
  | .ok () => true
  | .error _ => false

private def liftIOE {α : Type} (action : IO α) : LeanIn.Task.EAsync DriverError α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO action)

private def handshakeFailingCrypto : Quic.CryptoPrimitives :=
  let base := QuicCrypto.primitives
  { base with
      aeadSeal := fun alg key nonce aad plaintext =>
        match aad with
        | b :: _ =>
            if b.toNat / 16 == 14 then
              .error .invalidKeyLength
            else
              base.aeadSeal alg key nonce aad plaintext
        | [] => base.aeadSeal alg key nonce aad plaintext }

private def conc2ExpectedFailure : DriverError :=
  .endpoint s!"driver bridge transition failed after native handshake operations: {reprStr (Quic.ConnectionError.protection (.crypto .invalidKeyLength))}"

private def lane1Worker (client : ConnectionHandle) (s : StreamHandle) :
    LeanIn.Task.EAsync DriverError
      (Except DriverError StreamHandle × Except DriverError Unit) := do
  let openRes ← captureE (ConnectionHandle.openStream client .bidi)
  let writeRes ← captureE (StreamHandle.write s (bytesOf "rogue"))
  pure (openRes, writeRes)

private def lane1Program (e : LeanIn.Runtime.Executor 256) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files 2000
  settleEstablished pair.client pair.serverConn
  let ownerStreamRes ← captureDriver (ConnectionHandle.openStream pair.client .bidi)
  let s ← match ownerStreamRes with
    | .ok stream => pure stream
    | .error error =>
        throw (.userError s!"LANE1 owner openStream failed: {reprStr error}")
  let ownerWriteRes ← captureDriver (StreamHandle.write s (bytesOf "owner"))
  let ownerOk ← match ownerWriteRes with
    | .ok () => pure true
    | .error error =>
        throw (.userError s!"LANE1 owner write failed: {reprStr error}")
  let obs0 ← observationOf pair.client
  let task ← spawnOnLane e 1 (lane1Worker pair.client s)
  let (openRes, writeRes) ← awaitLane task
  let _ ← captureDriver (ConnectionHandle.shutdown pair.client)
  let _ ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let _ ← captureDriver (ServerHandle.close pair.server)
  let obsAfter ← observationOf pair.client
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensure
      s!"LANE1 wrong-lane data operations return typed DriverError.wrongLane: openStream observed {resultText openRes}, write observed {resultText writeRes}"
      (isWrongLane openRes && isWrongLane writeRes)
    ensureEq "LANE1 wrong-lane attempts leave observation unchanged"
      obs0 obsAfter
    ensure "LANE1 owner-lane open and write succeeded before the wrong-lane attempts"
      ownerOk
    ensureEq "LANE1 no harness timers remain after cleanup" (0 : Nat) pending)

private def openWriteFlush (client : ConnectionHandle) (payload : Quic.Bytes) :
    IOAsync (Except DriverError StreamHandle) :=
  captureDriver do
    let stream ← ConnectionHandle.openStream client .bidi
    let _ ← StreamHandle.write stream payload
    let _ ← StreamHandle.flush stream
    pure stream

private def idem1Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files 2000
  settleEstablished pair.client pair.serverConn
  let _obsEstablished ← observationOf pair.client
  let task1 ← spawnAsync (openWriteFlush pair.client (bytesOf "one"))
  let task2 ← spawnAsync (openWriteFlush pair.client (bytesOf "two"))
  let res1 ← awaitAsync task1
  let res2 ← awaitAsync task2
  let (s1, s2) ← liftIO (do
    match res1, res2 with
    | .ok s1, .ok s2 =>
        ensure "IDEM1 concurrent tasks open distinct stream handles"
          (StreamHandle.streamId s1 != StreamHandle.streamId s2)
        pure (s1, s2)
    | .ok _, .error error =>
        throw (IO.userError s!"IDEM1 second concurrent stream task failed: {reprStr error}")
    | .error error, _ =>
        throw (IO.userError s!"IDEM1 first concurrent stream task failed: {reprStr error}"))
  settleEstablished pair.client pair.serverConn
  let closeS1a ← captureDriver (StreamHandle.close s1)
  let closeS1b ← captureDriver (StreamHandle.close s1)
  let s1Closed ← liftIO (StreamHandle.closed s1)
  liftIO (do
    ensureEq "IDEM1 first StreamHandle.close s1 resolves .ok ()"
      (.ok () : Except DriverError Unit) closeS1a
    ensureEq "IDEM1 second StreamHandle.close s1 resolves .ok ()"
      (.ok () : Except DriverError Unit) closeS1b
    ensureEq "IDEM1 StreamHandle.closed s1 reports true" true s1Closed)
  let code := 0x41
  let reason := bytesOf "idem-first"
  let code2 := 0x42
  let reason2 := bytesOf "idem-second"
  let close1 ← captureDriver (ConnectionHandle.close pair.client code reason)
  let obsClosing ← observationOf pair.client
  let close2 ← captureDriver (ConnectionHandle.close pair.client code reason)
  let closeApp2 ← captureDriver
    (ConnectionHandle.closeApplication pair.client code2 reason2)
  let obsAfterRepeated ← observationOf pair.client
  let waitClosedTask ← spawnAsync (captureDriver (ConnectionHandle.waitClosed pair.client))
  let _ ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
  let waitClosedRes ← awaitAsync waitClosedTask
  let obsClosed ← observationOf pair.client
  let s2Closed ← liftIO (StreamHandle.closed s2)
  let writeS1 ← captureDriver (StreamHandle.write s1 (bytesOf "x"))
  let writeS2 ← captureDriver (StreamHandle.write s2 (bytesOf "y"))
  let shut1 ← captureDriver (ConnectionHandle.shutdown pair.client)
  let shut2 ← captureDriver (ConnectionHandle.shutdown pair.client)
  let obsAfterShut ← observationOf pair.client
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "IDEM1 first close resolves .ok ()"
      (.ok () : Except DriverError Unit) close1
    ensure "IDEM1 client status is closing or closed after first close"
      (obsClosing.status == .closing || obsClosing.status == .closed)
    ensureEq "IDEM1 client records the first local close info"
      (some (closeInfoOf .local code reason)) obsClosing.closeInfo
    ensure
      s!"IDEM1 repeated close, closeApplication, and shutdown resolve .ok (): second close observed {resultText close2}, closeApplication observed {resultText closeApp2}, second shutdown observed {resultText shut2}"
      (isOkUnit close2 && isOkUnit closeApp2 && isOkUnit shut2)
    ensureEq "IDEM1 repeated close and closeApplication leave observation unchanged"
      obsClosing obsAfterRepeated
    ensureEq "IDEM1 waitClosed resolves .ok () at the drain deadline"
      (.ok () : Except DriverError Unit) waitClosedRes
    ensureEq "IDEM1 client observation status is closed after the drain deadline"
      Quic.Connection.Engine.Status.closed obsClosed.status
    ensureEq "IDEM1 closed observation retains the first local close info"
      (some (closeInfoOf .local code reason)) obsClosed.closeInfo
    ensureEq "IDEM1 StreamHandle.closed s2 reports true after connection close"
      true s2Closed
    ensureEq "IDEM1 write on locally closed s1 refuses with handleClosed"
      (.error .handleClosed : Except DriverError Unit) writeS1
    ensureEq "IDEM1 write on closed connection s2 refuses with connectionClosed"
      (.error (DriverError.engine .connectionClosed) : Except DriverError Unit) writeS2
    ensureEq "IDEM1 first shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) shut1
    ensureEq "IDEM1 observation after shutdown equals the terminal observation"
      obsClosed obsAfterShut
    ensureEq "IDEM1 server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "IDEM1 server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "IDEM1 no harness timers remain after cleanup" (0 : Nat) pending)

private def wait1Program (e : LeanIn.Runtime.Executor 256) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files 2000
  settleEstablished pair.client pair.serverConn
  let s ← mustDriver "WAIT1 openStream"
    (ConnectionHandle.openStream pair.client .bidi)
  let pendingReadTask ← spawnOnLane e 0
    (captureE (StreamHandle.read s 64))
  let pendingAcceptTask ← spawnOnLane e 0
    (captureE (ConnectionHandle.acceptStream pair.client))
  let barrierTask ← spawnOnLane e 0
    (captureE (ConnectionHandle.waitEstablished pair.client))
  let barrierRes ← awaitLane barrierTask
  match barrierRes with
  | .ok () => pure ()
  | .error error =>
      throw (.userError s!"WAIT1 setup barrier waitEstablished failed: {reprStr error}")
  let shutA ← captureDriver (ConnectionHandle.shutdown pair.client)
  let obsAfterShutA ← observationOf pair.client
  let shutB ← captureDriver (ConnectionHandle.shutdown pair.client)
  let obsAfterShutB ← observationOf pair.client
  let readRes ← awaitLane pendingReadTask
  let acceptRes ← awaitLane pendingAcceptTask
  let writeAfterShut ← captureDriver (StreamHandle.write s (bytesOf "after"))
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    match readRes with
    | .error .handleClosed => pure ()
    | .error error =>
        throw (IO.userError s!"WAIT1 pending read waiter: expected handleClosed, observed {reprStr error}")
    | .ok result =>
        throw (IO.userError s!"WAIT1 pending read waiter: expected handleClosed, observed .ok {reprStr result}")
    match acceptRes with
    | .error .handleClosed => pure ()
    | .error error =>
        throw (IO.userError s!"WAIT1 pending acceptStream waiter: expected handleClosed, observed {reprStr error}")
    | .ok _ =>
        throw (IO.userError "WAIT1 pending acceptStream waiter: expected handleClosed, observed .ok")
    ensureEq "WAIT1 first shutdown with pending waiters resolves .ok ()"
      (.ok () : Except DriverError Unit) shutA
    ensureEq "WAIT1 repeated shutdown with pending waiters resolves .ok ()"
      (.ok () : Except DriverError Unit) shutB
    ensureEq "WAIT1 observation after first and repeated shutdown is unchanged"
      obsAfterShutA obsAfterShutB
    ensureEq "WAIT1 stream handle is locally closed after shutdown"
      (.error .handleClosed : Except DriverError Unit) writeAfterShut
    ensureEq "WAIT1 server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "WAIT1 server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "WAIT1 no harness timers remain after cleanup" (0 : Nat) pending)

private def conc2ShutdownAction (client : ConnectionHandle) :
    LeanIn.Task.EAsync DriverError
      (Except DriverError Unit × ConnectionObservation) := do
  let shut ← captureE (ConnectionHandle.shutdown client)
  let obsAtSettle ← liftIOE (ConnectionHandle.observation client)
  pure (shut, obsAtSettle)

private def conc2Program (e : LeanIn.Runtime.Executor 256) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "CONC2 Server.start"
    (Server.start (serverConfig clock files 2000))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config : ClientConfig :=
    { clientConfig clock files serverAddr 2000 with
        crypto := handshakeFailingCrypto }
  let client ← mustDriver "CONC2 Client.start"
    (Client.start config)
  let serverConn ← mustDriver "CONC2 ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let waitClosedTask ← spawnOnLane e 0
    (captureE (ConnectionHandle.waitClosed client))
  let waitClosedRes ← awaitLane waitClosedTask
  let obsAfterFailure ← observationOf client
  let taskA ← spawnOnLane e 0 (conc2ShutdownAction client)
  let taskB ← spawnOnLane e 0 (conc2ShutdownAction client)
  let (shutA, obsA) ← awaitLane taskA
  let (shutB, obsB) ← awaitLane taskB
  let shutAgain ← captureDriver (ConnectionHandle.shutdown client)
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown serverConn)
  let serverClose ← captureDriver (ServerHandle.close server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensure "CONC2 failure barrier waitClosed failed rather than resolving .ok ()"
      (match waitClosedRes with
       | .ok () => false
       | .error _ => true)
    ensureEq "CONC2 failure barrier waitClosed resolves the typed loop failure"
      (.error conc2ExpectedFailure : Except DriverError Unit) waitClosedRes
    ensure
      s!"CONC2 concurrent shutdown callers preserve the same typed loop failure: first observed {resultText shutA}, second observed {resultText shutB}"
      (shutA == (.error conc2ExpectedFailure : Except DriverError Unit)
        && shutB == (.error conc2ExpectedFailure : Except DriverError Unit))
    ensure
      "CONC2 shutdown caller failures are not .ok () or generic handleClosed"
      (shutA != (.ok () : Except DriverError Unit)
        && shutA != (.error .handleClosed : Except DriverError Unit)
        && shutB != (.ok () : Except DriverError Unit)
        && shutB != (.error .handleClosed : Except DriverError Unit))
    ensureEq "CONC2 repeated shutdown preserves the same typed loop failure"
      (.error conc2ExpectedFailure : Except DriverError Unit) shutAgain
    ensureEq "CONC2 first shutdown caller resolves with readable unchanged observation"
      obsAfterFailure obsA
    ensureEq "CONC2 second shutdown caller resolves with readable unchanged observation"
      obsAfterFailure obsB
    ensureEq "CONC2 server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "CONC2 server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "CONC2 no harness timers remain after cleanup" (0 : Nat) pending)

def group : CheckGroup :=
  { name := "contract/drv-ownbase1"
    cases := []
    ioCases :=
      [ checkIO "LANE1 wrong-lane data operations refused typed wrongLane without mutation"
          (runScenarioWithExecutor "LANE1" lane1Program),
        checkIO "IDEM1 shared handle close, closeApplication, and shutdown idempotent with single terminal observation"
          (runScenario "IDEM1" idem1Program),
        checkIO "WAIT1 shutdown fails pending read/accept waiters with handleClosed, repeated shutdown .ok () with stable observation"
          (runScenarioWithExecutor "WAIT1" wait1Program),
        checkIO "CONC2 concurrent and repeated shutdown callers preserve the typed loop failure"
          (runScenarioWithExecutor "CONC2" conc2Program) ] }

end OwnershipBase
end Contracts
end QuicDriverCheck
