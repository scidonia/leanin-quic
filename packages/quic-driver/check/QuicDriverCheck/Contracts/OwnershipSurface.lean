import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# CONC1 — concurrent shutdown callers await shared teardown completion

Session options start and turn-observation snapshot across concurrent client shutdown callers.
-/

namespace QuicDriverCheck
namespace Contracts
namespace OwnershipSurface

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def captureE {α : Type} (action : LeanIn.Task.EAsync DriverError α) :
    LeanIn.Task.EAsync DriverError (Except DriverError α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def liftIOE {α : Type} (action : IO α) : LeanIn.Task.EAsync DriverError α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO action)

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

private def isOkUnit : Except DriverError Unit → Bool
  | .ok () => true
  | .error _ => false

private def conc1ShutdownAction (client : ConnectionHandle) (s : StreamHandle) :
    LeanIn.Task.EAsync DriverError
      (Except DriverError Unit × Bool × ConnectionObservation × TurnObservation) := do
  let shut ← captureE (ConnectionHandle.shutdown client)
  let closedAtSettle ← liftIOE (StreamHandle.closed s)
  let obsAtSettle ← liftIOE (ConnectionHandle.observation client)
  let tobsAtSettle ← liftIOE (ConnectionHandle.turnObservation client)
  pure (shut, closedAtSettle, obsAtSettle, tobsAtSettle)

private def conc1Program (e : LeanIn.Runtime.Executor 256) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "CONC1 Server.start"
    (Server.start (serverConfig clock files 2000))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config := clientConfig clock files serverAddr 2000
  let client ← mustDriver "CONC1 Client.startWithOptions"
    (Client.startWithOptions config {})
  let serverConn ← mustDriver "CONC1 ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "CONC1 client waitEstablished"
    (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "CONC1 server waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  settleEstablished client serverConn
  let s ← mustDriver "CONC1 openStream"
    (ConnectionHandle.openStream client .bidi)
  let closedBefore ← liftIO (StreamHandle.closed s)
  let obsBefore ← observationOf client
  let tobsBefore ← liftIO (ConnectionHandle.turnObservation client)
  let taskA ← spawnOnLane e 0 (conc1ShutdownAction client s)
  let taskB ← spawnOnLane e 0 (conc1ShutdownAction client s)
  let (shutA, closedA, obsA, tobsA) ← awaitLane taskA
  let (shutB, closedB, obsB, tobsB) ← awaitLane taskB
  let writeAfter ← captureDriver (StreamHandle.write s (bytesOf "after"))
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown serverConn)
  let serverClose ← captureDriver (ServerHandle.close server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "CONC1 stream handle is open before shutdown" false closedBefore
    ensure "CONC1 retained UDP receive is active before shutdown"
      tobsBefore.udpReceiveRetained
    ensure
      s!"CONC1 concurrent shutdown callers both resolve .ok (): first observed {resultText shutA}, second observed {resultText shutB}"
      (isOkUnit shutA && isOkUnit shutB)
    ensure "CONC1 first shutdown caller resolves only after stream teardown"
      closedA
    ensure "CONC1 second shutdown caller resolves only after stream teardown"
      closedB
    ensureEq "CONC1 first shutdown caller resolves with retained UDP receive stopped"
      false tobsA.udpReceiveRetained
    ensureEq "CONC1 second shutdown caller resolves with retained UDP receive stopped"
      false tobsB.udpReceiveRetained
    ensureEq "CONC1 first shutdown caller resolves with readable unchanged observation"
      obsBefore obsA
    ensureEq "CONC1 second shutdown caller resolves with readable unchanged observation"
      obsBefore obsB
    ensureEq "CONC1 stream handle is locally closed after shutdown"
      (.error .handleClosed : Except DriverError Unit) writeAfter
    ensureEq "CONC1 server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "CONC1 server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "CONC1 no harness timers remain after cleanup" (0 : Nat) pending)

def ioCases : List IOCheckCase :=
  [ checkIO "CONC1 concurrent shutdown callers await shared teardown completion with stable teardown observables"
      (runScenarioWithExecutor "CONC1" conc1Program) ]

end OwnershipSurface
end Contracts
end QuicDriverCheck
