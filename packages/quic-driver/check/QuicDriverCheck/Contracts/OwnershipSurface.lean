import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# CONC1 — concurrent shutdown callers await shared teardown completion

Concurrent client shutdown callers on a shared connection handle settle only after shared
teardown completes with a single readable observation.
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
      (Except DriverError Unit × Bool × ConnectionObservation) := do
  let shut ← captureE (ConnectionHandle.shutdown client)
  let closedAtSettle ← liftIOE (StreamHandle.closed s)
  let obsAtSettle ← liftIOE (ConnectionHandle.observation client)
  pure (shut, closedAtSettle, obsAtSettle)

private def conc1Program (e : LeanIn.Runtime.Executor 256) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files 2000
  settleEstablished pair.client pair.serverConn
  let s ← mustDriver "CONC1 openStream"
    (ConnectionHandle.openStream pair.client .bidi)
  let closedBefore ← liftIO (StreamHandle.closed s)
  let obsBefore ← observationOf pair.client
  let taskA ← spawnOnLane e 0 (conc1ShutdownAction pair.client s)
  let taskB ← spawnOnLane e 0 (conc1ShutdownAction pair.client s)
  let (shutA, closedA, obsA) ← awaitLane taskA
  let (shutB, closedB, obsB) ← awaitLane taskB
  let writeAfter ← captureDriver (StreamHandle.write s (bytesOf "after"))
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "CONC1 stream handle is open before shutdown" false closedBefore
    ensure
      s!"CONC1 concurrent shutdown callers both resolve .ok (): first observed {resultText shutA}, second observed {resultText shutB}"
      (isOkUnit shutA && isOkUnit shutB)
    ensure "CONC1 first shutdown caller resolves only after stream teardown" closedA
    ensure "CONC1 second shutdown caller resolves only after stream teardown" closedB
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
