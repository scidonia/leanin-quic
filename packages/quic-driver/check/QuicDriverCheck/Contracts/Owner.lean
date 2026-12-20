import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# OWN — owner-lane affinity, owner-routed control, and strict SharedWake owner route

Behavior of the public client session owner-lane boundary: the owner-lane identity observed by
`OwnerLane.ofCurrent?` matches `ConnectionHandle.ownerLane` on the owner lane and differs on
another worker lane; data operations from another lane or an absent lane identity are refused
with typed `DriverError.wrongLane` without mutating observation or turn counters; control
operations (`waitEstablished`, `close`, `closeApplication`, `waitClosed`, `shutdown`) from an
unpinned task are owner-routed and observation snapshots remain readable from an unpinned task;
and a duplicate
`SharedWake` attachment is refused typed `ownerWakeUnavailable` while a registered wake resolves
cross-lane commands and is retired on shutdown.
-/

namespace QuicDriverCheck
namespace Contracts
namespace Owner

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

private def currentLane : IOAsync OwnerLane := do
  match ← mustDriver "OwnerLane.ofCurrent?" OwnerLane.ofCurrent? with
  | some lane => pure lane
  | none => throw (.userError "OwnerLane.ofCurrent?: no owner lane on the caller lane")

private def ensureWorkerLane (label : String) (laneOpt : Option OwnerLane)
    (ownerLane : OwnerLane) : IO Unit := do
  match laneOpt with
  | some lane =>
      ensure s!"{label}: worker-1 lane differs from the owner lane"
        (!OwnerLane.same lane ownerLane)
  | none =>
      throw (IO.userError s!"{label}: OwnerLane.ofCurrent? returned none")

private def ensureNoOwnerLane (label : String) (laneOpt : Option OwnerLane) : IO Unit := do
  match laneOpt with
  | none => pure ()
  | some _ =>
      throw (IO.userError s!"{label}: expected an unpinned task with no owner lane, observed some lane")

private def runUnbound {α : Type} (action : LeanIn.Task.EAsync DriverError α) :
    IO (Option (Except DriverError α)) := do
  let cancel ← LeanIn.Task.Cancel.new
  let resultRef ← IO.mkRef (none : Option (Except DriverError α))
  let ctx := LeanIn.Task.Ctx.unbound cancel (fun _ => pure ())
  action.step (fun result _ => resultRef.set (some result)) ctx
  resultRef.get

private def ensureWrongLane {α : Type} (label : String)
    (result : Except DriverError α) : IO Unit := do
  match result with
  | .error .wrongLane => pure ()
  | .error error =>
      throw (IO.userError s!"{label}: expected .error wrongLane, observed {reprStr error}")
  | .ok _ =>
      throw (IO.userError s!"{label}: expected .error wrongLane, observed .ok")

private def ensureUnboundWrongLane {α : Type} (label : String)
    (result : Option (Except DriverError α)) : IO Unit := do
  match result with
  | some (.error .wrongLane) => pure ()
  | some (.error error) =>
      throw (IO.userError s!"{label}: expected .error wrongLane, observed {reprStr error}")
  | some (.ok _) =>
      throw (IO.userError s!"{label}: expected .error wrongLane, observed .ok")
  | none =>
      throw (IO.userError s!"{label}: expected a synchronous refusal, observed no result")

private partial def readAtLeast (label : String) (handle : StreamHandle)
    (needed : Nat) (chunk : Nat) : IOAsync Quic.Bytes := do
  let mut acc : Quic.Bytes := []
  let mut fuel := 16
  while acc.length < needed && fuel > 0 do
    let result ← mustDriver s!"{label} read" (StreamHandle.read handle chunk)
    match result with
    | .data bytes _ => acc := acc ++ bytes
    | .reset code =>
        throw (.userError s!"{label}: unexpected reset result with code {code}")
    | .stopped code =>
        throw (.userError s!"{label}: unexpected stopped result with code {code}")
    fuel := fuel - 1
  liftIO (ensure s!"{label}: received at least {needed} bytes within bounded reads"
    (acc.length >= needed))
  pure acc

private def own1Worker (client : ConnectionHandle) (s : StreamHandle) :
    LeanIn.Task.EAsync DriverError
      (Option OwnerLane × Except DriverError StreamHandle × Except DriverError StreamHandle ×
        Except DriverError StepOutput × Except DriverError Unit × Except DriverError Unit ×
        Except DriverError ReadResult × Except DriverError Unit × Except DriverError Unit ×
        Except DriverError Unit) := do
  let lane1Opt ← OwnerLane.ofCurrent?
  let openRes ← captureE (ConnectionHandle.openStream client .bidi)
  let acceptRes ← captureE (ConnectionHandle.acceptStream client)
  let stepRes ← captureE (ConnectionHandle.step client 0 [])
  let writeRes ← captureE (StreamHandle.write s (bytesOf "rogue"))
  let flushRes ← captureE (StreamHandle.flush s)
  let readRes ← captureE (StreamHandle.read s 64)
  let finishRes ← captureE (StreamHandle.finish s)
  let resetRes ← captureE (StreamHandle.reset s 1)
  let stopRes ← captureE (StreamHandle.stopSending s 1)
  pure (lane1Opt, openRes, acceptRes, stepRes, writeRes, flushRes, readRes, finishRes,
    resetRes, stopRes)

private def own1OwnerTask (client : ConnectionHandle) (s : StreamHandle) :
    LeanIn.Task.EAsync DriverError
      (Except DriverError Unit × Except DriverError StreamHandle) := do
  let flushRes ← captureE (StreamHandle.flush s)
  let openRes ← captureE (ConnectionHandle.openStream client .bidi)
  pure (flushRes, openRes)

private def own1Program (e : LeanIn.Runtime.Executor 256) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let lane0 ← currentLane
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "OWN1 Server.start" (Server.start (serverConfig clock files 2000))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config := clientConfig clock files serverAddr 2000
  let client ← mustDriver "OWN1 Client.startWithOptions"
    (Client.startWithOptions config {})
  let serverConn ← mustDriver "OWN1 ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "OWN1 client waitEstablished" (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "OWN1 server waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  settleEstablished client serverConn
  let observedOwnerLane ← liftIO (ConnectionHandle.ownerLane client)
  liftIO (ensure "OWN1 handle ownerLane matches the owner lane observed before start"
    (OwnerLane.same lane0 observedOwnerLane))
  let s ← mustDriver "OWN1 owner openStream" (ConnectionHandle.openStream client .bidi)
  let _ ← mustDriver "OWN1 owner write" (StreamHandle.write s (bytesOf "owner"))
  let obs0 ← observationOf client
  let tobs0 ← liftIO (ConnectionHandle.turnObservation client)
  let task ← spawnOnLane e 1 (own1Worker client s)
  let (lane1Opt, openRes, acceptRes, stepRes, writeRes, flushRes, readRes, finishRes,
      resetRes, stopRes) ← awaitLane task
  liftIO (do
    match lane1Opt with
    | some lane1 =>
        ensure "OWN1 worker-1 lane differs from the owner lane"
          (!OwnerLane.same lane1 observedOwnerLane)
    | none =>
        throw (IO.userError "OWN1 worker-1 OwnerLane.ofCurrent? returned none")
    ensureWrongLane "OWN1 worker-1 openStream" openRes
    ensureWrongLane "OWN1 worker-1 acceptStream" acceptRes
    ensureWrongLane "OWN1 worker-1 step" stepRes
    ensureWrongLane "OWN1 worker-1 write" writeRes
    ensureWrongLane "OWN1 worker-1 flush" flushRes
    ensureWrongLane "OWN1 worker-1 read" readRes
    ensureWrongLane "OWN1 worker-1 finish" finishRes
    ensureWrongLane "OWN1 worker-1 reset" resetRes
    ensureWrongLane "OWN1 worker-1 stopSending" stopRes)
  let ghostOpen ← liftIO (runUnbound (ConnectionHandle.openStream client .bidi))
  let ghostAccept ← liftIO (runUnbound (ConnectionHandle.acceptStream client))
  let ghostStep ← liftIO (runUnbound (ConnectionHandle.step client 0 []))
  let ghostWrite ← liftIO (runUnbound (StreamHandle.write s (bytesOf "ghost")))
  let ghostFlush ← liftIO (runUnbound (StreamHandle.flush s))
  let ghostRead ← liftIO (runUnbound (StreamHandle.read s 64))
  let ghostFinish ← liftIO (runUnbound (StreamHandle.finish s))
  let ghostReset ← liftIO (runUnbound (StreamHandle.reset s 1))
  let ghostStop ← liftIO (runUnbound (StreamHandle.stopSending s 1))
  let obs1 ← observationOf client
  let tobs1 ← liftIO (ConnectionHandle.turnObservation client)
  liftIO (do
    ensureUnboundWrongLane "OWN1 unbound openStream" ghostOpen
    ensureUnboundWrongLane "OWN1 unbound acceptStream" ghostAccept
    ensureUnboundWrongLane "OWN1 unbound step" ghostStep
    ensureUnboundWrongLane "OWN1 unbound write" ghostWrite
    ensureUnboundWrongLane "OWN1 unbound flush" ghostFlush
    ensureUnboundWrongLane "OWN1 unbound read" ghostRead
    ensureUnboundWrongLane "OWN1 unbound finish" ghostFinish
    ensureUnboundWrongLane "OWN1 unbound reset" ghostReset
    ensureUnboundWrongLane "OWN1 unbound stopSending" ghostStop
    ensureEq "OWN1 wrong-lane attempts leave connection observation unchanged" obs0 obs1
    ensureEq "OWN1 wrong-lane attempts leave turn observation unchanged" tobs0 tobs1)
  let ownerHandle ← spawnOnLane e 0 (own1OwnerTask client s)
  let (ownerFlushRes, ownerOpenRes) ← awaitLane ownerHandle
  liftIO (do
    match ownerFlushRes with
    | .ok () => pure ()
    | .error error =>
        throw (IO.userError s!"OWN1 owner-lane flush failed: {reprStr error}")
    match ownerOpenRes with
    | .ok _ => pure ()
    | .error error =>
        throw (IO.userError s!"OWN1 owner-lane openStream failed: {reprStr error}"))
  let serverAccepted ← mustDriver "OWN1 server acceptStream"
    (ConnectionHandle.acceptStream serverConn)
  let received ← readAtLeast "OWN1 server read owner bytes" serverAccepted
    (bytesOf "owner").length 64
  liftIO (ensureEq "OWN1 server receives exactly the owner-lane bytes" (bytesOf "owner")
    received)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown client)
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown serverConn)
  let serverClose ← captureDriver (ServerHandle.close server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "OWN1 client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq "OWN1 server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "OWN1 server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "OWN1 no harness timers remain" (0 : Nat) pending)

private def own2Probe (client : ConnectionHandle) :
    LeanIn.Task.EAsync DriverError
      (Option OwnerLane × ConnectionObservation × TurnObservation ×
        Except DriverError StepOutput × TurnObservation) := do
  let lane1Opt ← OwnerLane.ofCurrent?
  let obs ← liftIOE (ConnectionHandle.observation client)
  let tobsBefore ← liftIOE (ConnectionHandle.turnObservation client)
  let stepRes ← captureE (ConnectionHandle.step client 0 [])
  let tobsAfter ← liftIOE (ConnectionHandle.turnObservation client)
  pure (lane1Opt, obs, tobsBefore, stepRes, tobsAfter)

private def own2WaitAction (client : ConnectionHandle) :
    LeanIn.Task.EAsync DriverError
      (Option OwnerLane × Except DriverError Unit) := do
  let lane1Opt ← OwnerLane.ofCurrent?
  let waitRes ← captureE (ConnectionHandle.waitEstablished client)
  pure (lane1Opt, waitRes)

private def own2WaitClosedAction (client : ConnectionHandle) :
    LeanIn.Task.EAsync DriverError (Option OwnerLane × Except DriverError Unit) := do
  let lane1Opt ← OwnerLane.ofCurrent?
  let waitRes ← captureE (ConnectionHandle.waitClosed client)
  pure (lane1Opt, waitRes)

private def own2CloseAction (client : ConnectionHandle) (application : Bool)
    (code : Nat) (reason : Quic.Bytes) :
    LeanIn.Task.EAsync DriverError
      (Option OwnerLane × Except DriverError Unit) := do
  let lane1Opt ← OwnerLane.ofCurrent?
  let action : LeanIn.Task.EAsync DriverError (Except DriverError Unit) :=
    if application then
      captureE (ConnectionHandle.closeApplication client code reason)
    else
      captureE (ConnectionHandle.close client code reason)
  let result ← action
  pure (lane1Opt, result)

private def own2ReadAction (client : ConnectionHandle) :
    LeanIn.Task.EAsync DriverError
      (Option OwnerLane × ConnectionObservation × TurnObservation) := do
  let lane1Opt ← OwnerLane.ofCurrent?
  let obs ← liftIOE (ConnectionHandle.observation client)
  let tobs ← liftIOE (ConnectionHandle.turnObservation client)
  pure (lane1Opt, obs, tobs)

private def own2ShutdownAction (client : ConnectionHandle) :
    LeanIn.Task.EAsync DriverError
      (Option OwnerLane × Except DriverError Unit) := do
  let lane1Opt ← OwnerLane.ofCurrent?
  let shut ← captureE (ConnectionHandle.shutdown client)
  pure (lane1Opt, shut)

private def own2Program (e : LeanIn.Runtime.Executor 256) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let lane0 ← currentLane
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "OWN2 Server.start" (Server.start (serverConfig clock files 2000))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config := clientConfig clock files serverAddr 2000
  let client ← mustDriver "OWN2 Client.startWithOptions"
    (Client.startWithOptions config {})
  let serverConn ← mustDriver "OWN2 ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "OWN2 client waitEstablished" (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "OWN2 server waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  settleEstablished client serverConn
  let observedOwnerLane ← liftIO (ConnectionHandle.ownerLane client)
  liftIO (ensure "OWN2 handle ownerLane matches the owner lane observed before start"
    (OwnerLane.same lane0 observedOwnerLane))
  let code := 0x41
  let reason := bytesOf "own2-first"
  let code2 := 0x42
  let reason2 := bytesOf "own2-second"
  let probeTask ← spawnOnLane e 1 (own2Probe client)
  let (lane1Opt, obs, tobsBefore, stepRes, tobsAfter) ← awaitLane probeTask
  liftIO (do
    ensureWorkerLane "OWN2 probe" lane1Opt observedOwnerLane
    ensureEq "OWN2 observation from worker 1 reports established"
      Quic.Connection.Engine.Status.established obs.status
    ensure "OWN2 turnObservation from worker 1 reports retained receive"
      tobsBefore.udpReceiveRetained
    ensure "OWN2 turnObservation from worker 1 reports owner turns"
      (tobsBefore.ownerTurns > 0)
    ensureWrongLane "OWN2 worker-1 step" stepRes
    ensureEq "OWN2 wrong-lane step leaves ownerTurns unchanged"
      tobsBefore.ownerTurns tobsAfter.ownerTurns
    ensureEq "OWN2 wrong-lane step leaves hookInvocations unchanged"
      tobsBefore.hookInvocations tobsAfter.hookInvocations)
  let waitTask ← spawnUnpinned e (own2WaitAction client)
  let (laneWaitOpt, waitRes) ← awaitLane waitTask
  liftIO (do
    ensureNoOwnerLane "OWN2 waitEstablished" laneWaitOpt
    ensureEq "OWN2 unpinned waitEstablished resolves .ok ()"
      (.ok () : Except DriverError Unit) waitRes)
  let closeTask ← spawnUnpinned e (own2CloseAction client false code reason)
  let (laneCloseOpt, closeRes) ← awaitLane closeTask
  liftIO (do
    ensureNoOwnerLane "OWN2 close" laneCloseOpt
    ensureEq "OWN2 unpinned close resolves .ok ()"
      (.ok () : Except DriverError Unit) closeRes)
  let closeAppTask ← spawnUnpinned e (own2CloseAction client true code2 reason2)
  let (laneCloseAppOpt, closeAppRes) ← awaitLane closeAppTask
  liftIO (do
    ensureNoOwnerLane "OWN2 closeApplication" laneCloseAppOpt
    ensureEq "OWN2 unpinned closeApplication while closing resolves .ok ()"
      (.ok () : Except DriverError Unit) closeAppRes)
  let readTask ← spawnUnpinned e (own2ReadAction client)
  let (laneReadOpt, obsAfterClose, tobsAfterClose) ← awaitLane readTask
  liftIO (do
    ensureNoOwnerLane "OWN2 read" laneReadOpt
    ensure "OWN2 client status is closing or closed after owner-routed close"
      (obsAfterClose.status == .closing || obsAfterClose.status == .closed)
    ensureEq "OWN2 closeApplication retains the first local close info"
      (some (closeInfoOf .local code reason)) obsAfterClose.closeInfo
    ensure "OWN2 turnObservation remains readable after close"
      (tobsAfterClose.ownerTurns >= tobsBefore.ownerTurns))
  let waitClosedTask ← spawnUnpinned e (own2WaitClosedAction client)
  let _ ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
  let (laneWaitClosedOpt, waitClosedRes) ← awaitLane waitClosedTask
  let obsClosed ← observationOf client
  liftIO (do
    ensureNoOwnerLane "OWN2 waitClosed" laneWaitClosedOpt
    ensureEq "OWN2 unpinned waitClosed resolves .ok () at the drain deadline"
      (.ok () : Except DriverError Unit) waitClosedRes
    ensureEq "OWN2 observation status closed after the drain deadline"
      Quic.Connection.Engine.Status.closed obsClosed.status
    ensureEq "OWN2 closed observation retains the first local close info"
      (some (closeInfoOf .local code reason)) obsClosed.closeInfo)
  let shut1Task ← spawnUnpinned e (own2ShutdownAction client)
  let (laneShut1Opt, shut1) ← awaitLane shut1Task
  let shut2Task ← spawnUnpinned e (own2ShutdownAction client)
  let (laneShut2Opt, shut2) ← awaitLane shut2Task
  let obsAfterShut ← observationOf client
  let tobsAfterShut ← liftIO (ConnectionHandle.turnObservation client)
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown serverConn)
  let serverClose ← captureDriver (ServerHandle.close server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureNoOwnerLane "OWN2 first shutdown" laneShut1Opt
    ensureNoOwnerLane "OWN2 second shutdown" laneShut2Opt
    ensureEq "OWN2 first unpinned shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) shut1
    ensureEq "OWN2 second unpinned shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) shut2
    ensureEq "OWN2 observation status stays closed after shutdown"
      Quic.Connection.Engine.Status.closed obsAfterShut.status
    ensure "OWN2 turnObservation after shutdown reports receive not retained"
      (!tobsAfterShut.udpReceiveRetained)
    ensureEq "OWN2 server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "OWN2 server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "OWN2 no harness timers remain" (0 : Nat) pending)

private def own3WaitAction (client : ConnectionHandle) :
    LeanIn.Task.EAsync DriverError (Option OwnerLane × Except DriverError Unit) := do
  let lane1Opt ← OwnerLane.ofCurrent?
  let waitRes ← captureE (ConnectionHandle.waitEstablished client)
  pure (lane1Opt, waitRes)

private def own3SecondWaitAction (client : ConnectionHandle) :
    LeanIn.Task.EAsync DriverError (Except DriverError Unit) :=
  captureE (ConnectionHandle.waitEstablished client)

private def own3UnpinnedAction (client : ConnectionHandle) :
    LeanIn.Task.EAsync DriverError
      (Option OwnerLane × ConnectionObservation × TurnObservation ×
        Except DriverError Unit × Except DriverError Unit × TurnObservation) := do
  let laneOpt ← OwnerLane.ofCurrent?
  let obs ← liftIOE (ConnectionHandle.observation client)
  let tobsBefore ← liftIOE (ConnectionHandle.turnObservation client)
  let waitRes ← captureE (ConnectionHandle.waitEstablished client)
  let shutdownRes ← captureE (ConnectionHandle.shutdown client)
  let tobsAfter ← liftIOE (ConnectionHandle.turnObservation client)
  pure (laneOpt, obs, tobsBefore, waitRes, shutdownRes, tobsAfter)

private def own3Program (e : LeanIn.Runtime.Executor 256) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let lane0 ← currentLane
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let wake ← liftIO (LeanIn.Runtime.SharedWake.new e 0)
  let attach1 ← liftIO (LeanIn.Runtime.SharedWake.attach wake)
  liftIO (do
    match attach1 with
    | .attached _ => pure ()
    | .refused reason =>
        throw (IO.userError s!"OWN3 pre-attach refused: {reprStr reason}"))
  let dummyConfig := clientConfig clock files (LeanIn.Runtime.loopback 9) 2000
  let preAttachResult ← captureDriver
    (Client.startWithOptions dummyConfig { ownerWake := some wake })
  liftIO (do
    match preAttachResult with
    | .error .ownerWakeUnavailable => pure ()
    | .error error =>
        throw (IO.userError s!"OWN3 duplicate wake attach: expected ownerWakeUnavailable, observed {reprStr error}")
    | .ok _ =>
        throw (IO.userError "OWN3 duplicate wake attach: expected ownerWakeUnavailable, observed .ok"))
  liftIO (LeanIn.Runtime.SharedWake.close wake)
  let server ← mustDriver "OWN3 Server.start" (Server.start (serverConfig clock files 2000))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config := clientConfig clock files serverAddr 2000
  let client ← mustDriver "OWN3 Client.startWithOptions"
    (Client.startWithOptions config { ownerWake := some wake })
  let observedOwnerLane ← liftIO (ConnectionHandle.ownerLane client)
  liftIO (ensure "OWN3 handle ownerLane matches the owner lane observed before start"
    (OwnerLane.same lane0 observedOwnerLane))
  let serverConn ← mustDriver "OWN3 ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let task1 ← spawnOnLane e 1 (own3WaitAction client)
  let task2 ← spawnOnLane e 1 (own3SecondWaitAction client)
  let (lane1Opt, waitRes1) ← awaitLane task1
  let waitRes2 ← awaitLane task2
  let obs ← observationOf client
  let tobs ← liftIO (ConnectionHandle.turnObservation client)
  liftIO (do
    match lane1Opt with
    | some lane1 =>
        ensure "OWN3 worker-1 lane differs from the owner lane"
          (!OwnerLane.same lane1 observedOwnerLane)
    | none =>
        throw (IO.userError "OWN3 worker-1 OwnerLane.ofCurrent? returned none")
    ensureEq "OWN3 worker-1 waitEstablished resolves .ok ()"
      (.ok () : Except DriverError Unit) waitRes1
    ensureEq "OWN3 second worker-1 waitEstablished resolves .ok ()"
      (.ok () : Except DriverError Unit) waitRes2
    ensureEq "OWN3 observation status established"
      Quic.Connection.Engine.Status.established obs.status
    ensure "OWN3 real session turns ran on the owner lane" (tobs.ownerTurns > 0)
    ensure "OWN3 receive is retained before shutdown" tobs.udpReceiveRetained)
  let unpinnedTask ← spawnUnpinned e (own3UnpinnedAction client)
  let (unpinnedLaneOpt, unpinnedObs, unpinnedTobsBefore, unpinnedWaitRes,
      unpinnedShutdownRes, unpinnedTobsAfter) ← awaitLane unpinnedTask
  liftIO (do
    ensureNoOwnerLane "OWN3 unpinned" unpinnedLaneOpt
    ensureEq "OWN3 unpinned observation status established"
      Quic.Connection.Engine.Status.established unpinnedObs.status
    ensure "OWN3 unpinned turnObservation reports retained receive"
      unpinnedTobsBefore.udpReceiveRetained
    ensure "OWN3 unpinned turnObservation reports owner turns"
      (unpinnedTobsBefore.ownerTurns > 0)
    ensureEq "OWN3 unpinned waitEstablished resolves .ok ()"
      (.ok () : Except DriverError Unit) unpinnedWaitRes
    ensureEq "OWN3 unpinned shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) unpinnedShutdownRes
    ensure "OWN3 unpinned turnObservation after shutdown reports receive not retained"
      (!unpinnedTobsAfter.udpReceiveRetained))
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown serverConn)
  let serverClose ← captureDriver (ServerHandle.close server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "OWN3 server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "OWN3 server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "OWN3 no harness timers remain" (0 : Nat) pending)

def group : CheckGroup :=
  { name := "contract/drv-owner1"
    cases := []
    ioCases :=
      [ checkIO "OWN1 owner-lane affinity and wrong-lane data refusal from another lane and absent identity"
          (runScenarioWithExecutor "OWN1" own1Program),
        checkIO "OWN2 owner-routed control and observation snapshots from an unpinned task"
          (runScenarioWithExecutor "OWN2" own2Program),
        checkIO "OWN3 SharedWake duplicate attach refusal, worker-1 wake, and unpinned-task owner-routed wake and shutdown"
          (runScenarioWithExecutor "OWN3" own3Program) ] }

end Owner
end Contracts
end QuicDriverCheck
