import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# LAPI — live turn API surface, option mutual exclusion, and request-turn operations

Behavior of the public `QuicDriver` S1 surface: the live turn types, snapshots, `TurnContext`
accessor/operation signatures, `TurnConfig` bounds and defaults, new `TurnEvent` constructors,
`TurnBatch` and `TurnObservation` fields, and `SessionOptions.liveHook`; `SessionOptions`
`hook`/`liveHook` mutual exclusion refusing before endpoint or session creation; and the
`ConnectionHandle`/`ClientControl` `requestTurn`/`requestTurnAt` owner-lane surface, wrong-lane
refusal, server-handle refusal, and preserved client `step` and teardown.
-/

namespace QuicDriverCheck
namespace Contracts
namespace LiveApi

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def sid1 : Quic.StreamId := ⟨1, by decide⟩

private def sid2 : Quic.StreamId := ⟨3, by decide⟩

private def allDistinct [BEq α] : List α → Bool
  | [] => true
  | head :: tail => !tail.contains head && allDistinct tail

private def currentLane : IOAsync OwnerLane := do
  match ← mustDriver "OwnerLane.ofCurrent?" OwnerLane.ofCurrent? with
  | some lane => pure lane
  | none => throw (.userError "OwnerLane.ofCurrent?: no owner lane on the caller lane")

/-! ## LAPI1 compile/type probes -/

private def probeConnection : TurnContext → IO ConnectionSnapshot :=
  TurnContext.connection

private def probeStreamIds : TurnContext → IO (List Quic.StreamId) :=
  TurnContext.streamIds

private def probeStreamSnapshot? :
    TurnContext → Quic.StreamId → IO (Option StreamSnapshot) :=
  TurnContext.streamSnapshot?

private def probeStreamHandle? :
    TurnContext → Quic.StreamId → IO (Option StreamHandle) :=
  TurnContext.streamHandle?

private def probeContextRequestTurn : TurnContext → IO Unit :=
  TurnContext.requestTurn

private def probeContextRequestTurnAt : TurnContext → Quic.Time → IO Unit :=
  TurnContext.requestTurnAt

private def probeOpen :
    TurnContext → Quic.StreamType → IO (StreamOp Quic.StreamId) :=
  TurnContext.«open»

private def probeAcceptStream : TurnContext → IO (StreamOp Quic.StreamId) :=
  TurnContext.acceptStream

private def probeTakeData :
    TurnContext → Quic.StreamId → Nat → IO TakeDataResult :=
  TurnContext.takeData

private def probeWrite :
    TurnContext → Quic.StreamId → ByteArray → Bool → IO (StreamOp WriteAccepted) :=
  TurnContext.write

private def probeWriteOwned :
    TurnContext → Quic.StreamId → Array ByteArray → Bool → IO (StreamOp WriteAccepted) :=
  TurnContext.writeOwned

private def probeFlush :
    TurnContext → Quic.StreamId → IO (Except DriverError Unit) :=
  TurnContext.flush

private def probeFinish :
    TurnContext → Quic.StreamId → IO (Except DriverError Unit) :=
  TurnContext.finish

private def probeReset :
    TurnContext → Quic.StreamId → Nat → IO (Except DriverError Unit) :=
  TurnContext.reset

private def probeStopSending :
    TurnContext → Quic.StreamId → Nat → IO (Except DriverError Unit) :=
  TurnContext.stopSending

private def probeCloseApplication :
    TurnContext → Nat → ByteArray → IO (Except DriverError Unit) :=
  TurnContext.closeApplication

private def probeCloseTransport :
    TurnContext → Nat → ByteArray → IO (Except DriverError Unit) :=
  TurnContext.closeTransport

private def probeLiveHook : LiveTurnHook := fun _ _ => pure (.ok ())

private def probeClientControlRequestTurn :
    ClientControl → LeanIn.Task.EAsync DriverError Unit :=
  ClientControl.requestTurn

private def probeClientControlRequestTurnAt :
    ClientControl → Quic.Time → LeanIn.Task.EAsync DriverError Unit :=
  ClientControl.requestTurnAt

private def probeHandleRequestTurn :
    ConnectionHandle → LeanIn.Task.EAsync DriverError Unit :=
  ConnectionHandle.requestTurn

private def probeHandleRequestTurnAt :
    ConnectionHandle → Quic.Time → LeanIn.Task.EAsync DriverError Unit :=
  ConnectionHandle.requestTurnAt

/-! ## LAPI1 value probes -/

private def allTurnWakes : List TurnWake :=
  [.network, .timer, .appWake, .readable, .credit, .connection]

private def allOpDeferCauses : List OpDeferCause :=
  [.streamFlowControl, .connectionFlowControl, .bufferCapacity, .streamLimit,
    .draining, .closed, .turnBudget]

private def streamOpSamples : List (StreamOp Nat) :=
  [.ok 5, .deferred .turnBudget, .refused .wrongLane]

private def streamOpTag : StreamOp Nat → Nat
  | .ok _ => 1
  | .deferred _ => 2
  | .refused _ => 3

private def writeAcceptedProbe : Bool :=
  ({ accepted := 5, finApplied := true } : WriteAccepted) ==
      { accepted := 5, finApplied := true } &&
    ({ accepted := 5, finApplied := true } : WriteAccepted) !=
      { accepted := 4, finApplied := true } &&
    ({ accepted := 5, finApplied := true } : WriteAccepted) !=
      { accepted := 5, finApplied := false }

private def takeDataResults : List TakeDataResult :=
  [ .data (ByteArray.mk #[1, 2]) true,
    .fin,
    .reset 7,
    .stopped 9,
    .closed .wrongLane,
    .empty ]

private def takeDataReprChecks : Bool :=
  reprStr (.empty : TakeDataResult) == "TakeDataResult.empty" &&
    reprStr (.fin : TakeDataResult) == "TakeDataResult.fin" &&
    reprStr (.reset 7 : TakeDataResult) == "TakeDataResult.reset 7" &&
    reprStr (.stopped 9 : TakeDataResult) == "TakeDataResult.stopped 9" &&
    reprStr (.closed .wrongLane : TakeDataResult) ==
      "TakeDataResult.closed DriverError.wrongLane" &&
    (reprStr (.data (ByteArray.mk #[1, 2]) true : TakeDataResult)).startsWith
      "TakeDataResult.data" &&
    allDistinct (takeDataResults.map reprStr)

private def connectionSnapshotProbe : ConnectionSnapshot :=
  { status := .established
    draining := false
    closed := false
    closeInfo := some (closeInfoOf .local 1 [0x61])
    idleDeadline := some 1234
    handshakeComplete := true
    handshakeConfirmed := true
    peerStreamsKnown := true
    sendCredit := 100
    localMaxData := 200
    peerMaxData := 300
    localMaxStreamsBidi := 4
    localMaxStreamsUni := 5
    peerMaxStreamsBidi := 6
    peerMaxStreamsUni := 7
    peerStreamCreditBidi := some 8
    peerStreamCreditUni := some 9
    availableBidiSlots := 10
    availableUniSlots := 11
    pendingStreamOpens := 12 }

private def connectionSnapshotOther : ConnectionSnapshot :=
  { connectionSnapshotProbe with pendingStreamOpens := 13 }

private def streamSnapshotProbe : StreamSnapshot :=
  { initiator := .client
    kind := .bidi
    localClosed := false
    peerClosed := false
    finSent := false
    finReceived := true
    finDelivered := false
    resetSent := none
    resetReceived := some 3
    stopSendingSent := some 4
    stopSendingReceived := none
    sendBuffered := 10
    sendBufferMax := 20
    writeCapacity := 10
    recvAvailable := 30
    finished := false
    closed := false }

private def streamSnapshotOther : StreamSnapshot :=
  { streamSnapshotProbe with recvAvailable := 31 }

private def newTurnEvents : List TurnEvent :=
  [ .streamOpened sid1 .bidi,
    .streamReadable sid1,
    .streamClosed sid1,
    .streamCredit sid1 100,
    .connectionCredit 200,
    .maxStreamsUpdated 4 5,
    .connectionDraining (some (closeInfoOf .local 1 [0x61])),
    .connectionDraining none ]

private def defaultTurnConfig : TurnConfig := {}

private def defaultSessionOptions : SessionOptions := {}

private def lap1StaticCases : List CheckCase :=
  [ checkBool "LAPI1 TurnWake values are constructible and distinct under BEq"
      (allDistinct allTurnWakes),
    checkBool "LAPI1 TurnWake Repr strings are distinct"
      (allDistinct (allTurnWakes.map reprStr)),
    checkBool "LAPI1 OpDeferCause values are constructible and distinct under BEq"
      (allDistinct allOpDeferCauses),
    checkBool "LAPI1 OpDeferCause Repr strings are distinct"
      (allDistinct (allOpDeferCauses.map reprStr)),
    checkEq "LAPI1 StreamOp variants construct and match their constructors"
      [1, 2, 3] (streamOpSamples.map streamOpTag),
    checkBool "LAPI1 StreamOp Repr strings are distinct"
      (allDistinct (streamOpSamples.map reprStr)),
    checkBool "LAPI1 WriteAccepted equality and inequality"
      writeAcceptedProbe,
    checkBool "LAPI1 TakeDataResult variants construct and Repr labels are exact"
      takeDataReprChecks,
    checkBool "LAPI1 ConnectionSnapshot constructs field-by-field with BEq and Repr"
      (connectionSnapshotProbe == connectionSnapshotProbe &&
        connectionSnapshotProbe != connectionSnapshotOther &&
        reprStr connectionSnapshotProbe != reprStr connectionSnapshotOther),
    checkBool "LAPI1 StreamSnapshot constructs field-by-field with BEq and Repr"
      (streamSnapshotProbe == streamSnapshotProbe &&
        streamSnapshotProbe != streamSnapshotOther &&
        reprStr streamSnapshotProbe != reprStr streamSnapshotOther),
    checkBool "LAPI1 new TurnEvent constructors are constructible and distinct under BEq"
      (newTurnEvents.length == 8 && allDistinct newTurnEvents),
    checkBool "LAPI1 new TurnEvent Repr strings are distinct"
      (allDistinct (newTurnEvents.map reprStr)),
    checkEq "LAPI1 TurnConfig default maxEventsPerTurn" (64 : Nat)
      defaultTurnConfig.maxEventsPerTurn,
    checkEq "LAPI1 TurnConfig default maxPacketsPerTurn" (16 : Nat)
      defaultTurnConfig.maxPacketsPerTurn,
    checkEq "LAPI1 TurnConfig default maxActionsPerTurn" (64 : Nat)
      defaultTurnConfig.maxActionsPerTurn,
    checkEq "LAPI1 TurnConfig default maxDataBytesPerTurn" (65536 : Nat)
      defaultTurnConfig.maxDataBytesPerTurn,
    checkEq "LAPI1 TurnConfig default maxWriteBytesPerTurn" (65536 : Nat)
      defaultTurnConfig.maxWriteBytesPerTurn,
    checkEq "LAPI1 TurnConfig default maxOpsPerTurn" (128 : Nat)
      defaultTurnConfig.maxOpsPerTurn,
    checkEq "LAPI1 TurnConfig default maxReadableStreamsPerTurn" (64 : Nat)
      defaultTurnConfig.maxReadableStreamsPerTurn,
    checkBool "LAPI1 SessionOptions default hook and liveHook are none"
      (defaultSessionOptions.hook.isNone && defaultSessionOptions.liveHook.isNone) ]

private def lap1Program : IOAsync Unit := do
  let lane ← currentLane
  let defaultBatch : TurnBatch :=
    { ownerLane := lane, now := 42, events := [], deferred := [] }
  let explicitBatch : TurnBatch :=
    { ownerLane := lane
      now := 43
      wakes := []
      events := []
      deferred := []
      readable := [] }
  let observation : TurnObservation := {}
  liftIO (do
    ensureEq "LAPI1 TurnBatch.wakes defaults to []"
      ([] : List TurnWake) defaultBatch.wakes
    ensureEq "LAPI1 TurnBatch.readable defaults to []"
      ([] : List Quic.StreamId) defaultBatch.readable
    ensureEq "LAPI1 TurnBatch explicit wakes field equals []"
      ([] : List TurnWake) explicitBatch.wakes
    ensureEq "LAPI1 TurnBatch explicit readable field equals []"
      ([] : List Quic.StreamId) explicitBatch.readable
    ensure "LAPI1 TurnBatch ownerLane matches the scenario lane"
      (OwnerLane.same explicitBatch.ownerLane lane)
    ensureEq "LAPI1 TurnObservation default liveHookInvocations" (0 : Nat)
      observation.liveHookInvocations
    ensureEq "LAPI1 TurnObservation default hookFailures" (0 : Nat)
      observation.hookFailures
    ensureEq "LAPI1 TurnObservation default lastHookError"
      (none : Option DriverError) observation.lastHookError
    ensureEq "LAPI1 TurnObservation default coalescedEmissions" (0 : Nat)
      observation.coalescedEmissions)

/-! ## LAPI2 — hook/liveHook mutual exclusion -/

private def pureHook : TurnHook := fun _ => { actions := [] }

private def liveHook : LiveTurnHook := fun _ _ => pure (.ok ())

private def unusableBindAddr : Std.Net.SocketAddress :=
  .v4 ⟨⟨#v[192, 0, 2, 1]⟩, 0⟩

private def expectStartRefusal {α : Type} (label : String) (expected : DriverError)
    (action : LeanIn.Task.EAsync DriverError α) : IOAsync Unit := do
  match ← captureDriver action with
  | .error error => liftIO (ensureEq label expected error)
  | .ok _ =>
      liftIO (throw (IO.userError
        s!"{label}: expected .error {reprStr expected}, observed .ok"))

private def lap2Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let validConfig := clientConfig clock files (LeanIn.Runtime.loopback 0) 2000
  let unusableConfig := { validConfig with bindAddr := unusableBindAddr }
  let bothOptions : SessionOptions :=
    { hook := some pureHook, liveHook := some liveHook }
  let expected : DriverError :=
    .invalidConfiguration "hook and liveHook are mutually exclusive"
  let pendingBefore ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  expectStartRefusal "LAPI2 both hook and liveHook on a valid bind config"
    expected (Client.startWithOptions validConfig bothOptions)
  expectStartRefusal "LAPI2 both hook and liveHook on an unusable bind config"
    expected (Client.startWithOptions unusableConfig bothOptions)
  let pendingAfter ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "LAPI2 rejected starts arm no harness timers" pendingBefore pendingAfter
    ensureEq "LAPI2 rejected starts leave no harness timers" (0 : Nat) pendingAfter)
  let server ← mustDriver "LAPI2 control Server.start"
    (Server.start (serverConfig clock files 2000))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let controlConfig := clientConfig clock files serverAddr 2000
  let client ← mustDriver "LAPI2 control Client.startWithOptions pure hook"
    (Client.startWithOptions controlConfig { hook := some pureHook, liveHook := none })
  let serverConn ← mustDriver "LAPI2 control ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "LAPI2 control client waitEstablished"
    (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "LAPI2 control server waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  settleEstablished client serverConn
  let obs ← observationOf client
  liftIO (ensureEq "LAPI2 control client reaches established status"
    Quic.Connection.Engine.Status.established obs.status)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown client)
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown serverConn)
  let serverClose ← captureDriver (ServerHandle.close server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "LAPI2 control client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq "LAPI2 control server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "LAPI2 control server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "LAPI2 no harness timers remain" (0 : Nat) pending)

/-! ## LAPI3 — requestTurn/requestTurnAt owner-lane surface -/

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

private def runUnbound {α : Type} (action : LeanIn.Task.EAsync DriverError α) :
    IO (Option (Except DriverError α)) := do
  let cancel ← LeanIn.Task.Cancel.new
  let resultRef ← IO.mkRef (none : Option (Except DriverError α))
  let ctx := LeanIn.Task.Ctx.unbound cancel (fun _ => pure ())
  action.step (fun result _ => resultRef.set (some result)) ctx
  resultRef.get

private def lap3Worker (client : ConnectionHandle) (deadline : Quic.Time) :
    LeanIn.Task.EAsync DriverError
      (Option OwnerLane × Except DriverError Unit × Except DriverError Unit) := do
  let laneOpt ← OwnerLane.ofCurrent?
  let turnRes ← captureE (ConnectionHandle.requestTurn client)
  let turnAtRes ← captureE (ConnectionHandle.requestTurnAt client deadline)
  pure (laneOpt, turnRes, turnAtRes)

private def lap3Unbound (client : ConnectionHandle) (deadline : Quic.Time) :
    LeanIn.Task.EAsync DriverError
      (Except DriverError Unit × Except DriverError Unit) := do
  let turnRes ← captureE (ConnectionHandle.requestTurn client)
  let turnAtRes ← captureE (ConnectionHandle.requestTurnAt client deadline)
  pure (turnRes, turnAtRes)

private def lap3Owner (hc : LeanIn.Runtime.HarnessClock) (client serverConn : ConnectionHandle)
    (deadline : Quic.Time) :
    LeanIn.Task.EAsync DriverError
      (Option OwnerLane × Except DriverError Unit × Except DriverError Unit ×
        Except DriverError Unit × Except DriverError Unit × Nat × Nat × Nat × Nat) := do
  let laneOpt ← OwnerLane.ofCurrent?
  let nowBefore ← liftIOE (LeanIn.Runtime.HarnessClock.now hc)
  let pendingBefore ← liftIOE (LeanIn.Runtime.HarnessClock.pending hc)
  let turnRes ← captureE (ConnectionHandle.requestTurn client)
  let turnAtRes ← captureE (ConnectionHandle.requestTurnAt client deadline)
  let nowAfter ← liftIOE (LeanIn.Runtime.HarnessClock.now hc)
  let pendingAfter ← liftIOE (LeanIn.Runtime.HarnessClock.pending hc)
  let serverTurn ← captureE (ConnectionHandle.requestTurn serverConn)
  let serverTurnAt ← captureE (ConnectionHandle.requestTurnAt serverConn deadline)
  pure (laneOpt, turnRes, turnAtRes, serverTurn, serverTurnAt,
    nowBefore, nowAfter, pendingBefore, pendingAfter)

private def lap3Program (e : LeanIn.Runtime.Executor 256) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let lane0 ← currentLane
  let pair ← establishPair hc files 2000
  let client := pair.client
  let serverConn := pair.serverConn
  let server := pair.server
  settleEstablished client serverConn
  let deadline : Quic.Time := 1000000
  let idleStep ← captureDriver (ConnectionHandle.step client deadline [])
  liftIO (do
    match idleStep with
    | .ok output =>
        ensureEq "LAPI3 client step still resolves an idle turn"
          false output.hookInvoked
    | .error error =>
        throw (IO.userError s!"LAPI3 client step failed: {reprStr error}"))
  let obsBeforeWrong ← observationOf client
  let tobsBeforeWrong ← liftIO (ConnectionHandle.turnObservation client)
  let workerTask ← spawnOnLane e 1 (lap3Worker client deadline)
  let (workerLaneOpt, workerTurn, workerTurnAt) ← awaitLane workerTask
  liftIO (do
    match workerLaneOpt with
    | some workerLane =>
        ensure "LAPI3 worker-1 lane differs from the owner lane"
          (!OwnerLane.same workerLane lane0)
    | none =>
        throw (IO.userError "LAPI3 worker-1 OwnerLane.ofCurrent? returned none")
    ensureEq "LAPI3 worker-1 requestTurn refuses .wrongLane"
      (.error .wrongLane : Except DriverError Unit) workerTurn
    ensureEq "LAPI3 worker-1 requestTurnAt refuses .wrongLane"
      (.error .wrongLane : Except DriverError Unit) workerTurnAt)
  let unboundTurn ← liftIO (runUnbound (ConnectionHandle.requestTurn client))
  let unboundTurnAt ← liftIO (runUnbound (ConnectionHandle.requestTurnAt client deadline))
  liftIO (do
    match unboundTurn with
    | some (.error .wrongLane) => pure ()
    | some (.error error) =>
        throw (IO.userError
          s!"LAPI3 unbound requestTurn: expected .error wrongLane, observed {reprStr error}")
    | some (.ok _) =>
        throw (IO.userError "LAPI3 unbound requestTurn: expected .error wrongLane, observed .ok")
    | none =>
        throw (IO.userError "LAPI3 unbound requestTurn: expected immediate result, observed none")
    match unboundTurnAt with
    | some (.error .wrongLane) => pure ()
    | some (.error error) =>
        throw (IO.userError
          s!"LAPI3 unbound requestTurnAt: expected .error wrongLane, observed {reprStr error}")
    | some (.ok _) =>
        throw (IO.userError "LAPI3 unbound requestTurnAt: expected .error wrongLane, observed .ok")
    | none =>
        throw (IO.userError "LAPI3 unbound requestTurnAt: expected immediate result, observed none"))
  let obsAfterWrong ← observationOf client
  let tobsAfterWrong ← liftIO (ConnectionHandle.turnObservation client)
  liftIO (do
    ensureEq "LAPI3 wrong-lane requests leave connection observation unchanged"
      obsBeforeWrong obsAfterWrong
    ensureEq "LAPI3 wrong-lane requests leave turn observation unchanged"
      tobsBeforeWrong tobsAfterWrong)
  let ownerTask ← spawnOnLane e 0 (lap3Owner hc client serverConn deadline)
  let (ownerLaneOpt, ownerTurn, ownerTurnAt, serverTurn, serverTurnAt,
      nowBefore, nowAfter, pendingBefore, pendingAfter) ← awaitLane ownerTask
  liftIO (do
    match ownerLaneOpt with
    | some ownerLane =>
        ensure "LAPI3 owner task lane matches the owner lane"
          (OwnerLane.same ownerLane lane0)
    | none =>
        throw (IO.userError "LAPI3 owner task OwnerLane.ofCurrent? returned none")
    ensureEq "LAPI3 owner-lane requestTurn resolves .ok ()"
      (.ok () : Except DriverError Unit) ownerTurn
    ensureEq "LAPI3 owner-lane requestTurnAt resolves .ok ()"
      (.ok () : Except DriverError Unit) ownerTurnAt
    ensureEq "LAPI3 owner-lane requests require no clock advance" nowBefore nowAfter
    ensureEq "LAPI3 owner-lane requests require no timer arm or retire"
      pendingBefore pendingAfter
    ensureEq "LAPI3 server-accepted connection requestTurn refuses typed invalidConfiguration"
      (.error (.invalidConfiguration
        "ConnectionHandle.requestTurn is only supported for client connection handles") :
        Except DriverError Unit) serverTurn
    ensureEq "LAPI3 server-accepted connection requestTurnAt refuses typed invalidConfiguration"
      (.error (.invalidConfiguration
        "ConnectionHandle.requestTurnAt is only supported for client connection handles") :
        Except DriverError Unit) serverTurnAt)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown client)
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown serverConn)
  let serverClose ← captureDriver (ServerHandle.close server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "LAPI3 client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq "LAPI3 server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "LAPI3 server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "LAPI3 no harness timers remain" (0 : Nat) pending)

def group : CheckGroup :=
  { name := "contract/drv-live-api1"
    cases := lap1StaticCases
    ioCases :=
      [ checkIO "LAPI1 TurnBatch and TurnObservation defaults with public probe signatures"
          (runScenario "LAPI1" lap1Program),
        checkIO "LAPI2 hook and liveHook mutual exclusion refuses before endpoint or session creation"
          (runScenario "LAPI2" lap2Program),
        checkIO "LAPI3 requestTurn and requestTurnAt owner-lane, wrong-lane, and server-handle outcomes"
          (runScenarioWithExecutor "LAPI3" lap3Program) ] }

end LiveApi
end Contracts
end QuicDriverCheck
