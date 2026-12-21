import QuicDriver.Types
import QuicDriver.Bridge
import QuicDriver.Turn
import QuicDriver.Stream
import LeaninQuic.Endpoint
import LeaninQuic.Driver
import LeanIn
import LeanIn.Net.Udp
import LeanIn.Runtime.LaneHandoff.Mpsc
import LeanIn.Runtime.LaneHandoff.MpscControl

/-!
# Owner-lane client session actor and stream state

The client connection runs as a serialized owner-lane actor over a bounded multi-producer
control/data handoff (`LaneHandoff.Mpsc` drained by `MpscControl.turn`). The owner lane is the
lane that called `Client.start`: the actor, its retained owner-lane select arms (one submitted
UDP receive, one submitted mailbox wake, and an absolute engine-deadline arm under
`Runtime.selectOwner`), and the deterministic step seam all run there. Data operations are
owner-lane only; lifecycle commands and observation reads may arrive from any task.

Shareable handle ownership: `ConnectionHandle` is a shareable opaque token. Per-handle close
state is idempotent through each stream local's `closed`/`localClosed` flags; endpoint close,
native TLS session free, and wake retirement each happen exactly once on the owner lane through
their once-guards, and observations remain readable after close. `close` and `closeApplication`
are idempotent while live. Concurrent and repeated client `shutdown` callers from any lane share
one owner-lane teardown, enqueue at most one shutdown request, wait for that teardown to complete
before settling, and observe its outcome: `.ok ()` when teardown succeeds, or the typed failure
preserved when endpoint close or loop failure fails teardown. No caller returns `.ok ()` before
teardown completes, and teardown never closes or frees twice.

This module's public surface is the minimal cross-module façade: opaque `ClientControl` with
its owner-lane session operations, and the opaque operation-free `StreamLocal` token passed
between client operations. All shared state records and helpers are file-private; `Loop.lean`
keeps its own private copies for the server path.

Wake attachment, owner-lane arm submission and selection, and retirement are file-private
helpers in this module; the SESS seam in `Turn.lean` exposes only `SessionOptions.ownerWake`.
-/

namespace QuicDriver

open StreamCore

/-! ## Shared driver helpers -/

private def liftIO {ε α : Type} (action : IO α) : LeanIn.Task.EAsync ε α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO action)

private def liftIOEndpoint {α : Type} (action : IO α) :
    LeanIn.Task.EAsync DriverError α :=
  ⟨fun k ctx => do
    try
      let value ← action
      k (.ok value) ctx
    catch error =>
      k (.error (.endpoint (toString error))) ctx⟩

/-- Run a LeanIn typed-error operation and keep its typed outcome as a value. -/
private def captureNet {α : Type} (action : LeanIn.Task.EAsync LeanIn.Net.Error α) :
    LeanIn.Task.EAsync DriverError (Except LeanIn.Net.Error α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

/-- Run a typed-error operation and keep its typed outcome as a value. -/
private def captureEAsync {ε α : Type} (action : LeanIn.Task.EAsync ε α) :
    LeanIn.Task.EAsync DriverError (Except ε α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def loopFailureWithCloseResult (error : DriverError)
    (closeResult : Except LeanIn.Net.Error Unit) : DriverError :=
  match closeResult with
  | .ok () => error
  | .error closeError =>
      .endpoint
        s!"{reprStr error}; endpoint close failed: {reprStr (DriverError.transport closeError)}"

/-- Resolve waiter continuations through the captured strict owner route (falling back to the
local route only when no owner route is recorded, as on a startup refusal), so an owner-lane
continuation stays on the owner lane. -/
private def resolvePushE :
    LeanIn.Task.EAsync DriverError (LeanIn.Task.Item → BaseIO Unit) :=
  ⟨fun k ctx =>
    match ctx.ownerWake? with
    | some push =>
        k (.ok (fun item => do
          let _ ← push item
          pure ())) ctx
    | none =>
        k (.ok (fun item => do
          ctx.resume item)) ctx⟩

private def awaitResult {α : Type} (join : LeanIn.Task.Join (Except DriverError α)) :
    LeanIn.Task.EAsync DriverError α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady join ctx (fun result ctx' =>
    match result with
    | .ok value => k (.ok value) ctx'
    | .error error => k (.error error) ctx')⟩

private def resolveJoinWithPush {α : Type} (r : LeanIn.Task.Join (Except DriverError α))
    (result : Except DriverError α) : LeanIn.Task.EAsync DriverError Unit := do
  let push ← resolvePushE
  liftIO (LeanIn.Task.Join.resolveFirst r push result)

/-- Preserve engine refusals as typed driver errors; an engine report that the stream is
absent maps to the driver's closed-stream refusal. -/
private def mapEngineError : Quic.ConnectionError → DriverError
  | .streamNotFound => .streamClosed
  | error => .engine error

/-- Convert an application error code to its QUIC varint representation; a code outside the
varint range is refused with the pure codec's overflow error. -/
private def varintOfCode (code : Nat) : Except DriverError Quic.Varint :=
  match Quic.Varint.ofNat? code with
  | .ok value => .ok value
  | .error error => .error (.engine (.codec error))

/-- Waiter groups failed together when a connection or loop stops. -/
private structure WaiterGroups where
  unitJoins : List (LeanIn.Task.Join (Except DriverError Unit)) := []
  connectionJoins : List (LeanIn.Task.Join (Except DriverError Nat)) := []
  streamJoins : List (LeanIn.Task.Join (Except DriverError Quic.StreamId)) := []
  readJoins : List (LeanIn.Task.Join (Except DriverError ReadResult)) := []
  locals : List StreamLocal := []

/-- Engine stream notifications collected from one transition's action list. -/
private structure StreamSignals where
  accepted : List Quic.StreamId := []
  datas : List (Quic.StreamId × Quic.Bytes × Bool) := []
  resets : List (Quic.StreamId × Nat) := []
  stops : List (Quic.StreamId × Nat) := []

private structure Counters where
  datagramsSent : Nat := 0
  datagramsReceived : Nat := 0
  bytesSent : Nat := 0
  bytesReceived : Nat := 0

private def observationOf (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters)
    (pendingOpens : Nat := 0) : ConnectionObservation :=
  let (creditBidi, creditUni) := StreamCore.peerStreamCredits driver.state
  { status := driver.state.status
    handshakeComplete := driver.state.handshakeComplete
    handshakeConfirmed := driver.state.handshakeConfirmed
    closeInfo := driver.state.closeInfo
    datagramsSent := counters.datagramsSent
    datagramsReceived := counters.datagramsReceived
    bytesSent := counters.bytesSent
    bytesReceived := counters.bytesReceived
    peerStreamCreditBidi := creditBidi
    peerStreamCreditUni := creditUni
    pendingStreamOpens := pendingOpens }

private def driverOf (state : Quic.Connection.Engine.State Bridge.Trace)
    (peerAddr : Option Std.Net.SocketAddress)
    (actions : List Quic.Connection.Engine.Action) :
    LeaninQuic.DriverState Bridge.Trace :=
  let effects : LeaninQuic.Effects := { actions := actions }
  let deadline :=
    match effects.armTimerDeadline with
    | some armed => some armed
    | none => state.nextDeadline
  { state := state, peerAddr := peerAddr, deadline := deadline }

private structure ProcessedActions where
  counters : Counters
  closed? : Option Quic.Connection.Engine.CloseInfo := none
  signals : StreamSignals := {}

private partial def processActionsAux (send : Bool) (endpoint : LeaninQuic.Endpoint)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters)
    (closed? : Option Quic.Connection.Engine.CloseInfo) (signals : StreamSignals)
    (actions : List Quic.Connection.Engine.Action) :
    LeanIn.Task.EAsync DriverError ProcessedActions := do
  match actions with
  | [] => pure { counters := counters, closed? := closed?, signals := signals }
  | action :: rest =>
      match action with
      | .sendDatagram bytes =>
          if !send then
            processActionsAux send endpoint driver counters closed? signals rest
          else
            match driver.peerAddr with
            | none =>
                throw (.endpoint "connection has no peer address for sendDatagram")
            | some target =>
                let payload := ByteArray.mk bytes.toArray
                match ← captureNet (endpoint.sendTo payload target) with
                | .ok () =>
                    processActionsAux send endpoint driver
                      { counters with
                          datagramsSent := counters.datagramsSent + 1
                          bytesSent := counters.bytesSent + bytes.length }
                      closed? signals rest
                | .error error => throw (.transport error)
      | .connectionClosed info =>
          processActionsAux send endpoint driver counters (some info) signals rest
      | .armTimer _ =>
          processActionsAux send endpoint driver counters closed? signals rest
      | .streamAccepted sid =>
          processActionsAux send endpoint driver counters closed?
            { signals with accepted := signals.accepted ++ [sid] } rest
      | .streamData sid data fin =>
          processActionsAux send endpoint driver counters closed?
            { signals with datas := signals.datas ++ [(sid, data, fin)] } rest
      | .streamReset sid code =>
          processActionsAux send endpoint driver counters closed?
            { signals with resets := signals.resets ++ [(sid, code.value)] } rest
      | .streamStopped sid code =>
          processActionsAux send endpoint driver counters closed?
            { signals with stops := signals.stops ++ [(sid, code.value)] } rest

private def processActions (endpoint : LeaninQuic.Endpoint)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters)
    (actions : List Quic.Connection.Engine.Action) :
    LeanIn.Task.EAsync DriverError ProcessedActions :=
  processActionsAux true endpoint driver counters none {} actions

private def processActionsDry (endpoint : LeaninQuic.Endpoint)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters)
    (actions : List Quic.Connection.Engine.Action) :
    LeanIn.Task.EAsync DriverError ProcessedActions :=
  processActionsAux false endpoint driver counters none {} actions

/-! ## File-private wake and owner-lane arm helpers -/

private structure WakeAttachment where
  target : LeanIn.Runtime.LaneHandoff.WakeTarget
  registration? : Option LeanIn.Runtime.WakeRegistration := none

private def tryIO {α : Type} (action : IO α) :
    LeanIn.Task.EAsync DriverError (Except IO.Error α) :=
  ⟨fun k ctx => do
    try
      let value ← action
      k (.ok (.ok value)) ctx
    catch error =>
      k (.ok (.error error)) ctx⟩

private def captureOwnerWake? :
    LeanIn.Task.Async
      (Option (LeanIn.Task.Item → BaseIO LeanIn.Sched.Executor.PinnedAdmission)) :=
  ⟨fun k ctx => k ctx.ownerWake? ctx⟩

private def strictTarget
    (push : LeanIn.Task.Item → BaseIO LeanIn.Sched.Executor.PinnedAdmission) :
    LeanIn.Runtime.LaneHandoff.WakeTarget :=
  { ownerPush := some push, fallback := fun _ => pure () }

private def attachOwnerWake (q : LeanIn.Runtime.LaneHandoff.Mpsc)
    (ownerWake : Option LeanIn.Runtime.SharedWake) :
    LeanIn.Task.EAsync DriverError WakeAttachment := do
  let (registration?, target) ←
    match ownerWake with
    | some sharedWake =>
        match ← tryIO (LeanIn.Runtime.SharedWake.attach sharedWake) with
        | .error _ => throw .ownerWakeUnavailable
        | .ok (.refused _) => throw .ownerWakeUnavailable
        | .ok (.attached registration) =>
            pure (some registration,
              LeanIn.Runtime.WakeRegistration.target registration)
    | none =>
        let captured ← LeanIn.Task.EAsync.ofAsync captureOwnerWake?
        match captured with
        | some push => pure (none, strictTarget push)
        | none => throw .ownerWakeUnavailable
  match ← tryIO (LeanIn.Runtime.LaneHandoff.Mpsc.attachOwner q target) with
  | .ok () => pure { target := target, registration? := registration? }
  | .error _ =>
      match registration? with
      | some registration =>
          let _ ← tryIO (LeanIn.Runtime.WakeRegistration.close registration)
          pure ()
      | none => pure ()
      throw .ownerWakeRefused

private def retireWake (attachment : WakeAttachment) : IO Unit :=
  match attachment.registration? with
  | some registration => LeanIn.Runtime.WakeRegistration.close registration
  | none => pure ()

/-- Deliver one payload-free wake item through the strict owner route, with no mailbox post
and no wait for a reply. -/
private def wakeOwnerRoute (attachment : WakeAttachment) : IO Unit := do
  let item := LeanIn.Task.Item.ofAction (pure ())
  let _ ← attachment.target.deliver item
  pure ()

/-- One owner-lane select arm outcome for the client session actor. -/
private inductive ClientArm where
  | received (result : Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom)
  | mailbox (ready : LeanIn.Runtime.LaneHandoff.OwnerReady)
  | deadline
  | deadlineRefused (refusal : LeanIn.Runtime.OwnerArmRefusal)

/-- A retained owner-lane engine-deadline arm. Its submitted operation runs an absolute
`SelectArm.deadline` under `Runtime.selectOwner` once and keeps the timer armed across every
losing receive/mailbox arm and actor turn until it fires, its deadline is replaced, or the
session retires it. -/
private structure DeadlineArm where
  atNanos : Quic.Time
  slot : LeanIn.Runtime.Submitted (Except LeanIn.Runtime.OwnerArmRefusal Unit)
  cancelToken : IO.Ref (Option LeanIn.Task.Cancel)
  cancelled : IO.Ref Bool

/-- Retained submitted owner-lane arms: still-unconsumed UDP receive, mailbox-wake and
engine-deadline slots survive losing arms and command turns unchanged. -/
private structure ClientArms where
  recv? : Option (LeanIn.Runtime.Submitted
    (Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom)) := none
  mail? : Option (LeanIn.Runtime.Submitted
    LeanIn.Runtime.LaneHandoff.OwnerReady) := none
  deadline? : Option DeadlineArm := none

/-! ## Session control data -/

private inductive Resolution where
  | unit (join : LeanIn.Task.Join (Except DriverError Unit))
      (result : Except DriverError Unit)
  | stream (join : LeanIn.Task.Join (Except DriverError Quic.StreamId))
      (result : Except DriverError Quic.StreamId)
  | read (join : LeanIn.Task.Join (Except DriverError ReadResult))
      (result : Except DriverError ReadResult)

private inductive ControlMsg where
  | datagram (bytes : Quic.Bytes)
  | receiveClosed
  | receiveError (error : LeanIn.Net.Error)
  | timerExpired
  | waitEstablished (reply : LeanIn.Task.Join (Except DriverError Unit))
  | waitClosed (reply : LeanIn.Task.Join (Except DriverError Unit))
  | closeConnection (application : Bool) (code : Nat) (reason : Quic.Bytes)
      (reply : LeanIn.Task.Join (Except DriverError Unit))
  | shutdown

private inductive DataMsg where
  | openStream (kind : Quic.StreamType) (token : Nat)
      (reply : LeanIn.Task.Join (Except DriverError Quic.StreamId))
  | withdrawOpen (token : Nat)
      (reply : LeanIn.Task.Join (Except DriverError Unit))
  | acceptStream (reply : LeanIn.Task.Join (Except DriverError Quic.StreamId))
  | flushStream (sid : Quic.StreamId)
      (reply : LeanIn.Task.Join (Except DriverError Unit))
  | finishStream (sid : Quic.StreamId)
      (reply : LeanIn.Task.Join (Except DriverError Unit))
  | resetStream (sid : Quic.StreamId) (code : Nat)
      (reply : LeanIn.Task.Join (Except DriverError Unit))
  | stopSending (sid : Quic.StreamId) (code : Nat)
      (reply : LeanIn.Task.Join (Except DriverError Unit))
  | readStream (sid : Quic.StreamId) (maxBytes : Nat) (token : Nat)
      (reply : LeanIn.Task.Join (Except DriverError ReadResult))
  | withdrawRead (sid : Quic.StreamId) (token : Nat)
      (reply : LeanIn.Task.Join (Except DriverError Unit))

private structure SharedState where
  observation : ConnectionObservation := {}
  turnObservation : TurnObservation := {}
  stopped : Bool := false
  stopping : Bool := false
  shutdownRequested : Bool := false
  failure : Option DriverError := none
  tlsFreed : Bool := false
  endpointClosed : Bool := false
  wakeRetired : Bool := false
  overflowControl : List ControlMsg := []
  overflowData : List DataMsg := []

private structure CoreState where
  driver : LeaninQuic.DriverState Bridge.Trace
  counters : Counters := {}
  observation : ConnectionObservation := {}
  streams : StreamSideState := {}
  establishedWaiters : List (LeanIn.Task.Join (Except DriverError Unit)) := []
  closedWaiters : List (LeanIn.Task.Join (Except DriverError Unit)) := []
  turnState : TurnState := TurnState.empty
  pendingResolutions : List Resolution := []
  pendingTurnEvents : List TurnEvent := []
  turnEventsAccum : List TurnEvent := []
  stepPendingEvents : Nat := 0
  appWakePending : Bool := false
  appDeadline : Option Quic.Time := none

namespace ClientControl

private structure Impl where
  queue : LeanIn.Runtime.LaneHandoff.Mpsc
  ownerLane : OwnerLane
  hook : Option TurnHook
  turnConfig : TurnConfig
  wake : WakeAttachment
  clock : LeanIn.Runtime.Clock
  crypto : Quic.CryptoPrimitives
  endpoint : LeaninQuic.Endpoint
  bridge : Bridge.Context
  shared : Std.Mutex SharedState
  core : Std.Mutex CoreState
  guard : Std.Mutex Bool
  arms : Std.Mutex ClientArms
  shutdownCell : LeanIn.Task.Join (Except DriverError Unit)
  maxSendBufferBytes : Nat
  maxPendingOpens : Nat

private structure Spec where
  ty : Type
  ofImpl : Impl → ty
  toImpl : ty → Impl

private def specImpl : Spec where
  ty := Impl
  ofImpl := id
  toImpl := id

private opaque spec : Spec := specImpl

end ClientControl

/-- Opaque owner-lane client session control and its minimal cross-module operation façade.
No public constructor, field, or eliminator exposes its queue, wake route, engine state, or
mutable counters. -/
def ClientControl : Type := (ClientControl.spec).ty

namespace ClientControl

private def ofImpl (impl : Impl) : ClientControl := (spec).ofImpl impl
private def toImpl (control : ClientControl) : Impl := (spec).toImpl control

private def recordResolution (control : ClientControl) (r : Resolution) : IO Unit :=
  (toImpl control).core.atomically do
    modify fun st => { st with pendingResolutions := st.pendingResolutions ++ [r] }

private def recordTurnEvent (control : ClientControl) (ev : TurnEvent) : IO Unit :=
  (toImpl control).core.atomically do
    modify fun st => { st with turnEventsAccum := st.turnEventsAccum ++ [ev] }

private def recordPendingTurnEvent (control : ClientControl) (ev : TurnEvent) : IO Unit :=
  (toImpl control).core.atomically do
    modify fun st => { st with pendingTurnEvents := st.pendingTurnEvents ++ [ev] }

private def eventsOfSignals (signals : StreamSignals) : List TurnEvent :=
  (signals.accepted.map fun sid => TurnEvent.streamAccepted sid)
    ++ (signals.datas.map fun (sid, data, fin) => TurnEvent.streamData sid data fin)
    ++ (signals.resets.map fun (sid, code) => TurnEvent.streamReset sid code)
    ++ (signals.stops.map fun (sid, code) => TurnEvent.streamStopped sid code)

private def recordSignalsCurrent (control : ClientControl) (signals : StreamSignals) : IO Unit := do
  for ev in eventsOfSignals signals do
    recordTurnEvent control ev

private def recordSignalsPending (control : ClientControl) (signals : StreamSignals) : IO Unit := do
  for ev in eventsOfSignals signals do
    recordPendingTurnEvent control ev

private def appendUnitResolution (control : ClientControl)
    (join : LeanIn.Task.Join (Except DriverError Unit))
    (result : Except DriverError Unit) : IO Unit :=
  recordResolution control (.unit join result)

private def appendStreamResolution (control : ClientControl)
    (join : LeanIn.Task.Join (Except DriverError Quic.StreamId))
    (result : Except DriverError Quic.StreamId) : IO Unit :=
  recordResolution control (.stream join result)

private def appendReadResolution (control : ClientControl)
    (join : LeanIn.Task.Join (Except DriverError ReadResult))
    (result : Except DriverError ReadResult) : IO Unit :=
  recordResolution control (.read join result)

private def resolveResolution (r : Resolution) : LeanIn.Task.EAsync DriverError Unit := do
  match r with
  | .unit join result => resolveJoinWithPush join result
  | .stream join result => resolveJoinWithPush join result
  | .read join result => resolveJoinWithPush join result

private def flushResolutions (control : ClientControl) : LeanIn.Task.EAsync DriverError Unit := do
  let rs ← liftIO ((toImpl control).core.atomically do
    let st ← get
    set { st with pendingResolutions := [] }
    pure st.pendingResolutions)
  for r in rs do
    resolveResolution r

private def isStopped (control : ClientControl) : IO Bool :=
  (toImpl control).shared.atomically do
    let st ← get
    pure (st.stopped || st.stopping)

private def readCore (control : ClientControl) : IO CoreState :=
  (toImpl control).core.atomically do pure (← get)

private def updateSharedObservation (control : ClientControl)
    (obs : ConnectionObservation) : IO Unit :=
  (toImpl control).shared.atomically do
    modify fun st => { st with observation := obs }

private def mergeTurnObservation (control : ClientControl)
    (stepObs : TurnObservation) : IO TurnObservation :=
  (toImpl control).shared.atomically do
    let st ← get
    let merged : TurnObservation :=
      { stepObs with
          udpReceivesStarted := st.turnObservation.udpReceivesStarted
          udpReceiveRetained := st.turnObservation.udpReceiveRetained }
    set { st with turnObservation := merged }
    pure merged

private def updateUdpTurnObservation (control : ClientControl) (startedInc : Nat)
    (retained : Bool) : IO Unit :=
  (toImpl control).shared.atomically do
    let st ← get
    let to := st.turnObservation
    set { st with
          turnObservation :=
            { to with
                udpReceivesStarted := to.udpReceivesStarted + startedInc
                udpReceiveRetained := retained } }

private def offerEvent (control : ClientControl) (msg : ControlMsg) : IO Unit :=
  (toImpl control).shared.atomically do
    let st ← get
    if st.stopped || st.stopping then pure ()
    else
      let outcome ← liftM
        (LeanIn.Runtime.LaneHandoff.Mpsc.tryOfferControl (toImpl control).queue msg :
          BaseIO LeanIn.Runtime.LaneHandoff.OfferOutcome)
      match outcome with
      | .accepted => pure ()
      | .full => set { st with overflowControl := st.overflowControl ++ [msg] }
      | .closed => pure ()

private def enqueueControlRaw (control : ClientControl) (msg : ControlMsg) :
    LeanIn.Task.EAsync DriverError (Except DriverError Unit) := do
  let outcome ← liftIO ((toImpl control).shared.atomically do
    let st ← get
    if st.stopped || st.stopping then
      pure (Except.error (st.failure.getD .handleClosed))
    else
      let outcome ← liftM
        (LeanIn.Runtime.LaneHandoff.Mpsc.tryOfferControl (toImpl control).queue msg :
          BaseIO LeanIn.Runtime.LaneHandoff.OfferOutcome)
      match outcome with
      | .accepted => pure (Except.ok ())
      | .closed => pure (Except.error (st.failure.getD .handleClosed))
      | .full =>
          set { st with overflowControl := st.overflowControl ++ [msg] }
          pure (Except.ok ()))
  pure outcome

private def enqueueDataRaw (control : ClientControl) (msg : DataMsg) :
    LeanIn.Task.EAsync DriverError (Except DriverError Unit) := do
  let outcome ← liftIO ((toImpl control).shared.atomically do
    let st ← get
    if st.stopped || st.stopping then
      pure (Except.error (st.failure.getD .handleClosed))
    else
      let outcome ← liftM
        (LeanIn.Runtime.LaneHandoff.Mpsc.tryOffer (toImpl control).queue msg :
          BaseIO LeanIn.Runtime.LaneHandoff.OfferOutcome)
      match outcome with
      | .accepted => pure (Except.ok ())
      | .closed => pure (Except.error (st.failure.getD .handleClosed))
      | .full =>
          set { st with overflowData := st.overflowData ++ [msg] }
          pure (Except.ok ()))
  pure outcome

private def takeOverflow (control : ClientControl) (maxControl maxData : Nat) :
    IO (List ControlMsg × List DataMsg) :=
  (toImpl control).shared.atomically do
    let st ← get
    let controlTake := st.overflowControl.take maxControl
    let controlRest := st.overflowControl.drop maxControl
    let dataTake := st.overflowData.take maxData
    let dataRest := st.overflowData.drop maxData
    set { st with overflowControl := controlRest, overflowData := dataRest }
    pure (controlTake, dataTake)

private def hasOverflow (control : ClientControl) : IO Bool :=
  (toImpl control).shared.atomically do
    let st ← get
    pure (!st.overflowControl.isEmpty || !st.overflowData.isEmpty)

private def stoppingFlag (control : ClientControl) : IO Bool := isStopped control

private def applyClientSignals (control : ClientControl) (signals : StreamSignals) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  for (sid, code) in signals.resets do
    let (found?, reads) ← liftIO (impl.core.atomically do
      let st ← get
      let streams := st.streams
      let reads := streams.pendingReads.filter (fun entry => entry.sid == sid)
      let remaining := streams.pendingReads.filter (fun entry => entry.sid != sid)
      set { st with
            streams := { streams with
              pendingReads := remaining
              resets := StreamSideState.appendCode streams.resets sid code } }
      pure (streams.findLocal? sid, reads.map (fun entry => entry.reply)))
    match found? with
    | some streamLocal => liftIO (streamLocal.markReset code)
    | none => pure ()
    for join in reads do
      liftIO (appendReadResolution control join (.ok (.reset code)))
  for (sid, code) in signals.stops do
    let (found?, reads) ← liftIO (impl.core.atomically do
      let st ← get
      let streams := st.streams
      let reads := streams.pendingReads.filter (fun entry => entry.sid == sid)
      let remaining := streams.pendingReads.filter (fun entry => entry.sid != sid)
      set { st with
            streams := { streams with
              pendingReads := remaining
              stops := StreamSideState.appendCode streams.stops sid code } }
      pure (streams.findLocal? sid, reads.map (fun entry => entry.reply)))
    match found? with
    | some streamLocal => liftIO (streamLocal.markStopped code)
    | none => pure ()
    for join in reads do
      liftIO (appendReadResolution control join (.ok (.stopped code)))

private def publishObservation (control : ClientControl)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let (obs, waiters) ← liftIO (impl.core.atomically do
    let st ← get
    let obs := observationOf driver counters (AdmissionQueue.depth st.streams.pendingOpens)
    let established := obs.status == .established
    let ws := if established then st.establishedWaiters else []
    set { st with
          observation := obs
          establishedWaiters := if established then [] else st.establishedWaiters }
    pure (obs, ws))
  liftIO (updateSharedObservation control obs)
  for join in waiters do
    liftIO (appendUnitResolution control join (.ok ()))

private def refreshObservation (control : ClientControl) :
    LeanIn.Task.EAsync DriverError Unit := do
  let (driver, counters) ← liftIO ((toImpl control).core.atomically do
    let st ← get
    pure (st.driver, st.counters))
  publishObservation control driver counters

private def failConnectionWaiters (control : ClientControl) (error : DriverError) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let (groups, locals) ← liftIO (impl.core.atomically do
    let st ← get
    let streams := st.streams
    let groups : WaiterGroups :=
      { unitJoins := st.establishedWaiters
        streamJoins := streams.pendingAccepts ++ AdmissionQueue.replies streams.pendingOpens
        readJoins := streams.pendingReads.map (fun entry => entry.reply)
        locals := streams.locals.map Prod.snd }
    set { st with
          establishedWaiters := []
          streams := { streams with
                        pendingAccepts := []
                        pendingReads := []
                        pendingOpens := AdmissionQueue.empty } }
    pure (groups, groups.locals))
  for streamLocal in locals do
    if error == .idleTimeout then
      liftIO (streamLocal.markIdleTimeout)
    else
      liftIO (streamLocal.markConnectionClosed)
  for join in groups.unitJoins do
    liftIO (appendUnitResolution control join (.error error))
  for join in groups.streamJoins do
    liftIO (appendStreamResolution control join (.error error))
  for join in groups.readJoins do
    liftIO (appendReadResolution control join (.error error))

private def notifyClosed (control : ClientControl) : LeanIn.Task.EAsync DriverError Unit := do
  let waiters ← liftIO ((toImpl control).core.atomically do
    let st ← get
    let ws := st.closedWaiters
    set { st with closedWaiters := [] }
    pure ws)
  for join in waiters do
    liftIO (appendUnitResolution control join (.ok ()))

private def freeTlsOnce (control : ClientControl) : IO Unit := do
  let impl := toImpl control
  let should ← impl.shared.atomically do
    let st ← get
    if st.tlsFreed then pure false
    else
      set { st with tlsFreed := true }
      pure true
  if should then Bridge.freeSession impl.bridge else pure ()

private def closeEndpointOnce (control : ClientControl) :
    LeanIn.Task.EAsync DriverError (Except LeanIn.Net.Error Unit) := do
  let impl := toImpl control
  let should ← liftIO (impl.shared.atomically do
    let st ← get
    if st.endpointClosed then pure false
    else
      set { st with endpointClosed := true }
      pure true)
  if should then captureNet impl.endpoint.close else pure (.ok ())

private def retireWakeOnce (control : ClientControl) : IO Unit := do
  let impl := toImpl control
  let should ← impl.shared.atomically do
    let st ← get
    if st.wakeRetired then pure false
    else
      set { st with wakeRetired := true }
      pure true
  if should then retireWake impl.wake else pure ()

private def applyClientEffects (control : ClientControl)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters)
    (actions : List Quic.Connection.Engine.Action) (performSends : Bool) :
    LeanIn.Task.EAsync DriverError (Counters × StreamSignals) := do
  let impl := toImpl control
  let processed ←
    if performSends then processActions impl.endpoint driver counters actions
    else processActionsDry impl.endpoint driver counters actions
  liftIO (impl.core.atomically do
    modify fun st => { st with driver := driver, counters := processed.counters })
  applyClientSignals control processed.signals
  if processed.closed?.isSome || driver.state.status == .closed then
    let cause := connectionCloseError processed.closed? driver.state.closeInfo
    failConnectionWaiters control cause
  publishObservation control driver processed.counters
  if driver.state.status == .closed then
    liftIO (freeTlsOnce control)
    notifyClosed control
  pure (processed.counters, processed.signals)

/-! ## Owner-lane arm submission and teardown -/

private def readArms (control : ClientControl) : IO ClientArms :=
  (toImpl control).arms.atomically do pure (← get)

private def updateArms (control : ClientControl)
    (f : ClientArms → ClientArms) : IO Unit :=
  (toImpl control).arms.atomically do
    modify fun current => f current

private def ensureRecvArm (control : ClientControl) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let arms ← liftIO (readArms control)
  match arms.recv? with
  | some _ => pure ()
  | none =>
      let controls : LeanIn.Net.Udp.RecvFromControls :=
        { maxSize := 65536, deadline := none, stop := none }
      match ← captureEAsync
          (LeanIn.Runtime.Submitted.start (impl.endpoint.recvFromWith? impl.clock controls)) with
      | .ok slot =>
          liftIO (do
            updateArms control fun current => { current with recv? := some slot }
            updateUdpTurnObservation control 1 true)
      | .error refusal =>
          throw (.invalidConfiguration
            s!"client receive owner-lane arm refused: {reprStr refusal}")

private def ensureMailArm (control : ClientControl) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let arms ← liftIO (readArms control)
  match arms.mail? with
  | some _ => pure ()
  | none =>
      match ← captureEAsync
          (LeanIn.Runtime.Submitted.start
            (LeanIn.Runtime.LaneHandoff.Mpsc.awaitOwner impl.queue)) with
      | .ok slot =>
          liftIO (updateArms control fun current => { current with mail? := some slot })
      | .error refusal =>
          throw (.invalidConfiguration
            s!"client mailbox owner-lane arm refused: {reprStr refusal}")

/-- Retire the retained engine-deadline arm, cancelling its owner-lane select so its timer
marker is withdrawn without affecting the other retained arms. -/
private def retireDeadlineArm (control : ClientControl) : IO Unit := do
  let old? ← (toImpl control).arms.atomically do
    let st ← get
    set { st with deadline? := none }
    pure st.deadline?
  match old? with
  | none => pure ()
  | some arm =>
      arm.cancelled.set true
      match ← arm.cancelToken.get with
      | some token =>
          LeanIn.Task.Cancel.cancel token
      | none => pure ()

/-- Start one retained deadline arm for an absolute engine deadline. The submitted operation
runs `selectOwner` over an absolute `SelectArm.deadline` arm alone, so a losing outer
receive/mailbox arm never withdraws the engine timer; cancellation of its select withdraws
the timer when the deadline changes or the session tears down. -/
private def startDeadlineArm (control : ClientControl) (atNanos : Quic.Time) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let clock := impl.clock
  let cancelToken ← liftIO (IO.mkRef (none : Option LeanIn.Task.Cancel))
  let cancelled ← liftIO (IO.mkRef false)
  let action : LeanIn.Task.Async (Except LeanIn.Runtime.OwnerArmRefusal Unit) :=
    ⟨fun k ctx => do
      cancelToken.set (some ctx.cancel)
      if ← cancelled.get then
        LeanIn.Task.Cancel.cancel ctx.cancel
      (LeanIn.Runtime.selectOwner
        (LeanIn.Runtime.SelectArm.deadline clock atNanos ClientArm.deadline) [] :
          LeanIn.Task.EAsync LeanIn.Runtime.OwnerArmRefusal ClientArm).step
        (fun result ctx' =>
          k (match result with
            | .ok _ => .ok ()
            | .error refusal => .error refusal) ctx') ctx⟩
  match ← captureEAsync (LeanIn.Runtime.Submitted.start action) with
  | .error refusal =>
      throw (.invalidConfiguration
        s!"client deadline owner-lane arm refused: {reprStr refusal}")
  | .ok slot =>
      liftIO (updateArms control fun current =>
        { current with
            deadline? := some
              { atNanos := atNanos, slot := slot,
                cancelToken := cancelToken, cancelled := cancelled } })

/-- Keep exactly the retained deadline arm for the current engine deadline: keep an unchanged
armed slot, retire an obsolete one, and start one when the engine now has a deadline. -/
private def syncDeadlineArm (control : ClientControl) (deadline? : Option Quic.Time) :
    LeanIn.Task.EAsync DriverError Unit := do
  let arms ← liftIO (readArms control)
  match deadline?, arms.deadline? with
  | none, none => pure ()
  | none, some _ =>
      liftIO (retireDeadlineArm control)
  | some atNanos, some arm =>
      if arm.atNanos == atNanos then
        pure ()
      else
        liftIO (retireDeadlineArm control)
        startDeadlineArm control atNanos
  | some atNanos, none =>
      startDeadlineArm control atNanos

/-- Consume and release one retained submitted receive after endpoint close so teardown
settles only once the accepted receive has completed. -/
private def awaitRetainedReceive (control : ClientControl) :
    LeanIn.Task.EAsync DriverError Unit := do
  let slot? ← liftIO ((toImpl control).arms.atomically do
    let st ← get
    set { st with recv? := none }
    pure st.recv?)
  match slot? with
  | none => pure ()
  | some slot =>
      match ← captureEAsync (LeanIn.Runtime.selectOwner
          (LeanIn.Runtime.SelectArm.submitted slot ClientArm.received) []) with
      | .ok _ => pure ()
      | .error refusal =>
          throw (.invalidConfiguration
            s!"client receive owner-lane teardown refused: {reprStr refusal}")

/-! ## Queue drains and stop teardown -/

private def resolveControlWithError (control : ClientControl) (msg : ControlMsg)
    (error : DriverError) : IO Unit :=
  match msg with
  | .waitEstablished reply => appendUnitResolution control reply (.error error)
  | .waitClosed reply => appendUnitResolution control reply (.error error)
  | .closeConnection _ _ _ reply => appendUnitResolution control reply (.error error)
  | .shutdown => pure ()
  | .datagram _ | .receiveClosed | .receiveError _ | .timerExpired => pure ()

private def resolveDataWithError (control : ClientControl) (msg : DataMsg)
    (error : DriverError) : IO Unit :=
  match msg with
  | .openStream _ _ reply => appendStreamResolution control reply (.error error)
  | .withdrawOpen _ reply => appendUnitResolution control reply (.error error)
  | .acceptStream reply => appendStreamResolution control reply (.error error)
  | .flushStream _ reply => appendUnitResolution control reply (.error error)
  | .finishStream _ reply => appendUnitResolution control reply (.error error)
  | .resetStream _ _ reply => appendUnitResolution control reply (.error error)
  | .stopSending _ _ reply => appendUnitResolution control reply (.error error)
  | .readStream _ _ _ reply => appendReadResolution control reply (.error error)
  | .withdrawRead _ _ reply => appendUnitResolution control reply (.error error)

private def failWaitersAndDrain (control : ClientControl) (error : DriverError) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let (groups, locals) ← liftIO (impl.core.atomically do
    let st ← get
    let streams := st.streams
    let groups : WaiterGroups :=
      { unitJoins := st.establishedWaiters ++ st.closedWaiters
        streamJoins := streams.pendingAccepts ++ AdmissionQueue.replies streams.pendingOpens
        readJoins := streams.pendingReads.map (fun entry => entry.reply)
        locals := streams.locals.map Prod.snd }
    set { st with
          establishedWaiters := []
          closedWaiters := []
          streams := { streams with
                        pendingAccepts := []
                        pendingReads := []
                        pendingOpens := AdmissionQueue.empty } }
    pure (groups, groups.locals))
  for streamLocal in locals do
    liftIO (streamLocal.markClosed)
  for join in groups.unitJoins do
    liftIO (appendUnitResolution control join (.error error))
  for join in groups.streamJoins do
    liftIO (appendStreamResolution control join (.error error))
  for join in groups.readJoins do
    liftIO (appendReadResolution control join (.error error))
  let (overflowC, overflowD) ← liftIO (impl.shared.atomically do
    let st ← get
    let oc := st.overflowControl
    let od := st.overflowData
    set { st with overflowControl := [], overflowData := [] }
    pure (oc, od))
  for msg in overflowC do
    liftIO (resolveControlWithError control msg error)
  for msg in overflowD do
    liftIO (resolveDataWithError control msg error)
  let mut goC := true
  while goC do
    match ← liftIO (LeanIn.Runtime.LaneHandoff.Mpsc.takeControl (γ := ControlMsg) impl.queue) with
    | .item msg =>
        liftIO (resolveControlWithError control msg error)
    | .empty => goC := false
    | .closed => goC := false
  let mut goD := true
  while goD do
    match ← liftIO (LeanIn.Runtime.LaneHandoff.Mpsc.takeDataBatch (α := DataMsg) impl.queue 64) with
    | .batch items =>
        for msg in items do
          liftIO (resolveDataWithError control msg error)
    | .empty => goD := false
    | .closed => goD := false

private def beginShutdown (control : ClientControl) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  liftIO (impl.shared.atomically do
    let st ← get
    set { st with
          stopping := true
          stopped := true
          failure := some .handleClosed
          turnObservation := { st.turnObservation with udpReceiveRetained := false } })
  liftIO (retireDeadlineArm control)
  let closeResult ← closeEndpointOnce control
  awaitRetainedReceive control
  liftIO (freeTlsOnce control)
  failWaitersAndDrain control .handleClosed
  liftIO (LeanIn.Runtime.LaneHandoff.Mpsc.destroy impl.queue)
  liftIO (retireWakeOnce control)
  let outcome : Except DriverError Unit :=
    match closeResult with
    | .ok () => .ok ()
    | .error error => .error (.transport error)
  liftIO (appendUnitResolution control (toImpl control).shutdownCell outcome)

private def failLoop (control : ClientControl) (error : DriverError) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  liftIO (impl.shared.atomically do
    let st ← get
    set { st with
          stopping := true
          turnObservation := { st.turnObservation with udpReceiveRetained := false } })
  liftIO (retireDeadlineArm control)
  let closeResult ← closeEndpointOnce control
  let reported := loopFailureWithCloseResult error closeResult
  liftIO (impl.shared.atomically do
    let st ← get
    set { st with
          stopped := true
          failure := some reported })
  awaitRetainedReceive control
  liftIO (freeTlsOnce control)
  failWaitersAndDrain control reported
  liftIO (LeanIn.Runtime.LaneHandoff.Mpsc.destroy impl.queue)
  liftIO (retireWakeOnce control)
  liftIO (appendUnitResolution control (toImpl control).shutdownCell (.error reported))
  flushResolutions control

/-! ## Engine event and command processing -/

private def processPacketEngine (control : ClientControl) (now : Quic.Time)
    (bytes : Quic.Bytes) (performSends : Bool) (toCurrent : Bool) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let (driver, counters) ← liftIO (impl.core.atomically do
    let st ← get
    let c := { st.counters with
      datagramsReceived := st.counters.datagramsReceived + 1
      bytesReceived := st.counters.bytesReceived + bytes.length }
    set { st with counters := c }
    pure (st.driver, c))
  match ← liftIO (Bridge.step impl.bridge impl.crypto now driver.state (.receiveDatagram bytes)) with
  | .error error =>
      match error with
      | .engine _ => publishObservation control driver counters
      | _ => throw error
  | .ok (state', actions) =>
      let driver' := driverOf state' driver.peerAddr actions
      let (_, signals) ← applyClientEffects control driver' counters actions performSends
      liftIO (if toCurrent then recordSignalsCurrent control signals
              else recordSignalsPending control signals)

private def processTimerEngine (control : ClientControl) (now : Quic.Time)
    (performSends : Bool) (toCurrent : Bool) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let (driver, counters) ← liftIO (impl.core.atomically do
    let st ← get
    pure (st.driver, st.counters))
  match ← liftIO (Bridge.step impl.bridge impl.crypto now driver.state .timerExpired) with
  | .error error => throw error
  | .ok (state', actions) =>
      let driver' := driverOf state' driver.peerAddr actions
      let (_, signals) ← applyClientEffects control driver' counters actions performSends
      liftIO (if toCurrent then recordSignalsCurrent control signals
              else recordSignalsPending control signals)

private def registerEstablished (control : ClientControl)
    (reply : LeanIn.Task.Join (Except DriverError Unit)) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let stopped ← liftIO (isStopped control)
  let outcome ← liftIO (impl.core.atomically do
    let st ← get
    let status := st.observation.status
    if status == .established then
      pure (some (.ok () : Except DriverError Unit))
    else if stopped then
      pure (some (.error .handleClosed))
    else if status == .closing || status == .closed then
      pure (some (.error (.engine .connectionClosed)))
    else
      set { st with establishedWaiters := reply :: st.establishedWaiters }
      pure (none : Option (Except DriverError Unit)))
  match outcome with
  | some result => liftIO (appendUnitResolution control reply result)
  | none => pure ()

private def registerClosed (control : ClientControl)
    (reply : LeanIn.Task.Join (Except DriverError Unit)) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let stopped ← liftIO (isStopped control)
  let outcome ← liftIO (impl.core.atomically do
    let st ← get
    let status := st.observation.status
    if status == .closed then
      pure (some (.ok () : Except DriverError Unit))
    else if stopped then
      pure (some (.error .handleClosed))
    else
      set { st with closedWaiters := reply :: st.closedWaiters }
      pure (none : Option (Except DriverError Unit)))
  match outcome with
  | some result => liftIO (appendUnitResolution control reply result)
  | none => pure ()

private def handleCloseRequest (control : ClientControl) (now : Quic.Time)
    (application : Bool) (code : Nat) (reason : Quic.Bytes)
    (reply : LeanIn.Task.Join (Except DriverError Unit)) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let (driver, counters) ← liftIO (impl.core.atomically do
    let st ← get
    pure (st.driver, st.counters))
  if driver.state.status == .closing || driver.state.status == .closed then
    liftIO (appendUnitResolution control reply (.ok ()))
  else
    let event : Quic.Connection.Engine.Event :=
      if application then .closeApplication code reason
      else .close code reason
    match ← liftIO (Bridge.step impl.bridge impl.crypto now driver.state event) with
    | .error error =>
        match error with
        | .engine _ =>
            liftIO (appendUnitResolution control reply (.error error))
        | _ =>
            liftIO (appendUnitResolution control reply (.error error))
            throw error
    | .ok (state', actions) =>
        let driver' := driverOf state' driver.peerAddr actions
        let (_, signals) ← applyClientEffects control driver' counters actions true
        liftIO (recordSignalsCurrent control signals)
        liftIO (appendUnitResolution control reply (.ok ()))

private def enqueuePendingOpen (control : ClientControl) (token : Nat)
    (kind : Quic.StreamType)
    (reply : LeanIn.Task.Join (Except DriverError Quic.StreamId)) : IO Bool :=
  (toImpl control).core.atomically do
    let st ← get
    match AdmissionQueue.enqueueBounded st.streams.pendingOpens
        (toImpl control).maxPendingOpens
        { token := token, kind := kind, reply := reply } with
    | some queue =>
        set { st with streams := { st.streams with pendingOpens := queue } }
        pure true
    | none => pure false

private def handleDataMsg (control : ClientControl) (now : Quic.Time)
    (msg : DataMsg) : LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  match msg with
  | .openStream kind token reply =>
      let (driver, counters, queueEmpty, peerKnown) ← liftIO (impl.core.atomically do
        let st ← get
        pure (st.driver, st.counters,
          AdmissionQueue.isEmpty st.streams.pendingOpens,
          st.driver.state.peerTransportParameters.isSome))
      if !queueEmpty then
        if ← liftIO (enqueuePendingOpen control token kind reply) then
          refreshObservation control
        else
          liftIO (appendStreamResolution control reply (.error .admissionFull))
      else
        match ← liftIO (Bridge.step impl.bridge impl.crypto now driver.state (.openStream kind)) with
        | .error error =>
            let mapped := match error with | .engine cause => mapEngineError cause | other => other
            match error with
            | .engine (.stream .streamLimitExceeded) =>
                if peerKnown then
                  if ← liftIO (enqueuePendingOpen control token kind reply) then
                    refreshObservation control
                  else
                    liftIO (appendStreamResolution control reply (.error .admissionFull))
                else
                  liftIO (appendStreamResolution control reply (.error mapped))
            | .engine _ =>
                liftIO (appendStreamResolution control reply (.error mapped))
            | _ =>
                liftIO (appendStreamResolution control reply (.error mapped))
                throw error
        | .ok (state', actions) =>
            let driver' := driverOf state' driver.peerAddr actions
            let (_, signals) ← applyClientEffects control driver' counters actions true
            liftIO (recordSignalsCurrent control signals)
            let result : Except DriverError Quic.StreamId :=
              match signals.accepted with
              | sid :: _ => .ok sid
              | [] => .error (.engine .invalidState)
            liftIO (appendStreamResolution control reply result)
  | .withdrawOpen token reply =>
      let removed ← liftIO (impl.core.atomically do
        let st ← get
        let (queue, found) := AdmissionQueue.removeToken st.streams.pendingOpens token
        if found.isSome then
          set { st with streams := { st.streams with pendingOpens := queue } }
          pure true
        else
          pure false)
      if removed then
        refreshObservation control
      liftIO (appendUnitResolution control reply (.ok ()))
  | .acceptStream reply =>
      liftIO (impl.core.atomically do
        let st ← get
        let streams := st.streams
        set { st with streams := { streams with
              pendingAccepts := streams.pendingAccepts ++ [reply] } })
  | .flushStream sid reply =>
      match ← liftIO (impl.core.atomically do pure (StreamSideState.findLocal? (← get).streams sid)) with
      | none =>
          liftIO (appendUnitResolution control reply (.error .handleClosed))
      | some streamLocal =>
          match ← liftIO (streamLocal.flushSnapshot) with
          | .error error => liftIO (appendUnitResolution control reply (.error error))
          | .ok none => liftIO (appendUnitResolution control reply (.ok ()))
          | .ok (some data) =>
              let (driver, counters) ← liftIO (impl.core.atomically do
                let st ← get
                pure (st.driver, st.counters))
              match ← liftIO (Bridge.step impl.bridge impl.crypto now driver.state
                  (.writeStream sid data false)) with
              | .error error =>
                  let mapped := match error with | .engine cause => mapEngineError cause | other => other
                  liftIO (appendUnitResolution control reply (.error mapped))
                  match error with
                  | .engine _ => pure ()
                  | _ => throw error
              | .ok (state', actions) =>
                  let driver' := driverOf state' driver.peerAddr actions
                  let (_, signals) ← applyClientEffects control driver' counters actions true
                  liftIO (recordSignalsCurrent control signals)
                  liftIO (streamLocal.clearFlush data)
                  liftIO (appendUnitResolution control reply (.ok ()))
  | .finishStream sid reply =>
      match ← liftIO (impl.core.atomically do pure (StreamSideState.findLocal? (← get).streams sid)) with
      | none =>
          liftIO (appendUnitResolution control reply (.error .handleClosed))
      | some streamLocal =>
          match ← liftIO streamLocal.flushSnapshot with
          | .error error => liftIO (appendUnitResolution control reply (.error error))
          | .ok snapshot =>
              let (driver, counters) ← liftIO (impl.core.atomically do
                let st ← get
                pure (st.driver, st.counters))
              let event : Quic.Connection.Engine.Event :=
                match snapshot with
                | some data => .writeStream sid data true
                | none => .finishStream sid
              match ← liftIO (Bridge.step impl.bridge impl.crypto now driver.state event) with
              | .error error =>
                  let mapped := match error with | .engine cause => mapEngineError cause | other => other
                  liftIO (appendUnitResolution control reply (.error mapped))
                  match error with
                  | .engine _ => pure ()
                  | _ => throw error
              | .ok (state', actions) =>
                  let driver' := driverOf state' driver.peerAddr actions
                  let (_, signals) ← applyClientEffects control driver' counters actions true
                  liftIO (recordSignalsCurrent control signals)
                  match snapshot with
                  | some data => liftIO (streamLocal.clearFlush data)
                  | none => pure ()
                  liftIO (appendUnitResolution control reply (.ok ()))
  | .resetStream sid code reply =>
      let terminal ← liftIO (impl.core.atomically do
        pure (StreamSideState.terminal? (← get).streams sid))
      match terminal with
      | some (.reset peerCode) =>
          liftIO (appendUnitResolution control reply (.error (.streamReset peerCode)))
      | some (.stopped peerCode) =>
          liftIO (appendUnitResolution control reply (.error (.streamStopped peerCode)))
      | _ =>
          match varintOfCode code with
          | .error error => liftIO (appendUnitResolution control reply (.error error))
          | .ok varint =>
              let (driver, counters) ← liftIO (impl.core.atomically do
                let st ← get
                pure (st.driver, st.counters))
              match ← liftIO (Bridge.step impl.bridge impl.crypto now driver.state
                  (.resetStream sid varint)) with
              | .error error =>
                  let mapped := match error with | .engine cause => mapEngineError cause | other => other
                  liftIO (appendUnitResolution control reply (.error mapped))
                  match error with
                  | .engine _ => pure ()
                  | _ => throw error
              | .ok (state', actions) =>
                  let driver' := driverOf state' driver.peerAddr actions
                  let (_, signals) ← applyClientEffects control driver' counters actions true
                  liftIO (recordSignalsCurrent control signals)
                  match ← liftIO (impl.core.atomically do
                      pure (StreamSideState.findLocal? (← get).streams sid)) with
                  | some streamLocal => liftIO streamLocal.clearBuffer
                  | none => pure ()
                  liftIO (appendUnitResolution control reply (.ok ()))
  | .stopSending sid code reply =>
      let terminal ← liftIO (impl.core.atomically do
        pure (StreamSideState.terminal? (← get).streams sid))
      match terminal with
      | some (.reset peerCode) =>
          liftIO (appendUnitResolution control reply (.error (.streamReset peerCode)))
      | some (.stopped peerCode) =>
          liftIO (appendUnitResolution control reply (.error (.streamStopped peerCode)))
      | _ =>
          match varintOfCode code with
          | .error error => liftIO (appendUnitResolution control reply (.error error))
          | .ok varint =>
              let (driver, counters) ← liftIO (impl.core.atomically do
                let st ← get
                pure (st.driver, st.counters))
              match ← liftIO (Bridge.step impl.bridge impl.crypto now driver.state
                  (.stopSending sid varint)) with
              | .error error =>
                  let mapped := match error with | .engine cause => mapEngineError cause | other => other
                  liftIO (appendUnitResolution control reply (.error mapped))
                  match error with
                  | .engine _ => pure ()
                  | _ => throw error
              | .ok (state', actions) =>
                  let driver' := driverOf state' driver.peerAddr actions
                  let (_, signals) ← applyClientEffects control driver' counters actions true
                  liftIO (recordSignalsCurrent control signals)
                  liftIO (appendUnitResolution control reply (.ok ()))
  | .readStream sid maxBytes token reply =>
      let terminal ← liftIO (impl.core.atomically do
        pure (StreamSideState.terminal? (← get).streams sid))
      match terminal with
      | some result =>
          liftIO (appendReadResolution control reply (.ok result))
      | none =>
          let (driver, counters) ← liftIO (impl.core.atomically do
            let st ← get
            pure (st.driver, st.counters))
          match ← liftIO (Bridge.step impl.bridge impl.crypto now driver.state
              (.readStream sid maxBytes)) with
          | .error error =>
              let mapped := match error with | .engine cause => mapEngineError cause | other => other
              liftIO (appendReadResolution control reply (.error mapped))
              match error with
              | .engine _ => pure ()
              | _ => throw error
          | .ok (state', actions) =>
              let driver' := driverOf state' driver.peerAddr actions
              let (_, signals) ← applyClientEffects control driver' counters actions true
              liftIO (recordSignalsCurrent control signals)
              match signals.datas.find? (fun entry => entry.1 == sid) with
              | some (_, data, fin) =>
                  if data.length > 0 || fin || maxBytes == 0 then
                    liftIO (appendReadResolution control reply (.ok (.data data fin)))
                  else
                    liftIO (impl.core.atomically do
                      let st ← get
                      let streams := st.streams
                      let id := streams.nextReadId
                      set { st with streams := { streams with
                            nextReadId := id + 1
                            pendingReads := streams.pendingReads ++
                              [({ id := id, sid := sid, token := token,
                                  maxBytes := maxBytes, reply := reply } :
                                PendingStreamRead)] } })
              | none =>
                  liftIO (impl.core.atomically do
                    let st ← get
                    let streams := st.streams
                    let id := streams.nextReadId
                    set { st with streams := { streams with
                          nextReadId := id + 1
                          pendingReads := streams.pendingReads ++
                            [({ id := id, sid := sid, token := token,
                                maxBytes := maxBytes, reply := reply } :
                              PendingStreamRead)] } })
  | .withdrawRead sid token reply =>
      liftIO (impl.core.atomically do
        let st ← get
        let streams := st.streams
        set { st with streams := { streams with
              pendingReads := streams.pendingReads.filter
                (fun entry => !(entry.sid == sid && entry.token == token)) } })
      liftIO (appendUnitResolution control reply (.ok ()))

private partial def retryClientOpens (control : ClientControl) (now : Quic.Time) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let head? ← liftIO (impl.core.atomically do
    let st ← get
    pure (AdmissionQueue.head? st.streams.pendingOpens))
  match head? with
  | none => pure ()
  | some entry =>
      let (driver, counters) ← liftIO (impl.core.atomically do
        let st ← get
        pure (st.driver, st.counters))
      match ← liftIO (Bridge.step impl.bridge impl.crypto now driver.state
          (.openStream entry.kind)) with
      | .error error =>
          let mapped := match error with | .engine cause => mapEngineError cause | other => other
          match mapped with
          | .engine (.stream .streamLimitExceeded) => pure ()
          | _ =>
              liftIO (impl.core.atomically do
                let st ← get
                set { st with streams := { st.streams with
                      pendingOpens := AdmissionQueue.dropHead st.streams.pendingOpens } })
              liftIO (appendStreamResolution control entry.reply (.error mapped))
              refreshObservation control
              match error with
              | .engine _ => retryClientOpens control now
              | _ => throw error
      | .ok (state', actions) =>
          liftIO (impl.core.atomically do
            let st ← get
            set { st with streams := { st.streams with
                  pendingOpens := AdmissionQueue.dropHead st.streams.pendingOpens } })
          let driver' := driverOf state' driver.peerAddr actions
          let (_, signals) ← applyClientEffects control driver' counters actions true
          liftIO (recordSignalsCurrent control signals)
          let result : Except DriverError Quic.StreamId :=
            match signals.accepted with
            | sid :: _ => .ok sid
            | [] => .error (.engine .invalidState)
          liftIO (appendStreamResolution control entry.reply result)
          retryClientOpens control now

private partial def retryClientAccepts (control : ClientControl) (now : Quic.Time) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let head? ← liftIO (impl.core.atomically do
    let streams := (← get).streams
    match streams.pendingAccepts with
    | [] => pure none
    | reply :: _ => pure (some reply))
  match head? with
  | none => pure ()
  | some reply =>
      let (driver, counters) ← liftIO (impl.core.atomically do
        let st ← get
        pure (st.driver, st.counters))
      match ← liftIO (Bridge.step impl.bridge impl.crypto now driver.state .acceptStream) with
      | .error error =>
          liftIO (impl.core.atomically do
            let st ← get
            let streams := st.streams
            set { st with streams := { streams with
              pendingAccepts := match streams.pendingAccepts with
                | [] => []
                | _ :: rest => rest } })
          let mapped := match error with | .engine cause => mapEngineError cause | other => other
          liftIO (appendStreamResolution control reply (.error mapped))
          retryClientAccepts control now
      | .ok (state', actions) =>
          let driver' := driverOf state' driver.peerAddr actions
          let (_, signals) ← applyClientEffects control driver' counters actions true
          liftIO (recordSignalsCurrent control signals)
          match signals.accepted with
          | sid :: _ =>
              liftIO (impl.core.atomically do
                let st ← get
                let streams := st.streams
                set { st with streams := { streams with
                  pendingAccepts := match streams.pendingAccepts with
                    | [] => []
                    | _ :: rest => rest } })
              liftIO (appendStreamResolution control reply (.ok sid))
              retryClientAccepts control now
          | [] => pure ()

private partial def retryClientReads (control : ClientControl) (now : Quic.Time)
    (pending : List PendingStreamRead) (resolvedIds : List Nat) :
    LeanIn.Task.EAsync DriverError (List Nat) := do
  let impl := toImpl control
  match pending with
  | [] => pure resolvedIds
  | entry :: rest =>
      let terminal ← liftIO (impl.core.atomically do
        pure (StreamSideState.terminal? (← get).streams entry.sid))
      match terminal with
      | some result =>
          liftIO (appendReadResolution control entry.reply (.ok result))
          retryClientReads control now rest (entry.id :: resolvedIds)
      | none =>
          let (driver, counters) ← liftIO (impl.core.atomically do
            let st ← get
            pure (st.driver, st.counters))
          match ← liftIO (Bridge.step impl.bridge impl.crypto now driver.state
              (.readStream entry.sid entry.maxBytes)) with
          | .error error =>
              let mapped := match error with | .engine cause => mapEngineError cause | other => other
              liftIO (appendReadResolution control entry.reply (.error mapped))
              retryClientReads control now rest (entry.id :: resolvedIds)
          | .ok (state', actions) =>
              let driver' := driverOf state' driver.peerAddr actions
              let (_, signals) ← applyClientEffects control driver' counters actions true
              liftIO (recordSignalsCurrent control signals)
              match signals.datas.find? (fun item => item.1 == entry.sid) with
              | some (_, data, fin) =>
                  if data.length > 0 || fin || entry.maxBytes == 0 then
                    liftIO (appendReadResolution control entry.reply (.ok (.data data fin)))
                    retryClientReads control now rest (entry.id :: resolvedIds)
                  else
                    retryClientReads control now rest resolvedIds
              | none =>
                  retryClientReads control now rest resolvedIds

private def retryClientWaiters (control : ClientControl) (now : Quic.Time) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  retryClientAccepts control now
  let pending ← liftIO (impl.core.atomically do pure (← get).streams.pendingReads)
  let resolvedIds ← retryClientReads control now pending []
  if !resolvedIds.isEmpty then
    liftIO (impl.core.atomically do
      let st ← get
      let streams := st.streams
      set { st with streams := { streams with
            pendingReads := streams.pendingReads.filter (fun entry => !resolvedIds.contains entry.id) } })

/-! ## Turn hook and deterministic step -/

private def turnDeferCause (error : DriverError) : Option DeferCause :=
  match error with
  | .engine (.stream .flowControlExceeded) => some .flowControl
  | .engine (.stream .streamLimitExceeded) => some .flowControl
  | .engine .connectionClosed => some .closed
  | .engine .streamNotFound => some .closed
  | .engine (.stream .invalidTransition) => some .closed
  | .engine (.stream .finalSizeMismatch) => some .closed
  | .engine (.stream .offsetOutOfRange) => some .capacity
  | .engine (.stream .streamIdBoundExceeded) => some .capacity
  | .engine (.codec _) => some .capacity
  | .engine _ => some .closed
  | .handleClosed => some .closed
  | .streamClosed => some .closed
  | .streamReset _ => some .closed
  | .streamStopped _ => some .closed
  | .idleTimeout => some .closed
  | .admissionFull => some .capacity
  | .sendBufferLimitExceeded => some .capacity
  | .cancelled => some .closed
  | .deadline => some .closed
  | _ => none

private def liveApplyAction (control : ClientControl) (now : Quic.Time)
    (performSends : Bool) (action : TurnAction) :
    LeanIn.Task.EAsync DriverError TurnApplication := do
  let impl := toImpl control
  let (driver, counters) ← liftIO (impl.core.atomically do
    let st ← get
    pure (st.driver, st.counters))
  let status := driver.state.status
  let applyEvent (event : Quic.Connection.Engine.Event)
      (after : LeanIn.Task.EAsync DriverError Unit := pure ()) :
      LeanIn.Task.EAsync DriverError TurnApplication := do
    match ← liftIO (Bridge.step impl.bridge impl.crypto now driver.state event) with
    | .error error =>
        match turnDeferCause error with
        | some cause => pure (.deferred cause)
        | none => throw error
    | .ok (state', actions) =>
        let driver' := driverOf state' driver.peerAddr actions
        let (_, signals) ← applyClientEffects control driver' counters actions performSends
        liftIO (recordSignalsPending control signals)
        after
        pure (.applied actions)
  match action with
  | .openStream kind =>
      if status == .closing || status == .closed then pure (.deferred .closed)
      else applyEvent (.openStream kind)
  | .write sid data fin flush =>
      if status == .closing || status == .closed then pure (.deferred .closed)
      else if !flush && !fin then
        match ← liftIO (impl.core.atomically do
            pure (StreamSideState.findLocal? (← get).streams sid)) with
        | some streamLocal =>
            try
              streamLocal.write data
              pure (.applied [])
            catch error =>
              match turnDeferCause error with
              | some cause => pure (.deferred cause)
              | none => throw error
        | none => applyEvent (.writeStream sid data fin)
      else applyEvent (.writeStream sid data fin)
  | .flush sid =>
      if status == .closing || status == .closed then pure (.deferred .closed)
      else
        match ← liftIO (impl.core.atomically do pure (StreamSideState.findLocal? (← get).streams sid)) with
        | none => pure (.applied [])
        | some streamLocal =>
            match ← liftIO streamLocal.flushSnapshot with
            | .error error =>
                match error with
                | .handleClosed => pure (.deferred .closed)
                | .engine .connectionClosed => pure (.deferred .closed)
                | .streamReset _ => pure (.deferred .closed)
                | .streamStopped _ => pure (.deferred .closed)
                | _ => pure (.deferred .capacity)
            | .ok none => pure (.applied [])
            | .ok (some data) =>
                applyEvent (.writeStream sid data false) (liftIO (streamLocal.clearFlush data))
  | .resetStream sid code =>
      if status == .closing || status == .closed then pure (.deferred .closed)
      else
        match varintOfCode code with
        | .error _ => pure (.deferred .capacity)
        | .ok varint =>
            applyEvent (.resetStream sid varint) do
              let local? ← liftIO (impl.core.atomically do
                pure (StreamSideState.findLocal? (← get).streams sid))
              match local? with
              | some streamLocal => liftIO streamLocal.clearBuffer
              | none => pure ()
  | .stopSending sid code =>
      if status == .closing || status == .closed then pure (.deferred .closed)
      else
        match varintOfCode code with
        | .error _ => pure (.deferred .capacity)
        | .ok varint => applyEvent (.stopSending sid varint)
  | .close application code reason =>
      if status == .closing || status == .closed then pure (.deferred .closed)
      else
        let event : Quic.Connection.Engine.Event :=
          if application then .closeApplication code reason else .close code reason
        applyEvent event

private def runStepWithHook (control : ClientControl) (now : Quic.Time)
    (events : List TurnEvent) (performSends : Bool) :
    LeanIn.Task.EAsync DriverError StepOutput := do
  let impl := toImpl control
  let turnState ← liftIO (impl.core.atomically do pure (← get).turnState)
  let (turnState', out) ←
    stepWith (m := LeanIn.Task.EAsync DriverError) turnState impl.turnConfig impl.hook
      impl.ownerLane now events
      (fun action => liveApplyAction control now performSends action)
  liftIO (impl.core.atomically do
    modify fun st => { st with
      turnState := turnState'
      stepPendingEvents := out.pendingEvents })
  let merged ← liftIO (mergeTurnObservation control out.observation)
  pure { out with observation := merged }

private def takeTurnEvents (control : ClientControl) : IO (List TurnEvent) :=
  (toImpl control).core.atomically do
    let st ← get
    set { st with turnEventsAccum := [] }
    pure st.turnEventsAccum

private def prepareTurnEvents (control : ClientControl) : IO Unit :=
  (toImpl control).core.atomically do
    let st ← get
    set { st with
          turnEventsAccum := st.pendingTurnEvents
          pendingTurnEvents := [] }

private def runDeterministicTurn (control : ClientControl) (now : Quic.Time)
    (events : List TurnEvent) : LeanIn.Task.EAsync DriverError StepOutput := do
  let impl := toImpl control
  let pending ← liftIO (impl.core.atomically do
    let st ← get
    set { st with pendingTurnEvents := [] }
    pure st.pendingTurnEvents)
  liftIO (impl.core.atomically do
    modify fun st => { st with turnEventsAccum := [] })
  for event in events do
    match event with
    | .packet bytes => processPacketEngine control now bytes false false
    | .timerExpired _ => processTimerEngine control now false false
    | _ => pure ()
  let out ← runStepWithHook control now (pending ++ events) false
  flushResolutions control
  pure out

private partial def runActorTurn (control : ClientControl) : LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  liftIO (prepareTurnEvents control)
  let now ← liftIO impl.clock.now
  let appDueRef ← liftIO ((impl.core.atomically do
    let st ← get
    let appDue := match st.appDeadline with
      | some deadline => decide (deadline ≤ now)
      | none => false
    set { st with
          appWakePending := false
          appDeadline := if appDue then none else st.appDeadline }
    pure appDue) : IO Bool)
  let turnRes ← liftIO
    (LeanIn.Runtime.LaneHandoff.MpscControl.turn (γ := ControlMsg) (α := DataMsg)
      impl.queue 64 64 false)
  let (overflowC, overflowD) ← liftIO (takeOverflow control 64 64)
  let controls := turnRes.control ++ overflowC
  let datas := turnRes.data ++ overflowD
  let mut stopping := false
  let mut timerHandled := false
  for msg in controls do
    if stopping then
      match msg with
      | .shutdown => pure ()
      | .waitEstablished reply => liftIO (appendUnitResolution control reply (.error .handleClosed))
      | .waitClosed reply => liftIO (appendUnitResolution control reply (.error .handleClosed))
      | .closeConnection _ _ _ reply =>
          liftIO (appendUnitResolution control reply (.error .handleClosed))
      | .datagram _ | .receiveClosed | .receiveError _ | .timerExpired => pure ()
    else
      match msg with
      | .datagram bytes =>
          liftIO (recordTurnEvent control (.packet bytes))
          processPacketEngine control now bytes true true
      | .timerExpired =>
          timerHandled := true
          liftIO (recordTurnEvent control (.timerExpired now))
          processTimerEngine control now true true
      | .receiveClosed => throw (.transport .closed)
      | .receiveError error => throw (.transport error)
      | .waitEstablished reply => registerEstablished control reply
      | .waitClosed reply => registerClosed control reply
      | .closeConnection application code reason reply =>
          handleCloseRequest control now application code reason reply
      | .shutdown =>
          stopping := true
          beginShutdown control
  if !stopping then
    for msg in datas do
      if stopping then
        liftIO (resolveDataWithError control msg .handleClosed)
      else
        handleDataMsg control now msg
  else
    for msg in datas do
      liftIO (resolveDataWithError control msg .handleClosed)
  if !stopping then
    retryClientOpens control now
    retryClientWaiters control now
    let driverState ← liftIO (impl.core.atomically do pure (← get).driver)
    if appDueRef && !timerHandled then
      liftIO (recordTurnEvent control (.timerExpired now))
    if !timerHandled then
      match driverState.deadline with
      | some deadline =>
          if deadline ≤ now then
            liftIO (recordTurnEvent control (.timerExpired now))
            processTimerEngine control now true true
      | none => pure ()
    let events ← liftIO (takeTurnEvents control)
    let _ ← runStepWithHook control now events true
  liftIO (do
    let _ ← LeanIn.Runtime.LaneHandoff.Mpsc.settleInFlight impl.queue
      (turnRes.control.length + turnRes.data.length)
    pure ())
  flushResolutions control

private partial def actorLoopRun (control : ClientControl) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let mut running := true
  while running do
    let stopped ← liftIO (isStopped control)
    if stopped then
      running := false
    else
      let overflow ← liftIO (hasOverflow control)
      let ccount ← liftIO (LeanIn.Runtime.LaneHandoff.Mpsc.controlCount impl.queue)
      let dcount ← liftIO (LeanIn.Runtime.LaneHandoff.Mpsc.dataCount impl.queue)
      let corePending ← liftIO (impl.core.atomically do
        let st ← get
        pure (st.stepPendingEvents > 0 || !st.pendingTurnEvents.isEmpty ||
          st.appWakePending))
      let now ← liftIO impl.clock.now
      let deadline? ← liftIO (impl.core.atomically do
        let st ← get
        pure (match st.appDeadline, st.driver.deadline with
          | some app, some engine => some (min app engine)
          | some app, none => some app
          | none, some engine => some engine
          | none, none => none))
      let timerDue := match deadline? with
        | some d => decide (d ≤ now)
        | none => false
      syncDeadlineArm control deadline?
      if overflow || ccount.toNat > 0 || dcount.toNat > 0 || corePending || timerDue then
        let inner : LeanIn.Task.EAsync DriverError Unit := do
          let guardBusy ← liftIO (impl.guard.atomically do
            let busy ← get
            if busy then pure true else set true; pure false)
          if guardBusy then pure ()
          else
            try
              runActorTurn control
              liftIO (impl.guard.atomically do set false)
            catch error =>
              liftIO (impl.guard.atomically do set false)
              throw error
        inner
      else
        ensureRecvArm control
        ensureMailArm control
        let arms ← liftIO (readArms control)
        let selectWith
            (recvSlot : LeanIn.Runtime.Submitted
              (Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom))
            (rest : List (LeanIn.Runtime.SelectArm ClientArm)) :
            LeanIn.Task.EAsync DriverError Bool := do
          let arm := LeanIn.Runtime.SelectArm.submitted recvSlot ClientArm.received
          match ← captureEAsync (LeanIn.Runtime.selectOwner arm rest) with
          | .error refusal =>
              throw (.invalidConfiguration
                s!"client session owner-lane select refused: {reprStr refusal}")
          | .ok outcome =>
              match outcome with
              | .received result =>
                  liftIO (updateArms control fun current => { current with recv? := none })
                  match result with
                  | .ok received =>
                      liftIO (offerEvent control (.datagram received.payload.toList))
                      pure true
                  | .error error =>
                      let stopped ← liftIO (isStopped control)
                      liftIO (updateUdpTurnObservation control 0 false)
                      if stopped then
                        pure true
                      else
                        match error with
                        | .closed =>
                            liftIO (offerEvent control .receiveClosed)
                            pure true
                        | other =>
                            liftIO (offerEvent control (.receiveError other))
                            pure true
              | .mailbox ready =>
                  liftIO (updateArms control fun current => { current with mail? := none })
                  match ready with
                  | .work | .sealed => pure true
                  | .closed => pure false
              | .deadline =>
                  liftIO (updateArms control fun current => { current with deadline? := none })
                  liftIO (offerEvent control .timerExpired)
                  pure true
              | .deadlineRefused refusal =>
                  liftIO (updateArms control fun current => { current with deadline? := none })
                  throw (.invalidConfiguration
                    s!"client session deadline owner-lane select refused: {reprStr refusal}")
        let keepRunning ←
          match arms.recv?, arms.mail?, arms.deadline? with
          | some recvSlot, some mailSlot, some deadlineArm =>
              selectWith recvSlot
                (LeanIn.Runtime.SelectArm.submitted mailSlot ClientArm.mailbox ::
                  [LeanIn.Runtime.SelectArm.submitted deadlineArm.slot
                    (fun result => match result with
                      | .ok () => ClientArm.deadline
                      | .error refusal => ClientArm.deadlineRefused refusal)])
          | some recvSlot, some mailSlot, none =>
              selectWith recvSlot [LeanIn.Runtime.SelectArm.submitted mailSlot ClientArm.mailbox]
          | _, _, _ =>
              throw (.invalidConfiguration "client session owner-lane arms were not retained")
        if !keepRunning then
          running := false
  liftIO (retireDeadlineArm control)

private partial def actorLoop (control : ClientControl)
    (announce : LeanIn.Task.Join (Except DriverError Unit)) :
    LeanIn.Task.EAsync DriverError Unit := do
  let initResult ←
    try
      ensureRecvArm control
      ensureMailArm control
      pure (.ok () : Except DriverError Unit)
    catch error =>
      pure (.error (error : DriverError))
  match initResult with
  | .error error =>
      resolveJoinWithPush announce (.error error)
      throw error
  | .ok () =>
      resolveJoinWithPush announce (.ok ())
      actorLoopRun control

private partial def actorWithCatch (control : ClientControl)
    (announce : LeanIn.Task.Join (Except DriverError Unit)) :
    LeanIn.Task.EAsync DriverError Unit := do
  try
    actorLoop control announce
  catch error =>
    failLoop control (error : DriverError)

/-! ## Startup and public operations -/

def start (config : ClientConfig) (options : SessionOptions) :
    LeanIn.Task.EAsync DriverError (ClientControl × Std.Net.SocketAddress) := do
  match options.hook, options.liveHook with
  | some _, some _ =>
      throw (.invalidConfiguration "hook and liveHook are mutually exclusive")
  | _, _ => pure ()
  if config.engineConfig.role != .client then
    throw (.invalidConfiguration "client engine config role must be .client")
  let lane? ← OwnerLane.ofCurrent?
  let ownerLane ← match lane? with
    | some lane => pure lane
    | none => throw .wrongLane
  let queue ← liftIO (LeanIn.Runtime.LaneHandoff.Mpsc.new 256 1024)
  let attachment ←
    try
      attachOwnerWake queue options.ownerWake
    catch error =>
      let _ ← tryIO (LeanIn.Runtime.LaneHandoff.Mpsc.destroy queue)
      throw (error : DriverError)
  let cleanupStart : LeanIn.Task.EAsync DriverError Unit := do
    let _ ← tryIO (LeanIn.Runtime.LaneHandoff.Mpsc.destroy queue)
    let _ ← tryIO (retireWake attachment)
    pure ()
  let endpoint ←
    match ← captureNet (LeanIn.Net.Udp.PinnedClient.«open» config.bindAddr) with
    | .ok client => pure (LeaninQuic.Endpoint.pinnedClient client)
    | .error error =>
        cleanupStart
        throw (.transport error)
  let address ←
    try
      liftIOEndpoint endpoint.localAddr
    catch error =>
      let _ ← captureNet endpoint.close
      cleanupStart
      throw (error : DriverError)
  let bridge ← liftIO (Bridge.Context.new config.engineConfig config.credentials)
  let (state, actions) ←
    match ← liftIO (Bridge.create bridge config.crypto) with
    | .ok result => pure result
    | .error error =>
        let _ ← captureNet endpoint.close
        liftIO (Bridge.freeSession bridge)
        cleanupStart
        throw error
  let driver := driverOf state (some config.remoteAddr) actions
  let initial ←
    try
      processActions endpoint driver {} actions
    catch error =>
      let _ ← captureNet endpoint.close
      liftIO (Bridge.freeSession bridge)
      cleanupStart
      throw (error : DriverError)
  let core0 : CoreState :=
    { driver := driver, counters := initial.counters,
      observation := observationOf driver initial.counters }
  let shared0 : SharedState :=
    { observation := observationOf driver initial.counters
      tlsFreed := driver.state.status == .closed }
  let sharedMutex ← liftIO (Std.Mutex.new shared0)
  let coreMutex ← liftIO (Std.Mutex.new core0)
  let guardMutex ← liftIO (Std.Mutex.new false)
  let armsMutex ← liftIO (Std.Mutex.new ({} : ClientArms))
  let shutdownCell ← liftIO (LeanIn.Task.Join.new :
    IO (LeanIn.Task.Join (Except DriverError Unit)))
  let control : ClientControl := ofImpl
    { queue := queue
      ownerLane := ownerLane
      hook := options.hook
      turnConfig := options.turnConfig
      wake := attachment
      clock := config.clock
      crypto := config.crypto
      endpoint := endpoint
      bridge := bridge
      shared := sharedMutex
      core := coreMutex
      guard := guardMutex
      arms := armsMutex
      shutdownCell := shutdownCell
      maxSendBufferBytes := config.maxSendBufferBytes
      maxPendingOpens := config.maxPendingOpens }
  if driver.state.status == .closed then
    liftIO (Bridge.freeSession bridge)
  let announce ← liftIO (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
  let _ ← LeanIn.Task.MonadAsync.spawn (actorWithCatch control announce)
  let _ ← awaitResult announce
  pure (control, address)

def ownerLane (control : ClientControl) : IO OwnerLane :=
  pure (toImpl control).ownerLane

/-- Read the owner-lane-published connection observation snapshot. Safe to call from any lane
or an unpinned task without a control-queue round trip; the synchronous `IO` signature is
preserved. -/
def observation (control : ClientControl) : IO ConnectionObservation :=
  (toImpl control).shared.atomically do
    pure (← get).observation

/-- Read the owner-lane-published turn and carrier counter snapshot. Safe to call from any lane
or an unpinned task without a control-queue round trip; the synchronous `IO` signature is
preserved. -/
def turnObservation (control : ClientControl) : IO TurnObservation :=
  (toImpl control).shared.atomically do
    pure (← get).turnObservation

/-- Refuse a data operation invoked from any lane but this connection's owner lane, or with no
owner-lane identity. Shared stream-handle operations call this guard before touching state. -/
def requireOwnerLane (control : ClientControl) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  match ← OwnerLane.ofCurrent? with
  | some lane =>
      if OwnerLane.same lane impl.ownerLane then pure ()
      else throw .wrongLane
  | none => throw .wrongLane

private def withTurnGuard {α : Type} (control : ClientControl)
    (run : LeanIn.Task.EAsync DriverError α) : LeanIn.Task.EAsync DriverError α := do
  let impl := toImpl control
  let busy ← liftIO (impl.guard.atomically do
    let current ← get
    if current then pure true
    else set true; pure false)
  if busy then throw .turnReentrant
  try
    let result ← run
    liftIO (impl.guard.atomically do set false)
    pure result
  catch error =>
    liftIO (impl.guard.atomically do set false)
    throw error

/-- Request an immediate application-turn wake on the owner lane. Requires the owner lane and
resolves immediately with no mailbox post or reply wait; the turn itself runs on the session
owner lane. -/
def requestTurn (control : ClientControl) :
    LeanIn.Task.EAsync DriverError Unit := do
  requireOwnerLane control
  let impl := toImpl control
  liftIO (impl.core.atomically do
    modify fun st => { st with appWakePending := true })
  liftIO (wakeOwnerRoute impl.wake)

/-- Request an application-turn wake no later than `deadline`, storing the earliest pending
application deadline. Requires the owner lane and resolves immediately with no mailbox post or
reply wait. -/
def requestTurnAt (control : ClientControl) (deadline : Quic.Time) :
    LeanIn.Task.EAsync DriverError Unit := do
  requireOwnerLane control
  let impl := toImpl control
  liftIO (impl.core.atomically do
    modify fun st => { st with
      appWakePending := true
      appDeadline := some
        (match st.appDeadline with
          | some existing => min existing deadline
          | none => deadline) })
  liftIO (wakeOwnerRoute impl.wake)

def step (control : ClientControl) (now : Quic.Time) (events : List TurnEvent) :
    LeanIn.Task.EAsync DriverError StepOutput := do
  requireOwnerLane control
  withTurnGuard control (runDeterministicTurn control now events)

def waitEstablished (control : ClientControl) :
    LeanIn.Task.EAsync DriverError Unit := do
  let reply ← liftIO (LeanIn.Task.Join.new :
    IO (LeanIn.Task.Join (Except DriverError Unit)))
  match ← enqueueControlRaw control (.waitEstablished reply) with
  | .error error => throw error
  | .ok () => awaitResult reply

def waitClosed (control : ClientControl) :
    LeanIn.Task.EAsync DriverError Unit := do
  let reply ← liftIO (LeanIn.Task.Join.new :
    IO (LeanIn.Task.Join (Except DriverError Unit)))
  match ← enqueueControlRaw control (.waitClosed reply) with
  | .error error => throw error
  | .ok () => awaitResult reply

def close (control : ClientControl) (code : Nat) (reason : Quic.Bytes := []) :
    LeanIn.Task.EAsync DriverError Unit := do
  let reply ← liftIO (LeanIn.Task.Join.new :
    IO (LeanIn.Task.Join (Except DriverError Unit)))
  match ← enqueueControlRaw control (.closeConnection false code reason reply) with
  | .error error => throw error
  | .ok () => awaitResult reply

def closeApplication (control : ClientControl) (code : Nat)
    (reason : Quic.Bytes := []) :
    LeanIn.Task.EAsync DriverError Unit := do
  let reply ← liftIO (LeanIn.Task.Join.new :
    IO (LeanIn.Task.Join (Except DriverError Unit)))
  match ← enqueueControlRaw control (.closeConnection true code reason reply) with
  | .error error => throw error
  | .ok () => awaitResult reply

def shutdown (control : ClientControl) :
    LeanIn.Task.EAsync DriverError Unit := do
  let first ← liftIO ((toImpl control).shared.atomically do
    let st ← get
    if st.shutdownRequested then pure false
    else
      set { st with shutdownRequested := true }
      pure true)
  if first then
    match ← enqueueControlRaw control .shutdown with
    | .ok () => pure ()
    | .error _ => pure ()
  awaitResult (toImpl control).shutdownCell

/-- Configured send-buffer bound for new stream locals on this client connection. -/
def maxSendBufferBytes (control : ClientControl) : Nat :=
  (toImpl control).maxSendBufferBytes

/-- Allocate a local withdrawal token for one parked open request. -/
def allocOpenToken (control : ClientControl) : IO Nat :=
  (toImpl control).core.atomically do
    let st ← get
    let streams := st.streams
    let token := streams.nextOpenToken
    set { st with streams := { streams with nextOpenToken := token + 1 } }
    pure token

/-- Enqueue an open request carrying its withdrawal token and reply cell. -/
def beginOpen (control : ClientControl) (kind : Quic.StreamType) (token : Nat)
    (reply : LeanIn.Task.Join (Except DriverError Quic.StreamId)) :
    LeanIn.Task.EAsync DriverError Unit := do
  requireOwnerLane control
  match ← enqueueDataRaw control (.openStream kind token reply) with
  | .error error => throw error
  | .ok () => pure ()

/-- Withdraw a pending open request on the owner lane, acknowledging once processed. -/
def withdrawOpen (control : ClientControl) (token : Nat) :
    LeanIn.Task.EAsync DriverError Unit := do
  requireOwnerLane control
  let reply ← liftIO (LeanIn.Task.Join.new :
    IO (LeanIn.Task.Join (Except DriverError Unit)))
  match ← enqueueDataRaw control (.withdrawOpen token reply) with
  | .error error => throw error
  | .ok () => awaitResult reply

/-- Enqueue a read request carrying its withdrawal token and reply cell. -/
def beginRead (control : ClientControl) (sid : Quic.StreamId) (maxBytes : Nat)
    (token : Nat) (reply : LeanIn.Task.Join (Except DriverError ReadResult)) :
    LeanIn.Task.EAsync DriverError Unit := do
  requireOwnerLane control
  match ← enqueueDataRaw control (.readStream sid maxBytes token reply) with
  | .error error => throw error
  | .ok () => pure ()

/-- Withdraw a pending read registration on the owner lane without consuming bytes. -/
def withdrawRead (control : ClientControl) (sid : Quic.StreamId) (token : Nat) :
    LeanIn.Task.EAsync DriverError Unit := do
  requireOwnerLane control
  let reply ← liftIO (LeanIn.Task.Join.new :
    IO (LeanIn.Task.Join (Except DriverError Unit)))
  match ← enqueueDataRaw control (.withdrawRead sid token reply) with
  | .error error => throw error
  | .ok () => awaitResult reply

def acceptStream (control : ClientControl) :
    LeanIn.Task.EAsync DriverError Quic.StreamId := do
  requireOwnerLane control
  let reply ← liftIO (LeanIn.Task.Join.new :
    IO (LeanIn.Task.Join (Except DriverError Quic.StreamId)))
  match ← enqueueDataRaw control (.acceptStream reply) with
  | .error error => throw error
  | .ok () => awaitResult reply

/-- Register an already-created stream-local token on this client connection and seed its
terminal cause from the connection's current state. -/
def registerStreamLocal (control : ClientControl) (sid : Quic.StreamId)
    (streamLocal : StreamLocal) : IO Unit := do
  let impl := toImpl control
  let stopped ← isStopped control
  let (codes, connectionClosed, idleTimedOut) ← impl.core.atomically do
    let st ← get
    let streams := st.streams
    set { st with streams := { streams with locals := streams.locals ++ [(sid, streamLocal)] } }
    let idleTimedOut :=
      match st.observation.closeInfo with
      | some info => info.source == Quic.Connection.Engine.CloseSource.idleTimeout
      | none => false
    pure (streams.terminal? sid,
      st.observation.status == .closing || st.observation.status == .closed,
      idleTimedOut)
  if stopped then
    streamLocal.markClosed
  else if connectionClosed then
    if idleTimedOut then streamLocal.markIdleTimeout else streamLocal.markConnectionClosed
  else
    match codes with
    | some (.reset code) => streamLocal.markReset code
    | some (.stopped code) => streamLocal.markStopped code
    | _ => pure ()

def flushStream (control : ClientControl) (sid : Quic.StreamId)
    (streamLocal : StreamLocal) : LeanIn.Task.EAsync DriverError Unit := do
  requireOwnerLane control
  match ← liftIO streamLocal.precheck with
  | .error error => throw error
  | .ok () =>
      let reply ← liftIO (LeanIn.Task.Join.new :
        IO (LeanIn.Task.Join (Except DriverError Unit)))
      match ← enqueueDataRaw control (.flushStream sid reply) with
      | .error error => throw error
      | .ok () => awaitResult reply

def finishStream (control : ClientControl) (sid : Quic.StreamId)
    (streamLocal : StreamLocal) : LeanIn.Task.EAsync DriverError Unit := do
  requireOwnerLane control
  match ← liftIO streamLocal.precheck with
  | .error error => throw error
  | .ok () =>
      let reply ← liftIO (LeanIn.Task.Join.new :
        IO (LeanIn.Task.Join (Except DriverError Unit)))
      match ← enqueueDataRaw control (.finishStream sid reply) with
      | .error error => throw error
      | .ok () => awaitResult reply

def resetStream (control : ClientControl) (sid : Quic.StreamId)
    (streamLocal : StreamLocal) (code : Nat) : LeanIn.Task.EAsync DriverError Unit := do
  requireOwnerLane control
  match ← liftIO streamLocal.precheck with
  | .error error => throw error
  | .ok () =>
      let reply ← liftIO (LeanIn.Task.Join.new :
        IO (LeanIn.Task.Join (Except DriverError Unit)))
      match ← enqueueDataRaw control (.resetStream sid code reply) with
      | .error error => throw error
      | .ok () => awaitResult reply

def stopSending (control : ClientControl) (sid : Quic.StreamId)
    (streamLocal : StreamLocal) (code : Nat) : LeanIn.Task.EAsync DriverError Unit := do
  requireOwnerLane control
  match ← liftIO streamLocal.precheck with
  | .error error => throw error
  | .ok () =>
      let reply ← liftIO (LeanIn.Task.Join.new :
        IO (LeanIn.Task.Join (Except DriverError Unit)))
      match ← enqueueDataRaw control (.stopSending sid code reply) with
      | .error error => throw error
      | .ok () => awaitResult reply

end ClientControl

end QuicDriver
