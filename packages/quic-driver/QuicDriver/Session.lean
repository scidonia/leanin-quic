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

/-- Send one datagram through the owner-lane direct endpoint path, using a pooled owner-lane
buffer keyed by exact datagram length when available. The buffer is returned to the pool only
after the awaited send completes; LeanIn copies the payload synchronously into its native shim,
so no buffer is retained after that await. -/
private def sendDatagramPooled (pool : StreamCore.OutputBufferPool)
    (endpoint : LeaninQuic.Endpoint) (bytes : Quic.Bytes)
    (target : Std.Net.SocketAddress) :
    LeanIn.Task.EAsync DriverError (Except LeanIn.Net.Error Unit × Bool) := do
  let (payload, reused) ← liftIO (pool.acquire bytes)
  let result ← captureNet (endpoint.sendTo payload target)
  liftIO (pool.release payload)
  pure (result, reused)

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

private def mapHookError : DriverError → DriverError
  | .engine cause => mapEngineError cause
  | error => error

private def satSub (a b : Nat) : Nat :=
  if a ≥ b then a - b else 0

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
  pendingOpenCompletions : List (Completion Quic.StreamId) := []
  readEntries : List PendingStreamRead := []
  locals : List (Quic.StreamId × StreamLocal) := []

/-- Outcome for one failed pending read: a preserved complete received response is delivered
first (bounded by the waiter's `maxBytes`), otherwise the failure cause is reported. -/
private def clientPendingReadResult
    (locals : List (Quic.StreamId × StreamLocal)) (entry : PendingStreamRead)
    (error : DriverError) : IO (Except DriverError ReadBytesResult) := do
  match locals.find? (fun item => item.1 == entry.sid) with
  | some (_, streamLocal) =>
      match ← StreamLocal.readPrecheck streamLocal entry.maxBytes with
      | .ok (some result) => pure (.ok (result : ReadBytesResult))
      | _ => pure (.error (error : DriverError))
  | none => pure (.error error)

/-- Engine stream notifications collected from one transition's action list. Stream data carries
both the owned `ByteArray` converted once from the engine list representation and the original
engine `Quic.Bytes` for turn-event recording without a reverse conversion. -/
private structure StreamSignals where
  accepted : List Quic.StreamId := []
  datas : List (Quic.StreamId × ByteArray × Quic.Bytes × Bool) := []
  resets : List (Quic.StreamId × Nat) := []
  stops : List (Quic.StreamId × Nat) := []

private structure Counters where
  datagramsSent : Nat := 0
  datagramsReceived : Nat := 0
  bytesSent : Nat := 0
  bytesReceived : Nat := 0
  /-- Driver-owned output buffers reused for outgoing datagrams; counts driver buffers only, not
  any allocation or copy inside LeanIn. -/
  sendBufferReuses : Nat := 0
  /-- Per-operation cancellation arms registered on parked pending reads/opens. -/
  cancelArmRegistrations : Nat := 0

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
    sendBufferReuses := counters.sendBufferReuses
    cancelArmRegistrations := counters.cancelArmRegistrations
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

/-- How engine datagram actions are handled during one transition: send immediately and count
them (`eager`, the existing pure-hook and command path), append them to the owner-lane
outbound queue for one coalesced emission pass (`queue`, the live-hook turn), or discard them
without network effects (`dry`, the deterministic `step` seam). -/
private inductive SendPolicy where
  | eager
  | queue
  | dry

private structure ProcessedActions where
  counters : Counters
  closed? : Option Quic.Connection.Engine.CloseInfo := none
  signals : StreamSignals := {}
  datagrams : List Quic.Bytes := []

private partial def processActionsAux (send : Bool)
    (pool : StreamCore.OutputBufferPool) (endpoint : LeaninQuic.Endpoint)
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
            processActionsAux send pool endpoint driver counters closed? signals rest
          else
            match driver.peerAddr with
            | none =>
                throw (.endpoint "connection has no peer address for sendDatagram")
            | some target =>
                let (result, reused) ← sendDatagramPooled pool endpoint bytes target
                match result with
                | .ok () =>
                    processActionsAux send pool endpoint driver
                      { counters with
                          datagramsSent := counters.datagramsSent + 1
                          bytesSent := counters.bytesSent + bytes.length
                          sendBufferReuses :=
                            counters.sendBufferReuses + (if reused then 1 else 0) }
                      closed? signals rest
                | .error error => throw (.transport error)
      | .connectionClosed info =>
          processActionsAux send pool endpoint driver counters (some info) signals rest
      | .armTimer _ =>
          processActionsAux send pool endpoint driver counters closed? signals rest
      | .streamAccepted sid =>
          processActionsAux send pool endpoint driver counters closed?
            { signals with accepted := signals.accepted ++ [sid] } rest
      | .streamData sid data fin =>
          processActionsAux send pool endpoint driver counters closed?
            { signals with
                datas := signals.datas ++ [(sid, ByteArray.mk data.toArray, data, fin)] } rest
      | .streamReset sid code =>
          processActionsAux send pool endpoint driver counters closed?
            { signals with resets := signals.resets ++ [(sid, code.value)] } rest
      | .streamStopped sid code =>
          processActionsAux send pool endpoint driver counters closed?
            { signals with stops := signals.stops ++ [(sid, code.value)] } rest

private def processActions (pool : StreamCore.OutputBufferPool)
    (endpoint : LeaninQuic.Endpoint)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters)
    (actions : List Quic.Connection.Engine.Action) :
    LeanIn.Task.EAsync DriverError ProcessedActions :=
  processActionsAux true pool endpoint driver counters none {} actions

private def processActionsDry (pool : StreamCore.OutputBufferPool)
    (endpoint : LeaninQuic.Endpoint)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters)
    (actions : List Quic.Connection.Engine.Action) :
    LeanIn.Task.EAsync DriverError ProcessedActions :=
  processActionsAux false pool endpoint driver counters none {} actions

/-- Collect one transition's engine actions without sending: datagram payloads are retained in
order for the turn's coalesced emission pass and stream/close signals are recorded as usual. -/
private def collectQueuedActions (counters : Counters)
    (actions : List Quic.Connection.Engine.Action) : ProcessedActions :=
  let rec go (rest : List Quic.Connection.Engine.Action) (acc : ProcessedActions) :
      ProcessedActions :=
    match rest with
    | [] => acc
    | action :: tail =>
        match action with
        | .sendDatagram bytes =>
            go tail { acc with datagrams := acc.datagrams ++ [bytes] }
        | .connectionClosed info =>
            go tail { acc with closed? := some info }
        | .armTimer _ => go tail acc
        | .streamAccepted sid =>
            go tail { acc with
              signals := { acc.signals with accepted := acc.signals.accepted ++ [sid] } }
        | .streamData sid data fin =>
            go tail { acc with
              signals := { acc.signals with
                datas := acc.signals.datas ++
                  [(sid, ByteArray.mk data.toArray, data, fin)] } }
        | .streamReset sid code =>
            go tail { acc with
              signals := { acc.signals with
                resets := acc.signals.resets ++ [(sid, code.value)] } }
        | .streamStopped sid code =>
            go tail { acc with
              signals := { acc.signals with
                stops := acc.signals.stops ++ [(sid, code.value)] } }
  go actions { counters := counters }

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

/-- The strict owner-lane push route carried by the session's wake attachment. -/
private def ownerPushOf (attachment : WakeAttachment) :
    LeanIn.Task.Item → BaseIO Unit :=
  match attachment.target.ownerPush with
  | some push => fun item => do
      let _ ← push item
      pure ()
  | none => fun _ => pure ()

/-- One owner-lane select arm outcome for the client session actor. -/
private inductive ClientArm where
  | received (result : Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom)
  | mailbox (ready : LeanIn.Runtime.LaneHandoff.OwnerReady)
  | deadline
  | deadlineRefused (refusal : LeanIn.Runtime.OwnerArmRefusal)
  | appWake
  | readStop (id : Nat)
  | readDeadline (id : Nat)
  | openStop (token : Nat)
  | openDeadline (token : Nat)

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
  appWake? : Option (LeanIn.Task.Join Unit) := none

/-! ## Session control data -/

private inductive Resolution where
  | unit (join : LeanIn.Task.Join (Except DriverError Unit))
      (result : Except DriverError Unit)
  | stream (join : LeanIn.Task.Join (Except DriverError Quic.StreamId))
      (result : Except DriverError Quic.StreamId)
  | read (join : LeanIn.Task.Join (Except DriverError ReadBytesResult))
      (result : Except DriverError ReadBytesResult)
  | streamCompletion (completion : Completion Quic.StreamId)
      (result : Except DriverError Quic.StreamId)
  | readCompletion (completion : Completion ReadBytesResult)
      (result : Except DriverError ReadBytesResult)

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
      (completion : Completion Quic.StreamId) (arm : CancelArm)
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
      (reply : LeanIn.Task.Join (Except DriverError ReadBytesResult))
  | withdrawRead (sid : Quic.StreamId) (token : Nat)
      (reply : LeanIn.Task.Join (Except DriverError Unit))
  | closeStream (sid : Quic.StreamId)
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

/-- Per-stream values tracked across live turns to detect engine state changes. -/
private structure StreamTrack where
  sid : Quic.StreamId
  sendCredit : Nat
  recvAvailable : Nat
  finSeen : Bool
  finDelivered : Bool
  resetCode : Option Nat
  closed : Bool
  deriving Repr, DecidableEq, BEq

private structure CoreState where
  driver : LeaninQuic.DriverState Bridge.Trace
  counters : Counters := {}
  observation : ConnectionObservation := {}
  streams : StreamSideState := {}
  /-- Test-time guard preventing an overlapping actor turn and deterministic `step`. -/
  actorBusy : Bool := false
  /-- Synchronous turn reentrancy guard: true while a live hook or deterministic step body
  runs, so a reentrant owner-lane direct `StreamHandle` call refuses with `turnReentrant`. -/
  turnBusy : Bool := false
  establishedWaiters : List (LeanIn.Task.Join (Except DriverError Unit)) := []
  closedWaiters : List (LeanIn.Task.Join (Except DriverError Unit)) := []
  turnState : TurnState := TurnState.empty
  pendingResolutions : List Resolution := []
  pendingTurnEvents : List TurnEvent := []
  turnEventsAccum : List TurnEvent := []
  stepPendingEvents : Nat := 0
  appWakePending : Bool := false
  appDeadline : Option Quic.Time := none
  pendingDatagrams : List Quic.Bytes := []
  lastConnSnapshot? : Option ConnectionSnapshot := none
  trackedStreams : List StreamTrack := []
  trackedPeerStreams : List (Quic.StreamId × Quic.StreamType) := []
  readableCursor : Nat := 0
  liveTurns : Nat := 0
  liveHookInvocations : Nat := 0
  hookFailures : Nat := 0
  lastHookError : Option DriverError := none
  coalescedEmissions : Nat := 0
  liveHighEvents : Nat := 0
  liveHighPackets : Nat := 0
  writeBytesUsed : Nat := 0
  dataBytesUsed : Nat := 0
  opsUsed : Nat := 0

namespace ClientControl

private structure Impl where
  queue : LeanIn.Runtime.LaneHandoff.Mpsc
  ownerLane : OwnerLane
  hook : Option TurnHook
  liveHook : Option LiveTurnHook
  turnConfig : TurnConfig
  wake : WakeAttachment
  clock : LeanIn.Runtime.Clock
  crypto : Quic.CryptoPrimitives
  endpoint : LeaninQuic.Endpoint
  outputPool : StreamCore.OutputBufferPool
  bridge : Bridge.Context
  shared : Std.Mutex SharedState
  core : StreamCore.OwnerCell CoreState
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
    ++ (signals.datas.map fun (sid, _, engineBytes, fin) =>
      TurnEvent.streamData sid engineBytes fin)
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
    (join : LeanIn.Task.Join (Except DriverError ReadBytesResult))
    (result : Except DriverError ReadBytesResult) : IO Unit :=
  recordResolution control (.read join result)

private def appendStreamCompletionResolution (control : ClientControl)
    (completion : Completion Quic.StreamId)
    (result : Except DriverError Quic.StreamId) : IO Unit :=
  recordResolution control (.streamCompletion completion result)

private def appendReadCompletionResolution (control : ClientControl)
    (completion : Completion ReadBytesResult)
    (result : Except DriverError ReadBytesResult) : IO Unit :=
  recordResolution control (.readCompletion completion result)

private def resolveResolution (r : Resolution) : LeanIn.Task.EAsync DriverError Unit := do
  match r with
  | .unit join result => resolveJoinWithPush join result
  | .stream join result => resolveJoinWithPush join result
  | .read join result => resolveJoinWithPush join result
  | .streamCompletion completion result => do
      let push ← resolvePushE
      liftIO (Completion.deliver completion push result)
  | .readCompletion completion result => do
      let push ← resolvePushE
      liftIO (Completion.deliver completion push result)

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

private def syncClientStreamMirrorsIO (control : ClientControl)
    (driver : LeaninQuic.DriverState Bridge.Trace) (skipSids : List Quic.StreamId)
    (prescanned : List (Quic.StreamId × Array StreamCore.ChunkSlice) := []) :
    IO Unit := do
  let impl := toImpl control
  let (locals, updates) ← impl.core.atomically do
    let st ← get
    let (streams, updates) := st.streams.syncMirrorsFromEngine driver.state skipSids
    let streams := streams.seedCompleteMirrors prescanned
    set { st with streams := streams }
    pure (streams.locals, updates)
  for (sid, streamLocal) in locals do
    match updates.find? (fun item => item.1 == sid) with
    | some (_, unread, completeFin) => streamLocal.syncRecv unread completeFin
    | none => pure ()
  for (sid, unread) in prescanned do
    match locals.find? (fun item => item.1 == sid) with
    | some (_, streamLocal) => streamLocal.seedCompleteResponse unread
    | none => pure ()

private def applyClientSignalsIO (control : ClientControl) (signals : StreamSignals) :
    IO Unit := do
  let impl := toImpl control
  for (sid, code) in signals.resets do
    let found? ← impl.core.atomically do
      let st ← get
      let streams := st.streams
      let streams :=
        { (streams.preserveMirror sid) with
            resets := StreamSideState.appendCode streams.resets sid code }
      set { st with streams := streams }
      pure (streams.findLocal? sid)
    match found? with
    | some streamLocal => streamLocal.markReset code
    | none => pure ()
  for (sid, code) in signals.stops do
    let found? ← impl.core.atomically do
      let st ← get
      let streams := st.streams
      set { st with
            streams := { streams with
              stops := StreamSideState.appendCode streams.stops sid code } }
      pure (streams.findLocal? sid)
    match found? with
    | some streamLocal => streamLocal.markStopped code
    | none => pure ()

private def publishObservationIO (control : ClientControl)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters) : IO Unit := do
  let impl := toImpl control
  let (obs, waiters) ← impl.core.atomically do
    let st ← get
    let obs := observationOf driver counters (AdmissionQueue.depth st.streams.pendingOpens)
    let established := obs.status == .established
    let ws := if established then st.establishedWaiters else []
    set { st with
          observation := obs
          establishedWaiters := if established then [] else st.establishedWaiters }
    pure (obs, ws)
  updateSharedObservation control obs
  for join in waiters do
    appendUnitResolution control join (.ok ())

private def refreshObservation (control : ClientControl) :
    LeanIn.Task.EAsync DriverError Unit := do
  let (driver, counters) ← liftIO ((toImpl control).core.atomically do
    let st ← get
    pure (st.driver, st.counters))
  liftIO (publishObservationIO control driver counters)

private def failConnectionWaitersIO (control : ClientControl) (error : DriverError) :
    IO Unit := do
  let impl := toImpl control
  let (groups, locals) ← impl.core.atomically do
    let st ← get
    let streams := st.streams
    let groups : WaiterGroups :=
      { unitJoins := st.establishedWaiters
        streamJoins := streams.pendingAccepts
        pendingOpenCompletions := AdmissionQueue.completions streams.pendingOpens
        readEntries := streams.pendingReads
        locals := streams.locals }
    let closedStreams := streams.preserveAllMirrors
    set { st with
          establishedWaiters := []
          streams := { closedStreams with
                        pendingAccepts := []
                        pendingReads := []
                        pendingOpens := AdmissionQueue.empty } }
    pure (groups, groups.locals)
  for (_, streamLocal) in locals do
    if error == .idleTimeout then
      streamLocal.markIdleTimeout
    else
      streamLocal.markConnectionClosed
  for join in groups.unitJoins do
    appendUnitResolution control join (.error error)
  for join in groups.streamJoins do
    appendStreamResolution control join (.error error)
  for completion in groups.pendingOpenCompletions do
    appendStreamCompletionResolution control completion (.error error)
  for entry in groups.readEntries do
    let result ← clientPendingReadResult locals entry error
    appendReadCompletionResolution control entry.completion result

private def notifyClosedIO (control : ClientControl) : IO Unit := do
  let waiters ← (toImpl control).core.atomically do
    let st ← get
    let ws := st.closedWaiters
    set { st with closedWaiters := [] }
    pure ws
  for join in waiters do
    appendUnitResolution control join (.ok ())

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

/-- Apply one transition's processed actions on the owner lane: install the new driver state and
counters, queue any coalesced datagram payloads, apply stream signals, fail waiters on close,
publish the observation, and perform terminal close cleanup. -/
private def finishClientEffectsIO (control : ClientControl)
    (driver : LeaninQuic.DriverState Bridge.Trace) (processed : ProcessedActions)
    (prescanned : List (Quic.StreamId × Array StreamCore.ChunkSlice) := []) :
    IO (Counters × StreamSignals) := do
  let impl := toImpl control
  impl.core.atomically do
    modify fun st => { st with
      driver := driver
      counters := processed.counters
      pendingDatagrams := st.pendingDatagrams ++ processed.datagrams }
  syncClientStreamMirrorsIO control driver (processed.signals.resets.map Prod.fst) prescanned
  applyClientSignalsIO control processed.signals
  if processed.closed?.isSome || driver.state.status == .closed then
    let cause := connectionCloseError processed.closed? driver.state.closeInfo
    failConnectionWaitersIO control cause
  publishObservationIO control driver processed.counters
  if driver.state.status == .closed then
    freeTlsOnce control
    notifyClosedIO control
  pure (processed.counters, processed.signals)

private def applyClientEffects (control : ClientControl)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters)
    (actions : List Quic.Connection.Engine.Action) (policy : SendPolicy)
    (prescanned : List (Quic.StreamId × Array StreamCore.ChunkSlice) := []) :
    LeanIn.Task.EAsync DriverError (Counters × StreamSignals) := do
  let impl := toImpl control
  let processed ←
    match policy with
    | .eager => processActions impl.outputPool impl.endpoint driver counters actions
    | .queue => pure (collectQueuedActions counters actions)
    | .dry => processActionsDry impl.outputPool impl.endpoint driver counters actions
  liftIO (finishClientEffectsIO control driver processed prescanned)

/-- Apply one transition's actions synchronously on the owner lane with datagrams queued for
the turn's coalesced emission pass. Used by live `TurnContext` operations (`IO` result). -/
private def applyClientEffectsQueuedIO (control : ClientControl)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters)
    (actions : List Quic.Connection.Engine.Action) :
    IO (Counters × StreamSignals) := do
  let processed := collectQueuedActions counters actions
  finishClientEffectsIO control driver processed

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
  | .openStream _ _ completion _ => appendStreamCompletionResolution control completion (.error error)
  | .withdrawOpen _ reply => appendUnitResolution control reply (.error error)
  | .acceptStream reply => appendStreamResolution control reply (.error error)
  | .flushStream _ reply => appendUnitResolution control reply (.error error)
  | .finishStream _ reply => appendUnitResolution control reply (.error error)
  | .resetStream _ _ reply => appendUnitResolution control reply (.error error)
  | .stopSending _ _ reply => appendUnitResolution control reply (.error error)
  | .readStream _ _ _ reply => appendReadResolution control reply (.error error)
  | .withdrawRead _ _ reply => appendUnitResolution control reply (.error error)
  | .closeStream _ reply => appendUnitResolution control reply (.error error)

private def failWaitersAndDrain (control : ClientControl) (error : DriverError) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let (groups, locals) ← liftIO (impl.core.atomically do
    let st ← get
    let streams := st.streams
    let groups : WaiterGroups :=
      { unitJoins := st.establishedWaiters ++ st.closedWaiters
        streamJoins := streams.pendingAccepts
        pendingOpenCompletions := AdmissionQueue.completions streams.pendingOpens
        readEntries := streams.pendingReads
        locals := streams.locals }
    set { st with
          establishedWaiters := []
          closedWaiters := []
          streams := { streams with
                        pendingAccepts := []
                        pendingReads := []
                        pendingOpens := AdmissionQueue.empty } }
    pure (groups, groups.locals))
  for (_, streamLocal) in locals do
    liftIO (streamLocal.markClosed)
  for join in groups.unitJoins do
    liftIO (appendUnitResolution control join (.error error))
  for join in groups.streamJoins do
    liftIO (appendStreamResolution control join (.error error))
  for completion in groups.pendingOpenCompletions do
    liftIO (appendStreamCompletionResolution control completion (.error error))
  for entry in groups.readEntries do
    let result ← liftIO (clientPendingReadResult locals entry error)
    liftIO (appendReadCompletionResolution control entry.completion result)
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
    (bytes : Quic.Bytes) (policy : SendPolicy) (toCurrent : Bool) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let (driver, counters) ← liftIO (impl.core.atomically do
    let st ← get
    let c := { st.counters with
      datagramsReceived := st.counters.datagramsReceived + 1
      bytesReceived := st.counters.bytesReceived + bytes.length }
    set { st with counters := c }
    pure (st.driver, c))
  let prescanned := StreamCore.preScanCompleteResponses impl.crypto driver.state bytes
  match ← liftIO (Bridge.step impl.bridge impl.crypto now driver.state (.receiveDatagram bytes)) with
  | .error error =>
      match error with
      | .engine _ => liftIO (publishObservationIO control driver counters)
      | _ => throw error
  | .ok (state', actions) =>
      let driver' := driverOf state' driver.peerAddr actions
      let (_, signals) ← applyClientEffects control driver' counters actions policy prescanned
      liftIO (if toCurrent then recordSignalsCurrent control signals
              else recordSignalsPending control signals)

private def processTimerEngine (control : ClientControl) (now : Quic.Time)
    (policy : SendPolicy) (toCurrent : Bool) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let (driver, counters) ← liftIO (impl.core.atomically do
    let st ← get
    pure (st.driver, st.counters))
  match ← liftIO (Bridge.step impl.bridge impl.crypto now driver.state .timerExpired) with
  | .error error => throw error
  | .ok (state', actions) =>
      let driver' := driverOf state' driver.peerAddr actions
      let (_, signals) ← applyClientEffects control driver' counters actions policy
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
    (policy : SendPolicy) (application : Bool) (code : Nat) (reason : Quic.Bytes)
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
        let (_, signals) ← applyClientEffects control driver' counters actions policy
        liftIO (recordSignalsCurrent control signals)
        liftIO (appendUnitResolution control reply (.ok ()))

private def enqueuePendingOpen (control : ClientControl) (token : Nat)
    (kind : Quic.StreamType)
    (completion : Completion Quic.StreamId) (arm : CancelArm) : IO Bool :=
  (toImpl control).core.atomically do
    let st ← get
    match AdmissionQueue.enqueueBounded st.streams.pendingOpens
        (toImpl control).maxPendingOpens
        { token := token, kind := kind, completion := completion, arm := arm } with
    | some queue =>
        let armInc :=
          (if arm.stop?.isSome then 1 else 0) +
          (if arm.deadlineAt?.isSome then 1 else 0)
        set { st with
              counters := { st.counters with
                cancelArmRegistrations := st.counters.cancelArmRegistrations + armInc }
              streams := { st.streams with pendingOpens := queue } }
        pure true
    | none => pure false

private def clientReadStreamEngine (control : ClientControl) (now : Quic.Time)
    (policy : SendPolicy) (sid : Quic.StreamId) (maxBytes : Nat) (token : Nat)
    (completion : Completion ReadBytesResult) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let (driver, counters) ← liftIO (impl.core.atomically do
    let st ← get
    pure (st.driver, st.counters))
  match ← liftIO (Bridge.step impl.bridge impl.crypto now driver.state
      (.readStream sid maxBytes)) with
  | .error error =>
      let mapped := match error with | .engine cause => mapEngineError cause | other => other
      liftIO (appendReadCompletionResolution control completion (.error mapped))
      match error with
      | .engine _ => pure ()
      | _ => throw error
  | .ok (state', actions) =>
      let driver' := driverOf state' driver.peerAddr actions
      let (_, signals) ← applyClientEffects control driver' counters actions policy
      liftIO (recordSignalsCurrent control signals)
      match signals.datas.find? (fun entry => entry.1 == sid) with
      | some (_, data, _, fin) =>
          if data.size > 0 || fin || maxBytes == 0 then
            liftIO (appendReadCompletionResolution control completion (.ok (.data data fin)))
          else
            liftIO (impl.core.atomically do
              let st ← get
              let streams := st.streams
              let id := streams.nextReadId
              set { st with streams := { streams with
                    nextReadId := id + 1
                    pendingReads := streams.pendingReads ++
                      [({ id := id, sid := sid, token := token,
                          maxBytes := maxBytes, completion := completion } :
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
                        maxBytes := maxBytes, completion := completion } :
                      PendingStreamRead)] } })

private def handleDataMsg (control : ClientControl) (now : Quic.Time)
    (policy : SendPolicy) (msg : DataMsg) : LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  match msg with
  | .openStream kind token completion arm =>
      let (driver, counters, queueEmpty, peerKnown) ← liftIO (impl.core.atomically do
        let st ← get
        pure (st.driver, st.counters,
          AdmissionQueue.isEmpty st.streams.pendingOpens,
          st.driver.state.peerTransportParameters.isSome))
      if !queueEmpty then
        if ← liftIO (enqueuePendingOpen control token kind completion arm) then
          refreshObservation control
        else
          liftIO (appendStreamCompletionResolution control completion (.error .admissionFull))
      else
        match ← liftIO (Bridge.step impl.bridge impl.crypto now driver.state (.openStream kind)) with
        | .error error =>
            let mapped := match error with | .engine cause => mapEngineError cause | other => other
            match error with
            | .engine (.stream .streamLimitExceeded) =>
                if peerKnown then
                  if ← liftIO (enqueuePendingOpen control token kind completion arm) then
                    refreshObservation control
                  else
                    liftIO (appendStreamCompletionResolution control completion
                      (.error .admissionFull))
                else
                  liftIO (appendStreamCompletionResolution control completion (.error mapped))
            | .engine _ =>
                liftIO (appendStreamCompletionResolution control completion (.error mapped))
            | _ =>
                liftIO (appendStreamCompletionResolution control completion (.error mapped))
                throw error
        | .ok (state', actions) =>
            let driver' := driverOf state' driver.peerAddr actions
            let (_, signals) ← applyClientEffects control driver' counters actions policy
            liftIO (recordSignalsCurrent control signals)
            let result : Except DriverError Quic.StreamId :=
              match signals.accepted with
              | sid :: _ => .ok sid
              | [] => .error (.engine .invalidState)
            liftIO (appendStreamCompletionResolution control completion result)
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
          | .ok (some slices) =>
              let data := materializeSlices slices
              let accepted := slicesLength slices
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
                  let (_, signals) ← applyClientEffects control driver' counters actions policy
                  liftIO (recordSignalsCurrent control signals)
                  liftIO (streamLocal.clearAcceptedPrefix accepted)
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
                | some slices => .writeStream sid (materializeSlices slices) true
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
                  let (_, signals) ← applyClientEffects control driver' counters actions policy
                  liftIO (recordSignalsCurrent control signals)
                  match snapshot with
                  | some slices =>
                      liftIO (streamLocal.clearAcceptedPrefix (slicesLength slices))
                  | none => pure ()
                  liftIO (appendUnitResolution control reply (.ok ()))
  | .resetStream sid code reply =>
      let terminal ← liftIO (impl.core.atomically do
        pure (StreamSideState.sendTerminal? (← get).streams sid))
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
                  let (_, signals) ← applyClientEffects control driver' counters actions policy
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
                  let (_, signals) ← applyClientEffects control driver' counters actions policy
                  liftIO (recordSignalsCurrent control signals)
                  match ← liftIO (impl.core.atomically do
                      pure (StreamSideState.findLocal? (← get).streams sid)) with
                  | some streamLocal => liftIO (streamLocal.markStopSendingSent code)
                  | none => pure ()
                  liftIO (appendUnitResolution control reply (.ok ()))
  | .readStream sid maxBytes token reply =>
      let completion := Completion.fromJoin reply
      match ← liftIO (impl.core.atomically do
          pure (StreamSideState.findLocal? (← get).streams sid)) with
      | some streamLocal =>
          match ← liftIO (StreamLocal.readPrecheck streamLocal maxBytes) with
          | .error error =>
              liftIO (appendReadCompletionResolution control completion (.error error))
          | .ok (some result) =>
              liftIO (appendReadCompletionResolution control completion (.ok result))
          | .ok none =>
              clientReadStreamEngine control now policy sid maxBytes token completion
      | none =>
          let terminal ← liftIO (impl.core.atomically do
            pure (StreamSideState.terminal? (← get).streams sid))
          match terminal with
          | some result =>
              liftIO (appendReadCompletionResolution control completion (.ok result))
          | none =>
              clientReadStreamEngine control now policy sid maxBytes token completion
  | .withdrawRead sid token reply =>
      liftIO (impl.core.atomically do
        let st ← get
        let streams := st.streams
        set { st with streams := { streams with
              pendingReads := streams.pendingReads.filter
                (fun entry => !(entry.sid == sid && entry.token == token)) } })
      liftIO (appendUnitResolution control reply (.ok ()))
  | .closeStream sid reply =>
      match ← liftIO (impl.core.atomically do
          pure (StreamSideState.findLocal? (← get).streams sid)) with
      | some streamLocal => liftIO (do let _ ← streamLocal.close; pure ())
      | none => pure ()
      liftIO (appendUnitResolution control reply (.ok ()))

private partial def retryClientOpens (control : ClientControl) (now : Quic.Time)
    (policy : SendPolicy) :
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
              liftIO (appendStreamCompletionResolution control entry.completion (.error mapped))
              refreshObservation control
              match error with
              | .engine _ => retryClientOpens control now policy
              | _ => throw error
      | .ok (state', actions) =>
          liftIO (impl.core.atomically do
            let st ← get
            set { st with streams := { st.streams with
                  pendingOpens := AdmissionQueue.dropHead st.streams.pendingOpens } })
          let driver' := driverOf state' driver.peerAddr actions
          let (_, signals) ← applyClientEffects control driver' counters actions policy
          liftIO (recordSignalsCurrent control signals)
          let result : Except DriverError Quic.StreamId :=
            match signals.accepted with
            | sid :: _ => .ok sid
            | [] => .error (.engine .invalidState)
          liftIO (appendStreamCompletionResolution control entry.completion result)
          retryClientOpens control now policy

private partial def retryClientAccepts (control : ClientControl) (now : Quic.Time)
    (policy : SendPolicy) :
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
          retryClientAccepts control now policy
      | .ok (state', actions) =>
          let driver' := driverOf state' driver.peerAddr actions
          let (_, signals) ← applyClientEffects control driver' counters actions policy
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
              retryClientAccepts control now policy
          | [] => pure ()

private partial def retryClientReads (control : ClientControl) (now : Quic.Time)
    (policy : SendPolicy) (pending : List PendingStreamRead) (resolvedIds : List Nat) :
    LeanIn.Task.EAsync DriverError (List Nat) := do
  let impl := toImpl control
  match pending with
  | [] => pure resolvedIds
  | entry :: rest =>
      let local? ← liftIO (impl.core.atomically do
        pure (StreamSideState.findLocal? (← get).streams entry.sid))
      let precheck ← match local? with
        | some streamLocal => liftIO (StreamLocal.readPrecheck streamLocal entry.maxBytes)
        | none =>
            let terminal ← liftIO (impl.core.atomically do
              pure (StreamSideState.terminal? (← get).streams entry.sid))
            pure (match terminal with
              | some result => Except.ok (some result)
              | none => Except.ok none)
      match precheck with
      | .error error =>
          liftIO (appendReadCompletionResolution control entry.completion (.error error))
          retryClientReads control now policy rest (entry.id :: resolvedIds)
      | .ok (some result) =>
          liftIO (appendReadCompletionResolution control entry.completion (.ok result))
          retryClientReads control now policy rest (entry.id :: resolvedIds)
      | .ok none =>
          let (driver, counters) ← liftIO (impl.core.atomically do
            let st ← get
            pure (st.driver, st.counters))
          match ← liftIO (Bridge.step impl.bridge impl.crypto now driver.state
              (.readStream entry.sid entry.maxBytes)) with
          | .error error =>
              let mapped := match error with | .engine cause => mapEngineError cause | other => other
              liftIO (appendReadCompletionResolution control entry.completion (.error mapped))
              retryClientReads control now policy rest (entry.id :: resolvedIds)
          | .ok (state', actions) =>
              let driver' := driverOf state' driver.peerAddr actions
              let (_, signals) ← applyClientEffects control driver' counters actions policy
              liftIO (recordSignalsCurrent control signals)
              match signals.datas.find? (fun item => item.1 == entry.sid) with
              | some (_, data, _, fin) =>
                  if data.size > 0 || fin || entry.maxBytes == 0 then
                    liftIO (appendReadCompletionResolution control entry.completion
                      (.ok (.data data fin)))
                    retryClientReads control now policy rest (entry.id :: resolvedIds)
                  else
                    retryClientReads control now policy rest resolvedIds
              | none =>
                  retryClientReads control now policy rest resolvedIds

private def retryPendingReads (control : ClientControl) (now : Quic.Time)
    (policy : SendPolicy) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let pending ← liftIO (impl.core.atomically do pure (← get).streams.pendingReads)
  let resolvedIds ← retryClientReads control now policy pending []
  if !resolvedIds.isEmpty then
    liftIO (impl.core.atomically do
      let st ← get
      let streams := st.streams
      set { st with streams := { streams with
            pendingReads := streams.pendingReads.filter (fun entry => !resolvedIds.contains entry.id) } })

private def retryClientWaiters (control : ClientControl) (now : Quic.Time)
    (policy : SendPolicy) :
    LeanIn.Task.EAsync DriverError Unit := do
  retryClientAccepts control now policy
  retryPendingReads control now policy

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
    (policy : SendPolicy) (action : TurnAction) :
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
        let (_, signals) ← applyClientEffects control driver' counters actions policy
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
              streamLocal.writeBytes (ByteArray.mk data.toArray)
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
            | .ok (some slices) =>
                applyEvent (.writeStream sid (materializeSlices slices) false)
                  (liftIO (streamLocal.clearAcceptedPrefix (slicesLength slices)))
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
    (events : List TurnEvent) (policy : SendPolicy) :
    LeanIn.Task.EAsync DriverError StepOutput := do
  let impl := toImpl control
  let turnState ← liftIO (impl.core.atomically do pure (← get).turnState)
  let (turnState', out) ←
    stepWith (m := LeanIn.Task.EAsync DriverError) turnState impl.turnConfig impl.hook
      impl.ownerLane now events
      (fun action => liveApplyAction control now policy action)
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
    | .packet bytes => processPacketEngine control now bytes .dry false
    | .timerExpired _ => processTimerEngine control now .dry false
    | _ => pure ()
  let out ← runStepWithHook control now (pending ++ events) .dry
  liftIO (impl.core.atomically do
    modify fun st => { st with turnBusy := false })
  flushResolutions control
  pure out

/-! ## Live turn support: snapshots, change detection, batches, wake, coalesced emission -/

private def tpNat (value : Option Quic.Varint) : Nat :=
  match value with
  | some v => v.value
  | none => 0

private def emptyConnectionSnapshot : ConnectionSnapshot :=
  { status := .handshaking
    draining := false
    closed := false
    closeInfo := none
    idleDeadline := none
    handshakeComplete := false
    handshakeConfirmed := false
    peerStreamsKnown := false
    sendCredit := 0
    localMaxData := 0
    peerMaxData := 0
    localMaxStreamsBidi := 0
    localMaxStreamsUni := 0
    peerMaxStreamsBidi := 0
    peerMaxStreamsUni := 0
    peerStreamCreditBidi := none
    peerStreamCreditUni := none
    availableBidiSlots := 0
    availableUniSlots := 0
    pendingStreamOpens := 0 }

private def connectionSnapshotOf (driver : LeaninQuic.DriverState Bridge.Trace)
    (streams : StreamSideState) : ConnectionSnapshot :=
  let st := driver.state
  let tbl := st.streams
  let localTp := st.config.localTransportParameters
  let (creditBidi, creditUni) := StreamCore.peerStreamCredits st
  { status := st.status
    draining := st.status == .closing
    closed := st.status == .closed
    closeInfo := st.closeInfo
    idleDeadline := st.idleDeadline
    handshakeComplete := st.handshakeComplete
    handshakeConfirmed := st.handshakeConfirmed
    peerStreamsKnown := st.peerTransportParameters.isSome
    sendCredit := tbl.sendFlow.maxData - tbl.sendFlow.total
    localMaxData := tpNat localTp.initialMaxData
    peerMaxData := tbl.sendFlow.maxData
    localMaxStreamsBidi := tpNat localTp.initialMaxStreamsBidi
    localMaxStreamsUni := tpNat localTp.initialMaxStreamsUni
    peerMaxStreamsBidi := tbl.localBidi.maxStreams
    peerMaxStreamsUni := tbl.localUni.maxStreams
    peerStreamCreditBidi := creditBidi
    peerStreamCreditUni := creditUni
    availableBidiSlots := creditBidi.getD 0
    availableUniSlots := creditUni.getD 0
    pendingStreamOpens := AdmissionQueue.depth streams.pendingOpens }

private def streamSnapshotOf (driver : LeaninQuic.DriverState Bridge.Trace)
    (streams : StreamSideState) (defaultMaxBuffer : Nat) (sid : Quic.StreamId) :
    IO (Option StreamSnapshot) := do
  match driver.state.streams.entries.find? (fun entry => entry.id == sid) with
  | none => pure none
  | some entry =>
      let view? ←
        match streams.findLocal? sid with
        | some streamLocal => do
            let view ← streamLocal.view
            pure (some view)
        | none => pure none
      let viewClosed := (view?.map (fun view => view.closed)).getD false
      let viewLocalClosed := (view?.map (fun view => view.localClosed)).getD false
      let viewFinished := (view?.map (fun view => view.finished)).getD false
      let viewFinDelivered := (view?.map (fun view => view.finDelivered)).getD false
      let viewPeerReset := view?.map (fun view => view.peerReset.isSome) |>.getD false
      let viewRecvTerminal :=
        view?.map (fun view =>
          view.peerReset.isSome || view.connectionClosed || view.idleTimedOut) |>.getD false
      let viewCompleteMirror :=
        view?.map (fun view => view.recvFin && !view.finDelivered) |>.getD false
      let viewMirrorAvailable := (view?.map (fun view => view.recvUnreadLength)).getD 0
      let viewStopSendingSent : Option Nat :=
        match view? with
        | some view => view.stopSendingSent
        | none => none
      let viewPeerStopped : Option Nat :=
        match view? with
        | some view => view.peerStopped
        | none => none
      let sideStopped := StreamSideState.peerStopped? streams sid
      let stoppedReceived : Option Nat :=
        match viewPeerStopped with
        | some code => some code
        | none => sideStopped
      let sendBuffered := (view?.map (fun view => view.bufferLength)).getD 0
      let sendBufferMax := (view?.map (fun view => view.maxBuffer)).getD defaultMaxBuffer
      let streamCredit :=
        match entry.send with
        | some send => satSub send.maxData send.nextOffset
        | none => 0
      let connCredit :=
        satSub driver.state.streams.sendFlow.maxData driver.state.streams.sendFlow.total
      let room := satSub sendBufferMax sendBuffered
      let writeCapacity :=
        if entry.send.isNone then 0 else min (min streamCredit connCredit) room
      let resetReceived := entry.resetCode.map (fun code => code.value)
      let finSent :=
        match entry.send with
        | some send => send.state == .sent
        | none => false
      let resetSent :=
        match entry.send with
        | some send => send.resetCode.map (fun code => code.value)
        | none => none
      let closed :=
        viewClosed || driver.state.status == .closing || driver.state.status == .closed
      let peerClosed :=
        entry.finSeen || viewPeerReset || resetReceived.isSome
      let recvAvailable :=
        match view? with
        | some view =>
            if view.localClosed then 0
            else if viewRecvTerminal then
              if viewCompleteMirror then viewMirrorAvailable else 0
            else viewMirrorAvailable
        | none =>
            match streams.mirrorOf? sid with
            | some (chunks, _) => StreamCore.slicesLength chunks
            | none => (driver.state.streamDataAvailable sid).length
      pure (some
        { initiator := entry.initiator
          kind := entry.kind
          localClosed := viewLocalClosed
          peerClosed := peerClosed
          finSent := finSent
          finReceived := entry.finSeen
          finDelivered := entry.finDelivered || viewFinDelivered
          resetSent := resetSent
          resetReceived := resetReceived
          stopSendingSent := viewStopSendingSent
          stopSendingReceived := stoppedReceived
          sendBuffered := sendBuffered
          sendBufferMax := sendBufferMax
          writeCapacity := writeCapacity
          recvAvailable := recvAvailable
          finished := viewFinished
          closed := closed })

private def knownStreamIds (driver : LeaninQuic.DriverState Bridge.Trace)
    (streams : StreamSideState) : List Quic.StreamId :=
  let engineIds := driver.state.streams.entries.map (fun entry => entry.id)
  let localIds := streams.locals.map Prod.fst
  engineIds ++ localIds.filter (fun sid => !engineIds.contains sid)

private def streamTrackOf (driver : LeaninQuic.DriverState Bridge.Trace)
    (streams : StreamSideState) (entry : Quic.Connection.Engine.StreamEntry) :
    IO StreamTrack := do
  let closed ←
    match streams.findLocal? entry.id with
    | some streamLocal => streamLocal.isClosed
    | none => pure false
  let resetCode := entry.resetCode.map (fun code => code.value)
  let sendCredit :=
    match entry.send with
    | some send => send.maxData - send.nextOffset
    | none => 0
  pure
    { sid := entry.id
      sendCredit := sendCredit
      recvAvailable := (driver.state.streamDataAvailable entry.id).length
      finSeen := entry.finSeen
      finDelivered := entry.finDelivered
      resetCode := resetCode
      closed := closed }

private def recordLiveEvent (control : ClientControl) (toPending : Bool)
    (event : TurnEvent) : IO Unit :=
  if toPending then recordPendingTurnEvent control event
  else recordTurnEvent control event

/-- Compare the live engine and stream-local state against the state observed at the end of the
previous live turn and record each newly observed change as a `TurnEvent`: peer stream opens
exactly once per admitted stream, readable/FIN/reset/STOP_SENDING readiness, stream close,
per-stream and connection send-credit changes, `MAX_STREAMS` updates, and draining/close/status
transitions. -/
private def detectLiveChanges (control : ClientControl) (toPending : Bool) : IO Unit := do
  let impl := toImpl control
  let (driver, streams, prevConn?, prevStreams, prevPeers) ← impl.core.atomically do
    let st ← get
    pure (st.driver, st.streams, st.lastConnSnapshot?, st.trackedStreams,
      st.trackedPeerStreams)
  let conn := connectionSnapshotOf driver streams
  let entries := driver.state.streams.entries
  let mut events : List TurnEvent := []
  let mut newPeers := prevPeers
  for entry in entries do
    if !(entry.initiator == driver.state.config.role) then
      if !(prevPeers.any (fun peer => peer.1 == entry.id)) then
        events := events ++ [.streamOpened entry.id entry.kind]
        if !(newPeers.any (fun peer => peer.1 == entry.id)) then
          newPeers := newPeers ++ [(entry.id, entry.kind)]
  let mut tracks : List StreamTrack := []
  for entry in entries do
    let track ← streamTrackOf driver streams entry
    tracks := tracks ++ [track]
    match prevStreams.find? (fun prev => prev.sid == entry.id) with
    | none => pure ()
    | some prev =>
        if track.recvAvailable > prev.recvAvailable
            || (track.finSeen && !prev.finSeen)
            || (track.resetCode != prev.resetCode && track.resetCode.isSome) then
          events := events ++ [.streamReadable entry.id]
        if track.closed && !prev.closed then
          events := events ++ [.streamClosed entry.id]
        if track.sendCredit != prev.sendCredit then
          events := events ++ [.streamCredit entry.id track.sendCredit]
  match prevConn? with
  | none => pure ()
  | some prev =>
      if conn.status != prev.status then
        events := events ++ [.connectionStatus conn.status]
        if conn.draining != prev.draining || conn.closed != prev.closed then
          events := events ++ [.connectionDraining conn.closeInfo]
      else if conn.draining != prev.draining || conn.closeInfo != prev.closeInfo then
        events := events ++ [.connectionDraining conn.closeInfo]
      if conn.sendCredit != prev.sendCredit then
        events := events ++ [.connectionCredit conn.sendCredit]
      if conn.peerMaxStreamsBidi != prev.peerMaxStreamsBidi
          || conn.peerMaxStreamsUni != prev.peerMaxStreamsUni then
        events := events ++ [.maxStreamsUpdated conn.peerMaxStreamsBidi conn.peerMaxStreamsUni]
  for event in events do
    recordLiveEvent control toPending event
  impl.core.atomically do
    let st ← get
    set { st with
      lastConnSnapshot? := some conn
      trackedStreams := tracks
      trackedPeerStreams := newPeers }

private def wakeOrder : List TurnWake :=
  [.network, .timer, .appWake, .readable, .credit, .connection]

private def canonicalWakes (wakes : List TurnWake) : List TurnWake :=
  wakeOrder.filter (fun wake => wakes.contains wake)

private def wakeOfEvent : TurnEvent → Option TurnWake
  | .packet _ => some .network
  | .timerExpired _ => some .timer
  | .streamAccepted _ => some .readable
  | .streamData _ data fin => if data.isEmpty && !fin then none else some .readable
  | .streamReset _ _ => some .readable
  | .streamStopped _ _ => none
  | .streamOpened _ _ => some .readable
  | .streamReadable _ => some .readable
  | .streamClosed _ => some .readable
  | .streamCredit _ _ => some .credit
  | .connectionCredit _ => some .credit
  | .maxStreamsUpdated _ _ => some .credit
  | .connectionStatus _ => some .connection
  | .connectionDraining _ => some .connection

private def isPacketTurnEvent : TurnEvent → Bool
  | .packet _ => true
  | _ => false

private def countPacketTurnEvents (events : List TurnEvent) : Nat :=
  events.foldl (fun count event => if isPacketTurnEvent event then count + 1 else count) 0

private def takeLiveBatchGo (maxEvents maxPackets : Nat) (events : List TurnEvent)
    (takenRev : List TurnEvent) (eventCount packetCount : Nat) :
    List TurnEvent × List TurnEvent :=
  match events with
  | [] => (takenRev.reverse, [])
  | event :: rest =>
      if eventCount >= maxEvents then
        (takenRev.reverse, event :: rest)
      else if isPacketTurnEvent event && packetCount >= maxPackets then
        (takenRev.reverse, event :: rest)
      else
        let nextPackets := if isPacketTurnEvent event then packetCount + 1 else packetCount
        takeLiveBatchGo maxEvents maxPackets rest (event :: takenRev) (eventCount + 1)
          nextPackets

private def readableStreamsNow (driver : LeaninQuic.DriverState Bridge.Trace)
    (streams : StreamSideState) : IO (List Quic.StreamId) := do
  let mut readable : List Quic.StreamId := []
  for entry in driver.state.streams.entries do
    let peerReset ←
      match streams.findLocal? entry.id with
      | some streamLocal => do
          let view ← streamLocal.view
          pure view.peerReset.isSome
      | none => pure false
    let available := (driver.state.streamDataAvailable entry.id).length
    if available > 0
        || (entry.finSeen && !entry.finDelivered)
        || entry.resetCode.isSome
        || peerReset then
      readable := readable ++ [entry.id]
  pure readable

/-- Select the next bounded round-robin slice of readable streams using the persistent cursor
and `maxReadableStreamsPerTurn`, advancing the cursor past the selected streams. -/
private def selectReadableStreams (control : ClientControl)
    (readable : List Quic.StreamId) : IO (List Quic.StreamId) := do
  let impl := toImpl control
  impl.core.atomically do
    let st ← get
    let cap := Nat.max 1 impl.turnConfig.maxReadableStreamsPerTurn
    let total := readable.length
    let taken := min cap total
    let slice :=
      if total == 0 then []
      else
        let start := st.readableCursor % total
        (List.range taken).filterMap (fun index => readable[(start + index) % total]?)
    let nextCursor := if total == 0 then 0 else (st.readableCursor + taken) % total
    set { st with readableCursor := nextCursor }
    pure slice

private def takeLiveBatch (control : ClientControl) (_now : Quic.Time)
    (extraWakes : List TurnWake) :
    IO (List TurnEvent × List TurnWake × List Quic.StreamId) := do
  let impl := toImpl control
  let cfg := impl.turnConfig
  let maxEvents := Nat.max 1 cfg.maxEventsPerTurn
  let maxPackets := Nat.max 1 cfg.maxPacketsPerTurn
  let combined ← impl.core.atomically do
    let st ← get
    set { st with turnEventsAccum := [] }
    pure st.turnEventsAccum
  let (batchEvents, restEvents) := takeLiveBatchGo maxEvents maxPackets combined [] 0 0
  impl.core.atomically do
    modify fun st => { st with pendingTurnEvents := restEvents ++ st.pendingTurnEvents }
  let (driver, streams) ← impl.core.atomically do
    let st ← get
    pure (st.driver, st.streams)
  let readableAll ← readableStreamsNow driver streams
  let readable ← selectReadableStreams control readableAll
  let derived := batchEvents.filterMap wakeOfEvent
  pure (batchEvents, canonicalWakes (extraWakes ++ derived), readable)

/-- Emit one coalesced pass of queued outbound datagrams, bounded by `maxPacketsPerTurn`,
updating sent counters and scheduling a follow-up turn when overflow remains. -/
private def emitPendingDatagrams (control : ClientControl) (countCoalesced : Bool) :
    LeanIn.Task.EAsync DriverError Bool := do
  let impl := toImpl control
  let maxPackets := Nat.max 1 impl.turnConfig.maxPacketsPerTurn
  let (taken, peerAddr) ← liftIO (impl.core.atomically do
    let st ← get
    let taken := st.pendingDatagrams.take maxPackets
    let rest := st.pendingDatagrams.drop maxPackets
    set { st with
      pendingDatagrams := rest
      appWakePending := st.appWakePending || !rest.isEmpty }
    pure (taken, st.driver.peerAddr))
  if taken.isEmpty then
    pure false
  else
    match peerAddr with
    | none => throw (.endpoint "connection has no peer address for coalesced send")
    | some target =>
        for bytes in taken do
          let (result, reused) ← sendDatagramPooled impl.outputPool impl.endpoint bytes target
          match result with
          | .ok () =>
              liftIO (impl.core.atomically do
                modify fun st => { st with
                  counters := { st.counters with
                    datagramsSent := st.counters.datagramsSent + 1
                    bytesSent := st.counters.bytesSent + bytes.length
                    sendBufferReuses :=
                      st.counters.sendBufferReuses + (if reused then 1 else 0) } })
          | .error error => throw (.transport error)
    let (driver, counters) ← liftIO (impl.core.atomically do
      let st ← get
      if countCoalesced then
        set { st with coalescedEmissions := st.coalescedEmissions + 1 }
      pure (st.driver, st.counters))
    liftIO (publishObservationIO control driver counters)
    pure true

private def publishLiveTurnObservation (control : ClientControl) : IO Unit := do
  let impl := toImpl control
  let core ← impl.core.atomically do pure (← get)
  let (udpStarted, udpRetained) ← impl.shared.atomically do
    let st ← get
    pure (st.turnObservation.udpReceivesStarted, st.turnObservation.udpReceiveRetained)
  impl.shared.atomically do
    modify fun st => { st with
      turnObservation :=
        { ownerTurns := core.liveTurns
          hookInvocations := 0
          udpReceivesStarted := udpStarted
          udpReceiveRetained := udpRetained
          batchEventsHighWater := core.liveHighEvents
          batchPacketsHighWater := core.liveHighPackets
          batchActionsHighWater := 0
          deferredPending := 0
          deferredApplied := 0
          liveHookInvocations := core.liveHookInvocations
          hookFailures := core.hookFailures
          lastHookError := core.lastHookError
          coalescedEmissions := core.coalescedEmissions } }

/-- Resolve the retained application-wake join so a task parked in `selectOwner` wakes when an
owner-lane `requestTurn`/`requestTurnAt` arrives. -/
private def resolveAppWakeJoin (control : ClientControl) : IO Unit := do
  let impl := toImpl control
  let arms ← readArms control
  let join ←
    match arms.appWake? with
    | some join => pure join
    | none =>
        let fresh ← LeanIn.Task.Join.new
        impl.arms.atomically do
          let cur ← get
          match cur.appWake? with
          | some existing => pure existing
          | none =>
              set { cur with appWake? := some fresh }
              pure fresh
  LeanIn.Task.Join.resolveFirst join (ownerPushOf impl.wake) ()

private def requestAppTurnIO (control : ClientControl) : IO Unit := do
  let impl := toImpl control
  impl.core.atomically do
    modify fun st => { st with appWakePending := true }
  resolveAppWakeJoin control

private def requestAppTurnAtIO (control : ClientControl) (deadline : Quic.Time) : IO Unit := do
  let impl := toImpl control
  impl.core.atomically do
    modify fun st => { st with
      appWakePending := true
      appDeadline := some
        (match st.appDeadline with
          | some existing => min existing deadline
          | none => deadline) }
  resolveAppWakeJoin control

private def seedStreamLocalTerminal (control : ClientControl) (sid : Quic.StreamId)
    (streamLocal : StreamLocal) : IO Unit := do
  let impl := toImpl control
  let stopped ← isStopped control
  let (codes, stoppedCode?, connectionClosed, idleTimedOut, mirror?) ← impl.core.atomically do
    let st ← get
    let idleTimedOut :=
      match st.observation.closeInfo with
      | some info => info.source == Quic.Connection.Engine.CloseSource.idleTimeout
      | none => false
    let mirror? :=
      match st.streams.mirrorOf? sid with
      | some found => some found
      | none => StreamCore.engineRecvMirror st.driver.state sid
    pure (st.streams.terminal? sid,
      st.streams.peerStopped? sid,
      st.observation.status == .closing || st.observation.status == .closed,
      idleTimedOut, mirror?)
  match mirror? with
  | some (unread, completeFin) => streamLocal.seedRecv unread completeFin
  | none => pure ()
  match stoppedCode? with
  | some code => streamLocal.markStopped code
  | none => pure ()
  if stopped then
    streamLocal.markClosed
  else if connectionClosed then
    if idleTimedOut then streamLocal.markIdleTimeout
    else streamLocal.markConnectionClosed
  else
    match codes with
    | some (.reset code) => streamLocal.markReset code
    | _ => pure ()

/-- Return the single registered `StreamLocal` for `sid`, creating and registering one with the
configured send-buffer bound and connection terminal state when none exists yet. -/
def ensureStreamLocal (control : ClientControl) (sid : Quic.StreamId) : IO StreamLocal := do
  let impl := toImpl control
  let existing? ← impl.core.atomically do
    pure (StreamSideState.findLocal? (← get).streams sid)
  match existing? with
  | some streamLocal => pure streamLocal
  | none =>
      let streamLocal ← StreamLocal.newOwner impl.maxSendBufferBytes (ownerPushOf impl.wake)
      let (result, added) ← impl.core.atomically do
        let st ← get
        match StreamSideState.findLocal? st.streams sid with
        | some existing => pure (existing, false)
        | none =>
            set { st with streams := { st.streams with
                  locals := st.streams.locals ++ [(sid, streamLocal)] } }
            pure (streamLocal, true)
      if added then
        seedStreamLocalTerminal control sid result
      pure result

private def directIdleOK (control : ClientControl) :
    LeanIn.Task.EAsync DriverError Unit := do
  let busy ← liftIO ((toImpl control).core.atomically do
    let st ← get
    pure st.turnBusy)
  if busy then throw .turnReentrant else pure ()

private def scheduleDirectEmission (control : ClientControl) : IO Unit := do
  let pending ← (toImpl control).core.atomically do
    let st ← get
    pure (!st.pendingDatagrams.isEmpty)
  if pending then requestAppTurnIO control

/-- Settle a direct owner-lane transition: a live-hook session schedules one follow-up actor
turn (carrying `.appWake`) for its hook and coalesced emission pass, while a non-live session
emits queued datagrams on its owner-lane path immediately (preserving eager-send timing) and
schedules a follow-up only for emission overflow. -/
private def settleDirectTurn (control : ClientControl)
    (forceLiveSchedule : Bool := true) :
    LeanIn.Task.EAsync DriverError Unit := do
  if (toImpl control).liveHook.isSome then
    if forceLiveSchedule then
      liftIO (requestAppTurnIO control)
    else
      liftIO (scheduleDirectEmission control)
  else
    let pending ← liftIO ((toImpl control).core.atomically do
      let st ← get
      pure (!st.pendingDatagrams.isEmpty))
    if pending then
      let _ ← emitPendingDatagrams control false
      let rest ← liftIO ((toImpl control).core.atomically do
        let st ← get
        pure (!st.pendingDatagrams.isEmpty))
      if rest then
        liftIO (requestAppTurnIO control)
      else
        pure ()
    else
      pure ()

/-- Apply one engine transition inline on the owner lane with the `.queue` send policy,
publishing its effects and recording its signals as pending turn events. -/
private def directEngineStepIO (control : ClientControl) (now : Quic.Time)
    (event : Quic.Connection.Engine.Event) :
    IO (Except DriverError StreamSignals) := do
  let impl := toImpl control
  let (driver, counters) ← impl.core.atomically do
    let st ← get
    pure (st.driver, st.counters)
  match ← Bridge.step impl.bridge impl.crypto now driver.state event with
  | .error error => pure (.error (mapHookError error))
  | .ok (state', actions) =>
      let driver' := driverOf state' driver.peerAddr actions
      let (_, signals) ← applyClientEffectsQueuedIO control driver' counters actions
      recordSignalsPending control signals
      pure (.ok signals)

private def directWriteBytes (control : ClientControl) (_sid : Quic.StreamId)
    (streamLocal : StreamLocal) (bytes : ByteArray) :
    LeanIn.Task.EAsync DriverError Unit := do
  directIdleOK control
  StreamLocal.writeBytes streamLocal bytes

private def directWriteOwned (control : ClientControl) (_sid : Quic.StreamId)
    (streamLocal : StreamLocal) (chunks : Array ByteArray) :
    LeanIn.Task.EAsync DriverError Nat := do
  directIdleOK control
  StreamLocal.writeOwned streamLocal chunks

private def directFlush (control : ClientControl) (sid : Quic.StreamId)
    (streamLocal : StreamLocal) : LeanIn.Task.EAsync DriverError Unit := do
  directIdleOK control
  match ← liftIO streamLocal.precheck with
  | .error error => throw error
  | .ok () =>
      match ← liftIO streamLocal.flushSnapshot with
      | .error error => throw error
      | .ok none => pure ()
      | .ok (some slices) =>
          let data := materializeSlices slices
          let accepted := slicesLength slices
          let now ← liftIO (toImpl control).clock.now
          match ← liftIO (directEngineStepIO control now (.writeStream sid data false)) with
          | .error error => throw error
          | .ok _ =>
              liftIO (streamLocal.clearAcceptedPrefix accepted)
              settleDirectTurn control

private def directFinish (control : ClientControl) (sid : Quic.StreamId)
    (streamLocal : StreamLocal) : LeanIn.Task.EAsync DriverError Unit := do
  directIdleOK control
  match ← liftIO streamLocal.precheck with
  | .error error => throw error
  | .ok () =>
      match ← liftIO streamLocal.beginFinish with
      | .error error => throw error
      | .ok true => pure ()
      | .ok false =>
          match ← liftIO streamLocal.flushSnapshot with
          | .error error => throw error
          | .ok snapshot =>
              let now ← liftIO (toImpl control).clock.now
              let event : Quic.Connection.Engine.Event :=
                match snapshot with
                | some slices => .writeStream sid (materializeSlices slices) true
                | none => .finishStream sid
              match ← liftIO (directEngineStepIO control now event) with
              | .error error => throw error
              | .ok _ =>
                  match snapshot with
                  | some slices =>
                      liftIO (streamLocal.clearAcceptedPrefix (slicesLength slices))
                  | none => pure ()
                  liftIO streamLocal.markFinished
                  settleDirectTurn control

private def directReset (control : ClientControl) (sid : Quic.StreamId)
    (streamLocal : StreamLocal) (code : Nat) : LeanIn.Task.EAsync DriverError Unit := do
  directIdleOK control
  match ← liftIO streamLocal.precheck with
  | .error error => throw error
  | .ok () =>
      let terminal ← liftIO ((toImpl control).core.atomically do
        pure ((← get).streams.sendTerminal? sid))
      match terminal with
      | some (.reset peerCode) => throw (.streamReset peerCode)
      | some (.stopped peerCode) => throw (.streamStopped peerCode)
      | _ =>
          match varintOfCode code with
          | .error error => throw error
          | .ok varint =>
              let now ← liftIO (toImpl control).clock.now
              match ← liftIO (directEngineStepIO control now (.resetStream sid varint)) with
              | .error error => throw error
              | .ok _ =>
                  liftIO streamLocal.clearBuffer
                  settleDirectTurn control

private def directStopSending (control : ClientControl) (sid : Quic.StreamId)
    (streamLocal : StreamLocal) (code : Nat) : LeanIn.Task.EAsync DriverError Unit := do
  directIdleOK control
  match ← liftIO streamLocal.stopSendingPrecheck with
  | .error error => throw error
  | .ok () =>
      let terminal ← liftIO ((toImpl control).core.atomically do
        pure ((← get).streams.terminal? sid))
      match terminal with
      | some (.reset peerCode) => throw (.streamReset peerCode)
      | _ =>
          match varintOfCode code with
          | .error error => throw error
          | .ok varint =>
              let now ← liftIO (toImpl control).clock.now
              match ← liftIO (directEngineStepIO control now (.stopSending sid varint)) with
              | .error error => throw error
              | .ok _ =>
                  liftIO (streamLocal.markStopSendingSent code)
                  settleDirectTurn control

private def finishDirectRead (streamLocal : StreamLocal) (result : ReadBytesResult) :
    IO ReadBytesResult := do
  match result with
  | .data _ true => streamLocal.markFinDelivered
  | _ => pure ()
  pure result

private def directReadAttemptIO (control : ClientControl) (now : Quic.Time)
    (sid : Quic.StreamId) (maxBytes : Nat) :
    IO (Except DriverError (Option ReadBytesResult)) := do
  let terminal ← (toImpl control).core.atomically do
    pure ((← get).streams.terminal? sid)
  match terminal with
  | some result => pure (.ok (some result))
  | none =>
    match ← directEngineStepIO control now (.readStream sid maxBytes) with
    | .error error => pure (.error error)
    | .ok signals =>
        match signals.datas.find? (fun item => item.1 == sid) with
        | some (_, data, _, fin) =>
            if data.size > 0 || fin || maxBytes == 0 then
                let result : ReadBytesResult :=
                  if data.size > 0 then .data data fin
                  else if fin then .data ByteArray.empty true
                  else .data ByteArray.empty false
                pure (.ok (some result))
              else pure (.ok none)
          | none =>
              if maxBytes == 0 then
                pure (.ok (some (.data ByteArray.empty false)))
              else pure (.ok none)

private def registerPendingReadIO (control : ClientControl) (sid : Quic.StreamId)
    (maxBytes : Nat) (token : Nat)
    (completion : Completion ReadBytesResult) (arm : CancelArm := {}) : IO Unit :=
  (toImpl control).core.atomically do
    let st ← get
    let streams := st.streams
    let id := streams.nextReadId
    let armInc :=
      (if arm.stop?.isSome then 1 else 0) +
      (if arm.deadlineAt?.isSome then 1 else 0)
    set { st with
          counters := { st.counters with
            cancelArmRegistrations := st.counters.cancelArmRegistrations + armInc }
          streams := { streams with
            nextReadId := id + 1
            pendingReads := streams.pendingReads ++
              [({ id := id, sid := sid, token := token,
                  maxBytes := maxBytes, completion := completion, arm := arm } :
                PendingStreamRead)] } }

private def directRead (control : ClientControl) (sid : Quic.StreamId)
    (streamLocal : StreamLocal) (maxBytes : Nat) :
    LeanIn.Task.EAsync DriverError ReadBytesResult := do
  directIdleOK control
  match ← liftIO (StreamLocal.readPrecheck streamLocal maxBytes) with
  | .error error => throw error
  | .ok (some result) => pure result
  | .ok none =>
      let now ← liftIO (toImpl control).clock.now
      match ← liftIO (directReadAttemptIO control now sid maxBytes) with
      | .error error => throw error
      | .ok (some result) =>
          settleDirectTurn control
          liftIO (finishDirectRead streamLocal result)
      | .ok none =>
          let token ← liftIO (StreamLocal.allocPendingToken streamLocal)
          let result ← StreamCore.suspend fun completion => do
            liftIO (registerPendingReadIO control sid maxBytes token completion)
            settleDirectTurn control
            pure ()
          liftIO (finishDirectRead streamLocal result)

private def directReadCancelable (control : ClientControl) (sid : Quic.StreamId)
    (streamLocal : StreamLocal) (maxBytes : Nat)
    (_hooks : LeanIn.Runtime.Hooks) (clock : LeanIn.Runtime.Clock)
    (stop : LeanIn.Task.Task Unit)
    (deadline : Option Std.Time.Millisecond.Offset) :
    LeanIn.Task.EAsync DriverError ReadBytesResult := do
  directIdleOK control
  match ← liftIO (StreamLocal.readPrecheck streamLocal maxBytes) with
  | .error error => throw error
  | .ok (some result) => pure result
  | .ok none =>
      let now ← liftIO (toImpl control).clock.now
      match ← liftIO (directReadAttemptIO control now sid maxBytes) with
      | .error error => throw error
      | .ok (some result) =>
          settleDirectTurn control
          liftIO (finishDirectRead streamLocal result)
      | .ok none =>
          let nowDeadline ← liftIO clock.now
          match ← liftIO (LeanIn.Task.Join.value? stop.cell) with
          | some () => throw .cancelled
          | none => pure ()
          let deadlineAt? ← match deadline with
            | none => pure (none : Option Quic.Time)
            | some offset =>
                let atNanos : Quic.Time :=
                  nowDeadline + offset.toInt.toNat * 1000000
                if decide (atNanos ≤ nowDeadline) then throw .deadline
                else pure (some atNanos)
          let token ← liftIO (StreamLocal.allocPendingToken streamLocal)
          let result ← StreamCore.suspend fun completion => do
            liftIO (registerPendingReadIO control sid maxBytes token completion
              { stop? := some stop, deadlineAt? := deadlineAt? })
            refreshObservation control
            settleDirectTurn control
            liftIO (requestAppTurnIO control)
            pure ()
          liftIO (finishDirectRead streamLocal result)

private def nextOpenTokenIO (control : ClientControl) : IO Nat :=
  (toImpl control).core.atomically do
    let st ← get
    let streams := st.streams
    let token := streams.nextOpenToken
    set { st with streams := { streams with nextOpenToken := token + 1 } }
    pure token

private def openArmPrecheck (control : ClientControl)
    (stop? : Option (LeanIn.Task.Task Unit))
    (deadline : Option Std.Time.Millisecond.Offset) :
    LeanIn.Task.EAsync DriverError CancelArm := do
  match stop? with
  | some stop =>
      match ← liftIO (LeanIn.Task.Join.value? stop.cell) with
      | some () => throw .cancelled
      | none => pure ()
  | none => pure ()
  let now ← liftIO (toImpl control).clock.now
  match deadline with
  | none => pure { stop? := stop?, deadlineAt? := none }
  | some offset =>
      let atNanos : Quic.Time := now + offset.toInt.toNat * 1000000
      if decide (atNanos ≤ now) then throw .deadline
      else pure { stop? := stop?, deadlineAt? := some atNanos }

private def directOpen (control : ClientControl) (kind : Quic.StreamType)
    (stop? : Option (LeanIn.Task.Task Unit))
    (deadline : Option Std.Time.Millisecond.Offset) :
    LeanIn.Task.EAsync DriverError Quic.StreamId := do
  directIdleOK control
  let (queueEmpty, peerKnown) ← liftIO ((toImpl control).core.atomically do
    let st ← get
    pure (AdmissionQueue.isEmpty st.streams.pendingOpens,
      st.driver.state.peerTransportParameters.isSome))
  let parkOrFallback (fallback : Bool) :
      LeanIn.Task.EAsync DriverError Quic.StreamId := do
    let arm ← openArmPrecheck control stop? deadline
    let token ← liftIO (nextOpenTokenIO control)
    StreamCore.suspend fun completion => do
      if fallback then
        match ← enqueueDataRaw control (.openStream kind token completion arm) with
        | .error error => throw error
        | .ok () => pure ()
      else
        if ← liftIO (enqueuePendingOpen control token kind completion arm) then
          refreshObservation control
          settleDirectTurn control
          liftIO (requestAppTurnIO control)
          pure ()
        else
          throw .admissionFull
  if !peerKnown && (toImpl control).liveHook.isNone then
    parkOrFallback true
  else if !queueEmpty then
    parkOrFallback false
  else
    let now ← liftIO (toImpl control).clock.now
    match ← liftIO (directEngineStepIO control now (.openStream kind)) with
    | .error error =>
        match error with
        | .engine (.stream .streamLimitExceeded) =>
            if peerKnown then parkOrFallback false
            else throw error
        | _ => throw error
    | .ok signals =>
        match signals.accepted with
        | sid :: _ =>
            let _ ← liftIO (ensureStreamLocal control sid)
            settleDirectTurn control
            pure sid
        | [] => throw (.engine .invalidState)

private def directAccept (control : ClientControl) :
    LeanIn.Task.EAsync DriverError Quic.StreamId := do
  directIdleOK control
  let tryImmediate ← liftIO ((toImpl control).core.atomically do
    let st ← get
    let queueNonEmpty :=
      match st.driver.state.streams.acceptQueue with
      | [] => false
      | _ :: _ => true
    pure (st.streams.pendingAccepts.isEmpty && queueNonEmpty))
  if tryImmediate then
    let now ← liftIO (toImpl control).clock.now
    match ← liftIO (directEngineStepIO control now .acceptStream) with
    | .error error => throw error
    | .ok signals =>
        match signals.accepted with
        | sid :: _ =>
            let _ ← liftIO (ensureStreamLocal control sid)
            settleDirectTurn control
            pure sid
        | [] => throw (.engine .invalidState)
  else
    let reply ← liftIO
      (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Quic.StreamId)))
    liftIO ((toImpl control).core.atomically do
      let st ← get
      set { st with streams := { st.streams with
            pendingAccepts := st.streams.pendingAccepts ++ [reply] } })
    awaitResult reply

private def crossLaneClose (control : ClientControl) (sid : Quic.StreamId)
    (streamLocal : StreamLocal) : LeanIn.Task.EAsync DriverError Unit := do
  if ← liftIO streamLocal.isClosed then
    pure ()
  else
    let reply ← liftIO
      (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
    match ← enqueueDataRaw control (.closeStream sid reply) with
    | .ok () => awaitResult reply
    | .error _ => pure ()

private def directClientClose (control : ClientControl) (sid : Quic.StreamId)
    (streamLocal : StreamLocal) : LeanIn.Task.EAsync DriverError Unit := do
  match ← OwnerLane.ofCurrent? with
  | some lane =>
      if OwnerLane.same lane (toImpl control).ownerLane then
        directIdleOK control
        liftIO (do let _ ← streamLocal.close; pure ())
      else
        crossLaneClose control sid streamLocal
  | none => crossLaneClose control sid streamLocal

private def directStreamOps (control : ClientControl) : StreamCore.DirectStreamOps :=
  { writeBytes := fun sid streamLocal bytes =>
      directWriteBytes control sid streamLocal bytes
    writeOwned := fun sid streamLocal chunks =>
      directWriteOwned control sid streamLocal chunks
    flush := fun sid streamLocal =>
      directFlush control sid streamLocal
    finish := fun sid streamLocal =>
      directFinish control sid streamLocal
    reset := fun sid streamLocal code =>
      directReset control sid streamLocal code
    stopSending := fun sid streamLocal code =>
      directStopSending control sid streamLocal code
    read := fun sid streamLocal maxBytes =>
      directRead control sid streamLocal maxBytes
    readCancelable := fun sid streamLocal maxBytes hooks clock stop deadline =>
      directReadCancelable control sid streamLocal maxBytes hooks clock stop deadline }

/-- Owner-lane direct open operations built for the client connection. -/
def directOpenOps (control : ClientControl) : StreamCore.DirectOpenOps :=
  { «open» := fun kind stop? deadline => directOpen control kind stop? deadline }

/-- Shared connection backend behind `StreamHandle` for a client control. -/
def streamBackend (control : ClientControl) : StreamCore.StreamBackend :=
  StreamBackend.make
    { guard := do
        match ← OwnerLane.ofCurrent? with
        | some lane =>
            if OwnerLane.same lane (toImpl control).ownerLane then pure ()
            else throw .wrongLane
        | none => throw .wrongLane
      close := fun sid streamLocal =>
        directClientClose control sid streamLocal
      direct := some (directStreamOps control)
      flush := fun sid streamLocal => do
        match ← liftIO streamLocal.precheck with
        | .error error => throw error
        | .ok () =>
            let reply ← liftIO
              (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
            match ← enqueueDataRaw control (.flushStream sid reply) with
            | .error error => throw error
            | .ok () => awaitResult reply
      finish := fun sid streamLocal => do
        match ← liftIO streamLocal.precheck with
        | .error error => throw error
        | .ok () =>
            let reply ← liftIO
              (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
            match ← enqueueDataRaw control (.finishStream sid reply) with
            | .error error => throw error
            | .ok () => awaitResult reply
      reset := fun sid streamLocal code => do
        match ← liftIO streamLocal.precheck with
        | .error error => throw error
        | .ok () =>
            let reply ← liftIO
              (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
            match ← enqueueDataRaw control (.resetStream sid code reply) with
            | .error error => throw error
            | .ok () => awaitResult reply
      stopSending := fun sid streamLocal code => do
        match ← liftIO streamLocal.stopSendingPrecheck with
        | .error error => throw error
        | .ok () =>
            let reply ← liftIO
              (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
            match ← enqueueDataRaw control (.stopSending sid code reply) with
            | .error error => throw error
            | .ok () => awaitResult reply
      beginRead := fun sid _streamLocal maxBytes token reply => do
        match ← enqueueDataRaw control (.readStream sid maxBytes token reply) with
        | .error error => throw error
        | .ok () => pure ()
      withdrawRead := fun sid token => do
        let reply ← liftIO
          (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
        match ← enqueueDataRaw control (.withdrawRead sid token reply) with
        | .error error => throw error
        | .ok () => awaitResult reply }

private def contextStreamPrecheck (control : ClientControl) (sid : Quic.StreamId) :
    IO (Except DriverError StreamLocal) := do
  let impl := toImpl control
  let (driver, streams) ← impl.core.atomically do
    let st ← get
    pure (st.driver, st.streams)
  let entry? := driver.state.streams.entries.find? (fun entry => entry.id == sid)
  let local? := StreamSideState.findLocal? streams sid
  if entry?.isNone && local?.isNone then
    pure (.error .streamClosed)
  else
    let streamLocal ←
      match local? with
      | some found => pure found
      | none => ensureStreamLocal control sid
    match ← streamLocal.precheck with
    | .error error => pure (.error error)
    | .ok () =>
        if driver.state.status == .closing || driver.state.status == .closed then
          pure (.error (.engine .connectionClosed))
        else
          pure (.ok streamLocal)

private def contextStopSendingPrecheck (control : ClientControl) (sid : Quic.StreamId) :
    IO (Except DriverError StreamLocal) := do
  let impl := toImpl control
  let (driver, streams) ← impl.core.atomically do
    let st ← get
    pure (st.driver, st.streams)
  let entry? := driver.state.streams.entries.find? (fun entry => entry.id == sid)
  let local? := StreamSideState.findLocal? streams sid
  if entry?.isNone && local?.isNone then
    pure (.error .streamClosed)
  else
    let streamLocal ←
      match local? with
      | some found => pure found
      | none => ensureStreamLocal control sid
    match ← streamLocal.stopSendingPrecheck with
    | .error error => pure (.error error)
    | .ok () =>
        if driver.state.status == .closing || driver.state.status == .closed then
          pure (.error (.engine .connectionClosed))
        else
          pure (.ok streamLocal)

private def hookEngineStep (control : ClientControl) (now : Quic.Time)
    (event : Quic.Connection.Engine.Event) :
    IO (Except DriverError (Counters × StreamSignals)) := do
  let impl := toImpl control
  let (driver, counters) ← impl.core.atomically do
    let st ← get
    pure (st.driver, st.counters)
  match ← Bridge.step impl.bridge impl.crypto now driver.state event with
  | .error error => pure (.error (mapHookError error))
  | .ok (state', actions) =>
      let driver' := driverOf state' driver.peerAddr actions
      let result ← applyClientEffectsQueuedIO control driver' counters actions
      pure (.ok result)

private def hookOpAvailable (control : ClientControl) : IO Bool := do
  let used ← (toImpl control).core.atomically do pure (← get).opsUsed
  pure (used < Nat.max 1 (toImpl control).turnConfig.maxOpsPerTurn)

private def chargeHookOp (control : ClientControl) : IO Unit :=
  (toImpl control).core.atomically do
    modify fun st => { st with opsUsed := st.opsUsed + 1 }

private def chargeHookWriteBytes (control : ClientControl) (bytes : Nat) : IO Unit :=
  (toImpl control).core.atomically do
    modify fun st => { st with writeBytesUsed := st.writeBytesUsed + bytes }

private def writeTurnRemaining (control : ClientControl) : IO Nat := do
  let used ← (toImpl control).core.atomically do pure (← get).writeBytesUsed
  pure (satSub (Nat.max 1 (toImpl control).turnConfig.maxWriteBytesPerTurn) used)

private def contextSendState (driver : LeaninQuic.DriverState Bridge.Trace)
    (sid : Quic.StreamId) :
    Option (Bool × Nat × Nat) :=
  match driver.state.streams.entries.find? (fun entry => entry.id == sid) with
  | none => none
  | some entry =>
      let streamCredit :=
        match entry.send with
        | some send => satSub send.maxData send.nextOffset
        | none => 0
      let connCredit :=
        satSub driver.state.streams.sendFlow.maxData driver.state.streams.sendFlow.total
      some (entry.send.isSome, streamCredit, connCredit)

/-- Drain locally buffered legacy `StreamHandle` chunks to the engine in FIFO order within the
current stream and connection send credit, clearing only the accepted prefix. -/
private def drainHookBuffer (control : ClientControl) (now : Quic.Time)
    (sid : Quic.StreamId) (streamLocal : StreamLocal) :
    IO (Except DriverError Unit) := do
  let impl := toImpl control
  let mut outcome : Except DriverError Unit := .ok ()
  let mut go := true
  while go do
    match ← streamLocal.flushSnapshot with
    | .error error => outcome := .error error; go := false
    | .ok none => go := false
    | .ok (some slices) =>
        let (driver, _) ← impl.core.atomically do
          let st ← get
          pure (st.driver, st.counters)
        match contextSendState driver sid with
        | none => outcome := .error .streamClosed; go := false
        | some (_, streamCredit, connCredit) =>
            let available := min streamCredit connCredit
            if available == 0 then
              go := false
            else
              let count := min (slicesLength slices) available
              if count == 0 then
                go := false
              else
                let chunkPrefix := materializePrefix slices count
                match ← hookEngineStep control now (.writeStream sid chunkPrefix false) with
                | .error error => outcome := .error error; go := false
                | .ok (_, _) =>
                    streamLocal.clearAcceptedPrefix count
  pure outcome

private def hookOlderBufferCause (control : ClientControl)
    (driver : LeaninQuic.DriverState Bridge.Trace) (sid : Quic.StreamId)
    (streamLocal : StreamLocal) : IO OpDeferCause := do
  let turnRemaining ← writeTurnRemaining control
  let view ← streamLocal.view
  let bufferRoom := satSub (toImpl control).maxSendBufferBytes view.bufferLength
  match contextSendState driver sid with
  | none => pure .streamFlowControl
  | some (_, streamCredit, connCredit) =>
      if turnRemaining == 0 then pure .turnBudget
      else if streamCredit == 0 then pure .streamFlowControl
      else if connCredit == 0 then pure .connectionFlowControl
      else if bufferRoom == 0 then pure .bufferCapacity
      else if streamCredit <= connCredit then pure .streamFlowControl
      else pure .connectionFlowControl

private def contextWriteIO (control : ClientControl) (now : Quic.Time)
    (sid : Quic.StreamId) (bytes : ByteArray) (fin : Bool) :
    IO (StreamOp WriteAccepted) := do
  let impl := toImpl control
  let byteSize := bytes.size
  match ← contextStreamPrecheck control sid with
  | .error error => pure (.refused error)
  | .ok streamLocal =>
      let driver0 ← impl.core.atomically do pure (← get).driver
      match contextSendState driver0 sid with
      | none => pure (.refused .streamClosed)
      | some (hasSend, _, _) =>
          if !hasSend then
            pure (.refused (.engine (.stream .invalidTransition)))
          else if !(← hookOpAvailable control) then
            pure (.deferred .turnBudget)
          else if byteSize == 0 && !fin then
            chargeHookOp control
            pure (.ok { accepted := 0, finApplied := false })
          else
            match ← drainHookBuffer control now sid streamLocal with
            | .error error => pure (.refused error)
            | .ok () =>
                let view ← streamLocal.view
                if view.bufferLength > 0 then
                  let driver ← impl.core.atomically do pure (← get).driver
                  let cause ← hookOlderBufferCause control driver sid streamLocal
                  pure (.deferred cause)
                else if byteSize == 0 && fin then
                  match ← hookEngineStep control now (.finishStream sid) with
                  | .error error => pure (.refused error)
                  | .ok (_, _) =>
                      streamLocal.markFinished
                      chargeHookOp control
                      pure (.ok { accepted := 0, finApplied := true })
                else
                  let driver ← impl.core.atomically do pure (← get).driver
                  match contextSendState driver sid with
                  | none => pure (.refused .streamClosed)
                  | some (hasSend, streamCredit, connCredit) =>
                      if !hasSend then
                        pure (.refused (.engine (.stream .invalidTransition)))
                      else
                        let turnRemaining ← writeTurnRemaining control
                        let bufferRoom := satSub (toImpl control).maxSendBufferBytes 0
                        let capacity :=
                          min streamCredit (min connCredit (min bufferRoom turnRemaining))
                        let accepted := min byteSize capacity
                        if accepted == 0 then
                          let cause :=
                            if turnRemaining == 0 then .turnBudget
                            else if streamCredit == 0 then .streamFlowControl
                            else if connCredit == 0 then .connectionFlowControl
                            else if bufferRoom == 0 then .bufferCapacity
                            else .streamFlowControl
                          pure (.deferred cause)
                        else
                          let full := accepted == byteSize
                          let finApply := fin && full
                          let copied := ByteArray.mk (bytes.toList.take accepted).toArray
                          match ← hookEngineStep control now
                              (.writeStream sid copied.toList finApply) with
                          | .error error => pure (.refused error)
                          | .ok (_, _) =>
                              chargeHookWriteBytes control accepted
                              chargeHookOp control
                              if finApply then streamLocal.markFinished
                              pure (.ok { accepted := accepted, finApplied := finApply })

private def contextWriteOwnedIO (control : ClientControl) (now : Quic.Time)
    (sid : Quic.StreamId) (chunks : Array ByteArray) (fin : Bool) :
    IO (StreamOp WriteAccepted) := do
  let impl := toImpl control
  let total := chunks.foldl (fun acc chunk => acc + chunk.size) 0
  match ← contextStreamPrecheck control sid with
  | .error error => pure (.refused error)
  | .ok streamLocal =>
      let driver0 ← impl.core.atomically do pure (← get).driver
      match contextSendState driver0 sid with
      | none => pure (.refused .streamClosed)
      | some (hasSend, _, _) =>
          if !hasSend then
            pure (.refused (.engine (.stream .invalidTransition)))
          else if !(← hookOpAvailable control) then
            pure (.deferred .turnBudget)
          else if total > (toImpl control).maxSendBufferBytes then
            pure (.refused .sendBufferLimitExceeded)
          else if total == 0 && !fin then
            chargeHookOp control
            pure (.ok { accepted := 0, finApplied := false })
          else
            match ← drainHookBuffer control now sid streamLocal with
            | .error error => pure (.refused error)
            | .ok () =>
                let view ← streamLocal.view
                if view.bufferLength > 0 then
                  let driver ← impl.core.atomically do pure (← get).driver
                  let cause ← hookOlderBufferCause control driver sid streamLocal
                  pure (.deferred cause)
                else if total == 0 && fin then
                  match ← hookEngineStep control now (.finishStream sid) with
                  | .error error => pure (.refused error)
                  | .ok (_, _) =>
                      streamLocal.markFinished
                      chargeHookOp control
                      pure (.ok { accepted := 0, finApplied := true })
                else
                  let driver ← impl.core.atomically do pure (← get).driver
                  match contextSendState driver sid with
                  | none => pure (.refused .streamClosed)
                  | some (hasSend, streamCredit, connCredit) =>
                      if !hasSend then
                        pure (.refused (.engine (.stream .invalidTransition)))
                      else
                        let turnRemaining ← writeTurnRemaining control
                        let bufferRoom := (toImpl control).maxSendBufferBytes
                        let capacity :=
                          min streamCredit (min connCredit (min bufferRoom turnRemaining))
                        if total > capacity then
                          let cause :=
                            if turnRemaining < total then .turnBudget
                            else if streamCredit <= connCredit
                                && streamCredit <= bufferRoom && streamCredit < total then
                              .streamFlowControl
                            else if connCredit <= bufferRoom && connCredit < total then
                              .connectionFlowControl
                            else .bufferCapacity
                          pure (.deferred cause)
                        else
                          match ← streamLocal.appendOwnedChunks chunks with
                          | .error error => pure (.refused error)
                          | .ok _ =>
                              match ← streamLocal.flushSnapshot with
                              | .error error =>
                                  streamLocal.clearBuffer
                                  pure (.refused error)
                              | .ok none =>
                                  streamLocal.clearBuffer
                                  pure (.refused (.engine .invalidState))
                              | .ok (some slices) =>
                                  let data := materializeSlices slices
                                  match ← hookEngineStep control now
                                      (.writeStream sid data fin) with
                                  | .error error =>
                                      streamLocal.clearBuffer
                                      pure (.refused error)
                                  | .ok (_, _) =>
                                      streamLocal.clearAcceptedPrefix (slicesLength slices)
                                      chargeHookWriteBytes control total
                                      chargeHookOp control
                                      if fin then streamLocal.markFinished
                                      pure (.ok { accepted := total, finApplied := fin })

private def contextTakeDataIO (control : ClientControl) (now : Quic.Time)
    (sid : Quic.StreamId) (maxBytes : Nat) : IO TakeDataResult := do
  let impl := toImpl control
  let (driver, streams) ← impl.core.atomically do
    let st ← get
    pure (st.driver, st.streams)
  let entry? := driver.state.streams.entries.find? (fun entry => entry.id == sid)
  match entry? with
  | none =>
      match StreamSideState.findLocal? streams sid with
      | some streamLocal =>
          streamLocal.markClosedDelivered
          pure (.closed .streamClosed)
      | none =>
          pure (.closed .streamClosed)
  | some _ =>
      let streamLocal ← ensureStreamLocal control sid
      let view ← streamLocal.view
      let statusClosed :=
        driver.state.status == .closing || driver.state.status == .closed
      if view.localClosed then
        if !view.closedDelivered then
          streamLocal.markClosedDelivered
          pure (.closed .handleClosed)
        else
          pure .empty
      else
        let recvTerminal :=
          view.peerReset.isSome || view.connectionClosed || view.idleTimedOut || statusClosed
        if recvTerminal && view.recvFin && !view.finDelivered then
          if maxBytes == 0 then
            pure .empty
          else
            let used ← impl.core.atomically do pure (← get).dataBytesUsed
            let maxData := Nat.max 1 impl.turnConfig.maxDataBytesPerTurn
            if used ≥ maxData then
              requestAppTurnIO control
              pure .empty
            else
              let remaining := maxData - used
              let budgetedMax := min maxBytes remaining
              if budgetedMax == 0 then
                requestAppTurnIO control
                pure .empty
              else
                match ← streamLocal.takeMirror budgetedMax with
                | none => pure .empty
                | some (bytes, fin) =>
                    impl.core.atomically do
                      modify fun st => { st with
                        dataBytesUsed := st.dataBytesUsed + bytes.size }
                    if bytes.isEmpty then
                      if fin then pure .fin else pure .empty
                    else
                      pure (.data bytes fin)
        else
          let closedCause? : Option DriverError :=
            if view.idleTimedOut then some .idleTimeout
            else if view.connectionClosed then some (.engine .connectionClosed)
            else if statusClosed then
              some (connectionCloseError driver.state.closeInfo driver.state.closeInfo)
            else none
          match closedCause? with
          | some cause =>
              if !view.closedDelivered then
                streamLocal.markClosedDelivered
                pure (.closed cause)
              else
                pure .empty
          | none =>
              match view.peerReset with
              | some code =>
                  if !view.resetDelivered then
                    streamLocal.markResetDelivered
                    pure (.reset code)
                  else
                    pure .empty
              | none =>
                  let used ← impl.core.atomically do pure (← get).dataBytesUsed
                  let maxData := Nat.max 1 impl.turnConfig.maxDataBytesPerTurn
                  if used ≥ maxData then
                    requestAppTurnIO control
                    pure .empty
                  else if maxBytes == 0 then
                    pure .empty
                  else
                    let remaining := maxData - used
                    let budgetedMax := min maxBytes remaining
                    match ← hookEngineStep control now (.readStream sid budgetedMax) with
                    | .error error =>
                        match error with
                        | .engine .connectionClosed | .idleTimeout =>
                            streamLocal.markClosedDelivered
                        | _ => pure ()
                        pure (.closed error)
                    | .ok (_, signals) =>
                        match signals.datas.find? (fun item => item.1 == sid) with
                        | none => pure .empty
                        | some (_, data, _, fin) =>
                            impl.core.atomically do
                              modify fun st => { st with
                                dataBytesUsed := st.dataBytesUsed + data.size }
                            if data.size > 0 then
                              if fin then streamLocal.markFinDelivered
                              pure (.data data fin)
                            else if fin then
                              streamLocal.markFinDelivered
                              pure .fin
                            else
                              pure .empty

private def contextFlushIO (control : ClientControl) (now : Quic.Time)
    (sid : Quic.StreamId) : IO (Except DriverError Unit) := do
  match ← contextStreamPrecheck control sid with
  | .error error => pure (.error error)
  | .ok streamLocal =>
      let driver ← (toImpl control).core.atomically do pure (← get).driver
      if driver.state.streams.entries.find? (fun entry => entry.id == sid) |>.isNone then
        pure (.error .streamClosed)
      else
        drainHookBuffer control now sid streamLocal

private def contextFinishIO (control : ClientControl) (now : Quic.Time)
    (sid : Quic.StreamId) : IO (Except DriverError Unit) := do
  match ← contextStreamPrecheck control sid with
  | .error error => pure (.error error)
  | .ok streamLocal =>
      match ← streamLocal.beginFinish with
      | .error error => pure (.error error)
      | .ok true => pure (.ok ())
      | .ok false =>
          let driver ← (toImpl control).core.atomically do pure (← get).driver
          if driver.state.streams.entries.find? (fun entry => entry.id == sid) |>.isNone then
            pure (.error .streamClosed)
          else
            match ← streamLocal.flushSnapshot with
            | .error error => pure (.error error)
            | .ok snapshot =>
                let event : Quic.Connection.Engine.Event :=
                  match snapshot with
                  | some slices => .writeStream sid (materializeSlices slices) true
                  | none => .finishStream sid
                match ← hookEngineStep control now event with
                | .error error => pure (.error error)
                | .ok (_, _) =>
                    match snapshot with
                    | some slices =>
                        streamLocal.clearAcceptedPrefix (slicesLength slices)
                    | none => pure ()
                    streamLocal.markFinished
                    pure (.ok ())

private def contextResetIO (control : ClientControl) (now : Quic.Time)
    (sid : Quic.StreamId) (code : Nat) : IO (Except DriverError Unit) := do
  match ← contextStreamPrecheck control sid with
  | .error error => pure (.error error)
  | .ok streamLocal =>
      let driver ← (toImpl control).core.atomically do pure (← get).driver
      if driver.state.streams.entries.find? (fun entry => entry.id == sid) |>.isNone then
        pure (.error .streamClosed)
      else
        match varintOfCode code with
        | .error error => pure (.error error)
        | .ok varint =>
            match ← hookEngineStep control now (.resetStream sid varint) with
            | .error error => pure (.error error)
            | .ok (_, _) =>
                streamLocal.clearBuffer
                pure (.ok ())

private def contextStopSendingIO (control : ClientControl) (now : Quic.Time)
    (sid : Quic.StreamId) (code : Nat) : IO (Except DriverError Unit) := do
  match ← contextStopSendingPrecheck control sid with
  | .error error => pure (.error error)
  | .ok streamLocal =>
      let driver ← (toImpl control).core.atomically do pure (← get).driver
      if driver.state.streams.entries.find? (fun entry => entry.id == sid) |>.isNone then
        pure (.error .streamClosed)
      else
        match varintOfCode code with
        | .error error => pure (.error error)
        | .ok varint =>
            match ← hookEngineStep control now (.stopSending sid varint) with
            | .error error => pure (.error error)
            | .ok (_, _) =>
                streamLocal.markStopSendingSent code
                pure (.ok ())

private def contextOpenIO (control : ClientControl) (now : Quic.Time)
    (kind : Quic.StreamType) : IO (StreamOp Quic.StreamId) := do
  let driver ← (toImpl control).core.atomically do pure (← get).driver
  let status := driver.state.status
  if status == .closing then
    pure (.deferred .draining)
  else if status == .closed then
    pure (.deferred .closed)
  else if !(← hookOpAvailable control) then
    pure (.deferred .turnBudget)
  else
    let peerKnown := driver.state.peerTransportParameters.isSome
    match ← hookEngineStep control now (.openStream kind) with
    | .error error =>
        match error with
        | .engine (.stream .streamLimitExceeded) =>
            if peerKnown then pure (.deferred .streamLimit)
            else pure (.refused error)
        | _ => pure (.refused error)
    | .ok (_, signals) =>
        match signals.accepted with
        | sid :: _ =>
            let _ ← ensureStreamLocal control sid
            chargeHookOp control
            pure (.ok sid)
        | [] => pure (.refused (.engine .invalidState))

private def contextAcceptStreamIO (control : ClientControl) (now : Quic.Time) :
    IO (StreamOp Quic.StreamId) := do
  let driver ← (toImpl control).core.atomically do pure (← get).driver
  match driver.state.streams.acceptQueue with
  | [] => pure (.refused (.invalidConfiguration "no peer stream available to accept"))
  | _ :: _ =>
      if !(← hookOpAvailable control) then
        pure (.deferred .turnBudget)
      else
        match ← hookEngineStep control now .acceptStream with
        | .error error => pure (.refused error)
        | .ok (_, signals) =>
            match signals.accepted with
            | sid :: _ =>
                let _ ← ensureStreamLocal control sid
                chargeHookOp control
                pure (.ok sid)
            | [] => pure (.refused (.engine .invalidState))

private def contextExpired : DriverError :=
  .invalidConfiguration "turn context expired"

private def contextCloseIO (control : ClientControl) (now : Quic.Time)
    (application : Bool) (code : Nat) (reason : ByteArray) :
    IO (Except DriverError Unit) := do
  let impl := toImpl control
  let (driver, counters) ← impl.core.atomically do
    let st ← get
    pure (st.driver, st.counters)
  if driver.state.status == .closing || driver.state.status == .closed then
    pure (.ok ())
  else
    let reasonBytes : Quic.Bytes := reason.toList
    let event : Quic.Connection.Engine.Event :=
      if application then .closeApplication code reasonBytes else .close code reasonBytes
    match ← Bridge.step impl.bridge impl.crypto now driver.state event with
    | .error error => pure (.error error)
    | .ok (state', actions) =>
        let driver' := driverOf state' driver.peerAddr actions
        let (_, signals) ← applyClientEffectsQueuedIO control driver' counters actions
        recordSignalsPending control signals
        pure (.ok ())

private def contextStreamHandle? (control : ClientControl) (sid : Quic.StreamId) :
    IO (Option StreamHandle) := do
  let impl := toImpl control
  let (known, local?) ← impl.core.atomically do
    let st ← get
    pure (st.driver.state.streams.hasStream sid, st.streams.findLocal? sid)
  if !known && local?.isNone then
    pure none
  else
    let streamLocal ← ensureStreamLocal control sid
    pure (some (StreamHandle.mkInternal sid streamLocal (streamBackend control)))

private def buildTurnContext (control : ClientControl) (now : Quic.Time)
    (alive : IO.Ref Bool) : TurnContext :=
  let liveAccessors (α : Type) (default : α) (read : IO α) : IO α := do
    if ← alive.get then read else pure default
  let streamIdsRead : IO (List Quic.StreamId) := do
    let (driver, streams) ← (toImpl control).core.atomically do
      let st ← get
      pure (st.driver, st.streams)
    pure (knownStreamIds driver streams)
  let connectionRead : IO ConnectionSnapshot := do
    let (driver, streams) ← (toImpl control).core.atomically do
      let st ← get
      pure (st.driver, st.streams)
    pure (connectionSnapshotOf driver streams)
  let streamSnapshotRead (sid : Quic.StreamId) : IO (Option StreamSnapshot) := do
    let (driver, streams) ← (toImpl control).core.atomically do
      let st ← get
      pure (st.driver, st.streams)
    streamSnapshotOf driver streams (toImpl control).maxSendBufferBytes sid
  let streamHandleRead (sid : Quic.StreamId) : IO (Option StreamHandle) := do
    if ← alive.get then contextStreamHandle? control sid else pure none
  TurnContext.mkInternal
    { connection := liveAccessors ConnectionSnapshot emptyConnectionSnapshot connectionRead
      streamIds := liveAccessors (List Quic.StreamId) [] streamIdsRead
      streamSnapshot? := fun sid => do
        if ← alive.get then streamSnapshotRead sid else pure none
      streamHandle? := fun sid => streamHandleRead sid
      requestTurn := do
        if ← alive.get then requestAppTurnIO control else pure ()
      requestTurnAt := fun deadline => do
        if ← alive.get then requestAppTurnAtIO control deadline else pure ()
      «open» := fun kind => do
        if ← alive.get then contextOpenIO control now kind
        else pure (.refused contextExpired)
      acceptStream := do
        if ← alive.get then contextAcceptStreamIO control now
        else pure (.refused contextExpired)
      takeData := fun sid maxBytes => do
        if ← alive.get then contextTakeDataIO control now sid maxBytes
        else pure (.closed contextExpired)
      write := fun sid bytes fin => do
        if ← alive.get then contextWriteIO control now sid bytes fin
        else pure (.refused contextExpired)
      writeOwned := fun sid chunks fin => do
        if ← alive.get then contextWriteOwnedIO control now sid chunks fin
        else pure (.refused contextExpired)
      flush := fun sid => do
        if ← alive.get then contextFlushIO control now sid
        else pure (.error contextExpired)
      finish := fun sid => do
        if ← alive.get then contextFinishIO control now sid
        else pure (.error contextExpired)
      reset := fun sid code => do
        if ← alive.get then contextResetIO control now sid code
        else pure (.error contextExpired)
      stopSending := fun sid code => do
        if ← alive.get then contextStopSendingIO control now sid code
        else pure (.error contextExpired)
      closeApplication := fun code reason => do
        if ← alive.get then contextCloseIO control now true code reason
        else pure (.error contextExpired)
      closeTransport := fun code reason => do
        if ← alive.get then contextCloseIO control now false code reason
        else pure (.error contextExpired) }

private partial def runActorTurn (control : ClientControl) : LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl control
  let policy : SendPolicy := .queue
  liftIO (prepareTurnEvents control)
  let now ← liftIO impl.clock.now
  let (appDueRef, appWakeRef) ← liftIO ((impl.core.atomically do
    let st ← get
    let appDue := match st.appDeadline with
      | some deadline => decide (deadline ≤ now)
      | none => false
    let wasWake := st.appWakePending
    set { st with
          appWakePending := false
          appDeadline := if appDue then none else st.appDeadline }
    pure (appDue, wasWake)) : IO (Bool × Bool))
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
          processPacketEngine control now bytes policy true
      | .timerExpired =>
          timerHandled := true
          liftIO (recordTurnEvent control (.timerExpired now))
          processTimerEngine control now policy true
      | .receiveClosed => throw (.transport .closed)
      | .receiveError error => throw (.transport error)
      | .waitEstablished reply => registerEstablished control reply
      | .waitClosed reply => registerClosed control reply
      | .closeConnection application code reason reply =>
          handleCloseRequest control now policy application code reason reply
      | .shutdown =>
          stopping := true
          beginShutdown control
  if !stopping then
    for msg in datas do
      if stopping then
        liftIO (resolveDataWithError control msg .handleClosed)
      else
        handleDataMsg control now policy msg
  else
    for msg in datas do
      liftIO (resolveDataWithError control msg .handleClosed)
  if !stopping then
    retryClientOpens control now policy
    if impl.liveHook.isNone then
      retryClientWaiters control now policy
    else
      retryClientAccepts control now policy
    let driverState ← liftIO (impl.core.atomically do pure (← get).driver)
    if appDueRef && !timerHandled then
      liftIO (recordTurnEvent control (.timerExpired now))
    if !timerHandled then
      match driverState.deadline with
      | some deadline =>
          if deadline ≤ now then
            liftIO (recordTurnEvent control (.timerExpired now))
            processTimerEngine control now policy true
      | none => pure ()
    match impl.liveHook with
    | some hook =>
        liftIO (detectLiveChanges control false)
        let midWake ← liftIO (impl.core.atomically do
          let st ← get
          let pending := st.appWakePending
          set { st with appWakePending := false }
          pure pending)
        let extraWakes : List TurnWake :=
          if appWakeRef || midWake then [.appWake] else []
        let (batchEvents, wakes, readable) ←
          liftIO (takeLiveBatch control now extraWakes)
        let nonIdle := !batchEvents.isEmpty || !wakes.isEmpty
        if nonIdle then
          liftIO (impl.core.atomically do
            modify fun st => { st with
              liveTurns := st.liveTurns + 1
              liveHookInvocations := st.liveHookInvocations + 1
              liveHighEvents := max st.liveHighEvents batchEvents.length
              liveHighPackets :=
                max st.liveHighPackets (countPacketTurnEvents batchEvents)
              writeBytesUsed := 0
              dataBytesUsed := 0
              opsUsed := 0 })
          let batch : TurnBatch :=
            { ownerLane := impl.ownerLane
              now := now
              wakes := wakes
              events := batchEvents
              deferred := []
              readable := readable }
          let alive ← liftIO (IO.mkRef true)
          let ctx := buildTurnContext control now alive
          liftIO (impl.core.atomically do
            modify fun st => { st with turnBusy := true })
          let outcome ← liftIO (do
            try
              hook ctx batch
            catch error =>
              pure (.error (.invalidConfiguration (toString error))))
          liftIO (impl.core.atomically do
            modify fun st => { st with turnBusy := false })
          liftIO (alive.set false)
          match outcome with
          | .error error =>
              liftIO (impl.core.atomically do
                modify fun st => { st with
                  hookFailures := st.hookFailures + 1
                  lastHookError := some error
                  pendingDatagrams := [] })
              liftIO (publishLiveTurnObservation control)
              throw error
          | .ok () =>
              liftIO (detectLiveChanges control true)
              retryPendingReads control now policy
              let _ ← emitPendingDatagrams control true
              liftIO (publishLiveTurnObservation control)
        else
          retryPendingReads control now policy
          let _ ← emitPendingDatagrams control true
          liftIO (publishLiveTurnObservation control)
    | none =>
        let events ← liftIO (takeTurnEvents control)
        let _ ← runStepWithHook control now events policy
        let _ ← emitPendingDatagrams control false
  liftIO (do
    let _ ← LeanIn.Runtime.LaneHandoff.Mpsc.settleInFlight impl.queue
      (turnRes.control.length + turnRes.data.length)
    pure ())
  liftIO (impl.core.atomically do
    modify fun st => { st with turnBusy := false })
  flushResolutions control

private def completePendingReadArm (control : ClientControl) (id : Nat)
    (cause : DriverError) : LeanIn.Task.EAsync DriverError Bool := do
  let removed ← liftIO ((toImpl control).core.atomically do
    let st ← get
    let streams := st.streams
    match streams.pendingReads.find? (fun entry => entry.id == id) with
    | none => pure none
    | some entry =>
        set { st with streams := { streams with
              pendingReads := streams.pendingReads.filter (fun item => item.id != id) } }
        pure (some entry))
  match removed with
  | some entry =>
      liftIO (appendReadCompletionResolution control entry.completion (.error cause))
      flushResolutions control
      pure true
  | none => pure true

private def completePendingOpenArm (control : ClientControl) (token : Nat)
    (cause : DriverError) : LeanIn.Task.EAsync DriverError Bool := do
  let removed ← liftIO ((toImpl control).core.atomically do
    let st ← get
    let (queue, found) := AdmissionQueue.removeToken st.streams.pendingOpens token
    match found with
    | some entry =>
        set { st with streams := { st.streams with pendingOpens := queue } }
        pure (some entry)
    | none => pure none)
  match removed with
  | some entry =>
      refreshObservation control
      liftIO (appendStreamCompletionResolution control entry.completion (.error cause))
      flushResolutions control
      pure true
  | none => pure true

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
          st.appWakePending || !st.pendingDatagrams.isEmpty))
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
          let guardBusy ← liftIO (impl.core.atomically do
            let st ← get
            if st.actorBusy then pure true
            else
              set { st with actorBusy := true }
              pure false)
          if guardBusy then pure ()
          else
            try
              runActorTurn control
              liftIO (impl.core.atomically do
                modify fun st => { st with actorBusy := false })
            catch error =>
              liftIO (impl.core.atomically do
                modify fun st => { st with actorBusy := false })
              throw error
        inner
      else
        ensureRecvArm control
        ensureMailArm control
        liftIO (do
          let arms ← readArms control
          match arms.appWake? with
          | some _ => pure ()
          | none =>
              let fresh ← LeanIn.Task.Join.new
              updateArms control fun current =>
                match current.appWake? with
                | some _ => current
                | none => { current with appWake? := some fresh })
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
              | .appWake =>
                  liftIO (do
                    let fresh ← LeanIn.Task.Join.new
                    updateArms control fun current => { current with appWake? := some fresh })
                  pure true
              | .readStop id => completePendingReadArm control id .cancelled
              | .readDeadline id => completePendingReadArm control id .deadline
              | .openStop token => completePendingOpenArm control token .cancelled
              | .openDeadline token => completePendingOpenArm control token .deadline
        let recvSlot ←
          match arms.recv? with
          | some recvSlot => pure recvSlot
          | none =>
              throw (.invalidConfiguration "client session owner-lane arms were not retained")
        let mut rest : List (LeanIn.Runtime.SelectArm ClientArm) := []
        match arms.mail? with
        | some mailSlot =>
            rest := rest ++
              [LeanIn.Runtime.SelectArm.submitted mailSlot ClientArm.mailbox]
        | none => pure ()
        match arms.deadline? with
        | some deadlineArm =>
            rest := rest ++
              [LeanIn.Runtime.SelectArm.submitted deadlineArm.slot
                (fun result => match result with
                  | .ok () => ClientArm.deadline
                  | .error refusal => ClientArm.deadlineRefused refusal)]
        | none => pure ()
        match arms.appWake? with
        | some join =>
            rest := rest ++ [LeanIn.Runtime.SelectArm.cell join (fun _ => ClientArm.appWake)]
        | none => pure ()
        let (pendingReads, pendingOpens) ← liftIO (impl.core.atomically do
          let st ← get
          pure (st.streams.pendingReads, AdmissionQueue.entries st.streams.pendingOpens))
        let readStopArms : List (LeanIn.Runtime.SelectArm ClientArm) :=
          pendingReads.filterMap fun entry =>
            match entry.arm.stop? with
            | some stop =>
                some (LeanIn.Runtime.SelectArm.cell stop.cell
                  (fun _ => ClientArm.readStop entry.id))
            | none => none
        let openStopArms : List (LeanIn.Runtime.SelectArm ClientArm) :=
          pendingOpens.filterMap fun entry =>
            match entry.arm.stop? with
            | some stop =>
                some (LeanIn.Runtime.SelectArm.cell stop.cell
                  (fun _ => ClientArm.openStop entry.token))
            | none => none
        let readDeadlineArms : List (LeanIn.Runtime.SelectArm ClientArm) :=
          pendingReads.filterMap fun entry =>
            match entry.arm.deadlineAt? with
            | some atNanos =>
                some (LeanIn.Runtime.SelectArm.deadline impl.clock atNanos
                  (ClientArm.readDeadline entry.id))
            | none => none
        let openDeadlineArms : List (LeanIn.Runtime.SelectArm ClientArm) :=
          pendingOpens.filterMap fun entry =>
            match entry.arm.deadlineAt? with
            | some atNanos =>
                some (LeanIn.Runtime.SelectArm.deadline impl.clock atNanos
                  (ClientArm.openDeadline entry.token))
            | none => none
        rest := rest ++ readStopArms ++ openStopArms ++
          readDeadlineArms ++ openDeadlineArms
        let keepRunning ← selectWith recvSlot rest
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
  let outputPool ← liftIO StreamCore.OutputBufferPool.new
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
      processActions outputPool endpoint driver {} actions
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
  let coreCell ← liftIO (StreamCore.OwnerCell.new core0)
  let appWake ← liftIO (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let arms0 : ClientArms := { appWake? := some appWake }
  let armsMutex ← liftIO (Std.Mutex.new arms0)
  let shutdownCell ← liftIO (LeanIn.Task.Join.new :
    IO (LeanIn.Task.Join (Except DriverError Unit)))
  let control : ClientControl := ofImpl
    { queue := queue
      ownerLane := ownerLane
      hook := options.hook
      liveHook := options.liveHook
      turnConfig := options.turnConfig
      wake := attachment
      clock := config.clock
      crypto := config.crypto
      endpoint := endpoint
      outputPool := outputPool
      bridge := bridge
      shared := sharedMutex
      core := coreCell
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
  let busy ← liftIO (impl.core.atomically do
    let st ← get
    if st.actorBusy || st.turnBusy then pure true
    else
      set { st with actorBusy := true, turnBusy := true }
      pure false)
  if busy then throw .turnReentrant
  try
    let result ← run
    liftIO (impl.core.atomically do
      modify fun st => { st with actorBusy := false, turnBusy := false })
    pure result
  catch error =>
    liftIO (impl.core.atomically do
      modify fun st => { st with actorBusy := false, turnBusy := false })
    throw error

/-- Request an immediate application-turn wake on the owner lane. Requires the owner lane and
resolves immediately with no mailbox post or reply wait; the turn itself runs on the session
owner lane. -/
def requestTurn (control : ClientControl) :
    LeanIn.Task.EAsync DriverError Unit := do
  requireOwnerLane control
  liftIO (requestAppTurnIO control)

/-- Request an application-turn wake no later than `deadline`, storing the earliest pending
application deadline. Requires the owner lane and resolves immediately with no mailbox post or
reply wait. -/
def requestTurnAt (control : ClientControl) (deadline : Quic.Time) :
    LeanIn.Task.EAsync DriverError Unit := do
  requireOwnerLane control
  liftIO (requestAppTurnAtIO control deadline)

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
  match ← enqueueDataRaw control (.openStream kind token (Completion.fromJoin reply) {}) with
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
    (token : Nat) (reply : LeanIn.Task.Join (Except DriverError ReadBytesResult)) :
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
  directAccept control

/-- Register an already-created stream-local token on this client connection when no local is
registered for `sid` yet, and seed its terminal cause from the connection's current state. A
second registration for the same `sid` reuses the existing registry entry. -/
def registerStreamLocal (control : ClientControl) (sid : Quic.StreamId)
    (streamLocal : StreamLocal) : IO Unit := do
  let impl := toImpl control
  let added ← impl.core.atomically do
    let st ← get
    match StreamSideState.findLocal? st.streams sid with
    | some _ => pure false
    | none =>
        set { st with streams := { st.streams with
              locals := st.streams.locals ++ [(sid, streamLocal)] } }
        pure true
  if added then
    seedStreamLocalTerminal control sid streamLocal
  else
    pure ()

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
  match ← liftIO streamLocal.stopSendingPrecheck with
  | .error error => throw error
  | .ok () =>
      let reply ← liftIO (LeanIn.Task.Join.new :
        IO (LeanIn.Task.Join (Except DriverError Unit)))
      match ← enqueueDataRaw control (.stopSending sid code reply) with
      | .error error => throw error
      | .ok () => awaitResult reply

/-- Open-request backend for a client connection, with owner-lane direct open operations and
the existing cross-lane mailbox fallback. -/
def openBackend (control : ClientControl) : StreamCore.OpenBackend :=
  OpenBackend.make
    { guard := requireOwnerLane control
      allocOpenToken := allocOpenToken control
      beginOpen := fun kind token reply =>
        beginOpen control kind token reply
      withdrawOpen := fun token =>
        withdrawOpen control token
      direct := some (directOpenOps control) }

end ClientControl

end QuicDriver
