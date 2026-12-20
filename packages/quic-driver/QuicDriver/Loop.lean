import QuicDriver.Types
import QuicDriver.Bridge
import QuicDriver.Session
import LeaninQuic.Endpoint
import LeaninQuic.Demux
import LeaninQuic.Driver
import LeanIn
import LeanIn.Net.Udp

/-!
# Server owner-lane loop and opaque handles

The server loop runs on the same LeanIn owner lane that opened its endpoint. Each iteration
drains queued server commands, advances due engine deadlines, or parks one controlled receive
with the earliest connection deadline rounded up to a millisecond offset and a fresh stop handle.
A command enqueued while the receive is parked cancels that stop handle, waking the owner-lane
receive as `.cancelled`; the loop then drains commands without losing the wakeup. Datagram sends
and endpoint closes happen only from this owner-lane loop.

The client path is delegated to `QuicDriver.Session`, whose owner-lane actor retains one UDP
receive, parks on its strict owner wake, and runs the deterministic turn seam. The server loop
drives one endpoint with a table of connections routed by destination connection ID through
`LeaninQuic.Demux`. Each connection's native TLS session is managed by its `Bridge.Context` and
freed exactly once when the connection reaches the closed state or the loop tears it down.

`ConnectionHandle`, `ServerHandle`, and `StreamHandle` are opaque: their private implementations
wrap the session or server control, the bound local address, and one stream's local buffer and
lifecycle flags, with no public fields, constructor, or eliminator.
-/

namespace QuicDriver

/-! ## Private server-path driver helpers -/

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

private def loopFailureWithCloseResult (error : DriverError)
    (closeResult : Except LeanIn.Net.Error Unit) : DriverError :=
  match closeResult with
  | .ok () => error
  | .error closeError =>
      .endpoint
        s!"{reprStr error}; endpoint close failed: {reprStr (DriverError.transport closeError)}"

private def sharedPushE :
    LeanIn.Task.EAsync DriverError (LeanIn.Task.Item → BaseIO Unit) :=
  LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.push

private def awaitResult {α : Type} (join : LeanIn.Task.Join (Except DriverError α)) :
    LeanIn.Task.EAsync DriverError α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady join ctx (fun result ctx' =>
    match result with
    | .ok value => k (.ok value) ctx'
    | .error error => k (.error error) ctx')⟩

private def resolveAllFor {α : Type} (push : LeanIn.Task.Item → BaseIO Unit)
    (joins : List (LeanIn.Task.Join (Except DriverError α)))
    (result : Except DriverError α) : IO Unit := do
  for join in joins do
    LeanIn.Task.Join.resolveFirst join push result

private def resolveAll (push : LeanIn.Task.Item → BaseIO Unit)
    (joins : List (LeanIn.Task.Join (Except DriverError Unit)))
    (result : Except DriverError Unit) : IO Unit :=
  resolveAllFor push joins result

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

private structure ServerStreamLocalState where
  /-- Bytes written locally and not yet accepted by a flush submission. -/
  buffer : Quic.Bytes := []
  /-- Whether this handle can no longer be used (local close, shutdown, or connection close). -/
  closed : Bool := false
  /-- Whether this handle was closed locally, or its server loop shut down. -/
  localClosed : Bool := false
  /-- Whether the owning connection closed by protocol close, peer close, or idle timeout. -/
  connectionClosed : Bool := false
  /-- Application error code from a peer RESET_STREAM action, when received. -/
  peerReset : Option Nat := none
  /-- Application error code from a peer STOP_SENDING action, when received. -/
  peerStopped : Option Nat := none
  /-- Whether this handle has already delivered the peer's FIN to its caller. -/
  finDelivered : Bool := false

namespace ServerStreamLocal

private structure Impl where
  state : Std.Mutex ServerStreamLocalState

private structure Spec where
  ty : Type
  ofImpl : Impl → ty
  toImpl : ty → Impl

private def specImpl : Spec where
  ty := Impl
  ofImpl := id
  toImpl := id

private opaque spec : Spec := specImpl

end ServerStreamLocal

/-- Opaque server-path local stream state. It is file-private; no public constructor, field, or
eliminator exposes the mutex or state record. -/
private def ServerStreamLocal : Type := (ServerStreamLocal.spec).ty

namespace ServerStreamLocal

private def ofImpl (impl : Impl) : ServerStreamLocal := (spec).ofImpl impl
private def toImpl (streamLocal : ServerStreamLocal) : Impl := (spec).toImpl streamLocal

private def new : IO ServerStreamLocal := do
  pure (ofImpl { state := ← Std.Mutex.new ({} : ServerStreamLocalState) })

private def checkOpen (st : ServerStreamLocalState) : Except DriverError Unit :=
  if st.localClosed then
    .error .handleClosed
  else if st.connectionClosed then
    .error (.engine .connectionClosed)
  else
    match st.peerReset with
    | some code => .error (.streamReset code)
    | none =>
        match st.peerStopped with
        | some code => .error (.streamStopped code)
        | none => .ok ()

private def write (streamLocal : ServerStreamLocal) (bytes : Quic.Bytes) :
    IO (Except DriverError Unit) :=
  (toImpl streamLocal).state.atomically do
    let st ← get
    match checkOpen st with
    | .error error => pure (.error error)
    | .ok () =>
        set { st with buffer := st.buffer ++ bytes }
        pure (.ok ())

private def flushSnapshot (streamLocal : ServerStreamLocal) :
    IO (Except DriverError (Option Quic.Bytes)) :=
  (toImpl streamLocal).state.atomically do
    let st ← get
    match checkOpen st with
    | .error error => pure (.error error)
    | .ok () =>
        if st.buffer.isEmpty then pure (.ok none)
        else pure (.ok (some st.buffer))

private def clearFlush (streamLocal : ServerStreamLocal) (data : Quic.Bytes) : IO Unit :=
  (toImpl streamLocal).state.atomically do
    let st ← get
    if st.buffer.length >= data.length && st.buffer.take data.length == data then
      set { st with buffer := st.buffer.drop data.length }
    else
      pure ()

private def clearBuffer (streamLocal : ServerStreamLocal) : IO Unit :=
  (toImpl streamLocal).state.atomically do
    modify fun st => { st with buffer := [] }

private def precheck (streamLocal : ServerStreamLocal) : IO (Except DriverError Unit) :=
  (toImpl streamLocal).state.atomically do
    pure (checkOpen (← get))

private def close (streamLocal : ServerStreamLocal) : IO Bool :=
  (toImpl streamLocal).state.atomically do
    let st ← get
    if st.closed then pure false
    else
      set { st with closed := true, localClosed := true }
      pure true

private def markClosed (streamLocal : ServerStreamLocal) : IO Unit :=
  (toImpl streamLocal).state.atomically do
    modify fun st => { st with closed := true, localClosed := true }

private def markConnectionClosed (streamLocal : ServerStreamLocal) : IO Unit :=
  (toImpl streamLocal).state.atomically do
    modify fun st => { st with closed := true, connectionClosed := true }

private def markReset (streamLocal : ServerStreamLocal) (code : Nat) : IO Unit :=
  (toImpl streamLocal).state.atomically do
    modify fun st => { st with peerReset := some code }

private def markStopped (streamLocal : ServerStreamLocal) (code : Nat) : IO Unit :=
  (toImpl streamLocal).state.atomically do
    modify fun st => { st with peerStopped := some code }

private def markFinDelivered (streamLocal : ServerStreamLocal) : IO Unit :=
  (toImpl streamLocal).state.atomically do
    modify fun st => { st with finDelivered := true }

private def isClosed (streamLocal : ServerStreamLocal) : IO Bool :=
  (toImpl streamLocal).state.atomically do
    pure (← get).closed

private def readPrecheck (streamLocal : ServerStreamLocal) :
    IO (Except DriverError (Option ReadResult)) :=
  (toImpl streamLocal).state.atomically do
    let st ← get
    if st.localClosed then pure (.error .handleClosed)
    else if st.connectionClosed then pure (.error (.engine .connectionClosed))
    else
      match st.peerReset with
      | some code => pure (.ok (some (.reset code)))
      | none =>
          match st.peerStopped with
          | some code => pure (.ok (some (.stopped code)))
          | none =>
              if st.finDelivered then
                pure (.ok (some (.data [] false)))
              else
                pure (.ok none)

end ServerStreamLocal

private structure PendingStreamRead where
  id : Nat
  sid : Quic.StreamId
  maxBytes : Nat
  reply : LeanIn.Task.Join (Except DriverError ReadResult)

/-- Per-server-connection stream bookkeeping: local handle states, pending stream accept/read
waiters, and received peer reset/stop notifications. -/
private structure StreamSideState where
  nextReadId : Nat := 0
  locals : List (Quic.StreamId × ServerStreamLocal) := []
  pendingReads : List PendingStreamRead := []
  pendingAccepts : List (LeanIn.Task.Join (Except DriverError Quic.StreamId)) := []
  resets : List (Quic.StreamId × Nat) := []
  stops : List (Quic.StreamId × Nat) := []

namespace StreamSideState

private def findLocal? (streams : StreamSideState) (sid : Quic.StreamId) :
    Option ServerStreamLocal :=
  (streams.locals.find? (fun entry => entry.1 == sid)).map Prod.snd

private def terminal? (streams : StreamSideState) (sid : Quic.StreamId) :
    Option ReadResult :=
  match streams.resets.find? (fun entry => entry.1 == sid) with
  | some entry => some (.reset entry.2)
  | none =>
      match streams.stops.find? (fun entry => entry.1 == sid) with
      | some entry => some (.stopped entry.2)
      | none => none

private def appendCode (entries : List (Quic.StreamId × Nat))
    (sid : Quic.StreamId) (code : Nat) : List (Quic.StreamId × Nat) :=
  if entries.any (fun entry => entry.1 == sid) then entries
  else entries ++ [(sid, code)]

end StreamSideState

/-- Waiter groups failed together when a server connection or loop stops. -/
private structure WaiterGroups where
  unitJoins : List (LeanIn.Task.Join (Except DriverError Unit)) := []
  connectionJoins : List (LeanIn.Task.Join (Except DriverError Nat)) := []
  streamJoins : List (LeanIn.Task.Join (Except DriverError Quic.StreamId)) := []
  readJoins : List (LeanIn.Task.Join (Except DriverError ReadResult)) := []
  locals : List ServerStreamLocal := []

private def resolveStreamGroups (push : LeanIn.Task.Item → BaseIO Unit)
    (groups : WaiterGroups) (error : DriverError) : IO Unit := do
  resolveAll push groups.unitJoins (.error error)
  resolveAllFor push groups.streamJoins (.error error)
  resolveAllFor push groups.readJoins (.error error)

private def resolveAllGroups (push : LeanIn.Task.Item → BaseIO Unit)
    (groups : WaiterGroups) (error : DriverError) : IO Unit := do
  resolveStreamGroups push groups error
  resolveAllFor push groups.connectionJoins (.error error)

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

private def observationOf (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters) :
    ConnectionObservation :=
  { status := driver.state.status
    handshakeComplete := driver.state.handshakeComplete
    handshakeConfirmed := driver.state.handshakeConfirmed
    closeInfo := driver.state.closeInfo
    datagramsSent := counters.datagramsSent
    datagramsReceived := counters.datagramsReceived
    bytesSent := counters.bytesSent
    bytesReceived := counters.bytesReceived }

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

/-- Convert an engine deadline into a millisecond delay rounded up relative to `now`. -/
private def deadlineOffset (now : Quic.Time) (deadline? : Option Quic.Time) :
    Option Std.Time.Millisecond.Offset :=
  deadline?.map fun deadline =>
    if deadline ≤ now then
      Std.Time.Millisecond.Offset.ofNat 0
    else
      let remaining := deadline - now
      Std.Time.Millisecond.Offset.ofNat ((remaining + 999_999) / 1_000_000)

/-! ## Server control state -/

private def newStopTask : IO (LeanIn.Task.Task Unit) := do
  let cell ← LeanIn.Task.Join.new
  let token ← LeanIn.Task.Cancel.new
  pure (LeanIn.Task.Task.mk cell token)

/-! ## Server control state -/

private inductive ServerCommand where
  | accept (reply : LeanIn.Task.Join (Except DriverError Nat))
  | close (reply : LeanIn.Task.Join (Except DriverError Unit))
  | waitEstablished (connId : Nat) (reply : LeanIn.Task.Join (Except DriverError Unit))
  | waitClosed (connId : Nat) (reply : LeanIn.Task.Join (Except DriverError Unit))
  | closeConnection (connId : Nat) (application : Bool) (code : Nat)
      (reason : Quic.Bytes) (reply : LeanIn.Task.Join (Except DriverError Unit))
  | stopConnection (connId : Nat) (reply : LeanIn.Task.Join (Except DriverError Unit))
  | openStream (connId : Nat) (kind : Quic.StreamType)
      (reply : LeanIn.Task.Join (Except DriverError Quic.StreamId))
  | acceptStream (connId : Nat)
      (reply : LeanIn.Task.Join (Except DriverError Quic.StreamId))
  | flushStream (connId : Nat) (sid : Quic.StreamId)
      (reply : LeanIn.Task.Join (Except DriverError Unit))
  | finishStream (connId : Nat) (sid : Quic.StreamId)
      (reply : LeanIn.Task.Join (Except DriverError Unit))
  | resetStream (connId : Nat) (sid : Quic.StreamId) (code : Nat)
      (reply : LeanIn.Task.Join (Except DriverError Unit))
  | stopSending (connId : Nat) (sid : Quic.StreamId) (code : Nat)
      (reply : LeanIn.Task.Join (Except DriverError Unit))
  | readStream (connId : Nat) (sid : Quic.StreamId) (maxBytes : Nat)
      (reply : LeanIn.Task.Join (Except DriverError ReadResult))

private def resolveServerCommandError (push : LeanIn.Task.Item → BaseIO Unit)
    (command : ServerCommand) (error : DriverError) : IO Unit :=
  match command with
  | .accept reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .close reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .waitEstablished _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .waitClosed _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .closeConnection _ _ _ _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .stopConnection _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .openStream _ _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .acceptStream _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .flushStream _ _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .finishStream _ _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .resetStream _ _ _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .stopSending _ _ _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .readStream _ _ _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)

private def resolveServerCommandsError (push : LeanIn.Task.Item → BaseIO Unit)
    (commands : List ServerCommand) (error : DriverError) : IO Unit := do
  for command in commands do
    resolveServerCommandError push command error

private structure ServerConnEntry where
  active : Bool := true
  observation : ConnectionObservation := {}
  establishedWaiters : List (LeanIn.Task.Join (Except DriverError Unit)) := []
  closedWaiters : List (LeanIn.Task.Join (Except DriverError Unit)) := []
  failure : Option DriverError := none
  streams : StreamSideState := {}

private def deactivateEntries :
    List (Nat × ServerConnEntry) → List (Nat × ServerConnEntry)
  | [] => []
  | (id, entry) :: rest =>
      (id, { entry with
               active := false
               observation := entry.observation
               establishedWaiters := []
               closedWaiters := []
               streams := ({ } : StreamSideState) }) ::
        deactivateEntries rest

private structure ServerControlState where
  commands : List ServerCommand := []
  stop? : Option (LeanIn.Task.Task Unit) := none
  connections : List (Nat × ServerConnEntry) := []
  pendingAccepts : List Nat := []
  acceptWaiters : List (LeanIn.Task.Join (Except DriverError Nat)) := []
  stopped : Bool := false
  failure : Option DriverError := none

private structure ServerControl where
  ownerLane : OwnerLane
  state : Std.Mutex ServerControlState

private inductive ServerEnqueueOutcome where
  | queued (stop? : Option (LeanIn.Task.Task Unit))
  | stopped (error : DriverError)

private def ServerControl.new (ownerLane : OwnerLane) : IO ServerControl := do
  let state ← Std.Mutex.new ({} : ServerControlState)
  pure { ownerLane := ownerLane, state := state }

private def ServerControl.enqueue (control : ServerControl) (command : ServerCommand)
    (push : LeanIn.Task.Item → BaseIO Unit) : IO Unit := do
  let outcome : ServerEnqueueOutcome ← control.state.atomically do
    let state ← get
    if state.stopped then
      pure (.stopped (state.failure.getD .handleClosed))
    else
      let stop? := state.stop?
      set { state with commands := state.commands ++ [command], stop? := none }
      pure (.queued stop?)
  match outcome with
  | .stopped error => resolveServerCommandError push command error
  | .queued stop? =>
      match stop? with
      | some stop => LeanIn.Task.Task.cancel stop push ()
      | none => pure ()

private def ServerControl.takeCommands (control : ServerControl) :
    IO (List ServerCommand) :=
  control.state.atomically do
    let state ← get
    set { state with commands := [] }
    pure state.commands

private def ServerControl.installStop (control : ServerControl)
    (stop : LeanIn.Task.Task Unit) : IO Bool :=
  control.state.atomically do
    let state ← get
    if state.stopped || !state.commands.isEmpty then pure false
    else
      set { state with stop? := some stop }
      pure true

private def ServerControl.clearStop (control : ServerControl) : IO Unit :=
  control.state.atomically do
    modify fun state => { state with stop? := none }

private def updateServerEntry (connId : Nat) (f : ServerConnEntry → ServerConnEntry) :
    List (Nat × ServerConnEntry) → List (Nat × ServerConnEntry)
  | [] => []
  | (id, entry) :: rest =>
      if id == connId then (id, f entry) :: rest
      else (id, entry) :: updateServerEntry connId f rest

private def ServerControl.registerConnection (control : ServerControl) (connId : Nat)
    (observation : ConnectionObservation) : IO Unit :=
  control.state.atomically do
    modify fun state =>
      { state with
          connections :=
            state.connections ++
              [(connId, { active := true, observation := observation })] }

private def ServerControl.publishObservation (control : ServerControl) (connId : Nat)
    (observation : ConnectionObservation) :
    IO (List (LeanIn.Task.Join (Except DriverError Unit))) :=
  control.state.atomically do
    let state ← get
    let established := observation.status == .established
    let mut waiters : List (LeanIn.Task.Join (Except DriverError Unit)) := []
    let mut entries : List (Nat × ServerConnEntry) := []
    for (id, entry) in state.connections do
      if id == connId then
        let resolved :=
          if established && entry.active then entry.establishedWaiters else []
        waiters := waiters ++ resolved
        entries := entries ++
          [(id, { entry with
                    observation := observation
                    establishedWaiters :=
                      if established && entry.active then []
                      else entry.establishedWaiters })]
      else
        entries := entries ++ [(id, entry)]
    set { state with connections := entries }
    pure waiters

private inductive ServerWaiterOutcome where
  | resolved (result : Except DriverError Unit)
  | parked

private def ServerControl.registerEstablished (control : ServerControl) (connId : Nat)
    (reply : LeanIn.Task.Join (Except DriverError Unit)) : IO ServerWaiterOutcome :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure (.resolved (.error .handleClosed))
    | some (_, entry) =>
        match entry.failure with
        | some error => pure (.resolved (.error error))
        | none =>
            if !entry.active then pure (.resolved (.error .handleClosed))
            else if state.stopped then pure (.resolved (.error .handleClosed))
            else if entry.observation.status == .established then pure (.resolved (.ok ()))
            else if entry.observation.status == .closing ||
                entry.observation.status == .closed then
              pure (.resolved (.error (.engine .connectionClosed)))
            else
              set { state with
                connections := updateServerEntry connId
                  (fun e => { e with establishedWaiters := reply :: e.establishedWaiters })
                  state.connections }
              pure .parked

private def ServerControl.registerClosed (control : ServerControl) (connId : Nat)
    (reply : LeanIn.Task.Join (Except DriverError Unit)) : IO ServerWaiterOutcome :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure (.resolved (.error .handleClosed))
    | some (_, entry) =>
        match entry.failure with
        | some error => pure (.resolved (.error error))
        | none =>
            if !entry.active then pure (.resolved (.error .handleClosed))
            else if state.stopped then pure (.resolved (.error .handleClosed))
            else if entry.observation.status == .closed then pure (.resolved (.ok ()))
            else
              set { state with
                connections := updateServerEntry connId
                  (fun e => { e with closedWaiters := reply :: e.closedWaiters })
                  state.connections }
              pure .parked

private def ServerControl.missingConnectionError (control : ServerControl) (connId : Nat) :
    IO DriverError :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure .handleClosed
    | some (_, entry) =>
        match entry.failure with
        | some error => pure error
        | none =>
            if entry.active && (entry.observation.status == .closing ||
                entry.observation.status == .closed) then
              pure (.engine .connectionClosed)
            else pure .handleClosed

private def ServerControl.takeClosedWaiters (control : ServerControl) (connId : Nat) :
    IO (List (LeanIn.Task.Join (Except DriverError Unit))) :=
  control.state.atomically do
    let state ← get
    let waiters :=
      match state.connections.find? (fun (id, _) => id == connId) with
      | none => []
      | some (_, entry) => entry.closedWaiters
    set { state with
          connections := updateServerEntry connId
            (fun e => { e with closedWaiters := [] }) state.connections }
    pure waiters

/-- Take one server connection's parked protocol-level waiters: established waiters, pending
stream accepts, pending stream reads, and the stream handle locals that must observe the
connection close. -/
private def ServerControl.failConnectionWaiters (control : ServerControl) (connId : Nat) :
    IO WaiterGroups :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure {}
    | some (_, entry) =>
        let waits := entry.streams
        let groups : WaiterGroups :=
          { unitJoins := entry.establishedWaiters
            streamJoins := waits.pendingAccepts
            readJoins := waits.pendingReads.map (fun item => item.reply)
            locals := waits.locals.map Prod.snd }
        set { state with
              connections := updateServerEntry connId
                (fun e => { e with
                              establishedWaiters := []
                              streams := { waits with
                                            pendingAccepts := []
                                            pendingReads := [] } })
                state.connections }
        pure groups

private def ServerControl.failConnection (control : ServerControl) (connId : Nat)
    (error : DriverError) : IO WaiterGroups :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure {}
    | some (_, entry) =>
        if !entry.active then pure {}
        else
          let waits := entry.streams
          let groups : WaiterGroups :=
            { unitJoins := entry.establishedWaiters ++ entry.closedWaiters
              streamJoins := waits.pendingAccepts
              readJoins := waits.pendingReads.map (fun item => item.reply)
              locals := waits.locals.map Prod.snd }
          set { state with
                connections := updateServerEntry connId
                  (fun e => { e with
                                failure := some error
                                establishedWaiters := []
                                closedWaiters := []
                                streams := {} })
                  state.connections }
          pure groups

private structure ServerDeactivated where
  active : Bool := false
  establishedWaiters : List (LeanIn.Task.Join (Except DriverError Unit)) := []
  closedWaiters : List (LeanIn.Task.Join (Except DriverError Unit)) := []
  streamJoins : List (LeanIn.Task.Join (Except DriverError Quic.StreamId)) := []
  readJoins : List (LeanIn.Task.Join (Except DriverError ReadResult)) := []
  locals : List ServerStreamLocal := []

private def ServerControl.deactivateConnection (control : ServerControl) (connId : Nat) :
    IO ServerDeactivated :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure {}
    | some (_, entry) =>
        if !entry.active then pure {}
        else
          let waits := entry.streams
          set { state with
                connections := updateServerEntry connId
                  (fun e => { e with
                                active := false
                                establishedWaiters := []
                                closedWaiters := []
                                streams := ({ } : StreamSideState) })
                  state.connections }
          pure
            { active := true
              establishedWaiters := entry.establishedWaiters
              closedWaiters := entry.closedWaiters
              streamJoins := waits.pendingAccepts
              readJoins := waits.pendingReads.map (fun item => item.reply)
              locals := waits.locals.map Prod.snd }

private inductive AcceptOutcome where
  | queued (connId : Nat)
  | parked

private def ServerControl.acceptOrPark (control : ServerControl)
    (reply : LeanIn.Task.Join (Except DriverError Nat)) : IO AcceptOutcome :=
  control.state.atomically do
    let state ← get
    match state.pendingAccepts with
    | connId :: rest =>
        set { state with pendingAccepts := rest }
        pure (.queued connId)
    | [] =>
        set { state with acceptWaiters := state.acceptWaiters ++ [reply] }
        pure .parked

private def ServerControl.offerConnection (control : ServerControl) (connId : Nat) :
    IO (Option (LeanIn.Task.Join (Except DriverError Nat))) :=
  control.state.atomically do
    let state ← get
    match state.acceptWaiters with
    | reply :: rest =>
        set { state with acceptWaiters := rest }
        pure (some reply)
    | [] =>
        set { state with pendingAccepts := state.pendingAccepts ++ [connId] }
        pure none

private def updateServerStreams (connId : Nat)
    (f : StreamSideState → StreamSideState) :
    List (Nat × ServerConnEntry) → List (Nat × ServerConnEntry)
  | [] => []
  | (id, entry) :: rest =>
      if id == connId then
        (id, { entry with streams := f entry.streams }) :: rest
      else
        (id, entry) :: updateServerStreams connId f rest

private def ServerControl.failAll (control : ServerControl) (error : DriverError) :
    IO WaiterGroups :=
  control.state.atomically do
    let state ← get
    let mut groups : WaiterGroups := {}
    groups := { groups with connectionJoins := state.acceptWaiters }
    for (_, entry) in state.connections do
      groups := { groups with
        unitJoins := groups.unitJoins ++ entry.establishedWaiters ++ entry.closedWaiters
        streamJoins := groups.streamJoins ++ entry.streams.pendingAccepts
        readJoins := groups.readJoins ++
          entry.streams.pendingReads.map (fun item => item.reply)
        locals := groups.locals ++ entry.streams.locals.map Prod.snd }
    for command in state.commands do
      match command with
      | .accept reply =>
          groups := { groups with
            connectionJoins := groups.connectionJoins ++ [reply] }
      | .close reply => groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .waitEstablished _ reply =>
          groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .waitClosed _ reply =>
          groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .closeConnection _ _ _ _ reply =>
          groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .stopConnection _ reply =>
          groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .openStream _ _ reply =>
          groups := { groups with streamJoins := groups.streamJoins ++ [reply] }
      | .acceptStream _ reply =>
          groups := { groups with streamJoins := groups.streamJoins ++ [reply] }
      | .flushStream _ _ reply =>
          groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .finishStream _ _ reply =>
          groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .resetStream _ _ _ reply =>
          groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .stopSending _ _ _ reply =>
          groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .readStream _ _ _ reply =>
          groups := { groups with readJoins := groups.readJoins ++ [reply] }
    set { state with
          stopped := true
          failure := some error
          commands := []
          stop? := none
          connections := deactivateEntries state.connections
          pendingAccepts := []
          acceptWaiters := [] }
    pure groups

private def ServerControl.registerStreamLocal (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) : IO (Option ServerStreamLocal) := do
  let streamLocal ← ServerStreamLocal.new
  let result ← control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure (none : Option (Option ReadResult × Bool × Bool))
    | some (_, entry) =>
        let streams := entry.streams
        set { state with
          connections := updateServerStreams connId
            (fun current => { current with locals := current.locals ++ [(sid, streamLocal)] })
            state.connections }
        pure (some (streams.terminal? sid, !entry.active || state.stopped,
          entry.observation.status == .closing || entry.observation.status == .closed))
  match result with
  | none => pure none
  | some (codes, stopped, connectionClosed) =>
      if stopped then
        streamLocal.markClosed
      else if connectionClosed then
        streamLocal.markConnectionClosed
      else
        match codes with
        | some (.reset code) => streamLocal.markReset code
        | some (.stopped code) => streamLocal.markStopped code
        | _ => pure ()
      pure (some streamLocal)

private def ServerControl.streamTerminal (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) : IO (Option ReadResult) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure none
    | some (_, entry) => pure (entry.streams.terminal? sid)

private def ServerControl.streamLocal? (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) : IO (Option ServerStreamLocal) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure none
    | some (_, entry) => pure (entry.streams.findLocal? sid)

private def ServerControl.recordReset (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) (code : Nat) :
    IO (Option ServerStreamLocal × List (LeanIn.Task.Join (Except DriverError ReadResult))) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure (none, [])
    | some (_, entry) =>
        let streams := entry.streams
        let reads := streams.pendingReads.filter (fun item => item.sid == sid)
        let remaining := streams.pendingReads.filter (fun item => item.sid != sid)
        set { state with
          connections := updateServerStreams connId
            (fun current => { current with
              pendingReads := remaining
              resets := StreamSideState.appendCode current.resets sid code })
            state.connections }
        pure (streams.findLocal? sid, reads.map (fun item => item.reply))

private def ServerControl.recordStop (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) (code : Nat) :
    IO (Option ServerStreamLocal × List (LeanIn.Task.Join (Except DriverError ReadResult))) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure (none, [])
    | some (_, entry) =>
        let streams := entry.streams
        let reads := streams.pendingReads.filter (fun item => item.sid == sid)
        let remaining := streams.pendingReads.filter (fun item => item.sid != sid)
        set { state with
          connections := updateServerStreams connId
            (fun current => { current with
              pendingReads := remaining
              stops := StreamSideState.appendCode current.stops sid code })
            state.connections }
        pure (streams.findLocal? sid, reads.map (fun item => item.reply))

private def ServerControl.addPendingRead (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) (maxBytes : Nat)
    (reply : LeanIn.Task.Join (Except DriverError ReadResult)) : IO Unit :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure ()
    | some _ =>
        set { state with
          connections := updateServerStreams connId
            (fun streams =>
              let id := streams.nextReadId
              { streams with
                nextReadId := id + 1
                pendingReads := streams.pendingReads ++
                  [({ id := id, sid := sid, maxBytes := maxBytes, reply := reply } :
                    PendingStreamRead)] })
            state.connections }

private def ServerControl.pendingReadsSnapshot (control : ServerControl) (connId : Nat) :
    IO (List PendingStreamRead) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure []
    | some (_, entry) => pure entry.streams.pendingReads

private def ServerControl.removePendingReads (control : ServerControl) (connId : Nat)
    (ids : List Nat) : IO Unit :=
  control.state.atomically do
    let state ← get
    set { state with
      connections := updateServerStreams connId
        (fun current => { current with
          pendingReads :=
            current.pendingReads.filter (fun entry => !ids.contains entry.id) })
        state.connections }

private def ServerControl.addPendingAccept (control : ServerControl) (connId : Nat)
    (reply : LeanIn.Task.Join (Except DriverError Quic.StreamId)) : IO Unit :=
  control.state.atomically do
    let state ← get
    set { state with
      connections := updateServerStreams connId
        (fun streams => { streams with
          pendingAccepts := streams.pendingAccepts ++ [reply] })
        state.connections }

private def ServerControl.pendingAcceptHead? (control : ServerControl) (connId : Nat) :
    IO (Option (LeanIn.Task.Join (Except DriverError Quic.StreamId))) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure none
    | some (_, entry) =>
        match entry.streams.pendingAccepts with
        | [] => pure none
        | reply :: _ => pure (some reply)

private def ServerControl.dropPendingAccept (control : ServerControl) (connId : Nat) :
    IO Unit :=
  control.state.atomically do
    let state ← get
    set { state with
      connections := updateServerStreams connId
        (fun streams => { streams with
          pendingAccepts := match streams.pendingAccepts with
            | [] => []
            | _ :: rest => rest })
        state.connections }

/-! ## Opaque handles -/

private inductive ConnBackend where
  | client (control : ClientControl)
  | server (control : ServerControl) (connId : Nat)

namespace StreamHandle

private inductive StreamBackend where
  | client (control : ClientControl) (streamLocal : StreamLocal)
  | server (control : ServerControl) (connId : Nat) (streamLocal : ServerStreamLocal)

private structure Impl where
  backend : StreamBackend
  id : Quic.StreamId

private structure Spec where
  ty : Type
  ofImpl : Impl → ty
  toImpl : ty → Impl

private def specImpl : Spec where
  ty := Impl
  ofImpl := id
  toImpl := id

private opaque spec : Spec := specImpl

end StreamHandle

/-- Opaque owner-lane stream handle. Public operations are its only interface; no constructor,
field, or eliminator exposes its internal state or the owning connection's identity tokens. -/
def StreamHandle : Type := (StreamHandle.spec).ty

namespace StreamHandle

private def ofImpl (impl : Impl) : StreamHandle := (spec).ofImpl impl
private def toImpl (handle : StreamHandle) : Impl := (spec).toImpl handle

end StreamHandle

namespace ConnectionHandle

private structure Impl where
  backend : ConnBackend
  address : Std.Net.SocketAddress

private structure Spec where
  ty : Type
  ofImpl : Impl → ty
  toImpl : ty → Impl

private def specImpl : Spec where
  ty := Impl
  ofImpl := id
  toImpl := id

private opaque spec : Spec := specImpl

end ConnectionHandle

/-- Opaque owner-lane connection handle. -/
def ConnectionHandle : Type := (ConnectionHandle.spec).ty

namespace ConnectionHandle

private def ofImpl (impl : Impl) : ConnectionHandle := (spec).ofImpl impl
private def toImpl (handle : ConnectionHandle) : Impl := (spec).toImpl handle

end ConnectionHandle

namespace ServerHandle

private structure Impl where
  control : ServerControl
  address : Std.Net.SocketAddress

private structure Spec where
  ty : Type
  ofImpl : Impl → ty
  toImpl : ty → Impl

private def specImpl : Spec where
  ty := Impl
  ofImpl := id
  toImpl := id

private opaque spec : Spec := specImpl

end ServerHandle

/-- Opaque owner-lane server handle: one bound endpoint accepting server connections. -/
def ServerHandle : Type := (ServerHandle.spec).ty

namespace ServerHandle

private def ofImpl (impl : Impl) : ServerHandle := (spec).ofImpl impl
private def toImpl (handle : ServerHandle) : Impl := (spec).toImpl handle

end ServerHandle

/-! ## Server loop -/

private structure ServerLoopRuntime where
  crypto : Quic.CryptoPrimitives
  clock : LeanIn.Runtime.Clock
  endpoint : LeaninQuic.Endpoint
  control : ServerControl
  engineConfig : Quic.Connection.Engine.Config
  credentials : TlsCredentials
  mintConnectionId : Nat → Quic.Bytes
  bridges : IO.Ref (List (Nat × Bridge.Context))

private structure ServerConn where
  id : Nat
  driver : LeaninQuic.DriverState Bridge.Trace
  bridge : Bridge.Context
  counters : Counters

private def trackServerBridge (rt : ServerLoopRuntime) (connId : Nat)
    (bridge : Bridge.Context) : IO Unit := do
  rt.bridges.modify fun current => current ++ [(connId, bridge)]

private def freeServerBridge (rt : ServerLoopRuntime) (connId : Nat) : IO Unit := do
  let entries ← rt.bridges.get
  let removed := entries.filter fun entry => entry.1 == connId
  let remaining := entries.filter fun entry => entry.1 != connId
  rt.bridges.set remaining
  for (_, bridge) in removed do
    Bridge.freeSession bridge

private def publishServerObservation (rt : ServerLoopRuntime)
    (connId : Nat) (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters) :
    LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO (rt.control.publishObservation connId (observationOf driver counters))
  liftIO (resolveAll push waiters (.ok ()))

private def failServerProtocolWaiters (rt : ServerLoopRuntime) (connId : Nat) :
    LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  let groups ← liftIO (rt.control.failConnectionWaiters connId)
  for streamLocal in groups.locals do
    liftIO (streamLocal.markConnectionClosed)
  let error : DriverError := .engine .connectionClosed
  liftIO (resolveStreamGroups push groups error)

private def failServerConnectionWaiters (rt : ServerLoopRuntime) (connId : Nat)
    (error : DriverError) : LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  let groups ← liftIO (rt.control.failConnection connId error)
  for streamLocal in groups.locals do
    liftIO (streamLocal.markClosed)
  liftIO (resolveStreamGroups push groups error)

private def notifyServerClosed (rt : ServerLoopRuntime) (connId : Nat) :
    LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO (rt.control.takeClosedWaiters connId)
  liftIO (resolveAll push waiters (.ok ()))

private def applyServerSignals (rt : ServerLoopRuntime) (connId : Nat)
    (signals : StreamSignals) :
    LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  for (sid, code) in signals.resets do
    let (found?, reads) ← liftIO (rt.control.recordReset connId sid code)
    match found? with
    | some streamLocal => liftIO (streamLocal.markReset code)
    | none => pure ()
    liftIO (resolveAllFor push reads (.ok (.reset code)))
  for (sid, code) in signals.stops do
    let (found?, reads) ← liftIO (rt.control.recordStop connId sid code)
    match found? with
    | some streamLocal => liftIO (streamLocal.markStopped code)
    | none => pure ()
    liftIO (resolveAllFor push reads (.ok (.stopped code)))

private def applyServerEffects (rt : ServerLoopRuntime) (connId : Nat)
    (driver : LeaninQuic.DriverState Bridge.Trace)
    (counters : Counters) (actions : List Quic.Connection.Engine.Action) :
    LeanIn.Task.EAsync DriverError (Counters × StreamSignals) := do
  let processed ← processActions rt.endpoint driver counters actions
  applyServerSignals rt connId processed.signals
  publishServerObservation rt connId driver processed.counters
  if processed.closed?.isSome || driver.state.status == .closed then
    failServerProtocolWaiters rt connId
  if driver.state.status == .closed then
    liftIO (freeServerBridge rt connId)
    notifyServerClosed rt connId
  pure (processed.counters, processed.signals)

private def freeAllBridges (rt : ServerLoopRuntime) : LeanIn.Task.EAsync DriverError Unit := do
  let entries ← liftIO rt.bridges.get
  liftIO (rt.bridges.set [])
  for (_, bridge) in entries do
    liftIO (Bridge.freeSession bridge)

private def failServerLoop (rt : ServerLoopRuntime) (error : DriverError) :
    LeanIn.Task.EAsync DriverError Unit := do
  let closeResult ← captureNet rt.endpoint.close
  let reported := loopFailureWithCloseResult error closeResult
  let push ← sharedPushE
  let groups ← liftIO (rt.control.failAll reported)
  for streamLocal in groups.locals do
    liftIO (streamLocal.markClosed)
  freeAllBridges rt
  liftIO (resolveAllGroups push groups reported)

private def replaceServerConn (conn : ServerConn) (connections : List ServerConn) :
    List ServerConn :=
  if conn.driver.state.status == .closed then
    connections.filter fun current => current.id != conn.id
  else
    match connections with
    | [] => []
    | current :: rest =>
        if current.id == conn.id then conn :: rest
        else current :: replaceServerConn conn rest

private def dropServerConn (connId : Nat) (connections : List ServerConn) :
    List ServerConn :=
  connections.filter fun current => current.id != connId

private partial def processServerCommands (rt : ServerLoopRuntime)
    (connections : List ServerConn) (nextId : Nat)
    (commands : List ServerCommand) :
    LeanIn.Task.EAsync DriverError (Option (List ServerConn × Nat)) := do
  match commands with
  | [] => pure (some (connections, nextId))
  | command :: rest =>
      match command with
      | .accept reply =>
          let push ← sharedPushE
          match ← liftIO (rt.control.acceptOrPark reply) with
          | .queued connId =>
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok connId))
          | .parked => pure ()
          processServerCommands rt connections nextId rest
      | .close reply =>
          let closeResult ← captureNet rt.endpoint.close
          let push ← sharedPushE
          let groups ← liftIO (rt.control.failAll .handleClosed)
          for streamLocal in groups.locals do
            liftIO (streamLocal.markClosed)
          freeAllBridges rt
          liftIO (resolveAllGroups push groups .handleClosed)
          let result : Except DriverError Unit :=
            match closeResult with
            | .ok () => .ok ()
            | .error error => .error (.transport error)
          liftIO (LeanIn.Task.Join.resolveFirst reply push result)
          pure none
      | .waitEstablished connId reply =>
          let push ← sharedPushE
          match ← liftIO (rt.control.registerEstablished connId reply) with
          | .resolved result =>
              liftIO (LeanIn.Task.Join.resolveFirst reply push result)
          | .parked => pure ()
          processServerCommands rt connections nextId rest
      | .waitClosed connId reply =>
          let push ← sharedPushE
          match ← liftIO (rt.control.registerClosed connId reply) with
          | .resolved result =>
              liftIO (LeanIn.Task.Join.resolveFirst reply push result)
          | .parked => pure ()
          processServerCommands rt connections nextId rest
      | .closeConnection connId application code reason reply =>
          let push ← sharedPushE
          match connections.find? (fun conn => conn.id == connId) with
          | none =>
              let error ← liftIO (rt.control.missingConnectionError connId)
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
              processServerCommands rt connections nextId rest
          | some conn =>
              let now ← liftIO rt.clock.now
              let event : Quic.Connection.Engine.Event :=
                if application then .closeApplication code reason
                else .close code reason
              match ← liftIO (Bridge.step conn.bridge rt.crypto now conn.driver.state event) with
              | .error error =>
                  match error with
                  | .engine _ =>
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                      processServerCommands rt connections nextId rest
                  | _ =>
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                      liftIO (freeServerBridge rt connId)
                      failServerConnectionWaiters rt connId error
                      processServerCommands rt (dropServerConn connId connections) nextId rest
              | .ok (state', actions) =>
                  let driver' := driverOf state' conn.driver.peerAddr actions
                  let effectsResult ←
                    try
                      let result ←
                        applyServerEffects rt connId driver' conn.counters actions
                      pure (.ok result : Except DriverError (Counters × StreamSignals))
                    catch error =>
                      pure (.error (error : DriverError))
                  match effectsResult with
                  | .error error =>
                      let push ← sharedPushE
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                      liftIO (resolveServerCommandsError push rest error)
                      throw error
                  | .ok (counters', _) =>
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
                      let connections' :=
                        replaceServerConn
                          { conn with driver := driver', counters := counters' }
                          connections
                      processServerCommands rt connections' nextId rest
      | .stopConnection connId reply =>
          let push ← sharedPushE
          let deactivated ← liftIO (rt.control.deactivateConnection connId)
          if !deactivated.active then
            liftIO (LeanIn.Task.Join.resolveFirst reply push (.error .handleClosed))
            processServerCommands rt connections nextId rest
          else
            for streamLocal in deactivated.locals do
              liftIO (streamLocal.markClosed)
            liftIO (freeServerBridge rt connId)
            liftIO (resolveAll push deactivated.establishedWaiters (.error .handleClosed))
            liftIO (resolveAll push deactivated.closedWaiters (.error .handleClosed))
            liftIO (resolveAllFor push deactivated.streamJoins (.error .handleClosed))
            liftIO (resolveAllFor push deactivated.readJoins (.error .handleClosed))
            liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
            processServerCommands rt (dropServerConn connId connections) nextId rest
      | .openStream connId kind reply =>
          let push ← sharedPushE
          match connections.find? (fun conn => conn.id == connId) with
          | none =>
              let error ← liftIO (rt.control.missingConnectionError connId)
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
              processServerCommands rt connections nextId rest
          | some conn =>
              let now ← liftIO rt.clock.now
              match ← liftIO (Bridge.step conn.bridge rt.crypto now conn.driver.state
                  (.openStream kind)) with
              | .error error =>
                  let mapped :=
                    match error with
                    | .engine cause => mapEngineError cause
                    | other => other
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error mapped))
                  match error with
                  | .engine _ => processServerCommands rt connections nextId rest
                  | _ =>
                      liftIO (freeServerBridge rt connId)
                      failServerConnectionWaiters rt connId error
                      processServerCommands rt (dropServerConn connId connections) nextId rest
              | .ok (state', actions) =>
                  let driver' := driverOf state' conn.driver.peerAddr actions
                  let effectsResult ←
                    try
                      let result ←
                        applyServerEffects rt connId driver' conn.counters actions
                      pure (.ok result : Except DriverError (Counters × StreamSignals))
                    catch error =>
                      pure (.error (error : DriverError))
                  match effectsResult with
                  | .error error =>
                      let push ← sharedPushE
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                      liftIO (resolveServerCommandsError push rest error)
                      throw error
                  | .ok (counters', signals) =>
                      let result : Except DriverError Quic.StreamId :=
                        match signals.accepted with
                        | sid :: _ => .ok sid
                        | [] => .error (.engine .invalidState)
                      let push ← sharedPushE
                      liftIO (LeanIn.Task.Join.resolveFirst reply push result)
                      let connections' :=
                        replaceServerConn
                          { conn with driver := driver', counters := counters' }
                          connections
                      processServerCommands rt connections' nextId rest
      | .acceptStream connId reply =>
          let push ← sharedPushE
          match connections.find? (fun conn => conn.id == connId) with
          | none =>
              let error ← liftIO (rt.control.missingConnectionError connId)
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
              processServerCommands rt connections nextId rest
          | some _ =>
              liftIO (rt.control.addPendingAccept connId reply)
              processServerCommands rt connections nextId rest
      | .flushStream connId sid reply =>
          let push ← sharedPushE
          match connections.find? (fun conn => conn.id == connId) with
          | none =>
              let error ← liftIO (rt.control.missingConnectionError connId)
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
              processServerCommands rt connections nextId rest
          | some conn =>
              match ← liftIO (rt.control.streamLocal? connId sid) with
              | none =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error .handleClosed))
                  processServerCommands rt connections nextId rest
              | some streamLocal =>
                  match ← liftIO streamLocal.flushSnapshot with
                  | .error error =>
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                      processServerCommands rt connections nextId rest
                  | .ok none =>
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
                      processServerCommands rt connections nextId rest
                  | .ok (some data) =>
                      let now ← liftIO rt.clock.now
                      match ← liftIO (Bridge.step conn.bridge rt.crypto now conn.driver.state
                          (.writeStream sid data false)) with
                      | .error error =>
                          let mapped :=
                            match error with
                            | .engine cause => mapEngineError cause
                            | other => other
                          liftIO (LeanIn.Task.Join.resolveFirst reply push (.error mapped))
                          match error with
                          | .engine _ => processServerCommands rt connections nextId rest
                          | _ =>
                              liftIO (freeServerBridge rt connId)
                              failServerConnectionWaiters rt connId error
                              processServerCommands rt (dropServerConn connId connections) nextId rest
                      | .ok (state', actions) =>
                          let driver' := driverOf state' conn.driver.peerAddr actions
                          let effectsResult ←
                            try
                              let result ←
                                applyServerEffects rt connId driver' conn.counters
                                  actions
                              pure (.ok result : Except DriverError (Counters × StreamSignals))
                            catch error =>
                              pure (.error (error : DriverError))
                          match effectsResult with
                          | .error error =>
                              let push ← sharedPushE
                              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                              liftIO (resolveServerCommandsError push rest error)
                              throw error
                          | .ok (counters', _) =>
                              liftIO (streamLocal.clearFlush data)
                              liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
                              let connections' :=
                                replaceServerConn
                                  { conn with driver := driver', counters := counters' }
                                  connections
                              processServerCommands rt connections' nextId rest
      | .finishStream connId sid reply =>
          let push ← sharedPushE
          match connections.find? (fun conn => conn.id == connId) with
          | none =>
              let error ← liftIO (rt.control.missingConnectionError connId)
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
              processServerCommands rt connections nextId rest
          | some conn =>
              match ← liftIO (rt.control.streamLocal? connId sid) with
              | none =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error .handleClosed))
                  processServerCommands rt connections nextId rest
              | some streamLocal =>
                  match ← liftIO streamLocal.flushSnapshot with
                  | .error error =>
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                      processServerCommands rt connections nextId rest
                  | .ok snapshot =>
                      let now ← liftIO rt.clock.now
                      let event : Quic.Connection.Engine.Event :=
                        match snapshot with
                        | some data => .writeStream sid data true
                        | none => .finishStream sid
                      match ← liftIO (Bridge.step conn.bridge rt.crypto now conn.driver.state
                          event) with
                      | .error error =>
                          let mapped :=
                            match error with
                            | .engine cause => mapEngineError cause
                            | other => other
                          liftIO (LeanIn.Task.Join.resolveFirst reply push (.error mapped))
                          match error with
                          | .engine _ => processServerCommands rt connections nextId rest
                          | _ =>
                              liftIO (freeServerBridge rt connId)
                              failServerConnectionWaiters rt connId error
                              processServerCommands rt (dropServerConn connId connections) nextId rest
                      | .ok (state', actions) =>
                          let driver' := driverOf state' conn.driver.peerAddr actions
                          let effectsResult ←
                            try
                              let result ←
                                applyServerEffects rt connId driver' conn.counters
                                  actions
                              pure (.ok result : Except DriverError (Counters × StreamSignals))
                            catch error =>
                              pure (.error (error : DriverError))
                          match effectsResult with
                          | .error error =>
                              let push ← sharedPushE
                              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                              liftIO (resolveServerCommandsError push rest error)
                              throw error
                          | .ok (counters', _) =>
                              match snapshot with
                              | some data => liftIO (streamLocal.clearFlush data)
                              | none => pure ()
                              liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
                              let connections' :=
                                replaceServerConn
                                  { conn with driver := driver', counters := counters' }
                                  connections
                              processServerCommands rt connections' nextId rest
      | .resetStream connId sid code reply =>
          let push ← sharedPushE
          match connections.find? (fun conn => conn.id == connId) with
          | none =>
              let error ← liftIO (rt.control.missingConnectionError connId)
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
              processServerCommands rt connections nextId rest
          | some conn =>
              match ← liftIO (rt.control.streamTerminal connId sid) with
              | some (.reset peerCode) =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push
                    (.error (.streamReset peerCode)))
                  processServerCommands rt connections nextId rest
              | some (.stopped peerCode) =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push
                    (.error (.streamStopped peerCode)))
                  processServerCommands rt connections nextId rest
              | _ =>
                  match varintOfCode code with
                  | .error error =>
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                      processServerCommands rt connections nextId rest
                  | .ok varint =>
                      let now ← liftIO rt.clock.now
                      match ← liftIO (Bridge.step conn.bridge rt.crypto now conn.driver.state
                          (.resetStream sid varint)) with
                      | .error error =>
                          let mapped :=
                            match error with
                            | .engine cause => mapEngineError cause
                            | other => other
                          liftIO (LeanIn.Task.Join.resolveFirst reply push (.error mapped))
                          match error with
                          | .engine _ => processServerCommands rt connections nextId rest
                          | _ =>
                              liftIO (freeServerBridge rt connId)
                              failServerConnectionWaiters rt connId error
                              processServerCommands rt (dropServerConn connId connections) nextId rest
                      | .ok (state', actions) =>
                          let driver' := driverOf state' conn.driver.peerAddr actions
                          let effectsResult ←
                            try
                              let result ←
                                applyServerEffects rt connId driver' conn.counters
                                  actions
                              pure (.ok result : Except DriverError (Counters × StreamSignals))
                            catch error =>
                              pure (.error (error : DriverError))
                          match effectsResult with
                          | .error error =>
                              let push ← sharedPushE
                              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                              liftIO (resolveServerCommandsError push rest error)
                              throw error
                          | .ok (counters', _) =>
                              match ← liftIO (rt.control.streamLocal? connId sid) with
                              | some streamLocal => liftIO streamLocal.clearBuffer
                              | none => pure ()
                              liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
                              let connections' :=
                                replaceServerConn
                                  { conn with driver := driver', counters := counters' }
                                  connections
                              processServerCommands rt connections' nextId rest
      | .stopSending connId sid code reply =>
          let push ← sharedPushE
          match connections.find? (fun conn => conn.id == connId) with
          | none =>
              let error ← liftIO (rt.control.missingConnectionError connId)
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
              processServerCommands rt connections nextId rest
          | some conn =>
              match ← liftIO (rt.control.streamTerminal connId sid) with
              | some (.reset peerCode) =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push
                    (.error (.streamReset peerCode)))
                  processServerCommands rt connections nextId rest
              | some (.stopped peerCode) =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push
                    (.error (.streamStopped peerCode)))
                  processServerCommands rt connections nextId rest
              | _ =>
                  match varintOfCode code with
                  | .error error =>
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                      processServerCommands rt connections nextId rest
                  | .ok varint =>
                      let now ← liftIO rt.clock.now
                      match ← liftIO (Bridge.step conn.bridge rt.crypto now conn.driver.state
                          (.stopSending sid varint)) with
                      | .error error =>
                          let mapped :=
                            match error with
                            | .engine cause => mapEngineError cause
                            | other => other
                          liftIO (LeanIn.Task.Join.resolveFirst reply push (.error mapped))
                          match error with
                          | .engine _ => processServerCommands rt connections nextId rest
                          | _ =>
                              liftIO (freeServerBridge rt connId)
                              failServerConnectionWaiters rt connId error
                              processServerCommands rt (dropServerConn connId connections) nextId rest
                      | .ok (state', actions) =>
                          let driver' := driverOf state' conn.driver.peerAddr actions
                          let effectsResult ←
                            try
                              let result ←
                                applyServerEffects rt connId driver' conn.counters
                                  actions
                              pure (.ok result : Except DriverError (Counters × StreamSignals))
                            catch error =>
                              pure (.error (error : DriverError))
                          match effectsResult with
                          | .error error =>
                              let push ← sharedPushE
                              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                              liftIO (resolveServerCommandsError push rest error)
                              throw error
                          | .ok (counters', _) =>
                              liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
                              let connections' :=
                                replaceServerConn
                                  { conn with driver := driver', counters := counters' }
                                  connections
                              processServerCommands rt connections' nextId rest
      | .readStream connId sid maxBytes reply =>
          let push ← sharedPushE
          match connections.find? (fun conn => conn.id == connId) with
          | none =>
              let error ← liftIO (rt.control.missingConnectionError connId)
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
              processServerCommands rt connections nextId rest
          | some conn =>
              match ← liftIO (rt.control.streamTerminal connId sid) with
              | some result =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok result))
                  processServerCommands rt connections nextId rest
              | none =>
                  let now ← liftIO rt.clock.now
                  match ← liftIO (Bridge.step conn.bridge rt.crypto now conn.driver.state
                      (.readStream sid maxBytes)) with
                  | .error error =>
                      let mapped :=
                        match error with
                        | .engine cause => mapEngineError cause
                        | other => other
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.error mapped))
                      match error with
                      | .engine _ => processServerCommands rt connections nextId rest
                      | _ =>
                          liftIO (freeServerBridge rt connId)
                          failServerConnectionWaiters rt connId error
                          processServerCommands rt (dropServerConn connId connections) nextId rest
                  | .ok (state', actions) =>
                      let driver' := driverOf state' conn.driver.peerAddr actions
                      let effectsResult ←
                        try
                          let result ←
                            applyServerEffects rt connId driver' conn.counters actions
                          pure (.ok result : Except DriverError (Counters × StreamSignals))
                        catch error =>
                          pure (.error (error : DriverError))
                      match effectsResult with
                      | .error error =>
                          let push ← sharedPushE
                          liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                          liftIO (resolveServerCommandsError push rest error)
                          throw error
                      | .ok (counters', signals) =>
                          match signals.datas.find? (fun entry => entry.1 == sid) with
                          | some (_, data, fin) =>
                              if data.length > 0 || fin || maxBytes == 0 then
                                let push ← sharedPushE
                                liftIO (LeanIn.Task.Join.resolveFirst reply push
                                  (.ok (.data data fin)))
                              else
                                liftIO (rt.control.addPendingRead connId sid maxBytes reply)
                          | none =>
                              liftIO (rt.control.addPendingRead connId sid maxBytes reply)
                          let connections' :=
                            replaceServerConn
                              { conn with driver := driver', counters := counters' }
                              connections
                          processServerCommands rt connections' nextId rest

private def serverRoutes (connections : List ServerConn) : List LeaninQuic.LocalCid :=
  let indices := List.range connections.length
  indices.flatMap fun index =>
    match connections[index]? with
    | none => []
    | some conn => LeaninQuic.routeEntries index conn.driver.state

private def serverDeadline (connections : List ServerConn) : Option Quic.Time :=
  connections.foldl
    (fun best conn =>
      match best, conn.driver.deadline with
      | none, deadline => deadline
      | deadline, none => deadline
      | some a, some b => some (min a b))
    none

private partial def advanceServerTimers (rt : ServerLoopRuntime)
    (connections : List ServerConn) (now : Quic.Time) :
    LeanIn.Task.EAsync DriverError (List ServerConn) := do
  match connections with
  | [] => pure []
  | conn :: rest =>
      let rest' ← advanceServerTimers rt rest now
      match conn.driver.deadline with
      | some deadline =>
          if deadline ≤ now then
              match ← liftIO (Bridge.step conn.bridge rt.crypto now conn.driver.state
                  .timerExpired) with
              | .error error =>
                  liftIO (freeServerBridge rt conn.id)
                  failServerConnectionWaiters rt conn.id error
                  pure rest'
              | .ok (state', actions) =>
                  let driver' := driverOf state' conn.driver.peerAddr actions
                  let (counters', _) ←
                    applyServerEffects rt conn.id driver' conn.counters actions
                  if driver'.state.status == .closed then
                    pure rest'
                  else pure ({ conn with driver := driver', counters := counters' } :: rest')
          else pure (conn :: rest')
      | none => pure (conn :: rest')

private partial def retryServerConnAccepts (rt : ServerLoopRuntime)
    (conn : ServerConn) (now : Quic.Time) :
    LeanIn.Task.EAsync DriverError ServerConn := do
  match ← liftIO (rt.control.pendingAcceptHead? conn.id) with
  | none => pure conn
  | some reply =>
      match ← liftIO (Bridge.step conn.bridge rt.crypto now conn.driver.state .acceptStream) with
      | .error error =>
          liftIO (rt.control.dropPendingAccept conn.id)
          let push ← sharedPushE
          let mapped :=
            match error with
            | .engine cause => mapEngineError cause
            | other => other
          liftIO (LeanIn.Task.Join.resolveFirst reply push (.error mapped))
          retryServerConnAccepts rt conn now
      | .ok (state', actions) =>
          let driver' := driverOf state' conn.driver.peerAddr actions
          let (counters', signals) ←
            applyServerEffects rt conn.id driver' conn.counters actions
          match signals.accepted with
          | sid :: _ =>
              liftIO (rt.control.dropPendingAccept conn.id)
              let push ← sharedPushE
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok sid))
              retryServerConnAccepts rt
                { conn with driver := driver', counters := counters' } now
          | [] => pure conn

private partial def retryServerConnReads (rt : ServerLoopRuntime)
    (conn : ServerConn) (now : Quic.Time)
    (pending : List PendingStreamRead) (resolvedIds : List Nat) :
    LeanIn.Task.EAsync DriverError (ServerConn × List Nat) := do
  match pending with
  | [] => pure (conn, resolvedIds)
  | entry :: rest =>
      match ← liftIO (rt.control.streamTerminal conn.id entry.sid) with
      | some result =>
          let push ← sharedPushE
          liftIO (LeanIn.Task.Join.resolveFirst entry.reply push (.ok result))
          retryServerConnReads rt conn now rest (entry.id :: resolvedIds)
      | none =>
          match ← liftIO (Bridge.step conn.bridge rt.crypto now conn.driver.state
              (.readStream entry.sid entry.maxBytes)) with
          | .error error =>
              let push ← sharedPushE
              let mapped :=
                match error with
                | .engine cause => mapEngineError cause
                | other => other
              liftIO (LeanIn.Task.Join.resolveFirst entry.reply push (.error mapped))
              retryServerConnReads rt conn now rest (entry.id :: resolvedIds)
          | .ok (state', actions) =>
              let driver' := driverOf state' conn.driver.peerAddr actions
              let (counters', signals) ←
                applyServerEffects rt conn.id driver' conn.counters actions
              match signals.datas.find? (fun item => item.1 == entry.sid) with
              | some (_, data, fin) =>
                  if data.length > 0 || fin || entry.maxBytes == 0 then
                    let push ← sharedPushE
                    liftIO (LeanIn.Task.Join.resolveFirst entry.reply push
                      (.ok (.data data fin)))
                    retryServerConnReads rt
                      { conn with driver := driver', counters := counters' } now rest
                      (entry.id :: resolvedIds)
                  else
                    retryServerConnReads rt conn now rest resolvedIds
              | none =>
                  retryServerConnReads rt conn now rest resolvedIds

private partial def retryServerWaiters (rt : ServerLoopRuntime)
    (connections : List ServerConn) (now : Quic.Time) :
    LeanIn.Task.EAsync DriverError (List ServerConn) := do
  match connections with
  | [] => pure []
  | conn :: rest =>
      let conn ← retryServerConnAccepts rt conn now
      let pending ← liftIO (rt.control.pendingReadsSnapshot conn.id)
      let (conn, resolvedIds) ← retryServerConnReads rt conn now pending []
      if !resolvedIds.isEmpty then
        liftIO (rt.control.removePendingReads conn.id resolvedIds)
      let rest' ← retryServerWaiters rt rest now
      pure (conn :: rest')

private partial def handleServerDatagram (rt : ServerLoopRuntime)
    (connections : List ServerConn) (nextId : Nat)
    (received : LeanIn.Net.Udp.RecvFrom) (now : Quic.Time) :
    LeanIn.Task.EAsync DriverError (List ServerConn × Nat) := do
  let bytes := received.payload.toList
  let routes := serverRoutes connections
  match LeaninQuic.resolveRoute bytes routes with
  | .drop _ => pure (connections, nextId)
  | .existing index =>
      match connections[index]? with
      | none => pure (connections, nextId)
      | some conn =>
          if conn.driver.state.status == .closed then
            pure (connections, nextId)
          else
            let counters := { conn.counters with
              datagramsReceived := conn.counters.datagramsReceived + 1
              bytesReceived := conn.counters.bytesReceived + bytes.length }
            match ← liftIO (Bridge.step conn.bridge rt.crypto now conn.driver.state
                (.receiveDatagram bytes)) with
            | .error error =>
                match error with
                | .engine _ =>
                    publishServerObservation rt conn.id conn.driver counters
                    pure (replaceServerConn { conn with counters := counters } connections,
                      nextId)
                | _ =>
                    liftIO (freeServerBridge rt conn.id)
                    failServerConnectionWaiters rt conn.id error
                    pure (dropServerConn conn.id connections, nextId)
            | .ok (state', actions) =>
                let driver' := driverOf state' conn.driver.peerAddr actions
                let (counters', _) ←
                  applyServerEffects rt conn.id driver' counters actions
                pure (replaceServerConn
                  { conn with driver := driver', counters := counters' } connections, nextId)
  | .newConnection dcid _scid =>
      let connId := nextId
      let localCid := rt.mintConnectionId connId
      if routes.any (fun entry => entry.connectionId == localCid) then
        throw (.invalidConfiguration
          "minted connection ID duplicates an active connection ID")
      let config := LeaninQuic.connectionConfigForInitial rt.engineConfig dcid localCid
      let bridge ← liftIO (Bridge.Context.new config rt.credentials)
      liftIO (trackServerBridge rt connId bridge)
      match ← liftIO (Bridge.create bridge rt.crypto) with
      | .error _ =>
          liftIO (freeServerBridge rt connId)
          pure (connections, nextId + 1)
      | .ok (state0, actions0) =>
          let baseCounters : Counters :=
            { datagramsReceived := 1, bytesReceived := bytes.length }
          match ← liftIO (Bridge.step bridge rt.crypto now state0 (.receiveDatagram bytes)) with
          | .error _ =>
              liftIO (freeServerBridge rt connId)
              pure (connections, nextId + 1)
          | .ok (state', actions') =>
              let actions := actions0 ++ actions'
              let driver' := driverOf state' (some received.source) actions
              let processed ←
                try
                  processActions rt.endpoint driver' baseCounters actions
                catch error =>
                  liftIO (freeServerBridge rt connId)
                  throw (error : DriverError)
              if driver'.state.status == .closed then
                liftIO (freeServerBridge rt connId)
                pure (connections, nextId + 1)
              else
                liftIO (rt.control.registerConnection connId
                  (observationOf driver' processed.counters))
                applyServerSignals rt connId processed.signals
                publishServerObservation rt connId driver' processed.counters
                if processed.closed?.isSome then
                  failServerProtocolWaiters rt connId
                let conn : ServerConn :=
                  { id := connId, driver := driver', bridge := bridge,
                    counters := processed.counters }
                let push ← sharedPushE
                match ← liftIO (rt.control.offerConnection connId) with
                | some reply =>
                    liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok connId))
                | none => pure ()
                pure (connections ++ [conn], nextId + 1)

private partial def serverLoopRun (rt : ServerLoopRuntime)
    (connections : List ServerConn) (nextId : Nat) :
    LeanIn.Task.EAsync DriverError Unit := do
  let commands ← liftIO rt.control.takeCommands
  match ← processServerCommands rt connections nextId commands with
  | none => pure ()
  | some (connections, nextId) =>
      let now ← liftIO rt.clock.now
      let connections ← retryServerWaiters rt connections now
      let connections ← advanceServerTimers rt connections now
      match connections.find? (fun conn =>
          match conn.driver.deadline with
          | some deadline => decide (deadline ≤ now)
          | none => false) with
      | some _ => serverLoopRun rt connections nextId
      | none =>
          let scheduleNow ← liftIO rt.clock.now
          let deadline? := serverDeadline connections
          match deadline? with
          | some deadline =>
              if deadline ≤ scheduleNow then
                serverLoopRun rt connections nextId
              else
                let stop ← liftIO newStopTask
                let parked ← liftIO (rt.control.installStop stop)
                if !parked then
                  serverLoopRun rt connections nextId
                else
                  let controls : LeanIn.Net.Udp.RecvFromControls :=
                    { maxSize := 65536, deadline := deadlineOffset scheduleNow deadline?,
                      stop := some stop }
                  let result ← captureNet (rt.endpoint.recvFromWith? rt.clock controls)
                  liftIO (rt.control.clearStop)
                  match result with
                  | .ok received =>
                      let observeNow ← liftIO rt.clock.now
                      let (connections, nextId) ←
                        handleServerDatagram rt connections nextId received observeNow
                      serverLoopRun rt connections nextId
                  | .error .deadline => serverLoopRun rt connections nextId
                  | .error .cancelled => serverLoopRun rt connections nextId
                  | .error .closed => throw (.transport .closed)
                  | .error error => throw (.transport error)
          | none =>
              let stop ← liftIO newStopTask
              let parked ← liftIO (rt.control.installStop stop)
              if !parked then
                serverLoopRun rt connections nextId
              else
                let controls : LeanIn.Net.Udp.RecvFromControls :=
                  { maxSize := 65536, deadline := none, stop := some stop }
                let result ← captureNet (rt.endpoint.recvFromWith? rt.clock controls)
                liftIO (rt.control.clearStop)
                match result with
                | .ok received =>
                    let observeNow ← liftIO rt.clock.now
                    let (connections, nextId) ←
                      handleServerDatagram rt connections nextId received observeNow
                    serverLoopRun rt connections nextId
                | .error .deadline => serverLoopRun rt connections nextId
                | .error .cancelled => serverLoopRun rt connections nextId
                | .error .closed => throw (.transport .closed)
                | .error error => throw (.transport error)

private partial def serverLoopWithCatch (rt : ServerLoopRuntime) :
    LeanIn.Task.EAsync DriverError Unit := do
  try
    serverLoopRun rt [] 0
  catch error =>
    failServerLoop rt (error : DriverError)

/-! ## Entry points and handle operations -/

def startClientCarrierWithOptions (config : ClientConfig) (options : SessionOptions) :
    LeanIn.Task.EAsync DriverError ConnectionHandle := do
  let (control, address) ← ClientControl.start config options
  pure (ConnectionHandle.ofImpl { backend := .client control, address := address })

def startClientCarrier (config : ClientConfig) :
    LeanIn.Task.EAsync DriverError ConnectionHandle :=
  startClientCarrierWithOptions config {}

private def validateServerTemplate (config : Quic.Connection.Engine.Config) :
    Except DriverError Unit :=
  if config.initialDcid.length > 20 || config.localInitialScid.length > 20
      || config.originalDcid.length > 20
      || (match config.retrySourceCid with | some cid => cid.length > 20 | none => false) then
    .error (.engine .invalidConfiguration)
  else if config.maxDatagramSize < 1200 then
    .error (.engine .invalidConfiguration)
  else if (Quic.forbiddenValueError config.localTransportParameters).isSome then
    .error (.engine .invalidConfiguration)
  else
    match Quic.encodeTransportParameters config.localTransportParameters with
    | .error error =>
        .error (.engine (.transportParameter (.structurallyInvalid error)))
    | .ok _ => .ok ()

def startServerCarrier (config : ServerConfig) :
    LeanIn.Task.EAsync DriverError ServerHandle := do
  if config.engineConfig.role != .server then
    throw (.invalidConfiguration "server engine config role must be .server")
  match validateServerTemplate config.engineConfig with
  | .error error => throw error
  | .ok () => pure ()
  let lane? ← OwnerLane.ofCurrent?
  let ownerLane ← match lane? with
    | some lane => pure lane
    | none => throw .wrongLane
  let endpoint ←
    match ← captureNet (LeanIn.Net.Udp.PinnedClient.«open» config.bindAddr) with
    | .ok client => pure (LeaninQuic.Endpoint.pinnedClient client)
    | .error error => throw (.transport error)
  let address ←
    try
      liftIOEndpoint endpoint.localAddr
    catch error =>
      let _ ← captureNet endpoint.close
      throw (error : DriverError)
  let control ← liftIO (ServerControl.new ownerLane)
  let bridges ← liftIO (IO.mkRef ([] : List (Nat × Bridge.Context)))
  let rt : ServerLoopRuntime :=
    { crypto := config.crypto
      clock := config.clock
      endpoint := endpoint
      control := control
      engineConfig := config.engineConfig
      credentials := config.credentials
      mintConnectionId := config.mintConnectionId
      bridges := bridges }
  let server := ServerHandle.ofImpl { control := control, address := address }
  let _ ← LeanIn.Task.MonadAsync.spawn (serverLoopWithCatch rt)
  pure server

namespace ConnectionHandle

/-- The bound local address of this connection's endpoint. -/
def localAddr (handle : ConnectionHandle) : IO Std.Net.SocketAddress :=
  pure (toImpl handle).address

/-- The owner lane this connection's session runs on. -/
def ownerLane (handle : ConnectionHandle) : IO OwnerLane :=
  match (toImpl handle).backend with
  | .client control => ClientControl.ownerLane control
  | .server control _ => pure control.ownerLane

/-- Read the owner-lane-published snapshot of this connection's protocol status and driver
counters. Safe to call from any lane or an unpinned task without a control-queue round trip;
the synchronous `IO` signature is preserved. -/
def observation (handle : ConnectionHandle) : IO ConnectionObservation :=
  match (toImpl handle).backend with
  | .client control => ClientControl.observation control
  | .server control connId =>
      control.state.atomically do
        let state ← get
        match state.connections.find? (fun (id, _) => id == connId) with
        | some (_, entry) => pure entry.observation
        | none => pure {}

/-- Read the owner-lane-published turn and carrier counter snapshot for this connection. Safe
to call from any lane or an unpinned task without a control-queue round trip; the synchronous
`IO` signature is preserved. -/
def turnObservation (handle : ConnectionHandle) : IO TurnObservation :=
  match (toImpl handle).backend with
  | .client control => ClientControl.turnObservation control
  | .server _ _ => pure {}

/-- Run one deterministic owner-lane turn over explicit `now` and `events` with no clock read,
UDP operation, or timer arm. Only client connection handles support this seam. -/
def step (handle : ConnectionHandle) (now : Quic.Time) (events : List TurnEvent) :
    LeanIn.Task.EAsync DriverError StepOutput := do
  match (toImpl handle).backend with
  | .client control => ClientControl.step control now events
  | .server _ _ =>
      throw (.invalidConfiguration
        "ConnectionHandle.step is only supported for client connection handles")

/-- Wait until the connection's handshake completes and its engine status becomes established.
Fails with the loop's typed error if the driver stops or a TLS refusal occurs before
establishment. -/
def waitEstablished (handle : ConnectionHandle) :
    LeanIn.Task.EAsync DriverError Unit := do
  match (toImpl handle).backend with
  | .client control => ClientControl.waitEstablished control
  | .server control connId =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
      let push ← sharedPushE
      liftIO (control.enqueue (.waitEstablished connId reply) push)
      awaitResult reply

/-- Request a transport connection close with error code `code` and `reason`, mapping to the
engine `close` event. The engine sends its CONNECTION_CLOSE frame when a usable packet space
exists, records local close information, enters the closing state, and starts the closing drain
timer; the returned result is `.ok ()` once the close frame has been emitted or withheld. Use
`waitClosed` to await the terminal closed state. -/
def close (handle : ConnectionHandle) (code : Nat) (reason : Quic.Bytes := []) :
    LeanIn.Task.EAsync DriverError Unit := do
  match (toImpl handle).backend with
  | .client control => ClientControl.close control code reason
  | .server control connId =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
      let push ← sharedPushE
      liftIO (control.enqueue (.closeConnection connId false code reason reply) push)
      awaitResult reply

/-- Request an application connection close with application error code `code` and `reason`,
mapping to the engine `closeApplication` event. The engine requires usable 1-RTT send keys to
send the application CONNECTION_CLOSE frame, records local close information, enters closing,
and starts the closing drain timer; a refused request leaves the connection unchanged. -/
def closeApplication (handle : ConnectionHandle) (code : Nat)
    (reason : Quic.Bytes := []) :
    LeanIn.Task.EAsync DriverError Unit := do
  match (toImpl handle).backend with
  | .client control => ClientControl.closeApplication control code reason
  | .server control connId =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
      let push ← sharedPushE
      liftIO (control.enqueue (.closeConnection connId true code reason reply) push)
      awaitResult reply

/-- Wait until this connection's engine status reaches the terminal closed state: after a local
close's closing drain deadline expires, or immediately after a peer close frame or idle timeout
closes the connection. Fails with the loop's typed error if the driver stops first. -/
def waitClosed (handle : ConnectionHandle) : LeanIn.Task.EAsync DriverError Unit := do
  match (toImpl handle).backend with
  | .client control => ClientControl.waitClosed control
  | .server control connId =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
      let push ← sharedPushE
      liftIO (control.enqueue (.waitClosed connId reply) push)
      awaitResult reply

/-- Stop the driver loop and close its endpoint, waiting for the loop to finish. On a client
connection, concurrent and repeated shutdown callers share one owner-lane teardown (endpoint
close, native TLS session free, waiter failure, and wake retirement) exactly once, wait for it
to complete before settling, and observe its outcome: `.ok ()` on success, or the typed failure
preserved when endpoint close or loop failure fails teardown; no caller returns `.ok ()` before
teardown completes. On a server-accepted connection it removes that connection from the server
loop without closing the shared endpoint. Pending client waiters fail with `handleClosed`. -/
def shutdown (handle : ConnectionHandle) : LeanIn.Task.EAsync DriverError Unit := do
  match (toImpl handle).backend with
  | .client control => ClientControl.shutdown control
  | .server control connId =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
      let push ← sharedPushE
      liftIO (control.enqueue (.stopConnection connId reply) push)
      awaitResult reply

private def makeStreamHandle (backend : ConnBackend) (sid : Quic.StreamId) :
    LeanIn.Task.EAsync DriverError StreamHandle := do
  match backend with
  | .client control =>
      let streamLocal ← liftIO (ClientControl.registerStreamLocal control sid)
      pure (StreamHandle.ofImpl
        { backend := .client control streamLocal, id := sid })
  | .server control connId =>
      match ← liftIO (control.registerStreamLocal connId sid) with
      | some streamLocal =>
          pure (StreamHandle.ofImpl
            { backend := .server control connId streamLocal, id := sid })
      | none => throw .handleClosed

/-- Open a locally initiated stream of `kind` on this connection. Returns an opaque stream
handle once the engine accepts the stream open; an engine refusal (such as exhausted peer
`MAX_STREAMS` credit) is returned as a typed `DriverError.engine`. -/
def openStream (handle : ConnectionHandle) (kind : Quic.StreamType) :
    LeanIn.Task.EAsync DriverError StreamHandle := do
  let impl := toImpl handle
  let sid ← match impl.backend with
    | .client control => ClientControl.openStream control kind
    | .server control connId =>
        let reply ← liftIO
          (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Quic.StreamId)))
        let push ← sharedPushE
        liftIO (control.enqueue (.openStream connId kind reply) push)
        awaitResult reply
  makeStreamHandle impl.backend sid

/-- Accept the next peer-initiated stream on this connection. Waits until the peer opens a
stream; returns an opaque stream handle for the accepted stream. -/
def acceptStream (handle : ConnectionHandle) :
    LeanIn.Task.EAsync DriverError StreamHandle := do
  let impl := toImpl handle
  let sid ← match impl.backend with
    | .client control => ClientControl.acceptStream control
    | .server control connId =>
        let reply ← liftIO
          (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Quic.StreamId)))
        let push ← sharedPushE
        liftIO (control.enqueue (.acceptStream connId reply) push)
        awaitResult reply
  makeStreamHandle impl.backend sid

end ConnectionHandle

namespace StreamHandle

/-- The stream's identifier. -/
def streamId (handle : StreamHandle) : Quic.StreamId :=
  (toImpl handle).id

/-- The stream's direction class (bidirectional or unidirectional). -/
def kind (handle : StreamHandle) : Quic.StreamType :=
  Quic.StreamId.kind (streamId handle)

/-- Whether this local stream handle has been closed. -/
def closed (handle : StreamHandle) : IO Bool :=
  match (toImpl handle).backend with
  | .client control streamLocal => ClientControl.streamClosed control streamLocal
  | .server _ _ streamLocal => streamLocal.isClosed

/-- Buffer bytes for later submission on this stream. Nothing is sent to the engine or the
network until `flush`; the buffer is local to the handle. Refuses a locally closed handle, an
owning connection that closed, or a peer reset/stop notification with its typed error code. -/
def write (handle : StreamHandle) (bytes : Quic.Bytes) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl handle
  match impl.backend with
  | .client control streamLocal => ClientControl.writeStream control streamLocal bytes
  | .server _ _ streamLocal =>
      match ← liftIO (streamLocal.write bytes) with
      | .ok () => pure ()
      | .error error => throw error

/-- Submit the buffered bytes with an engine `writeStream` (`fin = false`) event and clear the
submitted prefix only when the engine accepts it. The owner-lane loop takes the buffer snapshot
when it processes the queued command, so overlapping flushes serialize and the bytes are
submitted once; an empty buffer is a successful no-op, and a refused submission leaves the
buffer intact so the caller may retry. Refuses a locally closed handle, a closed connection,
or a peer reset/stop notification with its typed error code. -/
def flush (handle : StreamHandle) : LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl handle
  match impl.backend with
  | .client control streamLocal => ClientControl.flushStream control impl.id streamLocal
  | .server control connId streamLocal =>
      match ← liftIO streamLocal.precheck with
      | .error error => throw error
      | .ok () =>
          let reply ← liftIO
            (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
          let push ← sharedPushE
          liftIO (control.enqueue (.flushStream connId impl.id reply) push)
          awaitResult reply

/-- Finish this stream's sending half. The owner-lane loop snapshots the current local buffer
when it processes the queued command: a non-empty buffer is submitted with FIN in one engine
`writeStream` event and its prefix cleared only when the engine accepts it, while an empty
buffer submits the engine `finishStream` event. Refuses a locally closed handle, a closed
connection, or a peer reset/stop notification with its typed error code. A refused submission
leaves the buffer intact so the caller may retry. -/
def finish (handle : StreamHandle) : LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl handle
  match impl.backend with
  | .client control streamLocal => ClientControl.finishStream control impl.id streamLocal
  | .server control connId streamLocal =>
      match ← liftIO streamLocal.precheck with
      | .error error => throw error
      | .ok () =>
          let reply ← liftIO
            (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
          let push ← sharedPushE
          liftIO (control.enqueue (.finishStream connId impl.id reply) push)
          awaitResult reply

/-- Reset this stream's sending half with application error code `code`, mapping to the engine
`resetStream` event. A locally closed handle or peer reset/stop notification refuses before the
engine; an unrepresentable application error code is refused with the engine's codec refusal.
Engine refusals, including a repeated reset, are preserved. On an accepted reset any locally
buffered unsent bytes are discarded; a refused reset leaves them intact. -/
def reset (handle : StreamHandle) (code : Nat) : LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl handle
  match impl.backend with
  | .client control streamLocal =>
      ClientControl.resetStream control impl.id streamLocal code
  | .server control connId streamLocal =>
      match ← liftIO streamLocal.precheck with
      | .error error => throw error
      | .ok () =>
          let reply ← liftIO
            (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
          let push ← sharedPushE
          liftIO (control.enqueue (.resetStream connId impl.id code reply) push)
          awaitResult reply

/-- Ask the peer to stop sending on this stream by sending `stopSending` with application
error code `code`, mapping to the engine `stopSending` event. Refuses a locally closed handle,
a peer reset/stop notification, an unrepresentable application error code (engine codec
refusal), or an engine stream refusal. Local buffered bytes are unaffected. -/
def stopSending (handle : StreamHandle) (code : Nat) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl handle
  match impl.backend with
  | .client control streamLocal =>
      ClientControl.stopSending control impl.id streamLocal code
  | .server control connId streamLocal =>
      match ← liftIO streamLocal.precheck with
      | .error error => throw error
      | .ok () =>
          let reply ← liftIO
            (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
          let push ← sharedPushE
          liftIO (control.enqueue (.stopSending connId impl.id code reply) push)
          awaitResult reply

/-- Read up to `maxBytes` contiguous bytes from this stream. Waits while no data, FIN, reset, or
stop-sending outcome is available; a zero-byte bound returns the current engine read result
immediately. A peer RESET_STREAM or STOP_SENDING action is delivered as `ReadResult.reset` or
`ReadResult.stopped` with its application error code. Consumed bytes advance the engine's
receive credit frames. -/
def read (handle : StreamHandle) (maxBytes : Nat) :
    LeanIn.Task.EAsync DriverError ReadResult := do
  let impl := toImpl handle
  match impl.backend with
  | .client control streamLocal =>
      ClientControl.readStream control impl.id streamLocal maxBytes
  | .server control connId streamLocal =>
      match ← liftIO streamLocal.readPrecheck with
      | .error error => throw error
      | .ok (some result) => pure result
      | .ok none =>
          let reply ← liftIO
            (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError ReadResult)))
          let push ← sharedPushE
          liftIO (control.enqueue (.readStream connId impl.id maxBytes reply) push)
          let result ← awaitResult reply
          match result with
          | .data _ true => liftIO streamLocal.markFinDelivered
          | _ => pure ()
          pure result

/-- Release this local handle idempotently. No FIN, RESET_STREAM, or STOP_SENDING frame is
sent and the engine's stream state is untouched; later operations on the handle refuse with
`DriverError.handleClosed`. -/
def close (handle : StreamHandle) : LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl handle
  match impl.backend with
  | .client control streamLocal => liftIO (ClientControl.closeStream control streamLocal)
  | .server _ _ streamLocal =>
      let _ ← liftIO streamLocal.close
      pure ()

end StreamHandle

namespace ServerHandle

/-- The bound local address of this server's endpoint. -/
def localAddr (handle : ServerHandle) : IO Std.Net.SocketAddress :=
  pure (toImpl handle).address

/-- Wait for the next server connection created by an accepted version-1 Initial, returning its
opaque connection handle. Fails with `handleClosed` if the server stops first. -/
def acceptConnection (handle : ServerHandle) :
    LeanIn.Task.EAsync DriverError ConnectionHandle := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Nat)))
  let push ← sharedPushE
  let impl := toImpl handle
  liftIO (impl.control.enqueue (.accept reply) push)
  let connId ← awaitResult reply
  pure (ConnectionHandle.ofImpl
    { backend := .server impl.control connId, address := impl.address })

/-- Stop the server loop and close its endpoint, waiting for the loop to finish. Pending accepts
and connection waiters fail with `handleClosed`; a second call fails with `handleClosed`. -/
def close (handle : ServerHandle) : LeanIn.Task.EAsync DriverError Unit := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
  let push ← sharedPushE
  let impl := toImpl handle
  liftIO (impl.control.enqueue (.close reply) push)
  awaitResult reply

end ServerHandle

end QuicDriver
