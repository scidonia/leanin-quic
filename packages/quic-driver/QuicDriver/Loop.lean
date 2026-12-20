import QuicDriver.Types
import QuicDriver.Bridge
import LeaninQuic.Endpoint
import LeaninQuic.Demux
import LeaninQuic.Driver
import LeanIn
import LeanIn.Net.Udp

/-!
# Owner-lane connection driver loop and opaque handles

The loop runs on the same LeanIn owner lane that opened the endpoint. Each iteration drains queued
handle commands, advances a due engine deadline, or parks one controlled receive on the endpoint
with the earliest connection deadline rounded up to a millisecond offset and a fresh stop handle.
A command enqueued while the receive is parked cancels that stop handle, waking the owner-lane
receive as `.cancelled`; the loop then drains commands without losing the wakeup. Datagram sends
and endpoint closes happen only from this owner-lane loop.

The client loop drives one connection over one endpoint; the server loop drives one endpoint with
a table of connections routed by destination connection ID through `LeaninQuic.Demux`. Each
connection's native TLS session is managed by its `Bridge.Context` and freed exactly once when the
connection reaches the closed state or the loop tears it down.

`ConnectionHandle`, `ServerHandle`, and `StreamHandle` are opaque: their private implementations
wrap the shared command and observation state, the bound local address, and one stream's local
buffer and lifecycle flags, with no public fields, constructor, or eliminator.
-/

namespace QuicDriver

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
  LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.resumeShared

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

private def newStopTask : IO (LeanIn.Task.Task Unit) := do
  let cell ← LeanIn.Task.Join.new
  let token ← LeanIn.Task.Cancel.new
  pure (LeanIn.Task.Task.mk cell token)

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

private structure StreamLocalState where
  /-- Bytes written locally and not yet accepted by a flush submission. -/
  buffer : Quic.Bytes := []
  /-- Whether this handle can no longer be used (local close, shutdown, or connection close). -/
  closed : Bool := false
  /-- Whether this handle was released locally, or its driver loop shut down. -/
  localClosed : Bool := false
  /-- Whether the owning connection closed by protocol close, peer close, or idle timeout. -/
  connectionClosed : Bool := false
  /-- Application error code from a peer RESET_STREAM action, when received. -/
  peerReset : Option Nat := none
  /-- Application error code from a peer STOP_SENDING action, when received. -/
  peerStopped : Option Nat := none
  /-- Whether this handle has already delivered the peer's FIN to its caller. -/
  finDelivered : Bool := false

/-- Mutable local state shared by one stream handle and the owner-lane loop. -/
private structure StreamLocal where
  state : Std.Mutex StreamLocalState

namespace StreamLocal

private def new : IO StreamLocal := do
  pure { state := ← Std.Mutex.new ({} : StreamLocalState) }

private def checkOpen (st : StreamLocalState) : Except DriverError Unit :=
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

private def write (streamLocal : StreamLocal) (bytes : Quic.Bytes) :
    IO (Except DriverError Unit) :=
  streamLocal.state.atomically do
    let st ← get
    match checkOpen st with
    | .error error => pure (.error error)
    | .ok () =>
        set { st with buffer := st.buffer ++ bytes }
        pure (.ok ())

private def flushSnapshot (streamLocal : StreamLocal) :
    IO (Except DriverError (Option Quic.Bytes)) :=
  streamLocal.state.atomically do
    let st ← get
    match checkOpen st with
    | .error error => pure (.error error)
    | .ok () =>
        if st.buffer.isEmpty then pure (.ok none)
        else pure (.ok (some st.buffer))

private def clearFlush (streamLocal : StreamLocal) (data : Quic.Bytes) : IO Unit :=
  streamLocal.state.atomically do
    let st ← get
    if st.buffer.length >= data.length && st.buffer.take data.length == data then
      set { st with buffer := st.buffer.drop data.length }
    else
      pure ()

private def clearBuffer (streamLocal : StreamLocal) : IO Unit :=
  streamLocal.state.atomically do
    modify fun st => { st with buffer := [] }

private def precheck (streamLocal : StreamLocal) : IO (Except DriverError Unit) :=
  streamLocal.state.atomically do
    pure (checkOpen (← get))

private def close (streamLocal : StreamLocal) : IO Unit :=
  streamLocal.state.atomically do
    modify fun st => { st with closed := true, localClosed := true }

private def markClosed (streamLocal : StreamLocal) : IO Unit :=
  streamLocal.state.atomically do
    modify fun st => { st with closed := true, localClosed := true }

private def markConnectionClosed (streamLocal : StreamLocal) : IO Unit :=
  streamLocal.state.atomically do
    modify fun st => { st with closed := true, connectionClosed := true }

private def markReset (streamLocal : StreamLocal) (code : Nat) : IO Unit :=
  streamLocal.state.atomically do
    modify fun st => { st with peerReset := some code }

private def markStopped (streamLocal : StreamLocal) (code : Nat) : IO Unit :=
  streamLocal.state.atomically do
    modify fun st => { st with peerStopped := some code }

private def markFinDelivered (streamLocal : StreamLocal) : IO Unit :=
  streamLocal.state.atomically do
    modify fun st => { st with finDelivered := true }

private def isClosed (streamLocal : StreamLocal) : IO Bool :=
  streamLocal.state.atomically do
    pure (← get).closed

private def readPrecheck (streamLocal : StreamLocal) :
    IO (Except DriverError (Option ReadResult)) :=
  streamLocal.state.atomically do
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

end StreamLocal

private structure PendingStreamRead where
  id : Nat
  sid : Quic.StreamId
  maxBytes : Nat
  reply : LeanIn.Task.Join (Except DriverError ReadResult)

/-- Per-connection stream bookkeeping held by the owner-lane loop: local handle states,
pending stream accept/read waiters, and received peer reset/stop notifications. -/
private structure StreamSideState where
  nextReadId : Nat := 0
  locals : List (Quic.StreamId × StreamLocal) := []
  pendingReads : List PendingStreamRead := []
  pendingAccepts : List (LeanIn.Task.Join (Except DriverError Quic.StreamId)) := []
  resets : List (Quic.StreamId × Nat) := []
  stops : List (Quic.StreamId × Nat) := []

namespace StreamSideState

private def findLocal? (streams : StreamSideState) (sid : Quic.StreamId) :
    Option StreamLocal :=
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

/-- Waiter groups failed together when a connection or loop stops. -/
private structure WaiterGroups where
  unitJoins : List (LeanIn.Task.Join (Except DriverError Unit)) := []
  connectionJoins : List (LeanIn.Task.Join (Except DriverError Nat)) := []
  streamJoins : List (LeanIn.Task.Join (Except DriverError Quic.StreamId)) := []
  readJoins : List (LeanIn.Task.Join (Except DriverError ReadResult)) := []
  locals : List StreamLocal := []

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

private partial def processActionsAux (endpoint : LeaninQuic.Endpoint)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters)
    (closed? : Option Quic.Connection.Engine.CloseInfo) (signals : StreamSignals)
    (actions : List Quic.Connection.Engine.Action) :
    LeanIn.Task.EAsync DriverError ProcessedActions := do
  match actions with
  | [] => pure { counters := counters, closed? := closed?, signals := signals }
  | action :: rest =>
      match action with
      | .sendDatagram bytes =>
          match driver.peerAddr with
          | none =>
              throw (.endpoint "connection has no peer address for sendDatagram")
          | some target =>
              let payload := ByteArray.mk bytes.toArray
              match ← captureNet (endpoint.sendTo payload target) with
              | .ok () =>
                  processActionsAux endpoint driver
                    { counters with
                        datagramsSent := counters.datagramsSent + 1
                        bytesSent := counters.bytesSent + bytes.length }
                    closed? signals rest
              | .error error => throw (.transport error)
      | .connectionClosed info =>
          processActionsAux endpoint driver counters (some info) signals rest
      | .armTimer _ =>
          processActionsAux endpoint driver counters closed? signals rest
      | .streamAccepted sid =>
          processActionsAux endpoint driver counters closed?
            { signals with accepted := signals.accepted ++ [sid] } rest
      | .streamData sid data fin =>
          processActionsAux endpoint driver counters closed?
            { signals with datas := signals.datas ++ [(sid, data, fin)] } rest
      | .streamReset sid code =>
          processActionsAux endpoint driver counters closed?
            { signals with resets := signals.resets ++ [(sid, code.value)] } rest
      | .streamStopped sid code =>
          processActionsAux endpoint driver counters closed?
            { signals with stops := signals.stops ++ [(sid, code.value)] } rest

private def processActions (endpoint : LeaninQuic.Endpoint)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters)
    (actions : List Quic.Connection.Engine.Action) :
    LeanIn.Task.EAsync DriverError ProcessedActions :=
  processActionsAux endpoint driver counters none {} actions

/-! ## Client control state -/

private inductive Command where
  | waitEstablished (reply : LeanIn.Task.Join (Except DriverError Unit))
  | waitClosed (reply : LeanIn.Task.Join (Except DriverError Unit))
  | closeConnection (application : Bool) (code : Nat) (reason : Quic.Bytes)
      (reply : LeanIn.Task.Join (Except DriverError Unit))
  | shutdown (reply : LeanIn.Task.Join (Except DriverError Unit))
  | openStream (kind : Quic.StreamType)
      (reply : LeanIn.Task.Join (Except DriverError Quic.StreamId))
  | acceptStream (reply : LeanIn.Task.Join (Except DriverError Quic.StreamId))
  | flushStream (sid : Quic.StreamId)
      (reply : LeanIn.Task.Join (Except DriverError Unit))
  | finishStream (sid : Quic.StreamId)
      (reply : LeanIn.Task.Join (Except DriverError Unit))
  | resetStream (sid : Quic.StreamId) (code : Nat)
      (reply : LeanIn.Task.Join (Except DriverError Unit))
  | stopSending (sid : Quic.StreamId) (code : Nat)
      (reply : LeanIn.Task.Join (Except DriverError Unit))
  | readStream (sid : Quic.StreamId) (maxBytes : Nat)
      (reply : LeanIn.Task.Join (Except DriverError ReadResult))

private structure ControlState where
  commands : List Command := []
  stop? : Option (LeanIn.Task.Task Unit) := none
  observation : ConnectionObservation := {}
  establishedWaiters : List (LeanIn.Task.Join (Except DriverError Unit)) := []
  closedWaiters : List (LeanIn.Task.Join (Except DriverError Unit)) := []
  stopped : Bool := false
  failure : Option DriverError := none
  streams : StreamSideState := {}

private structure Control where
  state : Std.Mutex ControlState

private def Control.new : IO Control := do
  let state ← Std.Mutex.new ({} : ControlState)
  pure { state := state }

private inductive EnqueueOutcome where
  | queued (stop? : Option (LeanIn.Task.Task Unit))
  | stopped (error : DriverError)

private def resolveCommandError (push : LeanIn.Task.Item → BaseIO Unit)
    (command : Command) (error : DriverError) : IO Unit :=
  match command with
  | .waitEstablished reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .waitClosed reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .closeConnection _ _ _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .shutdown reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .openStream _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .acceptStream reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .flushStream _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .finishStream _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .resetStream _ _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .stopSending _ _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .readStream _ _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)

private def resolveCommandsError (push : LeanIn.Task.Item → BaseIO Unit)
    (commands : List Command) (error : DriverError) : IO Unit := do
  for command in commands do
    resolveCommandError push command error

private def Control.enqueue (control : Control) (command : Command)
    (push : LeanIn.Task.Item → BaseIO Unit) : IO Unit := do
  let outcome : EnqueueOutcome ← control.state.atomically do
    let state ← get
    if state.stopped then
      pure (.stopped (state.failure.getD .handleClosed))
    else
      let stop? := state.stop?
      set { state with commands := state.commands ++ [command], stop? := none }
      pure (.queued stop?)
  match outcome with
  | .stopped error => resolveCommandError push command error
  | .queued stop? =>
      match stop? with
      | some stop => LeanIn.Task.Task.cancel stop push ()
      | none => pure ()

private def Control.takeCommands (control : Control) : IO (List Command) :=
  control.state.atomically do
    let state ← get
    set { state with commands := [] }
    pure state.commands

private def Control.installStop (control : Control) (stop : LeanIn.Task.Task Unit) : IO Bool :=
  control.state.atomically do
    let state ← get
    if state.stopped || !state.commands.isEmpty then pure false
    else
      set { state with stop? := some stop }
      pure true

private def Control.clearStop (control : Control) : IO Unit :=
  control.state.atomically do
    modify fun state => { state with stop? := none }

private def Control.setObservation (control : Control)
    (observation : ConnectionObservation) : IO Unit :=
  control.state.atomically do
    modify fun state => { state with observation := observation }

private def Control.publishObservation (control : Control)
    (observation : ConnectionObservation) :
    IO (List (LeanIn.Task.Join (Except DriverError Unit))) :=
  control.state.atomically do
    let state ← get
    let established := observation.status == .established
    let waiters := if established then state.establishedWaiters else []
    set { state with
          observation := observation
          establishedWaiters :=
            if established then [] else state.establishedWaiters }
    pure waiters

private inductive WaiterOutcome where
  | resolved (result : Except DriverError Unit)
  | parked

private def Control.registerEstablished (control : Control)
    (reply : LeanIn.Task.Join (Except DriverError Unit)) : IO WaiterOutcome :=
  control.state.atomically do
    let state ← get
    if state.observation.status == .established then
      pure (.resolved (.ok ()))
    else if state.stopped then
      pure (.resolved (.error .handleClosed))
    else if state.observation.status == .closing ||
        state.observation.status == .closed then
      pure (.resolved (.error (.engine .connectionClosed)))
    else
      set { state with establishedWaiters := reply :: state.establishedWaiters }
      pure .parked

private def Control.registerClosed (control : Control)
    (reply : LeanIn.Task.Join (Except DriverError Unit)) : IO WaiterOutcome :=
  control.state.atomically do
    let state ← get
    if state.observation.status == .closed then
      pure (.resolved (.ok ()))
    else if state.stopped then
      pure (.resolved (.error .handleClosed))
    else
      set { state with closedWaiters := reply :: state.closedWaiters }
      pure .parked

private def Control.takeClosedWaiters (control : Control) :
    IO (List (LeanIn.Task.Join (Except DriverError Unit))) :=
  control.state.atomically do
    let state ← get
    let waiters := state.closedWaiters
    set { state with closedWaiters := [] }
    pure waiters

/-- Take every parked protocol-level waiter on a connection that reached a terminal protocol
state: established waiters, pending stream accepts, pending stream reads, and the stream handle
locals that must observe the connection close. The pending lists are cleared. -/
private def Control.failConnectionWaiters (control : Control) : IO WaiterGroups :=
  control.state.atomically do
    let state ← get
    let streams := state.streams
    let groups : WaiterGroups :=
      { unitJoins := state.establishedWaiters
        streamJoins := streams.pendingAccepts
        readJoins := streams.pendingReads.map (fun entry => entry.reply)
        locals := streams.locals.map Prod.snd }
    set { state with
          establishedWaiters := []
          streams := { streams with pendingAccepts := [], pendingReads := [] } }
    pure groups

private def Control.failAll (control : Control) (error : DriverError) :
    IO WaiterGroups :=
  control.state.atomically do
    let state ← get
    let mut groups : WaiterGroups := {}
    groups := { groups with unitJoins := state.establishedWaiters ++ state.closedWaiters }
    for command in state.commands do
      match command with
      | .waitEstablished reply =>
          groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .waitClosed reply =>
          groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .closeConnection _ _ _ reply =>
          groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .shutdown reply =>
          groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .openStream _ reply =>
          groups := { groups with streamJoins := groups.streamJoins ++ [reply] }
      | .acceptStream reply =>
          groups := { groups with streamJoins := groups.streamJoins ++ [reply] }
      | .flushStream _ reply =>
          groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .finishStream _ reply =>
          groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .resetStream _ _ reply =>
          groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .stopSending _ _ reply =>
          groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .readStream _ _ reply =>
          groups := { groups with readJoins := groups.readJoins ++ [reply] }
    groups := { groups with
      streamJoins := groups.streamJoins ++ state.streams.pendingAccepts
      readJoins := groups.readJoins ++
        state.streams.pendingReads.map (fun entry => entry.reply)
      locals := state.streams.locals.map Prod.snd }
    set { state with
          stopped := true
          failure := some error
          commands := []
          stop? := none
          establishedWaiters := []
          closedWaiters := []
          streams := {} }
    pure groups

private def Control.registerStreamLocal (control : Control) (sid : Quic.StreamId) :
    IO StreamLocal := do
  let streamLocal ← StreamLocal.new
  let (codes, stopped, connectionClosed) ← control.state.atomically do
    let state ← get
    let streams := state.streams
    set { state with
          streams := { streams with locals := streams.locals ++ [(sid, streamLocal)] } }
    pure (streams.terminal? sid, state.stopped,
      state.observation.status == .closing || state.observation.status == .closed)
  if stopped then
    streamLocal.markClosed
  else if connectionClosed then
    streamLocal.markConnectionClosed
  else
    match codes with
    | some (.reset code) => streamLocal.markReset code
    | some (.stopped code) => streamLocal.markStopped code
    | _ => pure ()
  pure streamLocal

private def Control.streamTerminal (control : Control) (sid : Quic.StreamId) :
    IO (Option ReadResult) :=
  control.state.atomically do
    let state ← get
    pure (state.streams.terminal? sid)

private def Control.streamLocal? (control : Control) (sid : Quic.StreamId) :
    IO (Option StreamLocal) :=
  control.state.atomically do
    let state ← get
    pure (state.streams.findLocal? sid)

private def Control.recordReset (control : Control) (sid : Quic.StreamId) (code : Nat) :
    IO (Option StreamLocal × List (LeanIn.Task.Join (Except DriverError ReadResult))) :=
  control.state.atomically do
    let state ← get
    let streams := state.streams
    let reads := streams.pendingReads.filter (fun entry => entry.sid == sid)
    let remaining := streams.pendingReads.filter (fun entry => entry.sid != sid)
    set { state with
      streams := { streams with
        pendingReads := remaining
        resets := StreamSideState.appendCode streams.resets sid code } }
    pure (streams.findLocal? sid, reads.map (fun entry => entry.reply))

private def Control.recordStop (control : Control) (sid : Quic.StreamId) (code : Nat) :
    IO (Option StreamLocal × List (LeanIn.Task.Join (Except DriverError ReadResult))) :=
  control.state.atomically do
    let state ← get
    let streams := state.streams
    let reads := streams.pendingReads.filter (fun entry => entry.sid == sid)
    let remaining := streams.pendingReads.filter (fun entry => entry.sid != sid)
    set { state with
      streams := { streams with
        pendingReads := remaining
        stops := StreamSideState.appendCode streams.stops sid code } }
    pure (streams.findLocal? sid, reads.map (fun entry => entry.reply))

private def Control.addPendingRead (control : Control) (sid : Quic.StreamId)
    (maxBytes : Nat)
    (reply : LeanIn.Task.Join (Except DriverError ReadResult)) : IO Unit :=
  control.state.atomically do
    let state ← get
    let streams := state.streams
    let id := streams.nextReadId
    set { state with
          streams := { streams with
            nextReadId := id + 1
            pendingReads := streams.pendingReads ++
              [({ id := id, sid := sid, maxBytes := maxBytes, reply := reply } :
                PendingStreamRead)] } }

private def Control.pendingReadsSnapshot (control : Control) :
    IO (List PendingStreamRead) :=
  control.state.atomically do
    pure (← get).streams.pendingReads

private def Control.removePendingReads (control : Control) (ids : List Nat) : IO Unit :=
  control.state.atomically do
    let state ← get
    let streams := state.streams
    set { state with
          streams := { streams with
            pendingReads :=
              streams.pendingReads.filter (fun entry => !ids.contains entry.id) } }

private def Control.addPendingAccept (control : Control)
    (reply : LeanIn.Task.Join (Except DriverError Quic.StreamId)) : IO Unit :=
  control.state.atomically do
    let state ← get
    let streams := state.streams
    set { state with
          streams := { streams with
            pendingAccepts := streams.pendingAccepts ++ [reply] } }

private def Control.pendingAcceptHead? (control : Control) :
    IO (Option (LeanIn.Task.Join (Except DriverError Quic.StreamId))) :=
  control.state.atomically do
    let state ← get
    match state.streams.pendingAccepts with
    | [] => pure none
    | reply :: _ => pure (some reply)

private def Control.dropPendingAccept (control : Control) : IO Unit :=
  control.state.atomically do
    let state ← get
    let streams := state.streams
    set { state with
          streams := { streams with
            pendingAccepts := match streams.pendingAccepts with
              | [] => []
              | _ :: rest => rest } }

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
  state : Std.Mutex ServerControlState

private inductive ServerEnqueueOutcome where
  | queued (stop? : Option (LeanIn.Task.Task Unit))
  | stopped (error : DriverError)

private def ServerControl.new : IO ServerControl := do
  let state ← Std.Mutex.new ({} : ServerControlState)
  pure { state := state }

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
  locals : List StreamLocal := []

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
    (sid : Quic.StreamId) : IO (Option StreamLocal) := do
  let streamLocal ← StreamLocal.new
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
    (sid : Quic.StreamId) : IO (Option StreamLocal) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure none
    | some (_, entry) => pure (entry.streams.findLocal? sid)

private def ServerControl.recordReset (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) (code : Nat) :
    IO (Option StreamLocal × List (LeanIn.Task.Join (Except DriverError ReadResult))) :=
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
    IO (Option StreamLocal × List (LeanIn.Task.Join (Except DriverError ReadResult))) :=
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
  | client (control : Control)
  | server (control : ServerControl) (connId : Nat)

namespace StreamHandle

private structure Impl where
  backend : ConnBackend
  id : Quic.StreamId
  streamLocal : StreamLocal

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

/-! ## Client loop -/

private structure LoopRuntime where
  crypto : Quic.CryptoPrimitives
  clock : LeanIn.Runtime.Clock
  endpoint : LeaninQuic.Endpoint
  bridge : Bridge.Context
  control : Control

private def publishObservation (rt : LoopRuntime)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters) :
    LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO (rt.control.publishObservation (observationOf driver counters))
  liftIO (resolveAll push waiters (.ok ()))

private def failClientConnectionWaiters (rt : LoopRuntime) :
    LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  let groups ← liftIO rt.control.failConnectionWaiters
  for streamLocal in groups.locals do
    liftIO (streamLocal.markConnectionClosed)
  let error : DriverError := .engine .connectionClosed
  liftIO (resolveStreamGroups push groups error)

private def notifyClientClosed (rt : LoopRuntime) :
    LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO rt.control.takeClosedWaiters
  liftIO (resolveAll push waiters (.ok ()))

private def failLoop (rt : LoopRuntime) (error : DriverError) :
    LeanIn.Task.EAsync DriverError Unit := do
  let closeResult ← captureNet rt.endpoint.close
  let reported := loopFailureWithCloseResult error closeResult
  let push ← sharedPushE
  let groups ← liftIO (rt.control.failAll reported)
  for streamLocal in groups.locals do
    liftIO (streamLocal.markClosed)
  liftIO (Bridge.freeSession rt.bridge)
  liftIO (resolveAllGroups push groups reported)

private def applyClientSignals (rt : LoopRuntime) (signals : StreamSignals) :
    LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  for (sid, code) in signals.resets do
    let (found?, reads) ← liftIO (rt.control.recordReset sid code)
    match found? with
    | some streamLocal => liftIO (streamLocal.markReset code)
    | none => pure ()
    liftIO (resolveAllFor push reads (.ok (.reset code)))
  for (sid, code) in signals.stops do
    let (found?, reads) ← liftIO (rt.control.recordStop sid code)
    match found? with
    | some streamLocal => liftIO (streamLocal.markStopped code)
    | none => pure ()
    liftIO (resolveAllFor push reads (.ok (.stopped code)))

private def applyClientEffects (rt : LoopRuntime)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters)
    (actions : List Quic.Connection.Engine.Action) :
    LeanIn.Task.EAsync DriverError (Counters × StreamSignals) := do
  let processed ← processActions rt.endpoint driver counters actions
  applyClientSignals rt processed.signals
  publishObservation rt driver processed.counters
  if processed.closed?.isSome || driver.state.status == .closed then
    failClientConnectionWaiters rt
  if driver.state.status == .closed then
    liftIO (Bridge.freeSession rt.bridge)
    notifyClientClosed rt
  pure (processed.counters, processed.signals)

private partial def processCommands (rt : LoopRuntime)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters)
    (commands : List Command) :
    LeanIn.Task.EAsync DriverError (Option (LeaninQuic.DriverState Bridge.Trace × Counters)) := do
  match commands with
  | [] => pure (some (driver, counters))
  | command :: rest =>
      match command with
      | .waitEstablished reply =>
          let push ← sharedPushE
          match ← liftIO (rt.control.registerEstablished reply) with
          | .resolved result =>
              liftIO (LeanIn.Task.Join.resolveFirst reply push result)
              processCommands rt driver counters rest
          | .parked =>
              processCommands rt driver counters rest
      | .waitClosed reply =>
          let push ← sharedPushE
          match ← liftIO (rt.control.registerClosed reply) with
          | .resolved result =>
              liftIO (LeanIn.Task.Join.resolveFirst reply push result)
              processCommands rt driver counters rest
          | .parked =>
              processCommands rt driver counters rest
      | .closeConnection application code reason reply =>
          let now ← liftIO rt.clock.now
          let event : Quic.Connection.Engine.Event :=
            if application then .closeApplication code reason
            else .close code reason
          match ← liftIO (Bridge.step rt.bridge rt.crypto now driver.state event) with
          | .error error =>
              let push ← sharedPushE
              match error with
              | .engine _ =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                  processCommands rt driver counters rest
              | _ =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                  liftIO (resolveCommandsError push rest error)
                  throw error
          | .ok (state', actions) =>
              let driver' := driverOf state' driver.peerAddr actions
              let effectsResult ←
                try
                  let result ← applyClientEffects rt driver' counters actions
                  pure (.ok result : Except DriverError (Counters × StreamSignals))
                catch error =>
                  pure (.error (error : DriverError))
              match effectsResult with
              | .error error =>
                  let push ← sharedPushE
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                  liftIO (resolveCommandsError push rest error)
                  throw error
              | .ok (counters', _) =>
                  let push ← sharedPushE
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
                  processCommands rt driver' counters' rest
      | .shutdown reply =>
          let closeResult ← captureNet rt.endpoint.close
          let push ← sharedPushE
          let groups ← liftIO (rt.control.failAll .handleClosed)
          for streamLocal in groups.locals do
            liftIO (streamLocal.markClosed)
          liftIO (Bridge.freeSession rt.bridge)
          liftIO (resolveAllGroups push groups .handleClosed)
          let result : Except DriverError Unit :=
            match closeResult with
            | .ok () => .ok ()
            | .error error => .error (.transport error)
          liftIO (LeanIn.Task.Join.resolveFirst reply push result)
          pure none
      | .openStream kind reply =>
          let now ← liftIO rt.clock.now
          match ← liftIO (Bridge.step rt.bridge rt.crypto now driver.state (.openStream kind)) with
          | .error error =>
              let push ← sharedPushE
              let mapped :=
                match error with
                | .engine cause => mapEngineError cause
                | other => other
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error mapped))
              match error with
              | .engine _ => processCommands rt driver counters rest
              | _ =>
                  liftIO (resolveCommandsError push rest error)
                  throw error
          | .ok (state', actions) =>
              let driver' := driverOf state' driver.peerAddr actions
              let effectsResult ←
                try
                  let result ← applyClientEffects rt driver' counters actions
                  pure (.ok result : Except DriverError (Counters × StreamSignals))
                catch error =>
                  pure (.error (error : DriverError))
              match effectsResult with
              | .error error =>
                  let push ← sharedPushE
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                  liftIO (resolveCommandsError push rest error)
                  throw error
              | .ok (counters', signals) =>
                  let push ← sharedPushE
                  let result : Except DriverError Quic.StreamId :=
                    match signals.accepted with
                    | sid :: _ => .ok sid
                    | [] => .error (.engine .invalidState)
                  liftIO (LeanIn.Task.Join.resolveFirst reply push result)
                  processCommands rt driver' counters' rest
      | .acceptStream reply =>
          liftIO (rt.control.addPendingAccept reply)
          processCommands rt driver counters rest
      | .flushStream sid reply =>
          let push ← sharedPushE
          match ← liftIO (rt.control.streamLocal? sid) with
          | none =>
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error .handleClosed))
              processCommands rt driver counters rest
          | some streamLocal =>
              match ← liftIO streamLocal.flushSnapshot with
              | .error error =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                  processCommands rt driver counters rest
              | .ok none =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
                  processCommands rt driver counters rest
              | .ok (some data) =>
                  let now ← liftIO rt.clock.now
                  match ← liftIO (Bridge.step rt.bridge rt.crypto now driver.state
                      (.writeStream sid data false)) with
                  | .error error =>
                      let mapped :=
                        match error with
                        | .engine cause => mapEngineError cause
                        | other => other
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.error mapped))
                      match error with
                      | .engine _ => processCommands rt driver counters rest
                      | _ =>
                          liftIO (resolveCommandsError push rest error)
                          throw error
                  | .ok (state', actions) =>
                      let driver' := driverOf state' driver.peerAddr actions
                      let effectsResult ←
                        try
                          let result ← applyClientEffects rt driver' counters actions
                          pure (.ok result : Except DriverError (Counters × StreamSignals))
                        catch error =>
                          pure (.error (error : DriverError))
                      match effectsResult with
                      | .error error =>
                          let push ← sharedPushE
                          liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                          liftIO (resolveCommandsError push rest error)
                          throw error
                      | .ok (counters', _) =>
                          liftIO (streamLocal.clearFlush data)
                          liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
                          processCommands rt driver' counters' rest
      | .finishStream sid reply =>
          let push ← sharedPushE
          match ← liftIO (rt.control.streamLocal? sid) with
          | none =>
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error .handleClosed))
              processCommands rt driver counters rest
          | some streamLocal =>
              match ← liftIO streamLocal.flushSnapshot with
              | .error error =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                  processCommands rt driver counters rest
              | .ok snapshot =>
                  let now ← liftIO rt.clock.now
                  let event : Quic.Connection.Engine.Event :=
                    match snapshot with
                    | some data => .writeStream sid data true
                    | none => .finishStream sid
                  match ← liftIO (Bridge.step rt.bridge rt.crypto now driver.state event) with
                  | .error error =>
                      let mapped :=
                        match error with
                        | .engine cause => mapEngineError cause
                        | other => other
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.error mapped))
                      match error with
                      | .engine _ => processCommands rt driver counters rest
                      | _ =>
                          liftIO (resolveCommandsError push rest error)
                          throw error
                  | .ok (state', actions) =>
                      let driver' := driverOf state' driver.peerAddr actions
                      let effectsResult ←
                        try
                          let result ← applyClientEffects rt driver' counters actions
                          pure (.ok result : Except DriverError (Counters × StreamSignals))
                        catch error =>
                          pure (.error (error : DriverError))
                      match effectsResult with
                      | .error error =>
                          let push ← sharedPushE
                          liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                          liftIO (resolveCommandsError push rest error)
                          throw error
                      | .ok (counters', _) =>
                          match snapshot with
                          | some data => liftIO (streamLocal.clearFlush data)
                          | none => pure ()
                          liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
                          processCommands rt driver' counters' rest
      | .resetStream sid code reply =>
          let push ← sharedPushE
          match ← liftIO (rt.control.streamTerminal sid) with
          | some (.reset peerCode) =>
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error (.streamReset peerCode)))
              processCommands rt driver counters rest
          | some (.stopped peerCode) =>
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error (.streamStopped peerCode)))
              processCommands rt driver counters rest
          | _ =>
              match varintOfCode code with
              | .error error =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                  processCommands rt driver counters rest
              | .ok varint =>
                  let now ← liftIO rt.clock.now
                  match ← liftIO (Bridge.step rt.bridge rt.crypto now driver.state
                      (.resetStream sid varint)) with
                  | .error error =>
                      let mapped :=
                        match error with
                        | .engine cause => mapEngineError cause
                        | other => other
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.error mapped))
                      match error with
                      | .engine _ => processCommands rt driver counters rest
                      | _ =>
                          liftIO (resolveCommandsError push rest error)
                          throw error
                  | .ok (state', actions) =>
                      let driver' := driverOf state' driver.peerAddr actions
                      let effectsResult ←
                        try
                          let result ← applyClientEffects rt driver' counters actions
                          pure (.ok result : Except DriverError (Counters × StreamSignals))
                        catch error =>
                          pure (.error (error : DriverError))
                      match effectsResult with
                      | .error error =>
                          let push ← sharedPushE
                          liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                          liftIO (resolveCommandsError push rest error)
                          throw error
                      | .ok (counters', _) =>
                          match ← liftIO (rt.control.streamLocal? sid) with
                          | some streamLocal => liftIO streamLocal.clearBuffer
                          | none => pure ()
                          liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
                          processCommands rt driver' counters' rest
      | .stopSending sid code reply =>
          let push ← sharedPushE
          match ← liftIO (rt.control.streamTerminal sid) with
          | some (.reset peerCode) =>
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error (.streamReset peerCode)))
              processCommands rt driver counters rest
          | some (.stopped peerCode) =>
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error (.streamStopped peerCode)))
              processCommands rt driver counters rest
          | _ =>
              match varintOfCode code with
              | .error error =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                  processCommands rt driver counters rest
              | .ok varint =>
                  let now ← liftIO rt.clock.now
                  match ← liftIO (Bridge.step rt.bridge rt.crypto now driver.state
                      (.stopSending sid varint)) with
                  | .error error =>
                      let mapped :=
                        match error with
                        | .engine cause => mapEngineError cause
                        | other => other
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.error mapped))
                      match error with
                      | .engine _ => processCommands rt driver counters rest
                      | _ =>
                          liftIO (resolveCommandsError push rest error)
                          throw error
                  | .ok (state', actions) =>
                      let driver' := driverOf state' driver.peerAddr actions
                      let effectsResult ←
                        try
                          let result ← applyClientEffects rt driver' counters actions
                          pure (.ok result : Except DriverError (Counters × StreamSignals))
                        catch error =>
                          pure (.error (error : DriverError))
                      match effectsResult with
                      | .error error =>
                          let push ← sharedPushE
                          liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                          liftIO (resolveCommandsError push rest error)
                          throw error
                      | .ok (counters', _) =>
                          liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
                          processCommands rt driver' counters' rest
      | .readStream sid maxBytes reply =>
          let now ← liftIO rt.clock.now
          match ← liftIO (rt.control.streamTerminal sid) with
          | some result =>
              let push ← sharedPushE
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok result))
              processCommands rt driver counters rest
          | none =>
              match ← liftIO (Bridge.step rt.bridge rt.crypto now driver.state
                  (.readStream sid maxBytes)) with
              | .error error =>
                  let push ← sharedPushE
                  let mapped :=
                    match error with
                    | .engine cause => mapEngineError cause
                    | other => other
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error mapped))
                  match error with
                  | .engine _ => processCommands rt driver counters rest
                  | _ =>
                      liftIO (resolveCommandsError push rest error)
                      throw error
              | .ok (state', actions) =>
                  let driver' := driverOf state' driver.peerAddr actions
                  let effectsResult ←
                    try
                      let result ← applyClientEffects rt driver' counters actions
                      pure (.ok result : Except DriverError (Counters × StreamSignals))
                    catch error =>
                      pure (.error (error : DriverError))
                  match effectsResult with
                  | .error error =>
                      let push ← sharedPushE
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                      liftIO (resolveCommandsError push rest error)
                      throw error
                  | .ok (counters', signals) =>
                      match signals.datas.find? (fun entry => entry.1 == sid) with
                      | some (_, data, fin) =>
                          if data.length > 0 || fin || maxBytes == 0 then
                            let push ← sharedPushE
                            liftIO (LeanIn.Task.Join.resolveFirst reply push
                              (.ok (.data data fin)))
                          else
                            liftIO (rt.control.addPendingRead sid maxBytes reply)
                      | none =>
                          liftIO (rt.control.addPendingRead sid maxBytes reply)
                      processCommands rt driver' counters' rest

/-- Convert an engine deadline into a millisecond delay rounded up relative to `now`. -/
private def deadlineOffset (now : Quic.Time) (deadline? : Option Quic.Time) :
    Option Std.Time.Millisecond.Offset :=
  deadline?.map fun deadline =>
    if deadline ≤ now then
      Std.Time.Millisecond.Offset.ofNat 0
    else
      let remaining := deadline - now
      Std.Time.Millisecond.Offset.ofNat ((remaining + 999_999) / 1_000_000)

private partial def retryClientAccepts (rt : LoopRuntime)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters) (now : Quic.Time) :
    LeanIn.Task.EAsync DriverError (LeaninQuic.DriverState Bridge.Trace × Counters) := do
  match ← liftIO (rt.control.pendingAcceptHead?) with
  | none => pure (driver, counters)
  | some reply =>
      match ← liftIO (Bridge.step rt.bridge rt.crypto now driver.state .acceptStream) with
      | .error error =>
          liftIO (rt.control.dropPendingAccept)
          let push ← sharedPushE
          let mapped :=
            match error with
            | .engine cause => mapEngineError cause
            | other => other
          liftIO (LeanIn.Task.Join.resolveFirst reply push (.error mapped))
          retryClientAccepts rt driver counters now
      | .ok (state', actions) =>
          let driver' := driverOf state' driver.peerAddr actions
          let (counters', signals) ← applyClientEffects rt driver' counters actions
          match signals.accepted with
          | sid :: _ =>
              liftIO (rt.control.dropPendingAccept)
              let push ← sharedPushE
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok sid))
              retryClientAccepts rt driver' counters' now
          | [] => pure (driver, counters)

private partial def retryClientReads (rt : LoopRuntime)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters) (now : Quic.Time)
    (pending : List PendingStreamRead) (resolvedIds : List Nat) :
    LeanIn.Task.EAsync DriverError
      (LeaninQuic.DriverState Bridge.Trace × Counters × List Nat) := do
  match pending with
  | [] => pure (driver, counters, resolvedIds)
  | entry :: rest =>
      match ← liftIO (rt.control.streamTerminal entry.sid) with
      | some result =>
          let push ← sharedPushE
          liftIO (LeanIn.Task.Join.resolveFirst entry.reply push (.ok result))
          retryClientReads rt driver counters now rest (entry.id :: resolvedIds)
      | none =>
          match ← liftIO (Bridge.step rt.bridge rt.crypto now driver.state
              (.readStream entry.sid entry.maxBytes)) with
          | .error error =>
              let push ← sharedPushE
              let mapped :=
                match error with
                | .engine cause => mapEngineError cause
                | other => other
              liftIO (LeanIn.Task.Join.resolveFirst entry.reply push (.error mapped))
              retryClientReads rt driver counters now rest (entry.id :: resolvedIds)
          | .ok (state', actions) =>
              let driver' := driverOf state' driver.peerAddr actions
              let (counters', signals) ← applyClientEffects rt driver' counters actions
              match signals.datas.find? (fun item => item.1 == entry.sid) with
              | some (_, data, fin) =>
                  if data.length > 0 || fin || entry.maxBytes == 0 then
                    let push ← sharedPushE
                    liftIO (LeanIn.Task.Join.resolveFirst entry.reply push
                      (.ok (.data data fin)))
                    retryClientReads rt driver' counters' now rest (entry.id :: resolvedIds)
                  else
                    retryClientReads rt driver counters now rest resolvedIds
              | none =>
                  retryClientReads rt driver counters now rest resolvedIds

private def retryClientWaiters (rt : LoopRuntime)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters) (now : Quic.Time) :
    LeanIn.Task.EAsync DriverError (LeaninQuic.DriverState Bridge.Trace × Counters) := do
  let (driver, counters) ← retryClientAccepts rt driver counters now
  let pending ← liftIO rt.control.pendingReadsSnapshot
  let (driver, counters, resolvedIds) ←
    retryClientReads rt driver counters now pending []
  if !resolvedIds.isEmpty then
    liftIO (rt.control.removePendingReads resolvedIds)
  pure (driver, counters)

mutual
  private partial def clientLoopRun (rt : LoopRuntime)
      (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters) :
      LeanIn.Task.EAsync DriverError Unit := do
    let commands ← liftIO rt.control.takeCommands
    match ← processCommands rt driver counters commands with
    | none => pure ()
    | some (driver, counters) =>
        let now ← liftIO rt.clock.now
        let (driver, counters) ← retryClientWaiters rt driver counters now
        match driver.deadline with
        | some deadline =>
            if deadline ≤ now then
              advanceTimer rt driver counters now
            else
              parkOnce rt driver counters (some deadline)
        | none => parkOnce rt driver counters none

  private partial def advanceTimer (rt : LoopRuntime)
      (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters) (now : Quic.Time) :
      LeanIn.Task.EAsync DriverError Unit := do
    match ← liftIO (Bridge.step rt.bridge rt.crypto now driver.state .timerExpired) with
    | .error error => throw error
    | .ok (state', actions) =>
        let driver' := driverOf state' driver.peerAddr actions
        let (counters', _) ← applyClientEffects rt driver' counters actions
        clientLoopRun rt driver' counters'

  private partial def parkOnce (rt : LoopRuntime)
      (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters)
      (deadline? : Option Quic.Time) :
      LeanIn.Task.EAsync DriverError Unit := do
    let scheduleNow ← liftIO rt.clock.now
    match deadline? with
    | some deadline =>
        if deadline ≤ scheduleNow then
          clientLoopRun rt driver counters
        else
          parkClientReceive rt driver counters scheduleNow deadline?
    | none => parkClientReceive rt driver counters scheduleNow none

  private partial def parkClientReceive (rt : LoopRuntime)
      (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters) (now : Quic.Time)
      (deadline? : Option Quic.Time) :
      LeanIn.Task.EAsync DriverError Unit := do
    let stop ← liftIO newStopTask
    let parked ← liftIO (rt.control.installStop stop)
    if !parked then
      clientLoopRun rt driver counters
    else
      let controls : LeanIn.Net.Udp.RecvFromControls :=
        { maxSize := 65536, deadline := deadlineOffset now deadline?, stop := some stop }
      let result ← captureNet (rt.endpoint.recvFromWith? rt.clock controls)
      liftIO (rt.control.clearStop)
      match result with
      | .ok received =>
          let bytes := received.payload.toList
          let counters := { counters with
            datagramsReceived := counters.datagramsReceived + 1
            bytesReceived := counters.bytesReceived + bytes.length }
          let observeNow ← liftIO rt.clock.now
          match ← liftIO (Bridge.step rt.bridge rt.crypto observeNow driver.state
              (.receiveDatagram bytes)) with
          | .error error =>
              match error with
              | .engine _ =>
                  publishObservation rt driver counters
                  clientLoopRun rt driver counters
              | _ => throw error
          | .ok (state', actions) =>
              let driver' := driverOf state' driver.peerAddr actions
              let (counters', _) ← applyClientEffects rt driver' counters actions
              clientLoopRun rt driver' counters'
      | .error .deadline =>
          let observeNow ← liftIO rt.clock.now
          advanceTimer rt driver counters observeNow
      | .error .cancelled => clientLoopRun rt driver counters
      | .error .closed => throw (.transport .closed)
      | .error error => throw (.transport error)
end

private partial def clientLoopWithCatch (rt : LoopRuntime)
    (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters) :
    LeanIn.Task.EAsync DriverError Unit := do
  try
    clientLoopRun rt driver counters
  catch error =>
    failLoop rt (error : DriverError)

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

def startClientCarrier (config : ClientConfig) :
    LeanIn.Task.EAsync DriverError ConnectionHandle := do
  if config.engineConfig.role != .client then
    throw (.invalidConfiguration "client engine config role must be .client")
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
  let bridge ← liftIO (Bridge.Context.new config.engineConfig config.credentials)
  let (state, actions) ←
    match ← liftIO (Bridge.create bridge config.crypto) with
    | .ok result => pure result
    | .error error =>
        let _ ← captureNet endpoint.close
        liftIO (Bridge.freeSession bridge)
        throw error
  let driver := driverOf state (some config.remoteAddr) actions
  let control ← liftIO Control.new
  let rt : LoopRuntime :=
    { crypto := config.crypto
      clock := config.clock
      endpoint := endpoint
      bridge := bridge
      control := control }
  let initial ←
    try
      processActions rt.endpoint driver {} actions
    catch error =>
      let _ ← captureNet endpoint.close
      liftIO (Bridge.freeSession bridge)
      throw (error : DriverError)
  liftIO (control.setObservation (observationOf driver initial.counters))
  if driver.state.status == .closed then
    liftIO (Bridge.freeSession bridge)
  let handle := ConnectionHandle.ofImpl
    { backend := .client control, address := address }
  let _ ← LeanIn.Task.MonadAsync.spawn (clientLoopWithCatch rt driver initial.counters)
  pure handle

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
  let control ← liftIO ServerControl.new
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

/-- Read-only snapshot of this connection's protocol status and driver counters. -/
def observation (handle : ConnectionHandle) : IO ConnectionObservation :=
  match (toImpl handle).backend with
  | .client control =>
      control.state.atomically do
        pure (← get).observation
  | .server control connId =>
      control.state.atomically do
        let state ← get
        match state.connections.find? (fun (id, _) => id == connId) with
        | some (_, entry) => pure entry.observation
        | none => pure {}

/-- Wait until the connection's handshake completes and its engine status becomes established.
Fails with the loop's typed error if the driver stops or a TLS refusal occurs before
establishment. -/
def waitEstablished (handle : ConnectionHandle) :
    LeanIn.Task.EAsync DriverError Unit := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
  let push ← sharedPushE
  match (toImpl handle).backend with
  | .client control =>
      liftIO (control.enqueue (.waitEstablished reply) push)
  | .server control connId =>
      liftIO (control.enqueue (.waitEstablished connId reply) push)
  awaitResult reply

/-- Request a transport connection close with error code `code` and `reason`, mapping to the
engine `close` event. The engine sends its CONNECTION_CLOSE frame when a usable packet space
exists, records local close information, enters the closing state, and starts the closing drain
timer; the returned result is `.ok ()` once the close frame has been emitted or withheld. Use
`waitClosed` to await the terminal closed state. -/
def close (handle : ConnectionHandle) (code : Nat) (reason : Quic.Bytes := []) :
    LeanIn.Task.EAsync DriverError Unit := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
  let push ← sharedPushE
  match (toImpl handle).backend with
  | .client control =>
      liftIO (control.enqueue (.closeConnection false code reason reply) push)
  | .server control connId =>
      liftIO (control.enqueue (.closeConnection connId false code reason reply) push)
  awaitResult reply

/-- Request an application connection close with application error code `code` and `reason`,
mapping to the engine `closeApplication` event. The engine requires usable 1-RTT send keys to
send the application CONNECTION_CLOSE frame, records local close information, enters closing,
and starts the closing drain timer; a refused request leaves the connection unchanged. -/
def closeApplication (handle : ConnectionHandle) (code : Nat)
    (reason : Quic.Bytes := []) :
    LeanIn.Task.EAsync DriverError Unit := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
  let push ← sharedPushE
  match (toImpl handle).backend with
  | .client control =>
      liftIO (control.enqueue (.closeConnection true code reason reply) push)
  | .server control connId =>
      liftIO (control.enqueue (.closeConnection connId true code reason reply) push)
  awaitResult reply

/-- Wait until this connection's engine status reaches the terminal closed state: after a local
close's closing drain deadline expires, or immediately after a peer close frame or idle timeout
closes the connection. Fails with the loop's typed error if the driver stops first. -/
def waitClosed (handle : ConnectionHandle) : LeanIn.Task.EAsync DriverError Unit := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
  let push ← sharedPushE
  match (toImpl handle).backend with
  | .client control =>
      liftIO (control.enqueue (.waitClosed reply) push)
  | .server control connId =>
      liftIO (control.enqueue (.waitClosed connId reply) push)
  awaitResult reply

/-- Stop the driver loop and close its endpoint, waiting for the loop to finish. On a client
connection this stops the client loop; on a server-accepted connection it removes that
connection from the server loop without closing the shared endpoint. Pending waiters fail with
`handleClosed`. -/
def shutdown (handle : ConnectionHandle) : LeanIn.Task.EAsync DriverError Unit := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
  let push ← sharedPushE
  match (toImpl handle).backend with
  | .client control =>
      liftIO (control.enqueue (.shutdown reply) push)
  | .server control connId =>
      liftIO (control.enqueue (.stopConnection connId reply) push)
  awaitResult reply

private def makeStreamHandle (backend : ConnBackend) (sid : Quic.StreamId) :
    LeanIn.Task.EAsync DriverError StreamHandle := do
  match backend with
  | .client control =>
      let streamLocal ← liftIO (control.registerStreamLocal sid)
      pure (StreamHandle.ofImpl
        { backend := backend, id := sid, streamLocal := streamLocal })
  | .server control connId =>
      match ← liftIO (control.registerStreamLocal connId sid) with
      | some streamLocal =>
          pure (StreamHandle.ofImpl
            { backend := backend, id := sid, streamLocal := streamLocal })
      | none => throw .handleClosed

/-- Open a locally initiated stream of `kind` on this connection. Returns an opaque stream
handle once the engine accepts the stream open; an engine refusal (such as exhausted peer
`MAX_STREAMS` credit) is returned as a typed `DriverError.engine`. -/
def openStream (handle : ConnectionHandle) (kind : Quic.StreamType) :
    LeanIn.Task.EAsync DriverError StreamHandle := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Quic.StreamId)))
  let push ← sharedPushE
  let impl := toImpl handle
  match impl.backend with
  | .client control =>
      liftIO (control.enqueue (.openStream kind reply) push)
  | .server control connId =>
      liftIO (control.enqueue (.openStream connId kind reply) push)
  let sid ← awaitResult reply
  makeStreamHandle impl.backend sid

/-- Accept the next peer-initiated stream on this connection. Waits until the peer opens a
stream; returns an opaque stream handle for the accepted stream. -/
def acceptStream (handle : ConnectionHandle) :
    LeanIn.Task.EAsync DriverError StreamHandle := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Quic.StreamId)))
  let push ← sharedPushE
  let impl := toImpl handle
  match impl.backend with
  | .client control =>
      liftIO (control.enqueue (.acceptStream reply) push)
  | .server control connId =>
      liftIO (control.enqueue (.acceptStream connId reply) push)
  let sid ← awaitResult reply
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
  (toImpl handle).streamLocal.isClosed

/-- Buffer bytes for later submission on this stream. Nothing is sent to the engine or the
network until `flush`; the buffer is local to the handle. Refuses a locally closed handle, an
owning connection that closed, or a peer reset/stop notification with its typed error code. -/
def write (handle : StreamHandle) (bytes : Quic.Bytes) :
    LeanIn.Task.EAsync DriverError Unit := do
  match ← liftIO ((toImpl handle).streamLocal.write bytes) with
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
  match ← liftIO impl.streamLocal.precheck with
  | .error error => throw error
  | .ok () =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
      let push ← sharedPushE
      match impl.backend with
      | .client control =>
          liftIO (control.enqueue (.flushStream impl.id reply) push)
      | .server control connId =>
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
  match ← liftIO impl.streamLocal.precheck with
  | .error error => throw error
  | .ok () =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
      let push ← sharedPushE
      match impl.backend with
      | .client control =>
          liftIO (control.enqueue (.finishStream impl.id reply) push)
      | .server control connId =>
          liftIO (control.enqueue (.finishStream connId impl.id reply) push)
      awaitResult reply

/-- Reset this stream's sending half with application error code `code`, mapping to the engine
`resetStream` event. A locally closed handle or peer reset/stop notification refuses before the
engine; an unrepresentable application error code is refused with the engine's codec refusal.
Engine refusals, including a repeated reset, are preserved. On an accepted reset any locally
buffered unsent bytes are discarded; a refused reset leaves them intact. -/
def reset (handle : StreamHandle) (code : Nat) : LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl handle
  match ← liftIO impl.streamLocal.precheck with
  | .error error => throw error
  | .ok () =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
      let push ← sharedPushE
      match impl.backend with
      | .client control =>
          liftIO (control.enqueue (.resetStream impl.id code reply) push)
      | .server control connId =>
          liftIO (control.enqueue (.resetStream connId impl.id code reply) push)
      awaitResult reply

/-- Ask the peer to stop sending on this stream by sending `stopSending` with application
error code `code`, mapping to the engine `stopSending` event. Refuses a locally closed handle,
a peer reset/stop notification, an unrepresentable application error code (engine codec
refusal), or an engine stream refusal. Local buffered bytes are unaffected. -/
def stopSending (handle : StreamHandle) (code : Nat) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl handle
  match ← liftIO impl.streamLocal.precheck with
  | .error error => throw error
  | .ok () =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
      let push ← sharedPushE
      match impl.backend with
      | .client control =>
          liftIO (control.enqueue (.stopSending impl.id code reply) push)
      | .server control connId =>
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
  match ← liftIO impl.streamLocal.readPrecheck with
  | .error error => throw error
  | .ok (some result) => pure result
  | .ok none =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError ReadResult)))
      let push ← sharedPushE
      match impl.backend with
      | .client control =>
          liftIO (control.enqueue (.readStream impl.id maxBytes reply) push)
      | .server control connId =>
          liftIO (control.enqueue (.readStream connId impl.id maxBytes reply) push)
      let result ← awaitResult reply
      match result with
      | .data _ true => liftIO impl.streamLocal.markFinDelivered
      | _ => pure ()
      pure result

/-- Release this local handle idempotently. No FIN, RESET_STREAM, or STOP_SENDING frame is
sent and the engine's stream state is untouched; later operations on the handle refuse with
`DriverError.handleClosed`. -/
def close (handle : StreamHandle) : LeanIn.Task.EAsync DriverError Unit := do
  liftIO ((toImpl handle).streamLocal.close)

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
