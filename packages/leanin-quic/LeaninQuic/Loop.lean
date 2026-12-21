import LeaninQuic.Types
import LeaninQuic.Endpoint
import LeaninQuic.Driver
import LeaninQuic.Demux
import LeanIn

/-!
# Owner-lane carrier loop and opaque handles

The loop runs on the same LeanIn owner lane that opened the endpoint. Each iteration drains queued
handle commands, processes an immediate engine deadline when one is due, or parks in a
`Runtime.selectOwner` wait-any-of over a retained `Submitted.start` UDP receive
(`Endpoint.recvFromWith?` with no stop handle or receive deadline), a submitted mailbox wake over
an `Mpsc` whose strict owner wake route was attached at start, and an absolute engine-deadline arm.
A losing arm or a command wake withdraws only that arm's registration: the accepted receive stays
in flight and its datagram is delivered exactly once when the retained slot is re-armed. Datagram
sends and endpoint closes happen only from this owner-lane loop.

The client carrier drives one connection on one endpoint. The server carrier drives one endpoint
with a table of connections: each received datagram is routed by destination connection ID through
`LeaninQuic.Demux`, a version-1 Initial with no registered local connection ID creates a new server
connection using `ServerConfig.mintConnectionId`, and each connection's engine actions send to that
connection's peer address only. Dropped datagrams never touch a connection.

`ConnectionHandle`, `ServerHandle`, and `StreamHandle` are opaque: their private implementations
wrap the shared command/observation state, the bound local address, and one stream's local
buffer and lifecycle flags, with no public fields, constructor, or eliminator.

Engine deadlines are absolute nanosecond times converted against the injected clock's current
reading into a ceiling-rounded millisecond delay, so carrier timers never fire early; the next
deadline and a local close's drain deadline are re-armed after every event and pending timers
are retired when the loop stops. A local `close` or `closeApplication` sends CONNECTION_CLOSE
through the engine, enters closing, fails parked waiters with the engine's `connectionClosed`
error, and completes at the drain deadline or earlier on a peer close frame; a peer close or
idle timeout closes immediately with its recorded close information. `waitClosed` resolves once
the engine status reaches closed. Stream handles released locally refuse later operations with
`handleClosed`, while handles whose connection closed by protocol, peer close, or idle timeout
refuse with the engine's `connectionClosed` error.
-/

namespace LeaninQuic

private def liftIO {ε α : Type} (action : IO α) : LeanIn.Task.EAsync ε α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO action)

private def liftIOEndpoint {α : Type} (action : IO α) : LeanIn.Task.EAsync CarrierError α :=
  ⟨fun k ctx => do
    try
      let value ← action
      k (.ok value) ctx
    catch error =>
      k (.error (.endpoint (toString error))) ctx⟩

/-- Run a LeanIn typed-error operation and keep its typed outcome as a value. -/
private def captureNet {α : Type} (action : LeanIn.Task.EAsync LeanIn.Net.Error α) :
    LeanIn.Task.EAsync CarrierError (Except LeanIn.Net.Error α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

/-- Run a typed-error operation and keep its typed outcome as a value. -/
private def captureEAsync {ε α : Type} (action : LeanIn.Task.EAsync ε α) :
    LeanIn.Task.EAsync CarrierError (Except ε α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

/-- Run an `IO` action and keep an `IO.Error` as a value instead of an aborting exception. -/
private def captureIO {α : Type} (action : IO α) :
    LeanIn.Task.EAsync CarrierError (Except IO.Error α) :=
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

private def sharedPushE :
    LeanIn.Task.EAsync CarrierError (LeanIn.Task.Item → BaseIO Unit) :=
  LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.resumeShared

private def awaitResult {α : Type} (join : LeanIn.Task.Join (Except CarrierError α)) :
    LeanIn.Task.EAsync CarrierError α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady join ctx (fun result ctx' =>
    match result with
    | .ok value => k (.ok value) ctx'
    | .error error => k (.error error) ctx')⟩

private def resolveAllFor {α : Type} (push : LeanIn.Task.Item → BaseIO Unit)
    (joins : List (LeanIn.Task.Join (Except CarrierError α)))
    (result : Except CarrierError α) : IO Unit := do
  for join in joins do
    LeanIn.Task.Join.resolveFirst join push result

private def resolveAll (push : LeanIn.Task.Item → BaseIO Unit)
    (joins : List (LeanIn.Task.Join (Except CarrierError Unit)))
    (result : Except CarrierError Unit) : IO Unit :=
  resolveAllFor push joins result

private def resolveAllAccept (push : LeanIn.Task.Item → BaseIO Unit)
    (joins : List (LeanIn.Task.Join (Except CarrierError Nat)))
    (result : Except CarrierError Nat) : IO Unit :=
  resolveAllFor push joins result

/-- Preserve engine refusals as typed carrier errors; an engine report that the stream is
absent maps to the carrier's closed-stream refusal. -/
private def mapEngineError : Quic.ConnectionError → CarrierError
  | .streamNotFound => .streamClosed
  | error => .engine error

/-- Convert an application error code to its QUIC varint representation; a code outside the
varint range is refused with the pure codec's overflow error. -/
private def varintOfCode (code : Nat) : Except CarrierError Quic.Varint :=
  match Quic.Varint.ofNat? code with
  | .ok value => .ok value
  | .error error => .error (.engine (.codec error))

private def newStopTask : IO (LeanIn.Task.Task Unit) := do
  let cell ← LeanIn.Task.Join.new
  let token ← LeanIn.Task.Cancel.new
  pure (LeanIn.Task.Task.mk cell token)

private structure StreamLocalState where
  /-- Bytes written locally and not yet accepted by a flush submission. -/
  buffer : Quic.Bytes := []
  /-- Whether this handle can no longer be used (local close, shutdown, or connection close). -/
  closed : Bool := false
  /-- Whether this handle was released locally, or its carrier loop shut down. -/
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

private def checkOpen (st : StreamLocalState) : Except CarrierError Unit :=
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
    IO (Except CarrierError Unit) :=
  streamLocal.state.atomically do
    let st ← get
    match checkOpen st with
    | .error error => pure (.error error)
    | .ok () =>
        set { st with buffer := st.buffer ++ bytes }
        pure (.ok ())

private def flushSnapshot (streamLocal : StreamLocal) :
    IO (Except CarrierError (Option Quic.Bytes)) :=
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

private def precheck (streamLocal : StreamLocal) : IO (Except CarrierError Unit) :=
  streamLocal.state.atomically do
    pure (checkOpen (← get))

private def clearBuffer (streamLocal : StreamLocal) : IO Unit :=
  streamLocal.state.atomically do
    modify fun st => { st with buffer := [] }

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
    IO (Except CarrierError (Option ReadResult)) :=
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
  reply : LeanIn.Task.Join (Except CarrierError ReadResult)

/-- Per-connection stream bookkeeping held by the owner-lane loop: local handle states,
pending stream accept/read waiters, and received peer reset/stop notifications. -/
private structure StreamSideState where
  nextReadId : Nat := 0
  locals : List (Quic.StreamId × StreamLocal) := []
  pendingReads : List PendingStreamRead := []
  pendingAccepts : List (LeanIn.Task.Join (Except CarrierError Quic.StreamId)) := []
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
  unitJoins : List (LeanIn.Task.Join (Except CarrierError Unit)) := []
  connectionJoins : List (LeanIn.Task.Join (Except CarrierError Nat)) := []
  streamJoins : List (LeanIn.Task.Join (Except CarrierError Quic.StreamId)) := []
  readJoins : List (LeanIn.Task.Join (Except CarrierError ReadResult)) := []
  locals : List StreamLocal := []

private inductive Command where
  | waitEstablished (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | waitClosed (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | closeConnection (application : Bool) (code : Nat) (reason : Quic.Bytes)
      (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | shutdown (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | openStream (kind : Quic.StreamType)
      (reply : LeanIn.Task.Join (Except CarrierError Quic.StreamId))
  | acceptStream (reply : LeanIn.Task.Join (Except CarrierError Quic.StreamId))
  | flushStream (sid : Quic.StreamId)
      (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | finishStream (sid : Quic.StreamId)
      (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | resetStream (sid : Quic.StreamId) (code : Nat)
      (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | stopSending (sid : Quic.StreamId) (code : Nat)
      (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | readStream (sid : Quic.StreamId) (maxBytes : Nat)
      (reply : LeanIn.Task.Join (Except CarrierError ReadResult))

private structure ControlState where
  commands : List Command := []
  observation : ConnectionObservation := {}
  establishedWaiters : List (LeanIn.Task.Join (Except CarrierError Unit)) := []
  closedWaiters : List (LeanIn.Task.Join (Except CarrierError Unit)) := []
  stopped : Bool := false
  failure : Option CarrierError := none
  streams : StreamSideState := {}

private structure Control where
  state : Std.Mutex ControlState
  /-- Doorbell mailbox whose submitted `Mpsc.awaitOwner` arm wakes the owner-lane loop for commands. -/
  wake : LeanIn.Runtime.LaneHandoff.Mpsc

private def Control.new (wake : LeanIn.Runtime.LaneHandoff.Mpsc) : IO Control := do
  let state ← Std.Mutex.new ({} : ControlState)
  pure { state := state, wake := wake }

private def resolveCommandError (push : LeanIn.Task.Item → BaseIO Unit)
    (command : Command) (error : CarrierError) : IO Unit :=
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
    (commands : List Command) (error : CarrierError) : IO Unit := do
  for command in commands do
    resolveCommandError push command error

private def Control.enqueue (control : Control) (command : Command)
    (push : LeanIn.Task.Item → BaseIO Unit) : IO Unit := do
  let outcome ← control.state.atomically do
    let state ← get
    if state.stopped then
      pure (some (state.failure.getD .handleClosed))
    else
      set { state with commands := state.commands ++ [command] }
      let offered ← liftM
        (LeanIn.Runtime.LaneHandoff.Mpsc.tryOfferControl control.wake () :
          BaseIO LeanIn.Runtime.LaneHandoff.OfferOutcome)
      match offered with
      | .accepted | .full => pure (none : Option CarrierError)
      | .closed => pure (some (state.failure.getD .handleClosed))
  match outcome with
  | some error => resolveCommandError push command error
  | none => pure ()

private def Control.takeCommands (control : Control) : IO (List Command) :=
  control.state.atomically do
    let state ← get
    set { state with commands := [] }
    pure state.commands

/-- Clear the doorbell tokens for commands already taken or about to be taken. Tokens are drained
before the command list is read, so a command appended after the read still leaves its token for
the next mailbox arm. -/
private def Control.drainWake (control : Control) : IO Unit := do
  let count := (← (LeanIn.Runtime.LaneHandoff.Mpsc.controlCount control.wake :
    BaseIO UInt64)).toNat
  let rec take (remaining : Nat) (taken : Nat) : IO Nat := do
    match remaining with
    | 0 => pure taken
    | remaining + 1 =>
        match ← LeanIn.Runtime.LaneHandoff.Mpsc.takeControl (γ := Unit) control.wake with
        | .item () => take remaining (taken + 1)
        | .empty | .closed => pure taken
  let taken ← take count 0
  if taken > 0 then
    let _ ← (LeanIn.Runtime.LaneHandoff.Mpsc.settleInFlight control.wake taken :
      BaseIO UInt64)
    pure ()
  else pure ()

private def Control.setObservation (control : Control)
    (observation : ConnectionObservation) : IO Unit :=
  control.state.atomically do
    modify fun state => { state with observation := observation }

private def Control.publishObservation (control : Control)
    (observation : ConnectionObservation) :
    IO (List (LeanIn.Task.Join (Except CarrierError Unit))) :=
  control.state.atomically do
    let state ← get
    let established := observation.status == .established
    let waiters :=
      if established then state.establishedWaiters else []
    set { state with
      observation := observation
      establishedWaiters :=
        if established then [] else state.establishedWaiters }
    pure waiters

private inductive WaiterOutcome where
  | resolved (result : Except CarrierError Unit)
  | parked

private def Control.registerEstablished (control : Control)
    (reply : LeanIn.Task.Join (Except CarrierError Unit)) : IO WaiterOutcome :=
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
      set { state with
        establishedWaiters := reply :: state.establishedWaiters }
      pure .parked

private def Control.registerClosed (control : Control)
    (reply : LeanIn.Task.Join (Except CarrierError Unit)) : IO WaiterOutcome :=
  control.state.atomically do
    let state ← get
    if state.observation.status == .closed then
      pure (.resolved (.ok ()))
    else if state.stopped then
      pure (.resolved (.error .handleClosed))
    else
      set { state with
        closedWaiters := reply :: state.closedWaiters }
      pure .parked

private def Control.takeClosedWaiters (control : Control) :
    IO (List (LeanIn.Task.Join (Except CarrierError Unit))) :=
  control.state.atomically do
    let state ← get
    let waiters := state.closedWaiters
    set { state with closedWaiters := [] }
    pure waiters

/-- Take every parked ciphertext-level waiter on a connection that reached a terminal protocol
state: established waiters, pending stream accepts, pending stream reads, and the stream handle
locals that must observe the connection close. The pending lists are cleared; new commands are
refused by the engine's closed-connection rule. -/
private def Control.failConnectionWaiters (control : Control) :
    IO WaiterGroups :=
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

private def Control.failAll (control : Control)
    (error : CarrierError) : IO WaiterGroups :=
  control.state.atomically do
    let state ← get
    let mut groups : WaiterGroups := {}
    groups := { groups with unitJoins := state.establishedWaiters ++ state.closedWaiters }
    for command in state.commands do
      match command with
      | .waitEstablished reply => groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .waitClosed reply => groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .closeConnection _ _ _ reply =>
          groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .shutdown reply => groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .openStream _ reply => groups := { groups with streamJoins := groups.streamJoins ++ [reply] }
      | .acceptStream reply => groups := { groups with streamJoins := groups.streamJoins ++ [reply] }
      | .flushStream _ reply => groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .finishStream _ reply => groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .resetStream _ _ reply => groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .stopSending _ _ reply => groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .readStream _ _ reply => groups := { groups with readJoins := groups.readJoins ++ [reply] }
    groups := { groups with
      readJoins := groups.readJoins ++ state.streams.pendingReads.map (fun r => r.reply)
      streamJoins := groups.streamJoins ++ state.streams.pendingAccepts
      locals := state.streams.locals.map Prod.snd }
    set { state with
      stopped := true
      failure := some error
      commands := []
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
    IO (Option StreamLocal × List (LeanIn.Task.Join (Except CarrierError ReadResult))) :=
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
    IO (Option StreamLocal × List (LeanIn.Task.Join (Except CarrierError ReadResult))) :=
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
    (reply : LeanIn.Task.Join (Except CarrierError ReadResult)) : IO Unit :=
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
    (reply : LeanIn.Task.Join (Except CarrierError Quic.StreamId)) : IO Unit :=
  control.state.atomically do
    let state ← get
    let streams := state.streams
    set { state with
      streams := { streams with
        pendingAccepts := streams.pendingAccepts ++ [reply] } }

private def Control.pendingAcceptHead? (control : Control) :
    IO (Option (LeanIn.Task.Join (Except CarrierError Quic.StreamId))) :=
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

private inductive ServerCommand where
  | accept (reply : LeanIn.Task.Join (Except CarrierError Nat))
  | close (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | waitEstablished (connId : Nat) (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | waitClosed (connId : Nat) (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | closeConnection (connId : Nat) (application : Bool) (code : Nat)
      (reason : Quic.Bytes) (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | stopConnection (connId : Nat) (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | openStream (connId : Nat) (kind : Quic.StreamType)
      (reply : LeanIn.Task.Join (Except CarrierError Quic.StreamId))
  | acceptStream (connId : Nat)
      (reply : LeanIn.Task.Join (Except CarrierError Quic.StreamId))
  | flushStream (connId : Nat) (sid : Quic.StreamId)
      (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | finishStream (connId : Nat) (sid : Quic.StreamId)
      (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | resetStream (connId : Nat) (sid : Quic.StreamId) (code : Nat)
      (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | stopSending (connId : Nat) (sid : Quic.StreamId) (code : Nat)
      (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | readStream (connId : Nat) (sid : Quic.StreamId) (maxBytes : Nat)
      (reply : LeanIn.Task.Join (Except CarrierError ReadResult))

private def resolveServerCommandError (push : LeanIn.Task.Item → BaseIO Unit)
    (command : ServerCommand) (error : CarrierError) : IO Unit :=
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

private structure ServerConnEntry where
  active : Bool := true
  observation : ConnectionObservation := {}
  establishedWaiters : List (LeanIn.Task.Join (Except CarrierError Unit)) := []
  closedWaiters : List (LeanIn.Task.Join (Except CarrierError Unit)) := []
  streams : StreamSideState := {}

private def deactivateEntries :
    List (Nat × ServerConnEntry) → List (Nat × ServerConnEntry)
  | [] => []
  | (id, entry) :: rest =>
      (id, { active := false, observation := entry.observation,
             establishedWaiters := [], closedWaiters := [],
             streams := ({} : StreamSideState) }) ::
        deactivateEntries rest

private structure ServerControlState where
  commands : List ServerCommand := []
  stop? : Option (LeanIn.Task.Task Unit) := none
  connections : List (Nat × ServerConnEntry) := []
  pendingAccepts : List Nat := []
  acceptWaiters : List (LeanIn.Task.Join (Except CarrierError Nat)) := []
  stopped : Bool := false
  failure : Option CarrierError := none

private structure ServerControl where
  state : Std.Mutex ServerControlState

private inductive ServerEnqueueOutcome where
  | queued (stop? : Option (LeanIn.Task.Task Unit))
  | stopped (error : CarrierError)

private def ServerControl.new : IO ServerControl := do
  let state ← Std.Mutex.new ({} : ServerControlState)
  pure { state := state }

private def resolveServerCommandsError (push : LeanIn.Task.Item → BaseIO Unit)
    (commands : List ServerCommand) (error : CarrierError) : IO Unit := do
  for command in commands do
    resolveServerCommandError push command error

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

private def ServerControl.takeCommands (control : ServerControl) : IO (List ServerCommand) :=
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
    IO (List (LeanIn.Task.Join (Except CarrierError Unit))) :=
  control.state.atomically do
    let state ← get
    let established := observation.status == .established
    let mut waiters : List (LeanIn.Task.Join (Except CarrierError Unit)) := []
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
  | resolved (result : Except CarrierError Unit)
  | parked

private def ServerControl.registerEstablished (control : ServerControl) (connId : Nat)
    (reply : LeanIn.Task.Join (Except CarrierError Unit)) : IO ServerWaiterOutcome :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure (.resolved (.error .handleClosed))
    | some (_, entry) =>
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
    (reply : LeanIn.Task.Join (Except CarrierError Unit)) : IO ServerWaiterOutcome :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure (.resolved (.error .handleClosed))
    | some (_, entry) =>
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
    IO CarrierError :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure .handleClosed
    | some (_, entry) =>
        if entry.active && (entry.observation.status == .closing ||
            entry.observation.status == .closed) then
          pure (.engine .connectionClosed)
        else pure .handleClosed

private def ServerControl.takeClosedWaiters (control : ServerControl) (connId : Nat) :
    IO (List (LeanIn.Task.Join (Except CarrierError Unit))) :=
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

private structure DeactivatedConnection where
  active : Bool := false
  establishedWaiters : List (LeanIn.Task.Join (Except CarrierError Unit)) := []
  closedWaiters : List (LeanIn.Task.Join (Except CarrierError Unit)) := []
  streamJoins : List (LeanIn.Task.Join (Except CarrierError Quic.StreamId)) := []
  readJoins : List (LeanIn.Task.Join (Except CarrierError ReadResult)) := []
  locals : List StreamLocal := []

private def ServerControl.deactivateConnection (control : ServerControl) (connId : Nat) :
    IO DeactivatedConnection :=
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
                            streams := ({} : StreamSideState) })
              state.connections }
          pure
            { active := true
              establishedWaiters := entry.establishedWaiters
              closedWaiters := entry.closedWaiters
              streamJoins := waits.pendingAccepts
              readJoins := waits.pendingReads.map (fun r => r.reply)
              locals := waits.locals.map Prod.snd }

private inductive AcceptOutcome where
  | queued (connId : Nat)
  | parked

private def ServerControl.acceptOrPark (control : ServerControl)
    (reply : LeanIn.Task.Join (Except CarrierError Nat)) : IO AcceptOutcome :=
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
    IO (Option (LeanIn.Task.Join (Except CarrierError Nat))) :=
  control.state.atomically do
    let state ← get
    match state.acceptWaiters with
    | reply :: rest =>
        set { state with acceptWaiters := rest }
        pure (some reply)
    | [] =>
        set { state with pendingAccepts := state.pendingAccepts ++ [connId] }
        pure none

private def ServerControl.failAll (control : ServerControl) (error : CarrierError) :
    IO WaiterGroups :=
  control.state.atomically do
    let state ← get
    let mut groups : WaiterGroups := {}
    groups := { groups with connectionJoins := state.acceptWaiters }
    for (_, entry) in state.connections do
      groups := { groups with
        unitJoins := groups.unitJoins ++ entry.establishedWaiters ++ entry.closedWaiters
        streamJoins := groups.streamJoins ++ entry.streams.pendingAccepts
        readJoins := groups.readJoins ++ entry.streams.pendingReads.map (fun r => r.reply)
        locals := groups.locals ++ entry.streams.locals.map Prod.snd }
    for command in state.commands do
      match command with
      | .accept reply => groups := { groups with connectionJoins := groups.connectionJoins ++ [reply] }
      | .close reply => groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .waitEstablished _ reply => groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .waitClosed _ reply => groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .closeConnection _ _ _ _ reply =>
          groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .stopConnection _ reply => groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .openStream _ _ reply => groups := { groups with streamJoins := groups.streamJoins ++ [reply] }
      | .acceptStream _ reply => groups := { groups with streamJoins := groups.streamJoins ++ [reply] }
      | .flushStream _ _ reply => groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .finishStream _ _ reply => groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .resetStream _ _ _ reply => groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .stopSending _ _ _ reply => groups := { groups with unitJoins := groups.unitJoins ++ [reply] }
      | .readStream _ _ _ reply => groups := { groups with readJoins := groups.readJoins ++ [reply] }
    set { state with
      stopped := true
      failure := some error
      commands := []
      stop? := none
      connections := deactivateEntries state.connections
      pendingAccepts := []
      acceptWaiters := [] }
    pure groups

private def updateServerStreams (connId : Nat)
    (f : StreamSideState → StreamSideState) :
    List (Nat × ServerConnEntry) → List (Nat × ServerConnEntry)
  | [] => []
  | (id, entry) :: rest =>
      if id == connId then
        (id, { entry with streams := f entry.streams }) :: rest
      else
        (id, entry) :: updateServerStreams connId f rest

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
            (fun s => { s with locals := s.locals ++ [(sid, streamLocal)] })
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
    IO (Option StreamLocal × List (LeanIn.Task.Join (Except CarrierError ReadResult))) :=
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
            (fun s => { s with
              pendingReads := remaining
              resets := StreamSideState.appendCode s.resets sid code })
            state.connections }
        pure (streams.findLocal? sid, reads.map (fun item => item.reply))

private def ServerControl.recordStop (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) (code : Nat) :
    IO (Option StreamLocal × List (LeanIn.Task.Join (Except CarrierError ReadResult))) :=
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
            (fun s => { s with
              pendingReads := remaining
              stops := StreamSideState.appendCode s.stops sid code })
            state.connections }
        pure (streams.findLocal? sid, reads.map (fun item => item.reply))

private def ServerControl.addPendingRead (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) (maxBytes : Nat)
    (reply : LeanIn.Task.Join (Except CarrierError ReadResult)) : IO Unit :=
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
        (fun streams => { streams with
          pendingReads :=
            streams.pendingReads.filter (fun entry => !ids.contains entry.id) })
        state.connections }

private def ServerControl.addPendingAccept (control : ServerControl) (connId : Nat)
    (reply : LeanIn.Task.Join (Except CarrierError Quic.StreamId)) : IO Unit :=
  control.state.atomically do
    let state ← get
    set { state with
      connections := updateServerStreams connId
        (fun streams => { streams with
          pendingAccepts := streams.pendingAccepts ++ [reply] })
        state.connections }

private def ServerControl.pendingAcceptHead? (control : ServerControl) (connId : Nat) :
    IO (Option (LeanIn.Task.Join (Except CarrierError Quic.StreamId))) :=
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

private structure Counters where
  datagramsSent : Nat := 0
  datagramsReceived : Nat := 0
  bytesSent : Nat := 0
  bytesReceived : Nat := 0

private structure LoopRuntime (S : Type) where
  crypto : Quic.CryptoPrimitives
  handshake : Quic.Handshake S
  clock : LeanIn.Runtime.Clock
  endpoint : Endpoint
  control : Control

private structure ServerLoopRuntime (S : Type) where
  crypto : Quic.CryptoPrimitives
  handshake : Quic.Handshake S
  clock : LeanIn.Runtime.Clock
  endpoint : Endpoint
  control : ServerControl
  engineConfig : Quic.Connection.Engine.Config
  mintConnectionId : Nat → Quic.Bytes

private structure ServerConn (S : Type) where
  id : Nat
  driver : DriverState S
  counters : Counters

private def observationOf {S : Type} (driver : DriverState S) (counters : Counters) :
    ConnectionObservation :=
  { status := driver.state.status
    handshakeComplete := driver.state.handshakeComplete
    handshakeConfirmed := driver.state.handshakeConfirmed
    closeInfo := driver.state.closeInfo
    datagramsSent := counters.datagramsSent
    datagramsReceived := counters.datagramsReceived
    bytesSent := counters.bytesSent
    bytesReceived := counters.bytesReceived }

private structure StreamSignals where
  accepted : List Quic.StreamId := []
  datas : List (Quic.StreamId × Quic.Bytes × Bool) := []
  resets : List (Quic.StreamId × Nat) := []
  stops : List (Quic.StreamId × Nat) := []

private structure ProcessedActions where
  counters : Counters
  closed? : Option Quic.Connection.Engine.CloseInfo := none
  signals : StreamSignals := {}

private partial def processActionsAux {S : Type} (endpoint : Endpoint)
    (driver : DriverState S) (counters : Counters)
    (closed? : Option Quic.Connection.Engine.CloseInfo)
    (signals : StreamSignals)
    (actions : List Quic.Connection.Engine.Action) :
    LeanIn.Task.EAsync CarrierError ProcessedActions := do
  match actions with
  | [] => pure { counters := counters, closed? := closed?, signals := signals }
  | action :: rest =>
      match action with
      | .sendDatagram bytes =>
          match driver.peerAddr with
          | none =>
              throw (.endpoint "carrier has no peer address for sendDatagram")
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
      | .armTimer _ =>
          processActionsAux endpoint driver counters closed? signals rest

private def processActions {S : Type} (endpoint : Endpoint)
    (driver : DriverState S) (counters : Counters)
    (closed? : Option Quic.Connection.Engine.CloseInfo)
    (actions : List Quic.Connection.Engine.Action) :
    LeanIn.Task.EAsync CarrierError ProcessedActions :=
  processActionsAux endpoint driver counters closed? {} actions

private def applyClientSignals {S : Type} (rt : LoopRuntime S)
    (signals : StreamSignals) : LeanIn.Task.EAsync CarrierError Unit := do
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

private def publishObservation {S : Type} (rt : LoopRuntime S)
    (driver : DriverState S) (counters : Counters) :
    LeanIn.Task.EAsync CarrierError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO (rt.control.publishObservation (observationOf driver counters))
  liftIO (resolveAll push waiters (.ok ()))

private def failClientConnectionWaiters {S : Type} (rt : LoopRuntime S) :
    LeanIn.Task.EAsync CarrierError Unit := do
  let push ← sharedPushE
  let groups ← liftIO (rt.control.failConnectionWaiters)
  for streamLocal in groups.locals do
    liftIO (streamLocal.markConnectionClosed)
  let error : CarrierError := .engine .connectionClosed
  liftIO (resolveAll push groups.unitJoins (.error error))
  liftIO (resolveAllFor push groups.streamJoins (.error error))
  liftIO (resolveAllFor push groups.readJoins (.error error))

private def notifyClientClosed {S : Type} (rt : LoopRuntime S) :
    LeanIn.Task.EAsync CarrierError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO (rt.control.takeClosedWaiters)
  liftIO (resolveAll push waiters (.ok ()))

private def failLoop {S : Type} (rt : LoopRuntime S)
    (error : CarrierError) : LeanIn.Task.EAsync CarrierError Unit := do
  -- The original failure is what waiters receive; a close failure is not allowed to replace it.
  let _ ← captureNet rt.endpoint.close
  let push ← sharedPushE
  let groups ← liftIO (rt.control.failAll error)
  for streamLocal in groups.locals do
    liftIO (streamLocal.markClosed)
  liftIO (resolveAll push groups.unitJoins (.error error))
  liftIO (resolveAllFor push groups.streamJoins (.error error))
  liftIO (resolveAllFor push groups.readJoins (.error error))

private def applyClientEffects {S : Type} (rt : LoopRuntime S)
    (driver : DriverState S) (counters : Counters) (effects : Effects) :
    LeanIn.Task.EAsync CarrierError (Counters × StreamSignals) := do
  let processed ← processActions rt.endpoint driver counters none effects.actions
  applyClientSignals rt processed.signals
  publishObservation rt driver processed.counters
  if processed.closed?.isSome || driver.state.status == .closed then
    failClientConnectionWaiters rt
  if driver.state.status == .closed then
    notifyClientClosed rt
  pure (processed.counters, processed.signals)

private partial def processCommands {S : Type} (rt : LoopRuntime S)
    (driver : DriverState S) (counters : Counters) (commands : List Command) :
    LeanIn.Task.EAsync CarrierError (Option (DriverState S × Counters)) := do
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
          match Driver.step rt.crypto rt.handshake now driver event with
          | .error error =>
              let push ← sharedPushE
              liftIO (LeanIn.Task.Join.resolveFirst reply push
                (.error (mapEngineError error)))
              processCommands rt driver counters rest
          | .ok (driver', effects) =>
              let push ← sharedPushE
              let effectsResult ←
                try
                  let result ← applyClientEffects rt driver' counters effects
                  pure (.ok result : Except CarrierError (Counters × StreamSignals))
                catch error =>
                  pure (.error (error : CarrierError))
              match effectsResult with
              | .error error =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                  liftIO (resolveCommandsError push rest error)
                  throw error
              | .ok (counters', _) =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
                  processCommands rt driver' counters' rest
      | .shutdown reply =>
          let closeResult ← captureNet rt.endpoint.close
          let push ← sharedPushE
          let groups ← liftIO (rt.control.failAll .handleClosed)
          for streamLocal in groups.locals do
            liftIO (streamLocal.markClosed)
          liftIO (resolveAll push groups.unitJoins (.error .handleClosed))
          liftIO (resolveAllFor push groups.streamJoins (.error .handleClosed))
          liftIO (resolveAllFor push groups.readJoins (.error .handleClosed))
          let result : Except CarrierError Unit :=
            match closeResult with
            | .ok () => .ok ()
            | .error error => .error (.transport error)
          liftIO (LeanIn.Task.Join.resolveFirst reply push result)
          pure none
      | .openStream kind reply =>
          let now ← liftIO rt.clock.now
          match Driver.step rt.crypto rt.handshake now driver (.openStream kind) with
          | .error error =>
              let push ← sharedPushE
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error (mapEngineError error)))
              processCommands rt driver counters rest
          | .ok (driver', effects) =>
              let effectsResult ←
                try
                  let result ← applyClientEffects rt driver' counters effects
                  pure (.ok result : Except CarrierError (Counters × StreamSignals))
                catch error =>
                  pure (.error (error : CarrierError))
              match effectsResult with
              | .error error =>
                  let push ← sharedPushE
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                  liftIO (resolveCommandsError push rest error)
                  throw error
              | .ok (counters', signals) =>
                  let push ← sharedPushE
                  let result : Except CarrierError Quic.StreamId :=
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
          match ← liftIO (rt.control.streamTerminal sid) with
          | some (.reset code) =>
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error (.streamReset code)))
              processCommands rt driver counters rest
          | some (.stopped code) =>
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error (.streamStopped code)))
              processCommands rt driver counters rest
          | _ =>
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
                      match Driver.step rt.crypto rt.handshake now driver
                          (.writeStream sid data false) with
                      | .error error =>
                          liftIO (LeanIn.Task.Join.resolveFirst reply push
                            (.error (mapEngineError error)))
                          processCommands rt driver counters rest
                      | .ok (driver', effects) =>
                          let effectsResult ←
                            try
                              let result ← applyClientEffects rt driver' counters effects
                              pure (.ok result : Except CarrierError (Counters × StreamSignals))
                            catch error =>
                              pure (.error (error : CarrierError))
                          match effectsResult with
                          | .error error =>
                              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                              liftIO (resolveCommandsError push rest error)
                              throw error
                          | .ok (counters', _) =>
                              liftIO (streamLocal.clearFlush data)
                              liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
                              processCommands rt driver' counters' rest
      | .finishStream sid reply =>
          let push ← sharedPushE
          match ← liftIO (rt.control.streamTerminal sid) with
          | some (.reset code) =>
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error (.streamReset code)))
              processCommands rt driver counters rest
          | some (.stopped code) =>
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error (.streamStopped code)))
              processCommands rt driver counters rest
          | _ =>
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
                      match Driver.step rt.crypto rt.handshake now driver event with
                      | .error error =>
                          liftIO (LeanIn.Task.Join.resolveFirst reply push
                            (.error (mapEngineError error)))
                          processCommands rt driver counters rest
                      | .ok (driver', effects) =>
                          let effectsResult ←
                            try
                              let result ← applyClientEffects rt driver' counters effects
                              pure (.ok result : Except CarrierError (Counters × StreamSignals))
                            catch error =>
                              pure (.error (error : CarrierError))
                          match effectsResult with
                          | .error error =>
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
                  match Driver.step rt.crypto rt.handshake now driver
                      (.resetStream sid varint) with
                  | .error error =>
                      liftIO (LeanIn.Task.Join.resolveFirst reply push
                        (.error (mapEngineError error)))
                      processCommands rt driver counters rest
                  | .ok (driver', effects) =>
                      let effectsResult ←
                        try
                          let result ← applyClientEffects rt driver' counters effects
                          pure (.ok result : Except CarrierError (Counters × StreamSignals))
                        catch error =>
                          pure (.error (error : CarrierError))
                      match effectsResult with
                      | .error error =>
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
                  match Driver.step rt.crypto rt.handshake now driver
                      (.stopSending sid varint) with
                  | .error error =>
                      liftIO (LeanIn.Task.Join.resolveFirst reply push
                        (.error (mapEngineError error)))
                      processCommands rt driver counters rest
                  | .ok (driver', effects) =>
                      let effectsResult ←
                        try
                          let result ← applyClientEffects rt driver' counters effects
                          pure (.ok result : Except CarrierError (Counters × StreamSignals))
                        catch error =>
                          pure (.error (error : CarrierError))
                      match effectsResult with
                      | .error error =>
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
              match Driver.step rt.crypto rt.handshake now driver (.readStream sid maxBytes) with
              | .error error =>
                  let push ← sharedPushE
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error (mapEngineError error)))
                  processCommands rt driver counters rest
              | .ok (driver', effects) =>
                  let effectsResult ←
                    try
                      let result ← applyClientEffects rt driver' counters effects
                      pure (.ok result : Except CarrierError (Counters × StreamSignals))
                    catch error =>
                      pure (.error (error : CarrierError))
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

private partial def retryClientAccepts {S : Type} (rt : LoopRuntime S)
    (driver : DriverState S) (counters : Counters) (now : Quic.Time) :
    LeanIn.Task.EAsync CarrierError (DriverState S × Counters) := do
  match ← liftIO (rt.control.pendingAcceptHead?) with
  | none => pure (driver, counters)
  | some reply =>
      match Driver.step rt.crypto rt.handshake now driver .acceptStream with
      | .error error =>
          liftIO (rt.control.dropPendingAccept)
          let push ← sharedPushE
          liftIO (LeanIn.Task.Join.resolveFirst reply push (.error (mapEngineError error)))
          retryClientAccepts rt driver counters now
      | .ok (driver', effects) =>
          let (counters', signals) ← applyClientEffects rt driver' counters effects
          match signals.accepted with
          | sid :: _ =>
              liftIO (rt.control.dropPendingAccept)
              let push ← sharedPushE
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok sid))
              retryClientAccepts rt driver' counters' now
          | [] => pure (driver, counters)

private partial def retryClientReads {S : Type} (rt : LoopRuntime S)
    (driver : DriverState S) (counters : Counters) (now : Quic.Time)
    (pending : List PendingStreamRead) (resolvedIds : List Nat) :
    LeanIn.Task.EAsync CarrierError (DriverState S × Counters × List Nat) := do
  match pending with
  | [] => pure (driver, counters, resolvedIds)
  | entry :: rest =>
      match ← liftIO (rt.control.streamTerminal entry.sid) with
      | some result =>
          let push ← sharedPushE
          liftIO (LeanIn.Task.Join.resolveFirst entry.reply push (.ok result))
          retryClientReads rt driver counters now rest (entry.id :: resolvedIds)
      | none =>
          match Driver.step rt.crypto rt.handshake now driver
              (.readStream entry.sid entry.maxBytes) with
          | .error error =>
              let push ← sharedPushE
              liftIO (LeanIn.Task.Join.resolveFirst entry.reply push
                (.error (mapEngineError error)))
              retryClientReads rt driver counters now rest (entry.id :: resolvedIds)
          | .ok (driver', effects) =>
              let (counters', signals) ← applyClientEffects rt driver' counters effects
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

private def retryClientWaiters {S : Type} (rt : LoopRuntime S)
    (driver : DriverState S) (counters : Counters) (now : Quic.Time) :
    LeanIn.Task.EAsync CarrierError (DriverState S × Counters) := do
  let (driver, counters) ← retryClientAccepts rt driver counters now
  let pending ← liftIO (rt.control.pendingReadsSnapshot)
  let (driver, counters, resolvedIds) ←
    retryClientReads rt driver counters now pending []
  if !resolvedIds.isEmpty then
    liftIO (rt.control.removePendingReads resolvedIds)
  pure (driver, counters)

/-- Convert the engine's absolute nanosecond deadline into a millisecond delay relative to the
observed clock instant, rounded up so the carrier never wakes before the engine deadline. -/
private def deadlineOffset (now : Quic.Time) (deadline? : Option Quic.Time) :
    Option Std.Time.Millisecond.Offset :=
  deadline?.map fun deadline =>
    if deadline ≤ now then
      Std.Time.Millisecond.Offset.ofNat 0
    else
      let remaining := deadline - now
      Std.Time.Millisecond.Offset.ofNat ((remaining + 999_999) / 1_000_000)

/-- Client loop arms retained across select turns: a still-unconsumed submitted receive slot and a
still-unconsumed submitted mailbox-wake slot are re-armed unchanged after a losing timer or peer
arm, so no accepted receive is cancelled and no retained wake or datagram is consumed twice. -/
private structure ClientArms where
  recv? : Option (LeanIn.Runtime.Submitted
    (Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom)) := none
  mail? : Option (LeanIn.Runtime.Submitted
    LeanIn.Runtime.LaneHandoff.OwnerReady) := none

private inductive ClientArm where
  | received (result : Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom)
  | mailbox (ready : LeanIn.Runtime.LaneHandoff.OwnerReady)
  | deadline

private def ensureRecvArm {S : Type} (rt : LoopRuntime S) (arms : ClientArms) :
    LeanIn.Task.EAsync CarrierError ClientArms := do
  match arms.recv? with
  | some _ => pure arms
  | none =>
      let controls : LeanIn.Net.Udp.RecvFromControls :=
        { maxSize := 65536, deadline := none, stop := none }
      match ← captureEAsync
          (LeanIn.Runtime.Submitted.start (rt.endpoint.recvFromWith? rt.clock controls)) with
      | .ok slot => pure { arms with recv? := some slot }
      | .error refusal =>
          throw (.invalidConfiguration
            s!"client receive owner-lane arm refused: {reprStr refusal}")

private def ensureMailArm {S : Type} (rt : LoopRuntime S) (arms : ClientArms) :
    LeanIn.Task.EAsync CarrierError ClientArms := do
  match arms.mail? with
  | some _ => pure arms
  | none =>
      match ← captureEAsync
          (LeanIn.Runtime.Submitted.start
            (LeanIn.Runtime.LaneHandoff.Mpsc.awaitOwner rt.control.wake)) with
      | .ok slot => pure { arms with mail? := some slot }
      | .error refusal =>
          throw (.invalidConfiguration
            s!"client mailbox owner-lane arm refused: {reprStr refusal}")

mutual
  private partial def loopRun {S : Type} (rt : LoopRuntime S)
      (arms : ClientArms) (driver : DriverState S) (counters : Counters) :
      LeanIn.Task.EAsync CarrierError Unit := do
    let commands ← liftIO (do
      rt.control.drainWake
      rt.control.takeCommands)
    match ← processCommands rt driver counters commands with
    | none => pure ()
    | some (driver, counters) =>
        let now ← liftIO rt.clock.now
        let (driver, counters) ← retryClientWaiters rt driver counters now
        match driver.deadline with
        | some deadline =>
            if deadline ≤ now then
              advanceTimer rt arms driver counters now
            else
              parkOnce rt arms driver counters (some deadline)
        | none =>
            parkOnce rt arms driver counters none

  private partial def advanceTimer {S : Type} (rt : LoopRuntime S)
      (arms : ClientArms) (driver : DriverState S) (counters : Counters)
      (now : Quic.Time) :
      LeanIn.Task.EAsync CarrierError Unit := do
    match Driver.step rt.crypto rt.handshake now driver .timerExpired with
    | .error error => failLoop rt (.engine error)
    | .ok (driver', effects) =>
        let (counters', _) ← applyClientEffects rt driver' counters effects
        loopRun rt arms driver' counters'

  private partial def parkOnce {S : Type} (rt : LoopRuntime S)
      (arms : ClientArms) (driver : DriverState S) (counters : Counters)
      (deadline? : Option Quic.Time) :
      LeanIn.Task.EAsync CarrierError Unit := do
    let scheduleNow ← liftIO rt.clock.now
    match deadline? with
    | some deadline =>
        if deadline ≤ scheduleNow then
          loopRun rt arms driver counters
        else
          parkClientReceive rt arms driver counters deadline?
    | none => parkClientReceive rt arms driver counters none

  private partial def parkClientReceive {S : Type} (rt : LoopRuntime S)
      (arms : ClientArms) (driver : DriverState S) (counters : Counters)
      (deadline? : Option Quic.Time) :
      LeanIn.Task.EAsync CarrierError Unit := do
    let arms ← ensureRecvArm rt arms
    let arms ← ensureMailArm rt arms
    match arms.recv?, arms.mail? with
    | some recvSlot, some mailSlot =>
        let deadlineArms : List (LeanIn.Runtime.SelectArm ClientArm) :=
          match deadline? with
          | some deadline =>
              [LeanIn.Runtime.SelectArm.deadline rt.clock deadline ClientArm.deadline]
          | none => []
        let arm := LeanIn.Runtime.SelectArm.submitted recvSlot ClientArm.received
        let rest := LeanIn.Runtime.SelectArm.submitted mailSlot ClientArm.mailbox ::
          deadlineArms
        match ← captureEAsync (LeanIn.Runtime.selectOwner arm rest) with
        | .error refusal =>
            throw (.invalidConfiguration
              s!"client owner-lane select refused: {reprStr refusal}")
        | .ok outcome =>
            match outcome with
            | .received result =>
                -- The winning submitted receive is consumed once; the next park starts a fresh one.
                let arms : ClientArms := { arms with recv? := none }
                match result with
                | .ok received =>
                    let bytes := received.payload.toList
                    let counters := { counters with
                      datagramsReceived := counters.datagramsReceived + 1
                      bytesReceived := counters.bytesReceived + bytes.length }
                    let observeNow ← liftIO rt.clock.now
                    match Driver.step rt.crypto rt.handshake observeNow driver
                        (.receiveDatagram bytes) with
                    | .error _ =>
                        -- The engine refused the datagram without changing state; drop it and keep serving.
                        publishObservation rt driver counters
                        loopRun rt arms driver counters
                    | .ok (driver', effects) =>
                        let (counters', _) ← applyClientEffects rt driver' counters effects
                        loopRun rt arms driver' counters'
                | .error .deadline =>
                    let observeNow ← liftIO rt.clock.now
                    advanceTimer rt arms driver counters observeNow
                | .error .cancelled =>
                    loopRun rt arms driver counters
                | .error .closed =>
                    failLoop rt (.transport .closed)
                | .error error =>
                    failLoop rt (.transport error)
            | .mailbox ready =>
                -- The winning mailbox wake is consumed once; a fresh awaitOwner is submitted next park.
                let arms : ClientArms := { arms with mail? := none }
                match ready with
                | .work | .sealed => loopRun rt arms driver counters
                | .closed => failLoop rt .handleClosed
            | .deadline =>
                -- A losing deadline arm leaves both submitted arms running and retained unchanged.
                let observeNow ← liftIO rt.clock.now
                advanceTimer rt arms driver counters observeNow
    | _, _ =>
        throw (.invalidConfiguration "client owner-lane arms were not retained")
end

private partial def clientLoopWithCatch {S : Type} (rt : LoopRuntime S)
    (driver : DriverState S) (counters : Counters) :
    LeanIn.Task.EAsync CarrierError Unit := do
  try
    loopRun rt {} driver counters
  catch error =>
    failLoop rt (error : CarrierError)
  liftIO (LeanIn.Runtime.LaneHandoff.Mpsc.destroy rt.control.wake)

private def publishServerObservation {S : Type} (rt : ServerLoopRuntime S)
    (connId : Nat) (driver : DriverState S) (counters : Counters) :
    LeanIn.Task.EAsync CarrierError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO (rt.control.publishObservation connId (observationOf driver counters))
  liftIO (resolveAll push waiters (.ok ()))

private def failServerConnectionWaiters {S : Type} (rt : ServerLoopRuntime S)
    (connId : Nat) : LeanIn.Task.EAsync CarrierError Unit := do
  let push ← sharedPushE
  let groups ← liftIO (rt.control.failConnectionWaiters connId)
  for streamLocal in groups.locals do
    liftIO (streamLocal.markConnectionClosed)
  let error : CarrierError := .engine .connectionClosed
  liftIO (resolveAll push groups.unitJoins (.error error))
  liftIO (resolveAllFor push groups.streamJoins (.error error))
  liftIO (resolveAllFor push groups.readJoins (.error error))

private def notifyServerClosed {S : Type} (rt : ServerLoopRuntime S)
    (connId : Nat) : LeanIn.Task.EAsync CarrierError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO (rt.control.takeClosedWaiters connId)
  liftIO (resolveAll push waiters (.ok ()))

private def applyServerSignals {S : Type} (rt : ServerLoopRuntime S)
    (connId : Nat) (signals : StreamSignals) :
    LeanIn.Task.EAsync CarrierError Unit := do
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

private def applyServerEffects {S : Type} (rt : ServerLoopRuntime S)
    (connId : Nat) (driver : DriverState S) (counters : Counters) (effects : Effects) :
    LeanIn.Task.EAsync CarrierError (Counters × StreamSignals) := do
  let processed ← processActions rt.endpoint driver counters none effects.actions
  applyServerSignals rt connId processed.signals
  publishServerObservation rt connId driver processed.counters
  if processed.closed?.isSome || driver.state.status == .closed then
    failServerConnectionWaiters rt connId
  if driver.state.status == .closed then
    notifyServerClosed rt connId
  pure (processed.counters, processed.signals)

private def failServerLoop {S : Type} (rt : ServerLoopRuntime S)
    (error : CarrierError) : LeanIn.Task.EAsync CarrierError Unit := do
  let _ ← captureNet rt.endpoint.close
  let push ← sharedPushE
  let groups ← liftIO (rt.control.failAll error)
  for streamLocal in groups.locals do
    liftIO (streamLocal.markClosed)
  liftIO (resolveAll push groups.unitJoins (.error error))
  liftIO (resolveAllFor push groups.connectionJoins (.error error))
  liftIO (resolveAllFor push groups.streamJoins (.error error))
  liftIO (resolveAllFor push groups.readJoins (.error error))

/-- Replace one server connection in the active loop list, or remove it once its engine status
reaches the terminal closed state (its observation remains in the server control table). -/
private def replaceServerConn {S : Type} (conn : ServerConn S)
    (connections : List (ServerConn S)) : List (ServerConn S) :=
  if conn.driver.state.status == .closed then
    connections.filter fun current => current.id != conn.id
  else
    match connections with
    | [] => []
    | current :: rest =>
        if current.id == conn.id then conn :: rest
        else current :: replaceServerConn conn rest

private partial def processServerCommands {S : Type} (rt : ServerLoopRuntime S)
    (connections : List (ServerConn S)) (nextId : Nat)
    (commands : List ServerCommand) :
    LeanIn.Task.EAsync CarrierError (Option (List (ServerConn S) × Nat)) := do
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
          liftIO (resolveAll push groups.unitJoins (.error .handleClosed))
          liftIO (resolveAllFor push groups.connectionJoins (.error .handleClosed))
          liftIO (resolveAllFor push groups.streamJoins (.error .handleClosed))
          liftIO (resolveAllFor push groups.readJoins (.error .handleClosed))
          let result : Except CarrierError Unit :=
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
              match Driver.step rt.crypto rt.handshake now conn.driver event with
              | .error error =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push
                    (.error (mapEngineError error)))
                  processServerCommands rt connections nextId rest
              | .ok (driver', effects) =>
                  let effectsResult ←
                    try
                      let result ←
                        applyServerEffects rt connId driver' conn.counters effects
                      pure (.ok result : Except CarrierError (Counters × StreamSignals))
                    catch error =>
                      pure (.error (error : CarrierError))
                  match effectsResult with
                  | .error error =>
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
          match connections.find? (fun conn => conn.id == connId) with
          | none =>
              let error ← liftIO (rt.control.missingConnectionError connId)
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
              processServerCommands rt connections nextId rest
          | some _ =>
              let deactivated ← liftIO (rt.control.deactivateConnection connId)
              if !deactivated.active then
                liftIO (LeanIn.Task.Join.resolveFirst reply push (.error .handleClosed))
                processServerCommands rt connections nextId rest
              else
                for streamLocal in deactivated.locals do
                  liftIO (streamLocal.markClosed)
                liftIO (resolveAll push deactivated.establishedWaiters (.error .handleClosed))
                liftIO (resolveAll push deactivated.closedWaiters (.error .handleClosed))
                liftIO (resolveAllFor push deactivated.streamJoins (.error .handleClosed))
                liftIO (resolveAllFor push deactivated.readJoins (.error .handleClosed))
                liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
                let remaining := connections.filter (fun conn => conn.id != connId)
                processServerCommands rt remaining nextId rest
      | .openStream connId kind reply =>
          let push ← sharedPushE
          match connections.find? (fun conn => conn.id == connId) with
          | none =>
              let error ← liftIO (rt.control.missingConnectionError connId)
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
              processServerCommands rt connections nextId rest
          | some conn =>
              let now ← liftIO rt.clock.now
              match Driver.step rt.crypto rt.handshake now conn.driver (.openStream kind) with
              | .error error =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push
                    (.error (mapEngineError error)))
                  processServerCommands rt connections nextId rest
              | .ok (driver', effects) =>
                  let effectsResult ←
                    try
                      let result ← applyServerEffects rt connId driver' conn.counters effects
                      pure (.ok result : Except CarrierError (Counters × StreamSignals))
                    catch error =>
                      pure (.error (error : CarrierError))
                  match effectsResult with
                  | .error error =>
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                      liftIO (resolveServerCommandsError push rest error)
                      throw error
                  | .ok (counters', signals) =>
                      let result : Except CarrierError Quic.StreamId :=
                        match signals.accepted with
                        | sid :: _ => .ok sid
                        | [] => .error (.engine .invalidState)
                      liftIO (LeanIn.Task.Join.resolveFirst reply push result)
                      let connections' :=
                        replaceServerConn { conn with driver := driver', counters := counters' }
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
              match ← liftIO (rt.control.streamTerminal connId sid) with
              | some (.reset code) =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error (.streamReset code)))
                  processServerCommands rt connections nextId rest
              | some (.stopped code) =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error (.streamStopped code)))
                  processServerCommands rt connections nextId rest
              | _ =>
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
                          match Driver.step rt.crypto rt.handshake now conn.driver
                              (.writeStream sid data false) with
                          | .error error =>
                              liftIO (LeanIn.Task.Join.resolveFirst reply push
                                (.error (mapEngineError error)))
                              processServerCommands rt connections nextId rest
                          | .ok (driver', effects) =>
                              let effectsResult ←
                                try
                                  let result ←
                                    applyServerEffects rt connId driver' conn.counters effects
                                  pure (.ok result : Except CarrierError (Counters × StreamSignals))
                                catch error =>
                                  pure (.error (error : CarrierError))
                              match effectsResult with
                              | .error error =>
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
              match ← liftIO (rt.control.streamTerminal connId sid) with
              | some (.reset code) =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error (.streamReset code)))
                  processServerCommands rt connections nextId rest
              | some (.stopped code) =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error (.streamStopped code)))
                  processServerCommands rt connections nextId rest
              | _ =>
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
                          match Driver.step rt.crypto rt.handshake now conn.driver event with
                          | .error error =>
                              liftIO (LeanIn.Task.Join.resolveFirst reply push
                                (.error (mapEngineError error)))
                              processServerCommands rt connections nextId rest
                          | .ok (driver', effects) =>
                              let effectsResult ←
                                try
                                  let result ←
                                    applyServerEffects rt connId driver' conn.counters effects
                                  pure (.ok result : Except CarrierError (Counters × StreamSignals))
                                catch error =>
                                  pure (.error (error : CarrierError))
                              match effectsResult with
                              | .error error =>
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
                      match Driver.step rt.crypto rt.handshake now conn.driver
                          (.resetStream sid varint) with
                      | .error error =>
                          liftIO (LeanIn.Task.Join.resolveFirst reply push
                            (.error (mapEngineError error)))
                          processServerCommands rt connections nextId rest
                      | .ok (driver', effects) =>
                          let effectsResult ←
                            try
                              let result ←
                                applyServerEffects rt connId driver' conn.counters effects
                              pure (.ok result : Except CarrierError (Counters × StreamSignals))
                            catch error =>
                              pure (.error (error : CarrierError))
                          match effectsResult with
                          | .error error =>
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
                      match Driver.step rt.crypto rt.handshake now conn.driver
                          (.stopSending sid varint) with
                      | .error error =>
                          liftIO (LeanIn.Task.Join.resolveFirst reply push
                            (.error (mapEngineError error)))
                          processServerCommands rt connections nextId rest
                      | .ok (driver', effects) =>
                          let effectsResult ←
                            try
                              let result ←
                                applyServerEffects rt connId driver' conn.counters effects
                              pure (.ok result : Except CarrierError (Counters × StreamSignals))
                            catch error =>
                              pure (.error (error : CarrierError))
                          match effectsResult with
                          | .error error =>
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
                  match Driver.step rt.crypto rt.handshake now conn.driver
                      (.readStream sid maxBytes) with
                  | .error error =>
                      liftIO (LeanIn.Task.Join.resolveFirst reply push
                        (.error (mapEngineError error)))
                      processServerCommands rt connections nextId rest
                  | .ok (driver', effects) =>
                      let effectsResult ←
                        try
                          let result ← applyServerEffects rt connId driver' conn.counters effects
                          pure (.ok result : Except CarrierError (Counters × StreamSignals))
                        catch error =>
                          pure (.error (error : CarrierError))
                      match effectsResult with
                      | .error error =>
                          liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                          liftIO (resolveServerCommandsError push rest error)
                          throw error
                      | .ok (counters', signals) =>
                          match signals.datas.find? (fun entry => entry.1 == sid) with
                          | some (_, data, fin) =>
                              if data.length > 0 || fin || maxBytes == 0 then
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

private def serverRoutes {S : Type} (connections : List (ServerConn S)) : List LocalCid :=
  let indices := List.range connections.length
  indices.flatMap fun index =>
    match connections[index]? with
    | none => []
    | some conn => routeEntries index conn.driver.state

private def serverDeadline {S : Type} (connections : List (ServerConn S)) : Option Quic.Time :=
  connections.foldl
    (fun best conn =>
      match best, conn.driver.deadline with
      | none, deadline => deadline
      | deadline, none => deadline
      | some a, some b => some (min a b))
    none

private partial def retryServerConnAccepts {S : Type} (rt : ServerLoopRuntime S)
    (conn : ServerConn S) (now : Quic.Time) :
    LeanIn.Task.EAsync CarrierError (ServerConn S) := do
  match ← liftIO (rt.control.pendingAcceptHead? conn.id) with
  | none => pure conn
  | some reply =>
      match Driver.step rt.crypto rt.handshake now conn.driver .acceptStream with
      | .error error =>
          liftIO (rt.control.dropPendingAccept conn.id)
          let push ← sharedPushE
          liftIO (LeanIn.Task.Join.resolveFirst reply push (.error (mapEngineError error)))
          retryServerConnAccepts rt conn now
      | .ok (driver', effects) =>
          let (counters', signals) ←
            applyServerEffects rt conn.id driver' conn.counters effects
          match signals.accepted with
          | sid :: _ =>
              liftIO (rt.control.dropPendingAccept conn.id)
              let push ← sharedPushE
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok sid))
              retryServerConnAccepts rt
                { conn with driver := driver', counters := counters' } now
          | [] => pure conn

private partial def retryServerConnReads {S : Type} (rt : ServerLoopRuntime S)
    (conn : ServerConn S) (now : Quic.Time)
    (pending : List PendingStreamRead) (resolvedIds : List Nat) :
    LeanIn.Task.EAsync CarrierError (ServerConn S × List Nat) := do
  match pending with
  | [] => pure (conn, resolvedIds)
  | entry :: rest =>
      match ← liftIO (rt.control.streamTerminal conn.id entry.sid) with
      | some result =>
          let push ← sharedPushE
          liftIO (LeanIn.Task.Join.resolveFirst entry.reply push (.ok result))
          retryServerConnReads rt conn now rest (entry.id :: resolvedIds)
      | none =>
          match Driver.step rt.crypto rt.handshake now conn.driver
              (.readStream entry.sid entry.maxBytes) with
          | .error error =>
              let push ← sharedPushE
              liftIO (LeanIn.Task.Join.resolveFirst entry.reply push
                (.error (mapEngineError error)))
              retryServerConnReads rt conn now rest (entry.id :: resolvedIds)
          | .ok (driver', effects) =>
              let (counters', signals) ←
                applyServerEffects rt conn.id driver' conn.counters effects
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

private partial def retryServerWaiters {S : Type} (rt : ServerLoopRuntime S)
    (connections : List (ServerConn S)) (now : Quic.Time) :
    LeanIn.Task.EAsync CarrierError (List (ServerConn S)) := do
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

mutual
  private partial def serverLoopRun {S : Type} (rt : ServerLoopRuntime S)
      (connections : List (ServerConn S)) (nextId : Nat) :
      LeanIn.Task.EAsync CarrierError Unit := do
    let commands ← liftIO (rt.control.takeCommands)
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
            serverParkOnce rt connections nextId (serverDeadline connections)

  private partial def advanceServerTimers {S : Type} (rt : ServerLoopRuntime S)
      (connections : List (ServerConn S)) (now : Quic.Time) :
      LeanIn.Task.EAsync CarrierError (List (ServerConn S)) := do
    match connections with
    | [] => pure []
    | conn :: rest =>
        let rest' ← advanceServerTimers rt rest now
        match conn.driver.deadline with
        | some deadline =>
            if deadline ≤ now then
              match Driver.step rt.crypto rt.handshake now conn.driver .timerExpired with
              | .error error => throw (.engine error)
              | .ok (driver', effects) =>
                  let (counters', _) ←
                    applyServerEffects rt conn.id driver' conn.counters effects
                  if driver'.state.status == .closed then pure rest'
                  else pure ({ conn with driver := driver', counters := counters' } :: rest')
            else pure (conn :: rest')
        | none => pure (conn :: rest')

  private partial def serverParkOnce {S : Type} (rt : ServerLoopRuntime S)
      (connections : List (ServerConn S)) (nextId : Nat)
      (deadline? : Option Quic.Time) :
      LeanIn.Task.EAsync CarrierError Unit := do
    let scheduleNow ← liftIO rt.clock.now
    match deadline? with
    | some deadline =>
        if deadline ≤ scheduleNow then
          serverLoopRun rt connections nextId
        else
          serverParkReceive rt connections nextId scheduleNow deadline?
    | none => serverParkReceive rt connections nextId scheduleNow none

  private partial def serverParkReceive {S : Type} (rt : ServerLoopRuntime S)
      (connections : List (ServerConn S)) (nextId : Nat) (now : Quic.Time)
      (deadline? : Option Quic.Time) :
      LeanIn.Task.EAsync CarrierError Unit := do
    let stop ← liftIO newStopTask
    let parked ← liftIO (rt.control.installStop stop)
    if !parked then
      serverLoopRun rt connections nextId
    else
      let controls : LeanIn.Net.Udp.RecvFromControls :=
        { maxSize := 65536, deadline := deadlineOffset now deadline?, stop := some stop }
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
      | .error .closed => failServerLoop rt (.transport .closed)
      | .error error => failServerLoop rt (.transport error)

  private partial def handleServerDatagram {S : Type} (rt : ServerLoopRuntime S)
      (connections : List (ServerConn S)) (nextId : Nat)
      (received : LeanIn.Net.Udp.RecvFrom) (now : Quic.Time) :
      LeanIn.Task.EAsync CarrierError (List (ServerConn S) × Nat) := do
    let bytes := received.payload.toList
    let routes := serverRoutes connections
    match resolveRoute bytes routes with
    | .drop _ => pure (connections, nextId)
    | .existing index =>
        match connections[index]? with
        | none => pure (connections, nextId)
        | some conn =>
            if conn.driver.state.status == .closed then
              -- A closed server connection absorbs no further datagrams and leaves no trace.
              pure (connections, nextId)
            else
              let counters := { conn.counters with
                datagramsReceived := conn.counters.datagramsReceived + 1
                bytesReceived := conn.counters.bytesReceived + bytes.length }
              match Driver.step rt.crypto rt.handshake now conn.driver
                  (.receiveDatagram bytes) with
              | .error _ =>
                  -- The engine refused the datagram without changing state; keep serving.
                  publishServerObservation rt conn.id conn.driver counters
                  pure (replaceServerConn { conn with counters := counters } connections, nextId)
              | .ok (driver', effects) =>
                  let (counters', _) ←
                    applyServerEffects rt conn.id driver' counters effects
                  pure (replaceServerConn
                    { conn with driver := driver', counters := counters' } connections, nextId)
    | .newConnection dcid _scid =>
        let connId := nextId
        let localCid := rt.mintConnectionId connId
        if routes.any (fun entry => entry.connectionId == localCid) then
          throw (.invalidConfiguration
            "minted connection ID duplicates an active connection ID")
        let config := connectionConfigForInitial rt.engineConfig dcid localCid
        match Driver.create config rt.crypto rt.handshake (some received.source) with
        | .error error => throw (.engine error)
        | .ok (driver0, effects0) =>
            let baseCounters : Counters :=
              { datagramsReceived := 1, bytesReceived := bytes.length }
            match Driver.step rt.crypto rt.handshake now driver0 (.receiveDatagram bytes) with
            | .error _ =>
                -- A newly minted connection whose first datagram is refused is discarded and
                -- the datagram is dropped without registering a route or accepting a connection.
                pure (connections, nextId + 1)
            | .ok (driver', effects) =>
                let actions := effects0.actions ++ effects.actions
                let processed ←
                  processActions rt.endpoint driver' baseCounters none actions
                let conn : ServerConn S :=
                  { id := connId, driver := driver', counters := processed.counters }
                let obs := observationOf driver' processed.counters
                liftIO (rt.control.registerConnection connId obs)
                applyServerSignals rt connId processed.signals
                publishServerObservation rt connId driver' processed.counters
                if processed.closed?.isSome || driver'.state.status == .closed then
                  failServerConnectionWaiters rt connId
                if driver'.state.status == .closed then
                  notifyServerClosed rt connId
                let push ← sharedPushE
                match ← liftIO (rt.control.offerConnection connId) with
                | some reply =>
                    liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok connId))
                | none => pure ()
                pure (connections ++ [conn], nextId + 1)
end

private partial def serverLoopWithCatch {S : Type} (rt : ServerLoopRuntime S) :
    LeanIn.Task.EAsync CarrierError Unit := do
  try
    serverLoopRun rt [] 0
  catch error =>
    failServerLoop rt (error : CarrierError)

/-- Start a client carrier over the supplied endpoint or a newly opened pinned LeanIn client.
The returned handle is opaque; the loop runs as a child task on the calling owner lane. This is
the module boundary helper behind `Client.start` and `Client.startWithEndpoint`. -/
def startClientCarrier {S : Type} (config : ClientConfig S)
    (supplied : Option Endpoint) : LeanIn.Task.EAsync CarrierError ConnectionHandle := do
  let ownerRoute? ← LeanIn.Task.EAsync.ofAsync (captureOwnerWake? :
    LeanIn.Task.Async
      (Option (LeanIn.Task.Item → BaseIO LeanIn.Sched.Executor.PinnedAdmission)))
  let ownerPush ← match ownerRoute? with
    | some push => pure push
    | none =>
        throw (.invalidConfiguration "client carrier requires a recorded owner wake route")
  let endpoint ←
    match supplied with
    | some endpoint => pure endpoint
    | none =>
        match ← captureNet (LeanIn.Net.Udp.PinnedClient.«open» config.bindAddr) with
        | .ok client => pure (Endpoint.pinnedClient client)
        | .error error => throw (.transport error)
  let address ←
    try
      liftIOEndpoint endpoint.localAddr
    catch error =>
      let _ ← captureNet endpoint.close
      throw (error : CarrierError)
  let (driver, effects) ←
    match Driver.create config.engineConfig config.crypto config.handshake
        (some config.remoteAddr) with
    | .ok result => pure result
    | .error error =>
        let _ ← captureNet endpoint.close
        throw (.engine error)
  let wake ←
    match ← captureIO (LeanIn.Runtime.LaneHandoff.Mpsc.new 1 1) with
    | .ok wake => pure wake
    | .error error =>
        let _ ← captureNet endpoint.close
        throw (.invalidConfiguration
          s!"client wake mailbox allocation failed: {error}")
  match ← captureIO (LeanIn.Runtime.LaneHandoff.Mpsc.attachOwner wake
      { ownerPush := some ownerPush, fallback := fun _ => pure () }) with
  | .ok () => pure ()
  | .error error =>
      let _ ← captureNet endpoint.close
      let _ ← captureIO (LeanIn.Runtime.LaneHandoff.Mpsc.destroy wake)
      throw (.invalidConfiguration
        s!"client wake mailbox attach failed: {error}")
  let control ← liftIO (Control.new wake)
  let rt : LoopRuntime S :=
    { crypto := config.crypto
      handshake := config.handshake
      clock := config.clock
      endpoint := endpoint
      control := control }
  let initial ←
    try
      processActions rt.endpoint driver {} none effects.actions
    catch error =>
      let _ ← captureNet endpoint.close
      let _ ← captureIO (LeanIn.Runtime.LaneHandoff.Mpsc.destroy wake)
      throw (error : CarrierError)
  let counters := initial.counters
  liftIO (control.setObservation (observationOf driver counters))
  let handle := ConnectionHandle.ofImpl
    { backend := .client control, address := address }
  let _ ← LeanIn.Task.MonadAsync.spawn (clientLoopWithCatch rt driver counters)
  pure handle

namespace ConnectionHandle

/-- The bound local address of this connection's endpoint. -/
def localAddr (handle : ConnectionHandle) : IO Std.Net.SocketAddress :=
  pure (toImpl handle).address

/-- Read-only snapshot of this connection's protocol status and carrier counters. -/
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
Fails with the loop's typed error if the carrier stops before establishment. -/
def waitEstablished (handle : ConnectionHandle) : LeanIn.Task.EAsync CarrierError Unit := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except CarrierError Unit)))
  let push ← sharedPushE
  match (toImpl handle).backend with
  | .client control =>
      liftIO (control.enqueue (.waitEstablished reply) push)
  | .server control connId =>
      liftIO (control.enqueue (.waitEstablished connId reply) push)
  awaitResult reply

/-- Request a transport connection close with error code `code` and `reason`, mapping to the
engine `close` event. The engine sends its CONNECTION_CLOSE frame (when a usable packet space
exists), records local close information, enters the closing state, and starts the closing drain
timer; the returned result is `.ok ()` once the close frame has been emitted. Stream operations
and further close requests are refused with `CarrierError.engine .connectionClosed`; use
`waitClosed` to await the terminal closed state. -/
def close (handle : ConnectionHandle) (code : Nat) (reason : Quic.Bytes := []) :
    LeanIn.Task.EAsync CarrierError Unit := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except CarrierError Unit)))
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
def closeApplication (handle : ConnectionHandle) (code : Nat) (reason : Quic.Bytes := []) :
    LeanIn.Task.EAsync CarrierError Unit := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except CarrierError Unit)))
  let push ← sharedPushE
  match (toImpl handle).backend with
  | .client control =>
      liftIO (control.enqueue (.closeConnection true code reason reply) push)
  | .server control connId =>
      liftIO (control.enqueue (.closeConnection connId true code reason reply) push)
  awaitResult reply

/-- Wait until this connection's engine status reaches the terminal closed state: after a
local close's closing drain deadline expires, or immediately after a peer close frame or idle
timeout closes the connection. The resolved observation carries the recorded close information.
Fails with the loop's typed error if the carrier stops before the connection closes. -/
def waitClosed (handle : ConnectionHandle) : LeanIn.Task.EAsync CarrierError Unit := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except CarrierError Unit)))
  let push ← sharedPushE
  match (toImpl handle).backend with
  | .client control =>
      liftIO (control.enqueue (.waitClosed reply) push)
  | .server control connId =>
      liftIO (control.enqueue (.waitClosed connId reply) push)
  awaitResult reply

/-- Stop the carrier loop and close its endpoint, waiting for the loop to finish. On a
client connection this stops the client carrier; on a server-accepted connection it removes that
connection from the server loop without closing the shared endpoint. Pending waiters, including
`waitClosed`, are failed with `handleClosed`. -/
def shutdown (handle : ConnectionHandle) : LeanIn.Task.EAsync CarrierError Unit := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except CarrierError Unit)))
  let push ← sharedPushE
  match (toImpl handle).backend with
  | .client control =>
      liftIO (control.enqueue (.shutdown reply) push)
  | .server control connId =>
      liftIO (control.enqueue (.stopConnection connId reply) push)
  awaitResult reply

private def makeStreamHandle (backend : ConnBackend) (sid : Quic.StreamId) :
    LeanIn.Task.EAsync CarrierError StreamHandle := do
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
`MAX_STREAMS` credit) is returned as a typed `CarrierError.engine`. -/
def openStream (handle : ConnectionHandle) (kind : Quic.StreamType) :
    LeanIn.Task.EAsync CarrierError StreamHandle := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except CarrierError Quic.StreamId)))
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
    LeanIn.Task.EAsync CarrierError StreamHandle := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except CarrierError Quic.StreamId)))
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
network until `flush`; the buffer is local to the handle. Refuses a locally closed handle, or
a peer reset/stop notification with its typed error code. -/
def write (handle : StreamHandle) (bytes : Quic.Bytes) :
    LeanIn.Task.EAsync CarrierError Unit := do
  match ← liftIO ((toImpl handle).streamLocal.write bytes) with
  | .ok () => pure ()
  | .error error => throw error

/-- Submit the buffered bytes with an engine `writeStream` (`fin = false`) event and clear the
submitted prefix only when the engine accepts it. The owner-lane loop takes the buffer snapshot
when it processes the queued command, so overlapping flushes serialize and the bytes are
submitted once; an empty buffer is a successful no-op, and a refused submission leaves the
buffer intact so the caller may retry. -/
def flush (handle : StreamHandle) : LeanIn.Task.EAsync CarrierError Unit := do
  let impl := toImpl handle
  match ← liftIO impl.streamLocal.precheck with
  | .error error => throw error
  | .ok () =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except CarrierError Unit)))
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
buffer submits the engine `finishStream` event. Refuses a locally closed handle or a peer
reset/stop notification with its typed error code. A refused submission leaves the buffer
intact so the caller may retry. -/
def finish (handle : StreamHandle) : LeanIn.Task.EAsync CarrierError Unit := do
  let impl := toImpl handle
  match ← liftIO impl.streamLocal.precheck with
  | .error error => throw error
  | .ok () =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except CarrierError Unit)))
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
def reset (handle : StreamHandle) (code : Nat) : LeanIn.Task.EAsync CarrierError Unit := do
  let impl := toImpl handle
  match ← liftIO impl.streamLocal.precheck with
  | .error error => throw error
  | .ok () =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except CarrierError Unit)))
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
def stopSending (handle : StreamHandle) (code : Nat) : LeanIn.Task.EAsync CarrierError Unit := do
  let impl := toImpl handle
  match ← liftIO impl.streamLocal.precheck with
  | .error error => throw error
  | .ok () =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except CarrierError Unit)))
      let push ← sharedPushE
      match impl.backend with
      | .client control =>
          liftIO (control.enqueue (.stopSending impl.id code reply) push)
      | .server control connId =>
          liftIO (control.enqueue (.stopSending connId impl.id code reply) push)
      awaitResult reply

/-- Read up to `maxBytes` contiguous bytes from this stream. Waits while no data, FIN, reset,
or stop-sending outcome is available (a zero-byte bound returns the current engine read result
immediately). Consumed bytes advance the engine's receive credit frames. -/
def read (handle : StreamHandle) (maxBytes : Nat) :
    LeanIn.Task.EAsync CarrierError ReadResult := do
  let impl := toImpl handle
  match ← liftIO (impl.streamLocal.readPrecheck) with
  | .error error => throw error
  | .ok (some result) => pure result
  | .ok none =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except CarrierError ReadResult)))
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
`CarrierError.handleClosed`. -/
def close (handle : StreamHandle) : LeanIn.Task.EAsync CarrierError Unit := do
  liftIO ((toImpl handle).streamLocal.close)

end StreamHandle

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

/-- Start a server carrier over the supplied endpoint or a newly opened pinned LeanIn client.
The returned server handle is opaque; the loop runs as a child task on the calling owner lane. -/
def startServerCarrier {S : Type} (config : ServerConfig S)
    (supplied : Option Endpoint) : LeanIn.Task.EAsync CarrierError ServerHandle := do
  if config.engineConfig.role != .server then
    throw (.invalidConfiguration "server engine config role must be .server")
  let endpoint ←
    match supplied with
    | some endpoint => pure endpoint
    | none =>
        match ← captureNet (LeanIn.Net.Udp.PinnedClient.«open» config.bindAddr) with
        | .ok client => pure (Endpoint.pinnedClient client)
        | .error error => throw (.transport error)
  let address ←
    try
      liftIOEndpoint endpoint.localAddr
    catch error =>
      let _ ← captureNet endpoint.close
      throw (error : CarrierError)
  let control ← liftIO ServerControl.new
  let rt : ServerLoopRuntime S :=
    { crypto := config.crypto
      handshake := config.handshake
      clock := config.clock
      endpoint := endpoint
      control := control
      engineConfig := config.engineConfig
      mintConnectionId := config.mintConnectionId }
  let server := ServerHandle.ofImpl { control := control, address := address }
  let _ ← LeanIn.Task.MonadAsync.spawn (serverLoopWithCatch rt)
  pure server

namespace ServerHandle

/-- The bound local address of this server's endpoint. -/
def localAddr (handle : ServerHandle) : IO Std.Net.SocketAddress :=
  pure (toImpl handle).address

/-- Wait for the next server connection created by an accepted version-1 Initial, returning its
opaque connection handle. Fails with `handleClosed` if the server stops first. -/
def acceptConnection (handle : ServerHandle) :
    LeanIn.Task.EAsync CarrierError ConnectionHandle := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except CarrierError Nat)))
  let push ← sharedPushE
  let impl := toImpl handle
  liftIO (impl.control.enqueue (.accept reply) push)
  let connId ← awaitResult reply
  pure (ConnectionHandle.ofImpl
    { backend := .server impl.control connId, address := impl.address })

/-- Stop the server loop and close its endpoint, waiting for the loop to finish. Pending accepts,
connection waiters, and queued commands fail with `handleClosed`; the first call closes the
endpoint and a second call fails with `handleClosed`. -/
def close (handle : ServerHandle) : LeanIn.Task.EAsync CarrierError Unit := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except CarrierError Unit)))
  let push ← sharedPushE
  liftIO ((toImpl handle).control.enqueue (.close reply) push)
  awaitResult reply

end ServerHandle

end LeaninQuic
