import QuicDriver.Types
import QuicDriver.Bridge
import QuicDriver.Session
import QuicDriver.Stream
import QuicDriver.ConnectedStream
import LeaninQuic.Endpoint
import LeaninQuic.Demux
import LeaninQuic.Driver
import LeanIn
import LeanIn.Net.Udp

/-!
# Server owner-lane loop and opaque handles

The server loop runs on the same LeanIn owner lane that opened its endpoint. Each iteration
drains queued server commands, advances due engine deadlines, or parks for transport and
operation work. When no parked read/open cancellation arm, retained receive arm, or retained
deadline arm is present, it parks one controlled receive with a fresh stop handle and the
earliest connection deadline; a command enqueued while parked cancels that stop handle, waking
the receive as `.cancelled`, and the loop drains commands without losing the wakeup. When parked
stop/deadline arms or retained owner-lane arms exist, the loop syncs the retained absolute
engine-deadline arm, ensures the retained `Submitted.start` receive, installs a retained
command-wake Join, and parks in `Runtime.selectOwner` over the submitted receive arm, command-wake
Join arm, deadline arm, and pending stop/deadline arms. In that branch a command enqueued while
parked resolves the command-wake Join (while an idle-park command cancels its stop handle), and a
losing arm leaves the retained receive and its accepted datagram intact for the next select, with
no loss. Datagram sends and endpoint closes happen only from this owner-lane loop.

The client path is delegated to `QuicDriver.Session`, whose owner-lane actor retains one UDP
receive, parks in `Runtime.selectOwner` over submitted receive, submitted mailbox-wake, and
absolute deadline arms with its strict owner wake route, and runs the deterministic turn seam.
The server loop drives one endpoint with a table of connections routed by destination
connection ID through `LeaninQuic.Demux`. Each connection's native TLS session is managed by its
`Bridge.Context` and freed exactly once when the connection reaches the closed state or the loop
tears it down.

`ConnectionHandle`, `ServerHandle`, and `StreamHandle` are opaque: their private implementations
wrap the session or server control, the bound local address, and one stream's local buffer and
lifecycle flags, with no public fields, constructor, or eliminator. Importing
`QuicDriver.ConnectedStream` here also makes the directional `readView` and `writeView`
dictionaries reachable through the package root without a separate root import.
-/

namespace QuicDriver

open StreamCore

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

private def sharedPushE :
    LeanIn.Task.EAsync DriverError (LeanIn.Task.Item → BaseIO Unit) :=
  LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.push

private def captureOwnerWake? :
    LeanIn.Task.Async
      (Option (LeanIn.Task.Item → BaseIO LeanIn.Sched.Executor.PinnedAdmission)) :=
  ⟨fun k ctx => k ctx.ownerWake? ctx⟩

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

/-- Waiter groups failed together when a server connection or loop stops. -/
private structure WaiterGroups where
  unitJoins : List (LeanIn.Task.Join (Except DriverError Unit)) := []
  connectionJoins : List (LeanIn.Task.Join (Except DriverError Nat)) := []
  streamJoins : List (LeanIn.Task.Join (Except DriverError Quic.StreamId)) := []
  openCompletions : List (Completion Quic.StreamId) := []
  readCompletions : List (Completion ReadBytesResult) := []
  readEntries : List PendingStreamRead := []
  locals : List (Quic.StreamId × StreamLocal) := []

private def resolveStreamGroups (push : LeanIn.Task.Item → BaseIO Unit)
    (groups : WaiterGroups) (error : DriverError) : IO Unit := do
  resolveAll push groups.unitJoins (.error error)
  resolveAllFor push groups.streamJoins (.error error)
  for completion in groups.openCompletions do
    Completion.deliver completion push (.error error)
  for completion in groups.readCompletions do
    Completion.deliver completion push (.error error)
  for entry in groups.readEntries do
    let result : Except DriverError ReadBytesResult ←
      match groups.locals.find? (fun item => item.1 == entry.sid) with
      | some (_, streamLocal) =>
          match ← StreamLocal.readPrecheck streamLocal entry.maxBytes with
          | .ok (some result) => pure (.ok (result : ReadBytesResult))
          | _ => pure (.error (error : DriverError))
      | none => pure (.error error)
    Completion.deliver entry.completion push result

private def resolveAllGroups (push : LeanIn.Task.Item → BaseIO Unit)
    (groups : WaiterGroups) (error : DriverError) : IO Unit := do
  resolveStreamGroups push groups error
  resolveAllFor push groups.connectionJoins (.error error)

/-- Engine stream notifications collected from one transition's action list. -/
private structure StreamSignals where
  accepted : List Quic.StreamId := []
  datas : List (Quic.StreamId × ByteArray × Bool) := []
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
                datas := signals.datas ++ [(sid, ByteArray.mk data.toArray, fin)] } rest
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

/-! ## Server control state -/

private def deadlineOffset (now : Quic.Time) (deadline? : Option Quic.Time) :
    Option Std.Time.Millisecond.Offset :=
  deadline?.map fun deadline =>
    if deadline ≤ now then
      Std.Time.Millisecond.Offset.ofNat 0
    else
      let remaining := deadline - now
      Std.Time.Millisecond.Offset.ofNat ((remaining + 999_999) / 1_000_000)

private def newStopTask : IO (LeanIn.Task.Task Unit) := do
  let cell ← LeanIn.Task.Join.new
  let token ← LeanIn.Task.Cancel.new
  pure (LeanIn.Task.Task.mk cell token)

private inductive ServerArm where
  | received (result : Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom)
  | commandWake
  | deadline
  | deadlineRefused (refusal : LeanIn.Runtime.OwnerArmRefusal)
  | readStop (connId : Nat) (id : Nat)
  | readDeadline (connId : Nat) (id : Nat)
  | openStop (connId : Nat) (token : Nat)
  | openDeadline (connId : Nat) (token : Nat)

private structure DeadlineArm where
  atNanos : Quic.Time
  slot : LeanIn.Runtime.Submitted (Except LeanIn.Runtime.OwnerArmRefusal Unit)
  cancelToken : IO.Ref (Option LeanIn.Task.Cancel)
  cancelled : IO.Ref Bool

private structure ServerArms where
  recv? : Option (LeanIn.Runtime.Submitted
    (Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom)) := none
  deadline? : Option DeadlineArm := none

private inductive ServerPendingArm where
  | readStop (connId : Nat) (id : Nat) (stop : LeanIn.Task.Task Unit)
  | openStop (connId : Nat) (token : Nat) (stop : LeanIn.Task.Task Unit)
  | readDeadline (connId : Nat) (id : Nat) (atNanos : Quic.Time)
  | openDeadline (connId : Nat) (token : Nat) (atNanos : Quic.Time)

private def pendingArmToSelect (clock : LeanIn.Runtime.Clock) (arm : ServerPendingArm) :
    LeanIn.Runtime.SelectArm ServerArm :=
  match arm with
  | .readStop connId id stop =>
      LeanIn.Runtime.SelectArm.cell stop.cell
        (fun _ => ServerArm.readStop connId id)
  | .openStop connId token stop =>
      LeanIn.Runtime.SelectArm.cell stop.cell
        (fun _ => ServerArm.openStop connId token)
  | .readDeadline connId id atNanos =>
      LeanIn.Runtime.SelectArm.deadline clock atNanos
        (ServerArm.readDeadline connId id)
  | .openDeadline connId token atNanos =>
      LeanIn.Runtime.SelectArm.deadline clock atNanos
        (ServerArm.openDeadline connId token)

private inductive ServerCommand where
  | accept (reply : LeanIn.Task.Join (Except DriverError Nat))
  | close (reply : LeanIn.Task.Join (Except DriverError Unit))
  | waitEstablished (connId : Nat) (reply : LeanIn.Task.Join (Except DriverError Unit))
  | waitClosed (connId : Nat) (reply : LeanIn.Task.Join (Except DriverError Unit))
  | closeConnection (connId : Nat) (application : Bool) (code : Nat)
      (reason : Quic.Bytes) (reply : LeanIn.Task.Join (Except DriverError Unit))
  | stopConnection (connId : Nat) (reply : LeanIn.Task.Join (Except DriverError Unit))
  | openStream (connId : Nat) (kind : Quic.StreamType) (token : Nat)
      (completion : Completion Quic.StreamId) (arm : CancelArm)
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
  | readStream (connId : Nat) (sid : Quic.StreamId) (maxBytes : Nat) (token : Nat)
      (completion : Completion ReadBytesResult) (arm : CancelArm)

private def resolveServerCommandError (push : LeanIn.Task.Item → BaseIO Unit)
    (command : ServerCommand) (error : DriverError) : IO Unit :=
  match command with
  | .accept reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .close reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .waitEstablished _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .waitClosed _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .closeConnection _ _ _ _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .stopConnection _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .openStream _ _ _ completion _ => Completion.deliver completion push (.error error)
  | .acceptStream _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .flushStream _ _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .finishStream _ _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .resetStream _ _ _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .stopSending _ _ _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .readStream _ _ _ _ completion _ => Completion.deliver completion push (.error error)

private def resolveServerCommandsError (push : LeanIn.Task.Item → BaseIO Unit)
    (commands : List ServerCommand) (error : DriverError) : IO Unit := do
  for command in commands do
    resolveServerCommandError push command error

private structure ServerConnEntry where
  active : Bool := true
  observation : ConnectionObservation := {}
  cancelArmRegistrations : Nat := 0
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
  wake? : Option (LeanIn.Task.Join Unit) := none
  stop? : Option (LeanIn.Task.Task Unit) := none
  connections : List (Nat × ServerConnEntry) := []
  pendingAccepts : List Nat := []
  acceptWaiters : List (LeanIn.Task.Join (Except DriverError Nat)) := []
  stopped : Bool := false
  failure : Option DriverError := none

private structure ServerControl where
  ownerLane : OwnerLane
  state : Std.Mutex ServerControlState
  arms : Std.Mutex ServerArms
  ownerPush : LeanIn.Task.Item → BaseIO Unit
  clock : LeanIn.Runtime.Clock
  maxSendBufferBytes : Nat
  maxPendingOpens : Nat

private inductive ServerEnqueueOutcome where
  | queued (wake? : Option (LeanIn.Task.Join Unit)) (stop? : Option (LeanIn.Task.Task Unit))
  | stopped (error : DriverError)

private def ServerControl.new (ownerLane : OwnerLane)
    (ownerPush : LeanIn.Task.Item → BaseIO Unit) (clock : LeanIn.Runtime.Clock)
    (maxSendBufferBytes : Nat) (maxPendingOpens : Nat) : IO ServerControl := do
  let state ← Std.Mutex.new ({} : ServerControlState)
  let arms ← Std.Mutex.new ({} : ServerArms)
  pure { ownerLane := ownerLane, state := state, arms := arms
         ownerPush := ownerPush, clock := clock
         maxSendBufferBytes := maxSendBufferBytes
         maxPendingOpens := maxPendingOpens }

private def ServerControl.enqueue (control : ServerControl) (command : ServerCommand) :
    IO Unit := do
  let outcome : ServerEnqueueOutcome ← control.state.atomically do
    let state ← get
    if state.stopped then
      pure (.stopped (state.failure.getD .handleClosed))
    else
      let wake? := state.wake?
      let stop? := state.stop?
      set { state with commands := state.commands ++ [command], wake? := none, stop? := none }
      pure (.queued wake? stop?)
  match outcome with
  | .stopped error => resolveServerCommandError control.ownerPush command error
  | .queued wake? stop? =>
      match wake? with
      | some join => LeanIn.Task.Join.resolveFirst join control.ownerPush ()
      | none => pure ()
      match stop? with
      | some stop => LeanIn.Task.Task.cancel stop control.ownerPush ()
      | none => pure ()
  pure ()

private def ServerControl.takeCommands (control : ServerControl) :
    IO (List ServerCommand) :=
  control.state.atomically do
    let state ← get
    let commands := state.commands
    set { state with commands := [], wake? := none }
    pure commands

private def ServerControl.commandsOrInstallWake (control : ServerControl)
    (fresh : LeanIn.Task.Join Unit) : IO (Option (LeanIn.Task.Join Unit)) :=
  control.state.atomically do
    let state ← get
    if !state.commands.isEmpty then pure none
    else
      match state.wake? with
      | some join => pure (some join)
      | none =>
          set { state with wake? := some fresh }
          pure (some fresh)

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

private def readServerArms (control : ServerControl) : IO ServerArms :=
  control.arms.atomically do pure (← get)

private def updateServerArms (control : ServerControl)
    (f : ServerArms → ServerArms) : IO Unit :=
  control.arms.atomically do
    modify fun current => f current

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
                    observation :=
                      { observation with
                          cancelArmRegistrations := entry.cancelArmRegistrations }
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
            openCompletions := AdmissionQueue.completions waits.pendingOpens
            readEntries := waits.pendingReads
            locals := waits.locals }
        set { state with
              connections := updateServerEntry connId
                (fun e => { e with
                              establishedWaiters := []
                              streams := { waits with
                                            pendingAccepts := []
                                            pendingReads := []
                                            pendingOpens := AdmissionQueue.empty } })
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
              openCompletions := AdmissionQueue.completions waits.pendingOpens
              readEntries := waits.pendingReads
              locals := waits.locals }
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
  openCompletions : List (Completion Quic.StreamId) := []
  readEntries : List PendingStreamRead := []
  locals : List (Quic.StreamId × StreamLocal) := []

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
              openCompletions := AdmissionQueue.completions waits.pendingOpens
              readEntries := waits.pendingReads
              locals := waits.locals }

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

private def ServerControl.pendingOpenCount (control : ServerControl) (connId : Nat) :
    IO Nat :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure 0
    | some (_, entry) => pure (AdmissionQueue.depth entry.streams.pendingOpens)

private def ServerControl.allocOpenToken (control : ServerControl) (connId : Nat) :
    IO Nat :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure 0
    | some (_, entry) =>
        let token := entry.streams.nextOpenToken
        set { state with
          connections := updateServerEntry connId
            (fun e => { e with streams := { e.streams with
              nextOpenToken := token + 1 } }) state.connections }
        pure token

private def ServerControl.enqueuePendingOpen (control : ServerControl) (connId : Nat)
    (token : Nat) (kind : Quic.StreamType)
    (completion : Completion Quic.StreamId) (arm : CancelArm) : IO Bool :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure false
    | some (_, entry) =>
        match AdmissionQueue.enqueueBounded entry.streams.pendingOpens
            control.maxPendingOpens
            { token := token, kind := kind, completion := completion, arm := arm } with
        | none => pure false
        | some queue =>
            let armInc :=
              (if arm.stop?.isSome then 1 else 0) +
              (if arm.deadlineAt?.isSome then 1 else 0)
            set { state with
              connections := updateServerEntry connId
                (fun e => { e with
                  cancelArmRegistrations := e.cancelArmRegistrations + armInc
                  streams := { e.streams with pendingOpens := queue } })
                state.connections }
            pure true

private def ServerControl.pendingOpenHead? (control : ServerControl) (connId : Nat) :
    IO (Option PendingOpen) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure none
    | some (_, entry) => pure (AdmissionQueue.head? entry.streams.pendingOpens)

private def ServerControl.dropPendingOpenHead (control : ServerControl) (connId : Nat) :
    IO Unit :=
  control.state.atomically do
    let state ← get
    set { state with
      connections := updateServerStreams connId
        (fun streams => { streams with
          pendingOpens := AdmissionQueue.dropHead streams.pendingOpens })
        state.connections }

private def ServerControl.takePendingOpen (control : ServerControl) (connId : Nat)
    (token : Nat) : IO (Option PendingOpen) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure none
    | some (_, entry) =>
        let (queue, found) := AdmissionQueue.removeToken entry.streams.pendingOpens token
        match found with
        | none => pure none
        | some entry' =>
            set { state with
              connections := updateServerEntry connId
                (fun e => { e with streams := { e.streams with pendingOpens := queue } })
                state.connections }
            pure (some entry')

private def ServerControl.pendingArms (control : ServerControl) :
    IO (List ServerPendingArm) :=
  control.state.atomically do
    let state ← get
    let mut stops : List ServerPendingArm := []
    let mut deadlines : List ServerPendingArm := []
    for (connId, entry) in state.connections do
      if entry.active then
        for readEntry in entry.streams.pendingReads do
          match readEntry.arm.stop? with
          | some stop => stops := stops ++ [.readStop connId readEntry.id stop]
          | none => pure ()
        for openEntry in AdmissionQueue.entries entry.streams.pendingOpens do
          match openEntry.arm.stop? with
          | some stop => stops := stops ++ [.openStop connId openEntry.token stop]
          | none => pure ()
        for readEntry in entry.streams.pendingReads do
          match readEntry.arm.deadlineAt? with
          | some atNanos =>
              deadlines := deadlines ++ [.readDeadline connId readEntry.id atNanos]
          | none => pure ()
        for openEntry in AdmissionQueue.entries entry.streams.pendingOpens do
          match openEntry.arm.deadlineAt? with
          | some atNanos =>
              deadlines := deadlines ++ [.openDeadline connId openEntry.token atNanos]
          | none => pure ()
    pure (stops ++ deadlines)

private def ServerControl.takePendingReadById (control : ServerControl) (connId : Nat)
    (id : Nat) : IO (Option PendingStreamRead) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (cid, _) => cid == connId) with
    | none => pure none
    | some (_, entry) =>
        match entry.streams.pendingReads.find? (fun item => item.id == id) with
        | none => pure none
        | some found =>
            set { state with
              connections := updateServerStreams connId
                (fun streams => { streams with
                  pendingReads := streams.pendingReads.filter (fun item => item.id != id) })
                state.connections }
            pure (some found)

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
        openCompletions :=
          groups.openCompletions ++ AdmissionQueue.completions entry.streams.pendingOpens
        readEntries := groups.readEntries ++ entry.streams.pendingReads
        locals := groups.locals ++ entry.streams.locals }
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
      | .openStream _ _ _ completion _ =>
          groups := { groups with openCompletions := groups.openCompletions ++ [completion] }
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
      | .readStream _ _ _ _ completion _ =>
          groups := { groups with readCompletions := groups.readCompletions ++ [completion] }
    set { state with
          stopped := true
          failure := some error
          commands := []
          wake? := none
          connections := deactivateEntries state.connections
          pendingAccepts := []
          acceptWaiters := [] }
    pure groups

private def ServerControl.registerStreamLocal (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) (streamLocal : StreamLocal) : IO (Option StreamLocal) := do
  let result ← control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure none
    | some (_, entry) =>
        let streams := entry.streams
        let registered ←
          match streams.findLocal? sid with
          | some existing => pure existing
          | none =>
              set { state with
                connections := updateServerStreams connId
                  (fun current => { current with
                    locals := current.locals ++ [(sid, streamLocal)] })
                  state.connections }
              pure streamLocal
        let idleTimedOut :=
          match entry.observation.closeInfo with
          | some info => info.source == Quic.Connection.Engine.CloseSource.idleTimeout
          | none => false
        pure (some (registered, streams.terminal? sid,
          streams.peerStopped? sid,
          !entry.active || state.stopped,
          entry.observation.status == .closing || entry.observation.status == .closed,
          idleTimedOut, streams.mirrorOf? sid))
  match result with
  | none => pure none
  | some (registered, codes, stoppedCode?, stopped, connectionClosed, idleTimedOut, mirror?) =>
      match mirror? with
      | some (unread, completeFin) => registered.seedRecv unread completeFin
      | none => pure ()
      match stoppedCode? with
      | some code => registered.markStopped code
      | none => pure ()
      if stopped then
        registered.markClosed
      else if connectionClosed then
        if idleTimedOut then registered.markIdleTimeout
        else registered.markConnectionClosed
      else
        match codes with
        | some (.reset code) => registered.markReset code
        | _ => pure ()
      pure (some registered)

private def ServerControl.streamTerminal (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) : IO (Option ReadBytesResult) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure none
    | some (_, entry) => pure (entry.streams.terminal? sid)

private def ServerControl.streamSendTerminal (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) : IO (Option ReadBytesResult) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure none
    | some (_, entry) => pure (entry.streams.sendTerminal? sid)

private def ServerControl.syncRecvMirrors {S : Type} (control : ServerControl)
    (connId : Nat) (engine : Quic.Connection.Engine.State S) (skipSids : List Quic.StreamId)
    (prescanned : List (Quic.StreamId × Array StreamCore.ChunkSlice) := []) :
    IO (List (Quic.StreamId × StreamLocal) ×
      List (Quic.StreamId × Array StreamCore.ChunkSlice × Bool)) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure ([], [])
    | some (_, entry) =>
        let (streams, updates) := entry.streams.syncMirrorsFromEngine engine skipSids
        let streams := streams.seedCompleteMirrors prescanned
        set { state with
          connections := updateServerStreams connId (fun _ => streams) state.connections }
        pure (streams.locals, updates)

private def ServerControl.preserveRecvMirrorsOnClose (control : ServerControl)
    (connId : Nat) : IO Unit :=
  control.state.atomically do
    let state ← get
    set { state with
      connections := updateServerStreams connId
        (fun streams => streams.preserveAllMirrors) state.connections }

private def ServerControl.streamLocal? (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) : IO (Option StreamLocal) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure none
    | some (_, entry) => pure (entry.streams.findLocal? sid)

private def ServerControl.recordReset (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) (code : Nat) : IO (Option StreamLocal) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure none
    | some (_, entry) =>
        let streams := entry.streams
        let preserved := streams.preserveMirror sid
        set { state with
          connections := updateServerStreams connId
            (fun current => { preserved with
              resets := StreamSideState.appendCode current.resets sid code })
            state.connections }
        pure (streams.findLocal? sid)

private def ServerControl.recordStop (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) (code : Nat) : IO (Option StreamLocal) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure none
    | some (_, entry) =>
        let streams := entry.streams
        set { state with
          connections := updateServerStreams connId
            (fun current => { current with
              stops := StreamSideState.appendCode current.stops sid code })
            state.connections }
        pure (streams.findLocal? sid)

private def ServerControl.addPendingRead (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) (maxBytes : Nat) (token : Nat)
    (completion : Completion ReadBytesResult) (arm : CancelArm) : IO Unit :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure ()
    | some _ =>
        let armInc :=
          (if arm.stop?.isSome then 1 else 0) +
          (if arm.deadlineAt?.isSome then 1 else 0)
        set { state with
          connections := updateServerEntry connId
            (fun entry =>
              let streams := entry.streams
              let id := streams.nextReadId
              { entry with
                  cancelArmRegistrations := entry.cancelArmRegistrations + armInc
                  streams := { streams with
                    nextReadId := id + 1
                    pendingReads := streams.pendingReads ++
                      [({ id := id, sid := sid, token := token,
                          maxBytes := maxBytes, completion := completion, arm := arm } :
                        PendingStreamRead)] } })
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
  outputPool : StreamCore.OutputBufferPool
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

private def retireServerDeadlineArm (control : ServerControl) : IO Unit := do
  let old? ← control.arms.atomically do
    let st ← get
    set { st with deadline? := none }
    pure st.deadline?
  match old? with
  | none => pure ()
  | some arm =>
      arm.cancelled.set true
      match ← arm.cancelToken.get with
      | some token => LeanIn.Task.Cancel.cancel token
      | none => pure ()

private def startServerDeadlineArm (rt : ServerLoopRuntime) (atNanos : Quic.Time) :
    LeanIn.Task.EAsync DriverError Unit := do
  let control := rt.control
  let clock := rt.clock
  let cancelToken ← liftIO (IO.mkRef (none : Option LeanIn.Task.Cancel))
  let cancelled ← liftIO (IO.mkRef false)
  let action : LeanIn.Task.Async (Except LeanIn.Runtime.OwnerArmRefusal Unit) :=
    ⟨fun k ctx => do
      cancelToken.set (some ctx.cancel)
      if ← cancelled.get then
        LeanIn.Task.Cancel.cancel ctx.cancel
      (LeanIn.Runtime.selectOwner
        (LeanIn.Runtime.SelectArm.deadline clock atNanos ServerArm.deadline) [] :
          LeanIn.Task.EAsync LeanIn.Runtime.OwnerArmRefusal ServerArm).step
        (fun result ctx' =>
          k (match result with
            | .ok _ => .ok ()
            | .error refusal => .error refusal) ctx') ctx⟩
  match ← captureEAsync (LeanIn.Runtime.Submitted.start action) with
  | .error refusal =>
      throw (.invalidConfiguration
        s!"server deadline owner-lane arm refused: {reprStr refusal}")
  | .ok slot =>
      liftIO (updateServerArms control fun current =>
        { current with
            deadline? := some
              { atNanos := atNanos, slot := slot,
                cancelToken := cancelToken, cancelled := cancelled } })

private def syncServerDeadlineArm (rt : ServerLoopRuntime)
    (deadline? : Option Quic.Time) : LeanIn.Task.EAsync DriverError Unit := do
  let arms ← liftIO (readServerArms rt.control)
  match deadline?, arms.deadline? with
  | none, none => pure ()
  | none, some _ => liftIO (retireServerDeadlineArm rt.control)
  | some atNanos, some arm =>
      if arm.atNanos == atNanos then
        pure ()
      else
        liftIO (retireServerDeadlineArm rt.control)
        startServerDeadlineArm rt atNanos
  | some atNanos, none => startServerDeadlineArm rt atNanos

private def ensureServerRecvArm (rt : ServerLoopRuntime) :
    LeanIn.Task.EAsync DriverError Unit := do
  let control := rt.control
  let arms ← liftIO (readServerArms control)
  match arms.recv? with
  | some _ => pure ()
  | none =>
      let controls : LeanIn.Net.Udp.RecvFromControls :=
        { maxSize := 65536, deadline := none, stop := none }
      match ← captureEAsync
          (LeanIn.Runtime.Submitted.start (rt.endpoint.recvFromWith? rt.clock controls)) with
      | .ok slot =>
          liftIO (updateServerArms control fun current => { current with recv? := some slot })
      | .error refusal =>
          throw (.invalidConfiguration
            s!"server receive owner-lane arm refused: {reprStr refusal}")

private def awaitServerRetainedReceive (rt : ServerLoopRuntime) :
    LeanIn.Task.EAsync DriverError Unit := do
  let cell? ← liftIO (rt.control.arms.atomically do
    let st ← get
    set { st with recv? := none }
    pure st.recv?)
  match cell? with
  | none => pure ()
  | some slot =>
      match ← captureEAsync (LeanIn.Runtime.selectOwner
          (LeanIn.Runtime.SelectArm.submitted slot ServerArm.received) []) with
      | .ok _ => pure ()
      | .error refusal =>
          throw (.invalidConfiguration
            s!"server receive owner-lane teardown refused: {reprStr refusal}")

private def publishServerObservation (rt : ServerLoopRuntime)
    (connId : Nat) (driver : LeaninQuic.DriverState Bridge.Trace) (counters : Counters) :
    LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  let pending ← liftIO (rt.control.pendingOpenCount connId)
  let waiters ← liftIO
    (rt.control.publishObservation connId (observationOf driver counters pending))
  liftIO (resolveAll push waiters (.ok ()))

private def deliverServerReadArmError (rt : ServerLoopRuntime)
    (connId : Nat) (id : Nat) (cause : DriverError) :
    LeanIn.Task.EAsync DriverError Unit := do
  let removed ← liftIO (rt.control.takePendingReadById connId id)
  match removed with
  | none => pure ()
  | some entry =>
      let push ← sharedPushE
      liftIO (Completion.deliver entry.completion push (.error cause))

private def deliverServerOpenArmError (rt : ServerLoopRuntime)
    (connections : List ServerConn) (connId : Nat) (token : Nat)
    (cause : DriverError) : LeanIn.Task.EAsync DriverError Unit := do
  let removed ← liftIO (rt.control.takePendingOpen connId token)
  match removed with
  | none => pure ()
  | some entry =>
      match connections.find? (fun conn => conn.id == connId) with
      | some conn => publishServerObservation rt connId conn.driver conn.counters
      | none => pure ()
      let push ← sharedPushE
      liftIO (Completion.deliver entry.completion push (.error cause))

private def failServerProtocolWaiters (rt : ServerLoopRuntime) (connId : Nat)
    (error : DriverError) :
    LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  liftIO (rt.control.preserveRecvMirrorsOnClose connId)
  let groups ← liftIO (rt.control.failConnectionWaiters connId)
  for (_, streamLocal) in groups.locals do
    if error == .idleTimeout then
      liftIO (streamLocal.markIdleTimeout)
    else
      liftIO (streamLocal.markConnectionClosed)
  liftIO (resolveStreamGroups push groups error)

private def failServerConnectionWaiters (rt : ServerLoopRuntime) (connId : Nat)
    (error : DriverError) :
    LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  let groups ← liftIO (rt.control.failConnection connId error)
  for (_, streamLocal) in groups.locals do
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
  for (sid, code) in signals.resets do
    let found? ← liftIO (rt.control.recordReset connId sid code)
    match found? with
    | some streamLocal => liftIO (streamLocal.markReset code)
    | none => pure ()
  for (sid, code) in signals.stops do
    let found? ← liftIO (rt.control.recordStop connId sid code)
    match found? with
    | some streamLocal => liftIO (streamLocal.markStopped code)
    | none => pure ()

private def syncServerMirrors (rt : ServerLoopRuntime) (connId : Nat)
    (driver : LeaninQuic.DriverState Bridge.Trace) (signals : StreamSignals)
    (prescanned : List (Quic.StreamId × Array StreamCore.ChunkSlice) := []) : IO Unit := do
  let skipSids := signals.resets.map Prod.fst
  let (locals, updates) ←
    rt.control.syncRecvMirrors connId driver.state skipSids prescanned
  for (sid, streamLocal) in locals do
    match updates.find? (fun item => item.1 == sid) with
    | some (_, unread, completeFin) => streamLocal.syncRecv unread completeFin
    | none => pure ()
  for (sid, unread) in prescanned do
    match locals.find? (fun item => item.1 == sid) with
    | some (_, streamLocal) => streamLocal.seedCompleteResponse unread
    | none => pure ()

private def applyServerEffects (rt : ServerLoopRuntime) (connId : Nat)
    (driver : LeaninQuic.DriverState Bridge.Trace)
    (counters : Counters) (actions : List Quic.Connection.Engine.Action)
    (prescanned : List (Quic.StreamId × Array StreamCore.ChunkSlice) := []) :
    LeanIn.Task.EAsync DriverError (Counters × StreamSignals) := do
  let processed ← processActions rt.outputPool rt.endpoint driver counters actions
  liftIO (syncServerMirrors rt connId driver processed.signals prescanned)
  applyServerSignals rt connId processed.signals
  if processed.closed?.isSome || driver.state.status == .closed then
    let cause := connectionCloseError processed.closed? driver.state.closeInfo
    failServerProtocolWaiters rt connId cause
  publishServerObservation rt connId driver processed.counters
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
  liftIO (retireServerDeadlineArm rt.control)
  let groups ← liftIO (rt.control.failAll reported)
  for (_, streamLocal) in groups.locals do
    liftIO (streamLocal.markClosed)
  freeAllBridges rt
  liftIO (resolveAllGroups push groups reported)
  awaitServerRetainedReceive rt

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
          liftIO (retireServerDeadlineArm rt.control)
          awaitServerRetainedReceive rt
          let groups ← liftIO (rt.control.failAll .handleClosed)
          for (_, streamLocal) in groups.locals do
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
            for (_, streamLocal) in deactivated.locals do
              liftIO (streamLocal.markClosed)
            liftIO (freeServerBridge rt connId)
            liftIO (resolveAll push deactivated.establishedWaiters (.error .handleClosed))
            liftIO (resolveAll push deactivated.closedWaiters (.error .handleClosed))
            liftIO (resolveAllFor push deactivated.streamJoins (.error .handleClosed))
            for completion in deactivated.openCompletions do
              liftIO (Completion.deliver completion push (.error .handleClosed))
            for entry in deactivated.readEntries do
              liftIO (Completion.deliver entry.completion push (.error .handleClosed))
            liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
            processServerCommands rt (dropServerConn connId connections) nextId rest
      | .openStream connId kind token completion arm =>
          let push ← sharedPushE
          match connections.find? (fun conn => conn.id == connId) with
          | none =>
              let error ← liftIO (rt.control.missingConnectionError connId)
              liftIO (Completion.deliver completion push (.error error))
              processServerCommands rt connections nextId rest
          | some conn =>
              let queueEmpty ← liftIO ((do
                let head? ← rt.control.pendingOpenHead? connId
                pure head?.isNone : IO Bool))
              let peerKnown := conn.driver.state.peerTransportParameters.isSome
              if !queueEmpty then
                if ← liftIO (rt.control.enqueuePendingOpen connId token kind completion arm) then
                  publishServerObservation rt connId conn.driver conn.counters
                  processServerCommands rt connections nextId rest
                else
                  liftIO (Completion.deliver completion push (.error .admissionFull))
                  processServerCommands rt connections nextId rest
              else
                let now ← liftIO rt.clock.now
                match ← liftIO (Bridge.step conn.bridge rt.crypto now conn.driver.state
                    (.openStream kind)) with
                | .error error =>
                    let mapped :=
                      match error with
                      | .engine cause => mapEngineError cause
                      | other => other
                    match error with
                    | .engine (.stream .streamLimitExceeded) =>
                        if peerKnown then
                          if ← liftIO (rt.control.enqueuePendingOpen connId token kind
                              completion arm) then
                            publishServerObservation rt connId conn.driver conn.counters
                            processServerCommands rt connections nextId rest
                          else
                            liftIO (Completion.deliver completion push
                              (.error .admissionFull))
                            processServerCommands rt connections nextId rest
                        else
                          liftIO (Completion.deliver completion push (.error mapped))
                          processServerCommands rt connections nextId rest
                    | .engine _ =>
                        liftIO (Completion.deliver completion push (.error mapped))
                        processServerCommands rt connections nextId rest
                    | _ =>
                        liftIO (Completion.deliver completion push (.error mapped))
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
                        liftIO (Completion.deliver completion push (.error error))
                        liftIO (resolveServerCommandsError push rest error)
                        throw error
                    | .ok (counters', signals) =>
                        let result : Except DriverError Quic.StreamId :=
                          match signals.accepted with
                          | sid :: _ => .ok sid
                          | [] => .error (.engine .invalidState)
                        let push ← sharedPushE
                        liftIO (Completion.deliver completion push result)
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
                  | .ok (some slices) =>
                      let data := materializeSlices slices
                      let accepted := slicesLength slices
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
                              liftIO (streamLocal.clearAcceptedPrefix accepted)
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
                        | some slices => .writeStream sid (materializeSlices slices) true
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
                              | some slices =>
                                  liftIO (streamLocal.clearAcceptedPrefix (slicesLength slices))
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
              match ← liftIO (rt.control.streamSendTerminal connId sid) with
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
                              match ← liftIO (rt.control.streamLocal? connId sid) with
                              | some streamLocal => liftIO (streamLocal.markStopSendingSent code)
                              | none => pure ()
                              liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
                              let connections' :=
                                replaceServerConn
                                  { conn with driver := driver', counters := counters' }
                                  connections
                              processServerCommands rt connections' nextId rest
      | .readStream connId sid maxBytes token completion arm =>
          let push ← sharedPushE
          match connections.find? (fun conn => conn.id == connId) with
          | none =>
              let error ← liftIO (rt.control.missingConnectionError connId)
              liftIO (Completion.deliver completion push (.error error))
              processServerCommands rt connections nextId rest
          | some conn =>
              let pre : Except DriverError (Option ReadBytesResult) ← liftIO do
                match ← rt.control.streamLocal? connId sid with
                | some streamLocal =>
                    match ← StreamLocal.readPrecheck streamLocal maxBytes with
                    | .error error => pure (.error error)
                    | .ok (some result) => pure (.ok (some result))
                    | .ok none =>
                        match ← rt.control.streamTerminal connId sid with
                        | some result => pure (.ok (some result))
                        | none => pure (.ok none)
                | none =>
                    match ← rt.control.streamTerminal connId sid with
                    | some result => pure (.ok (some result))
                    | none => pure (.ok none)
              match pre with
              | .error error =>
                  liftIO (Completion.deliver completion push (.error error))
                  processServerCommands rt connections nextId rest
              | .ok (some result) =>
                  liftIO (Completion.deliver completion push (.ok result))
                  processServerCommands rt connections nextId rest
              | .ok none =>
                  let now ← liftIO rt.clock.now
                  match ← liftIO (Bridge.step conn.bridge rt.crypto now conn.driver.state
                      (.readStream sid maxBytes)) with
                  | .error error =>
                      let mapped :=
                        match error with
                        | .engine cause => mapEngineError cause
                        | other => other
                      liftIO (Completion.deliver completion push (.error mapped))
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
                          liftIO (Completion.deliver completion push (.error error))
                          liftIO (resolveServerCommandsError push rest error)
                          throw error
                      | .ok (counters', signals) =>
                          let parked ←
                            match signals.datas.find? (fun entry => entry.1 == sid) with
                            | some (_, data, fin) =>
                                if data.size > 0 || fin || maxBytes == 0 then
                                  liftIO (Completion.deliver completion push
                                    (.ok (.data data fin)))
                                  pure false
                                else
                                  liftIO (rt.control.addPendingRead connId sid maxBytes token
                                    completion arm)
                                  pure true
                            | none =>
                                liftIO (rt.control.addPendingRead connId sid maxBytes token
                                  completion arm)
                                pure true
                          if parked then
                            publishServerObservation rt connId driver' counters'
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
      let pre : Except DriverError (Option ReadBytesResult) ← liftIO do
        match ← rt.control.streamLocal? conn.id entry.sid with
        | some streamLocal =>
            match ← StreamLocal.readPrecheck streamLocal entry.maxBytes with
            | .error error => pure (.error error)
            | .ok (some result) => pure (.ok (some result))
            | .ok none =>
                match ← rt.control.streamTerminal conn.id entry.sid with
                | some result => pure (.ok (some result))
                | none => pure (.ok none)
        | none =>
            match ← rt.control.streamTerminal conn.id entry.sid with
            | some result => pure (.ok (some result))
            | none => pure (.ok none)
      match pre with
      | .error error =>
          let push ← sharedPushE
          liftIO (Completion.deliver entry.completion push (.error error))
          retryServerConnReads rt conn now rest (entry.id :: resolvedIds)
      | .ok (some result) =>
          let push ← sharedPushE
          liftIO (Completion.deliver entry.completion push (.ok result))
          retryServerConnReads rt conn now rest (entry.id :: resolvedIds)
      | .ok none =>
          match ← liftIO (Bridge.step conn.bridge rt.crypto now conn.driver.state
              (.readStream entry.sid entry.maxBytes)) with
          | .error error =>
              let push ← sharedPushE
              let mapped :=
                match error with
                | .engine cause => mapEngineError cause
                | other => other
              liftIO (Completion.deliver entry.completion push (.error mapped))
              retryServerConnReads rt conn now rest (entry.id :: resolvedIds)
          | .ok (state', actions) =>
              let driver' := driverOf state' conn.driver.peerAddr actions
              let (counters', signals) ←
                applyServerEffects rt conn.id driver' conn.counters actions
              match signals.datas.find? (fun item => item.1 == entry.sid) with
              | some (_, data, fin) =>
                  if data.size > 0 || fin || entry.maxBytes == 0 then
                    let push ← sharedPushE
                    liftIO (Completion.deliver entry.completion push
                      (.ok (.data data fin)))
                    retryServerConnReads rt
                      { conn with driver := driver', counters := counters' } now rest
                      (entry.id :: resolvedIds)
                  else
                    retryServerConnReads rt conn now rest resolvedIds
              | none =>
                  retryServerConnReads rt conn now rest resolvedIds

private partial def retryServerConnOpens (rt : ServerLoopRuntime)
    (conn : ServerConn) (now : Quic.Time) :
    LeanIn.Task.EAsync DriverError (Option ServerConn) := do
  match ← liftIO (rt.control.pendingOpenHead? conn.id) with
  | none => pure (some conn)
  | some entry =>
      match ← liftIO (Bridge.step conn.bridge rt.crypto now conn.driver.state
          (.openStream entry.kind)) with
      | .error error =>
          let mapped :=
            match error with
            | .engine cause => mapEngineError cause
            | other => other
          match mapped with
          | .engine (.stream .streamLimitExceeded) => pure (some conn)
          | _ =>
              liftIO (rt.control.dropPendingOpenHead conn.id)
              let push ← sharedPushE
              liftIO (Completion.deliver entry.completion push (.error mapped))
              publishServerObservation rt conn.id conn.driver conn.counters
              match error with
              | .engine _ => retryServerConnOpens rt conn now
              | _ =>
                  liftIO (freeServerBridge rt conn.id)
                  failServerConnectionWaiters rt conn.id error
                  pure none
      | .ok (state', actions) =>
          liftIO (rt.control.dropPendingOpenHead conn.id)
          let driver' := driverOf state' conn.driver.peerAddr actions
          let (counters', signals) ←
            applyServerEffects rt conn.id driver' conn.counters actions
          let result : Except DriverError Quic.StreamId :=
            match signals.accepted with
            | sid :: _ => .ok sid
            | [] => .error (.engine .invalidState)
          let push ← sharedPushE
          liftIO (Completion.deliver entry.completion push result)
          retryServerConnOpens rt
            { conn with driver := driver', counters := counters' } now

private partial def retryServerWaiters (rt : ServerLoopRuntime)
    (connections : List ServerConn) (now : Quic.Time) :
    LeanIn.Task.EAsync DriverError (List ServerConn) := do
  match connections with
  | [] => pure []
  | conn :: rest =>
      match ← retryServerConnOpens rt conn now with
      | none =>
          retryServerWaiters rt rest now
      | some conn =>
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
  | .drop _ =>
      pure (connections, nextId)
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
            let prescanned :=
              StreamCore.preScanCompleteResponses rt.crypto conn.driver.state bytes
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
                  applyServerEffects rt conn.id driver' counters actions prescanned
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
                  processActions rt.outputPool rt.endpoint driver' baseCounters actions
                catch error =>
                  liftIO (freeServerBridge rt connId)
                  throw (error : DriverError)
              if driver'.state.status == .closed then
                liftIO (freeServerBridge rt connId)
                pure (connections, nextId + 1)
              else
                liftIO (rt.control.registerConnection connId
                  (observationOf driver' processed.counters))
                liftIO (syncServerMirrors rt connId driver' processed.signals
                  (StreamCore.preScanCompleteResponses rt.crypto state0 bytes))
                applyServerSignals rt connId processed.signals
                publishServerObservation rt connId driver' processed.counters
                if processed.closed?.isSome then
                  failServerProtocolWaiters rt connId
                    (connectionCloseError processed.closed? driver'.state.closeInfo)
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
          let dueNow :=
            match deadline? with
            | some deadline => decide (deadline ≤ scheduleNow)
            | none => false
          if dueNow then
            serverLoopRun rt connections nextId
          else
            let pendingArms ← liftIO (rt.control.pendingArms)
            let arms ← liftIO (readServerArms rt.control)
            if pendingArms.isEmpty && arms.recv?.isNone && arms.deadline?.isNone then
              let stop ← liftIO newStopTask
              let parked ← liftIO (rt.control.installStop stop)
              if !parked then
                serverLoopRun rt connections nextId
              else
                let controls : LeanIn.Net.Udp.RecvFromControls :=
                  { maxSize := 65536,
                    deadline := deadlineOffset scheduleNow deadline?,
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
            else
              syncServerDeadlineArm rt deadline?
              ensureServerRecvArm rt
              let fresh ← liftIO (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
              let wakeJoin? ← liftIO (rt.control.commandsOrInstallWake fresh)
              match wakeJoin? with
              | none => serverLoopRun rt connections nextId
              | some wakeJoin =>
                  let selectArms ← liftIO (readServerArms rt.control)
                  let recvSlot ← match selectArms.recv? with
                    | some slot => pure slot
                    | none =>
                        throw (.invalidConfiguration
                          "server owner-lane receive arm was not retained")
                  let deadlineArms : List (LeanIn.Runtime.SelectArm ServerArm) :=
                    match selectArms.deadline? with
                    | some deadlineArm =>
                        [LeanIn.Runtime.SelectArm.submitted deadlineArm.slot
                          (fun result => match result with
                            | .ok () => ServerArm.deadline
                            | .error refusal => ServerArm.deadlineRefused refusal)]
                    | none => []
                  let pendingArmList := pendingArms.map (pendingArmToSelect rt.clock)
                  let rest :=
                    [LeanIn.Runtime.SelectArm.cell wakeJoin
                      (fun _ => ServerArm.commandWake)] ++
                      deadlineArms ++ pendingArmList
                  let arm := LeanIn.Runtime.SelectArm.submitted recvSlot ServerArm.received
                  match ← captureEAsync (LeanIn.Runtime.selectOwner arm rest) with
                  | .error refusal =>
                      throw (.invalidConfiguration
                        s!"server owner-lane select refused: {reprStr refusal}")
                  | .ok outcome =>
                      match outcome with
                      | .received result =>
                          liftIO (updateServerArms rt.control fun cur =>
                            { cur with recv? := none })
                          match result with
                          | .ok received =>
                              let observeNow ← liftIO rt.clock.now
                              let (connections, nextId) ←
                                handleServerDatagram rt connections nextId received observeNow
                              serverLoopRun rt connections nextId
                          | .error .closed => throw (.transport .closed)
                          | .error error => throw (.transport error)
                      | .commandWake =>
                          serverLoopRun rt connections nextId
                      | .deadline =>
                          liftIO (updateServerArms rt.control fun cur =>
                            { cur with deadline? := none })
                          serverLoopRun rt connections nextId
                      | .deadlineRefused refusal =>
                          liftIO (updateServerArms rt.control fun cur =>
                            { cur with deadline? := none })
                          throw (.invalidConfiguration
                            s!"server deadline owner-lane select refused: {reprStr refusal}")
                      | .readStop connId id =>
                          deliverServerReadArmError rt connId id .cancelled
                          serverLoopRun rt connections nextId
                      | .readDeadline connId id =>
                          deliverServerReadArmError rt connId id .deadline
                          serverLoopRun rt connections nextId
                      | .openStop connId token =>
                          deliverServerOpenArmError rt connections connId token .cancelled
                          serverLoopRun rt connections nextId
                      | .openDeadline connId token =>
                          deliverServerOpenArmError rt connections connId token .deadline
                          serverLoopRun rt connections nextId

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
  let ownerPush : LeanIn.Task.Item → BaseIO Unit ←
    match ← LeanIn.Task.EAsync.ofAsync captureOwnerWake? with
    | some push =>
        pure (fun item => do
          let _ ← push item
          pure ())
    | none => throw .ownerWakeUnavailable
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
  let control ← liftIO
    (ServerControl.new ownerLane ownerPush config.clock
      config.maxSendBufferBytes config.maxPendingOpens)
  let bridges ← liftIO (IO.mkRef ([] : List (Nat × Bridge.Context)))
  let outputPool ← liftIO StreamCore.OutputBufferPool.new
  let rt : ServerLoopRuntime :=
    { crypto := config.crypto
      clock := config.clock
      endpoint := endpoint
      outputPool := outputPool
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

/-- Request an immediate application-turn wake on this client connection's owner lane. Requires
the owner lane and resolves immediately with no mailbox post or reply wait; server connection
handles refuse with `.invalidConfiguration`. -/
def requestTurn (handle : ConnectionHandle) :
    LeanIn.Task.EAsync DriverError Unit := do
  match (toImpl handle).backend with
  | .client control => ClientControl.requestTurn control
  | .server _ _ =>
      throw (.invalidConfiguration
        "ConnectionHandle.requestTurn is only supported for client connection handles")

/-- Request an application-turn wake no later than `deadline` on this client connection's owner
lane. Requires the owner lane and resolves immediately with no mailbox post or reply wait;
server connection handles refuse with `.invalidConfiguration`. -/
def requestTurnAt (handle : ConnectionHandle) (deadline : Quic.Time) :
    LeanIn.Task.EAsync DriverError Unit := do
  match (toImpl handle).backend with
  | .client control => ClientControl.requestTurnAt control deadline
  | .server _ _ =>
      throw (.invalidConfiguration
        "ConnectionHandle.requestTurnAt is only supported for client connection handles")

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
      liftIO (control.enqueue (.waitEstablished connId reply))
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
      liftIO (control.enqueue (.closeConnection connId false code reason reply))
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
      liftIO (control.enqueue (.closeConnection connId true code reason reply))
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
      liftIO (control.enqueue (.waitClosed connId reply))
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
      liftIO (control.enqueue (.stopConnection connId reply))
      awaitResult reply

private def serverFlushStream (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) (streamLocal : StreamLocal) :
    LeanIn.Task.EAsync DriverError Unit := do
  match ← liftIO streamLocal.precheck with
  | .error error => throw error
  | .ok () =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
      liftIO (control.enqueue (.flushStream connId sid reply))
      awaitResult reply

private def serverFinishStream (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) (streamLocal : StreamLocal) :
    LeanIn.Task.EAsync DriverError Unit := do
  match ← liftIO streamLocal.precheck with
  | .error error => throw error
  | .ok () =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
      liftIO (control.enqueue (.finishStream connId sid reply))
      awaitResult reply

private def serverResetStream (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) (streamLocal : StreamLocal) (code : Nat) :
    LeanIn.Task.EAsync DriverError Unit := do
  match ← liftIO streamLocal.precheck with
  | .error error => throw error
  | .ok () =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
      liftIO (control.enqueue (.resetStream connId sid code reply))
      awaitResult reply

private def serverStopSending (control : ServerControl) (connId : Nat)
    (sid : Quic.StreamId) (streamLocal : StreamLocal) (code : Nat) :
    LeanIn.Task.EAsync DriverError Unit := do
  match ← liftIO streamLocal.stopSendingPrecheck with
  | .error error => throw error
  | .ok () =>
      let reply ← liftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
      liftIO (control.enqueue (.stopSending connId sid code reply))
      awaitResult reply

private def streamBackendFor (backend : ConnBackend) : StreamBackend :=
  match backend with
  | .client control => ClientControl.streamBackend control
  | .server control connId =>
      StreamBackend.make
        { guard := pure ()
          flush := fun sid streamLocal =>
            serverFlushStream control connId sid streamLocal
          finish := fun sid streamLocal =>
            serverFinishStream control connId sid streamLocal
          reset := fun sid streamLocal code =>
            serverResetStream control connId sid streamLocal code
          stopSending := fun sid streamLocal code =>
            serverStopSending control connId sid streamLocal code
          beginRead := fun sid _local maxBytes token completion arm => do
            liftIO (control.enqueue
              (.readStream connId sid maxBytes token completion arm)) }

private def openBackendFor (backend : ConnBackend) : OpenBackend :=
  match backend with
  | .client control => ClientControl.openBackend control
  | .server control connId =>
      OpenBackend.make
        { guard := pure ()
          allocOpenToken := control.allocOpenToken connId
          beginOpen := fun kind token completion arm => do
            liftIO (control.enqueue
              (.openStream connId kind token completion arm)) }

private def makeStreamHandle (backend : ConnBackend) (sid : Quic.StreamId) :
    LeanIn.Task.EAsync DriverError StreamHandle := do
  let streamBackend := streamBackendFor backend
  match backend with
  | .client control =>
      let streamLocal ← liftIO (ClientControl.ensureStreamLocal control sid)
      pure (StreamHandle.mkInternal sid streamLocal streamBackend)
  | .server control connId =>
      let streamLocal ← liftIO
        (StreamLocal.new control.maxSendBufferBytes control.ownerPush)
      match ← liftIO (control.registerStreamLocal connId sid streamLocal) with
      | some registered =>
          pure (StreamHandle.mkInternal sid registered streamBackend)
      | none => throw .handleClosed

/-- Open a locally initiated stream of `kind` on this connection. Returns an opaque stream
handle once the engine accepts the stream open; before the peer's transport parameters are
known an engine refusal is returned immediately, and afterwards exhausted peer `MAX_STREAMS`
credit parks in the bounded admission FIFO until credit arrives or the request is refused. -/
def openStream (handle : ConnectionHandle) (kind : Quic.StreamType) :
    LeanIn.Task.EAsync DriverError StreamHandle := do
  let impl := toImpl handle
  let sid ← StreamCore.openUnbounded (openBackendFor impl.backend) kind
  makeStreamHandle impl.backend sid

/-- Cancelable, deadline-bounded stream open mirroring LeanIn's cancelable-read idiom. A winning
stop returns `DriverError.cancelled` and a winning deadline returns `DriverError.deadline`,
withdrawing a still-parked open without consuming stream credit or index; an already-admitted
open stands. -/
def openStream? (handle : ConnectionHandle) (kind : Quic.StreamType)
    (hooks : LeanIn.Runtime.Hooks) (clock : LeanIn.Runtime.Clock)
    (stop : LeanIn.Task.Task Unit)
    (deadline : Option Std.Time.Millisecond.Offset) :
    LeanIn.Task.EAsync DriverError StreamHandle := do
  let impl := toImpl handle
  let sid ← StreamCore.openCancelable (openBackendFor impl.backend) kind hooks clock stop deadline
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
        liftIO (control.enqueue (.acceptStream connId reply))
        awaitResult reply
  makeStreamHandle impl.backend sid

end ConnectionHandle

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
  let impl := toImpl handle
  liftIO (impl.control.enqueue (.accept reply))
  let connId ← awaitResult reply
  pure (ConnectionHandle.ofImpl
    { backend := .server impl.control connId, address := impl.address })

/-- Stop the server loop and close its endpoint, waiting for the loop to finish. Pending accepts
and connection waiters fail with `handleClosed`; a second call fails with `handleClosed`. -/
def close (handle : ServerHandle) : LeanIn.Task.EAsync DriverError Unit := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError Unit)))
  let impl := toImpl handle
  liftIO (impl.control.enqueue (.close reply))
  awaitResult reply

end ServerHandle

end QuicDriver
