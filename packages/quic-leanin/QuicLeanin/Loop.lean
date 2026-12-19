import QuicLeanin.Types
import QuicLeanin.Endpoint
import QuicLeanin.Driver
import QuicLeanin.Demux
import LeanIn

/-!
# Owner-lane carrier loop and opaque handles

The loop runs on the same LeanIn owner lane that opened the endpoint. Each iteration drains queued
handle commands, processes an immediate engine deadline when one is due, or parks exactly one
`Endpoint.recvFromWith?` with the engine's next deadline rounded up to a millisecond offset and a
fresh stop handle. A command enqueued while the receive is parked cancels that stop handle, waking
the owner-lane receive as `.cancelled`; the loop then drains the commands without losing the
wakeup. Datagram sends and endpoint closes happen only from this owner-lane loop.

The client carrier drives one connection on one endpoint. The server carrier drives one endpoint
with a table of connections: each received datagram is routed by destination connection ID through
`QuicLeanin.Demux`, a version-1 Initial with no registered local connection ID creates a new server
connection using `ServerConfig.mintConnectionId`, and each connection's engine actions send to that
connection's peer address only. Dropped datagrams never touch a connection.

`ConnectionHandle` and `ServerHandle` are opaque: their private implementations wrap the shared
command/observation state and the bound local address, with no public fields, constructor, or
eliminator.
-/

namespace QuicLeanin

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

private def sharedPushE :
    LeanIn.Task.EAsync CarrierError (LeanIn.Task.Item → BaseIO Unit) :=
  LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.resumeShared

private def awaitResult {α : Type} (join : LeanIn.Task.Join (Except CarrierError α)) :
    LeanIn.Task.EAsync CarrierError α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady join ctx (fun result ctx' =>
    match result with
    | .ok value => k (.ok value) ctx'
    | .error error => k (.error error) ctx')⟩

private def resolveAll (push : LeanIn.Task.Item → BaseIO Unit)
    (joins : List (LeanIn.Task.Join (Except CarrierError Unit)))
    (result : Except CarrierError Unit) : IO Unit := do
  for join in joins do
    LeanIn.Task.Join.resolveFirst join push result

private def resolveAllAccept (push : LeanIn.Task.Item → BaseIO Unit)
    (joins : List (LeanIn.Task.Join (Except CarrierError Nat)))
    (result : Except CarrierError Nat) : IO Unit := do
  for join in joins do
    LeanIn.Task.Join.resolveFirst join push result

private def newStopTask : IO (LeanIn.Task.Task Unit) := do
  let cell ← LeanIn.Task.Join.new
  let token ← LeanIn.Task.Cancel.new
  pure (LeanIn.Task.Task.mk cell token)

private inductive Command where
  | waitEstablished (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | shutdown (reply : LeanIn.Task.Join (Except CarrierError Unit))

namespace Command
private def reply : Command → LeanIn.Task.Join (Except CarrierError Unit)
  | .waitEstablished reply => reply
  | .shutdown reply => reply
end Command

private structure ControlState where
  commands : List Command := []
  stop? : Option (LeanIn.Task.Task Unit) := none
  observation : ConnectionObservation := {}
  establishedWaiters : List (LeanIn.Task.Join (Except CarrierError Unit)) := []
  stopped : Bool := false
  failure : Option CarrierError := none

private structure Control where
  state : Std.Mutex ControlState

private def Control.new : IO Control := do
  let state ← Std.Mutex.new ({} : ControlState)
  pure { state := state }

private inductive EnqueueOutcome where
  | queued (stop? : Option (LeanIn.Task.Task Unit))
  | stopped (error : CarrierError)

private def Control.enqueue (control : Control) (command : Command)
    (push : LeanIn.Task.Item → BaseIO Unit) : IO Unit := do
  let outcome : EnqueueOutcome ← control.state.atomically do
    let state ← get
    if state.stopped then
      pure (EnqueueOutcome.stopped (state.failure.getD .handleClosed))
    else
      let stop? := state.stop?
      set { state with commands := state.commands ++ [command], stop? := none }
      pure (EnqueueOutcome.queued stop?)
  match outcome with
  | .stopped error =>
      LeanIn.Task.Join.resolveFirst command.reply push (.error error)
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
    else
      set { state with
        establishedWaiters := reply :: state.establishedWaiters }
      pure .parked

private def Control.takeEstablishedWaiters (control : Control) :
    IO (List (LeanIn.Task.Join (Except CarrierError Unit))) :=
  control.state.atomically do
    let state ← get
    let waiters := state.establishedWaiters
    set { state with establishedWaiters := [] }
    pure waiters

private def Control.failAll (control : Control)
    (error : CarrierError) : IO (List (LeanIn.Task.Join (Except CarrierError Unit))) :=
  control.state.atomically do
    let state ← get
    let commandJoins := state.commands.map Command.reply
    let waiters := state.establishedWaiters ++ commandJoins
    set { state with
      stopped := true
      failure := some error
      commands := []
      stop? := none
      establishedWaiters := [] }
    pure waiters

private inductive ServerCommand where
  | accept (reply : LeanIn.Task.Join (Except CarrierError Nat))
  | close (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | waitEstablished (connId : Nat) (reply : LeanIn.Task.Join (Except CarrierError Unit))
  | stopConnection (connId : Nat) (reply : LeanIn.Task.Join (Except CarrierError Unit))

private def resolveServerCommandError (push : LeanIn.Task.Item → BaseIO Unit)
    (command : ServerCommand) (error : CarrierError) : IO Unit :=
  match command with
  | .accept reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .close reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .waitEstablished _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .stopConnection _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)

private structure ServerConnEntry where
  active : Bool := true
  observation : ConnectionObservation := {}
  establishedWaiters : List (LeanIn.Task.Join (Except CarrierError Unit)) := []

private def deactivateEntries :
    List (Nat × ServerConnEntry) → List (Nat × ServerConnEntry)
  | [] => []
  | (id, entry) :: rest =>
      (id, { active := false, observation := entry.observation, establishedWaiters := [] }) ::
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
        else
          set { state with
            connections := updateServerEntry connId
              (fun e => { e with establishedWaiters := reply :: e.establishedWaiters })
              state.connections }
          pure .parked

private def ServerControl.takeEstablishedWaiters (control : ServerControl) (connId : Nat) :
    IO (List (LeanIn.Task.Join (Except CarrierError Unit))) :=
  control.state.atomically do
    let state ← get
    let waiters :=
      match state.connections.find? (fun (id, _) => id == connId) with
      | none => []
      | some (_, entry) => entry.establishedWaiters
    set { state with
      connections := updateServerEntry connId
        (fun e => { e with establishedWaiters := [] }) state.connections }
    pure waiters

private def ServerControl.deactivateConnection (control : ServerControl) (connId : Nat) :
    IO (Bool × List (LeanIn.Task.Join (Except CarrierError Unit))) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure (false, [])
    | some (_, entry) =>
        if !entry.active then pure (false, [])
        else
          let waiters := entry.establishedWaiters
          set { state with
            connections := updateServerEntry connId
              (fun e => { e with active := false, establishedWaiters := [] })
              state.connections }
          pure (true, waiters)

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
    IO (List (LeanIn.Task.Join (Except CarrierError Unit)) ×
        List (LeanIn.Task.Join (Except CarrierError Nat))) :=
  control.state.atomically do
    let state ← get
    let mut unitJoins : List (LeanIn.Task.Join (Except CarrierError Unit)) := []
    let mut acceptJoins : List (LeanIn.Task.Join (Except CarrierError Nat)) :=
      state.acceptWaiters
    for (_, entry) in state.connections do
      unitJoins := unitJoins ++ entry.establishedWaiters
    for command in state.commands do
      match command with
      | .accept reply => acceptJoins := acceptJoins ++ [reply]
      | .close reply => unitJoins := unitJoins ++ [reply]
      | .waitEstablished _ reply => unitJoins := unitJoins ++ [reply]
      | .stopConnection _ reply => unitJoins := unitJoins ++ [reply]
    set { state with
      stopped := true
      failure := some error
      commands := []
      stop? := none
      connections := deactivateEntries state.connections
      pendingAccepts := []
      acceptWaiters := [] }
    pure (unitJoins, acceptJoins)

namespace ConnectionHandle

private inductive Backend where
  | client (control : Control)
  | server (control : ServerControl) (connId : Nat)

private structure Impl where
  backend : Backend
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

private partial def processActions {S : Type} (endpoint : Endpoint)
    (driver : DriverState S) (counters : Counters)
    (closed? : Option Quic.Connection.Engine.CloseInfo)
    (actions : List Quic.Connection.Engine.Action) :
    LeanIn.Task.EAsync CarrierError
      (Counters × Option Quic.Connection.Engine.CloseInfo) := do
  match actions with
  | [] => pure (counters, closed?)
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
                  processActions endpoint driver
                    { counters with
                        datagramsSent := counters.datagramsSent + 1
                        bytesSent := counters.bytesSent + bytes.length }
                    closed? rest
              | .error error => throw (.transport error)
      | .connectionClosed info =>
          processActions endpoint driver counters (some info) rest
      | _ =>
          processActions endpoint driver counters closed? rest

private def publishObservation {S : Type} (rt : LoopRuntime S)
    (driver : DriverState S) (counters : Counters) :
    LeanIn.Task.EAsync CarrierError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO (rt.control.publishObservation (observationOf driver counters))
  liftIO (resolveAll push waiters (.ok ()))

private def failEstablishedWaiters {S : Type} (rt : LoopRuntime S)
    (error : CarrierError) : LeanIn.Task.EAsync CarrierError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO (rt.control.takeEstablishedWaiters)
  liftIO (resolveAll push waiters (.error error))

private def failLoop {S : Type} (rt : LoopRuntime S)
    (error : CarrierError) : LeanIn.Task.EAsync CarrierError Unit := do
  -- The original failure is what waiters receive; a close failure is not allowed to replace it.
  let _ ← captureNet rt.endpoint.close
  let push ← sharedPushE
  let waiters ← liftIO (rt.control.failAll error)
  liftIO (resolveAll push waiters (.error error))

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
      | .shutdown reply =>
          let closeResult ← captureNet rt.endpoint.close
          let push ← sharedPushE
          let waiters ← liftIO (rt.control.failAll .handleClosed)
          liftIO (resolveAll push waiters (.error .handleClosed))
          let result : Except CarrierError Unit :=
            match closeResult with
            | .ok () => .ok ()
            | .error error => .error (.transport error)
          liftIO (LeanIn.Task.Join.resolveFirst reply push result)
          pure none

mutual
  private partial def loopRun {S : Type} (rt : LoopRuntime S)
      (driver : DriverState S) (counters : Counters) :
      LeanIn.Task.EAsync CarrierError Unit := do
    let commands ← liftIO (rt.control.takeCommands)
    match ← processCommands rt driver counters commands with
    | none => pure ()
    | some (driver, counters) =>
        let now ← liftIO rt.clock.now
        match driver.deadline with
        | some deadline =>
            if deadline ≤ now then
              advanceTimer rt driver counters now
            else
              parkOnce rt driver counters now (some deadline)
        | none =>
            parkOnce rt driver counters now none

  private partial def advanceTimer {S : Type} (rt : LoopRuntime S)
      (driver : DriverState S) (counters : Counters) (now : Quic.Time) :
      LeanIn.Task.EAsync CarrierError Unit := do
    match Driver.step rt.crypto rt.handshake now driver .timerExpired with
    | .error error => failLoop rt (.engine error)
    | .ok (driver', effects) =>
        let (counters', closed?) ← processActions rt.endpoint driver' counters none effects.actions
        publishObservation rt driver' counters'
        match closed? with
        | some _ => failEstablishedWaiters rt (.engine .connectionClosed)
        | none => pure ()
        loopRun rt driver' counters'

  private partial def parkOnce {S : Type} (rt : LoopRuntime S)
      (driver : DriverState S) (counters : Counters) (now : Quic.Time)
      (deadline? : Option Quic.Time) :
      LeanIn.Task.EAsync CarrierError Unit := do
    let stop ← liftIO newStopTask
    let parked ← liftIO (rt.control.installStop stop)
    if !parked then
      loopRun rt driver counters
    else
      let offset? : Option Std.Time.Millisecond.Offset :=
        match deadline? with
        | none => none
        | some deadline =>
            if deadline ≤ now then
              some (Std.Time.Millisecond.Offset.ofNat 0)
            else
              let remaining := deadline - now
              some (Std.Time.Millisecond.Offset.ofNat ((remaining + 999_999) / 1_000_000))
      let controls : LeanIn.Net.Udp.RecvFromControls :=
        { maxSize := 65536, deadline := offset?, stop := some stop }
      let result ← captureNet (rt.endpoint.recvFromWith? rt.clock controls)
      liftIO (rt.control.clearStop)
      match result with
      | .ok received =>
          let bytes := received.payload.toList
          let counters := { counters with
            datagramsReceived := counters.datagramsReceived + 1
            bytesReceived := counters.bytesReceived + bytes.length }
          let observeNow ← liftIO rt.clock.now
          match Driver.step rt.crypto rt.handshake observeNow driver (.receiveDatagram bytes) with
          | .error _ =>
              -- The engine refused the datagram without changing state; drop it and keep serving.
              publishObservation rt driver counters
              loopRun rt driver counters
          | .ok (driver', effects) =>
              let (counters', closed?) ← processActions rt.endpoint driver' counters none effects.actions
              publishObservation rt driver' counters'
              match closed? with
              | some _ => failEstablishedWaiters rt (.engine .connectionClosed)
              | none => pure ()
              loopRun rt driver' counters'
      | .error .deadline =>
          let observeNow ← liftIO rt.clock.now
          advanceTimer rt driver counters observeNow
      | .error .cancelled =>
          loopRun rt driver counters
      | .error .closed =>
          failLoop rt (.transport .closed)
      | .error error =>
          failLoop rt (.transport error)
end

private def publishServerObservation {S : Type} (rt : ServerLoopRuntime S)
    (connId : Nat) (driver : DriverState S) (counters : Counters) :
    LeanIn.Task.EAsync CarrierError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO (rt.control.publishObservation connId (observationOf driver counters))
  liftIO (resolveAll push waiters (.ok ()))

private def failServerEstablishedWaiters {S : Type} (rt : ServerLoopRuntime S)
    (connId : Nat) (error : CarrierError) : LeanIn.Task.EAsync CarrierError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO (rt.control.takeEstablishedWaiters connId)
  liftIO (resolveAll push waiters (.error error))

private def failServerLoop {S : Type} (rt : ServerLoopRuntime S)
    (error : CarrierError) : LeanIn.Task.EAsync CarrierError Unit := do
  let _ ← captureNet rt.endpoint.close
  let push ← sharedPushE
  let (unitJoins, acceptJoins) ← liftIO (rt.control.failAll error)
  liftIO (resolveAll push unitJoins (.error error))
  liftIO (resolveAllAccept push acceptJoins (.error error))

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
          let (unitJoins, acceptJoins) ← liftIO (rt.control.failAll .handleClosed)
          liftIO (resolveAll push unitJoins (.error .handleClosed))
          liftIO (resolveAllAccept push acceptJoins (.error .handleClosed))
          let result : Except CarrierError Unit :=
            match closeResult with
            | .ok () => .ok ()
            | .error error => .error (.transport error)
          liftIO (LeanIn.Task.Join.resolveFirst reply push result)
          pure none
      | .waitEstablished connId reply =>
          let push ← sharedPushE
          match connections.find? (fun conn => conn.id == connId) with
          | none =>
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error .handleClosed))
          | some _ =>
              match ← liftIO (rt.control.registerEstablished connId reply) with
              | .resolved result =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push result)
              | .parked => pure ()
          processServerCommands rt connections nextId rest
      | .stopConnection connId reply =>
          let push ← sharedPushE
          match connections.find? (fun conn => conn.id == connId) with
          | none =>
              liftIO (LeanIn.Task.Join.resolveFirst reply push (.error .handleClosed))
              processServerCommands rt connections nextId rest
          | some _ =>
              let (active, waiters) ← liftIO (rt.control.deactivateConnection connId)
              if !active then
                liftIO (LeanIn.Task.Join.resolveFirst reply push (.error .handleClosed))
                processServerCommands rt connections nextId rest
              else
                liftIO (resolveAll push waiters (.error .handleClosed))
                liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
                let remaining := connections.filter (fun conn => conn.id != connId)
                processServerCommands rt remaining nextId rest

private def replaceServerConn {S : Type} (conn : ServerConn S) :
    List (ServerConn S) → List (ServerConn S)
  | [] => []
  | current :: rest =>
      if current.id == conn.id then conn :: rest
      else current :: replaceServerConn conn rest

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

mutual
  private partial def serverLoopRun {S : Type} (rt : ServerLoopRuntime S)
      (connections : List (ServerConn S)) (nextId : Nat) :
      LeanIn.Task.EAsync CarrierError Unit := do
    let commands ← liftIO (rt.control.takeCommands)
    match ← processServerCommands rt connections nextId commands with
    | none => pure ()
    | some (connections, nextId) =>
        let now ← liftIO rt.clock.now
        let connections ← advanceServerTimers rt connections now
        match connections.find? (fun conn =>
            match conn.driver.deadline with
            | some deadline => decide (deadline ≤ now)
            | none => false) with
        | some _ => serverLoopRun rt connections nextId
        | none =>
            serverParkOnce rt connections nextId now (serverDeadline connections)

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
                  let (counters', closed?) ←
                    processActions rt.endpoint driver' conn.counters none effects.actions
                  publishServerObservation rt conn.id driver' counters'
                  match closed? with
                  | some _ =>
                      failServerEstablishedWaiters rt conn.id (.engine .connectionClosed)
                  | none => pure ()
                  pure ({ conn with driver := driver', counters := counters' } :: rest')
            else pure (conn :: rest')
        | none => pure (conn :: rest')

  private partial def serverParkOnce {S : Type} (rt : ServerLoopRuntime S)
      (connections : List (ServerConn S)) (nextId : Nat) (now : Quic.Time)
      (deadline? : Option Quic.Time) :
      LeanIn.Task.EAsync CarrierError Unit := do
    let stop ← liftIO newStopTask
    let parked ← liftIO (rt.control.installStop stop)
    if !parked then
      serverLoopRun rt connections nextId
    else
      let offset? : Option Std.Time.Millisecond.Offset :=
        match deadline? with
        | none => none
        | some deadline =>
            if deadline ≤ now then
              some (Std.Time.Millisecond.Offset.ofNat 0)
            else
              let remaining := deadline - now
              some (Std.Time.Millisecond.Offset.ofNat ((remaining + 999_999) / 1_000_000))
      let controls : LeanIn.Net.Udp.RecvFromControls :=
        { maxSize := 65536, deadline := offset?, stop := some stop }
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
            let counters := { conn.counters with
              datagramsReceived := conn.counters.datagramsReceived + 1
              bytesReceived := conn.counters.bytesReceived + bytes.length }
            match Driver.step rt.crypto rt.handshake now conn.driver (.receiveDatagram bytes) with
            | .error _ =>
                -- The engine refused the datagram without changing state; keep serving.
                publishServerObservation rt conn.id conn.driver counters
                pure (replaceServerConn { conn with counters := counters } connections, nextId)
            | .ok (driver', effects) =>
                let (counters', closed?) ←
                  processActions rt.endpoint driver' counters none effects.actions
                publishServerObservation rt conn.id driver' counters'
                match closed? with
                | some _ =>
                    failServerEstablishedWaiters rt conn.id (.engine .connectionClosed)
                | none => pure ()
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
                let (counters', closed?) ←
                  processActions rt.endpoint driver' baseCounters none actions
                let conn : ServerConn S :=
                  { id := connId, driver := driver', counters := counters' }
                let obs := observationOf driver' counters'
                liftIO (rt.control.registerConnection connId obs)
                publishServerObservation rt connId driver' counters'
                match closed? with
                | some _ =>
                    failServerEstablishedWaiters rt connId (.engine .connectionClosed)
                | none => pure ()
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
  let endpoint ←
    match supplied with
    | some endpoint => pure endpoint
    | none =>
        match ← captureNet (LeanIn.Net.Udp.PinnedClient.«open» config.bindAddr) with
        | .ok client => pure (Endpoint.pinnedClient client)
        | .error error => throw (.transport error)
  let address ← liftIOEndpoint endpoint.localAddr
  let (driver, effects) ←
    match Driver.create config.engineConfig config.crypto config.handshake
        (some config.remoteAddr) with
    | .ok result => pure result
    | .error error =>
        let _ ← captureNet endpoint.close
        throw (.engine error)
  let control ← liftIO Control.new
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
      throw (error : CarrierError)
  let (counters, _) := initial
  liftIO (control.setObservation (observationOf driver counters))
  let handle := ConnectionHandle.ofImpl
    { backend := .client control, address := address }
  let _ ← LeanIn.Task.MonadAsync.spawn (loopRun rt driver counters)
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

/-- Stop the carrier loop and close its endpoint, waiting for the loop to finish. On a
client connection this stops the client carrier; on a server-accepted connection it removes that
connection from the server loop without closing the shared endpoint. Pending waiters are failed
with `handleClosed`. -/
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
  let address ← liftIOEndpoint endpoint.localAddr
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

end QuicLeanin
