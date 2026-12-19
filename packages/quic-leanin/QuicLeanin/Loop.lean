import QuicLeanin.Types
import QuicLeanin.Endpoint
import QuicLeanin.Driver
import LeanIn

/-!
# Owner-lane carrier loop and opaque connection handle

The loop runs on the same LeanIn owner lane that opened the endpoint. Each iteration drains queued
handle commands, processes an immediate engine deadline when one is due, or parks exactly one
`Endpoint.recvFromWith?` with the engine's next deadline rounded up to a millisecond offset and a
fresh stop handle. A command enqueued while the receive is parked cancels that stop handle, waking
the owner-lane receive as `.cancelled`; the loop then drains the commands without losing the
wakeup. Datagram sends and endpoint closes happen only from this owner-lane loop.

`ConnectionHandle` is opaque: its private implementation wraps the shared command/observation
state and the bound local address, with no public fields, constructor, or eliminator.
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

namespace ConnectionHandle

private structure Impl where
  control : Control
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

private partial def processActions {S : Type} (rt : LoopRuntime S)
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
              match ← captureNet (rt.endpoint.sendTo payload target) with
              | .ok () =>
                  processActions rt driver
                    { counters with
                        datagramsSent := counters.datagramsSent + 1
                        bytesSent := counters.bytesSent + bytes.length }
                    closed? rest
              | .error error => throw (.transport error)
      | .connectionClosed info =>
          processActions rt driver counters (some info) rest
      | _ =>
          processActions rt driver counters closed? rest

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
        let (counters', closed?) ← processActions rt driver' counters none effects.actions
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
              let (counters', closed?) ← processActions rt driver' counters none effects.actions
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
      processActions rt driver {} none effects.actions
    catch error =>
      let _ ← captureNet endpoint.close
      throw (error : CarrierError)
  let (counters, _) := initial
  liftIO (control.setObservation (observationOf driver counters))
  let handle := ConnectionHandle.ofImpl { control := control, address := address }
  let _ ← LeanIn.Task.MonadAsync.spawn (loopRun rt driver counters)
  pure handle

namespace ConnectionHandle

/-- The bound local address of this connection's endpoint. -/
def localAddr (handle : ConnectionHandle) : IO Std.Net.SocketAddress :=
  pure (toImpl handle).address

/-- Read-only snapshot of this connection's protocol status and carrier counters. -/
def observation (handle : ConnectionHandle) : IO ConnectionObservation :=
  (toImpl handle).control.state.atomically do
    pure (← get).observation

/-- Wait until the connection's handshake completes and its engine status becomes established.
Fails with the loop's typed error if the carrier stops before establishment. -/
def waitEstablished (handle : ConnectionHandle) : LeanIn.Task.EAsync CarrierError Unit := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except CarrierError Unit)))
  let push ← sharedPushE
  liftIO ((toImpl handle).control.enqueue (.waitEstablished reply) push)
  awaitResult reply

/-- Stop the carrier loop and close its endpoint, waiting for the loop to finish. Pending
waiters are failed with `handleClosed`. -/
def shutdown (handle : ConnectionHandle) : LeanIn.Task.EAsync CarrierError Unit := do
  let reply ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except CarrierError Unit)))
  let push ← sharedPushE
  liftIO ((toImpl handle).control.enqueue (.shutdown reply) push)
  awaitResult reply

end ConnectionHandle

end QuicLeanin
