import QuicDriver.Types
import QuicDriver.Bridge
import QuicLeanin.Endpoint
import QuicLeanin.Demux
import QuicLeanin.Driver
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
a table of connections routed by destination connection ID through `QuicLeanin.Demux`. Each
connection's native TLS session is managed by its `Bridge.Context` and freed exactly once when the
connection reaches the closed state or the loop tears it down.

`ConnectionHandle` and `ServerHandle` are opaque: their private implementations wrap the shared
command and observation state and the bound local address, with no public fields, constructor, or
eliminator.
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

private structure Counters where
  datagramsSent : Nat := 0
  datagramsReceived : Nat := 0
  bytesSent : Nat := 0
  bytesReceived : Nat := 0

private def observationOf (driver : QuicLeanin.DriverState Bridge.Trace) (counters : Counters) :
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
    QuicLeanin.DriverState Bridge.Trace :=
  let effects : QuicLeanin.Effects := { actions := actions }
  let deadline :=
    match effects.armTimerDeadline with
    | some armed => some armed
    | none => state.nextDeadline
  { state := state, peerAddr := peerAddr, deadline := deadline }

private structure ProcessedActions where
  counters : Counters
  closed? : Option Quic.Connection.Engine.CloseInfo := none

private partial def processActionsAux (endpoint : QuicLeanin.Endpoint)
    (driver : QuicLeanin.DriverState Bridge.Trace) (counters : Counters)
    (closed? : Option Quic.Connection.Engine.CloseInfo)
    (actions : List Quic.Connection.Engine.Action) :
    LeanIn.Task.EAsync DriverError ProcessedActions := do
  match actions with
  | [] => pure { counters := counters, closed? := closed? }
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
                    closed? rest
              | .error error => throw (.transport error)
      | .connectionClosed info =>
          processActionsAux endpoint driver counters (some info) rest
      | .armTimer _ =>
          processActionsAux endpoint driver counters closed? rest
      | .streamAccepted _ =>
          processActionsAux endpoint driver counters closed? rest
      | .streamData _ _ _ =>
          processActionsAux endpoint driver counters closed? rest
      | .streamReset _ _ =>
          processActionsAux endpoint driver counters closed? rest
      | .streamStopped _ _ =>
          processActionsAux endpoint driver counters closed? rest

private def processActions (endpoint : QuicLeanin.Endpoint)
    (driver : QuicLeanin.DriverState Bridge.Trace) (counters : Counters)
    (actions : List Quic.Connection.Engine.Action) :
    LeanIn.Task.EAsync DriverError ProcessedActions :=
  processActionsAux endpoint driver counters none actions

/-! ## Client control state -/

private inductive Command where
  | waitEstablished (reply : LeanIn.Task.Join (Except DriverError Unit))
  | waitClosed (reply : LeanIn.Task.Join (Except DriverError Unit))
  | closeConnection (application : Bool) (code : Nat) (reason : Quic.Bytes)
      (reply : LeanIn.Task.Join (Except DriverError Unit))
  | shutdown (reply : LeanIn.Task.Join (Except DriverError Unit))

private structure ControlState where
  commands : List Command := []
  stop? : Option (LeanIn.Task.Task Unit) := none
  observation : ConnectionObservation := {}
  establishedWaiters : List (LeanIn.Task.Join (Except DriverError Unit)) := []
  closedWaiters : List (LeanIn.Task.Join (Except DriverError Unit)) := []
  stopped : Bool := false
  failure : Option DriverError := none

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

private def Control.failConnectionWaiters (control : Control) :
    IO (List (LeanIn.Task.Join (Except DriverError Unit))) :=
  control.state.atomically do
    let state ← get
    set { state with establishedWaiters := [] }
    pure state.establishedWaiters

private def Control.failAll (control : Control) (error : DriverError) :
    IO (List (LeanIn.Task.Join (Except DriverError Unit))) :=
  control.state.atomically do
    let state ← get
    let mut groups : List (LeanIn.Task.Join (Except DriverError Unit)) :=
      state.establishedWaiters ++ state.closedWaiters
    for command in state.commands do
      match command with
      | .waitEstablished reply => groups := groups ++ [reply]
      | .waitClosed reply => groups := groups ++ [reply]
      | .closeConnection _ _ _ reply => groups := groups ++ [reply]
      | .shutdown reply => groups := groups ++ [reply]
    set { state with
          stopped := true
          failure := some error
          commands := []
          stop? := none
          establishedWaiters := []
          closedWaiters := [] }
    pure groups

/-! ## Server control state -/

private inductive ServerCommand where
  | accept (reply : LeanIn.Task.Join (Except DriverError Nat))
  | close (reply : LeanIn.Task.Join (Except DriverError Unit))
  | waitEstablished (connId : Nat) (reply : LeanIn.Task.Join (Except DriverError Unit))
  | waitClosed (connId : Nat) (reply : LeanIn.Task.Join (Except DriverError Unit))
  | closeConnection (connId : Nat) (application : Bool) (code : Nat)
      (reason : Quic.Bytes) (reply : LeanIn.Task.Join (Except DriverError Unit))
  | stopConnection (connId : Nat) (reply : LeanIn.Task.Join (Except DriverError Unit))

private def resolveServerCommandError (push : LeanIn.Task.Item → BaseIO Unit)
    (command : ServerCommand) (error : DriverError) : IO Unit :=
  match command with
  | .accept reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .close reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .waitEstablished _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .waitClosed _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .closeConnection _ _ _ _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)
  | .stopConnection _ reply => LeanIn.Task.Join.resolveFirst reply push (.error error)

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

private def deactivateEntries :
    List (Nat × ServerConnEntry) → List (Nat × ServerConnEntry)
  | [] => []
  | (id, entry) :: rest =>
      (id, { entry with
               active := false
               establishedWaiters := []
               closedWaiters := [] }) ::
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

private def ServerControl.failEstablishedWaiters (control : ServerControl) (connId : Nat) :
    IO (List (LeanIn.Task.Join (Except DriverError Unit))) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure []
    | some (_, entry) =>
        set { state with
              connections := updateServerEntry connId
                (fun e => { e with establishedWaiters := [] }) state.connections }
        pure entry.establishedWaiters

private def ServerControl.failConnection (control : ServerControl) (connId : Nat)
    (error : DriverError) :
    IO (List (LeanIn.Task.Join (Except DriverError Unit))) :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure []
    | some (_, entry) =>
        if !entry.active then pure []
        else
          set { state with
                connections := updateServerEntry connId
                  (fun e => { e with
                                failure := some error
                                establishedWaiters := []
                                closedWaiters := [] })
                  state.connections }
          pure (entry.establishedWaiters ++ entry.closedWaiters)

private structure ServerDeactivated where
  active : Bool := false
  establishedWaiters : List (LeanIn.Task.Join (Except DriverError Unit)) := []
  closedWaiters : List (LeanIn.Task.Join (Except DriverError Unit)) := []

private def ServerControl.deactivateConnection (control : ServerControl) (connId : Nat) :
    IO ServerDeactivated :=
  control.state.atomically do
    let state ← get
    match state.connections.find? (fun (id, _) => id == connId) with
    | none => pure {}
    | some (_, entry) =>
        if !entry.active then pure {}
        else
          set { state with
                connections := updateServerEntry connId
                  (fun e => { e with
                                active := false
                                establishedWaiters := []
                                closedWaiters := [] })
                  state.connections }
          pure
            { active := true
              establishedWaiters := entry.establishedWaiters
              closedWaiters := entry.closedWaiters }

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

private structure ServerWaiterGroups where
  unitJoins : List (LeanIn.Task.Join (Except DriverError Unit)) := []
  connectionJoins : List (LeanIn.Task.Join (Except DriverError Nat)) := []

private def ServerControl.failAll (control : ServerControl) (error : DriverError) :
    IO ServerWaiterGroups :=
  control.state.atomically do
    let state ← get
    let mut groups : ServerWaiterGroups := {}
    groups := { groups with connectionJoins := state.acceptWaiters }
    for (_, entry) in state.connections do
      groups := { groups with
        unitJoins := groups.unitJoins ++ entry.establishedWaiters ++ entry.closedWaiters }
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
    set { state with
          stopped := true
          failure := some error
          commands := []
          stop? := none
          connections := deactivateEntries state.connections
          pendingAccepts := []
          acceptWaiters := [] }
    pure groups

/-! ## Opaque handles -/

private inductive ConnBackend where
  | client (control : Control)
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

/-! ## Client loop -/

private structure LoopRuntime where
  crypto : Quic.CryptoPrimitives
  clock : LeanIn.Runtime.Clock
  endpoint : QuicLeanin.Endpoint
  bridge : Bridge.Context
  control : Control

private def publishObservation (rt : LoopRuntime)
    (driver : QuicLeanin.DriverState Bridge.Trace) (counters : Counters) :
    LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO (rt.control.publishObservation (observationOf driver counters))
  liftIO (resolveAll push waiters (.ok ()))

private def failClientConnectionWaiters (rt : LoopRuntime) :
    LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO rt.control.failConnectionWaiters
  liftIO (resolveAll push waiters (.error (.engine .connectionClosed)))

private def notifyClientClosed (rt : LoopRuntime) :
    LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO rt.control.takeClosedWaiters
  liftIO (resolveAll push waiters (.ok ()))

private def failLoop (rt : LoopRuntime) (error : DriverError) :
    LeanIn.Task.EAsync DriverError Unit := do
  let _ ← captureNet rt.endpoint.close
  let push ← sharedPushE
  let waiters ← liftIO (rt.control.failAll error)
  liftIO (Bridge.freeSession rt.bridge)
  liftIO (resolveAll push waiters (.error error))

private def applyClientEffects (rt : LoopRuntime)
    (driver : QuicLeanin.DriverState Bridge.Trace) (counters : Counters)
    (actions : List Quic.Connection.Engine.Action) :
    LeanIn.Task.EAsync DriverError Counters := do
  let processed ← processActions rt.endpoint driver counters actions
  publishObservation rt driver processed.counters
  if processed.closed?.isSome || driver.state.status == .closed then
    failClientConnectionWaiters rt
  if driver.state.status == .closed then
    liftIO (Bridge.freeSession rt.bridge)
    notifyClientClosed rt
  pure processed.counters

private partial def processCommands (rt : LoopRuntime)
    (driver : QuicLeanin.DriverState Bridge.Trace) (counters : Counters)
    (commands : List Command) :
    LeanIn.Task.EAsync DriverError (Option (QuicLeanin.DriverState Bridge.Trace × Counters)) := do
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
                  pure (.ok result : Except DriverError Counters)
                catch error =>
                  pure (.error (error : DriverError))
              match effectsResult with
              | .error error =>
                  let push ← sharedPushE
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                  liftIO (resolveCommandsError push rest error)
                  throw error
              | .ok counters' =>
                  let push ← sharedPushE
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
                  processCommands rt driver' counters' rest
      | .shutdown reply =>
          let closeResult ← captureNet rt.endpoint.close
          let push ← sharedPushE
          let waiters ← liftIO (rt.control.failAll .handleClosed)
          liftIO (Bridge.freeSession rt.bridge)
          liftIO (resolveAll push waiters (.error .handleClosed))
          let result : Except DriverError Unit :=
            match closeResult with
            | .ok () => .ok ()
            | .error error => .error (.transport error)
          liftIO (LeanIn.Task.Join.resolveFirst reply push result)
          pure none

/-- Convert an engine deadline into a millisecond delay rounded up relative to `now`. -/
private def deadlineOffset (now : Quic.Time) (deadline? : Option Quic.Time) :
    Option Std.Time.Millisecond.Offset :=
  deadline?.map fun deadline =>
    if deadline ≤ now then
      Std.Time.Millisecond.Offset.ofNat 0
    else
      let remaining := deadline - now
      Std.Time.Millisecond.Offset.ofNat ((remaining + 999_999) / 1_000_000)

mutual
  private partial def clientLoopRun (rt : LoopRuntime)
      (driver : QuicLeanin.DriverState Bridge.Trace) (counters : Counters) :
      LeanIn.Task.EAsync DriverError Unit := do
    let commands ← liftIO rt.control.takeCommands
    match ← processCommands rt driver counters commands with
    | none => pure ()
    | some (driver, counters) =>
        let now ← liftIO rt.clock.now
        match driver.deadline with
        | some deadline =>
            if deadline ≤ now then
              advanceTimer rt driver counters now
            else
              parkOnce rt driver counters (some deadline)
        | none => parkOnce rt driver counters none

  private partial def advanceTimer (rt : LoopRuntime)
      (driver : QuicLeanin.DriverState Bridge.Trace) (counters : Counters) (now : Quic.Time) :
      LeanIn.Task.EAsync DriverError Unit := do
    match ← liftIO (Bridge.step rt.bridge rt.crypto now driver.state .timerExpired) with
    | .error error => throw error
    | .ok (state', actions) =>
        let driver' := driverOf state' driver.peerAddr actions
        let counters' ← applyClientEffects rt driver' counters actions
        clientLoopRun rt driver' counters'

  private partial def parkOnce (rt : LoopRuntime)
      (driver : QuicLeanin.DriverState Bridge.Trace) (counters : Counters)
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
      (driver : QuicLeanin.DriverState Bridge.Trace) (counters : Counters) (now : Quic.Time)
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
              let counters' ← applyClientEffects rt driver' counters actions
              clientLoopRun rt driver' counters'
      | .error .deadline =>
          let observeNow ← liftIO rt.clock.now
          advanceTimer rt driver counters observeNow
      | .error .cancelled => clientLoopRun rt driver counters
      | .error .closed => throw (.transport .closed)
      | .error error => throw (.transport error)
end

private partial def clientLoopWithCatch (rt : LoopRuntime)
    (driver : QuicLeanin.DriverState Bridge.Trace) (counters : Counters) :
    LeanIn.Task.EAsync DriverError Unit := do
  try
    clientLoopRun rt driver counters
  catch error =>
    failLoop rt (error : DriverError)

/-! ## Server loop -/

private structure ServerLoopRuntime where
  crypto : Quic.CryptoPrimitives
  clock : LeanIn.Runtime.Clock
  endpoint : QuicLeanin.Endpoint
  control : ServerControl
  engineConfig : Quic.Connection.Engine.Config
  credentials : TlsCredentials
  mintConnectionId : Nat → Quic.Bytes
  bridges : IO.Ref (List Bridge.Context)

private structure ServerConn where
  id : Nat
  driver : QuicLeanin.DriverState Bridge.Trace
  bridge : Bridge.Context
  counters : Counters

private def publishServerObservation (rt : ServerLoopRuntime)
    (connId : Nat) (driver : QuicLeanin.DriverState Bridge.Trace) (counters : Counters) :
    LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO (rt.control.publishObservation connId (observationOf driver counters))
  liftIO (resolveAll push waiters (.ok ()))

private def failServerEstablishedWaiters (rt : ServerLoopRuntime) (connId : Nat) :
    LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO (rt.control.failEstablishedWaiters connId)
  liftIO (resolveAll push waiters (.error (.engine .connectionClosed)))

private def failServerConnectionWaiters (rt : ServerLoopRuntime) (connId : Nat)
    (error : DriverError) : LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO (rt.control.failConnection connId error)
  liftIO (resolveAll push waiters (.error error))

private def notifyServerClosed (rt : ServerLoopRuntime) (connId : Nat) :
    LeanIn.Task.EAsync DriverError Unit := do
  let push ← sharedPushE
  let waiters ← liftIO (rt.control.takeClosedWaiters connId)
  liftIO (resolveAll push waiters (.ok ()))

private def applyServerEffects (rt : ServerLoopRuntime) (connId : Nat)
    (bridge : Bridge.Context) (driver : QuicLeanin.DriverState Bridge.Trace)
    (counters : Counters) (actions : List Quic.Connection.Engine.Action) :
    LeanIn.Task.EAsync DriverError Counters := do
  let processed ← processActions rt.endpoint driver counters actions
  publishServerObservation rt connId driver processed.counters
  if processed.closed?.isSome || driver.state.status == .closed then
    failServerEstablishedWaiters rt connId
  if driver.state.status == .closed then
    liftIO (Bridge.freeSession bridge)
    notifyServerClosed rt connId
  pure processed.counters

private def freeAllBridges (rt : ServerLoopRuntime) : LeanIn.Task.EAsync DriverError Unit := do
  let bridges ← liftIO rt.bridges.get
  for bridge in bridges do
    liftIO (Bridge.freeSession bridge)

private def failServerLoop (rt : ServerLoopRuntime) (error : DriverError) :
    LeanIn.Task.EAsync DriverError Unit := do
  let _ ← captureNet rt.endpoint.close
  let push ← sharedPushE
  let groups ← liftIO (rt.control.failAll error)
  freeAllBridges rt
  liftIO (resolveAll push groups.unitJoins (.error error))
  liftIO (resolveAllFor push groups.connectionJoins (.error error))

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
          freeAllBridges rt
          liftIO (resolveAll push groups.unitJoins (.error .handleClosed))
          liftIO (resolveAllFor push groups.connectionJoins (.error .handleClosed))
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
                      liftIO (Bridge.freeSession conn.bridge)
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                      failServerConnectionWaiters rt connId error
                      liftIO (resolveServerCommandsError push rest error)
                      throw error
              | .ok (state', actions) =>
                  let driver' := driverOf state' conn.driver.peerAddr actions
                  let effectsResult ←
                    try
                      let result ←
                        applyServerEffects rt connId conn.bridge driver' conn.counters actions
                      pure (.ok result : Except DriverError Counters)
                    catch error =>
                      pure (.error (error : DriverError))
                  match effectsResult with
                  | .error error =>
                      let push ← sharedPushE
                      liftIO (LeanIn.Task.Join.resolveFirst reply push (.error error))
                      liftIO (resolveServerCommandsError push rest error)
                      throw error
                  | .ok counters' =>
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
            match connections.find? (fun conn => conn.id == connId) with
            | some conn => liftIO (Bridge.freeSession conn.bridge)
            | none => pure ()
            liftIO (resolveAll push deactivated.establishedWaiters (.error .handleClosed))
            liftIO (resolveAll push deactivated.closedWaiters (.error .handleClosed))
            liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok ()))
            processServerCommands rt (dropServerConn connId connections) nextId rest

private def serverRoutes (connections : List ServerConn) : List QuicLeanin.LocalCid :=
  let indices := List.range connections.length
  indices.flatMap fun index =>
    match connections[index]? with
    | none => []
    | some conn => QuicLeanin.routeEntries index conn.driver.state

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
                  liftIO (Bridge.freeSession conn.bridge)
                  failServerConnectionWaiters rt conn.id error
                  pure rest'
              | .ok (state', actions) =>
                  let driver' := driverOf state' conn.driver.peerAddr actions
                  let counters' ←
                    applyServerEffects rt conn.id conn.bridge driver' conn.counters actions
                  if driver'.state.status == .closed then
                    pure rest'
                  else pure ({ conn with driver := driver', counters := counters' } :: rest')
          else pure (conn :: rest')
      | none => pure (conn :: rest')

private partial def handleServerDatagram (rt : ServerLoopRuntime)
    (connections : List ServerConn) (nextId : Nat)
    (received : LeanIn.Net.Udp.RecvFrom) (now : Quic.Time) :
    LeanIn.Task.EAsync DriverError (List ServerConn × Nat) := do
  let bytes := received.payload.toList
  let routes := serverRoutes connections
  match QuicLeanin.resolveRoute bytes routes with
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
                    liftIO (Bridge.freeSession conn.bridge)
                    failServerConnectionWaiters rt conn.id error
                    pure (dropServerConn conn.id connections, nextId)
            | .ok (state', actions) =>
                let driver' := driverOf state' conn.driver.peerAddr actions
                let counters' ←
                  applyServerEffects rt conn.id conn.bridge driver' counters actions
                pure (replaceServerConn
                  { conn with driver := driver', counters := counters' } connections, nextId)
  | .newConnection dcid _scid =>
      let connId := nextId
      let localCid := rt.mintConnectionId connId
      if routes.any (fun entry => entry.connectionId == localCid) then
        throw (.invalidConfiguration
          "minted connection ID duplicates an active connection ID")
      let config := QuicLeanin.connectionConfigForInitial rt.engineConfig dcid localCid
      let bridge ← liftIO (Bridge.Context.new config rt.credentials)
      liftIO (rt.bridges.modify fun current => current ++ [bridge])
      match ← liftIO (Bridge.create bridge rt.crypto) with
      | .error error => throw error
      | .ok (state0, actions0) =>
          let baseCounters : Counters :=
            { datagramsReceived := 1, bytesReceived := bytes.length }
          match ← liftIO (Bridge.step bridge rt.crypto now state0 (.receiveDatagram bytes)) with
          | .error error =>
              match error with
              | .engine _ =>
                  liftIO (Bridge.freeSession bridge)
                  pure (connections, nextId + 1)
              | _ =>
                  liftIO (Bridge.freeSession bridge)
                  throw error
          | .ok (state', actions') =>
              let actions := actions0 ++ actions'
              let driver' := driverOf state' (some received.source) actions
              let processed ←
                try
                  processActions rt.endpoint driver' baseCounters actions
                catch error =>
                  liftIO (Bridge.freeSession bridge)
                  throw (error : DriverError)
              liftIO (rt.control.registerConnection connId
                (observationOf driver' processed.counters))
              publishServerObservation rt connId driver' processed.counters
              if processed.closed?.isSome || driver'.state.status == .closed then
                failServerEstablishedWaiters rt connId
              if driver'.state.status == .closed then
                liftIO (Bridge.freeSession bridge)
                notifyServerClosed rt connId
              let conn : ServerConn :=
                { id := connId, driver := driver', bridge := bridge,
                  counters := processed.counters }
              let push ← sharedPushE
              match ← liftIO (rt.control.offerConnection connId) with
              | some reply =>
                  liftIO (LeanIn.Task.Join.resolveFirst reply push (.ok connId))
              | none => pure ()
              let connections' :=
                if driver'.state.status == .closed then connections
                else connections ++ [conn]
              pure (connections', nextId + 1)

private partial def serverLoopRun (rt : ServerLoopRuntime)
    (connections : List ServerConn) (nextId : Nat) :
    LeanIn.Task.EAsync DriverError Unit := do
  let commands ← liftIO rt.control.takeCommands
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
    | .ok client => pure (QuicLeanin.Endpoint.pinnedClient client)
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
    | .ok client => pure (QuicLeanin.Endpoint.pinnedClient client)
    | .error error => throw (.transport error)
  let address ←
    try
      liftIOEndpoint endpoint.localAddr
    catch error =>
      let _ ← captureNet endpoint.close
      throw (error : DriverError)
  let control ← liftIO ServerControl.new
  let bridges ← liftIO (IO.mkRef ([] : List Bridge.Context))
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
