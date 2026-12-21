import LeaninQuic
import LeaninQuicCheck.Check
import LeaninQuicCheck.Crypto
import LeaninQuicCheck.Handshake
import LeanIn
import LeanIn.Net.Udp

/-!
# Error-behavior checks

Deterministic checks for the public `LeaninQuic` error surface: engine refusals on caller
commands leave connection observations and transport sends unchanged, locally closed handles and
closed connections refuse with distinct typed errors, dropped and refused datagrams stay
isolated per connection, endpoint transport failures surface to pending waiters and stop each
carrier loop cleanly with one endpoint close and no remaining timers, and error representations
carry no connection identity token. All checks run over an in-memory endpoint bank with the
deterministic fake crypto/handshake seams and an explicit `LeanIn.Runtime.HarnessClock`.
-/

namespace LeaninQuicCheck

namespace ErrorsInternal

open LeaninQuic

private abbrev IOAsync := LeanIn.Task.EAsync IO.Error

private def bytesOf (text : String) : Quic.Bytes := text.toUTF8.toList

private def containsSubstr (text sub : String) : Bool :=
  (text.splitOn sub).length > 1

private def liftIOC {ε α : Type} (action : IO α) : LeanIn.Task.EAsync ε α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO action)

private def captureCarrier {α : Type} (action : LeanIn.Task.EAsync CarrierError α) :
    IOAsync (Except CarrierError α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def captureNet {α : Type} (action : LeanIn.Task.EAsync LeanIn.Net.Error α) :
    IOAsync (Except LeanIn.Net.Error α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def mustCarrier {α : Type} (label : String)
    (action : LeanIn.Task.EAsync CarrierError α) : IOAsync α := do
  match ← captureCarrier action with
  | .ok value => pure value
  | .error error => throw (.userError s!"{label} failed: {reprStr error}")

private def expectCarrierError {α : Type} (label : String)
    (action : LeanIn.Task.EAsync CarrierError α) : IOAsync CarrierError := do
  match ← captureCarrier action with
  | .error error => pure error
  | .ok _ => throw (.userError s!"{label}: expected a typed error, observed success")

private def outstandingCarrier {α : Type} (result : Except CarrierError α)
    (label : String) : IOAsync α :=
  match result with
  | .ok value => pure value
  | .error error => throw (.userError s!"{label} failed: {reprStr error}")

private def carrierErrorOf {α : Type} : Except CarrierError α → Option CarrierError
  | .error error => some error
  | .ok _ => none

private def spawnCarrierTask {α : Type}
    (action : LeanIn.Task.EAsync CarrierError α) :
    IOAsync (LeanIn.Task.Task (Except IO.Error (Except CarrierError α))) :=
  LeanIn.Task.MonadAsync.spawn (captureCarrier action)

private def awaitCarrierTask {α : Type}
    (task : LeanIn.Task.Task (Except IO.Error (Except CarrierError α))) :
    IOAsync (Except CarrierError α) :=
  LeanIn.Task.MonadAwait.await task

private def awaitJoinResult {ε ε' α : Type}
    (j : LeanIn.Task.Join (Except ε α)) : LeanIn.Task.EAsync ε' (Except ε α) :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady j ctx (fun r ctx' => k (.ok r) ctx')⟩

private def awaitUnitJoin {ε : Type} (j : LeanIn.Task.Join Unit) :
    LeanIn.Task.EAsync ε Unit :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady j ctx (fun _ ctx' => k (.ok ()) ctx')⟩

private def getPush {ε : Type} :
    LeanIn.Task.EAsync ε (LeanIn.Task.Item → BaseIO Unit) :=
  LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.resumeShared

private def makeRecvFrom (payload : List UInt8) (source : Std.Net.SocketAddress) :
    LeanIn.Net.Udp.RecvFrom :=
  { payload := ByteArray.mk payload.toArray
    source := source
    datagramSize := payload.length
    truncated := false }

private def sameAddr (a b : Std.Net.SocketAddress) : Bool :=
  decide (a = b)

-- Engine configuration and deterministic fake seams ---------------------------------------

private def clientEngineConfig : Quic.Connection.Engine.Config :=
  { role := .client
    localTransportParameters := fakeClientTransportParameters
    initialDcid := fakeInitialDcid
    localInitialScid := fakeClientScid
    originalDcid := fakeInitialDcid
    alpnProtocols := [fakeAlpn] }

private def serverTemplate : Quic.Connection.Engine.Config :=
  { role := .server
    localTransportParameters := fakeServerTransportParameters
    initialDcid := fakeInitialDcid
    localInitialScid := fakeServerScid
    originalDcid := fakeInitialDcid
    alpnProtocols := [fakeAlpn] }

private def serverAddr : Std.Net.SocketAddress := LeanIn.Runtime.loopback 9000
private def clientAddrA : Std.Net.SocketAddress := LeanIn.Runtime.loopback 5001
private def clientAddrB : Std.Net.SocketAddress := LeanIn.Runtime.loopback 5002

private def mintedCid (index : Nat) : Quic.Bytes :=
  [0x51, 0x55, 0x49, 0x43, UInt8.ofNat (index + 1)]

private def varintOfNat (n : Nat) : Quic.Varint :=
  match Quic.Varint.ofNat? n with
  | .ok value => value
  | .error _ => ⟨0, by decide⟩

private def serverConfig (clock : LeanIn.Runtime.Clock) :
    ServerConfig FakeHandshakeSession :=
  { engineConfig := serverTemplate
    crypto := fakeCrypto
    handshake := fakeHandshakeDefault
    clock := clock
    mintConnectionId := mintedCid
    bindAddr := serverAddr }

private def clientConfig (clock : LeanIn.Runtime.Clock)
    (localAddr : Std.Net.SocketAddress) (serverCid : Quic.Bytes) :
    ClientConfig FakeHandshakeSession :=
  let handshakeConfig : FakeHandshakeConfig :=
    { defaultFakeHandshakeConfig with
        serverTransportParameters :=
          { fakeServerTransportParameters with
              initialSourceConnectionId := some serverCid } }
  { engineConfig := clientEngineConfig
    crypto := fakeCrypto
    handshake := fakeHandshake handshakeConfig
    clock := clock
    remoteAddr := serverAddr
    bindAddr := localAddr }

private def lowServerTransportParameters (serverCid : Quic.Bytes) :
    Quic.TransportParameters :=
  { fakeServerTransportParameters with
      initialSourceConnectionId := some serverCid
      initialMaxData := some (varintOfNat 4)
      initialMaxStreamDataBidiLocal := some (varintOfNat 4)
      initialMaxStreamDataBidiRemote := some (varintOfNat 4)
      initialMaxStreamDataUni := some (varintOfNat 4)
      initialMaxStreamsBidi := some (varintOfNat 2)
      initialMaxStreamsUni := some (varintOfNat 2) }

private def lowHandshake (serverCid : Quic.Bytes) : Quic.Handshake FakeHandshakeSession :=
  fakeHandshake
    { defaultFakeHandshakeConfig with
        serverTransportParameters := lowServerTransportParameters serverCid }

private def lowServerConfig (clock : LeanIn.Runtime.Clock) :
    ServerConfig FakeHandshakeSession :=
  { engineConfig :=
      { serverTemplate with
          localTransportParameters := lowServerTransportParameters (mintedCid 0) }
    crypto := fakeCrypto
    handshake := lowHandshake (mintedCid 0)
    clock := clock
    mintConnectionId := mintedCid
    bindAddr := serverAddr }

private def lowClientConfig (clock : LeanIn.Runtime.Clock)
    (localAddr : Std.Net.SocketAddress) (serverCid : Quic.Bytes) :
    ClientConfig FakeHandshakeSession :=
  { engineConfig := clientEngineConfig
    crypto := fakeCrypto
    handshake := lowHandshake serverCid
    clock := clock
    remoteAddr := serverAddr
    bindAddr := localAddr }

-- In-memory endpoint bank with transport-failure injection --------------------------------

private structure RecvCall where
  id : Nat := 0
  parked : Bool := false
  outcome : String := "pending"

private structure EndpointState where
  sendLog : List (List UInt8 × Std.Net.SocketAddress) := []
  sentBytes : Nat := 0
  sendCalls : Nat := 0
  incoming : List (List UInt8 × Std.Net.SocketAddress) := []
  recvWaiter : Option (Nat × LeanIn.Task.Join
    (Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom)) := none
  nextRecvId : Nat := 0
  calls : List RecvCall := []
  dataDelivered : Nat := 0
  parked : Bool := false
  retainedParked : Bool := false
  parkCount : Nat := 0
  lastDeadlineMs : Option Nat := none
  closeCount : Nat := 0
  failSend : Bool := false
  failClose : Bool := false
  notifyWaiters : List (LeanIn.Task.Join Unit) := []

private structure Bank where
  state : Std.Mutex (List (Std.Net.SocketAddress × EndpointState))

private structure EndpointSnapshot where
  sendLog : List (List UInt8 × Std.Net.SocketAddress)
  sentBytes : Nat
  sendCalls : Nat
  closeCount : Nat
  dataDelivered : Nat
  parkCount : Nat
  parked : Bool
  lastDeadlineMs : Option Nat

private def getEndpoint (addr : Std.Net.SocketAddress)
    (entries : List (Std.Net.SocketAddress × EndpointState)) : Option EndpointState :=
  match entries.find? (fun entry => sameAddr entry.1 addr) with
  | none => none
  | some (_, state) => some state

private def updateEndpoint (addr : Std.Net.SocketAddress)
    (f : EndpointState → EndpointState)
    (entries : List (Std.Net.SocketAddress × EndpointState)) :
    List (Std.Net.SocketAddress × EndpointState) :=
  entries.map fun (entryAddr, state) =>
    if sameAddr entryAddr addr then (entryAddr, f state) else (entryAddr, state)

private def Bank.new (addresses : List Std.Net.SocketAddress) : IO Bank := do
  let state ← Std.Mutex.new
    (addresses.map fun addr => (addr, ({} : EndpointState)))
  pure { state := state }

private def Bank.snapshot (bank : Bank) (addr : Std.Net.SocketAddress) :
    IO EndpointSnapshot :=
  bank.state.atomically do
    let entries ← get
    match getEndpoint addr entries with
    | none =>
        pure ({ sendLog := [], sentBytes := 0, sendCalls := 0, closeCount := 0,
                dataDelivered := 0, parkCount := 0, parked := false,
                lastDeadlineMs := none } : EndpointSnapshot)
    | some state =>
        pure ({ sendLog := state.sendLog
                sentBytes := state.sentBytes
                sendCalls := state.sendCalls
                closeCount := state.closeCount
                dataDelivered := state.dataDelivered
                parkCount := state.parkCount
                parked := state.parked
                lastDeadlineMs := state.lastDeadlineMs } : EndpointSnapshot)

private def Bank.setFailSend (bank : Bank) (addr : Std.Net.SocketAddress)
    (enabled : Bool) : IO Unit :=
  bank.state.atomically do
    let entries ← get
    set (updateEndpoint addr (fun st => { st with failSend := enabled }) entries)

private def Bank.setFailClose (bank : Bank) (addr : Std.Net.SocketAddress)
    (enabled : Bool) : IO Unit :=
  bank.state.atomically do
    let entries ← get
    set (updateEndpoint addr (fun st => { st with failClose := enabled }) entries)

private def markCallOutcome (id : Nat) (outcome : String) (calls : List RecvCall) :
    List RecvCall :=
  calls.map fun call =>
    if call.id == id && call.outcome == "pending" then
      { call with outcome := outcome }
    else call

private def Bank.deliverInternal (bank : Bank) (target : Std.Net.SocketAddress)
    (source : Std.Net.SocketAddress) (bytes : List UInt8) (recordSend : Bool) :
    LeanIn.Task.EAsync LeanIn.Net.Error Unit := do
  let push ← getPush (ε := LeanIn.Net.Error)
  liftIOC (bank.state.atomically do
    let entries ← get
    let entries1 :=
      if recordSend then
        updateEndpoint source (fun st =>
          { st with
              sendLog := st.sendLog ++ [(bytes, target)]
              sentBytes := st.sentBytes + bytes.length
              sendCalls := st.sendCalls + 1 }) entries
      else entries
    match getEndpoint target entries1 with
    | none => pure ()
    | some targetState =>
        match targetState.recvWaiter with
        | some (callId, reply) =>
            let updated :=
              { targetState with
                  recvWaiter := none
                  parked := false
                  retainedParked := false
                  dataDelivered := targetState.dataDelivered + 1
                  calls := markCallOutcome callId "data" targetState.calls }
            set (updateEndpoint target (fun _ => updated) entries1)
            let accepted ← LeanIn.Task.Join.resolveFirst? reply push
              (.ok (makeRecvFrom bytes source))
            if !accepted then
              let entries3 ← get
              set (updateEndpoint target (fun st =>
                { st with incoming := st.incoming ++ [(bytes, source)] }) entries3)
        | none =>
            set (updateEndpoint target (fun st =>
              { st with incoming := st.incoming ++ [(bytes, source)] }) entries1))

private def Bank.sendTo (bank : Bank) (source : Std.Net.SocketAddress)
    (payload : ByteArray) (target : Std.Net.SocketAddress) :
    LeanIn.Task.EAsync LeanIn.Net.Error Unit := do
  let failing ← liftIOC (bank.state.atomically do
    let entries ← get
    match getEndpoint source entries with
    | none => pure false
    | some state => pure state.failSend)
  if failing then
    liftIOC (bank.state.atomically do
      let entries ← get
      set (updateEndpoint source
        (fun st => { st with sendCalls := st.sendCalls + 1 }) entries)
      pure ())
    throw (.io "injected send failure")
  else
    Bank.deliverInternal bank target source payload.toList true

private def Bank.deliverRaw (bank : Bank) (target : Std.Net.SocketAddress)
    (source : Std.Net.SocketAddress) (bytes : List UInt8) :
    LeanIn.Task.EAsync LeanIn.Net.Error Unit :=
  Bank.deliverInternal bank target source bytes false

private def Bank.closeEndpoint (bank : Bank) (addr : Std.Net.SocketAddress) :
    LeanIn.Task.EAsync LeanIn.Net.Error Unit := do
  let push ← getPush (ε := LeanIn.Net.Error)
  let outcome ← liftIOC (bank.state.atomically do
    let entries ← get
    match getEndpoint addr entries with
    | none =>
        set (updateEndpoint addr
          (fun st => { st with closeCount := st.closeCount + 1 }) entries)
        pure (false, (none : Option (Nat × LeanIn.Task.Join
          (Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom))))
    | some state =>
        if state.failClose then
          set (updateEndpoint addr
            (fun st => { st with closeCount := st.closeCount + 1 }) entries)
          pure (true, (none : Option (Nat × LeanIn.Task.Join
            (Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom))))
        else
          let waiter? := state.recvWaiter
          let calls := match waiter? with
            | some (id, _) => markCallOutcome id "closed" state.calls
            | none => state.calls
          set (updateEndpoint addr (fun st =>
            { st with
                closeCount := st.closeCount + 1
                recvWaiter := none
                parked := false
                retainedParked := false
                calls := calls }) entries)
          pure (false, waiter?))
  let (failing, waiter?) := outcome
  if failing then
    throw (.io "injected close failure")
  match waiter? with
  | some (_, reply) =>
      let _ ← liftIOC (LeanIn.Task.Join.resolveFirst? reply push (.error .closed))
      pure ()
  | none => pure ()

private def Bank.failParkedReceive (bank : Bank) (addr : Std.Net.SocketAddress)
    (error : LeanIn.Net.Error) : IOAsync Unit := do
  let push ← getPush (ε := IO.Error)
  let waiter? ← liftIOC (bank.state.atomically do
    let entries ← get
    match getEndpoint addr entries with
    | none => pure (none : Option (LeanIn.Task.Join
        (Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom)))
    | some state =>
        match state.recvWaiter with
        | some (callId, reply) =>
            set (updateEndpoint addr (fun st =>
              { st with
                  recvWaiter := none
                  parked := false
                  retainedParked := false
                  calls := markCallOutcome callId "error" st.calls }) entries)
            pure (some reply)
        | none => pure none)
  match waiter? with
  | none => throw (.userError "no parked receive to fail")
  | some reply =>
      let _ ← liftIOC (LeanIn.Task.Join.resolveFirst? reply push (.error error))
      pure ()

private inductive RecvSetup where
  | missing
  | immediate (rf : LeanIn.Net.Udp.RecvFrom)
  | parked (callId : Nat) (waiters : List (LeanIn.Task.Join Unit))

private def Bank.recvFromWith (bank : Bank) (addr : Std.Net.SocketAddress)
    (clock : LeanIn.Runtime.Clock)
    (controls : LeanIn.Net.Udp.RecvFromControls) :
    LeanIn.Task.EAsync LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom := do
  let push ← getPush (ε := LeanIn.Net.Error)
  let reply ← liftIOC
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join
      (Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom)))
  let requestedMs? : Option Nat := controls.deadline.map fun offset => offset.toInt.toNat
  let setup : RecvSetup ← liftIOC (bank.state.atomically do
    let entries ← get
    match getEndpoint addr entries with
    | none => pure .missing
    | some state =>
        match state.incoming with
        | (bytes, source) :: rest =>
            let callId := state.nextRecvId
            let call : RecvCall :=
              { id := callId, parked := false, outcome := "data" }
            set (updateEndpoint addr (fun st =>
              { st with
                  incoming := rest
                  nextRecvId := st.nextRecvId + 1
                  calls := st.calls ++ [call]
                  dataDelivered := st.dataDelivered + 1
                  parked := false }) entries)
            pure (.immediate (makeRecvFrom bytes source))
        | [] =>
            let callId := state.nextRecvId
            let call : RecvCall :=
              { id := callId, parked := true, outcome := "pending" }
            let waiters := state.notifyWaiters
            set (updateEndpoint addr (fun st =>
              { st with
                  nextRecvId := st.nextRecvId + 1
                  calls := st.calls ++ [call]
                  recvWaiter := some (callId, reply)
                  parked := true
                  retainedParked := controls.stop.isNone
                  parkCount := st.parkCount + 1
                  lastDeadlineMs := requestedMs?
                  notifyWaiters := [] }) entries)
            pure (.parked callId waiters))
  match setup with
  | .missing => throw (.io "endpoint missing")
  | .immediate rf => pure rf
  | .parked callId waiters =>
      for waiter in waiters do
        let _ ← liftIOC (LeanIn.Task.Join.resolveFirst? waiter push ())
      let stopWatch? ← match controls.stop with
        | none => pure (none : Option Nat)
        | some stop =>
            let stopAct : IO Unit := do
              let _ ← LeanIn.Task.Join.resolveFirst? reply push (.error .cancelled)
              pure ()
            liftIOC (LeanIn.Task.Cancel.watch stop.token stopAct)
      let timerArm ← match controls.deadline with
        | none => pure (none : Option (LeanIn.Task.Cancel × IO Unit))
        | some offset => do
            let token ← liftIOC (LeanIn.Task.Cancel.new : IO LeanIn.Task.Cancel)
            let fire : IO Unit := do
              unless ← LeanIn.Task.Cancel.isSet token do
                let _ ← LeanIn.Task.Join.resolveFirst? reply push (.error .deadline)
                pure ()
            let retire ← liftIOC (clock.scheduleCancel offset token fire (pure ()))
            pure (some (token, retire))
      let result ← awaitJoinResult reply
      liftIOC (bank.state.atomically do
        let entries ← get
        let outcome : String :=
          match result with
          | .ok _ => "data"
          | .error .cancelled => "cancelled"
          | .error .deadline => "deadline"
          | .error .closed => "closed"
          | .error _ => "error"
        set (updateEndpoint addr (fun st =>
          let st1 :=
            match st.recvWaiter with
            | some (wid, _) =>
                if wid == callId then
                  { st with recvWaiter := none, parked := false, retainedParked := false }
                else st
            | none => st
          { st1 with calls := markCallOutcome callId outcome st1.calls }) entries)
        pure ())
      match controls.stop, stopWatch? with
      | some stop, some wid => liftIOC (LeanIn.Task.Cancel.unwatch stop.token wid)
      | _, _ => pure ()
      match timerArm with
      | none => pure ()
      | some (token, retire) =>
          liftIOC do
            LeanIn.Task.Cancel.set token
            retire
      match result with
      | .ok rf => pure rf
      | .error error => throw error

private def Bank.endpoint (bank : Bank) (addr : Std.Net.SocketAddress) :
    LeaninQuic.Endpoint :=
  { sendTo := fun payload target => Bank.sendTo bank addr payload target
    recvFromWith? := fun clock controls => Bank.recvFromWith bank addr clock controls
    close := Bank.closeEndpoint bank addr
    localAddr := pure addr }

private partial def Bank.awaitParked (bank : Bank) (addr : Std.Net.SocketAddress)
    (after : Option Nat := none) : IOAsync Unit := do
  let wake ← liftIOC (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let ready ← liftIOC (bank.state.atomically do
    let entries ← get
    match getEndpoint addr entries with
    | none => pure true
    | some state =>
        let countOk := match after with
          | none => true
          | some threshold => state.parkCount > threshold
        if state.parked && countOk then
          pure true
        else
          set (updateEndpoint addr (fun st =>
            { st with notifyWaiters := st.notifyWaiters ++ [wake] }) entries)
          pure false)
  if ready then pure ()
  else do
    let _ ← awaitUnitJoin (ε := IO.Error) wake
    Bank.awaitParked bank addr after

private partial def Bank.awaitIdle (bank : Bank) (addr : Std.Net.SocketAddress)
    (expectedDelivered : Nat) : IOAsync Unit := do
  let wake ← liftIOC (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let ready ← liftIOC (bank.state.atomically do
    let entries ← get
    match getEndpoint addr entries with
    | none => pure true
    | some state =>
        if state.parked && state.dataDelivered >= expectedDelivered then pure true
        else
          set (updateEndpoint addr (fun st =>
            { st with notifyWaiters := st.notifyWaiters ++ [wake] }) entries)
          pure false)
  if ready then pure ()
  else do
    let _ ← awaitUnitJoin (ε := IO.Error) wake
    Bank.awaitIdle bank addr expectedDelivered

private partial def Bank.awaitAllParked (bank : Bank)
    (addrs : List Std.Net.SocketAddress) : IOAsync Unit := do
  match addrs with
  | [] => pure ()
  | addr :: rest =>
      Bank.awaitParked bank addr
      Bank.awaitAllParked bank rest

private partial def Bank.awaitParkedRetained (bank : Bank) (addr : Std.Net.SocketAddress)
    (after : Option Nat := none) : IOAsync Unit := do
  let wake ← liftIOC (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let ready ← liftIOC (bank.state.atomically do
    let entries ← get
    match getEndpoint addr entries with
    | none => pure true
    | some state =>
        let countOk := match after with
          | none => true
          | some threshold => state.parkCount > threshold
        if state.parked && (countOk || state.retainedParked) then
          pure true
        else
          set (updateEndpoint addr (fun st =>
            { st with notifyWaiters := st.notifyWaiters ++ [wake] }) entries)
          pure false)
  if ready then pure ()
  else do
    let _ ← awaitUnitJoin (ε := IO.Error) wake
    Bank.awaitParkedRetained bank addr after

private def spawnAndPark {α : Type}
    (bank : Bank) (addr : Std.Net.SocketAddress)
    (action : LeanIn.Task.EAsync CarrierError α) :
    IOAsync (LeanIn.Task.Task (Except IO.Error (Except CarrierError α))) := do
  let before ← liftIOC (Bank.snapshot bank addr)
  let task ← spawnCarrierTask action
  Bank.awaitParked bank addr (after := some before.parkCount)
  pure task

/-- Spawn a client command task, prove the client loop drained it with a public round-trip
command, and wait for the client endpoint to be parked on its retained receive. -/
private def spawnClientAndPark {α : Type}
    (bank : Bank) (addr : Std.Net.SocketAddress) (handle : ConnectionHandle)
    (action : LeanIn.Task.EAsync CarrierError α) :
    IOAsync (LeanIn.Task.Task (Except IO.Error (Except CarrierError α))) := do
  let before ← liftIOC (Bank.snapshot bank addr)
  let task ← spawnCarrierTask action
  let _ ← mustCarrier "client command turn barrier"
    (LeaninQuic.ConnectionHandle.waitEstablished handle)
  Bank.awaitParkedRetained bank addr (after := some before.parkCount)
  pure task

private def observe (handle : ConnectionHandle) : IOAsync ConnectionObservation :=
  liftIOC (LeaninQuic.ConnectionHandle.observation handle)

private def startPair (clock : LeanIn.Runtime.Clock) (bank : Bank) :
    IOAsync (ConnectionHandle × ConnectionHandle × ServerHandle) := do
  let server ← mustCarrier "server start"
    (LeaninQuic.Server.startWithEndpoint (serverConfig clock)
      (Bank.endpoint bank serverAddr))
  let client ← mustCarrier "client start"
    (LeaninQuic.Client.startWithEndpoint
      (clientConfig clock clientAddrA (mintedCid 0))
      (Bank.endpoint bank clientAddrA))
  let serverConn ← mustCarrier "accept connection"
    (LeaninQuic.ServerHandle.acceptConnection server)
  let _ ← mustCarrier "server connection established"
    (LeaninQuic.ConnectionHandle.waitEstablished serverConn)
  let _ ← mustCarrier "client established"
    (LeaninQuic.ConnectionHandle.waitEstablished client)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  pure (client, serverConn, server)

private def startPairLow (clock : LeanIn.Runtime.Clock) (bank : Bank) :
    IOAsync (ConnectionHandle × ConnectionHandle × ServerHandle) := do
  let server ← mustCarrier "low server start"
    (LeaninQuic.Server.startWithEndpoint (lowServerConfig clock)
      (Bank.endpoint bank serverAddr))
  let client ← mustCarrier "low client start"
    (LeaninQuic.Client.startWithEndpoint
      (lowClientConfig clock clientAddrA (mintedCid 0))
      (Bank.endpoint bank clientAddrA))
  let serverConn ← mustCarrier "low accept connection"
    (LeaninQuic.ServerHandle.acceptConnection server)
  let _ ← mustCarrier "low server connection established"
    (LeaninQuic.ConnectionHandle.waitEstablished serverConn)
  let _ ← mustCarrier "low client established"
    (LeaninQuic.ConnectionHandle.waitEstablished client)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  pure (client, serverConn, server)

-- Pure route drop policy -------------------------------------------------------------------

private def dropPureCases : List CheckCase :=
  [ checkEq "empty datagram drops malformed" (DatagramRoute.drop .malformed)
      (resolveRoute [] []),
    checkEq "truncated long header drops malformed" (DatagramRoute.drop .malformed)
      (resolveRoute [0xc0, 0x00] []),
    checkEq "unknown short header drops unknownRoute" (DatagramRoute.drop .unknownRoute)
      (resolveRoute [0x40, 0xaa, 0xbb, 0xcc] []),
    checkEq "unsupported version drops unsupportedVersion"
      (DatagramRoute.drop .unsupportedVersion)
      (resolveRoute [0xc0, 0x00, 0x00, 0x00, 0x02, 0x01, 0xff] []),
    checkEq "unsupported long packet type drops malformed" (DatagramRoute.drop .malformed)
      (resolveRoute [0xf0, 0x00, 0x00, 0x00, 0x01, 0x02, 0xaa, 0xbb, 0x01, 0xcc,
        0x00, 0x01, 0x00] []) ]

-- Scenario: engine refusals on caller commands leave state and sends unchanged ---------------

private def engineRefusalsProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPairLow clock bank

  let preFlush ← liftIOC (Bank.snapshot bank serverAddr)
  let s1 ← mustCarrier "open s1" (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write ok" (LeaninQuic.StreamHandle.write s1 (bytesOf "ok"))
  let _ ← mustCarrier "flush ok" (LeaninQuic.StreamHandle.flush s1)
  Bank.awaitIdle bank serverAddr (preFlush.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let srv1 ← mustCarrier "accept s1" (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let read1 ← mustCarrier "read ok" (LeaninQuic.StreamHandle.read srv1 2)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  -- Invalid stream transition: second finish after a completed finish refuses without change.
  let preFinish ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "finish s1" (LeaninQuic.StreamHandle.finish s1)
  Bank.awaitIdle bank serverAddr (preFinish.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let preFinClientObs ← observe client
  let preFinServerObs ← observe serverConn
  let preFinClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let preFinServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let finishAgain ← expectCarrierError "second finish"
    (LeaninQuic.StreamHandle.finish s1)
  let postFinClientObs ← observe client
  let postFinServerObs ← observe serverConn
  let postFinClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let postFinServerSnap ← liftIOC (Bank.snapshot bank serverAddr)

  -- Wrong direction: server flushes on a receive-only stream and client reads a send-only stream.
  let cuni ← mustCarrier "open cuni" (LeaninQuic.ConnectionHandle.openStream client .uni)
  let _ ← mustCarrier "write u" (LeaninQuic.StreamHandle.write cuni (bytesOf "u"))
  let preUFlush ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "flush u" (LeaninQuic.StreamHandle.flush cuni)
  Bank.awaitIdle bank serverAddr (preUFlush.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let suni ← mustCarrier "accept cuni" (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let _ ← mustCarrier "write local x" (LeaninQuic.StreamHandle.write suni (bytesOf "x"))
  let preDirServerObs ← observe serverConn
  let preDirServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let serverDirRefusal ← expectCarrierError "flush on receive-only stream"
    (LeaninQuic.StreamHandle.flush suni)
  let postDirServerObs ← observe serverConn
  let postDirServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let preDirClientObs ← observe client
  let preDirClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let clientDirRefusal ← expectCarrierError "read on send-only stream"
    (LeaninQuic.StreamHandle.read cuni 4)
  let postDirClientObs ← observe client
  let postDirClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let readU ← mustCarrier "server reads u" (LeaninQuic.StreamHandle.read suni 2)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  -- Codec overflow: unrepresentable application error codes are refused locally.
  let s2 ← mustCarrier "open s2" (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let preCodecObs ← observe client
  let preCodecSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let resetOverflow ← expectCarrierError "reset overflow"
    (LeaninQuic.StreamHandle.reset s2 (2 ^ 62))
  let stopOverflow ← expectCarrierError "stopSending overflow"
    (LeaninQuic.StreamHandle.stopSending s2 (2 ^ 62))
  let postCodecObs ← observe client
  let postCodecSnap ← liftIOC (Bank.snapshot bank clientAddrA)

  -- Flow control: a flush beyond the negotiated send limit refuses, then a valid reset works.
  let _ ← mustCarrier "write oversized" (LeaninQuic.StreamHandle.write s2 (bytesOf "12345"))
  let preFlowObs ← observe client
  let preFlowSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let flowRefusal ← expectCarrierError "flush over flow limit"
    (LeaninQuic.StreamHandle.flush s2)
  let postFlowObs ← observe client
  let postFlowSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let preResetSrv ← liftIOC (Bank.snapshot bank serverAddr)
  let validReset ← captureCarrier (LeaninQuic.StreamHandle.reset s2 7)
  Bank.awaitIdle bank serverAddr (preResetSrv.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let srvS2 ← mustCarrier "accept reset stream"
    (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let resetRead ← mustCarrier "read reset stream"
    (LeaninQuic.StreamHandle.read srvS2 0)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  -- Stream limit: opening beyond negotiated bidi credit refuses; uni credit stays available.
  let preLimitObs ← observe client
  let preLimitSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let limitRefusal ← expectCarrierError "open beyond bidi limit"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let postLimitObs ← observe client
  let postLimitSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let cuni2 ← mustCarrier "open cuni2" (LeaninQuic.ConnectionHandle.openStream client .uni)
  let _ ← mustCarrier "write q" (LeaninQuic.StreamHandle.write cuni2 (bytesOf "q"))
  let preUniFlush ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "flush q" (LeaninQuic.StreamHandle.flush cuni2)
  Bank.awaitIdle bank serverAddr (preUniFlush.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let srvCuni2 ← mustCarrier "accept cuni2" (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let readQ ← mustCarrier "read q" (LeaninQuic.StreamHandle.read srvCuni2 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let shutdownClient ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown client)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "control: first read returned written bytes"
        (ReadResult.data (bytesOf "ok") false) read1,
      checkEq "control: server read send-only stream byte"
        (ReadResult.data (bytesOf "u") false) readU,
      checkEq "second finish refuses engine invalidTransition"
        (CarrierError.engine (.stream .invalidTransition)) finishAgain,
      checkEq "second finish leaves client observation unchanged"
        preFinClientObs postFinClientObs,
      checkEq "second finish leaves server connection observation unchanged"
        preFinServerObs postFinServerObs,
      checkEq "second finish sends no client datagram"
        preFinClientSnap.sendLog.length postFinClientSnap.sendLog.length,
      checkEq "second finish sends no server datagram"
        preFinServerSnap.sendLog.length postFinServerSnap.sendLog.length,
      checkEq "flush on receive-only stream refuses engine invalidTransition"
        (CarrierError.engine (.stream .invalidTransition)) serverDirRefusal,
      checkEq "wrong-direction server refusal leaves server observation unchanged"
        preDirServerObs postDirServerObs,
      checkEq "wrong-direction server refusal sends no datagram"
        preDirServerSnap.sendLog.length postDirServerSnap.sendLog.length,
      checkEq "read on send-only stream refuses engine invalidTransition"
        (CarrierError.engine (.stream .invalidTransition)) clientDirRefusal,
      checkEq "wrong-direction client refusal leaves client observation unchanged"
        preDirClientObs postDirClientObs,
      checkEq "wrong-direction client refusal sends no datagram"
        preDirClientSnap.sendLog.length postDirClientSnap.sendLog.length,
      checkEq "reset with out-of-range code refuses engine codec overflow"
        (CarrierError.engine (.codec .overflow)) resetOverflow,
      checkEq "stopSending with out-of-range code refuses engine codec overflow"
        (CarrierError.engine (.codec .overflow)) stopOverflow,
      checkEq "codec refusals leave client observation unchanged"
        preCodecObs postCodecObs,
      checkEq "codec refusals send no datagram"
        preCodecSnap.sendLog.length postCodecSnap.sendLog.length,
      checkEq "flush over flow limit refuses engine flowControlExceeded"
        (CarrierError.engine (.stream .flowControlExceeded)) flowRefusal,
      checkEq "flow refusal leaves client observation unchanged"
        preFlowObs postFlowObs,
      checkEq "flow refusal sends no datagram"
        preFlowSnap.sendLog.length postFlowSnap.sendLog.length,
      checkEq "valid reset after flow refusal resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) validReset,
      checkEq "reset stream delivers reset code to peer"
        (ReadResult.reset 7) resetRead,
      checkEq "open beyond bidi limit refuses engine streamLimitExceeded"
        (CarrierError.engine (.stream .streamLimitExceeded)) limitRefusal,
      checkEq "stream-limit refusal leaves client observation unchanged"
        preLimitObs postLimitObs,
      checkEq "stream-limit refusal sends no datagram"
        preLimitSnap.sendLog.length postLimitSnap.sendLog.length,
      checkEq "valid control opens uni stream within limit and exchanges data"
        (ReadResult.data (bytesOf "q") false) readQ,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClient,
      checkEq "server endpoint closes exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "client endpoint closes exactly once" (1 : Nat) finalClient.closeCount,
      checkEq "no harness timers remain" (0 : Nat) pendingTimers ]
  pure { name := "errors-engine-refusals", cases := cases }

-- Scenario: closed local handles versus closed connections --------------------------------

private def closedHandlesProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPair clock bank

  let preSeed ← liftIOC (Bank.snapshot bank serverAddr)
  let s ← mustCarrier "open s" (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write a" (LeaninQuic.StreamHandle.write s (bytesOf "a"))
  let _ ← mustCarrier "flush a" (LeaninQuic.StreamHandle.flush s)
  Bank.awaitIdle bank serverAddr (preSeed.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let srvS ← mustCarrier "accept s" (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let _ ← mustCarrier "read a" (LeaninQuic.StreamHandle.read srvS 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  let preLocalObs ← observe client
  let preLocalSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let _ ← mustCarrier "close local handle" (LeaninQuic.StreamHandle.close s)
  let isClosed ← liftIOC (LeaninQuic.StreamHandle.closed s)
  let writeLocal ← expectCarrierError "write on local closed handle"
    (LeaninQuic.StreamHandle.write s (bytesOf "x"))
  let flushLocal ← expectCarrierError "flush on local closed handle"
    (LeaninQuic.StreamHandle.flush s)
  let finishLocal ← expectCarrierError "finish on local closed handle"
    (LeaninQuic.StreamHandle.finish s)
  let resetLocal ← expectCarrierError "reset on local closed handle"
    (LeaninQuic.StreamHandle.reset s 1)
  let stopLocal ← expectCarrierError "stopSending on local closed handle"
    (LeaninQuic.StreamHandle.stopSending s 1)
  let readLocal ← expectCarrierError "read on local closed handle"
    (LeaninQuic.StreamHandle.read s 4)
  let postLocalObs ← observe client
  let postLocalSnap ← liftIOC (Bank.snapshot bank clientAddrA)

  -- Connection close by protocol makes surviving stream handles refuse connectionClosed.
  let s2 ← mustCarrier "open s2" (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write b" (LeaninQuic.StreamHandle.write s2 (bytesOf "b"))
  let preSeed2 ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "flush b" (LeaninQuic.StreamHandle.flush s2)
  Bank.awaitIdle bank serverAddr (preSeed2.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let srvS2 ← mustCarrier "accept s2" (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let readB ← mustCarrier "read b" (LeaninQuic.StreamHandle.read srvS2 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let closeConn ← captureCarrier
    (LeaninQuic.ConnectionHandle.close serverConn 5 (bytesOf "bye"))
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let waitClient ← captureCarrier (LeaninQuic.ConnectionHandle.waitClosed client)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let writeConn ← expectCarrierError "write on closed connection stream"
    (LeaninQuic.StreamHandle.write s2 (bytesOf "x"))
  let flushConn ← expectCarrierError "flush on closed connection stream"
    (LeaninQuic.StreamHandle.flush s2)
  let readConn ← expectCarrierError "read on closed connection stream"
    (LeaninQuic.StreamHandle.read s2 4)
  let openClosed ← expectCarrierError "openStream on closed server connection"
    (LeaninQuic.ConnectionHandle.openStream serverConn .bidi)
  let closeClosed ← expectCarrierError "close on closed server connection"
    (LeaninQuic.ConnectionHandle.close serverConn 0 [])

  -- Advance to the closing drain deadline so the server connection reaches closed.
  let waitServerTask ← spawnAndPark bank serverAddr
    (LeaninQuic.ConnectionHandle.waitClosed serverConn)
  let _ ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let waitServer ← awaitCarrierTask waitServerTask
  let obsServerClosed ← observe serverConn
  let shutdownClosedConn ← expectCarrierError "shutdown on closed server connection"
    (LeaninQuic.ConnectionHandle.shutdown serverConn)
  let preServerCloseSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let closeServerSecond ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let shutdownClient ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown client)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let closedErr : CarrierError := .engine .connectionClosed
  let cases :=
    [ checkEq "control: server read b" (ReadResult.data (bytesOf "b") false) readB,
      checkEq "local close marks handle closed" (true) isClosed,
      checkEq "write on local closed handle refuses handleClosed"
        CarrierError.handleClosed writeLocal,
      checkEq "flush on local closed handle refuses handleClosed"
        CarrierError.handleClosed flushLocal,
      checkEq "finish on local closed handle refuses handleClosed"
        CarrierError.handleClosed finishLocal,
      checkEq "reset on local closed handle refuses handleClosed"
        CarrierError.handleClosed resetLocal,
      checkEq "stopSending on local closed handle refuses handleClosed"
        CarrierError.handleClosed stopLocal,
      checkEq "read on local closed handle refuses handleClosed"
        CarrierError.handleClosed readLocal,
      checkBool "handleClosed and connectionClosed are distinct values"
        (CarrierError.handleClosed != closedErr && CarrierError.streamClosed != CarrierError.handleClosed),
      checkEq "local closed refusals leave connection observation unchanged"
        preLocalObs postLocalObs,
      checkEq "local closed refusals send no datagram"
        preLocalSnap.sendLog.length postLocalSnap.sendLog.length,
      checkEq "server connection close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeConn,
      checkEq "client waitClosed resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) waitClient,
      checkEq "write on closed connection stream refuses connectionClosed"
        closedErr writeConn,
      checkEq "flush on closed connection stream refuses connectionClosed"
        closedErr flushConn,
      checkEq "read on closed connection stream refuses connectionClosed"
        closedErr readConn,
      checkEq "openStream on closed server connection refuses connectionClosed"
        closedErr openClosed,
      checkEq "close on closed server connection refuses connectionClosed"
        closedErr closeClosed,
      checkEq "waitClosed resolves after server drain"
        (Except.ok () : Except CarrierError Unit) waitServer,
      checkEq "server connection status is closed after drain"
        Quic.Connection.Engine.Status.closed obsServerClosed.status,
      checkEq "shutdown on closed server connection refuses connectionClosed"
        closedErr shutdownClosedConn,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "second server close refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) closeServerSecond,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClient,
      checkEq "server endpoint closes exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "client endpoint closes exactly once" (1 : Nat) finalClient.closeCount,
      checkEq "server endpoint stays open until server close" (0 : Nat) preServerCloseSnap.closeCount,
      checkEq "no harness timers remain" (0 : Nat) pendingTimers ]
  pure { name := "errors-closed-handles", cases := cases }

-- Scenario: stopped server connection and closed server handle refusals --------------------

private def stoppedServerProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPair clock bank

  let preSeed ← liftIOC (Bank.snapshot bank serverAddr)
  let s ← mustCarrier "open s" (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write a" (LeaninQuic.StreamHandle.write s (bytesOf "a"))
  let _ ← mustCarrier "flush a" (LeaninQuic.StreamHandle.flush s)
  Bank.awaitIdle bank serverAddr (preSeed.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let srvS ← mustCarrier "accept s" (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let _ ← mustCarrier "read a" (LeaninQuic.StreamHandle.read srvS 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  let shutdownConn ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown serverConn)
  let openAfter ← expectCarrierError "openStream after server connection shutdown"
    (LeaninQuic.ConnectionHandle.openStream serverConn .bidi)
  let closeAfter ← expectCarrierError "close after server connection shutdown"
    (LeaninQuic.ConnectionHandle.close serverConn 0 [])
  let shutdownAgain ← expectCarrierError "second shutdown of server connection"
    (LeaninQuic.ConnectionHandle.shutdown serverConn)
  let waitAfter ← expectCarrierError "waitClosed after server connection shutdown"
    (LeaninQuic.ConnectionHandle.waitClosed serverConn)
  let streamAfter ← expectCarrierError "stream write after server connection shutdown"
    (LeaninQuic.StreamHandle.write srvS (bytesOf "x"))
  let preServerCloseSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let acceptAfter ← expectCarrierError "acceptConnection after server close"
    (LeaninQuic.ServerHandle.acceptConnection server)
  let closeServerSecond ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let openAfterServerClose ← expectCarrierError "openStream after server close"
    (LeaninQuic.ConnectionHandle.openStream serverConn .bidi)
  let shutdownClient ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown client)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "server connection shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownConn,
      checkEq "openStream after server connection shutdown refuses handleClosed"
        CarrierError.handleClosed openAfter,
      checkEq "close after server connection shutdown refuses handleClosed"
        CarrierError.handleClosed closeAfter,
      checkEq "second shutdown refuses handleClosed"
        CarrierError.handleClosed shutdownAgain,
      checkEq "waitClosed after server connection shutdown refuses handleClosed"
        CarrierError.handleClosed waitAfter,
      checkEq "stream write after server connection shutdown refuses handleClosed"
        CarrierError.handleClosed streamAfter,
      checkEq "shared server endpoint is not closed by connection shutdown"
        (0 : Nat) preServerCloseSnap.closeCount,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "acceptConnection after server close refuses handleClosed"
        CarrierError.handleClosed acceptAfter,
      checkEq "second server close refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) closeServerSecond,
      checkEq "openStream after server close refuses handleClosed"
        CarrierError.handleClosed openAfterServerClose,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClient,
      checkEq "server endpoint closes exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "client endpoint closes exactly once" (1 : Nat) finalClient.closeCount,
      checkEq "no harness timers remain" (0 : Nat) pendingTimers ]
  pure { name := "errors-stopped-server", cases := cases }

-- Scenario: dropped datagrams and client-side malformed datagram isolation -----------------

private def datagramDropsProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let server ← mustCarrier "server start"
    (LeaninQuic.Server.startWithEndpoint (serverConfig clock)
      (Bank.endpoint bank serverAddr))
  Bank.awaitParked bank serverAddr

  let badServer : List (List UInt8) :=
    [ [],
      [0xc0, 0x00],
      [0x40, 0xaa, 0xbb, 0xcc],
      [0xc0, 0x00, 0x00, 0x00, 0x02, 0x01, 0xff],
      [0xf0, 0x00, 0x00, 0x00, 0x01, 0x02, 0xaa, 0xbb, 0x01, 0xcc, 0x00, 0x01, 0x00] ]

  let preDropsServer ← liftIOC (Bank.snapshot bank serverAddr)
  for bad in badServer do
    let _ ← captureNet (Bank.deliverRaw bank serverAddr clientAddrA bad)
  Bank.awaitIdle bank serverAddr (preDropsServer.dataDelivered + badServer.length)
  let postDropsServer ← liftIOC (Bank.snapshot bank serverAddr)

  -- A real client still establishes and exchanges data after the drops.
  let client ← mustCarrier "client start after drops"
    (LeaninQuic.Client.startWithEndpoint
      (clientConfig clock clientAddrA (mintedCid 0))
      (Bank.endpoint bank clientAddrA))
  let serverConn ← mustCarrier "accept after drops"
    (LeaninQuic.ServerHandle.acceptConnection server)
  let _ ← mustCarrier "server connection established"
    (LeaninQuic.ConnectionHandle.waitEstablished serverConn)
  let _ ← mustCarrier "client established"
    (LeaninQuic.ConnectionHandle.waitEstablished client)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let connObsAfterAccept ← observe serverConn

  -- Drops while a connection is established leave its observation and sends unchanged.
  let preEstServerObs ← observe serverConn
  let preEstClientObs ← observe client
  let preEstServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let preEstClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  for bad in badServer do
    let _ ← captureNet (Bank.deliverRaw bank serverAddr clientAddrA bad)
  Bank.awaitIdle bank serverAddr (preEstServerSnap.dataDelivered + badServer.length)
  let postEstServerObs ← observe serverConn
  let postEstClientObs ← observe client
  let postEstServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let postEstClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)

  -- Malformed datagrams delivered to the client are refused by its engine without change.
  let badClient : List (List UInt8) := [[], [0x40, 0xaa, 0xbb], [0xc0, 0x00]]
  let preClientBad ← liftIOC (Bank.snapshot bank clientAddrA)
  for bad in badClient do
    let _ ← captureNet (Bank.deliverRaw bank clientAddrA serverAddr bad)
  Bank.awaitIdle bank clientAddrA (preClientBad.dataDelivered + badClient.length)
  let postClientBad ← liftIOC (Bank.snapshot bank clientAddrA)
  let postClientBadServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let postClientObs ← observe client
  let postServerObs ← observe serverConn

  -- Exchange still works in both directions after all dropped/refused datagrams.
  let preLiveServer ← liftIOC (Bank.snapshot bank serverAddr)
  let s ← mustCarrier "open s" (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write z" (LeaninQuic.StreamHandle.write s (bytesOf "z"))
  let _ ← mustCarrier "flush z" (LeaninQuic.StreamHandle.flush s)
  Bank.awaitIdle bank serverAddr (preLiveServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let srvS ← mustCarrier "accept s" (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let readZ ← mustCarrier "read z" (LeaninQuic.StreamHandle.read srvS 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let shutdownClient ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown client)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    dropPureCases ++
    [ checkEq "dropped server datagrams send nothing"
        preDropsServer.sendLog.length postDropsServer.sendLog.length,
      checkEq "dropped server datagrams record no send call"
        preDropsServer.sendCalls postDropsServer.sendCalls,
      checkBool "dropped server datagrams do not close endpoint"
        (postDropsServer.closeCount == 0),
      checkEq "valid client still establishes after dropped datagrams"
        Quic.Connection.Engine.Status.established connObsAfterAccept.status,
      checkBool "valid client handshake completes after dropped datagrams"
        (connObsAfterAccept.handshakeComplete &&
          connObsAfterAccept.status == Quic.Connection.Engine.Status.established),
      checkEq "dropped server datagrams leave established connection observation unchanged"
        preEstServerObs postEstServerObs,
      checkEq "dropped server datagrams leave client observation unchanged"
        preEstClientObs postEstClientObs,
      checkEq "dropped server datagrams send nothing while established"
        preEstServerSnap.sendLog.length postEstServerSnap.sendLog.length,
      checkEq "dropped server datagrams send no client datagram"
        preEstClientSnap.sendLog.length postEstClientSnap.sendLog.length,
      checkBool "malformed client datagram is delivered without a server send"
        (preClientBad.dataDelivered < postClientBad.dataDelivered),
      checkEq "malformed client datagrams keep connection established"
        Quic.Connection.Engine.Status.established postClientObs.status,
      checkBool "malformed client datagrams keep handshake complete"
        (postClientObs.handshakeComplete &&
          postClientObs.datagramsSent == preEstClientObs.datagramsSent &&
          postClientObs.bytesSent == preEstClientObs.bytesSent),
      checkEq "malformed client datagrams leave server observation unchanged"
        postServerObs postEstServerObs,
      checkEq "no server sends after malformed client datagrams"
        postEstServerSnap.sendLog.length postClientBadServerSnap.sendLog.length,
      checkEq "live read succeeds after drops" (ReadResult.data (bytesOf "z") false) readZ,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClient,
      checkEq "server endpoint closes exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "client endpoint closes exactly once" (1 : Nat) finalClient.closeCount,
      checkEq "no harness timers remain" (0 : Nat) pendingTimers ]
  pure { name := "errors-datagram-drops", cases := cases }

-- Scenario: engine refusal isolation across two server connections ------------------------

private def shortHeaderFor (cid : Quic.Bytes) : List UInt8 :=
  [0x40] ++ cid ++ [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                     0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

private def connectionIsolationProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA, clientAddrB])
  let server ← mustCarrier "server start"
    (LeaninQuic.Server.startWithEndpoint (serverConfig clock)
      (Bank.endpoint bank serverAddr))
  let clientA ← mustCarrier "client A start"
    (LeaninQuic.Client.startWithEndpoint
      (clientConfig clock clientAddrA (mintedCid 0))
      (Bank.endpoint bank clientAddrA))
  let connA ← mustCarrier "accept A" (LeaninQuic.ServerHandle.acceptConnection server)
  let _ ← mustCarrier "conn A established" (LeaninQuic.ConnectionHandle.waitEstablished connA)
  let _ ← mustCarrier "client A established" (LeaninQuic.ConnectionHandle.waitEstablished clientA)
  let clientB ← mustCarrier "client B start"
    (LeaninQuic.Client.startWithEndpoint
      (clientConfig clock clientAddrB (mintedCid 1))
      (Bank.endpoint bank clientAddrB))
  let connB ← mustCarrier "accept B" (LeaninQuic.ServerHandle.acceptConnection server)
  let _ ← mustCarrier "conn B established" (LeaninQuic.ConnectionHandle.waitEstablished connB)
  let _ ← mustCarrier "client B established" (LeaninQuic.ConnectionHandle.waitEstablished clientB)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]

  -- Seed a stream and parked read on each connection.
  let preA ← liftIOC (Bank.snapshot bank serverAddr)
  let sA ← mustCarrier "open A stream" (LeaninQuic.ConnectionHandle.openStream clientA .bidi)
  let _ ← mustCarrier "write a" (LeaninQuic.StreamHandle.write sA (bytesOf "a"))
  let _ ← mustCarrier "flush a" (LeaninQuic.StreamHandle.flush sA)
  Bank.awaitIdle bank serverAddr (preA.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let srvA ← mustCarrier "accept A stream" (LeaninQuic.ConnectionHandle.acceptStream connA)
  let _ ← mustCarrier "read a" (LeaninQuic.StreamHandle.read srvA 1)
  let preB ← liftIOC (Bank.snapshot bank serverAddr)
  let sB ← mustCarrier "open B stream" (LeaninQuic.ConnectionHandle.openStream clientB .bidi)
  let _ ← mustCarrier "write b" (LeaninQuic.StreamHandle.write sB (bytesOf "b"))
  let _ ← mustCarrier "flush b" (LeaninQuic.StreamHandle.flush sB)
  Bank.awaitIdle bank serverAddr (preB.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let srvB ← mustCarrier "accept B stream" (LeaninQuic.ConnectionHandle.acceptStream connB)
  let _ ← mustCarrier "read b" (LeaninQuic.StreamHandle.read srvB 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]

  let readATask ← spawnAndPark bank serverAddr (LeaninQuic.StreamHandle.read srvA 4)
  let readBTask ← spawnAndPark bank serverAddr (LeaninQuic.StreamHandle.read srvB 4)

  -- A malformed datagram addressed to connection A is refused by A's engine only.
  let preIsoServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let preIsoABefore ← observe connA
  let preIsoB ← observe connB
  let injected := shortHeaderFor (mintedCid 0)
  let _ ← captureNet (Bank.deliverRaw bank serverAddr clientAddrA injected)
  Bank.awaitIdle bank serverAddr (preIsoServerSnap.dataDelivered + 1)
  let postIsoServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let postIsoA ← observe connA
  let postIsoB ← observe connB

  -- An invalid caller command on A also leaves B untouched.
  let preCmdB ← observe connB
  let preCmdServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let resetOverflow ← expectCarrierError "overflow reset on A stream"
    (LeaninQuic.StreamHandle.reset sA (2 ^ 62))
  let postCmdB ← observe connB
  let postCmdServerSnap ← liftIOC (Bank.snapshot bank serverAddr)

  -- Connection A's pending read and connection B's pending read both resolve with valid data.
  let preSendA ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "write c" (LeaninQuic.StreamHandle.write sA (bytesOf "c"))
  let _ ← mustCarrier "flush c" (LeaninQuic.StreamHandle.flush sA)
  Bank.awaitIdle bank serverAddr (preSendA.dataDelivered + 1)
  let readARes ← awaitCarrierTask readATask
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let preSendB ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "write d" (LeaninQuic.StreamHandle.write sB (bytesOf "d"))
  let _ ← mustCarrier "flush d" (LeaninQuic.StreamHandle.flush sB)
  Bank.awaitIdle bank serverAddr (preSendB.dataDelivered + 1)
  let readBRes ← awaitCarrierTask readBTask
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]

  let shutdownA ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown clientA)
  let shutdownB ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown clientB)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalA ← liftIOC (Bank.snapshot bank clientAddrA)
  let finalB ← liftIOC (Bank.snapshot bank clientAddrB)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "engine refusal addressed to A increments A received datagram count"
        (preIsoABefore.datagramsReceived + 1) postIsoA.datagramsReceived,
      checkEq "engine refusal on A keeps A status established"
        Quic.Connection.Engine.Status.established postIsoA.status,
      checkEq "engine refusal on A sends nothing"
        preIsoServerSnap.sendLog.length postIsoServerSnap.sendLog.length,
      checkEq "connection B observation unchanged by refusal on A"
        preIsoB postIsoB,
      checkEq "overflow reset on A refuses engine codec overflow"
        (CarrierError.engine (.codec .overflow)) resetOverflow,
      checkEq "connection B observation unchanged by A command refusal"
        preCmdB postCmdB,
      checkEq "A command refusal sends nothing"
        preCmdServerSnap.sendLog.length postCmdServerSnap.sendLog.length,
      checkEq "pending read on A resolves with valid bytes"
        (Except.ok (ReadResult.data (bytesOf "c") false)) readARes,
      checkEq "pending read on B resolves with valid bytes"
        (Except.ok (ReadResult.data (bytesOf "d") false)) readBRes,
      checkEq "client A shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownA,
      checkEq "client B shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownB,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "server endpoint closes exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "client A endpoint closes exactly once" (1 : Nat) finalA.closeCount,
      checkEq "client B endpoint closes exactly once" (1 : Nat) finalB.closeCount,
      checkEq "no harness timers remain" (0 : Nat) pendingTimers ]
  pure { name := "errors-connection-isolation", cases := cases }

-- Scenario: client sendTo transport error surfaces to waiters and stops the loop ------------

private def clientSendFailureProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, _serverConn, server) ← startPair clock bank

  let s ← mustCarrier "open s" (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write boom" (LeaninQuic.StreamHandle.write s (bytesOf "boom"))
  let acceptTask ← spawnClientAndPark bank clientAddrA client
    (LeaninQuic.ConnectionHandle.acceptStream client)
  let waitTask ← spawnClientAndPark bank clientAddrA client
    (LeaninQuic.ConnectionHandle.waitClosed client)
  let preServerSend ← liftIOC (Bank.snapshot bank serverAddr)
  liftIOC (Bank.setFailSend bank clientAddrA true)
  let sendErr ← expectCarrierError "flush with send failure"
    (LeaninQuic.StreamHandle.flush s)
  let acceptRes ← awaitCarrierTask acceptTask
  let waitRes ← awaitCarrierTask waitTask
  let postClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let postServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let newOpen ← expectCarrierError "openStream after transport failure"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let sendFailure : CarrierError := .transport (.io "injected send failure")
  let cases :=
    [ checkEq "flush sendTo failure returns typed transport error"
        sendFailure sendErr,
      checkEq "pending accept waiter fails with typed transport error"
        (some sendFailure) (carrierErrorOf acceptRes),
      checkEq "pending waitClosed fails with typed transport error"
        (Except.error sendFailure : Except CarrierError Unit) waitRes,
      checkEq "client endpoint closes exactly once after send failure"
        (1 : Nat) postClientSnap.closeCount,
      checkEq "send failure does not close server endpoint"
        (0 : Nat) postServerSnap.closeCount,
      checkEq "send failure sends no server datagram"
        preServerSend.sendLog.length postServerSnap.sendLog.length,
      checkEq "new command after send failure returns typed transport error"
        sendFailure newOpen,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "server endpoint closes exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "client endpoint remains closed once" (1 : Nat) finalClient.closeCount,
      checkEq "no harness timers remain after both loops stop" (0 : Nat) pendingTimers ]
  pure { name := "errors-client-transport-send", cases := cases }

-- Scenario: client receive transport error surfaces to waiters and stops the loop -----------

private def clientRecvFailureProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPair clock bank

  -- Create a client stream handle for a pending read waiter.
  let preSeedServer ← liftIOC (Bank.snapshot bank clientAddrA)
  let serverStream ← mustCarrier "server open stream"
    (LeaninQuic.ConnectionHandle.openStream serverConn .bidi)
  let _ ← mustCarrier "server write r"
    (LeaninQuic.StreamHandle.write serverStream (bytesOf "r"))
  let _ ← mustCarrier "server flush r"
    (LeaninQuic.StreamHandle.flush serverStream)
  Bank.awaitIdle bank clientAddrA (preSeedServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let clientStream ← mustCarrier "client accept stream"
    (LeaninQuic.ConnectionHandle.acceptStream client)
  let _ ← mustCarrier "client read r" (LeaninQuic.StreamHandle.read clientStream 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  let readTask ← spawnClientAndPark bank clientAddrA client
    (LeaninQuic.StreamHandle.read clientStream 4)
  let acceptTask ← spawnClientAndPark bank clientAddrA client
    (LeaninQuic.ConnectionHandle.acceptStream client)
  let waitTask ← spawnClientAndPark bank clientAddrA client
    (LeaninQuic.ConnectionHandle.waitClosed client)
  let recvFailure : CarrierError := .transport (.io "injected receive failure")
  Bank.failParkedReceive bank clientAddrA (.io "injected receive failure")
  let readRes ← awaitCarrierTask readTask
  let acceptRes ← awaitCarrierTask acceptTask
  let waitRes ← awaitCarrierTask waitTask
  let postClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let newOpen ← expectCarrierError "openStream after receive failure"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "pending read fails with typed transport error"
        (Except.error recvFailure : Except CarrierError ReadResult) readRes,
      checkEq "pending accept fails with typed transport error"
        (some recvFailure) (carrierErrorOf acceptRes),
      checkEq "pending waitClosed fails with typed transport error"
        (Except.error recvFailure : Except CarrierError Unit) waitRes,
      checkEq "client endpoint closes exactly once after receive failure"
        (1 : Nat) postClientSnap.closeCount,
      checkEq "new command after receive failure returns typed transport error"
        recvFailure newOpen,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "server endpoint closes exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "client endpoint remains closed once" (1 : Nat) finalClient.closeCount,
      checkEq "no harness timers remain after receive failure" (0 : Nat) pendingTimers ]
  pure { name := "errors-client-transport-recv", cases := cases }

-- Scenario: endpoint close error surfaces to shutdown waiter and closes once ---------------

private def clientCloseFailureProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, _serverConn, server) ← startPair clock bank

  let acceptTask ← spawnClientAndPark bank clientAddrA client
    (LeaninQuic.ConnectionHandle.acceptStream client)
  liftIOC (Bank.setFailClose bank clientAddrA true)
  let closeError ← expectCarrierError "shutdown with close failure"
    (LeaninQuic.ConnectionHandle.shutdown client)
  let acceptRes ← awaitCarrierTask acceptTask
  let postClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let shutdownAgain ← expectCarrierError "second shutdown after close failure"
    (LeaninQuic.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "shutdown endpoint close failure returns typed transport error"
        (CarrierError.transport (.io "injected close failure")) closeError,
      checkEq "pending accept fails handleClosed during shutdown"
        (some CarrierError.handleClosed) (carrierErrorOf acceptRes),
      checkEq "client endpoint close attempted exactly once"
        (1 : Nat) postClientSnap.closeCount,
      checkEq "second shutdown after close failure refuses handleClosed"
        CarrierError.handleClosed shutdownAgain,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "client endpoint still closed once" (1 : Nat) finalClient.closeCount,
      checkEq "no harness timers remain" (0 : Nat) pendingTimers ]
  pure { name := "errors-client-close-transport", cases := cases }

-- Scenario: server sendTo transport error during new connection creation ------------------

private def serverSendFailureProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let server ← mustCarrier "server start"
    (LeaninQuic.Server.startWithEndpoint (serverConfig clock)
      (Bank.endpoint bank serverAddr))
  Bank.awaitParked bank serverAddr
  let acceptTask ← spawnAndPark bank serverAddr
    (LeaninQuic.ServerHandle.acceptConnection server)
  liftIOC (Bank.setFailSend bank serverAddr true)
  let client ← mustCarrier "client start"
    (LeaninQuic.Client.startWithEndpoint
      (clientConfig clock clientAddrA (mintedCid 0))
      (Bank.endpoint bank clientAddrA))
  let acceptRes ← awaitCarrierTask acceptTask
  let postServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let postCloseServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let shutdownClient ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown client)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let sendFailure : CarrierError := .transport (.io "injected send failure")
  let cases :=
    [ checkEq "server sendTo failure surfaces to pending accept waiter"
        (some sendFailure) (carrierErrorOf acceptRes),
      checkEq "server endpoint closes exactly once after send failure"
        (1 : Nat) postServerSnap.closeCount,
      checkEq "server close after failure returns stored transport error"
        (Except.error sendFailure : Except CarrierError Unit) closeServer,
      checkEq "server endpoint is not closed a second time"
        (1 : Nat) postCloseServerSnap.closeCount,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClient,
      checkEq "server endpoint final close count is one" (1 : Nat) finalServer.closeCount,
      checkEq "client endpoint closes exactly once" (1 : Nat) finalClient.closeCount,
      checkEq "no harness timers remain" (0 : Nat) pendingTimers ]
  pure { name := "errors-server-transport-send", cases := cases }

-- Scenario: server receive transport error surfaces to waiters and closes once ------------

private def serverRecvFailureProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr])
  let server ← mustCarrier "server start"
    (LeaninQuic.Server.startWithEndpoint (serverConfig clock)
      (Bank.endpoint bank serverAddr))
  Bank.awaitParked bank serverAddr
  let acceptTask ← spawnAndPark bank serverAddr
    (LeaninQuic.ServerHandle.acceptConnection server)
  let recvFailure : CarrierError := .transport (.io "injected receive failure")
  Bank.failParkedReceive bank serverAddr (.io "injected receive failure")
  let acceptRes ← awaitCarrierTask acceptTask
  let postServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let acceptAfter ← expectCarrierError "acceptConnection after server receive failure"
    (LeaninQuic.ServerHandle.acceptConnection server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "server receive failure surfaces to pending accept waiter"
        (some recvFailure) (carrierErrorOf acceptRes),
      checkEq "server endpoint closes exactly once after receive failure"
        (1 : Nat) postServerSnap.closeCount,
      checkEq "server close after receive failure returns stored transport error"
        (Except.error recvFailure : Except CarrierError Unit) closeServer,
      checkEq "acceptConnection after receive failure returns stored transport error"
        recvFailure acceptAfter,
      checkEq "server endpoint final close count is one" (1 : Nat) finalServer.closeCount,
      checkEq "no harness timers remain" (0 : Nat) pendingTimers ]
  pure { name := "errors-server-transport-recv", cases := cases }

-- Group: error representation carries no connection identity token -------------------------

private def noIdentityCases : List CheckCase :=
  let cidText := reprStr (mintedCid 0)
  let errors : List (String × CarrierError) :=
    [ ("engine stream refusal", .engine (.stream .invalidTransition)),
      ("engine connection closed", .engine .connectionClosed),
      ("engine codec overflow", .engine (.codec .overflow)),
      ("transport io", .transport (.io "injected send failure")),
      ("transport closed", .transport .closed),
      ("handle closed", .handleClosed),
      ("stream closed", .streamClosed),
      ("stream reset", .streamReset 7),
      ("stream stopped", .streamStopped 42),
      ("invalid configuration",
        .invalidConfiguration "minted connection ID duplicates an active connection ID"),
      ("endpoint error", .endpoint "carrier has no peer address for sendDatagram") ]
  let forbidden : List String :=
    ["connId", "connectionIndex", "serverConnId", "conn-0", cidText]
  let detectorControl :=
    checkBool "identity detector finds a minted CID rendering"
      (containsSubstr cidText cidText)
  let markerControls :=
    errors.map fun (label, error) =>
      checkBool s!"{label} repr uses the CarrierError marker"
        (containsSubstr (reprStr error) "CarrierError")
  let absentChecks :=
    errors.flatMap fun (label, error) =>
      let text := reprStr error
      forbidden.map fun token =>
        checkBool s!"{label} repr excludes identity token {token}"
          (!containsSubstr text token)
  detectorControl :: (markerControls ++ absentChecks)

private def noIdentityGroupValue : CheckGroup :=
  { name := "errors-no-identity", cases := noIdentityCases }

-- Executor wrapper -------------------------------------------------------------------------

private structure Latch where
  state : Std.Mutex Bool
  cv : Std.Condvar

private def Latch.new : IO Latch := do
  pure { state := ← Std.Mutex.new false, cv := ← Std.Condvar.new }

private def Latch.signal (latch : Latch) : IO Unit := do
  latch.state.atomically do
    set true
    latch.cv.notifyAll

private def Latch.wait (latch : Latch) : IO Unit :=
  latch.state.atomicallyOnce latch.cv (pred := do return (← get)) (k := pure ())

private def runScenario (name : String)
    (program : LeanIn.Runtime.HarnessClock → IOAsync CheckGroup) : IO CheckGroup := do
  let e : LeanIn.Runtime.Executor 256 ←
    LeanIn.Sched.Executor.new LeanIn.Task.Item 256 2
  let carriers ← LeanIn.Runtime.startCarriers e 2
  let hc ← LeanIn.Runtime.HarnessClock.new
  let done ← Latch.new
  let resultRef ← IO.mkRef (none : Option (Except IO.Error CheckGroup))
  let runProgram : IOAsync Unit := do
    try
      let group ← program hc
      liftIOC (resultRef.set (some (.ok group)))
    catch error =>
      liftIOC (resultRef.set (some (.error error)))
    liftIOC done.signal
  let _ ← LeanIn.Runtime.Spawn.spawnCallerLane e runProgram
  done.wait
  let teardown ←
    try
      LeanIn.Runtime.Carriers.stop carriers
      LeanIn.Runtime.Carriers.join carriers
      pure (none : Option IO.Error)
    catch error =>
      pure (some error)
  match teardown with
  | some error =>
      pure { name := name
             cases := [checkBool s!"runtime teardown failed: {error}" false] }
  | none =>
      match ← resultRef.get with
      | some (.ok group) => pure group
      | some (.error error) =>
          pure { name := name
                 cases := [checkBool s!"{name} check failed: {error}" false] }
      | none =>
          pure { name := name
                 cases := [checkBool s!"{name} check produced no result" false] }

/-- Run the deterministic error-behavior check groups. -/
def errorGroups : IO (List CheckGroup) := do
  let engineRefusals ← runScenario "errors-engine-refusals" engineRefusalsProgram
  let closedHandles ← runScenario "errors-closed-handles" closedHandlesProgram
  let stoppedServer ← runScenario "errors-stopped-server" stoppedServerProgram
  let datagramDrops ← runScenario "errors-datagram-drops" datagramDropsProgram
  let isolation ← runScenario "errors-connection-isolation" connectionIsolationProgram
  let clientSend ← runScenario "errors-client-transport-send" clientSendFailureProgram
  let clientRecv ← runScenario "errors-client-transport-recv" clientRecvFailureProgram
  let clientClose ← runScenario "errors-client-close-transport" clientCloseFailureProgram
  let serverSend ← runScenario "errors-server-transport-send" serverSendFailureProgram
  let serverRecv ← runScenario "errors-server-transport-recv" serverRecvFailureProgram
  pure [engineRefusals, closedHandles, stoppedServer, datagramDrops, isolation,
    clientSend, clientRecv, clientClose, serverSend, serverRecv, noIdentityGroupValue]

end ErrorsInternal

/-- Error-behavior check groups for the LeanIn carrier package. -/
def errorGroups : IO (List CheckGroup) :=
  ErrorsInternal.errorGroups

end LeaninQuicCheck
