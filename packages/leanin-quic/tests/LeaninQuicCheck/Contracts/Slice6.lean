import LeaninQuic
import LeaninQuicCheck.Check
import LeaninQuicCheck.Crypto
import LeaninQuicCheck.Handshake
import LeanIn
import LeanIn.Net.Udp

/-!
# Slice 6 error-behavior contracts

Deterministic scenarios exercise the public `LeaninQuic` error surface: engine refusals on caller
commands preserve state and sends, locally released handles and protocol-closed connections refuse
with distinct typed errors, stopped server connections and shared endpoint teardown stay isolated,
startup failures close the endpoint once and wrong-role server starts perform no endpoint close,
dropped datagrams classify and isolate per connection, endpoint transport failures surface to
callers and waiters with one endpoint close and retired timers, a late stream handle registered
after a peer close is marked connection-closed, error representations carry no identity token, and
loopback errors over the pinned LeanIn client preserve typed engine and closed-handle refusals.
In-memory scenarios use the deterministic fake crypto/handshake seams, a private multi-endpoint
bank with failure injection, and an explicit `LeanIn.Runtime.HarnessClock`; no wall-clock sleep or
timeout assertion appears anywhere.
-/

namespace LeaninQuicCheck

namespace Slice6Internal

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

private def closeInfoOf (source : Quic.Connection.Engine.CloseSource)
    (errorCode : Nat) (reason : Quic.Bytes)
    (frameType : Option Nat := none) : Quic.Connection.Engine.CloseInfo :=
  { errorCode := errorCode, frameType := frameType, reason := reason, source := source }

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

private def Bank.takeIncoming (bank : Bank) (addr : Std.Net.SocketAddress) :
    IO (List (List UInt8)) :=
  bank.state.atomically do
    let entries ← get
    match getEndpoint addr entries with
    | none => pure []
    | some state =>
        set (updateEndpoint addr (fun st => { st with incoming := [] }) entries)
        pure (state.incoming.map Prod.fst)

private def Bank.popIncoming (bank : Bank) (addr : Std.Net.SocketAddress) :
    IO (Option (List UInt8)) :=
  bank.state.atomically do
    let entries ← get
    match getEndpoint addr entries with
    | none => pure none
    | some state =>
        match state.incoming with
        | [] => pure none
        | (bytes, _) :: rest =>
            set (updateEndpoint addr (fun st => { st with incoming := rest }) entries)
            pure (some bytes)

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

private def Bank.deliverBatch (bank : Bank) (target : Std.Net.SocketAddress)
    (source : Std.Net.SocketAddress) (payloads : List (List UInt8)) :
    IOAsync Unit := do
  let push ← getPush (ε := IO.Error)
  liftIOC (bank.state.atomically do
    let entries ← get
    match payloads with
    | [] => pure ()
    | first :: rest =>
        match getEndpoint target entries with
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
                      calls := markCallOutcome callId "data" targetState.calls
                      incoming := targetState.incoming ++
                        rest.map (fun bytes => (bytes, source)) }
                set (updateEndpoint target (fun _ => updated) entries)
                let accepted ← LeanIn.Task.Join.resolveFirst? reply push
                  (.ok (makeRecvFrom first source))
                if !accepted then
                  let entries3 ← get
                  set (updateEndpoint target (fun st =>
                    { st with incoming := (first, source) :: st.incoming }) entries3)
            | none =>
                set (updateEndpoint target (fun st =>
                  { st with incoming := st.incoming ++
                      payloads.map (fun bytes => (bytes, source)) }) entries))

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

-- Group: engine refusals on caller commands leave state and sends unchanged ---------------

private def engineRefusalsProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPairLow clock bank

  -- Step 1: seed stream exchange.
  let preSeedFlush ← liftIOC (Bank.snapshot bank serverAddr)
  let s1 ← mustCarrier "open s1" (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write ok" (LeaninQuic.StreamHandle.write s1 (bytesOf "ok"))
  let _ ← mustCarrier "flush ok" (LeaninQuic.StreamHandle.flush s1)
  Bank.awaitIdle bank serverAddr (preSeedFlush.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let srv1 ← mustCarrier "accept s1" (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let read1 ← mustCarrier "read ok" (LeaninQuic.StreamHandle.read srv1 2)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  -- Step 2: duplicate finish refuses without changing state or sends.
  let preFinishServer ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "finish s1" (LeaninQuic.StreamHandle.finish s1)
  Bank.awaitIdle bank serverAddr (preFinishServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let preFinClientObs ← observe client
  let preFinServerObs ← observe serverConn
  let preFinClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let preFinServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let finishAgain ← captureCarrier (LeaninQuic.StreamHandle.finish s1)
  let postFinClientObs ← observe client
  let postFinServerObs ← observe serverConn
  let postFinClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let postFinServerSnap ← liftIOC (Bank.snapshot bank serverAddr)

  -- Step 3: wrong-direction flush on server and read on client refuse without changing state.
  let cuni ← mustCarrier "open cuni" (LeaninQuic.ConnectionHandle.openStream client .uni)
  let _ ← mustCarrier "write u" (LeaninQuic.StreamHandle.write cuni (bytesOf "u"))
  let preUFlush ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "flush u" (LeaninQuic.StreamHandle.flush cuni)
  Bank.awaitIdle bank serverAddr (preUFlush.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let suni ← mustCarrier "accept cuni" (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let _ ← mustCarrier "write local x" (LeaninQuic.StreamHandle.write suni (bytesOf "x"))
  let preDirServerClientObs ← observe client
  let preDirServerObs ← observe serverConn
  let preDirServerClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let preDirServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let serverDirRefusal ← captureCarrier (LeaninQuic.StreamHandle.flush suni)
  let postDirServerClientObs ← observe client
  let postDirServerObs ← observe serverConn
  let postDirServerClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let postDirServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let preDirClientClientObs ← observe client
  let preDirClientServerObs ← observe serverConn
  let preDirClientClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let preDirClientServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let clientDirRefusal ← captureCarrier (LeaninQuic.StreamHandle.read cuni 4)
  let postDirClientClientObs ← observe client
  let postDirClientServerObs ← observe serverConn
  let postDirClientClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let postDirClientServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let readU ← mustCarrier "server reads u" (LeaninQuic.StreamHandle.read suni 2)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  -- Step 4: out-of-range reset and stopSending refuse with codec overflow.
  let s2 ← mustCarrier "open s2" (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let preCodecObs ← observe client
  let preCodecSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let resetOverflow ← captureCarrier (LeaninQuic.StreamHandle.reset s2 (2 ^ 62))
  let stopOverflow ← captureCarrier (LeaninQuic.StreamHandle.stopSending s2 (2 ^ 62))
  let postCodecObs ← observe client
  let postCodecSnap ← liftIOC (Bank.snapshot bank clientAddrA)

  -- Step 5: flow-control refusal, then a valid reset delivers its code to the peer.
  let _ ← mustCarrier "write oversized" (LeaninQuic.StreamHandle.write s2 (bytesOf "12345"))
  let preFlowObs ← observe client
  let preFlowSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let flowRefusal ← captureCarrier (LeaninQuic.StreamHandle.flush s2)
  let postFlowObs ← observe client
  let postFlowSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let preResetSrv ← liftIOC (Bank.snapshot bank serverAddr)
  let validReset ← captureCarrier (LeaninQuic.StreamHandle.reset s2 7)
  Bank.awaitIdle bank serverAddr (preResetSrv.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let srvS2 ← mustCarrier "accept reset stream"
    (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let resetRead ← mustCarrier "read reset stream" (LeaninQuic.StreamHandle.read srvS2 0)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  -- Step 6: stream-limit refusal, then a valid uni stream control.
  let preLimitObs ← observe client
  let preLimitSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let limitRefusal ← captureCarrier
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let postLimitObs ← observe client
  let postLimitSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let cuni2 ← mustCarrier "open cuni2" (LeaninQuic.ConnectionHandle.openStream client .uni)
  let _ ← mustCarrier "write q" (LeaninQuic.StreamHandle.write cuni2 (bytesOf "q"))
  let preUniFlush ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "flush q" (LeaninQuic.StreamHandle.flush cuni2)
  Bank.awaitIdle bank serverAddr (preUniFlush.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let srvCuni2 ← mustCarrier "accept cuni2"
    (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let readQ ← mustCarrier "read q" (LeaninQuic.StreamHandle.read srvCuni2 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  -- Step 7: cleanup.
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let shutdownClient ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown client)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let invalidTransition : CarrierError := .engine (.stream .invalidTransition)
  let overflow : CarrierError := .engine (.codec .overflow)
  let flowExceeded : CarrierError := .engine (.stream .flowControlExceeded)
  let limitExceeded : CarrierError := .engine (.stream .streamLimitExceeded)
  let cases :=
    [ checkEq "control: first read returned written bytes"
        (ReadResult.data (bytesOf "ok") false) read1,
      checkEq "duplicate finish refuses engine invalidTransition"
        (Except.error invalidTransition : Except CarrierError Unit) finishAgain,
      checkEq "duplicate finish leaves client observation unchanged"
        preFinClientObs postFinClientObs,
      checkEq "duplicate finish leaves server connection observation unchanged"
        preFinServerObs postFinServerObs,
      checkEq "duplicate finish sends no client datagram"
        preFinClientSnap.sendLog.length postFinClientSnap.sendLog.length,
      checkEq "duplicate finish sends no server datagram"
        preFinServerSnap.sendLog.length postFinServerSnap.sendLog.length,
      checkEq "control: server reads send-only stream byte"
        (ReadResult.data (bytesOf "u") false) readU,
      checkEq "flush on receive-only stream refuses engine invalidTransition"
        (Except.error invalidTransition : Except CarrierError Unit) serverDirRefusal,
      checkEq "wrong-direction server refusal leaves server observation unchanged"
        preDirServerObs postDirServerObs,
      checkEq "wrong-direction server refusal leaves client observation unchanged"
        preDirServerClientObs postDirServerClientObs,
      checkEq "wrong-direction server refusal sends no server datagram"
        preDirServerSnap.sendLog.length postDirServerSnap.sendLog.length,
      checkEq "wrong-direction server refusal sends no client datagram"
        preDirServerClientSnap.sendLog.length postDirServerClientSnap.sendLog.length,
      checkEq "read on send-only stream refuses engine invalidTransition"
        (Except.error invalidTransition : Except CarrierError ReadResult) clientDirRefusal,
      checkEq "wrong-direction client refusal leaves client observation unchanged"
        preDirClientClientObs postDirClientClientObs,
      checkEq "wrong-direction client refusal leaves server connection observation unchanged"
        preDirClientServerObs postDirClientServerObs,
      checkEq "wrong-direction client refusal sends no client datagram"
        preDirClientClientSnap.sendLog.length postDirClientClientSnap.sendLog.length,
      checkEq "wrong-direction client refusal sends no server datagram"
        preDirClientServerSnap.sendLog.length postDirClientServerSnap.sendLog.length,
      checkEq "reset with out-of-range code refuses engine codec overflow"
        (Except.error overflow : Except CarrierError Unit) resetOverflow,
      checkEq "stopSending with out-of-range code refuses engine codec overflow"
        (Except.error overflow : Except CarrierError Unit) stopOverflow,
      checkEq "codec refusals leave client observation unchanged"
        preCodecObs postCodecObs,
      checkEq "codec refusals send no datagram"
        preCodecSnap.sendLog.length postCodecSnap.sendLog.length,
      checkEq "flush over flow limit refuses engine flowControlExceeded"
        (Except.error flowExceeded : Except CarrierError Unit) flowRefusal,
      checkEq "flow refusal leaves client observation unchanged"
        preFlowObs postFlowObs,
      checkEq "flow refusal sends no datagram"
        preFlowSnap.sendLog.length postFlowSnap.sendLog.length,
      checkEq "valid reset after flow refusal resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) validReset,
      checkEq "valid reset delivers reset code to peer stream read"
        (ReadResult.reset 7) resetRead,
      checkEq "open beyond bidi limit refuses engine streamLimitExceeded"
        (some limitExceeded) (carrierErrorOf limitRefusal),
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
  pure { name := "slice6-engine-refusals", cases := cases }

-- Group: local handle release versus protocol/peer connection close ------------------------

private def closedHandlesProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPair clock bank

  -- Seed stream exchange "a".
  let preSeed ← liftIOC (Bank.snapshot bank serverAddr)
  let s ← mustCarrier "open s" (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write a" (LeaninQuic.StreamHandle.write s (bytesOf "a"))
  let _ ← mustCarrier "flush a" (LeaninQuic.StreamHandle.flush s)
  Bank.awaitIdle bank serverAddr (preSeed.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let srvS ← mustCarrier "accept s" (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let readA ← mustCarrier "read a" (LeaninQuic.StreamHandle.read srvS 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  -- Step 1: local stream handle close refuses all six stream operations.
  let preLocalObs ← observe client
  let preLocalSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let _ ← mustCarrier "close local handle" (LeaninQuic.StreamHandle.close s)
  let isClosed ← liftIOC (LeaninQuic.StreamHandle.closed s)
  let writeLocal ← captureCarrier
    (LeaninQuic.StreamHandle.write s (bytesOf "x"))
  let flushLocal ← captureCarrier (LeaninQuic.StreamHandle.flush s)
  let finishLocal ← captureCarrier (LeaninQuic.StreamHandle.finish s)
  let resetLocal ← captureCarrier (LeaninQuic.StreamHandle.reset s 1)
  let stopLocal ← captureCarrier (LeaninQuic.StreamHandle.stopSending s 1)
  let readLocal ← captureCarrier (LeaninQuic.StreamHandle.read s 4)
  let postLocalObs ← observe client
  let postLocalSnap ← liftIOC (Bank.snapshot bank clientAddrA)

  -- Step 2: server transport close makes client's surviving stream refuse connectionClosed.
  let s2 ← mustCarrier "open s2" (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write b" (LeaninQuic.StreamHandle.write s2 (bytesOf "b"))
  let preSeed2 ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "flush b" (LeaninQuic.StreamHandle.flush s2)
  Bank.awaitIdle bank serverAddr (preSeed2.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let srvS2 ← mustCarrier "accept s2" (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let readB ← mustCarrier "read b" (LeaninQuic.StreamHandle.read srvS2 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let preCloseClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let preCloseServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let closeConn ← captureCarrier
    (LeaninQuic.ConnectionHandle.close serverConn 5 (bytesOf "bye"))
  Bank.awaitParked bank serverAddr (after := some preCloseServerSnap.parkCount)
  Bank.awaitParked bank clientAddrA (after := some preCloseClientSnap.parkCount)
  let waitClient ← captureCarrier (LeaninQuic.ConnectionHandle.waitClosed client)
  let writeConn ← captureCarrier
    (LeaninQuic.StreamHandle.write s2 (bytesOf "x"))
  let flushConn ← captureCarrier (LeaninQuic.StreamHandle.flush s2)
  let readConn ← captureCarrier (LeaninQuic.StreamHandle.read s2 4)
  let clientObsClosed ← observe client

  -- Step 3: advance to the 3000 ms closing drain deadline and check server refusals.
  let waitServerTask ← spawnAndPark bank serverAddr
    (LeaninQuic.ConnectionHandle.waitClosed serverConn)
  let _ ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let waitServer ← awaitCarrierTask waitServerTask
  let waitServerAgain ← captureCarrier
    (LeaninQuic.ConnectionHandle.waitClosed serverConn)
  let obsServerClosed ← observe serverConn
  let openClosed ← captureCarrier
    (LeaninQuic.ConnectionHandle.openStream serverConn .bidi)
  let closeClosed ← captureCarrier
    (LeaninQuic.ConnectionHandle.close serverConn 0 [])
  let shutdownClosedConn ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown serverConn)
  let preCleanupServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let preCleanupClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let pendingBeforeCleanup ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  -- Step 4: cleanup.
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let closeServerSecond ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let shutdownClient ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown client)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let closedErr : CarrierError := .engine .connectionClosed
  let localInfo := closeInfoOf .local 5 (bytesOf "bye")
  let cases :=
    [ checkEq "control: server read a" (ReadResult.data (bytesOf "a") false) readA,
      checkEq "local close marks handle closed" (true : Bool) isClosed,
      checkEq "write on local closed handle refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) writeLocal,
      checkEq "flush on local closed handle refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) flushLocal,
      checkEq "finish on local closed handle refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) finishLocal,
      checkEq "reset on local closed handle refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) resetLocal,
      checkEq "stopSending on local closed handle refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) stopLocal,
      checkEq "read on local closed handle refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError ReadResult) readLocal,
      checkEq "local closed refusals leave connection observation unchanged"
        preLocalObs postLocalObs,
      checkEq "local closed refusals send no datagram"
        preLocalSnap.sendLog.length postLocalSnap.sendLog.length,
      checkBool "handleClosed and connectionClosed constructors are distinct"
        (CarrierError.handleClosed != closedErr &&
          CarrierError.handleClosed != CarrierError.streamClosed),
      checkEq "control: server read b" (ReadResult.data (bytesOf "b") false) readB,
      checkEq "server connection close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeConn,
      checkEq "client waitClosed resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) waitClient,
      checkEq "write on closed connection stream refuses connectionClosed"
        (Except.error closedErr : Except CarrierError Unit) writeConn,
      checkEq "flush on closed connection stream refuses connectionClosed"
        (Except.error closedErr : Except CarrierError Unit) flushConn,
      checkEq "read on closed connection stream refuses connectionClosed"
        (Except.error closedErr : Except CarrierError ReadResult) readConn,
      checkEq "client observation status is closed after peer close"
        Quic.Connection.Engine.Status.closed clientObsClosed.status,
      checkEq "waitClosed resolves after server drain"
        (Except.ok () : Except CarrierError Unit) waitServer,
      checkEq "second waitClosed after drain resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) waitServerAgain,
      checkEq "server connection observation status is closed after drain"
        Quic.Connection.Engine.Status.closed obsServerClosed.status,
      checkEq "server connection retains local close information"
        (some localInfo) obsServerClosed.closeInfo,
      checkEq "openStream on protocol-closed server connection refuses connectionClosed"
        (some closedErr) (carrierErrorOf openClosed),
      checkEq "close on protocol-closed server connection refuses connectionClosed"
        (Except.error closedErr : Except CarrierError Unit) closeClosed,
      checkEq "shutdown on protocol-closed server connection refuses connectionClosed"
        (Except.error closedErr : Except CarrierError Unit) shutdownClosedConn,
      checkEq "client endpoint remains open before cleanup"
        (0 : Nat) preCleanupClientSnap.closeCount,
      checkEq "server endpoint remains open before cleanup"
        (0 : Nat) preCleanupServerSnap.closeCount,
      checkEq "closing timers retired after drain" (0 : Nat) pendingBeforeCleanup,
      checkEq "first server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "second server close refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) closeServerSecond,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClient,
      checkEq "server endpoint closes exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "client endpoint closes exactly once" (1 : Nat) finalClient.closeCount,
      checkEq "no harness timers remain after cleanup" (0 : Nat) pendingTimers ]
  pure { name := "slice6-closed-handles", cases := cases }

-- Group: stopped server connection isolation and shared endpoint close once -----------------

private def stoppedServerProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA, clientAddrB])
  let server ← mustCarrier "server start"
    (LeaninQuic.Server.startWithEndpoint (serverConfig clock)
      (Bank.endpoint bank serverAddr))
  let acceptATask ← spawnCarrierTask (LeaninQuic.ServerHandle.acceptConnection server)
  let clientA ← mustCarrier "client A start"
    (LeaninQuic.Client.startWithEndpoint
      (clientConfig clock clientAddrA (mintedCid 0))
      (Bank.endpoint bank clientAddrA))
  let connA ← outstandingCarrier (← awaitCarrierTask acceptATask) "accept A"
  let _ ← mustCarrier "connA established"
    (LeaninQuic.ConnectionHandle.waitEstablished connA)
  let _ ← mustCarrier "clientA established"
    (LeaninQuic.ConnectionHandle.waitEstablished clientA)

  let acceptBTask ← spawnCarrierTask (LeaninQuic.ServerHandle.acceptConnection server)
  let clientB ← mustCarrier "client B start"
    (LeaninQuic.Client.startWithEndpoint
      (clientConfig clock clientAddrB (mintedCid 1))
      (Bank.endpoint bank clientAddrB))
  let connB ← outstandingCarrier (← awaitCarrierTask acceptBTask) "accept B"
  let _ ← mustCarrier "connB established"
    (LeaninQuic.ConnectionHandle.waitEstablished connB)
  let _ ← mustCarrier "clientB established"
    (LeaninQuic.ConnectionHandle.waitEstablished clientB)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]

  -- Seed a stream exchange on each connection.
  let preSeedA ← liftIOC (Bank.snapshot bank serverAddr)
  let sA ← mustCarrier "open client A stream"
    (LeaninQuic.ConnectionHandle.openStream clientA .bidi)
  let _ ← mustCarrier "write a" (LeaninQuic.StreamHandle.write sA (bytesOf "a"))
  let _ ← mustCarrier "flush a" (LeaninQuic.StreamHandle.flush sA)
  Bank.awaitIdle bank serverAddr (preSeedA.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let srvA ← mustCarrier "accept A stream"
    (LeaninQuic.ConnectionHandle.acceptStream connA)
  let readSeedA ← mustCarrier "read a" (LeaninQuic.StreamHandle.read srvA 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]

  let preSeedB ← liftIOC (Bank.snapshot bank serverAddr)
  let sB ← mustCarrier "open client B stream"
    (LeaninQuic.ConnectionHandle.openStream clientB .bidi)
  let _ ← mustCarrier "write b" (LeaninQuic.StreamHandle.write sB (bytesOf "b"))
  let _ ← mustCarrier "flush b" (LeaninQuic.StreamHandle.flush sB)
  Bank.awaitIdle bank serverAddr (preSeedB.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let srvB ← mustCarrier "accept B stream"
    (LeaninQuic.ConnectionHandle.acceptStream connB)
  let readSeedB ← mustCarrier "read b" (LeaninQuic.StreamHandle.read srvB 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]

  -- Step 1: stop server connection A while read and waitClosed waiters are parked.
  let readATask ← spawnAndPark bank serverAddr
    (LeaninQuic.StreamHandle.read srvA 4)
  let waitATask ← spawnAndPark bank serverAddr
    (LeaninQuic.ConnectionHandle.waitClosed connA)
  let preShutdownSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let shutdownConnA ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown connA)
  let readARes ← awaitCarrierTask readATask
  let waitARes ← awaitCarrierTask waitATask
  let postShutdownSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let waitAAgain ← captureCarrier (LeaninQuic.ConnectionHandle.waitClosed connA)
  let openAfterA ← captureCarrier
    (LeaninQuic.ConnectionHandle.openStream connA .bidi)
  let closeAfterA ← captureCarrier
    (LeaninQuic.ConnectionHandle.close connA 0 [])
  let shutdownAgainA ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown connA)
  let writeAfterA ← captureCarrier
    (LeaninQuic.StreamHandle.write srvA (bytesOf "x"))

  -- Step 2: connection B exchange remains isolated while A is deactivated.
  let preCtrlB ← liftIOC (Bank.snapshot bank serverAddr)
  let sCtrlB ← mustCarrier "open B control stream"
    (LeaninQuic.ConnectionHandle.openStream clientB .bidi)
  let _ ← mustCarrier "write c" (LeaninQuic.StreamHandle.write sCtrlB (bytesOf "c"))
  let _ ← mustCarrier "flush c" (LeaninQuic.StreamHandle.flush sCtrlB)
  Bank.awaitIdle bank serverAddr (preCtrlB.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let srvCtrlB ← mustCarrier "accept B control stream"
    (LeaninQuic.ConnectionHandle.acceptStream connB)
  let readCtrlB ← mustCarrier "read c" (LeaninQuic.StreamHandle.read srvCtrlB 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]

  -- Step 3: server close, closed-handle refusals, and endpoint close counts.
  let preCloseServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let acceptAfter ← captureCarrier (LeaninQuic.ServerHandle.acceptConnection server)
  let closeServerSecond ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let openAfterServerClose ← captureCarrier
    (LeaninQuic.ConnectionHandle.openStream connA .bidi)
  let shutdownClientA ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown clientA)
  let shutdownClientB ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown clientB)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClientA ← liftIOC (Bank.snapshot bank clientAddrA)
  let finalClientB ← liftIOC (Bank.snapshot bank clientAddrB)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let closedErr : CarrierError := .handleClosed
  let cases :=
    [ checkEq "control: seed A read returns written byte"
        (ReadResult.data (bytesOf "a") false) readSeedA,
      checkEq "control: seed B read returns written byte"
        (ReadResult.data (bytesOf "b") false) readSeedB,
      checkEq "server connection A shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownConnA,
      checkEq "pending read on shut-down server connection fails handleClosed"
        (Except.error closedErr : Except CarrierError ReadResult) readARes,
      checkEq "pending waitClosed on shut-down server connection fails handleClosed"
        (Except.error closedErr : Except CarrierError Unit) waitARes,
      checkEq "second waitClosed on shut-down connection fails handleClosed"
        (Except.error closedErr : Except CarrierError Unit) waitAAgain,
      checkEq "openStream on shut-down connection fails handleClosed"
        (some closedErr) (carrierErrorOf openAfterA),
      checkEq "close on shut-down connection fails handleClosed"
        (Except.error closedErr : Except CarrierError Unit) closeAfterA,
      checkEq "second shutdown on shut-down connection fails handleClosed"
        (Except.error closedErr : Except CarrierError Unit) shutdownAgainA,
      checkEq "stream write on shut-down connection fails handleClosed"
        (Except.error closedErr : Except CarrierError Unit) writeAfterA,
      checkEq "shared server endpoint open before connection A shutdown"
        (0 : Nat) preShutdownSnap.closeCount,
      checkEq "shared server endpoint stays open after connection A shutdown"
        (0 : Nat) postShutdownSnap.closeCount,
      checkEq "connection B control read returns exact payload"
        (ReadResult.data (bytesOf "c") false) readCtrlB,
      checkEq "shared server endpoint open before server close"
        (0 : Nat) preCloseServerSnap.closeCount,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "acceptConnection after server close fails handleClosed"
        (some closedErr) (carrierErrorOf acceptAfter),
      checkEq "second server close fails handleClosed"
        (Except.error closedErr : Except CarrierError Unit) closeServerSecond,
      checkEq "openStream on connA after server close fails handleClosed"
        (some closedErr) (carrierErrorOf openAfterServerClose),
      checkEq "client A shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClientA,
      checkEq "client B shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClientB,
      checkEq "server endpoint closes exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "client A endpoint closes exactly once" (1 : Nat) finalClientA.closeCount,
      checkEq "client B endpoint closes exactly once" (1 : Nat) finalClientB.closeCount,
      checkEq "no harness timers remain" (0 : Nat) pendingTimers ]
  pure { name := "slice6-stopped-server", cases := cases }

-- Group: startup errors close the endpoint once and role refusal closes none ----------------

private structure CloseCounter where
  state : Std.Mutex Nat

private def CloseCounter.new : IO CloseCounter := do
  pure { state := ← Std.Mutex.new 0 }

private def CloseCounter.bump (counter : CloseCounter) : IO Unit :=
  counter.state.atomically do
    let current ← get
    set (current + 1)

private def CloseCounter.read (counter : CloseCounter) : IO Nat :=
  counter.state.atomically do
    let current ← get
    pure current

private def failingLocalAddrEndpoint (counter : CloseCounter) : LeaninQuic.Endpoint :=
  { sendTo := fun _ _ => throw (.io "unexpected send on failing startup endpoint")
    recvFromWith? := fun _ _ => throw (.io "unexpected receive on failing startup endpoint")
    close := LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO counter.bump)
    localAddr := throw (IO.Error.userError "injected localAddr failure") }

private def isEndpointError : CarrierError → Bool
  | .endpoint message => !message.isEmpty
  | _ => false

private def isInvalidConfigurationError : CarrierError → Bool
  | .invalidConfiguration reason => !reason.isEmpty
  | _ => false

private def startupErrorsProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let clientCounter ← liftIOC CloseCounter.new
  let clientFail ← captureCarrier
    (LeaninQuic.Client.startWithEndpoint
      (clientConfig clock clientAddrA (mintedCid 0))
      (failingLocalAddrEndpoint clientCounter))
  let clientCloseCount ← liftIOC (CloseCounter.read clientCounter)
  let clientErr? := carrierErrorOf clientFail

  let serverCounter ← liftIOC CloseCounter.new
  let serverFail ← captureCarrier
    (LeaninQuic.Server.startWithEndpoint (serverConfig clock)
      (failingLocalAddrEndpoint serverCounter))
  let serverCloseCount ← liftIOC (CloseCounter.read serverCounter)
  let serverErr? := carrierErrorOf serverFail

  let bankWrong ← liftIOC (Bank.new [serverAddr])
  let wrongRoleConfig : ServerConfig FakeHandshakeSession :=
    { serverConfig clock with engineConfig := clientEngineConfig }
  let wrongRole ← captureCarrier
    (LeaninQuic.Server.startWithEndpoint wrongRoleConfig
      (Bank.endpoint bankWrong serverAddr))
  let wrongRoleSnap ← liftIOC (Bank.snapshot bankWrong serverAddr)
  let wrongRoleErr? := carrierErrorOf wrongRole

  let bankWorking ← liftIOC (Bank.new [serverAddr])
  let validServer ← mustCarrier "valid server start"
    (LeaninQuic.Server.startWithEndpoint (serverConfig clock)
      (Bank.endpoint bankWorking serverAddr))
  Bank.awaitParked bankWorking serverAddr
  let reportedAddr ← liftIOC (LeaninQuic.ServerHandle.localAddr validServer)
  let closeValid ← captureCarrier (LeaninQuic.ServerHandle.close validServer)
  let validSnap ← liftIOC (Bank.snapshot bankWorking serverAddr)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkBool "client startup localAddr failure returns typed endpoint error"
        (match clientErr? with
          | some error => isEndpointError error
          | none => false),
      checkEq "client startup localAddr failure closes endpoint once"
        (1 : Nat) clientCloseCount,
      checkBool "server startup localAddr failure returns typed endpoint error"
        (match serverErr? with
          | some error => isEndpointError error
          | none => false),
      checkEq "server startup localAddr failure closes endpoint once"
        (1 : Nat) serverCloseCount,
      checkBool "wrong-role server start returns typed invalidConfiguration error"
        (match wrongRoleErr? with
          | some error => isInvalidConfigurationError error
          | none => false),
      checkEq "wrong-role server start performs zero endpoint closes"
        (0 : Nat) wrongRoleSnap.closeCount,
      checkBool "positive control: valid server start returns configured local address"
        (sameAddr serverAddr reportedAddr),
      checkEq "positive control: valid server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeValid,
      checkEq "positive control: valid server endpoint closes once"
        (1 : Nat) validSnap.closeCount,
      checkEq "no harness timers remain" (0 : Nat) pendingTimers ]
  pure { name := "slice6-startup-errors", cases := cases }

-- Group: dropped datagrams classify and leave live connections unchanged --------------------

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

  -- A valid client still establishes after the pre-establishment drops.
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

  -- Established server drops leave both observations and send logs unchanged.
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

  -- Malformed datagrams delivered to the established client are refused without change.
  let badClient : List (List UInt8) := [[], [0x40, 0xaa, 0xbb], [0xc0, 0x00]]
  let preClientBad ← liftIOC (Bank.snapshot bank clientAddrA)
  for bad in badClient do
    let _ ← captureNet (Bank.deliverRaw bank clientAddrA serverAddr bad)
  Bank.awaitIdle bank clientAddrA (preClientBad.dataDelivered + badClient.length)
  let postClientBad ← liftIOC (Bank.snapshot bank clientAddrA)
  let postClientBadServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let postClientObs ← observe client
  let postServerObs ← observe serverConn

  -- Live stream exchange still works after all dropped/refused datagrams.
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
  let shutdownClient ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown client)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    dropPureCases ++
    [ checkEq "dropped server datagrams send nothing"
        preDropsServer.sendLog.length postDropsServer.sendLog.length,
      checkEq "dropped server datagrams record no send call"
        preDropsServer.sendCalls postDropsServer.sendCalls,
      checkEq "dropped server datagrams never close server endpoint"
        (0 : Nat) postDropsServer.closeCount,
      checkEq "valid client still establishes after dropped datagrams"
        Quic.Connection.Engine.Status.established connObsAfterAccept.status,
      checkBool "valid client handshake completes after dropped datagrams"
        (connObsAfterAccept.handshakeComplete &&
          connObsAfterAccept.status == Quic.Connection.Engine.Status.established),
      checkEq "dropped server datagrams leave server observation unchanged"
        preEstServerObs postEstServerObs,
      checkEq "dropped server datagrams leave client observation unchanged"
        preEstClientObs postEstClientObs,
      checkEq "dropped server datagrams send nothing while established"
        preEstServerSnap.sendLog.length postEstServerSnap.sendLog.length,
      checkEq "dropped server datagrams send no client datagram"
        preEstClientSnap.sendLog.length postEstClientSnap.sendLog.length,
      checkBool "malformed client datagram is delivered to client endpoint"
        (preClientBad.dataDelivered < postClientBad.dataDelivered),
      checkEq "malformed client datagrams keep connection established"
        Quic.Connection.Engine.Status.established postClientObs.status,
      checkBool "malformed client datagrams keep handshake complete and send count"
        (postClientObs.handshakeComplete &&
          postClientObs.datagramsSent == preEstClientObs.datagramsSent),
      checkEq "malformed client datagrams leave server observation unchanged"
        postServerObs preEstServerObs,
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
  pure { name := "slice6-datagram-drops", cases := cases }

-- Group: malformed datagram and refusal isolation across two server connections ------------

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
  let _ ← mustCarrier "conn A established"
    (LeaninQuic.ConnectionHandle.waitEstablished connA)
  let _ ← mustCarrier "client A established"
    (LeaninQuic.ConnectionHandle.waitEstablished clientA)
  let clientB ← mustCarrier "client B start"
    (LeaninQuic.Client.startWithEndpoint
      (clientConfig clock clientAddrB (mintedCid 1))
      (Bank.endpoint bank clientAddrB))
  let connB ← mustCarrier "accept B" (LeaninQuic.ServerHandle.acceptConnection server)
  let _ ← mustCarrier "conn B established"
    (LeaninQuic.ConnectionHandle.waitEstablished connB)
  let _ ← mustCarrier "client B established"
    (LeaninQuic.ConnectionHandle.waitEstablished clientB)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]

  -- Seed a stream and served read on each connection.
  let preA ← liftIOC (Bank.snapshot bank serverAddr)
  let sA ← mustCarrier "open A stream" (LeaninQuic.ConnectionHandle.openStream clientA .bidi)
  let _ ← mustCarrier "write a" (LeaninQuic.StreamHandle.write sA (bytesOf "a"))
  let _ ← mustCarrier "flush a" (LeaninQuic.StreamHandle.flush sA)
  Bank.awaitIdle bank serverAddr (preA.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let srvA ← mustCarrier "accept A stream" (LeaninQuic.ConnectionHandle.acceptStream connA)
  let readA ← mustCarrier "read a" (LeaninQuic.StreamHandle.read srvA 1)
  let preB ← liftIOC (Bank.snapshot bank serverAddr)
  let sB ← mustCarrier "open B stream" (LeaninQuic.ConnectionHandle.openStream clientB .bidi)
  let _ ← mustCarrier "write b" (LeaninQuic.StreamHandle.write sB (bytesOf "b"))
  let _ ← mustCarrier "flush b" (LeaninQuic.StreamHandle.flush sB)
  Bank.awaitIdle bank serverAddr (preB.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let srvB ← mustCarrier "accept B stream" (LeaninQuic.ConnectionHandle.acceptStream connB)
  let readB ← mustCarrier "read b" (LeaninQuic.StreamHandle.read srvB 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]

  let readATask ← spawnAndPark bank serverAddr
    (LeaninQuic.StreamHandle.read srvA 4)
  let readBTask ← spawnAndPark bank serverAddr
    (LeaninQuic.StreamHandle.read srvB 4)

  -- Step 1: malformed datagram addressed to A is refused by A only.
  let preIsoServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let preIsoABefore ← observe connA
  let preIsoB ← observe connB
  let injected := shortHeaderFor (mintedCid 0)
  let _ ← captureNet (Bank.deliverRaw bank serverAddr clientAddrA injected)
  Bank.awaitIdle bank serverAddr (preIsoServerSnap.dataDelivered + 1)
  let postIsoServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let postIsoA ← observe connA
  let postIsoB ← observe connB

  -- Step 2: invalid engine command on A leaves B untouched.
  let preCmdA ← observe connA
  let preCmdB ← observe connB
  let preCmdServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let resetOverflow ← captureCarrier
    (LeaninQuic.StreamHandle.reset sA (2 ^ 62))
  let postCmdA ← observe connA
  let postCmdB ← observe connB
  let postCmdServerSnap ← liftIOC (Bank.snapshot bank serverAddr)

  -- Step 3: pending reads on A and B resolve with their exact per-connection payloads.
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

  -- Step 4: cleanup.
  let shutdownA ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown clientA)
  let shutdownB ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown clientB)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalA ← liftIOC (Bank.snapshot bank clientAddrA)
  let finalB ← liftIOC (Bank.snapshot bank clientAddrB)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "control: read A returns written byte"
        (ReadResult.data (bytesOf "a") false) readA,
      checkEq "control: read B returns written byte"
        (ReadResult.data (bytesOf "b") false) readB,
      checkEq "malformed datagram addressed to A increments only A datagramsReceived"
        (preIsoABefore.datagramsReceived + 1) postIsoA.datagramsReceived,
      checkEq "malformed datagram on A keeps A status established"
        Quic.Connection.Engine.Status.established postIsoA.status,
      checkEq "malformed datagram on A sends no server datagram"
        preIsoServerSnap.sendLog.length postIsoServerSnap.sendLog.length,
      checkEq "connection B observation unchanged by malformed datagram on A"
        preIsoB postIsoB,
      checkEq "overflow reset on A refuses engine codec overflow"
        (Except.error (CarrierError.engine (.codec .overflow)) : Except CarrierError Unit)
        resetOverflow,
      checkEq "connection A observation unchanged by command refusal"
        preCmdA postCmdA,
      checkEq "connection B observation unchanged by A command refusal"
        preCmdB postCmdB,
      checkEq "A command refusal sends no server datagram"
        preCmdServerSnap.sendLog.length postCmdServerSnap.sendLog.length,
      checkEq "pending read on A resolves with valid per-connection bytes"
        (Except.ok (ReadResult.data (bytesOf "c") false)) readARes,
      checkEq "pending read on B resolves with valid per-connection bytes"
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
  pure { name := "slice6-connection-isolation", cases := cases }

-- Group: client sendTo failure surfaces to waiters and stops the loop once ----------------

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
  let sendErr ← captureCarrier (LeaninQuic.StreamHandle.flush s)
  let acceptRes ← awaitCarrierTask acceptTask
  let waitRes ← awaitCarrierTask waitTask
  let postClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let postServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let newOpen ← captureCarrier
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let sendFailure : CarrierError := .transport (.io "injected send failure")
  let cases :=
    [ checkEq "flush sendTo failure returns typed transport error"
        (Except.error sendFailure : Except CarrierError Unit) sendErr,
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
        (some sendFailure) (carrierErrorOf newOpen),
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "server endpoint closes exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "client endpoint remains closed once" (1 : Nat) finalClient.closeCount,
      checkEq "no harness timers remain after both loops stop" (0 : Nat) pendingTimers ]
  pure { name := "slice6-client-send-failure", cases := cases }

-- Group: client receive failure surfaces to waiters and stops the loop once ----------------

private def clientRecvFailureProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPair clock bank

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
  let _ ← Bank.failParkedReceive bank clientAddrA (.io "injected receive failure")
  let readRes ← awaitCarrierTask readTask
  let acceptRes ← awaitCarrierTask acceptTask
  let waitRes ← awaitCarrierTask waitTask
  let postClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let newOpen ← captureCarrier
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
        (some recvFailure) (carrierErrorOf newOpen),
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "server endpoint closes exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "client endpoint remains closed once" (1 : Nat) finalClient.closeCount,
      checkEq "no harness timers remain after receive failure" (0 : Nat) pendingTimers ]
  pure { name := "slice6-client-recv-failure", cases := cases }

-- Group: client close failure closes once and keeps shutdown waiter failure -----------------

private def clientCloseFailureProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, _serverConn, server) ← startPair clock bank

  let acceptTask ← spawnClientAndPark bank clientAddrA client
    (LeaninQuic.ConnectionHandle.acceptStream client)
  liftIOC (Bank.setFailClose bank clientAddrA true)
  let closeError ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown client)
  let acceptRes ← awaitCarrierTask acceptTask
  let postClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let shutdownAgain ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "shutdown endpoint close failure returns typed transport error"
        (Except.error (CarrierError.transport (.io "injected close failure")) :
          Except CarrierError Unit) closeError,
      checkEq "pending accept fails handleClosed during shutdown"
        (some CarrierError.handleClosed) (carrierErrorOf acceptRes),
      checkEq "client endpoint close attempted exactly once"
        (1 : Nat) postClientSnap.closeCount,
      checkEq "second shutdown after close failure refuses handleClosed"
        (some CarrierError.handleClosed) (carrierErrorOf shutdownAgain),
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "client endpoint still closed once" (1 : Nat) finalClient.closeCount,
      checkEq "no harness timers remain" (0 : Nat) pendingTimers ]
  pure { name := "slice6-client-close-failure", cases := cases }

-- Group: server sendTo failure during connection creation closes once ----------------------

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
  let shutdownClient ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown client)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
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
      checkEq "no harness timers remain" (0 : Nat) pendingTimers ]
  pure { name := "slice6-server-send-failure", cases := cases }

-- Group: server receive failure surfaces to accept waiter and closes once -------------------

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
  let _ ← Bank.failParkedReceive bank serverAddr (.io "injected receive failure")
  let acceptRes ← awaitCarrierTask acceptTask
  let postServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let acceptAfter ← captureCarrier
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
        (some recvFailure) (carrierErrorOf acceptAfter),
      checkEq "server endpoint final close count is one" (1 : Nat) finalServer.closeCount,
      checkEq "no harness timers remain" (0 : Nat) pendingTimers ]
  pure { name := "slice6-server-recv-failure", cases := cases }

-- Scripted pure-engine peer fixtures for the registration race -----------------------------

private def stepPeerDatagrams (clock : LeanIn.Runtime.Clock)
    (driver : DriverState FakeHandshakeSession)
    (incoming : List (List UInt8)) :
    IOAsync (DriverState FakeHandshakeSession × List Quic.Bytes) := do
  match incoming with
  | [] => pure (driver, [])
  | bytes :: rest =>
      let now ← liftIOC clock.now
      match Driver.step fakeCrypto fakeHandshakeDefault now driver (.receiveDatagram bytes) with
      | .error _ => stepPeerDatagrams clock driver rest
      | .ok (driver', effects) =>
          let (driver'', out) ← stepPeerDatagrams clock driver' rest
          pure (driver'', effects.datagrams ++ out)

private partial def completeServerPeerHandshake (bank : Bank)
    (clock : LeanIn.Runtime.Clock)
    (carrierAddr peerAddr : Std.Net.SocketAddress)
    (handle : ConnectionHandle)
    (driver : DriverState FakeHandshakeSession) (fuel : Nat) :
    IOAsync (DriverState FakeHandshakeSession) := do
  if fuel == 0 then
    throw (.userError "server peer handshake did not complete within fuel")
  else
    let incoming ← liftIOC (Bank.takeIncoming bank peerAddr)
    if incoming.isEmpty then
      let obs ← observe handle
      let peerEstablished :=
        driver.state.status == .established && driver.state.handshakeComplete
      let carrierEstablished :=
        obs.status == .established && obs.handshakeComplete
      if peerEstablished && carrierEstablished then
        pure driver
      else
        throw (.userError "server peer handshake stalled with no incoming datagram")
    else
      let (driver', out) ← stepPeerDatagrams clock driver incoming
      if out.isEmpty then
        completeServerPeerHandshake bank clock carrierAddr peerAddr handle driver'
          (fuel - 1)
      else
        let before ← liftIOC (Bank.snapshot bank carrierAddr)
        Bank.deliverBatch bank carrierAddr peerAddr out
        Bank.awaitParked bank carrierAddr (after := some before.parkCount)
        completeServerPeerHandshake bank clock carrierAddr peerAddr handle driver'
          (fuel - 1)

private partial def completeClientPeerHandshake (bank : Bank)
    (clock : LeanIn.Runtime.Clock)
    (handshake : Quic.Handshake FakeHandshakeSession)
    (carrierAddr peerAddr : Std.Net.SocketAddress)
    (handle : ConnectionHandle)
    (driver : DriverState FakeHandshakeSession) (fuel : Nat) :
    IOAsync (DriverState FakeHandshakeSession) := do
  if fuel == 0 then
    throw (.userError "client peer handshake did not complete within fuel")
  else
    let next? ← liftIOC (Bank.popIncoming bank peerAddr)
    match next? with
    | none =>
        let obs ← observe handle
        let peerEstablished :=
          driver.state.status == .established && driver.state.handshakeComplete
        let carrierEstablished :=
          obs.status == .established && obs.handshakeComplete
        if peerEstablished && carrierEstablished then
          pure driver
        else
          throw (.userError "client peer handshake stalled with no incoming datagram")
    | some bytes =>
        let now ← liftIOC clock.now
        match Driver.step fakeCrypto handshake now driver
            (.receiveDatagram bytes) with
        | .error _ =>
            completeClientPeerHandshake bank clock handshake carrierAddr peerAddr handle
              driver (fuel - 1)
        | .ok (driver', effects) =>
            if driver'.state.status == .closed then
              throw (.userError
                s!"client peer closed during handshake: {reprStr driver'.state.closeInfo}")
            let out := effects.datagrams
            if !out.isEmpty then
              let before ← liftIOC (Bank.snapshot bank carrierAddr)
              Bank.deliverBatch bank carrierAddr peerAddr out
              Bank.awaitParked bank carrierAddr (after := some before.parkCount)
            completeClientPeerHandshake bank clock handshake carrierAddr peerAddr handle
              driver' (fuel - 1)

private structure PeerEmission where
  driver : DriverState FakeHandshakeSession
  streamId : Quic.StreamId
  streamDatagrams : List Quic.Bytes
  closeDatagrams : List Quic.Bytes

private def peerRaceEmission (clock : LeanIn.Runtime.Clock)
    (handshake : Quic.Handshake FakeHandshakeSession)
    (driver : DriverState FakeHandshakeSession) : IOAsync PeerEmission := do
  let now ← liftIOC clock.now
  let (driver1, sid) ←
    match Driver.step fakeCrypto handshake now driver (.openStream .bidi) with
    | .error error =>
        throw (.userError s!"peer openStream failed: {reprStr error}")
    | .ok (driver', effects) =>
        match effects.streamAccepted with
        | sid :: _ => pure (driver', sid)
        | [] => throw (.userError "peer openStream produced no streamAccepted action")
  let (driver2, streamDatagrams) ←
    match Driver.step fakeCrypto handshake now driver1
        (.writeStream sid (bytesOf "r") false) with
    | .error error =>
        throw (.userError s!"peer writeStream failed: {reprStr error}")
    | .ok (driver', effects) =>
        let datagrams := effects.datagrams
        if datagrams.isEmpty then
          throw (.userError "peer writeStream produced no sendDatagram action")
        else
          pure (driver', datagrams)
  let (driver3, closeDatagrams) ←
    match Driver.step fakeCrypto handshake now driver2
        (.closeApplication 0x21 (bytesOf "gone")) with
    | .error error =>
        throw (.userError s!"peer closeApplication failed: {reprStr error}")
    | .ok (driver', effects) =>
        let datagrams := effects.datagrams
        if datagrams.isEmpty then
          throw (.userError "peer closeApplication produced no sendDatagram action")
        else
          pure (driver', datagrams)
  pure { driver := driver3
         streamId := sid
         streamDatagrams := streamDatagrams
         closeDatagrams := closeDatagrams }

private structure RaceObservations where
  acceptRes : Except CarrierError StreamHandle
  closedVal : Bool
  writeRes : Except CarrierError Unit
  flushRes : Except CarrierError Unit
  readRes : Except CarrierError ReadResult
  obs : ConnectionObservation
  waitClosedRes : Except CarrierError Unit
  openAfterRes : Except CarrierError StreamHandle

private def runRaceSteps (bank : Bank)
    (carrierAddr peerAddr : Std.Net.SocketAddress)
    (conn : ConnectionHandle) (emission : PeerEmission) :
    IOAsync RaceObservations := do
  let acceptTask ← spawnClientAndPark bank carrierAddr conn
    (LeaninQuic.ConnectionHandle.acceptStream conn)
  let beforeBatch ← liftIOC (Bank.snapshot bank carrierAddr)
  let batch := emission.streamDatagrams ++ emission.closeDatagrams
  Bank.deliverBatch bank carrierAddr peerAddr batch
  Bank.awaitParked bank carrierAddr (after := some beforeBatch.parkCount)
  let acceptRes ← awaitCarrierTask acceptTask
  let (closedVal, writeRes, flushRes, readRes) ←
    match acceptRes with
    | .ok handle =>
        let isClosed ← liftIOC (LeaninQuic.StreamHandle.closed handle)
        let writeRes ← captureCarrier
          (LeaninQuic.StreamHandle.write handle (bytesOf "x"))
        let flushRes ← captureCarrier (LeaninQuic.StreamHandle.flush handle)
        let readRes ← captureCarrier (LeaninQuic.StreamHandle.read handle 4)
        pure (isClosed, writeRes, flushRes, readRes)
    | .error _ =>
        pure (false,
          (Except.error CarrierError.handleClosed : Except CarrierError Unit),
          (Except.error CarrierError.handleClosed : Except CarrierError Unit),
          (Except.error CarrierError.handleClosed : Except CarrierError ReadResult))
  let obs ← observe conn
  let waitClosedRes ← captureCarrier (LeaninQuic.ConnectionHandle.waitClosed conn)
  let openAfterRes ← captureCarrier
    (LeaninQuic.ConnectionHandle.openStream conn .bidi)
  pure { acceptRes := acceptRes
         closedVal := closedVal
         writeRes := writeRes
         flushRes := flushRes
         readRes := readRes
         obs := obs
         waitClosedRes := waitClosedRes
         openAfterRes := openAfterRes }

private def registerRaceProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc

  -- Scenario (a): client carrier against a scripted pure-engine server peer.
  let bankA ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let client ← mustCarrier "client start"
    (LeaninQuic.Client.startWithEndpoint
      (clientConfig clock clientAddrA (mintedCid 0))
      (Bank.endpoint bankA clientAddrA))
  let serverPeerConfig :=
    LeaninQuic.connectionConfigForInitial serverTemplate fakeInitialDcid (mintedCid 0)
  let (serverPeer0, serverPeerEffects0) ←
    match Driver.create serverPeerConfig fakeCrypto fakeHandshakeDefault (some clientAddrA) with
    | .error error => throw (.userError s!"server peer create failed: {reprStr error}")
    | .ok result => pure result
  if !serverPeerEffects0.datagrams.isEmpty then
    let before0 ← liftIOC (Bank.snapshot bankA clientAddrA)
    Bank.deliverBatch bankA clientAddrA serverAddr serverPeerEffects0.datagrams
    Bank.awaitParked bankA clientAddrA (after := some before0.parkCount)
  let serverPeer ← completeServerPeerHandshake bankA clock clientAddrA serverAddr
    client serverPeer0 32
  let _ ← mustCarrier "client waitEstablished"
    (LeaninQuic.ConnectionHandle.waitEstablished client)
  let emissionA ← peerRaceEmission clock fakeHandshakeDefault serverPeer
  let obsA ← runRaceSteps bankA clientAddrA serverAddr client emissionA
  let shutdownA ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown client)
  let closeSnapA ← liftIOC (Bank.snapshot bankA clientAddrA)
  let pendingA ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let acceptedSidA : Option Quic.StreamId :=
    match obsA.acceptRes with
    | .ok handle => some (LeaninQuic.StreamHandle.streamId handle)
    | .error _ => none
  let acceptOkA :=
    match obsA.acceptRes with
    | .ok _ => true
    | .error _ => false
  let peerCloseInfoA := closeInfoOf .peer 0x21 (bytesOf "gone")
  let closedErr : CarrierError := .engine .connectionClosed
  let casesA :=
    [ checkEq "client scenario: peer produced server-initiated bidi stream id 1"
        (1 : Nat) emissionA.streamId.value,
      checkBool "client scenario: acceptStream resolves .ok handle" acceptOkA,
      checkEq "client scenario: accepted handle streamId equals peer-produced stream id"
        (some emissionA.streamId) acceptedSidA,
      checkEq "client scenario: late handle reports closed" (true : Bool) obsA.closedVal,
      checkEq "client scenario: late handle write refuses connectionClosed"
        (Except.error closedErr : Except CarrierError Unit) obsA.writeRes,
      checkEq "client scenario: late handle flush refuses connectionClosed"
        (Except.error closedErr : Except CarrierError Unit) obsA.flushRes,
      checkEq "client scenario: late handle read refuses connectionClosed"
        (Except.error closedErr : Except CarrierError ReadResult) obsA.readRes,
      checkEq "client scenario: connection status is closed"
        Quic.Connection.Engine.Status.closed obsA.obs.status,
      checkEq "client scenario: connection records peer application close info"
        (some peerCloseInfoA) obsA.obs.closeInfo,
      checkEq "client scenario: waitClosed resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) obsA.waitClosedRes,
      checkEq "client scenario: post-close openStream refuses connectionClosed"
        (some closedErr) (carrierErrorOf obsA.openAfterRes),
      checkEq "client scenario: shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownA,
      checkEq "client scenario: client endpoint closes exactly once"
        (1 : Nat) closeSnapA.closeCount,
      checkEq "client scenario: no harness timers remain" (0 : Nat) pendingA ]

  -- Scenario (b): server carrier against a scripted pure-engine client peer.
  let bankB ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let server ← mustCarrier "server start scenario b"
    (LeaninQuic.Server.startWithEndpoint (serverConfig clock)
      (Bank.endpoint bankB serverAddr))
  let acceptTask ← spawnCarrierTask (LeaninQuic.ServerHandle.acceptConnection server)
  let clientCfg := clientConfig clock clientAddrA (mintedCid 0)
  let (clientPeer0, clientPeerEffects0) ←
    match Driver.create clientCfg.engineConfig clientCfg.crypto clientCfg.handshake
        (some serverAddr) with
    | .error error => throw (.userError s!"client peer create failed: {reprStr error}")
    | .ok result => pure result
  let preInitB ← liftIOC (Bank.snapshot bankB serverAddr)
  Bank.deliverBatch bankB serverAddr clientAddrA clientPeerEffects0.datagrams
  Bank.awaitParked bankB serverAddr (after := some preInitB.parkCount)
  let connB ← outstandingCarrier (← awaitCarrierTask acceptTask) "accept connection scenario b"
  let clientPeer ← completeClientPeerHandshake bankB clock clientCfg.handshake
    serverAddr clientAddrA connB clientPeer0 32
  let _ ← mustCarrier "server connection waitEstablished"
    (LeaninQuic.ConnectionHandle.waitEstablished connB)
  let emissionB ← peerRaceEmission clock clientCfg.handshake clientPeer
  let obsB ← runRaceSteps bankB serverAddr clientAddrA connB emissionB
  let shutdownB ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown connB)
  let closeServerB ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let closeSnapB ← liftIOC (Bank.snapshot bankB serverAddr)
  let pendingB ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let acceptedSidB : Option Quic.StreamId :=
    match obsB.acceptRes with
    | .ok handle => some (LeaninQuic.StreamHandle.streamId handle)
    | .error _ => none
  let acceptOkB :=
    match obsB.acceptRes with
    | .ok _ => true
    | .error _ => false
  let peerCloseInfoB := closeInfoOf .peer 0x21 (bytesOf "gone")
  let casesB :=
    [ checkEq "server scenario: peer produced client-initiated bidi stream id 0"
        (0 : Nat) emissionB.streamId.value,
      checkBool "server scenario: acceptStream resolves .ok handle" acceptOkB,
      checkEq "server scenario: accepted handle streamId equals peer-produced stream id"
        (some emissionB.streamId) acceptedSidB,
      checkEq "server scenario: late handle reports closed" (true : Bool) obsB.closedVal,
      checkEq "server scenario: late handle write refuses connectionClosed"
        (Except.error closedErr : Except CarrierError Unit) obsB.writeRes,
      checkEq "server scenario: late handle flush refuses connectionClosed"
        (Except.error closedErr : Except CarrierError Unit) obsB.flushRes,
      checkEq "server scenario: late handle read refuses connectionClosed"
        (Except.error closedErr : Except CarrierError ReadResult) obsB.readRes,
      checkEq "server scenario: connection status is closed"
        Quic.Connection.Engine.Status.closed obsB.obs.status,
      checkEq "server scenario: connection records peer application close info"
        (some peerCloseInfoB) obsB.obs.closeInfo,
      checkEq "server scenario: waitClosed resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) obsB.waitClosedRes,
      checkEq "server scenario: post-close openStream refuses connectionClosed"
        (some closedErr) (carrierErrorOf obsB.openAfterRes),
      checkEq "server scenario: shutdown on protocol-closed connection refuses connectionClosed"
        (Except.error closedErr : Except CarrierError Unit) shutdownB,
      checkEq "server scenario: server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServerB,
      checkEq "server scenario: server endpoint closes exactly once"
        (1 : Nat) closeSnapB.closeCount,
      checkEq "server scenario: no harness timers remain" (0 : Nat) pendingB ]

  pure { name := "slice6-register-race", cases := casesA ++ casesB }

-- Group: error representations carry no connection identity token --------------------------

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
      ("invalid configuration", .invalidConfiguration "role refusal"),
      ("endpoint error", .endpoint "local address failure") ]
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
  let constructorChecks :=
    [ checkBool "handleClosed and streamClosed constructors are distinct"
        (CarrierError.handleClosed != CarrierError.streamClosed),
      checkBool "handleClosed and engine connectionClosed constructors are distinct"
        (CarrierError.handleClosed != CarrierError.engine .connectionClosed) ]
  detectorControl :: (markerControls ++ absentChecks ++ constructorChecks)

private def noIdentityProgram (_hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  pure { name := "slice6-no-identity", cases := noIdentityCases }

-- Loopback fixtures over pinned LeanIn UDP clients ---------------------------------------

private def netErrorText : LeanIn.Net.Error → String
  | .connect message => s!"connect: {message}"
  | .dns message => s!"dns: {message}"
  | .deadline => "deadline"
  | .cancelled => "cancelled"
  | .busy => "busy"
  | .closed => "closed"
  | .io message => s!"io: {message}"

private def liftIOE {α : Type} (action : IO α) : IOAsync α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO action)

private def liftNet {α : Type} (action : LeanIn.Task.EAsync LeanIn.Net.Error α) : IOAsync α :=
  ⟨fun k ctx => action.step (fun result ctx' => k (match result with
    | .ok value => .ok value
    | .error error => .error (.userError (netErrorText error))) ctx') ctx⟩

private def captureNetIO {α : Type} (action : LeanIn.Task.EAsync LeanIn.Net.Error α) :
    IOAsync (Except LeanIn.Net.Error α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def loopbackClientEngineConfig : Quic.Connection.Engine.Config :=
  { role := .client
    localTransportParameters := fakeClientTransportParameters
    initialDcid := fakeInitialDcid
    localInitialScid := fakeClientScid
    originalDcid := fakeInitialDcid
    alpnProtocols := [fakeAlpn] }

private def loopbackServerEngineConfig : Quic.Connection.Engine.Config :=
  { role := .server
    localTransportParameters := fakeServerTransportParameters
    initialDcid := fakeInitialDcid
    localInitialScid := fakeServerScid
    originalDcid := fakeInitialDcid
    alpnProtocols := [fakeAlpn] }

private structure PeerCounters where
  sent : Nat := 0
  received : Nat := 0
  bytesSent : Nat := 0
  bytesReceived : Nat := 0

private def peerObservation (driver : DriverState FakeHandshakeSession)
    (counters : PeerCounters) : ConnectionObservation :=
  { status := driver.state.status
    handshakeComplete := driver.state.handshakeComplete
    handshakeConfirmed := driver.state.handshakeConfirmed
    closeInfo := driver.state.closeInfo
    datagramsSent := counters.sent
    datagramsReceived := counters.received
    bytesSent := counters.bytesSent
    bytesReceived := counters.bytesReceived }

private partial def sendPeerActions (pc : LeanIn.Net.Udp.PinnedClient)
    (driver : DriverState FakeHandshakeSession) (counters : PeerCounters)
    (actions : List Quic.Connection.Engine.Action) : IOAsync PeerCounters := do
  match actions with
  | [] => pure counters
  | action :: rest =>
      match action with
      | .sendDatagram bytes =>
          match driver.peerAddr with
          | none => throw (.userError "peer has no target address")
          | some target =>
              let payload := ByteArray.mk bytes.toArray
              match ← captureNetIO (LeanIn.Net.Udp.PinnedClient.sendTo pc payload target) with
              | .ok () =>
                  sendPeerActions pc driver
                    { counters with
                        sent := counters.sent + 1
                        bytesSent := counters.bytesSent + bytes.length }
                    rest
              | .error error => throw (.userError (netErrorText error))
      | _ => sendPeerActions pc driver counters rest

private partial def peerLoop (pc : LeanIn.Net.Udp.PinnedClient)
    (clock : LeanIn.Runtime.Clock) (driver : DriverState FakeHandshakeSession)
    (counters : PeerCounters) (stopAtEstablished : Bool)
    (closedCell : Option (LeanIn.Task.Join
      (Except IO.Error ConnectionObservation))) : IOAsync Unit := do
  let controls : LeanIn.Net.Udp.RecvFromControls := { maxSize := 65536 }
  match ← captureNetIO (LeanIn.Net.Udp.PinnedClient.recvFromWith? pc clock controls) with
  | .ok received =>
      let bytes := received.payload.toList
      let counters := { counters with
        received := counters.received + 1
        bytesReceived := counters.bytesReceived + bytes.length }
      let now ← liftIOE clock.now
      match Driver.step fakeCrypto fakeHandshakeDefault now driver (.receiveDatagram bytes) with
      | .error _ => peerLoop pc clock driver counters stopAtEstablished closedCell
      | .ok (driver', effects) =>
          let counters ← sendPeerActions pc driver' counters effects.actions
          let established :=
            driver'.state.status == .established && driver'.state.handshakeComplete
          if stopAtEstablished && established then
            pure ()
          else if driver'.state.status == .closed then
            match closedCell with
            | some cell =>
                let push ← getPush (ε := IO.Error)
                liftIOE (LeanIn.Task.Join.resolveFirst cell push
                  (.ok (peerObservation driver' counters)))
            | none => pure ()
          else
            peerLoop pc clock driver' counters stopAtEstablished closedCell
  | .error .closed => pure ()
  | .error error => throw (.userError (netErrorText error))

private def pinnedLoopbackConfig (clock : LeanIn.Runtime.Clock)
    (peerAddr : Std.Net.SocketAddress) : ClientConfig FakeHandshakeSession :=
  { engineConfig := loopbackClientEngineConfig
    crypto := fakeCrypto
    handshake := fakeHandshakeDefault
    clock := clock
    remoteAddr := peerAddr
    bindAddr := LeanIn.Runtime.loopback 0 }

private def addressIsLoopback (address : Std.Net.SocketAddress) : Bool :=
  match address with
  | .v4 v4 =>
      let octets := v4.addr.octets
      octets[0]! == 127 && octets[1]! == 0 && octets[2]! == 0 && octets[3]! == 1
        && v4.port.toNat != 0
  | .v6 _ => false

private def loopbackErrorsProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let peerClient ← liftNet
    (LeanIn.Net.Udp.PinnedClient.«open» (LeanIn.Runtime.loopback 0))
  let peerAddr ← liftIOE (LeanIn.Net.Udp.PinnedClient.localAddr peerClient)
  let handle ← mustCarrier "client start"
    (LeaninQuic.Client.start (pinnedLoopbackConfig clock peerAddr))
  let clientAddr ← liftIOE (LeaninQuic.ConnectionHandle.localAddr handle)
  let (serverDriver, serverEffects) ←
    match Driver.create loopbackServerEngineConfig fakeCrypto fakeHandshakeDefault
        (some clientAddr) with
    | .error error => throw (.userError s!"peer create failed: {reprStr error}")
    | .ok result => pure result
  let initialCounters ← sendPeerActions peerClient serverDriver {} serverEffects.actions
  let peerTask ← LeanIn.Task.MonadAsync.spawn
    (peerLoop peerClient clock serverDriver initialCounters true none)

  -- Step 1: await establishment and peer task, then read the client's local address.
  let _ ← mustCarrier "waitEstablished"
    (LeaninQuic.ConnectionHandle.waitEstablished handle)
  let _ ← LeanIn.Task.MonadAwait.await peerTask
  let reportedAddr ← liftIOE (LeaninQuic.ConnectionHandle.localAddr handle)

  -- Step 2: open a bidi stream and exchange "ok" as the valid control.
  let openRes ← captureCarrier (LeaninQuic.ConnectionHandle.openStream handle .bidi)
  match openRes with
  | .error error =>
      let _ ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown handle)
      let _ ← liftNet (LeanIn.Net.Udp.PinnedClient.close peerClient)
      let finalPending ← liftIOE (LeanIn.Runtime.HarnessClock.pending hc)
      let cases :=
        [ checkBool "loopback client local address is 127.0.0.1 with nonzero port"
            (addressIsLoopback reportedAddr),
          checkBool
            s!"loopback openStream control resolves .ok handle (observed {reprStr error})"
            false,
          checkEq "no harness timers remain after loopback shutdown"
            (0 : Nat) finalPending ]
      pure { name := "slice6-loopback-errors", cases := cases }
  | .ok s =>
      let writeOk ← captureCarrier
        (LeaninQuic.StreamHandle.write s (bytesOf "ok"))
      let flushOk ← captureCarrier (LeaninQuic.StreamHandle.flush s)
      let obsAfterWrites ← observe handle
      let resetRes ← captureCarrier
        (LeaninQuic.StreamHandle.reset s (2 ^ 62))
      let obsAfterReset ← observe handle
      let closedBeforeClose ← liftIOC (LeaninQuic.StreamHandle.closed s)
      let writeAfter ← captureCarrier
        (LeaninQuic.StreamHandle.write s (bytesOf "after"))
      let flushAfter ← captureCarrier (LeaninQuic.StreamHandle.flush s)
      let closeRes ← captureCarrier (LeaninQuic.StreamHandle.close s)
      let closedAfterClose ← liftIOC (LeaninQuic.StreamHandle.closed s)
      let writeClosed ← captureCarrier
        (LeaninQuic.StreamHandle.write s (bytesOf "x"))
      let flushClosed ← captureCarrier (LeaninQuic.StreamHandle.flush s)
      let finishClosed ← captureCarrier (LeaninQuic.StreamHandle.finish s)
      let resetClosed ← captureCarrier (LeaninQuic.StreamHandle.reset s 1)
      let stopClosed ← captureCarrier (LeaninQuic.StreamHandle.stopSending s 1)
      let readClosed ← captureCarrier (LeaninQuic.StreamHandle.read s 4)
      let shutdownRes ← captureCarrier
        (LeaninQuic.ConnectionHandle.shutdown handle)
      let openAfterShutdown ← captureCarrier
        (LeaninQuic.ConnectionHandle.openStream handle .bidi)
      let shutdownAgain ← captureCarrier
        (LeaninQuic.ConnectionHandle.shutdown handle)
      let waitClosedAfter ← captureCarrier
        (LeaninQuic.ConnectionHandle.waitClosed handle)
      let _ ← liftNet (LeanIn.Net.Udp.PinnedClient.close peerClient)
      let finalPending ← liftIOE (LeanIn.Runtime.HarnessClock.pending hc)

      let cases :=
        [ checkBool "loopback client local address is 127.0.0.1 with nonzero port"
            (addressIsLoopback reportedAddr),
          checkEq "loopback openStream control resolves .ok handle"
            (true : Bool) (match openRes with | .ok _ => true | .error _ => false),
          checkEq "loopback write control resolves .ok ()"
            (Except.ok () : Except CarrierError Unit) writeOk,
          checkEq "loopback flush control resolves .ok ()"
            (Except.ok () : Except CarrierError Unit) flushOk,
          checkEq "loopback reset out-of-range code refuses engine codec overflow"
            (Except.error (CarrierError.engine (.codec .overflow)) :
              Except CarrierError Unit) resetRes,
          checkEq "loopback observation after reset keeps status established"
            Quic.Connection.Engine.Status.established obsAfterReset.status,
          checkBool "loopback observation after reset keeps handshake complete"
            obsAfterReset.handshakeComplete,
          checkEq "loopback observation after reset equals pre-reset observation"
            obsAfterWrites obsAfterReset,
          checkEq "loopback stream remains open after refused reset"
            (false : Bool) closedBeforeClose,
          checkEq "loopback write control after refused reset resolves .ok ()"
            (Except.ok () : Except CarrierError Unit) writeAfter,
          checkEq "loopback flush control after refused reset resolves .ok ()"
            (Except.ok () : Except CarrierError Unit) flushAfter,
          checkEq "loopback local stream close resolves .ok ()"
            (Except.ok () : Except CarrierError Unit) closeRes,
          checkEq "loopback local stream close marks handle closed"
            (true : Bool) closedAfterClose,
          checkEq "loopback write on locally closed handle refuses handleClosed"
            (Except.error CarrierError.handleClosed : Except CarrierError Unit) writeClosed,
          checkEq "loopback flush on locally closed handle refuses handleClosed"
            (Except.error CarrierError.handleClosed : Except CarrierError Unit) flushClosed,
          checkEq "loopback finish on locally closed handle refuses handleClosed"
            (Except.error CarrierError.handleClosed : Except CarrierError Unit) finishClosed,
          checkEq "loopback reset on locally closed handle refuses handleClosed"
            (Except.error CarrierError.handleClosed : Except CarrierError Unit) resetClosed,
          checkEq "loopback stopSending on locally closed handle refuses handleClosed"
            (Except.error CarrierError.handleClosed : Except CarrierError Unit) stopClosed,
          checkEq "loopback read on locally closed handle refuses handleClosed"
            (Except.error CarrierError.handleClosed : Except CarrierError ReadResult) readClosed,
          checkEq "loopback shutdown resolves .ok ()"
            (Except.ok () : Except CarrierError Unit) shutdownRes,
          checkEq "loopback post-shutdown openStream refuses handleClosed"
            (some CarrierError.handleClosed) (carrierErrorOf openAfterShutdown),
          checkEq "loopback second shutdown refuses handleClosed"
            (Except.error CarrierError.handleClosed : Except CarrierError Unit) shutdownAgain,
          checkEq "loopback post-shutdown waitClosed refuses handleClosed"
            (Except.error CarrierError.handleClosed : Except CarrierError Unit) waitClosedAfter,
          checkBool "loopback valid control write/flush resolved .ok before reset"
            (writeOk == (Except.ok () : Except CarrierError Unit) &&
              flushOk == (Except.ok () : Except CarrierError Unit)),
          checkEq "no harness timers remain after loopback shutdown"
            (0 : Nat) finalPending ]
      pure { name := "slice6-loopback-errors", cases := cases }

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

/-- Run the Slice 6 error-behavior contract groups. -/
def slice6ContractGroups : IO (List CheckGroup) := do
  let engineRefusals ← runScenario "slice6-engine-refusals" engineRefusalsProgram
  let closedHandles ← runScenario "slice6-closed-handles" closedHandlesProgram
  let stoppedServer ← runScenario "slice6-stopped-server" stoppedServerProgram
  let startupErrors ← runScenario "slice6-startup-errors" startupErrorsProgram
  let datagramDrops ← runScenario "slice6-datagram-drops" datagramDropsProgram
  let isolation ← runScenario "slice6-connection-isolation" connectionIsolationProgram
  let clientSend ← runScenario "slice6-client-send-failure" clientSendFailureProgram
  let clientRecv ← runScenario "slice6-client-recv-failure" clientRecvFailureProgram
  let clientClose ← runScenario "slice6-client-close-failure" clientCloseFailureProgram
  let serverSend ← runScenario "slice6-server-send-failure" serverSendFailureProgram
  let serverRecv ← runScenario "slice6-server-recv-failure" serverRecvFailureProgram
  let registerRace ← runScenario "slice6-register-race" registerRaceProgram
  let noIdentity ← runScenario "slice6-no-identity" noIdentityProgram
  let loopbackErrors ← runScenario "slice6-loopback-errors" loopbackErrorsProgram
  pure [engineRefusals, closedHandles, stoppedServer, startupErrors, datagramDrops, isolation,
    clientSend, clientRecv, clientClose, serverSend, serverRecv, registerRace, noIdentity,
    loopbackErrors]

end Slice6Internal

/-- Slice 6 error-behavior contract groups for the LeanIn carrier package. -/
def slice6ContractGroups : IO (List CheckGroup) :=
  Slice6Internal.slice6ContractGroups

end LeaninQuicCheck
