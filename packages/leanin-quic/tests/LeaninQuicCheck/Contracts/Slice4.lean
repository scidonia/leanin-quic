import LeaninQuic
import LeaninQuicCheck.Check
import LeaninQuicCheck.Crypto
import LeaninQuicCheck.Handshake
import LeanIn
import LeanIn.Net.Udp

/-!
# Slice 4 stream lifecycle behavior contracts

Deterministic scenarios exercise the public `LeaninQuic` stream-handle lifecycle surface:
`finish` with buffered bytes and with an empty buffer, buffer retention across a refused
`finish` and retry after credit, `reset` and `stopSending` application error codes observed by
the peer and on later operations, typed refusals on closed or inapplicable stream directions,
and lifecycle isolation across streams and connections. They use a private in-memory
multi-endpoint bank with the package's deterministic fake crypto and handshake seams and an
explicit `LeanIn.Runtime.HarnessClock`. No socket, wall clock, sleep, or external system is
reached.
-/

namespace LeaninQuicCheck

namespace Slice4Internal

open LeaninQuic

private abbrev IOAsync := LeanIn.Task.EAsync IO.Error

private def bytesOf (text : String) : Quic.Bytes := text.toUTF8.toList

private def liftIOC {ε α : Type} (action : IO α) : LeanIn.Task.EAsync ε α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO action)

private def captureCarrier {α : Type} (action : LeanIn.Task.EAsync CarrierError α) :
    IOAsync (Except CarrierError α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def mustCarrier {α : Type} (label : String)
    (action : LeanIn.Task.EAsync CarrierError α) : IOAsync α := do
  match ← captureCarrier action with
  | .ok value => pure value
  | .error error => throw (.userError s!"{label} failed: {reprStr error}")

private def spawnCarrierTask {α : Type}
    (action : LeanIn.Task.EAsync CarrierError α) :
    IOAsync (LeanIn.Task.Task (Except IO.Error (Except CarrierError α))) :=
  LeanIn.Task.MonadAsync.spawn (captureCarrier action)

private def awaitCarrierTask {α : Type}
    (task : LeanIn.Task.Task (Except IO.Error (Except CarrierError α))) :
    IOAsync (Except CarrierError α) :=
  LeanIn.Task.MonadAwait.await task

private def outstandingCarrier {α : Type} (result : Except CarrierError α)
    (label : String) : IOAsync α :=
  match result with
  | .ok value => pure value
  | .error error => throw (.userError s!"{label} failed: {reprStr error}")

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
      initialMaxStreamDataUni := some (varintOfNat 4) }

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

private def isolationServerConfig (clock : LeanIn.Runtime.Clock) :
    ServerConfig FakeHandshakeSession :=
  { engineConfig :=
      { serverTemplate with
          localTransportParameters :=
            { fakeServerTransportParameters with
                initialMaxStreamsBidi := some (varintOfNat 8) } }
    crypto := fakeCrypto
    handshake := fakeHandshakeDefault
    clock := clock
    mintConnectionId := mintedCid
    bindAddr := serverAddr }

private def isolationClientConfig (clock : LeanIn.Runtime.Clock)
    (localAddr : Std.Net.SocketAddress) (serverCid : Quic.Bytes) :
    ClientConfig FakeHandshakeSession :=
  let handshakeConfig : FakeHandshakeConfig :=
    { defaultFakeHandshakeConfig with
        serverTransportParameters :=
          { fakeServerTransportParameters with
              initialSourceConnectionId := some serverCid
              initialMaxStreamsBidi := some (varintOfNat 8) } }
  { engineConfig := clientEngineConfig
    crypto := fakeCrypto
    handshake := fakeHandshake handshakeConfig
    clock := clock
    remoteAddr := serverAddr
    bindAddr := localAddr }

private def observe (handle : ConnectionHandle) : IOAsync ConnectionObservation :=
  liftIOC (LeaninQuic.ConnectionHandle.observation handle)

-- In-memory multi-endpoint fixture ---------------------------------------------------------

private inductive RecvOutcome where
  | pending
  | data (bytes : Nat)
  | cancelled
  | deadline
  deriving Repr, BEq

private structure RecvCall where
  id : Nat := 0
  maxSize : Nat := 0
  deadlineMs : Option Int := none
  stopPresent : Bool := false
  parked : Bool := false
  outcome : RecvOutcome := .pending
  deriving Repr, BEq

private structure EndpointState where
  sendLog : List (List UInt8 × Std.Net.SocketAddress) := []
  sentBytes : Nat := 0
  sendCalls : Nat := 0
  incoming : List (List UInt8 × Std.Net.SocketAddress) := []
  deliveries : List (Std.Net.SocketAddress × List UInt8) := []
  deliveredBytes : Nat := 0
  recvWaiter : Option (Nat × LeanIn.Task.Join
    (Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom)) := none
  nextRecvId : Nat := 0
  calls : List RecvCall := []
  dataDelivered : Nat := 0
  parked : Bool := false
  closeCount : Nat := 0
  notifyWaiters : List (LeanIn.Task.Join Unit) := []

private structure Bank where
  state : Std.Mutex (List (Std.Net.SocketAddress × EndpointState))

private structure EndpointSnapshot where
  sendLog : List (List UInt8 × Std.Net.SocketAddress)
  sentBytes : Nat
  sendCalls : Nat
  deliveries : List (Std.Net.SocketAddress × List UInt8)
  deliveredBytes : Nat
  closeCount : Nat
  calls : List RecvCall
  dataDelivered : Nat
  parked : Bool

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
        pure ({ sendLog := [], sentBytes := 0, sendCalls := 0, deliveries := [],
                deliveredBytes := 0, closeCount := 0, calls := [],
                dataDelivered := 0, parked := false } : EndpointSnapshot)
    | some state =>
        pure ({ sendLog := state.sendLog
                sentBytes := state.sentBytes
                sendCalls := state.sendCalls
                deliveries := state.deliveries
                deliveredBytes := state.deliveredBytes
                closeCount := state.closeCount
                calls := state.calls
                dataDelivered := state.dataDelivered
                parked := state.parked } : EndpointSnapshot)

private def markCallOutcome (id : Nat) (outcome : RecvOutcome)
    (calls : List RecvCall) : List RecvCall :=
  calls.map fun call =>
    if call.id == id && call.outcome == .pending then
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
        let targetState0 : EndpointState :=
          { targetState with
              deliveries := targetState.deliveries ++ [(source, bytes)]
              deliveredBytes := targetState.deliveredBytes + bytes.length
              dataDelivered := targetState.dataDelivered + 1 }
        match targetState0.recvWaiter with
        | some (_, reply) =>
            let updated : EndpointState :=
              { targetState0 with
                  recvWaiter := none
                  parked := false }
            set (updateEndpoint target (fun _ => updated) entries1)
            let accepted ← LeanIn.Task.Join.resolveFirst? reply push
              (.ok (makeRecvFrom bytes source))
            if !accepted then
              let entries3 ← get
              set (updateEndpoint target (fun st =>
                { st with
                    incoming := st.incoming ++ [(bytes, source)]
                    parked := false }) entries3)
        | none =>
            let updated : EndpointState :=
              { targetState0 with incoming := targetState0.incoming ++ [(bytes, source)] }
            set (updateEndpoint target (fun _ => updated) entries1))

private def Bank.sendTo (bank : Bank) (source : Std.Net.SocketAddress)
    (payload : ByteArray) (target : Std.Net.SocketAddress) :
    LeanIn.Task.EAsync LeanIn.Net.Error Unit :=
  Bank.deliverInternal bank target source payload.toList true

private def Bank.closeEndpoint (bank : Bank) (addr : Std.Net.SocketAddress) :
    LeanIn.Task.EAsync LeanIn.Net.Error Unit := do
  liftIOC (bank.state.atomically do
    let entries ← get
    set (updateEndpoint addr
      (fun st => { st with closeCount := st.closeCount + 1 }) entries)
    pure ())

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
  let deadlineMs := controls.deadline.map (fun d => d.toInt)
  let setup : RecvSetup ← liftIOC (bank.state.atomically do
    let entries ← get
    match getEndpoint addr entries with
    | none => pure .missing
    | some state =>
        let callId := state.nextRecvId
        match state.incoming with
        | (bytes, source) :: rest =>
            let call : RecvCall :=
              { id := callId
                maxSize := controls.maxSize
                deadlineMs := deadlineMs
                stopPresent := controls.stop.isSome
                parked := false
                outcome := .data bytes.length }
            set (updateEndpoint addr (fun st =>
              { st with
                  incoming := rest
                  nextRecvId := st.nextRecvId + 1
                  calls := st.calls ++ [call]
                  parked := false }) entries)
            pure (.immediate (makeRecvFrom bytes source))
        | [] =>
            let call : RecvCall :=
              { id := callId
                maxSize := controls.maxSize
                deadlineMs := deadlineMs
                stopPresent := controls.stop.isSome
                parked := true
                outcome := .pending }
            let waiters := state.notifyWaiters
            set (updateEndpoint addr (fun st =>
              { st with
                  nextRecvId := st.nextRecvId + 1
                  calls := st.calls ++ [call]
                  recvWaiter := some (callId, reply)
                  parked := true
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
        set (updateEndpoint addr (fun st =>
          let outcome : RecvOutcome :=
            match result with
            | .ok rf => .data rf.payload.size
            | .error .cancelled => .cancelled
            | .error .deadline => .deadline
            | .error _ => .cancelled
          let st1 :=
            match st.recvWaiter with
            | some (wid, _) =>
                if wid == callId then
                  { st with recvWaiter := none, parked := false }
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

private partial def Bank.awaitParked (bank : Bank) (addr : Std.Net.SocketAddress) :
    IOAsync Unit := do
  let wake ← liftIOC (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let ready ← liftIOC (bank.state.atomically do
    let entries ← get
    match getEndpoint addr entries with
    | none => pure true
    | some state =>
        if state.parked then pure true
        else
          set (updateEndpoint addr (fun st =>
            { st with notifyWaiters := st.notifyWaiters ++ [wake] }) entries)
          pure false)
  if ready then pure ()
  else do
    let _ ← awaitUnitJoin (ε := IO.Error) wake
    Bank.awaitParked bank addr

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
  let wake ← liftIOC (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let ready ← liftIOC (bank.state.atomically do
    let entries ← get
    let anyUnparked := addrs.any fun addr =>
      match getEndpoint addr entries with
      | none => false
      | some state => !state.parked
    if !anyUnparked then pure true
    else
      let entries' := addrs.foldl (fun es addr =>
        match getEndpoint addr es with
        | none => es
        | some state =>
            if state.parked then es
            else
              updateEndpoint addr (fun st =>
                { st with notifyWaiters := st.notifyWaiters ++ [wake] }) es) entries
      set entries'
      pure false)
  if ready then pure ()
  else do
    let _ ← awaitUnitJoin (ε := IO.Error) wake
    Bank.awaitAllParked bank addrs

private def startPair (bank : Bank)
    (serverCfg : ServerConfig FakeHandshakeSession)
    (clientCfg : ClientConfig FakeHandshakeSession) :
    IOAsync (ConnectionHandle × ConnectionHandle × ServerHandle) := do
  let server ← mustCarrier "server start"
    (LeaninQuic.Server.startWithEndpoint serverCfg
      (Bank.endpoint bank serverAddr))
  Bank.awaitParked bank serverAddr
  let acceptTask ← spawnCarrierTask (LeaninQuic.ServerHandle.acceptConnection server)
  let client ← mustCarrier "client start"
    (LeaninQuic.Client.startWithEndpoint clientCfg
      (Bank.endpoint bank clientCfg.bindAddr))
  let connServer ← outstandingCarrier (← awaitCarrierTask acceptTask) "accept connection"
  let _ ← mustCarrier "server connection established"
    (LeaninQuic.ConnectionHandle.waitEstablished connServer)
  let _ ← mustCarrier "client established"
    (LeaninQuic.ConnectionHandle.waitEstablished client)
  Bank.awaitAllParked bank [serverAddr, clientCfg.bindAddr]
  pure (client, connServer, server)

-- Scenario: finish with buffered bytes and empty FIN in both directions --------------------

private def finishDeliveryProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, connServer, server) ← startPair bank
    (serverConfig clock) (clientConfig clock clientAddrA (mintedCid 0))

  -- Step 1: client buffers "hello" (no send), then finishes with bytes and FIN.
  let c0 ← mustCarrier "open c0"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let kindC0 := LeaninQuic.StreamHandle.kind c0
  let closedC0 ← liftIOC (LeaninQuic.StreamHandle.closed c0)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let preWriteSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let preWriteObs ← observe client
  let _ ← mustCarrier "write hello"
    (LeaninQuic.StreamHandle.write c0 (bytesOf "hello"))
  let postWriteSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let postWriteObs ← observe client
  let preFinishServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finishHello ← captureCarrier (LeaninQuic.StreamHandle.finish c0)
  let postFinishSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  Bank.awaitIdle bank serverAddr (preFinishServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let s0 ← mustCarrier "accept s0"
    (LeaninQuic.ConnectionHandle.acceptStream connServer)
  let idS0 := (LeaninQuic.StreamHandle.streamId s0).value
  let idC0 := (LeaninQuic.StreamHandle.streamId c0).value
  let serverHello ← mustCarrier "server read hello"
    (LeaninQuic.StreamHandle.read s0 5)
  let serverAfterFin ← mustCarrier "server read after FIN"
    (LeaninQuic.StreamHandle.read s0 4)

  -- Step 2: server replies "bye" with FIN; client reads it.
  let _ ← mustCarrier "server write bye"
    (LeaninQuic.StreamHandle.write s0 (bytesOf "bye"))
  let preByeClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let finishBye ← captureCarrier (LeaninQuic.StreamHandle.finish s0)
  Bank.awaitIdle bank clientAddrA (preByeClient.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let clientBye ← mustCarrier "client read bye"
    (LeaninQuic.StreamHandle.read c0 8)

  -- Step 3: client empty finish, server observes empty FIN, second finish is refused.
  let c4 ← mustCarrier "open c4"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let preEmptyServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finishEmptyC4 ← captureCarrier (LeaninQuic.StreamHandle.finish c4)
  Bank.awaitIdle bank serverAddr (preEmptyServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let s4 ← mustCarrier "accept s4"
    (LeaninQuic.ConnectionHandle.acceptStream connServer)
  let serverEmptyFin ← mustCarrier "server read empty FIN"
    (LeaninQuic.StreamHandle.read s4 4)
  let finishAgainC4 ← captureCarrier (LeaninQuic.StreamHandle.finish c4)

  -- Step 4: server-opened bidi streams with buffered FIN and empty FIN.
  let sBidi ← mustCarrier "server open sBidi"
    (LeaninQuic.ConnectionHandle.openStream connServer .bidi)
  let _ ← mustCarrier "server write back"
    (LeaninQuic.StreamHandle.write sBidi (bytesOf "back"))
  let preBackClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let serverFinishData ← captureCarrier (LeaninQuic.StreamHandle.finish sBidi)
  Bank.awaitIdle bank clientAddrA (preBackClient.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let cBack ← mustCarrier "client accept cBack"
    (LeaninQuic.ConnectionHandle.acceptStream client)
  let clientBack ← mustCarrier "client read back"
    (LeaninQuic.StreamHandle.read cBack 8)

  let sEmpty ← mustCarrier "server open sEmpty"
    (LeaninQuic.ConnectionHandle.openStream connServer .bidi)
  let preEmptyClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let serverEmptyFinish ← captureCarrier (LeaninQuic.StreamHandle.finish sEmpty)
  Bank.awaitIdle bank clientAddrA (preEmptyClient.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let cEmpty ← mustCarrier "client accept cEmpty"
    (LeaninQuic.ConnectionHandle.acceptStream client)
  let clientEmptyFin ← mustCarrier "client read server empty FIN"
    (LeaninQuic.StreamHandle.read cEmpty 4)

  -- Step 5: unidirectional empty finish after flushed data; receive-only finish refusal.
  let cUni ← mustCarrier "client open cUni"
    (LeaninQuic.ConnectionHandle.openStream client .uni)
  let _ ← mustCarrier "client write uni"
    (LeaninQuic.StreamHandle.write cUni (bytesOf "u"))
  let preUniServer ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "client flush uni"
    (LeaninQuic.StreamHandle.flush cUni)
  Bank.awaitIdle bank serverAddr (preUniServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let sUni ← mustCarrier "server accept sUni"
    (LeaninQuic.ConnectionHandle.acceptStream connServer)
  let serverUniRead ← mustCarrier "server read uni data"
    (LeaninQuic.StreamHandle.read sUni 4)
  let preUniFinServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finishUni ← captureCarrier (LeaninQuic.StreamHandle.finish cUni)
  Bank.awaitIdle bank serverAddr (preUniFinServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let serverUniFin ← mustCarrier "server read uni FIN"
    (LeaninQuic.StreamHandle.read sUni 4)

  let sUniLocal ← mustCarrier "server open sUniLocal"
    (LeaninQuic.ConnectionHandle.openStream connServer .uni)
  let _ ← mustCarrier "server write down"
    (LeaninQuic.StreamHandle.write sUniLocal (bytesOf "down"))
  let preDownClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let _ ← mustCarrier "server flush down"
    (LeaninQuic.StreamHandle.flush sUniLocal)
  Bank.awaitIdle bank clientAddrA (preDownClient.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let cUniLocal ← mustCarrier "client accept cUniLocal"
    (LeaninQuic.ConnectionHandle.acceptStream client)
  let _ ← mustCarrier "client read down"
    (LeaninQuic.StreamHandle.read cUniLocal 4)
  let receiveOnlyFinish ← captureCarrier (LeaninQuic.StreamHandle.finish cUniLocal)

  -- Step 6: local close, then closed-handle finish refusal with snapshot pair.
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let closeC0 ← captureCarrier (LeaninQuic.StreamHandle.close c0)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let preClosedSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let preClosedObs ← observe client
  let closedFinish ← captureCarrier (LeaninQuic.StreamHandle.finish c0)
  let postClosedSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let postClosedObs ← observe client

  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let shutClient ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases : List CheckCase :=
    [ checkEq "client bidi handle c0 kind is bidi" Quic.StreamType.bidi kindC0,
      checkEq "client bidi handle c0 starts open" false closedC0,
      checkEq "server accepted s0 stream id equals c0 stream id" idS0 idC0,
      checkEq "buffered write leaves client observation bytesSent unchanged"
        preWriteObs.bytesSent postWriteObs.bytesSent,
      checkEq "buffered write sends no datagram"
        preWriteSnap.sendLog.length postWriteSnap.sendLog.length,
      checkEq "finish with buffered bytes resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finishHello,
      checkBool "finish with buffered bytes emits datagrams"
        (postFinishSnap.sendLog.length > preWriteSnap.sendLog.length),
      checkEq "server reads hello with FIN"
        (ReadResult.data (bytesOf "hello") true) serverHello,
      checkEq "server read after FIN is empty without another FIN"
        (ReadResult.data [] false) serverAfterFin,
      checkEq "server finish with buffered bytes resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finishBye,
      checkEq "client reads bye with FIN"
        (ReadResult.data (bytesOf "bye") true) clientBye,
      checkEq "client empty finish resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finishEmptyC4,
      checkEq "server reads empty FIN"
        (ReadResult.data [] true) serverEmptyFin,
      checkEq "second finish after FIN refuses engine invalidTransition"
        (Except.error (CarrierError.engine (.stream .invalidTransition)) :
          Except CarrierError Unit) finishAgainC4,
      checkEq "server finish with buffered data resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) serverFinishData,
      checkEq "client reads back with FIN"
        (ReadResult.data (bytesOf "back") true) clientBack,
      checkEq "server empty finish resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) serverEmptyFinish,
      checkEq "client reads server empty FIN"
        (ReadResult.data [] true) clientEmptyFin,
      checkEq "server reads uni data without FIN"
        (ReadResult.data (bytesOf "u") false) serverUniRead,
      checkEq "client uni empty finish resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finishUni,
      checkEq "server reads uni FIN"
        (ReadResult.data [] true) serverUniFin,
      checkEq "finish on receive-only stream refuses engine invalidTransition"
        (Except.error (CarrierError.engine (.stream .invalidTransition)) :
          Except CarrierError Unit) receiveOnlyFinish,
      checkEq "client close c0 resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeC0,
      checkEq "finish on closed handle refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) closedFinish,
      checkEq "closed-handle finish sends no datagram"
        preClosedSnap.sendLog.length postClosedSnap.sendLog.length,
      checkEq "closed-handle finish leaves client observation unchanged"
        preClosedObs postClosedObs,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutClient,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "client endpoint closed exactly once" (1 : Nat) finalClient.closeCount,
      checkEq "server endpoint closed exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "slice4-finish-delivery", cases := cases }

-- Scenario: refused finish retains the buffer and a retry delivers it with FIN --------------

private def finishBufferRetentionProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, connServer, server) ← startPair bank
    (lowServerConfig clock) (lowClientConfig clock clientAddrA (mintedCid 0))

  -- Step 1: send the four-byte credit, buffer four more, and observe refused finish.
  let s ← mustCarrier "open s"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write first chunk"
    (LeaninQuic.StreamHandle.write s (bytesOf "abcd"))
  let preFirstFlushServer ← liftIOC (Bank.snapshot bank serverAddr)
  let flush1 ← captureCarrier (LeaninQuic.StreamHandle.flush s)
  Bank.awaitIdle bank serverAddr (preFirstFlushServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  let _ ← mustCarrier "write second chunk locally"
    (LeaninQuic.StreamHandle.write s (bytesOf "efgh"))
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let preFinishSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let preFinishObs ← observe client
  let finish1 ← captureCarrier (LeaninQuic.StreamHandle.finish s)
  let postFinishSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let postFinishObs ← observe client

  -- Step 2: server reads the first chunk (credit update arrives), then retry finish.
  let sSrv ← mustCarrier "accept sSrv"
    (LeaninQuic.ConnectionHandle.acceptStream connServer)
  let preCreditClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let serverRead1 ← mustCarrier "server read first chunk"
    (LeaninQuic.StreamHandle.read sSrv 4)
  Bank.awaitIdle bank clientAddrA (preCreditClient.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  let preRetryClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let preRetryServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finish2 ← captureCarrier (LeaninQuic.StreamHandle.finish s)
  let postRetryClient ← liftIOC (Bank.snapshot bank clientAddrA)
  Bank.awaitIdle bank serverAddr (preRetryServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let serverRead2 ← mustCarrier "server read retried chunk"
    (LeaninQuic.StreamHandle.read sSrv 4)
  let serverRead0 ← mustCarrier "server zero-byte read after FIN"
    (LeaninQuic.StreamHandle.read sSrv 0)

  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let shutClient ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases : List CheckCase :=
    [ checkEq "first flush resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) flush1,
      checkEq "first finish refuses engine flowControlExceeded"
        (Except.error (CarrierError.engine (.stream .flowControlExceeded)) :
          Except CarrierError Unit) finish1,
      checkEq "refused finish sends no datagram"
        preFinishSnap.sendLog.length postFinishSnap.sendLog.length,
      checkEq "refused finish leaves client observation unchanged"
        preFinishObs postFinishObs,
      checkEq "server reads accepted first chunk without FIN"
        (ReadResult.data (bytesOf "abcd") false) serverRead1,
      checkEq "retried finish resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finish2,
      checkBool "retried finish grows client send log"
        (postRetryClient.sendLog.length > preRetryClient.sendLog.length),
      checkEq "server reads retained bytes with FIN on retry"
        (ReadResult.data (bytesOf "efgh") true) serverRead2,
      checkEq "server zero-byte read after FIN returns empty without FIN"
        (ReadResult.data [] false) serverRead0,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutClient,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "client endpoint closed exactly once" (1 : Nat) finalClient.closeCount,
      checkEq "server endpoint closed exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "slice4-finish-buffer-retention", cases := cases }

-- Scenario: reset application error code and typed later refusals --------------------------

private def resetCodeProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, connServer, server) ← startPair bank
    (serverConfig clock) (clientConfig clock clientAddrA (mintedCid 0))

  -- Step 1: reset discards buffered bytes and reaches the peer with code 7.
  let s ← mustCarrier "open s"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "buffer discard bytes"
    (LeaninQuic.StreamHandle.write s (bytesOf "discard"))
  let preResetServer ← liftIOC (Bank.snapshot bank serverAddr)
  let reset1 ← captureCarrier (LeaninQuic.StreamHandle.reset s 7)
  Bank.awaitIdle bank serverAddr (preResetServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let sSrv ← mustCarrier "accept sSrv"
    (LeaninQuic.ConnectionHandle.acceptStream connServer)
  let peerRead1 ← mustCarrier "peer read reset code"
    (LeaninQuic.StreamHandle.read sSrv 8)
  let peerReadAgain ← mustCarrier "peer read reset code again"
    (LeaninQuic.StreamHandle.read sSrv 8)
  let peerWrite ← captureCarrier
    (LeaninQuic.StreamHandle.write sSrv (bytesOf "x"))
  let peerFlush ← captureCarrier (LeaninQuic.StreamHandle.flush sSrv)
  let peerFinish ← captureCarrier (LeaninQuic.StreamHandle.finish sSrv)
  let peerReset ← captureCarrier (LeaninQuic.StreamHandle.reset sSrv 9)
  let peerStop ← captureCarrier (LeaninQuic.StreamHandle.stopSending sSrv 9)

  -- Step 2: repeat and post-reset local operations preserve the engine refusal.
  let resetAgain ← captureCarrier (LeaninQuic.StreamHandle.reset s 7)
  let finishAfterReset ← captureCarrier (LeaninQuic.StreamHandle.finish s)
  let _ ← mustCarrier "write late after local reset"
    (LeaninQuic.StreamHandle.write s (bytesOf "late"))
  let flushAfterReset ← captureCarrier (LeaninQuic.StreamHandle.flush s)

  -- Step 3: server-initiated reset reaches the client with code 19.
  let s3 ← mustCarrier "server open s3"
    (LeaninQuic.ConnectionHandle.openStream connServer .bidi)
  let _ ← mustCarrier "server write srv"
    (LeaninQuic.StreamHandle.write s3 (bytesOf "srv"))
  let preS3Client ← liftIOC (Bank.snapshot bank clientAddrA)
  let _ ← mustCarrier "server flush srv"
    (LeaninQuic.StreamHandle.flush s3)
  Bank.awaitIdle bank clientAddrA (preS3Client.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let c3 ← mustCarrier "client accept c3"
    (LeaninQuic.ConnectionHandle.acceptStream client)
  let readC3Data ← mustCarrier "client read s3 data"
    (LeaninQuic.StreamHandle.read c3 4)
  let preReset3Client ← liftIOC (Bank.snapshot bank clientAddrA)
  let resetS3 ← captureCarrier (LeaninQuic.StreamHandle.reset s3 19)
  Bank.awaitIdle bank clientAddrA (preReset3Client.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let readC3Reset ← mustCarrier "client read reset 19"
    (LeaninQuic.StreamHandle.read c3 4)

  -- Step 4: out-of-range reset is refused without sending and retains the buffer.
  let keep ← mustCarrier "open keep"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write keep locally"
    (LeaninQuic.StreamHandle.write keep (bytesOf "keep"))
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let preInvalidSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let preInvalidObs ← observe client
  let resetKeep ← captureCarrier (LeaninQuic.StreamHandle.reset keep (2 ^ 62))
  let postInvalidSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let postInvalidObs ← observe client
  let preKeepServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finishKeep ← captureCarrier (LeaninQuic.StreamHandle.finish keep)
  Bank.awaitIdle bank serverAddr (preKeepServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let keepSrv ← mustCarrier "server accept keepSrv"
    (LeaninQuic.ConnectionHandle.acceptStream connServer)
  let readKeepSrv ← mustCarrier "server read keep with FIN"
    (LeaninQuic.StreamHandle.read keepSrv 8)
  let readKeepSrv0 ← mustCarrier "server zero-byte read keep"
    (LeaninQuic.StreamHandle.read keepSrv 0)

  -- Step 5: reset on a receive-only stream is an engine refusal.
  let sUniResp ← mustCarrier "server open sUniResp"
    (LeaninQuic.ConnectionHandle.openStream connServer .uni)
  let _ ← mustCarrier "server write d"
    (LeaninQuic.StreamHandle.write sUniResp (bytesOf "d"))
  let preUniRespClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let _ ← mustCarrier "server flush d"
    (LeaninQuic.StreamHandle.flush sUniResp)
  Bank.awaitIdle bank clientAddrA (preUniRespClient.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let cUniResp ← mustCarrier "client accept cUniResp"
    (LeaninQuic.ConnectionHandle.acceptStream client)
  let _ ← mustCarrier "client read d"
    (LeaninQuic.StreamHandle.read cUniResp 4)
  let receiveOnlyReset ← captureCarrier (LeaninQuic.StreamHandle.reset cUniResp 4)

  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let shutClient ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases : List CheckCase :=
    [ checkEq "reset s 7 resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) reset1,
      checkEq "peer read observes reset code 7"
        (ReadResult.reset 7) peerRead1,
      checkEq "peer read again observes reset code 7"
        (ReadResult.reset 7) peerReadAgain,
      checkEq "peer write after reset refuses streamReset 7"
        (Except.error (CarrierError.streamReset 7) : Except CarrierError Unit) peerWrite,
      checkEq "peer flush after reset refuses streamReset 7"
        (Except.error (CarrierError.streamReset 7) : Except CarrierError Unit) peerFlush,
      checkEq "peer finish after reset refuses streamReset 7"
        (Except.error (CarrierError.streamReset 7) : Except CarrierError Unit) peerFinish,
      checkEq "peer reset after reset refuses streamReset 7"
        (Except.error (CarrierError.streamReset 7) : Except CarrierError Unit) peerReset,
      checkEq "peer stopSending after reset refuses streamReset 7"
        (Except.error (CarrierError.streamReset 7) : Except CarrierError Unit) peerStop,
      checkEq "second local reset refuses engine invalidTransition"
        (Except.error (CarrierError.engine (.stream .invalidTransition)) :
          Except CarrierError Unit) resetAgain,
      checkEq "finish after local reset refuses engine invalidTransition"
        (Except.error (CarrierError.engine (.stream .invalidTransition)) :
          Except CarrierError Unit) finishAfterReset,
      checkEq "flush after local reset refuses engine invalidTransition"
        (Except.error (CarrierError.engine (.stream .invalidTransition)) :
          Except CarrierError Unit) flushAfterReset,
      checkEq "server reset s3 19 resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) resetS3,
      checkEq "client reads server data before reset"
        (ReadResult.data (bytesOf "srv") false) readC3Data,
      checkEq "client reads reset code 19 on server-opened stream"
        (ReadResult.reset 19) readC3Reset,
      checkEq "reset keep with out-of-range code refuses engine codec overflow"
        (Except.error (CarrierError.engine (.codec .overflow)) : Except CarrierError Unit)
        resetKeep,
      checkEq "refused reset keep sends no datagram"
        preInvalidSnap.sendLog.length postInvalidSnap.sendLog.length,
      checkEq "refused reset keep leaves client observation unchanged"
        preInvalidObs postInvalidObs,
      checkEq "finish keep after refused reset resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finishKeep,
      checkEq "server reads retained keep bytes with FIN"
        (ReadResult.data (bytesOf "keep") true) readKeepSrv,
      checkEq "server zero-byte read after keep FIN returns empty without FIN"
        (ReadResult.data [] false) readKeepSrv0,
      checkEq "reset on receive-only stream refuses engine invalidTransition"
        (Except.error (CarrierError.engine (.stream .invalidTransition)) :
          Except CarrierError Unit) receiveOnlyReset,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutClient,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "client endpoint closed exactly once" (1 : Nat) finalClient.closeCount,
      checkEq "server endpoint closed exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "slice4-reset-code", cases := cases }

-- Scenario: stop-sending application error code and typed later refusals -------------------

private def stopSendingCodeProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, connServer, server) ← startPair bank
    (serverConfig clock) (clientConfig clock clientAddrA (mintedCid 0))

  -- Step 1: exchange data, then park a client read before the peer stop-sending.
  let s ← mustCarrier "open s"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write data"
    (LeaninQuic.StreamHandle.write s (bytesOf "data"))
  let preDataServer ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "flush data"
    (LeaninQuic.StreamHandle.flush s)
  Bank.awaitIdle bank serverAddr (preDataServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let sSrv ← mustCarrier "accept sSrv"
    (LeaninQuic.ConnectionHandle.acceptStream connServer)
  let serverData ← mustCarrier "server read data"
    (LeaninQuic.StreamHandle.read sSrv 4)
  let pendingReadTask ← spawnCarrierTask
    (LeaninQuic.StreamHandle.read s 4)

  -- Step 2: server stopSending 42; both sides observe the code and later operations refuse.
  let stopResult ← captureCarrier
    (LeaninQuic.StreamHandle.stopSending sSrv 42)
  let serverAfterStop ← mustCarrier "server read after stopSending"
    (LeaninQuic.StreamHandle.read sSrv 4)
  let pendingReadExcept ← awaitCarrierTask pendingReadTask
  let readAfterStop ← mustCarrier "client read after stopSending"
    (LeaninQuic.StreamHandle.read s 4)
  let writeAfterStop ← captureCarrier
    (LeaninQuic.StreamHandle.write s (bytesOf "x"))
  let flushAfterStop ← captureCarrier (LeaninQuic.StreamHandle.flush s)
  let finishAfterStop ← captureCarrier (LeaninQuic.StreamHandle.finish s)
  let resetAfterStop ← captureCarrier (LeaninQuic.StreamHandle.reset s 5)
  let stopAfterStop ← captureCarrier
    (LeaninQuic.StreamHandle.stopSending s 5)
  let serverWriteAfterReset ← captureCarrier
    (LeaninQuic.StreamHandle.write sSrv (bytesOf "y"))

  -- Step 3: stopSending on a send-only stream is an engine refusal.
  let cUni ← mustCarrier "client open cUni"
    (LeaninQuic.ConnectionHandle.openStream client .uni)
  let _ ← mustCarrier "client write u"
    (LeaninQuic.StreamHandle.write cUni (bytesOf "u"))
  let preUniServer ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "client flush u"
    (LeaninQuic.StreamHandle.flush cUni)
  Bank.awaitIdle bank serverAddr (preUniServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let sUni ← mustCarrier "server accept sUni"
    (LeaninQuic.ConnectionHandle.acceptStream connServer)
  let _ ← mustCarrier "server read u"
    (LeaninQuic.StreamHandle.read sUni 4)
  let stopSendOnly ← captureCarrier
    (LeaninQuic.StreamHandle.stopSending cUni 9)

  -- Step 4: out-of-range stopSending is refused without sending and retains the buffer.
  let keep ← mustCarrier "open keep"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write kept locally"
    (LeaninQuic.StreamHandle.write keep (bytesOf "kept"))
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let preInvalidSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let preInvalidObs ← observe client
  let stopKeep ← captureCarrier
    (LeaninQuic.StreamHandle.stopSending keep (2 ^ 62))
  let postInvalidSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let postInvalidObs ← observe client
  let preKeepServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finishKeep ← captureCarrier (LeaninQuic.StreamHandle.finish keep)
  Bank.awaitIdle bank serverAddr (preKeepServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let keepSrv ← mustCarrier "server accept keepSrv"
    (LeaninQuic.ConnectionHandle.acceptStream connServer)
  let readKeepSrv ← mustCarrier "server read kept with FIN"
    (LeaninQuic.StreamHandle.read keepSrv 8)
  let readKeepSrv0 ← mustCarrier "server zero-byte read keep"
    (LeaninQuic.StreamHandle.read keepSrv 0)

  -- Step 5: client stopSending on a server-opened bidi stream with code 17.
  let sBS ← mustCarrier "server open sBS"
    (LeaninQuic.ConnectionHandle.openStream connServer .bidi)
  let _ ← mustCarrier "server write srv"
    (LeaninQuic.StreamHandle.write sBS (bytesOf "srv"))
  let preBSClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let _ ← mustCarrier "server flush srv"
    (LeaninQuic.StreamHandle.flush sBS)
  Bank.awaitIdle bank clientAddrA (preBSClient.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let cBS ← mustCarrier "client accept cBS"
    (LeaninQuic.ConnectionHandle.acceptStream client)
  let readCBSData ← mustCarrier "client read srv"
    (LeaninQuic.StreamHandle.read cBS 4)
  let stopCBS ← captureCarrier
    (LeaninQuic.StreamHandle.stopSending cBS 17)
  let readCBSReset ← mustCarrier "client read after stopSending cBS"
    (LeaninQuic.StreamHandle.read cBS 4)
  let writeCBSAfter ← captureCarrier
    (LeaninQuic.StreamHandle.write cBS (bytesOf "z"))
  let readSBStopped ← mustCarrier "server read stopped sBS"
    (LeaninQuic.StreamHandle.read sBS 4)

  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let shutClient ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases : List CheckCase :=
    [ checkEq "server reads initial data without FIN"
        (ReadResult.data (bytesOf "data") false) serverData,
      checkEq "stopSending 42 resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) stopResult,
      checkEq "stopSending caller reads reset code 42"
        (ReadResult.reset 42) serverAfterStop,
      checkEq "client pending read resolves stopped 42"
        (Except.ok (ReadResult.stopped 42) : Except CarrierError ReadResult)
        pendingReadExcept,
      checkEq "later client read returns stopped 42"
        (ReadResult.stopped 42) readAfterStop,
      checkEq "write after peer stopSending refuses streamStopped 42"
        (Except.error (CarrierError.streamStopped 42) : Except CarrierError Unit)
        writeAfterStop,
      checkEq "flush after peer stopSending refuses streamStopped 42"
        (Except.error (CarrierError.streamStopped 42) : Except CarrierError Unit)
        flushAfterStop,
      checkEq "finish after peer stopSending refuses streamStopped 42"
        (Except.error (CarrierError.streamStopped 42) : Except CarrierError Unit)
        finishAfterStop,
      checkEq "reset after peer stopSending refuses streamStopped 42"
        (Except.error (CarrierError.streamStopped 42) : Except CarrierError Unit)
        resetAfterStop,
      checkEq "stopSending after peer stopSending refuses streamStopped 42"
        (Except.error (CarrierError.streamStopped 42) : Except CarrierError Unit)
        stopAfterStop,
      checkEq "stopSending caller write after peer reset refuses streamReset 42"
        (Except.error (CarrierError.streamReset 42) : Except CarrierError Unit)
        serverWriteAfterReset,
      checkEq "stopSending on send-only stream refuses engine invalidTransition"
        (Except.error (CarrierError.engine (.stream .invalidTransition)) :
          Except CarrierError Unit) stopSendOnly,
      checkEq "stopSending keep with out-of-range code refuses engine codec overflow"
        (Except.error (CarrierError.engine (.codec .overflow)) : Except CarrierError Unit)
        stopKeep,
      checkEq "refused stopSending keep sends no datagram"
        preInvalidSnap.sendLog.length postInvalidSnap.sendLog.length,
      checkEq "refused stopSending keep leaves client observation unchanged"
        preInvalidObs postInvalidObs,
      checkEq "finish keep after refused stopSending resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finishKeep,
      checkEq "server reads retained kept bytes with FIN"
        (ReadResult.data (bytesOf "kept") true) readKeepSrv,
      checkEq "server zero-byte read after keep FIN returns empty without FIN"
        (ReadResult.data [] false) readKeepSrv0,
      checkEq "client reads server data before stopSending"
        (ReadResult.data (bytesOf "srv") false) readCBSData,
      checkEq "client stopSending cBS 17 resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) stopCBS,
      checkEq "stopSending caller reads reset code 17"
        (ReadResult.reset 17) readCBSReset,
      checkEq "stopSending caller write after reset refuses streamReset 17"
        (Except.error (CarrierError.streamReset 17) : Except CarrierError Unit)
        writeCBSAfter,
      checkEq "peer reads stopped code 17"
        (ReadResult.stopped 17) readSBStopped,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutClient,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "client endpoint closed exactly once" (1 : Nat) finalClient.closeCount,
      checkEq "server endpoint closed exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "slice4-stop-sending-code", cases := cases }

-- Scenario: typed lifecycle refusals on closed and inapplicable streams --------------------

private def lifecycleRefusalsProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, connServer, server) ← startPair bank
    (serverConfig clock) (clientConfig clock clientAddrA (mintedCid 0))

  -- Step 1: active stream exchange, then closed-handle lifecycle refusals.
  let s ← mustCarrier "open s"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write seed"
    (LeaninQuic.StreamHandle.write s (bytesOf "seed"))
  let preSeedServer ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "flush seed"
    (LeaninQuic.StreamHandle.flush s)
  Bank.awaitIdle bank serverAddr (preSeedServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let sSrv ← mustCarrier "accept sSrv"
    (LeaninQuic.ConnectionHandle.acceptStream connServer)
  let seedServerRead ← mustCarrier "server read seed"
    (LeaninQuic.StreamHandle.read sSrv 4)
  let _ ← mustCarrier "server write seed2"
    (LeaninQuic.StreamHandle.write sSrv (bytesOf "seed2"))
  let preSeed2Client ← liftIOC (Bank.snapshot bank clientAddrA)
  let _ ← mustCarrier "server flush seed2"
    (LeaninQuic.StreamHandle.flush sSrv)
  Bank.awaitIdle bank clientAddrA (preSeed2Client.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let seedClientRead ← mustCarrier "client read seed2"
    (LeaninQuic.StreamHandle.read s 5)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let preClosedSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let preClosedObs ← observe client
  let _ ← mustCarrier "close s" (LeaninQuic.StreamHandle.close s)
  let closedFinish ← captureCarrier (LeaninQuic.StreamHandle.finish s)
  let closedReset ← captureCarrier (LeaninQuic.StreamHandle.reset s 1)
  let closedStop ← captureCarrier (LeaninQuic.StreamHandle.stopSending s 1)
  let postClosedSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let postClosedObs ← observe client

  -- Step 2: invalid application codes are refused without sending; stream stays usable.
  let codeStream ← mustCarrier "open codeStream"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write code"
    (LeaninQuic.StreamHandle.write codeStream (bytesOf "code"))
  let preCodeFlushServer ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "flush code"
    (LeaninQuic.StreamHandle.flush codeStream)
  Bank.awaitIdle bank serverAddr (preCodeFlushServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let codeSrv ← mustCarrier "accept codeSrv"
    (LeaninQuic.ConnectionHandle.acceptStream connServer)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let preCodeRefusalSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let preCodeRefusalObs ← observe client
  let resetOverflow ← captureCarrier
    (LeaninQuic.StreamHandle.reset codeStream (2 ^ 62))
  let stopOverflow ← captureCarrier
    (LeaninQuic.StreamHandle.stopSending codeStream (2 ^ 62))
  let postCodeRefusalSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let postCodeRefusalObs ← observe client
  let preCodeFinServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finishCode ← captureCarrier (LeaninQuic.StreamHandle.finish codeStream)
  Bank.awaitIdle bank serverAddr (preCodeFinServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let codeRead ← mustCarrier "server read code with FIN"
    (LeaninQuic.StreamHandle.read codeSrv 4)
  let codeRead0 ← mustCarrier "server zero-byte read code"
    (LeaninQuic.StreamHandle.read codeSrv 0)

  -- Step 3: repeated reset and post-reset local operations preserve engine refusal.
  let rstream ← mustCarrier "open rstream"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write r"
    (LeaninQuic.StreamHandle.write rstream (bytesOf "r"))
  let preRServer ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "flush r"
    (LeaninQuic.StreamHandle.flush rstream)
  Bank.awaitIdle bank serverAddr (preRServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let rSrv ← mustCarrier "accept rSrv"
    (LeaninQuic.ConnectionHandle.acceptStream connServer)
  let _ ← mustCarrier "server read r"
    (LeaninQuic.StreamHandle.read rSrv 1)
  let firstReset ← captureCarrier (LeaninQuic.StreamHandle.reset rstream 3)
  let secondReset ← captureCarrier (LeaninQuic.StreamHandle.reset rstream 3)
  let finishAfterReset ← captureCarrier (LeaninQuic.StreamHandle.finish rstream)
  let _ ← mustCarrier "write late after reset"
    (LeaninQuic.StreamHandle.write rstream (bytesOf "late"))
  let flushAfterReset ← captureCarrier (LeaninQuic.StreamHandle.flush rstream)

  -- Step 4: receive-only and send-only stream direction refusals.
  let sUniDown ← mustCarrier "server open sUniDown"
    (LeaninQuic.ConnectionHandle.openStream connServer .uni)
  let _ ← mustCarrier "server write d"
    (LeaninQuic.StreamHandle.write sUniDown (bytesOf "d"))
  let preDownClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let _ ← mustCarrier "server flush d"
    (LeaninQuic.StreamHandle.flush sUniDown)
  Bank.awaitIdle bank clientAddrA (preDownClient.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let cUniDown ← mustCarrier "client accept cUniDown"
    (LeaninQuic.ConnectionHandle.acceptStream client)
  let _ ← mustCarrier "client read d"
    (LeaninQuic.StreamHandle.read cUniDown 4)
  let receiveOnlyReset ← captureCarrier
    (LeaninQuic.StreamHandle.reset cUniDown 4)
  let receiveOnlyFinish ← captureCarrier
    (LeaninQuic.StreamHandle.finish cUniDown)

  let sUni ← mustCarrier "server open sUni"
    (LeaninQuic.ConnectionHandle.openStream connServer .uni)
  let _ ← mustCarrier "server write u"
    (LeaninQuic.StreamHandle.write sUni (bytesOf "u"))
  let preUClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let _ ← mustCarrier "server flush u"
    (LeaninQuic.StreamHandle.flush sUni)
  Bank.awaitIdle bank clientAddrA (preUClient.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let cUni ← mustCarrier "client accept cUni"
    (LeaninQuic.ConnectionHandle.acceptStream client)
  let _ ← mustCarrier "client read u"
    (LeaninQuic.StreamHandle.read cUni 4)
  let receiveOnlyStop ← captureCarrier
    (LeaninQuic.StreamHandle.stopSending cUni 9)

  let cSendUni ← mustCarrier "client open cSendUni"
    (LeaninQuic.ConnectionHandle.openStream client .uni)
  let _ ← mustCarrier "client write s"
    (LeaninQuic.StreamHandle.write cSendUni (bytesOf "s"))
  let preSendUniServer ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "client flush s"
    (LeaninQuic.StreamHandle.flush cSendUni)
  Bank.awaitIdle bank serverAddr (preSendUniServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let sendOnlyStop ← captureCarrier
    (LeaninQuic.StreamHandle.stopSending cSendUni 9)

  -- Step 5: shutdown connection, then finish on a stream handle refuses.
  let after ← mustCarrier "open after"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write x locally"
    (LeaninQuic.StreamHandle.write after (bytesOf "x"))
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let shutClient ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown client)
  let afterShutdownFinish ← captureCarrier (LeaninQuic.StreamHandle.finish after)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases : List CheckCase :=
    [ checkEq "control: server reads seed without FIN"
        (ReadResult.data (bytesOf "seed") false) seedServerRead,
      checkEq "control: client reads seed2 without FIN"
        (ReadResult.data (bytesOf "seed2") false) seedClientRead,
      checkBool "control: transport was active before closed-handle refusals"
        (preClosedSnap.sendLog.length > 0 && preClosedObs.bytesSent > 0),
      checkEq "finish on closed handle refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) closedFinish,
      checkEq "reset on closed handle refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) closedReset,
      checkEq "stopSending on closed handle refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) closedStop,
      checkEq "closed-handle refusals send no datagram"
        preClosedSnap.sendLog.length postClosedSnap.sendLog.length,
      checkEq "closed-handle refusals leave client observation equal to snapshot"
        preClosedObs postClosedObs,
      checkEq "reset with out-of-range code refuses engine codec overflow"
        (Except.error (CarrierError.engine (.codec .overflow)) : Except CarrierError Unit)
        resetOverflow,
      checkEq "stopSending with out-of-range code refuses engine codec overflow"
        (Except.error (CarrierError.engine (.codec .overflow)) : Except CarrierError Unit)
        stopOverflow,
      checkEq "refused out-of-range codes send no datagram"
        preCodeRefusalSnap.sendLog.length postCodeRefusalSnap.sendLog.length,
      checkEq "refused out-of-range codes leave client observation unchanged"
        preCodeRefusalObs postCodeRefusalObs,
      checkEq "finish codeStream after code refusals resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finishCode,
      checkEq "server reads code with FIN after code refusals"
        (ReadResult.data (bytesOf "code") true) codeRead,
      checkEq "server zero-byte read after code FIN is empty without FIN"
        (ReadResult.data [] false) codeRead0,
      checkEq "first reset rstream 3 resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) firstReset,
      checkEq "second reset rstream 3 refuses engine invalidTransition"
        (Except.error (CarrierError.engine (.stream .invalidTransition)) :
          Except CarrierError Unit) secondReset,
      checkEq "finish rstream after reset refuses engine invalidTransition"
        (Except.error (CarrierError.engine (.stream .invalidTransition)) :
          Except CarrierError Unit) finishAfterReset,
      checkEq "flush rstream after reset refuses engine invalidTransition"
        (Except.error (CarrierError.engine (.stream .invalidTransition)) :
          Except CarrierError Unit) flushAfterReset,
      checkEq "reset on receive-only stream refuses engine invalidTransition"
        (Except.error (CarrierError.engine (.stream .invalidTransition)) :
          Except CarrierError Unit) receiveOnlyReset,
      checkEq "finish on receive-only stream refuses engine invalidTransition"
        (Except.error (CarrierError.engine (.stream .invalidTransition)) :
          Except CarrierError Unit) receiveOnlyFinish,
      checkEq "stopSending on receive-only stream resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) receiveOnlyStop,
      checkEq "stopSending on send-only stream refuses engine invalidTransition"
        (Except.error (CarrierError.engine (.stream .invalidTransition)) :
          Except CarrierError Unit) sendOnlyStop,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutClient,
      checkEq "finish after connection shutdown refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit)
        afterShutdownFinish,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "client endpoint closed exactly once" (1 : Nat) finalClient.closeCount,
      checkEq "server endpoint closed exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "slice4-lifecycle-refusals", cases := cases }

-- Scenario: lifecycle isolation across streams and connections ------------------------------

private def lifecycleIsolationProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA, clientAddrB])
  let server ← mustCarrier "server start"
    (LeaninQuic.Server.startWithEndpoint (isolationServerConfig clock)
      (Bank.endpoint bank serverAddr))
  Bank.awaitParked bank serverAddr
  let acceptATask ← spawnCarrierTask (LeaninQuic.ServerHandle.acceptConnection server)
  let clientA ← mustCarrier "client A start"
    (LeaninQuic.Client.startWithEndpoint
      (isolationClientConfig clock clientAddrA (mintedCid 0))
      (Bank.endpoint bank clientAddrA))
  let connA ← outstandingCarrier (← awaitCarrierTask acceptATask) "accept connection A"
  let _ ← mustCarrier "connection A established"
    (LeaninQuic.ConnectionHandle.waitEstablished connA)
  let _ ← mustCarrier "client A established"
    (LeaninQuic.ConnectionHandle.waitEstablished clientA)
  let acceptBTask ← spawnCarrierTask (LeaninQuic.ServerHandle.acceptConnection server)
  let clientB ← mustCarrier "client B start"
    (LeaninQuic.Client.startWithEndpoint
      (isolationClientConfig clock clientAddrB (mintedCid 1))
      (Bank.endpoint bank clientAddrB))
  let connB ← outstandingCarrier (← awaitCarrierTask acceptBTask) "accept connection B"
  let _ ← mustCarrier "connection B established"
    (LeaninQuic.ConnectionHandle.waitEstablished connB)
  let _ ← mustCarrier "client B established"
    (LeaninQuic.ConnectionHandle.waitEstablished clientB)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]

  -- Step 1: two client A streams, payloads bound to accepted handles by stream id.
  let s1 ← mustCarrier "open s1"
    (LeaninQuic.ConnectionHandle.openStream clientA .bidi)
  let s2 ← mustCarrier "open s2"
    (LeaninQuic.ConnectionHandle.openStream clientA .bidi)
  let idS1 := (LeaninQuic.StreamHandle.streamId s1).value
  let idS2 := (LeaninQuic.StreamHandle.streamId s2).value
  let _ ← mustCarrier "write one on s1"
    (LeaninQuic.StreamHandle.write s1 (bytesOf "one"))
  let _ ← mustCarrier "write two on s2"
    (LeaninQuic.StreamHandle.write s2 (bytesOf "two"))
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let preFlushS1Server ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "flush s1"
    (LeaninQuic.StreamHandle.flush s1)
  Bank.awaitIdle bank serverAddr (preFlushS1Server.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let preFlushS2Server ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "flush s2"
    (LeaninQuic.StreamHandle.flush s2)
  Bank.awaitIdle bank serverAddr (preFlushS2Server.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let server1 ← mustCarrier "accept server1"
    (LeaninQuic.ConnectionHandle.acceptStream connA)
  let server2 ← mustCarrier "accept server2"
    (LeaninQuic.ConnectionHandle.acceptStream connA)
  let sidServer1 := (LeaninQuic.StreamHandle.streamId server1).value
  let sidServer2 := (LeaninQuic.StreamHandle.streamId server2).value
  let rawRead1 ← mustCarrier "server read server1"
    (LeaninQuic.StreamHandle.read server1 4)
  let rawRead2 ← mustCarrier "server read server2"
    (LeaninQuic.StreamHandle.read server2 4)
  let boundReads : List (Nat × ReadResult) :=
    [(sidServer1, rawRead1), (sidServer2, rawRead2)]
  let boundRead (sid : Nat) : Option ReadResult :=
    (boundReads.find? (fun entry => entry.1 == sid)).map (fun entry => entry.2)
  let read1 := boundRead idS1
  let read2 := boundRead idS2
  let peerS1 := if sidServer1 == idS1 then server1 else server2
  let peerS2 := if sidServer1 == idS1 then server2 else server1

  -- Step 2: reset s1; s2 remains usable and completes with FIN.
  let preResetS1Server ← liftIOC (Bank.snapshot bank serverAddr)
  let resetS1 ← captureCarrier (LeaninQuic.StreamHandle.reset s1 11)
  Bank.awaitIdle bank serverAddr (preResetS1Server.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let peerS1Read1 ← mustCarrier "server read peerS1 reset"
    (LeaninQuic.StreamHandle.read peerS1 4)
  let peerS1Read2 ← mustCarrier "server read peerS1 reset again"
    (LeaninQuic.StreamHandle.read peerS1 4)
  let writeS2More ← captureCarrier
    (LeaninQuic.StreamHandle.write s2 (bytesOf "more"))
  let preMoreServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finishS2 ← captureCarrier (LeaninQuic.StreamHandle.finish s2)
  Bank.awaitIdle bank serverAddr (preMoreServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let peerS2Read ← mustCarrier "server read peerS2 more with FIN"
    (LeaninQuic.StreamHandle.read peerS2 5)
  let peerS2Read0 ← mustCarrier "server zero-byte read peerS2"
    (LeaninQuic.StreamHandle.read peerS2 0)

  -- Step 3: server resets its stream 3; stream 2 still completes in both directions.
  let s3 ← mustCarrier "server open s3"
    (LeaninQuic.ConnectionHandle.openStream connA .bidi)
  let _ ← mustCarrier "server write srv"
    (LeaninQuic.StreamHandle.write s3 (bytesOf "srv"))
  let preS3ClientA ← liftIOC (Bank.snapshot bank clientAddrA)
  let _ ← mustCarrier "server flush srv"
    (LeaninQuic.StreamHandle.flush s3)
  Bank.awaitIdle bank clientAddrA (preS3ClientA.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let c3 ← mustCarrier "client A accept c3"
    (LeaninQuic.ConnectionHandle.acceptStream clientA)
  let readC3Data ← mustCarrier "client A read srv"
    (LeaninQuic.StreamHandle.read c3 4)
  let preResetS3ClientA ← liftIOC (Bank.snapshot bank clientAddrA)
  let resetS3 ← captureCarrier (LeaninQuic.StreamHandle.reset s3 19)
  Bank.awaitIdle bank clientAddrA (preResetS3ClientA.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let readC3Reset ← mustCarrier "client A read reset 19"
    (LeaninQuic.StreamHandle.read c3 4)
  let writePeerS2Ok ← captureCarrier
    (LeaninQuic.StreamHandle.write peerS2 (bytesOf "ok"))
  let preOkClientA ← liftIOC (Bank.snapshot bank clientAddrA)
  let finishPeerS2 ← captureCarrier (LeaninQuic.StreamHandle.finish peerS2)
  Bank.awaitIdle bank clientAddrA (preOkClientA.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let readS2Ok ← mustCarrier "client A read ok with FIN"
    (LeaninQuic.StreamHandle.read s2 4)
  let readS2Ok0 ← mustCarrier "client A zero-byte read s2"
    (LeaninQuic.StreamHandle.read s2 0)

  -- Step 4: pending read stopped on t1; t2 still completes with FIN.
  let t1 ← mustCarrier "open t1"
    (LeaninQuic.ConnectionHandle.openStream clientA .bidi)
  let t2 ← mustCarrier "open t2"
    (LeaninQuic.ConnectionHandle.openStream clientA .bidi)
  let _ ← mustCarrier "client A write t on t1"
    (LeaninQuic.StreamHandle.write t1 (bytesOf "t"))
  let preT1Server ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "client A flush t1"
    (LeaninQuic.StreamHandle.flush t1)
  Bank.awaitIdle bank serverAddr (preT1Server.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let serverT1 ← mustCarrier "server accept serverT1"
    (LeaninQuic.ConnectionHandle.acceptStream connA)
  let readServerT1 ← mustCarrier "server read t on serverT1"
    (LeaninQuic.StreamHandle.read serverT1 4)
  let pendingT1Task ← spawnCarrierTask
    (LeaninQuic.StreamHandle.read t1 4)
  let stopT1 ← captureCarrier
    (LeaninQuic.StreamHandle.stopSending serverT1 42)
  let pendingT1Except ← awaitCarrierTask pendingT1Task
  let acceptT2Task ← spawnCarrierTask
    (LeaninQuic.ConnectionHandle.acceptStream connA)
  let writeT2Still ← captureCarrier
    (LeaninQuic.StreamHandle.write t2 (bytesOf "still"))
  let preT2Server ← liftIOC (Bank.snapshot bank serverAddr)
  let finishT2 ← captureCarrier (LeaninQuic.StreamHandle.finish t2)
  Bank.awaitIdle bank serverAddr (preT2Server.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let serverT2 ← outstandingCarrier (← awaitCarrierTask acceptT2Task) "accept serverT2"
  let readServerT2 ← mustCarrier "server read still on serverT2 with FIN"
    (LeaninQuic.StreamHandle.read serverT2 8)
  let readServerT2Zero ← mustCarrier "server zero-byte read serverT2"
    (LeaninQuic.StreamHandle.read serverT2 0)

  -- Step 5: same-id streams across connections stay isolated.
  let aStream ← mustCarrier "client A open aStream"
    (LeaninQuic.ConnectionHandle.openStream clientA .bidi)
  let bStream ← mustCarrier "client B open bStream"
    (LeaninQuic.ConnectionHandle.openStream clientB .bidi)
  let idAStream := (LeaninQuic.StreamHandle.streamId aStream).value
  let idBStream := (LeaninQuic.StreamHandle.streamId bStream).value
  let writeA ← captureCarrier
    (LeaninQuic.StreamHandle.write aStream (bytesOf "a"))
  let preAServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finishA ← captureCarrier (LeaninQuic.StreamHandle.finish aStream)
  Bank.awaitIdle bank serverAddr (preAServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let serverAStream ← mustCarrier "server accept serverAStream"
    (LeaninQuic.ConnectionHandle.acceptStream connA)
  let writeB ← captureCarrier
    (LeaninQuic.StreamHandle.write bStream (bytesOf "b"))
  let preBServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finishB ← captureCarrier (LeaninQuic.StreamHandle.finish bStream)
  Bank.awaitIdle bank serverAddr (preBServer.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let serverBStream ← mustCarrier "server accept serverBStream"
    (LeaninQuic.ConnectionHandle.acceptStream connB)
  let idServerAStream := (LeaninQuic.StreamHandle.streamId serverAStream).value
  let idServerBStream := (LeaninQuic.StreamHandle.streamId serverBStream).value
  let readA ← mustCarrier "server read a on serverAStream"
    (LeaninQuic.StreamHandle.read serverAStream 4)
  let readB ← mustCarrier "server read b on serverBStream"
    (LeaninQuic.StreamHandle.read serverBStream 4)
  let readAZero ← mustCarrier "server zero-byte read serverAStream"
    (LeaninQuic.StreamHandle.read serverAStream 0)
  let readBZero ← mustCarrier "server zero-byte read serverBStream"
    (LeaninQuic.StreamHandle.read serverBStream 0)

  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let shutA ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown clientA)
  let shutB ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown clientB)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalA ← liftIOC (Bank.snapshot bank clientAddrA)
  let finalB ← liftIOC (Bank.snapshot bank clientAddrB)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases : List CheckCase :=
    [ checkBool "client A streams s1 and s2 have distinct stream ids"
        (idS1 != idS2),
      checkEq "accepted handle mapped to s1 reads one without FIN"
        (some (ReadResult.data (bytesOf "one") false)) read1,
      checkEq "accepted handle mapped to s2 reads two without FIN"
        (some (ReadResult.data (bytesOf "two") false)) read2,
      checkEq "reset s1 11 resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) resetS1,
      checkEq "peer read of peerS1 observes reset 11"
        (ReadResult.reset 11) peerS1Read1,
      checkEq "peer read of peerS1 again observes reset 11"
        (ReadResult.reset 11) peerS1Read2,
      checkEq "write more on s2 resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) writeS2More,
      checkEq "finish s2 resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finishS2,
      checkEq "peer read of peerS2 observes more with FIN"
        (ReadResult.data (bytesOf "more") true) peerS2Read,
      checkEq "peerS2 zero-byte read after FIN is empty without FIN"
        (ReadResult.data [] false) peerS2Read0,
      checkEq "client reads server stream 3 data before reset"
        (ReadResult.data (bytesOf "srv") false) readC3Data,
      checkEq "server reset s3 19 resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) resetS3,
      checkEq "client reads reset 19 on stream 3"
        (ReadResult.reset 19) readC3Reset,
      checkEq "server write ok on peerS2 resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) writePeerS2Ok,
      checkEq "server finish peerS2 resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finishPeerS2,
      checkEq "client reads ok on s2 with FIN"
        (ReadResult.data (bytesOf "ok") true) readS2Ok,
      checkEq "client zero-byte read on s2 after FIN is empty without FIN"
        (ReadResult.data [] false) readS2Ok0,
      checkEq "server reads t on serverT1"
        (ReadResult.data (bytesOf "t") false) readServerT1,
      checkEq "server stopSending serverT1 42 resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) stopT1,
      checkEq "client pending read on t1 resolves stopped 42"
        (Except.ok (ReadResult.stopped 42) : Except CarrierError ReadResult)
        pendingT1Except,
      checkEq "client write still on t2 resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) writeT2Still,
      checkEq "client finish t2 resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finishT2,
      checkEq "server reads still on serverT2 with FIN"
        (ReadResult.data (bytesOf "still") true) readServerT2,
      checkEq "server zero-byte read on serverT2 after FIN is empty without FIN"
        (ReadResult.data [] false) readServerT2Zero,
      checkEq "cross-connection stream id collision on connection A stream 1 and connection B bStream"
        idS1 idBStream,
      checkEq "server A stream id equals client A aStream id"
        idAStream idServerAStream,
      checkEq "server B stream id equals client B bStream id"
        idBStream idServerBStream,
      checkEq "client A write a resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) writeA,
      checkEq "client A finish aStream resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finishA,
      checkEq "client B write b resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) writeB,
      checkEq "client B finish bStream resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finishB,
      checkEq "server reads a with FIN on serverAStream"
        (ReadResult.data (bytesOf "a") true) readA,
      checkEq "server reads b with FIN on serverBStream"
        (ReadResult.data (bytesOf "b") true) readB,
      checkEq "server zero-byte read on serverAStream is empty without FIN"
        (ReadResult.data [] false) readAZero,
      checkEq "server zero-byte read on serverBStream is empty without FIN"
        (ReadResult.data [] false) readBZero,
      checkEq "client A shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutA,
      checkEq "client B shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutB,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "server endpoint closed exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "client A endpoint closed exactly once" (1 : Nat) finalA.closeCount,
      checkEq "client B endpoint closed exactly once" (1 : Nat) finalB.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "slice4-lifecycle-isolation", cases := cases }

-- Executor wrapper --------------------------------------------------------------------------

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

/-- Run the Slice 4 stream lifecycle behavior contract groups. -/
def slice4ContractGroups : IO (List CheckGroup) := do
  let finishDelivery ← runScenario "slice4-finish-delivery" finishDeliveryProgram
  let finishRetention ← runScenario "slice4-finish-buffer-retention"
    finishBufferRetentionProgram
  let resetCode ← runScenario "slice4-reset-code" resetCodeProgram
  let stopSendingCode ← runScenario "slice4-stop-sending-code" stopSendingCodeProgram
  let refusals ← runScenario "slice4-lifecycle-refusals" lifecycleRefusalsProgram
  let isolation ← runScenario "slice4-lifecycle-isolation" lifecycleIsolationProgram
  pure [finishDelivery, finishRetention, resetCode, stopSendingCode, refusals, isolation]

end Slice4Internal

/-- Slice 4 stream lifecycle behavior contract groups. -/
def slice4ContractGroups : IO (List CheckGroup) :=
  Slice4Internal.slice4ContractGroups

end LeaninQuicCheck
