import QuicLeanin
import QuicLeaninCheck.Check
import QuicLeaninCheck.Crypto
import QuicLeaninCheck.Handshake
import LeanIn
import LeanIn.Net.Udp

/-!
# Slice 2 server demux and connection behavior contracts

Deterministic scenarios exercise the public `QuicLeanin` server-demux surface: the pure routing
and configuration functions, and the server carrier over a private in-memory multi-endpoint bank
with the package's deterministic fake crypto and handshake seams and an explicit
`LeanIn.Runtime.HarnessClock`. No socket, wall clock, sleep, or external system is reached.
-/

namespace QuicLeaninCheck

namespace Slice2Internal

open QuicLeanin

private abbrev IOAsync := LeanIn.Task.EAsync IO.Error

private def liftIOC {ε α : Type} (action : IO α) : LeanIn.Task.EAsync ε α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO action)

private def captureCarrier {α : Type} (action : LeanIn.Task.EAsync CarrierError α) :
    IOAsync (Except CarrierError α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def captureNet {α : Type} (action : LeanIn.Task.EAsync LeanIn.Net.Error α) :
    IOAsync (Except LeanIn.Net.Error α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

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

private def serverTemplate : Quic.Connection.Engine.Config :=
  { role := .server
    localTransportParameters := fakeServerTransportParameters
    initialDcid := fakeInitialDcid
    localInitialScid := fakeServerScid
    originalDcid := fakeInitialDcid
    alpnProtocols := [fakeAlpn] }

private def clientEngineConfig : Quic.Connection.Engine.Config :=
  { role := .client
    localTransportParameters := fakeClientTransportParameters
    initialDcid := fakeInitialDcid
    localInitialScid := fakeClientScid
    originalDcid := fakeInitialDcid
    alpnProtocols := [fakeAlpn] }

private def serverAddr : Std.Net.SocketAddress := LeanIn.Runtime.loopback 9000
private def clientAddrA : Std.Net.SocketAddress := LeanIn.Runtime.loopback 5001
private def clientAddrB : Std.Net.SocketAddress := LeanIn.Runtime.loopback 5002

private def mintedCid (index : Nat) : Quic.Bytes :=
  [0x51, 0x55, 0x49, 0x43, UInt8.ofNat (index + 1)]

private def fixedCid : Quic.Bytes := [0x71, 0x72, 0x73, 0x74, 0x75]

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

private def shortHeaderFor (cid : Quic.Bytes) : List UInt8 :=
  [0x40] ++ cid ++ List.replicate 16 (0 : UInt8)

private def initialHeader (dcid scid : Quic.Bytes) : Quic.Bytes :=
  [0xc0, 0x00, 0x00, 0x00, 0x01,
    UInt8.ofNat dcid.length] ++ dcid ++
  [UInt8.ofNat scid.length] ++ scid ++
  [0x00, 0x01, 0x00]

private def handshakeHeader (dcid scid : Quic.Bytes) : Quic.Bytes :=
  [0xe0, 0x00, 0x00, 0x00, 0x01,
    UInt8.ofNat dcid.length] ++ dcid ++
  [UInt8.ofNat scid.length] ++ scid ++
  [0x01, 0x00]

-- Pure demux policy group -------------------------------------------------------------------

private def demuxEntries : List LocalCid :=
  [ { connectionIndex := 0, connectionId := [0x11, 0x22] },
    { connectionIndex := 1, connectionId := [0x21, 0x22] },
    { connectionIndex := 2, connectionId := [0x11, 0x22, 0x33] } ]

private def demuxActiveCidsShape : Bool :=
  match Driver.create serverTemplate fakeCrypto fakeHandshakeDefault with
  | .error _ => false
  | .ok (driver, _) =>
      activeLocalCids driver.state == [fakeServerScid] &&
        routeEntries 0 driver.state ==
          [{ connectionIndex := 0, connectionId := fakeServerScid }]

private def demuxDerivedConfigShape : Bool :=
  let initialDcid : Quic.Bytes := [0x44, 0x55]
  let minted : Quic.Bytes := [0x66, 0x77, 0x88]
  let derived := connectionConfigForInitial serverTemplate initialDcid minted
  derived.initialDcid == initialDcid &&
    derived.originalDcid == initialDcid &&
    derived.localInitialScid == minted &&
    derived.localTransportParameters.initialSourceConnectionId == some minted &&
    derived.localTransportParameters.originalDestinationConnectionId == some initialDcid &&
    derived.role == .server &&
    derived.alpnProtocols == serverTemplate.alpnProtocols

private def demuxZeroRttRegistered : Quic.Bytes :=
  [0xd0, 0x00, 0x00, 0x00, 0x01,
    0x03] ++ [0x11, 0x22, 0x33] ++
  [0x01, 0x99, 0x00, 0x01, 0x00]

private def demuxPolicyCases : List CheckCase :=
  [ checkBool "active local CIDs and route entries derive from engine state" demuxActiveCidsShape,
    checkBool "connectionConfigForInitial binds CIDs and preserves template fields"
      demuxDerivedConfigShape,
    checkEq "empty datagram drops malformed"
      (DatagramRoute.drop .malformed) (resolveRoute [] demuxEntries),
    checkEq "long header with DCID length 0x1e drops malformed"
      (DatagramRoute.drop .malformed)
      (resolveRoute [0xc0, 0x00, 0x00, 0x00, 0x01, 0x1e, 0x01] demuxEntries),
    checkEq "short header with fixed bit clear drops malformed"
      (DatagramRoute.drop .malformed)
      (resolveRoute [0x00, 0x11, 0x22, 0x33] demuxEntries),
    checkEq "long header version 2 drops unsupportedVersion"
      (DatagramRoute.drop .unsupportedVersion)
      (resolveRoute [0xc0, 0x00, 0x00, 0x00, 0x02, 0x01, 0xff] demuxEntries),
    checkEq "version-1 Initial with unregistered DCID requests new connection"
      (DatagramRoute.newConnection [0x44, 0x55] [0x66])
      (resolveRoute (initialHeader [0x44, 0x55] [0x66]) demuxEntries),
    checkEq "version-1 Initial with registered DCID routes existing entry"
      (DatagramRoute.existing 2)
      (resolveRoute (initialHeader [0x11, 0x22, 0x33] [0x66]) demuxEntries),
    checkEq "version-1 Handshake with registered longest DCID routes existing 2"
      (DatagramRoute.existing 2)
      (resolveRoute (handshakeHeader [0x11, 0x22, 0x33] [0x99]) demuxEntries),
    checkEq "version-1 Handshake with registered DCID routes existing 1"
      (DatagramRoute.existing 1)
      (resolveRoute (handshakeHeader [0x21, 0x22] [0x99]) demuxEntries),
    checkEq "version-1 Handshake with unregistered DCID drops unknownRoute"
      (DatagramRoute.drop .unknownRoute)
      (resolveRoute (handshakeHeader [0x44, 0x55] [0x66]) demuxEntries),
    checkEq "0-RTT long header drops malformed even with registered DCID"
      (DatagramRoute.drop .malformed)
      (resolveRoute demuxZeroRttRegistered demuxEntries),
    checkEq "short header matching DCID routes existing 1"
      (DatagramRoute.existing 1)
      (resolveRoute [0x40, 0x21, 0x22, 0xaa] demuxEntries),
    checkEq "short header shorter prefix routes existing 0"
      (DatagramRoute.existing 0)
      (resolveRoute [0x40, 0x11, 0x22, 0xaa] demuxEntries),
    checkEq "short header longest active prefix wins"
      (DatagramRoute.existing 2)
      (resolveRoute [0x40, 0x11, 0x22, 0x33, 0xaa] demuxEntries),
    checkEq "short header with unknown DCID drops unknownRoute"
      (DatagramRoute.drop .unknownRoute)
      (resolveRoute [0x40, 0x77, 0x88, 0x99] demuxEntries) ]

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

private def sumLengths (lists : List (List UInt8)) : Nat :=
  lists.foldl (fun acc bytes => acc + bytes.length) 0

private def sendBytesTo (snap : EndpointSnapshot)
    (target : Std.Net.SocketAddress) : List (List UInt8) :=
  snap.sendLog.filterMap fun entry =>
    if sameAddr entry.2 target then some entry.1 else none

private def deliveriesFrom (snap : EndpointSnapshot)
    (source : Std.Net.SocketAddress) : List (List UInt8) :=
  snap.deliveries.filterMap fun entry =>
    if sameAddr entry.1 source then some entry.2 else none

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

private def Bank.deliverRaw (bank : Bank) (target : Std.Net.SocketAddress)
    (source : Std.Net.SocketAddress) (bytes : List UInt8) :
    LeanIn.Task.EAsync LeanIn.Net.Error Unit :=
  Bank.deliverInternal bank target source bytes false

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
    QuicLeanin.Endpoint :=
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

-- Scenario helpers and executors ------------------------------------------------------------

private def outstandingCarrier {α : Type} (result : Except CarrierError α)
    (label : String) : IOAsync α :=
  match result with
  | .ok value => pure value
  | .error error => throw (.userError s!"{label} failed: {reprStr error}")

private def isCarrierOk {α : Type} : Except CarrierError α → Bool
  | .ok _ => true
  | .error _ => false

private def isUnitOk : Except CarrierError Unit → Bool
  | .ok () => true
  | .error _ => false

private def isHandleClosedError {α : Type} : Except CarrierError α → Bool
  | .error .handleClosed => true
  | _ => false

private def isInvalidConfigurationError {α : Type} : Except CarrierError α → Bool
  | .error (.invalidConfiguration _) => true
  | _ => false

private def spawnCarrierTask {α : Type}
    (action : LeanIn.Task.EAsync CarrierError α) :
    IOAsync (LeanIn.Task.Task (Except IO.Error (Except CarrierError α))) :=
  LeanIn.Task.MonadAsync.spawn (captureCarrier action)

private def awaitCarrierTask {α : Type}
    (task : LeanIn.Task.Task (Except IO.Error (Except CarrierError α))) :
    IOAsync (Except CarrierError α) :=
  LeanIn.Task.MonadAwait.await task

-- Scenario: two connections, routing, isolation, drop policy -------------------------------

private def twoConnectionsProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA, clientAddrB])

  -- Step 1: start server and await its parked receive.
  let server ← outstandingCarrier
    (← captureCarrier (QuicLeanin.Server.startWithEndpoint (serverConfig clock)
      (Bank.endpoint bank serverAddr))) "server start"
  let serverLocal ← liftIOC (QuicLeanin.ServerHandle.localAddr server)
  Bank.awaitParked bank serverAddr
  let _serverSnapStart ← liftIOC (Bank.snapshot bank serverAddr)

  -- Step 2: accept waiter then client A.
  let acceptATask ← spawnCarrierTask (QuicLeanin.ServerHandle.acceptConnection server)
  let clientA ← outstandingCarrier
    (← captureCarrier (QuicLeanin.Client.startWithEndpoint
      (clientConfig clock clientAddrA (mintedCid 0))
      (Bank.endpoint bank clientAddrA))) "client A start"
  let acceptARes ← awaitCarrierTask acceptATask
  let acceptAOk := isCarrierOk acceptARes
  let connA ← outstandingCarrier acceptARes "accept connection A"
  let waitConnA ← captureCarrier (QuicLeanin.ConnectionHandle.waitEstablished connA)
  let _ ← outstandingCarrier waitConnA "connection A established"
  let waitClientA ← captureCarrier (QuicLeanin.ConnectionHandle.waitEstablished clientA)
  let _ ← outstandingCarrier waitClientA "client A established"
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let serverSnapAfterA ← liftIOC (Bank.snapshot bank serverAddr)

  -- Step 3: second accept waiter then client B.
  let acceptBTask ← spawnCarrierTask (QuicLeanin.ServerHandle.acceptConnection server)
  let clientB ← outstandingCarrier
    (← captureCarrier (QuicLeanin.Client.startWithEndpoint
      (clientConfig clock clientAddrB (mintedCid 1))
      (Bank.endpoint bank clientAddrB))) "client B start"
  let acceptBRes ← awaitCarrierTask acceptBTask
  let acceptBOk := isCarrierOk acceptBRes
  let connB ← outstandingCarrier acceptBRes "accept connection B"
  let waitConnB ← captureCarrier (QuicLeanin.ConnectionHandle.waitEstablished connB)
  let _ ← outstandingCarrier waitConnB "connection B established"
  let waitClientB ← captureCarrier (QuicLeanin.ConnectionHandle.waitEstablished clientB)
  let _ ← outstandingCarrier waitClientB "client B established"
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let serverSnapAfterB ← liftIOC (Bank.snapshot bank serverAddr)

  -- Step 4: snapshot observations and endpoint records.
  let connAObs0 ← liftIOC (QuicLeanin.ConnectionHandle.observation connA)
  let connBObs0 ← liftIOC (QuicLeanin.ConnectionHandle.observation connB)
  let clientAObs0 ← liftIOC (QuicLeanin.ConnectionHandle.observation clientA)
  let clientBObs0 ← liftIOC (QuicLeanin.ConnectionHandle.observation clientB)
  let serverSnap0 ← liftIOC (Bank.snapshot bank serverAddr)
  let clientASnap0 ← liftIOC (Bank.snapshot bank clientAddrA)
  let clientBSnap0 ← liftIOC (Bank.snapshot bank clientAddrB)

  -- Step 5: addressed engine-refusal isolation probes.
  let probeA := shortHeaderFor (mintedCid 0)
  let preIsoA ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← captureNet (Bank.deliverRaw bank serverAddr clientAddrA probeA)
  Bank.awaitIdle bank serverAddr (preIsoA.dataDelivered + 1)
  let connAObs1 ← liftIOC (QuicLeanin.ConnectionHandle.observation connA)
  let connBObs1 ← liftIOC (QuicLeanin.ConnectionHandle.observation connB)
  let serverSnapAfterIsoA ← liftIOC (Bank.snapshot bank serverAddr)

  let probeB := shortHeaderFor (mintedCid 1)
  let preIsoB ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← captureNet (Bank.deliverRaw bank serverAddr clientAddrB probeB)
  Bank.awaitIdle bank serverAddr (preIsoB.dataDelivered + 1)
  let connAObs2 ← liftIOC (QuicLeanin.ConnectionHandle.observation connA)
  let connBObs2 ← liftIOC (QuicLeanin.ConnectionHandle.observation connB)
  let serverSnapAfterIsoB ← liftIOC (Bank.snapshot bank serverAddr)

  -- Step 6: drop policy datagrams.
  let dropDatagrams : List (List UInt8) :=
    [ [0x40, 0xaa, 0xbb, 0xcc, 0xdd] ++ List.replicate 12 (0 : UInt8),
      [0xc0, 0x00],
      [0xc0, 0x00, 0x00, 0x00, 0x02, 0x01, 0xff],
      [0xd0, 0x00, 0x00, 0x00, 0x01, 0x05] ++ mintedCid 0 ++
        [0x04] ++ fakeClientScid ++ [0x00, 0x01, 0x00],
      [] ]
  let preDrops ← liftIOC (Bank.snapshot bank serverAddr)
  for bad in dropDatagrams do
    let _ ← captureNet (Bank.deliverRaw bank serverAddr clientAddrA bad)
  Bank.awaitIdle bank serverAddr (preDrops.dataDelivered + dropDatagrams.length)
  let connAObs3 ← liftIOC (QuicLeanin.ConnectionHandle.observation connA)
  let connBObs3 ← liftIOC (QuicLeanin.ConnectionHandle.observation connB)
  let serverSnapAfterDrops ← liftIOC (Bank.snapshot bank serverAddr)

  -- Step 7: positive control after drops.
  let probeControl := shortHeaderFor (mintedCid 0)
  let preControl ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← captureNet (Bank.deliverRaw bank serverAddr clientAddrA probeControl)
  Bank.awaitIdle bank serverAddr (preControl.dataDelivered + 1)
  let connAObs4 ← liftIOC (QuicLeanin.ConnectionHandle.observation connA)
  let connBObs4 ← liftIOC (QuicLeanin.ConnectionHandle.observation connB)

  -- Step 8: cleanup.
  let shutClientA ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown clientA)
  let shutClientB ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown clientB)
  let closeServer ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let closeServerSecond ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let serverSnapFinal ← liftIOC (Bank.snapshot bank serverAddr)
  let clientASnapFinal ← liftIOC (Bank.snapshot bank clientAddrA)
  let clientBSnapFinal ← liftIOC (Bank.snapshot bank clientAddrB)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let serverSendsBeforeB := serverSnapAfterA.sendLog
  let serverSendsFromB := serverSnapAfterB.sendLog.drop serverSnapAfterA.sendLog.length
  let deliveredFromA := deliveriesFrom serverSnap0 clientAddrA
  let deliveredFromB := deliveriesFrom serverSnap0 clientAddrB
  let sendsToA := sendBytesTo serverSnap0 clientAddrA
  let sendsToB := sendBytesTo serverSnap0 clientAddrB
  let deliveredFromABytes := sumLengths deliveredFromA
  let deliveredFromBBytes := sumLengths deliveredFromB
  let sendsToABytes := sumLengths sendsToA
  let sendsToBBytes := sumLengths sendsToB

  let cases : List CheckCase :=
    [ checkBool "server reports its bound local address"
        (decide (serverLocal = serverAddr)),
      checkBool "acceptConnection returned connA and connB handles" (acceptAOk && acceptBOk),
      checkBool "server connA observation is established with handshake complete"
        (connAObs0.status == .established && connAObs0.handshakeComplete),
      checkBool "server connB observation is established with handshake complete"
        (connBObs0.status == .established && connBObs0.handshakeComplete),
      checkBool "client A observation is established with handshake complete"
        (clientAObs0.status == .established && clientAObs0.handshakeComplete),
      checkBool "client B observation is established with handshake complete"
        (clientBObs0.status == .established && clientBObs0.handshakeComplete),
      checkBool "server sends before client B all target client A and are non-empty"
        (!serverSendsBeforeB.isEmpty &&
          serverSendsBeforeB.all fun entry => decide (entry.2 = clientAddrA)),
      checkBool "server sends after client A snapshot through B all target client B"
        (!serverSendsFromB.isEmpty &&
          serverSendsFromB.all fun entry => decide (entry.2 = clientAddrB)),
      checkBool "connA counters equal server deliveries from client A and are positive"
        (connAObs0.datagramsReceived == deliveredFromA.length &&
          connAObs0.bytesReceived == deliveredFromABytes &&
          deliveredFromA.length > 0 && deliveredFromABytes > 0),
      checkBool "connB counters equal server deliveries from client B and are positive"
        (connBObs0.datagramsReceived == deliveredFromB.length &&
          connBObs0.bytesReceived == deliveredFromBBytes &&
          deliveredFromB.length > 0 && deliveredFromBBytes > 0),
      checkBool "client A counters equal server sends to A and deliveries source server"
        (clientAObs0.datagramsReceived == sendsToA.length &&
          clientAObs0.bytesReceived == sendsToABytes &&
          sendsToA.length > 0 && sendsToABytes > 0 &&
          !clientASnap0.deliveries.isEmpty &&
          clientASnap0.deliveries.all fun entry => decide (entry.1 = serverAddr)),
      checkBool "client B counters equal server sends to B and deliveries source server"
        (clientBObs0.datagramsReceived == sendsToB.length &&
          clientBObs0.bytesReceived == sendsToBBytes &&
          sendsToB.length > 0 && sendsToBBytes > 0 &&
          !clientBSnap0.deliveries.isEmpty &&
          clientBSnap0.deliveries.all fun entry => decide (entry.1 = serverAddr)),
      checkBool "addressed refusal to connA increments only connA and sends nothing"
        (connAObs1.datagramsReceived == connAObs0.datagramsReceived + 1 &&
          connAObs1.bytesReceived == connAObs0.bytesReceived + probeA.length &&
          connAObs1.status == .established &&
          connBObs1 == connBObs0 &&
          serverSnapAfterIsoA.sendLog.length == serverSnap0.sendLog.length),
      checkBool "addressed refusal to connB increments only connB and sends nothing"
        (connBObs2.datagramsReceived == connBObs1.datagramsReceived + 1 &&
          connBObs2.bytesReceived == connBObs1.bytesReceived + probeB.length &&
          connBObs2.status == .established &&
          connAObs2 == connAObs1 &&
          serverSnapAfterIsoB.sendLog.length == serverSnap0.sendLog.length),
      checkBool "dropped datagrams leave both connections unchanged and send nothing"
        (connAObs3 == connAObs2 && connBObs3 == connBObs2 &&
          connAObs3.status == .established && connBObs3.status == .established &&
          serverSnapAfterDrops.sendLog.length == serverSnap0.sendLog.length),
      checkBool "addressed connection still serves after drops and other untouched"
        (connAObs4.datagramsReceived == connAObs3.datagramsReceived + 1 &&
          connAObs4.bytesReceived == connAObs3.bytesReceived + probeControl.length &&
          connBObs4 == connBObs3 &&
          connAObs4.status == .established),
      checkEq "client A shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutClientA,
      checkEq "client B shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutClientB,
      checkEq "first server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "second server close resolves .error .handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) closeServerSecond,
      checkEq "server endpoint closed exactly once" (1 : Nat) serverSnapFinal.closeCount,
      checkEq "client A endpoint closed exactly once" (1 : Nat) clientASnapFinal.closeCount,
      checkEq "client B endpoint closed exactly once" (1 : Nat) clientBSnapFinal.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "slice2-server-two-connections", cases := cases }

-- Scenario: single connection shutdown from server loop ------------------------------------

private def connectionShutdownProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA, clientAddrB])

  let server ← outstandingCarrier
    (← captureCarrier (QuicLeanin.Server.startWithEndpoint (serverConfig clock)
      (Bank.endpoint bank serverAddr))) "server start"
  Bank.awaitParked bank serverAddr

  let acceptATask ← spawnCarrierTask (QuicLeanin.ServerHandle.acceptConnection server)
  let clientA ← outstandingCarrier
    (← captureCarrier (QuicLeanin.Client.startWithEndpoint
      (clientConfig clock clientAddrA (mintedCid 0))
      (Bank.endpoint bank clientAddrA))) "client A start"
  let connA ← outstandingCarrier (← awaitCarrierTask acceptATask) "accept connection A"
  let _ ← outstandingCarrier
    (← captureCarrier (QuicLeanin.ConnectionHandle.waitEstablished connA))
    "connection A established"
  let _ ← outstandingCarrier
    (← captureCarrier (QuicLeanin.ConnectionHandle.waitEstablished clientA))
    "client A established"

  let acceptBTask ← spawnCarrierTask (QuicLeanin.ServerHandle.acceptConnection server)
  let clientB ← outstandingCarrier
    (← captureCarrier (QuicLeanin.Client.startWithEndpoint
      (clientConfig clock clientAddrB (mintedCid 1))
      (Bank.endpoint bank clientAddrB))) "client B start"
  let connB ← outstandingCarrier (← awaitCarrierTask acceptBTask) "accept connection B"
  let _ ← outstandingCarrier
    (← captureCarrier (QuicLeanin.ConnectionHandle.waitEstablished connB))
    "connection B established"
  let _ ← outstandingCarrier
    (← captureCarrier (QuicLeanin.ConnectionHandle.waitEstablished clientB))
    "client B established"
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]

  -- Step 1: snapshot observations and endpoint state before the action.
  let obsA ← liftIOC (QuicLeanin.ConnectionHandle.observation connA)
  let obsB ← liftIOC (QuicLeanin.ConnectionHandle.observation connB)
  let serverSnapBefore ← liftIOC (Bank.snapshot bank serverAddr)

  -- Step 2: shut down connA twice.
  let shutConnAFirst ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown connA)
  let shutConnASecond ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown connA)
  let serverSnapAfterConnAShutdown ← liftIOC (Bank.snapshot bank serverAddr)

  -- Step 3: probe the removed connection's CID.
  let probeRemoved := shortHeaderFor (mintedCid 0)
  let preProbeRemoved ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← captureNet (Bank.deliverRaw bank serverAddr clientAddrA probeRemoved)
  Bank.awaitIdle bank serverAddr (preProbeRemoved.dataDelivered + 1)
  let connAObsAfterRemoved ← liftIOC (QuicLeanin.ConnectionHandle.observation connA)
  let connBObsAfterRemoved ← liftIOC (QuicLeanin.ConnectionHandle.observation connB)
  let serverSnapAfterRemoved ← liftIOC (Bank.snapshot bank serverAddr)

  -- Step 4: probe the remaining connection.
  let probeRemaining := shortHeaderFor (mintedCid 1)
  let preProbeRemaining ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← captureNet (Bank.deliverRaw bank serverAddr clientAddrB probeRemaining)
  Bank.awaitIdle bank serverAddr (preProbeRemaining.dataDelivered + 1)
  let connAObsAfterRemaining ← liftIOC (QuicLeanin.ConnectionHandle.observation connA)
  let connBObsAfterRemaining ← liftIOC (QuicLeanin.ConnectionHandle.observation connB)
  let serverSnapAfterRemaining ← liftIOC (Bank.snapshot bank serverAddr)

  -- Step 5: close server, accept after close, second close, client shutdowns.
  let closeServer ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let acceptAfterClose ← captureCarrier (QuicLeanin.ServerHandle.acceptConnection server)
  let closeServerSecond ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let shutClientA ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown clientA)
  let shutClientB ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown clientB)
  let serverSnapFinal ← liftIOC (Bank.snapshot bank serverAddr)
  let clientASnapFinal ← liftIOC (Bank.snapshot bank clientAddrA)
  let clientBSnapFinal ← liftIOC (Bank.snapshot bank clientAddrB)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases : List CheckCase :=
    [ checkEq "first shutdown of connA resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutConnAFirst,
      checkEq "second shutdown of connA resolves .error .handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) shutConnASecond,
      checkEq "server endpoint remains open after connA shutdown"
        (0 : Nat) serverSnapAfterConnAShutdown.closeCount,
      checkBool "probe to removed CID leaves both observations and server sends unchanged"
        (connAObsAfterRemoved == obsA && connBObsAfterRemoved == obsB &&
          serverSnapAfterRemoved.sendLog.length == serverSnapBefore.sendLog.length),
      checkBool "probe to remaining connection increments connB only"
        (connBObsAfterRemaining.datagramsReceived == obsB.datagramsReceived + 1 &&
          connBObsAfterRemaining.bytesReceived == obsB.bytesReceived + probeRemaining.length &&
          connBObsAfterRemaining.status == .established &&
          connAObsAfterRemaining == obsA &&
          serverSnapAfterRemaining.sendLog.length == serverSnapBefore.sendLog.length),
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkBool "acceptConnection after close resolves .error .handleClosed"
        (isHandleClosedError acceptAfterClose),
      checkEq "second server close resolves .error .handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) closeServerSecond,
      checkEq "client A shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutClientA,
      checkEq "client B shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutClientB,
      checkEq "server endpoint closed exactly once" (1 : Nat) serverSnapFinal.closeCount,
      checkEq "client A endpoint closed exactly once" (1 : Nat) clientASnapFinal.closeCount,
      checkEq "client B endpoint closed exactly once" (1 : Nat) clientBSnapFinal.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "slice2-server-connection-shutdown", cases := cases }

-- Scenario: duplicate CID creation failure --------------------------------------------------

private def duplicateCidProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA, clientAddrB])
  let duplicateServerConfig : ServerConfig FakeHandshakeSession :=
    { serverConfig clock with mintConnectionId := fun _ => fixedCid }

  let server ← outstandingCarrier
    (← captureCarrier (QuicLeanin.Server.startWithEndpoint duplicateServerConfig
      (Bank.endpoint bank serverAddr))) "server start"
  Bank.awaitParked bank serverAddr

  let acceptATask ← spawnCarrierTask (QuicLeanin.ServerHandle.acceptConnection server)
  let clientA ← outstandingCarrier
    (← captureCarrier (QuicLeanin.Client.startWithEndpoint
      (clientConfig clock clientAddrA fixedCid)
      (Bank.endpoint bank clientAddrA))) "client A start"
  let acceptARes ← awaitCarrierTask acceptATask
  let connA ← outstandingCarrier acceptARes "accept connection A"
  let waitConnA ← captureCarrier (QuicLeanin.ConnectionHandle.waitEstablished connA)
  let _ ← outstandingCarrier waitConnA "connection A established"
  let waitClientA ← captureCarrier (QuicLeanin.ConnectionHandle.waitEstablished clientA)
  let _ ← outstandingCarrier waitClientA "client A established"
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let connAObs ← liftIOC (QuicLeanin.ConnectionHandle.observation connA)
  let _serverSnapBeforeB ← liftIOC (Bank.snapshot bank serverAddr)

  -- Step 2: start client B, then await accept result after duplicate detection.
  let clientB ← outstandingCarrier
    (← captureCarrier (QuicLeanin.Client.startWithEndpoint
      (clientConfig clock clientAddrB fixedCid)
      (Bank.endpoint bank clientAddrB))) "client B start"
  let acceptBRes ← captureCarrier (QuicLeanin.ServerHandle.acceptConnection server)
  let serverSnapAfterFailure ← liftIOC (Bank.snapshot bank serverAddr)

  -- Step 3: close after failure, shut down clients, snapshot final state.
  let closeServer ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let serverSnapAfterClose ← liftIOC (Bank.snapshot bank serverAddr)
  let shutClientA ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown clientA)
  let shutClientB ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown clientB)
  let clientASnapFinal ← liftIOC (Bank.snapshot bank clientAddrA)
  let clientBSnapFinal ← liftIOC (Bank.snapshot bank clientAddrB)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases : List CheckCase :=
    [ checkBool "first accepted connection established with both waits ok"
        (isCarrierOk acceptARes && isCarrierOk waitConnA && isCarrierOk waitClientA &&
          connAObs.status == .established && connAObs.handshakeComplete),
      checkBool "second connection duplicate CID fails with typed invalidConfiguration"
        (isInvalidConfigurationError acceptBRes),
      checkBool "duplicate failure closes endpoint once and server close surfaces typed failure"
        (serverSnapAfterFailure.closeCount == 1 &&
          isInvalidConfigurationError closeServer &&
          serverSnapAfterClose.closeCount == 1),
      checkBool "client A and B shutdown resolve .ok ()"
        (isUnitOk shutClientA && isUnitOk shutClientB),
      checkEq "client A endpoint closed exactly once" (1 : Nat) clientASnapFinal.closeCount,
      checkEq "client B endpoint closed exactly once" (1 : Nat) clientBSnapFinal.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "slice2-server-duplicate-cid-failure", cases := cases }

-- Scenario: refused Initial datagram discarded ----------------------------------------------

private def refusedInitialProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA, clientAddrB])
  let refusedServerConfig : ServerConfig FakeHandshakeSession :=
    { serverConfig clock with mintConnectionId := fun _ => fixedCid }

  let server ← outstandingCarrier
    (← captureCarrier (QuicLeanin.Server.startWithEndpoint refusedServerConfig
      (Bank.endpoint bank serverAddr))) "server start"
  Bank.awaitParked bank serverAddr
  let serverSnapBeforeRefused ← liftIOC (Bank.snapshot bank serverAddr)

  let refusedInitial : List UInt8 :=
    [0xc0, 0x00, 0x00, 0x00, 0x01, 0x02, 0xaa, 0xbb, 0x01, 0xcc, 0x00, 0x01, 0x00]
  let _ ← captureNet (Bank.deliverRaw bank serverAddr clientAddrA refusedInitial)
  Bank.awaitIdle bank serverAddr (serverSnapBeforeRefused.dataDelivered + 1)
  let serverSnapAfterRefused ← liftIOC (Bank.snapshot bank serverAddr)

  let clientA ← outstandingCarrier
    (← captureCarrier (QuicLeanin.Client.startWithEndpoint
      (clientConfig clock clientAddrA fixedCid)
      (Bank.endpoint bank clientAddrA))) "client A start"
  let acceptRes ← captureCarrier (QuicLeanin.ServerHandle.acceptConnection server)
  let connA ← outstandingCarrier acceptRes "accept connection A"
  let waitConnA ← captureCarrier (QuicLeanin.ConnectionHandle.waitEstablished connA)
  let _ ← outstandingCarrier waitConnA "connection A established"
  let waitClientA ← captureCarrier (QuicLeanin.ConnectionHandle.waitEstablished clientA)
  let _ ← outstandingCarrier waitClientA "client A established"
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let serverSnapAfterClient ← liftIOC (Bank.snapshot bank serverAddr)
  let connAObs ← liftIOC (QuicLeanin.ConnectionHandle.observation connA)
  let clientAObs ← liftIOC (QuicLeanin.ConnectionHandle.observation clientA)

  let shutClientA ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown clientA)
  let closeServer ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let closeServerSecond ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let serverSnapFinal ← liftIOC (Bank.snapshot bank serverAddr)
  let clientASnapFinal ← liftIOC (Bank.snapshot bank clientAddrA)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases : List CheckCase :=
    [ checkBool "refused Initial produces no server send and no accepted connection"
        (serverSnapAfterRefused.sendLog.length == serverSnapBeforeRefused.sendLog.length &&
          isCarrierOk acceptRes && isCarrierOk waitConnA && isCarrierOk waitClientA &&
          connAObs.status == .established && connAObs.handshakeComplete &&
          clientAObs.status == .established && clientAObs.handshakeComplete),
      checkBool "server sends after client A establishes target client A and are non-empty"
        (!serverSnapAfterClient.sendLog.isEmpty &&
          serverSnapAfterClient.sendLog.all fun entry => decide (entry.2 = clientAddrA)),
      checkEq "client A shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutClientA,
      checkEq "first server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "second server close resolves .error .handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) closeServerSecond,
      checkEq "server endpoint closed exactly once" (1 : Nat) serverSnapFinal.closeCount,
      checkEq "client A endpoint closed exactly once" (1 : Nat) clientASnapFinal.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "slice2-server-refused-initial-discard", cases := cases }

-- Scenario: server start role refusal -------------------------------------------------------

private def startRoleRefusalProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr])
  let badTemplate : Quic.Connection.Engine.Config :=
    { serverTemplate with role := .client }
  let badConfig : ServerConfig FakeHandshakeSession :=
    { engineConfig := badTemplate
      crypto := fakeCrypto
      handshake := fakeHandshakeDefault
      clock := clock
      mintConnectionId := mintedCid
      bindAddr := serverAddr }
  let startRes ← captureCarrier
    (QuicLeanin.Server.startWithEndpoint badConfig (Bank.endpoint bank serverAddr))
  let snap ← liftIOC (Bank.snapshot bank serverAddr)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases : List CheckCase :=
    [ checkBool "server start with client engine role fails with typed invalidConfiguration"
        (isInvalidConfigurationError startRes),
      checkEq "endpoint records zero sendTo calls" (0 : Nat) snap.sendCalls,
      checkEq "endpoint records zero recvFromWith? calls" (0 : Nat) snap.calls.length,
      checkEq "endpoint close count is zero" (0 : Nat) snap.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "slice2-server-start-role-refusal", cases := cases }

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

/-- Run the Slice 2 server demux and connection behavior contract groups. -/
def slice2ContractGroups : IO (List CheckGroup) := do
  let demux : CheckGroup :=
    { name := "slice2-demux-policy", cases := demuxPolicyCases }
  let twoConnections ← runScenario "slice2-server-two-connections" twoConnectionsProgram
  let connectionShutdown ←
    runScenario "slice2-server-connection-shutdown" connectionShutdownProgram
  let duplicateCid ← runScenario "slice2-server-duplicate-cid-failure" duplicateCidProgram
  let refusedInitial ←
    runScenario "slice2-server-refused-initial-discard" refusedInitialProgram
  let startRoleRefusal ←
    runScenario "slice2-server-start-role-refusal" startRoleRefusalProgram
  pure [demux, twoConnections, connectionShutdown, duplicateCid, refusedInitial, startRoleRefusal]

end Slice2Internal

/-- Slice 2 server demux and connection behavior contract groups. -/
def slice2ContractGroups : IO (List CheckGroup) :=
  Slice2Internal.slice2ContractGroups

end QuicLeaninCheck
