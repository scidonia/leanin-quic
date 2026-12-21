import LeaninQuic
import LeaninQuicCheck.Check
import LeaninQuicCheck.Crypto
import LeaninQuicCheck.Handshake
import LeanIn
import LeanIn.Net.Udp

/-!
# Server demux and connection-routing checks

Deterministic checks for `LeaninQuic.Demux` and the server carrier: pure destination-CID
extraction and routing over engine connection state, and an in-memory datagram network driving
`Server.startWithEndpoint` with two `Client.startWithEndpoint` carriers over deterministic fake
handshake and crypto seams and a `LeanIn.Runtime.HarnessClock`. No socket or wall clock is used in
these checks.

The network group verifies that each client's handshake is accepted as its own server connection,
that datagrams route only to the connection named by the destination connection ID, that an
engine decode/protection refusal stays isolated to the addressed connection, and that unknown
routes, malformed headers, and unsupported versions are dropped without touching active
connections or producing server sends.
-/

namespace LeaninQuicCheck

namespace ServerDemuxInternal

open LeaninQuic
open Quic

private abbrev IOAsync := LeanIn.Task.EAsync IO.Error

private def liftIOC {ε α : Type} (action : IO α) : LeanIn.Task.EAsync ε α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO action)

private def captureCarrier {α : Type} (action : LeanIn.Task.EAsync CarrierError α) :
    IOAsync (Except CarrierError α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def captureNet' {α : Type} (action : LeanIn.Task.EAsync LeanIn.Net.Error α) :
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

private def mintedCid (index : Nat) : Bytes :=
  [0x51, 0x55, 0x49, 0x43, UInt8.ofNat (index + 1)]

private def serverConfig (clock : LeanIn.Runtime.Clock) : ServerConfig FakeHandshakeSession :=
  { engineConfig := serverTemplate
    crypto := fakeCrypto
    handshake := fakeHandshakeDefault
    clock := clock
    mintConnectionId := mintedCid
    bindAddr := serverAddr }

private def clientConfig (clock : LeanIn.Runtime.Clock)
    (localAddr : Std.Net.SocketAddress) (serverCid : Bytes) :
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

-- Pure demux checks -------------------------------------------------------------------------

private def serverStateCids : Bool :=
  match Driver.create serverTemplate fakeCrypto fakeHandshakeDefault with
  | .error _ => false
  | .ok (driver, _) =>
      activeLocalCids driver.state == [fakeServerScid] &&
        routeEntries 0 driver.state ==
          [{ connectionIndex := 0, connectionId := fakeServerScid }]

private def derivedConfigShape : Bool :=
  let derived := connectionConfigForInitial serverTemplate
    fakeInitialDcid (mintedCid 3)
  derived.initialDcid == fakeInitialDcid &&
    derived.originalDcid == fakeInitialDcid &&
    derived.localInitialScid == mintedCid 3 &&
    derived.localTransportParameters.initialSourceConnectionId == some (mintedCid 3) &&
    derived.localTransportParameters.originalDestinationConnectionId == some fakeInitialDcid

private def initialLongHeader (dcid scid : Bytes) : Bytes :=
  [0xc0, 0x00, 0x00, 0x00, 0x01,
    UInt8.ofNat dcid.length] ++ dcid ++
  [UInt8.ofNat scid.length] ++ scid ++
  [0x00, 0x01, 0x00]

private def handshakeLongHeader (dcid scid : Bytes) : Bytes :=
  [0xe0, 0x00, 0x00, 0x00, 0x01,
    UInt8.ofNat dcid.length] ++ dcid ++
  [UInt8.ofNat scid.length] ++ scid ++
  [0x01, 0x00]

private def pureDemuxCases : List CheckCase :=
  let entries : List LocalCid :=
    [{ connectionIndex := 0, connectionId := [0x11, 0x22, 0x33] },
      { connectionIndex := 1, connectionId := [0x21, 0x22] },
      { connectionIndex := 2, connectionId := [0x11, 0x22] }]
  [ checkBool "active local CIDs derive from engine local connection IDs" serverStateCids,
    checkBool "connection config derives Initial CID and transport parameters" derivedConfigShape,
    checkEq "empty datagram drops malformed"
      (DatagramRoute.drop .malformed) (resolveRoute [] entries),
    checkEq "long header with malformed CID length drops malformed"
      (DatagramRoute.drop .malformed)
      (resolveRoute [0xc0, 0x00, 0x00, 0x00, 0x01, 0x1e, 0x01] entries),
    checkEq "short header without fixed bit drops malformed"
      (DatagramRoute.drop .malformed)
      (resolveRoute [0x00, 0x11, 0x22, 0x33] entries),
    checkEq "unsupported long-header version drops unsupportedVersion"
      (DatagramRoute.drop .unsupportedVersion)
      (resolveRoute [0xc0, 0x00, 0x00, 0x00, 0x02, 0x01, 0xaa] entries),
    checkEq "version-1 Initial with unregistered DCID requests a new connection"
      (DatagramRoute.newConnection [0x44, 0x55] [0x66])
      (resolveRoute (initialLongHeader [0x44, 0x55] [0x66]) entries),
    checkEq "registered long-header DCID routes to its connection"
      (DatagramRoute.existing 0)
      (resolveRoute (handshakeLongHeader [0x11, 0x22, 0x33] [0x99]) entries),
    checkEq "unregistered Handshake long header drops unknownRoute"
      (DatagramRoute.drop .unknownRoute)
      (resolveRoute (handshakeLongHeader [0x44, 0x55] [0x66]) entries),
    checkEq "short header routes by active local CID prefix"
      (DatagramRoute.existing 1)
      (resolveRoute [0x40, 0x21, 0x22, 0xaa, 0xbb] entries),
    checkEq "longest active local CID prefix wins"
      (DatagramRoute.existing 0)
      (resolveRoute [0x40, 0x11, 0x22, 0x33, 0xaa] entries),
    checkEq "unknown short-header DCID drops unknownRoute"
      (DatagramRoute.drop .unknownRoute)
      (resolveRoute [0x40, 0x77, 0x88, 0x99] entries) ]

-- In-memory network fixture -----------------------------------------------------------------

private inductive RecvOutcome where
  | pending
  | data (bytes : Nat)
  | cancelled
  | deadline
  deriving Repr, BEq

private structure RecvCall where
  id : Nat := 0
  parked : Bool := false
  outcome : RecvOutcome := .pending
  deriving Repr, BEq

private structure EndpointState where
  incoming : List (List UInt8 × Std.Net.SocketAddress) := []
  recvWaiter : Option (Nat × LeanIn.Task.Join
    (Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom)) := none
  nextRecvId : Nat := 0
  calls : List RecvCall := []
  dataDelivered : Nat := 0
  parked : Bool := false
  sendLog : List (List UInt8 × Std.Net.SocketAddress) := []
  sentBytes : Nat := 0
  closeCount : Nat := 0
  notifyWaiters : List (LeanIn.Task.Join Unit) := []

private structure Bank where
  state : Std.Mutex (List (Std.Net.SocketAddress × EndpointState))

private structure EndpointSnapshot where
  sendLog : List (List UInt8 × Std.Net.SocketAddress)
  sentBytes : Nat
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
        pure ({ sendLog := [], sentBytes := 0, closeCount := 0, calls := [],
                dataDelivered := 0, parked := false } : EndpointSnapshot)
    | some state =>
        pure ({ sendLog := state.sendLog
                sentBytes := state.sentBytes
                closeCount := state.closeCount
                calls := state.calls
                dataDelivered := state.dataDelivered
                parked := state.parked } : EndpointSnapshot)

private def markCallOutcome (id : Nat) (outcome : RecvOutcome) (calls : List RecvCall) :
    List RecvCall :=
  calls.map fun call =>
    if call.id == id && call.outcome == .pending then
      { call with outcome := outcome }
    else call

private def Bank.deliverInternal (bank : Bank) (target : Std.Net.SocketAddress)
    (source : Std.Net.SocketAddress) (bytes : List UInt8) (recordSend : Bool) :
    LeanIn.Task.EAsync LeanIn.Net.Error Unit := do
  let push ← getPush (ε := LeanIn.Net.Error)
  let delivered ← liftIOC (bank.state.atomically do
    let entries ← get
    let entries1 :=
      if recordSend then
        updateEndpoint source (fun st =>
          { st with
              sendLog := st.sendLog ++ [(bytes, target)]
              sentBytes := st.sentBytes + bytes.length }) entries
      else entries
    let (entries2, result) :=
      match getEndpoint target entries1 with
      | none =>
          (entries1, (none : Option (LeanIn.Task.Join
            (Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom))))
      | some targetState =>
          match targetState.recvWaiter with
          | some (callId, reply) =>
              (updateEndpoint target (fun st =>
                { st with
                    recvWaiter := none
                    parked := false
                    dataDelivered := st.dataDelivered + 1
                    calls := markCallOutcome callId (.data bytes.length) st.calls })
                entries1,
               some reply)
          | none =>
              (updateEndpoint target (fun st =>
                { st with incoming := st.incoming ++ [(bytes, source)] }) entries1,
               none)
    set entries2
    pure result)
  match delivered with
  | some reply =>
      let _ ← liftIOC (LeanIn.Task.Join.resolveFirst? reply push
        (.ok (makeRecvFrom bytes source)))
      pure ()
  | none => pure ()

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
  let setup : RecvSetup ← liftIOC (bank.state.atomically do
    let entries ← get
    match getEndpoint addr entries with
    | none => pure .missing
    | some state =>
        match state.incoming with
        | (bytes, source) :: rest =>
            let callId := state.nextRecvId
            let call : RecvCall :=
              { id := callId, parked := false, outcome := .data bytes.length }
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
              { id := callId, parked := true, outcome := .pending }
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

private def Bank.awaitIdle (bank : Bank) (addr : Std.Net.SocketAddress)
    (expectedDelivered : Nat) : IOAsync Unit := do
  let wake ← liftIOC (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let ready ← liftIOC (bank.state.atomically do
    let entries ← get
    match getEndpoint addr entries with
    | none => pure true
    | some state =>
        if state.parked && state.dataDelivered >= expectedDelivered then
          pure true
        else
          set (updateEndpoint addr (fun st =>
            { st with notifyWaiters := st.notifyWaiters ++ [wake] }) entries)
          pure false)
  if ready then pure () else awaitUnitJoin wake

private def outstandingCarrier (result : Except CarrierError α)
    (label : String) : IOAsync α :=
  match result with
  | .ok value => pure value
  | .error error => throw (.userError s!"{label} failed: {reprStr error}")

private def longDcidOf (bytes : List UInt8) : Option Bytes :=
  match Quic.Connection.Engine.parseProtectedLong bytes with
  | .ok header => some header.dcid
  | .error _ => none

private def findClientDatagramFor (bytesList : List (List UInt8 × Std.Net.SocketAddress))
    (cid : Bytes) : Option (List UInt8) :=
  (bytesList.find? (fun entry => longDcidOf entry.1 == some cid)).map (fun entry => entry.1)

private def shortHeaderFor (cid : Bytes) : List UInt8 :=
  [0x40] ++ cid ++ [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                     0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

private def networkProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA, clientAddrB])
  let server ← captureCarrier
    (LeaninQuic.Server.startWithEndpoint (serverConfig clock)
      (Bank.endpoint bank serverAddr))
  let server ← outstandingCarrier server "server start"
  let serverLocalAddr ← liftIOC (LeaninQuic.ServerHandle.localAddr server)

  let clientA ← captureCarrier
    (LeaninQuic.Client.startWithEndpoint (clientConfig clock clientAddrA (mintedCid 0))
      (Bank.endpoint bank clientAddrA))
  let clientA ← outstandingCarrier clientA "client A start"
  let accept0 ← captureCarrier (LeaninQuic.ServerHandle.acceptConnection server)
  let conn0 ← outstandingCarrier accept0 "accept connection 0"
  let wait0 ← captureCarrier (LeaninQuic.ConnectionHandle.waitEstablished conn0)
  let _ ← outstandingCarrier wait0 "connection 0 established"
  let waitA ← captureCarrier (LeaninQuic.ConnectionHandle.waitEstablished clientA)
  let _ ← outstandingCarrier waitA "client A established"
  let serverSnapAfterA ← liftIOC (Bank.snapshot bank serverAddr)
  let serverLogAfterA := serverSnapAfterA.sendLog

  let clientB ← captureCarrier
    (LeaninQuic.Client.startWithEndpoint (clientConfig clock clientAddrB (mintedCid 1))
      (Bank.endpoint bank clientAddrB))
  let clientB ← outstandingCarrier clientB "client B start"
  let accept1 ← captureCarrier (LeaninQuic.ServerHandle.acceptConnection server)
  let conn1 ← outstandingCarrier accept1 "accept connection 1"
  let wait1 ← captureCarrier (LeaninQuic.ConnectionHandle.waitEstablished conn1)
  let _ ← outstandingCarrier wait1 "connection 1 established"
  let waitB ← captureCarrier (LeaninQuic.ConnectionHandle.waitEstablished clientB)
  let _ ← outstandingCarrier waitB "client B established"

  -- Drain the handshake-tail datagrams (including client B's final ACK) before snapshotting baselines.
  let quiesceServer0 ← liftIOC (Bank.snapshot bank serverAddr)
  let quiesceClientB0 ← liftIOC (Bank.snapshot bank clientAddrB)
  let _ ← Bank.awaitIdle bank serverAddr quiesceServer0.dataDelivered
  let _ ← Bank.awaitIdle bank clientAddrB quiesceClientB0.dataDelivered
  let quiesceServer1 ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← Bank.awaitIdle bank serverAddr quiesceServer1.dataDelivered

  let obs0 ← liftIOC (LeaninQuic.ConnectionHandle.observation conn0)
  let obs1 ← liftIOC (LeaninQuic.ConnectionHandle.observation conn1)
  let obsA ← liftIOC (LeaninQuic.ConnectionHandle.observation clientA)
  let obsB ← liftIOC (LeaninQuic.ConnectionHandle.observation clientB)
  let clientASnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let clientBSnap ← liftIOC (Bank.snapshot bank clientAddrB)
  let serverSnapAfterBoth ← liftIOC (Bank.snapshot bank serverAddr)
  let newServerSends := serverSnapAfterBoth.sendLog.drop serverLogAfterA.length

  let datagramA := findClientDatagramFor clientASnap.sendLog (mintedCid 0)
  let datagramB := findClientDatagramFor clientBSnap.sendLog (mintedCid 1)

  -- Engine decode refusal stays isolated to the addressed connection.
  let beforeIsoA ← liftIOC (Bank.snapshot bank serverAddr)
  let obs0BeforeIso ← liftIOC (LeaninQuic.ConnectionHandle.observation conn0)
  let obs1BeforeIso ← liftIOC (LeaninQuic.ConnectionHandle.observation conn1)
  let injected0 := shortHeaderFor (mintedCid 0)
  let _ ← captureNet' (Bank.deliverRaw bank serverAddr clientAddrA injected0)
  let _ ← Bank.awaitIdle bank serverAddr (beforeIsoA.dataDelivered + 1)
  let obs0AfterIso ← liftIOC (LeaninQuic.ConnectionHandle.observation conn0)
  let obs1AfterIso ← liftIOC (LeaninQuic.ConnectionHandle.observation conn1)
  let serverSnapAfterIso ← liftIOC (Bank.snapshot bank serverAddr)

  let beforeIsoB ← liftIOC (Bank.snapshot bank serverAddr)
  let obs0BeforeIsoB ← liftIOC (LeaninQuic.ConnectionHandle.observation conn0)
  let obs1BeforeIsoB ← liftIOC (LeaninQuic.ConnectionHandle.observation conn1)
  let injected1 := shortHeaderFor (mintedCid 1)
  let _ ← captureNet' (Bank.deliverRaw bank serverAddr clientAddrB injected1)
  let _ ← Bank.awaitIdle bank serverAddr (beforeIsoB.dataDelivered + 1)
  let obs0AfterIsoB ← liftIOC (LeaninQuic.ConnectionHandle.observation conn0)
  let obs1AfterIsoB ← liftIOC (LeaninQuic.ConnectionHandle.observation conn1)

  -- Unknown route, malformed, and unsupported-version datagrams are dropped.
  let beforeDrops ← liftIOC (Bank.snapshot bank serverAddr)
  let obs0BeforeDrops ← liftIOC (LeaninQuic.ConnectionHandle.observation conn0)
  let obs1BeforeDrops ← liftIOC (LeaninQuic.ConnectionHandle.observation conn1)
  let badDatagrams : List (List UInt8) :=
    [ [0x40, 0xaa, 0xbb, 0xcc, 0xdd, 0x00],
      [0xc0, 0x00],
      [0xc0, 0x00, 0x00, 0x00, 0x02, 0x01, 0xff],
      [] ]
  for bad in badDatagrams do
    let _ ← captureNet' (Bank.deliverRaw bank serverAddr clientAddrA bad)
  let _ ← Bank.awaitIdle bank serverAddr
    (beforeDrops.dataDelivered + badDatagrams.length)
  let obs0AfterDrops ← liftIOC (LeaninQuic.ConnectionHandle.observation conn0)
  let obs1AfterDrops ← liftIOC (LeaninQuic.ConnectionHandle.observation conn1)
  let serverSnapAfterDrops ← liftIOC (Bank.snapshot bank serverAddr)

  -- An active connection still serves after the drops.
  let beforeLive ← liftIOC (Bank.snapshot bank serverAddr)
  let obs0BeforeLive ← liftIOC (LeaninQuic.ConnectionHandle.observation conn0)
  let _ ← captureNet' (Bank.deliverRaw bank serverAddr clientAddrA
    (shortHeaderFor (mintedCid 0)))
  let _ ← Bank.awaitIdle bank serverAddr (beforeLive.dataDelivered + 1)
  let obs0AfterLive ← liftIOC (LeaninQuic.ConnectionHandle.observation conn0)

  let shutdownA ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown clientA)
  let _ ← outstandingCarrier shutdownA "client A shutdown"
  let shutdownB ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown clientB)
  let _ ← outstandingCarrier shutdownB "client B shutdown"
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let closeResult ← liftIOC (pure closeServer)
  let secondClose ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let serverSnapFinal ← liftIOC (Bank.snapshot bank serverAddr)
  let clientASnapFinal ← liftIOC (Bank.snapshot bank clientAddrA)
  let clientBSnapFinal ← liftIOC (Bank.snapshot bank clientAddrB)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkBool "server reports its bound local address"
        (decide (serverLocalAddr = serverAddr)),
      checkEq "connection 0 established" Quic.Connection.Engine.Status.established obs0.status,
      checkEq "connection 1 established" Quic.Connection.Engine.Status.established obs1.status,
      checkEq "client A established" Quic.Connection.Engine.Status.established obsA.status,
      checkEq "client B established" Quic.Connection.Engine.Status.established obsB.status,
      checkBool "both server connections completed handshake"
        (obs0.handshakeComplete && obs1.handshakeComplete),
      checkBool "both clients completed handshake"
        (obsA.handshakeComplete && obsB.handshakeComplete),
      checkBool "connection 0 exchange datagrams both ways"
        (obs0.datagramsSent > 0 && obs0.datagramsReceived > 0 &&
         obs0.bytesSent > 0 && obs0.bytesReceived > 0),
      checkBool "connection 1 exchange datagrams both ways"
        (obs1.datagramsSent > 0 && obs1.datagramsReceived > 0 &&
         obs1.bytesSent > 0 && obs1.bytesReceived > 0),
      checkBool "first server sends all target client A"
        (!serverLogAfterA.isEmpty &&
          serverLogAfterA.all fun entry => decide (entry.2 = clientAddrA)),
      checkBool "server sends after second connection target client B"
        (!newServerSends.isEmpty &&
          newServerSends.all fun entry => decide (entry.2 = clientAddrB)),
      checkBool "client A produced a datagram carrying minted CID 0"
        datagramA.isSome,
      checkBool "client B produced a datagram carrying minted CID 1"
        datagramB.isSome,
      checkEq "addressed connection 0 received exactly one more datagram"
        (obs0BeforeIso.datagramsReceived + 1) obs0AfterIso.datagramsReceived,
      checkEq "connection 1 counter untouched by connection 0 refusal"
        obs1BeforeIso obs1AfterIso,
      checkEq "connection 0 status remains established after refusal"
        Quic.Connection.Engine.Status.established obs0AfterIso.status,
      checkEq "server sent nothing for connection 0 refusal"
        beforeIsoA.sendLog.length serverSnapAfterIso.sendLog.length,
      checkEq "addressed connection 1 received exactly one more datagram"
        (obs1BeforeIsoB.datagramsReceived + 1) obs1AfterIsoB.datagramsReceived,
      checkEq "connection 0 counter untouched by connection 1 refusal"
        obs0BeforeIsoB obs0AfterIsoB,
      checkEq "connection 0 untouched by dropped datagrams"
        obs0BeforeDrops obs0AfterDrops,
      checkEq "connection 1 untouched by dropped datagrams"
        obs1BeforeDrops obs1AfterDrops,
      checkEq "server sent nothing for dropped datagrams"
        beforeDrops.sendLog.length serverSnapAfterDrops.sendLog.length,
      checkEq "active connection 0 still serves after drops"
        (obs0BeforeLive.datagramsReceived + 1) obs0AfterLive.datagramsReceived,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeResult,
      checkEq "second server close refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) secondClose,
      checkEq "server endpoint closed exactly once" (1 : Nat) serverSnapFinal.closeCount,
      checkEq "client A endpoint closed exactly once" (1 : Nat) clientASnapFinal.closeCount,
      checkEq "client B endpoint closed exactly once" (1 : Nat) clientBSnapFinal.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "server-demux-network", cases := cases }

private def addressIsLoopback (address : Std.Net.SocketAddress) : Bool :=
  match address with
  | .v4 v4 =>
      let octets := v4.addr.octets
      octets[0]! == 127 && octets[1]! == 0 && octets[2]! == 0 && octets[3]! == 1
        && v4.port.toNat != 0
  | .v6 _ => false

private def loopbackClientConfig (clock : LeanIn.Runtime.Clock)
    (remoteAddr : Std.Net.SocketAddress) (serverCid : Bytes) :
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
    remoteAddr := remoteAddr
    bindAddr := LeanIn.Runtime.loopback 0 }

private def loopbackProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let serverConfig' : ServerConfig FakeHandshakeSession :=
    { engineConfig := serverTemplate
      crypto := fakeCrypto
      handshake := fakeHandshakeDefault
      clock := clock
      mintConnectionId := mintedCid
      bindAddr := LeanIn.Runtime.loopback 0 }
  let server ← captureCarrier (LeaninQuic.Server.start serverConfig')
  let server ← outstandingCarrier server "loopback server start"
  let serverAddr' ← liftIOC (LeaninQuic.ServerHandle.localAddr server)

  let clientA ← captureCarrier
    (LeaninQuic.Client.start (loopbackClientConfig clock serverAddr' (mintedCid 0)))
  let clientA ← outstandingCarrier clientA "loopback client A start"
  let accept0 ← captureCarrier (LeaninQuic.ServerHandle.acceptConnection server)
  let conn0 ← outstandingCarrier accept0 "loopback accept 0"
  let _ ← outstandingCarrier
    (← captureCarrier (LeaninQuic.ConnectionHandle.waitEstablished conn0))
    "loopback connection 0 established"
  let _ ← outstandingCarrier
    (← captureCarrier (LeaninQuic.ConnectionHandle.waitEstablished clientA))
    "loopback client A established"

  let clientB ← captureCarrier
    (LeaninQuic.Client.start (loopbackClientConfig clock serverAddr' (mintedCid 1)))
  let clientB ← outstandingCarrier clientB "loopback client B start"
  let accept1 ← captureCarrier (LeaninQuic.ServerHandle.acceptConnection server)
  let conn1 ← outstandingCarrier accept1 "loopback accept 1"
  let _ ← outstandingCarrier
    (← captureCarrier (LeaninQuic.ConnectionHandle.waitEstablished conn1))
    "loopback connection 1 established"
  let _ ← outstandingCarrier
    (← captureCarrier (LeaninQuic.ConnectionHandle.waitEstablished clientB))
    "loopback client B established"

  let obs0 ← liftIOC (LeaninQuic.ConnectionHandle.observation conn0)
  let obs1 ← liftIOC (LeaninQuic.ConnectionHandle.observation conn1)
  let obsA ← liftIOC (LeaninQuic.ConnectionHandle.observation clientA)
  let obsB ← liftIOC (LeaninQuic.ConnectionHandle.observation clientB)

  let _ ← outstandingCarrier
    (← captureCarrier (LeaninQuic.ConnectionHandle.shutdown clientA))
    "loopback client A shutdown"
  let _ ← outstandingCarrier
    (← captureCarrier (LeaninQuic.ConnectionHandle.shutdown clientB))
    "loopback client B shutdown"
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let closeResult ← liftIOC (pure closeServer)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkBool "server bound on loopback with a nonzero port"
        (addressIsLoopback serverAddr'),
      checkEq "loopback connection 0 established"
        Quic.Connection.Engine.Status.established obs0.status,
      checkEq "loopback connection 1 established"
        Quic.Connection.Engine.Status.established obs1.status,
      checkEq "loopback client A established"
        Quic.Connection.Engine.Status.established obsA.status,
      checkEq "loopback client B established"
        Quic.Connection.Engine.Status.established obsB.status,
      checkBool "loopback server connections completed handshake"
        (obs0.handshakeComplete && obs1.handshakeComplete),
      checkBool "loopback clients completed handshake"
        (obsA.handshakeComplete && obsB.handshakeComplete),
      checkBool "loopback connection 0 exchanged datagrams both ways"
        (obs0.datagramsSent > 0 && obs0.datagramsReceived > 0 &&
         obs0.bytesSent > 0 && obs0.bytesReceived > 0),
      checkBool "loopback connection 1 exchanged datagrams both ways"
        (obs1.datagramsSent > 0 && obs1.datagramsReceived > 0 &&
         obs1.bytesSent > 0 && obs1.bytesReceived > 0),
      checkEq "loopback server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeResult,
      checkEq "loopback virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "loopback harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "server-demux-loopback", cases := cases }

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

private def runAsyncScenario (name : String)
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

/-- Run the in-memory server demux scenario on a LeanIn carrier executor with a virtual clock. -/
def runServerDemuxCheck : IO CheckGroup :=
  runAsyncScenario "server-demux-network" networkProgram

/-- Run the real pinned LeanIn loopback server scenario with a virtual clock. -/
def runServerLoopbackCheck : IO CheckGroup :=
  runAsyncScenario "server-demux-loopback" loopbackProgram

/-- Server demultiplexing check groups: pure routing policy, in-memory two-client server, and
pinned LeanIn loopback server. -/
def serverDemuxGroups : IO (List CheckGroup) := do
  let pureGroup : CheckGroup :=
    { name := "server-demux-pure", cases := pureDemuxCases }
  let network ← runServerDemuxCheck
  let loopback ← runServerLoopbackCheck
  pure [pureGroup, network, loopback]

end ServerDemuxInternal

/-- Server demultiplexing check groups: pure routing policy and in-memory two-client server. -/
def serverDemuxGroups : IO (List CheckGroup) :=
  ServerDemuxInternal.serverDemuxGroups

end LeaninQuicCheck
