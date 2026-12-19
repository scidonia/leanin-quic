import QuicLeanin
import QuicLeaninCheck.Check
import QuicLeaninCheck.Crypto
import QuicLeaninCheck.Handshake
import LeanIn
import LeanIn.Net.Udp

/-!
# Slice 3 stream behavior contracts

Deterministic scenarios exercise the public `QuicLeanin` stream-handle surface: stream open
and accept, buffered write and flush, bounded read and peer FIN delivery, flow-control refusal
with retained buffer and retry, read-credit replenishment, idempotent local close, and stream
isolation across streams and connections. They use a private in-memory multi-endpoint bank with
the package's deterministic fake crypto and handshake seams and an explicit
`LeanIn.Runtime.HarnessClock`. No socket, wall clock, sleep, or external system is reached.
-/

namespace QuicLeaninCheck

namespace Slice3Internal

open QuicLeanin

private abbrev IOAsync := LeanIn.Task.EAsync IO.Error

private def bytesOf (text : String) : Quic.Bytes := text.toUTF8.toList

private def netErrorText : LeanIn.Net.Error → String
  | .connect message => s!"connect: {message}"
  | .dns message => s!"dns: {message}"
  | .deadline => "deadline"
  | .cancelled => "cancelled"
  | .busy => "busy"
  | .closed => "closed"
  | .io message => s!"io: {message}"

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

private def newStopTask : IO (LeanIn.Task.Task Unit) := do
  let cell ← LeanIn.Task.Join.new
  let token ← LeanIn.Task.Cancel.new
  pure (LeanIn.Task.Task.mk cell token)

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

private def isCarrierOk {α : Type} : Except CarrierError α → Bool
  | .ok _ => true
  | .error _ => false

private def isHandleClosedError {α : Type} : Except CarrierError α → Bool
  | .error .handleClosed => true
  | _ => false

private def matchesFlowControlExceeded {α : Type} : Except CarrierError α → Bool
  | .error (.engine (.stream .flowControlExceeded)) => true
  | _ => false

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
private def clientAddrExchange : Std.Net.SocketAddress := LeanIn.Runtime.loopback 55123
private def peerAddrExchange : Std.Net.SocketAddress := LeanIn.Runtime.loopback 4433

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

private def lowServerHandshakeConfig (serverCid : Quic.Bytes) :
    FakeHandshakeConfig :=
  { defaultFakeHandshakeConfig with
      serverTransportParameters := lowServerTransportParameters serverCid }

private def lowServerConfig (clock : LeanIn.Runtime.Clock) :
    ServerConfig FakeHandshakeSession :=
  { engineConfig :=
      { serverTemplate with
          localTransportParameters := lowServerTransportParameters (mintedCid 0) }
    crypto := fakeCrypto
    handshake := fakeHandshake (lowServerHandshakeConfig (mintedCid 0))
    clock := clock
    mintConnectionId := mintedCid
    bindAddr := serverAddr }

private def lowClientConfig (clock : LeanIn.Runtime.Clock)
    (localAddr : Std.Net.SocketAddress) : ClientConfig FakeHandshakeSession :=
  { engineConfig := clientEngineConfig
    crypto := fakeCrypto
    handshake := fakeHandshake (lowServerHandshakeConfig (mintedCid 0))
    clock := clock
    remoteAddr := serverAddr
    bindAddr := localAddr }

private def lowClientTransportParameters : Quic.TransportParameters :=
  { fakeClientTransportParameters with
      initialMaxData := some (varintOfNat 4)
      initialMaxStreamDataBidiRemote := some (varintOfNat 4) }

private def advertisedServerTransportParameters (serverCid : Quic.Bytes) :
    Quic.TransportParameters :=
  { fakeServerTransportParameters with initialSourceConnectionId := some serverCid }

private def readCreditHandshakeConfig : FakeHandshakeConfig :=
  { defaultFakeHandshakeConfig with
      clientTransportParameters := lowClientTransportParameters
      serverTransportParameters := advertisedServerTransportParameters (mintedCid 0) }

private def readCreditServerConfig (clock : LeanIn.Runtime.Clock) :
    ServerConfig FakeHandshakeSession :=
  { engineConfig :=
      { serverTemplate with
          localTransportParameters := advertisedServerTransportParameters (mintedCid 0) }
    crypto := fakeCrypto
    handshake := fakeHandshake readCreditHandshakeConfig
    clock := clock
    mintConnectionId := mintedCid
    bindAddr := serverAddr }

private def readCreditClientConfig (clock : LeanIn.Runtime.Clock)
    (localAddr : Std.Net.SocketAddress) : ClientConfig FakeHandshakeSession :=
  { engineConfig :=
      { clientEngineConfig with
          localTransportParameters := lowClientTransportParameters }
    crypto := fakeCrypto
    handshake := fakeHandshake readCreditHandshakeConfig
    clock := clock
    remoteAddr := serverAddr
    bindAddr := localAddr }

private def exchangeClientConfig (clock : LeanIn.Runtime.Clock) :
    ClientConfig FakeHandshakeSession :=
  { engineConfig := clientEngineConfig
    crypto := fakeCrypto
    handshake := fakeHandshakeDefault
    clock := clock
    remoteAddr := peerAddrExchange
    bindAddr := clientAddrExchange }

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

-- Scripted pure-engine peer fixture --------------------------------------------------------

private structure PeerRecordState where
  accepted : Option Nat := none
  read : ReadResult := .data [] false
  replied : Bool := false
  waiters : List (LeanIn.Task.Join Unit) := []

private structure PeerRecord where
  state : Std.Mutex PeerRecordState

private structure PeerSnapshot where
  accepted : Option Nat
  read : ReadResult
  replied : Bool
  deriving Repr, BEq

private def PeerRecord.new : IO PeerRecord := do
  pure { state := ← Std.Mutex.new ({} : PeerRecordState) }

private def PeerRecord.snapshot (record : PeerRecord) : IO PeerSnapshot :=
  record.state.atomically do
    let st ← get
    pure { accepted := st.accepted, read := st.read, replied := st.replied }

private def PeerRecord.setAccepted (record : PeerRecord) (value : Nat) : IOAsync Unit :=
  liftIOC (record.state.atomically do
    modify fun st => { st with accepted := some value })

private def PeerRecord.setRead (record : PeerRecord) (result : ReadResult) : IOAsync Unit :=
  liftIOC (record.state.atomically do
    modify fun st => { st with read := result })

private def PeerRecord.markReplied (record : PeerRecord) : IOAsync Unit := do
  let push ← getPush (ε := IO.Error)
  let waiters ← liftIOC (record.state.atomically do
    let st ← get
    set { st with replied := true, waiters := [] }
    pure st.waiters)
  for waiter in waiters do
    let _ ← liftIOC (LeanIn.Task.Join.resolveFirst? waiter push ())
    pure ()

private partial def PeerRecord.awaitReplied (record : PeerRecord) : IOAsync Unit := do
  let wake ← liftIOC (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let ready ← liftIOC (record.state.atomically do
    let st ← get
    if st.replied then pure true
    else
      set { st with waiters := st.waiters ++ [wake] }
      pure false)
  if ready then pure ()
  else do
    let _ ← awaitUnitJoin (ε := IO.Error) wake
    PeerRecord.awaitReplied record

private def exchangePeerSendEffects (endpoint : QuicLeanin.Endpoint)
    (actions : List Quic.Connection.Engine.Action) : IOAsync Unit := do
  for action in actions do
    match action with
    | .sendDatagram bytes =>
        let payload := ByteArray.mk bytes.toArray
        match ← captureNet (endpoint.sendTo payload clientAddrExchange) with
        | .ok () => pure ()
        | .error error =>
            throw (.userError s!"peer send failed: {netErrorText error}")
    | _ => pure ()

private def exchangePeerCompleteStream (endpoint : QuicLeanin.Endpoint)
    (record : PeerRecord) (now : Quic.Time)
    (driver : DriverState FakeHandshakeSession) (sid : Quic.StreamId) :
    IOAsync (DriverState FakeHandshakeSession) := do
  match Driver.step fakeCrypto fakeHandshakeDefault now driver (.readStream sid 32) with
  | .error error =>
      throw (.userError s!"peer read refused: {reprStr error}")
  | .ok (driverRead, effectsRead) =>
      exchangePeerSendEffects endpoint effectsRead.actions
      let readResult :=
        match effectsRead.streamData.find? (fun item => item.1 == sid) with
        | some (_, data, fin) => ReadResult.data data fin
        | none => ReadResult.data [] false
      PeerRecord.setRead record readResult
      match Driver.step fakeCrypto fakeHandshakeDefault now driverRead
          (.writeStream sid (bytesOf "response") true) with
      | .error error =>
          throw (.userError s!"peer write refused: {reprStr error}")
      | .ok (driverWrite, effectsWrite) =>
          exchangePeerSendEffects endpoint effectsWrite.actions
          PeerRecord.markReplied record
          pure driverWrite

private partial def exchangePeerLoop (endpoint : QuicLeanin.Endpoint)
    (clock : LeanIn.Runtime.Clock) (record : PeerRecord)
    (driver : DriverState FakeHandshakeSession)
    (acceptedSid : Option Quic.StreamId) (replied : Bool)
    (stop : LeanIn.Task.Task Unit) : IOAsync Unit := do
  let controls : LeanIn.Net.Udp.RecvFromControls :=
    { maxSize := 65536, stop := some stop }
  match ← captureNet (endpoint.recvFromWith? clock controls) with
  | .error .cancelled => pure ()
  | .error error =>
      throw (.userError s!"peer receive failed: {netErrorText error}")
  | .ok received =>
      let now ← liftIOC clock.now
      match Driver.step fakeCrypto fakeHandshakeDefault now driver
          (.receiveDatagram received.payload.toList) with
      | .error error =>
          throw (.userError s!"peer engine refused datagram: {reprStr error}")
      | .ok (driver1, effects1) =>
          exchangePeerSendEffects endpoint effects1.actions
          let (driver2, acceptedSid', replied') ←
            if replied then
              pure (driver1, acceptedSid, true)
            else
              match acceptedSid with
              | some sid => pure (driver1, some sid, false)
              | none =>
                  match driver1.state.acceptedStreams with
                  | [] => pure (driver1, none, false)
                  | sid :: _ =>
                      match Driver.step fakeCrypto fakeHandshakeDefault now driver1
                          .acceptStream with
                      | .error error =>
                          throw (.userError s!"peer accept refused: {reprStr error}")
                      | .ok (driverAcc, effectsAcc) =>
                          exchangePeerSendEffects endpoint effectsAcc.actions
                          let acceptedSid' :=
                            match effectsAcc.streamAccepted with
                            | sid2 :: _ => sid2
                            | [] => sid
                          PeerRecord.setAccepted record acceptedSid'.value
                          let driverDone ← exchangePeerCompleteStream endpoint record now
                            driverAcc acceptedSid'
                          pure (driverDone, some acceptedSid', true)
          exchangePeerLoop endpoint clock record driver2 acceptedSid' replied' stop

-- Scenario: open/accept, buffering, empty flush, and both directions -----------------------

private def openAcceptProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let server ← mustCarrier "server start"
    (QuicLeanin.Server.startWithEndpoint (serverConfig clock)
      (Bank.endpoint bank serverAddr))
  Bank.awaitParked bank serverAddr
  let acceptTask ← spawnCarrierTask (QuicLeanin.ServerHandle.acceptConnection server)
  let client ← mustCarrier "client start"
    (QuicLeanin.Client.startWithEndpoint
      (clientConfig clock clientAddrA (mintedCid 0))
      (Bank.endpoint bank clientAddrA))
  let connServer ← outstandingCarrier (← awaitCarrierTask acceptTask) "accept connection"
  let _ ← mustCarrier "server connection established"
    (QuicLeanin.ConnectionHandle.waitEstablished connServer)
  let _ ← mustCarrier "client established"
    (QuicLeanin.ConnectionHandle.waitEstablished client)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  -- Step 1: open bidi stream, check accessors, buffer a write.
  let cBidi ← mustCarrier "open bidi stream"
    (QuicLeanin.ConnectionHandle.openStream client .bidi)
  let kindBidi := QuicLeanin.StreamHandle.kind cBidi
  let closedBidi0 ← liftIOC (QuicLeanin.StreamHandle.closed cBidi)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let preWriteSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let preWriteObs ← liftIOC (QuicLeanin.ConnectionHandle.observation client)
  let writeBidi ← captureCarrier
    (QuicLeanin.StreamHandle.write cBidi (bytesOf "client-bidi"))
  let postWriteSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let postWriteObs ← liftIOC (QuicLeanin.ConnectionHandle.observation client)

  -- Step 2: flush to server, accept, read, reply from server, read at client.
  let serverPreFlush ← liftIOC (Bank.snapshot bank serverAddr)
  let flushBidi ← captureCarrier (QuicLeanin.StreamHandle.flush cBidi)
  let clientSnapAfterFlushBidi ← liftIOC (Bank.snapshot bank clientAddrA)
  Bank.awaitIdle bank serverAddr (serverPreFlush.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let sBidi ← mustCarrier "accept bidi stream"
    (QuicLeanin.ConnectionHandle.acceptStream connServer)
  let kindSBidi := QuicLeanin.StreamHandle.kind sBidi
  let idSBidi := QuicLeanin.StreamHandle.streamId sBidi
  let serverReadBidi ← mustCarrier "server read bidi"
    (QuicLeanin.StreamHandle.read sBidi 32)
  let _ ← mustCarrier "server write bidi reply"
    (QuicLeanin.StreamHandle.write sBidi (bytesOf "server-bidi"))
  let clientPreReply ← liftIOC (Bank.snapshot bank clientAddrA)
  let _ ← mustCarrier "server flush bidi reply"
    (QuicLeanin.StreamHandle.flush sBidi)
  Bank.awaitIdle bank clientAddrA (clientPreReply.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let clientReadBidi ← mustCarrier "client read bidi reply"
    (QuicLeanin.StreamHandle.read cBidi 32)

  -- Step 3: empty flush on the quiescent bidi stream sends nothing.
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let emptyBidiSnapBefore ← liftIOC (Bank.snapshot bank clientAddrA)
  let emptyBidiObsBefore ← liftIOC (QuicLeanin.ConnectionHandle.observation client)
  let emptyFlushBidi ← captureCarrier (QuicLeanin.StreamHandle.flush cBidi)
  let emptyBidiSnapAfter ← liftIOC (Bank.snapshot bank clientAddrA)
  let emptyBidiObsAfter ← liftIOC (QuicLeanin.ConnectionHandle.observation client)

  -- Step 4: client unidirectional stream with empty-flush bracket then data.
  let cUni ← mustCarrier "open client uni stream"
    (QuicLeanin.ConnectionHandle.openStream client .uni)
  let kindCUni := QuicLeanin.StreamHandle.kind cUni
  let idCUni := QuicLeanin.StreamHandle.streamId cUni
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let emptyUniSnapBefore ← liftIOC (Bank.snapshot bank clientAddrA)
  let emptyUniObsBefore ← liftIOC (QuicLeanin.ConnectionHandle.observation client)
  let emptyFlushUni ← captureCarrier (QuicLeanin.StreamHandle.flush cUni)
  let emptyUniSnapAfter ← liftIOC (Bank.snapshot bank clientAddrA)
  let emptyUniObsAfter ← liftIOC (QuicLeanin.ConnectionHandle.observation client)
  let _ ← mustCarrier "client uni write"
    (QuicLeanin.StreamHandle.write cUni (bytesOf "client-uni"))
  let serverPreUniFlush ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "client uni flush"
    (QuicLeanin.StreamHandle.flush cUni)
  Bank.awaitIdle bank serverAddr (serverPreUniFlush.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let sUni ← mustCarrier "server accept client uni stream"
    (QuicLeanin.ConnectionHandle.acceptStream connServer)
  let kindSUni := QuicLeanin.StreamHandle.kind sUni
  let idSUni := QuicLeanin.StreamHandle.streamId sUni
  let serverReadUni ← mustCarrier "server read client uni"
    (QuicLeanin.StreamHandle.read sUni 32)

  -- Step 5: server unidirectional stream accepted by the client.
  let sUniOut ← mustCarrier "server open uni stream"
    (QuicLeanin.ConnectionHandle.openStream connServer .uni)
  let kindSUniOut := QuicLeanin.StreamHandle.kind sUniOut
  let idSUniOut := QuicLeanin.StreamHandle.streamId sUniOut
  let _ ← mustCarrier "server uni write"
    (QuicLeanin.StreamHandle.write sUniOut (bytesOf "server-uni"))
  let clientPreUniIn ← liftIOC (Bank.snapshot bank clientAddrA)
  let _ ← mustCarrier "server uni flush"
    (QuicLeanin.StreamHandle.flush sUniOut)
  Bank.awaitIdle bank clientAddrA (clientPreUniIn.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let cUniIn ← mustCarrier "client accept server uni stream"
    (QuicLeanin.ConnectionHandle.acceptStream client)
  let kindCUniIn := QuicLeanin.StreamHandle.kind cUniIn
  let idCUniIn := QuicLeanin.StreamHandle.streamId cUniIn
  let clientReadUniIn ← mustCarrier "client read server uni"
    (QuicLeanin.StreamHandle.read cUniIn 32)

  -- Step 6: cleanup.
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let preCleanupServer ← liftIOC (Bank.snapshot bank serverAddr)
  let preCleanupClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let shutClient ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases : List CheckCase :=
    [ checkEq "bidi client handle kind is bidi" Quic.StreamType.bidi kindBidi,
      checkEq "bidi client handle starts open" false closedBidi0,
      checkEq "uni client handle kind is uni" Quic.StreamType.uni kindCUni,
      checkEq "bidi server handle kind is bidi" Quic.StreamType.bidi kindSBidi,
      checkEq "uni server accepted handle kind is uni" Quic.StreamType.uni kindSUni,
      checkEq "server-opened uni handle kind is uni" Quic.StreamType.uni kindSUniOut,
      checkEq "client-accepted server uni handle kind is uni" Quic.StreamType.uni kindCUniIn,
      checkEq "accepted bidi stream id equals opened bidi stream id" idSBidi
        (QuicLeanin.StreamHandle.streamId cBidi),
      checkEq "accepted client uni stream id equals opened id" idSUni idCUni,
      checkEq "accepted server uni stream id equals opened id" idCUniIn idSUniOut,
      checkBool "distinct local streams on one connection have distinct ids"
        ((QuicLeanin.StreamHandle.streamId cBidi).value != idCUni.value),
      checkEq "buffered write resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) writeBidi,
      checkEq "buffered write leaves client bytesSent unchanged"
        preWriteObs.bytesSent postWriteObs.bytesSent,
      checkEq "buffered write sends no datagram"
        preWriteSnap.sendLog.length postWriteSnap.sendLog.length,
      checkEq "non-empty flush resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) flushBidi,
      checkBool "non-empty flush sends a datagram"
        (clientSnapAfterFlushBidi.sendLog.length > preWriteSnap.sendLog.length),
      checkEq "server reads flushed bidi bytes without FIN"
        (ReadResult.data (bytesOf "client-bidi") false) serverReadBidi,
      checkEq "client reads server bidi reply without FIN"
        (ReadResult.data (bytesOf "server-bidi") false) clientReadBidi,
      checkEq "server reads client uni bytes without FIN"
        (ReadResult.data (bytesOf "client-uni") false) serverReadUni,
      checkEq "client reads server uni bytes without FIN"
        (ReadResult.data (bytesOf "server-uni") false) clientReadUniIn,
      checkEq "empty flush on bidi stream resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) emptyFlushBidi,
      checkEq "empty flush on uni stream resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) emptyFlushUni,
      checkEq "empty bidi flush sends no datagram"
        emptyBidiSnapBefore.sendLog.length emptyBidiSnapAfter.sendLog.length,
      checkEq "empty bidi flush leaves observation unchanged"
        emptyBidiObsBefore emptyBidiObsAfter,
      checkEq "empty uni flush sends no datagram"
        emptyUniSnapBefore.sendLog.length emptyUniSnapAfter.sendLog.length,
      checkEq "empty uni flush leaves observation unchanged"
        emptyUniObsBefore emptyUniObsAfter,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutClient,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "client endpoint closed exactly once" (1 : Nat) finalClient.closeCount,
      checkEq "server endpoint closed exactly once" (1 : Nat) finalServer.closeCount,
      checkBool "cleanup sends no further client or server datagrams"
        (finalClient.sendLog.length == preCleanupClient.sendLog.length &&
          finalServer.sendLog.length == preCleanupServer.sendLog.length &&
          finalClient.dataDelivered == preCleanupClient.dataDelivered &&
          finalServer.dataDelivered == preCleanupServer.dataDelivered),
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "slice3-stream-open-accept", cases := cases }

-- Scenario: scripted pure-engine peer sends FIN on a response ------------------------------

private def exchangeFinProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [clientAddrExchange, peerAddrExchange])
  let peerEndpoint := Bank.endpoint bank peerAddrExchange
  let (peerDriver, _) ←
    match Driver.create serverTemplate fakeCrypto fakeHandshakeDefault with
    | .error error => throw (.userError s!"peer create failed: {reprStr error}")
    | .ok result => pure result
  let peerRecord ← liftIOC PeerRecord.new
  let peerStop ← liftIOC newStopTask
  let peerTask ← LeanIn.Task.MonadAsync.spawn
    (exchangePeerLoop peerEndpoint clock peerRecord peerDriver none false peerStop)
  let client ← mustCarrier "client start"
    (QuicLeanin.Client.startWithEndpoint (exchangeClientConfig clock)
      (Bank.endpoint bank clientAddrExchange))
  let _ ← mustCarrier "client established"
    (QuicLeanin.ConnectionHandle.waitEstablished client)
  Bank.awaitAllParked bank [clientAddrExchange, peerAddrExchange]

  -- Step 2-3: open stream, check accessors, buffer a write.
  let s ← mustCarrier "open bidi stream"
    (QuicLeanin.ConnectionHandle.openStream client .bidi)
  let kindS := QuicLeanin.StreamHandle.kind s
  let closedS0 ← liftIOC (QuicLeanin.StreamHandle.closed s)
  let preWriteSnap ← liftIOC (Bank.snapshot bank clientAddrExchange)
  let preWriteObs ← liftIOC (QuicLeanin.ConnectionHandle.observation client)
  let writeS ← captureCarrier
    (QuicLeanin.StreamHandle.write s (bytesOf "abcdef"))
  let postWriteSnap ← liftIOC (Bank.snapshot bank clientAddrExchange)
  let postWriteObs ← liftIOC (QuicLeanin.ConnectionHandle.observation client)

  -- Step 4: flush to scripted peer, await its read and response with FIN.
  let flushS ← captureCarrier (QuicLeanin.StreamHandle.flush s)
  let postFlushSnap ← liftIOC (Bank.snapshot bank clientAddrExchange)
  PeerRecord.awaitReplied peerRecord
  Bank.awaitAllParked bank [clientAddrExchange, peerAddrExchange]
  let peerSnap ← liftIOC (PeerRecord.snapshot peerRecord)

  -- Step 5: bounded reads split the peer's response with FIN only on the final chunk.
  let read1 ← mustCarrier "client read chunk 1"
    (QuicLeanin.StreamHandle.read s 3)
  let read2 ← mustCarrier "client read chunk 2"
    (QuicLeanin.StreamHandle.read s 3)
  let read3 ← mustCarrier "client read final chunk"
    (QuicLeanin.StreamHandle.read s 16)
  let read0 ← mustCarrier "client read zero-byte bound after FIN"
    (QuicLeanin.StreamHandle.read s 0)

  -- Step 6: cleanup.
  Bank.awaitAllParked bank [clientAddrExchange, peerAddrExchange]
  let push ← getPush (ε := IO.Error)
  liftIOC (LeanIn.Task.Task.cancel peerStop push ())
  let _ ← LeanIn.Task.Async.await peerTask
  let shutClient ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown client)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrExchange)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases : List CheckCase :=
    [ checkEq "stream kind is bidi" Quic.StreamType.bidi kindS,
      checkEq "new stream handle is open" false closedS0,
      checkEq "buffered write resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) writeS,
      checkEq "buffered write leaves client observation unchanged"
        preWriteObs postWriteObs,
      checkEq "buffered write sends no datagram"
        preWriteSnap.sendLog.length postWriteSnap.sendLog.length,
      checkEq "flush resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) flushS,
      checkBool "flush sends a datagram to the peer"
        (postFlushSnap.sendLog.length > preWriteSnap.sendLog.length),
      checkEq "peer accepted stream id equals opened stream id"
        (some (QuicLeanin.StreamHandle.streamId s).value) peerSnap.accepted,
      checkEq "peer read result is the flushed bytes without FIN"
        (ReadResult.data (bytesOf "abcdef") false) peerSnap.read,
      checkEq "first bounded read returns prefix without FIN"
        (ReadResult.data (bytesOf "res") false) read1,
      checkEq "second bounded read returns middle without FIN"
        (ReadResult.data (bytesOf "pon") false) read2,
      checkEq "final bounded read returns remainder with FIN"
        (ReadResult.data (bytesOf "se") true) read3,
      checkEq "zero-byte bound after FIN returns empty without another FIN"
        (ReadResult.data [] false) read0,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutClient,
      checkEq "client endpoint closed exactly once" (1 : Nat) finalClient.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "slice3-stream-exchange-fin", cases := cases }

-- Scenario: write-credit refusal, retained buffer, and retry -------------------------------

private def flowControlRetryProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let server ← mustCarrier "server start"
    (QuicLeanin.Server.startWithEndpoint (lowServerConfig clock)
      (Bank.endpoint bank serverAddr))
  Bank.awaitParked bank serverAddr
  let acceptTask ← spawnCarrierTask (QuicLeanin.ServerHandle.acceptConnection server)
  let client ← mustCarrier "client start"
    (QuicLeanin.Client.startWithEndpoint
      (lowClientConfig clock clientAddrA)
      (Bank.endpoint bank clientAddrA))
  let connServer ← outstandingCarrier (← awaitCarrierTask acceptTask) "accept connection"
  let _ ← mustCarrier "server connection established"
    (QuicLeanin.ConnectionHandle.waitEstablished connServer)
  let _ ← mustCarrier "client established"
    (QuicLeanin.ConnectionHandle.waitEstablished client)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  -- Step 1: open stream, send the four bytes fitting the peer credit.
  let s ← mustCarrier "open bidi stream"
    (QuicLeanin.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write first four bytes"
    (QuicLeanin.StreamHandle.write s (bytesOf "abcd"))
  let serverPreFirstFlush ← liftIOC (Bank.snapshot bank serverAddr)
  let flush1 ← captureCarrier (QuicLeanin.StreamHandle.flush s)
  Bank.awaitIdle bank serverAddr (serverPreFirstFlush.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  -- Step 2: buffer four more bytes and observe the refused flush.
  let _ ← captureCarrier (QuicLeanin.StreamHandle.write s (bytesOf "efgh"))
  let preRefusedSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let preRefusedObs ← liftIOC (QuicLeanin.ConnectionHandle.observation client)
  let flush2 ← captureCarrier (QuicLeanin.StreamHandle.flush s)
  let postRefusedSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let postRefusedObs ← liftIOC (QuicLeanin.ConnectionHandle.observation client)

  -- Step 3: server accepts and reads the first four bytes, releasing read credit.
  let sSrv ← mustCarrier "server accept stream"
    (QuicLeanin.ConnectionHandle.acceptStream connServer)
  let preReadObs ← liftIOC (QuicLeanin.ConnectionHandle.observation client)
  let preReadClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let serverRead1 ← mustCarrier "server read first chunk"
    (QuicLeanin.StreamHandle.read sSrv 4)
  Bank.awaitIdle bank clientAddrA (preReadClientSnap.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let postCreditObs ← liftIOC (QuicLeanin.ConnectionHandle.observation client)

  -- Step 4: retry the retained second chunk and read it at the server.
  let preRetryServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let retryFlush ← captureCarrier (QuicLeanin.StreamHandle.flush s)
  Bank.awaitIdle bank serverAddr (preRetryServerSnap.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let serverRead2 ← mustCarrier "server read retried chunk"
    (QuicLeanin.StreamHandle.read sSrv 4)
  let serverRead0 ← mustCarrier "server zero-byte read after retried chunk"
    (QuicLeanin.StreamHandle.read sSrv 0)

  -- Step 5: cleanup.
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let shutClient ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases : List CheckCase :=
    [ checkEq "first flush resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) flush1,
      checkBool "second flush refuses typed flowControlExceeded"
        (matchesFlowControlExceeded flush2),
      checkEq "refused flush sends no datagram"
        preRefusedSnap.sendLog.length postRefusedSnap.sendLog.length,
      checkEq "refused flush leaves client observation unchanged"
        preRefusedObs postRefusedObs,
      checkEq "server reads accepted first chunk"
        (ReadResult.data (bytesOf "abcd") false) serverRead1,
      checkBool "credit update increases client bytesReceived"
        (postCreditObs.bytesReceived > preReadObs.bytesReceived),
      checkEq "retried flush resolves .ok () after credit"
        (Except.ok () : Except CarrierError Unit) retryFlush,
      checkEq "retained buffer bytes arrive on retry"
        (ReadResult.data (bytesOf "efgh") false) serverRead2,
      checkEq "zero-byte read after retry returns empty without FIN"
        (ReadResult.data [] false) serverRead0,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutClient,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "server endpoint closed exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "client endpoint closed exactly once" (1 : Nat) finalClient.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "slice3-stream-flow-control-retry", cases := cases }

-- Scenario: bounded read replenishes peer send credit ---------------------------------------

private def readCreditProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let server ← mustCarrier "server start"
    (QuicLeanin.Server.startWithEndpoint (readCreditServerConfig clock)
      (Bank.endpoint bank serverAddr))
  Bank.awaitParked bank serverAddr
  let acceptTask ← spawnCarrierTask (QuicLeanin.ServerHandle.acceptConnection server)
  let client ← mustCarrier "client start"
    (QuicLeanin.Client.startWithEndpoint
      (readCreditClientConfig clock clientAddrA)
      (Bank.endpoint bank clientAddrA))
  let connServer ← outstandingCarrier (← awaitCarrierTask acceptTask) "accept connection"
  let _ ← mustCarrier "server connection established"
    (QuicLeanin.ConnectionHandle.waitEstablished connServer)
  let _ ← mustCarrier "client established"
    (QuicLeanin.ConnectionHandle.waitEstablished client)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  -- Step 1: server opens stream, sends four bytes, buffers four more, observes refusal.
  let sSrv ← mustCarrier "server open bidi stream"
    (QuicLeanin.ConnectionHandle.openStream connServer .bidi)
  let _ ← mustCarrier "server write first four bytes"
    (QuicLeanin.StreamHandle.write sSrv (bytesOf "1234"))
  let clientPreFirstFlush ← liftIOC (Bank.snapshot bank clientAddrA)
  let flush1 ← captureCarrier (QuicLeanin.StreamHandle.flush sSrv)
  Bank.awaitIdle bank clientAddrA (clientPreFirstFlush.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let _ ← captureCarrier (QuicLeanin.StreamHandle.write sSrv (bytesOf "5678"))
  let preRefusedServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let preRefusedServerObs ← liftIOC (QuicLeanin.ConnectionHandle.observation connServer)
  let flush2 ← captureCarrier (QuicLeanin.StreamHandle.flush sSrv)
  let postRefusedServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let postRefusedServerObs ← liftIOC (QuicLeanin.ConnectionHandle.observation connServer)

  -- Step 2: client accepts and reads four bytes, emitting read-credit datagram.
  let cSrv ← mustCarrier "client accept stream"
    (QuicLeanin.ConnectionHandle.acceptStream client)
  let preReadClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let preReadServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let clientRead1 ← mustCarrier "client read first four bytes"
    (QuicLeanin.StreamHandle.read cSrv 4)
  Bank.awaitIdle bank serverAddr (preReadServerSnap.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let postReadClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)

  -- Step 3: retry server flush after credit and read the second chunk.
  let preRetryClientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let retryFlush ← captureCarrier (QuicLeanin.StreamHandle.flush sSrv)
  Bank.awaitIdle bank clientAddrA (preRetryClientSnap.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let clientRead2 ← mustCarrier "client read retried four bytes"
    (QuicLeanin.StreamHandle.read cSrv 4)
  let clientRead0 ← mustCarrier "client zero-byte read after retried chunk"
    (QuicLeanin.StreamHandle.read cSrv 0)

  -- Step 4: cleanup.
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let shutClient ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases : List CheckCase :=
    [ checkEq "first server flush resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) flush1,
      checkBool "second server flush refuses typed flowControlExceeded"
        (matchesFlowControlExceeded flush2),
      checkEq "refused server flush sends no datagram"
        preRefusedServerSnap.sendLog.length postRefusedServerSnap.sendLog.length,
      checkEq "refused server flush leaves server observation unchanged"
        preRefusedServerObs postRefusedServerObs,
      checkEq "client reads accepted first chunk"
        (ReadResult.data (bytesOf "1234") false) clientRead1,
      checkBool "client read emits a credit-update datagram"
        (postReadClientSnap.sendLog.length > preReadClientSnap.sendLog.length),
      checkEq "retried server flush resolves .ok () after credit"
        (Except.ok () : Except CarrierError Unit) retryFlush,
      checkEq "client reads retried chunk"
        (ReadResult.data (bytesOf "5678") false) clientRead2,
      checkEq "client zero-byte read returns empty without duplicate bytes"
        (ReadResult.data [] false) clientRead0,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutClient,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "server endpoint closed exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "client endpoint closed exactly once" (1 : Nat) finalClient.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "slice3-stream-read-credit", cases := cases }

-- Scenario: idempotent local close with typed refusals and usable peer ---------------------

private def localCloseProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let server ← mustCarrier "server start"
    (QuicLeanin.Server.startWithEndpoint (serverConfig clock)
      (Bank.endpoint bank serverAddr))
  Bank.awaitParked bank serverAddr
  let acceptTask ← spawnCarrierTask (QuicLeanin.ServerHandle.acceptConnection server)
  let client ← mustCarrier "client start"
    (QuicLeanin.Client.startWithEndpoint
      (clientConfig clock clientAddrA (mintedCid 0))
      (Bank.endpoint bank clientAddrA))
  let connServer ← outstandingCarrier (← awaitCarrierTask acceptTask) "accept connection"
  let _ ← mustCarrier "server connection established"
    (QuicLeanin.ConnectionHandle.waitEstablished connServer)
  let _ ← mustCarrier "client established"
    (QuicLeanin.ConnectionHandle.waitEstablished client)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  -- Step 1: exchange data so transport and read detector are active before close.
  let s ← mustCarrier "open bidi stream"
    (QuicLeanin.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write data"
    (QuicLeanin.StreamHandle.write s (bytesOf "data"))
  let serverPreData ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "flush data"
    (QuicLeanin.StreamHandle.flush s)
  Bank.awaitIdle bank serverAddr (serverPreData.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let sSrv ← mustCarrier "server accept stream"
    (QuicLeanin.ConnectionHandle.acceptStream connServer)
  let serverReadData ← mustCarrier "server read data"
    (QuicLeanin.StreamHandle.read sSrv 16)
  let serverRead0Before ← mustCarrier "server zero-byte read before close"
    (QuicLeanin.StreamHandle.read sSrv 0)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  -- Step 2: close twice on the client handle; peer and observations unchanged.
  let preCloseSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let preCloseClientObs ← liftIOC (QuicLeanin.ConnectionHandle.observation client)
  let preCloseServerObs ← liftIOC (QuicLeanin.ConnectionHandle.observation connServer)
  let close1 ← captureCarrier (QuicLeanin.StreamHandle.close s)
  let closed1 ← liftIOC (QuicLeanin.StreamHandle.closed s)
  let close2 ← captureCarrier (QuicLeanin.StreamHandle.close s)
  let closed2 ← liftIOC (QuicLeanin.StreamHandle.closed s)
  let postCloseSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let postCloseClientObs ← liftIOC (QuicLeanin.ConnectionHandle.observation client)
  let postCloseServerObs ← liftIOC (QuicLeanin.ConnectionHandle.observation connServer)

  -- Step 3: operations after close refuse with typed handleClosed and send nothing.
  let writeAfter ← captureCarrier
    (QuicLeanin.StreamHandle.write s (bytesOf "ignored"))
  let flushAfter ← captureCarrier (QuicLeanin.StreamHandle.flush s)
  let readAfter4 ← captureCarrier (QuicLeanin.StreamHandle.read s 4)
  let readAfter0 ← captureCarrier (QuicLeanin.StreamHandle.read s 0)
  let postRefusalSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let postRefusalClientObs ← liftIOC (QuicLeanin.ConnectionHandle.observation client)
  let postRefusalServerObs ← liftIOC (QuicLeanin.ConnectionHandle.observation connServer)

  -- Step 4: peer still reads no FIN/RESET/STOP and remains usable.
  let serverRead0After ← mustCarrier "server zero-byte read after client close"
    (QuicLeanin.StreamHandle.read sSrv 0)
  let serverClosed ← liftIOC (QuicLeanin.StreamHandle.closed sSrv)
  let serverWritePeer ← captureCarrier
    (QuicLeanin.StreamHandle.write sSrv (bytesOf "peer-still"))
  let clientPrePeerFlush ← liftIOC (Bank.snapshot bank clientAddrA)
  let serverFlushPeer ← captureCarrier (QuicLeanin.StreamHandle.flush sSrv)
  Bank.awaitIdle bank clientAddrA (clientPrePeerFlush.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let postPeerClientObs ← liftIOC (QuicLeanin.ConnectionHandle.observation client)

  -- Step 5: fresh server stream still reaches the client.
  let sSrv2 ← mustCarrier "server open fresh bidi stream"
    (QuicLeanin.ConnectionHandle.openStream connServer .bidi)
  let serverWriteFresh ← captureCarrier
    (QuicLeanin.StreamHandle.write sSrv2 (bytesOf "fresh"))
  let clientPreFreshFlush ← liftIOC (Bank.snapshot bank clientAddrA)
  let serverFlushFresh ← captureCarrier (QuicLeanin.StreamHandle.flush sSrv2)
  Bank.awaitIdle bank clientAddrA (clientPreFreshFlush.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let cFresh ← mustCarrier "client accept fresh stream"
    (QuicLeanin.ConnectionHandle.acceptStream client)
  let kindFresh := QuicLeanin.StreamHandle.kind cFresh
  let idFresh := QuicLeanin.StreamHandle.streamId cFresh
  let idSrv2 := QuicLeanin.StreamHandle.streamId sSrv2
  let freshRead ← mustCarrier "client read fresh stream"
    (QuicLeanin.StreamHandle.read cFresh 16)

  -- Step 6: cleanup.
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let shutClient ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddrA)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases : List CheckCase :=
    [ checkEq "server reads data before close"
        (ReadResult.data (bytesOf "data") false) serverReadData,
      checkEq "server zero-byte read reports no FIN before close"
        (ReadResult.data [] false) serverRead0Before,
      checkBool "control: transport and observations were active before close"
        (preCloseSnap.sendLog.length > 0 && preCloseClientObs.bytesSent > 0 &&
          preCloseServerObs.bytesReceived > 0),
      checkEq "first local close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) close1,
      checkEq "stream handle is closed after first close" true closed1,
      checkEq "second local close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) close2,
      checkEq "stream handle stays closed after second close" true closed2,
      checkEq "peer handle is not locally closed by client close" false serverClosed,
      checkEq "local close sends no datagram"
        preCloseSnap.sendLog.length postCloseSnap.sendLog.length,
      checkEq "local close leaves client observation unchanged"
        preCloseClientObs postCloseClientObs,
      checkEq "local close leaves server observation unchanged"
        preCloseServerObs postCloseServerObs,
      checkEq "write after close refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) writeAfter,
      checkEq "flush after close refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) flushAfter,
      checkEq "read 4 after close refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError ReadResult) readAfter4,
      checkEq "read 0 after close refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError ReadResult) readAfter0,
      checkEq "refused operations send no datagram"
        postCloseSnap.sendLog.length postRefusalSnap.sendLog.length,
      checkEq "refused operations leave client observation unchanged"
        postCloseClientObs postRefusalClientObs,
      checkEq "refused operations leave server observation unchanged"
        postCloseServerObs postRefusalServerObs,
      checkEq "server zero-byte read after client close sees no FIN/RESET/STOP"
        (ReadResult.data [] false) serverRead0After,
      checkEq "peer write resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) serverWritePeer,
      checkEq "peer flush resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) serverFlushPeer,
      checkBool "peer remains usable and client receives its bytes"
        (postPeerClientObs.bytesReceived > preCloseClientObs.bytesReceived),
      checkEq "fresh stream write resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) serverWriteFresh,
      checkEq "fresh stream flush resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) serverFlushFresh,
      checkEq "fresh accepted stream id equals server-opened id" idFresh idSrv2,
      checkEq "fresh accepted stream kind is bidi" Quic.StreamType.bidi kindFresh,
      checkEq "client reads fresh stream bytes"
        (ReadResult.data (bytesOf "fresh") false) freshRead,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutClient,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "server endpoint closed exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "client endpoint closed exactly once" (1 : Nat) finalClient.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "slice3-stream-local-close", cases := cases }

-- Scenario: stream isolation across streams and connections ---------------------------------

private def isolationProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA, clientAddrB])
  let server ← mustCarrier "server start"
    (QuicLeanin.Server.startWithEndpoint (serverConfig clock)
      (Bank.endpoint bank serverAddr))
  Bank.awaitParked bank serverAddr
  let acceptATask ← spawnCarrierTask (QuicLeanin.ServerHandle.acceptConnection server)
  let clientA ← mustCarrier "client A start"
    (QuicLeanin.Client.startWithEndpoint
      (clientConfig clock clientAddrA (mintedCid 0))
      (Bank.endpoint bank clientAddrA))
  let connA ← outstandingCarrier (← awaitCarrierTask acceptATask) "accept connection A"
  let _ ← mustCarrier "connection A established"
    (QuicLeanin.ConnectionHandle.waitEstablished connA)
  let _ ← mustCarrier "client A established"
    (QuicLeanin.ConnectionHandle.waitEstablished clientA)
  let acceptBTask ← spawnCarrierTask (QuicLeanin.ServerHandle.acceptConnection server)
  let clientB ← mustCarrier "client B start"
    (QuicLeanin.Client.startWithEndpoint
      (clientConfig clock clientAddrB (mintedCid 1))
      (Bank.endpoint bank clientAddrB))
  let connB ← outstandingCarrier (← awaitCarrierTask acceptBTask) "accept connection B"
  let _ ← mustCarrier "connection B established"
    (QuicLeanin.ConnectionHandle.waitEstablished connB)
  let _ ← mustCarrier "client B established"
    (QuicLeanin.ConnectionHandle.waitEstablished clientB)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]

  -- Step 1: open two A streams and one B stream, record ids/kinds/closed.
  let a1 ← mustCarrier "open A stream 1"
    (QuicLeanin.ConnectionHandle.openStream clientA .bidi)
  let a2 ← mustCarrier "open A stream 2"
    (QuicLeanin.ConnectionHandle.openStream clientA .bidi)
  let b1 ← mustCarrier "open B stream 1"
    (QuicLeanin.ConnectionHandle.openStream clientB .bidi)
  let kindA1 := QuicLeanin.StreamHandle.kind a1
  let kindA2 := QuicLeanin.StreamHandle.kind a2
  let kindB1 := QuicLeanin.StreamHandle.kind b1
  let closedA1 ← liftIOC (QuicLeanin.StreamHandle.closed a1)
  let closedA2 ← liftIOC (QuicLeanin.StreamHandle.closed a2)
  let closedB1 ← liftIOC (QuicLeanin.StreamHandle.closed b1)
  let idA1 := QuicLeanin.StreamHandle.streamId a1
  let idA2 := QuicLeanin.StreamHandle.streamId a2
  let idB1 := QuicLeanin.StreamHandle.streamId b1

  -- Step 2: write distinct payloads and flush all three streams.
  let _ ← captureCarrier (QuicLeanin.StreamHandle.write a1 (bytesOf "alpha"))
  let _ ← captureCarrier (QuicLeanin.StreamHandle.write a2 (bytesOf "beta"))
  let _ ← captureCarrier (QuicLeanin.StreamHandle.write b1 (bytesOf "gamma"))
  let serverPreFlush ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← captureCarrier (QuicLeanin.StreamHandle.flush a1)
  let _ ← captureCarrier (QuicLeanin.StreamHandle.flush a2)
  let _ ← captureCarrier (QuicLeanin.StreamHandle.flush b1)
  Bank.awaitIdle bank serverAddr (serverPreFlush.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]

  -- Step 3: server accepts and maps accepted handles to payloads by stream id.
  let sA1 ← mustCarrier "server accept A stream 1"
    (QuicLeanin.ConnectionHandle.acceptStream connA)
  let sA2 ← mustCarrier "server accept A stream 2"
    (QuicLeanin.ConnectionHandle.acceptStream connA)
  let sB1 ← mustCarrier "server accept B stream 1"
    (QuicLeanin.ConnectionHandle.acceptStream connB)
  let sidA1 := (QuicLeanin.StreamHandle.streamId sA1).value
  let sidA2 := (QuicLeanin.StreamHandle.streamId sA2).value
  let sidB1 := (QuicLeanin.StreamHandle.streamId sB1).value
  let kindSA1 := QuicLeanin.StreamHandle.kind sA1
  let kindSA2 := QuicLeanin.StreamHandle.kind sA2
  let kindSB1 := QuicLeanin.StreamHandle.kind sB1
  let readSA1 ← mustCarrier "server read A stream 1"
    (QuicLeanin.StreamHandle.read sA1 32)
  let readSA2 ← mustCarrier "server read A stream 2"
    (QuicLeanin.StreamHandle.read sA2 32)
  let readSB1 ← mustCarrier "server read B stream 1"
    (QuicLeanin.StreamHandle.read sB1 32)
  let connAReads : List (Nat × ReadResult) := [(sidA1, readSA1), (sidA2, readSA2)]
  let readForA1 :=
    (connAReads.find? (fun entry => entry.1 == idA1.value)).map (fun entry => entry.2)
  let readForA2 :=
    (connAReads.find? (fun entry => entry.1 == idA2.value)).map (fun entry => entry.2)

  -- Step 4: server replies mapped by stream id, then clients read their own replies.
  let handleForA (idValue : Nat) : Option QuicLeanin.StreamHandle :=
    if sidA1 == idValue then some sA1
    else if sidA2 == idValue then some sA2
    else none
  let replyToA (handle? : Option QuicLeanin.StreamHandle) (text : String) :
      IOAsync (Except CarrierError Unit) := do
    match handle? with
    | none => pure (.error .handleClosed)
    | some handle =>
        let _ ← captureCarrier (QuicLeanin.StreamHandle.write handle (bytesOf text))
        captureCarrier (QuicLeanin.StreamHandle.flush handle)
  let _ ← replyToA (handleForA idA1.value) "reply-alpha"
  let _ ← replyToA (handleForA idA2.value) "reply-beta"
  let _ ← captureCarrier (QuicLeanin.StreamHandle.write sB1 (bytesOf "reply-gamma"))
  let _ ← captureCarrier (QuicLeanin.StreamHandle.flush sB1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let replyA1 ← mustCarrier "client A read reply 1"
    (QuicLeanin.StreamHandle.read a1 32)
  let replyA2 ← mustCarrier "client A read reply 2"
    (QuicLeanin.StreamHandle.read a2 32)
  let replyB1 ← mustCarrier "client B read reply 1"
    (QuicLeanin.StreamHandle.read b1 32)

  -- Step 5: cleanup.
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let shutA ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown clientA)
  let shutB ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown clientB)
  let closeServer ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalA ← liftIOC (Bank.snapshot bank clientAddrA)
  let finalB ← liftIOC (Bank.snapshot bank clientAddrB)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let connAIdsValid :=
    sidA1 != sidA2 &&
      ((sidA1 == idA1.value && sidA2 == idA2.value) ||
        (sidA1 == idA2.value && sidA2 == idA1.value))

  let cases : List CheckCase :=
    [ checkEq "client A stream 1 kind is bidi" Quic.StreamType.bidi kindA1,
      checkEq "client A stream 2 kind is bidi" Quic.StreamType.bidi kindA2,
      checkEq "client B stream 1 kind is bidi" Quic.StreamType.bidi kindB1,
      checkEq "client A stream 1 starts open" false closedA1,
      checkEq "client A stream 2 starts open" false closedA2,
      checkEq "client B stream 1 starts open" false closedB1,
      checkBool "client A streams have distinct ids"
        (idA1.value != idA2.value),
      checkEq "client B first bidi stream id equals client A first bidi stream id"
        idB1.value idA1.value,
      checkBool "connection A accepted ids equal the two opened ids with no duplicates"
        connAIdsValid,
      checkEq "connection B accepted id equals client B opened id"
        sidB1 idB1.value,
      checkBool "accepted handles all report bidi kind"
        (QuicLeanin.StreamHandle.kind sA1 == .bidi &&
          QuicLeanin.StreamHandle.kind sA2 == .bidi &&
          QuicLeanin.StreamHandle.kind sB1 == .bidi &&
          kindSA1 == .bidi && kindSA2 == .bidi && kindSB1 == .bidi),
      checkEq "connection A handle for A1 id reads alpha"
        (some (ReadResult.data (bytesOf "alpha") false)) readForA1,
      checkEq "connection A handle for A2 id reads beta"
        (some (ReadResult.data (bytesOf "beta") false)) readForA2,
      checkEq "connection B accepted handle reads gamma"
        (ReadResult.data (bytesOf "gamma") false) readSB1,
      checkEq "client A stream 1 reads its own reply"
        (ReadResult.data (bytesOf "reply-alpha") false) replyA1,
      checkEq "client A stream 2 reads its own reply"
        (ReadResult.data (bytesOf "reply-beta") false) replyA2,
      checkEq "client B stream 1 reads its own reply"
        (ReadResult.data (bytesOf "reply-gamma") false) replyB1,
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
  pure { name := "slice3-stream-isolation", cases := cases }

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

/-- Run the Slice 3 stream behavior contract groups. -/
def slice3ContractGroups : IO (List CheckGroup) := do
  let openAccept ← runScenario "slice3-stream-open-accept" openAcceptProgram
  let exchangeFin ← runScenario "slice3-stream-exchange-fin" exchangeFinProgram
  let flowRetry ← runScenario "slice3-stream-flow-control-retry" flowControlRetryProgram
  let readCredit ← runScenario "slice3-stream-read-credit" readCreditProgram
  let localClose ← runScenario "slice3-stream-local-close" localCloseProgram
  let isolation ← runScenario "slice3-stream-isolation" isolationProgram
  pure [openAccept, exchangeFin, flowRetry, readCredit, localClose, isolation]

end Slice3Internal

/-- Slice 3 stream behavior contract groups. -/
def slice3ContractGroups : IO (List CheckGroup) :=
  Slice3Internal.slice3ContractGroups

end QuicLeaninCheck
