import LeaninQuic
import LeaninQuicCheck.Check
import LeaninQuicCheck.Crypto
import LeaninQuicCheck.Handshake
import LeanIn
import LeanIn.Net.Udp

/-!
# Stream handle checks

Deterministic checks for the public stream-handle surface of `LeaninQuic`: opaque
`StreamHandle` accessors, buffered `write`, `flush`, bounded `read`, idempotent local `close`,
bidi and uni stream open/accept on both client and server connections, flow-control refusal
retention and retry, FIN delivery from a scripted engine peer, stream isolation across streams
and connections, and the pinned LeanIn loopback path.
-/

namespace LeaninQuicCheck

namespace StreamsInternal

open LeaninQuic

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

private def expectCarrierError {α : Type} (label : String)
    (action : LeanIn.Task.EAsync CarrierError α) : IOAsync CarrierError := do
  match ← captureCarrier action with
  | .error error => pure error
  | .ok _ => throw (.userError s!"{label}: expected a typed error, observed success")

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

private def varintOfNat (n : Nat) : Quic.Varint :=
  match Quic.Varint.ofNat? n with
  | .ok value => value
  | .error _ => ⟨0, by decide⟩

private def lowServerTransportParameters (serverCid : Quic.Bytes) :
    Quic.TransportParameters :=
  { fakeServerTransportParameters with
      initialSourceConnectionId := some serverCid
      initialMaxData := some (varintOfNat 4)
      initialMaxStreamDataBidiLocal := some (varintOfNat 4)
      initialMaxStreamDataBidiRemote := some (varintOfNat 4)
      initialMaxStreamDataUni := some (varintOfNat 4) }

private def lowServerEngineConfig (serverCid : Quic.Bytes) :
    Quic.Connection.Engine.Config :=
  { serverTemplate with
      localTransportParameters := lowServerTransportParameters serverCid }

private def lowHandshake (serverCid : Quic.Bytes) : Quic.Handshake FakeHandshakeSession :=
  fakeHandshake
    { defaultFakeHandshakeConfig with
        serverTransportParameters := lowServerTransportParameters serverCid }

private def lowServerConfig (clock : LeanIn.Runtime.Clock) :
    ServerConfig FakeHandshakeSession :=
  { engineConfig := lowServerEngineConfig (mintedCid 0)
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

-- In-memory datagram bank ----------------------------------------------------------------

private structure RecvCall where
  id : Nat := 0
  parked : Bool := false
  outcome : String := "pending"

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
        pure ({ sendLog := [], sentBytes := 0, closeCount := 0,
                dataDelivered := 0, parked := false } : EndpointSnapshot)
    | some state =>
        pure ({ sendLog := state.sendLog
                sentBytes := state.sentBytes
                closeCount := state.closeCount
                dataDelivered := state.dataDelivered
                parked := state.parked } : EndpointSnapshot)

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
                    calls := markCallOutcome callId "data" st.calls })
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
          let outcome : String :=
            match result with
            | .ok _ => "data"
            | .error .cancelled => "cancelled"
            | .error .deadline => "deadline"
            | .error _ => "cancelled"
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

private def addressIsLoopback (address : Std.Net.SocketAddress) : Bool :=
  match address with
  | .v4 v4 =>
      let octets := v4.addr.octets
      octets[0]! == 127 && octets[1]! == 0 && octets[2]! == 0 && octets[3]! == 1
        && v4.port.toNat != 0
  | .v6 _ => false

-- Exchange group -----------------------------------------------------------------------

private def exchangeProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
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

  -- Bidirectional stream: buffered write, flush, bounded read, reply both ways.
  let bidi ← mustCarrier "open bidi stream"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let bidiClosedInitial ← liftIOC (LeaninQuic.StreamHandle.closed bidi)
  let clientSnapBeforeEmpty ← liftIOC (Bank.snapshot bank clientAddrA)
  let emptyFlush ← captureCarrier (LeaninQuic.StreamHandle.flush bidi)
  let clientSnapAfterEmpty ← liftIOC (Bank.snapshot bank clientAddrA)
  let obsBeforeWrite ← liftIOC (LeaninQuic.ConnectionHandle.observation client)
  let _ ← mustCarrier "buffer bidi write"
    (LeaninQuic.StreamHandle.write bidi (bytesOf "abcdef"))
  let obsAfterWrite ← liftIOC (LeaninQuic.ConnectionHandle.observation client)
  let snapAfterWrite ← liftIOC (Bank.snapshot bank clientAddrA)
  let _ ← mustCarrier "flush bidi write" (LeaninQuic.StreamHandle.flush bidi)
  let serverBidi ← mustCarrier "accept bidi stream"
    (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let serverObsBeforeReads ← liftIOC
    (LeaninQuic.ConnectionHandle.observation serverConn)
  let readChunk1 ← mustCarrier "server read chunk 1"
    (LeaninQuic.StreamHandle.read serverBidi 2)
  let readChunk2 ← mustCarrier "server read chunk 2"
    (LeaninQuic.StreamHandle.read serverBidi 3)
  let readChunk3 ← mustCarrier "server read chunk 3"
    (LeaninQuic.StreamHandle.read serverBidi 10)
  let serverObsAfterReads ← liftIOC
    (LeaninQuic.ConnectionHandle.observation serverConn)
  let _ ← mustCarrier "server reply write"
    (LeaninQuic.StreamHandle.write serverBidi (bytesOf "reply"))
  let _ ← mustCarrier "server reply flush"
    (LeaninQuic.StreamHandle.flush serverBidi)
  let clientReply ← mustCarrier "client read reply"
    (LeaninQuic.StreamHandle.read bidi 10)

  -- Client-initiated unidirectional stream.
  let clientUni ← mustCarrier "open client uni stream"
    (LeaninQuic.ConnectionHandle.openStream client .uni)
  let _ ← mustCarrier "client uni write"
    (LeaninQuic.StreamHandle.write clientUni (bytesOf "up"))
  let _ ← mustCarrier "client uni flush"
    (LeaninQuic.StreamHandle.flush clientUni)
  let serverUni ← mustCarrier "accept client uni stream"
    (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let uniData ← mustCarrier "server read uni"
    (LeaninQuic.StreamHandle.read serverUni 10)
  let _ ← mustCarrier "server uni write buffer"
    (LeaninQuic.StreamHandle.write serverUni (bytesOf "nope"))
  let uniWriteRefusal ← expectCarrierError "server uni flush refused"
    (LeaninQuic.StreamHandle.flush serverUni)

  -- Server-initiated unidirectional stream.
  let serverUni2 ← mustCarrier "server open uni stream"
    (LeaninQuic.ConnectionHandle.openStream serverConn .uni)
  let _ ← mustCarrier "server uni2 write"
    (LeaninQuic.StreamHandle.write serverUni2 (bytesOf "down"))
  let _ ← mustCarrier "server uni2 flush"
    (LeaninQuic.StreamHandle.flush serverUni2)
  let clientUni2 ← mustCarrier "client accept server uni stream"
    (LeaninQuic.ConnectionHandle.acceptStream client)
  let clientUni2Data ← mustCarrier "client read server uni"
    (LeaninQuic.StreamHandle.read clientUni2 10)
  let clientUni2Closed ← liftIOC (LeaninQuic.StreamHandle.closed clientUni2)

  let shutdownResult ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "bidi stream id is 0" (0 : Nat) (StreamHandle.streamId bidi).value,
      checkEq "bidi stream kind is bidi" Quic.StreamType.bidi (StreamHandle.kind bidi),
      checkEq "new stream handle is open" false bidiClosedInitial,
      checkEq "empty flush resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) emptyFlush,
      checkEq "empty flush sends no datagram"
        clientSnapBeforeEmpty.sendLog.length clientSnapAfterEmpty.sendLog.length,
      checkEq "buffered write leaves connection bytesSent unchanged"
        obsBeforeWrite.bytesSent obsAfterWrite.bytesSent,
      checkEq "buffered write sends no datagram"
        clientSnapBeforeEmpty.sendLog.length snapAfterWrite.sendLog.length,
      checkEq "accepted bidi stream has client stream id"
        (StreamHandle.streamId bidi).value (StreamHandle.streamId serverBidi).value,
      checkEq "accepted bidi stream keeps bidi kind"
        Quic.StreamType.bidi (StreamHandle.kind serverBidi),
      checkEq "bounded read 1 returns two bytes without FIN"
        (ReadResult.data (bytesOf "ab") false) readChunk1,
      checkEq "bounded read 2 returns three bytes without FIN"
        (ReadResult.data (bytesOf "cde") false) readChunk2,
      checkEq "bounded read 3 returns remainder without FIN"
        (ReadResult.data (bytesOf "f") false) readChunk3,
      checkBool "read commands replenish receive credit by sending datagrams"
        (serverObsAfterReads.bytesSent > serverObsBeforeReads.bytesSent),
      checkEq "peer reply is observable on the bidi stream"
        (ReadResult.data (bytesOf "reply") false) clientReply,
      checkEq "client uni stream id is 2" (2 : Nat) (StreamHandle.streamId clientUni).value,
      checkEq "client uni stream kind is uni" Quic.StreamType.uni
        (StreamHandle.kind clientUni),
      checkEq "accepted client uni stream has same id"
        (StreamHandle.streamId clientUni).value (StreamHandle.streamId serverUni).value,
      checkEq "server reads client uni bytes"
        (ReadResult.data (bytesOf "up") false) uniData,
      checkEq "flush on receive-only uni stream is an engine refusal"
        (CarrierError.engine (.stream .invalidTransition)) uniWriteRefusal,
      checkEq "server-initiated uni stream id is 3" (3 : Nat)
        (StreamHandle.streamId serverUni2).value,
      checkEq "accepted server uni stream has same id"
        (StreamHandle.streamId serverUni2).value (StreamHandle.streamId clientUni2).value,
      checkEq "client reads server uni bytes"
        (ReadResult.data (bytesOf "down") false) clientUni2Data,
      checkEq "client uni handle is open" false clientUni2Closed,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownResult,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "stream-inmemory-exchange", cases := cases }

-- Flow-control retention and retry group -------------------------------------------------

private def bufferRetryProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let server ← mustCarrier "server start"
    (LeaninQuic.Server.startWithEndpoint (lowServerConfig clock)
      (Bank.endpoint bank serverAddr))
  let client ← mustCarrier "client start"
    (LeaninQuic.Client.startWithEndpoint
      (lowClientConfig clock clientAddrA (mintedCid 0))
      (Bank.endpoint bank clientAddrA))
  let serverConn ← mustCarrier "accept connection"
    (LeaninQuic.ServerHandle.acceptConnection server)
  let _ ← mustCarrier "server connection established"
    (LeaninQuic.ConnectionHandle.waitEstablished serverConn)
  let _ ← mustCarrier "client established"
    (LeaninQuic.ConnectionHandle.waitEstablished client)

  let stream ← mustCarrier "open bidi stream"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write first four bytes"
    (LeaninQuic.StreamHandle.write stream (bytesOf "abcd"))
  let _ ← mustCarrier "flush first four bytes"
    (LeaninQuic.StreamHandle.flush stream)
  let _ ← mustCarrier "write second four bytes locally"
    (LeaninQuic.StreamHandle.write stream (bytesOf "efgh"))
  let refused ← expectCarrierError "flush over peer credit refused"
    (LeaninQuic.StreamHandle.flush stream)

  let serverStream ← mustCarrier "accept stream"
    (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let clientBeforeCredit ← liftIOC (Bank.snapshot bank clientAddrA)
  let firstRead ← mustCarrier "server reads first four bytes"
    (LeaninQuic.StreamHandle.read serverStream 4)
  let _ ← Bank.awaitIdle bank clientAddrA (clientBeforeCredit.dataDelivered + 1)
  let retryFlush ← captureCarrier (LeaninQuic.StreamHandle.flush stream)
  let secondRead ← mustCarrier "server reads retried bytes"
    (LeaninQuic.StreamHandle.read serverStream 4)

  let shutdownResult ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "credit refusal is typed flowControlExceeded"
        (CarrierError.engine (.stream .flowControlExceeded)) refused,
      checkEq "server reads accepted first chunk"
        (ReadResult.data (bytesOf "abcd") false) firstRead,
      checkEq "retried flush succeeds after credit update"
        (Except.ok () : Except CarrierError Unit) retryFlush,
      checkEq "retained buffer bytes arrive on retry"
        (ReadResult.data (bytesOf "efgh") false) secondRead,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownResult,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "stream-flow-control-retry", cases := cases }

-- Scripted peer FIN delivery group -------------------------------------------------------

private structure FinPeerState where
  replied : Bool := false

private partial def finPeerSendEffects (endpoint : Endpoint)
    (actions : List Quic.Connection.Engine.Action) : IOAsync Unit := do
  match actions with
  | [] => pure ()
  | action :: rest =>
      match action with
      | .sendDatagram bytes =>
          let payload := ByteArray.mk bytes.toArray
          match ← captureNet (endpoint.sendTo payload clientAddrA) with
          | .ok () => pure ()
          | .error error => throw (.userError s!"peer send failed: {netErrorText error}")
      | _ => pure ()
      finPeerSendEffects endpoint rest

private partial def finPeerAfterReceive (endpoint : Endpoint)
    (driver : DriverState FakeHandshakeSession) (state : FinPeerState)
    (now : Quic.Time) :
    IOAsync (DriverState FakeHandshakeSession × FinPeerState) := do
  if state.replied then
    pure (driver, state)
  else
    match driver.state.acceptedStreams with
    | [] => pure (driver, state)
    | sid :: _ =>
        match Driver.step fakeCrypto fakeHandshakeDefault now driver .acceptStream with
        | .error error =>
            throw (.userError s!"peer accept refused: {reprStr error}")
        | .ok (driver1, effects1) =>
            finPeerSendEffects endpoint effects1.actions
            match Driver.step fakeCrypto fakeHandshakeDefault now driver1
                (.readStream sid 1024) with
            | .error error =>
                throw (.userError s!"peer read refused: {reprStr error}")
            | .ok (driver2, effects2) =>
                finPeerSendEffects endpoint effects2.actions
                match Driver.step fakeCrypto fakeHandshakeDefault now driver2
                    (.writeStream sid (bytesOf "response") true) with
                | .error error =>
                    throw (.userError s!"peer write refused: {reprStr error}")
                | .ok (driver3, effects3) =>
                    finPeerSendEffects endpoint effects3.actions
                    pure (driver3, { state with replied := true })

private partial def finPeerLoop (endpoint : Endpoint)
    (clock : LeanIn.Runtime.Clock)
    (driver : DriverState FakeHandshakeSession) (state : FinPeerState)
    (stop : LeanIn.Task.Task Unit) : IOAsync Unit := do
  let controls : LeanIn.Net.Udp.RecvFromControls :=
    { maxSize := 65536, stop := some stop }
  match ← captureNet (endpoint.recvFromWith? clock controls) with
  | .ok received =>
      let bytes := received.payload.toList
      let now ← liftIOC clock.now
      match Driver.step fakeCrypto fakeHandshakeDefault now driver (.receiveDatagram bytes) with
      | .error error =>
          throw (.userError s!"peer engine refused datagram: {reprStr error}")
      | .ok (driver', effects) =>
          finPeerSendEffects endpoint effects.actions
          let (driver'', state') ← finPeerAfterReceive endpoint driver' state now
          finPeerLoop endpoint clock driver'' state' stop
  | .error .cancelled => pure ()
  | .error error =>
      throw (.userError s!"peer receive failed: {netErrorText error}")

private def finProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let peerEndpoint := Bank.endpoint bank serverAddr
  let (peerDriver, _) ←
    match Driver.create serverTemplate fakeCrypto fakeHandshakeDefault
        (some clientAddrA) with
    | .error error => throw (.userError s!"peer create failed: {reprStr error}")
    | .ok result => pure result
  let peerStop ← liftIOC newStopTask
  let peerTask ← LeanIn.Task.MonadAsync.spawn
    (finPeerLoop peerEndpoint clock peerDriver {} peerStop)
  let client ← mustCarrier "client start"
    (LeaninQuic.Client.startWithEndpoint
      (clientConfig clock clientAddrA fakeServerScid)
      (Bank.endpoint bank clientAddrA))
  let _ ← mustCarrier "client established"
    (LeaninQuic.ConnectionHandle.waitEstablished client)
  let stream ← mustCarrier "open stream"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write request"
    (LeaninQuic.StreamHandle.write stream (bytesOf "ping"))
  let _ ← mustCarrier "flush request"
    (LeaninQuic.StreamHandle.flush stream)
  let chunk1 ← mustCarrier "read first bounded chunk"
    (LeaninQuic.StreamHandle.read stream 3)
  let chunk2 ← mustCarrier "read second bounded chunk"
    (LeaninQuic.StreamHandle.read stream 3)
  let chunk3 ← mustCarrier "read final chunk with FIN"
    (LeaninQuic.StreamHandle.read stream 100)
  let afterFin ← mustCarrier "read zero-byte bound after FIN"
    (LeaninQuic.StreamHandle.read stream 0)

  let push ← getPush (ε := IO.Error)
  liftIOC (LeanIn.Task.Task.cancel peerStop push ())
  let _ ← LeanIn.Task.Async.await peerTask
  let shutdownResult ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown client)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "first bounded read returns prefix without FIN"
        (ReadResult.data (bytesOf "res") false) chunk1,
      checkEq "second bounded read returns middle without FIN"
        (ReadResult.data (bytesOf "pon") false) chunk2,
      checkEq "final bounded read returns remainder with FIN"
        (ReadResult.data (bytesOf "se") true) chunk3,
      checkEq "zero-byte read after FIN is empty without a second FIN"
        (ReadResult.data [] false) afterFin,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownResult,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "stream-read-fin", cases := cases }

-- Stream and connection isolation group --------------------------------------------------

private def isolationProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA, clientAddrB])
  let server ← mustCarrier "server start"
    (LeaninQuic.Server.startWithEndpoint (serverConfig clock)
      (Bank.endpoint bank serverAddr))
  let clientA ← mustCarrier "client A start"
    (LeaninQuic.Client.startWithEndpoint
      (clientConfig clock clientAddrA (mintedCid 0))
      (Bank.endpoint bank clientAddrA))
  let connA ← mustCarrier "accept connection A"
    (LeaninQuic.ServerHandle.acceptConnection server)
  let _ ← mustCarrier "connection A established"
    (LeaninQuic.ConnectionHandle.waitEstablished connA)
  let _ ← mustCarrier "client A established"
    (LeaninQuic.ConnectionHandle.waitEstablished clientA)
  let clientB ← mustCarrier "client B start"
    (LeaninQuic.Client.startWithEndpoint
      (clientConfig clock clientAddrB (mintedCid 1))
      (Bank.endpoint bank clientAddrB))
  let connB ← mustCarrier "accept connection B"
    (LeaninQuic.ServerHandle.acceptConnection server)
  let _ ← mustCarrier "connection B established"
    (LeaninQuic.ConnectionHandle.waitEstablished connB)
  let _ ← mustCarrier "client B established"
    (LeaninQuic.ConnectionHandle.waitEstablished clientB)

  let a1 ← mustCarrier "open A stream 1"
    (LeaninQuic.ConnectionHandle.openStream clientA .bidi)
  let a2 ← mustCarrier "open A stream 2"
    (LeaninQuic.ConnectionHandle.openStream clientA .bidi)
  let b1 ← mustCarrier "open B stream 1"
    (LeaninQuic.ConnectionHandle.openStream clientB .bidi)
  let _ ← mustCarrier "write A1" (LeaninQuic.StreamHandle.write a1 (bytesOf "alpha"))
  let _ ← mustCarrier "write A2" (LeaninQuic.StreamHandle.write a2 (bytesOf "beta"))
  let _ ← mustCarrier "write B1" (LeaninQuic.StreamHandle.write b1 (bytesOf "gamma"))
  let _ ← mustCarrier "flush A1" (LeaninQuic.StreamHandle.flush a1)
  let _ ← mustCarrier "flush A2" (LeaninQuic.StreamHandle.flush a2)
  let _ ← mustCarrier "flush B1" (LeaninQuic.StreamHandle.flush b1)

  let aServer1 ← mustCarrier "accept A server stream 1"
    (LeaninQuic.ConnectionHandle.acceptStream connA)
  let aServer2 ← mustCarrier "accept A server stream 2"
    (LeaninQuic.ConnectionHandle.acceptStream connA)
  let bServer1 ← mustCarrier "accept B server stream 1"
    (LeaninQuic.ConnectionHandle.acceptStream connB)
  let aServer1Data ← mustCarrier "read A server stream 1"
    (LeaninQuic.StreamHandle.read aServer1 16)
  let aServer2Data ← mustCarrier "read A server stream 2"
    (LeaninQuic.StreamHandle.read aServer2 16)
  let bServer1Data ← mustCarrier "read B server stream 1"
    (LeaninQuic.StreamHandle.read bServer1 16)

  let aServer1Id := (StreamHandle.streamId aServer1).value
  let aServer2Id := (StreamHandle.streamId aServer2).value
  let bServer1Id := (StreamHandle.streamId bServer1).value
  let aMap : List (Nat × ReadResult) :=
    if aServer1Id == 0 then
      [(0, aServer1Data), (4, aServer2Data)]
    else
      [(0, aServer2Data), (4, aServer1Data)]
  let _ ← mustCarrier "server reply A1"
    (LeaninQuic.StreamHandle.write aServer1 (bytesOf "rA1"))
  let _ ← mustCarrier "server reply A2"
    (LeaninQuic.StreamHandle.write aServer2 (bytesOf "rA2"))
  let _ ← mustCarrier "server reply B1"
    (LeaninQuic.StreamHandle.write bServer1 (bytesOf "rB1"))
  let _ ← mustCarrier "flush server A1" (LeaninQuic.StreamHandle.flush aServer1)
  let _ ← mustCarrier "flush server A2" (LeaninQuic.StreamHandle.flush aServer2)
  let _ ← mustCarrier "flush server B1" (LeaninQuic.StreamHandle.flush bServer1)
  let aReply1 ← mustCarrier "read A reply 1" (LeaninQuic.StreamHandle.read a1 16)
  let aReply2 ← mustCarrier "read A reply 2" (LeaninQuic.StreamHandle.read a2 16)
  let bReply1 ← mustCarrier "read B reply 1" (LeaninQuic.StreamHandle.read b1 16)

  let shutdownA ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown clientA)
  let shutdownB ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown clientB)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "client A stream ids differ" false
        ((StreamHandle.streamId a1).value == (StreamHandle.streamId a2).value),
      checkEq "connection A accepted streams map to A payloads"
        [((0 : Nat), ReadResult.data (bytesOf "alpha") false),
         ((4 : Nat), ReadResult.data (bytesOf "beta") false)] aMap,
      checkBool "connection A accepted only A-initiated stream ids"
        ((aServer1Id == 0 && aServer2Id == 4) ||
          (aServer1Id == 4 && aServer2Id == 0)),
      checkEq "connection B stream has B stream id" (0 : Nat) bServer1Id,
      checkEq "connection B accepted stream carries only B payload"
        (ReadResult.data (bytesOf "gamma") false) bServer1Data,
      checkEq "client A stream 1 gets its own reply"
        (ReadResult.data (bytesOf "rA1") false) aReply1,
      checkEq "client A stream 2 gets its own reply"
        (ReadResult.data (bytesOf "rA2") false) aReply2,
      checkEq "client B stream gets its own reply"
        (ReadResult.data (bytesOf "rB1") false) bReply1,
      checkEq "client A shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownA,
      checkEq "client B shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownB,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "stream-isolation", cases := cases }

-- Local close group ---------------------------------------------------------------------

private def localCloseProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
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
  let stream ← mustCarrier "open stream"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write data"
    (LeaninQuic.StreamHandle.write stream (bytesOf "data"))
  let _ ← mustCarrier "flush data"
    (LeaninQuic.StreamHandle.flush stream)
  let serverStream ← mustCarrier "accept stream"
    (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let serverRead ← mustCarrier "server read data"
    (LeaninQuic.StreamHandle.read serverStream 16)
  let preCheck ← mustCarrier "server zero-bound read before close"
    (LeaninQuic.StreamHandle.read serverStream 0)

  let clientSnapBeforeClose ← liftIOC (Bank.snapshot bank clientAddrA)
  let clientObsBeforeClose ← liftIOC (LeaninQuic.ConnectionHandle.observation client)
  let serverObsBeforeClose ← liftIOC
    (LeaninQuic.ConnectionHandle.observation serverConn)
  let close1 ← captureCarrier (LeaninQuic.StreamHandle.close stream)
  let closed1 ← liftIOC (LeaninQuic.StreamHandle.closed stream)
  let close2 ← captureCarrier (LeaninQuic.StreamHandle.close stream)
  let closed2 ← liftIOC (LeaninQuic.StreamHandle.closed stream)
  let snapAfterClose ← liftIOC (Bank.snapshot bank clientAddrA)
  let obsAfterClose ← liftIOC (LeaninQuic.ConnectionHandle.observation client)
  let serverObsAfterClose ← liftIOC
    (LeaninQuic.ConnectionHandle.observation serverConn)

  let writeRefusal ← expectCarrierError "write after close"
    (LeaninQuic.StreamHandle.write stream (bytesOf "ignored"))
  let flushRefusal ← expectCarrierError "flush after close"
    (LeaninQuic.StreamHandle.flush stream)
  let readRefusal ← expectCarrierError "read after close"
    (LeaninQuic.StreamHandle.read stream 4)
  let snapAfterRefusals ← liftIOC (Bank.snapshot bank clientAddrA)

  let serverAfterClose ← mustCarrier "server zero-bound read after client close"
    (LeaninQuic.StreamHandle.read serverStream 0)
  let clientBeforeAfterData ← liftIOC (Bank.snapshot bank clientAddrA)
  let _ ← mustCarrier "server writes after client local close"
    (LeaninQuic.StreamHandle.write serverStream (bytesOf "after"))
  let _ ← mustCarrier "server flush after client local close"
    (LeaninQuic.StreamHandle.flush serverStream)
  let _ ← Bank.awaitIdle bank clientAddrA
    (clientBeforeAfterData.dataDelivered + 1)
  let clientObsAfterServerWrite ← liftIOC
    (LeaninQuic.ConnectionHandle.observation client)

  let shutdownResult ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "server reads data before close"
        (ReadResult.data (bytesOf "data") false) serverRead,
      checkEq "zero-bound read reports no FIN before close"
        (ReadResult.data [] false) preCheck,
      checkEq "first local close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) close1,
      checkEq "stream handle is closed after close" true closed1,
      checkEq "second local close is idempotent .ok ()"
        (Except.ok () : Except CarrierError Unit) close2,
      checkEq "stream handle stays closed" true closed2,
      checkEq "local close sends no datagram"
        clientSnapBeforeClose.sendLog.length snapAfterClose.sendLog.length,
      checkEq "local close leaves connection observation unchanged"
        clientObsBeforeClose obsAfterClose,
      checkEq "local close leaves server observation unchanged"
        serverObsBeforeClose serverObsAfterClose,
      checkEq "write after close refuses handleClosed"
        CarrierError.handleClosed writeRefusal,
      checkEq "flush after close refuses handleClosed"
        CarrierError.handleClosed flushRefusal,
      checkEq "read after close refuses handleClosed"
        CarrierError.handleClosed readRefusal,
      checkEq "refused operations send no datagram"
        clientSnapBeforeClose.sendLog.length snapAfterRefusals.sendLog.length,
      checkEq "server reads no FIN/RESET/STOP after local close"
        (ReadResult.data [] false) serverAfterClose,
      checkBool "peer can still send after local close"
        (clientObsAfterServerWrite.bytesReceived > clientObsBeforeClose.bytesReceived),
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownResult,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "stream-local-close", cases := cases }

-- Pinned LeanIn loopback group -----------------------------------------------------------

private def loopbackClientConfig (clock : LeanIn.Runtime.Clock)
    (remoteAddr : Std.Net.SocketAddress) (serverCid : Quic.Bytes) :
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
  let server ← mustCarrier "loopback server start"
    (LeaninQuic.Server.start serverConfig')
  let serverAddr' ← liftIOC (LeaninQuic.ServerHandle.localAddr server)
  let client ← mustCarrier "loopback client start"
    (LeaninQuic.Client.start
      (loopbackClientConfig clock serverAddr' (mintedCid 0)))
  let serverConn ← mustCarrier "loopback accept"
    (LeaninQuic.ServerHandle.acceptConnection server)
  let _ ← mustCarrier "loopback server connection established"
    (LeaninQuic.ConnectionHandle.waitEstablished serverConn)
  let _ ← mustCarrier "loopback client established"
    (LeaninQuic.ConnectionHandle.waitEstablished client)

  let bidi ← mustCarrier "loopback open bidi"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "loopback write bidi"
    (LeaninQuic.StreamHandle.write bidi (bytesOf "loopback-bidi"))
  let _ ← mustCarrier "loopback flush bidi"
    (LeaninQuic.StreamHandle.flush bidi)
  let serverBidi ← mustCarrier "loopback accept bidi"
    (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let serverBidiData ← mustCarrier "loopback server read bidi"
    (LeaninQuic.StreamHandle.read serverBidi 32)
  let _ ← mustCarrier "loopback server write reply"
    (LeaninQuic.StreamHandle.write serverBidi (bytesOf "loopback-reply"))
  let _ ← mustCarrier "loopback server flush reply"
    (LeaninQuic.StreamHandle.flush serverBidi)
  let clientReply ← mustCarrier "loopback client read reply"
    (LeaninQuic.StreamHandle.read bidi 32)

  let uni ← mustCarrier "loopback open uni"
    (LeaninQuic.ConnectionHandle.openStream client .uni)
  let _ ← mustCarrier "loopback write uni"
    (LeaninQuic.StreamHandle.write uni (bytesOf "loopback-uni"))
  let _ ← mustCarrier "loopback flush uni"
    (LeaninQuic.StreamHandle.flush uni)
  let serverUni ← mustCarrier "loopback accept uni"
    (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let serverUniData ← mustCarrier "loopback server read uni"
    (LeaninQuic.StreamHandle.read serverUni 32)

  let close1 ← captureCarrier (LeaninQuic.StreamHandle.close bidi)
  let close2 ← captureCarrier (LeaninQuic.StreamHandle.close bidi)
  let closed ← liftIOC (LeaninQuic.StreamHandle.closed bidi)
  let writeAfterClose ← expectCarrierError "loopback write after close"
    (LeaninQuic.StreamHandle.write bidi (bytesOf "ignored"))

  let shutdownResult ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkBool "loopback server bound on loopback with a nonzero port"
        (addressIsLoopback serverAddr'),
      checkEq "loopback bidi stream ids agree"
        (StreamHandle.streamId bidi).value (StreamHandle.streamId serverBidi).value,
      checkEq "loopback server reads bidi bytes"
        (ReadResult.data (bytesOf "loopback-bidi") false) serverBidiData,
      checkEq "loopback client reads reply"
        (ReadResult.data (bytesOf "loopback-reply") false) clientReply,
      checkEq "loopback client uni stream id is 2"
        (2 : Nat) (StreamHandle.streamId uni).value,
      checkEq "loopback accepted uni stream kind is uni"
        Quic.StreamType.uni (StreamHandle.kind serverUni),
      checkEq "loopback server reads uni bytes"
        (ReadResult.data (bytesOf "loopback-uni") false) serverUniData,
      checkEq "loopback first close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) close1,
      checkEq "loopback second close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) close2,
      checkEq "loopback handle reports closed" true closed,
      checkEq "loopback write after close refuses handleClosed"
        CarrierError.handleClosed writeAfterClose,
      checkEq "loopback client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownResult,
      checkEq "loopback server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "loopback virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "loopback harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "stream-loopback", cases := cases }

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

/-- Run the stream-handle check groups on LeanIn carrier executors with virtual clocks. -/
def streamGroups : IO (List CheckGroup) := do
  let exchange ← runAsyncScenario "stream-inmemory-exchange" exchangeProgram
  let flowControl ← runAsyncScenario "stream-flow-control-retry" bufferRetryProgram
  let fin ← runAsyncScenario "stream-read-fin" finProgram
  let isolation ← runAsyncScenario "stream-isolation" isolationProgram
  let localClose ← runAsyncScenario "stream-local-close" localCloseProgram
  let loopback ← runAsyncScenario "stream-loopback" loopbackProgram
  pure [exchange, flowControl, fin, isolation, localClose, loopback]

end StreamsInternal

/-- Stream-handle check groups over the public `LeaninQuic` stream surface. -/
def streamGroups : IO (List CheckGroup) :=
  StreamsInternal.streamGroups

end LeaninQuicCheck
