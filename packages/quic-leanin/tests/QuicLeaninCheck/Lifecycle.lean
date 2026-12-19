import QuicLeanin
import QuicLeaninCheck.Check
import QuicLeaninCheck.Crypto
import QuicLeaninCheck.Handshake
import LeanIn
import LeanIn.Net.Udp

/-!
# Stream lifecycle checks

Deterministic checks for the public stream-handle lifecycle operations of `QuicLeanin`:
`finish` with buffered bytes and with an empty buffer, retained-buffer retry after a refused
finish, `reset` and `stopSending` application error codes observed by the peer, typed refusals
on closed handles and invalid streams, and isolation between streams.
-/

namespace QuicLeaninCheck

namespace LifecycleInternal

open QuicLeanin

private abbrev IOAsync := LeanIn.Task.EAsync IO.Error

private def bytesOf (text : String) : Quic.Bytes := text.toUTF8.toList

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
  liftIOC (bank.state.atomically do
    let entries ← get
    let entries1 :=
      if recordSend then
        updateEndpoint source (fun st =>
          { st with
              sendLog := st.sendLog ++ [(bytes, target)]
              sentBytes := st.sentBytes + bytes.length }) entries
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
    QuicLeanin.Endpoint :=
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

private def startPair (clock : LeanIn.Runtime.Clock) (bank : Bank) :
    IOAsync (ConnectionHandle × ConnectionHandle × ServerHandle) := do
  let server ← mustCarrier "server start"
    (QuicLeanin.Server.startWithEndpoint (serverConfig clock)
      (Bank.endpoint bank serverAddr))
  let client ← mustCarrier "client start"
    (QuicLeanin.Client.startWithEndpoint
      (clientConfig clock clientAddrA (mintedCid 0))
      (Bank.endpoint bank clientAddrA))
  let serverConn ← mustCarrier "accept connection"
    (QuicLeanin.ServerHandle.acceptConnection server)
  let _ ← mustCarrier "server connection established"
    (QuicLeanin.ConnectionHandle.waitEstablished serverConn)
  let _ ← mustCarrier "client established"
    (QuicLeanin.ConnectionHandle.waitEstablished client)
  pure (client, serverConn, server)

private def startLowPair (clock : LeanIn.Runtime.Clock) (bank : Bank) :
    IOAsync (ConnectionHandle × ConnectionHandle × ServerHandle) := do
  let server ← mustCarrier "low server start"
    (QuicLeanin.Server.startWithEndpoint (lowServerConfig clock)
      (Bank.endpoint bank serverAddr))
  let client ← mustCarrier "low client start"
    (QuicLeanin.Client.startWithEndpoint
      (lowClientConfig clock clientAddrA (mintedCid 0))
      (Bank.endpoint bank clientAddrA))
  let serverConn ← mustCarrier "low accept connection"
    (QuicLeanin.ServerHandle.acceptConnection server)
  let _ ← mustCarrier "low server connection established"
    (QuicLeanin.ConnectionHandle.waitEstablished serverConn)
  let _ ← mustCarrier "low client established"
    (QuicLeanin.ConnectionHandle.waitEstablished client)
  pure (client, serverConn, server)

-- Finish delivery group -----------------------------------------------------------------

private def finishDeliveryProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPair clock bank

  -- Client buffered write + FIN, server reads bytes and FIN.
  let c0 ← mustCarrier "open client bidi"
    (QuicLeanin.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "client write hello"
    (QuicLeanin.StreamHandle.write c0 (bytesOf "hello"))
  let finishHello ← captureCarrier (QuicLeanin.StreamHandle.finish c0)
  let s0 ← mustCarrier "accept client bidi"
    (QuicLeanin.ConnectionHandle.acceptStream serverConn)
  let serverHello ← mustCarrier "server read hello"
    (QuicLeanin.StreamHandle.read s0 5)
  let serverAfterFin ← mustCarrier "server read after FIN"
    (QuicLeanin.StreamHandle.read s0 4)

  -- Server buffered write + FIN observed by client.
  let _ ← mustCarrier "server write bye"
    (QuicLeanin.StreamHandle.write s0 (bytesOf "bye"))
  let finishBye ← captureCarrier (QuicLeanin.StreamHandle.finish s0)
  let clientBye ← mustCarrier "client read bye"
    (QuicLeanin.StreamHandle.read c0 8)

  -- Client empty finish.
  let c4 ← mustCarrier "open client bidi for empty finish"
    (QuicLeanin.ConnectionHandle.openStream client .bidi)
  let finishEmpty ← captureCarrier (QuicLeanin.StreamHandle.finish c4)
  let s4 ← mustCarrier "accept client empty-finish stream"
    (QuicLeanin.ConnectionHandle.acceptStream serverConn)
  let serverEmptyFin ← mustCarrier "server read empty FIN"
    (QuicLeanin.StreamHandle.read s4 4)
  let finishAgain ← expectCarrierError "finish after finish refused"
    (QuicLeanin.StreamHandle.finish c4)

  -- Server nonempty and empty finish.
  let sBidi ← mustCarrier "server open bidi"
    (QuicLeanin.ConnectionHandle.openStream serverConn .bidi)
  let _ ← mustCarrier "server write back"
    (QuicLeanin.StreamHandle.write sBidi (bytesOf "back"))
  let serverFinishData ← captureCarrier (QuicLeanin.StreamHandle.finish sBidi)
  let cBack ← mustCarrier "client accept server bidi"
    (QuicLeanin.ConnectionHandle.acceptStream client)
  let clientBack ← mustCarrier "client read back"
    (QuicLeanin.StreamHandle.read cBack 8)
  let sEmpty ← mustCarrier "server open bidi for empty finish"
    (QuicLeanin.ConnectionHandle.openStream serverConn .bidi)
  let serverEmptyFinish ← captureCarrier (QuicLeanin.StreamHandle.finish sEmpty)
  let cEmpty ← mustCarrier "client accept server empty-finish stream"
    (QuicLeanin.ConnectionHandle.acceptStream client)
  let clientEmptyFin ← mustCarrier "client read server empty FIN"
    (QuicLeanin.StreamHandle.read cEmpty 4)

  -- Empty finish on a client unidirectional stream after flushed data.
  let cUni ← mustCarrier "client open uni"
    (QuicLeanin.ConnectionHandle.openStream client .uni)
  let _ ← mustCarrier "client write uni"
    (QuicLeanin.StreamHandle.write cUni (bytesOf "u"))
  let _ ← mustCarrier "client flush uni"
    (QuicLeanin.StreamHandle.flush cUni)
  let sUni ← mustCarrier "server accept client uni"
    (QuicLeanin.ConnectionHandle.acceptStream serverConn)
  let serverUniRead ← mustCarrier "server read uni"
    (QuicLeanin.StreamHandle.read sUni 4)
  let finishUni ← captureCarrier (QuicLeanin.StreamHandle.finish cUni)
  let serverUniFin ← mustCarrier "server read uni FIN"
    (QuicLeanin.StreamHandle.read sUni 4)

  -- Finish on a receive-only stream is an engine refusal.
  let sUniLocal ← mustCarrier "server open uni"
    (QuicLeanin.ConnectionHandle.openStream serverConn .uni)
  let _ ← mustCarrier "server write uni"
    (QuicLeanin.StreamHandle.write sUniLocal (bytesOf "down"))
  let _ ← mustCarrier "server flush uni"
    (QuicLeanin.StreamHandle.flush sUniLocal)
  let cUniLocal ← mustCarrier "client accept server uni"
    (QuicLeanin.ConnectionHandle.acceptStream client)
  let _ ← mustCarrier "client read server uni"
    (QuicLeanin.StreamHandle.read cUniLocal 4)
  let receiveOnlyFinish ← expectCarrierError "finish on receive-only stream refused"
    (QuicLeanin.StreamHandle.finish cUniLocal)

  -- Finish on a locally closed handle is refused before reaching the engine.
  let _ ← mustCarrier "close client stream" (QuicLeanin.StreamHandle.close c0)
  let closedFinish ← expectCarrierError "finish on closed handle refused"
    (QuicLeanin.StreamHandle.finish c0)

  let shutdownResult ← captureCarrier
    (QuicLeanin.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "client finish with buffered data resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finishHello,
      checkEq "server reads buffered bytes with FIN"
        (ReadResult.data (bytesOf "hello") true) serverHello,
      checkEq "read after FIN is empty without a second FIN"
        (ReadResult.data [] false) serverAfterFin,
      checkEq "server finish with buffered data resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finishBye,
      checkEq "client reads server bytes with FIN"
        (ReadResult.data (bytesOf "bye") true) clientBye,
      checkEq "client empty finish resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finishEmpty,
      checkEq "server reads empty FIN"
        (ReadResult.data [] true) serverEmptyFin,
      checkEq "second finish after FIN is an engine refusal"
        (CarrierError.engine (.stream .invalidTransition)) finishAgain,
      checkEq "server finish with buffered data resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) serverFinishData,
      checkEq "client reads server bytes with FIN"
        (ReadResult.data (bytesOf "back") true) clientBack,
      checkEq "server empty finish resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) serverEmptyFinish,
      checkEq "client reads server empty FIN"
        (ReadResult.data [] true) clientEmptyFin,
      checkEq "server reads uni bytes without FIN"
        (ReadResult.data (bytesOf "u") false) serverUniRead,
      checkEq "client uni empty finish resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finishUni,
      checkEq "server reads uni FIN"
        (ReadResult.data [] true) serverUniFin,
      checkEq "finish on receive-only stream is an engine refusal"
        (CarrierError.engine (.stream .invalidTransition)) receiveOnlyFinish,
      checkEq "finish on closed handle refuses handleClosed"
        CarrierError.handleClosed closedFinish,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownResult,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "stream-finish-delivery", cases := cases }

-- Finish buffer retention and retry group -----------------------------------------------

private def finishRetryProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startLowPair clock bank
  let stream ← mustCarrier "open bidi stream"
    (QuicLeanin.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write first four bytes"
    (QuicLeanin.StreamHandle.write stream (bytesOf "abcd"))
  let _ ← mustCarrier "flush first four bytes"
    (QuicLeanin.StreamHandle.flush stream)
  let _ ← mustCarrier "write second four bytes locally"
    (QuicLeanin.StreamHandle.write stream (bytesOf "efgh"))
  let refused ← expectCarrierError "finish over peer credit refused"
    (QuicLeanin.StreamHandle.finish stream)

  let serverStream ← mustCarrier "accept stream"
    (QuicLeanin.ConnectionHandle.acceptStream serverConn)
  let clientBeforeCredit ← liftIOC (Bank.snapshot bank clientAddrA)
  let firstRead ← mustCarrier "server reads first four bytes"
    (QuicLeanin.StreamHandle.read serverStream 4)
  let _ ← Bank.awaitIdle bank clientAddrA (clientBeforeCredit.dataDelivered + 1)
  let retryFinish ← captureCarrier (QuicLeanin.StreamHandle.finish stream)
  let secondRead ← mustCarrier "server reads retried bytes with FIN"
    (QuicLeanin.StreamHandle.read serverStream 4)
  let afterFin ← mustCarrier "server zero-bound read after FIN"
    (QuicLeanin.StreamHandle.read serverStream 0)

  let shutdownResult ← captureCarrier
    (QuicLeanin.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "finish refusal is typed flowControlExceeded"
        (CarrierError.engine (.stream .flowControlExceeded)) refused,
      checkEq "server reads accepted first chunk without FIN"
        (ReadResult.data (bytesOf "abcd") false) firstRead,
      checkEq "retried finish succeeds after credit update"
        (Except.ok () : Except CarrierError Unit) retryFinish,
      checkEq "retained buffer bytes arrive with FIN on retry"
        (ReadResult.data (bytesOf "efgh") true) secondRead,
      checkEq "zero-bound read after FIN returns empty without FIN"
        (ReadResult.data [] false) afterFin,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownResult,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "stream-finish-retry-buffer", cases := cases }

-- Reset application error code group ----------------------------------------------------

private def resetCodeProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPair clock bank
  let stream ← mustCarrier "open bidi stream"
    (QuicLeanin.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "buffer discarded bytes locally"
    (QuicLeanin.StreamHandle.write stream (bytesOf "discard"))
  let resetResult ← captureCarrier (QuicLeanin.StreamHandle.reset stream 7)
  let serverStream ← mustCarrier "server accept reset stream"
    (QuicLeanin.ConnectionHandle.acceptStream serverConn)
  let peerRead ← mustCarrier "peer read observes reset code"
    (QuicLeanin.StreamHandle.read serverStream 8)
  let peerReadAgain ← mustCarrier "peer read again observes reset code"
    (QuicLeanin.StreamHandle.read serverStream 8)
  let peerWrite ← expectCarrierError "peer write after reset"
    (QuicLeanin.StreamHandle.write serverStream (bytesOf "x"))
  let peerFlush ← expectCarrierError "peer flush after reset"
    (QuicLeanin.StreamHandle.flush serverStream)
  let peerFinish ← expectCarrierError "peer finish after reset"
    (QuicLeanin.StreamHandle.finish serverStream)
  let peerReset ← expectCarrierError "peer reset after reset"
    (QuicLeanin.StreamHandle.reset serverStream 9)
  let peerStop ← expectCarrierError "peer stopSending after reset"
    (QuicLeanin.StreamHandle.stopSending serverStream 9)
  let resetAgain ← expectCarrierError "second local reset refused"
    (QuicLeanin.StreamHandle.reset stream 7)
  let finishAfterReset ← expectCarrierError "local finish after reset refused"
    (QuicLeanin.StreamHandle.finish stream)
  let _ ← mustCarrier "write after local reset buffers locally"
    (QuicLeanin.StreamHandle.write stream (bytesOf "late"))
  let flushAfterReset ← expectCarrierError "flush after local reset refused"
    (QuicLeanin.StreamHandle.flush stream)

  let shutdownResult ← captureCarrier
    (QuicLeanin.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "reset with application code resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) resetResult,
      checkEq "peer read observes reset code"
        (ReadResult.reset 7) peerRead,
      checkEq "peer read again observes reset code"
        (ReadResult.reset 7) peerReadAgain,
      checkEq "peer write after reset refuses streamReset code"
        (CarrierError.streamReset 7) peerWrite,
      checkEq "peer flush after reset refuses streamReset code"
        (CarrierError.streamReset 7) peerFlush,
      checkEq "peer finish after reset refuses streamReset code"
        (CarrierError.streamReset 7) peerFinish,
      checkEq "peer reset after reset refuses streamReset code"
        (CarrierError.streamReset 7) peerReset,
      checkEq "peer stopSending after reset refuses streamReset code"
        (CarrierError.streamReset 7) peerStop,
      checkEq "second local reset is an engine refusal"
        (CarrierError.engine (.stream .invalidTransition)) resetAgain,
      checkEq "local finish after reset is an engine refusal"
        (CarrierError.engine (.stream .invalidTransition)) finishAfterReset,
      checkEq "flush after local reset is an engine refusal"
        (CarrierError.engine (.stream .invalidTransition)) flushAfterReset,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownResult,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "stream-reset-code", cases := cases }

-- Stop-sending application error code group ---------------------------------------------

private def stopSendingCodeProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPair clock bank
  let stream ← mustCarrier "open bidi stream"
    (QuicLeanin.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write data"
    (QuicLeanin.StreamHandle.write stream (bytesOf "data"))
  let _ ← mustCarrier "flush data"
    (QuicLeanin.StreamHandle.flush stream)
  let serverStream ← mustCarrier "server accept stream"
    (QuicLeanin.ConnectionHandle.acceptStream serverConn)
  let serverData ← mustCarrier "server reads data"
    (QuicLeanin.StreamHandle.read serverStream 4)

  let pendingReadTask ← spawnCarrierTask
    (QuicLeanin.StreamHandle.read stream 4)
  let stopResult ← captureCarrier
    (QuicLeanin.StreamHandle.stopSending serverStream 42)
  let serverReset ← mustCarrier "server read observes peer reset"
    (QuicLeanin.StreamHandle.read serverStream 4)
  let pendingRead ← awaitCarrierTask pendingReadTask
  let pendingReadResult ← outstandingCarrier pendingRead "pending read resolves stopped"

  let writeAfterStop ← expectCarrierError "write after stopSending"
    (QuicLeanin.StreamHandle.write stream (bytesOf "x"))
  let flushAfterStop ← expectCarrierError "flush after stopSending"
    (QuicLeanin.StreamHandle.flush stream)
  let finishAfterStop ← expectCarrierError "finish after stopSending"
    (QuicLeanin.StreamHandle.finish stream)
  let resetAfterStop ← expectCarrierError "reset after stopSending"
    (QuicLeanin.StreamHandle.reset stream 5)
  let stopAfterStop ← expectCarrierError "stopSending after stopSending"
    (QuicLeanin.StreamHandle.stopSending stream 5)
  let readAfterStop ← mustCarrier "read after stopSending"
    (QuicLeanin.StreamHandle.read stream 4)

  let serverWriteAfterReset ← expectCarrierError "server write after peer reset"
    (QuicLeanin.StreamHandle.write serverStream (bytesOf "y"))

  -- stopSending on a locally opened send-only uni stream is an engine refusal.
  let clientUni ← mustCarrier "client open uni"
    (QuicLeanin.ConnectionHandle.openStream client .uni)
  let stopSendOnly ← expectCarrierError "stopSending on send-only stream refused"
    (QuicLeanin.StreamHandle.stopSending clientUni 9)

  -- reset on a peer-opened receive-only uni stream is an engine refusal.
  let _ ← mustCarrier "client write uni"
    (QuicLeanin.StreamHandle.write clientUni (bytesOf "u"))
  let _ ← mustCarrier "client flush uni"
    (QuicLeanin.StreamHandle.flush clientUni)
  let serverUni ← mustCarrier "server accept client uni"
    (QuicLeanin.ConnectionHandle.acceptStream serverConn)
  let resetReceiveOnly ← expectCarrierError "reset on receive-only stream refused"
    (QuicLeanin.StreamHandle.reset serverUni 9)

  -- Close a handle and verify stopSending refuses handleClosed.
  let closedStream ← mustCarrier "open stream for closed stopSending"
    (QuicLeanin.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "close stream" (QuicLeanin.StreamHandle.close closedStream)
  let closedStop ← expectCarrierError "stopSending on closed handle refused"
    (QuicLeanin.StreamHandle.stopSending closedStream 9)

  let shutdownResult ← captureCarrier
    (QuicLeanin.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "server reads initial data without FIN"
        (ReadResult.data (bytesOf "data") false) serverData,
      checkEq "stopSending with application code resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) stopResult,
      checkEq "peer observations deliver stopped code"
        (ReadResult.stopped 42) pendingReadResult,
      checkEq "peer read after stopSending returns stopped code"
        (ReadResult.stopped 42) readAfterStop,
      checkEq "server eventually observes peer reset code"
        (ReadResult.reset 42) serverReset,
      checkEq "write after stopSending refuses streamStopped code"
        (CarrierError.streamStopped 42) writeAfterStop,
      checkEq "flush after stopSending refuses streamStopped code"
        (CarrierError.streamStopped 42) flushAfterStop,
      checkEq "finish after stopSending refuses streamStopped code"
        (CarrierError.streamStopped 42) finishAfterStop,
      checkEq "reset after stopSending refuses streamStopped code"
        (CarrierError.streamStopped 42) resetAfterStop,
      checkEq "stopSending after stopSending refuses streamStopped code"
        (CarrierError.streamStopped 42) stopAfterStop,
      checkEq "server write after peer reset refuses streamReset code"
        (CarrierError.streamReset 42) serverWriteAfterReset,
      checkEq "stopSending on send-only stream is an engine refusal"
        (CarrierError.engine (.stream .invalidTransition)) stopSendOnly,
      checkEq "reset on receive-only stream is an engine refusal"
        (CarrierError.engine (.stream .invalidTransition)) resetReceiveOnly,
      checkEq "stopSending on closed handle refuses handleClosed"
        CarrierError.handleClosed closedStop,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownResult,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "stream-stop-sending-code", cases := cases }

-- Lifecycle refusals group ---------------------------------------------------------------

private def lifecycleRefusalsProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPair clock bank
  let stream ← mustCarrier "open bidi stream"
    (QuicLeanin.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write seed"
    (QuicLeanin.StreamHandle.write stream (bytesOf "seed"))
  let _ ← mustCarrier "flush seed"
    (QuicLeanin.StreamHandle.flush stream)
  let serverStream ← mustCarrier "server accept stream"
    (QuicLeanin.ConnectionHandle.acceptStream serverConn)
  let _ ← mustCarrier "server read seed"
    (QuicLeanin.StreamHandle.read serverStream 4)
  let _ ← mustCarrier "write seed 2"
    (QuicLeanin.StreamHandle.write serverStream (bytesOf "seed2"))
  let _ ← mustCarrier "flush seed 2"
    (QuicLeanin.StreamHandle.flush serverStream)
  let _ ← mustCarrier "client read seed 2"
    (QuicLeanin.StreamHandle.read stream 5)

  let snapBeforeClosed ← liftIOC (Bank.snapshot bank clientAddrA)
  let _ ← mustCarrier "close stream" (QuicLeanin.StreamHandle.close stream)
  let closedFinish ← expectCarrierError "finish on closed handle"
    (QuicLeanin.StreamHandle.finish stream)
  let closedReset ← expectCarrierError "reset on closed handle"
    (QuicLeanin.StreamHandle.reset stream 1)
  let closedStop ← expectCarrierError "stopSending on closed handle"
    (QuicLeanin.StreamHandle.stopSending stream 1)
  let snapAfterClosed ← liftIOC (Bank.snapshot bank clientAddrA)

  -- Invalid application error codes are refused without sending a datagram or corrupting state.
  let codeStream ← mustCarrier "open stream for invalid codes"
    (QuicLeanin.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write code stream"
    (QuicLeanin.StreamHandle.write codeStream (bytesOf "code"))
  let _ ← mustCarrier "flush code stream"
    (QuicLeanin.StreamHandle.flush codeStream)
  let codeServerStream ← mustCarrier "server accept code stream"
    (QuicLeanin.ConnectionHandle.acceptStream serverConn)
  let snapBeforeCodes ← liftIOC (Bank.snapshot bank clientAddrA)
  let resetOverflow ← expectCarrierError "reset with out-of-range code"
    (QuicLeanin.StreamHandle.reset codeStream (2 ^ 62))
  let stopOverflow ← expectCarrierError "stopSending with out-of-range code"
    (QuicLeanin.StreamHandle.stopSending codeStream (2 ^ 62))
  let snapAfterCodes ← liftIOC (Bank.snapshot bank clientAddrA)
  let finishAfterCodeRefusal ← captureCarrier
    (QuicLeanin.StreamHandle.finish codeStream)
  let peerReadAfterCodeRefusal ← mustCarrier "peer reads code stream with FIN"
    (QuicLeanin.StreamHandle.read codeServerStream 4)
  let peerReadAfterCodeFin ← mustCarrier "peer read after code stream FIN"
    (QuicLeanin.StreamHandle.read codeServerStream 0)

  -- Reset buffer abandonment and repeated reset semantics.
  let resetStream ← mustCarrier "open reset stream"
    (QuicLeanin.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write reset stream"
    (QuicLeanin.StreamHandle.write resetStream (bytesOf "r"))
  let _ ← mustCarrier "flush reset stream"
    (QuicLeanin.StreamHandle.flush resetStream)
  let resetServerStream ← mustCarrier "server accept reset stream"
    (QuicLeanin.ConnectionHandle.acceptStream serverConn)
  let _ ← mustCarrier "server read reset stream"
    (QuicLeanin.StreamHandle.read resetServerStream 1)
  let firstReset ← captureCarrier (QuicLeanin.StreamHandle.reset resetStream 3)
  let secondReset ← expectCarrierError "second reset refused"
    (QuicLeanin.StreamHandle.reset resetStream 3)
  let finishAfterReset ← expectCarrierError "finish after reset refused"
    (QuicLeanin.StreamHandle.finish resetStream)

  -- A server-initiated unidirectional stream is receive-only at the client.
  let serverUni ← mustCarrier "server open uni"
    (QuicLeanin.ConnectionHandle.openStream serverConn .uni)
  let _ ← mustCarrier "server write uni"
    (QuicLeanin.StreamHandle.write serverUni (bytesOf "d"))
  let _ ← mustCarrier "server flush uni"
    (QuicLeanin.StreamHandle.flush serverUni)
  let clientUni ← mustCarrier "client accept server uni"
    (QuicLeanin.ConnectionHandle.acceptStream client)
  let _ ← mustCarrier "client read server uni"
    (QuicLeanin.StreamHandle.read clientUni 4)
  let receiveOnlyReset ← expectCarrierError "reset on receive-only stream refused"
    (QuicLeanin.StreamHandle.reset clientUni 4)
  let receiveOnlyFinish ← expectCarrierError "finish on receive-only stream refused"
    (QuicLeanin.StreamHandle.finish clientUni)
  let receiveOnlyStop ← captureCarrier
    (QuicLeanin.StreamHandle.stopSending clientUni 6)

  let shutdownResult ← captureCarrier
    (QuicLeanin.ConnectionHandle.shutdown client)
  let afterShutdownFinish ← expectCarrierError "finish after connection shutdown"
    (QuicLeanin.StreamHandle.finish codeStream)
  let closeServer ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "finish on closed handle refuses handleClosed"
        CarrierError.handleClosed closedFinish,
      checkEq "reset on closed handle refuses handleClosed"
        CarrierError.handleClosed closedReset,
      checkEq "stopSending on closed handle refuses handleClosed"
        CarrierError.handleClosed closedStop,
      checkEq "closed-handle refusals send no datagram"
        snapBeforeClosed.sendLog.length snapAfterClosed.sendLog.length,
      checkEq "reset out-of-range code refuses engine codec overflow"
        (CarrierError.engine (.codec .overflow)) resetOverflow,
      checkEq "stopSending out-of-range code refuses engine codec overflow"
        (CarrierError.engine (.codec .overflow)) stopOverflow,
      checkEq "invalid code refusals send no datagram"
        snapBeforeCodes.sendLog.length snapAfterCodes.sendLog.length,
      checkEq "stream remains usable after invalid code refusals"
        (Except.ok () : Except CarrierError Unit) finishAfterCodeRefusal,
      checkEq "peer reads buffered bytes with FIN after code refusals"
        (ReadResult.data (bytesOf "code") true) peerReadAfterCodeRefusal,
      checkEq "peer read after FIN is empty without FIN"
        (ReadResult.data [] false) peerReadAfterCodeFin,
      checkEq "first reset resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) firstReset,
      checkEq "second reset is an engine refusal"
        (CarrierError.engine (.stream .invalidTransition)) secondReset,
      checkEq "finish after reset is an engine refusal"
        (CarrierError.engine (.stream .invalidTransition)) finishAfterReset,
      checkEq "reset on receive-only stream is an engine refusal"
        (CarrierError.engine (.stream .invalidTransition)) receiveOnlyReset,
      checkEq "finish on receive-only stream is an engine refusal"
        (CarrierError.engine (.stream .invalidTransition)) receiveOnlyFinish,
      checkEq "stopSending on receive-only stream is accepted"
        (Except.ok () : Except CarrierError Unit) receiveOnlyStop,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownResult,
      checkEq "finish after connection shutdown refuses handleClosed"
        CarrierError.handleClosed afterShutdownFinish,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "stream-lifecycle-refusals", cases := cases }

-- Stream isolation group -----------------------------------------------------------------

private def lifecycleIsolationProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPair clock bank
  let s1 ← mustCarrier "open client stream 1"
    (QuicLeanin.ConnectionHandle.openStream client .bidi)
  let s2 ← mustCarrier "open client stream 2"
    (QuicLeanin.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write stream 1"
    (QuicLeanin.StreamHandle.write s1 (bytesOf "one"))
  let _ ← mustCarrier "write stream 2"
    (QuicLeanin.StreamHandle.write s2 (bytesOf "two"))
  let _ ← mustCarrier "flush stream 1"
    (QuicLeanin.StreamHandle.flush s1)
  let _ ← mustCarrier "flush stream 2"
    (QuicLeanin.StreamHandle.flush s2)
  let server1 ← mustCarrier "server accept stream 1"
    (QuicLeanin.ConnectionHandle.acceptStream serverConn)
  let server2 ← mustCarrier "server accept stream 2"
    (QuicLeanin.ConnectionHandle.acceptStream serverConn)
  let read1 ← mustCarrier "server read stream 1"
    (QuicLeanin.StreamHandle.read server1 4)
  let read2 ← mustCarrier "server read stream 2"
    (QuicLeanin.StreamHandle.read server2 4)
  let id1 := (StreamHandle.streamId server1).value
  let mapped : List (Nat × ReadResult) :=
    if id1 == 0 then
      [(0, read1), (4, read2)]
    else
      [(0, read2), (4, read1)]

  -- Reset stream 1; stream 2 remains usable in both directions.
  let sid1 := (StreamHandle.streamId s1).value
  let reset1 ← captureCarrier (QuicLeanin.StreamHandle.reset s1 11)
  let peerS1 := if (StreamHandle.streamId server1).value == sid1 then server1 else server2
  let peerS2 := if (StreamHandle.streamId server1).value == sid1 then server2 else server1
  let resetReadResult ← mustCarrier "server read reset stream 1"
    (QuicLeanin.StreamHandle.read peerS1 4)
  let _ ← mustCarrier "write stream 2 after reset of stream 1"
    (QuicLeanin.StreamHandle.write s2 (bytesOf "more"))
  let finish2 ← captureCarrier (QuicLeanin.StreamHandle.finish s2)
  let read2More ← mustCarrier "server read stream 2 after reset"
    (QuicLeanin.StreamHandle.read peerS2 5)

  -- Server resets its own stream while stream 2 still completes in both directions.
  let s3 ← mustCarrier "server open stream 3"
    (QuicLeanin.ConnectionHandle.openStream serverConn .bidi)
  let _ ← mustCarrier "server write stream 3"
    (QuicLeanin.StreamHandle.write s3 (bytesOf "srv"))
  let _ ← mustCarrier "server flush stream 3"
    (QuicLeanin.StreamHandle.flush s3)
  let c3 ← mustCarrier "client accept server stream 3"
    (QuicLeanin.ConnectionHandle.acceptStream client)
  let read3 ← mustCarrier "client read stream 3"
    (QuicLeanin.StreamHandle.read c3 4)
  let serverReset3 ← captureCarrier (QuicLeanin.StreamHandle.reset s3 19)
  let clientRead3Reset ← mustCarrier "client read stream 3 reset"
    (QuicLeanin.StreamHandle.read c3 4)
  let _ ← mustCarrier "server write stream 2"
    (QuicLeanin.StreamHandle.write peerS2 (bytesOf "ok"))
  let serverFinish2 ← captureCarrier (QuicLeanin.StreamHandle.finish peerS2)
  let clientRead2 ← mustCarrier "client read stream 2 reply with FIN"
    (QuicLeanin.StreamHandle.read s2 4)
  let clientRead2Again ← mustCarrier "client read stream 2 after FIN"
    (QuicLeanin.StreamHandle.read s2 0)

  let shutdownResult ← captureCarrier
    (QuicLeanin.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "both client streams have distinct stream ids" false
        ((StreamHandle.streamId s1).value == (StreamHandle.streamId s2).value),
      checkEq "accepted streams map to their payloads"
        [((0 : Nat), ReadResult.data (bytesOf "one") false),
         ((4 : Nat), ReadResult.data (bytesOf "two") false)] mapped,
      checkEq "reset stream 1 resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) reset1,
      checkEq "peer reads reset code on stream 1"
        (ReadResult.reset 11) resetReadResult,
      checkEq "stream 2 finish after stream 1 reset resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finish2,
      checkEq "stream 2 data after stream 1 reset is unaffected"
        (ReadResult.data (bytesOf "more") true) read2More,
      checkEq "client reads server stream 3 data"
        (ReadResult.data (bytesOf "srv") false) read3,
      checkEq "server reset stream 3 resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) serverReset3,
      checkEq "client reads reset code on stream 3"
        (ReadResult.reset 19) clientRead3Reset,
      checkEq "server finish stream 2 resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) serverFinish2,
      checkEq "client reads stream 2 reply with FIN"
        (ReadResult.data (bytesOf "ok") true) clientRead2,
      checkEq "client read after stream 2 FIN is empty without FIN"
        (ReadResult.data [] false) clientRead2Again,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownResult,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "stream-lifecycle-isolation", cases := cases }

-- Runner ----------------------------------------------------------------------------------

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

/-- Run the stream lifecycle check groups on LeanIn carrier executors with virtual clocks. -/
def lifecycleGroups : IO (List CheckGroup) := do
  let finishDelivery ← runAsyncScenario "stream-finish-delivery" finishDeliveryProgram
  let finishRetry ← runAsyncScenario "stream-finish-retry-buffer" finishRetryProgram
  let resetCode ← runAsyncScenario "stream-reset-code" resetCodeProgram
  let stopSendingCode ← runAsyncScenario "stream-stop-sending-code" stopSendingCodeProgram
  let refusals ← runAsyncScenario "stream-lifecycle-refusals" lifecycleRefusalsProgram
  let isolation ← runAsyncScenario "stream-lifecycle-isolation" lifecycleIsolationProgram
  pure [finishDelivery, finishRetry, resetCode, stopSendingCode, refusals, isolation]

end LifecycleInternal

/-- Stream lifecycle check groups over the public `QuicLeanin` stream-handle surface. -/
def lifecycleGroups : IO (List CheckGroup) :=
  LifecycleInternal.lifecycleGroups

end QuicLeaninCheck
