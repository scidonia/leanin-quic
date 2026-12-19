import QuicLeanin
import QuicLeaninCheck.Check
import QuicLeaninCheck.Crypto
import QuicLeaninCheck.Handshake
import LeanIn
import LeanIn.Net.Udp

/-!
# Slice 3 overlapping stream submission behavior contracts

Deterministic scenarios exercise the public `QuicLeanin` carrier stream-handle surface when two
caller tasks invoke `flush` (and `flush`/`finish`) concurrently on the same stream handle. They
use a private in-memory endpoint bank, the package's deterministic fake crypto and handshake
seams, an explicit `LeanIn.Runtime.HarnessClock`, and a single-carrier in-memory executor so
the two caller tasks complete their pre-await prefixes before the owner-lane loop consumes the
shared route. No socket, wall clock, sleep, or external system is reached.
-/

namespace QuicLeaninCheck

namespace Slice3FlushInternal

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
private def clientAddr : Std.Net.SocketAddress := LeanIn.Runtime.loopback 5001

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

-- Scenario: overlapping flush submissions serialize on the stream buffer -------------------

private def flushOverlapProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddr])
  let server ← mustCarrier "server start"
    (QuicLeanin.Server.startWithEndpoint (serverConfig clock)
      (Bank.endpoint bank serverAddr))
  Bank.awaitParked bank serverAddr
  let acceptTask ← spawnCarrierTask (QuicLeanin.ServerHandle.acceptConnection server)
  let client ← mustCarrier "client start"
    (QuicLeanin.Client.startWithEndpoint
      (clientConfig clock clientAddr (mintedCid 0))
      (Bank.endpoint bank clientAddr))
  let connServer ← outstandingCarrier (← awaitCarrierTask acceptTask) "accept connection"
  let _ ← mustCarrier "server connection established"
    (QuicLeanin.ConnectionHandle.waitEstablished connServer)
  let _ ← mustCarrier "client established"
    (QuicLeanin.ConnectionHandle.waitEstablished client)
  Bank.awaitAllParked bank [serverAddr, clientAddr]

  -- Step 1: affirmative control stream: flush a real payload, accept, and read it.
  let c ← mustCarrier "open control bidi stream"
    (QuicLeanin.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write control payload"
    (QuicLeanin.StreamHandle.write c (bytesOf "control"))
  let serverPreControl ← liftIOC (Bank.snapshot bank serverAddr)
  let controlFlush ← captureCarrier (QuicLeanin.StreamHandle.flush c)
  Bank.awaitIdle bank serverAddr (serverPreControl.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddr]
  let cSrv ← mustCarrier "accept control bidi stream"
    (QuicLeanin.ConnectionHandle.acceptStream connServer)
  let controlRead ← mustCarrier "server read control payload"
    (QuicLeanin.StreamHandle.read cSrv 64)
  Bank.awaitAllParked bank [serverAddr, clientAddr]

  -- Step 2: buffer a payload on a fresh stream and snapshot the pre-flush state.
  let s ← mustCarrier "open overlap bidi stream"
    (QuicLeanin.ConnectionHandle.openStream client .bidi)
  let sId := QuicLeanin.StreamHandle.streamId s
  let _ ← mustCarrier "write overlap payload"
    (QuicLeanin.StreamHandle.write s (bytesOf "overlap"))
  Bank.awaitAllParked bank [serverAddr, clientAddr]
  let preOverlapClientSnap ← liftIOC (Bank.snapshot bank clientAddr)
  let preOverlapClientObs ← liftIOC (QuicLeanin.ConnectionHandle.observation client)
  let preOverlapServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let preOverlapServerObs ← liftIOC (QuicLeanin.ConnectionHandle.observation connServer)

  -- Step 3: two caller tasks flush the same stream concurrently.
  let flushTask1 ← spawnCarrierTask (QuicLeanin.StreamHandle.flush s)
  let flushTask2 ← spawnCarrierTask (QuicLeanin.StreamHandle.flush s)
  let flushResult1 ← awaitCarrierTask flushTask1
  let flushResult2 ← awaitCarrierTask flushTask2
  Bank.awaitIdle bank serverAddr (preOverlapServerSnap.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddr]
  let postOverlapClientSnap ← liftIOC (Bank.snapshot bank clientAddr)
  let postOverlapClientObs ← liftIOC (QuicLeanin.ConnectionHandle.observation client)
  let postOverlapServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let postOverlapServerObs ← liftIOC (QuicLeanin.ConnectionHandle.observation connServer)

  -- Step 4: accept the stream and read the peer-observed payload and any duplicate.
  let sSrv ← mustCarrier "server accept overlap bidi stream"
    (QuicLeanin.ConnectionHandle.acceptStream connServer)
  let sSrvKind := QuicLeanin.StreamHandle.kind sSrv
  let sSrvId := QuicLeanin.StreamHandle.streamId sSrv
  let overlapRead ← mustCarrier "server read overlap payload"
    (QuicLeanin.StreamHandle.read sSrv 64)
  let overlapRead0 ← mustCarrier "server read zero-byte bound after overlap"
    (QuicLeanin.StreamHandle.read sSrv 0)
  let postReadClientObs ← liftIOC (QuicLeanin.ConnectionHandle.observation client)
  let postReadServerObs ← liftIOC (QuicLeanin.ConnectionHandle.observation connServer)

  -- Step 5: cleanup.
  Bank.awaitAllParked bank [serverAddr, clientAddr]
  let shutClient ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddr)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let newSends :=
    postOverlapClientSnap.sendLog.drop preOverlapClientSnap.sendLog.length
  let newSendBytes := newSends.foldl (fun acc entry => acc + entry.1.length) 0
  let serverDeliveredDelta :=
    postOverlapServerSnap.deliveredBytes - preOverlapServerSnap.deliveredBytes
  let cases : List CheckCase :=
    [ checkEq "control flush resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) controlFlush,
      checkEq "server reads the flushed control payload without FIN"
        (ReadResult.data (bytesOf "control") false) controlRead,
      checkEq "first overlapping flush resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) flushResult1,
      checkEq "second overlapping flush resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) flushResult2,
      checkEq "accepted overlap stream kind is bidi" Quic.StreamType.bidi sSrvKind,
      checkEq "accepted overlap stream id equals opened stream id" sId sSrvId,
      checkEq "server reads buffered bytes exactly once without FIN"
        (ReadResult.data (bytesOf "overlap") false) overlapRead,
      checkEq "zero-byte read after overlap returns no duplicate bytes"
        (ReadResult.data [] false) overlapRead0,
      checkEq "overlapping flushes add exactly one client datagram to the send log"
        (1 : Nat) newSends.length,
      checkEq "client observation bytesSent matches the new send bytes"
        (preOverlapClientObs.bytesSent + newSendBytes) postOverlapClientObs.bytesSent,
      checkEq "client observation datagramsSent advances by one"
        (preOverlapClientObs.datagramsSent + 1) postOverlapClientObs.datagramsSent,
      checkEq "server observation bytesReceived matches delivered bytes"
        (preOverlapServerObs.bytesReceived + serverDeliveredDelta)
        postOverlapServerObs.bytesReceived,
      checkEq "client observation remains established after reading the overlap stream"
        Quic.Connection.Engine.Status.established postReadClientObs.status,
      checkEq "server observation remains established after reading the overlap stream"
        Quic.Connection.Engine.Status.established postReadServerObs.status,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutClient,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "client endpoint closed exactly once" (1 : Nat) finalClient.closeCount,
      checkEq "server endpoint closed exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "slice3-flush-overlap-serialization", cases := cases }

-- Scenario: overlapping flush and finish serialize bytes once with FIN ----------------------

private def finishFlushOverlapProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddr])
  let server ← mustCarrier "server start"
    (QuicLeanin.Server.startWithEndpoint (serverConfig clock)
      (Bank.endpoint bank serverAddr))
  Bank.awaitParked bank serverAddr
  let acceptTask ← spawnCarrierTask (QuicLeanin.ServerHandle.acceptConnection server)
  let client ← mustCarrier "client start"
    (QuicLeanin.Client.startWithEndpoint
      (clientConfig clock clientAddr (mintedCid 0))
      (Bank.endpoint bank clientAddr))
  let connServer ← outstandingCarrier (← awaitCarrierTask acceptTask) "accept connection"
  let _ ← mustCarrier "server connection established"
    (QuicLeanin.ConnectionHandle.waitEstablished connServer)
  let _ ← mustCarrier "client established"
    (QuicLeanin.ConnectionHandle.waitEstablished client)
  Bank.awaitAllParked bank [serverAddr, clientAddr]

  -- Step 1: buffer a payload on a fresh stream and snapshot the pre-call state.
  let s ← mustCarrier "open finish-overlap bidi stream"
    (QuicLeanin.ConnectionHandle.openStream client .bidi)
  let sId := QuicLeanin.StreamHandle.streamId s
  let _ ← mustCarrier "write finish-overlap payload"
    (QuicLeanin.StreamHandle.write s (bytesOf "fin"))
  Bank.awaitAllParked bank [serverAddr, clientAddr]
  let preClientSnap ← liftIOC (Bank.snapshot bank clientAddr)
  let preClientObs ← liftIOC (QuicLeanin.ConnectionHandle.observation client)
  let preServerSnap ← liftIOC (Bank.snapshot bank serverAddr)

  -- Step 2: flush and finish the same stream concurrently from two caller tasks.
  let flushTask ← spawnCarrierTask (QuicLeanin.StreamHandle.flush s)
  let finishTask ← spawnCarrierTask (QuicLeanin.StreamHandle.finish s)
  let flushResult ← awaitCarrierTask flushTask
  let finishResult ← awaitCarrierTask finishTask
  Bank.awaitIdle bank serverAddr (preServerSnap.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddr]
  let postClientSnap ← liftIOC (Bank.snapshot bank clientAddr)
  let postClientObs ← liftIOC (QuicLeanin.ConnectionHandle.observation client)

  -- Step 3: accept the stream and read the payload with FIN and any duplicate.
  let sSrv ← mustCarrier "server accept finish-overlap bidi stream"
    (QuicLeanin.ConnectionHandle.acceptStream connServer)
  let sSrvKind := QuicLeanin.StreamHandle.kind sSrv
  let sSrvId := QuicLeanin.StreamHandle.streamId sSrv
  let finishRead ← mustCarrier "server read finish-overlap payload"
    (QuicLeanin.StreamHandle.read sSrv 64)
  let finishRead0 ← mustCarrier "server read zero-byte bound after finish-overlap"
    (QuicLeanin.StreamHandle.read sSrv 0)

  -- Step 4: cleanup.
  Bank.awaitAllParked bank [serverAddr, clientAddr]
  let shutClient ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (QuicLeanin.ServerHandle.close server)
  let finalServer ← liftIOC (Bank.snapshot bank serverAddr)
  let finalClient ← liftIOC (Bank.snapshot bank clientAddr)
  let virtualNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let newSends := postClientSnap.sendLog.drop preClientSnap.sendLog.length
  let newSendBytes := newSends.foldl (fun acc entry => acc + entry.1.length) 0
  let cases : List CheckCase :=
    [ checkEq "overlapping flush resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) flushResult,
      checkEq "overlapping finish resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) finishResult,
      checkEq "accepted finish-overlap stream kind is bidi" Quic.StreamType.bidi sSrvKind,
      checkEq "accepted finish-overlap stream id equals opened stream id" sId sSrvId,
      checkEq "server reads payload once with FIN"
        (ReadResult.data (bytesOf "fin") true) finishRead,
      checkEq "zero-byte read after finish-overlap returns no duplicate payload or FIN"
        (ReadResult.data [] false) finishRead0,
      checkBool "overlapping flush and finish emit one payload+FIN datagram or a payload datagram plus an empty-FIN datagram"
        (newSends.length == 1 || newSends.length == 2),
      checkEq "client observation bytesSent matches the new send bytes"
        (preClientObs.bytesSent + newSendBytes) postClientObs.bytesSent,
      checkEq "client observation datagramsSent advances by the new send count"
        (preClientObs.datagramsSent + newSends.length) postClientObs.datagramsSent,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutClient,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "client endpoint closed exactly once" (1 : Nat) finalClient.closeCount,
      checkEq "server endpoint closed exactly once" (1 : Nat) finalServer.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pendingTimers ]
  pure { name := "slice3-finish-flush-overlap-serialization", cases := cases }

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
    LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
  let carriers ← LeanIn.Runtime.startCarriers e 1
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

/-- Run the Slice 3 overlapping stream submission behavior contract groups. -/
def slice3FlushContractGroups : IO (List CheckGroup) := do
  let flushOverlap ← runScenario "slice3-flush-overlap-serialization" flushOverlapProgram
  let finishFlush ← runScenario "slice3-finish-flush-overlap-serialization"
    finishFlushOverlapProgram
  pure [flushOverlap, finishFlush]

end Slice3FlushInternal

/-- Slice 3 overlapping stream submission behavior contract groups. -/
def slice3FlushContractGroups : IO (List CheckGroup) :=
  Slice3FlushInternal.slice3FlushContractGroups

end QuicLeaninCheck
