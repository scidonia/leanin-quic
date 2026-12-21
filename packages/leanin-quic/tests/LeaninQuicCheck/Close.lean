import LeaninQuic
import LeaninQuicCheck.Check
import LeaninQuicCheck.Crypto
import LeaninQuicCheck.Handshake
import LeanIn
import LeanIn.Net.Udp

/-!
# Timer and connection-close checks

Deterministic checks for the public `LeaninQuic` timer and connection-close surface: engine
deadline scheduling on the injected clock, idle timeout, local and application close with the
closing drain deadline, peer close notification, connection-close waiter and stream-handle
behavior, server connection teardown over a shared endpoint, and a loopback close check over
pinned LeanIn clients. In-memory checks use a controlled `Endpoint` bank and a `HarnessClock`
advanced explicitly; no wall-clock sleep or socket timeout assertion appears.
-/

namespace LeaninQuicCheck

namespace CloseInternal

open LeaninQuic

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

private def carrierErrorOf {α : Type} : Except CarrierError α → Option CarrierError
  | .error error => some error
  | .ok _ => none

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

-- In-memory datagram bank with explicit deadline recording -------------------------------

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
  retainedParked : Bool := false
  parkCount : Nat := 0
  sendLog : List (List UInt8 × Std.Net.SocketAddress) := []
  sentBytes : Nat := 0
  closeCount : Nat := 0
  lastDeadlineMs : Option Nat := none
  lastDeadlineFireAt : Option Nat := none
  notifyWaiters : List (LeanIn.Task.Join Unit) := []

private structure Bank where
  state : Std.Mutex (List (Std.Net.SocketAddress × EndpointState))

private structure EndpointSnapshot where
  sendLog : List (List UInt8 × Std.Net.SocketAddress)
  sentBytes : Nat
  closeCount : Nat
  dataDelivered : Nat
  parkCount : Nat
  parked : Bool
  lastDeadlineMs : Option Nat
  lastDeadlineFireAt : Option Nat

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
        pure ({ sendLog := [], sentBytes := 0, closeCount := 0, dataDelivered := 0,
                parkCount := 0, parked := false, lastDeadlineMs := none,
                lastDeadlineFireAt := none } : EndpointSnapshot)
    | some state =>
        pure ({ sendLog := state.sendLog
                sentBytes := state.sentBytes
                closeCount := state.closeCount
                dataDelivered := state.dataDelivered
                parkCount := state.parkCount
                parked := state.parked
                lastDeadlineMs := state.lastDeadlineMs
                lastDeadlineFireAt := state.lastDeadlineFireAt } : EndpointSnapshot)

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
    LeanIn.Task.EAsync LeanIn.Net.Error Unit :=
  Bank.deliverInternal bank target source payload.toList true

private def Bank.closeEndpoint (bank : Bank) (addr : Std.Net.SocketAddress) :
    LeanIn.Task.EAsync LeanIn.Net.Error Unit := do
  let push ← getPush (ε := LeanIn.Net.Error)
  let waiter? ← liftIOC (bank.state.atomically do
    let entries ← get
    match getEndpoint addr entries with
    | none =>
        set (updateEndpoint addr
          (fun st => { st with closeCount := st.closeCount + 1 }) entries)
        pure (none : Option (Nat × LeanIn.Task.Join
          (Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom)))
    | some state =>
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
        pure waiter?)
  match waiter? with
  | some (_, reply) =>
      let _ ← liftIOC (LeanIn.Task.Join.resolveFirst? reply push (.error .closed))
      pure ()
  | none => pure ()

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
      let outcomeNow ← match result with
        | .error .deadline => liftIOC (clock.now)
        | _ => pure 0
      liftIOC (bank.state.atomically do
        let entries ← get
        let outcome : String :=
          match result with
          | .ok _ => "data"
          | .error .cancelled => "cancelled"
          | .error .deadline => "deadline"
          | .error .closed => "closed"
          | .error _ => "cancelled"
        set (updateEndpoint addr (fun st =>
          let st1 :=
            match st.recvWaiter with
            | some (wid, _) =>
                if wid == callId then
                  { st with recvWaiter := none, parked := false, retainedParked := false }
                else st
            | none => st
          let st2 :=
            if outcome == "deadline" then
              { st1 with lastDeadlineFireAt := some outcomeNow,
                           calls := markCallOutcome callId outcome st1.calls }
            else
              { st1 with calls := markCallOutcome callId outcome st1.calls }
          st2) entries)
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

/-- Wait until `addr` is parked in a controlled receive at a park count strictly newer than
`after` (or at any count when `after = none`). -/
private def Bank.awaitParked (bank : Bank) (addr : Std.Net.SocketAddress)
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
  if ready then pure () else awaitUnitJoin wake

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
  if ready then pure () else awaitUnitJoin wake

private def Bank.awaitAllParked (bank : Bank) (addrs : List Std.Net.SocketAddress) :
    IOAsync Unit := do
  for addr in addrs do
    Bank.awaitParked bank addr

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

private def closeInfoOf (source : Quic.Connection.Engine.CloseSource)
    (errorCode : Nat) (reason : Quic.Bytes)
    (frameType : Option Nat := none) : Quic.Connection.Engine.CloseInfo :=
  { errorCode := errorCode, frameType := frameType, reason := reason, source := source }

-- Timer deadline group -------------------------------------------------------------------

private def timerDeadlineProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, _serverConn, server) ← startPair clock bank
  let clientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let serverSnap ← liftIOC (Bank.snapshot bank serverAddr)

  -- A waitClosed waiter parks while the connection is still open.
  let beforeRePark ← liftIOC (Bank.snapshot bank clientAddrA)
  let waitTask ← spawnCarrierTask (LeaninQuic.ConnectionHandle.waitClosed client)
  let _ ← mustCarrier "client command turn barrier"
    (LeaninQuic.ConnectionHandle.waitEstablished client)
  Bank.awaitParkedRetained bank clientAddrA (after := some beforeRePark.parkCount)

  -- A probe timer one millisecond before the 2 s negotiated idle deadline must not close it.
  let _ ← liftIOC (LeanIn.Runtime.HarnessClock.schedule hc 1_999_000_000 (pure ()))
  let movedEarly ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let earlyNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let clientObsEarly ← liftIOC (LeaninQuic.ConnectionHandle.observation client)
  let serverObsEarly ← liftIOC (LeaninQuic.ConnectionHandle.observation _serverConn)

  -- Advancing to the engine deadline fires timerExpired and closes the connection by idle timeout.
  let movedDeadline ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let waitClosedResult ← awaitCarrierTask waitTask
  let clientObsClosed ← liftIOC (LeaninQuic.ConnectionHandle.observation client)
  -- Drain any remaining carrier-wheel markers for the same instant, then observe the clock state.
  let _ ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let pendingAfter ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)
  let atDeadlineNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let clientSnapClosed ← liftIOC (Bank.snapshot bank clientAddrA)

  let _ ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let _ ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown client)

  let cases :=
    [ checkEq "server armed timer is the 2000 ms negotiated idle deadline"
        (some (2000 : Nat)) serverSnap.lastDeadlineMs,
      checkBool "probe advance moved to 1999 ms"
        (movedEarly && earlyNow == 1_999_000_000),
      checkEq "connection remains established one millisecond before deadline"
        Quic.Connection.Engine.Status.established clientObsEarly.status,
      checkEq "client close info stays none one millisecond before deadline"
        (none : Option Quic.Connection.Engine.CloseInfo) clientObsEarly.closeInfo,
      checkBool "server remains established one millisecond before deadline"
        (serverObsEarly.status == .established),
      checkBool "deadline advance fired the carrier timer at exactly 2 s"
        (movedDeadline && atDeadlineNow == 2_000_000_000),
      checkEq "waitClosed resolves .ok () at the engine deadline"
        (Except.ok () : Except CarrierError Unit) waitClosedResult,
      checkEq "client closes by idle timeout at the engine deadline"
        Quic.Connection.Engine.Status.closed clientObsClosed.status,
      checkEq "idle timeout close info is recorded"
        (some (closeInfoOf .idleTimeout 0 [])) clientObsClosed.closeInfo,
      checkEq "remaining wheel markers were drained" (0 : Nat) pendingAfter ]
  pure { name := "close-timer-deadline", cases := cases }

-- Idle timeout and waiter failure group ---------------------------------------------------

private def idleTimeoutProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPair clock bank

  let stream ← mustCarrier "open client stream"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write client stream"
    (LeaninQuic.StreamHandle.write stream (bytesOf "x"))
  let _ ← mustCarrier "flush client stream"
    (LeaninQuic.StreamHandle.flush stream)
  let serverStream ← mustCarrier "accept server stream"
    (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let _ ← mustCarrier "server reads client byte"
    (LeaninQuic.StreamHandle.read serverStream 4)

  let localClosedStream ← mustCarrier "open locally closed stream"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "close stream locally"
    (LeaninQuic.StreamHandle.close localClosedStream)

  -- Park a pending read and a pending accept before the idle timeout fires.
  let readTask ← spawnCarrierTask (LeaninQuic.StreamHandle.read stream 4)
  let acceptTask ← spawnCarrierTask
    (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  Bank.awaitAllParked bank [clientAddrA, serverAddr]

  let waitClientTask ← spawnCarrierTask
    (LeaninQuic.ConnectionHandle.waitClosed client)
  let waitServerTask ← spawnCarrierTask
    (LeaninQuic.ConnectionHandle.waitClosed serverConn)
  Bank.awaitAllParked bank [clientAddrA, serverAddr]

  -- Advance twice: once per carrier-wheel timer marker at the 2 s idle deadline.
  let _ ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let _ ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let clientWait ← awaitCarrierTask waitClientTask
  let serverWait ← awaitCarrierTask waitServerTask
  let readResult ← awaitCarrierTask readTask
  let acceptResult ← awaitCarrierTask acceptTask

  let clientObs ← liftIOC (LeaninQuic.ConnectionHandle.observation client)
  let serverObs ← liftIOC (LeaninQuic.ConnectionHandle.observation serverConn)
  let writeAfter ← expectCarrierError "write after connection close"
    (LeaninQuic.StreamHandle.write stream (bytesOf "y"))
  let flushAfter ← expectCarrierError "flush after connection close"
    (LeaninQuic.StreamHandle.flush stream)
  let finishAfter ← expectCarrierError "finish after connection close"
    (LeaninQuic.StreamHandle.finish stream)
  let resetAfter ← expectCarrierError "reset after connection close"
    (LeaninQuic.StreamHandle.reset stream 1)
  let stopAfter ← expectCarrierError "stopSending after connection close"
    (LeaninQuic.StreamHandle.stopSending stream 1)
  let readAfter ← expectCarrierError "read after connection close"
    (LeaninQuic.StreamHandle.read stream 4)
  let localWriteAfter ← expectCarrierError "locally closed handle write"
    (LeaninQuic.StreamHandle.write localClosedStream (bytesOf "z"))
  let reopenAfter ← expectCarrierError "openStream after connection close"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let closeAgain ← expectCarrierError "close after connection close"
    (LeaninQuic.ConnectionHandle.close client 0 [])

  let serverPendingTimers ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)
  let _ ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let _ ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown client)
  let finalPending ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkEq "client waitClosed resolves at idle timeout"
        (Except.ok () : Except CarrierError Unit) clientWait,
      checkEq "server waitClosed resolves at idle timeout"
        (Except.ok () : Except CarrierError Unit) serverWait,
      checkEq "client observation records idle timeout close"
        (some (closeInfoOf .idleTimeout 0 [])) clientObs.closeInfo,
      checkEq "server observation records idle timeout close"
        (some (closeInfoOf .idleTimeout 0 [])) serverObs.closeInfo,
      checkBool "client status is closed" (clientObs.status == .closed),
      checkBool "server status is closed" (serverObs.status == .closed),
      checkEq "pending read fails with engine connectionClosed"
        (Except.error (CarrierError.engine .connectionClosed) : Except CarrierError ReadResult)
        readResult,
      checkEq "pending accept fails with engine connectionClosed"
        (some (CarrierError.engine .connectionClosed)) (carrierErrorOf acceptResult),
      checkEq "write after connection close refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) writeAfter,
      checkEq "flush after connection close refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) flushAfter,
      checkEq "finish after connection close refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) finishAfter,
      checkEq "reset after connection close refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) resetAfter,
      checkEq "stopSending after connection close refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) stopAfter,
      checkEq "read after connection close refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) readAfter,
      checkEq "local stream close stays distinct as handleClosed"
        CarrierError.handleClosed localWriteAfter,
      checkEq "openStream after connection close refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) reopenAfter,
      checkEq "second close refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) closeAgain,
      checkEq "no harness timers remain after idle close" (0 : Nat) serverPendingTimers,
      checkEq "no harness timers remain after shutdown" (0 : Nat) finalPending ]
  pure { name := "close-idle-timeout", cases := cases }

-- Local transport close and drain deadline group -----------------------------------------

private def localTransportCloseProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPair clock bank

  let stream ← mustCarrier "open client stream"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write seed"
    (LeaninQuic.StreamHandle.write stream (bytesOf "seed"))
  let _ ← mustCarrier "flush seed"
    (LeaninQuic.StreamHandle.flush stream)
  let serverStream ← mustCarrier "accept seed stream"
    (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let _ ← mustCarrier "server reads seed"
    (LeaninQuic.StreamHandle.read serverStream 4)

  let waitClientTask ← spawnCarrierTask
    (LeaninQuic.ConnectionHandle.waitClosed client)
  let preCloseSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let closeRes ← captureCarrier
    (LeaninQuic.ConnectionHandle.close client 7 (bytesOf "bye"))
  Bank.awaitParkedRetained bank clientAddrA (after := some preCloseSnap.parkCount)
  let snapClosing ← liftIOC (Bank.snapshot bank clientAddrA)
  let obsClosing ← liftIOC (LeaninQuic.ConnectionHandle.observation client)
  let pendingClosing ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)
  -- The server loop receives the CONNECTION_CLOSE datagram and records a peer close.
  let waitServer ← captureCarrier
    (LeaninQuic.ConnectionHandle.waitClosed serverConn)
  let obsServer ← liftIOC (LeaninQuic.ConnectionHandle.observation serverConn)

  -- Every stream and connection operation after a local close refuses typed.
  let writeAfter ← expectCarrierError "write after close"
    (LeaninQuic.StreamHandle.write stream (bytesOf "x"))
  let flushAfter ← expectCarrierError "flush after close"
    (LeaninQuic.StreamHandle.flush stream)
  let finishAfter ← expectCarrierError "finish after close"
    (LeaninQuic.StreamHandle.finish stream)
  let resetAfter ← expectCarrierError "reset after close"
    (LeaninQuic.StreamHandle.reset stream 1)
  let stopAfter ← expectCarrierError "stopSending after close"
    (LeaninQuic.StreamHandle.stopSending stream 1)
  let readAfter ← expectCarrierError "read after close"
    (LeaninQuic.StreamHandle.read stream 4)
  let openAfter ← expectCarrierError "openStream after close"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let closeAgain ← expectCarrierError "close after close"
    (LeaninQuic.ConnectionHandle.close client 0 [])

  -- The closing drain deadline is 3 s; a probe at 2.999 s must leave it closing.
  let _ ← liftIOC (LeanIn.Runtime.HarnessClock.schedule hc 2_999_000_000 (pure ()))
  let movedProbe ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let nowProbe ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingProbe ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)
  let obsProbe ← liftIOC (LeaninQuic.ConnectionHandle.observation client)
  let movedDrain ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let nowAfterDrain ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let waitClient ← awaitCarrierTask waitClientTask
  let obsClosed ← liftIOC (LeaninQuic.ConnectionHandle.observation client)
  let pendingBeforeClose ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let shutdownClient ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown client)
  let finalPending ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let localInfo := closeInfoOf .local 7 (bytesOf "bye")
  let peerInfo := closeInfoOf .peer 7 (bytesOf "bye") (some 0)
  let cases :=
    [ checkEq "client close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeRes,
      checkBool "client close sends a CONNECTION_CLOSE datagram"
        (snapClosing.sendLog.length > preCloseSnap.sendLog.length),
      checkEq "client enters closing with local close information"
        (some localInfo) obsClosing.closeInfo,
      checkBool "client status is closing after close request"
        (obsClosing.status == .closing),
      checkBool "closing drain timer is armed after close command"
        (pendingClosing > 0),
      checkEq "server waitClosed resolves on the peer close frame"
        (Except.ok () : Except CarrierError Unit) waitServer,
      checkEq "server observation records peer transport close"
        (some peerInfo) obsServer.closeInfo,
      checkBool "server status is closed after peer close"
        (obsServer.status == .closed),
      checkEq "write after local close refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) writeAfter,
      checkEq "flush after local close refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) flushAfter,
      checkEq "finish after local close refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) finishAfter,
      checkEq "reset after local close refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) resetAfter,
      checkEq "stopSending after local close refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) stopAfter,
      checkEq "read after local close refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) readAfter,
      checkEq "openStream after local close refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) openAfter,
      checkEq "second close refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) closeAgain,
      checkBool "probe advance moves to 2999 ms"
        (movedProbe && nowProbe == 2_999_000_000),
      checkBool "connection remains closing one millisecond before drain deadline"
        (obsProbe.status == .closing),
      checkBool "closing drain timer remains armed one millisecond before deadline"
        (pendingProbe > 0),
      checkBool "drain advance reached at or after 3000 ms"
        (movedDrain && nowAfterDrain >= 3_000_000_000),
      checkEq "waitClosed resolves .ok () when the drain deadline completes"
        (Except.ok () : Except CarrierError Unit) waitClient,
      checkEq "close completion records closed status with local close info"
        (some localInfo) obsClosed.closeInfo,
      checkBool "close completion transitions status to closed"
        (obsClosed.status == .closed),
      checkEq "closing timer retired after completion" (0 : Nat) pendingBeforeClose,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClient,
      checkEq "no harness timers remain" (0 : Nat) finalPending ]
  pure { name := "close-local-transport", cases := cases }

-- Local application close group ----------------------------------------------------------

private def localApplicationCloseProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPair clock bank

  let waitClientTask ← spawnCarrierTask
    (LeaninQuic.ConnectionHandle.waitClosed client)
  let preCloseSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let closeRes ← captureCarrier
    (LeaninQuic.ConnectionHandle.closeApplication client 0x42 (bytesOf "appbye"))
  Bank.awaitParkedRetained bank clientAddrA (after := some preCloseSnap.parkCount)
  let snapClosing ← liftIOC (Bank.snapshot bank clientAddrA)
  let obsClosing ← liftIOC (LeaninQuic.ConnectionHandle.observation client)
  let pendingClosing ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)
  let waitServer ← captureCarrier
    (LeaninQuic.ConnectionHandle.waitClosed serverConn)
  let obsServer ← liftIOC (LeaninQuic.ConnectionHandle.observation serverConn)

  let movedDrain ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let nowAfterDrain ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let waitClient ← awaitCarrierTask waitClientTask
  let obsClosed ← liftIOC (LeaninQuic.ConnectionHandle.observation client)
  let pendingBeforeClose ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let shutdownClient ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown client)
  let finalPending ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let localInfo := closeInfoOf .local 0x42 (bytesOf "appbye")
  let peerInfo := closeInfoOf .peer 0x42 (bytesOf "appbye") none
  let cases :=
    [ checkEq "application close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeRes,
      checkBool "application close sends a CONNECTION_CLOSE datagram"
        (snapClosing.sendLog.length > preCloseSnap.sendLog.length),
      checkEq "client enters closing with local application close info"
        (some localInfo) obsClosing.closeInfo,
      checkBool "client status is closing after application close"
        (obsClosing.status == .closing),
      checkBool "application close drain timer is armed after close command"
        (pendingClosing > 0),
      checkEq "server waitClosed resolves on the application peer close"
        (Except.ok () : Except CarrierError Unit) waitServer,
      checkEq "server observation records peer application close"
        (some peerInfo) obsServer.closeInfo,
      checkBool "server status is closed after peer application close"
        (obsServer.status == .closed),
      checkBool "drain advance reached at or after 3000 ms"
        (movedDrain && nowAfterDrain >= 3_000_000_000),
      checkEq "waitClosed resolves when drain completes"
        (Except.ok () : Except CarrierError Unit) waitClient,
      checkEq "client close completion keeps local application close info"
        (some localInfo) obsClosed.closeInfo,
      checkBool "client status transitions to closed after drain"
        (obsClosed.status == .closed),
      checkEq "application close timer retired after completion"
        (0 : Nat) pendingBeforeClose,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClient,
      checkEq "no harness timers remain" (0 : Nat) finalPending ]
  pure { name := "close-local-application", cases := cases }

-- Server connection close and teardown group ----------------------------------------------

private def serverTeardownProgram (hc : LeanIn.Runtime.HarnessClock) :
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

  -- Establish a stream on connection A before closing it.
  let streamA ← mustCarrier "open stream on A"
    (LeaninQuic.ConnectionHandle.openStream connA .bidi)
  let _ ← mustCarrier "write stream A"
    (LeaninQuic.StreamHandle.write streamA (bytesOf "a"))
  let _ ← mustCarrier "flush stream A"
    (LeaninQuic.StreamHandle.flush streamA)
  let peerStreamA ← mustCarrier "client accepts stream A"
    (LeaninQuic.ConnectionHandle.acceptStream clientA)
  let _ ← mustCarrier "client reads stream A"
    (LeaninQuic.StreamHandle.read peerStreamA 4)

  let waitConnATask ← spawnCarrierTask
    (LeaninQuic.ConnectionHandle.waitClosed connA)
  let preCloseServerSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let closeARes ← captureCarrier
    (LeaninQuic.ConnectionHandle.close connA 5 (bytesOf "srvbye"))
  let obsClosing ← liftIOC (LeaninQuic.ConnectionHandle.observation connA)
  Bank.awaitParked bank serverAddr (after := some preCloseServerSnap.parkCount)
  let snapClosing ← liftIOC (Bank.snapshot bank serverAddr)

  let waitClientA ← captureCarrier
    (LeaninQuic.ConnectionHandle.waitClosed clientA)
  let obsClientA ← liftIOC (LeaninQuic.ConnectionHandle.observation clientA)
  let streamAfterA ← expectCarrierError "stream op after server connection close"
    (LeaninQuic.StreamHandle.write streamA (bytesOf "x"))
  let openAfterA ← expectCarrierError "openStream after server connection close"
    (LeaninQuic.ConnectionHandle.openStream connA .bidi)
  let obsAfterA ← liftIOC (LeaninQuic.ConnectionHandle.observation connA)

  -- Connection B on the shared server endpoint remains fully usable.
  let streamB ← mustCarrier "open stream on B"
    (LeaninQuic.ConnectionHandle.openStream connB .bidi)
  let _ ← mustCarrier "write stream B"
    (LeaninQuic.StreamHandle.write streamB (bytesOf "b"))
  let _ ← mustCarrier "flush stream B"
    (LeaninQuic.StreamHandle.flush streamB)
  let peerStreamB ← mustCarrier "client B accepts stream B"
    (LeaninQuic.ConnectionHandle.acceptStream clientB)
  let readB ← mustCarrier "client B reads stream B"
    (LeaninQuic.StreamHandle.read peerStreamB 4)

  -- Shut down connection B (server-side) and client B before completing A's drain.
  let preShutdownSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let shutdownConnB ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown connB)
  let shutdownClientB ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown clientB)
  Bank.awaitParked bank serverAddr (after := some preShutdownSnap.parkCount)
  let snapAfterShutdownB ← liftIOC (Bank.snapshot bank serverAddr)

  -- Advance to connection A's 3 s closing drain deadline.
  let _ ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let waitConnA ← awaitCarrierTask waitConnATask
  let obsFinalA ← liftIOC (LeaninQuic.ConnectionHandle.observation connA)
  let waitAfterDrain ← captureCarrier (LeaninQuic.ConnectionHandle.waitClosed connA)
  let openAfterDrain ← expectCarrierError "openStream after server drain"
    (LeaninQuic.ConnectionHandle.openStream connA .bidi)
  let closeAfterDrain ← expectCarrierError "close after server drain"
    (LeaninQuic.ConnectionHandle.close connA 0 [])
  let pendingBeforeServerClose ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let closeServerSecond ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let shutdownClientA ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown clientA)
  let snapServerFinal ← liftIOC (Bank.snapshot bank serverAddr)
  let snapClientAFinal ← liftIOC (Bank.snapshot bank clientAddrA)
  let snapClientBFinal ← liftIOC (Bank.snapshot bank clientAddrB)
  let finalPending ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let localInfo := closeInfoOf .local 5 (bytesOf "srvbye")
  let peerInfo := closeInfoOf .peer 5 (bytesOf "srvbye") (some 0)
  let cases :=
    [ checkEq "server connection close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeARes,
      checkEq "server connection enters closing with local close info"
        (some localInfo) obsClosing.closeInfo,
      checkBool "server connection status is closing"
        (obsClosing.status == .closing),
      checkBool "server connection close sends its CONNECTION_CLOSE"
        (snapClosing.sendLog.length > preCloseServerSnap.sendLog.length),
      checkEq "client A waitClosed resolves on server's peer close"
        (Except.ok () : Except CarrierError Unit) waitClientA,
      checkEq "client A observation records peer close"
        (some peerInfo) obsClientA.closeInfo,
      checkBool "client A status is closed" (obsClientA.status == .closed),
      checkEq "stream handle on closed server connection refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) streamAfterA,
      checkEq "openStream on closed server connection refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) openAfterA,
      checkBool "server connection observation keeps closing state before drain"
        (obsAfterA.status == .closing),
      checkEq "connection B stream exchange still works on shared endpoint"
        (ReadResult.data (bytesOf "b") false) readB,
      checkEq "server connection B shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownConnB,
      checkEq "client B shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClientB,
      checkEq "shared server endpoint is not closed by connection teardown or shutdown"
        (0 : Nat) snapAfterShutdownB.closeCount,
      checkEq "connection A waitClosed resolves at drain deadline"
        (Except.ok () : Except CarrierError Unit) waitConnA,
      checkEq "connection A close completion keeps local close info"
        (some localInfo) obsFinalA.closeInfo,
      checkBool "connection A status is closed after drain"
        (obsFinalA.status == .closed),
      checkEq "waitClosed after server teardown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) waitAfterDrain,
      checkEq "openStream after server teardown refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) openAfterDrain,
      checkEq "close after server teardown refuses engine connectionClosed"
        (CarrierError.engine .connectionClosed) closeAfterDrain,
      checkEq "closing timer retired after server connection close"
        (0 : Nat) pendingBeforeServerClose,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "second server close resolves .error .handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) closeServerSecond,
      checkEq "shared server endpoint closes exactly once"
        (1 : Nat) snapServerFinal.closeCount,
      checkEq "client A shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClientA,
      checkEq "client A endpoint closes exactly once"
        (1 : Nat) snapClientAFinal.closeCount,
      checkEq "client B endpoint closes exactly once"
        (1 : Nat) snapClientBFinal.closeCount,
      checkEq "no harness timers remain" (0 : Nat) finalPending ]
  pure { name := "close-server-teardown", cases := cases }

-- Loopback timer and close checks over pinned LeanIn clients -----------------------------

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

private def liftCarrier {α : Type} (action : LeanIn.Task.EAsync CarrierError α) : IOAsync α :=
  ⟨fun k ctx => action.step (fun result ctx' => k (match result with
    | .ok value => .ok value
    | .error error => .error (.userError (reprStr error))) ctx') ctx⟩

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

private def loopbackTimerProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let peerClient ← liftNet
    (LeanIn.Net.Udp.PinnedClient.«open» (LeanIn.Runtime.loopback 0))
  let peerAddr ← liftIOE (LeanIn.Net.Udp.PinnedClient.localAddr peerClient)
  let handle ← liftCarrier (LeaninQuic.Client.start (pinnedLoopbackConfig clock peerAddr))
  let clientAddr ← liftIOE (LeaninQuic.ConnectionHandle.localAddr handle)
  let (serverDriver, serverEffects) ←
    match Driver.create loopbackServerEngineConfig fakeCrypto fakeHandshakeDefault
        (some clientAddr) with
    | .error error => throw (.userError s!"peer create failed: {reprStr error}")
    | .ok result => pure result
  let initialCounters ← sendPeerActions peerClient serverDriver {} serverEffects.actions
  let peerTask ← LeanIn.Task.MonadAsync.spawn
    (peerLoop peerClient clock serverDriver initialCounters true none)
  let _ ← liftCarrier (LeaninQuic.ConnectionHandle.waitEstablished handle)
  let _ ← LeanIn.Task.MonadAwait.await peerTask
  let _ ← liftNet (LeanIn.Net.Udp.PinnedClient.close peerClient)

  -- A local stream open forces one loop turn after the handshake traffic, so the idle timer is
  -- armed on the harness clock before the virtual advance.
  let _ ← liftCarrier (LeaninQuic.ConnectionHandle.openStream handle .bidi)
  let pendingBefore ← liftIOE (LeanIn.Runtime.HarnessClock.pending hc)
  let waitTask ← LeanIn.Task.MonadAsync.spawn
    (captureCarrier (LeaninQuic.ConnectionHandle.waitClosed handle))
  let moved ← liftIOE (LeanIn.Runtime.HarnessClock.advance hc)
  let waitRes ← LeanIn.Task.MonadAwait.await waitTask
  let obs ← liftIOE (LeaninQuic.ConnectionHandle.observation handle)
  let pendingAfter ← liftIOE (LeanIn.Runtime.HarnessClock.pending hc)
  let shutdownRes ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown handle)
  let finalPending ← liftIOE (LeanIn.Runtime.HarnessClock.pending hc)

  let cases :=
    [ checkBool "client bound on loopback with a nonzero port" (addressIsLoopback clientAddr),
      checkBool "idle deadline timer is armed on the harness clock" (pendingBefore > 0),
      checkBool "virtual clock advance fired the idle timer" moved,
      checkEq "waitClosed resolves at the loopback idle timeout"
        (Except.ok () : Except CarrierError Unit) waitRes,
      checkEq "loopback observation records idle timeout close"
        (some (closeInfoOf .idleTimeout 0 [])) obs.closeInfo,
      checkBool "loopback client status is closed" (obs.status == .closed),
      checkEq "idle timer retired after loopback close" (0 : Nat) pendingAfter,
      checkEq "loopback client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownRes,
      checkEq "no harness timers remain after loopback shutdown" (0 : Nat) finalPending ]
  pure { name := "close-loopback-timer", cases := cases }

private def loopbackCloseProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let peerClient ← liftNet
    (LeanIn.Net.Udp.PinnedClient.«open» (LeanIn.Runtime.loopback 0))
  let peerAddr ← liftIOE (LeanIn.Net.Udp.PinnedClient.localAddr peerClient)
  let handle ← liftCarrier (LeaninQuic.Client.start (pinnedLoopbackConfig clock peerAddr))
  let clientAddr ← liftIOE (LeaninQuic.ConnectionHandle.localAddr handle)
  let (serverDriver, serverEffects) ←
    match Driver.create loopbackServerEngineConfig fakeCrypto fakeHandshakeDefault
        (some clientAddr) with
    | .error error => throw (.userError s!"peer create failed: {reprStr error}")
    | .ok result => pure result
  let initialCounters ← sendPeerActions peerClient serverDriver {} serverEffects.actions
  let closedCell ← liftIOE
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join
      (Except IO.Error ConnectionObservation)))
  let peerTask ← LeanIn.Task.MonadAsync.spawn
    (peerLoop peerClient clock serverDriver initialCounters false (some closedCell))
  let _ ← liftCarrier (LeaninQuic.ConnectionHandle.waitEstablished handle)
  let closeRes ← captureCarrier
    (LeaninQuic.ConnectionHandle.closeApplication handle 0x42 (bytesOf "loopbye"))
  let obsClosing ← liftIOE (LeaninQuic.ConnectionHandle.observation handle)
  let peerObs ← awaitJoinResult closedCell
  let _ ← LeanIn.Task.MonadAwait.await peerTask
  let _ ← liftNet (LeanIn.Net.Udp.PinnedClient.close peerClient)
  let shutdownRes ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown handle)
  let finalPending ← liftIOE (LeanIn.Runtime.HarnessClock.pending hc)
  let peerSnapshot : Option ConnectionObservation :=
    match peerObs with
    | Except.ok obs => some obs
    | Except.error _ => none

  let localInfo := closeInfoOf .local 0x42 (bytesOf "loopbye")
  let peerInfo := closeInfoOf .peer 0x42 (bytesOf "loopbye") none
  let cases :=
    [ checkEq "loopback closeApplication resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeRes,
      checkEq "loopback client enters closing with local close info"
        (some localInfo) obsClosing.closeInfo,
      checkBool "loopback client status is closing"
        (obsClosing.status == .closing),
      checkEq "loopback peer observes the application close frame"
        (some peerInfo) (peerSnapshot.bind fun obs => obs.closeInfo),
      checkEq "loopback peer status is closed"
        (some Quic.Connection.Engine.Status.closed)
        (peerSnapshot.map fun obs => obs.status),
      checkEq "loopback client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownRes,
      checkEq "no harness timers remain after loopback close" (0 : Nat) finalPending ]
  pure { name := "close-loopback", cases := cases }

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

/-- Run the timer and close check groups on LeanIn carrier executors with virtual clocks. -/
def closeGroups : IO (List CheckGroup) := do
  let deadline ← runAsyncScenario "close-timer-deadline" timerDeadlineProgram
  let idle ← runAsyncScenario "close-idle-timeout" idleTimeoutProgram
  let transport ← runAsyncScenario "close-local-transport" localTransportCloseProgram
  let application ←
    runAsyncScenario "close-local-application" localApplicationCloseProgram
  let teardown ← runAsyncScenario "close-server-teardown" serverTeardownProgram
  let loopbackTimer ← runAsyncScenario "close-loopback-timer" loopbackTimerProgram
  let loopbackClose ← runAsyncScenario "close-loopback" loopbackCloseProgram
  pure [deadline, idle, transport, application, teardown, loopbackTimer, loopbackClose]

end CloseInternal

/-- Timer and connection-close check groups over the public `LeaninQuic` surface. -/
def closeGroups : IO (List CheckGroup) :=
  CloseInternal.closeGroups

end LeaninQuicCheck
