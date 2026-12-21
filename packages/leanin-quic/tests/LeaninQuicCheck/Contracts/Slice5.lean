import LeaninQuic
import LeaninQuicCheck.Check
import LeaninQuicCheck.Crypto
import LeaninQuicCheck.Handshake
import LeanIn
import LeanIn.Net.Udp

/-!
# Slice 5 timer and connection-close behavior contracts

Deterministic scenarios exercise the public `LeaninQuic` timer and connection-close surface:
engine deadline scheduling on the injected clock, idle-timeout waiter failure and local-close
versus connection-close stream-handle distinction, transport and application connection close
with the closing drain deadline, immediate peer close notification, server connection teardown
over a shared endpoint, and loopback timer/close checks over pinned LeanIn clients. In-memory
scenarios use a private multi-endpoint bank with the package's deterministic fake crypto and
handshake seams and an explicit `LeanIn.Runtime.HarnessClock`; the loopback scenarios use the
pinned LeanIn UDP client with the same fake seams and explicit clock. No wall-clock sleep or
socket timeout assertion appears anywhere.
-/

namespace LeaninQuicCheck

namespace Slice5Internal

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

private def observe (handle : ConnectionHandle) : IOAsync ConnectionObservation :=
  liftIOC (LeaninQuic.ConnectionHandle.observation handle)

private def closeInfoOf (source : Quic.Connection.Engine.CloseSource)
    (errorCode : Nat) (reason : Quic.Bytes)
    (frameType : Option Nat := none) : Quic.Connection.Engine.CloseInfo :=
  { errorCode := errorCode, frameType := frameType, reason := reason, source := source }

-- In-memory multi-endpoint fixture ---------------------------------------------------------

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
  lastDeadlineFireAt : Option Nat := none
  closeCount : Nat := 0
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
        pure ({ sendLog := [], sentBytes := 0, sendCalls := 0, closeCount := 0,
                dataDelivered := 0, parkCount := 0, parked := false,
                lastDeadlineMs := none, lastDeadlineFireAt := none } : EndpointSnapshot)
    | some state =>
        pure ({ sendLog := state.sendLog
                sentBytes := state.sentBytes
                sendCalls := state.sendCalls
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

/-- Spawn a command task and wait for the endpoint to re-park at a park count strictly newer
than the snapshot taken before the spawn. -/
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

-- Scenario: timer deadline arming, early probe, idle timeout close ------------------------

private def timerDeadlineProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPair clock bank
  let clientSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let serverSnap ← liftIOC (Bank.snapshot bank serverAddr)

  -- A waitClosed waiter parks while the connection is still open.
  let waitTask ← spawnClientAndPark bank clientAddrA client
    (LeaninQuic.ConnectionHandle.waitClosed client)

  -- A probe timer one millisecond before the 2 s negotiated idle deadline must not close it.
  let _ ← liftIOC (LeanIn.Runtime.HarnessClock.schedule hc 1_999_000_000 (pure ()))
  let movedEarly ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let earlyNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let clientObsEarly ← observe client
  let serverObsEarly ← observe serverConn
  let clientSnapEarly ← liftIOC (Bank.snapshot bank clientAddrA)

  -- Advance twice to move through both endpoints' 2 s idle deadline markers.
  let _ ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let _ ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let waitClosedResult ← awaitCarrierTask waitTask
  let clientObsClosed ← observe client
  let serverObsClosed ← observe serverConn
  let clientSnapClosed ← liftIOC (Bank.snapshot bank clientAddrA)
  let deadlineNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)

  -- Drain any remaining same-instant wheel markers for the deadline instant, then observe.
  let pendingMid ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)
  let _ ← if pendingMid > 0 then
      liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
    else pure false
  let pendingAfter ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let shutdownClient ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown client)
  let finalPending ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let idleInfo := closeInfoOf .idleTimeout 0 []
  let cases :=
    [ checkEq "server armed timer is the 2000 ms negotiated idle deadline"
        (some (2000 : Nat)) serverSnap.lastDeadlineMs,
      checkBool "probe advance moved to 1999 ms"
        (movedEarly && earlyNow == 1_999_000_000),
      checkEq "client remains established one millisecond before deadline"
        Quic.Connection.Engine.Status.established clientObsEarly.status,
      checkEq "client close info stays none one millisecond before deadline"
        (none : Option Quic.Connection.Engine.CloseInfo) clientObsEarly.closeInfo,
      checkEq "server remains established one millisecond before deadline"
        Quic.Connection.Engine.Status.established serverObsEarly.status,
      checkBool "clock instant at deadline completion is at or after 2 s"
        (deadlineNow >= 2_000_000_000),
      checkEq "waitClosed resolves .ok () at the engine deadline"
        (Except.ok () : Except CarrierError Unit) waitClosedResult,
      checkEq "client status is closed at the idle deadline"
        Quic.Connection.Engine.Status.closed clientObsClosed.status,
      checkEq "client observation records idle-timeout close information"
        (some idleInfo) clientObsClosed.closeInfo,
      checkEq "server status is closed at the idle deadline"
        Quic.Connection.Engine.Status.closed serverObsClosed.status,
      checkEq "server observation records idle-timeout close information"
        (some idleInfo) serverObsClosed.closeInfo,
      checkEq "idle timer retired after close" (0 : Nat) pendingAfter,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClient,
      checkEq "no harness timers remain after cleanup" (0 : Nat) finalPending ]
  pure { name := "slice5-timer-deadline", cases := cases }

-- Scenario: idle timeout waiter failure and local vs connection close distinction ----------

private def idleWaiterDistinctionProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPair clock bank

  -- Step 1: seed stream exchange works and settles.
  let active ← mustCarrier "open active stream"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write active"
    (LeaninQuic.StreamHandle.write active (bytesOf "x"))
  let preServerSeed ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "flush active"
    (LeaninQuic.StreamHandle.flush active)
  Bank.awaitIdle bank serverAddr (preServerSeed.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let serverStream ← mustCarrier "accept server stream"
    (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let readX ← mustCarrier "server reads x"
    (LeaninQuic.StreamHandle.read serverStream 4)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  -- Step 2: locally close a second stream handle; active stays open.
  let localClosed ← mustCarrier "open localClosed stream"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "close localClosed handle"
    (LeaninQuic.StreamHandle.close localClosed)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let closedLocalBefore ← liftIOC (LeaninQuic.StreamHandle.closed localClosed)
  let closedActiveBefore ← liftIOC (LeaninQuic.StreamHandle.closed active)

  -- Step 3: park a read, an accept, and both waitClosed waiters.
  let readTask ← spawnClientAndPark bank clientAddrA client
    (LeaninQuic.StreamHandle.read active 4)
  let acceptTask ← spawnAndPark bank serverAddr
    (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let waitClientTask ← spawnClientAndPark bank clientAddrA client
    (LeaninQuic.ConnectionHandle.waitClosed client)
  let waitServerTask ← spawnAndPark bank serverAddr
    (LeaninQuic.ConnectionHandle.waitClosed serverConn)

  -- Step 4: advance twice to fire both 2 s idle timers.
  let _ ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let _ ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let waitClientRes ← awaitCarrierTask waitClientTask
  let waitServerRes ← awaitCarrierTask waitServerTask
  let readRes ← awaitCarrierTask readTask
  let acceptRes ← awaitCarrierTask acceptTask
  let clientObs ← observe client
  let serverObs ← observe serverConn

  -- Step 5: post-close operations distinguish connection close from local handle close.
  let writeActive ← captureCarrier
    (LeaninQuic.StreamHandle.write active (bytesOf "y"))
  let flushActive ← captureCarrier (LeaninQuic.StreamHandle.flush active)
  let finishActive ← captureCarrier (LeaninQuic.StreamHandle.finish active)
  let resetActive ← captureCarrier (LeaninQuic.StreamHandle.reset active 1)
  let stopActive ← captureCarrier (LeaninQuic.StreamHandle.stopSending active 1)
  let readActive ← captureCarrier (LeaninQuic.StreamHandle.read active 4)
  let writeLocalClosed ← captureCarrier
    (LeaninQuic.StreamHandle.write localClosed (bytesOf "z"))
  let openAfter ← captureCarrier
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let closeAfter ← captureCarrier (LeaninQuic.ConnectionHandle.close client 0 [])
  let closedActiveAfter ← liftIOC (LeaninQuic.StreamHandle.closed active)
  let closedLocalAfter ← liftIOC (LeaninQuic.StreamHandle.closed localClosed)

  let pendingBeforeCleanup ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)
  let shutdownClient ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let finalPending ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let idleInfo := closeInfoOf .idleTimeout 0 []
  let engineClosed : CarrierError := .engine .connectionClosed
  let cases :=
    [ checkEq "seed read returns written byte without FIN"
        (ReadResult.data (bytesOf "x") false) readX,
      checkEq "active stream handle is open before connection close" false closedActiveBefore,
      checkEq "locally closed handle is closed before connection close" true closedLocalBefore,
      checkEq "client waitClosed resolves at idle timeout"
        (Except.ok () : Except CarrierError Unit) waitClientRes,
      checkEq "server waitClosed resolves at idle timeout"
        (Except.ok () : Except CarrierError Unit) waitServerRes,
      checkEq "client observation records idle-timeout close info"
        (some idleInfo) clientObs.closeInfo,
      checkEq "server observation records idle-timeout close info"
        (some idleInfo) serverObs.closeInfo,
      checkEq "client status is closed after idle timeout"
        Quic.Connection.Engine.Status.closed clientObs.status,
      checkEq "server status is closed after idle timeout"
        Quic.Connection.Engine.Status.closed serverObs.status,
      checkEq "pending client read fails engine connectionClosed"
        (Except.error engineClosed : Except CarrierError ReadResult) readRes,
      checkEq "pending server accept fails engine connectionClosed"
        (some engineClosed) (carrierErrorOf acceptRes),
      checkEq "write on connection-closed stream refuses engine connectionClosed"
        (Except.error engineClosed : Except CarrierError Unit) writeActive,
      checkEq "flush on connection-closed stream refuses engine connectionClosed"
        (Except.error engineClosed : Except CarrierError Unit) flushActive,
      checkEq "finish on connection-closed stream refuses engine connectionClosed"
        (Except.error engineClosed : Except CarrierError Unit) finishActive,
      checkEq "reset on connection-closed stream refuses engine connectionClosed"
        (Except.error engineClosed : Except CarrierError Unit) resetActive,
      checkEq "stopSending on connection-closed stream refuses engine connectionClosed"
        (Except.error engineClosed : Except CarrierError Unit) stopActive,
      checkEq "read on connection-closed stream refuses engine connectionClosed"
        (Except.error engineClosed : Except CarrierError ReadResult) readActive,
      checkEq "write on locally closed stream refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) writeLocalClosed,
      checkEq "connection-closed stream handle reports closed" true closedActiveAfter,
      checkEq "locally closed stream handle remains closed" true closedLocalAfter,
      checkEq "openStream after idle close refuses engine connectionClosed"
        (some engineClosed) (carrierErrorOf openAfter),
      checkEq "second close after idle close refuses engine connectionClosed"
        (Except.error engineClosed : Except CarrierError Unit) closeAfter,
      checkEq "idle timers retired before cleanup" (0 : Nat) pendingBeforeCleanup,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClient,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "no harness timers remain after cleanup" (0 : Nat) finalPending ]
  pure { name := "slice5-idle-waiter-distinction", cases := cases }

-- Scenario: local transport close, peer close frame and drain deadline --------------------

private def localCloseTransportProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPair clock bank

  -- Step 1: seed stream exchange.
  let s ← mustCarrier "open seed stream"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write seed"
    (LeaninQuic.StreamHandle.write s (bytesOf "seed"))
  let preServerSeed ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "flush seed"
    (LeaninQuic.StreamHandle.flush s)
  Bank.awaitIdle bank serverAddr (preServerSeed.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let serverStream ← mustCarrier "accept seed stream"
    (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let _ ← mustCarrier "server reads seed"
    (LeaninQuic.StreamHandle.read serverStream 4)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  -- Step 2: spawn waitClosed, then close the connection with code 7 and reason "bye".
  let waitClientTask ← spawnClientAndPark bank clientAddrA client
    (LeaninQuic.ConnectionHandle.waitClosed client)
  let preCloseSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let closeRes ← captureCarrier
    (LeaninQuic.ConnectionHandle.close client 7 (bytesOf "bye"))
  Bank.awaitParkedRetained bank clientAddrA (after := some preCloseSnap.parkCount)
  let snapClosing ← liftIOC (Bank.snapshot bank clientAddrA)
  let obsClosing ← observe client
  let pendingClosing ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  -- Step 3: server observes the peer close frame without advancing the clock.
  let waitServer ← captureCarrier
    (LeaninQuic.ConnectionHandle.waitClosed serverConn)
  let obsServer ← observe serverConn
  let writeAfter ← captureCarrier
    (LeaninQuic.StreamHandle.write s (bytesOf "x"))
  let flushAfter ← captureCarrier (LeaninQuic.StreamHandle.flush s)
  let finishAfter ← captureCarrier (LeaninQuic.StreamHandle.finish s)
  let resetAfter ← captureCarrier (LeaninQuic.StreamHandle.reset s 1)
  let stopAfter ← captureCarrier (LeaninQuic.StreamHandle.stopSending s 1)
  let readAfter ← captureCarrier (LeaninQuic.StreamHandle.read s 4)
  let openAfter ← captureCarrier
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let closeAgain ← captureCarrier (LeaninQuic.ConnectionHandle.close client 0 [])

  -- Step 4: probe at 2.999 s must not fire the 3 s closing drain deadline.
  let _ ← liftIOC (LeanIn.Runtime.HarnessClock.schedule hc 2_999_000_000 (pure ()))
  let movedProbe ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let nowProbe ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingProbe ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)
  let obsProbe ← observe client
  let snapProbe ← liftIOC (Bank.snapshot bank clientAddrA)

  -- Step 5: advance to the closing drain deadline and await local close completion.
  let movedDrain ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let nowAfterDrain ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let waitClient ← awaitCarrierTask waitClientTask
  let obsClosed ← observe client
  let pendingBeforeClose ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  -- Step 6: cleanup.
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let shutdownClient ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown client)
  let finalPending ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let localInfo := closeInfoOf .local 7 (bytesOf "bye")
  let peerInfo := closeInfoOf .peer 7 (bytesOf "bye") (some 0)
  let engineClosed : CarrierError := .engine .connectionClosed
  let cases :=
    [ checkEq "client close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeRes,
      checkBool "client close grows the endpoint send log"
        (snapClosing.sendLog.length > preCloseSnap.sendLog.length),
      checkBool "closing drain deadline timer is armed after close command"
        (pendingClosing > 0),
      checkBool "client endpoint re-parked after close command" snapClosing.parked,
      checkEq "client observation reports closing with local close info"
        (some localInfo) obsClosing.closeInfo,
      checkEq "client status is closing after local close"
        Quic.Connection.Engine.Status.closing obsClosing.status,
      checkEq "server waitClosed resolves on the peer close frame"
        (Except.ok () : Except CarrierError Unit) waitServer,
      checkEq "server observation records peer transport close info"
        (some peerInfo) obsServer.closeInfo,
      checkEq "server status is closed after peer close"
        Quic.Connection.Engine.Status.closed obsServer.status,
      checkEq "write after close refuses engine connectionClosed"
        (Except.error engineClosed : Except CarrierError Unit) writeAfter,
      checkEq "flush after close refuses engine connectionClosed"
        (Except.error engineClosed : Except CarrierError Unit) flushAfter,
      checkEq "finish after close refuses engine connectionClosed"
        (Except.error engineClosed : Except CarrierError Unit) finishAfter,
      checkEq "reset after close refuses engine connectionClosed"
        (Except.error engineClosed : Except CarrierError Unit) resetAfter,
      checkEq "stopSending after close refuses engine connectionClosed"
        (Except.error engineClosed : Except CarrierError Unit) stopAfter,
      checkEq "read after close refuses engine connectionClosed"
        (Except.error engineClosed : Except CarrierError ReadResult) readAfter,
      checkEq "openStream after close refuses engine connectionClosed"
        (some engineClosed) (carrierErrorOf openAfter),
      checkEq "second close refuses engine connectionClosed"
        (Except.error engineClosed : Except CarrierError Unit) closeAgain,
      checkBool "probe advance moved to 2999 ms"
        (movedProbe && nowProbe == 2_999_000_000),
      checkEq "client remains closing one millisecond before drain deadline"
        Quic.Connection.Engine.Status.closing obsProbe.status,
      checkBool "closing drain timer remains armed one millisecond before deadline"
        (pendingProbe > 0),
      checkBool "drain advance reached at or after 3000 ms"
        (movedDrain && nowAfterDrain >= 3_000_000_000),
      checkEq "client waitClosed resolves .ok () at the drain deadline"
        (Except.ok () : Except CarrierError Unit) waitClient,
      checkEq "client close completion keeps local close info"
        (some localInfo) obsClosed.closeInfo,
      checkEq "client status is closed after drain completion"
        Quic.Connection.Engine.Status.closed obsClosed.status,
      checkEq "closing timer retired after drain completion"
        (0 : Nat) pendingBeforeClose,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClient,
      checkEq "no harness timers remain after cleanup" (0 : Nat) finalPending ]
  pure { name := "slice5-local-close-transport", cases := cases }

-- Scenario: application close and drain completion ---------------------------------------

private def closeApplicationProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPair clock bank

  -- Open a stream handle before the close so its later write proves the refusal.
  let streamBefore ← mustCarrier "open stream before close"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  -- Step 1: spawn waitClosed, snapshot, then application-close with code 0x42.
  let waitClientTask ← spawnClientAndPark bank clientAddrA client
    (LeaninQuic.ConnectionHandle.waitClosed client)
  let preCloseSnap ← liftIOC (Bank.snapshot bank clientAddrA)
  let closeRes ← captureCarrier
    (LeaninQuic.ConnectionHandle.closeApplication client 0x42 (bytesOf "appbye"))
  Bank.awaitParkedRetained bank clientAddrA (after := some preCloseSnap.parkCount)
  let snapClosing ← liftIOC (Bank.snapshot bank clientAddrA)
  let obsClosing ← observe client
  let pendingClosing ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  -- Step 2: server observes the peer application close frame without advancing the clock.
  let waitServer ← captureCarrier
    (LeaninQuic.ConnectionHandle.waitClosed serverConn)
  let obsServer ← observe serverConn
  let nowBeforeAdvance ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)

  -- Step 3: advance once to the 3000 ms closing drain deadline.
  let _ ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let waitClient ← awaitCarrierTask waitClientTask
  let obsClosed ← observe client
  let nowAfterAdvance ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingAfter ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  -- Step 4: post-close refusals, then cleanup.
  let openAfter ← captureCarrier
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let writeAfter ← captureCarrier
    (LeaninQuic.StreamHandle.write streamBefore (bytesOf "x"))
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let shutdownClient ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown client)
  let finalPending ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let localInfo := closeInfoOf .local 0x42 (bytesOf "appbye")
  let peerInfo := closeInfoOf .peer 0x42 (bytesOf "appbye") none
  let engineClosed : CarrierError := .engine .connectionClosed
  let cases :=
    [ checkEq "application close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeRes,
      checkBool "application close grows the endpoint send log"
        (snapClosing.sendLog.length > preCloseSnap.sendLog.length),
      checkBool "application close drain timer is armed after close command"
        (pendingClosing > 0),
      checkEq "client observation reports closing with local application close info"
        (some localInfo) obsClosing.closeInfo,
      checkEq "client status is closing after application close"
        Quic.Connection.Engine.Status.closing obsClosing.status,
      checkEq "server waitClosed resolves on the application peer close"
        (Except.ok () : Except CarrierError Unit) waitServer,
      checkEq "server observation records peer application close info"
        (some peerInfo) obsServer.closeInfo,
      checkEq "server status is closed after peer application close"
        Quic.Connection.Engine.Status.closed obsServer.status,
      checkEq "server peer close required no clock advance" (0 : Nat) nowBeforeAdvance,
      checkBool "drain advance reached the closing deadline"
        (nowAfterAdvance >= 3_000_000_000),
      checkEq "client waitClosed resolves .ok () at drain completion"
        (Except.ok () : Except CarrierError Unit) waitClient,
      checkEq "client close completion retains local application close info"
        (some localInfo) obsClosed.closeInfo,
      checkEq "client status is closed after drain completion"
        Quic.Connection.Engine.Status.closed obsClosed.status,
      checkEq "application close timer retired after completion"
        (0 : Nat) pendingAfter,
      checkEq "openStream after application close refuses engine connectionClosed"
        (some engineClosed) (carrierErrorOf openAfter),
      checkEq "write on pre-close stream refuses engine connectionClosed"
        (Except.error engineClosed : Except CarrierError Unit) writeAfter,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClient,
      checkEq "no harness timers remain after cleanup" (0 : Nat) finalPending ]
  pure { name := "slice5-close-application", cases := cases }

-- Scenario: server connection close and immediate client peer close -----------------------

private def peerCloseProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let bank ← liftIOC (Bank.new [serverAddr, clientAddrA])
  let (client, serverConn, server) ← startPair clock bank

  -- Step 1: seed stream exchange.
  let s ← mustCarrier "open seed stream"
    (LeaninQuic.ConnectionHandle.openStream client .bidi)
  let _ ← mustCarrier "write seed"
    (LeaninQuic.StreamHandle.write s (bytesOf "seed"))
  let preServerSeed ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "flush seed"
    (LeaninQuic.StreamHandle.flush s)
  Bank.awaitIdle bank serverAddr (preServerSeed.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]
  let sSrv ← mustCarrier "accept seed stream"
    (LeaninQuic.ConnectionHandle.acceptStream serverConn)
  let seedRead ← mustCarrier "server reads seed"
    (LeaninQuic.StreamHandle.read sSrv 4)
  Bank.awaitAllParked bank [serverAddr, clientAddrA]

  -- Step 2: park a read, a server-initiated-stream accept, and both waitClosed waiters.
  let readTask ← spawnClientAndPark bank clientAddrA client
    (LeaninQuic.StreamHandle.read s 4)
  let acceptTask ← spawnClientAndPark bank clientAddrA client
    (LeaninQuic.ConnectionHandle.acceptStream client)
  let waitClientTask ← spawnClientAndPark bank clientAddrA client
    (LeaninQuic.ConnectionHandle.waitClosed client)
  let waitServerTask ← spawnAndPark bank serverAddr
    (LeaninQuic.ConnectionHandle.waitClosed serverConn)

  -- Step 3: server connection closes with code 9; peer close reaches client immediately.
  let preCloseServer ← liftIOC (Bank.snapshot bank serverAddr)
  let closeRes ← captureCarrier
    (LeaninQuic.ConnectionHandle.close serverConn 9 (bytesOf "peer"))
  Bank.awaitParked bank serverAddr (after := some preCloseServer.parkCount)
  let snapAfterClose ← liftIOC (Bank.snapshot bank serverAddr)
  let obsServerClosing ← observe serverConn
  let writeAfterClose ← captureCarrier
    (LeaninQuic.StreamHandle.write sSrv (bytesOf "x"))
  let openAfterClose ← captureCarrier
    (LeaninQuic.ConnectionHandle.openStream serverConn .bidi)

  -- Step 4: await client waiters without advancing the clock.
  let waitClient ← awaitCarrierTask waitClientTask
  let readRes ← awaitCarrierTask readTask
  let acceptRes ← awaitCarrierTask acceptTask
  let obsClient ← observe client
  let nowAfterClient ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)

  -- Step 5: advance to the server connection's 3 s closing drain deadline.
  let _ ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let waitServer ← awaitCarrierTask waitServerTask
  let obsServerClosed ← observe serverConn
  let nowAfterDrain ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let pendingAfterDrain ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  -- Step 6: cleanup.
  let shutdownClient ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown client)
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let finalPending ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let localInfo := closeInfoOf .local 9 (bytesOf "peer")
  let peerInfo := closeInfoOf .peer 9 (bytesOf "peer") (some 0)
  let engineClosed : CarrierError := .engine .connectionClosed
  let cases :=
    [ checkEq "seed stream read returns written bytes without FIN"
        (ReadResult.data (bytesOf "seed") false) seedRead,
      checkEq "server connection close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeRes,
      checkBool "server connection close grows the server endpoint send log"
        (snapAfterClose.sendLog.length > preCloseServer.sendLog.length),
      checkEq "server connection observation reports closing with local close info"
        (some localInfo) obsServerClosing.closeInfo,
      checkEq "server connection status is closing after close"
        Quic.Connection.Engine.Status.closing obsServerClosing.status,
      checkEq "client waitClosed resolves immediately on peer close"
        (Except.ok () : Except CarrierError Unit) waitClient,
      checkEq "client pending read fails engine connectionClosed"
        (Except.error engineClosed : Except CarrierError ReadResult) readRes,
      checkEq "client pending accept fails engine connectionClosed"
        (some engineClosed) (carrierErrorOf acceptRes),
      checkEq "client observation records peer transport close info"
        (some peerInfo) obsClient.closeInfo,
      checkEq "client status is closed after peer close"
        Quic.Connection.Engine.Status.closed obsClient.status,
      checkEq "peer close required no clock advance" (0 : Nat) nowAfterClient,
      checkEq "server stream handle write after local close refuses engine connectionClosed"
        (Except.error engineClosed : Except CarrierError Unit) writeAfterClose,
      checkEq "server openStream after local close refuses engine connectionClosed"
        (some engineClosed) (carrierErrorOf openAfterClose),
      checkEq "server waitClosed resolves .ok () at the drain deadline"
        (Except.ok () : Except CarrierError Unit) waitServer,
      checkBool "server drain advance reached the closing deadline"
        (nowAfterDrain >= 3_000_000_000),
      checkEq "server close completion retains local close info"
        (some localInfo) obsServerClosed.closeInfo,
      checkEq "server status is closed after drain completion"
        Quic.Connection.Engine.Status.closed obsServerClosed.status,
      checkEq "closing timer retired after drain completion"
        (0 : Nat) pendingAfterDrain,
      checkEq "client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClient,
      checkEq "server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "no harness timers remain after cleanup" (0 : Nat) finalPending ]
  pure { name := "slice5-peer-close", cases := cases }

-- Scenario: server teardown, connection isolation and shared endpoint close counts --------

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

  -- Step 1: connection A stream exchange before closing A.
  let streamA ← mustCarrier "open streamA on connA"
    (LeaninQuic.ConnectionHandle.openStream connA .bidi)
  let _ ← mustCarrier "write a on streamA"
    (LeaninQuic.StreamHandle.write streamA (bytesOf "a"))
  let preClientASeed ← liftIOC (Bank.snapshot bank clientAddrA)
  let _ ← mustCarrier "flush streamA"
    (LeaninQuic.StreamHandle.flush streamA)
  Bank.awaitIdle bank clientAddrA (preClientASeed.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let peerStreamA ← mustCarrier "client A accepts streamA"
    (LeaninQuic.ConnectionHandle.acceptStream clientA)
  let readA ← mustCarrier "client A reads streamA"
    (LeaninQuic.StreamHandle.read peerStreamA 4)

  -- Step 2: spawn waitClosed on connA, snapshot, then close connection A.
  let waitConnATask ← spawnAndPark bank serverAddr
    (LeaninQuic.ConnectionHandle.waitClosed connA)
  let preCloseSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let closeARes ← captureCarrier
    (LeaninQuic.ConnectionHandle.close connA 5 (bytesOf "srvbye"))
  let obsClosingA ← observe connA
  Bank.awaitParked bank serverAddr (after := some preCloseSnap.parkCount)
  let snapAfterCloseA ← liftIOC (Bank.snapshot bank serverAddr)

  -- Step 3: client A observes peer close; closed connection refuses stream operations.
  let waitClientA ← captureCarrier
    (LeaninQuic.ConnectionHandle.waitClosed clientA)
  let obsClientA ← observe clientA
  let writeAfterA ← captureCarrier
    (LeaninQuic.StreamHandle.write streamA (bytesOf "x"))
  let openAfterA ← captureCarrier
    (LeaninQuic.ConnectionHandle.openStream connA .bidi)
  let obsAfterA ← observe connA

  -- Step 4: connection B stays usable while A is closing.
  let streamB ← mustCarrier "client B opens streamB"
    (LeaninQuic.ConnectionHandle.openStream clientB .bidi)
  let _ ← mustCarrier "client B writes b"
    (LeaninQuic.StreamHandle.write streamB (bytesOf "b"))
  let preServerB ← liftIOC (Bank.snapshot bank serverAddr)
  let _ ← mustCarrier "client B flushes streamB"
    (LeaninQuic.StreamHandle.flush streamB)
  Bank.awaitIdle bank serverAddr (preServerB.dataDelivered + 1)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]
  let serverStreamB ← mustCarrier "server accepts streamB on connB"
    (LeaninQuic.ConnectionHandle.acceptStream connB)
  let readB ← mustCarrier "server reads streamB"
    (LeaninQuic.StreamHandle.read serverStreamB 4)
  Bank.awaitAllParked bank [serverAddr, clientAddrA, clientAddrB]

  -- Step 5: pending read and waitClosed on connB, then shutdown connB.
  let pendingReadTask ← spawnAndPark bank serverAddr
    (LeaninQuic.StreamHandle.read serverStreamB 4)
  let waitConnBTask ← spawnAndPark bank serverAddr
    (LeaninQuic.ConnectionHandle.waitClosed connB)
  let preShutdownSnap ← liftIOC (Bank.snapshot bank serverAddr)
  let shutdownConnB ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown connB)
  let pendingReadRes ← awaitCarrierTask pendingReadTask
  let waitConnBRes ← awaitCarrierTask waitConnBTask
  let writeAfterB ← captureCarrier
    (LeaninQuic.StreamHandle.write serverStreamB (bytesOf "y"))
  let openAfterB ← captureCarrier
    (LeaninQuic.ConnectionHandle.openStream connB .bidi)
  let snapAfterShutdownB ← liftIOC (Bank.snapshot bank serverAddr)
  let shutdownClientB ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown clientB)
  let snapClientB ← liftIOC (Bank.snapshot bank clientAddrB)

  -- Step 6: advance to connection A's 3000 ms drain deadline.
  let _ ← liftIOC (LeanIn.Runtime.HarnessClock.advance hc)
  let waitConnA ← awaitCarrierTask waitConnATask
  let obsFinalA ← observe connA
  let nowAfterDrain ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let waitAfterDrain ← captureCarrier
    (LeaninQuic.ConnectionHandle.waitClosed connA)
  let openAfterDrain ← captureCarrier
    (LeaninQuic.ConnectionHandle.openStream connA .bidi)
  let closeAfterDrain ← captureCarrier
    (LeaninQuic.ConnectionHandle.close connA 0 [])
  let pendingAfterDrain ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  -- Step 7: cleanup.
  let closeServer ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let closeServerSecond ← captureCarrier (LeaninQuic.ServerHandle.close server)
  let snapServerFinal ← liftIOC (Bank.snapshot bank serverAddr)
  let shutdownClientA ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown clientA)
  let snapClientAFinal ← liftIOC (Bank.snapshot bank clientAddrA)
  let snapClientBFinal ← liftIOC (Bank.snapshot bank clientAddrB)
  let finalPending ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)

  let localInfoA := closeInfoOf .local 5 (bytesOf "srvbye")
  let peerInfoA := closeInfoOf .peer 5 (bytesOf "srvbye") (some 0)
  let engineClosed : CarrierError := .engine .connectionClosed
  let cases :=
    [ checkEq "client A reads streamA byte without FIN"
        (ReadResult.data (bytesOf "a") false) readA,
      checkEq "server connection close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeARes,
      checkBool "server connection close grows the shared endpoint send log"
        (snapAfterCloseA.sendLog.length > preCloseSnap.sendLog.length),
      checkEq "shared server endpoint close count stays 0 after connection close"
        (0 : Nat) snapAfterCloseA.closeCount,
      checkEq "connA observation reports closing with local close info"
        (some localInfoA) obsClosingA.closeInfo,
      checkEq "connA status is closing after close"
        Quic.Connection.Engine.Status.closing obsClosingA.status,
      checkEq "client A waitClosed resolves on server peer close"
        (Except.ok () : Except CarrierError Unit) waitClientA,
      checkEq "client A observation records peer transport close info"
        (some peerInfoA) obsClientA.closeInfo,
      checkEq "client A status is closed after peer close"
        Quic.Connection.Engine.Status.closed obsClientA.status,
      checkEq "write on closed server connection refuses engine connectionClosed"
        (Except.error engineClosed : Except CarrierError Unit) writeAfterA,
      checkEq "openStream on closed server connection refuses engine connectionClosed"
        (some engineClosed) (carrierErrorOf openAfterA),
      checkEq "connA remains closing before the drain deadline"
        Quic.Connection.Engine.Status.closing obsAfterA.status,
      checkEq "connection B stream read returns written byte without FIN"
        (ReadResult.data (bytesOf "b") false) readB,
      checkEq "server connection B shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownConnB,
      checkEq "pending read on shut-down connection B fails handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError ReadResult)
        pendingReadRes,
      checkEq "waitClosed on shut-down connection B fails handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) waitConnBRes,
      checkEq "write after connection B shutdown refuses handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) writeAfterB,
      checkEq "openStream after connection B shutdown refuses handleClosed"
        (some CarrierError.handleClosed) (carrierErrorOf openAfterB),
      checkEq "shared server endpoint close count is 0 before connection B shutdown"
        (0 : Nat) preShutdownSnap.closeCount,
      checkEq "shared server endpoint close count stays 0 after connection shutdown"
        (0 : Nat) snapAfterShutdownB.closeCount,
      checkEq "client B shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClientB,
      checkEq "client B endpoint closed exactly once"
        (1 : Nat) snapClientB.closeCount,
      checkEq "connection A waitClosed resolves at drain deadline"
        (Except.ok () : Except CarrierError Unit) waitConnA,
      checkBool "drain advance reached connection A's closing deadline"
        (nowAfterDrain >= 3_000_000_000),
      checkEq "connection A observation retains local close info after removal"
        (some localInfoA) obsFinalA.closeInfo,
      checkEq "connection A status is closed after drain"
        Quic.Connection.Engine.Status.closed obsFinalA.status,
      checkEq "second waitClosed on connA resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) waitAfterDrain,
      checkEq "openStream on connA after drain refuses engine connectionClosed"
        (some engineClosed) (carrierErrorOf openAfterDrain),
      checkEq "close on connA after drain refuses engine connectionClosed"
        (Except.error engineClosed : Except CarrierError Unit) closeAfterDrain,
      checkEq "no timers remain after connection A drain completes"
        (0 : Nat) pendingAfterDrain,
      checkEq "first server close resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeServer,
      checkEq "second server close fails handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) closeServerSecond,
      checkEq "shared server endpoint closes exactly once"
        (1 : Nat) snapServerFinal.closeCount,
      checkEq "client A shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownClientA,
      checkEq "client A endpoint closed exactly once"
        (1 : Nat) snapClientAFinal.closeCount,
      checkEq "client B endpoint closed exactly once at end"
        (1 : Nat) snapClientBFinal.closeCount,
      checkEq "no harness timers remain after cleanup" (0 : Nat) finalPending ]
  pure { name := "slice5-server-teardown", cases := cases }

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

-- Scenario: loopback idle timer over pinned LeanIn client --------------------------------

private def loopbackTimerProgram (hc : LeanIn.Runtime.HarnessClock) :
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

  -- Step 1: await establishment and peer task, read local address, close the peer client.
  let _ ← mustCarrier "waitEstablished"
    (LeaninQuic.ConnectionHandle.waitEstablished handle)
  let _ ← LeanIn.Task.MonadAwait.await peerTask
  let reportedAddr ← liftIOE (LeaninQuic.ConnectionHandle.localAddr handle)
  let _ ← liftNet (LeanIn.Net.Udp.PinnedClient.close peerClient)

  -- Step 2: a bidi stream open forces a loop turn arming the idle timer on the harness clock.
  let _ ← mustCarrier "open stream"
    (LeaninQuic.ConnectionHandle.openStream handle .bidi)
  let pendingBefore ← liftIOE (LeanIn.Runtime.HarnessClock.pending hc)

  -- Step 3: advance the virtual clock, await waitClosed, observe, then shut down.
  let waitTask ← LeanIn.Task.MonadAsync.spawn
    (captureCarrier (LeaninQuic.ConnectionHandle.waitClosed handle))
  let moved ← liftIOE (LeanIn.Runtime.HarnessClock.advance hc)
  let nowAfter ← liftIOE (LeanIn.Runtime.HarnessClock.now hc)
  let waitRes ← LeanIn.Task.MonadAwait.await waitTask
  let obs ← liftIOE (LeaninQuic.ConnectionHandle.observation handle)
  let pendingAfter ← liftIOE (LeanIn.Runtime.HarnessClock.pending hc)
  let shutdownRes ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown handle)
  let finalPending ← liftIOE (LeanIn.Runtime.HarnessClock.pending hc)

  let idleInfo := closeInfoOf .idleTimeout 0 []
  let cases :=
    [ checkBool "client bound on loopback with a nonzero port"
        (addressIsLoopback reportedAddr),
      checkBool "client local address was already nonzero loopback"
        (addressIsLoopback clientAddr),
      checkBool "idle deadline timer armed on the harness clock" (pendingBefore > 0),
      checkBool "virtual clock advance moved time and fired the idle timer"
        (moved && nowAfter >= 2_000_000_000),
      checkEq "loopback waitClosed resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) waitRes,
      checkEq "loopback observation records idle-timeout close info"
        (some idleInfo) obs.closeInfo,
      checkEq "loopback client status is closed"
        Quic.Connection.Engine.Status.closed obs.status,
      checkEq "idle timer retired after loopback close" (0 : Nat) pendingAfter,
      checkEq "loopback client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownRes,
      checkEq "no harness timers remain after loopback shutdown" (0 : Nat) finalPending ]
  pure { name := "slice5-loopback-timer", cases := cases }

-- Scenario: loopback application close observed by peer --------------------------------

private def loopbackCloseProgram (hc : LeanIn.Runtime.HarnessClock) :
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
  let closedCell ← liftIOE
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join
      (Except IO.Error ConnectionObservation)))
  let peerTask ← LeanIn.Task.MonadAsync.spawn
    (peerLoop peerClient clock serverDriver initialCounters false (some closedCell))

  -- Step 1: await establishment.
  let _ ← mustCarrier "waitEstablished"
    (LeaninQuic.ConnectionHandle.waitEstablished handle)

  -- Step 2: application close and immediate local observation.
  let closeRes ← captureCarrier
    (LeaninQuic.ConnectionHandle.closeApplication handle 0x42 (bytesOf "loopbye"))
  let obsClosing ← liftIOE (LeaninQuic.ConnectionHandle.observation handle)

  -- Step 3: peer observes the close frame, then close sockets and shut down the carrier.
  let peerObs ← awaitJoinResult closedCell
  let _ ← LeanIn.Task.MonadAwait.await peerTask
  let _ ← liftNet (LeanIn.Net.Udp.PinnedClient.close peerClient)
  let shutdownRes ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown handle)
  let finalPending ← liftIOE (LeanIn.Runtime.HarnessClock.pending hc)

  let localInfo := closeInfoOf .local 0x42 (bytesOf "loopbye")
  let peerInfo := closeInfoOf .peer 0x42 (bytesOf "loopbye") none
  let peerSnapshot : Option ConnectionObservation :=
    match peerObs with
    | Except.ok obs => some obs
    | Except.error _ => none
  let cases :=
    [ checkEq "loopback closeApplication resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) closeRes,
      checkEq "loopback client observation reports closing with local close info"
        (some localInfo) obsClosing.closeInfo,
      checkEq "loopback client status is closing after application close"
        Quic.Connection.Engine.Status.closing obsClosing.status,
      checkEq "loopback peer observation is present" true peerSnapshot.isSome,
      checkEq "loopback peer status is closed"
        (some Quic.Connection.Engine.Status.closed)
        (peerSnapshot.map fun obs => obs.status),
      checkEq "loopback peer records application close info"
        (some peerInfo) (peerSnapshot.bind fun obs => obs.closeInfo),
      checkEq "loopback client shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownRes,
      checkEq "no harness timers remain after loopback shutdown" (0 : Nat) finalPending ]
  pure { name := "slice5-loopback-close", cases := cases }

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

/-- Run the Slice 5 timer and connection-close behavior contract groups. -/
def slice5ContractGroups : IO (List CheckGroup) := do
  let timerDeadline ← runScenario "slice5-timer-deadline" timerDeadlineProgram
  let idleWaiters ← runScenario "slice5-idle-waiter-distinction"
    idleWaiterDistinctionProgram
  let localTransport ← runScenario "slice5-local-close-transport"
    localCloseTransportProgram
  let application ← runScenario "slice5-close-application" closeApplicationProgram
  let peerClose ← runScenario "slice5-peer-close" peerCloseProgram
  let serverTeardown ← runScenario "slice5-server-teardown" serverTeardownProgram
  let loopbackTimer ← runScenario "slice5-loopback-timer" loopbackTimerProgram
  let loopbackClose ← runScenario "slice5-loopback-close" loopbackCloseProgram
  pure [timerDeadline, idleWaiters, localTransport, application, peerClose, serverTeardown,
        loopbackTimer, loopbackClose]

end Slice5Internal

/-- Slice 5 timer and connection-close behavior contract groups. -/
def slice5ContractGroups : IO (List CheckGroup) :=
  Slice5Internal.slice5ContractGroups

end LeaninQuicCheck
