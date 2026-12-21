import LeaninQuic
import LeaninQuicCheck.Check
import LeaninQuicCheck.Crypto
import LeaninQuicCheck.Handshake
import LeanIn
import LeanIn.Net.Udp

/-!
# Slice 1 client carrier behavior contracts

Two deterministic scenarios exercise the public `LeaninQuic.Client.startWithEndpoint` entry point and
the opaque `ConnectionHandle` over a private in-memory `Endpoint` fixture with the package's
deterministic fake crypto and handshake seams and an explicit `LeanIn.Runtime.HarnessClock`. No
socket, wall clock, sleep, or external system is reached.
-/

namespace LeaninQuicCheck

open LeaninQuic

private abbrev IOAsync := LeanIn.Task.EAsync IO.Error

private def liftIOC {ε α : Type} (action : IO α) : LeanIn.Task.EAsync ε α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO action)

private def captureCarrier {α : Type} (action : LeanIn.Task.EAsync CarrierError α) :
    IOAsync (Except CarrierError α) :=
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

private def fakeClientLocalAddr : Std.Net.SocketAddress := LeanIn.Runtime.loopback 55123
private def fakePeerAddr : Std.Net.SocketAddress := LeanIn.Runtime.loopback 4433

private def clientEngineConfig : Quic.Connection.Engine.Config :=
  { role := .client
    localTransportParameters := fakeClientTransportParameters
    initialDcid := fakeInitialDcid
    localInitialScid := fakeClientScid
    originalDcid := fakeInitialDcid
    alpnProtocols := [fakeAlpn] }

private def serverEngineConfig : Quic.Connection.Engine.Config :=
  { role := .server
    localTransportParameters := fakeServerTransportParameters
    initialDcid := fakeInitialDcid
    localInitialScid := fakeServerScid
    originalDcid := fakeInitialDcid
    alpnProtocols := [fakeAlpn] }

private inductive RecvOutcome where
  | pending
  | data (bytes : Nat)
  | cancelled
  | deadline
  | closed
  deriving Repr, BEq

private structure RecvControlRecord where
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
  incoming : List (List UInt8) := []
  deliveredLog : List (List UInt8) := []
  deliveredBytes : Nat := 0
  closeCount : Nat := 0
  recvCalls : List RecvControlRecord := []
  nextRecvId : Nat := 0
  recvWaiter : Option (Nat × LeanIn.Task.Join
    (Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom)) := none
  parkedReady : Bool := false
  parkWaiters : List (LeanIn.Task.Join Unit) := []
  peerWaiters : List (LeanIn.Task.Join Unit) := []
  peerProcessed : Nat := 0
  peerReady : Bool := false
  peerIdleWaiters : List (LeanIn.Task.Join Unit) := []
  peerStop : Bool := false
  peerStatus : Quic.Connection.Engine.Status := .handshaking
  peerHandshakeComplete : Bool := false
  peerReceived : Nat := 0
  peerBytesReceived : Nat := 0
  peerSent : Nat := 0
  peerBytesSent : Nat := 0

private structure Fixture where
  state : Std.Mutex EndpointState
  localAddr : Std.Net.SocketAddress
  peerAddr : Std.Net.SocketAddress

private structure EndpointSnapshot where
  sendLog : List (List UInt8 × Std.Net.SocketAddress)
  sentBytes : Nat
  deliveredLog : List (List UInt8)
  deliveredBytes : Nat
  closeCount : Nat
  recvCalls : List RecvControlRecord

private structure PeerSnapshot where
  status : Quic.Connection.Engine.Status
  handshakeComplete : Bool
  received : Nat
  bytesReceived : Nat
  sent : Nat
  bytesSent : Nat

private structure PeerRun where
  driver : DriverState FakeHandshakeSession
  received : Nat := 0
  bytesReceived : Nat := 0
  sent : Nat := 0
  bytesSent : Nat := 0

private inductive PeerAction where
  | process
  | wait
  | stop

private def Fixture.new : IO Fixture := do
  let state ← Std.Mutex.new ({} : EndpointState)
  pure { state := state, localAddr := fakeClientLocalAddr, peerAddr := fakePeerAddr }

private def Fixture.beginRetainedObservation (ep : Fixture) : IO Unit :=
  ep.state.atomically do
    let st ← get
    let kept := match st.recvWaiter with
      | some (id, _) => st.recvCalls.filter fun call => call.id == id
      | none => []
    set { st with recvCalls := kept }

private def Fixture.snapshot (ep : Fixture) : IO EndpointSnapshot :=
  ep.state.atomically do
    let st ← get
    pure
      { sendLog := st.sendLog
        sentBytes := st.sentBytes
        deliveredLog := st.deliveredLog
        deliveredBytes := st.deliveredBytes
        closeCount := st.closeCount
        recvCalls := st.recvCalls }

private def Fixture.peerSnapshot (ep : Fixture) : IO PeerSnapshot :=
  ep.state.atomically do
    let st ← get
    pure
      { status := st.peerStatus
        handshakeComplete := st.peerHandshakeComplete
        received := st.peerReceived
        bytesReceived := st.peerBytesReceived
        sent := st.peerSent
        bytesSent := st.peerBytesSent }

private def makeRecvFrom (payload : List UInt8) (source : Std.Net.SocketAddress) :
    LeanIn.Net.Udp.RecvFrom :=
  { payload := ByteArray.mk payload.toArray
    source := source
    datagramSize := payload.length
    truncated := false }

private def fixtureSendTo (ep : Fixture) (payload : ByteArray)
    (target : Std.Net.SocketAddress) :
    LeanIn.Task.EAsync LeanIn.Net.Error Unit := do
  let bytes := payload.toList
  let push ← getPush (ε := LeanIn.Net.Error)
  let waiters ← liftIOC (ep.state.atomically do
    let st ← get
    set { st with
      sendLog := st.sendLog ++ [(bytes, target)]
      sentBytes := st.sentBytes + bytes.length
      peerWaiters := []
      peerReady := false }
    pure st.peerWaiters)
  for w in waiters do
    let _ ← liftIOC (LeanIn.Task.Join.resolveFirst? w push ())
    pure ()
  pure ()

private def fixtureDeliverFromPeer (ep : Fixture) (bytes : List UInt8) : IOAsync Unit := do
  let push ← getPush (ε := IO.Error)
  let delivered ← liftIOC (ep.state.atomically do
    let st ← get
    match st.recvWaiter with
    | some (id, reply) =>
        let len := bytes.length
        let recs := st.recvCalls.map fun r =>
          if r.id == id then { r with outcome := .data len } else r
        set { st with
          recvWaiter := none
          parkedReady := false
          deliveredLog := st.deliveredLog ++ [bytes]
          deliveredBytes := st.deliveredBytes + len
          recvCalls := recs }
        pure (some reply)
    | none =>
        set { st with incoming := st.incoming ++ [bytes] }
        pure (none : Option (LeanIn.Task.Join
          (Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom))))
  match delivered with
  | some reply =>
      let _ ← liftIOC (LeanIn.Task.Join.resolveFirst? reply push
        (.ok (makeRecvFrom bytes ep.peerAddr)))
      pure ()
  | none => pure ()

private def fixtureRecvFromWith (ep : Fixture) (clock : LeanIn.Runtime.Clock)
    (controls : LeanIn.Net.Udp.RecvFromControls) :
    LeanIn.Task.EAsync LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom := do
  let push ← getPush (ε := LeanIn.Net.Error)
  let reply ← liftIOC
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join
      (Except LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom)))
  let deadlineMs := controls.deadline.map (fun d => d.toInt)
  let setup ← liftIOC (ep.state.atomically do
    let st ← get
    let id := st.nextRecvId
    let base : RecvControlRecord :=
      { id := id
        maxSize := controls.maxSize
        deadlineMs := deadlineMs
        stopPresent := controls.stop.isSome
        parked := false
        outcome := .pending }
    match st.incoming with
    | bytes :: rest =>
        let entry := { base with outcome := .data bytes.length }
        set { st with
          nextRecvId := id + 1
          incoming := rest
          deliveredLog := st.deliveredLog ++ [bytes]
          deliveredBytes := st.deliveredBytes + bytes.length
          recvCalls := st.recvCalls ++ [entry] }
        pure (Except.ok (makeRecvFrom bytes ep.peerAddr))
    | [] =>
        let entry := { base with parked := true }
        set { st with
          nextRecvId := id + 1
          recvCalls := st.recvCalls ++ [entry]
          recvWaiter := some (id, reply)
          parkedReady := false }
        pure (Except.error id))
  match setup with
  | .ok rf => pure rf
  | .error id =>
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
      let replyPending ← liftIOC do
        let value ← LeanIn.Task.Join.value? reply
        pure value.isNone
      let waiters ← liftIOC (ep.state.atomically do
        let st ← get
        match st.recvWaiter with
        | some (wid, _) =>
            if wid == id && replyPending then
              set { st with parkedReady := true, parkWaiters := [] }
              pure st.parkWaiters
            else pure []
        | none => pure [])
      for w in waiters do
        let _ ← liftIOC (LeanIn.Task.Join.resolveFirst? w push ())
        pure ()
      let result ← awaitJoinResult reply
      liftIOC (ep.state.atomically do
        let st ← get
        let st1 :=
          match st.recvWaiter with
          | some (wid, _) =>
              if wid == id then
                { st with recvWaiter := none, parkedReady := false }
              else st
          | none => st
        let outcome : RecvOutcome :=
          match result with
          | .ok rf => .data rf.payload.size
          | .error .cancelled => .cancelled
          | .error .deadline => .deadline
          | .error .closed => .closed
          | .error _ => .cancelled
        let recs := st1.recvCalls.map fun r =>
          if r.id == id && r.outcome == .pending then
            { r with outcome := outcome }
          else r
        set { st1 with recvCalls := recs })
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

private def fixtureClose (ep : Fixture) : LeanIn.Task.EAsync LeanIn.Net.Error Unit := do
  let push ← getPush (ε := LeanIn.Net.Error)
  let waiter? ← liftIOC (ep.state.atomically do
    let st ← get
    let recs := match st.recvWaiter with
      | some (id, _) =>
          st.recvCalls.map fun r =>
            if r.id == id && r.outcome == .pending then { r with outcome := .closed } else r
      | none => st.recvCalls
    set { st with
      closeCount := st.closeCount + 1
      recvWaiter := none
      parkedReady := false
      recvCalls := recs }
    pure st.recvWaiter)
  match waiter? with
  | some (_, reply) =>
      let _ ← liftIOC (LeanIn.Task.Join.resolveFirst? reply push (.error .closed))
      pure ()
  | none => pure ()

private def Fixture.endpoint (ep : Fixture) : Endpoint :=
  { sendTo := fun payload target => fixtureSendTo ep payload target
    recvFromWith? := fun clock controls => fixtureRecvFromWith ep clock controls
    close := fixtureClose ep
    localAddr := pure ep.localAddr }

private def peerNextAction (ep : Fixture) (seen : Nat) (wake : LeanIn.Task.Join Unit) :
    IO PeerAction :=
  ep.state.atomically do
    let st ← get
    if st.sendLog.length > seen then
      pure .process
    else if st.peerStop then
      pure .stop
    else
      set { st with peerWaiters := st.peerWaiters ++ [wake] }
      pure .wait

private def peerPendingSends (ep : Fixture) (seen : Nat) :
    IO (Nat × List (List UInt8)) :=
  ep.state.atomically do
    let st ← get
    pure (st.sendLog.length, (st.sendLog.drop seen).map fun entry => entry.1)

private partial def processPeerActions (ep : Fixture)
    (sent bytesSent : Nat) (actions : List Quic.Connection.Engine.Action) :
    IOAsync (Nat × Nat) := do
  match actions with
  | [] => pure (sent, bytesSent)
  | action :: rest =>
      match action with
      | .sendDatagram bytes =>
          fixtureDeliverFromPeer ep bytes
          processPeerActions ep (sent + 1) (bytesSent + bytes.length) rest
      | _ => processPeerActions ep sent bytesSent rest

private partial def peerProcessSends (ep : Fixture) (hc : LeanIn.Runtime.HarnessClock)
    (run : PeerRun) (payloads : List (List UInt8)) : IOAsync PeerRun := do
  match payloads with
  | [] => pure run
  | bytes :: rest =>
      let now ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
      match Driver.step fakeCrypto fakeHandshakeDefault now run.driver (.receiveDatagram bytes) with
      | .error error =>
          throw (.userError s!"scripted peer engine refused client datagram: {reprStr error}")
      | .ok (driver', effects) =>
          let (sent', bytesSent') ← processPeerActions ep run.sent run.bytesSent effects.actions
          peerProcessSends ep hc
            { driver := driver'
              received := run.received + 1
              bytesReceived := run.bytesReceived + bytes.length
              sent := sent'
              bytesSent := bytesSent' }
            rest

private partial def peerLoop (ep : Fixture) (hc : LeanIn.Runtime.HarnessClock)
    (run : PeerRun) (seen : Nat)
    (doneCell : LeanIn.Task.Join (Except IO.Error Unit)) : IOAsync Unit := do
  try
    let push ← getPush (ε := IO.Error)
    let wake ← liftIOC (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
    match ← liftIOC (peerNextAction ep seen wake) with
    | .stop => pure ()
    | .wait =>
        let _ ← awaitUnitJoin (ε := IO.Error) wake
        peerLoop ep hc run seen doneCell
    | .process =>
        let (newSeen, payloads) ← liftIOC (peerPendingSends ep seen)
        let run' ← peerProcessSends ep hc run payloads
        liftIOC (ep.state.atomically do
          let st ← get
          set { st with
            peerStatus := run'.driver.state.status
            peerHandshakeComplete := run'.driver.state.handshakeComplete
            peerReceived := run'.received
            peerBytesReceived := run'.bytesReceived
            peerSent := run'.sent
            peerBytesSent := run'.bytesSent
            peerProcessed := newSeen })
        if run'.driver.state.status == .established && run'.driver.state.handshakeComplete then
          let _ ← liftIOC (LeanIn.Task.Join.resolveFirst? doneCell push (.ok ()))
          pure ()
        else pure ()
        let waiters ← liftIOC (ep.state.atomically do
          let st ← get
          if st.peerProcessed == st.sendLog.length && !st.peerStop then
            set { st with peerReady := true, peerIdleWaiters := [] }
            pure st.peerIdleWaiters
          else
            set { st with peerReady := false }
            pure [])
        for w in waiters do
          let _ ← liftIOC (LeanIn.Task.Join.resolveFirst? w push ())
          pure ()
        peerLoop ep hc run' newSeen doneCell
  catch error =>
    let push ← getPush (ε := IO.Error)
    let _ ← liftIOC (LeanIn.Task.Join.resolveFirst? doneCell push (.error error))
    pure ()

private def awaitParked (ep : Fixture) : IOAsync Unit := do
  let wake ← liftIOC (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let ready ← liftIOC (ep.state.atomically do
    let st ← get
    if st.parkedReady then pure true
    else
      set { st with parkWaiters := st.parkWaiters ++ [wake] }
      pure false)
  if ready then pure () else awaitUnitJoin (ε := IO.Error) wake

private def awaitPeerCaughtUp (ep : Fixture) : IOAsync Unit := do
  let wake ← liftIOC (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let ready ← liftIOC (ep.state.atomically do
    let st ← get
    if st.peerReady && st.peerProcessed == st.sendLog.length then pure true
    else
      set { st with peerIdleWaiters := st.peerIdleWaiters ++ [wake] }
      pure false)
  if ready then pure () else awaitUnitJoin (ε := IO.Error) wake

private def stopPeer (ep : Fixture) (push : LeanIn.Task.Item → BaseIO Unit) : IO Unit := do
  let waiters ← ep.state.atomically do
    let st ← get
    set { st with peerStop := true, peerWaiters := [] }
    pure st.peerWaiters
  for w in waiters do
    let _ ← LeanIn.Task.Join.resolveFirst? w push ()
    pure ()

private def baseConfig (clock : LeanIn.Runtime.Clock) :
    ClientConfig FakeHandshakeSession :=
  { engineConfig := clientEngineConfig
    crypto := fakeCrypto
    handshake := fakeHandshakeDefault
    clock := clock
    remoteAddr := fakePeerAddr
    bindAddr := fakeClientLocalAddr }

private def handshakeProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let ep ← liftIOC Fixture.new
  let config := baseConfig clock
  let serverRun : PeerRun ←
    match Driver.create serverEngineConfig fakeCrypto fakeHandshakeDefault
        (some fakeClientLocalAddr) with
    | .error error =>
        throw (.userError s!"scripted peer create failed: {reprStr error}")
    | .ok (driver, _) => pure { driver := driver }
  let doneCell ← liftIOC
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except IO.Error Unit)))
  let doneToken ← liftIOC LeanIn.Task.Cancel.new
  let doneTask : LeanIn.Task.Task (Except IO.Error Unit) :=
    LeanIn.Task.Task.mk doneCell doneToken
  let peerHandle ← LeanIn.Task.MonadAsync.spawn
    (peerLoop ep hc serverRun 0 doneCell)
  let startResult ← captureCarrier
    (LeaninQuic.Client.startWithEndpoint config ep.endpoint)
  let handle ← match startResult with
    | .ok handle => pure handle
    | .error error =>
        throw (.userError s!"startWithEndpoint failed: {reprStr error}")
  let waitResult ← captureCarrier
    (LeaninQuic.ConnectionHandle.waitEstablished handle)
  let _ ← LeanIn.Task.Async.await doneTask
  awaitParked ep
  awaitPeerCaughtUp ep
  let clientObs ← liftIOC (LeaninQuic.ConnectionHandle.observation handle)
  let clientAddr ← liftIOC (LeaninQuic.ConnectionHandle.localAddr handle)
  let epSnap ← liftIOC (ep.snapshot)
  let peerSnap ← liftIOC (ep.peerSnapshot)
  let shutdownResult ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown handle)
  match shutdownResult with
  | .ok () => pure ()
  | .error error =>
      throw (.userError s!"handshake cleanup shutdown failed: {reprStr error}")
  let push ← getPush (ε := IO.Error)
  liftIOC (stopPeer ep push)
  let _ ← LeanIn.Task.Async.await peerHandle
  let harnessNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let harnessPending ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)
  let cases :=
    [ checkEq "waitEstablished resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) waitResult,
      checkEq "handle observation status is .established"
        Quic.Connection.Engine.Status.established clientObs.status,
      checkEq "handle observation handshakeComplete is true" true
        clientObs.handshakeComplete,
      checkBool "handle reports the endpoint's bound local address"
        (decide (clientAddr = fakeClientLocalAddr)),
      checkBool "handle datagramsSent matches recorded sendTo count and is positive"
        (clientObs.datagramsSent == epSnap.sendLog.length && epSnap.sendLog.length > 0),
      checkBool "handle bytesSent matches recorded sendTo payload sum and is positive"
        (clientObs.bytesSent == epSnap.sentBytes && epSnap.sentBytes > 0),
      checkBool "every recorded sendTo target equals config.remoteAddr"
        (epSnap.sendLog.all fun entry => decide (entry.2 = config.remoteAddr)),
      checkBool "handle datagramsReceived matches delivered count and is positive"
        (clientObs.datagramsReceived == epSnap.deliveredLog.length &&
          epSnap.deliveredLog.length > 0),
      checkBool "handle bytesReceived matches delivered payload sum and is positive"
        (clientObs.bytesReceived == epSnap.deliveredBytes && epSnap.deliveredBytes > 0),
      checkBool "scripted peer engine is established with handshakeComplete"
        (peerSnap.status == .established && peerSnap.handshakeComplete),
      checkBool "scripted peer received datagram count matches endpoint sendTo count and is positive"
        (peerSnap.received == epSnap.sendLog.length && peerSnap.received > 0),
      checkBool "scripted peer sent datagram count matches client delivered count and is positive"
        (peerSnap.sent == epSnap.deliveredLog.length && peerSnap.sent > 0),
      checkBool "scripted peer received bytes match endpoint sendTo payload sum"
        (peerSnap.bytesReceived == epSnap.sentBytes),
      checkBool "scripted peer sent bytes match client delivered payload sum"
        (peerSnap.bytesSent == epSnap.deliveredBytes),
      checkEq "virtual clock did not advance" (0 : Nat) harnessNow,
      checkEq "harness timers retired" (0 : Nat) harnessPending ]
  pure { name := "slice1-client-handshake", cases := cases }

private def shutdownProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let ep ← liftIOC Fixture.new
  let config := baseConfig clock
  let startResult ← captureCarrier
    (LeaninQuic.Client.startWithEndpoint config ep.endpoint)
  let handle ← match startResult with
    | .ok handle => pure handle
    | .error error =>
        throw (.userError s!"startWithEndpoint failed: {reprStr error}")
  awaitParked ep
  let firstShutdown ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown handle)
  let secondShutdown ← captureCarrier (LeaninQuic.ConnectionHandle.shutdown handle)
  let snap ← liftIOC (ep.snapshot)
  let harnessNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let harnessPending ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)
  let parkedCalls := snap.recvCalls.filter fun call => call.parked
  let cases :=
    [ checkEq "first shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) firstShutdown,
      checkBool "parked receive completed closed and none left pending"
        (!parkedCalls.isEmpty &&
          parkedCalls.all (fun call => call.outcome == .closed) &&
          snap.recvCalls.all (fun call => call.outcome != .pending)),
      checkEq "endpoint close called exactly once" (1 : Nat) snap.closeCount,
      checkEq "second shutdown resolves .error .handleClosed"
        (Except.error CarrierError.handleClosed : Except CarrierError Unit) secondShutdown,
      checkEq "endpoint close count remains exactly one" (1 : Nat) snap.closeCount,
      checkEq "virtual clock did not advance" (0 : Nat) harnessNow,
      checkEq "harness timers retired" (0 : Nat) harnessPending ]
  pure { name := "slice1-client-shutdown-wakeup", cases := cases }

private def armsProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let ep ← liftIOC Fixture.new
  let config := baseConfig clock
  let serverRun : PeerRun ←
    match Driver.create serverEngineConfig fakeCrypto fakeHandshakeDefault
        (some fakeClientLocalAddr) with
    | .error error =>
        throw (.userError s!"scripted peer create failed: {reprStr error}")
    | .ok (driver, _) => pure { driver := driver }
  let doneCell ← liftIOC
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except IO.Error Unit)))
  let doneToken ← liftIOC LeanIn.Task.Cancel.new
  let doneTask : LeanIn.Task.Task (Except IO.Error Unit) :=
    LeanIn.Task.Task.mk doneCell doneToken
  let peerHandle ← LeanIn.Task.MonadAsync.spawn
    (peerLoop ep hc serverRun 0 doneCell)
  let startResult ← captureCarrier
    (LeaninQuic.Client.startWithEndpoint config ep.endpoint)
  let handle ← match startResult with
    | .ok handle => pure handle
    | .error error =>
        throw (.userError s!"startWithEndpoint failed: {reprStr error}")
  let waitResult ← captureCarrier
    (LeaninQuic.ConnectionHandle.waitEstablished handle)
  let _ ← LeanIn.Task.Async.await doneTask
  awaitParked ep
  awaitPeerCaughtUp ep
  liftIOC (ep.beginRetainedObservation)
  let obsStart ← liftIOC (LeaninQuic.ConnectionHandle.observation handle)
  let snapStart ← liftIOC (ep.snapshot)
  let pendingStart ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)
  let quietResult ← captureCarrier
    (LeaninQuic.ConnectionHandle.waitEstablished handle)
  let snapQuiet ← liftIOC (ep.snapshot)
  let payload : List UInt8 := [0x11, 0x22, 0x33, 0x44, 0x55]
  fixtureDeliverFromPeer ep payload
  awaitParked ep
  let obsAfterData ← liftIOC (LeaninQuic.ConnectionHandle.observation handle)
  let snapAfterData ← liftIOC (ep.snapshot)
  let shutdownResult ← captureCarrier
    (LeaninQuic.ConnectionHandle.shutdown handle)
  let snapShutdown ← liftIOC (ep.snapshot)
  let harnessNow ← liftIOC (LeanIn.Runtime.HarnessClock.now hc)
  let harnessPending ← liftIOC (LeanIn.Runtime.HarnessClock.pending hc)
  let push ← getPush (ε := IO.Error)
  liftIOC (stopPeer ep push)
  let _ ← LeanIn.Task.Async.await peerHandle
  let startParked := snapStart.recvCalls.filter fun call => call.parked
  let startNoStop := snapStart.recvCalls.all fun call =>
    !call.stopPresent && call.deadlineMs.isNone
  let initialId : Nat :=
    match snapStart.recvCalls.getLast? with
    | some call => call.id
    | none => 0
  let quietRetained := snapQuiet.recvCalls.length == 1 &&
    snapQuiet.recvCalls.all fun call =>
      call.id == initialId && call.parked && call.outcome == .pending &&
        !call.stopPresent && call.deadlineMs.isNone
  let afterDataNoStop := snapAfterData.recvCalls.all fun call =>
    !call.stopPresent && call.deadlineMs.isNone
  let afterDataFresh := snapAfterData.recvCalls.length == 2 &&
    match snapAfterData.recvCalls.getLast? with
    | some call => call.id == initialId + 1 && call.parked &&
        call.outcome == .pending && !call.stopPresent && call.deadlineMs.isNone
    | none => false
  let shutdownSettled := snapShutdown.recvCalls.all fun call =>
    call.outcome != .pending
  let shutdownClosed := snapShutdown.recvCalls.any fun call =>
    call.outcome == .closed
  let cases :=
    [ checkEq "handshake waitEstablished resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) waitResult,
      checkBool "initial park accepts exactly one receive call"
        (snapStart.recvCalls.length == 1),
      checkBool "initial receive call is parked and pending"
        (startParked.length == 1 &&
          startParked.all fun call => call.outcome == .pending),
      checkBool "initial receive call has no stop token or receive deadline"
        startNoStop,
      checkBool "engine deadline arm is present while parked"
        (pendingStart > 0),
      checkEq "quiet command wakes through the mailbox and resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) quietResult,
      checkBool "quiet command leaves the retained receive as the only call, pending and parked"
        quietRetained,
      checkBool "datagram delivered after the losing deadline arm is recorded exactly once"
        (snapAfterData.deliveredLog == snapStart.deliveredLog ++ [payload]),
      checkEq "delivered bytes increase by exactly the payload length"
        (snapStart.deliveredBytes + payload.length) snapAfterData.deliveredBytes,
      checkEq "observation datagram count increases by one"
        (obsStart.datagramsReceived + 1) obsAfterData.datagramsReceived,
      checkEq "observation byte count increases by the payload length"
        (obsStart.bytesReceived + payload.length) obsAfterData.bytesReceived,
      checkBool "winning receive consumption admits exactly one fresh pending receive call"
        afterDataFresh,
      checkBool "every receive call has no per-command stop token or receive deadline"
        afterDataNoStop,
      checkEq "shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownResult,
      checkEq "shutdown closes the endpoint exactly once" (1 : Nat) snapShutdown.closeCount,
      checkBool "shutdown settles the retained receive through close (.closed)"
        (shutdownSettled && shutdownClosed),
      checkEq "virtual clock did not advance" (0 : Nat) harnessNow,
      checkEq "harness timers retired" (0 : Nat) harnessPending ]
  pure { name := "slice1-client-arms", cases := cases }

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

/-- Run the Slice 1 behavior contract scenario groups on LeanIn carrier executors with virtual clocks. -/
def slice1ContractGroups : IO (List CheckGroup) := do
  let handshake ← runScenario "slice1-client-handshake" handshakeProgram
  let shutdown ← runScenario "slice1-client-shutdown-wakeup" shutdownProgram
  let arms ← runScenario "slice1-client-arms" armsProgram
  pure [handshake, shutdown, arms]

end LeaninQuicCheck
