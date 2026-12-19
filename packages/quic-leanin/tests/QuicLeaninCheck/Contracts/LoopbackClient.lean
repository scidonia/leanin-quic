import QuicLeanin
import QuicLeaninCheck.Check
import QuicLeaninCheck.Crypto
import QuicLeaninCheck.Handshake
import LeanIn
import LeanIn.Net.Udp

/-!
# C3 pinned-LeanIn loopback client exchange contract

The public `QuicLeanin.Client.start` entry point opens a pinned LeanIn UDP client on loopback
and drives one connection over it with the deterministic fake crypto and handshake seams and an
explicit `LeanIn.Runtime.HarnessClock`. A scripted pure-engine server peer on a second pinned
loopback client completes the handshake and exchanges one bidirectional stream request and reply
with FIN. The contract uses the explicit `LeanIn.Runtime.HarnessClock`, reads no wall clock,
asserts no elapsed-time condition, advances no virtual time, and injects no in-memory endpoint.
-/

namespace QuicLeaninCheck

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

private def liftIOE {α : Type} (action : IO α) : IOAsync α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO action)

private def captureCarrier {α : Type} (action : LeanIn.Task.EAsync CarrierError α) :
    IOAsync (Except CarrierError α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def captureNetIO {α : Type} (action : LeanIn.Task.EAsync LeanIn.Net.Error α) :
    IOAsync (Except LeanIn.Net.Error α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def liftNet {α : Type} (action : LeanIn.Task.EAsync LeanIn.Net.Error α) : IOAsync α :=
  ⟨fun k ctx => action.step (fun result ctx' => k (match result with
    | .ok value => .ok value
    | .error error => .error (.userError (netErrorText error))) ctx') ctx⟩

private def mustCarrier {α : Type} (label : String)
    (action : LeanIn.Task.EAsync CarrierError α) : IOAsync α := do
  match ← captureCarrier action with
  | .ok value => pure value
  | .error error => throw (.userError s!"{label} failed: {reprStr error}")

private def awaitUnitJoin {ε : Type} (j : LeanIn.Task.Join Unit) :
    LeanIn.Task.EAsync ε Unit :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady j ctx (fun _ ctx' => k (.ok ()) ctx')⟩

private def getPush {ε : Type} :
    LeanIn.Task.EAsync ε (LeanIn.Task.Item → BaseIO Unit) :=
  LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.resumeShared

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

private def serverEngineConfig : Quic.Connection.Engine.Config :=
  { role := .server
    localTransportParameters := fakeServerTransportParameters
    initialDcid := fakeInitialDcid
    localInitialScid := fakeServerScid
    originalDcid := fakeInitialDcid
    alpnProtocols := [fakeAlpn] }

private structure PeerState where
  acceptedStreamId : Option Nat := none
  readResult : ReadResult := .data [] false
  replied : Bool := false
  datagramsSent : Nat := 0
  datagramsReceived : Nat := 0
  bytesSent : Nat := 0
  bytesReceived : Nat := 0
  status : Quic.Connection.Engine.Status := .handshaking
  handshakeComplete : Bool := false

private structure PeerSnapshot where
  acceptedStreamId : Option Nat
  readResult : ReadResult
  replied : Bool
  datagramsSent : Nat
  datagramsReceived : Nat
  bytesSent : Nat
  bytesReceived : Nat
  status : Quic.Connection.Engine.Status
  handshakeComplete : Bool
  deriving Repr, BEq

private structure PeerFixture where
  state : Std.Mutex PeerState
  repliedLatch : LeanIn.Task.Join Unit

private def PeerFixture.new : IO PeerFixture := do
  let state ← Std.Mutex.new ({} : PeerState)
  let repliedLatch ← LeanIn.Task.Join.new
  pure { state := state, repliedLatch := repliedLatch }

private def PeerFixture.snapshot (fixture : PeerFixture) : IO PeerSnapshot :=
  fixture.state.atomically do
    let st ← get
    pure
      { acceptedStreamId := st.acceptedStreamId
        readResult := st.readResult
        replied := st.replied
        datagramsSent := st.datagramsSent
        datagramsReceived := st.datagramsReceived
        bytesSent := st.bytesSent
        bytesReceived := st.bytesReceived
        status := st.status
        handshakeComplete := st.handshakeComplete }

private def PeerFixture.update (fixture : PeerFixture)
    (change : PeerState → PeerState) : IOAsync Unit :=
  liftIOE (fixture.state.atomically do
    modify change)

private def PeerFixture.isReplied (fixture : PeerFixture) : IO Bool :=
  fixture.state.atomically do
    pure (← get).replied

private def PeerFixture.recordSent (fixture : PeerFixture)
    (datagrams bytes : Nat) : IOAsync Unit :=
  fixture.update fun st =>
    { st with
        datagramsSent := st.datagramsSent + datagrams
        bytesSent := st.bytesSent + bytes }

private def PeerFixture.recordReceived (fixture : PeerFixture) (bytes : Nat) : IOAsync Unit :=
  fixture.update fun st =>
    { st with
        datagramsReceived := st.datagramsReceived + 1
        bytesReceived := st.bytesReceived + bytes }

private def PeerFixture.recordEngine (fixture : PeerFixture)
    (driver : DriverState FakeHandshakeSession) : IOAsync Unit :=
  fixture.update fun st =>
    { st with
        status := driver.state.status
        handshakeComplete := driver.state.handshakeComplete }

private def PeerFixture.recordAccepted (fixture : PeerFixture) (sid : Nat) : IOAsync Unit :=
  fixture.update fun st => { st with acceptedStreamId := some sid }

private def PeerFixture.recordRead (fixture : PeerFixture)
    (result : ReadResult) : IOAsync Unit :=
  fixture.update fun st => { st with readResult := result }

private def PeerFixture.markReplied (fixture : PeerFixture) : IOAsync Unit := do
  fixture.update fun st => { st with replied := true }
  let push ← getPush (ε := IO.Error)
  liftIOE (LeanIn.Task.Join.resolveFirst fixture.repliedLatch push ())

private partial def sendPeerActions (pc : LeanIn.Net.Udp.PinnedClient)
    (fixture : PeerFixture) (driver : DriverState FakeHandshakeSession)
    (actions : List Quic.Connection.Engine.Action) : IOAsync Unit := do
  match actions with
  | [] => pure ()
  | action :: rest =>
      match action with
      | .sendDatagram bytes =>
          match driver.peerAddr with
          | none => throw (.userError "peer has no target address")
          | some target =>
              let payload := ByteArray.mk bytes.toArray
              match ← captureNetIO (LeanIn.Net.Udp.PinnedClient.sendTo pc payload target) with
              | .ok () =>
                  fixture.recordSent 1 bytes.length
                  sendPeerActions pc fixture driver rest
              | .error error =>
                  throw (.userError s!"peer send failed: {netErrorText error}")
      | _ => sendPeerActions pc fixture driver rest

private partial def peerHandleStream (pc : LeanIn.Net.Udp.PinnedClient)
    (fixture : PeerFixture) (now : Quic.Time)
    (driver : DriverState FakeHandshakeSession) :
    IOAsync (DriverState FakeHandshakeSession) := do
  match driver.state.acceptedStreams with
  | [] => pure driver
  | sid :: _ =>
      match Driver.step fakeCrypto fakeHandshakeDefault now driver .acceptStream with
      | .error error => throw (.userError s!"peer accept refused: {reprStr error}")
      | .ok (driver1, effects1) =>
          sendPeerActions pc fixture driver1 effects1.actions
          let acceptedSid :=
            match effects1.streamAccepted with
            | sid2 :: _ => sid2
            | [] => sid
          fixture.recordAccepted acceptedSid.value
          match Driver.step fakeCrypto fakeHandshakeDefault now driver1 (.readStream sid 16) with
          | .error error => throw (.userError s!"peer read refused: {reprStr error}")
          | .ok (driver2, effects2) =>
              sendPeerActions pc fixture driver2 effects2.actions
              let readResult :=
                match effects2.streamData.find? (fun item => item.1 == sid) with
                | some (_, data, fin) => ReadResult.data data fin
                | none => ReadResult.data [] false
              fixture.recordRead readResult
              match Driver.step fakeCrypto fakeHandshakeDefault now driver2
                  (.writeStream sid (bytesOf "pong") true) with
              | .error error => throw (.userError s!"peer write refused: {reprStr error}")
              | .ok (driver3, effects3) =>
                  sendPeerActions pc fixture driver3 effects3.actions
                  fixture.recordEngine driver3
                  fixture.markReplied
                  pure driver3

private partial def peerLoop (pc : LeanIn.Net.Udp.PinnedClient)
    (clock : LeanIn.Runtime.Clock) (fixture : PeerFixture)
    (driver : DriverState FakeHandshakeSession)
    (stop : LeanIn.Task.Task Unit) : IOAsync Unit := do
  let controls : LeanIn.Net.Udp.RecvFromControls :=
    { maxSize := 65536, stop := some stop }
  match ← captureNetIO (LeanIn.Net.Udp.PinnedClient.recvFromWith? pc clock controls) with
  | .error .cancelled => pure ()
  | .error .closed => pure ()
  | .error error => throw (.userError s!"peer receive failed: {netErrorText error}")
  | .ok received =>
      let bytes := received.payload.toList
      fixture.recordReceived bytes.length
      let now ← liftIOE clock.now
      match Driver.step fakeCrypto fakeHandshakeDefault now driver (.receiveDatagram bytes) with
      | .error error =>
          throw (.userError s!"peer engine refused datagram: {reprStr error}")
      | .ok (driver1, effects1) =>
          sendPeerActions pc fixture driver1 effects1.actions
          fixture.recordEngine driver1
          let repliedNow ← liftIOE fixture.isReplied
          let driver2 ←
            if repliedNow then
              pure driver1
            else
              peerHandleStream pc fixture now driver1
          peerLoop pc clock fixture driver2 stop

private def addressIsLoopback (address : Std.Net.SocketAddress) : Bool :=
  match address with
  | .v4 v4 =>
      let octets := v4.addr.octets
      octets[0]! == 127 && octets[1]! == 0 && octets[2]! == 0 && octets[3]! == 1
        && v4.port.toNat != 0
  | .v6 _ => false

private def loopbackClientProgram (hc : LeanIn.Runtime.HarnessClock) :
    IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let peerClient ← liftNet
    (LeanIn.Net.Udp.PinnedClient.«open» (LeanIn.Runtime.loopback 0))
  let peerAddr ← liftIOE (LeanIn.Net.Udp.PinnedClient.localAddr peerClient)
  let config : ClientConfig FakeHandshakeSession :=
    { engineConfig := clientEngineConfig
      crypto := fakeCrypto
      handshake := fakeHandshakeDefault
      clock := clock
      remoteAddr := peerAddr
      bindAddr := LeanIn.Runtime.loopback 0 }
  let handle ← mustCarrier "client start" (QuicLeanin.Client.start config)
  let clientAddr ← liftIOE (QuicLeanin.ConnectionHandle.localAddr handle)
  let (serverDriver, serverEffects) ←
    match Driver.create serverEngineConfig fakeCrypto fakeHandshakeDefault (some clientAddr) with
    | .error error => throw (.userError s!"peer create failed: {reprStr error}")
    | .ok result => pure result
  let fixture ← liftIOE PeerFixture.new
  fixture.recordEngine serverDriver
  sendPeerActions peerClient fixture serverDriver serverEffects.actions
  let peerStop ← liftIOE newStopTask
  let peerTask ← LeanIn.Task.MonadAsync.spawn
    (peerLoop peerClient clock fixture serverDriver peerStop)

  let establishedRes ← captureCarrier
    (QuicLeanin.ConnectionHandle.waitEstablished handle)
  let pingStream ← mustCarrier "open bidi stream"
    (QuicLeanin.ConnectionHandle.openStream handle .bidi)
  let streamKind := QuicLeanin.StreamHandle.kind pingStream
  let streamClosed ← liftIOE (QuicLeanin.StreamHandle.closed pingStream)
  let writeRes ← captureCarrier
    (QuicLeanin.StreamHandle.write pingStream (bytesOf "ping"))
  let flushRes ← captureCarrier (QuicLeanin.StreamHandle.flush pingStream)
  let _ ← awaitUnitJoin (ε := IO.Error) fixture.repliedLatch
  let clientRead ← mustCarrier "client read pong"
    (QuicLeanin.StreamHandle.read pingStream 16)
  let clientObs ← liftIOE (QuicLeanin.ConnectionHandle.observation handle)
  let peerSnap ← liftIOE (fixture.snapshot)

  let push ← getPush (ε := IO.Error)
  liftIOE (LeanIn.Task.Task.cancel peerStop push ())
  let _ ← LeanIn.Task.MonadAwait.await peerTask
  let _ ← liftNet (LeanIn.Net.Udp.PinnedClient.close peerClient)
  let shutdownRes ← captureCarrier (QuicLeanin.ConnectionHandle.shutdown handle)
  let virtualNow ← liftIOE (LeanIn.Runtime.HarnessClock.now hc)
  let sampleClock ← liftIOE (LeanIn.Runtime.HarnessClock.new : IO LeanIn.Runtime.HarnessClock)
  let _ ← liftIOE (LeanIn.Runtime.HarnessClock.schedule sampleClock 1 (pure ()))
  let samplePendingWhileArmed ← liftIOE (LeanIn.Runtime.HarnessClock.pending sampleClock)
  let _ ← liftIOE (LeanIn.Runtime.HarnessClock.advance sampleClock)
  let samplePendingAfterAdvance ← liftIOE (LeanIn.Runtime.HarnessClock.pending sampleClock)
  let pendingTimers ← liftIOE (LeanIn.Runtime.HarnessClock.pending hc)

  let cases : List CheckCase :=
    [ checkBool "client handle local address is loopback with a nonzero port"
        (addressIsLoopback clientAddr),
      checkEq "ConnectionHandle.waitEstablished resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) establishedRes,
      checkEq "client observation status is established"
        Quic.Connection.Engine.Status.established clientObs.status,
      checkEq "client observation handshakeComplete is true"
        true clientObs.handshakeComplete,
      checkEq "peer engine observation status is established"
        Quic.Connection.Engine.Status.established peerSnap.status,
      checkEq "peer engine observation handshakeComplete is true"
        true peerSnap.handshakeComplete,
      checkEq "opened stream kind is bidi"
        Quic.StreamType.bidi streamKind,
      checkEq "new stream handle closed is false"
        false streamClosed,
      checkEq "buffered StreamHandle.write pingStream resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) writeRes,
      checkEq "StreamHandle.flush pingStream resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) flushRes,
      checkEq "peer accepted stream id equals opened stream id"
        (some (QuicLeanin.StreamHandle.streamId pingStream).value) peerSnap.acceptedStreamId,
      checkEq "peer read result is ping data without FIN"
        (QuicLeanin.ReadResult.data (bytesOf "ping") false) peerSnap.readResult,
      checkEq "client read returns pong data with FIN"
        (QuicLeanin.ReadResult.data (bytesOf "pong") true) clientRead,
      checkBool "client observation datagramsSent > 0" (clientObs.datagramsSent > 0),
      checkBool "client observation datagramsReceived > 0" (clientObs.datagramsReceived > 0),
      checkBool "client observation bytesSent > 0" (clientObs.bytesSent > 0),
      checkBool "client observation bytesReceived > 0" (clientObs.bytesReceived > 0),
      checkBool "peer observation datagramsSent > 0" (peerSnap.datagramsSent > 0),
      checkBool "peer observation datagramsReceived > 0" (peerSnap.datagramsReceived > 0),
      checkBool "peer observation bytesSent > 0" (peerSnap.bytesSent > 0),
      checkBool "peer observation bytesReceived > 0" (peerSnap.bytesReceived > 0),
      checkEq "ConnectionHandle.shutdown resolves .ok ()"
        (Except.ok () : Except CarrierError Unit) shutdownRes,
      checkEq "HarnessClock.now is 0" (0 : Nat) virtualNow,
      checkBool "same-run control: HarnessClock.pending is positive while a sample timer is pending"
        (samplePendingWhileArmed > 0),
      checkEq "same-run control: HarnessClock.pending returns to 0 after the sample timer fires"
        (0 : Nat) samplePendingAfterAdvance,
      checkEq "HarnessClock.pending is 0" (0 : Nat) pendingTimers ]
  pure { name := "c3-loopback-client-exchange", cases := cases }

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

private def runLoopbackClientGroup : IO CheckGroup := do
  let e : LeanIn.Runtime.Executor 256 ←
    LeanIn.Sched.Executor.new LeanIn.Task.Item 256 2
  let carriers ← LeanIn.Runtime.startCarriers e 2
  let hc ← LeanIn.Runtime.HarnessClock.new
  let done ← Latch.new
  let resultRef ← IO.mkRef (none : Option (Except IO.Error CheckGroup))
  let program : IOAsync Unit := do
    try
      let group ← loopbackClientProgram hc
      liftIOE (resultRef.set (some (.ok group)))
    catch error =>
      liftIOE (resultRef.set (some (.error error)))
    liftIOE done.signal
  let _ ← LeanIn.Runtime.Spawn.spawnCallerLane e program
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
      pure { name := "c3-loopback-client-exchange"
             cases := [checkBool s!"runtime teardown failed: {error}" false] }
  | none =>
      match ← resultRef.get with
      | some (.ok group) => pure group
      | some (.error error) =>
          pure { name := "c3-loopback-client-exchange"
                 cases := [checkBool s!"loopback client exchange failed: {error}" false] }
      | none =>
          pure { name := "c3-loopback-client-exchange"
                 cases := [checkBool "loopback client exchange produced no result" false] }

/-- Build the C3 pinned-LeanIn loopback client exchange contract group. -/
def loopbackClientContractGroups : IO (List CheckGroup) := do
  pure [← runLoopbackClientGroup]

end QuicLeaninCheck
