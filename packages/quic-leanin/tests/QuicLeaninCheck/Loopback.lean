import QuicLeanin
import QuicLeaninCheck.Check
import QuicLeaninCheck.Crypto
import QuicLeaninCheck.Handshake
import LeanIn
import LeanIn.Net.Udp

/-!
# Loopback UDP handshake-exchange check over pinned LeanIn clients

One carrier client runs over a real loopback `Udp.PinnedClient` with the deterministic fake
crypto and handshake seams and a `HarnessClock`. A scripted peer runs the pure engine server over
a second loopback `Udp.PinnedClient` driven directly with the same fake seams. Both endpoints open
on the same LeanIn owner lane; the check completes the QUIC handshake through real UDP datagrams
without advancing virtual time or sleeping on a wall clock.
-/

namespace QuicLeaninCheck

open QuicLeanin

private abbrev IOAsync := LeanIn.Task.EAsync IO.Error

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
    (counters : PeerCounters)
    (doneCell : LeanIn.Task.Join (Except IO.Error ConnectionObservation)) : IOAsync Unit := do
  let controls : LeanIn.Net.Udp.RecvFromControls := { maxSize := 65536 }
  match ← captureNetIO (LeanIn.Net.Udp.PinnedClient.recvFromWith? pc clock controls) with
  | .ok received =>
      let bytes := received.payload.toList
      let counters := { counters with
        received := counters.received + 1
        bytesReceived := counters.bytesReceived + bytes.length }
      let now ← liftIOE clock.now
      match Driver.step fakeCrypto fakeHandshakeDefault now driver (.receiveDatagram bytes) with
      | .error error =>
          throw (.userError s!"peer engine refused datagram: {reprStr error}")
      | .ok (driver', effects) =>
          let counters ← sendPeerActions pc driver' counters effects.actions
          if driver'.state.status == .established && driver'.state.handshakeComplete then
            let push ← LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.resumeShared
            liftIOE (LeanIn.Task.Join.resolveFirst doneCell push
              (.ok (peerObservation driver' counters)))
          peerLoop pc clock driver' counters doneCell
  | .error .closed => pure ()
  | .error error => throw (.userError (netErrorText error))

private def addressIsLoopback (address : Std.Net.SocketAddress) : Bool :=
  match address with
  | .v4 v4 =>
      let octets := v4.addr.octets
      octets[0]! == 127 && octets[1]! == 0 && octets[2]! == 0 && octets[3]! == 1
        && v4.port.toNat != 0
  | .v6 _ => false

private def loopbackProgram (hc : LeanIn.Runtime.HarnessClock) : IOAsync CheckGroup := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let peerClient ← liftNet (LeanIn.Net.Udp.PinnedClient.«open» (LeanIn.Runtime.loopback 0))
  let peerAddr ← liftIOE (LeanIn.Net.Udp.PinnedClient.localAddr peerClient)
  let config : ClientConfig FakeHandshakeSession :=
    { engineConfig := clientEngineConfig
      crypto := fakeCrypto
      handshake := fakeHandshakeDefault
      clock := clock
      remoteAddr := peerAddr
      bindAddr := LeanIn.Runtime.loopback 0 }
  let handle ← liftCarrier (QuicLeanin.Client.start config)
  let clientAddr ← liftIOE (QuicLeanin.ConnectionHandle.localAddr handle)
  let (serverDriver, serverEffects) ←
    match Driver.create serverEngineConfig fakeCrypto fakeHandshakeDefault (some clientAddr) with
    | .error error => throw (.userError s!"peer create failed: {reprStr error}")
    | .ok result => pure result
  let initialCounters ← sendPeerActions peerClient serverDriver {} serverEffects.actions
  let doneCell ← liftIOE
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except IO.Error ConnectionObservation)))
  let doneToken ← liftIOE LeanIn.Task.Cancel.new
  let doneTask : LeanIn.Task.Task (Except IO.Error ConnectionObservation) :=
    LeanIn.Task.Task.mk doneCell doneToken
  let peerConnected ← LeanIn.Task.MonadAsync.spawn
    (peerLoop peerClient clock serverDriver initialCounters doneCell)
  let _ ← liftCarrier (QuicLeanin.ConnectionHandle.waitEstablished handle)
  let peerObs ← LeanIn.Task.Async.await doneTask
  let clientObs ← liftIOE (QuicLeanin.ConnectionHandle.observation handle)
  let _ ← liftCarrier (QuicLeanin.ConnectionHandle.shutdown handle)
  let _ ← liftNet (LeanIn.Net.Udp.PinnedClient.close peerClient)
  let _ ← LeanIn.Task.Async.await peerConnected
  let pending ← liftIOE (LeanIn.Runtime.HarnessClock.pending hc)
  let virtualNow ← liftIOE (LeanIn.Runtime.HarnessClock.now hc)
  let cases :=
    [ checkBool "client bound on loopback with a nonzero port" (addressIsLoopback clientAddr),
      checkBool "client engine established" (clientObs.status == .established),
      checkBool "client handshake complete" clientObs.handshakeComplete,
      checkBool "client sent handshake datagrams" (clientObs.datagramsSent > 0),
      checkBool "client received handshake datagrams" (clientObs.datagramsReceived > 0),
      checkBool "client exchanged bytes both ways"
        (clientObs.bytesSent > 0 && clientObs.bytesReceived > 0),
      checkBool "peer engine established" (peerObs.status == .established),
      checkBool "peer handshake complete" peerObs.handshakeComplete,
      checkBool "peer sent and received datagrams"
        (peerObs.datagramsSent > 0 && peerObs.datagramsReceived > 0),
      checkEq "virtual clock did not advance" (0 : Nat) virtualNow,
      checkEq "harness timers retired" (0 : Nat) pending ]
  pure { name := "loopback-handshake", cases := cases }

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

/-- Run the loopback handshake check on a LeanIn carrier executor with a virtual clock. -/
def runLoopbackCheck : IO CheckGroup := do
  let e : LeanIn.Runtime.Executor 256 ←
    LeanIn.Sched.Executor.new LeanIn.Task.Item 256 2
  let carriers ← LeanIn.Runtime.startCarriers e 2
  let hc ← LeanIn.Runtime.HarnessClock.new
  let done ← Latch.new
  let resultRef ← IO.mkRef (none : Option (Except IO.Error CheckGroup))
  let program : IOAsync Unit := do
    try
      let group ← loopbackProgram hc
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
      pure { name := "loopback-handshake"
             cases := [checkBool s!"runtime teardown failed: {error}" false] }
  | none =>
      match ← resultRef.get with
      | some (.ok group) => pure group
      | some (.error error) =>
          pure { name := "loopback-handshake"
                 cases := [checkBool s!"loopback check failed: {error}" false] }
      | none =>
          pure { name := "loopback-handshake"
                 cases := [checkBool "loopback check produced no result" false] }

end QuicLeaninCheck
