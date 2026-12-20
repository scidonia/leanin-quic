import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# ST4, ST5, ST6 — parked MAX_STREAMS admission, bounded pending-open FIFO, peer-credit observation

A consumer establishes real loopback connection pairs over TLS 1.3 with small server stream
limits and exercises the public stream-open admission and observation surfaces: an exhausted
open parks and fails with the connection-close cause, a full bounded pending-open FIFO refuses
with `DriverError.admissionFull` while keeping pending opens observable, and
`ConnectionObservation` reports pre-transport-parameter defaults, remaining peer stream credits,
and pending-open counts.
-/

namespace QuicDriverCheck
namespace Contracts
namespace StreamAdmission

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def idleMs : Nat := 2000
private def peerCloseCode : Nat := 0x42
private def peerCloseReason : Quic.Bytes := bytesOf "bye"
private def generousLimit : Nat := 65536

private partial def driveClientToClosed (hc : LeanIn.Runtime.HarnessClock)
    (client : ConnectionHandle) : IOAsync Unit := do
  let waitTask ← spawnAsync (captureDriver (ConnectionHandle.waitClosed client))
  let mut closed := false
  let mut rounds := 0
  while !closed && rounds < 64 do
    let _ ← captureDriver (ConnectionHandle.waitEstablished client)
    let observed ← observationOf client
    if observed.status == .closed then
      closed := true
    else
      let _ ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
      rounds := rounds + 1
  liftIO (ensure "client reaches the closed state on the peer application close" closed)
  let waitRes ← awaitAsync waitTask
  liftIO (ensureEq "client waitClosed resolves .ok () on the peer application close"
    (.ok () : Except DriverError Unit) waitRes)

private def expectErrorStream (label : String) (expected : DriverError)
    (result : Except DriverError StreamHandle) : IO Unit := do
  match result with
  | .error error => ensureEq label expected error
  | .ok _ => throw (IO.userError s!"{label}: expected .error {reprStr expected}, observed .ok")

private def teardown (label : String) (hc : LeanIn.Runtime.HarnessClock) (pair : Pair) :
    IOAsync Unit := do
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq s!"{label}: server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq s!"{label}: client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq s!"{label}: server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq s!"{label}: no harness timers remain after teardown" (0 : Nat) pending)

private def establishAdmissionPair (hc : LeanIn.Runtime.HarnessClock)
    (files : CredentialFiles) (maxPendingOpens : Nat) : IOAsync Pair := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "Server.start"
    (Server.start
      (serverConfigWithLimits clock files idleMs generousLimit generousLimit 1))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config :=
    { clientConfig clock files serverAddr idleMs with maxPendingOpens := maxPendingOpens }
  liftIO (ensure "client configured remoteAddr is the server's bound address"
    (decide (config.remoteAddr = serverAddr)))
  let client ← mustDriver "Client.start" (Client.start config)
  let clientAddr ← liftIO (ConnectionHandle.localAddr client)
  let serverConn ← mustDriver "ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "client waitEstablished" (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "server connection waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  pure { server := server, client := client, serverConn := serverConn,
         serverAddr := serverAddr, clientAddr := clientAddr }

private def parkedOpenCloseProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPairWithServerLimits hc files idleMs generousLimit generousLimit 1
  settleEstablished pair.client pair.serverConn
  let first ← mustDriver "ST4 open first client bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let firstId := StreamHandle.streamId first
  liftIO (do
    ensureEq "ST4 first stream kind is bidi" Quic.StreamType.bidi (StreamHandle.kind first)
    ensureEq "ST4 first streamId has client-bidi class bits"
      (Quic.StreamId.classBits .client .bidi) (firstId.value % 4)
    ensureEq "ST4 first streamId index is zero" (0 : Nat) (firstId.value / 4))
  let secondTask ← spawnAsync
    (captureDriver (ConnectionHandle.openStream pair.client .bidi))
  let _ ← mustDriver "ST4 parked-open turn 1" (ConnectionHandle.waitEstablished pair.client)
  let _ ← mustDriver "ST4 parked-open turn 2" (ConnectionHandle.waitEstablished pair.client)
  let closeRes ← captureDriver
    (ConnectionHandle.closeApplication pair.serverConn peerCloseCode peerCloseReason)
  liftIO (ensureEq "ST4 server closeApplication resolves .ok ()"
    (.ok () : Except DriverError Unit) closeRes)
  driveClientToClosed hc pair.client
  let second ← awaitAsync secondTask
  let clientObs ← observationOf pair.client
  liftIO (do
    expectErrorStream "ST4 parked second open resolves .error (.engine .connectionClosed)"
      (.engine .connectionClosed) second
    ensureEq "ST4 client observation status is closed"
      Quic.Connection.Engine.Status.closed clientObs.status
    ensureEq "ST4 client observation records the exact peer close info"
      (some (closeInfoOf .peer peerCloseCode peerCloseReason)) clientObs.closeInfo)
  teardown "ST4" hc pair

private def boundedFifoProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishAdmissionPair hc files 1
  settleEstablished pair.client pair.serverConn
  let _first ← mustDriver "ST5 open first client bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let occupiedObs ← observationOf pair.client
  liftIO (ensureEq "ST5 pendingStreamOpens is zero after the first open"
    (0 : Nat) occupiedObs.pendingStreamOpens)
  let secondTask ← spawnAsync
    (captureDriver (ConnectionHandle.openStream pair.client .bidi))
  let _ ← mustDriver "ST5 parked-open turn 1" (ConnectionHandle.waitEstablished pair.client)
  let _ ← mustDriver "ST5 parked-open turn 2" (ConnectionHandle.waitEstablished pair.client)
  let obsBeforeThird ← observationOf pair.client
  liftIO (do
    ensureEq "ST5 pendingStreamOpens is one while the second open is parked"
      (1 : Nat) obsBeforeThird.pendingStreamOpens
    ensureEq "ST5 peerStreamCreditBidi remains some 0 while parked"
      (some (0 : Nat)) obsBeforeThird.peerStreamCreditBidi)
  let thirdRes ← captureDriver (ConnectionHandle.openStream pair.client .bidi)
  let obsAfterThird ← observationOf pair.client
  liftIO (do
    match thirdRes with
    | .error error =>
        ensureEq "ST5 third open resolves .error .admissionFull"
          (.admissionFull : DriverError) error
    | .ok _ =>
        throw (IO.userError
          "ST5 third open: expected .error DriverError.admissionFull, observed .ok handle")
    ensureEq "ST5 rejected third open leaves pendingStreamOpens at one"
      (1 : Nat) obsAfterThird.pendingStreamOpens
    ensureEq "ST5 rejected third open leaves peerStreamCreditBidi at some 0"
      (some (0 : Nat)) obsAfterThird.peerStreamCreditBidi)
  let closeRes ← captureDriver
    (ConnectionHandle.closeApplication pair.serverConn peerCloseCode peerCloseReason)
  liftIO (ensureEq "ST5 server closeApplication resolves .ok ()"
    (.ok () : Except DriverError Unit) closeRes)
  driveClientToClosed hc pair.client
  let second ← awaitAsync secondTask
  let obsAfterClose ← observationOf pair.client
  liftIO (do
    expectErrorStream "ST5 parked second open resolves .error (.engine .connectionClosed) after peer close"
      (.engine .connectionClosed) second
    ensureEq "ST5 pendingStreamOpens is zero after peer close"
      (0 : Nat) obsAfterClose.pendingStreamOpens
    ensureEq "ST5 client observation status is closed after peer close"
      Quic.Connection.Engine.Status.closed obsAfterClose.status)
  teardown "ST5" hc pair

private def assertPreTransportDefaults (obs : ConnectionObservation) : IO Unit := do
  ensureEq "ST6 pre-TP peerStreamCreditBidi is none"
    (none : Option Nat) obs.peerStreamCreditBidi
  ensureEq "ST6 pre-TP peerStreamCreditUni is none"
    (none : Option Nat) obs.peerStreamCreditUni
  ensureEq "ST6 pre-TP pendingStreamOpens is zero"
    (0 : Nat) obs.pendingStreamOpens

private def preTransportObservationProgram : IOAsync Unit := do
  let files ← liftIO readCredentials
  -- (1) Pre-transport-parameters defaults over a closed loopback server address.
  let hcPre ← liftIO LeanIn.Runtime.HarnessClock.new
  let clockPre := LeanIn.Runtime.HarnessClock.clock hcPre
  let serverPre ← mustDriver "ST6 pre-TP Server.start"
    (Server.start (serverConfig clockPre files idleMs))
  let serverAddrPre ← liftIO (ServerHandle.localAddr serverPre)
  let serverClosePre ← captureDriver (ServerHandle.close serverPre)
  liftIO (ensureEq "ST6 pre-TP server close resolves .ok ()"
    (.ok () : Except DriverError Unit) serverClosePre)
  let clientPre ← mustDriver "ST6 pre-TP Client.start"
    (Client.start (clientConfig clockPre files serverAddrPre idleMs))
  let preObs ← observationOf clientPre
  liftIO (assertPreTransportDefaults preObs)
  let preOpen ← captureDriver (ConnectionHandle.openStream clientPre .bidi)
  let preObsAfterOpen ← observationOf clientPre
  liftIO (do
    match preOpen with
    | .error error =>
        ensureEq "ST6 pre-TP openStream refuses .error (.engine (.stream .streamLimitExceeded))"
          (.engine (.stream .streamLimitExceeded) : DriverError) error
    | .ok _ =>
        throw (IO.userError
          "ST6 pre-TP openStream: expected .error (.engine (.stream .streamLimitExceeded)), observed .ok handle")
    ensureEq "ST6 pre-TP openStream leaves the observation unchanged"
      preObs preObsAfterOpen)
  let preShutdown ← captureDriver (ConnectionHandle.shutdown clientPre)
  let pendingPre ← liftIO (LeanIn.Runtime.HarnessClock.pending hcPre)
  liftIO (do
    ensureEq "ST6 pre-TP client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) preShutdown
    ensureEq "ST6 no harness timers remain after pre-TP teardown" (0 : Nat) pendingPre)

private def establishedCreditProgram : IOAsync Unit := do
  let files ← liftIO readCredentials
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let pair ← establishPairWithServerLimits hc files idleMs generousLimit generousLimit 1
  settleEstablished pair.client pair.serverConn
  let clientObs0 ← observationOf pair.client
  let serverObs0 ← observationOf pair.serverConn
  let clientGrantedBidi := 4
  let clientGrantedUni := 4
  liftIO (do
    ensureEq "ST6 settled client peerStreamCreditBidi is some 1"
      (some (1 : Nat)) clientObs0.peerStreamCreditBidi
    ensureEq "ST6 settled client peerStreamCreditUni is some 4"
      (some (4 : Nat)) clientObs0.peerStreamCreditUni
    ensureEq "ST6 settled client pendingStreamOpens is zero"
      (0 : Nat) clientObs0.pendingStreamOpens
    ensureEq "ST6 settled server peerStreamCreditBidi equals client's granted 4"
      (some clientGrantedBidi) serverObs0.peerStreamCreditBidi
    ensureEq "ST6 settled server peerStreamCreditUni equals client's granted 4"
      (some clientGrantedUni) serverObs0.peerStreamCreditUni
    ensureEq "ST6 settled server pendingStreamOpens is zero"
      (0 : Nat) serverObs0.pendingStreamOpens)
  let _first ← mustDriver "ST6 open first client bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let clientObsAfterFirst ← observationOf pair.client
  liftIO (do
    ensureEq "ST6 client peerStreamCreditBidi is some 0 after first open"
      (some (0 : Nat)) clientObsAfterFirst.peerStreamCreditBidi
    ensureEq "ST6 client peerStreamCreditUni remains some 4 after first open"
      (some (4 : Nat)) clientObsAfterFirst.peerStreamCreditUni
    ensureEq "ST6 client pendingStreamOpens remains zero after first open"
      (0 : Nat) clientObsAfterFirst.pendingStreamOpens)
  let secondTask ← spawnAsync
    (captureDriver (ConnectionHandle.openStream pair.client .bidi))
  let _ ← mustDriver "ST6 parked-open turn 1" (ConnectionHandle.waitEstablished pair.client)
  let _ ← mustDriver "ST6 parked-open turn 2" (ConnectionHandle.waitEstablished pair.client)
  let clientObsParked ← observationOf pair.client
  liftIO (do
    ensureEq "ST6 client pendingStreamOpens is one with the second open parked"
      (1 : Nat) clientObsParked.pendingStreamOpens
    ensureEq "ST6 client peerStreamCreditBidi remains some 0 while parked"
      (some (0 : Nat)) clientObsParked.peerStreamCreditBidi)
  let closeRes ← captureDriver
    (ConnectionHandle.closeApplication pair.serverConn peerCloseCode peerCloseReason)
  liftIO (ensureEq "ST6 server closeApplication resolves .ok ()"
    (.ok () : Except DriverError Unit) closeRes)
  driveClientToClosed hc pair.client
  let second ← awaitAsync secondTask
  let clientObsClosed ← observationOf pair.client
  liftIO (do
    expectErrorStream "ST6 parked open resolves .error (.engine .connectionClosed) after peer close"
      (.engine .connectionClosed) second
    ensureEq "ST6 client pendingStreamOpens is zero after peer close"
      (0 : Nat) clientObsClosed.pendingStreamOpens
    ensureEq "ST6 client observation status is closed after peer close"
      Quic.Connection.Engine.Status.closed clientObsClosed.status)
  teardown "ST6" hc pair

def group : CheckGroup :=
  { name := "contract/drv-st-admission1"
    cases := []
    ioCases :=
      [ checkIO "ST4 parked openStream fails with connectionClosed on peer close rather than immediate streamLimitExceeded"
          (runScenario "ST4 parked open close" parkedOpenCloseProgram),
        checkIO "ST5 bounded parked-open FIFO refuses admissionFull and exposes pending count and peer credit"
          (runScenario "ST5 bounded FIFO" boundedFifoProgram),
        checkIO "ST6 pre-TP connection observation reports unknown peer stream credit defaults and pending zero"
          (runScenario "ST6 pre-TP observation defaults" preTransportObservationProgram),
        checkIO "ST6 established connection observation exposes peer stream credits and parked pending opens"
          (runScenario "ST6 established observation credits" establishedCreditProgram) ] }

end StreamAdmission
end Contracts
end QuicDriverCheck
