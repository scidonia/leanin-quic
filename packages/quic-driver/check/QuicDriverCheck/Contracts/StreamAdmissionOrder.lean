import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# ST14–ST15 — mixed-kind FIFO admission order and parked-head withdrawal

A consumer drives a real loopback pair with a small server `MAX_STREAMS` limit: a `uni` open
with available credit does not bypass a parked `bidi` head in the single admission FIFO (ST14,
base red), and withdrawing the parked `bidi` head with a deterministic stop admits the queued
`uni` open as the new head with exact pending/credit accounting and a usable admitted stream
(ST15).
-/

namespace QuicDriverCheck
namespace Contracts
namespace StreamAdmissionOrder

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def idleMs : Nat := 2000
private def generousLimit : Nat := 65536
private def peerCloseCode : Nat := 0x42
private def peerCloseReason : Quic.Bytes := bytesOf "bye"
private def payloadText : String := "admission-order-payload"
private def payloadBytes : Quic.Bytes := bytesOf payloadText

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

private def expectErrorStream (label : String) (expected : DriverError)
    (result : Except DriverError StreamHandle) : IO Unit := do
  match result with
  | .error error => ensureEq label expected error
  | .ok _ => throw (IO.userError s!"{label}: expected .error {reprStr expected}, observed .ok")

private def readChunksUntilFin (label : String) (handle : StreamHandle)
    (maxBytes : Nat) (fuel : Nat := 64) : IOAsync (List (Quic.Bytes × Bool)) := do
  let mut chunks : List (Quic.Bytes × Bool) := []
  let mut finSeen := false
  let mut remaining := fuel
  while !finSeen && remaining > 0 do
    let result ← mustDriver s!"{label} read" (StreamHandle.read handle maxBytes)
    match result with
    | .data bytes fin =>
        liftIO (ensure s!"{label}: chunk length {bytes.length} exceeds maxBytes {maxBytes}"
          (bytes.length ≤ maxBytes))
        chunks := chunks ++ [(bytes, fin)]
        finSeen := fin
    | .reset code =>
        liftIO (throw (IO.userError s!"{label}: unexpected reset result with code {code}"))
    | .stopped code =>
        liftIO (throw (IO.userError s!"{label}: unexpected stopped result with code {code}"))
    remaining := remaining - 1
  liftIO (ensure s!"{label}: FIN observed within {fuel} bounded reads" finSeen)
  pure chunks

private def validateChunks (label : String) (expected : Quic.Bytes)
    (chunks : List (Quic.Bytes × Bool)) : IO Unit := do
  let combined := chunks.foldl (fun acc chunk => acc ++ chunk.1) []
  ensureEq s!"{label}: concatenated bounded reads equal the sent payload" expected combined
  let finals := chunks.filter (fun chunk => chunk.2)
  ensure s!"{label}: FIN appears on exactly one chunk" (finals.length == 1)
  match chunks.reverse with
  | [] => throw (IO.userError s!"{label}: no chunks observed")
  | last :: earlier =>
      ensure s!"{label}: FIN is carried by the last chunk" last.2
      ensure s!"{label}: no earlier chunk carries FIN"
        (earlier.all (fun chunk => !chunk.2))

-- ST14 ----------------------------------------------------------------------

private def mixedKindFifoProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPairWithServerLimits hc files idleMs generousLimit generousLimit 1
  settleEstablished pair.client pair.serverConn
  let first ← mustDriver "ST14 open first client bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let firstId := StreamHandle.streamId first
  liftIO (do
    ensureEq "ST14 first stream kind is bidi" Quic.StreamType.bidi (StreamHandle.kind first)
    ensureEq "ST14 first streamId has client-bidi class bits"
      (Quic.StreamId.classBits .client .bidi) (firstId.value % 4)
    ensureEq "ST14 first streamId index is zero" (0 : Nat) (firstId.value / 4))
  let secondTask ← spawnAsync
    (captureDriver (ConnectionHandle.openStream pair.client .bidi))
  let _ ← mustDriver "ST14 bidi-park turn 1" (ConnectionHandle.waitEstablished pair.client)
  let _ ← mustDriver "ST14 bidi-park turn 2" (ConnectionHandle.waitEstablished pair.client)
  let uniTask ← spawnAsync
    (captureDriver (ConnectionHandle.openStream pair.client .uni))
  let _ ← mustDriver "ST14 mixed-park turn 1" (ConnectionHandle.waitEstablished pair.client)
  let _ ← mustDriver "ST14 mixed-park turn 2" (ConnectionHandle.waitEstablished pair.client)
  let closeRes ← captureDriver
    (ConnectionHandle.closeApplication pair.serverConn peerCloseCode peerCloseReason)
  liftIO (ensureEq "ST14 server closeApplication resolves .ok ()"
    (.ok () : Except DriverError Unit) closeRes)
  driveClientToClosed hc pair.client
  let second ← awaitAsync secondTask
  let uni ← awaitAsync uniTask
  let clientObs ← observationOf pair.client
  liftIO (do
    expectErrorStream
      "ST14 parked second bidi open resolves .error (.engine .connectionClosed)"
      (.engine .connectionClosed) second
    expectErrorStream
      "ST14 uni open with available credit does not bypass the parked bidi head and resolves .error (.engine .connectionClosed)"
      (.engine .connectionClosed) uni
    ensureEq "ST14 client observation status is closed"
      Quic.Connection.Engine.Status.closed clientObs.status
    ensureEq "ST14 client observation records the exact peer close info"
      (some (closeInfoOf .peer peerCloseCode peerCloseReason)) clientObs.closeInfo)
  teardown "ST14" hc pair

-- ST15 ----------------------------------------------------------------------

private def currentPush : IOAsync (LeanIn.Task.Item → BaseIO Unit) :=
  LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.push

private def newStop : IOAsync (LeanIn.Task.Task Unit) := do
  let cell ← liftIO (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let token ← liftIO LeanIn.Task.Cancel.new
  pure (LeanIn.Task.Task.mk cell token)

private def fireStop (stop : LeanIn.Task.Task Unit) : IOAsync Unit := do
  let push ← currentPush
  liftIO (LeanIn.Task.Task.cancel stop push ())

private def establishAdmissionPair (hc : LeanIn.Runtime.HarnessClock)
    (files : CredentialFiles) (maxPendingOpens : Nat) : IOAsync Pair := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "ST15 Server.start"
    (Server.start
      (serverConfigWithLimits clock files idleMs generousLimit generousLimit 1))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config :=
    { clientConfig clock files serverAddr idleMs with maxPendingOpens := maxPendingOpens }
  liftIO (ensure "ST15 client configured remoteAddr is the server's bound address"
    (decide (config.remoteAddr = serverAddr)))
  let client ← mustDriver "ST15 Client.start" (Client.start config)
  let clientAddr ← liftIO (ConnectionHandle.localAddr client)
  let serverConn ← mustDriver "ST15 ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "ST15 client waitEstablished" (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "ST15 server connection waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  pure { server := server, client := client, serverConn := serverConn,
         serverAddr := serverAddr, clientAddr := clientAddr }

private def withdrawHeadProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishAdmissionPair hc files 2
  settleEstablished pair.client pair.serverConn
  let _first ← mustDriver "ST15 open first client bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let obsInitial ← observationOf pair.client
  liftIO (do
    ensureEq "ST15 initial pendingStreamOpens is zero"
      (0 : Nat) obsInitial.pendingStreamOpens
    ensureEq "ST15 initial peerStreamCreditBidi is some 0"
      (some (0 : Nat)) obsInitial.peerStreamCreditBidi
    ensureEq "ST15 initial peerStreamCreditUni is some 4"
      (some (4 : Nat)) obsInitial.peerStreamCreditUni)

  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let hooks ← liftIO LeanIn.Runtime.Hooks.new
  let stop ← newStop
  let cancelledTask ← spawnAsync
    (captureDriver
      (ConnectionHandle.openStream? pair.client .bidi hooks clock stop none))
  let _ ← mustDriver "ST15 parked-head turn 1" (ConnectionHandle.waitEstablished pair.client)
  let _ ← mustDriver "ST15 parked-head turn 2" (ConnectionHandle.waitEstablished pair.client)
  let obsHeadParked ← observationOf pair.client
  liftIO (do
    ensureEq "ST15 pendingStreamOpens is one while the bidi head is parked"
      (1 : Nat) obsHeadParked.pendingStreamOpens
    ensureEq "ST15 peerStreamCreditBidi remains some 0 while the bidi head is parked"
      (some (0 : Nat)) obsHeadParked.peerStreamCreditBidi
    ensureEq "ST15 peerStreamCreditUni remains some 4 while the bidi head is parked"
      (some (4 : Nat)) obsHeadParked.peerStreamCreditUni)

  let uniTask ← spawnAsync
    (captureDriver (ConnectionHandle.openStream pair.client .uni))
  let _ ← mustDriver "ST15 queued-uni turn 1" (ConnectionHandle.waitEstablished pair.client)
  let _ ← mustDriver "ST15 queued-uni turn 2" (ConnectionHandle.waitEstablished pair.client)
  let obsBothParked ← observationOf pair.client
  liftIO (do
    ensureEq "ST15 pendingStreamOpens is two while the uni open queues behind the bidi head"
      (2 : Nat) obsBothParked.pendingStreamOpens
    ensureEq "ST15 peerStreamCreditBidi remains some 0 while both are parked"
      (some (0 : Nat)) obsBothParked.peerStreamCreditBidi
    ensureEq "ST15 peerStreamCreditUni remains some 4 while the uni open is queued"
      (some (4 : Nat)) obsBothParked.peerStreamCreditUni)

  fireStop stop
  let _ ← mustDriver "ST15 withdrawal turn 1" (ConnectionHandle.waitEstablished pair.client)
  let _ ← mustDriver "ST15 withdrawal turn 2" (ConnectionHandle.waitEstablished pair.client)
  let cancelled ← awaitAsync cancelledTask
  let uni ← awaitAsync uniTask
  let hooksPending ← liftIO (LeanIn.Runtime.pending hooks)
  let obsAfterWithdraw ← observationOf pair.client
  liftIO (do
    match cancelled with
    | .error error =>
        ensureEq "ST15 cancelled bidi openStream? resolves .error .cancelled"
          (.cancelled : DriverError) error
    | .ok _ =>
        throw (IO.userError
          "ST15 cancelled bidi openStream?: expected .error DriverError.cancelled, observed .ok handle")
    ensureEq "ST15 no hooks registrations remain after head withdrawal"
      (0 : Nat) hooksPending)
  let uniHandle ← match uni with
    | .ok handle => pure handle
    | .error error =>
        liftIO (throw (IO.userError
          s!"ST15 queued uni open: expected .ok handle, observed .error {reprStr error}"))
  liftIO (do
    ensureEq "ST15 admitted uni open resolves .ok with kind uni"
      Quic.StreamType.uni (StreamHandle.kind uniHandle)
    ensureEq "ST15 pendingStreamOpens is zero after head withdrawal and uni admission"
      (0 : Nat) obsAfterWithdraw.pendingStreamOpens
    ensureEq "ST15 peerStreamCreditBidi remains some 0 after withdrawal"
      (some (0 : Nat)) obsAfterWithdraw.peerStreamCreditBidi
    ensureEq "ST15 peerStreamCreditUni is some 3 after admitting one uni stream"
      (some (3 : Nat)) obsAfterWithdraw.peerStreamCreditUni)

  let _ ← mustDriver "ST15 client writes admitted uni payload"
    (StreamHandle.write uniHandle payloadBytes)
  let _ ← mustDriver "ST15 client finishes admitted uni payload"
    (StreamHandle.finish uniHandle)
  let serverUni ← mustDriver "ST15 server accepts admitted uni stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  let chunks ← readChunksUntilFin "ST15 server reads admitted uni payload" serverUni 64
  let obsAfterExchange ← observationOf pair.client
  liftIO (do
    validateChunks "ST15 server reads admitted uni payload" payloadBytes chunks
    ensureEq "ST15 client observation uni credit remains some 3 after the admitted stream exchange"
      (some (3 : Nat)) obsAfterExchange.peerStreamCreditUni)
  teardown "ST15" hc pair

def group : CheckGroup :=
  { name := "contract/drv-st-admission2"
    cases := []
    ioCases :=
      [ checkIO "ST14 uni open with available credit does not bypass a parked bidi head in the mixed-kind FIFO"
          (runScenario "ST14 mixed-kind FIFO" mixedKindFifoProgram),
        checkIO "ST15 withdrawing the parked bidi head admits the queued uni open as the new head with exact credit and pending accounting"
          (runScenario "ST15 head withdrawal" withdrawHeadProgram) ] }

end StreamAdmissionOrder
end Contracts
end QuicDriverCheck
