import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# ST2, ST3, ST7 — cancelable and deadline-bounded reads and opens

A consumer establishes real loopback connection pairs over TLS 1.3 and exercises the public
cancelable wait seams `StreamHandle.read?` and `ConnectionHandle.openStream?` with explicit
`LeanIn.Runtime.Hooks`, a `HarnessClock` clock, a deterministic stop task, and an optional
deadline. Winning stops and deadlines report typed `DriverError.cancelled`/`DriverError.deadline`
and withdraw the parked registration without consuming stream bytes, stream credit, or stream
indices, while already-ready reads and admitted opens return their ordinary result.
-/

namespace QuicDriverCheck
namespace Contracts
namespace StreamCancelable

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def idleMs : Nat := 2000

private def currentPush : IOAsync (LeanIn.Task.Item → BaseIO Unit) :=
  LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.push

private def newStop : IOAsync (LeanIn.Task.Task Unit) := do
  let cell ← liftIO (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let token ← liftIO LeanIn.Task.Cancel.new
  pure (LeanIn.Task.Task.mk cell token)

private def fireStop (stop : LeanIn.Task.Task Unit) : IOAsync Unit := do
  let push ← currentPush
  liftIO (LeanIn.Task.Task.cancel stop push ())

private def readDataChunk (label : String) (handle : StreamHandle) (maxBytes : Nat) :
    IOAsync (Quic.Bytes × Bool) := do
  let result ← mustDriver s!"{label} read" (StreamHandle.read handle maxBytes)
  match result with
  | .data bytes fin =>
      liftIO (ensure s!"{label}: chunk length {bytes.length} exceeds maxBytes {maxBytes}"
        (bytes.length ≤ maxBytes))
      pure (bytes, fin)
  | .reset code =>
      liftIO (throw (IO.userError s!"{label}: unexpected reset result with code {code}"))
  | .stopped code =>
      liftIO (throw (IO.userError s!"{label}: unexpected stopped result with code {code}"))

private partial def readChunksUntilFin (label : String) (handle : StreamHandle)
    (maxBytes : Nat) (fuel : Nat := 64) : IOAsync (List (Quic.Bytes × Bool)) := do
  let mut chunks : List (Quic.Bytes × Bool) := []
  let mut finSeen := false
  let mut remaining := fuel
  while !finSeen && remaining > 0 do
    let chunk ← readDataChunk label handle maxBytes
    chunks := chunks ++ [chunk]
    finSeen := chunk.2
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

private partial def awaitPeerData (label : String) (handle : ConnectionHandle)
    (before : ConnectionObservation) : IOAsync Unit := do
  let mut previous := before
  let mut advanced := false
  let mut stable := 0
  let mut rounds := 0
  while !(advanced && stable >= 3) && rounds < 96 do
    let _ ← mustDriver s!"{label} command turn" (ConnectionHandle.waitEstablished handle)
    let current ← observationOf handle
    if current.datagramsReceived > before.datagramsReceived then
      advanced := true
    if advanced then
      if current == previous then
        stable := stable + 1
      else
        stable := 0
    previous := current
    rounds := rounds + 1
  let finalObs ← observationOf handle
  liftIO (do
    ensure s!"{label}: received a datagram after the peer write" advanced
    ensure s!"{label}: observation settled across consecutive command turns" (stable >= 3)
    ensureEq s!"{label}: connection remains established at the barrier"
      Quic.Connection.Engine.Status.established finalObs.status)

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

private def seedAcceptedStream (pair : Pair) : IOAsync (StreamHandle × StreamHandle) := do
  let streamC ← mustDriver "client open bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let seed := bytesOf "s"
  let _ ← mustDriver "client write seed" (StreamHandle.write streamC seed)
  let _ ← mustDriver "client flush seed" (StreamHandle.flush streamC)
  let streamS ← mustDriver "server accept client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  let seedRead ← mustDriver "server read seed" (StreamHandle.read streamS 8)
  liftIO (ensureEq "server reads the exact seed payload without FIN"
    (ReadResult.data seed false) seedRead)
  pure (streamC, streamS)

private def expectErrorRead {α : Type} (label : String) (expected : DriverError)
    (result : Except DriverError α) : IO Unit := do
  match result with
  | .error error => ensureEq label expected error
  | .ok _ => throw (IO.userError s!"{label}: expected .error {reprStr expected}, observed .ok")

private partial def waitDeadlineArmed (label : String) (hc : LeanIn.Runtime.HarnessClock)
    (handle : ConnectionHandle) (baseline : Nat) (fuel : Nat := 64) : IOAsync Unit := do
  let mut remaining := fuel
  let mut armed := false
  while !armed && remaining > 0 do
    let _ ← mustDriver s!"{label} deadline-arm turn"
      (ConnectionHandle.waitEstablished handle)
    let pendingNow ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
    if pendingNow > baseline then
      armed := true
    remaining := remaining - 1
  liftIO (ensure s!"{label}: deadline timer armed before advance" armed)

private partial def advanceTo (label : String)
    (hc : LeanIn.Runtime.HarnessClock) (target : Nat) (fuel : Nat := 128) : IOAsync Unit := do
  let now ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  if now >= target then
    pure ()
  else if fuel == 0 then
    throw (.userError s!"{label}: clock did not reach target instant")
  else
    let _ ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
    advanceTo label hc target (fuel - 1)

private def awaitWithClock {α : Type} (label : String)
    (hc : LeanIn.Runtime.HarnessClock) (task : LeanIn.Task.Task (Except IO.Error α))
    (target : Nat) : IOAsync α := do
  advanceTo label hc target
  awaitAsync task

private def expectErrorHandle (label : String) (expected : DriverError)
    (result : Except DriverError StreamHandle) : IO Unit := do
  match result with
  | .error error => ensureEq label expected error
  | .ok _ => throw (IO.userError s!"{label}: expected .error {reprStr expected}, observed .ok")

private def cancelableReadProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let (streamC, streamS) ← seedAcceptedStream pair
  let hooks ← liftIO LeanIn.Runtime.Hooks.new
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let stop ← newStop
  let readTask ← spawnAsync
    (captureDriver (StreamHandle.read? streamS 8 hooks clock stop none))
  let _ ← mustDriver "ST2 parked-read turn 1" (ConnectionHandle.waitEstablished pair.serverConn)
  let _ ← mustDriver "ST2 parked-read turn 2" (ConnectionHandle.waitEstablished pair.serverConn)
  fireStop stop
  let parked ← awaitAsync readTask
  let serverClosed ← liftIO (StreamHandle.closed streamS)
  let clientObs ← observationOf pair.client
  let serverObs ← observationOf pair.serverConn
  let hooksPending ← liftIO (LeanIn.Runtime.pending hooks)
  liftIO (do
    expectErrorRead "ST2 parked read? resolves .error .cancelled"
      (.cancelled : DriverError) parked
    ensure "ST2 stream handle stays open after cancelled read?" (!serverClosed)
    ensureEq "ST2 no hooks registrations remain after the cancelled race"
      (0 : Nat) hooksPending
    ensureEq "ST2 client connection remains established"
      Quic.Connection.Engine.Status.established clientObs.status
    ensureEq "ST2 server connection remains established"
      Quic.Connection.Engine.Status.established serverObs.status)
  let payload := bytesOf "intact-payload"
  let _ ← mustDriver "ST2 peer writes named payload" (StreamHandle.write streamC payload)
  let _ ← mustDriver "ST2 peer finishes" (StreamHandle.finish streamC)
  let chunks ← readChunksUntilFin "ST2 subsequent server read" streamS 64
  liftIO (validateChunks "ST2 subsequent server read" payload chunks)
  let clientObsAfter ← observationOf pair.client
  let serverObsAfter ← observationOf pair.serverConn
  let hooksAfter ← liftIO (LeanIn.Runtime.pending hooks)
  let serverClosedAfter ← liftIO (StreamHandle.closed streamS)
  liftIO (do
    ensure "ST2 stream handle stays open after the subsequent payload" (!serverClosedAfter)
    ensureEq "ST2 client connection remains established until teardown"
      Quic.Connection.Engine.Status.established clientObsAfter.status
    ensureEq "ST2 server connection remains established until teardown"
      Quic.Connection.Engine.Status.established serverObsAfter.status
    ensureEq "ST2 no hooks registrations remain before teardown" (0 : Nat) hooksAfter)
  teardown "ST2" hc pair

private def deadlineReadProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let (streamC, streamS) ← seedAcceptedStream pair
  let hooks ← liftIO LeanIn.Runtime.Hooks.new
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let stop ← newStop
  let deadline := some (Std.Time.Millisecond.Offset.ofNat 100)
  let pendingBaseline ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let nowBefore ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  let target := nowBefore + 100 * 1000000
  let readTask ← spawnAsync
    (captureDriver (StreamHandle.read? streamS 8 hooks clock stop deadline))
  waitDeadlineArmed "ST3" hc pair.serverConn pendingBaseline
  let parked ← awaitWithClock "ST3" hc readTask target
  let nowAfter ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  let serverClosed ← liftIO (StreamHandle.closed streamS)
  let hooksPending ← liftIO (LeanIn.Runtime.pending hooks)
  liftIO (do
    ensure "ST3 the harness clock advanced to the armed deadline" (nowAfter > nowBefore)
    expectErrorRead "ST3 deadline read? resolves .error .deadline"
      (.deadline : DriverError) parked
    ensure "ST3 stream handle stays open after expired read?" (!serverClosed)
    ensureEq "ST3 no hooks registrations remain after the expired race"
      (0 : Nat) hooksPending)
  let payload := bytesOf "deadline-payload"
  let _ ← mustDriver "ST3 peer writes named payload" (StreamHandle.write streamC payload)
  let _ ← mustDriver "ST3 peer finishes" (StreamHandle.finish streamC)
  let chunks ← readChunksUntilFin "ST3 subsequent server read" streamS 64
  liftIO (validateChunks "ST3 subsequent server read" payload chunks)
  let clientObsBeforePositive ← observationOf pair.client
  let positivePayload := bytesOf "pong"
  let _ ← mustDriver "ST3 server writes positive payload"
    (StreamHandle.write streamS positivePayload)
  let _ ← mustDriver "ST3 server finishes positive payload" (StreamHandle.finish streamS)
  awaitPeerData "ST3 positive control" pair.client clientObsBeforePositive
  let hooks2 ← liftIO LeanIn.Runtime.Hooks.new
  let stop2 ← newStop
  let positive ← captureDriver
    (StreamHandle.read? streamC 8 hooks2 clock stop2 none)
  let hooks2Pending ← liftIO (LeanIn.Runtime.pending hooks2)
  let clientObsAfter ← observationOf pair.client
  let serverObsAfter ← observationOf pair.serverConn
  liftIO (do
    ensureEq "ST3 ready positive-control read? returns the exact payload with FIN"
      (.ok (.data positivePayload true) : Except DriverError ReadResult) positive
    ensureEq "ST3 no hooks registrations remain after positive control"
      (0 : Nat) hooks2Pending
    ensureEq "ST3 client connection remains established until teardown"
      Quic.Connection.Engine.Status.established clientObsAfter.status
    ensureEq "ST3 server connection remains established until teardown"
      Quic.Connection.Engine.Status.established serverObsAfter.status)
  teardown "ST3" hc pair

private def establishAdmissionPair (hc : LeanIn.Runtime.HarnessClock)
    (files : CredentialFiles) (maxPendingOpens : Nat) : IOAsync Pair := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "ST7 Server.start"
    (Server.start
      (serverConfigWithLimits clock files idleMs 65536 65536 1))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config :=
    { clientConfig clock files serverAddr idleMs with maxPendingOpens := maxPendingOpens }
  liftIO (ensure "ST7 client configured remoteAddr is the server's bound address"
    (decide (config.remoteAddr = serverAddr)))
  let client ← mustDriver "ST7 Client.start" (Client.start config)
  let clientAddr ← liftIO (ConnectionHandle.localAddr client)
  let serverConn ← mustDriver "ST7 ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "ST7 client waitEstablished" (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "ST7 server connection waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  pure { server := server, client := client, serverConn := serverConn,
         serverAddr := serverAddr, clientAddr := clientAddr }

private def cancelableOpenProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishAdmissionPair hc files 2
  settleEstablished pair.client pair.serverConn
  let first ← mustDriver "ST7 open first client bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let firstId := StreamHandle.streamId first
  liftIO (do
    ensureEq "ST7 first stream kind is bidi" Quic.StreamType.bidi (StreamHandle.kind first)
    ensureEq "ST7 first streamId has client-bidi class bits"
      (Quic.StreamId.classBits .client .bidi) (firstId.value % 4)
    ensureEq "ST7 first streamId index is zero" (0 : Nat) (firstId.value / 4))
  let initialObs ← observationOf pair.client
  liftIO (do
    ensureEq "ST7 initial pendingStreamOpens is zero" (0 : Nat) initialObs.pendingStreamOpens
    ensureEq "ST7 initial peerStreamCreditBidi is exhausted (some 0)"
      (some (0 : Nat)) initialObs.peerStreamCreditBidi)

  let clock := LeanIn.Runtime.HarnessClock.clock hc
  -- (1) Deadline withdrawal
  let hooks1 ← liftIO LeanIn.Runtime.Hooks.new
  let stop1 ← newStop
  let deadline := some (Std.Time.Millisecond.Offset.ofNat 100)
  let pendingBaseline ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let nowBefore ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  let target := nowBefore + 100 * 1000000
  let deadlineTask ← spawnAsync
    (captureDriver
      (ConnectionHandle.openStream? pair.client .bidi hooks1 clock stop1 deadline))
  waitDeadlineArmed "ST7 deadline-open" hc pair.client pendingBaseline
  let parkedDeadlineObs ← observationOf pair.client
  liftIO (ensureEq "ST7 deadline open parks one pending open before expiry"
    (1 : Nat) parkedDeadlineObs.pendingStreamOpens)
  let deadlineRes ← awaitWithClock "ST7 deadline-open" hc deadlineTask target
  let nowAfter ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  let afterDeadline ← observationOf pair.client
  let hooks1Pending ← liftIO (LeanIn.Runtime.pending hooks1)
  liftIO (do
    ensure "ST7 the harness clock advanced to the armed open deadline" (nowAfter > nowBefore)
    expectErrorHandle "ST7 deadline openStream? resolves .error .deadline"
      (.deadline : DriverError) deadlineRes
    ensureEq "ST7 pendingStreamOpens is zero after deadline withdrawal"
      (0 : Nat) afterDeadline.pendingStreamOpens
    ensureEq "ST7 peerStreamCreditBidi remains some 0 after deadline withdrawal"
      (some (0 : Nat)) afterDeadline.peerStreamCreditBidi
    ensureEq "ST7 no hooks registrations remain after deadline open race"
      (0 : Nat) hooks1Pending)

  -- (2) Stop withdrawal
  let hooks2 ← liftIO LeanIn.Runtime.Hooks.new
  let stop2 ← newStop
  let stopTask ← spawnAsync
    (captureDriver
      (ConnectionHandle.openStream? pair.client .bidi hooks2 clock stop2 none))
  let _ ← mustDriver "ST7 stop-open turn 1" (ConnectionHandle.waitEstablished pair.client)
  let _ ← mustDriver "ST7 stop-open turn 2" (ConnectionHandle.waitEstablished pair.client)
  let parkedStopObs ← observationOf pair.client
  liftIO (ensureEq "ST7 stop open parks one pending open while parked"
    (1 : Nat) parkedStopObs.pendingStreamOpens)
  fireStop stop2
  let stopRes ← awaitAsync stopTask
  let afterStop ← observationOf pair.client
  let hooks2Pending ← liftIO (LeanIn.Runtime.pending hooks2)
  liftIO (do
    expectErrorHandle "ST7 stop openStream? resolves .error .cancelled"
      (.cancelled : DriverError) stopRes
    ensureEq "ST7 pendingStreamOpens is zero after stop withdrawal"
      (0 : Nat) afterStop.pendingStreamOpens
    ensureEq "ST7 peerStreamCreditBidi remains some 0 after stop withdrawal"
      (some (0 : Nat)) afterStop.peerStreamCreditBidi
    ensureEq "ST7 no hooks registrations remain after stop open race"
      (0 : Nat) hooks2Pending)

  -- (3) First-wins admitted control on the server connection
  let hooks3 ← liftIO LeanIn.Runtime.Hooks.new
  let stop3 ← newStop
  let serverBefore ← observationOf pair.serverConn
  let grantedBidi := 4
  let grantedUni := 4
  liftIO (do
    ensureEq "ST7 server initial peerStreamCreditBidi equals client's granted 4"
      (some grantedBidi) serverBefore.peerStreamCreditBidi
    ensureEq "ST7 server initial peerStreamCreditUni equals client's granted 4"
      (some grantedUni) serverBefore.peerStreamCreditUni)
  let admittedRes ← captureDriver
    (ConnectionHandle.openStream? pair.serverConn .bidi hooks3 clock stop3 none)
  let serverStream ← match admittedRes with
    | .ok handle => pure handle
    | .error error =>
        liftIO (throw (IO.userError
          s!"ST7 admitted openStream?: expected .ok, observed .error {reprStr error}"))
  fireStop stop3
  let _ ← mustDriver "ST7 admitted-open turn" (ConnectionHandle.waitEstablished pair.serverConn)
  let serverAfter ← observationOf pair.serverConn
  let hooks3Pending ← liftIO (LeanIn.Runtime.pending hooks3)
  let admittedClosed ← liftIO (StreamHandle.closed serverStream)
  liftIO (do
    ensure "ST7 admitted server stream handle stays open after late stop fire"
      (!admittedClosed)
    ensureEq "ST7 pendingStreamOpens is zero after admitted open"
      (0 : Nat) serverAfter.pendingStreamOpens
    ensureEq "ST7 server peerStreamCreditBidi decremented by exactly one admitted stream"
      (some (grantedBidi - 1)) serverAfter.peerStreamCreditBidi
    ensureEq "ST7 server peerStreamCreditUni unchanged by bidi admitted open"
      (some grantedUni) serverAfter.peerStreamCreditUni
    ensureEq "ST7 no hooks registrations remain after admitted open control"
      (0 : Nat) hooks3Pending)
  let payload := bytesOf "admitted-bytes"
  let _ ← mustDriver "ST7 server writes admitted payload"
    (StreamHandle.write serverStream payload)
  let _ ← mustDriver "ST7 server flushes admitted payload"
    (StreamHandle.flush serverStream)
  let _ ← mustDriver "ST7 server finishes admitted payload"
    (StreamHandle.finish serverStream)
  let clientAccepted ← mustDriver "ST7 client accepts server stream"
    (ConnectionHandle.acceptStream pair.client)
  let chunks ← readChunksUntilFin "ST7 client read admitted payload" clientAccepted 64
  liftIO (validateChunks "ST7 client read admitted payload" payload chunks)
  teardown "ST7" hc pair

def group : CheckGroup :=
  { name := "contract/drv-st-cancel1"
    cases := []
    ioCases :=
      [ checkIO "ST2 cancelable read resolves cancelled on stop without consuming bytes"
          (runScenario "ST2 cancelable read" cancelableReadProgram),
        checkIO "ST3 deadline read resolves deadline without consuming bytes and ready read? returns payload"
          (runScenario "ST3 deadline read" deadlineReadProgram),
        checkIO "ST7 cancelable and deadline opens withdraw pending entries without consuming credit or indices and admitted control succeeds"
          (runScenario "ST7 cancelable open" cancelableOpenProgram) ] }

end StreamCancelable
end Contracts
end QuicDriverCheck
