import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# DRV6 — stream reset, stopSending, peer notifications, and stream lifecycle

A consumer establishes real loopback connections over TLS 1.3 and exercises stream reset and
stop-sending in both directions: local buffer discard on an accepted reset, retained buffers on
refused codes and engine transitions, parked reads resolved to terminal `ReadResult.reset`
results while peer STOP_SENDING remains send-side-only and never a read terminal, directional
send-side refusals with local `stopSending` independence, peer terminal refusal precedence,
handles registered after a notification, and local handle-close and connection-close precedence
over peer terminal state.
-/

namespace QuicDriverCheck
namespace Contracts
namespace ResetStop

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def idleMs : Nat := 2000
private def resetCode : Nat := 42
private def serverCode : Nat := 0x55
private def stopCode : Nat := 0x1337
private def serverStopCode : Nat := 0x2468
private def afterRegisterCode : Nat := 0x77
private def closeCode : Nat := 0x31
private def overflowCode : Nat := 2 ^ 62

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

private partial def readExactNoFin (label : String) (handle : StreamHandle)
    (expectedLen : Nat) (maxBytes : Nat) (fuel : Nat := 64) : IOAsync Quic.Bytes := do
  let mut collected : Quic.Bytes := []
  let mut remaining := fuel
  while collected.length < expectedLen && remaining > 0 do
    let (bytes, fin) ← readDataChunk label handle maxBytes
    liftIO (ensure s!"{label}: unexpected FIN before {expectedLen} bytes" (!fin))
    collected := collected ++ bytes
    remaining := remaining - 1
  liftIO (ensure s!"{label}: received {collected.length} bytes, expected {expectedLen}"
    (collected.length == expectedLen))
  pure collected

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

private def assertAfterFin (label : String) (handle : StreamHandle) : IOAsync Unit := do
  let result ← mustDriver s!"{label} read after FIN" (StreamHandle.read handle 4)
  liftIO (ensureEq s!"{label}: read after delivered FIN returns .data [] false"
    (ReadResult.data ([] : Quic.Bytes) false) result)

private def expectUnit (label : String) (expected : DriverError)
    (action : LeanIn.Task.EAsync DriverError Unit) : IOAsync Unit := do
  let result ← captureDriver action
  liftIO (ensureEq label (.error expected : Except DriverError Unit) result)

private def expectReadError (label : String) (expected : DriverError)
    (action : LeanIn.Task.EAsync DriverError ReadResult) : IOAsync Unit := do
  let result ← captureDriver action
  liftIO (ensureEq label (.error expected : Except DriverError ReadResult) result)

private def assertPeerResetOps (label : String) (handle : StreamHandle) (code : Nat) :
    IOAsync Unit := do
  expectUnit s!"{label}: write refuses streamReset" (.streamReset code)
    (StreamHandle.write handle (bytesOf "x"))
  expectUnit s!"{label}: flush refuses streamReset" (.streamReset code)
    (StreamHandle.flush handle)
  expectUnit s!"{label}: finish refuses streamReset" (.streamReset code)
    (StreamHandle.finish handle)
  expectUnit s!"{label}: reset refuses streamReset" (.streamReset code)
    (StreamHandle.reset handle code)
  expectUnit s!"{label}: stopSending refuses streamReset" (.streamReset code)
    (StreamHandle.stopSending handle code)

private def expectUnitOk (label : String)
    (action : LeanIn.Task.EAsync DriverError Unit) : IOAsync Unit := do
  let result ← captureDriver action
  liftIO (ensureEq label (.ok () : Except DriverError Unit) result)

private def expectNoReadResult (label : String)
    (observed : Option (Except DriverError ReadResult)) : IOAsync Unit := do
  liftIO (ensureEq label (none : Option (Except DriverError ReadResult)) observed)

private partial def awaitReadDone (label : String) (handle : ConnectionHandle)
    (done : IO.Ref (Option (Except DriverError ReadResult))) (fuel : Nat) :
    IOAsync (Except DriverError ReadResult) := do
  match ← liftIO done.get with
  | some result => pure result
  | none =>
      if fuel == 0 then
        throw (.userError s!"{label}: parked read did not resolve within bounded barriers")
      else
        let _ ← captureDriver (ConnectionHandle.waitEstablished handle)
        awaitReadDone label handle done (fuel - 1)

private def assertPeerStoppedOps (label : String) (handle : StreamHandle) (code : Nat) :
    IOAsync Unit := do
  expectUnit s!"{label}: write refuses streamStopped" (.streamStopped code)
    (StreamHandle.write handle (bytesOf "x"))
  expectUnit s!"{label}: flush refuses streamStopped" (.streamStopped code)
    (StreamHandle.flush handle)
  expectUnit s!"{label}: finish refuses streamStopped" (.streamStopped code)
    (StreamHandle.finish handle)
  expectUnit s!"{label}: reset refuses streamStopped" (.streamStopped code)
    (StreamHandle.reset handle code)
  expectUnitOk s!"{label}: local stopSending succeeds independently of peer STOP_SENDING"
    (StreamHandle.stopSending handle code)

private def assertHandleClosedOps (label : String) (handle : StreamHandle) (code : Nat) :
    IOAsync Unit := do
  expectUnit s!"{label}: write refuses handleClosed" .handleClosed
    (StreamHandle.write handle (bytesOf "x"))
  expectUnit s!"{label}: flush refuses handleClosed" .handleClosed
    (StreamHandle.flush handle)
  expectUnit s!"{label}: finish refuses handleClosed" .handleClosed
    (StreamHandle.finish handle)
  expectUnit s!"{label}: reset refuses handleClosed" .handleClosed
    (StreamHandle.reset handle code)
  expectUnit s!"{label}: stopSending refuses handleClosed" .handleClosed
    (StreamHandle.stopSending handle code)

private def assertConnectionClosedOps (label : String) (handle : StreamHandle)
    (code : Nat) : IOAsync Unit := do
  expectUnit s!"{label}: write refuses connectionClosed" (.engine .connectionClosed)
    (StreamHandle.write handle (bytesOf "x"))
  expectUnit s!"{label}: flush refuses connectionClosed" (.engine .connectionClosed)
    (StreamHandle.flush handle)
  expectUnit s!"{label}: finish refuses connectionClosed" (.engine .connectionClosed)
    (StreamHandle.finish handle)
  expectUnit s!"{label}: reset refuses connectionClosed" (.engine .connectionClosed)
    (StreamHandle.reset handle code)
  expectUnit s!"{label}: stopSending refuses connectionClosed" (.engine .connectionClosed)
    (StreamHandle.stopSending handle code)
  expectReadError s!"{label}: read refuses connectionClosed" (.engine .connectionClosed)
    (StreamHandle.read handle 8)

private def assertTerminalRead (label : String) (handle : StreamHandle)
    (expected : ReadResult) : IOAsync Unit := do
  let first ← mustDriver s!"{label} read" (StreamHandle.read handle 8)
  let second ← mustDriver s!"{label} read again" (StreamHandle.read handle 8)
  liftIO (do
    ensureEq s!"{label}: first read returns the terminal result" expected first
    ensureEq s!"{label}: second read returns the same terminal result" expected second)

/-- Wait across bounded owner-lane command turns until the connection's received-datagram
counter advances past `before` and its observation stays unchanged for several consecutive
turns, so the peer's datagram has been processed and its observation published. -/
private partial def awaitDatagramAdvance (label : String) (handle : ConnectionHandle)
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
    ensure s!"{label}: received a datagram after the peer action" advanced
    ensure s!"{label}: observation settled across consecutive command turns" (stable >= 3)
    ensureEq s!"{label}: connection remains established at the barrier"
      Quic.Connection.Engine.Status.established finalObs.status)

private def freshPair : IOAsync (LeanIn.Runtime.HarnessClock × Pair) := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  pure (hc, pair)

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

private def resetLifecycleProgram : IOAsync Unit := do
  let (hc, pair) ← freshPair
  let stream ← mustDriver "client open bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let streamId := StreamHandle.streamId stream
  liftIO (do
    ensureEq "opened stream kind is bidi" Quic.StreamType.bidi (StreamHandle.kind stream)
    ensureEq "opened streamId has client-bidi class bits"
      (Quic.StreamId.classBits .client .bidi) (streamId.value % 4))
  let head := bytesOf "head"
  let tail := bytesOf "tail"
  let _ ← mustDriver "client buffer head" (StreamHandle.write stream head)
  let _ ← mustDriver "client flush head" (StreamHandle.flush stream)
  let serverStream ← mustDriver "server accept client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (do
    ensureEq "accepted streamId equals opener streamId" streamId
      (StreamHandle.streamId serverStream)
    ensureEq "accepted stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind serverStream))
  let receivedHead ← readExactNoFin "server read head" serverStream head.length 8
  liftIO (ensureEq "server reads the exact head payload without FIN" head receivedHead)
  let _ ← mustDriver "client buffer unflushed tail" (StreamHandle.write stream tail)
  let pendingReadTask ← spawnAsync (captureDriver (StreamHandle.read serverStream 8))
  let _ ← mustDriver "server parked-read turn 1"
    (ConnectionHandle.waitEstablished pair.serverConn)
  let _ ← mustDriver "server parked-read turn 2"
    (ConnectionHandle.waitEstablished pair.serverConn)
  let resetRes ← captureDriver (StreamHandle.reset stream resetCode)
  liftIO (ensureEq "client reset resolves .ok ()" (.ok () : Except DriverError Unit) resetRes)
  let pendingRead ← awaitAsync pendingReadTask
  liftIO (ensureEq "server parked read resolves .reset with the configured code"
    (.ok (.reset resetCode) : Except DriverError ReadResult) pendingRead)
  assertTerminalRead "server reset stream" serverStream (.reset resetCode)
  assertPeerResetOps "server reset stream" serverStream resetCode
  let serverClosed ← liftIO (StreamHandle.closed serverStream)
  let serverObs ← observationOf pair.serverConn
  let clientObs ← observationOf pair.client
  liftIO (do
    ensure "server stream handle reports closed == false" (!serverClosed)
    ensureEq "server connection remains established after peer reset"
      Quic.Connection.Engine.Status.established serverObs.status
    ensureEq "client connection remains established after local reset"
      Quic.Connection.Engine.Status.established clientObs.status)
  let obsAfterReset ← observationOf pair.client
  let flushEmpty ← captureDriver (StreamHandle.flush stream)
  let _ ← mustDriver "post-reset flush turn" (ConnectionHandle.waitEstablished pair.client)
  let obsAfterFlush ← observationOf pair.client
  liftIO (do
    ensureEq "flush after accepted reset is an empty-buffer no-op"
      (.ok () : Except DriverError Unit) flushEmpty
    ensureEq "post-reset empty flush sends no datagram" obsAfterReset.datagramsSent
      obsAfterFlush.datagramsSent
    ensureEq "post-reset empty flush sends no bytes" obsAfterReset.bytesSent
      obsAfterFlush.bytesSent)
  let _ ← mustDriver "client buffer x after reset" (StreamHandle.write stream (bytesOf "x"))
  let flushRefused ← captureDriver (StreamHandle.flush stream)
  liftIO (ensureEq "flush after local reset refuses invalidTransition"
    (.error (.engine (.stream .invalidTransition)) : Except DriverError Unit) flushRefused)
  let finishRefused ← captureDriver (StreamHandle.finish stream)
  liftIO (ensureEq "finish after local reset refuses invalidTransition"
    (.error (.engine (.stream .invalidTransition)) : Except DriverError Unit) finishRefused)
  let repeatedReset ← captureDriver (StreamHandle.reset stream resetCode)
  liftIO (ensureEq "repeated reset with the same valid code refuses invalidTransition"
    (.error (.engine (.stream .invalidTransition)) : Except DriverError Unit) repeatedReset)
  let retainedFlush ← captureDriver (StreamHandle.flush stream)
  liftIO (ensureEq "buffer remains intact across the refused repeated reset"
    (.error (.engine (.stream .invalidTransition)) : Except DriverError Unit) retainedFlush)
  let sibling ← mustDriver "client open sibling bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let siblingId := StreamHandle.streamId sibling
  liftIO (do
    ensure "sibling streamId differs from the reset streamId" (siblingId != streamId)
    ensureEq "sibling stream kind is bidi" Quic.StreamType.bidi (StreamHandle.kind sibling))
  let siblingPayload := bytesOf "sib"
  let replyPayload := bytesOf "back"
  let _ ← mustDriver "client buffer sibling payload" (StreamHandle.write sibling siblingPayload)
  let _ ← mustDriver "client flush sibling payload" (StreamHandle.flush sibling)
  let _ ← mustDriver "client finish sibling" (StreamHandle.finish sibling)
  let serverSibling ← mustDriver "server accept sibling stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (do
    ensureEq "server sibling streamId equals opener streamId" siblingId
      (StreamHandle.streamId serverSibling)
    ensureEq "server sibling stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind serverSibling))
  let siblingChunks ← readChunksUntilFin "server read sibling" serverSibling 8
  liftIO (validateChunks "server read sibling" siblingPayload siblingChunks)
  assertAfterFin "server read sibling" serverSibling
  let _ ← mustDriver "server buffer reply payload" (StreamHandle.write serverSibling replyPayload)
  let _ ← mustDriver "server flush reply payload" (StreamHandle.flush serverSibling)
  let _ ← mustDriver "server finish reply" (StreamHandle.finish serverSibling)
  let replyChunks ← readChunksUntilFin "client read sibling reply" sibling 8
  liftIO (validateChunks "client read sibling reply" replyPayload replyChunks)
  assertAfterFin "client read sibling reply" sibling
  let endObs ← observationOf pair.client
  liftIO (ensureEq "connection remains established after sibling exchange"
    Quic.Connection.Engine.Status.established endObs.status)
  teardown "reset lifecycle" hc pair

private def serverResetProgram : IOAsync Unit := do
  let (hc, pair) ← freshPair
  liftIO (ensure "server reset code is distinct from the client reset code"
    (serverCode != resetCode))
  let serverStream ← mustDriver "server open bidi stream"
    (ConnectionHandle.openStream pair.serverConn .bidi)
  let serverId := StreamHandle.streamId serverStream
  liftIO (do
    ensureEq "server-opened stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind serverStream)
    ensureEq "server-opened streamId has server-bidi class bits"
      (Quic.StreamId.classBits .server .bidi) (serverId.value % 4))
  let payload := bytesOf "srvhead"
  let _ ← mustDriver "server buffer payload" (StreamHandle.write serverStream payload)
  let _ ← mustDriver "server flush payload" (StreamHandle.flush serverStream)
  let clientStream ← mustDriver "client accept server stream"
    (ConnectionHandle.acceptStream pair.client)
  liftIO (do
    ensureEq "client-accepted streamId equals opener streamId" serverId
      (StreamHandle.streamId clientStream)
    ensureEq "client-accepted stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind clientStream))
  let received ← readExactNoFin "client read payload" clientStream payload.length 8
  liftIO (ensureEq "client reads the exact flushed payload" payload received)
  let resetRes ← captureDriver (StreamHandle.reset serverStream serverCode)
  liftIO (ensureEq "server reset resolves .ok ()" (.ok () : Except DriverError Unit) resetRes)
  assertTerminalRead "client on server reset" clientStream (.reset serverCode)
  assertPeerResetOps "client on server reset" clientStream serverCode
  let clientClosed ← liftIO (StreamHandle.closed clientStream)
  let clientObs ← observationOf pair.client
  liftIO (do
    ensure "client stream handle reports closed == false" (!clientClosed)
    ensureEq "client connection remains established after peer reset"
      Quic.Connection.Engine.Status.established clientObs.status)
  teardown "server reset" hc pair

private def stopSendingLifecycleProgram : IOAsync Unit := do
  let (hc, pair) ← freshPair
  liftIO (ensure "stopSending code is distinct from the reset codes"
    (stopCode != resetCode && stopCode != serverCode))
  let stream ← mustDriver "client open bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let streamId := StreamHandle.streamId stream
  liftIO (do
    ensureEq "opened stream kind is bidi" Quic.StreamType.bidi (StreamHandle.kind stream)
    ensureEq "opened streamId has client-bidi class bits"
      (Quic.StreamId.classBits .client .bidi) (streamId.value % 4))
  let payload := bytesOf "hello"
  let _ ← mustDriver "client buffer payload" (StreamHandle.write stream payload)
  let _ ← mustDriver "client flush payload" (StreamHandle.flush stream)
  let serverStream ← mustDriver "server accept client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (do
    ensureEq "accepted streamId equals opener streamId" streamId
      (StreamHandle.streamId serverStream)
    ensureEq "accepted stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind serverStream))
  let received ← readExactNoFin "server read payload" serverStream payload.length 8
  liftIO (ensureEq "server reads the exact flushed payload" payload received)
  let pendingReadDone ← liftIO (IO.mkRef (none : Option (Except DriverError ReadResult)))
  let pendingReadTask ← spawnAsync (do
    let result ← captureDriver (StreamHandle.read serverStream 8)
    liftIO (pendingReadDone.set (some result)))
  let _ ← mustDriver "server parked-read turn 1"
    (ConnectionHandle.waitEstablished pair.serverConn)
  let _ ← mustDriver "server parked-read turn 2"
    (ConnectionHandle.waitEstablished pair.serverConn)
  let stopRes ← captureDriver (StreamHandle.stopSending stream stopCode)
  liftIO (ensureEq "client stopSending resolves .ok ()"
    (.ok () : Except DriverError Unit) stopRes)
  for _ in List.range 2 do
    let _ ← mustDriver "server parked-read stays parked turn"
      (ConnectionHandle.waitEstablished pair.serverConn)
  let parkedAfterStop ← liftIO pendingReadDone.get
  expectNoReadResult
    "server parked read stays parked after peer STOP_SENDING (no .stopped terminal)"
    parkedAfterStop
  assertPeerStoppedOps "server stopped stream" serverStream stopCode
  let serverClosed ← liftIO (StreamHandle.closed serverStream)
  let serverObs ← observationOf pair.serverConn
  liftIO (do
    ensure "server stream handle reports closed == false" (!serverClosed)
    ensureEq "server connection remains established after peer stopSending"
      Quic.Connection.Engine.Status.established serverObs.status)
  let clientRead ← mustDriver "client read after peer reset from stopSending"
    (StreamHandle.read stream 8)
  liftIO (ensureEq "client read returns .reset carrying the same stopSending code"
    (.reset stopCode : ReadResult) clientRead)
  let clientRead2 ← mustDriver "client second read"
    (StreamHandle.read stream 8)
  liftIO (ensureEq "client second read returns the same .reset result"
    (.reset stopCode : ReadResult) clientRead2)
  assertPeerResetOps "client after stopSending peer reset" stream stopCode
  let clientClosed ← liftIO (StreamHandle.closed stream)
  let clientObs ← observationOf pair.client
  liftIO (do
    ensure "client stream handle reports closed == false" (!clientClosed)
    ensureEq "client connection remains established after stopSending lifecycle"
      Quic.Connection.Engine.Status.established clientObs.status)
  teardown "stopSending lifecycle" hc pair

private def serverStopSendingProgram : IOAsync Unit := do
  let (hc, pair) ← freshPair
  liftIO (ensure "server stopSending code is distinct from the other configured codes"
    (serverStopCode != stopCode && serverStopCode != resetCode && serverStopCode != serverCode))
  let serverStream ← mustDriver "server open bidi stream"
    (ConnectionHandle.openStream pair.serverConn .bidi)
  let serverId := StreamHandle.streamId serverStream
  liftIO (do
    ensureEq "server-opened stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind serverStream)
    ensureEq "server-opened streamId has server-bidi class bits"
      (Quic.StreamId.classBits .server .bidi) (serverId.value % 4))
  let payload := bytesOf "spayload"
  let _ ← mustDriver "server buffer payload" (StreamHandle.write serverStream payload)
  let _ ← mustDriver "server flush payload" (StreamHandle.flush serverStream)
  let clientStream ← mustDriver "client accept server stream"
    (ConnectionHandle.acceptStream pair.client)
  liftIO (do
    ensureEq "client-accepted streamId equals opener streamId" serverId
      (StreamHandle.streamId clientStream)
    ensureEq "client-accepted stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind clientStream))
  let received ← readExactNoFin "client read payload" clientStream payload.length 8
  liftIO (ensureEq "client reads the exact flushed payload" payload received)
  let pendingReadDone ← liftIO (IO.mkRef (none : Option (Except DriverError ReadResult)))
  let pendingReadTask ← spawnAsync (do
    let result ← captureDriver (StreamHandle.read clientStream 8)
    liftIO (pendingReadDone.set (some result)))
  let _ ← mustDriver "client parked-read turn 1"
    (ConnectionHandle.waitEstablished pair.client)
  let _ ← mustDriver "client parked-read turn 2"
    (ConnectionHandle.waitEstablished pair.client)
  let stopRes ← captureDriver (StreamHandle.stopSending serverStream serverStopCode)
  liftIO (ensureEq "server stopSending resolves .ok ()"
    (.ok () : Except DriverError Unit) stopRes)
  for _ in List.range 2 do
    let _ ← mustDriver "client parked-read stays parked turn"
      (ConnectionHandle.waitEstablished pair.client)
  let parkedAfterStop ← liftIO pendingReadDone.get
  expectNoReadResult
    "client parked read stays parked after peer STOP_SENDING (no .stopped terminal)"
    parkedAfterStop
  assertPeerStoppedOps "client stopped stream" clientStream serverStopCode
  let clientClosed ← liftIO (StreamHandle.closed clientStream)
  liftIO (ensure "client stream handle reports closed == false" (!clientClosed))
  let serverRead ← mustDriver "server read after peer reset from stopSending"
    (StreamHandle.read serverStream 8)
  liftIO (ensureEq "server read returns .reset carrying the same stopSending code"
    (.reset serverStopCode : ReadResult) serverRead)
  let serverRead2 ← mustDriver "server second read"
    (StreamHandle.read serverStream 8)
  liftIO (ensureEq "server second read returns the same .reset result"
    (.reset serverStopCode : ReadResult) serverRead2)
  assertPeerResetOps "server after stopSending peer reset" serverStream serverStopCode
  let serverClosed ← liftIO (StreamHandle.closed serverStream)
  liftIO (ensure "server stream handle reports closed == false" (!serverClosed))
  teardown "server stopSending" hc pair

private def stopSendingUniBufferProgram : IOAsync Unit := do
  let (hc, pair) ← freshPair
  let stream ← mustDriver "client open uni stream"
    (ConnectionHandle.openStream pair.client .uni)
  let streamId := StreamHandle.streamId stream
  liftIO (do
    ensureEq "opened uni stream kind is uni" Quic.StreamType.uni (StreamHandle.kind stream)
    ensureEq "opened uni streamId has client-uni class bits"
      (Quic.StreamId.classBits .client .uni) (streamId.value % 4))
  let payload := bytesOf "keep"
  let _ ← mustDriver "client buffer keep" (StreamHandle.write stream payload)
  let stopRes ← captureDriver (StreamHandle.stopSending stream stopCode)
  liftIO (ensureEq "stopSending on a locally initiated unidirectional stream refuses invalidTransition"
    (.error (.engine (.stream .invalidTransition)) : Except DriverError Unit) stopRes)
  let flushRes ← captureDriver (StreamHandle.flush stream)
  liftIO (ensureEq "flush after refused stopSending succeeds with the buffer intact"
    (.ok () : Except DriverError Unit) flushRes)
  let finishRes ← captureDriver (StreamHandle.finish stream)
  liftIO (ensureEq "finish after refused stopSending succeeds"
    (.ok () : Except DriverError Unit) finishRes)
  let serverStream ← mustDriver "server accept client uni stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (do
    ensureEq "server-accepted uni streamId equals opener streamId" streamId
      (StreamHandle.streamId serverStream)
    ensureEq "server-accepted uni stream kind is uni" Quic.StreamType.uni
      (StreamHandle.kind serverStream))
  let chunks ← readChunksUntilFin "server read keep" serverStream 8
  liftIO (validateChunks "server read keep" payload chunks)
  assertAfterFin "server read keep" serverStream
  teardown "uni stopSending buffer" hc pair

private def invalidCodeProgram : IOAsync Unit := do
  let (hc, pair) ← freshPair
  let resetStream ← mustDriver "client open reset-overflow bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let resetPayload := bytesOf "bufA"
  let _ ← mustDriver "client buffer reset-overflow payload"
    (StreamHandle.write resetStream resetPayload)
  let overflowReset ← captureDriver (StreamHandle.reset resetStream overflowCode)
  liftIO (ensureEq "reset with an unrepresentable code refuses codec overflow"
    (.error (.engine (.codec .overflow)) : Except DriverError Unit) overflowReset)
  let resetFlush ← captureDriver (StreamHandle.flush resetStream)
  liftIO (ensureEq "buffer retained after refused overflow reset: flush succeeds"
    (.ok () : Except DriverError Unit) resetFlush)
  let serverResetStream ← mustDriver "server accept reset-overflow stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "server accepted overflow-reset streamId equals opener streamId"
    (StreamHandle.streamId resetStream) (StreamHandle.streamId serverResetStream))
  let resetReceived ← readExactNoFin "server read retained reset payload"
    serverResetStream resetPayload.length 8
  liftIO (ensureEq "peer reads the exact payload retained across the refused reset"
    resetPayload resetReceived)
  let validReset ← captureDriver (StreamHandle.reset resetStream resetCode)
  liftIO (ensureEq "subsequent valid reset resolves .ok ()"
    (.ok () : Except DriverError Unit) validReset)
  let stopStream ← mustDriver "client open stopSending-overflow bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let stopPayload := bytesOf "bufB"
  let _ ← mustDriver "client buffer stopSending-overflow payload"
    (StreamHandle.write stopStream stopPayload)
  let overflowStop ← captureDriver (StreamHandle.stopSending stopStream overflowCode)
  liftIO (ensureEq "stopSending with an unrepresentable code refuses codec overflow"
    (.error (.engine (.codec .overflow)) : Except DriverError Unit) overflowStop)
  let stopFlush ← captureDriver (StreamHandle.flush stopStream)
  liftIO (ensureEq "buffer retained after refused overflow stopSending: flush succeeds"
    (.ok () : Except DriverError Unit) stopFlush)
  let serverStopStream ← mustDriver "server accept stopSending-overflow stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "server accepted overflow-stopSending streamId equals opener streamId"
    (StreamHandle.streamId stopStream) (StreamHandle.streamId serverStopStream))
  let stopReceived ← readExactNoFin "server read retained stopSending payload"
    serverStopStream stopPayload.length 8
  liftIO (ensureEq "peer reads the exact payload retained across the refused stopSending"
    stopPayload stopReceived)
  teardown "invalid code" hc pair

private def lateHandleProgram : IOAsync Unit := do
  let (hc, pair) ← freshPair
  let stream ← mustDriver "client open bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let streamId := StreamHandle.streamId stream
  liftIO (do
    ensureEq "opened stream kind is bidi" Quic.StreamType.bidi (StreamHandle.kind stream)
    ensureEq "opened streamId has client-bidi class bits"
      (Quic.StreamId.classBits .client .bidi) (streamId.value % 4))
  let payload := bytesOf "late"
  let beforePayload ← observationOf pair.serverConn
  let _ ← mustDriver "client buffer payload" (StreamHandle.write stream payload)
  let _ ← mustDriver "client flush payload" (StreamHandle.flush stream)
  awaitDatagramAdvance "server payload barrier" pair.serverConn beforePayload
  let beforeReset ← observationOf pair.serverConn
  let resetRes ← captureDriver (StreamHandle.reset stream afterRegisterCode)
  liftIO (ensureEq "client reset resolves .ok ()"
    (.ok () : Except DriverError Unit) resetRes)
  awaitDatagramAdvance "server reset barrier" pair.serverConn beforeReset
  let serverStream ← mustDriver "server accept existing reset stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (do
    ensureEq "late-accepted streamId equals opener streamId" streamId
      (StreamHandle.streamId serverStream)
    ensureEq "late-accepted stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind serverStream))
  let serverClosed ← liftIO (StreamHandle.closed serverStream)
  liftIO (ensure "late-accepted handle reports closed == false" (!serverClosed))
  let firstRead ← mustDriver "late-accepted first read"
    (StreamHandle.read serverStream 8)
  liftIO (ensureEq "late-accepted handle first read carries the stored reset code"
    (.reset afterRegisterCode : ReadResult) firstRead)
  let secondRead ← mustDriver "late-accepted second read"
    (StreamHandle.read serverStream 8)
  liftIO (ensureEq "late-accepted handle second read returns the same reset result"
    (.reset afterRegisterCode : ReadResult) secondRead)
  assertPeerResetOps "late-accepted handle" serverStream afterRegisterCode
  teardown "late handle" hc pair

private def handleClosePrecedenceProgram : IOAsync Unit := do
  let (hc, pair) ← freshPair
  let stream ← mustDriver "client open bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let payload := bytesOf "peer"
  let _ ← mustDriver "client buffer payload" (StreamHandle.write stream payload)
  let _ ← mustDriver "client flush payload" (StreamHandle.flush stream)
  let serverStream ← mustDriver "server accept client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (do
    ensureEq "accepted streamId equals opener streamId"
      (StreamHandle.streamId stream) (StreamHandle.streamId serverStream)
    ensureEq "accepted stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind serverStream))
  let received ← readExactNoFin "server read payload" serverStream payload.length 8
  liftIO (ensureEq "server reads the exact flushed payload" payload received)
  let pendingReadTask ← spawnAsync (captureDriver (StreamHandle.read serverStream 8))
  let _ ← mustDriver "server parked-read turn 1"
    (ConnectionHandle.waitEstablished pair.serverConn)
  let _ ← mustDriver "server parked-read turn 2"
    (ConnectionHandle.waitEstablished pair.serverConn)
  let resetRes ← captureDriver (StreamHandle.reset stream resetCode)
  liftIO (ensureEq "client reset resolves .ok ()"
    (.ok () : Except DriverError Unit) resetRes)
  let pendingRead ← awaitAsync pendingReadTask
  liftIO (ensureEq "server handle observes the peer reset with the configured code"
    (.ok (.reset resetCode) : Except DriverError ReadResult) pendingRead)
  let serverRead ← mustDriver "server read reset stream" (StreamHandle.read serverStream 8)
  liftIO (ensureEq "server second read returns the same reset result"
    (.reset resetCode : ReadResult) serverRead)
  let closeRes ← captureDriver (StreamHandle.close serverStream)
  let closedAfter ← liftIO (StreamHandle.closed serverStream)
  liftIO (do
    ensureEq "server stream close resolves .ok ()" (.ok () : Except DriverError Unit) closeRes
    ensure "server stream handle reports closed == true after local close" closedAfter)
  assertHandleClosedOps "server handle close" serverStream resetCode
  let closeAgain ← captureDriver (StreamHandle.close serverStream)
  liftIO (ensureEq "second server stream close resolves .ok ()"
    (.ok () : Except DriverError Unit) closeAgain)
  let serverObs ← observationOf pair.serverConn
  liftIO (ensureEq "connection remains established after local handle close"
    Quic.Connection.Engine.Status.established serverObs.status)
  teardown "handle close precedence" hc pair

private def connectionClosePrecedenceProgram : IOAsync Unit := do
  let (hc, pair) ← freshPair
  let stream ← mustDriver "client open bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let payload := bytesOf "stop"
  let _ ← mustDriver "client buffer payload" (StreamHandle.write stream payload)
  let _ ← mustDriver "client flush payload" (StreamHandle.flush stream)
  let serverStream ← mustDriver "server accept client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (do
    ensureEq "accepted streamId equals opener streamId"
      (StreamHandle.streamId stream) (StreamHandle.streamId serverStream)
    ensureEq "accepted stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind serverStream))
  let received ← readExactNoFin "server read payload" serverStream payload.length 8
  liftIO (ensureEq "server reads the exact flushed payload" payload received)
  let stopRes ← captureDriver (StreamHandle.stopSending stream stopCode)
  liftIO (ensureEq "client stopSending resolves .ok ()"
    (.ok () : Except DriverError Unit) stopRes)
  let pendingReadDone ← liftIO (IO.mkRef (none : Option (Except DriverError ReadResult)))
  let pendingReadTask ← spawnAsync (do
    let result ← captureDriver (StreamHandle.read serverStream 8)
    liftIO (pendingReadDone.set (some result)))
  for _ in List.range 2 do
    let _ ← mustDriver "server parked-read stays parked turn"
      (ConnectionHandle.waitEstablished pair.serverConn)
  let parkedAfterStop ← liftIO pendingReadDone.get
  expectNoReadResult
    "server parked read stays parked after peer STOP_SENDING (no .stopped terminal)"
    parkedAfterStop
  let preCloseRefusal ← captureDriver (StreamHandle.write serverStream (bytesOf "x"))
  liftIO (ensureEq "server handle reports streamStopped before connection close"
    (.error (.streamStopped stopCode) : Except DriverError Unit) preCloseRefusal)
  let closeReason := bytesOf "bye"
  let closeRes ← captureDriver
    (ConnectionHandle.closeApplication pair.client closeCode closeReason)
  liftIO (ensureEq "client closeApplication resolves .ok ()"
    (.ok () : Except DriverError Unit) closeRes)
  let serverWait ← captureDriver (ConnectionHandle.waitClosed pair.serverConn)
  let serverObs ← observationOf pair.serverConn
  let serverInfo := closeInfoOf .peer closeCode closeReason
  liftIO (do
    ensureEq "server waitClosed resolves .ok () on the peer close frame"
      (.ok () : Except DriverError Unit) serverWait
    ensureEq "server observation status is closed after the peer close frame"
      Quic.Connection.Engine.Status.closed serverObs.status
    ensureEq "server records the exact peer application close info"
      (some serverInfo) serverObs.closeInfo)
  let parkedRead ← awaitReadDone "server parked read on connection close" pair.serverConn
    pendingReadDone 16
  let _ ← awaitAsync pendingReadTask
  liftIO (ensureEq
    "server parked read resolves connectionClosed rather than a STOP_SENDING terminal"
    (.error (.engine .connectionClosed) : Except DriverError ReadResult) parkedRead)
  let serverClosed ← liftIO (StreamHandle.closed serverStream)
  liftIO (ensure "server stream handle reports closed == true after connection close"
    serverClosed)
  assertConnectionClosedOps "server stopped stream after connection close" serverStream stopCode
  let waitClientTask ← spawnAsync (captureDriver (ConnectionHandle.waitClosed pair.client))
  let mut closed := false
  let mut rounds := 0
  while !closed && rounds < 64 do
    let _ ← captureDriver (ConnectionHandle.waitEstablished pair.client)
    let observed ← observationOf pair.client
    if observed.status == .closed then
      closed := true
    else
      let _ ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
      rounds := rounds + 1
  liftIO (ensure "client reaches the closed state at its closing drain deadline" closed)
  let clientWait ← awaitAsync waitClientTask
  let clientObs ← observationOf pair.client
  let localInfo := closeInfoOf .local closeCode closeReason
  liftIO (do
    ensureEq "client waitClosed resolves .ok () at the closing drain deadline"
      (.ok () : Except DriverError Unit) clientWait
    ensureEq "client observation status is closed"
      Quic.Connection.Engine.Status.closed clientObs.status
    ensureEq "client keeps its local application close info" (some localInfo)
      clientObs.closeInfo)
  teardown "connection close precedence" hc pair

def group : CheckGroup :=
  { name := "contract/drv-reset1"
    cases := []
    ioCases :=
      [ checkIO "DRV6 accepted reset discards the buffered tail, resolves peer reads to reset, and keeps the connection usable"
          (runScenario "DRV6 reset lifecycle" resetLifecycleProgram),
        checkIO "DRV6 symmetric server reset delivers reset reads and streamReset refusals to the client"
          (runScenario "DRV6 server reset" serverResetProgram),
        checkIO "DRV6 local stopSending keeps parked peer reads parked (no .stopped terminal) and refuses peer send-side operations"
          (runScenario "DRV6 stopSending lifecycle" stopSendingLifecycleProgram),
        checkIO "DRV6 symmetric server stopSending keeps client reads parked (no .stopped terminal) and refuses client send-side operations"
          (runScenario "DRV6 server stopSending" serverStopSendingProgram),
        checkIO "DRV6 refused stopSending on a unidirectional stream retains the send buffer and delivers it with FIN"
          (runScenario "DRV6 uni stopSending buffer" stopSendingUniBufferProgram),
        checkIO "DRV6 unrepresentable error codes refuse codec overflow and retain buffered payloads"
          (runScenario "DRV6 invalid code" invalidCodeProgram),
        checkIO "DRV6 handle accepted after peer reset carries the stored terminal reset result"
          (runScenario "DRV6 late handle" lateHandleProgram),
        checkIO "DRV6 local handle close takes precedence over peer reset"
          (runScenario "DRV6 handle close precedence" handleClosePrecedenceProgram),
        checkIO "DRV6 connection close resolves a peer-stopped stream's parked read with connectionClosed after send-side refusals"
          (runScenario "DRV6 connection close precedence" connectionClosePrecedenceProgram) ] }

end ResetStop
end Contracts
end QuicDriverCheck
