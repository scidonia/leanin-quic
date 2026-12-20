import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# DRV4 — concurrent bidirectional and unidirectional streams

A consumer establishes real loopback connections over TLS 1.3 and exchanges payloads on
concurrent client- and server-initiated bidirectional and unidirectional streams: local write
buffering, explicit flush, bounded reads with exact ordered payloads and a single FIN, stream
isolation, local handle close, and connection-close propagation to parked stream reads and
handles.
-/

namespace QuicDriverCheck
namespace Contracts
namespace Streams

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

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

private partial def readBothInterleaved (labelA : String) (handleA : StreamHandle)
    (labelB : String) (handleB : StreamHandle) (maxBytes : Nat) :
    IOAsync (List (Quic.Bytes × Bool) × List (Quic.Bytes × Bool)) := do
  let mut chunksA : List (Quic.Bytes × Bool) := []
  let mut chunksB : List (Quic.Bytes × Bool) := []
  let mut finA := false
  let mut finB := false
  let mut remaining := 128
  while (!finA || !finB) && remaining > 0 do
    if !finA then
      let chunkA ← readDataChunk labelA handleA maxBytes
      chunksA := chunksA ++ [chunkA]
      finA := chunkA.2
    if !finB then
      let chunkB ← readDataChunk labelB handleB maxBytes
      chunksB := chunksB ++ [chunkB]
      finB := chunkB.2
    remaining := remaining - 1
  liftIO (do
    ensure s!"{labelA}: FIN observed within bounded reads" finA
    ensure s!"{labelB}: FIN observed within bounded reads" finB)
  pure (chunksA, chunksB)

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

private def exchangeProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files 2000
  settleEstablished pair.client pair.serverConn
  let clientBidi ← mustDriver "client open bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let clientUni ← mustDriver "client open uni stream"
    (ConnectionHandle.openStream pair.client .uni)
  let serverBidi ← mustDriver "server open bidi stream"
    (ConnectionHandle.openStream pair.serverConn .bidi)
  let serverUni ← mustDriver "server open uni stream"
    (ConnectionHandle.openStream pair.serverConn .uni)
  let clientBidiId := StreamHandle.streamId clientBidi
  let clientUniId := StreamHandle.streamId clientUni
  let serverBidiId := StreamHandle.streamId serverBidi
  let serverUniId := StreamHandle.streamId serverUni
  liftIO (do
    ensureEq "client bidirectional handle kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind clientBidi)
    ensureEq "client bidirectional streamId class bits are client-bidi"
      (Quic.StreamId.classBits .client .bidi) (clientBidiId.value % 4)
    ensureEq "client bidirectional streamId initiator is client" Quic.Endpoint.client
      (Quic.StreamId.initiator clientBidiId)
    ensureEq "client bidirectional streamId kind is bidi" Quic.StreamType.bidi
      (Quic.StreamId.kind clientBidiId)
    ensureEq "client unidirectional handle kind is uni" Quic.StreamType.uni
      (StreamHandle.kind clientUni)
    ensureEq "client unidirectional streamId class bits are client-uni"
      (Quic.StreamId.classBits .client .uni) (clientUniId.value % 4)
    ensureEq "client unidirectional streamId initiator is client" Quic.Endpoint.client
      (Quic.StreamId.initiator clientUniId)
    ensureEq "client unidirectional streamId kind is uni" Quic.StreamType.uni
      (Quic.StreamId.kind clientUniId)
    ensureEq "server bidirectional handle kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind serverBidi)
    ensureEq "server bidirectional streamId class bits are server-bidi"
      (Quic.StreamId.classBits .server .bidi) (serverBidiId.value % 4)
    ensureEq "server bidirectional streamId initiator is server" Quic.Endpoint.server
      (Quic.StreamId.initiator serverBidiId)
    ensureEq "server bidirectional streamId kind is bidi" Quic.StreamType.bidi
      (Quic.StreamId.kind serverBidiId)
    ensureEq "server unidirectional handle kind is uni" Quic.StreamType.uni
      (StreamHandle.kind serverUni)
    ensureEq "server unidirectional streamId class bits are server-uni"
      (Quic.StreamId.classBits .server .uni) (serverUniId.value % 4)
    ensureEq "server unidirectional streamId initiator is server" Quic.Endpoint.server
      (Quic.StreamId.initiator serverUniId)
    ensureEq "server unidirectional streamId kind is uni" Quic.StreamType.uni
      (Quic.StreamId.kind serverUniId)
    ensure "the four opened stream identifiers are distinct"
      (clientBidiId != clientUniId && clientBidiId != serverBidiId
        && clientBidiId != serverUniId && clientUniId != serverBidiId
        && clientUniId != serverUniId && serverBidiId != serverUniId))
  let clientBidiText := "abcdefghij"
  let serverBidiText := "SRV-BIDI"
  let clientUniText := "uni-client"
  let serverUniText := "uni-server"
  let clientBidiPayload := bytesOf clientBidiText
  let serverBidiPayload := bytesOf serverBidiText
  let clientUniPayload := bytesOf clientUniText
  let serverUniPayload := bytesOf serverUniText
  let beforeWrite ← observationOf pair.client
  let _ ← mustDriver "client buffer bidi payload"
    (StreamHandle.write clientBidi clientBidiPayload)
  let _ ← mustDriver "buffering turn 1" (ConnectionHandle.waitEstablished pair.client)
  let afterWrite1 ← observationOf pair.client
  let _ ← mustDriver "buffering turn 2" (ConnectionHandle.waitEstablished pair.client)
  let afterWrite2 ← observationOf pair.client
  liftIO (do
    ensureEq "a buffered write leaves the connection status established"
      Quic.Connection.Engine.Status.established afterWrite1.status
    ensureEq "a buffered write sends no datagram" beforeWrite.datagramsSent
      afterWrite1.datagramsSent
    ensureEq "a buffered write sends no bytes" beforeWrite.bytesSent afterWrite1.bytesSent
    ensureEq "the buffered write leaves the observation unchanged across command turns"
      afterWrite1 afterWrite2)
  let _ ← mustDriver "client flush bidi payload" (StreamHandle.flush clientBidi)
  let serverAcceptedBidi ← mustDriver "server accept client bidi stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  let serverAcceptedBidiId := StreamHandle.streamId serverAcceptedBidi
  liftIO (do
    ensureEq "server-accepted client bidi streamId equals the opener streamId"
      clientBidiId serverAcceptedBidiId
    ensureEq "server-accepted client bidi stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind serverAcceptedBidi))
  let _ ← mustDriver "client finish bidi stream" (StreamHandle.finish clientBidi)
  let _ ← mustDriver "server buffer bidi payload"
    (StreamHandle.write serverBidi serverBidiPayload)
  let _ ← mustDriver "server flush bidi payload" (StreamHandle.flush serverBidi)
  let clientAcceptedBidi ← mustDriver "client accept server bidi stream"
    (ConnectionHandle.acceptStream pair.client)
  let clientAcceptedBidiId := StreamHandle.streamId clientAcceptedBidi
  liftIO (do
    ensure "client-accepted server bidi streamId is distinct from the client bidi streamId"
      (clientAcceptedBidiId != clientBidiId)
    ensureEq "client-accepted server bidi streamId equals the opener streamId"
      serverBidiId clientAcceptedBidiId
    ensureEq "client-accepted server bidi stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind clientAcceptedBidi))
  let _ ← mustDriver "server finish bidi stream" (StreamHandle.finish serverBidi)
  let (serverBidiChunks, clientBidiChunks) ←
    readBothInterleaved "server read client bidi" serverAcceptedBidi
      "client read server bidi" clientAcceptedBidi 4
  liftIO (do
    validateChunks "server read client bidi" clientBidiPayload serverBidiChunks
    validateChunks "client read server bidi" serverBidiPayload clientBidiChunks)
  assertAfterFin "server read client bidi" serverAcceptedBidi
  assertAfterFin "client read server bidi" clientAcceptedBidi

  let _ ← mustDriver "client buffer uni payload"
    (StreamHandle.write clientUni clientUniPayload)
  let _ ← mustDriver "client flush uni payload" (StreamHandle.flush clientUni)
  let serverAcceptedUni ← mustDriver "server accept client uni stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  let serverAcceptedUniId := StreamHandle.streamId serverAcceptedUni
  liftIO (do
    ensureEq "server-accepted client uni streamId equals the opener streamId"
      clientUniId serverAcceptedUniId
    ensureEq "server-accepted client uni stream kind is uni" Quic.StreamType.uni
      (StreamHandle.kind serverAcceptedUni))
  let _ ← mustDriver "client finish uni stream" (StreamHandle.finish clientUni)
  let serverUniChunks ← readChunksUntilFin "server read client uni" serverAcceptedUni 4
  liftIO (validateChunks "server read client uni" clientUniPayload serverUniChunks)
  assertAfterFin "server read client uni" serverAcceptedUni

  let _ ← mustDriver "server buffer uni payload"
    (StreamHandle.write serverUni serverUniPayload)
  let _ ← mustDriver "server flush uni payload" (StreamHandle.flush serverUni)
  let clientAcceptedUni ← mustDriver "client accept server uni stream"
    (ConnectionHandle.acceptStream pair.client)
  let clientAcceptedUniId := StreamHandle.streamId clientAcceptedUni
  liftIO (do
    ensureEq "client-accepted server uni streamId equals the opener streamId"
      serverUniId clientAcceptedUniId
    ensureEq "client-accepted server uni stream kind is uni" Quic.StreamType.uni
      (StreamHandle.kind clientAcceptedUni))
  let _ ← mustDriver "server finish uni stream" (StreamHandle.finish serverUni)
  let clientUniChunks ← readChunksUntilFin "client read server uni" clientAcceptedUni 4
  liftIO (validateChunks "client read server uni" serverUniPayload clientUniChunks)
  assertAfterFin "client read server uni" clientAcceptedUni

  let clientClose ← mustDriver "client open close-test bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let clientSibling ← mustDriver "client open sibling bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let clientCloseId := StreamHandle.streamId clientClose
  let clientSiblingId := StreamHandle.streamId clientSibling
  liftIO (do
    ensureEq "second client bidi stream has the next index after the first"
      (clientBidiId.value / 4 + 1) (clientCloseId.value / 4)
    ensureEq "third client bidi stream has the next index after the second"
      (clientCloseId.value / 4 + 1) (clientSiblingId.value / 4)
    ensure "close-test and sibling stream identifiers are distinct"
      (clientCloseId != clientSiblingId)
    ensureEq "close-test stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind clientClose)
    ensureEq "sibling stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind clientSibling))
  let closeClosedBefore ← liftIO (StreamHandle.closed clientClose)
  liftIO (ensure "a live stream handle reports closed == false" (!closeClosedBefore))
  let closeText := "ghost"
  let siblingText := "sib"
  let closePayload := bytesOf closeText
  let siblingPayload := bytesOf siblingText
  let _ ← mustDriver "client buffer close-test payload"
    (StreamHandle.write clientClose closePayload)
  let _ ← mustDriver "client flush close-test payload" (StreamHandle.flush clientClose)
  let serverAcceptedClose ← mustDriver "server accept close-test stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  let serverAcceptedCloseId := StreamHandle.streamId serverAcceptedClose
  liftIO (do
    ensureEq "server-accepted close-test streamId equals the opener streamId"
      clientCloseId serverAcceptedCloseId
    ensureEq "server-accepted close-test stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind serverAcceptedClose))
  let _ ← mustDriver "client finish close-test stream" (StreamHandle.finish clientClose)
  let beforeClose ← observationOf pair.client
  let closeRes ← captureDriver (StreamHandle.close clientClose)
  let closeClosedAfter ← liftIO (StreamHandle.closed clientClose)
  let writeRefused ← captureDriver (StreamHandle.write clientClose (bytesOf "x"))
  let flushRefused ← captureDriver (StreamHandle.flush clientClose)
  let finishRefused ← captureDriver (StreamHandle.finish clientClose)
  let readRefused ← captureDriver (StreamHandle.read clientClose 4)
  let closeAgain ← captureDriver (StreamHandle.close clientClose)
  let _ ← mustDriver "post-close turn" (ConnectionHandle.waitEstablished pair.client)
  let afterClose ← observationOf pair.client
  liftIO (do
    ensureEq "local stream close resolves .ok ()" (.ok () : Except DriverError Unit) closeRes
    ensure "stream closed reports true after local close" closeClosedAfter
    ensureEq "write on a locally closed stream refuses handleClosed"
      (.error .handleClosed : Except DriverError Unit) writeRefused
    ensureEq "flush on a locally closed stream refuses handleClosed"
      (.error .handleClosed : Except DriverError Unit) flushRefused
    ensureEq "finish on a locally closed stream refuses handleClosed"
      (.error .handleClosed : Except DriverError Unit) finishRefused
    ensureEq "read on a locally closed stream refuses handleClosed"
      (.error .handleClosed : Except DriverError ReadResult) readRefused
    ensureEq "second local stream close resolves .ok ()"
      (.ok () : Except DriverError Unit) closeAgain
    ensureEq "local close sends no additional datagram" beforeClose.datagramsSent
      afterClose.datagramsSent
    ensureEq "local close sends no additional bytes" beforeClose.bytesSent
      afterClose.bytesSent
    ensureEq "local close leaves the connection established"
      Quic.Connection.Engine.Status.established afterClose.status)
  let _ ← mustDriver "client buffer sibling payload"
    (StreamHandle.write clientSibling siblingPayload)
  let _ ← mustDriver "client flush sibling payload" (StreamHandle.flush clientSibling)
  let _ ← mustDriver "client finish sibling stream" (StreamHandle.finish clientSibling)
  let serverAcceptedSibling ← mustDriver "server accept sibling stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  let serverAcceptedSiblingId := StreamHandle.streamId serverAcceptedSibling
  liftIO (do
    ensureEq "server-accepted sibling streamId equals the opener streamId"
      clientSiblingId serverAcceptedSiblingId
    ensureEq "server-accepted sibling stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind serverAcceptedSibling))
  let serverCloseChunks ← readChunksUntilFin "server read close-test stream"
    serverAcceptedClose 2
  liftIO (validateChunks "server read close-test stream" closePayload serverCloseChunks)
  assertAfterFin "server read close-test stream" serverAcceptedClose
  let serverSiblingChunks ← readChunksUntilFin "server read sibling stream"
    serverAcceptedSibling 2
  liftIO (validateChunks "server read sibling stream" siblingPayload serverSiblingChunks)
  assertAfterFin "server read sibling stream" serverAcceptedSibling
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "exchange server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "exchange client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq "exchange server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "no harness timers remain after exchange teardown" (0 : Nat) pending)

private def connectionCloseProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files 2000
  settleEstablished pair.client pair.serverConn
  let clientStream ← mustDriver "client open bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let payload := bytesOf "ping!"
  let _ ← mustDriver "client buffer payload" (StreamHandle.write clientStream payload)
  let _ ← mustDriver "client flush payload" (StreamHandle.flush clientStream)
  let serverStream ← mustDriver "server accept client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (do
    ensureEq "accepted streamId equals the opener streamId"
      (StreamHandle.streamId clientStream) (StreamHandle.streamId serverStream)
    ensureEq "accepted stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind serverStream))
  let prefixRead ← mustDriver "server read initial payload"
    (StreamHandle.read serverStream 5)
  liftIO (ensureEq "server reads the initial flushed payload without FIN"
    (ReadResult.data payload false) prefixRead)
  let pendingReadTask ← spawnAsync (captureDriver (StreamHandle.read serverStream 4))
  let _ ← mustDriver "server parked-read turn 1" (ConnectionHandle.waitEstablished pair.serverConn)
  let _ ← mustDriver "server parked-read turn 2" (ConnectionHandle.waitEstablished pair.serverConn)
  let _ ← mustDriver "server parked-read turn 3" (ConnectionHandle.waitEstablished pair.serverConn)
  let _ ← mustDriver "server parked-read turn 4" (ConnectionHandle.waitEstablished pair.serverConn)
  let code := 0x23
  let reason := bytesOf "going"
  let closeRes ← captureDriver (ConnectionHandle.closeApplication pair.client code reason)
  liftIO (ensureEq "client closeApplication resolves .ok ()"
    (.ok () : Except DriverError Unit) closeRes)
  let serverWait ← captureDriver (ConnectionHandle.waitClosed pair.serverConn)
  let serverObs ← observationOf pair.serverConn
  let serverInfo := closeInfoOf .peer code reason
  liftIO (do
    ensureEq "server waitClosed resolves .ok () on the peer close frame"
      (.ok () : Except DriverError Unit) serverWait
    ensureEq "server observation status is closed after the peer close frame"
      Quic.Connection.Engine.Status.closed serverObs.status
    ensureEq "server records the exact peer application close info"
      (some serverInfo) serverObs.closeInfo)
  let pendingRead ← awaitAsync pendingReadTask
  liftIO (ensureEq "parked server read fails with the typed connectionClosed refusal"
    (.error (.engine .connectionClosed) : Except DriverError ReadResult) pendingRead)
  let serverStreamClosed ← liftIO (StreamHandle.closed serverStream)
  let serverWrite ← captureDriver (StreamHandle.write serverStream (bytesOf "x"))
  let serverFlush ← captureDriver (StreamHandle.flush serverStream)
  let serverFinish ← captureDriver (StreamHandle.finish serverStream)
  let serverRead ← captureDriver (StreamHandle.read serverStream 4)
  liftIO (do
    ensure "server stream handle reports closed after connection close" serverStreamClosed
    ensureEq "server stream write refuses with connectionClosed"
      (.error (.engine .connectionClosed) : Except DriverError Unit) serverWrite
    ensureEq "server stream flush refuses with connectionClosed"
      (.error (.engine .connectionClosed) : Except DriverError Unit) serverFlush
    ensureEq "server stream finish refuses with connectionClosed"
      (.error (.engine .connectionClosed) : Except DriverError Unit) serverFinish
    ensureEq "server stream read refuses with connectionClosed"
      (.error (.engine .connectionClosed) : Except DriverError ReadResult) serverRead)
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
  let localInfo := closeInfoOf .local code reason
  liftIO (do
    ensureEq "client waitClosed resolves .ok () at the closing drain deadline"
      (.ok () : Except DriverError Unit) clientWait
    ensureEq "client observation status is closed"
      Quic.Connection.Engine.Status.closed clientObs.status
    ensureEq "client keeps its local application close info" (some localInfo)
      clientObs.closeInfo)
  let clientStreamClosed ← liftIO (StreamHandle.closed clientStream)
  let clientWrite ← captureDriver (StreamHandle.write clientStream (bytesOf "x"))
  let clientFlush ← captureDriver (StreamHandle.flush clientStream)
  let clientFinish ← captureDriver (StreamHandle.finish clientStream)
  let clientRead ← captureDriver (StreamHandle.read clientStream 4)
  liftIO (do
    ensure "client stream handle reports closed after connection close"
      clientStreamClosed
    ensureEq "client stream write refuses with connectionClosed"
      (.error (.engine .connectionClosed) : Except DriverError Unit) clientWrite
    ensureEq "client stream flush refuses with connectionClosed"
      (.error (.engine .connectionClosed) : Except DriverError Unit) clientFlush
    ensureEq "client stream finish refuses with connectionClosed"
      (.error (.engine .connectionClosed) : Except DriverError Unit) clientFinish
    ensureEq "client stream read refuses with connectionClosed"
      (.error (.engine .connectionClosed) : Except DriverError ReadResult) clientRead)
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "close-propagation server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "close-propagation client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq "close-propagation server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "no harness timers remain after close-propagation teardown"
      (0 : Nat) pending)

def group : CheckGroup :=
  { name := "contract/drv-streams1"
    cases := []
    ioCases :=
      [ checkIO "DRV4 concurrent bidirectional and unidirectional streams exchange, isolate, buffer, bound reads, and close locally"
          (runScenario "DRV4 exchange" exchangeProgram),
        checkIO "DRV4 connection close propagates to parked reads and stream handles"
          (runScenario "DRV4 connection close" connectionCloseProgram) ] }

end Streams
end Contracts
end QuicDriverCheck
