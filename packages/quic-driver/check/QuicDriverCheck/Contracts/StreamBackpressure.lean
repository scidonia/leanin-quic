import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# ST8 — bounded per-stream send buffer backpressure and typed oversized-write refusal

A consumer establishes real loopback connection pairs over TLS 1.3 whose client and server
configurations bound each stream's local send buffer. Writes within the bound succeed and
appends fill the bound, a write larger than the configured bound is refused with typed
`DriverError.sendBufferLimitExceeded` without mutating the buffer, excess buffered writers park
until a flush acceptance or local handle release wakes them, and the default 16384-byte bound
applies when the configuration does not override it.
-/

namespace QuicDriverCheck
namespace Contracts
namespace StreamBackpressure

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def idleMs : Nat := 2000
private def smallBound : Nat := 8
private def defaultBound : Nat := 16384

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

private def expectOkUnit (label : String)
    (action : LeanIn.Task.EAsync DriverError Unit) : IOAsync Unit := do
  let result ← captureDriver action
  liftIO (ensureEq label (.ok () : Except DriverError Unit) result)

private def expectErrorUnit (label : String) (expected : DriverError)
    (action : LeanIn.Task.EAsync DriverError Unit) : IOAsync Unit := do
  let result ← captureDriver action
  liftIO (ensureEq label (.error expected : Except DriverError Unit) result)

private partial def acceptStreamById (label : String) (conn : ConnectionHandle)
    (expected : Quic.StreamId) (fuel : Nat := 8) : IOAsync StreamHandle := do
  if fuel == 0 then
    throw (.userError s!"{label}: stream {repr expected.value} not accepted within bound")
  let handle ← mustDriver s!"{label} acceptStream" (ConnectionHandle.acceptStream conn)
  if StreamHandle.streamId handle == expected then
    pure handle
  else
    acceptStreamById label conn expected (fuel - 1)

private def establishBoundPair (hc : LeanIn.Runtime.HarnessClock)
    (files : CredentialFiles) (bound : Nat) : IOAsync Pair := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "ST8 Server.start"
    (Server.start
      { serverConfig clock files idleMs with maxSendBufferBytes := bound })
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config :=
    { clientConfig clock files serverAddr idleMs with maxSendBufferBytes := bound }
  liftIO (ensure "ST8 client configured remoteAddr is the server's bound address"
    (decide (config.remoteAddr = serverAddr)))
  let client ← mustDriver "ST8 Client.start" (Client.start config)
  let clientAddr ← liftIO (ConnectionHandle.localAddr client)
  let serverConn ← mustDriver "ST8 ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "ST8 client waitEstablished" (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "ST8 server connection waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  pure { server := server, client := client, serverConn := serverConn,
         serverAddr := serverAddr, clientAddr := clientAddr }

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

private def boundBackpressureProgram : IOAsync Unit := do
  let files ← liftIO readCredentials
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let pair ← establishBoundPair hc files smallBound
  settleEstablished pair.client pair.serverConn

  -- (1) Oversized configured-bound write on a client stream.
  let s1 ← mustDriver "ST8 (1) open client bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let sixText := "abcdef"
  let nine := bytesOf "123456789"
  let expectedEight := bytesOf "abcdefgh"
  liftIO (do
    ensureEq "ST8 (1) six-byte write equals half the configured bound" (6 : Nat) (bytesOf sixText).length
    ensure "ST8 (1) nine-byte write exceeds the configured bound 8"
      (nine.length > smallBound)
    ensureEq "ST8 (1) expected retained prefix plus append is eight bytes"
      smallBound expectedEight.length)
  expectOkUnit "ST8 (1) six-byte write succeeds within the configured bound"
    (StreamHandle.write s1 (bytesOf sixText))
  let oversized ← captureDriver (StreamHandle.write s1 nine)
  liftIO (ensureEq
    "ST8 (1) 9-byte write larger than the configured bound 8 refuses .error .sendBufferLimitExceeded"
    (.error .sendBufferLimitExceeded : Except DriverError Unit) oversized)
  expectOkUnit "ST8 (1) two-byte append beyond the refused write succeeds within the bound"
    (StreamHandle.write s1 (bytesOf "gh"))
  expectOkUnit "ST8 (1) flush after refused write succeeds"
    (StreamHandle.flush s1)
  expectOkUnit "ST8 (1) finish after refused write succeeds"
    (StreamHandle.finish s1)
  let serverS1 ← mustDriver "ST8 (1) server accepts client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "ST8 (1) accepted streamId equals the opener streamId"
    (StreamHandle.streamId s1) (StreamHandle.streamId serverS1))
  let chunks1 ← readChunksUntilFin "ST8 (1) server read retained bytes" serverS1 64
  liftIO (validateChunks "ST8 (1) server read retained bytes" expectedEight chunks1)

  -- (2) Parked writer woken by local handle release.
  let s2 ← mustDriver "ST8 (2) open client bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let eightBytes := bytesOf "abcdefgh"
  liftIO (ensureEq "ST8 (2) buffer-filling write equals the configured bound"
    smallBound eightBytes.length)
  expectOkUnit "ST8 (2) eight-byte write fills the bound"
    (StreamHandle.write s2 eightBytes)
  let parkedReleaseTask ← spawnAsync
    (captureDriver (StreamHandle.write s2 (bytesOf "X")))
  let _ ← mustDriver "ST8 (2) parked-write turn 1" (ConnectionHandle.waitEstablished pair.client)
  let _ ← mustDriver "ST8 (2) parked-write turn 2" (ConnectionHandle.waitEstablished pair.client)
  let beforeRelease ← observationOf pair.client
  let closeRes ← captureDriver (StreamHandle.close s2)
  let releasedClosed ← liftIO (StreamHandle.closed s2)
  let parkedRelease ← awaitAsync parkedReleaseTask
  let _ ← mustDriver "ST8 (2) post-release turn" (ConnectionHandle.waitEstablished pair.client)
  let afterRelease ← observationOf pair.client
  liftIO (do
    ensureEq "ST8 (2) local stream close resolves .ok ()"
      (.ok () : Except DriverError Unit) closeRes
    ensure "ST8 (2) released stream handle reports closed == true" releasedClosed
    ensureEq "ST8 (2) parked write resolves .error .handleClosed after local release"
      (.error .handleClosed : Except DriverError Unit) parkedRelease
    ensureEq "ST8 (2) local release sends no additional datagram"
      beforeRelease.datagramsSent afterRelease.datagramsSent
    ensureEq "ST8 (2) local release and woken writer send no bytes"
      beforeRelease.bytesSent afterRelease.bytesSent)

  -- (3) Oversized write on a server stream.
  let s3 ← mustDriver "ST8 (3) server opens bidi stream"
    (ConnectionHandle.openStream pair.serverConn .bidi)
  expectErrorUnit
    "ST8 (3) server 9-byte write larger than bound refuses .error .sendBufferLimitExceeded"
    .sendBufferLimitExceeded (StreamHandle.write s3 nine)
  let twoPayload := bytesOf "ok"
  expectOkUnit "ST8 (3) server two-byte write succeeds within the bound"
    (StreamHandle.write s3 twoPayload)
  expectOkUnit "ST8 (3) server flush succeeds" (StreamHandle.flush s3)
  expectOkUnit "ST8 (3) server finish succeeds" (StreamHandle.finish s3)
  let clientS3 ← mustDriver "ST8 (3) client accepts server stream"
    (ConnectionHandle.acceptStream pair.client)
  liftIO (ensureEq "ST8 (3) client accepted streamId equals server opener streamId"
    (StreamHandle.streamId s3) (StreamHandle.streamId clientS3))
  let chunks3 ← readChunksUntilFin "ST8 (3) client read server payload" clientS3 64
  liftIO (validateChunks "ST8 (3) client read server payload" twoPayload chunks3)

  -- (4) Parked writer woken by flush acceptance.
  let s4 ← mustDriver "ST8 (4) open client bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let fourPayload := bytesOf "abcd"
  let fivePayload := bytesOf "efghi"
  let ninePayload := bytesOf "abcdefghi"
  liftIO (do
    ensureEq "ST8 (4) first write length plus parked write length equals nine"
      (9 : Nat) (fourPayload.length + fivePayload.length)
    ensure "ST8 (4) first write fits the bound while the appended write does not"
      (fourPayload.length ≤ smallBound && fourPayload.length + fivePayload.length > smallBound)
    ensure "ST8 (4) parked write alone fits the configured bound"
      (fivePayload.length ≤ smallBound))
  expectOkUnit "ST8 (4) four-byte write succeeds within the bound"
    (StreamHandle.write s4 fourPayload)
  let parkedFlushTask ← spawnAsync
    (captureDriver (StreamHandle.write s4 fivePayload))
  let _ ← mustDriver "ST8 (4) parked-write turn 1" (ConnectionHandle.waitEstablished pair.client)
  let _ ← mustDriver "ST8 (4) parked-write turn 2" (ConnectionHandle.waitEstablished pair.client)
  expectOkUnit "ST8 (4) flush releases the parked writer" (StreamHandle.flush s4)
  let parkedFlush ← awaitAsync parkedFlushTask
  liftIO (ensureEq "ST8 (4) parked five-byte write resolves .ok () after flush"
    (.ok () : Except DriverError Unit) parkedFlush)
  expectOkUnit "ST8 (4) second flush submits the woken bytes" (StreamHandle.flush s4)
  expectOkUnit "ST8 (4) finish submits FIN after the woken bytes" (StreamHandle.finish s4)
  let serverS4 ← acceptStreamById "ST8 (4) server accepts client stream"
    pair.serverConn (StreamHandle.streamId s4)
  liftIO (ensureEq "ST8 (4) accepted streamId equals the opener streamId"
    (StreamHandle.streamId s4) (StreamHandle.streamId serverS4))
  let chunks4 ← readChunksUntilFin "ST8 (4) server read ordered payload" serverS4 64
  liftIO (validateChunks "ST8 (4) server read ordered payload" ninePayload chunks4)
  let pairClientObs ← observationOf pair.client
  let pairServerObs ← observationOf pair.serverConn
  liftIO (do
    ensureEq "ST8 bound-pair client connection remains established until teardown"
      Quic.Connection.Engine.Status.established pairClientObs.status
    ensureEq "ST8 bound-pair server connection remains established until teardown"
      Quic.Connection.Engine.Status.established pairServerObs.status)
  teardown "ST8 bound pair" hc pair

private def defaultBoundProgram : IOAsync Unit := do
  let files ← liftIO readCredentials
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let defaultPair ← establishPair hc files idleMs
  settleEstablished defaultPair.client defaultPair.serverConn
  -- (5) Default 16384-byte bound when configuration does not override it.
  let sDefault ← mustDriver "ST8 (5) open default-pair client bidi stream"
    (ConnectionHandle.openStream defaultPair.client .bidi)
  let oversizedDefault := List.replicate (defaultBound + 1) (0x61 : UInt8)
  let oneByte := bytesOf "z"
  liftIO (do
    ensureEq "ST8 (5) oversized default probe length equals default bound plus one"
      (defaultBound + 1) oversizedDefault.length
    ensure "ST8 (5) default probe exceeds the default 16384-byte bound"
      (oversizedDefault.length > defaultBound)
    ensureEq "ST8 (5) single-byte payload length is one" (1 : Nat) oneByte.length)
  expectErrorUnit
    "ST8 (5) 16385-byte write larger than the default bound refuses .error .sendBufferLimitExceeded"
    .sendBufferLimitExceeded (StreamHandle.write sDefault oversizedDefault)
  expectOkUnit "ST8 (5) one-byte write succeeds after the refused write"
    (StreamHandle.write sDefault oneByte)
  expectOkUnit "ST8 (5) default-pair flush succeeds" (StreamHandle.flush sDefault)
  expectOkUnit "ST8 (5) default-pair finish succeeds" (StreamHandle.finish sDefault)
  let serverDefault ← mustDriver "ST8 (5) default-pair server accepts client stream"
    (ConnectionHandle.acceptStream defaultPair.serverConn)
  liftIO (ensureEq "ST8 (5) accepted streamId equals the opener streamId"
    (StreamHandle.streamId sDefault) (StreamHandle.streamId serverDefault))
  let chunksDefault ← readChunksUntilFin "ST8 (5) default-pair server read one byte"
    serverDefault 64
  liftIO (validateChunks "ST8 (5) default-pair server read one byte" oneByte chunksDefault)

  let defaultClientObs ← observationOf defaultPair.client
  let defaultServerObs ← observationOf defaultPair.serverConn
  liftIO (do
    ensureEq "ST8 default-pair client connection remains established until teardown"
      Quic.Connection.Engine.Status.established defaultClientObs.status
    ensureEq "ST8 default-pair server connection remains established until teardown"
      Quic.Connection.Engine.Status.established defaultServerObs.status)

  teardown "ST8 default pair" hc defaultPair

def group : CheckGroup :=
  { name := "contract/drv-st-backpressure1"
    cases := []
    ioCases :=
      [ checkIO "ST8 bounded send buffer refuses oversized writes and parks excess writers on flush/release"
          (runScenario "ST8 bound send backpressure" boundBackpressureProgram),
        checkIO "ST8 default 16384-byte send bound refuses an oversized write and accepts a one-byte write"
          (runScenario "ST8 default send bound" defaultBoundProgram) ] }

end StreamBackpressure
end Contracts
end QuicDriverCheck
