import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# DRV7 — server isolation on a refused new connection

A consumer establishes a real loopback connection over TLS 1.3 and performs an exact stream
exchange on it. A second real client whose ALPN list does not overlap the server's is started
against the same server, followed by a third real client with the matching ALPN. The server
must refuse only the mismatched client and keep accepting: the matching client establishes a
server connection, the existing connection remains established and exchanges another exact
stream payload, and teardown leaves no harness timers.
-/

namespace QuicDriverCheck
namespace Contracts
namespace ServerIsolation

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def idleMs : Nat := 2000

private def mismatchedAlpn : Quic.Bytes := [0x68, 0x32]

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

private def assertAfterFin (label : String) (handle : StreamHandle) : IOAsync Unit := do
  let result ← mustDriver s!"{label} read after FIN" (StreamHandle.read handle 4)
  liftIO (ensureEq s!"{label}: read after delivered FIN returns .data [] false"
    (ReadResult.data ([] : Quic.Bytes) false) result)

/-- Open a client-initiated bidirectional stream on `client`, send an exact payload with FIN,
accept the stream on `serverConn`, assert the stream identity relation, and read the exact
payload and FIN once. -/
private def exchangeClientBidi (label : String) (client serverConn : ConnectionHandle)
    (payloadText : String) : IOAsync Quic.StreamId := do
  let stream ← mustDriver s!"{label} client open bidi stream"
    (ConnectionHandle.openStream client .bidi)
  let streamId := StreamHandle.streamId stream
  liftIO (do
    ensureEq s!"{label}: opened stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind stream)
    ensureEq s!"{label}: opened streamId class bits are client-bidi"
      (Quic.StreamId.classBits .client .bidi) (streamId.value % 4)
    ensureEq s!"{label}: opened streamId initiator is client" Quic.Endpoint.client
      (Quic.StreamId.initiator streamId)
    ensureEq s!"{label}: opened streamId kind is bidi" Quic.StreamType.bidi
      (Quic.StreamId.kind streamId))
  let payload := bytesOf payloadText
  let _ ← mustDriver s!"{label} client buffer payload" (StreamHandle.write stream payload)
  let _ ← mustDriver s!"{label} client flush payload" (StreamHandle.flush stream)
  let _ ← mustDriver s!"{label} client finish stream" (StreamHandle.finish stream)
  let serverStream ← mustDriver s!"{label} server accept stream"
    (ConnectionHandle.acceptStream serverConn)
  liftIO (do
    ensureEq s!"{label}: accepted streamId equals opener streamId" streamId
      (StreamHandle.streamId serverStream)
    ensureEq s!"{label}: accepted stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind serverStream))
  let chunks ← readChunksUntilFin s!"{label} server read" serverStream 4
  liftIO (validateChunks s!"{label} server read" payload chunks)
  assertAfterFin s!"{label} server read" serverStream
  pure streamId

private def assertStatusEstablished (label : String) (handle : ConnectionHandle) :
    IOAsync Unit := do
  let observed ← observationOf handle
  liftIO (do
    ensureEq s!"{label}: observation status is established"
      Quic.Connection.Engine.Status.established observed.status
    ensureEq s!"{label}: observation closeInfo is none"
      (none : Option Quic.Connection.Engine.CloseInfo) observed.closeInfo)

private def isolationProgram : IOAsync Unit := do
  liftIO (ensure "the mismatched ALPN differs from the server ALPN"
    (mismatchedAlpn != alpnProtocol))
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  assertStatusEstablished "connection A client before" pair.client
  assertStatusEstablished "connection A server before" pair.serverConn
  let beforeId ← exchangeClientBidi "before" pair.client pair.serverConn "before"
  assertStatusEstablished "connection A client after before exchange" pair.client
  assertStatusEstablished "connection A server after before exchange" pair.serverConn
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let refusedConfig := clientConfigWithAlpn clock files pair.serverAddr idleMs [mismatchedAlpn]
  let bStart ← captureDriver (Client.start refusedConfig)
  let clientB ← match bStart with
    | .ok handle => pure handle
    | .error error =>
        liftIO (throw (IO.userError
          s!"mismatched-ALPN client start: expected .ok, observed .error {reprStr error}"))
  let matchingConfig := clientConfigWithAlpn clock files pair.serverAddr idleMs [alpnProtocol]
  let cStart ← captureDriver (Client.start matchingConfig)
  let clientC ← match cStart with
    | .ok handle => pure handle
    | .error error =>
        liftIO (throw (IO.userError
          s!"matching-ALPN client start after refused client: expected .ok, observed .error {reprStr error}"))
  let acceptResult ← captureDriver (ServerHandle.acceptConnection pair.server)
  let serverConnC ← match acceptResult with
    | .ok connection => pure connection
    | .error error =>
        liftIO (throw (IO.userError
          s!"server acceptConnection after a refused mismatched-ALPN new connection: expected .ok, observed .error {reprStr error}"))
  let _ ← mustDriver "client C waitEstablished" (ConnectionHandle.waitEstablished clientC)
  let _ ← mustDriver "server connection C waitEstablished"
    (ConnectionHandle.waitEstablished serverConnC)
  assertStatusEstablished "connection A client after isolation" pair.client
  assertStatusEstablished "connection A server after isolation" pair.serverConn
  assertStatusEstablished "connection C client after establishment" clientC
  assertStatusEstablished "connection C server after establishment" serverConnC
  let afterId ← exchangeClientBidi "after" pair.client pair.serverConn "after"
  liftIO (ensureEq "the after stream has the next client bidi index after the before stream"
    (beforeId.value / 4 + 1) (afterId.value / 4))
  assertStatusEstablished "connection A client after after exchange" pair.client
  assertStatusEstablished "connection A server after after exchange" pair.serverConn
  assertStatusEstablished "connection C client after after exchange" clientC
  assertStatusEstablished "connection C server after after exchange" serverConnC
  let aServerShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let aClientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let cServerShutdown ← captureDriver (ConnectionHandle.shutdown serverConnC)
  let cClientShutdown ← captureDriver (ConnectionHandle.shutdown clientC)
  let bShutdown ← captureDriver (ConnectionHandle.shutdown clientB)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "connection A server shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) aServerShutdown
    ensureEq "connection A client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) aClientShutdown
    ensureEq "connection C server shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) cServerShutdown
    ensureEq "connection C client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) cClientShutdown
    ensureEq "refused client B shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) bShutdown
    ensureEq "server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "no harness timers remain after isolation teardown" (0 : Nat) pending)

def group : CheckGroup :=
  { name := "contract/drv-isolate1"
    cases := []
    ioCases :=
      [ checkIO "DRV7 server stays available and existing connection remains usable after a refused mismatched-ALPN new connection"
          (runScenario "DRV7 server isolation" isolationProgram) ] }

end ServerIsolation
end Contracts
end QuicDriverCheck
