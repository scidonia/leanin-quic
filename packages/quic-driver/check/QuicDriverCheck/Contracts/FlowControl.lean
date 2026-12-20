import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# DRV5 — flow control and backpressure

A consumer establishes real loopback connections whose server transport parameters carry small
send limits for client-initiated bidirectional streams: a per-stream limit with larger
connection credit, and a shared connection limit across two concurrent streams. A flush past
credit returns the exact typed flow-control refusal with the local buffer retained, reading on
the peer replenishes credit, and a retry without rewriting delivers the full payload exactly
once in order with a single FIN.
-/

namespace QuicDriverCheck
namespace Contracts
namespace FlowControl

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def idleMs : Nat := 2000
private def perStreamCaseConnectionLimit : Nat := 24
private def perStreamCaseLimit : Nat := 8
private def perStreamCaseStreams : Nat := 4
private def sharedConnectionLimit : Nat := 12
private def sharedPerStreamLimit : Nat := 16
private def sharedStreams : Nat := 4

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

/-- Wait across bounded owner-lane command turns until the sender's received-datagram counter
advances past `before` and its observation stays unchanged for several consecutive turns, so the
peer's credit datagram has been processed by the sender loop. -/
private partial def awaitSenderCredit (sender : ConnectionHandle)
    (before : ConnectionObservation) : IOAsync Unit := do
  let mut previous := before
  let mut advanced := false
  let mut stable := 0
  let mut rounds := 0
  while !(advanced && stable >= 3) && rounds < 96 do
    let _ ← mustDriver "sender credit-barrier command turn"
      (ConnectionHandle.waitEstablished sender)
    let current ← observationOf sender
    if current.datagramsReceived > before.datagramsReceived then
      advanced := true
    if advanced then
      if current == previous then
        stable := stable + 1
      else
        stable := 0
    previous := current
    rounds := rounds + 1
  let finalObs ← observationOf sender
  liftIO (do
    ensure "sender received a datagram after the peer read" advanced
    ensure "sender observation settled across consecutive command turns" (stable >= 3)
    ensureEq "sender remains established after credit replenishment"
      Quic.Connection.Engine.Status.established finalObs.status)

private def perStreamLimitProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPairWithServerLimits hc files idleMs perStreamCaseConnectionLimit
    perStreamCaseLimit perStreamCaseStreams
  settleEstablished pair.client pair.serverConn
  let stream ← mustDriver "client open bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  liftIO (do
    ensureEq "opened stream kind is bidi" Quic.StreamType.bidi (StreamHandle.kind stream)
    ensureEq "opened streamId has client-bidi class bits"
      (Quic.StreamId.classBits .client .bidi)
      ((StreamHandle.streamId stream).value % 4)
    ensure "configured connection credit exceeds the per-stream limit"
      (perStreamCaseLimit < perStreamCaseConnectionLimit))
  let prefixText := "12345678"
  let extraText := "9"
  let prefixBytes := bytesOf prefixText
  let extra := bytesOf extraText
  let fullPayload := bytesOf (prefixText ++ extraText)
  liftIO (do
    ensureEq "accepted prefix length equals the configured per-stream limit"
      perStreamCaseLimit prefixBytes.length
    ensure "prefix plus one extra byte stays within the configured connection credit"
      (prefixBytes.length + extra.length ≤ perStreamCaseConnectionLimit))
  let _ ← mustDriver "client buffer prefix" (StreamHandle.write stream prefixBytes)
  let _ ← mustDriver "client flush prefix" (StreamHandle.flush stream)
  let serverStream ← mustDriver "server accept client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (do
    ensureEq "accepted streamId equals the opener streamId"
      (StreamHandle.streamId stream) (StreamHandle.streamId serverStream)
    ensureEq "accepted stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind serverStream))
  settleEstablished pair.client pair.serverConn
  let senderBeforeRefusal ← observationOf pair.client
  let _ ← mustDriver "client buffer extra byte" (StreamHandle.write stream extra)
  let refusal ← captureDriver (StreamHandle.flush stream)
  let senderAfterRefusal ← observationOf pair.client
  liftIO (do
    ensureEq "flush beyond the configured per-stream limit refuses flowControlExceeded"
      (.error (.engine (.stream .flowControlExceeded)) : Except DriverError Unit) refusal
    ensureEq "refused flush sends no datagram" senderBeforeRefusal.datagramsSent
      senderAfterRefusal.datagramsSent
    ensureEq "refused flush sends no bytes" senderBeforeRefusal.bytesSent
      senderAfterRefusal.bytesSent
    ensureEq "connection remains established after the refused flush"
      Quic.Connection.Engine.Status.established senderAfterRefusal.status
    ensure "the attempted send exceeds the configured per-stream limit"
      (perStreamCaseLimit < prefixBytes.length + extra.length)
    ensure "remaining connection credit still admits the attempted byte, attributing the refusal to the configured per-stream limit"
      (prefixBytes.length + extra.length ≤ perStreamCaseConnectionLimit))
  let senderBeforeCredit ← observationOf pair.client
  let receivedPrefix ← readExactNoFin "server read prefix" serverStream prefixBytes.length 4
  liftIO (ensureEq "server reads the exact accepted prefix bytes" prefixBytes receivedPrefix)
  awaitSenderCredit pair.client senderBeforeCredit
  let retry ← captureDriver (StreamHandle.flush stream)
  liftIO (ensureEq "retried flush without rewriting succeeds after credit replenishment"
    (.ok () : Except DriverError Unit) retry)
  let _ ← mustDriver "client finish stream" (StreamHandle.finish stream)
  let tailChunks ← readChunksUntilFin "server read retried byte" serverStream 4
  liftIO (do
    validateChunks "server read retried byte" extra tailChunks
    let tailBytes := tailChunks.foldl (fun acc chunk => acc ++ chunk.1) []
    ensureEq "combined peer bytes equal the full sent payload once in order"
      fullPayload (receivedPrefix ++ tailBytes))
  assertAfterFin "server read retried byte" serverStream
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "per-stream case server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "per-stream case client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq "per-stream case server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "no harness timers remain after per-stream case teardown" (0 : Nat) pending)

private def sharedConnectionProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPairWithServerLimits hc files idleMs sharedConnectionLimit
    sharedPerStreamLimit sharedStreams
  settleEstablished pair.client pair.serverConn
  let s1 ← mustDriver "client open first bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let s2 ← mustDriver "client open second bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let s1Id := StreamHandle.streamId s1
  let s2Id := StreamHandle.streamId s2
  liftIO (do
    ensureEq "first stream kind is bidi" Quic.StreamType.bidi (StreamHandle.kind s1)
    ensureEq "second stream kind is bidi" Quic.StreamType.bidi (StreamHandle.kind s2)
    ensureEq "first streamId has client-bidi class bits"
      (Quic.StreamId.classBits .client .bidi) (s1Id.value % 4)
    ensureEq "second streamId has client-bidi class bits"
      (Quic.StreamId.classBits .client .bidi) (s2Id.value % 4)
    ensure "the two stream identifiers are distinct" (s1Id != s2Id)
    ensureEq "second client bidi stream has the next index after the first"
      (s1Id.value / 4 + 1) (s2Id.value / 4))
  let s1Text := "AAAABBBB"
  let s2Text := "CCCC"
  let extraText := "D"
  let s1Payload := bytesOf s1Text
  let s2Payload := bytesOf s2Text
  let extra := bytesOf extraText
  let s2Full := bytesOf (s2Text ++ extraText)
  liftIO (do
    ensureEq "accepted bytes across both streams equal the configured connection credit"
      sharedConnectionLimit (s1Payload.length + s2Payload.length)
    ensure "the refused stream's attempted bytes remain below its configured per-stream limit"
      (s2Payload.length + extra.length < sharedPerStreamLimit)
    ensure "the configured connection credit is tighter than the per-stream limit"
      (sharedConnectionLimit < sharedPerStreamLimit))
  let _ ← mustDriver "client buffer S1 payload" (StreamHandle.write s1 s1Payload)
  let _ ← mustDriver "client flush S1 payload" (StreamHandle.flush s1)
  let _ ← mustDriver "client buffer S2 payload" (StreamHandle.write s2 s2Payload)
  let _ ← mustDriver "client flush S2 payload" (StreamHandle.flush s2)
  let serverS1 ← mustDriver "server accept S1" (ConnectionHandle.acceptStream pair.serverConn)
  let serverS2 ← mustDriver "server accept S2" (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (do
    ensureEq "first accepted stream is S1 by streamId"
      s1Id (StreamHandle.streamId serverS1)
    ensureEq "first accepted stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind serverS1)
    ensureEq "second accepted stream is S2 by streamId"
      s2Id (StreamHandle.streamId serverS2)
    ensureEq "second accepted stream kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind serverS2)
    ensure "accepted stream identifiers are distinct"
      (StreamHandle.streamId serverS1 != StreamHandle.streamId serverS2))
  settleEstablished pair.client pair.serverConn
  let senderBeforeRefusal ← observationOf pair.client
  let _ ← mustDriver "client buffer extra byte on S2" (StreamHandle.write s2 extra)
  let refusal ← captureDriver (StreamHandle.flush s2)
  let senderAfterRefusal ← observationOf pair.client
  liftIO (do
    ensureEq "flush beyond the shared connection credit refuses flowControlExceeded"
      (.error (.engine (.stream .flowControlExceeded)) : Except DriverError Unit) refusal
    ensureEq "refused flush sends no datagram" senderBeforeRefusal.datagramsSent
      senderAfterRefusal.datagramsSent
    ensureEq "refused flush sends no bytes" senderBeforeRefusal.bytesSent
      senderAfterRefusal.bytesSent
    ensureEq "connection remains established after the refused flush"
      Quic.Connection.Engine.Status.established senderAfterRefusal.status
    ensureEq "total accepted bytes across both streams remain equal to the configured connection credit"
      sharedConnectionLimit (s1Payload.length + s2Payload.length)
    ensure "the refused stream's attempted offset stays below the configured per-stream limit"
      (s2Payload.length + extra.length < sharedPerStreamLimit))
  let senderBeforeCredit ← observationOf pair.client
  let receivedS1 ← readExactNoFin "server read S1" serverS1 s1Payload.length 4
  liftIO (ensureEq "server reads S1's exact payload once in order" s1Payload receivedS1)
  awaitSenderCredit pair.client senderBeforeCredit
  let retry ← captureDriver (StreamHandle.flush s2)
  liftIO (ensureEq "retried S2 flush without rewriting succeeds after connection credit is freed"
    (.ok () : Except DriverError Unit) retry)
  let _ ← mustDriver "client finish S1" (StreamHandle.finish s1)
  let _ ← mustDriver "client finish S2" (StreamHandle.finish s2)
  let s2Chunks ← readChunksUntilFin "server read S2" serverS2 4
  liftIO (validateChunks "server read S2" s2Full s2Chunks)
  assertAfterFin "server read S2" serverS2
  let s1TailChunks ← readChunksUntilFin "server read S1 FIN" serverS1 4
  liftIO (validateChunks "server read S1 FIN" [] s1TailChunks)
  assertAfterFin "server read S1 FIN" serverS1
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "shared-credit case server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "shared-credit case client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq "shared-credit case server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "no harness timers remain after shared-credit case teardown" (0 : Nat) pending)

def group : CheckGroup :=
  { name := "contract/drv-flow1"
    cases := []
    ioCases :=
      [ checkIO "DRV5 per-stream limit refuses excess flush, retains the buffer, and delivers exactly once after peer reads"
          (runScenario "DRV5 per-stream limit" perStreamLimitProgram),
        checkIO "DRV5 shared connection credit refuses excess flush, frees on peer read, and delivers each stream exactly once"
          (runScenario "DRV5 shared connection credit" sharedConnectionProgram) ] }

end FlowControl
end Contracts
end QuicDriverCheck
