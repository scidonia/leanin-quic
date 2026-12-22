import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# BYTE10–BYTE12 — reusable owner-lane output buffers and `sendBufferReuses`

Public consumer behavior of the additive `ConnectionObservation.sendBufferReuses` field over
real loopback LeanIn UDP endpoints and real TLS 1.3: repeated same-length client and
server-accepted sends reuse a driver-owned output buffer while transferring exact peer bytes,
FIN, and send/receive counters, and the deterministic explicit-input `step` seam applies a
hook `.write` action and reports its engine `sendDatagram` actions while the dry policy leaves
sent/received counters, `sendBufferReuses`, and the harness clock untouched.
-/

namespace QuicDriverCheck
namespace Contracts
namespace ByteOutput

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def idleMs : Nat := 2000

private def bytesOfBA (text : String) : ByteArray := text.toUTF8

private def byteArrayText (bytes : ByteArray) : String :=
  "[" ++ String.intercalate "," (bytes.toList.map (fun b => toString b.toNat)) ++ "]"

private def ensureByteArrayEq (label : String) (expected observed : ByteArray) : IO Unit := do
  if expected == observed then
    pure ()
  else
    throw (IO.userError
      s!"{label}: expected {byteArrayText expected}, observed {byteArrayText observed}")

private def expectOkUnit (label : String)
    (action : LeanIn.Task.EAsync DriverError Unit) : IOAsync Unit := do
  let result ← captureDriver action
  liftIO (ensureEq label (.ok () : Except DriverError Unit) result)

private def readDataChunk (label : String) (handle : StreamHandle) (maxBytes : Nat) :
    IOAsync (Quic.Bytes × Bool) := do
  let result ← mustDriver s!"{label} read" (StreamHandle.read handle maxBytes)
  match result with
  | .data bytes fin =>
      liftIO (ensure s!"{label}: chunk length {bytes.length} exceeds maxBytes {maxBytes}"
        (bytes.length ≤ maxBytes))
      pure (bytes, fin)
  | .reset code =>
      throw (.userError s!"{label}: unexpected reset result with code {code}")
  | .stopped code =>
      throw (.userError s!"{label}: unexpected stopped result with code {code}")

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

private def markerSid? (marker : Quic.Bytes) (events : List TurnEvent) :
    Option Quic.StreamId :=
  match events with
  | [] => none
  | .streamData sid data fin :: rest =>
      if data == marker && !fin then some sid else markerSid? marker rest
  | _ :: rest => markerSid? marker rest

private def hasSendDatagram (actions : List Quic.Connection.Engine.Action) : Bool :=
  actions.any fun action =>
    match action with
    | .sendDatagram _ => true
    | _ => false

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

/-- Start a default-loopback server and a client configured with `SessionOptions`, accept the
client connection, and wait for both endpoints to establish. -/
private def establishOptionPair (hc : LeanIn.Runtime.HarnessClock)
    (files : CredentialFiles) (options : SessionOptions) : IOAsync Pair := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "BYTE12 Server.start"
    (Server.start (serverConfig clock files idleMs))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config := clientConfig clock files serverAddr idleMs
  liftIO (ensure "BYTE12 client configured remoteAddr is the server's bound address"
    (decide (config.remoteAddr = serverAddr)))
  let client ← mustDriver "BYTE12 Client.startWithOptions"
    (Client.startWithOptions config options)
  let clientAddr ← liftIO (ConnectionHandle.localAddr client)
  let serverConn ← mustDriver "BYTE12 ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "BYTE12 client waitEstablished"
    (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "BYTE12 server connection waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  pure { server := server, client := client, serverConn := serverConn,
         serverAddr := serverAddr, clientAddr := clientAddr }

/-! ## BYTE10 — client repeated same-length flushes reuse an output buffer -/

private def byte10Program : IOAsync Unit := do
  let files ← liftIO readCredentials
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let sC ← mustDriver "BYTE10 open client bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let beforeClient ← observationOf pair.client
  let beforeServer ← observationOf pair.serverConn
  let payload := bytesOfBA "abcd"
  let mut iteration := 0
  while iteration < 8 do
    expectOkUnit s!"BYTE10 writeBytes payload iteration {iteration}"
      (StreamHandle.writeBytes sC payload)
    expectOkUnit s!"BYTE10 flush iteration {iteration}" (StreamHandle.flush sC)
    iteration := iteration + 1
  expectOkUnit "BYTE10 finish resolves .ok ()" (StreamHandle.finish sC)
  let srv ← mustDriver "BYTE10 server accepts client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "BYTE10 accepted streamId equals opener streamId"
    (StreamHandle.streamId sC) (StreamHandle.streamId srv))
  let chunks ← readChunksUntilFin "BYTE10 server read" srv 8 64
  let expected : Quic.Bytes :=
    (List.replicate 8 (bytesOf "abcd")).foldl (fun acc chunk => acc ++ chunk) []
  liftIO (validateChunks "BYTE10 server read" expected chunks)
  let afterFin ← mustDriver "BYTE10 server read after FIN" (StreamHandle.read srv 16)
  liftIO (ensureEq "BYTE10 read after FIN returns .data [] false"
    (ReadResult.data ([] : Quic.Bytes) false) afterFin)
  settleEstablished pair.client pair.serverConn
  let afterClient ← observationOf pair.client
  let afterServer ← observationOf pair.serverConn
  liftIO (do
    ensure "BYTE10 client sendBufferReuses increases across repeated same-length flushes"
      (afterClient.sendBufferReuses > beforeClient.sendBufferReuses)
    ensure "BYTE10 client sendBufferReuses is positive"
      (afterClient.sendBufferReuses > 0)
    ensure "BYTE10 client datagramsSent advances by at least one per flush"
      (afterClient.datagramsSent >= beforeClient.datagramsSent + 8)
    ensure "BYTE10 client bytesSent advances by at least the application payload bytes"
      (afterClient.bytesSent >= beforeClient.bytesSent + 32)
    ensure "BYTE10 server datagramsReceived advances by at least one per flush"
      (afterServer.datagramsReceived >= beforeServer.datagramsReceived + 8)
    ensure "BYTE10 server bytesReceived advances by at least the application payload bytes"
      (afterServer.bytesReceived >= beforeServer.bytesReceived + 32)
    ensureEq "BYTE10 client status stays established"
      Quic.Connection.Engine.Status.established afterClient.status
    ensureEq "BYTE10 server status stays established"
      Quic.Connection.Engine.Status.established afterServer.status)
  teardown "BYTE10" hc pair

/-! ## BYTE11 — server-accepted repeated same-length flushes reuse a server output buffer -/

private def byte11Program : IOAsync Unit := do
  let files ← liftIO readCredentials
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let sC ← mustDriver "BYTE11 open client bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  expectOkUnit "BYTE11 client writeBytes seed resolves .ok ()"
    (StreamHandle.writeBytes sC (bytesOfBA "s"))
  expectOkUnit "BYTE11 client flush seed resolves .ok ()" (StreamHandle.flush sC)
  let srv ← mustDriver "BYTE11 server accepts client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "BYTE11 accepted streamId equals opener streamId"
    (StreamHandle.streamId sC) (StreamHandle.streamId srv))
  let seedRead ← mustDriver "BYTE11 server reads seed without FIN"
    (StreamHandle.read srv 1)
  liftIO (ensureEq "BYTE11 server seed read returns exact s without FIN"
    (ReadResult.data (bytesOf "s") false) seedRead)
  settleEstablished pair.client pair.serverConn
  let beforeServer ← observationOf pair.serverConn
  let beforeClient ← observationOf pair.client
  let payload := bytesOfBA "wxyz"
  let mut iteration := 0
  while iteration < 8 do
    expectOkUnit s!"BYTE11 server writeBytes payload iteration {iteration}"
      (StreamHandle.writeBytes srv payload)
    expectOkUnit s!"BYTE11 server flush iteration {iteration}" (StreamHandle.flush srv)
    iteration := iteration + 1
  expectOkUnit "BYTE11 server finish resolves .ok ()" (StreamHandle.finish srv)
  let chunks ← readChunksUntilFin "BYTE11 client read" sC 8 64
  let expected : Quic.Bytes :=
    (List.replicate 8 (bytesOf "wxyz")).foldl (fun acc chunk => acc ++ chunk) []
  liftIO (validateChunks "BYTE11 client read" expected chunks)
  let afterFin ← mustDriver "BYTE11 client read after FIN" (StreamHandle.read sC 16)
  liftIO (ensureEq "BYTE11 client read after FIN returns .data [] false"
    (ReadResult.data ([] : Quic.Bytes) false) afterFin)
  settleEstablished pair.client pair.serverConn
  let afterServer ← observationOf pair.serverConn
  let afterClient ← observationOf pair.client
  liftIO (do
    ensure "BYTE11 server sendBufferReuses increases across repeated same-length flushes"
      (afterServer.sendBufferReuses > beforeServer.sendBufferReuses)
    ensure "BYTE11 server sendBufferReuses is positive"
      (afterServer.sendBufferReuses > 0)
    ensure "BYTE11 server datagramsSent advances by at least one per flush"
      (afterServer.datagramsSent >= beforeServer.datagramsSent + 8)
    ensure "BYTE11 server bytesSent advances by at least the application payload bytes"
      (afterServer.bytesSent >= beforeServer.bytesSent + 32)
    ensure "BYTE11 client datagramsReceived advances by at least one per flush"
      (afterClient.datagramsReceived >= beforeClient.datagramsReceived + 8)
    ensure "BYTE11 client bytesReceived advances by at least the application payload bytes"
      (afterClient.bytesReceived >= beforeClient.bytesReceived + 32)
    ensureEq "BYTE11 client status stays established"
      Quic.Connection.Engine.Status.established afterClient.status
    ensureEq "BYTE11 server status stays established"
      Quic.Connection.Engine.Status.established afterServer.status)
  teardown "BYTE11" hc pair

/-! ## BYTE12 — dry `step` applies hook write, reports sendDatagram, and leaves counters/timers -/

private def byte12Program : IOAsync Unit := do
  let files ← liftIO readCredentials
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let markerBytes := bytesOf "byte12-marker"
  let dryPayload := bytesOf "dry-write"
  let hook : TurnHook := fun batch =>
    match markerSid? markerBytes batch.events with
    | some sid => { actions := [TurnAction.write sid dryPayload false true] }
    | none => { actions := [] }
  let pair ← establishOptionPair hc files { hook := some hook, turnConfig := {} }
  settleEstablished pair.client pair.serverConn
  let sC ← mustDriver "BYTE12 open client bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  expectOkUnit "BYTE12 client writeBytes seed resolves .ok ()"
    (StreamHandle.writeBytes sC (bytesOfBA "s"))
  expectOkUnit "BYTE12 client flush seed resolves .ok ()" (StreamHandle.flush sC)
  let srv ← mustDriver "BYTE12 server accepts client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "BYTE12 accepted streamId equals opener streamId"
    (StreamHandle.streamId sC) (StreamHandle.streamId srv))
  let seedRead ← mustDriver "BYTE12 server reads seed without FIN"
    (StreamHandle.read srv 1)
  liftIO (ensureEq "BYTE12 server seed read returns exact s without FIN"
    (ReadResult.data (bytesOf "s") false) seedRead)
  settleEstablished pair.client pair.serverConn
  let beforeClient ← observationOf pair.client
  let now0 ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  let pending0 ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let sid := StreamHandle.streamId sC
  let markerEvent : TurnEvent := .streamData sid markerBytes false
  let expectedAction : TurnAction := .write sid dryPayload false true
  let explicitNow1 : Quic.Time := 1000000
  let explicitNow2 : Quic.Time := 2000000
  let out1 ← mustDriver "BYTE12 step 1"
    (ConnectionHandle.step pair.client explicitNow1 [markerEvent])
  liftIO (do
    ensureEq "BYTE12 step 1 hookInvoked" true out1.hookInvoked
    ensureEq "BYTE12 step 1 response carries the hook write action"
      (some { actions := [expectedAction] } : Option TurnResponse) out1.response
    ensureEq "BYTE12 step 1 applied the returned write action"
      ([expectedAction] : List TurnAction) out1.applied
    ensure "BYTE12 step 1 engineActions contain a sendDatagram action"
      (hasSendDatagram out1.engineActions))
  let out2 ← mustDriver "BYTE12 step 2"
    (ConnectionHandle.step pair.client explicitNow2 [markerEvent])
  liftIO (do
    ensureEq "BYTE12 step 2 hookInvoked" true out2.hookInvoked
    ensureEq "BYTE12 step 2 response carries the hook write action"
      (some { actions := [expectedAction] } : Option TurnResponse) out2.response
    ensureEq "BYTE12 step 2 applied the returned write action"
      ([expectedAction] : List TurnAction) out2.applied
    ensure "BYTE12 step 2 engineActions contain a sendDatagram action"
      (hasSendDatagram out2.engineActions))
  let afterClient ← observationOf pair.client
  let nowAfter ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  let pendingAfter ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "BYTE12 dry step leaves datagramsSent unchanged"
      beforeClient.datagramsSent afterClient.datagramsSent
    ensureEq "BYTE12 dry step leaves bytesSent unchanged"
      beforeClient.bytesSent afterClient.bytesSent
    ensureEq "BYTE12 dry step leaves datagramsReceived unchanged"
      beforeClient.datagramsReceived afterClient.datagramsReceived
    ensureEq "BYTE12 dry step leaves bytesReceived unchanged"
      beforeClient.bytesReceived afterClient.bytesReceived
    ensureEq "BYTE12 dry step leaves sendBufferReuses unchanged"
      beforeClient.sendBufferReuses afterClient.sendBufferReuses
    ensureEq "BYTE12 client status stays established"
      Quic.Connection.Engine.Status.established afterClient.status
    ensureEq "BYTE12 step neither reads nor advances the harness clock" now0 nowAfter
    ensureEq "BYTE12 step neither arms nor retires harness timers" pending0 pendingAfter)
  teardown "BYTE12" hc pair

def group : CheckGroup :=
  { name := "contract/drv-byte3"
    cases := []
    ioCases :=
      [ checkIO "BYTE10 client loopback repeated same-length flushes reuse an output buffer with exact peer bytes, FIN, and send counters"
          (runScenario "BYTE10" byte10Program),
        checkIO "BYTE11 server-accepted connection repeated same-length flushes reuse a server output buffer with exact peer bytes, FIN, and send counters"
          (runScenario "BYTE11" byte11Program),
        checkIO "BYTE12 deterministic step dry policy suppresses a generated send and leaves datagram, byte, and sendBufferReuses counters unchanged"
          (runScenario "BYTE12" byte12Program) ] }

end ByteOutput
end Contracts
end QuicDriverCheck
