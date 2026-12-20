import QuicDriverCheck
import QuicDriverCheck.Contracts.Support
import LeanIn.Net.BufWriter

/-!
# ST9–ST13 — directional `ConnectedStream` views over QUIC stream handles

A consumer establishes real loopback connection pairs over TLS 1.3 and drives LeanIn
`BufReader`/`BufferedWriter` over the public `QuicDriver.readView`/`writeView` dictionaries:
exact payload bytes across buffered short reads and writes, write-half FIN, wrong-direction
refusals and local read-view release, cancelable `read?` stop and deadline mapping without byte
consumption, typed peer reset/stop-sending/connection-close/idle-timeout failures through the
reader and writer, and the structural `recv?`/`recvUntil?` field mapping.
-/

namespace QuicDriverCheck
namespace Contracts
namespace StreamViews

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def idleMs : Nat := 2000

private def payloadText : String := "views-exact-payload"
private def payloadBytes : ByteArray := payloadText.toUTF8
private def chunk1Text : String := "views-ex"
private def chunk2Text : String := "act-pay"
private def chunk3Text : String := "load"
private def chunk1 := chunk1Text.toUTF8
private def chunk2 := chunk2Text.toUTF8
private def chunk3 := chunk3Text.toUTF8
private def replyText : String := "views-exact-reply"
private def replyBytes : ByteArray := replyText.toUTF8
private def replyChunk1Text : String := "views-"
private def replyChunk2Text : String := "exact-re"
private def replyChunk3Text : String := "ply"
private def replyChunk1 := replyChunk1Text.toUTF8
private def replyChunk2 := replyChunk2Text.toUTF8
private def replyChunk3 := replyChunk3Text.toUTF8
private def payloadAText : String := "views-payload-a"
private def payloadABytes : ByteArray := payloadAText.toUTF8
private def payloadAQuic : Quic.Bytes := bytesOf payloadAText
private def payloadBText : String := "views-payload-b"
private def payloadBBytes : ByteArray := payloadBText.toUTF8
private def payloadBQuic : Quic.Bytes := bytesOf payloadBText
private def seedBytes : Quic.Bytes := bytesOf "seed"
private def resetCode : Nat := 0x1337
private def stopCode : Nat := 0x2448
private def peerCloseCode : Nat := 0x42
private def peerCloseReason : Quic.Bytes := bytesOf "bye"
private def writerThreshold : Nat := 4

private def currentPush : IOAsync (LeanIn.Task.Item → BaseIO Unit) :=
  LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.push

private def newStop : IOAsync (LeanIn.Task.Task Unit) := do
  let cell ← liftIO (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let token ← liftIO LeanIn.Task.Cancel.new
  pure (LeanIn.Task.Task.mk cell token)

private def fireStop (stop : LeanIn.Task.Task Unit) : IOAsync Unit := do
  let push ← currentPush
  liftIO (LeanIn.Task.Task.cancel stop push ())

private def captureWriter {α : Type}
    (action : LeanIn.Task.EAsync (LeanIn.Net.WriterError DriverError) α) :
    IOAsync (Except (LeanIn.Net.WriterError DriverError) α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def expectWriterNat (label : String) (expected : Nat)
    (action : LeanIn.Task.EAsync (LeanIn.Net.WriterError DriverError) Nat) : IOAsync Unit := do
  let result ← captureWriter action
  liftIO <|
    match result with
    | .ok observed => ensureEq label expected observed
    | .error error =>
        throw (IO.userError
          s!"{label}: expected .ok {expected}, observed .error {reprStr error}")

private def expectWriterUnit (label : String)
    (action : LeanIn.Task.EAsync (LeanIn.Net.WriterError DriverError) Unit) : IOAsync Unit := do
  let result ← captureWriter action
  liftIO <|
    match result with
    | .ok () => pure ()
    | .error error =>
        throw (IO.userError
          s!"{label}: expected .ok (), observed .error {reprStr error}")

private def expectWriterStreamError {α : Type} (label : String) (expected : DriverError)
    (action : LeanIn.Task.EAsync (LeanIn.Net.WriterError DriverError) α) : IOAsync Unit := do
  let result ← captureWriter action
  liftIO <|
    match result with
    | .error (.stream error) => ensureEq label expected error
    | .error other =>
        throw (IO.userError
          s!"{label}: expected .error (.stream {reprStr expected}), observed .error {reprStr other}")
    | .ok _ =>
        throw (IO.userError
          s!"{label}: expected .error (.stream {reprStr expected}), observed .ok")

private def bytesText (bytes : ByteArray) : String :=
  "[" ++ String.intercalate "," (bytes.toList.map (fun b => toString b.toNat)) ++ "]"

private def optBytesText : Option ByteArray → String
  | none => "none"
  | some bytes => s!"some {bytesText bytes}"

private def optOptBytesText : Option (Option ByteArray) → String
  | none => "none"
  | some inner => s!"some ({optBytesText inner})"

private def exceptOptBytesText (result : Except DriverError (Option ByteArray)) : String :=
  match result with
  | .ok inner => s!".ok ({optBytesText inner})"
  | .error error => s!".error ({reprStr error})"

private def exceptOptOptBytesText
    (result : Except DriverError (Option (Option ByteArray))) : String :=
  match result with
  | .ok inner => s!".ok ({optOptBytesText inner})"
  | .error error => s!".error ({reprStr error})"

private def expectOptBytesResult (label : String)
    (expected observed : Except DriverError (Option ByteArray)) : IO Unit := do
  if expected == observed then
    pure ()
  else
    throw (IO.userError
      s!"{label}: expected {exceptOptBytesText expected}, observed {exceptOptBytesText observed}")

private def expectOptOptBytesResult (label : String)
    (expected observed : Except DriverError (Option (Option ByteArray))) : IO Unit := do
  if expected == observed then
    pure ()
  else
    throw (IO.userError
      s!"{label}: expected {exceptOptOptBytesText expected}, observed {exceptOptOptBytesText observed}")

private def ensureByteArrayEq (label : String) (expected observed : ByteArray) : IO Unit := do
  if expected == observed then
    pure ()
  else
    throw (IO.userError
      s!"{label}: expected {bytesText expected}, observed {bytesText observed}")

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

/-- Open a client bidi stream, transmit a consumed setup seed so the server can accept it, and read
the exact seed without FIN on the server, leaving both handles accepted with no pending bytes. -/
private def openSeedAcceptedBidi (label : String) (pair : Pair) :
    IOAsync (StreamHandle × StreamHandle) := do
  let streamC ← mustDriver s!"{label} client open bidi" (ConnectionHandle.openStream pair.client .bidi)
  let _ ← mustDriver s!"{label} client write seed" (StreamHandle.write streamC seedBytes)
  let _ ← mustDriver s!"{label} client flush seed" (StreamHandle.flush streamC)
  let streamS ← mustDriver s!"{label} server accept" (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq s!"{label} accepted streamId equals opener streamId"
    (StreamHandle.streamId streamC) (StreamHandle.streamId streamS))
  let seedRead ← mustDriver s!"{label} server read seed" (StreamHandle.read streamS seedBytes.length)
  liftIO (ensureEq s!"{label} server reads the exact seed payload without FIN"
    (ReadResult.data seedBytes false) seedRead)
  pure (streamC, streamS)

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

private partial def driveToIdleClose (hc : LeanIn.Runtime.HarnessClock)
    (client serverConn : ConnectionHandle) : IOAsync Nat := do
  let mut steps := 0
  let mut moves := 0
  let mut quiet := 0
  let mut closed := false
  let mut previousClient ← observationOf client
  let mut previousServer ← observationOf serverConn
  while !closed && steps < 128 do
    let _ ← captureDriver (ConnectionHandle.waitEstablished client)
    let _ ← captureDriver (ConnectionHandle.waitEstablished serverConn)
    let clientObs ← observationOf client
    let serverObs ← observationOf serverConn
    if clientObs.status == .closed && serverObs.status == .closed then
      closed := true
    else
      if clientObs == previousClient && serverObs == previousServer then
        quiet := quiet + 1
      else
        quiet := 0
      previousClient := clientObs
      previousServer := serverObs
      if quiet >= 2 then
        let moved ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
        if moved then
          moves := moves + 1
        quiet := 0
    steps := steps + 1
  liftIO (ensure "advancing the harness clock closes both endpoints by idle timeout" closed)
  pure moves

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

-- ST9 -----------------------------------------------------------------------

private def viewsProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  liftIO (do
    ensureByteArrayEq "ST9 named request chunks concatenate to the named request payload"
      payloadBytes (chunk1 ++ chunk2 ++ chunk3)
    ensureByteArrayEq "ST9 named reply chunks concatenate to the named reply payload"
      replyBytes (replyChunk1 ++ replyChunk2 ++ replyChunk3))
  let (clientS1, serverS1) ← openSeedAcceptedBidi "ST9 stream 1" pair
  let (clientS2, serverS2) ← openSeedAcceptedBidi "ST9 stream 2" pair

  -- Stream 1: BufReader/BufferedWriter over the directional views with write-half FIN.
  let clientWriter ← liftIO
    (LeanIn.Net.BufferedWriter.new writeView clientS1 writerThreshold)
  let serverReader ← liftIO (LeanIn.Net.BufReader.create readView serverS1)
  expectWriterNat "ST9 client writer write chunk 1 returns its exact length"
    chunk1.size (LeanIn.Net.BufferedWriter.write clientWriter chunk1)
  expectWriterNat "ST9 client writer write chunk 2 returns its exact length"
    chunk2.size (LeanIn.Net.BufferedWriter.write clientWriter chunk2)
  expectWriterNat "ST9 client writer write chunk 3 returns its exact length"
    chunk3.size (LeanIn.Net.BufferedWriter.write clientWriter chunk3)
  expectWriterUnit "ST9 client writer flush resolves .ok ()"
    (LeanIn.Net.BufferedWriter.flush clientWriter)
  expectWriterUnit "ST9 client writer close resolves .ok ()"
    (LeanIn.Net.BufferedWriter.close clientWriter)
  let serverPayloadRead ← captureDriver
    (LeanIn.Net.BufReader.read serverReader payloadBytes.size.toUInt64)
  liftIO (expectOptBytesResult "ST9 server BufReader.read returns exactly the named request payload"
    (.ok (some payloadBytes) : Except DriverError (Option ByteArray)) serverPayloadRead)
  let serverEofRead ← captureDriver (LeanIn.Net.BufReader.read serverReader 1)
  liftIO (expectOptBytesResult "ST9 server BufReader.read at write-half FIN returns exactly none"
    (.ok (none : Option ByteArray) : Except DriverError (Option ByteArray)) serverEofRead)

  let serverWriter ← liftIO
    (LeanIn.Net.BufferedWriter.new writeView serverS1 writerThreshold)
  let clientReader ← liftIO (LeanIn.Net.BufReader.create readView clientS1)
  expectWriterNat "ST9 server writer write reply chunk 1 returns its exact length"
    replyChunk1.size (LeanIn.Net.BufferedWriter.write serverWriter replyChunk1)
  expectWriterNat "ST9 server writer write reply chunk 2 returns its exact length"
    replyChunk2.size (LeanIn.Net.BufferedWriter.write serverWriter replyChunk2)
  expectWriterNat "ST9 server writer write reply chunk 3 returns its exact length"
    replyChunk3.size (LeanIn.Net.BufferedWriter.write serverWriter replyChunk3)
  expectWriterUnit "ST9 server writer flush resolves .ok ()"
    (LeanIn.Net.BufferedWriter.flush serverWriter)
  expectWriterUnit "ST9 server writer close resolves .ok ()"
    (LeanIn.Net.BufferedWriter.close serverWriter)
  let clientReplyRead ← captureDriver
    (LeanIn.Net.BufReader.read clientReader replyBytes.size.toUInt64)
  liftIO (expectOptBytesResult "ST9 client BufReader.read returns exactly the named reply payload"
    (.ok (some replyBytes) : Except DriverError (Option ByteArray)) clientReplyRead)
  let clientEofRead ← captureDriver (LeanIn.Net.BufReader.read clientReader 1)
  liftIO (expectOptBytesResult "ST9 client BufReader.read at write-half FIN returns exactly none"
    (.ok (none : Option ByteArray) : Except DriverError (Option ByteArray)) clientEofRead)

  -- Stream 2: direct directional view operations and structural mapping.
  let wrongWrite ← captureDriver (LeanIn.Net.ConnectedStream.write readView clientS2 payloadBytes)
  liftIO (ensureEq "ST9 readView.write refuses .error .wrongDirection"
    (.error .wrongDirection : Except DriverError Nat) wrongWrite)
  let wrongRead ← captureDriver (LeanIn.Net.ConnectedStream.read writeView clientS2 4)
  liftIO (expectOptBytesResult "ST9 writeView.read refuses .error .wrongDirection"
    (.error .wrongDirection : Except DriverError (Option ByteArray)) wrongRead)
  let readFlush ← captureDriver (LeanIn.Net.ConnectedStream.flush readView clientS2)
  liftIO (ensureEq "ST9 readView.flush resolves .ok ()"
    (.ok () : Except DriverError Unit) readFlush)
  let beforeClose ← observationOf pair.client
  let readClose ← captureDriver (LeanIn.Net.ConnectedStream.close readView clientS2)
  let closedAfter ← liftIO (StreamHandle.closed clientS2)
  let closedRead ← captureDriver (LeanIn.Net.ConnectedStream.read readView clientS2 4)
  let _ ← mustDriver "ST9 post-close turn" (ConnectionHandle.waitEstablished pair.client)
  let afterClose ← observationOf pair.client
  liftIO (do
    ensureEq "ST9 readView.close resolves .ok ()"
      (.ok () : Except DriverError Unit) readClose
    ensure "ST9 local read-view close reports closed == true" closedAfter
    expectOptBytesResult "ST9 readView.read after local release refuses .error .handleClosed"
      (.error .handleClosed : Except DriverError (Option ByteArray)) closedRead
    ensureEq "ST9 local read-view close sends no additional datagram"
      beforeClose.datagramsSent afterClose.datagramsSent
    ensureEq "ST9 local read-view close sends no additional bytes"
      beforeClose.bytesSent afterClose.bytesSent
    ensureEq "ST9 local read-view close leaves the connection established"
      Quic.Connection.Engine.Status.established afterClose.status
    ensureEq "ST9 readView.recv? is some"
      true (QuicDriver.readView.recv?.isSome)
    ensureEq "ST9 writeView.recv? is none"
      false (QuicDriver.writeView.recv?.isSome)
    ensureEq "ST9 readView.recvUntil? is none"
      false (QuicDriver.readView.recvUntil?.isSome)
    ensureEq "ST9 writeView.recvUntil? is none"
      false (QuicDriver.writeView.recvUntil?.isSome))
  teardown "ST9" hc pair

-- ST10 ----------------------------------------------------------------------

private def readCancelableProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let (clientA, serverA) ← openSeedAcceptedBidi "ST10 stream A" pair
  let (clientB, serverB) ← openSeedAcceptedBidi "ST10 stream B" pair
  let readerA ← liftIO (LeanIn.Net.BufReader.create readView serverA)
  let readerB ← liftIO (LeanIn.Net.BufReader.create readView serverB)
  let clock := LeanIn.Runtime.HarnessClock.clock hc

  -- (1) Stop mapping with no consumption on stream A.
  let hooks1 ← liftIO LeanIn.Runtime.Hooks.new
  let stop1 ← newStop
  let stopTask ← spawnAsync
    (captureDriver (LeanIn.Net.BufReader.read? readerA hooks1 clock stop1 none 8))
  let _ ← mustDriver "ST10 stop-read turn 1" (ConnectionHandle.waitEstablished pair.serverConn)
  let _ ← mustDriver "ST10 stop-read turn 2" (ConnectionHandle.waitEstablished pair.serverConn)
  fireStop stop1
  let stopped ← awaitAsync stopTask
  let serverAClosedAfterStop ← liftIO (StreamHandle.closed serverA)
  let hooks1Pending ← liftIO (LeanIn.Runtime.pending hooks1)
  liftIO (do
    expectOptOptBytesResult "ST10 stopped BufReader.read? resolves exactly .ok none"
      (.ok (none : Option (Option ByteArray)) :
        Except DriverError (Option (Option ByteArray))) stopped
    ensure "ST10 stream A handle stays open after cancelled read?" (!serverAClosedAfterStop)
    ensureEq "ST10 no hooks registrations remain after the stopped read? race"
      (0 : Nat) hooks1Pending)
  let _ ← mustDriver "ST10 client writes named payload A"
    (StreamHandle.write clientA payloadAQuic)
  let _ ← mustDriver "ST10 client finishes payload A" (StreamHandle.finish clientA)
  let stop2 ← newStop
  let payloadARead ← captureDriver
    (LeanIn.Net.BufReader.read? readerA hooks1 clock stop2 none payloadABytes.size.toUInt64)
  liftIO (expectOptOptBytesResult "ST10 later BufReader.read? returns exactly the named payload A bytes"
    (.ok (some (some payloadABytes)) :
      Except DriverError (Option (Option ByteArray))) payloadARead)
  let stop3 ← newStop
  let payloadAEof ← captureDriver
    (LeanIn.Net.BufReader.read? readerA hooks1 clock stop3 none 1)
  let hooks1After ← liftIO (LeanIn.Runtime.pending hooks1)
  liftIO (do
    expectOptOptBytesResult "ST10 following BufReader.read? at FIN returns exactly .ok (some none)"
      (.ok (some (none : Option ByteArray)) :
        Except DriverError (Option (Option ByteArray))) payloadAEof
    ensureEq "ST10 no hooks registrations remain after the payload read? calls"
      (0 : Nat) hooks1After)

  -- (2) Deadline mapping with no consumption on stream B.
  let hooks2 ← liftIO LeanIn.Runtime.Hooks.new
  let stopDeadline ← newStop
  let deadline := some (Std.Time.Millisecond.Offset.ofNat 100)
  let pendingBaseline ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let nowBefore ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  let target := nowBefore + 100 * 1000000
  let deadlineTask ← spawnAsync
    (captureDriver
      (LeanIn.Net.BufReader.read? readerB hooks2 clock stopDeadline deadline 8))
  waitDeadlineArmed "ST10" hc pair.serverConn pendingBaseline
  let expired ← awaitWithClock "ST10" hc deadlineTask target
  let serverBClosedAfterDeadline ← liftIO (StreamHandle.closed serverB)
  let hooks2Pending ← liftIO (LeanIn.Runtime.pending hooks2)
  liftIO (do
    expectOptOptBytesResult "ST10 expired BufReader.read? resolves exactly .error .deadline"
      (.error (.deadline : DriverError) :
        Except DriverError (Option (Option ByteArray))) expired
    ensure "ST10 stream B handle stays open after expired read?" (!serverBClosedAfterDeadline)
    ensureEq "ST10 no hooks registrations remain after the expired read? race"
      (0 : Nat) hooks2Pending)
  let _ ← mustDriver "ST10 client writes named payload B"
    (StreamHandle.write clientB payloadBQuic)
  let _ ← mustDriver "ST10 client finishes payload B" (StreamHandle.finish clientB)
  let payloadBRead ← captureDriver
    (LeanIn.Net.BufReader.read readerB payloadBBytes.size.toUInt64)
  liftIO (expectOptBytesResult "ST10 later BufReader.read returns exactly the named payload B bytes"
    (.ok (some payloadBBytes) : Except DriverError (Option ByteArray)) payloadBRead)

  -- (3) Positive data-first / EOF control with a never-fired stop and no deadline.
  let hooks3 ← liftIO LeanIn.Runtime.Hooks.new
  let stopControl ← newStop
  let eofControl ← captureDriver
    (LeanIn.Net.BufReader.read? readerB hooks3 clock stopControl none 8)
  let hooks3Pending ← liftIO (LeanIn.Runtime.pending hooks3)
  let clientObs ← observationOf pair.client
  let serverObs ← observationOf pair.serverConn
  liftIO (do
    expectOptOptBytesResult "ST10 positive control at FIN returns exactly .ok (some none)"
      (.ok (some (none : Option ByteArray)) :
        Except DriverError (Option (Option ByteArray))) eofControl
    ensureEq "ST10 no hooks registrations remain after the positive read? control"
      (0 : Nat) hooks3Pending
    ensureEq "ST10 client connection remains established until teardown"
      Quic.Connection.Engine.Status.established clientObs.status
    ensureEq "ST10 server connection remains established until teardown"
      Quic.Connection.Engine.Status.established serverObs.status)
  teardown "ST10" hc pair

-- ST11 ----------------------------------------------------------------------

private def peerFailureProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let (clientA, serverA) ← openSeedAcceptedBidi "ST11 stream A" pair
  let (clientB, serverB) ← openSeedAcceptedBidi "ST11 stream B" pair

  -- Stream A: peer reset surfaces through reader and writer views.
  let resetRes ← captureDriver (StreamHandle.reset serverA resetCode)
  liftIO (ensureEq "ST11 server StreamHandle.reset resolves .ok ()"
    (.ok () : Except DriverError Unit) resetRes)
  let clientReaderA ← liftIO (LeanIn.Net.BufReader.create readView clientA)
  let resetRead ← captureDriver (LeanIn.Net.BufReader.read clientReaderA 8)
  liftIO (expectOptBytesResult "ST11 client BufReader.read resolves exactly .error (.streamReset resetCode)"
    (.error (.streamReset resetCode) : Except DriverError (Option ByteArray)) resetRead)
  let hooksA ← liftIO LeanIn.Runtime.Hooks.new
  let stopA ← newStop
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let resetRead? ← captureDriver
    (LeanIn.Net.BufReader.read? clientReaderA hooksA clock stopA none 8)
  liftIO (expectOptOptBytesResult "ST11 client BufReader.read? resolves exactly .error (.streamReset resetCode)"
    (.error (.streamReset resetCode) :
      Except DriverError (Option (Option ByteArray))) resetRead?)
  let clientWriterA ← liftIO (LeanIn.Net.BufferedWriter.new writeView clientA 0)
  let writerBytes := "after-reset".toUTF8
  expectWriterStreamError "ST11 client writer write reports terminal .stream (.streamReset resetCode)"
    (.streamReset resetCode) (LeanIn.Net.BufferedWriter.write clientWriterA writerBytes)
  expectWriterStreamError "ST11 following writer write reports the stored terminal failure"
    (.streamReset resetCode) (LeanIn.Net.BufferedWriter.write clientWriterA writerBytes)
  expectWriterStreamError "ST11 following writer flush reports the stored terminal failure"
    (.streamReset resetCode) (LeanIn.Net.BufferedWriter.flush clientWriterA)

  -- Stream B: peer stop-sending surfaces through the reader view.
  let stopRes ← captureDriver (StreamHandle.stopSending serverB stopCode)
  liftIO (ensureEq "ST11 server StreamHandle.stopSending resolves .ok ()"
    (.ok () : Except DriverError Unit) stopRes)
  let clientReaderB ← liftIO (LeanIn.Net.BufReader.create readView clientB)
  let stopRead ← captureDriver (LeanIn.Net.BufReader.read clientReaderB 8)
  liftIO (expectOptBytesResult "ST11 client BufReader.read resolves exactly .error (.streamStopped stopCode)"
    (.error (.streamStopped stopCode) : Except DriverError (Option ByteArray)) stopRead)

  let hooksAPending ← liftIO (LeanIn.Runtime.pending hooksA)
  let closedClientA ← liftIO (StreamHandle.closed clientA)
  let closedServerA ← liftIO (StreamHandle.closed serverA)
  let closedClientB ← liftIO (StreamHandle.closed clientB)
  let closedServerB ← liftIO (StreamHandle.closed serverB)
  let clientObs ← observationOf pair.client
  let serverObs ← observationOf pair.serverConn
  liftIO (do
    ensure "ST11 stream A client handle stays open" (!closedClientA)
    ensure "ST11 stream A server handle stays open" (!closedServerA)
    ensure "ST11 stream B client handle stays open" (!closedClientB)
    ensure "ST11 stream B server handle stays open" (!closedServerB)
    ensureEq "ST11 no hooks registrations remain after the reader view error probes"
      (0 : Nat) hooksAPending
    ensureEq "ST11 client connection remains established"
      Quic.Connection.Engine.Status.established clientObs.status
    ensureEq "ST11 server connection remains established"
      Quic.Connection.Engine.Status.established serverObs.status)
  teardown "ST11" hc pair

-- ST12 ----------------------------------------------------------------------

private def connectionCloseReadProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let (_clientHandle, serverHandle) ← openSeedAcceptedBidi "ST12 stream" pair
  let serverReader ← liftIO (LeanIn.Net.BufReader.create readView serverHandle)
  let closeRes ← captureDriver
    (ConnectionHandle.closeApplication pair.serverConn peerCloseCode peerCloseReason)
  liftIO (ensureEq "ST12 server closeApplication resolves .ok ()"
    (.ok () : Except DriverError Unit) closeRes)
  driveClientToClosed hc pair.client
  let closeRead ← captureDriver (LeanIn.Net.BufReader.read serverReader 8)
  let clientObs ← observationOf pair.client
  liftIO (do
    expectOptBytesResult
      "ST12 server BufReader.read resolves exactly .error (.engine .connectionClosed), never .idleTimeout"
      (.error (.engine .connectionClosed) : Except DriverError (Option ByteArray)) closeRead
    ensureEq "ST12 client observation status is closed"
      Quic.Connection.Engine.Status.closed clientObs.status
    ensureEq "ST12 client observation records the exact peer close info"
      (some (closeInfoOf .peer peerCloseCode peerCloseReason)) clientObs.closeInfo)
  teardown "ST12" hc pair

-- ST13 ----------------------------------------------------------------------

private def idleTimeoutReadProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let (_clientHandle, serverHandle) ← openSeedAcceptedBidi "ST13 stream" pair
  let serverReader ← liftIO (LeanIn.Net.BufReader.create readView serverHandle)
  let moves ← driveToIdleClose hc pair.client pair.serverConn
  let idleRead ← captureDriver (LeanIn.Net.BufReader.read serverReader 8)
  let clientObs ← observationOf pair.client
  let serverObs ← observationOf pair.serverConn
  liftIO (do
    ensure "ST13 the harness clock advanced at least once to the idle timeout" (moves > 0)
    expectOptBytesResult "ST13 server BufReader.read resolves exactly .error .idleTimeout, not connectionClosed"
      (.error (.idleTimeout : DriverError) : Except DriverError (Option ByteArray)) idleRead
    ensureEq "ST13 client observation status is closed"
      Quic.Connection.Engine.Status.closed clientObs.status
    ensureEq "ST13 server observation status is closed"
      Quic.Connection.Engine.Status.closed serverObs.status
    match clientObs.closeInfo with
    | some info =>
        ensureEq "ST13 client closeInfo source is idleTimeout"
          Quic.Connection.Engine.CloseSource.idleTimeout info.source
    | none => throw (IO.userError "ST13 client closeInfo is none after idle timeout")
    match serverObs.closeInfo with
    | some info =>
        ensureEq "ST13 server closeInfo source is idleTimeout"
          Quic.Connection.Engine.CloseSource.idleTimeout info.source
    | none => throw (IO.userError "ST13 server closeInfo is none after idle timeout"))
  teardown "ST13" hc pair

def group : CheckGroup :=
  { name := "contract/drv-st-views1"
    cases := []
    ioCases :=
      [ checkIO "ST9 directional views drive BufReader/BufferedWriter with exact bytes, write-half FIN, wrong-direction refusal and local read release"
          (runScenario "ST9 views" viewsProgram),
        checkIO "ST10 BufReader.read? over readView maps stop and deadline without consuming bytes and returns exact later data"
          (runScenario "ST10 cancelable view read" readCancelableProgram),
        checkIO "ST11 peer reset and stop-sending surface as typed DriverError through reader and writer views"
          (runScenario "ST11 peer failures through views" peerFailureProgram),
        checkIO "ST12 peer connection close surfaces as typed .engine .connectionClosed through BufReader"
          (runScenario "ST12 connection close through view" connectionCloseReadProgram),
        checkIO "ST13 idle-timeout close surfaces as typed .idleTimeout through BufReader"
          (runScenario "ST13 idle timeout through view" idleTimeoutReadProgram) ] }

end StreamViews
end Contracts
end QuicDriverCheck
