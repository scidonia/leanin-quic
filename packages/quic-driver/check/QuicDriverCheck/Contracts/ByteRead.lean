import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# BYTE5–BYTE9 — ByteArray read path, cancelable reads and view/legacy parity

Public consumer behavior of the additive `StreamHandle.readBytes`, `StreamHandle.readBytes?`
and `ReadBytesResult` APIs over real loopback LeanIn UDP endpoints and real TLS 1.3:
exact owned `ByteArray` data/FIN delivery, zero-byte non-consumption, caller mutation
isolation, sticky reset terminal with no `.stopped` read terminal, bounded mid-chunk splits
across chunk boundaries, cancel/deadline withdrawal with no hook leak and a usable stream,
`readView`/`readViewRecv?`/`writeView` parity with the direct ByteArray reads, and
byte-for-byte parity of the legacy list `read`/`read?` adapters.
-/

namespace QuicDriverCheck
namespace Contracts
namespace ByteRead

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

private def firstByte? (bytes : ByteArray) : Option UInt8 := bytes.toList[0]?

private def expectToken {α : Type} (label : String) (value : Option α) : IOAsync α := do
  match value with
  | some found => pure found
  | none => throw (.userError s!"{label}: expected some, observed none")

private def expectOkUnit (label : String)
    (action : LeanIn.Task.EAsync DriverError Unit) : IOAsync Unit := do
  let result ← captureDriver action
  liftIO (ensureEq label (.ok () : Except DriverError Unit) result)

private def barrier (handle : ConnectionHandle) : IOAsync Unit := do
  let _ ← captureDriver (ConnectionHandle.waitEstablished handle)
  pure ()

private partial def awaitCondition (fuel : Nat) (step : IOAsync Unit)
    (check : IOAsync Bool) : IOAsync Bool := do
  if fuel == 0 then
    check
  else
    let ok ← check
    if ok then
      pure true
    else
      step
      awaitCondition (fuel - 1) step check

private def currentPush : IOAsync (LeanIn.Task.Item → BaseIO Unit) :=
  LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.push

private def newStop : IOAsync (LeanIn.Task.Task Unit) := do
  let cell ← liftIO (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let token ← liftIO LeanIn.Task.Cancel.new
  pure (LeanIn.Task.Task.mk cell token)

private def fireStop (stop : LeanIn.Task.Task Unit) : IOAsync Unit := do
  let push ← currentPush
  liftIO (LeanIn.Task.Task.cancel stop push ())

private def captureFinish {α : Type}
    (action : LeanIn.Task.EAsync (LeanIn.Net.FinishError DriverError) α) :
    IOAsync (Except (LeanIn.Net.FinishError DriverError) α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def expectFinishOk (label : String)
    (action : LeanIn.Task.EAsync (LeanIn.Net.FinishError DriverError) Unit) : IOAsync Unit := do
  let result ← captureFinish action
  liftIO <|
    match result with
    | .ok () => pure ()
    | .error error =>
        throw (IO.userError s!"{label}: expected .ok (), observed .error {reprStr error}")

private def readBytesResultText : Except DriverError ReadBytesResult → String
  | .ok result => s!".ok ({reprStr result})"
  | .error error => s!".error ({reprStr error})"

private def expectReadBytesExact (label : String)
    (expected observed : Except DriverError ReadBytesResult) : IO Unit := do
  if expected == observed then
    pure ()
  else
    throw (IO.userError
      s!"{label}: expected {readBytesResultText expected}, observed {readBytesResultText observed}")

private def expectReadBytesData (label : String) (expectedBytes : ByteArray)
    (expectedFin : Bool) (observed : Except DriverError ReadBytesResult) : IO Unit := do
  match observed with
  | .ok (.data bytes fin) =>
      ensureByteArrayEq s!"{label} bytes" expectedBytes bytes
      ensureEq s!"{label} FIN" expectedFin fin
  | other =>
      throw (IO.userError
        s!"{label}: expected .ok (ReadBytesResult.data {byteArrayText expectedBytes} {expectedFin}), observed {readBytesResultText other}")

private def expectBoundedReadBytesData (label : String) (maxBytes : Nat)
    (expectedBytes : ByteArray) (expectedFin : Bool)
    (observed : Except DriverError ReadBytesResult) : IO (ByteArray × Bool) := do
  match observed with
  | .ok (.data bytes fin) =>
      ensure s!"{label}: chunk length {bytes.size} exceeds maxBytes {maxBytes}"
        (bytes.size ≤ maxBytes)
      ensureByteArrayEq s!"{label} bytes" expectedBytes bytes
      ensureEq s!"{label} FIN" expectedFin fin
      pure (bytes, fin)
  | other =>
      throw (IO.userError
        s!"{label}: expected .ok (ReadBytesResult.data {byteArrayText expectedBytes} {expectedFin}), observed {readBytesResultText other}")

private def expectReadBytesReset (label : String) (code : Nat)
    (observed : Except DriverError ReadBytesResult) : IO Unit :=
  expectReadBytesExact label (.ok (.reset code)) observed

private def readResultText : Except DriverError ReadResult → String
  | .ok result => s!".ok ({reprStr result})"
  | .error error => s!".error ({reprStr error})"

private def expectReadExact (label : String)
    (expected observed : Except DriverError ReadResult) : IO Unit := do
  if expected == observed then
    pure ()
  else
    throw (IO.userError
      s!"{label}: expected {readResultText expected}, observed {readResultText observed}")

private def optBytesText : Option ByteArray → String
  | none => "none"
  | some bytes => s!"some {byteArrayText bytes}"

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

/-- Open a client bidi stream, transmit and consume a setup seed so the server can accept it,
and read the exact seed without FIN on the server, leaving both handles accepted with no pending
bytes. -/
private def openSeedAcceptedBidi (label : String) (pair : Pair)
    (seedText : String := "seed") : IOAsync (StreamHandle × StreamHandle) := do
  let seedBytes := bytesOfBA seedText
  let streamC ← mustDriver s!"{label} client open bidi"
    (ConnectionHandle.openStream pair.client .bidi)
  let _ ← mustDriver s!"{label} client write seed"
    (StreamHandle.writeBytes streamC seedBytes)
  let _ ← mustDriver s!"{label} client flush seed" (StreamHandle.flush streamC)
  let streamS ← mustDriver s!"{label} server accept"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq s!"{label} accepted streamId equals opener streamId"
    (StreamHandle.streamId streamC) (StreamHandle.streamId streamS))
  let seedRead ← captureDriver (StreamHandle.readBytes streamS seedBytes.size)
  liftIO (expectReadBytesData s!"{label} server reads exact seed without FIN"
    seedBytes false seedRead)
  pure (streamC, streamS)

private def readBytesDataChunk (label : String) (handle : StreamHandle) (maxBytes : Nat) :
    IOAsync (ByteArray × Bool) := do
  let result ← mustDriver s!"{label} readBytes" (StreamHandle.readBytes handle maxBytes)
  match result with
  | .data bytes fin =>
      liftIO (ensure s!"{label}: chunk length {bytes.size} exceeds maxBytes {maxBytes}"
        (bytes.size ≤ maxBytes))
      pure (bytes, fin)
  | .reset code =>
      throw (.userError s!"{label}: unexpected reset result with code {code}")
  | .stopped code =>
      throw (.userError s!"{label}: unexpected stopped result with code {code}")

private partial def readBytesChunksUntilFin (label : String) (handle : StreamHandle)
    (maxBytes : Nat) (fuel : Nat := 64) : IOAsync (List (ByteArray × Bool)) := do
  let mut chunks : List (ByteArray × Bool) := []
  let mut finSeen := false
  let mut remaining := fuel
  while !finSeen && remaining > 0 do
    let chunk ← readBytesDataChunk label handle maxBytes
    chunks := chunks ++ [chunk]
    finSeen := chunk.2
    remaining := remaining - 1
  liftIO (ensure s!"{label}: FIN observed within {fuel} bounded reads" finSeen)
  pure chunks

private def readListDataChunk (label : String) (handle : StreamHandle) (maxBytes : Nat) :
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

private partial def readListChunksUntilFin (label : String) (handle : StreamHandle)
    (maxBytes : Nat) (fuel : Nat := 64) : IOAsync (List (Quic.Bytes × Bool)) := do
  let mut chunks : List (Quic.Bytes × Bool) := []
  let mut finSeen := false
  let mut remaining := fuel
  while !finSeen && remaining > 0 do
    let chunk ← readListDataChunk label handle maxBytes
    chunks := chunks ++ [chunk]
    finSeen := chunk.2
    remaining := remaining - 1
  liftIO (ensure s!"{label}: FIN observed within {fuel} bounded reads" finSeen)
  pure chunks

private def finOnceLast {α : Type} (chunks : List (α × Bool)) : Bool :=
  let finals := chunks.filter (fun chunk => chunk.2)
  match chunks.reverse with
  | [] => false
  | last :: earlier =>
      finals.length == 1 && last.2 && earlier.all (fun chunk => !chunk.2)

private def validateByteChunks (label : String) (expected : ByteArray)
    (chunks : List (ByteArray × Bool)) : IO Unit := do
  let combined :=
    chunks.foldl (fun acc (chunk : ByteArray × Bool) => acc ++ chunk.1) ByteArray.empty
  ensureByteArrayEq s!"{label}: concatenated bounded reads equal the sent payload"
    expected combined
  let finals := chunks.filter (fun chunk => chunk.2)
  ensure s!"{label}: FIN appears on exactly one chunk" (finals.length == 1)
  match chunks.reverse with
  | [] => throw (IO.userError s!"{label}: no chunks observed")
  | last :: earlier =>
      ensure s!"{label}: FIN is carried by the last chunk" last.2
      ensure s!"{label}: no earlier chunk carries FIN"
        (earlier.all (fun chunk => !chunk.2))

private def chunksAgree : List (ByteArray × Bool) → List (Quic.Bytes × Bool) → Bool
  | [], [] => true
  | (bytes, fin) :: restBytes, (list, listFin) :: restList =>
      bytes.toList == list && fin == listFin && chunksAgree restBytes restList
  | _, _ => false

private def waitDeadlineArmed (label : String) (hc : LeanIn.Runtime.HarnessClock)
    (handle : ConnectionHandle) (baseline : Nat) (timers : Nat := 1)
    (fuel : Nat := 64) : IOAsync Unit := do
  let mut remaining := fuel
  let mut armed := false
  while !armed && remaining > 0 do
    let _ ← mustDriver s!"{label} deadline-arm turn"
      (ConnectionHandle.waitEstablished handle)
    let pendingNow ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
    if pendingNow >= baseline + timers then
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

/-- Drive bounded command turns on the receiving connection until its observation shows at least
one newly received datagram and settles for three stable turns, so a separately sent FIN
datagram has been processed before a read that asserts the FIN marker. -/
private partial def waitDatagramAdvanceAndSettle (label : String)
    (handle : ConnectionHandle) (before : ConnectionObservation)
    (fuel : Nat := 64) : IOAsync Unit := do
  let mut previous := before
  let mut advanced := false
  let mut stable := 0
  let mut rounds := 0
  while !(advanced && stable >= 3) && rounds < fuel do
    let _ ← captureDriver (ConnectionHandle.waitEstablished handle)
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
  liftIO (do
    ensure s!"{label}: receiver observed a new datagram within {fuel} bounded turns" advanced
    ensure s!"{label}: receiver observation settled after the FIN datagram" (stable >= 3))

/-- Accept the two already-seeded client streams on the server, pairing each accepted handle
with its opener by stream id. -/
private def acceptPairMatching (label : String) (serverConn : ConnectionHandle)
    (id1 id2 : Quic.StreamId) : IOAsync (StreamHandle × StreamHandle) := do
  let first ← mustDriver s!"{label} server accepts first stream"
    (ConnectionHandle.acceptStream serverConn)
  let second ← mustDriver s!"{label} server accepts second stream"
    (ConnectionHandle.acceptStream serverConn)
  if StreamHandle.streamId first == id1 && StreamHandle.streamId second == id2 then
    pure (first, second)
  else if StreamHandle.streamId first == id2 && StreamHandle.streamId second == id1 then
    pure (second, first)
  else
    throw (.userError s!"{label}: accepted stream ids do not match the opened pair")

/-! ## BYTE5 — readBytes exact ByteArray data/FIN, zero-byte non-consumption, mutation
isolation, reset terminal, and no `.stopped` read terminal -/

private def byte5Program : IOAsync Unit := do
  let files ← liftIO readCredentials
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let resetCode : Nat := 0x2343
  let stopCode : Nat := 0x3454

  -- Stream A: bounded data/FIN, zero-byte non-consumption, mutation isolation.
  let sA ← mustDriver "BYTE5 open client bidi stream A"
    (ConnectionHandle.openStream pair.client .bidi)
  expectOkUnit "BYTE5 writeBytes stream A payload resolves .ok ()"
    (StreamHandle.writeBytes sA (bytesOfBA "abcdefgh"))
  expectOkUnit "BYTE5 flush stream A resolves .ok ()" (StreamHandle.flush sA)
  let serverA ← mustDriver "BYTE5 server accepts stream A"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "BYTE5 accepted stream A id equals opener id"
    (StreamHandle.streamId sA) (StreamHandle.streamId serverA))
  let zeroRead ← captureDriver (StreamHandle.readBytes serverA 0)
  liftIO (do
    let _ ← expectBoundedReadBytesData
      "BYTE5 zero-byte readBytes returns empty data without FIN"
      0 ByteArray.empty false zeroRead
    pure ())
  let firstRead ← captureDriver (StreamHandle.readBytes serverA 4)
  let firstChunk ← match firstRead with
    | .ok (.data bytes fin) => do
        liftIO (do
          ensure "BYTE5 first bounded readBytes chunk length (4) is at most maxBytes (4)"
            (bytes.size ≤ 4)
          ensureByteArrayEq "BYTE5 first bounded readBytes returns exact abcd bytes"
            (bytesOfBA "abcd") bytes
          ensureEq "BYTE5 first bounded readBytes FIN is false" false fin)
        pure bytes
    | other =>
        throw (.userError
          s!"BYTE5 first bounded readBytes: expected .ok (.data abcd false), observed {readBytesResultText other}")
  let mutated := firstChunk.set! 0 (UInt8.ofNat 0x58)
  liftIO (do
    ensureEq "BYTE5 mutated returned copy differs at index 0 (0x58)"
      (some (UInt8.ofNat 0x58) : Option UInt8) (firstByte? mutated)
    ensureEq "BYTE5 original expected abcd retains a (0x61) at index 0"
      (some (UInt8.ofNat 0x61)) (firstByte? (bytesOfBA "abcd"))
    ensure "BYTE5 returned copy differs from the exact expected bytes at index 0"
      (mutated != bytesOfBA "abcd")
    ensureEq "BYTE5 caller still holds the mutated copy's first byte 0x58"
      (some (UInt8.ofNat 0x58)) (firstByte? mutated))
  let beforeFinA ← observationOf pair.serverConn
  expectOkUnit "BYTE5 finish stream A resolves .ok ()" (StreamHandle.finish sA)
  waitDatagramAdvanceAndSettle "BYTE5 stream A FIN" pair.serverConn beforeFinA
  let secondRead ← captureDriver (StreamHandle.readBytes serverA 4)
  let secondChunk ← match secondRead with
    | .ok (.data bytes fin) => do
        liftIO (do
          ensure "BYTE5 second bounded readBytes chunk length (4) is at most maxBytes (4)"
            (bytes.size ≤ 4)
          ensureByteArrayEq "BYTE5 second bounded readBytes returns exact efgh bytes"
            (bytesOfBA "efgh") bytes
          ensureEq "BYTE5 second bounded readBytes FIN is true" true fin)
        pure bytes
    | other =>
        throw (.userError
          s!"BYTE5 second bounded readBytes: expected .ok (.data efgh true), observed {readBytesResultText other}")
  let afterFinA ← captureDriver (StreamHandle.readBytes serverA 1)
  liftIO (do
    ensure "BYTE5 first and second data chunks concatenate to exact abcdefgh"
      (firstChunk ++ secondChunk == bytesOfBA "abcdefgh")
    ensure "BYTE5 later efgh chunk is unaffected by mutation of the earlier returned chunk"
      (secondChunk == bytesOfBA "efgh")
    match firstRead, secondRead with
    | .ok (.data _ firstFin), .ok (.data _ secondFin) =>
        ensure "BYTE5 FIN appears once and only on the last data chunk"
          (!firstFin && secondFin)
        ensureEq "BYTE5 first data chunk FIN is false" false firstFin
        ensureEq "BYTE5 second data chunk FIN is true" true secondFin
    | _, _ => throw (IO.userError "BYTE5 data/FIN bookkeeping observed non-data results")
    let _ ← expectBoundedReadBytesData
      "BYTE5 readBytes after FIN returns empty data without FIN"
      1 ByteArray.empty false afterFinA
    pure ())

  -- Stream R: sticky reset terminal through the ByteArray result.
  let sR ← mustDriver "BYTE5 open client bidi stream R"
    (ConnectionHandle.openStream pair.client .bidi)
  expectOkUnit "BYTE5 stream R writeBytes r resolves .ok ()"
    (StreamHandle.writeBytes sR (bytesOfBA "r"))
  expectOkUnit "BYTE5 stream R flush resolves .ok ()" (StreamHandle.flush sR)
  let serverR ← mustDriver "BYTE5 server accepts stream R"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "BYTE5 accepted stream R id equals opener id"
    (StreamHandle.streamId sR) (StreamHandle.streamId serverR))
  let rSeed ← captureDriver (StreamHandle.readBytes serverR 1)
  liftIO (expectReadBytesData "BYTE5 stream R server reads exact r without FIN"
    (bytesOfBA "r") false rSeed)
  expectOkUnit "BYTE5 stream R server reset resolves .ok ()"
    (StreamHandle.reset serverR resetCode)
  let resetFirst ← captureDriver (StreamHandle.readBytes sR 8)
  liftIO (expectReadBytesReset "BYTE5 stream R client readBytes resolves exact reset terminal"
    resetCode resetFirst)
  let resetSecond ← captureDriver (StreamHandle.readBytes sR 1)
  liftIO (expectReadBytesReset "BYTE5 stream R reset terminal is sticky on the next readBytes"
    resetCode resetSecond)

  -- Stream S: peer STOP_SENDING is send-side only; readBytes never yields .stopped.
  let sS ← mustDriver "BYTE5 open client bidi stream S"
    (ConnectionHandle.openStream pair.client .bidi)
  expectOkUnit "BYTE5 stream S writeBytes s resolves .ok ()"
    (StreamHandle.writeBytes sS (bytesOfBA "s"))
  expectOkUnit "BYTE5 stream S flush resolves .ok ()" (StreamHandle.flush sS)
  let serverS ← mustDriver "BYTE5 server accepts stream S"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "BYTE5 accepted stream S id equals opener id"
    (StreamHandle.streamId sS) (StreamHandle.streamId serverS))
  let sSeed ← captureDriver (StreamHandle.readBytes serverS 1)
  liftIO (expectReadBytesData "BYTE5 stream S server reads exact s without FIN"
    (bytesOfBA "s") false sSeed)
  expectOkUnit "BYTE5 stream S server writeBytes resp resolves .ok ()"
    (StreamHandle.writeBytes serverS (bytesOfBA "resp"))
  expectOkUnit "BYTE5 stream S server flush resolves .ok ()" (StreamHandle.flush serverS)
  expectOkUnit "BYTE5 stream S server finish resolves .ok ()" (StreamHandle.finish serverS)
  expectOkUnit "BYTE5 stream S server stopSending resolves .ok ()"
    (StreamHandle.stopSending serverS stopCode)
  let beforeS ← observationOf pair.client
  let mut previousS := beforeS
  let mut advancedS := false
  let mut stableS := 0
  let mut roundsS := 0
  while !(advancedS && stableS >= 3) && roundsS < 64 do
    let _ ← captureDriver (ConnectionHandle.waitEstablished pair.client)
    let currentS ← observationOf pair.client
    if currentS.datagramsReceived > beforeS.datagramsReceived then
      advancedS := true
    if advancedS then
      if currentS == previousS then
        stableS := stableS + 1
      else
        stableS := 0
    previousS := currentS
    roundsS := roundsS + 1
  liftIO (do
    ensure "BYTE5 stream S client received response+FIN and STOP_SENDING datagrams" advancedS
    ensure "BYTE5 stream S client observation settled after response+FIN and STOP_SENDING"
      (stableS >= 3))
  let respRead ← captureDriver (StreamHandle.readBytes sS 8)
  liftIO (expectReadBytesData
    "BYTE5 stream S client readBytes delivers exact resp with FIN after peer STOP_SENDING"
    (bytesOfBA "resp") true respRead)
  let respNext ← captureDriver (StreamHandle.readBytes sS 1)
  liftIO (expectReadBytesData "BYTE5 stream S readBytes after FIN returns empty data without FIN"
    ByteArray.empty false respNext)
  let stoppedWrite ← captureDriver (StreamHandle.writeBytes sS (bytesOfBA "x"))
  liftIO (ensureEq
    "BYTE5 stream S client writeBytes after peer STOP_SENDING refuses typed .streamStopped stopCode"
    (.error (.streamStopped stopCode) : Except DriverError Unit) stoppedWrite)
  teardown "BYTE5" hc pair

/-! ## BYTE6 — bounded readBytes splits chunks mid-chunk across chunk boundaries -/

private def byte6Program : IOAsync Unit := do
  let files ← liftIO readCredentials
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let s ← mustDriver "BYTE6 open client bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  expectOkUnit "BYTE6 client writeBytes seed resolves .ok ()"
    (StreamHandle.writeBytes s (bytesOfBA "seed"))
  expectOkUnit "BYTE6 client flush seed resolves .ok ()" (StreamHandle.flush s)
  let serverS ← mustDriver "BYTE6 server accepts client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "BYTE6 accepted stream id equals opener streamId"
    (StreamHandle.streamId s) (StreamHandle.streamId serverS))
  let seedRead ← captureDriver (StreamHandle.readBytes serverS 4)
  liftIO (expectReadBytesData "BYTE6 server readBytes seed returns exact seed without FIN"
    (bytesOfBA "seed") false seedRead)
  let ownedRes ← captureDriver
    (StreamHandle.writeOwned serverS #[bytesOfBA "abc", bytesOfBA "defghi", bytesOfBA "jkl"])
  liftIO (ensureEq "BYTE6 server writeOwned ordered chunks resolves exact .ok 12"
    (.ok 12 : Except DriverError Nat) ownedRes)
  let beforeServerFin ← observationOf pair.client
  expectOkUnit "BYTE6 server flush resolves .ok ()" (StreamHandle.flush serverS)
  expectOkUnit "BYTE6 server finish resolves .ok ()" (StreamHandle.finish serverS)
  waitDatagramAdvanceAndSettle "BYTE6 server FIN" pair.client beforeServerFin
  let zeroRead ← captureDriver (StreamHandle.readBytes s 0)
  liftIO (do
    let _ ← expectBoundedReadBytesData
      "BYTE6 client zero-byte readBytes returns empty data without FIN without consuming pending data"
      0 ByteArray.empty false zeroRead
    pure ())
  let r1 ← captureDriver (StreamHandle.readBytes s 2)
  let r2 ← captureDriver (StreamHandle.readBytes s 5)
  let r3 ← captureDriver (StreamHandle.readBytes s 7)
  let r4 ← captureDriver (StreamHandle.readBytes s 1)
  let (chunk1, fin1) ← liftIO (expectBoundedReadBytesData "BYTE6 bounded readBytes 2" 2
    (bytesOfBA "ab") false r1)
  let (chunk2, fin2) ← liftIO (expectBoundedReadBytesData "BYTE6 bounded readBytes 5" 5
    (bytesOfBA "cdefg") false r2)
  let (chunk3, fin3) ← liftIO (expectBoundedReadBytesData "BYTE6 bounded readBytes 7" 7
    (bytesOfBA "hijkl") true r3)
  let (chunk4, fin4) ← liftIO (expectBoundedReadBytesData "BYTE6 readBytes 1 after FIN" 1
    ByteArray.empty false r4)
  liftIO (do
    let observedData : List (ByteArray × Bool) := [(chunk1, fin1), (chunk2, fin2), (chunk3, fin3)]
    let expectedData : List (ByteArray × Bool) :=
      [(bytesOfBA "ab", false), (bytesOfBA "cdefg", false), (bytesOfBA "hijkl", true)]
    ensure "BYTE6 ordered data chunk list equals the exact expected list"
      (observedData == expectedData)
    ensure "BYTE6 every observed data chunk length is at most its maxBytes"
      (chunk1.size ≤ 2 && chunk2.size ≤ 5 && chunk3.size ≤ 7 && chunk4.size ≤ 1)
    ensure "BYTE6 FIN appears exactly once and only on the last data chunk"
      (!fin1 && !fin2 && fin3)
    ensure "BYTE6 read after FIN is .data empty false"
      (chunk4 == ByteArray.empty && !fin4))
  liftIO (validateByteChunks "BYTE6 bounded reads" (bytesOfBA "abcdefghijkl")
    [(chunk1, fin1), (chunk2, fin2), (chunk3, fin3)])
  teardown "BYTE6" hc pair

/-! ## BYTE7 — readBytes? cancel and deadline typed errors, no hook leak, usable stream -/

private def byte7Program : IOAsync Unit := do
  let files ← liftIO readCredentials
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let clock := LeanIn.Runtime.HarnessClock.clock hc

  -- Stream A: cancel with no consumption.
  let (clientA, serverA) ← openSeedAcceptedBidi "BYTE7 stream A" pair
  let hooks1 ← liftIO LeanIn.Runtime.Hooks.new
  let stop1 ← newStop
  let task1 ← spawnAsync
    (captureDriver (StreamHandle.readBytes? serverA 8 hooks1 clock stop1 none))
  let _ ← mustDriver "BYTE7 stream A stop-read turn 1"
    (ConnectionHandle.waitEstablished pair.serverConn)
  let _ ← mustDriver "BYTE7 stream A stop-read turn 2"
    (ConnectionHandle.waitEstablished pair.serverConn)
  fireStop stop1
  let result1 ← awaitAsync task1
  let closedA ← liftIO (StreamHandle.closed serverA)
  let pending1 ← liftIO (LeanIn.Runtime.pending hooks1)
  liftIO (do
    ensureEq "BYTE7 stream A cancelled readBytes? resolves exactly .error .cancelled"
      (.error (.cancelled : DriverError) : Except DriverError ReadBytesResult) result1
    ensure "BYTE7 stream A handle remains open after cancelled readBytes?" (!closedA)
    ensureEq "BYTE7 stream A no hooks registrations remain after cancelled readBytes?"
      (0 : Nat) pending1)
  let beforeUsable ← observationOf pair.serverConn
  expectOkUnit "BYTE7 stream A client writeBytes usable resolves .ok ()"
    (StreamHandle.writeBytes clientA (bytesOfBA "usable"))
  expectOkUnit "BYTE7 stream A client flush usable resolves .ok ()" (StreamHandle.flush clientA)
  expectOkUnit "BYTE7 stream A client finish usable resolves .ok ()" (StreamHandle.finish clientA)
  waitDatagramAdvanceAndSettle "BYTE7 stream A usable FIN" pair.serverConn beforeUsable
  let usableRead ← captureDriver (StreamHandle.readBytes serverA 8)
  liftIO (expectReadBytesData
    "BYTE7 stream A withdrawn wait consumed no bytes and delivers exact usable with FIN"
    (bytesOfBA "usable") true usableRead)
  let usableNext ← captureDriver (StreamHandle.readBytes serverA 1)
  liftIO (expectReadBytesData "BYTE7 stream A readBytes after FIN returns empty data without FIN"
    ByteArray.empty false usableNext)

  -- Stream B: deadline with no consumption.
  let (clientB, serverB) ← openSeedAcceptedBidi "BYTE7 stream B" pair
  let hooks2 ← liftIO LeanIn.Runtime.Hooks.new
  let stop2 ← newStop
  let deadline := some (Std.Time.Millisecond.Offset.ofNat 100)
  let pendingBaseline ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let nowBefore ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  let target := nowBefore + 100 * 1000000
  let task2 ← spawnAsync
    (captureDriver (StreamHandle.readBytes? serverB 8 hooks2 clock stop2 deadline))
  waitDeadlineArmed "BYTE7 stream B deadline" hc pair.serverConn pendingBaseline
  advanceTo "BYTE7 stream B deadline" hc target
  let result2 ← awaitAsync task2
  let closedB ← liftIO (StreamHandle.closed serverB)
  let pending2 ← liftIO (LeanIn.Runtime.pending hooks2)
  liftIO (do
    ensureEq "BYTE7 stream B expired readBytes? resolves exactly .error .deadline"
      (.error (.deadline : DriverError) : Except DriverError ReadBytesResult) result2
    ensure "BYTE7 stream B handle remains open after expired readBytes?" (!closedB)
    ensureEq "BYTE7 stream B no hooks registrations remain after expired readBytes?"
      (0 : Nat) pending2)
  let beforeAfterDeadline ← observationOf pair.serverConn
  expectOkUnit "BYTE7 stream B client writeBytes after-deadline resolves .ok ()"
    (StreamHandle.writeBytes clientB (bytesOfBA "after-deadline"))
  expectOkUnit "BYTE7 stream B client finish after-deadline resolves .ok ()"
    (StreamHandle.finish clientB)
  waitDatagramAdvanceAndSettle "BYTE7 stream B after-deadline FIN" pair.serverConn
    beforeAfterDeadline
  let stop3 ← newStop
  let afterDeadline ← captureDriver
    (StreamHandle.readBytes? serverB 16 hooks2 clock stop3 none)
  liftIO (expectReadBytesData
    "BYTE7 stream B after deadline readBytes? delivers exact after-deadline with FIN"
    (bytesOfBA "after-deadline") true afterDeadline)
  let afterDeadlineNext ← captureDriver
    (StreamHandle.readBytes? serverB 1 hooks2 clock stop3 none)
  let pending2After ← liftIO (LeanIn.Runtime.pending hooks2)
  liftIO (do
    expectReadBytesData "BYTE7 stream B readBytes? after FIN returns empty data without FIN"
      ByteArray.empty false afterDeadlineNext
    ensureEq "BYTE7 stream B no hooks registrations remain after later readBytes? calls"
      (0 : Nat) pending2After)
  teardown "BYTE7" hc pair

/-! ## BYTE8 — readView/readViewRecv? exact bytes, errors, timeouts; writeView exactness;
direct readBytes/readBytes? agreement -/

private def byte8Program : IOAsync Unit := do
  let files ← liftIO readCredentials
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let resetCode : Nat := 0x4565
  let recvFn ←
    match QuicDriver.readView.recv? with
    | some fn => pure fn
    | none => throw (.userError "BYTE8 readView.recv? is none")

  -- (1) Data/FIN and writeView exactness parity.
  let cV1 ← mustDriver "BYTE8 open view stream cV1"
    (ConnectionHandle.openStream pair.client .bidi)
  expectOkUnit "BYTE8 seed cV1 writeBytes resolves .ok ()"
    (StreamHandle.writeBytes cV1 (bytesOfBA "v"))
  expectOkUnit "BYTE8 seed cV1 flush resolves .ok ()" (StreamHandle.flush cV1)
  let cV2 ← mustDriver "BYTE8 open direct stream cV2"
    (ConnectionHandle.openStream pair.client .bidi)
  expectOkUnit "BYTE8 seed cV2 writeBytes resolves .ok ()"
    (StreamHandle.writeBytes cV2 (bytesOfBA "v"))
  expectOkUnit "BYTE8 seed cV2 flush resolves .ok ()" (StreamHandle.flush cV2)
  let idV1 := StreamHandle.streamId cV1
  let idV2 := StreamHandle.streamId cV2
  let (serverV1, serverV2) ← acceptPairMatching "BYTE8 view/direct pair" pair.serverConn idV1 idV2
  let seedV1 ← captureDriver (StreamHandle.readBytes serverV1 1)
  let seedV2 ← captureDriver (StreamHandle.readBytes serverV2 1)
  liftIO (do
    expectReadBytesData "BYTE8 server clears view seed with exact v" (bytesOfBA "v") false seedV1
    expectReadBytesData "BYTE8 server clears direct seed with exact v" (bytesOfBA "v") false seedV2)
  let responseV := bytesOfBA "view-data"
  let writeV1 ← captureDriver
    (LeanIn.Net.ConnectedStream.write QuicDriver.writeView serverV1 responseV)
  let writeV2 ← captureDriver
    (LeanIn.Net.ConnectedStream.write QuicDriver.writeView serverV2 responseV)
  liftIO (do
    ensureEq "BYTE8 writeView.write on view stream resolves exact .ok 9"
      (.ok 9 : Except DriverError Nat) writeV1
    ensureEq "BYTE8 writeView.write on direct stream resolves exact .ok 9"
      (.ok 9 : Except DriverError Nat) writeV2)
  expectOkUnit "BYTE8 writeView.flush on view stream resolves .ok ()"
    (LeanIn.Net.ConnectedStream.flush QuicDriver.writeView serverV1)
  expectOkUnit "BYTE8 writeView.flush on direct stream resolves .ok ()"
    (LeanIn.Net.ConnectedStream.flush QuicDriver.writeView serverV2)
  let beforeViewResp ← observationOf pair.client
  expectFinishOk "BYTE8 writeView.finish on view stream resolves .ok ()"
    (LeanIn.Net.ConnectedStream.finish QuicDriver.writeView serverV1)
  expectFinishOk "BYTE8 writeView.finish on direct stream resolves .ok ()"
    (LeanIn.Net.ConnectedStream.finish QuicDriver.writeView serverV2)
  waitDatagramAdvanceAndSettle "BYTE8 view/direct response FIN" pair.client beforeViewResp
  let viewRead1 ← captureDriver (LeanIn.Net.ConnectedStream.read QuicDriver.readView cV1 9)
  let viewBytes ←
    match viewRead1 with
    | .ok (some bytes) => do
        liftIO (ensureByteArrayEq
          "BYTE8 readView.read on cV1 returns exact view-data bytes"
          responseV bytes)
        pure bytes
    | other =>
        throw (.userError
          s!"BYTE8 readView.read on cV1: expected .ok (some view-data), observed {exceptOptBytesText other}")
  let viewEof ← captureDriver (LeanIn.Net.ConnectedStream.read QuicDriver.readView cV1 1)
  liftIO (expectOptBytesResult "BYTE8 readView.read at FIN resolves exactly .ok none"
    (.ok (none : Option ByteArray) : Except DriverError (Option ByteArray)) viewEof)
  let directRead1 ← captureDriver (StreamHandle.readBytes cV2 9)
  let directBytes ←
    match directRead1 with
    | .ok (.data bytes fin) => do
        liftIO (do
          ensureByteArrayEq "BYTE8 readBytes cV2 returns exact view-data bytes" responseV bytes
          ensureEq "BYTE8 readBytes cV2 carries FIN true" true fin)
        pure bytes
    | other =>
        throw (.userError
          s!"BYTE8 readBytes cV2: expected .ok (.data view-data true), observed {readBytesResultText other}")
  let directEof ← captureDriver (StreamHandle.readBytes cV2 1)
  liftIO (do
    expectReadBytesData "BYTE8 readBytes cV2 after FIN returns empty data without FIN"
      ByteArray.empty false directEof
    ensureByteArrayEq "BYTE8 view and direct response ByteArrays equal each other"
      viewBytes directBytes
    ensureByteArrayEq "BYTE8 view and direct responses equal the exact expected view-data bytes"
      responseV viewBytes)

  -- (2) readView.recv? cancel parity and hook cleanliness.
  let (clientM1, serverM1) ← openSeedAcceptedBidi "BYTE8 cancel view stream m1" pair
  let (clientM2, serverM2) ← openSeedAcceptedBidi "BYTE8 cancel direct stream m2" pair
  let hooksM1 ← liftIO LeanIn.Runtime.Hooks.new
  let hooksM2 ← liftIO LeanIn.Runtime.Hooks.new
  let stopMV ← newStop
  let stopMD ← newStop
  let viewCancelTask ← spawnAsync
    (captureDriver (recvFn hooksM1 clock serverM1 stopMV none))
  let directCancelTask ← spawnAsync
    (captureDriver (StreamHandle.readBytes? serverM2 8 hooksM2 clock stopMD none))
  let _ ← mustDriver "BYTE8 cancel-parity turn 1"
    (ConnectionHandle.waitEstablished pair.serverConn)
  let _ ← mustDriver "BYTE8 cancel-parity turn 2"
    (ConnectionHandle.waitEstablished pair.serverConn)
  fireStop stopMV
  fireStop stopMD
  let viewCancelled ← awaitAsync viewCancelTask
  let directCancelled ← awaitAsync directCancelTask
  let closedM1 ← liftIO (StreamHandle.closed serverM1)
  let closedM2 ← liftIO (StreamHandle.closed serverM2)
  let pendingM1 ← liftIO (LeanIn.Runtime.pending hooksM1)
  let pendingM2 ← liftIO (LeanIn.Runtime.pending hooksM2)
  liftIO (do
    expectOptOptBytesResult "BYTE8 cancelled readView.recv? resolves exactly .ok none"
      (.ok (none : Option (Option ByteArray)) :
        Except DriverError (Option (Option ByteArray))) viewCancelled
    ensureEq "BYTE8 cancelled readBytes? resolves exactly .error .cancelled"
      (.error (.cancelled : DriverError) : Except DriverError ReadBytesResult) directCancelled
    ensure "BYTE8 view race handle remains open after cancel" (!closedM1)
    ensure "BYTE8 direct race handle remains open after cancel" (!closedM2)
    ensureEq "BYTE8 view race no hooks registrations remain after cancel" (0 : Nat) pendingM1
    ensureEq "BYTE8 direct race no hooks registrations remain after cancel" (0 : Nat) pendingM2)
  let beforeRecvUsable ← observationOf pair.serverConn
  expectOkUnit "BYTE8 view stream client writeBytes recv-usable resolves .ok ()"
    (StreamHandle.writeBytes clientM1 (bytesOfBA "recv-usable"))
  expectOkUnit "BYTE8 view stream client finish recv-usable resolves .ok ()"
    (StreamHandle.finish clientM1)
  expectOkUnit "BYTE8 direct stream client writeBytes recv-usable resolves .ok ()"
    (StreamHandle.writeBytes clientM2 (bytesOfBA "recv-usable"))
  expectOkUnit "BYTE8 direct stream client finish recv-usable resolves .ok ()"
    (StreamHandle.finish clientM2)
  waitDatagramAdvanceAndSettle "BYTE8 recv-usable FIN" pair.serverConn beforeRecvUsable
  let stopMV2 ← newStop
  let recvUsableView ← captureDriver (recvFn hooksM1 clock serverM1 stopMV2 none)
  let recvUsableViewEof ← captureDriver (recvFn hooksM1 clock serverM1 stopMV2 none)
  let stopMD2 ← newStop
  let recvUsableDirect ← captureDriver
    (StreamHandle.readBytes? serverM2 16 hooksM2 clock stopMD2 none)
  let pendingM1After ← liftIO (LeanIn.Runtime.pending hooksM1)
  let pendingM2After ← liftIO (LeanIn.Runtime.pending hooksM2)
  liftIO (do
    expectOptOptBytesResult
      "BYTE8 readView.recv? after cancel delivers exact recv-usable data as some (some ...)"
      (.ok (some (some (bytesOfBA "recv-usable"))) :
        Except DriverError (Option (Option ByteArray))) recvUsableView
    expectOptOptBytesResult "BYTE8 readView.recv? at FIN resolves exactly .ok (some none)"
      (.ok (some (none : Option ByteArray)) :
        Except DriverError (Option (Option ByteArray))) recvUsableViewEof
    expectReadBytesData "BYTE8 readBytes? after cancel delivers exact recv-usable with FIN"
      (bytesOfBA "recv-usable") true recvUsableDirect
    ensureEq "BYTE8 no hooks registrations remain after later view recv?" (0 : Nat) pendingM1After
    ensureEq "BYTE8 no hooks registrations remain after later direct readBytes?"
      (0 : Nat) pendingM2After)

  teardown "BYTE8 pair 1" hc pair
  let pairD ← establishPair hc files idleMs
  settleEstablished pairD.client pairD.serverConn
  -- (3) readView.recv? deadline parity.
  let (clientD1, serverD1) ← openSeedAcceptedBidi "BYTE8 deadline view stream" pairD
  let (clientD2, serverD2) ← openSeedAcceptedBidi "BYTE8 deadline direct stream" pairD
  let hooksD1 ← liftIO LeanIn.Runtime.Hooks.new
  let hooksD2 ← liftIO LeanIn.Runtime.Hooks.new
  let stopD1 ← newStop
  let stopD2 ← newStop
  let deadline := some (Std.Time.Millisecond.Offset.ofNat 100)
  let pendingBaselineD ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let nowBeforeD ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  let targetD := nowBeforeD + 100 * 1000000
  let viewDeadlineTask ← spawnAsync
    (captureDriver (recvFn hooksD1 clock serverD1 stopD1 deadline))
  let directDeadlineTask ← spawnAsync
    (captureDriver (StreamHandle.readBytes? serverD2 16 hooksD2 clock stopD2 deadline))
  waitDeadlineArmed "BYTE8 deadline parity" hc pairD.serverConn pendingBaselineD
    (timers := 2)
  advanceTo "BYTE8 deadline parity" hc targetD
  let _ ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
  let viewDeadline ← awaitAsync viewDeadlineTask
  let directDeadline ← awaitAsync directDeadlineTask
  let closedD1 ← liftIO (StreamHandle.closed serverD1)
  let closedD2 ← liftIO (StreamHandle.closed serverD2)
  let pendingD1 ← liftIO (LeanIn.Runtime.pending hooksD1)
  let pendingD2 ← liftIO (LeanIn.Runtime.pending hooksD2)
  liftIO (do
    expectOptOptBytesResult "BYTE8 expired readView.recv? resolves exactly .error .deadline"
      (.error (.deadline : DriverError) :
        Except DriverError (Option (Option ByteArray))) viewDeadline
    ensureEq "BYTE8 expired readBytes? resolves exactly .error .deadline"
      (.error (.deadline : DriverError) : Except DriverError ReadBytesResult) directDeadline
    ensure "BYTE8 view deadline handle remains open" (!closedD1)
    ensure "BYTE8 direct deadline handle remains open" (!closedD2)
    ensureEq "BYTE8 view deadline no hooks registrations remain" (0 : Nat) pendingD1
    ensureEq "BYTE8 direct deadline no hooks registrations remain" (0 : Nat) pendingD2)
  let beforeDeadlineResp ← observationOf pairD.serverConn
  expectOkUnit "BYTE8 view deadline client writeBytes after-deadline resolves .ok ()"
    (StreamHandle.writeBytes clientD1 (bytesOfBA "after-deadline"))
  expectOkUnit "BYTE8 view deadline client finish after-deadline resolves .ok ()"
    (StreamHandle.finish clientD1)
  expectOkUnit "BYTE8 direct deadline client writeBytes after-deadline resolves .ok ()"
    (StreamHandle.writeBytes clientD2 (bytesOfBA "after-deadline"))
  expectOkUnit "BYTE8 direct deadline client finish after-deadline resolves .ok ()"
    (StreamHandle.finish clientD2)
  waitDatagramAdvanceAndSettle "BYTE8 after-deadline FIN" pairD.serverConn beforeDeadlineResp
  let stopD1b ← newStop
  let afterView ← captureDriver (recvFn hooksD1 clock serverD1 stopD1b none)
  let afterViewEof ← captureDriver (recvFn hooksD1 clock serverD1 stopD1b none)
  let stopD2b ← newStop
  let afterDirect ← captureDriver
    (StreamHandle.readBytes? serverD2 16 hooksD2 clock stopD2b none)
  let afterDirectNext ← captureDriver
    (StreamHandle.readBytes? serverD2 1 hooksD2 clock stopD2b none)
  let pendingD1After ← liftIO (LeanIn.Runtime.pending hooksD1)
  let pendingD2After ← liftIO (LeanIn.Runtime.pending hooksD2)
  liftIO (do
    expectOptOptBytesResult
      "BYTE8 readView.recv? after deadline delivers exact after-deadline data"
      (.ok (some (some (bytesOfBA "after-deadline"))) :
        Except DriverError (Option (Option ByteArray))) afterView
    expectOptOptBytesResult "BYTE8 readView.recv? after deadline at FIN resolves .ok (some none)"
      (.ok (some (none : Option ByteArray)) :
        Except DriverError (Option (Option ByteArray))) afterViewEof
    expectReadBytesData "BYTE8 readBytes? after deadline delivers exact after-deadline with FIN"
      (bytesOfBA "after-deadline") true afterDirect
    expectReadBytesData "BYTE8 readBytes? after deadline after FIN returns empty data without FIN"
      ByteArray.empty false afterDirectNext
    ensureEq "BYTE8 no hooks registrations remain after later view deadline reads"
      (0 : Nat) pendingD1After
    ensureEq "BYTE8 no hooks registrations remain after later direct deadline reads"
      (0 : Nat) pendingD2After)

  -- (4) Typed reset error through the view and direct read.
  let (clientE1, serverE1) ← openSeedAcceptedBidi "BYTE8 reset view stream" pairD
  let (clientE2, serverE2) ← openSeedAcceptedBidi "BYTE8 reset direct stream" pairD
  expectOkUnit "BYTE8 server reset view stream resolves .ok ()"
    (StreamHandle.reset serverE1 resetCode)
  expectOkUnit "BYTE8 server reset direct stream resolves .ok ()"
    (StreamHandle.reset serverE2 resetCode)
  let clientViewReset ← captureDriver
    (LeanIn.Net.ConnectedStream.read QuicDriver.readView clientE1 8)
  let clientDirectReset ← captureDriver (StreamHandle.readBytes clientE2 8)
  let hooksE ← liftIO LeanIn.Runtime.Hooks.new
  let stopE ← newStop
  let recvReset ← captureDriver (recvFn hooksE clock clientE1 stopE none)
  let pendingE ← liftIO (LeanIn.Runtime.pending hooksE)
  liftIO (do
    expectOptBytesResult
      "BYTE8 readView.read on reset stream resolves exactly .error (.streamReset resetCode)"
      (.error (.streamReset resetCode) : Except DriverError (Option ByteArray)) clientViewReset
    ensureEq "BYTE8 readBytes on parallel reset stream resolves exactly .ok (.reset resetCode)"
      (.ok (.reset resetCode) : Except DriverError ReadBytesResult) clientDirectReset
    expectOptOptBytesResult
      "BYTE8 readView.recv? on reset stream resolves exactly .error (.streamReset resetCode)"
      (.error (.streamReset resetCode) :
        Except DriverError (Option (Option ByteArray))) recvReset
    ensureEq "BYTE8 no hooks registrations remain after reset recv?" (0 : Nat) pendingE)
  let viewResetCode ←
    match clientViewReset with
    | .error (.streamReset code) => pure code
    | other =>
        throw (.userError
          s!"BYTE8 view reset result: expected .error (.streamReset ...), observed {exceptOptBytesText other}")
  let directResetCode ←
    match clientDirectReset with
    | .ok (.reset code) => pure code
    | other =>
        throw (.userError
          s!"BYTE8 direct reset result: expected .ok (.reset ...), observed {readBytesResultText other}")
  let recvResetCode ←
    match recvReset with
    | .error (.streamReset code) => pure code
    | other =>
        throw (.userError
          s!"BYTE8 recv? reset result: expected .error (.streamReset ...), observed {exceptOptOptBytesText other}")
  liftIO (do
    ensureEq "BYTE8 view and direct reset paths report the same reset code"
      viewResetCode directResetCode
    ensureEq "BYTE8 view and recv? reset paths report the same reset code"
      viewResetCode recvResetCode
    ensureEq "BYTE8 view reset code equals the exact resetCode" resetCode viewResetCode)
  teardown "BYTE8" hc pairD

/-! ## BYTE9 — legacy list read/read? match readBytes/readBytes? byte-for-byte -/

private def byte9Program : IOAsync Unit := do
  let files ← liftIO readCredentials
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let resetCode : Nat := 0x5676

  -- (1) Bounded data+FIN parity.
  let sBytes ← mustDriver "BYTE9 open readBytes stream sBytes"
    (ConnectionHandle.openStream pair.client .bidi)
  expectOkUnit "BYTE9 seed sBytes writeBytes s resolves .ok ()"
    (StreamHandle.writeBytes sBytes (bytesOfBA "s"))
  expectOkUnit "BYTE9 seed sBytes flush resolves .ok ()" (StreamHandle.flush sBytes)
  let sList ← mustDriver "BYTE9 open legacy read stream sList"
    (ConnectionHandle.openStream pair.client .bidi)
  expectOkUnit "BYTE9 seed sList writeBytes s resolves .ok ()"
    (StreamHandle.writeBytes sList (bytesOfBA "s"))
  expectOkUnit "BYTE9 seed sList flush resolves .ok ()" (StreamHandle.flush sList)
  let (srvBytes, srvList) ← acceptPairMatching "BYTE9 data parity"
    pair.serverConn (StreamHandle.streamId sBytes) (StreamHandle.streamId sList)
  liftIO (do
    ensureEq "BYTE9 server accepts sBytes stream id"
      (StreamHandle.streamId sBytes) (StreamHandle.streamId srvBytes)
    ensureEq "BYTE9 server accepts sList stream id"
      (StreamHandle.streamId sList) (StreamHandle.streamId srvList))
  let clearBytes ← captureDriver (StreamHandle.readBytes srvBytes 1)
  let clearList ← captureDriver (StreamHandle.readBytes srvList 1)
  liftIO (do
    expectReadBytesData "BYTE9 server clears sBytes seed with exact s" (bytesOfBA "s") false clearBytes
    expectReadBytesData "BYTE9 server clears sList seed with exact s" (bytesOfBA "s") false clearList)
  let ownedBytes ← captureDriver
    (StreamHandle.writeOwned srvBytes #[bytesOfBA "abcdef", bytesOfBA "ghij"])
  let ownedList ← captureDriver
    (StreamHandle.writeOwned srvList #[bytesOfBA "abcdef", bytesOfBA "ghij"])
  liftIO (do
    ensureEq "BYTE9 server writeOwned on sBytes resolves exact .ok 10"
      (.ok 10 : Except DriverError Nat) ownedBytes
    ensureEq "BYTE9 server writeOwned on sList resolves exact .ok 10"
      (.ok 10 : Except DriverError Nat) ownedList)
  expectOkUnit "BYTE9 server flush sBytes resolves .ok ()" (StreamHandle.flush srvBytes)
  expectOkUnit "BYTE9 server finish sBytes resolves .ok ()" (StreamHandle.finish srvBytes)
  expectOkUnit "BYTE9 server flush sList resolves .ok ()" (StreamHandle.flush srvList)
  expectOkUnit "BYTE9 server finish sList resolves .ok ()" (StreamHandle.finish srvList)
  let bytesChunks ← readBytesChunksUntilFin "BYTE9 client readBytes stream" sBytes 4 64
  let listChunks ← readListChunksUntilFin "BYTE9 client legacy read stream" sList 4 64
  let afterBytes ← captureDriver (StreamHandle.readBytes sBytes 1)
  let afterList ← captureDriver (StreamHandle.read sList 1)
  liftIO (do
    ensureEq "BYTE9 readBytes and legacy read chunk lists have the same length"
      bytesChunks.length listChunks.length
    ensure "BYTE9 readBytes and legacy read chunks agree byte-for-byte and FIN-for-FIN"
      (chunksAgree bytesChunks listChunks)
    let combinedBytes :=
      bytesChunks.foldl (fun acc (chunk : ByteArray × Bool) => acc ++ chunk.1) ByteArray.empty
    let combinedList :=
      listChunks.foldl (fun acc (chunk : Quic.Bytes × Bool) => acc ++ chunk.1) ([] : Quic.Bytes)
    ensureByteArrayEq "BYTE9 readBytes concatenation equals exact abcdefghij"
      (bytesOfBA "abcdefghij") combinedBytes
    ensureEq "BYTE9 legacy read concatenation equals exact abcdefghij"
      (bytesOf "abcdefghij") combinedList
    ensure "BYTE9 readBytes FIN appears once and only on the last chunk"
      (finOnceLast bytesChunks)
    ensure "BYTE9 legacy read FIN appears once and only on the last chunk"
      (finOnceLast listChunks)
    expectReadBytesData "BYTE9 readBytes after FIN returns exact empty data without FIN"
      ByteArray.empty false afterBytes
    expectReadExact "BYTE9 legacy read after FIN returns exact .data [] false"
      (.ok (ReadResult.data ([] : Quic.Bytes) false)) afterList)

  -- (2) Reset parity.
  let rBytes ← mustDriver "BYTE9 open readBytes reset stream"
    (ConnectionHandle.openStream pair.client .bidi)
  expectOkUnit "BYTE9 seed rBytes writeBytes s resolves .ok ()"
    (StreamHandle.writeBytes rBytes (bytesOfBA "s"))
  expectOkUnit "BYTE9 seed rBytes flush resolves .ok ()" (StreamHandle.flush rBytes)
  let rList ← mustDriver "BYTE9 open legacy reset stream"
    (ConnectionHandle.openStream pair.client .bidi)
  expectOkUnit "BYTE9 seed rList writeBytes s resolves .ok ()"
    (StreamHandle.writeBytes rList (bytesOfBA "s"))
  expectOkUnit "BYTE9 seed rList flush resolves .ok ()" (StreamHandle.flush rList)
  let (srvRBytes, srvRList) ← acceptPairMatching "BYTE9 reset parity"
    pair.serverConn (StreamHandle.streamId rBytes) (StreamHandle.streamId rList)
  let rClearBytes ← captureDriver (StreamHandle.readBytes srvRBytes 1)
  let rClearList ← captureDriver (StreamHandle.readBytes srvRList 1)
  liftIO (do
    expectReadBytesData "BYTE9 server clears rBytes seed with exact s" (bytesOfBA "s") false rClearBytes
    expectReadBytesData "BYTE9 server clears rList seed with exact s" (bytesOfBA "s") false rClearList)
  expectOkUnit "BYTE9 server reset rBytes resolves .ok ()" (StreamHandle.reset srvRBytes resetCode)
  expectOkUnit "BYTE9 server reset rList resolves .ok ()" (StreamHandle.reset srvRList resetCode)
  let bytesReset ← captureDriver (StreamHandle.readBytes rBytes 8)
  let listReset ← captureDriver (StreamHandle.read rList 8)
  liftIO (do
    expectReadBytesReset "BYTE9 readBytes reset stream returns exact .reset resetCode"
      resetCode bytesReset
    expectReadExact "BYTE9 legacy read reset stream returns exact .reset resetCode"
      (.ok (.reset resetCode) : Except DriverError ReadResult) listReset
    ensure "BYTE9 readBytes and legacy read reset constructors and codes agree"
      (match bytesReset, listReset with
       | .ok (.reset a), .ok (.reset b) => a == b
       | _, _ => false))

  teardown "BYTE9 pair 1" hc pair
  let pairQ ← establishPair hc files idleMs
  settleEstablished pairQ.client pairQ.serverConn
  -- (3) read? parity.
  let qBytes ← mustDriver "BYTE9 open readBytes? stream"
    (ConnectionHandle.openStream pairQ.client .bidi)
  expectOkUnit "BYTE9 seed qBytes writeBytes s resolves .ok ()"
    (StreamHandle.writeBytes qBytes (bytesOfBA "s"))
  expectOkUnit "BYTE9 seed qBytes flush resolves .ok ()" (StreamHandle.flush qBytes)
  let qList ← mustDriver "BYTE9 open legacy read? stream"
    (ConnectionHandle.openStream pairQ.client .bidi)
  expectOkUnit "BYTE9 seed qList writeBytes s resolves .ok ()"
    (StreamHandle.writeBytes qList (bytesOfBA "s"))
  expectOkUnit "BYTE9 seed qList flush resolves .ok ()" (StreamHandle.flush qList)
  let (srvQBytes, srvQList) ← acceptPairMatching "BYTE9 read? parity"
    pairQ.serverConn (StreamHandle.streamId qBytes) (StreamHandle.streamId qList)
  let qClearBytes ← captureDriver (StreamHandle.readBytes srvQBytes 1)
  let qClearList ← captureDriver (StreamHandle.readBytes srvQList 1)
  liftIO (do
    expectReadBytesData "BYTE9 server clears qBytes seed with exact s" (bytesOfBA "s") false qClearBytes
    expectReadBytesData "BYTE9 server clears qList seed with exact s" (bytesOfBA "s") false qClearList)
  let qOwnedBytes ← captureDriver
    (StreamHandle.writeOwned srvQBytes #[bytesOfBA "qdata"])
  let qOwnedList ← captureDriver
    (StreamHandle.writeOwned srvQList #[bytesOfBA "qdata"])
  liftIO (do
    ensureEq "BYTE9 server writeOwned qdata on qBytes resolves exact .ok 5"
      (.ok 5 : Except DriverError Nat) qOwnedBytes
    ensureEq "BYTE9 server writeOwned qdata on qList resolves exact .ok 5"
      (.ok 5 : Except DriverError Nat) qOwnedList)
  let beforeQFin ← observationOf pairQ.client
  expectOkUnit "BYTE9 server flush qBytes resolves .ok ()" (StreamHandle.flush srvQBytes)
  expectOkUnit "BYTE9 server finish qBytes resolves .ok ()" (StreamHandle.finish srvQBytes)
  expectOkUnit "BYTE9 server flush qList resolves .ok ()" (StreamHandle.flush srvQList)
  expectOkUnit "BYTE9 server finish qList resolves .ok ()" (StreamHandle.finish srvQList)
  waitDatagramAdvanceAndSettle "BYTE9 qdata FIN" pairQ.client beforeQFin
  let hooksQB ← liftIO LeanIn.Runtime.Hooks.new
  let stopQB ← newStop
  let hooksQL ← liftIO LeanIn.Runtime.Hooks.new
  let stopQL ← newStop
  let readBytesQ ← captureDriver
    (StreamHandle.readBytes? qBytes 8 hooksQB clock stopQB none)
  let readListQ ← captureDriver
    (StreamHandle.read? qList 8 hooksQL clock stopQL none)
  let pendingQB ← liftIO (LeanIn.Runtime.pending hooksQB)
  let pendingQL ← liftIO (LeanIn.Runtime.pending hooksQL)
  liftIO (do
    expectReadBytesData "BYTE9 readBytes? returns exact qdata with FIN"
      (bytesOfBA "qdata") true readBytesQ
    expectReadExact "BYTE9 legacy read? returns exact .data qdata true"
      (.ok (ReadResult.data (bytesOf "qdata") true) : Except DriverError ReadResult) readListQ)
  let qBytesPair ←
    match readBytesQ with
    | .ok (.data bytes fin) => pure (bytes, fin)
    | other =>
        throw (.userError
          s!"BYTE9 readBytes? result: expected .ok (.data qdata true), observed {readBytesResultText other}")
  let qListPair ←
    match readListQ with
    | .ok (.data list fin) => pure (list, fin)
    | other =>
        throw (.userError
          s!"BYTE9 read? result: expected .ok (.data qdata true), observed {readResultText other}")
  liftIO (do
    ensure "BYTE9 readBytes? and legacy read? byte lists and FIN flags equal"
      (qBytesPair.1.toList == qListPair.1 && qBytesPair.2 == qListPair.2)
    ensureEq "BYTE9 no hooks registrations remain after readBytes?" (0 : Nat) pendingQB
    ensureEq "BYTE9 no hooks registrations remain after legacy read?" (0 : Nat) pendingQL)
  teardown "BYTE9" hc pairQ

def group : CheckGroup :=
  { name := "contract/drv-byte2"
    cases := []
    ioCases :=
      [ checkIO "BYTE5 readBytes delivers exact ByteArray chunks with FIN, zero-byte non-consumption, caller mutation isolation, reset terminal, and no stopped read terminal"
          (runScenario "BYTE5" byte5Program),
        checkIO "BYTE6 bounded readBytes splits chunks mid-chunk across chunk boundaries and delivers the exact ordered ByteArray suffix and FIN"
          (runScenario "BYTE6" byte6Program),
        checkIO "BYTE7 readBytes? cancel and deadline resolve typed errors with withdrawn pending reads, no hook leak, and a usable stream"
          (runScenario "BYTE7" byte7Program),
        checkIO "BYTE8 readView and readViewRecv? return exact ByteArray bytes and typed errors and timeouts, writeView writes exact bytes via writeBytes, and direct readBytes/readBytes? agree"
          (runScenario "BYTE8" byte8Program),
        checkIO "BYTE9 legacy list read and read? match readBytes and readBytes? byte-for-byte across data, FIN and reset sequences"
          (runScenario "BYTE9" byte9Program) ] }

end ByteRead
end Contracts
end QuicDriverCheck
