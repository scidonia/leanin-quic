import Check
import QuicTls
import Tls.Handshake
import Std.Async.TCP
import Std.Async.Timer

/-!
# Independent-peer handshake behavior

Behavior contracts driving `QuicTls.adapter` against the independent OpenSSL 3.5 QUIC-TLS peer
fixture over loopback TCP framing. Each group reads its peer ports and reference values from the
environment, fails on a missing or malformed variable, and compares completion fields, traffic
secrets, message streams, extension 0x39 payloads, verification refusals, and post-handshake
KeyUpdate injection against the peer's own `key=value` reports and keylog.
-/

namespace QuicTlsCheck
namespace Contracts
namespace Peer

open QuicTls
open QuicTlsCheck

/-! ## Environment, IO, and byte helpers -/

private def requireEnv (name : String) : IO String := do
  match ← IO.getEnv name with
  | some value =>
      if value.isEmpty then
        throw (IO.userError s!"required environment variable {name} is empty")
      else
        pure value
  | none => throw (IO.userError s!"required environment variable {name} is missing")

private def requirePort (envName : String) : IO UInt16 := do
  let text ← requireEnv envName
  match text.toNat? with
  | none => throw (IO.userError s!"{envName} is not a port number: {text}")
  | some number =>
      if number < 1 || number > 65535 then
        throw (IO.userError s!"{envName} is out of range: {text}")
      else
        pure (UInt16.ofNat number)

private def requireAlertUInt8 (envName : String) : IO UInt8 := do
  let text ← requireEnv envName
  match text.toNat? with
  | none => throw (IO.userError s!"{envName} is not a decimal alert code: {text}")
  | some number =>
      if number < 1 || number > 255 then
        throw (IO.userError s!"{envName} is not an alert code: {text}")
      else
        pure (UInt8.ofNat number)

private def requireAlertOption (envName : String) : IO (Option UInt8) := do
  let text ← requireEnv envName
  if text == "none" then
    pure none
  else
    match text.toNat? with
    | none => throw (IO.userError s!"{envName} is not a decimal alert code or none: {text}")
    | some number =>
        if number < 1 || number > 255 then
          throw (IO.userError s!"{envName} is not an alert code: {text}")
        else
          pure (some (UInt8.ofNat number))

private def ioCheck (action : IO Unit) : IO (Except String Unit) := do
  try
    action
    pure (.ok ())
  catch error =>
    pure (.error (toString error))

private def captureIOError {α : Type} (action : IO α) : IO (Option String) := do
  try
    let _ ← action
    pure none
  catch error =>
    pure (some (toString error))

private def ensure (condition : Bool) (message : String) : IO Unit :=
  if condition then pure () else throw (IO.userError message)

private def ensureEq [BEq α] [Repr α] (what : String) (expected observed : α) :
    IO Unit := do
  if expected == observed then
    pure ()
  else
    throw (IO.userError s!"{what}: expected {reprStr expected}, observed {reprStr observed}")

private def requirePure {α : Type} : Except String α → IO α
  | .ok value => pure value
  | .error message => throw (IO.userError message)

private def containsSubstring (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

private def asciiBytes (s : String) : Quic.Bytes := s.toUTF8.toList

private def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def decodeHex (text : String) : Except String ByteArray := do
  let rec go : List Char → List UInt8 → Except String (List UInt8)
    | [], accumulator => pure accumulator.reverse
    | [_], _ => throw s!"hex string has an odd character count: {text}"
    | high :: low :: rest, accumulator =>
        match hexValue high, hexValue low with
        | some h, some l => go rest (UInt8.ofNat (h * 16 + l) :: accumulator)
        | _, _ => throw s!"hex string carries a non-hex character: {text}"
  let bytes ← go text.toList []
  pure (ByteArray.mk bytes.toArray)

private def decodeHexList (texts : List String) : Except String (List ByteArray) :=
  match texts with
  | [] => pure []
  | text :: rest => do
      let head ← decodeHex text
      let tail ← decodeHexList rest
      pure (head :: tail)

/-! ## Loopback wire framing -/

private structure Wire where
  client : Std.Async.TCP.Socket.Client
  buffer : IO.Ref ByteArray

private def peerDeadline : Std.Time.Millisecond.Offset := 10000
private def socketChunk : UInt64 := 65536

private def withinDeadline (step : Std.Async.Async Unit) : IO Unit := do
  let attempt : Std.Async.Async (Option Unit) := do
    step
    pure (some ())
  let expiry : Std.Async.Async (Option Unit) := do
    Std.Async.sleep peerDeadline
    pure none
  match ← (Std.Async.Async.race attempt expiry).block with
  | some _ => pure ()
  | none => throw (IO.userError "the peer did not answer within the deadline")

private def receiveBounded (client : Std.Async.TCP.Socket.Client) :
    IO (Option ByteArray) := do
  let attempt : Std.Async.Async (Option (Option ByteArray)) := do
    let bytes ← Std.Async.TCP.Socket.Client.recv? client socketChunk
    pure (some bytes)
  let expiry : Std.Async.Async (Option (Option ByteArray)) := do
    Std.Async.sleep peerDeadline
    pure none
  match ← (Std.Async.Async.race attempt expiry).block with
  | some bytes => pure bytes
  | none => throw (IO.userError "the peer sent nothing before the deadline")

private def sendBounded (client : Std.Async.TCP.Socket.Client) (bytes : ByteArray) : IO Unit := do
  let attempt : Std.Async.Async (Option Unit) := do
    Std.Async.TCP.Socket.Client.send client bytes
    pure (some ())
  let expiry : Std.Async.Async (Option Unit) := do
    Std.Async.sleep peerDeadline
    pure none
  match ← (Std.Async.Async.race attempt expiry).block with
  | some _ => pure ()
  | none => throw (IO.userError "the peer did not accept bytes before the deadline")

private def connectWire (port : UInt16) : IO Wire := do
  let client ← Std.Async.TCP.Socket.Client.mk
  let addr : Std.Net.SocketAddress :=
    .v4 { addr := Std.Net.IPv4Addr.ofParts 127 0 0 1, port := port }
  withinDeadline (Std.Async.TCP.Socket.Client.connect client addr)
  let buffer ← IO.mkRef (ByteArray.empty : ByteArray)
  pure { client := client, buffer := buffer }

private def withWirePort {α : Type} (envName : String) (_what : String)
    (body : Wire → IO α) : IO α := do
  let port ← requirePort envName
  let wire ← connectWire port
  try
    body wire
  finally
    try withinDeadline (Std.Async.TCP.Socket.Client.shutdown wire.client) catch _ => pure ()

private def frameBytes (kind : Char) (phase : UInt8) (payload : ByteArray) : ByteArray :=
  let length := payload.size
  let header := ByteArray.mk #[
    UInt8.ofNat kind.toNat,
    phase,
    UInt8.ofNat ((length / 16777216) % 256),
    UInt8.ofNat ((length / 65536) % 256),
    UInt8.ofNat ((length / 256) % 256),
    UInt8.ofNat (length % 256)]
  header ++ payload

private def wireSend (wire : Wire) (kind : Char) (phase : UInt8 := 0)
    (payload : ByteArray := ByteArray.empty) : IO Unit := do
  sendBounded wire.client (frameBytes kind phase payload)

private structure Frame where
  kind : Char
  phase : UInt8
  payload : ByteArray

private partial def readFrame (wire : Wire) (fuel : Nat) : IO (Option Frame) := do
  if fuel == 0 then
    throw (IO.userError "the peer sent an unterminated frame")
  let buffer ← wire.buffer.get
  if buffer.size >= 6 then
    let kind := Char.ofNat (buffer.get! 0).toNat
    let phase := buffer.get! 1
    let length := (buffer.get! 2).toNat * 16777216 + (buffer.get! 3).toNat * 65536 +
      (buffer.get! 4).toNat * 256 + (buffer.get! 5).toNat
    if buffer.size >= 6 + length then
      let payload := buffer.extract 6 (6 + length)
      wire.buffer.set (buffer.extract (6 + length) buffer.size)
      pure (some { kind := kind, phase := phase, payload := payload })
    else
      match ← receiveBounded wire.client with
      | none =>
          if buffer.isEmpty then pure none
          else throw (IO.userError "the peer closed the connection mid-frame")
      | some chunk =>
          wire.buffer.set (buffer ++ chunk)
          readFrame wire (fuel - 1)
  else
    match ← receiveBounded wire.client with
    | none =>
        if buffer.isEmpty then pure none
        else throw (IO.userError "the peer closed the connection mid-frame header")
    | some chunk =>
        wire.buffer.set (buffer ++ chunk)
        readFrame wire (fuel - 1)

/-! ## Report keys and parsed values -/

private def joinWith (separator : String) : List String → String
  | [] => ""
  | [value] => value
  | value :: rest => value ++ separator ++ joinWith separator rest

private def decodeReport (payload : ByteArray) : Except String (String × String) := do
  let text ← match String.fromUTF8? payload with
    | some text => pure text
    | none => throw "the peer sent a report line that is not valid UTF-8"
  match text.splitOn "=" with
  | key :: rest =>
      if rest.isEmpty then throw s!"the peer report has no '=': {text}"
      else pure (key, joinWith "=" rest)
  | [] => throw "the peer sent an empty report line"

private def reportFirst (reports : List (String × String)) (key : String) : Option String :=
  match reports.find? (fun entry => entry.1 == key) with
  | some entry => some entry.2
  | none => none

private def reportAll (reports : List (String × String)) (key : String) : List String :=
  reports.filterMap (fun entry => if entry.1 == key then some entry.2 else none)

private def reportBytes (reports : List (String × String)) (key : String) :
    Except String ByteArray :=
  decodeHex ((reportFirst reports key).getD "")

private def reportBytesRequired (what : String) (reports : List (String × String))
    (key : String) : Except String ByteArray := do
  match reportFirst reports key with
  | none => throw s!"{what}: the peer report has no {key}"
  | some text => decodeHex text

private def ensureReportEq (what key expected : String)
    (reports : List (String × String)) : IO Unit := do
  match reportFirst reports key with
  | none => throw (IO.userError s!"{what}: the peer report has no {key}")
  | some value =>
      if value != expected then
        throw (IO.userError s!"{what}: peer reported {key}={value}, expected {expected}")

private def parseMessageLogEntry (text : String) : Except String (Nat × Nat × Nat) := do
  match text.splitOn ":" with
  | [phaseText, typeText, lengthText] =>
      match phaseText.toNat?, typeText.toNat?, lengthText.toNat? with
      | some phase, some msgType, some length => pure (phase, msgType, length)
      | _, _, _ => throw s!"unparsable peer message record {text}"
  | _ => throw s!"unparsable peer message record {text}"

private def parseMessageLogEntries (entries : List String)
    (accumulator : List (Nat × Nat × Nat)) : Except String (List (Nat × Nat × Nat)) := do
  match entries with
  | [] => pure accumulator
  | entry :: rest => do
      let parsed ← parseMessageLogEntry entry
      parseMessageLogEntries rest (accumulator ++ [parsed])

private def reportMessageLog (reports : List (String × String)) (key : String) :
    Except String (List (Nat × Nat × Nat)) :=
  parseMessageLogEntries (reportAll reports key) []

/-! ## TLSHandshake message stream parsing -/

private partial def parseHandshakeStreamAt (phase : Nat) (bytes : ByteArray) (offset : Nat)
    (accumulator : List (Nat × Nat × Nat)) : Except String (List (Nat × Nat × Nat)) :=
  if offset == bytes.size then
    pure accumulator
  else if bytes.size - offset < 4 then
    throw s!"phase {phase}: {bytes.size - offset} trailing byte(s) do not complete a TLS handshake header"
  else
    let messageType := (bytes.get! offset).toNat
    let length := (bytes.get! (offset + 1)).toNat * 65536 +
      (bytes.get! (offset + 2)).toNat * 256 + (bytes.get! (offset + 3)).toNat
    if offset + 4 + length > bytes.size then
      throw s!"phase {phase}: declared message length {length} exceeds the {bytes.size - offset - 4} remaining byte(s)"
    else
      parseHandshakeStreamAt phase bytes (offset + 4 + length)
        (accumulator ++ [(phase, messageType, length)])

private def parseHandshakeStream (phase : Nat) (bytes : ByteArray) :
    Except String (List (Nat × Nat × Nat)) :=
  parseHandshakeStreamAt phase bytes 0 []

private def phaseTag : Quic.TlsPhase → UInt8
  | .plaintext => 0
  | .early => 1
  | .handshake => 2
  | .application => 3

private def phaseOfTag? : UInt8 → Option Quic.TlsPhase
  | 0 => some .plaintext
  | 1 => some .early
  | 2 => some .handshake
  | 3 => some .application
  | _ => none

private def phaseNum : Quic.TlsPhase → Nat
  | .plaintext => 0
  | .early => 1
  | .handshake => 2
  | .application => 3

private def phaseOrder : List Quic.TlsPhase :=
  [.plaintext, .early, .handshake, .application]

private def bytesOf (bytes : Quic.Bytes) : ByteArray :=
  ByteArray.mk bytes.toArray

private def eventsOutputs (events : List Quic.HandshakeEvent) :
    List (Quic.TlsPhase × ByteArray) :=
  events.filterMap (fun event =>
    match event with
    | .output phase bytes => some (phase, bytesOf bytes)
    | _ => none)

private def eventsSecrets (events : List Quic.HandshakeEvent) :
    List Quic.TrafficSecret :=
  events.filterMap (fun event =>
    match event with
    | .secret secret => some secret
    | _ => none)

private def eventsCompletes (events : List Quic.HandshakeEvent) :
    List Quic.HandshakeComplete :=
  events.filterMap (fun event =>
    match event with
    | .complete complete => some complete
    | _ => none)

private def concatByPhase (outputs : List (Quic.TlsPhase × ByteArray))
    (phase : Quic.TlsPhase) : ByteArray :=
  (outputs.filterMap (fun pair =>
      if pair.1 == phase then some pair.2 else none))
    |>.foldl ByteArray.append ByteArray.empty

private partial def parseOutputsLoop (phases : List Quic.TlsPhase)
    (outputs : List (Quic.TlsPhase × ByteArray)) (accumulator : List (Nat × Nat × Nat)) :
    Except String (List (Nat × Nat × Nat)) := do
  match phases with
  | [] => pure accumulator
  | phase :: rest =>
      let joined := concatByPhase outputs phase
      if joined.isEmpty then
        parseOutputsLoop rest outputs accumulator
      else do
        let messages ← parseHandshakeStream (phaseNum phase) joined
        parseOutputsLoop rest outputs (accumulator ++ messages)

private def parseOutputsByPhase (events : List Quic.HandshakeEvent) :
    Except String (List (Nat × Nat × Nat)) :=
  parseOutputsLoop phaseOrder (eventsOutputs events) []

private def checkOutputChunks (what : String) (events : List Quic.HandshakeEvent) :
    Except String (List (Nat × Nat × Nat)) := do
  let chunks := eventsOutputs events
  if chunks.isEmpty then
    throw s!"{what}: no output chunk was drained"
  for (_, bytes) in chunks do
    if bytes.isEmpty then
      throw s!"{what}: an output chunk was empty"
    let first := bytes.get! 0
    if first == 0x15 || first == 0x16 then
      throw s!"{what}: an output chunk began with TLS record byte {first.toNat}, not a TLSHandshake message"
  let messages ← parseOutputsByPhase events
  for (_, messageType, _) in messages do
    if messageType == 21 || messageType == 22 then
      throw s!"{what}: drained output parsed as an alert or record-header byte sequence (type {messageType})"
  pure messages

private def checkValidOutputsNoAlert (what : String) (events : List Quic.HandshakeEvent) :
    Except String (List (Nat × Nat × Nat)) := do
  let messages ← checkOutputChunks what events
  if messages.isEmpty then
    throw s!"{what}: drained output parsed to no TLSHandshake message"
  for (phase, _, _) in messages do
    if phase == 3 then
      throw s!"{what}: drained output carried an application-phase message"
  pure messages

private def checkOutputsMatchPeer (what : String) (events : List Quic.HandshakeEvent)
    (reports : List (String × String)) : Except String Unit := do
  let parsed ← checkOutputChunks what events
  if reportFirst reports "rx_frame_ok" != some "1" then
    throw s!"{what}: the peer reported rx_frame_ok={(reportFirst reports "rx_frame_ok").getD "missing"}, expected 1"
  let peerMessages ← reportMessageLog reports "rx_msg"
  if parsed != peerMessages then
    throw s!"{what}: driver parsed output stream {reprStr parsed}, peer parsed {reprStr peerMessages}"
  let outputs := eventsOutputs events
  for phase in phaseOrder do
    let key := s!"rx_bytes_{phaseNum phase}"
    let peerBytes ← reportBytesRequired what reports key
    let mine := concatByPhase outputs phase
    if mine.toList != peerBytes.toList then
      throw s!"{what}: phase {phaseNum phase} output bytes did not equal peer received bytes"

private def checkSingleComplete (what : String) (events : List Quic.HandshakeEvent) :
    Except String Quic.HandshakeComplete := do
  match eventsCompletes events with
  | [complete] => pure complete
  | [] => throw s!"{what}: no Event.complete was drained"
  | completes => throw s!"{what}: expected one Event.complete, got {completes.length}"

/-! ## Adapter pump over the wire -/

private structure Audit where
  events : List Quic.HandshakeEvent
  reports : List (String × String)
  refusal : Option QuicTls.Error
  completed : Bool
  peerComplete : Bool
  peerFailed : Bool
  peerClosed : Bool
  stuck : Bool
  stuckReason : String

private structure PumpRefs where
  events : IO.Ref (List Quic.HandshakeEvent)
  reports : IO.Ref (List (String × String))
  finished : IO.Ref Bool
  pending : IO.Ref ByteArray
  refusal : IO.Ref (Option QuicTls.Error)

private partial def scanFinished (bytes : ByteArray) (offset : Nat) (found : Bool) :
    ByteArray × Bool :=
  if bytes.size - offset < 4 then
    (bytes.extract offset bytes.size, found)
  else
    let messageType := (bytes.get! offset).toNat
    let length := (bytes.get! (offset + 1)).toNat * 65536 +
      (bytes.get! (offset + 2)).toNat * 256 + (bytes.get! (offset + 3)).toNat
    if bytes.size - offset < 4 + length then
      (bytes.extract offset bytes.size, found)
    else
      scanFinished bytes (offset + 4 + length) (found || messageType == 20)

private def notePeerHandshakeBytes (refs : PumpRefs) (payload : ByteArray) : IO Unit := do
  let pending ← refs.pending.get
  let combined := pending ++ payload
  let (rest, found) := scanFinished combined 0 false
  refs.pending.set rest
  if found then
    refs.finished.set true

private def sendOutputs (wire : Wire) (events : List Quic.HandshakeEvent) : IO Unit := do
  for event in events do
    match event with
    | .output phase bytes =>
        if !bytes.isEmpty then
          wireSend wire 'M' (phaseTag phase) (bytesOf bytes)
    | _ => pure ()

private def appendEvents (what : String) (refs : PumpRefs)
    (newEvents : List Quic.HandshakeEvent) : IO Unit := do
  if !(eventsCompletes newEvents).isEmpty then
    let seen ← refs.finished.get
    if !seen then
      throw (IO.userError s!"{what}: adapter emitted Event.complete before the peer's handshake Finished was fed")
  let current ← refs.events.get
  refs.events.set (current ++ newEvents)

private def buildAudit (refs : PumpRefs) (peerClosed stuck : Bool) (stuckReason : String) :
    IO Audit := do
  let events ← refs.events.get
  let reports ← refs.reports.get
  let refusal ← refs.refusal.get
  pure {
    events := events
    reports := reports
    refusal := refusal
    completed := !(eventsCompletes events).isEmpty
    peerComplete := reportFirst reports "complete" == some "1"
    peerFailed := reportFirst reports "failed" == some "1"
    peerClosed := peerClosed
    stuck := stuck
    stuckReason := stuckReason
  }

private partial def readTurn (wire : Wire) (session : Session) (refs : PumpRefs)
    (fuel : Nat) : IO Bool := do
  if fuel == 0 then
    throw (IO.userError "the peer sent an unterminated turn")
  match ← readFrame wire 100000 with
  | none => pure true
  | some frame =>
      if frame.kind == 'M' then
        match phaseOfTag? frame.phase with
        | none => throw (IO.userError s!"the peer sent an unknown phase tag {frame.phase.toNat}")
        | some phase => do
            if frame.phase.toNat == 2 then
              notePeerHandshakeBytes refs frame.payload
            match ← refs.refusal.get with
            | some _ => readTurn wire session refs (fuel - 1)
            | none =>
                match ← adapter.feed session phase frame.payload.toList with
                | .error error => do
                    refs.refusal.set (some error)
                    readTurn wire session refs (fuel - 1)
                | .ok newEvents => do
                    appendEvents "handshake" refs newEvents
                    sendOutputs wire newEvents
                    readTurn wire session refs (fuel - 1)
      else if frame.kind == 'R' then
        match decodeReport frame.payload with
        | .error message => throw (IO.userError message)
        | .ok pair => do
            let current ← refs.reports.get
            refs.reports.set (current ++ [pair])
            readTurn wire session refs (fuel - 1)
      else if frame.kind == 'W' then
        pure false
      else
        throw (IO.userError s!"the peer sent an unexpected frame kind '{frame.kind}'")

private partial def runTurns (wire : Wire) (session : Session) (refs : PumpRefs)
    (fuel : Nat) : IO Audit := do
  if fuel == 0 then
    buildAudit refs false true "the handshake did not complete within its turn bound"
  else do
    refs.reports.set []
    wireSend wire 'F' 0 ByteArray.empty
    let peerClosed ← readTurn wire session refs 4096
    if peerClosed then
      buildAudit refs true false ""
    else do
      let reports ← refs.reports.get
      let events ← refs.events.get
      let refusal ← refs.refusal.get
      let completed := !(eventsCompletes events).isEmpty
      let peerComplete := reportFirst reports "complete" == some "1"
      let peerFailed := reportFirst reports "failed" == some "1"
      if refusal.isSome || peerFailed || (completed && peerComplete) then
        buildAudit refs false false ""
      else
        runTurns wire session refs (fuel - 1)

private def pumpHandshake (wire : Wire) (session : Session)
    (initialEvents : List Quic.HandshakeEvent) : IO Audit := do
  let refs : PumpRefs := {
    events := ← IO.mkRef ([] : List Quic.HandshakeEvent)
    reports := ← IO.mkRef ([] : List (String × String))
    finished := ← IO.mkRef false
    pending := ← IO.mkRef (ByteArray.empty : ByteArray)
    refusal := ← IO.mkRef (none : Option QuicTls.Error)
  }
  appendEvents "start" refs initialEvents
  sendOutputs wire initialEvents
  runTurns wire session refs 32

private def withPumped (config : QuicTls.Config) (wire : Wire)
    (body : Session → Audit → IO Unit) : IO Unit := do
  match ← adapter.start config with
  | .error error =>
      throw (IO.userError s!"adapter.start refused valid config: {reprStr error}")
  | .ok (session, initialEvents) =>
      try
        let audit ← pumpHandshake wire session initialEvents
        body session audit
      finally
        adapter.free session

private def completeOf (what : String) (audit : Audit) : IO Quic.HandshakeComplete := do
  ensure (audit.refusal.isNone)
    s!"{what}: unexpected refusal {reprStr audit.refusal}"
  ensure (!audit.stuck) s!"{what}: {audit.stuckReason}"
  ensure (!audit.peerClosed) s!"{what}: the peer closed the connection before completion"
  ensure audit.completed s!"{what}: the adapter never reported completion"
  ensure audit.peerComplete s!"{what}: the peer never reported completion"
  requirePure (checkSingleComplete what audit.events)

/-! ## Shared configuration and expectation helpers -/

private def nonemptyTp : Quic.TransportParameters :=
  { maxIdleTimeout := some ⟨100, by decide⟩
    disableActiveMigration := true }

private def clientConfig (caFile : String) (host : String := "localhost")
    (alpn : List Quic.Bytes := [asciiBytes "h3"])
    (tp : Quic.TransportParameters := nonemptyTp)
    (suites : List Quic.CipherSuite := Quic.allowedCipherSuites) : QuicTls.Config :=
  { binding := { role := .client
                 localTransportParameters := tp
                 offeredCipherSuites := suites
                 alpnProtocols := alpn }
    host := host
    caFile := some caFile }

private def serverConfig (caFile serverCert serverKey : String) : QuicTls.Config :=
  { binding := { role := .server
                 localTransportParameters := nonemptyTp
                 alpnProtocols := [asciiBytes "h3", asciiBytes "h2"] }
    host := ""
    caFile := some caFile
    serverCertFile := some serverCert
    serverKeyFile := some serverKey }

private def localTpPayload (config : QuicTls.Config) : IO Quic.Bytes := do
  match Quic.makeHandshakeConfig config.binding with
  | .error error =>
      throw (IO.userError s!"handshakeConfig refused the configured local transport parameters: {reprStr error}")
  | .ok seam =>
      match seam.localTransportParameters with
      | some payload => pure payload
      | none => throw (IO.userError "handshakeConfig produced no local transport parameters payload")

private def containsAlpnOffer (what : String) (reports : List (String × String))
    (protocol : Quic.Bytes) : IO Unit := do
  let offers ← requirePure (decodeHexList (reportAll reports "ch_alpn_offer"))
  ensure (offers.any (fun offer => offer.toList == protocol))
    s!"{what}: the peer's parsed ClientHello ALPN offers did not include {reprStr protocol}"

private def checkRefusalError (what : String) (error : QuicTls.Error) (alert : UInt8) :
    IO Unit := do
  let expected : QuicTls.Error := .binding (.handshake (.alert alert))
  ensureEq s!"{what}: refusal" expected error
  ensureEq s!"{what}: toTlsError" (some (.handshake (.alert alert))) (Error.toTlsError error)
  ensureEq s!"{what}: toHandshakeError" (some (.alert alert)) (Error.toHandshakeError error)
  ensureEq s!"{what}: closeCode" (some (0x100 + alert.toNat)) (Error.closeCode error)

private def refusalOf (what : String) (audit : Audit) : IO QuicTls.Error := do
  match audit.refusal with
  | some error => pure error
  | none =>
      if audit.stuck then throw (IO.userError s!"{what}: did not reach a refusal: {audit.stuckReason}")
      else if audit.peerClosed then throw (IO.userError s!"{what}: peer closed before a refusal was observed")
      else throw (IO.userError s!"{what}: no refusal was observed")

/-! ## TPEER1 — Client-role handshake against independent server peer -/

private def peer1Case : IO (Except String Unit) := ioCheck do
  let ca ← requireEnv "QUIC_TLS_CA"
  let config := clientConfig ca
  let expectedLocalPayload ← localTpPayload config
  ensure (!expectedLocalPayload.isEmpty)
    "TPEER1: configured nonempty local transport parameters encoded to an empty payload"
  withWirePort "QUIC_TLS_PEER_PORT" "TPEER1 server peer" fun wire =>
    withPumped config wire fun _ audit => do
      let complete ← completeOf "TPEER1" audit
      let reports := audit.reports
      let selectedAlpn := asciiBytes "h3"
      ensureEq "TPEER1: completion selectedAlpn" (some selectedAlpn) complete.selectedAlpn
      let peerAlpn ← requirePure (reportBytesRequired "TPEER1" reports "alpn_hex")
      ensureEq "TPEER1: peer selected ALPN bytes" selectedAlpn peerAlpn.toList
      ensureEq "TPEER1: peer selected ALPN in offer" (some "1")
        (reportFirst reports "alpn_in_offer")
      containsAlpnOffer "TPEER1" reports selectedAlpn
      ensureEq "TPEER1: peer reported extension 0x39 present" (some "1")
        (reportFirst reports "ext_present")
      let peerPayload ← requirePure (reportBytesRequired "TPEER1" reports "ext_hex")
      ensure (!peerPayload.isEmpty) "TPEER1: peer reported an empty extension-0x39 payload"
      match complete.peerTransportParameters with
      | none => throw (IO.userError "TPEER1: completion carried no peer transport parameters")
      | some payload =>
          ensureEq "TPEER1: completion peer payload vs peer report" peerPayload.toList payload
      ensureEq "TPEER1: peer saw client extension 0x39 present" (some "1")
        (reportFirst reports "ch_ext_39_present")
      let chPayload ← requirePure (reportBytesRequired "TPEER1" reports "ch_ext_39_hex")
      ensureEq "TPEER1: client extension 0x39 payload vs local encoding"
        expectedLocalPayload chPayload.toList
      ensureEq "TPEER1: peer callback saw client extension 0x39 present" (some "1")
        (reportFirst reports "peer_ext_present")
      let callbackPayload ← requirePure (reportBytesRequired "TPEER1" reports "peer_ext_hex")
      ensureEq "TPEER1: callback payload vs local encoding"
        expectedLocalPayload callbackPayload.toList
      requirePure (checkOutputsMatchPeer "TPEER1" audit.events reports)

/-! ## TPEER2 — Server-role handshake against independent client peer -/

private def peer2Case : IO (Except String Unit) := ioCheck do
  let ca ← requireEnv "QUIC_TLS_CA"
  let serverCert ← requireEnv "QUIC_TLS_SERVER_CERT"
  let serverKey ← requireEnv "QUIC_TLS_SERVER_KEY"
  let config := serverConfig ca serverCert serverKey
  withWirePort "QUIC_TLS_PEER_PORT" "TPEER2 client peer" fun wire =>
    withPumped config wire fun _ audit => do
      let complete ← completeOf "TPEER2" audit
      let reports := audit.reports
      let selectedAlpn := asciiBytes "h3"
      ensureEq "TPEER2: completion selectedAlpn" (some selectedAlpn) complete.selectedAlpn
      let peerAlpn ← requirePure (reportBytesRequired "TPEER2" reports "alpn_hex")
      ensureEq "TPEER2: peer selected ALPN bytes" selectedAlpn peerAlpn.toList
      ensureEq "TPEER2: peer selected ALPN in offer" (some "1")
        (reportFirst reports "alpn_in_offer")
      containsAlpnOffer "TPEER2" reports (asciiBytes "h2")
      containsAlpnOffer "TPEER2" reports selectedAlpn
      ensureEq "TPEER2: peer client reported its extension 0x39 present" (some "1")
        (reportFirst reports "ext_present")
      let peerPayload ← requirePure (reportBytesRequired "TPEER2" reports "ext_hex")
      ensure (!peerPayload.isEmpty) "TPEER2: peer client reported an empty extension-0x39 payload"
      match complete.peerTransportParameters with
      | none => throw (IO.userError "TPEER2: completion carried no peer transport parameters")
      | some payload =>
          ensureEq "TPEER2: completion peer payload vs peer client report" peerPayload.toList payload
      ensureEq "TPEER2: fixture client observed server certificate" (some "1")
        (reportFirst reports "server_cert_present")
      ensureEq "TPEER2: fixture client verified server certificate" (some "1")
        (reportFirst reports "server_cert_verified")
      ensureEq "TPEER2: fixture client sent its client certificate" (some "1")
        (reportFirst reports "client_cert_sent")
      requirePure (checkOutputsMatchPeer "TPEER2" audit.events reports)

/-! ## TPEER3 — Per-direction traffic secrets match the independent keylog -/

private def parseKeylog (text : String) : Except String (List (String × ByteArray)) :=
  let lines := (text.splitOn "\n").map (fun line => line.trimAscii.toString)
    |>.filter (fun line => !line.isEmpty)
  let rec go (remaining : List String) (accumulator : List (String × ByteArray)) :
      Except String (List (String × ByteArray)) := do
    match remaining with
    | [] => pure accumulator
    | line :: rest =>
        match line.splitOn " " with
        | [label, hex] => do
            let bytes ← decodeHex hex
            go rest (accumulator ++ [(label, bytes)])
        | _ => throw s!"the keylog line is not '<label> <hex>': {line}"
  go lines []

private def keylogLookup (entries : List (String × ByteArray)) (label : String) :
    Except String ByteArray := do
  match entries.find? (fun entry => entry.1 == label) with
  | some entry => pure entry.2
  | none => throw s!"the peer keylog has no {label}"

private def secretKeylogLabel (secret : Quic.TrafficSecret) : Except String String :=
  match secret.phase, secret.direction with
  | .handshake, .client => pure "CLIENT_HANDSHAKE_TRAFFIC_SECRET"
  | .handshake, .server => pure "SERVER_HANDSHAKE_TRAFFIC_SECRET"
  | .application, .client => pure "CLIENT_TRAFFIC_SECRET_0"
  | .application, .server => pure "SERVER_TRAFFIC_SECRET_0"
  | phase, direction =>
      throw s!"a secret carried unexpected phase {reprStr phase} and direction {reprStr direction}"

private def suiteFromReport (what : String) (reports : List (String × String)) :
    Except String Quic.CipherSuite := do
  match reportFirst reports "cipher" with
  | none => throw s!"{what}: the peer report has no cipher"
  | some value =>
      match value with
      | "1301" => pure .aes128GcmSha256
      | "1303" => pure .chacha20Poly1305Sha256
      | "1302" => pure .aes256GcmSha384
      | other => throw s!"{what}: the peer reported an unknown cipher suite {other}"

private def peer3Case : IO (Except String Unit) := ioCheck do
  let ca ← requireEnv "QUIC_TLS_CA"
  let keylogPath ← requireEnv "QUIC_TLS_KEYLOG"
  let config := clientConfig ca
  withWirePort "QUIC_TLS_PEER_PORT" "TPEER3 keylog peer" fun wire =>
    withPumped config wire fun _ audit => do
      let _complete ← completeOf "TPEER3" audit
      let reports := audit.reports
      let negotiated ← requirePure (suiteFromReport "TPEER3" reports)
      ensure (negotiated == .aes128GcmSha256 || negotiated == .chacha20Poly1305Sha256)
        s!"TPEER3: negotiated suite was {reprStr negotiated}, expected a SHA-256 TLS 1.3 suite"
      let secrets := eventsSecrets audit.events
      ensure (!secrets.isEmpty) "TPEER3: no secret event was drained"
      let keylogText ← try
          IO.FS.readFile keylogPath
        catch error =>
          throw (IO.userError s!"TPEER3: could not read the peer keylog {keylogPath}: {error}")
      let entries ← requirePure (parseKeylog keylogText)
      ensure (!entries.isEmpty) "TPEER3: the peer keylog was empty"
      let requiredLabels := [
        "CLIENT_HANDSHAKE_TRAFFIC_SECRET",
        "SERVER_HANDSHAKE_TRAFFIC_SECRET",
        "CLIENT_TRAFFIC_SECRET_0",
        "SERVER_TRAFFIC_SECRET_0"]
      for label in requiredLabels do
        let bytes ← requirePure (keylogLookup entries label)
        ensure (bytes.size == 32)
          s!"TPEER3: keylog control entry {label} carried {bytes.size} byte(s), expected 32"
      let hasSecret (phase : Quic.TlsPhase) (direction : Quic.Direction) : Bool :=
        secrets.any (fun secret => secret.phase == phase && secret.direction == direction)
      for (phase, direction) in [
          (Quic.TlsPhase.handshake, Quic.Direction.client),
          (Quic.TlsPhase.handshake, Quic.Direction.server),
          (Quic.TlsPhase.application, Quic.Direction.client),
          (Quic.TlsPhase.application, Quic.Direction.server)] do
        ensure (hasSecret phase direction)
          s!"TPEER3: no secret event for phase {reprStr phase} direction {reprStr direction}"
      for secret in secrets do
        ensureEq "TPEER3: secret suite vs peer negotiated suite" negotiated secret.suite
        ensure (secret.secret.length == 32)
          s!"TPEER3: secret carried {secret.secret.length} byte(s), expected 32 for a SHA-256 suite"
        let label ← requirePure (secretKeylogLabel secret)
        let peerSecret ← requirePure (keylogLookup entries label)
        ensureEq s!"TPEER3: {label} secret vs peer keylog" peerSecret.toList secret.secret

/-! ## TPEER4 — SHA-256 suite allowlist wire offer and explicit override -/

private def checkSuiteSession (what : String) (audit : Audit) (expectedOffer expectedCipher : String)
    (expectedSuite : Quic.CipherSuite) : IO Unit := do
  let _complete ← completeOf what audit
  let reports := audit.reports
  ensureReportEq what "ch_ciphers" expectedOffer reports
  ensureReportEq what "cipher" expectedCipher reports
  let secrets := eventsSecrets audit.events
  ensure (!secrets.isEmpty) s!"{what}: no secret event was drained"
  for secret in secrets do
    ensureEq s!"{what}: secret suite" expectedSuite secret.suite

private def peer4DefaultCase : IO (Except String Unit) := ioCheck do
  let ca ← requireEnv "QUIC_TLS_CA"
  withWirePort "QUIC_TLS_PEER_PORT_SUITE_DEFAULT" "TPEER4 default peer" fun wire =>
    withPumped (clientConfig ca) wire fun _ audit =>
      checkSuiteSession "TPEER4 default" audit "1301,1303" "1301" .aes128GcmSha256

private def peer4ChaChaCase : IO (Except String Unit) := ioCheck do
  let ca ← requireEnv "QUIC_TLS_CA"
  let config := clientConfig ca (suites := [.chacha20Poly1305Sha256])
  withWirePort "QUIC_TLS_PEER_PORT_SUITE_CHACHA" "TPEER4 chacha peer" fun wire =>
    withPumped config wire fun _ audit =>
      checkSuiteSession "TPEER4 explicit override" audit "1303" "1303"
        .chacha20Poly1305Sha256

private partial def collectTurnReports (wire : Wire) (reports : List (String × String))
    (fuel : Nat) : IO (List (String × String)) := do
  if fuel == 0 then
    throw (IO.userError "the peer did not finish its turn")
  match ← readFrame wire 100000 with
  | none => throw (IO.userError "the peer closed the connection during its turn")
  | some frame =>
      if frame.kind == 'R' then
        match decodeReport frame.payload with
        | .error message => throw (IO.userError message)
        | .ok pair => collectTurnReports wire (reports ++ [pair]) (fuel - 1)
      else if frame.kind == 'W' then
        pure reports
      else if frame.kind == 'M' then
        collectTurnReports wire reports (fuel - 1)
      else
        throw (IO.userError s!"the peer sent an unexpected frame kind '{frame.kind}'")

private def peer4RefusedCase : IO (Except String Unit) := ioCheck do
  let ca ← requireEnv "QUIC_TLS_CA"
  let invalidConfig := clientConfig ca (suites := [.aes256GcmSha384])
  match ← adapter.start invalidConfig with
  | .ok (session, _) =>
      adapter.free session
      throw (IO.userError "TPEER4: aes256GcmSha384 config start succeeded, expected cipherSuiteNotAllowed")
  | .error observed =>
      ensureEq "TPEER4: refused config error" (.binding .cipherSuiteNotAllowed) observed
  withWirePort "QUIC_TLS_PEER_PORT_SUITE_CONTROL" "TPEER4 control peer" fun wire => do
    wireSend wire 'F' 0 ByteArray.empty
    let reports ← collectTurnReports wire [] 4096
    let rxMessages ← requirePure (reportMessageLog reports "rx_msg")
    ensure rxMessages.isEmpty
      s!"TPEER4: control peer received subject messages on the refused path: {reprStr rxMessages}"
    for phase in [0, 1, 2, 3] do
      let bytes ← requirePure (reportBytesRequired "TPEER4" reports s!"rx_bytes_{phase}")
      ensure bytes.isEmpty
        s!"TPEER4: control peer received {bytes.size} byte(s) at phase {phase} on the refused path"

private def peer4ControlCase : IO (Except String Unit) := ioCheck do
  let ca ← requireEnv "QUIC_TLS_CA"
  withWirePort "QUIC_TLS_PEER_PORT_SUITE_CONTROL" "TPEER4 control session" fun wire =>
    withPumped (clientConfig ca) wire fun _ audit => do
      let _complete ← completeOf "TPEER4 control session" audit
      let reports := audit.reports
      ensureReportEq "TPEER4 control session" "cipher" "1301" reports
      let rxMessages ← requirePure (reportMessageLog reports "rx_msg")
      ensure (!rxMessages.isEmpty)
        "TPEER4 control session: the peer reported no subject handshake messages"
      ensure (rxMessages.any (fun (_, messageType, _) => messageType == 1))
        "TPEER4 control session: the peer reported no ClientHello message"

/-! ## TPEER5 — Opaque extension 0x39 slot -/

private def peer5NonemptyCase : IO (Except String Unit) := ioCheck do
  let ca ← requireEnv "QUIC_TLS_CA"
  let config := clientConfig ca (tp := nonemptyTp)
  let localPayload ← localTpPayload config
  ensure (!localPayload.isEmpty)
    "TPEER5 nonempty: configured local transport parameters encoded to an empty payload"
  withWirePort "QUIC_TLS_PEER_PORT_EXT_NONEMPTY" "TPEER5 nonempty peer" fun wire =>
    withPumped config wire fun _ audit => do
      let complete ← completeOf "TPEER5 nonempty" audit
      let reports := audit.reports
      ensureEq "TPEER5 nonempty: peer saw client extension 0x39 present" (some "1")
        (reportFirst reports "ch_ext_39_present")
      let chPayload ← requirePure (reportBytesRequired "TPEER5 nonempty" reports "ch_ext_39_hex")
      ensureEq "TPEER5 nonempty: client extension payload vs local encoding"
        localPayload chPayload.toList
      ensureEq "TPEER5 nonempty: peer sent extension 0x39 present" (some "1")
        (reportFirst reports "ext_present")
      let peerPayload ← requirePure (reportBytesRequired "TPEER5 nonempty" reports "ext_hex")
      ensure (!peerPayload.isEmpty)
        "TPEER5 nonempty: peer reported an empty extension-0x39 payload"
      match complete.peerTransportParameters with
      | none => throw (IO.userError "TPEER5 nonempty: completion carried no peer transport parameters")
      | some payload =>
          ensureEq "TPEER5 nonempty: completion peer payload vs peer report"
            peerPayload.toList payload

private def peer5EmptyCase : IO (Except String Unit) := ioCheck do
  let ca ← requireEnv "QUIC_TLS_CA"
  let config := clientConfig ca (tp := {})
  let localPayload ← localTpPayload config
  ensure localPayload.isEmpty
    "TPEER5 present-empty: empty local transport parameters did not encode as present-empty"
  withWirePort "QUIC_TLS_PEER_PORT_EXT_EMPTY" "TPEER5 present-empty peer" fun wire =>
    withPumped config wire fun _ audit => do
      let complete ← completeOf "TPEER5 present-empty" audit
      let reports := audit.reports
      ensureEq "TPEER5 present-empty: peer saw client extension 0x39 present" (some "1")
        (reportFirst reports "ch_ext_39_present")
      ensureEq "TPEER5 present-empty: client extension length" (some "0")
        (reportFirst reports "ch_ext_39_len")
      let chPayload ← requirePure (reportBytesRequired "TPEER5 present-empty" reports "ch_ext_39_hex")
      ensure chPayload.isEmpty "TPEER5 present-empty: client extension payload was nonempty"
      ensureEq "TPEER5 present-empty: peer sent extension 0x39 present" (some "1")
        (reportFirst reports "ext_present")
      ensureEq "TPEER5 present-empty: peer extension length" (some "0")
        (reportFirst reports "ext_len")
      let peerPayload ← requirePure (reportBytesRequired "TPEER5 present-empty" reports "ext_hex")
      ensure peerPayload.isEmpty "TPEER5 present-empty: peer extension payload was nonempty"
      match complete.peerTransportParameters with
      | none => throw (IO.userError "TPEER5 present-empty: completion carried none, expected some []")
      | some payload =>
          ensure payload.isEmpty
            s!"TPEER5 present-empty: completion carried {payload.length} byte(s), expected some []"

private def peer5AbsentCase : IO (Except String Unit) := ioCheck do
  let ca ← requireEnv "QUIC_TLS_CA"
  let config := clientConfig ca (tp := nonemptyTp)
  withWirePort "QUIC_TLS_PEER_PORT_EXT_ABSENT" "TPEER5 absent peer" fun wire =>
    withPumped config wire fun _ audit => do
      ensure audit.refusal.isNone s!"TPEER5 absent: unexpected refusal {reprStr audit.refusal}"
      ensure (!audit.stuck) s!"TPEER5 absent: {audit.stuckReason}"
      ensure (!audit.peerClosed) "TPEER5 absent: the peer closed the connection before completion"
      ensure audit.completed "TPEER5 absent: the adapter never reported completion"
      let complete ← requirePure (checkSingleComplete "TPEER5 absent" audit.events)
      let reports := audit.reports
      ensureEq "TPEER5 absent: peer ext_present" (some "0") (reportFirst reports "ext_present")
      ensureEq "TPEER5 absent: peer ALPN present" (some "1") (reportFirst reports "alpn_present")
      for (key, expected) in [
          ("unmodified_server_ext_0x39_present", "1"),
          ("server_ext_0x39_absent", "1"),
          ("cv_recomputed", "1"),
          ("finished_recomputed", "1"),
          ("cv_signature_valid", "1"),
          ("finished_mac_valid", "1"),
          ("sent_ee_ext_0x39_present", "0"),
          ("sent_ee_ext_alpn_present", "1")] do
        ensureReportEq "TPEER5 absent" key expected reports
      match reportFirst reports "sent_ee_ext_types" with
      | none => throw (IO.userError "TPEER5 absent: peer report has no sent_ee_ext_types")
      | some types =>
          let kinds := types.splitOn ","
          ensure (kinds.contains "0010")
            s!"TPEER5 absent: sent EE extension list {types} did not include ALPN (0010)"
          ensure (!kinds.contains "0039")
            s!"TPEER5 absent: sent EE extension list {types} still included extension 0039"
      match complete.peerTransportParameters with
      | none => pure ()
      | some payload =>
          throw (IO.userError s!"TPEER5 absent: completion carried some {payload.length} byte(s), expected none")
      match Quic.decodePeerTransportParameters none with
      | .error .missingTransportParametersExtension => pure ()
      | other => throw (IO.userError s!"TPEER5 absent: decodePeerTransportParameters none returned {reprStr other}")

/-! ## TVFY1 — Untrusted certificate refusal -/

private def vfy1UntrustedCase : IO (Except String Unit) := ioCheck do
  let ca ← requireEnv "QUIC_TLS_CA"
  let refAlert ← requireAlertUInt8 "QUIC_TLS_REF_ALERT_UNTRUSTED"
  withWirePort "QUIC_TLS_PEER_PORT_UNTRUSTED" "TVFY1 untrusted peer" fun wire =>
    withPumped (clientConfig ca) wire fun _ audit => do
      let refusal ← refusalOf "TVFY1 untrusted" audit
      checkRefusalError "TVFY1 untrusted" refusal refAlert
      ensure (eventsCompletes audit.events |>.isEmpty)
        "TVFY1 untrusted: a complete event was emitted on refusal"
      let parsed ← requirePure (checkValidOutputsNoAlert "TVFY1 untrusted" audit.events)
      ensure (!parsed.isEmpty) "TVFY1 untrusted: drained output parsed to no handshake message"

private def vfy1TrustedCase : IO (Except String Unit) := ioCheck do
  let ca ← requireEnv "QUIC_TLS_CA"
  withWirePort "QUIC_TLS_PEER_PORT_TRUSTED" "TVFY1 trusted peer" fun wire =>
    withPumped (clientConfig ca) wire fun _ audit => do
      let _complete ← completeOf "TVFY1 trusted control" audit
      let parsed ← requirePure (checkValidOutputsNoAlert "TVFY1 trusted control" audit.events)
      ensure (!parsed.isEmpty) "TVFY1 trusted control: drained output parsed to no handshake message"
      let peerMessages ← requirePure (reportMessageLog audit.reports "rx_msg")
      ensure (!peerMessages.isEmpty) "TVFY1 trusted control: peer reported no received handshake message"

/-! ## TVFY2 — Hostname mismatch refusal -/

private def vfy2MatchCase : IO (Except String Unit) := ioCheck do
  let ca ← requireEnv "QUIC_TLS_CA"
  withWirePort "QUIC_TLS_PEER_PORT_HOSTMATCH" "TVFY2 host-match peer" fun wire =>
    withPumped (clientConfig ca (host := "localhost")) wire fun _ audit => do
      let _complete ← completeOf "TVFY2 host-match control" audit
      let parsed ← requirePure (checkValidOutputsNoAlert "TVFY2 host-match control" audit.events)
      ensure (!parsed.isEmpty) "TVFY2 host-match control: drained output parsed to no handshake message"
      let peerMessages ← requirePure (reportMessageLog audit.reports "rx_msg")
      ensure (!peerMessages.isEmpty) "TVFY2 host-match control: peer reported no received handshake message"

private def vfy2MismatchCase : IO (Except String Unit) := ioCheck do
  let ca ← requireEnv "QUIC_TLS_CA"
  let refAlert ← requireAlertUInt8 "QUIC_TLS_REF_ALERT_HOSTNAME"
  withWirePort "QUIC_TLS_PEER_PORT_HOSTMISMATCH" "TVFY2 mismatch peer" fun wire =>
    withPumped (clientConfig ca (host := "other.example")) wire fun _ audit => do
      let refusal ← refusalOf "TVFY2 hostname mismatch" audit
      let expected : QuicTls.Error := .binding (.handshake (.alert refAlert))
      ensureEq "TVFY2 hostname mismatch: refusal" expected refusal
      ensureEq "TVFY2 hostname mismatch: toHandshakeError" (some (.alert refAlert))
        (Error.toHandshakeError refusal)
      ensureEq "TVFY2 hostname mismatch: closeCode" (some (0x100 + refAlert.toNat))
        (Error.closeCode refusal)
      ensure (eventsCompletes audit.events |>.isEmpty)
        "TVFY2 hostname mismatch: a complete event was emitted on refusal"
      let parsed ← requirePure (checkValidOutputsNoAlert "TVFY2 hostname mismatch" audit.events)
      ensure (!parsed.isEmpty)
        "TVFY2 hostname mismatch: drained output parsed to no handshake message"

/-! ## TVFY3 — TLS 1.2 downgrade refusal -/

private def vfy3ControlCase : IO (Except String Unit) := ioCheck do
  let ca ← requireEnv "QUIC_TLS_CA"
  withWirePort "QUIC_TLS_PEER_PORT_TLS13" "TVFY3 TLS 1.3 control peer" fun wire =>
    withPumped (clientConfig ca) wire fun _ audit => do
      let _complete ← completeOf "TVFY3 TLS 1.3 control" audit
      let parsed ← requirePure (checkValidOutputsNoAlert "TVFY3 TLS 1.3 control" audit.events)
      ensure (!parsed.isEmpty) "TVFY3 TLS 1.3 control: drained output parsed to no handshake message"

private def vfy3DowngradeCase : IO (Except String Unit) := ioCheck do
  let ca ← requireEnv "QUIC_TLS_CA"
  let refAlert ← requireAlertOption "QUIC_TLS_REF_ALERT_TLS12"
  withWirePort "QUIC_TLS_PEER_PORT_TLS12" "TVFY3 TLS 1.2 downgrade peer" fun wire =>
    withPumped (clientConfig ca) wire fun _ audit => do
      let refusal ← refusalOf "TVFY3 TLS 1.2 downgrade" audit
      ensure (eventsCompletes audit.events |>.isEmpty)
        "TVFY3 TLS 1.2 downgrade: a complete event was emitted on refusal"
      match refusal with
      | .binding (.handshake (.alert alert)) =>
          match refAlert with
          | some reference => ensureEq "TVFY3 TLS 1.2 downgrade: alert vs reference capture" reference alert
          | none => pure ()
          ensureEq "TVFY3 TLS 1.2 downgrade: toTlsError"
            (some (.handshake (.alert alert))) (Error.toTlsError refusal)
          ensureEq "TVFY3 TLS 1.2 downgrade: toHandshakeError"
            (some (.alert alert)) (Error.toHandshakeError refusal)
          ensureEq "TVFY3 TLS 1.2 downgrade: closeCode"
            (some (0x100 + alert.toNat)) (Error.closeCode refusal)
      | .native (.refused .protocolVersion none) =>
          ensureEq "TVFY3 TLS 1.2 downgrade: toTlsError" (none : Option Quic.TlsError)
            (Error.toTlsError refusal)
          ensureEq "TVFY3 TLS 1.2 downgrade: toHandshakeError"
            (none : Option Quic.HandshakeError) (Error.toHandshakeError refusal)
          ensureEq "TVFY3 TLS 1.2 downgrade: closeCode" (none : Option Nat)
            (Error.closeCode refusal)
      | other =>
          throw (IO.userError s!"TVFY3 TLS 1.2 downgrade: unexpected refusal {reprStr other}")
      let parsed ← requirePure (checkValidOutputsNoAlert "TVFY3 TLS 1.2 downgrade" audit.events)
      ensure (!parsed.isEmpty)
        "TVFY3 TLS 1.2 downgrade: drained output parsed to no handshake message"

/-! ## TKUPD1 — Application-phase KeyUpdate refusal -/

private partial def collectInjectionLoop (wire : Wire) (bytes : ByteArray)
    (reports : List (String × String)) (fuel : Nat) :
    IO (ByteArray × List (String × String)) := do
  if fuel == 0 then
    throw (IO.userError "the peer did not finish its injection turn")
  match ← readFrame wire 100000 with
  | none => throw (IO.userError "the peer closed the connection during its injection turn")
  | some frame =>
      if frame.kind == 'M' then
        if frame.phase.toNat != 3 then
          throw (IO.userError s!"the peer injected a message at phase tag {frame.phase.toNat}, expected application (3)")
        collectInjectionLoop wire (bytes ++ frame.payload) reports (fuel - 1)
      else if frame.kind == 'R' then
        match decodeReport frame.payload with
        | .error message => throw (IO.userError message)
        | .ok pair => collectInjectionLoop wire bytes (reports ++ [pair]) (fuel - 1)
      else if frame.kind == 'W' then
        pure (bytes, reports)
      else
        throw (IO.userError s!"the peer sent an unexpected frame kind '{frame.kind}' during injection")

private def requestInjection (wire : Wire) (kind : String) :
    IO (ByteArray × List (String × String)) := do
  wireSend wire 'I' 0 kind.toUTF8
  collectInjectionLoop wire ByteArray.empty [] 4096

private def splitAtCut (bytes : ByteArray) (cut : Nat) : List ByteArray :=
  let position := min cut bytes.size
  let first := bytes.extract 0 position
  let second := bytes.extract position bytes.size
  (if first.isEmpty then [] else [first]) ++ (if second.isEmpty then [] else [second])

private def piecesAtCut (bytes : ByteArray) (cut : Option Nat) : List ByteArray :=
  match cut with
  | none => [bytes]
  | some position => splitAtCut bytes position

private partial def feedApplicationPieces (what : String) (session : Session)
    (remaining : List ByteArray) : IO (Option QuicTls.Error) := do
  match remaining with
  | [] => pure none
  | piece :: rest =>
      match ← adapter.feed session .application piece.toList with
      | .error error => pure (some error)
      | .ok events => do
          ensure (eventsCompletes events |>.isEmpty)
            s!"{what}: feeding post-handshake bytes emitted another complete event"
          feedApplicationPieces what session rest

private def runKeyUpdateSplit (splitName envName injection : String)
    (cut : Option Nat) : IO Unit := do
  let ca ← requireEnv "QUIC_TLS_CA"
  let config := clientConfig ca
  withWirePort envName s!"TKUPD1 {splitName}" fun wire =>
    withPumped config wire fun session audit => do
      let _complete ← completeOf s!"TKUPD1 {splitName}" audit
      let (injected, injectionReports) ← requestInjection wire injection
      ensure (!injected.isEmpty) s!"TKUPD1 {splitName}: the fixture injected no bytes"
      let messages ← requirePure (parseHandshakeStream 3 injected)
      let expected :=
        if injection == "ticket+keyupdate" then
          [(3, 4, 15), (3, 24, 1)]
        else
          [(3, 24, 1)]
      ensureEq s!"TKUPD1 {splitName}: injected message stream" expected messages
      ensureReportEq s!"TKUPD1 {splitName}" "injected" injection injectionReports
      if splitName == "header-body" then
        match piecesAtCut injected cut with
        | [header, body] =>
            ensureEq s!"TKUPD1 {splitName}: header piece"
              ([0x18, 0x00, 0x00, 0x01] : Quic.Bytes) header.toList
            ensureEq s!"TKUPD1 {splitName}: body piece" ([0x00] : Quic.Bytes) body.toList
            match ← adapter.feed session .application header.toList with
            | .ok _ =>
                throw (IO.userError s!"TKUPD1 {splitName}: first header feed was accepted")
            | .error error =>
                ensureEq s!"TKUPD1 {splitName}: header refusal"
                  (.binding (.handshake (.alert 10))) error
                ensureEq s!"TKUPD1 {splitName}: toHandshakeError" (some (.alert 10))
                  (Error.toHandshakeError error)
                ensureEq s!"TKUPD1 {splitName}: toTlsError"
                  (some (.handshake (.alert 10))) (Error.toTlsError error)
                ensureEq s!"TKUPD1 {splitName}: closeCode" (some 0x010a)
                  (Error.closeCode error)
            match ← captureIOError (do
                let _ ← adapter.feed session .application body.toList
                pure ()) with
            | none => throw (IO.userError s!"TKUPD1 {splitName}: second body feed did not throw")
            | some message =>
                ensure (containsSubstring message "Tls.Handshake.feed" &&
                        containsSubstring message "terminal error")
                  s!"TKUPD1 {splitName}: second body feed failed with '{message}'"
            match ← captureIOError (do
                let _ ← adapter.drain session
                pure ()) with
            | none => throw (IO.userError s!"TKUPD1 {splitName}: adapter.drain after refusal did not throw")
            | some message =>
                ensure (containsSubstring message "Tls.Handshake.drive" &&
                        containsSubstring message "terminal error")
                  s!"TKUPD1 {splitName}: adapter.drain after refusal failed with '{message}'"
        | _ => throw (IO.userError s!"TKUPD1 {splitName}: header-body split did not produce two pieces")
      else
        let refusal ← feedApplicationPieces s!"TKUPD1 {splitName}" session
          (piecesAtCut injected cut)
        match refusal with
        | none => throw (IO.userError s!"TKUPD1 {splitName}: feeding KeyUpdate pieces was accepted")
        | some error =>
            ensureEq s!"TKUPD1 {splitName}: refusal" (.binding (.handshake .keyUpdate)) error
            ensureEq s!"TKUPD1 {splitName}: toHandshakeError" (some .keyUpdate)
              (Error.toHandshakeError error)
            ensureEq s!"TKUPD1 {splitName}: toTlsError" (some (.handshake .keyUpdate))
              (Error.toTlsError error)
            ensureEq s!"TKUPD1 {splitName}: closeCode" (some 0x010a) (Error.closeCode error)
        match ← captureIOError (do
            let _ ← adapter.feed session .application ([1, 0, 0, 0] : Quic.Bytes)
            pure ()) with
        | none => throw (IO.userError s!"TKUPD1 {splitName}: adapter.feed after KeyUpdate did not throw")
        | some message =>
            ensure (containsSubstring message "Tls.Handshake.feed" &&
                    containsSubstring message "terminal error")
              s!"TKUPD1 {splitName}: adapter.feed after KeyUpdate failed with '{message}'"
        match ← captureIOError (do
            let _ ← adapter.drain session
            pure ()) with
        | none => throw (IO.userError s!"TKUPD1 {splitName}: adapter.drain after KeyUpdate did not throw")
        | some message =>
            ensure (containsSubstring message "Tls.Handshake.drive" &&
                    containsSubstring message "terminal error")
              s!"TKUPD1 {splitName}: adapter.drain after KeyUpdate failed with '{message}'"

private def runTicketControlSplit (splitName : String) (cut : Option Nat) : IO Unit := do
  let ca ← requireEnv "QUIC_TLS_CA"
  let config := clientConfig ca
  let what := s!"TKUPD1 control {splitName}"
  withWirePort "QUIC_TLS_PEER_PORT_KU_CONTROL" what fun wire =>
    withPumped config wire fun session audit => do
      let _complete ← completeOf what audit
      let (injected, injectionReports) ← requestInjection wire "ticket"
      ensure (!injected.isEmpty) s!"{what}: the fixture injected no control bytes"
      let messages ← requirePure (parseHandshakeStream 3 injected)
      ensureEq s!"{what}: injected control message stream" [(3, 4, 15)] messages
      let body := injected.extract 4 injected.size
      ensure (body.toList.any (fun byte => byte.toNat == 24))
        s!"{what}: the injected NewSessionTicket body does not contain byte 24"
      ensureReportEq what "injected" "ticket" injectionReports
      let refusal ← feedApplicationPieces what session (piecesAtCut injected cut)
      match refusal with
      | none => pure ()
      | some error =>
          match error with
          | .native _ => pure ()
          | .binding _ =>
              throw (IO.userError s!"{what}: non-KeyUpdate control returned binding refusal {reprStr error}")

/-! ## Groups -/

private def keyUpdateSplits :
    List (String × String × String × Option Nat) :=
  [ ("whole", "QUIC_TLS_PEER_PORT_KU_WHOLE", "keyupdate", none),
    ("inside-header", "QUIC_TLS_PEER_PORT_KU_SPLIT", "keyupdate", some 2),
    ("header-body", "QUIC_TLS_PEER_PORT_KU_SPLIT", "keyupdate", some 4),
    ("concatenated", "QUIC_TLS_PEER_PORT_KU_WHOLE", "ticket+keyupdate", none) ]

private def controlSplits :
    List (String × Option Nat) :=
  [ ("whole", none),
    ("inside-header", some 2),
    ("header-body", some 4),
    ("concatenated", none) ]

private def keyUpdateCases : List IOCheckCase :=
  keyUpdateSplits.map (fun (splitName, envName, injection, cut) =>
    checkIO s!"KeyUpdate split {splitName} maps to keyUpdate and 0x010a"
      (ioCheck (runKeyUpdateSplit splitName envName injection cut)))

private def controlCases : List IOCheckCase :=
  controlSplits.map (fun (splitName, cut) =>
    checkIO s!"non-KeyUpdate control split {splitName} is never keyUpdate"
      (ioCheck (runTicketControlSplit splitName cut)))

def groups : List CheckGroup :=
  [ { name := "contract/tls-peer1"
      cases := []
      ioCases := [ checkIO "client handshake matches independent peer reports" peer1Case ] },
    { name := "contract/tls-peer2"
      cases := []
      ioCases := [ checkIO "server handshake matches independent client peer reports" peer2Case ] },
    { name := "contract/tls-peer3"
      cases := []
      ioCases := [ checkIO "per-direction traffic secrets match the peer keylog" peer3Case ] },
    { name := "contract/tls-peer4"
      cases := []
      ioCases :=
        [ checkIO "default SHA-256 suite offer and negotiated suite" peer4DefaultCase,
          checkIO "explicit ChaCha20 offer and negotiated suite" peer4ChaChaCase,
          checkIO "disallowed suite is refused before any peer bytes" peer4RefusedCase,
          checkIO "valid control session completes after the refusal" peer4ControlCase ] },
    { name := "contract/tls-peer5"
      cases := []
      ioCases :=
        [ checkIO "nonempty extension 0x39 exchange" peer5NonemptyCase,
          checkIO "present-empty extension 0x39 exchange preserves some []" peer5EmptyCase,
          checkIO "absent peer extension 0x39 maps to none and decode refusal" peer5AbsentCase ] },
    { name := "contract/tls-vfy1"
      cases := []
      ioCases :=
        [ checkIO "untrusted certificate refusal matches independent reference alert"
            vfy1UntrustedCase,
          checkIO "trusted control completes with valid output" vfy1TrustedCase ] },
    { name := "contract/tls-vfy2"
      cases := []
      ioCases :=
        [ checkIO "matching hostname control completes with valid output" vfy2MatchCase,
          checkIO "hostname mismatch refusal matches independent reference alert"
            vfy2MismatchCase ] },
    { name := "contract/tls-vfy3"
      cases := []
      ioCases :=
        [ checkIO "TLS 1.3 control completes with valid output" vfy3ControlCase,
          checkIO "TLS 1.2 downgrade is refused against the reference version observation"
            vfy3DowngradeCase ] },
    { name := "contract/tls-kupd1"
      cases := []
      ioCases := keyUpdateCases ++ controlCases } ]

end Peer
end Contracts
end QuicTlsCheck
