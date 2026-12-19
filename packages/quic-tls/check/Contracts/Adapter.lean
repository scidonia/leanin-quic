import Check
import QuicTls
import Tls.Handshake
import Std.Async.TCP
import Std.Async.Timer

/-!
# Public concrete adapter behavior

Behavior contracts for `QuicTls.adapter`: configuration refusals before any native session is
opened, phase-tagged ClientHello output parsed as a TLS handshake-message stream with no record
header, a no-input `drain` returning an empty list, wrong-phase `feed` mapping the native
refusal without ending the session, and the `abort`/`free` lifecycle preserving operation-naming
`IO.Error` exceptions across repeated start/abort/free cycles.
-/

namespace QuicTlsCheck
namespace Contracts
namespace Adapter

open QuicTls
open QuicTlsCheck

private def asciiBytes (s : String) : Quic.Bytes :=
  s.toUTF8.toList

private def describeError (error : QuicTls.Error) : String :=
  reprStr error

private def containsSubstring (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

private def requireEnv (name : String) : IO String := do
  match ← IO.getEnv name with
  | some value =>
      if value.isEmpty then
        throw (IO.userError s!"required environment variable {name} is empty")
      else
        pure value
  | none => throw (IO.userError s!"required environment variable {name} is missing")

private def guardAction (action : IO (Except String Unit)) : IO (Except String Unit) := do
  try
    action
  catch error =>
    pure (.error (toString error))

private def captureIOError {α : Type} (action : IO α) : IO (Option String) := do
  try
    let _ ← action
    pure none
  catch error =>
    pure (some (toString error))

private def nonemptyTp : Quic.TransportParameters :=
  { maxIdleTimeout := some ⟨100, by decide⟩
    disableActiveMigration := true }

private def baseBinding : Quic.TlsConfig :=
  { role := .client
    localTransportParameters := nonemptyTp
    alpnProtocols := [asciiBytes "h3"] }

private def clientConfig (caFile : String) : QuicTls.Config :=
  { binding := baseBinding
    host := "localhost"
    caFile := some caFile }

private def parseHandshakeMessagesAt (bytes : ByteArray) (offset : Nat)
    (accumulator : List (Nat × Nat)) : Except String (List (Nat × Nat)) :=
  if offset == bytes.size then
    pure accumulator
  else if bytes.size - offset < 4 then
    throw s!"{bytes.size - offset} trailing byte(s) do not complete a TLS handshake header"
  else
    let messageType := (bytes.get! offset).toNat
    let length := (bytes.get! (offset + 1)).toNat * 65536 +
      (bytes.get! (offset + 2)).toNat * 256 + (bytes.get! (offset + 3)).toNat
    if offset + 4 + length > bytes.size then
      throw s!"declared message length {length} exceeds the {bytes.size - offset - 4} remaining byte(s)"
    else
      parseHandshakeMessagesAt bytes (offset + 4 + length)
        (accumulator ++ [(messageType, length)])

private def parseHandshakeMessages (bytes : ByteArray) :
    Except String (List (Nat × Nat)) :=
  parseHandshakeMessagesAt bytes 0 []

private def collectInitialPlaintext (events : List Quic.HandshakeEvent)
    (accumulator : List UInt8) : Except String (List UInt8) :=
  match events with
  | [] => pure accumulator
  | event :: rest =>
      match event with
      | .output .plaintext data =>
          if data.isEmpty then
            throw "an initial output event carried an empty payload"
          else
            collectInitialPlaintext rest (accumulator ++ data)
      | .output phase _ =>
          throw s!"an initial event had phase {reprStr phase}, expected plaintext"
      | .secret _ => throw "an initial event was a secret event"
      | .complete _ => throw "an initial event was a complete event"

private def checkInitialClientHello (label : String)
    (events : List Quic.HandshakeEvent) : Except String Unit := do
  if events.isEmpty then
    throw s!"{label}: the initial event list was empty"
  let bytes ← collectInitialPlaintext events []
  if bytes.isEmpty then
    throw s!"{label}: no plaintext bytes were emitted"
  let payload := ByteArray.mk bytes.toArray
  if payload.get! 0 == 0x16 then
    throw s!"{label}: the ClientHello stream begins with TLS record content byte 0x16"
  let messages ← parseHandshakeMessages payload
  match messages with
  | [] => throw s!"{label}: the ClientHello stream parsed to no handshake message"
  | (messageType, _) :: _ =>
      if messageType != 1 then
        throw s!"{label}: the first handshake message had type {messageType}, expected ClientHello (1)"

/-! ## TADP1 — Adapter start, config refusals, phase-tagged ClientHello, wrong-phase mapping -/

private def invalidConfigsCase : IO (Except String Unit) := guardAction do
  let ca ← requireEnv "QUIC_TLS_CA"
  let base := clientConfig ca
  let checks : List (String × QuicTls.Config × QuicTls.Error) :=
    [ ("empty offered cipher suite list",
        { base with binding := { base.binding with offeredCipherSuites := [] } },
        .binding .cipherSuiteNotAllowed),
      ("aes256GcmSha384 offered cipher suite",
        { base with binding := { base.binding with
                                 offeredCipherSuites := [.aes256GcmSha384] } },
        .binding .cipherSuiteNotAllowed),
      ("empty ALPN offer",
        { base with binding := { base.binding with alpnProtocols := [] } },
        .binding .alpnNotNegotiated) ]
  for (label, config, expected) in checks do
    match ← adapter.start config with
    | .ok (session, _) =>
        adapter.free session
        throw (IO.userError s!"{label}: expected {describeError expected}, observed ok")
    | .error observed =>
        if observed != expected then
          throw (IO.userError s!"{label}: expected {describeError expected}, observed {describeError observed}")
  pure (.ok ())

private def validControlStartCase : IO (Except String Unit) := guardAction do
  let ca ← requireEnv "QUIC_TLS_CA"
  match ← adapter.start (clientConfig ca) with
  | .error error =>
      throw (IO.userError s!"adapter.start refused valid config: {describeError error}")
  | .ok (session, events) =>
      try
        match checkInitialClientHello "valid control start after refusals" events with
        | .error message => throw (IO.userError message)
        | .ok () => pure ()
        pure (.ok ())
      finally
        adapter.free session

private def drainAndWrongPhaseCase : IO (Except String Unit) := guardAction do
  let ca ← requireEnv "QUIC_TLS_CA"
  match ← adapter.start (clientConfig ca) with
  | .error error =>
      throw (IO.userError s!"adapter.start refused valid config: {describeError error}")
  | .ok (session, _events) =>
      try
        match ← adapter.drain session with
        | .error error =>
            throw (IO.userError s!"drain without input returned error {describeError error}, expected .ok []")
        | .ok events =>
            if !events.isEmpty then
              throw (IO.userError s!"drain without input returned {events.length} event(s), expected []")
        match ← adapter.feed session .application (asciiBytes "wrong-phase") with
        | .ok _ =>
            throw (IO.userError "feeding application-phase bytes on a fresh session was accepted")
        | .error observed =>
            let expected : QuicTls.Error := .native (.refused .handshake none)
            if observed != expected then
              throw (IO.userError s!"wrong-phase feed returned {describeError observed}, expected {describeError expected}")
            if Error.closeCode observed != none then
              throw (IO.userError "wrong-phase feed refusal carried a close code, expected none")
            if Error.toTlsError observed != (none : Option Quic.TlsError) then
              throw (IO.userError "wrong-phase feed refusal carried a binding TlsError, expected none")
        match ← adapter.abort session with
        | .error error =>
            throw (IO.userError s!"abort after wrong-phase refusal returned error {describeError error}")
        | .ok events =>
            if !events.isEmpty then
              throw (IO.userError s!"abort after wrong-phase refusal returned {events.length} event(s), expected []")
        pure (.ok ())
      finally
        adapter.free session

/-! ## TADP2 — Adapter abort/free lifecycle and operation-naming errors -/

private def controlSessionCase : IO (Except String Unit) := guardAction do
  let ca ← requireEnv "QUIC_TLS_CA"
  match ← adapter.start (clientConfig ca) with
  | .error error =>
      throw (IO.userError s!"control adapter.start refused valid config: {describeError error}")
  | .ok (session, events) =>
      try
        match checkInitialClientHello "abort control session" events with
        | .error message => throw (IO.userError message)
        | .ok () => pure ()
        pure (.ok ())
      finally
        adapter.free session

private def abortLifecycleCase : IO (Except String Unit) := guardAction do
  let ca ← requireEnv "QUIC_TLS_CA"
  match ← adapter.start (clientConfig ca) with
  | .error error =>
      throw (IO.userError s!"adapter.start refused valid config: {describeError error}")
  | .ok (session, _events) =>
      try
        match ← adapter.abort session with
        | .error error =>
            throw (IO.userError s!"adapter.abort returned error {describeError error}, expected .ok []")
        | .ok events =>
            if !events.isEmpty then
              throw (IO.userError s!"adapter.abort returned {events.length} event(s), expected []")
        match ← captureIOError (adapter.feed session .plaintext (asciiBytes "x")) with
        | none => throw (IO.userError "adapter.feed after abort did not throw")
        | some message =>
            if !(containsSubstring message "Tls.Handshake.feed" &&
                 containsSubstring message "aborted") then
              throw (IO.userError s!"adapter.feed after abort failed with '{message}', expected a feed/aborted error")
        match ← captureIOError (adapter.drain session) with
        | none => throw (IO.userError "adapter.drain after abort did not throw")
        | some message =>
            if !(containsSubstring message "Tls.Handshake.drive" &&
                 containsSubstring message "aborted") then
              throw (IO.userError s!"adapter.drain after abort failed with '{message}', expected a drive/aborted error")
        try
          adapter.free session
          adapter.free session
        catch error =>
          throw (IO.userError s!"adapter.free called twice failed: {error}")
        match ← captureIOError (adapter.drain session) with
        | none => throw (IO.userError "adapter.drain after free did not throw")
        | some message =>
            if !(containsSubstring message "Tls.Handshake.drive" &&
                 containsSubstring message "freed") then
              throw (IO.userError s!"adapter.drain after free failed with '{message}', expected a drive/released error")
        pure (.ok ())
      finally
        adapter.free session

private partial def runAbortCycles (config : QuicTls.Config) (remaining : Nat)
    (index : Nat) : IO Unit := do
  match remaining with
  | 0 => pure ()
  | count + 1 =>
      match ← adapter.start config with
      | .error error =>
          throw (IO.userError s!"cycle {index}: adapter.start refused valid config: {describeError error}")
      | .ok (session, _events) =>
          try
            match ← adapter.abort session with
            | .error error =>
                throw (IO.userError s!"cycle {index}: adapter.abort returned error {describeError error}")
            | .ok events =>
                if !events.isEmpty then
                  throw (IO.userError s!"cycle {index}: adapter.abort returned {events.length} event(s)")
          finally
            adapter.free session
          runAbortCycles config count (index + 1)

private def cyclesCase : IO (Except String Unit) := guardAction do
  let ca ← requireEnv "QUIC_TLS_CA"
  runAbortCycles (clientConfig ca) 8 1
  pure (.ok ())

private def postCyclesControlCase : IO (Except String Unit) := guardAction do
  let ca ← requireEnv "QUIC_TLS_CA"
  match ← adapter.start (clientConfig ca) with
  | .error error =>
      throw (IO.userError s!"post-cycle control adapter.start refused valid config: {describeError error}")
  | .ok (session, _events) =>
      try
        match ← adapter.abort session with
        | .error error =>
            throw (IO.userError s!"post-cycle control adapter.abort returned error {describeError error}")
        | .ok events =>
            if !events.isEmpty then
              throw (IO.userError s!"post-cycle control adapter.abort returned {events.length} event(s)")
        pure (.ok ())
      finally
        adapter.free session

/-! ## TADP3 — Credential setup/identity refusals and peer detector controls -/

private def serverConfig (caFile : String) : QuicTls.Config :=
  { binding := { role := .server
                 localTransportParameters := nonemptyTp
                 alpnProtocols := [asciiBytes "h3", asciiBytes "h2"] }
    host := ""
    caFile := some caFile }

private def setupPeerDeadline : Std.Time.Millisecond.Offset := 10000
private def setupSocketChunk : UInt64 := 65536

private structure SetupWire where
  client : Std.Async.TCP.Socket.Client
  buffer : IO.Ref ByteArray

private def withinSetupDeadline (step : Std.Async.Async Unit) : IO Unit := do
  let attempt : Std.Async.Async (Option Unit) := do
    step
    pure (some ())
  let expiry : Std.Async.Async (Option Unit) := do
    Std.Async.sleep setupPeerDeadline
    pure none
  match ← (Std.Async.Async.race attempt expiry).block with
  | some _ => pure ()
  | none => throw (IO.userError "the setup peer did not answer within the deadline")

private def setupReceiveBounded (client : Std.Async.TCP.Socket.Client) :
    IO (Option ByteArray) := do
  let attempt : Std.Async.Async (Option (Option ByteArray)) := do
    let bytes ← Std.Async.TCP.Socket.Client.recv? client setupSocketChunk
    pure (some bytes)
  let expiry : Std.Async.Async (Option (Option ByteArray)) := do
    Std.Async.sleep setupPeerDeadline
    pure none
  match ← (Std.Async.Async.race attempt expiry).block with
  | some bytes => pure bytes
  | none => throw (IO.userError "the setup peer sent nothing before the deadline")

private def setupSendBounded (client : Std.Async.TCP.Socket.Client) (bytes : ByteArray) :
    IO Unit := do
  let attempt : Std.Async.Async (Option Unit) := do
    Std.Async.TCP.Socket.Client.send client bytes
    pure (some ())
  let expiry : Std.Async.Async (Option Unit) := do
    Std.Async.sleep setupPeerDeadline
    pure none
  match ← (Std.Async.Async.race attempt expiry).block with
  | some _ => pure ()
  | none => throw (IO.userError "the setup peer did not accept bytes before the deadline")

private def connectSetupWire (port : UInt16) : IO SetupWire := do
  let client ← Std.Async.TCP.Socket.Client.mk
  let addr : Std.Net.SocketAddress :=
    .v4 { addr := Std.Net.IPv4Addr.ofParts 127 0 0 1, port := port }
  withinSetupDeadline (Std.Async.TCP.Socket.Client.connect client addr)
  let buffer ← IO.mkRef (ByteArray.empty : ByteArray)
  pure { client := client, buffer := buffer }

private def requireSetupPort (envName : String) : IO UInt16 := do
  let text ← requireEnv envName
  match text.toNat? with
  | none => throw (IO.userError s!"{envName} is not a port number: {text}")
  | some number =>
      if number < 1 || number > 65535 then
        throw (IO.userError s!"{envName} is out of range: {text}")
      else
        pure (UInt16.ofNat number)

private def withinSetupWirePort {α : Type} (envName : String) (body : SetupWire → IO α) :
    IO α := do
  let port ← requireSetupPort envName
  let wire ← connectSetupWire port
  try
    body wire
  finally
    try withinSetupDeadline (Std.Async.TCP.Socket.Client.shutdown wire.client) catch _ => pure ()

private def setupFrameBytes (kind : Char) (phase : UInt8) (payload : ByteArray) : ByteArray :=
  let length := payload.size
  let header := ByteArray.mk #[
    UInt8.ofNat kind.toNat,
    phase,
    UInt8.ofNat ((length / 16777216) % 256),
    UInt8.ofNat ((length / 65536) % 256),
    UInt8.ofNat ((length / 256) % 256),
    UInt8.ofNat (length % 256)]
  header ++ payload

private def setupWireSend (wire : SetupWire) (kind : Char) (phase : UInt8 := 0)
    (payload : ByteArray := ByteArray.empty) : IO Unit := do
  setupSendBounded wire.client (setupFrameBytes kind phase payload)

private structure SetupFrame where
  kind : Char
  phase : UInt8
  payload : ByteArray

private partial def readSetupFrame (wire : SetupWire) (fuel : Nat) : IO (Option SetupFrame) := do
  if fuel == 0 then
    throw (IO.userError "the setup peer sent an unterminated frame")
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
      match ← setupReceiveBounded wire.client with
      | none =>
          if buffer.isEmpty then pure none
          else throw (IO.userError "the setup peer closed the connection mid-frame")
      | some chunk =>
          wire.buffer.set (buffer ++ chunk)
          readSetupFrame wire (fuel - 1)
  else
    match ← setupReceiveBounded wire.client with
    | none =>
        if buffer.isEmpty then pure none
        else throw (IO.userError "the setup peer closed the connection mid-frame header")
    | some chunk =>
        wire.buffer.set (buffer ++ chunk)
        readSetupFrame wire (fuel - 1)

private def setupJoinValues : List String → String
  | [] => ""
  | [value] => value
  | value :: rest => value ++ "=" ++ setupJoinValues rest

private def decodeSetupReport (payload : ByteArray) : Except String (String × String) := do
  let text ← match String.fromUTF8? payload with
    | some text => pure text
    | none => throw "the setup peer sent a report line that is not valid UTF-8"
  match text.splitOn "=" with
  | key :: rest =>
      if rest.isEmpty then throw s!"the setup peer report has no '=': {text}"
      else pure (key, setupJoinValues rest)
  | [] => throw "the setup peer sent an empty report line"

private def setupReportFirst (reports : List (String × String)) (key : String) : Option String :=
  match reports.find? (fun entry => entry.1 == key) with
  | some entry => some entry.2
  | none => none

private def setupReportAll (reports : List (String × String)) (key : String) : List String :=
  reports.filterMap (fun entry => if entry.1 == key then some entry.2 else none)

private def setupMessageType (entry : String) : Option Nat :=
  match entry.splitOn ":" with
  | [_phase, typeText, _length] => typeText.toNat?
  | _ => none

private def ensureSetup (condition : Bool) (message : String) : IO Unit :=
  if condition then pure () else throw (IO.userError message)

private def ensureSetupEq [BEq α] [Repr α] (what : String) (expected observed : α) : IO Unit := do
  if expected == observed then
    pure ()
  else
    throw (IO.userError s!"{what}: expected {reprStr expected}, observed {reprStr observed}")

private partial def collectSetupReports (wire : SetupWire) (reports : List (String × String))
    (fuel : Nat) : IO (List (String × String)) := do
  if fuel == 0 then
    throw (IO.userError "the setup peer did not finish its turn")
  match ← readSetupFrame wire 100000 with
  | none => throw (IO.userError "the setup peer closed the connection during its turn")
  | some frame =>
      if frame.kind == 'R' then
        match decodeSetupReport frame.payload with
        | .error message => throw (IO.userError message)
        | .ok pair => collectSetupReports wire (reports ++ [pair]) (fuel - 1)
      else if frame.kind == 'W' then
        pure reports
      else if frame.kind == 'M' then
        collectSetupReports wire reports (fuel - 1)
      else
        throw (IO.userError s!"the setup peer sent an unexpected frame kind '{frame.kind}'")

private def setupPhaseTag : Quic.TlsPhase → UInt8
  | .plaintext => 0
  | .early => 1
  | .handshake => 2
  | .application => 3

private def setupPhaseOfTag? : UInt8 → Option Quic.TlsPhase
  | 0 => some .plaintext
  | 1 => some .early
  | 2 => some .handshake
  | 3 => some .application
  | _ => none

private def setupBytesOf (bytes : Quic.Bytes) : ByteArray :=
  ByteArray.mk bytes.toArray

private def sendSetupOutputs (wire : SetupWire) (events : List Quic.HandshakeEvent) : IO Unit := do
  for event in events do
    match event with
    | .output phase bytes =>
        if !bytes.isEmpty then
          setupWireSend wire 'M' (setupPhaseTag phase) (setupBytesOf bytes)
    | _ => pure ()

private def credentialRefusalAndControlCase : IO (Except String Unit) := guardAction do
  let ca ← requireEnv "QUIC_TLS_CA"
  let clientCert ← requireEnv "QUIC_TLS_CLIENT_CERT"
  let clientKey ← requireEnv "QUIC_TLS_CLIENT_KEY"
  let clientBadCert ← requireEnv "QUIC_TLS_CLIENT_BAD_CERT"
  let clientBadKey ← requireEnv "QUIC_TLS_CLIENT_BAD_KEY"
  let serverCert ← requireEnv "QUIC_TLS_SERVER_CERT"
  let serverKey ← requireEnv "QUIC_TLS_SERVER_KEY"
  let serverBadCert ← requireEnv "QUIC_TLS_SERVER_BAD_CERT"
  let serverBadKey ← requireEnv "QUIC_TLS_SERVER_BAD_KEY"
  let clientBase := clientConfig ca
  let serverBase := serverConfig ca
  let checks : List (String × QuicTls.Config × QuicTls.Error) :=
    [ ("client one-sided identity (certificate without key)",
        { clientBase with clientCertFile := some clientCert },
        .native (.refused .setup none)),
      ("client malformed certificate",
        { clientBase with
            clientCertFile := some clientBadCert
            clientKeyFile := some clientKey },
        .native (.refused .clientCertificate none)),
      ("client malformed private key",
        { clientBase with
            clientCertFile := some clientCert
            clientKeyFile := some clientBadKey },
        .native (.refused .clientKey none)),
      ("client certificate with mismatched valid private key",
        { clientBase with
            clientCertFile := some clientCert
            clientKeyFile := some serverKey },
        .native (.refused .clientKeyCheck none)),
      ("client role carrying server credentials",
        { clientBase with
            serverCertFile := some serverCert
            serverKeyFile := some serverKey },
        .native (.refused .setup none)),
      ("server one-sided identity (certificate without key)",
        { serverBase with serverCertFile := some serverCert },
        .native (.refused .setup none)),
      ("server malformed certificate",
        { serverBase with
            serverCertFile := some serverBadCert
            serverKeyFile := some serverKey },
        .native .serverCertificate),
      ("server malformed private key",
        { serverBase with
            serverCertFile := some serverCert
            serverKeyFile := some serverBadKey },
        .native .serverKey),
      ("server certificate with mismatched valid private key",
        { serverBase with
            serverCertFile := some serverCert
            serverKeyFile := some clientKey },
        .native .serverKeyCheck),
      ("server role carrying client credentials",
        { serverBase with
            clientCertFile := some clientCert
            clientKeyFile := some clientKey },
        .native (.refused .setup none)) ]
  withinSetupWirePort "QUIC_TLS_PEER_PORT_SETUP_CONTROL" fun wire => do
    let failures ← IO.mkRef ([] : List String)
    let recordFailure (message : String) : IO Unit := do
      let current ← failures.get
      failures.set (current ++ [message])
    for (label, config, expected) in checks do
      match ← adapter.start config with
      | .ok (session, events) =>
          try
            sendSetupOutputs wire events
          finally
            adapter.free session
          recordFailure s!"{label}: expected {describeError expected}, observed ok"
      | .error observed =>
          if observed != expected then
            recordFailure s!"{label}: expected {describeError expected}, observed {describeError observed}"
          if Error.toTlsError observed != (none : Option Quic.TlsError) then
            recordFailure s!"{label}: toTlsError was {reprStr (Error.toTlsError observed)}, expected none"
          if Error.toHandshakeError observed != (none : Option Quic.HandshakeError) then
            recordFailure s!"{label}: toHandshakeError was {reprStr (Error.toHandshakeError observed)}, expected none"
          if Error.closeCode observed != (none : Option Nat) then
            recordFailure s!"{label}: closeCode was {reprStr (Error.closeCode observed)}, expected none"
    setupWireSend wire 'F' 0 ByteArray.empty
    let reports ← collectSetupReports wire [] 4096
    match setupReportFirst reports "role" with
    | some "server" => pure ()
    | other =>
        recordFailure s!"setup-control peer: unexpected role report {reprStr other}"
    let rxMessages := setupReportAll reports "rx_msg"
    if !rxMessages.isEmpty then
      recordFailure s!"setup-control peer received subject messages: {reprStr rxMessages}"
    for phase in [0, 1, 2, 3] do
      let key := s!"rx_bytes_{phase}"
      match setupReportFirst reports key with
      | none => recordFailure s!"setup-control peer report has no {key}"
      | some value =>
          if !value.isEmpty then
            recordFailure s!"setup-control peer received nonempty {key}: {value}"
    let recorded ← failures.get
    match recorded with
    | [] => pure ()
    | first :: _ => throw (IO.userError first)
  pure (.ok ())

private def setupCompleteEvents (events : List Quic.HandshakeEvent) :
    List Quic.HandshakeComplete :=
  events.filterMap (fun event =>
    match event with
    | .complete complete => some complete
    | _ => none)

private structure SetupPumpRefs where
  events : IO.Ref (List Quic.HandshakeEvent)
  reports : IO.Ref (List (String × String))
  refusal : IO.Ref (Option QuicTls.Error)

private structure SetupAudit where
  events : List Quic.HandshakeEvent
  reports : List (String × String)
  refusal : Option QuicTls.Error
  completed : Bool
  peerComplete : Bool
  peerFailed : Bool

private partial def readSetupTurn (wire : SetupWire) (session : Session) (refs : SetupPumpRefs)
    (fuel : Nat) : IO Bool := do
  if fuel == 0 then
    throw (IO.userError "the setup peer sent an unterminated turn")
  match ← readSetupFrame wire 100000 with
  | none => pure true
  | some frame =>
      if frame.kind == 'M' then
        match setupPhaseOfTag? frame.phase with
        | none => throw (IO.userError s!"the setup peer sent an unknown phase tag {frame.phase.toNat}")
        | some phase =>
            match ← refs.refusal.get with
            | some _ => readSetupTurn wire session refs (fuel - 1)
            | none =>
                match ← adapter.feed session phase frame.payload.toList with
                | .error error =>
                    refs.refusal.set (some error)
                    readSetupTurn wire session refs (fuel - 1)
                | .ok newEvents =>
                    let current ← refs.events.get
                    refs.events.set (current ++ newEvents)
                    sendSetupOutputs wire newEvents
                    readSetupTurn wire session refs (fuel - 1)
      else if frame.kind == 'R' then
        match decodeSetupReport frame.payload with
        | .error message => throw (IO.userError message)
        | .ok pair =>
            let current ← refs.reports.get
            refs.reports.set (current ++ [pair])
            readSetupTurn wire session refs (fuel - 1)
      else if frame.kind == 'W' then
        pure false
      else
        throw (IO.userError s!"the setup peer sent an unexpected frame kind '{frame.kind}'")

private partial def runSetupTurns (wire : SetupWire) (session : Session) (refs : SetupPumpRefs)
    (fuel : Nat) : IO SetupAudit := do
  if fuel == 0 then
    throw (IO.userError "the setup handshake did not complete within its turn bound")
  refs.reports.set []
  setupWireSend wire 'F' 0 ByteArray.empty
  let peerClosed ← readSetupTurn wire session refs 4096
  if peerClosed then
    throw (IO.userError "the setup peer closed the connection before completion")
  let reports ← refs.reports.get
  let events ← refs.events.get
  let refusal ← refs.refusal.get
  let completed := !(setupCompleteEvents events).isEmpty
  let peerComplete := setupReportFirst reports "complete" == some "1"
  let peerFailed := setupReportFirst reports "failed" == some "1"
  if refusal.isSome || peerFailed || (completed && peerComplete) then
    pure { events := events, reports := reports, refusal := refusal,
           completed := completed, peerComplete := peerComplete, peerFailed := peerFailed }
  else
    runSetupTurns wire session refs (fuel - 1)

private def setupAffirmativeCase : IO (Except String Unit) := guardAction do
  let ca ← requireEnv "QUIC_TLS_CA"
  let clientCert ← requireEnv "QUIC_TLS_CLIENT_CERT"
  let clientKey ← requireEnv "QUIC_TLS_CLIENT_KEY"
  let config : QuicTls.Config :=
    { clientConfig ca with
        clientCertFile := some clientCert
        clientKeyFile := some clientKey }
  withinSetupWirePort "QUIC_TLS_PEER_PORT_SETUP_AFFIRMATIVE" fun wire => do
    match ← adapter.start config with
    | .error error =>
        throw (IO.userError s!"setup affirmative: valid client identity pair refused: {describeError error}")
    | .ok (session, initialEvents) =>
        try
          let refs : SetupPumpRefs :=
            { events := ← IO.mkRef initialEvents
              reports := ← IO.mkRef ([] : List (String × String))
              refusal := ← IO.mkRef (none : Option QuicTls.Error) }
          sendSetupOutputs wire initialEvents
          let audit ← runSetupTurns wire session refs 32
          match audit.refusal with
          | some error =>
              throw (IO.userError s!"setup affirmative: handshake refused: {describeError error}")
          | none => pure ()
          if audit.peerFailed then
            throw (IO.userError "setup affirmative: the peer reported a handshake failure")
          if !audit.completed then
            throw (IO.userError "setup affirmative: the adapter reported no completion event")
          if !audit.peerComplete then
            throw (IO.userError s!"setup affirmative: the peer reported complete={(setupReportFirst audit.reports "complete").getD "missing"}")
          match setupCompleteEvents audit.events with
          | [_] => pure ()
          | [] => throw (IO.userError "setup affirmative: no complete event was drained")
          | completes =>
              throw (IO.userError s!"setup affirmative: expected one complete event, got {completes.length}")
          let rxMessages := setupReportAll audit.reports "rx_msg"
          ensureSetup (!rxMessages.isEmpty)
            "setup affirmative: the peer reported no received subject messages"
          ensureSetup (rxMessages.any (fun entry => setupMessageType entry == some 1))
            s!"setup affirmative: peer received messages {reprStr rxMessages} had no ClientHello type 1"
          for phase in [0, 1, 2, 3] do
            let key := s!"rx_bytes_{phase}"
            match setupReportFirst audit.reports key with
            | none =>
                throw (IO.userError s!"setup affirmative: peer report has no {key}")
            | some value =>
                if (phase == 0 || phase == 2) && value.isEmpty then
                  throw (IO.userError s!"setup affirmative: peer reported empty {key}, expected received client bytes")
          ensureSetupEq "setup affirmative: peer saw client certificate" (some "1")
            (setupReportFirst audit.reports "client_cert_present")
          ensureSetupEq "setup affirmative: peer verified client certificate" (some "1")
            (setupReportFirst audit.reports "client_verified")
        finally
          adapter.free session
  pure (.ok ())

private def serverIdentityLifecycleCase : IO (Except String Unit) := guardAction do
  let ca ← requireEnv "QUIC_TLS_CA"
  let serverCert ← requireEnv "QUIC_TLS_SERVER_CERT"
  let serverKey ← requireEnv "QUIC_TLS_SERVER_KEY"
  let config : QuicTls.Config :=
    { serverConfig ca with
        serverCertFile := some serverCert
        serverKeyFile := some serverKey }
  match ← adapter.start config with
  | .error error =>
      throw (IO.userError s!"valid server identity pair start refused: {describeError error}")
  | .ok (session, _events) =>
      try
        match ← adapter.abort session with
        | .error error =>
            throw (IO.userError s!"valid server identity pair abort returned {describeError error}")
        | .ok events =>
            if !events.isEmpty then
              throw (IO.userError s!"valid server identity pair abort returned {events.length} event(s), expected []")
        pure (.ok ())
      finally
        adapter.free session

def groups : List CheckGroup :=
  [ { name := "contract/tls-adp1"
      cases := []
      ioCases :=
        [ checkIO "invalid configs are refused before any native session" invalidConfigsCase,
          checkIO "valid control start after config refusals yields phase-tagged ClientHello"
            validControlStartCase,
          checkIO "drain without input returns .ok [] and wrong-phase feed maps native refusal while remaining usable"
            drainAndWrongPhaseCase ] },
    { name := "contract/tls-adp2"
      cases := []
      ioCases :=
        [ checkIO "control session starts and yields nonempty ClientHello events"
            controlSessionCase,
          checkIO "abort lifecycle and operation-naming errors" abortLifecycleCase,
          checkIO "at least eight fresh start/abort/free cycles complete without error"
            cyclesCase,
          checkIO "fresh control session starts and aborts cleanly after free checks"
            postCyclesControlCase ] },
    { name := "contract/tls-adp3"
      cases := []
      ioCases :=
        [ checkIO "client and server credential refusals are typed native errors with no close code and send no bytes over the setup-control connection"
            credentialRefusalAndControlCase,
          checkIO "valid client identity pair completes against the setup-affirmative peer"
            setupAffirmativeCase,
          checkIO "valid server identity pair starts, aborts, and frees cleanly"
            serverIdentityLifecycleCase ] } ]

end Adapter
end Contracts
end QuicTlsCheck
