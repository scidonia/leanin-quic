import Check
import QuicTls
import Tls.Handshake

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
            postCyclesControlCase ] } ]

end Adapter
end Contracts
end QuicTlsCheck
