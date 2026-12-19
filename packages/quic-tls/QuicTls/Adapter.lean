import Quic.Error
import Quic.Handshake
import QuicTls.Config
import QuicTls.Mapping
import Tls.Handshake

/-!
# Concrete IO adapter over the native TLS handshake session

`Session` is the upstream opaque capability `Tls.Handshake.Session`, obtained only from
`adapter.start`. `Adapter` mirrors the pure `Quic.Handshake` seam as IO operations:
`start` validates the configuration before opening native state and drives/drains the initial
events; `feed` hands phase-tagged bytes to the native session and returns mapped events; `drain`
advances and collects queued events; `abort` clears queued events; and `free` releases the native
state idempotently.

Native refusals map through `errorOfNative` and native events through `eventsOfNative`. If
`start` fails after opening the native session, the session is freed before the refusal is
returned. Lifecycle misuse after abort, free, or a terminal refusal preserves the upstream
`IO.Error` exceptions naming the operation.
-/

namespace QuicTls

/-- The TLS handshake session capability obtained from `adapter.start`. It is the upstream opaque
session type; no new wrapper or forgeable token is exposed. -/
abbrev Session := Tls.Handshake.Session

/-- The concrete handshake adapter operations. Each operation returns an `Except Error` result
carrying mapped `Quic.HandshakeEvent` values or a mapped refusal. -/
structure Adapter where
  start : Config → IO (Except Error (Session × List Quic.HandshakeEvent))
  feed : Session → Quic.TlsPhase → Quic.Bytes → IO (Except Error (List Quic.HandshakeEvent))
  drain : Session → IO (Except Error (List Quic.HandshakeEvent))
  abort : Session → IO (Except Error (List Quic.HandshakeEvent))
  free : Session → IO Unit

/-- Translate events drained from the native session, returning a mapped refusal on a translation
failure. -/
private def translateEvents (events : Array Tls.Handshake.Event) :
    Except Error (List Quic.HandshakeEvent) :=
  match eventsOfNative events.toList with
  | .ok mapped => .ok mapped
  | .error e => .error (.binding e)

/-- Validate the configuration and open a native handshake session, drive and drain its initial
events, and return the session with translated events. A configuration refusal or native refusal
returns `.error` without opening or leaking native state; a drive or event-translation failure
after `new` frees the native session before returning the mapped refusal. -/
private def startSession (config : Config) :
    IO (Except Error (Session × List Quic.HandshakeEvent)) := do
  match toNativeConfig config with
  | .error e => pure (.error (.binding e))
  | .ok native =>
      match ← Tls.Handshake.new native with
      | .error e => pure (.error (errorOfNative e))
      | .ok session =>
          match ← Tls.Handshake.drive session with
          | .error e =>
              Tls.Handshake.free session
              pure (.error (errorOfNative e))
          | .ok () =>
              let events ← Tls.Handshake.drain session
              match translateEvents events with
              | .error e =>
                  Tls.Handshake.free session
                  pure (.error e)
              | .ok mapped => pure (.ok (session, mapped))

/-- Feed phase-tagged handshake bytes, drive, and drain the resulting mapped events. A native
feed or drive refusal is returned as a mapped `Error`; the session remains available for `free`. -/
private def feedSession (session : Session) (phase : Quic.TlsPhase) (bytes : Quic.Bytes) :
    IO (Except Error (List Quic.HandshakeEvent)) := do
  let input := ByteArray.mk bytes.toArray
  match ← Tls.Handshake.feed session (nativePhaseOf phase) input with
  | .error e => pure (.error (errorOfNative e))
  | .ok () =>
      match ← Tls.Handshake.drive session with
      | .error e => pure (.error (errorOfNative e))
      | .ok () =>
          let events ← Tls.Handshake.drain session
          pure (translateEvents events)

/-- Advance the native session without new input and return the mapped drained events. -/
private def drainSession (session : Session) :
    IO (Except Error (List Quic.HandshakeEvent)) := do
  match ← Tls.Handshake.drive session with
  | .error e => pure (.error (errorOfNative e))
  | .ok () =>
      let events ← Tls.Handshake.drain session
      pure (translateEvents events)

/-- Discard the native session and clear its queued events, returning an empty event list. The
caller still calls `free`. -/
private def abortSession (session : Session) :
    IO (Except Error (List Quic.HandshakeEvent)) := do
  Tls.Handshake.abort session
  let _ ← Tls.Handshake.drain session
  pure (.ok [])

/-- The concrete adapter backed by `Tls.Handshake.new/feed/drive/drain/abort/free`. -/
def adapter : Adapter :=
  { start := startSession
    feed := feedSession
    drain := drainSession
    abort := abortSession
    free := Tls.Handshake.free }

end QuicTls
