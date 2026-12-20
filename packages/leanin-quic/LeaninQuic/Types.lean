import Quic.Connection.Engine
import LeanIn

/-!
# Carrier public types

Configuration, typed carrier errors, observable connection status, and the read-result shape for
the LeanIn QUIC carrier. No handle representation is exposed here: connection and stream handles
are opaque wrappers declared beside their private implementations.
-/

namespace LeaninQuic

/-- Typed failures reported by the carrier. Engine refusals preserve the pure engine's
`ConnectionError`; transport failures preserve LeanIn's typed `LeanIn.Net.Error`; handle
lifecycle refusals are distinct values. No error carries a connection ID or identity token. -/
inductive CarrierError where
  | engine (cause : Quic.ConnectionError)
  | transport (cause : LeanIn.Net.Error)
  | handleClosed
  | streamClosed
  | streamReset (code : Nat)
  | streamStopped (code : Nat)
  | invalidConfiguration (reason : String)
  | endpoint (message : String)

namespace CarrierError

private def netErrorText : LeanIn.Net.Error → String
  | .connect message => s!"connect: {message}"
  | .dns message => s!"dns: {message}"
  | .deadline => "deadline"
  | .cancelled => "cancelled"
  | .busy => "busy"
  | .closed => "closed"
  | .io message => s!"io: {message}"

private def netErrorSame : LeanIn.Net.Error → LeanIn.Net.Error → Bool
  | .connect a, .connect b => a == b
  | .dns a, .dns b => a == b
  | .deadline, .deadline => true
  | .cancelled, .cancelled => true
  | .busy, .busy => true
  | .closed, .closed => true
  | .io a, .io b => a == b
  | _, _ => false

instance : BEq CarrierError where
  beq a b :=
    match a, b with
    | .engine x, .engine y => x == y
    | .transport x, .transport y => netErrorSame x y
    | .handleClosed, .handleClosed => true
    | .streamClosed, .streamClosed => true
    | .streamReset x, .streamReset y => x == y
    | .streamStopped x, .streamStopped y => x == y
    | .invalidConfiguration x, .invalidConfiguration y => x == y
    | .endpoint x, .endpoint y => x == y
    | _, _ => false

instance : Repr CarrierError where
  reprPrec e _ :=
    match e with
    | .engine cause => s!"CarrierError.engine {reprStr cause}"
    | .transport cause => s!"CarrierError.transport ({netErrorText cause})"
    | .handleClosed => "CarrierError.handleClosed"
    | .streamClosed => "CarrierError.streamClosed"
    | .streamReset code => s!"CarrierError.streamReset {code}"
    | .streamStopped code => s!"CarrierError.streamStopped {code}"
    | .invalidConfiguration reason => s!"CarrierError.invalidConfiguration {reprStr reason}"
    | .endpoint message => s!"CarrierError.endpoint {reprStr message}"

end CarrierError

/-- Configuration for one client carrier connection: the pure engine configuration, the injected
cryptographic primitives and handshake session, the runtime clock used for engine deadlines, the
remote peer address, and the local bind address used when the carrier opens its own pinned
endpoint. -/
structure ClientConfig (S : Type) where
  engineConfig : Quic.Connection.Engine.Config
  crypto : Quic.CryptoPrimitives
  handshake : Quic.Handshake S
  clock : LeanIn.Runtime.Clock
  remoteAddr : Std.Net.SocketAddress
  bindAddr : Std.Net.SocketAddress := LeanIn.Runtime.loopback 0

/-- Configuration for a server carrier endpoint: the pure engine template for server connections
(its role must be `.server`), the injected cryptographic primitives and handshake session, the
runtime clock used for engine deadlines, the local bind address used when the server opens its own
pinned endpoint, and the connection-ID minting function. `mintConnectionId` receives the
zero-based server connection index and returns the local connection ID for that connection. -/
structure ServerConfig (S : Type) where
  engineConfig : Quic.Connection.Engine.Config
  crypto : Quic.CryptoPrimitives
  handshake : Quic.Handshake S
  clock : LeanIn.Runtime.Clock
  mintConnectionId : Nat → Quic.Bytes
  bindAddr : Std.Net.SocketAddress := LeanIn.Runtime.loopback 0

/-- Read-only observation of one carrier connection's protocol and carrier counters. -/
structure ConnectionObservation where
  status : Quic.Connection.Engine.Status := .handshaking
  handshakeComplete : Bool := false
  handshakeConfirmed : Bool := false
  closeInfo : Option Quic.Connection.Engine.CloseInfo := none
  datagramsSent : Nat := 0
  datagramsReceived : Nat := 0
  bytesSent : Nat := 0
  bytesReceived : Nat := 0
  deriving Repr, DecidableEq, BEq

/-- The outcome of a bounded stream read: data with an optional FIN marker, or a peer reset or
stop-sending notification with its application error code. -/
inductive ReadResult where
  | data (bytes : Quic.Bytes) (fin : Bool)
  | reset (code : Nat)
  | stopped (code : Nat)
  deriving Repr, DecidableEq, BEq

end LeaninQuic
