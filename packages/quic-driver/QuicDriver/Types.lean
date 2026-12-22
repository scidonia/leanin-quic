import Quic.Connection.Engine
import QuicTls
import LeanIn

/-!
# Driver public types

Typed driver refusals, TLS credential paths, client and server configuration, connection
observation, and the bounded-read result shape for the loopback connection driver. No handle
representation is exposed here: connection and server handles are opaque wrappers declared beside
their private implementations.
-/

namespace QuicDriver

/-- Typed failures reported by the driver. Engine refusals preserve the pure engine's
`Quic.ConnectionError`, transport failures preserve LeanIn's typed `LeanIn.Net.Error`, and TLS
refusals preserve `QuicTls.Error`. `wrongLane` reports an owner-lane data operation invoked
from another lane or with no lane identity; `turnReentrant` reports a nested turn entry;
`ownerWakeUnavailable` and `ownerWakeRefused` report a missing, refused, or non-strict owner
wake route. `cancelled` and `deadline` report a withdrawn wait and an expired wait budget;
`idleTimeout` reports a connection closed by the negotiated idle timeout; `admissionFull`
reports a full parked-open queue; `sendBufferLimitExceeded` reports a write larger than the
configured stream send-buffer bound; `wrongDirection` reports an operation on the wrong side of
a directional stream view. No error carries a connection ID, token, worker index, or identity
bytes. -/
inductive DriverError where
  | engine (cause : Quic.ConnectionError)
  | transport (cause : LeanIn.Net.Error)
  | tls (cause : QuicTls.Error)
  | handleClosed
  | streamClosed
  | streamReset (code : Nat)
  | streamStopped (code : Nat)
  | invalidConfiguration (reason : String)
  | endpoint (message : String)
  | wrongLane
  | turnReentrant
  | ownerWakeUnavailable
  | ownerWakeRefused
  | cancelled
  | deadline
  | idleTimeout
  | admissionFull
  | sendBufferLimitExceeded
  | wrongDirection

namespace DriverError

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

instance : BEq DriverError where
  beq a b :=
    match a, b with
    | .engine x, .engine y => x == y
    | .transport x, .transport y => netErrorSame x y
    | .tls x, .tls y => x == y
    | .handleClosed, .handleClosed => true
    | .streamClosed, .streamClosed => true
    | .streamReset x, .streamReset y => x == y
    | .streamStopped x, .streamStopped y => x == y
    | .invalidConfiguration x, .invalidConfiguration y => x == y
    | .endpoint x, .endpoint y => x == y
    | .wrongLane, .wrongLane => true
    | .turnReentrant, .turnReentrant => true
    | .ownerWakeUnavailable, .ownerWakeUnavailable => true
    | .ownerWakeRefused, .ownerWakeRefused => true
    | .cancelled, .cancelled => true
    | .deadline, .deadline => true
    | .idleTimeout, .idleTimeout => true
    | .admissionFull, .admissionFull => true
    | .sendBufferLimitExceeded, .sendBufferLimitExceeded => true
    | .wrongDirection, .wrongDirection => true
    | _, _ => false

instance : Repr DriverError where
  reprPrec e _ :=
    match e with
    | .engine cause => s!"DriverError.engine {reprStr cause}"
    | .transport cause => s!"DriverError.transport ({netErrorText cause})"
    | .tls cause => s!"DriverError.tls {reprStr cause}"
    | .handleClosed => "DriverError.handleClosed"
    | .streamClosed => "DriverError.streamClosed"
    | .streamReset code => s!"DriverError.streamReset {code}"
    | .streamStopped code => s!"DriverError.streamStopped {code}"
    | .invalidConfiguration reason => s!"DriverError.invalidConfiguration {reprStr reason}"
    | .endpoint message => s!"DriverError.endpoint {reprStr message}"
    | .wrongLane => "DriverError.wrongLane"
    | .turnReentrant => "DriverError.turnReentrant"
    | .ownerWakeUnavailable => "DriverError.ownerWakeUnavailable"
    | .ownerWakeRefused => "DriverError.ownerWakeRefused"
    | .cancelled => "DriverError.cancelled"
    | .deadline => "DriverError.deadline"
    | .idleTimeout => "DriverError.idleTimeout"
    | .admissionFull => "DriverError.admissionFull"
    | .sendBufferLimitExceeded => "DriverError.sendBufferLimitExceeded"
    | .wrongDirection => "DriverError.wrongDirection"

end DriverError

/-- Caller-selected TLS identity and verification material. `host` names the expected server
identity for a client; the file fields name certificate and key files used by the native TLS
handshake. -/
structure TlsCredentials where
  host : String := "localhost"
  caFile : Option String := none
  clientCertFile : Option String := none
  clientKeyFile : Option String := none
  serverCertFile : Option String := none
  serverKeyFile : Option String := none
  postHandshakeAuth : Bool := false
  deriving Repr, DecidableEq, BEq

/-- Configuration for one client connection: the pure engine configuration, the concrete
cryptographic primitives, the TLS credential paths, the runtime clock used for engine deadlines,
the remote peer address, and the local bind address used when the driver opens its endpoint. -/
structure ClientConfig where
  engineConfig : Quic.Connection.Engine.Config
  crypto : Quic.CryptoPrimitives
  credentials : TlsCredentials
  clock : LeanIn.Runtime.Clock
  remoteAddr : Std.Net.SocketAddress
  bindAddr : Std.Net.SocketAddress := LeanIn.Runtime.loopback 0
  /-- Bound on one stream's local unsent write buffer in bytes. -/
  maxSendBufferBytes : Nat := 16384
  /-- Bound on the number of parked stream-open requests on this connection. -/
  maxPendingOpens : Nat := 16

/-- Deterministic default connection-ID minting: a four-byte server prefix followed by the
zero-based connection index as a big-endian 32-bit counter. -/
def defaultMintConnectionId (index : Nat) : Quic.Bytes :=
  let clamped := index % 4294967296
  [ 0x73, 0x65, 0x72, 0x76,
    UInt8.ofNat ((clamped / 16777216) % 256),
    UInt8.ofNat ((clamped / 65536) % 256),
    UInt8.ofNat ((clamped / 256) % 256),
    UInt8.ofNat (clamped % 256) ]

/-- Configuration for one server endpoint: the pure engine template for server connections (its
role must be `.server`), the concrete cryptographic primitives, the TLS credential paths, the
runtime clock used for engine deadlines, the local bind address used when the server opens its
endpoint, and the connection-ID minting function receiving the zero-based server connection
index. -/
structure ServerConfig where
  engineConfig : Quic.Connection.Engine.Config
  crypto : Quic.CryptoPrimitives
  credentials : TlsCredentials
  clock : LeanIn.Runtime.Clock
  mintConnectionId : Nat → Quic.Bytes := defaultMintConnectionId
  bindAddr : Std.Net.SocketAddress := LeanIn.Runtime.loopback 0
  /-- Bound on one stream's local unsent write buffer in bytes. -/
  maxSendBufferBytes : Nat := 16384
  /-- Bound on the number of parked stream-open requests on this connection. -/
  maxPendingOpens : Nat := 16

/-- Read-only observation of one connection's protocol status and driver counters. -/
structure ConnectionObservation where
  status : Quic.Connection.Engine.Status := .handshaking
  handshakeComplete : Bool := false
  handshakeConfirmed : Bool := false
  closeInfo : Option Quic.Connection.Engine.CloseInfo := none
  datagramsSent : Nat := 0
  datagramsReceived : Nat := 0
  bytesSent : Nat := 0
  bytesReceived : Nat := 0
  /-- Remaining peer-granted bidirectional stream credit, or `none` before the peer's
  transport parameters are known. -/
  peerStreamCreditBidi : Option Nat := none
  /-- Remaining peer-granted unidirectional stream credit, or `none` before the peer's
  transport parameters are known. -/
  peerStreamCreditUni : Option Nat := none
  /-- Number of stream-open requests parked in the bounded admission FIFO. -/
  pendingStreamOpens : Nat := 0
  /-- Number of times an outgoing datagram reused a driver-owned owner-lane output buffer.
  This counts driver buffer reuse only, not any allocation or copy inside LeanIn. -/
  sendBufferReuses : Nat := 0
  /-- Driver-owned count of per-operation cancellation arms registered on parked pending
  entries: one for a stop observer and one for an absolute deadline arm. Re-arming the owner
  select for already-parked arms and withdrawing an arm do not increment it; an immediate
  operation and an already-fired stop/already-due deadline resolve before registration and leave
  it unchanged. Counts driver registrations only, with no token/identity exposure. -/
  cancelArmRegistrations : Nat := 0
  deriving Repr, DecidableEq, BEq

/-- Why a live `TurnContext` stream operation could not be applied immediately. -/
inductive OpDeferCause where
  | streamFlowControl
  | connectionFlowControl
  | bufferCapacity
  | streamLimit
  | draining
  | closed
  | turnBudget
  deriving Repr, DecidableEq, BEq

/-- Outcome of a live `TurnContext` stream operation: applied with its result, deferred with a
typed cause while the caller retains its input, or refused with a typed driver error. -/
inductive StreamOp (α : Type) where
  | ok (value : α)
  | deferred (cause : OpDeferCause)
  | refused (error : DriverError)
  deriving Repr

/-- Result of a live `TurnContext` write: bytes accepted in this call and whether a requested
write-half FIN was applied. -/
structure WriteAccepted where
  accepted : Nat
  finApplied : Bool
  deriving Repr, DecidableEq, BEq

/-- The outcome of a bounded ByteArray stream read: data with an optional FIN marker, or a peer
reset or stop-sending notification with its application error code. -/
inductive ReadBytesResult where
  | data (bytes : ByteArray) (fin : Bool)
  | reset (code : Nat)
  | stopped (code : Nat)
  deriving DecidableEq, BEq

instance : Repr ReadBytesResult where
  reprPrec result _ :=
    match result with
    | .data bytes fin => s!"ReadBytesResult.data {reprStr bytes.toList} {fin}"
    | .reset code => s!"ReadBytesResult.reset {code}"
    | .stopped code => s!"ReadBytesResult.stopped {code}"

/-- The outcome of a bounded stream read: data with an optional FIN marker, or a peer reset or
stop-sending notification with its application error code. -/
inductive ReadResult where
  | data (bytes : Quic.Bytes) (fin : Bool)
  | reset (code : Nat)
  | stopped (code : Nat)
  deriving Repr, DecidableEq, BEq

end QuicDriver
