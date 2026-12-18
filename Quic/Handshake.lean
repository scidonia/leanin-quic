import Quic.Error
import Quic.Keys

/-!
# Fakeable TLS handshake seam

`Handshake S` is a pure interface over a raw TLS 1.3 handshake session. Its phases name TLS
progress (`plaintext`, `early`, `handshake`, `application`), and its operations return outgoing
TLS bytes tagged with their phase, exported traffic secrets, and completion data, or a typed
`HandshakeError`. The seam is FFI-free and independent of IO, clocks, and sockets; a
deterministic fake and a concrete session adapter can both implement it.
-/

namespace Quic

/-- The TLS phase at which a handshake event is produced. -/
inductive TlsPhase where
  | plaintext | early | handshake | application
  deriving Repr, DecidableEq, BEq

/-- The endpoint role of a handshake session. -/
inductive HandshakeRole where
  | client | server
  deriving Repr, DecidableEq, BEq

/-- TLS 1.3 cipher suites. -/
inductive CipherSuite where
  | aes128GcmSha256
  | chacha20Poly1305Sha256
  | aes256GcmSha384
  | aes128Ccm8Sha256
  deriving Repr, DecidableEq, BEq

/-- An exported traffic secret with its TLS phase, direction, and negotiated suite. -/
structure TrafficSecret where
  phase : TlsPhase
  direction : Direction
  suite : CipherSuite
  secret : Bytes
  deriving Repr, DecidableEq, BEq

/-- Data delivered when the TLS handshake completes. -/
structure HandshakeComplete where
  peerTransportParameters : Option Bytes
  selectedAlpn : Option Bytes
  deriving Repr, DecidableEq, BEq

/-- Events emitted by a handshake operation, in emission order. -/
inductive HandshakeEvent where
  | output (phase : TlsPhase) (data : Bytes)
  | secret (trafficSecret : TrafficSecret)
  | complete (completion : HandshakeComplete)
  deriving Repr, DecidableEq, BEq

/-- Configuration supplied when a handshake session starts. -/
structure HandshakeConfig where
  role : HandshakeRole
  offeredCipherSuites : List CipherSuite
  localTransportParameters : Option Bytes
  alpnProtocols : List Bytes
  deriving Repr, DecidableEq, BEq

/-- A pure raw TLS handshake session interface. -/
structure Handshake (S : Type) where
  start : HandshakeConfig → Except HandshakeError (S × List HandshakeEvent)
  feed : S → TlsPhase → Bytes → Except HandshakeError (S × List HandshakeEvent)
  drain : S → Except HandshakeError (S × List HandshakeEvent)
  abort : S → Except HandshakeError (S × List HandshakeEvent)

/-- The outgoing phase-tagged byte chunks of an event list, in original order. -/
def HandshakeEvent.outputList : List HandshakeEvent → List (TlsPhase × Bytes)
  | [] => []
  | event :: rest =>
      match event with
      | .output phase data => (phase, data) :: HandshakeEvent.outputList rest
      | .secret _ => HandshakeEvent.outputList rest
      | .complete _ => HandshakeEvent.outputList rest

/-- The exported traffic secrets of an event list, in original order. -/
def HandshakeEvent.secretList : List HandshakeEvent → List TrafficSecret
  | [] => []
  | event :: rest =>
      match event with
      | .output _ _ => HandshakeEvent.secretList rest
      | .secret trafficSecret => trafficSecret :: HandshakeEvent.secretList rest
      | .complete _ => HandshakeEvent.secretList rest

end Quic
