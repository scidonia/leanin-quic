import Quic.Error
import Quic.Handshake
import Quic.Tls
import Tls.Handshake

/-!
# Native handshake event and error mapping

Pure translation from `sc-tls-lean`'s `Tls.Handshake` vocabulary into the `Quic` handshake seam
and RFC 9001 binding:

* `Error` carries either a binding refusal (`Quic.TlsError`) or a native refusal that has no
  binding close-code counterpart; `toTlsError`, `toHandshakeError`, and `closeCode` project it.
* `tlsPhaseOfNative`, `nativePhaseOf`, `directionOfNative`, and `suiteOfNative` convert phases,
  directions, and cipher suites.
* `eventOfNative` maps output chunks to phase-tagged `Quic.Bytes`, traffic secrets to
  `Quic.TrafficSecret`, and completion records to `Quic.HandshakeComplete` with the peer 0x39
  payload (absent, present-empty, or nonempty) and UTF-8 selected ALPN. Emitted secret and
  completion suites must pass `Quic.allowedCipherSuites`, and an empty ALPN is refused.
* `errorOfNative` maps `KeyUpdate` and alert-carrying refusals to binding handshake errors and
  close codes, while alert-less and server-identity refusals stay typed `.native`.
* `eventsOfNative` lifts the event list in emission order, stopping at the first refusal;
  `processNativeEvents` folds the mapped events through `Quic.processEvents`.

These functions are pure; no native state is opened and no peer byte is produced.
-/

namespace QuicTls

/-- A refusal translated from the native TLS handshake session: either a binding refusal with a
QUIC close code, or a native refusal with no binding close code. -/
inductive Error where
  | binding (cause : Quic.TlsError)
  | native (cause : Tls.Handshake.Error)
  deriving Repr, BEq

namespace Error

/-- The binding refusal carried by a `.binding` error; `none` for a native error. -/
def toTlsError : Error → Option Quic.TlsError
  | .binding cause => some cause
  | .native _ => none

/-- The handshake-seam refusal carried by a binding handshake error; `none` for any other
binding refusal or a native error. -/
def toHandshakeError : Error → Option Quic.HandshakeError
  | .binding (.handshake cause) => some cause
  | .binding _ => none
  | .native _ => none

/-- The QUIC close code of a binding refusal; `none` for a native error, where no alert was
sent and no close code is fabricated. -/
def closeCode : Error → Option Nat
  | .binding cause => some (Quic.closeErrorCode cause)
  | .native _ => none

end Error

/-- Map a native TLS phase to a QUIC TLS phase. -/
def tlsPhaseOfNative : Tls.Handshake.Phase → Quic.TlsPhase
  | .plaintext => .plaintext
  | .early => .early
  | .handshake => .handshake
  | .application => .application

/-- Map a QUIC TLS phase to its native TLS spelling. -/
def nativePhaseOf : Quic.TlsPhase → Tls.Handshake.Phase
  | .plaintext => .plaintext
  | .early => .early
  | .handshake => .handshake
  | .application => .application

/-- Map a native secret direction to its QUIC packet-protection direction. -/
def directionOfNative : Tls.Handshake.Direction → Quic.Direction
  | .clientToServer => .client
  | .serverToClient => .server

/-- Map a native cipher suite to its QUIC spelling. `aes256GcmSha384` maps to the QUIC
`.aes256GcmSha384` so the allowlist check can refuse it. -/
def suiteOfNative : Tls.Handshake.CipherSuite → Quic.CipherSuite
  | .aes128GcmSha256 => .aes128GcmSha256
  | .chacha20Poly1305Sha256 => .chacha20Poly1305Sha256
  | .aes256GcmSha384 => .aes256GcmSha384

/-- Map a native cipher suite under the QUIC allowlist, refusing any suite outside
`Quic.allowedCipherSuites` with `.cipherSuiteNotAllowed`. -/
private def allowedSuiteOfNative (suite : Tls.Handshake.CipherSuite) :
    Except Quic.TlsError Quic.CipherSuite :=
  let mapped := suiteOfNative suite
  if Quic.cipherSuiteAllowed mapped then .ok mapped
  else .error .cipherSuiteNotAllowed

/-- Translate a native traffic-secret event, preserving phase, direction, suite, and secret
bytes while enforcing the cipher-suite allowlist. -/
private def trafficSecretOfNative (secret : Tls.Handshake.Secret) :
    Except Quic.TlsError Quic.TrafficSecret :=
  match allowedSuiteOfNative secret.suite with
  | .error e => .error e
  | .ok suite =>
      .ok { phase := tlsPhaseOfNative secret.phase
            direction := directionOfNative secret.direction
            suite := suite
            secret := secret.bytes.toList }

/-- Translate a native completion even, preserving absent versus present-empty versus nonempty
peer 0x39 payloads, mapping the selected ALPN to UTF-8 bytes, refusing an empty ALPN, and
enforcing the cipher-suite allowlist on the negotiated suite. -/
private def completionOfNative (complete : Tls.Handshake.Complete) :
    Except Quic.TlsError Quic.HandshakeComplete :=
  match allowedSuiteOfNative complete.suite with
  | .error e => .error e
  | .ok _ =>
      if complete.alpn.isEmpty then
        .error .alpnNotNegotiated
      else
        .ok { peerTransportParameters := complete.extensionPayload.map ByteArray.toList
              selectedAlpn := some complete.alpn.toUTF8.toList }

/-- Translate one native handshake event into a QUIC handshake-seam event. -/
def eventOfNative : Tls.Handshake.Event → Except Quic.TlsError Quic.HandshakeEvent
  | .output phase bytes =>
      .ok (.output (tlsPhaseOfNative phase) bytes.toList)
  | .secret secret =>
      match trafficSecretOfNative secret with
      | .error e => .error e
      | .ok trafficSecret => .ok (.secret trafficSecret)
  | .complete complete =>
      match completionOfNative complete with
      | .error e => .error e
      | .ok completion => .ok (.complete completion)

/-- Translate an ordered native event list in emission order, stopping at the first refusal. -/
def eventsOfNative : List Tls.Handshake.Event →
    Except Quic.TlsError (List Quic.HandshakeEvent)
  | [] => .ok []
  | event :: rest =>
      match eventOfNative event with
      | .error e => .error e
      | .ok mapped =>
          match eventsOfNative rest with
          | .error e => .error e
          | .ok tail => .ok (mapped :: tail)

/-- Translate a native session refusal. `KeyUpdate` and refusals carrying an outbound alert map
to binding handshake errors so their QUIC close code is defined; refusals without an alert and
server-identity load or match failures stay `.native` with no fabricated close code. -/
def errorOfNative : Tls.Handshake.Error → Error
  | .keyUpdate => .binding (.handshake .keyUpdate)
  | .refused cause alert =>
      match alert with
      | some code => .binding (.handshake (.alert code))
      | none => .native (.refused cause none)
  | .peerCertificateRequired alert =>
      match alert with
      | some code => .binding (.handshake (.alert code))
      | none => .native (.peerCertificateRequired none)
  | .serverCertificate => .native .serverCertificate
  | .serverKey => .native .serverKey
  | .serverKeyCheck => .native .serverKeyCheck

/-- Project an ordered native event list into the RFC 9001 binding: translate every event, then
fold the result through `Quic.processEvents` to produce crypto writes, installed keys, peer
transport parameters, selected ALPN, and completion. Any refusal aborts the projection. -/
def processNativeEvents (config : Quic.TlsConfig) (prim : Quic.CryptoPrimitives)
    (events : List Tls.Handshake.Event) : Except Quic.TlsError Quic.TlsResult :=
  match eventsOfNative events with
  | .error e => .error e
  | .ok mapped => Quic.processEvents config prim mapped

end QuicTls
