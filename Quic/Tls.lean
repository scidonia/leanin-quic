import Quic.Error
import Quic.Handshake
import Quic.Keys
import Quic.Protection
import Quic.TransportParams

/-!
# RFC 9001 TLS binding mapping

`Quic.Tls` maps raw TLS handshake progress to QUIC encryption levels and CRYPTO streams, carries
the `quic_transport_parameters` extension (0x39) through the structural transport-parameter
codec, converts TLS alerts and binding errors to QUIC close codes, enforces the supported
cipher-suite allowlist while deriving packet keys through the P2 key schedule, and gates QUIC
key updates on 1-RTT handshake confirmation and acknowledgment of the current phase.

The module is pure and FFI-free: TLS session behavior arrives through `Quic.Handshake`, time and
datagrams stay outside the core, and no connection engine or concrete TLS adapter is defined
here.
-/

namespace Quic

/-- QUIC encryption levels (RFC 9001 §4.1). -/
inductive EncryptionLevel where
  | initial | zeroRtt | handshake | oneRtt
  deriving Repr, DecidableEq, BEq

/-- CRYPTO frame streams for the encryption levels that carry handshake bytes (RFC 9001 §4.1.3). -/
inductive CryptoStream where
  | initial | handshake | oneRtt
  deriving Repr, DecidableEq, BEq

/-- The `quic_transport_parameters` TLS extension type (RFC 9001 §8.2). -/
def quicTransportParametersExtensionId : Nat := 0x39

/-- The transport CONNECTION_CLOSE frame type carrying a QUIC error code (RFC 9000 §19.19). -/
def tlsCloseFrameType : Nat := 0x1c

/-- The cipher suites this core supports for QUIC packet protection. -/
def allowedCipherSuites : List CipherSuite :=
  [.aes128GcmSha256, .chacha20Poly1305Sha256]

/-- Whether a cipher suite has a QUIC header-protection and key-schedule definition here. -/
def cipherSuiteAllowed (suite : CipherSuite) : Bool :=
  match suite with
  | .aes128GcmSha256 => true
  | .chacha20Poly1305Sha256 => true
  | .aes256GcmSha384 => false
  | .aes128Ccm8Sha256 => false

/-- The AEAD algorithm for a supported cipher suite. -/
def cipherSuiteAead (suite : CipherSuite) : Option AeadAlgorithm :=
  match suite with
  | .aes128GcmSha256 => some .aes128Gcm
  | .chacha20Poly1305Sha256 => some .chacha20Poly1305
  | .aes256GcmSha384 => none
  | .aes128Ccm8Sha256 => none

/-- Map a TLS phase to its QUIC encryption level (RFC 9001 §4.1). -/
def phaseLevel : TlsPhase → EncryptionLevel
  | .plaintext => .initial
  | .early => .zeroRtt
  | .handshake => .handshake
  | .application => .oneRtt

/-- The CRYPTO stream for a TLS phase; 0-RTT early data carries no CRYPTO stream
(RFC 9001 §4.1.3, §8.3). -/
def phaseCryptoStream : TlsPhase → Option CryptoStream
  | .plaintext => some .initial
  | .early => none
  | .handshake => some .handshake
  | .application => some .oneRtt

/-- Convert a TLS alert description into the CRYPTO_ERROR range (RFC 9001 §4.8). -/
def alertCloseCode (alert : UInt8) : Nat :=
  0x0100 + alert.toNat

/-- Map a binding refusal to its QUIC connection error code. -/
def closeErrorCode : TlsError → Nat
  | .handshake (.alert alert) => alertCloseCode alert
  | .handshake .keyUpdate => 0x010a
  | .missingTransportParametersExtension => 0x016d
  | .malformedTransportParameters _ => 0x08
  | .alpnNotNegotiated => 0x0178
  | .cipherSuiteNotAllowed => 0x012f
  | .cryptoInZeroRtt => 0x0a
  | .zeroRttUnsupported => 0x0a
  | .secretPhaseNotApplicable => 0x0a
  | .keyUpdateOnlyOneRtt => 0x0e
  | .keyUpdateBeforeConfirmed => 0x0e
  | .keyUpdateNotAcknowledged => 0x0e
  | .localTransportParametersInvalid _ => 0x01
  | .crypto _ => 0x01
  | .protection _ => 0x01

/-- Local configuration for a TLS binding session. -/
structure TlsConfig where
  role : HandshakeRole
  localTransportParameters : TransportParameters
  offeredCipherSuites : List CipherSuite := allowedCipherSuites
  alpnProtocols : List Bytes := []
  deriving Repr, DecidableEq, BEq

/-- Encode local transport parameters into the 0x39 extension payload. -/
def encodeLocalTransportParameters (tp : TransportParameters) : Except TlsError Bytes :=
  match encodeTransportParameters tp with
  | .error e => .error (.localTransportParametersInvalid e)
  | .ok bytes => .ok bytes

/-- Build the seam configuration with the local transport parameters extension present. -/
def makeHandshakeConfig (config : TlsConfig) : Except TlsError HandshakeConfig :=
  match encodeLocalTransportParameters config.localTransportParameters with
  | .error e => .error e
  | .ok payload =>
      .ok { role := config.role
            offeredCipherSuites := config.offeredCipherSuites
            localTransportParameters := some payload
            alpnProtocols := config.alpnProtocols }

/-- Decode the peer's 0x39 extension payload; absence is distinct from a present empty
payload. -/
def decodePeerTransportParameters (payload : Option Bytes) :
    Except TlsError TransportParameters :=
  match payload with
  | none => .error .missingTransportParametersExtension
  | some bytes =>
      match decodeTransportParameters bytes with
      | .error e => .error (.malformedTransportParameters e)
      | .ok tp => .ok tp

/-- A TLS handshake output mapped to a QUIC encryption level and CRYPTO stream. -/
structure CryptoWrite where
  phase : TlsPhase
  level : EncryptionLevel
  stream : CryptoStream
  data : Bytes
  deriving Repr, DecidableEq, BEq

/-- Traffic keys derived for an installed TLS secret. -/
structure InstalledKeys where
  phase : TlsPhase
  level : EncryptionLevel
  direction : Direction
  suite : CipherSuite
  keys : PacketKeys
  deriving Repr, DecidableEq, BEq

/-- Accumulated result of mapping a handshake event stream. -/
structure TlsResult where
  crypto : List CryptoWrite := []
  keys : List InstalledKeys := []
  peerTransportParameters : Option TransportParameters := none
  selectedAlpn : Option Bytes := none
  complete : Bool := false
  deriving Repr, DecidableEq, BEq

/-- Map a handshake output chunk to its encryption level and CRYPTO stream. 0-RTT output is
refused because CRYPTO frames are prohibited at 0-RTT (RFC 9001 §4.1.3, §8.3). -/
def mapCryptoOutput (phase : TlsPhase) (data : Bytes) : Except TlsError CryptoWrite :=
  match phaseCryptoStream phase with
  | some stream =>
      .ok { phase := phase, level := phaseLevel phase, stream := stream, data := data }
  | none => .error .cryptoInZeroRtt

/-- Install a TLS traffic secret under the local cipher-suite allowlist and derive its packet
keys. Plaintext secrets are not applicable (Initial keys come from the DCID) and early secrets
are refused while 0-RTT is unsupported. -/
def mapSecret (prim : CryptoPrimitives) (trafficSecret : TrafficSecret) :
    Except TlsError InstalledKeys :=
  if cipherSuiteAllowed trafficSecret.suite then
    match trafficSecret.phase with
    | .plaintext => .error .secretPhaseNotApplicable
    | .early => .error .zeroRttUnsupported
    | .handshake | .application =>
        match cipherSuiteAead trafficSecret.suite with
        | none => .error .cipherSuiteNotAllowed
        | some alg =>
            match derivePacketKeys prim alg trafficSecret.secret with
            | .error e => .error (.crypto e)
            | .ok keys =>
                .ok { phase := trafficSecret.phase
                      level := phaseLevel trafficSecret.phase
                      direction := trafficSecret.direction
                      suite := trafficSecret.suite
                      keys := keys }
  else .error .cipherSuiteNotAllowed

/-- Derive Initial packet keys for one direction from the client's Destination Connection ID. -/
def deriveInitialPacketKeys (prim : CryptoPrimitives) (dcid : Bytes) (direction : Direction) :
    Except TlsError PacketKeys :=
  match deriveInitialKeys prim dcid direction with
  | .error e => .error (.crypto e)
  | .ok keys => .ok keys

/-- Whether a selected ALPN protocol satisfies the configured offer list. -/
def alpnMatches (offered : List Bytes) (selected : Option Bytes) : Bool :=
  match offered with
  | [] => true
  | _ =>
      match selected with
      | none => false
      | some protocol => decide (protocol ∈ offered)

/-- Apply one handshake event to the accumulated result. -/
def applyEvent (config : TlsConfig) (prim : CryptoPrimitives) (result : TlsResult)
    (event : HandshakeEvent) : Except TlsError TlsResult :=
  match event with
  | .output phase data =>
      match mapCryptoOutput phase data with
      | .error e => .error e
      | .ok write => .ok { result with crypto := result.crypto ++ [write] }
  | .secret trafficSecret =>
      match mapSecret prim trafficSecret with
      | .error e => .error e
      | .ok installed => .ok { result with keys := result.keys ++ [installed] }
  | .complete completion =>
      match decodePeerTransportParameters completion.peerTransportParameters with
      | .error e => .error e
      | .ok tp =>
          if alpnMatches config.alpnProtocols completion.selectedAlpn then
            .ok { result with
                  peerTransportParameters := some tp
                  selectedAlpn := completion.selectedAlpn
                  complete := true }
          else .error .alpnNotNegotiated

/-- Fold handshake events in emission order, stopping at the first refusal. -/
def processEventsAux (config : TlsConfig) (prim : CryptoPrimitives) :
    List HandshakeEvent → TlsResult → Except TlsError TlsResult
  | [], result => .ok result
  | event :: rest, result =>
      match applyEvent config prim result event with
      | .error e => .error e
      | .ok next => processEventsAux config prim rest next

/-- Map an ordered handshake event list to QUIC crypto writes, installed keys, and completion
data. Any refusal aborts the whole mapping with its typed `TlsError`. -/
def processEvents (config : TlsConfig) (prim : CryptoPrimitives)
    (events : List HandshakeEvent) : Except TlsError TlsResult :=
  processEventsAux config prim events {}

/-- Per-connection state governing QUIC key updates (RFC 9001 §6.1, §6.7). -/
structure KeyUpdateState where
  confirmed : Bool
  updatesInitiated : Nat
  currentPhaseAcknowledged : Bool
  deriving Repr, DecidableEq, BEq

/-- Whether a key update is permitted at an encryption level and state. Only 1-RTT keys may be
updated, only after handshake confirmation, and subsequent updates require acknowledgment of
the current phase. -/
def keyUpdatePermitted (level : EncryptionLevel) (state : KeyUpdateState) : Bool :=
  level == .oneRtt && state.confirmed &&
    (state.updatesInitiated == 0 || state.currentPhaseAcknowledged)

/-- Begin a QUIC key update after checking the 1-RTT, confirmation, and acknowledgment rules,
then applying P2's `startKeyUpdate` and requiring a fresh acknowledgment for the next update. -/
def initiateKeyUpdate (prim : CryptoPrimitives) (level : EncryptionLevel)
    (state : KeyUpdateState) (send : PacketSendState) :
    Except TlsError (KeyUpdateState × PacketSendState) :=
  match level with
  | .oneRtt =>
      if state.confirmed then
        if state.updatesInitiated = 0 ∨ state.currentPhaseAcknowledged then
          match startKeyUpdate prim send with
          | .error e => .error (.protection e)
          | .ok send' =>
              .ok ({ state with
                     updatesInitiated := state.updatesInitiated + 1
                     currentPhaseAcknowledged := false }, send')
        else .error .keyUpdateNotAcknowledged
      else .error .keyUpdateBeforeConfirmed
  | .initial => .error .keyUpdateOnlyOneRtt
  | .zeroRtt => .error .keyUpdateOnlyOneRtt
  | .handshake => .error .keyUpdateOnlyOneRtt

end Quic
