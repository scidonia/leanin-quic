import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Handshake
import QuicCheck.Vectors.Crypto

/-!
# Behavior contracts for `Quic.Tls`

Public-API checks over the RFC 9001 TLS binding mapping: TLS phase to QUIC encryption level and
CRYPTO stream assignment with 0-RTT refusal, the `quic_transport_parameters` extension 0x39 and
handshake configuration, alert and binding-error close codes, the cipher-suite allowlist and
traffic-secret key installation, Initial packet key derivation, event-stream folding over
scripted handshake events with completion and ALPN rules, and key-update gating with state and
send-state transitions.
-/

namespace QuicCheck
namespace Contracts
namespace Tls

open Quic
open QuicCheck
open QuicCheck.TestCrypto
open QuicCheck.Vectors.Handshake

private def hb (s : String) : Bytes := hexBytes s

private def v (n : Nat) (h : n < 2 ^ 62) : Varint := ⟨n, h⟩

private def okBytes (b : Bytes) : Except TlsError Bytes := .ok b
private def okTp (tp : TransportParameters) : Except TlsError TransportParameters := .ok tp
private def errTp (e : TlsError) : Except TlsError TransportParameters := .error e
private def okConfig (c : HandshakeConfig) : Except TlsError HandshakeConfig := .ok c
private def okWrite (w : CryptoWrite) : Except TlsError CryptoWrite := .ok w
private def errWrite (e : TlsError) : Except TlsError CryptoWrite := .error e
private def okInstalled (i : InstalledKeys) : Except TlsError InstalledKeys := .ok i
private def errInstalled (e : TlsError) : Except TlsError InstalledKeys := .error e
private def okKeys (k : PacketKeys) : Except TlsError PacketKeys := .ok k
private def errKeys (e : TlsError) : Except TlsError PacketKeys := .error e
private def okResult (r : TlsResult) : Except TlsError TlsResult := .ok r
private def errResult (e : TlsError) : Except TlsError TlsResult := .error e
private def okKU (p : KeyUpdateState × PacketSendState) :
    Except TlsError (KeyUpdateState × PacketSendState) := .ok p
private def errKU (e : TlsError) :
    Except TlsError (KeyUpdateState × PacketSendState) := .error e
private def okCryptoKeys (k : PacketKeys) : Except CryptoError PacketKeys := .ok k

private def okOpt {α β : Type} : Except α β → Option β
  | .ok value => some value
  | .error _ => none

private def writeFields (w : CryptoWrite) :
    TlsPhase × EncryptionLevel × CryptoStream × Bytes :=
  (w.phase, w.level, w.stream, w.data)

private def tpBasic : TransportParameters :=
  { maxIdleTimeout := some (v 1000 (by decide))
    initialMaxData := some (v 1048576 (by decide)) }

private def tpEncoded : Bytes :=
  [0x01, 0x02, 0x43, 0xe8, 0x04, 0x04, 0x80, 0x10, 0x00, 0x00]

private def tpRich : TransportParameters :=
  { maxIdleTimeout := some (v 500 (by decide))
    maxUdpPayloadSize := some (v 1200 (by decide))
    initialMaxStreamDataBidiLocal := some (v 4096 (by decide))
    disableActiveMigration := true
    initialSourceConnectionId := some [0xaa, 0xbb] }

private def invalidTpCid : TransportParameters :=
  { originalDestinationConnectionId := some (List.replicate 21 (0 : UInt8)) }

private def invalidTpToken : TransportParameters :=
  { statelessResetToken := some (List.replicate 15 (0x01 : UInt8)) }

private def alpnH3 : Bytes := [0x68, 0x33]
private def alpnH2 : Bytes := [0x68, 0x32]

private def baseTlsConfig : TlsConfig :=
  { role := .client
    localTransportParameters := tpBasic
    offeredCipherSuites := [.aes128GcmSha256, .aes256GcmSha384]
    alpnProtocols := [alpnH3] }

private def fakeHandshakeConfig : HandshakeConfig :=
  { role := .client
    offeredCipherSuites := [.aes128GcmSha256, .aes256GcmSha384]
    localTransportParameters := some tpEncoded
    alpnProtocols := [alpnH3] }

private def secretAes : Bytes := List.replicate 32 (0x11 : UInt8)
private def secretCha : Bytes := List.replicate 32 (0x22 : UInt8)
private def secretAesApp : Bytes := List.replicate 32 (0x33 : UInt8)
private def secretChaApp : Bytes := List.replicate 32 (0x44 : UInt8)

private def tsHsClientAes : TrafficSecret :=
  { phase := .handshake, direction := .client, suite := .aes128GcmSha256, secret := secretAes }

private def tsHsServerCha : TrafficSecret :=
  { phase := .handshake, direction := .server, suite := .chacha20Poly1305Sha256,
    secret := secretCha }

private def tsAppClientAes : TrafficSecret :=
  { phase := .application, direction := .client, suite := .aes128GcmSha256,
    secret := secretAesApp }

private def tsAppServerCha : TrafficSecret :=
  { phase := .application, direction := .server, suite := .chacha20Poly1305Sha256,
    secret := secretChaApp }

private def derivedKeys (alg : AeadAlgorithm) (secret : Bytes) : PacketKeys :=
  match derivePacketKeys testPrimitives alg secret with
  | .ok keys => keys
  | .error _ => ⟨alg, [], [], [], []⟩

private def installedHsClientAes : InstalledKeys :=
  { phase := .handshake, level := .handshake, direction := .client,
    suite := .aes128GcmSha256, keys := derivedKeys .aes128Gcm secretAes }

private def installedHsServerCha : InstalledKeys :=
  { phase := .handshake, level := .handshake, direction := .server,
    suite := .chacha20Poly1305Sha256, keys := derivedKeys .chacha20Poly1305 secretCha }

private def installedAppClientAes : InstalledKeys :=
  { phase := .application, level := .oneRtt, direction := .client,
    suite := .aes128GcmSha256, keys := derivedKeys .aes128Gcm secretAesApp }

private def installedAppServerCha : InstalledKeys :=
  { phase := .application, level := .oneRtt, direction := .server,
    suite := .chacha20Poly1305Sha256, keys := derivedKeys .chacha20Poly1305 secretChaApp }

private def dcid : Bytes := hb "8394c8f03e515708"

private def a1ClientSecret : Bytes :=
  hb "c00cf151ca5be075ed0ebfb5c80323c42d6b7db67881289af4008f1f6c357aea"
private def a1ClientKey : Bytes := hb "1f369613dd76d5467730efcbe3b1a22d"
private def a1ClientIv : Bytes := hb "fa044b2f42a3fd3b46fb255c"
private def a1ClientHp : Bytes := hb "9f50449e04a0e810283a1e9933adedd2"
private def a1ServerSecret : Bytes :=
  hb "3c199828fd139efd216c155ad844cc81fb82fa8d7446fa7d78be803acdda951b"
private def a1ServerKey : Bytes := hb "cf3a5331653c364c88f0f379b6067e37"
private def a1ServerIv : Bytes := hb "0ac1493ca1905853b0bba03e"
private def a1ServerHp : Bytes := hb "c206b8d9b9f0f37644430b490eeaa314"

private def initialClientKeys : PacketKeys :=
  ⟨.aes128Gcm, a1ClientSecret, a1ClientKey, a1ClientIv, a1ClientHp⟩

private def initialServerKeys : PacketKeys :=
  ⟨.aes128Gcm, a1ServerSecret, a1ServerKey, a1ServerIv, a1ServerHp⟩

private def updatedClientKeys : PacketKeys :=
  match updateKeys testPrimitives initialClientKeys with
  | .ok keys => keys
  | .error _ => initialClientKeys

private def updatedClientKeysTwice : PacketKeys :=
  match updateKeys testPrimitives updatedClientKeys with
  | .ok keys => keys
  | .error _ => updatedClientKeys

private def sendBefore : PacketSendState :=
  { keys := initialClientKeys, phase := false, encrypted := 7 }

private def completionBasic : HandshakeComplete :=
  { peerTransportParameters := some tpEncoded, selectedAlpn := some alpnH3 }

private def completionAbsentTp : HandshakeComplete :=
  { peerTransportParameters := none, selectedAlpn := some alpnH3 }

private def completionMalformedTp : HandshakeComplete :=
  { peerTransportParameters := some [0x00], selectedAlpn := some alpnH3 }

private def completionNoAlpn : HandshakeComplete :=
  { peerTransportParameters := some tpEncoded, selectedAlpn := none }

private def completionWrongAlpn : HandshakeComplete :=
  { peerTransportParameters := some tpEncoded, selectedAlpn := some alpnH2 }

private def completionEmptyAlpn : HandshakeComplete :=
  { peerTransportParameters := some tpEncoded, selectedAlpn := some [] }

private def completionPresentEmptyTp : HandshakeComplete :=
  { peerTransportParameters := some [], selectedAlpn := none }

private def feedEvents (script : FakeScript) (config : HandshakeConfig)
    (phase : TlsPhase) (bytes : Bytes) : Except HandshakeError (List HandshakeEvent) :=
  let h := scriptedHandshake script
  match h.start config with
  | .error e => .error e
  | .ok (state, startEvents) =>
      match h.feed state phase bytes with
      | .error e => .error e
      | .ok (_, feedEvents) => .ok (startEvents ++ feedEvents)

private def drainEvents (script : FakeScript) (config : HandshakeConfig) :
    Except HandshakeError (List HandshakeEvent) :=
  let h := scriptedHandshake script
  match h.start config with
  | .error e => .error e
  | .ok (state, startEvents) =>
      match h.drain state with
      | .error e => .error e
      | .ok (_, drainEvents) => .ok (startEvents ++ drainEvents)

private def processFed (tlsConfig : TlsConfig) (script : FakeScript)
    (phase : TlsPhase) (bytes : Bytes) : Except TlsError TlsResult :=
  match feedEvents script fakeHandshakeConfig phase bytes with
  | .error e => .error (.handshake e)
  | .ok events => processEvents tlsConfig testPrimitives events

private def processDrained (tlsConfig : TlsConfig) (script : FakeScript) :
    Except TlsError TlsResult :=
  match drainEvents script fakeHandshakeConfig with
  | .error e => .error (.handshake e)
  | .ok events => processEvents tlsConfig testPrimitives events

/-- Phase-to-level and CRYPTO-stream mapping, exact write field bindings, and the 0-RTT refusal
paired with valid plaintext, handshake, and application controls. -/
def phaseMappingCases : List CheckCase :=
  let plaintextResult := mapCryptoOutput .plaintext [0x01]
  let handshakeResult := mapCryptoOutput .handshake []
  let applicationResult := mapCryptoOutput .application [0x02, 0x03]
  let earlyResult := mapCryptoOutput .early [0x01]
  let earlyEmptyResult := mapCryptoOutput .early []
  [ checkEq "level/plaintext-initial" EncryptionLevel.initial (phaseLevel .plaintext)
  , checkEq "level/early-zeroRtt" EncryptionLevel.zeroRtt (phaseLevel .early)
  , checkEq "level/handshake-handshake" EncryptionLevel.handshake (phaseLevel .handshake)
  , checkEq "level/application-oneRtt" EncryptionLevel.oneRtt (phaseLevel .application)
  , checkEq "stream/plaintext-initial" (some CryptoStream.initial)
      (phaseCryptoStream .plaintext)
  , checkEq "stream/early-none" (none : Option CryptoStream)
      (phaseCryptoStream .early)
  , checkEq "stream/handshake-handshake" (some CryptoStream.handshake)
      (phaseCryptoStream .handshake)
  , checkEq "stream/application-oneRtt" (some CryptoStream.oneRtt)
      (phaseCryptoStream .application)
  , checkEq "output/plaintext-fields" (some (writeFields ⟨.plaintext, .initial, .initial, [0x01]⟩))
      ((match plaintextResult with | .ok w => some (writeFields w) | .error _ => none))
  , checkEq "output/handshake-empty-data-fields"
      (some (writeFields ⟨.handshake, .handshake, .handshake, []⟩))
      ((match handshakeResult with | .ok w => some (writeFields w) | .error _ => none))
  , checkEq "output/application-fields"
      (some (writeFields ⟨.application, .oneRtt, .oneRtt, [0x02, 0x03]⟩))
      ((match applicationResult with | .ok w => some (writeFields w) | .error _ => none))
  , checkEq "output/plaintext-level-stream-relation" true
      (match plaintextResult with
       | .ok w =>
           w.phase == .plaintext && w.level == phaseLevel .plaintext &&
           some w.stream == phaseCryptoStream .plaintext && w.data == [0x01]
       | .error _ => false)
  , checkEq "output/handshake-level-stream-relation" true
      (match handshakeResult with
       | .ok w =>
           w.phase == .handshake && w.level == phaseLevel .handshake &&
           some w.stream == phaseCryptoStream .handshake && w.data == []
       | .error _ => false)
  , checkEq "output/application-level-stream-relation" true
      (match applicationResult with
       | .ok w =>
           w.phase == .application && w.level == phaseLevel .application &&
           some w.stream == phaseCryptoStream .application && w.data == [0x02, 0x03]
       | .error _ => false)
  , checkEq "output/plaintext-accepted"
      (okWrite ⟨.plaintext, .initial, .initial, [0x01]⟩) plaintextResult
  , checkEq "output/handshake-empty-data-preserved"
      (okWrite ⟨.handshake, .handshake, .handshake, []⟩) handshakeResult
  , checkEq "output/application-accepted"
      (okWrite ⟨.application, .oneRtt, .oneRtt, [0x02, 0x03]⟩) applicationResult
  , checkEq "output/early-refused" (errWrite .cryptoInZeroRtt) earlyResult
  , checkEq "output/early-empty-refused" (errWrite .cryptoInZeroRtt) earlyEmptyResult
  , checkEq "output/control-plaintext-after-refusal"
      (okWrite ⟨.plaintext, .initial, .initial, [0x01]⟩) (mapCryptoOutput .plaintext [0x01])
  , checkEq "output/control-handshake-after-refusal"
      (okWrite ⟨.handshake, .handshake, .handshake, []⟩) (mapCryptoOutput .handshake [])
  , checkEq "output/control-application-after-refusal"
      (okWrite ⟨.application, .oneRtt, .oneRtt, [0x02, 0x03]⟩)
      (mapCryptoOutput .application [0x02, 0x03])
  ]

/-- Transport-parameters extension id and local encoding, handshake configuration preservation,
and peer decoding with absent, present-empty, valid, and malformed payloads paired with controls. -/
def transportParameterCases : List CheckCase :=
  let expectedConfig : HandshakeConfig :=
    { role := .client
      offeredCipherSuites := [.aes128GcmSha256, .aes256GcmSha384]
      localTransportParameters := some tpEncoded
      alpnProtocols := [alpnH3] }
  let emptyLocalConfig : TlsConfig :=
    { role := .server, localTransportParameters := {},
      offeredCipherSuites := allowedCipherSuites, alpnProtocols := [] }
  let expectedEmptyLocalConfig : HandshakeConfig :=
    { role := .server, offeredCipherSuites := allowedCipherSuites,
      localTransportParameters := some [], alpnProtocols := [] }
  let invalidCidConfig : TlsConfig :=
    { baseTlsConfig with localTransportParameters := invalidTpCid }
  let invalidTokenConfig : TlsConfig :=
    { baseTlsConfig with localTransportParameters := invalidTpToken }
  let richRoundTrip : Except TlsError TransportParameters :=
    match encodeLocalTransportParameters tpRich with
    | .ok bytes => decodePeerTransportParameters (some bytes)
    | .error e => .error e
  let decodedBasicFields :
      Option (Option Varint × Option Varint × Bool × Option Bytes) :=
    match decodePeerTransportParameters (some tpEncoded) with
    | .ok tp =>
        some (tp.maxIdleTimeout, tp.initialMaxData, tp.disableActiveMigration,
              tp.initialSourceConnectionId)
    | .error _ => none
  [ checkEq "extension/id" 0x39 quicTransportParametersExtensionId
  , checkEq "encode/basic" (okBytes tpEncoded) (encodeLocalTransportParameters tpBasic)
  , checkEq "encode/empty" (okBytes []) (encodeLocalTransportParameters {})
  , checkEq "encode/invalid-cid-length"
      (Except.error (.localTransportParametersInvalid .invalidCidLength) :
        Except TlsError Bytes)
      (encodeLocalTransportParameters invalidTpCid)
  , checkEq "encode/invalid-token-length"
      (Except.error (.localTransportParametersInvalid .invalidLength) :
        Except TlsError Bytes)
      (encodeLocalTransportParameters invalidTpToken)
  , checkEq "config/encodes-local-present" (okConfig expectedConfig)
      (makeHandshakeConfig baseTlsConfig)
  , checkEq "config/role-bound" (some HandshakeRole.client)
      ((okOpt (makeHandshakeConfig baseTlsConfig)).map (fun c => c.role))
  , checkEq "config/offered-suites-bound-including-disallowed"
      (some [CipherSuite.aes128GcmSha256, CipherSuite.aes256GcmSha384])
      ((okOpt (makeHandshakeConfig baseTlsConfig)).map (fun c => c.offeredCipherSuites))
  , checkEq "config/alpn-bound" (some [alpnH3])
      ((okOpt (makeHandshakeConfig baseTlsConfig)).map (fun c => c.alpnProtocols))
  , checkEq "config/local-transport-parameters-present" (some (some tpEncoded))
      ((okOpt (makeHandshakeConfig baseTlsConfig)).map (fun c => c.localTransportParameters))
  , checkEq "config/present-empty-local" (okConfig expectedEmptyLocalConfig)
      (makeHandshakeConfig emptyLocalConfig)
  , checkEq "config/present-empty-local-distinct-from-absent"
      (some (some ([] : Bytes)))
      ((okOpt (makeHandshakeConfig
        { baseTlsConfig with localTransportParameters := {} })).map
        (fun c => c.localTransportParameters))
  , checkEq "config/invalid-local-cid-refused"
      (Except.error (.localTransportParametersInvalid .invalidCidLength) :
        Except TlsError HandshakeConfig)
      (makeHandshakeConfig invalidCidConfig)
  , checkEq "config/invalid-local-token-refused"
      (Except.error (.localTransportParametersInvalid .invalidLength) :
        Except TlsError HandshakeConfig)
      (makeHandshakeConfig invalidTokenConfig)
  , checkEq "decode/absent-refused" (errTp .missingTransportParametersExtension)
      (decodePeerTransportParameters none)
  , checkEq "decode/present-empty-ok-control" (okTp {})
      (decodePeerTransportParameters (some []))
  , checkEq "decode/absent-distinct-from-present-empty" false
      (decodePeerTransportParameters none == decodePeerTransportParameters (some []))
  , checkEq "decode/basic-ok-control" (okTp tpBasic)
      (decodePeerTransportParameters (some tpEncoded))
  , checkEq "decode/basic-field-bindings"
      (some (some (v 1000 (by decide)), some (v 1048576 (by decide)), false,
             (none : Option Bytes)))
      decodedBasicFields
  , checkEq "decode/roundtrip-rich" (okTp tpRich) richRoundTrip
  , checkEq "decode/malformed-truncated"
      (errTp (.malformedTransportParameters .truncated))
      (decodePeerTransportParameters (some [0x00]))
  , checkEq "decode/malformed-duplicate"
      (errTp (.malformedTransportParameters .duplicateParameter))
      (decodePeerTransportParameters (some [0x01, 0x01, 0x01, 0x01, 0x01, 0x02]))
  , checkEq "decode/malformed-invalid-length"
      (errTp (.malformedTransportParameters .invalidLength))
      (decodePeerTransportParameters (some [0x02, 0x01, 0x00]))
  , checkEq "decode/control-valid-after-malformed" (okTp tpBasic)
      (decodePeerTransportParameters (some tpEncoded))
  ]

/-- Alert descriptions and every binding-error constructor mapped to exact QUIC close codes,
with the transport CONNECTION_CLOSE frame type and alert controls in the same group. -/
def closeCodeCases : List CheckCase :=
  let alerts : List UInt8 := [0x00, 0x0a, 0x28, 0x70, 0xff]
  [ checkEq "frame/transport-connection-close" 0x1c tlsCloseFrameType
  , checkEq "alert/0x00" 0x0100 (alertCloseCode 0x00)
  , checkEq "alert/0x0a" 0x010a (alertCloseCode 0x0a)
  , checkEq "alert/0x28" 0x0128 (alertCloseCode 0x28)
  , checkEq "alert/0x70" 0x0170 (alertCloseCode 0x70)
  , checkEq "alert/0xff" 0x01ff (alertCloseCode 0xff)
  , checkEq "alert/every-code-equals-base-plus-alert" true
      (alerts.all fun alert => alertCloseCode alert == 0x0100 + alert.toNat)
  , checkEq "error/alert-0x00-control" 0x0100 (closeErrorCode (.handshake (.alert 0x00)))
  , checkEq "error/alert-0x0a-control" 0x010a (closeErrorCode (.handshake (.alert 0x0a)))
  , checkEq "error/alert-0x28" 0x0128 (closeErrorCode (.handshake (.alert 0x28)))
  , checkEq "error/alert-0x70" 0x0170 (closeErrorCode (.handshake (.alert 0x70)))
  , checkEq "error/key-update-message" 0x010a (closeErrorCode (.handshake .keyUpdate))
  , checkEq "error/key-update-distinct-constructor" false
      (TlsError.handshake .keyUpdate == TlsError.handshake (.alert 0x0a))
  , checkEq "error/missing-transport-parameters" 0x016d
      (closeErrorCode .missingTransportParametersExtension)
  , checkEq "error/malformed-transport-parameters-truncated" 0x08
      (closeErrorCode (.malformedTransportParameters .truncated))
  , checkEq "error/malformed-transport-parameters-duplicate" 0x08
      (closeErrorCode (.malformedTransportParameters .duplicateParameter))
  , checkEq "error/alpn-not-negotiated" 0x0178 (closeErrorCode .alpnNotNegotiated)
  , checkEq "error/cipher-suite-not-allowed" 0x012f
      (closeErrorCode .cipherSuiteNotAllowed)
  , checkEq "error/crypto-in-zero-rtt" 0x0a (closeErrorCode .cryptoInZeroRtt)
  , checkEq "error/zero-rtt-unsupported" 0x0a (closeErrorCode .zeroRttUnsupported)
  , checkEq "error/secret-phase-not-applicable" 0x0a
      (closeErrorCode .secretPhaseNotApplicable)
  , checkEq "error/key-update-only-one-rtt" 0x0e
      (closeErrorCode .keyUpdateOnlyOneRtt)
  , checkEq "error/key-update-before-confirmed" 0x0e
      (closeErrorCode .keyUpdateBeforeConfirmed)
  , checkEq "error/key-update-not-acknowledged" 0x0e
      (closeErrorCode .keyUpdateNotAcknowledged)
  , checkEq "error/local-transport-parameters-invalid" 0x01
      (closeErrorCode (.localTransportParametersInvalid .truncated))
  , checkEq "error/crypto-cause" 0x01
      (closeErrorCode (.crypto .invalidSecretLength))
  , checkEq "error/protection-cause" 0x01
      (closeErrorCode (.protection .truncated))
  , checkEq "error/protection-crypto-cause" 0x01
      (closeErrorCode (.protection (.crypto .invalidKeyLength)))
  ]

/-- Cipher-suite allowlist, AEAD mapping, and traffic-secret installation binding every
`InstalledKeys` field and derived key material to the input secret and P2 derivation, with
refusals paired with valid controls. -/
def cipherSuiteKeyCases : List CheckCase :=
  let disallowedAes : TrafficSecret := { tsHsClientAes with suite := .aes256GcmSha384 }
  let disallowedCcm : TrafficSecret := { tsAppServerCha with suite := .aes128Ccm8Sha256 }
  let plaintextSecret : TrafficSecret := { tsHsClientAes with phase := .plaintext }
  let earlySecret : TrafficSecret := { tsHsClientAes with phase := .early }
  let shortSecret : TrafficSecret :=
    { tsHsClientAes with secret := List.replicate 31 (0x11 : UInt8) }
  let handshakeResult := mapSecret testPrimitives tsHsClientAes
  let applicationResult := mapSecret testPrimitives tsAppServerCha
  [ checkEq "allowlist/value"
      [CipherSuite.aes128GcmSha256, CipherSuite.chacha20Poly1305Sha256]
      allowedCipherSuites
  , checkEq "allowlist/aes128-true" true (cipherSuiteAllowed .aes128GcmSha256)
  , checkEq "allowlist/chacha-true" true (cipherSuiteAllowed .chacha20Poly1305Sha256)
  , checkEq "allowlist/aes256-false" false (cipherSuiteAllowed .aes256GcmSha384)
  , checkEq "allowlist/ccm8-false" false (cipherSuiteAllowed .aes128Ccm8Sha256)
  , checkEq "aead/aes128" (some AeadAlgorithm.aes128Gcm)
      (cipherSuiteAead .aes128GcmSha256)
  , checkEq "aead/chacha" (some AeadAlgorithm.chacha20Poly1305)
      (cipherSuiteAead .chacha20Poly1305Sha256)
  , checkEq "aead/aes256-none" (none : Option AeadAlgorithm)
      (cipherSuiteAead .aes256GcmSha384)
  , checkEq "aead/ccm8-none" (none : Option AeadAlgorithm)
      (cipherSuiteAead .aes128Ccm8Sha256)
  , checkEq "keys/handshake-client-aes128" (okInstalled installedHsClientAes)
      handshakeResult
  , checkEq "keys/handshake-server-chacha" (okInstalled installedHsServerCha)
      (mapSecret testPrimitives tsHsServerCha)
  , checkEq "keys/application-client-aes128" (okInstalled installedAppClientAes)
      (mapSecret testPrimitives tsAppClientAes)
  , checkEq "keys/application-server-chacha" (okInstalled installedAppServerCha)
      applicationResult
  , checkEq "keys/fields-bind-inputs" true
      (match handshakeResult with
       | .ok installed =>
           installed.phase == tsHsClientAes.phase &&
           installed.level == phaseLevel tsHsClientAes.phase &&
           installed.direction == tsHsClientAes.direction &&
           installed.suite == tsHsClientAes.suite &&
           installed.keys.secret == tsHsClientAes.secret &&
           installed.keys == derivedKeys .aes128Gcm tsHsClientAes.secret
       | .error _ => false)
  , checkEq "keys/application-fields-bind-inputs" true
      (match applicationResult with
       | .ok installed =>
           installed.phase == tsAppServerCha.phase &&
           installed.level == .oneRtt &&
           installed.direction == tsAppServerCha.direction &&
           installed.suite == tsAppServerCha.suite &&
           installed.keys.secret == tsAppServerCha.secret &&
           installed.keys == derivedKeys .chacha20Poly1305 tsAppServerCha.secret
       | .error _ => false)
  , checkEq "keys/handshake-aes128-equals-p2-derivation" true
      (match handshakeResult, derivePacketKeys testPrimitives .aes128Gcm secretAes with
       | .ok installed, .ok keys => installed.keys == keys
       | _, _ => false)
  , checkEq "keys/application-chacha-equals-p2-derivation" true
      (match applicationResult,
             derivePacketKeys testPrimitives .chacha20Poly1305 secretChaApp with
       | .ok installed, .ok keys => installed.keys == keys
       | _, _ => false)
  , checkEq "keys/aes128-key-length" (some 16)
      ((okOpt handshakeResult).map (fun i => i.keys.key.length))
  , checkEq "keys/aes128-iv-length" (some 12)
      ((okOpt handshakeResult).map (fun i => i.keys.iv.length))
  , checkEq "keys/aes128-hp-length" (some 16)
      ((okOpt handshakeResult).map (fun i => i.keys.hpKey.length))
  , checkEq "keys/chacha-key-length" (some 32)
      ((okOpt applicationResult).map (fun i => i.keys.key.length))
  , checkEq "keys/chacha-iv-length" (some 12)
      ((okOpt applicationResult).map (fun i => i.keys.iv.length))
  , checkEq "keys/chacha-hp-length" (some 32)
      ((okOpt applicationResult).map (fun i => i.keys.hpKey.length))
  , checkEq "keys/aes128-algorithm" (some AeadAlgorithm.aes128Gcm)
      ((okOpt handshakeResult).map (fun i => i.keys.algorithm))
  , checkEq "keys/chacha-algorithm" (some AeadAlgorithm.chacha20Poly1305)
      ((okOpt applicationResult).map (fun i => i.keys.algorithm))
  , checkEq "keys/disallowed-aes256" (errInstalled .cipherSuiteNotAllowed)
      (mapSecret testPrimitives disallowedAes)
  , checkEq "keys/disallowed-ccm8" (errInstalled .cipherSuiteNotAllowed)
      (mapSecret testPrimitives disallowedCcm)
  , checkEq "keys/plaintext-refused" (errInstalled .secretPhaseNotApplicable)
      (mapSecret testPrimitives plaintextSecret)
  , checkEq "keys/early-refused" (errInstalled .zeroRttUnsupported)
      (mapSecret testPrimitives earlySecret)
  , checkEq "keys/short-secret-refused"
      (errInstalled (.crypto .invalidSecretLength))
      (mapSecret testPrimitives shortSecret)
  , checkEq "config/preserves-disallowed-offered-suite"
      (some [CipherSuite.aes128GcmSha256, CipherSuite.aes256GcmSha384])
      ((okOpt (makeHandshakeConfig baseTlsConfig)).map (fun c => c.offeredCipherSuites))
  , checkEq "config/disallowed-offered-suite-refused-for-secret"
      (errInstalled .cipherSuiteNotAllowed)
      (mapSecret testPrimitives disallowedAes)
  , checkEq "keys/control-valid-install" (okInstalled installedHsClientAes)
      (mapSecret testPrimitives tsHsClientAes)
  ]

/-- Initial packet key derivation for a known Destination Connection ID against RFC 9001
Appendix A.1 and the P2 derivation relation, with overlong-DCID refusals paired with a valid
control. -/
def initialKeyCases : List CheckCase :=
  let longDcid : Bytes := List.replicate 21 (0 : UInt8)
  let clientResult := deriveInitialPacketKeys testPrimitives dcid .client
  let serverResult := deriveInitialPacketKeys testPrimitives dcid .server
  [ checkEq "initial/client-rfc-a1-keys" (okKeys initialClientKeys) clientResult
  , checkEq "initial/server-rfc-a1-keys" (okKeys initialServerKeys) serverResult
  , checkEq "initial/client-matches-p2" (okCryptoKeys initialClientKeys)
      (deriveInitialKeys testPrimitives dcid .client)
  , checkEq "initial/server-matches-p2" (okCryptoKeys initialServerKeys)
      (deriveInitialKeys testPrimitives dcid .server)
  , checkEq "initial/client-direction-and-a1-relation" true
      (match clientResult, deriveInitialKeys testPrimitives dcid .client with
       | .ok keys, .ok p2 =>
           keys == p2 && keys.algorithm == .aes128Gcm &&
           keys.secret.length == 32 && keys.key.length == 16 &&
           keys.iv.length == 12 && keys.hpKey.length == 16
       | _, _ => false)
  , checkEq "initial/server-direction-and-a1-relation" true
      (match serverResult, deriveInitialKeys testPrimitives dcid .server with
       | .ok keys, .ok p2 =>
           keys == p2 && keys.algorithm == .aes128Gcm &&
           keys.secret.length == 32 && keys.key.length == 16 &&
           keys.iv.length == 12 && keys.hpKey.length == 16
       | _, _ => false)
  , checkEq "initial/overlong-dcid-client-refused"
      (errKeys (.crypto .invalidCidLength))
      (deriveInitialPacketKeys testPrimitives longDcid .client)
  , checkEq "initial/overlong-dcid-server-refused"
      (errKeys (.crypto .invalidCidLength))
      (deriveInitialPacketKeys testPrimitives longDcid .server)
  , checkEq "initial/control-valid-dcid-after-refusal"
      (okKeys initialClientKeys)
      (deriveInitialPacketKeys testPrimitives dcid .client)
  ]

/-- Event-stream folding over scripted handshake events and explicit event lists: ordered crypto
writes and installed keys, completion payload and ALPN bindings, empty and output-only controls,
and each refusal paired with a valid control. -/
def eventStreamCases : List CheckCase :=
  let configWithAlpn : TlsConfig := baseTlsConfig
  let configNoAlpn : TlsConfig := { baseTlsConfig with alpnProtocols := [] }
  let mixedScript : FakeScript :=
    { startReply := .events [HandshakeEvent.output .plaintext [0x01, 0x02]]
      feedReplies :=
        [ .events
            [ HandshakeEvent.secret tsHsClientAes
            , HandshakeEvent.output .handshake [0x0a]
            , HandshakeEvent.secret tsAppServerCha
            , HandshakeEvent.complete completionBasic
            , HandshakeEvent.output .application [0x0b, 0x0c] ] ] }
  let mixedExpected : TlsResult :=
    { crypto :=
        [ ⟨.plaintext, .initial, .initial, [0x01, 0x02]⟩
        , ⟨.handshake, .handshake, .handshake, [0x0a]⟩
        , ⟨.application, .oneRtt, .oneRtt, [0x0b, 0x0c]⟩ ]
      keys := [installedHsClientAes, installedAppServerCha]
      peerTransportParameters := some tpBasic
      selectedAlpn := some alpnH3
      complete := true }
  let drainScript : FakeScript :=
    { startReply := .events [HandshakeEvent.output .handshake [0x0d]]
      drainReply := .events
        [ HandshakeEvent.secret tsHsClientAes
        , HandshakeEvent.complete completionBasic ] }
  let drainExpected : TlsResult :=
    { crypto := [⟨.handshake, .handshake, .handshake, [0x0d]⟩]
      keys := [installedHsClientAes]
      peerTransportParameters := some tpBasic
      selectedAlpn := some alpnH3
      complete := true }
  let earlyEvents : List HandshakeEvent :=
    [ HandshakeEvent.output .plaintext [0x01]
    , HandshakeEvent.output .early [0x02] ]
  let earlyControlEvents : List HandshakeEvent :=
    [ HandshakeEvent.output .plaintext [0x01]
    , HandshakeEvent.output .handshake [0x02] ]
  let disallowedSecretEvents : List HandshakeEvent :=
    [ HandshakeEvent.output .plaintext [0x01]
    , HandshakeEvent.secret { tsHsClientAes with suite := .aes256GcmSha384 } ]
  let validSecretEvents : List HandshakeEvent :=
    [ HandshakeEvent.output .plaintext [0x01]
    , HandshakeEvent.secret tsHsClientAes ]
  let missingTpEvents : List HandshakeEvent :=
    [ HandshakeEvent.output .plaintext [0x01]
    , HandshakeEvent.complete completionAbsentTp ]
  let malformedTpEvents : List HandshakeEvent :=
    [ HandshakeEvent.output .plaintext [0x01]
    , HandshakeEvent.complete completionMalformedTp ]
  let validCompletionEvents : List HandshakeEvent :=
    [ HandshakeEvent.output .plaintext [0x01]
    , HandshakeEvent.complete completionBasic ]
  [ checkEq "scripted/mixed-ordered-result" (okResult mixedExpected)
      (processFed configWithAlpn mixedScript .plaintext [0x00])
  , checkEq "scripted/mixed-crypto-order" (some mixedExpected.crypto)
      ((okOpt (processFed configWithAlpn mixedScript .plaintext [0x00])).map
        (fun r => r.crypto))
  , checkEq "scripted/mixed-keys-order" (some mixedExpected.keys)
      ((okOpt (processFed configWithAlpn mixedScript .plaintext [0x00])).map
        (fun r => r.keys))
  , checkEq "scripted/mixed-peer-transport-parameters" (some (some tpBasic))
      ((okOpt (processFed configWithAlpn mixedScript .plaintext [0x00])).map
        (fun r => r.peerTransportParameters))
  , checkEq "scripted/mixed-selected-alpn" (some (some alpnH3))
      ((okOpt (processFed configWithAlpn mixedScript .plaintext [0x00])).map
        (fun r => r.selectedAlpn))
  , checkEq "scripted/mixed-complete" (some true)
      ((okOpt (processFed configWithAlpn mixedScript .plaintext [0x00])).map
        (fun r => r.complete))
  , checkEq "scripted/drained-result" (okResult drainExpected)
      (processDrained configWithAlpn drainScript)
  , checkEq "events/empty-list" (okResult {})
      (processEvents configWithAlpn testPrimitives [])
  , checkEq "events/output-only-empty-bytes"
      (okResult { crypto := [⟨.handshake, .handshake, .handshake, []⟩] })
      (processEvents configWithAlpn testPrimitives
        [HandshakeEvent.output .handshake []])
  , checkEq "events/early-output-aborts" (errResult .cryptoInZeroRtt)
      (processEvents configWithAlpn testPrimitives earlyEvents)
  , checkEq "events/early-control-valid" (okResult
      { crypto :=
          [ ⟨.plaintext, .initial, .initial, [0x01]⟩
          , ⟨.handshake, .handshake, .handshake, [0x02]⟩ ] })
      (processEvents configWithAlpn testPrimitives earlyControlEvents)
  , checkEq "events/disallowed-secret-aborts" (errResult .cipherSuiteNotAllowed)
      (processEvents configWithAlpn testPrimitives disallowedSecretEvents)
  , checkEq "events/disallowed-secret-control-valid" (okResult
      { crypto := [⟨.plaintext, .initial, .initial, [0x01]⟩]
        keys := [installedHsClientAes] })
      (processEvents configWithAlpn testPrimitives validSecretEvents)
  , checkEq "events/missing-peer-transport-parameters-aborts"
      (errResult .missingTransportParametersExtension)
      (processEvents configWithAlpn testPrimitives missingTpEvents)
  , checkEq "events/malformed-peer-transport-parameters-aborts"
      (errResult (.malformedTransportParameters .truncated))
      (processEvents configWithAlpn testPrimitives malformedTpEvents)
  , checkEq "events/valid-completion-control" (okResult
      { crypto := [⟨.plaintext, .initial, .initial, [0x01]⟩]
        peerTransportParameters := some tpBasic
        selectedAlpn := some alpnH3
        complete := true })
      (processEvents configWithAlpn testPrimitives validCompletionEvents)
  , checkEq "events/alpn-missing-aborts" (errResult .alpnNotNegotiated)
      (processEvents configWithAlpn testPrimitives
        [HandshakeEvent.complete completionNoAlpn])
  , checkEq "events/alpn-unoffered-aborts" (errResult .alpnNotNegotiated)
      (processEvents configWithAlpn testPrimitives
        [HandshakeEvent.complete completionWrongAlpn])
  , checkEq "events/alpn-empty-selection-aborts" (errResult .alpnNotNegotiated)
      (processEvents configWithAlpn testPrimitives
        [HandshakeEvent.complete completionEmptyAlpn])
  , checkEq "events/alpn-valid-control" (okResult
      { peerTransportParameters := some tpBasic
        selectedAlpn := some alpnH3
        complete := true })
      (processEvents configWithAlpn testPrimitives
        [HandshakeEvent.complete completionBasic])
  , checkEq "events/no-alpn-config-accepts-absent"
      (okResult
        { peerTransportParameters := some tpBasic
          selectedAlpn := none
          complete := true })
      (processEvents configNoAlpn testPrimitives
        [HandshakeEvent.complete completionNoAlpn])
  , checkEq "events/present-empty-tp-with-empty-alpn-config"
      (okResult
        { peerTransportParameters := some {}
          selectedAlpn := none
          complete := true })
      (processEvents configNoAlpn testPrimitives
        [HandshakeEvent.complete completionPresentEmptyTp])
  ]

/-- Key-update permission across 1-RTT, non-1-RTT, confirmation, and acknowledgment boundary
states, exact gate refusals paired with valid controls, and exact state and send-state
transitions bound to P2 `updateKeys`. -/
def keyUpdateCases : List CheckCase :=
  let permittedFirst : KeyUpdateState :=
    { confirmed := true, updatesInitiated := 0, currentPhaseAcknowledged := false }
  let permittedFirstAcked : KeyUpdateState :=
    { confirmed := true, updatesInitiated := 0, currentPhaseAcknowledged := true }
  let unconfirmed : KeyUpdateState :=
    { confirmed := false, updatesInitiated := 0, currentPhaseAcknowledged := true }
  let subsequentUnacked : KeyUpdateState :=
    { confirmed := true, updatesInitiated := 1, currentPhaseAcknowledged := false }
  let subsequentAcked : KeyUpdateState :=
    { confirmed := true, updatesInitiated := 1, currentPhaseAcknowledged := true }
  let expectedFirstState : KeyUpdateState :=
    { confirmed := true, updatesInitiated := 1, currentPhaseAcknowledged := false }
  let expectedFirstSend : PacketSendState :=
    { keys := updatedClientKeys, phase := true, encrypted := 0 }
  let firstResult := initiateKeyUpdate testPrimitives .oneRtt permittedFirst sendBefore
  let sendAfterFirst : PacketSendState :=
    { keys := updatedClientKeys, phase := true, encrypted := 4 }
  let expectedSecondState : KeyUpdateState :=
    { confirmed := true, updatesInitiated := 2, currentPhaseAcknowledged := false }
  let expectedSecondSend : PacketSendState :=
    { keys := updatedClientKeysTwice, phase := false, encrypted := 0 }
  let secondResult :=
    initiateKeyUpdate testPrimitives .oneRtt subsequentAcked sendAfterFirst
  [ checkEq "permit/one-rtt-first-unacknowledged" true
      (keyUpdatePermitted .oneRtt permittedFirst)
  , checkEq "permit/one-rtt-first-acknowledged" true
      (keyUpdatePermitted .oneRtt permittedFirstAcked)
  , checkEq "permit/one-rtt-subsequent-acknowledged" true
      (keyUpdatePermitted .oneRtt subsequentAcked)
  , checkEq "permit/one-rtt-subsequent-unacknowledged" false
      (keyUpdatePermitted .oneRtt subsequentUnacked)
  , checkEq "permit/one-rtt-unconfirmed" false
      (keyUpdatePermitted .oneRtt unconfirmed)
  , checkEq "permit/initial-refused" false
      (keyUpdatePermitted .initial permittedFirst)
  , checkEq "permit/zero-rtt-refused" false
      (keyUpdatePermitted .zeroRtt permittedFirst)
  , checkEq "permit/handshake-refused" false
      (keyUpdatePermitted .handshake permittedFirst)
  , checkEq "permit/initial-refused-when-acked" false
      (keyUpdatePermitted .initial subsequentAcked)
  , checkEq "permit/zero-rtt-refused-when-acked" false
      (keyUpdatePermitted .zeroRtt subsequentAcked)
  , checkEq "permit/handshake-refused-when-acked" false
      (keyUpdatePermitted .handshake subsequentAcked)
  , checkEq "gate/non-one-rtt-initial" (errKU .keyUpdateOnlyOneRtt)
      (initiateKeyUpdate testPrimitives .initial permittedFirst sendBefore)
  , checkEq "gate/non-one-rtt-zero-rtt" (errKU .keyUpdateOnlyOneRtt)
      (initiateKeyUpdate testPrimitives .zeroRtt permittedFirst sendBefore)
  , checkEq "gate/non-one-rtt-handshake" (errKU .keyUpdateOnlyOneRtt)
      (initiateKeyUpdate testPrimitives .handshake permittedFirst sendBefore)
  , checkEq "gate/unconfirmed" (errKU .keyUpdateBeforeConfirmed)
      (initiateKeyUpdate testPrimitives .oneRtt unconfirmed sendBefore)
  , checkEq "gate/subsequent-unacknowledged" (errKU .keyUpdateNotAcknowledged)
      (initiateKeyUpdate testPrimitives .oneRtt subsequentUnacked sendBefore)
  , checkEq "update/first-unacknowledged-permitted"
      (okKU (expectedFirstState, expectedFirstSend)) firstResult
  , checkEq "update/first-state-fields" (some (true, 1, false))
      (match firstResult with
       | .ok (state, _) =>
           some (state.confirmed, state.updatesInitiated, state.currentPhaseAcknowledged)
       | .error _ => none)
  , checkEq "update/first-send-fields" (some (true, 0))
      (match firstResult with
       | .ok (_, send) => some (send.phase, send.encrypted)
       | .error _ => none)
  , checkEq "update/first-hp-key-preserved" true
      (match firstResult with
       | .ok (_, send) => send.keys.hpKey == sendBefore.keys.hpKey
       | .error _ => false)
  , checkEq "update/first-algorithm-preserved" true
      (match firstResult with
       | .ok (_, send) => send.keys.algorithm == sendBefore.keys.algorithm
       | .error _ => false)
  , checkEq "update/first-keys-match-p2-update" true
      (match firstResult, updateKeys testPrimitives sendBefore.keys with
       | .ok (_, send), .ok next => send.keys == next
       | _, _ => false)
  , checkEq "update/subsequent-acknowledged-permitted"
      (okKU (expectedSecondState, expectedSecondSend)) secondResult
  , checkEq "update/subsequent-state-fields" (some (true, 2, false))
      (match secondResult with
       | .ok (state, _) =>
           some (state.confirmed, state.updatesInitiated, state.currentPhaseAcknowledged)
       | .error _ => none)
  , checkEq "update/subsequent-send-fields" (some (false, 0))
      (match secondResult with
       | .ok (_, send) => some (send.phase, send.encrypted)
       | .error _ => none)
  , checkEq "update/subsequent-keys-match-p2-update" true
      (match secondResult, updateKeys testPrimitives sendAfterFirst.keys with
       | .ok (_, send), .ok next => send.keys == next
       | _, _ => false)
  , checkEq "update/p2-update-keys-control" (okCryptoKeys updatedClientKeys)
      (updateKeys testPrimitives initialClientKeys)
  , checkEq "update/control-first-after-refusal"
      (okKU (expectedFirstState, expectedFirstSend)) firstResult
  ]

def groups : List CheckGroup :=
  [ { name := "contract/tls/phase-mapping", cases := phaseMappingCases }
  , { name := "contract/tls/transport-parameters", cases := transportParameterCases }
  , { name := "contract/tls/close-codes", cases := closeCodeCases }
  , { name := "contract/tls/cipher-suite-keys", cases := cipherSuiteKeyCases }
  , { name := "contract/tls/initial-keys", cases := initialKeyCases }
  , { name := "contract/tls/event-stream", cases := eventStreamCases }
  , { name := "contract/tls/key-update", cases := keyUpdateCases }
  ]

end Tls
end Contracts
end QuicCheck
