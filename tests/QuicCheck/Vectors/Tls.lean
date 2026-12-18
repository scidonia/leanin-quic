import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Crypto

/-!
# RFC 9001 TLS binding mapping check vectors

Deterministic checks over `Quic.Tls` with `QuicCheck.TestCrypto.testPrimitives`: phase-to-level
and CRYPTO-stream mapping including 0-RTT refusal, transport-parameters extension encoding,
decoding, and absence, alert and binding-error close codes, cipher-suite allowlist and packet
key derivation, Initial-key derivation, event-stream processing with completion and ALPN
checks, and key-update gating paired with valid controls.
-/

namespace QuicCheck
namespace Vectors
namespace Tls

open Quic
open QuicCheck
open QuicCheck.TestCrypto

private def hb (s : String) : Bytes := hexBytes s

private def v (n : Nat) (h : n < 2 ^ 62) : Varint := ⟨n, h⟩

private def okBytesTls (b : Bytes) : Except TlsError Bytes := .ok b
private def okTp (tp : TransportParameters) : Except TlsError TransportParameters := .ok tp
private def errTp (e : TlsError) : Except TlsError TransportParameters := .error e
private def okConfig (c : HandshakeConfig) : Except TlsError HandshakeConfig := .ok c
private def okWrite (w : CryptoWrite) : Except TlsError CryptoWrite := .ok w
private def okInstalled (i : InstalledKeys) : Except TlsError InstalledKeys := .ok i
private def errInstalled (e : TlsError) : Except TlsError InstalledKeys := .error e
private def okKeys (k : PacketKeys) : Except TlsError PacketKeys := .ok k
private def errKeys (e : TlsError) : Except TlsError PacketKeys := .error e
private def okResult (r : TlsResult) : Except TlsError TlsResult := .ok r
private def errResult (e : TlsError) : Except TlsError TlsResult := .error e
private def okKU (p : KeyUpdateState × PacketSendState) :
    Except TlsError (KeyUpdateState × PacketSendState) := .ok p
private def errKU (e : TlsError) : Except TlsError (KeyUpdateState × PacketSendState) := .error e

private def okOpt {α β : Type} : Except α β → Option β
  | .ok value => some value
  | .error _ => none

private def tpBasic : TransportParameters :=
  { maxIdleTimeout := some (v 1000 (by decide))
    initialMaxData := some (v 1048576 (by decide)) }

private def tpEncoded : Bytes :=
  [0x01, 0x02, 0x43, 0xe8, 0x04, 0x04, 0x80, 0x10, 0x00, 0x00]

private def invalidTp : TransportParameters :=
  { originalDestinationConnectionId := some (List.replicate 21 (0 : UInt8)) }

private def alpnH3 : Bytes := [0x68, 0x33]

private def baseConfig : TlsConfig :=
  { role := .client
    localTransportParameters := tpBasic
    offeredCipherSuites := [.aes128GcmSha256, .aes256GcmSha384]
    alpnProtocols := [alpnH3] }

private def secretAes : Bytes := List.replicate 32 (0x11 : UInt8)
private def secretCha : Bytes := List.replicate 32 (0x22 : UInt8)

private def tsHandshakeAes : TrafficSecret :=
  { phase := .handshake, direction := .client, suite := .aes128GcmSha256, secret := secretAes }

private def tsApplicationCha : TrafficSecret :=
  { phase := .application, direction := .server, suite := .chacha20Poly1305Sha256,
    secret := secretCha }

private def keysFor (alg : AeadAlgorithm) (secret : Bytes) : PacketKeys :=
  match derivePacketKeys testPrimitives alg secret with
  | .ok keys => keys
  | .error _ => ⟨alg, [], [], [], []⟩

private def installedHandshakeAes : InstalledKeys :=
  { phase := .handshake, level := .handshake, direction := .client,
    suite := .aes128GcmSha256, keys := keysFor .aes128Gcm secretAes }

private def installedApplicationCha : InstalledKeys :=
  { phase := .application, level := .oneRtt, direction := .server,
    suite := .chacha20Poly1305Sha256, keys := keysFor .chacha20Poly1305 secretCha }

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

private def updatedKeys (keys : PacketKeys) : PacketKeys :=
  match updateKeys testPrimitives keys with
  | .ok next => next
  | .error _ => keys

private def sendBefore : PacketSendState :=
  { keys := initialClientKeys, phase := false, encrypted := 7 }

private def confirmedState : KeyUpdateState :=
  { confirmed := true, updatesInitiated := 0, currentPhaseAcknowledged := false }

private def completionBasic : HandshakeComplete :=
  { peerTransportParameters := some tpEncoded, selectedAlpn := some alpnH3 }

private def completionAbsentTp : HandshakeComplete :=
  { peerTransportParameters := none, selectedAlpn := some alpnH3 }

private def completionMalformedTp : HandshakeComplete :=
  { peerTransportParameters := some [0x00], selectedAlpn := some alpnH3 }

private def completionPresentEmptyTp : HandshakeComplete :=
  { peerTransportParameters := some [], selectedAlpn := none }

/-- Phase-to-level and CRYPTO-stream mapping, including the 0-RTT refusal. -/
def phaseCases : List CheckCase :=
  let earlyRefused : Except TlsError CryptoWrite := .error .cryptoInZeroRtt
  let plaintextControl : Except TlsError CryptoWrite :=
    okWrite ⟨.plaintext, .initial, .initial, [0x01]⟩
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
  , checkEq "output/plaintext-mapped"
      (okWrite ⟨.plaintext, .initial, .initial, [0x01]⟩)
      (mapCryptoOutput .plaintext [0x01])
  , checkEq "output/handshake-empty-data-passed-through"
      (okWrite ⟨.handshake, .handshake, .handshake, []⟩)
      (mapCryptoOutput .handshake [])
  , checkEq "output/application-mapped"
      (okWrite ⟨.application, .oneRtt, .oneRtt, [0x02, 0x03]⟩)
      (mapCryptoOutput .application [0x02, 0x03])
  , checkEq "output/early-refused" earlyRefused (mapCryptoOutput .early [0x01])
  , checkEq "output/control-plaintext-accepted" plaintextControl
      (mapCryptoOutput .plaintext [0x01])
  ]

/-- Transport-parameters extension 0x39 encoding, decoding, absence, and malformed payloads. -/
def transportParamCases : List CheckCase :=
  let expectedConfig : HandshakeConfig :=
    { role := .client
      offeredCipherSuites := [.aes128GcmSha256, .aes256GcmSha384]
      localTransportParameters := some tpEncoded
      alpnProtocols := [alpnH3] }
  let emptyConfig : TlsConfig :=
    { role := .server, localTransportParameters := {},
      offeredCipherSuites := allowedCipherSuites, alpnProtocols := [] }
  let expectedEmptyConfig : HandshakeConfig :=
    { role := .server, offeredCipherSuites := allowedCipherSuites,
      localTransportParameters := some [], alpnProtocols := [] }
  let invalidConfig : TlsConfig :=
    { role := .client, localTransportParameters := invalidTp,
      offeredCipherSuites := allowedCipherSuites, alpnProtocols := [] }
  let roundTripPayload := tpEncoded
  [ checkEq "extension/id" 0x39 quicTransportParametersExtensionId
  , checkEq "encode/basic" (okBytesTls tpEncoded) (encodeLocalTransportParameters tpBasic)
  , checkEq "encode/empty" (okBytesTls []) (encodeLocalTransportParameters {})
  , checkEq "encode/structurally-invalid"
      (Except.error (.localTransportParametersInvalid .invalidCidLength) :
        Except TlsError Bytes)
      (encodeLocalTransportParameters invalidTp)
  , checkEq "config/encodes-local-present" (okConfig expectedConfig)
      (makeHandshakeConfig baseConfig)
  , checkEq "config/present-empty-local"
      (okConfig expectedEmptyConfig) (makeHandshakeConfig emptyConfig)
  , checkEq "config/invalid-local"
      (.error (.localTransportParametersInvalid .invalidCidLength) :
        Except TlsError HandshakeConfig)
      (makeHandshakeConfig invalidConfig)
  , checkEq "decode/absent-refused" (errTp .missingTransportParametersExtension)
      (decodePeerTransportParameters none)
  , checkEq "decode/present-empty-ok" (okTp {}) (decodePeerTransportParameters (some []))
  , checkEq "decode/basic-ok" (okTp tpBasic)
      (decodePeerTransportParameters (some tpEncoded))
  , checkEq "decode/roundtrip" (okTp tpBasic)
      (decodePeerTransportParameters (some roundTripPayload))
  , checkEq "decode/malformed-truncated"
      (errTp (.malformedTransportParameters .truncated))
      (decodePeerTransportParameters (some [0x00]))
  , checkEq "decode/malformed-duplicate"
      (errTp (.malformedTransportParameters .duplicateParameter))
      (decodePeerTransportParameters (some [0x01, 0x01, 0x01, 0x01, 0x01, 0x02]))
  , checkEq "decode/absent-distinct-present-empty" false
      (decodePeerTransportParameters none == decodePeerTransportParameters (some []))
  ]

/-- Alert and binding-error close codes, including CRYPTO_ERROR, KeyUpdate, and ALPN codes. -/
def closeCodeCases : List CheckCase :=
  [ checkEq "frame/transport-connection-close" 0x1c tlsCloseFrameType
  , checkEq "alert/base" 0x0100 (alertCloseCode 0x00)
  , checkEq "alert/unexpected-message" 0x010a (alertCloseCode 0x0a)
  , checkEq "alert/internal-error" 0x0170 (alertCloseCode 0x70)
  , checkEq "error/alert-0x28" 0x0128 (closeErrorCode (.handshake (.alert 0x28)))
  , checkEq "error/alert-0x70" 0x0170 (closeErrorCode (.handshake (.alert 0x70)))
  , checkEq "error/keyUpdate-message" 0x010a (closeErrorCode (.handshake .keyUpdate))
  , checkEq "error/missing-transport-parameters" 0x016d
      (closeErrorCode .missingTransportParametersExtension)
  , checkEq "error/malformed-transport-parameters" 0x08
      (closeErrorCode (.malformedTransportParameters .truncated))
  , checkEq "error/alpn" 0x0178 (closeErrorCode .alpnNotNegotiated)
  , checkEq "error/cipher-suite" 0x012f (closeErrorCode .cipherSuiteNotAllowed)
  , checkEq "error/crypto-in-zero-rtt" 0x0a (closeErrorCode .cryptoInZeroRtt)
  , checkEq "error/zero-rtt-unsupported" 0x0a (closeErrorCode .zeroRttUnsupported)
  , checkEq "error/secret-phase" 0x0a (closeErrorCode .secretPhaseNotApplicable)
  , checkEq "error/key-update-level" 0x0e (closeErrorCode .keyUpdateOnlyOneRtt)
  , checkEq "error/key-update-confirmed" 0x0e (closeErrorCode .keyUpdateBeforeConfirmed)
  , checkEq "error/key-update-ack" 0x0e (closeErrorCode .keyUpdateNotAcknowledged)
  , checkEq "error/local-transport-parameters" 0x01
      (closeErrorCode (.localTransportParametersInvalid .truncated))
  , checkEq "error/crypto-cause" 0x01 (closeErrorCode (.crypto .invalidSecretLength))
  , checkEq "error/protection-cause" 0x01 (closeErrorCode (.protection .truncated))
  , checkEq "error/keyUpdate-equals-alert-0x0a-close"
      (0x010a : Nat) (closeErrorCode (.handshake .keyUpdate))
  , checkEq "error/keyUpdate-refusal-distinct-from-alert"
      false (TlsError.handshake .keyUpdate == TlsError.handshake (.alert 0x0a))
  ]

/-- Cipher-suite allowlist, key derivation through P2, and secret phase refusals. -/
def secretCases : List CheckCase :=
  let disallowedAes : TrafficSecret :=
    { tsHandshakeAes with suite := .aes256GcmSha384 }
  let disallowedCcm : TrafficSecret :=
    { tsHandshakeAes with suite := .aes128Ccm8Sha256 }
  let plaintextSecret : TrafficSecret := { tsHandshakeAes with phase := .plaintext }
  let earlySecret : TrafficSecret := { tsHandshakeAes with phase := .early }
  let shortSecret : TrafficSecret :=
    { tsHandshakeAes with secret := List.replicate 31 (0x11 : UInt8) }
  [ checkEq "allowlist/value"
      [CipherSuite.aes128GcmSha256, CipherSuite.chacha20Poly1305Sha256]
      allowedCipherSuites
  , checkEq "allowlist/aes128" true (cipherSuiteAllowed .aes128GcmSha256)
  , checkEq "allowlist/chacha" true (cipherSuiteAllowed .chacha20Poly1305Sha256)
  , checkEq "allowlist/aes256-refused" false (cipherSuiteAllowed .aes256GcmSha384)
  , checkEq "allowlist/ccm8-refused" false (cipherSuiteAllowed .aes128Ccm8Sha256)
  , checkEq "aead/aes128" (some AeadAlgorithm.aes128Gcm)
      (cipherSuiteAead .aes128GcmSha256)
  , checkEq "aead/chacha" (some AeadAlgorithm.chacha20Poly1305)
      (cipherSuiteAead .chacha20Poly1305Sha256)
  , checkEq "aead/aes256-none" (none : Option AeadAlgorithm)
      (cipherSuiteAead .aes256GcmSha384)
  , checkEq "aead/ccm8-none" (none : Option AeadAlgorithm)
      (cipherSuiteAead .aes128Ccm8Sha256)
  , checkEq "keys/handshake-aes128-installed" (okInstalled installedHandshakeAes)
      (mapSecret testPrimitives tsHandshakeAes)
  , checkEq "keys/application-chacha-installed"
      (okInstalled installedApplicationCha)
      (mapSecret testPrimitives tsApplicationCha)
  , checkEq "keys/aes128-secret-preserved" (some secretAes)
      ((okOpt (mapSecret testPrimitives tsHandshakeAes)).map (fun i => i.keys.secret))
  , checkEq "keys/aes128-algorithm" (AeadAlgorithm.aes128Gcm)
      (installedHandshakeAes.keys.algorithm)
  , checkEq "keys/aes128-derived-key"
      (keysFor .aes128Gcm secretAes)
      (installedHandshakeAes.keys)
  , checkEq "keys/chacha-derived-key"
      (keysFor .chacha20Poly1305 secretCha)
      (installedApplicationCha.keys)
  , checkEq "keys/chacha-key-length" 32 installedApplicationCha.keys.key.length
  , checkEq "keys/chacha-hp-length" 32 installedApplicationCha.keys.hpKey.length
  , checkEq "keys/disallowed-aes256"
      (errInstalled .cipherSuiteNotAllowed)
      (mapSecret testPrimitives disallowedAes)
  , checkEq "keys/disallowed-ccm8"
      (errInstalled .cipherSuiteNotAllowed)
      (mapSecret testPrimitives disallowedCcm)
  , checkEq "keys/plaintext-refused"
      (errInstalled .secretPhaseNotApplicable)
      (mapSecret testPrimitives plaintextSecret)
  , checkEq "keys/early-refused"
      (errInstalled .zeroRttUnsupported)
      (mapSecret testPrimitives earlySecret)
  , checkEq "keys/crypto-error-propagated"
      (errInstalled (.crypto .invalidSecretLength))
      (mapSecret testPrimitives shortSecret)
  , checkEq "keys/control-valid-install"
      (okInstalled installedHandshakeAes)
      (mapSecret testPrimitives tsHandshakeAes)
  ]

/-- Initial packet key derivation wrapper against RFC 9001 Appendix A.1. -/
def initialKeyCases : List CheckCase :=
  let longDcid : Bytes := List.replicate 21 (0 : UInt8)
  [ checkEq "initial/client-keys" (okKeys initialClientKeys)
      (deriveInitialPacketKeys testPrimitives dcid .client)
  , checkEq "initial/server-keys" (okKeys initialServerKeys)
      (deriveInitialPacketKeys testPrimitives dcid .server)
  , checkEq "initial/client-matches-p2"
      (okKeys initialClientKeys)
      (deriveInitialPacketKeys testPrimitives dcid .client)
  , checkEq "initial/overlong-dcid"
      (errKeys (.crypto .invalidCidLength))
      (deriveInitialPacketKeys testPrimitives longDcid .client)
  ]

/-- Event-stream processing ordering, completion data, ALPN checks, and all-or-nothing errors. -/
def processCases : List CheckCase :=
  let events : List HandshakeEvent :=
    [ .output .plaintext [0x01]
    , .secret tsHandshakeAes
    , .output .handshake [0x02]
    , .secret tsApplicationCha
    , .complete completionBasic
    , .output .application [0x03] ]
  let expectedResult : TlsResult :=
    { crypto :=
        [ ⟨.plaintext, .initial, .initial, [0x01]⟩
        , ⟨.handshake, .handshake, .handshake, [0x02]⟩
        , ⟨.application, .oneRtt, .oneRtt, [0x03]⟩ ]
      keys := [installedHandshakeAes, installedApplicationCha]
      peerTransportParameters := some tpBasic
      selectedAlpn := some alpnH3
      complete := true }
  let configNoAlpn : TlsConfig := { baseConfig with alpnProtocols := [] }
  let configNoAlpnEvents : List HandshakeEvent :=
    [ .complete { peerTransportParameters := some tpEncoded, selectedAlpn := none } ]
  let eventsMissingTp : List HandshakeEvent :=
    [ .output .plaintext [0x01], .complete completionAbsentTp ]
  let eventsMalformedTp : List HandshakeEvent :=
    [ .complete completionMalformedTp ]
  let eventsPresentEmpty : List HandshakeEvent :=
    [ .complete completionPresentEmptyTp ]
  let configEmptyAlpn : TlsConfig := { baseConfig with alpnProtocols := [] }
  let eventsEarly : List HandshakeEvent :=
    [ .output .plaintext [0x01], .output .early [0x02] ]
  let eventsDisallowedSecret : List HandshakeEvent :=
    [ .output .plaintext [0x01]
    , .secret { tsHandshakeAes with suite := .aes256GcmSha384 } ]
  let eventsNoAlpn : List HandshakeEvent :=
    [ .complete { peerTransportParameters := some tpEncoded, selectedAlpn := none } ]
  let eventsWrongAlpn : List HandshakeEvent :=
    [ .complete { peerTransportParameters := some tpEncoded, selectedAlpn := some [0x68, 0x32] } ]
  let eventsEmptyAlpn : List HandshakeEvent :=
    [ .complete { peerTransportParameters := some tpEncoded, selectedAlpn := some [] } ]
  let eventsOutputOnly : List HandshakeEvent :=
    [ .output .handshake [] ]
  [ checkEq "process/ordered-result" (okResult expectedResult)
      (processEvents baseConfig testPrimitives events)
  , checkEq "process/output-order" expectedResult.crypto
      ((okOpt (processEvents baseConfig testPrimitives events)).map
        (fun r => r.crypto) |>.getD [])
  , checkEq "process/secret-order" expectedResult.keys
      ((okOpt (processEvents baseConfig testPrimitives events)).map
        (fun r => r.keys) |>.getD [])
  , checkEq "process/complete-true" (some true)
      ((okOpt (processEvents baseConfig testPrimitives events)).map (fun r => r.complete))
  , checkEq "process/peer-transport-params" (some (some tpBasic))
      ((okOpt (processEvents baseConfig testPrimitives events)).map
        (fun r => r.peerTransportParameters))
  , checkEq "process/selected-alpn" (some (some alpnH3))
      ((okOpt (processEvents baseConfig testPrimitives events)).map (fun r => r.selectedAlpn))
  , checkEq "process/empty-events" (okResult {})
      (processEvents baseConfig testPrimitives [])
  , checkEq "process/empty-output-preserved"
      (okResult { crypto := [⟨.handshake, .handshake, .handshake, []⟩] })
      (processEvents baseConfig testPrimitives eventsOutputOnly)
  , checkEq "process/alpn-config-empty-allows-absent" (okResult
      { peerTransportParameters := some tpBasic, selectedAlpn := none, complete := true })
      (processEvents configNoAlpn testPrimitives configNoAlpnEvents)
  , checkEq "process/alpn-missing-refused" (errResult .alpnNotNegotiated)
      (processEvents baseConfig testPrimitives eventsNoAlpn)
  , checkEq "process/alpn-not-offered-refused" (errResult .alpnNotNegotiated)
      (processEvents baseConfig testPrimitives eventsWrongAlpn)
  , checkEq "process/alpn-empty-selection-refused" (errResult .alpnNotNegotiated)
      (processEvents baseConfig testPrimitives eventsEmptyAlpn)
  , checkEq "process/alpn-valid-control" (okResult
      { peerTransportParameters := some tpBasic, selectedAlpn := some alpnH3, complete := true })
      (processEvents baseConfig testPrimitives [ .complete completionBasic ])
  , checkEq "process/missing-tp-refused" (errResult .missingTransportParametersExtension)
      (processEvents configNoAlpn testPrimitives eventsMissingTp)
  , checkEq "process/malformed-tp-refused"
      (errResult (.malformedTransportParameters .truncated))
      (processEvents configNoAlpn testPrimitives eventsMalformedTp)
  , checkEq "process/present-empty-tp" (okResult
      { peerTransportParameters := some {}, selectedAlpn := none, complete := true })
      (processEvents configEmptyAlpn testPrimitives eventsPresentEmpty)
  , checkEq "process/early-output-aborts-whole-stream" (errResult .cryptoInZeroRtt)
      (processEvents baseConfig testPrimitives eventsEarly)
  , checkEq "process/disallowed-secret-aborts-whole-stream"
      (errResult .cipherSuiteNotAllowed)
      (processEvents baseConfig testPrimitives eventsDisallowedSecret)
  ]

/-- Key-update gating: 1-RTT, confirmation, acknowledgment, phase toggle, and key preservation. -/
def keyUpdateCases : List CheckCase :=
  let permitted := { confirmed := true, updatesInitiated := 0, currentPhaseAcknowledged := false }
  let unconfirmed := { confirmed := false, updatesInitiated := 0, currentPhaseAcknowledged := false }
  let subsequentUnacked :=
    { confirmed := true, updatesInitiated := 1, currentPhaseAcknowledged := false }
  let subsequentAcked :=
    { confirmed := true, updatesInitiated := 1, currentPhaseAcknowledged := true }
  let expectedState : KeyUpdateState :=
    { confirmed := true, updatesInitiated := 1, currentPhaseAcknowledged := false }
  let expectedSend : PacketSendState :=
    { keys := updatedKeys initialClientKeys, phase := true, encrypted := 0 }
  let expectedSubsequent : KeyUpdateState :=
    { confirmed := true, updatesInitiated := 2, currentPhaseAcknowledged := false }
  let sentFromInitial : Except TlsError (KeyUpdateState × PacketSendState) :=
    initiateKeyUpdate testPrimitives .oneRtt permitted sendBefore
  [ checkEq "permit/one-rtt-confirmed-initial" true
      (keyUpdatePermitted .oneRtt permitted)
  , checkEq "permit/one-rtt-acked-subsequent" true
      (keyUpdatePermitted .oneRtt subsequentAcked)
  , checkEq "permit/one-rtt-unacked-subsequent" false
      (keyUpdatePermitted .oneRtt subsequentUnacked)
  , checkEq "permit/unconfirmed" false (keyUpdatePermitted .oneRtt unconfirmed)
  , checkEq "permit/initial-refused" false
      (keyUpdatePermitted .initial permitted)
  , checkEq "permit/zero-rtt-refused" false
      (keyUpdatePermitted .zeroRtt permitted)
  , checkEq "permit/handshake-refused" false
      (keyUpdatePermitted .handshake permitted)
  , checkEq "gate/non-one-rtt-initial" (errKU .keyUpdateOnlyOneRtt)
      (initiateKeyUpdate testPrimitives .initial permitted sendBefore)
  , checkEq "gate/non-one-rtt-zero-rtt" (errKU .keyUpdateOnlyOneRtt)
      (initiateKeyUpdate testPrimitives .zeroRtt permitted sendBefore)
  , checkEq "gate/non-one-rtt-handshake" (errKU .keyUpdateOnlyOneRtt)
      (initiateKeyUpdate testPrimitives .handshake permitted sendBefore)
  , checkEq "gate/unconfirmed" (errKU .keyUpdateBeforeConfirmed)
      (initiateKeyUpdate testPrimitives .oneRtt unconfirmed sendBefore)
  , checkEq "gate/subsequent-unacked" (errKU .keyUpdateNotAcknowledged)
      (initiateKeyUpdate testPrimitives .oneRtt subsequentUnacked sendBefore)
  , checkEq "update/first-permitted" (okKU (expectedState, expectedSend))
      sentFromInitial
  , checkEq "update/phase-toggled" (some true)
      ((okOpt sentFromInitial).map (fun p => p.2.phase))
  , checkEq "update/encrypted-reset" (some 0)
      ((okOpt sentFromInitial).map (fun p => p.2.encrypted))
  , checkEq "update/hp-key-preserved" (some true)
      ((okOpt sentFromInitial).map
        (fun p => p.2.keys.hpKey == sendBefore.keys.hpKey))
  , checkEq "update/algorithm-preserved" (some true)
      ((okOpt sentFromInitial).map
        (fun p => p.2.keys.algorithm == sendBefore.keys.algorithm))
  , checkEq "update/state-confirmed-unchanged" (some true)
      ((okOpt sentFromInitial).map (fun p => p.1.confirmed))
  , checkEq "update/state-ack-reset" (some false)
      ((okOpt sentFromInitial).map (fun p => p.1.currentPhaseAcknowledged))
  , checkEq "update/subsequent-acked-permitted"
      (okKU (expectedSubsequent,
        { keys := updatedKeys (updatedKeys initialClientKeys), phase := false, encrypted := 0 }))
      (initiateKeyUpdate testPrimitives .oneRtt subsequentAcked
        { keys := updatedKeys initialClientKeys, phase := true, encrypted := 4 })
  , checkEq "update/valid-control-after-gate-refusal"
      (okKU (expectedState, expectedSend))
      (initiateKeyUpdate testPrimitives .oneRtt permitted sendBefore)
  ]

def groups : List CheckGroup :=
  [ { name := "tls/phase-level", cases := phaseCases }
  , { name := "tls/transport-parameters", cases := transportParamCases }
  , { name := "tls/close-codes", cases := closeCodeCases }
  , { name := "tls/cipher-suite-keys", cases := secretCases }
  , { name := "tls/initial-keys", cases := initialKeyCases }
  , { name := "tls/process-events", cases := processCases }
  , { name := "tls/key-update", cases := keyUpdateCases }
  ]

end Tls
end Vectors
end QuicCheck
