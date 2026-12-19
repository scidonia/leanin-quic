import Check
import QuicTls
import Tls.Handshake

/-!
# Public native event and error mapping behavior

Behavior contracts for `QuicTls.tlsPhaseOfNative`, `nativePhaseOf`, `directionOfNative`,
`suiteOfNative`, `eventOfNative`, `eventsOfNative`, `errorOfNative`, `QuicTls.Error`
projections, and `processNativeEvents`: exact phase, direction, suite, payload, secret, ALPN,
0x39 peer-payload, and error/close-code mappings, constant-time refusal of disallowed suites
and empty ALPN, emission-order translation stopping at the first refusal, and the projection
into `Quic.TlsResult` over a deterministic pure `CryptoPrimitives` stub.
-/

namespace QuicTlsCheck
namespace Contracts
namespace Mapping

open QuicTls
open QuicTlsCheck

private def ba (bytes : List UInt8) : ByteArray := ByteArray.mk bytes.toArray

private def asciiBytes (s : String) : Quic.Bytes := s.toUTF8.toList

private def okEvent (event : Quic.HandshakeEvent) :
    Except Quic.TlsError Quic.HandshakeEvent := .ok event

private def errEvent (error : Quic.TlsError) :
    Except Quic.TlsError Quic.HandshakeEvent := .error error

private def nativeSecret (phase : Tls.Handshake.Phase) (direction : Tls.Handshake.Direction)
    (suite : Tls.Handshake.CipherSuite) (bytes : List UInt8) : Tls.Handshake.Secret :=
  { phase := phase, direction := direction, suite := suite, bytes := ba bytes }

private def nativeComplete (alpn : String) (suite : Tls.Handshake.CipherSuite)
    (payload : Option ByteArray) : Tls.Handshake.Complete :=
  { alpn := alpn, suite := suite, extensionPayload := payload }

private def secretA : List UInt8 := List.replicate 32 0x11
private def secretB : List UInt8 := List.replicate 32 0x22

/-! ## TMAP1 — Phase, direction, suite, output, and secret event mapping -/

private def conversionCases : List CheckCase :=
  [ checkEq "native plaintext phase maps to plaintext"
      Quic.TlsPhase.plaintext (tlsPhaseOfNative .plaintext),
    checkEq "native early phase maps to early"
      Quic.TlsPhase.early (tlsPhaseOfNative .early),
    checkEq "native handshake phase maps to handshake"
      Quic.TlsPhase.handshake (tlsPhaseOfNative .handshake),
    checkEq "native application phase maps to application"
      Quic.TlsPhase.application (tlsPhaseOfNative .application),
    checkEq "plaintext phase maps to native plaintext"
      Tls.Handshake.Phase.plaintext (nativePhaseOf .plaintext),
    checkEq "early phase maps to native early"
      Tls.Handshake.Phase.early (nativePhaseOf .early),
    checkEq "handshake phase maps to native handshake"
      Tls.Handshake.Phase.handshake (nativePhaseOf .handshake),
    checkEq "application phase maps to native application"
      Tls.Handshake.Phase.application (nativePhaseOf .application),
    checkEq "clientToServer direction maps to client"
      Quic.Direction.client (directionOfNative .clientToServer),
    checkEq "serverToClient direction maps to server"
      Quic.Direction.server (directionOfNative .serverToClient),
    checkEq "native aes128GcmSha256 maps to QUIC aes128GcmSha256"
      Quic.CipherSuite.aes128GcmSha256 (suiteOfNative .aes128GcmSha256),
    checkEq "native chacha20Poly1305Sha256 maps to QUIC chacha20Poly1305Sha256"
      Quic.CipherSuite.chacha20Poly1305Sha256 (suiteOfNative .chacha20Poly1305Sha256),
    checkEq "native aes256GcmSha384 maps to QUIC aes256GcmSha384"
      Quic.CipherSuite.aes256GcmSha384 (suiteOfNative .aes256GcmSha384) ]

private def outputEventCases : List CheckCase :=
  [ checkEq "output plaintext maps phase and exact multi-byte payload"
      (okEvent (.output .plaintext [0x16, 0x03, 0x01, 0x00]))
      (eventOfNative (Tls.Handshake.Event.output .plaintext (ba [0x16, 0x03, 0x01, 0x00]))),
    checkEq "output early maps phase and exact payload"
      (okEvent (.output .early [0x00]))
      (eventOfNative (Tls.Handshake.Event.output .early (ba [0x00]))),
    checkEq "output handshake maps phase and exact multi-byte payload"
      (okEvent (.output .handshake [0x01, 0xff]))
      (eventOfNative (Tls.Handshake.Event.output .handshake (ba [0x01, 0xff]))),
    checkEq "output application maps phase and exact multi-byte payload"
      (okEvent (.output .application [0x17, 0xab]))
      (eventOfNative (Tls.Handshake.Event.output .application (ba [0x17, 0xab]))),
    checkEq "output present-empty chunk maps to present-empty payload"
      (okEvent (.output .handshake []))
      (eventOfNative (Tls.Handshake.Event.output .handshake (ba []))) ]

private def secretEventCases : List CheckCase :=
  [ checkEq "secret handshake clientToServer aes128 preserves phase, direction, suite, and bytes"
      (okEvent (.secret { phase := .handshake
                          direction := .client
                          suite := .aes128GcmSha256
                          secret := secretA }))
      (eventOfNative (Tls.Handshake.Event.secret
        (nativeSecret .handshake .clientToServer .aes128GcmSha256 secretA))),
    checkEq "secret application serverToClient chacha preserves every field"
      (okEvent (.secret { phase := .application
                          direction := .server
                          suite := .chacha20Poly1305Sha256
                          secret := secretB }))
      (eventOfNative (Tls.Handshake.Event.secret
        (nativeSecret .application .serverToClient .chacha20Poly1305Sha256 secretB))),
    checkEq "secret application clientToServer aes128 preserves every field"
      (okEvent (.secret { phase := .application
                          direction := .client
                          suite := .aes128GcmSha256
                          secret := secretA }))
      (eventOfNative (Tls.Handshake.Event.secret
        (nativeSecret .application .clientToServer .aes128GcmSha256 secretA))),
    checkEq "secret handshake serverToClient chacha preserves every field"
      (okEvent (.secret { phase := .handshake
                          direction := .server
                          suite := .chacha20Poly1305Sha256
                          secret := secretB }))
      (eventOfNative (Tls.Handshake.Event.secret
        (nativeSecret .handshake .serverToClient .chacha20Poly1305Sha256 secretB))),
    checkEq "secret with aes256GcmSha384 is refused"
      (errEvent .cipherSuiteNotAllowed)
      (eventOfNative (Tls.Handshake.Event.secret
        (nativeSecret .handshake .clientToServer .aes256GcmSha384 secretA))),
    checkEq "valid secret control after refusal"
      (okEvent (.secret { phase := .handshake
                          direction := .client
                          suite := .aes128GcmSha256
                          secret := secretA }))
      (eventOfNative (Tls.Handshake.Event.secret
        (nativeSecret .handshake .clientToServer .aes128GcmSha256 secretA))) ]

private def map1Cases : List CheckCase :=
  conversionCases ++ outputEventCases ++ secretEventCases

/-! ## TMAP2 — Completion mapping, peer 0x39 payload, ALPN, allowlist, and ordering -/

private def alpnH3 : Quic.Bytes := [0x68, 0x33]

private def alpnHttp11 : Quic.Bytes :=
  [0x68, 0x74, 0x74, 0x70, 0x2f, 0x31, 0x2e, 0x31]

private def completionCases : List CheckCase :=
  [ checkEq "complete with absent peer payload maps none and UTF-8 h3 ALPN"
      (okEvent (.complete { peerTransportParameters := none
                            selectedAlpn := some alpnH3 }))
      (eventOfNative (Tls.Handshake.Event.complete
        (nativeComplete "h3" .aes128GcmSha256 none))),
    checkEq "complete with present-empty peer payload maps some empty list"
      (okEvent (.complete { peerTransportParameters := some []
                            selectedAlpn := some alpnH3 }))
      (eventOfNative (Tls.Handshake.Event.complete
        (nativeComplete "h3" .chacha20Poly1305Sha256 (some (ba []))))),
    checkEq "complete with nonempty peer payload maps exact bytes"
      (okEvent (.complete { peerTransportParameters := some [0x01, 0x02, 0x40, 0x64]
                            selectedAlpn := some alpnH3 }))
      (eventOfNative (Tls.Handshake.Event.complete
        (nativeComplete "h3" .aes128GcmSha256 (some (ba [0x01, 0x02, 0x40, 0x64]))))),
    checkEq "complete selected http/1.1 ALPN maps exact UTF-8 bytes"
      (okEvent (.complete { peerTransportParameters := some []
                            selectedAlpn := some alpnHttp11 }))
      (eventOfNative (Tls.Handshake.Event.complete
        (nativeComplete "http/1.1" .aes128GcmSha256 (some (ba []))))),
    checkEq "complete with empty ALPN is refused"
      (errEvent .alpnNotNegotiated)
      (eventOfNative (Tls.Handshake.Event.complete
        (nativeComplete "" .aes128GcmSha256 (some (ba []))))),
    checkEq "complete with aes256GcmSha384 is refused"
      (errEvent .cipherSuiteNotAllowed)
      (eventOfNative (Tls.Handshake.Event.complete
        (nativeComplete "h3" .aes256GcmSha384 (some (ba []))))),
    checkEq "valid complete control after refusals"
      (okEvent (.complete { peerTransportParameters := some []
                            selectedAlpn := some alpnH3 }))
      (eventOfNative (Tls.Handshake.Event.complete
        (nativeComplete "h3" .chacha20Poly1305Sha256 (some (ba []))))) ]

private def okEvents (events : List Quic.HandshakeEvent) :
    Except Quic.TlsError (List Quic.HandshakeEvent) := .ok events

private def errEvents (error : Quic.TlsError) :
    Except Quic.TlsError (List Quic.HandshakeEvent) := .error error

private def eventsListCases : List CheckCase :=
  let outPlain := Tls.Handshake.Event.output .plaintext (ba [0x01, 0x02])
  let secHandshake := Tls.Handshake.Event.secret
    (nativeSecret .handshake .clientToServer .aes128GcmSha256 secretA)
  let badSecret := Tls.Handshake.Event.secret
    (nativeSecret .handshake .serverToClient .aes256GcmSha384 secretB)
  let outHandshake := Tls.Handshake.Event.output .handshake (ba [0x03])
  let validList : List Quic.HandshakeEvent :=
    [ .output .plaintext [0x01, 0x02],
      .secret { phase := .handshake
                direction := .client
                suite := .aes128GcmSha256
                secret := secretA },
      .complete { peerTransportParameters := none
                  selectedAlpn := some alpnH3 } ]
  [ checkEq "empty event list maps to ok empty list"
      (okEvents [])
      (eventsOfNative []),
    checkEq "ordered event list mixes output, secret, and complete in emission order"
      (okEvents validList)
      (eventsOfNative
        [ outPlain,
          secHandshake,
          Tls.Handshake.Event.complete (nativeComplete "h3" .aes128GcmSha256 none) ]),
    checkEq "event list refuses at a disallowed secret after valid events without partial list"
      (errEvents .cipherSuiteNotAllowed)
      (eventsOfNative [outPlain, badSecret, outHandshake]),
    checkEq "event list returns its first refusal in emission order"
      (errEvents .alpnNotNegotiated)
      (eventsOfNative
        [ outPlain,
          Tls.Handshake.Event.complete (nativeComplete "" .aes128GcmSha256 none),
          badSecret ]),
    checkEq "valid event list control after refusals"
      (okEvents [.output .handshake [0x03]])
      (eventsOfNative [outHandshake]) ]

private def map2Cases : List CheckCase :=
  completionCases ++ eventsListCases

/-! ## TMAP3 — Native error mapping and binding close-code projection -/

private def nativeErrorCases (label : String) (native : Tls.Handshake.Error)
    (expected : Error)
    (expectedTls : Option Quic.TlsError)
    (expectedHandshake : Option Quic.HandshakeError)
    (expectedCode : Option Nat) : List CheckCase :=
  let mapped := errorOfNative native
  [ checkEq (label ++ ": mapped error") expected mapped,
    checkEq (label ++ ": toTlsError") expectedTls (Error.toTlsError mapped),
    checkEq (label ++ ": toHandshakeError") expectedHandshake (Error.toHandshakeError mapped),
    checkEq (label ++ ": closeCode") expectedCode (Error.closeCode mapped) ]

private def alertRefusalCases (label : String) (cause : Tls.Error) (alert : UInt8) :
    List CheckCase :=
  nativeErrorCases label (.refused cause (some alert))
    (.binding (.handshake (.alert alert)))
    (some (.handshake (.alert alert)))
    (some (.alert alert))
    (some (0x100 + alert.toNat))

private def peerCertAlertCases (label : String) (alert : UInt8) : List CheckCase :=
  nativeErrorCases label (.peerCertificateRequired (some alert))
    (.binding (.handshake (.alert alert)))
    (some (.handshake (.alert alert)))
    (some (.alert alert))
    (some (0x100 + alert.toNat))

private def errorMappingCases : List CheckCase :=
  nativeErrorCases "keyUpdate" .keyUpdate
    (.binding (.handshake .keyUpdate))
    (some (.handshake .keyUpdate))
    (some .keyUpdate)
    (some 0x010a)
  ++ alertRefusalCases "refused untrustedCa with alert 48" .untrustedCa 48
  ++ alertRefusalCases "refused hostnameMismatch with alert 42" .hostnameMismatch 42
  ++ alertRefusalCases "refused protocolVersion with alert 70" .protocolVersion 70
  ++ alertRefusalCases "refused handshake with alert 120" .handshake 120
  ++ peerCertAlertCases "peerCertificateRequired with alert 48" 48
  ++ nativeErrorCases "refused without alert stays native"
       (.refused .untrustedCa none)
       (.native (.refused .untrustedCa none))
       (none : Option Quic.TlsError)
       (none : Option Quic.HandshakeError)
       (none : Option Nat)
  ++ nativeErrorCases "peerCertificateRequired without alert stays native"
       (.peerCertificateRequired none)
       (.native (.peerCertificateRequired none))
       (none : Option Quic.TlsError)
       (none : Option Quic.HandshakeError)
       (none : Option Nat)
  ++ nativeErrorCases "serverCertificate stays native"
       .serverCertificate
       (.native .serverCertificate)
       (none : Option Quic.TlsError)
       (none : Option Quic.HandshakeError)
       (none : Option Nat)
  ++ nativeErrorCases "serverKey stays native"
       .serverKey
       (.native .serverKey)
       (none : Option Quic.TlsError)
       (none : Option Quic.HandshakeError)
       (none : Option Nat)
  ++ nativeErrorCases "serverKeyCheck stays native"
       .serverKeyCheck
       (.native .serverKeyCheck)
       (none : Option Quic.TlsError)
       (none : Option Quic.HandshakeError)
       (none : Option Nat)
  ++ alertRefusalCases "valid alert-carrying control after alert-less cases" .untrustedCa 48
  ++ peerCertAlertCases "valid peer-certificate alert control after alert-less cases" 70

private def map3Cases : List CheckCase := errorMappingCases

/-! ## Deterministic pure crypto stub for the projection -/

private def mixByte (acc : Nat) (byte : UInt8) : Nat :=
  (acc * 131 + byte.toNat + 17) % 65536

private def mixBytes (seed : Nat) (bytes : Quic.Bytes) : Nat :=
  bytes.foldl mixByte seed

private def derivedBytes (seed : Nat) (length : Nat) : Quic.Bytes :=
  let low := seed % 256
  let high := (seed / 256) % 256
  (List.range length).map fun i =>
    UInt8.ofNat ((low + i * 17 + high * 5 + i * i + 7) % 256)

private def stubPrimitives : Quic.CryptoPrimitives where
  hkdfExtract := fun salt ikm =>
    .ok (derivedBytes (mixBytes (mixBytes 0 salt) ikm) Quic.secretLength)
  hkdfExpandLabel := fun secret label length =>
    let seed := mixBytes (mixBytes 0 secret) label.toUTF8.toList
    .ok (derivedBytes seed length)
  aeadSeal := fun alg key nonce aad plaintext =>
    if key.length ≠ alg.keyLength then .error .invalidKeyLength
    else if nonce.length ≠ alg.ivLength then .error .invalidIvLength
    else
      let seed := mixBytes (mixBytes (mixBytes (mixBytes 0 key) nonce) aad) plaintext
      .ok (plaintext ++ derivedBytes seed alg.tagLength)
  aeadOpen := fun alg key nonce _aad ciphertext =>
    if key.length ≠ alg.keyLength then .error .invalidKeyLength
    else if nonce.length ≠ alg.ivLength then .error .invalidIvLength
    else if ciphertext.length < alg.tagLength then .error .authenticationFailed
    else .ok (ciphertext.take (ciphertext.length - alg.tagLength))
  headerMask := fun alg hpKey sample =>
    if hpKey.length ≠ alg.hpKeyLength then .error .invalidHpKeyLength
    else if sample.length ≠ alg.sampleLength then .error .invalidSampleLength
    else .ok (derivedBytes (mixBytes (mixBytes 0 hpKey) sample) 5)

private def keysOf (alg : Quic.AeadAlgorithm) (secret : Quic.Bytes) : Quic.PacketKeys :=
  match Quic.derivePacketKeys stubPrimitives alg secret with
  | .ok keys => keys
  | .error _ => ⟨alg, [], [], [], []⟩

/-! ## TMAP4 — `processNativeEvents` projection into the RFC 9001 binding -/

private def cfg : Quic.TlsConfig :=
  { role := .client
    localTransportParameters := {}
    offeredCipherSuites := [.aes128GcmSha256, .chacha20Poly1305Sha256]
    alpnProtocols := [asciiBytes "h3"] }

private def peerTp : Quic.TransportParameters :=
  { maxIdleTimeout := some ⟨100, by decide⟩ }

private def peerTpPayload : Quic.Bytes :=
  match Quic.encodeTransportParameters peerTp with
  | .ok bytes => bytes
  | .error _ => []

private def okResult (result : Quic.TlsResult) :
    Except Quic.TlsError Quic.TlsResult := .ok result

private def errResult (error : Quic.TlsError) :
    Except Quic.TlsError Quic.TlsResult := .error error

private def streamEvents : List Tls.Handshake.Event :=
  [ Tls.Handshake.Event.output .plaintext (ba [0x01, 0x02]),
    Tls.Handshake.Event.secret
      (nativeSecret .handshake .clientToServer .aes128GcmSha256 secretA),
    Tls.Handshake.Event.output .handshake (ba [0x03]),
    Tls.Handshake.Event.secret
      (nativeSecret .handshake .serverToClient .chacha20Poly1305Sha256 secretB),
    Tls.Handshake.Event.output .application (ba [0x04]),
    Tls.Handshake.Event.complete
      (nativeComplete "h3" .chacha20Poly1305Sha256 (some (ba peerTpPayload))) ]

private def streamExpected : Quic.TlsResult :=
  { crypto :=
      [ { phase := .plaintext, level := .initial, stream := .initial, data := [0x01, 0x02] },
        { phase := .handshake, level := .handshake, stream := .handshake, data := [0x03] },
        { phase := .application, level := .oneRtt, stream := .oneRtt, data := [0x04] } ],
    keys :=
      [ { phase := .handshake
          level := .handshake
          direction := .client
          suite := .aes128GcmSha256
          keys := keysOf .aes128Gcm secretA },
        { phase := .handshake
          level := .handshake
          direction := .server
          suite := .chacha20Poly1305Sha256
          keys := keysOf .chacha20Poly1305 secretB } ],
    peerTransportParameters := some peerTp,
    selectedAlpn := some alpnH3,
    complete := true }

private def processCases : List CheckCase :=
  [ checkEq "empty native stream projects to empty result"
      (okResult ({} : Quic.TlsResult))
      (processNativeEvents cfg stubPrimitives []),
    checkEq "full native stream projects crypto writes, installed keys, peer 0x39, ALPN, and completion"
      (okResult streamExpected)
      (processNativeEvents cfg stubPrimitives streamEvents),
    checkEq "absent peer 0x39 at completion is refused"
      (errResult .missingTransportParametersExtension)
      (processNativeEvents cfg stubPrimitives
        [ Tls.Handshake.Event.complete
            (nativeComplete "h3" .aes128GcmSha256 none) ]),
    checkEq "present-empty peer 0x39 projects empty transport parameters"
      (okResult
        { peerTransportParameters := some ({} : Quic.TransportParameters)
          selectedAlpn := some alpnH3
          complete := true })
      (processNativeEvents cfg stubPrimitives
        [ Tls.Handshake.Event.complete
            (nativeComplete "h3" .aes128GcmSha256 (some (ba []))) ]),
    checkEq "malformed peer 0x39 payload is refused as truncated"
      (errResult (.malformedTransportParameters .truncated))
      (processNativeEvents cfg stubPrimitives
        [ Tls.Handshake.Event.complete
            (nativeComplete "h3" .aes128GcmSha256 (some (ba [0x01, 0x05]))) ]),
    checkEq "selected ALPN outside configured offer is refused"
      (errResult .alpnNotNegotiated)
      (processNativeEvents cfg stubPrimitives
        [ Tls.Handshake.Event.complete
            (nativeComplete "h2" .aes128GcmSha256 (some (ba peerTpPayload))) ]),
    checkEq "empty selected ALPN is refused"
      (errResult .alpnNotNegotiated)
      (processNativeEvents cfg stubPrimitives
        [ Tls.Handshake.Event.complete
            (nativeComplete "" .aes128GcmSha256 (some (ba []))) ]),
    checkEq "disallowed completion suite is refused"
      (errResult .cipherSuiteNotAllowed)
      (processNativeEvents cfg stubPrimitives
        [ Tls.Handshake.Event.complete
            (nativeComplete "h3" .aes256GcmSha384 (some (ba peerTpPayload))) ]),
    checkEq "disallowed secret suite is refused"
      (errResult .cipherSuiteNotAllowed)
      (processNativeEvents cfg stubPrimitives
        [ Tls.Handshake.Event.secret
            (nativeSecret .handshake .clientToServer .aes256GcmSha384 secretA) ]),
    checkEq "early output is refused as CRYPTO at 0-RTT"
      (errResult .cryptoInZeroRtt)
      (processNativeEvents cfg stubPrimitives
        [ Tls.Handshake.Event.output .early (ba [0x01]) ]),
    checkEq "early secret is refused as unsupported 0-RTT"
      (errResult .zeroRttUnsupported)
      (processNativeEvents cfg stubPrimitives
        [ Tls.Handshake.Event.secret
            (nativeSecret .early .clientToServer .aes128GcmSha256 secretA) ]),
    checkEq "plaintext secret is refused as not applicable"
      (errResult .secretPhaseNotApplicable)
      (processNativeEvents cfg stubPrimitives
        [ Tls.Handshake.Event.secret
            (nativeSecret .plaintext .clientToServer .aes128GcmSha256 secretA) ]),
    checkEq "short traffic secret is refused as invalid length"
      (errResult (.crypto .invalidSecretLength))
      (processNativeEvents cfg stubPrimitives
        [ Tls.Handshake.Event.secret
            (nativeSecret .handshake .clientToServer .aes128GcmSha256
              (List.replicate 31 0x11)) ]),
    checkEq "valid full-stream control after refusals"
      (okResult streamExpected)
      (processNativeEvents cfg stubPrimitives streamEvents) ]

def groups : List CheckGroup :=
  [ { name := "contract/tls-map1", cases := map1Cases },
    { name := "contract/tls-map2", cases := map2Cases },
    { name := "contract/tls-map3", cases := map3Cases },
    { name := "contract/tls-map4", cases := processCases } ]

end Mapping
end Contracts
end QuicTlsCheck
