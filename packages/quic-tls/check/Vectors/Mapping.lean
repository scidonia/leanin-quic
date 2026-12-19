import Check
import QuicTls

/-!
# Native event/error mapping vectors

Deterministic vectors for `QuicTls.Mapping` and the pure projection into the RFC 9001 binding:
phase, direction, and suite conversions; output, secret, and completion event translation with
absent, present-empty, and nonempty peer 0x39 payloads, UTF-8 ALPN, empty-ALPN refusal, and
cipher-suite allowlist refusal; error translation with exact constructors and close codes;
ordered event-list translation; and `processNativeEvents` over a fixed-length deterministic
`CryptoPrimitives` stub.
-/

namespace QuicTlsCheck
namespace Vectors
namespace Mapping

open QuicTls
open QuicTlsCheck

private def ba (bytes : List UInt8) : ByteArray := ByteArray.mk bytes.toArray

private def asciiBytes (s : String) : Quic.Bytes := s.toUTF8.toList

private def convCases : List CheckCase :=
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

private def alpnH3 : Quic.Bytes := asciiBytes "h3"

private def secretEventCases : List CheckCase :=
  [ checkEq "handshake clientToServer aes128 secret preserves every field"
      (okEvent (.secret { phase := .handshake
                          direction := .client
                          suite := .aes128GcmSha256
                          secret := secretA }))
      (eventOfNative (Tls.Handshake.Event.secret
        (nativeSecret .handshake .clientToServer .aes128GcmSha256 secretA))),
    checkEq "early serverToClient chacha secret preserves phase, direction, suite, and bytes"
      (okEvent (.secret { phase := .early
                          direction := .server
                          suite := .chacha20Poly1305Sha256
                          secret := secretB }))
      (eventOfNative (Tls.Handshake.Event.secret
        (nativeSecret .early .serverToClient .chacha20Poly1305Sha256 secretB))),
    checkEq "application clientToServer chacha secret preserves every field"
      (okEvent (.secret { phase := .application
                          direction := .client
                          suite := .chacha20Poly1305Sha256
                          secret := secretA }))
      (eventOfNative (Tls.Handshake.Event.secret
        (nativeSecret .application .clientToServer .chacha20Poly1305Sha256 secretA))),
    checkEq "secret with aes256GcmSha384 is refused"
      (errEvent .cipherSuiteNotAllowed)
      (eventOfNative (Tls.Handshake.Event.secret
        (nativeSecret .handshake .clientToServer .aes256GcmSha384 secretA))),
    checkEq "allowed secret control after refusal"
      (okEvent (.secret { phase := .handshake
                          direction := .client
                          suite := .aes128GcmSha256
                          secret := secretA }))
      (eventOfNative (Tls.Handshake.Event.secret
        (nativeSecret .handshake .clientToServer .aes128GcmSha256 secretA))) ]

private def outputEventCases : List CheckCase :=
  [ checkEq "output plaintext maps phase and exact bytes"
      (okEvent (.output .plaintext [0x16, 0x03, 0x01, 0x00]))
      (eventOfNative (Tls.Handshake.Event.output .plaintext (ba [0x16, 0x03, 0x01, 0x00]))),
    checkEq "output early maps phase and bytes"
      (okEvent (.output .early [0x00]))
      (eventOfNative (Tls.Handshake.Event.output .early (ba [0x00]))),
    checkEq "output handshake maps phase and exact bytes"
      (okEvent (.output .handshake [0x01, 0xff]))
      (eventOfNative (Tls.Handshake.Event.output .handshake (ba [0x01, 0xff]))),
    checkEq "output application maps phase and exact bytes"
      (okEvent (.output .application [0x17, 0xab]))
      (eventOfNative (Tls.Handshake.Event.output .application (ba [0x17, 0xab]))),
    checkEq "output present-empty chunk maps to present-empty list"
      (okEvent (.output .handshake []))
      (eventOfNative (Tls.Handshake.Event.output .handshake (ba []))) ]

private def completeEventCases : List CheckCase :=
  [ checkEq "complete with absent peer payload maps none and UTF-8 ALPN"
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
    checkEq "complete selected ALPN maps UTF-8 bytes"
      (okEvent (.complete { peerTransportParameters := some []
                            selectedAlpn := some [0x68, 0x33, 0x2d, 0xc3, 0xa9] }))
      (eventOfNative (Tls.Handshake.Event.complete
        (nativeComplete "h3-é" .aes128GcmSha256 (some (ba []))))),
    checkEq "complete with empty ALPN is refused"
      (errEvent .alpnNotNegotiated)
      (eventOfNative (Tls.Handshake.Event.complete
        (nativeComplete "" .aes128GcmSha256 (some (ba []))))),
    checkEq "complete with aes256GcmSha384 is refused"
      (errEvent .cipherSuiteNotAllowed)
      (eventOfNative (Tls.Handshake.Event.complete
        (nativeComplete "h3" .aes256GcmSha384 (some (ba []))))),
    checkEq "allowed complete control after refusals"
      (okEvent (.complete { peerTransportParameters := some []
                            selectedAlpn := some alpnH3 }))
      (eventOfNative (Tls.Handshake.Event.complete
        (nativeComplete "h3" .chacha20Poly1305Sha256 (some (ba []))))) ]

private def okEvents (events : List Quic.HandshakeEvent) :
    Except Quic.TlsError (List Quic.HandshakeEvent) := .ok events

private def errEvents (error : Quic.TlsError) :
    Except Quic.TlsError (List Quic.HandshakeEvent) := .error error

private def eventsListCases : List CheckCase :=
  let outPlain := Tls.Handshake.Event.output .plaintext (ba [0x01])
  let secHandshake := Tls.Handshake.Event.secret
    (nativeSecret .handshake .clientToServer .aes128GcmSha256 secretA)
  let badSecret := Tls.Handshake.Event.secret
    (nativeSecret .handshake .serverToClient .aes256GcmSha384 secretB)
  let outHandshake := Tls.Handshake.Event.output .handshake (ba [0x02])
  [ checkEq "empty event list maps to ok empty list"
      (okEvents [])
      (eventsOfNative []),
    checkEq "event list preserves emission order and field mapping"
      (okEvents
        [ .output .plaintext [0x01],
          .secret { phase := .handshake
                    direction := .client
                    suite := .aes128GcmSha256
                    secret := secretA },
          .complete { peerTransportParameters := none
                      selectedAlpn := some alpnH3 } ])
      (eventsOfNative
        [ outPlain,
          secHandshake,
          Tls.Handshake.Event.complete (nativeComplete "h3" .aes128GcmSha256 none) ]),
    checkEq "event list refuses at a disallowed secret"
      (errEvents .cipherSuiteNotAllowed)
      (eventsOfNative [outPlain, badSecret, outHandshake]),
    checkEq "event list stops before later events after refusal"
      (errEvents .cipherSuiteNotAllowed)
      (eventsOfNative [badSecret, outHandshake]),
    checkEq "valid event list control after refusals"
      (okEvents [.output .handshake [0x02]])
      (eventsOfNative [outHandshake]) ]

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

private def errorMappingCases : List CheckCase :=
  nativeErrorCases "keyUpdate" .keyUpdate
    (.binding (.handshake .keyUpdate))
    (some (.handshake .keyUpdate))
    (some .keyUpdate)
    (some 0x010a)
  ++ nativeErrorCases "refused untrustedCa with alert 0x28"
    (.refused .untrustedCa (some 0x28))
    (.binding (.handshake (.alert 0x28)))
    (some (.handshake (.alert 0x28)))
    (some (.alert 0x28))
    (some 0x0128)
  ++ nativeErrorCases "refused hostnameMismatch with alert 0x70"
    (.refused .hostnameMismatch (some 0x70))
    (.binding (.handshake (.alert 0x70)))
    (some (.handshake (.alert 0x70)))
    (some (.alert 0x70))
    (some 0x0170)
  ++ nativeErrorCases "peerCertificateRequired with alert 0x74"
    (.peerCertificateRequired (some 0x74))
    (.binding (.handshake (.alert 0x74)))
    (some (.handshake (.alert 0x74)))
    (some (.alert 0x74))
    (some 0x0174)
  ++ nativeErrorCases "refused without alert stays native"
    (.refused .untrustedCa none)
    (.native (.refused .untrustedCa none))
    none none none
  ++ nativeErrorCases "peerCertificateRequired without alert stays native"
    (.peerCertificateRequired none)
    (.native (.peerCertificateRequired none))
    none none none
  ++ nativeErrorCases "serverCertificate stays native"
    .serverCertificate
    (.native .serverCertificate)
    none none none
  ++ nativeErrorCases "serverKey stays native"
    .serverKey
    (.native .serverKey)
    none none none
  ++ nativeErrorCases "serverKeyCheck stays native"
    .serverKeyCheck
    (.native .serverKeyCheck)
    none none none
  ++ [ checkEq "binding non-handshake error projects toTlsError some"
         (some (Quic.TlsError.cipherSuiteNotAllowed))
         (Error.toTlsError (Error.binding .cipherSuiteNotAllowed)),
       checkEq "binding non-handshake error projects toHandshakeError none"
         (none : Option Quic.HandshakeError)
         (Error.toHandshakeError (Error.binding .cipherSuiteNotAllowed)),
       checkEq "binding non-handshake error closeCode is the binding code"
         (some 0x012f)
         (Error.closeCode (Error.binding .cipherSuiteNotAllowed)),
       checkEq "native error never projects toTlsError"
         (none : Option Quic.TlsError)
         (Error.toTlsError (Error.native .serverCertificate)),
       checkEq "native error never projects toHandshakeError"
         (none : Option Quic.HandshakeError)
         (Error.toHandshakeError (Error.native .serverCertificate)),
       checkEq "native error closeCode is none"
         (none : Option Nat)
         (Error.closeCode (Error.native .serverCertificate)) ]

/-! ## Deterministic pure crypto stub for the projection -/

private def seqBytes (seed : Nat) (length : Nat) : Quic.Bytes :=
  (List.range length).map (fun i => UInt8.ofNat ((seed + i * 17) % 256))

private def stubPrimitives : Quic.CryptoPrimitives where
  hkdfExtract := fun salt ikm =>
    .ok (seqBytes (salt.length * 31 + ikm.length) Quic.secretLength)
  hkdfExpandLabel := fun secret label length =>
    if length > 255 * 32 then .error .invalidOutputLength
    else .ok (seqBytes (secret.length + label.length * 7) length)
  aeadSeal := fun alg key nonce _aad plaintext =>
    if key.length ≠ alg.keyLength then .error .invalidKeyLength
    else if nonce.length ≠ alg.ivLength then .error .invalidIvLength
    else .ok (plaintext ++ List.replicate alg.tagLength (0x5a : UInt8))
  aeadOpen := fun alg key nonce _aad ciphertext =>
    if key.length ≠ alg.keyLength then .error .invalidKeyLength
    else if nonce.length ≠ alg.ivLength then .error .invalidIvLength
    else if ciphertext.length < alg.tagLength then .error .authenticationFailed
    else .ok (ciphertext.take (ciphertext.length - alg.tagLength))
  headerMask := fun alg hpKey sample =>
    if hpKey.length ≠ alg.hpKeyLength then .error .invalidHpKeyLength
    else if sample.length ≠ alg.sampleLength then .error .invalidSampleLength
    else .ok (seqBytes (hpKey.length + sample.length) 5)

private def keysOf (alg : Quic.AeadAlgorithm) (secret : Quic.Bytes) : Quic.PacketKeys :=
  match Quic.derivePacketKeys stubPrimitives alg secret with
  | .ok keys => keys
  | .error _ => ⟨alg, [], [], [], []⟩

private def cfg : Quic.TlsConfig :=
  { role := .client
    localTransportParameters := {}
    offeredCipherSuites := [.aes128GcmSha256, .chacha20Poly1305Sha256]
    alpnProtocols := [alpnH3] }

private def peerTpPayload : List UInt8 := [0x01, 0x02, 0x40, 0x64]

private def peerTp : Quic.TransportParameters :=
  { maxIdleTimeout := some ⟨100, by decide⟩ }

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
  [ checkEq "empty native stream projects to default result"
      (okResult ({} : Quic.TlsResult))
      (processNativeEvents cfg stubPrimitives []),
    checkEq "full native stream projects crypto writes, keys, peer 0x39, ALPN, and completion"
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
    checkEq "malformed peer 0x39 is refused"
      (errResult (.malformedTransportParameters .truncated))
      (processNativeEvents cfg stubPrimitives
        [ Tls.Handshake.Event.complete
            (nativeComplete "h3" .aes128GcmSha256 (some (ba [0x01, 0x05]))) ]),
    checkEq "selected ALPN outside configured offer is refused"
      (errResult .alpnNotNegotiated)
      (processNativeEvents cfg stubPrimitives
        [ Tls.Handshake.Event.complete
            (nativeComplete "h2" .aes128GcmSha256 (some (ba []))) ]),
    checkEq "empty selected ALPN is refused during translation"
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
    checkEq "valid projected stream control after refusals"
      (okResult streamExpected)
      (processNativeEvents cfg stubPrimitives streamEvents) ]

def groups : List CheckGroup :=
  [ { name := "vectors/mapping/conversions", cases := convCases },
    { name := "vectors/mapping/events/output", cases := outputEventCases },
    { name := "vectors/mapping/events/secret", cases := secretEventCases },
    { name := "vectors/mapping/events/complete", cases := completeEventCases },
    { name := "vectors/mapping/events/list", cases := eventsListCases },
    { name := "vectors/mapping/errors", cases := errorMappingCases },
    { name := "vectors/mapping/process-native-events", cases := processCases } ]

end Mapping
end Vectors
end QuicTlsCheck
