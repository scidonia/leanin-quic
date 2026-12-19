import Check
import QuicTls

/-!
# Configuration mapping vectors

Deterministic vectors for `QuicTls.checkOfferedCipherSuites`, `QuicTls.handshakeConfig`, and
`QuicTls.toNativeConfig`: default and explicit cipher-suite offer order, allowlist refusals
paired with valid controls, local transport-parameter encoding (present and empty) with invalid
transport-parameter refusals, ALPN validation, and role, host, credential-path, and
post-handshake authentication mapping.
-/

namespace QuicTlsCheck
namespace Vectors
namespace Config

open QuicTls
open QuicTlsCheck

/-- Append the raw bytes of a UTF-8 string as an ALPN byte list. -/
private def asciiBytes (s : String) : Quic.Bytes :=
  s.toUTF8.toList

private def expectToNativeError (label : String) (config : Config)
    (expected : Quic.TlsError) : CheckCase :=
  match toNativeConfig config with
  | .ok _ =>
      { label := label
        passed := false
        detail := s!"expected error {reprStr expected}, observed ok" }
  | .error observed =>
      if observed == expected then
        { label := label, passed := true, detail := "" }
      else
        { label := label
          passed := false
          detail := s!"expected error {reprStr expected}, observed error {reprStr observed}" }

private def expectHandshakeConfigError (label : String) (config : Config)
    (expected : Quic.TlsError) : CheckCase :=
  match handshakeConfig config with
  | .ok _ =>
      { label := label
        passed := false
        detail := s!"expected error {reprStr expected}, observed ok" }
  | .error observed =>
      if observed == expected then
        { label := label, passed := true, detail := "" }
      else
        { label := label
          passed := false
          detail := s!"expected error {reprStr expected}, observed error {reprStr observed}" }

/-- Run per-field assertions only when `toNativeConfig` maps to `ok`; a refusal is reported as
a failing case carrying the observed error. -/
private def withNativeConfig (label : String) (config : Config)
    (verify : Tls.Handshake.Config → List CheckCase) : List CheckCase :=
  match toNativeConfig config with
  | .error observed =>
      [{ label := s!"{label}: maps to native config"
         passed := false
         detail := s!"expected ok, observed error {reprStr observed}" }]
  | .ok native => verify native

private def baseBinding (role : Quic.HandshakeRole)
    (tp : Quic.TransportParameters) : Quic.TlsConfig :=
  { role := role, localTransportParameters := tp }

private def clientConfig (tp : Quic.TransportParameters := {})
    (alpn : List Quic.Bytes := [asciiBytes "h3"]) : Config :=
  { binding := { role := .client
                 localTransportParameters := tp
                 alpnProtocols := alpn }
    host := "example.test" }

private def invalidCidTp : Quic.TransportParameters :=
  { originalDestinationConnectionId := some (List.replicate 21 0) }

private def nonemptyTp : Quic.TransportParameters :=
  { maxIdleTimeout := some ⟨100, by decide⟩
    disableActiveMigration := true }

private def nonemptyTpPayload : List UInt8 :=
  [0x01, 0x02, 0x40, 0x64, 0x0c, 0x00]

private def suiteOfferDefaultCases : List CheckCase :=
  [ checkEq "default offer maps aes128GcmSha256 then chacha20Poly1305Sha256"
      (.ok [.aes128GcmSha256, .chacha20Poly1305Sha256])
      (checkOfferedCipherSuites Quic.allowedCipherSuites),
    checkEq "explicit offer preserves reverse preference order"
      (.ok [.chacha20Poly1305Sha256, .aes128GcmSha256])
      (checkOfferedCipherSuites [.chacha20Poly1305Sha256, .aes128GcmSha256]),
    checkEq "single allowed suite maps to its native name"
      (.ok [.aes128GcmSha256])
      (checkOfferedCipherSuites [.aes128GcmSha256]),
    checkEq "aes256GcmSha384 is refused"
      (.error .cipherSuiteNotAllowed)
      (checkOfferedCipherSuites [.aes256GcmSha384]),
    checkEq "aes128Ccm8Sha256 is refused"
      (.error .cipherSuiteNotAllowed)
      (checkOfferedCipherSuites [.aes128Ccm8Sha256]),
    checkEq "allowed suite followed by refused suite is refused"
      (.error .cipherSuiteNotAllowed)
      (checkOfferedCipherSuites [.aes128GcmSha256, .aes256GcmSha384]),
    checkEq "refused suite followed by allowed suite is refused"
      (.error .cipherSuiteNotAllowed)
      (checkOfferedCipherSuites [.aes128Ccm8Sha256, .chacha20Poly1305Sha256]),
    checkEq "empty offer is refused"
      (.error .cipherSuiteNotAllowed)
      (checkOfferedCipherSuites []) ]

private def checkHandshakeField [BEq α] [Repr α] (label : String)
    (seam : Except Quic.TlsError Quic.HandshakeConfig)
    (get : Quic.HandshakeConfig → α) (expected : α) : CheckCase :=
  match seam with
  | .error e =>
      { label := label
        passed := false
        detail := s!"expected ok {reprStr expected}, observed error {reprStr e}" }
  | .ok cfg => checkEq label expected (get cfg)

private def handshakeConfigCases : List CheckCase :=
  let emptySeam := handshakeConfig (clientConfig)
  let nonemptySeam := handshakeConfig (clientConfig (tp := nonemptyTp))
  [ checkHandshakeField "empty local transport parameters encode as a present empty payload"
      emptySeam (fun seam => seam.localTransportParameters) (some []),
    checkHandshakeField "empty local transport parameters keep ALPN offer"
      emptySeam (fun seam => seam.alpnProtocols) [asciiBytes "h3"],
    checkHandshakeField "nonempty local transport parameters encode in ascending id order"
      nonemptySeam (fun seam => seam.localTransportParameters) (some nonemptyTpPayload),
    expectHandshakeConfigError "invalid connection ID transport parameter is refused"
      (clientConfig (tp := invalidCidTp))
      (.localTransportParametersInvalid .invalidCidLength),
    expectHandshakeConfigError "oversized stateless reset token transport parameter is refused"
      (clientConfig (tp := { statelessResetToken := some (List.replicate 15 0) }))
      (.localTransportParametersInvalid .invalidLength) ]

private def toNativeConfigCases : List CheckCase :=
  let defaultConfig := clientConfig
  let suiteRefusalConfig :=
    { defaultConfig with
        binding := { defaultConfig.binding with
                     offeredCipherSuites := [.aes256GcmSha384] } }
  let suiteOrderConfig :=
    { defaultConfig with
        binding := { defaultConfig.binding with
                     offeredCipherSuites := [.chacha20Poly1305Sha256, .aes128GcmSha256] } }
  let emptyAlpnConfig := clientConfig (alpn := [])
  let emptyEntryConfig := clientConfig (alpn := [asciiBytes ""])
  let commaEntryConfig := clientConfig (alpn := [asciiBytes "h3,http/1.1"])
  let invalidUtf8Config := clientConfig (alpn := [[0xff, 0xfe]])
  let multiAlpnConfig := clientConfig (alpn := [asciiBytes "h3", asciiBytes "http/1.1"])
  let credentialConfig : Config :=
    { binding := { role := .client
                   localTransportParameters := {}
                   alpnProtocols := [asciiBytes "h3", asciiBytes "http/1.1"] }
      host := "peer.example.test"
      caFile := some "/run/ca.pem"
      clientCertFile := some "/run/client.crt"
      clientKeyFile := some "/run/client.key"
      serverCertFile := none
      serverKeyFile := none
      postHandshakeAuth := true }
  let serverConfig : Config :=
    { binding := { role := .server
                   localTransportParameters := {}
                   alpnProtocols := [asciiBytes "h3"] }
      host := "server.example.test"
      caFile := some "/run/client-ca.pem"
      serverCertFile := some "/run/server.crt"
      serverKeyFile := some "/run/server.key" }
  expectToNativeError "toNativeConfig refuses aes256GcmSha384 offer"
    suiteRefusalConfig .cipherSuiteNotAllowed
  :: expectToNativeError "toNativeConfig refuses empty suite offer"
    { defaultConfig with
        binding := { defaultConfig.binding with offeredCipherSuites := [] } }
    .cipherSuiteNotAllowed
  :: expectToNativeError "toNativeConfig refuses invalid transport parameters"
    (clientConfig (tp := invalidCidTp))
    (.localTransportParametersInvalid .invalidCidLength)
  :: expectToNativeError "toNativeConfig refuses empty ALPN list"
    emptyAlpnConfig .alpnNotNegotiated
  :: expectToNativeError "toNativeConfig refuses empty ALPN entry"
    emptyEntryConfig .alpnNotNegotiated
  :: expectToNativeError "toNativeConfig refuses comma-bearing ALPN entry"
    commaEntryConfig .alpnNotNegotiated
  :: expectToNativeError "toNativeConfig refuses invalid UTF-8 ALPN entry"
    invalidUtf8Config .alpnNotNegotiated
  :: withNativeConfig "default config" defaultConfig (fun native =>
      [ checkEq "default offers map to both SHA-256 suites in order"
          #[.aes128GcmSha256, .chacha20Poly1305Sha256]
          native.cipherSuites,
        checkEq "default empty transport parameters map to empty extension payload"
          ([] : List UInt8)
          native.extensionPayload.toList,
        checkEq "default ALPN maps to h3"
          #["h3"]
          native.tls.alpn,
        checkEq "default host maps"
          "example.test"
          native.tls.host,
        checkEq "default role is client"
          Tls.Handshake.Role.client
          native.role,
        checkEq "default postHandshakeAuth is false"
          false
          native.tls.postHandshakeAuth ])
    ++ withNativeConfig "suite order config" suiteOrderConfig (fun native =>
      [ checkEq "explicit suite offer maps in reverse preference order"
          #[.chacha20Poly1305Sha256, .aes128GcmSha256]
          native.cipherSuites ])
    ++ withNativeConfig "nonempty transport parameters config"
      (clientConfig (tp := nonemptyTp)) (fun native =>
      [ checkEq "nonempty transport parameters map to encoded 0x39 payload"
          nonemptyTpPayload
          native.extensionPayload.toList ])
    ++ withNativeConfig "multi ALPN config" multiAlpnConfig (fun native =>
      [ checkEq "multiple ALPN entries map in order"
          #["h3", "http/1.1"]
          native.tls.alpn ])
    ++ withNativeConfig "client credential config" credentialConfig (fun native =>
      [ checkEq "client host maps" "peer.example.test" native.tls.host,
        checkEq "client caFile maps" (some "/run/ca.pem") native.tls.caFile,
        checkEq "clientCertFile maps"
          (some "/run/client.crt") native.tls.clientCertFile,
        checkEq "clientKeyFile maps"
          (some "/run/client.key") native.tls.clientKeyFile,
        checkEq "client serverCertFile stays none"
          (none : Option String) native.serverCertFile,
        checkEq "client serverKeyFile stays none"
          (none : Option String) native.serverKeyFile,
        checkEq "client postHandshakeAuth maps true"
          true native.tls.postHandshakeAuth,
        checkEq "client ALPN maps in order"
          #["h3", "http/1.1"] native.tls.alpn,
        checkEq "client role maps"
          Tls.Handshake.Role.client native.role ])
    ++ withNativeConfig "server credential config" serverConfig (fun native =>
      [ checkEq "server host maps" "server.example.test" native.tls.host,
        checkEq "server caFile maps"
          (some "/run/client-ca.pem") native.tls.caFile,
        checkEq "server serverCertFile maps"
          (some "/run/server.crt") native.serverCertFile,
        checkEq "server serverKeyFile maps"
          (some "/run/server.key") native.serverKeyFile,
        checkEq "server clientCertFile stays none"
          (none : Option String) native.tls.clientCertFile,
        checkEq "server clientKeyFile stays none"
          (none : Option String) native.tls.clientKeyFile,
        checkEq "server postHandshakeAuth defaults false"
          false native.tls.postHandshakeAuth,
        checkEq "server role maps"
          Tls.Handshake.Role.server native.role ])

def groups : List CheckGroup :=
  [ { name := "vectors/config/suites", cases := suiteOfferDefaultCases },
    { name := "vectors/config/transport-parameters", cases := handshakeConfigCases },
    { name := "vectors/config/to-native", cases := toNativeConfigCases } ]

end Config
end Vectors
end QuicTlsCheck
