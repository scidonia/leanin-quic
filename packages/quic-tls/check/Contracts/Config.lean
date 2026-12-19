import Check
import QuicTls
import Tls.Handshake

/-!
# Public configuration-mapping behavior

Behavior contracts for `QuicTls.checkOfferedCipherSuites`, `QuicTls.handshakeConfig`, and
`QuicTls.toNativeConfig`: the SHA-256 suite allowlist and preference-order mapping, the
present-empty and nonempty 0x39 transport-parameter payloads with their refusals, and the
native configuration field mapping with ALPN, cipher-suite, and transport-parameter refusals
paired with valid controls before and after them in the same group.
-/

namespace QuicTlsCheck
namespace Contracts
namespace Config

open QuicTls
open QuicTlsCheck

private def asciiBytes (s : String) : Quic.Bytes :=
  s.toUTF8.toList

private def okSuites (suites : List Tls.Handshake.CipherSuite) :
    Except Quic.TlsError (List Tls.Handshake.CipherSuite) :=
  .ok suites

private def errSuites (e : Quic.TlsError) :
    Except Quic.TlsError (List Tls.Handshake.CipherSuite) :=
  .error e

/-! ## TCFG1 — SHA-256 suite allowlist and preference mapping -/

private def suiteCases : List CheckCase :=
  [ checkEq "allowed suites map in order"
      (okSuites [.aes128GcmSha256, .chacha20Poly1305Sha256])
      (checkOfferedCipherSuites Quic.allowedCipherSuites),
    checkEq "reversed allowed offer preserves preference order"
      (okSuites [.chacha20Poly1305Sha256, .aes128GcmSha256])
      (checkOfferedCipherSuites [.chacha20Poly1305Sha256, .aes128GcmSha256]),
    checkEq "single allowed suite maps to its native name"
      (okSuites [.aes128GcmSha256])
      (checkOfferedCipherSuites [.aes128GcmSha256]),
    checkEq "empty offer is refused"
      (errSuites .cipherSuiteNotAllowed)
      (checkOfferedCipherSuites []),
    checkEq "aes256GcmSha384 is refused"
      (errSuites .cipherSuiteNotAllowed)
      (checkOfferedCipherSuites [.aes256GcmSha384]),
    checkEq "aes128Ccm8Sha256 is refused"
      (errSuites .cipherSuiteNotAllowed)
      (checkOfferedCipherSuites [.aes128Ccm8Sha256]),
    checkEq "allowed suite followed by refused suite is refused"
      (errSuites .cipherSuiteNotAllowed)
      (checkOfferedCipherSuites [.aes128GcmSha256, .aes256GcmSha384]),
    checkEq "refused suite followed by allowed suite is refused"
      (errSuites .cipherSuiteNotAllowed)
      (checkOfferedCipherSuites [.aes128Ccm8Sha256, .chacha20Poly1305Sha256]),
    checkEq "valid control after refusals"
      (okSuites [.aes128GcmSha256, .chacha20Poly1305Sha256])
      (checkOfferedCipherSuites Quic.allowedCipherSuites) ]

/-! ## Shared configuration fixtures -/

private def clientConfig (tp : Quic.TransportParameters := {})
    (alpn : List Quic.Bytes := [asciiBytes "h3"]) : QuicTls.Config :=
  { binding := { role := .client
                 localTransportParameters := tp
                 alpnProtocols := alpn }
    host := "example.test" }

private def invalidCidTp : Quic.TransportParameters :=
  { originalDestinationConnectionId := some (List.replicate 21 0) }

private def oversizedResetTokenTp : Quic.TransportParameters :=
  { statelessResetToken := some (List.replicate 15 0) }

private def nonemptyTp : Quic.TransportParameters :=
  { maxIdleTimeout := some ⟨100, by decide⟩
    disableActiveMigration := true }

private def nonemptyTpPayload : List UInt8 :=
  [0x01, 0x02, 0x40, 0x64, 0x0c, 0x00]

/-! ## TCFG2 — Local transport parameters encoded into the opaque 0x39 payload -/

private def expectHandshakeConfigError (label : String) (config : QuicTls.Config)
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

private def handshakeField [BEq α] [Repr α] (label : String)
    (result : Except Quic.TlsError Quic.HandshakeConfig)
    (get : Quic.HandshakeConfig → α) (expected : α) : CheckCase :=
  match result with
  | .error e =>
      { label := label
        passed := false
        detail := s!"expected ok {reprStr expected}, observed error {reprStr e}" }
  | .ok cfg => checkEq label expected (get cfg)

private def expectNativeError (label : String) (config : QuicTls.Config)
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

private def withNativeConfig (label : String) (config : QuicTls.Config)
    (verify : Tls.Handshake.Config → List CheckCase) : List CheckCase :=
  match toNativeConfig config with
  | .error observed =>
      [{ label := s!"{label}: maps to native config"
         passed := false
         detail := s!"expected ok, observed error {reprStr observed}" }]
  | .ok native => verify native

private def handshakeConfigCases : List CheckCase :=
  let emptySeam := handshakeConfig (clientConfig)
  let nonemptySeam := handshakeConfig (clientConfig (tp := nonemptyTp))
  [ handshakeField "empty local transport parameters encode as present-empty"
      emptySeam (fun seam => seam.localTransportParameters) (some []),
    handshakeField "empty local transport parameters preserve ALPN bytes"
      emptySeam (fun seam => seam.alpnProtocols) [asciiBytes "h3"],
    handshakeField "nonempty local transport parameters encode exact payload"
      nonemptySeam (fun seam => seam.localTransportParameters) (some nonemptyTpPayload),
    expectHandshakeConfigError "21-byte originalDestinationConnectionId is refused"
      (clientConfig (tp := invalidCidTp))
      (.localTransportParametersInvalid .invalidCidLength),
    expectHandshakeConfigError "15-byte statelessResetToken is refused"
      (clientConfig (tp := oversizedResetTokenTp))
      (.localTransportParametersInvalid .invalidLength),
    handshakeField "valid control after refusals"
      emptySeam (fun seam => seam.localTransportParameters) (some []),
    handshakeField "nonempty valid control after refusals"
      nonemptySeam (fun seam => seam.localTransportParameters) (some nonemptyTpPayload) ]
  ++ withNativeConfig "toNativeConfig empty local transport parameters payload"
       (clientConfig) (fun native =>
       [ checkEq "empty local transport parameters map to empty extension payload"
           ([] : List UInt8) native.extensionPayload.toList ])
  ++ withNativeConfig "toNativeConfig nonempty local transport parameters payload"
       (clientConfig (tp := nonemptyTp)) (fun native =>
       [ checkEq "nonempty local transport parameters map to exact extension payload"
           nonemptyTpPayload native.extensionPayload.toList ])

/-! ## TCFG3 — Native configuration mapping and ALPN/suite/parameter refusals -/

private def clientControl : QuicTls.Config :=
  { binding := { role := .client
                 localTransportParameters := nonemptyTp
                 offeredCipherSuites := [.chacha20Poly1305Sha256, .aes128GcmSha256]
                 alpnProtocols := [asciiBytes "h3", asciiBytes "http/1.1"] }
    host := "peer.example.test"
    caFile := some "/run/ca.pem"
    clientCertFile := some "/run/client.crt"
    clientKeyFile := some "/run/client.key"
    serverCertFile := none
    serverKeyFile := none
    postHandshakeAuth := true }

private def serverControl : QuicTls.Config :=
  { binding := { role := .server
                 localTransportParameters := nonemptyTp
                 offeredCipherSuites := [.aes128GcmSha256, .chacha20Poly1305Sha256]
                 alpnProtocols := [asciiBytes "h3", asciiBytes "h2"] }
    host := "server.example.test"
    caFile := some "/run/client-ca.pem"
    clientCertFile := none
    clientKeyFile := none
    serverCertFile := some "/run/server.crt"
    serverKeyFile := some "/run/server.key"
    postHandshakeAuth := false }

private def verifyClientControl (tag : String)
    (native : Tls.Handshake.Config) : List CheckCase :=
  [ checkEq s!"{tag}/role" Tls.Handshake.Role.client native.role,
    checkEq s!"{tag}/host" "peer.example.test" native.tls.host,
    checkEq s!"{tag}/caFile" (some "/run/ca.pem") native.tls.caFile,
    checkEq s!"{tag}/clientCertFile"
      (some "/run/client.crt") native.tls.clientCertFile,
    checkEq s!"{tag}/clientKeyFile"
      (some "/run/client.key") native.tls.clientKeyFile,
    checkEq s!"{tag}/postHandshakeAuth" true native.tls.postHandshakeAuth,
    checkEq s!"{tag}/serverCertFile"
      (none : Option String) native.serverCertFile,
    checkEq s!"{tag}/serverKeyFile"
      (none : Option String) native.serverKeyFile,
    checkEq s!"{tag}/cipherSuites"
      #[.chacha20Poly1305Sha256, .aes128GcmSha256] native.cipherSuites,
    checkEq s!"{tag}/extensionPayload"
      nonemptyTpPayload native.extensionPayload.toList,
    checkEq s!"{tag}/alpn"
      #["h3", "http/1.1"] native.tls.alpn ]

private def verifyServerControl (tag : String)
    (native : Tls.Handshake.Config) : List CheckCase :=
  [ checkEq s!"{tag}/role" Tls.Handshake.Role.server native.role,
    checkEq s!"{tag}/host" "server.example.test" native.tls.host,
    checkEq s!"{tag}/caFile"
      (some "/run/client-ca.pem") native.tls.caFile,
    checkEq s!"{tag}/clientCertFile"
      (none : Option String) native.tls.clientCertFile,
    checkEq s!"{tag}/clientKeyFile"
      (none : Option String) native.tls.clientKeyFile,
    checkEq s!"{tag}/postHandshakeAuth" false native.tls.postHandshakeAuth,
    checkEq s!"{tag}/serverCertFile"
      (some "/run/server.crt") native.serverCertFile,
    checkEq s!"{tag}/serverKeyFile"
      (some "/run/server.key") native.serverKeyFile,
    checkEq s!"{tag}/cipherSuites"
      #[.aes128GcmSha256, .chacha20Poly1305Sha256] native.cipherSuites,
    checkEq s!"{tag}/extensionPayload"
      nonemptyTpPayload native.extensionPayload.toList,
    checkEq s!"{tag}/alpn"
      #["h3", "h2"] native.tls.alpn ]

private def toNativeConfigCases : List CheckCase :=
  let emptySuiteConfig : QuicTls.Config :=
    { clientControl with
        binding := { clientControl.binding with offeredCipherSuites := [] } }
  let aes256SuiteConfig : QuicTls.Config :=
    { clientControl with
        binding := { clientControl.binding with
                     offeredCipherSuites := [.aes256GcmSha384] } }
  let ccmSuiteConfig : QuicTls.Config :=
    { clientControl with
        binding := { clientControl.binding with
                     offeredCipherSuites := [.aes128Ccm8Sha256] } }
  let emptyAlpnConfig : QuicTls.Config :=
    { clientControl with binding := { clientControl.binding with alpnProtocols := [] } }
  let emptyEntryConfig : QuicTls.Config :=
    { clientControl with
        binding := { clientControl.binding with alpnProtocols := [asciiBytes ""] } }
  let commaEntryConfig : QuicTls.Config :=
    { clientControl with
        binding := { clientControl.binding with alpnProtocols := [asciiBytes "h,2"] } }
  let invalidUtf8Config : QuicTls.Config :=
    { clientControl with
        binding := { clientControl.binding with alpnProtocols := [[0xff]] } }
  let invalidCidConfig : QuicTls.Config :=
    { clientControl with
        binding := { clientControl.binding with
                     localTransportParameters := invalidCidTp } }
  let invalidResetTokenConfig : QuicTls.Config :=
    { clientControl with
        binding := { clientControl.binding with
                     localTransportParameters := oversizedResetTokenTp } }
  withNativeConfig "client control before refusals" clientControl
      (verifyClientControl "client/before")
  ++ withNativeConfig "server control before refusals" serverControl
      (verifyServerControl "server/before")
  ++ [ expectNativeError "empty offered suite list is refused"
         emptySuiteConfig .cipherSuiteNotAllowed,
       expectNativeError "aes256GcmSha384 offer is refused"
         aes256SuiteConfig .cipherSuiteNotAllowed,
       expectNativeError "aes128Ccm8Sha256 offer is refused"
         ccmSuiteConfig .cipherSuiteNotAllowed,
       expectNativeError "empty ALPN list is refused"
         emptyAlpnConfig .alpnNotNegotiated,
       expectNativeError "empty ALPN entry is refused"
         emptyEntryConfig .alpnNotNegotiated,
       expectNativeError "comma-bearing ALPN entry is refused"
         commaEntryConfig .alpnNotNegotiated,
       expectNativeError "invalid UTF-8 ALPN entry is refused"
         invalidUtf8Config .alpnNotNegotiated,
       expectNativeError "invalid connection ID transport parameter is refused"
         invalidCidConfig (.localTransportParametersInvalid .invalidCidLength),
       expectNativeError "oversized stateless reset token transport parameter is refused"
         invalidResetTokenConfig (.localTransportParametersInvalid .invalidLength) ]
  ++ withNativeConfig "client control after refusals" clientControl
      (verifyClientControl "client/after")
  ++ withNativeConfig "server control after refusals" serverControl
      (verifyServerControl "server/after")

def groups : List CheckGroup :=
  [ { name := "contract/tls-cfg1", cases := suiteCases },
    { name := "contract/tls-cfg2", cases := handshakeConfigCases },
    { name := "contract/tls-cfg3", cases := toNativeConfigCases } ]

end Config
end Contracts
end QuicTlsCheck
