import Quic.Error
import Quic.Handshake
import Quic.Tls
import Tls.Handshake

/-!
# Configuration mapping for the Quic TLS binding

`QuicTls.Config` carries the pure RFC 9001 binding configuration together with the native peer
name, credential paths, and post-handshake authentication flag. The pure mapping entry points
validate and map it onto `Tls.Handshake.Config`:

* `checkOfferedCipherSuites` refuses an empty offer or any suite outside
  `Quic.allowedCipherSuites`, and maps the two SHA-256 suites to their native names in order.
* `handshakeConfig` encodes the local transport parameters through
  `Quic.Tls.makeHandshakeConfig`, producing the opaque 0x39 extension payload.
* `toNativeConfig` validates suites, encodes transport parameters, validates the ALPN offer as
  nonempty strict UTF-8 comma-free strings, and carries role, host, credentials, and
  `postHandshakeAuth` into `Tls.Handshake.Config`.

No native state is opened and no peer byte is produced by these functions.
-/

namespace QuicTls

/-- Configuration for one TLS binding session. `binding` holds the pure RFC 9001 binding
configuration (role, local transport parameters, offered suites defaulting to
`Quic.allowedCipherSuites`, and ALPN offers as byte lists); the remaining fields name the
native peer identity, credential paths, and post-handshake authentication behavior. -/
structure Config where
  binding : Quic.TlsConfig
  host : String
  caFile : Option String := none
  clientCertFile : Option String := none
  clientKeyFile : Option String := none
  serverCertFile : Option String := none
  serverKeyFile : Option String := none
  postHandshakeAuth : Bool := false
  deriving Repr, DecidableEq, BEq

/-- Map one offered cipher suite to its native spelling, refusing unsupported suites. -/
private def nativeSuiteOf : Quic.CipherSuite → Except Quic.TlsError Tls.Handshake.CipherSuite
  | .aes128GcmSha256 => .ok .aes128GcmSha256
  | .chacha20Poly1305Sha256 => .ok .chacha20Poly1305Sha256
  | .aes256GcmSha384 => .error .cipherSuiteNotAllowed
  | .aes128Ccm8Sha256 => .error .cipherSuiteNotAllowed

/-- Validate and map an offered cipher-suite list in preference order. An empty offer or any
suite outside `Quic.allowedCipherSuites` is refused with `.cipherSuiteNotAllowed` before any
native call or peer byte. -/
def checkOfferedCipherSuites (suites : List Quic.CipherSuite) :
    Except Quic.TlsError (List Tls.Handshake.CipherSuite) :=
  if suites.isEmpty then
    .error .cipherSuiteNotAllowed
  else
    go suites []
where
  go : List Quic.CipherSuite → List Tls.Handshake.CipherSuite →
      Except Quic.TlsError (List Tls.Handshake.CipherSuite)
    | [], acc => .ok acc.reverse
    | suite :: rest, acc =>
        match nativeSuiteOf suite with
        | .error e => .error e
        | .ok native => go rest (native :: acc)

/-- Build the seam handshake configuration with the local transport parameters encoded into the
opaque 0x39 extension payload. Structurally invalid local transport parameters are refused with
`.localTransportParametersInvalid`. -/
def handshakeConfig (config : Config) : Except Quic.TlsError Quic.HandshakeConfig :=
  Quic.makeHandshakeConfig config.binding

/-- Decode an ALPN protocol byte list as a strict UTF-8, nonempty, comma-free string. -/
private def alpnEntryOfBytes (bytes : Quic.Bytes) : Except Quic.TlsError String :=
  match (ByteArray.mk bytes.toArray).utf8Decode? with
  | none => .error .alpnNotNegotiated
  | some chars =>
      let entry := String.ofList chars.toList
      if entry.isEmpty || entry.contains ',' then .error .alpnNotNegotiated
      else .ok entry

/-- Validate and map the ALPN offer list. The offer must be nonempty, and every entry must be
nonempty strict UTF-8 without a comma; any refusal is `.alpnNotNegotiated`. -/
private def alpnOfBytes (offer : List Quic.Bytes) : Except Quic.TlsError (Array String) :=
  if offer.isEmpty then
    .error .alpnNotNegotiated
  else
    go offer #[]
where
  go : List Quic.Bytes → Array String → Except Quic.TlsError (Array String)
    | [], acc => .ok acc
    | bytes :: rest, acc =>
        match alpnEntryOfBytes bytes with
        | .error e => .error e
        | .ok entry => go rest (acc.push entry)

/-- Map a `Quic.HandshakeRole` to its native spelling. -/
private def nativeRoleOf : Quic.HandshakeRole → Tls.Handshake.Role
  | .client => .client
  | .server => .server

/-- Validate and map the TLS binding configuration to a native `Tls.Handshake.Config`. Validates the
offered cipher suites, encodes the local transport parameters into the opaque 0x39 extension
payload (a present payload is required; an empty parameter set maps to an empty byte array),
validates the ALPN offer, and carries role, host, credential paths, and `postHandshakeAuth`.
No native state is opened. -/
def toNativeConfig (config : Config) : Except Quic.TlsError Tls.Handshake.Config :=
  match checkOfferedCipherSuites config.binding.offeredCipherSuites with
  | .error e => .error e
  | .ok suites =>
      match handshakeConfig config with
      | .error e => .error e
      | .ok seam =>
          match seam.localTransportParameters with
          | none => .error (.localTransportParametersInvalid .invalidValue)
          | some payload =>
              match alpnOfBytes config.binding.alpnProtocols with
              | .error e => .error e
              | .ok alpn =>
                  .ok {
                    tls := {
                      host := config.host
                      caFile := config.caFile
                      clientCertFile := config.clientCertFile
                      clientKeyFile := config.clientKeyFile
                      alpn := alpn
                      postHandshakeAuth := config.postHandshakeAuth
                    }
                    role := nativeRoleOf config.binding.role
                    cipherSuites := suites.toArray
                    extensionPayload := ByteArray.mk payload.toArray
                    serverCertFile := config.serverCertFile
                    serverKeyFile := config.serverKeyFile
                  }

end QuicTls
