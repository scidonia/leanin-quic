import Lake
open Lake DSL

/-!
The `quic-tls` package maps the pure `Quic` binding configuration to the `sc-tls-lean` TLS 1.3
handshake session (`Tls.Handshake`). The public `QuicTls` library exposes `QuicTls.Config`,
`handshakeConfig`, `checkOfferedCipherSuites`, and `toNativeConfig`.

The package requires the root `quic` package by path and pins `sc-tls-lean` at the `v0.8.0` tag.
The `quic-tls-check` executable links the OpenSSL libraries with `-lssl -lcrypto`; the
dependency's OpenSSL `extern_lib` archive is linked automatically.
-/

package «quic-tls» where
  version := v!"0.1.0"
  description := "TLS binding configuration mapping to sc-tls-lean for the Quic handshake seam."
  keywords := #["quic", "tls", "openssl", "handshake"]
  license := "Apache-2.0"
  fixedToolchain := true

require quic from "../.."
require «tls» from git "https://github.com/scidonia/sc-tls-lean.git" @ "v0.9.0"

/-- The public TLS binding configuration mapping library, rooted at `QuicTls`. -/
@[default_target]
lean_lib QuicTls where
  globs := #[.one `QuicTls, .andSubmodules `QuicTls]

/-- Support modules for the check executable under `check/`. Not a default target. -/
lean_lib QuicTlsCheckSupport where
  srcDir := "check"
  globs := #[.one `Check, .andSubmodules `Vectors, .andSubmodules `Contracts]

/-- The runnable check executable, rooted under `check/`. It imports `QuicTls` and the check
harness under `check/`; the OpenSSL bridge archive is linked automatically from the `tls`
dependency, while the executable adds `-lssl` and `-lcrypto`. -/
lean_exe «quic-tls-check» where
  root := `Main
  srcDir := "check"
  extraDepTargets := #[`QuicTlsCheckSupport]
  moreLinkArgs := #["-lssl", "-lcrypto"]
