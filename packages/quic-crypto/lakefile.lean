import Lake
open Lake DSL

/-!
The `quic-crypto` package adapts the OpenSSL-backed `sc-crypto-ffi` package to the `Quic`
protocol core. It exposes the raw packet-protection primitives (HKDF, AES-128/256-GCM,
ChaCha20-Poly1305, AES-ECB and ChaCha20 header-protection blocks, and OS random bytes) and,
in the concrete adapter, supplies a `Quic.CryptoPrimitives` value for the pure core.

The package requires the root `quic` package by path and pins `sc-crypto-ffi` at the
`v0.2.0` tag. The `quic-crypto-check` executable links the OpenSSL library with `-lcrypto`;
`sc-crypto-ffi`'s `extern_lib` archive is linked automatically.
-/

package «quic-crypto» where
  version := v!"0.1.0"
  description := "OpenSSL-backed crypto primitives and Quic.CryptoPrimitives adapter over sc-crypto-ffi."
  keywords := #["quic", "crypto", "openssl", "aead", "hkdf"]
  license := "Apache-2.0"
  fixedToolchain := true

require quic from "../.."
require «sc-crypto-ffi» from git "https://github.com/scidonia/sc-crypto-lean.git" @ "v0.2.0" / "packages/sc-crypto-ffi"

/-- The public crypto module. Its root module is `QuicCrypto`. -/
@[default_target]
lean_lib QuicCrypto where
  globs := #[.one `QuicCrypto]

/-- Support modules for the check executable under `check/`. Not a default target. -/
lean_lib QuicCryptoCheckSupport where
  srcDir := "check"
  globs := #[.one `Check, .andSubmodules `Vectors, .andSubmodules `Contracts]

/-- The runnable check executable, rooted under `check/`. It imports `QuicCrypto` and the
check harness under `check/`; the OpenSSL bridge archive is linked automatically from the
`sc-crypto-ffi` dependency, while the executable adds `-lcrypto`. -/
lean_exe «quic-crypto-check» where
  root := `Main
  srcDir := "check"
  extraDepTargets := #[`QuicCryptoCheckSupport]
  moreLinkArgs := #["-lcrypto"]
