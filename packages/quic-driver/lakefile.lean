import Lake
open Lake DSL

/-!
The `quic-driver` package drives the pure `Quic` connection engine over a real loopback UDP
endpoint with the concrete OpenSSL-backed crypto primitives (`QuicCrypto`) and the native TLS 1.3
handshake adapter (`QuicTls`), using the LeanIn owner-lane UDP carrier.

The package requires the root `quic` core and the three sibling packages by path and pins their
external git dependencies through its manifest. `precompileImports := true` is needed because
LeanIn carries `@[extern]`-backed initializers. The `quic-driver-check` executable links OpenSSL
and libuv with `-lssl -lcrypto -luv`; transitive `extern_lib` archives are linked automatically.
-/

package «quic-driver» where
  version := v!"0.1.0"
  description := "Loopback QUIC connection driver over the pure engine, QuicCrypto, QuicTls, and LeanIn UDP."
  keywords := #["quic", "driver", "loopback", "leanin", "tls"]
  license := "Apache-2.0"
  fixedToolchain := true
  precompileImports := true

require quic from "../.."
require «quic-crypto» from "../quic-crypto"
require «leanin-quic» from "../leanin-quic"
require «quic-tls» from "../quic-tls"

/-- The public driver library, rooted at `QuicDriver`. -/
@[default_target]
lean_lib QuicDriver where
  globs := #[.one `QuicDriver, .andSubmodules `QuicDriver]

/-- Support modules for the check executable under `check/`. Not a default target. -/
lean_lib QuicDriverCheckSupport where
  srcDir := "check"
  globs := #[.one `QuicDriverCheckSupport, .andSubmodules `QuicDriverCheck]

/-- The runnable check executable, rooted under `check/`. It imports `QuicDriver` and the check
harness under `check/`; the OpenSSL and libuv system libraries are linked with `moreLinkArgs`,
while transitive `extern_lib` archives are linked automatically. -/
lean_exe «quic-driver-check» where
  root := `Main
  srcDir := "check"
  extraDepTargets := #[`QuicDriverCheckSupport]
  moreLinkArgs := #["-lssl", "-lcrypto", "-luv"]

/-- Support modules for the measurement harness under `bench/`. Not a default target. -/
lean_lib QuicDriverBenchSupport where
  srcDir := "bench"
  globs := #[.one `QuicDriverBenchSupport, .submodules `Bench]

/-- The measurement-only benchmark executable, rooted under `bench/`. It imports the public
`QuicDriver`, `QuicCrypto`, and `QuicTls` modules and links OpenSSL and libuv with the same
`moreLinkArgs` as `quic-driver-check`. Not part of the default build target. -/
lean_exe «quic-driver-bench» where
  root := `BenchMain
  srcDir := "bench"
  extraDepTargets := #[`QuicDriverBenchSupport]
  moreLinkArgs := #["-lssl", "-lcrypto", "-luv"]
