import Lake
open Lake DSL

/-!
The `quic-interop` package drives the delivered loopback server driver against an independent
OpenSSL QUIC client (`openssl s_client -quic`) over loopback with runtime-generated temporary
credentials. The package requires the root `quic` core and the `quic-driver` package by path
and pins the same external git dependencies through its manifest.
-/

package «quic-interop» where
  version := v!"0.1.0"
  description := "Independent OpenSSL QUIC peer interop check for the loopback server driver."
  keywords := #["quic", "interop", "openssl", "loopback", "server"]
  license := "Apache-2.0"
  fixedToolchain := true
  precompileImports := true

require quic from "../.."
require «quic-driver» from "../quic-driver"

/-- The server executable driven by `interop.sh`. It imports `QuicDriver`, `QuicCrypto`, and
LeanIn; OpenSSL and libuv are linked with `moreLinkArgs`, while transitive `extern_lib`
archives are linked automatically. -/
lean_exe «quic-interop-server» where
  root := `Main
  srcDir := "server"
  moreLinkArgs := #["-lssl", "-lcrypto", "-luv"]
