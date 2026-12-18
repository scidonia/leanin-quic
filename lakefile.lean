import Lake
open System Lake DSL

/-!
The `quic` package: a runtime-free QUIC protocol core, so that a Lean runtime can carry a QUIC
connection over a datagram socket it already owns.

The `Quic` library is the only default target, and that is deliberate. Its root module `Quic`
imports nothing today, so a plain `lake build` compiles an empty core and nothing else. The
protocol modules (varint and frame codecs, packet protection, stream and connection state
machines, recovery decisions) arrive with later work, and the submodule glob picks a module up
as it lands. A test, proof harness, or carrier module stays out of this target. The LeanIn
carrier is planned as a separate package under `packages/`, not part of this library.
-/

package quic where
  version := v!"0.1.0"
  description := "A verified QUIC protocol core and LeanIn carrier for Lean 4."
  keywords := #["quic", "transport", "leanin"]
  license := "Apache-2.0"
  licenseFiles := #["LICENSE", "NOTICE"]
  fixedToolchain := true

/-- The QUIC core library. Its root module is `Quic`. The submodule glob is added with the first
module under `Quic/`, so it joins the target without a second list to maintain; test,
proof-harness, and carrier modules stay out of this target. -/
@[default_target]
lean_lib Quic where
  globs := #[.one `Quic]
