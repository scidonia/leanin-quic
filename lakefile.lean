import Lake
open System Lake DSL

/-!
The `quic` package is the pure, FFI-free QUIC protocol core. The LeanIn carrier is planned as a
separate package under `packages/leanin-quic`, not part of this library.

The `Quic` library is the only default target, and that is deliberate. Its root module `Quic`
imports the core types, the Q1 wire codecs, the Q3 stream and flow-control state machines, and
their proofs, so a plain `lake build` compiles the pure protocol core and nothing else. The
submodule glob picks up every module under `Quic/`. A test, proof harness, or carrier module
stays out of this target.
-/

package quic where
  version := v!"0.1.0"
  description := "A pure, FFI-free QUIC protocol core for Lean 4; the LeanIn carrier is the separate package leanin-quic."
  keywords := #["quic", "transport", "leanin"]
  license := "Apache-2.0"
  licenseFiles := #["LICENSE", "NOTICE"]
  fixedToolchain := true

/-- The QUIC core library. Its root module is `Quic`. The submodule glob covers every module
under `Quic/`, so new protocol modules join the target without a second list to maintain; test,
proof-harness, and carrier modules stay out of this target. -/
@[default_target]
lean_lib Quic where
  globs := #[.andSubmodules `Quic]

/-- Support modules for the check executable under `tests/`. Not a default target. -/
lean_lib QuicCheckSupport where
  srcDir := "tests"
  globs := #[.submodules `QuicCheck]

/-- The runnable check executable, rooted under `tests/`. It imports the `Quic` library and core
Lean only and is not part of the default build target. -/
lean_exe «quic-check» where
  root := `QuicCheck
  srcDir := "tests"
  supportInterpreter := true
  extraDepTargets := #[`QuicCheckSupport]
