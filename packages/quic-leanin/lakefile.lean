import Lake
open Lake DSL

/-!
The `quicLeanin` package drives the pure `Quic` connection engine over LeanIn's owner-pinned
UDP datagram client on one owner lane. The package requires the root `quic` core from `../..`
and LeanIn `v0.26.1`. `precompileImports := true` is needed because Lean 4.35 elaborates non-module
files whose imported modules carry `@[extern]`-backed initializers (LeanIn's `AtomicUInt64`).
-/

package quicLeanin where
  fixedToolchain := true
  precompileImports := true

require leanin from git "https://github.com/scidonia/leanin.git" @ "v0.26.1"
require quic from "../.."

/-- The carrier library. Its root module is `QuicLeanin`; the submodule glob covers every module
under `QuicLeanin/`. -/
@[default_target]
lean_lib QuicLeanin where
  globs := #[.andSubmodules `QuicLeanin]

/-- Check support modules under `tests/`, mirroring the root `QuicCheckSupport` library. -/
lean_lib QuicLeaninCheckSupport where
  srcDir := "tests"
  globs := #[.one `QuicLeaninCheckSupport, .submodules `QuicLeaninCheck]

/-- The runnable check executable, rooted under `tests/`. -/
lean_exe «quic-leanin-check» where
  root := `QuicLeaninCheck
  srcDir := "tests"
  extraDepTargets := #[`QuicLeaninCheckSupport]
  moreLinkArgs := #["-luv"]
