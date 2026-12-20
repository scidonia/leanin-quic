import Lake
open Lake DSL

/-!
The `leanin-quic` package drives the pure `Quic` connection engine over LeanIn's owner-pinned
UDP datagram client on one owner lane. The package requires the root `quic` core from `../..`
and LeanIn `v0.27.0`. `precompileImports := true` is needed because Lean 4.35 elaborates non-module
files whose imported modules carry `@[extern]`-backed initializers (LeanIn's `AtomicUInt64`).
-/

package «leanin-quic» where
  fixedToolchain := true
  precompileImports := true

require leanin from git "https://github.com/scidonia/leanin.git" @ "v0.27.0"
require quic from "../.."

/-- The carrier library. Its root module is `LeaninQuic`; the submodule glob covers every module
under `LeaninQuic/`. -/
@[default_target]
lean_lib LeaninQuic where
  globs := #[.andSubmodules `LeaninQuic]

/-- Check support modules under `tests/`, mirroring the root `QuicCheckSupport` library. -/
lean_lib LeaninQuicCheckSupport where
  srcDir := "tests"
  globs := #[.one `LeaninQuicCheckSupport, .submodules `LeaninQuicCheck]

/-- The runnable check executable, rooted under `tests/`. -/
lean_exe «leanin-quic-check» where
  root := `LeaninQuicCheck
  srcDir := "tests"
  extraDepTargets := #[`LeaninQuicCheckSupport]
  moreLinkArgs := #["-luv"]
