#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$script_dir/../../.." && pwd)"
cd "$root"

base="b9ee97ebc3e44b9e5dffd35e4400e77a804d9648"
probe_dir=""

cleanup() {
  if [[ -n "$probe_dir" ]]; then
    rm -rf "$probe_dir"
  fi
}
trap cleanup EXIT

fail() {
  printf 'FAIL FFI1: %s\n' "$*" >&2
  exit 1
}

expect_grep_exit1() {
  local label="$1"
  shift
  local output status
  set +e
  output="$(grep "$@" 2>&1)"
  status=$?
  set -e
  if [[ "$status" -eq 0 ]]; then
    fail "$label matched: $output"
  fi
  if [[ "$status" -ne 1 ]]; then
    fail "$label could not run (exit $status): $output"
  fi
}

[[ -f packages/quic-tls/lakefile.lean ]] ||
  fail "packages/quic-tls/lakefile.lean is missing; the adapter package must coexist with the root package"
grep -Fq 'sc-tls-lean' packages/quic-tls/lakefile.lean ||
  fail "packages/quic-tls/lakefile.lean does not reference sc-tls-lean"

if [[ -f packages/quic-tls/QuicTls/Adapter.lean ]]; then
  adapter_file="packages/quic-tls/QuicTls/Adapter.lean"
else
  adapter_file="packages/quic-tls/QuicTls/Config.lean"
fi
[[ -f "$adapter_file" ]] ||
  fail "$adapter_file is missing"
grep -Eq '^import Tls\.Handshake' "$adapter_file" ||
  fail "$adapter_file does not contain ^import Tls.Handshake"

expect_grep_exit1 "root FFI search" -rnE '^import (ScCrypto|LeanIn|Std\.Async|Tls(\.|$))|@\[extern' Quic tests lakefile.lean
expect_grep_exit1 "root lakefile forbidden references" -nE '^require|sc-tls|quic-tls' lakefile.lean

control_struct="$(grep -n 'structure Handshake (S : Type) where' Quic/Handshake.lean || true)"
printf '%s\n' "$control_struct" |
  grep -Eq '^64:structure Handshake \(S : Type\) where$' ||
  fail "control failed: expected structure Handshake at Quic/Handshake.lean:64, observed: $control_struct"

control_import="$(grep -nE '^import (ScCrypto|LeanIn|Std\.Async|Tls(\.|$))|@\[extern' "$adapter_file" || true)"
printf '%s\n' "$control_import" |
  grep -Eq '^[0-9]+:import Tls\.Handshake$' ||
  fail "control failed: import pattern did not match 'import Tls.Handshake' in $adapter_file"

probe_dir="$(mktemp -d)"
printf '%s\n' '@[extern "probe"]' > "$probe_dir/Probe.lean"
probe_match="$(grep -nE '@\[extern' "$probe_dir/Probe.lean" || true)"
[[ -n "$probe_match" ]] ||
  fail "control failed: @[extern pattern did not match the temporary probe file"

has_trimmed_line() {
  local file="$1"
  local expected="$2"
  sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' "$file" | grep -Fxq -- "$expected"
}

grep -Fq 'packages/leanin-quic' lakefile.lean ||
  fail "lakefile.lean does not name packages/leanin-quic"

mapfile -t root_pkg_tokens < <(grep -oE 'packages/[A-Za-z0-9][A-Za-z0-9_.-]*' lakefile.lean || true)
[[ "${#root_pkg_tokens[@]}" -gt 0 ]] ||
  fail "lakefile.lean has no packages/<name> path token"
for token in "${root_pkg_tokens[@]}"; do
  [[ "$token" == "packages/leanin-quic" ]] ||
    fail "lakefile.lean names another package path: $token"
done
printf '%s\n' 'The package lives under `packages/probe-pkg`.' > "$probe_dir/pkg-token-probe.lean"
probe_tokens="$(grep -oE 'packages/[A-Za-z0-9][A-Za-z0-9_.-]*' "$probe_dir/pkg-token-probe.lean" || true)"
[[ "$probe_tokens" == "packages/probe-pkg" ]] ||
  fail "control failed: packages/<name> token detector did not report packages/probe-pkg"

has_trimmed_line lakefile.lean 'package quic where' ||
  fail "lakefile.lean does not declare package quic where"
has_trimmed_line lakefile.lean 'version := v!"0.1.0"' ||
  fail "lakefile.lean does not declare version := v!\"0.1.0\""
has_trimmed_line lakefile.lean 'description := "A pure, FFI-free QUIC protocol core for Lean 4; the LeanIn carrier is the separate package leanin-quic."' ||
  fail "lakefile.lean does not keep the package description"
has_trimmed_line lakefile.lean 'keywords := #["quic", "transport", "leanin"]' ||
  fail "lakefile.lean does not keep the package keywords"
has_trimmed_line lakefile.lean 'license := "Apache-2.0"' ||
  fail "lakefile.lean does not declare license := \"Apache-2.0\""
has_trimmed_line lakefile.lean 'licenseFiles := #["LICENSE", "NOTICE"]' ||
  fail "lakefile.lean does not declare licenseFiles := #[\"LICENSE\", \"NOTICE\"]"
has_trimmed_line lakefile.lean 'fixedToolchain := true' ||
  fail "lakefile.lean does not set fixedToolchain := true"
grep -Eq '^[[:space:]]*lean_lib Quic([[:space:]]|$)' lakefile.lean ||
  fail "lakefile.lean does not declare lean_lib Quic"
grep -Eq '^[[:space:]]*lean_lib QuicCheckSupport([[:space:]]|$)' lakefile.lean ||
  fail "lakefile.lean does not declare lean_lib QuicCheckSupport"
has_trimmed_line lakefile.lean 'lean_exe «quic-check» where' ||
  fail "lakefile.lean does not declare lean_exe «quic-check» where"
has_trimmed_line lakefile.lean 'globs := #[.andSubmodules `Quic]' ||
  fail "lakefile.lean does not keep globs := #[.andSubmodules `Quic]"
has_trimmed_line lakefile.lean 'globs := #[.submodules `QuicCheck]' ||
  fail "lakefile.lean does not keep globs := #[.submodules `QuicCheck]"
has_trimmed_line lakefile.lean 'root := `QuicCheck' ||
  fail "lakefile.lean does not keep root := `QuicCheck"
has_trimmed_line lakefile.lean 'srcDir := "tests"' ||
  fail "lakefile.lean does not keep srcDir := \"tests\""
has_trimmed_line lakefile.lean 'supportInterpreter := true' ||
  fail "lakefile.lean does not keep supportInterpreter := true"
has_trimmed_line lakefile.lean 'extraDepTargets := #[`QuicCheckSupport]' ||
  fail "lakefile.lean does not keep extraDepTargets := #[`QuicCheckSupport]"

approved_root_path() {
  case "$1" in
    Quic/Connection/Engine.lean|Quic/Connection/Engine/*|Quic/Error.lean|Quic/Proof/*|tests/QuicCheck/Vectors.lean|tests/QuicCheck/Contracts.lean|tests/QuicCheck/Vectors/*|tests/QuicCheck/Contracts/*)
      return 0
      ;;
    *)
      return 1
      ;;
  esac
}

approved_root_path "Quic/Connection/Engine/Retry.lean" ||
  fail "control failed: approved-path predicate rejected Quic/Connection/Engine/Retry.lean"
if approved_root_path "Quic/Packet.lean"; then
  fail "control failed: approved-path predicate accepted Quic/Packet.lean"
fi

drift_file="$probe_dir/root-drift.txt"
set +e
git diff --name-only "$base" -- Quic tests > "$drift_file" 2>&1
diff_status=$?
set -e
if [[ "$diff_status" -ne 0 ]]; then
  fail "approved-path drift check could not run (git diff exit $diff_status): $(cat "$drift_file")"
fi
git ls-files --others --exclude-standard -- Quic tests >> "$drift_file"
while IFS= read -r path; do
  [[ -n "$path" ]] || continue
  approved_root_path "$path" ||
    fail "unauthorized root path drift: $path (base $base)"
done < "$drift_file"

for required in \
  Quic/Connection/Engine/Retry.lean \
  tests/QuicCheck/Vectors/ConnectionEngine/Retry.lean \
  tests/QuicCheck/Contracts/ConnectionEngine/Retry.lean; do
  [[ -f "$required" ]] || fail "required RT path is missing: $required"
done
grep -Fq 'QuicCheck.Vectors.ConnectionEngine.Retry' \
  tests/QuicCheck/Vectors/ConnectionEngine.lean ||
  fail "tests/QuicCheck/Vectors/ConnectionEngine.lean does not import or name QuicCheck.Vectors.ConnectionEngine.Retry"
grep -Fq 'QuicCheck.Contracts.ConnectionEngine.Retry' \
  tests/QuicCheck/Contracts/ConnectionEngine.lean ||
  fail "tests/QuicCheck/Contracts/ConnectionEngine.lean does not import or name QuicCheck.Contracts.ConnectionEngine.Retry"

if [[ -d .lake ]]; then
  build_state="warmed"
else
  build_state="clean"
fi

set +e
root_output="$(nix develop "path:$root" -c bash -c 'lake build && lake exe quic-check' 2>&1)"
root_status=$?
set -e
if [[ "$root_status" -ne 0 ]]; then
  printf '%s\n' "$root_output" >&2
  fail "root lake build or quic-check failed (exit $root_status)"
fi

echo "ok   FFI1: FFI adapter package coexists with an FFI-free root Quic package; root Quic/ and tests/ required paths and approved-path drift checks pass (base $base), root lakefile content checked, and root build/quic-check pass (build state: $build_state)"
