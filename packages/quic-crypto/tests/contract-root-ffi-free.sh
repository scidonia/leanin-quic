#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$script_dir/../../.." && pwd)"
cd "$root"

base="d43648786d80dc439de1bab8f7471e6494efa739"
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

[[ -f packages/quic-crypto/lakefile.lean ]] ||
  fail "packages/quic-crypto/lakefile.lean is missing; the adapter package must coexist with the root package"
grep -Fq 'sc-crypto-ffi' packages/quic-crypto/lakefile.lean ||
  fail "packages/quic-crypto/lakefile.lean does not reference sc-crypto-ffi"
[[ -f packages/quic-crypto/QuicCrypto.lean ]] ||
  fail "packages/quic-crypto/QuicCrypto.lean is missing"
grep -Eq '^import ScCrypto' packages/quic-crypto/QuicCrypto.lean ||
  fail "packages/quic-crypto/QuicCrypto.lean does not contain ^import ScCrypto"

expect_grep_exit1 "root FFI search" -rnE '^import (ScCrypto|LeanIn|Std\.Async)|@\[extern' Quic lakefile.lean
expect_grep_exit1 "root lakefile forbidden references" -nE '^require|sc-crypto-ffi|quic-crypto' lakefile.lean

control_struct="$(grep -n 'structure CryptoPrimitives' Quic/Crypto.lean || true)"
printf '%s\n' "$control_struct" |
  grep -Eq '^70:structure CryptoPrimitives where$' ||
  fail "control failed: expected structure CryptoPrimitives at Quic/Crypto.lean:70, observed: $control_struct"

control_import="$(grep -nE '^import (ScCrypto|LeanIn|Std\.Async)|@\[extern' packages/quic-crypto/QuicCrypto.lean || true)"
printf '%s\n' "$control_import" |
  grep -Eq '^[0-9]+:import ScCrypto$' ||
  fail "control failed: import pattern did not match 'import ScCrypto' in packages/quic-crypto/QuicCrypto.lean"

control_ffi="$(grep -nE 'sc-crypto-ffi' packages/quic-crypto/lakefile.lean || true)"
[[ -n "$control_ffi" ]] ||
  fail "control failed: sc-crypto-ffi pattern did not match packages/quic-crypto/lakefile.lean"

probe_dir="$(mktemp -d)"
printf '%s\n' '@[extern "probe"]' > "$probe_dir/Probe.lean"
probe_match="$(grep -nE '@\[extern' "$probe_dir/Probe.lean" || true)"
[[ -n "$probe_match" ]] ||
  fail "control failed: @[extern pattern did not match the temporary probe file"

set +e
diff_output="$(git diff --exit-code "$base" -- Quic lakefile.lean tests 2>&1)"
diff_status=$?
set -e
if [[ "$diff_status" -ne 0 ]]; then
  fail "root paths differ from $base (git diff exit $diff_status): $diff_output"
fi

status_output="$(git status --porcelain -- Quic lakefile.lean tests)"
if [[ -n "$status_output" ]]; then
  fail "root paths have working-tree changes: $status_output"
fi

set +e
root_output="$(nix develop "path:$root" -c bash -c 'lake build && lake exe quic-check' 2>&1)"
root_status=$?
set -e
if [[ "$root_status" -ne 0 ]]; then
  printf '%s\n' "$root_output" >&2
  fail "root lake build or quic-check failed (exit $root_status)"
fi

echo "ok   FFI1: FFI adapter package coexists with an FFI-free root Quic package; root paths match $base and root build/quic-check pass"
