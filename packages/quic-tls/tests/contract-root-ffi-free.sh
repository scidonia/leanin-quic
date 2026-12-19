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

expect_grep_exit1 "root FFI search" -rnE '^import (ScCrypto|LeanIn|Std\.Async|Tls(\.|$))|@\[extern' Quic lakefile.lean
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

echo "ok   FFI1: FFI adapter package coexists with an FFI-free root Quic package; root paths match $base and root build/quic-check pass (build state: $build_state)"
