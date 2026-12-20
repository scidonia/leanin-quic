#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$script_dir/../../.." && pwd)"
cd "$root"

base="f008299c0f551cf6ef21d23bfc34255e683d3a21"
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

[[ -f packages/quic-driver/lakefile.lean ]] ||
  fail "packages/quic-driver/lakefile.lean is missing; the runtime driver package must coexist with the root package"
grep -Fq 'quic-tls' packages/quic-driver/lakefile.lean ||
  fail "packages/quic-driver/lakefile.lean does not reference the runtime driver package quic-tls"
[[ -f packages/quic-driver/QuicDriver/Types.lean ]] ||
  fail "packages/quic-driver/QuicDriver/Types.lean is missing"
grep -Eq '^import (QuicTls|LeanIn)' packages/quic-driver/QuicDriver/Types.lean ||
  fail "packages/quic-driver/QuicDriver/Types.lean does not contain the runtime import marker"

expect_grep_exit1 "root FFI search" -rnE '^import (ScCrypto|LeanIn|Std\.Async|Tls(\.|$))|@\[extern' Quic tests lakefile.lean
lakefile_forbidden='^[[:space:]]*require|sc-crypto|sc-tls|quic-tls|quic-crypto|quic-driver'
control_lakefile="$(grep -nE "$lakefile_forbidden" packages/quic-driver/lakefile.lean || true)"
printf '%s\n' "$control_lakefile" |
  grep -Eq '^[0-9]+:[[:space:]]*require' ||
  fail "control failed: root-lakefile pattern did not match a require line in packages/quic-driver/lakefile.lean"
printf '%s\n' "$control_lakefile" |
  grep -Eq '^[0-9]+:.*quic-tls' ||
  fail "control failed: root-lakefile pattern did not match quic-tls in packages/quic-driver/lakefile.lean"
expect_grep_exit1 "root lakefile forbidden references" -nE "$lakefile_forbidden" lakefile.lean

[[ -f packages/quic-tls/QuicTls/Adapter.lean ]] ||
  fail "packages/quic-tls/QuicTls/Adapter.lean is missing"
control_import="$(grep -nE '^import (ScCrypto|LeanIn|Std\.Async|Tls(\.|$))|@\[extern' packages/quic-tls/QuicTls/Adapter.lean || true)"
printf '%s\n' "$control_import" |
  grep -Eq '^[0-9]+:import Tls\.Handshake$' ||
  fail "control failed: import pattern did not match 'import Tls.Handshake' in packages/quic-tls/QuicTls/Adapter.lean"

control_struct="$(grep -n 'structure Handshake (S : Type) where' Quic/Handshake.lean || true)"
printf '%s\n' "$control_struct" |
  grep -Eq '^64:structure Handshake \(S : Type\) where$' ||
  fail "control failed: expected structure Handshake at Quic/Handshake.lean:64, observed: $control_struct"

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

check_approved_root_drift() {
  local repo_dir="$1"
  local base_ref="$2"
  local drift_file
  drift_file="$(mktemp "$probe_dir/root-drift.XXXXXX")" ||
    fail "approved-path drift check could not create a temporary file"

  local diff_output diff_status=0
  diff_output="$(git -C "$repo_dir" diff --name-only "$base_ref" -- Quic tests 2>&1)" ||
    diff_status=$?
  if [[ "$diff_status" -ne 0 ]]; then
    rm -f "$drift_file"
    fail "approved-path drift check could not run (git diff exit $diff_status): $diff_output"
  fi
  printf '%s\n' "$diff_output" > "$drift_file"

  local others_output others_status=0
  others_output="$(git -C "$repo_dir" ls-files --others --exclude-standard -- Quic tests 2>&1)" ||
    others_status=$?
  if [[ "$others_status" -ne 0 ]]; then
    rm -f "$drift_file"
    fail "approved-path drift check could not run (git ls-files exit $others_status): $others_output"
  fi
  printf '%s\n' "$others_output" >> "$drift_file"

  local path
  while IFS= read -r path; do
    [[ -n "$path" ]] || continue
    approved_root_path "$path" || {
      rm -f "$drift_file"
      fail "unauthorized root path drift: $path (base $base_ref)"
    }
  done < "$drift_file"
  rm -f "$drift_file"
}

control_empty_tree() {
  local repo_dir="$1"
  local tree
  tree="$(git -C "$repo_dir" mktree </dev/null)" ||
    fail "control setup failed: could not compute the empty tree for $repo_dir"
  [[ "$tree" == "4b825dc642cb6eb9a060e54bf8d69288fbee4904" ]] ||
    fail "control setup failed: unexpected empty tree for $repo_dir: $tree"
  printf '%s\n' "$tree"
}

tracked_control_repo="$probe_dir/control-tracked"
git init -q "$tracked_control_repo" ||
  fail "control setup failed: could not initialize $tracked_control_repo"
mkdir -p "$tracked_control_repo/Quic"
printf '%s\n' 'theorem controlTracked : True := trivial' > "$tracked_control_repo/Quic/Packet.lean"
git -C "$tracked_control_repo" add Quic/Packet.lean ||
  fail "control setup failed: could not stage Quic/Packet.lean"
tracked_empty_tree="$(control_empty_tree "$tracked_control_repo")"
tracked_output=""
tracked_status=0
tracked_output="$(check_approved_root_drift "$tracked_control_repo" "$tracked_empty_tree" 2>&1)" ||
  tracked_status=$?
[[ "$tracked_status" -ne 0 ]] ||
  fail "control failed: tracked Quic/Packet.lean was not reported as unauthorized drift"
[[ "$tracked_output" == *"unauthorized root path drift: Quic/Packet.lean (base $tracked_empty_tree)"* ]] ||
  fail "control failed: tracked drift output did not name Quic/Packet.lean and base $tracked_empty_tree: $tracked_output"

untracked_control_repo="$probe_dir/control-untracked"
git init -q "$untracked_control_repo" ||
  fail "control setup failed: could not initialize $untracked_control_repo"
mkdir -p "$untracked_control_repo/Quic"
printf '%s\n' 'theorem controlUntracked : True := trivial' > "$untracked_control_repo/Quic/Stray.lean"
untracked_empty_tree="$(control_empty_tree "$untracked_control_repo")"
untracked_output=""
untracked_status=0
untracked_output="$(check_approved_root_drift "$untracked_control_repo" "$untracked_empty_tree" 2>&1)" ||
  untracked_status=$?
[[ "$untracked_status" -ne 0 ]] ||
  fail "control failed: untracked Quic/Stray.lean was not reported as unauthorized drift"
[[ "$untracked_output" == *"unauthorized root path drift: Quic/Stray.lean (base $untracked_empty_tree)"* ]] ||
  fail "control failed: untracked drift output did not name Quic/Stray.lean and base $untracked_empty_tree: $untracked_output"

approved_control_repo="$probe_dir/control-approved"
git init -q "$approved_control_repo" ||
  fail "control setup failed: could not initialize $approved_control_repo"
mkdir -p "$approved_control_repo/Quic/Connection/Engine"
printf '%s\n' 'theorem controlApproved : True := trivial' > "$approved_control_repo/Quic/Connection/Engine/Retry.lean"
git -C "$approved_control_repo" add Quic/Connection/Engine/Retry.lean ||
  fail "control setup failed: could not stage Quic/Connection/Engine/Retry.lean"
approved_empty_tree="$(control_empty_tree "$approved_control_repo")"
approved_output=""
approved_status=0
approved_output="$(check_approved_root_drift "$approved_control_repo" "$approved_empty_tree" 2>&1)" ||
  approved_status=$?
[[ "$approved_status" -eq 0 ]] ||
  fail "control failed: approved inventory Quic/Connection/Engine/Retry.lean was reported as drift: $approved_output"
[[ -z "$approved_output" ]] ||
  fail "control failed: approved inventory produced unexpected output: $approved_output"

check_approved_root_drift "$root" "$base"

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

echo "ok   FFI1: runtime driver package coexists with an FFI-free root Quic package; root Quic/ and tests/ required paths and approved-path drift checks pass (base $base), root lakefile content checked, and root build/quic-check pass (build state: $build_state)"
