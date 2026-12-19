#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$script_dir/../../.." && pwd)"
cd "$root"

pkg="packages/quic-crypto"
manifest="$pkg/lake-manifest.json"

fail() {
  printf 'FAIL PKG1: %s\n' "$*" >&2
  exit 1
}

for path in \
  "$pkg/lakefile.lean" \
  "$pkg/lean-toolchain" \
  "$pkg/lake-manifest.json" \
  "$pkg/QuicCrypto.lean"; do
  [[ -f "$path" ]] || fail "$path is missing"
done

expected_toolchain="leanprover/lean4:v4.35.0"
cmp -s "$pkg/lean-toolchain" lean-toolchain ||
  fail "packages/quic-crypto/lean-toolchain and root lean-toolchain are not byte-identical"
for toolchain_file in "$pkg/lean-toolchain" lean-toolchain; do
  [[ "$(cat "$toolchain_file")" == "$expected_toolchain" ]] ||
    fail "$toolchain_file is '$(cat "$toolchain_file")', expected '$expected_toolchain'"
done

grep -Eq '^[[:space:]]*fixedToolchain[[:space:]]*:=[[:space:]]*true[[:space:]]*$' \
  "$pkg/lakefile.lean" ||
  fail "packages/quic-crypto/lakefile.lean does not set fixedToolchain := true"

grep -Fxq 'require quic from "../.."' "$pkg/lakefile.lean" ||
  fail 'packages/quic-crypto/lakefile.lean does not contain the line require quic from "../.."'

grep -Fxq 'require «sc-crypto-ffi» from git "https://github.com/scidonia/sc-crypto-lean.git" @ "v0.2.0" / "packages/sc-crypto-ffi"' \
  "$pkg/lakefile.lean" ||
  fail 'packages/quic-crypto/lakefile.lean does not contain the exact «sc-crypto-ffi» v0.2.0 git require'

exe_block="$(awk '
  /^lean_exe «quic-crypto-check» where[[:space:]]*$/ { in_block = 1; found = 1; next }
  in_block && /^[^[:space:]]/ { in_block = 0 }
  in_block { print }
  END { if (!found) exit 1 }
' "$pkg/lakefile.lean")" || fail "packages/quic-crypto/lakefile.lean has no lean_exe «quic-crypto-check» block"

printf '%s\n' "$exe_block" |
  grep -Eq '^[[:space:]]*moreLinkArgs[[:space:]]*:=[[:space:]]*#\["-lcrypto"\][[:space:]]*$' ||
  fail 'the lean_exe «quic-crypto-check» block does not set moreLinkArgs := #["-lcrypto"]'

[[ -s "$manifest" ]] || fail "packages/quic-crypto/lake-manifest.json is empty"
command -v python3 >/dev/null 2>&1 ||
  fail "python3 is required to parse packages/quic-crypto/lake-manifest.json"

python3 - "$manifest" <<'PY' || fail "lake-manifest.json does not record the required «sc-crypto-ffi» git pin"
import json
import sys

with open(sys.argv[1], encoding="utf-8") as handle:
    data = json.load(handle)

packages = data.get("packages")
if not isinstance(packages, list):
    raise SystemExit("manifest has no top-level packages array")

matches = [
    entry for entry in packages
    if isinstance(entry, dict) and entry.get("name") == "«sc-crypto-ffi»"
]
if len(matches) != 1:
    raise SystemExit(
        f"expected exactly one «sc-crypto-ffi» package object, found {len(matches)}"
    )

entry = matches[0]
expected = {
    "type": "git",
    "url": "https://github.com/scidonia/sc-crypto-lean.git",
    "subDir": "packages/sc-crypto-ffi",
    "inputRev": "v0.2.0",
    "rev": "8541e02454cc9202f4bc681607d2ef726efc6662",
}
for key, value in expected.items():
    if entry.get(key) != value:
        raise SystemExit(
            f"«sc-crypto-ffi» {key} expected {value!r}, observed {entry.get(key)!r}"
        )
PY

set +e
build_output="$(nix develop "path:$root" -c bash -c 'cd packages/quic-crypto && lake build && lake exe quic-crypto-check' 2>&1)"
build_status=$?
set -e
if [[ "$build_status" -ne 0 ]]; then
  printf '%s\n' "$build_output" >&2
  fail "package lake build or quic-crypto-check failed (exit $build_status)"
fi

printf '%s\n' "$build_output" | grep -Eq '^ok   ' ||
  fail "quic-crypto-check output has no passing group line"
printf '%s\n' "$build_output" | grep -Eq '^all checks passed \(' ||
  fail "quic-crypto-check output has no 'all checks passed (' line"

echo "ok   PKG1: package files, toolchain, lakefile requires, manifest pin, OpenSSL link, and build/check boundary verified"
