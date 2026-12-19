#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$script_dir/../../.." && pwd)"
cd "$root"

pkg="packages/quic-crypto"
manifest="$pkg/lake-manifest.json"
bundle_rel="packages/quic-crypto/tests/fixtures/sc-crypto-lean-v0.2.0.bundle"
abs_bundle="$root/$bundle_rel"
script_rel="packages/quic-crypto/tests/contract-package.sh"
pinned_rev="8541e02454cc9202f4bc681607d2ef726efc6662"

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

[[ -s "$abs_bundle" ]] || fail "fixture bundle $bundle_rel is missing or empty"

workdir="$(mktemp -d)"
trap 'rm -rf "$workdir"' EXIT
tree="$workdir/tree"
bare="$workdir/sc-crypto-lean.git"

git init --bare "$bare" >/dev/null 2>&1 ||
  fail "could not create temporary bare repository for the dependency bundle"
git -C "$bare" bundle verify "$abs_bundle" >/dev/null 2>&1 ||
  fail "git bundle verify failed for $bundle_rel"
git -C "$bare" fetch "$abs_bundle" refs/tags/v0.2.0:refs/tags/v0.2.0 >/dev/null 2>&1 ||
  fail "could not fetch refs/tags/v0.2.0 from $bundle_rel into the temporary bare repository"
git -C "$bare" update-ref refs/heads/main "$pinned_rev" ||
  fail "could not set refs/heads/main to $pinned_rev in the temporary bare repository"
git -C "$bare" symbolic-ref HEAD refs/heads/main ||
  fail "could not point HEAD at refs/heads/main in the temporary bare repository"
tag_commit="$(git -C "$bare" rev-parse 'refs/tags/v0.2.0^{commit}')" ||
  fail "could not peel refs/tags/v0.2.0 in the temporary bare repository"
[[ "$tag_commit" == "$pinned_rev" ]] ||
  fail "bundle tag v0.2.0 peels to $tag_commit, expected $pinned_rev"

mkdir -p "$tree" || fail "could not create temporary worktree copy"
( cd "$root" && tar --exclude='.git' --exclude='.lake' -cf - . ) | tar -xf - -C "$tree" ||
  fail "could not copy the worktree into the temporary directory"
diff -qr --exclude=.git --exclude=.lake "$root" "$tree" >/dev/null 2>&1 ||
  fail "temporary worktree copy differs from the repository files"
cmp -s "$abs_bundle" "$tree/$bundle_rel" ||
  fail "temporary worktree copy does not contain an identical fixture bundle"
cmp -s "$root/$script_rel" "$tree/$script_rel" ||
  fail "temporary worktree copy does not contain an identical contract-package.sh"
[[ -z "$(find "$tree" \( -name .git -o -name .lake \) -print -quit)" ]] ||
  fail "temporary worktree copy contains a .git or .lake path"

rewrite_git_env=(
  env
  GIT_CONFIG_COUNT=1
  GIT_CONFIG_KEY_0="url.file://$bare.insteadOf"
  GIT_CONFIG_VALUE_0="https://github.com/scidonia/sc-crypto-lean.git"
  GIT_CONFIG_GLOBAL=/dev/null
  GIT_CONFIG_NOSYSTEM=1
  GIT_ALLOW_PROTOCOL=file
  GIT_TERMINAL_PROMPT=0
)

set +e
positive_output="$("${rewrite_git_env[@]}" git ls-remote https://github.com/scidonia/sc-crypto-lean.git refs/heads/main 2>&1)"
positive_status=$?
set -e
if [[ "$positive_status" -ne 0 ]]; then
  printf '%s\n' "$positive_output" >&2
  fail "file:// rewrite control failed to resolve https://github.com/scidonia/sc-crypto-lean.git (exit $positive_status)"
fi
printf '%s\n' "$positive_output" |
  grep -Eq "^${pinned_rev}[[:space:]]+refs/heads/main$" ||
  fail "file:// rewrite control did not resolve refs/heads/main to $pinned_rev"

set +e
negative_output="$(env GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_ALLOW_PROTOCOL=file GIT_TERMINAL_PROMPT=0 git ls-remote https://example.invalid/sc-crypto-lean.git refs/heads/main 2>&1)"
negative_status=$?
set -e
if [[ "$negative_status" -eq 0 ]]; then
  printf '%s\n' "$negative_output" >&2
  fail "GIT_ALLOW_PROTOCOL=file did not refuse an https git ls-remote without the rewrite"
fi

set +e
build_output="$(cd "$tree" && "${rewrite_git_env[@]}" nix develop --offline "path:$tree" -c bash -c 'cd packages/quic-crypto && lake build && lake exe quic-crypto-check' 2>&1)"
build_status=$?
set -e
if [[ "$build_status" -ne 0 ]]; then
  printf '%s\n' "$build_output" >&2
  fail "package lake build or quic-crypto-check failed in the fresh copy (exit $build_status)"
fi

printf '%s\n' "$build_output" | grep -Eq '^ok   ' ||
  fail "quic-crypto-check output has no passing group line"
printf '%s\n' "$build_output" | grep -Eq '^all checks passed \(' ||
  fail "quic-crypto-check output has no 'all checks passed (' line"

dep_dir="$tree/packages/quic-crypto/.lake/packages/sc-crypto-ffi"
[[ -d "$dep_dir" ]] ||
  fail "fresh temporary copy did not materialize sc-crypto-ffi under packages/quic-crypto/.lake/packages"
dep_rev="$(git -C "$dep_dir" rev-parse HEAD)" ||
  fail "could not read HEAD of the sc-crypto-ffi checkout in the fresh temporary copy"
[[ "$dep_rev" == "$pinned_rev" ]] ||
  fail "fresh temporary copy materialized sc-crypto-ffi at $dep_rev, expected $pinned_rev"

echo "ok   PKG1: package files, toolchain, lakefile requires, manifest pin, OpenSSL link, offline bundle provisioning, and build/check boundary verified"
