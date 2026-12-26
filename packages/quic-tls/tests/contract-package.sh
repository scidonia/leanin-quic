#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$script_dir/../../.." && pwd)"
cd "$root"

pkg="packages/quic-tls"
manifest="$pkg/lake-manifest.json"
bundle_rel="packages/quic-tls/tests/fixtures/sc-tls-lean-v0.9.0.bundle"
abs_bundle="$root/$bundle_rel"
old_bundle_rel="packages/quic-tls/tests/fixtures/sc-tls-lean-v0.8.0.bundle"
abs_old_bundle="$root/$old_bundle_rel"
script_rel="packages/quic-tls/tests/contract-package.sh"
pinned_rev="d6496a88f9a08288b9fb418a40144095175deb86"
tag_object="784ccd30a9c99d6d81b90dce89d148e4ee5d7503"

fail() {
  printf 'FAIL PKG1: %s\n' "$*" >&2
  exit 1
}

for path in \
  "$pkg/lakefile.lean" \
  "$pkg/lean-toolchain" \
  "$pkg/lake-manifest.json" \
  "$pkg/QuicTls.lean" \
  "$pkg/QuicTls/Config.lean"; do
  [[ -f "$path" ]] || fail "$path is missing"
done

expected_toolchain="leanprover/lean4:v4.35.0"
cmp -s "$pkg/lean-toolchain" lean-toolchain ||
  fail "packages/quic-tls/lean-toolchain and root lean-toolchain are not byte-identical"
for toolchain_file in "$pkg/lean-toolchain" lean-toolchain; do
  [[ "$(cat "$toolchain_file")" == "$expected_toolchain" ]] ||
    fail "$toolchain_file is '$(cat "$toolchain_file")', expected '$expected_toolchain'"
done

grep -Eq '^[[:space:]]*fixedToolchain[[:space:]]*:=[[:space:]]*true[[:space:]]*$' \
  "$pkg/lakefile.lean" ||
  fail "packages/quic-tls/lakefile.lean does not set fixedToolchain := true"

grep -Fxq 'require quic from "../.."' "$pkg/lakefile.lean" ||
  fail 'packages/quic-tls/lakefile.lean does not contain the line require quic from "../.."'

grep -Fxq 'require «tls» from git "https://github.com/scidonia/sc-tls-lean.git" @ "v0.9.0"' \
  "$pkg/lakefile.lean" ||
  fail 'packages/quic-tls/lakefile.lean does not contain the exact «tls» v0.9.0 git require'

if grep -E 'moreLinkObjs' "$pkg/lakefile.lean" | grep -qi 'openssl'; then
  fail "packages/quic-tls/lakefile.lean names openssl in moreLinkObjs"
fi

exe_block="$(awk '
  /^lean_exe «quic-tls-check» where[[:space:]]*$/ { in_block = 1; found = 1; next }
  in_block && /^[^[:space:]]/ { in_block = 0 }
  in_block { print }
  END { if (!found) exit 1 }
' "$pkg/lakefile.lean")" || fail "packages/quic-tls/lakefile.lean has no lean_exe «quic-tls-check» block"

printf '%s\n' "$exe_block" |
  grep -Eq '^[[:space:]]*moreLinkArgs[[:space:]]*:=[[:space:]]*#\["-lssl", "-lcrypto"\][[:space:]]*$' ||
  fail 'the lean_exe «quic-tls-check» block does not set moreLinkArgs := #["-lssl", "-lcrypto"]'

[[ -s "$manifest" ]] || fail "packages/quic-tls/lake-manifest.json is empty"
command -v python3 >/dev/null 2>&1 ||
  fail "python3 is required to parse packages/quic-tls/lake-manifest.json"

python3 - "$manifest" <<'PY' || fail "lake-manifest.json does not record the required «tls» git pin and quic path package"
import json
import sys

with open(sys.argv[1], encoding="utf-8") as handle:
    data = json.load(handle)

packages = data.get("packages")
if not isinstance(packages, list):
    raise SystemExit("manifest has no top-level packages array")

matches = [
    entry for entry in packages
    if isinstance(entry, dict) and entry.get("name") == "tls"
]
if len(matches) != 1:
    raise SystemExit(
        f"expected exactly one tls package object, found {len(matches)}"
    )

entry = matches[0]
expected = {
    "type": "git",
    "url": "https://github.com/scidonia/sc-tls-lean.git",
    "inputRev": "v0.9.0",
    "rev": "d6496a88f9a08288b9fb418a40144095175deb86",
}
for key, value in expected.items():
    if entry.get(key) != value:
        raise SystemExit(
            f"tls {key} expected {value!r}, observed {entry.get(key)!r}"
        )

quic_matches = [
    entry for entry in packages
    if isinstance(entry, dict) and entry.get("name") == "quic"
]
if len(quic_matches) != 1:
    raise SystemExit(
        f"expected exactly one quic package object, found {len(quic_matches)}"
    )
quic_entry = quic_matches[0]
if quic_entry.get("type") != "path" or quic_entry.get("dir") != "../..":
    raise SystemExit(
        "quic package expected type 'path' with dir '../..', "
        f"observed type {quic_entry.get('type')!r}, dir {quic_entry.get('dir')!r}"
    )
PY

[[ -s "$abs_bundle" ]] || fail "fixture bundle $bundle_rel is missing or empty"
[[ -e "$abs_bundle" ]] ||
  fail "control failed: bundle existence detector did not report $bundle_rel"
[[ ! -e "$abs_old_bundle" ]] ||
  fail "superseded fixture bundle $old_bundle_rel is still present"

workdir="$(mktemp -d)"
trap 'rm -rf "$workdir"' EXIT
tree="$workdir/tree"
bare="$workdir/sc-tls-lean.git"

git init --bare "$bare" >/dev/null 2>&1 ||
  fail "could not create temporary bare repository for the dependency bundle"
git -C "$bare" bundle verify "$abs_bundle" >/dev/null 2>&1 ||
  fail "git bundle verify failed for $bundle_rel"
bundle_heads="$(git -C "$bare" bundle list-heads "$abs_bundle")" ||
  fail "git bundle list-heads failed for $bundle_rel"
printf '%s\n' "$bundle_heads" |
  grep -Fxq "$tag_object refs/tags/v0.9.0" ||
  fail "bundle does not list annotated tag object $tag_object at refs/tags/v0.9.0"
printf '%s\n' "$bundle_heads" |
  grep -Fxq "$pinned_rev refs/heads/main" ||
  fail "bundle does not list refs/heads/main at $pinned_rev"
git -C "$bare" fetch "$abs_bundle" \
  refs/tags/v0.9.0:refs/tags/v0.9.0 \
  refs/heads/main:refs/heads/main >/dev/null 2>&1 ||
  fail "could not fetch refs/tags/v0.9.0 and refs/heads/main from $bundle_rel into the temporary bare repository"
git -C "$bare" symbolic-ref HEAD refs/heads/main ||
  fail "could not point HEAD at refs/heads/main in the temporary bare repository"
observed_tag_object="$(git -C "$bare" rev-parse refs/tags/v0.9.0)" ||
  fail "could not read refs/tags/v0.9.0 in the temporary bare repository"
[[ "$observed_tag_object" == "$tag_object" ]] ||
  fail "bundle tag v0.9.0 object is $observed_tag_object, expected $tag_object"
tag_commit="$(git -C "$bare" rev-parse 'refs/tags/v0.9.0^{commit}')" ||
  fail "could not peel refs/tags/v0.9.0 in the temporary bare repository"
[[ "$tag_commit" == "$pinned_rev" ]] ||
  fail "bundle tag v0.9.0 peels to $tag_commit, expected $pinned_rev"
main_rev="$(git -C "$bare" rev-parse refs/heads/main)" ||
  fail "could not read refs/heads/main in the temporary bare repository"
[[ "$main_rev" == "$pinned_rev" ]] ||
  fail "temporary bare repository refs/heads/main is $main_rev, expected $pinned_rev"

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
  GIT_CONFIG_VALUE_0="https://github.com/scidonia/sc-tls-lean.git"
  GIT_CONFIG_GLOBAL=/dev/null
  GIT_CONFIG_NOSYSTEM=1
  GIT_ALLOW_PROTOCOL=file
  GIT_TERMINAL_PROMPT=0
)

set +e
positive_output="$("${rewrite_git_env[@]}" git ls-remote https://github.com/scidonia/sc-tls-lean.git refs/heads/main 2>&1)"
positive_status=$?
set -e
if [[ "$positive_status" -ne 0 ]]; then
  printf '%s\n' "$positive_output" >&2
  fail "file:// rewrite control failed to resolve https://github.com/scidonia/sc-tls-lean.git (exit $positive_status)"
fi
printf '%s\n' "$positive_output" |
  grep -Eq "^${pinned_rev}[[:space:]]+refs/heads/main$" ||
  fail "file:// rewrite control did not resolve refs/heads/main to $pinned_rev"

set +e
negative_output="$(env GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_ALLOW_PROTOCOL=file GIT_TERMINAL_PROMPT=0 git ls-remote https://example.invalid/sc-tls-lean.git refs/heads/main 2>&1)"
negative_status=$?
set -e
if [[ "$negative_status" -eq 0 ]]; then
  printf '%s\n' "$negative_output" >&2
  fail "GIT_ALLOW_PROTOCOL=file did not refuse an https git ls-remote without the rewrite"
fi

set +e
build_output="$(cd "$tree" && "${rewrite_git_env[@]}" nix develop --offline "path:$tree" -c bash -c 'cd packages/quic-tls && lake build && lake exe quic-tls-check' 2>&1)"
build_status=$?
set -e
if [[ "$build_status" -ne 0 ]]; then
  printf '%s\n' "$build_output" >&2
  fail "package lake build or quic-tls-check failed in the fresh copy (exit $build_status)"
fi

printf '%s\n' "$build_output" | grep -Eq '^ok   ' ||
  fail "quic-tls-check output has no passing group line"
printf '%s\n' "$build_output" | grep -Eq '^all checks passed \(' ||
  fail "quic-tls-check output has no 'all checks passed (' line"

dep_dir="$tree/packages/quic-tls/.lake/packages/tls"
[[ -d "$dep_dir" ]] ||
  fail "fresh temporary copy did not materialize tls under packages/quic-tls/.lake/packages"
dep_rev="$(git -C "$dep_dir" rev-parse HEAD)" ||
  fail "could not read HEAD of the tls checkout in the fresh temporary copy"
[[ "$dep_rev" == "$pinned_rev" ]] ||
  fail "fresh temporary copy materialized tls at $dep_rev, expected $pinned_rev"

echo "ok   PKG1: package files, toolchain, lakefile requires, manifest pin, OpenSSL link, offline bundle provisioning, and build/check boundary verified"
