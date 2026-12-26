#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$script_dir/../../.." && pwd)"
cd "$root"

pkg="packages/quic-driver"
manifest="$pkg/lake-manifest.json"
fixtures="$pkg/tests/fixtures"
fixture_bundle="$fixtures/leanin-v0.34.1.bundle"
tls_bundle="$fixtures/sc-tls-lean-v0.9.0.bundle"
previous_bundle="$fixtures/leanin-v0.30.0.bundle"
old_tls_bundle="$fixtures/sc-tls-lean-v0.8.0.bundle"
removed_bundle="$fixtures/leanin-v0.29.0.bundle"
superseded_bundle="$fixtures/leanin-v0.28.1.bundle"
old_bundle="$fixtures/leanin-v0.27.0.bundle"

fail() {
  printf 'FAIL PKG1: %s\n' "$*" >&2
  exit 1
}

probe_dir=""
workdir=""

cleanup() {
  if [[ -n "$probe_dir" ]]; then
    rm -rf "$probe_dir"
  fi
  if [[ -n "$workdir" ]]; then
    rm -rf "$workdir"
  fi
}
trap cleanup EXIT

for path in \
  "$pkg/lakefile.lean" \
  "$pkg/lean-toolchain" \
  "$pkg/lake-manifest.json" \
  "$pkg/QuicDriver.lean" \
  "$pkg/QuicDriver/Types.lean" \
  "$pkg/QuicDriver/Bridge.lean" \
  "$pkg/QuicDriver/Loop.lean" \
  "$pkg/QuicDriver/Carrier.lean" \
  "$pkg/check/QuicDriverCheck.lean" \
  "$pkg/check/QuicDriverCheckSupport.lean" \
  "$pkg/check/Main.lean" \
  "$pkg/check/QuicDriverCheck/Contracts.lean" \
  "$pkg/tests/driver-check.sh" \
  "$pkg/tests/driver-contract.md" \
  "$pkg/tests/contract-package.sh" \
  "$pkg/tests/contract-root-ffi-free.sh" \
  "$fixtures/sc-crypto-lean-v0.2.0.bundle" \
  "$tls_bundle" \
  "$fixture_bundle"; do
  [[ -f "$path" ]] || fail "$path is missing"
done
[[ -e "$fixture_bundle" ]] ||
  fail "control failed: bundle existence detector did not report $fixture_bundle"
[[ -e "$tls_bundle" ]] ||
  fail "control failed: bundle existence detector did not report $tls_bundle"
[[ ! -e "$removed_bundle" ]] ||
  fail "superseded fixture bundle $removed_bundle is still present"
[[ ! -e "$superseded_bundle" ]] ||
  fail "superseded fixture bundle $superseded_bundle is still present"
[[ ! -e "$old_bundle" ]] ||
  fail "older superseded fixture bundle $old_bundle is still present"
[[ ! -e "$previous_bundle" ]] ||
  fail "superseded fixture bundle $previous_bundle is still present"
[[ ! -e "$old_tls_bundle" ]] ||
  fail "superseded fixture bundle $old_tls_bundle is still present"

[[ -n "$(find "$pkg/check/QuicDriverCheck/Contracts" -maxdepth 1 -name '*.lean' -print -quit)" ]] ||
  fail "$pkg/check/QuicDriverCheck/Contracts has no Lean modules"

expected_toolchain="leanprover/lean4:v4.35.0"
cmp -s "$pkg/lean-toolchain" lean-toolchain ||
  fail "packages/quic-driver/lean-toolchain and root lean-toolchain are not byte-identical"
for toolchain_file in "$pkg/lean-toolchain" lean-toolchain; do
  [[ "$(cat "$toolchain_file")" == "$expected_toolchain" ]] ||
    fail "$toolchain_file is '$(cat "$toolchain_file")', expected '$expected_toolchain'"
done

grep -Eq '^[[:space:]]*fixedToolchain[[:space:]]*:=[[:space:]]*true[[:space:]]*$' \
  "$pkg/lakefile.lean" ||
  fail "packages/quic-driver/lakefile.lean does not set fixedToolchain := true"
grep -Eq '^[[:space:]]*precompileImports[[:space:]]*:=[[:space:]]*true[[:space:]]*$' \
  "$pkg/lakefile.lean" ||
  fail "packages/quic-driver/lakefile.lean does not set precompileImports := true"

for require_line in \
  'require quic from "../.."' \
  'require «quic-crypto» from "../quic-crypto"' \
  'require «leanin-quic» from "../leanin-quic"' \
  'require «quic-tls» from "../quic-tls"'; do
  grep -Fxq "$require_line" "$pkg/lakefile.lean" ||
    fail "packages/quic-driver/lakefile.lean does not contain the line $require_line"
done

grep -Eq '^[[:space:]]*lean_lib QuicDriver([[:space:]]|$)' "$pkg/lakefile.lean" ||
  fail "packages/quic-driver/lakefile.lean does not declare lean_lib QuicDriver"

probe_dir="$(mktemp -d)"
printf '%s\n' 'moreLinkObjs := #["-lssl", "-lcrypto", "-lopenssl"]' > "$probe_dir/lakefile.lean"
if ! grep -E 'moreLinkObjs' "$probe_dir/lakefile.lean" | grep -qi 'openssl'; then
  fail "control failed: moreLinkObjs/openssl pipeline did not flag the temporary probe"
fi
if grep -E 'moreLinkObjs' "$pkg/lakefile.lean" | grep -qi 'openssl'; then
  fail "packages/quic-driver/lakefile.lean names openssl in moreLinkObjs"
fi

exe_block="$(awk '
  /^lean_exe «quic-driver-check» where[[:space:]]*$/ { in_block = 1; found = 1; next }
  in_block && /^[^[:space:]]/ { in_block = 0 }
  in_block { print }
  END { if (!found) exit 1 }
' "$pkg/lakefile.lean")" || fail "packages/quic-driver/lakefile.lean has no lean_exe «quic-driver-check» block"

printf '%s\n' "$exe_block" |
  grep -Eq '^[[:space:]]*moreLinkArgs[[:space:]]*:=[[:space:]]*#\["-lssl", "-lcrypto", "-luv"\][[:space:]]*$' ||
  fail 'the lean_exe «quic-driver-check» block does not set moreLinkArgs := #["-lssl", "-lcrypto", "-luv"]'

[[ -s "$manifest" ]] || fail "packages/quic-driver/lake-manifest.json is empty"
command -v python3 >/dev/null 2>&1 ||
  fail "python3 is required to parse packages/quic-driver/lake-manifest.json"

python3 - "$manifest" <<'PY' || fail "lake-manifest.json does not record the required path packages and git pins"
import json
import sys

with open(sys.argv[1], encoding="utf-8") as handle:
    data = json.load(handle)

packages = data.get("packages")
if not isinstance(packages, list):
    raise SystemExit("manifest has no top-level packages array")

path_expected = {
    "quic": {"dir": "../..", "inherited": False, "copy": False},
    "«quic-crypto»": {"dir": "../quic-crypto", "inherited": False, "copy": False},
    "«leanin-quic»": {"dir": "../leanin-quic", "inherited": False, "copy": False},
    "«quic-tls»": {"dir": "../quic-tls", "inherited": False, "copy": False},
    "«leanin-core»": {
        "dir": ".lake/packages/leanin/leanin-core",
        "inherited": True,
        "copy": False,
        "configFile": "lakefile.lean",
    },
}
git_expected = {
    "«sc-crypto-ffi»": {
        "url": "https://github.com/scidonia/sc-crypto-lean.git",
        "subDir": "packages/sc-crypto-ffi",
        "inputRev": "v0.2.0",
        "rev": "8541e02454cc9202f4bc681607d2ef726efc6662",
    },
    "tls": {
        "url": "https://github.com/scidonia/sc-tls-lean.git",
        "subDir": None,
        "inputRev": "v0.9.0",
        "rev": "d6496a88f9a08288b9fb418a40144095175deb86",
    },
    "leanin": {
        "url": "https://github.com/scidonia/leanin.git",
        "subDir": None,
        "inputRev": "v0.34.1",
        "rev": "8fd028ee28d00368e40c2fcfad1c31258f4ef099",
    },
}

path_entries = [entry for entry in packages if isinstance(entry, dict) and entry.get("type") == "path"]
git_entries = [entry for entry in packages if isinstance(entry, dict) and entry.get("type") == "git"]
if len(path_entries) != len(path_expected):
    raise SystemExit(f"expected {len(path_expected)} path package entries, found {len(path_entries)}")
if len(git_entries) != len(git_expected):
    raise SystemExit(f"expected {len(git_expected)} git package entries, found {len(git_entries)}")
if len(path_entries) + len(git_entries) != len(packages):
    raise SystemExit("manifest contains an unexpected package entry type")

by_name = {}
for entry in path_entries:
    name = entry.get("name")
    if name in by_name:
        raise SystemExit(f"duplicate package entry for {name!r}")
    by_name[name] = entry

for name, expected in path_expected.items():
    entry = by_name.get(name)
    if entry is None:
        raise SystemExit(f"missing path package entry {name!r}")
    for key, value in expected.items():
        if entry.get(key) != value:
            raise SystemExit(f"{name} {key} expected {value!r}, observed {entry.get(key)!r}")
    if name == "«leanin-core»" and ".." in entry.get("dir", ""):
        raise SystemExit(
            f"«leanin-core» dir must not use a cross-package cache path, observed {entry.get('dir')!r}"
        )

git_by_name = {}
for entry in git_entries:
    name = entry.get("name")
    if name in git_by_name:
        raise SystemExit(f"duplicate git package entry for {name!r}")
    git_by_name[name] = entry

for name, expected in git_expected.items():
    entry = git_by_name.get(name)
    if entry is None:
        raise SystemExit(f"missing git package entry {name!r}")
    if entry.get("inherited") is not True:
        raise SystemExit(f"{name} inherited expected true, observed {entry.get('inherited')!r}")
    for key, value in expected.items():
        if entry.get(key) != value:
            raise SystemExit(
                f"{name} {key} expected {value!r}, observed {entry.get(key)!r}"
            )
PY

for bundle in \
  "$fixtures/sc-crypto-lean-v0.2.0.bundle" \
  "$tls_bundle" \
  "$fixture_bundle"; do
  [[ -s "$bundle" ]] || fail "fixture bundle $bundle is missing or empty"
done

workdir="$(mktemp -d)"
tree="$workdir/tree"
bare_crypto="$workdir/sc-crypto-lean.git"
bare_tls="$workdir/sc-tls-lean.git"
bare_leanin="$workdir/leanin.git"

prepare_bare() {
  local bare="$1"
  local bundle="$2"
  local tag="$3"
  local pinned="$4"
  git init --bare "$bare" >/dev/null 2>&1 ||
    fail "could not create temporary bare repository $bare"
  git -C "$bare" bundle verify "$bundle" >/dev/null 2>&1 ||
    fail "git bundle verify failed for $bundle"
  local heads
  heads="$(git -C "$bare" bundle list-heads "$bundle")" ||
    fail "git bundle list-heads failed for $bundle"
  printf '%s\n' "$heads" | grep -Eq " refs/tags/${tag}$" ||
    fail "bundle $bundle does not list refs/tags/${tag}"
  git -C "$bare" fetch "$bundle" "refs/tags/${tag}:refs/tags/${tag}" >/dev/null 2>&1 ||
    fail "could not fetch refs/tags/${tag} from $bundle into $bare"
  git -C "$bare" update-ref refs/heads/main "$pinned" ||
    fail "could not set refs/heads/main to $pinned in $bare"
  git -C "$bare" symbolic-ref HEAD refs/heads/main ||
    fail "could not point HEAD at refs/heads/main in $bare"
  local tag_commit
  tag_commit="$(git -C "$bare" rev-parse "refs/tags/${tag}^{commit}")" ||
    fail "could not peel refs/tags/${tag} in $bare"
  [[ "$tag_commit" == "$pinned" ]] ||
    fail "bundle $bundle tag ${tag} peels to $tag_commit, expected $pinned"
  local main_rev
  main_rev="$(git -C "$bare" rev-parse refs/heads/main)" ||
    fail "could not read refs/heads/main in $bare"
  [[ "$main_rev" == "$pinned" ]] ||
    fail "temporary bare repository $bare refs/heads/main is $main_rev, expected $pinned"
}

prepare_bare_tls() {
  local bare="$1"
  local bundle="$2"
  local tag="$3"
  local tag_object="$4"
  local pinned="$5"
  git init --bare "$bare" >/dev/null 2>&1 ||
    fail "could not create temporary bare repository $bare"
  git -C "$bare" bundle verify "$bundle" >/dev/null 2>&1 ||
    fail "git bundle verify failed for $bundle"
  local heads
  heads="$(git -C "$bare" bundle list-heads "$bundle")" ||
    fail "git bundle list-heads failed for $bundle"
  printf '%s\n' "$heads" | grep -Fxq "${tag_object} refs/tags/${tag}" ||
    fail "bundle $bundle does not list ${tag_object} refs/tags/${tag}"
  printf '%s\n' "$heads" | grep -Fxq "${pinned} refs/heads/main" ||
    fail "bundle $bundle does not list ${pinned} refs/heads/main"
  git -C "$bare" fetch "$bundle" "refs/tags/${tag}:refs/tags/${tag}" \
    "refs/heads/main:refs/heads/main" >/dev/null 2>&1 ||
    fail "could not fetch refs/tags/${tag} and refs/heads/main from $bundle into $bare"
  git -C "$bare" symbolic-ref HEAD refs/heads/main ||
    fail "could not point HEAD at refs/heads/main in $bare"
  local tag_type
  tag_type="$(git -C "$bare" cat-file -t "refs/tags/${tag}")" ||
    fail "could not read object type of refs/tags/${tag} in $bare"
  [[ "$tag_type" == "tag" ]] ||
    fail "bundle $bundle tag ${tag} object type is $tag_type, expected tag"
  local tag_object_rev
  tag_object_rev="$(git -C "$bare" rev-parse "refs/tags/${tag}")" ||
    fail "could not resolve refs/tags/${tag} in $bare"
  [[ "$tag_object_rev" == "$tag_object" ]] ||
    fail "bundle $bundle tag ${tag} resolves to $tag_object_rev, expected $tag_object"
  local tag_commit
  tag_commit="$(git -C "$bare" rev-parse "refs/tags/${tag}^{commit}")" ||
    fail "could not peel refs/tags/${tag} in $bare"
  [[ "$tag_commit" == "$pinned" ]] ||
    fail "bundle $bundle tag ${tag} peels to $tag_commit, expected $pinned"
  local main_rev
  main_rev="$(git -C "$bare" rev-parse refs/heads/main)" ||
    fail "could not read refs/heads/main in $bare"
  [[ "$main_rev" == "$pinned" ]] ||
    fail "temporary bare repository $bare refs/heads/main is $main_rev, expected $pinned"
}

prepare_bare "$bare_crypto" "$root/$fixtures/sc-crypto-lean-v0.2.0.bundle" "v0.2.0" \
  "8541e02454cc9202f4bc681607d2ef726efc6662"
prepare_bare_tls "$bare_tls" "$root/$tls_bundle" "v0.9.0" \
  "784ccd30a9c99d6d81b90dce89d148e4ee5d7503" \
  "d6496a88f9a08288b9fb418a40144095175deb86"
prepare_bare "$bare_leanin" "$root/$fixture_bundle" "v0.34.1" \
  "8fd028ee28d00368e40c2fcfad1c31258f4ef099"
git -C "$bare_leanin" bundle list-heads "$root/$fixture_bundle" |
  grep -Fxq "8fd028ee28d00368e40c2fcfad1c31258f4ef099 refs/tags/v0.34.1" ||
  fail "bundle $fixture_bundle does not bind 8fd028ee28d00368e40c2fcfad1c31258f4ef099 to refs/tags/v0.34.1"
leanin_tag_type="$(git -C "$bare_leanin" cat-file -t refs/tags/v0.34.1)" ||
  fail "could not read object type of refs/tags/v0.34.1 in $bare_leanin"
[[ "$leanin_tag_type" == "commit" ]] ||
  fail "bundle $fixture_bundle tag v0.34.1 object type is $leanin_tag_type, expected commit"
git -C "$bare_leanin" ls-tree -d --name-only "refs/tags/v0.34.1^{tree}" |
  grep -Fxq 'leanin-core' ||
  fail "bundle $fixture_bundle tree does not contain the leanin-core package directory"
git -C "$bare_leanin" cat-file -e "refs/tags/v0.34.1:leanin-core/lakefile.lean" 2>/dev/null ||
  fail "bundle $fixture_bundle tree does not contain leanin-core/lakefile.lean"

mkdir -p "$tree" || fail "could not create temporary worktree copy"
( cd "$root" && tar --exclude='.git' --exclude='.lake' -cf - . ) | tar -xf - -C "$tree" ||
  fail "could not copy the worktree into the temporary directory"
diff -qr --exclude=.git --exclude=.lake "$root" "$tree" >/dev/null 2>&1 ||
  fail "temporary worktree copy differs from the repository files"
cmp -s "$root/$fixtures/sc-crypto-lean-v0.2.0.bundle" \
  "$tree/$fixtures/sc-crypto-lean-v0.2.0.bundle" ||
  fail "temporary worktree copy does not contain an identical sc-crypto bundle"
cmp -s "$root/$tls_bundle" \
  "$tree/$tls_bundle" ||
  fail "temporary worktree copy does not contain an identical sc-tls bundle"
cmp -s "$root/$fixture_bundle" \
  "$tree/$fixture_bundle" ||
  fail "temporary worktree copy does not contain an identical leanin bundle"
[[ ! -e "$tree/$removed_bundle" ]] ||
  fail "temporary worktree copy still contains superseded bundle $removed_bundle"
[[ ! -e "$tree/$superseded_bundle" ]] ||
  fail "temporary worktree copy still contains superseded bundle $superseded_bundle"
[[ ! -e "$tree/$old_bundle" ]] ||
  fail "temporary worktree copy still contains older superseded bundle $old_bundle"
[[ ! -e "$tree/$previous_bundle" ]] ||
  fail "temporary worktree copy still contains superseded bundle $previous_bundle"
[[ ! -e "$tree/$old_tls_bundle" ]] ||
  fail "temporary worktree copy still contains superseded bundle $old_tls_bundle"
cmp -s "$root/$pkg/tests/contract-package.sh" "$tree/$pkg/tests/contract-package.sh" ||
  fail "temporary worktree copy does not contain an identical contract-package.sh"
probe_git="$workdir/find-probe-git"
probe_lake="$workdir/find-probe-lake"
mkdir -p "$probe_git/.git" "$probe_lake/.lake"
[[ -n "$(find "$probe_git" \( -name .git -o -name .lake \) -print -quit)" ]] ||
  fail "control failed: find expression did not report .git in a temporary probe directory"
[[ -n "$(find "$probe_lake" \( -name .git -o -name .lake \) -print -quit)" ]] ||
  fail "control failed: find expression did not report .lake in a temporary probe directory"
[[ -z "$(find "$tree" \( -name .git -o -name .lake \) -print -quit)" ]] ||
  fail "temporary worktree copy contains a .git or .lake path"

rewrite_git_env=(
  env
  GIT_CONFIG_COUNT=3
  GIT_CONFIG_KEY_0="url.file://$bare_crypto.insteadOf"
  GIT_CONFIG_VALUE_0="https://github.com/scidonia/sc-crypto-lean.git"
  GIT_CONFIG_KEY_1="url.file://$bare_tls.insteadOf"
  GIT_CONFIG_VALUE_1="https://github.com/scidonia/sc-tls-lean.git"
  GIT_CONFIG_KEY_2="url.file://$bare_leanin.insteadOf"
  GIT_CONFIG_VALUE_2="https://github.com/scidonia/leanin.git"
  GIT_CONFIG_GLOBAL=/dev/null
  GIT_CONFIG_NOSYSTEM=1
  GIT_ALLOW_PROTOCOL=file
  GIT_TERMINAL_PROMPT=0
)

control_urls=(
  "https://github.com/scidonia/sc-crypto-lean.git"
  "https://github.com/scidonia/sc-tls-lean.git"
  "https://github.com/scidonia/leanin.git"
)
control_revs=(
  "8541e02454cc9202f4bc681607d2ef726efc6662"
  "d6496a88f9a08288b9fb418a40144095175deb86"
  "8fd028ee28d00368e40c2fcfad1c31258f4ef099"
)
for index in 0 1 2; do
  url="${control_urls[$index]}"
  rev="${control_revs[$index]}"
  set +e
  positive_output="$("${rewrite_git_env[@]}" git ls-remote "$url" refs/heads/main 2>&1)"
  positive_status=$?
  set -e
  if [[ "$positive_status" -ne 0 ]]; then
    printf '%s\n' "$positive_output" >&2
    fail "file:// rewrite control failed to resolve $url (exit $positive_status)"
  fi
  printf '%s\n' "$positive_output" |
    grep -Eq "^${rev}[[:space:]]+refs/heads/main$" ||
    fail "file:// rewrite control did not resolve $url refs/heads/main to $rev"
done

set +e
negative_output="$(env GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_ALLOW_PROTOCOL=file GIT_TERMINAL_PROMPT=0 git ls-remote https://example.invalid/quic-driver.git refs/heads/main 2>&1)"
negative_status=$?
set -e
if [[ "$negative_status" -eq 0 ]]; then
  printf '%s\n' "$negative_output" >&2
  fail "GIT_ALLOW_PROTOCOL=file did not refuse an https git ls-remote without the rewrite"
fi

build_cmd='cd packages/quic-driver && lake build && lake exe quic-driver-check'
if printf '%s\n' "$build_cmd" |
  grep -Eq '(^|[^[:alnum:]_])lake[[:space:]]+update([^[:alnum:]_]|$)'; then
  fail "offline driver build command must not invoke lake update"
fi
set +e
build_output="$(cd "$tree" && "${rewrite_git_env[@]}" nix develop --offline "path:$tree" -c bash -c "$build_cmd" 2>&1)"
build_status=$?
set -e
if [[ "$build_status" -ne 0 ]]; then
  printf '%s\n' "$build_output" >&2
  fail "package lake build or quic-driver-check failed in the fresh copy (exit $build_status)"
fi

printf '%s\n' "$build_output" | grep -E '^ok   ' >/dev/null ||
  fail "quic-driver-check output has no passing group line"
printf '%s\n' "$build_output" | grep -E '^all checks passed \(' >/dev/null ||
  fail "quic-driver-check output has no 'all checks passed (' line"

for dep_spec in \
  "sc-crypto-ffi:8541e02454cc9202f4bc681607d2ef726efc6662" \
  "leanin:8fd028ee28d00368e40c2fcfad1c31258f4ef099" \
  "tls:d6496a88f9a08288b9fb418a40144095175deb86"; do
  dep_name="${dep_spec%%:*}"
  dep_pin="${dep_spec#*:}"
  dep_dir="$tree/packages/quic-driver/.lake/packages/$dep_name"
  [[ -d "$dep_dir" ]] ||
    fail "fresh temporary copy did not materialize $dep_name under packages/quic-driver/.lake/packages"
  dep_rev="$(git -C "$dep_dir" rev-parse HEAD)" ||
    fail "could not read HEAD of the $dep_name checkout in the fresh temporary copy"
  [[ "$dep_rev" == "$dep_pin" ]] ||
    fail "fresh temporary copy materialized $dep_name at $dep_rev, expected $dep_pin"
done

materialized_core="$tree/packages/quic-driver/.lake/packages/leanin/leanin-core"
[[ -f "$materialized_core/lakefile.lean" && -f "$materialized_core/LeanInCore.lean" ]] ||
  fail "fresh temporary copy did not materialize leanin-core at packages/quic-driver/.lake/packages/leanin/leanin-core"
cmp -s "$root/$manifest" "$tree/$manifest" ||
  fail "fresh offline build modified packages/quic-driver/lake-manifest.json"
cmp -s "$root/packages/leanin-quic/lake-manifest.json" \
  "$tree/packages/leanin-quic/lake-manifest.json" ||
  fail "fresh offline build modified packages/leanin-quic/lake-manifest.json"
cmp -s "$root/packages/quic-interop/lake-manifest.json" \
  "$tree/packages/quic-interop/lake-manifest.json" ||
  fail "fresh offline build modified packages/quic-interop/lake-manifest.json"

echo "ok   PKG1: package files, toolchain, lakefile requires, manifest pins, OpenSSL link, offline bundle provisioning, and build/check boundary verified"
