#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$script_dir/../../.." && pwd)"
cd "$root"

pkg="packages/leanin-quic"
manifest="$pkg/lake-manifest.json"
fixture_bundle="packages/quic-driver/tests/fixtures/leanin-v0.34.1.bundle"
removed_bundle="packages/quic-driver/tests/fixtures/leanin-v0.29.0.bundle"
old_bundle="packages/quic-driver/tests/fixtures/leanin-v0.28.1.bundle"
older_bundle="packages/quic-driver/tests/fixtures/leanin-v0.27.0.bundle"
superseded_bundle="packages/quic-driver/tests/fixtures/leanin-v0.30.0.bundle"
pinned_rev="8fd028ee28d00368e40c2fcfad1c31258f4ef099"
workdir=""

cleanup() {
  if [[ -n "$workdir" ]]; then
    rm -rf "$workdir"
  fi
}
trap cleanup EXIT

fail() {
  printf 'FAIL RN1: %s\n' "$*" >&2
  exit 1
}

[[ -d "$pkg" ]] || fail "packages/leanin-quic is missing"

shopt -s nullglob
leanin_pkgs=(packages/*leanin*)
shopt -u nullglob
[[ "${#leanin_pkgs[@]}" -eq 1 && "${leanin_pkgs[0]}" == "$pkg" ]] ||
  fail "packages/*leanin* must expand to exactly packages/leanin-quic, observed: ${leanin_pkgs[*]:-<none>}"

for path in \
  "$pkg/lakefile.lean" \
  "$pkg/lake-manifest.json" \
  "$pkg/lean-toolchain" \
  "$pkg/LeaninQuic.lean" \
  "$pkg/LeaninQuic/Types.lean" \
  "$pkg/LeaninQuic/Endpoint.lean" \
  "$pkg/LeaninQuic/Driver.lean" \
  "$pkg/LeaninQuic/Demux.lean" \
  "$pkg/LeaninQuic/Loop.lean" \
  "$pkg/LeaninQuic/Carrier.lean" \
  "$pkg/tests/LeaninQuicCheckSupport.lean" \
  "$pkg/tests/LeaninQuicCheck.lean" \
  "$pkg/tests/LeaninQuicCheck/Contracts/PackageBoundary.lean"; do
  [[ -f "$path" ]] || fail "$path is missing"
done

expected_toolchain="leanprover/lean4:v4.35.0"
cmp -s "$pkg/lean-toolchain" lean-toolchain ||
  fail "packages/leanin-quic/lean-toolchain and root lean-toolchain are not byte-identical"
for toolchain_file in "$pkg/lean-toolchain" lean-toolchain; do
  [[ "$(cat "$toolchain_file")" == "$expected_toolchain" ]] ||
    fail "$toolchain_file is '$(cat "$toolchain_file")', expected '$expected_toolchain'"
done

has_trimmed_line() {
  local file="$1"
  local expected="$2"
  sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' "$file" | grep -Fxq -- "$expected"
}

has_trimmed_line "$pkg/lakefile.lean" 'package «leanin-quic» where' ||
  fail "packages/leanin-quic/lakefile.lean does not declare package «leanin-quic» where"
has_trimmed_line "$pkg/lakefile.lean" 'fixedToolchain := true' ||
  fail "packages/leanin-quic/lakefile.lean does not set fixedToolchain := true"
has_trimmed_line "$pkg/lakefile.lean" 'precompileImports := true' ||
  fail "packages/leanin-quic/lakefile.lean does not set precompileImports := true"
has_trimmed_line "$pkg/lakefile.lean" 'require quic from "../.."' ||
  fail "packages/leanin-quic/lakefile.lean does not contain require quic from \"../..\""
has_trimmed_line "$pkg/lakefile.lean" 'require leanin from git "https://github.com/scidonia/leanin.git" @ "v0.34.1"' ||
  fail "packages/leanin-quic/lakefile.lean does not pin leanin v0.34.1"
if grep -Eq '^[[:space:]]*require[[:space:]]+«leanin-core»|^[[:space:]]*require[[:space:]]+leanin-core([[:space:]]|$)' "$pkg/lakefile.lean"; then
  fail "packages/leanin-quic/lakefile.lean must not add an explicit require «leanin-core»"
fi
grep -Eq '^[[:space:]]*lean_lib LeaninQuic([[:space:]]|$)' "$pkg/lakefile.lean" ||
  fail "packages/leanin-quic/lakefile.lean does not declare lean_lib LeaninQuic"
grep -Eq '^[[:space:]]*lean_lib LeaninQuicCheckSupport([[:space:]]|$)' "$pkg/lakefile.lean" ||
  fail "packages/leanin-quic/lakefile.lean does not declare lean_lib LeaninQuicCheckSupport"

exe_block="$(awk '
  /^lean_exe «leanin-quic-check» where[[:space:]]*$/ { in_block = 1; found = 1; next }
  in_block && /^[^[:space:]]/ { in_block = 0 }
  in_block { print }
  END { if (!found) exit 1 }
' "$pkg/lakefile.lean")" || fail "packages/leanin-quic/lakefile.lean has no lean_exe «leanin-quic-check» block"
for field in \
  'root := `LeaninQuicCheck' \
  'srcDir := "tests"' \
  'extraDepTargets := #[`LeaninQuicCheckSupport]' \
  'moreLinkArgs := #["-luv"]'; do
  printf '%s\n' "$exe_block" |
    sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' |
    grep -Fxq -- "$field" ||
    fail "lean_exe «leanin-quic-check» block does not set $field"
done

[[ -s "$manifest" ]] || fail "packages/leanin-quic/lake-manifest.json is empty"
command -v python3 >/dev/null 2>&1 ||
  fail "python3 is required to parse packages/leanin-quic/lake-manifest.json"
python3 - "$manifest" "$pinned_rev" <<'PY' || fail "lake-manifest.json does not record the required package identity and pins"
import json
import sys

with open(sys.argv[1], encoding="utf-8") as handle:
    data = json.load(handle)
pinned_rev = sys.argv[2]

if data.get("name") != "«leanin-quic»":
    raise SystemExit(f"top-level name expected '«leanin-quic»', observed {data.get('name')!r}")
if data.get("fixedToolchain") is not True:
    raise SystemExit(f"top-level fixedToolchain expected true, observed {data.get('fixedToolchain')!r}")

packages = data.get("packages")
if not isinstance(packages, list):
    raise SystemExit("manifest has no top-level packages array")
if len(packages) != 3:
    raise SystemExit(f"expected exactly 3 package entries, found {len(packages)}")

path_entries = [entry for entry in packages if isinstance(entry, dict) and entry.get("type") == "path"]
git_entries = [entry for entry in packages if isinstance(entry, dict) and entry.get("type") == "git"]
if len(path_entries) != 2 or len(git_entries) != 1:
    raise SystemExit(
        f"expected two path and one git package entry, found {len(path_entries)} path and {len(git_entries)} git"
    )
if len(path_entries) + len(git_entries) != len(packages):
    raise SystemExit("manifest contains an unexpected package entry type")

path_by_name = {}
for entry in path_entries:
    name = entry.get("name")
    if name in path_by_name:
        raise SystemExit(f"duplicate path package entry for {name!r}")
    path_by_name[name] = entry
if set(path_by_name) != {"quic", "«leanin-core»"}:
    raise SystemExit(f"unexpected path package entries: {sorted(path_by_name)!r}")

quic_entry = path_by_name["quic"]
if quic_entry.get("dir") != "../..":
    raise SystemExit(f"quic dir expected '../..', observed {quic_entry.get('dir')!r}")
if quic_entry.get("inherited") is not False:
    raise SystemExit(f"quic inherited expected false, observed {quic_entry.get('inherited')!r}")
if quic_entry.get("copy") is not False:
    raise SystemExit(f"quic copy expected false, observed {quic_entry.get('copy')!r}")

core_entry = path_by_name["«leanin-core»"]
if core_entry.get("inherited") is not True:
    raise SystemExit(
        f"«leanin-core» inherited expected true, observed {core_entry.get('inherited')!r}"
    )
if core_entry.get("copy") is not False:
    raise SystemExit(f"«leanin-core» copy expected false, observed {core_entry.get('copy')!r}")
if core_entry.get("configFile") != "lakefile.lean":
    raise SystemExit(
        f"«leanin-core» configFile expected 'lakefile.lean', observed {core_entry.get('configFile')!r}"
    )
if core_entry.get("dir") != ".lake/packages/leanin/leanin-core":
    raise SystemExit(
        "«leanin-core» dir expected '.lake/packages/leanin/leanin-core', "
        f"observed {core_entry.get('dir')!r}"
    )
if ".." in core_entry.get("dir", ""):
    raise SystemExit(
        f"«leanin-core» dir must not use a cross-package cache path, observed {core_entry.get('dir')!r}"
    )

git_entry = git_entries[0]
if git_entry.get("name") != "leanin":
    raise SystemExit(f"git entry name expected 'leanin', observed {git_entry.get('name')!r}")
expected_git = {
    "url": "https://github.com/scidonia/leanin.git",
    "subDir": None,
    "inputRev": "v0.34.1",
    "rev": pinned_rev,
    "inherited": False,
}
for key, value in expected_git.items():
    if git_entry.get(key) != value:
        raise SystemExit(f"leanin {key} expected {value!r}, observed {git_entry.get(key)!r}")
PY

[[ -s "$fixture_bundle" ]] || fail "fixture bundle $fixture_bundle is missing or empty"
[[ -e "$fixture_bundle" ]] ||
  fail "control failed: bundle existence detector did not report $fixture_bundle"
[[ ! -e "$removed_bundle" ]] ||
  fail "superseded fixture bundle $removed_bundle is still present"
[[ ! -e "$old_bundle" ]] ||
  fail "superseded fixture bundle $old_bundle is still present"
[[ ! -e "$older_bundle" ]] ||
  fail "older superseded fixture bundle $older_bundle is still present"
[[ ! -e "$superseded_bundle" ]] ||
  fail "superseded fixture bundle $superseded_bundle is still present"
command -v git >/dev/null 2>&1 || fail "git is required to prepare the offline leanin fixture repository"

workdir="$(mktemp -d)"
bare_leanin="$workdir/leanin.git"
git init --bare "$bare_leanin" >/dev/null 2>&1 ||
  fail "could not create temporary bare repository $bare_leanin"
git -C "$bare_leanin" bundle verify "$root/$fixture_bundle" >/dev/null 2>&1 ||
  fail "git bundle verify failed for $fixture_bundle"
heads="$(git -C "$bare_leanin" bundle list-heads "$root/$fixture_bundle")" ||
  fail "git bundle list-heads failed for $fixture_bundle"
printf '%s\n' "$heads" | grep -Eq ' refs/tags/v0\.34\.1$' ||
  fail "bundle $fixture_bundle does not list refs/tags/v0.34.1"
git -C "$bare_leanin" fetch "$root/$fixture_bundle" "refs/tags/v0.34.1:refs/tags/v0.34.1" >/dev/null 2>&1 ||
  fail "could not fetch refs/tags/v0.34.1 from $fixture_bundle into $bare_leanin"
git -C "$bare_leanin" update-ref refs/heads/main "$pinned_rev" ||
  fail "could not set refs/heads/main to $pinned_rev in $bare_leanin"
git -C "$bare_leanin" symbolic-ref HEAD refs/heads/main ||
  fail "could not point HEAD at refs/heads/main in $bare_leanin"
tag_commit="$(git -C "$bare_leanin" rev-parse "refs/tags/v0.34.1^{commit}")" ||
  fail "could not peel refs/tags/v0.34.1 in $bare_leanin"
[[ "$tag_commit" == "$pinned_rev" ]] ||
  fail "bundle $fixture_bundle tag v0.34.1 peels to $tag_commit, expected $pinned_rev"
git -C "$bare_leanin" ls-tree -d --name-only "refs/tags/v0.34.1^{tree}" |
  grep -Fxq 'leanin-core' ||
  fail "bundle $fixture_bundle tree does not contain the leanin-core package directory"
git -C "$bare_leanin" cat-file -e "refs/tags/v0.34.1:leanin-core/lakefile.lean" 2>/dev/null ||
  fail "bundle $fixture_bundle tree does not contain leanin-core/lakefile.lean"

build_env=(
  env
  GIT_CONFIG_COUNT=1
  GIT_CONFIG_KEY_0="url.file://$bare_leanin.insteadOf"
  GIT_CONFIG_VALUE_0="https://github.com/scidonia/leanin.git"
  GIT_CONFIG_GLOBAL=/dev/null
  GIT_CONFIG_NOSYSTEM=1
  GIT_ALLOW_PROTOCOL=file
  GIT_TERMINAL_PROMPT=0
)

build_cmd='cd packages/leanin-quic && lake build && lake exe leanin-quic-check'
if printf '%s\n' "$build_cmd" |
  grep -Eq '(^|[^[:alnum:]_])lake[[:space:]]+update([^[:alnum:]_]|$)'; then
  fail "offline carrier build command must not invoke lake update"
fi
set +e
build_output="$(cd "$root" && "${build_env[@]}" nix develop --offline "path:$root" -c bash -c "$build_cmd" 2>&1)"
build_status=$?
set -e
if [[ "$build_status" -ne 0 ]]; then
  printf '%s\n' "$build_output" >&2
  fail "package lake build or leanin-quic-check failed (exit $build_status)"
fi

printf '%s\n' "$build_output" | grep -Eq '^ok   c1-package-pin \(' ||
  fail "leanin-quic-check output has no passing c1-package-pin line"
printf '%s\n' "$build_output" | grep -Eq '^ok   c1-pure-core-boundary \(' ||
  fail "leanin-quic-check output has no passing c1-pure-core-boundary line"
printf '%s\n' "$build_output" | grep -Eq '^all checks passed \(' ||
  fail "leanin-quic-check output has no 'all checks passed (' line"

echo "ok   RN1: renamed package identity, wiring, manifest, toolchain, and build/check boundary verified"
