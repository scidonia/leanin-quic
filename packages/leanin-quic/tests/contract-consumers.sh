#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$script_dir/../../.." && pwd)"
cd "$root"

driver="packages/quic-driver"
interop="packages/quic-interop"
fixtures="packages/quic-driver/tests/fixtures"
workdir=""

cleanup() {
  if [[ -n "$workdir" ]]; then
    rm -rf "$workdir"
  fi
}
trap cleanup EXIT

fail() {
  printf 'FAIL RN2: %s\n' "$*" >&2
  exit 1
}

required_require='require «leanin-quic» from "../leanin-quic"'
grep -Fxq -- "$required_require" "$driver/lakefile.lean" ||
  fail "packages/quic-driver/lakefile.lean does not contain the line $required_require"

[[ -s "$driver/lake-manifest.json" ]] ||
  fail "packages/quic-driver/lake-manifest.json is empty"
[[ -s "$interop/lake-manifest.json" ]] ||
  fail "packages/quic-interop/lake-manifest.json is empty"
command -v python3 >/dev/null 2>&1 ||
  fail "python3 is required to parse consumer manifests"

python3 - "$driver/lake-manifest.json" <<'PY' || fail "packages/quic-driver/lake-manifest.json does not record the required consumer wiring and pins"
import json
import sys

with open(sys.argv[1], encoding="utf-8") as handle:
    data = json.load(handle)

if data.get("name") != "«quic-driver»":
    raise SystemExit(f"top-level name expected '«quic-driver»', observed {data.get('name')!r}")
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
        "inherited": True,
    },
    "tls": {
        "url": "https://github.com/scidonia/sc-tls-lean.git",
        "subDir": None,
        "inputRev": "v0.9.0",
        "rev": "d6496a88f9a08288b9fb418a40144095175deb86",
        "inherited": True,
    },
    "leanin": {
        "url": "https://github.com/scidonia/leanin.git",
        "subDir": None,
        "inputRev": "v0.34.1",
        "rev": "8fd028ee28d00368e40c2fcfad1c31258f4ef099",
        "inherited": True,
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
    for key, value in expected.items():
        if entry.get(key) != value:
            raise SystemExit(f"{name} {key} expected {value!r}, observed {entry.get(key)!r}")
PY

python3 - "$interop/lake-manifest.json" <<'PY' || fail "packages/quic-interop/lake-manifest.json does not record the required inherited wiring and pins"
import json
import sys

with open(sys.argv[1], encoding="utf-8") as handle:
    data = json.load(handle)

if data.get("name") != "«quic-interop»":
    raise SystemExit(f"top-level name expected '«quic-interop»', observed {data.get('name')!r}")
packages = data.get("packages")
if not isinstance(packages, list):
    raise SystemExit("manifest has no top-level packages array")

path_expected = {
    "quic": {"dir": "../..", "inherited": False, "copy": False},
    "«quic-driver»": {"dir": "../quic-driver", "inherited": False, "copy": False},
    "«leanin-quic»": {"dir": "../quic-driver/../leanin-quic", "inherited": True, "copy": False},
    "«quic-crypto»": {"dir": "../quic-driver/../quic-crypto", "inherited": True, "copy": False},
    "«quic-tls»": {"dir": "../quic-driver/../quic-tls", "inherited": True, "copy": False},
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
        "inherited": True,
    },
    "tls": {
        "url": "https://github.com/scidonia/sc-tls-lean.git",
        "subDir": None,
        "inputRev": "v0.9.0",
        "rev": "d6496a88f9a08288b9fb418a40144095175deb86",
        "inherited": True,
    },
    "leanin": {
        "url": "https://github.com/scidonia/leanin.git",
        "subDir": None,
        "inputRev": "v0.34.1",
        "rev": "8fd028ee28d00368e40c2fcfad1c31258f4ef099",
        "inherited": True,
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
    for key, value in expected.items():
        if entry.get(key) != value:
            raise SystemExit(f"{name} {key} expected {value!r}, observed {entry.get(key)!r}")
    if name == "«leanin-core»" and ".." in entry.get("dir", ""):
        raise SystemExit(
            f"«leanin-core» dir must not use a cross-package cache path, observed {entry.get('dir')!r}"
        )
PY

shopt -s nullglob
leanin_dirs=(packages/*leanin*)
shopt -u nullglob
[[ "${#leanin_dirs[@]}" -eq 1 && "${leanin_dirs[0]}" == "packages/leanin-quic" ]] ||
  fail "packages/*leanin* must expand to exactly packages/leanin-quic, observed: ${leanin_dirs[*]:-<none>}"
derived_check="$(basename "${leanin_dirs[0]}")-check"
[[ "$derived_check" == "leanin-quic-check" ]] ||
  fail "gate derived check executable is $derived_check, expected leanin-quic-check"

gate_cmd="$(python3 - "$root/ROADMAP.md" <<'PY'
import json
import re
import sys

with open(sys.argv[1], encoding="utf-8") as handle:
    text = handle.read()
match = re.search(r"```json\n(.*?)\n[ \t]*```", text, re.S)
if match is None:
    raise SystemExit("no fenced json block")
gate = json.loads(match.group(1)).get("gate")
if not isinstance(gate, str) or "packages/*leanin*" not in gate:
    raise SystemExit("no gate command naming packages/*leanin*")
print(gate)
PY
)" || fail "could not extract the roadmap gate command from ROADMAP.md"
if printf '%s\n' "$gate_cmd" |
  grep -Eq '(^|[^[:alnum:]_])lake[[:space:]]+update([^[:alnum:]_]|$)'; then
  fail "roadmap gate command must not invoke lake update"
fi

for bundle in \
  "$fixtures/sc-crypto-lean-v0.2.0.bundle" \
  "$fixtures/sc-tls-lean-v0.9.0.bundle" \
  "$fixtures/leanin-v0.34.1.bundle"; do
  [[ -s "$bundle" ]] || fail "fixture bundle $bundle is missing or empty"
done
[[ -e "$fixtures/leanin-v0.34.1.bundle" ]] ||
  fail "control failed: bundle existence detector did not report $fixtures/leanin-v0.34.1.bundle"
[[ -e "$fixtures/sc-tls-lean-v0.9.0.bundle" ]] ||
  fail "control failed: bundle existence detector did not report $fixtures/sc-tls-lean-v0.9.0.bundle"
[[ ! -e "$fixtures/leanin-v0.29.0.bundle" ]] ||
  fail "superseded fixture bundle $fixtures/leanin-v0.29.0.bundle is still present"
[[ ! -e "$fixtures/leanin-v0.28.1.bundle" ]] ||
  fail "superseded fixture bundle $fixtures/leanin-v0.28.1.bundle is still present"
[[ ! -e "$fixtures/leanin-v0.27.0.bundle" ]] ||
  fail "older superseded fixture bundle $fixtures/leanin-v0.27.0.bundle is still present"
[[ ! -e "$fixtures/leanin-v0.30.0.bundle" ]] ||
  fail "superseded fixture bundle $fixtures/leanin-v0.30.0.bundle is still present"
[[ ! -e "$fixtures/sc-tls-lean-v0.8.0.bundle" ]] ||
  fail "superseded fixture bundle $fixtures/sc-tls-lean-v0.8.0.bundle is still present"
command -v git >/dev/null 2>&1 || fail "git is required to prepare the offline fixture repositories"

workdir="$(mktemp -d)"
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
prepare_bare_tls "$bare_tls" "$root/$fixtures/sc-tls-lean-v0.9.0.bundle" "v0.9.0" \
  "784ccd30a9c99d6d81b90dce89d148e4ee5d7503" \
  "d6496a88f9a08288b9fb418a40144095175deb86"
prepare_bare "$bare_leanin" "$root/$fixtures/leanin-v0.34.1.bundle" "v0.34.1" \
  "8fd028ee28d00368e40c2fcfad1c31258f4ef099"
git -C "$bare_leanin" bundle list-heads "$root/$fixtures/leanin-v0.34.1.bundle" |
  grep -Fxq "8fd028ee28d00368e40c2fcfad1c31258f4ef099 refs/tags/v0.34.1" ||
  fail "bundle $fixtures/leanin-v0.34.1.bundle does not bind 8fd028ee28d00368e40c2fcfad1c31258f4ef099 to refs/tags/v0.34.1"
leanin_tag_type="$(git -C "$bare_leanin" cat-file -t refs/tags/v0.34.1)" ||
  fail "could not read object type of refs/tags/v0.34.1 in $bare_leanin"
[[ "$leanin_tag_type" == "commit" ]] ||
  fail "bundle $fixtures/leanin-v0.34.1.bundle tag v0.34.1 object type is $leanin_tag_type, expected commit"

git_env=(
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

gate_log="$workdir/gate.out"
set +e
(cd "$root" && "${git_env[@]}" bash -c "$gate_cmd") >"$gate_log" 2>&1
gate_status=$?
set -e
if [[ "$gate_status" -ne 0 ]]; then
  tail -80 "$gate_log" >&2 || true
  fail "roadmap gate legs failed (exit $gate_status)"
fi

pin_count="$(grep -Ec '^ok   c1-package-pin \(' "$gate_log" || true)"
[[ "$pin_count" -eq 1 ]] ||
  fail "roadmap gate output contains $pin_count c1-package-pin lines, expected 1"
pure_count="$(grep -Ec '^ok   c1-pure-core-boundary \(' "$gate_log" || true)"
[[ "$pure_count" -eq 1 ]] ||
  fail "roadmap gate output contains $pure_count c1-pure-core-boundary lines, expected 1"
grep -Eq '^all checks passed \(' "$gate_log" ||
  fail "roadmap gate output has no 'all checks passed (' line"

echo "ok   RN2: consumer require/manifest wiring, roadmap gate package selection, and gate execution verified"
