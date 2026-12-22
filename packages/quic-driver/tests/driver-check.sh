#!/usr/bin/env bash
#
# Credential runner for the loopback connection-driver contract groups.
#
# Generates fresh CA, localhost server leaf, and client identity credentials with openssl
# under a temporary directory, exports their paths, and runs the requested group (or every
# registered group) through the built `quic-driver-check` executable.
#
# Usage:
#   bash tests/driver-check.sh                 all registered contract groups
#   bash tests/driver-check.sh --group <name>  one named contract group
#
# Exit status: 0 every selected group passed; otherwise the failing group's status (or a
# nonzero prerequisite/usage status).

set -euo pipefail

script_dir="$(CDPATH='' cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)" || {
  printf 'driver-check: cannot resolve the script directory\n' >&2
  exit 2
}
pkg_root="$(CDPATH='' cd -- "$script_dir/.." && pwd)" || {
  printf 'driver-check: cannot resolve the package root\n' >&2
  exit 2
}

fail() {
  printf 'driver-check: %s\n' "$*" >&2
  exit 1
}

for tool in openssl mktemp bash; do
  command -v "$tool" >/dev/null 2>&1 || fail "$tool is not on PATH"
done

tmp="$(mktemp -d "${TMPDIR:-/tmp}/quic-driver-check.XXXXXX")" || {
  printf 'driver-check: cannot create a temporary directory\n' >&2
  exit 2
}

cleanup() {
  local status=$?
  trap - EXIT INT TERM
  if [[ -n "${tmp:-}" && -d "$tmp" ]]; then
    if ! rm -rf "$tmp"; then
      printf 'driver-check: could not remove the temporary directory %s\n' "$tmp" >&2
      if [[ "$status" -eq 0 ]]; then
        status=2
      fi
    fi
  fi
  exit "$status"
}
trap cleanup EXIT INT TERM

generate_credentials() {
  local dir=$1
  if ! openssl req -x509 -newkey rsa:2048 -nodes -sha256 \
    -keyout "$dir/ca.key" -out "$dir/ca.crt" -days 2 \
    -subj "/CN=quic-driver check CA" \
    -addext "basicConstraints=critical,CA:TRUE" \
    -addext "keyUsage=critical,keyCertSign,cRLSign" >"$dir/ca.log" 2>&1; then
    printf 'driver-check: could not generate the CA certificate\n' >&2
    return 1
  fi
  printf '%s\n' \
    'basicConstraints=critical,CA:FALSE' \
    'keyUsage=critical,digitalSignature,keyEncipherment' \
    'extendedKeyUsage=serverAuth' \
    'subjectAltName=DNS:localhost' >"$dir/localhost.ext"
  if ! openssl req -newkey rsa:2048 -nodes -sha256 \
    -keyout "$dir/server.key" -out "$dir/server.csr" -subj "/CN=localhost" \
    >"$dir/server.log" 2>&1 ||
    ! openssl x509 -req -in "$dir/server.csr" -CA "$dir/ca.crt" -CAkey "$dir/ca.key" \
      -CAcreateserial -out "$dir/server.crt" -days 2 -sha256 \
      -extfile "$dir/localhost.ext" >>"$dir/server.log" 2>&1; then
    printf 'driver-check: could not generate the localhost server leaf certificate\n' >&2
    return 1
  fi
  printf '%s\n' \
    'basicConstraints=critical,CA:FALSE' \
    'keyUsage=critical,digitalSignature,keyEncipherment' \
    'extendedKeyUsage=clientAuth' >"$dir/client.ext"
  if ! openssl req -newkey rsa:2048 -nodes -sha256 \
    -keyout "$dir/client.key" -out "$dir/client.csr" \
    -subj "/CN=quic-driver check client" >"$dir/client.log" 2>&1 ||
    ! openssl x509 -req -in "$dir/client.csr" -CA "$dir/ca.crt" -CAkey "$dir/ca.key" \
      -CAcreateserial -out "$dir/client.crt" -days 2 -sha256 \
      -extfile "$dir/client.ext" >>"$dir/client.log" 2>&1; then
    printf 'driver-check: could not generate the client identity leaf certificate\n' >&2
    return 1
  fi
  return 0
}

generate_credentials "$tmp" || exit 1

export QUIC_DRIVER_CA="$tmp/ca.crt"
export QUIC_DRIVER_SERVER_CERT="$tmp/server.crt"
export QUIC_DRIVER_SERVER_KEY="$tmp/server.key"
export QUIC_DRIVER_CLIENT_CERT="$tmp/client.crt"
export QUIC_DRIVER_CLIENT_KEY="$tmp/client.key"

run_group() {
  local group=$1
  ( cd "$pkg_root" && lake exe quic-driver-check --group "$group" )
}

all_groups=(contract/drv-hs1 contract/drv-idle1 contract/drv-close1 contract/drv-streams1 contract/drv-flow1 contract/drv-reset1 contract/drv-isolate1 contract/drv-refuse1 contract/drv-srvclose1 contract/drv-retry1 contract/drv-turn1 contract/drv-session1 contract/drv-owner1 contract/drv-ownbase1 contract/drv-st-cause1 contract/drv-st-cancel1 contract/drv-st-admission1 contract/drv-st-backpressure1 contract/drv-st-views1 contract/drv-st-admission2 contract/drv-st-errors1 contract/drv-st-machine1 contract/drv-live-api1 contract/drv-live-turn1 contract/drv-live-ops1 contract/drv-lane1 contract/drv-term1 contract/drv-byte1 contract/drv-byte2 contract/drv-byte3 contract/drv-st-cancel2)

if [[ "$#" -eq 0 ]]; then
  status=0
  for group in "${all_groups[@]}"; do
    if ! run_group "$group"; then
      status=1
    fi
  done
  exit "$status"
elif [[ "$#" -eq 2 && "$1" == "--group" ]]; then
  case "$2" in
    contract/drv-hs1|contract/drv-idle1|contract/drv-close1|contract/drv-streams1|contract/drv-flow1|contract/drv-reset1|contract/drv-isolate1|contract/drv-refuse1|contract/drv-srvclose1|contract/drv-retry1|contract/drv-turn1|contract/drv-session1|contract/drv-owner1|contract/drv-ownbase1|contract/drv-st-cause1|contract/drv-st-cancel1|contract/drv-st-admission1|contract/drv-st-backpressure1|contract/drv-st-views1|contract/drv-st-admission2|contract/drv-st-errors1|contract/drv-st-machine1|contract/drv-live-api1|contract/drv-live-turn1|contract/drv-live-ops1|contract/drv-lane1|contract/drv-term1|contract/drv-byte1|contract/drv-byte2|contract/drv-byte3|contract/drv-st-cancel2)
      run_group "$2"
      ;;
    *)
      printf 'driver-check: unknown group: %s\n' "$2" >&2
      exit 2
      ;;
  esac
else
  printf 'usage: driver-check.sh [--group <name>]\n' >&2
  exit 2
fi
