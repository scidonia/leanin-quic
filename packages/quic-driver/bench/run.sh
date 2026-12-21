#!/usr/bin/env bash
#
# Credential runner for the loopback driver benchmark harness.
#
# Generates fresh EC P-256 CA, localhost server leaf, and client identity credentials with
# openssl under a temporary directory, exports their paths as QUIC_DRIVER_*, and runs the
# non-default `quic-driver-bench` executable from the package root with the caller's arguments.
# Nothing is written into the repository.
#
# Usage:
#   bash packages/quic-driver/bench/run.sh [--legs=...] [--warmup=...] [--iterations=...] [--sizes=...]
#
# Exit status: 0 every selected leg and invariant passed; otherwise the executable's nonzero
# status (or a nonzero prerequisite/setup status).

set -euo pipefail

script_dir="$(CDPATH='' cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)" || {
  printf 'quic-driver-bench: cannot resolve the script directory\n' >&2
  exit 2
}
pkg_root="$(CDPATH='' cd -- "$script_dir/.." && pwd)" || {
  printf 'quic-driver-bench: cannot resolve the package root\n' >&2
  exit 2
}

fail() {
  printf 'quic-driver-bench: %s\n' "$*" >&2
  exit 1
}

for tool in openssl mktemp bash lake; do
  command -v "$tool" >/dev/null 2>&1 || fail "$tool is not on PATH"
done

tmp="$(mktemp -d "${TMPDIR:-/tmp}/quic-driver-bench.XXXXXX")" || {
  printf 'quic-driver-bench: cannot create a temporary directory\n' >&2
  exit 2
}

cleanup() {
  local status=$?
  trap - EXIT INT TERM
  if [[ -n "${tmp:-}" && -d "$tmp" ]]; then
    if ! rm -rf "$tmp"; then
      printf 'quic-driver-bench: could not remove the temporary directory %s\n' "$tmp" >&2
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
  if ! openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:prime256v1 -nodes -sha256 \
    -keyout "$dir/ca.key" -out "$dir/ca.crt" -days 2 \
    -subj "/CN=quic-driver bench CA" \
    -addext "basicConstraints=critical,CA:TRUE" \
    -addext "keyUsage=critical,keyCertSign,cRLSign" >"$dir/ca.log" 2>&1; then
    printf 'quic-driver-bench: could not generate the CA certificate\n' >&2
    return 1
  fi
  cat >"$dir/localhost.ext" <<'EOF'
basicConstraints=critical,CA:FALSE
keyUsage=critical,digitalSignature
extendedKeyUsage=serverAuth
subjectAltName=DNS:localhost,IP:127.0.0.1
EOF
  if ! openssl req -newkey ec -pkeyopt ec_paramgen_curve:prime256v1 -nodes -sha256 \
    -keyout "$dir/server.key" -out "$dir/server.csr" -subj "/CN=localhost" \
    >"$dir/server.log" 2>&1 ||
    ! openssl x509 -req -in "$dir/server.csr" -CA "$dir/ca.crt" -CAkey "$dir/ca.key" \
      -CAcreateserial -out "$dir/server.crt" -days 2 -sha256 \
      -extfile "$dir/localhost.ext" >>"$dir/server.log" 2>&1; then
    printf 'quic-driver-bench: could not generate the localhost server leaf certificate\n' >&2
    return 1
  fi
  cat >"$dir/client.ext" <<'EOF'
basicConstraints=critical,CA:FALSE
keyUsage=critical,digitalSignature
extendedKeyUsage=clientAuth
EOF
  if ! openssl req -newkey ec -pkeyopt ec_paramgen_curve:prime256v1 -nodes -sha256 \
    -keyout "$dir/client.key" -out "$dir/client.csr" \
    -subj "/CN=quic-driver bench client" >"$dir/client.log" 2>&1 ||
    ! openssl x509 -req -in "$dir/client.csr" -CA "$dir/ca.crt" -CAkey "$dir/ca.key" \
      -CAcreateserial -out "$dir/client.crt" -days 2 -sha256 \
      -extfile "$dir/client.ext" >>"$dir/client.log" 2>&1; then
    printf 'quic-driver-bench: could not generate the client identity leaf certificate\n' >&2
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

cd "$pkg_root"
exec lake exe quic-driver-bench "$@"
