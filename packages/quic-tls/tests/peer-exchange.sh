#!/usr/bin/env bash
#
# Scenario runner for the quic-tls adapter and independent-peer behavior groups.
#
# Generates fresh credentials under a temporary directory with openssl, builds the independent
# OpenSSL QUIC-TLS peer fixture, starts the peers each group needs on loopback, synchronizes on
# the fixture's readiness line, runs one named check group, and cleans up the peers and temporary
# directory on exit.
#
# Usage:
#   bash tests/peer-exchange.sh                 all runner-invoked groups
#   bash tests/peer-exchange.sh --group <name>  one named runner-invoked group
#
# Exit status: 0 every selected group passed; otherwise the failing driver status (or 1 when a
# prerequisite or peer setup fails).

set -u -o pipefail
export LC_ALL=C

script_dir="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)" || {
  printf 'peer-exchange: cannot resolve the script directory\n' >&2
  exit 2
}
pkg_root="$(CDPATH='' cd -- "$script_dir/.." && pwd)" || {
  printf 'peer-exchange: cannot resolve the package root\n' >&2
  exit 2
}
peer_source="$pkg_root/tests/fixtures/handshake-peer.c"

fail_prerequisite() {
  printf 'peer-exchange: %s\n' "$1" >&2
  exit 1
}

for tool in openssl mktemp bash timeout sleep grep sed head rm mkdir kill; do
  command -v "$tool" >/dev/null 2>&1 || fail_prerequisite "$tool is not on PATH"
done
if ! command -v "${CC:-cc}" >/dev/null 2>&1; then
  fail_prerequisite "no C compiler on PATH (CC=${CC:-cc})"
fi
if [ ! -f "$peer_source" ]; then
  fail_prerequisite "the peer fixture $peer_source is missing"
fi

tmp="$(mktemp -d "${TMPDIR:-/tmp}/quic-tls-handshake.XXXXXX")" || {
  printf 'peer-exchange: cannot create a temporary directory\n' >&2
  exit 2
}

peer_pids=()
last_peer_port=""

stop_one_peer() {
  local pid=$1
  [ -z "${pid:-}" ] && return 0
  kill -0 "$pid" 2>/dev/null || { wait "$pid" 2>/dev/null || true; return 0; }
  kill -TERM "$pid" 2>/dev/null || true
  local waited=0
  while kill -0 "$pid" 2>/dev/null && [ "$waited" -lt 20 ]; do
    sleep 0.1
    waited=$((waited + 1))
  done
  if kill -0 "$pid" 2>/dev/null; then
    kill -KILL "$pid" 2>/dev/null || true
  fi
  wait "$pid" 2>/dev/null || true
}

stop_peers() {
  local pid
  for pid in "${peer_pids[@]}"; do
    stop_one_peer "$pid"
  done
  peer_pids=()
}

cleanup() {
  local status=$?
  trap - EXIT INT TERM
  stop_peers
  if [ -n "${tmp:-}" ] && [ -d "$tmp" ]; then
    if ! rm -rf "$tmp"; then
      printf 'peer-exchange: could not remove the temporary directory %s; it is retained\n' "$tmp" >&2
      if [ "$status" -eq 0 ]; then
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
    -subj "/CN=quic-tls handshake CA" \
    -addext "basicConstraints=critical,CA:TRUE" \
    -addext "keyUsage=critical,keyCertSign,cRLSign" >"$dir/ca.log" 2>&1; then
    printf 'peer-exchange: could not generate the trusted CA\n' >&2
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
    printf 'peer-exchange: could not generate the trusted localhost leaf\n' >&2
    return 1
  fi
  if ! openssl req -x509 -newkey rsa:2048 -nodes -sha256 \
    -keyout "$dir/badca.key" -out "$dir/badca.crt" -days 2 \
    -subj "/CN=quic-tls handshake untrusted CA" \
    -addext "basicConstraints=critical,CA:TRUE" \
    -addext "keyUsage=critical,keyCertSign,cRLSign" >"$dir/badca.log" 2>&1; then
    printf 'peer-exchange: could not generate the untrusted CA\n' >&2
    return 1
  fi
  if ! openssl req -newkey rsa:2048 -nodes -sha256 \
    -keyout "$dir/badsrv.key" -out "$dir/badsrv.csr" -subj "/CN=localhost" \
    >"$dir/badsrv.log" 2>&1 ||
    ! openssl x509 -req -in "$dir/badsrv.csr" -CA "$dir/badca.crt" -CAkey "$dir/badca.key" \
      -CAcreateserial -out "$dir/badsrv.crt" -days 2 -sha256 \
      -extfile "$dir/localhost.ext" >>"$dir/badsrv.log" 2>&1; then
    printf 'peer-exchange: could not generate the untrusted localhost leaf\n' >&2
    return 1
  fi
  printf '%s\n' \
    'basicConstraints=critical,CA:FALSE' \
    'keyUsage=critical,digitalSignature,keyEncipherment' \
    'extendedKeyUsage=clientAuth' >"$dir/client.ext"
  if ! openssl req -newkey rsa:2048 -nodes -sha256 \
    -keyout "$dir/client.key" -out "$dir/client.csr" \
    -subj "/CN=quic-tls handshake client identity" >"$dir/client.log" 2>&1 ||
    ! openssl x509 -req -in "$dir/client.csr" -CA "$dir/ca.crt" -CAkey "$dir/ca.key" \
      -CAcreateserial -out "$dir/client.crt" -days 2 -sha256 \
      -extfile "$dir/client.ext" >>"$dir/client.log" 2>&1; then
    printf 'peer-exchange: could not generate the client identity leaf\n' >&2
    return 1
  fi
  printf 'not a PEM certificate\n' >"$dir/client-bad.crt"
  printf 'not a PEM private key\n' >"$dir/client-bad.key"
  printf 'not a PEM server certificate\n' >"$dir/server-bad.crt"
  printf 'not a PEM server key\n' >"$dir/server-bad.key"
  return 0
}

if ! generate_credentials "$tmp"; then
  exit 1
fi
ca_cert="$tmp/ca.crt"
server_cert="$tmp/server.crt"
server_key="$tmp/server.key"
untrusted_server_cert="$tmp/badsrv.crt"
untrusted_server_key="$tmp/badsrv.key"
client_cert="$tmp/client.crt"
client_key="$tmp/client.key"
client_bad_cert="$tmp/client-bad.crt"
client_bad_key="$tmp/client-bad.key"
server_bad_cert="$tmp/server-bad.crt"
server_bad_key="$tmp/server-bad.key"

peer_binary="$tmp/handshake-peer"
if ! "${CC:-cc}" -O2 -Wall -Wextra -o "$peer_binary" "$peer_source" -lssl -lcrypto \
  >"$tmp/peer-build.log" 2>&1; then
  printf 'peer-exchange: could not build the peer fixture\n' >&2
  sed 's/^/  /' "$tmp/peer-build.log" >&2
  exit 1
fi

fixture_ext_hex="706565722d6578742d7061796c6f6164"
server_args=(
  --cert "$server_cert" --key "$server_key" --alpn h3
  --ext-payload "$fixture_ext_hex"
  --ciphers TLS_AES_128_GCM_SHA256:TLS_CHACHA20_POLY1305_SHA256
)

start_peer() {
  local label=$1
  shift
  local out="$tmp/peer-$label.out"
  local err="$tmp/peer-$label.err"
  : >"$out"
  : >"$err"
  "$peer_binary" --port 0 "$@" >"$out" 2>"$err" &
  local pid=$!
  peer_pids+=("$pid")
  last_peer_pid=$pid
  local waited=0
  while :; do
    if [ -s "$out" ]; then
      local line=""
      IFS= read -r line <"$out" || true
      case $line in
      "peer: listening 127.0.0.1:"*)
        last_peer_port="${line##*:}"
        break
        ;;
      *)
        printf 'peer-exchange: %s: unexpected peer readiness line: %s\n' "$label" "$line" >&2
        return 1
        ;;
      esac
    fi
    if ! kill -0 "$pid" 2>/dev/null; then
      printf 'peer-exchange: %s: the peer exited before reporting readiness\n' "$label" >&2
      sed 's/^/  /' "$err" >&2
      return 1
    fi
    if [ "$waited" -ge 100 ]; then
      printf 'peer-exchange: %s: the peer did not report readiness within 10s\n' "$label" >&2
      return 1
    fi
    sleep 0.1
    waited=$((waited + 1))
  done
  case $last_peer_port in
  '' | *[!0-9]*)
    printf 'peer-exchange: %s: the peer reported a non-numeric port: %s\n' "$label" "$last_peer_port" >&2
    return 1
    ;;
  esac
  if [ "$last_peer_port" -lt 1 ] || [ "$last_peer_port" -gt 65535 ]; then
    printf 'peer-exchange: %s: the peer reported an out-of-range port: %s\n' "$label" "$last_peer_port" >&2
    return 1
  fi
  printf 'peer-exchange: %s peer pid %s bound 127.0.0.1:%s\n' "$label" "$pid" "$last_peer_port" >&2
  return 0
}

last_ref_alert=""
capture_reference_alert() {
  local label=$1
  local port=$2
  local host=$3
  local mode=$4
  local out="$tmp/reference-$label.out"
  local err="$tmp/reference-$label.err"
  local status=0
  timeout 30 "$peer_binary" --mode reference-client --connect-port "$port" \
    --ca "$ca_cert" --host "$host" --client-alpn h3 >"$out" 2>"$err" || status=$?
  if [ "$status" -ne 0 ]; then
    printf 'peer-exchange: %s: reference client exited %s\n' "$label" "$status" >&2
    sed 's/^/  /' "$err" >&2
    return 1
  fi
  local line=""
  IFS= read -r line <"$out" || true
  case $line in
  "reference-client: complete=0 failed=1 "*) ;;
  *)
    printf 'peer-exchange: %s: reference client did not report a refusal: %s\n' "$label" "$line" >&2
    return 1
    ;;
  esac
  local alert=""
  alert=$(printf '%s\n' "$line" | sed -n 's/.* alert=\([0-9][0-9]*\).*/\1/p')
  if [ -z "$alert" ]; then
    if [ "$mode" = optional ] && printf '%s\n' "$line" | grep -q ' alert=none'; then
      last_ref_alert="none"
    else
      printf 'peer-exchange: %s: reference client reported no numeric alert: %s\n' "$label" "$line" >&2
      return 1
    fi
  else
    last_ref_alert="$alert"
  fi
  printf 'peer-exchange: %s reference client: %s (alert %s)\n' "$label" "$line" "$last_ref_alert" >&2
  return 0
}

driver_binary="$pkg_root/.lake/build/bin/quic-tls-check"
driver_stale=0
if [ ! -x "$driver_binary" ]; then
  driver_stale=1
else
  for source_file in \
    "$pkg_root"/check/*.lean \
    "$pkg_root"/check/Contracts/*.lean \
    "$pkg_root"/QuicTls/*.lean \
    "$pkg_root/QuicTls.lean"; do
    if [ -f "$source_file" ] && [ "$source_file" -nt "$driver_binary" ]; then
      driver_stale=1
    fi
  done
fi
driver_cmd=()
if [ "$driver_stale" -eq 1 ] && command -v lake >/dev/null 2>&1; then
  driver_cmd=(lake exe quic-tls-check)
elif [ -x "$driver_binary" ]; then
  driver_cmd=("$driver_binary")
else
  driver_cmd=(lake exe quic-tls-check)
fi

run_group() {
  local group=$1
  local driver_env=(
    "QUIC_TLS_CA=$ca_cert"
    "QUIC_TLS_SERVER_CERT=$server_cert"
    "QUIC_TLS_SERVER_KEY=$server_key"
    "QUIC_TLS_CLIENT_CERT=$client_cert"
    "QUIC_TLS_CLIENT_KEY=$client_key"
    "QUIC_TLS_CLIENT_BAD_CERT=$client_bad_cert"
    "QUIC_TLS_CLIENT_BAD_KEY=$client_bad_key"
    "QUIC_TLS_SERVER_BAD_CERT=$server_bad_cert"
    "QUIC_TLS_SERVER_BAD_KEY=$server_bad_key"
  )
  local status=0
  case $group in
  contract/tls-adp1 | contract/tls-adp2)
    ;;
  contract/tls-adp3)
    local p_setup_control p_setup_affirmative
    start_peer setup-control "${server_args[@]}" || return 1
    p_setup_control=$last_peer_port
    start_peer setup-affirmative "${server_args[@]}" --require-client-cert "$ca_cert" || return 1
    p_setup_affirmative=$last_peer_port
    driver_env+=(
      "QUIC_TLS_PEER_PORT_SETUP_CONTROL=$p_setup_control"
      "QUIC_TLS_PEER_PORT_SETUP_AFFIRMATIVE=$p_setup_affirmative"
    )
    ;;
  contract/tls-peer1)
    start_peer peer1 "${server_args[@]}" || return 1
    driver_env+=("QUIC_TLS_PEER_PORT=$last_peer_port")
    ;;
  contract/tls-peer2)
    start_peer peer2 --mode client --ca "$ca_cert" --cert "$client_cert" \
      --key "$client_key" --alpn-offer "h2,h3" --ext-payload "$fixture_ext_hex" \
      --ciphers TLS_AES_128_GCM_SHA256:TLS_CHACHA20_POLY1305_SHA256 || return 1
    driver_env+=("QUIC_TLS_PEER_PORT=$last_peer_port")
    ;;
  contract/tls-peer3)
    local keylog="$tmp/keylog-peer3.txt"
    : >"$keylog"
    start_peer peer3 "${server_args[@]}" --keylog "$keylog" || return 1
    driver_env+=("QUIC_TLS_PEER_PORT=$last_peer_port" "QUIC_TLS_KEYLOG=$keylog")
    ;;
  contract/tls-peer4)
    local p_default p_chacha p_control
    start_peer suite-default "${server_args[@]}" || return 1
    p_default=$last_peer_port
    start_peer suite-chacha --cert "$server_cert" --key "$server_key" --alpn h3 \
      --ext-payload "$fixture_ext_hex" \
      --ciphers TLS_CHACHA20_POLY1305_SHA256 || return 1
    p_chacha=$last_peer_port
    start_peer suite-control "${server_args[@]}" || return 1
    p_control=$last_peer_port
    driver_env+=(
      "QUIC_TLS_PEER_PORT_SUITE_DEFAULT=$p_default"
      "QUIC_TLS_PEER_PORT_SUITE_CHACHA=$p_chacha"
      "QUIC_TLS_PEER_PORT_SUITE_CONTROL=$p_control"
    )
    ;;
  contract/tls-peer5)
    local p_nonempty p_empty p_absent
    start_peer ext-nonempty "${server_args[@]}" || return 1
    p_nonempty=$last_peer_port
    start_peer ext-empty --cert "$server_cert" --key "$server_key" --alpn h3 \
      --ext-payload "" --ciphers TLS_AES_128_GCM_SHA256:TLS_CHACHA20_POLY1305_SHA256 ||
      return 1
    p_empty=$last_peer_port
    start_peer ext-absent --cert "$server_cert" --key "$server_key" --alpn h3 \
      --ext-payload "$fixture_ext_hex" \
      --ciphers TLS_AES_128_GCM_SHA256:TLS_CHACHA20_POLY1305_SHA256 --strip-ext39 ||
      return 1
    p_absent=$last_peer_port
    driver_env+=(
      "QUIC_TLS_PEER_PORT_EXT_NONEMPTY=$p_nonempty"
      "QUIC_TLS_PEER_PORT_EXT_EMPTY=$p_empty"
      "QUIC_TLS_PEER_PORT_EXT_ABSENT=$p_absent"
    )
    ;;
  contract/tls-vfy1)
    local p_untrusted p_trusted
    start_peer vfy1-untrusted --cert "$untrusted_server_cert" \
      --key "$untrusted_server_key" --alpn h3 --ext-payload "$fixture_ext_hex" \
      --ciphers TLS_AES_128_GCM_SHA256:TLS_CHACHA20_POLY1305_SHA256 || return 1
    p_untrusted=$last_peer_port
    start_peer vfy1-trusted "${server_args[@]}" || return 1
    p_trusted=$last_peer_port
    capture_reference_alert untrusted "$p_untrusted" localhost numeric || return 1
    driver_env+=(
      "QUIC_TLS_PEER_PORT_UNTRUSTED=$p_untrusted"
      "QUIC_TLS_PEER_PORT_TRUSTED=$p_trusted"
      "QUIC_TLS_REF_ALERT_UNTRUSTED=$last_ref_alert"
    )
    ;;
  contract/tls-vfy2)
    local p_mismatch p_match
    start_peer vfy2-mismatch "${server_args[@]}" || return 1
    p_mismatch=$last_peer_port
    start_peer vfy2-match "${server_args[@]}" || return 1
    p_match=$last_peer_port
    capture_reference_alert hostname "$p_mismatch" other.example numeric || return 1
    driver_env+=(
      "QUIC_TLS_PEER_PORT_HOSTMISMATCH=$p_mismatch"
      "QUIC_TLS_PEER_PORT_HOSTMATCH=$p_match"
      "QUIC_TLS_REF_ALERT_HOSTNAME=$last_ref_alert"
    )
    ;;
  contract/tls-vfy3)
    local p_tls12 p_tls13
    start_peer vfy3-tls12 --cert "$server_cert" --key "$server_key" --fake-tls12 ||
      return 1
    p_tls12=$last_peer_port
    start_peer vfy3-tls13 "${server_args[@]}" || return 1
    p_tls13=$last_peer_port
    capture_reference_alert tls12 "$p_tls12" localhost optional || return 1
    driver_env+=(
      "QUIC_TLS_PEER_PORT_TLS12=$p_tls12"
      "QUIC_TLS_PEER_PORT_TLS13=$p_tls13"
      "QUIC_TLS_REF_ALERT_TLS12=$last_ref_alert"
    )
    ;;
  contract/tls-kupd1)
    local p_ku_whole p_ku_split p_ku_control
    start_peer ku-whole "${server_args[@]}" || return 1
    p_ku_whole=$last_peer_port
    start_peer ku-split "${server_args[@]}" || return 1
    p_ku_split=$last_peer_port
    start_peer ku-control "${server_args[@]}" || return 1
    p_ku_control=$last_peer_port
    driver_env+=(
      "QUIC_TLS_PEER_PORT_KU_WHOLE=$p_ku_whole"
      "QUIC_TLS_PEER_PORT_KU_SPLIT=$p_ku_split"
      "QUIC_TLS_PEER_PORT_KU_CONTROL=$p_ku_control"
    )
    ;;
  *)
    printf 'peer-exchange: unknown runner group: %s\n' "$group" >&2
    return 2
    ;;
  esac
  (
    cd "$pkg_root" || exit 2
    env "${driver_env[@]}" "${driver_cmd[@]}" --group "$group"
  )
  status=$?
  stop_peers
  return "$status"
}

all_groups=(
  contract/tls-adp1
  contract/tls-adp2
  contract/tls-adp3
  contract/tls-peer1
  contract/tls-peer2
  contract/tls-peer3
  contract/tls-peer4
  contract/tls-peer5
  contract/tls-vfy1
  contract/tls-vfy2
  contract/tls-vfy3
  contract/tls-kupd1
)

if [ "$#" -eq 0 ]; then
  overall=0
  for group in "${all_groups[@]}"; do
    status=0
    run_group "$group" || status=$?
    stop_peers
    if [ "$status" -ne 0 ] && [ "$overall" -eq 0 ]; then
      overall=$status
    fi
  done
  exit "$overall"
fi

if [ "$#" -eq 2 ] && [ "$1" = "--group" ]; then
  group=$2
  found=0
  for candidate in "${all_groups[@]}"; do
    if [ "$candidate" = "$group" ]; then
      found=1
    fi
  done
  if [ "$found" -ne 1 ]; then
    printf 'peer-exchange: unknown group: %s\n' "$group" >&2
    exit 2
  fi
  status=0
  run_group "$group" || status=$?
  stop_peers
  exit "$status"
fi

printf 'usage: peer-exchange.sh [--group <name>]\n' >&2
exit 2
