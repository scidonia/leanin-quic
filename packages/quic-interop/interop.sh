#!/usr/bin/env bash
#
# Independent OpenSSL QUIC peer interop check for the delivered loopback server driver.
#
# Generates fresh CA and localhost server credentials and per-run payloads under a temporary
# directory, builds the Lean server executable, starts it on loopback, drives it with
# OpenSSL's independent QUIC client (`openssl s_client -quic`), and verifies the live server
# observation evidence, the client handshake evidence, and exact bidirectional stream bytes.
#
# Exit status: 0 only after every check passes; otherwise nonzero with a stage-specific
# diagnostic on stderr.

set -u -o pipefail

script_path="${BASH_SOURCE[0]}"
case "$script_path" in
  */*) script_dir="${script_path%/*}" ;;
  *) script_dir="." ;;
esac
if ! script_dir="$(CDPATH='' cd -- "$script_dir" && pwd)"; then
  printf 'interop: cannot resolve the script directory\n' >&2
  exit 2
fi
pkg_root="$script_dir"

fail() {
  printf 'interop: %s\n' "$*" >&2
  exit 1
}

fail_with_log() {
  local message=$1 log=$2
  printf 'interop: %s\n' "$message" >&2
  if [[ -f "$log" ]]; then
    cat "$log" >&2 || true
  fi
  exit 1
}

show_server_logs() {
  if [[ -f "$tmp/server.err" ]]; then
    cat "$tmp/server.err" >&2 || true
  fi
  if [[ -f "$tmp/server.out" ]]; then
    cat "$tmp/server.out" >&2 || true
  fi
}

# Prerequisite gates run before any build or temporary state.
required_tools=(bash openssl mktemp timeout lake od tr cmp rm sleep grep cat)
for tool in "${required_tools[@]}"; do
  command -v "$tool" >/dev/null 2>&1 || fail "prerequisites: $tool is not on PATH"
done

help_output="$(openssl s_client -help 2>&1 || true)"
if [[ "$help_output" != *"-quic"* ]]; then
  fail "prerequisites: openssl s_client lacks -quic support"
fi

openssl_version="$(openssl version 2>&1 || true)"
printf 'interop: openssl peer: %s\n' "$openssl_version" >&2

if ! tmp="$(mktemp -d "${TMPDIR:-/tmp}/quic-interop.XXXXXX")"; then
  printf 'interop: prerequisites: could not create a temporary directory\n' >&2
  exit 1
fi

server_pid=""

cleanup() {
  local status=$?
  trap - EXIT INT TERM
  if [[ -n "${server_pid:-}" ]]; then
    if kill -0 "$server_pid" 2>/dev/null; then
      kill "$server_pid" 2>/dev/null || true
    fi
    wait "$server_pid" 2>/dev/null || true
  fi
  if [[ -n "${tmp:-}" && -d "$tmp" ]]; then
    if ! rm -rf "$tmp"; then
      printf 'interop: cleanup: could not remove the temporary directory %s\n' "$tmp" >&2
      if [[ "$status" -eq 0 ]]; then
        status=2
      fi
    fi
  fi
  exit "$status"
}

signal_exit() {
  local code=$1 name=$2
  printf 'interop: signal: interrupted by %s\n' "$name" >&2
  exit "$code"
}

trap cleanup EXIT
trap 'signal_exit 130 SIGINT' INT
trap 'signal_exit 143 SIGTERM' TERM

if ! openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:prime256v1 -nodes -sha256 \
  -keyout "$tmp/ca.key" -out "$tmp/ca.crt" -days 2 \
  -subj "/CN=quic-interop check CA" \
  -addext "basicConstraints=critical,CA:TRUE" \
  -addext "keyUsage=critical,keyCertSign,cRLSign" >"$tmp/ca.log" 2>&1; then
  fail_with_log "credentials: could not generate the CA certificate" "$tmp/ca.log"
fi
cat >"$tmp/localhost.ext" <<'EOF'
basicConstraints=critical,CA:FALSE
keyUsage=critical,digitalSignature
extendedKeyUsage=serverAuth
subjectAltName=DNS:localhost,IP:127.0.0.1
EOF
if ! openssl req -newkey ec -pkeyopt ec_paramgen_curve:prime256v1 -nodes -sha256 \
  -keyout "$tmp/server.key" -out "$tmp/server.csr" -subj "/CN=localhost" \
  >"$tmp/server.log" 2>&1 ||
  ! openssl x509 -req -in "$tmp/server.csr" -CA "$tmp/ca.crt" -CAkey "$tmp/ca.key" \
    -CAcreateserial -out "$tmp/server.crt" -days 2 -sha256 \
    -extfile "$tmp/localhost.ext" >>"$tmp/server.log" 2>&1; then
  fail_with_log "credentials: could not generate the localhost server leaf certificate" \
    "$tmp/server.log"
fi
cat >"$tmp/client.ext" <<'EOF'
basicConstraints=critical,CA:FALSE
keyUsage=critical,digitalSignature
extendedKeyUsage=clientAuth
EOF
if ! openssl req -newkey ec -pkeyopt ec_paramgen_curve:prime256v1 -nodes -sha256 \
  -keyout "$tmp/client.key" -out "$tmp/client.csr" -subj "/CN=quic-interop client" \
  >"$tmp/client.log" 2>&1 ||
  ! openssl x509 -req -in "$tmp/client.csr" -CA "$tmp/ca.crt" -CAkey "$tmp/ca.key" \
    -CAcreateserial -out "$tmp/client.crt" -days 2 -sha256 \
    -extfile "$tmp/client.ext" >>"$tmp/client.log" 2>&1; then
  fail_with_log "credentials: could not generate the client identity leaf certificate" \
    "$tmp/client.log"
fi

if ! hex_a="$(openssl rand -hex 16)"; then
  fail "tokens: could not generate the random client payload"
fi
if ! hex_b="$(openssl rand -hex 16)"; then
  fail "tokens: could not generate the random server reply"
fi
client_payload="interop-client-$hex_a"
server_reply="interop-server-$hex_b"

to_hex() {
  printf '%s' "$1" | od -An -tx1 -v | tr -d ' \n'
}

if ! client_payload_hex="$(to_hex "$client_payload")"; then
  fail "tokens: could not encode the client payload as hex"
fi
if ! server_reply_hex="$(to_hex "$server_reply")"; then
  fail "tokens: could not encode the server reply as hex"
fi
printf '%s' "$server_reply" >"$tmp/expected-reply.bin"

if ! ( cd "$pkg_root" && lake build quic-interop-server ) >"$tmp/build.log" 2>&1; then
  fail_with_log "build: lake build quic-interop-server failed" "$tmp/build.log"
fi

server_bin="$pkg_root/.lake/build/bin/quic-interop-server"
if [[ ! -x "$server_bin" ]]; then
  fail "build: server executable is missing at $server_bin"
fi

QUIC_INTEROP_CA="$tmp/ca.crt" \
QUIC_INTEROP_SERVER_CERT="$tmp/server.crt" \
QUIC_INTEROP_SERVER_KEY="$tmp/server.key" \
QUIC_INTEROP_CLIENT_PAYLOAD="$client_payload" \
QUIC_INTEROP_SERVER_REPLY="$server_reply" \
  "$server_bin" >"$tmp/server.out" 2>"$tmp/server.err" &
server_pid=$!

port=""
for ((try = 1; try <= 100; try++)); do
  line="$(grep -m1 -E '^interop-server: listening 127\.0\.0\.1:' "$tmp/server.out" 2>/dev/null || true)"
  if [[ -n "$line" ]]; then
    port="${line##*:}"
    break
  fi
  if ! kill -0 "$server_pid" 2>/dev/null; then
    server_status=0
    wait "$server_pid" || server_status=$?
    server_pid=""
    printf 'interop: server: exited before readiness (exit %s)\n' "$server_status" >&2
    show_server_logs
    exit 1
  fi
  sleep 0.1
done

if [[ -z "$port" ]]; then
  printf 'interop: server: readiness line not observed within 10s\n' >&2
  if kill -0 "$server_pid" 2>/dev/null; then
    kill "$server_pid" 2>/dev/null || true
  fi
  wait "$server_pid" 2>/dev/null || true
  server_pid=""
  show_server_logs
  exit 1
fi
if [[ ! "$port" =~ ^[0-9]+$ ]] || (( 10#$port < 1 || 10#$port > 65535 )); then
  fail "server: readiness line reported an invalid port: $port"
fi

printf '%s' "$client_payload" | timeout 15 openssl s_client -quic \
  -connect "127.0.0.1:$port" \
  -alpn h3 \
  -ciphersuites TLS_AES_128_GCM_SHA256:TLS_CHACHA20_POLY1305_SHA256 \
  -CAfile "$tmp/ca.crt" \
  -servername localhost \
  -verify_hostname localhost \
  -verify_return_error \
  -cert "$tmp/client.crt" \
  -key "$tmp/client.key" \
  -brief -ign_eof >"$tmp/client.out" 2>"$tmp/client.err"
client_status=$?

if [[ "$client_status" -ne 0 ]]; then
  if [[ "$client_status" -eq 124 ]]; then
    printf 'interop: client: openssl s_client timed out after 15s\n' >&2
  else
    printf 'interop: client: openssl s_client exited %s\n' "$client_status" >&2
  fi
  if [[ -f "$tmp/client.err" ]]; then
    cat "$tmp/client.err" >&2 || true
  fi
  if [[ -f "$tmp/client.out" ]]; then
    cat "$tmp/client.out" >&2 || true
  fi
  show_server_logs
  exit 1
fi

server_exited=0
for ((try = 1; try <= 100; try++)); do
  if ! kill -0 "$server_pid" 2>/dev/null; then
    server_exited=1
    break
  fi
  sleep 0.1
done
if [[ "$server_exited" -ne 1 ]]; then
  printf 'interop: server: did not exit within 10s after the client completed\n' >&2
  if kill -0 "$server_pid" 2>/dev/null; then
    kill "$server_pid" 2>/dev/null || true
  fi
  wait "$server_pid" 2>/dev/null || true
  server_pid=""
  show_server_logs
  exit 1
fi
server_status=0
wait "$server_pid" || server_status=$?
server_pid=""
if [[ "$server_status" -ne 0 ]]; then
  printf 'interop: server: exited %s after the exchange\n' "$server_status" >&2
  show_server_logs
  exit 1
fi

error_line="$(grep -h -m1 '^interop-server: error ' "$tmp/server.err" "$tmp/server.out" 2>/dev/null || true)"
if [[ -n "$error_line" ]]; then
  printf 'interop: evidence: server reported an error: %s\n' "$error_line" >&2
  show_server_logs
  exit 1
fi

if ! grep -Fxq 'interop-server: done' "$tmp/server.out"; then
  printf 'interop: evidence: server did not report done\n' >&2
  show_server_logs
  exit 1
fi

est_line="$(grep -m1 '^interop-server: established ' "$tmp/server.out" || true)"
if [[ -z "$est_line" ]]; then
  printf 'interop: evidence: server did not report an established line\n' >&2
  show_server_logs
  exit 1
fi
est_re='^interop-server: established status=([a-z]+) handshakeComplete=(true|false) handshakeConfirmed=(true|false) datagramsSent=([0-9]+) datagramsReceived=([0-9]+) bytesSent=([0-9]+) bytesReceived=([0-9]+)$'
if [[ ! "$est_line" =~ $est_re ]]; then
  printf 'interop: evidence: malformed established line: %s\n' "$est_line" >&2
  exit 1
fi
est_status="${BASH_REMATCH[1]}"
est_handshake_complete="${BASH_REMATCH[2]}"
est_handshake_confirmed="${BASH_REMATCH[3]}"
est_datagrams_sent="${BASH_REMATCH[4]}"
est_datagrams_received="${BASH_REMATCH[5]}"
est_bytes_sent="${BASH_REMATCH[6]}"
est_bytes_received="${BASH_REMATCH[7]}"

if [[ "$est_status" != "established" ]]; then
  printf 'interop: evidence: server status was %s, expected established\n' "$est_status" >&2
  show_server_logs
  exit 1
fi
if [[ "$est_handshake_complete" != "true" ]]; then
  printf 'interop: evidence: server handshakeComplete was %s, expected true\n' \
    "$est_handshake_complete" >&2
  show_server_logs
  exit 1
fi
if ! [[ "$est_datagrams_sent" =~ ^[0-9]+$ ]] || (( 10#$est_datagrams_sent <= 0 )); then
  printf 'interop: evidence: server datagramsSent was %s, expected > 0\n' "$est_datagrams_sent" >&2
  exit 1
fi
if ! [[ "$est_datagrams_received" =~ ^[0-9]+$ ]] || (( 10#$est_datagrams_received <= 0 )); then
  printf 'interop: evidence: server datagramsReceived was %s, expected > 0\n' \
    "$est_datagrams_received" >&2
  exit 1
fi
if ! [[ "$est_bytes_sent" =~ ^[0-9]+$ ]] || (( 10#$est_bytes_sent <= 0 )); then
  printf 'interop: evidence: server bytesSent was %s, expected > 0\n' "$est_bytes_sent" >&2
  exit 1
fi
if ! [[ "$est_bytes_received" =~ ^[0-9]+$ ]] || (( 10#$est_bytes_received <= 0 )); then
  printf 'interop: evidence: server bytesReceived was %s, expected > 0\n' \
    "$est_bytes_received" >&2
  exit 1
fi

recv_line="$(grep -m1 '^interop-server: received=' "$tmp/server.out" || true)"
if [[ -z "$recv_line" ]]; then
  printf 'interop: evidence: server did not report a received line\n' >&2
  show_server_logs
  exit 1
fi
recv_re='^interop-server: received=([0-9a-f]+)$'
if [[ ! "$recv_line" =~ $recv_re ]]; then
  printf 'interop: evidence: malformed received line: %s\n' "$recv_line" >&2
  exit 1
fi
observed_payload_hex="${BASH_REMATCH[1]}"
if [[ "$observed_payload_hex" != "$client_payload_hex" ]]; then
  printf 'interop: evidence: server received %s, expected %s\n' \
    "$observed_payload_hex" "$client_payload_hex" >&2
  exit 1
fi

replied_line="$(grep -m1 '^interop-server: replied=' "$tmp/server.out" || true)"
if [[ -z "$replied_line" ]]; then
  printf 'interop: evidence: server did not report a replied line\n' >&2
  show_server_logs
  exit 1
fi
replied_re='^interop-server: replied=([0-9a-f]+)$'
if [[ ! "$replied_line" =~ $replied_re ]]; then
  printf 'interop: evidence: malformed replied line: %s\n' "$replied_line" >&2
  exit 1
fi
observed_reply_hex="${BASH_REMATCH[1]}"
if [[ "$observed_reply_hex" != "$server_reply_hex" ]]; then
  printf 'interop: evidence: server replied %s, expected %s\n' \
    "$observed_reply_hex" "$server_reply_hex" >&2
  exit 1
fi

for expected_line in \
  'CONNECTION ESTABLISHED' \
  'Protocol version: QUICv1' \
  'Verification: OK' \
  'Verified peername: localhost'; do
  if ! grep -Fxq -- "$expected_line" "$tmp/client.err"; then
    printf 'interop: evidence: client output lacks line: %s\n' "$expected_line" >&2
    if [[ -f "$tmp/client.err" ]]; then
      cat "$tmp/client.err" >&2 || true
    fi
    exit 1
  fi
done

if ! cmp -s "$tmp/client.out" "$tmp/expected-reply.bin"; then
  observed_client_hex="$(od -An -tx1 -v "$tmp/client.out" | tr -d ' \n' || true)"
  printf 'interop: evidence: client received bytes do not match the server reply: expected %s, observed %s\n' \
    "$server_reply_hex" "$observed_client_hex" >&2
  exit 1
fi

client_bytes=$(( ${#client_payload_hex} / 2 ))
server_bytes=$(( ${#server_reply_hex} / 2 ))
printf 'interop: ok client->server=%d bytes server->client=%d bytes\n' \
  "$client_bytes" "$server_bytes"
exit 0
