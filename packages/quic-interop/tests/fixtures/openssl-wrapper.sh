#!/usr/bin/env bash
#
# OpenSSL delegation wrapper for the quic-interop contract tests.
#
# Requires an explicit environment naming the real OpenSSL binary, the wrapper mode, the
# structured invocation log, and the stream capture directory. Never falls back to an ambient
# `openssl` on PATH. Every invocation delegates to the real binary with stdin, stdout, stderr,
# and exit status preserved; s_client streams are captured and logged.
#
# Modes:
#   observe         delegate unchanged
#   bad-ca          delegate s_client invocations with -CAfile rewritten to the untrusted CA
#   tamper-reply    delegate s_client invocations, then alter one byte of a successful client's
#                   replayed stdout while preserving stderr and the real exit status
#   pause-s-client  for s_client invocations carrying -connect, write its PID into the explicit
#                   pause-entered path and wait boundedly for the explicit pause-release path
#                   before delegating unchanged

set -u -o pipefail

fail() {
  printf 'openssl-wrapper: %s\n' "$*" >&2
  exit 2
}

real_openssl="${QUIC_INTEROP_REAL_OPENSSL:-}"
mode="${QUIC_INTEROP_WRAPPER_MODE:-}"
log_file="${QUIC_INTEROP_WRAPPER_LOG:-}"
capture_dir="${QUIC_INTEROP_CONTRACT_CAPTURE_DIR:-}"

[[ -n "$real_openssl" ]] ||
  fail "required environment variable QUIC_INTEROP_REAL_OPENSSL is missing or empty"
[[ -n "$mode" ]] ||
  fail "required environment variable QUIC_INTEROP_WRAPPER_MODE is missing or empty"
[[ -n "$log_file" ]] ||
  fail "required environment variable QUIC_INTEROP_WRAPPER_LOG is missing or empty"
[[ -n "$capture_dir" ]] ||
  fail "required environment variable QUIC_INTEROP_CONTRACT_CAPTURE_DIR is missing or empty"

case "$mode" in
  observe | bad-ca | tamper-reply | pause-s-client) ;;
  *) fail "invalid QUIC_INTEROP_WRAPPER_MODE: $mode" ;;
esac

[[ -x "$real_openssl" ]] || fail "QUIC_INTEROP_REAL_OPENSSL is not executable: $real_openssl"
[[ -d "$capture_dir" ]] ||
  fail "QUIC_INTEROP_CONTRACT_CAPTURE_DIR is not a directory: $capture_dir"

bad_ca=""
if [[ "$mode" == "bad-ca" ]]; then
  bad_ca="${QUIC_INTEROP_WRAPPER_BAD_CA:-}"
  [[ -n "$bad_ca" ]] ||
    fail "required environment variable QUIC_INTEROP_WRAPPER_BAD_CA is missing or empty for bad-ca mode"
fi

pause_entered=""
pause_release=""
if [[ "$mode" == "pause-s-client" ]]; then
  pause_entered="${QUIC_INTEROP_WRAPPER_PAUSE_ENTERED:-}"
  pause_release="${QUIC_INTEROP_WRAPPER_PAUSE_RELEASE:-}"
  [[ -n "$pause_entered" ]] ||
    fail "required environment variable QUIC_INTEROP_WRAPPER_PAUSE_ENTERED is missing or empty for pause-s-client mode"
  [[ -n "$pause_release" ]] ||
    fail "required environment variable QUIC_INTEROP_WRAPPER_PAUSE_RELEASE is missing or empty for pause-s-client mode"
  command -v sleep >/dev/null 2>&1 || fail "sleep is not on PATH"
fi

command -v od >/dev/null 2>&1 || fail "od is not on PATH"
command -v tr >/dev/null 2>&1 || fail "tr is not on PATH"
command -v cat >/dev/null 2>&1 || fail "cat is not on PATH"
command -v tail >/dev/null 2>&1 || fail "tail is not on PATH"

hex_encode() {
  printf '%s' "$1" | od -An -tx1 -v | tr -d ' \n'
}

append_log() {
  printf '%s\n' "$1" >> "$log_file" || fail "could not append to $log_file"
}

args=("$@")
cmd="${args[0]:-}"
id="$$"

if [[ "$mode" == "bad-ca" && "$cmd" == "s_client" ]]; then
  rewritten=()
  i=0
  while (( i < ${#args[@]} )); do
    if [[ "${args[i]}" == "-CAfile" ]] && (( i + 1 < ${#args[@]} )); then
      rewritten+=("-CAfile" "$bad_ca")
      i=$((i + 2))
    else
      rewritten+=("${args[i]}")
      i=$((i + 1))
    fi
  done
  args=("${rewritten[@]}")
fi

append_log "BEGIN id=$id mode=$mode cmd_hex=$(hex_encode "$cmd")"
for arg in "${args[@]}"; do
  append_log "ARG id=$id hex=$(hex_encode "$arg")"
done

if [[ "$cmd" != "s_client" ]]; then
  "$real_openssl" "${args[@]}"
  status=$?
  append_log "END id=$id status=$status tamper=no"
  exit "$status"
fi

stdin_name="s_client-${id}.in"
stdout_name="s_client-${id}.out"
stderr_name="s_client-${id}.err"
stdin_file="$capture_dir/$stdin_name"
stdout_file="$capture_dir/$stdout_name"
stderr_file="$capture_dir/$stderr_name"

is_help=no
for arg in "${args[@]}"; do
  if [[ "$arg" == "-help" ]]; then
    is_help=yes
    break
  fi
done
if [[ "$is_help" == "yes" ]]; then
  : > "$stdin_file" || fail "could not create $stdin_file"
else
  cat > "$stdin_file" || fail "could not capture s_client stdin"
fi

append_log "STREAMS id=$id stdin=$stdin_name stdout=$stdout_name stderr=$stderr_name"

if [[ "$mode" == "pause-s-client" && "$is_help" == "no" ]]; then
  has_connect=no
  for arg in "${args[@]}"; do
    if [[ "$arg" == "-connect" ]]; then
      has_connect=yes
      break
    fi
  done
  if [[ "$has_connect" == "yes" ]]; then
    printf '%s\n' "$$" > "$pause_entered" || fail "could not create $pause_entered"
    released=no
    for ((pause_try = 0; pause_try < 150; pause_try++)); do
      if [[ -e "$pause_release" ]]; then
        released=yes
        break
      fi
      sleep 0.1
    done
    [[ "$released" == "yes" ]] ||
      fail "timed out waiting for $pause_release"
  fi
fi

"$real_openssl" "${args[@]}" < "$stdin_file" > "$stdout_file" 2> "$stderr_file"
status=$?

tamper=no
replay_stdout="$stdout_file"
if [[ "$mode" == "tamper-reply" && "$status" -eq 0 ]]; then
  tamper=yes
  tampered_file="$capture_dir/s_client-${id}.tampered"
  if [[ -s "$stdout_file" ]]; then
    first_hex="$(od -An -tx1 -N1 "$stdout_file" | tr -d ' \n')"
    first_value=$((16#$first_hex))
    changed_value=$((first_value ^ 1))
    printf -v changed_hex '%02x' "$changed_value"
    printf -v changed_byte '%b' "\\x$changed_hex"
    { printf '%s' "$changed_byte"; tail -c +2 "$stdout_file"; } > "$tampered_file" ||
      fail "could not write tampered stdout capture"
  else
    printf '\001' > "$tampered_file" || fail "could not write tampered stdout capture"
  fi
  replay_stdout="$tampered_file"
  append_log "TAMPER id=$id status=$status changed=yes"
fi

cat "$replay_stdout" || true
cat "$stderr_file" >&2 || true
append_log "END id=$id status=$status tamper=$tamper"
exit "$status"
