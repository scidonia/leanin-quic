#!/usr/bin/env bash
#
# Behavior check driver for the independent OpenSSL QUIC peer interop contract.
#
# Usage:
#   bash packages/quic-interop/tests/interop-contract.sh --scenario IX1..IX6
#
# Each scenario builds its own temporary state outside the repository, drives the subject at
# its external boundary, and removes its temporary state on exit. Exit status is 0 only when
# every assertion for the selected scenario passes; otherwise nonzero with a diagnostic on
# stderr.

set -u -o pipefail

script_dir="$(CDPATH='' cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)" || {
  printf 'interop-contract: cannot resolve the script directory\n' >&2
  exit 2
}
pkg_dir="$(CDPATH='' cd -- "$script_dir/.." && pwd)" || {
  printf 'interop-contract: cannot resolve the package directory\n' >&2
  exit 2
}
repo_root="$(CDPATH='' cd -- "$pkg_dir/../.." && pwd)" || {
  printf 'interop-contract: cannot resolve the repository root\n' >&2
  exit 2
}
interop_sh="$pkg_dir/interop.sh"
wrapper_fixture="$script_dir/fixtures/openssl-wrapper.sh"
server_bin="$pkg_dir/.lake/build/bin/quic-interop-server"
base_rev="3d16d1e7fdbabd0e97940c78b7fde31b7bb91793"

success_re='^interop: ok client->server=([0-9]+) bytes server->client=([0-9]+) bytes$'
control_success_line='interop: ok client->server=47 bytes server->client=47 bytes'
verify_failure_re='certificate verify failed|verify error:'

scenario=""
usage() {
  printf 'usage: interop-contract.sh --scenario <IX1|IX2|IX3|IX4|IX5|IX6>\n' >&2
  exit 2
}
while [[ "$#" -gt 0 ]]; do
  case "$1" in
    --scenario)
      [[ "$#" -ge 2 ]] || usage
      scenario="$2"
      shift 2
      ;;
    -h | --help)
      usage
      ;;
    *)
      printf 'interop-contract: unknown argument: %s\n' "$1" >&2
      usage
      ;;
  esac
done
[[ -n "$scenario" ]] || usage
case "$scenario" in
  IX1 | IX2 | IX3 | IX4 | IX5 | IX6) ;;
  *)
    printf 'interop-contract: unknown scenario: %s\n' "$scenario" >&2
    usage
    ;;
esac

tmp=""
bg_pid=""
bg_wrapper_pid=""
ix6_failures=()
cleanup() {
  local status=$?
  trap - EXIT INT TERM
  if [[ -n "${bg_wrapper_pid:-}" ]]; then
    kill -TERM "$bg_wrapper_pid" 2>/dev/null || true
    bg_wrapper_pid=""
  fi
  if [[ -n "${bg_pid:-}" ]]; then
    if kill -0 "$bg_pid" 2>/dev/null; then
      kill -TERM "$bg_pid" 2>/dev/null || true
    fi
    wait "$bg_pid" 2>/dev/null || true
    bg_pid=""
  fi
  if [[ -n "${tmp:-}" && -d "$tmp" ]]; then
    rm -rf "$tmp" || true
  fi
  exit "$status"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

fail() {
  printf '%s: FAIL: %s\n' "$scenario" "$*" >&2
  exit 1
}

require_tools() {
  local tool
  for tool in "$@"; do
    command -v "$tool" >/dev/null 2>&1 || fail "prerequisite: $tool is not on PATH"
  done
}

make_tmp() {
  tmp="$(mktemp -d "${TMPDIR:-/tmp}/quic-interop-contract.XXXXXX")" ||
    fail "could not create a temporary directory"
  case "$tmp" in
    "$repo_root" | "$repo_root"/*)
      fail "temporary directory resolved inside the repository: $tmp"
      ;;
  esac
}

hex_decode() {
  local hex=$1 i byte out=""
  for ((i = 0; i < ${#hex}; i += 2)); do
    printf -v byte '%b' "\\x${hex:i:2}"
    out+="$byte"
  done
  printf '%s' "$out"
}

has_arg() {
  local needle=$1
  shift
  local arg
  for arg in "$@"; do
    if [[ "$arg" == "$needle" ]]; then
      return 0
    fi
  done
  return 1
}

arg_value() {
  local needle=$1
  shift
  local -a argv=("$@")
  local i
  for ((i = 0; i < ${#argv[@]}; i++)); do
    if [[ "${argv[i]}" == "$needle" ]]; then
      if (( i + 1 < ${#argv[@]} )); then
        printf '%s' "${argv[i + 1]}"
        return 0
      fi
      return 1
    fi
  done
  return 1
}

success_detector() {
  printf '%s\n' "$1" | grep -Eq "$success_re"
}

assert_no_success_line() {
  local out_file=$1
  success_detector "$control_success_line" ||
    fail "success-line detector did not match the control success line"
  if grep -Eq "$success_re" "$out_file"; then
    fail "stdout contained an interop success line"
  fi
}

resolve_real_openssl() {
  local found
  found="$(command -v openssl)" || fail "prerequisite: openssl is not on PATH"
  [[ -n "$found" ]] || fail "prerequisite: openssl is not on PATH"
  if command -v readlink >/dev/null 2>&1; then
    real_openssl="$(readlink -f "$found")" || real_openssl="$found"
  else
    real_openssl="$found"
  fi
  [[ -x "$real_openssl" ]] || fail "resolved OpenSSL binary is not executable: $real_openssl"
}

setup_cleanup_probe() {
  script_tmp="$tmp/script-tmp"
  mkdir -p "$script_tmp" || fail "could not create the controlled TMPDIR"
  cleanup_probe="$script_tmp/quic-interop.DETECTOR"
  mkdir "$cleanup_probe" || fail "could not create the cleanup probe directory"
  local matches
  matches="$(find "$script_tmp" -maxdepth 1 -name 'quic-interop.*' -print)"
  printf '%s\n' "$matches" | grep -Fqx -- "$cleanup_probe" ||
    fail "cleanup detector did not match the probe directory $cleanup_probe"
  rm -rf "$cleanup_probe" || fail "could not remove the cleanup probe directory"
  matches="$(find "$script_tmp" -maxdepth 1 -name 'quic-interop.*' -print)"
  [[ -z "$matches" ]] || fail "cleanup detector still matched after removing the probe: $matches"
}

check_cleanup() {
  local leftover
  leftover="$(find "$script_tmp" -maxdepth 1 -name 'quic-interop.*' -print)"
  [[ -z "$leftover" ]] || fail "cleanup: temporary entry left in TMPDIR: $leftover"
}

setup_wrapper_dir() {
  [[ -x "$wrapper_fixture" ]] ||
    fail "prerequisite: wrapper fixture is not executable: $wrapper_fixture"
  wrapper_dir="$tmp/wrapper-bin"
  mkdir -p "$wrapper_dir" || fail "could not create the wrapper directory"
  ln -s "$wrapper_fixture" "$wrapper_dir/openssl" || fail "could not link the wrapper fixture"
}

run_wrapper_control() {
  local control_mode=$1
  local control_bad_ca=$2
  local control_dir="$tmp/control"
  rm -rf "$control_dir"
  mkdir -p "$control_dir/capture" || fail "could not create the control capture directory"
  local control_log="$control_dir/wrapper.log"
  local control_capture="$control_dir/capture"
  local real_version_out="$control_dir/real-version.out"
  local wrapper_version_out="$control_dir/wrapper-version.out"

  local real_status=0
  "$real_openssl" version >"$real_version_out" 2>"$control_dir/real-version.err" ||
    real_status=$?
  [[ "$real_status" -eq 0 ]] || fail "real openssl version exited $real_status"

  local -a env_cmd=(env PATH="$PATH"
    QUIC_INTEROP_REAL_OPENSSL="$real_openssl"
    QUIC_INTEROP_WRAPPER_MODE="$control_mode"
    QUIC_INTEROP_WRAPPER_LOG="$control_log"
    QUIC_INTEROP_CONTRACT_CAPTURE_DIR="$control_capture")
  if [[ "$control_mode" == "bad-ca" ]]; then
    env_cmd+=(QUIC_INTEROP_WRAPPER_BAD_CA="$control_bad_ca")
  fi
  if [[ "$control_mode" == "pause-s-client" ]]; then
    env_cmd+=(QUIC_INTEROP_WRAPPER_PAUSE_ENTERED="$control_dir/pause-entered"
      QUIC_INTEROP_WRAPPER_PAUSE_RELEASE="$control_dir/pause-release")
  fi

  local wrapper_status=0
  "${env_cmd[@]}" "$wrapper_dir/openssl" version \
    >"$wrapper_version_out" 2>"$control_dir/wrapper-version.err" || wrapper_status=$?
  [[ "$wrapper_status" -eq 0 ]] || fail "wrapper openssl version exited $wrapper_status"
  cmp -s "$real_version_out" "$wrapper_version_out" ||
    fail "wrapper openssl version output differs from the real openssl version output"
  grep -Fq 'OpenSSL 3.5.8' "$wrapper_version_out" ||
    fail "wrapper openssl version output lacks OpenSSL 3.5.8"

  local help_out="$control_dir/s-client-help.out"
  local help_status=0
  "${env_cmd[@]}" "$wrapper_dir/openssl" s_client -help >"$help_out" 2>&1 || help_status=$?
  [[ "$help_status" -eq 0 ]] || fail "wrapper s_client -help exited $help_status"
  grep -Fq -- '-quic' "$help_out" ||
    fail "wrapper s_client -help output lacks -quic"
}

run_interop_wrapper() {
  local mode=$1
  local log_file=$2
  local capture_dir=$3
  local bad_ca=$4
  local out_file=$5
  local err_file=$6
  mkdir -p "$capture_dir" || fail "could not create the capture directory"
  local -a env_cmd=(env PATH="$wrapper_dir:$PATH" TMPDIR="$script_tmp"
    QUIC_INTEROP_REAL_OPENSSL="$real_openssl"
    QUIC_INTEROP_WRAPPER_MODE="$mode"
    QUIC_INTEROP_WRAPPER_LOG="$log_file"
    QUIC_INTEROP_CONTRACT_CAPTURE_DIR="$capture_dir")
  if [[ "$mode" == "bad-ca" ]]; then
    env_cmd+=(QUIC_INTEROP_WRAPPER_BAD_CA="$bad_ca")
  fi
  local status=0
  "${env_cmd[@]}" timeout 120 bash "$interop_sh" >"$out_file" 2>"$err_file" || status=$?
  return "$status"
}

wait_for_path() {
  local path=$1
  local max_tries=$2
  local i
  for ((i = 0; i < max_tries; i++)); do
    if [[ -e "$path" ]]; then
      return 0
    fi
    sleep 0.1
  done
  return 1
}

show_interop_diagnostics() {
  local out_file=$1
  local err_file=$2
  printf '%s\n' '--- interop stdout ---' >&2
  cat "$out_file" >&2 || true
  printf '%s\n' '--- interop stderr ---' >&2
  cat "$err_file" >&2 || true
}

parse_s_client_connect() {
  local log_file=$1
  sc_count=0
  sc_id=""
  sc_mode=""
  sc_status=""
  sc_tamper=""
  sc_stdin_name=""
  sc_stdout_name=""
  sc_stderr_name=""
  sc_args=()
  sc_tamper_record=no
  sc_tamper_status=""

  local cur_id="" cur_mode="" cur_cmd_hex=""
  local cur_args=() cur_in="" cur_out="" cur_err=""
  local cur_tamper_record=no cur_tamper_status=""
  local line keyword f2 f3 f4 f5 hex cmd end_status end_tamper

  while IFS= read -r line || [[ -n "$line" ]]; do
    keyword=""
    f2=""
    f3=""
    f4=""
    f5=""
    read -r keyword f2 f3 f4 f5 <<< "$line"
    case "$keyword" in
      BEGIN)
        cur_id="${f2#id=}"
        cur_mode="${f3#mode=}"
        cur_cmd_hex="${f4#cmd_hex=}"
        cur_args=()
        cur_in=""
        cur_out=""
        cur_err=""
        cur_tamper_record=no
        cur_tamper_status=""
        ;;
      ARG)
        hex="${f3#hex=}"
        cur_args+=("$(hex_decode "$hex")")
        ;;
      STREAMS)
        cur_in="${f3#stdin=}"
        cur_out="${f4#stdout=}"
        cur_err="${f5#stderr=}"
        ;;
      TAMPER)
        cur_tamper_record=yes
        cur_tamper_status="${f3#status=}"
        ;;
      END)
        end_status="${f3#status=}"
        end_tamper="${f4#tamper=}"
        cmd="$(hex_decode "$cur_cmd_hex")"
        if [[ "$cmd" == "s_client" ]] && has_arg "-connect" "${cur_args[@]}"; then
          sc_count=$((sc_count + 1))
          if [[ "$sc_count" -eq 1 ]]; then
            sc_id="$cur_id"
            sc_mode="$cur_mode"
            sc_status="$end_status"
            sc_tamper="$end_tamper"
            sc_stdin_name="$cur_in"
            sc_stdout_name="$cur_out"
            sc_stderr_name="$cur_err"
            sc_args=("${cur_args[@]}")
            sc_tamper_record="$cur_tamper_record"
            sc_tamper_status="$cur_tamper_status"
          fi
        fi
        ;;
    esac
  done < "$log_file"
}

require_single_s_client_connect() {
  local log_file=$1
  parse_s_client_connect "$log_file"
  [[ "$sc_count" -eq 1 ]] ||
    fail "expected exactly one s_client invocation with -connect in $log_file, observed $sc_count"
  [[ -n "$sc_stdin_name" && -n "$sc_stdout_name" && -n "$sc_stderr_name" ]] ||
    fail "wrapper log did not record captured streams for the s_client invocation"
}

scenario_IX1() {
  require_tools env mktemp timeout find grep sed wc od tr cmp rm mkdir ln cat readlink
  resolve_real_openssl
  make_tmp
  setup_cleanup_probe
  setup_wrapper_dir
  run_wrapper_control observe ""

  local wrapper_log="$tmp/wrapper.log"
  local capture_dir="$tmp/capture"
  local out_file="$tmp/interop.out"
  local err_file="$tmp/interop.err"
  local status=0
  run_interop_wrapper observe "$wrapper_log" "$capture_dir" "" "$out_file" "$err_file" ||
    status=$?
  if [[ "$status" -ne 0 ]]; then
    show_interop_diagnostics "$out_file" "$err_file"
    fail "interop.sh exited $status"
  fi

  local -a success_lines=()
  mapfile -t success_lines < <(grep -E "$success_re" "$out_file" || true)
  [[ "${#success_lines[@]}" -eq 1 ]] ||
    fail "expected exactly one success line in stdout, observed ${#success_lines[@]}"
  local success_line="${success_lines[0]}"
  [[ "$success_line" =~ $success_re ]] || fail "malformed success line: $success_line"
  local n_client="${BASH_REMATCH[1]}"
  local n_server="${BASH_REMATCH[2]}"
  [[ "$n_client" =~ ^[0-9]+$ && "$n_server" =~ ^[0-9]+$ ]] ||
    fail "success-line byte counts are not integers: $success_line"
  (( 10#$n_client > 0 )) || fail "success-line client->server count was not positive: $n_client"
  (( 10#$n_server > 0 )) || fail "success-line server->client count was not positive: $n_server"

  grep -Eq '^interop: openssl peer: OpenSSL 3\.5\.8 ' "$err_file" ||
    fail "stderr lacks the real OpenSSL 3.5.8 peer version line"

  local refuse_out="$tmp/refuse.out"
  local refuse_err="$tmp/refuse.err"
  local refuse_status=0
  env -i PATH="$PATH" "$wrapper_dir/openssl" version >"$refuse_out" 2>"$refuse_err" ||
    refuse_status=$?
  [[ "$refuse_status" -ne 0 ]] || fail "wrapper exited 0 with missing explicit environment"
  [[ ! -s "$refuse_out" ]] || fail "wrapper wrote stdout with missing explicit environment"
  grep -q 'required environment variable' "$refuse_err" ||
    fail "wrapper did not report the missing explicit environment variable"

  require_single_s_client_connect "$wrapper_log"
  [[ "$sc_mode" == "observe" ]] || fail "s_client wrapper mode was $sc_mode, expected observe"
  [[ "$sc_status" == "0" ]] || fail "recorded real s_client exit status was $sc_status, expected 0"
  has_arg "-quic" "${sc_args[@]}" || fail "s_client argv lacks -quic"
  local alpn=""
  alpn="$(arg_value "-alpn" "${sc_args[@]}")" || fail "s_client argv lacks -alpn"
  [[ "$alpn" == "h3" ]] || fail "s_client -alpn value was '$alpn', expected h3"
  local connect=""
  connect="$(arg_value "-connect" "${sc_args[@]}")" || fail "s_client argv lacks -connect"
  [[ "$connect" =~ ^127\.0\.0\.1:([0-9]+)$ ]] ||
    fail "s_client -connect value '$connect' is not 127.0.0.1:<port>"
  local port="${BASH_REMATCH[1]}"
  (( 10#$port >= 1 && 10#$port <= 65535 )) ||
    fail "s_client -connect port is out of range: $port"
  has_arg "-CAfile" "${sc_args[@]}" || fail "s_client argv lacks -CAfile"
  has_arg "-cert" "${sc_args[@]}" || fail "s_client argv lacks -cert"
  has_arg "-key" "${sc_args[@]}" || fail "s_client argv lacks -key"
  has_arg "-verify_return_error" "${sc_args[@]}" || fail "s_client argv lacks -verify_return_error"

  local cap_in="$capture_dir/$sc_stdin_name"
  local cap_out="$capture_dir/$sc_stdout_name"
  local cap_err="$capture_dir/$sc_stderr_name"
  [[ -f "$cap_in" && -f "$cap_out" && -f "$cap_err" ]] ||
    fail "captured s_client streams are missing"
  [[ -s "$cap_in" ]] || fail "captured s_client stdin is empty"
  [[ -s "$cap_out" ]] || fail "captured s_client stdout is empty"
  local in_len out_len
  in_len="$(wc -c < "$cap_in" | tr -d '[:space:]')"
  out_len="$(wc -c < "$cap_out" | tr -d '[:space:]')"
  [[ "$in_len" -eq "$n_client" ]] ||
    fail "captured s_client stdin length $in_len does not equal success-line client->server count $n_client"
  [[ "$out_len" -eq "$n_server" ]] ||
    fail "captured s_client stdout length $out_len does not equal success-line server->client count $n_server"
  local expected_line
  for expected_line in \
    'CONNECTION ESTABLISHED' \
    'Protocol version: QUICv1' \
    'Verification: OK' \
    'Verified peername: localhost'; do
    grep -Fxq -- "$expected_line" "$cap_err" ||
      fail "captured s_client stderr lacks exact line: $expected_line"
  done

  check_cleanup
}

scenario_IX2() {
  require_tools env mktemp timeout find grep sed rm mkdir ln bash readlink
  make_tmp
  setup_cleanup_probe

  local tools_spec
  tools_spec="$(sed -n 's/^required_tools=(\(.*\))$/\1/p' "$interop_sh")"
  [[ -n "$tools_spec" ]] || fail "could not read required_tools from $interop_sh"
  local -a required_tools=()
  read -r -a required_tools <<< "$tools_spec"
  printf '%s\n' "${required_tools[@]}" | grep -Fxq openssl ||
    fail "interop.sh required_tools does not list openssl"

  local bin="$tmp/bin"
  mkdir -p "$bin" || fail "could not create the minimal PATH directory"
  local tool tool_path resolved
  for tool in "${required_tools[@]}"; do
    if [[ "$tool" == "openssl" ]]; then
      continue
    fi
    tool_path="$(command -v "$tool")" || fail "prerequisite: $tool is not on PATH"
    [[ -n "$tool_path" && -x "$tool_path" ]] ||
      fail "prerequisite: resolved $tool is not executable: $tool_path"
    resolved="$(readlink -f "$tool_path" 2>/dev/null || printf '%s' "$tool_path")"
    ln -s "$resolved" "$bin/$tool" || fail "could not link $tool into the minimal PATH"
  done
  [[ ! -e "$bin/openssl" ]] || fail "minimal PATH fixture unexpectedly contains openssl"

  local probe_out probe_status
  probe_out="$(env -i PATH="$bin" "$bin/bash" -c 'command -v openssl' 2>&1)"
  probe_status=$?
  [[ "$probe_status" -ne 0 && -z "$probe_out" ]] ||
    fail "minimal PATH fixture resolves openssl: $probe_out"
  probe_out="$(env -i PATH="$bin" "$bin/bash" -c 'command -v bash' 2>&1)"
  probe_status=$?
  [[ "$probe_status" -eq 0 && -n "$probe_out" ]] ||
    fail "minimal PATH fixture does not resolve bash"

  local out_file="$tmp/interop.out"
  local err_file="$tmp/interop.err"
  local status=0
  env -i PATH="$bin" TMPDIR="$script_tmp" timeout 30 bash "$interop_sh" \
    >"$out_file" 2>"$err_file" || status=$?
  if [[ "$status" -eq 0 ]]; then
    fail "interop.sh exited 0 without an OpenSSL peer on PATH"
  fi
  grep -Fxq 'interop: prerequisites: openssl is not on PATH' "$err_file" ||
    fail "stderr lacks the exact prerequisite diagnostic for a missing openssl"
  assert_no_success_line "$out_file"
  check_cleanup
}

scenario_IX3() {
  require_tools env mktemp timeout find grep sed od tr cmp rm mkdir ln cat readlink
  resolve_real_openssl
  make_tmp
  setup_cleanup_probe
  setup_wrapper_dir

  local bad_ca="$tmp/untrusted-ca.crt"
  local bad_key="$tmp/untrusted-ca.key"
  local ca_log="$tmp/untrusted-ca.log"
  if ! "$real_openssl" req -x509 -newkey ec -pkeyopt ec_paramgen_curve:prime256v1 -nodes \
    -sha256 -keyout "$bad_key" -out "$bad_ca" -days 2 \
    -subj "/CN=untrusted interop test CA" \
    -addext "basicConstraints=critical,CA:TRUE" \
    -addext "keyUsage=critical,keyCertSign,cRLSign" >"$ca_log" 2>&1; then
    cat "$ca_log" >&2 || true
    fail "could not generate the untrusted CA certificate"
  fi
  run_wrapper_control bad-ca "$bad_ca"

  local wrapper_log="$tmp/wrapper.log"
  local capture_dir="$tmp/capture"
  local out_file="$tmp/interop.out"
  local err_file="$tmp/interop.err"
  local status=0
  run_interop_wrapper bad-ca "$wrapper_log" "$capture_dir" "$bad_ca" "$out_file" "$err_file" ||
    status=$?
  if [[ "$status" -eq 0 ]]; then
    show_interop_diagnostics "$out_file" "$err_file"
    fail "interop.sh exited 0 with an untrusted trust anchor"
  fi

  grep -Eq '^interop: client: openssl s_client exited [1-9][0-9]*$' "$err_file" ||
    fail "stderr lacks the client stage diagnostic for a failed s_client"
  grep -Eqi "$verify_failure_re" "$err_file" ||
    fail "stderr lacks a real OpenSSL verification failure indicator"
  assert_no_success_line "$out_file"

  require_single_s_client_connect "$wrapper_log"
  [[ "$sc_mode" == "bad-ca" ]] || fail "s_client wrapper mode was $sc_mode, expected bad-ca"
  has_arg "-quic" "${sc_args[@]}" || fail "s_client argv lacks -quic"
  local alpn=""
  alpn="$(arg_value "-alpn" "${sc_args[@]}")" || fail "s_client argv lacks -alpn"
  [[ "$alpn" == "h3" ]] || fail "s_client -alpn value was '$alpn', expected h3"
  local ca_arg=""
  ca_arg="$(arg_value "-CAfile" "${sc_args[@]}")" || fail "s_client argv lacks -CAfile"
  [[ "$ca_arg" == "$bad_ca" ]] ||
    fail "s_client -CAfile value was '$ca_arg', expected untrusted CA '$bad_ca'"
  [[ "$sc_status" =~ ^[1-9][0-9]*$ ]] ||
    fail "recorded real s_client exit status '$sc_status' was not nonzero"

  local cap_err="$capture_dir/$sc_stderr_name"
  [[ -f "$cap_err" ]] || fail "captured s_client stderr is missing"
  grep -Eqi "$verify_failure_re" "$cap_err" ||
    fail "captured real s_client stderr lacks a verification failure indicator"
  check_cleanup
}

scenario_IX4() {
  require_tools env mktemp timeout find grep sed od tr cmp rm mkdir ln cat readlink
  resolve_real_openssl
  make_tmp
  setup_cleanup_probe
  setup_wrapper_dir
  run_wrapper_control observe ""

  local wrapper_log="$tmp/wrapper.log"
  local capture_dir="$tmp/capture"
  local out_file="$tmp/interop.out"
  local err_file="$tmp/interop.err"
  local status=0
  run_interop_wrapper tamper-reply "$wrapper_log" "$capture_dir" "" "$out_file" "$err_file" ||
    status=$?
  if [[ "$status" -eq 0 ]]; then
    show_interop_diagnostics "$out_file" "$err_file"
    fail "interop.sh exited 0 with a tampered client reply stream"
  fi

  grep -Eq '^interop: evidence: client received bytes do not match the server reply:' "$err_file" ||
    fail "stderr lacks the byte-evidence mismatch diagnostic"
  assert_no_success_line "$out_file"

  require_single_s_client_connect "$wrapper_log"
  [[ "$sc_mode" == "tamper-reply" ]] ||
    fail "s_client wrapper mode was $sc_mode, expected tamper-reply"
  [[ "$sc_status" == "0" ]] || fail "recorded real s_client exit status was $sc_status, expected 0"
  [[ "$sc_tamper" == "yes" ]] || fail "wrapper log did not record that stdout was tampered"
  [[ "$sc_tamper_record" == "yes" ]] ||
    fail "wrapper log lacks a TAMPER record for the s_client invocation"
  [[ "$sc_tamper_status" == "0" ]] ||
    fail "TAMPER record status was '$sc_tamper_status', expected 0"

  local cap_err="$capture_dir/$sc_stderr_name"
  [[ -f "$cap_err" ]] || fail "captured s_client stderr is missing"
  local expected_line
  for expected_line in \
    'CONNECTION ESTABLISHED' \
    'Protocol version: QUICv1' \
    'Verification: OK' \
    'Verified peername: localhost'; do
    grep -Fxq -- "$expected_line" "$cap_err" ||
      fail "captured s_client stderr lacks exact line: $expected_line"
  done
  check_cleanup
}

expect_grep_exit1() {
  local label=$1
  shift
  local output="" gstatus=0
  output="$(grep "$@" 2>&1)"
  gstatus=$?
  if [[ "$gstatus" -eq 0 ]]; then
    fail "$label matched: $output"
  fi
  if [[ "$gstatus" -ne 1 ]]; then
    fail "$label could not run (exit $gstatus): $output"
  fi
  [[ -z "$output" ]] || fail "$label produced output with grep exit 1: $output"
}

scenario_IX5() {
  require_tools git grep mktemp sed rm mkdir tail cat
  cd "$repo_root" || fail "cannot change to repository root"
  make_tmp

  [[ -x packages/quic-interop/interop.sh ]] ||
    fail "packages/quic-interop/interop.sh is missing or not executable"
  [[ -f packages/quic-interop/lakefile.lean ]] ||
    fail "packages/quic-interop/lakefile.lean is missing"

  grep -Fq 'packages/leanin-quic' lakefile.lean ||
    fail "lakefile.lean does not name packages/leanin-quic"

  local -a root_pkg_tokens=()
  mapfile -t root_pkg_tokens < <(grep -oE 'packages/[A-Za-z0-9][A-Za-z0-9_.-]*' lakefile.lean || true)
  [[ "${#root_pkg_tokens[@]}" -gt 0 ]] ||
    fail "lakefile.lean has no packages/<name> path token"
  local token
  for token in "${root_pkg_tokens[@]}"; do
    [[ "$token" == "packages/leanin-quic" ]] ||
      fail "lakefile.lean names another package path: $token"
  done
  printf '%s\n' 'The package lives under `packages/probe-pkg`.' > "$tmp/pkg-token-probe.lean"
  local probe_tokens=""
  probe_tokens="$(grep -oE 'packages/[A-Za-z0-9][A-Za-z0-9_.-]*' "$tmp/pkg-token-probe.lean" || true)"
  [[ "$probe_tokens" == "packages/probe-pkg" ]] ||
    fail "control failed: packages/<name> token detector did not report packages/probe-pkg"
  rm -f "$tmp/pkg-token-probe.lean" || fail "could not remove the package-token probe file"

  sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' lakefile.lean |
    grep -Fxq 'package quic where' ||
    fail "lakefile.lean does not declare package quic where"
  sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' lakefile.lean |
    grep -Fxq 'version := v!"0.1.0"' ||
    fail "lakefile.lean does not declare version := v!\"0.1.0\""
  sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' lakefile.lean |
    grep -Fxq 'description := "A pure, FFI-free QUIC protocol core for Lean 4; the LeanIn carrier is the separate package leanin-quic."' ||
    fail "lakefile.lean does not keep the package description"
  sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' lakefile.lean |
    grep -Fxq 'keywords := #["quic", "transport", "leanin"]' ||
    fail "lakefile.lean does not keep the package keywords"
  sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' lakefile.lean |
    grep -Fxq 'license := "Apache-2.0"' ||
    fail "lakefile.lean does not declare license := \"Apache-2.0\""
  sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' lakefile.lean |
    grep -Fxq 'licenseFiles := #["LICENSE", "NOTICE"]' ||
    fail "lakefile.lean does not declare licenseFiles := #[\"LICENSE\", \"NOTICE\"]"
  sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' lakefile.lean |
    grep -Fxq 'fixedToolchain := true' ||
    fail "lakefile.lean does not set fixedToolchain := true"
  grep -Eq '^[[:space:]]*lean_lib Quic([[:space:]]|$)' lakefile.lean ||
    fail "lakefile.lean does not declare lean_lib Quic"
  grep -Eq '^[[:space:]]*lean_lib QuicCheckSupport([[:space:]]|$)' lakefile.lean ||
    fail "lakefile.lean does not declare lean_lib QuicCheckSupport"
  sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' lakefile.lean |
    grep -Fxq 'lean_exe «quic-check» where' ||
    fail "lakefile.lean does not declare lean_exe «quic-check» where"
  sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' lakefile.lean |
    grep -Fxq 'globs := #[.andSubmodules `Quic]' ||
    fail "lakefile.lean does not keep globs := #[.andSubmodules `Quic]"
  sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' lakefile.lean |
    grep -Fxq 'globs := #[.submodules `QuicCheck]' ||
    fail "lakefile.lean does not keep globs := #[.submodules `QuicCheck]"
  sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' lakefile.lean |
    grep -Fxq 'root := `QuicCheck' ||
    fail "lakefile.lean does not keep root := \`QuicCheck"
  sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' lakefile.lean |
    grep -Fxq 'srcDir := "tests"' ||
    fail "lakefile.lean does not keep srcDir := \"tests\""
  sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' lakefile.lean |
    grep -Fxq 'supportInterpreter := true' ||
    fail "lakefile.lean does not keep supportInterpreter := true"
  sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' lakefile.lean |
    grep -Fxq 'extraDepTargets := #[`QuicCheckSupport]' ||
    fail "lakefile.lean does not keep extraDepTargets := #[\`QuicCheckSupport]"

  approved_root_path() {
    case "$1" in
      Quic/Connection/Engine.lean|Quic/Connection/Engine/*|Quic/Error.lean|Quic/Proof/*|tests/QuicCheck/Vectors.lean|tests/QuicCheck/Contracts.lean|tests/QuicCheck/Vectors/*|tests/QuicCheck/Contracts/*)
        return 0
        ;;
      *)
        return 1
        ;;
    esac
  }

  approved_root_path "Quic/Connection/Engine/Retry.lean" ||
    fail "control failed: approved-path predicate rejected Quic/Connection/Engine/Retry.lean"
  if approved_root_path "Quic/Packet.lean"; then
    fail "control failed: approved-path predicate accepted Quic/Packet.lean"
  fi

  check_approved_root_drift() {
    local repo_dir="$1"
    local base_ref="$2"
    local drift_file
    drift_file="$(mktemp "$tmp/root-drift.XXXXXX")" ||
      fail "approved-path drift check could not create a temporary file"

    local diff_output=""
    local diff_status=0
    diff_output="$(git -C "$repo_dir" diff --name-only "$base_ref" -- Quic tests 2>&1)" ||
      diff_status=$?
    if [[ "$diff_status" -ne 0 ]]; then
      rm -f "$drift_file"
      fail "approved-path drift check could not run (git diff exit $diff_status): $diff_output"
    fi
    printf '%s\n' "$diff_output" > "$drift_file"

    local others_output=""
    local others_status=0
    others_output="$(git -C "$repo_dir" ls-files --others --exclude-standard -- Quic tests 2>&1)" ||
      others_status=$?
    if [[ "$others_status" -ne 0 ]]; then
      rm -f "$drift_file"
      fail "approved-path drift check could not run (git ls-files exit $others_status): $others_output"
    fi
    printf '%s\n' "$others_output" >> "$drift_file"

    local drift_path
    while IFS= read -r drift_path; do
      [[ -n "$drift_path" ]] || continue
      approved_root_path "$drift_path" || {
        rm -f "$drift_file"
        fail "unauthorized root path drift: $drift_path (base $base_ref)"
      }
    done < "$drift_file"
    rm -f "$drift_file"
  }

  control_empty_tree() {
    local repo_dir="$1"
    local tree=""
    tree="$(git -C "$repo_dir" mktree </dev/null)" || return 1
    [[ "$tree" == "4b825dc642cb6eb9a060e54bf8d69288fbee4904" ]] || return 1
    printf '%s\n' "$tree"
  }

  local tracked_control_repo="$tmp/control-tracked"
  git init -q "$tracked_control_repo" ||
    fail "control setup failed: could not initialize $tracked_control_repo"
  mkdir -p "$tracked_control_repo/Quic"
  printf '%s\n' 'theorem controlTracked : True := trivial' > "$tracked_control_repo/Quic/Packet.lean"
  git -C "$tracked_control_repo" add Quic/Packet.lean ||
    fail "control setup failed: could not stage Quic/Packet.lean"
  local tracked_empty_tree=""
  tracked_empty_tree="$(control_empty_tree "$tracked_control_repo")" ||
    fail "control setup failed: could not compute the empty tree for $tracked_control_repo"
  local tracked_output=""
  local tracked_status=0
  tracked_output="$(check_approved_root_drift "$tracked_control_repo" "$tracked_empty_tree" 2>&1)" ||
    tracked_status=$?
  [[ "$tracked_status" -ne 0 ]] ||
    fail "control failed: tracked Quic/Packet.lean was not reported as unauthorized drift"
  [[ "$tracked_output" == *"unauthorized root path drift: Quic/Packet.lean (base $tracked_empty_tree)"* ]] ||
    fail "control failed: tracked drift output did not name Quic/Packet.lean and base $tracked_empty_tree: $tracked_output"

  local untracked_control_repo="$tmp/control-untracked"
  git init -q "$untracked_control_repo" ||
    fail "control setup failed: could not initialize $untracked_control_repo"
  mkdir -p "$untracked_control_repo/Quic"
  printf '%s\n' 'theorem controlUntracked : True := trivial' > "$untracked_control_repo/Quic/Stray.lean"
  local untracked_empty_tree=""
  untracked_empty_tree="$(control_empty_tree "$untracked_control_repo")" ||
    fail "control setup failed: could not compute the empty tree for $untracked_control_repo"
  local untracked_output=""
  local untracked_status=0
  untracked_output="$(check_approved_root_drift "$untracked_control_repo" "$untracked_empty_tree" 2>&1)" ||
    untracked_status=$?
  [[ "$untracked_status" -ne 0 ]] ||
    fail "control failed: untracked Quic/Stray.lean was not reported as unauthorized drift"
  [[ "$untracked_output" == *"unauthorized root path drift: Quic/Stray.lean (base $untracked_empty_tree)"* ]] ||
    fail "control failed: untracked drift output did not name Quic/Stray.lean and base $untracked_empty_tree: $untracked_output"

  local approved_control_repo="$tmp/control-approved"
  git init -q "$approved_control_repo" ||
    fail "control setup failed: could not initialize $approved_control_repo"
  mkdir -p "$approved_control_repo/Quic/Connection/Engine"
  printf '%s\n' 'theorem controlApproved : True := trivial' > "$approved_control_repo/Quic/Connection/Engine/Retry.lean"
  git -C "$approved_control_repo" add Quic/Connection/Engine/Retry.lean ||
    fail "control setup failed: could not stage Quic/Connection/Engine/Retry.lean"
  local approved_empty_tree=""
  approved_empty_tree="$(control_empty_tree "$approved_control_repo")" ||
    fail "control setup failed: could not compute the empty tree for $approved_control_repo"
  local approved_output=""
  local approved_status=0
  approved_output="$(check_approved_root_drift "$approved_control_repo" "$approved_empty_tree" 2>&1)" ||
    approved_status=$?
  [[ "$approved_status" -eq 0 ]] ||
    fail "control failed: approved inventory Quic/Connection/Engine/Retry.lean was reported as drift: $approved_output"
  [[ -z "$approved_output" ]] ||
    fail "control failed: approved inventory produced unexpected output: $approved_output"

  check_approved_root_drift "$repo_root" "$base_rev"

  local required
  for required in \
    Quic/Connection/Engine/Retry.lean \
    tests/QuicCheck/Vectors/ConnectionEngine/Retry.lean \
    tests/QuicCheck/Contracts/ConnectionEngine/Retry.lean; do
    [[ -f "$required" ]] || fail "required RT path is missing: $required"
  done
  grep -Fq 'QuicCheck.Vectors.ConnectionEngine.Retry' \
    tests/QuicCheck/Vectors/ConnectionEngine.lean ||
    fail "tests/QuicCheck/Vectors/ConnectionEngine.lean does not import or name QuicCheck.Vectors.ConnectionEngine.Retry"
  grep -Fq 'QuicCheck.Contracts.ConnectionEngine.Retry' \
    tests/QuicCheck/Contracts/ConnectionEngine.lean ||
    fail "tests/QuicCheck/Contracts/ConnectionEngine.lean does not import or name QuicCheck.Contracts.ConnectionEngine.Retry"

  expect_grep_exit1 "root FFI search" -rnE \
    '^import (ScCrypto|LeanIn|Std\.Async|Tls(\.|$))|@\[extern' Quic tests lakefile.lean

  local control_import="" control_status=0
  control_import="$(grep -nE '^import Tls\.Handshake$' packages/quic-tls/QuicTls/Adapter.lean 2>&1)" ||
    control_status=$?
  [[ "$control_status" -eq 0 ]] ||
    fail "control failed: import pattern did not match packages/quic-tls/QuicTls/Adapter.lean"
  printf '%s\n' "$control_import" | grep -Eq '^[0-9]+:import Tls\.Handshake$' ||
    fail "control failed: unexpected import control match: $control_import"

  local probe_dir="$tmp/probe"
  mkdir -p "$probe_dir" || fail "could not create the probe directory"
  printf '%s\n' '@[extern "probe"]' > "$probe_dir/Probe.lean"
  local probe_output="" probe_status=0
  probe_output="$(grep -nE '^import (ScCrypto|LeanIn|Std\.Async|Tls(\.|$))|@\[extern' \
    "$probe_dir/Probe.lean" 2>&1)" || probe_status=$?
  [[ "$probe_status" -eq 0 && -n "$probe_output" ]] ||
    fail "control failed: @[extern pattern did not match the temporary probe file"
  rm -rf "$probe_dir" || fail "could not remove the temporary probe directory"
  [[ ! -e "$probe_dir" ]] || fail "temporary probe directory was not removed"

  local lakefile_pattern='require|sc-crypto|sc-tls|quic-tls|quic-crypto|quic-driver|quic-interop'
  expect_grep_exit1 "root lakefile dependency search" -nE "$lakefile_pattern" lakefile.lean
  local lake_control="" lake_control_status=0
  lake_control="$(grep -nE "$lakefile_pattern" packages/quic-interop/lakefile.lean 2>&1)" ||
    lake_control_status=$?
  [[ "$lake_control_status" -eq 0 ]] ||
    fail "control failed: lakefile dependency pattern did not match packages/quic-interop/lakefile.lean"
  printf '%s\n' "$lake_control" | grep -Eq '^[0-9]+:[[:space:]]*require' ||
    fail "control failed: pattern did not match a require line in packages/quic-interop/lakefile.lean"

  local -a gate_lines=()
  mapfile -t gate_lines < <(grep -E '^[[:space:]]*"gate":.*packages/quic-interop/interop\.sh' ROADMAP.md || true)
  [[ "${#gate_lines[@]}" -eq 1 ]] ||
    fail "expected exactly one roadmap gate entry for packages/quic-interop/interop.sh in ROADMAP.md, observed ${#gate_lines[@]}"
  local gate_line="${gate_lines[0]}"
  local gate_cmd marker end_marker after
  [[ "$gate_line" == *'"gate":'* ]] ||
    fail "roadmap gate entry does not contain \"gate\":"
  marker="-c bash -c '"
  [[ "$gate_line" == *"$marker"* ]] || fail "gate entry does not contain the dev-shell invocation"
  after="${gate_line#*"$marker"}"
  end_marker="'\""
  [[ "$after" == *"$end_marker"* ]] || fail "gate entry does not terminate the inner command"
  gate_cmd="${after%%"$end_marker"*}"
  [[ -n "$gate_cmd" && "$gate_cmd" == *"packages/quic-interop/interop.sh"* ]] ||
    fail "isolated roadmap gate command is malformed: $gate_cmd"

  local status_before status_after
  status_before="$(git status --porcelain)"
  local gate_log="$tmp/gate.out"
  local gate_status=0
  bash -c "$gate_cmd" >"$gate_log" 2>&1 || gate_status=$?
  if [[ "$gate_status" -ne 0 ]]; then
    tail -80 "$gate_log" >&2 || true
    fail "roadmap gate legs failed (exit $gate_status)"
  fi
  local -a gate_success_lines=()
  mapfile -t gate_success_lines < <(grep -E "$success_re" "$gate_log" || true)
  [[ "${#gate_success_lines[@]}" -eq 1 ]] ||
    fail "roadmap gate output contains ${#gate_success_lines[@]} interop success lines, expected 1"
  status_after="$(git status --porcelain)"
  [[ "$status_before" == "$status_after" ]] ||
    fail "roadmap gate modified the working tree: before=[$status_before] after=[$status_after]"
}

record_ix6_failure() {
  ix6_failures+=("$1")
}

list_s_client_connect_ids() {
  local log_file=$1
  local line keyword f2 f3 f4 f5 hex cmd
  local cur_id="" cur_cmd_hex=""
  local -a cur_args=()
  while IFS= read -r line || [[ -n "$line" ]]; do
    keyword=""
    f2=""
    f3=""
    f4=""
    f5=""
    read -r keyword f2 f3 f4 f5 <<< "$line"
    case "$keyword" in
      BEGIN)
        cur_id="${f2#id=}"
        cur_cmd_hex="${f4#cmd_hex=}"
        cur_args=()
        ;;
      ARG)
        hex="${f3#hex=}"
        cur_args+=("$(hex_decode "$hex")")
        ;;
      END)
        cmd="$(hex_decode "$cur_cmd_hex")"
        if [[ "$cmd" == "s_client" ]] && has_arg "-connect" "${cur_args[@]}"; then
          printf '%s\n' "$cur_id"
        fi
        cur_id=""
        cur_cmd_hex=""
        cur_args=()
        ;;
    esac
  done < "$log_file"
  if [[ -n "$cur_id" ]]; then
    cmd="$(hex_decode "$cur_cmd_hex")"
    if [[ "$cmd" == "s_client" ]] && has_arg "-connect" "${cur_args[@]}"; then
      printf '%s\n' "$cur_id"
    fi
  fi
}

process_cmdline_matches_server() {
  local pid=$1
  local cmdline
  [[ -r "/proc/$pid/cmdline" ]] || return 1
  cmdline="$(tr '\0' ' ' < "/proc/$pid/cmdline" 2>/dev/null || true)"
  [[ "$cmdline" == "$server_bin" || "$cmdline" == "$server_bin "* ]]
}

descendant_pids() {
  local root=$1
  local -A children=()
  local stat_file pid ppid line rest state child
  for stat_file in /proc/[0-9]*/stat; do
    [[ -r "$stat_file" ]] || continue
    pid="${stat_file#/proc/}"
    pid="${pid%/stat}"
    IFS= read -r line < "$stat_file" 2>/dev/null || continue
    rest="${line##*) }"
    read -r state ppid _ <<< "$rest"
    [[ -n "${ppid:-}" ]] || continue
    children[$ppid]="${children[$ppid]:-} $pid"
  done
  local -a queue=("$root")
  local idx=0 current child
  while [[ "$idx" -lt "${#queue[@]}" ]]; do
    current="${queue[$idx]}"
    idx=$((idx + 1))
    for child in ${children[$current]:-}; do
      queue+=("$child")
    done
  done
  printf '%s\n' "${queue[@]}"
}

find_server_descendant() {
  local root=$1 pid
  while IFS= read -r pid; do
    [[ -n "$pid" && "$pid" != "$root" ]] || continue
    if process_cmdline_matches_server "$pid"; then
      printf '%s' "$pid"
      return 0
    fi
  done < <(descendant_pids "$root")
  return 1
}

find_all_server_pids() {
  local proc_entry pid
  for proc_entry in /proc/[0-9]*; do
    pid="${proc_entry#/proc/}"
    if process_cmdline_matches_server "$pid"; then
      printf '%s\n' "$pid"
    fi
  done
}

scenario_IX6_case() {
  local signal=$1
  local expected_status=$2
  local signal_label=$3
  local diagnostic=$4
  make_tmp
  setup_cleanup_probe
  setup_wrapper_dir
  run_wrapper_control pause-s-client ""

  local wrapper_log="$tmp/wrapper.log"
  local capture_dir="$tmp/capture"
  local out_file="$tmp/interop.out"
  local err_file="$tmp/interop.err"
  local pause_entered="$tmp/entered"
  local pause_release="$tmp/release"
  mkdir -p "$capture_dir" || fail "could not create the capture directory"

  set -m
  PATH="$wrapper_dir:$PATH" \
  TMPDIR="$script_tmp" \
  QUIC_INTEROP_REAL_OPENSSL="$real_openssl" \
  QUIC_INTEROP_WRAPPER_MODE=pause-s-client \
  QUIC_INTEROP_WRAPPER_LOG="$wrapper_log" \
  QUIC_INTEROP_CONTRACT_CAPTURE_DIR="$capture_dir" \
  QUIC_INTEROP_WRAPPER_PAUSE_ENTERED="$pause_entered" \
  QUIC_INTEROP_WRAPPER_PAUSE_RELEASE="$pause_release" \
    bash "$interop_sh" >"$out_file" 2>"$err_file" &
  local interop_pid=$!
  set +m
  bg_pid="$interop_pid"

  local wrapper_pid="" candidate i
  for ((i = 0; i < 300; i++)); do
    if [[ -e "$pause_entered" ]]; then
      candidate="$(tr -d '[:space:]' < "$pause_entered" 2>/dev/null || true)"
      if [[ "$candidate" =~ ^[0-9]+$ ]]; then
        wrapper_pid="$candidate"
        break
      fi
    fi
    sleep 0.1
  done
  if [[ -z "$wrapper_pid" ]]; then
    show_interop_diagnostics "$out_file" "$err_file"
    fail "setup: $signal_label case: wrapper pause-entered marker with numeric PID was not observed within 30s"
  fi
  bg_wrapper_pid="$wrapper_pid"

  local begin_seen=no mode="" cmd_hex="" streams_seen=no end_seen=no
  local stdin_name="" stdout_name="" stderr_name=""
  local -a target_args=()
  if [[ -f "$wrapper_log" ]]; then
    local line keyword f2 f3 f4 f5 line_id hex
    while IFS= read -r line || [[ -n "$line" ]]; do
      keyword=""
      f2=""
      f3=""
      f4=""
      f5=""
      read -r keyword f2 f3 f4 f5 <<< "$line"
      case "$keyword" in
        BEGIN)
          line_id="${f2#id=}"
          if [[ "$line_id" == "$wrapper_pid" ]]; then
            begin_seen=yes
            mode="${f3#mode=}"
            cmd_hex="${f4#cmd_hex=}"
          fi
          ;;
        ARG)
          line_id="${f2#id=}"
          if [[ "$line_id" == "$wrapper_pid" ]]; then
            hex="${f3#hex=}"
            target_args+=("$(hex_decode "$hex")")
          fi
          ;;
        STREAMS)
          line_id="${f2#id=}"
          if [[ "$line_id" == "$wrapper_pid" ]]; then
            streams_seen=yes
            stdin_name="${f3#stdin=}"
            stdout_name="${f4#stdout=}"
            stderr_name="${f5#stderr=}"
          fi
          ;;
        END)
          line_id="${f2#id=}"
          if [[ "$line_id" == "$wrapper_pid" ]]; then
            end_seen=yes
          fi
          ;;
      esac
    done < "$wrapper_log"
  else
    record_ix6_failure "$signal_label case: wrapper log is missing"
  fi

  if [[ "$begin_seen" != "yes" ]]; then
    record_ix6_failure "$signal_label case: wrapper log lacks a BEGIN record for wrapper PID $wrapper_pid"
  fi
  local target_cmd=""
  if [[ -n "$cmd_hex" ]]; then
    target_cmd="$(hex_decode "$cmd_hex")"
  fi
  if [[ "$target_cmd" != "s_client" ]]; then
    record_ix6_failure "$signal_label case: paused wrapper command was '$target_cmd', expected s_client"
  fi
  if [[ "$mode" != "pause-s-client" ]]; then
    record_ix6_failure "$signal_label case: paused wrapper mode was '$mode', expected pause-s-client"
  fi
  if ! has_arg "-connect" "${target_args[@]}"; then
    record_ix6_failure "$signal_label case: paused s_client argv lacks -connect"
  fi
  if [[ "$streams_seen" != "yes" ]]; then
    record_ix6_failure "$signal_label case: paused s_client invocation lacks a STREAMS record"
  fi
  if [[ "$end_seen" == "yes" ]]; then
    record_ix6_failure "$signal_label case: paused s_client invocation already recorded END before release"
  fi
  local -a connect_ids=()
  if [[ -f "$wrapper_log" ]]; then
    mapfile -t connect_ids < <(list_s_client_connect_ids "$wrapper_log")
  fi
  if [[ "${#connect_ids[@]}" -ne 1 ]]; then
    record_ix6_failure "$signal_label case: wrapper log records ${#connect_ids[@]} s_client invocations with -connect, expected 1"
  elif [[ "${connect_ids[0]}" != "$wrapper_pid" ]]; then
    record_ix6_failure "$signal_label case: s_client -connect invocation id was ${connect_ids[0]}, expected wrapper PID $wrapper_pid"
  fi
  if [[ "$streams_seen" == "yes" ]]; then
    if [[ -e "$capture_dir/$stdout_name" || -e "$capture_dir/$stderr_name" ]]; then
      record_ix6_failure "$signal_label case: wrapper delegated to real OpenSSL before pause release"
    fi
  fi
  if ! kill -0 "$wrapper_pid" 2>/dev/null; then
    record_ix6_failure "$signal_label case: paused wrapper PID $wrapper_pid is not alive before signal"
  fi

  local server_pid=""
  if server_pid="$(find_server_descendant "$interop_pid")"; then
    if ! kill -0 "$server_pid" 2>/dev/null; then
      record_ix6_failure "$signal_label case: recorded server PID $server_pid is not alive before interruption"
    fi
  else
    server_pid=""
    record_ix6_failure "$signal_label case: no live quic-interop-server descendant of script PID $interop_pid was observed before interruption"
  fi

  if ! kill -"$signal" "$interop_pid" 2>/dev/null; then
    show_interop_diagnostics "$out_file" "$err_file"
    fail "setup: $signal_label case: could not send SIG$signal to interop.sh process $interop_pid"
  fi
  if ! kill -TERM "$wrapper_pid" 2>/dev/null; then
    record_ix6_failure "$signal_label case: could not send SIGTERM to paused wrapper PID $wrapper_pid"
  fi
  bg_wrapper_pid=""

  local exited=no status=0
  for ((i = 0; i < 300; i++)); do
    if ! kill -0 "$interop_pid" 2>/dev/null; then
      exited=yes
      break
    fi
    sleep 0.1
  done
  if [[ "$exited" != "yes" ]]; then
    show_interop_diagnostics "$out_file" "$err_file"
    fail "$signal_label case: interop.sh did not exit within 30s after SIG$signal and wrapper termination"
  fi
  wait "$interop_pid" || status=$?
  bg_pid=""

  if [[ "$status" -ne "$expected_status" ]]; then
    record_ix6_failure "$signal_label case: interop.sh exited $status after SIG$signal, expected $expected_status"
  fi
  if ! grep -Fxq -- "$diagnostic" "$err_file"; then
    record_ix6_failure "$signal_label case: stderr lacks exact diagnostic line: $diagnostic"
  fi
  if ! success_detector "$control_success_line"; then
    record_ix6_failure "$signal_label case: success-line detector did not match the control string"
  fi
  if grep -Eq "$success_re" "$out_file"; then
    record_ix6_failure "$signal_label case: stdout contained an interop success line"
  fi
  if [[ -n "$server_pid" ]]; then
    if kill -0 "$server_pid" 2>/dev/null; then
      record_ix6_failure "$signal_label case: recorded server PID $server_pid is still alive after script exit"
    fi
  fi
  local remaining=""
  remaining="$(find_all_server_pids 2>/dev/null || true)"
  if [[ -n "$remaining" ]]; then
    record_ix6_failure "$signal_label case: quic-interop-server process remains after script exit: $(printf '%s' "$remaining" | tr '\n' ' ')"
  fi
  local leftover=""
  leftover="$(find "$script_tmp" -maxdepth 1 -name 'quic-interop.*' -print)"
  if [[ -n "$leftover" ]]; then
    record_ix6_failure "$signal_label case: temporary entries left in TMPDIR after exit: $leftover"
  fi
  if ! rm -rf "$tmp"; then
    record_ix6_failure "$signal_label case: could not remove scenario temporary directory $tmp"
  fi
  if [[ -e "$tmp" ]]; then
    record_ix6_failure "$signal_label case: scenario temporary directory was not removed: $tmp"
  fi
  tmp=""
}

scenario_IX6() {
  require_tools env mktemp find grep sed od tr cmp rm mkdir ln cat readlink sleep kill
  resolve_real_openssl
  ix6_failures=()
  scenario_IX6_case TERM 143 SIGTERM 'interop: signal: interrupted by SIGTERM'
  scenario_IX6_case INT 130 SIGINT 'interop: signal: interrupted by SIGINT'
  local joined="" msg
  for msg in "${ix6_failures[@]}"; do
    if [[ -n "$joined" ]]; then
      joined+="; "
    fi
    joined+="$msg"
  done
  if [[ -n "$joined" ]]; then
    fail "$joined"
  fi
}

case "$scenario" in
  IX1) scenario_IX1 ;;
  IX2) scenario_IX2 ;;
  IX3) scenario_IX3 ;;
  IX4) scenario_IX4 ;;
  IX5) scenario_IX5 ;;
  IX6) scenario_IX6 ;;
esac

printf 'ok   %s\n' "$scenario"
