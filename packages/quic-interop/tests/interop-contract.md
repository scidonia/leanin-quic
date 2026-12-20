# quic-interop behavior register

Public behavior of the independent OpenSSL QUIC peer interop check over real loopback UDP,
real TLS 1.3 through `QuicDriver`/`QuicTls`/`QuicCrypto`, real OpenSSL 3.5.8, runtime-generated
temporary credentials, and the package's coexistence with the FFI-free root `Quic` package and
the roadmap gate.

### IX1

- **Actor**: repository verifier invoking
  `bash packages/quic-interop/tests/interop-contract.sh --scenario IX1` inside the dev shell.
- **Boundary**: process boundary of `packages/quic-interop/interop.sh`, with the independent
  OpenSSL client child observed through `packages/quic-interop/tests/fixtures/openssl-wrapper.sh`
  in `observe` mode delegating to the real resolved OpenSSL binary; loopback UDP,
  runtime-generated temporary credentials, and the real `quic-interop-server` executable.
- **Observable outcome**: the scenario prepares a fresh temporary directory outside the
  repository, a controlled `TMPDIR` containing a probe `quic-interop.DETECTOR` directory, and
  a wrapper directory whose `openssl` entry links to the wrapper fixture with explicit
  `QUIC_INTEROP_REAL_OPENSSL`, `QUIC_INTEROP_WRAPPER_MODE=observe`, `QUIC_INTEROP_WRAPPER_LOG`,
  and `QUIC_INTEROP_CONTRACT_CAPTURE_DIR`. The wrapper control invokes `openssl version` and
  `openssl s_client -help` through a separate control log and capture directory: the version
  stdout equals the real `openssl version` stdout and contains `OpenSSL 3.5.8`, the help output
  contains `-quic`, and an invocation with missing explicit wrapper environment exits nonzero
  without delegating or writing stdout.

  Running `packages/quic-interop/interop.sh` once with the wrapper directory on `PATH` and the
  explicit wrapper and `TMPDIR` variables under a 120-second timeout exits 0. Stdout contains
  exactly one line matching
  `^interop: ok client->server=([0-9]+) bytes server->client=([0-9]+) bytes$`, with both captured
  counts positive integers (`N_client`, `N_server`). Stderr contains a line matching
  `^interop: openssl peer: OpenSSL 3\.5\.8 `. The wrapper invocation log for the interop run
  parses exactly one `s_client` invocation carrying `-connect` whose argv contains `-quic`,
  `-alpn` with value `h3`, `-connect` with value `127.0.0.1:<port>` with numeric port in
  1..65535, `-CAfile`, `-cert`, `-key`, and `-verify_return_error`, and whose recorded real exit
  status is 0. The captured real `s_client` streams for that invocation have non-empty stdin and
  stdout whose exact byte lengths equal `N_client` and `N_server` respectively, and captured
  client stderr contains the exact lines `CONNECTION ESTABLISHED`, `Protocol version: QUICv1`,
  `Verification: OK`, and `Verified peername: localhost`. The same `find` detector that matched
  the probe `$TMPDIR/quic-interop.DETECTOR` before the script ran reports no `quic-interop.*`
  entry in `$TMPDIR` after exit, and the scenario's temporary directory is removed on exit.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'bash packages/quic-interop/tests/interop-contract.sh --scenario IX1'
  ```

### IX2

- **Actor**: repository verifier invoking
  `bash packages/quic-interop/tests/interop-contract.sh --scenario IX2` inside the dev shell.
- **Boundary**: process boundary of `packages/quic-interop/interop.sh` with a controlled minimal
  `PATH` containing symlinks to the tools named by the script's `required_tools` list except
  `openssl`.
- **Observable outcome**: the scenario builds a minimal `PATH` directory by resolving every
  entry of `interop.sh`'s `required_tools` list other than `openssl` from the current `PATH`,
  and asserts that under that minimal environment `command -v openssl` fails while
  `command -v bash` resolves. From a controlled `TMPDIR` whose `quic-interop.DETECTOR` probe is
  matched by the `find -maxdepth 1 -name 'quic-interop.*'` detector and then removed, running
  `packages/quic-interop/interop.sh` once under `env -i PATH=<minimal> TMPDIR=<controlled>` and
  a 30-second timeout exits nonzero. Stderr contains the exact line
  `interop: prerequisites: openssl is not on PATH`, stdout contains no line matching
  `^interop: ok client->server=[0-9]+ bytes server->client=[0-9]+ bytes$` while the same
  success-line detector matches the control string
  `interop: ok client->server=47 bytes server->client=47 bytes`, and the same `find` detector
  reports no `quic-interop.*` entry in `$TMPDIR` after exit. The scenario's temporary directory
  is removed on exit.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'bash packages/quic-interop/tests/interop-contract.sh --scenario IX2'
  ```

### IX3

- **Actor**: repository verifier invoking
  `bash packages/quic-interop/tests/interop-contract.sh --scenario IX3` inside the dev shell.
- **Boundary**: process boundary of `packages/quic-interop/interop.sh` with the wrapper fixture
  in `bad-ca` mode standing in for `openssl` on `PATH`, delegating every call to the real
  resolved OpenSSL binary except that for `s_client` it substitutes the value of `-CAfile` with
  a runtime-generated untrusted CA certificate.
- **Observable outcome**: the scenario generates an untrusted EC P-256 CA certificate with the
  real `openssl` under its temporary directory, installs the wrapper fixture in a `PATH`
  directory with explicit `QUIC_INTEROP_REAL_OPENSSL`, `QUIC_INTEROP_WRAPPER_MODE=bad-ca`,
  `QUIC_INTEROP_WRAPPER_BAD_CA=<untrusted CA>`, `QUIC_INTEROP_WRAPPER_LOG`, and
  `QUIC_INTEROP_CONTRACT_CAPTURE_DIR`, and verifies through a separate control log and capture
  directory that the wrapper's `openssl version` output equals the real `openssl version` output
  and contains `OpenSSL 3.5.8`. Running `packages/quic-interop/interop.sh` once with that
  wrapper directory on `PATH` and those explicit variables under a 120-second timeout exits
  nonzero. Stderr contains a line matching
  `^interop: client: openssl s_client exited [1-9][0-9]*$` and a real OpenSSL verification
  failure indicator matching `certificate verify failed|verify error:` (case-insensitively),
  and stdout contains no success line while the success-line detector matches its control
  string. The wrapper invocation log records exactly one `s_client` invocation carrying
  `-connect` whose mode is `bad-ca`, whose argv contains `-quic`, `-alpn` with value `h3`, and
  `-CAfile` with the untrusted CA path, and whose recorded real exit status is nonzero. The
  captured real `s_client` stderr shows a verification failure indicator. The controlled
  `TMPDIR` cleanup detector matches its probe before the run and reports no `quic-interop.*`
  entry after exit; the scenario's temporary directory is removed on exit.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'bash packages/quic-interop/tests/interop-contract.sh --scenario IX3'
  ```

### IX4

- **Actor**: repository verifier invoking
  `bash packages/quic-interop/tests/interop-contract.sh --scenario IX4` inside the dev shell.
- **Boundary**: process boundary of `packages/quic-interop/interop.sh` with the wrapper fixture
  in `tamper-reply` mode standing in for `openssl` on `PATH`, delegating to the real resolved
  OpenSSL binary and altering one byte of a successful `s_client` invocation's replayed stdout
  while preserving the real client stderr and exit status.
- **Observable outcome**: the scenario verifies through a separate control log and capture
  directory that the wrapper's `openssl version` output equals the real `openssl version` output
  and contains `OpenSSL 3.5.8` and that wrapper `openssl s_client -help` output contains
  `-quic`. Running `packages/quic-interop/interop.sh` once with the wrapper directory on `PATH`
  and explicit `QUIC_INTEROP_REAL_OPENSSL`, `QUIC_INTEROP_WRAPPER_MODE=tamper-reply`,
  `QUIC_INTEROP_WRAPPER_LOG`, and `QUIC_INTEROP_CONTRACT_CAPTURE_DIR` under a 120-second
  timeout exits nonzero. Stderr contains a line matching
  `^interop: evidence: client received bytes do not match the server reply:` and stdout contains
  no success line while the success-line detector matches its control string. The wrapper
  invocation log records exactly one `s_client` invocation carrying `-connect` whose mode is
  `tamper-reply`, whose recorded real exit status is 0, and whose invocation records a
  `TAMPER` marker with status 0 after the real client succeeded. The captured real client
  stderr still contains the exact lines `CONNECTION ESTABLISHED`, `Protocol version: QUICv1`,
  `Verification: OK`, and `Verified peername: localhost`. The controlled `TMPDIR` cleanup
  detector matches its probe before the run and reports no `quic-interop.*` entry after exit;
  the scenario's temporary directory is removed on exit.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'bash packages/quic-interop/tests/interop-contract.sh --scenario IX4'
  ```

### IX5

- **Actor**: repository verifier invoking
  `bash packages/quic-interop/tests/interop-contract.sh --scenario IX5` inside the dev shell.
- **Boundary**: repository gate and root boundary with the interop package present:
  executable/presence of `packages/quic-interop/interop.sh` and
  `packages/quic-interop/lakefile.lean`, root `Quic/`, root `lakefile.lean` content assertions,
  required RT root path and registry assertions, an approved-path drift check over `Quic/` and
  `tests/` against base revision `3d16d1e7fdbabd0e97940c78b7fde31b7bb91793` with a same-run
  control exercising the complete tracked+untracked inventory/filter path on temporary git
  repositories (tracked, untracked, and approved-inventory controls), the root
  FFI-free and dependency-free source searches with same-detector affirmative controls, and the
  roadmap gate command from the `"gate"` entry in `ROADMAP.md`, located by content (root `lake
  build` and `quic-check`, existing package
  `quic-crypto`/`leanin-quic`/`quic-tls`/`quic-driver` builds and checks, and
  `packages/quic-interop/interop.sh`).
- **Observable outcome**: the scenario asserts
  `test -x packages/quic-interop/interop.sh` and
  `test -f packages/quic-interop/lakefile.lean`. Root `lakefile.lean` names
  `packages/leanin-quic`, its `packages/<name>` path-token census yields only
  `packages/leanin-quic` while the same detector reports `packages/probe-pkg` in a temporary
  probe file removed on exit, and `lakefile.lean` still declares `package quic where`,
  `version := v!"0.1.0"`,
  `description := "A pure, FFI-free QUIC protocol core for Lean 4; the LeanIn carrier is the separate package leanin-quic."`,
  `keywords := #["quic", "transport", "leanin"]`,
  `license := "Apache-2.0"`, `licenseFiles := #["LICENSE", "NOTICE"]`,
  `fixedToolchain := true`, `lean_lib Quic`, `lean_lib QuicCheckSupport`, `lean_exe
  «quic-check» where`, `globs := #[.andSubmodules \`Quic]`, `globs := #[.submodules \`QuicCheck]`,
  `root := \`QuicCheck`, `srcDir := "tests"`, `supportInterpreter := true`, and
  `extraDepTargets := #[\`QuicCheckSupport]`. Required RT root paths
  `Quic/Connection/Engine/Retry.lean`, `tests/QuicCheck/Vectors/ConnectionEngine/Retry.lean`,
  and `tests/QuicCheck/Contracts/ConnectionEngine/Retry.lean` exist as files while
  `tests/QuicCheck/Vectors/ConnectionEngine.lean` imports or names
  `QuicCheck.Vectors.ConnectionEngine.Retry` and
  `tests/QuicCheck/Contracts/ConnectionEngine.lean` imports or names
  `QuicCheck.Contracts.ConnectionEngine.Retry`; the approved-path drift check collects
  `git diff --name-only 3d16d1e7fdbabd0e97940c78b7fde31b7bb91793 -- Quic tests` and
  `git ls-files --others --exclude-standard -- Quic tests` and exits nonzero when any reported
  path fails the approved root-path shell case globs `Quic/Connection/Engine.lean`,
  `Quic/Connection/Engine/*`, `Quic/Error.lean`, `Quic/Proof/*`, `tests/QuicCheck/Vectors.lean`,
  `tests/QuicCheck/Contracts.lean`, `tests/QuicCheck/Vectors/*`, and
  `tests/QuicCheck/Contracts/*`, while an affirmative control in the same run accepts
  `Quic/Connection/Engine/Retry.lean` and rejects `Quic/Packet.lean` on probe path strings; the
  same-run inventory control exercises the complete tracked+untracked inventory/filter path
  through that shared drift function on temporary git repositories, with a tracked control
  staging `Quic/Packet.lean` that must be reported as drift, an untracked control leaving
  `Quic/Stray.lean` untracked that must be reported as drift, and an approved-inventory control
  staging `Quic/Connection/Engine/Retry.lean` that must report no violation. The
  root FFI search
  `grep -rnE '^import (ScCrypto|LeanIn|Std\.Async|Tls(\.|$))|@\[extern' Quic tests lakefile.lean`
  produces no matches with grep exit 1, while in the same run the same import/FFI pattern
  matches `^import Tls\.Handshake$` in `packages/quic-tls/QuicTls/Adapter.lean` and matches a
  temporary probe file containing `@[extern "probe"]`. The root lakefile search `require|
  sc-crypto|sc-tls|quic-tls|quic-crypto|quic-driver|quic-interop` produces no matches with grep
  exit 1 while the same pattern matches `packages/quic-interop/lakefile.lean` (including a
  `require` line). The inner command of the roadmap gate entry in `ROADMAP.md` (`"gate"`,
  matching `packages/quic-interop/interop.sh`) is extracted and executed once in the active dev
  shell; the gate legs exit 0 and the captured output
  contains exactly one line matching the IX1 interop success pattern. The temporary probe
  directory is removed, the scenario's temporary directory is removed on exit, and the
  repository working-tree status is unchanged across the gate run.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'bash packages/quic-interop/tests/interop-contract.sh --scenario IX5'
  ```

### IX6

- **Actor**: repository verifier invoking
  `bash packages/quic-interop/tests/interop-contract.sh --scenario IX6` inside the dev shell.
- **Boundary**: process boundary of `packages/quic-interop/interop.sh` with the wrapper fixture
  in `pause-s-client` mode standing in for `openssl` on `PATH` and a controlled `TMPDIR`;
  server-process observation reads the OS process table for descendants of the script process
  whose command line is the package `quic-interop-server` binary, with no production hooks.
- **Observable outcome**: `--scenario IX6` runs two self-contained cases, SIGTERM (expected
  exit 143) and SIGINT (expected exit 130). Each case prepares a fresh temporary directory
  outside the repository, a controlled `TMPDIR` whose `quic-interop.DETECTOR` probe is matched
  by the same `find -maxdepth 1 -name 'quic-interop.*'` detector and removed before the run, and
  a wrapper directory whose `openssl` entry links to the wrapper fixture with explicit
  `QUIC_INTEROP_REAL_OPENSSL`, `QUIC_INTEROP_WRAPPER_MODE=pause-s-client`,
  `QUIC_INTEROP_WRAPPER_LOG`, `QUIC_INTEROP_CONTRACT_CAPTURE_DIR`,
  `QUIC_INTEROP_WRAPPER_PAUSE_ENTERED`, and `QUIC_INTEROP_WRAPPER_PAUSE_RELEASE`. Through a
  separate control log and capture directory, wrapper `openssl version` stdout equals the real
  `openssl version` stdout and contains `OpenSSL 3.5.8`, and wrapper `openssl s_client -help`
  output contains `-quic`.

  Each case starts `packages/quic-interop/interop.sh` in the background with the wrapper
  directory on `PATH` and those explicit variables, with stdout and stderr redirected to files.
  It waits boundedly (watchdog only) for `QUIC_INTEROP_WRAPPER_PAUSE_ENTERED` to exist with a
  numeric wrapper PID, proving the script reached the real `s_client` stage without delegating
  to OpenSSL: the wrapper log records exactly one `s_client` invocation carrying `-connect` in
  mode `pause-s-client` with its `ARG` and `STREAMS` records and no `END` record, no captured
  stdout or stderr exists yet, and the paused wrapper PID is alive. The case identifies the
  live server process among descendants of the script PID whose command line is the package
  `quic-interop-server` binary, records its PID, and verifies it is alive. It then sends
  `SIGTERM` or `SIGINT` to the script process, sends `SIGTERM` to the paused wrapper PID so
  `s_client` never connects or completes, and waits boundedly for the script to exit. Script
  exit status is exactly `143` for SIGTERM or `130` for SIGINT. Stderr contains the exact full
  line `interop: signal: interrupted by SIGTERM` or `interop: signal: interrupted by SIGINT`.
  Stdout contains no line matching
  `^interop: ok client->server=[0-9]+ bytes server->client=[0-9]+ bytes$`, while the same
  success-line detector matches the control string
  `interop: ok client->server=47 bytes server->client=47 bytes`. After script exit, the
  recorded server PID is no longer alive, no process matching the package
  `quic-interop-server` binary remains, and the same `find` detector reports no
  `quic-interop.*` entry in `$TMPDIR`; each case's temporary directory is removed. No
  elapsed-time assertion appears; entered-PID markers and bounded waits synchronize, and
  timeouts act only as watchdogs. Wrapper log `END` or real-client success is not required.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'bash packages/quic-interop/tests/interop-contract.sh --scenario IX6'
  ```
