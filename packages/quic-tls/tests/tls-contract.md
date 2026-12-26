# quic-tls behavior register

Public behavior of the `quic-tls` package configuration mapping, the native handshake
event/error mapping, the package build and manifest boundary, and the FFI-free root `Quic`
package with the adapter package present.

### TCFG1

- **Actor**: package consumer importing `QuicTls` through the `quic-tls-check` executable group
  `contract/tls-cfg1`.
- **Boundary**: public
  `QuicTls.checkOfferedCipherSuites : List Quic.CipherSuite → Except Quic.TlsError (List Tls.Handshake.CipherSuite)`;
  observed through the executable exit status and the `ok   contract/tls-cfg1 (` output line.
- **Observable outcome**: exact `Except` result for every input family with the order of every
  native suite element bound by the comparison: `Quic.allowedCipherSuites` maps in order to
  `.ok [.aes128GcmSha256, .chacha20Poly1305Sha256]`; a reversed allowed offer maps in its given
  preference order to `.ok [.chacha20Poly1305Sha256, .aes128GcmSha256]`; a single allowed suite
  maps to its native name; an empty offer returns `.error .cipherSuiteNotAllowed`; each of
  `.aes256GcmSha384` and `.aes128Ccm8Sha256` returns `.error .cipherSuiteNotAllowed`; an
  allowed suite followed by a refused suite and a refused suite followed by an allowed suite
  both return `.error .cipherSuiteNotAllowed`; valid controls appear before and after the
  refusal cases.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && out=$(lake exe quic-tls-check) && printf "%s\n" "$out" && printf "%s\n" "$out" | grep -q "^ok   contract/tls-cfg1 "'
  ```

### TCFG2

- **Actor**: package consumer importing `QuicTls` through the `quic-tls-check` executable group
  `contract/tls-cfg2`.
- **Boundary**: public
  `QuicTls.handshakeConfig : QuicTls.Config → Except Quic.TlsError Quic.HandshakeConfig` and the
  `QuicTls.toNativeConfig` extension payload; the encoded payload is the opaque
  `quic_transport_parameters` extension slot; observed through the executable exit status and
  the `ok   contract/tls-cfg2 (` output line.
- **Observable outcome**: exact payload bytes, error constructors, and present-empty
  distinction: empty local transport parameters encode to
  `HandshakeConfig.localTransportParameters = some []` (present-empty, not `none`) while the
  ALPN byte list is preserved exactly; a nonempty parameter set (`maxIdleTimeout = 100`,
  `disableActiveMigration = true`) encodes to the exact structural payload
  `[0x01, 0x02, 0x40, 0x64, 0x0c, 0x00]`; `toNativeConfig` carries the empty parameter set as
  an empty extension payload and the nonempty set as that exact payload; a 21-byte
  `originalDestinationConnectionId` is refused with
  `.error (.localTransportParametersInvalid .invalidCidLength)`; a 15-byte
  `statelessResetToken` is refused with
  `.error (.localTransportParametersInvalid .invalidLength)`; valid controls follow the
  refusals.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && out=$(lake exe quic-tls-check) && printf "%s\n" "$out" && printf "%s\n" "$out" | grep -q "^ok   contract/tls-cfg2 "'
  ```

### TCFG3

- **Actor**: package consumer importing `QuicTls` through the `quic-tls-check` executable group
  `contract/tls-cfg3`.
- **Boundary**: public
  `QuicTls.toNativeConfig : QuicTls.Config → Except Quic.TlsError Tls.Handshake.Config`;
  observed through the executable exit status and the `ok   contract/tls-cfg3 (` output line.
- **Observable outcome**: each mapped field is asserted separately and bound to the configured
  value for valid client and server configurations: role (`client`/`server`), host,
  `tls.caFile`, `tls.clientCertFile`, `tls.clientKeyFile`, `postHandshakeAuth`,
  `serverCertFile`, `serverKeyFile`, native `cipherSuites` array in preference order,
  `extensionPayload` equal to the encoded local transport-parameters payload, and `tls.alpn`
  array in order. Refusals paired with valid client and server controls before and after:
  empty offered suite list and `[.aes256GcmSha384]`/`[.aes128Ccm8Sha256]` return
  `.error .cipherSuiteNotAllowed`; empty ALPN list, empty ALPN entry, comma-bearing entry
  (`"h,2"`), and invalid UTF-8 bytes (`[0xff]`) return `.error .alpnNotNegotiated`; invalid
  local transport parameters return `.error (.localTransportParametersInvalid ...)`, including
  the 21-byte original destination connection ID and the 15-byte stateless reset token.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && out=$(lake exe quic-tls-check) && printf "%s\n" "$out" && printf "%s\n" "$out" | grep -q "^ok   contract/tls-cfg3 "'
  ```

### PKG1

- **Actor**: repository verifier or gate running
  `bash packages/quic-tls/tests/contract-package.sh` from the repository root.
- **Boundary**: the `packages/quic-tls` Lake package directory, `lakefile.lean`,
  `lean-toolchain`, `lake-manifest.json`, the tracked fixture bundle
  `packages/quic-tls/tests/fixtures/sc-tls-lean-v0.9.0.bundle`, the absent superseded bundle
  `packages/quic-tls/tests/fixtures/sc-tls-lean-v0.8.0.bundle`, and the fresh temporary tree
  boundary `cd packages/quic-tls && lake build && lake exe quic-tls-check`; no network service
  is reachable.
- **Observable outcome**: the script resolves the repository root from its own path, changes to
  that root, and exits nonzero on any mismatch: package files
  `packages/quic-tls/{lakefile.lean,lean-toolchain,lake-manifest.json,QuicTls.lean,QuicTls/Config.lean}`
  exist; package `lean-toolchain` is byte-identical to root `lean-toolchain` and equals
  `leanprover/lean4:v4.35.0`; package `lakefile.lean` sets `fixedToolchain := true`, contains
  the exact lines `require quic from "../.."` and
  `require «tls» from git "https://github.com/scidonia/sc-tls-lean.git" @ "v0.9.0"`, does not
  name `openssl` in `moreLinkObjs`, and sets `moreLinkArgs := #["-lssl", "-lcrypto"]` in the
  `lean_exe «quic-tls-check»` block; `lake-manifest.json` is nonempty JSON containing exactly one
  git package object whose `"name"` is `"tls"`, `"url"` is
  `"https://github.com/scidonia/sc-tls-lean.git"`, `"inputRev"` is `"v0.9.0"`, and `"rev"` is
  `"d6496a88f9a08288b9fb418a40144095175deb86"`, and exactly one path package `"quic"` with
  `"dir": "../.."`; the fixture bundle exists and is non-empty, the explicit `-e` control
  confirms the bundle-existence detector reports the present
  `sc-tls-lean-v0.9.0.bundle`, and the superseded `sc-tls-lean-v0.8.0.bundle` is absent;
  `git bundle verify` passes and `git bundle list-heads` lists the annotated tag object
  `784ccd30a9c99d6d81b90dce89d148e4ee5d7503` at `refs/tags/v0.9.0` and
  `d6496a88f9a08288b9fb418a40144095175deb86` at `refs/heads/main`, both refs are fetched into a
  temporary local bare repository, `HEAD` is symbolic to `refs/heads/main`, `refs/tags/v0.9.0`
  resolves to the annotated tag object `784ccd30a9c99d6d81b90dce89d148e4ee5d7503` and peels to
  commit `d6496a88f9a08288b9fb418a40144095175deb86`, and `refs/heads/main` resolves to that
  pinned commit; a fresh temporary copy of the worktree bytes excludes `.git` and `.lake` at
  every depth, is verified identical to the worktree files, contains byte-identical copies of
  the fixture bundle and `tests/contract-package.sh`, and contains no `.git` or `.lake` path;
  under `GIT_CONFIG_COUNT=1`, `GIT_CONFIG_KEY_0="url.file://<bare>.insteadOf"`,
  `GIT_CONFIG_VALUE_0="https://github.com/scidonia/sc-tls-lean.git"`,
  `GIT_CONFIG_GLOBAL=/dev/null`, `GIT_CONFIG_NOSYSTEM=1`, `GIT_ALLOW_PROTOCOL=file`, and
  `GIT_TERMINAL_PROMPT=0`, the positive control
  `git ls-remote https://github.com/scidonia/sc-tls-lean.git refs/heads/main` resolves to the
  pinned commit via the file rewrite and the negative control
  `git ls-remote https://example.invalid/sc-tls-lean.git refs/heads/main` fails without network;
  `nix develop --offline "path:$TREE" -c bash -c 'cd packages/quic-tls && lake build && lake exe quic-tls-check'`
  exits 0 and its output contains a line starting `ok   ` and a line starting
  `all checks passed (`; the fresh copy's `packages/quic-tls/.lake/packages/tls` HEAD equals the
  pinned commit; and the temporary directory is removed on exit.
- **Focused command**:
  ```bash
  bash packages/quic-tls/tests/contract-package.sh
  ```

### FFI1

- **Actor**: repository verifier or gate running
  `bash packages/quic-tls/tests/contract-root-ffi-free.sh` from the repository root.
- **Boundary**: the combined root pure `Quic` package and coexisting `packages/quic-tls` adapter
  package; observed through file search, root `lakefile.lean` content assertions, required RT
  root path and registry assertions, an approved-path drift check over `Quic/` and `tests/`
  against base revision `b9ee97ebc3e44b9e5dffd35e4400e77a804d9648` with a same-run control
  exercising the complete tracked+untracked inventory/filter path on temporary git repositories
  (tracked, untracked, and approved-inventory controls), affirmative search
  controls, and root `lake build` and `lake exe quic-check` exit status.
- **Observable outcome**: the script resolves the repository root from its own path, changes to
  that root, and exits nonzero on any mismatch: `packages/quic-tls/lakefile.lean` exists and
  contains `sc-tls-lean`; `packages/quic-tls/QuicTls/Config.lean` (or
  `packages/quic-tls/QuicTls/Adapter.lean` when present) contains `^import Tls.Handshake`;
  `grep -rnE '^import (ScCrypto|LeanIn|Std\.Async|Tls(\.|$))|@\[extern' Quic tests lakefile.lean`
  produces no matches (exit 1), and `grep -nE '^require|sc-tls|quic-tls' lakefile.lean` produces
  no matches; affirmative controls in the same run find `import Tls.Handshake` in the adapter
  file through the same import/extern pattern, find `structure Handshake (S : Type) where` at
  `Quic/Handshake.lean:64`, and match `@[extern "probe"]` in a temporary file created under
  `mktemp -d` and removed on exit; root `lakefile.lean` names `packages/leanin-quic`, its
  `packages/<name>` path-token census yields only `packages/leanin-quic` while the same
  detector reports `packages/probe-pkg` in a temporary probe file removed on exit, and
  `lakefile.lean` still declares `package quic where`, `version := v!"0.1.0"`,
  `description := "A pure, FFI-free QUIC protocol core for Lean 4; the LeanIn carrier is the separate package leanin-quic."`,
  `keywords := #["quic", "transport", "leanin"]`, `license := "Apache-2.0"`,
  `licenseFiles := #["LICENSE", "NOTICE"]`, `fixedToolchain := true`, `lean_lib Quic`,
  `lean_lib QuicCheckSupport`, `lean_exe «quic-check» where`, `globs := #[.andSubmodules \`Quic]`,
  `globs := #[.submodules \`QuicCheck]`, `root := \`QuicCheck`, `srcDir := "tests"`,
  `supportInterpreter := true`, and `extraDepTargets := #[\`QuicCheckSupport]`; required RT root
  paths `Quic/Connection/Engine/Retry.lean`,
  `tests/QuicCheck/Vectors/ConnectionEngine/Retry.lean`, and
  `tests/QuicCheck/Contracts/ConnectionEngine/Retry.lean` exist as files while
  `tests/QuicCheck/Vectors/ConnectionEngine.lean` imports or names
  `QuicCheck.Vectors.ConnectionEngine.Retry` and
  `tests/QuicCheck/Contracts/ConnectionEngine.lean` imports or names
  `QuicCheck.Contracts.ConnectionEngine.Retry`; the approved-path drift check collects
  `git diff --name-only b9ee97ebc3e44b9e5dffd35e4400e77a804d9648 -- Quic tests` and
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
  staging `Quic/Connection/Engine/Retry.lean` that must report no violation; and
  `nix develop "path:$ROOT" -c bash -c 'lake build && lake exe quic-check'` exits 0, reporting
  whether the root build state was clean or warmed.
- **Focused command**:
  ```bash
  bash packages/quic-tls/tests/contract-root-ffi-free.sh
  ```

### TMAP1

- **Actor**: package consumer importing `QuicTls` through the `quic-tls-check` executable group
  `contract/tls-map1`.
- **Boundary**: public `QuicTls.tlsPhaseOfNative`,
  `QuicTls.nativePhaseOf`, `QuicTls.directionOfNative`, `QuicTls.suiteOfNative`, and
  `QuicTls.eventOfNative` for output and secret events; observed through the executable exit
  status and the `ok   contract/tls-map1 (` output line.
- **Observable outcome**: exact value mapping with every field bound to the native input: each
  native phase maps to its `Quic.TlsPhase` and back; `clientToServer` maps to `.client` and
  `serverToClient` to `.server`; native `aes128GcmSha256`, `chacha20Poly1305Sha256`, and
  `aes256GcmSha384` map to their corresponding `Quic.CipherSuite` values; output events map
  exact `(phase, bytes)` pairs including present-empty and multi-byte payloads for every phase;
  secret events map exact `TrafficSecret` fields `(phase, direction, suite, secret bytes)` for
  handshake and application phases in both directions; a secret carrying `aes256GcmSha384`
  returns `.error .cipherSuiteNotAllowed`; valid secret controls appear before and after the
  refusal.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && out=$(lake exe quic-tls-check) && printf "%s\n" "$out" && printf "%s\n" "$out" | grep -q "^ok   contract/tls-map1 "'
  ```

### TMAP2

- **Actor**: package consumer importing `QuicTls` through the `quic-tls-check` executable group
  `contract/tls-map2`.
- **Boundary**: public `QuicTls.eventOfNative` for completion events and
  `QuicTls.eventsOfNative : List Tls.Handshake.Event → Except Quic.TlsError (List Quic.HandshakeEvent)`;
  observed through the executable exit status and the `ok   contract/tls-map2 (` output line.
- **Observable outcome**: completion translation preserves absent versus present-empty versus
  nonempty peer 0x39 extension payloads (`none` maps to `peerTransportParameters = none`,
  `some []` maps to `some []`, and a nonempty payload maps to those exact bytes) while selected
  ALPN `"h3"` maps to `[0x68, 0x33]` and `"http/1.1"` maps to its exact UTF-8 bytes; an empty
  ALPN returns `.error .alpnNotNegotiated`; a completion with `aes256GcmSha384` returns
  `.error .cipherSuiteNotAllowed`; `eventsOfNative []` returns `.ok []`; an ordered list mixing
  output, secret, and complete events returns them in emission order with exact mapped values;
  a list whose first refusal occurs after valid events returns that first refusal (`.error`)
  with no partial list; valid completion and event-list controls follow the refusals.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && out=$(lake exe quic-tls-check) && printf "%s\n" "$out" && printf "%s\n" "$out" | grep -q "^ok   contract/tls-map2 "'
  ```

### TMAP3

- **Actor**: package consumer importing `QuicTls` through the `quic-tls-check` executable group
  `contract/tls-map3`.
- **Boundary**: public `QuicTls.errorOfNative : Tls.Handshake.Error → QuicTls.Error` and the
  projections `QuicTls.Error.toTlsError`, `QuicTls.Error.toHandshakeError`, and
  `QuicTls.Error.closeCode`; observed through the executable exit status and the
  `ok   contract/tls-map3 (` output line.
- **Observable outcome**: exact constructor and projection results for every native error
  shape: `.keyUpdate` maps to `.binding (.handshake .keyUpdate)` with
  `toTlsError = some (.handshake .keyUpdate)`, `toHandshakeError = some .keyUpdate`, and
  `closeCode = some 0x010a`; `.refused cause (some alert)` for `.untrustedCa`,
  `.hostnameMismatch`, `.protocolVersion`, and `.handshake` with alerts 48, 42, 70, and 120
  maps to `.binding (.handshake (.alert alert))` with `closeCode = some (0x100 + alert)` and
  the matching `toTlsError`/`toHandshakeError` projections; `.peerCertificateRequired (some
  alert)` maps the same way; `.refused cause none` maps to `.native (.refused cause none)` with
  all three projections `none`; `.peerCertificateRequired none`, `.serverCertificate`,
  `.serverKey`, and `.serverKeyCheck` map to `.native` with `toTlsError = none`,
  `toHandshakeError = none`, and `closeCode = none`; valid alert-carrying controls appear
  before and after the alert-less cases.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && out=$(lake exe quic-tls-check) && printf "%s\n" "$out" && printf "%s\n" "$out" | grep -q "^ok   contract/tls-map3 "'
  ```

### TMAP4

- **Actor**: package consumer importing `QuicTls` through the `quic-tls-check` executable group
  `contract/tls-map4`.
- **Boundary**: public
  `QuicTls.processNativeEvents : Quic.TlsConfig → Quic.CryptoPrimitives → List Tls.Handshake.Event → Except Quic.TlsError Quic.TlsResult`;
  observed through the executable exit status and the `ok   contract/tls-map4 (` output line,
  with a deterministic pure `Quic.CryptoPrimitives` stub defined beside the checks.
- **Observable outcome**: `processNativeEvents cfg stub []` returns an empty `TlsResult`; a
  full ordered native stream of plaintext, handshake, and application outputs plus handshake
  secrets in both directions with allowed suites and a completion carrying an encoded peer
  transport-parameters payload and selected ALPN returns an exact `TlsResult` with crypto
  writes bound to `(phase, level, stream, data)`, installed keys bound to
  `(phase, level, direction, suite)` with `PacketKeys` equal to
  `Quic.derivePacketKeys stub alg secret` computed from the same stub, structurally equal peer
  transport parameters, exact selected ALPN bytes, and `complete = true`; refusals paired with
  controls: absent peer 0x39 returns `.error .missingTransportParametersExtension`,
  present-empty payload returns `some {}`, malformed `[0x01, 0x05]` returns
  `.error (.malformedTransportParameters .truncated)`, unoffered or empty selected ALPN
  returns `.error .alpnNotNegotiated`, disallowed completion or secret suite returns
  `.error .cipherSuiteNotAllowed`, early output returns `.error .cryptoInZeroRtt`, early
  secret returns `.error .zeroRttUnsupported`, plaintext secret returns
  `.error .secretPhaseNotApplicable`, and a 31-byte traffic secret returns
  `.error (.crypto .invalidSecretLength)`; a valid full-stream control follows the refusals.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && out=$(lake exe quic-tls-check) && printf "%s\n" "$out" && printf "%s\n" "$out" | grep -q "^ok   contract/tls-map4 "'
  ```

### TADP1

- **Actor**: package consumer driving `QuicTls.adapter` through the `quic-tls-check --group
  contract/tls-adp1` executable group, started by the peer runner with `QUIC_TLS_CA` and no peer
  connected.
- **Boundary**: public `QuicTls.Adapter`/`QuicTls.adapter` operations `start`, `drain`, `feed`,
  `abort`, and `free` with `QuicTls.Config`; observed through the executable exit status and the
  `ok   contract/tls-adp1 (` output line.
- **Observable outcome**: invalid configurations return `.error (.binding
  .cipherSuiteNotAllowed)` for an empty suite offer or `[.aes256GcmSha384]` and
  `.error (.binding .alpnNotNegotiated)` for an empty ALPN offer before any native session is
  opened; a valid client configuration (`host = "localhost"`, `caFile = some (QUIC_TLS_CA)`,
  ALPN `["h3"]`, default suites, nonempty local transport parameters) returns a session with a
  nonempty initial event list where every event is `.output .plaintext bytes`, the concatenated
  plaintext parses as TLSHandshake messages with declared lengths exactly consuming the bytes,
  the first message type is 1 (ClientHello), the first byte is not the TLS record content byte
  `0x16`, and no secret or complete event appears; a no-input `adapter.drain` returns `.ok []`;
  feeding `.application` bytes on the fresh session returns `.error (.native (.refused
  .handshake none))` with `closeCode = none` and `toTlsError = none` and leaves the session
  usable for `abort` returning `.ok []` and `free`; a valid control start after the refusals
  succeeds with the same ClientHello properties.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && bash tests/peer-exchange.sh --group contract/tls-adp1'
  ```

### TADP2

- **Actor**: package consumer driving `QuicTls.adapter` through the `quic-tls-check --group
  contract/tls-adp2` executable group, started by the peer runner with `QUIC_TLS_CA` and no
  peer connected.
- **Boundary**: public `QuicTls.adapter` lifecycle operations `start`, `abort`, `free`, `feed`,
  and `drain` over the upstream `Tls.Handshake.Session` capability; observed through the
  executable exit status and the `ok   contract/tls-adp2 (` output line.
- **Observable outcome**: a same-run control session starts and yields nonempty ClientHello
  events; an abort-target session starts, `adapter.abort` returns `.ok []`, a subsequent
  `adapter.feed` and `adapter.drain` each throw an `IO.Error` naming the native feed/drive
  operation and the aborted state, `adapter.free` twice succeeds without error, and
  `adapter.drain` after free throws an `IO.Error` naming the native drive operation and the
  freed state; eight fresh start/abort/free cycles complete without error; a fresh control
  session starts and aborts cleanly after the free checks.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && bash tests/peer-exchange.sh --group contract/tls-adp2'
  ```

### TADP3

- **Actor**: package consumer driving `QuicTls.adapter.start` through the
  `quic-tls-check --group contract/tls-adp3` executable group started by
  `tests/peer-exchange.sh` with runtime-generated temporary credentials and two independent
  OpenSSL fixture peers (`setup-control` and `setup-affirmative`).
- **Boundary**: public `QuicTls.Adapter`/`QuicTls.adapter` `start` with client/server credential
  configurations (`clientCertFile`/`clientKeyFile`, `serverCertFile`/`serverKeyFile`, `caFile`,
  role) and `QuicTls.Error` projections (`toTlsError`, `toHandshakeError`, `closeCode`); observed
  over one connection to the setup-control peer and against the same-run setup-affirmative peer
  control through `QUIC_TLS_PEER_PORT_SETUP_CONTROL` and
  `QUIC_TLS_PEER_PORT_SETUP_AFFIRMATIVE`.
- **Observable outcome**: every credential refusal returns `.error` from `adapter.start` with no
  session opened and exact projections `toTlsError = none`, `toHandshakeError = none`, and
  `closeCode = none`: client one-sided identity (`clientCertFile` some, `clientKeyFile` none)
  returns `.native (.refused .setup none)`; client malformed certificate
  (`QUIC_TLS_CLIENT_BAD_CERT` with a valid client key) returns
  `.native (.refused .clientCertificate none)`; client malformed key (valid client certificate
  with `QUIC_TLS_CLIENT_BAD_KEY`) returns `.native (.refused .clientKey none)`; client valid
  certificate with mismatched valid key (`QUIC_TLS_SERVER_KEY`) returns
  `.native (.refused .clientKeyCheck none)`; client role carrying server credential fields
  returns `.native (.refused .setup none)`; server one-sided identity (`serverCertFile` some,
  `serverKeyFile` none) returns `.native (.refused .setup none)`; server malformed certificate
  (`QUIC_TLS_SERVER_BAD_CERT` with a valid server key) returns `.native .serverCertificate`;
  server malformed key (valid server certificate with `QUIC_TLS_SERVER_BAD_KEY`) returns
  `.native .serverKey`; server valid certificate with mismatched valid key
  (`QUIC_TLS_CLIENT_KEY`) returns `.native .serverKeyCheck`; and server role carrying client
  identity fields returns `.native (.refused .setup none)`. Every refused `adapter.start` call is
  exercised on one connection to the setup-control peer: if a refused configuration unexpectedly
  returns `.ok (session, events)`, that session's output events are sent to the same peer as
  framed `M` messages with their phase tags before the session is freed and the case fails, so
  the peer's raw-byte detector observes the accidental output; after all refused starts the
  turn-end frame is sent over that same connection and the reports must show `role = server`, no
  `rx_msg` entries, and present-empty `rx_bytes_0`, `rx_bytes_1`, `rx_bytes_2`, and
  `rx_bytes_3`. A same-run affirmative control connects a valid client identity-pair session to
  the setup-affirmative peer and asserts the peer reports nonempty received messages including
  ClientHello type 1, nonempty `rx_bytes_0` and `rx_bytes_2`, and present and verified client
  certificate, proving the zero-byte detector detects messages when present, while the valid
  client identity pair starts and completes; a valid server identity pair starts, aborts
  returning `.ok []`, and frees cleanly.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && bash tests/peer-exchange.sh --group contract/tls-adp3'
  ```

### TPEER1

- **Actor**: package consumer driving `QuicTls.adapter` as a client through the
  `quic-tls-check --group contract/tls-peer1` executable group against the independent OpenSSL
  QUIC-TLS fixture server started by `tests/peer-exchange.sh` with runtime-generated credentials
  under a temporary directory.
- **Boundary**: public `QuicTls.adapter` `start`/`feed`/`drain`/`free` exchanging phase-tagged
  handshake message bytes with the independent peer over loopback TCP framing; peer reports are
  read over the same connection and bound through `QUIC_TLS_CA` and `QUIC_TLS_PEER_PORT`.
- **Observable outcome**: the handshake completes with no refusal and exactly one `.complete`
  event; `selectedAlpn` equals the exact UTF-8 bytes `"h3"` reported by the peer's selected ALPN
  and present in its parsed ClientHello offer; `peerTransportParameters` equals the peer's
  reported nonempty extension-0x39 payload; the peer reports the client extension-0x39 payload
  present and equal to the encoded local transport parameters; every output chunk has no record
  header (`0x15`/`0x16`) and concatenated per-phase outputs parse as TLSHandshake messages with
  declared lengths exactly consuming the bytes; the driver's parsed `(phase,type,length)`
  stream, per-phase output bytes, and `rx_frame_ok` equal the peer's independently parsed
  received message stream; no `.complete` is emitted before the peer's Finished message has been
  fed; `adapter.free` succeeds.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && bash tests/peer-exchange.sh --group contract/tls-peer1'
  ```

### TPEER2

- **Actor**: package consumer driving `QuicTls.adapter` as a server through the
  `quic-tls-check --group contract/tls-peer2` executable group against the independent OpenSSL
  QUIC-TLS fixture client started by `tests/peer-exchange.sh` with runtime-generated credentials
  under a temporary directory.
- **Boundary**: public `QuicTls.adapter` server-role `start`/`feed`/`drain`/`free` with
  `QuicTls.Config.binding.role = .server`, `serverCertFile`/`serverKeyFile` from
  `QUIC_TLS_SERVER_CERT`/`QUIC_TLS_SERVER_KEY`, `caFile = QUIC_TLS_CA`, ALPN `["h3","h2"]`,
  default suites, and nonempty local transport parameters; observed through
  `QUIC_TLS_PEER_PORT`.
- **Observable outcome**: the server handshake completes with exactly one `.complete` whose
  `selectedAlpn` equals the server's first configured preference `"h3"` offered by the peer
  client (which offers `["h2","h3"]` and reports `"h3"` selected) and whose
  `peerTransportParameters` equals the peer client's reported nonempty extension-0x39 payload;
  the fixture client reports its server certificate present and verified against the temporary
  CA and its client certificate presented, and the server completes after verifying that client
  certificate against `QUIC_TLS_CA`; phase-tagged server output chunks parse as TLSHandshake
  messages with exact declared lengths and match the peer client's independently parsed
  received message stream and per-phase bytes; no `.complete` is emitted before the peer's
  Finished message has been fed; `adapter.free` succeeds.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && bash tests/peer-exchange.sh --group contract/tls-peer2'
  ```

### TPEER3

- **Actor**: package consumer driving `QuicTls.adapter` as a client through the
  `quic-tls-check --group contract/tls-peer3` executable group against an independent fixture
  server that writes an OpenSSL keylog at `QUIC_TLS_KEYLOG`.
- **Boundary**: public `QuicTls.adapter` drained `.secret` events and the peer keylog file for
  the same handshake; observed through `QUIC_TLS_CA`, `QUIC_TLS_PEER_PORT`, and
  `QUIC_TLS_KEYLOG`.
- **Observable outcome**: drained secret events include handshake and application phases for
  both directions (`clientToServer` maps to `.client`, `serverToClient` to `.server`); every
  secret event carries the negotiated SHA-256 suite matching the peer's reported negotiated
  suite and 32-byte secret length; each secret's raw bytes equal byte-for-byte the peer keylog
  entry for the corresponding label (`CLIENT_HANDSHAKE_TRAFFIC_SECRET`,
  `SERVER_HANDSHAKE_TRAFFIC_SECRET`, `CLIENT_TRAFFIC_SECRET_0`, `SERVER_TRAFFIC_SECRET_0`);
  no secret from an unnegotiated suite is emitted; the same-run keylog control contains all
  four labels with 32-byte entries.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && bash tests/peer-exchange.sh --group contract/tls-peer3'
  ```

### TPEER4

- **Actor**: package consumer driving `QuicTls.adapter` as a client through the
  `quic-tls-check --group contract/tls-peer4` executable group against independent fixture
  servers reporting parsed ClientHello suite offers and negotiated suites.
- **Boundary**: public `QuicTls.adapter` with default and explicit offered-suite
  `QuicTls.Config`, observed through the peer's parsed ClientHello and negotiated suite and the
  adapter's completion/secret events; local disallowed-suite refusal at `start`.
- **Observable outcome**: the default-suite session presents exactly `[0x1301, 0x1303]`
  (`TLS_AES_128_GCM_SHA256`, `TLS_CHACHA20_POLY1305_SHA256` in order), negotiates the peer's
  reported `aes128GcmSha256`, and its drained secret events carry that suite; the explicit
  `[.chacha20Poly1305Sha256]` session presents exactly `[0x1303]`, negotiates the peer's
  `chacha20Poly1305Sha256`, and its drained secret events carry that suite; a config offering
  `[.aes256GcmSha384]` returns `.error (.binding .cipherSuiteNotAllowed)` from `start` with the
  control peer reporting no subject messages or bytes; a valid control session after the
  refusal completes with the peer reporting its ClientHello.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && bash tests/peer-exchange.sh --group contract/tls-peer4'
  ```

### TPEER5

- **Actor**: package consumer driving `QuicTls.adapter` as a client through the
  `quic-tls-check --group contract/tls-peer5` executable group against three independent
  fixture servers: nonempty extension-0x39 payload, present-empty payload, and stripped
  extension 0x39 with a valid recomputed Finished.
- **Boundary**: public `QuicTls.adapter` config local transport-parameters encoding, completion
  `peerTransportParameters`, and `Quic.decodePeerTransportParameters`; fixture peer's parsed
  client extension 0x39 and reported own payload.
- **Observable outcome**: nonempty run: the peer reports the client extension 0x39 present with
  exact nonempty payload bytes equal to the encoded local transport parameters and sends a
  nonempty extension-0x39 payload; the adapter emits exactly one `.complete` with
  `peerTransportParameters = some` equal to the peer's reported payload; present-empty run:
  empty local transport parameters map to present-empty (`some []`), the peer reports both
  extensions present with length 0, and completion carries
  `peerTransportParameters = some []`; absent run: the peer reports `ext_present=0`, ALPN
  present, and recomputed valid CertificateVerify/Finished; completion carries
  `peerTransportParameters = none` and `Quic.decodePeerTransportParameters none` returns
  `.error .missingTransportParametersExtension`; the three same-run runs distinguish absent,
  present-empty, and nonempty payloads through the same client path.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && bash tests/peer-exchange.sh --group contract/tls-peer5'
  ```

### TVFY1

- **Actor**: package consumer driving `QuicTls.adapter` as a client through the
  `quic-tls-check --group contract/tls-vfy1` executable group against an untrusted-CA peer and
  a trusted-CA control peer, with the runner's independent reference-client alert capture.
- **Boundary**: public `QuicTls.adapter` refusal result, `QuicTls.Error.toTlsError`,
  `toHandshakeError`, `closeCode`, drained events, and `QUIC_TLS_REF_ALERT_UNTRUSTED` from the
  reference-client run against the same untrusted peer configuration.
- **Observable outcome**: the untrusted run returns `.error (.binding (.handshake (.alert
  a)))` where `a` equals the reference-client captured alert, with matching `toTlsError`,
  `toHandshakeError`, and `closeCode = some (0x100 + a)`; no `.complete` is emitted; every
  drained output chunk parses as TLSHandshake messages with no alert or record-header bytes; the
  trusted control completes with exactly one `.complete`, nonempty valid output chunks, and
  peer-reported received messages.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && bash tests/peer-exchange.sh --group contract/tls-vfy1'
  ```

### TVFY2

- **Actor**: package consumer driving `QuicTls.adapter` as a client through the
  `quic-tls-check --group contract/tls-vfy2` executable group against a localhost-SAN peer with
  matching and mismatching host configurations, with the runner's independent reference-client
  alert capture for the mismatch.
- **Boundary**: public `QuicTls.adapter` refusal result and projections, drained events, and
  `QUIC_TLS_REF_ALERT_HOSTNAME` from the reference-client run against the same peer.
- **Observable outcome**: the matching-host run (`host = "localhost"`) completes with one
  `.complete`, nonempty valid output chunks, and peer-reported received messages; the
  mismatched-host run (`host = "other.example"`) returns `.error (.binding (.handshake (.alert
  a)))` with `a` equal to the reference-client captured alert,
  `toHandshakeError = some (.alert a)`, and `closeCode = some (0x100 + a)`; no completion event
  is emitted; drained output parses as valid TLSHandshake messages only with no alert or
  record-header bytes.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && bash tests/peer-exchange.sh --group contract/tls-vfy2'
  ```

### TVFY3

- **Actor**: package consumer driving `QuicTls.adapter` as a client through the
  `quic-tls-check --group contract/tls-vfy3` executable group against a TLS 1.2 downgrade
  fixture peer and a TLS 1.3 control peer, with the runner's independent reference-client
  observation for the downgrade peer.
- **Boundary**: public `QuicTls.adapter` refusal result and projections, drained events, and
  `QUIC_TLS_REF_ALERT_TLS12` (a decimal alert code or `none`) from the reference-client run
  against the downgrade peer.
- **Observable outcome**: the TLS 1.3 control completes with one `.complete` and nonempty valid
  output chunks; the TLS 1.2 downgrade run is refused with no `.complete` event: an alert-carrying
  refusal is `.error (.binding (.handshake (.alert a)))` with `closeCode = some (0x100 + a)` and
  `a` matching the reference alert when the reference client captured one, while an alert-less
  refusal remains `.error (.native (.refused .protocolVersion none))` with `toTlsError = none`,
  `toHandshakeError = none`, and `closeCode = none`; drained output contains only valid
  TLSHandshake messages with no alert or record-header bytes.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && bash tests/peer-exchange.sh --group contract/tls-vfy3'
  ```

### TKUPD1

- **Actor**: package consumer driving `QuicTls.adapter` through the
  `quic-tls-check --group contract/tls-kupd1` executable group after a completed client
  handshake against independent fixture peers that inject post-handshake bytes on request.
- **Boundary**: public `QuicTls.adapter.feed` at `.application` phase, returned `QuicTls.Error`
  projections (`toHandshakeError`, `closeCode`), terminal session lifecycle, and peer-injected
  raw TLS handshake message bytes; observed through `QUIC_TLS_PEER_PORT_KU_WHOLE`,
  `QUIC_TLS_PEER_PORT_KU_SPLIT`, and `QUIC_TLS_PEER_PORT_KU_CONTROL`.
- **Observable outcome**: for a fresh completed session and peer connection per split: the
  whole, split-inside-header, and concatenated NewSessionTicket+KeyUpdate streams return
  `.error (.binding (.handshake .keyUpdate))` with `toHandshakeError = some .keyUpdate`,
  `toTlsError = some (.handshake .keyUpdate)`, and `closeCode = some 0x010a`, and the session is
  terminal (`feed` and `drain` afterward throw operation-naming `IO.Error`); the header-body
  split feeds the 4-byte header `[0x18,0x00,0x00,0x01]` first and returns `.error (.binding
  (.handshake (.alert 10)))` with `toHandshakeError = some (.alert 10)`, `toTlsError = some
  (.handshake (.alert 10))`, and `closeCode = some 0x010a`, the session is terminal, and the
  following body feed throws an operation-naming `IO.Error`; no `.complete` is emitted again;
  four non-KeyUpdate control sessions feed a type-4 NewSessionTicket whose body contains byte 24
  at the same splits and never return `.keyUpdate` (clean processing or `.native` refusal),
  with the injected message stream parsed to verify the observed bytes.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && bash tests/peer-exchange.sh --group contract/tls-kupd1'
  ```
