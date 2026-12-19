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
  `packages/quic-tls/tests/fixtures/sc-tls-lean-v0.8.0.bundle`, and the fresh temporary tree
  boundary `cd packages/quic-tls && lake build && lake exe quic-tls-check`; no network service
  is reachable.
- **Observable outcome**: the script resolves the repository root from its own path, changes to
  that root, and exits nonzero on any mismatch: package files
  `packages/quic-tls/{lakefile.lean,lean-toolchain,lake-manifest.json,QuicTls.lean,QuicTls/Config.lean}`
  exist; package `lean-toolchain` is byte-identical to root `lean-toolchain` and equals
  `leanprover/lean4:v4.35.0`; package `lakefile.lean` sets `fixedToolchain := true`, contains
  the exact lines `require quic from "../.."` and
  `require «tls» from git "https://github.com/scidonia/sc-tls-lean.git" @ "v0.8.0"`, does not
  name `openssl` in `moreLinkObjs`, and sets `moreLinkArgs := #["-lssl", "-lcrypto"]` in the
  `lean_exe «quic-tls-check»` block; `lake-manifest.json` is nonempty JSON containing exactly one
  git package object whose `"name"` is `"tls"`, `"url"` is
  `"https://github.com/scidonia/sc-tls-lean.git"`, `"inputRev"` is `"v0.8.0"`, and `"rev"` is
  `"766d720d0cc55416b634772b192f807265c2e6c2"`, and exactly one path package `"quic"` with
  `"dir": "../.."`; the fixture bundle exists and is non-empty; `git bundle verify` passes and
  `git bundle list-heads`/fetch shows `refs/tags/v0.8.0` at annotated tag object
  `471e4248adc01cf087fbc3f1b77166dfad7f882b` peeling to
  `766d720d0cc55416b634772b192f807265c2e6c2`; a temporary local bare repository materialized
  from the bundle has `refs/heads/main` at the pinned commit and `HEAD` symbolic to
  `refs/heads/main`; a fresh temporary copy of the worktree bytes excludes `.git` and `.lake` at
  every depth and is verified identical to the worktree files; under `GIT_CONFIG_COUNT=1`,
  `GIT_CONFIG_KEY_0="url.file://<bare>.insteadOf"`,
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
  package; observed through file search, comparison of the root paths against base revision
  `b9ee97ebc3e44b9e5dffd35e4400e77a804d9648`, affirmative search controls, and root `lake build`
  and `lake exe quic-check` exit status.
- **Observable outcome**: the script resolves the repository root from its own path, changes to
  that root, and exits nonzero on any mismatch: `packages/quic-tls/lakefile.lean` exists and
  contains `sc-tls-lean`; `packages/quic-tls/QuicTls/Config.lean` (or
  `packages/quic-tls/QuicTls/Adapter.lean` when present) contains `^import Tls.Handshake`;
  `grep -rnE '^import (ScCrypto|LeanIn|Std\.Async|Tls(\.|$))|@\[extern' Quic lakefile.lean`
  produces no matches (exit 1), and `grep -nE '^require|sc-tls|quic-tls' lakefile.lean` produces
  no matches; affirmative controls in the same run find `import Tls.Handshake` in the adapter
  file through the same import/extern pattern, find `structure Handshake (S : Type) where` at
  `Quic/Handshake.lean:64`, and match `@[extern "probe"]` in a temporary file created under
  `mktemp -d` and removed on exit; `git diff --exit-code b9ee97ebc3e44b9e5dffd35e4400e77a804d9648 -- Quic lakefile.lean tests`
  exits 0 and `git status --porcelain -- Quic lakefile.lean tests` is empty; and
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
