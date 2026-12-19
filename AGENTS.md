# Repository instructions

## Toolchain

`lean-toolchain` pins `leanprover/lean4:v4.35.0`; `flake.nix` provides that exact release in the
dev shell, with a C compiler, OpenSSL, libuv and pkg-config for the crypto FFI adapter and the
TLS bridge and carrier work; the pure library build needs none of them. Run every command that
needs the toolchain through the flake, never an activated shell or `direnv`:

```bash
nix develop "path:$PWD" -c lake build
```

`path:$PWD` names the flake source explicitly, so an uncommitted tree is exercised. Where the
flake cannot be built, run the same commands with the toolchain `lean-toolchain` names and say
which of the two ran.

## Build

- `lake build` builds the `Quic` library: root module `Quic` plus every module under `Quic/`.
  Everything under `tests/` and `packages/` stays out of the default target.
- The runnable check executable is not part of the default target: run
  `nix develop "path:$PWD" -c lake exe quic-check` (241 groups, 8011 cases).
- `packages/quic-crypto` is a separate Lake package that requires the root `quic` package and
  pins `sc-crypto-ffi` v0.2.0 (git rev `8541e02454cc9202f4bc681607d2ef726efc6662`, subdir
  `packages/sc-crypto-ffi`): build and check it with
  `nix develop "path:$PWD" -c bash -c 'cd packages/quic-crypto && lake build && lake exe quic-crypto-check'`
  (457 cases in 26 groups; the executable links OpenSSL with `-lcrypto`). The root `Quic`
  library and root `lakefile.lean` remain FFI-free and never require the package or `ScCrypto`.
  The package's contract checks are `bash packages/quic-crypto/tests/contract-package.sh` (PKG1:
  pinned manifest, offline fixture bundle, fresh package build and check) and
  `bash packages/quic-crypto/tests/contract-root-ffi-free.sh` (FFI1: root paths unchanged and
  free of FFI imports or `@[extern]`).
- The LeanIn carrier is a separate package, `packages/quic-leanin` (LeanIn v0.26.1 pinned).
  Build and check it with
  `nix develop "path:$PWD" -c bash -c 'cd packages/quic-leanin && lake build && lake exe quic-leanin-check'`;
  the executable covers deterministic fake handshake and crypto seams plus a loopback UDP
  exchange.
- `packages/quic-tls` is a separate Lake package that requires the root `quic` package and
  pins `sc-tls-lean` v0.8.0 (git `https://github.com/scidonia/sc-tls-lean.git`, manifest rev
  `766d720d0cc55416b634772b192f807265c2e6c2`): build and check it with
  `nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && lake exe quic-tls-check'`
  (310 pure cases in 17 groups, followed by 12 independent-peer groups run through
  `tests/peer-exchange.sh` against an OpenSSL QUIC-TLS C peer over loopback with credentials
  generated at run time under a temporary directory; the executable links OpenSSL with
  `-lssl -lcrypto`). The `QuicTls` library exposes `QuicTls.Config`, `Mapping`, and the
  concrete IO `QuicTls.Adapter`/`adapter` over `Tls.Handshake.Session` (`start`, `feed`,
  `drain`, `abort`, `free`), with pure event/error mapping and `processNativeEvents`
  projection into `Quic.Tls`; it exposes no pure `Quic.Handshake` value and imports no
  `Std.Async` or `LeanIn`. The root `Quic` library and root `lakefile.lean` remain FFI-free
  and never require the package or `Tls`. The package's contract checks are
  `bash packages/quic-tls/tests/contract-package.sh` (PKG1: pinned manifest, offline fixture
  bundle, fresh package build and check) and
  `bash packages/quic-tls/tests/contract-root-ffi-free.sh` (FFI1: root paths unchanged from
  the base revision and free of FFI imports or `@[extern]`, with root `lake build` and
  `quic-check` green).
- `packages/quic-driver` is a separate Lake package that requires the root `quic` package and
  the three adapter packages by path (`../quic-crypto`, `../quic-leanin`, `../quic-tls`) and
  pins `sc-crypto-ffi` v0.2.0, LeanIn v0.26.1, and `sc-tls-lean` v0.8.0 in its manifest, with
  three tracked offline dependency fixture bundles under `tests/fixtures/`: build and check it
  with
  `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && lake exe quic-driver-check'`
  (nine behavior contract groups, 22 cases, through `tests/driver-check.sh`, which generates
  temporary CA, server, and client credentials with OpenSSL at run time; the executable links
  OpenSSL and libuv with `-lssl -lcrypto -luv`). The `QuicDriver` library exposes
  `DriverError`, `TlsCredentials`, `ClientConfig`, `ServerConfig` (with
  `defaultMintConnectionId`), `ConnectionObservation`, `ReadResult`,
  `QuicDriver.Client.start`, `QuicDriver.Server.start`, and the opaque `ConnectionHandle`
  (`localAddr`, `observation`, `waitEstablished`, `openStream`, `acceptStream`, `close`,
  `closeApplication`, `waitClosed`, `shutdown`), `ServerHandle` (`localAddr`,
  `acceptConnection`, `close`), and `StreamHandle` (`streamId`, `kind`, `closed`, `read`,
  `write`, `flush`, `finish`, `reset`, `stopSending`, `close`). It drives the pure engine
  through a scripted trace of real `QuicTls.adapter` operations, real `QuicCrypto.primitives`,
  and one owner-pinned LeanIn UDP endpoint per client or server with explicit
  `LeanIn.Runtime.Clock` timers; behavior contracts `DRV1`–`DRV9` pin the real loopback
  handshake, idle timeout, connection close, concurrent bidirectional/unidirectional streams
  with bounded reads and FIN, flow control and backpressure, reset/stop-sending lifecycle,
  server refusal isolation, configuration and credential refusals (including mismatched ALPN
  and a peer-rejected handshake), and closing the server with pending accept and close
  waiters; the register `tests/driver-contract.md` names the groups `contract/drv-hs1`
  (1 case), `contract/drv-idle1` (1), `contract/drv-close1` (2), `contract/drv-streams1` (2),
  `contract/drv-flow1` (2), `contract/drv-reset1` (9), `contract/drv-isolate1` (1),
  `contract/drv-refuse1` (3), and `contract/drv-srvclose1` (1). The root `Quic` library and
  root `lakefile.lean` remain FFI-free and unchanged and
  never require the package or its runtime imports. The package's contract checks are
  `bash packages/quic-driver/tests/contract-package.sh` (PKG1: pinned manifest, tracked
  offline dependency fixture bundles, fresh offline package build and check) and
  `bash packages/quic-driver/tests/contract-root-ffi-free.sh` (FFI1: root paths unchanged and
  free of FFI imports or `@[extern]`, with root `lake build` and `quic-check` green).
- `lake build` and `quic-check` are coding and check evidence only: neither performs an
  operational connection or exercises a socket; the pure engine's scripted peer exchanges are
  in-memory value checks, not a live peer or network. The package builds and
  `quic-crypto-check` are likewise vector and contract evidence. `quic-tls-check` and its
  loopback peer exchanges exercise a real TLS 1.3 handshake session against an independent
  OpenSSL C peer on `127.0.0.1` with temporary runtime-generated credentials, never a public
  network; the `QuicTls` library itself performs no socket or network IO. `quic-driver-check`
  exercises real client and server `QuicDriver` connections over loopback UDP (`127.0.0.1`)
  with real TLS 1.3 through `QuicTls.adapter` and `QuicCrypto.primitives`,
  runtime-generated temporary credentials, and an explicit runtime or harness clock, never a
  public network.
- Status: the pure, FFI-free core delivers the Q1 wire core (variable-length integers,
  packet-number encoding and reconstruction, long and short packet headers, frames, transport
  parameters), the Q2 packet-protection layer (caller-supplied crypto primitive interface,
  initial-secret and TLS-secret key schedule, nonce construction, AEAD seal/open, header
  protection, key update, and key-phase and usage limits for AES-128-GCM and
  ChaCha20-Poly1305; the core's AES-256-GCM and `TLS_AES_256_GCM_SHA384` wait for HKDF-SHA384,
  and Retry with its Appendix A.4 integrity vectors is deferred), the Q3 stream/flow core
  (stream IDs, sending and receiving state machines, flow-control accounting, receive-side
  stream-data reassembly with final-size consistency across FIN and RESET_STREAM, STREAM frame
  consumption and production, and `MAX_STREAMS` credit), the pure RFC 9001 TLS binding: the
  fakeable `Quic.Handshake` seam over a raw TLS 1.3 session and the `Quic.Tls` mapping of TLS
  phases to QUIC encryption levels and CRYPTO streams, the `quic_transport_parameters` extension
  (0x39), alerts and binding errors to CRYPTO_ERROR close codes, the cipher-suite allowlist and
  key mapping, and the QUIC key-update rules, connection support from Q4: connection-ID issue
  and retirement with unique strictly increasing sequence numbers, active routing, active-only
  stateless-reset token lookup, refusal to reuse a stateless-reset token across active and
  retired entries (RFC 9000 §10.3) with retired entries retaining their issued token value as
  history, and role-dependent transport-parameter validation over `Quic.TransportParams`
  (client-forbidden server-only parameters, connection-ID correlations, and forbidden value
  bounds), and the pure Q5 recovery core (`Quic/Ack.lean`, `Quic/Recovery.lean`): ACK range and
  ACK delay maintenance and decoding, RTT/EWMA estimation, packet- and time-threshold loss
  detection, PTO with backoff, persistent congestion, NewReno congestion decisions, and
  bytes-in-flight accounting over explicit caller `Time` values, and the pure Q4 connection
  engine (`Quic/Connection/Engine.lean` and `Quic/Connection/Engine/`): a deterministic QUIC
  v1 event/action engine over explicit `Quic.Time` and the `Quic.Handshake`/`Quic.Tls` seam,
  with per-level packet-number spaces and keys, packet assembly and parsing, CRYPTO handshake
  exchange, transport-parameter and connection-ID handling, ACK/recovery/PTO/NewReno
  integration, stream multiplexing and flow control over the stream core, anti-amplification,
  close and idle timeout, scripted client/server exchanges against an independent scripted
  peer (including loss, reorder, duplication, and delay), and kernel-checked engine invariants,
  with 23 proof modules and 75 kernel-checked theorem declarations under `Quic/Proof/` and the
  runnable `quic-check` executable under `tests/` (241 groups, 8011 cases, including RFC 9001
  Appendix A vectors, scripted fake-handshake cases, and packet-protection, TLS-binding,
  connection-support, recovery, and connection-engine behavior contracts). The engine decides
  and returns actions (datagrams to send, timers to arm, stream events, and connection close);
  it never performs IO, reads a clock, or opens a socket. The delivered crypto FFI adapter
  (`packages/quic-crypto`, over pinned `sc-crypto-ffi` v0.2.0) supplies a concrete
  `Quic.CryptoPrimitives` plus raw HKDF, AEAD (AES-128-GCM, AES-256-GCM and ChaCha20-Poly1305),
  AES-ECB/ChaCha20 header-protection blocks and OS random bytes; AES-256-GCM is on the package
  raw surface only, while the core's `CryptoPrimitives` interface maps AES-128-GCM and
  ChaCha20-Poly1305. The LeanIn carrier (Q6, `packages/quic-leanin`) is delivered over LeanIn
  v0.26.1: a client and server carrier on owner-pinned UDP endpoints with destination-CID demux,
  opaque connection and stream handles (`read`/`write`/`flush`/`close` plus
  `finish`/`reset`/`stopSending`), explicit clock timers, close, and typed errors, with
  injectable deterministic fake handshake and crypto seams and a loopback UDP check. The
  delivered TLS handshake adapter (`packages/quic-tls`, over pinned `sc-tls-lean` v0.8.0)
  exposes a concrete IO `QuicTls.Adapter`/`adapter` over `Tls.Handshake.Session` with pure
  `Config` and event/error mapping and `processNativeEvents` projection into `Quic.Tls`, no
  pure `Quic.Handshake` value, and independent OpenSSL peer exchanges with runtime-generated
  temporary credentials; the pure `Quic` library remains FFI-free. The delivered loopback
  connection driver (`packages/quic-driver`) composes the pure engine with
  `QuicCrypto.primitives`, real `QuicTls.adapter` TLS 1.3 sessions, and the LeanIn UDP carrier
  over owner-pinned loopback endpoints with explicit clock timers, exposing typed driver
  errors and configuration, client and server entry points, and opaque connection, server,
  and stream handles for bidirectional and unidirectional streams, bounded reads, buffered
  write/flush/finish, reset/stop-sending, flow control, idle timeout, and connection close;
  `quic-driver-check` runs nine real loopback behavior contract groups (22 cases) with
  runtime-generated temporary credentials, and the package carries PKG1 and FFI1 boundary
  checks. HTTP/3 (in `sc-http-lean`) and independent OpenSSL QUIC peer interop
  (`packages/quic-interop`) remain unbuilt and planned; Retry,
  pure-core AES-256-GCM and `TLS_AES_256_GCM_SHA384`, 0-RTT, connection migration and path
  validation, and pure-core socket behavior remain deferred. The
  `preferred_address` transport-parameter model includes the RFC 9000 §18.2 16-byte stateless
  reset token, encoded after the connection ID and decoded with exact trailing 16-byte parsing.

## Proofs

- The allowed axiom set for a delivered theorem is `{propext, Classical.choice, Quot.sound}`;
  `sorry` and `native_decide` are not accepted.
- A theorem's statement is fixed before proof work; a change to a hypothesis, conclusion, or
  binder is a statement revision, not a proof detail.
- Every delivered theorem carries a non-triviality witness and an axiom report
  (`#print axioms`). Proofs about crypto primitives rest on the stated primitive interface; the
  primitive's byte-level behavior is pinned by known-answer vectors, not by a proof of OpenSSL.
- The pure core imports no `ScCrypto`, `LeanIn`, or `Std.Async`, uses no `@[extern]`, reads no
  clock, and opens no socket. Time, datagrams, and timers reach the core as explicit inputs; the
  carrier and the loopback driver perform the effects, the FFI primitives live in
  `packages/quic-crypto`, and the TLS handshake adapter lives in `packages/quic-tls`.

## Structure

- `Quic` is the root module; `Quic/` holds the pure protocol core.
- `packages/` holds separate runtime packages: `packages/quic-crypto` is the delivered crypto FFI
  adapter exposing `QuicCrypto`; `packages/quic-tls` is the delivered TLS handshake adapter
  exposing `QuicTls`; `packages/quic-leanin/` is the delivered LeanIn carrier package
  (LeanIn v0.26.1 pinned): a client and server carrier over `Udp.PinnedClient` on one owner
  lane, destination-CID demux, opaque connection and stream handles, explicit clock timers,
  close, and typed errors, with deterministic fake handshake and crypto seams and a loopback
  check under its `tests/`; `packages/quic-driver/` is the delivered loopback connection
  driver package exposing `QuicDriver` over the pure engine, `QuicCrypto`, `QuicTls`, and the
  LeanIn UDP carrier, with opaque connection, server, and stream handles, typed errors, real
  TLS 1.3 loopback behavior checks, and offline fixture bundles under its `tests/`.
- `tests/` holds the `quic-check` executable, vector checks, and contract checks, including
  scripted peer exchanges over the pure engine; loopback peer fixtures live in the carrier
  package's own `tests/`, in `packages/quic-tls/tests/`, and in the driver package's `tests/`.
- `ROADMAP.md` records the exploration, decisions, upstream requirements, and sequencing.

## Commits

- The repository's configured identity is used unchanged. No agent, role, or model appears in a
  commit message, trailer, branch, or pull request.
