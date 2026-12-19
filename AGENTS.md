# Repository instructions

## Toolchain

`lean-toolchain` pins `leanprover/lean4:v4.35.0`; `flake.nix` provides that exact release in the
dev shell, with a C compiler, OpenSSL, libuv and pkg-config for the bridge and carrier work that
will need them. Run every command that needs the toolchain through the flake, never an activated
shell or `direnv`:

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
- The LeanIn carrier is a separate package, `packages/quic-leanin` (LeanIn v0.26.0 pinned).
  Build and check it with
  `nix develop "path:$PWD" -c bash -c 'cd packages/quic-leanin && lake build && lake exe quic-leanin-check'`;
  the executable covers deterministic fake handshake and crypto seams plus a loopback UDP
  exchange.
- `lake build` and `quic-check` are coding and check evidence only: neither performs an
  operational connection or exercises a socket; the pure engine's scripted peer exchanges are
  in-memory value checks, not a live peer or network.
- Status: the pure, FFI-free core delivers the Q1 wire core (variable-length integers,
  packet-number encoding and reconstruction, long and short packet headers, frames, transport
  parameters), the Q2 packet-protection layer (caller-supplied crypto primitive interface,
  initial-secret and TLS-secret key schedule, nonce construction, AEAD seal/open, header
  protection, key update, and key-phase and usage limits for AES-128-GCM and
  ChaCha20-Poly1305; AES-256-GCM and `TLS_AES_256_GCM_SHA384` wait for HKDF-SHA384, and Retry
  with its Appendix A.4 integrity vectors is deferred), the Q3 stream/flow core (stream IDs,
  sending and receiving state machines, flow-control accounting, receive-side stream-data
  reassembly with final-size consistency across FIN and RESET_STREAM, STREAM frame consumption
  and production, and `MAX_STREAMS` credit), the pure RFC 9001 TLS binding: the fakeable
  `Quic.Handshake` seam over a raw TLS 1.3 session and the `Quic.Tls` mapping of TLS phases to
  QUIC encryption levels and CRYPTO streams, the `quic_transport_parameters` extension (0x39),
  alerts and binding errors to CRYPTO_ERROR close codes, the cipher-suite allowlist and key
  mapping, and the QUIC key-update rules, connection support from Q4: connection-ID issue and
  retirement with unique strictly increasing sequence numbers, active routing, active-only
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
  it never performs IO, reads a clock, or opens a socket. The concrete `sc-tls-lean` session
  adapter and driver, the crypto FFI adapter, and HTTP/3 (in `sc-http-lean`) remain unbuilt and
  planned; Retry, AES-256-GCM and `TLS_AES_256_GCM_SHA384`, 0-RTT, connection migration and path
  validation, and socket behavior remain deferred. The LeanIn carrier (Q6,
  `packages/quic-leanin`) is delivered over LeanIn v0.26.0: a client and server carrier on
  owner-pinned UDP endpoints with destination-CID demux, opaque connection and stream handles
  (`read`/`write`/`flush`/`close` plus `finish`/`reset`/`stopSending`), explicit clock timers,
  close, and typed errors, with injectable deterministic fake handshake and crypto seams and a
  loopback UDP check. The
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
- The pure core imports no `LeanIn` and no `Std.Async`, reads no clock, and opens no socket.
  Time, datagrams, and timers reach the core as explicit inputs; the carrier performs the effects.

## Structure

- `Quic` is the root module; `Quic/` holds the pure protocol core.
- `packages/` holds runtime adapter packages; `packages/quic-leanin/` is the delivered LeanIn
  carrier package (LeanIn v0.26.0 pinned): a client and server carrier over `Udp.PinnedClient`
  on one owner lane, destination-CID demux, opaque connection and stream handles, explicit clock
  timers, close, and typed errors, with deterministic fake handshake and crypto seams and a
  loopback check under its `tests/`.
- `tests/` holds the `quic-check` executable, vector checks, and contract checks, including
  scripted peer exchanges over the pure engine; loopback peer fixtures live in the carrier
  package's own `tests/`.
- `ROADMAP.md` records the exploration, decisions, upstream requirements, and sequencing.

## Commits

- The repository's configured identity is used unchanged. No agent, role, or model appears in a
  commit message, trailer, branch, or pull request.
