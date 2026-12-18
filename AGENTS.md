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
  `nix develop "path:$PWD" -c lake exe quic-check` (140 groups, 2305 cases).
- `lake build` and `quic-check` are coding and check evidence only: neither performs a packet
  exchange, handshake, operational connection, or peer behavior, and neither exercises a socket.
- Status: the pure, FFI-free core delivers the Q1 wire core (variable-length integers,
  packet-number encoding and reconstruction, long and short packet headers, frames, transport
  parameters), the Q2 packet-protection layer (caller-supplied crypto primitive interface,
  initial-secret and TLS-secret key schedule, nonce construction, AEAD seal/open, header
  protection, key update, and key-phase and usage limits for AES-128-GCM and
  ChaCha20-Poly1305; AES-256-GCM and `TLS_AES_256_GCM_SHA384` wait for HKDF-SHA384, and Retry
  with its Appendix A.4 integrity vectors is deferred), the Q3 stream/flow core (stream IDs,
  sending and receiving state machines, flow-control accounting, receive-side stream-data
  reassembly with final-size consistency across FIN and RESET_STREAM, STREAM frame consumption
  and production, and `MAX_STREAMS` credit), and the pure RFC 9001 TLS binding: the fakeable
  `Quic.Handshake` seam over a raw TLS 1.3 session and the `Quic.Tls` mapping of TLS phases to
  QUIC encryption levels and CRYPTO streams, the `quic_transport_parameters` extension (0x39),
  alerts and binding errors to CRYPTO_ERROR close codes, the cipher-suite allowlist and key
  mapping, and the QUIC key-update rules, with 15 proof modules and 43 kernel-checked theorem
  declarations under `Quic/Proof/` and the runnable `quic-check` executable under `tests/`
  (140 groups, 2305 cases, including RFC 9001 Appendix A vectors, scripted fake-handshake cases,
  and packet-protection and TLS-binding behavior contracts). The concrete `sc-tls-lean` session
  adapter and driver, the connection engine (Q4), recovery (Q5), and the LeanIn carrier (Q6,
  `packages/quic-leanin`) remain unbuilt and planned; HTTP/3 stays in `sc-http-lean`.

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
- `packages/` is planned to hold runtime adapters; the LeanIn carrier is planned as
  `packages/quic-leanin`.
- `tests/` holds the `quic-check` executable, vector checks, and contract checks; loopback peer
  fixtures and behavior scenarios are planned.
- `ROADMAP.md` records the exploration, decisions, upstream requirements, and sequencing.

## Commits

- The repository's configured identity is used unchanged. No agent, role, or model appears in a
  commit message, trailer, branch, or pull request.
