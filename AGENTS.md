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
  `nix develop "path:$PWD" -c lake exe quic-check` (83 groups, 2239 cases).
- `lake build` and `quic-check` are coding and check evidence only: neither performs a packet
  exchange, handshake, operational connection, or peer behavior, and neither exercises a socket.
- Status: the pure, FFI-free QUIC core delivers the Q1 wire core (variable-length integers,
  packet-number encoding and reconstruction, long and short packet headers, frames, transport
  parameters), the Q3 stream/flow core (stream IDs, sending and receiving state machines,
  flow-control accounting), and the pure Q5 recovery core (`Quic/Ack.lean`, `Quic/Recovery.lean`):
  ACK range and ACK delay maintenance and decoding, RTT/EWMA estimation, packet- and
  time-threshold loss detection, PTO with backoff, persistent congestion, NewReno congestion
  decisions, and bytes-in-flight accounting over explicit caller `Time` values. It has 11 proof
  modules with 21 kernel-checked theorem declarations under `Quic/Proof/` and the runnable
  `quic-check` executable under `tests/` (83 groups, 2239 cases). The recovery core is a single
  packet-number-space state machine with no anti-amplification, packet exchange, handshake,
  connection engine, or socket behavior. Packet protection (Q2), the connection engine (Q4), the
  LeanIn carrier (Q6, `packages/quic-leanin`), and the TLS adapter are not yet built and remain
  planned; HTTP/3 stays in `sc-http-lean`.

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
