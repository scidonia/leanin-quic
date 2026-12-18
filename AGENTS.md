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
- `lake build` is compilation evidence only: it proves no packet exchange, handshake, stream, or
  peer behavior, and exercises no socket.
- Status: the repository is an empty scaffold. Only the library root exists; no protocol module
  or carrier package has landed.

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
- `packages/` holds runtime adapters; the LeanIn carrier is planned as `packages/quic-leanin`.
- `tests/` holds executable checks, loopback peer fixtures, and behavior scenarios.
- `ROADMAP.md` records the exploration, decisions, upstream requirements, and sequencing.

## Commits

- The repository's configured identity is used unchanged. No agent, role, or model appears in a
  commit message, trailer, branch, or pull request.
