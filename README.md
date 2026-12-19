# leanin-quic

A Lean 4 QUIC stack: a runtime-free QUIC protocol core intended to be machine-checked, with a
LeanIn carrier package at `packages/quic-leanin` that runs it on LeanIn's UDP datagram socket.

Status: The pure, FFI-free core delivers the Q1 wire layer (varints, packet numbers, long and
short packet headers, frames, transport parameters), the Q2 packet-protection layer (crypto
primitive interface, initial-secret and TLS-secret key schedule, nonces, AEAD seal/open, header
protection, key update, and key-phase and usage limits for AES-128-GCM and ChaCha20-Poly1305;
the core's AES-256-GCM and `TLS_AES_256_GCM_SHA384` wait for HKDF-SHA384, and Retry with its
Appendix A.4 integrity vectors is deferred), the Q3 stream/flow layer (stream IDs, sending and
receiving state machines, flow-control accounting, receive-side stream-data reassembly with
final-size consistency across FIN and RESET_STREAM, STREAM frame consumption and production, and
`MAX_STREAMS` credit), the pure RFC 9001 TLS binding: the fakeable `Quic.Handshake` seam over a
raw TLS 1.3 session and the `Quic.Tls` mapping of TLS phases to QUIC encryption levels and
CRYPTO streams, the `quic_transport_parameters` extension (0x39), TLS alerts and binding errors
to CRYPTO_ERROR close codes, the cipher-suite allowlist and key mapping, and the QUIC key-update
rules, connection support from Q4: connection-ID issue and retirement with unique strictly
increasing sequence numbers, active routing, active-only stateless-reset token lookup, refusal
to reuse a stateless-reset token across active and retired entries (RFC 9000 §10.3) with retired
entries retaining their issued token value as history, and role-dependent transport-parameter
validation over `Quic.TransportParams` (client-forbidden server-only parameters, connection-ID
correlations, and forbidden value bounds), the pure Q5 recovery core (`Quic/Ack.lean`,
`Quic/Recovery.lean`): ACK range and ACK delay maintenance and decoding, RTT/EWMA estimation,
packet- and time-threshold loss detection, PTO with backoff, persistent congestion, NewReno
congestion decisions, and bytes-in-flight accounting over explicit caller `Time` values, and
the pure Q4 connection engine (`Quic/Connection/Engine.lean` and `Quic/Connection/Engine/`):
a deterministic QUIC v1 event/action engine over explicit `Quic.Time` and the
`Quic.Handshake`/`Quic.Tls` seam, with per-level packet-number spaces and keys, packet assembly
and parsing, CRYPTO handshake exchange, transport-parameter and connection-ID handling,
ACK/recovery/PTO/NewReno integration, stream multiplexing and flow control over the stream
core, anti-amplification, close and idle timeout, scripted client/server exchanges against an
independent scripted peer (including loss, reorder, duplication, and delay), and kernel-checked
engine invariants. It contains 23 proof modules with 75 kernel-checked theorem declarations
under `Quic/Proof/`, and the runnable `quic-check` executable under `tests/` covers 241 groups
and 8011 cases, including RFC 9001 Appendix A vectors, scripted fake-handshake cases, and
packet-protection, TLS-binding, connection-support, recovery, and connection-engine behavior
contracts. The engine decides and returns actions (datagrams to send, timers to arm, stream
events to deliver, and a connection close); it never performs IO, reads a clock, or opens a
socket. The delivered crypto FFI adapter (`packages/quic-crypto`, over `sc-crypto-ffi` v0.2.0)
supplies a concrete `Quic.CryptoPrimitives` plus raw HKDF, AEAD (AES-128-GCM, AES-256-GCM and
ChaCha20-Poly1305), AES-ECB/ChaCha20 header-protection blocks and OS random bytes; the pure
`Quic` library stays FFI-free, and its `CryptoPrimitives` interface maps only AES-128-GCM and
ChaCha20-Poly1305, with AES-256-GCM on the package raw surface. The LeanIn carrier (Q6,
`packages/quic-leanin`) is delivered over LeanIn v0.26.1: a client and server carrier on
owner-pinned UDP endpoints with destination-CID demux, opaque connection and stream handles
(`read`/`write`/`flush`/`close` plus `finish`/`reset`/`stopSending`), explicit clock timers,
close, and typed errors, with injectable deterministic fake handshake and crypto seams and a
loopback UDP check. The concrete `sc-tls-lean` session adapter and driver and HTTP/3 (in
`sc-http-lean`) remain unbuilt and planned; Retry, pure-core AES-256-GCM and
`TLS_AES_256_GCM_SHA384`, 0-RTT, connection migration and path validation, and pure-core socket
behavior remain deferred. The
`preferred_address` transport-parameter model includes the RFC 9000 §18.2 16-byte stateless
reset token, encoded after the connection ID and decoded with exact trailing 16-byte parsing.
`ROADMAP.md` records the exploration: what QUIC requires, what "verified" should mean
here, the proposed layering, the upstream support needed from `leanin`, `sc-tls-lean`,
`sc-crypto-lean` and `sc-http-lean`, and the order of work.

## Intended shape

| piece | runtime | role |
| --- | --- | --- |
| root `quic` | none | wire codecs (variable-length integers, packets, frames), packet protection and key schedule, stream and connection state machines, recovery and flow-control decisions, proofs |
| `packages/quic-crypto` | OpenSSL (`-lcrypto`) | concrete `Quic.CryptoPrimitives` adapter over `sc-crypto-ffi` v0.2.0: HKDF-SHA256 extract/expand/labeled expansion, AES-128/256-GCM and ChaCha20-Poly1305 AEAD, AES-ECB and ChaCha20 header-protection blocks, OS random bytes |
| `packages/quic-leanin` | LeanIn | datagram loop over `LeanIn.Net.Udp.PinnedClient`, timers on the runtime clock, connection demux, stream handles |
| `sc-tls-lean` (external) | none | record-free TLS 1.3 handshake session (TLS phases, exported traffic secrets, opaque extension payload, ALPN, alerts) for QUIC (RFC 9001); v0.8.0 shipped, and the concrete adapter (`packages/quic-tls`) is in progress |
| `sc-http-lean` (consumer) | none | HTTP/3 framing and QPACK over the QUIC stream seam; its transport package drives a QUIC connection |

The core keeps the same split `sc-http-lean` uses: the library defines values and decisions and
performs no I/O; an adapter owns the socket, timers, and executor. HTTP/3 stays in
`sc-http-lean`; this repository aims to be a general-purpose QUIC core and carrier.

## Build

```sh
nix develop "path:$PWD" -c lake build
nix develop "path:$PWD" -c lake exe quic-check
nix develop "path:$PWD" -c bash -c 'cd packages/quic-crypto && lake build && lake exe quic-crypto-check'
nix develop "path:$PWD" -c bash -c 'cd packages/quic-leanin && lake build && lake exe quic-leanin-check'
```

`lake build` builds the pure `Quic` library, the only default target. `quic-check` is the
runnable check executable under `tests/` (241 groups, 8011 cases); it is not part of the default
target, and test and package sources stay out of it. `packages/quic-crypto` is a separate Lake
package that requires the root `quic` package and pins `sc-crypto-ffi` v0.2.0 from
`scidonia/sc-crypto-lean` (`packages/sc-crypto-ffi`); its `lake build` compiles the `QuicCrypto`
adapter library, and `quic-crypto-check` links OpenSSL (`-lcrypto`) and runs its vectors and
behavior contracts (457 cases in 26 groups). The pure `Quic` library and root `lakefile.lean`
remain FFI-free. The package's `packages/quic-crypto/tests/contract-package.sh` and
`packages/quic-crypto/tests/contract-root-ffi-free.sh` verify its pinned manifest and offline
bundle provisioning, and the FFI-free root boundary, respectively. The LeanIn carrier is the
separate `packages/quic-leanin` package (LeanIn v0.26.1 pinned); the package command builds
`QuicLeanin` and runs `quic-leanin-check`, which covers deterministic fake handshake and crypto
seams plus a loopback UDP exchange. The concrete `sc-tls-lean` session adapter and driver
(`packages/quic-tls`) and HTTP/3 remain unbuilt and have no package command. See `ROADMAP.md`
for the planned layout and `AGENTS.md` for the repository's build and proof decisions.
