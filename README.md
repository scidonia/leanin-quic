# leanin-quic

A Lean 4 QUIC stack: a runtime-free QUIC protocol core intended to be machine-checked, with a
carrier package planned to run it on LeanIn's UDP datagram socket.

Status: The pure, FFI-free core delivers the Q1 wire layer (varints, packet numbers, long and
short packet headers, frames, transport parameters), the Q2 packet-protection layer (crypto
primitive interface, initial-secret and TLS-secret key schedule, nonces, AEAD seal/open, header
protection, key update, and key-phase and usage limits for AES-128-GCM and ChaCha20-Poly1305;
AES-256-GCM and `TLS_AES_256_GCM_SHA384` wait for HKDF-SHA384, and Retry with Appendix A.4
vectors is deferred), the Q3 stream/flow layer, and the pure RFC 9001 TLS binding: the fakeable
`Quic.Handshake` seam over a raw TLS 1.3 session and the `Quic.Tls` mapping of TLS phases to
QUIC encryption levels and CRYPTO streams, the `quic_transport_parameters` extension (0x39),
TLS alerts and binding errors to CRYPTO_ERROR close codes, the cipher-suite allowlist and key
mapping, and the QUIC key-update rules. It contains 14 proof modules with 35 kernel-checked
theorem declarations under `Quic/Proof/`, and `quic-check` covers 115 groups and 1996 cases,
including RFC 9001 Appendix A vectors, scripted fake-handshake cases, and packet-protection
and TLS-binding contracts. The concrete `sc-tls-lean` adapter/driver, the connection engine
(Q4), recovery (Q5), the LeanIn carrier (Q6, `packages/quic-leanin`) and HTTP/3 (in
`sc-http-lean`) remain unbuilt and planned; `ROADMAP.md` records the exploration and work order.

## Intended shape

| piece | runtime | role |
| --- | --- | --- |
| root `quic` | none | wire codecs (variable-length integers, packets, frames), packet protection and key schedule, stream and connection state machines, recovery and flow-control decisions, proofs |
| `packages/quic-leanin` | LeanIn | datagram loop over `LeanIn.Net.Udp.PinnedClient`, timers on the runtime clock, connection demux, stream handles |
| `sc-tls-lean` (external) | none | record-free TLS 1.3 handshake session (TLS phases, exported traffic secrets, opaque extension payload, ALPN, alerts) for QUIC (RFC 9001); handshake-session branch awaits merge, and the concrete adapter/driver is not yet built |
| `sc-http-lean` (consumer) | none | HTTP/3 framing and QPACK over the QUIC stream seam; its transport package drives a QUIC connection |

The core keeps the same split `sc-http-lean` uses: the library defines values and decisions and
performs no I/O; an adapter owns the socket, timers, and executor. HTTP/3 stays in
`sc-http-lean`; this repository aims to be a general-purpose QUIC core and carrier.

## Build

```sh
nix develop "path:$PWD" -c lake build
nix develop "path:$PWD" -c lake exe quic-check
```

`lake build` builds the pure `Quic` library, the only default target. `quic-check` is the
runnable check executable under `tests/` (115 groups, 1996 cases); it is not part of the default
target, and test and carrier sources stay out of it. Carrier packages remain planned. See
`ROADMAP.md` for the planned layout and `AGENTS.md` for the repository's build and proof
decisions.
