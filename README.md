# leanin-quic

A Lean 4 QUIC stack: a runtime-free QUIC protocol core intended to be machine-checked, and a
carrier package that runs it on LeanIn's UDP datagram socket.

Status: scaffold only. `Quic.lean` is an empty library root; no protocol module, proof, carrier
package, or check has landed. `ROADMAP.md` records the exploration: what QUIC requires, what
"verified" should mean here, the proposed layering, the upstream support needed from `leanin`,
`sc-tls-lean`, `sc-crypto-lean` and `sc-http-lean`, and the order of work.

## Intended shape

| piece | runtime | role |
| --- | --- | --- |
| root `quic` | none | wire codecs (variable-length integers, packets, frames), packet protection and key schedule, stream and connection state machines, recovery and flow-control decisions, proofs |
| `packages/quic-leanin` | LeanIn | datagram loop over `LeanIn.Net.Udp.PinnedClient`, timers on the runtime clock, connection demux, stream handles |
| `sc-tls-lean` (external) | none | TLS 1.3 handshake messages and per-encryption-level secrets for QUIC (RFC 9001); currently stream-oriented and needs a QUIC mode |
| `sc-http-lean` (consumer) | none | HTTP/3 framing and QPACK over the QUIC stream seam; its transport package drives a QUIC connection |

The core keeps the same split `sc-http-lean` uses: the library defines values and decisions and
performs no I/O; an adapter owns the socket, timers, and executor. HTTP/3 stays in
`sc-http-lean`; this repository aims to be a general-purpose QUIC core and carrier.

## Build

```sh
nix develop "path:$PWD" -c lake build
```

The library is the only default target; tests, checks, and carrier packages build on demand.
See `ROADMAP.md` for the planned layout and `AGENTS.md` for the repository's build and proof
decisions.
