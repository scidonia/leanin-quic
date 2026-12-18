# leanin-quic

A Lean 4 QUIC stack: a runtime-free QUIC protocol core intended to be machine-checked, with a
carrier package planned to run it on LeanIn's UDP datagram socket.

Status: the pure, FFI-free QUIC core delivers the Q1 wire layer (variable-length integers,
packet-number encoding and reconstruction, long and short packet headers, frames, transport
parameters), the Q3 stream/flow layer (stream IDs, sending and receiving state machines,
flow-control accounting), and connection support from Q4: connection-ID issue and retirement with
unique strictly increasing sequence numbers, active routing, active-only stateless-reset token
lookup, refusal to reuse a stateless-reset token across active and retired entries (RFC 9000
§10.3) with retired entries retaining their issued token value as history, and role-dependent
transport-parameter validation over `Quic.TransportParams` (client-forbidden server-only
parameters, connection-ID correlations, and forbidden value bounds). It contains 11 proof modules
with 29 kernel-checked theorem declarations under `Quic/Proof/`, and the runnable `quic-check`
executable under `tests/` covers 96 groups and 1896 cases. The rest of the connection engine (Q4:
encryption levels, handshake seam, ACK ranges, close, idle timeout, and scripted exchange),
packet protection (Q2), recovery (Q5), the LeanIn carrier (Q6, `packages/quic-leanin`), and the
TLS adapter are not yet built and remain planned. The `preferred_address` transport-parameter model omits the RFC 9000 §18.2 16-byte stateless reset token field; full wire-level `preferred_address` support is deferred to a separate codec repair.
HTTP/3 stays in `sc-http-lean`. `ROADMAP.md` records the exploration: what QUIC requires, what
"verified" should mean here, the proposed layering, the upstream support needed
from `leanin`, `sc-tls-lean`, `sc-crypto-lean` and `sc-http-lean`, and the order of work.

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
nix develop "path:$PWD" -c lake exe quic-check
```

`lake build` builds the pure `Quic` library, the only default target. `quic-check` is the
runnable check executable under `tests/` (96 groups, 1896 cases); it is not part of the default
target, and test and carrier sources stay out of it. Carrier packages remain planned. See
`ROADMAP.md` for the planned layout and `AGENTS.md` for the repository's build and proof
decisions.
