# A QUIC stack for Lean — exploration, layering, and upstream requirements

Status: the pure, FFI-free core delivers the Q1 wire core (variable-length integers,
packet-number encoding and reconstruction, long and short packet headers, frames, transport
parameters), the Q2 packet-protection layer (caller-supplied crypto primitive interface,
initial-secret and TLS-secret key schedule, nonce construction, AEAD seal/open, header
protection, key update, and key-phase and usage limits for AES-128-GCM and ChaCha20-Poly1305;
the core's AES-256-GCM and `TLS_AES_256_GCM_SHA384` wait for HKDF-SHA384), the Q3 stream/flow
core (stream IDs, sending and receiving state machines, flow-control accounting, receive-side
stream-data reassembly with final-size consistency across FIN and RESET_STREAM, STREAM frame
consumption and production, and `MAX_STREAMS` credit), the pure RFC 9001 TLS binding: the
fakeable `Quic.Handshake` seam over a
raw TLS 1.3 session and the `Quic.Tls` mapping of TLS phases to QUIC encryption levels and
CRYPTO streams, the `quic_transport_parameters` extension (0x39), TLS alerts and binding errors
to CRYPTO_ERROR close codes, the cipher-suite allowlist and key mapping, and the QUIC key-update
rules, connection support from Q4: connection-ID issue and retirement with unique strictly
increasing sequence numbers, active routing, active-only stateless-reset token lookup, refusal
to reuse a stateless-reset token across active and retired entries (RFC 9000 §10.3) with retired
entries retaining their issued token value as history, and role-dependent transport-parameter
validation over `Quic.TransportParams` (client-forbidden server-only parameters, connection-ID
correlations, and forbidden value bounds), and the pure Q5 recovery core (`Quic/Ack.lean`,
`Quic/Recovery.lean`): ACK range and ACK delay maintenance and decoding, RTT/EWMA estimation,
packet- and time-threshold loss detection, PTO with backoff, persistent congestion, NewReno
congestion decisions, and bytes-in-flight accounting over explicit caller `Time` values, and
the pure Q4 connection engine (`Quic/Connection/Engine.lean` and `Quic/Connection/Engine/`):
a deterministic QUIC v1 event/action engine over explicit `Quic.Time` and the
`Quic.Handshake`/`Quic.Tls` seam, with per-level packet-number spaces and keys, packet
assembly and parsing, client-side Retry handling (Retry Integrity Tag verification against the
original destination CID, Retry connection-ID and token adoption, Initial key re-derivation,
token-carrying Initial resend with the original destination CID preserved for
transport-parameter validation, at most one Retry, and typed refusals for malformed, duplicate,
or unexpected Retry), CRYPTO handshake exchange, transport-parameter and connection-ID
handling, ACK/recovery/PTO/NewReno integration, stream
multiplexing and flow control over the stream core, anti-amplification, close and idle timeout,
scripted client/server exchanges against an independent scripted peer (including loss, reorder,
duplication, and delay), and kernel-checked engine invariants, with 23 proof modules and 75
kernel-checked theorem declarations under `Quic/Proof/` plus the runnable `quic-check`
executable (249 groups, 8124 cases, including RFC 9001 Appendix A vectors, scripted
fake-handshake cases, and packet-protection, TLS-binding, connection-support, recovery, and
connection-engine behavior contracts) under `tests/`. The engine decides and returns actions
(datagrams to send, timers to arm, stream events, and connection close); it never performs IO,
reads a clock, or opens a socket. The delivered crypto FFI adapter (`packages/quic-crypto`, over
pinned `sc-crypto-ffi` v0.2.0) supplies a concrete `Quic.CryptoPrimitives` plus raw HKDF, AEAD
(AES-128-GCM, AES-256-GCM and ChaCha20-Poly1305), AES-ECB/ChaCha20 header-protection blocks and
OS random bytes; AES-256-GCM is on the package raw surface only, while the core's
`CryptoPrimitives` interface maps AES-128-GCM and ChaCha20-Poly1305. The LeanIn carrier (Q6,
`packages/leanin-quic`) is delivered over LeanIn v0.34.1 (tag commit
`8fd028ee28d00368e40c2fcfad1c31258f4ef099`): client and server carrier on owner-pinned UDP
endpoints, destination-CID demux, opaque connection and stream handles, explicit clock timers,
close, typed errors, deterministic fake handshake and crypto seams, and a loopback UDP check.
The client carrier loop uses the LeanIn #283 owner-lane arms (`Runtime.selectOwner` over a
retained `Submitted.start` UDP receive, a submitted `Mpsc.awaitOwner` mailbox wake on the
strict `Mpsc.attachOwner` route, and an absolute `SelectArm.deadline` arm) with one retained
receive and no per-command stop-token cancellation, while the server carrier loop keeps its
stop-token receive. The delivered TLS handshake adapter (`packages/quic-tls`, over pinned
`sc-tls-lean` v0.9.0) supplies a concrete IO `QuicTls.Adapter`/`QuicTls.adapter` over
`Tls.Handshake.Session` with phase-tagged handshake events, per-direction traffic secrets, the
opaque `quic_transport_parameters` (0x39) slot, ALPN, mapped alerts, verification failures and
`KeyUpdate`, and pure `QuicTls.Config`, mapping and `processNativeEvents` projection into
`Quic.Tls` (no pure `Quic.Handshake` value); the pure `Quic` library stays FFI-free. The
delivered loopback connection driver (`packages/quic-driver`) wires the pure engine,
`QuicCrypto` primitives, real `QuicTls.adapter` TLS 1.3 sessions, and the LeanIn UDP carrier
together over loopback endpoints with explicit clock timers, exposing opaque connection,
server, and stream handles with explicit stream lifecycle and typed causes, bounded send-buffer
backpressure, cancelable/deadline reads and opens, parked `MAX_STREAMS` admission with
peer-credit observation, and directional `ConnectedStream` views for `BufReader` and
`BufferedWriter` (write-view `finish?` mapped to `StreamHandle.finish`, local-release `close`
without a wire frame); its client connection runs a serialized owner-lane session actor
with one retained UDP receive over #283 owner-lane arms (submitted UDP receive, submitted
mailbox wake, and absolute deadline arm), a strict owner wake, a synchronous pure turn hook, a
deterministic explicit-input step seam, owner-lane affinity and typed wrong-lane refusal,
owner-routed control, and idempotent shared `ConnectionHandle` close with shared
concurrent-shutdown completion. The client session also provides an owner-lane synchronous
`LiveTurnHook` over live engine/stream state with a call-scoped `TurnContext`
(`ConnectionSnapshot`, expanded `StreamSnapshot`, `requestTurn`/`requestTurnAt`, owned-copy
`takeData`, partial `write`, all-or-nothing `writeOwned`, lifecycle operations), bounded
`TurnBatch` wakes/events/readable fairness, one coalesced emission per turn, fatal hook error
teardown, and a same-owner-lane direct `StreamHandle` path over `OwnerLaneCell` state that
retains the cross-lane mailbox path and the server queue path, with directional peer
STOP_SENDING (send-side only) and unread complete-response delivery before a following
connection-close/idle-timeout/reset terminal, including a complete `STREAM(data, FIN)`
response coalesced with `RESET_STREAM` in one transition preserved via receive pre-scan/mirror
and delivered before the reset terminal. The driver hot path carries owned `ByteArray` chunks
as ordered `ChunkSlice` entries in send buffers and receive mirrors, adds
`StreamHandle.writeBytes`/`writeOwned`/`readBytes`/`readBytes?` and `ReadBytesResult` while
legacy list `write`/`read`/`read?` convert at the compatibility edge, converts to
`Quic.Bytes` only at the engine boundary with pure core list functions/proofs and the
deterministic `step` seam unchanged, and reuses a driver-owned owner-lane output buffer pool
keyed by exact datagram length with additive `ConnectionObservation.sendBufferReuses`; LeanIn
v0.29's `sendTo` copies each datagram synchronously into its native shim and exposes no native
reusable/pinned output buffer, so reuse is driver-owned scratch only with no zero-copy claim.
Cancelable reads and opens on the client owner lane use a one-shot completion and register
their stop observer and optional absolute deadline on the owner-lane `Runtime.selectOwner` arm
set instead of spawning a race task or allocating a reply `Task.Join`; the server driver loop
uses the owner-lane arm set for parked read/open cancellation arms while its idle receive
remains on the controlled stop-token receive when no retained or per-operation arms are
pending (a hybrid park preserving existing turn timing), with command-join resolutions on the
loop step's owner-lane route and the retained command wake, stop cancellation, and
stop-transition errors on the captured strict owner push. Additive
`ConnectionObservation.cancelArmRegistrations` counts per-operation cancellation arms
registered on parked entries. The driver's client connection is checked by 31 behavior
contract groups (279 cases, including a client Retry handshake over a Retry-issuing peer, the
`BYTE1`–`BYTE12` ByteArray/read/output-buffer scenarios, the `CT1`–`CT6` cancellation
scenarios, and a compiled pinned-body machine check); the unchanged benchmark's before/after
command and observed `live_view_roundtrip` medians, and the CT `--legs=1,5 --warmup=10
--iterations=50` cancellation medians (`cancel_prefired` 18,254 → 4,659 ns,
`cancel_after_park` 21,000 → 25,369 ns, `deadline_expiry` 23,555 → 25,319 ns; hardcoded
leg-5 labels are not implementation evidence), are summarized in `README.md`.
The delivered independent OpenSSL QUIC peer
interop package (`packages/quic-interop`)
drives the delivered server driver against OpenSSL 3.5.8's independent `openssl s_client
-quic` client over loopback with runtime-generated temporary EC P-256 mTLS credentials and
per-run payloads, verifies the live server observation evidence and exact bidirectional
stream bytes, and runs as the last conditional leg of the roadmap gate; its behavior contract
pins `IX1`–`IX6`. HTTP/3 (in `sc-http-lean`) remains planned; server-side Retry generation,
pure-core AES-256-GCM and `TLS_AES_256_GCM_SHA384`, 0-RTT, connection migration and path
validation, and pure-core socket behavior remain deferred.
The `preferred_address` transport-parameter model includes the RFC 9000 §18.2 16-byte stateless
reset token, encoded after the connection ID and decoded with exact trailing 16-byte parsing.
This note records what building leanin-quic takes: what QUIC requires, what "verified"
should mean here, how the pure core and the LeanIn carrier split, the support needed from
sibling repositories, and a proposed order of work.

Revisions this note was measured against:

- `leanin` checkout `v0.20.0` (`b9ec88b`), release tags through `v0.22.1`; the `v0.22.1`
  `LeanIn/Net/Udp.lean` exports the same public datagram operations as the checkout.
- `sc-http-lean` checkout `main` at `cfdd9cf` (`v0.18.1-2-gcfdd9cf`), release tags through
  `v0.23.0`.
- `sc-tls-lean` `v0.8.0` (`766d720d0cc55416b634772b192f807265c2e6c2`).
- `sc-crypto-lean` `v0.1.0`.
- The locked nixpkgs input resolves OpenSSL `3.5.8`, which carries the external QUIC TLS
  interface (`SSL_set_quic_tls_cbs`).
- QUIC: RFC 8999 (version-independent invariants), RFC 9000 (transport), RFC 9001 (TLS),
  RFC 9002 (loss detection and congestion control), RFC 9221 (unreliable datagram extension),
  RFC 9369 (QUIC v2). HTTP/3: RFC 9114, QPACK RFC 9204, HTTP datagrams RFC 9297.

## 1. Verdict

The pure QUIC core and a LeanIn datagram carrier are tractable Lean engineering: Lean already
has the `sc-http-lean` shape to copy (a runtime-free, effect-free core whose decisions are
consumed by runtime-owned pumps), and the wire formats, state machines and invariants are
ordinary data and transition functions. The risk is concentrated elsewhere:

1. **TLS 1.3 at QUIC's message and secret seam.** QUIC does not carry a TLS record stream; the
   handshake rides in `CRYPTO` frames per encryption level, transport parameters travel inside
   a TLS extension, and QUIC derives packet keys from TLS-exported secrets. `sc-tls-lean` v0.8.0
   now exposes the record-free TLS 1.3 handshake session as `Tls.Handshake`. The raw primitive
   belongs there; the RFC 9001 binding (levels, transport parameters, QUIC key labels, alert
   and key-update rules) belongs in `leanin-quic`, whose IO adapter over
   `Tls.Handshake.Session` is delivered as `packages/quic-tls` (with no pure `Quic.Handshake`
   value). This was the largest unknown and was retired by the E0 spike before the core was
   shaped around it.
1. **Scope of "verified".** A clause-by-clause, refined model of all of RFC 9000/9001/9002 is a
   multi-month programme. The useful first target is an executable core with explicit theorem
   obligations per layer and a trusted interface around crypto and TLS, rather than promising a
   full formalization up front.
1. **RFC 9002 recovery and congestion control.** The decisions are stateful and timing-sensitive;
   proving the whole specification is not realistic in the first pass, and testing needs a
   deterministic clock and loss model. Invariants plus scripted simulation are the right start.
1. **Upstream status.** LeanIn ships the UDP datagram client (`Udp.Client` and owner-pinned
   `Udp.PinnedClient`), and v0.24.0 adds the controlled no-loss receive (`RecvFromControls`,
   `recvFromWith?` on both handles, private retained reader + owner-lane composition contract;
   `scidonia/leanin#238` closed). LeanIn v0.28.1 introduced the #283 owner-lane wait-any-of arms
   (`Runtime.selectOwner` over `Submitted.start` receive/mailbox and `SelectArm.deadline` arms)
   and the #284 optional `ConnectedStream.finish?`; LeanIn v0.29.0 (tag commit
   `494592a7937e45527a676d200f78b5e298e671c5`) includes them. The carrier is pinned to LeanIn
   v0.34.1. Remaining LeanIn wants are packet metadata
   for ECN/path validation (`#239`) and batching/throughput (`#178`, `#240`, awaiting measured
   use).
   `sc-crypto-lean` v0.2.0 ships the HKDF/AEAD/header-protection/random primitives in
   `sc-crypto-ffi`. `sc-tls-lean` v0.9.0 ships the record-free TLS 1.3 handshake session as
   `Tls.Handshake` with an independent OpenSSL peer contract (tag `v0.9.0`, annotated tag
   object `784ccd30a9c99d6d81b90dce89d148e4ee5d7503`, commit
   `d6496a88f9a08288b9fb418a40144095175deb86`), pinned by `packages/quic-tls`. `sc-http-lean`
   lacks HTTP/3 and QPACK. Section 5 separates what genuinely does not exist from what exists
   but needs a spike or a doc.
1. **HTTP/3 is separate work.** QPACK's dynamic table and blocking unidirectional streams are a
   substantial codec in `sc-http-lean`, parallel to the existing HPACK work. leanin-quic should
   expose the stream seam H3 needs and stay free of HTTP.

The most valuable early contract is the pure engine's event/action seam: given an event (a
datagram, a TLS secret, a timer, a caller stream write) the core returns new state and actions
(send this datagram, arm this timer, deliver these stream bytes). That seam is what makes
deterministic simulation, LeanIn carrier checks, and later proven invariants all observe the
same protocol.

## 2. What QUIC actually requires

| layer | RFC | what the core must contain |
| --- | --- | --- |
| invariants and wire primitives | 8999, 9000 §16 | variable-length integers (1/2/4/8-byte canonical forms); long/short packet header forms; version negotiation and Retry packets; coaleasced UDP datagrams |
| packet number | 9000 §12.3, 9001 §5.4 | packet number encoding and truncation; reconstruction from a truncated value and expected window; packet number spaces: Initial, Handshake, Application |
| frames | 9000 §19 | PADDING, PING, ACK/ACK_ECN, RESET_STREAM, STOP_SENDING, CRYPTO, NEW_TOKEN, STREAM, MAX_DATA, MAX_STREAM_DATA, MAX_STREAMS (both types), DATA_BLOCKED, STREAM_DATA_BLOCKED, STREAMS_BLOCKED, NEW_CONNECTION_ID, RETIRE_CONNECTION_ID, PATH_CHALLENGE, PATH_RESPONSE, CONNECTION_CLOSE (transport and application), HANDSHAKE_DONE; DATAGRAM (9221) as an extension |
| packet protection | 9001 §5–6 | initial secrets from connection IDs; HKDF-Expand-Label for key, IV, header protection, key update; nonce = IV XOR packet number; AEAD seals with associated header; header protection masking and removal; 1-RTT key update with key phase bit; usage limits; AEAD limits |
| TLS 1.3 integration | 9001 §4, §8 | handshake messages carried in CRYPTO frames per encryption level; transport parameters extension (`quic_transport_parameters`, 0x39); ALPN `h3` for HTTP/3; TLS alerts mapped to QUIC CRYPTO_ERROR connection close; client and server roles; session resumption and 0-RTT deferred; key update driven by the Key Phase bit and the `quic ku` label, not a TLS `KeyUpdate` message |
| transport parameters | 9000 §7.4, 9001 §8.2 | all parameters with validation rules: `original_destination_connection_id`, `max_idle_timeout`, `stateless_reset_token`, `max_udp_payload_size`, `initial_max_data`, `initial_max_stream_data_bidi_local/remote`, `initial_max_stream_data_uni`, `initial_max_streams_bidi/uni`, `ack_delay_exponent`, `max_ack_delay`, `disable_active_migration`, `preferred_address`, `active_connection_id_limit`, `initial_source_connection_id`, `retry_source_connection_id`; forbidden values and role constraints |
| connection state machine | 9000 §2–§10 | handshake state and encryption levels; connection IDs (issue, retire, route); peer address validation and anti-amplification; Retry and token use; idle timeout; connection close (transport/application, in-flight close repetition); version negotiation; stateless reset; path validation and migration deferred |
| streams | 9000 §2–§3, §4 | stream IDs (client/server, bidi/uni, the low-bit scheme); full sending and receiving state machines (Ready/Send/Data/Sent/Reset, Recv/Size Known/Data/Reset, FIN, RESET_STREAM, STOP_SENDING, final size); `MAX_STREAMS` credit; connection and stream flow control (`MAX_DATA`, `MAX_STREAM_DATA`, blocked frames); stream data retransmission via STREAM frames |
| loss detection and congestion control | 9002 | ACK ranges and ACK delay; RTT sample and EWMA; packet threshold and time threshold loss detection; PTO; persistent congestion; congestion control (NewReno minimum: slow start, congestion avoidance, recovery, cwnd minimum, bytes in flight); anti-amplification; handshake confirmation rules; pacing optional |
| extensions | 9221, 9369, 9368 | unreliable datagrams; QUIC v2 version profile (same invariants, different vnums/labels); compatible version negotiation; GREASE and reserved-bit handling |

HTTP/3 belongs in `sc-http-lean`: RFC 9114 framing (`HEADERS`, `DATA`, `CANCEL_PUSH`,
`SETTINGS`, `PUSH_PROMISE`, `GOAWAY`, `MAX_PUSH_ID`), the control stream, QPACK encoder/decoder
streams and dynamic table (RFC 9204), unidirectional vs bidirectional stream roles, request and
response pseudo-header mapping, and cancellation via QUIC resets. H3 is a client of the QUIC
stream seam, not part of this core.

## 3. What "lean-verified" should mean here

Two models are on the table:

- **Executable core as both specification and implementation**, with theorem obligations stated
  per module and checked against that core. This mirrors `sc-http-lean`'s pure core: values and
  transitions are ordinary Lean definitions, and the theorems constrain them.
- **A separate executable specification plus an independent implementation and refinement
  proof**, as `specamqp` does for AMQP. That doubles the surface and is justified only where an
  independent reading is the point.

Recommendation: start with the first. Add a clause/requirement ledger and the RFC's known-answer
vectors as the completeness instrument; keep the option of a second model only for the stream
and flow-control state machines if a proving effort shows the executable core alone hides a
misreading. Do not promise refinement of all of RFC 9000 before the core exists.

Concrete obligations, in the order they become useful:

- **Codecs:** variable-length integer encode/decode round-trips on canonical forms and refuses
  non-canonical encodings; frame decode is total on `ByteArray` and returns a typed refusal on any
  truncated, overlong or reserved input; packet header parse rejects malformed lengths.
- **Packet protection:** packet number encode/truncate/decode reconstructs within the permitted
  window; the nonce derivation is injective on the packet-number range of one key phase, and no
  key phase reuses a packet number; header protection apply/remove is a two-sided inverse
  (stated over the masking interface, not over an implementation of AES).
- **Streams and flow control:** stream IDs allocated by one endpoint are unique and monotone
  within their type/role class; the legal transition relation is closed (no data after FIN or
  reset, FIN is final, reset is terminal); sent offsets never exceed a granted limit; final
  sizes are consistent between `FIN`, `RESET_STREAM`, and the receive accounting; connection
  credit accounts per-stream and total limits without double-counting.
- **Connection:** encryption levels only advance (Initial → Handshake → 1-RTT for sending keys;
  receiving may arrive slightly out of order per RFC 9001 §4.1.4 but keys are installed in the
  spec's order); no packet is built without an installed key; transport-parameter validation
  rejects each forbidden role/value pair; connection ID issue/retire never reuses a sequence
  number; close is absorbing for the connection state.
- **Recovery:** `bytes_in_flight` stays non-negative and equals the accounted unacknowledged
  bytes; `cwnd` stays above the minimum; loss declared by threshold is a subset of sent packets
  not yet acknowledged; ACK ranges are disjoint, ordered and within the sent range; PTO is
  bounded below by the RTT variance rule stated in the model.

The trusted boundary is explicit: OpenSSL's TLS 1.3 handshake and AEAD/HKDF primitives are
trusted interfaces, pinned by known-answer vectors (`RFC 9001` Appendix A packet protection
vectors, RFC 5869 HKDF, RFC 8439 ChaCha20-Poly1305, NIST AES-GCM), not by theorems about
OpenSSL. The proofs do not cover the OS socket, kernel packet loss, or real-time scheduling.
The allowed axiom set for delivered theorems is `{propext, Classical.choice, Quot.sound}` with
non-triviality witnesses and an axiom report, matching the sibling repositories.

## 4. Proposed layering

```mermaid
flowchart TB
  subgraph sc["sc-http-lean (consumer)"]
    H3["Http.H3: framing, control stream, QPACK"]
    AD["H3 adapter over a QUIC connection"]
  end

  subgraph quic["leanin-quic"]
    subgraph pure["Pure core — no IO, no runtime"]
      W["Quic.Varint / Packet / Frame / TransportParams"]
      P["Quic.Crypto / Keys / Protection"]
      S["Quic.Stream: state machine + flow control"]
      C["Quic.Connection / Quic.Tls: spaces, ACK, close, RFC 9001 mapping"]
      R["Quic.Ack / Quic.Recovery: ACK ranges, loss, PTO, congestion decisions"]
      PR["Quic.Proof: invariants"]
    end
    subgraph cryptopkg["packages/quic-crypto"]
      CF["QuicCrypto: Quic.CryptoPrimitives over sc-crypto-ffi"]
    end
    subgraph carrier["packages/leanin-quic"]
      L["LeanIn.Net.Udp.PinnedClient loop, Runtime.Clock timers"]
      D["connection demux, TLS adapter, stream handles, wakeups"]
    end
  end

  subgraph ext["Sibling libraries"]
    TLS["sc-tls-lean: raw TLS 1.3 handshake session (no records)"]
    CRY["sc-crypto-lean: HKDF, AEAD, header protection, random"]
    LN["leanin: UDP PinnedClient, clock, tasks"]
  end

  H3 --> S
  AD --> D
  CF --> CRY
  CF --> pure
  carrier --> LN
  carrier --> TLS
  carrier --> pure
```

### 4.1 Pure core (`Quic`)

The core imports neither `ScCrypto`, `LeanIn` nor `Std.Async`, reads no clock and opens no
socket. The delivered `packages/quic-crypto` package supplies a concrete `Quic.CryptoPrimitives`
over `sc-crypto-ffi` v0.2.0 without adding an FFI dependency to the core. Modules, each arriving
with its own vectors and theorems:

- `Quic.Error`: typed connection, stream, transport, crypto and codec refusals, each naming the
  layer that produced it.
- `Quic.Varint`, `Quic.Packet`, `Quic.Frame`, `Quic.TransportParams`: wire syntax and typed
  codecs; no I/O. The `preferred_address` transport-parameter model includes the RFC 9000 §18.2
  16-byte stateless reset token, encoded after the connection ID and decoded with exact trailing
  16-byte parsing.
- `Quic.Crypto`, `Quic.Keys`, `Quic.Protection`: the caller-supplied primitive interface
  (`CryptoPrimitives`: `hkdfExtract`, `hkdfExpandLabel`, `aeadSeal`, `aeadOpen`, `headerMask`)
  and `AeadAlgorithm` sizes and usage limits for AES-128-GCM and ChaCha20-Poly1305; the
  initial-secret and TLS-secret key schedule and key update, nonce construction, AEAD seal/open,
  header-protection apply/remove, and key-phase and integrity limit state. The interface is a
  structure of pure functions, so the core carries no `IO` or FFI dependency and tests can
  inject deterministic primitives. `randomBytes` is deliberately absent: no packet-protection
  operation uses randomness, and connection-ID and token randomness is deferred to the
  connection-layer work. AES-256-GCM/`TLS_AES_256_GCM_SHA384` wait for HKDF-SHA384; client-side
  Retry handling is delivered in `Quic.Connection.Engine.Retry`, which verifies the Retry
  Integrity Tag over this AES-128-GCM primitive.
- `Quic.Stream`: stream ID allocation, sending/receiving state machines, receive-side
  reassembly and final-size consistency, STREAM frame consumption and production, per-stream and
  connection flow control, `MAX_STREAMS` credit, reset and stop-sending decisions.
- `Quic.Connection` (delivered): the pure connection engine. Its connection-support modules are
  `Quic.Connection.Ids`, which manages connection-ID issue and retirement with unique strictly
  increasing sequence numbers, active routing, active-only stateless-reset token lookup, refusal
  to reuse a stateless-reset token across active and retired entries (RFC 9000 §10.3), and
  retired-entry token history; and `Quic.Connection.Params`, which validates transport
  parameters against role-dependent rules, connection-ID correlations, and forbidden values
  over `Quic.TransportParams`. The engine (`Quic.Connection.Engine` and
  `Quic/Connection/Engine/`) is a deterministic QUIC v1 event/action step function over explicit
  `Quic.Time`: events are received datagrams, timer expiries, caller stream, connection-ID and
  close requests, and TLS handshake results internal to the pure handshake calls; actions are
  datagrams to send, timers to arm, stream events to deliver, and a connection close. It
  provides per-level packet-number spaces and keys, packet assembly and parsing, CRYPTO
  handshake exchange, transport-parameter and connection-ID handling, ACK/recovery/PTO/NewReno
  integration, stream multiplexing and flow control over the stream core, anti-amplification,
  close and idle timeout, and scripted client/server exchanges against an independent scripted
  peer. Time is an explicit input value, never read. TLS is behind the delivered
  `Quic.Handshake` interface over a raw TLS 1.3 handshake session: feed handshake message
  bytes, take outgoing messages in TLS phase order, receive exported traffic secrets, exchange
  one opaque application-extension payload, and read ALPN and alerts. The interface names TLS
  phases, not QUIC encryption levels; the concrete session comes from `sc-tls-lean`, driven by
  the adapter, and tests use a fake.
- `Quic.Handshake` (delivered): the fakeable pure seam over a raw TLS 1.3 handshake session,
  naming TLS phases (`plaintext`, `early`, `handshake`, `application`) rather than QUIC
  encryption levels, with phase-tagged outputs, exported traffic secrets, completion data
  (peer transport parameters and selected ALPN), and typed alert and `KeyUpdate` errors.
- `Quic.Tls` (delivered, pure in the core): the RFC 9001 binding: assigns each handshake
  message to a QUIC encryption level and its CRYPTO stream, encodes and validates the
  `quic_transport_parameters` extension (0x39, absent distinct from present-but-empty), derives
  Initial keys from connection IDs and derives packet protection keys, IVs and
  header-protection keys from the exported TLS secrets with the QUIC labels, allows only
  AES-128-GCM-SHA256 and ChaCha20-Poly1305-SHA256, maps TLS alerts and binding errors to
  CRYPTO_ERROR/close codes (including TLS `KeyUpdate` → 0x010a), and gates key updates to
  1-RTT after handshake confirmation and current-phase acknowledgment.
- `Quic.Ack`, `Quic.Recovery` (delivered): the pure, single-packet-number-space recovery core:
  ACK ranges and ACK delay, ACK field decode, RTT/EWMA estimation, packet- and time-threshold
  loss detection, PTO with backoff, persistent congestion, NewReno congestion decisions, and
  bytes-in-flight accounting, expressed as pure state transitions over the same explicit time.
  The connection engine (`Quic.Connection.Engine`) wraps this core per packet-number space and
  integrates it with packet exchange, loss requeueing, anti-amplification, and explicit-time
  timers.
- `Quic.Proof`: theorem statements and proofs, with the obligations in section 3.

The engine decides; it never sends. A driver feeds it events and executes its actions. That is
the same separation `Http.Engine` uses, and it is what makes scripted loss/reorder tests and the
LeanIn pump comparable.

### 4.2 LeanIn carrier (`packages/leanin-quic`)

The carrier owns the socket, the clock, the executor lane and the driver loop:

- **Socket:** one `LeanIn.Net.Udp.PinnedClient` bound to the local endpoint. A single owner-lane
  loop owns the one admitted `recvFrom`; replies go through `sendTo` to the datagram's source.
  For a client, one loop drives one connection. For a server, the loop demultiplexes datagrams
  by destination connection ID to connection objects, and creates a connection for an Initial
  that carries a server-supported version. No kernel socket is shared between lanes.
- **Timers:** the loop asks the core for the earliest timer and arms it on the injected runtime
  clock (`Runtime.Clock`; the deterministic harness clock in tests), racing the next receive and
  the next caller command.
- **Driver:** accepts caller commands (open stream, write bytes, finish, reset, stop sending,
  close), drives the `Tls.Handshake` session through `Quic.Tls` when the core asks for
  handshake work, feeds the core, executes the returned send actions as UDP datagrams
  (coalescing per the peer's `max_udp_payload_size`), and wakes stream waiters when the core
  emits data, FIN, reset or connection failure.
- **Surface:** an owner-only connection handle with stream handles. Per-stream operations are
  open/accept (bidi and uni), read bounded bytes, write bytes, finish, reset with an application
  error code, stop-sending with an error code, and close. The surface is QUIC-shaped, not
  HTTP-shaped; where it matches LeanIn's `ConnectedStream` semantics a thin adapter can wrap a
  stream, and `Listener`/`Connector` adapters can wrap the connection entry points, but HTTP/3
  needs unidirectional streams and reset codes that a plain byte-stream record does not carry.
- **No runtime policy:** retry, cookie, certificate selection and session resumption policy are
  caller configuration; the carrier does not open public networks in checks.

### 4.3 HTTP/3 in `sc-http-lean`

`sc-http-lean` gains `Http.H3` over a stream seam that `Quic.Stream` satisfies: open a control
stream and two QPACK streams (client unidirectional), send `SETTINGS`, encode/decode `HEADERS`
and `DATA` on request streams, map `Http.Request`/`Http.Response` values, apply `GOAWAY`, and
map cancellation to QUIC resets. The H3 core should be written and checked against an in-memory
stream fake first, so QPACK and framing are not blocked on the QUIC stack being complete. The
transport package that wires H3 to a LeanIn QUIC connection depends on `quic` and
`leanin-quic`; the dependency direction is one-way (`sc-http-lean` → `leanin-quic`), and
`leanin-quic` never imports HTTP.

## 5. Upstream support needed

Part of the exploration's result is what has to change outside this repository. The protocol
stays here; these are the generic capabilities and seams the sibling libraries own.

### 5.1 `leanin`

LeanIn has UDP today: `LeanIn.Net.Udp.Client` and the owner-pinned `Udp.PinnedClient` expose a
bound datagram endpoint with `open` (bind), `sendTo`, `recvFrom maxSize`, `close` and
`localAddr`; `RecvFrom` carries the payload, source address, actual `datagramSize` and the
`truncated` flag; one receive is admitted at a time; and the pinned handle enforces owner-lane
operations with typed `LeanIn.Net.Error`. `Runtime.Clock` and `HarnessClock` also exist with
scheduling and virtual-time advance. That bound handle is already the served endpoint a QUIC
client or single-socket server loop needs: one `recvFrom` loop demultiplexes datagrams by
connection ID and `sendTo` replies on the same handle; no new `Udp.Listener` with an `accept`
step is required, because QUIC's connections are not kernel sockets. LeanIn's transport docs
name QUIC as a non-goal, so the protocol, connection lifecycle and stream model stay in
`leanin-quic`.

LeanIn status and remaining wants:

1. **A cancellable receive that composes with timers — shipped in LeanIn v0.24.0.** The older
   UDP native path had no readiness-only, `MSG_PEEK` or withdrawable receive (`uv_poll_t`
   watched readable only while a native `recvmsg(MSG_TRUNC)` was armed, so racing `recvFrom`
   with `withTimeout`/select was not safe). `scidonia/leanin#238` is closed: v0.24.0
   (merge `1377b35`) adds `LeanIn.Net.Udp.RecvFromControls` (`maxSize := 65536`, optional
   `deadline`, optional `stop`) and `Client.recvFromWith?` / `PinnedClient.recvFromWith?`
   taking `(clock) (controls)` and returning `Task.EAsync LeanIn.Net.Error RecvFrom`, with
   outcomes separating `.ok` from `.error .closed/.deadline/.cancelled/.busy/.io` and the
   `RecvFrom` fields preserved. A private retained reader owns every native receive at the
   65536 cap, publishes into a capacity-one slot, and a controlled call slices by its own
   `maxSize`; a stop or deadline ends only the wait without consuming a datagram. The pinned
   owner-lane composition contract is documented (parked receive + `sendTo` + timer/command
   wakeups on the owner lane, no new helper). LeanIn v0.28.1 introduced the #283 owner-lane arms
   surface used by the carrier client loop and driver client session, and LeanIn v0.29.0
   includes it. The carrier is pinned to LeanIn v0.34.1; `scidonia/leanin#209` covered the
   `PinnedConn` analogue.
1. **Packet metadata (ECN and path validation).** `RecvFrom` and `sendTo` carry no ECN
   codepoint and no local destination address, so ACK_ECN/congestion feedback and connection
   migration/path validation cannot be implemented against the current signatures. LeanIn's
   `recvmsg` path exists only for `MSG_TRUNC` (no control buffer/ancillary data), and sends use
   `sendto`, so metadata needs an additive ancillary-data path with typed unsupported per
   platform. Initial v1 without ECN or migration does not need it; filed as
   `scidonia/leanin#239` for when those items are scoped.
1. **Buffer and batch paths (throughput).** `recvFrom` allocates a payload and reports
   truncation; `sendTo` sends one datagram. A reusable receive buffer is tracked by
   `scidonia/leanin#178` (closed awaiting measured use case, naming QUIC as the candidate
   consumer); batched send is filed as `scidonia/leanin#240` under the same awaiting-use-case
   condition. Neither matters for correctness.
1. **Optional capability adapters.** `LeanIn.Net.Listener`/`Connector` in
   `LeanIn.Net.Capability` are implemented for TCP only. A UDP or QUIC adapter can live in the
   carrier package; it is a uniform-vocabulary convenience, not a LeanIn change.

### 5.2 `sc-tls-lean`

`Tls.Session` is a memory-BIO OpenSSL session for a TLS record stream: it owns record framing,
encrypts and decrypts application bytes, and expects a socket-shaped BIO. QUIC has no TLS
records and no application plaintext handled by TLS: it needs the TLS 1.3 handshake as messages
plus traffic secrets, and it owns packet protection and key updates itself. The raw primitive
`sc-tls-lean` should expose is therefore a record-free, runtime-free **TLS 1.3 handshake
session**, not a QUIC module (filed as `scidonia/sc-tls-lean#19`):

1. **Surface:** a client/server handshake session that takes handshake message bytes in, yields
   the handshake message bytes to send in TLS phase order, exports the handshake and
   application traffic secrets per direction (with the negotiated cipher suite and ALPN),
   accepts and exposes opaque application-extension payloads, reports certificate-verification
   refusals and TLS alerts, and has a terminal release. No record layer, no BIO/socket, no
   application read/write, and no QUIC vocabulary: no encryption levels, CRYPTO frames, QUIC
   key labels (`quic key`/`quic iv`/`quic hp`/`quic ku`), transport-parameter semantics, or
   CONNECTION_CLOSE codes. TLS 1.3 phase order gives the consumer stages; QUIC maps those
   stages to its levels.
1. **Implementation:** OpenSSL's only public message-level handshake surface is its external
   QUIC TLS interface (`SSL_set_quic_tls_cbs` in the locked 3.5.8), whose callbacks are
   QUIC-shaped internally (per-encryption-level callbacks and a transport-parameters callback).
   Use it behind the generic `Tls.Handshake` surface, documenting the internal mapping, and
   keep the exported Lean API record-free and QUIC-free. If the callbacks' level parameter
   cannot be presented as TLS phases, say so at the bridge and keep the interpretation of which
   phase becomes which QUIC level in `leanin-quic`; do not let `sc-tls-lean` acquire QUIC
   constants or packet-protection labels.
1. **Policy stays here:** certificate verification, platform trust store, CA and client-identity
   configuration and the error taxonomy are already solved in `sc-tls-lean`; the handshake
   session reuses them. Structure the API for a server role from the start (HTTP/3 servers and
   connection accept need it) and implement the client first.
1. **Evidence:** a loopback handshake against an independent QUIC peer (ngtcp2/quiche/curl),
   RFC 9001 Appendix A secret vectors checked by the consumer, and the same fail-closed refusal
   checks (untrusted CA, hostname mismatch, missing identity) as the stream session. If the
   handshake session does not fit `Tls.Session`'s safety and release model, keep it a sibling
   module or package rather than bending the stream session.

The RFC 9001 mapping lives in `leanin-quic`: the delivered pure `Quic.Tls` mapping (over the
`Quic.Handshake` seam) covers message-to-level and CRYPTO stream assignment, the transport
parameters extension, QUIC key derivation, alerts to close codes, and key update; the adapter
that drives `Tls.Handshake` is delivered as `packages/quic-tls` (`QuicTls.Adapter`/`adapter`
over `Tls.Handshake.Session` with pure configuration and event/error mapping and
`processNativeEvents` projection into `Quic.Tls`; it exposes no pure `Quic.Handshake` value). A
thin `Tls.Quic` convenience over the raw session could live in either repository later; it is
not the primitive.

Implementation status: `sc-tls-lean` v0.9.0 (tag `v0.9.0`, annotated tag object
`784ccd30a9c99d6d81b90dce89d148e4ee5d7503`, commit
`d6496a88f9a08288b9fb418a40144095175deb86`) exports `Tls.Handshake` (`Phase`
plaintext/early/handshake/application, `Role`, `Direction`, `CipherSuite`, `Secret`, `Complete`,
`Event.output/secret/complete`, error taxonomy with `keyUpdate`, `Config` defaulting to the
SHA-256 suites, `Session.new/feed/drive/drain/abort/free`) and an independent OpenSSL peer
contract. Both client and server roles are present, 0-RTT early yields remain unimplemented as
agreed, and `packages/quic-tls` pins this release.

The boundary agreed with the `sc-tls-lean` side after checking OpenSSL 3.5:

- OpenSSL's only message-level API is the external QUIC TLS interface, whose callbacks are
  QUIC-shaped internally (write/read level tracking via `yield_secret`, a fixed extension 0x39
  slot, no cipher-suite argument in the secret callback). A generic Lean surface still carries
  the key-epoch tag because TLS handshake bytes and secrets belong to a phase; that tag is TLS
  state, not a QUIC encryption level.
- The phase tags are plaintext, early, handshake and application; `Quic.Tls` maps plaintext to
  Initial (Initial keys come from the connection ID, not TLS), early to 0-RTT (deferred),
  handshake to Handshake and application to 1-RTT. No flight-stage scheme: bytes must be
  attributable to the key epoch that protects them.
- One opaque 0x39 payload slot is enough, with absent distinguished from present-but-empty;
  the consumer owns transport-parameter encoding and validation. ALPN is configured through TLS.
- Outbound/local TLS alerts are surfaced as codes and kept out of handshake output (QUIC maps
  them to CONNECTION_CLOSE 0x100 + alert); incoming peer alerts arrive as QUIC CONNECTION_CLOSE
  and only need a terminal session abort. A handshake-complete result is reported separately.
- The session reports the negotiated cipher suite with the yielded secrets. The first client
  offer is TLS_AES_128_GCM_SHA256 (and optionally TLS_CHACHA20_POLY1305_SHA256);
  TLS_AES_256_GCM_SHA384 waits for HKDF-SHA384 in `sc-crypto-lean`.
- Handshake I/O is chunked `(phase, bytes)` in and out, with arbitrary chunk boundaries on
  both sides; the QUIC layer reassembles/deduplicates CRYPTO offsets and sees each byte once in
  order. Drain ordering must expose a newly derived secret before the next phase's protected
  bytes can be fed. Server role lands after the client role with symmetric shared types.
- The `sc-tls-lean` OpenSSL 3.5.8 spike confirmed the ordering: plaintext ClientHello and
  ServerHello, then handshake secrets before handshake-phase I/O, then application secrets as
  each direction's keys are installed; secrets are yielded with the negotiated suite
  queryable at that moment. `Tls.Handshake` therefore carries an explicit cipher-suite
  selection whose default is the SHA-256 set (`TLS_AES_128_GCM_SHA256`,
  `TLS_CHACHA20_POLY1305_SHA256`) rather than OpenSSL's default (which selected AES-256-GCM),
  and `Quic.Tls` also enforces that allowlist.
- The peer transport-parameters payload is surfaced only on handshake complete as
  `Option ByteArray` (absent distinguished from present-but-empty), after certificate and
  Finished verification; early unauthenticated callback data stays internal. NewSessionTicket
  is suppressed while resumption is deferred. A TLS KeyUpdate is rejected as a distinct
  terminal error so QUIC closes with PROTOCOL_VIOLATION instead of a crypto error.

### 5.3 `sc-crypto-lean`

The core depends on a small crypto interface. The primitives below were requested in
`scidonia/sc-crypto-lean#1` and shipped in `sc-crypto-lean` v0.2.0 (`sc-crypto-ffi` only). The
delivered adapter package `packages/quic-crypto` pins v0.2.0 (git rev
`8541e02454cc9202f4bc681607d2ef726efc6662`, subdir `packages/sc-crypto-ffi`) and links
`-lcrypto`, while the pure `Quic` core stays FFI-free; its `QuicCrypto` module exposes
`QuicCrypto.primitives : Quic.CryptoPrimitives` plus the raw primitives (`hkdfExtract`,
`hkdfExpand`, `hkdfExpandLabel`, package `AeadAlgorithm` with AES-128-GCM, AES-256-GCM and
ChaCha20-Poly1305, `aeadSeal`/`aeadOpen`, `aesEcbEncryptBlock`, `chacha20Block`, `randomBytes`
and `RandomError`), and `quic-crypto-check` runs 457 cases in 26 groups. The
TLS_AES_256_GCM_SHA384 suite also needs HKDF-SHA384, deferred with that suite:

1. **HKDF** with SHA-256: extract and expand, plus (or letting the core construct) RFC 8446
   `HKDF-Expand-Label` with the `tls13 ` label prefix and `quic key`/`quic iv`/`quic hp`/
   `quic ku` labels.
1. **AEAD:** AES-128-GCM, AES-256-GCM and ChaCha20-Poly1305, with the nonce and associated-data
   API QUIC needs.
1. **Header protection:** low-level AES-ECB single-block encryption and ChaCha20 block at a
   caller-supplied counter and nonce; QUIC's sample offsets, counter/nonce derivation and
   5-byte extraction stay in the consumer.
1. **Random bytes:** an OS CSPRNG route (`randomBytes : Nat → IO (Except CryptoError ByteArray)`)
   for connection IDs, initial salts, tokens and stateless reset tokens (never a Lean RNG).
1. Known-answer vectors from RFC 9001 Appendix A and the primitive RFCs in its gate. Shipped
   shape in v0.2.0: the four primitives are `sc-crypto-ffi`-only (the pure package keeps its
   existing surface and cannot be required alongside the FFI package), with typed `CryptoError`
   cases, an `AeadAlgorithm` selector, HKDF extract/expand plus the labeled helper, low-level
   AES-ECB/ChaCha20 block operations, and `randomBytes : Nat → IO (Except CryptoError ByteArray)`.
   A pure implementation can come later; the QUIC proofs rest on the primitive's stated
   semantics, not on a verified primitive at first.

### 5.4 `sc-http-lean`

1. **HTTP/3 core** under `Http/H3` with QPACK (RFC 9204): static table, dynamic table with
   blocked streams, encoder/decoder unidirectional streams, `SETTINGS`, control stream,
   request/response bidi stream mapping, `GOAWAY`, `MAX_PUSH_ID`, cancellation and error codes.
   QPACK is not HPACK and should not be forced into `Http/H2/Codec/Hpack`; the existing
   HPACK/Bytes helpers are a reference for style and Huffman handling, not a substitute.
1. **The stream seam** declared early: H3 needs open-bidirectional, open-unidirectional,
   accept, read, write, finish, reset, stop-sending and typed stream/connection errors, plus
   connection-level close and ALPN `h3`. Having the seam as an interface lets `Http.H3` be
   checked over an in-memory fake QUIC carrier before the LeanIn carrier is complete, and lets
   `leanin-quic` keep its stream API free of HTTP concepts.
1. **Adapter package** wiring the H3 core to a `leanin-quic` connection (client first; server
   when the QUIC server path lands), with loopback interop against `nghttp3`/curl.
1. HTTP/3 uses `Http.Request`/`Http.Response` values where the mapping is shared; HTTP/3's
   header rules (no connection-specific fields, lowercase field names on the wire, pseudo-header
   ordering) stay in the H3 module.

## 6. Decisions to settle before implementation

| decision | recommendation | why |
| --- | --- | --- |
| Handshake ownership | `sc-tls-lean` exposes a record-free TLS 1.3 handshake session (messages by TLS phase, exported secrets, opaque extension payload, ALPN, alerts; no records or QUIC vocabulary). `leanin-quic` owns the RFC 9001 mapping in `Quic.Tls` and the adapter that drives `Tls.Handshake`; OpenSSL's external QUIC callbacks are an implementation detail inside the `sc-tls-lean` bridge. | TLS is a general primitive and belongs with TLS policy and verification; QUIC's binding is protocol work in this repository; the pure core stays FFI-free and testable with a fake handshake. |
| Crypto ownership | Core defines primitive interface; implementation in `sc-crypto-lean` (FFI first, vectors pinned). | One shared crypto package; the core can use deterministic test primitives. |
| Core shape | Pure event/action engine with explicit time; carrier pumps it. | Mirrors `Http.Engine`; enables deterministic simulation and proofs over transitions. |
| Verification scope | Executable core + per-layer theorem obligations + clause/vector ledger; no independent reference implementation at first. | Full RFC refinement is not a first milestone; concrete invariants catch the dangerous classes (nonce reuse, flow-control overrun, illegal transitions). |
| Stream API | QUIC-shaped streams (bidi/uni, FIN, reset, stop-sending, error codes, backpressure) separate from H3. | H3 needs uni streams and resets; a plain byte-stream interface would hide them. |
| Version/scope | RFC 9000 v1 both roles; v2 as a version profile later; 0-RTT, migration, ECN, server-side Retry generation, stateless reset, datagrams deferred behind named items (client-side Retry delivered in Milestone 6 RT). | H3 client needs v1 + streams + TLS + recovery; the rest should not dilute the first cut. |
| Where HTTP/3 lives | `sc-http-lean` only; `Http.H3` over an in-memory seam first, adapter to `leanin-quic` second. | Keeps leanin-quic general-purpose and makes QPACK work parallelizable. |

## 7. Proposed order of work

Items can overlap once their interfaces are fixed; the first three are the risk-retirement pass.

| id | outcome | depends on | profile |
| --- | --- | --- | --- |
| S0 | Repository scaffold: buildable `Quic` library, flake, documentation, this exploration | — | done |
| E0 | TLS 1.3 handshake spike in `sc-tls-lean` scratch: a record-free handshake session over OpenSSL 3.5's external QUIC TLS callbacks completes a loopback handshake against an independent peer, exports traffic secrets, exchanges opaque extension payloads and ALPN; pin the generic `Tls.Handshake` surface and verify no QUIC constants leak into it | — | Assurance |
| E1 | Crypto support in `sc-crypto-lean`: HKDF/Expand-Label, AES-GCM, ChaCha20-Poly1305, header-protection masks, CSPRNG, RFC vectors | — | Standard |
| Q1 | Pure wire layer: varint, packet headers, packet-number encoding/reconstruction, frame and transport-parameter codecs; canonical-form and totality theorems; RFC vectors | S0 | Assurance |
| Q2 | Packet protection: initial secrets, key schedule, nonce, AEAD/header protection over the crypto seam, key update; RFC 9001 Appendix A vectors; nonce and key-phase theorems | Q1, E1 | Assurance |
| Q3 | Stream and flow-control machine: IDs, send/receive states, FIN/reset/stop-sending, `MAX_*` credit; transition-safety and no-overrun theorems | Q1 | Assurance |
| Q4 | Connection engine: connection state over encryption levels and the delivered `Quic.Handshake`/`Quic.Tls` binding, per-level packet-number spaces and keys, packet assembly/parsing, CRYPTO handshake exchange, connection IDs, transport-parameter validation, ACK/recovery/PTO/NewReno integration, stream multiplexing and flow control, anti-amplification, close, idle timeout, and deterministic scripted-exchange simulation against an independent scripted peer. Delivered as `Quic.Connection.Engine` with behavior contracts and kernel-checked invariants (`Quic/Proof/ConnectionEngine`) | E0, Q2, Q3 | Assurance |
| Q5 | Recovery: ACK ranges/delay, RTT/EWMA, loss detection, PTO, persistent congestion, NewReno, bytes-in-flight, anti-amplification; invariants plus a deterministic loss/reorder/time simulation. Pure single-space core delivered (`Quic/Ack`, `Quic/Recovery`, `Quic/Proof/Ack`, `Quic/Proof/Recovery`) with explicit-clock vector/contract checks; anti-amplification and connection-integrated simulation are delivered in the Q4 connection engine (`Quic.Connection.Engine.Recovery`, scripted exchange checks) | Q4 | Assurance |
| Q6 | LeanIn carrier `packages/leanin-quic`: UDP loop, demux, timers, stream handles, connect and close; loopback exchange against an independent QUIC peer; owner-lane and deadline checks | Q4, Q5, LeanIn v0.24.0 | Assurance |
| H1 | HTTP/3 core in `sc-http-lean`: `Http.H3` framing, control stream, QPACK over an in-memory stream seam; vectors and malformed-input checks | stream seam agreed | Assurance |
| H2 | H3 client adapter over `leanin-quic`; loopback interop with `nghttp3`/curl; H3 over LeanIn carrier | Q6, H1 | Assurance |
| L1 | Server-side connection accept in the carrier (demux on one bound endpoint), server TLS role | Q6, E0 | Assurance |
| X1+ | Optional extensions, each its own item: 0-RTT, connection migration and path validation, ECN, server-side Retry generation/token issuance and stateless reset, QUIC v2, datagrams, H3 server and extended CONNECT | core | as scoped |

Codec repair (delivered): the `preferred_address` transport-parameter model in
`Quic.TransportParams` carries the RFC 9000 §18.2 16-byte `statelessResetToken` field on
`PreferredAddress`, encodes it after the connection ID, and decodes the required trailing
16 bytes with exact end-of-value parsing. `validPreferredAddress`/`preferredAddressError` and the
downstream `Quic.Connection.Params` structural validation refuse malformed token forms through
typed errors, covered by updated vectors, behavior contracts and kernel-checked invariants.

Gate shape follows the sibling repositories: pure checks and kernel-checked theorem modules run
through `nix develop "path:$PWD" -c ...`; behavior is shown with loopback peers the check starts
and reaps, never a public network or a language model; proofs pass an axiom audit restricted to
`{propext, Classical.choice, Quot.sound}`. A build is never treated as behavior evidence.

## 8. Interop and fixtures

- **Known-answer vectors:** RFC 9001 Appendix A (initial secrets, Retry integrity, header
  protection, protected packets, ChaCha20 and AES-GCM examples), RFC 9000 packet/varint/frame
  examples, RFC 5869 and RFC 8439 for primitives.
- **Independent peers:** `ngtcp2`/`nghttp3` and `quiche` (and `curl` with HTTP/3) built as
  loopback peers under temporary directories; an OpenSSL 3.5 QUIC peer for the TLS seam. Add
  these to the dev shell when interop work starts so the library build stays free of them.
- **Deterministic simulation:** scripted loss, reordering, duplication, delay and timers against
  the pure engine, with no live clock; only one bounded real-clock deadline case in the carrier
  check, as the HTTP suite does.
- **Malformed corpus:** truncated headers, non-canonical varints, reserved bits, invalid frame
  lengths, flow-control overruns, illegal stream transitions; every refusal typed and paired
  with a valid control in the same run.

## 9. Risks and unknowns

1. **OpenSSL 3.5 external QUIC TLS callbacks** — the feasibility, API stability and threading
   model of `SSL_set_quic_tls_cbs` for a non-OpenSSL transport are untested here, and the
   callbacks are QUIC-shaped internally. E0 is deliberately before Q2/Q4: prove the handshake
   against a real peer and settle how the bridge presents TLS phases without leaking QUIC
   levels or labels into `sc-tls-lean`'s API.
1. **Verification effort** — proving RFC 9002 and the full connection state machine can grow
   without bound. Fix the per-layer theorem list and review it before writing proofs; keep
   crypto/TLS outside the trusted boundary but inside the vector gate.
1. **LeanIn UDP concurrency and timers** — the single-receive `PinnedClient`, owner-lane rules
   and clock races must be checked against the carrier loop design; a gap here is an upstream
   change request, not a reason to fold QUIC into LeanIn.
1. **QPACK blocking** — the H3 codec's dynamic table with blocked streams and per-stream
   unidirectional flows is the largest piece inside `sc-http-lean`; start with static-table and
   small-dynamic-table cases over a fake stream seam.
1. **Performance** — batching, GSO, buffer reuse and pacing are deferred until correctness and
   interop hold on loopback; the first carrier will be one receive loop per bound endpoint on
   the owner lane and will not promise throughput parity with C stacks.
1. **Scope creep** — "general-purpose QUIC" invites 0-RTT, migration, multipath, datagrams and
   server features before a client can complete an H3 request. The ordering in section 7 keeps
   the client-to-H3 path as the spine and names each extension separately.

## 10. Milestone 2 core layers

Milestone 1 delivered the pure wire and stream/flow primitives. Milestone 2 builds the next
independent core layers before the connection engine converges them:

- **P2 — Packet protection and key schedule.** Initial secrets, QUIC key/IV/header-protection
  and key-update derivation, nonce construction, AEAD and header protection over an injectable
  primitive seam, key phases, and usage limits. Pinned by RFC 9001 Appendix A vectors and
  kernel-checked protection theorems.
- **SD — Stream data and stream limits.** Send and receive data handling over the Q3 state
  machines: reassembly, final-size consistency, STREAM frame consumption/production, and
  `MAX_STREAMS` credit.
- **RC — ACK processing and recovery.** ACK range sets, RTT/ACK-delay accounting, packet and
  time-threshold loss detection, PTO, persistent congestion, NewReno congestion decisions, and
  bytes-in-flight accounting with explicit time.
- **CS — Connection support.** Connection-ID issue/retire and sequence-uniqueness management,
  stateless-reset token handling, and role-dependent transport-parameter validation.
- **TB — RFC 9001 TLS binding (delivered, pure core).** The `Quic.Handshake` seam and
  `Quic.Tls` mapping: TLS phase to QUIC encryption level and CRYPTO stream assignment, the
  `quic_transport_parameters` extension (0x39, absent distinct from present-but-empty), alerts
  and binding errors to CRYPTO_ERROR/close codes (including TLS `KeyUpdate` → 0x010a), the
  cipher-suite allowlist (AES-128-GCM-SHA256, ChaCha20-Poly1305-SHA256) and key mapping, and
  the QUIC key-update rules (1-RTT only, after handshake confirmation, after current-phase
  acknowledgment for subsequent updates; TLS `KeyUpdate` forbidden). It consumes the
  packet-protection interface from P2 and is checked with scripted fake-handshake cases,
  behavior contracts and kernel-checked invariants; the concrete `sc-tls-lean` handshake
  adapter is delivered as `packages/quic-tls`, and the loopback connection driver is
  delivered as `packages/quic-driver` in Milestone 5.

Packet protection (P2), stream data (SD), recovery (RC), and connection support (CS) are
independent and may land concurrently. TB depends on P2. The shared registry files
(`Quic.lean`, `Quic/Error.lean`, `tests/QuicCheck/Vectors.lean`,
`tests/QuicCheck/Contracts.lean`) and status documentation (`README.md`, `AGENTS.md`,
`ROADMAP.md`) are advisory shared surfaces: items add separate imports, entries, and prose,
which are merged and re-gated. The crypto FFI adapter (`packages/quic-crypto`), the LeanIn
carrier (`packages/leanin-quic`), and the TLS handshake adapter (`packages/quic-tls`) are
delivered in Milestone 4; the loopback connection driver is delivered in Milestone 5 as
`packages/quic-driver`, while HTTP/3 stays in `sc-http-lean`.

## 11. Milestone 3 connection engine

Milestone 2 delivered the pure protocol layers; Milestone 3 delivers the repaired
`preferred_address` codec and the pure connection engine. Both items run against the
delivered pure interfaces; no socket, clock, FFI, real TLS session, or LeanIn carrier is part
of this milestone.

- **PA — `preferred_address` codec repair (delivered).** The RFC 9000 §18.2 16-byte stateless
  reset token is part of `PreferredAddress`, encoded after the connection ID, decoded with exact
  trailing 16-byte parsing, and malformed forms are rejected through typed errors;
  transport-parameter and connection-parameter validation, vectors, behavior contracts, and
  kernel-checked invariants cover the token.
- **CE — Pure connection engine (delivered).** Integrates the delivered wire,
  packet-protection, stream, recovery, TLS-binding and connection-support layers into a
  deterministic QUIC v1 event/action connection engine over explicit time and the
  `Quic.Handshake`/`Quic.Tls` seam:
  per-level packet-number spaces and keys, packet assembly and parsing, CRYPTO handshake
  exchange, transport-parameter and connection-ID handling, ACK/recovery/PTO/NewReno
  integration, stream multiplexing over the stream core, anti-amplification, close and idle
  timeout. Scripted client/server exchanges against an independent scripted peer and
  kernel-checked engine invariants provide the evidence: six engine invariants
  (`StreamTable.write_flow_control`, `StreamTable.openStream_fresh`,
  `PacketSpace.onAck_preserves_wellFormed`, `State.antiAmplification_preserved`,
  `State.idleTimeout_closes`, `State.closed_no_send`) hold with allowed axioms, and the engine
  contracts and scripted exchanges are checked through `quic-check` (249 groups, 8124 cases
  overall; 23 proof modules with 75 kernel-checked theorem declarations).

CE consumes the transport-parameter interface (`TP`) owned by PA, so the two items serialize:
PA's codec repair is delivered, and the connection engine is the only pure item that could
follow without the runtime adapters; it is now delivered.

The crypto FFI adapter (`packages/quic-crypto`), LeanIn carrier (`packages/leanin-quic`), and TLS
handshake adapter (`packages/quic-tls`, pinned to `sc-tls-lean` v0.9.0) are delivered with
injectable fake handshake and crypto seams; the loopback connection driver is delivered as
`packages/quic-driver` in Milestone 5, while HTTP/3 remains in `sc-http-lean`.

## 12. Milestone 4 runtime adapters and carrier

Milestone 3 delivered the pure connection engine. Milestone 4 adds the runtime package
boundaries while keeping the `Quic` library FFI-free: the concrete crypto primitive adapter
(`packages/quic-crypto`), the LeanIn UDP carrier (`packages/leanin-quic`), and the concrete TLS
adapter (`packages/quic-tls`). Each is a separate Lake package under `packages/` pinning a
published sibling release (`sc-crypto-ffi` v0.2.0; LeanIn v0.34.1; `sc-tls-lean` v0.9.0). All
three adapter packages are delivered; the loopback connection driver (`packages/quic-driver`) is
delivered in Milestone 5 over them, and HTTP/3 stays in `sc-http-lean`.

- **CR — Crypto FFI adapter (delivered).** `packages/quic-crypto` requires the root `quic`
  package from `../..` and pins `sc-crypto-ffi` v0.2.0 (git
  `https://github.com/scidonia/sc-crypto-lean.git`, subdir `packages/sc-crypto-ffi`, manifest
  rev `8541e02454cc9202f4bc681607d2ef726efc6662`). Its public `QuicCrypto` module exposes
  `QuicCrypto.primitives : Quic.CryptoPrimitives` (HKDF-SHA256 extract and empty-context labeled
  expansion, AES-128-GCM and ChaCha20-Poly1305 seal/open, and the 5-byte header mask) plus the
  raw primitives `hkdfExtract`, `hkdfExpand`, `hkdfExpandLabel`, package `AeadAlgorithm`
  (`aes128Gcm`, `aes256Gcm`, `chacha20Poly1305`) with `aeadSeal`/`aeadOpen`,
  `aesEcbEncryptBlock`, `chacha20Block`, `RandomError`, and `randomBytes`. `quic-crypto-check`,
  linked with `-lcrypto`, runs 457 cases across 26 groups: known-answer vectors for HKDF, AEAD,
  AES-ECB/ChaCha20 blocks and random bytes; RFC 9001 Appendix A.1/A.2/A.5 vectors and
  malformed/limit inputs; and pinned behavior contracts `contract/hkdf1` (33 cases),
  `contract/aead1` (76), `contract/hp1` (32), `contract/rng1` (5), `contract/adapt1` (22), and
  `contract/adapt2` (76). `packages/quic-crypto/tests/contract-package.sh` (PKG1) verifies the
  package files, toolchain, manifest pin and offline fixture-bundle provisioning in a fresh
  package build, and `contract-root-ffi-free.sh` (FFI1) verifies the root paths remain
  FFI-free with required root paths and approved-path drift checks against the base revision
  and root `lake build` and `quic-check` green (249 groups, 8124 cases). AES-256-GCM is on the
  package raw surface only; the pure `Quic` library remains FFI-free with AES-128-GCM and
  ChaCha20-Poly1305. Client-side Retry handling is delivered in the pure connection engine
  (`Quic.Connection.Engine.Retry`) over that AES-128-GCM Retry Integrity Tag primitive.

- **CA — LeanIn UDP carrier (delivered).** `packages/leanin-quic` requires the root `quic`
  package and pins LeanIn v0.34.1 (git `https://github.com/scidonia/leanin.git`, tag commit
  `8fd028ee28d00368e40c2fcfad1c31258f4ef099`). The carrier, driver, and interop manifests
  carry the inherited `«leanin-core»` path entry at `.lake/packages/leanin/leanin-core` with no
  explicit `leanin-core` require. Its `LeaninQuic` package runs the pure connection
  engine over `Udp.PinnedClient` on one owner lane with explicit `Runtime.Clock` timers,
  datagram receive/send, destination-CID demux, and opaque connection and stream handles
  exposing `read`/`write`/`flush`/`close` plus `finish`/`reset`/`stopSending`, close, and typed
  errors. The client carrier loop parks in `Runtime.selectOwner` over a retained
  `Submitted.start` UDP receive (`Endpoint.recvFromWith?` with `maxSize := 65536`,
  `deadline := none`, `stop := none`), a submitted `Mpsc.awaitOwner` mailbox wake on the strict
  `Mpsc.attachOwner` route, and an absolute `SelectArm.deadline` arm; losing arms and command
  wakes preserve the retained receive and its datagram with no per-command stop-token
  cancellation or `.busy`, while the server carrier loop keeps its stop-token receive.
  `leanin-quic-check` covers deterministic fake handshake and crypto seams over a loopback UDP
  exchange and pinned behavior contracts (1,598 cases including `c1-package-pin` 23,
  `c1-pure-core-boundary` 5, and `slice1-client-arms` 18); the root `Quic` library and root
  `lakefile.lean` remain free of LeanIn and FFI imports.

- **TA — TLS adapter (delivered).** `packages/quic-tls` requires the root `quic` package from
  `../..` and pins `sc-tls-lean` v0.9.0 (git `https://github.com/scidonia/sc-tls-lean.git`,
  annotated tag object `784ccd30a9c99d6d81b90dce89d148e4ee5d7503`, manifest rev
  `d6496a88f9a08288b9fb418a40144095175deb86`). Its public `QuicTls` library
  exposes `QuicTls.Config`, `handshakeConfig`, `checkOfferedCipherSuites`, `toNativeConfig`,
  `Error` with `toTlsError`/`toHandshakeError`/`closeCode`, the phase, direction, suite, event
  and error mappings, and `processNativeEvents`; `QuicTls.Adapter` and `QuicTls.adapter`
  expose `start`/`feed`/`drain`/`abort`/`free` as IO operations over the upstream opaque
  `Tls.Handshake.Session` (`QuicTls.Session`), freeing an opened native session on a refused
  `start` and preserving upstream operation-naming `IO.Error` on lifecycle misuse. No pure
  `Quic.Handshake` value is exposed. Configuration mapping enforces the SHA-256 suite
  allowlist, encodes local transport parameters into the opaque `quic_transport_parameters`
  (0x39) extension payload, and validates ALPN; native `KeyUpdate` and alert-carrying
  refusals map to `Quic.Tls` binding errors and CRYPTO_ERROR close codes (`0x100 + alert`;
  `KeyUpdate` → `0x010a`), while alert-less and server-identity refusals stay typed `.native`
  with no fabricated close code. `quic-tls-check`, linked with `-lssl -lcrypto`, runs 310 pure
  vector and contract cases in 17 groups, then `tests/peer-exchange.sh` builds the independent
  OpenSSL QUIC-TLS C peer and drives 12 adapter and peer contract groups (34 cases) over
  loopback with credentials generated at run time under a temporary directory (no committed
  private keys, no public network). `packages/quic-tls/tests/contract-package.sh` (PKG1)
  verifies the pinned manifest and offline fixture-bundle provisioning in a fresh package
  build, and `contract-root-ffi-free.sh` (FFI1) verifies the root paths remain FFI-free with
  required root paths and approved-path drift checks and root `lake build` and `quic-check`
  green (249 groups, 8124 cases). The pure `Quic` library remains FFI-free.

CR, CA, and TA are independent: CA consumes the pure core's existing `Quic.CryptoPrimitives` and
`Quic.Handshake` seams, not the CR package; TA consumes the pure `Quic.Handshake`/`Quic.Tls`
seam and the published `sc-tls-lean` tag, not another item's package. They share only the status
documentation. CR, CA, and TA are delivered; the loopback connection driver is delivered over
them as `packages/quic-driver`.

## 13. Milestone 5 loopback connection driver and independent peer

Milestone 4 delivered the runtime adapters in isolation. Milestone 5 wires them into a concrete
connection driver and verifies that a real handshake, packet protection, carrier loop, timers,
and stream operations work together over loopback UDP, then checks the server implementation
against an independent QUIC peer.

- **E2E — Loopback connection driver (delivered, package `packages/quic-driver`).** The
  package requires the root `quic` core and the three delivered adapter packages by path
  (`../quic-crypto`, `../leanin-quic`, `../quic-tls`) and pins `sc-crypto-ffi` v0.2.0, LeanIn
  v0.34.1, and `sc-tls-lean` v0.9.0 in its manifest, with three tracked offline dependency
  fixture bundles (the LeanIn bundle is `leanin-v0.34.1.bundle` and the `sc-tls-lean` bundle
  is `sc-tls-lean-v0.9.0.bundle`, with the superseded `leanin-v0.30.0.bundle`,
  `leanin-v0.29.0.bundle`, `leanin-v0.28.1.bundle`, `leanin-v0.27.0.bundle`, and
  `sc-tls-lean-v0.8.0.bundle` absent). Its `QuicDriver` library
  exposes typed `DriverError` (including
  `wrongLane`, `turnReentrant`, `ownerWakeUnavailable`, and `ownerWakeRefused`),
  `TlsCredentials`, `ClientConfig`, `ServerConfig` (with deterministic
  `defaultMintConnectionId`), `ConnectionObservation`, `ReadResult`, opaque `OwnerLane`, the
  turn seam (`TurnEvent`/`TurnAction`/`DeferCause`/`DeferredOutcome`/`TurnBatch`/`TurnConfig`/
  `TurnHook`/`TurnResponse`/`TurnObservation`/`SessionOptions`/`TurnState`/`StepOutput`/
  `TurnApply`/`TurnApplication`), deterministic pure `step` and generic `stepWith`, the
  entry points `QuicDriver.Client.start`, `QuicDriver.Client.startWithOptions`, and
  `QuicDriver.Server.start`, and opaque `ConnectionHandle`, `ServerHandle`, and `StreamHandle`
  types. Each connection drives the pure engine over one owner-pinned LeanIn UDP endpoint
  with real `QuicCrypto.primitives`, real `QuicTls.adapter` TLS 1.3 sessions with
  caller-selected certificate and trust files, and explicit `LeanIn.Runtime.Clock` timers;
  connection handles provide `localAddr`, `ownerLane`, `observation`, `turnObservation`,
  `step`, `waitEstablished`, `openStream`, `openStream?`, `acceptStream`, `close`,
  `closeApplication`, `waitClosed`, and `shutdown`, stream handles provide `streamId`, `kind`,
  `closed`, bounded `read`, cancelable/deadline-bounded `read?`, buffered `write` with
  `flush` and `finish`, `reset`, `stopSending`, and local release `close`,
  and the server handle provides `localAddr`, destination-CID demultiplexed
  `acceptConnection`, and `close`. The Milestone 6 SD session and turn seam below extends the
  client path to a serialized owner-lane session actor with one retained UDP receive over #283
  owner-lane arms (submitted UDP receive, submitted mailbox wake, and absolute deadline arm),
  strict owner wake, synchronous non-reentrant turn hook, deterministic explicit-input step
  seam, owner-lane affinity and wrong-lane refusal, owner-routed control, and idempotent shared
  `ConnectionHandle` close with shared concurrent-shutdown completion. The driver server loop
  keeps its queue/mutex path and later CT adds owner-lane cancellation arms with the controlled
  stop-token idle receive when no arms are pending.
  `quic-driver-check`, linked with `-lssl -lcrypto -luv`, runs 27 real loopback behavior
  contract groups (261 cases: the 14 base groups and 51 cases listed here, the 8 ST stream
  groups and 164 cases in Milestone 6, the 4 live groups and 41 cases in Milestone 7, and the
  1 terminal group and 5 cases in the terminal-semantics update)
  through `tests/driver-check.sh` with
  runtime-generated temporary credentials: `DRV1`–`DRV10` (23 cases) pin the TLS 1.3
  handshake, a client Retry handshake over a Retry-issuing peer, idle timeout, connection
  close, concurrent bidirectional and
  unidirectional streams with bounded reads and FIN, flow control and backpressure,
  reset/stop-sending lifecycle, server refusal isolation,
  configuration and credential refusals including mismatched ALPN and a peer-rejected
  handshake, and closing the server with pending accept and close waiters; the register
  `tests/driver-contract.md` names the 14 base groups `contract/drv-hs1` (1 case),
  `contract/drv-idle1` (1), `contract/drv-close1` (2), `contract/drv-streams1` (2),
  `contract/drv-flow1` (2), `contract/drv-reset1` (9), `contract/drv-isolate1` (1),
  `contract/drv-refuse1` (3), `contract/drv-srvclose1` (1), `contract/drv-retry1` (1),
  `contract/drv-turn1` (15 cases, `TURN1`–`TURN7`), `contract/drv-session1` (5 cases,
  `SESS1`–`SESS5`), `contract/drv-owner1` (3 cases, `OWN1`–`OWN3`), and
  `contract/drv-ownbase1` (5 cases, `LANE1`/`IDEM1`/`WAIT1`/`CONC2`/`CONC1`). The four live
  groups in Milestone 7 add `contract/drv-live-api1` (23 cases, `LAPI1`–`LAPI3`),
  `contract/drv-live-turn1` (7 cases, `LIVET1`–`LIVET7`), `contract/drv-live-ops1` (6 cases,
  `LIVOP1`–`LIVOP6`), and `contract/drv-lane1` (5 cases, `LDIR1`–`LDIR5`), 41 cases in total;
  `contract/drv-term1` (5 cases, `TERM1`–`TERM5`) pins directional peer STOP_SENDING and local
  `stopSending`, separate snapshot codes and `peerClosed`, no `.stopped` read/takeData
  terminal, complete-response data+FIN precedence over connection close/idle timeout/reset
  including same-transition coalesced complete `STREAM(data, FIN)` before `RESET_STREAM`
  preserved via receive pre-scan/mirror, discarded partial data on reset/close, local close
  precedence, directional read-view delivery, and `takeData` `maxBytes=0` non-consumption. `contract-package.sh` (`PKG1`) verifies the pinned
  manifest, offline fixture bundles, and a fresh offline package build and check (running
  `lake build`, never `lake update`, which would regenerate the cross-package `leanin-core`
  path and break transitive builds);
  `contract-root-ffi-free.sh` (`FFI1`) verifies the FFI-free root `Quic` boundary with
  required root paths and approved-path drift checks and root `lake build` and `quic-check`
  green. The pure `Quic` library and root package
  remain FFI-free and green.
- **IX — Independent OpenSSL QUIC peer interop (delivered, package `packages/quic-interop`).**
  The package requires the root `quic` package and `packages/quic-driver` by path (`../..`,
  `../quic-driver`), inherits the driver's pinned `sc-crypto-ffi` v0.2.0, LeanIn v0.34.1, and
  `sc-tls-lean` v0.9.0 manifest pins, and carries no separate `PKG1`/`FFI1` scripts or offline
  dependency fixture bundles. Its `quic-interop-server` executable (`-lssl -lcrypto -luv`)
  drives the delivered `QuicDriver.Server.start` with `QuicCrypto.primitives`, real
  `QuicTls.adapter`, live `LeanIn.Runtime.Clock.live`, ALPN `h3`, and environment-configured
  CA, server certificate/key, and client payload/reply on loopback `127.0.0.1:0`; it accepts
  one connection and stream, validates the exact awaited client payload without relying on
  client FIN, writes the exact reply and finishes the stream, closes the connection cleanly,
  and prints structured evidence from the live driver observation. Its executable `interop.sh`
  generates temporary EC P-256 CA, `localhost` server, and clientAuth credentials and per-run
  payloads under `mktemp -d` (no committed private keys, no public network), builds and starts
  the server, and drives it with OpenSSL 3.5.8's independent QUIC client
  `openssl s_client -quic -connect 127.0.0.1:<port> -alpn h3 -ciphersuites
  TLS_AES_128_GCM_SHA256:TLS_CHACHA20_POLY1305_SHA256 -CAfile <ca> -servername localhost
  -verify_hostname localhost -verify_return_error -cert <client> -key <client> -brief
  -ign_eof`; it proves the handshake through the server's live `established` observation
  (`handshakeComplete=true` and positive datagram/byte counters) and the client's
  `CONNECTION ESTABLISHED`, `Protocol version: QUICv1`, `Verification: OK`, and
  `Verified peername: localhost` lines, compares the received/replied payload bytes exactly
  in both directions, prints `interop: ok client->server=<n> bytes server->client=<n> bytes`
  only after all checks pass, and exits nonzero with stage-specific stderr diagnostics on
  failure. SIGINT exits 130 with `interop: signal: interrupted by SIGINT`, SIGTERM exits 143
  with `interop: signal: interrupted by SIGTERM`, and the exit trap kills and waits for the
  server process and removes the temporary directory. The behavior contract
  `tests/interop-contract.md` pins `IX1`–`IX6` (success and positive control, missing
  OpenSSL, untrusted CA, tampered reply, combined root purity/coexistence and exact roadmap
  gate legs, and SIGTERM/143 and SIGINT/130 signal diagnostics with live server-process
  cleanup) through `tests/interop-contract.sh --scenario IX1..IX6`. `interop.sh` is the last
  conditional clause of the roadmap gate. The pure `Quic` library and root `lakefile.lean`
  remain FFI-free and unchanged, and root `quic-check` (249 groups, 8124 cases) and
  `quic-driver-check` (27 groups, 261 cases) remain green. Server-side Retry generation, 0-RTT,
  session resumption, connection migration, key update policy, and HTTP/3 remain later work.

## 14. Milestone 6 client seam and Retry

Milestone 5 delivered the loopback driver and independent OpenSSL interop. Milestone 6 prepares the
client-facing seam for consumers such as `sc-http-lean`: a pinned owner-lane session over
`QuicDriver`, explicit stream lifecycle, backpressure and admission, and client-side Retry in the
pure engine. H3 framing, QPACK and HTTP semantics stay in `sc-http-lean`; this repository exposes
generic QUIC session and stream operations plus a synchronous owner-lane turn hook.

- **RN — package rename (delivered).** The LeanIn carrier package is delivered at
  `packages/leanin-quic` as package `«leanin-quic»` (`LeaninQuic`, `leanin-quic-check`), with
  all manifests, contracts, documentation and the repository gate updated. RN is the first item;
  later items consume `PKG`.
- **SD — owner-lane client session and turn seam (delivered).** The client driver's queued
  command and wait hot path is replaced by a serialized owner-lane session actor in
  `QuicDriver.Session` over `LaneHandoff.Mpsc` data/control rings drained by `MpscControl.turn`:
  the actor and its retained owner-lane arms run on the owner lane captured at
  `Client.start` via LeanIn `Task.MonadAsync.spawn`. The actor parks in `Runtime.selectOwner`
  over one retained `Submitted.start` UDP receive (`recvFromWith?` with `maxSize := 65536`,
  `deadline := none`, `stop := none`), a submitted `Mpsc.awaitOwner` mailbox wake attached on
  the strict `Mpsc.attachOwner` route from the supplied `SessionOptions.ownerWake` `SharedWake`
  registration (`SharedWake.attach`) or the captured runtime owner-wake route and no
  `resumeShared` fallback, and a retained absolute `SelectArm.deadline` arm for the next engine
  deadline. A losing arm or command wake neither cancels nor consumes the accepted receive, a
  preserved datagram is delivered once on re-arm with no `.busy`, no per-command stop-token
  cancellation is used, owner-route continuation resolution keeps owner-lane affinity, and
  teardown retires the retained arms. Wake attachment, arm submission, and retirement helpers
  are file-private to `Session.lean` without changing the public seam. LeanIn's `PinnedConn`
  is not constructible over `Udp.PinnedClient`, so the session uses this constructible
  serialized owner-lane task and `MpscControl` actor shape rather than a compiled
  pinned-body `async def` machine, which remains a later optimization toward #188. The driver
  server loop keeps its queue/mutex path and later CT adds owner-lane cancellation arms with the
  controlled stop-token idle receive when no arms are pending.
  `QuicDriver/Turn.lean` defines the opaque `OwnerLane` (`OwnerLane.ofCurrent?`,
  `OwnerLane.same`; no token exposure), the bounded turn seam (`TurnEvent`, `TurnAction`,
  `DeferCause`, `DeferredOutcome`, `TurnBatch`, `TurnConfig`, `TurnHook`, `TurnResponse`),
  `TurnObservation`, `SessionOptions` (`hook`, `turnConfig`, optional
  `ownerWake : Option LeanIn.Runtime.SharedWake`), and the deterministic pure `step` and
  additive generic `stepWith` shared core. The hook is a synchronous pure non-reentrant
  `TurnBatch → TurnResponse` invoked once per non-idle owner-lane turn with event, packet, and
  action caps each clamped to at least 1 (a configured zero is treated as 1 so pending work
  progresses); idle turns do not invoke the hook; returned stream actions apply in the same
  turn where credit and buffers allow; deferred outcomes carry a typed cause, are reported on
  the next non-idle turn, and expose their later applied outcome. `QuicDriver.Client.start`
  keeps its signature and `QuicDriver.Client.startWithOptions` accepts the options;
  `ConnectionHandle` adds `ownerLane`, `turnObservation`, and owner-lane-only `step` (one
  explicit-input turn with no clock, UDP, or timer side effects), and `DriverError` adds typed
  `wrongLane`, `turnReentrant`, `ownerWakeUnavailable`, and `ownerWakeRefused`. Client data
  operations (`openStream`, `acceptStream`, `step`, stream
  `read`/`write`/`flush`/`finish`/`reset`/`stopSending`) require the owner lane and refuse
  typed `wrongLane` from another lane or absent identity; `close`, `closeApplication`,
  `shutdown`, `waitEstablished`, and `waitClosed` from unpinned or other-lane tasks are
  owner-routed through the control ring and reply; `observation` and `turnObservation` read
  the owner-lane-published synchronous snapshots from any task without a control-queue round
  trip. Shared `ConnectionHandle` close state is idempotent per handle with once-guarded
  endpoint close, native TLS free, pending-waiter failure, and wake retirement (no live-lease
  count); sequential, repeated, and concurrent `shutdown` callers share one owner-lane
  teardown, wait for it to complete before settling, and receive its outcome, preserving the
  typed failure when the loop or teardown fails (including a loop failure through a crypto
  refusal); stream handles observe `handleClosed` or `connectionClosed` after local or
  connection close. New behavior contracts add `contract/drv-turn1` (15 cases, `TURN1`–`TURN7`),
  `contract/drv-session1` (5 cases, `SESS1`–`SESS5`), `contract/drv-owner1` (3 cases,
  `OWN1`–`OWN3`), and `contract/drv-ownbase1` (5 cases,
  `LANE1`/`IDEM1`/`WAIT1`/`CONC2`/`CONC1`), bringing `quic-driver-check` to 14 behavior
  contract groups and 51 cases (including the Retry group `contract/drv-retry1`) through
  `tests/driver-check.sh` and the register
  `tests/driver-contract.md`; ST below adds the 8 stream groups (164 cases), bringing the
  suite at the SD milestone to 22 groups and 215 cases. The package's `PKG1` and `FFI1`
  boundary checks remain green and the root `Quic` library and root `lakefile.lean` remain
  FFI-free.
- **ST — stream lifecycle, backpressure, admission and ConnectedStream (delivered).**
  `QuicDriver.DriverError` adds the typed lifecycle causes `cancelled`, `deadline`,
  `idleTimeout`, `admissionFull`, `sendBufferLimitExceeded`, and `wrongDirection` (nullary
  causes have identity-free `BEq`/`Repr`); `ClientConfig`/`ServerConfig` add
  `maxSendBufferBytes` (default 16384) and `maxPendingOpens` (default 16);
  `ConnectionObservation` adds `peerStreamCreditBidi`, `peerStreamCreditUni`, and
  `pendingStreamOpens`. Stream handles (`QuicDriver.Stream`) keep `finish` (FIN),
  `reset(code)`, `stopSending(code)`, and idempotent local release `close` (no wire frame) with
  deterministic repeated-read-after-FIN EOF; an idle-timeout connection close maps to
  `.idleTimeout` on stream operations and parked waiters while other closes map to
  `.engine .connectionClosed`. Each stream's local send buffer is bounded by
  `maxSendBufferBytes`: writes park on backpressure until flush acceptance, reset, release, or
  close wakes them, and a single write larger than the bound is refused
  `.sendBufferLimitExceeded` without mutating the buffer. `ConnectionHandle.openStream` parks
  on exhausted peer `MAX_STREAMS` credit only after peer transport parameters are known, in a
  single bounded mixed-kind FIFO bounded by `maxPendingOpens` (full queue refuses
  `.admissionFull`), while preserving the immediate `.engine (.stream .streamLimitExceeded)`
  refusal before peer transport parameters are known; observations report peer credit
  (`none` before peer transport parameters, `some remaining` after) and FIFO depth. New
  `StreamHandle.read?` and `ConnectionHandle.openStream?` take `(hooks, clock, stop,
  deadline)`, return `.cancelled` on a winning stop and `.deadline` on an expired deadline,
  and withdraw a pending read or parked open without consuming bytes or credit while leaving
  the handle and connection usable; unbounded `read` and `openStream` keep their semantics.
  The directional views `QuicDriver.readView` and `QuicDriver.writeView` are
  `LeanIn.Net.ConnectedStream DriverError StreamHandle` values whose operations are
  `Task.EAsync` machine-op awaitable as well as monadic, letting LeanIn `BufReader` and
  `BufferedWriter` work over QUIC streams from compiled pinned-body machines; wrong-direction
  operations refuse `.wrongDirection`, read-view `recv?` maps a winning stop to `none` and a
  deadline to `.deadline`, the write view's `finish?` maps to `StreamHandle.finish`
  (write-half FIN after accepted writes, idempotent after success, leaving the read side and
  handle open), and its `close` is local release with no wire frame; `BufferedWriter.finish`
  drains buffered bytes, flushes, and finishes the write half, while `BufferedWriter.close`
  performs full local release and the read view offers no `finish?` (`.unsupported`). New
  behavior contracts
  add eight stream groups (164 cases, `ST1`–`ST17`): `contract/drv-st-cause1` (2 cases,
  `ST1`), `contract/drv-st-cancel1` (3 cases, `ST2`/`ST3`/`ST7`),
  `contract/drv-st-admission1` (4 cases, `ST4`–`ST6`), `contract/drv-st-backpressure1` (2
  cases, `ST8`), `contract/drv-st-views1` (5 cases, `ST9`–`ST13`),
  `contract/drv-st-admission2` (2 cases, `ST14`/`ST15`), `contract/drv-st-errors1` (145
  cases, `ST16`), and `contract/drv-st-machine1` (1 case, `ST17`), bringing
  `quic-driver-check` to 22 groups and 215 cases at this milestone through
  `tests/driver-check.sh` and the register `tests/driver-contract.md`; TC in Milestone 7 adds
  the four live groups (41 cases) and the terminal group `contract/drv-term1` (5 cases,
  `TERM1`–`TERM5`), bringing the suite to 27 groups and 261 cases. Peer
  `MAX_STREAMS` credit-growth release after parking
  and the withdrawn parked-open kind's index observation are not scenario-covered (no public
  driver or engine event injects a peer `MAX_STREAMS` frame; parked admission is pinned on
  exhaustion, FIFO order, denial, refusal causes, and credit observation).
- **RT — client Retry (core QUIC, delivered).** Implement client-side QUIC Retry in the pure
  engine: verify the Retry Integrity Tag against the original destination CID, adopt the Retry
  connection ID and token, derive new Initial keys, resend Initial with the token while
  preserving the original destination CID for transport-parameter validation, accept at most one
  Retry, and reject
  malformed or unexpected Retry with typed errors. Cover the engine and driver behavior with
  vectors and contracts.

Upstream adoption (not part of this roadmap JSON): LeanIn v0.28.1 (tag commit
`4f6a2556b3f403a14d7bd8c5ce3f7f0a1b1021f3`) introduced #283 (owner-lane wait-any-of arms) and
#284 (`ConnectedStream.finish`), and LeanIn v0.29.0 (tag commit
`494592a7937e45527a676d200f78b5e298e671c5`) includes them; the pin-bump item adopted them and
later moved the pin to v0.29.0. The SD wake module is
replaced by `Runtime.selectOwner` owner-lane arms in the driver client session and the carrier
client loop, and the ST write-view `close` mapping is replaced by `finish?`/`writeViewFinish`
while `close` is local release with no wire frame. The carrier server loop remains on its
stop-token receive; the driver server loop keeps its controlled stop-token idle receive when
no owner-lane cancellation arms are pending and, with CT, uses the owner-lane arm set for
parked read/open cancellation arms. All three manifests pin LeanIn `v0.34.1` at rev
`8fd028ee28d00368e40c2fcfad1c31258f4ef099` and carry the inherited `«leanin-core»` path entry
at `.lake/packages/leanin/leanin-core` with no explicit `leanin-core` require; fresh offline
provisioning runs `lake build` and never `lake update`, which would regenerate the
cross-package path. The LeanIn pin is `v0.34.1`.

## Milestone 7 — fast path for H3 adoption

Milestone 6 made the client session and stream API usable; the next milestone makes the hot
path suitable for an application protocol such as HTTP/3 in `sc-http-lean`: no HTTP/3 or QPACK
logic belongs in this repository, but the driver's per-operation cost and byte copies should not
force a protocol handler into parked reads and command/join round-trips. Tracked work items:
issue #13 (hot-path measurement), issue #14 (live `TurnContext` and lane-local stream
operations, delivered by TC), issue #16 (per-operation cancellation tokens), and issue #15
(ByteArray chunks, owned writes and pinned output buffers).

1. **M — measure the hot-path legs first.** A benchmark/measurement harness reports the cost of
   command mailbox + `Task.Join` per operation, list/`ByteArray` conversions and stream buffer
   copies, datagrams per turn, turn dispatch, and the read cancel/deadline race on the current
   tree. The report decides whether the pure core's `List UInt8` representation must change or
   whether driver-level `ByteArray` chunks and owner-lane operations are enough.
2. **TC — live `TurnContext` and lane-local stream operations (delivered).** The deterministic
   pure turn seam (`TurnHook`/`TurnState`/`StepOutput`/`step`/`stepWith`) is preserved and
   mutually exclusive with the new `SessionOptions.liveHook` (setting both refuses typed
   `invalidConfiguration` before any mutation). `LiveTurnHook := TurnContext → TurnBatch → IO
   (Except DriverError Unit)` runs on the session owner lane once per non-idle turn with a
   call-scoped opaque `TurnContext` over live engine/stream state. `TurnBatch` carries
   canonical deduplicated `TurnWake` reasons (`network`/`timer`/`appWake`/`readable`/`credit`/
   `connection`), bounded events including exactly-once peer `streamOpened` and
   readable/credit/`MAX_STREAMS`/lifecycle hints, pending pure-seam deferred outcomes, and a
   round-robin `readable` stream summary. `TurnContext` exposes `connection :
   ConnectionSnapshot` (status, draining/close info, idle deadline, credit, `MAX_STREAMS`
   slots, pending opens), `streamIds`, expanded `streamSnapshot?`, the single
   `StreamLocal`/`StreamHandle` registry bridge `streamHandle?`, `requestTurn`/`requestTurnAt`
   (also on `ConnectionHandle`, owner-lane only, waking a parked actor and merging the earliest
   application deadline), `open`/`acceptStream`, typed exactly-once owned-copy `takeData`
   (`.data bytes fin`/`.fin`/`.reset`/`.stopped`/`.closed`/`.empty`; terminal precedence local
   close `.closed .handleClosed` > unread complete-response data+FIN > connection close/idle
   `.closed` > peer reset `.reset`; partial unread data without FIN is discarded on reset or
   close; `.stopped` is retained for compatibility only and never produced for peer
   STOP_SENDING; `maxBytes=0` returns `.empty` without consuming complete data), partial-accepting
   `write(ByteArray, fin)` returning `WriteAccepted` with `finApplied` only when the entire
   input and requested FIN are accepted, all-or-nothing owned-chunk `writeOwned` over `Array
   ByteArray` (no ingress copy, caller retains chunks on deferral/refusal, empty chunks
   skipped, over-bound refusal `.sendBufferLimitExceeded`), and `flush`/`finish`/`reset`/
   `stopSending`/`closeApplication`/`closeTransport` reporting `StreamOp` with typed
   `OpDeferCause`. Peer STOP_SENDING is send-side only (`write`/`flush`/`finish`/`reset` refuse
   typed `.streamStopped`; no `.stopped` read/takeData terminal is produced; pending reads stay
   parked until data, FIN, reset, or close), local `stopSending` is an independent receive-side
   request allowed on receive-capable streams including after peer STOP_SENDING and refused
   `.engine (.stream .invalidTransition)` only on a send-only local unidirectional stream,
   snapshots split `stopSendingReceived` (peer code) from `stopSendingSent` (local code) with
   `peerClosed` excluding STOP_SENDING and no readable wake from STOP_SENDING alone, and unread
   complete received responses are mirrored per stream and delivered before a following
   connection-close/idle-timeout/reset terminal across `takeData`, `StreamHandle.read`/`read?`,
   parked reads, directional read views, and server-accepted handles (`takeData` terminals
   exactly once, `StreamHandle.read` errors sticky, local `close`/shutdown highest and
   discarding the mirrored buffer); a complete `STREAM(data, FIN)` response coalesced with
   `RESET_STREAM` in the same received datagram/transition is preserved via a receive pre-scan
   into the per-stream mirror and delivered as data+FIN before the reset terminal, while partial
   unread data without FIN is discarded. `TurnConfig`
   bounds events, packets, actions, data bytes, write bytes,
   operations, and readable streams per turn (each clamped to at least 1); excess work queues
   with a wake, readable streams rotate round-robin, outbound packets coalesce once per turn
   bounded by `maxPacketsPerTurn`, and due ACKs and timers are processed before hook work.
   Returning `.error` stops further hook work, applies no further stream actions, clears
   pending emission, and tears the session down with that typed error observable through
   waiters, shutdown, and `TurnObservation` (`liveHookInvocations`, `hookFailures`,
   `lastHookError`, `coalescedEmissions`). On the client session owner lane, `StreamHandle`
   operations and `openStream`/`acceptStream` apply directly over `OwnerLaneCell`-backed
   owner-lane state without an `Mpsc` command or `Task.Join` when resolving immediately;
   parked reads/writers/opens/accepts register inline, a reentrant direct call during a live
   hook refuses `turnReentrant`, direct operations outside a hook schedule a follow-up
   `.appWake` turn on live-hook sessions so no write or turn is stranded, and hook/direct
   operations are totally ordered on the owner lane while cross-lane mailbox commands
   interleave at turn boundaries. Non-live sessions emit queued datagrams inline with a
   follow-up only on overflow and keep the pre-peer-transport-parameter queued open refusal
   path; the server driver loop keeps its queue/mutex path and later CT adds owner-lane
   cancellation arms with the controlled stop-token idle receive when no arms are pending. The four
   new behavior groups add `contract/drv-live-api1` (23 cases, `LAPI1`–`LAPI3`),
   `contract/drv-live-turn1` (7 cases, `LIVET1`–`LIVET7`), `contract/drv-live-ops1` (6 cases,
   `LIVOP1`–`LIVOP6`), and `contract/drv-lane1` (5 cases, `LDIR1`–`LDIR5`), 41 cases in total,
   plus the terminal group `contract/drv-term1` (5 cases, `TERM1`–`TERM5`) pinning directional
   STOP_SENDING, complete-response precedence including same-transition coalesced complete
   `STREAM(data, FIN)` before `RESET_STREAM`, and snapshot/read semantics, bringing `quic-driver-check` to
   27 groups and 261 cases through `tests/driver-check.sh`
   and the register `tests/driver-contract.md`.
3. **BP — `ByteArray` chunks and pinned output buffers (delivered).** Stream send buffers hold
   owned `ByteArray` chunks as ordered `ChunkSlice {bytes, offset, length}` slices and receive
   mirrors hold owned `ByteArray` slices; `StreamHandle.writeBytes` copies a borrowed input
   once, `writeOwned (chunks : Array ByteArray)` appends owned chunks all-or-nothing with empty
   chunks skipped and over-bound `.sendBufferLimitExceeded` refusal without mutation,
   `readBytes`/`readBytes?` return `ReadBytesResult` without list conversion, and legacy
   `write`/`read`/`read?` convert at the compatibility edge. Output packets assemble into a
   driver-owned owner-lane buffer pool keyed by exact datagram length, filled in place at the
   engine-action boundary, sent through awaited owner-lane `PinnedClient.sendTo`, and returned
   after the await; additive `ConnectionObservation.sendBufferReuses` counts reuse. LeanIn
   v0.29's `sendTo` takes a whole `ByteArray` and copies it synchronously into its native shim
   with no native reusable/pinned output buffer or offset API, so this is driver scratch reuse
   only with no zero-copy claim. Conversion to the pure core's list representation happens only
   at the engine boundary on the hot path (legacy list adapters convert at the compatibility
   edge), and the list path, pure core proofs/list functions, and deterministic
   `step` seam remain the reference; behavior contracts `contract/drv-byte1` (4 cases,
   `BYTE1`–`BYTE4`), `contract/drv-byte2` (5 cases, `BYTE5`–`BYTE9`), and
   `contract/drv-byte3` (3 cases, `BYTE10`–`BYTE12`) bring `quic-driver-check` to 30 groups
   and 273 cases.
4. **CT — per-operation cancellation tokens (delivered).** Cancelable `read?`/`readBytes?` and
   `openStream?` register a stop observer (`SelectArm.cell` over the stop cell) and optional
   absolute deadline (`SelectArm.deadline` at `clock.now + offset`) on the owner-lane
   `Runtime.selectOwner` arm set and complete through a one-shot owner-route completion,
   removing the spawned race tasks, `Leaf.race`, and reply `Task.Join` for pending read/open
   on both client and server paths while preserving typed `.cancelled`/`.deadline`,
   stream-cause and immediate-data outcomes, first-winner and late-signal inertness,
   no-loss receive/credit/index semantics, and same-lane immediate resolution without arming
   or allocation. The client session registers stop/deadline arms on its existing retained
   actor arms; the server loop uses the owner-lane arm set for parked read/open cancellation
   arms while its idle receive keeps the controlled stop-token receive when no retained or
   per-operation arms are pending (a hybrid park preserving existing turn timing), with
   command-join resolutions on the loop step's owner-lane route and the retained command
   wake, stop cancellation, and stop-transition errors on the captured strict owner push.
   Additive `ConnectionObservation.cancelArmRegistrations` counts per-operation cancellation
   arms on parked entries (one for a stop arm plus one for a deadline arm; re-arm/withdrawal
   do not increment; immediate operations leave it unchanged) for client and server
   connections. Behavior contracts `contract/drv-st-cancel2` (`CT1`–`CT6`: stop-before-data,
   deadline-before-data, data-before-stop/deadline, repeated/late calls, immediate-data fast
   path, and close while parked) bring `quic-driver-check` to 31 groups and 279 cases; the
   unchanged M harness `--legs=1,5 --warmup=10 --iterations=50` before/after run is green on
   both sides and its observed medians are in `README.md`.

```text
{
  "version": 2,
  "collector": "dag/m8-fastpath",
  "base": "origin/main",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop \"path:$PWD\" -c bash -c 'lake build && lake exe quic-check && (test ! -f packages/quic-crypto/lakefile.lean || (cd packages/quic-crypto && lake build && lake exe quic-crypto-check)) && for d in packages/*leanin*; do [ -f \"$d/lakefile.lean\" ] || continue; (cd \"$d\" && lake build && lake exe \"$(basename \"$d\")-check\") || exit 1; done && (test ! -f packages/quic-tls/lakefile.lean || (cd packages/quic-tls && lake build && lake exe quic-tls-check)) && (test ! -f packages/quic-driver/lakefile.lean || (cd packages/quic-driver && lake build && lake exe quic-driver-check)) && (test ! -x packages/quic-interop/interop.sh || packages/quic-interop/interop.sh)'",
  "interfaces": [
    {
      "id": "TURN",
      "name": "owner-lane TurnContext and lane-local stream operation contract",
      "owner": "TC",
      "surface": [
        "packages/quic-driver/QuicDriver/Turn.lean",
        "packages/quic-driver/QuicDriver/Stream.lean"
      ]
    }
  ],
  "settlements": [
    {
      "interface": "TURN",
      "commit": "b9da9f0ab1d1edfc22fe625779a84e43f43f4050",
      "reason": "TC merged with directional STOP_SENDING and terminal precedence corrections"
    }
  ],
  "items": [
    {
      "id": "M",
      "title": "Measure driver hot-path costs",
      "outcome": "A reproducible benchmark and measurement report on the current driver quantifies per-operation command mailbox and Join overhead, list/ByteArray conversions and stream buffer copies, datagrams per turn, turn dispatch cost, and read cancellation overhead, with a prioritized list of dominant costs and no production behavior change.",
      "dependsOn": [],
      "ownedPaths": [
        "packages/quic-driver/bench/",
        "packages/quic-driver/lakefile.lean",
        "packages/quic-driver/lake-manifest.json",
        "README.md",
        "AGENTS.md",
        "ROADMAP.md"
      ],
      "overlap": "advisory",
      "overlapNote": "documentation and the driver package manifest are shared with TC, BP and CT; M owns the benchmark directory and executable; concurrent documentation edits are merged as textual glue.",
      "profile": "Standard",
      "workflow": "build-first",
      "branch": "wi/m-hotpath-measure",
      "evidence": [
        "benchmark executable or script committed and runnable through the package, with the exact command and observed output for each measured leg",
        "report of per-leg measurements and prioritized dominant costs, used to decide whether pure-core byte representation changes are required",
        "root and package builds and checks remain green with no production behavior change"
      ],
      "commit": "driver: add hot-path measurement harness"
    },
    {
      "id": "TC",
      "title": "Live TurnContext and lane-local stream operations",
      "outcome": "The driver keeps its deterministic pure turn seam and adds an owner-lane synchronous LiveTurnHook with an explicit effect/fatal-error contract, receiving a bounded TurnBatch (wake reasons, peer streamOpened, readable/credit/MAX_STREAMS/lifecycle events and fairness summary) plus an opaque TurnContext with ConnectionSnapshot and expanded StreamSnapshot, requestTurn/requestTurnAt, typed exactly-once takeData (data/fin/reset/stopped/closed/empty), partial-accepting write and owned-chunk writeOwned, flush, finish, reset, stopSending, close and owner-lane StreamHandle bridge applying directly to live engine and stream state; same-owner-lane StreamHandle operations apply directly over owner-lane state without an Mpsc command or Task.Join round-trip in defined order with cross-lane mailbox ops, outbound datagrams coalesce once per turn under per-turn event/byte/stream fairness bounds with ACK/timer fairness, writes outside a hook schedule a turn so none strand, and the hook stays protocol-agnostic with no HTTP/3 or QPACK vocabulary.",
      "dependsOn": [],
      "ownedPaths": [
        "packages/quic-driver/QuicDriver/Turn.lean",
        "packages/quic-driver/QuicDriver/Session.lean",
        "packages/quic-driver/QuicDriver/Stream.lean",
        "packages/quic-driver/QuicDriver/Loop.lean",
        "packages/quic-driver/QuicDriver/ConnectedStream.lean",
        "packages/quic-driver/QuicDriver/Types.lean",
        "packages/quic-driver/check/",
        "packages/quic-driver/tests/driver-check.sh",
        "packages/quic-driver/tests/driver-contract.md",
        "README.md",
        "AGENTS.md",
        "ROADMAP.md"
      ],
      "overlap": "advisory",
      "overlapNote": "driver source and documentation are shared with M for documentation; BP and CT depend on TC and land after it.",
      "profile": "Assurance",
      "workflow": "build-first",
      "branch": "wi/tc-turn-context",
      "evidence": [
        "behavior contracts for live TurnContext with an H3-shaped protocol state machine: requestTurn/requestTurnAt and wake reasons, peer streamOpened, readable/credit/MAX_STREAMS fairness, ConnectionSnapshot/StreamSnapshot observation, partial write with suffix resubmission, writeOwned chunks, exactly-once takeData terminals, draining/close and fatal hook error, bounded batches with one coalesced emission per turn and preserved ACK/timer fairness",
        "contracts showing same-owner-lane StreamHandle operations match cross-lane results in the defined linearization with no parked-read wake for data consumed in the hook and no stranded writes, and existing pure hook and deterministic step contracts preserved",
        "API shape reviewed against the sc-http-lean H3 client requirements with the review recorded on issue #14 or the pull request",
        "full root and package gate green, including driver and OpenSSL interop checks"
      ],
      "commit": "driver: add live turn context and lane-local stream operations"
    },
    {
      "id": "BP",
      "title": "ByteArray chunks, owned writes and pinned output buffers",
      "outcome": "The driver hot path carries ByteArray chunks instead of converting through List UInt8 on every stream operation: stream send buffers hold owned ByteArray chunks or slices, writeOwned transfers ownership without copying, reads return chunks without list conversion, and outgoing packets assemble into reusable owner-lane buffers sent through the LeanIn owner-lane direct send path, while conversion to the pure core list representation happens at the engine boundary and the list path remains the reference and deterministic seam.",
      "dependsOn": [
        "M",
        "TC"
      ],
      "consumes": [
        "TURN"
      ],
      "ownedPaths": [
        "packages/quic-driver/QuicDriver/Stream.lean",
        "packages/quic-driver/QuicDriver/Session.lean",
        "packages/quic-driver/QuicDriver/Loop.lean",
        "packages/quic-driver/QuicDriver/Turn.lean",
        "packages/quic-driver/QuicDriver/ConnectedStream.lean",
        "packages/quic-driver/QuicDriver/Types.lean",
        "packages/quic-driver/check/",
        "packages/quic-driver/tests/driver-check.sh",
        "packages/quic-driver/tests/driver-contract.md",
        "README.md",
        "AGENTS.md",
        "ROADMAP.md"
      ],
      "overlap": "serialize",
      "order": 1,
      "overlapNote": "Stream.lean, Session.lean, Loop.lean, Turn.lean and the driver check registry are shared with CT, which is independent of BP and cannot land concurrently; BP lands first by declared order, CT second.",
      "profile": "Assurance",
      "workflow": "build-first",
      "branch": "wi/bp-byte-path",
      "evidence": [
        "contracts for owned-write immutability after writeOwned, chunk slice bounds and offsets, and identical wire bytes against the list path",
        "before/after measurements from the M benchmark showing copied bytes and throughput per leg, with the measurement command and observed output",
        "full root and package gate green including OpenSSL interop, with pure-core proof and contract files unchanged unless an approved amendment authorizes a core fast variant"
      ],
      "commit": "driver: carry ByteArray chunks and pinned output buffers"
    },
    {
      "id": "CT",
      "title": "Per-operation cancellation tokens for reads and opens",
      "outcome": "QuicDriver cancelable reads and opens register a stop observer and optional absolute deadline on the owner-lane arm set instead of spawning a race task and allocating a Task.Join per parked operation, preserving typed cancelled, deadline, stream-cause and immediate-data outcomes, first-winner rules, no-loss receive semantics and same-lane direct completion without arming when the operation resolves immediately.",
      "dependsOn": [
        "M",
        "TC"
      ],
      "consumes": [
        "TURN"
      ],
      "ownedPaths": [
        "packages/quic-driver/QuicDriver/Stream.lean",
        "packages/quic-driver/QuicDriver/Session.lean",
        "packages/quic-driver/QuicDriver/Loop.lean",
        "packages/quic-driver/QuicDriver/Types.lean",
        "packages/quic-driver/check/",
        "packages/quic-driver/tests/driver-check.sh",
        "packages/quic-driver/tests/driver-contract.md",
        "README.md",
        "AGENTS.md",
        "ROADMAP.md"
      ],
      "overlap": "serialize",
      "order": 2,
      "overlapNote": "Stream.lean, Session.lean, Loop.lean and the driver check registry are shared with BP; CT lands second by declared order after BP.",
      "profile": "Assurance",
      "workflow": "build-first",
      "branch": "wi/ct-cancel-tokens",
      "evidence": [
        "behavior contracts for stop-before-data, deadline-before-data, data-before-stop-or-deadline, repeated and late calls, close while parked, and immediate-data fast-path without arming or allocation",
        "measurement from the M benchmark showing per-read overhead before and after on the same setup",
        "full root and package gate green with loopback driver checks unchanged"
      ],
      "commit": "driver: use owner-lane arms for per-operation cancellation"
    }
  ]
}
```

## Milestone 8 — client multi-connection owner-lane scale

Milestone 7 made the single-connection client fast path usable for HTTP/3 adoption. The next
client-side question is scale on one LeanIn owner lane: an HTTP/3 client with a connection pool
or forwarding proxy may run many QUIC connections on one owner lane, and the single-connection
benchmark from M says nothing about per-turn budgets, wake coalescing, or whether the client
actor loop's immediate re-loop while pending work exists starves co-located connection actors.
This milestone closes that gap for the client. LeanIn v0.29.3 (issue #19, eager send/receive
and no-controls receive/settlement fast paths) is pinned once released; server-side live-turn
parity (issue #20) follows the client work.

1. **LS — client multi-connection owner-lane scaling and fairness (issue #18).** The benchmark
   harness gains a multi-connection leg (N = 1 baseline, 16, and 64 client connections on a
   single owner lane) with interleaved streams and forwarding-style piece loops (read -> owned
   write to a paired stream or loopback peer) plus idle gaps. It records per-connection and
   aggregate throughput, per-turn/per-packet latency p50/p99, wake counts, and RSS against the
   single-connection baseline, verifies `TurnConfig` bounds are honoured per connection, and
   observes whether a busy connection starves co-located actors. If starvation is observed, the
   client session actor loop gains an explicit fairness point (one-turn-per-wake/yield to
   `selectOwner`, or a per-lane round-robin) with a contract/check and re-measurement; the
   server path and multi-worker UDP demux stay out of scope. The report is committed alongside
   the benchmark and the full gate remains green. Tracked as issue #18.
2. **PB — pin LeanIn v0.30.0 (issue #19; delivered before publication).** LeanIn v0.30.0 is
   tagged (`6d07ef3f43296b257f7798846d05a051069c976c`) and supersedes v0.29.3: it folds the
   patch fast paths we asked for (#295 owner-lane eager pinned send, #297 owner-lane eager
   pinned receive, #300 no-controls owner-lane eager receive/settlement; our client
   retained-receive arm already calls `recvFromWith?` with no controls) plus #303 owner-lane
   readiness/select, #304 Pinned client streaming exchange, #305 per-carrier client ownership
   and #298 bounded native stream-job queue, with no API path change required for the pin. The pin bump updates the carrier lakefile and the
   materialized manifests for `leanin-quic`, `quic-driver`, and `quic-interop`, the offline
   dependency bundle and its absence/pin contracts, `PackageBoundary` expectations, PKG1 prose
   and docs, with no API adoption. Verification is the full gate under the shared heavy-build
   lock plus a receive-path benchmark leg before/after on the same host. Tracked as issue #19.

Status (LS delivered): leg 6 measures N=1, 16, and 64 client connections on one owner lane
with a distinct server lane, two paired bidirectional streams per connection, forwarding-style
live-hook pieces under bounded `TurnConfig` caps, burst pending work, and a bounded idle gap.
The pre-fix stress run observes starvation between co-located connection actors at N=16 and
N=64 (a busy actor re-loops while pending work remains), so the client session actor loop now
yields one owner-lane scheduling slice after a busy turn when pending work remains. The FAIR1
behavior contract in `packages/quic-driver/bench/tests/fairness-contract.md` fails at the
pre-fix benchmark commit with a two-turn same-connection run while the other connection is
queued and passes on the fixed tree with a one-turn maximum; post-fix N=1/16/64 measurements,
per-connection and aggregate throughput, turn and packet latency p50/p99, wake counts, RSS,
and per-connection bound checks are recorded in `packages/quic-driver/bench/REPORT.md`.
`quic-driver-check` remains 31 groups/279 cases and the full root/package gate is green.

Status (PB delivered): LeanIn is pinned to v0.30.0 (tag commit
`6d07ef3f43296b257f7798846d05a051069c976c`) across the carrier `lakefile.lean` and the
materialized `lake-manifest.json` files of `leanin-quic`, `quic-driver`, and `quic-interop`,
with no explicit `leanin-core` require and no `lake update`. The offline fixture bundle
`packages/quic-driver/tests/fixtures/leanin-v0.30.0.bundle` replaces the superseded
`leanin-v0.29.0.bundle` (absent alongside `leanin-v0.28.1.bundle` and `leanin-v0.27.0.bundle`),
and the pin/boundary contracts verify the new bundle's tag, peel commit, and `leanin-core`
tree together with that absence control; `leanin-quic-check` remains 1598 cases
(`c1-package-pin` 23, `c1-pure-core-boundary` 5) and `quic-driver-check` remains 31 groups/279
cases. No API is adopted beyond the pin. Before/after receive-path measurements under the
unchanged driver bench harness on the same host and session give leg 1 `read_data` median
1,436,166 ns before (base `32adc65`, LeanIn v0.29.0) and 1,483,366 ns after (LeanIn v0.30.0),
a +47,200 ns (+3.3%) difference within host/load noise, and identical leg 3 live received
counters (33 datagrams, 987 bytes, 33 turns); the complete commands, output, and limits are in
`packages/quic-driver/bench/REPORT.md`, and the observation is not a performance-improvement
claim.

Status (PIN delivered): LeanIn is pinned to v0.34.1 (tag commit
`8fd028ee28d00368e40c2fcfad1c31258f4ef099`) across the carrier `lakefile.lean` and the
materialized `lake-manifest.json` files of `leanin-quic`, `quic-driver`, and `quic-interop`,
and `sc-tls-lean` is pinned to v0.9.0 (annotated tag object
`784ccd30a9c99d6d81b90dce89d148e4ee5d7503`, commit
`d6496a88f9a08288b9fb418a40144095175deb86`) across the `quic-tls` `lakefile.lean` and the
materialized `lake-manifest.json` files of `quic-tls`, `quic-driver`, and `quic-interop`,
with no explicit `leanin-core` require, no `lake update`, and no API adoption. The offline
fixture bundles `packages/quic-driver/tests/fixtures/leanin-v0.34.1.bundle`,
`packages/quic-driver/tests/fixtures/sc-tls-lean-v0.9.0.bundle`, and
`packages/quic-tls/tests/fixtures/sc-tls-lean-v0.9.0.bundle` replace the superseded
`leanin-v0.30.0.bundle` and per-package `sc-tls-lean-v0.8.0.bundle` files, which are absent
alongside `leanin-v0.29.0.bundle`, `leanin-v0.28.1.bundle`, and `leanin-v0.27.0.bundle`; the
pin/boundary contracts verify the new tags, annotated tag object, peel commits, `leanin-core`
tree, absence controls with same-run positive `-e` controls, and materialized dependency
HEADs. The full root and package gate, all eight package contract scripts, and interop
contract scenarios IX1–IX4 and IX6 are green with counts root 249 groups/8124 cases,
`packages/quic-crypto` 26 groups/457 cases, `packages/leanin-quic` 84 groups/1598 cases
(`c1-package-pin` 23, `c1-pure-core-boundary` 5), `packages/quic-tls` 310 pure cases in 17
groups plus 12 peer-exchange groups (34 cases), `packages/quic-driver` 31 groups/279 cases,
and interop 47/47 bytes. Interop contract scenario IX5 remains a pre-existing failure at
base `c0e1c74`: `ROADMAP.md` carries two byte-identical historical milestone gate entries
and IX5 asserts exactly one, so IX5 fails on both the base and pin trees; it is not a pin
regression. Before/after
receive-path measurements under the unchanged driver bench harness on the same host and
session (`guanyin`, Linux 6.18.68 `x86_64`, 32 logical CPUs, same session 2026-12-26 under
the shared heavy-build lock) give leg 1 `read_data` median 1,551,495 ns before
(base `c0e1c74`, LeanIn v0.30.0) and 1,389,467 ns after (LeanIn v0.34.1), a -162,028 ns
(-10.4%) difference observed in this single same-host session, with host/load caveats and
no performance-improvement promise, and leg 3 live received counters identical before and
after (33 datagrams sent and received, 66,599 bytes sent, 987 bytes received, 33 owner
turns, 33 hook invocations, 1.000 datagrams received per turn, 2.000 total datagrams per
turn, 29.909 bytes received per datagram); the complete commands, output, and limits are
in `packages/quic-driver/bench/REPORT.md`, and the observation is not a
performance-improvement claim.

```json
{
  "version": 2,
  "collector": "dag/m9-lane-scale",
  "base": "origin/main",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop \"path:$PWD\" -c bash -c 'lake build && lake exe quic-check && (test ! -f packages/quic-crypto/lakefile.lean || (cd packages/quic-crypto && lake build && lake exe quic-crypto-check)) && for d in packages/*leanin*; do [ -f \"$d/lakefile.lean\" ] || continue; (cd \"$d\" && lake build && lake exe \"$(basename \"$d\")-check\") || exit 1; done && (test ! -f packages/quic-tls/lakefile.lean || (cd packages/quic-tls && lake build && lake exe quic-tls-check)) && (test ! -f packages/quic-driver/lakefile.lean || (cd packages/quic-driver && lake build && lake exe quic-driver-check)) && (test ! -x packages/quic-interop/interop.sh || packages/quic-interop/interop.sh)'",
  "interfaces": [],
  "settlements": [],
  "items": [
    {
      "id": "LS",
      "title": "Client multi-connection owner-lane scaling and fairness",
      "outcome": "A reproducible multi-connection benchmark measures 1, 16, and 64 client QUIC connections sharing one LeanIn owner lane with interleaved streams and forwarding-style piece loops, reporting per-connection and aggregate throughput, latency, wake counts, and RSS against the single-connection baseline; per-turn bounds are verified per connection; any starvation between co-located connection actors is fixed with an explicit fairness point in the client actor loop and a pinned contract, or the measurement establishes that none occurs.",
      "dependsOn": [],
      "ownedPaths": [
        "packages/quic-driver/bench/",
        "packages/quic-driver/QuicDriver/Session.lean",
        "packages/quic-driver/QuicDriver/Turn.lean",
        "packages/quic-driver/QuicDriver/Types.lean",
        "packages/quic-driver/check/",
        "packages/quic-driver/tests/driver-check.sh",
        "packages/quic-driver/tests/driver-contract.md",
        "README.md",
        "AGENTS.md",
        "ROADMAP.md"
      ],
      "overlap": "advisory",
      "overlapNote": "documentation is shared surface; only one item in this milestone.",
      "profile": "Assurance",
      "workflow": "build-first",
      "branch": "wi/ls-lane-scale",
      "evidence": [
        "benchmark command and observed output for N=1, 16, and 64 connections on one owner lane, with per-connection and aggregate throughput, latency p50/p99, wake counts, and RSS",
        "report of equal-budget interleaving and bounded-turn observations, with a pinned contract if a fairness point is added to the client actor loop",
        "full root and package gate green under the shared heavy-build lock and driver checks unchanged"
      ],
       "commit": "driver: measure and verify multi-connection owner-lane scaling"
     },
     {
       "id": "PB",
       "title": "Pin LeanIn v0.29.3",
       "outcome": "The LeanIn dependency is pinned to v0.29.3 (e83aa820b12af55dc103430cdbb37ba3b8d097ae) across the carrier lakefile, materialized manifests for leanin-quic, quic-driver and quic-interop, the offline fixture bundle, and the pin/boundary contracts and PKG1 documentation; the full root and package gate is green under the shared heavy-build lock, and a receive-path benchmark leg records before/after measurements on the same host.",
       "dependsOn": [],
       "ownedPaths": [
         "packages/leanin-quic/",
         "packages/quic-driver/",
         "packages/quic-interop/",
         "README.md",
         "AGENTS.md",
         "ROADMAP.md"
       ],
       "overlap": "advisory",
       "overlapNote": "per-connection manifests and docs are shared only with the completed LS item; PB lands after LS.",
       "profile": "Assurance",
       "workflow": "build-first",
       "branch": "wi/pb-pin-0293",
       "evidence": [
         "pin and materialized manifest values v0.30.0 / 6d07ef3f43296b257f7798846d05a051069c976c with updated offline fixture bundle and absence control for the old bundle",
         "updated package boundary and PKG1 pin contracts green on the new pin",
         "full root and package gate green under the shared heavy-build lock and receive-path benchmark before/after numbers on the same setup"
       ],
       "commit": "carrier: pin LeanIn v0.30.0"
     }
   ]
 }
 ```
