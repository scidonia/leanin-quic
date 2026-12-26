# leanin-quic

A Lean 4 QUIC stack: a runtime-free QUIC protocol core intended to be machine-checked, with a
LeanIn carrier package at `packages/leanin-quic` that runs it on LeanIn's UDP datagram socket,
a loopback connection driver at `packages/quic-driver` that wires the core to the concrete
crypto and TLS adapters over that carrier, and an independent OpenSSL QUIC peer interop check
at `packages/quic-interop` that drives the delivered loopback server against OpenSSL's
`openssl s_client -quic` over loopback.

Status: The pure, FFI-free core delivers the Q1 wire layer (varints, packet numbers, long and
short packet headers, frames, transport parameters), the Q2 packet-protection layer (crypto
primitive interface, initial-secret and TLS-secret key schedule, nonces, AEAD seal/open, header
protection, key update, and key-phase and usage limits for AES-128-GCM and ChaCha20-Poly1305;
the core's AES-256-GCM and `TLS_AES_256_GCM_SHA384` wait for HKDF-SHA384), the Q3 stream/flow
layer (stream IDs, sending and receiving state machines, flow-control accounting, receive-side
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
correlations, and forbidden value bounds), the pure Q5 recovery core (`Quic/Ack.lean`,
`Quic/Recovery.lean`): ACK range and ACK delay maintenance and decoding, RTT/EWMA estimation,
packet- and time-threshold loss detection, PTO with backoff, persistent congestion, NewReno
congestion decisions, and bytes-in-flight accounting over explicit caller `Time` values, and
the pure Q4 connection engine (`Quic/Connection/Engine.lean` and `Quic/Connection/Engine/`):
a deterministic QUIC v1 event/action engine over explicit `Quic.Time` and the
`Quic.Handshake`/`Quic.Tls` seam, with per-level packet-number spaces and keys, packet assembly
and parsing, client-side Retry handling (Retry Integrity Tag verification against the original
destination CID, Retry connection-ID and token adoption, Initial key re-derivation,
token-carrying Initial resend with the original destination CID preserved for
transport-parameter validation, at most one Retry, and typed refusals for malformed, duplicate,
or unexpected Retry), CRYPTO handshake exchange, transport-parameter and connection-ID
handling, ACK/recovery/PTO/NewReno integration, stream multiplexing and flow control over the
stream core, anti-amplification, close and idle timeout, scripted client/server exchanges
against an independent scripted peer (including loss, reorder, duplication, and delay), and
kernel-checked engine invariants. It contains 23 proof modules with 75 kernel-checked theorem
declarations under `Quic/Proof/`, and the runnable `quic-check` executable under `tests/`
covers 249 groups and 8124 cases, including RFC 9001 Appendix A vectors, scripted
fake-handshake cases, and packet-protection, TLS-binding, connection-support, recovery, and
connection-engine behavior contracts. The engine decides and returns actions (datagrams to send,
timers to arm, stream events to deliver, and a connection close); it never performs IO, reads a
clock, or opens a socket. The delivered crypto FFI adapter (`packages/quic-crypto`, over
`sc-crypto-ffi` v0.2.0)
supplies a concrete `Quic.CryptoPrimitives` plus raw HKDF, AEAD (AES-128-GCM, AES-256-GCM and
ChaCha20-Poly1305), AES-ECB/ChaCha20 header-protection blocks and OS random bytes; the pure
`Quic` library stays FFI-free, and its `CryptoPrimitives` interface maps only AES-128-GCM and
ChaCha20-Poly1305, with AES-256-GCM on the package raw surface. The LeanIn carrier (Q6,
`packages/leanin-quic`) is delivered over LeanIn v0.34.1 (tag commit
`8fd028ee28d00368e40c2fcfad1c31258f4ef099`): a client and server carrier on owner-pinned UDP
endpoints with destination-CID demux, opaque connection and stream handles
(`read`/`write`/`flush`/`close` plus `finish`/`reset`/`stopSending`), explicit clock timers,
close, and typed errors, with injectable deterministic fake handshake and crypto seams and a
loopback UDP check. The LeanIn #283/#284 adoption is complete. The client carrier loop adopts
the LeanIn #283 owner-lane arms: it parks in `Runtime.selectOwner` over a retained
`Submitted.start` UDP receive (`Endpoint.recvFromWith?` with `maxSize := 65536`,
`deadline := none`, `stop := none`), a submitted `Mpsc.awaitOwner` mailbox wake attached on the
strict `Mpsc.attachOwner` route, and an absolute `SelectArm.deadline` arm; losing arms and
command wakes preserve the retained receive and its datagram (no per-command stop-token
cancellation or `.busy`), while the server carrier loop keeps its stop-token receive. The
delivered TLS handshake adapter (`packages/quic-tls`, over pinned
`sc-tls-lean` v0.9.0) supplies a concrete IO `QuicTls.Adapter`/`QuicTls.adapter` over the
upstream `Tls.Handshake.Session` (start, feed, drain, abort, free) with phase-tagged
handshake events, per-direction traffic secrets, the opaque `quic_transport_parameters`
(0x39) slot, ALPN, and alerts, verification failures and `KeyUpdate` mapped to `Quic.Tls`
binding errors and close codes; its pure `QuicTls.Config`, mapping, and
`processNativeEvents` projection feed `Quic.Tls` without exposing a pure `Quic.Handshake`
value, and the pure `Quic` library stays FFI-free. The delivered loopback connection driver
(`packages/quic-driver`) requires the root `quic` package and the three adapter packages by
path (`../quic-crypto`, `../leanin-quic`, `../quic-tls`) and pins `sc-crypto-ffi` v0.2.0,
LeanIn v0.34.1, and `sc-tls-lean` v0.9.0 through its manifest. Its public `QuicDriver` module
exposes typed `DriverError` (engine, transport, TLS, handle/stream closed, stream reset/stop
codes, invalid configuration, endpoint failures, the owner-lane and turn refusals `wrongLane`,
`turnReentrant`, `ownerWakeUnavailable`, `ownerWakeRefused`, and the stream lifecycle causes
`cancelled`, `deadline`, `idleTimeout`, `admissionFull`, `sendBufferLimitExceeded`,
`wrongDirection`; the nullary causes have identity-free `BEq`/`Repr`), `TlsCredentials`,
`ClientConfig`, `ServerConfig` (with `defaultMintConnectionId`; both configuration types carry
`maxSendBufferBytes`, default 16384, and `maxPendingOpens`, default 16),
`ConnectionObservation` (with `peerStreamCreditBidi`, `peerStreamCreditUni`,
`pendingStreamOpens`, `sendBufferReuses`, and `cancelArmRegistrations`), `ReadResult`, `ReadBytesResult`, the opaque `OwnerLane` (`OwnerLane.ofCurrent?`,
`OwnerLane.same`; no token exposure), the turn seam (`TurnEvent`, `TurnAction`, `DeferCause`,
`DeferredOutcome`, `TurnBatch`, `TurnConfig`, `TurnHook`, `TurnResponse`, `TurnObservation`,
`SessionOptions`,
`TurnState`, `StepOutput`, `TurnApply`, `TurnApplication`), the deterministic pure `step` and
generic `stepWith` turn core, the entry points `QuicDriver.Client.start`,
`QuicDriver.Client.startWithOptions`, and `QuicDriver.Server.start`, directional
`ConnectedStream` views `QuicDriver.readView` and `QuicDriver.writeView`, and opaque
`ConnectionHandle`, `ServerHandle`, and `StreamHandle` types. Each connection drives a real
LeanIn owner-pinned UDP endpoint through the pure engine, `QuicCrypto.primitives`, real
`QuicTls.adapter` TLS 1.3 sessions with caller-selected credentials, and explicit
`LeanIn.Runtime.Clock` timers. The client connection in `QuicDriver.Session` runs as a
serialized owner-lane session actor over `LaneHandoff.Mpsc` data/control rings drained by
`MpscControl.turn`: the actor and its retained owner-lane arms run on the owner lane captured at
`Client.start` using LeanIn `Task.MonadAsync.spawn`. The actor parks in `Runtime.selectOwner`
over a single retained `Submitted.start` UDP receive (`recvFromWith?` with `maxSize := 65536`,
`deadline := none`, `stop := none`), a submitted `Mpsc.awaitOwner` mailbox wake attached on the
strict `Mpsc.attachOwner` route from the supplied `SessionOptions.ownerWake` `SharedWake`
registration (`SharedWake.attach`) or the captured runtime owner-wake route (with no
`resumeShared` fallback), and a retained absolute `SelectArm.deadline` arm for the next engine
deadline. A losing arm or command wake neither cancels nor consumes the accepted receive, a
preserved datagram is delivered once on re-arm with no `.busy`, no per-command stop-token
cancellation is used, owner-route continuation resolution keeps owner-lane affinity, and
teardown retires the retained arms. Wake attachment, arm submission, and retirement helpers
stay file-private to `Session.lean` without changing the public seam. Parked cancelable
reads and opens on the client owner lane use a one-shot completion delivered through the
owner route and register their stop observer (`SelectArm.cell` over the stop cell) and
optional absolute deadline (`SelectArm.deadline` at `clock.now + offset`) on the actor's
`Runtime.selectOwner` arm set instead of spawning a race task or allocating a reply
`Task.Join`; stop and deadline wins remove only the pending entry and deliver `.cancelled`
or `.deadline`, data/open/terminal/close wins retire the losing arms, and an immediate
precheck/attempt resolves before any registration or arm. The driver server loop keeps its
queue/mutex stream path and uses the owner-lane `selectOwner` arm set for parked read/open
cancellation arms; its idle receive stays on the controlled stop-token receive when no
retained or per-operation arms are pending (a hybrid park that preserves existing turn
timing), while command-join resolutions use the loop step's owner-lane route and the
retained command wake, stop cancellation, and stop-transition errors use the captured strict
owner push. Because LeanIn's
`PinnedConn` is not constructible over `Udp.PinnedClient`, the session uses this constructible
serialized owner-lane task and `MpscControl` actor shape rather than a compiled
pinned-body `async def` machine, which remains a later optimization toward #188. The turn hook
is a synchronous pure `TurnBatch → TurnResponse` function invoked once per non-idle owner-lane
turn with bounded event, packet, and action caps each clamped to at least 1 (a configured zero
is treated as 1 so pending work progresses); idle turns do not invoke the hook; returned
stream actions are applied in the same turn where credit and buffers allow; deferred outcomes
carry a typed `DeferCause` and are reported in the next non-idle turn with their later applied
outcome observable; `ConnectionHandle.step` runs one explicit-input turn with no clock, UDP,
or timer side effects. `SessionOptions.liveHook` optionally selects an owner-lane synchronous
`LiveTurnHook := TurnContext → TurnBatch → IO (Except DriverError Unit)` mutually exclusive
with the pure `hook` (setting both is refused with typed `invalidConfiguration` before any
mutation), leaving the pure `TurnHook`/`step` seam unchanged. A live hook runs once per
non-idle turn with a call-scoped opaque `TurnContext` over live engine and stream state and a
bounded `TurnBatch` whose canonical deduplicated `wakes` name `TurnWake` causes
(`network`/`timer`/`appWake`/`readable`/`credit`/`connection`), whose events include peer
`streamOpened`, readable/credit/`MAX_STREAMS`/lifecycle hints, and whose `readable` summary is
a bounded round-robin slice; idle turns invoke no hook. `TurnConfig` bounds events, packets,
actions, data bytes, write bytes, operations, and readable streams per turn (each clamped to
at least 1), excess work queues for a later turn with a wake, outbound datagrams emit once per
turn in one coalesced pass bounded by `maxPacketsPerTurn`, readable streams rotate
round-robin, and due ACKs and timers are processed before hook work. `TurnContext` exposes
`connection : ConnectionSnapshot` (status, draining/close info, idle deadline, credit,
`MAX_STREAMS` slots and pending opens), `streamIds`, `streamSnapshot?` (lifecycle, terminal
codes, send-buffer occupancy/capacity, receive availability, separate `stopSendingSent` and
`stopSendingReceived` codes with `peerClosed` excluding STOP_SENDING), `streamHandle?`,
`requestTurn`/`requestTurnAt`, `open`/`acceptStream`, typed exactly-once owned-copy
`takeData` (`.data bytes fin`/`.fin`/`.reset`/`.stopped`/`.closed`/`.empty`; terminal
precedence local close `.closed .handleClosed` > unread complete-response data+FIN >
connection close/idle `.closed` > peer reset `.reset`; partial unread data without FIN is
discarded on reset or close; `.stopped` is retained as a public constructor for compatibility
only and is never produced for peer STOP_SENDING; `maxBytes=0` returns `.empty` without
consuming complete data), partial-accepting `write` (longest prefix fitting credit, buffer and turn budget,
with `finApplied` true only when the whole input and requested FIN are accepted), all-or-nothing
owned-chunk `writeOwned` over `Array ByteArray` (no ingress copy, caller retains its chunks on
deferral or refusal, empty chunks skipped), and `flush`/`finish`/`reset`/`stopSending`/
`closeApplication`/`closeTransport`. Returning `.error` from the live hook stops further hook
work, applies no further stream actions, and tears the session down with that typed error
observable through waiters, shutdown, and `TurnObservation` (`liveHookInvocations`,
`hookFailures`, `lastHookError`, `coalescedEmissions`); a stale context yields empty snapshots
or typed expiry refusals. `ConnectionHandle.requestTurn`/`requestTurnAt` require the owner lane
(refusing `wrongLane` elsewhere; server handles refuse `invalidConfiguration`), wake a parked
actor, and merge the earliest application deadline with engine timers. On the client session
owner lane, `StreamHandle` operations, `openStream`/`acceptStream`, and the single
`StreamLocal`/`StreamHandle` registry bridge apply directly over owner-lane `OwnerLaneCell`
state without posting an `Mpsc` command or awaiting a `Task.Join` when the operation resolves
immediately; parked reads/opens register inline on owner-lane state, a direct `StreamHandle`
call made reentrantly during a live hook refuses typed `turnReentrant`, and a direct
operation outside a hook schedules a follow-up `.appWake` turn on live-hook sessions so no
write or turn is stranded. Non-live sessions emit queued datagrams inline on the owner lane
and schedule a follow-up only on emission overflow, keeping the pre-peer-transport-parameter
queued open refusal path; cross-lane callers retain the mailbox path with typed outcomes, and
hook/direct operations are totally ordered on the owner lane while cross-lane mailbox commands
interleave at turn boundaries. The driver server loop keeps its queue/mutex path, uses the
owner-lane `selectOwner` arm set for parked read/open cancellation arms, and keeps its
controlled stop-token idle receive when no retained or per-operation arms are pending. On
client handles, `openStream`, `acceptStream`, `step`, and stream
`read`/`write`/`flush`/`finish`/`reset`/`stopSending` require the owner lane and return typed
`DriverError.wrongLane` from another lane or absent identity; `close`, `closeApplication`,
`shutdown`, `waitEstablished`, and `waitClosed` from unpinned or other-lane tasks are
owner-routed through the control ring and reply; `observation` and `turnObservation` read the
owner-lane-published synchronous snapshots from any task without a control-queue round trip.
Connection handles provide `localAddr`, `ownerLane`, `observation`, `turnObservation`, `step`,
`waitEstablished`, `openStream`, `openStream?`, `acceptStream`, `close`, `closeApplication`,
`waitClosed`, and `shutdown`; `ConnectionHandle` is a shareable opaque handle whose close
state is idempotent per handle, with endpoint close, native TLS free, pending-waiter failure,
and wake retirement each guarded to run once (no live-lease count), and sequential, repeated,
or concurrent `shutdown` callers share one owner-lane teardown, wait for it to complete
before settling, and receive its outcome, preserving the typed failure when the loop or
teardown fails (including a loop failure through a crypto refusal). Stream handles support
`streamId`, `kind`, `closed`, bounded `read`, cancelable/deadline-bounded `read?`, buffered
`write` with `flush` and `finish`, `reset`, `stopSending`, and local release `close`, plus
additive ByteArray-first operations `writeBytes` (copies the borrowed input once into an owned
chunk, no list conversion), `writeOwned` (owned `Array ByteArray` chunks appended all-or-nothing
with empty chunks skipped, `.sendBufferLimitExceeded` refusal without mutation when the non-empty
total exceeds the bound, no ingress copy, and the accepted byte count returned; buffered until
`flush`/`finish`), `readBytes` and cancelable/deadline-bounded `readBytes?` returning
`ReadBytesResult` (`data ByteArray fin`, `reset code`, `stopped code`); legacy `write` converts
the list once and delegates to `writeBytes`, while legacy `read`/`read?` adapt `ReadBytesResult`
to `ReadResult` only at the public compatibility edge. Local send buffers store owned
`ByteArray` chunks as ordered `ChunkSlice {bytes, offset, length}` slices with exact
offset/length prefix consumption, and unread receive mirrors store owned `ByteArray` slices;
`Quic.Bytes` conversions on the hot path happen only at the engine boundary (legacy adapters
convert at the public compatibility edge), while the pure core, its list functions and proofs,
and the deterministic `step` seam remain unchanged and the directional
`ConnectedStream` views use `readBytes`/`readBytes?`/`writeBytes`. Outgoing datagrams on the
client session and server loop reuse a driver-owned owner-lane output buffer pool keyed by exact
datagram length: a matching buffer is filled in place at the engine-action boundary, sent
through the awaited owner-lane `PinnedClient.sendTo`, and returned to the pool only after that
await completes, and `ConnectionObservation.sendBufferReuses` counts driver buffer reuses.
LeanIn v0.29's `sendTo` takes a whole `ByteArray` and copies the payload synchronously into its
native shim, with no native reusable or pinned UDP output buffer and no offset/length API, so
this is driver-owned scratch reuse only and makes no zero-copy claim; deterministic `step`/dry
turns perform no send and acquire no output buffer. Additive `ConnectionObservation.cancelArmRegistrations`
counts per-operation cancellation arms registered on parked pending entries (one for a stop
observer and one for an absolute deadline arm; re-arming and withdrawal do not increment it
and immediate operations leave it unchanged). A
stream's local send buffer is bounded by `maxSendBufferBytes` with parked writers waking on
flush acceptance, reset, release, or connection close, an oversized single write refused
`.sendBufferLimitExceeded` without mutating the buffer, and a local `close` sending no wire
frame. The stream lifecycle distinguishes `finish` (FIN), `reset(code)`, `stopSending(code)`,
local release, deterministic repeated-read-after-FIN EOF, and typed causes: an idle-timeout
connection close yields `.idleTimeout` on stream operations and parked waiters while other
closes yield `.engine .connectionClosed`, and `DriverError.cancelled`/`.deadline` report
withdrawn or expired waits. Peer STOP_SENDING is send-side only: `write`/`flush`/`finish`/
`reset` refuse typed `.streamStopped`, a parked `read`/`read?` stays parked until data, FIN,
reset, or close (no `.stopped` read result; `ReadResult.stopped` is retained for compatibility
only), and snapshots record the peer code in `stopSendingReceived` while `peerClosed` ignores
STOP_SENDING and no readable wake arises from STOP_SENDING alone. Local `stopSending` is an
independent receive-side request allowed on receive-capable streams including after peer
STOP_SENDING (refused `.engine (.stream .invalidTransition)` only on a send-only local
unidirectional stream) and records its code in `stopSendingSent`. Unread complete received
responses are mirrored per stream and delivered before a following connection close, idle
timeout, or peer reset terminal across `takeData`, `StreamHandle.read`/`read?`, parked reads,
directional read views, and server-accepted handles; a complete `STREAM(data, FIN)` response
coalesced with `RESET_STREAM` in the same received datagram/transition is preserved via a
receive pre-scan into the per-stream mirror and delivered as data+FIN before the reset
terminal, while partial unread data without FIN is discarded. `takeData`
terminals are delivered exactly once while `StreamHandle.read` errors are sticky, and local
handle `close`/shutdown takes precedence over every terminal and discards the mirrored buffer.
`openStream` parks after the peer's transport parameters are
known when peer `MAX_STREAMS` credit is exhausted, in a single bounded mixed-kind FIFO
(`maxPendingOpens`, default 16) that refuses `.admissionFull` when full; before peer
transport parameters are known it keeps the immediate `.engine (.stream
.streamLimitExceeded)` refusal. `ConnectionObservation` reports remaining peer credit in
`peerStreamCreditBidi`/`peerStreamCreditUni` (`none` before peer transport parameters, `some
remaining` after) and the FIFO depth in `pendingStreamOpens`. `read?` and `openStream?` take
`(hooks, clock, stop, deadline)`, return `.cancelled` on a winning stop and `.deadline` on an
expired deadline, and withdraw a pending read or parked open without consuming bytes or
credit, leaving the handle and connection usable; the unbounded `read` and `openStream` keep
their semantics. The directional views `readView`/`writeView` are
`LeanIn.Net.ConnectedStream DriverError StreamHandle` values that work with LeanIn
`BufReader`/`BufferedWriter`; every view operation is a `Task.EAsync` machine-op awaitable
(as well as monadic), wrong-direction operations refuse `.wrongDirection`, the read view's
`recv?` maps a winning stop to `none` and a deadline to `.deadline`, and the write view's
`finish?` adopts LeanIn #284's optional finish capability, mapping to `StreamHandle.finish`
(write-half FIN after accepted writes, idempotent after success, leaving the read side and
handle open) while its `close` is local release with no wire frame;
`BufferedWriter.finish` drains buffered bytes, flushes, and finishes the write half,
while `BufferedWriter.close` performs full local release. The read view offers no `finish?` and
reports `.unsupported`. Peer `MAX_STREAMS` credit-growth release after parking and the
withdrawn parked-open kind's index observation are not scenario-covered by the current
contracts. The server handle provides destination-CID demultiplexed `acceptConnection`.
`quic-driver-check` links OpenSSL and libuv (`-lssl -lcrypto -luv`) and runs 31 real loopback
behavior contract groups (279 cases, register `tests/driver-contract.md`) through
`tests/driver-check.sh` with credentials generated at run time under a temporary directory
(no committed private keys, no public network): the fourteen existing groups (51 cases) are
the ten `DRV1`–`DRV10` groups (23 cases) covering a real loopback client/server handshake, a
client Retry handshake over a Retry-issuing peer, idle timeout, connection close, concurrent
bidirectional and unidirectional streams with bounded reads and FIN, flow control and
backpressure, stream reset/stop-sending lifecycle, server refusal isolation, configuration
and credential refusals including mismatched ALPN and a peer-rejected handshake, and closing
the server with pending accept and close waiters; `contract/drv-turn1` (15 cases,
`TURN1`–`TURN7`) pinning the deterministic turn seam, bounds, deferrals, owner-lane identity,
and new error shapes; `contract/drv-session1` (5 cases, `SESS1`–`SESS5`) pinning the live
turn hook, retained receive, explicit-input step, zero-cap progress, and generic `stepWith`;
and `contract/drv-owner1` (3 cases, `OWN1`–`OWN3`) and `contract/drv-ownbase1` (5 cases,
`LANE1`, `IDEM1`, `WAIT1`, `CONC2`, `CONC1`) pinning owner-lane affinity and wrong-lane
refusal, unpinned owner-routed control and snapshot reads, strict `SharedWake` wakes,
idempotent shared-handle close, pending-waiter failure, concurrent shutdown completion, and
typed shutdown-failure preservation. The eight stream groups (164 cases, scenarios
`ST1`–`ST17`) add `contract/drv-st-cause1` (2 cases, `ST1`), `contract/drv-st-cancel1` (3
cases, `ST2`, `ST3`, `ST7`), `contract/drv-st-admission1` (4 cases, `ST4`–`ST6`),
`contract/drv-st-backpressure1` (2 cases, `ST8`), `contract/drv-st-views1` (5 cases,
`ST9`–`ST13`), `contract/drv-st-admission2` (2 cases, `ST14`, `ST15`),
`contract/drv-st-errors1` (145 cases, `ST16`), and `contract/drv-st-machine1` (1 case,
`ST17`), pinning typed causes, cancelable/deadline reads and opens, parked admission and
credit observation, bounded send backpressure, directional views over `BufReader` and
`BufferedWriter`, error-surface breadth, and a compiled pinned-body machine; the ST16 cases
cover the new nullary causes' stable `Repr`/`BEq` and the ST17 machine check awaits the views
as LeanIn machine operations. The four live groups (41 cases) add `contract/drv-live-api1`
(23 cases, `LAPI1`–`LAPI3`), `contract/drv-live-turn1` (7 cases, `LIVET1`–`LIVET7`),
`contract/drv-live-ops1` (6 cases, `LIVOP1`–`LIVOP6`), and `contract/drv-lane1` (5 cases,
`LDIR1`–`LDIR5`), pinning the live hook/`TurnContext` API and mutual exclusion, bounded live
batches/snapshots/wakes/fairness/coalesced emission and fatal hook error, owned-copy
`takeData`, partial `write`, owned `writeOwned`, lifecycle operations and the single stream
registry, and same-owner-lane direct-path ordering/equivalence, parked waits, cancellation,
and preserved server queue path. The terminal group `contract/drv-term1` (5 cases,
`TERM1`–`TERM5`) pins directional peer STOP_SENDING and local `stopSending`, separate snapshot
codes and `peerClosed`, no `.stopped` read/takeData terminal, complete-response data+FIN
precedence over connection close/idle timeout/reset including same-transition coalesced
complete `STREAM(data, FIN)` before `RESET_STREAM`, discarded partial data on reset/close,
local close precedence, directional read-view delivery, and `takeData` `maxBytes=0` non-consumption. The three ByteArray groups (12 cases) add `contract/drv-byte1`
(4 cases, `BYTE1`–`BYTE4`), `contract/drv-byte2` (5 cases, `BYTE5`–`BYTE9`), and
`contract/drv-byte3` (3 cases, `BYTE10`–`BYTE12`), pinning owned-chunk `writeOwned`
buffering/empty-chunk skipping/mutation isolation/all-or-nothing over-bound refusal,
`writeBytes` wire-byte identity against legacy list `write`, mid-chunk credit slicing through
live `TurnContext.flush`/`finish`, bounded `readBytes`/`readBytes?` exact ByteArray data and
reset/cancel/withdrawal behavior, directional view and legacy-list parity, client/server repeated
same-length flush buffer reuse with exact peer bytes/FIN and positive `sendBufferReuses`, and
dry `step` leaving datagrams/bytes/`sendBufferReuses` unchanged. The cancellation group
`contract/drv-st-cancel2` (6 cases, `CT1`–`CT6`) pins stop-before-data, deadline-before-data
(already-due deadline resolves without arming), data-before-stop-or-deadline (winning data
retires the losing deadline arm), repeated and late calls with no stale arms or loss,
immediate-data fast path with unchanged `cancelArmRegistrations`, and close while parked on
the server connection with the typed `.engine .connectionClosed` cause, retired deadline
arm, zero stop waiters, and no leftover harness timers. The package's
`packages/quic-driver/tests/contract-package.sh`
(PKG1) verifies its pinned manifest, tracked offline dependency fixture bundles, and a fresh
offline loopback build and check (`lake build`, never `lake update`, which would regenerate the
cross-package `leanin-core` path and break transitive builds), and
`packages/quic-driver/tests/contract-root-ffi-free.sh` (FFI1) verifies the FFI-free root
`Quic` boundary with required root paths and approved-path drift checks and root `lake build`
and `quic-check` green. The delivered independent OpenSSL QUIC peer interop package
(`packages/quic-interop`) requires the root `quic` package and `packages/quic-driver` by path
and inherits the driver's pinned
`sc-crypto-ffi` v0.2.0, LeanIn v0.34.1, and `sc-tls-lean` v0.9.0 manifest pins; its
`quic-interop-server` executable drives the delivered `QuicDriver.Server.start` with
`QuicCrypto.primitives`, real `QuicTls.adapter`, and the live `LeanIn.Runtime.Clock.live` on
loopback `127.0.0.1:0` with ALPN `h3`, and its executable `interop.sh` check drives that
server with OpenSSL 3.5.8's independent `openssl s_client -quic` over loopback using
runtime-generated temporary EC P-256 CA, server, and clientAuth credentials, per-run
payloads, live server observation evidence, exact bidirectional stream byte comparison,
stage-specific failure diagnostics, and server and temporary-file cleanup on exit; it runs as
the last leg of the `ROADMAP.md` roadmap gate. Its behavior contract `tests/interop-contract.md`
pins `IX1`–`IX6` (success and positive control, missing OpenSSL, untrusted CA, tampered reply,
combined root purity/coexistence and gate legs, and SIGTERM/143 and SIGINT/130 signal
diagnostics with server-process cleanup) through `tests/interop-contract.sh`; the package
carries no separate `PKG1`/`FFI1` boundary scripts or offline dependency fixture bundles.
HTTP/3 (in `sc-http-lean`) remains planned; server-side Retry generation, pure-core
AES-256-GCM and `TLS_AES_256_GCM_SHA384`, 0-RTT, connection migration and path validation, and
pure-core socket behavior remain deferred. The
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
| `packages/quic-tls` | OpenSSL (`-lssl -lcrypto`) | concrete IO TLS 1.3 handshake adapter over `sc-tls-lean` v0.9.0 `Tls.Handshake.Session` (`QuicTls.Adapter`/`adapter`), pure `QuicTls.Config`/mapping and `processNativeEvents` projection into `Quic.Tls`, and loopback exchanges against an independent OpenSSL C peer with runtime-generated temporary credentials |
| `packages/leanin-quic` | LeanIn | datagram loop over `LeanIn.Net.Udp.PinnedClient`, timers on the runtime clock, connection demux, stream handles |
| `packages/quic-driver` | OpenSSL (`-lssl -lcrypto`) + LeanIn/libuv (`-luv`) | concrete loopback connection and stream driver (`QuicDriver`) over the pure engine, `QuicCrypto.primitives`, `QuicTls.adapter`, and LeanIn UDP carrier, with an owner-lane client session, pure and live turn hooks and deterministic step seam, owner-lane direct `StreamHandle` path, ByteArray chunk/slice hot path with owned writes and reusable owner-lane output buffers, and real TLS 1.3 loopback checks |
| `packages/quic-interop` | OpenSSL (`-lssl -lcrypto`) + LeanIn/libuv (`-luv`) | independent OpenSSL QUIC peer interop check: `quic-interop-server` over `QuicDriver.Server.start` and `interop.sh` driving it with `openssl s_client -quic` over loopback, runtime-generated temporary mTLS credentials, structured driver evidence, exact byte comparison, failure and signal diagnostics |
| `sc-tls-lean` (external) | none | record-free TLS 1.3 handshake session (TLS phases, exported traffic secrets, opaque extension payload, ALPN, alerts) for QUIC (RFC 9001); v0.9.0 is pinned by `packages/quic-tls` |
| `sc-http-lean` (consumer) | none | HTTP/3 framing and QPACK over the QUIC stream seam; its transport package drives a QUIC connection |

The core keeps the same split `sc-http-lean` uses: the library defines values and decisions and
performs no I/O; an adapter owns the socket, timers, and executor. HTTP/3 stays in
`sc-http-lean`; this repository aims to be a general-purpose QUIC core and carrier.

## Build

```sh
nix develop "path:$PWD" -c lake build
nix develop "path:$PWD" -c lake exe quic-check
nix develop "path:$PWD" -c bash -c 'cd packages/quic-crypto && lake build && lake exe quic-crypto-check'
nix develop "path:$PWD" -c bash -c 'cd packages/leanin-quic && lake build && lake exe leanin-quic-check'
nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && lake exe quic-tls-check'
nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && lake exe quic-driver-check'
nix develop "path:$PWD" -c bash -c 'bash packages/quic-interop/interop.sh'
```

`lake build` builds the pure `Quic` library, the only default target. `quic-check` is the
runnable check executable under `tests/` (249 groups, 8124 cases); it is not part of the default
target, and test and package sources stay out of it. `packages/quic-crypto` is a separate Lake
package that requires the root `quic` package and pins `sc-crypto-ffi` v0.2.0 from
`scidonia/sc-crypto-lean` (`packages/sc-crypto-ffi`); its `lake build` compiles the `QuicCrypto`
adapter library, and `quic-crypto-check` links OpenSSL (`-lcrypto`) and runs its vectors and
behavior contracts (457 cases in 26 groups). The pure `Quic` library and root `lakefile.lean`
remain FFI-free. The package's `packages/quic-crypto/tests/contract-package.sh` and
`packages/quic-crypto/tests/contract-root-ffi-free.sh` verify its pinned manifest and offline
bundle provisioning, and the FFI-free root boundary, respectively. The LeanIn carrier is the
separate `packages/leanin-quic` package (LeanIn v0.34.1 pinned); the package command builds
`LeaninQuic` and runs `leanin-quic-check` (1598 cases, including `c1-package-pin` 23,
`c1-pure-core-boundary` 5, and `slice1-client-arms` 18), which covers deterministic fake
handshake and crypto seams plus a loopback UDP exchange. The carrier, driver, and interop
manifests pin `leanin` at v0.34.1 and carry the inherited `«leanin-core»` path entry at
`.lake/packages/leanin/leanin-core`; no package adds an explicit `leanin-core` require.

`packages/quic-tls` is a separate Lake package that requires the root `quic` package and pins
`sc-tls-lean` v0.9.0 from `scidonia/sc-tls-lean` (annotated tag object
`784ccd30a9c99d6d81b90dce89d148e4ee5d7503`, manifest rev
`d6496a88f9a08288b9fb418a40144095175deb86`); its `lake build` compiles the `QuicTls` library
(`Config`, `Mapping`, `Adapter`), and `quic-tls-check` links OpenSSL (`-lssl -lcrypto`) and
runs 310 pure vector and contract cases across 17 groups, then `tests/peer-exchange.sh`, which
builds the independent OpenSSL QUIC-TLS C peer and drives 12 adapter and peer contract groups
(34 cases) over loopback with credentials generated at run time under a temporary directory
(no committed private keys, no public network). The package's
`packages/quic-tls/tests/contract-package.sh` (PKG1) and
`packages/quic-tls/tests/contract-root-ffi-free.sh` (FFI1) verify its pinned manifest and
offline bundle provisioning, and the FFI-free root `Quic` boundary with required root paths
and approved-path drift checks and root `lake build` and `quic-check` green (249 groups, 8124
cases), respectively.

`packages/quic-driver` is a separate Lake package that requires the root `quic` package and
the three adapter packages by path (`../quic-crypto`, `../leanin-quic`, `../quic-tls`), pins
`sc-crypto-ffi` v0.2.0, LeanIn v0.34.1, and `sc-tls-lean` v0.9.0 in its manifest, and ships
three tracked offline dependency fixture bundles under `tests/fixtures/` (the LeanIn bundle is
`leanin-v0.34.1.bundle` and the `sc-tls-lean` bundle is `sc-tls-lean-v0.9.0.bundle`, with the
superseded `leanin-v0.30.0.bundle`, `leanin-v0.29.0.bundle`, `leanin-v0.28.1.bundle`,
`leanin-v0.27.0.bundle`, and `sc-tls-lean-v0.8.0.bundle` absent). Its `lake build`
compiles the `QuicDriver` library, and `quic-driver-check` links OpenSSL and libuv
(`-lssl -lcrypto -luv`) and runs 31 real loopback behavior contract groups (279 cases)
through `tests/driver-check.sh` with credentials generated at run time under a temporary
directory (no committed private keys, no public network): the ten `DRV` groups cover real
handshake, a client Retry handshake over a Retry-issuing peer, idle timeout, connection
close, concurrent streams, flow control, reset/stop-sending lifecycle, server refusal
isolation, configuration/credential refusals, and server close with pending waiters; the
four existing groups cover the owner-lane client session turn hook, bounded deterministic
turn step seam, owner-lane affinity and wrong-lane refusal, unpinned owner-routed control
and snapshot reads, strict `SharedWake` wakes, idempotent shared-handle close,
pending-waiter failure, concurrent shutdown completion, and typed shutdown-failure
preservation; the eight stream groups (`contract/drv-st-cause1`,
`contract/drv-st-cancel1`, `contract/drv-st-admission1`, `contract/drv-st-backpressure1`,
`contract/drv-st-views1`, `contract/drv-st-admission2`, `contract/drv-st-errors1`, and
`contract/drv-st-machine1`; 164 cases, `ST1`–`ST17`) cover stream lifecycle and typed
causes, cancelable/deadline reads and opens, parked `MAX_STREAMS` admission and peer-credit
observation, bounded send-buffer backpressure, directional `ConnectedStream` views with
`BufReader`/`BufferedWriter`, error-surface breadth, and a compiled pinned-body machine
check; and the four live groups (41 cases) are `contract/drv-live-api1` (23 cases,
`LAPI1`–`LAPI3`), `contract/drv-live-turn1` (7 cases, `LIVET1`–`LIVET7`),
`contract/drv-live-ops1` (6 cases, `LIVOP1`–`LIVOP6`), `contract/drv-lane1` (5 cases,
`LDIR1`–`LDIR5`), and the terminal group `contract/drv-term1` (5 cases, `TERM1`–`TERM5`,
pinning directional STOP_SENDING and complete-response terminal precedence including
same-transition coalesced complete response before reset); and the three ByteArray groups
(12 cases) are `contract/drv-byte1` (4 cases, `BYTE1`–`BYTE4`),
`contract/drv-byte2` (5 cases, `BYTE5`–`BYTE9`), and `contract/drv-byte3` (3 cases,
`BYTE10`–`BYTE12`), pinning owned `writeOwned`/`writeBytes` semantics, bounded `readBytes`/
`readBytes?` ByteArray reads, directional-view and legacy-list parity, reusable owner-lane
output buffers with `sendBufferReuses`, and send-free deterministic `step`; the cancellation
group `contract/drv-st-cancel2` (6 cases, `CT1`–`CT6`) pins stop/deadline/data ordering,
repeated/late calls, immediate-data fast path via `cancelArmRegistrations`, and close while
parked. The package's `packages/quic-driver/tests/contract-package.sh` (PKG1) verifies
its pinned manifest, fixture bundles, and a fresh offline package build and check (running
`lake build`, never `lake update`, which would regenerate the cross-package `leanin-core` path),
and
`packages/quic-driver/tests/contract-root-ffi-free.sh` (FFI1) verifies the unchanged,
FFI-free root `Quic` boundary with root `lake build` and `quic-check` green. The package
also carries the non-default, measurement-only `quic-driver-bench` executable (same
`-lssl -lcrypto -luv` link arguments), run through
`nix develop "path:$PWD" -c bash -c 'bash packages/quic-driver/bench/run.sh'` with
runtime-generated temporary credentials; it is not part of `lake build` or
`quic-driver-check`, and its recorded run is in `packages/quic-driver/bench/REPORT.md`.
For the byte-path change the unchanged harness was run before and after with short
locked per-leg invocations (reduced warmup/iterations because of machine-wide lock contention,
baseline from a copied base binary through the `run.sh` lake shim), for example under the
host heavy-build lock:
`nix develop "path:$PWD" -c bash -c 'bash packages/quic-driver/bench/run.sh --legs=<leg> --warmup=<n> --iterations=<n>'`:
legs 1 and 4 used warmup=2, iterations=5; legs 2 and 3 used warmup=1, iterations=3; leg 5
used a short reduced run. Observed `live_view_roundtrip` median ns (warmup=1, iterations=3)
changed from 449,776 to 447,373 at
64 B, 892,711 to 709,692 at 512 B, 3,689,377 to 2,615,993 at 4096 B, and 52,929,215 to
33,065,989 at 16384 B. Leg 2's pure conversion/copy rows still measure the reference
list/copy patterns, while the live legs exercise the changed driver path; `bench/` is
unchanged. For CT the same unchanged harness was run on the base tree and on the final tree
with `--legs=1,5 --warmup=10 --iterations=50` under the host heavy-build lock:
`nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build quic-driver-bench && bash bench/run.sh --legs=1,5 --warmup=10 --iterations=50'`
(exit 0 on both): leg-5 `cancel_prefired` median ns went 18,254 → 4,659,
`cancel_after_park` 21,000 → 25,369, and `deadline_expiry` 23,555 → 25,319; leg-1
`read_zero` 4,699 → 4,890, `read_data` 1,369,288 → 1,366,603, and `openStream`
537,354 → 541,492. Leg-5's printed `spawned_tasks`/`withdraw_roundtrips` labels are
hardcoded in the unchanged harness and are not implementation evidence after CT. The full
final-tree gate is green: root build and `quic-check` 8124 cases, crypto 457, LeanIn carrier
1598, TLS 310 pure plus peer groups, driver 31 groups/279 cases, OpenSSL interop 47/47, and
PKG1/FFI1. For LS (issue #18) the harness gains leg 6 (`--legs=6 --connections=N`): N client
connections share one owner lane with a distinct loopback server lane, two paired
bidirectional streams per connection, forwarding-style live-hook pieces with burst pending
work and one bounded idle gap, recording per-connection and aggregate throughput, per-turn
and per-packet latency p50/p99, wake counts, RSS, per-connection `TurnConfig` bound checks,
and structural fairness observations. The stress workload observed pre-fix starvation from
the client actor loop's immediate re-loop while pending work remained, so the client session
actor loop now yields one owner-lane scheduling slice between busy turns when pending work
remains; the FAIR1 contract at `packages/quic-driver/bench/tests/fairness-contract.md`
(`bash packages/quic-driver/bench/run.sh --fairness-contract=FAIR1`) failed on the pre-fix
benchmark commit with a two-turn same-connection run while the other connection was queued
and passes on the fixed tree with a one-turn maximum. The post-fix N=1/16/64 run, the earlier
starvation observation, and the complete per-connection results are recorded in
`packages/quic-driver/bench/REPORT.md`; driver checks remain 31 groups/279 cases and the
final gate is green (root 8124, crypto 457, LeanIn carrier 1598, TLS 310 pure plus peer
groups, driver 31/279, interop 47/47, PKG1/FFI1). For PB (LeanIn v0.30.0 pin, no API adoption)
the unchanged harness was run before (base `32adc65`, LeanIn v0.29.0 isolated copy) and after
(LeanIn v0.30.0 pin tree) on the same host and session under the shared heavy-build lock:
`--legs=1 --warmup=10 --iterations=50` gave `read_data` median 1,436,166 → 1,483,366 ns
(+47,200 ns / +3.3%, within host/load noise), and `--legs=3` gave identical live received
counters (33 datagrams, 987 bytes, 33 turns, 1.000 datagrams per turn, 29.909 bytes per
datagram); both commands exit 0 on both sides. The complete commands, output, and limits are
recorded in `packages/quic-driver/bench/REPORT.md`, and the result is an observation, not a
performance-improvement claim.

`packages/quic-interop` is a separate Lake package that requires the root `quic` package and
`packages/quic-driver` by path (`../..`, `../quic-driver`), inherits the same pinned
`sc-crypto-ffi` v0.2.0, LeanIn v0.34.1, and `sc-tls-lean` v0.9.0 manifest graph, and carries
no separate `PKG1`/`FFI1` scripts or offline dependency fixture bundles. Its
`lake build quic-interop-server` compiles the `quic-interop-server` executable
(`-lssl -lcrypto -luv`), which configures `QuicDriver.Server.start` from the environment
(`QUIC_INTEROP_CA`, `QUIC_INTEROP_SERVER_CERT`, `QUIC_INTEROP_SERVER_KEY`,
`QUIC_INTEROP_CLIENT_PAYLOAD`, `QUIC_INTEROP_SERVER_REPLY`) with ALPN `h3`,
`QuicCrypto.primitives`, real `QuicTls.adapter`, and `LeanIn.Runtime.Clock.live` on loopback
`127.0.0.1:0`, accepts one connection and stream, reads the exact expected payload, writes the
exact reply and finishes the stream, closes the connection cleanly, and prints structured
evidence from the live driver observation. The executable `interop.sh` generates temporary
EC P-256 CA, `localhost` server leaf, and clientAuth leaf credentials and per-run payloads
under `mktemp -d`, builds and starts the server, drives it with OpenSSL 3.5.8
`openssl s_client -quic -connect 127.0.0.1:<port> -alpn h3 -ciphersuites
TLS_AES_128_GCM_SHA256:TLS_CHACHA20_POLY1305_SHA256 -CAfile <ca> -servername localhost
-verify_hostname localhost -verify_return_error -cert <client> -key <client> -brief -ign_eof`,
checks the server's live `established` observation (`handshakeComplete=true` and positive
datagram/byte counters), exact received/replied payload bytes, the client's
`CONNECTION ESTABLISHED`, `Protocol version: QUICv1`, `Verification: OK`, and
`Verified peername: localhost` lines, and byte-exact server reply on the client's stdout,
then prints `interop: ok client->server=<n> bytes server->client=<n> bytes` and exits 0.
Failure exits nonzero with a stage-specific stderr diagnostic; SIGINT exits 130 with
`interop: signal: interrupted by SIGINT` and SIGTERM exits 143 with `interop: signal:
interrupted by SIGTERM`, and the exit trap kills and waits for the server and removes the
temporary directory. Its behavior contract `tests/interop-contract.md` pins `IX1`–`IX6`
through `tests/interop-contract.sh` with focused commands
`nix develop "path:$PWD" -c bash -c 'bash packages/quic-interop/tests/interop-contract.sh --scenario IXn'`
for `IX1`..`IX6`; `interop.sh` runs as the last conditional clause of the `ROADMAP.md` roadmap
gate. The pure `Quic` library and root `lakefile.lean` remain FFI-free. HTTP/3 remains
planned. See `ROADMAP.md` for the planned layout and `AGENTS.md` for the repository's build
and proof decisions.
