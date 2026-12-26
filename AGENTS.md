# Repository instructions

## Toolchain

`lean-toolchain` pins `leanprover/lean4:v4.35.0`; `flake.nix` provides that exact release in the
dev shell, with a C compiler, OpenSSL, libuv and pkg-config for the crypto FFI adapter and the
TLS bridge and carrier work; the pure library build needs none of them. Run every command that
needs the toolchain through the flake, never an activated shell or `direnv`:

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
  `nix develop "path:$PWD" -c lake exe quic-check` (249 groups, 8124 cases).
- `packages/quic-crypto` is a separate Lake package that requires the root `quic` package and
  pins `sc-crypto-ffi` v0.2.0 (git rev `8541e02454cc9202f4bc681607d2ef726efc6662`, subdir
  `packages/sc-crypto-ffi`): build and check it with
  `nix develop "path:$PWD" -c bash -c 'cd packages/quic-crypto && lake build && lake exe quic-crypto-check'`
  (457 cases in 26 groups; the executable links OpenSSL with `-lcrypto`). The root `Quic`
  library and root `lakefile.lean` remain FFI-free and never require the package or `ScCrypto`.
  The package's contract checks are `bash packages/quic-crypto/tests/contract-package.sh` (PKG1:
  pinned manifest, offline fixture bundle, fresh package build and check) and
  `bash packages/quic-crypto/tests/contract-root-ffi-free.sh` (FFI1: required root paths and
  approved-path drift checks, and root paths free of FFI imports or `@[extern]`).
- The LeanIn carrier is a separate package, `packages/leanin-quic` (LeanIn v0.34.1 pinned,
  tag commit `8fd028ee28d00368e40c2fcfad1c31258f4ef099`). Build and check it with
  `nix develop "path:$PWD" -c bash -c 'cd packages/leanin-quic && lake build && lake exe leanin-quic-check'`;
  the package builds `LeaninQuic` and the executable covers deterministic fake handshake and
  crypto seams plus a loopback UDP exchange (1598 cases, including `c1-package-pin` 23,
  `c1-pure-core-boundary` 5, and `slice1-client-arms` 18). The carrier, driver, and interop
  manifests pin `leanin` at v0.34.1 and carry the inherited `«leanin-core»` path entry at
  `.lake/packages/leanin/leanin-core`; no package adds an explicit `leanin-core` require. The
  client carrier loop parks in
  `Runtime.selectOwner` over a retained `Submitted.start` UDP receive (`recvFromWith?` with
  `maxSize := 65536`, `deadline := none`, `stop := none`), a submitted `Mpsc.awaitOwner`
  mailbox wake on the strict `Mpsc.attachOwner` route, and an absolute `SelectArm.deadline`
  arm; losing arms and command wakes preserve the retained receive and its datagram with no
  per-command stop-token cancellation or `.busy`, while the server carrier loop keeps its
  stop-token receive.
- `packages/quic-tls` is a separate Lake package that requires the root `quic` package and
  pins `sc-tls-lean` v0.9.0 (git `https://github.com/scidonia/sc-tls-lean.git`, annotated tag
  object `784ccd30a9c99d6d81b90dce89d148e4ee5d7503`, manifest rev
  `d6496a88f9a08288b9fb418a40144095175deb86`): build and check it with
  `nix develop "path:$PWD" -c bash -c 'cd packages/quic-tls && lake build && lake exe quic-tls-check'`
  (310 pure cases in 17 groups, followed by 12 independent-peer groups run through
  `tests/peer-exchange.sh` against an OpenSSL QUIC-TLS C peer over loopback with credentials
  generated at run time under a temporary directory; the executable links OpenSSL with
  `-lssl -lcrypto`). The `QuicTls` library exposes `QuicTls.Config`, `Mapping`, and the
  concrete IO `QuicTls.Adapter`/`adapter` over `Tls.Handshake.Session` (`start`, `feed`,
  `drain`, `abort`, `free`), with pure event/error mapping and `processNativeEvents`
  projection into `Quic.Tls`; it exposes no pure `Quic.Handshake` value and imports no
  `Std.Async` or `LeanIn`. The root `Quic` library and root `lakefile.lean` remain FFI-free
  and never require the package or `Tls`. The package's contract checks are
  `bash packages/quic-tls/tests/contract-package.sh` (PKG1: pinned manifest, offline fixture
  bundle, fresh package build and check) and
  `bash packages/quic-tls/tests/contract-root-ffi-free.sh` (FFI1: required root paths and
  approved-path drift checks against the base revision, root paths free of FFI imports or
  `@[extern]`, with root `lake build` and `quic-check` green).
- `packages/quic-driver` is a separate Lake package that requires the root `quic` package and
  the three adapter packages by path (`../quic-crypto`, `../leanin-quic`, `../quic-tls`) and
  pins `sc-crypto-ffi` v0.2.0, LeanIn v0.34.1, and `sc-tls-lean` v0.9.0 in its manifest, with
  three tracked offline dependency fixture bundles under `tests/fixtures/` (the LeanIn bundle
  is `leanin-v0.34.1.bundle` and the `sc-tls-lean` bundle is
  `sc-tls-lean-v0.9.0.bundle`, with the superseded `leanin-v0.30.0.bundle`,
  `leanin-v0.29.0.bundle`, `leanin-v0.28.1.bundle`, `leanin-v0.27.0.bundle`, and
  `sc-tls-lean-v0.8.0.bundle` absent): build and check it
  with
  `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && lake exe quic-driver-check'`
  (31 behavior contract groups, 279 cases, through `tests/driver-check.sh`, which generates
  temporary CA, server, and client credentials with OpenSSL at run time; the executable links
  OpenSSL and libuv with `-lssl -lcrypto -luv`). A non-default measurement-only benchmark
  executable, `quic-driver-bench` (same `-lssl -lcrypto -luv` link arguments), runs the
  hot-path harness through
  `nix develop "path:$PWD" -c bash -c 'bash packages/quic-driver/bench/run.sh'` from the
  repository root or `bash bench/run.sh` from the package root; the runner generates temporary
  credentials, and running `lake exe quic-driver-bench` directly requires
  `QUIC_DRIVER_CA`, `QUIC_DRIVER_SERVER_CERT`, `QUIC_DRIVER_SERVER_KEY`,
  `QUIC_DRIVER_CLIENT_CERT`, and `QUIC_DRIVER_CLIENT_KEY`. The harness is not part of
  `lake build` or `quic-driver-check`, and its recorded run and prioritized costs are in
  `packages/quic-driver/bench/REPORT.md`; the byte-path before/after command, reduced
  warmup/iteration configuration, observed `live_view_roundtrip` medians, pure-leg limits,
  the CT cancellation before/after `--legs=1,5 --warmup=10 --iterations=50` medians and
  hardcoded leg-5 label limit, and final-tree gate counts are summarized in `README.md`. The
  PB LeanIn v0.30.0 pin receive-path before/after observation on the same host and session
  (`--legs=1 --warmup=10 --iterations=50`: `read_data` median 1,436,166 → 1,483,366 ns,
  +47,200 ns / +3.3% within noise; `--legs=3`: identical live received counters) and its
  limits are recorded in `packages/quic-driver/bench/REPORT.md`.
  Leg 6 (`--legs=6 --connections=N`) measures 1, 16, and 64 client connections sharing one
  owner lane with a distinct server lane, paired forwarding streams, burst pending work, and
  bounded idle gaps; it reports per-connection and aggregate throughput, per-turn and
  per-packet p50/p99, wake counts, RSS, per-connection `TurnConfig` bound checks, and
  structural fairness observations. The client actor loop yields one owner-lane scheduling
  slice between busy turns when pending work remains; the bench-side FAIR1 contract at
  `packages/quic-driver/bench/tests/fairness-contract.md` pins the one-turn maximum while a
  co-located connection is queued, and the post-fix N=1/16/64 measurements are recorded in
  `packages/quic-driver/bench/REPORT.md`; `quic-driver-check` remains 31 groups/279 cases.
  The `QuicDriver` library exposes
  `DriverError` (including typed `wrongLane`, `turnReentrant`, `ownerWakeUnavailable`,
  `ownerWakeRefused`, the stream lifecycle causes `cancelled`, `deadline`, `idleTimeout`,
  `admissionFull`, `sendBufferLimitExceeded`, and `wrongDirection`, with identity-free
  `BEq`/`Repr` for the nullary causes), `TlsCredentials`, `ClientConfig`, `ServerConfig` (with
  `defaultMintConnectionId`, `maxSendBufferBytes` default 16384, and `maxPendingOpens`
  default 16), `ConnectionObservation` (with `peerStreamCreditBidi`, `peerStreamCreditUni`,
  `pendingStreamOpens`, `sendBufferReuses`, and `cancelArmRegistrations`), `ReadResult`,
  `ReadBytesResult`, the opaque `OwnerLane`
  (`OwnerLane.ofCurrent?`, `OwnerLane.same`), the turn seam (`TurnEvent`, `TurnAction`,
  `DeferCause`, `DeferredOutcome`, `TurnBatch`, `TurnConfig`, `TurnHook`, `TurnResponse`,
  `TurnObservation`, `SessionOptions`, `TurnState`, `StepOutput`, `TurnApply`,
  `TurnApplication`), the live turn surface (`TurnWake`, `OpDeferCause`, `StreamOp`,
  `WriteAccepted`, `TakeDataResult`, `ConnectionSnapshot`, `StreamSnapshot`, opaque
  `TurnContext`, `LiveTurnHook`), deterministic pure `step` and generic `stepWith`,
  `QuicDriver.Client.start`, `QuicDriver.Client.startWithOptions`, `QuicDriver.Server.start`,
  the directional views `readView`/`writeView` (`LeanIn.Net.ConnectedStream DriverError
  StreamHandle`), and the opaque `ConnectionHandle` (`localAddr`, `ownerLane`, `observation`,
  `turnObservation`, `step`, `waitEstablished`, `openStream`, `openStream?`, `acceptStream`,
  `close`, `closeApplication`, `waitClosed`, `shutdown`, `requestTurn`, `requestTurnAt`),
  `ServerHandle` (`localAddr`, `acceptConnection`, `close`), and `StreamHandle` (`streamId`,
  `kind`, `closed`, `read`, `read?`, `readBytes`, `readBytes?`, `write`, `writeBytes`,
  `writeOwned`, `flush`, `finish`, `reset`, `stopSending`, `close`). LeanIn #283/#284
  adoption is complete. The client connection
  runs a serialized owner-lane session actor in `QuicDriver.Session` over `LaneHandoff.Mpsc`
  data/control rings drained by `MpscControl.turn`: the actor and its retained owner-lane arms
  run on the owner lane captured at `Client.start` via LeanIn `Task.MonadAsync.spawn`. The
  actor parks in `Runtime.selectOwner` over a single retained `Submitted.start` UDP receive
  (`recvFromWith?` with `maxSize := 65536`, `deadline := none`, `stop := none`), a submitted
  `Mpsc.awaitOwner` mailbox wake attached on the strict `Mpsc.attachOwner` route from
  `SessionOptions.ownerWake` (`SharedWake.attach`) or the captured runtime owner-wake route
  (with no `resumeShared` fallback), and a retained absolute `SelectArm.deadline` arm for the
  next engine deadline. A losing arm or command wake neither cancels nor consumes the accepted
  receive, a preserved datagram is delivered once on re-arm with no `.busy`, no per-command
  stop-token cancellation is used, owner-route continuation resolution keeps owner-lane
  affinity, and teardown retires the retained arms. Wake attachment, arm submission, and
  retirement helpers are file-private to `Session.lean` without changing the public seam.
  Parked cancelable reads and opens on the client owner lane use a one-shot completion
  delivered through the owner route and register a stop observer (`SelectArm.cell` over the
  stop cell) and optional absolute deadline (`SelectArm.deadline` at `clock.now + offset`)
  on the actor's `Runtime.selectOwner` arm set instead of spawning a race task or allocating
  a reply `Task.Join`; stop/deadline wins remove only the pending entry and deliver
  `.cancelled`/`.deadline`, data/open/terminal/close wins retire losing arms, and an
  immediate precheck/attempt resolves before registration or arming. The driver server loop
  keeps its queue/mutex stream path and uses the owner-lane `selectOwner` arm set for parked
  read/open cancellation arms; its idle receive stays on the controlled stop-token receive
  when no retained or per-operation arms are pending (a hybrid park preserving turn timing),
  command-join resolutions use the loop step's owner-lane route, and the retained command
  wake, stop cancellation, and stop-transition errors use the captured strict owner push.
  LeanIn's `PinnedConn` is not constructible over `Udp.PinnedClient`, so the session uses this
  constructible serialized owner-lane task and `MpscControl` actor shape rather than a
  compiled pinned-body `async def` machine, which remains a later optimization toward #188.
  The synchronous pure
  `TurnHook` is invoked once per non-idle owner-lane turn
  with bounded event, packet, and action caps each clamped to at least 1 (a configured zero is
  treated as 1 so pending work progresses); idle turns invoke no hook; returned actions apply
  in the same turn where credit and buffers allow; deferred outcomes carry a typed
  `DeferCause`, are reported on the next non-idle turn, and expose their later applied outcome;
  `ConnectionHandle.step` runs one explicit-input turn with no clock, UDP, or timer side
  effects. `SessionOptions.liveHook` optionally selects an owner-lane synchronous
  `LiveTurnHook := TurnContext → TurnBatch → IO (Except DriverError Unit)` mutually exclusive
  with the pure `hook` (setting both is refused with typed `invalidConfiguration` before any
  mutation); the pure `TurnHook`/`step` seam stays unchanged. A live hook runs once per
  non-idle turn with a call-scoped opaque `TurnContext` and a bounded `TurnBatch` carrying
  canonical deduplicated `wakes`, events including peer `streamOpened`, readable/credit/
  `MAX_STREAMS`/lifecycle hints, and a round-robin `readable` slice; `TurnConfig` bounds
  events, packets, actions, data bytes, write bytes, operations, and readable streams per
  turn (each clamped to at least 1), excess work queues with a wake, outbound datagrams emit
  once per turn in one coalesced pass bounded by `maxPacketsPerTurn`, readable streams rotate
  round-robin, and due ACKs and timers are processed before hook work. `TurnContext` exposes
  `connection : ConnectionSnapshot`, `streamIds`, `streamSnapshot?`, `streamHandle?`,
  `requestTurn`/`requestTurnAt`, `open`/`acceptStream`, typed exactly-once owned-copy
  `takeData` (`.data bytes fin`/`.fin`/`.reset`/`.stopped`/`.closed`/`.empty`; terminal
  precedence local close `.closed .handleClosed` > unread complete-response data+FIN >
  connection close/idle `.closed` > peer reset `.reset`; partial unread data without FIN is
  discarded on reset or close; `.stopped` is retained for compatibility only and never
  produced for peer STOP_SENDING; `maxBytes=0` returns `.empty` without consuming complete
  data), partial-accepting `write` with `finApplied` only on full acceptance, all-or-nothing owned
  `writeOwned` over `Array ByteArray` (no ingress copy, caller retains chunks on
  deferral/refusal, empty chunks skipped), and `flush`/`finish`/`reset`/`stopSending`/
  `closeApplication`/`closeTransport`; returning `.error` stops further hook work, applies no
  further stream actions, clears pending emission, and tears the session down with that typed
  error through waiters, shutdown, and `TurnObservation` (`liveHookInvocations`,
  `hookFailures`, `lastHookError`, `coalescedEmissions`). On the client session owner lane,
  `StreamHandle`, `openStream`/`acceptStream`, and the single `StreamLocal`/`StreamHandle`
  registry bridge apply directly over owner-lane `OwnerLaneCell` state without an `Mpsc`
  command or `Task.Join` when resolving immediately; parked waits register inline, a reentrant
  direct call during a live hook refuses `turnReentrant`, direct operations outside a hook
  schedule a follow-up `.appWake` turn on live-hook sessions, cross-lane callers keep the
  mailbox path, and non-live sessions emit queued datagrams inline with follow-up only on
  overflow while keeping the pre-peer-transport-parameter queued open refusal path. The driver
  server loop keeps its queue/mutex path and hybrid owner-lane cancellation-arm receive
  parking.
  `ConnectionHandle.requestTurn`/`requestTurnAt` require the owner lane (refusing `wrongLane`
  elsewhere; server handles refuse `invalidConfiguration`), wake a parked actor, and merge the
  earliest application deadline with engine timers. On client handles, `openStream`,
  `acceptStream`, `step`, and stream
  `read`/`write`/`flush`/`finish`/`reset`/`stopSending` require the owner lane and return
  typed `DriverError.wrongLane` from another lane or absent identity; `close`,
  `closeApplication`, `shutdown`, `waitEstablished`, and `waitClosed` from unpinned or
  other-lane tasks are owner-routed through the control ring and reply; `observation` and
  `turnObservation` read the owner-lane-published synchronous snapshots from any task without
  a control-queue round trip. `ConnectionHandle` is a shareable opaque handle with idempotent
  per-handle close state; endpoint close, native TLS free, pending-waiter failure, and wake
  retirement are each guarded to run once (no live-lease count); sequential, repeated, and
  concurrent `shutdown` callers share one owner-lane teardown, wait for it to complete before
  settling, and receive its outcome, preserving the typed failure when the loop or teardown
  fails (including a loop failure through a crypto refusal); stream handles observe
  `handleClosed`/`connectionClosed` after local or connection close. Stream lifecycle
  operations distinguish `finish` (FIN), `reset(code)`, `stopSending(code)`, local release
  `close` (idempotent, no wire frame), deterministic repeated-read-after-FIN EOF, and typed
  causes: an idle-timeout connection close yields `.idleTimeout` on stream operations and
  parked waiters while other closes yield `.engine .connectionClosed`. Peer STOP_SENDING is
  send-side only: `write`/`flush`/`finish`/`reset` refuse typed `.streamStopped`, a parked
  `read`/`read?` stays parked until data, FIN, reset, or close (no `.stopped` read result, and
  `ReadResult.stopped` is retained for compatibility only), snapshots record the peer code in
  `stopSendingReceived` with `peerClosed` excluding STOP_SENDING and no readable wake from
  STOP_SENDING alone, and local `stopSending` is an independent receive-side request allowed
  on receive-capable streams including after peer STOP_SENDING (refused `.engine (.stream
  .invalidTransition)` only on a send-only local unidirectional stream) recording its code in
  `stopSendingSent`. Unread complete received responses are mirrored per stream and delivered
  before a following connection close, idle timeout, or peer reset terminal across `takeData`,
  `StreamHandle.read`/`read?`, parked reads, directional read views, and server-accepted
  handles; a complete `STREAM(data, FIN)` response coalesced with `RESET_STREAM` in the same
  received datagram/transition is preserved via a receive pre-scan into the per-stream mirror
  and delivered as data+FIN before the reset terminal, while partial unread data without FIN
  is discarded. `takeData`
  terminals are delivered exactly once while `StreamHandle.read` errors are sticky, and local
  handle `close`/shutdown takes precedence over every terminal and discards the mirrored buffer.
  Each stream's local
  send buffer is bounded by `maxSendBufferBytes` (default 16384): writes park on backpressure
  until a flush acceptance, reset, release, or close wakes them, and a single write larger
  than the bound is refused `.sendBufferLimitExceeded` without mutating the buffer. The
  ByteArray hot path stores local send chunks as owned `ChunkSlice {bytes, offset, length}`
  slices with offset/length prefix consumption and receive mirrors as owned `ByteArray`
  slices; `StreamHandle.writeBytes` copies the borrowed input once into an owned chunk,
  `StreamHandle.writeOwned` appends owned `Array ByteArray` chunks all-or-nothing (empty
  chunks skipped, over-bound `.sendBufferLimitExceeded` without mutation, no ingress copy,
  accepted byte count returned, buffered until `flush`/`finish`), `StreamHandle.readBytes`/
  `readBytes?` return `ReadBytesResult`, legacy `write`/`read`/`read?` convert only at the
  compatibility edge, and the directional views use `readBytes`/`readBytes?`/`writeBytes`.
  `Quic.Bytes` conversion stays at the engine boundary; the pure core list functions and
  proofs and the deterministic `step` seam are unchanged. Outgoing datagrams reuse a
  driver-owned owner-lane buffer pool keyed by exact datagram length, filled in place at the
  engine-action boundary and released only after the awaited owner-lane `PinnedClient.sendTo`;
  `ConnectionObservation.sendBufferReuses` counts driver buffer reuses. Additive
  `ConnectionObservation.cancelArmRegistrations` counts per-operation cancellation arms
  registered on parked pending entries (one for a stop observer and one for an absolute
  deadline arm; re-arming and withdrawal do not increment it and immediate operations leave
  it unchanged). LeanIn v0.29's
  `sendTo` takes a whole `ByteArray` and copies the payload synchronously into its native
  shim with no native reusable/pinned output buffer or offset API, so this is driver-owned
  scratch reuse only with no zero-copy claim, and deterministic `step`/dry turns send nothing
  and acquire no output buffer.
  `openStream` parks after peer transport parameters are known when peer `MAX_STREAMS` credit
  is exhausted in one bounded mixed-kind FIFO (`maxPendingOpens`, default 16; a full queue
  refuses `.admissionFull`), while before peer transport parameters are known it keeps the
  immediate `.engine (.stream .streamLimitExceeded)` refusal; `ConnectionObservation` exposes
  `peerStreamCreditBidi`/`peerStreamCreditUni` (`none` before peer transport parameters,
  `some remaining` after) and `pendingStreamOpens`. `read?` and `openStream?` take
  `(hooks, clock, stop, deadline)`, return `.cancelled` or `.deadline` on a winning stop or
  expired deadline, and withdraw a pending wait without consuming bytes or credit while
  leaving the handle and connection usable. The directional views are `Task.EAsync`
  machine-op awaitable (and monadic) values working with LeanIn `BufReader`/`BufferedWriter`;
  wrong-direction operations refuse `.wrongDirection`, read-view `recv?` maps a winning stop
  to `none` and a deadline to `.deadline`, and write-view `finish?` (LeanIn #284) maps to
  `StreamHandle.finish` (write-half FIN after accepted writes, idempotent after success,
  leaving the read side and handle open) while its `close` is local release with no wire frame;
  `BufferedWriter.finish` drains buffered bytes, flushes, and finishes the write half, and
  `BufferedWriter.close` performs full local release. The read view offers no `finish?` and
  reports `.unsupported`. Peer `MAX_STREAMS`
  credit-growth release after parking and the withdrawn parked-open kind's index observation
  are not scenario-covered. It drives the pure engine
  through a scripted trace of real `QuicTls.adapter` operations, real `QuicCrypto.primitives`,
  and one owner-pinned LeanIn UDP endpoint per client or server with explicit
  `LeanIn.Runtime.Clock` timers; behavior contracts `DRV1`–`DRV10` pin the real loopback
  handshake, a client Retry handshake over a Retry-issuing peer, idle timeout, connection
  close, concurrent bidirectional/unidirectional streams with bounded reads and FIN, flow
  control and backpressure, reset/stop-sending lifecycle, server refusal isolation,
  configuration and credential refusals (including mismatched ALPN and a peer-rejected
  handshake), and closing the server with pending accept and close waiters; the register
  `tests/driver-contract.md` names the groups `contract/drv-hs1` (1 case),
  `contract/drv-idle1` (1), `contract/drv-close1` (2), `contract/drv-streams1` (2),
  `contract/drv-flow1` (2), `contract/drv-reset1` (9), `contract/drv-isolate1` (1),
  `contract/drv-refuse1` (3), `contract/drv-srvclose1` (1), `contract/drv-retry1` (1),
  `contract/drv-turn1` (15 cases, `TURN1`–`TURN7`), `contract/drv-session1` (5 cases,
  `SESS1`–`SESS5`), `contract/drv-owner1` (3 cases, `OWN1`–`OWN3`),
  `contract/drv-ownbase1` (5 cases, `LANE1`/`IDEM1`/`WAIT1`/`CONC2`/`CONC1`), and the eight
  stream groups (164 cases, `ST1`–`ST17`): `contract/drv-st-cause1` (2 cases, `ST1`),
  `contract/drv-st-cancel1` (3 cases, `ST2`/`ST3`/`ST7`), `contract/drv-st-admission1` (4
  cases, `ST4`–`ST6`), `contract/drv-st-backpressure1` (2 cases, `ST8`),
  `contract/drv-st-views1` (5 cases, `ST9`–`ST13`), `contract/drv-st-admission2` (2 cases,
  `ST14`–`ST15`), `contract/drv-st-errors1` (145 cases, `ST16`), and
  `contract/drv-st-machine1` (1 case, `ST17`); and the four live groups (41 cases) are
  `contract/drv-live-api1` (23 cases, `LAPI1`–`LAPI3`), `contract/drv-live-turn1` (7 cases,
  `LIVET1`–`LIVET7`), `contract/drv-live-ops1` (6 cases, `LIVOP1`–`LIVOP6`), and
  `contract/drv-lane1` (5 cases, `LDIR1`–`LDIR5`); the three ByteArray groups (12 cases) are
  `contract/drv-byte1` (4 cases, `BYTE1`–`BYTE4`), `contract/drv-byte2` (5 cases,
  `BYTE5`–`BYTE9`), and `contract/drv-byte3` (3 cases, `BYTE10`–`BYTE12`), pinning owned
  `writeOwned`/`writeBytes`, bounded `readBytes`/`readBytes?`, directional-view and
  legacy-list parity, reusable output buffers with `sendBufferReuses`, and send-free
  deterministic `step`. The root `Quic`
  library and root `lakefile.lean` remain FFI-free and unchanged and never require the
  package or its runtime imports. The package's contract checks are
  `bash packages/quic-driver/tests/contract-package.sh` (PKG1: pinned manifest, tracked
  offline dependency fixture bundles, fresh offline package build and check running `lake build`
  and never `lake update`, which would regenerate the cross-package `leanin-core` path) and
  `bash packages/quic-driver/tests/contract-root-ffi-free.sh` (FFI1: required root paths and
  approved-path drift checks, root paths free of FFI imports or `@[extern]`, with root `lake
  build` and `quic-check` green).
- `packages/quic-interop` is a separate Lake package that requires the root `quic` package and
  `packages/quic-driver` by path (`../..`, `../quic-driver`), inherits the driver's pinned
  `sc-crypto-ffi` v0.2.0, LeanIn v0.34.1, and `sc-tls-lean` v0.9.0 manifest pins, and carries
  no separate `PKG1`/`FFI1` scripts or offline dependency fixture bundles: build and check it
  with
  `nix develop "path:$PWD" -c bash -c 'bash packages/quic-interop/interop.sh'`
  (the script builds `quic-interop-server` with `lake build quic-interop-server`; the executable
  links OpenSSL and libuv with `-lssl -lcrypto -luv`). The executable drives the delivered
  `QuicDriver.Server.start` over loopback `127.0.0.1:0` with ALPN `h3`,
  `QuicCrypto.primitives`, real `QuicTls.adapter`, live `LeanIn.Runtime.Clock.live`, and
  environment-configured CA, server certificate/key, and client payload/reply; it accepts one
  connection and stream, reads the exact expected client payload, writes the exact reply and
  finishes the stream, closes the connection cleanly, and reports structured evidence from the
  live driver observation. `interop.sh` generates temporary EC P-256 CA, `localhost` server
  leaf, and clientAuth leaf credentials and per-run payloads under `mktemp -d`, drives the
  server with OpenSSL 3.5.8
  `openssl s_client -quic -connect 127.0.0.1:<port> -alpn h3 -ciphersuites
  TLS_AES_128_GCM_SHA256:TLS_CHACHA20_POLY1305_SHA256 -CAfile <ca> -servername localhost
  -verify_hostname localhost -verify_return_error -cert <client> -key <client> -brief -ign_eof`,
  verifies the live server `established` observation, exact bidirectional payload bytes, and
  client handshake lines (`CONNECTION ESTABLISHED`, `Protocol version: QUICv1`, `Verification:
  OK`, `Verified peername: localhost`), and prints
  `interop: ok client->server=<n> bytes server->client=<n> bytes` only after all checks pass.
  Failures exit nonzero with stage-specific stderr diagnostics; SIGINT exits 130 with
  `interop: signal: interrupted by SIGINT`, SIGTERM exits 143 with `interop: signal:
  interrupted by SIGTERM`, and cleanup kills and waits for the server process and removes the
  temporary directory. Its behavior contract `tests/interop-contract.md` pins `IX1`–`IX6`
  (success and positive control, missing OpenSSL, untrusted CA, tampered reply, combined root
  purity/coexistence and gate legs, and SIGTERM/143 and SIGINT/130 diagnostics with live
  server-process cleanup), run with
  `nix develop "path:$PWD" -c bash -c 'bash packages/quic-interop/tests/interop-contract.sh --scenario IXn'`
  for `IX1`..`IX6`. The package's `interop.sh` is the last conditional clause of the
  `ROADMAP.md` roadmap gate. The root `Quic` library and root `lakefile.lean` remain FFI-free
  and unchanged and never require the package or its runtime imports.
- `lake build` and `quic-check` are coding and check evidence only: neither performs an
  operational connection or exercises a socket; the pure engine's scripted peer exchanges are
  in-memory value checks, not a live peer or network. The package builds and
  `quic-crypto-check` are likewise vector and contract evidence. `quic-tls-check` and its
  loopback peer exchanges exercise a real TLS 1.3 handshake session against an independent
  OpenSSL C peer on `127.0.0.1` with temporary runtime-generated credentials, never a public
  network; the `QuicTls` library itself performs no socket or network IO. `quic-driver-check`
  exercises real client and server `QuicDriver` connections over loopback UDP (`127.0.0.1`)
  with real TLS 1.3 through `QuicTls.adapter` and `QuicCrypto.primitives`,
  runtime-generated temporary credentials, and an explicit runtime or harness clock, never a
  public network. `packages/quic-interop/interop.sh` exercises the delivered loopback
  `quic-interop-server` against OpenSSL's independent `openssl s_client -quic` client over
  loopback UDP on `127.0.0.1` with runtime-generated temporary EC P-256 mTLS credentials and
  the live clock, never a public network.
- Status: the pure, FFI-free core delivers the Q1 wire core (variable-length integers,
  packet-number encoding and reconstruction, long and short packet headers, frames, transport
  parameters), the Q2 packet-protection layer (caller-supplied crypto primitive interface,
  initial-secret and TLS-secret key schedule, nonce construction, AEAD seal/open, header
  protection, key update, and key-phase and usage limits for AES-128-GCM and
  ChaCha20-Poly1305; the core's AES-256-GCM and `TLS_AES_256_GCM_SHA384` wait for
  HKDF-SHA384), the Q3 stream/flow core (stream IDs, sending and receiving state machines,
  flow-control accounting, receive-side
  stream-data reassembly with final-size consistency across FIN and RESET_STREAM, STREAM frame
  consumption and production, and `MAX_STREAMS` credit), the pure RFC 9001 TLS binding: the
  fakeable `Quic.Handshake` seam over a raw TLS 1.3 session and the `Quic.Tls` mapping of TLS
  phases to QUIC encryption levels and CRYPTO streams, the `quic_transport_parameters` extension
  (0x39), alerts and binding errors to CRYPTO_ERROR close codes, the cipher-suite allowlist and
  key mapping, and the QUIC key-update rules, connection support from Q4: connection-ID issue
  and retirement with unique strictly increasing sequence numbers, active routing, active-only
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
  with per-level packet-number spaces and keys, packet assembly and parsing, client-side Retry
  handling (Retry Integrity Tag verification against the original destination CID, Retry
  connection-ID and token adoption, Initial key re-derivation, token-carrying Initial resend
  with the original destination CID preserved for transport-parameter validation, at most one
  Retry, and typed refusals for malformed, duplicate, or unexpected Retry), CRYPTO handshake
  exchange, transport-parameter and connection-ID handling, ACK/recovery/PTO/NewReno
  integration, stream multiplexing and flow control over the stream core, anti-amplification,
  close and idle timeout, scripted client/server exchanges against an independent scripted
  peer (including loss, reorder, duplication, and delay), and kernel-checked engine invariants,
  with 23 proof modules and 75 kernel-checked theorem declarations under `Quic/Proof/` and the
  runnable `quic-check` executable under `tests/` (249 groups, 8124 cases, including RFC 9001
  Appendix A vectors, scripted fake-handshake cases, and packet-protection, TLS-binding,
  connection-support, recovery, and connection-engine behavior contracts). The engine decides
  and returns actions (datagrams to send, timers to arm, stream events, and connection close);
  it never performs IO, reads a clock, or opens a socket. The delivered crypto FFI adapter
  (`packages/quic-crypto`, over pinned `sc-crypto-ffi` v0.2.0) supplies a concrete
  `Quic.CryptoPrimitives` plus raw HKDF, AEAD (AES-128-GCM, AES-256-GCM and ChaCha20-Poly1305),
  AES-ECB/ChaCha20 header-protection blocks and OS random bytes; AES-256-GCM is on the package
  raw surface only, while the core's `CryptoPrimitives` interface maps AES-128-GCM and
  ChaCha20-Poly1305. The LeanIn carrier (Q6, `packages/leanin-quic`) is delivered over LeanIn
  v0.34.1 (tag commit `8fd028ee28d00368e40c2fcfad1c31258f4ef099`): a client and server carrier
  on owner-pinned UDP endpoints with destination-CID demux,
  opaque connection and stream handles (`read`/`write`/`flush`/`close` plus
  `finish`/`reset`/`stopSending`), explicit clock timers, close, and typed errors, with
  injectable deterministic fake handshake and crypto seams and a loopback UDP check. The client
  carrier loop uses the LeanIn #283 owner-lane arms (`Runtime.selectOwner` over a submitted
  retained UDP receive, a submitted `Mpsc.awaitOwner` mailbox wake on the strict
  `Mpsc.attachOwner` route, and an absolute deadline arm) with one retained receive and no
  per-command stop-token cancellation, while the server carrier loop keeps its stop-token
  receive. The
  delivered TLS handshake adapter (`packages/quic-tls`, over pinned `sc-tls-lean` v0.9.0)
  exposes a concrete IO `QuicTls.Adapter`/`adapter` over `Tls.Handshake.Session` with pure
  `Config` and event/error mapping and `processNativeEvents` projection into `Quic.Tls`, no
  pure `Quic.Handshake` value, and independent OpenSSL peer exchanges with runtime-generated
  temporary credentials; the pure `Quic` library remains FFI-free. The delivered loopback
  connection driver (`packages/quic-driver`) composes the pure engine with
  `QuicCrypto.primitives`, real `QuicTls.adapter` TLS 1.3 sessions, and the LeanIn UDP carrier
  over owner-pinned loopback endpoints with explicit clock timers, exposing typed driver
  errors and configuration, client and server entry points, and opaque connection, server,
  and stream handles for bidirectional and unidirectional streams, bounded reads, buffered
  write/flush/finish, reset/stop-sending, flow control, idle timeout, connection close, and a
  client Retry handshake over a Retry-issuing peer. The client connection runs a serialized
  owner-lane session actor in `QuicDriver.Session`
  with one retained UDP receive over #283 owner-lane arms (submitted UDP receive, submitted
  mailbox wake, and absolute deadline arm) and `LaneHandoff.Mpsc`/`MpscControl.turn` bounded
  control-priority turns, strict `Mpsc.attachOwner` owner wake without a `resumeShared`
  fallback, a synchronous pure turn hook
  with bounded event/packet/action caps, same-turn action application, next-turn deferred
  outcomes, and a deterministic explicit-input step seam, plus an owner-lane synchronous
  `LiveTurnHook` over live engine/stream state with a call-scoped `TurnContext`
  (`ConnectionSnapshot`, expanded `StreamSnapshot`, `requestTurn`/`requestTurnAt`, owned-copy
  `takeData`, partial `write`, all-or-nothing `writeOwned`, lifecycle operations), bounded
  `TurnBatch` wakes/events/readable fairness, one coalesced emission per turn, fatal hook
  error teardown, and a same-owner-lane direct `StreamHandle` path over `OwnerLaneCell` state
  retaining the cross-lane mailbox path and server queue path; owner-lane affinity and typed
  `DriverError.wrongLane` refusals cover client data operations, while `close`,
  `closeApplication`, `shutdown`, `waitEstablished`, and `waitClosed` are owner-routed from
  any task and `observation`/`turnObservation` read owner-lane-published snapshots directly.
  Shared `ConnectionHandle` close state is idempotent per handle with once-guarded endpoint
  close, TLS free, pending-waiter failure, and wake retirement (no live-lease count), and
  sequential, repeated, or concurrent `shutdown` callers share one teardown, wait for it to
  complete before settling, and receive its outcome, including a preserved typed loop or
  teardown failure. The ByteArray hot path carries owned `ByteArray` chunks as ordered
  `ChunkSlice` entries in send buffers and receive mirrors, adds `StreamHandle.writeBytes`/
  `writeOwned`/`readBytes`/`readBytes?` and `ReadBytesResult`, keeps legacy list APIs at the
  compatibility edge, converts to `Quic.Bytes` only at the engine boundary, keeps pure core
  list functions/proofs and deterministic `step` unchanged, and reuses a driver-owned
  owner-lane output buffer pool with additive `ConnectionObservation.sendBufferReuses` while
  LeanIn v0.29 `sendTo` still copies each datagram synchronously into its native shim.
  `quic-driver-check` runs 31 real loopback behavior contract groups (279
  cases) with runtime-generated temporary credentials: the fourteen existing groups (51
  cases) are the ten `DRV1`–`DRV10` groups (23 cases, including a client Retry handshake over
  a Retry-issuing peer), `contract/drv-turn1` (15 cases, `TURN1`–`TURN7`),
  `contract/drv-session1` (5 cases, `SESS1`–`SESS5`), `contract/drv-owner1` (3 cases,
  `OWN1`–`OWN3`), and `contract/drv-ownbase1` (5 cases,
  `LANE1`/`IDEM1`/`WAIT1`/`CONC2`/`CONC1`), the eight stream groups (164 cases,
  `ST1`–`ST17`) cover stream lifecycle and typed causes, cancelable/deadline reads and opens
  (including the six-case `contract/drv-st-cancel2` group CT1–CT6 for stop/deadline/data
  ordering, repeated/late calls, immediate-data fast path via `cancelArmRegistrations`, and
  close while parked),
  parked `MAX_STREAMS` admission and peer-credit observation, bounded send-buffer
  backpressure, directional `ConnectedStream` views with `BufReader`/`BufferedWriter`,
  error-surface breadth, and a compiled pinned-body machine check, and the four live groups
  (41 cases) are `contract/drv-live-api1` (23 cases, `LAPI1`–`LAPI3`),
  `contract/drv-live-turn1` (7 cases, `LIVET1`–`LIVET7`), `contract/drv-live-ops1` (6 cases,
  `LIVOP1`–`LIVOP6`), `contract/drv-lane1` (5 cases, `LDIR1`–`LDIR5`), and the terminal group
  `contract/drv-term1` (5 cases, `TERM1`–`TERM5`) pinning directional peer STOP_SENDING and
  local `stopSending`, separate snapshot codes and `peerClosed`, no `.stopped` terminal,
  complete-response data+FIN precedence over close/idle/reset including same-transition
  coalesced complete `STREAM(data, FIN)` before `RESET_STREAM`, discarded partial data, local
  close precedence, directional read-view delivery, and `takeData` `maxBytes=0` non-consumption;
  and the three ByteArray groups (12 cases) are `contract/drv-byte1` (4 cases,
  `BYTE1`–`BYTE4`), `contract/drv-byte2` (5 cases, `BYTE5`–`BYTE9`), and
  `contract/drv-byte3` (3 cases, `BYTE10`–`BYTE12`). The
  package carries PKG1 and FFI1 boundary checks, and its non-default `quic-driver-bench`
  executable adds leg 6 multi-connection owner-lane measurement plus the bench-side FAIR1
  fairness contract; the client session actor loop yields one owner-lane scheduling slice
  between busy turns when pending work remains, and the recorded N=1/16/64 results are in
  `packages/quic-driver/bench/REPORT.md`. The delivered independent OpenSSL QUIC peer interop package
  (`packages/quic-interop`) composes the delivered `QuicDriver.Server.start` with real
  `QuicCrypto.primitives`, real `QuicTls.adapter`, and the live LeanIn clock on loopback with
  ALPN `h3`, and its `interop.sh` check drives that server against OpenSSL 3.5.8's independent
  `openssl s_client -quic` over loopback with runtime-generated temporary EC P-256 mTLS
  credentials, per-run payloads, live server observation evidence, exact bidirectional byte
  comparison, stage-specific failure and signal diagnostics, and server/temporary-directory
  cleanup; its `IX1`–`IX6` behavior contract pins the success, positive control, failure, root
  coexistence, gate, and interruption paths. HTTP/3 (in `sc-http-lean`) remains planned;
  server-side Retry generation, pure-core AES-256-GCM and `TLS_AES_256_GCM_SHA384`, 0-RTT,
  connection migration and path validation, and pure-core socket behavior remain deferred. The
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
- The pure core imports no `ScCrypto`, `LeanIn`, or `Std.Async`, uses no `@[extern]`, reads no
  clock, and opens no socket. Time, datagrams, and timers reach the core as explicit inputs; the
  carrier and the loopback driver perform the effects, the FFI primitives live in
  `packages/quic-crypto`, and the TLS handshake adapter lives in `packages/quic-tls`.

## Structure

- `Quic` is the root module; `Quic/` holds the pure protocol core.
- `packages/` holds separate runtime packages: `packages/quic-crypto` is the delivered crypto FFI
  adapter exposing `QuicCrypto`; `packages/quic-tls` is the delivered TLS handshake adapter
  exposing `QuicTls`; `packages/leanin-quic/` is the delivered LeanIn carrier package
  exposing `LeaninQuic` (LeanIn v0.34.1 pinned): a client and server carrier over
  `Udp.PinnedClient` on one owner lane, destination-CID demux, opaque connection and stream
  handles, explicit clock timers, close, and typed errors, with deterministic fake handshake
  and crypto seams and a loopback check under its `tests/`; the client carrier loop uses #283
  owner-lane arms over a retained UDP receive, submitted mailbox wake, and absolute deadline
  arm, while the server loop keeps its stop-token receive; `packages/quic-driver/` is the
  driver package exposing `QuicDriver` over the pure engine, `QuicCrypto`, `QuicTls`, and the
  LeanIn UDP carrier, with an owner-lane client session, pure and live turn hooks,
  deterministic step seam, owner-lane direct `StreamHandle` path, owner-lane affinity and
  shared-handle close rules, stream lifecycle and typed causes,
  bounded send-buffer backpressure, parked `MAX_STREAMS` admission with peer-credit
  observation, cancelable/deadline reads and opens, directional `ConnectedStream` views for
  LeanIn `BufReader`/`BufferedWriter` and compiled pinned-body machines, with write-view
  `finish?` mapped to `StreamHandle.finish` and local-release `close` without a wire frame,
  opaque connection, server, and stream handles, typed errors, real TLS 1.3 loopback behavior
  checks, and
  offline fixture
  bundles under its `tests/`;
  `packages/quic-interop/` is the delivered independent OpenSSL QUIC peer interop package
  with a `quic-interop-server` executable over `QuicDriver.Server.start` and an executable
  `interop.sh` check against `openssl s_client -quic` over loopback, with its `IX1`–`IX6`
  behavior contract and OpenSSL wrapper fixture under `tests/`.
- `tests/` holds the `quic-check` executable, vector checks, and contract checks, including
  scripted peer exchanges over the pure engine; loopback peer fixtures live in the carrier
  package's own `tests/`, in `packages/quic-tls/tests/`, in the driver package's `tests/`,
  and in the interop package's `tests/`.
- `ROADMAP.md` records the exploration, decisions, upstream requirements, and sequencing.

## Commits

- The repository's configured identity is used unchanged. No agent, role, or model appears in a
  commit message, trailer, branch, or pull request.
