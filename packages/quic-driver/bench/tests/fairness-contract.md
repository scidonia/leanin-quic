# quic-driver fairness behavior register

Public owner-lane fairness behavior of co-located `Client.startWithOptions` sessions under
`SessionOptions.liveHook` and tight `TurnConfig` bounds, over real loopback UDP/TLS with the
bench harness's runtime-generated credentials.

### FAIR1

- **Actor**: package consumer driving two client connections A and B on one LeanIn owner lane
  through public `QuicDriver.Client.startWithOptions` with `SessionOptions.liveHook` and
  `SessionOptions.turnConfig`, and two live turn hooks, with a loopback `ServerHandle` peer on
  a distinct worker lane.
- **Boundary**: public `QuicDriver.Client.startWithOptions`,
  `SessionOptions.liveHook`/`SessionOptions.turnConfig`/`LiveTurnHook`/`TurnContext`,
  `ConnectionHandle`/`StreamHandle` operations (`openStream`, `write`, `writeOwned`, `flush`,
  `finish`, `requestTurn`, `shutdown`, `waitEstablished`, `observation`, `turnObservation`,
  `ownerLane`), `Server.start`, `ServerHandle.localAddr`, `ServerHandle.acceptConnection`,
  `ServerHandle.close`, and `ownerLane` identity comparisons, over real loopback UDP endpoints
  and real TLS 1.3 through `QuicCrypto.primitives`. No private driver state, production
  instrumentation, or test-only seam is used.
- **Observable outcome**: two established client connections A and B share one owner lane
  (worker 0), the server endpoint and its connections run on a distinct lane (worker 1), and
  the orchestrator runs on a third lane (worker 2). Each connection has two paired
  client-initiated bidirectional streams; the server emits four 1024-byte connection/piece
  payload pieces on the inbound stream and finishes it, and each live hook forwards pieces to
  its outbound stream under `maxWriteBytesPerTurn = 512` and `maxOpsPerTurn = 3` so sustained
  pending work spans multiple turns. Both connections have server-emitted unforwarded pieces
  queued before the observed turn window opens. Across the ordered live-hook turn log, with
  each turn binding its connection identity to the progress snapshot of both connections, the
  maximum consecutive same-connection turns while the other connection still has queued
  unforwarded work is `<= 1`, at least one turn is observed with both
  connections queued, every connection forwards its four pieces in FIFO order `0,1,2,3` with
  exact expected payload bytes and FIN, the server validates the exact forwarded payload
  sequence and FIN on every outbound stream, both client observations end established with no
  close info and no hook failures, client shutdown, server connection shutdown, and server
  close resolve `.ok ()`, and no harness clock timers remain pending after teardown.
- **Focused command**:
  ```bash
  flock /tmp/maren-heavy-build.lock nix develop "path:$PWD" -c bash -c \
    'cd packages/quic-driver && lake build quic-driver-bench && bash bench/run.sh --fairness-contract=FAIR1'
  ```
