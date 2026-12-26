# quic-driver behavior register

Public behavior of the `quic-driver` loopback connection driver over real LeanIn UDP
endpoints, real TLS 1.3, and `QuicCrypto.primitives`, the package build and offline
provisioning boundary, and the FFI-free root `Quic` package with the driver present.

### DRV1

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-hs1` under
  `tests/driver-check.sh` with the runtime-generated credential file paths exported in
  `QUIC_DRIVER_CA`, `QUIC_DRIVER_SERVER_CERT`, `QUIC_DRIVER_SERVER_KEY`,
  `QUIC_DRIVER_CLIENT_CERT`, and `QUIC_DRIVER_CLIENT_KEY`.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.localAddr`, `ServerHandle.acceptConnection`, `ServerHandle.close`,
  `ConnectionHandle.localAddr`, `ConnectionHandle.observation`,
  `ConnectionHandle.waitEstablished`, and `ConnectionHandle.shutdown`, over real loopback
  UDP endpoints and real TLS 1.3 through `QuicTls.adapter` and `QuicCrypto.primitives`.
- **Observable outcome**: `Client.start` and `Server.start` succeed on loopback with a server
  `localAddr` and client `localAddr` that are IPv4 loopback (`127.0.0.1`) with nonzero ports,
  and the client's configured `remoteAddr` equals the server's bound address.
  `ServerHandle.acceptConnection` yields a server connection handle, and
  `ConnectionHandle.waitEstablished` resolves `.ok ()` on both client and server. Both
  observation snapshots report `status == .established`, `handshakeComplete == true`,
  `closeInfo == none`, `datagramsSent > 0`, `datagramsReceived > 0`, `bytesSent > 0`, and
  `bytesReceived > 0`, with both directional counters positive on each side.
  `ConnectionHandle.shutdown`, the server connection handle's `shutdown`, and
  `ServerHandle.close` resolve `.ok ()`, and no harness timers remain. A missing or empty
  credential environment path or a missing credential file fails the check.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-hs1'
  ```

### DRV2

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-idle1` under
  `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.acceptConnection`, `ConnectionHandle.waitEstablished`,
  `ConnectionHandle.waitClosed`, `ConnectionHandle.observation`,
  `ConnectionHandle.shutdown`, and `ServerHandle.close`, with local transport parameters
  carrying a nonzero `max_idle_timeout` (`Quic.TransportParameters.maxIdleTimeout`) and an
  explicit `LeanIn.Runtime.HarnessClock`.
- **Observable outcome**: a real client/server connection over loopback UDP and TLS 1.3 is
  established with a nonzero negotiated idle timeout (2000 ms). Handshake and probe traffic
  drain to a settled confirmed established state on both endpoints, and a harness timer is
  armed (`HarnessClock.pending > 0`). Advancing the harness clock to the negotiated idle
  deadline fires the idle timeout: both `waitClosed` waiters resolve `.ok ()`, both
  observations report `status == .closed` and `closeInfo == some { errorCode := 0,
  frameType := none, reason := [], source := .idleTimeout }`, and the pending harness timers
  are retired after close and shutdown; client shutdown, server connection shutdown, and
  `ServerHandle.close` resolve `.ok ()`. No wall-clock sleep or elapsed-time assertion
  appears.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-idle1'
  ```

### DRV3

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-close1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.acceptConnection`, `ConnectionHandle.waitEstablished`,
  `ConnectionHandle.close`, `ConnectionHandle.closeApplication`,
  `ConnectionHandle.waitClosed`, `ConnectionHandle.observation`,
  `ConnectionHandle.shutdown`, and `ServerHandle.close`.
- **Observable outcome**: a real client/server connection over loopback UDP and TLS 1.3 is
  established. An application close with code `0x42` and reason bytes `appbye`
  (`closeApplication`) resolves `.ok ()`; the closing endpoint records local close info
  `{ errorCode := 0x42, frameType := none, reason := appbye, source := .local }` and enters
  `.closing`; `waitClosed` resolves `.ok ()` after the closing drain deadline fires on the
  harness clock and the endpoint reaches `.closed` while keeping the local close info. The
  peer's `waitClosed` resolves `.ok ()` on the close frame, its observation reaches
  `status == .closed` with close info `{ errorCode := 0x42, frameType := none,
  reason := appbye, source := .peer }`. A separate connection exercises the transport close
  path (`ConnectionHandle.close`) with code `7` and reason `bye`: local close info
  `{ errorCode := 7, frameType := none, reason := bye, source := .local }`, peer close info
  `{ errorCode := 7, frameType := some 0, reason := bye, source := .peer }`, drain
  completion, and `waitClosed` resolution on both sides. All shutdown and server close
  handles resolve `.ok ()`, and no harness timers remain after teardown.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-close1'
  ```

### DRV4

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-streams1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.acceptConnection`, `ConnectionHandle.openStream`,
  `ConnectionHandle.acceptStream`, `ConnectionHandle.observation`,
  `ConnectionHandle.waitEstablished`, `ConnectionHandle.closeApplication`,
  `ConnectionHandle.shutdown`, `ServerHandle.close`, `StreamHandle.streamId`,
  `StreamHandle.kind`, `StreamHandle.closed`, `StreamHandle.write`, `StreamHandle.flush`,
  `StreamHandle.finish`, `StreamHandle.read`, and `StreamHandle.close`, over real loopback
  UDP endpoints and real TLS 1.3 through `QuicTls.adapter` and `QuicCrypto.primitives`.
- **Observable outcome**: `contract/drv-streams1` contains two cases.

  *Concurrent streams*: a client opens a bidirectional and a unidirectional stream and the
  server opens a bidirectional and a unidirectional stream; each handle's `kind` equals the
  requested `.bidi`/`.uni` and its `streamId.value % 4` equals the class bits for the
  initiator and direction (client bidi 0, server bidi 1, client uni 2, server uni 3), with
  `Quic.StreamId.initiator`/`kind` agreeing and all four identifiers distinct. A buffered
  `write` leaves the opener's observation unchanged (`datagramsSent`, `bytesSent`, status
  `.established`) across command turns; `flush` and `finish` deliver the payload, peer
  `acceptStream` returns the matching `streamId` and expected `kind`, and bounded reads on
  both bidirectional streams (interleaved) and both unidirectional streams yield `.data`
  chunks of length at most the bound whose concatenation equals the exact sent payload with a
  single FIN on the last chunk, followed by `.data [] false` on the next read. A second and
  third client bidi open have increasing stream indices; local `close` on the second handle
  resolves `.ok ()`, makes `closed == true`, refuses later `write`, `flush`, `finish`, and
  `read` with `.error .handleClosed`, is idempotent on a second `close`, sends no additional
  datagram or bytes, leaves the connection established, and leaves both the sibling stream
  usable and the peer able to read the closed stream's previously flushed payload and FIN.
  Teardown resolves `.ok ()` and no harness timers remain.

  *Connection-close propagation*: after a real payload is flushed and read by the peer
  without FIN, a parked server `read` and the client stream handles follow a client
  `closeApplication` with exact peer close observation on the server (`status == .closed`,
  close info `{ errorCode, frameType := none, reason, source := .peer }`); the parked read
  resolves `.error (.engine .connectionClosed)`, both endpoints' stream handles report
  `closed == true` and refuse `write`/`flush`/`finish`/`read` with
  `.error (.engine .connectionClosed)`, and after the client closing drain deadline fires on
  the harness clock both `waitClosed` waiters resolve `.ok ()`, shutdown and server close
  resolve `.ok ()`, and no harness timers remain.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-streams1'
  ```

### DRV5

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-flow1` under
  `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `QuicDriver.Client.start` and `QuicDriver.Server.start` with server
  transport parameters carrying small client-initiated send limits
  (`initialMaxData`, `initialMaxStreamDataBidiRemote`, `initialMaxStreamsBidi >= 4`,
  idle 2000 ms), `ServerHandle.acceptConnection`, `ConnectionHandle.openStream`,
  `ConnectionHandle.acceptStream`, `ConnectionHandle.observation`,
  `ConnectionHandle.waitEstablished`, `ConnectionHandle.shutdown`, `ServerHandle.close`,
  and `StreamHandle.streamId`, `StreamHandle.kind`, `StreamHandle.write`,
  `StreamHandle.flush`, `StreamHandle.finish`, `StreamHandle.read`, over real loopback UDP
  endpoints and real TLS 1.3 through `QuicTls.adapter` and `QuicCrypto.primitives`.
- **Observable outcome**: `contract/drv-flow1` contains two cases whose configured limits
  are named constants bound into both the server configuration and the refusal assertions.

  *Per-stream limit*: the server is configured with
  `initialMaxStreamDataBidiRemote == 8` and `initialMaxData == 24`. A client bidi stream's
  opened `kind` and client-bidi class bits hold; `write`/`flush` of exactly the 8-byte
  prefix resolves `.ok ()` and the server accepts the matching stream. A further 1-byte
  `write` followed by `flush` returns exactly `.error (.engine (.stream .flowControlExceeded))`,
  sends no new datagram or bytes and leaves the connection established, with the attempted
  length exceeding the configured per-stream limit while remaining within the configured
  connection credit. The server then reads the exact accepted prefix bytes in bounded chunks;
  a deterministic bounded command-turn barrier waits until the sender's observation shows at
  least one newly received datagram and settles across consecutive turns, then a retried
  `flush` without rewriting resolves `.ok ()` and `finish` sends FIN; the server's bounded
  reads reconstruct the exact full 9-byte payload once in order with a single FIN on the
  last chunk and `.data [] false` afterwards. Teardown resolves `.ok ()` and no harness
  timers remain.

  *Shared connection credit*: the server is configured with `initialMaxData == 12` and
  `initialMaxStreamDataBidiRemote == 16`. Two client bidi streams have distinct `streamId`s
  with increasing indices; flushing 8 bytes on S1 and 4 bytes on S2 both resolve `.ok ()`,
  totalling exactly the configured connection credit while S2's attempted 5 bytes remain
  below the configured per-stream limit. The server accepts both streams in first-STREAM
  order and matches them by `streamId`. A further 1-byte `write` on S2 followed by `flush`
  returns exactly `.error (.engine (.stream .flowControlExceeded))`, sends no new datagram
  or bytes and leaves the connection established, with total accepted bytes across both
  streams equal to the configured connection credit and the refused stream's attempted
  offset below the configured per-stream limit. The server reads S1's exact 8-byte payload
  in bounded chunks; the bounded command-turn barrier waits until the sender processes the
  credit update and settles, then retried `flush` on S2 without rewriting resolves `.ok ()`
  and both streams finish; the server reconstructs S2's exact 5-byte payload once in order
  with a single FIN on the last chunk and S1's FIN once, each followed by
  `.data [] false`. Teardown resolves `.ok ()` and no harness timers remain.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-flow1'
  ```

### DRV6

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-reset1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.acceptConnection`, `ServerHandle.close`, `ConnectionHandle.openStream`,
  `ConnectionHandle.acceptStream`, `ConnectionHandle.observation`,
  `ConnectionHandle.waitEstablished`, `ConnectionHandle.closeApplication`,
  `ConnectionHandle.waitClosed`, `ConnectionHandle.shutdown`, `StreamHandle.streamId`,
  `StreamHandle.kind`, `StreamHandle.closed`, `StreamHandle.write`, `StreamHandle.flush`,
  `StreamHandle.finish`, `StreamHandle.read`, `StreamHandle.reset`,
  `StreamHandle.stopSending`, `StreamHandle.close`, `ReadResult`, and `DriverError`
  (`streamReset`, `streamStopped`, `handleClosed`, `engine (.stream .invalidTransition)`,
  `engine (.codec .overflow)`, `engine .connectionClosed`), over real loopback UDP endpoints
  and real TLS 1.3 through `QuicTls.adapter` and `QuicCrypto.primitives`.
- **Observable outcome**: `contract/drv-reset1` contains nine cases, each on its own real
  loopback connection with named error codes bound into both the calls and the observed
  results and errors.

  *Accepted reset lifecycle*: a client bidi stream flushes `head` without FIN and the server
  reads the exact payload bytes without FIN (before-control); no FIN is delivered before the
  parked read. An unflushed client `tail` is buffered; with a server `read 8`
  parked, `reset` with the configured `resetCode` resolves
  `.ok ()`; the parked read and a subsequent read return exactly `.ok (.reset resetCode)`.
  Server `write`/`flush`/`finish`/`reset`/`stopSending` return exactly
  `.error (.streamReset resetCode)`, the handle's `closed` is false, and the connection stays
  `.established`. A client `flush` after the accepted reset resolves `.ok ()` as an
  empty-buffer no-op with `datagramsSent`/`bytesSent` unchanged across a command turn.
  Subsequent client sends refuse `.engine (.stream .invalidTransition)` for `flush`,
  `finish`, repeated `reset`, and a following `flush` (proving the buffer was retained across
  the refused repeated reset rather than emptied). A sibling bidi stream opened afterward
  exchanges exact data with FIN in both directions and the connection stays `.established`.

  *Symmetric server reset*: a server bidi stream flushes `srvhead`, the client accepts and
  reads it exactly (before-control), server `reset serverCode` resolves `.ok ()`, and the
  client's two reads return `.ok (.reset serverCode)` while its
  `write`/`flush`/`finish`/`reset`/`stopSending` return exactly
  `.error (.streamReset serverCode)`; `closed` is false and the connection stays
  `.established`.

  *Accepted stopSending lifecycle*: a client bidi stream flushes `hello`, the server accepts
  and reads it exactly (before-control); with a server `read 8` parked, client `stopSending`
  with the configured `stopCode` resolves `.ok ()`. Peer STOP_SENDING is send-side-only: the
  parked read stays parked (no `.stopped` terminal) across deterministic command turns.
  Server `write`/`flush`/`finish`/`reset` return exactly `.error (.streamStopped stopCode)`
  while local server `stopSending` succeeds `.ok ()`, with `closed` false. The server's engine
  reset reaches the client carrying the same code: client reads return `.ok (.reset
  stopCode)` and client `write`/`flush`/`finish`/`reset`/`stopSending` return exactly
  `.error (.streamReset stopCode)`.

  *Symmetric server stopSending*: on a server bidi stream the client reads the flushed
  payload exactly (before-control); with a client `read 8` parked, server `stopSending
  serverStopCode` resolves `.ok ()` and the parked read stays parked (no `.stopped` terminal).
  Client `write`/`flush`/`finish`/`reset` return exactly `.error (.streamStopped
  serverStopCode)` while local client `stopSending` succeeds `.ok ()`, and the server then
  observes `.reset serverStopCode` on its read and `.streamReset serverStopCode` refusals.

  *Unidirectional stopSending buffer control*: on a client-initiated unidirectional stream
  with `keep` buffered, `stopSending` returns exactly
  `.error (.engine (.stream .invalidTransition))`; `flush` then `finish` resolve `.ok ()`,
  and the server's accepted unidirectional stream reads the exact `keep` payload with a
  single FIN and `.data [] false` afterward.

  *Unrepresentable codes and buffer retention*: on bidi streams with buffered unflushed
  payloads, `reset (2^62)` and `stopSending (2^62)` each return exactly
  `.error (.engine (.codec .overflow))`; the following `flush` succeeds, the peer accepts
  and reads the exact retained payload, and on the reset stream a subsequent valid `reset
  resetCode` resolves `.ok ()`.

  *Handle registered after peer notification*: the client flushes a payload and resets with
  the configured `afterRegisterCode`; deterministic observation barriers wait until the
  server's `datagramsReceived` advances and stabilizes after the payload and again after the
  reset. The server then accepts the existing stream: its `closed` is false, its first and
  second reads return `.ok (.reset afterRegisterCode)`, and its
  `write`/`flush`/`finish`/`reset`/`stopSending` return exactly
  `.error (.streamReset afterRegisterCode)`.

  *Close precedence*: on a peer-reset stream, server `StreamHandle.close` resolves `.ok ()`,
  `closed` becomes true, `write`/`flush`/`finish`/`reset`/`stopSending` return exactly
  `.error .handleClosed`, and a second `close` resolves `.ok ()`. On a fresh peer-stopped
  stream, a server parked read stays parked across client `stopSending` (no `.stopped`
  terminal) while the server `write` refuses `.error (.streamStopped stopCode)`; client
  `closeApplication` sends the exact close info to the server, the parked read resolves
  `.error (.engine .connectionClosed)`, and the client drain deadline fires on the harness
  clock. The server `waitClosed` resolves `.ok ()` with `status == .closed` and exact peer
  close info, the server handle's `closed` becomes true,
  `write`/`flush`/`finish`/`reset`/`stopSending` and `read` return exactly
  `.error (.engine .connectionClosed)`, and teardown resolves `.ok ()` with no harness
  timers remaining.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-reset1'
  ```

### DRV7

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-isolate1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported in
  `QUIC_DRIVER_CA`, `QUIC_DRIVER_SERVER_CERT`, `QUIC_DRIVER_SERVER_KEY`,
  `QUIC_DRIVER_CLIENT_CERT`, and `QUIC_DRIVER_CLIENT_KEY`.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.localAddr`, `ServerHandle.acceptConnection`, `ServerHandle.close`,
  `ConnectionHandle.waitEstablished`, `ConnectionHandle.openStream`,
  `ConnectionHandle.acceptStream`, `ConnectionHandle.observation`,
  `ConnectionHandle.shutdown`, `StreamHandle.streamId`, `StreamHandle.kind`,
  `StreamHandle.write`, `StreamHandle.flush`, `StreamHandle.finish`, `StreamHandle.read`,
  `DriverError`, and `ReadResult`, over real loopback UDP endpoints and real TLS 1.3
  through `QuicTls.adapter` and `QuicCrypto.primitives` with runtime-generated
  credentials.
- **Observable outcome**: `contract/drv-isolate1` contains one case on a real server with
  server ALPN `[0x68, 0x33]` and the shared harness clock. A real client A with the
  matching ALPN establishes connection A and exchanges an exact bidirectional stream
  payload (`before`) with FIN once and a `.data [] false` read after FIN (before-control),
  with both endpoints observed `.established` and `closeInfo == none`. A second real client
  B is started with the same credentials and server address but a deliberately
  non-overlapping ALPN list `[0x68, 0x32]`; `Client.start` resolves `.ok` without awaiting
  B's handshake. A third real client C with the matching ALPN list is then started to the
  same server (`Client.start` resolves `.ok`), and `ServerHandle.acceptConnection` resolves
  `.ok` with a server connection handle for C rather than a driver error, so the refused
  mismatched-ALPN connection is isolated and the server listener remains available. On
  both C client and C server connection handles `waitEstablished` resolves `.ok ()`. Both
  A and C endpoints observe status `.established` with `closeInfo == none`, and A exchanges
  a second exact bidirectional stream payload (`after`) whose stream identifier has the
  next client bidi index after the `before` stream, with FIN once, a `.data [] false` read
  after FIN, and remains `.established` with `closeInfo == none`. Teardown shuts down the A,
  C, and B handles and closes the server, resolving `.ok ()` on every shutdown and on
  `ServerHandle.close`, and no harness timers remain. No wall-clock sleep or elapsed-time
  assertion appears.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-isolate1'
  ```

### DRV8

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-refuse1`
  under `tests/driver-check.sh` with the runtime-generated credential file paths exported in
  `QUIC_DRIVER_CA`, `QUIC_DRIVER_SERVER_CERT`, `QUIC_DRIVER_SERVER_KEY`,
  `QUIC_DRIVER_CLIENT_CERT`, and `QUIC_DRIVER_CLIENT_KEY`.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.localAddr`, `ServerHandle.acceptConnection`, `ServerHandle.close`,
  `ConnectionHandle.localAddr`, `ConnectionHandle.waitEstablished`,
  `ConnectionHandle.waitClosed`, `ConnectionHandle.observation`,
  `ConnectionHandle.shutdown`, and `DriverError` (`invalidConfiguration`, `engine`,
  `tls (.native (.refused .setup none))`, `engine .connectionClosed`,
  `engine .invalidConfiguration`,
  `engine (.transportParameter (.structurallyInvalid .invalidCidLength))`,
  `handleClosed`), over real loopback UDP and real TLS 1.3 through `QuicTls.adapter` and
  `QuicCrypto.primitives` with runtime-generated credentials.
- **Observable outcome**: `contract/drv-refuse1` contains three cases.

  *Configuration and credential refusals*: `Client.start` with
  `engineConfig.role := .server` returns exactly
  `.error (.invalidConfiguration "client engine config role must be .client")`;
  `Server.start` with `engineConfig.role := .client` returns exactly
  `.error (.invalidConfiguration "server engine config role must be .server")`;
  `Client.start` and `Server.start` with `engineConfig.maxDatagramSize := 1199` each return
  exactly `.error (.engine .invalidConfiguration)`; `Server.start` with
  `localTransportParameters.maxUdpPayloadSize := some (varintOf 1000)` returns exactly
  `.error (.engine .invalidConfiguration)`; `Server.start` with
  `localTransportParameters.initialSourceConnectionId := some (List.replicate 21 0xaa)`
  returns exactly
  `.error (.engine (.transportParameter (.structurallyInvalid .invalidCidLength)))`; and
  `Client.start` with credentials carrying the runtime client certificate and
  `clientKeyFile := none` returns exactly
  `.error (.tls (.native (.refused .setup none)))` with no fabricated alert or close code.
  Each refusal is captured against the exact typed `DriverError`, and
  `HarnessClock.pending == 0` after the refused calls.

  *Mismatched-ALPN client*: the mismatched ALPN list `[0x68, 0x32]` differs from the server's
  `[0x68, 0x33]`. A real client B is started against a real server with the mismatched ALPN;
  `Client.start` resolves `.ok` with a handle whose `localAddr` is loopback, and B's
  `waitEstablished` waiter is spawned. A matching client C with the server ALPN is started to
  the same server address; `ServerHandle.acceptConnection` resolves `.ok`, both C endpoints'
  `waitEstablished` resolve `.ok ()`, and C settles confirmed established. Before and after two
  C `waitEstablished` command-turn barriers, B's observation snapshots are equal and satisfy
  `status == .handshaking`, `handshakeComplete == false`, `handshakeConfirmed == false`,
  `closeInfo == none`, `datagramsSent > 0`, `bytesSent > 0`, `datagramsReceived == 0`, and
  `bytesReceived == 0` (B sent real traffic, received no close frame, and no close code,
  source, or reason was fabricated). `ConnectionHandle.shutdown` on B resolves `.ok ()` and
  the spawned B `waitEstablished` task resolves exactly `.error .handleClosed`. Teardown
  shuts down C server connection and C client and closes the server, resolving `.ok ()` on
  each, and leaves no harness timers.

  *Peer-rejected handshake*: a client config based on the shared client config carries
  `engineConfig.localTransportParameters.initialSourceConnectionId := some wrongCid` with
  `wrongCid := [0xaa, 0xbb, 0xcc, 0xdd]`, distinct from `clientScid`. The server starts on
  loopback, the client starts `.ok`, and `ServerHandle.acceptConnection` resolves `.ok` with
  the accepted server connection. The server connection's `waitEstablished` resolves exactly
  `.error (.engine .connectionClosed)`; its observation reports `status == .closed`,
  `handshakeComplete == false`, `handshakeConfirmed == false`, and `closeInfo == some
  { errorCode := 0x08, frameType := none, reason := [], source := .transportError }`
  constructed with `closeInfoOf .transportError 0x08 []`; and `waitClosed` resolves
  `.ok ()`. Teardown shuts down the server connection and client and closes the server,
  resolving `.ok ()` on each, and leaves no harness timers.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-refuse1'
  ```

### DRV9

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-srvclose1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.localAddr`, `ServerHandle.acceptConnection`, `ServerHandle.close`,
  `ConnectionHandle.waitEstablished`, `ConnectionHandle.waitClosed`,
  `ConnectionHandle.shutdown`, and `DriverError.handleClosed`, over real loopback UDP and
  real TLS 1.3 through `QuicTls.adapter` and `QuicCrypto.primitives` with runtime-generated
  credentials.
- **Observable outcome**: `contract/drv-srvclose1` contains one case on a real established
  loopback client/server pair A. A pending `ServerHandle.acceptConnection` waiter is spawned
  and made to wait on the server loop across two `ConnectionHandle.waitEstablished`
  command-turn barriers on `pair.serverConn`; a pending `ConnectionHandle.waitClosed` waiter on
  `pair.serverConn` is spawned and parked across two further `waitEstablished` command-turn
  barriers. `ServerHandle.close` resolves `.ok ()`, the pending `acceptConnection` and pending
  `waitClosed` tasks each resolve exactly `.error .handleClosed`, a later
  `ServerHandle.acceptConnection` resolves exactly `.error .handleClosed`, a later
  `ConnectionHandle.waitEstablished` on `pair.serverConn` resolves exactly
  `.error .handleClosed`, and a second `ServerHandle.close` resolves exactly
  `.error .handleClosed`. Shutting down client A resolves `.ok ()` and no harness timers
  remain after teardown. No wall-clock sleep or elapsed-time assertion appears.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-srvclose1'
  ```

### DRV10

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-retry1`
  under `tests/driver-check.sh` with the runtime-generated credential file paths exported in
  `QUIC_DRIVER_CA`, `QUIC_DRIVER_SERVER_CERT`, `QUIC_DRIVER_SERVER_KEY`,
  `QUIC_DRIVER_CLIENT_CERT`, and `QUIC_DRIVER_CLIENT_KEY`.
- **Boundary**: public `QuicDriver.Client.start`, `ConnectionHandle.localAddr`,
  `ConnectionHandle.observation`, `ConnectionHandle.waitEstablished`,
  `ConnectionHandle.shutdown`, and the barrier-only pre-establishment command turn
  `ConnectionHandle.openStream` (refused with `streamLimitExceeded` while no peer transport
  parameters have arrived), over real loopback UDP and real TLS 1.3 through `QuicTls.adapter`
  and `QuicCrypto.primitives`, against a check-local Retry-issuing peer built over public
  `QuicDriver.Bridge`, `LeanIn.Net.Udp`, and `Quic.Connection.Engine` APIs, with
  `ConnectionObservation`, `DriverError`, and `Quic.TransportParameters`.
- **Observable outcome**: `contract/drv-retry1` contains one case on a real loopback client,
  peer, and credential set. The peer bound on IPv4 loopback observes the client's original
  Initial with `parseProtectedLong` header type `.initial`, `dcid` equal to the configured
  original DCID `O`, and `scid` equal to the client SCID `C`, with the received source address
  equal to the client's `localAddr`. Before the Retry the client observation reports
  `datagramsSent >= 1`, `datagramsReceived == 0`, status `.handshaking`,
  `handshakeComplete == false`, and `closeInfo == none`. The peer builds a Retry long header
  with `dcid = C`, `scid = R` (`R != O`), non-empty token `T`, and its 16-byte Retry Integrity
  Tag computed over the pseudo-packet `[O.length] ++ O ++ retryNoTag` with the RFC 9001 §5.8
  key and nonce through `QuicCrypto.primitives.aeadSeal .aes128Gcm ... []`, asserts the tag
  length is 16, and sends the Retry to the client's source address. Across a bounded
  command-turn barrier (up to 96 turns, each asserting the exact
  `.error (.engine (.stream .streamLimitExceeded))` refusal of the barrier-only `openStream`
  turn, which is requested only while no datagram has been received: if reception has already
  advanced, that turn enqueues no command. No wall-clock sleep or timeout is used. Across the
  barrier the client
  observation advances to `datagramsReceived == beforeRetry.datagramsReceived + 1`, remains
  `.handshaking` with `handshakeComplete == false` and `closeInfo == none`, and emits the
  post-Retry Initial: `afterRetry.datagramsSent == beforeRetry.datagramsSent + 1` and
  `afterRetry.bytesSent > beforeRetry.bytesSent`. The peer records the client's next Initial
  outer header as type `.initial` with `dcid = R`, `scid = C`, token `T`, and datagram length
  at least 1200, then feeds client datagrams to a peer server `Bridge` engine configured with
  `initialDcid = R`, local Initial SCID `[0x05,0x06,0x07,0x08]`, `originalDcid = O`, server
  transport parameters carrying `initialSourceConnectionId = [0x05,0x06,0x07,0x08]`,
  `originalDestinationConnectionId = O`, and `retrySourceConnectionId = R`, sending every returned
  `.sendDatagram` action back to the client address. Client `waitEstablished` resolves `.ok ()`,
  the settled client observation reports status `.established`, `handshakeComplete == true`,
  `handshakeConfirmed == true`, `closeInfo == none`, and positive directional datagram and byte
  counters, and the peer server `Bridge` state reports status `.established`,
  `handshakeComplete == true`, and present `peerTransportParameters` whose
  `initialSourceConnectionId` equals `C` with no client-forbidden Retry parameters. Peer
  endpoint close resolves `.ok ()`, the peer receive loop stops cleanly, client
  `ConnectionHandle.shutdown` resolves `.ok ()`, and no harness timers remain. No wall-clock
  sleep or elapsed-time assertion appears.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-retry1'
  ```

### TURN1

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-turn1` under
  `tests/driver-check.sh`.
- **Boundary**: public `QuicDriver.TurnState.empty`, `QuicDriver.TurnState.observation`, and
  `QuicDriver.step` with empty events, a fresh turn state, a pure scenario `TurnHook` that
  returns a sentinel `TurnAction` if called, `TurnApply.acceptAll`, explicit `now`, and the
  scenario's owner lane from `OwnerLane.ofCurrent?`.
- **Observable outcome**: an idle turn reports `hookInvoked == false`, `batch == none`,
  `response == none`, `applied == []`, `deferred == []`, `deferredApplied == []`,
  `pendingDeferred == []`, `engineActions == []`, and `pendingEvents == 0`; the observation
  reports `ownerTurns == 0`, `hookInvocations == 0`, `deferredPending == 0`,
  `deferredApplied == 0`, `batchEventsHighWater == 0`, `batchPacketsHighWater == 0`, and
  `batchActionsHighWater == 0`; the sentinel hook action is absent from `applied`. A second
  empty `step` on the resulting state reports the same idle fields and zero counters, with the
  state observation unchanged.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-turn1'
  ```

### TURN2

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-turn1` under
  `tests/driver-check.sh`.
- **Boundary**: public `QuicDriver.step` with explicit `TurnConfig` bounds, `TurnEvent` lists,
  a pure scenario `TurnHook` returning `TurnResponse { actions := [] }`, `TurnApply.acceptAll`,
  explicit `now`, and the scenario's owner lane from `OwnerLane.ofCurrent?`.
- **Observable outcome**: `contract/drv-turn1` contains two cases. With
  `{ maxEventsPerTurn := 3, maxPacketsPerTurn := 2 }` and events
  `[packet p1, timerExpired t1, packet p2, streamData s1 d1 fin1, streamAccepted s2]`, the
  first turn batch equals exactly the FIFO prefix `[packet p1, timerExpired t1, packet p2]`
  within both bounds, carries the explicit `now`, and has `OwnerLane.same batch.ownerLane lane
  == true`; `hookInvoked == true`, `response == some { actions := [] }`,
  `pendingEvents == 2`, and the observation reports `ownerTurns == 1`,
  `hookInvocations == 1`, `batchEventsHighWater == 3`, `batchPacketsHighWater == 2`, and
  `batchActionsHighWater == 0`. A second `step` with no new events has batch exactly
  `[streamData s1 d1 fin1, streamAccepted s2]`, `pendingEvents == 0`, and observation
  `ownerTurns == 2`, `hookInvocations == 2` with the high-water marks unchanged. With
  `{ maxEventsPerTurn := 10, maxPacketsPerTurn := 1 }` and events
  `[packet a, timerExpired t2, packet b]`, the first batch is exactly
  `[packet a, timerExpired t2]` with `pendingEvents == 1`; the next turn's batch is exactly
  `[packet b]` with `pendingEvents == 0`.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-turn1'
  ```

### TURN3

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-turn1` under
  `tests/driver-check.sh`.
- **Boundary**: public `QuicDriver.step`, `TurnHook`, `TurnAction`
  (`openStream`/`write`/`flush`/`resetStream`/`stopSending`/`close`), a scenario `TurnApply`,
  and `StepOutput.applied`/`engineActions`.
- **Observable outcome**: with `TurnConfig { maxActionsPerTurn := 8 }`, one explicit packet
  event, and a pure hook returning the ordered actions
  `[openStream .bidi, write sid1 data1 true true, flush sid1, resetStream sid2 2,
  stopSending sid2 3, close true 0x42 reason]`, and a pure scenario `TurnApply` mapping each
  action to a sentinel `Quic.Connection.Engine.Action` list keyed to its fields and returning
  `.applied` for all, the same `StepOutput` reports `hookInvoked == true`, `response ==
  some { actions := returned }`, `applied == returned` in order, and `engineActions` equal to
  the exact concatenation of the mapped sentinel lists in that order; `deferred == []`,
  `deferredApplied == []`, `pendingDeferred == []`, `pendingEvents == 0`, and the observation
  reports `ownerTurns == 1`, `hookInvocations == 1`,
  `batchActionsHighWater == returned.length`, `deferredPending == 0`, and
  `deferredApplied == 0`.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-turn1'
  ```

### TURN4

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-turn1` under
  `tests/driver-check.sh`.
- **Boundary**: public `QuicDriver.step`, `TurnApply`/`TurnApplication`, `DeferredOutcome`,
  `DeferCause`, `TurnBatch.deferred`, `StepOutput.deferred`/`pendingDeferred`/`deferredApplied`,
  and `TurnConfig.maxActionsPerTurn`.
- **Observable outcome**: `contract/drv-turn1` contains three cases.

  *Flow-control deferral*: with one explicit event and a hook returning a write action, a
  `TurnApply` deferring that write with `.flowControl` yields turn 1 `applied == []`,
  `deferred == pendingDeferred == [{ action := write …, cause := .flowControl }]`, and
  observation `deferredPending == 1`, `deferredApplied == 0`. Turn 2, a non-idle turn with one
  timer event, an empty hook response, and an accepting `TurnApply`, reports the same deferred
  outcome in `batch.deferred`, applies it (`applied == deferredApplied == [write …]`), leaves
  `deferred == pendingDeferred == []`, produces the mapped engine action for that write, and
  reports observation `deferredApplied == 1`, `deferredPending == 0`. If turn 2's apply instead
  returns `.deferred .closed`, `batch.deferred` carries the turn-1 outcome while
  `pendingDeferred == [{ action := write …, cause := .closed }]`, `deferred == []`, `applied
  == []`, and `deferredPending == 1`; turn 3 with an accepting apply then applies the write
  once with the mapped engine action and empty `pendingDeferred`.

  *Capacity budget deferral*: with `TurnConfig { maxActionsPerTurn := 1 }`, one event, a hook
  returning `[write a, flush b]`, and an accepting `TurnApply`, turn 1 has
  `applied == [write a]`, `deferred == pendingDeferred == [{ action := flush b, cause :=
  .capacity }]`, the mapped engine action for the write, and `batchActionsHighWater == 1`;
  turn 2, non-idle with an empty hook response and accepting apply, reports that outcome in
  `batch.deferred`, applies `flush b` (`applied == deferredApplied == [flush b]`), leaves
  `pendingDeferred == []`, and produces the mapped engine action for the flush.

  *Typed cause preservation*: `TurnApply.refuse .closed` defers a returned action with
  `deferred == pendingDeferred == [{ action := …, cause := .closed }]` exactly, `applied ==
  []`, `engineActions == []`, and observation `deferredPending == 1`, `deferredApplied == 0`.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-turn1'
  ```

### TURN5

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-turn1` under
  `tests/driver-check.sh`.
- **Boundary**: public `QuicDriver.step`, `TurnState.empty`, `TurnConfig`,
  `TurnEvent.timerExpired`, a pure `TurnHook`, `TurnApply`, `StepOutput`, and
  `TurnState.observation`.
- **Observable outcome**: two `step` calls from fresh `TurnState.empty` with identical
  `TurnConfig`, hook, owner lane, explicit `now := T1`, events
  `[packet bytes, timerExpired T1]`, and an accepting `TurnApply` agree on `hookInvoked`,
  `applied`, `deferredApplied`, `deferred`, `pendingDeferred`, `engineActions`,
  `pendingEvents`, and `observation`, on `batch.events`, `batch.deferred`, and `batch.now`,
  and each batch's `ownerLane` satisfies `OwnerLane.same batch.ownerLane lane == true`. A fresh
  run with `now := T2` and the same events and actions reports `batch.now == T2` while
  `batch.events` still carries the explicit `timerExpired T1` input, and its `applied`,
  `deferred`, and `engineActions` equal the `T1` run's.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-turn1'
  ```

### TURN6

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-turn1` under
  `tests/driver-check.sh`.
- **Boundary**: public `QuicDriver.OwnerLane`, `OwnerLane.ofCurrent?`, `OwnerLane.same`, and
  `TurnBatch.ownerLane` from `step`, running on the real LeanIn carrier caller lane created by
  the existing scenario harness.
- **Observable outcome**: on the scenario's carrier caller lane, `OwnerLane.ofCurrent?`
  resolves `some lane1` and a second call resolves `some lane2` with
  `OwnerLane.same lane1 lane2 == true`. `step` with `ownerLane := lane1` and one explicit
  packet event invokes the hook once; the hook's response binds `OwnerLane.same
  batch.ownerLane lane1 == true` (a lane-mismatched batch produces a different sentinel
  response), `StepOutput.batch.ownerLane` matches `lane1` under `OwnerLane.same`, and the
  observation reports `ownerTurns == 1` and `hookInvocations == 1`. `TurnObservation`'s public
  shape is counters and flags only; `OwnerLane` exposes no public constructor, field,
  eliminator, or `Repr` of its executor token or worker index.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-turn1'
  ```

### TURN7

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-turn1` under
  `tests/driver-check.sh`.
- **Boundary**: public `QuicDriver.DriverError` constructors `.wrongLane`, `.turnReentrant`,
  `.ownerWakeUnavailable`, and `.ownerWakeRefused` with `BEq` and `Repr`.
- **Observable outcome**: the four new errors are pairwise distinct under `BEq`, each differs
  from `.handleClosed`, and `BEq` is reflexive for each; `reprStr` is exactly
  `"DriverError.wrongLane"`, `"DriverError.turnReentrant"`,
  `"DriverError.ownerWakeUnavailable"`, and `"DriverError.ownerWakeRefused"` with no connection
  ID, token, worker index, or identity bytes; existing `.handleClosed` still has repr
  `"DriverError.handleClosed"`, equals itself, and differs from every new error.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-turn1'
  ```

### SESS1

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-session1` under
  `tests/driver-check.sh`.
- **Boundary**: public `QuicDriver.Client.startWithOptions`, `SessionOptions` (`hook`,
  `turnConfig`), `TurnHook`/`TurnBatch`/`TurnResponse`/`TurnAction`,
  `ConnectionHandle.turnObservation`, plus `Server.start`,
  `ServerHandle.acceptConnection`, `ConnectionHandle.waitEstablished`,
  `ConnectionHandle.openStream`/`acceptStream`,
  `StreamHandle.write`/`flush`/`finish`/`read`, `ConnectionHandle.shutdown`, and
  `ServerHandle.close` over real loopback UDP and TLS 1.3 with `HarnessClock`.
- **Observable outcome**: on the owner lane, `OwnerLane.ofCurrent?` yields the lane that
  `Client.startWithOptions` configures with a pure hook and
  `TurnConfig { maxEventsPerTurn := 4, maxPacketsPerTurn := 2, maxActionsPerTurn := 4 }`. The
  hook accepts only batches whose `TurnBatch.ownerLane` matches the owner lane, whose length is
  at most 4 with at most 2 packet events, and that carry a server stream write of the marker
  bytes; for such a batch it returns a write of the reply bytes with FIN on the marker stream,
  and otherwise an empty action list. After the handshake settles, `turnObservation` reports
  `ownerTurns > 0`, `hookInvocations == ownerTurns`, `batchEventsHighWater <= 4`,
  `batchPacketsHighWater <= 2`, and `batchActionsHighWater <= 4`. Three quiet
  `ConnectionHandle.waitEstablished` commands each resolve `.ok ()` and leave `ownerTurns` and
  `hookInvocations` unchanged. A client-opened bidirectional stream carries a greeting written
  and flushed by the client before the server accepts the stream and reads the greeting; a
  pending client stream read is started before the server write, the server writes the marker
  bytes and finishes, and the server reads until the reply bytes arrive with FIN from the hook's
  returned write action, with no client-side stream command issued after the server write. The
  later `turnObservation` reports `hookInvocations == ownerTurns` and
  `hookInvocations` greater than before the marker turn, with all high-water marks within the
  configured caps. Client shutdown, server connection shutdown, and server close all resolve
  `.ok ()`, and no harness timers remain.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-session1'
  ```

### SESS2

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-session1` under
  `tests/driver-check.sh`.
- **Boundary**: public `QuicDriver.Client.startWithOptions` with a neutral pure `SessionOptions`
  hook and default `TurnConfig`, `Server.start`, `ServerHandle.acceptConnection`,
  `ConnectionHandle.waitEstablished`, `ConnectionHandle.turnObservation`,
  `ConnectionHandle.observation`, `ConnectionHandle.shutdown`, `ServerHandle.close`, and
  `HarnessClock`.
- **Observable outcome**: after both endpoints establish and settle, `turnObservation` reports
  `udpReceiveRetained == true`, `udpReceivesStarted >= 1`, `ownerTurns > 0`,
  `hookInvocations == ownerTurns`, `batchEventsHighWater <= 64`, `batchPacketsHighWater <= 16`,
  and `batchActionsHighWater <= 64`. Four quiet `ConnectionHandle.waitEstablished` commands on
  the owner lane each resolve `.ok ()`; the subsequent `turnObservation` reports
  `udpReceivesStarted` unchanged, `udpReceiveRetained == true`, `ownerTurns` unchanged,
  `hookInvocations` unchanged, `deferredPending` unchanged, and `deferredApplied` unchanged;
  the connection observation and pending harness timer count are unchanged. After client
  shutdown resolves `.ok ()`, `turnObservation` and `observation` remain readable and
  `udpReceiveRetained` is false; server connection shutdown and server close resolve `.ok ()`,
  and no harness timers remain.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-session1'
  ```

### SESS3

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-session1` under
  `tests/driver-check.sh`.
- **Boundary**: public `QuicDriver.Client.startWithOptions` with a conditional pure hook and
  default `TurnConfig`, `Server.start`, `ServerHandle.acceptConnection`,
  `ConnectionHandle.waitEstablished`, `ConnectionHandle.step` with explicit `now` and events,
  `ConnectionHandle.turnObservation`, `ConnectionHandle.observation`, `HarnessClock`, and
  teardown.
- **Observable outcome**: after the pair establishes and settles, an idle
  `ConnectionHandle.step client explicitNowA []` reports `hookInvoked == false`,
  `batch == none`, `response == none`, `applied == []`, `deferred == []`,
  `pendingDeferred == []`, `pendingEvents == 0`, and unchanged `ownerTurns` and
  `hookInvocations`. A subsequent
  `ConnectionHandle.step client explicitNowB [streamData markerSid markerBytes false]` with
  `explicitNowB != explicitNowA` reports `hookInvoked == true`; its batch carries `now ==
  explicitNowB`, `OwnerLane.same batch.ownerLane lane == true`, the explicit marker event, and
  empty `deferred`; its response is `some { actions := [openStream .bidi] }`, `applied` is
  `[openStream .bidi]`, `deferred` and `pendingDeferred` are empty, `pendingEvents == 0`, and
  `engineActions` contain a `streamAccepted` this turn. `ownerTurns` and `hookInvocations`
  each increase by one. `HarnessClock.now` and `HarnessClock.pending` are unchanged, and the
  connection observation keeps the same datagram, byte, status, handshake, and close-info
  fields. Teardown resolves `.ok ()` with no pending harness timers.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-session1'
  ```

### SESS4

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-session1` under
  `tests/driver-check.sh`.
- **Boundary**: public `QuicDriver.Client.startWithOptions` with a conditional pure hook and
  `TurnConfig { maxEventsPerTurn := 0, maxPacketsPerTurn := 0, maxActionsPerTurn := 0 }`,
  `Server.start`, `ServerHandle.acceptConnection`,
  `ConnectionHandle.waitEstablished`, `ConnectionHandle.step`, `ConnectionHandle.turnObservation`,
  `ConnectionHandle.observation`, `HarnessClock`, and teardown.
- **Observable outcome**: the zero-capped session still completes the handshake with finite
  progress; after settling, `turnObservation` reports `ownerTurns > 0`,
  `hookInvocations == ownerTurns`, `batchEventsHighWater == 1`, `batchPacketsHighWater <= 1`,
  and `batchActionsHighWater <= 1`. The hook returns two `openStream .bidi` actions when the
  batch has empty `deferred` and carries marker1 or marker2, and no actions otherwise. Step 1
  with explicit marker1 takes a one-event batch containing marker1 with empty `deferred` and
  `now == explicitNow1` on the owner lane, applies one `openStream .bidi` despite the zero
  action cap, defers one `{ action := openStream .bidi, cause := capacity }` outcome in
  `deferred` and `pendingDeferred`, reports empty `deferredApplied`, `pendingEvents == 0`, and
  `engineActions` containing a `streamAccepted`; its observation reports `ownerTurns` increased
  by one, `batchEventsHighWater == 1`, `batchActionsHighWater == 1`, `deferredPending == 1`,
  and `deferredApplied == 0`. Step 2 with explicit `now := explicitNow2` and empty events takes
  the pending `streamAccepted` turn event as its non-idle batch, reports the earlier deferred
  outcome in `batch.deferred`, retries and applies `openStream .bidi` (`deferredApplied` and
  `applied` equal `[openStream .bidi]`), leaves `deferred` and `pendingDeferred` empty and
  `pendingEvents == 0`, produces `engineActions` containing a `streamAccepted`, and reports
  `deferredPending == 0` and `deferredApplied == 1`. `HarnessClock.now`, `HarnessClock.pending`,
  and the connection observation's datagram, byte, and status fields are unchanged across both
  steps; teardown resolves `.ok ()` with no pending harness timers.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-session1'
  ```

### SESS5

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-session1` under
  `tests/driver-check.sh`.
- **Boundary**: public `QuicDriver.stepWith` in `m := IO` with explicit `TurnState`,
  `TurnConfig`, `TurnHook`, `OwnerLane`, `now`, events, and
  `applyAction : TurnAction → IO TurnApplication`; public `QuicDriver.step`,
  `TurnState.empty`, `TurnState.observation`, and `StepOutput`.
- **Observable outcome**: with `TurnConfig { maxEventsPerTurn := 8, maxPacketsPerTurn := 8,
  maxActionsPerTurn := 2 }`, a hook returning three distinct ordered actions, and an
  `IO.Ref`-logging `applyAction` that returns mapped sentinel engine actions, `stepWith`
  invokes the callback for exactly the first two actions in order, applies them, defers the
  third with `.capacity`, reports `hookInvoked == true`, the full three-action response,
  `applied == [a1, a2]`, `deferred == pendingDeferred == [{ a3, .capacity }]`, empty
  `deferredApplied`, `pendingEvents == 0`, and engine actions equal to the two mapped
  sentinels; `TurnState.observation` reports `ownerTurns == 1`, `hookInvocations == 1`,
  `batchActionsHighWater == 2`, `deferredPending == 1`, and `deferredApplied == 0`, and every
  corresponding field agrees with pure `step` on the same inputs. A second `stepWith` from the
  first state with a hook returning `[a4]` invokes the callback in order `[a3, a4]`, applies
  `deferredApplied == [a3]` and `applied == [a3, a4]`, reports `batch.deferred == [{ a3,
  .capacity }]`, and leaves `deferred` and `pendingDeferred` empty. With zero caps initially,
  a hook returning `[b1, b2]` and two events takes the one-event batch `[e1]`, reports
  `pendingEvents == 1`, applies `[b1]`, defers `[{ b2, .capacity }]`, and calls the callback
  with `[b1]`; a second call with no new events takes the pending event `[e2]`, retries `b2`
  with callback log `[b2]`, reports `deferredApplied == [b2]`, `pendingEvents == 0`, and empty
  `deferred`.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-session1'
  ```

### OWN1

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-owner1` under
  `tests/driver-check.sh`.
- **Boundary**: public `OwnerLane.ofCurrent?`/`OwnerLane.same`,
  `ConnectionHandle.ownerLane`, `Client.startWithOptions`, `Server.start`, establishment,
  `ConnectionHandle.openStream`/`acceptStream`/`step` and
  `StreamHandle.write`/`flush`/`read`/`finish`/`reset`/`stopSending` from worker 1 of the
  scenario executor, and the same nine data operations also from a synthetic unbound context,
  `ConnectionHandle.turnObservation` and `observation`, typed `DriverError.wrongLane`, and
  teardown.
- **Observable outcome**: on the owner lane, `OwnerLane.ofCurrent?` returns `some lane0`, which
  matches `ConnectionHandle.ownerLane` under `OwnerLane.same`. An owner-lane bidirectional
  stream buffers the bytes `owner`. From worker 1, `OwnerLane.ofCurrent?` returns `some lane1`
  that differs from the owner lane, and `openStream`, `acceptStream`, `step`, `write`, `flush`,
  `read`, `finish`, `reset`, and `stopSending` each return `.error .wrongLane`. Synchronous
  unbound-context calls to `openStream`, `acceptStream`, `step`, `write`, `flush`, `read`,
  `finish`, `reset`, and `stopSending` return `some (.error .wrongLane)`. Connection observation
  and turn observation remain byte-for-byte unchanged after all wrong-lane and unbound attempts.
  On the owner lane, `flush` and `openStream` succeed; the server accepts the stream and reads
  exactly the bytes `owner`, showing the wrong-lane writes did not mutate the buffer. Cleanup
  resolves `.ok ()` and leaves no harness timers.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-owner1'
  ```

### OWN2

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-owner1` under
  `tests/driver-check.sh`.
- **Boundary**: public `Client.startWithOptions`, `Server.start` and establishment, a worker-1
  probe for `ConnectionHandle.observation`/`turnObservation` and `ConnectionHandle.step`, and
  unpinned tasks spawned via `spawnUnpinned` invoking
  `ConnectionHandle.waitEstablished`/`close`/`closeApplication`/`waitClosed`/`shutdown` and
  reading `ConnectionHandle.observation`/`turnObservation`, `HarnessClock`, and teardown.
- **Observable outcome**: from worker 1, `OwnerLane.ofCurrent?` differs from the owner lane,
  `observation` reports `.established` while `turnObservation` reports readable snapshots with
  `udpReceiveRetained == true` and `ownerTurns > 0`, and `step` returns `.error .wrongLane`
  leaving `ownerTurns` and `hookInvocations` unchanged. Each unpinned control and snapshot task
  observes no owner lane (`OwnerLane.ofCurrent?` returns `none`): `waitEstablished` resolves
  `.ok ()`; `close` then `closeApplication` while closing each resolve `.ok ()`, leaving status
  closing or closed with the first local close info retained; `observation` and
  `turnObservation` remain readable after close; after an unpinned `waitClosed` task is spawned
  and `HarnessClock` is advanced once, `waitClosed` resolves `.ok ()` with status closed and the
  first local close info retained; two unpinned `shutdown` calls each resolve `.ok ()`;
  `observation` remains readable with status closed, and `turnObservation` reports
  `udpReceiveRetained == false`. Server connection shutdown and server close resolve `.ok ()`
  with no pending harness timers.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-owner1'
  ```

### OWN3

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-owner1` under
  `tests/driver-check.sh`.
- **Boundary**: public `Client.startWithOptions` with `SessionOptions.ownerWake := some wake`,
  `LeanIn.Runtime.SharedWake.new`/`attach`/`close`, `Server.start` and establishment, worker-1
  `spawnOnLane` tasks issuing `waitEstablished`, an unpinned task spawned via `spawnUnpinned`
  issuing `ConnectionHandle.waitEstablished`/`observation`/`turnObservation`/`shutdown`,
  typed `DriverError.ownerWakeUnavailable`, and teardown.
- **Observable outcome**: a shared wake for worker 0 is pre-attached, after which
  `Client.startWithOptions` with `ownerWake := some wake` fails with typed
  `.error .ownerWakeUnavailable` and yields no handle. Closing the pre-attachment frees the
  slot; a second `Client.startWithOptions` succeeds and its handle `ownerLane` matches the
  owner lane. After the server accepts the connection, two worker-1 tasks each call
  `waitEstablished` and resolve `.ok ()` through the registered strict owner wake.
  `observation` reports `.established`, `turnObservation` reports `ownerTurns > 0` and
  `udpReceiveRetained == true`, and the worker-1 lane differs from the owner lane. An unpinned
  task observes no owner lane (`OwnerLane.ofCurrent?` returns `none`): its `waitEstablished`
  resolves `.ok ()` via the registered strict owner wake, `observation` reports `.established`,
  `turnObservation` reports `ownerTurns > 0` and `udpReceiveRetained == true`, `shutdown`
  resolves `.ok ()`, and `turnObservation` after shutdown reports `udpReceiveRetained == false`.
  Server connection shutdown and server close resolve `.ok ()`, and no harness timers remain.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-owner1'
  ```

### LANE1

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-ownbase1` under
  `tests/driver-check.sh`.
- **Boundary**: public `Client.start`, `Server.start`, `establishPair`,
  `ConnectionHandle.openStream`/`observation`/`shutdown`, `StreamHandle.write`,
  `ServerHandle.close`, and a worker-1 task spawned through `spawnOnLane` on the scenario
  executor; the typed error is checked through the identity-free `DriverError` `Repr` string
  `DriverError.wrongLane`.
- **Observable outcome**: after the pair establishes on the owner lane, an owner-lane
  bidirectional stream open and a buffered `owner` write succeed before the wrong-lane attempt,
  and the connection observation is snapshotted. A worker-1 task opens a bidirectional stream
  and writes `rogue`; both operations return `.error` whose `reprStr` is
  `DriverError.wrongLane` rather than succeeding. Cleanup resolves before the assertions; the
  connection observation is unchanged by the wrong-lane attempts, the owner-lane open and write
  success was observed first, and no harness timers remain.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-ownbase1'
  ```

### IDEM1

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-ownbase1` under
  `tests/driver-check.sh`.
- **Boundary**: public `Client.start`, `Server.start`, `establishPair`,
  `ConnectionHandle.openStream`/`close`/`closeApplication`/`waitClosed`/`shutdown`/`observation`,
  `StreamHandle.write`/`flush`/`close`/`closed`, `ServerHandle.close`,
  `spawnAsync`/`awaitAsync`, and `HarnessClock`.
- **Observable outcome**: two concurrent child tasks on the owner lane each open a
  bidirectional stream, write and flush bytes on the shared connection handle, and return
  distinct stream handles. Closing the first stream handle twice resolves `.ok ()` both times
  and `StreamHandle.closed` reports true. A first `close` resolves `.ok ()` with status closing
  or closed and the first local close info; a repeated `close` and a `closeApplication` while
  closing each resolve `.ok ()` and leave the observation unchanged with the first close info
  retained. After a `waitClosed` waiter is spawned and `HarnessClock` is advanced once,
  `waitClosed` resolves `.ok ()` with status closed and the first local close info retained;
  the second stream handle reports closed, writing the locally closed handle refuses with
  `.handleClosed`, and writing the handle whose connection closed refuses with
  `DriverError.engine .connectionClosed`. Two `shutdown` calls each resolve `.ok ()`, the
  observation after shutdown equals the terminal observation, and cleanup leaves no harness
  timers. All assertions are evaluated after cleanup so teardown completes before reporting.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-ownbase1'
  ```

### WAIT1

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-ownbase1` under
  `tests/driver-check.sh`.
- **Boundary**: public `Client.start`, `Server.start`, `establishPair`/`settleEstablished`,
  `ConnectionHandle.openStream`/`acceptStream`/`waitEstablished`/`shutdown`/`observation`,
  `StreamHandle.read`/`write`, `ServerHandle.close`, owner-lane tasks spawned through
  `spawnOnLane` on the scenario executor, and `HarnessClock`.
- **Observable outcome**: on its own scenario executor with one fresh `HarnessClock`, a
  connection pair establishes and a bidirectional stream is opened. A pending `StreamHandle.read`
  and a pending `ConnectionHandle.acceptStream` task are spawned on the owner lane, followed by a
  `waitEstablished` barrier task asserted to resolve `.ok ()` after both pending commands are
  enqueued and processed. Two `shutdown` calls on the client both resolve `.ok ()` and leave the observation
  unchanged; the pending read and accept waiters both resolve `.error .handleClosed`; writing
  the stream after shutdown refuses `.handleClosed`; the server connection shutdown and server
  close resolve `.ok ()`; and no harness timers remain. All assertions are evaluated after
  cleanup so teardown completes before reporting.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-ownbase1'
  ```

### CONC1

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-ownbase1` under
  `tests/driver-check.sh`.
- **Boundary**: public `Client.start`, `Server.start`, `establishPair`/`settleEstablished`,
  `ConnectionHandle.openStream`/`shutdown`/`observation`, `StreamHandle.closed`/`write`,
  `ServerHandle.close`, two concurrent owner-lane tasks spawned through `spawnOnLane` on the
  scenario executor, and `HarnessClock`.
- **Observable outcome**: on its own scenario executor with one fresh `HarnessClock`, a connection
  pair establishes and settles, and a bidirectional stream handle is opened; the handle reports
  not closed before shutdown. Two concurrent shutdown-call tasks are spawned on the owner lane
  before either is awaited; each task calls `ConnectionHandle.shutdown` and, immediately after
  that call settles, records its shutdown result, `StreamHandle.closed`, and
  `ConnectionHandle.observation`. Both shutdown calls resolve `.ok ()`; at each caller's settle
  point the stream handle reports closed and the observation snapshot is readable and equals the
  pre-shutdown snapshot. After both settle, writing the stream refuses `.handleClosed`; server
  connection shutdown and server close resolve `.ok ()`; and `HarnessClock.pending` is zero after
  cleanup.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-ownbase1'
  ```

### CONC2

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-ownbase1` under
  `tests/driver-check.sh`.
- **Boundary**: public `Client.start` with a `ClientConfig.crypto` wrapping
  `QuicCrypto.primitives` so `aeadSeal` refuses a QUIC v1 handshake long-header packet with a
  typed `Quic.CryptoError`; `Server.start`, `ServerHandle.acceptConnection`/`localAddr`/`close`,
  `ConnectionHandle.waitClosed`/`observation`/`shutdown`, a `waitClosed` barrier task and two
  concurrent owner-lane tasks spawned through `spawnOnLane` on the scenario executor, and
  `HarnessClock`.
- **Observable outcome**: on its own scenario executor with one fresh `HarnessClock`, a server
  starts and a client starts through `Client.start` with a crypto-primitive wrapper delegating
  every operation to `QuicCrypto.primitives` except `aeadSeal` refusing a QUIC v1 handshake
  long-header packet (first-byte high nibble `0xE`) with `.error .invalidKeyLength`. The
  initial ClientHello Initial seal succeeds, and the client's first handshake long-header seal
  after processing the server handshake refuses, so the bridge transition reports typed
  `DriverError.endpoint` with message `"driver bridge transition failed after native handshake
  operations: "` followed by the repr of `Quic.ConnectionError.protection (.crypto
  .invalidKeyLength)` and the client loop fails. A `waitClosed` barrier task resolves exactly
  that typed error rather than `.ok ()`. Two concurrent `ConnectionHandle.shutdown` tasks are
  spawned on the owner lane before either is awaited, followed by a repeated `shutdown` call;
  all resolve exactly the same typed `DriverError.endpoint` failure (never `.ok ()` and never
  `.error .handleClosed`). At each caller's settle point the connection observation is
  readable and equals the post-failure snapshot. Server connection shutdown and server close
  resolve `.ok ()`, and `HarnessClock.pending` is zero after cleanup.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-ownbase1'
  ```

### ST1

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-cause1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.acceptConnection`, `ConnectionHandle.waitEstablished`,
  `ConnectionHandle.waitClosed`, `ConnectionHandle.closeApplication`,
  `ConnectionHandle.observation`, `ConnectionHandle.shutdown`, `ServerHandle.close`,
  `ConnectionHandle.openStream`, `ConnectionHandle.acceptStream`, `StreamHandle.read`,
  `StreamHandle.write`, `StreamHandle.flush`, `StreamHandle.finish`, `StreamHandle.reset`,
  `StreamHandle.stopSending`, `StreamHandle.closed`, and `DriverError.idleTimeout` equality
  and representation over real loopback UDP/TLS with `LeanIn.Runtime.HarnessClock` and
  runtime credentials.
- **Observable outcome**: `contract/drv-st-cause1` contains two cases. In the idle-timeout case,
  on a settled pair with negotiated idle timeout 2000 ms and one flushed and accepted client
  bidirectional stream whose seed payload has been consumed, parked `StreamHandle.read 8`
  calls on the client and server stream handles wait while the harness clock advances from
  quiet states to the idle deadline; both parked reads resolve exactly
  `.error .idleTimeout`. Every `write`, `flush`, `finish`, `reset`, `stopSending`, and `read`
  on both client and server stream handles resolves exactly `.error .idleTimeout`, both
  handles report `closed == true`, both observations report `status == .closed` with
  `closeInfo.source == .idleTimeout`, `ConnectionHandle.shutdown` and `ServerHandle.close`
  resolve `.ok ()`, and `HarnessClock.pending` is zero. `reprStr` of
  `DriverError.idleTimeout` is `"DriverError.idleTimeout"` and
  `.idleTimeout == .idleTimeout`. The peer-close control case establishes its own fresh
  settled pair, parks a client stream read, and closes the connection by server
  `closeApplication 0x42 "bye"`; the parked read resolves exactly
  `.error (.engine .connectionClosed)`, a stream `write` refuses exactly
  `.error (.engine .connectionClosed)` and never `.idleTimeout`, the client observation
  reports `.closed` with exact peer close info
  `{ errorCode := 0x42, frameType := none, reason := "bye", source := .peer }`, and teardown
  resolves `.ok ()` with no harness timers remaining.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-cause1'
  ```

### ST2

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-cancel1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.acceptConnection`, `ConnectionHandle.waitEstablished`,
  `ConnectionHandle.openStream`, `ConnectionHandle.acceptStream`, `StreamHandle.read?`,
  `StreamHandle.read`, `StreamHandle.write`, `StreamHandle.flush`, `StreamHandle.finish`,
  `StreamHandle.closed`, `ConnectionHandle.shutdown`, `ServerHandle.close`,
  `ConnectionHandle.observation`, real `LeanIn.Runtime.Hooks`, `HarnessClock` clock, and a
  deterministic `LeanIn.Task.Task Unit` stop constructed from `Task.Join.new` and
  `Task.Cancel.new` and fired with `Task.Task.cancel` over real loopback UDP/TLS.
- **Observable outcome**: `contract/drv-st-cancel1` ST2 establishes a settled pair with a
  flushed and accepted client bidirectional stream whose seed payload is consumed, then parks
  `StreamHandle.read?` on the server stream handle with maxBytes 8, fresh `Hooks`, clock, stop
  task, and `deadline := none`. After two owner-lane `waitEstablished` turn barriers the stop
  task is fired; the parked read resolves exactly `.error .cancelled`, the stream handle stays
  open (`closed == false`), no hooks registrations remain, both connections remain
  `.established`, and the peer then writes and finishes a named payload that a subsequent
  bounded server read receives exactly, in order, with a single FIN and no consumed prefix.
  Teardown resolves `.ok ()` and no harness timers remain.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-cancel1'
  ```

### ST3

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-cancel1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: the same public driver, stream, `StreamHandle.read?`, `Hooks`, `HarnessClock`,
  and deterministic stop-task boundary as ST2, with an explicit deadline
  `some (Std.Time.Millisecond.Offset.ofNat 100)`.
- **Observable outcome**: ST3 parks `StreamHandle.read?` on a server stream handle with
  maxBytes 8, fresh `Hooks`, clock, an unfired stop task, and the 100 ms deadline; after
  owner-lane turn barriers the harness clock is advanced to the armed deadline and the call
  resolves exactly `.error .deadline` while the stream handle stays open and no hooks
  registrations remain. The peer then writes and finishes a named payload that a subsequent
  server read receives exactly with a single FIN. A positive control on the reverse direction
  of the same stream, with the server's named payload already flushed and finished and client
  observation settled after receiving the datagram, calls `read?` with a never-fired stop and
  `deadline := none` and returns exactly `.ok (.data "pong" true)` with no hooks registrations
  remaining; both connections remain `.established` until teardown, which resolves `.ok ()`
  with no harness timers remaining.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-cancel1'
  ```

### ST4

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-admission1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `QuicDriver.Server.start` with `serverConfigWithLimits` granting one
  client-initiated bidirectional stream (`initialMaxStreamsBidi := 1`),
  `QuicDriver.Client.start`, `ServerHandle.acceptConnection`,
  `ConnectionHandle.waitEstablished`, `ConnectionHandle.openStream`,
  `ConnectionHandle.closeApplication`, `ConnectionHandle.waitClosed`,
  `ConnectionHandle.observation`, `ConnectionHandle.shutdown`, `ServerHandle.close`,
  `StreamHandle.streamId`/`kind`, and `HarnessClock` over real loopback UDP/TLS.
- **Observable outcome**: on a settled pair with server `maxStreamsBidi = 1`, the first client
  `openStream .bidi` resolves `.ok` with client-bidi class bits and stream index 0; a second
  client `openStream .bidi` is spawned and given two owner-lane turn barriers, then the server
  issues `closeApplication 0x42 "bye"` and the client is driven to `.closed` on the harness
  clock. The parked second open resolves exactly `.error (.engine .connectionClosed)` and not
  `.error (.engine (.stream .streamLimitExceeded))`; the client observation reports
  `status == .closed` with exact peer close info
  `{ errorCode := 0x42, frameType := none, reason := "bye", source := .peer }`; teardown
  resolves `.ok ()` and no harness timers remain.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-admission1'
  ```

### ST5

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-admission1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public client configuration `ClientConfig.maxPendingOpens := 1` over
  loopback `Client.start`/`Server.start` with `serverConfigWithLimits` granting
  `maxStreamsBidi = 1`, `ConnectionHandle.openStream`,
  `ConnectionHandle.observation` fields `pendingStreamOpens`,
  `peerStreamCreditBidi`, and `peerStreamCreditUni`, `ConnectionHandle.closeApplication`,
  `ConnectionHandle.waitClosed`, `ConnectionHandle.shutdown`, `ServerHandle.close`,
  `DriverError.admissionFull`, and `HarnessClock`.
- **Observable outcome**: on a settled pair with server `maxStreamsBidi = 1` and client
  `maxPendingOpens = 1`, after the first client bidi open the observation reports
  `pendingStreamOpens == 0`; a spawned second bidi open parks across two owner-lane turn
  barriers, and the observation before the third call reports
  `pendingStreamOpens == 1` and `peerStreamCreditBidi == some 0`. The third `openStream .bidi`
  resolves exactly `.error .admissionFull`, leaving `pendingStreamOpens == 1` and
  `peerStreamCreditBidi == some 0`. After server `closeApplication 0x42 "bye"` and driving the
  client to `.closed`, the parked second open resolves exactly
  `.error (.engine .connectionClosed)`, the observation reports `pendingStreamOpens == 0` and
  status `.closed`, teardown resolves `.ok ()`, and no harness timers remain.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-admission1'
  ```

### ST6

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-admission1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `Client.start` against a closed loopback server address,
  `Server.start`, `ServerHandle.close`, `ServerHandle.acceptConnection`,
  `ConnectionHandle.openStream`, `ConnectionHandle.waitEstablished`,
  `ConnectionHandle.closeApplication`, `ConnectionHandle.waitClosed`,
  `ConnectionHandle.observation` fields `peerStreamCreditBidi`, `peerStreamCreditUni`, and
  `pendingStreamOpens`, `ConnectionHandle.shutdown`, `serverConfigWithLimits`, and
  `HarnessClock` over real loopback UDP/TLS.
- **Observable outcome**: `contract/drv-st-admission1` ST6 has two cases. On a fresh client
  whose loopback server was closed before client start with the harness clock unadvanced,
  observation reports
  `peerStreamCreditBidi == none`, `peerStreamCreditUni == none`, and
  `pendingStreamOpens == 0`; `openStream .bidi` returns exactly
  `.error (.engine (.stream .streamLimitExceeded))` immediately and leaves the observation
  unchanged; client shutdown resolves `.ok ()` with no harness timers remaining. On a settled
  pair with server `maxStreamsBidi = 1` and `initialMaxStreamsUni = 4` (client defaults 4 bidi
  and 4 uni), the client observation reports `some 1` bidi, `some 4` uni, and pending 0, and
  the server observation reports its remaining credit `some 4` bidi and `some 4` uni with
  pending 0. After one client bidi open, the client reports `some 0` bidi, `some 4` uni, and
  pending 0. With a second client bidi open spawned across two owner-lane turn barriers, the
  client reports `pendingStreamOpens == 1` and `peerStreamCreditBidi == some 0`. The
  established-pair case is separate from the pre-TP case. After server
  `closeApplication 0x42 "bye"` and driving the client to `.closed`, the parked open resolves
  exactly `.error (.engine .connectionClosed)`, client observation reports
  `pendingStreamOpens == 0` and status `.closed`, teardown resolves `.ok ()`, and no harness
  timers remain.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-admission1'
  ```

### ST7

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-cancel1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `ConnectionHandle.openStream?` with explicit `(hooks, clock, stop,
  deadline)`, `ConnectionHandle.openStream`, `ConnectionHandle.acceptStream`,
  `ConnectionHandle.observation` (`pendingStreamOpens`, `peerStreamCreditBidi`,
  `peerStreamCreditUni`), `StreamHandle.write`/`flush`/`finish`/`read`/`closed`,
  `ConnectionHandle.waitEstablished`, `ConnectionHandle.shutdown`, `ServerHandle.close`,
  server limits `maxStreamsBidi = 1`, client `maxPendingOpens := 2`, `Hooks`, and
  `HarnessClock`.
- **Observable outcome**: on a settled pair with server `maxStreamsBidi = 1` and client
  `maxPendingOpens = 2`, the first client bidi open has client-bidi class bits and index 0,
  leaving `pendingStreamOpens == 0` and `peerStreamCreditBidi == some 0`. A deadline
  `openStream?` with deadline 100 ms parks one pending open, and advancing the harness clock
  resolves it to exactly `.error .deadline`, after which `pendingStreamOpens == 0` and
  `peerStreamCreditBidi == some 0` with no hooks registrations remaining. A second
  `openStream?` with a fresh stop and `deadline := none` parks and reports
  `pendingStreamOpens == 1`; firing the stop resolves it to exactly `.error .cancelled`,
  leaving `pendingStreamOpens == 0`, `peerStreamCreditBidi == some 0`, and no hooks
  registrations remaining. On the server connection, an admitted `openStream? .bidi` with
  unfired stop and `deadline := none` resolves `.ok` for a stream handle whose late stop fire
  leaves it open; server observation decrements `peerStreamCreditBidi` from `some 4` to
  `some 3` while `peerStreamCreditUni` stays `some 4` and `pendingStreamOpens` is 0, no hooks
  registrations remain, and the admitted handle writes, flushes, and finishes a named payload
  that the client accepts and reads exactly with a single FIN. Teardown resolves `.ok ()` and
  no harness timers remain.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-cancel1'
  ```

### ST8

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-backpressure1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `Server.start`/`Client.start` with
  `ClientConfig.maxSendBufferBytes` and `ServerConfig.maxSendBufferBytes` configured to 8 and
  a second default-config pair (bound 16384), `ConnectionHandle.openStream`/`acceptStream`/
  `observation`/`shutdown`, `ServerHandle.acceptConnection`/`close`, `StreamHandle.write`/
  `flush`/`finish`/`close`/`read`/`closed`/`streamId`, `DriverError.sendBufferLimitExceeded`,
  `DriverError.handleClosed`, and `HarnessClock` over real loopback UDP/TLS.
- **Observable outcome**: `contract/drv-st-backpressure1` contains two cases. The bound-8
  case starts from a settled bound-8 pair: (1) On a client bidi stream, `write "abcdef"`
  succeeds, a 9-byte `write` is refused exactly `.error .sendBufferLimitExceeded`, `write
  "gh"` succeeds, and after `flush`/`finish` the server accepts and reads exactly the eight
  bytes `"abcdefgh"` with a single FIN and no refused bytes. (2) On a second client bidi
  stream, `write` of exactly 8 bytes fills the bound and a spawned 1-byte `write` parks; after
  two turn barriers `StreamHandle.close` resolves `.ok ()`, the handle reports
  `closed == true`, the parked write resolves exactly `.error .handleClosed`, and the local
  release sends no additional datagram or bytes. (3) On a server bidi stream, a 9-byte
  `write` is refused `.error .sendBufferLimitExceeded` and a 2-byte `write` after `flush`/
  `finish` is read exactly by the accepted client stream with a single FIN. (4) On a third
  client bidi stream, `write` of 4 bytes succeeds and a spawned 5-byte `write` parks; after
  turn barriers `flush` succeeds, the parked write resolves `.ok ()`, `flush`/`finish` deliver
  the ordered 9-byte payload `"abcdefghi"` with a single FIN to the accepted server stream.
  (5) The separate default-bound case establishes its own settled default pair and writes a
  16385-byte buffer refused exactly `.error .sendBufferLimitExceeded`, then a 1-byte `write`
  that succeeds and is accepted and read by the server as exactly `"z"` with a single FIN.
  The bound pair's client and server observations stay `.established` until its teardown; the
  default pair's observations stay `.established` until its teardown; all shutdowns and server
  closes resolve `.ok ()`, and no harness timers remain after either teardown.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-backpressure1'
  ```

### ST9

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-views1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `QuicDriver.readView`/`QuicDriver.writeView` values of type
  `LeanIn.Net.ConnectedStream DriverError StreamHandle`, `LeanIn.Net.ConnectedStream.finish?`/
  `finish`, `LeanIn.Net.BufReader.create`/`read`, `LeanIn.Net.BufferedWriter.new`/`write`/
  `flush`/`finish`/`close`, `ConnectionHandle.openStream`/`acceptStream`/`observation`/
  `waitEstablished`, `StreamHandle.write`/`flush`/`finish`/`close`/`reset`/`read`/`closed`/
  `streamId`, and the `ConnectedStream.recv?`/`recvUntil?` record fields over real loopback
  UDP/TLS with `HarnessClock`.
- **Observable outcome**: on a settled pair, the capability shape is
  `readView.finish?.isNone == true`, `writeView.finish?.isSome == true`, and
  `ConnectedStream.finish readView` resolves `.error .unsupported` (typed `FinishError`).
  On stream 2, `readView.write` resolves `.error .wrongDirection` (typed
  `Except DriverError Nat`), `writeView.read` resolves `.error .wrongDirection` (typed
  `Except DriverError (Option ByteArray)`), `readView.flush` and `readView.close` resolve
  `.ok ()`, a following `readView.read` resolves `.error .handleClosed`,
  `StreamHandle.closed == true`, local read-view close adds no datagram or bytes and leaves
  the connection `.established`; `readView.recv?` is `some`, `writeView.recv?` is `none`,
  and both `recvUntil?` fields are `none`. On stream 1, a client `BufferedWriter` whose
  threshold holds the whole named payload below threshold writes named chunks (`views-ex`,
  `act-pay`, `load`) whose every `write` returns its exact length, then `BufferedWriter.finish`
  drains the buffered tail, flushes and sends write-half FIN resolving `.ok ()`; the server
  `BufReader.read` returns exactly `views-exact-payload` and then `none` at FIN. The server
  writer writes the reply chunks (`views-`, `exact-re`, `ply`), flushes and finishes
  (`.ok ()`), and the client reader returns exactly `views-exact-reply` and then `none`. On
  stream 3, direct `writeView.write`/`flush` deliver the payload read by the peer without FIN;
  after settling, `writeView.close` resolves `.ok ()`, `StreamHandle.closed == true`, no
  additional datagram or bytes are sent, and the connection stays `.established`; later
  `ConnectedStream.finish writeView` refuses `.error (.stream .handleClosed)`,
  `writeView.write` refuses `.error .handleClosed`, and `readView.read` refuses
  `.error .handleClosed`. On stream 4, `BufferedWriter.write`/`flush` deliver the payload
  read by the peer without FIN; after settling, `BufferedWriter.close` resolves `.ok ()`,
  `StreamHandle.closed == true`, sends no additional datagram or bytes and leaves the
  connection `.established`; later `ConnectedStream.finish`/`writeView.write`/`readView.read`
  refuse the same typed errors. On a second pair, stream 5's first direct
  `ConnectedStream.finish writeView` resolves `.ok ()` leaving the handle open, the peer
  reads the exact payload and `none` at FIN, a repeated direct finish resolves `.ok ()` and
  sends no additional datagram or byte across a bounded turn, and the peer's following read
  is still EOF. Stream 6 finishes then `writeView.close`s and its repeated finish refuses
  `.error (.stream .handleClosed)`; stream 7 finishes then observes a server reset across
  bounded turns and its repeated finish refuses `.error (.stream (.streamReset resetCode))`
  sending no additional datagram or byte; stream 8 finishes then `StreamHandle.close`s and
  its repeated finish refuses `.error (.stream .handleClosed)`. Teardown of both pairs
  resolves `.ok ()` and no harness timers remain.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-views1'
  ```

### ST10

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-views1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: `LeanIn.Net.BufReader.read?` over `BufReader.create (readView handle)` using the
  view's `recv?` field, with explicit `Hooks`, `HarnessClock` clock, deterministic stop task,
  and optional deadline, plus `StreamHandle.write`/`finish`/`closed` and loopback UDP/TLS.
- **Observable outcome**: on a settled pair with two accepted bidi streams and a server
  `BufReader` over each read view: (1) a `read?` parked with a fresh stop resolves exactly
  `.ok none` after firing the stop, leaves the handle open and has no hooks registrations
  remaining; after the client writes `views-payload-a` and finishes, a later `read?` returns
  exactly `.ok (some (some "views-payload-a"))` and a following `read?` returns exactly
  `.ok (some none)` at FIN. (2) a `read?` with a never-fired stop and 100 ms deadline, after
  the harness clock advances to the armed timer, resolves exactly `.error .deadline`, leaves
  the handle open with no hooks pending; after the client writes `views-payload-b` and
  finishes, `BufReader.read` returns exactly `.ok (some "views-payload-b")`. (3) a final
  never-fired-stop `read?` control over the finished stream returns exactly `.ok (some none)`.
  Connections remain `.established`, teardown resolves `.ok ()`, and no harness timers remain.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-views1'
  ```

### ST11

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-views1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: `readView`/`writeView` over `BufReader`/`BufferedWriter`,
  `StreamHandle.openStream`/`acceptStream`/`reset`/`stopSending`, and named error codes over
  real loopback UDP/TLS with `HarnessClock`.
- **Observable outcome**: on stream A, server `StreamHandle.reset resetCode` (0x1337) resolves
  `.ok ()`, client `BufReader.read` and a fresh `read?` each resolve exactly
  `.error (.streamReset resetCode)`, and client `BufferedWriter.write` resolves as a terminal
  writer failure carrying exactly `.stream (.streamReset resetCode)`, with following `write`
  and `flush` reporting the same stored carrier failure without touching the carrier. On
  stream B, server writes/flushes/finishes response data+FIN before `StreamHandle.stopSending
  stopCode` (0x2448) resolves `.ok ()`; after deterministic receive barriers client
  `BufReader.read` returns the exact response bytes (never `.streamStopped`) and EOF `none`,
  while client `BufferedWriter.write` refuses with directional `.stream (.streamStopped
  stopCode)`. All four stream handles remain open, both connections remain `.established`, no
  hooks registrations remain, teardown resolves `.ok ()`, and no harness timers remain.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-views1'
  ```

### ST12

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-views1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: `readView`/`BufReader.create`/`read`, `ConnectionHandle.openStream`/
  `acceptStream`/`closeApplication`/`waitClosed`/`waitEstablished`/`observation`, and the
  loopback UDP/TLS pair on `HarnessClock`.
- **Observable outcome**: after a client bidi stream is accepted and its setup byte consumed,
  the server issues `closeApplication 0x42 "bye"` (resolving `.ok ()`) and the client is
  driven to `.closed` on the harness clock; the server's `BufReader.read` resolves exactly
  `.error (.engine .connectionClosed)` (never `.idleTimeout`), and the client observation
  reports `status == .closed` with exact peer close info
  `{ errorCode := 0x42, frameType := none, reason := "bye", source := .peer }`. Teardown
  resolves `.ok ()` and no harness timers remain.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-views1'
  ```

### ST13

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-views1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: `readView`/`BufReader.create`/`read`, `ConnectionHandle.openStream`/
  `acceptStream`/`waitEstablished`/`observation`, `HarnessClock`, and the negotiated
  `idleMs = 2000` loopback UDP/TLS pair.
- **Observable outcome**: on a quiet settled pair, advancing the harness clock from quiet
  states closes both endpoints with idle-timeout close information; the server's
  `BufReader.read` resolves exactly `.error .idleTimeout` (not `.engine .connectionClosed`),
  both observations report `status == .closed` with `closeInfo.source == .idleTimeout`,
  teardown resolves `.ok ()`, and `HarnessClock.pending == 0`.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-views1'
  ```

### ST14

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-admission2`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: base-existing public `Server.start` with server limits (`maxStreamsBidi = 1`,
  `initialMaxStreamsUni = 4`), `ConnectionHandle.openStream`/`closeApplication`/`waitClosed`/
  `waitEstablished`/`observation`, `StreamHandle.kind`/`streamId`, `ServerHandle.close`, and
  `HarnessClock` over real loopback UDP/TLS.
- **Observable outcome**: on a settled pair with server `maxStreamsBidi = 1` and
  `initialMaxStreamsUni = 4`, the first client bidi open has kind `.bidi`, client-bidi class
  bits, and index 0. A spawned second bidi open parks (bidi credit exhausted), then a spawned
  uni open with available uni credit must also park behind the single FIFO head rather than
  bypass it; after the server issues `closeApplication 0x42 "bye"` and the client is driven to
  `.closed` on the harness clock, both spawned opens resolve exactly
  `.error (.engine .connectionClosed)` (never `.ok handle`), the client observation reports
  `status == .closed` with exact peer close info
  `{ errorCode := 0x42, frameType := none, reason := "bye", source := .peer }`, teardown
  resolves `.ok ()`, and no harness timers remain. Reachability is `red` on the plain base
  (base resolves the second bidi open immediately with `.engine (.stream .streamLimitExceeded)`
  and the uni open with `.ok handle`).
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-admission2'
  ```

### ST15

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-admission2`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `ConnectionHandle.openStream?` with explicit `(hooks, clock, stop,
  deadline)`, `ConnectionHandle.openStream`/`acceptStream`/`observation` fields
  `pendingStreamOpens`, `peerStreamCreditBidi`, `peerStreamCreditUni`, `StreamHandle.write`/
  `finish`/`kind`/`streamId`, `Hooks`, stop task, `HarnessClock`, and server limits
  `maxStreamsBidi = 1`, `initialMaxStreamsUni = 4`, client `maxPendingOpens := 2`.
- **Observable outcome**: after the first client bidi open leaves `pendingStreamOpens == 0`,
  `peerStreamCreditBidi == some 0`, `peerStreamCreditUni == some 4`, a parked `openStream? .bidi`
  gives `pendingStreamOpens == 1` and a queued `openStream .uni` behind it gives
  `pendingStreamOpens == 2` with both credits unchanged. Firing the stop withdraws the parked
  bidi head: `openStream?` resolves exactly `.error .cancelled`, the queued uni open resolves
  `.ok uniHandle` with kind `.uni`, `pendingStreamOpens == 0`, `peerStreamCreditBidi == some 0`,
  `peerStreamCreditUni == some 3`, and `Hooks.pending == 0`. The admitted uni handle writes and
  finishes a named payload that the server accepts and reads exactly with a single FIN, and
  the client uni credit remains `some 3`. Teardown resolves `.ok ()` and no harness timers
  remain.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-admission2'
  ```

### ST16

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-errors1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `QuicDriver.DriverError` values and its public `BEq`/`Repr` instances via
  `reprStr` and `==` in pure `CheckGroup.cases` (no `runScenario` or IO).
- **Observable outcome**: `reprStr` of each new nullary constructor equals exactly
  `"DriverError.cancelled"`, `"DriverError.deadline"`, `"DriverError.idleTimeout"`,
  `"DriverError.admissionFull"`, `"DriverError.sendBufferLimitExceeded"`, and
  `"DriverError.wrongDirection"`; each compares equal to itself; all 15 distinct pairs among
  the six compare false in both `BEq` directions with the directions agreeing; each new
  constructor compares false against `.handleClosed` and `.engine .connectionClosed` in both
  directions; existing `.handleClosed`, `.streamClosed`, `.wrongLane` and `.engine
  .connectionClosed` retain their exact `reprStr`/equality behavior as a control in the same
  group.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-errors1'
  ```

### ST17

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-machine1`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: a compiled LeanIn `async def` whose carried first parameter's declared type is
  exactly `LeanIn.Runtime.PinnedConn`, run through `Runtime.connectPinned` via
  `(Runtime.PinnedConn.route pc).run`, driving the server-side QUIC stream handle through
  `BufReader.read`/`read?` and `BufferedWriter.write`/`flush`/`finish` over
  `QuicDriver.readView`/`writeView` through `LeanIn.Async.awaitOp push`; a scenario-spawned
  client peer task concurrently driving the client-side handle through the opposite-direction
  views (`BufferedWriter.write`/`flush`/`finish`, `BufReader.read?`, `StreamHandle.reset`) over
  the same real loopback QUIC pair; a real loopback `PinnedConn` obtained from a local loopback
  TCP peer served by `Runtime.serveGroupCarriers` on a separate executor
  (`Runtime.loopback 0`, one carrier, `(some 1)` accept count, announced address), and a real
  loopback QUIC pair on `HarnessClock` with fresh `Hooks` and a never-fired stop task.
- **Observable outcome**: inside the compiled pinned body, server `BufReader.read` returns
  exactly `some "machine-request-payload"` and a following `read 1` returns `none` at the
  peer’s write-half FIN delivered via `BufferedWriter.finish`; server `BufferedWriter.write`
  returns exact reply chunk lengths (`machine-`, `reply-`, `payload`), `flush` resolves
  `.ok ()`, and `BufferedWriter.finish` resolves `.ok ()` (never `.unsupported`); concurrently
  the client peer task’s `BufferedWriter.write` returns exact request chunk lengths
  (`machine-`, `request-`, `payload`), its `flush` resolves `.ok ()`, and its
  `BufferedWriter.finish` resolves `.ok ()`, and its `BufReader.read?` (hooks, clock,
  never-fired stop, `deadline := none`) returns exactly
  `.ok (some (some "machine-reply-payload"))` and a following `read?` returns exactly
  `.ok (some none)` at the machine’s write-half FIN; the peer’s
  `StreamHandle.reset resetCode` (0x3579) resolves `.ok ()` and the machine’s server
  `BufReader.read?` resolves exactly `.error (.streamReset resetCode)`. The episode returns
  `PinnedBodyExit.done` with the recorded results, no hooks registrations remain, teardown
  resolves `.ok ()`, and `HarnessClock.pending == 0`. Only loopback UDP/TCP and the harness
  clock are reached.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-machine1'
  ```

### PKG1

- **Actor**: repository verifier invoking `bash packages/quic-driver/tests/contract-package.sh`
  from the repository root.
- **Boundary**: `packages/quic-driver/{lakefile.lean,lean-toolchain,lake-manifest.json,QuicDriver.lean,QuicDriver/…,check/…,tests/…}`,
  the three tracked fixture bundles under `packages/quic-driver/tests/fixtures/`, and the
  fresh temporary tree boundary `cd packages/quic-driver && lake build && lake exe
  quic-driver-check` under `nix develop --offline` with all three git URLs rewritten to
  local `file://` bare repositories.
- **Observable outcome**: the script resolves the repository root from its own path, changes
  to that root, exits nonzero on any mismatch, and prints `ok   PKG1:` only when every check
  passes: required files exist (`packages/quic-driver/lakefile.lean`, `lean-toolchain`,
  `lake-manifest.json`, `QuicDriver.lean`, `QuicDriver/Types.lean`, `QuicDriver/Bridge.lean`,
  `QuicDriver/Loop.lean`, `QuicDriver/Carrier.lean`, `check/QuicDriverCheck.lean`,
  `check/QuicDriverCheckSupport.lean`, `check/Main.lean`,
  `check/QuicDriverCheck/Contracts.lean`, at least one
  `check/QuicDriverCheck/Contracts/*.lean` module, `tests/driver-check.sh`,
  `tests/driver-contract.md`, `tests/contract-package.sh`,
  `tests/contract-root-ffi-free.sh`, and the three fixture bundles
  `sc-crypto-lean-v0.2.0.bundle`, `sc-tls-lean-v0.9.0.bundle`, and
  `leanin-v0.34.1.bundle`); package `lean-toolchain` is byte-identical to root `lean-toolchain`
  and equals `leanprover/lean4:v4.35.0`; package `lakefile.lean` sets `fixedToolchain := true`
  and `precompileImports := true`, has exact require lines `require quic from "../.."`,
  `require «quic-crypto» from "../quic-crypto"`, `require «leanin-quic» from "../leanin-quic"`,
  and `require «quic-tls» from "../quic-tls"`, declares `lean_lib QuicDriver` and
  `lean_exe «quic-driver-check»`, sets `moreLinkArgs := #["-lssl", "-lcrypto", "-luv"]` in
  the executable block, and does not name `openssl` in `moreLinkObjs` (a temporary probe
  confirms the `moreLinkObjs`/`openssl` pipeline flags a matching probe file);
  `lake-manifest.json` parses with four direct path entries (`quic` `../..`,
  `«quic-crypto»` `../quic-crypto`, `«leanin-quic»` `../leanin-quic`, `«quic-tls»`
  `../quic-tls`, each `inherited: false` and `copy: false`), one inherited path entry
  `«leanin-core»` (`dir: ".lake/packages/leanin/leanin-core"`, `inherited: true`,
  `copy: false`, `configFile: "lakefile.lean"`, with no cross-package cache path), and
  exactly three transitive git entries `inherited: true` with exact URLs, subdirectories
  (`packages/sc-crypto-ffi` for `«sc-crypto-ffi»`, `None` for `tls` and `leanin`), input
  revs, and revisions: `«sc-crypto-ffi»`
  (`https://github.com/scidonia/sc-crypto-lean.git`, `v0.2.0`,
  `8541e02454cc9202f4bc681607d2ef726efc6662`), `tls`
  (`https://github.com/scidonia/sc-tls-lean.git`, `v0.9.0`,
  `d6496a88f9a08288b9fb418a40144095175deb86`), and `leanin`
  (`https://github.com/scidonia/leanin.git`, `v0.34.1`,
  `8fd028ee28d00368e40c2fcfad1c31258f4ef099`); the fixture bundles
  `sc-crypto-lean-v0.2.0.bundle`, `sc-tls-lean-v0.9.0.bundle`, and
  `leanin-v0.34.1.bundle` exist and are non-empty, explicit `-e` controls confirm the
  bundle-existence detector reports the present `leanin-v0.34.1.bundle` and
  `sc-tls-lean-v0.9.0.bundle`, and the superseded `leanin-v0.29.0.bundle`,
  `leanin-v0.28.1.bundle`, `leanin-v0.27.0.bundle`, `leanin-v0.30.0.bundle`, and
  `sc-tls-lean-v0.8.0.bundle` are absent; three temporary bare repositories are created from
  the bundles: the `sc-crypto-ffi`, `tls`, and `leanin` repositories pass `git bundle verify`,
  list the expected refs, fetch the tag, point `HEAD` at `refs/heads/main`, and verify the
  tag peel and `refs/heads/main` equal the pinned commits; the `leanin` bundle lists
  `8fd028ee28d00368e40c2fcfad1c31258f4ef099 refs/tags/v0.34.1`, has lightweight tag object
  type `commit`, and its tree contains `leanin-core` and `leanin-core/lakefile.lean`; the
  `tls` bundle lists annotated tag object
  `784ccd30a9c99d6d81b90dce89d148e4ee5d7503` at `refs/tags/v0.9.0` and
  `d6496a88f9a08288b9fb418a40144095175deb86` at `refs/heads/main`, fetches both refs, checks
  `refs/tags/v0.9.0` `cat-file -t` is `tag`, resolves to the tag object, peels to
  `d6496a88f9a08288b9fb418a40144095175deb86`, and checks `refs/heads/main` equals that
  commit; a fresh temporary copy of the worktree excludes `.git` and `.lake` at every depth,
  is byte-identical to the worktree files (excluding `.git`/`.lake`), contains byte-identical
  copies of the three fixture bundles and `tests/contract-package.sh`, contains none of the
  five superseded bundles, and contains no `.git` or `.lake` path (temporary probe `.git` and
  `.lake` directories confirm the find expression reports them); under `GIT_CONFIG_COUNT=3`
  with each git URL rewritten via `GIT_CONFIG_KEY_n`/`GIT_CONFIG_VALUE_n` to `file://<bare>`,
  plus `GIT_CONFIG_GLOBAL=/dev/null`, `GIT_CONFIG_NOSYSTEM=1`, `GIT_ALLOW_PROTOCOL=file`, and
  `GIT_TERMINAL_PROMPT=0`, positive controls resolve `git ls-remote <url> refs/heads/main`
  to each pinned revision (`8541e02454cc9202f4bc681607d2ef726efc6662`,
  `d6496a88f9a08288b9fb418a40144095175deb86`,
  `8fd028ee28d00368e40c2fcfad1c31258f4ef099`) and the negative control `git ls-remote
  https://example.invalid/quic-driver.git refs/heads/main` fails; fresh offline provisioning
  runs `lake build && lake exe quic-driver-check` (the build command is rejected if it
  invokes `lake update`, which would regenerate the cross-package cache path) and exits 0
  with output containing a line starting `ok   ` and a line starting `all checks passed (`;
  the fresh copy's materialized dependency checkouts at
  `packages/quic-driver/.lake/packages/{sc-crypto-ffi,leanin,tls}` have HEADs equal to the
  pinned revisions (`sc-crypto-ffi:8541e02454cc9202f4bc681607d2ef726efc6662`,
  `leanin:8fd028ee28d00368e40c2fcfad1c31258f4ef099`,
  `tls:d6496a88f9a08288b9fb418a40144095175deb86`) and the bundled `leanin-core` package is
  materialized at `packages/quic-driver/.lake/packages/leanin/leanin-core` with
  `lakefile.lean` and `LeanInCore.lean`, while `packages/quic-driver/lake-manifest.json`,
  `packages/leanin-quic/lake-manifest.json`, and `packages/quic-interop/lake-manifest.json`
  retain their exact bytes after the build; temporary directories and files are removed on
  exit. The fixture bundles are offline source fixtures for the exact pinned dependencies.
- **Focused command**:
  ```bash
  bash packages/quic-driver/tests/contract-package.sh
  ```

### FFI1

- **Actor**: repository verifier invoking
  `bash packages/quic-driver/tests/contract-root-ffi-free.sh` from the repository root.
- **Boundary**: combined root pure `Quic` package (`Quic/`, root `lakefile.lean` content,
  root `tests/`) and coexisting `packages/quic-driver` package; observed through file search,
  root `lakefile.lean` content assertions, required RT root path and registry assertions, an
  approved-path drift check over `Quic/` and `tests/` against base revision
  `f008299c0f551cf6ef21d23bfc34255e683d3a21` with a same-run control exercising the complete
  tracked+untracked inventory/filter path on temporary git repositories (tracked, untracked,
  and approved-inventory controls), and the root `lake build` and `lake exe
  quic-check` exit status.
- **Observable outcome**: the script resolves the repository root from its own path, changes
  to that root, exits nonzero on any mismatch, and prints `ok   FFI1:` only when every check
  passes: `packages/quic-driver/lakefile.lean` exists and references the runtime driver
  package (`quic-tls`), and `packages/quic-driver/QuicDriver/Types.lean` contains the
  runtime import marker `import QuicTls`/`import LeanIn`; `grep -rnE '^import
  (ScCrypto|LeanIn|Std\.Async|Tls(\.|$))|@\[extern' Quic tests lakefile.lean` produces no matches
  (exit 1); `grep -nE '^[[:space:]]*require|sc-crypto|sc-tls|quic-tls|quic-crypto|quic-driver'
  lakefile.lean` produces no matches (exit 1); affirmative controls in the same run find
  `import Tls.Handshake` in `packages/quic-tls/QuicTls/Adapter.lean`, find `structure
  Handshake (S : Type) where` at `Quic/Handshake.lean:64`, and match `@[extern` in a
  temporary probe file containing `@[extern "probe"]` created under `mktemp -d` and removed
  on exit; root `lakefile.lean` names `packages/leanin-quic`, its `packages/<name>` path-token
  census yields only `packages/leanin-quic` while the same detector reports `packages/probe-pkg`
  in a temporary probe file created under `mktemp -d` and removed on exit, and `lakefile.lean`
  still declares `package quic where`, `version := v!"0.1.0"`,
  `description := "A pure, FFI-free QUIC protocol core for Lean 4; the LeanIn carrier is the separate package leanin-quic."`,
  `keywords := #["quic", "transport", "leanin"]`, `license := "Apache-2.0"`,
  `licenseFiles := #["LICENSE", "NOTICE"]`, `fixedToolchain := true`, `lean_lib Quic`,
  `lean_lib QuicCheckSupport`, `lean_exe «quic-check» where`, `globs := #[.andSubmodules \`Quic]`,
  `globs := #[.submodules \`QuicCheck]`, `root := \`QuicCheck`, `srcDir := "tests"`,
  `supportInterpreter := true`, and `extraDepTargets := #[\`QuicCheckSupport]`; required RT root
  paths `Quic/Connection/Engine/Retry.lean`,
  `tests/QuicCheck/Vectors/ConnectionEngine/Retry.lean`, and
  `tests/QuicCheck/Contracts/ConnectionEngine/Retry.lean` exist as files while
  `tests/QuicCheck/Vectors/ConnectionEngine.lean` imports or names
  `QuicCheck.Vectors.ConnectionEngine.Retry` and
  `tests/QuicCheck/Contracts/ConnectionEngine.lean` imports or names
  `QuicCheck.Contracts.ConnectionEngine.Retry`; the approved-path drift check collects
  `git diff --name-only f008299c0f551cf6ef21d23bfc34255e683d3a21 -- Quic tests` and
  `git ls-files --others --exclude-standard -- Quic tests` and exits nonzero when any reported
  path fails the approved root-path shell case globs `Quic/Connection/Engine.lean`,
  `Quic/Connection/Engine/*`, `Quic/Error.lean`, `Quic/Proof/*`, `tests/QuicCheck/Vectors.lean`,
  `tests/QuicCheck/Contracts.lean`, `tests/QuicCheck/Vectors/*`, and
  `tests/QuicCheck/Contracts/*`, while an affirmative control in the same run accepts
  `Quic/Connection/Engine/Retry.lean` and rejects `Quic/Packet.lean` on probe path strings; the
  same-run inventory control exercises the complete tracked+untracked inventory/filter path
  through that shared drift function on temporary git repositories, with a tracked control
  staging `Quic/Packet.lean` that must be reported as drift, an untracked control leaving
  `Quic/Stray.lean` untracked that must be reported as drift, and an approved-inventory control
  staging `Quic/Connection/Engine/Retry.lean` that must report no violation;
  `nix develop "path:$ROOT" -c bash -c 'lake build && lake exe quic-check'` exits 0 and the
  temporary probe directory is removed on exit.
- **Focused command**:
  ```bash
  bash packages/quic-driver/tests/contract-root-ffi-free.sh
  ```

### LAPI1

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-api1'`.
- **Boundary**: public `QuicDriver` exports from `Turn.lean`/`Types.lean`/`Stream.lean`/`Loop.lean`, including `TurnWake`, `OpDeferCause`, `StreamOp`, `WriteAccepted`, `TakeDataResult`, `ConnectionSnapshot`, `StreamSnapshot`, `TurnContext` public `IO` accessor/operation signatures, the new `TurnEvent` constructors, `TurnConfig` bounds and defaults, `TurnBatch.wakes`/`readable`, `LiveTurnHook`, `SessionOptions.liveHook`, `TurnObservation` new fields, `ClientControl.requestTurn`/`requestTurnAt`, and `ConnectionHandle.requestTurn`/`requestTurnAt`.
- **Observable outcome**: compile/type probes bind every named public type, constructor, field, and signature, including `TurnContext` accessors and operations and `LiveTurnHook`; value and parsed checks confirm `TurnWake` and `OpDeferCause` values are constructible, distinct under `BEq`, and distinct under `Repr`; `StreamOp` variants construct and match their constructors with distinct `Repr` strings; `WriteAccepted` equality and inequality hold; `TakeDataResult` variants construct with exact `Repr` labels; `ConnectionSnapshot` and `StreamSnapshot` construct field-by-field with reflexive/inequal `BEq` and distinct `Repr`; every new `TurnEvent` constructor is constructible and comparable; `TurnConfig` defaults equal `64/16/64/65536/65536/128/64`; `TurnBatch` constructs with default and explicit `wakes := []` and `readable := []` and a matching owner lane; `TurnObservation` new fields default to `0/0/none/0`; and `SessionOptions` defaults `hook` and `liveHook` to `none`. No live hook invocation is asserted.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-api1'
  ```

### LAPI2

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-api1'`.
- **Boundary**: public `Client.startWithOptions`/`Client.start` and `SessionOptions` carrying both `hook := some pureHook` and `liveHook := some liveHook`, with a valid loopback bind configuration and a deliberately unusable bind configuration; and an owner-lane valid control with only `hook := some pureHook` and `liveHook := none` over real loopback UDP and TLS 1.3 with `HarnessClock` and runtime credentials.
- **Observable outcome**: on the scenario owner lane, `Client.startWithOptions` with both hooks resolves exactly `.error (.invalidConfiguration "hook and liveHook are mutually exclusive")` on both the valid and unusable bind configurations, produces no connection handle, and leaves no harness timers; the unusable configuration still returns the mutual-exclusion error rather than a transport or endpoint error or a started session. The valid pure-hook control starts, accepts the connection, reaches established status on both endpoints, and tears down with `.ok ()` client shutdown, server connection shutdown, and server close, leaving no harness timers.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-api1'
  ```

### LAPI3

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-api1'`.
- **Boundary**: public `Client.startWithOptions`, `Server.start`/`ServerHandle.acceptConnection`, `ConnectionHandle.requestTurn`/`requestTurnAt` (delegating to `ClientControl.requestTurn`/`requestTurnAt`), worker-1 and synthetic unbound lane probes, `ConnectionHandle.step`, `ConnectionHandle.observation`/`turnObservation`, and teardown over a settled loopback pair with `HarnessClock` and runtime credentials.
- **Observable outcome**: on a settled loopback pair, an owner-lane client `ConnectionHandle.step` still resolves an idle turn; from worker 1 and from an unbound context, both `ConnectionHandle.requestTurn` and `ConnectionHandle.requestTurnAt` resolve exactly `.error .wrongLane`, and `observation` and `turnObservation` remain equal before and after those attempts. On the owner lane, `ConnectionHandle.requestTurn client` and `ConnectionHandle.requestTurnAt client deadline` both resolve exactly `.ok ()` immediately with no clock advance and no harness timer arm or retire. On the server-accepted `ConnectionHandle`, both calls resolve exactly `.error (.invalidConfiguration ...)` with the server-handle refusal message. Client shutdown, server connection shutdown, and server close resolve `.ok ()`, and no harness timers remain. No assertion is made that `requestTurn` woke a parked actor or ran a live hook.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-api1'
  ```

### LIVET1

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-turn1'`.
- **Boundary**: public `Client.startWithOptions` with `SessionOptions.liveHook` over real loopback UDP/TLS, `ConnectionHandle` observation/`turnObservation`/`step`/`waitEstablished`/`shutdown`, `Server`/`ServerHandle`, `TurnBatch` fields, `TurnContext.connection`/`streamIds`/`streamSnapshot?`/`streamHandle?`/`requestTurn`/`requestTurnAt`, and `TurnObservation` live counters.
- **Observable outcome**: a live-hook client and server establish and settle; recorded hook invocations satisfy `liveHookInvocations == ownerTurns > 0`, with pure `hookInvocations == 0`; every batch names the scenario owner lane, carries the explicit harness clock time, has `deferred == []`, canonical deduplicated `wakes`, bounded events/readable, and at least one turn is driven by network traffic; the H3-shaped hook keeps an owner-lane table keyed by stream ids, reads connection and stream snapshots and `streamHandle?` for a known peer stream, records transitions on `streamOpened`/`streamReadable`/`streamClosed` hints, and calls `TurnContext.requestTurn` once without failing; after the hook returns, the captured call-scoped context yields the empty connection snapshot, `streamIds == []`, `streamSnapshot? == none`, `streamHandle? == none`, no-op request operations, and typed `.invalidConfiguration "turn context expired"` from a mutating operation; idle mailbox barriers leave `liveHookInvocations` and batches unchanged.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-turn1'
  ```

### LIVET2

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-turn1'`.
- **Boundary**: public `ConnectionHandle.requestTurn`/`requestTurnAt`, `TurnObservation`, live hook `TurnBatch.wakes`/`events`/`now`, and a retained actor parked in `Runtime.selectOwner` observed through a settled live-hook loopback pair with `HarnessClock` and runtime credentials.
- **Observable outcome**: on a settled live-hook pair, owner-lane `requestTurn` resolves `.ok ()` immediately and the following mailbox barrier completes; a recorded live batch carries `.appWake` with no synthetic protocol event, the harness clock's now, canonical deduplicated wakes, and repeated `requestTurn` never duplicates `.appWake` within a batch; `requestTurnAt client (now + 100)` first wakes an `.appWake` turn and after advancing `HarnessClock` to the deadline yields a `.timer` batch whose events contain `timerExpired` at that exact now with canonical wake order when both wakes combine; snapshots show a live `idleDeadline` beyond the timer turn and an armed engine timer; wrong-lane `requestTurn`/`requestTurnAt` resolve `.wrongLane` without invoking a hook or recording a batch; teardown resolves `.ok ()` with no harness timers remaining.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-turn1'
  ```

### LIVET3

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-turn1'`.
- **Boundary**: public `Server`/`ConnectionHandle.openStream`/`StreamHandle.write`/`flush`/`finish`/`acceptStream`/`read` driving peer-initiated bidirectional and unidirectional streams, live hook `TurnBatch` events and `readable`, `TurnContext.connection`/`streamIds`/`streamSnapshot?`/`streamHandle?`, and existing `ConnectionHandle.observation`/`StreamHandle`.
- **Observable outcome**: on a settled live-hook client, the server opens one bidirectional and one unidirectional stream and writes/flushes named payloads with FIN on the bidirectional stream; recorded client hook batches contain exactly one `.streamOpened sid kind` per peer stream with the correct identity and kind and no duplicates across later turns; `streamIds` includes both; each `StreamSnapshot` reports peer initiator, kind, buffer bound, receive availability, FIN on the finished stream, coherent send buffer/capacity, and `closed == false`; `streamReadable` hints appear for both streams and the `readable` summary includes both; `streamHandle?` returns stable handles matching both peer identities and kinds; `ConnectionHandle.acceptStream` returns handles over the same two peer streams; accepting and reading via existing `StreamHandle` delivers the exact payloads and a later hook snapshot reflects consumed receive state and delivered FIN; teardown resolves `.ok ()` with no harness timers.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-turn1'
  ```

### LIVET4

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-turn1'`.
- **Boundary**: public live-hook client against a server configured with small connection credit, per-stream credit, and `MAX_STREAMS`, existing `ConnectionHandle.openStream`/`observation`, `StreamHandle.write`/`flush`/`read`, `TurnBatch` credit/`MAX_STREAMS` events and `.credit` wake, `TurnContext.connection` and `TurnContext.streamSnapshot?`.
- **Observable outcome**: on a settled live-hook pair, the baseline snapshot matches the configured connection limit, `MAX_STREAMS` credit, and available slots and agrees with `ConnectionHandle.observation`; opening a bidirectional stream decreases `availableBidiSlots`/`peerStreamCreditBidi` by one and matches observation; writing/flushing a named payload records `streamCredit` and `connectionCredit` events with the `.credit` wake reflecting the accepted own-write decrease, with snapshot `sendCredit == peerMaxData - sent` and `writeCapacity` equal to the remaining per-stream credit; the server reads the exact payload and a later live turn records credit-increase events with the `.credit` wake and a snapshot whose increased credit and capacity match the events; the handshake `MAX_STREAMS` update is recorded with `.credit` wake and snapshot `MAX_STREAMS`/slot coherence holds; `TurnBatch.deferred == []` throughout; teardown resolves `.ok ()` with no harness timers.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-turn1'
  ```

### LIVET5

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-turn1'`.
- **Boundary**: public live-hook client, `TurnContext.closeApplication`/`closeTransport`, `TurnBatch` `connectionDraining`/`connectionStatus` events and `.connection` wake, `TurnContext.connection` close state, `Server`/peer close observation, `ConnectionHandle.waitClosed`/`observation`/`shutdown`, and teardown over real loopback UDP/TLS with `HarnessClock`.
- **Observable outcome**: in an application-close case and a transport-close case, a deterministic `.appWake` trigger runs the hook which calls `TurnContext.closeApplication` (or `closeTransport`) with a named code and reason and records `.ok ()`; snapshots before and after the call show established-to-closing/draining with the exact local close info; a later live turn carries the `.connection` wake with draining close info and snapshot `draining == true`; the peer `waitClosed` resolves `.ok ()` and records the exact peer close info; advancing the harness clock through the drain deadline closes the client with the exact local close info, `waitClosed` resolves `.ok ()`, and a later hook snapshot reports closed with that close info; opening a new stream after close is refused; teardown resolves `.ok ()` with no harness timers.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-turn1'
  ```

### LIVET6

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-turn1'`.
- **Boundary**: public live-hook client whose hook returns a typed `.error`, `TurnObservation` (`hookFailures`, `lastHookError`, `liveHookInvocations`, `ownerTurns`), `ConnectionHandle.waitClosed`/`waitEstablished`/`shutdown`/`observation`, pending stream accept/read waiters, and teardown over a real loopback pair with `HarnessClock`.
- **Observable outcome**: after a deterministic `.appWake` trigger returns the typed hook error, the hook ran exactly once more, `hookFailures == 1`, `lastHookError == some e`, `liveHookInvocations == ownerTurns` with exactly one new batch recorded; the hook is never invoked again and no further live batches are recorded across subsequent waits and teardown; `waitClosed`, `waitEstablished`, and `shutdown` resolve the exact typed error `e`; pending stream accept and read waiters fail with that typed error; connection and turn observations remain readable after failure and teardown; server-side teardown resolves `.ok ()`.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-turn1'
  ```

### LIVET7

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-turn1'`.
- **Boundary**: public live-hook client with `TurnConfig { maxEventsPerTurn := 1, maxPacketsPerTurn := 1, maxReadableStreamsPerTurn := 1 }` over a real loopback pair with `HarnessClock`, `TurnBatch` fields, `TurnObservation` live counters and high-water marks, `ConnectionHandle` observation/timers/ACK exchange, `StreamHandle` peer payload transfer, and `requestTurnAt`.
- **Observable outcome**: after establishment and settle with capped live turns, `liveHookInvocations == ownerTurns > 0` with pure `hookInvocations == 0`, every recorded batch has at most one event, one packet event, one readable stream, empty deferred, and canonical deduplicated wakes, and the observation high-water marks stay within the configured caps; an idle mailbox barrier increments neither counter nor batch count; with two peer streams holding readable data and `maxReadableStreamsPerTurn == 1`, consecutive live turns record singleton readable slices that rotate and visit both stream ids rather than starving one; client payload bytes reach the peer completely under `maxPacketsPerTurn == 1`; outbound traffic coalesces with `0 < coalescedEmissions <= ownerTurns`; a requested application deadline advanced on the harness clock yields a bounded `.timer` batch carrying `timerExpired` at the deadline; the peer exchange settles and teardown resolves `.ok ()` with no harness timers.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-turn1'
  ```

### LIVOP1

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-ops1'`.
- **Boundary**: public live-hook client/server pair with `Server` limits (`initialMaxStreamsBidi := 1`), `TurnContext.open`/`acceptStream`/`streamHandle?`/`streamIds`/`streamSnapshot?`, `ConnectionHandle.openStream`/`acceptStream`, public `StreamHandle` write/flush/finish/read, and the single owner-lane stream registry.
- **Observable outcome**: on a settled live-hook pair with server `MAX_STREAMS` bidi = 1, a hook turn's `TurnContext.open .bidi` returns `.ok sid1` with client-bidi class bits, `streamIds` contains `sid1`, and `streamHandle? sid1` returns a handle matching that id and `.bidi`; a second `TurnContext.open .bidi` after peer parameters are known returns `.deferred .streamLimit`, and `TurnContext.acceptStream` on an empty peer queue returns `.refused (.invalidConfiguration "no peer stream available to accept")`. A server-initiated peer stream produces a hook `streamOpened` event and a `streamHandle?` handle matching the peer id/kind; public `acceptStream` returns the same id/kind and public `read` returns the exact peer payload and FIN. Public `write`/`flush`/`finish` on the hook-opened handle deliver exact bytes and FIN to the server peer; a publicly opened stream buffered before a hook `streamHandle?` bridge still flushes its bytes through the same single `StreamLocal`/`StreamHandle`, proving no duplicate registry entry and no shadowing.
- **Reachability / Base observation**: `red` at `1b55e2aae4b78e53cfdf885dba76b59f3ff3e7de`. Base observation: scenario compiles and the hook runs; the own assertion that `TurnContext.open` returns `.ok sid` fails deterministically on `.refused (.invalidConfiguration "live stream operation open is not implemented in this slice")` before any S3-dependent wait. Detector-validity control: same-run pure-hook control invokes and existing `contract/drv-live-api1`/`contract/drv-live-turn1`/`contract/drv-streams1` are green on base.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-ops1'
  ```

### LIVOP2

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-ops1'`.
- **Boundary**: public live-hook client with small server per-stream send credit (`8`) and a small `TurnConfig.maxWriteBytesPerTurn` (`4`), hook `TurnContext.open`/`write`, `WriteAccepted`, `OpDeferCause`, public peer `StreamHandle.read`, and snapshot `finished`/`writeCapacity`/`sendBuffered`.
- **Observable outcome**: a 12-byte `TurnContext.write sid payload fin=true` under per-stream credit 8 returns `.ok { accepted := 8, finApplied := false }`, leaves the snapshot unfinished with zero local buffer, and a same-turn write at zero credit defers `.streamFlowControl`; the caller-retained 4-byte suffix is resubmitted with `fin=true` after the peer reads and returns `.ok { accepted := 4, finApplied := true }`, with the peer reconstructing the exact original payload once in order with one FIN and snapshot `finished == true`. Mutating the input `ByteArray` after partial acceptance does not alter delivered bytes; a full-size write with FIN returns `.ok { accepted := 4, finApplied := true }` and delivers FIN; empty writes with `fin=false` and `fin=true` return `.ok {0,false}` and `.ok {0,true}`, with snapshot unfinished then finished and one peer FIN. With `maxWriteBytesPerTurn := 4`, a write accepts 4 without FIN, a further write in that turn defers `.turnBudget` without accepting or FIN, and next-turn suffix resubmission delivers exact bytes and FIN.
- **Reachability / Base observation**: `red` at `1b55e2aae4b78e53cfdf885dba76b59f3ff3e7de`. Base observation: scenario compiles and the hook runs; the own assertion that the first `TurnContext.write` returns `.ok { accepted := 8, finApplied := false }` fails deterministically on `.refused (.invalidConfiguration "live stream operation write is not implemented in this slice")` before any wait for peer data. Detector-validity control: same-run pure-hook control and existing `contract/drv-live-turn1`/`contract/drv-flow1`/`contract/drv-session1` are green on base.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-ops1'
  ```

### LIVOP3

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-ops1'`.
- **Boundary**: public live-hook client, `TurnContext.writeOwned : ... → Array ByteArray → Bool → IO (StreamOp WriteAccepted)`, small credit/buffer limits, `DriverError.sendBufferLimitExceeded`, `OpDeferCause`, snapshot `writeCapacity`/`sendBuffered`/`finished`, and public peer `StreamHandle.read`.
- **Observable outcome**: `writeOwned sid #["ab","", "cde","f"] fin=true` returns `.ok { accepted := 6, finApplied := true }`, skips the empty chunk, leaves no residual buffer, marks the snapshot finished, does not mutate caller-held chunks, and delivers exact `"abcdef"` once with one FIN; empty chunks with `fin=false`/`fin=true` behave as `.ok {0,false}`/`.ok {0,true}` and deliver one FIN. A chunk total above `maxSendBufferBytes` refuses `.sendBufferLimitExceeded` without consuming chunks or wire bytes (a later write delivers only its own bytes); chunk totals above stream credit defer `.streamFlowControl` all-or-nothing and send zero bytes before a later fitting write; with `maxWriteBytesPerTurn := 3`, after one accepted byte a 3-byte `writeOwned` defers `.turnBudget`, retains its chunks, and the same chunks resubmit after budget reset delivering exact bytes and FIN once.
- **Reachability / Base observation**: `red` at `1b55e2aae4b78e53cfdf885dba76b59f3ff3e7de`. Base observation: scenario compiles and the hook runs; the own assertion that `writeOwned` returns `.ok { accepted := 6, finApplied := true }` fails deterministically on `.refused (.invalidConfiguration "live stream operation writeOwned is not implemented in this slice")` before any S3-dependent wait. Detector-validity control: same-run pure-hook control and existing `contract/drv-live-turn1`/`contract/drv-streams1`/`contract/drv-flow1` are green on base.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-ops1'
  ```

### LIVOP4

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-ops1'`.
- **Boundary**: public live-hook client with peer data/FIN/reset/STOP_SENDING and local-close scenarios, `TurnContext.takeData`, `TakeDataResult` (`data`/`fin`/`reset`/`stopped`/`closed`/`empty`), `StreamSnapshot` (`recvAvailable`/`finReceived`/`finDelivered`/`resetReceived`/`stopSendingReceived`/`closed`), `TurnConfig.maxDataBytesPerTurn`, and public `StreamHandle.close`/peer `StreamHandle.write`/`flush`/`finish`/`reset`/`stopSending`.
- **Observable outcome**: (a) `takeData maxBytes=0` on pending non-FIN data returns `.empty` and leaves `recvAvailable` unchanged; (b) bounded `takeData` returns owned-copy `.data bytes false` for a prefix decreasing `recvAvailable`, the next turn returns remaining data with FIN as `.data bytes true`, a later call returns `.empty`, and the snapshot keeps `finReceived`/`finDelivered` true with `recvAvailable == 0`; mutating returned bytes leaves the live snapshot unchanged; (c) with `maxDataBytesPerTurn := 4` and 8 peer bytes plus FIN, the first `takeData 8` returns exactly 4 bytes and `recvAvailable == 4`, and the next turn returns the remaining 4 with FIN; (d) with peer response data+FIN buffered before STOP_SENDING, peer STOP_SENDING leaves `takeData` returning the exact `.data reply true` then `.empty` (no `.stopped` read terminal), snapshot `stopSendingReceived == some 7` with `stopSendingSent == none` before local stop, subsequent write/finish/reset refuse `.streamStopped 7`, and local `TurnContext.stopSending 6` succeeds setting `stopSendingSent == some 6` while `stopSendingReceived == some 7`, with FIN delivered and zero `recvAvailable`; (e) peer RESET_STREAM with buffered data returns `.reset 9` once then `.empty`, snapshot `resetReceived == some 9`; (f) local close with buffered data returns `.closed .handleClosed` once then `.empty` with snapshot `closed == true`, and a bare FIN returns `.fin` once then `.empty` with FIN visible and zero recv bytes.
- **Reachability / Base observation**: `red` at `1b55e2aae4b78e53cfdf885dba76b59f3ff3e7de`. Base observation: scenario compiles and the hook runs; the own assertion that `maxBytes=0` returns `.empty` fails deterministically on `.closed (.invalidConfiguration "live stream operation takeData is not implemented in this slice")` before any S3-dependent wait. Detector-validity control: same-run pure-hook control and existing `contract/drv-live-turn1`/`contract/drv-reset1`/`contract/drv-idle1`/`contract/drv-session1` are green on base.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-ops1'
  ```

### LIVOP5

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-ops1'`.
- **Boundary**: public live-hook client with server per-stream credit `8`, existing public `StreamHandle.write` legacy buffering, `TurnContext.flush`/`finish`/`reset`/`stopSending`, `StreamSnapshot` (`stopSendingSent`/`resetSent`/`finSent`/`finished`/`sendBuffered`/`writeCapacity`), public peer `StreamHandle.read`/write refusal, engine/varint refusals, and `HarnessClock`.
- **Observable outcome**: a 12-byte public buffered write followed by `TurnContext.flush` drains 8 bytes within credit and returns `.ok ()` leaving `sendBuffered == 4` and `writeCapacity == 0`; the peer reads the accepted 8-byte prefix, and a second flush after credit replenishes returns `.ok ()`, drains the remainder to zero, and the peer reads the exact remaining 4 bytes. `TurnContext.finish` with buffered bytes returns `.ok ()`, marks snapshot `finished`/`finSent` with zero buffered bytes, a repeated finish returns `.ok ()`, and the peer reads exact payload with one FIN. Unrepresentable reset code `1 <<< 64` refuses `.engine (.codec .overflow)` and preserves buffered bytes; valid `reset 13` returns `.ok ()`, clears `sendBuffered` to 0, records `resetSent == some 13`, and the peer reads `.reset 13`. Locally closed stream flush/finish refuse `.handleClosed`. `stopSending 11` returns `.ok ()`, records `stopSendingSent == some 11`, leaves the 4 buffered bytes and the stream open, an unrepresentable code refuses codec overflow preserving state, and the peer write refuses `.streamStopped 11`.
- **Reachability / Base observation**: `red` at `1b55e2aae4b78e53cfdf885dba76b59f3ff3e7de`. Base observation: scenario compiles and the hook runs; the own assertion that `TurnContext.flush` returns `.ok ()` fails deterministically on `.error (.invalidConfiguration "live stream operation flush is not implemented in this slice")` before any S3-dependent wait. Detector-validity control: same-run pure-hook control and existing `contract/drv-live-turn1`/`contract/drv-streams1`/`contract/drv-reset1`/`contract/drv-flow1` are green on base.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-ops1'
  ```

### LIVOP6

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-ops1'`.
- **Boundary**: public live-hook client, parked `StreamHandle.read` on client streams observed through an `IO.Ref` completion, peer `StreamHandle.write`/`flush`/`finish` payloads, `TurnContext.takeData`, ordered live-turn processing (hook before parked-read retry), and bounded mailbox barriers/`awaitCondition` with hook-recorded snapshots.
- **Observable outcome**: on a settled live-hook pair with a parked read on client stream A, the server writes/flushes payload A; a live hook turn consumes all of A via `TurnContext.takeData` returning `.data payloadA false` and draining `recvAvailable` to zero; after deterministic mailbox barriers and further live turns the parked read completion remains `none` and snapshot `recvAvailable == 0`. The server then writes/flushes payload B and finishes; the parked read resolves with `.data payloadB true`, and a later hook `takeData` sees `.empty` (no A remaining). On a second stream with a parked read, the server writes/flushes payload C; the hook consumes only its 3-byte prefix (`.data (prefix) false`, snapshot `recvAvailable == length - 3`), and the parked read then resolves with exactly the remaining suffix (`payloadC.drop 3`) and not the prefix.
- **Reachability / Base observation**: `red` at `1b55e2aae4b78e53cfdf885dba76b59f3ff3e7de`. Base observation: scenario compiles and the hook runs; the own assertion that the first `takeData` returns `.data payloadA false` fails deterministically on `.closed (.invalidConfiguration "live stream operation takeData is not implemented in this slice")` before any parked-read wait. Detector-validity control: same-run pure-hook control and existing `contract/drv-live-turn1`/`contract/drv-streams1`/`contract/drv-st-cancel1`/`contract/drv-owner1` are green on base.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-live-ops1'
  ```

### LDIR1

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-lane1'`.
- **Boundary**: public live-hook client/server pairs, owner-lane vs worker/unbound lane tasks, `ConnectionHandle.openStream`/`acceptStream`/`observation`/`turnObservation`/`shutdown`, `StreamHandle.write`/`flush`/`finish`/`reset`/`stopSending`/`close`/`streamId`/`kind`, a plain control pair on the existing mailbox path, and `Server` queue handles over real loopback UDP/TLS with `HarnessClock` and runtime credentials.
- **Observable outcome**: on a settled live-hook pair, owner-lane direct `openStream` schedules a follow-up live turn whose `TurnBatch.wakes` contains `.appWake`; a direct buffered `write` alone schedules no live turn; direct `flush` schedules a follow-up `.appWake` turn and the peer reads the exact payload and FIN. An ordinary control connection executes the same open/write/flush/finish sequence and produces identical peer bytes, FIN, reset (`.reset 7`), stop-sending (`.streamStopped 9`) and local closed-handle refusal (`.handleClosed`); wrong-lane and unbound client data writes refuse `.wrongLane` without mutating turn observation; the live pair and control pair tear down with `.ok ()` and no harness timers.
- **Reachability / Base observation**: `red` at `b028a027751c411312b97b192d3bdd0bf14ce327`. Base observation: scenario compiles; owner-lane direct `openStream` still posts `DataMsg` and resolves via the actor turn without scheduling a direct `.appWake` follow-up batch, so the scenario's own assertion that a recorded live batch after the direct open carries `.appWake` fails deterministically; equivalence assertions and same-run pure-hook control plus existing `contract/drv-owner1`/`drv-ownbase1`/`drv-streams1`/`drv-st-views1` are green controls. No unbounded wait (mailbox barriers).
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-lane1'
  ```

### LDIR2

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-lane1'`.
- **Boundary**: owner-lane direct `StreamHandle`/`openStream`/`acceptStream` immediate paths, parked writer/read/accept waiters, public `observation`/`turnObservation`/`StreamHandle.closed`, and bounded mailbox barriers over a live-hook pair with `maxSendBufferBytes := 4` and `HarnessClock`.
- **Observable outcome**: on a settled live-hook pair, direct owner-lane `openStream` schedules a follow-up `.appWake` live turn; a direct buffered write fitting the bound schedules no live turn; direct `flush` schedules `.appWake` and delivers exact bytes; once peer bytes arrive at the engine, two direct reads return the exact consumed prefixes (`wx`, then `yz`) with the first settling before the follow-up turn is observed and the direct read scheduling `.appWake`. A buffer-full writer parks without completing, is woken by direct flush acceptance, resolves `.ok ()`, and contributes no stranded bytes to the peer's exact `1234XY` with FIN. An empty read parks and resolves with later peer data `Z`; an empty accept parks and resolves with the queued peer stream and its exact `peer` bytes; teardown leaves no harness timers.
- **Reachability / Base observation**: `red` at `b028a027751c411312b97b192d3bdd0bf14ce327`. Base observation: scenario compiles; immediate owner-lane operations still route through `DataMsg`/actor turns and produce no direct `.appWake` follow-up batch, so the scenario's own assertion on a recorded `.appWake` batch after direct `openStream` fails deterministically. Existing `contract/drv-owner1`/`drv-ownbase1`/`drv-live-turn1` and same-run pure-hook control are green controls. No unbounded wait (bounded barriers and fuel).
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-lane1'
  ```

### LDIR3

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-lane1'`.
- **Boundary**: public live-hook client with recorded hook batches, owner-lane direct `StreamHandle` ops, a cross-lane `ConnectionHandle.waitEstablished` command posted while a hook runs through an owner-lane gate, parked `StreamHandle.read`, peer writes/flushes, and `TurnContext.streamHandle?`/`streamSnapshot?`/`takeData` over loopback TLS with `HarnessClock`.
- **Observable outcome**: direct `flush` outside a hook schedules a follow-up `.appWake` turn; a direct buffered write before a hook turn is visible in the hook snapshot (`sendBuffered == 2`) and the hook's `TurnContext.write` delivers `ABC` in order to the peer; a direct write/flush after the hook returns delivers `D` and schedules the next `.appWake` turn. A `waitEstablished` command issued from a worker lane while the hook is active leaves the worker result unrecorded inside that hook and resolves `.ok ()` at the next turn boundary. Hook `streamHandle?` returns the public handle's id and kind and snapshot sees its buffered byte, and public finish delivers that shared buffered byte `E` once with FIN. Hook `takeData` consumes payload A and drains `recvAvailable` without waking or delivering to a parked read; later payload B resolves that parked read exactly; both pairs tear down with no harness timers.
- **Reachability / Base observation**: `red` at `b028a027751c411312b97b192d3bdd0bf14ce327`. Base observation: scenario compiles; direct owner-lane ops post `DataMsg` and produce no direct `.appWake` follow-up batch, so the first direct-scheduling assertion fails deterministically before any parked-read wait. Existing `contract/drv-live-turn1`/`drv-live-ops1`/`drv-owner1`/`drv-streams1` and same-run pure-hook control are green controls. No unbounded wait (bounded barriers/fuel).
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-lane1'
  ```

### LDIR4

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-lane1'`.
- **Boundary**: owner-lane direct `StreamHandle.read?`/`ConnectionHandle.openStream?` with stop/deadline, owner-lane direct `close`/`shutdown`, cross-lane `close`/`shutdown`, published `StreamHandle.closed` and `observation`/`turnObservation`, and live hook batches over a live-hook pair with `initialMaxStreamsBidi := 1`, `HarnessClock`, and runtime credentials.
- **Observable outcome**: direct owner-lane `openStream` schedules a follow-up `.appWake` turn; direct `read?` resolves `.error .cancelled` on stop and `.error .deadline` on harness clock expiry, leaving zero runtime hook registrations and a later direct `read?` usable with exact peer `usable` bytes; credit-exhausted direct `openStream?` parks one pending open, resolves `.error .deadline` on expiry and `.error .cancelled` on stop with the pending open withdrawn inline, `peerStreamCreditBidi` still `some 0`, and zero hook registrations, while a later open? parks again. Direct owner-lane `close` resolves `.ok ()` idempotently, publishes `StreamHandle.closed == true` immediately and is observed from another lane, whose `observation` stays readable with `.established`; cross-lane `close` and `shutdown` still resolve `.ok ()`; teardown leaves no harness timers.
- **Reachability / Base observation**: `red` at `b028a027751c411312b97b192d3bdd0bf14ce327`. Base observation: scenario compiles; S3 same-lane `read?`/`openStream?` post `DataMsg`/`Join` and produce no direct `.appWake` follow-up batch, so the scenario's own direct-scheduling assertion fails deterministically. Existing `contract/drv-st-cancel1`/`drv-st-admission1`/`drv-owner1`/`drv-ownbase1` and same-run pure-hook control are green controls. No unbounded wait (bounded barriers/fuel).
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-lane1'
  ```

### LDIR5

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-lane1'`.
- **Boundary**: public server-accepted `StreamHandle` operations on the queue path, client direct stream/handle bridge, `TurnObservation` server defaults, `ServerHandle`/`ConnectionHandle` shutdown/close, `TurnContext.streamHandle?` plus public flush/finish/read/write on the same sid, wrong-lane refusal, and a cross-lane `waitEstablished` over a live-hook loopback pair with `HarnessClock`.
- **Observable outcome**: direct owner-lane `openStream` schedules a follow-up `.appWake` turn; a server-accepted handle on the queue path transfers exact `srv` bytes with FIN while the server connection keeps `liveHookInvocations == 0`, and server `stopSending` reaches the client's write as `.streamStopped 5` before server close. Hook `streamHandle?` reports the public handle's id and kind; a subsequent public buffered write and direct flush/finish delivers exact `shadow` bytes with one FIN and schedules `.appWake` (single registry, no shadowing). Wrong-lane client writes remain `.wrongLane`, a cross-lane `waitEstablished` resolves `.ok ()`, a final direct flush/finish schedules `.appWake` without stranding, cross-lane client shutdown and server teardown leave no harness timers.
- **Reachability / Base observation**: `red` at `b028a027751c411312b97b192d3bdd0bf14ce327`. Base observation: scenario compiles; S3 same-lane direct ops still post `DataMsg` and produce no direct `.appWake` follow-up batch, so the scenario's own direct-scheduling assertion fails deterministically, while server/queue and single-registry controls are green (`contract/drv-streams1`/`drv-live-ops1`/`drv-owner1` plus same-run pure-hook control). No unbounded wait (bounded barriers/fuel).
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-lane1'
  ```

### TERM1

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-term1'`.
- **Boundary**: public live-hook client/server loopback pair, `TurnContext.takeData`/`write`/`flush`/`finish`/`reset`/`stopSending`, `StreamHandle.read`/`write`/`flush`/`finish`/`reset`/`stopSending`/`closed`, `StreamSnapshot` (`stopSendingSent`/`stopSendingReceived`/`peerClosed`/`closed`/`finReceived`/`finDelivered`/`recvAvailable`), peer-initiated and locally initiated unidirectional streams, and `TurnContext`/`StreamHandle` operations over real loopback UDP/TLS with `HarnessClock`.
- **Observable outcome**: peer STOP_SENDING on a bidi stream leaves `TurnContext.takeData` `.empty` and keeps a parked `StreamHandle.read` parked (no `.stopped` terminal); the peer's response data+FIN is delivered exactly through both `takeData` and the parked read; send-side `write`/`flush`/`finish`/`reset` refuse `.streamStopped`; local `TurnContext.stopSending` and `StreamHandle.stopSending` succeed on receive-capable streams and set `stopSendingSent` while `stopSendingReceived` retains the peer code; STOP_SENDING alone leaves `peerClosed`/`closed` false; receive-only peer-initiated uni allows local `stopSending`; locally initiated send-only uni refuses `.engine (.stream .invalidTransition)`; no `.stopped` read/takeData result is observed. Same-run pure-hook control and unchanged groups are green.
- **Reachability / Base observation**: `red` at `7f6cac56d644fff3d469b9ad08785ae7377ab86f`. Base observation: scenario compiles and the live hook runs; peer STOP_SENDING produces `.stopped` on `takeData` and resolves the parked `StreamHandle.read` to `.stopped`, so the scenario's own assertion that `takeData` is `.empty` (and the parked read stays parked) fails deterministically at the changed directional expectation before any response wait; same-run pure-hook control and existing groups are green controls.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-term1'
  ```

### TERM2

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-term1'`.
- **Boundary**: public live-hook client/server loopback pairs with `HarnessClock`, `TurnContext.takeData`/`connection`, `StreamHandle.read`/`closeApplication`/`observation`, `StreamSnapshot`, `ConnectionSnapshot.closeInfo`, and connection-close/idle-timeout terminal paths.
- **Observable outcome**: after a peer writes/flushes/finishes complete responses while the client does not read, peer `closeApplication` and an idle-timeout clock advance both deliver the exact complete response `.data ... true` through `TurnContext.takeData` first, then `.closed (.engine .connectionClosed)`/`.closed .idleTimeout` once then `.empty`; `StreamHandle.read` delivers exact bounded response chunks with FIN on the final chunk and then sticky `.error (.engine .connectionClosed)`/`.error .idleTimeout`; a parked read existing before close resolves with complete response data+FIN rather than connectionClosed; snapshots record `finReceived`/`finDelivered`/`closed`/`recvAvailable` and exact peer/idle close info; complete response is not converted into a connection error. Same-run pure-hook control and unchanged groups are green.
- **Reachability / Base observation**: `red` at `7f6cac56d644fff3d469b9ad08785ae7377ab86f`. Base observation: scenario compiles and the live hook runs; after close/idle timeout with unread complete response, the base closed-terminal check precedes buffered data, so the own assertion expecting `.data response true` fails deterministically on `.closed (.engine .connectionClosed)` or `.closed .idleTimeout`; same-run pure-hook control and existing groups are green controls.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-term1'
  ```

### TERM3

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-term1'`.
- **Boundary**: public live-hook client/server loopback pair with `TurnContext.takeData`/snapshots, `StreamHandle.read`/`reset`/`closed`, `ConnectionHandle.observation`, complete unread response followed by peer RESET_STREAM, and partial-data-without-FIN reset controls.
- **Observable outcome**: server writes/flushes/finishes complete responses then resets while client unread; `TurnContext.takeData` delivers exact complete `.data ... true`, then `.reset code` once then `.empty`; `StreamHandle.read` delivers bounded exact response chunks to FIN then sticky `.reset code`; a parked read receives complete data+FIN first then reset on the next read; connection remains `.established`, snapshot records `resetReceived`/`finReceived`/`finDelivered` with zero `recvAvailable`, and handles report `closed == false`; control streams where the server writes partial data without FIN then resets make `takeData` and `StreamHandle.read` return `.reset code` directly with no partial bytes and zero `recvAvailable`. Same-run pure-hook control and unchanged groups are green.
- **Reachability / Base observation**: `red` at `7f6cac56d644fff3d469b9ad08785ae7377ab86f`. Base observation: scenario compiles and the live hook runs; after a complete response then reset, base read precheck delivers the peer reset before buffered data, so the own assertion expecting `.data response true` fails deterministically on `.reset`; same-run pure-hook control and existing groups are green controls.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-term1'
  ```

### TERM4

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-term1'`.
- **Boundary**: public live-hook client/server loopback pair, `StreamHandle.close`/`stopSending`/`closed`, `TurnContext.takeData`/`stopSending`, `StreamSnapshot`, directional `readView` + `BufReader.read`, and peer STOP_SENDING followed by peer response data+FIN.
- **Observable outcome**: local `StreamHandle.close` on an unread complete response still makes `TurnContext.takeData` return `.closed .handleClosed` (then `.empty`) and `StreamHandle.read` return `.error .handleClosed` with snapshot `recvAvailable == 0`; local close discards partial unread data without FIN; local `TurnContext.stopSending` on a receive-capable stream after peer STOP_SENDING succeeds `.ok ()` and sets `stopSendingSent` while `takeData` returns `.empty` (never `.stopped`); peer STOP_SENDING followed by peer data+FIN read through directional `readView` returns exact response data and EOF `none` (never `.streamStopped`), and public `StreamHandle.stopSending` succeeds recording its local code; snapshot `peerClosed`/`closed` remain false for peer STOP alone. Same-run pure-hook control and unchanged groups are green.
- **Reachability / Base observation**: `red` at `7f6cac56d644fff3d469b9ad08785ae7377ab86f`. Base observation: scenario compiles and the live hook runs; after peer STOP_SENDING, base delivers `.stopped` to `takeData` and refuses local `stopSending` with `.streamStopped` (and the directional read view returns `.streamStopped`), so the own assertion that local `stopSending` succeeds and `takeData` stays `.empty` fails deterministically; same-run pure-hook control and existing groups are green controls.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-term1'
  ```

### TERM5

- **Actor**: package consumer invoking `nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-term1'`.
- **Boundary**: public live-hook `QuicDriver.Client` against a check-local loopback peer on the DRV10 peer pattern (real server `QuicDriver.Bridge` engine over loopback UDP and TLS 1.3 with runtime credentials) whose engine loss retransmission coalesces `STREAM(data, FIN)` and `RESET_STREAM` for the same stream into one datagram, observed through `TurnContext.takeData`/`streamSnapshot?`, `StreamHandle.read`/`closed`, parked `StreamHandle.read`, and bounded `HarnessClock`/mailbox barriers; plus a symmetric real `Client`/`Server` pair where the public deterministic `ConnectionHandle.step` seam records ghost `STREAM`/`RESET_STREAM` packets that a later acknowledged trigger packet loss-retransmits coalesced into one datagram received and mirrored by the real server loop.
- **Observable outcome**: a coalesced `STREAM(data, FIN)` + `RESET_STREAM(code)` datagram is delivered as complete response data first and reset second on the client: `TurnContext.takeData` returns exact `.data response true`, then `.reset code` once, then `.empty`; `StreamHandle.read` returns exact bounded response chunks reaching FIN on the last chunk then sticky `.reset code`; a parked `StreamHandle.read` resolves with exact response data+FIN before reset; snapshots record `resetReceived`, `finReceived`, coherent `finDelivered`/`recvAvailable` (buffered length before reads, zero after) and `closed == false`, and handles report `closed == false`. Control streams where `STREAM(partial)` without FIN co-arrives with `RESET_STREAM` discard the partial bytes and return `.reset code` directly with `recvAvailable == 0` and no FIN. The symmetric server-side check observes exact coalesced response data+FIN through server `StreamHandle.read` before sticky `.reset code`, while its partial-without-FIN coalesced control returns `.reset code` directly; both connections remain `.established` and teardown resolves with no harness timers. Same-run pure-hook control (`pureHookControl`) and existing groups are green controls.
- **Reachability / Base observation**: `red` at pre-fix tip `59bd0ba399a93554cd38bb866c8263f0fd3280b7` (and formal pre-correction base `7f6cac56d644fff3d469b9ad08785ae7377ab86f`). Base observation: the scenario compiles and the coalesced datagram reaches the client; the pre-fix reset-stream mirror skip discards the co-arriving complete response, so the own assertion expecting complete data+FIN fails deterministically on `TakeDataResult.data [116,101,114,109,53,45,99,108,105,101,110,116,45,65] true` observed `TakeDataResult.reset 145`; TERM1–TERM4 green at `59bd0ba`, the same-run pure-hook control and `contract/drv-hs1`/`contract/drv-turn1`/`contract/drv-session1` are green on both bases.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-term1'
  ```

### BYTE1

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-byte1` under
  `tests/driver-check.sh` with the runtime-generated credential file paths exported in
  `QUIC_DRIVER_CA`, `QUIC_DRIVER_SERVER_CERT`, `QUIC_DRIVER_SERVER_KEY`,
  `QUIC_DRIVER_CLIENT_CERT`, and `QUIC_DRIVER_CLIENT_KEY`.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.localAddr`, `ServerHandle.acceptConnection`, `ServerHandle.close`,
  `ConnectionHandle.localAddr`, `ConnectionHandle.openStream`,
  `ConnectionHandle.acceptStream`, `ConnectionHandle.observation`,
  `ConnectionHandle.waitEstablished`, `ConnectionHandle.shutdown`,
  `StreamHandle.streamId`, `StreamHandle.writeOwned`, `StreamHandle.flush`,
  `StreamHandle.finish`, `StreamHandle.read`, `ReadResult`, and `DriverError`, over real
  loopback LeanIn UDP endpoints and real TLS 1.3 through `QuicTls.adapter` and
  `QuicCrypto.primitives` with an explicit `HarnessClock`.
- **Observable outcome**: on a default-bound settled loopback pair, a client bidi stream's
  `writeOwned` with chunks `["hello", empty, "world", empty]` resolves `.ok 10`, the exact
  non-empty total while empty chunks are skipped. Mutating every caller-held chunk after
  success (`c1`/`c2` first byte to `0x58` and replacing entries 0 and 2 of the caller
  `chunks` array) changes the caller copies at index 0 (`0x58` observed) while the originals
  retain `h`/`w`; `flush` and `finish` resolve `.ok ()`, the server accepts the matching
  `streamId` and bounded reads reconstruct exactly `helloworld` with FIN on exactly one chunk
  and on the last chunk, followed by `.data [] false`. On a sibling stream, `writeOwned #[]`
  and `writeOwned #[empty, empty]` each resolve `.ok 0`, `flush` resolves `.ok ()`, and the
  client observation's `datagramsSent`, `bytesSent`, and `.established` status are unchanged
  across a command-turn barrier. Teardown resolves `.ok ()` with no harness timers remaining.
- **Reachability / Base observation**: `new surface` at
  `0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94`. Base observation (commands run from the repository root): absence evidence
  `git show 0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94:packages/quic-driver/QuicDriver/Stream.lean | grep -nE 'writeOwned|writeBytes|readBytes|ReadBytesResult'`
  exits 1 with 0 matches (no public `StreamHandle.writeOwned` at base; only legacy list
  `write` at line 1188). The detector-validity control
  `git show 0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94:packages/quic-driver/QuicDriver/Stream.lean | grep -nE '^def (write|flush|read) \(handle'`
  finds `1188:def write`, `1203:def flush`, `1296:def read` (exit 0), and
  `git show 0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94:packages/quic-driver/tests/driver-contract.md | grep -nE '^### (DRV4|ST8|LIVOP3)$'`
  finds lines 87/1191/1708 (exit 0); E2 confirms
  `ReadBytesResult|sendBufferReuses` absent in base `Types.lean` (exit 1, 0 matches). No
  pre-fix assertion run is constructed and no cut is staged.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-byte1'
  ```

### BYTE2

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-byte1` under
  `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `QuicDriver.Server.start` and `QuicDriver.Client.start` configured
  with `maxSendBufferBytes := 8` on both client and server, `ServerHandle.acceptConnection`,
  `ServerHandle.close`, `ConnectionHandle.openStream`, `ConnectionHandle.acceptStream`,
  `ConnectionHandle.waitEstablished`, `ConnectionHandle.shutdown`, `StreamHandle.streamId`,
  `StreamHandle.writeBytes`, `StreamHandle.writeOwned`, `StreamHandle.flush`,
  `StreamHandle.finish`, `StreamHandle.close`, `StreamHandle.read`, `ReadResult`,
  `DriverError.sendBufferLimitExceeded`, and `DriverError.handleClosed`.
- **Observable outcome**: after pre-buffering 3 bytes with `writeBytes "abc"` (`.ok ()`), an
  over-bound `writeOwned` of chunks `["12345", "6789"]` (chunk total 9, each chunk ≤ 8, total
  above bound 8) resolves exactly `.error .sendBufferLimitExceeded` on
  `Except DriverError Nat` without mutating the buffer. An immediate `writeOwned ["de"]`
  resolves `.ok 2` within a bounded turn budget without parking, proving no partial refused
  bytes were appended or charged. `flush` and `finish` resolve `.ok ()`; the server accepts
  the matching `streamId` and bounded reads reconstruct exactly `abcde` with one FIN on the
  last chunk and `.data [] false` afterwards, with none of the refused `123456789` bytes
  present. `close` resolves `.ok ()` and a following `writeOwned ["x"]` resolves exactly
  `.error .handleClosed`. Teardown resolves `.ok ()` with no harness timers remaining.
- **Reachability / Base observation**: `new surface` at
  `0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94`. Base observation: the same E1 absence command
  on base `Stream.lean` exits 1 with 0 matches for `writeOwned|writeBytes|readBytes|ReadBytesResult`,
  so `StreamHandle.writeOwned` is absent under any name; detector control C1 finds existing
  `StreamHandle.write`/`flush`/`read` at base lines 1188/1203/1296 (exit 0), and C2 finds
  `DRV4`/`ST8`/`LIVOP3` register rows at lines 87/1191/1708 (exit 0); E2 has 0 matches for
  `ReadBytesResult|sendBufferReuses` in base `Types.lean` (exit 1). No pre-fix assertion run
  and no cut.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-byte1'
  ```

### BYTE3

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-byte1` under
  `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.acceptConnection`, `ServerHandle.close`, `ConnectionHandle.openStream`,
  `ConnectionHandle.acceptStream`, `ConnectionHandle.observation`,
  `ConnectionHandle.waitEstablished`, `ConnectionHandle.shutdown`,
  `StreamHandle.streamId`, `StreamHandle.writeBytes` (ByteArray input),
  legacy `StreamHandle.write : Quic.Bytes` (list input), `StreamHandle.flush`,
  `StreamHandle.finish`, `StreamHandle.read`, and `ReadResult` over real loopback UDP/TLS.
- **Observable outcome**: on a default-bound settled pair, two client bidi streams receive
  the same ordered payload chunks `"alpha"`, empty, `"beta"`, `"gamma"` (expected
  `alphabetagamma`): one through four `writeBytes` calls with `ByteArray` inputs including an
  empty `ByteArray`, the other through four legacy list `write` calls with `bytesOf` inputs
  including `[]`, all resolving `.ok ()`. After the first accepted `writeBytes "alpha"` and
  after the subsequent beta/gamma writes, mutating the caller-held source `ByteArray`s
  changes those caller copies at index 0 (`0x58` observed) while originals retain their first
  bytes. `flush` and `finish` resolve `.ok ()` on both streams; the server accepts both exact
  `streamId`s and bounded reads on each stream reconstruct exactly `alphabetagamma`, with FIN
  on exactly one chunk and on the last chunk of each, the two peer byte sequences equal each
  other, and a read after FIN on each is `.data [] false`. Both connections stay
  `.established` until teardown, which resolves `.ok ()` with no harness timers remaining.
- **Reachability / Base observation**: `new surface` at
  `0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94`. Base observation: E1 absence command on base
  `Stream.lean` exits 1 with 0 matches for `writeOwned|writeBytes|readBytes|ReadBytesResult`,
  so `StreamHandle.writeBytes` is absent under any name while legacy list `StreamHandle.write`
  exists at base line 1188 (detector control C1 finds lines 1188/1203/1296 with exit 0; C2
  finds register lines 87/1191/1708 with exit 0); E2 has 0 matches for
  `ReadBytesResult|sendBufferReuses` in base `Types.lean` (exit 1). Legacy list write behavior
  is guarded by existing `DRV4`/`ST8`/`ST16` re-runs, not relabelled new surface. No pre-fix
  assertion run and no cut.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-byte1'
  ```

### BYTE4

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-byte1` under
  `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public live-hook client via `QuicDriver.Client.startWithOptions` with
  `SessionOptions.liveHook`, `LiveTurnHook`, `TurnConfig`, `TurnContext.flush`,
  `TurnContext.streamSnapshot?`, `TurnContext.finish`, `StreamSnapshot.sendBuffered`/
  `finished`, `ConnectionHandle.requestTurn`, `ConnectionHandle.openStream`,
  `ConnectionHandle.acceptStream`, `ConnectionHandle.observation`,
  `ConnectionHandle.waitEstablished`, `ConnectionHandle.shutdown`,
  `StreamHandle.writeOwned`, `StreamHandle.read`, `StreamHandle.streamId`,
  `ServerHandle.close`, and `HarnessClock` over a loopback pair with server transport send
  limits `initialMaxStreamDataBidiRemote := 4` and `initialMaxData := 64`.
- **Observable outcome**: after a settled live-hook pair accepts a client bidi stream,
  `writeOwned` of `["abc", "defg"]` resolves `.ok 7`. A live-hook turn invoking
  `TurnContext.flush` resolves `.ok ()` and its captured snapshot has `sendBuffered == 3`
  (a 4-byte credit slice cutting inside `"defg"` leaves suffix `"efg"`) and
  `finished == false`. The server accepts the matching `streamId` and its first bounded
  `read 16` returns exactly `.data "abcd" false`; after the read, a bounded barrier observes
  the client's `datagramsReceived` advance on the peer MAX_STREAM_DATA/MAX_DATA credit update.
  A subsequent hook turn invoking `TurnContext.finish` resolves `.ok ()` with snapshot
  `sendBuffered == 0` and `finished == true`; the server's second read returns exactly
  `.data "efg" true`, the concatenation of the first and second reads equals `abcdefg` with
  FIN appearing once and on the final chunk, and the next read is `.data [] false`. Teardown
  resolves `.ok ()` with `HarnessClock.pending == 0`.
- **Reachability / Base observation**: `new surface` at
  `0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94`. Base observation: E1 absence command on base
  `Stream.lean` exits 1 with 0 matches for `writeOwned|writeBytes|readBytes|ReadBytesResult`,
  so the additive `StreamHandle.writeOwned` API driven before the hook boundary is absent
  under any name; the existing `TurnContext.writeOwned`/`flush`/`finish` boundary preserved
  by the refactor is guarded by `LIVOP3`/`LIVOP5` re-runs, not relabelled new surface.
  Detector control C1 finds existing `StreamHandle` operations at base lines 1188/1203/1296
  (exit 0) and C2 finds register lines 87/1191/1708 (exit 0); E2 has 0 matches for
  `ReadBytesResult|sendBufferReuses` in base `Types.lean` (exit 1). No pre-fix assertion run
  and no cut.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-byte1'
  ```

### BYTE5

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-byte2` under
  `tests/driver-check.sh` with the runtime-generated credential file paths exported in
  `QUIC_DRIVER_CA`, `QUIC_DRIVER_SERVER_CERT`, `QUIC_DRIVER_SERVER_KEY`,
  `QUIC_DRIVER_CLIENT_CERT`, and `QUIC_DRIVER_CLIENT_KEY`.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.acceptConnection`, `ServerHandle.close`,
  `ConnectionHandle.openStream`, `ConnectionHandle.acceptStream`,
  `ConnectionHandle.observation`, `ConnectionHandle.waitEstablished`,
  `ConnectionHandle.shutdown`, `StreamHandle.streamId`, `StreamHandle.writeBytes`,
  `StreamHandle.flush`, `StreamHandle.finish`, `StreamHandle.reset`,
  `StreamHandle.stopSending`, the additive `StreamHandle.readBytes` and public
  `ReadBytesResult` (`data`/`reset`/`stopped`), `StreamHandle.closed`, and `DriverError`
  (`streamStopped`) over real loopback LeanIn UDP endpoints and real TLS 1.3 through
  `QuicTls.adapter` and `QuicCrypto.primitives` with an explicit `HarnessClock`.
- **Observable outcome**: on a default-bound settled loopback pair, a client bidi stream
  seeds `abcdefgh` with `writeBytes`/`flush` and the server accepts the matching `streamId`.
  `readBytes 0` resolves exactly `.data ByteArray.empty false` without consuming bytes;
  `readBytes 4` resolves exactly `.data "abcd" false`. Mutating that returned `ByteArray` at
  index 0 to `0x58` makes the returned copy differ from exact expected `abcd` at index 0
  (`0x58` observed, expected `0x61`) while the caller still holds the mutated copy. Client
  `finish` resolves `.ok ()`; the server's next `readBytes 4` resolves exactly
  `.data "efgh" true`, concatenating with the first chunk to exact `abcdefgh` with FIN once on
  the last chunk and later bytes unaffected by the earlier mutation; `readBytes 1` resolves
  `.data ByteArray.empty false`. On a reset stream, the server `reset resetCode` resolves
  `.ok ()` and the client's `readBytes 8` and following `readBytes 1` both resolve exactly
  `.reset resetCode` (sticky reset terminal). On a peer-STOP_SENDING stream, the server
  writes `resp`, flushes, finishes, and `stopSending stopCode` all resolve `.ok ()`; after a
  bounded observation settles the client `readBytes 8` resolves exactly `.data "resp" true`
  (never `.stopped`), the next `readBytes 1` is `.data ByteArray.empty false`, and client
  `writeBytes "x"` resolves exactly `.error (.streamStopped stopCode)`. Teardown resolves
  `.ok ()` with `HarnessClock.pending == 0`.
- **Reachability / Base observation**: `new surface` at
  `0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94`. Base observation: absence evidence E3
  `git show 0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94:packages/quic-driver/QuicDriver/Stream.lean | grep -nE 'readBytes|readBytes\?|ReadBytesResult'`
  exits 1 with no output (0 matches); E4
  `git show 0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94:packages/quic-driver/QuicDriver/Types.lean | grep -nE 'ReadBytesResult|sendBufferReuses'`
  exits 1 with no output (0 matches); base `Stream.lean` has no public ByteArray-returning
  read under any name. Detector-validity controls C3/C4 on the same search detector: C3
  `git show 0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94:packages/quic-driver/QuicDriver/Stream.lean | grep -nE '^def (read|read\?) \(handle'`
  exits 0 finding `1296:def read (handle : StreamHandle) (maxBytes : Nat) :` and
  `1319:def read? (handle : StreamHandle) (maxBytes : Nat)`; C4 finds
  `ConnectedStream.lean` lines 57/71/144/157 and register rows `87 DRV4`, `1226 ST9`,
  `1277 ST10`, `1300 ST11`, `1323 ST12`, `1342 ST13`, `1719 LIVOP4` (exit 0). No pre-fix
  assertion run is constructed and no cut is staged; existing legacy read behavior stays
  guarded by `DRV4`/`DRV5`/`DRV6`/`ST8`/`ST16` re-runs.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-byte2'
  ```

### BYTE6

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-byte2` under
  `tests/driver-check.sh` with the runtime-generated credential file paths exported in
  `QUIC_DRIVER_CA`, `QUIC_DRIVER_SERVER_CERT`, `QUIC_DRIVER_SERVER_KEY`,
  `QUIC_DRIVER_CLIENT_CERT`, and `QUIC_DRIVER_CLIENT_KEY`.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.acceptConnection`, `ServerHandle.close`, `ConnectionHandle.openStream`,
  `ConnectionHandle.acceptStream`, `ConnectionHandle.waitEstablished`,
  `ConnectionHandle.shutdown`, `StreamHandle.streamId`, `StreamHandle.writeBytes`,
  `StreamHandle.writeOwned`, `StreamHandle.flush`, `StreamHandle.finish`, the additive
  `StreamHandle.readBytes`, `ReadBytesResult.data`, and `DriverError` over real loopback
  LeanIn UDP endpoints and real TLS 1.3 with an explicit `HarnessClock`.
- **Observable outcome**: on a default-bound settled loopback pair the client seeds `seed`
  through `writeBytes`/`flush` and the server accepts the matching `streamId` and clears it
  with `readBytes 4` returning exactly `.data "seed" false`. The server's
  `writeOwned #[bytesOfBA "abc", bytesOfBA "defghi", bytesOfBA "jkl"]` resolves exactly
  `.ok 12`; `flush` and `finish` resolve `.ok ()`. Client `readBytes 0` resolves exactly
  `.data ByteArray.empty false` without consuming the pending data+FIN. Client bounded reads
  resolve exactly `readBytes 2` = `.data "ab" false`, `readBytes 5` = `.data "cdefg" false`,
  `readBytes 7` = `.data "hijkl" true`, and `readBytes 1` = `.data ByteArray.empty false`;
  each chunk length is at most its `maxBytes`, the ordered data-chunk list equals the exact
  expected list `[(ab, false), (cdefg, false), (hijkl, true)]`, the concatenation equals
  exact `abcdefghijkl`, FIN appears exactly once and only on the last data chunk, and the
  read after FIN is `.data empty false`. Teardown resolves `.ok ()` with no harness timers
  remaining.
- **Reachability / Base observation**: `new surface` at
  `0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94`. Base observation: E3 absence command on base
  `Stream.lean` exits 1 with no output (0 matches for `readBytes|readBytes\?|ReadBytesResult`),
  and E4 on base `Types.lean` exits 1 with no output (0 matches for
  `ReadBytesResult|sendBufferReuses`), so the additive `StreamHandle.readBytes` boundary is
  absent under any name; no pre-fix run is constructed and no cut is staged. Detector-validity
  control C3 finds existing `StreamHandle.read`/`read?` at base lines 1296/1319 (exit 0) and
  C4 finds existing `ConnectedStream` view lines 57/71/144/157 and register rows
  87/1226/1277/1300/1323/1342/1719 (exit 0). Existing bounded-read behavior stays guarded by
  the existing `ST*`/`DRV*` re-runs, not relabelled new surface.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-byte2'
  ```

### BYTE7

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-byte2` under
  `tests/driver-check.sh` with the runtime-generated credential file paths exported in
  `QUIC_DRIVER_CA`, `QUIC_DRIVER_SERVER_CERT`, `QUIC_DRIVER_SERVER_KEY`,
  `QUIC_DRIVER_CLIENT_CERT`, and `QUIC_DRIVER_CLIENT_KEY`.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.acceptConnection`, `ServerHandle.close`, `ConnectionHandle.openStream`,
  `ConnectionHandle.acceptStream`, `ConnectionHandle.waitEstablished`,
  `ConnectionHandle.shutdown`, `StreamHandle.writeBytes`, `StreamHandle.flush`,
  `StreamHandle.finish`, `StreamHandle.closed`, the additive `StreamHandle.readBytes` and
  `StreamHandle.readBytes?`, `ReadBytesResult`, `DriverError.cancelled`/`deadline`,
  `LeanIn.Runtime.Hooks`, `LeanIn.Runtime.HarnessClock`, and `LeanIn.Task.Task`/`Cancel` over
  real loopback LeanIn UDP endpoints and real TLS 1.3.
- **Observable outcome**: on two seeded accepted bidi streams of a default-bound settled
  loopback pair, a spawned `readBytes? 8` on stream A is cancelled by a fired stop after two
  bounded server command turns and resolves exactly `.error .cancelled` on
  `Except DriverError ReadBytesResult`; the handle stays open (`closed == false`) and
  `LeanIn.Runtime.pending hooks == 0`. Client `writeBytes`/`flush`/`finish` of exact `usable`
  resolve `.ok ()`; server `readBytes 8` resolves exactly `.data "usable" true` and the next
  `readBytes 1` `.data ByteArray.empty false`, proving the withdrawn wait consumed no bytes.
  On stream B a spawned `readBytes? 8` with a 100 ms deadline arms a harness timer within
  bounded command turns, the bounded `advanceTo` reaches `now + 100 * 1000000`, and the task
  resolves exactly `.error .deadline`; the handle stays open and `Runtime.pending hooks == 0`.
  Client writes/flushes/finishes exact `after-deadline`; server `readBytes? 16` with a fresh
  unfired stop resolves exactly `.data "after-deadline" true`, the following `readBytes? 1`
  resolves `.data ByteArray.empty false`, and `Runtime.pending hooks == 0`. Teardown resolves
  `.ok ()` with no harness timers remaining.
- **Reachability / Base observation**: `new surface` at
  `0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94`. Base observation: E3 absence command on base
  `Stream.lean` exits 1 with no output (0 matches for `readBytes|readBytes\?|ReadBytesResult`)
  and E4 on base `Types.lean` exits 1 with no output (0 matches), so the additive
  `StreamHandle.readBytes?` boundary is absent under any name; no pre-fix run is constructed
  and no cut is staged. Detector-validity control C3 finds existing legacy
  `StreamHandle.read`/`read?` at base lines 1296/1319 (exit 0) and C4 finds existing view
  lines 57/71/144/157 and register rows `87 DRV4`, `1226 ST9`, `1277 ST10`, `1300 ST11`,
  `1323 ST12`, `1342 ST13`, `1719 LIVOP4` (exit 0). Existing legacy `read?` cancel/deadline
  behavior stays guarded by `DRV6`/`ST2`/`ST3`/`ST7` re-runs, not relabelled new surface.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-byte2'
  ```

### BYTE8

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-byte2` under
  `tests/driver-check.sh` with the runtime-generated credential file paths exported in
  `QUIC_DRIVER_CA`, `QUIC_DRIVER_SERVER_CERT`, `QUIC_DRIVER_SERVER_KEY`,
  `QUIC_DRIVER_CLIENT_CERT`, and `QUIC_DRIVER_CLIENT_KEY`.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.acceptConnection`, `ServerHandle.close`, `ConnectionHandle.openStream`,
  `ConnectionHandle.acceptStream`, `ConnectionHandle.waitEstablished`,
  `ConnectionHandle.shutdown`, `StreamHandle.streamId`, `StreamHandle.writeBytes`,
  `StreamHandle.flush`, `StreamHandle.finish`, `StreamHandle.reset`, `StreamHandle.closed`,
  the additive `StreamHandle.readBytes`/`readBytes?` and `ReadBytesResult`, the existing
  directional `QuicDriver.readView`/`QuicDriver.writeView`
  (`LeanIn.Net.ConnectedStream DriverError StreamHandle` with `read`/`write`/`flush`/
  `finish?`/`recv?`), `DriverError` (`cancelled`/`deadline`/`streamReset`),
  `LeanIn.Runtime.Hooks`/`HarnessClock`/`Task.Cancel`, over real loopback LeanIn UDP
  endpoints and real TLS 1.3.
- **Observable outcome**: (1) on a default-bound settled pair with two seeded accepted
  streams, server `writeView.write` of exact `view-data` on each resolves `.ok 9`, `flush`
  resolves `.ok ()`, and `writeView.finish` resolves `.ok ()`; client `readView.read` on
  `cV1` resolves exactly `.ok (some (bytesOfBA "view-data"))` and its next `read 1` resolves
  `.ok none` (FIN mapped to EOF), while direct `readBytes` on `cV2` resolves exactly
  `.data (bytesOfBA "view-data") true` and its next `readBytes 1` `.data ByteArray.empty
  false`; the two response ByteArray values equal each other and the exact expected bytes.
  (2) On two fresh seeded accepted streams with separate fresh hooks, a spawned
  `readView.recv?` and a spawned `readBytes?`, both stopped after two bounded turns, resolve
  exactly `.ok none` (outer cancellation) and `.error .cancelled` respectively; both handles
  stay open and both hook counts are `0`; after client writes/flushes/finishes exact
  `recv-usable`, `recv?` returns `.ok (some (some "recv-usable"))` then `.ok (some none)` at
  FIN and direct `readBytes?` returns `.data "recv-usable" true`, with hook counts still
  `0`. (3) On two more seeded accepted streams with fresh hooks and a 100 ms deadline, both
  spawned reads are armed (`pending >= baseline + 2`), advanced to the target, and resolve
  exactly `.error .deadline`; both handles stay open and hook counts are `0`; client
  writes/flushes/finishes exact `after-deadline` and both streams deliver exact data
  (`some (some ...)` then `some none`; `.data "after-deadline" true` then `.data ByteArray.empty
  false`) with hook counts `0`. (4) On a fresh reset pair, server `reset` resolves `.ok ()`;
  client `readView.read` resolves exactly `.error (.streamReset resetCode)`, direct
  `readBytes` on the parallel stream resolves exactly `.reset resetCode`, and `recv?` on the
  reset stream resolves exactly `.error (.streamReset resetCode)`; both paths report the same
  reset code and no `.stopped` terminal appears. Teardown resolves `.ok ()` with no harness
  timers remaining.
- **Reachability / Base observation**: `new surface` at
  `0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94`. Base observation: the scenario drives the
  additive `StreamHandle.readBytes`/`readBytes?`/`ReadBytesResult` boundary alongside the
  existing views; E3 absence command on base `Stream.lean` exits 1 with no output (0 matches)
  and E4 on base `Types.lean` exits 1 with no output (0 matches), so those additive names are
  absent under any name and the scenario cannot compile against base production; no pre-fix
  run is constructed and no cut is staged. Detector-validity control C4 finds the existing
  `ConnectedStream.lean` view boundary at base lines 57 (`StreamHandle.read`), 71
  (`StreamHandle.read?`), 144 (`readView`), and 157 (`writeView`), plus register rows
  `87 DRV4`, `1226 ST9`, `1277 ST10`, `1300 ST11`, `1323 ST12`, `1342 ST13`, `1719 LIVOP4`
  (exit 0), and C3 finds base list `StreamHandle.read`/`read?` at lines 1296/1319 (exit 0).
  Existing view behavior stays guarded by `contract/drv-st-views1` `ST9`–`ST13` re-runs, not
  relabelled new surface.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-byte2'
  ```

### BYTE9

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-byte2` under
  `tests/driver-check.sh` with the runtime-generated credential file paths exported in
  `QUIC_DRIVER_CA`, `QUIC_DRIVER_SERVER_CERT`, `QUIC_DRIVER_SERVER_KEY`,
  `QUIC_DRIVER_CLIENT_CERT`, and `QUIC_DRIVER_CLIENT_KEY`.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.acceptConnection`, `ServerHandle.close`, `ConnectionHandle.openStream`,
  `ConnectionHandle.acceptStream`, `ConnectionHandle.waitEstablished`,
  `ConnectionHandle.shutdown`, `StreamHandle.streamId`, `StreamHandle.writeBytes`,
  `StreamHandle.writeOwned`, `StreamHandle.flush`, `StreamHandle.finish`,
  `StreamHandle.reset`, the additive `StreamHandle.readBytes`/`readBytes?` and
  `ReadBytesResult`, the legacy list `StreamHandle.read`/`read?` and `ReadResult`,
  `LeanIn.Runtime.Hooks`/`HarnessClock`, over real loopback LeanIn UDP endpoints and real
  TLS 1.3.
- **Observable outcome**: (1) on a default-bound settled pair with two seeded accepted bidi
  streams whose `s` seeds are cleared with exact `.data "s" false`, server `writeOwned
  #[bytesOfBA "abcdef", bytesOfBA "ghij"]` resolves `.ok 10` on each, `flush`/`finish` resolve
  `.ok ()`; client bounded `readBytes 4` on `sBytes` and bounded legacy `read 4` on `sList`
  each stop at FIN within 64 reads; the two chunk lists have the same length and agree
  byte-for-byte and FIN-for-FIN chunk by chunk, concatenate to exact `abcdefghij`, carry FIN
  exactly once and only on the last chunk, and the following `readBytes 1`/`read 1` return
  exactly `.data ByteArray.empty false` and `.data [] false`. (2) On reset parity streams,
  server `reset resetCode` resolves `.ok ()` on both; client `readBytes 8` and legacy
  `read 8` both return exactly `.reset resetCode` with equal constructors and codes. (3) On
  `read?` parity streams, server writes `qdata` through `writeOwned`/`flush`/`finish`; client
  `readBytes? 8` with a fresh hooks/unfired stop/no deadline returns exactly
  `.data (bytesOfBA "qdata") true` and legacy `read? 8` returns exactly
  `.data (bytesOf "qdata") true`, with byte lists and FIN flags equal and
  `LeanIn.Runtime.pending hooks == 0` for both. Teardown resolves `.ok ()` with no harness
  timers remaining.
- **Reachability / Base observation**: `new surface` at
  `0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94`. Base observation: E3 absence command on base
  `Stream.lean` exits 1 with no output (0 matches for `readBytes|readBytes\?|ReadBytesResult`)
  and E4 on base `Types.lean` exits 1 with no output (0 matches); the `readBytes`/`readBytes?`
  side of the parity scenario is additive and absent under any name, so the scenario cannot
  compile against base production; no pre-fix run is constructed and no cut is staged.
  Detector-validity control C3 finds the existing legacy `StreamHandle.read`/`read?` at base
  lines 1296/1319 (exit 0), and C4 finds existing view lines 57/71/144/157 and register rows
  `87 DRV4`, `1226 ST9`, `1277 ST10`, `1300 ST11`, `1323 ST12`, `1342 ST13`, `1719 LIVOP4`
  (exit 0). Existing legacy `read`/`read?` behavior stays guarded by
  `DRV4`/`DRV5`/`DRV6`/`ST8`/`ST16` re-runs, not relabelled new surface.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-byte2'
  ```

### BYTE10

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-byte3` under
  `tests/driver-check.sh` with the runtime-generated credential file paths exported in
  `QUIC_DRIVER_CA`, `QUIC_DRIVER_SERVER_CERT`, `QUIC_DRIVER_SERVER_KEY`,
  `QUIC_DRIVER_CLIENT_CERT`, and `QUIC_DRIVER_CLIENT_KEY`.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.acceptConnection`, `ServerHandle.close`, `ConnectionHandle.openStream`,
  `ConnectionHandle.acceptStream`, `ConnectionHandle.observation`,
  `ConnectionHandle.waitEstablished`, `ConnectionHandle.shutdown`, `StreamHandle.streamId`,
  `StreamHandle.writeBytes`, `StreamHandle.flush`, `StreamHandle.finish`,
  `StreamHandle.read`, the legacy `ReadResult`, and the additive public observation field
  `ConnectionObservation.sendBufferReuses` alongside `datagramsSent`, `bytesSent`,
  `datagramsReceived`, `bytesReceived`, over real loopback LeanIn UDP endpoints and real
  TLS 1.3 through `QuicTls.adapter` and `QuicCrypto.primitives` with an explicit
  `LeanIn.Runtime.HarnessClock`.
- **Observable outcome**: on a default-bound settled loopback pair, a client bidi stream
  performs eight consecutive same-length sends by writing the exact 4-byte `abcd` payload
  through `StreamHandle.writeBytes` and awaiting `StreamHandle.flush` each iteration
  (resolving `.ok ()`), then `finish` resolves `.ok ()`; the server accepts the matching
  stream id and bounded reads (`maxBytes` 8, fuel 64) reconstruct exactly 32 bytes (eight
  `abcd` copies), carry FIN exactly once and only on the last chunk, and the next
  `StreamHandle.read 16` returns exactly `.data [] false`. After bounded settle turns,
  `afterClient.sendBufferReuses > beforeClient.sendBufferReuses` and
  `afterClient.sendBufferReuses > 0`; `afterClient.datagramsSent >= beforeClient.datagramsSent
  + 8` and `afterClient.bytesSent >= beforeClient.bytesSent + 32`;
  `afterServer.datagramsReceived >= beforeServer.datagramsReceived + 8` and
  `afterServer.bytesReceived >= beforeServer.bytesReceived + 32`; both observations stay
  `.established`. Teardown resolves `.ok ()` with no harness timers remaining.
- **Reachability / Base observation**: `new surface` at
  `0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94`. Base observation: E6 command
  `git show 0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94:packages/quic-driver/QuicDriver/Types.lean
  | grep -nE 'sendBufferReuses|sendBufferReuse|reuse|Reuse|pool|Pool'` exits 1 with no output
  (0 matches; base `ConnectionObservation` has no reuse field or equivalent name and its
  derived `Repr` display has none); E7 command
  `for f in Session.lean Loop.lean Stream.lean; do git show 0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94:packages/quic-driver/QuicDriver/$f | grep -nE 'sendBufferReuses|OutputBufferPool|sendDatagramPooled'; echo $f EXIT=$?; done`
  outputs `Session.lean EXIT=1`, `Loop.lean EXIT=1`, `Stream.lean EXIT=1` (no pool/counter
  under any name); E8 commands on base: contract-module `Byte` ls-tree grep exits 1,
  `ByteOutput.lean` `git show` exits 128 (`does not exist in '0a152fd...'`), `Contracts.lean`
  grep exits 1, register grep for `sendBufferReuses|drv-byte3|BYTE10|BYTE11|BYTE12` exits 1.
  The additive `sendBufferReuses` boundary is absent under any name, so the scenario cannot
  compile against base production; no pre-fix run is constructed and no cut is staged.
  Detector-validity control C5: the same base `Types.lean` command
  `git show 0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94:packages/quic-driver/QuicDriver/Types.lean
  | grep -nE 'structure ConnectionObservation|datagramsSent|datagramsReceived|bytesSent|bytesReceived|deriving Repr'`
  exits 0 with lines `129`, `174`, `179`, `180`, `181`, `182`, `191`, `199` (finding the
  existing observation fields and derived display). C6: base register headings `7 DRV1`,
  `87 DRV4`, `693 SESS3`, `1191 ST8`, `1708 LIVOP3`, `1851 TERM5` (exit 0), base
  `Handshake.lean` lines 40/42/44/46, base `Session.lean` lines 350/353, and base
  `TerminalSemantics.lean` lines 1852/1854 pin the existing loopback counter and dry-step
  boundary. Existing client loopback send/counter behavior stays guarded by `DRV1`/`DRV4`/`ST8`
  re-runs, not relabelled new surface.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-byte3'
  ```

### BYTE11

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-byte3` under
  `tests/driver-check.sh` with the runtime-generated credential file paths exported in
  `QUIC_DRIVER_CA`, `QUIC_DRIVER_SERVER_CERT`, `QUIC_DRIVER_SERVER_KEY`,
  `QUIC_DRIVER_CLIENT_CERT`, and `QUIC_DRIVER_CLIENT_KEY`.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.acceptConnection`, `ServerHandle.close`, `ConnectionHandle.openStream`,
  `ConnectionHandle.acceptStream`, `ConnectionHandle.observation`,
  `ConnectionHandle.waitEstablished`, `ConnectionHandle.shutdown`, `StreamHandle.streamId`,
  `StreamHandle.writeBytes`, `StreamHandle.flush`, `StreamHandle.finish`,
  `StreamHandle.read`, the legacy `ReadResult`, and the additive public observation field
  `ConnectionObservation.sendBufferReuses` observed on the server connection alongside
  `datagramsSent`, `bytesSent`, `datagramsReceived`, `bytesReceived`, over real loopback
  LeanIn UDP endpoints and real TLS 1.3 through `QuicTls.adapter` and
  `QuicCrypto.primitives` with an explicit `LeanIn.Runtime.HarnessClock`.
- **Observable outcome**: on a default-bound settled loopback pair, a client bidi stream
  writes/flushes a one-byte `s` seed; the server accepts the matching stream id and reads
  exactly `.data "s" false`, and both endpoints settle. The server-accepted stream then
  performs eight consecutive same-length sends by writing the exact 4-byte `wxyz` payload
  through `StreamHandle.writeBytes` and awaiting `StreamHandle.flush` each iteration
  (resolving `.ok ()`), then `finish` resolves `.ok ()`. Client bounded reads (`maxBytes` 8,
  fuel 64) reconstruct exactly 32 bytes (eight `wxyz` copies), carry FIN exactly once and
  only on the last chunk, and the next `StreamHandle.read 16` returns exactly
  `.data [] false`. After bounded settle turns,
  `afterServer.sendBufferReuses > beforeServer.sendBufferReuses` and
  `afterServer.sendBufferReuses > 0` (observed on the server connection, not the client);
  `afterServer.datagramsSent >= beforeServer.datagramsSent + 8` and
  `afterServer.bytesSent >= beforeServer.bytesSent + 32`;
  `afterClient.datagramsReceived >= beforeClient.datagramsReceived + 8` and
  `afterClient.bytesReceived >= beforeClient.bytesReceived + 32`; both observations stay
  `.established`. Teardown resolves `.ok ()` with no harness timers remaining.
- **Reachability / Base observation**: `new surface` at
  `0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94`. Base observation: E6 `Types.lean` reuse grep
  exits 1 with no output (0 matches) and E7 server/client implementation grep exits 1 on
  `Session.lean`, `Loop.lean`, and `Stream.lean` (0 matches), so the additive
  `sendBufferReuses` boundary and any equivalent reuse counter/pool are absent under any name;
  E8 finds no `Byte` contract module, no `ByteOutput.lean` (exit 128), no `ByteOutput` entry
  in `Contracts.lean` (exit 1), and no `drv-byte3`/`BYTE10`–`BYTE12` register entries
  (exit 1). The scenario cannot compile against base production; no pre-fix run is
  constructed and no cut is staged. Detector-validity control C5 exits 0 with base
  `Types.lean` lines `129`, `174`, `179`, `180`, `181`, `182`, `191`, `199`, and C6 exits 0
  with register rows `7 DRV1`, `87 DRV4`, `693 SESS3`, `1191 ST8`, `1708 LIVOP3`,
  `1851 TERM5` plus base `Handshake.lean` 40/42/44/46, `Session.lean` 350/353, and
  `TerminalSemantics.lean` 1852/1854. Existing server loopback send/queue and counter
  behavior stays guarded by `DRV1`/`DRV4`/`ST8` re-runs, not relabelled new surface.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-byte3'
  ```

### BYTE12

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-byte3` under
  `tests/driver-check.sh` with the runtime-generated credential file paths exported in
  `QUIC_DRIVER_CA`, `QUIC_DRIVER_SERVER_CERT`, `QUIC_DRIVER_SERVER_KEY`,
  `QUIC_DRIVER_CLIENT_CERT`, and `QUIC_DRIVER_CLIENT_KEY`.
- **Boundary**: public `QuicDriver.Client.startWithOptions`,
  `QuicDriver.Server.start`, `ServerHandle.acceptConnection`, `ServerHandle.close`,
  `ConnectionHandle.openStream`, `ConnectionHandle.acceptStream`,
  `ConnectionHandle.waitEstablished`, `ConnectionHandle.step` with explicit events and
  explicit `now`, `ConnectionHandle.observation`, `ConnectionHandle.shutdown`,
  `StreamHandle.streamId`, `StreamHandle.writeBytes`, `StreamHandle.flush`,
  `StreamHandle.read`, the legacy `ReadResult`, the pure turn seam
  `SessionOptions.hook`, `TurnHook`, `TurnBatch`, `TurnResponse`, `TurnAction.write`,
  `StepOutput` (`hookInvoked`, `response`, `applied`, `engineActions`),
  `Quic.Connection.Engine.Action.sendDatagram`, `TurnEvent.streamData`, the additive
  `ConnectionObservation.sendBufferReuses`, and `LeanIn.Runtime.HarnessClock`, over real
  loopback LeanIn UDP endpoints and real TLS 1.3.
- **Observable outcome**: a pure hook matches a marker `.streamData sid markerBytes false`
  event and returns `{ actions := [TurnAction.write sid (bytesOf "dry-write") false true] }`.
  On a real settled loopback pair whose client runs with that hook, a seeded accepted bidi
  stream's server read returns exactly `.data "s" false`, and both endpoints settle. Two
  `ConnectionHandle.step` calls with explicit `now` values and the same marker event each
  resolve a `StepOutput` with `hookInvoked == true`, `response == some { actions :=
  [TurnAction.write sid (bytesOf "dry-write") false true] }`, `applied` equal to that exact
  one-element action list, and `engineActions` containing at least one `.sendDatagram _`.
  Afterwards `datagramsSent`, `bytesSent`, `datagramsReceived`, `bytesReceived`, and
  `sendBufferReuses` are all exactly equal to the before-step observation, status stays
  `.established`, `HarnessClock.now hc` equals its pre-step value, and
  `HarnessClock.pending hc` equals its pre-step value. Teardown resolves `.ok ()` with no
  harness timers remaining.
- **Reachability / Base observation**: `new surface` at
  `0a152fd8327fd0f7dda97d6c5c3cde4d768e4a94`. Base observation: E6 `Types.lean` reuse grep
  exits 1 with no output (0 matches) and E7 implementation grep exits 1 on `Session.lean`,
  `Loop.lean`, and `Stream.lean` (0 matches), so the scenario's observed additive
  `ConnectionObservation.sendBufferReuses` field is absent under any name and the scenario
  cannot compile against base production; E8 commands confirm no S3 contract module/group/IDs
  at base (`Byte` ls-tree grep exit 1, `ByteOutput.lean` `git show` exit 128,
  `Contracts.lean` grep exit 1, register grep exit 1). No pre-fix run is constructed and no
  cut is staged. Detector-validity control C5 exits 0 with base `Types.lean` lines `129`,
  `174`, `179`, `180`, `181`, `182`, `191`, `199`; C6 exits 0 with register rows `7 DRV1`,
  `87 DRV4`, `693 SESS3`, `1191 ST8`, `1708 LIVOP3`, `1851 TERM5`, base `Session.lean`
  lines 350/353 (`SESS3 step leaves datagramsSent`/`bytesSent` unchanged), and base
  `TerminalSemantics.lean` lines 1852/1854 (`TERM5 dry ghost step 1 sends no datagram`/
  `leaves bytesSent unchanged`). Existing dry-step no-send behavior stays guarded by `SESS3`
  and `TERM5` re-runs, not relabelled new surface.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-byte3'
  ```

### CT1

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-cancel2`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.acceptConnection`, `ServerHandle.close`, `ConnectionHandle.openStream`,
  `ConnectionHandle.acceptStream`, `ConnectionHandle.waitEstablished`,
  `ConnectionHandle.observation`, `ConnectionHandle.shutdown`, `StreamHandle.read?`,
  `StreamHandle.write`, `StreamHandle.flush`, `StreamHandle.finish`, `StreamHandle.closed`,
  `ReadResult`, `DriverError.cancelled`, explicit `LeanIn.Runtime.Hooks`, a `HarnessClock`
  clock, and a deterministic `LeanIn.Task.Task Unit` stop constructed from `Task.Join.new`
  and `Task.Cancel.new` and fired with `Task.Task.cancel`, over real loopback UDP endpoints
  and real TLS 1.3 through `QuicTls.adapter` and `QuicCrypto.primitives`.
- **Observable outcome**: on a settled loopback pair with a seeded accepted client
  bidirectional stream, a client `StreamHandle.read?` call with an already-fired stop and a
  future 100 ms deadline resolves exactly `.error .cancelled`; the `HarnessClock.pending`
  count captured after settlement equals the pre-call baseline, so the losing deadline leaves
  no timer pending; `Task.Join.waiterCount` on the stop cell is zero; the stream handle stays
  open and both connections stay `.established`. After the peer writes and finishes a named
  payload, a later `read?` returns exactly `.ok (.data payload true)` and the following
  `read?` returns empty data without FIN. Teardown resolves `.ok ()` and no harness timers
  remain.
- **Reachability / Base observation**: `red` at
  `d99d13e173099730ae58a1c92dffefda921f035e`. Base `Session.directReadCancelable` calls
  `StreamCore.awaitReplyRace` (`Session.lean:2596-2634`, `Stream.lean:1303-1331`), which
  spawns reply, stop, and expiry tasks after the prechecks; `HarnessClock.clock.sleep` arms a
  harness timer and discards its retirement call (`Runtime/Clock.lean:284-296`). With a
  pre-fired stop the call resolves `.error .cancelled`, but the expiry timer remains in
  `HarnessClock.pending` at baseline plus one, so the scenario's pending-count assertion fails
  against base while the typed `.cancelled` and later payload/FIN outcomes already hold.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-cancel2'
  ```

### CT2

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-cancel2`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: the same public driver, stream, `StreamHandle.read?`, `Hooks`,
  `HarnessClock`, and deterministic stop-task boundary as CT1, with
  `deadline := some (Std.Time.Millisecond.Offset.ofNat 0)` and an unfired stop.
- **Observable outcome**: on a settled loopback pair with a seeded accepted client
  bidirectional stream, a client `StreamHandle.read?` call with an unfired stop and an
  already-due relative deadline `some 0` resolves exactly `.error .deadline`. After bounded
  deterministic command turns, the saved `HarnessClock.pending` observation equals the
  pre-call baseline, so no timer was armed for the already-due absolute instant (the base
  timer, when present, is advanced only after the reading is saved, as cleanup so the call
  can settle). The stop cell has no waiter, the stream handle remains open, both connections
  stay `.established`, and a later `read?` after the peer writes and finishes a named payload
  returns exactly `.ok (.data payload true)` followed by empty data without FIN. Teardown
  resolves `.ok ()` with no harness timers remaining.
- **Reachability / Base observation**: `red` at
  `d99d13e173099730ae58a1c92dffefda921f035e`. Base `StreamCore.awaitReplyRace`
  (`Stream.lean:1303-1331`) spawns the expiry task and `HarnessClock.clock.sleep` with a zero
  offset inserts a timer into `HarnessClock.pending` (`Runtime/Clock.lean:284-296`), so the
  saved observation is baseline plus one and the base task settles only after the harness
  clock advances. The scenario's pending-baseline assertion fails against base; no watchdog
  timeout is used.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-cancel2'
  ```

### CT3

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-cancel2`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: the same public driver, stream, `StreamHandle.read?`, `Hooks`,
  `HarnessClock`, and deterministic stop-task boundary as CT1, with a future 100 ms deadline
  and an unfired stop.
- **Observable outcome**: on a settled loopback pair with a seeded accepted client
  bidirectional stream, a client `StreamHandle.read?` call parks with a future 100 ms deadline
  and unfired stop; once the deadline timer is armed the peer writes and finishes a named
  payload without any harness clock advance. The call returns exactly `.ok (.data payload
  true)`. The scenario records `baseline` before parking, `pendingWhileArmed` immediately
  after the deadline arm is observed and before the peer write/finish, and
  `pendingAfterData` immediately after settlement without any clock advance. It asserts the
  affirmative arm control `baseline < pendingWhileArmed`, then asserts
  `pendingAfterData ≤ baseline` (the operation timer is not left above the pre-exchange
  baseline, isolating it from engine-owned harness timer drift during the peer exchange) and
  `pendingAfterData < pendingWhileArmed` (the armed deadline timer was retired); the stop cell
  has no waiter. Firing the stop late is inert, the stream handle stays open, both
  connections stay `.established`, and a subsequent `read?` returns empty data without FIN
  (no duplicate bytes). Teardown resolves `.ok ()` with no harness timers remaining.
- **Reachability / Base observation**: `red` at
  `d99d13e173099730ae58a1c92dffefda921f035e`; revised CT3 assertion decision record. Base
  `StreamCore.awaitReplyRace` (`Stream.lean:1303-1331`) lets the data reply win `Leaf.race`
  and cancels the losing expiry task, but `HarnessClock.clock.sleep` does not retire its
  harness timer (`Runtime/Clock.lean:284-296`), leaving the operation timer outstanding after
  data settlement. Base re-red observed `baseline = 2` and `pendingAfterData = 3` (failing
  `pendingAfterData ≤ baseline` and `pendingAfterData < pendingWhileArmed` while
  `baseline < pendingWhileArmed` passed); green observed `baseline = 2` and
  `pendingAfterData = 1` (engine-owned harness timers changed during the peer exchange), so
  the revised assertions pass. The exact data result and no-duplicate/no-loss behavior
  already hold on base.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-cancel2'
  ```

### CT4

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-cancel2`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: the same public driver, stream, `StreamHandle.read?`, `Hooks`,
  `HarnessClock`, and deterministic stop-task boundary as CT1, across repeated calls on one
  established stream.
- **Observable outcome**: on a settled loopback pair with a seeded accepted client
  bidirectional stream, a first client `StreamHandle.read?` with a pre-fired stop and future
  100 ms deadline resolves exactly `.error .cancelled` and leaves `HarnessClock.pending`
  equal to the pre-call baseline; a second call with the same already-fired stop and an
  expired deadline `some 0` also resolves exactly `.error .cancelled`, starts from the
  baseline, and arms no stale timer across the repeated calls, with zero stop-cell waiters
  and unchanged peer stream credit. After the peer writes and finishes a named payload, a
  later `read?` returns exactly `.ok (.data payload true)`, an immediately following `read?`
  returns empty data without FIN, and a stop fired after the data is inert; the handle stays
  open and both connections stay `.established`. Teardown resolves `.ok ()` with no harness
  timers remaining.
- **Reachability / Base observation**: `red` at
  `d99d13e173099730ae58a1c92dffefda921f035e`. The first pre-fired-stop/future-deadline call
  goes through base `StreamCore.awaitReplyRace` (`Stream.lean:1303-1331`) and
  `HarnessClock.clock.sleep` (`Runtime/Clock.lean:284-296`), arming a harness timer that
  remains pending after settlement, so the scenario's pending assertion fails against base at
  baseline plus one; the repeated-call and late-signal outcomes are additionally asserted as
  preservation.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-cancel2'
  ```

### CT5

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-cancel2`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.acceptConnection`, `ServerHandle.close`, `ConnectionHandle.openStream`,
  `ConnectionHandle.acceptStream`, `ConnectionHandle.waitEstablished`,
  `ConnectionHandle.observation` including the additive
  `ConnectionObservation.cancelArmRegistrations`, `ConnectionHandle.shutdown`,
  `StreamHandle.read?`, `StreamHandle.write`, `StreamHandle.flush`, `StreamHandle.finish`,
  `StreamHandle.closed`, `ReadResult`, explicit `LeanIn.Runtime.Hooks`, a `HarnessClock`
  clock, and a deterministic stop task, over real loopback UDP endpoints and real TLS 1.3.
- **Observable outcome**: on a settled loopback pair with a seeded accepted client
  bidirectional stream whose exact named payload with FIN has already been delivered to the
  client, a client `StreamHandle.read?` call with an unfired stop and a future 100 ms deadline
  returns exactly `.ok (.data payload true)`. The `cancelArmRegistrations` observation
  captured before and after the call is unchanged at zero, `HarnessClock.pending` stays at the
  pre-call baseline, `Task.Join.waiterCount` on the stop cell is zero, the stream handle
  stays open, both connections stay `.established`, and a subsequent `read?` returns empty
  data without FIN. Teardown resolves `.ok ()` with no harness timers remaining.
- **Reachability / Base observation**: `new surface` at
  `d99d13e173099730ae58a1c92dffefda921f035e` for the additive public observation boundary
  `ConnectionObservation.cancelArmRegistrations`. Absence evidence: base `Types.lean`
  `ConnectionObservation` (lines 174-194) declares no `cancelArmRegistrations` field, and
  `grep -n "cancelArmRegistrations" packages/quic-driver/QuicDriver/Types.lean packages/quic-driver/QuicDriver/Session.lean packages/quic-driver/QuicDriver/Loop.lean`
  exits 1 with no output (0 hits). The compile probe
  `printf 'import QuicDriver\n#check (fun (o : QuicDriver.ConnectionObservation) => o.cancelArmRegistrations)\n' | (cd packages/quic-driver && lake env lean --load-dynlib=$PWD/.lake/packages/leanin/.lake/build/lib/libleanin_LeanIn.so --stdin)`
  exits 1 on base with `Invalid field \`cancelArmRegistrations\`` because the field is
  unknown. Detector-validity control: the same literal search
  `grep -nE "pendingStreamOpens|sendBufferReuses" packages/quic-driver/QuicDriver/Types.lean packages/quic-driver/QuicDriver/Session.lean packages/quic-driver/QuicDriver/Loop.lean`
  exits 0 with matches in `Types.lean` (lines 190 and 193), `Session.lean`, and `Loop.lean`,
  and the same compile probe resolving `o.pendingStreamOpens` and `o.sendBufferReuses`
  with `--load-dynlib` exits 0 and prints both field types on base. Equivalent-exposure check: the existing `ConnectionObservation` fields
  (`pendingStreamOpens`, `sendBufferReuses`), `TurnObservation` counters,
  `HarnessClock.pending`, and `Task.Join.waiterCount stop.cell` expose no per-operation
  cancellation-arm registration and remain at their pre-call baseline on the base
  immediate-data path, so none exposes the new no-arm guarantee under another name. No
  pre-fix red or cut is constructed for CT5; the base immediate-data behavior with existing
  fields alone returns the exact payload with FIN, pending baseline, and zero stop waiters.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-cancel2'
  ```

### CT6

- **Actor**: package consumer invoking `quic-driver-check --group contract/drv-st-cancel2`
  under `tests/driver-check.sh` with the runtime-generated credential paths exported.
- **Boundary**: public `QuicDriver.Client.start`, `QuicDriver.Server.start`,
  `ServerHandle.acceptConnection`, `ServerHandle.close`, `ConnectionHandle.openStream`,
  `ConnectionHandle.acceptStream`, `ConnectionHandle.waitEstablished`,
  `ConnectionHandle.closeApplication`, `ConnectionHandle.waitClosed`,
  `ConnectionHandle.observation`, `ConnectionHandle.shutdown`, `StreamHandle.read?`,
  `StreamHandle.write`, `StreamHandle.flush`, `StreamHandle.finish`, `StreamHandle.read`,
  `StreamHandle.closed`, `ReadResult`, `DriverError.engine .connectionClosed`, explicit
  `LeanIn.Runtime.Hooks`, a `HarnessClock` clock, and a deterministic
  `LeanIn.Task.Task Unit` stop, over real loopback UDP endpoints and real TLS 1.3.
- **Observable outcome**: on a settled loopback pair with a seeded accepted server-side
  bidirectional stream and no unread data, a server `StreamHandle.read?` call with an unfired
  stop and a future 100 ms deadline parks. After the deadline arm is observed
  (`baseline < pendingWhileArmed`), the client peer calls `closeApplication` with code
  `0x42` and reason `appbye`. The parked server read resolves exactly
  `.error (.engine .connectionClosed)` (not `.cancelled` or `.deadline`);
  `pendingAfterClose ≤ baseline` and `pendingAfterClose < pendingWhileArmed` (the losing
  deadline arm is retired); the stop cell has zero waiters; the server stream handle reports
  closed; the server connection observation reports `status == .closed` and exact peer close
  info `{ errorCode := 0x42, frameType := none, reason := appbye, source := .peer }`; a stop
  fired late is inert; teardown resolves `.ok ()` with no harness timers remaining.
- **Reachability / Base observation**: `red` at
  `d99d13e173099730ae58a1c92dffefda921f035e`; revised CT6 assertion decision record. Base server
  `StreamHandle.readBytes?` has no direct backend and goes through `beginRead`/reply Join plus
  `StreamCore.awaitReplyRace` (`Stream.lean:1303-1331` before race removal);
  `HarnessClock.clock.sleep` arms the losing expiry timer (`Runtime/Clock.lean:284-296`). On
  application close the server resolves the pending read reply with
  `.error (.engine .connectionClosed)`, but the reply winner does not retire the
  `clock.sleep` harness timer. Base re-red observed the typed close cause, no-waiter,
  handle/close-info, late-stop, and the three pending inequalities pass (engine timer drift
  masked the stale operation timer), while the scenario's own teardown assertion failed:
  `CT6: no harness timers remain after teardown: expected 0, observed 1` (exit 1). That
  own-teardown assertion failure is accepted as CT6's assertion red; fixed S2 retires the
  deadline arm and teardown observes `0`. Base isolate provenance is verified by production
  file hashes against `git show d99d13e:<path>` and base-build oleans, not the isolate's
  shared-gitdir `HEAD`.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-driver && lake build && bash tests/driver-check.sh --group contract/drv-st-cancel2'
  ```
