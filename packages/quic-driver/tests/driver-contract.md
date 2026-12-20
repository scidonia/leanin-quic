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
  and reads it exactly (before-control); with a server `read 8` parked, an unflushed client
  `tail` is buffered, and client `stopSending` with the configured `stopCode` resolves
  `.ok ()`. The parked read resolves exactly `.ok (.stopped stopCode)` (not `.data tail ...`),
  a further read returns the same, and server
  `write`/`flush`/`finish`/`reset`/`stopSending` return exactly
  `.error (.streamStopped stopCode)` with `closed` false. The server's peer reset reaches the
  client carrying the same code: client reads return `.ok (.reset stopCode)` and client
  `write`/`flush`/`finish`/`reset`/`stopSending` return exactly `.error (.streamReset
  stopCode)`.

  *Symmetric server stopSending*: on a server bidi stream the client reads the flushed
  payload exactly (before-control); with a client `read 8` parked, server `stopSending
  serverStopCode` resolves `.ok ()`, the parked read resolves `.ok (.stopped
  serverStopCode)`, client `write`/`flush`/`finish`/`reset`/`stopSending` return exactly
  `.error (.streamStopped serverStopCode)`, and the server then observes `.reset
  serverStopCode` on its read and `.streamReset serverStopCode` refusals.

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
  stream, client `closeApplication` sends the exact close info to the server and the client
  drain deadline fires on the harness clock; the server `waitClosed` resolves `.ok ()` with
  `status == .closed` and exact peer close info, the server handle's `closed` becomes true,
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
  `check/QuicDriverCheck/Contracts.lean`, `check/QuicDriverCheck/Contracts/*.lean`,
  `tests/driver-check.sh`, `tests/driver-contract.md`, `tests/contract-package.sh`,
  `tests/contract-root-ffi-free.sh`, and the three fixture bundles); package
  `lean-toolchain` is byte-identical to root `lean-toolchain` and equals
  `leanprover/lean4:v4.35.0`; package `lakefile.lean` sets `fixedToolchain := true` and
  `precompileImports := true`, has exact require lines `require quic from "../.."`,
  `require «quic-crypto» from "../quic-crypto"`, `require «leanin-quic» from "../leanin-quic"`,
  and `require «quic-tls» from "../quic-tls"`, declares `lean_lib QuicDriver` and
  `lean_exe «quic-driver-check»`, sets `moreLinkArgs := #["-lssl", "-lcrypto", "-luv"]` in
  the executable block, and does not name `openssl` in `moreLinkObjs`;
  `lake-manifest.json` parses with four direct path entries (`quic` `../..`,
  `«quic-crypto»` `../quic-crypto`, `«leanin-quic»` `../leanin-quic`, `«quic-tls»`
  `../quic-tls`, each `inherited: false` and `copy: false`) and exactly three transitive git
  entries `inherited: true` with exact URLs, subdirectories, input revs, and revisions:
  `«sc-crypto-ffi»` (`https://github.com/scidonia/sc-crypto-lean.git`,
  `packages/sc-crypto-ffi`, `v0.2.0`, `8541e02454cc9202f4bc681607d2ef726efc6662`), `tls`
  (`https://github.com/scidonia/sc-tls-lean.git`, `v0.8.0`,
  `766d720d0cc55416b634772b192f807265c2e6c2`), and `leanin`
  (`https://github.com/scidonia/leanin.git`, `v0.27.0`,
  `f6d09dae536d347972850f9231f586212bb702a4`); each fixture bundle exists and is non-empty,
  `git bundle verify` passes, and the bundle tags peel to those exact pinned commits; a
  fresh temporary copy of the worktree excludes `.git` and `.lake` at every depth and is
  byte-identical to the worktree files (excluding `.git`/`.lake`); three bare repositories
  are created from the bundles; under `GIT_CONFIG_COUNT=3` with each git URL rewritten via
  `GIT_CONFIG_KEY_n`/`GIT_CONFIG_VALUE_n` to `file://<bare>`, plus
  `GIT_CONFIG_GLOBAL=/dev/null`, `GIT_CONFIG_NOSYSTEM=1`, `GIT_ALLOW_PROTOCOL=file`, and
  `GIT_TERMINAL_PROMPT=0`, positive controls resolve `git ls-remote <url> refs/heads/main`
  to each pinned revision and the negative control `git ls-remote
  https://example.invalid/...` fails; `nix develop --offline "path:$TREE" -c bash -c 'cd
  packages/quic-driver && lake build && lake exe quic-driver-check'` exits 0 with output
  containing a line starting `ok   ` and a line starting `all checks passed (`; the fresh
  copy's materialized dependency checkouts at
  `packages/quic-driver/.lake/packages/{sc-crypto-ffi,leanin,tls}` have HEADs equal to the
  pinned revisions; temporary directories and files are removed on exit. The fixture
  bundles are offline source fixtures for the exact pinned dependencies.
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
