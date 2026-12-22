import Bench.Stats

/-!
# Live loopback benchmark legs

Legs 1, 2 (live views), 3 (datagrams per turn), 4 (live turn observation), and 5 (read
cancel/deadline race) establish real loopback UDP pairs over TLS 1.3 with temporary OpenSSL
credentials, a `HarnessClock`, and a high idle timeout. Only public `QuicDriver` operations and
public `ConnectionObservation`/`TurnObservation` counters are used; no production instrumentation
is added.
-/

namespace Bench

open QuicDriver

private def idleMs : Nat := 10_000_000

private def maxGuestStreams : Nat := 4096

private def maxGuestData : Nat := 16_777_216

structure CredentialFiles where
  ca : String
  serverCert : String
  serverKey : String
  clientCert : String
  clientKey : String

private def requireEnv (name : String) : IO String := do
  match ← IO.getEnv name with
  | some value =>
      if value.isEmpty then
        throw (IO.userError s!"required environment variable {name} is empty")
      else
        pure value
  | none => throw (IO.userError s!"required environment variable {name} is missing")

private def requireFile (name : String) (path : String) : IO String := do
  if ← (System.FilePath.mk path).pathExists then
    pure path
  else
    throw (IO.userError s!"{name} names a missing file: {path}")

/-- Read the five temporary credential paths named by the `QUIC_DRIVER_*` variables. -/
def readCredentials : IO CredentialFiles := do
  let ca ← requireFile "QUIC_DRIVER_CA" (← requireEnv "QUIC_DRIVER_CA")
  let serverCert ← requireFile "QUIC_DRIVER_SERVER_CERT" (← requireEnv "QUIC_DRIVER_SERVER_CERT")
  let serverKey ← requireFile "QUIC_DRIVER_SERVER_KEY" (← requireEnv "QUIC_DRIVER_SERVER_KEY")
  let clientCert ← requireFile "QUIC_DRIVER_CLIENT_CERT" (← requireEnv "QUIC_DRIVER_CLIENT_CERT")
  let clientKey ← requireFile "QUIC_DRIVER_CLIENT_KEY" (← requireEnv "QUIC_DRIVER_CLIENT_KEY")
  pure { ca := ca, serverCert := serverCert, serverKey := serverKey,
         clientCert := clientCert, clientKey := clientKey }

private def clientCredentials (files : CredentialFiles) : TlsCredentials :=
  { host := "localhost"
    caFile := some files.ca
    clientCertFile := some files.clientCert
    clientKeyFile := some files.clientKey }

private def serverCredentials (files : CredentialFiles) : TlsCredentials :=
  { host := ""
    caFile := some files.ca
    serverCertFile := some files.serverCert
    serverKeyFile := some files.serverKey }

private def clientScid : Quic.Bytes := [0x11, 0x22, 0x33, 0x44]

private def serverScid : Quic.Bytes := [0x55, 0x66, 0x77, 0x88]

private def initialDcid : Quic.Bytes := [0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, 0x57, 0x08]

private def alpnProtocol : Quic.Bytes := [0x68, 0x33]

private def varintOf (value : Nat) : Quic.Varint :=
  match Quic.Varint.ofNat? value with
  | .ok encoded => encoded
  | .error _ => ⟨0, by decide⟩

private def transportParameters (scid : Quic.Bytes) (idle maxStreams maxData : Nat) :
    Quic.TransportParameters :=
  { initialSourceConnectionId := some scid
    maxIdleTimeout := some (varintOf idle)
    initialMaxData := some (varintOf maxData)
    initialMaxStreamDataBidiLocal := some (varintOf maxData)
    initialMaxStreamDataBidiRemote := some (varintOf maxData)
    initialMaxStreamDataUni := some (varintOf maxData)
    initialMaxStreamsBidi := some (varintOf maxStreams)
    initialMaxStreamsUni := some (varintOf maxStreams) }

private def clientEngineConfig (idle maxStreams maxData : Nat) :
    Quic.Connection.Engine.Config :=
  { role := .client
    localTransportParameters := transportParameters clientScid idle maxStreams maxData
    initialDcid := initialDcid
    localInitialScid := clientScid
    originalDcid := initialDcid
    alpnProtocols := [alpnProtocol] }

private def serverEngineConfig (idle maxStreams maxData : Nat) :
    Quic.Connection.Engine.Config :=
  { role := .server
    localTransportParameters := transportParameters serverScid idle maxStreams maxData
    initialDcid := initialDcid
    localInitialScid := serverScid
    originalDcid := initialDcid
    alpnProtocols := [alpnProtocol] }

private def clientConfig (clock : LeanIn.Runtime.Clock) (files : CredentialFiles)
    (remoteAddr : Std.Net.SocketAddress) (idle maxStreams maxData : Nat) : ClientConfig :=
  { engineConfig := clientEngineConfig idle maxStreams maxData
    crypto := QuicCrypto.primitives
    credentials := clientCredentials files
    clock := clock
    remoteAddr := remoteAddr
    bindAddr := LeanIn.Runtime.loopback 0 }

private def serverConfig (clock : LeanIn.Runtime.Clock) (files : CredentialFiles)
    (idle maxStreams maxData : Nat) : ServerConfig :=
  { engineConfig := serverEngineConfig idle maxStreams maxData
    crypto := QuicCrypto.primitives
    credentials := serverCredentials files
    clock := clock
    bindAddr := LeanIn.Runtime.loopback 0 }

private structure Pair where
  server : ServerHandle
  client : ConnectionHandle
  serverConn : ConnectionHandle
  serverAddr : Std.Net.SocketAddress
  clientAddr : Std.Net.SocketAddress

private def establishPair (hc : LeanIn.Runtime.HarnessClock) (files : CredentialFiles)
    (options : SessionOptions := {}) : IOAsync Pair := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "Server.start"
    (Server.start (serverConfig clock files idleMs maxGuestStreams maxGuestData))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config := clientConfig clock files serverAddr idleMs maxGuestStreams maxGuestData
  let client ← mustDriver "Client.startWithOptions"
    (Client.startWithOptions config options)
  let clientAddr ← liftIO (ConnectionHandle.localAddr client)
  let serverConn ← mustDriver "ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "server waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  let _ ← mustDriver "client waitEstablished"
    (ConnectionHandle.waitEstablished client)
  pure { server := server, client := client, serverConn := serverConn,
         serverAddr := serverAddr, clientAddr := clientAddr }

private partial def settlePairQuiet (label : String)
    (client serverConn : ConnectionHandle) : IOAsync Unit := do
  let mut previousClient ← liftIO (ConnectionHandle.observation client)
  let mut previousServer ← liftIO (ConnectionHandle.observation serverConn)
  let mut stable := 0
  let mut round := 0
  while stable < 3 && round < 128 do
    let _ ← mustDriver s!"{label}: settle server turn"
      (ConnectionHandle.waitEstablished serverConn)
    let _ ← mustDriver s!"{label}: settle client turn"
      (ConnectionHandle.waitEstablished client)
    let currentClient ← liftIO (ConnectionHandle.observation client)
    let currentServer ← liftIO (ConnectionHandle.observation serverConn)
    if currentClient == previousClient && currentServer == previousServer then
      stable := stable + 1
    else
      stable := 0
    previousClient := currentClient
    previousServer := currentServer
    round := round + 1
  let clientObs ← liftIO (ConnectionHandle.observation client)
  let serverObs ← liftIO (ConnectionHandle.observation serverConn)
  liftIO <|
    ensure
      s!"{label}: both endpoints reached a settled confirmed established state with no traffic in flight"
      (stable >= 3
        && clientObs.status == Quic.Connection.Engine.Status.established
        && serverObs.status == Quic.Connection.Engine.Status.established
        && clientObs.handshakeConfirmed && serverObs.handshakeConfirmed)
  -- End on the client owner lane so the caller's next client operation passes its lane guard.
  let _ ← mustDriver s!"{label}: settle client turn"
    (ConnectionHandle.waitEstablished client)

private def assertPairHealthy (label : String) (pair : Pair) : IOAsync Unit := do
  let clientObs ← liftIO (ConnectionHandle.observation pair.client)
  let serverObs ← liftIO (ConnectionHandle.observation pair.serverConn)
  liftIO do
    ensureEq s!"{label}: client connection remains established"
      Quic.Connection.Engine.Status.established clientObs.status
    ensureEq s!"{label}: server connection remains established"
      Quic.Connection.Engine.Status.established serverObs.status
    ensure s!"{label}: client has no close information" clientObs.closeInfo.isNone
    ensure s!"{label}: server has no close information" serverObs.closeInfo.isNone

private def teardown (label : String) (hc : LeanIn.Runtime.HarnessClock) (pair : Pair) :
    IOAsync Unit := do
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO do
    ensureEq s!"{label}: server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq s!"{label}: client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq s!"{label}: server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq s!"{label}: no harness timers remain after teardown" (0 : Nat) pending

private def withPair (label : String) (hc : LeanIn.Runtime.HarnessClock)
    (files : CredentialFiles) (options : SessionOptions := {})
    (body : Pair → IOAsync Unit) : IOAsync Unit := do
  let pair ← establishPair hc files options
  let bodyOutcome ←
    try
      body pair
      pure (.ok () : Except IO.Error Unit)
    catch error =>
      pure (.error error)
  let teardownOutcome ←
    try
      teardown label hc pair
      pure (.ok () : Except IO.Error Unit)
    catch error =>
      pure (.error error)
  match bodyOutcome, teardownOutcome with
  | .ok (), .ok () => pure ()
  | .error bodyError, _ => throw bodyError
  | .ok (), .error teardownError => throw teardownError

private def deltaFields (floor : Stats) (samples : List Nat) : List (String × String) :=
  let st := statsOf samples
  [ ("delta_above_flush_mean_ns", toString (st.meanNs - floor.meanNs))
  , ("delta_above_flush_median_ns", toString (st.medianNs - floor.medianNs)) ]

private def seedAcceptedStream (label : String) (pair : Pair) :
    IOAsync (StreamHandle × StreamHandle) := do
  let streamC ← mustDriver s!"{label} open client bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let seed : Quic.Bytes := [0x73]
  let _ ← mustDriver s!"{label} client write seed" (StreamHandle.write streamC seed)
  let _ ← mustDriver s!"{label} client flush seed" (StreamHandle.flush streamC)
  let streamS ← mustDriver s!"{label} server accept stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  let seedResult ← mustDriver s!"{label} server read seed" (StreamHandle.read streamS 1)
  liftIO <|
    ensureEq s!"{label}: server reads the exact seed payload" (ReadResult.data seed false)
      seedResult
  let _ ← mustDriver s!"{label} client owner-lane barrier"
    (ConnectionHandle.waitEstablished pair.client)
  pure (streamC, streamS)

private def openFreshStreams (label : String) (count : Nat) (pair : Pair) :
    IOAsync (List StreamHandle) := do
  let mut streams : List StreamHandle := []
  let mut index := 0
  while index < count do
    let stream ← mustDriver s!"{label} prepare open stream {index}"
      (ConnectionHandle.openStream pair.client .bidi)
    streams := stream :: streams
    index := index + 1
  pure streams.reverse

private def prepareSeededStreams (label : String) (count : Nat) (pair : Pair) :
    IOAsync (List (StreamHandle × StreamHandle)) := do
  let mut streams : List (StreamHandle × StreamHandle) := []
  let mut index := 0
  while index < count do
    let pairStreams ← seedAcceptedStream s!"{label} seed {index}" pair
    streams := pairStreams :: streams
    index := index + 1
  pure streams.reverse

private def preparedStreamAt (label : String)
    (streams : List (StreamHandle × StreamHandle)) (index : Nat) : IOAsync StreamHandle := do
  match (streams.drop index).head? with
  | some (stream, _) => pure stream
  | none => throw (IO.userError s!"{label}: missing prepared stream at index {index}")

/-! ## Leg 1 — per-operation command mailbox + Join overhead -/

private def leg1Program (opts : Options) (floorRef : IO.Ref (Option Stats)) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  liftIO <|
    ensure
      "leg1: warmup+iterations must be <= 1000 to fit the configured peer MAX_STREAMS credit 4096"
      (opts.warmup + opts.iterations <= 1000)
  withPair "leg1" hc files {} fun pair => do
    settlePairQuiet "leg1" pair.client pair.serverConn

    -- Command/Join floor: flush on an open stream with an empty send buffer. The stream is
    -- seeded and accepted first so every later seeded stream advances the peer's stream ID
    -- sequence without a gap.
    let (floorStream, _) ← seedAcceptedStream "leg1 flush_empty" pair
    let flushFloor ← collectAsyncSamples opts.warmup opts.iterations fun _ => do
      let (_, ns) ← timeDriver "leg1 flush_empty" (StreamHandle.flush floorStream)
      pure ns
    let floorStats := statsOf flushFloor
    liftIO do
      floorRef.set (some floorStats)
      printRecord 1 "flush_empty" opts.warmup opts.iterations [] flushFloor

    -- Read command floor: maxBytes = 0 returns the current engine read result immediately.
    let readZero ← collectAsyncSamples opts.warmup opts.iterations fun _ => do
      let (result, ns) ← timeDriver "leg1 read_zero" (StreamHandle.read floorStream 0)
      match result with
      | .data bytes fin =>
          if !bytes.isEmpty || fin then
            throw (IO.userError "leg1 read_zero: expected empty non-FIN data result")
      | other =>
          throw (IO.userError s!"leg1 read_zero: unexpected read result {reprStr other}")
      pure ns
    liftIO do
      let st := statsOf readZero
      printRecord 1 "read_zero" opts.warmup opts.iterations
        [ ("delta_above_flush_mean_ns", toString (st.meanNs - floorStats.meanNs))
        , ("delta_above_flush_median_ns", toString (st.medianNs - floorStats.medianNs)) ]
        readZero

    -- finish: fresh seeded streams prepared ahead; one finish per stream.
    let finishCount := opts.warmup + opts.iterations
    let finishStreams ← prepareSeededStreams "leg1 finish" finishCount pair
    let finishSamples ← collectAsyncSamples opts.warmup opts.iterations fun index => do
      let stream ← preparedStreamAt "leg1 finish" finishStreams index
      let (_, ns) ← timeDriver "leg1 finish" (StreamHandle.finish stream)
      pure ns
    liftIO <| printRecord 1 "finish" opts.warmup opts.iterations
      (deltaFields floorStats finishSamples) finishSamples

    -- reset: fresh seeded streams prepared ahead; one reset per stream.
    let resetStreams ← prepareSeededStreams "leg1 reset" finishCount pair
    let resetSamples ← collectAsyncSamples opts.warmup opts.iterations fun index => do
      let stream ← preparedStreamAt "leg1 reset" resetStreams index
      let (_, ns) ← timeDriver "leg1 reset" (StreamHandle.reset stream 0)
      pure ns
    liftIO <| printRecord 1 "reset" opts.warmup opts.iterations
      (deltaFields floorStats resetSamples) resetSamples

    -- stopSending: fresh seeded streams prepared ahead; one stopSending per stream.
    let stopStreams ← prepareSeededStreams "leg1 stopSending" finishCount pair
    let stopSamples ← collectAsyncSamples opts.warmup opts.iterations fun index => do
      let stream ← preparedStreamAt "leg1 stopSending" stopStreams index
      let (_, ns) ← timeDriver "leg1 stopSending" (StreamHandle.stopSending stream 0)
      pure ns
    liftIO <| printRecord 1 "stopSending" opts.warmup opts.iterations
      (deltaFields floorStats stopSamples) stopSamples

    -- Flush with buffered data: write 16 bytes, time flush, then one owner-lane barrier.
    let (flushDataStream, _) ← seedAcceptedStream "leg1 flush_data" pair
    let flushPayload := mkPayloadBytes 16
    let obsBeforeFlushData ← liftIO (ConnectionHandle.observation pair.client)
    let flushData ← collectAsyncSamples opts.warmup opts.iterations fun _ => do
      let _ ← mustDriver "leg1 flush_data prepare write"
        (StreamHandle.write flushDataStream flushPayload)
      let (_, ns) ← timeDriver "leg1 flush_data" (StreamHandle.flush flushDataStream)
      let _ ← mustDriver "leg1 flush_data barrier"
        (ConnectionHandle.waitEstablished pair.client)
      pure ns
    let obsAfterFlushData ← liftIO (ConnectionHandle.observation pair.client)
    liftIO do
      ensure "leg1 flush_data sends traffic"
        (obsAfterFlushData.datagramsSent > obsBeforeFlushData.datagramsSent)
      printRecord 1 "flush_data" opts.warmup opts.iterations
        (deltaFields floorStats flushData) flushData

    -- Read available stream data: peer writes and finishes a prepared payload; timed reads
    -- consume it without waiting on the network.
    let (readStreamC, readStreamS) ← seedAcceptedStream "leg1 read_data" pair
    let readChunk := 64
    let totalReads := opts.warmup + opts.iterations
    let readPayload := mkPayloadBytes (totalReads * readChunk)
    let obsBeforeRead ← liftIO (ConnectionHandle.observation pair.client)
    let mut offset := 0
    while offset < readPayload.length do
      let part := (readPayload.drop offset).take 4096
      let _ ← mustDriver "leg1 read_data peer write" (StreamHandle.write readStreamS part)
      let _ ← mustDriver "leg1 read_data peer flush" (StreamHandle.flush readStreamS)
      offset := offset + part.length
    -- Bounded peer/observation barrier until the client has received the payload bytes.
    let mut previous ← liftIO (ConnectionHandle.observation pair.client)
    let mut advanced := false
    let mut stable := 0
    let mut rounds := 0
    while !(advanced && stable >= 3) && rounds < 256 do
      let _ ← mustDriver "leg1 read_data barrier server"
        (ConnectionHandle.waitEstablished pair.serverConn)
      let _ ← mustDriver "leg1 read_data barrier client"
        (ConnectionHandle.waitEstablished pair.client)
      let current ← liftIO (ConnectionHandle.observation pair.client)
      if current.bytesReceived >= obsBeforeRead.bytesReceived + readPayload.length then
        advanced := true
      if advanced then
        if current == previous then stable := stable + 1 else stable := 0
      previous := current
      rounds := rounds + 1
    liftIO do
      ensure "leg1 read_data client received the prepared payload bytes" advanced
      ensure "leg1 read_data observation settled" (stable >= 3)
    let receivedRef ← liftIO (IO.mkRef ([] : Quic.Bytes))
    let readData ← collectAsyncSamples opts.warmup opts.iterations fun _ => do
      let (result, ns) ← timeDriver "leg1 read_data" (StreamHandle.read readStreamC readChunk)
      match result with
      | .data bytes fin =>
          if bytes.isEmpty then
            throw (IO.userError "leg1 read_data: expected non-empty data during timed reads")
          if bytes.length > readChunk || fin then
            throw (IO.userError "leg1 read_data: unexpected read length or FIN during timed reads")
          liftIO (receivedRef.modify fun acc => acc ++ bytes)
          pure ns
      | .reset code =>
          throw (IO.userError s!"leg1 read_data: unexpected reset result code {code}")
      | .stopped code =>
          throw (IO.userError s!"leg1 read_data: unexpected stopped result code {code}")
    let received ← liftIO receivedRef.get
    liftIO do
      ensureEq "leg1 read_data consumes the exact prepared payload bytes"
        readPayload.length received.length
      ensureEq "leg1 read_data payload bytes match" readPayload received
      printRecord 1 "read_data" opts.warmup opts.iterations
        (deltaFields floorStats readData) readData

    -- openStream: command + owner-lane execution + Join + local close outside timing. Local
    -- closes emit no wire frame, so this local-ID-only sweep runs after all seeded wire streams.
    let openStreamSamples ← collectAsyncSamples opts.warmup opts.iterations fun _ => do
      let (stream, ns) ← timeDriver "leg1 openStream"
        (ConnectionHandle.openStream pair.client .bidi)
      let _ ← mustDriver "leg1 openStream close" (StreamHandle.close stream)
      pure ns
    liftIO <| printRecord 1 "openStream" opts.warmup opts.iterations
      (deltaFields floorStats openStreamSamples) openStreamSamples
    assertPairHealthy "leg1" pair

/-- Run leg 1 and return the measured empty-command flush floor. -/
def runLeg1 (opts : Options) : IO Stats := do
  let floorRef ← IO.mkRef (none : Option Stats)
  match ← runBenchScenario "leg1" (leg1Program opts floorRef) with
  | .error message => throw (IO.userError message)
  | .ok () =>
      match ← floorRef.get with
      | some stats => pure stats
      | none => throw (IO.userError "leg1: no flush floor was recorded")

/-! ## Leg 2 live — directional views over loopback -/

private partial def readViewExact (label : String) (stream : StreamHandle)
    (expected : Quic.Bytes) : IOAsync Quic.Bytes := do
  let mut acc : Quic.Bytes := []
  let mut fuel := 128
  while acc.length < expected.length && fuel > 0 do
    let remaining := expected.length - acc.length
    let result ← mustDriver s!"{label} readView.read"
      (LeanIn.Net.ConnectedStream.read QuicDriver.readView stream (UInt64.ofNat remaining))
    match result with
    | none =>
        throw (IO.userError s!"{label}: readView returned none before the expected payload")
    | some chunk =>
        acc := acc ++ chunk.toList
    fuel := fuel - 1
  liftIO do
    ensure s!"{label}: readView read completed within the bounded fuel" (fuel > 0)
    ensureEq s!"{label}: readView bytes equal the sent payload" expected acc
  pure acc

private def leg2LiveProgram (opts : Options) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  withPair "leg2-live" hc files {} fun pair => do
    settlePairQuiet "leg2-live" pair.client pair.serverConn
    for size in opts.sizes do
      let payloadBytes := mkPayloadBytes size
      let chunkSize := Nat.min size 4096
      let chunkCount := (size + chunkSize - 1) / chunkSize
      let chunkPairs : List (Quic.Bytes × ByteArray) :=
        (List.range chunkCount).map fun index =>
          let partBytes := (payloadBytes.drop (index * chunkSize)).take chunkSize
          (partBytes, ByteArray.mk partBytes.toArray)
      let clientStream ← mustDriver s!"leg2-live size {size} open client stream"
        (ConnectionHandle.openStream pair.client .bidi)
      let seed : Quic.Bytes := [0x73]
      let _ ← mustDriver s!"leg2-live size {size} client seed write"
        (StreamHandle.write clientStream seed)
      let _ ← mustDriver s!"leg2-live size {size} client seed flush"
        (StreamHandle.flush clientStream)
      let serverStream ← mustDriver s!"leg2-live size {size} server accept"
        (ConnectionHandle.acceptStream pair.serverConn)
      let _ ← mustDriver s!"leg2-live size {size} server seed read"
        (StreamHandle.read serverStream 1)
      let roundtrip ← collectAsyncSamples opts.warmup opts.iterations fun _ => do
        let mut totalNs := 0
        let mut received : Quic.Bytes := []
        let mut chunkIndex := 0
        while chunkIndex < chunkPairs.length do
          match (chunkPairs.drop chunkIndex).head? with
          | none =>
              throw (IO.userError s!"leg2-live size {size}: missing chunk {chunkIndex}")
          | some (expectedChunk, chunkArray) =>
              let chunkStart ← liftIO IO.monoNanosNow
              let accepted ← mustDriver s!"leg2-live size {size} writeView.write"
                (LeanIn.Net.ConnectedStream.write QuicDriver.writeView clientStream chunkArray)
              liftIO <| ensureEq
                s!"leg2-live size {size}: writeView accepted every chunk byte"
                expectedChunk.length accepted
              let _ ← mustDriver s!"leg2-live size {size} writeView.flush"
                (LeanIn.Net.ConnectedStream.flush QuicDriver.writeView clientStream)
              let got ← readViewExact s!"leg2-live size {size}" serverStream expectedChunk
              let chunkStop ← liftIO IO.monoNanosNow
              totalNs := totalNs + (chunkStop - chunkStart)
              received := received ++ got
              -- The server-side read may resume on another carrier worker; return to the
              -- client owner lane outside the timed chunk before the next write.
              let _ ← mustDriver s!"leg2-live size {size} client lane barrier"
                (ConnectionHandle.waitEstablished pair.client)
          chunkIndex := chunkIndex + 1
        liftIO <| ensureEq s!"leg2-live size {size}: received bytes equal the sent payload"
          payloadBytes received
        pure totalNs
      liftIO do
        let st := statsOf roundtrip
        printRecord 2 "live_view_roundtrip" opts.warmup opts.iterations
          [ ("size", toString size)
          , ("write_chunk_size", toString chunkSize)
          , ("write_chunks", toString chunkCount)
          , ("write_conversion_bytes", toString (writeConversionBytes size))
          , ("write_append_copy_bytes", toString (writeAppendCopyBytes 0 size))
          , ("flush_compare_bytes", toString (flushCompareBytes size))
          , ("flush_drop_bytes", toString (flushDropBytes size size))
          , ("read_conversion_bytes", toString size)
          , ("account_total_bytes", toString (writeConversionBytes size
              + writeAppendCopyBytes 0 size + flushCompareBytes size
              + flushDropBytes size size + size))
          , ("ns_per_byte_milli",
              toString (if st.count * size == 0 then 0
                else (st.totalNs * 1000) / (st.count * size))) ]
          roundtrip
    assertPairHealthy "leg2-live" pair

def leg2LiveScenario (opts : Options) : IO Unit := do
  match ← runBenchScenario "leg2-live" (leg2LiveProgram opts) with
  | .ok () => pure ()
  | .error message => throw (IO.userError message)

/-! ## Leg 3 — live datagrams per turn and bytes copied -/

private partial def drainToLength (label : String) (stream : StreamHandle)
    (target : Nat) (acc : Quic.Bytes) (fuel : Nat) : IOAsync Quic.Bytes := do
  if acc.length >= target then
    pure acc
  else if fuel == 0 then
    throw (IO.userError
      s!"{label}: read drain did not reach {target} bytes within the bounded fuel")
  else
    let result ← mustDriver s!"{label} server read" (StreamHandle.read stream 4096)
    match result with
    | .data bytes _ =>
        drainToLength label stream target (acc ++ bytes) (fuel - 1)
    | .reset code =>
        throw (IO.userError s!"{label}: unexpected reset read result code {code}")
    | .stopped code =>
        throw (IO.userError s!"{label}: unexpected stopped read result code {code}")

private def transferChunks (label : String) (pair : Pair) (chunks chunkSize : Nat) :
    IOAsync Quic.Bytes := do
  let streamC ← mustDriver s!"{label} open client bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let mut sentPayload : Quic.Bytes := []
  let mut receivedPayload : Quic.Bytes := []
  let mut serverStream? : Option StreamHandle := none
  let mut index := 0
  while index < chunks do
    let chunk := mkPayloadBytes chunkSize
    let _ ← mustDriver s!"{label} write chunk {index}"
      (StreamHandle.write streamC chunk)
    let _ ← mustDriver s!"{label} flush chunk {index}"
      (StreamHandle.flush streamC)
    sentPayload := sentPayload ++ chunk
    match serverStream? with
    | none =>
        let streamS ← mustDriver s!"{label} server accept"
          (ConnectionHandle.acceptStream pair.serverConn)
        serverStream? := some streamS
    | some _ => pure ()
    let streamS ←
      match serverStream? with
      | some stream => pure stream
      | none => throw (IO.userError s!"{label}: missing server stream handle")
    receivedPayload ←
      drainToLength s!"{label} chunk {index}" streamS sentPayload.length
        receivedPayload 64
    liftIO <|
      ensureEq s!"{label} chunk {index}: received length matches sent length"
        sentPayload.length receivedPayload.length
    let _ ← mustDriver s!"{label} chunk {index} client lane barrier"
      (ConnectionHandle.waitEstablished pair.client)
    index := index + 1
  let _ ← mustDriver s!"{label} client finish stream" (StreamHandle.finish streamC)
  let streamS ←
    match serverStream? with
    | some stream => pure stream
    | none => throw (IO.userError s!"{label}: missing server stream handle after chunks")
  let mut finSeen := false
  let mut fuel := 64
  while !finSeen && fuel > 0 do
    let result ← mustDriver s!"{label} server FIN read" (StreamHandle.read streamS 4096)
    match result with
    | .data bytes fin =>
        receivedPayload := receivedPayload ++ bytes
        finSeen := fin
    | .reset code =>
        throw (IO.userError s!"{label}: unexpected reset read result code {code}")
    | .stopped code =>
        throw (IO.userError s!"{label}: unexpected stopped read result code {code}")
    fuel := fuel - 1
  liftIO do
    ensure s!"{label}: observed FIN within the bounded read fuel" finSeen
    ensureEq s!"{label}: received payload equals sent payload" sentPayload receivedPayload
  pure sentPayload

private def leg3Program (opts : Options) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let neutralHook : TurnHook := fun _ => { actions := [] }
  let options : SessionOptions := { hook := some neutralHook, turnConfig := {} }
  withPair "leg3" hc files options fun pair => do
    settlePairQuiet "leg3" pair.client pair.serverConn
    let clientObsBefore ← liftIO (ConnectionHandle.observation pair.client)
    let serverObsBefore ← liftIO (ConnectionHandle.observation pair.serverConn)
    let turnBefore ← liftIO (ConnectionHandle.turnObservation pair.client)
    let chunks := 16
    let chunkSize := 4096
    let payload ← transferChunks "leg3" pair chunks chunkSize
    settlePairQuiet "leg3 after" pair.client pair.serverConn
    let clientObsAfter ← liftIO (ConnectionHandle.observation pair.client)
    let serverObsAfter ← liftIO (ConnectionHandle.observation pair.serverConn)
    let turnAfter ← liftIO (ConnectionHandle.turnObservation pair.client)
    let dSent := clientObsAfter.datagramsSent - clientObsBefore.datagramsSent
    let dRecv := clientObsAfter.datagramsReceived - clientObsBefore.datagramsReceived
    let dBytesSent := clientObsAfter.bytesSent - clientObsBefore.bytesSent
    let dBytesRecv := clientObsAfter.bytesReceived - clientObsBefore.bytesReceived
    let dOwnerTurns := turnAfter.ownerTurns - turnBefore.ownerTurns
    let dHookInvocations := turnAfter.hookInvocations - turnBefore.hookInvocations
    let hwEventsBefore := turnBefore.batchEventsHighWater
    let hwEventsAfter := turnAfter.batchEventsHighWater
    let hwPacketsBefore := turnBefore.batchPacketsHighWater
    let hwPacketsAfter := turnAfter.batchPacketsHighWater
    let hwActionsBefore := turnBefore.batchActionsHighWater
    let hwActionsAfter := turnAfter.batchActionsHighWater
    let appBytes := chunks * chunkSize
    liftIO do
      ensureEq "leg3: peer payload length equals the bounded workload"
        appBytes payload.length
      ensure "leg3: client sent nonzero datagrams" (dSent > 0)
      ensure "leg3: client received nonzero datagrams" (dRecv > 0)
      ensure "leg3: client sent nonzero wire bytes" (dBytesSent > 0)
      ensure "leg3: client received nonzero wire bytes" (dBytesRecv > 0)
      ensure "leg3: client bytesSent >= datagramsSent on active traffic"
        (dBytesSent >= dSent)
      ensure "leg3: client bytesReceived >= datagramsReceived on active traffic"
        (dBytesRecv >= dRecv)
      ensure "leg3: server bytesSent >= datagramsSent on active traffic"
        (serverObsAfter.bytesSent - serverObsBefore.bytesSent
          >= serverObsAfter.datagramsSent - serverObsBefore.datagramsSent)
      ensure "leg3: server bytesReceived >= datagramsReceived on active traffic"
        (serverObsAfter.bytesReceived - serverObsBefore.bytesReceived
          >= serverObsAfter.datagramsReceived - serverObsBefore.datagramsReceived)
      ensure "leg3: non-idle owner turns advanced" (dOwnerTurns > 0)
      ensure "leg3: hook invocations advanced" (dHookInvocations > 0)
      ensureEq "leg3: hookInvocations delta equals ownerTurns delta"
        dOwnerTurns dHookInvocations
      ensure "leg3: events high-water is nonzero" (hwEventsAfter > 0)
      ensure "leg3: events high-water stays within the default cap" (hwEventsAfter <= 64)
      ensure "leg3: packets high-water is nonzero" (hwPacketsAfter > 0)
      ensure "leg3: packets high-water stays within the default cap" (hwPacketsAfter <= 16)
      ensure "leg3: actions high-water stays within the default cap" (hwActionsAfter <= 64)
      printEventRecord 3 "live_workload" opts.warmup opts.iterations
        [ ("chunks", toString chunks)
        , ("chunk_bytes", toString chunkSize)
        , ("payload_bytes", toString appBytes)
        , ("datagrams_sent_delta", toString dSent)
        , ("datagrams_received_delta", toString dRecv)
        , ("bytes_sent_delta", toString dBytesSent)
        , ("bytes_received_delta", toString dBytesRecv)
        , ("owner_turns_delta", toString dOwnerTurns)
        , ("hook_invocations_delta", toString dHookInvocations)
        , ("events_hw_before", toString hwEventsBefore)
        , ("events_hw_after", toString hwEventsAfter)
        , ("events_hw_delta", toString (hwEventsAfter - hwEventsBefore))
        , ("packets_hw_before", toString hwPacketsBefore)
        , ("packets_hw_after", toString hwPacketsAfter)
        , ("packets_hw_delta", toString (hwPacketsAfter - hwPacketsBefore))
        , ("actions_hw_before", toString hwActionsBefore)
        , ("actions_hw_after", toString hwActionsAfter)
        , ("actions_hw_delta", toString (hwActionsAfter - hwActionsBefore))
        , ("datagrams_sent_per_turn", fixed3 dSent dOwnerTurns)
        , ("datagrams_received_per_turn", fixed3 dRecv dOwnerTurns)
        , ("datagrams_total_per_turn", fixed3 (dSent + dRecv) dOwnerTurns)
        , ("bytes_sent_per_datagram", fixed3 dBytesSent dSent)
        , ("bytes_received_per_datagram", fixed3 dBytesRecv dRecv)
        , ("wire_bytes_per_turn", fixed3 (dBytesSent + dBytesRecv) dOwnerTurns)
        , ("account_app_write_conversion_bytes", toString appBytes)
        , ("account_app_write_append_copy_bytes", toString appBytes)
        , ("account_app_flush_compare_bytes", toString appBytes)
        , ("account_app_flush_drop_bytes", "0")
        , ("account_wire_sent_bytes", toString dBytesSent)
        , ("account_wire_received_bytes", toString dBytesRecv) ]
    assertPairHealthy "leg3" pair

def leg3Scenario (opts : Options) : IO Unit := do
  match ← runBenchScenario "leg3" (leg3Program opts) with
  | .ok () => pure ()
  | .error message => throw (IO.userError message)

/-! ## Leg 4 live — live turn observation with a hooked action -/

private def leg4LiveProgram (opts : Options) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let liveSid1 : Quic.StreamId := ⟨1, by decide⟩
  let hook : TurnHook := fun _ => { actions := [.flush liveSid1] }
  let config : TurnConfig :=
    { maxEventsPerTurn := 64, maxPacketsPerTurn := 16, maxActionsPerTurn := 64 }
  let options : SessionOptions := { hook := some hook, turnConfig := config }
  withPair "leg4-live" hc files options fun pair => do
    settlePairQuiet "leg4-live" pair.client pair.serverConn
    let turnBefore ← liftIO (ConnectionHandle.turnObservation pair.client)
    let _ ← transferChunks "leg4-live" pair 4 64
    settlePairQuiet "leg4-live after" pair.client pair.serverConn
    let turnAfter ← liftIO (ConnectionHandle.turnObservation pair.client)
    let dTurns := turnAfter.ownerTurns - turnBefore.ownerTurns
    let dHooks := turnAfter.hookInvocations - turnBefore.hookInvocations
    liftIO do
      ensure "leg4-live: non-idle owner turns advanced" (dTurns > 0)
      ensure "leg4-live: hook invocations advanced" (dHooks > 0)
      ensureEq "leg4-live: hookInvocations delta equals ownerTurns delta"
        dTurns dHooks
      ensure "leg4-live: events high-water is nonzero"
        (turnAfter.batchEventsHighWater > 0)
      ensure "leg4-live: events high-water stays within the configured cap"
        (turnAfter.batchEventsHighWater <= config.maxEventsPerTurn)
      ensure "leg4-live: packets high-water is nonzero"
        (turnAfter.batchPacketsHighWater > 0)
      ensure "leg4-live: packets high-water stays within the configured cap"
        (turnAfter.batchPacketsHighWater <= config.maxPacketsPerTurn)
      ensure "leg4-live: actions high-water is nonzero"
        (turnAfter.batchActionsHighWater > 0)
      ensure "leg4-live: actions high-water stays within the configured cap"
        (turnAfter.batchActionsHighWater <= config.maxActionsPerTurn)
      printEventRecord 4 "live_turn_observation" opts.warmup opts.iterations
        [ ("owner_turns_delta", toString dTurns)
        , ("hook_invocations_delta", toString dHooks)
        , ("events_hw_before", toString turnBefore.batchEventsHighWater)
        , ("events_hw_after", toString turnAfter.batchEventsHighWater)
        , ("packets_hw_before", toString turnBefore.batchPacketsHighWater)
        , ("packets_hw_after", toString turnAfter.batchPacketsHighWater)
        , ("actions_hw_before", toString turnBefore.batchActionsHighWater)
        , ("actions_hw_after", toString turnAfter.batchActionsHighWater)
        , ("events_cap", toString config.maxEventsPerTurn)
        , ("packets_cap", toString config.maxPacketsPerTurn)
        , ("actions_cap", toString config.maxActionsPerTurn) ]
    assertPairHealthy "leg4-live" pair

def leg4LiveScenario (opts : Options) : IO Unit := do
  match ← runBenchScenario "leg4-live" (leg4LiveProgram opts) with
  | .ok () => pure ()
  | .error message => throw (IO.userError message)

/-! ## Leg 5 — read cancel/deadline spawn race cost -/

private def currentPush : IOAsync (LeanIn.Task.Item → BaseIO Unit) :=
  LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.push

private def newStop : IOAsync (LeanIn.Task.Task Unit) := do
  let cell ← liftIO (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let token ← liftIO LeanIn.Task.Cancel.new
  pure (LeanIn.Task.Task.mk cell token)

private def fireStop (stop : LeanIn.Task.Task Unit) : IOAsync Unit := do
  let push ← currentPush
  liftIO (LeanIn.Task.Task.cancel stop push ())

private partial def waitDeadlineArmed (label : String)
    (hc : LeanIn.Runtime.HarnessClock) (handle : ConnectionHandle)
    (baseline : Nat) (fuel : Nat := 64) : IOAsync Unit := do
  if fuel == 0 then
    throw (IO.userError s!"{label}: deadline timer was not armed within the bounded turns")
  else
    let _ ← mustDriver s!"{label} deadline-arm turn"
      (ConnectionHandle.waitEstablished handle)
    let pendingNow ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
    if pendingNow > baseline then
      pure ()
    else
      waitDeadlineArmed label hc handle baseline (fuel - 1)

private partial def advanceTo (label : String)
    (hc : LeanIn.Runtime.HarnessClock) (target : Nat) (fuel : Nat := 128) : IOAsync Unit := do
  let now ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  if now >= target then
    pure ()
  else if fuel == 0 then
    throw (IO.userError s!"{label}: harness clock did not reach the deadline target")
  else
    let _ ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
    advanceTo label hc target (fuel - 1)

private partial def awaitPeerData (label : String) (handle : ConnectionHandle)
    (before : ConnectionObservation) : IOAsync Unit := do
  let mut previous := before
  let mut advanced := false
  let mut stable := 0
  let mut rounds := 0
  while !(advanced && stable >= 3) && rounds < 128 do
    let _ ← mustDriver s!"{label} command turn" (ConnectionHandle.waitEstablished handle)
    let current ← liftIO (ConnectionHandle.observation handle)
    if current.datagramsReceived > before.datagramsReceived then
      advanced := true
    if advanced then
      if current == previous then
        stable := stable + 1
      else
        stable := 0
    previous := current
    rounds := rounds + 1
  let finalObs ← liftIO (ConnectionHandle.observation handle)
  liftIO do
    ensure s!"{label}: received a datagram after the peer write" advanced
    ensure s!"{label}: observation settled across consecutive command turns" (stable >= 3)
    ensureEq s!"{label}: connection remains established at the barrier"
      Quic.Connection.Engine.Status.established finalObs.status

private def leg5Program (opts : Options) (floor? : Option Stats) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  withPair "leg5" hc files {} fun pair => do
    settlePairQuiet "leg5" pair.client pair.serverConn
    let (streamC, streamS) ← seedAcceptedStream "leg5" pair
    let clock := LeanIn.Runtime.HarnessClock.clock hc

    let (floorStats, floorSource) ←
      match floor? with
      | some stats => pure (stats, "leg1")
      | none =>
          let floorSamples ← collectAsyncSamples opts.warmup opts.iterations fun _ => do
            let (_, ns) ← timeDriver "leg5 inline floor flush_empty"
              (StreamHandle.flush streamC)
            pure ns
          liftIO (printRecord 5 "flush_empty" opts.warmup opts.iterations [] floorSamples)
          pure (statsOf floorSamples, "inline_leg5")

    -- Pre-fired stop: the stop task is resolved before `read?` starts.
    let cancelHooks ← liftIO LeanIn.Runtime.Hooks.new
    let cancelPreSamples ← collectAsyncSamples opts.warmup opts.iterations fun _ => do
      let stop ← newStop
      fireStop stop
      let start ← liftIO IO.monoNanosNow
      let result ← captureDriver (StreamHandle.read? streamC 8 cancelHooks clock stop none)
      let stopTime ← liftIO IO.monoNanosNow
      match result with
      | .error .cancelled => pure ()
      | other =>
          throw (IO.userError
            s!"leg5 cancel_prefired: expected .error .cancelled, observed {reprStr other}")
      let pendingHooks ← liftIO (LeanIn.Runtime.pending cancelHooks)
      liftIO <| ensureEq "leg5 cancel_prefired: no hooks registrations remain"
        (0 : Nat) pendingHooks
      let closed ← liftIO (StreamHandle.closed streamC)
      liftIO <| ensure "leg5 cancel_prefired: stream handle stays open" (!closed)
      pure (stopTime - start)
    let cancelPreStats := statsOf cancelPreSamples
    liftIO <| printRecord 5 "cancel_prefired" opts.warmup opts.iterations
      [ ("spawned_tasks", "2")
      , ("withdraw_roundtrips", "1")
      , ("floor_source", floorSource)
      , ("delta_above_floor_mean_ns",
          toString (cancelPreStats.meanNs - floorStats.meanNs))
      , ("delta_above_floor_median_ns",
          toString (cancelPreStats.medianNs - floorStats.medianNs)) ]
      cancelPreSamples

    -- Stop fired after the read has parked: owner-lane wake + spawn/race/withdraw.
    let afterParkHooks ← liftIO LeanIn.Runtime.Hooks.new
    let cancelAfterSamples ← collectAsyncSamples opts.warmup opts.iterations fun _ => do
      let stop ← newStop
      let readTask ← spawnIOAsync
        (captureDriver (StreamHandle.read? streamC 8 afterParkHooks clock stop none))
      let _ ← mustDriver "leg5 cancel_after_park: park barrier 1"
        (ConnectionHandle.waitEstablished pair.client)
      let _ ← mustDriver "leg5 cancel_after_park: park barrier 2"
        (ConnectionHandle.waitEstablished pair.client)
      let start ← liftIO IO.monoNanosNow
      fireStop stop
      let result ← awaitAsync readTask
      let stopTime ← liftIO IO.monoNanosNow
      match result with
      | .error .cancelled => pure ()
      | other =>
          throw (IO.userError
            s!"leg5 cancel_after_park: expected .error .cancelled, observed {reprStr other}")
      let pendingHooks ← liftIO (LeanIn.Runtime.pending afterParkHooks)
      liftIO <| ensureEq "leg5 cancel_after_park: no hooks registrations remain"
        (0 : Nat) pendingHooks
      let closed ← liftIO (StreamHandle.closed streamC)
      liftIO <| ensure "leg5 cancel_after_park: stream handle stays open" (!closed)
      pure (stopTime - start)
    let cancelAfterStats := statsOf cancelAfterSamples
    liftIO <| printRecord 5 "cancel_after_park" opts.warmup opts.iterations
      [ ("spawned_tasks", "2")
      , ("withdraw_roundtrips", "1")
      , ("floor_source", floorSource)
      , ("delta_above_floor_mean_ns",
          toString (cancelAfterStats.meanNs - floorStats.meanNs))
      , ("delta_above_floor_median_ns",
          toString (cancelAfterStats.medianNs - floorStats.medianNs)) ]
      cancelAfterSamples

    -- Deadline race: arm a bounded virtual deadline, advance to expiry, time settlement.
    let deadlineMs := 100
    let deadline := some (Std.Time.Millisecond.Offset.ofNat deadlineMs)
    let deadlineSamples ← collectAsyncSamples opts.warmup opts.iterations fun _ => do
      let stop ← newStop
      let hooks ← liftIO LeanIn.Runtime.Hooks.new
      let baseline ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
      let nowBefore ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
      let readTask ← spawnIOAsync
        (captureDriver (StreamHandle.read? streamC 8 hooks clock stop deadline))
      waitDeadlineArmed "leg5 deadline" hc pair.client baseline
      let target := nowBefore + deadlineMs * 1000000
      let start ← liftIO IO.monoNanosNow
      advanceTo "leg5 deadline" hc target
      let result ← awaitAsync readTask
      let stopTime ← liftIO IO.monoNanosNow
      match result with
      | .error .deadline => pure ()
      | other =>
          throw (IO.userError
            s!"leg5 deadline: expected .error .deadline, observed {reprStr other}")
      let pendingHooks ← liftIO (LeanIn.Runtime.pending hooks)
      liftIO <| ensureEq "leg5 deadline: no hooks registrations remain"
        (0 : Nat) pendingHooks
      let closed ← liftIO (StreamHandle.closed streamC)
      liftIO <| ensure "leg5 deadline: stream handle stays open" (!closed)
      pure (stopTime - start)
    let deadlineStats := statsOf deadlineSamples
    liftIO <| printRecord 5 "deadline_expiry" opts.warmup opts.iterations
      [ ("spawned_tasks", "3")
      , ("withdraw_roundtrips", "1")
      , ("deadline_ms", toString deadlineMs)
      , ("floor_source", floorSource)
      , ("delta_above_floor_mean_ns",
          toString (deadlineStats.meanNs - floorStats.meanNs))
      , ("delta_above_floor_median_ns",
          toString (deadlineStats.medianNs - floorStats.medianNs)) ]
      deadlineSamples

    -- Positive control: stream remains usable and a ready read? consumes exact data.
    let positivePayload := bytesOf "leg5-positive-control"
    let obsBeforePositive ← liftIO (ConnectionHandle.observation pair.client)
    let _ ← mustDriver "leg5 positive control server write"
      (StreamHandle.write streamS positivePayload)
    let _ ← mustDriver "leg5 positive control server finish"
      (StreamHandle.finish streamS)
    awaitPeerData "leg5 positive control" pair.client obsBeforePositive
    let positiveHooks ← liftIO LeanIn.Runtime.Hooks.new
    let positiveStop ← newStop
    let positive ← mustDriver "leg5 positive control read?"
      (StreamHandle.read? streamC 64 positiveHooks clock positiveStop none)
    let pendingPositive ← liftIO (LeanIn.Runtime.pending positiveHooks)
    liftIO do
      ensureEq "leg5 positive control read? returns the exact payload with FIN"
        (ReadResult.data positivePayload true) positive
      ensureEq "leg5 positive control: no hooks registrations remain"
        (0 : Nat) pendingPositive
    assertPairHealthy "leg5" pair

/-- Run leg 5, optionally using the leg-1 floor stats for the reported delta. -/
def runLeg5 (opts : Options) (floor? : Option Stats) : IO Unit := do
  match ← runBenchScenario "leg5" (leg5Program opts floor?) with
  | .ok () => pure ()
  | .error message => throw (IO.userError message)

end Bench
