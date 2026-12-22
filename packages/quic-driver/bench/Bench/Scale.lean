import Bench.Stats

/-!
# Leg 6 — multi-connection owner-lane scaling benchmark

Leg 6 starts N client connections on worker lane 0 of one three-worker LeanIn executor, keeps the
loopback server endpoint and its connection handling on worker lane 1, and runs the orchestrator
on worker lane 2 so measurement polling does not share the client lane. Every connection carries
two paired client-initiated bidirectional streams: the server emits equal-budget pieces on the
first (inbound) stream, the client live hook validates each piece and forwards it with
`writeOwned` to the paired second (outbound) stream, and the server validates the forwarded bytes,
ordering, and FIN. Scheduled idle gaps separate bounded rounds; the measured window includes the
idle gap budget.

Only public `QuicDriver` operations and observations and host `/proc/self/status` VmRSS/VmHWM
are used. No production instrumentation is added.
-/

namespace Bench

open QuicDriver

/-! ## Workload configuration -/

private structure ScaleConfig where
  connections : Nat
  piecesPerConnection : Nat := 8
  pieceBytes : Nat := 1024
  rounds : Nat := 2
  idleGapMs : Nat := 15
  deriving Repr, BEq

private def ScaleConfig.piecesPerRound (config : ScaleConfig) : Nat :=
  config.piecesPerConnection / config.rounds

private def ScaleConfig.idleGaps (config : ScaleConfig) : Nat :=
  if config.rounds <= 1 then 0 else config.rounds - 1

private def ScaleConfig.scheduledIdleGapNs (config : ScaleConfig) : Nat :=
  config.idleGaps * config.idleGapMs * 1_000_000

private def scaleConfigOf (opts : Options) : ScaleConfig :=
  { connections := opts.connections }

private def scaleChunkBytes : Nat := 512

/-- Tight per-turn caps for the burst stress workload. One 1024-byte piece exceeds the 512-byte
write cap, so it forwards in two chunks and the second chunk attempt defers with `.turnBudget`;
data, write, ops, and readable caps are reachable within one burst turn. -/
private def scaleTurnConfig : TurnConfig :=
  { maxEventsPerTurn := 3
    maxPacketsPerTurn := 2
    maxActionsPerTurn := 4
    maxDataBytesPerTurn := 1024
    maxWriteBytesPerTurn := scaleChunkBytes
    maxOpsPerTurn := 3
    maxReadableStreamsPerTurn := 1 }

private def scaleIdleMs : Nat := 10_000_000

private def scaleMaxStreams : Nat := 16

private def scaleMaxData : Nat := 1_048_576

private def scaleReadTimeoutMs : Nat := 5_000

private def scaleStartTimeoutMs : Nat := 10_000

private def scaleServiceTimeoutMs : Nat := 60_000

private def scaleShutdownTimeoutMs : Nat := 10_000

private def pieceKey (connIndex piecesPerConnection seq : Nat) : Nat :=
  connIndex * piecesPerConnection + seq

/-- Deterministic piece payload carrying the connection index and piece sequence in its first
eight bytes, followed by a connection/piece-dependent byte pattern. -/
private def pieceByteArray (connIndex pieceIndex pieceBytes : Nat) : ByteArray :=
  let header : List UInt8 :=
    [ UInt8.ofNat ((connIndex / 256) % 256)
    , UInt8.ofNat (connIndex % 256)
    , UInt8.ofNat ((pieceIndex / 256) % 256)
    , UInt8.ofNat (pieceIndex % 256)
    , UInt8.ofNat 0xa5
    , UInt8.ofNat 0x5a
    , UInt8.ofNat 0x42
    , UInt8.ofNat 0x24 ]
  let bodyLength := pieceBytes - 8
  let body := (List.range bodyLength).map fun offset =>
    UInt8.ofNat ((connIndex * 131 + pieceIndex * 17 + offset) % 251)
  ByteArray.mk (header ++ body).toArray

private def boolText (value : Bool) : String :=
  if value then "true" else "false"

private def natGtOne (value : Nat) : Bool := decide (value > 1)

private def satSub (a b : Nat) : Nat :=
  if a >= b then a - b else 0

/-- Nearest-rank percentile over raw nanosecond samples. -/
private def percentileNs (samples : List Nat) (percent : Nat) : Nat :=
  let sorted := samples.mergeSort (fun a b => a ≤ b)
  let count := sorted.length
  if count == 0 then 0
  else
    let rank := (count * percent + 99) / 100
    let index := if rank == 0 then 0 else rank - 1
    sorted.getD (Nat.min index (count - 1)) 0

/-! ## Credentials and connection configuration -/

private structure ScaleCredentials where
  ca : String
  serverCert : String
  serverKey : String
  clientCert : String
  clientKey : String

private def requireScaleEnv (name : String) : IO String := do
  match ← IO.getEnv name with
  | some value =>
      if value.isEmpty then
        throw (IO.userError s!"required environment variable {name} is empty")
      else pure value
  | none => throw (IO.userError s!"required environment variable {name} is missing")

private def requireScaleFile (name path : String) : IO String := do
  if ← (System.FilePath.mk path).pathExists then pure path
  else throw (IO.userError s!"{name} names a missing file: {path}")

private def readScaleCredentials : IO ScaleCredentials := do
  let ca ← requireScaleFile "QUIC_DRIVER_CA" (← requireScaleEnv "QUIC_DRIVER_CA")
  let serverCert ← requireScaleFile "QUIC_DRIVER_SERVER_CERT"
    (← requireScaleEnv "QUIC_DRIVER_SERVER_CERT")
  let serverKey ← requireScaleFile "QUIC_DRIVER_SERVER_KEY"
    (← requireScaleEnv "QUIC_DRIVER_SERVER_KEY")
  let clientCert ← requireScaleFile "QUIC_DRIVER_CLIENT_CERT"
    (← requireScaleEnv "QUIC_DRIVER_CLIENT_CERT")
  let clientKey ← requireScaleFile "QUIC_DRIVER_CLIENT_KEY"
    (← requireScaleEnv "QUIC_DRIVER_CLIENT_KEY")
  pure { ca := ca, serverCert := serverCert, serverKey := serverKey,
         clientCert := clientCert, clientKey := clientKey }

private def scaleClientCreds (files : ScaleCredentials) : TlsCredentials :=
  { host := "localhost"
    caFile := some files.ca
    clientCertFile := some files.clientCert
    clientKeyFile := some files.clientKey }

private def scaleServerCreds (files : ScaleCredentials) : TlsCredentials :=
  { host := ""
    caFile := some files.ca
    serverCertFile := some files.serverCert
    serverKeyFile := some files.serverKey }

private def scaleServerScid : Quic.Bytes := [0x55, 0x66, 0x77, 0x88]

private def scaleBaseDcid : Quic.Bytes := [0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, 0x57, 0x08]

private def scaleAlpn : Quic.Bytes := [0x68, 0x33]

private def scaleStreamSeed : Quic.Bytes := [0x53]

private def clientScidFor (index : Nat) : Quic.Bytes :=
  [ 0x11, 0x22, 0x33, UInt8.ofNat ((index / 256) % 256),
    UInt8.ofNat (index % 256) ]

private def clientDcidFor (index : Nat) : Quic.Bytes :=
  [ 0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, UInt8.ofNat ((index / 256) % 256),
    UInt8.ofNat (index % 256) ]

private def scaleVarint (value : Nat) : Quic.Varint :=
  match Quic.Varint.ofNat? value with
  | .ok encoded => encoded
  | .error _ => ⟨0, by decide⟩

private def scaleTransportParameters (scid : Quic.Bytes) :
    Quic.TransportParameters :=
  { initialSourceConnectionId := some scid
    maxIdleTimeout := some (scaleVarint scaleIdleMs)
    initialMaxData := some (scaleVarint scaleMaxData)
    initialMaxStreamDataBidiLocal := some (scaleVarint scaleMaxData)
    initialMaxStreamDataBidiRemote := some (scaleVarint scaleMaxData)
    initialMaxStreamDataUni := some (scaleVarint scaleMaxData)
    initialMaxStreamsBidi := some (scaleVarint scaleMaxStreams)
    initialMaxStreamsUni := some (scaleVarint scaleMaxStreams) }

private def scaleClientConfig (clock : LeanIn.Runtime.Clock)
    (files : ScaleCredentials) (remoteAddr : Std.Net.SocketAddress) (index : Nat) :
    ClientConfig :=
  let scid := clientScidFor index
  let dcid := clientDcidFor index
  { engineConfig :=
      { role := .client
        localTransportParameters := scaleTransportParameters scid
        initialDcid := dcid
        localInitialScid := scid
        originalDcid := dcid
        alpnProtocols := [scaleAlpn] }
    crypto := QuicCrypto.primitives
    credentials := scaleClientCreds files
    clock := clock
    remoteAddr := remoteAddr
    bindAddr := LeanIn.Runtime.loopback 0 }

private def scaleServerConfig (clock : LeanIn.Runtime.Clock)
    (files : ScaleCredentials) : ServerConfig :=
  { engineConfig :=
      { role := .server
        localTransportParameters := scaleTransportParameters scaleServerScid
        initialDcid := scaleBaseDcid
        localInitialScid := scaleServerScid
        originalDcid := scaleBaseDcid
        alpnProtocols := [scaleAlpn] }
    crypto := QuicCrypto.primitives
    credentials := scaleServerCreds files
    clock := clock
    bindAddr := LeanIn.Runtime.loopback 0 }

/-! ## Host RSS and tracked live clock -/

private def digitsAt (chars : List Char) : List Char :=
  match chars with
  | [] => []
  | c :: rest =>
      if c.toNat >= 48 && c.toNat <= 57 then c :: rest else digitsAt rest

private def firstNatInString (text : String) : Nat :=
  let rec valueOf (chars : List Char) (acc : Nat) : Nat :=
    match chars with
    | [] => acc
    | c :: rest =>
        if c.toNat >= 48 && c.toNat <= 57 then
          valueOf rest (acc * 10 + (c.toNat - 48))
        else acc
  valueOf (digitsAt text.toList) 0

private def procStatusKb (status key : String) : Nat :=
  match status.splitOn "\n" |>.find? (fun line => line.startsWith key) with
  | none => 0
  | some line =>
      firstNatInString (line.drop key.length).toString

private def readProcStatus : IO (Nat × Nat) := do
  let status ← IO.FS.readFile "/proc/self/status"
  let rssKb := procStatusKb status "VmRSS:"
  let hwmKb := procStatusKb status "VmHWM:"
  if rssKb == 0 || hwmKb == 0 then
    throw (IO.userError "leg6: failed to read VmRSS/VmHWM from /proc/self/status")
  pure (rssKb, hwmKb)

private structure ClockTracker where
  clock : LeanIn.Runtime.Clock
  pending : Std.Mutex Nat

private def pendingTimerCount (tracker : ClockTracker) : IO Nat :=
  tracker.pending.atomically do pure (← get)

/-- Wrap `Clock.live` so every `scheduleCancel` arm (engine deadlines, server select deadline
arms, and cancelable read deadlines) is counted until it either fires or is retired. -/
private def newTrackedClock : IO ClockTracker := do
  let base ← IO.monoNanosNow
  let liveHooks ← LeanIn.Runtime.Hooks.new
  let live := LeanIn.Runtime.Clock.live liveHooks
  let pending ← Std.Mutex.new (0 : Nat)
  let bump : IO Unit := pending.atomically do modify (fun count => count + 1)
  let drop : IO Unit := pending.atomically do
    modify (fun count => if count == 0 then 0 else count - 1)
  -- Shift the monotonic reading so the engine starts near virtual instant zero; the engine's
  -- initial idle deadline is a duration before the first packet arrives.
  let elapsed : IO Nat := do
    let current ← IO.monoNanosNow
    pure (if current >= base then current - base else 0)
  let clock : LeanIn.Runtime.Clock :=
    { now := elapsed
      sleep := live.sleep
      schedule := live.schedule
      scheduleCancel := fun delay cancel fire onCancel => do
        bump
        let fire' : IO Unit := do
          drop
          fire
        let cancel' : IO Unit := do
          drop
          onCancel
        live.scheduleCancel delay cancel fire' cancel'
      swept := live.swept }
  pure { clock := clock, pending := pending }

/-! ## Bounded lane helpers -/

private def awaitLane {α : Type}
    (task : LeanIn.Task.Task (Except IO.Error α)) : IOAsync α :=
  awaitAsync task

/-- Spawn an `IOAsync` action on a chosen worker lane and deliver its completion back to
`callerWorker`'s pinned lane, so the caller's continuation remains on its own lane. -/
private def spawnOnLaneTo {α : Type} (e : LeanIn.Runtime.Executor 256)
    (worker callerWorker : Nat) (action : IOAsync α) :
    IOAsync (LeanIn.Task.Task (Except IO.Error α)) := do
  let cell ← liftIO (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except IO.Error α)))
  let cancel ← liftIO LeanIn.Task.Cancel.new
  let callerPush : LeanIn.Task.Item → BaseIO Unit := fun item => do
    match ← LeanIn.Sched.Executor.tryPushPinnedRaw e callerWorker
        (LeanIn.Task.Item.sendable item).val with
    | .accepted => pure ()
    | .refused => LeanIn.Runtime.sharedPush e item
  let item := LeanIn.Task.Item.ofIndexed (some cancel)
    (LeanIn.Runtime.fired cancel e action
      (fun value _ctx =>
        LeanIn.Task.settleCompleted ⟨cell, cancel⟩ callerPush value))
  match ← liftIO (LeanIn.Sched.Executor.tryPushPinnedRaw e worker
      (LeanIn.Task.Item.sendable item).val) with
  | .accepted => pure ⟨cell, cancel⟩
  | .refused =>
      throw (.userError s!"spawnOnLaneTo: worker {worker} refused the item")

private def captureOutcome {α : Type} (action : IOAsync α) :
    IOAsync (Except String α) := do
  try
    let value ← action
    pure (.ok value)
  catch error =>
    pure (.error (toString error))

/-- Run one action with a live-clock deadline and report a timeout as an error. The deadline
uses `Clock.scheduleCancel`, so the watched clock's pending-timer counter returns to zero when
the computation wins. -/
private def boundedIO {α : Type} (label : String) (clock : LeanIn.Runtime.Clock) (ms : Nat)
    (action : IOAsync α) : IOAsync α := do
  let hooks ← liftIO LeanIn.Runtime.Hooks.new
  let offset := Std.Time.Millisecond.Offset.ofNat ms
  let result? : Option (Except IO.Error α) ←
    LeanIn.Task.EAsync.ofAsync
      (LeanIn.Runtime.Time.withDeadline hooks clock offset action)
  match result? with
  | none => throw (.userError s!"{label}: timed out after {ms} ms")
  | some (.ok value) => pure value
  | some (.error error) => throw error

private def runOnWorker {α : Type} (e : LeanIn.Runtime.Executor 256)
    (worker : Nat) (label : String) (clock : LeanIn.Runtime.Clock) (ms : Nat)
    (action : IOAsync α) : IOAsync α := do
  let task ← spawnOnLaneTo e worker 2 (boundedIO label clock ms action)
  awaitLane task

private structure Latch where
  state : Std.Mutex Bool
  cv : Std.Condvar

private def Latch.new : IO Latch := do
  pure { state := ← Std.Mutex.new false, cv := ← Std.Condvar.new }

private def Latch.signal (latch : Latch) : IO Unit := do
  latch.state.atomically do
    set true
    latch.cv.notifyAll

private def Latch.wait (latch : Latch) : IO Unit :=
  latch.state.atomicallyOnce latch.cv (pred := do return (← get)) (k := pure ())

private def spawnPinnedRoot (e : LeanIn.Runtime.Executor 256) (worker : Nat)
    (action : IOAsync Unit) (onDone : Except IO.Error Unit → IO Unit) : IO Unit := do
  let cancel ← LeanIn.Task.Cancel.new
  let item := LeanIn.Task.Item.ofIndexed (some cancel)
    (LeanIn.Runtime.fired cancel e action (fun value _ctx => onDone value))
  match ← LeanIn.Sched.Executor.tryPushPinnedRaw e worker
      (LeanIn.Task.Item.sendable item).val with
  | .accepted => pure ()
  | .refused =>
      throw (IO.userError s!"leg6: worker {worker} refused the root item")

/-! ## Per-connection hook metrics -/

private structure PendingPiece where
  seq : Nat
  bytes : ByteArray
  fin : Bool
  emitNs : Nat
  offset : Nat := 0
  deriving Inhabited

private structure HookState where
  connIndex : Nat
  expectedLane : Option OwnerLane := none
  inboundSid : Option Quic.StreamId := none
  outboundSid : Option Quic.StreamId := none
  expectedSeq : Nat := 0
  recvBuffer : ByteArray := ByteArray.empty
  recvFin : Bool := false
  peerFin : Bool := false
  finForwarded : Bool := false
  pending : Option PendingPiece := none
  resultWritten : Bool := false
  turns : Nat := 0
  turnLatencies : List Nat := []
  packetLatencies : List Nat := []
  wakeNetwork : Nat := 0
  wakeTimer : Nat := 0
  wakeAppWake : Nat := 0
  wakeReadable : Nat := 0
  wakeCredit : Nat := 0
  wakeConnection : Nat := 0
  maxEvents : Nat := 0
  maxPackets : Nat := 0
  maxReadable : Nat := 0
  maxTakenBytes : Nat := 0
  maxWrittenBytes : Nat := 0
  maxOps : Nat := 0
  totalTakenBytes : Nat := 0
  totalWrittenBytes : Nat := 0
  totalOps : Nat := 0
  deferrals : Nat := 0
  deferralsTurnBudget : Nat := 0
  pendingTurns : Nat := 0
  consecutivePendingTurns : Nat := 0
  maxConsecutivePendingTurns : Nat := 0
  maxPendingDepth : Nat := 0
  maxPendingBytes : Nat := 0
  forwardedPieces : Nat := 0
  forwardedBytes : Nat := 0
  progressSequence : List Nat := []
  firstProgressNs : Option Nat := none
  lastProgressNs : Option Nat := none
  maxProgressGapNs : Nat := 0
  laneChecks : Nat := 0

private structure ConnResult where
  connIndex : Nat
  forwardedPieces : Nat
  forwardedBytes : Nat
  inboundFinForwarded : Bool
  turns : Nat
  turnLatencies : List Nat
  packetLatencies : List Nat
  wakeNetwork : Nat
  wakeTimer : Nat
  wakeAppWake : Nat
  wakeReadable : Nat
  wakeCredit : Nat
  wakeConnection : Nat
  maxEvents : Nat
  maxPackets : Nat
  maxReadable : Nat
  maxTakenBytes : Nat
  maxWrittenBytes : Nat
  maxOps : Nat
  totalTakenBytes : Nat
  totalWrittenBytes : Nat
  totalOps : Nat
  deferrals : Nat
  deferralsTurnBudget : Nat
  pendingTurns : Nat
  maxConsecutivePendingTurns : Nat
  maxPendingDepth : Nat
  maxPendingBytes : Nat
  progressSequence : List Nat
  firstProgressNs : Option Nat
  lastProgressNs : Option Nat
  maxProgressGapNs : Nat
  laneChecks : Nat
  deriving Repr

private def snapshotResult (state : HookState) : ConnResult :=
  { connIndex := state.connIndex
    forwardedPieces := state.forwardedPieces
    forwardedBytes := state.forwardedBytes
    inboundFinForwarded := state.finForwarded
    turns := state.turns
    turnLatencies := state.turnLatencies
    packetLatencies := state.packetLatencies
    wakeNetwork := state.wakeNetwork
    wakeTimer := state.wakeTimer
    wakeAppWake := state.wakeAppWake
    wakeReadable := state.wakeReadable
    wakeCredit := state.wakeCredit
    wakeConnection := state.wakeConnection
    maxEvents := state.maxEvents
    maxPackets := state.maxPackets
    maxReadable := state.maxReadable
    maxTakenBytes := state.maxTakenBytes
    maxWrittenBytes := state.maxWrittenBytes
    maxOps := state.maxOps
    totalTakenBytes := state.totalTakenBytes
    totalWrittenBytes := state.totalWrittenBytes
    totalOps := state.totalOps
    deferrals := state.deferrals
    deferralsTurnBudget := state.deferralsTurnBudget
    pendingTurns := state.pendingTurns
    maxConsecutivePendingTurns := state.maxConsecutivePendingTurns
    maxPendingDepth := state.maxPendingDepth
    maxPendingBytes := state.maxPendingBytes
    progressSequence := state.progressSequence
    firstProgressNs := state.firstProgressNs
    lastProgressNs := state.lastProgressNs
    maxProgressGapNs := state.maxProgressGapNs
    laneChecks := state.laneChecks }

private structure ProgressTurn where
  connIndex : Nat
  piecesForwarded : Nat
  emitted : List Nat
  forwarded : List Nat
  queued : List Bool
  deriving Repr

private def listQueued : List Nat → List Nat → List Bool
  | [], _ => []
  | _, [] => []
  | emitted :: emittedRest, forwarded :: forwardedRest =>
      decide (emitted > forwarded) :: listQueued emittedRest forwardedRest

private structure ProgressState where
  emitted : List Nat
  forwarded : List Nat
  turns : List ProgressTurn

private def listSetAt (values : List Nat) (index value : Nat) : List Nat :=
  let rec go (position : Nat) (rest : List Nat) : List Nat :=
    match rest with
    | [] => []
    | head :: tail =>
        if position == index then value :: tail else head :: go (position + 1) tail
  go 0 values

private def listGetAt (values : List Nat) (index : Nat) : Nat :=
  values.getD index 0

private structure HookEnv where
  connIndex : Nat
  piecesPerConnection : Nat
  pieceBytes : Nat
  chunkBytes : Nat
  turnConfig : TurnConfig
  measuring : Std.Mutex Bool
  emitTable : Std.Mutex (List (Nat × Nat))
  results : Std.Mutex (List (Nat × ConnResult))
  progress : Std.Mutex ProgressState

private def lookupEmitNs (emitTable : Std.Mutex (List (Nat × Nat)))
    (key : Nat) : IO (Option Nat) :=
  emitTable.atomically do
    let entries ← get
    pure (entries.find? (fun entry => entry.1 == key) |>.map (fun entry => entry.2))

private def recordProgressTurn (progress : Std.Mutex ProgressState) (turn : ProgressTurn) :
    IO Unit :=
  progress.atomically do
    let st ← get
    let forwarded := listSetAt st.forwarded turn.connIndex
      (listGetAt st.forwarded turn.connIndex + turn.piecesForwarded)
    let recorded : ProgressTurn :=
      { turn with
        emitted := st.emitted
        forwarded := forwarded
        queued := listQueued st.emitted forwarded }
    set { st with forwarded := forwarded, turns := recorded :: st.turns }
private def recordServerFlush (progress : Std.Mutex ProgressState) (connections pieces : Nat) :
    IO Unit :=
  progress.atomically do
    let st ← get
    let emitted := (List.range connections).foldl (fun values index =>
      listSetAt values index (listGetAt st.emitted index + pieces)) st.emitted
    set { st with emitted := emitted }

private def hookTurn (env : HookEnv) (stateRef : IO.Ref HookState)
    (ctx : TurnContext) (batch : TurnBatch) : IO (Except DriverError Unit) := do
  let measuringNow ← env.measuring.atomically do pure (← get)
  if !measuringNow then
    pure (.ok ())
  else
    let st ← stateRef.get
    if st.finForwarded || st.inboundSid.isNone || st.outboundSid.isNone then
      pure (.ok ())
    else
      match st.expectedLane, st.inboundSid, st.outboundSid with
      | some lane, some inboundSid, some outboundSid =>
          if !OwnerLane.same batch.ownerLane lane then
            pure (.error (.invalidConfiguration
              s!"leg6 conn {env.connIndex}: live hook ran off its owner lane"))
          else
            let turnStart ← IO.monoNanosNow
            let eventsCount := batch.events.length
            let packetCount := batch.events.foldl (fun acc event =>
              match event with
              | .packet _ => acc + 1
              | _ => acc) 0
            let readableCount := batch.readable.length
            let mut ops := 0
            let mut taken := 0
            let mut written := 0
            let mut expectedSeq := st.expectedSeq
            let mut recvBuffer := st.recvBuffer
            let mut recvFin := st.recvFin
            let mut peerFin := st.peerFin
            let mut finForwarded := st.finForwarded
            let mut pending : Option PendingPiece := st.pending
            let mut progressSequence := st.progressSequence
            let mut fwdPieces := 0
            let mut fwdBytes := 0
            let mut packetLatTurn : List Nat := []
            let mut progressTimes : List Nat := []
            let mut deferralsTurn := 0
            let mut deferralsBudgetTurn := 0
            let mut nextTurn := false
            let mut stopTurn := false
            let mut err? : Option DriverError := none
            -- One turn performs at most `maxOpsPerTurn` TurnContext operations. A piece is
            -- forwarded in bounded chunks; when the write-byte cap is exhausted the next chunk
            -- is deferred with `.turnBudget` and retained, so pending work survives multiple
            -- turns until eventually forwarded.
            while !stopTurn && err?.isNone do
              match pending with
              | some piece =>
                  if ops + 1 > env.turnConfig.maxOpsPerTurn then
                    nextTurn := true
                    stopTurn := true
                  else if piece.offset > piece.bytes.size then
                    err? := some (.invalidConfiguration
                      s!"leg6 conn {env.connIndex}: pending offset {piece.offset} exceeds piece size {piece.bytes.size}")
                    stopTurn := true
                  else if piece.bytes.size == 0 then
                    let result ← TurnContext.writeOwned ctx outboundSid #[] piece.fin
                    ops := ops + 1
                    match result with
                    | .ok accepted =>
                        if accepted.accepted != 0 || accepted.finApplied != piece.fin then
                          err? := some (.invalidConfiguration
                            s!"leg6 conn {env.connIndex}: bare FIN writeOwned observed accepted={accepted.accepted} fin={accepted.finApplied}")
                        else
                          pending := none
                          let now ← IO.monoNanosNow
                          progressTimes := progressTimes ++ [now]
                          if piece.fin then
                            finForwarded := true
                            recvFin := true
                        stopTurn := true
                    | .deferred cause =>
                        deferralsTurn := deferralsTurn + 1
                        if cause == .turnBudget then
                          deferralsBudgetTurn := deferralsBudgetTurn + 1
                        nextTurn := true
                        stopTurn := true
                    | .refused error =>
                        err? := some error
                        stopTurn := true
                  else
                    let remaining := piece.bytes.size - piece.offset
                    let budget := satSub env.turnConfig.maxWriteBytesPerTurn written
                    let step := Nat.min remaining env.chunkBytes
                    let attemptLen := if budget == 0 then step else Nat.min step budget
                    let chunkEnd := piece.offset + attemptLen
                    let chunk := piece.bytes.extract piece.offset chunkEnd
                    let finFlag := piece.fin && chunkEnd == piece.bytes.size
                    let result ← TurnContext.writeOwned ctx outboundSid #[chunk] finFlag
                    ops := ops + 1
                    match result with
                    | .ok accepted =>
                        if budget == 0 || accepted.accepted != attemptLen
                            || accepted.finApplied != finFlag then
                          err? := some (.invalidConfiguration
                            s!"leg6 conn {env.connIndex} piece {piece.seq}: writeOwned accepted {accepted.accepted} of {attemptLen} bytes fin={accepted.finApplied} expected_fin={finFlag} budget={budget}")
                          stopTurn := true
                        else
                          written := written + accepted.accepted
                          fwdBytes := fwdBytes + accepted.accepted
                          if chunkEnd == piece.bytes.size then
                            pending := none
                            let now ← IO.monoNanosNow
                            progressTimes := progressTimes ++ [now]
                            fwdPieces := fwdPieces + 1
                            progressSequence := progressSequence ++ [piece.seq]
                            let latency :=
                              if now >= piece.emitNs then now - piece.emitNs else 0
                            packetLatTurn := packetLatTurn ++ [latency]
                            if piece.fin then
                              finForwarded := true
                              recvFin := true
                            else
                              pure ()
                          else
                            pending := some { piece with offset := chunkEnd }
                            nextTurn := true
                    | .deferred cause =>
                        deferralsTurn := deferralsTurn + 1
                        if cause == .turnBudget then
                          deferralsBudgetTurn := deferralsBudgetTurn + 1
                        nextTurn := true
                        stopTurn := true
                    | .refused error =>
                        err? := some error
                        stopTurn := true
              | none =>
                  if finForwarded then
                    stopTurn := true
                  else if peerFin
                      && (recvBuffer.size % env.pieceBytes != 0
                        || recvBuffer.size / env.pieceBytes
                            != env.piecesPerConnection - expectedSeq) then
                    err? := some (.invalidConfiguration
                      s!"leg6 conn {env.connIndex}: FIN with {recvBuffer.size} buffered bytes and {expectedSeq} of {env.piecesPerConnection} pieces formed")
                    stopTurn := true
                  else if recvBuffer.size >= env.pieceBytes then
                    if expectedSeq >= env.piecesPerConnection then
                      err? := some (.invalidConfiguration
                        s!"leg6 conn {env.connIndex}: trailing bytes after {env.piecesPerConnection} pieces")
                      stopTurn := true
                    else
                      let pieceData := recvBuffer.extract 0 env.pieceBytes
                      recvBuffer := recvBuffer.extract env.pieceBytes recvBuffer.size
                      let expected := pieceByteArray env.connIndex expectedSeq env.pieceBytes
                      if pieceData != expected then
                        err? := some (.invalidConfiguration
                          s!"leg6 conn {env.connIndex} piece {expectedSeq}: payload byte mismatch")
                        stopTurn := true
                      else
                        let key := pieceKey env.connIndex env.piecesPerConnection expectedSeq
                        match ← lookupEmitNs env.emitTable key with
                        | none =>
                            err? := some (.invalidConfiguration
                              s!"leg6 conn {env.connIndex} piece {expectedSeq}: missing emission timestamp")
                            stopTurn := true
                        | some emitNs =>
                            let seq := expectedSeq
                            expectedSeq := expectedSeq + 1
                            let finFlag :=
                              peerFin && expectedSeq == env.piecesPerConnection
                            pending := some
                              { seq := seq, bytes := pieceData, fin := finFlag,
                                emitNs := emitNs, offset := 0 }
                  else if peerFin && expectedSeq == env.piecesPerConnection
                      && recvBuffer.isEmpty then
                    pending := some
                      { seq := expectedSeq, bytes := ByteArray.empty,
                        fin := true, emitNs := 0, offset := 0 }
                  else if taken >= env.turnConfig.maxDataBytesPerTurn
                      || ops + 1 > env.turnConfig.maxOpsPerTurn then
                    nextTurn := true
                    stopTurn := true
                  else
                    let takeMax :=
                      Nat.min env.pieceBytes (env.turnConfig.maxDataBytesPerTurn - taken)
                    let res ← TurnContext.takeData ctx inboundSid takeMax
                    ops := ops + 1
                    match res with
                    | .data bytes fin =>
                        taken := taken + bytes.size
                        recvBuffer := recvBuffer ++ bytes
                        if fin then peerFin := true
                        if bytes.size == 0 && !fin then
                          stopTurn := true
                        else if bytes.size == 0 && fin then
                          pure ()
                        else
                          pure ()
                    | .fin =>
                        peerFin := true
                    | .empty =>
                        stopTurn := true
                    | .reset code =>
                        err? := some (.streamReset code)
                        stopTurn := true
                    | .stopped code =>
                        err? := some (.streamStopped code)
                        stopTurn := true
                    | .closed cause =>
                        if finForwarded then stopTurn := true
                        else
                          err? := some cause
                          stopTurn := true
            match err? with
            | some error => pure (.error error)
            | none =>
              if eventsCount > env.turnConfig.maxEventsPerTurn
                  || packetCount > env.turnConfig.maxPacketsPerTurn
                  || readableCount > env.turnConfig.maxReadableStreamsPerTurn
                  || taken > env.turnConfig.maxDataBytesPerTurn
                  || written > env.turnConfig.maxWriteBytesPerTurn
                  || ops > env.turnConfig.maxOpsPerTurn then
                pure (.error (.invalidConfiguration
                  s!"leg6 conn {env.connIndex}: turn exceeded TurnConfig caps events={eventsCount} packets={packetCount} readable={readableCount} taken_bytes={taken} written_bytes={written} ops={ops}"))
              else
                let turnEnd ← IO.monoNanosNow
                let turnLatency := if turnEnd >= turnStart then turnEnd - turnStart else 0
                let mut wakeNet := st.wakeNetwork
                let mut wakeTmr := st.wakeTimer
                let mut wakeApp := st.wakeAppWake
                let mut wakeRdr := st.wakeReadable
                let mut wakeCrd := st.wakeCredit
                let mut wakeCon := st.wakeConnection
                for wake in batch.wakes do
                  match wake with
                  | .network => wakeNet := wakeNet + 1
                  | .timer => wakeTmr := wakeTmr + 1
                  | .appWake => wakeApp := wakeApp + 1
                  | .readable => wakeRdr := wakeRdr + 1
                  | .credit => wakeCrd := wakeCrd + 1
                  | .connection => wakeCon := wakeCon + 1
                let mut firstProgress := st.firstProgressNs
                let mut lastProgress := st.lastProgressNs
                let mut maxGap := st.maxProgressGapNs
                for stamp in progressTimes do
                  match lastProgress with
                  | none => firstProgress := some stamp
                  | some previous =>
                      let gap := if stamp >= previous then stamp - previous else 0
                      maxGap := Nat.max maxGap gap
                  lastProgress := some stamp
                let pendingTurn := pending.isSome
                let pendingDepth := if pendingTurn then 1 else 0
                let pendingBytes :=
                  match pending with
                  | some piece =>
                      if piece.bytes.size >= piece.offset then
                        piece.bytes.size - piece.offset
                      else 0
                  | none => 0
                let consecutive :=
                  if pendingTurn then st.consecutivePendingTurns + 1 else 0
                let updated : HookState := { st with
                  expectedSeq := expectedSeq
                  recvBuffer := recvBuffer
                  recvFin := recvFin
                  peerFin := peerFin
                  finForwarded := finForwarded
                  pending := pending
                  turns := st.turns + 1
                  turnLatencies := st.turnLatencies ++ [turnLatency]
                  packetLatencies := st.packetLatencies ++ packetLatTurn
                  wakeNetwork := wakeNet
                  wakeTimer := wakeTmr
                  wakeAppWake := wakeApp
                  wakeReadable := wakeRdr
                  wakeCredit := wakeCrd
                  wakeConnection := wakeCon
                  maxEvents := Nat.max st.maxEvents eventsCount
                  maxPackets := Nat.max st.maxPackets packetCount
                  maxReadable := Nat.max st.maxReadable readableCount
                  maxTakenBytes := Nat.max st.maxTakenBytes taken
                  maxWrittenBytes := Nat.max st.maxWrittenBytes written
                  maxOps := Nat.max st.maxOps ops
                  totalTakenBytes := st.totalTakenBytes + taken
                  totalWrittenBytes := st.totalWrittenBytes + written
                  totalOps := st.totalOps + ops
                  deferrals := st.deferrals + deferralsTurn
                  deferralsTurnBudget := st.deferralsTurnBudget + deferralsBudgetTurn
                  pendingTurns := st.pendingTurns + (if pendingTurn then 1 else 0)
                  consecutivePendingTurns := consecutive
                  maxConsecutivePendingTurns :=
                    Nat.max st.maxConsecutivePendingTurns consecutive
                  maxPendingDepth := Nat.max st.maxPendingDepth pendingDepth
                  maxPendingBytes := Nat.max st.maxPendingBytes pendingBytes
                  forwardedPieces := st.forwardedPieces + fwdPieces
                  forwardedBytes := st.forwardedBytes + fwdBytes
                  progressSequence := progressSequence
                  firstProgressNs := firstProgress
                  lastProgressNs := lastProgress
                  maxProgressGapNs := maxGap
                  laneChecks := st.laneChecks + 1 }
                let mut finalState := updated
                if finForwarded && !st.resultWritten then
                  let result := snapshotResult { updated with resultWritten := true }
                  env.results.atomically do
                    modify (fun entries => (env.connIndex, result) :: entries)
                  finalState := { updated with resultWritten := true }
                stateRef.set finalState
                recordProgressTurn env.progress
                  { connIndex := env.connIndex, piecesForwarded := fwdPieces,
                    emitted := [], forwarded := [], queued := [] }
                if (nextTurn || (pending.isSome && !finForwarded)) && !finForwarded then
                  TurnContext.requestTurn ctx
                pure (.ok ())
      | _, _, _ => pure (.ok ())

private def makeHook (env : HookEnv) (stateRef : IO.Ref HookState) : LiveTurnHook :=
  fun ctx batch => hookTurn env stateRef ctx batch

/-! ## Server workload and validation -/

private structure ServerStreams where
  connIndex : Nat
  conn : ConnectionHandle
  inbound : StreamHandle
  outbound : StreamHandle

private structure ServerConnResult where
  connIndex : Nat
  forwardedPieces : Nat
  forwardedBytes : Nat
  finObserved : Bool
  readOps : Nat
  deriving Repr

private structure ServerRunResult where
  windowStartNs : Nat
  emissionEndNs : Nat
  validationEndNs : Nat
  connections : List ServerConnResult

private def validateOutbound (clock : LeanIn.Runtime.Clock) (config : ScaleConfig)
    (connIndex : Nat) (stream : StreamHandle) : IOAsync ServerConnResult := do
  let mut acc : Quic.Bytes := []
  let mut verified := 0
  let mut bytesTotal := 0
  let mut finSeen := false
  let mut reads := 0
  let maxReads := config.piecesPerConnection * 8 + 32
  let seedHooks ← liftIO LeanIn.Runtime.Hooks.new
  let seedStop ← liftIO do
    let cell ← LeanIn.Task.Join.new
    let token ← LeanIn.Task.Cancel.new
    pure (LeanIn.Task.Task.mk cell token)
  let seedDeadline := some (Std.Time.Millisecond.Offset.ofNat scaleReadTimeoutMs)
  let seedResult ← mustDriver s!"leg6 validate conn {connIndex} seed read"
    (StreamHandle.readBytes? stream 1 seedHooks clock seedStop seedDeadline)
  match seedResult with
  | .data bytes fin =>
      if bytes.toList != scaleStreamSeed || fin then
        throw (.userError
          s!"leg6 validate conn {connIndex}: unexpected outbound seed {reprStr bytes.toList} fin={fin}")
  | .reset code =>
      throw (.userError s!"leg6 validate conn {connIndex}: reset during seed read code {code}")
  | .stopped code =>
      throw (.userError s!"leg6 validate conn {connIndex}: stopped during seed read code {code}")
  while !finSeen && reads < maxReads do
    reads := reads + 1
    let hooks ← liftIO LeanIn.Runtime.Hooks.new
    let stop ← liftIO do
      let cell ← LeanIn.Task.Join.new
      let token ← LeanIn.Task.Cancel.new
      pure (LeanIn.Task.Task.mk cell token)
    let deadline := some (Std.Time.Millisecond.Offset.ofNat scaleReadTimeoutMs)
    let result ← mustDriver s!"leg6 validate conn {connIndex} read {reads}"
      (StreamHandle.readBytes? stream config.pieceBytes hooks clock stop deadline)
    match result with
    | .data bytes fin =>
        acc := acc ++ bytes.toList
        let mut processing := true
        while processing do
          if acc.length >= config.pieceBytes then
            let piece := acc.take config.pieceBytes
            let expected := (pieceByteArray connIndex verified config.pieceBytes).toList
            if piece != expected then
              throw (.userError
                s!"leg6 validate conn {connIndex}: forwarded payload mismatch at piece {verified}")
            else
              verified := verified + 1
              bytesTotal := bytesTotal + config.pieceBytes
              acc := acc.drop config.pieceBytes
          else
            processing := false
        if fin then
          if verified != config.piecesPerConnection || !acc.isEmpty then
            throw (.userError
              s!"leg6 validate conn {connIndex}: FIN after {verified} pieces with {acc.length} trailing bytes (expected {config.piecesPerConnection} pieces)")
          else
            finSeen := true
    | .reset code =>
        throw (.userError s!"leg6 validate conn {connIndex}: unexpected reset code {code}")
    | .stopped code =>
        throw (.userError s!"leg6 validate conn {connIndex}: unexpected stopped code {code}")
  if !finSeen then
    throw (.userError
      s!"leg6 validate conn {connIndex}: FIN not observed within {maxReads} bounded reads (verified {verified} pieces)")
  pure { connIndex := connIndex, forwardedPieces := verified,
         forwardedBytes := bytesTotal, finObserved := finSeen, readOps := reads }

private def serverServiceProgram (clock : LeanIn.Runtime.Clock)
    (streams : Array ServerStreams) (config : ScaleConfig)
    (measuring : Std.Mutex Bool) (emitTable : Std.Mutex (List (Nat × Nat)))
    (progress : Std.Mutex ProgressState) :
    IOAsync ServerRunResult := do
  let windowStart ← liftIO IO.monoNanosNow
  liftIO (measuring.atomically do set true)
  let piecesPerRound := config.piecesPerRound
  for roundIndex in List.range config.rounds do
    -- Burst staging: buffer the whole round's pieces for every connection before any flush,
    -- publishing each piece's emission instant before the piece can become observable. All
    -- equal-budget co-located connections then receive their burst together.
    for connIndex in List.range config.connections do
      match streams[connIndex]? with
      | none =>
          throw (.userError s!"leg6 server: missing streams for connection {connIndex}")
      | some stream =>
          for pieceIndexInRound in List.range piecesPerRound do
            let seq := roundIndex * piecesPerRound + pieceIndexInRound
            let payload := pieceByteArray connIndex seq config.pieceBytes
            let emitNs ← liftIO IO.monoNanosNow
            liftIO (emitTable.atomically do
              modify (fun entries =>
                (pieceKey connIndex config.piecesPerConnection seq, emitNs) :: entries))
            let accepted ← mustDriver s!"leg6 emit conn {connIndex} piece {seq} writeOwned"
              (StreamHandle.writeOwned stream.inbound #[payload])
            liftIO <| ensureEq
              s!"leg6 emit conn {connIndex} piece {seq}: writeOwned accepted the whole piece"
              config.pieceBytes accepted
    for connIndex in List.range config.connections do
      match streams[connIndex]? with
      | none =>
          throw (.userError s!"leg6 server: missing streams for connection {connIndex}")
      | some stream =>
          mustDriver s!"leg6 emit conn {connIndex} round {roundIndex} flush"
            (StreamHandle.flush stream.inbound)
    liftIO (recordServerFlush progress config.connections piecesPerRound)
    if roundIndex + 1 < config.rounds && config.idleGapMs > 0 then
      let sleepAction : IOAsync Unit :=
        LeanIn.Task.EAsync.ofAsync
          (LeanIn.Runtime.Time.sleep clock
            (Std.Time.Millisecond.Offset.ofNat config.idleGapMs))
      let _ ← sleepAction
      pure ()
  for connIndex in List.range config.connections do
    match streams[connIndex]? with
    | none => throw (.userError s!"leg6 server: missing streams for connection {connIndex}")
    | some stream =>
        mustDriver s!"leg6 emit conn {connIndex} finish"
          (StreamHandle.finish stream.inbound)
  let emissionEnd ← liftIO IO.monoNanosNow
  let mut validation : List ServerConnResult := []
  for connIndex in List.range config.connections do
    match streams[connIndex]? with
    | none => throw (.userError s!"leg6 server: missing streams for connection {connIndex}")
    | some stream =>
        let result ← validateOutbound clock config connIndex stream.outbound
        validation := validation ++ [result]
  let validationEnd ← liftIO IO.monoNanosNow
  liftIO (measuring.atomically do set false)
  pure { windowStartNs := windowStart, emissionEndNs := emissionEnd,
         validationEndNs := validationEnd, connections := validation }

/-! ## Orchestration and reporting -/

private structure ClientRef where
  connIndex : Nat
  handle : ConnectionHandle
  hookState : IO.Ref HookState

private structure ClientCapture where
  connIndex : Nat
  handle : ConnectionHandle
  hookState : IO.Ref HookState
  observation : ConnectionObservation
  turnObservation : TurnObservation

private def emitRssRow (label : String) (connections : Nat) (rss : Nat × Nat) : IO Unit := do
  printEventRecord 6 s!"rss_{label}" 0 0
    [ ("connections", toString connections)
    , ("vm_rss_kb", toString rss.1)
    , ("vm_hwm_kb", toString rss.2) ]

/-- Poll the server's synchronous observation snapshot until a newly accepted server
connection reports established, within a small bounded budget. A stale handshaking connection
left by an Initial retransmission never reports established. -/
private def awaitServerEstablished (clock : LeanIn.Runtime.Clock)
    (candidate : ConnectionHandle) (fuel : Nat := 25) : IOAsync Bool := do
  let mut index := 0
  let mut established := false
  while !established && index < fuel do
    index := index + 1
    let observation ← liftIO (ConnectionHandle.observation candidate)
    if observation.status == Quic.Connection.Engine.Status.established then
      established := true
    else if index < fuel then
      let sleepAction : IOAsync Unit :=
        LeanIn.Task.EAsync.ofAsync
          (LeanIn.Runtime.Time.sleep clock (Std.Time.Millisecond.Offset.ofNat 1))
      let _ ← sleepAction
      pure ()
  pure established

private def otherConnectionQueued (turn : ProgressTurn) (connIndex : Nat) : Bool :=
  let rec go (position : Nat) (remaining : List Bool) : Bool :=
    match remaining with
    | [] => false
    | head :: tail =>
        if position == connIndex then go (position + 1) tail
        else if head then true
        else go (position + 1) tail
  go 0 turn.queued

private structure FairnessAnalysis where
  perConnectionMaxWaitTurns : List (Nat × Nat)
  maxWaitTurns : Nat
  perConnectionMaxRunTurns : List (Nat × Nat)
  maxRunTurns : Nat
  connectionsExceedingRunOne : Nat
  repeatedRunWhileOtherQueued : Bool
  turnCount : Nat

/-- Deterministic structural analysis over the ordered live-hook turn log.
- Observational wait metric: a connection is in a wait run on a turn when it has server-emitted
  but unforwarded pieces, makes no piece progress on that turn, and another connection forwards a
  piece on that turn. Reported only as an observation, never as a pass/fail threshold.
- Structural fairness metric: the longest run of consecutive live-hook turns by one connection
  while at least one other connection has server-emitted but unforwarded pieces in that turn's
  snapshot. Also counts connections whose run exceeds one and flags whether any such repeat
  occurred. -/
private def analyzeFairness (connections : Nat) (turns : List ProgressTurn) :
    FairnessAnalysis := Id.run do
  let mut perConnectionWait : List (Nat × Nat) := []
  let mut perConnectionRun : List (Nat × Nat) := []
  let mut overallWait := (0 : Nat)
  let mut overallRun := (0 : Nat)
  let mut exceedingOne := (0 : Nat)
  for connIndex in List.range connections do
    let mut waitRun := (0 : Nat)
    let mut waitBest := (0 : Nat)
    let mut run := (0 : Nat)
    let mut best := (0 : Nat)
    let mut previousForwarded := (0 : Nat)
    for turn in turns do
      let forwarded := listGetAt turn.forwarded connIndex
      let emitted := listGetAt turn.emitted connIndex
      let progressed := forwarded > previousForwarded
      let queuedBefore := emitted > previousForwarded
      let queuedAfter := emitted > forwarded
      let otherProgress := turn.connIndex != connIndex && turn.piecesForwarded > 0
      if !progressed && queuedBefore && queuedAfter && otherProgress then
        waitRun := waitRun + 1
        if waitRun > waitBest then waitBest := waitRun
      else
        waitRun := 0
      previousForwarded := forwarded
      if turn.connIndex == connIndex && otherConnectionQueued turn connIndex then
        run := run + 1
        if run > best then best := run
      else
        run := 0
    perConnectionWait := perConnectionWait ++ [(connIndex, waitBest)]
    perConnectionRun := perConnectionRun ++ [(connIndex, best)]
    overallWait := Nat.max overallWait waitBest
    overallRun := Nat.max overallRun best
    if best > 1 then exceedingOne := exceedingOne + 1
  pure { perConnectionMaxWaitTurns := perConnectionWait
         maxWaitTurns := overallWait
         perConnectionMaxRunTurns := perConnectionRun
         maxRunTurns := overallRun
         connectionsExceedingRunOne := exceedingOne
         repeatedRunWhileOtherQueued := decide (overallRun > 1)
         turnCount := turns.length }

private def leg6Program (e : LeanIn.Runtime.Executor 256) (files : ScaleCredentials)
    (opts : Options) (rssStart : Nat × Nat) : IOAsync Unit := do
  let config := scaleConfigOf opts
  let connections := config.connections
  if connections == 0 then
    throw (.userError "leg6: --connections must be positive")
  if config.pieceBytes < 8 || config.rounds == 0
      || config.piecesPerConnection % config.rounds != 0 then
    throw (.userError "leg6: invalid workload configuration")
  let turnConfig := scaleTurnConfig
  let tracker ← liftIO newTrackedClock
  let clock := tracker.clock
  let measuring ← liftIO (Std.Mutex.new false)
  let emitTable ← liftIO (Std.Mutex.new ([] : List (Nat × Nat)))
  let resultsTable ← liftIO (Std.Mutex.new ([] : List (Nat × ConnResult)))
  let progressState ← liftIO (Std.Mutex.new
    ({ emitted := List.replicate connections 0,
       forwarded := List.replicate connections 0,
       turns := [] } : ProgressState))
  liftIO (emitRssRow "start" connections rssStart)
  liftIO <| printEventRecord 6 "config" 0 0
    [ ("connections", toString connections)
    , ("owner_lane_worker", "0")
    , ("server_lane_worker", "1")
    , ("orchestrator_lane_worker", "2")
    , ("executor_workers", "3")
    , ("pieces_per_connection", toString config.piecesPerConnection)
    , ("piece_bytes", toString config.pieceBytes)
    , ("piece_bytes_total_per_connection", toString (config.piecesPerConnection * config.pieceBytes))
    , ("rounds", toString config.rounds)
    , ("pieces_per_round", toString config.piecesPerRound)
    , ("idle_gaps", toString config.idleGaps)
    , ("idle_gap_ms", toString config.idleGapMs)
    , ("scheduled_idle_gap_ns", toString (config.scheduledIdleGapNs))
    , ("streams_per_connection", "2")
    , ("stress_workload", "burst_pending_chunked_deferral")
    , ("burst_pieces_per_round", toString config.piecesPerRound)
    , ("hook_chunk_bytes", toString scaleChunkBytes)
    , ("fairness_metric_role", "observational_plus_structural_run")
    , ("fairness_structural_metric",
        "max_same_connection_run_turns_while_other_queued")
    , ("fairness_observational_metrics",
        "max_wait_turns_while_queued,progress_gap_distribution")
    , ("turn_max_events", toString turnConfig.maxEventsPerTurn)
    , ("turn_max_packets", toString turnConfig.maxPacketsPerTurn)
    , ("turn_max_actions", toString turnConfig.maxActionsPerTurn)
    , ("turn_max_data_bytes", toString turnConfig.maxDataBytesPerTurn)
    , ("turn_max_write_bytes", toString turnConfig.maxWriteBytesPerTurn)
    , ("turn_max_ops", toString turnConfig.maxOpsPerTurn)
    , ("turn_max_readable_streams", toString turnConfig.maxReadableStreamsPerTurn)
    , ("read_timeout_ms", toString scaleReadTimeoutMs)
    , ("setup_timeout_ms", toString scaleStartTimeoutMs)
    , ("service_timeout_ms", toString scaleServiceTimeoutMs)
    , ("measured_window_definition", "server_workload_start_to_validation_end")
    , ("turn_latency_definition", "live_hook_turn_duration")
    , ("packet_latency_definition", "server_emit_to_client_forward_acceptance")
    , ("per_connection_throughput_definition", "shared_measured_window_and_active_transfer")
    , ("gap_metrics_role", "observational_only")
    , ("connections_fresh_process", "true")
    ]
  -- Server endpoint on worker lane 1.
  let serverConfig := scaleServerConfig clock files
  let server ← runOnWorker e 1 "leg6 server start" clock scaleStartTimeoutMs
    (mustDriver "leg6 server start" (Server.start serverConfig))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let mut clientRefs : Array ClientRef := #[]
  let mut serverStreams : Array ServerStreams := #[]
  let mut clientLanes : List OwnerLane := []
  let mut serverLanes : List OwnerLane := []
  let mut duplicateServerConnections := (0 : Nat)
  for index in List.range connections do
    let hookState ← liftIO (IO.mkRef ({ connIndex := index } : HookState))
    let env : HookEnv :=
      { connIndex := index
        piecesPerConnection := config.piecesPerConnection
        pieceBytes := config.pieceBytes
        chunkBytes := scaleChunkBytes
        turnConfig := turnConfig
        measuring := measuring
        emitTable := emitTable
        results := resultsTable
        progress := progressState }
    let hook := makeHook env hookState
    let options : SessionOptions := { liveHook := some hook, turnConfig := turnConfig }
    let clientConfig := scaleClientConfig clock files serverAddr index
    let client ← runOnWorker e 0 s!"leg6 client {index} start" clock scaleStartTimeoutMs
      (mustDriver s!"leg6 client {index} start"
        (Client.startWithOptions clientConfig options))
    let clientWait ← runOnWorker e 0 s!"leg6 client {index} waitEstablished" clock scaleStartTimeoutMs
      (captureDriver (ConnectionHandle.waitEstablished client))
    match clientWait with
    | .ok () => pure ()
    | .error error =>
        let cObs ← liftIO (ConnectionHandle.observation client)
        throw (.userError
          s!"leg6 client {index} waitEstablished: {reprStr error}; client={reprStr cObs}")
    -- An Initial retransmission can create a stale handshaking server connection before the
    -- active one. Accept candidates until the established server connection for this client.
    let mut serverConn? : Option ConnectionHandle := none
    let mut acceptAttempts := (0 : Nat)
    while serverConn?.isNone && acceptAttempts < 8 do
      acceptAttempts := acceptAttempts + 1
      let candidate ← runOnWorker e 1 s!"leg6 server accept {index}" clock
        scaleStartTimeoutMs
        (mustDriver s!"leg6 server accept {index}"
          (ServerHandle.acceptConnection server))
      let established ← awaitServerEstablished clock candidate
      if established then
        serverConn? := some candidate
      else
          let discardOutcome ← captureOutcome
            (runOnWorker e 1 s!"leg6 discard duplicate server conn {index}" clock
              scaleStartTimeoutMs
              (mustDriver s!"leg6 discard duplicate server conn {index}"
                (ConnectionHandle.shutdown candidate)))
          match discardOutcome with
          | .ok () => duplicateServerConnections := duplicateServerConnections + 1
          | .error message =>
              throw (.userError
                s!"leg6 discard duplicate server conn {index}: {message}")
    let serverConn ←
      match serverConn? with
      | some candidate => pure candidate
      | none =>
          throw (.userError s!"leg6 server conn {index}: no established server connection accepted within {acceptAttempts} attempts")
    let clientLane ← liftIO (ConnectionHandle.ownerLane client)
    let serverLane ← liftIO (ConnectionHandle.ownerLane serverConn)
    clientLanes := clientLanes ++ [clientLane]
    serverLanes := serverLanes ++ [serverLane]
    let openTask ← spawnOnLaneTo e 0 2
      (boundedIO s!"leg6 client {index} open streams" clock scaleStartTimeoutMs do
        let inbound ← mustDriver s!"leg6 client {index} open inbound"
          (ConnectionHandle.openStream client .bidi)
        let outbound ← mustDriver s!"leg6 client {index} open outbound"
          (ConnectionHandle.openStream client .bidi)
        let _ ← mustDriver s!"leg6 client {index} seed inbound"
          (StreamHandle.write inbound scaleStreamSeed)
        let _ ← mustDriver s!"leg6 client {index} flush inbound seed"
          (StreamHandle.flush inbound)
        let _ ← mustDriver s!"leg6 client {index} seed outbound"
          (StreamHandle.write outbound scaleStreamSeed)
        let _ ← mustDriver s!"leg6 client {index} flush outbound seed"
          (StreamHandle.flush outbound)
        let inboundSid := StreamHandle.streamId inbound
        let outboundSid := StreamHandle.streamId outbound
        let lane ← liftIO (ConnectionHandle.ownerLane client)
        liftIO (hookState.modify fun st => { st with
          expectedLane := some lane
          inboundSid := some inboundSid
          outboundSid := some outboundSid })
        pure (inboundSid, outboundSid))
    let (inboundSid, outboundSid) ← awaitLane openTask
    let streamA ← runOnWorker e 1 s!"leg6 server {index} accept stream A"
      clock scaleStartTimeoutMs
      (mustDriver s!"leg6 server {index} accept stream A"
        (ConnectionHandle.acceptStream serverConn))
    let streamB ← runOnWorker e 1 s!"leg6 server {index} accept stream B"
      clock scaleStartTimeoutMs
      (mustDriver s!"leg6 server {index} accept stream B"
        (ConnectionHandle.acceptStream serverConn))
    let sidA := StreamHandle.streamId streamA
    let sidB := StreamHandle.streamId streamB
    let (inboundStream, outboundStream, serverInboundSid, serverOutboundSid) :=
      if sidA.value < sidB.value then
        (streamA, streamB, sidA, sidB)
      else
        (streamB, streamA, sidB, sidA)
    liftIO do
      ensureEq s!"leg6 conn {index}: server accepts the client inbound stream id"
        inboundSid serverInboundSid
      ensureEq s!"leg6 conn {index}: server accepts the client outbound stream id"
        outboundSid serverOutboundSid
    clientRefs := clientRefs.push { connIndex := index, handle := client, hookState := hookState }
    serverStreams := serverStreams.push
      { connIndex := index, conn := serverConn,
        inbound := inboundStream, outbound := outboundStream }
  -- Owner-lane locality and isolation evidence.
  let orchestratorLane? ← mustDriver "leg6 orchestrator lane" OwnerLane.ofCurrent?
  let some orchestratorLane := orchestratorLane?
    | throw (.userError "leg6: orchestrator has no owner lane")
  let clientRefLane? := clientLanes.head?
  let serverRefLane? := serverLanes.head?
  let clientsSame := clientLanes.all (fun lane =>
    match clientRefLane? with
    | some first => OwnerLane.same lane first
    | none => false)
  let serversSame := serverLanes.all (fun lane =>
    match serverRefLane? with
    | some first => OwnerLane.same lane first
    | none => false)
  let clientServerDistinct :=
    match clientRefLane?, serverRefLane? with
    | some clientLane, some serverLane => !OwnerLane.same clientLane serverLane
    | _, _ => false
  let orchestratorDistinct :=
    match clientRefLane?, serverRefLane? with
    | some clientLane, some serverLane =>
        !OwnerLane.same clientLane orchestratorLane
          && !OwnerLane.same serverLane orchestratorLane
    | _, _ => false
  liftIO do
    ensure "leg6: all client connections share one owner lane" clientsSame
    ensure "leg6: all server connections share one owner lane" serversSame
    ensure "leg6: client owner lane and server lane are distinct" clientServerDistinct
    ensure "leg6: orchestrator lane is distinct from client and server lanes"
      orchestratorDistinct
    printEventRecord 6 "lane" 0 0
      [ ("connections", toString connections)
      , ("clients_same_owner_lane", boolText clientsSame)
      , ("server_connections_same_lane", boolText serversSame)
      , ("client_server_lanes_distinct", boolText clientServerDistinct)
      , ("orchestrator_distinct", boolText orchestratorDistinct)
      ]
  let rssSetup ← liftIO readProcStatus
  liftIO (emitRssRow "after_setup" connections rssSetup)
  -- Run the measured forwarding workload on the server lane.
  let serviceTask ← spawnOnLaneTo e 1 2
      (boundedIO "leg6 server service" clock scaleServiceTimeoutMs
      (serverServiceProgram clock serverStreams config measuring emitTable progressState))
  let serviceOutcome ←
    try
      let result ← awaitLane serviceTask
      pure (.ok result : Except String ServerRunResult)
    catch error =>
      pure (.error (toString error))
  liftIO (measuring.atomically do set false)
  -- Capture client observations before teardown when the workload completed.
  let capturesOutcome : Except String (List ClientCapture) ←
    match serviceOutcome with
    | .error message => pure (.error message)
    | .ok _ =>
        let mut captures : List ClientCapture := []
        for ref in clientRefs do
          let observation ← liftIO (ConnectionHandle.observation ref.handle)
          let turnObservation ← liftIO (ConnectionHandle.turnObservation ref.handle)
          captures := captures ++
            [{ connIndex := ref.connIndex, handle := ref.handle,
               hookState := ref.hookState,
               observation := observation, turnObservation := turnObservation }]
        pure (.ok captures)
  -- Teardown: shut down every client, server connection, and the server endpoint.
  let mut teardownErrors : List String := []
  for ref in clientRefs do
    match ← captureOutcome
        (runOnWorker e 0 s!"leg6 shutdown client {ref.connIndex}" clock
          scaleShutdownTimeoutMs
          (mustDriver s!"leg6 shutdown client {ref.connIndex}"
            (ConnectionHandle.shutdown ref.handle))) with
    | .ok () => pure ()
    | .error message => teardownErrors := teardownErrors ++ [message]
  for stream in serverStreams do
    match ← captureOutcome
        (runOnWorker e 1 s!"leg6 shutdown server conn {stream.connIndex}" clock
          scaleShutdownTimeoutMs
          (mustDriver s!"leg6 shutdown server conn {stream.connIndex}"
            (ConnectionHandle.shutdown stream.conn))) with
    | .ok () => pure ()
    | .error message => teardownErrors := teardownErrors ++ [message]
  match ← captureOutcome
      (runOnWorker e 1 "leg6 server close" clock scaleShutdownTimeoutMs
        (mustDriver "leg6 server close" (ServerHandle.close server))) with
  | .ok () => pure ()
  | .error message => teardownErrors := teardownErrors ++ [message]
  let pendingTimers ← liftIO (pendingTimerCount tracker)
  if pendingTimers != 0 then
    teardownErrors := teardownErrors ++
      [s!"leg6: {pendingTimers} driver timers remained pending after teardown"]
  let rssEnd ← liftIO readProcStatus
  liftIO (emitRssRow "after_teardown" connections rssEnd)
  match teardownErrors with
  | [] => pure ()
  | _ =>
      let serviceDetail :=
        match serviceOutcome with
        | .error message => s!"; service_error={message}"
        | .ok _ => ""
      throw (.userError
        (String.intercalate "; " teardownErrors ++ serviceDetail))
  match serviceOutcome with
  | .error message => throw (.userError message)
  | .ok serverResult =>
      match capturesOutcome with
      | .error message => throw (.userError message)
      | .ok captures =>
          let storedResults ← liftIO (resultsTable.atomically do
            let entries ← get
            pure entries)
          let mut connResults : List ConnResult := []
          let mut validationErrors : List String := []
          for index in List.range connections do
            match storedResults.find? (fun entry => entry.1 == index) with
            | none =>
                validationErrors := validationErrors ++
                  [s!"connection {index}: missing client result snapshot"]
            | some (_, result) =>
                connResults := connResults ++ [result]
                let turnCapsOk :=
                  result.maxEvents <= turnConfig.maxEventsPerTurn
                  && result.maxPackets <= turnConfig.maxPacketsPerTurn
                  && result.maxReadable <= turnConfig.maxReadableStreamsPerTurn
                  && result.maxTakenBytes <= turnConfig.maxDataBytesPerTurn
                  && result.maxWrittenBytes <= turnConfig.maxWriteBytesPerTurn
                  && result.maxOps <= turnConfig.maxOpsPerTurn
                if !turnCapsOk then
                  validationErrors := validationErrors ++
                    [s!"connection {index}: observed turn maxima exceed TurnConfig caps"]
                if result.forwardedPieces != config.piecesPerConnection
                    || result.forwardedBytes != config.piecesPerConnection * config.pieceBytes
                    || !result.inboundFinForwarded then
                  validationErrors := validationErrors ++
                    [s!"connection {index}: client forwarded {result.forwardedPieces} pieces / {result.forwardedBytes} bytes fin={result.inboundFinForwarded}"]
                if result.progressSequence != List.range config.piecesPerConnection then
                  validationErrors := validationErrors ++
                    [s!"connection {index}: progress sequence {reprStr result.progressSequence} is not FIFO 0..{config.piecesPerConnection - 1}"]
                if result.laneChecks == 0 then
                  validationErrors := validationErrors ++
                    [s!"connection {index}: no live-hook lane checks observed"]
                match serverResult.connections.find? (fun item => item.connIndex == index) with
                | none =>
                    validationErrors := validationErrors ++
                      [s!"connection {index}: missing server validation result"]
                | some serverItem =>
                    if serverItem.forwardedPieces != config.piecesPerConnection
                        || serverItem.forwardedBytes
                            != config.piecesPerConnection * config.pieceBytes
                        || !serverItem.finObserved then
                      validationErrors := validationErrors ++
                        [s!"connection {index}: server validated {serverItem.forwardedPieces} pieces / {serverItem.forwardedBytes} bytes fin={serverItem.finObserved}"]
          let stressDeferralConnections :=
            connResults.foldl (fun acc result =>
              if result.deferrals > 0 then acc + 1 else acc) 0
          let stressSustainedConnections :=
            connResults.foldl (fun acc result =>
              if result.deferrals > 0 && result.maxConsecutivePendingTurns >= 2 then
                acc + 1
              else acc) 0
          let stressCapReachConnections :=
            connResults.foldl (fun acc result =>
              if result.maxEvents >= turnConfig.maxEventsPerTurn
                  || result.maxPackets >= turnConfig.maxPacketsPerTurn
                  || result.maxReadable >= turnConfig.maxReadableStreamsPerTurn
                  || result.maxTakenBytes >= turnConfig.maxDataBytesPerTurn
                  || result.maxWrittenBytes >= turnConfig.maxWriteBytesPerTurn
                  || result.maxOps >= turnConfig.maxOpsPerTurn then
                acc + 1
              else acc) 0
          if stressDeferralConnections == 0 then
            validationErrors := validationErrors ++
              ["stress workload produced no bounded deferral"]
          if stressSustainedConnections != connections then
            validationErrors := validationErrors ++
              [s!"stress workload sustained pending work on {stressSustainedConnections} of {connections} connections"]
          if stressCapReachConnections == 0 then
            validationErrors := validationErrors ++
              ["stress workload did not reach any TurnConfig cap"]
          if captures.isEmpty then
            validationErrors := validationErrors ++ ["no client captures"]
          for capture in captures do
            let observation := capture.observation
            let turnObs := capture.turnObservation
            if observation.status != Quic.Connection.Engine.Status.established then
              validationErrors := validationErrors ++
                [s!"connection {capture.connIndex}: not established at workload end"]
            if observation.closeInfo.isSome then
              validationErrors := validationErrors ++
                [s!"connection {capture.connIndex}: unexpected close info"]
            if turnObs.hookFailures != 0 || turnObs.lastHookError.isSome then
              validationErrors := validationErrors ++
                [s!"connection {capture.connIndex}: hook failure observed"]
            if turnObs.batchEventsHighWater > turnConfig.maxEventsPerTurn
                || turnObs.batchPacketsHighWater > turnConfig.maxPacketsPerTurn then
              validationErrors := validationErrors ++
                [s!"connection {capture.connIndex}: turn observation high-water exceeds caps"]
          match validationErrors with
          | [] => pure ()
          | _ => throw (.userError (String.intercalate "; " validationErrors))
          let progressTurns ← liftIO (progressState.atomically do
            let st ← get
            pure st.turns.reverse)
          let fairness := analyzeFairness connections progressTurns
          let waitTurnsFor (index : Nat) : Nat :=
            match fairness.perConnectionMaxWaitTurns.find? (fun item => item.1 == index) with
            | some item => item.2
            | none => 0
          let runTurnsFor (index : Nat) : Nat :=
            match fairness.perConnectionMaxRunTurns.find? (fun item => item.1 == index) with
            | some item => item.2
            | none => 0
          let totalBytes := connections * config.piecesPerConnection * config.pieceBytes
          let windowNs := satSub serverResult.validationEndNs serverResult.windowStartNs
          if windowNs == 0 then
            throw (.userError "leg6: measured window was zero nanoseconds")
          let aggregateTurnSamples :=
            connResults.foldl (fun acc item => acc ++ item.turnLatencies) []
          let aggregatePacketSamples :=
            connResults.foldl (fun acc item => acc ++ item.packetLatencies) []
          let turnStats := statsOf aggregateTurnSamples
          let packetStats := statsOf aggregatePacketSamples
          let mut turnP99Min := (0 : Nat)
          let mut turnP99Max := (0 : Nat)
          let mut packetP99Min := (0 : Nat)
          let mut packetP99Max := (0 : Nat)
          let mut firstFlag := true
          let mut minForwarded := (0 : Nat)
          let mut maxForwarded := (0 : Nat)
          let mut minTurns := (0 : Nat)
          let mut maxTurns := (0 : Nat)
          let mut minFirstOffset := (0 : Nat)
          let mut maxFirstOffset := (0 : Nat)
          let mut minLastOffset := (0 : Nat)
          let mut maxLastOffset := (0 : Nat)
          let mut maxNoProgressGap := (0 : Nat)
          let mut minNoProgressGap := (0 : Nat)
          let mut zeroProgress := (0 : Nat)
          let mut underBudget := (0 : Nat)
          for index in List.range connections do
            match connResults.find? (fun item => item.connIndex == index),
                captures.find? (fun capture => capture.connIndex == index) with
            | some result, some capture =>
                let turnP50 := percentileNs result.turnLatencies 50
                let turnP99 := percentileNs result.turnLatencies 99
                let packetP50 := percentileNs result.packetLatencies 50
                let packetP99 := percentileNs result.packetLatencies 99
                let resultTurnSt := statsOf result.turnLatencies
                let resultPacketSt := statsOf result.packetLatencies
                let firstOffset :=
                  match result.firstProgressNs with
                  | some stamp => satSub stamp serverResult.windowStartNs
                  | none => windowNs
                let lastOffset :=
                  match result.lastProgressNs with
                  | some stamp => satSub stamp serverResult.windowStartNs
                  | none => 0
                let perConnBytes := result.forwardedBytes
                let perConnBytesPerSec :=
                  if windowNs == 0 then 0 else (perConnBytes * 1_000_000_000) / windowNs
                let perConnMibPerSec :=
                  fixed3 (perConnBytes * 1_000_000_000) (windowNs * 1_048_576)
                let activeTransferNs := satSub lastOffset firstOffset
                let activeBytesPerSec :=
                  if activeTransferNs == 0 then 0
                  else (perConnBytes * 1_000_000_000) / activeTransferNs
                let activeMibPerSec :=
                  fixed3 (perConnBytes * 1_000_000_000) (activeTransferNs * 1_048_576)
                let turnObs := capture.turnObservation
                if firstFlag then
                  firstFlag := false
                  turnP99Min := turnP99
                  turnP99Max := turnP99
                  packetP99Min := packetP99
                  packetP99Max := packetP99
                  minForwarded := result.forwardedPieces
                  maxForwarded := result.forwardedPieces
                  minTurns := result.turns
                  maxTurns := result.turns
                  minFirstOffset := firstOffset
                  maxFirstOffset := firstOffset
                  minLastOffset := lastOffset
                  maxLastOffset := lastOffset
                  minNoProgressGap := result.maxProgressGapNs
                else
                  turnP99Min := Nat.min turnP99Min turnP99
                  turnP99Max := Nat.max turnP99Max turnP99
                  packetP99Min := Nat.min packetP99Min packetP99
                  packetP99Max := Nat.max packetP99Max packetP99
                  minForwarded := Nat.min minForwarded result.forwardedPieces
                  maxForwarded := Nat.max maxForwarded result.forwardedPieces
                  minTurns := Nat.min minTurns result.turns
                  maxTurns := Nat.max maxTurns result.turns
                  minFirstOffset := Nat.min minFirstOffset firstOffset
                  maxFirstOffset := Nat.max maxFirstOffset firstOffset
                  minLastOffset := Nat.min minLastOffset lastOffset
                  maxLastOffset := Nat.max maxLastOffset lastOffset
                  minNoProgressGap := Nat.min minNoProgressGap result.maxProgressGapNs
                maxNoProgressGap := Nat.max maxNoProgressGap result.maxProgressGapNs
                if result.forwardedPieces == 0 then zeroProgress := zeroProgress + 1
                if result.forwardedPieces < config.piecesPerConnection then
                  underBudget := underBudget + 1
                liftIO <| printEventRecord 6 "conn" 0 0
                  [ ("connections", toString connections)
                  , ("conn_index", toString index)
                  , ("forwarded_pieces", toString result.forwardedPieces)
                  , ("forwarded_bytes", toString result.forwardedBytes)
                  , ("inbound_fin_forwarded", boolText result.inboundFinForwarded)
                  , ("turn_count", toString result.turns)
                  , ("turn_p50_ns", toString turnP50)
                  , ("turn_p99_ns", toString turnP99)
                  , ("turn_min_ns", toString resultTurnSt.minNs)
                  , ("turn_mean_ns", toString resultTurnSt.meanNs)
                  , ("turn_max_ns", toString resultTurnSt.maxNs)
                  , ("packet_count", toString result.packetLatencies.length)
                  , ("packet_p50_ns", toString packetP50)
                  , ("packet_p99_ns", toString packetP99)
                  , ("packet_min_ns", toString resultPacketSt.minNs)
                  , ("packet_mean_ns", toString resultPacketSt.meanNs)
                  , ("packet_max_ns", toString resultPacketSt.maxNs)
                  , ("wakes_network", toString result.wakeNetwork)
                  , ("wakes_timer", toString result.wakeTimer)
                  , ("wakes_app_wake", toString result.wakeAppWake)
                  , ("wakes_readable", toString result.wakeReadable)
                  , ("wakes_credit", toString result.wakeCredit)
                  , ("wakes_connection", toString result.wakeConnection)
                  , ("turn_obs_owner_turns", toString turnObs.ownerTurns)
                  , ("turn_obs_live_hook_invocations", toString turnObs.liveHookInvocations)
                  , ("turn_obs_hook_failures", toString turnObs.hookFailures)
                  , ("turn_obs_batch_events_hw", toString turnObs.batchEventsHighWater)
                  , ("turn_obs_batch_packets_hw", toString turnObs.batchPacketsHighWater)
                  , ("turn_obs_batch_actions_hw", toString turnObs.batchActionsHighWater)
                  , ("turn_obs_deferred_pending", toString turnObs.deferredPending)
                  , ("turn_obs_deferred_applied", toString turnObs.deferredApplied)
                  , ("turn_obs_coalesced_emissions", toString turnObs.coalescedEmissions)
                  , ("max_events_per_turn", toString result.maxEvents)
                  , ("max_packets_per_turn", toString result.maxPackets)
                  , ("max_readable_per_turn", toString result.maxReadable)
                  , ("max_taken_bytes_per_turn", toString result.maxTakenBytes)
                  , ("max_written_bytes_per_turn", toString result.maxWrittenBytes)
                  , ("max_ops_per_turn", toString result.maxOps)
                  , ("total_taken_bytes", toString result.totalTakenBytes)
                  , ("total_written_bytes", toString result.totalWrittenBytes)
                  , ("total_ops", toString result.totalOps)
                  , ("deferrals", toString result.deferrals)
                  , ("deferrals_turn_budget", toString result.deferralsTurnBudget)
                  , ("pending_turns", toString result.pendingTurns)
                  , ("max_consecutive_pending_turns",
                      toString result.maxConsecutivePendingTurns)
                  , ("max_pending_depth", toString result.maxPendingDepth)
                  , ("max_pending_bytes", toString result.maxPendingBytes)
                  , ("lane_checks", toString result.laneChecks)
                  , ("progress_sequence",
                      String.intercalate "," (result.progressSequence.map toString))
                  , ("progress_count", toString result.progressSequence.length)
                  , ("max_wait_turns_while_queued", toString (waitTurnsFor index))
                  , ("max_same_connection_run_turns_while_other_queued",
                      toString (runTurnsFor index))
                  , ("same_connection_run_gt_1_while_other_queued",
                      boolText (natGtOne (runTurnsFor index)))
                  , ("fairness_metric_role", "observational_plus_structural_run")
                  , ("first_progress_offset_ns", toString firstOffset)
                  , ("last_progress_offset_ns", toString lastOffset)
                  , ("active_transfer_ns", toString activeTransferNs)
                  , ("observational_max_progress_gap_ns",
                      toString result.maxProgressGapNs)
                  , ("shared_window_throughput_bytes_per_sec",
                      toString perConnBytesPerSec)
                  , ("shared_window_throughput_mib_per_sec", perConnMibPerSec)
                  , ("active_transfer_throughput_bytes_per_sec",
                      toString activeBytesPerSec)
                  , ("active_transfer_throughput_mib_per_sec", activeMibPerSec)
                  , ("bounds_ok", "true")
                  ]
            | _, _ => pure ()
          let aggregateBytesPerSec :=
            if windowNs == 0 then 0 else (totalBytes * 1_000_000_000) / windowNs
          let aggregateMibPerSec :=
            fixed3 (totalBytes * 1_000_000_000) (windowNs * 1_048_576)
          let mut aggregateWakeNet := (0 : Nat)
          let mut aggregateWakeTmr := (0 : Nat)
          let mut aggregateWakeApp := (0 : Nat)
          let mut aggregateWakeRdr := (0 : Nat)
          let mut aggregateWakeCrd := (0 : Nat)
          let mut aggregateWakeCon := (0 : Nat)
          for result in connResults do
            aggregateWakeNet := aggregateWakeNet + result.wakeNetwork
            aggregateWakeTmr := aggregateWakeTmr + result.wakeTimer
            aggregateWakeApp := aggregateWakeApp + result.wakeAppWake
            aggregateWakeRdr := aggregateWakeRdr + result.wakeReadable
            aggregateWakeCrd := aggregateWakeCrd + result.wakeCredit
            aggregateWakeCon := aggregateWakeCon + result.wakeConnection
          let maxEventsAny :=
            connResults.foldl (fun acc result => Nat.max acc result.maxEvents) 0
          let maxPacketsAny :=
            connResults.foldl (fun acc result => Nat.max acc result.maxPackets) 0
          let maxReadableAny :=
            connResults.foldl (fun acc result => Nat.max acc result.maxReadable) 0
          let maxTakenAny :=
            connResults.foldl (fun acc result => Nat.max acc result.maxTakenBytes) 0
          let maxWrittenAny :=
            connResults.foldl (fun acc result => Nat.max acc result.maxWrittenBytes) 0
          let maxOpsAny :=
            connResults.foldl (fun acc result => Nat.max acc result.maxOps) 0
          let minConsecutivePending :=
            connResults.foldl (fun acc (result : ConnResult) =>
              Nat.min acc result.maxConsecutivePendingTurns)
              (match connResults with
               | [] => 0
               | first :: _ => first.maxConsecutivePendingTurns)
          let maxConsecutivePending :=
            connResults.foldl (fun acc result =>
              Nat.max acc result.maxConsecutivePendingTurns) 0
          let minPendingTurns :=
            connResults.foldl (fun acc (result : ConnResult) =>
              Nat.min acc result.pendingTurns)
              (match connResults with
               | [] => 0
               | first :: _ => first.pendingTurns)
          let maxPendingTurns :=
            connResults.foldl (fun acc result => Nat.max acc result.pendingTurns) 0
          let maxPendingDepthAny :=
            connResults.foldl (fun acc result => Nat.max acc result.maxPendingDepth) 0
          let maxPendingBytesAny :=
            connResults.foldl (fun acc result => Nat.max acc result.maxPendingBytes) 0
          let deferralsTotal :=
            connResults.foldl (fun acc result => acc + result.deferrals) 0
          let deferralsBudgetTotal :=
            connResults.foldl (fun acc result => acc + result.deferralsTurnBudget) 0
          let perConnMaxRunString :=
            String.intercalate ","
              (fairness.perConnectionMaxRunTurns.map fun item => toString item.2)
          liftIO <| printEventRecord 6 "aggregate" 0 0
            [ ("connections", toString connections)
            , ("duplicate_server_connections_discarded",
                toString duplicateServerConnections)
            , ("duplicate_server_connections_scope",
                "setup_only_excluded_from_window")
            , ("stress_workload", "burst_pending_chunked_deferral")
            , ("fairness_metric_role", "observational_plus_structural_run")
            , ("fairness_structural_metric",
                "max_same_connection_run_turns_while_other_queued")
            , ("fairness_observational_metrics",
                "max_wait_turns_while_queued,progress_gap_distribution")
            , ("progress_log_turns", toString fairness.turnCount)
            , ("max_wait_turns_while_queued", toString fairness.maxWaitTurns)
            , ("max_same_connection_run_turns_while_other_queued",
                toString fairness.maxRunTurns)
            , ("connections_exceeding_run_1_while_other_queued",
                toString fairness.connectionsExceedingRunOne)
            , ("same_connection_run_gt1_while_other_queued",
                boolText fairness.repeatedRunWhileOtherQueued)
            , ("per_connection_max_same_connection_run_turns_while_other_queued",
                perConnMaxRunString)
            , ("stress_deferral_connections",
                toString stressDeferralConnections)
            , ("stress_sustained_pending_connections",
                toString stressSustainedConnections)
            , ("stress_cap_reach_connections",
                toString stressCapReachConnections)
            , ("deferrals_total", toString deferralsTotal)
            , ("deferrals_turn_budget_total", toString deferralsBudgetTotal)
            , ("min_max_consecutive_pending_turns",
                toString minConsecutivePending)
            , ("max_max_consecutive_pending_turns",
                toString maxConsecutivePending)
            , ("min_pending_turns", toString minPendingTurns)
            , ("max_pending_turns", toString maxPendingTurns)
            , ("max_pending_depth_any", toString maxPendingDepthAny)
            , ("max_pending_bytes_any", toString maxPendingBytesAny)
            , ("max_events_per_turn_any", toString maxEventsAny)
            , ("max_packets_per_turn_any", toString maxPacketsAny)
            , ("max_readable_per_turn_any", toString maxReadableAny)
            , ("max_taken_bytes_per_turn_any", toString maxTakenAny)
            , ("max_written_bytes_per_turn_any", toString maxWrittenAny)
            , ("max_ops_per_turn_any", toString maxOpsAny)
            , ("turn_max_events", toString turnConfig.maxEventsPerTurn)
            , ("turn_max_packets", toString turnConfig.maxPacketsPerTurn)
            , ("turn_max_readable_streams",
                toString turnConfig.maxReadableStreamsPerTurn)
            , ("turn_max_data_bytes", toString turnConfig.maxDataBytesPerTurn)
            , ("turn_max_write_bytes", toString turnConfig.maxWriteBytesPerTurn)
            , ("turn_max_ops", toString turnConfig.maxOpsPerTurn)
            , ("measured_window_ns", toString windowNs)
            , ("emission_window_ns",
                toString (satSub serverResult.emissionEndNs serverResult.windowStartNs))
            , ("validation_window_ns",
                toString (satSub serverResult.validationEndNs serverResult.emissionEndNs))
            , ("scheduled_idle_gap_ns", toString (config.scheduledIdleGapNs))
            , ("forwarded_bytes_total", toString totalBytes)
            , ("forwarded_pieces_total",
                toString (connections * config.piecesPerConnection))
            , ("forwarded_bytes_per_connection",
                toString (config.piecesPerConnection * config.pieceBytes))
            , ("aggregate_throughput_bytes_per_sec", toString aggregateBytesPerSec)
            , ("aggregate_throughput_mib_per_sec", aggregateMibPerSec)
            , ("turn_latency_count", toString aggregateTurnSamples.length)
            , ("turn_p50_ns", toString (percentileNs aggregateTurnSamples 50))
            , ("turn_p99_ns", toString (percentileNs aggregateTurnSamples 99))
            , ("turn_min_ns", toString turnStats.minNs)
            , ("turn_mean_ns", toString turnStats.meanNs)
            , ("turn_max_ns", toString turnStats.maxNs)
            , ("packet_latency_count", toString aggregatePacketSamples.length)
            , ("packet_p50_ns", toString (percentileNs aggregatePacketSamples 50))
            , ("packet_p99_ns", toString (percentileNs aggregatePacketSamples 99))
            , ("packet_min_ns", toString packetStats.minNs)
            , ("packet_mean_ns", toString packetStats.meanNs)
            , ("packet_max_ns", toString packetStats.maxNs)
            , ("turn_p99_min_ns", toString turnP99Min)
            , ("turn_p99_max_ns", toString turnP99Max)
            , ("turn_p99_spread_ns", toString (satSub turnP99Max turnP99Min))
            , ("packet_p99_min_ns", toString packetP99Min)
            , ("packet_p99_max_ns", toString packetP99Max)
            , ("packet_p99_spread_ns", toString (satSub packetP99Max packetP99Min))
            , ("wakes_network_total", toString aggregateWakeNet)
            , ("wakes_timer_total", toString aggregateWakeTmr)
            , ("wakes_app_wake_total", toString aggregateWakeApp)
            , ("wakes_readable_total", toString aggregateWakeRdr)
            , ("wakes_credit_total", toString aggregateWakeCrd)
            , ("wakes_connection_total", toString aggregateWakeCon)
            , ("min_forwarded_pieces", toString minForwarded)
            , ("max_forwarded_pieces", toString maxForwarded)
            , ("min_turn_count", toString minTurns)
            , ("max_turn_count", toString maxTurns)
            , ("min_first_progress_offset_ns", toString minFirstOffset)
            , ("max_first_progress_offset_ns", toString maxFirstOffset)
            , ("first_progress_spread_ns", toString (satSub maxFirstOffset minFirstOffset))
            , ("min_last_progress_offset_ns", toString minLastOffset)
            , ("max_last_progress_offset_ns", toString maxLastOffset)
            , ("last_progress_spread_ns", toString (satSub maxLastOffset minLastOffset))
            , ("observational_min_max_no_progress_gap_ns",
                toString minNoProgressGap)
            , ("observational_max_no_progress_gap_ns",
                toString maxNoProgressGap)
            , ("zero_progress_connections", toString zeroProgress)
            , ("under_budget_connections", toString underBudget)
            , ("rss_start_kb", toString rssStart.1)
            , ("rss_after_setup_kb", toString rssSetup.1)
            , ("rss_after_teardown_kb", toString rssEnd.1)
            , ("vm_hwm_start_kb", toString rssStart.2)
            , ("vm_hwm_after_setup_kb", toString rssSetup.2)
            , ("vm_hwm_after_teardown_kb", toString rssEnd.2)
            , ("pending_driver_timers_after_teardown", toString pendingTimers)
            ]
          pure ()

/-- Run leg 6 in a fresh process for the requested connection count. -/
def leg6Scenario (opts : Options) : IO Unit := do
  let files ← readScaleCredentials
  let rssStart ← readProcStatus
  let e : LeanIn.Runtime.Executor 256 ←
    LeanIn.Sched.Executor.new LeanIn.Task.Item 256 3
  let carriers ← LeanIn.Runtime.startCarriers e 3
  let latch ← Latch.new
  let resultRef ← IO.mkRef (none : Option (Except IO.Error Unit))
  let program : IOAsync Unit := leg6Program e files opts rssStart
  let spawnOutcome : Except IO.Error Unit ←
    try
      spawnPinnedRoot e 2 program (fun result => do
        resultRef.set (some result)
        latch.signal)
      pure (.ok ())
    catch error =>
      pure (.error error)
  match spawnOutcome with
  | .error error =>
      try
        LeanIn.Runtime.Carriers.stop carriers
        LeanIn.Runtime.Carriers.join carriers
      catch _ => pure ()
      throw (IO.userError s!"leg6: failed to launch the orchestrator: {error}")
  | .ok () =>
      latch.wait
      let teardown : Option IO.Error ←
        try
          LeanIn.Runtime.Carriers.stop carriers
          LeanIn.Runtime.Carriers.join carriers
          pure none
        catch error =>
          pure (some error)
      match teardown with
      | some error =>
          throw (IO.userError s!"leg6: runtime teardown failed: {error}")
      | none =>
          match ← resultRef.get with
          | some (.ok ()) => pure ()
          | some (.error error) => throw error
          | none => throw (IO.userError "leg6: orchestrator produced no result")

end Bench
