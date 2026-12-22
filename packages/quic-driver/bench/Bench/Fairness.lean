import Bench.Stats

/-!
# FAIR1 — co-located client owner-lane fairness contract

Two client connections A and B share one LeanIn executor worker lane (worker 0) while the
loopback server endpoint runs on worker 1 and the orchestrator on worker 2. After both
connections have established, each carries two paired client-initiated bidirectional streams:
the server emits four 1024-byte pieces on the inbound stream and finishes it, and each client
live hook forwards every piece to its outbound stream with a tight turn budget
(`maxWriteBytesPerTurn = 512`, `maxOpsPerTurn = 3`), so each connection has sustained pending
work across multiple turns.

An in-process scheduling gate holds both hooks in a pre-observation staging phase that drains
the server-emitted bytes and FIN into hook-local buffers without forwarding. Once both
connections hold all queued pieces, the gate opens and both connections are requested for a
turn together. Every live-hook turn in the observed window records its connection identity and
the emitted-but-unforwarded state of each connection. The scenario asserts that no connection
receives two consecutive live-hook turns while the other connection still has queued
unforwarded work; that both connections forward every piece with exact payload, FIFO order,
and FIN; and that teardown leaves no pending driver timers.

Only public `QuicDriver` operations, options, handles, turn contexts, and observations are
used over real loopback UDP/TLS with runtime-generated credentials. No elapsed-time threshold
is asserted.
-/

namespace Bench

open QuicDriver

/-! ## Fixed workload and turn bounds -/

private def fairConnections : Nat := 2

private def fairPiecesPerConnection : Nat := 4

private def fairPieceBytes : Nat := 1024

private def fairChunkBytes : Nat := 512

private def fairIdleMs : Nat := 10_000_000

private def fairMaxStreams : Nat := 16

private def fairMaxData : Nat := 1_048_576

private def fairReadTimeoutMs : Nat := 5_000

private def fairStartTimeoutMs : Nat := 10_000

private def fairServiceTimeoutMs : Nat := 60_000

private def fairShutdownTimeoutMs : Nat := 10_000

private def fairTurnConfig : TurnConfig :=
  { maxEventsPerTurn := 64
    maxPacketsPerTurn := 32
    maxActionsPerTurn := 8
    maxDataBytesPerTurn := 1024
    maxWriteBytesPerTurn := fairChunkBytes
    maxOpsPerTurn := 3
    maxReadableStreamsPerTurn := 8 }

private def fairPieceByteArray (connIndex pieceIndex pieceBytes : Nat) : ByteArray :=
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

private def fairBoolText (value : Bool) : String :=
  if value then "true" else "false"

private def fairSatSub (a b : Nat) : Nat :=
  if a >= b then a - b else 0

/-! ## Credentials and connection configuration -/

private structure FairCredentials where
  ca : String
  serverCert : String
  serverKey : String
  clientCert : String
  clientKey : String

private def requireFairEnv (name : String) : IO String := do
  match ← IO.getEnv name with
  | some value =>
      if value.isEmpty then
        throw (IO.userError s!"required environment variable {name} is empty")
      else pure value
  | none => throw (IO.userError s!"required environment variable {name} is missing")

private def requireFairFile (name path : String) : IO String := do
  if ← (System.FilePath.mk path).pathExists then pure path
  else throw (IO.userError s!"{name} names a missing file: {path}")

private def readFairCredentials : IO FairCredentials := do
  let ca ← requireFairFile "QUIC_DRIVER_CA" (← requireFairEnv "QUIC_DRIVER_CA")
  let serverCert ← requireFairFile "QUIC_DRIVER_SERVER_CERT"
    (← requireFairEnv "QUIC_DRIVER_SERVER_CERT")
  let serverKey ← requireFairFile "QUIC_DRIVER_SERVER_KEY"
    (← requireFairEnv "QUIC_DRIVER_SERVER_KEY")
  let clientCert ← requireFairFile "QUIC_DRIVER_CLIENT_CERT"
    (← requireFairEnv "QUIC_DRIVER_CLIENT_CERT")
  let clientKey ← requireFairFile "QUIC_DRIVER_CLIENT_KEY"
    (← requireFairEnv "QUIC_DRIVER_CLIENT_KEY")
  pure { ca := ca, serverCert := serverCert, serverKey := serverKey,
         clientCert := clientCert, clientKey := clientKey }

private def fairClientCreds (files : FairCredentials) : TlsCredentials :=
  { host := "localhost"
    caFile := some files.ca
    clientCertFile := some files.clientCert
    clientKeyFile := some files.clientKey }

private def fairServerCreds (files : FairCredentials) : TlsCredentials :=
  { host := ""
    caFile := some files.ca
    serverCertFile := some files.serverCert
    serverKeyFile := some files.serverKey }

private def fairServerScid : Quic.Bytes := [0x55, 0x66, 0x77, 0x88]

private def fairBaseDcid : Quic.Bytes := [0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, 0x57, 0x08]

private def fairAlpn : Quic.Bytes := [0x68, 0x33]

private def fairStreamSeed : Quic.Bytes := [0x53]

private def fairClientScidFor (index : Nat) : Quic.Bytes :=
  [ 0x11, 0x22, 0x33, UInt8.ofNat ((index / 256) % 256),
    UInt8.ofNat (index % 256) ]

private def fairClientDcidFor (index : Nat) : Quic.Bytes :=
  [ 0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, UInt8.ofNat ((index / 256) % 256),
    UInt8.ofNat (index % 256) ]

private def fairVarint (value : Nat) : Quic.Varint :=
  match Quic.Varint.ofNat? value with
  | .ok encoded => encoded
  | .error _ => ⟨0, by decide⟩

private def fairTransportParameters (scid : Quic.Bytes) :
    Quic.TransportParameters :=
  { initialSourceConnectionId := some scid
    maxIdleTimeout := some (fairVarint fairIdleMs)
    initialMaxData := some (fairVarint fairMaxData)
    initialMaxStreamDataBidiLocal := some (fairVarint fairMaxData)
    initialMaxStreamDataBidiRemote := some (fairVarint fairMaxData)
    initialMaxStreamDataUni := some (fairVarint fairMaxData)
    initialMaxStreamsBidi := some (fairVarint fairMaxStreams)
    initialMaxStreamsUni := some (fairVarint fairMaxStreams) }

private def fairClientConfig (clock : LeanIn.Runtime.Clock)
    (files : FairCredentials) (remoteAddr : Std.Net.SocketAddress) (index : Nat) :
    ClientConfig :=
  let scid := fairClientScidFor index
  let dcid := fairClientDcidFor index
  { engineConfig :=
      { role := .client
        localTransportParameters := fairTransportParameters scid
        initialDcid := dcid
        localInitialScid := scid
        originalDcid := dcid
        alpnProtocols := [fairAlpn] }
    crypto := QuicCrypto.primitives
    credentials := fairClientCreds files
    clock := clock
    remoteAddr := remoteAddr
    bindAddr := LeanIn.Runtime.loopback 0 }

private def fairServerConfig (clock : LeanIn.Runtime.Clock)
    (files : FairCredentials) : ServerConfig :=
  { engineConfig :=
      { role := .server
        localTransportParameters := fairTransportParameters fairServerScid
        initialDcid := fairBaseDcid
        localInitialScid := fairServerScid
        originalDcid := fairBaseDcid
        alpnProtocols := [fairAlpn] }
    crypto := QuicCrypto.primitives
    credentials := fairServerCreds files
    clock := clock
    bindAddr := LeanIn.Runtime.loopback 0 }

/-! ## Tracked live clock -/

private structure FairClockTracker where
  clock : LeanIn.Runtime.Clock
  pending : Std.Mutex Nat

private def fairPendingTimerCount (tracker : FairClockTracker) : IO Nat :=
  tracker.pending.atomically do pure (← get)

private def newFairTrackedClock : IO FairClockTracker := do
  let base ← IO.monoNanosNow
  let liveHooks ← LeanIn.Runtime.Hooks.new
  let live := LeanIn.Runtime.Clock.live liveHooks
  let pending ← Std.Mutex.new (0 : Nat)
  let bump : IO Unit := pending.atomically do modify (fun count => count + 1)
  let drop : IO Unit := pending.atomically do
    modify (fun count => if count == 0 then 0 else count - 1)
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

private def awaitFairLane {α : Type}
    (task : LeanIn.Task.Task (Except IO.Error α)) : IOAsync α :=
  awaitAsync task

private def spawnFairOnLaneTo {α : Type} (e : LeanIn.Runtime.Executor 256)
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
      throw (.userError s!"spawnFairOnLaneTo: worker {worker} refused the item")

private def captureFairOutcome {α : Type} (action : IOAsync α) :
    IOAsync (Except String α) := do
  try
    let value ← action
    pure (.ok value)
  catch error =>
    pure (.error (toString error))

private def fairBoundedIO {α : Type} (label : String)
    (clock : LeanIn.Runtime.Clock) (ms : Nat) (action : IOAsync α) : IOAsync α := do
  let hooks ← liftIO LeanIn.Runtime.Hooks.new
  let offset := Std.Time.Millisecond.Offset.ofNat ms
  let result? : Option (Except IO.Error α) ←
    LeanIn.Task.EAsync.ofAsync
      (LeanIn.Runtime.Time.withDeadline hooks clock offset action)
  match result? with
  | none => throw (.userError s!"{label}: timed out after {ms} ms")
  | some (.ok value) => pure value
  | some (.error error) => throw error

private def runFairOnWorker {α : Type} (e : LeanIn.Runtime.Executor 256)
    (worker : Nat) (label : String) (clock : LeanIn.Runtime.Clock) (ms : Nat)
    (action : IOAsync α) : IOAsync α := do
  let task ← spawnFairOnLaneTo e worker 2 (fairBoundedIO label clock ms action)
  awaitFairLane task

private structure FairLatch where
  state : Std.Mutex Bool
  cv : Std.Condvar

private def FairLatch.new : IO FairLatch := do
  pure { state := ← Std.Mutex.new false, cv := ← Std.Condvar.new }

private def FairLatch.signal (latch : FairLatch) : IO Unit := do
  latch.state.atomically do
    set true
    latch.cv.notifyAll

private def FairLatch.wait (latch : FairLatch) : IO Unit :=
  latch.state.atomicallyOnce latch.cv (pred := do return (← get)) (k := pure ())

private def spawnFairPinnedRoot (e : LeanIn.Runtime.Executor 256) (worker : Nat)
    (action : IOAsync Unit) (onDone : Except IO.Error Unit → IO Unit) : IO Unit := do
  let cancel ← LeanIn.Task.Cancel.new
  let item := LeanIn.Task.Item.ofIndexed (some cancel)
    (LeanIn.Runtime.fired cancel e action (fun value _ctx => onDone value))
  match ← LeanIn.Sched.Executor.tryPushPinnedRaw e worker
      (LeanIn.Task.Item.sendable item).val with
  | .accepted => pure ()
  | .refused =>
      throw (IO.userError s!"FAIR1: worker {worker} refused the root item")

/-! ## Per-connection state and progress log -/

private structure FairPendingPiece where
  seq : Nat
  bytes : ByteArray
  fin : Bool
  offset : Nat := 0
  deriving Inhabited

private structure FairHookState where
  connIndex : Nat
  expectedLane : Option OwnerLane := none
  inboundSid : Option Quic.StreamId := none
  outboundSid : Option Quic.StreamId := none
  expectedSeq : Nat := 0
  recvBuffer : ByteArray := ByteArray.empty
  peerFin : Bool := false
  finForwarded : Bool := false
  pending : Option FairPendingPiece := none
  forwardedPieces : Nat := 0
  forwardedBytes : Nat := 0
  progressSequence : List Nat := []
  laneChecks : Nat := 0
  turns : Nat := 0
  resultWritten : Bool := false

private structure FairConnResult where
  connIndex : Nat
  forwardedPieces : Nat
  forwardedBytes : Nat
  inboundFinForwarded : Bool
  turns : Nat
  progressSequence : List Nat
  laneChecks : Nat
  deriving Repr

private def fairSnapshotResult (state : FairHookState) : FairConnResult :=
  { connIndex := state.connIndex
    forwardedPieces := state.forwardedPieces
    forwardedBytes := state.forwardedBytes
    inboundFinForwarded := state.finForwarded
    turns := state.turns
    progressSequence := state.progressSequence
    laneChecks := state.laneChecks }

private structure FairProgressTurn where
  connIndex : Nat
  piecesForwarded : Nat
  forwarded : List Nat
  queued : List Bool
  deriving Repr

private structure FairProgressState where
  emitted : List Nat
  forwarded : List Nat
  turns : List FairProgressTurn

private def fairListSetAt (values : List Nat) (index value : Nat) : List Nat :=
  let rec go (position : Nat) (rest : List Nat) : List Nat :=
    match rest with
    | [] => []
    | head :: tail =>
        if position == index then value :: tail else head :: go (position + 1) tail
  go 0 values

private def fairListGetAt (values : List Nat) (index : Nat) : Nat :=
  values.getD index 0

private def fairListSetAtBool (values : List Bool) (index : Nat) (value : Bool) :
    List Bool :=
  let rec go (position : Nat) (rest : List Bool) : List Bool :=
    match rest with
    | [] => []
    | head :: tail =>
        if position == index then value :: tail else head :: go (position + 1) tail
  go 0 values

private def fairListQueued : List Nat → List Nat → List Bool
  | [], _ => []
  | _, [] => []
  | emitted :: emittedRest, forwarded :: forwardedRest =>
      decide (emitted > forwarded) :: fairListQueued emittedRest forwardedRest

private def fairAllTrue (values : List Bool) : Bool :=
  values.foldl (fun acc value => acc && value) true

private structure FairHookEnv where
  connIndex : Nat
  piecesPerConnection : Nat
  pieceBytes : Nat
  chunkBytes : Nat
  turnConfig : TurnConfig
  armed : Std.Mutex Bool
  arrived : Std.Mutex (List Bool)
  progress : Std.Mutex FairProgressState
  results : Std.Mutex (List (Nat × FairConnResult))

private def fairRecordProgressTurn (progress : Std.Mutex FairProgressState)
    (connIndex piecesForwarded : Nat) : IO Unit :=
  progress.atomically do
    let st ← get
    let forwarded := fairListSetAt st.forwarded connIndex
      (fairListGetAt st.forwarded connIndex + piecesForwarded)
    let queued := fairListQueued st.emitted forwarded
    set { st with
      forwarded := forwarded
      turns :=
        { connIndex := connIndex
          piecesForwarded := piecesForwarded
          forwarded := forwarded
          queued := queued } :: st.turns }

private def fairOtherConnectionQueued (turn : FairProgressTurn) (connIndex : Nat) : Bool :=
  let rec go (position : Nat) (remaining : List Bool) : Bool :=
    match remaining with
    | [] => false
    | head :: tail =>
        if position == connIndex then go (position + 1) tail
        else if head then true
        else go (position + 1) tail
  go 0 turn.queued

private def fairHookTurn (env : FairHookEnv) (stateRef : IO.Ref FairHookState)
    (ctx : TurnContext) (batch : TurnBatch) : IO (Except DriverError Unit) := do
  let armedNow ← env.armed.atomically do pure (← get)
  if !armedNow then
    let st ← stateRef.get
    if st.finForwarded || st.inboundSid.isNone then
      pure (.ok ())
    else
      match st.inboundSid with
      | none => pure (.ok ())
      | some inboundSid =>
          let mut recvBuffer := st.recvBuffer
          let mut peerFin := st.peerFin
          let mut ops := 0
          let mut taken := 0
          let mut progressed := false
          let mut stop := false
          let mut err? : Option DriverError := none
          while !stop && err?.isNone do
            if peerFin
                && recvBuffer.size >= env.piecesPerConnection * env.pieceBytes then
              stop := true
            else if taken >= env.turnConfig.maxDataBytesPerTurn
                || ops + 1 > env.turnConfig.maxOpsPerTurn then
              stop := true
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
                  if bytes.size > 0 || fin then progressed := true
                  if bytes.size == 0 && !fin then stop := true
              | .fin =>
                  peerFin := true
                  progressed := true
              | .empty => stop := true
              | .reset code =>
                  err? := some (.streamReset code)
                  stop := true
              | .stopped code =>
                  err? := some (.streamStopped code)
                  stop := true
              | .closed cause =>
                  err? := some cause
                  stop := true
          match err? with
          | some error => pure (.error error)
          | none =>
              let complete := peerFin
                && recvBuffer.size >= env.piecesPerConnection * env.pieceBytes
              stateRef.set { st with recvBuffer := recvBuffer, peerFin := peerFin }
              if complete then
                env.arrived.atomically do
                  modify (fun flags => fairListSetAtBool flags env.connIndex true)
              else if progressed then
                TurnContext.requestTurn ctx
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
              s!"FAIR1 conn {env.connIndex}: live hook ran off its owner lane"))
          else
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
            let mut peerFin := st.peerFin
            let mut finForwarded := st.finForwarded
            let mut pending : Option FairPendingPiece := st.pending
            let mut progressSequence := st.progressSequence
            let mut fwdPieces := 0
            let mut fwdBytes := 0
            let mut nextTurn := false
            let mut stopTurn := false
            let mut err? : Option DriverError := none
            while !stopTurn && err?.isNone do
              match pending with
              | some piece =>
                  if ops + 1 > env.turnConfig.maxOpsPerTurn then
                    nextTurn := true
                    stopTurn := true
                  else if piece.offset > piece.bytes.size then
                    err? := some (.invalidConfiguration
                      s!"FAIR1 conn {env.connIndex}: pending offset {piece.offset} exceeds piece size {piece.bytes.size}")
                    stopTurn := true
                  else if piece.bytes.size == 0 then
                    let result ← TurnContext.writeOwned ctx outboundSid #[] piece.fin
                    ops := ops + 1
                    match result with
                    | .ok accepted =>
                        if accepted.accepted != 0 || accepted.finApplied != piece.fin then
                          err? := some (.invalidConfiguration
                            s!"FAIR1 conn {env.connIndex}: bare FIN writeOwned observed accepted={accepted.accepted} fin={accepted.finApplied}")
                        else
                          pending := none
                          if piece.fin then finForwarded := true
                        stopTurn := true
                    | .deferred _ =>
                        nextTurn := true
                        stopTurn := true
                    | .refused error =>
                        err? := some error
                        stopTurn := true
                  else
                    let remaining := piece.bytes.size - piece.offset
                    let budget := fairSatSub env.turnConfig.maxWriteBytesPerTurn written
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
                            s!"FAIR1 conn {env.connIndex} piece {piece.seq}: writeOwned accepted {accepted.accepted} of {attemptLen} bytes fin={accepted.finApplied} expected_fin={finFlag} budget={budget}")
                          stopTurn := true
                        else
                          written := written + accepted.accepted
                          fwdBytes := fwdBytes + accepted.accepted
                          if chunkEnd == piece.bytes.size then
                            pending := none
                            fwdPieces := fwdPieces + 1
                            progressSequence := progressSequence ++ [piece.seq]
                            if piece.fin then finForwarded := true
                          else
                            pending := some { piece with offset := chunkEnd }
                            nextTurn := true
                    | .deferred _ =>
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
                      s!"FAIR1 conn {env.connIndex}: FIN with {recvBuffer.size} buffered bytes and {expectedSeq} of {env.piecesPerConnection} pieces formed")
                    stopTurn := true
                  else if recvBuffer.size >= env.pieceBytes then
                    if expectedSeq >= env.piecesPerConnection then
                      err? := some (.invalidConfiguration
                        s!"FAIR1 conn {env.connIndex}: trailing bytes after {env.piecesPerConnection} pieces")
                      stopTurn := true
                    else
                      let pieceData := recvBuffer.extract 0 env.pieceBytes
                      recvBuffer := recvBuffer.extract env.pieceBytes recvBuffer.size
                      let expected :=
                        fairPieceByteArray env.connIndex expectedSeq env.pieceBytes
                      if pieceData != expected then
                        err? := some (.invalidConfiguration
                          s!"FAIR1 conn {env.connIndex} piece {expectedSeq}: payload byte mismatch")
                        stopTurn := true
                      else
                        let seq := expectedSeq
                        expectedSeq := expectedSeq + 1
                        let finFlag :=
                          peerFin && expectedSeq == env.piecesPerConnection
                        pending := some
                          { seq := seq, bytes := pieceData, fin := finFlag, offset := 0 }
                        nextTurn := true
                        stopTurn := true
                  else if peerFin && expectedSeq == env.piecesPerConnection
                      && recvBuffer.isEmpty then
                    pending := some
                      { seq := expectedSeq, bytes := ByteArray.empty,
                        fin := true, offset := 0 }
                    nextTurn := true
                    stopTurn := true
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
                  s!"FAIR1 conn {env.connIndex}: turn exceeded TurnConfig caps events={eventsCount} packets={packetCount} readable={readableCount} taken_bytes={taken} written_bytes={written} ops={ops}"))
              else
                let updated : FairHookState := { st with
                  expectedSeq := expectedSeq
                  recvBuffer := recvBuffer
                  peerFin := peerFin
                  finForwarded := finForwarded
                  pending := pending
                  forwardedPieces := st.forwardedPieces + fwdPieces
                  forwardedBytes := st.forwardedBytes + fwdBytes
                  progressSequence := progressSequence
                  turns := st.turns + 1
                  laneChecks := st.laneChecks + 1 }
                let mut finalState := updated
                if finForwarded && !st.resultWritten then
                  let result := fairSnapshotResult { updated with resultWritten := true }
                  env.results.atomically do
                    modify (fun entries => (env.connIndex, result) :: entries)
                  finalState := { updated with resultWritten := true }
                stateRef.set finalState
                fairRecordProgressTurn env.progress env.connIndex fwdPieces
                if (nextTurn || (pending.isSome && !finForwarded)) && !finForwarded then
                  TurnContext.requestTurn ctx
                pure (.ok ())
      | _, _, _ => pure (.ok ())

private def makeFairHook (env : FairHookEnv) (stateRef : IO.Ref FairHookState) : LiveTurnHook :=
  fun ctx batch => fairHookTurn env stateRef ctx batch

/-! ## Server workload and validation -/

private structure FairServerStreams where
  connIndex : Nat
  conn : ConnectionHandle
  inbound : StreamHandle
  outbound : StreamHandle

private structure FairServerConnResult where
  connIndex : Nat
  forwardedPieces : Nat
  forwardedBytes : Nat
  finObserved : Bool
  deriving Repr

private def fairValidateOutbound (clock : LeanIn.Runtime.Clock)
    (connIndex : Nat) (stream : StreamHandle) : IOAsync FairServerConnResult := do
  let mut acc : Quic.Bytes := []
  let mut verified := 0
  let mut bytesTotal := 0
  let mut finSeen := false
  let mut reads := 0
  let maxReads := fairPiecesPerConnection * 8 + 32
  let seedHooks ← liftIO LeanIn.Runtime.Hooks.new
  let seedStop ← liftIO do
    let cell ← LeanIn.Task.Join.new
    let token ← LeanIn.Task.Cancel.new
    pure (LeanIn.Task.Task.mk cell token)
  let seedDeadline := some (Std.Time.Millisecond.Offset.ofNat fairReadTimeoutMs)
  let seedResult ← mustDriver s!"FAIR1 validate conn {connIndex} seed read"
    (StreamHandle.readBytes? stream 1 seedHooks clock seedStop seedDeadline)
  match seedResult with
  | .data bytes fin =>
      if bytes.toList != fairStreamSeed || fin then
        throw (.userError
          s!"FAIR1 validate conn {connIndex}: unexpected outbound seed {reprStr bytes.toList} fin={fin}")
  | .reset code =>
      throw (.userError s!"FAIR1 validate conn {connIndex}: reset during seed read code {code}")
  | .stopped code =>
      throw (.userError s!"FAIR1 validate conn {connIndex}: stopped during seed read code {code}")
  while !finSeen && reads < maxReads do
    reads := reads + 1
    let hooks ← liftIO LeanIn.Runtime.Hooks.new
    let stop ← liftIO do
      let cell ← LeanIn.Task.Join.new
      let token ← LeanIn.Task.Cancel.new
      pure (LeanIn.Task.Task.mk cell token)
    let deadline := some (Std.Time.Millisecond.Offset.ofNat fairReadTimeoutMs)
    let result ← mustDriver s!"FAIR1 validate conn {connIndex} read {reads}"
      (StreamHandle.readBytes? stream fairPieceBytes hooks clock stop deadline)
    match result with
    | .data bytes fin =>
        acc := acc ++ bytes.toList
        let mut processing := true
        while processing do
          if acc.length >= fairPieceBytes then
            let piece := acc.take fairPieceBytes
            let expected :=
              (fairPieceByteArray connIndex verified fairPieceBytes).toList
            if piece != expected then
              throw (.userError
                s!"FAIR1 validate conn {connIndex}: forwarded payload mismatch at piece {verified}")
            else
              verified := verified + 1
              bytesTotal := bytesTotal + fairPieceBytes
              acc := acc.drop fairPieceBytes
          else
            processing := false
        if fin then
          if verified != fairPiecesPerConnection || !acc.isEmpty then
            throw (.userError
              s!"FAIR1 validate conn {connIndex}: FIN after {verified} pieces with {acc.length} trailing bytes (expected {fairPiecesPerConnection} pieces)")
          else
            finSeen := true
    | .reset code =>
        throw (.userError s!"FAIR1 validate conn {connIndex}: unexpected reset code {code}")
    | .stopped code =>
        throw (.userError s!"FAIR1 validate conn {connIndex}: unexpected stopped code {code}")
  if !finSeen then
    throw (.userError
      s!"FAIR1 validate conn {connIndex}: FIN not observed within {maxReads} bounded reads (verified {verified} pieces)")
  pure { connIndex := connIndex, forwardedPieces := verified,
         forwardedBytes := bytesTotal, finObserved := finSeen }

/-! ## Orchestration and fairness analysis -/

private structure FairClientRef where
  connIndex : Nat
  handle : ConnectionHandle
  hookState : IO.Ref FairHookState

private structure FairClientCapture where
  connIndex : Nat
  observation : ConnectionObservation
  turnObservation : TurnObservation

private def fairAwaitServerEstablished (clock : LeanIn.Runtime.Clock)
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

private structure FairAnalysis where
  perConnectionMaxRun : List (Nat × Nat)
  perConnectionTurns : List (Nat × Nat)
  maxRun : Nat
  fairnessRelevantTurns : Nat
  turnSequence : List Nat

private def fairAnalyzeTurns (connections : Nat) (turns : List FairProgressTurn) :
    FairAnalysis := Id.run do
  let mut perRun : List (Nat × Nat) := []
  let mut perTurns : List (Nat × Nat) := []
  let mut overall := (0 : Nat)
  let mut relevant := (0 : Nat)
  for connIndex in List.range connections do
    let mut run := (0 : Nat)
    let mut best := (0 : Nat)
    let mut count := (0 : Nat)
    for turn in turns do
      if turn.connIndex == connIndex then
        count := count + 1
        if fairOtherConnectionQueued turn connIndex then
          run := run + 1
          relevant := relevant + 1
          if run > best then best := run
        else
          run := 0
      else
        run := 0
    perRun := perRun ++ [(connIndex, best)]
    perTurns := perTurns ++ [(connIndex, count)]
    overall := Nat.max overall best
  pure { perConnectionMaxRun := perRun
         perConnectionTurns := perTurns
         maxRun := overall
         fairnessRelevantTurns := relevant
         turnSequence := turns.map (fun turn => turn.connIndex) }

private def fairnessProgram (e : LeanIn.Runtime.Executor 256)
    (files : FairCredentials) : IOAsync Unit := do
  let connections := fairConnections
  let piecesPerConnection := fairPiecesPerConnection
  let pieceBytes := fairPieceBytes
  let chunkBytes := fairChunkBytes
  let turnConfig := fairTurnConfig
  let tracker ← liftIO newFairTrackedClock
  let clock := tracker.clock
  let armed ← liftIO (Std.Mutex.new false)
  let arrived ← liftIO (Std.Mutex.new (List.replicate connections false : List Bool))
  let resultsTable ← liftIO (Std.Mutex.new ([] : List (Nat × FairConnResult)))
  let progressState ← liftIO (Std.Mutex.new
    ({ emitted := List.replicate connections 0,
       forwarded := List.replicate connections 0,
       turns := [] } : FairProgressState))
  liftIO <| printEventRecord 0 "FAIR1_config" 0 0
    [ ("connections", toString connections)
    , ("owners_lane_worker", "0")
    , ("server_lane_worker", "1")
    , ("orchestrator_lane_worker", "2")
    , ("executor_workers", "3")
    , ("pieces_per_connection", toString piecesPerConnection)
    , ("piece_bytes", toString pieceBytes)
    , ("chunk_bytes", toString chunkBytes)
    , ("turn_max_events", toString turnConfig.maxEventsPerTurn)
    , ("turn_max_packets", toString turnConfig.maxPacketsPerTurn)
    , ("turn_max_actions", toString turnConfig.maxActionsPerTurn)
    , ("turn_max_data_bytes", toString turnConfig.maxDataBytesPerTurn)
    , ("turn_max_write_bytes", toString turnConfig.maxWriteBytesPerTurn)
    , ("turn_max_ops", toString turnConfig.maxOpsPerTurn)
    , ("turn_max_readable_streams", toString turnConfig.maxReadableStreamsPerTurn)
    ]
  let serverConfig := fairServerConfig clock files
  let server ← runFairOnWorker e 1 "FAIR1 server start" clock fairStartTimeoutMs
    (mustDriver "FAIR1 server start" (Server.start serverConfig))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let mut clientRefs : Array FairClientRef := #[]
  let mut serverStreams : Array FairServerStreams := #[]
  let mut clientLanes : List OwnerLane := []
  let mut serverLanes : List OwnerLane := []
  let mut duplicateServerConnections := (0 : Nat)
  for index in List.range connections do
    let hookState ← liftIO (IO.mkRef ({ connIndex := index } : FairHookState))
    let env : FairHookEnv :=
      { connIndex := index
        piecesPerConnection := piecesPerConnection
        pieceBytes := pieceBytes
        chunkBytes := chunkBytes
        turnConfig := turnConfig
        armed := armed
        arrived := arrived
        progress := progressState
        results := resultsTable }
    let hook := makeFairHook env hookState
    let options : SessionOptions := { liveHook := some hook, turnConfig := turnConfig }
    let clientConfig := fairClientConfig clock files serverAddr index
    let client ← runFairOnWorker e 0 s!"FAIR1 client {index} start" clock fairStartTimeoutMs
      (mustDriver s!"FAIR1 client {index} start"
        (Client.startWithOptions clientConfig options))
    let clientWait ← runFairOnWorker e 0 s!"FAIR1 client {index} waitEstablished" clock fairStartTimeoutMs
      (captureDriver (ConnectionHandle.waitEstablished client))
    match clientWait with
    | .ok () => pure ()
    | .error error =>
        let cObs ← liftIO (ConnectionHandle.observation client)
        throw (.userError
          s!"FAIR1 client {index} waitEstablished: {reprStr error}; client={reprStr cObs}")
    let mut serverConn? : Option ConnectionHandle := none
    let mut acceptAttempts := (0 : Nat)
    while serverConn?.isNone && acceptAttempts < 8 do
      acceptAttempts := acceptAttempts + 1
      let candidate ← runFairOnWorker e 1 s!"FAIR1 server accept {index}" clock
        fairStartTimeoutMs
        (mustDriver s!"FAIR1 server accept {index}"
          (ServerHandle.acceptConnection server))
      let established ← fairAwaitServerEstablished clock candidate
      if established then
        serverConn? := some candidate
      else
          let discardOutcome ← captureFairOutcome
            (runFairOnWorker e 1 s!"FAIR1 discard duplicate server conn {index}" clock
              fairStartTimeoutMs
              (mustDriver s!"FAIR1 discard duplicate server conn {index}"
                (ConnectionHandle.shutdown candidate)))
          match discardOutcome with
          | .ok () => duplicateServerConnections := duplicateServerConnections + 1
          | .error message =>
              throw (.userError
                s!"FAIR1 discard duplicate server conn {index}: {message}")
    let serverConn ←
      match serverConn? with
      | some candidate => pure candidate
      | none =>
          throw (.userError s!"FAIR1 server conn {index}: no established server connection accepted within {acceptAttempts} attempts")
    let clientLane ← liftIO (ConnectionHandle.ownerLane client)
    let serverLane ← liftIO (ConnectionHandle.ownerLane serverConn)
    clientLanes := clientLanes ++ [clientLane]
    serverLanes := serverLanes ++ [serverLane]
    let openTask ← spawnFairOnLaneTo e 0 2
      (fairBoundedIO s!"FAIR1 client {index} open streams" clock fairStartTimeoutMs do
        let inbound ← mustDriver s!"FAIR1 client {index} open inbound"
          (ConnectionHandle.openStream client .bidi)
        let outbound ← mustDriver s!"FAIR1 client {index} open outbound"
          (ConnectionHandle.openStream client .bidi)
        let _ ← mustDriver s!"FAIR1 client {index} seed inbound"
          (StreamHandle.write inbound fairStreamSeed)
        let _ ← mustDriver s!"FAIR1 client {index} flush inbound seed"
          (StreamHandle.flush inbound)
        let _ ← mustDriver s!"FAIR1 client {index} seed outbound"
          (StreamHandle.write outbound fairStreamSeed)
        let _ ← mustDriver s!"FAIR1 client {index} flush outbound seed"
          (StreamHandle.flush outbound)
        let inboundSid := StreamHandle.streamId inbound
        let outboundSid := StreamHandle.streamId outbound
        let lane ← liftIO (ConnectionHandle.ownerLane client)
        liftIO (hookState.modify fun st => { st with
          expectedLane := some lane
          inboundSid := some inboundSid
          outboundSid := some outboundSid })
        pure (inboundSid, outboundSid))
    let (inboundSid, outboundSid) ← awaitFairLane openTask
    let streamA ← runFairOnWorker e 1 s!"FAIR1 server {index} accept stream A"
      clock fairStartTimeoutMs
      (mustDriver s!"FAIR1 server {index} accept stream A"
        (ConnectionHandle.acceptStream serverConn))
    let streamB ← runFairOnWorker e 1 s!"FAIR1 server {index} accept stream B"
      clock fairStartTimeoutMs
      (mustDriver s!"FAIR1 server {index} accept stream B"
        (ConnectionHandle.acceptStream serverConn))
    let sidA := StreamHandle.streamId streamA
    let sidB := StreamHandle.streamId streamB
    let (inboundStream, outboundStream, serverInboundSid, serverOutboundSid) :=
      if sidA.value < sidB.value then
        (streamA, streamB, sidA, sidB)
      else
        (streamB, streamA, sidB, sidA)
    liftIO do
      ensureEq s!"FAIR1 conn {index}: server accepts the client inbound stream id"
        inboundSid serverInboundSid
      ensureEq s!"FAIR1 conn {index}: server accepts the client outbound stream id"
        outboundSid serverOutboundSid
    clientRefs := clientRefs.push { connIndex := index, handle := client, hookState := hookState }
    serverStreams := serverStreams.push
      { connIndex := index, conn := serverConn,
        inbound := inboundStream, outbound := outboundStream }
  let orchestratorLane? ← mustDriver "FAIR1 orchestrator lane" OwnerLane.ofCurrent?
  let some orchestratorLane := orchestratorLane?
    | throw (.userError "FAIR1: orchestrator has no owner lane")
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
    ensure "FAIR1: both client connections share one owner lane" clientsSame
    ensure "FAIR1: server connections share one owner lane" serversSame
    ensure "FAIR1: client owner lane and server lane are distinct" clientServerDistinct
    ensure "FAIR1: orchestrator lane is distinct from client and server lanes"
      orchestratorDistinct
    printEventRecord 0 "FAIR1_lane" 0 0
      [ ("connections", toString connections)
      , ("clients_same_owner_lane", fairBoolText clientsSame)
      , ("server_connections_same_lane", fairBoolText serversSame)
      , ("client_server_lanes_distinct", fairBoolText clientServerDistinct)
      , ("orchestrator_distinct", fairBoolText orchestratorDistinct)
      ]
  -- Server stages every piece on both inbound streams, then flushes both and finishes them.
  let _ ← runFairOnWorker e 1 "FAIR1 server emit" clock fairStartTimeoutMs do
    for connIndex in List.range connections do
      match serverStreams[connIndex]? with
      | none =>
          throw (.userError s!"FAIR1 server: missing streams for connection {connIndex}")
      | some stream =>
          for pieceIndex in List.range piecesPerConnection do
            let payload := fairPieceByteArray connIndex pieceIndex pieceBytes
            let accepted ← mustDriver
              s!"FAIR1 emit conn {connIndex} piece {pieceIndex} writeOwned"
              (StreamHandle.writeOwned stream.inbound #[payload])
            liftIO <| ensureEq
              s!"FAIR1 emit conn {connIndex} piece {pieceIndex}: writeOwned accepted the whole piece"
              pieceBytes accepted
    liftIO (progressState.atomically do
      set { (← get) with emitted := List.replicate connections piecesPerConnection })
    for connIndex in List.range connections do
      match serverStreams[connIndex]? with
      | none =>
          throw (.userError s!"FAIR1 server: missing streams for connection {connIndex}")
      | some stream =>
          mustDriver s!"FAIR1 emit conn {connIndex} flush"
            (StreamHandle.flush stream.inbound)
    for connIndex in List.range connections do
      match serverStreams[connIndex]? with
      | none =>
          throw (.userError s!"FAIR1 server: missing streams for connection {connIndex}")
      | some stream =>
          mustDriver s!"FAIR1 emit conn {connIndex} finish"
            (StreamHandle.finish stream.inbound)
  -- Wait until both clients hold every queued piece and FIN in hook-local staging buffers.
  let mut ready := false
  let mut poll := 0
  while !ready && poll < 5000 do
    poll := poll + 1
    let flags ← liftIO (arrived.atomically do pure (← get))
    if fairAllTrue flags then
      ready := true
    else if poll < 5000 then
      let sleepAction : IOAsync Unit :=
        LeanIn.Task.EAsync.ofAsync
          (LeanIn.Runtime.Time.sleep clock (Std.Time.Millisecond.Offset.ofNat 1))
      let _ ← sleepAction
      pure ()
  liftIO <| ensure
    "FAIR1: both client connections did not reach the staged pending-work gate"
    ready
  -- Open the scheduling gate and request a turn for both connections together.
  liftIO (armed.atomically do set true)
  let requestTask ← spawnFairOnLaneTo e 0 2
    (fairBoundedIO "FAIR1 request turns" clock fairStartTimeoutMs do
      for ref in clientRefs do
        mustDriver s!"FAIR1 request turn client {ref.connIndex}"
          (ConnectionHandle.requestTurn ref.handle))
  awaitFairLane requestTask
  -- Validate every forwarded stream on the server lane while the client lane runs the hooks.
  let serverResults ← runFairOnWorker e 1 "FAIR1 server validate" clock fairServiceTimeoutMs do
    let mut results : List FairServerConnResult := []
    for connIndex in List.range connections do
      match serverStreams[connIndex]? with
      | none =>
          throw (.userError s!"FAIR1 server: missing streams for connection {connIndex}")
      | some stream =>
          let result ← fairValidateOutbound clock connIndex stream.outbound
          results := results ++ [result]
    pure results
  let captures ← do
    let mut collected : List FairClientCapture := []
    for ref in clientRefs do
      let observation ← liftIO (ConnectionHandle.observation ref.handle)
      let turnObservation ← liftIO (ConnectionHandle.turnObservation ref.handle)
      collected := collected ++
        [{ connIndex := ref.connIndex
           observation := observation
           turnObservation := turnObservation }]
    pure collected
  -- Teardown: shut down every client, server connection, and the server endpoint.
  let mut teardownErrors : List String := []
  for ref in clientRefs do
    match ← captureFairOutcome
        (runFairOnWorker e 0 s!"FAIR1 shutdown client {ref.connIndex}" clock
          fairShutdownTimeoutMs
          (mustDriver s!"FAIR1 shutdown client {ref.connIndex}"
            (ConnectionHandle.shutdown ref.handle))) with
    | .ok () => pure ()
    | .error message => teardownErrors := teardownErrors ++ [message]
  for stream in serverStreams do
    match ← captureFairOutcome
        (runFairOnWorker e 1 s!"FAIR1 shutdown server conn {stream.connIndex}" clock
          fairShutdownTimeoutMs
          (mustDriver s!"FAIR1 shutdown server conn {stream.connIndex}"
            (ConnectionHandle.shutdown stream.conn))) with
    | .ok () => pure ()
    | .error message => teardownErrors := teardownErrors ++ [message]
  match ← captureFairOutcome
      (runFairOnWorker e 1 "FAIR1 server close" clock fairShutdownTimeoutMs
        (mustDriver "FAIR1 server close" (ServerHandle.close server))) with
  | .ok () => pure ()
  | .error message => teardownErrors := teardownErrors ++ [message]
  let pendingTimers ← liftIO (fairPendingTimerCount tracker)
  if pendingTimers != 0 then
    teardownErrors := teardownErrors ++
      [s!"FAIR1: {pendingTimers} driver timers remained pending after teardown"]
  let storedResults ← liftIO (resultsTable.atomically do pure (← get))
  let turns ← liftIO (progressState.atomically do pure (← get).turns.reverse)
  match teardownErrors with
  | [] => pure ()
  | _ => throw (.userError (String.intercalate "; " teardownErrors))
  let mut validationErrors : List String := []
  for index in List.range connections do
    match storedResults.find? (fun entry => entry.1 == index),
        captures.find? (fun capture => capture.connIndex == index) with
    | none, _ =>
        validationErrors := validationErrors ++
          [s!"connection {index}: missing client result snapshot"]
    | _, none =>
        validationErrors := validationErrors ++
          [s!"connection {index}: missing client capture"]
    | some (_, result), some capture =>
        let turnCapsOk :=
          result.turns > 0 && result.laneChecks > 0
        if !turnCapsOk then
          validationErrors := validationErrors ++
            [s!"connection {index}: no owned live-hook turns observed"]
        if result.forwardedPieces != piecesPerConnection
            || result.forwardedBytes != piecesPerConnection * pieceBytes
            || !result.inboundFinForwarded then
          validationErrors := validationErrors ++
            [s!"connection {index}: client forwarded {result.forwardedPieces} pieces / {result.forwardedBytes} bytes fin={result.inboundFinForwarded}"]
        if result.progressSequence != List.range piecesPerConnection then
          validationErrors := validationErrors ++
            [s!"connection {index}: progress sequence {reprStr result.progressSequence} is not FIFO 0..{piecesPerConnection - 1}"]
        let serverItem? := serverResults.find? (fun item => item.connIndex == index)
        match serverItem? with
        | none =>
            validationErrors := validationErrors ++
              [s!"connection {index}: missing server validation result"]
        | some serverItem =>
            if serverItem.forwardedPieces != piecesPerConnection
                || serverItem.forwardedBytes != piecesPerConnection * pieceBytes
                || !serverItem.finObserved then
              validationErrors := validationErrors ++
                [s!"connection {index}: server validated {serverItem.forwardedPieces} pieces / {serverItem.forwardedBytes} bytes fin={serverItem.finObserved}"]
        let obs := capture.observation
        let turnObs := capture.turnObservation
        if obs.status != Quic.Connection.Engine.Status.established then
          validationErrors := validationErrors ++
            [s!"connection {index}: not established at workload end"]
        if obs.closeInfo.isSome then
          validationErrors := validationErrors ++
            [s!"connection {index}: unexpected close info"]
        if turnObs.hookFailures != 0 || turnObs.lastHookError.isSome then
          validationErrors := validationErrors ++
            [s!"connection {index}: hook failure observed"]
  if validationErrors.isEmpty then pure ()
  else throw (.userError (String.intercalate "; " validationErrors))
  let analysis := fairAnalyzeTurns connections turns
  let perConnRunText :=
    String.intercalate ","
      (analysis.perConnectionMaxRun.map fun item => s!"{item.1}:{item.2}")
  let perConnTurnsText :=
    String.intercalate ","
      (analysis.perConnectionTurns.map fun item => s!"{item.1}:{item.2}")
  let turnSequenceText :=
    String.intercalate "," (analysis.turnSequence.map toString)
  liftIO <| printEventRecord 0 "FAIR1_fairness" 0 0
    [ ("turn_count", toString turns.length)
    , ("turn_sequence", turnSequenceText)
    , ("per_connection_turns", perConnTurnsText)
    , ("per_connection_max_same_connection_run_while_other_queued", perConnRunText)
    , ("max_same_connection_run_turns_while_other_queued", toString analysis.maxRun)
    , ("fairness_relevant_turns", toString analysis.fairnessRelevantTurns)
    , ("pending_driver_timers_after_teardown", toString pendingTimers)
    ]
  liftIO <| ensure
    s!"FAIR1 observed no live-hook turns with both connections queued"
    (analysis.fairnessRelevantTurns > 0)
  liftIO <| ensure
    s!"FAIR1 fairness assertion failed: max consecutive same-connection live-hook turns while the other connection had queued unforwarded work = {analysis.maxRun} (expected <= 1); per_connection_max_run={perConnRunText}; per_connection_turns={perConnTurnsText}; turn_sequence={turnSequenceText}"
    (analysis.maxRun <= 1)
  liftIO <| printEventRecord 0 "FAIR1_result" 0 0
    [ ("forwarded_pieces_per_connection", toString piecesPerConnection)
    , ("forwarded_bytes_per_connection", toString (piecesPerConnection * pieceBytes))
    , ("payload_exact", "true")
    , ("fifo_progress_sequence", "true")
    , ("fin_forwarded", "true")
    , ("max_same_connection_run_turns_while_other_queued", toString analysis.maxRun)
    , ("pending_driver_timers_after_teardown", toString pendingTimers)
    , ("fairness_ok", "true")
    ]

/-- Run the FAIR1 fairness behavior contract. -/
def fairnessContractScenario : IO Unit := do
  let files ← readFairCredentials
  let e : LeanIn.Runtime.Executor 256 ←
    LeanIn.Sched.Executor.new LeanIn.Task.Item 256 3
  let carriers ← LeanIn.Runtime.startCarriers e 3
  let latch ← FairLatch.new
  let resultRef ← IO.mkRef (none : Option (Except IO.Error Unit))
  let program : IOAsync Unit := fairnessProgram e files
  let spawnOutcome : Except IO.Error Unit ←
    try
      spawnFairPinnedRoot e 2 program (fun result => do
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
      throw (IO.userError s!"FAIR1: failed to launch the orchestrator: {error}")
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
          throw (IO.userError s!"FAIR1: runtime teardown failed: {error}")
      | none =>
          match ← resultRef.get with
          | some (.ok ()) => pure ()
          | some (.error error) => throw error
          | none => throw (IO.userError "FAIR1: orchestrator produced no result")

end Bench
