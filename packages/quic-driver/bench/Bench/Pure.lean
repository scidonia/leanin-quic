import Bench.Stats

/-!
# Pure benchmark legs

Leg 2 pure: `List UInt8` <-> `ByteArray` conversions and the `StreamLocal` append/clear buffer
copy pattern over bounded payload sizes, with a crafted accounting validation.

Leg 4 pure: deterministic `TurnState.step` timing over synthetic events for no hook, an accepting
hook, a capacity-deferring hook, and a two-turn deferral/retry cycle, with bounded high-water
assertions and an idle-turn check.
-/

namespace Bench

open QuicDriver

private def leg2ConversionFields (size : Nat) (samples : List Nat) : List (String × String) :=
  let st := statsOf samples
  let bytesTotal := st.count * size
  let nsPerByteMilli :=
    if bytesTotal == 0 then 0 else (st.totalNs * 1000) / bytesTotal
  let mibPerSec :=
    if st.totalNs == 0 then 0
    else (bytesTotal * 1000000000) / (st.totalNs * 1048576)
  [ ("size", toString size)
  , ("ns_per_byte_milli", toString nsPerByteMilli)
  , ("mib_per_s", toString mibPerSec) ]

private def validateAccountingExample : IO Unit := do
  let firstWrite := 64
  let secondWrite := 64
  let initialBuffer := 0
  let bufferAfterFirst := initialBuffer + firstWrite
  let conversions :=
    writeConversionBytes firstWrite + writeConversionBytes secondWrite
  let appendCopies :=
    writeAppendCopyBytes initialBuffer firstWrite
      + writeAppendCopyBytes bufferAfterFirst secondWrite
  let flushed := firstWrite + secondWrite
  let bufferBeforeFlush := flushed
  ensureEq "leg2 accounting example: two 64-byte writes convert 128 bytes"
    (128 : Nat) conversions
  ensureEq "leg2 accounting example: two 64-byte writes copy 64 + 128 append bytes"
    (192 : Nat) appendCopies
  ensureEq "leg2 accounting example: full clear compares 128 and drops 0 bytes"
    ((128 : Nat), (0 : Nat))
    (flushCompareBytes flushed, flushDropBytes bufferBeforeFlush flushed)

/-- Leg 2 pure microbenchmarks over `Options.sizes`. -/
def leg2PureProgram (opts : Options) : IOAsync Unit := do
  liftIO validateAccountingExample
  let maxSendBufferBytes := 16384
  for size in opts.sizes do
    if size == 0 then
      throw (IO.userError "leg2: payload size must be positive")
    liftIO (ensure
      s!"leg2: payload size {size} exceeds the configured stream send buffer bound {maxSendBufferBytes}"
      (size ≤ maxSendBufferBytes))
    let bytesA := mkPayloadBytesSeed 0 size
    let bytesB := mkPayloadBytesSeed 1 size
    let bytes := bytesA
    let byteArray := ByteArray.mk bytes.toArray
    let byteArrayB := ByteArray.mk bytesB.toArray
    liftIO do
      ensureEq "leg2 conversion: list length matches requested size" size bytes.length
      ensureEq "leg2 conversion: ByteArray.toList round-trips the input bytes"
        bytes byteArray.toList
      let roundTripped := ByteArray.mk byteArray.toList.toArray
      ensure "leg2 conversion: ByteArray -> List -> ByteArray equals the input"
        (roundTripped.toList == byteArray.toList)

    -- List UInt8 -> ByteArray
    let listToArray ← liftIO (collectIoSamples opts.warmup opts.iterations fun index => do
      let input := if index % 2 == 0 then bytesA else bytesB
      let (result, ns) ← timePureIO forceByteArray fun _ => ByteArray.mk input.toArray
      ensureEq "leg2 list_to_bytearray result size" size result.size
      pure ns)
    liftIO (printRecord 2 "list_to_bytearray" opts.warmup opts.iterations
      (leg2ConversionFields size listToArray) listToArray)

    -- ByteArray -> List UInt8
    let arrayToList ← liftIO (collectIoSamples opts.warmup opts.iterations fun index => do
      let input := if index % 2 == 0 then byteArray else byteArrayB
      let (result, ns) ← timePureIO forceList fun _ => input.toList
      ensureEq "leg2 bytearray_to_list result length" size result.length
      pure ns)
    liftIO (printRecord 2 "bytearray_to_list" opts.warmup opts.iterations
      (leg2ConversionFields size arrayToList) arrayToList)

    -- ByteArray -> List -> ByteArray round trip
    let roundTrip ← liftIO (collectIoSamples opts.warmup opts.iterations fun index => do
      let input := if index % 2 == 0 then byteArray else byteArrayB
      let (result, ns) ← timePureIO forceByteArray fun _ =>
        ByteArray.mk input.toList.toArray
      ensureEq "leg2 roundtrip result size" size result.size
      pure ns)
    liftIO (printRecord 2 "conversion_roundtrip" opts.warmup opts.iterations
      (leg2ConversionFields size roundTrip) roundTrip)

    -- StreamLocal buffer append into an empty buffer.
    let tailA := mkPayloadBytesSeed 0 size
    let tailB := mkPayloadBytesSeed 1 size
    let appendEmpty ← liftIO (collectIoSamples opts.warmup opts.iterations fun index => do
      let tailPayload := if index % 2 == 0 then tailA else tailB
      let (result, ns) ← timePureIO forceList fun _ =>
        let next : Quic.Bytes := ([] : Quic.Bytes) ++ tailPayload
        next
      ensureEq "leg2 buffer_append_empty head byte" (listHeadNat tailPayload)
        (listHeadNat result)
      ensureEq "leg2 buffer_append_empty result length" size result.length
      pure ns)
    liftIO (printRecord 2 "buffer_append_empty" opts.warmup opts.iterations
      [ ("size", toString size)
      , ("buffer_bytes", "0")
      , ("copy_bytes", toString (writeAppendCopyBytes 0 size)) ]
      appendEmpty)

    -- StreamLocal buffer append at the configured bound: b + n = maxSendBufferBytes.
    let headSize := maxSendBufferBytes - size
    let bufferHeadA := mkPayloadBytesSeed 2 headSize
    let bufferHeadB := mkPayloadBytesSeed 3 headSize
    let appendAtBound ← liftIO (collectIoSamples opts.warmup opts.iterations fun index => do
      let bufferHead := if index % 2 == 0 then bufferHeadA else bufferHeadB
      let tailPayload := if index % 2 == 0 then tailA else tailB
      let (result, ns) ← timePureIO forceList fun _ =>
        let next : Quic.Bytes := bufferHead ++ tailPayload
        next
      let expectedHead :=
        if headSize == 0 then listHeadNat tailPayload else listHeadNat bufferHead
      ensureEq "leg2 buffer_append_at_bound head byte" expectedHead
        (listHeadNat result)
      ensureEq "leg2 buffer_append_at_bound result length" maxSendBufferBytes
        result.length
      pure ns)
    liftIO (printRecord 2 "buffer_append_at_bound" opts.warmup opts.iterations
      [ ("size", toString size)
      , ("buffer_bytes", toString headSize)
      , ("copy_bytes", toString (writeAppendCopyBytes headSize size)) ]
      appendAtBound)

    -- StreamLocal clearFlush pattern: take/== prefix and drop suffix.
    let fullBufferA := mkPayloadBytesSeed 4 maxSendBufferBytes
    let fullBufferB := mkPayloadBytesSeed 5 maxSendBufferBytes
    let flushPrefixA := fullBufferA.take size
    let flushPrefixB := fullBufferB.take size
    let clearedTailLength := maxSendBufferBytes - size
    let clearFlush ← liftIO (collectIoSamples opts.warmup opts.iterations fun index => do
      let fullBuffer := if index % 2 == 0 then fullBufferA else fullBufferB
      let selectedPrefix := if index % 2 == 0 then flushPrefixA else flushPrefixB
      let (result, ns) ← timePureIO
          (fun result => if result.1 then listHeadNat result.2 + 1 else 0) fun _ =>
        let matched := fullBuffer.take size == selectedPrefix
        let rest := fullBuffer.drop size
        (matched, rest)
      if !result.1 then
        throw (IO.userError s!"leg2 buffer_clear_flush: prefix compare failed at size {size}")
      ensureEq "leg2 buffer_clear_flush remaining suffix length" clearedTailLength
        result.2.length
      pure ns)
    liftIO (printRecord 2 "buffer_clear_flush" opts.warmup opts.iterations
      [ ("size", toString size)
      , ("buffer_bytes", toString maxSendBufferBytes)
      , ("flush_bytes", toString size)
      , ("compare_bytes", toString (flushCompareBytes size))
      , ("drop_bytes", toString (flushDropBytes maxSendBufferBytes size)) ]
      clearFlush)

/-! ## Leg 4 — pure deterministic turn dispatch -/

private def pureSid1 : Quic.StreamId := ⟨1, by decide⟩

private def pureSid3 : Quic.StreamId := ⟨3, by decide⟩

private def pureHookActions : List TurnAction :=
  [ .flush pureSid1
  , .flush pureSid3
  , .resetStream pureSid1 1
  , .stopSending pureSid3 1 ]

private def pureEventsWithSeed (seed : Nat) : List TurnEvent :=
  (List.range 128).map fun index =>
    let rotated := (index + seed * 13) % 256
    match index % 4 with
    | 0 => .packet [UInt8.ofNat rotated, 0x11]
    | 1 => .streamData pureSid1 [0x33, UInt8.ofNat rotated] false
    | 2 => .timerExpired (index + 1 + seed)
    | _ =>
        if index % 8 == 3 then
          .streamReset pureSid3 rotated
        else
          .streamStopped pureSid3 rotated

private def pureEvents : List TurnEvent := pureEventsWithSeed 0

private def isPacketEvent : TurnEvent → Bool
  | .packet _ => true
  | _ => false

private def packetCount (events : List TurnEvent) : Nat :=
  events.foldl (fun count event => if isPacketEvent event then count + 1 else count) 0

private structure DrainResult where
  turns : Nat
  eventsSeen : Nat
  packetsSeen : Nat
  pendingEvents : Nat
  state : TurnState
  observation : TurnObservation
  hookInvocations : Nat
  appliedTotal : Nat
  deferredAppliedTotal : Nat
  deferredSeen : Nat
  batchEventsMax : Nat
  batchPacketsMax : Nat

private def drainFrom (state : TurnState) (config : TurnConfig)
    (hook : Option TurnHook) (lane : OwnerLane) (now : Quic.Time)
    (apply : TurnApply) (supply : List TurnEvent)
    (turns eventsSeen packetsSeen appliedTotal deferredAppliedTotal deferredSeen
      hookInvocations batchEventsMax batchPacketsMax : Nat) (fuel : Nat) : DrainResult :=
  match fuel with
  | 0 =>
    { turns := turns
      eventsSeen := eventsSeen
      packetsSeen := packetsSeen
      pendingEvents := 1
      state := state
      observation := TurnState.observation state
      hookInvocations := hookInvocations
      appliedTotal := appliedTotal
      deferredAppliedTotal := deferredAppliedTotal
      deferredSeen := deferredSeen
      batchEventsMax := batchEventsMax
      batchPacketsMax := batchPacketsMax }
  | fuel + 1 =>
    let (state', out) := step state config hook lane (now + turns) supply apply
    let batchEvents :=
      match out.batch with
      | some batch => batch.events
      | none => []
    let batchSize := batchEvents.length
    let batchPackets := packetCount batchEvents
    let nextTurns := turns + 1
    let nextEvents := eventsSeen + batchSize
    let nextPackets := packetsSeen + batchPackets
    let nextApplied := appliedTotal + out.applied.length
    let nextDeferredApplied := deferredAppliedTotal + out.deferredApplied.length
    let nextDeferredSeen := deferredSeen + out.deferred.length
    let nextHookInvocations := hookInvocations + if out.hookInvoked then 1 else 0
    let nextEventsMax := Nat.max batchEventsMax batchSize
    let nextPacketsMax := Nat.max batchPacketsMax batchPackets
    if out.pendingEvents == 0 then
      { turns := nextTurns
        eventsSeen := nextEvents
        packetsSeen := nextPackets
        pendingEvents := 0
        state := state'
        observation := out.observation
        hookInvocations := nextHookInvocations
        appliedTotal := nextApplied
        deferredAppliedTotal := nextDeferredApplied
        deferredSeen := nextDeferredSeen
        batchEventsMax := nextEventsMax
        batchPacketsMax := nextPacketsMax }
    else
      drainFrom state' config hook lane now apply []
        nextTurns nextEvents nextPackets nextApplied nextDeferredApplied nextDeferredSeen
        nextHookInvocations nextEventsMax nextPacketsMax fuel

private def runDrain (config : TurnConfig) (hook : Option TurnHook)
    (lane : OwnerLane) (events : List TurnEvent) (apply : TurnApply) : DrainResult :=
  drainFrom TurnState.empty config hook lane 0 apply events 0 0 0 0 0 0 0 0 0 512

private def assertDrainCommon (label : String) (config : TurnConfig)
    (totalEvents : Nat) (result : DrainResult) : IO Unit := do
  ensureEq s!"{label}: all events drained exactly once" totalEvents result.eventsSeen
  ensureEq s!"{label}: no pending events remain after drain" (0 : Nat)
    result.pendingEvents
  ensure s!"{label}: drain required more than one bounded turn" (result.turns > 1)
  ensure s!"{label}: high-water events are nonzero" (result.observation.batchEventsHighWater > 0)
  ensure s!"{label}: high-water events stay within the configured cap"
    (result.observation.batchEventsHighWater <= config.maxEventsPerTurn)
  ensure s!"{label}: high-water packets are nonzero" (result.observation.batchPacketsHighWater > 0)
  ensure s!"{label}: high-water packets stay within the configured cap"
    (result.observation.batchPacketsHighWater <= config.maxPacketsPerTurn)
  ensure s!"{label}: high-water actions stay within the configured cap"
    (result.observation.batchActionsHighWater <= config.maxActionsPerTurn)
  ensureEq s!"{label}: observation ownerTurns equals turns counted" result.turns
    result.observation.ownerTurns

/-- Leg 4 pure deterministic turn measurements. -/
def leg4Program (opts : Options) : IOAsync Unit := do
  let lane ← match ← mustDriver "leg4 OwnerLane.ofCurrent?" OwnerLane.ofCurrent? with
    | some lane => pure lane
    | none => throw (IO.userError "leg4: caller has no owner lane")
  let config : TurnConfig :=
    { maxEventsPerTurn := 64, maxPacketsPerTurn := 16, maxActionsPerTurn := 64 }
  let events := pureEvents

  -- Idle turns never invoke the hook or change counters.
  let idleHook : TurnHook := fun _ => { actions := pureHookActions }
  let (idleState, idleOut) :=
    step TurnState.empty config (some idleHook) lane 0 [] TurnApply.acceptAll
  liftIO do
    ensureEq "leg4 idle turn hookInvoked" false idleOut.hookInvoked
    ensure "leg4 idle turn has no batch" idleOut.batch.isNone
    ensure "leg4 idle turn applies no actions" idleOut.applied.isEmpty
    ensureEq "leg4 idle turn state observation stays zero"
      ({} : TurnObservation) (TurnState.observation idleState)

  -- Excess events stay pending for the next turn.
  let acceptHook : TurnHook := fun _ => { actions := pureHookActions }
  let (_, firstOut) :=
    step TurnState.empty config (some acceptHook) lane 0 events TurnApply.acceptAll
  let firstBatchEvents :=
    match firstOut.batch with
    | some batch => batch.events
    | none => []
  liftIO do
    ensure "leg4 first bounded turn leaves excess events pending"
      (firstOut.pendingEvents > 0)
    ensure "leg4 first batch respects the event cap"
      (firstBatchEvents.length <= config.maxEventsPerTurn)
    ensure "leg4 first batch respects the packet cap"
      (packetCount firstBatchEvents <= config.maxPacketsPerTurn)
    ensureEq "leg4 first turn partitions the event list"
      events.length (firstBatchEvents.length + firstOut.pendingEvents)

  -- No hook.
  let noHookResult := runDrain config none lane events TurnApply.acceptAll
  liftIO do
    assertDrainCommon "leg4 no-hook" config events.length noHookResult
    ensureEq "leg4 no-hook invokes no hook" (0 : Nat) noHookResult.hookInvocations
    ensureEq "leg4 no-hook high-water actions is zero" (0 : Nat)
      noHookResult.observation.batchActionsHighWater
  let noHookSamples ← liftIO (collectIoSamples opts.warmup opts.iterations fun index => do
    let sampleEvents := pureEventsWithSeed (index % 2)
    let (result, ns) ← timePureIO
        (fun result => result.turns + result.observation.ownerTurns) fun _ =>
      runDrain config none lane sampleEvents TurnApply.acceptAll
    if result.turns != noHookResult.turns then
      throw (IO.userError "leg4 no-hook: nondeterministic drain turn count")
    pure ns)
  liftIO do
    let st := statsOf noHookSamples
    printRecord 4 "turn_no_hook" opts.warmup opts.iterations
      [ ("events", toString events.length)
      , ("turns", toString noHookResult.turns)
      , ("ns_per_turn", fixed3 st.meanNs noHookResult.turns)
      , ("ns_per_event", fixed3 st.meanNs noHookResult.eventsSeen)
      , ("events_hw", toString noHookResult.observation.batchEventsHighWater)
      , ("packets_hw", toString noHookResult.observation.batchPacketsHighWater)
      , ("actions_hw", toString noHookResult.observation.batchActionsHighWater)
      , ("packets_per_turn", fixed3 noHookResult.packetsSeen noHookResult.turns)
      , ("hook_invocations", toString noHookResult.hookInvocations) ]
      noHookSamples

  -- Hook with bounded accepted actions.
  let acceptResult := runDrain config (some acceptHook) lane events TurnApply.acceptAll
  liftIO do
    assertDrainCommon "leg4 accept-hook" config events.length acceptResult
    ensureEq "leg4 accept-hook hookInvocations equals non-idle turns"
      acceptResult.turns acceptResult.observation.hookInvocations
    ensure "leg4 accept-hook invokes the hook" (acceptResult.hookInvocations > 0)
    ensure "leg4 accept-hook high-water actions is nonzero"
      (acceptResult.observation.batchActionsHighWater > 0)
    ensure "leg4 accept-hook applies returned actions"
      (acceptResult.appliedTotal > 0)
    ensureEq "leg4 accept-hook has no deferred outcomes" (0 : Nat)
      acceptResult.observation.deferredPending
    ensureEq "leg4 accept-hook has no newly deferred outcomes" (0 : Nat)
      acceptResult.deferredSeen
  let acceptSamples ← liftIO (collectIoSamples opts.warmup opts.iterations fun index => do
    let sampleEvents := pureEventsWithSeed (index % 2)
    let (result, ns) ← timePureIO
        (fun result => result.turns + result.observation.ownerTurns) fun _ =>
      runDrain config (some acceptHook) lane sampleEvents TurnApply.acceptAll
    if result.turns != acceptResult.turns then
      throw (IO.userError "leg4 accept-hook: nondeterministic drain turn count")
    pure ns)
  liftIO do
    let st := statsOf acceptSamples
    printRecord 4 "turn_accept_hook" opts.warmup opts.iterations
      [ ("events", toString events.length)
      , ("turns", toString acceptResult.turns)
      , ("ns_per_turn", fixed3 st.meanNs acceptResult.turns)
      , ("ns_per_event", fixed3 st.meanNs acceptResult.eventsSeen)
      , ("events_hw", toString acceptResult.observation.batchEventsHighWater)
      , ("packets_hw", toString acceptResult.observation.batchPacketsHighWater)
      , ("actions_hw", toString acceptResult.observation.batchActionsHighWater)
      , ("packets_per_turn", fixed3 acceptResult.packetsSeen acceptResult.turns)
      , ("hook_invocations", toString acceptResult.hookInvocations)
      , ("applied", toString acceptResult.appliedTotal) ]
      acceptSamples

  -- Hook whose actions are deferred with capacity refusal.
  let deferResult :=
    runDrain config (some acceptHook) lane events (TurnApply.refuse .capacity)
  liftIO do
    assertDrainCommon "leg4 defer-hook" config events.length deferResult
    ensureEq "leg4 defer-hook hookInvocations equals non-idle turns"
      deferResult.turns deferResult.observation.hookInvocations
    ensure "leg4 defer-hook high-water actions is nonzero"
      (deferResult.observation.batchActionsHighWater > 0)
    ensure "leg4 defer-hook records deferred outcomes" (deferResult.deferredSeen > 0)
    ensure "leg4 defer-hook leaves deferred outcomes pending"
      (deferResult.observation.deferredPending > 0)
    ensureEq "leg4 defer-hook applies no stream actions" (0 : Nat) deferResult.appliedTotal
    ensureEq "leg4 defer-hook retries nothing while refusing" (0 : Nat)
      deferResult.deferredAppliedTotal
  let deferSamples ← liftIO (collectIoSamples opts.warmup opts.iterations fun index => do
    let sampleEvents := pureEventsWithSeed (index % 2)
    let (result, ns) ← timePureIO
        (fun result => result.turns + result.observation.ownerTurns) fun _ =>
      runDrain config (some acceptHook) lane sampleEvents (TurnApply.refuse .capacity)
    if result.turns != deferResult.turns then
      throw (IO.userError "leg4 defer-hook: nondeterministic drain turn count")
    pure ns)
  liftIO do
    let st := statsOf deferSamples
    printRecord 4 "turn_defer_hook" opts.warmup opts.iterations
      [ ("events", toString events.length)
      , ("turns", toString deferResult.turns)
      , ("ns_per_turn", fixed3 st.meanNs deferResult.turns)
      , ("ns_per_event", fixed3 st.meanNs deferResult.eventsSeen)
      , ("events_hw", toString deferResult.observation.batchEventsHighWater)
      , ("packets_hw", toString deferResult.observation.batchPacketsHighWater)
      , ("actions_hw", toString deferResult.observation.batchActionsHighWater)
      , ("packets_per_turn", fixed3 deferResult.packetsSeen deferResult.turns)
      , ("hook_invocations", toString deferResult.hookInvocations)
      , ("deferred", toString deferResult.deferredSeen)
      , ("deferred_pending", toString deferResult.observation.deferredPending) ]
      deferSamples

  -- Deferral then retry across two turns with the same hook.
  let retryHook : TurnHook := fun batch =>
    if batch.deferred.isEmpty then
      { actions := pureHookActions }
    else
      { actions := [] }
  let retryCycleWith (seed : Nat) : Unit → TurnState × StepOutput × TurnState × StepOutput :=
    fun _ =>
      let (s1, o1) :=
        step TurnState.empty config (some retryHook) lane seed
          [.packet [UInt8.ofNat (seed % 256), 0x11]] (TurnApply.refuse .capacity)
      let (s2, o2) :=
        step s1 config (some retryHook) lane (seed + 1) [.timerExpired (seed + 1)]
          TurnApply.acceptAll
      (s1, o1, s2, o2)
  let sampleRetry := retryCycleWith 0 ()
  let (_, retryOut1, _, retryOut2) := sampleRetry
  liftIO do
    ensureEq "leg4 retry cycle turn 1 defers every hook action"
      pureHookActions.length retryOut1.deferred.length
    ensureEq "leg4 retry cycle turn 1 applies nothing" (0 : Nat)
      retryOut1.applied.length
    ensureEq "leg4 retry cycle turn 2 applies the retried actions"
      pureHookActions.length retryOut2.deferredApplied.length
    ensure "leg4 retry cycle leaves no deferred outcomes pending"
      retryOut2.pendingDeferred.isEmpty
  let retrySamples ← liftIO (collectIoSamples opts.warmup opts.iterations fun index => do
    let (result, ns) ← timePureIO
        (fun result => let (_, o1, _, o2) := result;
          o1.deferred.length + o2.deferredApplied.length) (retryCycleWith (index % 2))
    let (_, _, _, out2) := result
    if out2.deferredApplied.length != pureHookActions.length then
      throw (IO.userError "leg4 retry cycle: retried action count mismatch")
    pure ns)
  liftIO do
    let st := statsOf retrySamples
    printRecord 4 "turn_defer_retry" opts.warmup opts.iterations
      [ ("events", "2")
      , ("turns", "2")
      , ("ns_per_turn", fixed3 st.meanNs 2)
      , ("ns_per_event", fixed3 st.meanNs 2)
      , ("deferred_per_cycle", toString pureHookActions.length)
      , ("retried_per_cycle", toString pureHookActions.length)
      , ("events_hw", toString noHookResult.observation.batchEventsHighWater)
      , ("packets_hw", toString noHookResult.observation.batchPacketsHighWater)
      , ("actions_hw", toString acceptResult.observation.batchActionsHighWater) ]
      retrySamples

end Bench
