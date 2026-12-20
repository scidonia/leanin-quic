import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# TURN — deterministic owner-lane turn seam

Behavior of the public `QuicDriver` turn seam over explicit events, `now`, owner lane, and pure
turn hook and action-application capabilities: idle turns invoke no hook, bounded batches carry
excess events to the next turn, returned stream actions apply in the same turn with their engine
output bound to the action, deferred outcomes report a typed cause and retry on the next non-idle
turn, `step` depends only on its inputs, `OwnerLane.ofCurrent?`/`same` thread the current lane
through `TurnBatch`, and the new typed driver errors are distinct, stable, and identity-free.
-/

namespace QuicDriverCheck
namespace Contracts
namespace Turn

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def sid1 : Quic.StreamId := ⟨1, by decide⟩

private def sid2 : Quic.StreamId := ⟨3, by decide⟩

private def packetOne : Quic.Bytes := [0x01, 0x11]

private def packetTwo : Quic.Bytes := [0x02, 0x22]

private def streamBytes : Quic.Bytes := [0x33, 0x44, 0x55]

private def reasonBytes : Quic.Bytes := [0x62, 0x79, 0x65]

private def isPacketEvent : TurnEvent → Bool
  | .packet _ => true
  | _ => false

private def packetCount (events : List TurnEvent) : Nat :=
  events.foldl (fun count event => if isPacketEvent event then count + 1 else count) 0

private def mappedEngineActions :
    TurnAction → List Quic.Connection.Engine.Action
  | .openStream kind => [.armTimer (match kind with | .bidi => 31 | .uni => 32)]
  | .write sid data fin _ => [.streamData sid data fin]
  | .flush sid => [.sendDatagram [UInt8.ofNat (sid.value % 256), 0x5a]]
  | .resetStream sid code => [.streamReset sid (varintOf code)]
  | .stopSending sid code => [.streamStopped sid (varintOf code)]
  | .close application code reason =>
      [.connectionClosed (closeInfoOf (if application then .local else .peer) code reason)]

private def acceptWithEngine : TurnApply :=
  fun action => .applied (mappedEngineActions action)

private def mappedList (actions : List TurnAction) :
    List Quic.Connection.Engine.Action :=
  actions.foldl (fun acc action => acc ++ mappedEngineActions action) []

private def batchOf (label : String) (output : StepOutput) : IO TurnBatch := do
  match output.batch with
  | some batch => pure batch
  | none => throw (IO.userError s!"{label}: expected a non-idle TurnBatch, observed none")

private def currentLane : IOAsync OwnerLane := do
  let observed ← mustDriver "OwnerLane.ofCurrent?" OwnerLane.ofCurrent?
  match observed with
  | some lane => pure lane
  | none => throw (.userError "OwnerLane.ofCurrent?: no owner lane on the caller lane")

private def turn1Program : IOAsync Unit := do
  let lane ← currentLane
  let sentinel : TurnAction := .flush sid1
  let hook : TurnHook := fun _ => { actions := [sentinel] }
  let (state1, out1) :=
    step TurnState.empty {} (some hook) lane 0 [] TurnApply.acceptAll
  liftIO (do
    ensureEq "TURN1 idle turn hookInvoked" false out1.hookInvoked
    ensure "TURN1 idle turn batch is none" out1.batch.isNone
    ensureEq "TURN1 idle turn response" (none : Option TurnResponse) out1.response
    ensureEq "TURN1 idle turn applied" ([] : List TurnAction) out1.applied
    ensureEq "TURN1 idle turn deferred" ([] : List DeferredOutcome) out1.deferred
    ensureEq "TURN1 idle turn deferredApplied" ([] : List TurnAction) out1.deferredApplied
    ensureEq "TURN1 idle turn pendingDeferred" ([] : List DeferredOutcome)
      out1.pendingDeferred
    ensureEq "TURN1 idle turn engineActions"
      ([] : List Quic.Connection.Engine.Action) out1.engineActions
    ensureEq "TURN1 idle turn pendingEvents" (0 : Nat) out1.pendingEvents
    ensureEq "TURN1 idle turn ownerTurns" (0 : Nat) out1.observation.ownerTurns
    ensureEq "TURN1 idle turn hookInvocations" (0 : Nat)
      out1.observation.hookInvocations
    ensureEq "TURN1 idle turn deferredPending" (0 : Nat)
      out1.observation.deferredPending
    ensureEq "TURN1 idle turn deferredApplied counter" (0 : Nat)
      out1.observation.deferredApplied
    ensureEq "TURN1 idle turn batchEventsHighWater" (0 : Nat)
      out1.observation.batchEventsHighWater
    ensureEq "TURN1 idle turn batchPacketsHighWater" (0 : Nat)
      out1.observation.batchPacketsHighWater
    ensureEq "TURN1 idle turn batchActionsHighWater" (0 : Nat)
      out1.observation.batchActionsHighWater
    ensure "TURN1 idle turn never applies the sentinel hook action"
      (!out1.applied.contains sentinel)
    ensureEq "TURN1 idle turn state observation stays zero"
      ({} : TurnObservation) (TurnState.observation state1))
  let (state2, out2) :=
    step state1 {} (some hook) lane 0 [] TurnApply.acceptAll
  liftIO (do
    ensureEq "TURN1 second idle turn hookInvoked" false out2.hookInvoked
    ensure "TURN1 second idle turn batch is none" out2.batch.isNone
    ensureEq "TURN1 second idle turn response" (none : Option TurnResponse) out2.response
    ensureEq "TURN1 second idle turn applied" ([] : List TurnAction) out2.applied
    ensureEq "TURN1 second idle turn keeps zero counters"
      out1.observation out2.observation
    ensureEq "TURN1 second idle turn state observation stays zero"
      ({} : TurnObservation) (TurnState.observation state2))

private def turn2EventCapProgram : IOAsync Unit := do
  let lane ← currentLane
  let config : TurnConfig := { maxEventsPerTurn := 3, maxPacketsPerTurn := 2 }
  let hook : TurnHook := fun _ => { actions := [] }
  let now : Quic.Time := 77
  let events : List TurnEvent :=
    [ .packet packetOne, .timerExpired 11, .packet packetTwo,
      .streamData sid1 streamBytes true, .streamAccepted sid2 ]
  let (state1, out1) :=
    step TurnState.empty config (some hook) lane now events TurnApply.acceptAll
  liftIO (do
    let batch ← batchOf "TURN2 event cap" out1
    ensureEq "TURN2 event cap batch events equal FIFO prefix"
      [.packet packetOne, .timerExpired 11, .packet packetTwo] batch.events
    ensure "TURN2 event cap batch length within maxEventsPerTurn"
      (batch.events.length <= config.maxEventsPerTurn)
    ensure "TURN2 event cap packet count within maxPacketsPerTurn"
      (packetCount batch.events <= config.maxPacketsPerTurn)
    ensureEq "TURN2 event cap batch packets" (2 : Nat) (packetCount batch.events)
    ensureEq "TURN2 event cap batch now" now batch.now
    ensure "TURN2 event cap batch ownerLane matches the scenario lane"
      (OwnerLane.same batch.ownerLane lane)
    ensureEq "TURN2 event cap hookInvoked" true out1.hookInvoked
    ensureEq "TURN2 event cap response" (some { actions := [] } : Option TurnResponse)
      out1.response
    ensureEq "TURN2 event cap pendingEvents" (2 : Nat) out1.pendingEvents
    ensureEq "TURN2 event cap ownerTurns" (1 : Nat) out1.observation.ownerTurns
    ensureEq "TURN2 event cap hookInvocations" (1 : Nat)
      out1.observation.hookInvocations
    ensureEq "TURN2 event cap batchEventsHighWater" (3 : Nat)
      out1.observation.batchEventsHighWater
    ensureEq "TURN2 event cap batchPacketsHighWater" (2 : Nat)
      out1.observation.batchPacketsHighWater
    ensureEq "TURN2 event cap batchActionsHighWater" (0 : Nat)
      out1.observation.batchActionsHighWater)
  let (_, out2) :=
    step state1 config (some hook) lane (now + 5) [] TurnApply.acceptAll
  liftIO (do
    let batch ← batchOf "TURN2 event cap second turn" out2
    ensureEq "TURN2 event cap second batch carries the remaining FIFO events"
      [.streamData sid1 streamBytes true, .streamAccepted sid2] batch.events
    ensureEq "TURN2 event cap second turn pendingEvents" (0 : Nat) out2.pendingEvents
    ensureEq "TURN2 event cap second turn ownerTurns" (2 : Nat)
      out2.observation.ownerTurns
    ensureEq "TURN2 event cap second turn hookInvocations" (2 : Nat)
      out2.observation.hookInvocations
    ensureEq "TURN2 event cap second turn batchEventsHighWater stays at 3" (3 : Nat)
      out2.observation.batchEventsHighWater
    ensureEq "TURN2 event cap second turn batchPacketsHighWater stays at 2" (2 : Nat)
      out2.observation.batchPacketsHighWater)

private def turn2PacketCapProgram : IOAsync Unit := do
  let lane ← currentLane
  let config : TurnConfig := { maxEventsPerTurn := 10, maxPacketsPerTurn := 1 }
  let hook : TurnHook := fun _ => { actions := [] }
  let events : List TurnEvent :=
    [.packet packetOne, .timerExpired 22, .packet packetTwo]
  let (state1, out1) :=
    step TurnState.empty config (some hook) lane 22 events TurnApply.acceptAll
  liftIO (do
    let batch ← batchOf "TURN2 packet cap" out1
    ensureEq "TURN2 packet cap first batch stops before the second packet"
      [.packet packetOne, .timerExpired 22] batch.events
    ensureEq "TURN2 packet cap first turn pendingEvents" (1 : Nat) out1.pendingEvents
    ensure "TURN2 packet cap first turn ownerLane matches the scenario lane"
      (OwnerLane.same batch.ownerLane lane)
    ensureEq "TURN2 packet cap first turn hookInvoked" true out1.hookInvoked)
  let (_, out2) :=
    step state1 config (some hook) lane 23 [] TurnApply.acceptAll
  liftIO (do
    let batch ← batchOf "TURN2 packet cap second turn" out2
    ensureEq "TURN2 packet cap second batch carries only the pending packet"
      [.packet packetTwo] batch.events
    ensureEq "TURN2 packet cap second turn pendingEvents" (0 : Nat) out2.pendingEvents
    ensureEq "TURN2 packet cap second turn hookInvoked" true out2.hookInvoked)

private def turn3Program : IOAsync Unit := do
  let lane ← currentLane
  let config : TurnConfig := { maxActionsPerTurn := 8 }
  let returned : List TurnAction :=
    [ .openStream .bidi,
      .write sid1 streamBytes true true,
      .flush sid1,
      .resetStream sid2 2,
      .stopSending sid2 3,
      .close true 0x42 reasonBytes ]
  let hook : TurnHook := fun _ => { actions := returned }
  let (_, out) :=
    step TurnState.empty config (some hook) lane 9 [.packet packetOne] acceptWithEngine
  liftIO (do
    ensureEq "TURN3 same turn hookInvoked" true out.hookInvoked
    ensureEq "TURN3 same turn response carries the returned actions"
      (some { actions := returned } : Option TurnResponse) out.response
    ensureEq "TURN3 same turn applied equals returned actions in order"
      returned out.applied
    ensureEq "TURN3 same turn engineActions binds each applied action to its mapped output"
      (mappedList returned) out.engineActions
    ensureEq "TURN3 same turn deferred" ([] : List DeferredOutcome) out.deferred
    ensureEq "TURN3 same turn deferredApplied" ([] : List TurnAction)
      out.deferredApplied
    ensureEq "TURN3 same turn pendingDeferred" ([] : List DeferredOutcome)
      out.pendingDeferred
    ensureEq "TURN3 same turn pendingEvents" (0 : Nat) out.pendingEvents
    ensureEq "TURN3 same turn ownerTurns" (1 : Nat) out.observation.ownerTurns
    ensureEq "TURN3 same turn hookInvocations" (1 : Nat)
      out.observation.hookInvocations
    ensureEq "TURN3 same turn batchActionsHighWater"
      (returned.length) out.observation.batchActionsHighWater
    ensureEq "TURN3 same turn deferredPending" (0 : Nat)
      out.observation.deferredPending
    ensureEq "TURN3 same turn deferredApplied counter" (0 : Nat)
      out.observation.deferredApplied)

private def turn4FlowControlProgram : IOAsync Unit := do
  let lane ← currentLane
  let writeAction : TurnAction := .write sid1 streamBytes false false
  let hook : TurnHook := fun _ => { actions := [writeAction] }
  let deferFlow : TurnApply := fun
    | .write .. => .deferred .flowControl
    | _ => .applied []
  let hookEmpty : TurnHook := fun _ => { actions := [] }
  let expectedFlow : DeferredOutcome := { action := writeAction, cause := .flowControl }
  let (state1, out1) :=
    step TurnState.empty {} (some hook) lane 11 [.packet packetOne] deferFlow
  liftIO (do
    ensureEq "TURN4 flow-control turn 1 applied" ([] : List TurnAction) out1.applied
    ensureEq "TURN4 flow-control turn 1 deferred reports typed cause"
      [expectedFlow] out1.deferred
    ensureEq "TURN4 flow-control turn 1 pendingDeferred"
      [expectedFlow] out1.pendingDeferred
    ensureEq "TURN4 flow-control turn 1 observation deferredPending" (1 : Nat)
      out1.observation.deferredPending
    ensureEq "TURN4 flow-control turn 1 observation deferredApplied" (0 : Nat)
      out1.observation.deferredApplied
    ensureEq "TURN4 flow-control turn 1 engineActions"
      ([] : List Quic.Connection.Engine.Action) out1.engineActions)
  let (_, out2) :=
    step state1 {} (some hookEmpty) lane 12 [.timerExpired 12] acceptWithEngine
  liftIO (do
    let batch ← batchOf "TURN4 flow-control turn 2" out2
    ensureEq "TURN4 flow-control turn 2 batch.deferred equals the earlier outcome"
      [expectedFlow] batch.deferred
    ensureEq "TURN4 flow-control turn 2 applied the retried action"
      [writeAction] out2.applied
    ensureEq "TURN4 flow-control turn 2 deferredApplied records the retry"
      [writeAction] out2.deferredApplied
    ensureEq "TURN4 flow-control turn 2 deferred is empty"
      ([] : List DeferredOutcome) out2.deferred
    ensureEq "TURN4 flow-control turn 2 pendingDeferred is empty"
      ([] : List DeferredOutcome) out2.pendingDeferred
    ensureEq "TURN4 flow-control turn 2 engineActions binds the retried write"
      (mappedEngineActions writeAction) out2.engineActions
    ensureEq "TURN4 flow-control turn 2 observation deferredApplied" (1 : Nat)
      out2.observation.deferredApplied
    ensureEq "TURN4 flow-control turn 2 observation deferredPending" (0 : Nat)
      out2.observation.deferredPending)
  let (altState1, altOut1) :=
    step TurnState.empty {} (some hook) lane 13 [.packet packetOne] deferFlow
  let (altState2, altOut2) :=
    step altState1 {} (some hookEmpty) lane 14 [.timerExpired 14]
      (TurnApply.refuse .closed)
  let expectedClosed : DeferredOutcome := { action := writeAction, cause := .closed }
  liftIO (do
    ensureEq "TURN4 flow-control retry turn 1 deferred"
      [expectedFlow] altOut1.deferred
    let batch2 ← batchOf "TURN4 flow-control still-deferred turn 2" altOut2
    ensureEq "TURN4 flow-control still-deferred turn 2 batch.deferred carries the outcome"
      [expectedFlow] batch2.deferred
    ensureEq "TURN4 flow-control still-deferred turn 2 pendingDeferred updates the cause"
      [expectedClosed] altOut2.pendingDeferred
    ensureEq "TURN4 flow-control still-deferred turn 2 deferred has no new hook action"
      ([] : List DeferredOutcome) altOut2.deferred
    ensureEq "TURN4 flow-control still-deferred turn 2 applied"
      ([] : List TurnAction) altOut2.applied
    ensureEq "TURN4 flow-control still-deferred turn 2 observation deferredPending"
      (1 : Nat) altOut2.observation.deferredPending)
  let (_, altOut3) :=
    step altState2 {} (some hookEmpty) lane 15 [.timerExpired 15] acceptWithEngine
  liftIO (do
    let batch3 ← batchOf "TURN4 flow-control turn 3" altOut3
    ensureEq "TURN4 flow-control turn 3 batch.deferred carries the closed outcome"
      [expectedClosed] batch3.deferred
    ensureEq "TURN4 flow-control turn 3 applies the retried action"
      [writeAction] altOut3.applied
    ensureEq "TURN4 flow-control turn 3 deferredApplied records the retry"
      [writeAction] altOut3.deferredApplied
    ensureEq "TURN4 flow-control turn 3 pendingDeferred is empty"
      ([] : List DeferredOutcome) altOut3.pendingDeferred
    ensureEq "TURN4 flow-control turn 3 engineActions binds the retried write"
      (mappedEngineActions writeAction) altOut3.engineActions)

private def turn4CapacityProgram : IOAsync Unit := do
  let lane ← currentLane
  let config : TurnConfig := { maxActionsPerTurn := 1 }
  let writeAction : TurnAction := .write sid1 streamBytes false false
  let flushAction : TurnAction := .flush sid2
  let hook : TurnHook := fun _ => { actions := [writeAction, flushAction] }
  let hookEmpty : TurnHook := fun _ => { actions := [] }
  let expectedDeferred : DeferredOutcome :=
    { action := flushAction, cause := .capacity }
  let (state1, out1) :=
    step TurnState.empty config (some hook) lane 16 [.packet packetOne] acceptWithEngine
  liftIO (do
    ensureEq "TURN4 capacity turn 1 applies at most maxActionsPerTurn actions"
      [writeAction] out1.applied
    ensureEq "TURN4 capacity turn 1 defers the over-budget action with .capacity"
      [expectedDeferred] out1.deferred
    ensureEq "TURN4 capacity turn 1 pendingDeferred"
      [expectedDeferred] out1.pendingDeferred
    ensureEq "TURN4 capacity turn 1 engineActions binds the applied write"
      (mappedEngineActions writeAction) out1.engineActions
    ensureEq "TURN4 capacity turn 1 batchActionsHighWater" (1 : Nat)
      out1.observation.batchActionsHighWater)
  let (_, out2) :=
    step state1 config (some hookEmpty) lane 17 [.timerExpired 17] acceptWithEngine
  liftIO (do
    let batch ← batchOf "TURN4 capacity turn 2" out2
    ensureEq "TURN4 capacity turn 2 batch.deferred reports the deferred outcome"
      [expectedDeferred] batch.deferred
    ensureEq "TURN4 capacity turn 2 applies the retried action"
      [flushAction] out2.applied
    ensureEq "TURN4 capacity turn 2 deferredApplied records the retry"
      [flushAction] out2.deferredApplied
    ensureEq "TURN4 capacity turn 2 pendingDeferred is empty"
      ([] : List DeferredOutcome) out2.pendingDeferred
    ensureEq "TURN4 capacity turn 2 engineActions binds the retried flush"
      (mappedEngineActions flushAction) out2.engineActions)

private def turn4TypedCauseProgram : IOAsync Unit := do
  let lane ← currentLane
  let action : TurnAction := .flush sid1
  let hook : TurnHook := fun _ => { actions := [action] }
  let expected : DeferredOutcome := { action := action, cause := .closed }
  let (_, out) :=
    step TurnState.empty {} (some hook) lane 18 [.packet packetOne]
      (TurnApply.refuse .closed)
  liftIO (do
    ensureEq "TURN4 typed cause applied" ([] : List TurnAction) out.applied
    ensureEq "TURN4 typed cause deferred reports .closed exactly" [expected] out.deferred
    ensureEq "TURN4 typed cause pendingDeferred" [expected] out.pendingDeferred
    ensureEq "TURN4 typed cause engineActions"
      ([] : List Quic.Connection.Engine.Action) out.engineActions
    ensureEq "TURN4 typed cause observation deferredPending" (1 : Nat)
      out.observation.deferredPending
    ensureEq "TURN4 typed cause observation deferredApplied" (0 : Nat)
      out.observation.deferredApplied)

private def turn5Program : IOAsync Unit := do
  let lane ← currentLane
  let config : TurnConfig :=
    { maxEventsPerTurn := 8, maxPacketsPerTurn := 4, maxActionsPerTurn := 8 }
  let action : TurnAction := .write sid1 streamBytes false false
  let hook : TurnHook := fun _ => { actions := [action] }
  let events : List TurnEvent := [.packet packetOne, .timerExpired 1000]
  let t1 : Quic.Time := 1000
  let t2 : Quic.Time := 2000
  let (_, out1) :=
    step TurnState.empty config (some hook) lane t1 events acceptWithEngine
  let (_, out2) :=
    step TurnState.empty config (some hook) lane t1 events acceptWithEngine
  liftIO (do
    let batch1 ← batchOf "TURN5 run 1" out1
    let batch2 ← batchOf "TURN5 run 2" out2
    ensureEq "TURN5 two fresh runs agree on hookInvoked"
      out1.hookInvoked out2.hookInvoked
    ensureEq "TURN5 two fresh runs agree on applied" out1.applied out2.applied
    ensureEq "TURN5 two fresh runs agree on deferredApplied"
      out1.deferredApplied out2.deferredApplied
    ensureEq "TURN5 two fresh runs agree on deferred" out1.deferred out2.deferred
    ensureEq "TURN5 two fresh runs agree on pendingDeferred"
      out1.pendingDeferred out2.pendingDeferred
    ensureEq "TURN5 two fresh runs agree on engineActions"
      out1.engineActions out2.engineActions
    ensureEq "TURN5 two fresh runs agree on pendingEvents"
      out1.pendingEvents out2.pendingEvents
    ensureEq "TURN5 two fresh runs agree on observation"
      out1.observation out2.observation
    ensureEq "TURN5 two fresh runs agree on batch events"
      batch1.events batch2.events
    ensureEq "TURN5 two fresh runs agree on batch deferred"
      batch1.deferred batch2.deferred
    ensureEq "TURN5 two fresh runs agree on batch now"
      batch1.now batch2.now
    ensure "TURN5 run 1 batch ownerLane matches the scenario lane"
      (OwnerLane.same batch1.ownerLane lane)
    ensure "TURN5 run 2 batch ownerLane matches the scenario lane"
      (OwnerLane.same batch2.ownerLane lane))
  let (_, outT2) :=
    step TurnState.empty config (some hook) lane t2 events acceptWithEngine
  liftIO (do
    let batchT2 ← batchOf "TURN5 T2 run" outT2
    ensureEq "TURN5 T2 run batch now equals the explicit T2 input"
      t2 batchT2.now
    ensureEq "TURN5 T2 run keeps the timer event's explicit T1 payload"
      events batchT2.events
    ensureEq "TURN5 T2 run applied equals the T1 run" out1.applied outT2.applied
    ensureEq "TURN5 T2 run deferred equals the T1 run" out1.deferred outT2.deferred
    ensureEq "TURN5 T2 run engineActions equals the T1 run"
      out1.engineActions outT2.engineActions)

private def turn6Program : IOAsync Unit := do
  let lane1 ← currentLane
  let lane2 ← currentLane
  liftIO (ensure "TURN6 OwnerLane.ofCurrent? resolves the same lane twice"
    (OwnerLane.same lane1 lane2))
  let action : TurnAction := .flush sid1
  let hook : TurnHook := fun batch =>
    if OwnerLane.same batch.ownerLane lane1 then
      { actions := [action] }
    else
      { actions := [.close false 1 reasonBytes] }
  let (_, out) :=
    step TurnState.empty {} (some hook) lane1 42 [.packet packetOne] TurnApply.acceptAll
  liftIO (do
    let batch ← batchOf "TURN6" out
    ensure "TURN6 batch ownerLane matches the observed current lane"
      (OwnerLane.same batch.ownerLane lane1)
    ensureEq "TURN6 step invokes the hook once" true out.hookInvoked
    ensureEq "TURN6 hook receives the matching owner lane in its batch"
      (some { actions := [action] } : Option TurnResponse) out.response
    ensureEq "TURN6 step applies the action returned by the lane-bound hook"
      [action] out.applied
    ensureEq "TURN6 observation ownerTurns" (1 : Nat) out.observation.ownerTurns
    ensureEq "TURN6 observation hookInvocations" (1 : Nat)
      out.observation.hookInvocations)

private def newDriverErrors : List DriverError :=
  [.wrongLane, .turnReentrant, .ownerWakeUnavailable, .ownerWakeRefused]

private def allDistinct [BEq α] : List α → Bool
  | [] => true
  | head :: tail => !tail.contains head && allDistinct tail

private def turn7Cases : List CheckCase :=
  [ checkBool "TURN7 new driver errors are pairwise distinct under BEq"
      (allDistinct newDriverErrors),
    checkBool "TURN7 each new driver error differs from handleClosed"
      (newDriverErrors.all (fun error => error != DriverError.handleClosed)),
    checkBool "TURN7 BEq is reflexive for each new driver error"
      (newDriverErrors.all (fun error => error == error)),
    checkEq "TURN7 new driver error repr strings are exact and identity-free"
      [ "DriverError.wrongLane", "DriverError.turnReentrant",
        "DriverError.ownerWakeUnavailable", "DriverError.ownerWakeRefused" ]
      (newDriverErrors.map reprStr),
    checkEq "TURN7 handleClosed repr remains unchanged"
      "DriverError.handleClosed" (reprStr DriverError.handleClosed),
    checkBool "TURN7 handleClosed equals itself and differs from the new errors"
      (DriverError.handleClosed == DriverError.handleClosed
        && !newDriverErrors.contains DriverError.handleClosed) ]

def group : CheckGroup :=
  { name := "contract/drv-turn1"
    cases := turn7Cases
    ioCases :=
      [ checkIO "TURN1 idle turn invokes no hook and leaves counters at zero"
          (runScenario "TURN1" turn1Program),
        checkIO "TURN2 event cap and FIFO carry with single hook invocation"
          (runScenario "TURN2" turn2EventCapProgram),
        checkIO "TURN2 packet cap independent of event cap"
          (runScenario "TURN2" turn2PacketCapProgram),
        checkIO "TURN3 returned stream actions applied in the same turn"
          (runScenario "TURN3" turn3Program),
        checkIO "TURN4 flow-control deferral reported and retried next non-idle turn"
          (runScenario "TURN4" turn4FlowControlProgram),
        checkIO "TURN4 capacity budget deferral reported and retried next non-idle turn"
          (runScenario "TURN4" turn4CapacityProgram),
        checkIO "TURN4 typed cause preservation for .closed"
          (runScenario "TURN4" turn4TypedCauseProgram),
        checkIO "TURN5 deterministic pure step from explicit inputs only"
          (runScenario "TURN5" turn5Program),
        checkIO "TURN6 owner-lane observation and batch lane threading"
          (runScenario "TURN6" turn6Program) ] }

end Turn
end Contracts
end QuicDriverCheck
