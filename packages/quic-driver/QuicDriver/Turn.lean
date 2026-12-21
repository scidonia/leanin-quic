import QuicDriver.Types
import Quic.Connection.Engine
import LeanIn

/-!
# Owner-lane turn seam

This module is the shared SESS turn seam: the opaque owner-lane identity observed through
`Task.Async.currentOwnerLane?`, the plain bounded turn data (`TurnEvent`, `TurnAction`,
`DeferredOutcome`, `TurnBatch`, `TurnResponse`, `TurnConfig`, `TurnHook`), the read-only
`TurnObservation` counters, `SessionOptions`, and the synchronous deterministic `step` seam over
explicit events, `now`, owner lane, and a pure action-application capability. `stepWith` is the
same turn core generalized to any effect monad, so the owner-lane session can apply stream
actions against the live engine sequentially while `step` stays pure. No clock read, UDP
operation, timer arm, or other IO occurs in `step` or `stepWith`.

Wake attachment, owner-lane arm submission and selection, and retirement are file-private to
`Session.lean`.
-/

namespace QuicDriver

namespace OwnerLane

private structure Impl where
  token : LeanIn.Sched.Executor.OwnerToken
  worker : Nat

private structure Spec where
  ty : Type
  ofImpl : Impl → ty
  toImpl : ty → Impl

private def specImpl : Spec where
  ty := Impl
  ofImpl := id
  toImpl := id

private opaque spec : Spec := specImpl

end OwnerLane

/-- Opaque owner-lane identity observed from `Task.Async.currentOwnerLane?`. No public
constructor, field, eliminator, or `Repr` exposes the executor token or worker index; identity is
observable only through `same` and the handle's `ownerLane` accessor. -/
def OwnerLane : Type := (OwnerLane.spec).ty

namespace OwnerLane

private def ofImpl (impl : Impl) : OwnerLane := (spec).ofImpl impl
private def toImpl (lane : OwnerLane) : Impl := (spec).toImpl lane

/-- Whether two owner-lane observations name the same executor and worker index. -/
def same (a b : OwnerLane) : Bool :=
  let left := toImpl a
  let right := toImpl b
  LeanIn.Sched.Executor.OwnerToken.same left.token right.token && left.worker == right.worker

/-- Observe the caller's current owner lane through `Task.Async.currentOwnerLane?`. An unpinned
or synthetic context reports `none`. -/
def ofCurrent? : LeanIn.Task.EAsync DriverError (Option OwnerLane) :=
  LeanIn.Task.EAsync.ofAsync do
    match ← LeanIn.Task.Async.currentOwnerLane? with
    | some (token, worker) => pure (some (ofImpl { token := token, worker := worker }))
    | none => pure none

end OwnerLane

/-- Bounds for one owner-lane turn. Excess events remain pending for the next turn, response
actions beyond `maxActionsPerTurn` are deferred with cause `.capacity`, and at most
`maxActionsPerTurn` actions are attempted against the engine in one turn. Effective event,
packet, and action caps are each clamped to at least 1 (`Nat.max 1`; a configured `0` is
treated as `1`) so pending work always makes bounded progress and zero caps cannot stall or
busy-spin the owner actor; positive bounds are unchanged. -/
structure TurnConfig where
  maxEventsPerTurn : Nat := 64
  maxPacketsPerTurn : Nat := 16
  maxActionsPerTurn : Nat := 64
  deriving Repr, DecidableEq, BEq

/-- One explicit input event delivered in a bounded turn batch. Timer expiry carries its explicit
`now`; stream events report accepted streams, data with FIN, reset and stop-sending codes, and
connection status. -/
inductive TurnEvent where
  | packet (bytes : Quic.Bytes)
  | timerExpired (now : Quic.Time)
  | streamAccepted (sid : Quic.StreamId)
  | streamData (sid : Quic.StreamId) (bytes : Quic.Bytes) (fin : Bool)
  | streamReset (sid : Quic.StreamId) (code : Nat)
  | streamStopped (sid : Quic.StreamId) (code : Nat)
  | connectionStatus (status : Quic.Connection.Engine.Status)
  deriving Repr, DecidableEq, BEq

/-- One stream action returned by the turn hook for same-turn application to the engine. `write`
carries an optional FIN and flush request; `close` distinguishes an application close request
(`application = true`) from a transport close request. -/
inductive TurnAction where
  | openStream (kind : Quic.StreamType)
  | write (sid : Quic.StreamId) (data : Quic.Bytes) (fin : Bool) (flush : Bool)
  | flush (sid : Quic.StreamId)
  | resetStream (sid : Quic.StreamId) (code : Nat)
  | stopSending (sid : Quic.StreamId) (code : Nat)
  | close (application : Bool) (code : Nat) (reason : Quic.Bytes)
  deriving Repr, DecidableEq, BEq

/-- Why a returned stream action could not be applied in the current turn: stream or connection
flow-control credit, bounded buffer capacity, or a closed stream or connection. -/
inductive DeferCause where
  | flowControl
  | capacity
  | closed
  deriving Repr, DecidableEq, BEq

/-- One stream action that was not applied in the turn it was returned and its typed cause,
reported in the next turn's `TurnBatch.deferred` and retried on later turns. -/
structure DeferredOutcome where
  action : TurnAction
  cause : DeferCause
  deriving Repr, DecidableEq, BEq

/-- Bounded input handed to the turn hook for one non-idle owner-lane turn, including the opaque
owner-lane identity, explicit `now`, the bounded event batch, and the pending deferred outcomes
from earlier turns. -/
structure TurnBatch where
  ownerLane : OwnerLane
  now : Quic.Time
  events : List TurnEvent
  deferred : List DeferredOutcome

/-- Response returned by the turn hook: stream actions to apply in the same turn where credit
and buffers allow. -/
structure TurnResponse where
  actions : List TurnAction := []
  deriving Repr, DecidableEq, BEq

/-- Synchronous pure turn hook invoked once per non-idle owner-lane turn. It receives plain data
and the opaque owner-lane identity only, never a session handle. -/
abbrev TurnHook := TurnBatch → TurnResponse

/-- Options for one client session: the optional synchronous turn hook, the per-turn bounds, and
an optional `SharedWake` whose strict registration target supplies the owner wake route when
present. -/
structure SessionOptions where
  hook : Option TurnHook := none
  turnConfig : TurnConfig := {}
  ownerWake : Option LeanIn.Runtime.SharedWake := none

/-- Read-only snapshot of owner-lane turn and carrier counters published by the session. It
carries no identity token, no mutable state, and no private session handle. -/
structure TurnObservation where
  ownerTurns : Nat := 0
  hookInvocations : Nat := 0
  udpReceivesStarted : Nat := 0
  udpReceiveRetained : Bool := false
  batchEventsHighWater : Nat := 0
  batchPacketsHighWater : Nat := 0
  batchActionsHighWater : Nat := 0
  deferredPending : Nat := 0
  deferredApplied : Nat := 0
  deriving Repr, DecidableEq, BEq

/-- Result of attempting to apply one stream action to the engine during a turn: applied with
the engine actions it produced, or deferred with its typed cause. -/
inductive TurnApplication where
  | applied (engineActions : List Quic.Connection.Engine.Action)
  | deferred (cause : DeferCause)
  deriving Repr, DecidableEq, BEq

/-- Pure action-application capability supplied to the deterministic step seam. The owner actor
binds it to the current engine/stream credit and buffer state; contracts may supply a
deterministic stand-in. -/
abbrev TurnApply := TurnAction → TurnApplication

namespace TurnApply

/-- Apply every stream action, producing no engine actions. -/
def acceptAll : TurnApply := fun _ => .applied []

/-- Defer every stream action with the given cause. -/
def refuse (cause : DeferCause) : TurnApply := fun _ => .deferred cause

end TurnApply

namespace TurnState

private structure Impl where
  pendingEvents : List TurnEvent := []
  pendingDeferred : List DeferredOutcome := []
  turns : Nat := 0
  hookInvocations : Nat := 0
  deferredAppliedTotal : Nat := 0
  highEvents : Nat := 0
  highPackets : Nat := 0
  highActions : Nat := 0

private structure Spec where
  ty : Type
  ofImpl : Impl → ty
  toImpl : ty → Impl

private def specImpl : Spec where
  ty := Impl
  ofImpl := id
  toImpl := id

private opaque spec : Spec := specImpl

end TurnState

/-- Opaque carried state of the deterministic turn seam: events pending beyond the per-turn
bounds, deferred actions awaiting credit or capacity, and read-only turn counters. Session code
threads this value through `step`. -/
def TurnState : Type := (TurnState.spec).ty

namespace TurnState

private def ofImpl (impl : Impl) : TurnState := (spec).ofImpl impl
private def toImpl (state : TurnState) : Impl := (spec).toImpl state

/-- An empty turn state: no pending events, no deferred actions, zero counters. -/
def empty : TurnState := ofImpl {}

/-- The current read-only turn counters of a state, with the carrier-only UDP fields left at
their defaults for the session to merge when publishing `TurnObservation`. -/
def observation (state : TurnState) : TurnObservation :=
  let impl := toImpl state
  { ownerTurns := impl.turns
    hookInvocations := impl.hookInvocations
    batchEventsHighWater := impl.highEvents
    batchPacketsHighWater := impl.highPackets
    batchActionsHighWater := impl.highActions
    deferredPending := impl.pendingDeferred.length
    deferredApplied := impl.deferredAppliedTotal }

end TurnState

/-- Deterministic output of one turn from `step`. For an idle turn `batch`, `response`, and
`hookInvoked` are absent/false and no action is attempted. For a non-idle turn `batch` is the
bounded batch of that turn, `response` is the hook's response when a hook is configured,
`applied` lists stream actions applied this turn (including retried deferred actions),
`deferredApplied` is the subset retried from earlier deferrals, `deferred` lists actions newly
deferred this turn, `pendingDeferred` is everything still pending for the next turn,
`engineActions` is the engine action output produced by applied stream actions, and
`pendingEvents` counts events left pending beyond the per-turn bounds. -/
structure StepOutput where
  batch : Option TurnBatch := none
  response : Option TurnResponse := none
  hookInvoked : Bool := false
  applied : List TurnAction := []
  deferredApplied : List TurnAction := []
  deferred : List DeferredOutcome := []
  pendingDeferred : List DeferredOutcome := []
  engineActions : List Quic.Connection.Engine.Action := []
  pendingEvents : Nat := 0
  observation : TurnObservation := {}

private def isPacketEvent : TurnEvent → Bool
  | .packet _ => true
  | _ => false

private def countPackets (events : List TurnEvent) : Nat :=
  events.foldl (fun count event => if isPacketEvent event then count + 1 else count) 0

private def takeBatchGo (maxEvents maxPackets : Nat) (events : List TurnEvent)
    (takenRev : List TurnEvent) (eventCount packetCount : Nat) :
    List TurnEvent × List TurnEvent :=
  match events with
  | [] => (takenRev.reverse, [])
  | event :: rest =>
      if eventCount >= maxEvents then
        (takenRev.reverse, event :: rest)
      else if isPacketEvent event && packetCount >= maxPackets then
        (takenRev.reverse, event :: rest)
      else
        let nextPackets := if isPacketEvent event then packetCount + 1 else packetCount
        takeBatchGo maxEvents maxPackets rest (event :: takenRev) (eventCount + 1)
          nextPackets

private structure ActionRun where
  applied : List TurnAction := []
  deferredApplied : List TurnAction := []
  newlyDeferred : List DeferredOutcome := []
  remainingPending : List DeferredOutcome := []
  engineActions : List Quic.Connection.Engine.Action := []
  attempted : Nat := 0

private def runPendingM {m : Type → Type} [Monad m]
    (applyAction : TurnAction → m TurnApplication) (budget : Nat)
    (pending : List DeferredOutcome) (run : ActionRun) : m (ActionRun × Nat) :=
  match pending with
  | [] => pure (run, budget)
  | outcome :: rest =>
      if budget == 0 then
        pure ({ run with remainingPending := run.remainingPending ++ (outcome :: rest) }, 0)
      else
        applyAction outcome.action >>= fun result =>
          match result with
          | .applied actions =>
              let next : ActionRun :=
                { run with
                    applied := run.applied ++ [outcome.action]
                    deferredApplied := run.deferredApplied ++ [outcome.action]
                    engineActions := run.engineActions ++ actions
                    attempted := run.attempted + 1 }
              runPendingM applyAction (budget - 1) rest next
          | .deferred cause =>
              let next : ActionRun :=
                { run with
                    remainingPending :=
                      run.remainingPending ++ [{ action := outcome.action, cause := cause }]
                    attempted := run.attempted + 1 }
              runPendingM applyAction (budget - 1) rest next

private def runNewM {m : Type → Type} [Monad m]
    (applyAction : TurnAction → m TurnApplication) (budget : Nat)
    (actions : List TurnAction) (run : ActionRun) : m (ActionRun × Nat) :=
  match actions with
  | [] => pure (run, budget)
  | action :: rest =>
      if budget == 0 then
        let outcome : DeferredOutcome := { action := action, cause := .capacity }
        let next : ActionRun :=
          { run with
              newlyDeferred := run.newlyDeferred ++ [outcome]
              remainingPending := run.remainingPending ++ [outcome] }
        runNewM applyAction 0 rest next
      else
        applyAction action >>= fun result =>
          match result with
          | .applied engineActions =>
              let next : ActionRun :=
                { run with
                    applied := run.applied ++ [action]
                    engineActions := run.engineActions ++ engineActions
                    attempted := run.attempted + 1 }
              runNewM applyAction (budget - 1) rest next
          | .deferred cause =>
              let outcome : DeferredOutcome := { action := action, cause := cause }
              let next : ActionRun :=
                { run with
                    newlyDeferred := run.newlyDeferred ++ [outcome]
                    remainingPending := run.remainingPending ++ [outcome]
                    attempted := run.attempted + 1 }
              runNewM applyAction (budget - 1) rest next

/-- Run one owner-lane turn over an arbitrary effect monad `m`, using the same bounded batch,
hook invocation, attempt order, capacity budget, deferral, and counters as `step`. Effective
event, packet, and action caps are each clamped to at least 1 (`Nat.max 1`; a configured `0` is
treated as `1`) so pending work always makes bounded progress and zero caps cannot stall or
busy-spin the owner actor; positive bounds are unchanged. The action application callback is
invoked sequentially for pending deferred actions and the hook's returned actions, in order,
receiving each action once so it can thread live engine state between actions and report
applied engine actions or a typed deferral cause. -/
def stepWith {m : Type → Type} [Monad m] (state : TurnState) (config : TurnConfig)
    (hook : Option TurnHook) (ownerLane : OwnerLane) (now : Quic.Time)
    (events : List TurnEvent) (applyAction : TurnAction → m TurnApplication) :
    m (TurnState × StepOutput) :=
  let impl := TurnState.toImpl state
  let maxEvents := Nat.max 1 config.maxEventsPerTurn
  let maxPackets := Nat.max 1 config.maxPacketsPerTurn
  let maxActions := Nat.max 1 config.maxActionsPerTurn
  let combined := impl.pendingEvents ++ events
  let (batchEvents, restEvents) :=
    takeBatchGo maxEvents maxPackets combined [] 0 0
  if batchEvents.isEmpty then
    let next : TurnState.Impl := { impl with pendingEvents := restEvents }
    let nextState : TurnState := TurnState.ofImpl next
    pure
      (nextState,
        { batch := none
          response := none
          hookInvoked := false
          pendingDeferred := impl.pendingDeferred
          pendingEvents := restEvents.length
          observation := TurnState.observation nextState })
  else
    let batch : TurnBatch :=
      { ownerLane := ownerLane
        now := now
        events := batchEvents
        deferred := impl.pendingDeferred }
    let response? : Option TurnResponse :=
      match hook with
      | some hook => some (hook batch)
      | none => none
    let returnedActions : List TurnAction :=
      match response? with
      | some response => response.actions
      | none => []
    let run0 : ActionRun := {}
    let hookInvoked := hook.isSome
    do
      let (run1, budget1) ←
        runPendingM applyAction maxActions impl.pendingDeferred run0
      let (run2, _budget2) ← runNewM applyAction budget1 returnedActions run1
      let next : TurnState.Impl :=
        { impl with
            pendingEvents := restEvents
            pendingDeferred := run2.remainingPending
            turns := impl.turns + 1
            hookInvocations := impl.hookInvocations + if hookInvoked then 1 else 0
            deferredAppliedTotal := impl.deferredAppliedTotal + run2.deferredApplied.length
            highEvents := max impl.highEvents batchEvents.length
            highPackets := max impl.highPackets (countPackets batchEvents)
            highActions := max impl.highActions run2.attempted }
      let nextState : TurnState := TurnState.ofImpl next
      pure
        (nextState,
          { batch := some batch
            response := response?
            hookInvoked := hookInvoked
            applied := run2.applied
            deferredApplied := run2.deferredApplied
            deferred := run2.newlyDeferred
            pendingDeferred := run2.remainingPending
            engineActions := run2.engineActions
            pendingEvents := restEvents.length
            observation := TurnState.observation nextState })

/-- Run one deterministic owner-lane turn over explicit `events`, `now`, owner lane, and pure
action-application capability. No clock read, socket operation, or timer arm occurs. Effective
event, packet, and action caps are each clamped to at least 1 (`Nat.max 1`; a configured `0` is
treated as `1`) so pending work always makes bounded progress and zero caps cannot stall or
busy-spin the owner actor; positive bounds are unchanged. Pending events precede new events in
FIFO order and are bounded by `maxEventsPerTurn` and `maxPacketsPerTurn`; excess events remain
pending for the next turn. When no event is available the turn is idle: no hook is invoked and
no action is attempted. Otherwise the configured hook is invoked once with the bounded
`TurnBatch` (including pending deferred outcomes), then pending deferred actions and the hook's
returned actions are applied up to `maxActionsPerTurn` attempts; blocked or over-budget actions
are deferred and reported next turn. -/
def step (state : TurnState) (config : TurnConfig) (hook : Option TurnHook)
    (ownerLane : OwnerLane) (now : Quic.Time) (events : List TurnEvent)
    (applyAction : TurnApply) : TurnState × StepOutput :=
  Id.run (stepWith state config hook ownerLane now events (fun action => applyAction action))

end QuicDriver
