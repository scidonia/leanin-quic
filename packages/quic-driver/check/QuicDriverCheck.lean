/-!
# Minimal check harness

A `CheckCase` is one labelled assertion with an optional expected/observed detail. An
`IOCheckCase` is the same for an action that observes the result of an effectful operation.
A `CheckGroup` bundles related pure and effectful cases, and `runGroups` prints one line per
group plus every failing label with its expected and observed values. The executable exits
nonzero when any case fails.
-/

namespace QuicDriverCheck

instance [BEq α] [BEq β] : BEq (Except α β) where
  beq a b :=
    match a, b with
    | .ok x, .ok y => x == y
    | .error x, .error y => x == y
    | _, _ => false

structure CheckCase where
  label : String
  passed : Bool
  detail : String
  deriving Repr

/-- A labelled effectful assertion. The action returns `.ok ()` when the case passes and
`.error detail` with an expected/observed description when it fails. -/
structure IOCheckCase where
  label : String
  action : IO (Except String Unit)

structure CheckGroup where
  name : String
  cases : List CheckCase
  ioCases : List IOCheckCase := []

/-- Check a boolean condition; prints a failure detail when it is false. -/
def checkBool (label : String) (condition : Bool) : CheckCase :=
  { label := label
    passed := condition
    detail := if condition then "" else "expected true, observed false" }

/-- Check equality with the expected and observed values reported on failure. -/
def checkEq [BEq α] [Repr α] (label : String) (expected observed : α) : CheckCase :=
  if expected == observed then
    { label := label, passed := true, detail := "" }
  else
    { label := label
      passed := false
      detail := s!"expected {reprStr expected}, observed {reprStr observed}" }

/-- Build an effectful check case from an action returning `.ok ()` or `.error detail`. -/
def checkIO (label : String) (action : IO (Except String Unit)) : IOCheckCase :=
  { label := label, action := action }

/-- Run every group, printing failures and a summary. Returns true only if all cases pass. -/
def runGroups (groups : List CheckGroup) : IO Bool := do
  let mut total := 0
  let mut failures := 0
  for group in groups do
    let mut groupFailures := 0
    for c in group.cases do
      total := total + 1
      if c.passed then
        pure ()
      else
        failures := failures + 1
        groupFailures := groupFailures + 1
        IO.println s!"FAIL {group.name}/{c.label}: {c.detail}"
    for c in group.ioCases do
      total := total + 1
      match ← c.action with
      | .ok () => pure ()
      | .error detail =>
          failures := failures + 1
          groupFailures := groupFailures + 1
          IO.println s!"FAIL {group.name}/{c.label}: {detail}"
    let count := group.cases.length + group.ioCases.length
    if groupFailures == 0 then
      IO.println s!"ok   {group.name} ({count} cases)"
    else
      IO.println s!"FAIL {group.name} ({groupFailures}/{count} cases failed)"
  if failures == 0 then
    IO.println s!"all checks passed ({total} cases)"
    pure true
  else
    IO.println s!"{failures} of {total} checks failed"
    pure false

end QuicDriverCheck
