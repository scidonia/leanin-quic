/-!
# Minimal check harness for `packages/leanin-quic`

A `CheckCase` is one labelled assertion with a failure detail. A `CheckGroup` bundles related
cases, and `runGroups` prints one line per group plus every failing label with its expected and
observed values. The executable exits nonzero when any case fails.
-/

namespace LeaninQuicCheck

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

structure CheckGroup where
  name : String
  cases : List CheckCase
  deriving Repr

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
    let count := group.cases.length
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

end LeaninQuicCheck
