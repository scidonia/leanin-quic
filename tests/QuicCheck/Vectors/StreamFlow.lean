import Quic
import QuicCheck.Check

/-!
# Connection and per-stream flow-control check vectors

Check vectors for `Quic.Stream.Flow`: per-stream limit refusals, connection `MAX_DATA` refusals,
retransmitted and overlapping offsets charging nothing, multi-stream accounting that preserves
other streams, zero-delta no-change transitions, and valid controls in the same runs.
-/

namespace QuicCheck
namespace Vectors
namespace StreamFlow

open Quic
open QuicCheck

private def s0 : StreamId := ⟨0, by decide⟩
private def s1 : StreamId := ⟨1, by decide⟩
private def s2 : StreamId := ⟨2, by decide⟩

private def table (maxData : Nat) (offsets : List (StreamId × Nat)) : FlowTable :=
  { maxData, offsets }

private def advanceSummary (t : FlowTable) (sid : StreamId) (newOffset streamLimit : Nat) :
    Option (Nat × List (StreamId × Nat)) :=
  match FlowTable.advance t sid newOffset streamLimit with
  | .ok t' => some (FlowTable.total t', t'.offsets)
  | .error _ => none

private def highestAfter (t : FlowTable) (sid sid' : StreamId) (newOffset streamLimit : Nat) :
    Option Nat :=
  match FlowTable.advance t sid newOffset streamLimit with
  | .ok t' => some (FlowTable.highest t' sid')
  | .error _ => none

/-- Offsets above the per-stream limit refuse with `.flowControlExceeded`; offsets at the limit
are accepted. -/
def streamLimitCases : List CheckCase :=
  [ checkEq "over-limit/empty-table" (.error .flowControlExceeded)
      (FlowTable.advance (table 1000 []) s0 101 100)
  , checkEq "exact-limit/empty-table" (.ok (table 1000 [(s0, 100)]))
      (FlowTable.advance (table 1000 []) s0 100 100)
  , checkEq "over-limit/zero-limit" (.error .flowControlExceeded)
      (FlowTable.advance (table 1000 []) s0 1 0)
  , checkEq "exact-limit/zero-limit-zero-offset" (.ok (table 1000 []))
      (FlowTable.advance (table 1000 []) s0 0 0)
  , checkEq "over-limit/existing-stream" (.error .flowControlExceeded)
      (FlowTable.advance (table 1000 [(s0, 100)]) s0 101 100)
  , checkEq "over-limit/retransmission" (.error .flowControlExceeded)
      (FlowTable.advance (table 1000 [(s0, 100)]) s0 50 40)
  -- Valid controls: a stream can advance within its limit, and a stream at the limit can still
  -- retransmit at the limit.
  , checkEq "control/advance-within-limit" (.ok (table 1000 [(s0, 150)]))
      (FlowTable.advance (table 1000 [(s0, 100)]) s0 150 150)
  , checkEq "control/retransmit-at-limit" (.ok (table 1000 [(s0, 100)]))
      (FlowTable.advance (table 1000 [(s0, 100)]) s0 100 100)
  ]

/-- The connection total may not exceed `maxData` after charging only the stream's increase. -/
def connectionLimitCases : List CheckCase :=
  [ checkEq "exact-total" (.ok (table 100 [(s0, 100)]))
      (FlowTable.advance (table 100 []) s0 100 100)
  , checkEq "over-total" (.error .flowControlExceeded)
      (FlowTable.advance (table 100 []) s0 101 101)
  , checkEq "second-stream-exact-total" (.ok (table 150 [(s0, 100), (s1, 50)]))
      (FlowTable.advance (table 150 [(s0, 100)]) s1 50 50)
  , checkEq "second-stream-over-total" (.error .flowControlExceeded)
      (FlowTable.advance (table 150 [(s0, 100)]) s1 51 51)
  , checkEq "existing-stream-over-total" (.error .flowControlExceeded)
      (FlowTable.advance (table 150 [(s0, 100)]) s0 151 151)
  , checkEq "already-over-limit-zero-delta" (.error .flowControlExceeded)
      (FlowTable.advance (table 50 [(s0, 100)]) s0 100 100)
  -- Valid controls: exact connection limit succeeds, and retransmission at a full table succeeds.
  , checkEq "control/retransmit-at-full-total" (.ok (table 100 [(s0, 100)]))
      (FlowTable.advance (table 100 [(s0, 100)]) s0 100 100)
  , checkEq "control/existing-stream-within-total" (.ok (table 150 [(s0, 150)]))
      (FlowTable.advance (table 150 [(s0, 100)]) s0 150 150)
  ]

/-- Retransmitted or overlapping offsets charge nothing: the table is returned unchanged and the
total never double-counts. -/
def retransmissionCases : List CheckCase :=
  let base := table 1000 [(s0, 100)]
  [ checkEq "same-offset" (.ok base)
      (FlowTable.advance base s0 100 100)
  , checkEq "overlapping-lower-offset" (.ok base)
      (FlowTable.advance base s0 50 100)
  , checkEq "zero-offset" (.ok base)
      (FlowTable.advance base s0 0 0)
  , checkEq "chained-repeat-then-extend" (.ok (table 1000 [(s0, 150)]))
      (match FlowTable.advance base s0 100 100 with
       | .ok t1 =>
           match FlowTable.advance t1 s0 80 100 with
           | .ok t2 => FlowTable.advance t2 s0 150 150
           | .error e => .error e
       | .error e => .error e)
  , checkEq "chained-overlap-no-double-count" (some (100, [(s0, 100)]))
      (match FlowTable.advance (table 1000 []) s0 60 100 with
       | .ok t1 =>
           match FlowTable.advance t1 s0 100 100 with
           | .ok t2 =>
               advanceSummary t2 s0 75 100
           | .error _ => none
       | .error _ => none)
  -- Valid control: a positive increase charges exactly the increase.
  , checkEq "control/positive-delta" (some (120, [(s0, 120)]))
      (advanceSummary base s0 120 200)
  ]

/-- Multiple streams accumulate independently and updates preserve every other stream. -/
def multipleStreamCases : List CheckCase :=
  [ checkEq "insert-second" (.ok (table 300 [(s0, 100), (s1, 50)]))
      (FlowTable.advance (table 300 [(s0, 100)]) s1 50 50)
  , checkEq "update-first-preserves-second" (.ok (table 300 [(s0, 130), (s1, 50)]))
      (FlowTable.advance (table 300 [(s0, 100), (s1, 50)]) s0 130 200)
  , checkEq "update-second-preserves-first" (.ok (table 300 [(s0, 100), (s1, 90)]))
      (FlowTable.advance (table 300 [(s0, 100), (s1, 50)]) s1 90 100)
  , checkEq "preserved-stream-highest" (some 100)
      (highestAfter (table 300 [(s0, 100), (s1, 50)]) s1 s0 90 100)
  , checkEq "updated-stream-highest" (some 90)
      (highestAfter (table 300 [(s0, 100), (s1, 50)]) s1 s1 90 100)
  , checkEq "third-stream-exact-total" (.ok (table 300 [(s0, 100), (s1, 100), (s2, 100)]))
      (FlowTable.advance (table 300 [(s0, 100), (s1, 100)]) s2 100 100)
  , checkEq "third-stream-over-total" (.error .flowControlExceeded)
      (FlowTable.advance (table 300 [(s0, 100), (s1, 100)]) s2 101 101)
  -- Valid control: a fresh stream on an empty table accounts its full offset.
  , checkEq "control/first-stream-total" (some (50, [(s1, 50)]))
      (advanceSummary (table 300 []) s1 50 50)
  ]

/-- Zero-delta advances leave the table structurally unchanged. -/
def zeroDeltaCases : List CheckCase :=
  let base := table 200 [(s0, 70), (s1, 30)]
  [ checkEq "empty-zero-offset" (.ok (table 50 []))
      (FlowTable.advance (table 50 []) s0 0 0)
  , checkEq "same-offset-unchanged" (.ok base)
      (FlowTable.advance base s0 70 70)
  , checkEq "lower-offset-unchanged" (.ok base)
      (FlowTable.advance base s0 30 30)
  , checkEq "full-table-zero-delta" (.ok (table 100 [(s0, 100)]))
      (FlowTable.advance (table 100 [(s0, 100)]) s0 100 200)
  -- Valid control: a positive delta on the full table refuses while zero delta succeeds above.
  , checkEq "control/positive-delta-refused" (.error .flowControlExceeded)
      (FlowTable.advance (table 100 [(s0, 100)]) s0 101 200)
  , checkEq "control/extending-delta" (.ok (table 200 [(s0, 80), (s1, 30)]))
      (FlowTable.advance base s0 80 100)
  ]

def groups : List CheckGroup :=
  [ { name := "streamflow/stream-limit", cases := streamLimitCases }
  , { name := "streamflow/connection-limit", cases := connectionLimitCases }
  , { name := "streamflow/retransmission", cases := retransmissionCases }
  , { name := "streamflow/multiple-streams", cases := multipleStreamCases }
  , { name := "streamflow/zero-delta", cases := zeroDeltaCases }
  ]

end StreamFlow
end Vectors
end QuicCheck
