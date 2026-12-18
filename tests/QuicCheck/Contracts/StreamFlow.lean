import Quic
import QuicCheck.Check

/-!
# Behavior contracts for `Quic.Stream.Flow`

Public-API contract scenarios for RFC 9000 §4 flow-control accounting:
(1) accepted advances within or exactly at the per-stream and connection limits update the table
and total exactly, offsets above either limit refuse with `.flowControlExceeded`, and refusals
leave the table unchanged, with valid controls in the same runs;
(2) retransmitted, overlapping, same and lower offsets charge nothing and leave the table
unchanged, while a positive increase charges exactly the delta, including chained repeat-then-
extend cases at a full connection limit;
(3) advancing multiple streams on shared tables updates the target stream's highest offset and
the connection total by its increase alone, preserves every other stream, keeps stream keys
unique, and succeeds on valid multi-stream controls.
-/

namespace QuicCheck
namespace Contracts
namespace StreamFlow

open Quic
open QuicCheck

private def sid (value : Nat) (hv : value < 2 ^ 62) : StreamId := ⟨value, hv⟩

private def s0 : StreamId := sid 0 (by decide)
private def s1 : StreamId := sid 1 (by decide)
private def s2 : StreamId := sid 2 (by decide)
private def s4 : StreamId := sid 4 (by decide)

private def table (maxData : Nat) (offsets : List (StreamId × Nat)) : FlowTable :=
  { maxData, offsets }

private def okTable (t : FlowTable) : Except StreamError FlowTable := .ok t

private def errFlow : Except StreamError FlowTable := .error .flowControlExceeded

private def advanceTwice (t : FlowTable) (id1 : StreamId) (off1 lim1 : Nat)
    (id2 : StreamId) (off2 lim2 : Nat) : Except StreamError FlowTable :=
  match FlowTable.advance t id1 off1 lim1 with
  | .ok t1 => FlowTable.advance t1 id2 off2 lim2
  | .error e => .error e

private def advanceSameTwice (t : FlowTable) (id : StreamId) (off1 lim1 off2 lim2 : Nat) :
    Except StreamError FlowTable :=
  advanceTwice t id off1 lim1 id off2 lim2

private def observeResult (label : String) (result : Except StreamError FlowTable)
    (id : StreamId) (expectedTable : FlowTable)
    (expectedHighest expectedTotal : Nat) : List CheckCase :=
  match result with
  | .error _ =>
      [ { label := s!"{label}/ok"
          passed := false
          detail := "expected ok, observed error" } ]
  | .ok t' =>
      [ checkEq s!"{label}/table" expectedTable t'
      , checkEq s!"{label}/highest" expectedHighest (FlowTable.highest t' id)
      , checkEq s!"{label}/total" expectedTotal (FlowTable.total t')
      , checkBool s!"{label}/well-formed" (decide (FlowTable.WellFormed t'))
      ]

private def observeAdvance (label : String) (t : FlowTable) (id : StreamId)
    (newOffset streamLimit : Nat) (expectedTable : FlowTable)
    (expectedHighest expectedTotal : Nat) : List CheckCase :=
  observeResult label (FlowTable.advance t id newOffset streamLimit) id expectedTable
    expectedHighest expectedTotal

private def observeMultiStream (label : String) (t : FlowTable) (id : StreamId)
    (newOffset streamLimit : Nat) (expectedTable : FlowTable)
    (expectedHighest expectedTotal : Nat) (preserved : List (StreamId × Nat)) :
    List CheckCase :=
  match FlowTable.advance t id newOffset streamLimit with
  | .error _ =>
      [ { label := s!"{label}/ok"
          passed := false
          detail := "expected ok, observed error" } ]
  | .ok t' =>
      observeResult label (.ok t') id expectedTable expectedHighest expectedTotal
        ++ preserved.map (fun p =>
            checkEq s!"{label}/preserved-{p.1.value}" p.2 (FlowTable.highest t' p.1))

/-- Scenario 1: per-stream and connection limit accounting.

Advances below and exactly at `streamLimit` and `maxData` are accepted with the exact resulting
table and total; an offset above either limit refuses with `.flowControlExceeded`; already-
recorded streams charge only their increase against `maxData`; valid controls succeed in the
same run.
-/
def limitCases : List CheckCase :=
  let empty := table 100 []
  let tightConn := table 10 []
  [ -- Per-stream limit: below, at, above on an empty table.
    checkEq "stream/below-limit" (okTable (table 100 [(s0, 4)]))
      (FlowTable.advance empty s0 4 5)
  , checkEq "stream/at-limit" (okTable (table 100 [(s0, 5)]))
      (FlowTable.advance empty s0 5 5)
  , checkEq "stream/above-limit" errFlow
      (FlowTable.advance empty s0 6 5)
  , checkEq "stream/zero-limit-zero-offset" (okTable (table 100 []))
      (FlowTable.advance empty s0 0 0)
  -- Connection limit: below, at, above independent of a generous stream limit.
  , checkEq "conn/below-limit" (okTable (table 10 [(s0, 9)]))
      (FlowTable.advance tightConn s0 9 100)
  , checkEq "conn/at-limit" (okTable (table 10 [(s0, 10)]))
      (FlowTable.advance tightConn s0 10 100)
  , checkEq "conn/above-limit" errFlow
      (FlowTable.advance tightConn s0 11 100)
  -- Exactly at both limits simultaneously.
  , checkEq "both/at-limits" (okTable (table 10 [(s0, 10)]))
      (FlowTable.advance tightConn s0 10 10)
  -- Already-recorded stream: connection charges only the increase.
  , checkEq "recorded/increase-within-conn" (okTable (table 10 [(s0, 8)]))
      (FlowTable.advance (table 10 [(s0, 6)]) s0 8 10)
  , checkEq "recorded/increase-exceeds-conn" errFlow
      (FlowTable.advance (table 9 [(s0, 6)]) s0 10 10)
  , checkEq "recorded/increase-at-conn" (okTable (table 9 [(s0, 9)]))
      (FlowTable.advance (table 9 [(s0, 6)]) s0 9 10)
  , checkEq "recorded/new-stream-charges-full-offset" (okTable (table 10 [(s0, 6), (s1, 4)]))
      (FlowTable.advance (table 10 [(s0, 6)]) s1 4 4)
  , checkEq "recorded/new-stream-exceeds-conn" errFlow
      (FlowTable.advance (table 10 [(s0, 6)]) s1 5 5)
  , checkEq "recorded/second-stream-increase-exceeds-conn" errFlow
      (FlowTable.advance (table 10 [(s0, 6), (s1, 2)]) s0 9 9)
  , checkEq "recorded/second-stream-increase-at-conn" (okTable (table 10 [(s0, 8), (s1, 2)]))
      (FlowTable.advance (table 10 [(s0, 6), (s1, 2)]) s0 8 8)
  , checkEq "recorded/increase-above-stream-limit" errFlow
      (FlowTable.advance (table 10 [(s0, 6)]) s0 7 6)
  -- Refusal leaves the original table usable and unchanged for a valid control.
  , checkEq "control/refused-state-reusable" (okTable (table 10 [(s0, 6)]))
      (FlowTable.advance (table 10 [(s0, 6)]) s0 6 6)
  -- Valid control in the same run: a fresh table accepts at its limits.
  , checkEq "control/exact-limits-accepted" (okTable (table 20 [(s1, 20)]))
      (FlowTable.advance (table 20 []) s1 20 20)
  ]
  ++ observeAdvance "observe/empty" empty s0 0 0 (table 100 []) 0 0
  ++ observeAdvance "observe/stream-below-limit" empty s0 4 5 (table 100 [(s0, 4)]) 4 4
  ++ observeAdvance "observe/recorded-increase" (table 10 [(s0, 6)]) s0 8 10
       (table 10 [(s0, 8)]) 8 8
  ++ observeAdvance "control/observe-at-limits" tightConn s0 10 10 (table 10 [(s0, 10)]) 10 10

/-- Scenario 2: retransmission, overlap and zero-delta accounting.

Same, lower and overlapping offsets on a recorded stream succeed with the table unchanged and
charge nothing, including at a full connection limit; chained repeat-then-extend charges only
the positive increase, while a positive-delta control records the new offset and total.
-/
def zeroDeltaCases : List CheckCase :=
  let recorded := table 100 [(s0, 10)]
  let fullTable := table 10 [(s0, 10)]
  let nearFull := table 15 [(s0, 10)]
  [ -- Non-increasing offsets leave the table exactly unchanged.
    checkEq "retransmission/same-offset" (okTable recorded)
      (FlowTable.advance recorded s0 10 10)
  , checkEq "retransmission/same-offset-generous-limit" (okTable recorded)
      (FlowTable.advance recorded s0 10 100)
  , checkEq "retransmission/lower-offset" (okTable recorded)
      (FlowTable.advance recorded s0 4 10)
  , checkEq "retransmission/zero-offset" (okTable recorded)
      (FlowTable.advance recorded s0 0 10)
  , checkEq "retransmission/overlapping-lower-at-full-conn" (okTable fullTable)
      (FlowTable.advance fullTable s0 5 10)
  , checkEq "retransmission/same-offset-at-full-conn" (okTable fullTable)
      (FlowTable.advance fullTable s0 10 10)
  , checkEq "retransmission/zero-offset-at-full-conn" (okTable fullTable)
      (FlowTable.advance fullTable s0 0 10)
  -- Zero delta on an empty table does not record a stream entry.
  , checkEq "zero-delta/empty-table-not-recorded" (okTable (table 10 []))
      (FlowTable.advance (table 10 []) s0 0 0)
  -- A positive increase beyond connection maxData through only the delta still refuses.
  , checkEq "positive-delta/above-conn-refused" errFlow
      (FlowTable.advance fullTable s0 11 100)
  , checkEq "chained/repeat-then-exceed-conn" errFlow
      (advanceSameTwice nearFull s0 10 100 16 100)
  , -- Lower offset then valid extension charges from the recorded highest offset.
    checkEq "chained/overlap-then-extend" (okTable (table 100 [(s0, 14)]))
      (advanceSameTwice recorded s0 3 20 14 20)
  -- Valid positive-delta controls charge exactly the increase.
  , checkEq "control/fresh-stream-positive-offset" (okTable (table 100 [(s0, 10), (s1, 3)]))
      (FlowTable.advance recorded s1 3 10)
  -- Valid control in the same run: a repeat followed by a valid extend.
  , checkEq "control/repeat-then-valid-extend" (okTable (table 100 [(s0, 12)]))
      (advanceSameTwice recorded s0 9 100 12 100)
  ]
  ++ observeAdvance "retransmission/same-offset-observe" recorded s0 10 100
       recorded 10 10
  ++ observeAdvance "retransmission/lower-offset-observe" recorded s0 4 10
       recorded 10 10
  ++ observeResult "chained/repeat-then-extend-at-conn"
       (advanceSameTwice nearFull s0 10 100 15 100) s0
       (table 15 [(s0, 15)]) 15 15
  ++ observeAdvance "control/positive-increase" recorded s0 16 20
       (table 100 [(s0, 16)]) 16 16

/-- Scenario 3: multi-stream preservation.

Advancing one stream on a shared table updates only its highest offset and adds only its
increase to the connection total, keeps every other stream's offset intact, preserves unique
stream keys, and supports valid multi-stream controls.
-/
def multiStreamCases : List CheckCase :=
  let shared := table 100 [(s0, 5), (s1, 7), (s2, 3)]
  let nearConn := table 20 [(s0, 5), (s1, 7), (s2, 3)]
  [ -- Existing totals count against the connection limit when another stream advances.
    checkEq "conn/multi-stream-refuses-over-total" errFlow
      (FlowTable.advance nearConn s2 9 9)
  -- Zero delta preserves a shared table unchanged.
  , checkEq "control/zero-delta-preserves-multi-stream" (okTable nearConn)
      (FlowTable.advance nearConn s1 3 10)
  ]
  ++ observeMultiStream "preserve/update-middle-stream" shared s1 10 20
       (table 100 [(s0, 5), (s1, 10), (s2, 3)]) 10 18 [(s0, 5), (s2, 3)]
  ++ observeMultiStream "preserve/append-new-stream" shared s4 4 10
       (table 100 [(s0, 5), (s1, 7), (s2, 3), (s4, 4)]) 4 19
       [(s0, 5), (s1, 7), (s2, 3)]
  ++ observeMultiStream "preserve/update-first-stream" shared s0 8 10
       (table 100 [(s0, 8), (s1, 7), (s2, 3)]) 8 18 [(s1, 7), (s2, 3)]
  ++ observeMultiStream "conn/multi-stream-accepts-at-total" nearConn s2 5 5
       (table 20 [(s0, 5), (s1, 7), (s2, 5)]) 5 17 [(s0, 5), (s1, 7)]
  ++ observeMultiStream "control/shared-table-fresh-stream" nearConn s4 5 5
       (table 20 [(s0, 5), (s1, 7), (s2, 3), (s4, 5)]) 5 20
       [(s0, 5), (s1, 7), (s2, 3)]
  ++ observeResult "chained/two-streams" (advanceTwice shared s0 8 10 s1 11 20) s1
       (table 100 [(s0, 8), (s1, 11), (s2, 3)]) 11 22

def groups : List CheckGroup :=
  [ { name := "contract/streamflow/limits", cases := limitCases }
  , { name := "contract/streamflow/zero-delta", cases := zeroDeltaCases }
  , { name := "contract/streamflow/multi-stream", cases := multiStreamCases }
  ]

end StreamFlow
end Contracts
end QuicCheck
