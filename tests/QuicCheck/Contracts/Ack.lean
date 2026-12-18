import Quic
import QuicCheck.Check

/-!
# Behavior contracts for `Quic.Ack`

Public-API contract scenarios for receiver ACK range maintenance, ACK delay scaling and
RFC 9000 §19.3.1 frame-field generation, ACK field decoding with typed refusals, and
frame-field/decode round-trips. All `Time` inputs are explicit nanoseconds; ACK delay raw
fields are in units of `2^exp` microseconds and decoded/microsecond delays are microseconds,
with elapsed nanoseconds floor-converted to whole microseconds before scaling. Valid controls
accompany the boundaries and refusals in the same groups.
-/

namespace QuicCheck
namespace Contracts
namespace Ack

open Quic
open QuicCheck

private def state (ranges : List PacketRange) (largest : Option Nat) (time : Option Time)
    (exp : Nat) : AckRanges :=
  { ranges, largestReceived := largest, largestReceivedTime := time, ackDelayExponent := exp }

private def observeState (label : String) (expected : AckRanges) (actual : AckRanges)
    (present absent : List Nat) : List CheckCase :=
  [ checkEq s!"{label}/state" expected actual
  , checkBool s!"{label}/well-formed" (decide (AckRanges.WellFormed actual))
  ]
  ++ present.map (fun pn =>
      checkBool s!"{label}/contains-{pn}" (decide (AckRanges.contains actual pn)))
  ++ absent.map (fun pn =>
      checkBool s!"{label}/absent-{pn}" (decide (¬ AckRanges.contains actual pn)))

private def decodeOk (ack : ReceivedAck) : Except AckError ReceivedAck := .ok ack

private def decodeErr (e : AckError) : Except AckError ReceivedAck := .error e

/-- Scenario 1: ACK range maintenance.

Receiving an out-of-order, duplicate, contiguous, overlapping or bridging packet number keeps
the canonical descending non-adjacent range list, preserves every previously recorded packet
number, adds exactly the new one, and updates `largestReceived`/`largestReceivedTime` only for
a larger or absent packet.
-/
def rangeCases : List CheckCase :=
  let empty3 := AckRanges.empty 3
  let one5 := state [{ low := 5, high := 5 }] (some 5) (some 100) 3
  let disjoint := state [{ low := 5, high := 5 }, { low := 3, high := 3 }]
    (some 5) (some 100) 3
  let overlapPre := state [{ low := 12, high := 12 }, { low := 10, high := 10 }]
    (some 12) (some 20) 3
  let bridgePre := state [{ low := 7, high := 7 }, { low := 5, high := 5 }]
    (some 7) (some 20) 3
  let gapPre := state [{ low := 10, high := 12 }, { low := 5, high := 6 }]
    (some 12) (some 1000) 3
  [ checkEq "empty/state" (state [] none none 3) empty3
  , checkEq "empty/exponent-zero" (state [] none none 0) (AckRanges.empty 0)
  , checkBool "empty/well-formed" (decide (AckRanges.WellFormed empty3))
  ]
  ++ observeState "fresh/first" one5 (AckRanges.receive empty3 5 100) [5] [4, 6]
  ++ observeState "out-of-order/below" disjoint (AckRanges.receive one5 3 200)
      [5, 3] [2, 4, 6]
  ++ observeState "duplicate/lower" disjoint (AckRanges.receive disjoint 3 250)
      [5, 3] [4, 6]
  ++ observeState "duplicate/largest" one5 (AckRanges.receive one5 5 300) [5] [4, 6]
  ++ observeState "contiguous/above"
      (state [{ low := 5, high := 6 }] (some 6) (some 300) 3)
      (AckRanges.receive one5 6 300) [5, 6] [4, 7]
  ++ observeState "contiguous/below"
      (state [{ low := 4, high := 5 }] (some 5) (some 100) 3)
      (AckRanges.receive one5 4 400) [4, 5] [3, 6]
  ++ observeState "larger/out-of-order"
      (state [{ low := 8, high := 8 }, { low := 5, high := 5 }] (some 8) (some 200) 3)
      (AckRanges.receive one5 8 200) [5, 8] [6, 7]
  ++ observeState "overlap/fill"
      (state [{ low := 10, high := 12 }] (some 12) (some 20) 3)
      (AckRanges.receive overlapPre 11 30) [10, 11, 12] [9, 13]
  ++ observeState "bridging/merge"
      (state [{ low := 5, high := 7 }] (some 7) (some 20) 3)
      (AckRanges.receive bridgePre 6 40) [5, 6, 7] [4, 8]
  ++ observeState "gap/insert-middle"
      (state [{ low := 10, high := 12 }, { low := 8, high := 8 }, { low := 5, high := 6 }]
        (some 12) (some 1000) 3)
      (AckRanges.receive gapPre 8 2000) [5, 6, 8, 10, 11, 12] [7, 9, 13]
  ++ observeState "exponent/unchanged"
      (state [{ low := 5, high := 5 }] (some 5) (some 100) 0)
      (AckRanges.receive (state [] none none 0) 5 100) [5] [4, 6]

/-- Scenario 2: ACK delay and frame fields.

`Time` and arrival elapsed times are nanoseconds; `ackDelayRaw` is in units of `2^exp`
microseconds and `ackDelayMicros` is microseconds. At explicit `now`, `ackDelayRaw`
floor-converts elapsed nanoseconds to whole microseconds by division by 1000 and then
floor-divides by `2^exp`, `ackDelayMicros` reconstructs `raw * 2^exp` in microseconds, and
`frameFields` emits the largest acknowledged packet, first range length, additional
`(gap, rangeLength)` pairs and raw delay matching the state, with microsecond-floor boundary
controls for exponents 0 and 3 and an empty state producing no fields.
-/
def delayFieldsCases : List CheckCase :=
  let delay3 := state [{ low := 5, high := 5 }] (some 5) (some 1_000_000) 3
  let delay0 := state [{ low := 5, high := 5 }] (some 5) (some 1_000_000) 0
  let single3 := state [{ low := 5, high := 5 }] (some 5) (some 100) 3
  let single0 := state [{ low := 5, high := 6 }] (some 6) (some 100) 0
  let twoRanges := state [{ low := 10, high := 12 }, { low := 5, high := 6 }]
    (some 12) (some 1000) 3
  let threeRanges :=
    state [{ low := 20, high := 22 }, { low := 10, high := 12 }, { low := 5, high := 6 }]
      (some 22) (some 1000) 3
  [ checkEq "empty/raw" 0 (AckRanges.ackDelayRaw (AckRanges.empty 3) 5000)
  , checkEq "empty/micros" 0 (AckRanges.ackDelayMicros (AckRanges.empty 3) 5000)
  , checkEq "empty/frameFields" none (AckRanges.frameFields (AckRanges.empty 3) 5000)
  , checkEq "exp3/elapsed-0/raw" 0 (AckRanges.ackDelayRaw delay3 1_000_000)
  , checkEq "exp3/elapsed-0/micros" 0 (AckRanges.ackDelayMicros delay3 1_000_000)
  , checkEq "exp3/elapsed-7000/raw" 0 (AckRanges.ackDelayRaw delay3 1_007_000)
  , checkEq "exp3/elapsed-7000/micros" 0 (AckRanges.ackDelayMicros delay3 1_007_000)
  , checkEq "exp3/elapsed-7999/raw" 0 (AckRanges.ackDelayRaw delay3 1_007_999)
  , checkEq "exp3/elapsed-7999/micros" 0 (AckRanges.ackDelayMicros delay3 1_007_999)
  , checkEq "exp3/elapsed-8000/raw" 1 (AckRanges.ackDelayRaw delay3 1_008_000)
  , checkEq "exp3/elapsed-8000/micros" 8 (AckRanges.ackDelayMicros delay3 1_008_000)
  , checkEq "exp3/elapsed-80000/raw" 10 (AckRanges.ackDelayRaw delay3 1_080_000)
  , checkEq "exp3/elapsed-80000/micros" 80 (AckRanges.ackDelayMicros delay3 1_080_000)
  , checkEq "exp3/elapsed-87000/raw-floor" 10 (AckRanges.ackDelayRaw delay3 1_087_000)
  , checkEq "exp3/elapsed-87000/micros-floor" 80
      (AckRanges.ackDelayMicros delay3 1_087_000)
  , checkEq "exp3/elapsed-87999/raw-floor" 10 (AckRanges.ackDelayRaw delay3 1_087_999)
  , checkEq "exp3/elapsed-87999/micros-floor" 80 (AckRanges.ackDelayMicros delay3 1_087_999)
  , checkEq "exp3/elapsed-88000/raw" 11 (AckRanges.ackDelayRaw delay3 1_088_000)
  , checkEq "exp3/elapsed-88000/micros" 88 (AckRanges.ackDelayMicros delay3 1_088_000)
  , checkEq "exp0/elapsed-0/raw" 0 (AckRanges.ackDelayRaw delay0 1_000_000)
  , checkEq "exp0/elapsed-0/micros" 0 (AckRanges.ackDelayMicros delay0 1_000_000)
  , checkEq "exp0/elapsed-999/raw" 0 (AckRanges.ackDelayRaw delay0 1_000_999)
  , checkEq "exp0/elapsed-999/micros" 0 (AckRanges.ackDelayMicros delay0 1_000_999)
  , checkEq "exp0/elapsed-80000/raw" 80 (AckRanges.ackDelayRaw delay0 1_080_000)
  , checkEq "exp0/elapsed-80000/micros" 80 (AckRanges.ackDelayMicros delay0 1_080_000)
  , checkEq "exp0/elapsed-87999/raw" 87 (AckRanges.ackDelayRaw delay0 1_087_999)
  , checkEq "exp0/elapsed-87999/micros" 87 (AckRanges.ackDelayMicros delay0 1_087_999)
  , checkEq "frameFields/single-exp3"
      (some { largestAcked := 5, ackDelayRaw := 10, firstAckRange := 0, ranges := [] })
      (AckRanges.frameFields single3 80_100)
  , checkEq "frameFields/single-exp0"
      (some { largestAcked := 6, ackDelayRaw := 80, firstAckRange := 1, ranges := [] })
      (AckRanges.frameFields single0 80_100)
  , checkEq "frameFields/two-ranges"
      (some { largestAcked := 12, ackDelayRaw := 125, firstAckRange := 2,
              ranges := [(2, 1)] })
      (AckRanges.frameFields twoRanges 1_001_000)
  , checkEq "frameFields/three-ranges"
      (some { largestAcked := 22, ackDelayRaw := 125, firstAckRange := 2,
              ranges := [(6, 2), (2, 1)] })
      (AckRanges.frameFields threeRanges 1_001_000)
  ]

/-- Scenario 3: ACK decode and typed refusals.

`decodeAck` accepts valid range encodings and returns canonical inclusive ranges within
`[0, largestAcked]` with the decoded ACK delay in microseconds `ackDelayRaw * 2^exp`. An
exponent above 20 and range underflows return typed `AckError` values, while boundary
encodings and valid controls are accepted in the same group.
-/
def decodeCases : List CheckCase :=
  [ checkEq "valid/minimal-boundary"
      (decodeOk { ranges := [{ low := 0, high := 0 }], ackDelay := 0, largestAcked := 0 })
      (decodeAck 0 0 0 0 [])
  , checkEq "valid/single-exp3"
      (decodeOk { ranges := [{ low := 80, high := 100 }], ackDelay := 80,
                  largestAcked := 100 })
      (decodeAck 3 100 10 20 [])
  , checkEq "valid/multi-range"
      (decodeOk { ranges := [{ low := 80, high := 100 }, { low := 73, high := 76 }]
                  ackDelay := 40, largestAcked := 100 })
      (decodeAck 3 100 5 20 [(2, 3)])
  , checkEq "valid/three-ranges"
      (decodeOk { ranges := [{ low := 20, high := 22 }, { low := 10, high := 12 },
                             { low := 5, high := 6 }]
                  ackDelay := 1000, largestAcked := 22 })
      (decodeAck 3 22 125 2 [(6, 2), (2, 1)])
  , checkEq "valid/exponent-20-boundary"
      (decodeOk { ranges := [{ low := 100, high := 100 }], ackDelay := 1_048_576,
                  largestAcked := 100 })
      (decodeAck 20 100 1 0 [])
  , checkEq "valid/first-range-equal-boundary"
      (decodeOk { ranges := [{ low := 0, high := 100 }], ackDelay := 0,
                  largestAcked := 100 })
      (decodeAck 3 100 0 100 [])
  , checkEq "valid/gap-boundary"
      (decodeOk { ranges := [{ low := 100, high := 100 }, { low := 0, high := 0 }]
                  ackDelay := 0, largestAcked := 100 })
      (decodeAck 3 100 0 0 [(98, 0)])
  , checkEq "valid/length-boundary"
      (decodeOk { ranges := [{ low := 100, high := 100 }, { low := 0, high := 96 }]
                  ackDelay := 0, largestAcked := 100 })
      (decodeAck 3 100 0 0 [(2, 96)])
  , checkEq "refuse/exponent-21" (decodeErr .invalidDelayExponent)
      (decodeAck 21 100 0 0 [])
  , checkEq "refuse/first-range-over" (decodeErr .invalidRange)
      (decodeAck 3 100 0 101 [])
  , checkEq "refuse/gap-underflow" (decodeErr .invalidRange)
      (decodeAck 3 100 0 0 [(99, 0)])
  , checkEq "refuse/gap-underflow-later" (decodeErr .invalidRange)
      (decodeAck 3 100 0 0 [(2, 1), (99, 0)])
  , checkEq "refuse/length-underflow" (decodeErr .invalidRange)
      (decodeAck 3 100 0 0 [(2, 97)])
  , checkEq "refuse/length-underflow-later" (decodeErr .invalidRange)
      (decodeAck 3 100 0 0 [(2, 3), (4, 88)])
  ]

private def roundTrip (label : String) (s : AckRanges) (now : Time) : List CheckCase :=
  match AckRanges.frameFields s now with
  | none =>
      [ { label := s!"{label}/fields"
          passed := false
          detail := "expected ACK frame fields for a non-empty state, observed none" } ]
  | some f =>
      match decodeAck s.ackDelayExponent f.largestAcked f.ackDelayRaw
          f.firstAckRange f.ranges with
      | .error e =>
          [ { label := s!"{label}/decode"
              passed := false
              detail := s!"expected a decoded ACK, observed error {reprStr e}" } ]
      | .ok ack =>
          [ checkEq s!"{label}/ranges" s.ranges ack.ranges
          , checkEq s!"{label}/largestAcked" f.largestAcked ack.largestAcked
          , checkEq s!"{label}/ackDelay"
              (f.ackDelayRaw * 2 ^ s.ackDelayExponent) ack.ackDelay
          ]

/-- Scenario 4: frame-field and decode round-trip.

Decoding the fields emitted by `frameFields` with the state's exponent yields exactly the
state's canonical ranges, the emitted largest acknowledged packet number and the decoded ACK
delay in microseconds `f.ackDelayRaw * 2^exponent`.
-/
def roundTripCases : List CheckCase :=
  roundTrip "single-exp3"
    (state [{ low := 5, high := 5 }] (some 5) (some 100) 3) 80_100
  ++ roundTrip "two-ranges"
    (state [{ low := 10, high := 12 }, { low := 5, high := 6 }] (some 12) (some 1000) 3)
    1_001_000
  ++ roundTrip "three-ranges"
    (state [{ low := 20, high := 22 }, { low := 10, high := 12 }, { low := 5, high := 6 }]
      (some 22) (some 1000) 3) 1_001_000
  ++ roundTrip "single-exp0"
    (state [{ low := 5, high := 6 }] (some 6) (some 100) 0) 80_100

def groups : List CheckGroup :=
  [ { name := "contract/ack/ranges", cases := rangeCases }
  , { name := "contract/ack/delay-fields", cases := delayFieldsCases }
  , { name := "contract/ack/decode", cases := decodeCases }
  , { name := "contract/ack/round-trip", cases := roundTripCases }
  ]

end Ack
end Contracts
end QuicCheck
