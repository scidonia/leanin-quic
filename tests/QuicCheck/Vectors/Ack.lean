import Quic
import QuicCheck.Check

/-!
# ACK range, delay and frame-field vectors

Hand-derived vectors for ACK range maintenance, ACK delay scaling with exponents 0 and 3, ACK
frame-field encoding, decode round-trips and typed refusals with valid controls in the same run.
All times are explicit `Time` inputs.
-/

namespace QuicCheck
namespace Vectors
namespace Ack

open Quic
open QuicCheck

private def checkState (tag : String) (expectedRanges : List PacketRange)
    (expectedLargest : Option Nat) (expectedTime : Option Time) (expectedExp : Nat)
    (actual : AckRanges) : List CheckCase :=
  [ checkEq s!"{tag}/ranges" expectedRanges actual.ranges
  , checkEq s!"{tag}/largest" expectedLargest actual.largestReceived
  , checkEq s!"{tag}/time" expectedTime actual.largestReceivedTime
  , checkEq s!"{tag}/exponent" expectedExp actual.ackDelayExponent
  ]

private def checkDecodeOk (label : String) (expected : ReceivedAck) :
    Except AckError ReceivedAck → CheckCase
  | .ok ack => checkEq label expected ack
  | .error e =>
      { label := label, passed := false,
        detail := s!"expected ok {reprStr expected}, observed error {reprStr e}" }

private def checkDecodeError (label : String) (expected : AckError) :
    Except AckError ReceivedAck → CheckCase
  | .error e => checkEq label expected e
  | .ok ack =>
      { label := label, passed := false,
        detail := s!"expected error {reprStr expected}, observed ok {reprStr ack}" }

private def checkDecodeRoundTrip (label : String) (s : AckRanges) (now : Time) : CheckCase :=
  match AckRanges.frameFields s now with
  | none => { label := label, passed := false, detail := "frameFields returned none" }
  | some f =>
      match decodeAck s.ackDelayExponent f.largestAcked f.ackDelayRaw
          f.firstAckRange f.ranges with
      | .ok ack =>
          if ack.ranges == s.ranges
              ∧ ack.largestAcked == f.largestAcked
              ∧ ack.ackDelay == f.ackDelayRaw * 2 ^ s.ackDelayExponent then
            { label := label, passed := true, detail := "" }
          else
            { label := label, passed := false,
              detail := s!"decoded {reprStr (ack.ranges, ack.largestAcked, ack.ackDelay)}, expected {reprStr (s.ranges, f.largestAcked, f.ackDelayRaw * 2 ^ s.ackDelayExponent)}" }
      | .error e =>
          { label := label, passed := false, detail := s!"decoded error {reprStr e}" }

/-- Range maintenance: out-of-order arrival, duplicate, contiguous merge, bridging and largest/time
updates. -/
def rangeCases : List CheckCase :=
  let e := AckRanges.empty 3
  let s1 := AckRanges.receive e 5 100
  let s2 := AckRanges.receive s1 3 200
  let s3 := AckRanges.receive s2 4 260
  let t2 := AckRanges.receive (AckRanges.receive (AckRanges.receive e 10 10) 12 20) 11 30
  let u1 := AckRanges.receive (AckRanges.receive t2 15 60) 14 70
  let u2 := AckRanges.receive u1 13 80
  checkState "empty" [] none none 3 e
    ++ checkState "first" [{ low := 5, high := 5 }] (some 5) (some 100) 3 s1
    ++ checkState "out-of-order" [{ low := 5, high := 5 }, { low := 3, high := 3 }]
        (some 5) (some 100) 3 s2
    ++ [ checkEq "duplicate/state" s2 (AckRanges.receive s2 3 250) ]
    ++ [ checkEq "duplicate-largest/state" s1 (AckRanges.receive s1 5 300) ]
    ++ checkState "contiguous-merge" [{ low := 3, high := 5 }]
        (some 5) (some 100) 3 s3
    ++ checkState "adjacent-above" [{ low := 5, high := 6 }]
        (some 6) (some 300) 3 (AckRanges.receive s1 6 300)
    ++ checkState "adjacent-below" [{ low := 4, high := 5 }]
        (some 5) (some 100) 3 (AckRanges.receive s1 4 400)
    ++ checkState "overlap-fill" [{ low := 10, high := 12 }]
        (some 12) (some 20) 3 t2
    ++ [ checkEq "overlap-duplicate/state" t2 (AckRanges.receive t2 11 99) ]
    ++ checkState "bridging/merged" [{ low := 10, high := 15 }]
        (some 15) (some 60) 3 u2
    ++ checkState "bridging/before" [{ low := 14, high := 15 }, { low := 10, high := 12 }]
        (some 15) (some 60) 3 u1
    ++ [ checkBool "contains/present" (decide (AckRanges.contains u2 11))
       , checkBool "contains/absent" (decide (¬ AckRanges.contains u2 16)) ]

/-- ACK delay scaling and frame-field generation for exponents 0 and 3. -/
def delayAndFieldsCases : List CheckCase :=
  let s3 := AckRanges.receive (AckRanges.empty 3) 5 1_000_000
  let s0 := AckRanges.receive (AckRanges.empty 0) 5 1_000_000
  let singleExp3 := AckRanges.receive (AckRanges.empty 3) 5 1_000_000
  let twoRanges : AckRanges :=
    { ranges := [{ low := 10, high := 12 }, { low := 5, high := 6 }]
      largestReceived := some 12
      largestReceivedTime := some 1_000_000
      ackDelayExponent := 3 }
  let threeRanges : AckRanges :=
    { ranges := [{ low := 20, high := 22 }, { low := 10, high := 12 }, { low := 5, high := 6 }]
      largestReceived := some 22
      largestReceivedTime := some 1_000_000
      ackDelayExponent := 3 }
  let singleExp0 : AckRanges :=
    { ranges := [{ low := 5, high := 6 }]
      largestReceived := some 6
      largestReceivedTime := some 1_000_000
      ackDelayExponent := 0 }
  [ checkEq "empty/raw" 0 (AckRanges.ackDelayRaw (AckRanges.empty 3) 5000)
  , checkEq "empty/micros" 0 (AckRanges.ackDelayMicros (AckRanges.empty 3) 5000)
  , checkEq "empty/frameFields" none (AckRanges.frameFields (AckRanges.empty 3) 500)
  , checkEq "exp3/raw-zero" 0 (AckRanges.ackDelayRaw s3 1_000_000)
  , checkEq "exp3/micros-zero" 0 (AckRanges.ackDelayMicros s3 1_000_000)
  , checkEq "exp3/raw-7000ns" 0 (AckRanges.ackDelayRaw s3 1_007_000)
  , checkEq "exp3/micros-7000ns" 0 (AckRanges.ackDelayMicros s3 1_007_000)
  , checkEq "exp3/raw-7999ns" 0 (AckRanges.ackDelayRaw s3 1_007_999)
  , checkEq "exp3/micros-7999ns" 0 (AckRanges.ackDelayMicros s3 1_007_999)
  , checkEq "exp3/raw-8000ns" 1 (AckRanges.ackDelayRaw s3 1_008_000)
  , checkEq "exp3/micros-8000ns" 8 (AckRanges.ackDelayMicros s3 1_008_000)
  , checkEq "exp3/raw-80us" 10 (AckRanges.ackDelayRaw s3 1_080_000)
  , checkEq "exp3/micros-80us" 80 (AckRanges.ackDelayMicros s3 1_080_000)
  , checkEq "exp3/raw-87000ns" 10 (AckRanges.ackDelayRaw s3 1_087_000)
  , checkEq "exp3/micros-87000ns" 80 (AckRanges.ackDelayMicros s3 1_087_000)
  , checkEq "exp3/raw-87999ns" 10 (AckRanges.ackDelayRaw s3 1_087_999)
  , checkEq "exp3/micros-87999ns" 80 (AckRanges.ackDelayMicros s3 1_087_999)
  , checkEq "exp3/raw-88000ns" 11 (AckRanges.ackDelayRaw s3 1_088_000)
  , checkEq "exp3/micros-88000ns" 88 (AckRanges.ackDelayMicros s3 1_088_000)
  , checkEq "exp0/raw-zero" 0 (AckRanges.ackDelayRaw s0 1_000_000)
  , checkEq "exp0/micros-zero" 0 (AckRanges.ackDelayMicros s0 1_000_000)
  , checkEq "exp0/raw-999ns" 0 (AckRanges.ackDelayRaw s0 1_000_999)
  , checkEq "exp0/micros-999ns" 0 (AckRanges.ackDelayMicros s0 1_000_999)
  , checkEq "exp0/raw-80us" 80 (AckRanges.ackDelayRaw s0 1_080_000)
  , checkEq "exp0/micros-80us" 80 (AckRanges.ackDelayMicros s0 1_080_000)
  , checkEq "exp0/raw-87999ns" 87 (AckRanges.ackDelayRaw s0 1_087_999)
  , checkEq "exp0/micros-87999ns" 87 (AckRanges.ackDelayMicros s0 1_087_999)
  , checkEq "frameFields/single-exp3"
      (some { largestAcked := 5, ackDelayRaw := 10, firstAckRange := 0, ranges := [] })
      (AckRanges.frameFields singleExp3 1_080_000)
  , checkEq "frameFields/two-ranges"
      (some { largestAcked := 12, ackDelayRaw := 125, firstAckRange := 2,
              ranges := [(2, 1)] })
      (AckRanges.frameFields twoRanges 2_000_000)
  , checkEq "frameFields/three-ranges"
      (some { largestAcked := 22, ackDelayRaw := 125, firstAckRange := 2,
              ranges := [(6, 2), (2, 1)] })
      (AckRanges.frameFields threeRanges 2_000_000)
  , checkEq "frameFields/exp0"
      (some { largestAcked := 6, ackDelayRaw := 80, firstAckRange := 1, ranges := [] })
      (AckRanges.frameFields singleExp0 1_080_000) ]

/-- Decode valid ACK fields, including boundaries and round-trip controls. -/
def decodeCases : List CheckCase :=
  let twoRanges : AckRanges :=
    { ranges := [{ low := 10, high := 12 }, { low := 5, high := 6 }]
      largestReceived := some 12
      largestReceivedTime := some 1_000_000
      ackDelayExponent := 3 }
  let threeRanges : AckRanges :=
    { ranges := [{ low := 20, high := 22 }, { low := 10, high := 12 }, { low := 5, high := 6 }]
      largestReceived := some 22
      largestReceivedTime := some 1_000_000
      ackDelayExponent := 3 }
  [ checkDecodeOk "minimal-boundary"
      { ranges := [{ low := 0, high := 0 }], ackDelay := 0, largestAcked := 0 }
      (decodeAck 0 0 0 0 [])
  , checkDecodeOk "single-exp3"
      { ranges := [{ low := 80, high := 100 }], ackDelay := 80, largestAcked := 100 }
      (decodeAck 3 100 10 20 [])
  , checkDecodeOk "multi-range"
      { ranges := [{ low := 80, high := 100 }, { low := 73, high := 76 }]
        ackDelay := 40, largestAcked := 100 }
      (decodeAck 3 100 5 20 [(2, 3)])
  , checkDecodeOk "first-range-full"
      { ranges := [{ low := 0, high := 100 }], ackDelay := 0, largestAcked := 100 }
      (decodeAck 3 100 0 100 [])
  , checkDecodeOk "gap-boundary"
      { ranges := [{ low := 100, high := 100 }, { low := 0, high := 0 }]
        ackDelay := 0, largestAcked := 100 }
      (decodeAck 3 100 0 0 [(98, 0)])
  , checkDecodeOk "length-boundary"
      { ranges := [{ low := 100, high := 100 }, { low := 0, high := 96 }]
        ackDelay := 0, largestAcked := 100 }
      (decodeAck 3 100 0 0 [(2, 96)])
  , checkDecodeOk "fields-roundtrip"
      { ranges := [{ low := 20, high := 22 }, { low := 10, high := 12 }, { low := 5, high := 6 }]
        ackDelay := 1000, largestAcked := 22 }
      (decodeAck 3 22 125 2 [(6, 2), (2, 1)])
  , checkDecodeRoundTrip "roundtrip/two-ranges" twoRanges 2_000_000
  , checkDecodeRoundTrip "roundtrip/three-ranges" threeRanges 2_000_000
  , checkDecodeRoundTrip "roundtrip/single-exp3"
      (AckRanges.receive (AckRanges.empty 3) 5 1_000_000) 1_080_000 ]

/-- Typed refusals paired with valid controls in the same run. -/
def refusalCases : List CheckCase :=
  [ checkDecodeError "refuse/exponent-21" .invalidDelayExponent
      (decodeAck 21 100 0 0 [])
  , checkDecodeError "refuse/exponent-21-before-range" .invalidDelayExponent
      (decodeAck 21 100 0 200 [])
  , checkDecodeError "refuse/first-range-over" .invalidRange
      (decodeAck 3 100 0 101 [])
  , checkDecodeError "refuse/gap-underflow" .invalidRange
      (decodeAck 3 100 0 0 [(99, 0)])
  , checkDecodeError "refuse/gap-underflow-later" .invalidRange
      (decodeAck 3 100 0 0 [(2, 1), (99, 0)])
  , checkDecodeError "refuse/length-underflow" .invalidRange
      (decodeAck 3 100 0 0 [(2, 97)])
  , checkDecodeOk "control/exponent-20"
      { ranges := [{ low := 100, high := 100 }], ackDelay := 0, largestAcked := 100 }
      (decodeAck 20 100 0 0 [])
  , checkDecodeOk "control/first-range-equal"
      { ranges := [{ low := 0, high := 100 }], ackDelay := 0, largestAcked := 100 }
      (decodeAck 3 100 0 100 [])
  , checkDecodeOk "control/gap-boundary"
      { ranges := [{ low := 100, high := 100 }, { low := 0, high := 0 }]
        ackDelay := 0, largestAcked := 100 }
      (decodeAck 3 100 0 0 [(98, 0)])
  , checkDecodeOk "control/length-boundary"
      { ranges := [{ low := 100, high := 100 }, { low := 0, high := 96 }]
        ackDelay := 0, largestAcked := 100 }
      (decodeAck 3 100 0 0 [(2, 96)]) ]

def groups : List CheckGroup :=
  [ { name := "ack/ranges", cases := rangeCases }
  , { name := "ack/delay-fields", cases := delayAndFieldsCases }
  , { name := "ack/decode", cases := decodeCases }
  , { name := "ack/refusals", cases := refusalCases }
  ]

end Ack
end Vectors
end QuicCheck
