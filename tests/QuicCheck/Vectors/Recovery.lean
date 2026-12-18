import Quic
import QuicCheck.Check

/-!
# Recovery vectors

Hand-derived explicit-clock vectors for RTT sampling and EWMA updates, loss thresholds and
bytes-in-flight accounting, PTO and persistent congestion, the bounded per-in-flight-packet
`ackedAfter` map, and NewReno congestion transitions. Every time is an explicit `Time` input;
boundary cases and just-inside controls are paired in the same groups. Callers supply fresh
packet numbers (unique among in-flight packets; strictly increasing is not required) and never
backdate a new packet's send time below an already-acknowledged send time.
-/

namespace QuicCheck
namespace Vectors
namespace Recovery

open Quic
open QuicCheck

private def checkAckOk (label : String) (expected : AckOutcome) :
    Except AckError AckOutcome → List CheckCase
  | .ok o => [ checkEq label expected o ]
  | .error e =>
      [ { label := label
          passed := false
          detail := s!"expected ok {reprStr expected}, observed error {reprStr e}" } ]

private def checkAckCases (label : String) (f : AckOutcome → List CheckCase) :
    Except AckError AckOutcome → List CheckCase
  | .ok o => f o
  | .error e =>
      [ { label := s!"{label}/ok"
          passed := false
          detail := s!"expected ok, observed error {reprStr e}" } ]

private def checkAckErr (label : String) (expected : AckError) :
    Except AckError AckOutcome → CheckCase
  | .error e => checkEq label expected e
  | .ok o =>
      { label := label
        passed := false
        detail := s!"expected error {reprStr expected}, observed ok {reprStr o}" }

/-- One old in-flight packet is kept while `n` fresh packets are sent and acknowledged; the
acknowledged-after map stays bounded by the in-flight list regardless of packet-number order.
Any ACK error or unexpected per-step `acked`/`lost`/remaining outcome propagates as `.error`,
so an errored step becomes a failing check rather than a plausible continuation state. -/
private def ackTraceState (label : String) (oldPn : Nat) (nextPn : Nat → Nat) (n : Nat) :
    Except String RecoveryState :=
  let start := (RecoveryState.initial 1200 0 3).onPacketSent oldPn 100 1200 true
  (List.range n).foldl
    (fun acc i =>
      match acc with
      | .error msg => .error msg
      | .ok s =>
          let pn := nextPn i
          let s1 := s.onPacketSent pn (101 + i) 1200 true
          match s1.onAck (1_000 + i)
            { ranges := [{ low := pn, high := pn }], ackDelay := 0, largestAcked := pn } false with
          | .error e =>
              .error s!"{label}/step-{i}/ack-error: pn={pn} error={reprStr e}"
          | .ok o =>
              let expected : SentPacket :=
                { packetNumber := pn, sentAt := 101 + i, size := 1200, ackEliciting := true }
              let lost := o.lost.map SentPacket.packetNumber
              let remaining := o.state.sent.map SentPacket.packetNumber
              if o.acked == [expected] && lost == [] && remaining == [oldPn] &&
                  decide (RecoveryState.WellFormed o.state) then
                .ok o.state
              else
                .error s!"{label}/step-{i}/unexpected-outcome: pn={pn} acked={reprStr (o.acked.map SentPacket.packetNumber)} lost={reprStr lost} remaining={reprStr remaining}")
    (.ok start)

/-- RTT first samples, EWMA updates, ACK delay handling and minimum tracking. -/
def rttCases : List CheckCase :=
  let firstUnconfirmed := RttState.update RttState.initial 1000 5000 25_000 false 25_000_000
  let firstConfirmed := RttState.update RttState.initial 1000 5000 1000 true 25_000_000
  let firstExpected : RttState :=
    { latestRtt := 4000, smoothedRtt := 4000, rttVar := 2000, minRtt := some 4000 }
  let s1 := firstExpected
  let unconfirmed := RttState.update s1 2000 14000 25_000_000 false 25_000_000
  let delayed := RttState.update s1 2000 14000 3000 true 25_000_000
  let confirmedCap := RttState.update s1 2000 14000 30_000_000 true 25_000_000
  let confirmedSub := RttState.update s1 2000 12000 2000 true 25_000_000
  let rawMin := RttState.update s1 2000 5000 1000 true 25_000_000
  let largeRtt : RttState :=
    { latestRtt := 0, smoothedRtt := 1_000_000, rttVar := 0, minRtt := some 1_000_000 }
  let sBig : RttState :=
    { latestRtt := 0, smoothedRtt := 1_000_000, rttVar := 0, minRtt := some 1_000_000 }
  let rawLatest := RttState.update sBig 0 2_000_000 500_000 true 25_000_000
  let rawLatestExpected : RttState :=
    { latestRtt := 2_000_000, smoothedRtt := 1_062_500, rttVar := 125_000,
      minRtt := some 1_000_000 }
  let convertBase : RecoveryState :=
    { RecoveryState.initial 1200 25_000_000 3 with rtt := s1 }
  let convertSent := convertBase.onPacketSent 1 2000 1200 true
  let convertAck : ReceivedAck :=
    { ranges := [{ low := 1, high := 1 }], ackDelay := 3, largestAcked := 1 }
  let clampAck : ReceivedAck :=
    { ranges := [{ low := 1, high := 1 }], ackDelay := 30_000, largestAcked := 1 }
  let convertedRtt : RttState :=
    { latestRtt := 12000, smoothedRtt := 4625, rttVar := 2750, minRtt := some 4000 }
  let clampedRtt : RttState :=
    { latestRtt := 12000, smoothedRtt := 5000, rttVar := 3500, minRtt := some 4000 }
  -- RFC 9002 §5.1 sample-gating fixtures: both the largest-acked condition and the
  -- ack-eliciting condition determine whether a sample is taken and whose sentAt is used.
  let gatePriorBase := RecoveryState.initial 1200 0 3
  let gatePrior1 := gatePriorBase.onPacketSent 1 2_000 1200 true
  let gatePrior2 := gatePrior1.onPacketSent 2 3_000 1200 true
  let gatePriorAck1 : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }], ackDelay := 0, largestAcked := 2 }
  let gatePriorAck2 : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }, { low := 1, high := 1 }],
      ackDelay := 0, largestAcked := 2 }
  let gateBase : RecoveryState := { RecoveryState.initial 1200 0 3 with rtt := s1 }
  let gateNonAeSent := gateBase.onPacketSent 9 2_000 100 false
  let gateNonAeAck : ReceivedAck :=
    { ranges := [{ low := 9, high := 9 }], ackDelay := 0, largestAcked := 9 }
  let gateAeSent := gateBase.onPacketSent 10 2_000 100 true
  let gateAeAck : ReceivedAck :=
    { ranges := [{ low := 10, high := 10 }], ackDelay := 0, largestAcked := 10 }
  let gateMixedSent :=
    (gateBase.onPacketSent 1 5_000 1200 true).onPacketSent 2 2_000 1200 false
  let gateMixedAck : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }, { low := 1, high := 1 }],
      ackDelay := 0, largestAcked := 2 }
  [ checkEq "first/unconfirmed" firstExpected firstUnconfirmed
  , checkEq "first/confirmed-ignores-delay" firstExpected firstConfirmed
  , checkEq "ewma/unconfirmed"
      { latestRtt := 12000, smoothedRtt := 5000, rttVar := 3500, minRtt := some 4000 }
      unconfirmed
  , checkEq "ewma/confirmed-delay-below-cap"
      { latestRtt := 12000, smoothedRtt := 4625, rttVar := 2750, minRtt := some 4000 }
      delayed
  , checkEq "ewma/confirmed-delay-above-cap"
      { latestRtt := 12000, smoothedRtt := 5000, rttVar := 3500, minRtt := some 4000 }
      confirmedCap
  , checkEq "ewma/confirmed-subtracts-delay"
      { latestRtt := 10000, smoothedRtt := 4500, rttVar := 2500, minRtt := some 4000 }
      confirmedSub
  , checkEq "ewma/raw-minimum-updates"
      { latestRtt := 3000, smoothedRtt := 3875, rttVar := 1750, minRtt := some 3000 }
      rawMin
  , checkEq "ewma/repeat-deterministic" delayed
      (RttState.update s1 2000 14000 3000 true 25_000_000)
  , checkEq "ewma/raw-latest-kept" rawLatestExpected rawLatest
  , checkEq "lossDelay/initial" 374_625_000 (RttState.lossDelay RttState.initial)
  , checkEq "lossDelay/granularity-floor" 1_000_000 (RttState.lossDelay s1)
  , checkEq "lossDelay/above-granularity" 1_125_000 (RttState.lossDelay largeRtt)
  , checkEq "lossDelay/raw-latest" 2_250_000 (RttState.lossDelay rawLatest)
  ]
  ++ checkAckCases "onAck/ackDelay-micros-to-ns" (fun o =>
      [ checkEq "onAck/rtt" convertedRtt o.state.rtt
      , checkEq "onAck/acked" [1] (o.acked.map SentPacket.packetNumber)
      , checkEq "onAck/lost" [] o.lost
      , checkEq "onAck/remaining" [] (o.state.sent.map SentPacket.packetNumber)
      , checkEq "onAck/bytesInFlight" 0 o.state.congestion.bytesInFlight
      , checkEq "onAck/ackedAfter" [] o.state.ackedAfter
      , checkEq "onAck/firstRttSample" (some 14000) o.state.firstRttSample
      , checkEq "onAck/peerValidated" true o.state.peerCompletedAddressValidation
      ]) (convertSent.onAck 14000 convertAck true)
  ++ checkAckCases "onAck/ackDelay-clamped-to-maxAckDelay" (fun o =>
      [ checkEq "onAck-clamped/rtt" clampedRtt o.state.rtt
      , checkEq "onAck-clamped/acked" [1] (o.acked.map SentPacket.packetNumber)
      , checkEq "onAck-clamped/lost" [] o.lost
      , checkEq "onAck-clamped/ackedAfter" [] o.state.ackedAfter
      , checkEq "onAck-clamped/firstRttSample" (some 14000) o.state.firstRttSample
      ]) (convertSent.onAck 14000 clampAck true)
  ++ checkAckCases "onAck/rtt-largest-acked-not-newly-acked" (fun o1 =>
      [ checkEq "ack1/rtt"
          { latestRtt := 1000, smoothedRtt := 1000, rttVar := 500, minRtt := some 1000 }
          o1.state.rtt ]
      ++ checkAckCases "onAck/rtt-largest-acked-not-newly-acked/ack2" (fun o2 =>
          [ checkEq "ack2/rtt-unchanged" o1.state.rtt o2.state.rtt
          , checkEq "ack2/acked" [1] (o2.acked.map SentPacket.packetNumber)
          , checkEq "ack2/remaining" [] (o2.state.sent.map SentPacket.packetNumber)
          , checkEq "ack2/bytesInFlight" 0 o2.state.congestion.bytesInFlight
          , checkEq "ack2/cwnd" 14400 o2.state.congestion.cwnd
          ]) (o1.state.onAck 5_000 gatePriorAck2 false))
      (gatePrior2.onAck 4_000 gatePriorAck1 false)
  ++ checkAckCases "onAck/rtt-non-ack-eliciting-only-unchanged" (fun o =>
      [ checkEq "nonAe/rtt-unchanged" s1 o.state.rtt
      , checkEq "nonAe/acked" [9] (o.acked.map SentPacket.packetNumber)
      , checkEq "nonAe/bytesInFlight" 0 o.state.congestion.bytesInFlight
      , checkEq "nonAe/cwnd" 12100 o.state.congestion.cwnd
      ]) (gateNonAeSent.onAck 14_000 gateNonAeAck false)
  ++ checkAckCases "onAck/rtt-ack-eliciting-control" (fun o =>
      [ checkEq "control/rtt"
          { latestRtt := 12000, smoothedRtt := 5000, rttVar := 3500, minRtt := some 4000 }
          o.state.rtt
      ]) (gateAeSent.onAck 14_000 gateAeAck false)
  ++ checkAckCases "onAck/rtt-largest-non-ack-eliciting-samples-largest" (fun o =>
      [ checkEq "mixed/rtt"
          { latestRtt := 12000, smoothedRtt := 5000, rttVar := 3500, minRtt := some 4000 }
          o.state.rtt
      , checkEq "mixed/acked" [1, 2] (o.acked.map SentPacket.packetNumber)
      , checkEq "mixed/bytesInFlight" 0 o.state.congestion.bytesInFlight
      , checkEq "mixed/cwnd" 14400 o.state.congestion.cwnd
      ]) (gateMixedSent.onAck 14_000 gateMixedAck false)

/-- Loss packet- and time-threshold boundaries, ACK/lost partition, bytes in flight and refusals,
plus bounded-cardinality `ackedAfter` long-trace controls over descending and ascending fresh
packet numbers (with fresh-PN uniqueness, not monotonicity) and clearing on acknowledging the
old in-flight packet. Each trace step asserts its expected `acked`/`lost`/remaining outcome, and
any ACK error or unexpected outcome is reported as a failing trace check. -/
def lossCases : List CheckCase :=
  let rtt4 := RttState.update RttState.initial 0 4000 0 false 0
  let base := { RecoveryState.initial 1200 0 3 with rtt := rtt4, ptoCount := 2 }
  let p4 : SentPacket :=
    { packetNumber := 4, sentAt := 1_996_001, size := 1000, ackEliciting := true }
  let p5 : SentPacket :=
    { packetNumber := 5, sentAt := 1_000_001, size := 1100, ackEliciting := true }
  let p2 : SentPacket :=
    { packetNumber := 2, sentAt := 1_000_000, size := 1200, ackEliciting := true }
  -- p7 is the largest acknowledged packet and is non-ack-eliciting; p2 is a newly acknowledged
  -- ack-eliciting packet. RFC 9002 §5.1 takes the sample from p7's sentAt (raw 4000), never from
  -- p2's sentAt (which would yield raw 1_000_000).
  let p7 : SentPacket :=
    { packetNumber := 7, sentAt := 1_996_000, size := 900, ackEliciting := false }
  let p6 : SentPacket :=
    { packetNumber := 6, sentAt := 1_000_000, size := 800, ackEliciting := true }
  let s4 := base.onPacketSent 4 1_996_001 1000 true
  let s5 := s4.onPacketSent 5 1_000_001 1100 true
  let s2 := s5.onPacketSent 2 1_000_000 1200 true
  let s7 := s2.onPacketSent 7 1_996_000 900 false
  let s6 := s7.onPacketSent 6 1_000_000 800 true
  let ack : ReceivedAck :=
    { ranges := [{ low := 7, high := 7 }, { low := 2, high := 2 }]
      ackDelay := 0
      largestAcked := 7 }
  let res := s6.onAck 2_000_000 ack false
  let rttAfter : RttState :=
    { latestRtt := 4000, smoothedRtt := 4000, rttVar := 1500, minRtt := some 4000 }
  let expected : AckOutcome :=
    { state :=
        { rtt := rttAfter
          sent := [p5]
          largestSent := some 7
          largestAcked := some 7
          lossTime := some 2_000_001
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 7050, ssthresh := some 7050,
              recoveryStartTime := some 2_000_000, bytesInFlight := 1100 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := [(5, 1_996_000)]
          firstRttSample := some 2_000_000
          peerCompletedAddressValidation := true }
      acked := [p2, p7]
      lost := [p4, p6]
      persistentCongestion := false }
  let emptyState := RecoveryState.initial 1200 0 3
  let ack0 : ReceivedAck :=
    { ranges := [{ low := 0, high := 0 }], ackDelay := 0, largestAcked := 0 }
  let sent1 := emptyState.onPacketSent 1 100 1200 true
  let ack2 : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }], ackDelay := 0, largestAcked := 2 }
  let ack1 : ReceivedAck :=
    { ranges := [{ low := 1, high := 1 }], ackDelay := 0, largestAcked := 1 }
  let p1 : SentPacket :=
    { packetNumber := 1, sentAt := 100, size := 1200, ackEliciting := true }
  let okExpected : AckOutcome :=
    { state :=
        { rtt := { latestRtt := 100, smoothedRtt := 100, rttVar := 50,
                   minRtt := some 100 }
          sent := []
          largestSent := some 1
          largestAcked := some 1
          lossTime := none
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 13200, ssthresh := none,
              recoveryStartTime := none, bytesInFlight := 0 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := some 200
          peerCompletedAddressValidation := true }
      acked := [p1]
      lost := []
      persistentCongestion := false }
  let ptoBase := { RecoveryState.initial 1200 25_000_000 3 with ptoCount := 2 }
  let nonAe := ptoBase.onPacketSent 3 100 800 false
  let ack3 : ReceivedAck :=
    { ranges := [{ low := 3, high := 3 }], ackDelay := 0, largestAcked := 3 }
  let nonAeUnvalidBase : RecoveryState :=
    { ptoBase with peerCompletedAddressValidation := false }
  let nonAeUnvalid := nonAeUnvalidBase.onPacketSent 3 100 800 false
  let resetBase := { RecoveryState.initial 1200 0 3 with rtt := rtt4, ptoCount := 2 }
  let resetAeSent := resetBase.onPacketSent 1 100 1200 true
  let resetAck : ReceivedAck :=
    { ranges := [{ low := 1, high := 1 }], ackDelay := 0, largestAcked := 1 }
  let resetGapRtt : RttState :=
    { latestRtt := 4900, smoothedRtt := 4112, rttVar := 1725, minRtt := some 4000 }
  let resetUnvalidBase : RecoveryState :=
    { resetBase with peerCompletedAddressValidation := false }
  let resetUnvalidSent := resetUnvalidBase.onPacketSent 1 100 1200 true
  let resetEmptyBase := { RecoveryState.initial 1200 0 3 with rtt := rtt4, ptoCount := 2 }
  let resetEmptySent := resetEmptyBase.onPacketSent 2 200 1200 true
  let resetEmptyAck : ReceivedAck :=
    { ranges := [{ low := 1, high := 1 }], ackDelay := 0, largestAcked := 1 }
  let resetPriorBase := { RecoveryState.initial 1200 0 3 with ptoCount := 2 }
  let resetPriorSent :=
    (resetPriorBase.onPacketSent 1 2_000 1200 true).onPacketSent 2 3_000 1200 true
  let resetPriorAck1 : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }], ackDelay := 0, largestAcked := 2 }
  let resetPriorState : RecoveryState :=
    match resetPriorSent.onAck 4_000 resetPriorAck1 false with
    | .ok o => { o.state with ptoCount := 2 }
    | .error _ => resetPriorSent
  let resetPriorAck2 : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }, { low := 1, high := 1 }],
      ackDelay := 0, largestAcked := 2 }
  let hb := RecoveryState.initial 1200 0 3
  let hbSent :=
    ((hb.onPacketSent 1 100 1200 true).onPacketSent 2 200 1200 true).onPacketSent
      3 300 1200 true
  let hbAck1 : ReceivedAck :=
    { ranges := [{ low := 3, high := 3 }], ackDelay := 0, largestAcked := 3 }
  let hbAck2 : ReceivedAck :=
    { ranges := [{ low := 1, high := 1 }], ackDelay := 0, largestAcked := 3 }
  let hbAck3 : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }], ackDelay := 0, largestAcked := 3 }
  let hbRes1 := hbSent.onAck 400 hbAck1 false
  let hbExpected1 : AckOutcome :=
    { state :=
        { rtt := { latestRtt := 100, smoothedRtt := 100, rttVar := 50, minRtt := some 100 }
          sent :=
            [ { packetNumber := 1, sentAt := 100, size := 1200, ackEliciting := true }
            , { packetNumber := 2, sentAt := 200, size := 1200, ackEliciting := true } ]
          largestSent := some 3
          largestAcked := some 3
          lossTime := some 1_000_100
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 13200, ssthresh := none,
              recoveryStartTime := none, bytesInFlight := 2400 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := [(1, 300), (2, 300)]
          firstRttSample := some 400
          peerCompletedAddressValidation := true }
      acked := [{ packetNumber := 3, sentAt := 300, size := 1200, ackEliciting := true }]
      lost := []
      persistentCongestion := false }
  let hbState1 : RecoveryState :=
    match hbRes1 with
    | .ok o => o.state
    | .error _ => hb
  let hbRes2 := hbState1.onAck 500 hbAck2 false
  let hbExpected2 : AckOutcome :=
    { state :=
        { rtt := { latestRtt := 100, smoothedRtt := 100, rttVar := 50, minRtt := some 100 }
          sent := [{ packetNumber := 2, sentAt := 200, size := 1200, ackEliciting := true }]
          largestSent := some 3
          largestAcked := some 3
          lossTime := some 1_000_200
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 14400, ssthresh := none,
              recoveryStartTime := none, bytesInFlight := 1200 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := [(2, 300)]
          firstRttSample := some 400
          peerCompletedAddressValidation := true }
      acked := [{ packetNumber := 1, sentAt := 100, size := 1200, ackEliciting := true }]
      lost := []
      persistentCongestion := false }
  let hbState2 : RecoveryState :=
    match hbRes2 with
    | .ok o => o.state
    | .error _ => hbState1
  let hbRes3 := hbState2.onAck 600 hbAck3 false
  let hbExpected3 : AckOutcome :=
    { state :=
        { rtt := { latestRtt := 100, smoothedRtt := 100, rttVar := 50, minRtt := some 100 }
          sent := []
          largestSent := some 3
          largestAcked := some 3
          lossTime := none
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 15600, ssthresh := none,
              recoveryStartTime := none, bytesInFlight := 0 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := some 400
          peerCompletedAddressValidation := true }
      acked := [{ packetNumber := 2, sentAt := 200, size := 1200, ackEliciting := true }]
      lost := []
      persistentCongestion := false }
  let hbState3 : RecoveryState :=
    match hbRes3 with
    | .ok o => o.state
    | .error _ => hbState2
  let otBase : RecoveryState :=
    { RecoveryState.initial 1200 0 3 with rtt := rtt4 }
  let otSent := (otBase.onPacketSent 1 100 1200 true).onPacketSent 9 500 1200 true
  let otState :=
    { otSent with largestAcked := some 1, lossTime := some 1_000_100,
                  ackedAfter := [(1, 300), (9, 700)] }
  let otExpected : TimeoutOutcome :=
    { state :=
        { rtt := rtt4
          sent := [{ packetNumber := 9, sentAt := 500, size := 1200, ackEliciting := true }]
          largestSent := some 9
          largestAcked := some 1
          lossTime := none
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 6000, ssthresh := some 6000,
              recoveryStartTime := some 1_000_100, bytesInFlight := 1200 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := [(9, 700)]
          firstRttSample := none
          peerCompletedAddressValidation := true }
      lost := [{ packetNumber := 1, sentAt := 100, size := 1200, ackEliciting := true }]
      probe := false }
  let otPtoState := { otSent with lossTime := none, ackedAfter := [(1, 300), (9, 700)] }
  let otPtoExpected : TimeoutOutcome :=
    { state := { otPtoState with ptoCount := 1 }
      lost := []
      probe := true }
  let dTrace := ackTraceState "bounded/descending" 100 (fun i => 99 - i) 100
  let aTrace := ackTraceState "bounded/ascending" 100000 (fun i => 1 + i) 100
  [ checkEq "threshold/packet-inclusive" true
      (RecoveryState.isLostNow rttAfter (some 7) 2_000_000 p4)
  , checkEq "threshold/packet-just-inside" false
      (RecoveryState.isLostNow rttAfter (some 7) 2_000_000 p5)
  , checkEq "threshold/time-inclusive" true
      (RecoveryState.isLostNow rttAfter (some 7) 2_000_000 p6)
  , checkEq "threshold/above-largestAcked" false
      (RecoveryState.isLostNow rttAfter (some 7) 2_000_000
        { packetNumber := 8, sentAt := 0, size := 800, ackEliciting := true })
  , checkEq "threshold/no-largestAcked" false
      (RecoveryState.isLostNow rttAfter none 2_000_000 p4)
  ]
  ++ checkAckOk "onAck/mixed-outcome" expected res
  ++ checkAckCases "onAck/mixed" (fun o =>
      [ checkEq "acked-packetNumbers" [2, 7] (o.acked.map SentPacket.packetNumber)
      , checkEq "lost-packetNumbers" [4, 6] (o.lost.map SentPacket.packetNumber)
      , checkEq "remaining-packetNumbers" [5] (o.state.sent.map SentPacket.packetNumber)
      , checkBool "acked-lost-disjoint"
          (o.acked.all (fun p =>
            o.lost.all (fun q => decide (p.packetNumber ≠ q.packetNumber))))
      , checkEq "bytes/remaining" 1100 o.state.congestion.bytesInFlight
      , checkEq "bytes/accounting" 5000
          (o.state.congestion.bytesInFlight
            + RecoveryState.sentBytes (o.acked ++ o.lost))
      , checkBool "well-formed" (decide (RecoveryState.WellFormed o.state))
      ]) res
  ++ [ checkAckErr "refuse/no-sent" .ackForUnsentPacket
        (emptyState.onAck 50 ack0 false)
     , checkAckErr "refuse/above-largestSent" .ackForUnsentPacket
        (sent1.onAck 200 ack2 false)
     ]
  ++ checkAckOk "control/ack-largestSent" okExpected (sent1.onAck 200 ack1 false)
  ++ [ checkEq "nonAe/sent"
        [{ packetNumber := 3, sentAt := 100, size := 800, ackEliciting := false }]
        nonAe.sent
     , checkEq "nonAe/bytesInFlight" 800 nonAe.congestion.bytesInFlight
     , checkEq "nonAe/largestSent" (some 3) nonAe.largestSent
     , checkBool "nonAe/well-formed" (decide (RecoveryState.WellFormed nonAe))
     , checkEq "nonAe/ptoDeadline" none nonAe.ptoDeadline
     ]
  ++ checkAckCases "ptoCount/non-ack-eliciting" (fun o =>
      [ checkEq "nonAe/ack-rtt-unchanged" RttState.initial o.state.rtt
      , checkEq "ptoCount-reset-validated" 0 o.state.ptoCount
      , checkEq "acked-packetNumbers" [3] (o.acked.map SentPacket.packetNumber)
      , checkEq "nonAe/ack-remaining-sent" [] o.state.sent
      , checkEq "nonAe/ack-bytesInFlight" 0 o.state.congestion.bytesInFlight
      , checkEq "nonAe/ack-lost" [] o.lost
      , checkEq "nonAe/ack-ackedAfter" [] o.state.ackedAfter
      , checkEq "nonAe/ack-firstRttSample" none o.state.firstRttSample
      , checkEq "nonAe/ack-peerValidated" true o.state.peerCompletedAddressValidation
      , checkBool "nonAe/ack-well-formed" (decide (RecoveryState.WellFormed o.state))
      ]) (nonAe.onAck 200 ack3 false)
  ++ checkAckCases "ptoCount/non-ack-eliciting-unvalidated" (fun o =>
      [ checkEq "nonAe-unvalid/rtt-unchanged" RttState.initial o.state.rtt
      , checkEq "ptoCount-unvalidated-preserved" 2 o.state.ptoCount
      , checkEq "nonAe-unvalid/acked" [3] (o.acked.map SentPacket.packetNumber)
      , checkEq "nonAe-unvalid/ackedAfter" [] o.state.ackedAfter
      , checkEq "nonAe-unvalid/firstRttSample" none o.state.firstRttSample
      , checkEq "nonAe-unvalid/peerValidated" false o.state.peerCompletedAddressValidation
      ]) (nonAeUnvalid.onAck 200 ack3 false)
  ++ checkAckCases "ptoCount/reset-ack-eliciting-validated" (fun o =>
      [ checkEq "resetAe/rtt" resetGapRtt o.state.rtt
      , checkEq "resetAe/ptoCount" 0 o.state.ptoCount
      , checkEq "resetAe/acked" [1] (o.acked.map SentPacket.packetNumber)
      , checkEq "resetAe/ackedAfter" [] o.state.ackedAfter
      , checkEq "resetAe/firstRttSample" (some 5000) o.state.firstRttSample
      , checkEq "resetAe/peerValidated" true o.state.peerCompletedAddressValidation
      ]) (resetAeSent.onAck 5000 resetAck false)
  ++ checkAckCases "ptoCount/reset-ack-eliciting-unvalidated" (fun o =>
      [ checkEq "resetAe-unvalid/rtt" resetGapRtt o.state.rtt
      , checkEq "resetAe-unvalid/ptoCount" 2 o.state.ptoCount
      , checkEq "resetAe-unvalid/acked" [1] (o.acked.map SentPacket.packetNumber)
      , checkEq "resetAe-unvalid/ackedAfter" [] o.state.ackedAfter
      , checkEq "resetAe-unvalid/firstRttSample" (some 5000) o.state.firstRttSample
      , checkEq "resetAe-unvalid/peerValidated" false o.state.peerCompletedAddressValidation
      ]) (resetUnvalidSent.onAck 5000 resetAck false)
  ++ checkAckCases "ptoCount/empty-newly-acked-preserved" (fun o =>
      [ checkEq "emptyAck/rtt" rtt4 o.state.rtt
      , checkEq "emptyAck/ptoCount" 2 o.state.ptoCount
      , checkEq "emptyAck/acked" [] (o.acked.map SentPacket.packetNumber)
      , checkEq "emptyAck/remaining" [2] (o.state.sent.map SentPacket.packetNumber)
      , checkEq "emptyAck/bytesInFlight" 1200 o.state.congestion.bytesInFlight
      , checkEq "emptyAck/ackedAfter" [] o.state.ackedAfter
      , checkEq "emptyAck/firstRttSample" none o.state.firstRttSample
      , checkBool "emptyAck/well-formed" (decide (RecoveryState.WellFormed o.state))
      ]) (resetEmptySent.onAck 400 resetEmptyAck false)
  ++ checkAckCases "ptoCount/largest-acked-not-newly-acked-resets" (fun o =>
      [ checkEq "priorAck/rtt-unchanged"
          { latestRtt := 1000, smoothedRtt := 1000, rttVar := 500, minRtt := some 1000 }
          o.state.rtt
      , checkEq "priorAck/ptoCount" 0 o.state.ptoCount
      , checkEq "priorAck/acked" [1] (o.acked.map SentPacket.packetNumber)
      , checkEq "priorAck/ackedAfter" [] o.state.ackedAfter
      , checkEq "priorAck/firstRttSample" (some 4000) o.state.firstRttSample
      , checkEq "priorAck/cwnd" 14400 o.state.congestion.cwnd
      , checkEq "priorAck/bytesInFlight" 0 o.state.congestion.bytesInFlight
      ]) (resetPriorState.onAck 5000 resetPriorAck2 false)
  ++ checkAckOk "history/prune-on-window-advance" hbExpected1 hbRes1
  ++ checkAckOk "history/prune-after-window-advance" hbExpected2 hbRes2
  ++ checkAckOk "history/clear-on-empty-remaining" hbExpected3 hbRes3
  ++ [ checkBool "history/prune-1/well-formed" (decide (RecoveryState.WellFormed hbState1))
     , checkEq "history/prune-1/ackedAfter" [(1, 300), (2, 300)] hbState1.ackedAfter
     , checkBool "history/prune-1/cardinality"
         (decide (hbState1.ackedAfter.length ≤ hbState1.sent.length))
     , checkBool "history/prune-2/well-formed" (decide (RecoveryState.WellFormed hbState2))
     , checkEq "history/prune-2/ackedAfter" [(2, 300)] hbState2.ackedAfter
     , checkBool "history/prune-2/cardinality"
         (decide (hbState2.ackedAfter.length ≤ hbState2.sent.length))
     , checkBool "history/clear/well-formed" (decide (RecoveryState.WellFormed hbState3))
     , checkEq "history/clear/ackedAfter" [] hbState3.ackedAfter
     , checkEq "history/timeout-floor-advance" otExpected (otState.onTimeout 1_000_100)
     , checkBool "history/timeout-floor-advance/well-formed"
         (decide (RecoveryState.WellFormed (otState.onTimeout 1_000_100).state))
     , checkEq "history/timeout-floor-advance/ackedAfter" [(9, 700)]
         (otState.onTimeout 1_000_100).state.ackedAfter
     , checkEq "history/timeout-pto-preserves" otPtoExpected (otPtoState.onTimeout 100)
     , checkEq "history/timeout-pto-preserves-ackedAfter" [(1, 300), (9, 700)]
         (otPtoState.onTimeout 100).state.ackedAfter
     ]
  ++ (match dTrace with
      | .error msg =>
          [ { label := "bounded/descending/trace-ok"
              passed := false
              detail := msg } ]
      | .ok dState =>
          [ checkEq "bounded/descending/sent" [100]
              (dState.sent.map SentPacket.packetNumber)
          , checkEq "bounded/descending/sent-length" 1 dState.sent.length
          , checkEq "bounded/descending/ackedAfter" [(100, 101)] dState.ackedAfter
          , checkBool "bounded/descending/cardinality"
              (decide (dState.ackedAfter.length ≤ dState.sent.length))
          , checkBool "bounded/descending/well-formed"
              (decide (RecoveryState.WellFormed dState))
          , checkEq "bounded/descending/largestAcked" (some 99) dState.largestAcked
          ])
  ++ (match aTrace with
      | .error msg =>
          [ { label := "bounded/ascending/trace-ok"
              passed := false
              detail := msg } ]
      | .ok aState =>
          [ checkEq "bounded/ascending/sent" [100000]
              (aState.sent.map SentPacket.packetNumber)
          , checkEq "bounded/ascending/ackedAfter" [(100000, 101)] aState.ackedAfter
          , checkBool "bounded/ascending/cardinality"
              (decide (aState.ackedAfter.length = 1 ∧
                aState.ackedAfter.length ≤ aState.sent.length))
          , checkBool "bounded/ascending/well-formed"
              (decide (RecoveryState.WellFormed aState))
          , checkEq "bounded/ascending/largestAcked" (some 100) aState.largestAcked
          ])
  ++ (match dTrace with
      | .error _ => []
      | .ok dState =>
          checkAckCases "bounded/clear-on-acknowledging-old" (fun o =>
            [ checkEq "bounded/clear/sent" [] (o.state.sent.map SentPacket.packetNumber)
            , checkEq "bounded/clear/ackedAfter" [] o.state.ackedAfter
            , checkBool "bounded/clear/well-formed" (decide (RecoveryState.WellFormed o.state))
            ]) (dState.onAck 1_101
              { ranges := [{ low := 100, high := 100 }], ackDelay := 0,
                largestAcked := 100 } false))

/-- PTO formula, backoff, probe expiry, loss-time expiry, persistent congestion and the
per-in-flight `ackedAfter` map: restriction on timeout loss, preservation on PTO expiry, direct
predicate boundary values, and same-ACK between-acked controls where the current ACK updates a
remaining packet's entry before the persistent-congestion decision. -/
def ptoCases : List CheckCase :=
  let rtt4 := RttState.update RttState.initial 0 4000 0 false 0
  let st0 := RecoveryState.initial 1200 25_000_000 3
  let stSent := st0.onPacketSent 1 100 1200 true
  let stMixed := stSent.onPacketSent 2 500 100 false
  let stFuture := { stSent with lossTime := some 5_000_000 }
  let baseSmall := { RecoveryState.initial 1200 0 3 with rtt := rtt4 }
  let lossSent :=
    (baseSmall.onPacketSent 3 100 1200 true).onPacketSent 5 2_000_000 1200 true
  let lossState := { lossSent with largestAcked := some 5, lossTime := some 1_000_100 }
  let lossExpected : TimeoutOutcome :=
    { state :=
        { lossSent with
          sent := [{ packetNumber := 5, sentAt := 2_000_000, size := 1200,
                     ackEliciting := true }]
          largestAcked := some 5
          lossTime := some 3_000_000
          congestion :=
            { maxDatagramSize := 1200, cwnd := 6000, ssthresh := some 6000,
              recoveryStartTime := some 1_500_000, bytesInFlight := 1200 } }
      lost := [{ packetNumber := 3, sentAt := 100, size := 1200, ackEliciting := true }]
      probe := false }
  let D := persistentCongestionDuration rtt4 0
  let mkPkt (pn : Nat) (t : Time) (ae : Bool) : SentPacket :=
    { packetNumber := pn, sentAt := t, size := 1200, ackEliciting := ae }
  let spanLost (t1 t2 : Time) (ae1 ae2 : Bool) : List SentPacket :=
    [mkPkt 1 t1 ae1, mkPkt 5 t2 ae2]
  let tStrict := 1 + D + 1
  let tEqual := 1 + D
  let nowStrict := tStrict + 1_000_000
  let nowEqual := tEqual + 1_000_000
  let pcBase (first : Option Time) : RecoveryState :=
    { RecoveryState.initial 1200 0 3 with rtt := rtt4, firstRttSample := first }
  let pcSent2 (first : Option Time) (ae1 : Bool) (ae5 : Bool) (t5 : Time) :
      RecoveryState :=
    ((pcBase first).onPacketSent 1 1 1200 ae1).onPacketSent 5 t5 1200 ae5
  let pcState2 (first : Option Time) (ae1 : Bool) (ae5 : Bool) (t5 : Time) :
      RecoveryState :=
    { pcSent2 first ae1 ae5 t5 with largestAcked := some 5, lossTime := some 0 }
  let pcTimeoutExpected (s : RecoveryState) (now : Time) (cwnd : Nat)
      (lost : List SentPacket) : TimeoutOutcome :=
    { state :=
        { s with
          sent := []
          largestAcked := some 5
          lossTime := none
          ackedAfter := []
          congestion :=
            { maxDatagramSize := 1200, cwnd := cwnd, ssthresh := some 6000,
              recoveryStartTime := some now, bytesInFlight := 0 } }
      lost := lost
      probe := false }
  let ackedBetweenState : RecoveryState :=
    { pcState2 (some 0) true true tStrict with ackedAfter := [(1, 1_500_000)] }
  let ackedBeforeState : RecoveryState :=
    { pcState2 (some 0) true true tStrict with ackedAfter := [] }
  let ackedAfterState : RecoveryState :=
    { pcState2 (some 0) true true tStrict with
        ackedAfter := [(1, 4_000_000), (5, 4_000_000)] }
  let remainingSpanState : RecoveryState :=
    let s := (pcBase (some 0)).onPacketSent 6 1 1200 true
    let s := s.onPacketSent 5 tStrict 1200 true
    { s with largestAcked := some 5, lossTime := some 0 }
  let remainingSpanExpected : TimeoutOutcome :=
    { state :=
        { remainingSpanState with
          sent := [mkPkt 6 1 true]
          largestAcked := some 5
          lossTime := none
          congestion :=
            { maxDatagramSize := 1200, cwnd := 6000, ssthresh := some 6000,
              recoveryStartTime := some nowStrict, bytesInFlight := 1200 } }
      lost := [mkPkt 5 tStrict true]
      probe := false }
  let pcPred (first : Option Time) (ackedAfter : List (Nat × Time))
      (lost : List SentPacket) : Bool :=
    RecoveryState.persistentCongestion rtt4 0 first ackedAfter lost
  let maxAdDuration := persistentCongestionDuration rtt4 10_000_000
  let lostStrict := spanLost 1 tStrict true true
  let lostEqual := spanLost 1 tEqual true true
  let pcAckBase : RecoveryState :=
    { RecoveryState.initial 1200 0 3 with rtt := rtt4, firstRttSample := some 0 }
  let pcAckSent (t : Time) : RecoveryState :=
    ((pcAckBase.onPacketSent 1 1 1200 true).onPacketSent 5 t 1200 true).onPacketSent
      10 t 1200 true
  let pcAck : ReceivedAck :=
    { ranges := [{ low := 10, high := 10 }], ackDelay := 0, largestAcked := 10 }
  let pcAckRtt : RttState :=
    { latestRtt := 4000, smoothedRtt := 4000, rttVar := 1500, minRtt := some 4000 }
  let pcAckStrictExpected : AckOutcome :=
    { state :=
        { rtt := pcAckRtt
          sent := []
          largestSent := some 10
          largestAcked := some 10
          lossTime := none
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 2400, ssthresh := some 6600,
              recoveryStartTime := some (tStrict + 4000), bytesInFlight := 0 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := some 0
          peerCompletedAddressValidation := true }
      acked := [mkPkt 10 tStrict true]
      lost := [mkPkt 1 1 true, mkPkt 5 tStrict true]
      persistentCongestion := true }
  let pcAckEqualExpected : AckOutcome :=
    { state :=
        { rtt := pcAckRtt
          sent := []
          largestSent := some 10
          largestAcked := some 10
          lossTime := none
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 6600, ssthresh := some 6600,
              recoveryStartTime := some (tEqual + 4000), bytesInFlight := 0 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := some 0
          peerCompletedAddressValidation := true }
      acked := [mkPkt 10 tEqual true]
      lost := [mkPkt 1 1 true, mkPkt 5 tEqual true]
      persistentCongestion := false }
  let hBase := RecoveryState.initial 1200 0 3
  let hSent1 := (hBase.onPacketSent 1 200 1200 true).onPacketSent 2 300 1200 true
  let hAck1 : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }], ackDelay := 0, largestAcked := 2 }
  let hAck1Expected : AckOutcome :=
    { state :=
        { rtt := { latestRtt := 700, smoothedRtt := 700, rttVar := 350,
                   minRtt := some 700 }
          sent := [mkPkt 1 200 true]
          largestSent := some 2
          largestAcked := some 2
          lossTime := some 1_000_200
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 13200, ssthresh := none,
              recoveryStartTime := none, bytesInFlight := 1200 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := [(1, 300)]
          firstRttSample := some 1000
          peerCompletedAddressValidation := true }
      acked := [mkPkt 2 300 true]
      lost := []
      persistentCongestion := false }
  let hAck1Result := hSent1.onAck 1000 hAck1 false
  let hAfterAck1 : RecoveryState :=
    match hAck1Result with
    | .ok o => o.state
    | .error _ => hBase
  let hSent2 :=
    ((hAfterAck1.onPacketSent 8 1001 1200 true).onPacketSent 9 1002 1200 true).onPacketSent
      7 3_002_838 1200 true
  let hAck2 : ReceivedAck :=
    { ranges := [{ low := 9, high := 9 }], ackDelay := 0, largestAcked := 9 }
  let hAck2Rtt : RttState :=
    { latestRtt := 2, smoothedRtt := 612, rttVar := 437, minRtt := some 2 }
  let hAck2Expected : AckOutcome :=
    { state :=
        { rtt := hAck2Rtt
          sent := [mkPkt 8 1001 true, mkPkt 7 3_002_838 true]
          largestSent := some 9
          largestAcked := some 9
          lossTime := some 1_001_001
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 7200, ssthresh := some 7200,
              recoveryStartTime := some 1004, bytesInFlight := 2400 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := [(8, 1002)]
          firstRttSample := some 1000
          peerCompletedAddressValidation := true }
      acked := [mkPkt 9 1002 true]
      lost := [mkPkt 1 200 true]
      persistentCongestion := false }
  let hAck2Result := hSent2.onAck 1004 hAck2 false
  let hAfterAck2 : RecoveryState :=
    match hAck2Result with
    | .ok o => o.state
    | .error _ => hAfterAck1
  let hTimeoutExpected : TimeoutOutcome :=
    { state :=
        { hAck2Expected.state with
          sent := []
          lossTime := none
          ackedAfter := []
          congestion :=
            { maxDatagramSize := 1200, cwnd := 3600, ssthresh := some 3600,
              recoveryStartTime := some 4_002_838, bytesInFlight := 0 } }
      lost := [mkPkt 8 1001 true, mkPkt 7 3_002_838 true]
      probe := false }
  let rbSent :=
    (((pcBase (some 0)).onPacketSent 8 1 1200 true).onPacketSent 2 100 1200 false).onPacketSent
      9 tStrict 1200 true
  let rbAck : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }], ackDelay := 0, largestAcked := 2 }
  let rbAckRes := rbSent.onAck tStrict rbAck false
  let rbAckExpected : AckOutcome :=
    { state :=
        { rtt := rtt4
          sent := [mkPkt 8 1 true, mkPkt 9 tStrict true]
          largestSent := some 9
          largestAcked := some 2
          lossTime := none
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 13200, ssthresh := none,
              recoveryStartTime := none, bytesInFlight := 2400 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := [(8, 100)]
          firstRttSample := some 0
          peerCompletedAddressValidation := true }
      acked := [mkPkt 2 100 false]
      lost := []
      persistentCongestion := false }
  let rbAfterAck : RecoveryState :=
    match rbAckRes with
    | .ok o => o.state
    | .error _ => rbSent
  let rbTimeoutState :=
    { rbAfterAck with largestAcked := some 9, lossTime := some nowStrict }
  let rbTimeoutExpected : TimeoutOutcome :=
    { state :=
        { rtt := rtt4
          sent := []
          largestSent := some 9
          largestAcked := some 9
          lossTime := none
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 6600, ssthresh := some 6600,
              recoveryStartTime := some nowStrict, bytesInFlight := 0 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := some 0
          peerCompletedAddressValidation := true }
      lost := [mkPkt 8 1 true, mkPkt 9 tStrict true]
      probe := false }
  let prSent (t2 : Time) : RecoveryState :=
    (((pcBase (some 0)).onPacketSent 8 1 1200 true).onPacketSent 2 t2 1200 false).onPacketSent
      9 tStrict 1200 true
  let prAck : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }], ackDelay := 0, largestAcked := 2 }
  let prAckExpected (t2 : Time) : AckOutcome :=
    { state :=
        { rtt := rtt4
          sent := [mkPkt 8 1 true, mkPkt 9 tStrict true]
          largestSent := some 9
          largestAcked := some 2
          lossTime := none
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 13200, ssthresh := none,
              recoveryStartTime := none, bytesInFlight := 2400 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := some 0
          peerCompletedAddressValidation := true }
      acked := [mkPkt 2 t2 false]
      lost := []
      persistentCongestion := false }
  let prTimeoutInput (t2 : Time) : RecoveryState :=
    match (prSent t2).onAck tStrict prAck false with
    | .ok o => { o.state with largestAcked := some 9, lossTime := some nowStrict }
    | .error _ => prSent t2
  let prTimeoutExpected : TimeoutOutcome :=
    { state :=
        { rtt := rtt4
          sent := []
          largestSent := some 9
          largestAcked := some 9
          lossTime := none
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 2400, ssthresh := some 6600,
              recoveryStartTime := some nowStrict, bytesInFlight := 0 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := some 0
          peerCompletedAddressValidation := true }
      lost := [mkPkt 8 1 true, mkPkt 9 tStrict true]
      probe := false }
  let curSent (t5 : Time) : RecoveryState :=
    (((pcBase (some 0)).onPacketSent 1 1 1200 true).onPacketSent 5 t5 1200 false).onPacketSent
      4 tStrict 1200 true
  let curAck : ReceivedAck :=
    { ranges := [{ low := 5, high := 5 }], ackDelay := 0, largestAcked := 5 }
  let curExpected (t5 : Time) (cwnd : Nat) (pc : Bool) : AckOutcome :=
    { state :=
        { rtt := rtt4
          sent := []
          largestSent := some 5
          largestAcked := some 5
          lossTime := none
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := cwnd, ssthresh := some 6600,
              recoveryStartTime := some nowStrict, bytesInFlight := 0 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := some 0
          peerCompletedAddressValidation := true }
      acked := [mkPkt 5 t5 false]
      lost := [mkPkt 1 1 true, mkPkt 4 tStrict true]
      persistentCongestion := pc }
  let sameAckBase (t5 : Time) : RecoveryState :=
    ((((pcBase (some 0)).onPacketSent 1 1 1200 true).onPacketSent 5 t5 1200 false).onPacketSent
      4 tStrict 1200 true).onPacketSent 8 50 1200 true
  let sameAck : ReceivedAck :=
    { ranges := [{ low := 5, high := 5 }], ackDelay := 0, largestAcked := 5 }
  let sameAckExpected (t5 : Time) (afterMap : List (Nat × Time)) (cwnd : Nat) (pc : Bool) :
      AckOutcome :=
    { state :=
        { rtt := rtt4
          sent := [mkPkt 8 50 true]
          largestSent := some 8
          largestAcked := some 5
          lossTime := none
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := cwnd, ssthresh := some 6600,
              recoveryStartTime := some nowStrict, bytesInFlight := 1200 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := afterMap
          firstRttSample := some 0
          peerCompletedAddressValidation := true }
      acked := [mkPkt 5 t5 false]
      lost := [mkPkt 1 1 true, mkPkt 4 tStrict true]
      persistentCongestion := pc }
  [ checkEq "pto/initial-base" 1_024_000_000 (RttState.ptoBase RttState.initial 25_000_000)
  , checkEq "pto/initial-count0" 1_024_000_000 (RttState.pto RttState.initial 25_000_000 0)
  , checkEq "pto/initial-count1" 2_048_000_000 (RttState.pto RttState.initial 25_000_000 1)
  , checkEq "pto/initial-count3" 8_192_000_000 (RttState.pto RttState.initial 25_000_000 3)
  , checkEq "pto/initial-no-maxAckDelay" 999_000_000 (RttState.pto RttState.initial 0 0)
  , checkEq "pto/granularity-floor" 1_004_000 (RttState.pto rtt4 0 0)
  , checkEq "pto/granularity-floor-count2" 4_016_000 (RttState.pto rtt4 0 2)
  , checkEq "pto/granularity-floor-with-maxAckDelay" 52_008_000
      (RttState.pto rtt4 25_000_000 1)
  , checkEq "persistentCongestionDuration/initial" 3_072_000_000
      (persistentCongestionDuration RttState.initial 25_000_000)
  , checkEq "persistentCongestionDuration/rtt4" 3_012_000
      (persistentCongestionDuration rtt4 0)
  , checkEq "ptoDeadline/none-empty" none st0.ptoDeadline
  , checkEq "ptoDeadline/none-nonEliciting" none
      (st0.onPacketSent 2 500 100 false).ptoDeadline
  , checkEq "ptoDeadline/single" (some 1_024_000_100) stSent.ptoDeadline
  , checkEq "ptoDeadline/ignores-later-nonEliciting" (some 1_024_000_100)
      stMixed.ptoDeadline
  , checkEq "timeout/probe-increments"
      { state := { stMixed with ptoCount := 1 }, lost := [], probe := true }
      (stMixed.onTimeout 1000)
  , checkEq "timeout/future-lossTime-probe"
      { state := { stFuture with ptoCount := 1 }, lost := [], probe := true }
      (stFuture.onTimeout 4_999_999)
  , checkEq "timeout/after-probe-ptoDeadline" (some 2_048_000_100)
      (stMixed.onTimeout 1000).state.ptoDeadline
  , checkEq "timeout/loss-expiry" lossExpected (lossState.onTimeout 1_500_000)
  , checkEq "pc/predicate-strict" true (pcPred (some 0) [] lostStrict)
  , checkEq "pc/predicate-equal-control" false (pcPred (some 0) [] lostEqual)
  , checkEq "pc/predicate-one-ae-first" false
      (pcPred (some 0) [] (spanLost 1 tStrict true false))
  , checkEq "pc/predicate-one-ae-second" false
      (pcPred (some 0) [] (spanLost 1 tStrict false true))
  , checkEq "pc/predicate-both-non-ae" false
      (pcPred (some 0) [] (spanLost 1 tStrict false false))
  , checkEq "pc/predicate-single-lost" false
      (pcPred (some 0) [] [mkPkt 5 tStrict true])
  , checkEq "pc/predicate-acked-between" false
      (pcPred (some 0) [(1, 1_500_000)] lostStrict)
  , checkEq "pc/predicate-acked-at-endpoint" true
      (pcPred (some 0) [(1, 1)] lostStrict)
  , checkEq "pc/predicate-acked-at-q-endpoint" true
      (pcPred (some 0) [(1, tStrict)] lostStrict)
  , checkEq "pc/predicate-acked-strictly-between-100" false
      (pcPred (some 0) [(1, 100)] lostStrict)
  , checkEq "pc/predicate-acked-before-control" true
      (pcPred (some 0) [(1, 0)] lostStrict)
  , checkEq "pc/predicate-acked-after-control" true
      (pcPred (some 0) [(1, 4_000_000)] lostStrict)
  , checkEq "pc/predicate-no-prior-sample" false
      (pcPred none [] lostStrict)
  , checkEq "pc/predicate-endpoint-before-sample" false
      (pcPred (some 2_000_000) [] lostStrict)
  , checkEq "pc/predicate-both-before-sample" false
      (pcPred (some 10_000_000) [] lostStrict)
  , checkEq "pc/predicate-endpoint-at-sample" false
      (pcPred (some 1) [] lostStrict)
  , checkEq "persistentCongestionDuration/maxAckDelay" 33_012_000 maxAdDuration
  , checkEq "pc/maxAckDelay-below-duration" false
      (RecoveryState.persistentCongestion rtt4 10_000_000 (some 0) [] lostStrict)
  , checkEq "pc/maxAckDelay-equal-duration-control" false
      (RecoveryState.persistentCongestion rtt4 10_000_000 (some 0) []
        (spanLost 1 (1 + maxAdDuration) true true))
  , checkEq "pc/maxAckDelay-strictly-greater" true
      (RecoveryState.persistentCongestion rtt4 10_000_000 (some 0) []
        (spanLost 1 (1 + maxAdDuration + 1) true true))
  , checkEq "timeout/persistent-congestion-strict"
      (pcTimeoutExpected (pcState2 (some 0) true true tStrict) nowStrict 2400
        [mkPkt 1 1 true, mkPkt 5 tStrict true])
      ((pcState2 (some 0) true true tStrict).onTimeout nowStrict)
  , checkEq "timeout/persistent-congestion-equal-control"
      (pcTimeoutExpected (pcState2 (some 0) true true tEqual) nowEqual 6000
        [mkPkt 1 1 true, mkPkt 5 tEqual true])
      ((pcState2 (some 0) true true tEqual).onTimeout nowEqual)
  , checkEq "timeout/persistent-congestion-no-prior-sample"
      (pcTimeoutExpected (pcState2 none true true tStrict) nowStrict 6000
        [mkPkt 1 1 true, mkPkt 5 tStrict true])
      ((pcState2 none true true tStrict).onTimeout nowStrict)
  , checkEq "timeout/persistent-congestion-endpoint-before-sample"
      (pcTimeoutExpected (pcState2 (some 2_000_000) true true tStrict) nowStrict 6000
        [mkPkt 1 1 true, mkPkt 5 tStrict true])
      ((pcState2 (some 2_000_000) true true tStrict).onTimeout nowStrict)
  , checkEq "timeout/persistent-congestion-both-before-sample"
      (pcTimeoutExpected (pcState2 (some 10_000_000) true true tStrict) nowStrict 6000
        [mkPkt 1 1 true, mkPkt 5 tStrict true])
      ((pcState2 (some 10_000_000) true true tStrict).onTimeout nowStrict)
  , checkEq "timeout/persistent-congestion-non-ae-endpoint"
      (pcTimeoutExpected (pcState2 (some 0) true false tStrict) nowStrict 6000
        [mkPkt 1 1 true, mkPkt 5 tStrict false])
      ((pcState2 (some 0) true false tStrict).onTimeout nowStrict)
  , checkEq "timeout/persistent-congestion-non-ae-early-endpoint"
      (pcTimeoutExpected (pcState2 (some 0) false true tStrict) nowStrict 6000
        [mkPkt 1 1 false, mkPkt 5 tStrict true])
      ((pcState2 (some 0) false true tStrict).onTimeout nowStrict)
  , checkEq "timeout/persistent-congestion-both-non-ae"
      (pcTimeoutExpected (pcState2 (some 0) false false tStrict) nowStrict 6000
        [mkPkt 1 1 false, mkPkt 5 tStrict false])
      ((pcState2 (some 0) false false tStrict).onTimeout nowStrict)
  , checkEq "timeout/persistent-congestion-acked-between"
      (pcTimeoutExpected ackedBetweenState nowStrict 6000
        [mkPkt 1 1 true, mkPkt 5 tStrict true])
      (ackedBetweenState.onTimeout nowStrict)
  , checkEq "timeout/persistent-congestion-acked-before-control"
      (pcTimeoutExpected ackedBeforeState nowStrict 2400
        [mkPkt 1 1 true, mkPkt 5 tStrict true])
      (ackedBeforeState.onTimeout nowStrict)
  , checkEq "timeout/persistent-congestion-acked-after-control"
      (pcTimeoutExpected ackedAfterState nowStrict 2400
        [mkPkt 1 1 true, mkPkt 5 tStrict true])
      (ackedAfterState.onTimeout nowStrict)
  , checkEq "timeout/persistent-congestion-remaining-span-control"
      remainingSpanExpected
      (remainingSpanState.onTimeout nowStrict)
  ]
  ++ checkAckOk "onAck/persistent-congestion-strict" pcAckStrictExpected
      ((pcAckSent tStrict).onAck (tStrict + 4000) pcAck false)
  ++ checkAckOk "onAck/persistent-congestion-equal-control" pcAckEqualExpected
      ((pcAckSent tEqual).onAck (tEqual + 4000) pcAck false)
  ++ checkAckOk "history/persistent-congestion-retained-ack-1" hAck1Expected
      hAck1Result
  ++ checkAckOk "history/persistent-congestion-retained-ack-2" hAck2Expected
      hAck2Result
  ++ [ checkEq "history/persistent-congestion-retained-timeout" hTimeoutExpected
        (hAfterAck2.onTimeout 4_002_838)
     ]
  ++ checkAckOk "history/retained-between-ack" rbAckExpected rbAckRes
  ++ [ checkEq "history/retained-between-timeout" rbTimeoutExpected
         (rbTimeoutState.onTimeout nowStrict)
     , checkBool "history/retained-between-ack/well-formed"
         (decide (RecoveryState.WellFormed rbAfterAck))
     ]
  ++ checkAckOk "history/pruned-before-ack-0" (prAckExpected 0)
      ((prSent 0).onAck tStrict prAck false)
  ++ checkAckCases "history/pruned-before-ack-0/fields" (fun o =>
      [ checkEq "pruned-before/ackedAfter" [] o.state.ackedAfter
      , checkBool "pruned-before/well-formed" (decide (RecoveryState.WellFormed o.state))
      ]) ((prSent 0).onAck tStrict prAck false)
  ++ [ checkEq "history/pruned-before-timeout-0" prTimeoutExpected
         ((prTimeoutInput 0).onTimeout nowStrict)
     ]
  ++ checkAckOk "history/pruned-equal-boundary-ack-1" (prAckExpected 1)
      ((prSent 1).onAck tStrict prAck false)
  ++ [ checkEq "history/pruned-equal-boundary-timeout-1" prTimeoutExpected
         ((prTimeoutInput 1).onTimeout nowStrict)
     ]
  ++ checkAckOk "history/current-ack-between" (curExpected 100 6600 false)
      ((curSent 100).onAck nowStrict curAck false)
  ++ checkAckOk "history/current-ack-before-control" (curExpected 0 2400 true)
      ((curSent 0).onAck nowStrict curAck false)
  ++ checkAckOk "history/current-ack-equal-boundary-control"
      (curExpected tStrict 2400 true)
      ((curSent tStrict).onAck nowStrict curAck false)
  ++ checkAckOk "same-ack/between-updates-remaining"
      (sameAckExpected 100 [(8, 100)] 6600 false)
      ((sameAckBase 100).onAck nowStrict sameAck false)
  ++ checkAckOk "same-ack/before-control"
      (sameAckExpected 0 [] 2400 true)
      ((sameAckBase 0).onAck nowStrict sameAck false)
  ++ checkAckOk "same-ack/equal-boundary-control"
      (sameAckExpected tStrict [(8, tStrict)] 2400 true)
      ((sameAckBase tStrict).onAck nowStrict sameAck false)

/-- NewReno initial window, slow start, congestion avoidance, loss, recovery and minimum window. -/
def newrenoCases : List CheckCase :=
  let c0 := CongestionState.initial 1200
  let c5 := c0.onSent 5000
  let lost1 : SentPacket :=
    { packetNumber := 1, sentAt := 100, size := 1200, ackEliciting := true }
  let cRec : CongestionState :=
    { maxDatagramSize := 1200, cwnd := 6000, ssthresh := some 6000,
      recoveryStartTime := some 2000, bytesInFlight := 3800 }
  let cMin : CongestionState :=
    { maxDatagramSize := 1200, cwnd := 2400, ssthresh := none,
      recoveryStartTime := none, bytesInFlight := 2000 }
  let cAvoid : CongestionState :=
    { maxDatagramSize := 1200, cwnd := 13000, ssthresh := some 12000,
      recoveryStartTime := none, bytesInFlight := 5000 }
  let cSlowBoundary : CongestionState :=
    { maxDatagramSize := 1200, cwnd := 11999, ssthresh := some 12000,
      recoveryStartTime := none, bytesInFlight := 5000 }
  let cAvoidBoundary : CongestionState :=
    { maxDatagramSize := 1200, cwnd := 12000, ssthresh := some 12000,
      recoveryStartTime := none, bytesInFlight := 5000 }
  [ checkEq "initial/state"
      { maxDatagramSize := 1200, cwnd := 12000, ssthresh := none,
        recoveryStartTime := none, bytesInFlight := 0 }
      c0
  , checkEq "initialWindow/1200" 12000 (kInitialWindow 1200)
  , checkEq "initialWindow/2000" 14720 (kInitialWindow 2000)
  , checkEq "initialWindow/500" 5000 (kInitialWindow 500)
  , checkEq "minimumWindow/1200" 2400 (kMinimumWindow 1200)
  , checkEq "canSend/empty" true c0.canSend
  , checkEq "canSend/below" true (c0.onSent 11999).canSend
  , checkEq "canSend/at-cwnd" false (c0.onSent 12000).canSend
  , checkEq "canSend/above" false (c0.onSent 12001).canSend
  , checkEq "onSent/bytes" 5000 c5.bytesInFlight
  , checkEq "slow-start/state"
      { maxDatagramSize := 1200, cwnd := 13000, ssthresh := none,
        recoveryStartTime := none, bytesInFlight := 4000 }
      (c5.onPacketAcked 100 1000)
  , checkEq "slow-start/below-ssthresh-cwnd" 12999
      (cSlowBoundary.onPacketAcked 100 1000).cwnd
  , checkEq "congestion-avoidance/state"
      { maxDatagramSize := 1200, cwnd := 13092, ssthresh := some 12000,
        recoveryStartTime := none, bytesInFlight := 4000 }
      (cAvoid.onPacketAcked 100 1000)
  , checkEq "congestion-avoidance/at-ssthresh-cwnd" 12100
      (cAvoidBoundary.onPacketAcked 100 1000).cwnd
  , checkEq "loss/state"
      { maxDatagramSize := 1200, cwnd := 6000, ssthresh := some 6000,
        recoveryStartTime := some 2000, bytesInFlight := 3800 }
      (c5.onPacketsLost 2000 [lost1])
  , checkEq "loss/empty-control" c5 (c5.onPacketsLost 2000 [])
  , checkEq "inRecovery/at-start" true (cRec.inCongestionRecovery 2000)
  , checkEq "inRecovery/before-start" true (cRec.inCongestionRecovery 1999)
  , checkEq "inRecovery/after-start" false (cRec.inCongestionRecovery 2001)
  , checkEq "inRecovery/none" false (c5.inCongestionRecovery 0)
  , checkEq "recovery/suppressed-at-start"
      { maxDatagramSize := 1200, cwnd := 6000, ssthresh := some 6000,
        recoveryStartTime := some 2000, bytesInFlight := 2800 }
      (cRec.onPacketAcked 2000 1000)
  , checkEq "recovery/suppressed-before-start" 6000
      (cRec.onPacketAcked 1999 1000).cwnd
  , checkEq "recovery/exit-after-start"
      { maxDatagramSize := 1200, cwnd := 6200, ssthresh := some 6000,
        recoveryStartTime := none, bytesInFlight := 2800 }
      (cRec.onPacketAcked 2001 1000)
  , checkEq "loss/in-recovery-suppressed"
      { maxDatagramSize := 1200, cwnd := 6000, ssthresh := some 6000,
        recoveryStartTime := some 2000, bytesInFlight := 2600 }
      (cRec.onPacketsLost 3000
        [{ packetNumber := 2, sentAt := 2000, size := 1200, ackEliciting := true }])
  , checkEq "loss/after-recovery-new-epoch"
      { maxDatagramSize := 1200, cwnd := 3000, ssthresh := some 3000,
        recoveryStartTime := some 3000, bytesInFlight := 2600 }
      (cRec.onPacketsLost 3000
        [{ packetNumber := 2, sentAt := 2001, size := 1200, ackEliciting := true }])
  , checkEq "minimum/loss-clamp"
      { maxDatagramSize := 1200, cwnd := 2400, ssthresh := some 1200,
        recoveryStartTime := some 100, bytesInFlight := 800 }
      (cMin.onPacketsLost 100
        [{ packetNumber := 1, sentAt := 50, size := 1200, ackEliciting := true }])
  , checkEq "minimum/persistent-congestion"
      { maxDatagramSize := 1200, cwnd := 2400, ssthresh := none,
        recoveryStartTime := none, bytesInFlight := 5000 }
      (CongestionState.onPersistentCongestion c5)
  , checkEq "persistent-congestion/keeps-recovery-epoch"
      { maxDatagramSize := 1200, cwnd := 2400, ssthresh := some 6000,
        recoveryStartTime := some 2000, bytesInFlight := 3800 }
      (CongestionState.onPersistentCongestion cRec)
  ]

def groups : List CheckGroup :=
  [ { name := "recovery/rtt", cases := rttCases }
  , { name := "recovery/loss", cases := lossCases }
  , { name := "recovery/pto", cases := ptoCases }
  , { name := "recovery/newreno", cases := newrenoCases }
  ]

end Recovery
end Vectors
end QuicCheck
