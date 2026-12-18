import Quic
import QuicCheck.Check

/-!
# Recovery vectors

Hand-derived explicit-clock vectors for RTT sampling and EWMA updates, loss thresholds and
bytes-in-flight accounting, PTO and persistent congestion, and NewReno congestion transitions.
Every time is an explicit `Time` input; boundary cases and just-inside controls are paired in
the same groups.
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
  let convertBase : RecoveryState :=
    { RecoveryState.initial 1200 25_000_000 3 with rtt := s1 }
  let convertSent := convertBase.onPacketSent 1 2000 1200 true
  let convertAck : ReceivedAck :=
    { ranges := [{ low := 1, high := 1 }], ackDelay := 3, largestAcked := 1 }
  let clampAck : ReceivedAck :=
    { ranges := [{ low := 1, high := 1 }], ackDelay := 30_000, largestAcked := 1 }
  let convertedRtt : RttState :=
    { latestRtt := 9000, smoothedRtt := 4625, rttVar := 2750, minRtt := some 4000 }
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
      { latestRtt := 9000, smoothedRtt := 4625, rttVar := 2750, minRtt := some 4000 }
      delayed
  , checkEq "ewma/confirmed-delay-above-cap"
      { latestRtt := 12000, smoothedRtt := 5000, rttVar := 3500, minRtt := some 4000 }
      confirmedCap
  , checkEq "ewma/confirmed-subtracts-delay"
      { latestRtt := 8000, smoothedRtt := 4500, rttVar := 2500, minRtt := some 4000 }
      confirmedSub
  , checkEq "ewma/raw-minimum-updates"
      { latestRtt := 3000, smoothedRtt := 3875, rttVar := 1750, minRtt := some 3000 }
      rawMin
  , checkEq "ewma/repeat-deterministic" delayed
      (RttState.update s1 2000 14000 3000 true 25_000_000)
  , checkEq "lossDelay/initial" 374_625_000 (RttState.lossDelay RttState.initial)
  , checkEq "lossDelay/granularity-floor" 1_000_000 (RttState.lossDelay s1)
  , checkEq "lossDelay/above-granularity" 1_125_000 (RttState.lossDelay largeRtt)
  ]
  ++ checkAckCases "onAck/ackDelay-micros-to-ns" (fun o =>
      [ checkEq "onAck/rtt" convertedRtt o.state.rtt
      , checkEq "onAck/acked" [1] (o.acked.map SentPacket.packetNumber)
      , checkEq "onAck/lost" [] o.lost
      , checkEq "onAck/remaining" [] (o.state.sent.map SentPacket.packetNumber)
      , checkEq "onAck/bytesInFlight" 0 o.state.congestion.bytesInFlight
      ]) (convertSent.onAck 14000 convertAck true)
  ++ checkAckCases "onAck/ackDelay-clamped-to-maxAckDelay" (fun o =>
      [ checkEq "onAck-clamped/rtt" clampedRtt o.state.rtt
      , checkEq "onAck-clamped/acked" [1] (o.acked.map SentPacket.packetNumber)
      , checkEq "onAck-clamped/lost" [] o.lost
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

/-- Loss packet- and time-threshold boundaries, ACK/lost partition, bytes in flight and refusals. -/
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
          ackDelayExponent := 3 }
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
          ackDelayExponent := 3 }
      acked := [p1]
      lost := []
      persistentCongestion := false }
  let ptoBase := { RecoveryState.initial 1200 25_000_000 3 with ptoCount := 2 }
  let nonAe := ptoBase.onPacketSent 3 100 800 false
  let ack3 : ReceivedAck :=
    { ranges := [{ low := 3, high := 3 }], ackDelay := 0, largestAcked := 3 }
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
      , checkEq "ptoCount-preserved" 2 o.state.ptoCount
      , checkEq "acked-packetNumbers" [3] (o.acked.map SentPacket.packetNumber)
      , checkEq "nonAe/ack-remaining-sent" [] o.state.sent
      , checkEq "nonAe/ack-bytesInFlight" 0 o.state.congestion.bytesInFlight
      , checkEq "nonAe/ack-lost" [] o.lost
      , checkBool "nonAe/ack-well-formed" (decide (RecoveryState.WellFormed o.state))
      ]) (nonAe.onAck 200 ack3 false)

/-- PTO formula, backoff, probe expiry, loss-time expiry and persistent congestion. -/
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
  let dur0 := persistentCongestionDuration RttState.initial 0
  let lostE (t : Time) (ae : Bool) : List SentPacket :=
    [{ packetNumber := 5, sentAt := t, size := 1200, ackEliciting := ae }]
  let early : SentPacket :=
    { packetNumber := 1, sentAt := 0, size := 1200, ackEliciting := true }
  let base0 := RecoveryState.initial 1200 0 3
  let pcSent (eSent : Time) :=
    (base0.onPacketSent 1 0 1200 true).onPacketSent 5 eSent 1200 true
  let pcState (eSent : Time) : RecoveryState :=
    { pcSent eSent with largestAcked := some 5, lossTime := some 0 }
  let pcExpected (eSent now cwnd : Nat) : TimeoutOutcome :=
    let s := pcSent eSent
    { state :=
        { s with
          sent := []
          largestAcked := some 5
          lossTime := none
          congestion :=
            { maxDatagramSize := 1200, cwnd := cwnd, ssthresh := some 6000,
              recoveryStartTime := some now, bytesInFlight := 0 } }
      lost :=
        [ { packetNumber := 1, sentAt := 0, size := 1200, ackEliciting := true }
        , { packetNumber := 5, sentAt := eSent, size := 1200, ackEliciting := true } ]
      probe := false }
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
  , checkEq "pc/strictly-greater" true
      (RecoveryState.persistentCongestion RttState.initial 0 (lostE (dur0 + 1) true) [early])
  , checkEq "pc/equal-duration-control" false
      (RecoveryState.persistentCongestion RttState.initial 0 (lostE dur0 true) [early])
  , checkEq "pc/non-ack-eliciting-control" false
      (RecoveryState.persistentCongestion RttState.initial 0 (lostE (dur0 + 1) false) [early])
  , checkEq "pc/span-after-e-control" false
      (RecoveryState.persistentCongestion RttState.initial 0
        [{ packetNumber := 5, sentAt := 100, size := 1200, ackEliciting := true }]
        [{ packetNumber := 1, sentAt := dur0 + 101, size := 1200, ackEliciting := true }])
  , checkEq "timeout/persistent-congestion-strict"
      (pcExpected (dur0 + 1) (dur0 + 1 + 374_625_000) 2400)
      ((pcState (dur0 + 1)).onTimeout (dur0 + 1 + 374_625_000))
  , checkEq "timeout/persistent-congestion-equal-control"
      (pcExpected dur0 (dur0 + 374_625_000) 6000)
      ((pcState dur0).onTimeout (dur0 + 374_625_000))
  ]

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
