import Quic
import QuicCheck.Check

/-!
# Behavior contracts for `Quic.Recovery`

Public-API contract scenarios for RFC 9002 RTT and EWMA estimation, packet- and time-threshold
loss detection with bytes-in-flight accounting and ACK refusals, PTO and persistent-congestion
timing, and NewReno congestion-window transitions. All `Time` and `maxAckDelay` inputs are
explicit nanoseconds; `ReceivedAck.ackDelay` is microseconds and `onAck` converts it to
nanoseconds through `ackRtt` before RTT arithmetic. RTT sampling follows RFC 9002 §5.1: `onAck`
updates `rtt` only when the newly acknowledged packets contain the ACK's `largestAcked` packet
and at least one newly acknowledged packet is ack-eliciting, sampling only the largest
acknowledged packet's `sentAt`; otherwise `rtt` is unchanged. An ACK newly acknowledging only
non-ack-eliciting packets neither updates the RTT nor resets `ptoCount`. `RecoveryState.sent` is
the in-flight sent-packet list: callers submit ack-eliciting packets and non-ack-eliciting
PADDING-bearing in-flight packets through `onPacketSent`, while ACK-only packets are never
submitted and do not enter `sent`, `bytesInFlight`, or `largestSent`. A submitted
non-ack-eliciting in-flight packet is counted in `sent` and `bytesInFlight`, ignored by
`ptoDeadline`, and cannot be the lost ack-eliciting packet that triggers persistent congestion.
Valid controls accompany the boundary and refusal cases in the same groups.
-/

namespace QuicCheck
namespace Contracts
namespace Recovery

open Quic
open QuicCheck

private def ackErr (e : AckError) : Except AckError AckOutcome := .error e

private def outcomeChecks (label : String) (prior : RecoveryState) (o : AckOutcome) :
    List CheckCase :=
  [ checkBool s!"{label}/well-formed" (decide (RecoveryState.WellFormed o.state))
  , checkBool s!"{label}/acked-lost-disjoint"
      (o.acked.all (fun p => o.lost.all (fun q =>
        decide (p.packetNumber ≠ q.packetNumber))))
  , checkBool s!"{label}/acked-subset-of-prior"
      (o.acked.all (fun p => prior.sent.any (fun q => q == p)))
  , checkBool s!"{label}/lost-subset-of-prior"
      (o.lost.all (fun p => prior.sent.any (fun q => q == p)))
  , checkEq s!"{label}/remaining-bytes-eq-sent-sum"
      (RecoveryState.sentBytes o.state.sent) o.state.congestion.bytesInFlight
  , checkEq s!"{label}/bytes-decrease-eq-acked-plus-lost"
      (RecoveryState.sentBytes prior.sent - o.state.congestion.bytesInFlight)
      (RecoveryState.sentBytes (o.acked ++ o.lost))
  ]

private def expectAck (label : String) (prior : RecoveryState) (expected : AckOutcome)
    (result : Except AckError AckOutcome) : List CheckCase :=
  match result with
  | .error e =>
      [ { label := s!"{label}/ok"
          passed := false
          detail := s!"expected ok {reprStr expected}, observed error {reprStr e}" } ]
  | .ok o =>
      [ checkEq s!"{label}/outcome" expected o
      , checkEq s!"{label}/acked-packetNumbers"
          (expected.acked.map SentPacket.packetNumber) (o.acked.map SentPacket.packetNumber)
      , checkEq s!"{label}/lost-packetNumbers"
          (expected.lost.map SentPacket.packetNumber) (o.lost.map SentPacket.packetNumber)
      , checkEq s!"{label}/remaining-packetNumbers"
          (expected.state.sent.map SentPacket.packetNumber)
          (o.state.sent.map SentPacket.packetNumber)
      ]
      ++ outcomeChecks label prior o

private def expectAckError (label : String) (expected : AckError)
    (result : Except AckError AckOutcome) : CheckCase :=
  checkEq label (ackErr expected) result

/-- Scenario 1: RTT and EWMA estimation.

Starting from `RttState.initial` or a state with one sample, `RttState.update` sets the first
sample to the raw elapsed time without subtracting ACK delay, then applies the 7/8 smoothed-RTT
and 3/4 RTT-variance EWMA with the ACK delay ignored when the handshake is unconfirmed, clamped
to `maxAckDelay` when confirmed, and subtracted only when the raw sample is at least
`minRtt + delay`. Direct `RttState.update` inputs are nanoseconds. Driven through
`RecoveryState.onAck`, `ReceivedAck.ackDelay` is microseconds and is multiplied by 1000 before
entering the nanosecond estimator, while `now` and `maxAckDelay` remain nanoseconds. `minRtt`
tracks the raw sample, and repeated calls with identical inputs give identical states. RTT
sampling follows RFC 9002 §5.1: `onAck` updates the estimator only when the newly acknowledged
packets contain `ack.largestAcked` and at least one of them is ack-eliciting, and the sample
uses only the largest acknowledged packet's `sentAt`; otherwise the estimator is unchanged. The
`onAck` µs→ns cases newly acknowledge an ack-eliciting packet as `largestAcked`, and the
sample-gating controls cover an already-acknowledged largest packet, non-ack-eliciting-only
acknowledgement with its ack-eliciting control, and a newly acknowledged non-ack-eliciting
largest packet paired with another newly acknowledged ack-eliciting packet.
-/
def rttCases : List CheckCase :=
  let s0 := RttState.initial
  let s1 : RttState :=
    { latestRtt := 4000, smoothedRtt := 4000, rttVar := 2000, minRtt := some 4000 }
  let firstExpected : RttState := s1
  let unconfirmed := RttState.update s1 2000 14000 3_000_000 false 25_000_000
  let belowCap := RttState.update s1 2000 14000 3000 true 25_000_000
  let aboveCap := RttState.update s1 2000 30_000_000 30_000_000 true 25_000_000
  let cappedNoSubtract := RttState.update s1 2000 14000 30_000_000 true 25_000_000
  let rawMinimum := RttState.update s1 2000 5000 1000 true 25_000_000
  let ackPacket : SentPacket :=
    { packetNumber := 1, sentAt := 2_000, size := 1200, ackEliciting := true }
  let ackPrior : RecoveryState :=
    { rtt := s1
      sent := [ackPacket]
      largestSent := some 1
      largestAcked := none
      lossTime := none
      ptoCount := 0
      congestion :=
        { CongestionState.initial 1200 with bytesInFlight := 1200 }
      maxAckDelay := 25_000_000
      ackDelayExponent := 3 }
  let onAckFor (delayMicros : Nat) : Except AckError AckOutcome :=
    ackPrior.onAck 14_000
      { ranges := [{ low := 1, high := 1 }], ackDelay := delayMicros, largestAcked := 1 }
      true
  let onAckExpected (rtt : RttState) : AckOutcome :=
    { state :=
        { rtt := rtt
          sent := []
          largestSent := some 1
          largestAcked := some 1
          lossTime := none
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 13200, ssthresh := none,
              recoveryStartTime := none, bytesInFlight := 0 }
          maxAckDelay := 25_000_000
          ackDelayExponent := 3 }
      acked := [ackPacket]
      lost := []
      persistentCongestion := false }
  [ checkEq "initial/state"
      { latestRtt := 0, smoothedRtt := 333_000_000, rttVar := 166_500_000, minRtt := none }
      s0
  , checkEq "first/unconfirmed" firstExpected
      (RttState.update s0 1000 5000 25_000 false 25_000_000)
  , checkEq "first/confirmed-ignores-delay" firstExpected
      (RttState.update s0 1000 5000 1000 true 25_000_000)
  , checkEq "ewma/unconfirmed-ignores-delay"
      { latestRtt := 12000, smoothedRtt := 5000, rttVar := 3500, minRtt := some 4000 }
      unconfirmed
  , checkEq "ewma/confirmed-delay-below-cap"
      { latestRtt := 9000, smoothedRtt := 4625, rttVar := 2750, minRtt := some 4000 }
      belowCap
  , checkEq "ewma/confirmed-delay-above-cap"
      { latestRtt := 4_998_000, smoothedRtt := 628_250, rttVar := 1_250_000,
        minRtt := some 4000 }
      aboveCap
  , checkEq "ewma/capped-delay-not-subtracted-below-threshold"
      { latestRtt := 12000, smoothedRtt := 5000, rttVar := 3500, minRtt := some 4000 }
      cappedNoSubtract
  , checkEq "ewma/minRtt-from-raw-sample"
      { latestRtt := 3000, smoothedRtt := 3875, rttVar := 1750, minRtt := some 3000 }
      rawMinimum
  , checkEq "ewma/repeated-call-deterministic" belowCap
      (RttState.update s1 2000 14000 3000 true 25_000_000)
  ]
  ++ expectAck "onAck/micros-to-nanoseconds" ackPrior
      (onAckExpected
        { latestRtt := 9000, smoothedRtt := 4625, rttVar := 2750, minRtt := some 4000 })
      (onAckFor 3)
  ++ expectAck "onAck/clamped-delay-not-subtracted" ackPrior
      (onAckExpected
        { latestRtt := 12000, smoothedRtt := 5000, rttVar := 3500, minRtt := some 4000 })
      (onAckFor 30_000)
  ++
    let prior0 := RecoveryState.initial 1200 0 3
    let g1p1 : SentPacket :=
      { packetNumber := 1, sentAt := 2_000, size := 1200, ackEliciting := true }
    let g1Sent :=
      (prior0.onPacketSent 1 2_000 1200 true).onPacketSent 2 3_000 1200 true
    let g1Ack1 : ReceivedAck :=
      { ranges := [{ low := 2, high := 2 }], ackDelay := 0, largestAcked := 2 }
    let g1State :=
      match g1Sent.onAck 4_000 g1Ack1 false with
      | .ok o => o.state
      | .error _ => prior0
    let g1Ack2 : ReceivedAck :=
      { ranges := [{ low := 2, high := 2 }, { low := 1, high := 1 }]
        ackDelay := 0
        largestAcked := 2 }
    let g1Expected : AckOutcome :=
      { state :=
          { rtt := { latestRtt := 1000, smoothedRtt := 1000, rttVar := 500,
                     minRtt := some 1000 }
            sent := []
            largestSent := some 2
            largestAcked := some 2
            lossTime := none
            ptoCount := 0
            congestion :=
              { maxDatagramSize := 1200, cwnd := 14400, ssthresh := none,
                recoveryStartTime := none, bytesInFlight := 0 }
            maxAckDelay := 0
            ackDelayExponent := 3 }
        acked := [g1p1]
        lost := []
        persistentCongestion := false }
    let g2base := { RecoveryState.initial 1200 0 3 with rtt := s1 }
    let g2NonAe : SentPacket :=
      { packetNumber := 9, sentAt := 2_000, size := 100, ackEliciting := false }
    let g2SentNonAe := g2base.onPacketSent 9 2_000 100 false
    let g2Ack9 : ReceivedAck :=
      { ranges := [{ low := 9, high := 9 }], ackDelay := 0, largestAcked := 9 }
    let g2NonAeExpected : AckOutcome :=
      { state :=
          { rtt := s1
            sent := []
            largestSent := some 9
            largestAcked := some 9
            lossTime := none
            ptoCount := 0
            congestion :=
              { maxDatagramSize := 1200, cwnd := 12100, ssthresh := none,
                recoveryStartTime := none, bytesInFlight := 0 }
            maxAckDelay := 0
            ackDelayExponent := 3 }
        acked := [g2NonAe]
        lost := []
        persistentCongestion := false }
    let g2Ae : SentPacket :=
      { packetNumber := 10, sentAt := 2_000, size := 100, ackEliciting := true }
    let g2SentAe := g2base.onPacketSent 10 2_000 100 true
    let g2Ack10 : ReceivedAck :=
      { ranges := [{ low := 10, high := 10 }], ackDelay := 0, largestAcked := 10 }
    let g2AeExpected : AckOutcome :=
      { state :=
          { rtt := { latestRtt := 12000, smoothedRtt := 5000, rttVar := 3500,
                     minRtt := some 4000 }
            sent := []
            largestSent := some 10
            largestAcked := some 10
            lossTime := none
            ptoCount := 0
            congestion :=
              { maxDatagramSize := 1200, cwnd := 12100, ssthresh := none,
                recoveryStartTime := none, bytesInFlight := 0 }
            maxAckDelay := 0
            ackDelayExponent := 3 }
        acked := [g2Ae]
        lost := []
        persistentCongestion := false }
    let g3p1 : SentPacket :=
      { packetNumber := 1, sentAt := 5_000, size := 1200, ackEliciting := true }
    let g3p2 : SentPacket :=
      { packetNumber := 2, sentAt := 2_000, size := 1200, ackEliciting := false }
    let g3Sent :=
      (g2base.onPacketSent 1 5_000 1200 true).onPacketSent 2 2_000 1200 false
    let g3Ack : ReceivedAck :=
      { ranges := [{ low := 2, high := 2 }, { low := 1, high := 1 }]
        ackDelay := 0
        largestAcked := 2 }
    let g3Expected : AckOutcome :=
      { state :=
          { rtt := { latestRtt := 12000, smoothedRtt := 5000, rttVar := 3500,
                     minRtt := some 4000 }
            sent := []
            largestSent := some 2
            largestAcked := some 2
            lossTime := none
            ptoCount := 0
            congestion :=
              { maxDatagramSize := 1200, cwnd := 14400, ssthresh := none,
                recoveryStartTime := none, bytesInFlight := 0 }
            maxAckDelay := 0
            ackDelayExponent := 3 }
        acked := [g3p1, g3p2]
        lost := []
        persistentCongestion := false }
    expectAck "sample-gating/largest-acked-already-acked" g1State g1Expected
      (g1State.onAck 5_000 g1Ack2 false)
    ++ expectAck "sample-gating/non-ack-eliciting-only" g2SentNonAe g2NonAeExpected
        (g2SentNonAe.onAck 14_000 g2Ack9 false)
    ++ expectAck "sample-gating/control-ack-eliciting-updates" g2SentAe g2AeExpected
        (g2SentAe.onAck 14_000 g2Ack10 false)
    ++ expectAck "sample-gating/largest-non-ack-eliciting-pair" g3Sent g3Expected
        (g3Sent.onAck 14_000 g3Ack false)

/-- Scenario 2: Loss thresholds, bytes in flight and ACK refusals.

An ACK covering explicit-time sent packets declares a packet lost at the inclusive packet
threshold (`pn + 3 ≤ largestAcked`) and at the inclusive time threshold
(`sentAt + lossDelay ≤ now`), leaves packets one packet number closer or one nanosecond earlier
in flight, never loses packets above `largestAcked`, returns disjoint acknowledged and lost
subsets of the prior sent list, reduces `bytesInFlight` by exactly their combined sizes while
matching the remaining sent-byte sum, and refuses an ACK above `largestSent` with
`.ackForUnsentPacket`. `RecoveryState.sent` is the in-flight sent-packet list: ACK-only packets
are not submitted to `onPacketSent`, while a submitted non-ack-eliciting in-flight packet
(PADDING-bearing) is recorded in `sent` and counted in `bytesInFlight` and `WellFormed`, ignored
by `ptoDeadline`, and has its bytes removed when acknowledged; an ack-eliciting control with the
same size sets `ptoDeadline`. An ACK newly acknowledging only non-ack-eliciting packets leaves
the RTT estimator unchanged and preserves `ptoCount`; the ack-eliciting control with the same
size and ACK timing updates the RTT from a first sample. A valid ACK control and `canSend`
boundary controls accompany them.
-/
def lossCases : List CheckCase :=
  let rtt4 : RttState :=
    RttState.update RttState.initial 0 4000 0 false 0
  let rttAfter : RttState :=
    { latestRtt := 4000, smoothedRtt := 4000, rttVar := 1500, minRtt := some 4000 }
  let base : RecoveryState :=
    { RecoveryState.initial 1200 0 3 with rtt := rtt4 }
  let p2 : SentPacket :=
    { packetNumber := 2, sentAt := 1_996_000, size := 1200, ackEliciting := true }
  let p4 : SentPacket :=
    { packetNumber := 4, sentAt := 1_999_999, size := 1000, ackEliciting := true }
  let p5A : SentPacket :=
    { packetNumber := 5, sentAt := 1_999_999, size := 1100, ackEliciting := true }
  let p7A : SentPacket :=
    { packetNumber := 7, sentAt := 1_996_000, size := 900, ackEliciting := true }
  let p8 : SentPacket :=
    { packetNumber := 8, sentAt := 1_000_000, size := 800, ackEliciting := true }
  let sA0 := base.onPacketSent 2 1_996_000 1200 true
  let sA1 := sA0.onPacketSent 4 1_999_999 1000 true
  let sA2 := sA1.onPacketSent 5 1_999_999 1100 true
  let sA3 := sA2.onPacketSent 7 1_996_000 900 true
  let sA := sA3.onPacketSent 8 1_000_000 800 true
  let ackA : ReceivedAck :=
    { ranges := [{ low := 7, high := 7 }, { low := 2, high := 2 }]
      ackDelay := 0
      largestAcked := 7 }
  let expectedA : AckOutcome :=
    { state :=
        { rtt := rttAfter
          sent := [p5A, p8]
          largestSent := some 8
          largestAcked := some 7
          lossTime := some 2_999_999
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 7050, ssthresh := some 7050,
              recoveryStartTime := some 2_000_000, bytesInFlight := 1900 }
          maxAckDelay := 0
          ackDelayExponent := 3 }
      acked := [p2, p7A]
      lost := [p4]
      persistentCongestion := false }
  let p5B : SentPacket :=
    { packetNumber := 5, sentAt := 1_000_000, size := 1100, ackEliciting := true }
  let p6B : SentPacket :=
    { packetNumber := 6, sentAt := 1_000_001, size := 800, ackEliciting := true }
  let p7B : SentPacket :=
    { packetNumber := 7, sentAt := 1_996_000, size := 900, ackEliciting := true }
  let sB0 := base.onPacketSent 5 1_000_000 1100 true
  let sB1 := sB0.onPacketSent 6 1_000_001 800 true
  let sB := sB1.onPacketSent 7 1_996_000 900 true
  let ackB : ReceivedAck :=
    { ranges := [{ low := 7, high := 7 }], ackDelay := 0, largestAcked := 7 }
  let expectedB : AckOutcome :=
    { state :=
        { rtt := rttAfter
          sent := [p6B]
          largestSent := some 7
          largestAcked := some 7
          lossTime := some 2_000_001
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 6450, ssthresh := some 6450,
              recoveryStartTime := some 2_000_000, bytesInFlight := 800 }
          maxAckDelay := 0
          ackDelayExponent := 3 }
      acked := [p7B]
      lost := [p5B]
      persistentCongestion := false }
  let empty := RecoveryState.initial 1200 0 3
  let p1 : SentPacket :=
    { packetNumber := 1, sentAt := 100, size := 1200, ackEliciting := true }
  let sent1 := empty.onPacketSent 1 100 1200 true
  let ack0 : ReceivedAck :=
    { ranges := [{ low := 0, high := 0 }], ackDelay := 0, largestAcked := 0 }
  let ack1 : ReceivedAck :=
    { ranges := [{ low := 1, high := 1 }], ackDelay := 0, largestAcked := 1 }
  let ack2 : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }], ackDelay := 0, largestAcked := 2 }
  let ctrlExpected : AckOutcome :=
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
  let pNonAe : SentPacket :=
    { packetNumber := 9, sentAt := 500, size := 100, ackEliciting := false }
  let sentNonAe := empty.onPacketSent 9 500 100 false
  let pAe : SentPacket :=
    { packetNumber := 10, sentAt := 500, size := 100, ackEliciting := true }
  let sentAe := empty.onPacketSent 10 500 100 true
  let ack9 : ReceivedAck :=
    { ranges := [{ low := 9, high := 9 }], ackDelay := 0, largestAcked := 9 }
  let nonAeExpected : AckOutcome :=
    { state :=
        { rtt := RttState.initial
          sent := []
          largestSent := some 9
          largestAcked := some 9
          lossTime := none
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 12100, ssthresh := none,
              recoveryStartTime := none, bytesInFlight := 0 }
          maxAckDelay := 0
          ackDelayExponent := 3 }
      acked := [pNonAe]
      lost := []
      persistentCongestion := false }
  let ack10 : ReceivedAck :=
    { ranges := [{ low := 10, high := 10 }], ackDelay := 0, largestAcked := 10 }
  let aeExpected : AckOutcome :=
    { state :=
        { rtt := { latestRtt := 500, smoothedRtt := 500, rttVar := 250,
                   minRtt := some 500 }
          sent := []
          largestSent := some 10
          largestAcked := some 10
          lossTime := none
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 12100, ssthresh := none,
              recoveryStartTime := none, bytesInFlight := 0 }
          maxAckDelay := 0
          ackDelayExponent := 3 }
      acked := [pAe]
      lost := []
      persistentCongestion := false }
  let cwnd0 := CongestionState.initial 1200
  expectAck "packet-threshold/mixed" sA expectedA (sA.onAck 2_000_000 ackA false)
    ++ expectAck "time-threshold/mixed" sB expectedB (sB.onAck 2_000_000 ackB false)
    ++ [ checkEq "loss/packet-inclusive-acked-numbers" [2, 7]
          (match sA.onAck 2_000_000 ackA false with
           | .ok o => o.acked.map SentPacket.packetNumber
           | .error _ => [])
       , checkEq "loss/packet-inclusive-lost-numbers" [4]
          (match sA.onAck 2_000_000 ackA false with
           | .ok o => o.lost.map SentPacket.packetNumber
           | .error _ => [])
       , checkEq "loss/packet-inclusive-remaining-numbers" [5, 8]
          (match sA.onAck 2_000_000 ackA false with
           | .ok o => o.state.sent.map SentPacket.packetNumber
           | .error _ => [])
       , checkEq "loss/time-inclusive-acked-numbers" [7]
          (match sB.onAck 2_000_000 ackB false with
           | .ok o => o.acked.map SentPacket.packetNumber
           | .error _ => [])
       , checkEq "loss/time-inclusive-lost-numbers" [5]
          (match sB.onAck 2_000_000 ackB false with
           | .ok o => o.lost.map SentPacket.packetNumber
           | .error _ => [])
       , checkEq "loss/time-just-inside-remaining-numbers" [6]
          (match sB.onAck 2_000_000 ackB false with
           | .ok o => o.state.sent.map SentPacket.packetNumber
           | .error _ => [])
       , expectAckError "refuse/empty-state" .ackForUnsentPacket
          (empty.onAck 50 ack0 false)
       , expectAckError "refuse/above-largestSent" .ackForUnsentPacket
          (sent1.onAck 200 ack2 false)
       , checkEq "canSend/empty" true cwnd0.canSend
       , checkEq "canSend/below-cwnd" true (cwnd0.onSent 11999).canSend
       , checkEq "canSend/at-cwnd" false (cwnd0.onSent 12000).canSend
       , checkEq "canSend/above-cwnd" false (cwnd0.onSent 12001).canSend
       , checkEq "non-ack-eliciting/sent" [pNonAe] sentNonAe.sent
       , checkEq "non-ack-eliciting/bytesInFlight" 100
           sentNonAe.congestion.bytesInFlight
       , checkBool "non-ack-eliciting/well-formed"
           (decide (RecoveryState.WellFormed sentNonAe))
       , checkEq "non-ack-eliciting/ptoDeadline" none sentNonAe.ptoDeadline
       , checkEq "non-ack-eliciting/control-ack-eliciting-sent" [pAe] sentAe.sent
       , checkEq "non-ack-eliciting/control-ack-eliciting-bytesInFlight" 100
           sentAe.congestion.bytesInFlight
       , checkBool "non-ack-eliciting/control-ack-eliciting-well-formed"
           (decide (RecoveryState.WellFormed sentAe))
       , checkEq "non-ack-eliciting/control-ack-eliciting-ptoDeadline"
           (some 999_000_500) sentAe.ptoDeadline
       ]
    ++ expectAck "non-ack-eliciting/ack-removes-bytes" sentNonAe nonAeExpected
        (sentNonAe.onAck 1000 ack9 false)
    ++ expectAck "non-ack-eliciting/control-ack-eliciting-updates-rtt" sentAe aeExpected
        (sentAe.onAck 1000 ack10 false)
    ++ expectAck "control/ack-largestSent" sent1 ctrlExpected (sent1.onAck 200 ack1 false)

/-- Scenario 3: PTO, timeout expiry and persistent congestion.

PTO bases and backed-off durations match the smoothed RTT, variance, granularity floor and
maximum ACK delay formula; `ptoDeadline` uses the most recent ACK-eliciting in-flight packet and
returns `none` when only a non-ack-eliciting in-flight packet is present. That non-ack-eliciting
packet (PADDING-bearing, submitted through `onPacketSent`) is still recorded in `sent`, counted
in `bytesInFlight` and `WellFormed`, and its bytes are removed on ACK; it cannot be the lost
ack-eliciting trigger of persistent congestion. An ACK newly acknowledging only that
non-ack-eliciting packet neither updates the RTT nor resets `ptoCount`. A PTO expiry increments
`ptoCount` and returns
`probe = true` while retaining packets, including when a loss time is still in the future; a
loss-time expiry removes exactly the timed-out lost packets with `probe = false`. A
persistent-congestion span strictly greater than three PTO bases collapses the congestion window
to `2 * maxDatagramSize`, while an equal-duration span does not. A non-lost ACK control
accompanies the timer paths.
-/
def ptoPcCases : List CheckCase :=
  let st0 := RecoveryState.initial 1200 25_000_000 3
  let stSent := st0.onPacketSent 1 100 1200 true
  let stMixed := stSent.onPacketSent 2 500 100 false
  let stNonAe := st0.onPacketSent 2 500 100 false
  let pNonAe : SentPacket :=
    { packetNumber := 2, sentAt := 500, size := 100, ackEliciting := false }
  let ack2 : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }], ackDelay := 0, largestAcked := 2 }
  let nonAeAckExpected : AckOutcome :=
    { state :=
        { rtt := st0.rtt
          sent := []
          largestSent := some 2
          largestAcked := some 2
          lossTime := none
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 12100, ssthresh := none,
              recoveryStartTime := none, bytesInFlight := 0 }
          maxAckDelay := 25_000_000
          ackDelayExponent := 3 }
      acked := [pNonAe]
      lost := []
      persistentCongestion := false }
  let stAe := stSent.onPacketSent 3 900 1200 true
  let stCount := { stSent with ptoCount := 2 }
  let stFuture := { stSent with lossTime := some 5_000_000 }
  let rtt4 : RttState :=
    RttState.update RttState.initial 0 4000 0 false 0
  let baseSmall : RecoveryState :=
    { RecoveryState.initial 1200 0 3 with rtt := rtt4 }
  let p3 : SentPacket :=
    { packetNumber := 3, sentAt := 100, size := 1200, ackEliciting := true }
  let p5 : SentPacket :=
    { packetNumber := 5, sentAt := 2_000_000, size := 1200, ackEliciting := true }
  let lossSent := (baseSmall.onPacketSent 3 100 1200 true).onPacketSent 5 2_000_000 1200 true
  let lossState := { lossSent with largestAcked := some 5, lossTime := some 1_000_100 }
  let lossExpected : TimeoutOutcome :=
    { state :=
        { lossSent with
          sent := [p5]
          largestAcked := some 5
          lossTime := some 3_000_000
          congestion :=
            { maxDatagramSize := 1200, cwnd := 6000, ssthresh := some 6000,
              recoveryStartTime := some 1_500_000, bytesInFlight := 1200 } }
      lost := [p3]
      probe := false }
  let dur0 := 2_997_000_000
  let base0 := RecoveryState.initial 1200 0 3
  let p1zero : SentPacket :=
    { packetNumber := 1, sentAt := 0, size := 1200, ackEliciting := true }
  let pcSent (eSent : Time) : RecoveryState :=
    (base0.onPacketSent 1 0 1200 true).onPacketSent 5 eSent 1200 true
  let pcState (eSent : Time) : RecoveryState :=
    { pcSent eSent with largestAcked := some 5, lossTime := some 0 }
  let pcExpected (eSent now cwnd : Nat) : TimeoutOutcome :=
    let s := pcSent eSent
    let p5e : SentPacket :=
      { packetNumber := 5, sentAt := eSent, size := 1200, ackEliciting := true }
    { state :=
        { s with
          sent := []
          largestAcked := some 5
          lossTime := none
          congestion :=
            { maxDatagramSize := 1200, cwnd := cwnd, ssthresh := some 6000,
              recoveryStartTime := some now, bytesInFlight := 0 } }
      lost := [p1zero, p5e]
      probe := false }
  let ctrlState := (RecoveryState.initial 1200 0 3).onPacketSent 1 100 1200 true
  let p1 : SentPacket :=
    { packetNumber := 1, sentAt := 100, size := 1200, ackEliciting := true }
  let ack1 : ReceivedAck :=
    { ranges := [{ low := 1, high := 1 }], ackDelay := 0, largestAcked := 1 }
  let ctrlExpected : AckOutcome :=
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
  [ checkEq "pto/base-initial" 1_024_000_000
      (RttState.ptoBase RttState.initial 25_000_000)
  , checkEq "pto/initial-count0" 1_024_000_000
      (RttState.pto RttState.initial 25_000_000 0)
  , checkEq "pto/initial-count1" 2_048_000_000
      (RttState.pto RttState.initial 25_000_000 1)
  , checkEq "pto/initial-count3" 8_192_000_000
      (RttState.pto RttState.initial 25_000_000 3)
  , checkEq "pto/initial-no-maxAckDelay" 999_000_000
      (RttState.pto RttState.initial 0 0)
  , checkEq "pto/granularity-floor" 1_004_000 (RttState.pto rtt4 0 0)
  , checkEq "pto/granularity-floor-count2" 4_016_000 (RttState.pto rtt4 0 2)
  , checkEq "pto/granularity-floor-with-maxAckDelay" 52_008_000
      (RttState.pto rtt4 25_000_000 1)
  , checkEq "persistentCongestionDuration/initial" 3_072_000_000
      (persistentCongestionDuration RttState.initial 25_000_000)
  , checkEq "persistentCongestionDuration/initial-zero-delay" 2_997_000_000
      (persistentCongestionDuration RttState.initial 0)
  , checkEq "persistentCongestionDuration/rtt4" 3_012_000
      (persistentCongestionDuration rtt4 0)
  , checkEq "ptoDeadline/none-empty" none st0.ptoDeadline
  , checkEq "ptoDeadline/none-nonEliciting" none stNonAe.ptoDeadline
  , checkEq "ptoDeadline/none-nonEliciting/sent" [pNonAe] stNonAe.sent
  , checkEq "ptoDeadline/none-nonEliciting/bytesInFlight" 100
      stNonAe.congestion.bytesInFlight
  , checkBool "ptoDeadline/none-nonEliciting/well-formed"
      (decide (RecoveryState.WellFormed stNonAe))
  , checkEq "ptoDeadline/single" (some 1_024_000_100) stSent.ptoDeadline
  , checkEq "ptoDeadline/most-recent-eliciting" (some 1_024_000_900) stAe.ptoDeadline
  , checkEq "ptoDeadline/ignores-later-nonEliciting" (some 1_024_000_100)
      stMixed.ptoDeadline
  , checkEq "ptoDeadline/backoff-count" (some 4_096_000_100) stCount.ptoDeadline
  , checkEq "timeout/probe-increments"
      { state := { stMixed with ptoCount := 1 }, lost := [], probe := true }
      (stMixed.onTimeout 1000)
  , checkEq "timeout/probe-retains-packets" stMixed.sent
      (stMixed.onTimeout 1000).state.sent
  , checkEq "timeout/after-probe-ptoDeadline" (some 2_048_000_100)
      (stMixed.onTimeout 1000).state.ptoDeadline
  , checkEq "timeout/unexpired-lossTime-probe"
      { state := { stFuture with ptoCount := 1 }, lost := [], probe := true }
      (stFuture.onTimeout 4_999_999)
  , checkEq "timeout/unexpired-lossTime-retains-packets" stFuture.sent
      (stFuture.onTimeout 4_999_999).state.sent
  , checkEq "timeout/unexpired-lossTime-cwnd-unchanged" 12000
      (stFuture.onTimeout 4_999_999).state.congestion.cwnd
  , checkEq "timeout/loss-expiry" lossExpected (lossState.onTimeout 1_500_000)
  , checkEq "timeout/loss-expiry-lost-numbers" [3]
      ((lossState.onTimeout 1_500_000).lost.map SentPacket.packetNumber)
  , checkEq "timeout/loss-expiry-remaining-numbers" [5]
      ((lossState.onTimeout 1_500_000).state.sent.map SentPacket.packetNumber)
  , checkEq "timeout/persistent-congestion-strict"
      (pcExpected (dur0 + 1) (dur0 + 1 + 374_625_000) 2400)
      ((pcState (dur0 + 1)).onTimeout (dur0 + 1 + 374_625_000))
  , checkEq "timeout/persistent-congestion-equal-control"
      (pcExpected dur0 (dur0 + 374_625_000) 6000)
      ((pcState dur0).onTimeout (dur0 + 374_625_000))
  ]
  ++ expectAck "ptoDeadline/none-nonEliciting/ack-removes-bytes" stNonAe nonAeAckExpected
      (stNonAe.onAck 1000 ack2 false)
  ++ expectAck "control/non-lost-ack" ctrlState ctrlExpected
      (ctrlState.onAck 200 ack1 false)

/-- Scenario 4: NewReno congestion-window transitions.

Initial and minimum windows follow `min(10*M, max(2*M, 14720))` and `2*M`; slow-start ACKs add
`ackedBytes`; congestion-avoidance ACKs add `M * ackedBytes / cwnd`; loss sets `ssthresh` to half
the window and clamps `cwnd` to at least `2*M`; an ACK of a packet sent at or before the recovery
start leaves `cwnd` unchanged, while one sent after the recovery start clears recovery and grows
`cwnd`; persistent congestion collapses `cwnd` to `2*M`. Explicit time inputs select the recovery
epoch and leave transitions outside recovery independent of `now`.
-/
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
  let lossAt2000 : CongestionState :=
    { maxDatagramSize := 1200, cwnd := 6000, ssthresh := some 6000,
      recoveryStartTime := some 2000, bytesInFlight := 3800 }
  let lossAt3000 : CongestionState :=
    { maxDatagramSize := 1200, cwnd := 6000, ssthresh := some 6000,
      recoveryStartTime := some 3000, bytesInFlight := 3800 }
  [ checkEq "initial/state"
      { maxDatagramSize := 1200, cwnd := 12000, ssthresh := none,
        recoveryStartTime := none, bytesInFlight := 0 }
      c0
  , checkEq "initial/cwnd-1200" 12000 (CongestionState.initial 1200).cwnd
  , checkEq "initial/cwnd-2000" 14720 (CongestionState.initial 2000).cwnd
  , checkEq "initial/cwnd-500" 5000 (CongestionState.initial 500).cwnd
  , checkEq "initial/cwnd-1500" 14720 (CongestionState.initial 1500).cwnd
  , checkEq "minimumWindow/1200" 2400 (CongestionState.initial 1200).minimumWindow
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
  , checkEq "recovery/ack-at-start-suppressed"
      { maxDatagramSize := 1200, cwnd := 6000, ssthresh := some 6000,
        recoveryStartTime := some 2000, bytesInFlight := 2800 }
      (cRec.onPacketAcked 2000 1000)
  , checkEq "recovery/ack-before-start-suppressed"
      { maxDatagramSize := 1200, cwnd := 6000, ssthresh := some 6000,
        recoveryStartTime := some 2000, bytesInFlight := 2800 }
      (cRec.onPacketAcked 1999 1000)
  , checkEq "recovery/ack-after-start-exits"
      { maxDatagramSize := 1200, cwnd := 6200, ssthresh := some 6000,
        recoveryStartTime := none, bytesInFlight := 2800 }
      (cRec.onPacketAcked 2001 1000)
  , checkEq "recovery/loss-in-recovery-suppressed"
      { maxDatagramSize := 1200, cwnd := 6000, ssthresh := some 6000,
        recoveryStartTime := some 2000, bytesInFlight := 2600 }
      (cRec.onPacketsLost 3000
        [{ packetNumber := 2, sentAt := 2000, size := 1200, ackEliciting := true }])
  , checkEq "recovery/loss-after-start-new-epoch"
      { maxDatagramSize := 1200, cwnd := 3000, ssthresh := some 3000,
        recoveryStartTime := some 3000, bytesInFlight := 2600 }
      (cRec.onPacketsLost 3000
        [{ packetNumber := 2, sentAt := 2001, size := 1200, ackEliciting := true }])
  , checkEq "minimum/loss-clamp"
      { maxDatagramSize := 1200, cwnd := 2400, ssthresh := some 1200,
        recoveryStartTime := some 100, bytesInFlight := 800 }
      (cMin.onPacketsLost 100
        [{ packetNumber := 1, sentAt := 50, size := 1200, ackEliciting := true }])
  , checkEq "persistent-congestion/collapse"
      { maxDatagramSize := 1200, cwnd := 2400, ssthresh := none,
        recoveryStartTime := none, bytesInFlight := 5000 }
      (CongestionState.onPersistentCongestion c5)
  , checkEq "persistent-congestion/keeps-recovery-epoch"
      { maxDatagramSize := 1200, cwnd := 2400, ssthresh := some 6000,
        recoveryStartTime := some 2000, bytesInFlight := 3800 }
      (CongestionState.onPersistentCongestion cRec)
  , checkEq "clock/loss-epoch-at-2000" lossAt2000
      (c5.onPacketsLost 2000 [lost1])
  , checkEq "clock/loss-epoch-at-3000" lossAt3000
      (c5.onPacketsLost 3000 [lost1])
  , checkEq "clock/ack-outside-recovery-time-independent"
      (c5.onPacketAcked 100 1000) (c5.onPacketAcked 999 1000)
  ]

def groups : List CheckGroup :=
  [ { name := "contract/recovery/rtt", cases := rttCases }
  , { name := "contract/recovery/loss-bytes", cases := lossCases }
  , { name := "contract/recovery/pto-persistent-congestion", cases := ptoPcCases }
  , { name := "contract/recovery/newreno", cases := newrenoCases }
  ]

end Recovery
end Contracts
end QuicCheck
