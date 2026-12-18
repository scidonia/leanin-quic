import Quic
import QuicCheck.Check

/-!
# Behavior contracts for `Quic.Recovery`

Public-API contract scenarios for RFC 9002 RTT and EWMA estimation, packet- and time-threshold
loss detection with bytes-in-flight accounting and ACK refusals, PTO and persistent-congestion
timing, and NewReno congestion-window transitions. All `Time` and `maxAckDelay` inputs are
explicit nanoseconds; `ReceivedAck.ackDelay` is microseconds and `onAck` converts it to
nanoseconds through `ackRtt` before RTT arithmetic. `RttState.update` keeps `latestRtt` as the
raw sample `now - sentAt` and applies ACK-delay adjustment only to `smoothedRtt` and `rttVar`;
`minRtt` and `RttState.lossDelay` use the raw sample. RTT sampling follows RFC 9002 §5.1:
`onAck` updates `rtt` only when the newly acknowledged packets contain the ACK's `largestAcked`
packet and at least one newly acknowledged packet is ack-eliciting, sampling only the largest
acknowledged packet's `sentAt`; otherwise `rtt` is unchanged. The PTO backoff count resets in
`onAck` iff `peerCompletedAddressValidation` holds and `newlyAcked` is non-empty, so a validated
ACK of only non-ack-eliciting packets leaves the RTT unchanged while resetting `ptoCount`.
Persistent congestion requires two lost ack-eliciting packets sent strictly after
`firstRttSample`, no acknowledged packet send time strictly between them (answered from
`ackedAfter`), and a send-time span strictly greater than three PTO bases including
`maxAckDelay`. `ackedAfter` is a per-in-flight-packet map, not an acknowledged-packet history:
for each in-flight packet `q` for which at least one acknowledged packet was sent strictly after
`q.sentAt`, it holds exactly one entry `(q.packetNumber, a)` where `a` is the minimum
acknowledged send time strictly greater than `q.sentAt`; entries follow `sent` order, so
`ackedAfter.length ≤ sent.length`, and `ackedAfter = []` when `sent = []`. `onAck` updates the
map with the current ACK's newly acknowledged send times before deciding persistent congestion
and stores the map restricted to the remaining in-flight packets; loss expiry in `onTimeout`
restricts the stored map to the remaining packets; PTO expiry and `onPacketSent` leave it
unchanged. The caller preconditions are: a packet's `sentAt ≤ now` when its ACK or loss is
processed; packet numbers passed to `onPacketSent` are fresh (unique among in-flight packets)
and need not be strictly increasing; and a newly sent packet's `now` is not earlier than the
`sentAt` of any packet already acknowledged before that call (no backdating). Thus a new packet
has no acknowledged send time after its `sentAt`, and the minimum acknowledged send time after
each in-flight packet's `sentAt` answers every interval query with at most one map entry per
in-flight packet. `RecoveryState.sent` is the in-flight sent-packet list: callers submit
ack-eliciting packets and non-ack-eliciting PADDING-bearing in-flight packets through
`onPacketSent`, while ACK-only packets are never submitted and do not enter `sent`,
`bytesInFlight`, or `largestSent`. A submitted non-ack-eliciting in-flight packet is counted in
`sent` and `bytesInFlight`, ignored by `ptoDeadline`, and cannot be the lost ack-eliciting
packet that triggers persistent congestion. Valid controls accompany the boundary and refusal
cases in the same groups.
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

/-- One old in-flight packet is kept while `n` fresh packets are sent and acknowledged; any ACK
error or unexpected per-step `acked`/`lost`/remaining outcome propagates as `.error`, so an
errored step becomes a failing check rather than a plausible continuation state. -/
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

/-- Scenario 1: RTT and EWMA estimation.

Starting from `RttState.initial` or a state with one sample, `RttState.update` sets the first
sample to the raw elapsed time without subtracting ACK delay, then keeps `latestRtt` equal to the
raw sample `now - sentAt` while applying the 7/8 smoothed-RTT and 3/4 RTT-variance EWMA to the
delay-adjusted sample (ACK delay ignored when the handshake is unconfirmed, clamped to
`maxAckDelay` when confirmed, and subtracted only when the raw sample is at least
`minRtt + delay`). Direct `RttState.update` inputs are nanoseconds. Driven through
`RecoveryState.onAck`, `ReceivedAck.ackDelay` is microseconds and is multiplied by 1000 before
entering the nanosecond estimator, while `now` and `maxAckDelay` remain nanoseconds. `minRtt`
tracks the raw sample, `RttState.lossDelay` uses the raw `latestRtt`, and repeated calls with
identical inputs give identical states. RTT sampling follows RFC 9002 §5.1: `onAck` updates the
estimator only when the newly acknowledged packets contain `ack.largestAcked` and at least one
of them is ack-eliciting, and the sample uses only the largest acknowledged packet's `sentAt`;
otherwise the estimator is unchanged. The `onAck` µs→ns cases newly acknowledge an
ack-eliciting packet as `largestAcked`, and the sample-gating controls cover an
already-acknowledged largest packet, non-ack-eliciting-only acknowledgement with its
ack-eliciting control, and a newly acknowledged non-ack-eliciting largest packet paired with
another newly acknowledged ack-eliciting packet. The `onAck` controls also carry the
per-in-flight `ackedAfter` map (at most one entry per in-flight packet, so
`ackedAfter.length ≤ sent.length`, with no acknowledged-packet history and an empty map when no
packet remains in flight). Callers supply fresh packet numbers (unique among in-flight packets;
strictly increasing packet numbers are not required) and do not backdate a new send below an
already-acknowledged send time.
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
  let sBig : RttState :=
    { latestRtt := 0, smoothedRtt := 1_000_000, rttVar := 0, minRtt := some 1_000_000 }
  let rawLatest := RttState.update sBig 0 2_000_000 500_000 true 25_000_000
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
      ackDelayExponent := 3
      ackedAfter := []
      firstRttSample := none
      peerCompletedAddressValidation := true }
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
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := some 14_000
          peerCompletedAddressValidation := true }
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
      { latestRtt := 12000, smoothedRtt := 4625, rttVar := 2750, minRtt := some 4000 }
      belowCap
  , checkEq "ewma/confirmed-delay-above-cap"
      { latestRtt := 29_998_000, smoothedRtt := 628_250, rttVar := 1_250_000,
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
  , checkEq "ewma/raw-latest-kept"
      { latestRtt := 2_000_000, smoothedRtt := 1_062_500, rttVar := 125_000,
        minRtt := some 1_000_000 }
      rawLatest
  , checkEq "lossDelay/initial" 374_625_000 (RttState.lossDelay RttState.initial)
  , checkEq "lossDelay/raw-latest" 2_250_000 (RttState.lossDelay rawLatest)
  ]
  ++ expectAck "onAck/micros-to-nanoseconds" ackPrior
      (onAckExpected
        { latestRtt := 12000, smoothedRtt := 4625, rttVar := 2750, minRtt := some 4000 })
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
            ackDelayExponent := 3
            ackedAfter := []
            firstRttSample := some 4000
            peerCompletedAddressValidation := true }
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
            ackDelayExponent := 3
            ackedAfter := []
            firstRttSample := none
            peerCompletedAddressValidation := true }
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
            ackDelayExponent := 3
            ackedAfter := []
            firstRttSample := some 14_000
            peerCompletedAddressValidation := true }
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
            ackDelayExponent := 3
            ackedAfter := []
            firstRttSample := some 14_000
            peerCompletedAddressValidation := true }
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
the RTT estimator unchanged, updates the bounded per-in-flight `ackedAfter` map (at most one
entry per in-flight packet, so `ackedAfter.length ≤ sent.length`, restricted to remaining
packets and cleared when none remain), and resets `ptoCount` when
`peerCompletedAddressValidation` holds (preserving it when unvalidated); the ack-eliciting
control with the same size and ACK timing updates the RTT from a first sample and records
`firstRttSample`. Long-trace controls over descending and ascending fresh packet numbers
(non-increasing packet numbers are allowed) bound the map to one entry per in-flight packet
regardless of how many send/ACK events occur, and acknowledging the old packet clears the map.
Each trace step asserts its expected `acked`/`lost`/remaining outcome, and any ACK error or
unexpected outcome becomes a failing trace check rather than a continuation state. A valid ACK
control and `canSend` boundary controls accompany them.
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
          ackDelayExponent := 3
          ackedAfter := [(8, 1_996_000)]
          firstRttSample := some 2_000_000
          peerCompletedAddressValidation := true }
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
          ackDelayExponent := 3
          ackedAfter := [(6, 1_996_000)]
          firstRttSample := some 2_000_000
          peerCompletedAddressValidation := true }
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
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := some 200
          peerCompletedAddressValidation := true }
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
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := none
          peerCompletedAddressValidation := true }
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
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := some 1000
          peerCompletedAddressValidation := true }
      acked := [pAe]
      lost := []
      persistentCongestion := false }
  let cwnd0 := CongestionState.initial 1200
  let hbBase := RecoveryState.initial 1200 0 3
  let hbP1 : SentPacket :=
    { packetNumber := 1, sentAt := 100, size := 1200, ackEliciting := true }
  let hbP2 : SentPacket :=
    { packetNumber := 2, sentAt := 200, size := 1200, ackEliciting := true }
  let hbP3 : SentPacket :=
    { packetNumber := 3, sentAt := 300, size := 1200, ackEliciting := true }
  let hbSent :=
    ((hbBase.onPacketSent 1 100 1200 true).onPacketSent 2 200 1200 true).onPacketSent
      3 300 1200 true
  let hbAck1 : ReceivedAck :=
    { ranges := [{ low := 3, high := 3 }], ackDelay := 0, largestAcked := 3 }
  let hbRes1 := hbSent.onAck 400 hbAck1 false
  let hbExpected1 : AckOutcome :=
    { state :=
        { rtt := { latestRtt := 100, smoothedRtt := 100, rttVar := 50, minRtt := some 100 }
          sent := [hbP1, hbP2]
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
      acked := [hbP3]
      lost := []
      persistentCongestion := false }
  let hbState1 : RecoveryState :=
    match hbRes1 with
    | .ok o => o.state
    | .error _ => hbBase
  let hbAck2 : ReceivedAck :=
    { ranges := [{ low := 1, high := 1 }], ackDelay := 0, largestAcked := 3 }
  let hbRes2 := hbState1.onAck 500 hbAck2 false
  let hbExpected2 : AckOutcome :=
    { state :=
        { rtt := { latestRtt := 100, smoothedRtt := 100, rttVar := 50, minRtt := some 100 }
          sent := [hbP2]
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
      acked := [hbP1]
      lost := []
      persistentCongestion := false }
  let hbState2 : RecoveryState :=
    match hbRes2 with
    | .ok o => o.state
    | .error _ => hbState1
  let hbAck3 : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }], ackDelay := 0, largestAcked := 3 }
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
      acked := [hbP2]
      lost := []
      persistentCongestion := false }
  let hbState3 : RecoveryState :=
    match hbRes3 with
    | .ok o => o.state
    | .error _ => hbState2
  let otBase : RecoveryState :=
    { RecoveryState.initial 1200 0 3 with rtt := rtt4 }
  let otP1 : SentPacket :=
    { packetNumber := 1, sentAt := 100, size := 1200, ackEliciting := true }
  let otP9 : SentPacket :=
    { packetNumber := 9, sentAt := 500, size := 1200, ackEliciting := true }
  let otSent := (otBase.onPacketSent 1 100 1200 true).onPacketSent 9 500 1200 true
  let otState :=
    { otSent with largestAcked := some 1, lossTime := some 1_000_100,
                  ackedAfter := [(1, 300), (9, 700)] }
  let otExpected : TimeoutOutcome :=
    { state :=
        { rtt := rtt4
          sent := [otP9]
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
      lost := [otP1]
      probe := false }
  let otPtoState :=
    { otSent with lossTime := none, ackedAfter := [(1, 300), (9, 700)] }
  let otPtoExpected : TimeoutOutcome :=
    { state := { otPtoState with ptoCount := 1 }, lost := [], probe := true }
  let dTrace := ackTraceState "bounded/descending" 100 (fun i => 99 - i) 100
  let aTrace := ackTraceState "bounded/ascending" 100000 (fun i => 1 + i) 100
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
    ++ expectAck "history/prune-on-window-advance" hbSent hbExpected1 hbRes1
    ++ expectAck "history/prune-after-window-advance" hbState1 hbExpected2 hbRes2
    ++ expectAck "history/clear-on-empty-remaining" hbState2 hbExpected3 hbRes3
    ++ [ checkBool "history/prune-1/well-formed"
           (decide (RecoveryState.WellFormed hbState1))
       , checkEq "history/prune-1/ackedAfter" [(1, 300), (2, 300)] hbState1.ackedAfter
       , checkBool "history/prune-1/cardinality"
           (decide (hbState1.ackedAfter.length ≤ hbState1.sent.length))
       , checkBool "history/prune-2/well-formed"
           (decide (RecoveryState.WellFormed hbState2))
       , checkEq "history/prune-2/ackedAfter" [(2, 300)] hbState2.ackedAfter
       , checkBool "history/prune-2/cardinality"
           (decide (hbState2.ackedAfter.length ≤ hbState2.sent.length))
       , checkBool "history/clear/well-formed"
           (decide (RecoveryState.WellFormed hbState3))
       , checkEq "history/clear/ackedAfter" [] hbState3.ackedAfter
       , checkEq "history/timeout-floor-advance" otExpected (otState.onTimeout 1_000_100)
       , checkEq "history/timeout-floor-advance/ackedAfter" [(9, 700)]
           (otState.onTimeout 1_000_100).state.ackedAfter
       , checkBool "history/timeout-floor-advance/well-formed"
           (decide (RecoveryState.WellFormed (otState.onTimeout 1_000_100).state))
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
            match dState.onAck 1_101
              { ranges := [{ low := 100, high := 100 }], ackDelay := 0, largestAcked := 100 }
              false with
            | .ok o =>
                [ checkEq "bounded/clear/sent" ([] : List SentPacket) o.state.sent
                , checkEq "bounded/clear/ackedAfter" [] o.state.ackedAfter
                , checkBool "bounded/clear/well-formed"
                    (decide (RecoveryState.WellFormed o.state))
                , checkEq "bounded/clear/acked" [100]
                    (o.acked.map SentPacket.packetNumber)
                , checkEq "bounded/clear/lost" [] o.lost ]
            | .error e =>
                [ { label := "bounded/clear/ok"
                    passed := false
                    detail := s!"expected ok, observed error {reprStr e}" } ])

/-- Scenario 3: PTO, timeout expiry and persistent congestion.

PTO bases and backed-off durations match the smoothed RTT, variance, granularity floor and
maximum ACK delay formula; `ptoDeadline` uses the most recent ACK-eliciting in-flight packet and
returns `none` when only a non-ack-eliciting in-flight packet is present. That non-ack-eliciting
packet (PADDING-bearing, submitted through `onPacketSent`) is still recorded in `sent`, counted
in `bytesInFlight` and `WellFormed`, and its bytes are removed on ACK; it cannot be the lost
ack-eliciting trigger of persistent congestion. An ACK newly acknowledging only that
non-ack-eliciting packet leaves the RTT estimator unchanged, while resetting `ptoCount` to `0`
when `peerCompletedAddressValidation` holds and preserving it otherwise; an ACK with empty
`newlyAcked` preserves `ptoCount` even when validated, and an ACK whose largest acknowledged
packet is not newly acknowledged resets a validated `ptoCount` without changing the RTT. A PTO
expiry increments `ptoCount` and returns `probe = true` while retaining packets, including when a
loss time is still in the future; a loss-time expiry removes exactly the timed-out lost packets
with `probe = false`. Persistent congestion (RFC 9002 §7.6.2/Appendix B.8) requires two lost
ack-eliciting packets sent strictly after the recorded first RTT sample, no acknowledged packet
send time strictly between their send times (answered by the per-in-flight `ackedAfter` map,
which includes the current ACK's newly acknowledged send times before the decision), and a
send-time span strictly greater than three PTO bases including `maxAckDelay`; it collapses the
congestion window to `2 * maxDatagramSize`, while an equal-duration span or an intervening
acknowledged send time does not. `ackedAfter` holds at most one `(packetNumber, time)` entry
per in-flight packet (`ackedAfter.length ≤ sent.length`), in `sent` order, with the minimum
acknowledged send time strictly after that packet's `sentAt`; `onAck` and loss expiry restrict
it to the remaining in-flight packets, PTO expiry preserves it, and it clears to `[]` when
`sent` is empty. Packet numbers are fresh (unique among in-flight packets) and need not be
strictly increasing, and a new packet's send time is not earlier than any already-acknowledged
send time. Same-ACK between-acked controls cover a remaining packet whose entry is updated by
the current ACK, with before and equal-endpoint boundary controls; direct map controls cover
values equal to, strictly between, and outside the lost endpoints. A non-lost ACK control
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
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := none
          peerCompletedAddressValidation := true }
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
  let prBase : RecoveryState :=
    { RecoveryState.initial 1200 0 3 with ptoCount := 2 }
  let prAePacket : SentPacket :=
    { packetNumber := 1, sentAt := 100, size := 1200, ackEliciting := true }
  let prAck1 : ReceivedAck :=
    { ranges := [{ low := 1, high := 1 }], ackDelay := 0, largestAcked := 1 }
  let prAeSent := prBase.onPacketSent 1 100 1200 true
  let prRtt : RttState :=
    { latestRtt := 100, smoothedRtt := 100, rttVar := 50, minRtt := some 100 }
  let prAeExpected : AckOutcome :=
    { state :=
        { rtt := prRtt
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
      acked := [prAePacket]
      lost := []
      persistentCongestion := false }
  let prAeUnvalidBase : RecoveryState :=
    { prBase with peerCompletedAddressValidation := false }
  let prAeUnvalidSent := prAeUnvalidBase.onPacketSent 1 100 1200 true
  let prAeUnvalidExpected : AckOutcome :=
    { state :=
        { rtt := prRtt
          sent := []
          largestSent := some 1
          largestAcked := some 1
          lossTime := none
          ptoCount := 2
          congestion :=
            { maxDatagramSize := 1200, cwnd := 13200, ssthresh := none,
              recoveryStartTime := none, bytesInFlight := 0 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := some 200
          peerCompletedAddressValidation := false }
      acked := [prAePacket]
      lost := []
      persistentCongestion := false }
  let prNonAeBase : RecoveryState :=
    { RecoveryState.initial 1200 0 3 with ptoCount := 2 }
  let prNonAePacket : SentPacket :=
    { packetNumber := 2, sentAt := 500, size := 100, ackEliciting := false }
  let prNonAeAck : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }], ackDelay := 0, largestAcked := 2 }
  let prNonAeSent := prNonAeBase.onPacketSent 2 500 100 false
  let prNonAeExpected : AckOutcome :=
    { state :=
        { rtt := RttState.initial
          sent := []
          largestSent := some 2
          largestAcked := some 2
          lossTime := none
          ptoCount := 0
          congestion :=
            { maxDatagramSize := 1200, cwnd := 12100, ssthresh := none,
              recoveryStartTime := none, bytesInFlight := 0 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := none
          peerCompletedAddressValidation := true }
      acked := [prNonAePacket]
      lost := []
      persistentCongestion := false }
  let prNonAeUnvalidBase : RecoveryState :=
    { prNonAeBase with peerCompletedAddressValidation := false }
  let prNonAeUnvalidSent := prNonAeUnvalidBase.onPacketSent 2 500 100 false
  let prNonAeUnvalidExpected : AckOutcome :=
    { state :=
        { rtt := RttState.initial
          sent := []
          largestSent := some 2
          largestAcked := some 2
          lossTime := none
          ptoCount := 2
          congestion :=
            { maxDatagramSize := 1200, cwnd := 12100, ssthresh := none,
              recoveryStartTime := none, bytesInFlight := 0 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := none
          peerCompletedAddressValidation := false }
      acked := [prNonAePacket]
      lost := []
      persistentCongestion := false }
  let prEmptyBase : RecoveryState :=
    { RecoveryState.initial 1200 0 3 with ptoCount := 2 }
  let prEmptySent :=
    (prEmptyBase.onPacketSent 1 100 1200 true).onPacketSent 2 200 1200 true
  let prEmptyAck1 : ReceivedAck :=
    { ranges := [{ low := 1, high := 1 }], ackDelay := 0, largestAcked := 1 }
  let prEmptyPrior : RecoveryState :=
    match prEmptySent.onAck 300 prEmptyAck1 false with
    | .ok o => { o.state with ptoCount := 2 }
    | .error _ => prEmptySent
  let prEmptyAck2 : ReceivedAck :=
    { ranges := [{ low := 1, high := 1 }], ackDelay := 0, largestAcked := 1 }
  let prEmptyExpected : AckOutcome :=
    { state :=
        { rtt := { latestRtt := 200, smoothedRtt := 200, rttVar := 100,
                   minRtt := some 200 }
          sent := [{ packetNumber := 2, sentAt := 200, size := 1200,
                     ackEliciting := true }]
          largestSent := some 2
          largestAcked := some 1
          lossTime := none
          ptoCount := 2
          congestion :=
            { maxDatagramSize := 1200, cwnd := 13200, ssthresh := none,
              recoveryStartTime := none, bytesInFlight := 1200 }
          maxAckDelay := 0
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := some 300
          peerCompletedAddressValidation := true }
      acked := []
      lost := []
      persistentCongestion := false }
  let prPriorBase : RecoveryState :=
    { RecoveryState.initial 1200 0 3 with ptoCount := 2 }
  let prPriorSent :=
    (prPriorBase.onPacketSent 1 2_000 1200 true).onPacketSent 2 3_000 1200 true
  let prPriorAck1 : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }], ackDelay := 0, largestAcked := 2 }
  let prPriorState : RecoveryState :=
    match prPriorSent.onAck 4_000 prPriorAck1 false with
    | .ok o => { o.state with ptoCount := 2 }
    | .error _ => prPriorSent
  let prPriorAck2 : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }, { low := 1, high := 1 }],
      ackDelay := 0, largestAcked := 2 }
  let prPriorPacket : SentPacket :=
    { packetNumber := 1, sentAt := 2_000, size := 1200, ackEliciting := true }
  let prPriorExpected : AckOutcome :=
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
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := some 4000
          peerCompletedAddressValidation := true }
      acked := [prPriorPacket]
      lost := []
      persistentCongestion := false }
  let D := persistentCongestionDuration rtt4 0
  let tStrict := 1 + D + 1
  let tEqual := 1 + D
  let nowStrict := tStrict + 1_000_000
  let nowEqual := tEqual + 1_000_000
  let mkPkt (pn : Nat) (t : Time) (ae : Bool) : SentPacket :=
    { packetNumber := pn, sentAt := t, size := 1200, ackEliciting := ae }
  let spanLost (t1 t2 : Time) (ae1 ae2 : Bool) : List SentPacket :=
    [mkPkt 1 t1 ae1, mkPkt 5 t2 ae2]
  let pcBase (first : Option Time) : RecoveryState :=
    { RecoveryState.initial 1200 0 3 with rtt := rtt4, firstRttSample := first }
  let pcSent2 (first : Option Time) (ae1 : Bool) (ae5 : Bool) (t5 : Time) : RecoveryState :=
    ((pcBase first).onPacketSent 1 1 1200 ae1).onPacketSent 5 t5 1200 ae5
  let pcState2 (first : Option Time) (ae1 : Bool) (ae5 : Bool) (t5 : Time) : RecoveryState :=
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
          ackDelayExponent := 3
          ackedAfter := []
          firstRttSample := some 200
          peerCompletedAddressValidation := true }
      acked := [p1]
      lost := []
      persistentCongestion := false }
  let rbBase : RecoveryState :=
    { RecoveryState.initial 1200 0 3 with rtt := rtt4, firstRttSample := some 0 }
  let rbSent (t2 : Time) : RecoveryState :=
    (((rbBase.onPacketSent 8 1 1200 true).onPacketSent 2 t2 1200 false).onPacketSent
      9 tStrict 1200 true)
  let rbAck : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }], ackDelay := 0, largestAcked := 2 }
  let rbAckExpected (t2 : Time) (entries : List (Nat × Time)) : AckOutcome :=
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
          ackedAfter := entries
          firstRttSample := some 0
          peerCompletedAddressValidation := true }
      acked := [mkPkt 2 t2 false]
      lost := []
      persistentCongestion := false }
  let rbTimeoutState (t2 : Time) : RecoveryState :=
    match (rbSent t2).onAck tStrict rbAck false with
    | .ok o => { o.state with largestAcked := some 9, lossTime := some nowStrict }
    | .error _ => rbBase
  let rbTimeoutExpected (cwnd : Nat) : TimeoutOutcome :=
    { state :=
        { rtt := rtt4
          sent := []
          largestSent := some 9
          largestAcked := some 9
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
      lost := [mkPkt 8 1 true, mkPkt 9 tStrict true]
      probe := false }
  let caSent (t5 : Time) : RecoveryState :=
    (((rbBase.onPacketSent 1 1 1200 true).onPacketSent 5 t5 1200 false).onPacketSent
      4 tStrict 1200 true)
  let caAck : ReceivedAck :=
    { ranges := [{ low := 5, high := 5 }], ackDelay := 0, largestAcked := 5 }
  let caAckExpected (t5 : Time) (cwnd : Nat) (pc : Bool) : AckOutcome :=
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
  let caRes100 := (caSent 100).onAck nowStrict caAck false
  let caRes0 := (caSent 0).onAck nowStrict caAck false
  let caResStrict := (caSent tStrict).onAck nowStrict caAck false
  let sameAckBase (t5 : Time) : RecoveryState :=
    ((((pcBase (some 0)).onPacketSent 1 1 1200 true).onPacketSent 5 t5 1200 false).onPacketSent
      4 tStrict 1200 true).onPacketSent 8 50 1200 true
  let sameAck : ReceivedAck :=
    { ranges := [{ low := 5, high := 5 }], ackDelay := 0, largestAcked := 5 }
  let sameAckExpected (t5 : Time) (afterMap : List (Nat × Time)) (cwnd : Nat)
      (pc : Bool) : AckOutcome :=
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
  let sameAckRes100 := (sameAckBase 100).onAck nowStrict sameAck false
  let sameAckRes0 := (sameAckBase 0).onAck nowStrict sameAck false
  let sameAckResStrict := (sameAckBase tStrict).onAck nowStrict sameAck false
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
  , checkEq "pc/predicate-acked-at-endpoint-boundary" true
      (pcPred (some 0) [(1, 1)] lostStrict)
  , checkEq "pc/predicate-acked-at-q-endpoint" true
      (pcPred (some 0) [(1, tStrict)] lostStrict)
  , checkEq "pc/predicate-acked-strictly-between-boundary" false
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
  ++ expectAck "ptoDeadline/none-nonEliciting/ack-removes-bytes" stNonAe nonAeAckExpected
      (stNonAe.onAck 1000 ack2 false)
  ++ expectAck "control/non-lost-ack" ctrlState ctrlExpected
      (ctrlState.onAck 200 ack1 false)
  ++ expectAck "pto-reset/validated-ack-eliciting" prAeSent prAeExpected
      (prAeSent.onAck 200 prAck1 false)
  ++ expectAck "pto-reset/unvalidated-ack-eliciting" prAeUnvalidSent prAeUnvalidExpected
      (prAeUnvalidSent.onAck 200 prAck1 false)
  ++ expectAck "pto-reset/validated-non-ack-eliciting-only" prNonAeSent prNonAeExpected
      (prNonAeSent.onAck 1000 prNonAeAck false)
  ++ expectAck "pto-reset/unvalidated-non-ack-eliciting-only"
      prNonAeUnvalidSent prNonAeUnvalidExpected
      (prNonAeUnvalidSent.onAck 1000 prNonAeAck false)
  ++ expectAck "pto-reset/validated-empty-newly-acked-preserved"
      prEmptyPrior prEmptyExpected
      (prEmptyPrior.onAck 400 prEmptyAck2 false)
  ++ expectAck "pto-reset/largest-acked-not-newly-acked-resets"
      prPriorState prPriorExpected
      (prPriorState.onAck 5_000 prPriorAck2 false)
  ++ expectAck "pc/onAck-strict" (pcAckSent tStrict) pcAckStrictExpected
      ((pcAckSent tStrict).onAck (tStrict + 4000) pcAck false)
  ++ expectAck "pc/onAck-equal-control" (pcAckSent tEqual) pcAckEqualExpected
      ((pcAckSent tEqual).onAck (tEqual + 4000) pcAck false)
  ++ expectAck "pc/history-retained-ack-1" hSent1 hAck1Expected hAck1Result
  ++ expectAck "pc/history-retained-ack-2" hSent2 hAck2Expected hAck2Result
  ++ [ checkEq "pc/history-retained-timeout" hTimeoutExpected
        (hAfterAck2.onTimeout 4_002_838) ]
  ++ expectAck "pc/history-retained-between" (rbSent 100)
      (rbAckExpected 100 [(8, 100)]) ((rbSent 100).onAck tStrict rbAck false)
  ++ [ checkEq "pc/history-retained-between/ackedAfter" [(8, 100)]
         (rbTimeoutState 100).ackedAfter
     , checkEq "pc/history-retained-between/timeout"
         (rbTimeoutExpected 6600) ((rbTimeoutState 100).onTimeout nowStrict)
     , checkEq "pc/history-retained-between/timeout-ackedAfter" []
         ((rbTimeoutState 100).onTimeout nowStrict).state.ackedAfter
     ]
  ++ expectAck "pc/history-pruned-before" (rbSent 0)
      (rbAckExpected 0 []) ((rbSent 0).onAck tStrict rbAck false)
  ++ [ checkEq "pc/history-pruned-before/ackedAfter" []
         (rbTimeoutState 0).ackedAfter
     , checkEq "pc/history-pruned-before/timeout"
         (rbTimeoutExpected 2400) ((rbTimeoutState 0).onTimeout nowStrict)
     , checkEq "pc/history-pruned-before/timeout-ackedAfter" []
         ((rbTimeoutState 0).onTimeout nowStrict).state.ackedAfter
     ]
  ++ expectAck "pc/history-pruned-at-floor-boundary" (rbSent 1)
      (rbAckExpected 1 []) ((rbSent 1).onAck tStrict rbAck false)
  ++ [ checkEq "pc/history-pruned-at-floor-boundary/ackedAfter" []
         (rbTimeoutState 1).ackedAfter
     , checkEq "pc/history-pruned-at-floor-boundary/timeout"
         (rbTimeoutExpected 2400) ((rbTimeoutState 1).onTimeout nowStrict)
     , checkEq "pc/history-pruned-at-floor-boundary/timeout-ackedAfter" []
         ((rbTimeoutState 1).onTimeout nowStrict).state.ackedAfter
     ]
  ++ expectAck "pc/history-current-ack-between" (caSent 100)
      (caAckExpected 100 6600 false) caRes100
  ++ expectAck "pc/history-current-ack-pruned-control" (caSent 0)
      (caAckExpected 0 2400 true) caRes0
  ++ expectAck "pc/history-current-ack-endpoint-control" (caSent tStrict)
      (caAckExpected tStrict 2400 true) caResStrict
  ++ expectAck "same-ack/between-updates-remaining" (sameAckBase 100)
      (sameAckExpected 100 [(8, 100)] 6600 false) sameAckRes100
  ++ expectAck "same-ack/before-control" (sameAckBase 0)
      (sameAckExpected 0 [] 2400 true) sameAckRes0
  ++ expectAck "same-ack/equal-boundary-control" (sameAckBase tStrict)
      (sameAckExpected tStrict [(8, tStrict)] 2400 true) sameAckResStrict
  ++ [ checkEq "pc/history-current-ack-between/ackedAfter" []
         (match caRes100 with
          | .ok o => o.state.ackedAfter
          | .error _ => [(999, 999)])
     , checkEq "pc/history-current-ack-pruned-control/ackedAfter" []
         (match caRes0 with
          | .ok o => o.state.ackedAfter
          | .error _ => [(999, 999)])
     , checkEq "pc/history-current-ack-endpoint-control/ackedAfter" []
         (match caResStrict with
          | .ok o => o.state.ackedAfter
          | .error _ => [(999, 999)])
     , checkEq "same-ack/between-updates-remaining/ackedAfter" [(8, 100)]
         (match sameAckRes100 with
          | .ok o => o.state.ackedAfter
          | .error _ => [(999, 999)])
     , checkEq "same-ack/before-control/ackedAfter" []
         (match sameAckRes0 with
          | .ok o => o.state.ackedAfter
          | .error _ => [(999, 999)])
     , checkEq "same-ack/equal-boundary-control/ackedAfter" [(8, tStrict)]
         (match sameAckResStrict with
          | .ok o => o.state.ackedAfter
          | .error _ => [(999, 999)])
     ]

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
