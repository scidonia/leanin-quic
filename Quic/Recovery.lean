import Quic.Ack

/-!
# Recovery: RTT estimation, loss detection, PTO, persistent congestion and NewReno

This module implements the pure RFC 9002 recovery core for a single packet-number space:
RTT/EWMA estimation, packet- and time-threshold loss detection, PTO with backoff, persistent
congestion detection, NewReno congestion-control transitions and bytes-in-flight accounting.
Every `Time` value is an explicit nanosecond value supplied by the caller; no function reads a
clock, opens a socket or uses FFI. The decoded `ReceivedAck.ackDelay` is in microseconds and
`RecoveryState.ackRtt` converts it to nanoseconds before calling the nanosecond RTT estimator.
RFC 9002 §5.1 sampling: `RttState.update` keeps `latestRtt` as the raw elapsed sample
`now - sentAt` and applies ACK-delay adjustment only to `smoothedRtt` and `rttVar`; `minRtt` is
updated from the raw sample, so `RttState.lossDelay` uses the raw `latestRtt`.
`RecoveryState.onAck` updates the estimator only when the newly acknowledged packets include the
ACK's `largestAcked` packet and at least one newly acknowledged packet is ack-eliciting; the
sample uses only the largest acknowledged packet's `sentAt`, and otherwise the estimator state
is unchanged. The PTO backoff count resets in `onAck` iff
`s.peerCompletedAddressValidation` holds and at least one packet is newly acknowledged; the reset
is not conditioned on the newly acknowledged packets being ack-eliciting.

Persistent congestion requires two lost ack-eliciting packets sent strictly after the recorded
`firstRttSample`, no acknowledged packet sent strictly between their send times (answered from
`ackedAfter`), and a send-time span strictly greater than the persistent-congestion duration
(which always includes `maxAckDelay`). `peerCompletedAddressValidation` defaults to `true`
(server, or a client whose server address validation is complete); a client before that sets it
to `false` until `PeerCompletedAddressValidation()` holds. `firstRttSample` records the `now` of
the first RTT-sampling ACK.

`ackedAfter` is a per-in-flight-packet map, not an acknowledged-packet history: for each
in-flight packet `q` for which at least one acknowledged packet was sent strictly after
`q.sentAt`, it holds exactly one entry `(q.packetNumber, a)` where `a` is the minimum
acknowledged send time strictly greater than `q.sentAt`; no entry exists otherwise. Entries
follow `sent` order, so `ackedAfter.length ≤ sent.length`, and `ackedAfter = []` when `sent = []`.
`onAck` updates the map with the current ACK's newly acknowledged send times before deciding
persistent congestion and stores the map restricted to the remaining in-flight packets; loss
expiry in `onTimeout` restricts the stored map to the remaining packets; PTO expiry and
`onPacketSent` leave it unchanged. This representation is sound under the caller contract: a
packet's `sentAt ≤ now` when its ACK or loss is processed; a packet number passed to
`onPacketSent` is fresh (unique among currently in-flight packets, not required to be strictly
increasing); and a newly sent packet's `now` is not earlier than the `sentAt` of any packet
already acknowledged before that call. Thus a new packet has no acknowledged send time after
its `sentAt`, and the minimum acknowledged send time after each in-flight packet's `sentAt`
answers every interval query with at most one map entry per in-flight packet.

`RecoveryState.sent` is the in-flight sent-packet list. Callers submit to `onPacketSent` only
packets that enter flight per RFC 9002 §2/Appendix A.3: ack-eliciting packets and non-ack-eliciting
packets containing PADDING. ACK-only packets are not submitted and do not enter `sent`,
`bytesInFlight`, or `largestSent`. Non-ack-eliciting in-flight packets are counted in
`bytesInFlight` (and so appear in `WellFormed`) but are ignored by `ptoDeadline` and cannot
serve as a lost endpoint of persistent congestion, which requires two lost ack-eliciting packets.

* `RttState.update` applies the first-sample and 7/8-3/4 EWMA rules in nanoseconds with ACK delay
  clamped to `maxAckDelay` once the handshake is confirmed; `latestRtt` and `minRtt` stay raw
  while only `smoothedRtt` and `rttVar` use the delay-adjusted sample.
* `RecoveryState.onAck` and `RecoveryState.onTimeout` advance a single-space recovery state,
  returning acknowledged and lost packets and the resulting state.
* `CongestionState` applies NewReno slow start, congestion avoidance, loss reduction, recovery
  suppression and persistent-congestion collapse while maintaining `bytesInFlight`.
-/

namespace Quic

/-- Timer granularity in nanoseconds (1 ms). -/
def kGranularity : Time := 1_000_000

/-- Initial RTT estimate in nanoseconds (333 ms). -/
def kInitialRtt : Time := 333_000_000

/-- Packet-number reordering threshold for loss detection. -/
def kPacketThreshold : Nat := 3

/-- Persistent congestion duration multiplier of the PTO base. -/
def kPersistentCongestionThreshold : Nat := 3

/-- Initial congestion window for a given maximum datagram size. -/
def kInitialWindow (maxDatagramSize : Nat) : Nat :=
  min (10 * maxDatagramSize) (max (2 * maxDatagramSize) 14720)

/-- Minimum congestion window for a given maximum datagram size. -/
def kMinimumWindow (maxDatagramSize : Nat) : Nat := 2 * maxDatagramSize

/-- Absolute difference of two naturals. -/
def natAbsDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

/-- RTT estimator state: latest sample, smoothed RTT, RTT variance and the minimum observed RTT. -/
structure RttState where
  latestRtt : Time
  smoothedRtt : Time
  rttVar : Time
  minRtt : Option Time
  deriving Repr, DecidableEq, BEq

/-- Initial RTT state: smoothed RTT `kInitialRtt`, variance `kInitialRtt / 2`, no minimum yet. -/
def RttState.initial : RttState :=
  { latestRtt := 0, smoothedRtt := kInitialRtt, rttVar := kInitialRtt / 2, minRtt := none }

/-- Update the RTT estimator with a sample `now - sentAt`.

`sentAt`, `now`, `ackDelay` and `maxAckDelay` are `Time` nanoseconds. The first sample sets
`latestRtt`, `smoothedRtt` and `minRtt` to the raw sample and `rttVar` to half of it, without
subtracting ACK delay. Later samples always set `latestRtt` to the raw sample `now - sentAt` and
update `minRtt` from the raw sample; the ACK delay (clamped to `maxAckDelay`, applied only when
the handshake is confirmed and the raw sample is at least `minRtt + delay`) is subtracted only to
form `adjusted`, which feeds the 7/8 smoothed-RTT and 3/4 RTT-variance EWMA. -/
def RttState.update (r : RttState) (sentAt now ackDelay : Time)
    (handshakeConfirmed : Bool) (maxAckDelay : Time) : RttState :=
  let raw := now - sentAt
  match r.minRtt with
  | none =>
      { latestRtt := raw
        smoothedRtt := raw
        rttVar := raw / 2
        minRtt := some raw }
  | some m =>
      let delay := if handshakeConfirmed then min ackDelay maxAckDelay else 0
      let adjusted := if raw ≥ m + delay then raw - delay else raw
      { latestRtt := raw
        smoothedRtt := (7 * r.smoothedRtt + adjusted) / 8
        rttVar := (3 * r.rttVar + natAbsDiff r.smoothedRtt adjusted) / 4
        minRtt := some (min m raw) }

/-- Time-threshold loss delay: 9/8 of the larger of the raw latest RTT and the smoothed RTT,
floored at the timer granularity. -/
def RttState.lossDelay (r : RttState) : Time :=
  max (((max r.latestRtt r.smoothedRtt) * 9) / 8) kGranularity

/-- Base PTO duration before exponential backoff: smoothed RTT plus the larger of 4 times the RTT
variance and the timer granularity, plus the peer's max ACK delay. -/
def RttState.ptoBase (r : RttState) (maxAckDelay : Time) : Time :=
  r.smoothedRtt + max (4 * r.rttVar) kGranularity + maxAckDelay

/-- PTO duration with exponential backoff by the probe count. -/
def RttState.pto (r : RttState) (maxAckDelay : Time) (ptoCount : Nat) : Time :=
  RttState.ptoBase r maxAckDelay * 2 ^ ptoCount

/-- Persistent-congestion duration: three times the PTO base. -/
def persistentCongestionDuration (r : RttState) (maxAckDelay : Time) : Time :=
  RttState.ptoBase r maxAckDelay * kPersistentCongestionThreshold

/-- An in-flight sent packet: packet number, explicit send time, wire size and whether it is
ACK-eliciting. Callers record in `RecoveryState.sent` only submitted in-flight packets
(ack-eliciting packets or non-ack-eliciting packets containing PADDING); `ackEliciting = false`
marks a non-ack-eliciting in-flight packet, not an ACK-only packet. ACK-only packets are not
submitted to `RecoveryState.onPacketSent`. -/
structure SentPacket where
  packetNumber : Nat
  sentAt : Time
  size : Nat
  ackEliciting : Bool
  deriving Repr, DecidableEq, BEq

/-- Total wire bytes of a list of sent packets. -/
def RecoveryState.sentBytes (ps : List SentPacket) : Nat :=
  ps.foldl (fun acc p => acc + p.size) 0

/-- NewReno congestion-control state for one maximum datagram size. -/
structure CongestionState where
  maxDatagramSize : Nat
  cwnd : Nat
  ssthresh : Option Nat
  recoveryStartTime : Option Time
  bytesInFlight : Nat
  deriving Repr, DecidableEq, BEq

/-- Initial congestion state: initial window, no slow-start threshold, no recovery epoch, no bytes
in flight. -/
def CongestionState.initial (maxDatagramSize : Nat) : CongestionState :=
  { maxDatagramSize := maxDatagramSize,
    cwnd := kInitialWindow maxDatagramSize,
    ssthresh := none,
    recoveryStartTime := none,
    bytesInFlight := 0 }

/-- Minimum congestion window of this state (`2 * maxDatagramSize`). -/
def CongestionState.minimumWindow (c : CongestionState) : Nat :=
  kMinimumWindow c.maxDatagramSize

/-- Sending is permitted strictly below the congestion window. -/
def CongestionState.canSend (c : CongestionState) : Bool :=
  decide (c.bytesInFlight < c.cwnd)

/-- Whether a packet sent at `sentAt` falls in the current recovery epoch: it was sent at or
before the recovery start time. -/
def CongestionState.inCongestionRecovery (c : CongestionState) (sentAt : Time) : Bool :=
  match c.recoveryStartTime with
  | some t => decide (sentAt ≤ t)
  | none => false

/-- Account for `bytes` sent by adding them to the bytes in flight. -/
def CongestionState.onSent (c : CongestionState) (bytes : Nat) : CongestionState :=
  { c with bytesInFlight := c.bytesInFlight + bytes }

/-- NewReno acknowledgement transition.

Subtract `ackedBytes` from the bytes in flight. A packet sent at or before the current recovery
start time does not grow the window. Otherwise any recovery epoch is cleared, then the window
grows in slow start by `ackedBytes` or in congestion avoidance by
`maxDatagramSize * ackedBytes / cwnd` (floor). -/
def CongestionState.onPacketAcked (c : CongestionState) (sentAt : Time)
    (ackedBytes : Nat) : CongestionState :=
  if CongestionState.inCongestionRecovery c sentAt then
    { c with bytesInFlight := c.bytesInFlight - ackedBytes }
  else
    let c' := { c with bytesInFlight := c.bytesInFlight - ackedBytes,
                       recoveryStartTime := none }
    match c'.ssthresh with
    | none => { c' with cwnd := c'.cwnd + ackedBytes }
    | some s =>
        if c'.cwnd < s then
          { c' with cwnd := c'.cwnd + ackedBytes }
        else
          { c' with cwnd := c'.cwnd + c'.maxDatagramSize * ackedBytes / c'.cwnd }

/-- NewReno loss transition.

Subtract the lost packets' bytes from the bytes in flight. When no packets are lost the state is
unchanged. Otherwise, if the most recent lost packet was sent at or before the recovery start
time, the window is unchanged; else a new recovery epoch starts at `now`, `ssthresh` becomes
`cwnd / 2` and `cwnd` becomes `max (cwnd / 2) (minimumWindow)`. -/
def CongestionState.onPacketsLost (c : CongestionState) (now : Time)
    (lost : List SentPacket) : CongestionState :=
  match lost with
  | [] => c
  | _ =>
      let lastSentAt := lost.foldl (fun acc p => max acc p.sentAt) 0
      let c' := { c with bytesInFlight := c.bytesInFlight - RecoveryState.sentBytes lost }
      if CongestionState.inCongestionRecovery c lastSentAt then
        c'
      else
        { c' with
          recoveryStartTime := some now
          ssthresh := some (c.cwnd / 2)
          cwnd := max (c.cwnd / 2) (CongestionState.minimumWindow c) }

/-- Persistent-congestion response: collapse the congestion window to the minimum window. -/
def CongestionState.onPersistentCongestion (c : CongestionState) : CongestionState :=
  { c with cwnd := kMinimumWindow c.maxDatagramSize }

/-- Single-space recovery state: RTT estimator, in-flight sent packets, largest sent and
acknowledged packet numbers, loss timer, PTO count, congestion state, the space's ACK delay
parameters, the acknowledged-after map for in-flight packets, the first RTT-sample time and
whether peer address validation is complete. `sent` is the in-flight sent-packet list: callers
submit ack-eliciting packets and non-ack-eliciting packets containing PADDING through
`onPacketSent`, while ACK-only packets are not submitted and do not enter `sent`,
`bytesInFlight`, or `largestSent`.

`ackedAfter` is a per-in-flight-packet map, not an acknowledged-packet history. For each
in-flight packet `q` for which at least one acknowledged packet was sent strictly after
`q.sentAt`, it holds exactly one entry `(q.packetNumber, a)` where `a` is the minimum
acknowledged send time strictly greater than `q.sentAt`; no entry exists otherwise. Entries
follow `sent` order with unique in-flight keys, so `ackedAfter.length ≤ sent.length`, and
`ackedAfter = []` when `sent = []`. `onAck` updates it with the current ACK's newly acknowledged
send times before deciding persistent congestion and stores the result restricted to the
remaining in-flight packets; loss expiry in `onTimeout` restricts it to the remaining packets;
PTO expiry and `onPacketSent` leave it unchanged. The representation invariant is documented
rather than part of `WellFormed`. Caller preconditions: a packet's `sentAt ≤ now` when its ACK
or loss is processed; packet numbers passed to `onPacketSent` are fresh (unique among currently
in-flight packets, not required to be strictly increasing); and a newly sent packet's `now` is
not earlier than the `sentAt` of any packet already acknowledged before that call. `firstRttSample`
is the `now` at which the first RTT sample was taken and is preserved thereafter.
`peerCompletedAddressValidation` is whether `PeerCompletedAddressValidation()` holds for this
space: it defaults to `true` (a server, or a client whose server address validation is complete)
and a client before that holds `false` until the predicate becomes true. -/
structure RecoveryState where
  rtt : RttState
  sent : List SentPacket
  largestSent : Option Nat
  largestAcked : Option Nat
  lossTime : Option Time
  ptoCount : Nat
  congestion : CongestionState
  maxAckDelay : Time
  ackDelayExponent : Nat
  /-- Per-in-flight-packet acknowledged-after map: entries `(q.packetNumber, a)` in `sent` order
  where `a` is the minimum acknowledged send time strictly greater than `q.sentAt`; at most one
  entry per in-flight packet, so `ackedAfter.length ≤ sent.length`, and `[]` when `sent = []`. -/
  ackedAfter : List (Nat × Time)
  firstRttSample : Option Time
  peerCompletedAddressValidation : Bool
  deriving Repr, DecidableEq, BEq

/-- Initial recovery state for a space with the given maximum datagram size, max ACK delay and
ACK delay exponent. No packets have been acknowledged, no RTT sample has been taken and peer
address validation is assumed complete. -/
def RecoveryState.initial (maxDatagramSize : Nat) (maxAckDelay : Time)
    (ackDelayExponent : Nat) : RecoveryState :=
  { rtt := RttState.initial
    sent := []
    largestSent := none
    largestAcked := none
    lossTime := none
    ptoCount := 0
    congestion := CongestionState.initial maxDatagramSize
    maxAckDelay := maxAckDelay
    ackDelayExponent := ackDelayExponent
    ackedAfter := []
    firstRttSample := none
    peerCompletedAddressValidation := true }

/-- Well-formed recovery state: the congestion state's bytes in flight equal the in-flight sent
bytes, the congestion window is at least the minimum window, packet numbers in flight are unique,
the delay exponent is within 0..20, every in-flight packet number is at most `largestSent`, and
`largestAcked` does not exceed `largestSent`. -/
def RecoveryState.WellFormed (s : RecoveryState) : Prop :=
  s.congestion.bytesInFlight = RecoveryState.sentBytes s.sent
    ∧ kMinimumWindow s.congestion.maxDatagramSize ≤ s.congestion.cwnd
    ∧ (s.sent.map SentPacket.packetNumber).Nodup
    ∧ s.ackDelayExponent ≤ 20
    ∧ (∀ p ∈ s.sent, match s.largestSent with
        | none => False
        | some l => p.packetNumber ≤ l)
    ∧ (match s.largestAcked, s.largestSent with
        | some a, some l => a ≤ l
        | some _, none => False
        | none, _ => True)

/-- Record a newly sent packet: append it to the in-flight list, add its size to the bytes in
flight and advance `largestSent`. The caller supplies a fresh packet number — unique among
currently in-flight packets; strictly increasing packet numbers are not required — and submits
only in-flight packets (ack-eliciting packets or non-ack-eliciting packets containing PADDING);
an ACK-only packet is not submitted and does not enter `sent`, `bytesInFlight`, or `largestSent`.
A submitted non-ack-eliciting in-flight packet is counted in `sent` and `bytesInFlight` while
being excluded from `ptoDeadline` and from the lost-ack-eliciting trigger of persistent
congestion. The caller also ensures `now` is not earlier than the `sentAt` of any packet already
acknowledged before this call (callers advancing explicit `Time` monotonically satisfy this), so
the new packet has no acknowledged send time after its `sentAt` and `ackedAfter` is left
unchanged. -/
def RecoveryState.onPacketSent (s : RecoveryState) (pn : Nat) (now : Time)
    (size : Nat) (ackEliciting : Bool) : RecoveryState :=
  { s with
    sent := s.sent ++ [{ packetNumber := pn, sentAt := now, size := size,
                         ackEliciting := ackEliciting }]
    largestSent := some (match s.largestSent with
      | none => pn
      | some l => max l pn)
    congestion := CongestionState.onSent s.congestion size }

/-- Whether packet `p` is declared lost by packet or time threshold at `now`, given the largest
acknowledged packet number. Packets above `largestAcked` are never lost by this check. -/
def RecoveryState.isLostNow (rtt : RttState) (largestAcked : Option Nat)
    (now : Time) (p : SentPacket) : Bool :=
  match largestAcked with
  | none => false
  | some largest =>
      decide (p.packetNumber ≤ largest) &&
        (decide (p.packetNumber + kPacketThreshold ≤ largest) ||
          decide (p.sentAt + RttState.lossDelay rtt ≤ now))

/-- Stored earliest acknowledged send time for packet number `pn`, if any. -/
def RecoveryState.ackedAfterLookup (stored : List (Nat × Time)) (pn : Nat) : Option Time :=
  (stored.find? (fun e => e.1 == pn)).map (fun e => e.2)

/-- Persistent-congestion detection (RFC 9002 §7.6.2/Appendix B.8): true iff there exist two
lost ack-eliciting packets `p`, `q` with `p.sentAt < q.sentAt`, both sent strictly after the
recorded `firstRttSample`, whose send-time span is strictly greater than
`persistentCongestionDuration rtt maxAckDelay`, and with no acknowledged send time strictly
between `p.sentAt` and `q.sentAt`. The acknowledged-after map is consulted at the earlier
endpoint's packet number: an absent entry means no acknowledged send time lies strictly after
`p.sentAt`, and a present minimum `a` lies strictly between exactly when `p.sentAt < a < q.sentAt`
(a value outside that interval does not disqualify the span). A `none` first sample never
qualifies. Packets outside `lost` neither qualify as endpoints nor disqualify a span. -/
def RecoveryState.persistentCongestion (rtt : RttState) (maxAckDelay : Time)
    (firstRttSample : Option Time) (ackedAfterMap : List (Nat × Time))
    (lost : List SentPacket) : Bool :=
  match firstRttSample with
  | none => false
  | some first =>
      let duration := persistentCongestionDuration rtt maxAckDelay
      let eligible := lost.filter (fun p =>
        p.ackEliciting && decide (first < p.sentAt))
      eligible.any (fun q =>
        eligible.any (fun p =>
          decide (p.sentAt < q.sentAt) &&
          decide (q.sentAt - p.sentAt > duration) &&
          (match RecoveryState.ackedAfterLookup ackedAfterMap p.packetNumber with
           | none => true
           | some a => !(decide (p.sentAt < a) && decide (a < q.sentAt)))))

/-- The in-flight packets whose packet numbers fall in the acknowledged ranges. -/
def RecoveryState.newlyAcked (sent : List SentPacket) (ack : ReceivedAck) : List SentPacket :=
  sent.filter (fun p => decide (rangesContain ack.ranges p.packetNumber))

/-- The in-flight packets whose packet numbers fall outside the acknowledged ranges. -/
def RecoveryState.sentAfterAck (sent : List SentPacket) (ack : ReceivedAck) : List SentPacket :=
  sent.filter (fun p => !decide (rangesContain ack.ranges p.packetNumber))

/-- The packets of `sent` declared lost at `now` for the given estimator state and largest
acknowledged packet number. -/
def RecoveryState.lostNow (rtt : RttState) (largestAcked : Option Nat) (now : Time)
    (sent : List SentPacket) : List SentPacket :=
  sent.filter (fun p => RecoveryState.isLostNow rtt largestAcked now p)

/-- The packets of `sent` not declared lost at `now` for the given estimator state and largest
acknowledged packet number. -/
def RecoveryState.remainingNow (rtt : RttState) (largestAcked : Option Nat) (now : Time)
    (sent : List SentPacket) : List SentPacket :=
  sent.filter (fun p => !RecoveryState.isLostNow rtt largestAcked now p)

/-- Earliest loss time over the packets in `sent` whose packet numbers do not exceed
`largestAcked`, or `none` when no packet is eligible. -/
def RecoveryState.nextLossTime (rtt : RttState) (largestAcked : Option Nat)
    (sent : List SentPacket) : Option Time :=
  let eligible := sent.filter (fun p =>
    match largestAcked with
    | none => false
    | some l => decide (p.packetNumber ≤ l))
  eligible.foldl
    (fun acc p =>
      let t := p.sentAt + RttState.lossDelay rtt
      match acc with
      | none => some t
      | some a => some (min a t))
    none

/-- Recompute the acknowledged-after map for the packets in `sent`: for each `q ∈ sent`, merge
its existing entry with every `a ∈ times` having `q.sentAt < a`, keeping the minimum; omit `q`
when no such time exists. The result follows `sent` order and has at most `sent.length`
entries. -/
def RecoveryState.updateAckedAfter (sent : List SentPacket) (times : List Time)
    (stored : List (Nat × Time)) : List (Nat × Time) :=
  sent.filterMap (fun q =>
    let prior := RecoveryState.ackedAfterLookup stored q.packetNumber
    let merged :=
      times.foldl
        (fun acc a =>
          if q.sentAt < a then
            match acc with
            | none => some a
            | some old => some (min old a)
          else acc)
        prior
    match merged with
    | none => none
    | some t => some (q.packetNumber, t))

/-- RTT state after an ACK, following RFC 9002 §5.1: update only when both conditions hold on
`newlyAcked` — it contains a packet with `packetNumber = largestAcked` (the ACK newly
acknowledges its largest acknowledged packet), and at least one newly acknowledged packet is
ack-eliciting. When both hold, the sample uses only the largest acknowledged packet's `sentAt`
and the decoded ACK delay; otherwise `s.rtt` is returned unchanged. `ackDelay` is microseconds
(the decoded `ReceivedAck.ackDelay` value), converted to nanoseconds by multiplication by 1000
before calling `RttState.update`; `now` and `s.maxAckDelay` are nanoseconds. -/
def RecoveryState.ackRtt (s : RecoveryState) (newlyAcked : List SentPacket)
    (largestAcked : Nat) (now : Time) (ackDelay : Time)
    (handshakeConfirmed : Bool) : RttState :=
  match newlyAcked.find? (fun p => p.packetNumber == largestAcked) with
  | none => s.rtt
  | some p =>
      if newlyAcked.any (fun q => q.ackEliciting) then
        RttState.update s.rtt p.sentAt now (ackDelay * 1000) handshakeConfirmed s.maxAckDelay
      else s.rtt

/-- PTO deadline: the send time of the most recent ACK-eliciting in-flight packet plus the
current PTO duration, or `none` when no ACK-eliciting packet is in flight. -/
def RecoveryState.ptoDeadline (s : RecoveryState) : Option Time :=
  let ae := s.sent.filter (fun p => p.ackEliciting)
  match ae with
  | [] => none
  | p :: ps =>
      let latest := ps.foldl (fun acc q => max acc q.sentAt) p.sentAt
      some (latest + RttState.pto s.rtt s.maxAckDelay s.ptoCount)

/-- Outcome of processing an ACK: the resulting state, the newly acknowledged and lost packets,
and whether persistent congestion was detected. -/
structure AckOutcome where
  state : RecoveryState
  acked : List SentPacket
  lost : List SentPacket
  persistentCongestion : Bool
  deriving Repr, DecidableEq, BEq

/-- Outcome of a timer expiry: the resulting state, any lost packets, and whether a probe must be
sent. -/
structure TimeoutOutcome where
  state : RecoveryState
  lost : List SentPacket
  probe : Bool
  deriving Repr, DecidableEq, BEq

/-- Process a received ACK at explicit time `now`.

The caller contract: a packet's `sentAt ≤ now` when its ACK is processed. Packet numbers need
not be strictly increasing. Refuses `.ackForUnsentPacket` when nothing has been sent or
`ack.largestAcked` exceeds `largestSent`. Otherwise the packets covered by the ACK ranges are removed, the RTT is updated
per RFC 9002 §5.1 only when the newly acknowledged packets contain `ack.largestAcked` and at
least one of them is ack-eliciting, sampling only the largest acknowledged packet's `sentAt`
with `ack.ackDelay` (microseconds, passed unchanged to the microsecond-to-nanosecond
`RecoveryState.ackRtt` boundary while `now` and `maxAckDelay` are nanoseconds); otherwise the
estimator state is unchanged. The first RTT-sampling ACK records its `now` in `firstRttSample`
if that field is still `none`. With `newlyAckedTimes := newlyAcked.map (fun p => p.sentAt)`,
the acknowledged-after map checked for persistent congestion is
`ackedAfterCheck := updateAckedAfter sentAfterAck newlyAckedTimes s.ackedAfter`, which includes
the current ACK's newly acknowledged send times for every packet remaining after the ACK. The
congestion state is advanced for each newly acknowledged packet in sent order, loss is detected
among the remaining packets by packet and time threshold, the congestion state is advanced for
lost packets, and persistent congestion is decided over the lost packets using the updated RTT,
`firstRttSample'` and `ackedAfterCheck`; when true it collapses the window. The stored map is
then restricted to the remaining in-flight packets as `updateAckedAfter remaining newlyAckedTimes
s.ackedAfter` (entries for acknowledged or lost packets are dropped, and an empty `sent` yields
`[]`). Thus at every returned state `ackedAfter.length ≤ sent.length`, entries follow `sent`
order with keys of in-flight packets, and each entry holds the minimum acknowledged send time
strictly greater than that packet's `sentAt`. The loss time is recomputed, and `ptoCount`
resets to `0` iff `peerCompletedAddressValidation` holds and at least one packet is newly
acknowledged (otherwise `ptoCount` is preserved). -/
def RecoveryState.onAck (s : RecoveryState) (now : Time) (ack : ReceivedAck)
    (handshakeConfirmed : Bool) : Except AckError AckOutcome :=
  match s.largestSent with
  | none => .error .ackForUnsentPacket
  | some largestSent =>
      if ack.largestAcked > largestSent then
        .error .ackForUnsentPacket
      else
        let newlyAcked := RecoveryState.newlyAcked s.sent ack
        let sentAfterAck := RecoveryState.sentAfterAck s.sent ack
        let rtt' :=
          RecoveryState.ackRtt s newlyAcked ack.largestAcked now ack.ackDelay handshakeConfirmed
        let sampled : Bool :=
          match newlyAcked.find? (fun p => p.packetNumber == ack.largestAcked) with
          | some _ => newlyAcked.any (fun p => p.ackEliciting)
          | none => false
        let firstRttSample' :=
          match sampled with
          | true =>
              (if s.firstRttSample = none then some now else s.firstRttSample)
          | false => s.firstRttSample
        let newlyAckedTimes := newlyAcked.map (fun p => p.sentAt)
        let ackedAfterCheck :=
          RecoveryState.updateAckedAfter sentAfterAck newlyAckedTimes s.ackedAfter
        let largestAcked' :=
          some (match s.largestAcked with
            | none => ack.largestAcked
            | some a => max a ack.largestAcked)
        let congestionAcked :=
          newlyAcked.foldl
            (fun c p => CongestionState.onPacketAcked c p.sentAt p.size)
            s.congestion
        let lost := RecoveryState.lostNow rtt' largestAcked' now sentAfterAck
        let remaining := RecoveryState.remainingNow rtt' largestAcked' now sentAfterAck
        let congestionLost := CongestionState.onPacketsLost congestionAcked now lost
        let pc :=
          RecoveryState.persistentCongestion rtt' s.maxAckDelay firstRttSample' ackedAfterCheck lost
        let congestion' :=
          if pc then CongestionState.onPersistentCongestion congestionLost
          else congestionLost
        let lossTime' := RecoveryState.nextLossTime rtt' largestAcked' remaining
        let ptoCount' :=
          if s.peerCompletedAddressValidation && !newlyAcked.isEmpty then 0 else s.ptoCount
        let ackedAfter' :=
          RecoveryState.updateAckedAfter remaining newlyAckedTimes s.ackedAfter
        .ok
          { state :=
              { s with
                rtt := rtt'
                sent := remaining
                largestAcked := largestAcked'
                lossTime := lossTime'
                ptoCount := ptoCount'
                congestion := congestion'
                ackedAfter := ackedAfter'
                firstRttSample := firstRttSample' }
            acked := newlyAcked
            lost := lost
            persistentCongestion := pc }

/-- Process a timer expiry at explicit time `now`.

When the loss time has expired (`lossTime = some t` with `t ≤ now`), recompute lost packets,
remove them, apply loss and persistent-congestion transitions using the current RTT,
`firstRttSample` and the stored `ackedAfter` map (no new acknowledged send times arrive on
timeout), then store the map restricted to the remaining in-flight packets
(`updateAckedAfter remaining [] s.ackedAfter`, which drops removed packet entries and is `[]`
when `remaining = []`); recompute the loss time, preserve `firstRttSample` and return
`probe = false`. Otherwise this is a PTO expiry: increment `ptoCount`, keep packets, window,
`ackedAfter` and `firstRttSample` unchanged, and return `probe = true`. -/
def RecoveryState.onTimeout (s : RecoveryState) (now : Time) : TimeoutOutcome :=
  match s.lossTime with
  | some t =>
      if t ≤ now then
        let lost := RecoveryState.lostNow s.rtt s.largestAcked now s.sent
        let remaining := RecoveryState.remainingNow s.rtt s.largestAcked now s.sent
        let congestionLost := CongestionState.onPacketsLost s.congestion now lost
        let pc :=
          RecoveryState.persistentCongestion s.rtt s.maxAckDelay s.firstRttSample s.ackedAfter lost
        let congestion' :=
          if pc then CongestionState.onPersistentCongestion congestionLost
          else congestionLost
        let lossTime' := RecoveryState.nextLossTime s.rtt s.largestAcked remaining
        let ackedAfter' := RecoveryState.updateAckedAfter remaining [] s.ackedAfter
        { state :=
            { s with
              sent := remaining
              lossTime := lossTime'
              congestion := congestion'
              ackedAfter := ackedAfter' }
          lost := lost
          probe := false }
      else
        { state := { s with ptoCount := s.ptoCount + 1 }
          lost := []
          probe := true }
  | none =>
      { state := { s with ptoCount := s.ptoCount + 1 }
        lost := []
        probe := true }

/-! ### Decidability of the public predicates -/

instance (s : RecoveryState) : Decidable (RecoveryState.WellFormed s) := by
  unfold RecoveryState.WellFormed
  cases hs : s.largestSent <;> cases ha : s.largestAcked <;>
    (dsimp only [hs, ha]; infer_instance)

end Quic
