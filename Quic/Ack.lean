/-!
# ACK processing: packet ranges, ACK delay and ACK frame fields (RFC 9000 §19.3, RFC 9002)

This module maintains a receiver's acknowledged packet-number ranges and ACK delay, emits the
RFC 9000 §19.3.1 ACK frame fields, and decodes received ACK fields back into canonical packet
ranges with typed refusals. Time is an explicit `Time` value (nanoseconds) supplied by the caller;
no function reads a clock, opens a socket or uses FFI. ACK delay on the wire and in decoded ACKs
is in microseconds; elapsed nanoseconds are floor-converted to whole microseconds before scaling.

* `AckRanges.receive` records a received packet number, merging contiguous or overlapping ranges
  and updating the largest received packet number and arrival time only for a larger packet.
* `AckRanges.ackDelayRaw` and `AckRanges.ackDelayMicros` floor elapsed nanoseconds to whole
  microseconds and scale ACK delay by `2 ^ ackDelayExponent` with floor encoding as on the wire.
* `AckRanges.frameFields` emits `largestAcked`, `ackDelayRaw`, `firstAckRange` and the additional
  `(gap, rangeLength)` pairs for the maintained canonical ranges.
* `decodeAck` validates the delay exponent, the first range and every additional range, returning
  a typed `AckError` for malformed input and canonical ranges within `[0, largestAcked]`
  otherwise.
-/

namespace Quic

/-- Explicit monotonic time in nanoseconds, supplied by the caller and never read from a clock. -/
abbrev Time := Nat

/-- An inclusive packet-number range `[low, high]`. -/
structure PacketRange where
  low : Nat
  high : Nat
  deriving Repr, DecidableEq, BEq

/-- Inclusive packet-number membership in a range. -/
def PacketRange.contains (r : PacketRange) (pn : Nat) : Prop :=
  r.low ≤ pn ∧ pn ≤ r.high

/-- Canonical packet-range list: non-empty ranges, ordered descending by high, with adjacent
ranges separated by at least one missing packet number (`r₂.high + 1 < r₁.low`). -/
def packetRangesWellFormed : List PacketRange → Prop
  | [] => True
  | [r] => r.low ≤ r.high
  | r₁ :: r₂ :: rs =>
      r₁.low ≤ r₁.high ∧ packetRangesWellFormed (r₂ :: rs) ∧ r₂.high + 1 < r₁.low

/-- A range list contains a packet number when one of its ranges contains it. -/
def rangesContain (rs : List PacketRange) (pn : Nat) : Prop :=
  ∃ r ∈ rs, r.contains pn

/-- Typed refusals for ACK range maintenance and ACK field decoding. -/
inductive AckError where
  | invalidRange
  | invalidDelayExponent
  | ackForUnsentPacket
  deriving Repr, DecidableEq, BEq

/-- Receiver ACK state: canonical acknowledged ranges, the largest received packet number and its
arrival time, and the ACK delay exponent. -/
structure AckRanges where
  ranges : List PacketRange
  largestReceived : Option Nat
  largestReceivedTime : Option Time
  ackDelayExponent : Nat
  deriving Repr, DecidableEq, BEq

/-- Well-formed receiver ACK state: the delay exponent is within 0..20, the ranges are canonical,
and the largest received packet number is the high end of the ranges with a recorded arrival
time. An empty range list has neither a largest packet number nor an arrival time. -/
def AckRanges.WellFormed (s : AckRanges) : Prop :=
  s.ackDelayExponent ≤ 20
    ∧ packetRangesWellFormed s.ranges
    ∧ (match s.largestReceived with
        | none => s.ranges = [] ∧ s.largestReceivedTime = none
        | some pn => rangesContain s.ranges pn ∧
            (∀ r ∈ s.ranges, r.high ≤ pn) ∧ s.largestReceivedTime.isSome)

/-- Membership in a receiver's acknowledged ranges. -/
def AckRanges.contains (s : AckRanges) (pn : Nat) : Prop :=
  rangesContain s.ranges pn

/-- Insert `pn` into a canonical descending range list, merging it with every range it touches or
overlaps. The input is assumed canonical; the result is canonical for canonical input. -/
def AckRanges.insertRange (pn : Nat) : List PacketRange → List PacketRange
  | [] => [{ low := pn, high := pn }]
  | r :: rest =>
      if r.high + 1 < pn then
        { low := pn, high := pn } :: r :: rest
      else if pn + 1 < r.low then
        r :: AckRanges.insertRange pn rest
      else
        let lo := min pn r.low
        let hi := max pn r.high
        match rest with
        | [] => [{ low := lo, high := hi }]
        | r₂ :: rest₂ =>
            if r₂.high + 1 < lo then
              { low := lo, high := hi } :: r₂ :: rest₂
            else
              { low := min lo r₂.low, high := max hi r₂.high } :: rest₂

/-- The default ACK delay exponent (RFC 9000 §18.2). -/
def AckRanges.empty (ackDelayExponent : Nat := 3) : AckRanges :=
  { ranges := []
    largestReceived := none
    largestReceivedTime := none
    ackDelayExponent := ackDelayExponent }

/-- Record the reception of packet number `pn` at explicit time `now`.

The packet number is merged into the canonical ranges, and `largestReceived` and
`largestReceivedTime` are updated only when `pn` is larger than the previously received largest
packet number (or when none has been received). The delay exponent is unchanged. -/
def AckRanges.receive (s : AckRanges) (pn : Nat) (now : Time) : AckRanges :=
  { ranges := AckRanges.insertRange pn s.ranges
    largestReceived :=
      match s.largestReceived with
      | none => some pn
      | some l => some (max l pn)
    largestReceivedTime :=
      match s.largestReceived with
      | none => some now
      | some l => if pn > l then some now else s.largestReceivedTime
    ackDelayExponent := s.ackDelayExponent }

/-- RFC 9000 §19.3 ACK Delay field in units of `2 ^ ackDelayExponent` microseconds.

`now` and `largestReceivedTime` are `Time` nanoseconds. With no recorded arrival time the result
is `0`; otherwise the elapsed `now - largestReceivedTime` nanoseconds are floor-converted to
whole microseconds by division by 1000 and then floor-divided by `2 ^ ackDelayExponent`. -/
def AckRanges.ackDelayRaw (s : AckRanges) (now : Time) : Nat :=
  match s.largestReceivedTime with
  | none => 0
  | some t => ((now - t) / 1000) / 2 ^ s.ackDelayExponent

/-- ACK delay in microseconds reconstructed from the raw field as
`ackDelayRaw * 2 ^ ackDelayExponent` (the floor-quantized encoding as on the wire). -/
def AckRanges.ackDelayMicros (s : AckRanges) (now : Time) : Nat :=
  AckRanges.ackDelayRaw s now * 2 ^ s.ackDelayExponent

/-- Additional `(gap, rangeLength)` ACK range pairs for a canonical descending range list
(RFC 9000 §19.3.1). -/
def AckRanges.additionalRanges : List PacketRange → List (Nat × Nat)
  | [] => []
  | [_] => []
  | prev :: next :: rest =>
      (prev.low - next.high - 2, next.high - next.low) :: AckRanges.additionalRanges (next :: rest)

/-- ACK frame fields as carried on the wire: `largestAcked`, `ackDelayRaw` in units of
`2 ^ ackDelayExponent` microseconds, `firstAckRange` and the additional `(gap, rangeLength)`
pairs. -/
structure AckFrameFields where
  largestAcked : Nat
  ackDelayRaw : Nat
  firstAckRange : Nat
  ranges : List (Nat × Nat)
  deriving Repr, DecidableEq, BEq

/-- The ACK frame fields emitted for a receiver state at explicit time `now`.

The first range is `[largestAcked - firstAckRange, largestAcked]` and each additional pair encodes
the gap and length of the next range. An empty state has no fields. -/
def AckRanges.frameFields (s : AckRanges) (now : Time) : Option AckFrameFields :=
  match s.ranges with
  | [] => none
  | r :: rest =>
      some { largestAcked := r.high
             ackDelayRaw := AckRanges.ackDelayRaw s now
             firstAckRange := r.high - r.low
             ranges := AckRanges.additionalRanges (r :: rest) }

/-- A decoded ACK: canonical packet ranges, the decoded ACK delay in microseconds (the raw field
times `2 ^ ackDelayExponent`), and the largest acknowledged packet number. -/
structure ReceivedAck where
  ranges : List PacketRange
  ackDelay : Nat
  largestAcked : Nat
  deriving Repr, DecidableEq, BEq

/-- Decode the additional `(gap, rangeLength)` pairs after a range whose low end is `prevLow`.
Returns `none` on gap or length underflow. -/
def AckRanges.decodeAdditional (prevLow : Nat) :
    List (Nat × Nat) → Option (List PacketRange)
  | [] => some []
  | (gap, len) :: rest =>
      if gap + 2 > prevLow then
        none
      else
        let nextHigh := prevLow - gap - 2
        if len > nextHigh then
          none
        else
          let nextLow := nextHigh - len
          match AckRanges.decodeAdditional nextLow rest with
          | some tail => some ({ low := nextLow, high := nextHigh } :: tail)
          | none => none

/-- Decode ACK frame fields with the given `ackDelayExponent` into canonical packet ranges.

Refuses `invalidDelayExponent` when the exponent exceeds 20, and `invalidRange` when
`firstAckRange > largestAcked` or when any additional `(gap, length)` pair underflows. Accepted
ranges are descending, non-adjacent, non-empty and within `[0, largestAcked]`; `ackDelay` is the
decoded microsecond delay `ackDelayRaw * 2 ^ ackDelayExponent`. -/
def decodeAck (ackDelayExponent : Nat) (largestAcked ackDelayRaw firstAckRange : Nat)
    (ranges : List (Nat × Nat)) : Except AckError ReceivedAck :=
  if ackDelayExponent > 20 then
    .error .invalidDelayExponent
  else if firstAckRange > largestAcked then
    .error .invalidRange
  else
    let firstLow := largestAcked - firstAckRange
    match AckRanges.decodeAdditional firstLow ranges with
    | some tail =>
        .ok { ranges := { low := firstLow, high := largestAcked } :: tail
              ackDelay := ackDelayRaw * 2 ^ ackDelayExponent
              largestAcked := largestAcked }
    | none => .error .invalidRange

/-! ### Decidability of the public predicates -/

instance (r : PacketRange) (pn : Nat) : Decidable (PacketRange.contains r pn) :=
  inferInstanceAs (Decidable (r.low ≤ pn ∧ pn ≤ r.high))

instance (rs : List PacketRange) (pn : Nat) : Decidable (rangesContain rs pn) := by
  unfold rangesContain PacketRange.contains
  infer_instance

instance packetRangesWellFormed.decidable :
    (rs : List PacketRange) → Decidable (packetRangesWellFormed rs)
  | [] => isTrue trivial
  | [r] => inferInstanceAs (Decidable (r.low ≤ r.high))
  | r₁ :: r₂ :: rs =>
      haveI := packetRangesWellFormed.decidable (r₂ :: rs)
      inferInstanceAs
        (Decidable (r₁.low ≤ r₁.high ∧ packetRangesWellFormed (r₂ :: rs)
          ∧ r₂.high + 1 < r₁.low))

instance (s : AckRanges) (pn : Nat) : Decidable (AckRanges.contains s pn) :=
  inferInstanceAs (Decidable (rangesContain s.ranges pn))

instance (s : AckRanges) : Decidable (AckRanges.WellFormed s) := by
  unfold AckRanges.WellFormed
  cases s.largestReceived with
  | none =>
      simp only
      infer_instance
  | some pn =>
      simp only
      infer_instance

end Quic
