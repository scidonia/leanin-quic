import Quic.Connection.Engine.Types

/-!
# Packet-space ACK, loss, and timer integration

This module wraps the per-space recovery core in the engine's packet-number space:
`PacketSpace.onAck` runs `RecoveryState.onAck` over the space's recovery state, removes
acknowledged and lost packets from `sentFrames`, and requeues the retransmittable frames of lost
packets in `retransmitFrames`. `PacketSpace.onTimeout` applies `RecoveryState.onTimeout` and
requeues lost frames the same way.

`frameIsAckEliciting` classifies frames for ACK and congestion accounting (`PADDING`, `ACK`,
`ACK_ECN`, and `CONNECTION_CLOSE` frames are not ack-eliciting); `frameIsRetransmittable`
classifies frames requeued after loss (`PADDING`, `ACK`, and `ACK_ECN` frames are not
retransmitted). `ackFrameOfFields` converts `AckRanges.frameFields` fields into an ACK frame,
refusing values outside the varint range.
-/

namespace Quic
namespace Connection
namespace Engine

/-- Whether a frame is ack-eliciting (RFC 9000 §13.2): every frame except PADDING, ACK,
ACK_ECN, and the CONNECTION_CLOSE frames. -/
def frameIsAckEliciting : Frame → Bool
  | .padding => false
  | .ack _ _ _ _ => false
  | .ackEcn _ _ _ _ _ _ _ => false
  | .connectionClose _ _ _ => false
  | .connectionCloseApp _ _ => false
  | _ => true

/-- Whether a frame is requeued for retransmission after loss: every frame except PADDING, ACK,
and ACK_ECN. -/
def frameIsRetransmittable : Frame → Bool
  | .padding => false
  | .ack _ _ _ _ => false
  | .ackEcn _ _ _ _ _ _ _ => false
  | _ => true

/-- Convert a natural number to a QUIC varint, returning `none` when it is at or above
`2 ^ 62`. -/
private def varintOfNat? (n : Nat) : Option Varint :=
  match Varint.ofNat? n with
  | .ok v => some v
  | .error _ => none

/-- Convert ACK range `(gap, rangeLength)` pairs to varints, returning `none` if any value is
outside the varint range. -/
private def ackRangePairs? : List (Nat × Nat) → Option (List (Varint × Varint))
  | [] => some []
  | (gap, len) :: rest =>
      match varintOfNat? gap, varintOfNat? len, ackRangePairs? rest with
      | some g, some l, some rs => some ((g, l) :: rs)
      | _, _, _ => none

/-- Build an ACK frame from `AckRanges.frameFields` fields, returning `none` when any field is
outside the varint range. -/
def ackFrameOfFields (f : AckFrameFields) : Option Frame :=
  match varintOfNat? f.largestAcked, varintOfNat? f.ackDelayRaw,
      varintOfNat? f.firstAckRange, ackRangePairs? f.ranges with
  | some largest, some delay, some first, some ranges =>
      some (.ack largest delay first ranges)
  | _, _, _, _ => none

/-- Retransmittable frames carried by sent-frame records whose packet numbers are in `pns`. -/
def requeuedFrames (sentFrames : List SentPacketFrames) (pns : List Nat) : List Frame :=
  (sentFrames.filter (fun sf => decide (sf.packetNumber ∈ pns))).flatMap
    (fun sf => sf.frames.filter frameIsRetransmittable)

/-- Sent-frame records with packet numbers not in either `ackedPns` or `lostPns`. -/
def remainingSentFrames (sentFrames : List SentPacketFrames)
    (ackedPns lostPns : List Nat) : List SentPacketFrames :=
  sentFrames.filter (fun sf =>
    !(decide (sf.packetNumber ∈ ackedPns) || decide (sf.packetNumber ∈ lostPns)))

namespace PacketSpace

/-- Process a received ACK for this packet-number space through `RecoveryState.onAck`.
Acknowledged and lost packets are removed from `sentFrames`; retransmittable frames of lost
packets are appended to `retransmitFrames` for a later send. Recovery and ACK parameters are
unchanged except for the recovery outcome state. -/
def onAck (s : PacketSpace) (now : Time) (ack : ReceivedAck)
    (handshakeConfirmed : Bool) : Except AckError (PacketSpace × AckOutcome) :=
  match RecoveryState.onAck s.recovery now ack handshakeConfirmed with
  | .error e => .error e
  | .ok outcome =>
      let ackedPns := outcome.acked.map SentPacket.packetNumber
      let lostPns := outcome.lost.map SentPacket.packetNumber
      let s' :=
        { s with
            recovery := outcome.state
            sentFrames := remainingSentFrames s.sentFrames ackedPns lostPns
            retransmitFrames :=
              s.retransmitFrames ++ requeuedFrames s.sentFrames lostPns }
      .ok (s', outcome)

/-- Process a timer expiry for this packet-number space through `RecoveryState.onTimeout`.
Lost packets are removed from `sentFrames` and their retransmittable frames are appended to
`retransmitFrames`. -/
def onTimeout (s : PacketSpace) (now : Time) : PacketSpace × TimeoutOutcome :=
  let outcome := RecoveryState.onTimeout s.recovery now
  let lostPns := outcome.lost.map SentPacket.packetNumber
  let s' :=
    { s with
        recovery := outcome.state
        sentFrames := remainingSentFrames s.sentFrames [] lostPns
        retransmitFrames := s.retransmitFrames ++ requeuedFrames s.sentFrames lostPns }
  (s', outcome)

end PacketSpace

end Engine
end Connection
end Quic
