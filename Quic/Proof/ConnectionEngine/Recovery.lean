import Quic.Connection.Engine.Recovery
import Quic.Connection.Engine.Types
import Quic.Proof.Recovery
import Quic.Proof.Ack
import Quic.Recovery
import Quic.Ack

/-!
# Connection-engine recovery invariants

`PacketSpace.onAck_preserves_wellFormed` states that engine ACK processing preserves packet-space
well-formedness, never increases bytes in flight, and keeps bytes in flight equal to the
remaining in-flight byte sum.
-/

open Quic

namespace Quic
namespace Connection
namespace Engine

theorem PacketSpace.onAck_preserves_wellFormed
    (s s' : PacketSpace) (now : Time) (ack : ReceivedAck)
    (handshakeConfirmed : Bool) (outcome : AckOutcome)
    (hwf : PacketSpace.WellFormed s)
    (h : PacketSpace.onAck s now ack handshakeConfirmed = .ok (s', outcome)) :
    PacketSpace.WellFormed s'
      ∧ outcome.state.congestion.bytesInFlight ≤ s.recovery.congestion.bytesInFlight
      ∧ outcome.state.congestion.bytesInFlight =
          RecoveryState.sentBytes outcome.state.sent := by
  rcases hwf with ⟨hrecWF, hackWF, hcrypto, hsentBound, hframesBound, hnodup⟩
  unfold PacketSpace.onAck at h
  cases hrec : RecoveryState.onAck s.recovery now ack handshakeConfirmed with
  | error err =>
      simp [hrec] at h
  | ok out =>
      simp only [hrec] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hs', hout⟩
      subst hs'
      subst hout
      have hspec := RecoveryState.onAck_spec s.recovery now ack handshakeConfirmed out
        hrecWF hrec
      rcases hspec with
        ⟨houtWF, _, _, _, _, hstateSent, _, hbytesSum, _, _⟩
      have hspecWF : out.state.WellFormed := houtWF
      rcases houtWF with ⟨hbi, _, _, _, _, _⟩
      refine ⟨?_, ?_, hbi⟩
      · refine ⟨hspecWF, hackWF, hcrypto, ?_, ?_, ?_⟩
        · intro p hp
          exact hsentBound p (hstateSent p hp).1
        · intro r hr
          dsimp only at hr
          have hmem : r ∈ s.sentFrames := (List.mem_filter.mp hr).1
          exact hframesBound r hmem
        · dsimp only
          exact (List.Sublist.map (fun (r : SentPacketFrames) => r.packetNumber) List.filter_sublist).nodup hnodup
      · omega

private def witnessBaseSpace : PacketSpace :=
  { space := .application
    nextPacketNumber := 0
    ack := AckRanges.empty 3
    recovery := RecoveryState.initial 1200 25_000_000 3
    cryptoRecv := RecvData.initial cryptoStreamReceiveLimit
    cryptoSendOffset := 0
    sentFrames := []
    retransmitFrames := []
    discarded := false }

private def witnessSpace0 : PacketSpace :=
  { witnessBaseSpace with
      nextPacketNumber := 1
      recovery := RecoveryState.onPacketSent witnessBaseSpace.recovery 0 1000 1200 true
      sentFrames := [{ packetNumber := 0, frames := [Frame.ping] }] }

private def witnessAck : ReceivedAck :=
  { ranges := [{ low := 0, high := 0 }], ackDelay := 0, largestAcked := 0 }

private def witnessSummary : Option (Bool × Bool × Nat × Nat × Nat) :=
  match PacketSpace.onAck witnessSpace0 1000 witnessAck false with
  | .ok (s', outcome) =>
      some (decide (PacketSpace.WellFormed s'),
            decide (outcome.state.congestion.bytesInFlight ≤
              witnessSpace0.recovery.congestion.bytesInFlight),
            outcome.state.congestion.bytesInFlight,
            RecoveryState.sentBytes outcome.state.sent,
            outcome.acked.length)
  | .error _ => none

example : PacketSpace.WellFormed witnessSpace0 := by
  simp [PacketSpace.WellFormed, witnessSpace0, witnessBaseSpace,
    RecoveryState.WellFormed, RecoveryState.onPacketSent, RecoveryState.initial,
    CongestionState.onSent, CongestionState.initial, RttState.initial,
    RecoveryState.sentBytes, AckRanges.WellFormed, AckRanges.empty,
    packetRangesWellFormed, RecvData.Invariant, RecvData.initial,
    kMinimumWindow, kInitialWindow]

example : witnessSummary = some (true, true, 0, 0, 1) := by
  simp [witnessSummary, witnessSpace0, witnessBaseSpace, witnessAck,
    PacketSpace.onAck, PacketSpace.WellFormed, RecoveryState.onAck,
    RecoveryState.WellFormed, RecoveryState.onPacketSent, RecoveryState.initial,
    RecoveryState.sentBytes, RecoveryState.newlyAcked, RecoveryState.sentAfterAck,
    RecoveryState.lostNow, RecoveryState.remainingNow, RecoveryState.nextLossTime,
    RecoveryState.persistentCongestion, RecoveryState.isLostNow,
    RecoveryState.updateAckedAfter, RecoveryState.ackedAfterLookup,
    RecoveryState.ackRtt, RttState.lossDelay, RttState.ptoBase, RttState.update,
    RttState.initial, CongestionState.onPacketAcked, CongestionState.onPacketsLost,
    CongestionState.inCongestionRecovery, CongestionState.onSent,
    CongestionState.initial, persistentCongestionDuration,
    kInitialWindow, kGranularity, kMinimumWindow,
    AckRanges.WellFormed, AckRanges.empty, packetRangesWellFormed,
    remainingSentFrames, RecvData.Invariant, RecvData.initial,
    rangesContain, PacketRange.contains]

example : PacketSpace.onAck witnessBaseSpace 1000 witnessAck false =
    .error .ackForUnsentPacket := by
  simp [PacketSpace.onAck, witnessBaseSpace, RecoveryState.onAck,
    RecoveryState.initial]

#print axioms PacketSpace.onAck_preserves_wellFormed

end Engine
end Connection
end Quic
