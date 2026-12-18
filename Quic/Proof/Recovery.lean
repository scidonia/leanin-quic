import Quic.Recovery

set_option maxHeartbeats 1000000

/-!
# Recovery theorems

`RttState.update_minRtt_spec` states that RTT minimum tracking uses the raw `now - sentAt`
sample and never increases across updates. `RttState.pto_spec` bounds the PTO below by the
RTT-variance and granularity rule, shows PTO backoff is non-decreasing, and floors the loss
delay at the timer granularity. `CongestionState.window_spec` states the NewReno window bounds
for acknowledgement, loss and persistent congestion. `RecoveryState.onAck_spec` states that ACK
processing preserves well-formedness, partitions the in-flight packets into acknowledged, lost
and remaining sets, keeps exact bytes-in-flight accounting, declares only eligible packets lost,
and collapses the window on persistent congestion.
-/

namespace Quic

/-! ### RTT minimum and PTO -/

theorem RttState.update_minRtt_spec (r : RttState) (sentAt now ackDelay : Time)
    (handshakeConfirmed : Bool) (maxAckDelay : Time) (hs : sentAt ≤ now) :
    (RttState.update r sentAt now ackDelay handshakeConfirmed maxAckDelay).minRtt =
      match r.minRtt with
      | none => some (now - sentAt)
      | some m => some (min m (now - sentAt)) := by
  have _ := hs
  cases h : r.minRtt with
  | none => simp [RttState.update, h]
  | some m => simp [RttState.update, h]

theorem RttState.pto_spec (r : RttState) (maxAckDelay : Time) (ptoCount : Nat) :
    RttState.pto r maxAckDelay ptoCount ≥
        r.smoothedRtt + max (4 * r.rttVar) kGranularity
      ∧ RttState.pto r maxAckDelay ptoCount ≤
          RttState.pto r maxAckDelay (ptoCount + 1)
      ∧ RttState.lossDelay r ≥ kGranularity := by
  refine ⟨?_, ?_, ?_⟩
  · unfold RttState.pto RttState.ptoBase
    have hpow : 1 ≤ 2 ^ ptoCount := Nat.one_le_two_pow
    have hle : r.smoothedRtt + max (4 * r.rttVar) kGranularity
        ≤ r.smoothedRtt + max (4 * r.rttVar) kGranularity + maxAckDelay :=
      Nat.le_add_right _ _
    have hmul : r.smoothedRtt + max (4 * r.rttVar) kGranularity + maxAckDelay
        ≤ (r.smoothedRtt + max (4 * r.rttVar) kGranularity + maxAckDelay) * 2 ^ ptoCount := by
      calc r.smoothedRtt + max (4 * r.rttVar) kGranularity + maxAckDelay
          = (r.smoothedRtt + max (4 * r.rttVar) kGranularity + maxAckDelay) * 1 := by
              rw [Nat.mul_one]
        _ ≤ (r.smoothedRtt + max (4 * r.rttVar) kGranularity + maxAckDelay) * 2 ^ ptoCount :=
              Nat.mul_le_mul_left _ hpow
    exact Nat.le_trans hle hmul
  · unfold RttState.pto
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ ptoCount)
  · unfold RttState.lossDelay
    exact Nat.le_max_right _ _

/-! ### Congestion window transitions -/

private theorem onPacketAcked_cwnd_props (c : CongestionState) (sentAt : Time)
    (ackedBytes : Nat) (hmin : kMinimumWindow c.maxDatagramSize ≤ c.cwnd) :
    kMinimumWindow c.maxDatagramSize ≤
        (CongestionState.onPacketAcked c sentAt ackedBytes).cwnd
      ∧ c.cwnd ≤ (CongestionState.onPacketAcked c sentAt ackedBytes).cwnd
      ∧ (CongestionState.onPacketAcked c sentAt ackedBytes).maxDatagramSize =
          c.maxDatagramSize := by
  unfold CongestionState.onPacketAcked
  split
  · exact ⟨hmin, Nat.le_refl _, rfl⟩
  · dsimp only
    split
    · refine ⟨?_, ?_, rfl⟩
      · change kMinimumWindow c.maxDatagramSize ≤ c.cwnd + ackedBytes
        omega
      · change c.cwnd ≤ c.cwnd + ackedBytes
        omega
    · split
      · refine ⟨?_, ?_, rfl⟩
        · change kMinimumWindow c.maxDatagramSize ≤ c.cwnd + ackedBytes
          omega
        · change c.cwnd ≤ c.cwnd + ackedBytes
          omega
      · refine ⟨?_, ?_, rfl⟩
        · change kMinimumWindow c.maxDatagramSize ≤
              c.cwnd + c.maxDatagramSize * ackedBytes / c.cwnd
          exact Nat.le_trans hmin (Nat.le_add_right _ _)
        · change c.cwnd ≤ c.cwnd + c.maxDatagramSize * ackedBytes / c.cwnd
          exact Nat.le_add_right _ _

private theorem onPacketAcked_maxDatagramSize (c : CongestionState) (sentAt : Time)
    (ackedBytes : Nat) :
    (CongestionState.onPacketAcked c sentAt ackedBytes).maxDatagramSize =
      c.maxDatagramSize := by
  unfold CongestionState.onPacketAcked
  split
  · rfl
  · dsimp only
    split
    · rfl
    · split <;> rfl

private theorem onPacketsLost_cwnd_props (c : CongestionState) (now : Time)
    (lost : List SentPacket) (hmin : kMinimumWindow c.maxDatagramSize ≤ c.cwnd) :
    kMinimumWindow c.maxDatagramSize ≤
        (CongestionState.onPacketsLost c now lost).cwnd
      ∧ (CongestionState.onPacketsLost c now lost).cwnd ≤ c.cwnd
      ∧ (CongestionState.onPacketsLost c now lost).maxDatagramSize =
          c.maxDatagramSize := by
  cases lost with
  | nil => exact ⟨hmin, Nat.le_refl _, rfl⟩
  | cons p ps =>
      unfold CongestionState.onPacketsLost
      dsimp only
      split
      · exact ⟨hmin, Nat.le_refl _, rfl⟩
      · refine ⟨?_, ?_, rfl⟩
        · change kMinimumWindow c.maxDatagramSize ≤
              max (c.cwnd / 2) (CongestionState.minimumWindow c)
          rw [CongestionState.minimumWindow]
          exact Nat.le_max_right _ _
        · change max (c.cwnd / 2) (CongestionState.minimumWindow c) ≤ c.cwnd
          rw [CongestionState.minimumWindow]
          exact Nat.max_le.mpr ⟨Nat.div_le_self c.cwnd 2, hmin⟩

private theorem onPacketsLost_maxDatagramSize (c : CongestionState) (now : Time)
    (lost : List SentPacket) :
    (CongestionState.onPacketsLost c now lost).maxDatagramSize = c.maxDatagramSize := by
  cases lost with
  | nil => rfl
  | cons p ps =>
      unfold CongestionState.onPacketsLost
      dsimp only
      split <;> rfl

private theorem onPersistentCongestion_maxDatagramSize (c : CongestionState) :
    (CongestionState.onPersistentCongestion c).maxDatagramSize = c.maxDatagramSize := rfl

private theorem foldl_onPacketAcked_min (ps : List SentPacket) (c : CongestionState)
    (hmin : kMinimumWindow c.maxDatagramSize ≤ c.cwnd) :
    kMinimumWindow
        (ps.foldl (fun c p => CongestionState.onPacketAcked c p.sentAt p.size) c).maxDatagramSize
      ≤ (ps.foldl (fun c p => CongestionState.onPacketAcked c p.sentAt p.size) c).cwnd := by
  induction ps generalizing c with
  | nil => exact hmin
  | cons p rest ih =>
      simp only [List.foldl]
      have hstep := onPacketAcked_cwnd_props c p.sentAt p.size hmin
      have hmin' :
          kMinimumWindow
              (CongestionState.onPacketAcked c p.sentAt p.size).maxDatagramSize
            ≤ (CongestionState.onPacketAcked c p.sentAt p.size).cwnd := by
        rw [hstep.2.2]
        exact hstep.1
      exact ih _ hmin'

theorem CongestionState.window_spec
    (c : CongestionState) (sentAt now : Time) (ackedBytes : Nat)
    (lost : List SentPacket)
    (hwf : kMinimumWindow c.maxDatagramSize ≤ c.cwnd) :
    kMinimumWindow c.maxDatagramSize ≤
        (CongestionState.onPacketAcked c sentAt ackedBytes).cwnd
      ∧ c.cwnd ≤ (CongestionState.onPacketAcked c sentAt ackedBytes).cwnd
      ∧ kMinimumWindow c.maxDatagramSize ≤
        (CongestionState.onPacketsLost c now lost).cwnd
      ∧ (CongestionState.onPacketsLost c now lost).cwnd ≤ c.cwnd
      ∧ (CongestionState.onPersistentCongestion c).cwnd =
        kMinimumWindow c.maxDatagramSize := by
  have ha := onPacketAcked_cwnd_props c sentAt ackedBytes hwf
  have hl := onPacketsLost_cwnd_props c now lost hwf
  refine ⟨ha.1, ha.2.1, hl.1, hl.2.1, rfl⟩

/-! ### ACK processing -/

private theorem foldl_add_eq (ps : List SentPacket) (a : Nat) :
    ps.foldl (fun acc p => acc + p.size) a = a + RecoveryState.sentBytes ps := by
  induction ps generalizing a with
  | nil => simp [RecoveryState.sentBytes]
  | cons p rest ih =>
      simp only [List.foldl_cons, RecoveryState.sentBytes, Nat.zero_add]
      rw [ih (a + p.size), ih p.size]
      omega

private theorem sentBytes_cons (p : SentPacket) (ps : List SentPacket) :
    RecoveryState.sentBytes (p :: ps) = p.size + RecoveryState.sentBytes ps := by
  simp only [RecoveryState.sentBytes, List.foldl_cons, Nat.zero_add]
  exact foldl_add_eq ps p.size

private theorem sentBytes_append (xs ys : List SentPacket) :
    RecoveryState.sentBytes (xs ++ ys) =
      RecoveryState.sentBytes xs + RecoveryState.sentBytes ys := by
  induction xs with
  | nil => simp [RecoveryState.sentBytes]
  | cons p rest ih =>
      rw [List.cons_append, sentBytes_cons, sentBytes_cons, ih]
      omega

private theorem sentBytes_partition (f : SentPacket → Bool) (ps : List SentPacket) :
    RecoveryState.sentBytes ps =
      RecoveryState.sentBytes (ps.filter f) +
        RecoveryState.sentBytes (ps.filter (fun p => !f p)) := by
  induction ps with
  | nil => simp [RecoveryState.sentBytes]
  | cons p rest ih =>
      rw [sentBytes_cons]
      cases h : f p with
      | true =>
          simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true,
            ite_true, ite_false]
          rw [sentBytes_cons, ih]
          omega
      | false =>
          simp only [List.filter_cons, h, Bool.not_false, Bool.false_eq_true,
            ite_true, ite_false]
          rw [sentBytes_cons, ih]
          omega

private theorem onPacketAcked_bytes (c : CongestionState) (sentAt : Time)
    (ackedBytes : Nat) :
    (CongestionState.onPacketAcked c sentAt ackedBytes).bytesInFlight =
      c.bytesInFlight - ackedBytes := by
  unfold CongestionState.onPacketAcked
  split
  · rfl
  · dsimp only
    split
    · rfl
    · split <;> rfl

private theorem foldl_onPacketAcked_bytes (ps : List SentPacket) (c : CongestionState) :
    (ps.foldl (fun c p => CongestionState.onPacketAcked c p.sentAt p.size) c).bytesInFlight =
      c.bytesInFlight - RecoveryState.sentBytes ps := by
  induction ps generalizing c with
  | nil => simp [RecoveryState.sentBytes]
  | cons p rest ih =>
      simp only [List.foldl]
      rw [ih (CongestionState.onPacketAcked c p.sentAt p.size), onPacketAcked_bytes]
      rw [sentBytes_cons, ← Nat.sub_sub]

private theorem onPacketsLost_bytes (c : CongestionState) (now : Time)
    (lost : List SentPacket) :
    (CongestionState.onPacketsLost c now lost).bytesInFlight =
      c.bytesInFlight - RecoveryState.sentBytes lost := by
  cases lost with
  | nil => simp [CongestionState.onPacketsLost, RecoveryState.sentBytes]
  | cons p ps =>
      unfold CongestionState.onPacketsLost
      dsimp only
      split <;> rfl

private theorem onPersistentCongestion_bytes (c : CongestionState) :
    (CongestionState.onPersistentCongestion c).bytesInFlight = c.bytesInFlight := rfl

private theorem isLostNow_spec (rtt : RttState) (largestAcked : Option Nat)
    (now : Time) (p : SentPacket)
    (h : RecoveryState.isLostNow rtt largestAcked now p = true) :
    ∃ largest, largestAcked = some largest ∧
      (p.packetNumber + kPacketThreshold ≤ largest ∨
        p.sentAt + RttState.lossDelay rtt ≤ now) := by
  cases largestAcked with
  | none => simp [RecoveryState.isLostNow] at h
  | some largest =>
      simp only [RecoveryState.isLostNow, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at h
      exact ⟨largest, rfl, h.2⟩

private theorem filter_contains_subset (sent : List SentPacket) (ack : ReceivedAck) :
    ∀ p ∈ RecoveryState.newlyAcked sent ack, p ∈ sent := by
  intro p hp
  rw [RecoveryState.newlyAcked, List.mem_filter] at hp
  exact hp.1

private theorem filter_contains_spec (sent : List SentPacket) (ack : ReceivedAck) :
    ∀ p ∈ RecoveryState.newlyAcked sent ack,
      rangesContain ack.ranges p.packetNumber := by
  intro p hp
  rw [RecoveryState.newlyAcked, List.mem_filter] at hp
  have hdec : decide (rangesContain ack.ranges p.packetNumber) = true := hp.2
  exact of_decide_eq_true hdec

private theorem sentAfterAck_subset (sent : List SentPacket) (ack : ReceivedAck) :
    ∀ p ∈ RecoveryState.sentAfterAck sent ack, p ∈ sent := by
  intro p hp
  rw [RecoveryState.sentAfterAck, List.mem_filter] at hp
  exact hp.1

private theorem sentAfterAck_spec (sent : List SentPacket) (ack : ReceivedAck) :
    ∀ p ∈ RecoveryState.sentAfterAck sent ack,
      ¬ rangesContain ack.ranges p.packetNumber := by
  intro p hp hcont
  rw [RecoveryState.sentAfterAck, List.mem_filter] at hp
  have hdec : decide (rangesContain ack.ranges p.packetNumber) = true :=
    decide_eq_true_eq.mpr hcont
  rw [hdec] at hp
  simp at hp

private theorem lostNow_subset (rtt : RttState) (largestAcked : Option Nat) (now : Time)
    (sent : List SentPacket) :
    ∀ p ∈ RecoveryState.lostNow rtt largestAcked now sent, p ∈ sent := by
  intro p hp
  rw [RecoveryState.lostNow, List.mem_filter] at hp
  exact hp.1

private theorem lostNow_spec (rtt : RttState) (largestAcked : Option Nat) (now : Time)
    (sent : List SentPacket) :
    ∀ p ∈ RecoveryState.lostNow rtt largestAcked now sent,
      RecoveryState.isLostNow rtt largestAcked now p = true := by
  intro p hp
  rw [RecoveryState.lostNow, List.mem_filter] at hp
  exact hp.2

private theorem remainingNow_subset (rtt : RttState) (largestAcked : Option Nat) (now : Time)
    (sent : List SentPacket) :
    ∀ p ∈ RecoveryState.remainingNow rtt largestAcked now sent, p ∈ sent := by
  intro p hp
  rw [RecoveryState.remainingNow, List.mem_filter] at hp
  exact hp.1

private theorem remainingNow_spec (rtt : RttState) (largestAcked : Option Nat) (now : Time)
    (sent : List SentPacket) :
    ∀ p ∈ RecoveryState.remainingNow rtt largestAcked now sent,
      RecoveryState.isLostNow rtt largestAcked now p = false := by
  intro p hp
  rw [RecoveryState.remainingNow, List.mem_filter] at hp
  have h := hp.2
  simpa using h

private theorem mem_sentAfterAck_of_not_newlyAcked (sent : List SentPacket) (ack : ReceivedAck)
    (p : SentPacket) (hp : p ∈ sent) (hnot : p ∉ RecoveryState.newlyAcked sent ack) :
    p ∈ RecoveryState.sentAfterAck sent ack := by
  rw [RecoveryState.newlyAcked, List.mem_filter] at hnot
  rw [RecoveryState.sentAfterAck, List.mem_filter]
  refine ⟨hp, ?_⟩
  cases h : decide (rangesContain ack.ranges p.packetNumber) with
  | true => exact absurd ⟨hp, h⟩ hnot
  | false => rfl

private theorem mem_remainingNow_of_not_lost (rtt : RttState) (largestAcked : Option Nat)
    (now : Time) (sent : List SentPacket) (p : SentPacket)
    (hp : p ∈ sent)
    (hnot : p ∉ RecoveryState.lostNow rtt largestAcked now sent) :
    p ∈ RecoveryState.remainingNow rtt largestAcked now sent := by
  rw [RecoveryState.lostNow, List.mem_filter] at hnot
  rw [RecoveryState.remainingNow, List.mem_filter]
  refine ⟨hp, ?_⟩
  cases h : RecoveryState.isLostNow rtt largestAcked now p with
  | true => exact absurd ⟨hp, h⟩ hnot
  | false => rfl

private theorem not_mem_newlyAcked_of_sentAfterAck (sent : List SentPacket) (ack : ReceivedAck)
    (p : SentPacket) (hp : p ∈ RecoveryState.sentAfterAck sent ack) :
    p ∉ RecoveryState.newlyAcked sent ack := by
  intro hpna
  have hc := filter_contains_spec sent ack p hpna
  have hnc := sentAfterAck_spec sent ack p hp
  exact hnc hc

private theorem not_mem_lostNow_of_remainingNow (rtt : RttState) (largestAcked : Option Nat)
    (now : Time) (sent : List SentPacket) (p : SentPacket)
    (hp : p ∈ RecoveryState.remainingNow rtt largestAcked now sent) :
    p ∉ RecoveryState.lostNow rtt largestAcked now sent := by
  intro hpl
  have htrue := lostNow_spec rtt largestAcked now sent p hpl
  have hfalse := remainingNow_spec rtt largestAcked now sent p hp
  rw [htrue] at hfalse
  exact absurd hfalse (by decide)

private theorem foldl_onPacketAcked_maxDatagramSize (ps : List SentPacket)
    (c : CongestionState) :
    (ps.foldl (fun c p => CongestionState.onPacketAcked c p.sentAt p.size) c).maxDatagramSize
      = c.maxDatagramSize := by
  induction ps generalizing c with
  | nil => rfl
  | cons p rest ih =>
      simp only [List.foldl]
      rw [ih (CongestionState.onPacketAcked c p.sentAt p.size),
        onPacketAcked_maxDatagramSize]

theorem RecoveryState.onAck_spec
    (s : RecoveryState) (now : Time) (ack : ReceivedAck)
    (handshakeConfirmed : Bool) (r : AckOutcome)
    (hwf : RecoveryState.WellFormed s)
    (h : RecoveryState.onAck s now ack handshakeConfirmed = .ok r) :
    RecoveryState.WellFormed r.state
      ∧ (∀ p ∈ r.acked, p ∈ s.sent)
      ∧ (∀ p ∈ r.lost, p ∈ s.sent)
      ∧ (∀ p ∈ r.acked, ∀ q ∈ r.lost, p.packetNumber ≠ q.packetNumber)
      ∧ (∀ p ∈ r.acked, rangesContain ack.ranges p.packetNumber)
      ∧ (∀ p ∈ r.state.sent, p ∈ s.sent ∧ p ∉ r.acked ∧ p ∉ r.lost)
      ∧ (∀ p ∈ s.sent, p ∉ r.acked → p ∉ r.lost → p ∈ r.state.sent)
      ∧ r.state.congestion.bytesInFlight
          + RecoveryState.sentBytes (r.acked ++ r.lost)
          = s.congestion.bytesInFlight
      ∧ (∀ p ∈ r.lost, ∃ largest,
          r.state.largestAcked = some largest ∧
            (p.packetNumber + kPacketThreshold ≤ largest ∨
             p.sentAt + r.state.rtt.lossDelay ≤ now))
      ∧ (r.persistentCongestion = true →
          r.state.congestion.cwnd =
            kMinimumWindow r.state.congestion.maxDatagramSize) := by
  rcases hwf with ⟨hbytes, hmin, hnodup, hexp, hsentle, hla⟩
  unfold RecoveryState.onAck at h
  cases hls : s.largestSent with
  | none =>
      simp only [hls] at h
      simp at h
  | some largestSent =>
      simp only [hls] at h
      by_cases hgt : ack.largestAcked > largestSent
      · rw [ite_eq_left hgt] at h
        simp at h
      · rw [ite_eq_right hgt] at h
        cases h
        dsimp only
        generalize hNA : RecoveryState.newlyAcked s.sent ack = NA
        generalize hSA : RecoveryState.sentAfterAck s.sent ack = SA
        generalize hRTT :
            RecoveryState.ackRtt s NA ack.largestAcked now ack.ackDelay handshakeConfirmed = RTT
        generalize hLA : (some (match s.largestAcked with
            | none => ack.largestAcked
            | some a => max a ack.largestAcked)) = LA
        generalize hC1 : (NA.foldl
            (fun c p => CongestionState.onPacketAcked c p.sentAt p.size)
            s.congestion) = C1
        generalize hL : RecoveryState.lostNow RTT LA now SA = L
        generalize hR : RecoveryState.remainingNow RTT LA now SA = R
        generalize hC2 : CongestionState.onPacketsLost C1 now L = C2
        generalize hPC :
            RecoveryState.persistentCongestion RTT s.maxAckDelay
              (match (match NA.find? (fun p => p.packetNumber == ack.largestAcked) with
                  | some _ => NA.any (fun p => p.ackEliciting)
                  | none => false) with
               | true =>
                   (if s.firstRttSample = none then some now else s.firstRttSample)
               | false => s.firstRttSample)
              (RecoveryState.updateAckedAfter SA (NA.map (fun p => p.sentAt))
                s.ackedAfter)
              L = PC
        generalize hC3 : (if PC then CongestionState.onPersistentCongestion C2 else C2) = C3
        generalize hLT : RecoveryState.nextLossTime RTT LA R = LT
        generalize hPTO :
            (if s.peerCompletedAddressValidation && !NA.isEmpty then 0 else s.ptoCount) = PTO
        -- partition and byte-accounting facts
        have hpart1 : RecoveryState.sentBytes s.sent =
            RecoveryState.sentBytes NA + RecoveryState.sentBytes SA := by
          rw [← hNA, ← hSA]
          exact sentBytes_partition
            (fun p => decide (rangesContain ack.ranges p.packetNumber)) s.sent
        have hpart2 : RecoveryState.sentBytes SA =
            RecoveryState.sentBytes L + RecoveryState.sentBytes R := by
          rw [← hL, ← hR, ← hSA]
          exact sentBytes_partition
            (fun p => RecoveryState.isLostNow RTT LA now p)
            (RecoveryState.sentAfterAck s.sent ack)
        have hsum : s.congestion.bytesInFlight =
            RecoveryState.sentBytes NA
              + (RecoveryState.sentBytes L + RecoveryState.sentBytes R) := by
          calc s.congestion.bytesInFlight = RecoveryState.sentBytes s.sent := hbytes
            _ = RecoveryState.sentBytes NA + RecoveryState.sentBytes SA := hpart1
            _ = RecoveryState.sentBytes NA
                  + (RecoveryState.sentBytes L + RecoveryState.sentBytes R) := by
                    rw [hpart2]
        have hC1bytes : C1.bytesInFlight =
            s.congestion.bytesInFlight - RecoveryState.sentBytes NA := by
          rw [← hC1]
          exact foldl_onPacketAcked_bytes NA s.congestion
        have hC2bytes : C2.bytesInFlight =
            C1.bytesInFlight - RecoveryState.sentBytes L := by
          rw [← hC2]
          exact onPacketsLost_bytes C1 now L
        have hC3bytes : C3.bytesInFlight = C2.bytesInFlight := by
          rw [← hC3]
          cases PC with
          | true => exact onPersistentCongestion_bytes C2
          | false => rfl
        have hC1max : C1.maxDatagramSize = s.congestion.maxDatagramSize := by
          rw [← hC1]
          exact foldl_onPacketAcked_maxDatagramSize NA s.congestion
        have hC2max : C2.maxDatagramSize = C1.maxDatagramSize := by
          rw [← hC2]
          exact onPacketsLost_maxDatagramSize C1 now L
        have hC3max : C3.maxDatagramSize = C2.maxDatagramSize := by
          rw [← hC3]
          cases PC with
          | true => exact onPersistentCongestion_maxDatagramSize C2
          | false => rfl
        have hminC1 : kMinimumWindow C1.maxDatagramSize ≤ C1.cwnd := by
          rw [← hC1]
          exact foldl_onPacketAcked_min NA s.congestion hmin
        have hminC2 : kMinimumWindow C2.maxDatagramSize ≤ C2.cwnd := by
          have hstep := (onPacketsLost_cwnd_props C1 now L hminC1).1
          rw [hC2] at hstep
          rw [hC2max]
          exact hstep
        have hminC3 : kMinimumWindow C3.maxDatagramSize ≤ C3.cwnd := by
          rw [← hC3]
          cases PC with
          | true => exact Nat.le_refl _
          | false => exact hminC2
        have hSA_sub : SA.Sublist s.sent := by
          rw [← hSA]
          exact List.filter_sublist
        have hR_sub : R.Sublist SA := by
          rw [← hR]
          exact List.filter_sublist
        have hRsub : R.Sublist s.sent := hR_sub.trans hSA_sub
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- WellFormed r.state
          unfold RecoveryState.WellFormed
          dsimp only
          refine ⟨?_, hminC3, ?_, hexp, ?_, ?_⟩
          · -- bytes
            rw [hC3bytes, hC2bytes, hC1bytes]
            omega
          · -- nodup
            exact List.Nodup.sublist (hRsub.map SentPacket.packetNumber) hnodup
          · -- sent bound
            intro p hp
            rw [← hR] at hp
            have hpSA := remainingNow_subset RTT LA now SA p hp
            rw [← hSA] at hpSA
            have hpSent := sentAfterAck_subset s.sent ack p hpSA
            simpa [hls] using hsentle p hpSent
          · -- largestAcked ≤ largestSent
            rw [← hLA]
            cases ha : s.largestAcked with
            | none =>
                have hack : ack.largestAcked ≤ largestSent := by omega
                simpa [ha] using hack
            | some a =>
                have ha_le : a ≤ largestSent := by
                  simpa [hls, ha] using hla
                have hack : ack.largestAcked ≤ largestSent := by omega
                have hmax : max a ack.largestAcked ≤ largestSent := by omega
                simpa [ha] using hmax
        · -- acked subset of sent
          intro p hp
          rw [← hNA] at hp
          exact filter_contains_subset s.sent ack p hp
        · -- lost subset of sent
          intro p hp
          rw [← hL] at hp
          have hpSA := lostNow_subset RTT LA now SA p hp
          rw [← hSA] at hpSA
          exact sentAfterAck_subset s.sent ack p hpSA
        · -- disjoint packet numbers
          intro p hp q hq heq
          rw [← hNA] at hp
          rw [← hL] at hq
          have hpc : rangesContain ack.ranges p.packetNumber :=
            filter_contains_spec s.sent ack p hp
          have hqSA := lostNow_subset RTT LA now SA q hq
          rw [← hSA] at hqSA
          have hqnc := sentAfterAck_spec s.sent ack q hqSA
          apply hqnc
          rw [heq] at hpc
          exact hpc
        · -- acked contained in ACK ranges
          intro p hp
          rw [← hNA] at hp
          exact filter_contains_spec s.sent ack p hp
        · -- state.sent subset of prior sent and disjoint from acked/lost
          intro p hp
          rw [← hR] at hp
          have hpSA := remainingNow_subset RTT LA now SA p hp
          rw [← hSA] at hpSA
          have hpSent := sentAfterAck_subset s.sent ack p hpSA
          have hpNotNA : p ∉ NA := by
            rw [← hNA]
            exact not_mem_newlyAcked_of_sentAfterAck s.sent ack p hpSA
          have hpNotL : p ∉ L := by
            rw [← hL]
            exact not_mem_lostNow_of_remainingNow RTT LA now SA p hp
          exact ⟨hpSent, hpNotNA, hpNotL⟩
        · -- prior sent not acked/lost remains
          intro p hp hnotA hnotL
          rw [← hNA] at hnotA
          have hpSA := mem_sentAfterAck_of_not_newlyAcked s.sent ack p hp hnotA
          rw [hSA] at hpSA
          rw [← hL] at hnotL
          rw [← hR]
          exact mem_remainingNow_of_not_lost RTT LA now SA p hpSA hnotL
        · -- bytes-in-flight accounting
          rw [hC3bytes, hC2bytes, hC1bytes, sentBytes_append]
          omega
        · -- lost threshold eligibility
          intro p hp
          rw [← hL] at hp
          have his := lostNow_spec RTT LA now SA p hp
          exact isLostNow_spec RTT LA now p his
        · -- persistent congestion collapse
          intro hpcTrue
          have hC3eq : C3 = CongestionState.onPersistentCongestion C2 := by
            rw [← hC3]
            simp [hpcTrue]
          rw [hC3eq]
          rfl

example : RecoveryState.WellFormed (RecoveryState.initial 1200 25_000_000 3) := by
  simp [RecoveryState.WellFormed, RecoveryState.initial, CongestionState.initial,
    RttState.initial, RecoveryState.sentBytes, kMinimumWindow, kInitialWindow]

example :
    (match RecoveryState.onAck
        (RecoveryState.onPacketSent
          (RecoveryState.initial 1200 25_000_000 3) 5 100 1200 true)
        1000 { ranges := [{ low := 5, high := 5 }], ackDelay := 0,
                largestAcked := 5 } false with
     | .ok r => r.acked.map SentPacket.packetNumber = [5]
         ∧ r.state.congestion.bytesInFlight = 0
         ∧ r.lost = []
     | .error _ => False) := by
  simp [RecoveryState.onAck, RecoveryState.onPacketSent, RecoveryState.initial,
    CongestionState.initial, RttState.initial, RecoveryState.newlyAcked,
    RecoveryState.sentAfterAck, RecoveryState.lostNow, RecoveryState.remainingNow,
    RecoveryState.nextLossTime,
    RecoveryState.persistentCongestion, RecoveryState.isLostNow,
    RecoveryState.updateAckedAfter, RecoveryState.ackedAfterLookup,
    RttState.lossDelay, CongestionState.onPacketAcked,
    CongestionState.onPacketsLost,
    CongestionState.inCongestionRecovery, CongestionState.onSent,
    persistentCongestionDuration, RttState.ptoBase,
    kInitialWindow, kGranularity, rangesContain, PacketRange.contains]

example : kMinimumWindow 1200 ≤ (CongestionState.initial 1200).cwnd
    ∧ (CongestionState.onPacketsLost (CongestionState.initial 1200) 100
        [{ packetNumber := 1, sentAt := 0, size := 1200, ackEliciting := true }]).cwnd =
      6000 := by
  decide

example : RttState.pto RttState.initial 25_000_000 1 = 2_048_000_000
    ∧ RttState.lossDelay RttState.initial = 374_625_000 := by
  decide

example :
    (RttState.update RttState.initial 1000 5000 25000 false 25_000_000).minRtt =
      some 4000
    ∧ (RttState.update
        (RttState.update RttState.initial 1000 5000 25000 false 25_000_000)
        2000 9000 25000 false 25_000_000).minRtt = some 4000 := by
  decide

#print axioms RecoveryState.onAck_spec
#print axioms CongestionState.window_spec
#print axioms RttState.pto_spec
#print axioms RttState.update_minRtt_spec

end Quic
