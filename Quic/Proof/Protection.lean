import Quic.Protection
import Quic.Proof.Keys

set_option maxHeartbeats 1000000

/-!
# Packet protection, header protection, key phase, and usage-limit theorems

`removeHeaderMask_applyHeaderMask` and `applyHeaderMask_removeHeaderMask` state that header
protection is reversible for any 5-byte mask over long and short headers (RFC 9001 §5.4).
`startKeyUpdate_spec` states that a key update toggles the key phase, resets the encrypted-packet
counter, and preserves the header-protection key and algorithm (RFC 9001 §6.1, §6.4).
`sealWithSendState_at_limit` and `sealWithSendState_success` state the confidentiality-limit
refusal and per-packet usage accounting, and `recordIntegrityFailure_at_limit` states the
integrity-limit refusal (RFC 9001 §6.6).
-/

namespace Quic

private def witnessPrimitives : CryptoPrimitives where
  hkdfExtract := fun _ _ => .ok (List.replicate 32 0)
  hkdfExpandLabel := fun _ _ n => .ok (List.replicate n 0)
  aeadSeal := fun _ _ _ _ _ => .ok []
  aeadOpen := fun _ _ _ _ _ => .ok []
  headerMask := fun _ _ _ => .ok (List.replicate 5 0)
  randomBytes := fun _ => pure (.ok [])

private theorem pow8_eq : (2 : Nat) ^ 8 = 256 := by decide

private theorem toNat_ofNat_u8 (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  rw [UInt8.toNat_ofNat', pow8_eq]

private theorem mod16_lt (x : Nat) : x % 16 < 16 := Nat.mod_lt x (by decide)

private theorem mod32_lt (x : Nat) : x % 32 < 32 := Nat.mod_lt x (by decide)

private theorem xor_mod16_lt (a b : Nat) : (a % 16) ^^^ (b % 16) < 16 := by
  have h4 : (2 : Nat) ^ 4 = 16 := by decide
  have ha : a % 16 < 2 ^ 4 := by rw [h4]; exact mod16_lt a
  have hb : b % 16 < 2 ^ 4 := by rw [h4]; exact mod16_lt b
  have h := Nat.xor_lt_two_pow (x := a % 16) (y := b % 16) (n := 4) ha hb
  rwa [h4] at h

private theorem xor_mod32_lt (a b : Nat) : (a % 32) ^^^ (b % 32) < 32 := by
  have h5 : (2 : Nat) ^ 5 = 32 := by decide
  have ha : a % 32 < 2 ^ 5 := by rw [h5]; exact mod32_lt a
  have hb : b % 32 < 2 ^ 5 := by rw [h5]; exact mod32_lt b
  have h := Nat.xor_lt_two_pow (x := a % 32) (y := b % 32) (n := 5) ha hb
  rwa [h5] at h

private theorem maskFirstByte_involutive (b m : UInt8) :
    headerMaskFirstByte (headerMaskFirstByte b m) m = b := by
  apply UInt8.toNat_inj.mp
  have hb := b.toNat_lt
  have hb256 : b.toNat < 256 := by
    rw [pow8_eq] at hb
    exact hb
  have hm := m.toNat_lt
  have hm256 : m.toNat < 256 := by
    rw [pow8_eq] at hm
    exact hm
  have hxor16 : (b.toNat % 16) ^^^ (m.toNat % 16) < 16 :=
    xor_mod16_lt b.toNat m.toNat
  have hxor32 : (b.toNat % 32) ^^^ (m.toNat % 32) < 32 :=
    xor_mod32_lt b.toNat m.toNat
  by_cases hlong : b.toNat ≥ 128
  · simp only [headerMaskFirstByte, hlong, ↓reduceIte]
    have hlow16 : (b.toNat % 16) ^^^ (m.toNat % 16) < 16 := hxor16
    have hX : b.toNat / 16 * 16 + ((b.toNat % 16) ^^^ (m.toNat % 16)) < 256 := by
      have hdiv : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by
        have := Nat.div_add_mod b.toNat 16
        omega
      omega
    have hXnat : (UInt8.ofNat (b.toNat / 16 * 16 +
        ((b.toNat % 16) ^^^ (m.toNat % 16)))).toNat =
        b.toNat / 16 * 16 + ((b.toNat % 16) ^^^ (m.toNat % 16)) := by
      rw [toNat_ofNat_u8, Nat.mod_eq_of_lt hX]
    have hXge : b.toNat / 16 * 16 + ((b.toNat % 16) ^^^ (m.toNat % 16)) ≥ 128 := by
      have hdiv : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by
        have := Nat.div_add_mod b.toNat 16
        omega
      have hbase : b.toNat / 16 * 16 ≥ 128 := by
        have := mod16_lt b.toNat
        omega
      omega
    simp only [hXnat]
    rw [ite_eq_left hXge]
    rw [toNat_ofNat_u8]
    have hXdiv : (b.toNat / 16 * 16 + ((b.toNat % 16) ^^^ (m.toNat % 16))) / 16 * 16 =
        b.toNat / 16 * 16 := by omega
    have hXmod : (b.toNat / 16 * 16 + ((b.toNat % 16) ^^^ (m.toNat % 16))) % 16 =
        (b.toNat % 16) ^^^ (m.toNat % 16) := by omega
    have hlow2 : (((b.toNat % 16) ^^^ (m.toNat % 16)) ^^^ (m.toNat % 16)) =
        b.toNat % 16 := by
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hsum : (b.toNat / 16 * 16 + ((b.toNat % 16) ^^^ (m.toNat % 16))) / 16 * 16 +
        (((b.toNat / 16 * 16 + ((b.toNat % 16) ^^^ (m.toNat % 16))) % 16) ^^^
          (m.toNat % 16)) = b.toNat := by
      rw [hXdiv, hXmod, hlow2]
      have := Nat.div_add_mod b.toNat 16
      omega
    rw [hsum, Nat.mod_eq_of_lt hb256]
  · have hshort : ¬ b.toNat ≥ 128 := hlong
    simp only [headerMaskFirstByte, hshort, ↓reduceIte]
    have hlow32 : (b.toNat % 32) ^^^ (m.toNat % 32) < 32 := hxor32
    have hX : b.toNat / 32 * 32 + ((b.toNat % 32) ^^^ (m.toNat % 32)) < 256 := by
      have hdiv : b.toNat / 32 * 32 + b.toNat % 32 = b.toNat := by
        have := Nat.div_add_mod b.toNat 32
        omega
      omega
    have hXnat : (UInt8.ofNat (b.toNat / 32 * 32 +
        ((b.toNat % 32) ^^^ (m.toNat % 32)))).toNat =
        b.toNat / 32 * 32 + ((b.toNat % 32) ^^^ (m.toNat % 32)) := by
      rw [toNat_ofNat_u8, Nat.mod_eq_of_lt hX]
    have hXlt : ¬ b.toNat / 32 * 32 + ((b.toNat % 32) ^^^ (m.toNat % 32)) ≥ 128 := by
      have hdiv : b.toNat / 32 * 32 + b.toNat % 32 = b.toNat := by
        have := Nat.div_add_mod b.toNat 32
        omega
      have hbase : b.toNat / 32 * 32 ≤ b.toNat := by
        have := mod32_lt b.toNat
        omega
      omega
    simp only [hXnat]
    rw [ite_eq_right hXlt]
    rw [toNat_ofNat_u8]
    have hXdiv : (b.toNat / 32 * 32 + ((b.toNat % 32) ^^^ (m.toNat % 32))) / 32 * 32 =
        b.toNat / 32 * 32 := by omega
    have hXmod : (b.toNat / 32 * 32 + ((b.toNat % 32) ^^^ (m.toNat % 32))) % 32 =
        (b.toNat % 32) ^^^ (m.toNat % 32) := by omega
    have hlow2 : (((b.toNat % 32) ^^^ (m.toNat % 32)) ^^^ (m.toNat % 32)) =
        b.toNat % 32 := by
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hsum : (b.toNat / 32 * 32 + ((b.toNat % 32) ^^^ (m.toNat % 32))) / 32 * 32 +
        (((b.toNat / 32 * 32 + ((b.toNat % 32) ^^^ (m.toNat % 32))) % 32) ^^^
          (m.toNat % 32)) = b.toNat := by
      rw [hXdiv, hXmod, hlow2]
      have := Nat.div_add_mod b.toNat 32
      omega
    rw [hsum, Nat.mod_eq_of_lt hb256]

private theorem xorAt_xorAt (l : Bytes) (i : Nat) (v : UInt8) :
    headerMaskXorAt (headerMaskXorAt l i v) i v = l := by
  induction l generalizing i with
  | nil => rfl
  | cons b bs ih =>
      cases i with
      | zero =>
          simp only [headerMaskXorAt]
          congr 1
          apply UInt8.toNat_inj.mp
          rw [UInt8.toNat_xor, UInt8.toNat_xor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      | succ i =>
          simp only [headerMaskXorAt]
          exact congrArg (b :: ·) (ih i)

private theorem xorAt_xorAt_ne (l : Bytes) (i k : Nat) (v w : UInt8) (hik : i ≠ k) :
    headerMaskXorAt (headerMaskXorAt l i v) k w = headerMaskXorAt (headerMaskXorAt l k w) i v := by
  induction l generalizing i k with
  | nil => rfl
  | cons b bs ih =>
      cases i with
      | zero =>
          cases k with
          | zero => exact absurd rfl hik
          | succ k => simp only [headerMaskXorAt]
      | succ i =>
          cases k with
          | zero => simp only [headerMaskXorAt]
          | succ k =>
              have hik' : i ≠ k := fun h => hik (congrArg Nat.succ h)
              simp only [headerMaskXorAt]
              exact congrArg (b :: ·) (ih i k hik')

private theorem xorAt_head_ne {b : UInt8} {bs : Bytes} {i : Nat} {v : UInt8} (hi : i ≠ 0) :
    ∃ bs', headerMaskXorAt (b :: bs) i v = b :: bs' := by
  cases i with
  | zero => exact absurd rfl hi
  | succ k =>
      exact ⟨headerMaskXorAt bs k v, rfl⟩

private theorem xorAt_length (l : Bytes) (i : Nat) (v : UInt8) :
    (headerMaskXorAt l i v).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons b bs ih =>
      cases i with
      | zero => rfl
      | succ i => simpa [headerMaskXorAt] using ih i

private theorem xorPn_length (mask : Bytes) (pnOffset : Nat) (packet : Bytes) :
    ∀ n, (headerMaskXorPn mask pnOffset packet n).length = packet.length := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [headerMaskXorPn]
      rw [xorAt_length, ih]

private theorem xorPn_head (mask : Bytes) (pnOffset : Nat) (b : UInt8) (bs : Bytes) :
    ∀ n, 1 ≤ pnOffset → ∃ bs', headerMaskXorPn mask pnOffset (b :: bs) n = b :: bs' := by
  intro n
  induction n with
  | zero => intro _; exact ⟨bs, rfl⟩
  | succ n ih =>
      intro hpn
      simp only [headerMaskXorPn]
      obtain ⟨t, ht⟩ := ih hpn
      rw [ht]
      obtain ⟨t', ht'⟩ := xorAt_head_ne (b := b) (bs := t) (i := pnOffset + n)
        (v := mask.getD (n + 1) 0) (by omega)
      rw [ht']
      exact ⟨t', rfl⟩

private theorem xorPn_commute_step (mask : Bytes) (pnOffset : Nat) (packet : Bytes)
    (n idx : Nat) (v : UInt8) (hidx : ∀ k, k < n → idx ≠ pnOffset + k) :
    headerMaskXorPn mask pnOffset (headerMaskXorAt packet idx v) n =
      headerMaskXorAt (headerMaskXorPn mask pnOffset packet n) idx v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [headerMaskXorPn]
      rw [ih (fun k hk => hidx k (by omega))]
      exact xorAt_xorAt_ne _ _ _ _ _ (hidx n (Nat.lt_succ_self n))

private theorem xorPn_twice (mask : Bytes) (pnOffset : Nat) (packet : Bytes) :
    ∀ n, headerMaskXorPn mask pnOffset (headerMaskXorPn mask pnOffset packet n) n = packet := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [headerMaskXorPn]
      have hcomm := xorPn_commute_step mask pnOffset (headerMaskXorPn mask pnOffset packet n) n
        (pnOffset + n) (mask.getD (n + 1) 0) (fun k hk => by omega)
      rw [hcomm, xorAt_xorAt, ih]

private theorem maskHead_length (m : UInt8) (packet : Bytes) :
    (headerMaskHead m packet).length = packet.length := by
  cases packet with
  | nil => rfl
  | cons b bs => rfl

private theorem not_lt_len_cons (pnOffset : Nat) (b : UInt8) (bs : Bytes)
    (hlen : pnOffset + 4 ≤ (b :: bs).length) :
    ¬ (b :: bs).length < pnOffset + 4 := by
  have hlen' : pnOffset + 4 ≤ bs.length + 1 := hlen
  have hlen'' : (b :: bs).length = bs.length + 1 := rfl
  omega

theorem removeHeaderMask_applyHeaderMask
    (pnOffset : Nat) (mask packet : Bytes)
    (hmask : mask.length = 5) (hpn : 1 ≤ pnOffset)
    (hlen : pnOffset + 4 ≤ packet.length) :
    (applyHeaderMask pnOffset mask packet >>= removeHeaderMask pnOffset mask) = .ok packet := by
  cases packet with
  | nil => simp at hlen
  | cons b bs =>
      have h1 : ¬ pnOffset < 1 := by omega
      have h2 : ¬ (b :: bs).length < pnOffset + 4 := not_lt_len_cons pnOffset b bs hlen
      have happly : applyHeaderMask pnOffset mask (b :: bs) =
          .ok (headerMaskHead (mask.getD 0 0)
            (headerMaskXorPn mask pnOffset (b :: bs) (protectedPacketNumberLength b))) := by
        unfold applyHeaderMask
        rw [ite_eq_right (by rw [hmask]; decide), ite_eq_right h1, ite_eq_right h2]
      obtain ⟨t, ht⟩ := xorPn_head mask pnOffset b bs (protectedPacketNumberLength b) hpn
      have hmasked : headerMaskHead (mask.getD 0 0)
            (headerMaskXorPn mask pnOffset (b :: bs) (protectedPacketNumberLength b)) =
          headerMaskFirstByte b (mask.getD 0 0) :: t := by
        rw [ht]
        rfl
      have hlenR : ¬ (headerMaskFirstByte b (mask.getD 0 0) :: t).length < pnOffset + 4 := by
        rw [← hmasked, maskHead_length, xorPn_length]
        exact not_lt_len_cons pnOffset b bs hlen
      have hremove : removeHeaderMask pnOffset mask
            (headerMaskFirstByte b (mask.getD 0 0) :: t) =
          .ok (headerMaskXorPn mask pnOffset (b :: t) (protectedPacketNumberLength b)) := by
        unfold removeHeaderMask
        rw [ite_eq_right (by rw [hmask]; decide), ite_eq_right h1, ite_eq_right hlenR]
        dsimp only
        rw [maskFirstByte_involutive]
      rw [happly]
      simp only [Bind.bind, Except.bind]
      rw [hmasked, hremove]
      simp only [Except.ok.injEq]
      rw [← ht]
      exact xorPn_twice mask pnOffset (b :: bs) (protectedPacketNumberLength b)

theorem applyHeaderMask_removeHeaderMask
    (pnOffset : Nat) (mask packet : Bytes)
    (hmask : mask.length = 5) (hpn : 1 ≤ pnOffset)
    (hlen : pnOffset + 4 ≤ packet.length) :
    (removeHeaderMask pnOffset mask packet >>= applyHeaderMask pnOffset mask) = .ok packet := by
  cases packet with
  | nil => simp at hlen
  | cons b bs =>
      have h1 : ¬ pnOffset < 1 := by omega
      have h2 : ¬ (b :: bs).length < pnOffset + 4 := not_lt_len_cons pnOffset b bs hlen
      have hremove : removeHeaderMask pnOffset mask (b :: bs) =
          .ok (headerMaskXorPn mask pnOffset (headerMaskFirstByte b (mask.getD 0 0) :: bs)
            (protectedPacketNumberLength (headerMaskFirstByte b (mask.getD 0 0)))) := by
        unfold removeHeaderMask
        rw [ite_eq_right (by rw [hmask]; decide), ite_eq_right h1, ite_eq_right h2]
      obtain ⟨t, ht⟩ := xorPn_head mask pnOffset (headerMaskFirstByte b (mask.getD 0 0)) bs
        (protectedPacketNumberLength (headerMaskFirstByte b (mask.getD 0 0))) hpn
      have hlenR : ¬ (headerMaskFirstByte b (mask.getD 0 0) :: t).length < pnOffset + 4 := by
        have hlenEq : (headerMaskFirstByte b (mask.getD 0 0) :: t).length = bs.length + 1 := by
          rw [← ht, xorPn_length]
          rfl
        have hlen' : pnOffset + 4 ≤ bs.length + 1 := hlen
        rw [hlenEq]
        omega
      have happly : applyHeaderMask pnOffset mask (headerMaskFirstByte b (mask.getD 0 0) :: t) =
          .ok (b :: bs) := by
        have hred : applyHeaderMask pnOffset mask
            (headerMaskFirstByte b (mask.getD 0 0) :: t) =
            .ok (headerMaskHead (mask.getD 0 0)
              (headerMaskXorPn mask pnOffset (headerMaskFirstByte b (mask.getD 0 0) :: t)
                (protectedPacketNumberLength (headerMaskFirstByte b (mask.getD 0 0))))) := by
          unfold applyHeaderMask
          rw [ite_eq_right (by rw [hmask]; decide), ite_eq_right h1, ite_eq_right hlenR]
        rw [hred]
        have hX : headerMaskHead (mask.getD 0 0)
              (headerMaskXorPn mask pnOffset (headerMaskFirstByte b (mask.getD 0 0) :: t)
                (protectedPacketNumberLength (headerMaskFirstByte b (mask.getD 0 0)))) = b :: bs := by
          rw [← ht]
          rw [xorPn_twice mask pnOffset (headerMaskFirstByte b (mask.getD 0 0) :: bs)
            (protectedPacketNumberLength (headerMaskFirstByte b (mask.getD 0 0)))]
          simp only [headerMaskHead, maskFirstByte_involutive]
        rw [hX]
      rw [hremove]
      simp only [Bind.bind, Except.bind]
      rw [ht]
      exact happly

/-- A key update toggles the key phase, resets the encrypted-packet counter, and preserves the
header-protection key and algorithm (RFC 9001 §6.1/§6.4). -/
theorem startKeyUpdate_spec
    (prim : CryptoPrimitives) (s s' : PacketSendState)
    (h : startKeyUpdate prim s = .ok s') :
    s'.phase = !s.phase ∧ s'.encrypted = 0 ∧
      s'.keys.hpKey = s.keys.hpKey ∧ s'.keys.algorithm = s.keys.algorithm := by
  unfold startKeyUpdate at h
  cases hku : updateKeys prim s.keys with
  | error e => simp [hku] at h
  | ok keys =>
      simp only [hku] at h
      simp only [Except.ok.injEq] at h
      have hst : s' = { s with keys := keys, phase := !s.phase, encrypted := 0 } := h.symm
      rw [hst]
      have hkeep := updateKeys_hpKey prim s.keys keys hku
      rcases hkeep with ⟨hhp, halg⟩
      refine ⟨rfl, rfl, ?_, ?_⟩
      · exact hhp
      · exact halg

/-- A send state refuses to seal once the confidentiality limit is reached (RFC 9001 §6.6). -/
theorem sealWithSendState_at_limit
    (prim : CryptoPrimitives) (s : PacketSendState) (packetNumber : Nat)
    (aad plaintext : Bytes)
    (hlimit : s.keys.algorithm.confidentialityLimit ≤ s.encrypted) :
    sealWithSendState prim s packetNumber aad plaintext =
      .error .confidentialityLimitExceeded := by
  unfold sealWithSendState
  rw [ite_eq_left hlimit]

/-- A successful seal advances the per-key encrypted-packet count by one and preserves the
key material and phase (RFC 9001 §6.6). -/
theorem sealWithSendState_success
    (prim : CryptoPrimitives) (s s' : PacketSendState)
    (packetNumber : Nat) (aad plaintext ciphertext : Bytes)
    (h : sealWithSendState prim s packetNumber aad plaintext = .ok (ciphertext, s')) :
    s'.encrypted = s.encrypted + 1 ∧ s'.phase = s.phase ∧ s'.keys = s.keys := by
  unfold sealWithSendState at h
  by_cases hlim : s.keys.algorithm.confidentialityLimit ≤ s.encrypted
  · rw [ite_eq_left hlim] at h
    simp at h
  · rw [ite_eq_right hlim] at h
    cases hseal : sealPayload prim s.keys packetNumber aad plaintext with
    | error e => simp [hseal] at h
    | ok ct =>
        simp only [hseal, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_hct, hst⟩
        have hs' : s' = { s with encrypted := s.encrypted + 1 } := hst.symm
        rw [hs']
        exact ⟨rfl, rfl, rfl⟩

/-- An integrity state refuses to record a failure once the integrity limit is reached
(RFC 9001 §6.6). -/
theorem recordIntegrityFailure_at_limit
    (s : IntegrityState)
    (hlimit : s.algorithm.integrityLimit ≤ s.failed) :
    recordIntegrityFailure s = .error .integrityLimitExceeded := by
  unfold recordIntegrityFailure
  have hgt : s.failed + 1 > s.algorithm.integrityLimit := by omega
  rw [ite_eq_left hgt]

example :
    let pnOffset : Nat := 1
    let mask : Bytes := [1, 2, 3, 4, 5]
    let packet : Bytes := [0x40, 0, 0, 0, 0]
    mask.length = 5 ∧ 1 ≤ pnOffset ∧ pnOffset + 4 ≤ packet.length ∧
      (applyHeaderMask pnOffset mask packet >>= removeHeaderMask pnOffset mask) =
        .ok packet ∧
      (removeHeaderMask pnOffset mask packet >>= applyHeaderMask pnOffset mask) =
        .ok packet := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rfl
  · rfl

example :
    let prim := witnessPrimitives
    let keys : PacketKeys := ⟨.aes128Gcm, List.replicate 32 0, List.replicate 16 1,
      List.replicate 12 2, List.replicate 16 3⟩
    let keys' : PacketKeys := ⟨.aes128Gcm, List.replicate 32 0, List.replicate 16 0,
      List.replicate 12 0, List.replicate 16 3⟩
    let s : PacketSendState := PacketSendState.init keys
    let s' : PacketSendState := { keys := keys', phase := true, encrypted := 0 }
    startKeyUpdate prim s = .ok s' ∧
      s'.phase = !s.phase ∧ s'.encrypted = 0 ∧
      s'.keys.hpKey = s.keys.hpKey ∧ s'.keys.algorithm = s.keys.algorithm := by
  dsimp only
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  rfl

example :
    let prim := witnessPrimitives
    let keys : PacketKeys := ⟨.aes128Gcm, List.replicate 32 0, List.replicate 16 0,
      List.replicate 12 0, List.replicate 16 0⟩
    let s : PacketSendState := { keys := keys, phase := false, encrypted := 2 ^ 23 }
    let packetNumber : Nat := 0
    let aad : Bytes := []
    let plaintext : Bytes := []
    keys.algorithm.confidentialityLimit ≤ s.encrypted ∧
      sealWithSendState prim s packetNumber aad plaintext =
        .error .confidentialityLimitExceeded := by
  dsimp only
  exact ⟨by decide, rfl⟩

example :
    let prim := witnessPrimitives
    let keys : PacketKeys := ⟨.aes128Gcm, List.replicate 32 0, List.replicate 16 0,
      List.replicate 12 0, List.replicate 16 0⟩
    let s : PacketSendState := { keys := keys, phase := false, encrypted := 0 }
    let s' : PacketSendState := { s with encrypted := 1 }
    sealWithSendState prim s 0 [] [] = .ok ([], s') ∧
      s'.encrypted = s.encrypted + 1 ∧ s'.phase = s.phase ∧ s'.keys = s.keys := by
  dsimp only
  exact ⟨rfl, by decide, by decide, by decide⟩

example :
    let s : IntegrityState := { algorithm := .aes128Gcm, failed := 2 ^ 52 }
    s.algorithm.integrityLimit ≤ s.failed ∧
      recordIntegrityFailure s = .error .integrityLimitExceeded := by
  dsimp only
  exact ⟨by decide, rfl⟩

#print axioms removeHeaderMask_applyHeaderMask
#print axioms applyHeaderMask_removeHeaderMask
#print axioms startKeyUpdate_spec
#print axioms sealWithSendState_at_limit
#print axioms sealWithSendState_success
#print axioms recordIntegrityFailure_at_limit

end Quic
