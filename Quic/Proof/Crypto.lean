import Quic.Crypto

set_option maxHeartbeats 1000000

/-!
# Nonce injectivity theorem

`nonceBytes_injective` states that under a single key phase, two packet numbers below `2^62`
produce distinct AEAD nonces when the IV is at least 8 bytes long: the packet number occupies the
low 8 bytes of the IV-XOR nonce, and XOR with a fixed IV is cancellative. This is the nonce-reuse
safety property of RFC 9001 §5.3.
-/

namespace Quic

private theorem byteOf_zero : Varint.byteOf 0 = 0 := by decide

private theorem byteOf_toNat (n : Nat) : (Varint.byteOf n).toNat = n % 256 := by
  simp [Varint.byteOf, UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]

private theorem fixedWidthBytes_length (n w : Nat) :
    (fixedWidthBytes n w).length = w := by
  induction w generalizing n with
  | zero => simp [fixedWidthBytes]
  | succ w ih => simp [fixedWidthBytes, ih]

private theorem xorBytes_append (a1 a2 b1 b2 : Bytes) (hlen : b1.length = a1.length) :
    xorBytes (a1 ++ a2) (b1 ++ b2) = xorBytes a1 b1 ++ xorBytes a2 b2 := by
  induction a1 generalizing b1 with
  | nil =>
      have hb : b1 = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hb
      simp [xorBytes]
  | cons x xs ih =>
      cases b1 with
      | nil => simp at hlen
      | cons y ys =>
          have hys : ys.length = xs.length := by simpa using hlen
          simp [xorBytes, ih ys hys]

private theorem append_cancel_left_bytes {a b c : Bytes} (h : a ++ b = a ++ c) : b = c := by
  induction a with
  | nil => simpa using h
  | cons x xs ih =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact ih h.2

private theorem xorBytes_cancel_left (iv x y : Bytes)
    (hx : x.length = iv.length) (hy : y.length = iv.length)
    (h : xorBytes iv x = xorBytes iv y) : x = y := by
  induction iv generalizing x y with
  | nil =>
      have hx0 : x = [] := List.eq_nil_of_length_eq_zero hx
      have hy0 : y = [] := List.eq_nil_of_length_eq_zero hy
      rw [hx0, hy0]
  | cons a as ih =>
      cases x with
      | nil => simp at hx
      | cons b bs =>
          cases y with
          | nil => simp at hy
          | cons c cs =>
              have hx' : bs.length = as.length := by simpa using hx
              have hy' : cs.length = as.length := by simpa using hy
              simp only [xorBytes, List.cons.injEq] at h
              obtain ⟨hb, hrest⟩ := h
              have hb' : b = c := by
                have := congrArg (fun z => a ^^^ z) hb
                simpa using this
              have hrest' : bs = cs := ih bs cs hx' hy' hrest
              rw [hb', hrest']

private def bytesBE : Bytes → Nat
  | [] => 0
  | b :: rest => b.toNat * 256 ^ rest.length + bytesBE rest

private theorem mod_pow_succ (n B : Nat) (hB : 0 < B) :
    n % (B * 256) = (n / B % 256) * B + n % B := by
  have h1 : n = B * (n / B) + n % B := (Nat.div_add_mod n B).symm
  have h2 : n / B = 256 * (n / B / 256) + n / B % 256 :=
    (Nat.div_add_mod (n / B) 256).symm
  have hn' : n = (n / B / 256) * (B * 256) + ((n / B % 256) * B + n % B) := by
    calc
      n = B * (n / B) + n % B := h1
      _ = B * (256 * (n / B / 256) + n / B % 256) + n % B := by
        conv => lhs; rw [h2]
      _ = (n / B / 256) * (B * 256) + ((n / B % 256) * B + n % B) := by
        rw [Nat.mul_add]
        rw [← Nat.mul_assoc B 256 (n / B / 256)]
        rw [Nat.mul_comm (B * 256) (n / B / 256)]
        rw [Nat.mul_comm B (n / B % 256)]
        rw [← Nat.add_assoc]
  have hlt : (n / B % 256) * B + n % B < B * 256 := by
    have hqlt : n / B % 256 < 256 := Nat.mod_lt _ (by decide)
    have hrlt : n % B < B := Nat.mod_lt _ hB
    have hmul : (n / B % 256) * B + n % B < 255 * B + B := by
      have hle : (n / B % 256) * B ≤ 255 * B := Nat.mul_le_mul_right B (by omega)
      omega
    calc
      (n / B % 256) * B + n % B < 255 * B + B := hmul
      _ = 256 * B := by omega
      _ = B * 256 := Nat.mul_comm 256 B
  calc
    n % (B * 256) =
        ((n / B / 256) * (B * 256) + ((n / B % 256) * B + n % B)) % (B * 256) := by
      rw [← hn']
    _ = ((n / B % 256) * B + n % B) % (B * 256) := by
      rw [Nat.add_comm, Nat.mul_comm (n / B / 256) (B * 256)]
      exact Nat.add_mul_mod_self_left _ (B * 256) (n / B / 256)
    _ = (n / B % 256) * B + n % B := Nat.mod_eq_of_lt hlt

private theorem bytesBE_fixedWidthBytes (n w : Nat) :
    bytesBE (fixedWidthBytes n w) = n % 256 ^ w := by
  induction w generalizing n with
  | zero => simp [fixedWidthBytes, bytesBE, Nat.mod_one]
  | succ w ih =>
      have hlen : (fixedWidthBytes (n % 256 ^ w) w).length = w :=
        fixedWidthBytes_length _ _
      simp only [fixedWidthBytes, bytesBE, hlen, byteOf_toNat]
      rw [ih (n % 256 ^ w)]
      rw [Nat.mod_mod]
      rw [Nat.pow_succ]
      exact (mod_pow_succ n (256 ^ w) (Nat.pow_pos (a := 256) (by decide) : 0 < 256 ^ w)).symm

private theorem fixedWidthBytes_inj8 {a b : Nat}
    (ha : a < 256 ^ 8) (hb : b < 256 ^ 8)
    (h : fixedWidthBytes a 8 = fixedWidthBytes b 8) : a = b := by
  have hv := congrArg bytesBE h
  rw [bytesBE_fixedWidthBytes, bytesBE_fixedWidthBytes] at hv
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hv

private theorem fixedWidthBytes_append_zero (n w : Nat) (hn : n < 256 ^ 8) :
    fixedWidthBytes n (w + 8) =
      List.replicate w (0 : UInt8) ++ fixedWidthBytes n 8 := by
  induction w generalizing n with
  | zero => simp
  | succ w ih =>
      have hpow : 256 ^ 8 ≤ 256 ^ (w + 8) := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt : n < 256 ^ (w + 8) := by omega
      have hdiv : n / 256 ^ (w + 8) = 0 := Nat.div_eq_of_lt hlt
      have hmod : n % 256 ^ (w + 8) = n := Nat.mod_eq_of_lt hlt
      rw [show w + 1 + 8 = (w + 8) + 1 by omega]
      simp only [fixedWidthBytes]
      rw [hdiv, hmod, byteOf_zero]
      exact congrArg (fun xs => (0 : UInt8) :: xs) (ih n hn)

/-- Distinct packet numbers under one key phase produce distinct AEAD nonces. -/
theorem nonceBytes_injective
    {iv : Bytes} {pn1 pn2 : Nat}
    (hiv : 8 ≤ iv.length)
    (h1 : pn1 < 2 ^ 62) (h2 : pn2 < 2 ^ 62)
    (h : nonceBytes iv pn1 = nonceBytes iv pn2) :
    pn1 = pn2 := by
  let w := iv.length - 8
  have hiv_len : iv.length = w + 8 := by omega
  let pre := iv.take w
  let suf := iv.drop w
  have hiv_split : iv = pre ++ suf := (List.take_append_drop w iv).symm
  have hwle : w ≤ iv.length := by omega
  have hpre_len : pre.length = w := by
    simp only [pre, List.length_take]
    exact Nat.min_eq_left hwle
  have hsuf_len : suf.length = 8 := by
    simp only [suf, List.length_drop]
    omega
  have hpn1 : pn1 < 256 ^ 8 := by
    have hpow : (2 : Nat) ^ 62 < 256 ^ 8 := by decide
    omega
  have hpn2 : pn2 < 256 ^ 8 := by
    have hpow : (2 : Nat) ^ 62 < 256 ^ 8 := by decide
    omega
  have hnonce1 : nonceBytes iv pn1 =
      xorBytes pre (List.replicate w (0 : UInt8)) ++
        xorBytes suf (fixedWidthBytes pn1 8) := by
    unfold nonceBytes
    rw [hiv_len, fixedWidthBytes_append_zero pn1 w hpn1, hiv_split]
    exact xorBytes_append pre suf (List.replicate w 0) (fixedWidthBytes pn1 8)
      (by rw [List.length_replicate, hpre_len])
  have hnonce2 : nonceBytes iv pn2 =
      xorBytes pre (List.replicate w (0 : UInt8)) ++
        xorBytes suf (fixedWidthBytes pn2 8) := by
    unfold nonceBytes
    rw [hiv_len, fixedWidthBytes_append_zero pn2 w hpn2, hiv_split]
    exact xorBytes_append pre suf (List.replicate w 0) (fixedWidthBytes pn2 8)
      (by rw [List.length_replicate, hpre_len])
  have hcat : xorBytes pre (List.replicate w (0 : UInt8)) ++
        xorBytes suf (fixedWidthBytes pn1 8) =
      xorBytes pre (List.replicate w (0 : UInt8)) ++
        xorBytes suf (fixedWidthBytes pn2 8) := by
    rw [← hnonce1, ← hnonce2]
    exact h
  have hsuffix : xorBytes suf (fixedWidthBytes pn1 8) =
      xorBytes suf (fixedWidthBytes pn2 8) := append_cancel_left_bytes hcat
  have hxlen : (fixedWidthBytes pn1 8).length = suf.length := by
    rw [fixedWidthBytes_length, hsuf_len]
  have hylen : (fixedWidthBytes pn2 8).length = suf.length := by
    rw [fixedWidthBytes_length, hsuf_len]
  have hfixed : fixedWidthBytes pn1 8 = fixedWidthBytes pn2 8 :=
    xorBytes_cancel_left suf (fixedWidthBytes pn1 8) (fixedWidthBytes pn2 8)
      hxlen hylen hsuffix
  exact fixedWidthBytes_inj8 hpn1 hpn2 hfixed

example :
    8 ≤ (List.replicate 12 (0 : UInt8)).length ∧
      (0 : Nat) < 2 ^ 62 ∧ (0 : Nat) < 2 ^ 62 ∧
      nonceBytes (List.replicate 12 (0 : UInt8)) 0 =
        nonceBytes (List.replicate 12 (0 : UInt8)) 0 ∧
      (0 : Nat) = 0 := by
  decide

example :
    nonceBytes (List.replicate 12 (0 : UInt8)) 0 ≠
      nonceBytes (List.replicate 12 (0 : UInt8)) 1 := by
  decide

#print axioms nonceBytes_injective

end Quic
