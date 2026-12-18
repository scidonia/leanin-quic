import Quic.Varint

set_option maxHeartbeats 1000000

/-!
# Varint codec theorem

`Varint.decode_iff` states that the total decoder accepts exactly canonical encodings and
recovers both the value and the remaining bytes.
-/

namespace Quic

open Varint

private theorem byteOf_toNat (n : Nat) : (Varint.byteOf n).toNat = n % 256 := by
  simp [Varint.byteOf, UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]

private theorem byteOf_toNat_lt (n : Nat) (h : n < 256) : (Varint.byteOf n).toNat = n := by
  rw [byteOf_toNat, Nat.mod_eq_of_lt h]

private theorem byteOf_eq_of_toNat {a : UInt8} {n : Nat} (h : a.toNat = n) :
    a = Varint.byteOf n := by
  apply UInt8.toNat_inj.mp
  rw [h]
  have hn : n < 256 := by
    have := UInt8.toNat_lt a
    omega
  exact (byteOf_toNat_lt n hn).symm

private theorem mk_eq (v : Varint) (h : v.value < 2 ^ 62) :
    (⟨v.value, h⟩ : Varint) = v :=
  Varint.ext_value rfl

private theorem decode_encode1 (n : Nat) (h6 : n < 2 ^ 6) (rest : Bytes) :
    Varint.decode (Varint.encode1 n ++ rest) = .ok (⟨n, by omega⟩, rest) := by
  have hb : (Varint.byteOf n).toNat = n := by
    rw [byteOf_toNat_lt _ (by omega)]
  have h64 : n < 64 := by omega
  have h62 : n < 2 ^ 62 := by omega
  simp [Varint.encode1, Varint.decode, hb, h64, h62]

private theorem decode_encode2 (n : Nat) (h6 : 2 ^ 6 ≤ n) (h14 : n < 2 ^ 14)
    (rest : Bytes) :
    Varint.decode (Varint.encode2 n ++ rest) = .ok (⟨n, by omega⟩, rest) := by
  have hb0lt : 0x40 + n / 256 < 256 := by omega
  have hb0nat : (Varint.byteOf (0x40 + n / 256)).toNat = 0x40 + n / 256 :=
    byteOf_toNat_lt _ hb0lt
  have hb1nat : (Varint.byteOf (n % 256)).toNat = n % 256 :=
    byteOf_toNat_lt _ (Nat.mod_lt _ (by decide))
  have hmod : (Varint.byteOf (0x40 + n / 256)).toNat % 64 = n / 256 := by
    rw [hb0nat]; omega
  have hval : (Varint.byteOf (0x40 + n / 256)).toNat % 64 * 256
      + (Varint.byteOf (n % 256)).toNat = n := by
    rw [hmod, hb1nat]; omega
  have hnot64 : ¬ (Varint.byteOf (0x40 + n / 256)).toNat < 64 := by
    rw [hb0nat]; omega
  have hlt128 : (Varint.byteOf (0x40 + n / 256)).toNat < 128 := by
    rw [hb0nat]; omega
  have hncan : ¬ n < 64 := by omega
  have hn62 : n < 2 ^ 62 := by omega
  simp [Varint.encode2, Varint.decode, hnot64, hlt128, hval, hncan, hn62]

private theorem decode_encode4 (n : Nat) (h14 : 2 ^ 14 ≤ n) (h30 : n < 2 ^ 30)
    (rest : Bytes) :
    Varint.decode (Varint.encode4 n ++ rest) = .ok (⟨n, by omega⟩, rest) := by
  have hb0lt : 0x80 + n / 16777216 < 256 := by omega
  have hb0nat : (Varint.byteOf (0x80 + n / 16777216)).toNat = 0x80 + n / 16777216 :=
    byteOf_toNat_lt _ hb0lt
  have hb1nat : (Varint.byteOf ((n / 65536) % 256)).toNat = (n / 65536) % 256 :=
    byteOf_toNat_lt _ (Nat.mod_lt _ (by decide))
  have hb2nat : (Varint.byteOf ((n / 256) % 256)).toNat = (n / 256) % 256 :=
    byteOf_toNat_lt _ (Nat.mod_lt _ (by decide))
  have hb3nat : (Varint.byteOf (n % 256)).toNat = n % 256 :=
    byteOf_toNat_lt _ (Nat.mod_lt _ (by decide))
  have hmod : (Varint.byteOf (0x80 + n / 16777216)).toNat % 64 = n / 16777216 := by
    rw [hb0nat]; omega
  have hval : (Varint.byteOf (0x80 + n / 16777216)).toNat % 64 * 16777216
      + (Varint.byteOf ((n / 65536) % 256)).toNat * 65536
      + (Varint.byteOf ((n / 256) % 256)).toNat * 256
      + (Varint.byteOf (n % 256)).toNat = n := by
    rw [hmod, hb1nat, hb2nat, hb3nat]; omega
  have hnot64 : ¬ (Varint.byteOf (0x80 + n / 16777216)).toNat < 64 := by
    rw [hb0nat]; omega
  have hnot128 : ¬ (Varint.byteOf (0x80 + n / 16777216)).toNat < 128 := by
    rw [hb0nat]; omega
  have hlt192 : (Varint.byteOf (0x80 + n / 16777216)).toNat < 192 := by
    rw [hb0nat]; omega
  have hncan : ¬ n < 16384 := by omega
  have hn62 : n < 2 ^ 62 := by omega
  simp [Varint.encode4, Varint.decode, hnot64, hnot128, hlt192, hval, hncan, hn62]

private theorem decode_encode8 (n : Nat) (h30 : 2 ^ 30 ≤ n) (h62 : n < 2 ^ 62)
    (rest : Bytes) :
    Varint.decode (Varint.encode8 n ++ rest) = .ok (⟨n, by omega⟩, rest) := by
  have hb0lt : 0xC0 + n / 72057594037927936 < 256 := by omega
  have hb0nat : (Varint.byteOf (0xC0 + n / 72057594037927936)).toNat =
      0xC0 + n / 72057594037927936 :=
    byteOf_toNat_lt _ hb0lt
  have hb1nat : (Varint.byteOf ((n / 281474976710656) % 256)).toNat =
      (n / 281474976710656) % 256 :=
    byteOf_toNat_lt _ (Nat.mod_lt _ (by decide))
  have hb2nat : (Varint.byteOf ((n / 1099511627776) % 256)).toNat =
      (n / 1099511627776) % 256 :=
    byteOf_toNat_lt _ (Nat.mod_lt _ (by decide))
  have hb3nat : (Varint.byteOf ((n / 4294967296) % 256)).toNat =
      (n / 4294967296) % 256 :=
    byteOf_toNat_lt _ (Nat.mod_lt _ (by decide))
  have hb4nat : (Varint.byteOf ((n / 16777216) % 256)).toNat =
      (n / 16777216) % 256 :=
    byteOf_toNat_lt _ (Nat.mod_lt _ (by decide))
  have hb5nat : (Varint.byteOf ((n / 65536) % 256)).toNat =
      (n / 65536) % 256 :=
    byteOf_toNat_lt _ (Nat.mod_lt _ (by decide))
  have hb6nat : (Varint.byteOf ((n / 256) % 256)).toNat =
      (n / 256) % 256 :=
    byteOf_toNat_lt _ (Nat.mod_lt _ (by decide))
  have hb7nat : (Varint.byteOf (n % 256)).toNat = n % 256 :=
    byteOf_toNat_lt _ (Nat.mod_lt _ (by decide))
  have hq : n / 72057594037927936 < 64 := by omega
  have hnot64 : ¬ (Varint.byteOf (0xC0 + n / 72057594037927936)).toNat < 64 := by
    rw [hb0nat]; omega
  have hnot128 : ¬ (Varint.byteOf (0xC0 + n / 72057594037927936)).toNat < 128 := by
    rw [hb0nat]; omega
  have hnot192 : ¬ (Varint.byteOf (0xC0 + n / 72057594037927936)).toNat < 192 := by
    rw [hb0nat]; omega
  have hmod : (Varint.byteOf (0xC0 + n / 72057594037927936)).toNat % 64 =
      n / 72057594037927936 := by
    rw [hb0nat]; omega
  have hval : (Varint.byteOf (0xC0 + n / 72057594037927936)).toNat % 64
        * 72057594037927936
      + (Varint.byteOf ((n / 281474976710656) % 256)).toNat * 281474976710656
      + (Varint.byteOf ((n / 1099511627776) % 256)).toNat * 1099511627776
      + (Varint.byteOf ((n / 4294967296) % 256)).toNat * 4294967296
      + (Varint.byteOf ((n / 16777216) % 256)).toNat * 16777216
      + (Varint.byteOf ((n / 65536) % 256)).toNat * 65536
      + (Varint.byteOf ((n / 256) % 256)).toNat * 256
      + (Varint.byteOf (n % 256)).toNat = n := by
    rw [hmod, hb1nat, hb2nat, hb3nat, hb4nat, hb5nat, hb6nat, hb7nat]; omega
  have hncan : ¬ n < 1073741824 := by omega
  have hn62 : n < 2 ^ 62 := by omega
  simp [Varint.encode8, Varint.decode, hnot64, hnot128, hnot192, hval, hncan, hn62]

private theorem decode_encode (v : Varint) (rest : Bytes) :
    Varint.decode (Varint.encode v ++ rest) = .ok (v, rest) := by
  have hv := v.isLt
  by_cases h1 : v.value < 2 ^ 6
  · have henc : Varint.encode v = Varint.encode1 v.value := by
      simp [Varint.encode, h1]
    rw [henc]
    simpa [mk_eq v hv] using decode_encode1 v.value h1 rest
  · by_cases h2 : v.value < 2 ^ 14
    · have henc : Varint.encode v = Varint.encode2 v.value := by
        simp [Varint.encode, h1, h2]
      rw [henc]
      simpa [mk_eq v hv] using decode_encode2 v.value (by omega) h2 rest
    · by_cases h4 : v.value < 2 ^ 30
      · have henc : Varint.encode v = Varint.encode4 v.value := by
          simp [Varint.encode, h1, h2, h4]
        rw [henc]
        simpa [mk_eq v hv] using decode_encode4 v.value (by omega) h4 rest
      · have henc : Varint.encode v = Varint.encode8 v.value := by
          simp [Varint.encode, h1, h2, h4]
        rw [henc]
        simpa [mk_eq v hv] using decode_encode8 v.value (by omega) hv rest

private theorem encode_of_ok1 (b0 : UInt8) (tail rest : Bytes) (v : Varint)
    (h64 : b0.toNat < 64)
    (hd : Varint.decode (b0 :: tail) = .ok (v, rest)) :
    b0 :: tail = Varint.encode v ++ rest := by
  have h62 : b0.toNat < 2 ^ 62 := by omega
  have hdec : Varint.decode (b0 :: tail) = .ok (⟨b0.toNat, h62⟩, tail) := by
    simp [Varint.decode, h64, h62]
  rw [hdec] at hd
  injection hd with hpair
  injection hpair with hv hrest
  rw [hrest, ← hv]
  have hb : Varint.byteOf b0.toNat = b0 := (byteOf_eq_of_toNat rfl).symm
  have henc : Varint.encode { value := b0.toNat, isLt := h62 } =
      Varint.encode1 b0.toNat := by
    simp [Varint.encode, h64]
  rw [henc]
  simp [Varint.encode1, hb]

private theorem encode_of_ok2 (b0 b1 : UInt8) (tail rest : Bytes) (v : Varint)
    (h0 : ¬ b0.toNat < 64) (h1 : b0.toNat < 128)
    (hcan : ¬ ((b0.toNat % 64) * 256 + b1.toNat) < 64)
    (hd : Varint.decode (b0 :: b1 :: tail) = .ok (v, rest)) :
    b0 :: b1 :: tail = Varint.encode v ++ rest := by
  have hb0 := UInt8.toNat_lt b0
  have hb1 := UInt8.toNat_lt b1
  have h62 : (b0.toNat % 64) * 256 + b1.toNat < 2 ^ 62 := by omega
  have hdec : Varint.decode (b0 :: b1 :: tail) =
      .ok (⟨(b0.toNat % 64) * 256 + b1.toNat, h62⟩, tail) := by
    simp [Varint.decode, h0, h1, hcan, h62]
  rw [hdec] at hd
  injection hd with hpair
  injection hpair with hv hrest
  rw [hrest, ← hv]
  let n := (b0.toNat % 64) * 256 + b1.toNat
  change b0 :: b1 :: rest = Varint.encode { value := n, isLt := h62 } ++ rest
  have hn6 : ¬ n < 2 ^ 6 := by omega
  have hn14 : n < 2 ^ 14 := by omega
  have hbeq0 : Varint.byteOf (0x40 + n / 256) = b0 :=
    (byteOf_eq_of_toNat (a := b0) (n := 0x40 + n / 256) (by omega)).symm
  have hbeq1 : Varint.byteOf (n % 256) = b1 :=
    (byteOf_eq_of_toNat (a := b1) (n := n % 256) (by omega)).symm
  have henc : Varint.encode { value := n, isLt := h62 } = Varint.encode2 n := by
    simp [Varint.encode, hn6, hn14]
  rw [henc]
  simp [Varint.encode2, hbeq0, hbeq1]

private theorem encode_of_ok4 (b0 b1 b2 b3 : UInt8) (tail rest : Bytes) (v : Varint)
    (h0 : ¬ b0.toNat < 64) (h1 : ¬ b0.toNat < 128) (h2 : b0.toNat < 192)
    (hcan : ¬ ((b0.toNat % 64) * 16777216 + b1.toNat * 65536
      + b2.toNat * 256 + b3.toNat) < 16384)
    (hd : Varint.decode (b0 :: b1 :: b2 :: b3 :: tail) = .ok (v, rest)) :
    b0 :: b1 :: b2 :: b3 :: tail = Varint.encode v ++ rest := by
  have hb0 := UInt8.toNat_lt b0
  have hb1 := UInt8.toNat_lt b1
  have hb2 := UInt8.toNat_lt b2
  have hb3 := UInt8.toNat_lt b3
  have h62 : (b0.toNat % 64) * 16777216 + b1.toNat * 65536
      + b2.toNat * 256 + b3.toNat < 2 ^ 62 := by omega
  have hdec : Varint.decode (b0 :: b1 :: b2 :: b3 :: tail) =
      .ok (⟨(b0.toNat % 64) * 16777216 + b1.toNat * 65536
        + b2.toNat * 256 + b3.toNat, h62⟩, tail) := by
    simp [Varint.decode, h0, h1, h2, hcan, h62]
  rw [hdec] at hd
  injection hd with hpair
  injection hpair with hv hrest
  rw [hrest, ← hv]
  let n := (b0.toNat % 64) * 16777216 + b1.toNat * 65536
    + b2.toNat * 256 + b3.toNat
  change b0 :: b1 :: b2 :: b3 :: rest =
    Varint.encode { value := n, isLt := h62 } ++ rest
  have hn6 : ¬ n < 2 ^ 6 := by omega
  have hn14 : ¬ n < 2 ^ 14 := by omega
  have hn30 : n < 2 ^ 30 := by omega
  have hbeq0 : Varint.byteOf (0x80 + n / 16777216) = b0 :=
    (byteOf_eq_of_toNat (a := b0) (n := 0x80 + n / 16777216) (by omega)).symm
  have hbeq1 : Varint.byteOf ((n / 65536) % 256) = b1 :=
    (byteOf_eq_of_toNat (a := b1) (n := (n / 65536) % 256) (by omega)).symm
  have hbeq2 : Varint.byteOf ((n / 256) % 256) = b2 :=
    (byteOf_eq_of_toNat (a := b2) (n := (n / 256) % 256) (by omega)).symm
  have hbeq3 : Varint.byteOf (n % 256) = b3 :=
    (byteOf_eq_of_toNat (a := b3) (n := n % 256) (by omega)).symm
  have henc : Varint.encode { value := n, isLt := h62 } = Varint.encode4 n := by
    simp [Varint.encode, hn6, hn14, hn30]
  rw [henc]
  simp [Varint.encode4, hbeq0, hbeq1, hbeq2, hbeq3]

private theorem encode_of_ok8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (tail rest : Bytes)
    (v : Varint)
    (h0 : ¬ b0.toNat < 64) (h1 : ¬ b0.toNat < 128) (h2 : ¬ b0.toNat < 192)
    (hcan : ¬ ((b0.toNat % 64) * 72057594037927936
      + b1.toNat * 281474976710656 + b2.toNat * 1099511627776
      + b3.toNat * 4294967296 + b4.toNat * 16777216
      + b5.toNat * 65536 + b6.toNat * 256 + b7.toNat) < 1073741824)
    (hd : Varint.decode
      (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail) = .ok (v, rest)) :
    b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail =
      Varint.encode v ++ rest := by
  have hb0 := UInt8.toNat_lt b0
  have hb1 := UInt8.toNat_lt b1
  have hb2 := UInt8.toNat_lt b2
  have hb3 := UInt8.toNat_lt b3
  have hb4 := UInt8.toNat_lt b4
  have hb5 := UInt8.toNat_lt b5
  have hb6 := UInt8.toNat_lt b6
  have hb7 := UInt8.toNat_lt b7
  have h62 : (b0.toNat % 64) * 72057594037927936
      + b1.toNat * 281474976710656 + b2.toNat * 1099511627776
      + b3.toNat * 4294967296 + b4.toNat * 16777216
      + b5.toNat * 65536 + b6.toNat * 256 + b7.toNat < 2 ^ 62 := by omega
  have hdec : Varint.decode
      (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail) =
      .ok (⟨(b0.toNat % 64) * 72057594037927936
        + b1.toNat * 281474976710656 + b2.toNat * 1099511627776
        + b3.toNat * 4294967296 + b4.toNat * 16777216
        + b5.toNat * 65536 + b6.toNat * 256 + b7.toNat, h62⟩, tail) := by
    simp [Varint.decode, h0, h1, h2, hcan, h62]
  rw [hdec] at hd
  injection hd with hpair
  injection hpair with hv hrest
  rw [hrest, ← hv]
  let n := (b0.toNat % 64) * 72057594037927936
    + b1.toNat * 281474976710656 + b2.toNat * 1099511627776
    + b3.toNat * 4294967296 + b4.toNat * 16777216
    + b5.toNat * 65536 + b6.toNat * 256 + b7.toNat
  change b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =
    Varint.encode { value := n, isLt := h62 } ++ rest
  have hn6 : ¬ n < 2 ^ 6 := by omega
  have hn14 : ¬ n < 2 ^ 14 := by omega
  have hn30 : ¬ n < 2 ^ 30 := by omega
  have hn62 : n < 2 ^ 62 := by omega
  have hbeq0 : Varint.byteOf (0xC0 + n / 72057594037927936) = b0 :=
    (byteOf_eq_of_toNat (a := b0) (n := 0xC0 + n / 72057594037927936) (by omega)).symm
  have hbeq1 : Varint.byteOf ((n / 281474976710656) % 256) = b1 :=
    (byteOf_eq_of_toNat (a := b1) (n := (n / 281474976710656) % 256) (by omega)).symm
  have hbeq2 : Varint.byteOf ((n / 1099511627776) % 256) = b2 :=
    (byteOf_eq_of_toNat (a := b2) (n := (n / 1099511627776) % 256) (by omega)).symm
  have hbeq3 : Varint.byteOf ((n / 4294967296) % 256) = b3 :=
    (byteOf_eq_of_toNat (a := b3) (n := (n / 4294967296) % 256) (by omega)).symm
  have hbeq4 : Varint.byteOf ((n / 16777216) % 256) = b4 :=
    (byteOf_eq_of_toNat (a := b4) (n := (n / 16777216) % 256) (by omega)).symm
  have hbeq5 : Varint.byteOf ((n / 65536) % 256) = b5 :=
    (byteOf_eq_of_toNat (a := b5) (n := (n / 65536) % 256) (by omega)).symm
  have hbeq6 : Varint.byteOf ((n / 256) % 256) = b6 :=
    (byteOf_eq_of_toNat (a := b6) (n := (n / 256) % 256) (by omega)).symm
  have hbeq7 : Varint.byteOf (n % 256) = b7 :=
    (byteOf_eq_of_toNat (a := b7) (n := n % 256) (by omega)).symm
  have henc : Varint.encode { value := n, isLt := h62 } = Varint.encode8 n := by
    simp [Varint.encode, hn6, hn14, hn30]
  rw [henc]
  simp [Varint.encode8, hbeq0, hbeq1, hbeq2, hbeq3, hbeq4, hbeq5, hbeq6, hbeq7]

private theorem encode_of_decode (bs : Bytes) (v : Varint) (rest : Bytes)
    (hd : Varint.decode bs = .ok (v, rest)) : bs = Varint.encode v ++ rest := by
  cases bs with
  | nil => simp [Varint.decode] at hd
  | cons b0 tail =>
    have hb0 := UInt8.toNat_lt b0
    by_cases h0 : b0.toNat < 64
    · exact encode_of_ok1 b0 tail rest v h0 hd
    · by_cases h1 : b0.toNat < 128
      · cases tail with
        | nil => simp [Varint.decode, h0, h1] at hd
        | cons b1 tail1 =>
          by_cases hcan : (b0.toNat % 64) * 256 + b1.toNat < 64
          · simp [Varint.decode, h0, h1, hcan] at hd
          · exact encode_of_ok2 b0 b1 tail1 rest v h0 h1 hcan hd
      · by_cases h2 : b0.toNat < 192
        · cases tail with
          | nil => simp [Varint.decode, h0, h1, h2] at hd
          | cons b1 tail1 =>
            cases tail1 with
            | nil => simp [Varint.decode, h0, h1, h2] at hd
            | cons b2 tail2 =>
              cases tail2 with
              | nil => simp [Varint.decode, h0, h1, h2] at hd
              | cons b3 tail3 =>
                by_cases hcan : (b0.toNat % 64) * 16777216 + b1.toNat * 65536
                    + b2.toNat * 256 + b3.toNat < 16384
                · simp [Varint.decode, h0, h1, h2, hcan] at hd
                · exact encode_of_ok4 b0 b1 b2 b3 tail3 rest v h0 h1 h2 hcan hd
        · match tail with
          | b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail7 =>
            by_cases hcan : (b0.toNat % 64) * 72057594037927936
                + b1.toNat * 281474976710656 + b2.toNat * 1099511627776
                + b3.toNat * 4294967296 + b4.toNat * 16777216
                + b5.toNat * 65536 + b6.toNat * 256 + b7.toNat < 1073741824
            · simp [Varint.decode, h0, h1, h2, hcan] at hd
            · exact encode_of_ok8 b0 b1 b2 b3 b4 b5 b6 b7 tail7 rest v
                h0 h1 h2 hcan hd
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] |
              [_, _, _, _, _, _] =>
            simp [Varint.decode, h0, h1, h2] at hd

theorem Varint.decode_iff (bs : Bytes) (v : Varint) (rest : Bytes) :
    Varint.decode bs = .ok (v, rest) ↔ bs = Varint.encode v ++ rest := by
  constructor
  · exact encode_of_decode bs v rest
  · intro h
    subst h
    exact decode_encode v rest

example : Varint.decode [0x00] = .ok (⟨0, by decide⟩, []) ∧
    ([0x00] : Bytes) = Varint.encode ⟨0, by decide⟩ ++ [] := by
  constructor
  · rfl
  · decide

#print axioms Varint.decode_iff
