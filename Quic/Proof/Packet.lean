import Quic.Packet

set_option maxHeartbeats 1000000

/-!
# Packet header codec theorems

`decodeLongHeader_encode` states that a long header and body encoded by `encodeLongHeader` are
decoded back to the same header and body with no trailing bytes. `decodeLongHeader_sound` states
that every successfully decoded long packet has a `Length` field at least as large as its
packet-number field and a body of exactly the remaining length. `decodeShortHeader_encode` states
that a short header and payload round-trip under the destination connection ID length encoded in
the header.
-/

namespace Quic

private theorem byteOf_toNat (n : Nat) : (Varint.byteOf n).toNat = n % 256 := by
  simp [Varint.byteOf, UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]

private theorem byteOf_toNat_lt (n : Nat) (h : n < 256) : (Varint.byteOf n).toNat = n := by
  rw [byteOf_toNat, Nat.mod_eq_of_lt h]

private theorem byteEq_of_toNat {a : UInt8} {n : Nat} (h : a.toNat = n) :
    a = Varint.byteOf n := by
  apply UInt8.toNat_inj.mp
  rw [h]
  have hn : n < 256 := by
    have := UInt8.toNat_lt a
    omega
  exact (byteOf_toNat_lt n hn).symm

private theorem splitBytesAt_append (a b : Bytes) :
    splitBytesAt a.length (a ++ b) = some (a, b) := by
  simp [splitBytesAt, Nat.le_add_right]

private theorem splitBytesAt_spec {bs : Bytes} {n : Nat} {a b : Bytes}
    (h : splitBytesAt n bs = some (a, b)) :
    a.length = n ∧ b.length = bs.length - n ∧ bs = a ++ b := by
  unfold splitBytesAt at h
  split at h
  · rename_i hle
    injection h with hpair
    injection hpair with ha hb
    subst ha
    subst hb
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_take, Nat.min_eq_left hle]
    · rw [List.length_drop]
    · exact (List.take_append_drop n bs).symm
  · cases h

private theorem encodePnBytes_length (n pnLength : Nat) (hlen : 1 ≤ pnLength ∧ pnLength ≤ 4) :
    (encodePnBytes n pnLength).length = pnLength := by
  rcases hlen with ⟨h1, h4⟩
  have hcases : pnLength = 1 ∨ pnLength = 2 ∨ pnLength = 3 ∨ pnLength = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> simp [encodePnBytes]

private theorem decodePnBytes_encode (n pnLength : Nat) (rest : Bytes)
    (hlen : 1 ≤ pnLength ∧ pnLength ≤ 4)
    (hfit : n < 2 ^ (8 * pnLength)) :
    decodePnBytes pnLength (encodePnBytes n pnLength ++ rest) = some (n, rest) := by
  rcases hlen with ⟨h1, h4⟩
  have hcases : pnLength = 1 ∨ pnLength = 2 ∨ pnLength = 3 ∨ pnLength = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have hn : n < 256 := by simpa using hfit
    simp [encodePnBytes, decodePnBytes, byteOf_toNat, Nat.mod_eq_of_lt hn]
  · have hn : n < 65536 := by simpa using hfit
    have hq : n / 256 < 256 := by omega
    have hmod : (n / 256) % 256 = n / 256 := Nat.mod_eq_of_lt hq
    simp [encodePnBytes, decodePnBytes, byteOf_toNat, hmod]
    omega
  · have hn : n < 16777216 := by simpa using hfit
    have hq1 : n / 65536 < 256 := by omega
    have h0 : (n / 65536) % 256 = n / 65536 := Nat.mod_eq_of_lt hq1
    simp [encodePnBytes, decodePnBytes, byteOf_toNat, h0]
    omega
  · have hn : n < 4294967296 := by simpa using hfit
    have hq0 : n / 16777216 < 256 := by omega
    have h0 : (n / 16777216) % 256 = n / 16777216 := Nat.mod_eq_of_lt hq0
    simp [encodePnBytes, decodePnBytes, byteOf_toNat, h0]
    omega

/-! ### Variable-length integer round-trip (forward direction) -/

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

private theorem varint_decode_encode (v : Varint) (rest : Bytes) :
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

private theorem longFirstByte_bits (typeBits pnLength : Nat)
    (htb : typeBits ≤ 2) (h1 : 1 ≤ pnLength) (h4 : pnLength ≤ 4) :
    let v := 0xC0 + typeBits * 16 + (pnLength - 1)
    v < 256
      ∧ (Varint.byteOf v).toNat / 64 % 2 = 1
      ∧ (Varint.byteOf v).toNat / 128 % 2 = 1
      ∧ (Varint.byteOf v).toNat / 4 % 4 = 0
      ∧ (Varint.byteOf v).toNat / 16 % 4 = typeBits
      ∧ (Varint.byteOf v).toNat % 4 + 1 = pnLength := by
  dsimp only
  have hv : 0xC0 + typeBits * 16 + (pnLength - 1) < 256 := by omega
  have hb := byteOf_toNat_lt _ hv
  refine ⟨hv, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hb] <;> omega

private theorem retryFirstByte_bits :
    let v := 0xF0
    (Varint.byteOf v).toNat / 64 % 2 = 1
      ∧ (Varint.byteOf v).toNat / 128 % 2 = 1
      ∧ (Varint.byteOf v).toNat / 4 % 4 = 0
      ∧ (Varint.byteOf v).toNat / 16 % 4 = 3 := by
  dsimp only
  have hb : (Varint.byteOf 0xF0).toNat = 240 := by
    rw [byteOf_toNat_lt _ (by decide)]
  rw [hb]
  decide

private theorem shortFirstByte_bits (spin keyPhase : Bool) (pnLength : Nat)
    (h1 : 1 ≤ pnLength) (h4 : pnLength ≤ 4) :
    let v := 0x40 + (if spin then 32 else 0) + (if keyPhase then 4 else 0)
      + (pnLength - 1)
    (Varint.byteOf v).toNat / 64 % 2 = 1
      ∧ (Varint.byteOf v).toNat / 128 % 2 = 0
      ∧ (Varint.byteOf v).toNat / 8 % 4 = 0
      ∧ ((Varint.byteOf v).toNat / 32 % 2 == 1) = spin
      ∧ ((Varint.byteOf v).toNat / 4 % 2 == 1) = keyPhase
      ∧ (Varint.byteOf v).toNat % 4 + 1 = pnLength := by
  dsimp only
  have hv : 0x40 + (if spin then 32 else 0) + (if keyPhase then 4 else 0)
      + (pnLength - 1) < 256 := by
    cases spin <;> cases keyPhase <;> simp <;> omega
  have hb := byteOf_toNat_lt _ hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hb]
  all_goals (cases spin <;> cases keyPhase <;> simp <;> omega)

theorem decodeLongHeader_sound (bs : Bytes) (h : LongHeader) (body rest : Bytes)
    (hd : decodeLongHeader bs = .ok (h, body, rest)) :
    h.pnLength ≤ h.payloadLength
      ∧ body.length = h.payloadLength - h.pnLength := by
  simp only [decodeLongHeader] at hd
  split at hd <;> try cases hd
  split at hd <;> try cases hd
  assumption

theorem decodeShortHeader_encode (h : ShortHeader) (payload bs : Bytes)
    (henc : encodeShortHeader h payload = .ok bs) :
    decodeShortHeader h.dcid.length bs = .ok (h, payload) := by
  rcases h with ⟨dcid, spin, keyPhase, pnLength, pn⟩
  simp only [encodeShortHeader] at henc
  split at henc <;> try cases henc
  rename_i hcid
  split at henc <;> try cases henc
  rename_i hpnrange
  split at henc <;> try cases henc
  rename_i hpnfit
  have hcidle : dcid.length ≤ 20 := by omega
  have hnotcid : ¬ dcid.length > 20 := by omega
  have hpn : 1 ≤ pnLength ∧ pnLength ≤ 4 := by
    have h := hpnrange
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
    omega
  have hpngt : ¬ pn ≥ 2 ^ (8 * pnLength) := hpnfit
  have hfit : pn < 2 ^ (8 * pnLength) := by omega
  have hbits := shortFirstByte_bits spin keyPhase pnLength hpn.1 hpn.2
  rcases hbits with ⟨hfix, hform, hres, hspin, hkp, hpnlen⟩
  simp [decodeShortHeader, hnotcid, hfix, hform, hres, hspin, hkp, hpnlen,
    splitBytesAt_append, decodePnBytes_encode pn pnLength payload hpn hfit]

theorem decodeLongHeader_encode (h : LongHeader) (body bs : Bytes)
    (henc : encodeLongHeader h body = .ok bs) :
    decodeLongHeader bs = .ok (h, body, []) := by
  rcases h with ⟨ht, hv, hdcid, hscid, htok, htag, hpnl, hpn, hpl⟩
  cases ht
  · simp only [encodeLongHeader] at henc
    split at henc <;> try contradiction
    rename_i hver
    split at henc <;> try contradiction
    rename_i hcids
    simp only [encodeInitialLong] at henc
    split at henc <;> try contradiction
    rename_i hpnrange
    split at henc <;> try contradiction
    rename_i htagz
    split at henc <;> try contradiction
    rename_i hpnfitN
    split at henc <;> try contradiction
    rename_i hlenEqN
    split at henc <;> try contradiction
    rename_i hlen62
    split at henc <;> try contradiction
    rename_i htok62
    cases henc
    have hv1 : hv = 1 := by simpa using hver
    have hcidle : hdcid.length ≤ 20 ∧ hscid.length ≤ 20 := by
      have h := hcids
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
      omega
    have hpnRange : 1 ≤ hpnl ∧ hpnl ≤ 4 := by
      have h := hpnrange
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
      omega
    have htagNil : htag = [] := by
      have h0 : htag.length = 0 := by simpa using htagz
      cases htag with
      | nil => rfl
      | cons _ _ => simp at h0
    have hfit : hpn < 2 ^ (8 * hpnl) := by
      have h := hpnfitN
      omega
    have hplEq : hpl = hpnl + body.length := by simpa using hlenEqN
    have hnotD : ¬ hdcid.length > 20 := by omega
    have hnotS : ¬ hscid.length > 20 := by omega
    have hdlen : (Varint.byteOf hdcid.length).toNat = hdcid.length :=
      byteOf_toNat_lt _ (by omega)
    have hslen : (Varint.byteOf hscid.length).toNat = hscid.length :=
      byteOf_toNat_lt _ (by omega)
    have hguard1 : hpnl ≤ hpl := by omega
    have hguard2 : body.length = hpl - hpnl := by omega
    have hpnEq : (encodePnBytes hpn hpnl).length = hpnl :=
      encodePnBytes_length hpn hpnl hpnRange
    have hpn_split : splitBytesAt hpnl (encodePnBytes hpn hpnl ++ body)
        = some (encodePnBytes hpn hpnl, body) := by
      simpa [hpnEq] using splitBytesAt_append (encodePnBytes hpn hpnl) body
    have hlen_split : splitBytesAt hpl (encodePnBytes hpn hpnl ++ body)
        = some (encodePnBytes hpn hpnl ++ body, []) := by
      have hlength : (encodePnBytes hpn hpnl ++ body).length = hpl := by
        rw [List.length_append, hpnEq]
        omega
      rw [← hlength]
      simpa using splitBytesAt_append (encodePnBytes hpn hpnl ++ body) []
    have hpn_dec : decodePnBytes hpnl (encodePnBytes hpn hpnl) = some (hpn, []) := by
      simpa using decodePnBytes_encode hpn hpnl [] hpnRange hfit
    have hinitEq : (LongHeaderType.initial == LongHeaderType.initial) = true := by
      decide
    have hnotlt : ¬ hpl < hpnl := by omega
    have hbits := longFirstByte_bits 0 hpnl (by decide) hpnRange.1 hpnRange.2
    rcases hbits with ⟨_, hfix, hform, hres, htypebits, hpnlen⟩
    rw [hv1, htagNil]
    simp [decodeLongHeader, decodeLongHeaderRaw, assembleNonRetry,
      version1Bytes, initialTokenField, packetLengthField, longTypeBits,
      hfix, hform, hres, htypebits, hpnlen, hinitEq, hnotlt,
      hnotD, hnotS, hdlen, hslen, hlen_split, hpn_split, hpn_dec,
      varint_decode_encode, splitBytesAt_append, hguard1, hguard2]
  · simp only [encodeLongHeader] at henc
    split at henc <;> try contradiction
    rename_i hver
    split at henc <;> try contradiction
    rename_i hcids
    simp only [encodeNonInitialLong] at henc
    split at henc <;> try contradiction
    rename_i hpnrange
    split at henc <;> try contradiction
    rename_i htagz
    split at henc <;> try contradiction
    rename_i htokeq
    split at henc <;> try contradiction
    rename_i hpnfitN
    split at henc <;> try contradiction
    rename_i hlenEqN
    split at henc <;> try contradiction
    rename_i hlen62
    cases henc
    have hv1 : hv = 1 := by simpa using hver
    have hcidle : hdcid.length ≤ 20 ∧ hscid.length ≤ 20 := by
      have h := hcids
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
      omega
    have hpnRange : 1 ≤ hpnl ∧ hpnl ≤ 4 := by
      have h := hpnrange
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
      omega
    have htagNil : htag = [] := by
      have h0 : htag.length = 0 := by simpa using htagz
      cases htag with
      | nil => rfl
      | cons _ _ => simp at h0
    have htokNil : htok = [] := by
      have h0 : htok.length = 0 := by simpa using htokeq
      cases htok with
      | nil => rfl
      | cons _ _ => simp at h0
    have hfit : hpn < 2 ^ (8 * hpnl) := by
      have h := hpnfitN
      omega
    have hplEq : hpl = hpnl + body.length := by simpa using hlenEqN
    have hnotD : ¬ hdcid.length > 20 := by omega
    have hnotS : ¬ hscid.length > 20 := by omega
    have hdlen : (Varint.byteOf hdcid.length).toNat = hdcid.length :=
      byteOf_toNat_lt _ (by omega)
    have hslen : (Varint.byteOf hscid.length).toNat = hscid.length :=
      byteOf_toNat_lt _ (by omega)
    have hguard1 : hpnl ≤ hpl := by omega
    have hguard2 : body.length = hpl - hpnl := by omega
    have hpnEq : (encodePnBytes hpn hpnl).length = hpnl :=
      encodePnBytes_length hpn hpnl hpnRange
    have hpn_split : splitBytesAt hpnl (encodePnBytes hpn hpnl ++ body)
        = some (encodePnBytes hpn hpnl, body) := by
      simpa [hpnEq] using splitBytesAt_append (encodePnBytes hpn hpnl) body
    have hlen_split : splitBytesAt hpl (encodePnBytes hpn hpnl ++ body)
        = some (encodePnBytes hpn hpnl ++ body, []) := by
      have hlength : (encodePnBytes hpn hpnl ++ body).length = hpl := by
        rw [List.length_append, hpnEq]
        omega
      rw [← hlength]
      simpa using splitBytesAt_append (encodePnBytes hpn hpnl ++ body) []
    have hpn_dec : decodePnBytes hpnl (encodePnBytes hpn hpnl) = some (hpn, []) := by
      simpa using decodePnBytes_encode hpn hpnl [] hpnRange hfit
    have hnotInit : (LongHeaderType.zeroRtt == LongHeaderType.initial) = false := by
      decide
    have hnotlt : ¬ hpl < hpnl := by omega
    have hbits := longFirstByte_bits 1 hpnl (by decide) hpnRange.1 hpnRange.2
    rcases hbits with ⟨_, hfix, hform, hres, htypebits, hpnlen⟩
    rw [hv1, htagNil, htokNil]
    simp [decodeLongHeader, decodeLongHeaderRaw, assembleNonRetry,
      version1Bytes, packetLengthField, longTypeBits,
      hfix, hform, hres, htypebits, hpnlen, hnotInit, hnotlt,
      hnotD, hnotS, hdlen, hslen, hlen_split, hpn_split, hpn_dec,
      varint_decode_encode, splitBytesAt_append, hguard1, hguard2]
  · simp only [encodeLongHeader] at henc
    split at henc <;> try contradiction
    rename_i hver
    split at henc <;> try contradiction
    rename_i hcids
    simp only [encodeNonInitialLong] at henc
    split at henc <;> try contradiction
    rename_i hpnrange
    split at henc <;> try contradiction
    rename_i htagz
    split at henc <;> try contradiction
    rename_i htokeq
    split at henc <;> try contradiction
    rename_i hpnfitN
    split at henc <;> try contradiction
    rename_i hlenEqN
    split at henc <;> try contradiction
    rename_i hlen62
    cases henc
    have hv1 : hv = 1 := by simpa using hver
    have hcidle : hdcid.length ≤ 20 ∧ hscid.length ≤ 20 := by
      have h := hcids
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
      omega
    have hpnRange : 1 ≤ hpnl ∧ hpnl ≤ 4 := by
      have h := hpnrange
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
      omega
    have htagNil : htag = [] := by
      have h0 : htag.length = 0 := by simpa using htagz
      cases htag with
      | nil => rfl
      | cons _ _ => simp at h0
    have htokNil : htok = [] := by
      have h0 : htok.length = 0 := by simpa using htokeq
      cases htok with
      | nil => rfl
      | cons _ _ => simp at h0
    have hfit : hpn < 2 ^ (8 * hpnl) := by
      have h := hpnfitN
      omega
    have hplEq : hpl = hpnl + body.length := by simpa using hlenEqN
    have hnotD : ¬ hdcid.length > 20 := by omega
    have hnotS : ¬ hscid.length > 20 := by omega
    have hdlen : (Varint.byteOf hdcid.length).toNat = hdcid.length :=
      byteOf_toNat_lt _ (by omega)
    have hslen : (Varint.byteOf hscid.length).toNat = hscid.length :=
      byteOf_toNat_lt _ (by omega)
    have hguard1 : hpnl ≤ hpl := by omega
    have hguard2 : body.length = hpl - hpnl := by omega
    have hpnEq : (encodePnBytes hpn hpnl).length = hpnl :=
      encodePnBytes_length hpn hpnl hpnRange
    have hpn_split : splitBytesAt hpnl (encodePnBytes hpn hpnl ++ body)
        = some (encodePnBytes hpn hpnl, body) := by
      simpa [hpnEq] using splitBytesAt_append (encodePnBytes hpn hpnl) body
    have hlen_split : splitBytesAt hpl (encodePnBytes hpn hpnl ++ body)
        = some (encodePnBytes hpn hpnl ++ body, []) := by
      have hlength : (encodePnBytes hpn hpnl ++ body).length = hpl := by
        rw [List.length_append, hpnEq]
        omega
      rw [← hlength]
      simpa using splitBytesAt_append (encodePnBytes hpn hpnl ++ body) []
    have hpn_dec : decodePnBytes hpnl (encodePnBytes hpn hpnl) = some (hpn, []) := by
      simpa using decodePnBytes_encode hpn hpnl [] hpnRange hfit
    have hnotInit : (LongHeaderType.handshake == LongHeaderType.initial) = false := by
      decide
    have hnotlt : ¬ hpl < hpnl := by omega
    have hbits := longFirstByte_bits 2 hpnl (by decide) hpnRange.1 hpnRange.2
    rcases hbits with ⟨_, hfix, hform, hres, htypebits, hpnlen⟩
    rw [hv1, htagNil, htokNil]
    simp [decodeLongHeader, decodeLongHeaderRaw, assembleNonRetry,
      version1Bytes, packetLengthField, longTypeBits,
      hfix, hform, hres, htypebits, hpnlen, hnotInit, hnotlt,
      hnotD, hnotS, hdlen, hslen, hlen_split, hpn_split, hpn_dec,
      varint_decode_encode, splitBytesAt_append, hguard1, hguard2]
  · simp only [encodeLongHeader] at henc
    split at henc <;> try contradiction
    rename_i hver
    split at henc <;> try contradiction
    rename_i hcids
    simp only [encodeRetryLong] at henc
    split at henc <;> try contradiction
    rename_i hpnlz
    split at henc <;> try contradiction
    rename_i hpnz
    split at henc <;> try contradiction
    rename_i hplz
    split at henc <;> try contradiction
    rename_i hbodyz
    split at henc <;> try contradiction
    rename_i htaglen
    cases henc
    have hv1 : hv = 1 := by simpa using hver
    have hcidle : hdcid.length ≤ 20 ∧ hscid.length ≤ 20 := by
      have h := hcids
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
      omega
    have hp1 : hpnl = 0 := by simpa using hpnlz
    have hp2 : hpn = 0 := by simpa using hpnz
    have hp3 : hpl = 0 := by simpa using hplz
    have hb0 : body.length = 0 := by simpa using hbodyz
    have htg : htag.length = 16 := by simpa using htaglen
    have hnotshort : ¬ List.length htok + 16 < 16 := by omega
    have hbodyNil : body = [] := by
      cases body with
      | nil => rfl
      | cons _ _ => simp at hb0
    subst hbodyNil
    have hnotD : ¬ hdcid.length > 20 := by omega
    have hnotS : ¬ hscid.length > 20 := by omega
    have hdlen : (Varint.byteOf hdcid.length).toNat = hdcid.length :=
      byteOf_toNat_lt _ (by omega)
    have hslen : (Varint.byteOf hscid.length).toNat = hscid.length :=
      byteOf_toNat_lt _ (by omega)
    have hbits := retryFirstByte_bits
    rcases hbits with ⟨hfix, hform, hres, htype⟩
    rw [hv1, hp1, hp2, hp3]
    simp [decodeLongHeader, decodeLongHeaderRaw, assembleRetry, version1Bytes,
      hfix, hform, hres, htype, hnotD, hnotS, hdlen, hslen,
      splitBytesAt_append, List.length_append, htg, hnotshort]

private def witnessLongHeader : LongHeader :=
  { headerType := .initial, version := 1, dcid := [], scid := [],
    token := [], integrityTag := [], pnLength := 1, packetNumber := 1,
    payloadLength := 1 }

private def witnessShortHeader : ShortHeader :=
  { dcid := [], spin := false, keyPhase := false, pnLength := 1,
    packetNumber := 0 }

example :
    encodeLongHeader witnessLongHeader [] =
        .ok [0xC0, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0x01]
      ∧ decodeLongHeader [0xC0, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0x01] =
        .ok (witnessLongHeader, [], []) := by
  constructor <;> rfl

example :
    encodeShortHeader witnessShortHeader [] = .ok [0x40, 0x00]
      ∧ decodeShortHeader 0 [0x40, 0x00] = .ok (witnessShortHeader, []) := by
  constructor <;> rfl

#print axioms decodeLongHeader_encode
#print axioms decodeLongHeader_sound
#print axioms decodeShortHeader_encode

end Quic
