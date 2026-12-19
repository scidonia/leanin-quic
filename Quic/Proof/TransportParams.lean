import Quic.TransportParams

set_option maxHeartbeats 1000000

/-!
# Transport parameter codec round-trip theorem

`decodeTransportParameters_encode` states that every transport parameter set accepted by
`encodeTransportParameters` decodes back to the identical typed record. The encoder emits known
present parameters in ascending parameter-ID order with canonical varint lengths; the total
decoder checks duplicate IDs, fixed lengths and connection-ID lengths and skips well-formed unknown
parameters. The `preferred_address` invariants characterize structural validity including the
16-byte stateless reset token, the token refusal through `preferredAddressError`, exact
round-trip of valid preferred addresses, exact decoder characterization, and malformed-token
rejection.
-/

namespace Quic

private theorem byteOf_toNat (n : Nat) : (Varint.byteOf n).toNat = n % 256 := by
  simp [Varint.byteOf, UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]

private theorem byteOf_toNat_lt (n : Nat) (h : n < 256) : (Varint.byteOf n).toNat = n := by
  rw [byteOf_toNat, Nat.mod_eq_of_lt h]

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

private theorem mk_varint_eq (v : Varint) (h : v.value < 2 ^ 62) :
    (⟨v.value, h⟩ : Varint) = v :=
  Varint.ext_value rfl

private theorem varint_decode_encode (v : Varint) (rest : Bytes) :
    Varint.decode (Varint.encode v ++ rest) = .ok (v, rest) := by
  have hv := v.isLt
  by_cases h1 : v.value < 2 ^ 6
  · have henc : Varint.encode v = Varint.encode1 v.value := by
      simp [Varint.encode, h1]
    rw [henc]
    simpa [mk_varint_eq v hv] using decode_encode1 v.value h1 rest
  · by_cases h2 : v.value < 2 ^ 14
    · have henc : Varint.encode v = Varint.encode2 v.value := by
        simp [Varint.encode, h1, h2]
      rw [henc]
      simpa [mk_varint_eq v hv] using decode_encode2 v.value (by omega) h2 rest
    · by_cases h4 : v.value < 2 ^ 30
      · have henc : Varint.encode v = Varint.encode4 v.value := by
          simp [Varint.encode, h1, h2, h4]
        rw [henc]
        simpa [mk_varint_eq v hv] using decode_encode4 v.value (by omega) h4 rest
      · have henc : Varint.encode v = Varint.encode8 v.value := by
          simp [Varint.encode, h1, h2, h4]
        rw [henc]
        simpa [mk_varint_eq v hv] using decode_encode8 v.value (by omega) hv rest

private theorem varint_decode_encode_nil (v : Varint) :
    Varint.decode (Varint.encode v) = .ok (v, []) := by
  simpa using varint_decode_encode v []

private theorem encode_length_pos (v : Varint) : 1 ≤ (Varint.encode v).length := by
  by_cases h1 : v.value < 2 ^ 6
  · simp [Varint.encode, h1, Varint.encode1]
  · by_cases h2 : v.value < 2 ^ 14
    · simp [Varint.encode, h1, h2, Varint.encode2]
    · by_cases h3 : v.value < 2 ^ 30
      · simp [Varint.encode, h1, h2, h3, Varint.encode4]
      · simp [Varint.encode, h1, h2, h3, Varint.encode8]

private theorem encode_ne_nil (v : Varint) : Varint.encode v ≠ [] := by
  intro h
  have := encode_length_pos v
  rw [h] at this
  simp at this

private theorem splitParamBytes_append (a b : Bytes) :
    splitParamBytes a.length (a ++ b) = some (a, b) := by
  simp [splitParamBytes, Nat.le_add_right]

private theorem splitParamExact_append (a b : Bytes) :
    splitParamExact a.length (a ++ b) = .ok (a, b) := by
  simp [splitParamExact, splitParamBytes_append]

private theorem splitParamExact_self (a : Bytes) :
    splitParamExact a.length a = .ok (a, []) := by
  simpa using splitParamExact_append a []

private theorem splitParamExact_eq_ok_iff (n : Nat) (bs a b : Bytes) :
    splitParamExact n bs = .ok (a, b) ↔
      n ≤ bs.length ∧ a = bs.take n ∧ b = bs.drop n := by
  unfold splitParamExact splitParamBytes
  by_cases h : n ≤ bs.length
  · rw [ite_eq_left h]
    change Except.ok (bs.take n, bs.drop n) = Except.ok (a, b) ↔
      n ≤ bs.length ∧ a = bs.take n ∧ b = bs.drop n
    constructor
    · intro hh
      injection hh with hh'
      injection hh' with htake hdrop
      exact ⟨h, htake.symm, hdrop.symm⟩
    · rintro ⟨_, htake, hdrop⟩
      rw [htake, hdrop]
  · rw [ite_eq_right h]
    simp [h]

private theorem splitParamExact_ok_decomp {n : Nat} {bs a b : Bytes}
    (h : splitParamExact n bs = .ok (a, b)) :
    bs = a ++ b ∧ a.length = n := by
  have hh := (splitParamExact_eq_ok_iff n bs a b).mp h
  rcases hh with ⟨hle, ha, hb⟩
  constructor
  · rw [ha, hb, List.take_append_drop]
  · rw [ha, List.length_take, Nat.min_eq_left hle]

private theorem encodeRawList_length_le (entries : List (Varint × Bytes)) (bs : Bytes)
    (h : encodeRawList entries = .ok bs) : entries.length ≤ bs.length := by
  induction entries generalizing bs with
  | nil =>
      simp [encodeRawList] at h
      cases h
      simp
  | cons p rest ih =>
      rcases p with ⟨id, val⟩
      unfold encodeRawList at h
      by_cases hlen : val.length < 2 ^ 62
      · simp only [hlen, ↓reduceDIte] at h
        cases hrest : encodeRawList rest with
        | error e =>
            rw [hrest] at h
            simp at h
        | ok tail =>
            rw [hrest] at h
            simp only [Except.ok.injEq] at h
            subst h
            have ihle := ih tail hrest
            have hid := encode_length_pos id
            have hlenpos := encode_length_pos ⟨val.length, hlen⟩
            simp only [List.length_cons, List.length_append]
            omega
      · simp [hlen] at h

private theorem decodeRawListFuel_step (fuel : Nat) (id len : Varint) (val tail : Bytes)
    (hlen : len.value = val.length) (tailEntries : List (Varint × Bytes))
    (hrest : decodeRawListFuel fuel tail = .ok tailEntries) :
    decodeRawListFuel (fuel + 1)
        (Varint.encode id ++ (Varint.encode len ++ (val ++ tail))) =
      .ok ((id, val) :: tailEntries) := by
  match hid : Varint.encode id with
  | [] => exact absurd hid (encode_ne_nil id)
  | b :: bs' =>
      have hcons : Varint.encode id ++ (Varint.encode len ++ (val ++ tail)) =
          b :: (bs' ++ (Varint.encode len ++ (val ++ tail))) := by
        calc
          Varint.encode id ++ (Varint.encode len ++ (val ++ tail))
              = (b :: bs') ++ (Varint.encode len ++ (val ++ tail)) := by rw [hid]
          _ = b :: (bs' ++ (Varint.encode len ++ (val ++ tail))) := rfl
      have hdec1 : Varint.decode (b :: (bs' ++ (Varint.encode len ++ (val ++ tail)))) =
          .ok (id, Varint.encode len ++ (val ++ tail)) := by
        rw [← hcons]
        exact varint_decode_encode id _
      change decodeRawListFuel (fuel + 1)
        (b :: (bs' ++ (Varint.encode len ++ (val ++ tail)))) =
        .ok ((id, val) :: tailEntries)
      simp only [decodeRawListFuel, hdec1, varint_decode_encode, hlen,
        splitParamExact_append, hrest]

private theorem decodeRawListFuel_encode (entries : List (Varint × Bytes)) :
    ∀ (bs : Bytes) (fuel : Nat),
      encodeRawList entries = .ok bs →
      entries.length < fuel →
      decodeRawListFuel fuel bs = .ok entries := by
  induction entries with
  | nil =>
      intro bs fuel h _
      simp [encodeRawList] at h
      cases h
      cases fuel <;> simp [decodeRawListFuel]
  | cons p rest ih =>
      rcases p with ⟨id, val⟩
      intro bs fuel h hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ f =>
          unfold encodeRawList at h
          by_cases hlen : val.length < 2 ^ 62
          · simp only [hlen, ↓reduceDIte] at h
            cases hrest : encodeRawList rest with
            | error e =>
                rw [hrest] at h
                simp at h
            | ok tail =>
                rw [hrest] at h
                simp only [Except.ok.injEq] at h
                subst h
                have hrestlt : rest.length < f := by
                  simp only [List.length_cons] at hfuel
                  omega
                have htail := ih tail f hrest hrestlt
                exact decodeRawListFuel_step f id ⟨val.length, hlen⟩ val tail rfl rest htail
          · simp [hlen] at h

private theorem decodeRawList_encodeRawList (entries : List (Varint × Bytes)) (bs : Bytes)
    (henc : encodeRawList entries = .ok bs) :
    decodeRawList bs = .ok entries := by
  have hlen : entries.length < bs.length + 1 := by
    have := encodeRawList_length_le entries bs henc
    omega
  exact decodeRawListFuel_encode entries bs (bs.length + 1) henc hlen

private theorem validCid_eq_true {o : Option Bytes} :
    validCid o = true ↔ ∀ cid, o = some cid → cid.length ≤ 20 := by
  cases o with
  | none => simp [validCid]
  | some cid => simp [validCid]

private theorem validToken_eq_true {o : Option Bytes} :
    validToken o = true ↔ ∀ tok, o = some tok → tok.length = 16 := by
  cases o with
  | none => simp [validToken]
  | some tok => simp [validToken]

private theorem validPreferredAddress_eq_true {pa : PreferredAddress} :
    validPreferredAddress pa = true ↔
      pa.ipv4.length = 4 ∧ pa.ipv6.length = 16 ∧
      pa.ipv4Port < 65536 ∧ pa.ipv6Port < 65536 ∧
      1 ≤ pa.connectionId.length ∧ pa.connectionId.length ≤ 20 ∧
      pa.statelessResetToken.length = 16 := by
  simp [validPreferredAddress, Bool.and_eq_true, and_assoc]

private theorem validPreferredAddressOpt_eq_true {o : Option PreferredAddress} :
    validPreferredAddressOpt o = true ↔
      ∀ pa, o = some pa → validPreferredAddress pa = true := by
  cases o with
  | none => simp [validPreferredAddressOpt]
  | some pa => simp [validPreferredAddressOpt]

private theorem structurallyValid_eq_true {tp : TransportParameters} :
    structurallyValid tp = true ↔
      validCid tp.originalDestinationConnectionId = true
        ∧ validToken tp.statelessResetToken = true
        ∧ validPreferredAddressOpt tp.preferredAddress = true
        ∧ validCid tp.initialSourceConnectionId = true
        ∧ validCid tp.retrySourceConnectionId = true := by
  simp [structurallyValid, Bool.and_eq_true, and_assoc]

private theorem paramBlocks_nodup (tp : TransportParameters) :
    ((paramBlocks tp).map Prod.fst).Nodup := by
  simp [paramBlocks]

private theorem lookupRaw_encodeBlocks_none (id : Nat) :
    ∀ (blocks : List (Varint × Option Bytes)),
      (∀ p ∈ blocks, p.1.value ≠ id) →
      lookupRaw id (encodeBlocks blocks) = none := by
  intro blocks
  induction blocks with
  | nil => intro _; simp [encodeBlocks, lookupRaw]
  | cons blk rest ih =>
      rcases blk with ⟨pid, v?⟩
      intro h
      have hpid : pid.value ≠ id := h (pid, v?) (by simp)
      have hrest : ∀ p ∈ rest, p.1.value ≠ id := fun p hp => h p (by simp [hp])
      cases v? with
      | none =>
          simp [encodeBlocks, ih hrest]
      | some v =>
          simp [encodeBlocks, lookupRaw, hpid, ih hrest]

private theorem lookupRaw_encodeBlocks (id : Nat) :
    ∀ (blocks : List (Varint × Option Bytes)),
      (blocks.map Prod.fst).Nodup →
      lookupRaw id (encodeBlocks blocks) = lookupBlocks id blocks := by
  intro blocks
  induction blocks with
  | nil => intro _; simp [encodeBlocks, lookupRaw, lookupBlocks]
  | cons blk rest ih =>
      rcases blk with ⟨pid, v?⟩
      intro hnodup
      have hnodup' := List.nodup_cons.mp hnodup
      have hmem : pid ∉ rest.map Prod.fst := hnodup'.1
      have hrestnodup : (rest.map Prod.fst).Nodup := hnodup'.2
      cases v? with
      | none =>
          by_cases hid : pid.value = id
          · have hnone : lookupRaw id (encodeBlocks rest) = none := by
              apply lookupRaw_encodeBlocks_none
              intro p hp hval
              have hpeq : p.1 = pid := Varint.ext_value (hval.trans hid.symm)
              have hmem' : p.1 ∈ rest.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
              exact hmem (hpeq ▸ hmem')
            simp [encodeBlocks, lookupBlocks, hid, hnone]
          · simp [encodeBlocks, lookupBlocks, hid, ih hrestnodup]
      | some v =>
          by_cases hid : pid.value = id
          · simp [encodeBlocks, lookupRaw, lookupBlocks, hid]
          · simp [encodeBlocks, lookupRaw, lookupBlocks, hid, ih hrestnodup]

private theorem checkRawDistinct_encodeBlocks (blocks : List (Varint × Option Bytes))
    (seen : List Nat)
    (hseen : ∀ p ∈ blocks, p.1.value ∉ seen)
    (hnodup : (blocks.map Prod.fst).Nodup) :
    checkRawDistinct seen (encodeBlocks blocks) = .ok () := by
  induction blocks generalizing seen with
  | nil => simp [encodeBlocks, checkRawDistinct]
  | cons blk rest ih =>
      rcases blk with ⟨pid, v?⟩
      have hnodup' := List.nodup_cons.mp hnodup
      have hmem : pid ∉ rest.map Prod.fst := hnodup'.1
      have hrestnodup : (rest.map Prod.fst).Nodup := hnodup'.2
      have hpid : pid.value ∉ seen := hseen (pid, v?) (by simp)
      have hrestseen : ∀ p ∈ rest, p.1.value ∉ pid.value :: seen := by
        intro p hp hmem'
        simp only [List.mem_cons] at hmem'
        cases hmem' with
        | inl hval =>
            have hpeq : p.1 = pid := Varint.ext_value hval
            have hmem'' : p.1 ∈ rest.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
            exact hmem (hpeq ▸ hmem'')
        | inr hin =>
            exact hseen p (by simp [hp]) hin
      cases v? with
      | none =>
          simp only [encodeBlocks]
          exact ih seen (fun p hp => hseen p (by simp [hp])) hrestnodup
      | some v =>
          simp only [encodeBlocks, List.singleton_append, checkRawDistinct]
          simp only [hpid, ite_false]
          exact ih (pid.value :: seen) hrestseen hrestnodup

private theorem lookup_toRaw (tp : TransportParameters) (id : Nat) :
    lookupRaw id (toRaw tp) = lookupBlocks id (paramBlocks tp) :=
  lookupRaw_encodeBlocks id (paramBlocks tp) (paramBlocks_nodup tp)

private theorem parseCidOpt_eq_ok {o : Option Bytes}
    (h : ∀ cid, o = some cid → cid.length ≤ 20) :
    parseCidOpt o = .ok o := by
  cases o with
  | none => rfl
  | some cid => simp [parseCidOpt, h cid rfl]

private theorem parseVarintOpt_map_eq_ok (o : Option Varint) :
    parseVarintOpt (o.map Varint.encode) = .ok o := by
  cases o with
  | none => rfl
  | some v => simp [parseVarintOpt, decodeVarintExact, varint_decode_encode_nil]

private theorem parseTokenOpt_eq_ok {o : Option Bytes}
    (h : ∀ tok, o = some tok → tok.length = 16) :
    parseTokenOpt o = .ok o := by
  cases o with
  | none => rfl
  | some tok => simp [parseTokenOpt, h tok rfl]

private theorem parseDisableMigration_block (b : Bool) :
    parseDisableMigration (if b then some [] else none) = .ok b := by
  cases b <;> rfl

private theorem u16OfBytes_u16Bytes (n : Nat) (h : n < 65536) :
    u16OfBytes (u16Bytes n) = n := by
  have hhi : (Varint.byteOf (n / 256)).toNat = n / 256 :=
    byteOf_toNat_lt _ (by omega)
  have hlo : (Varint.byteOf (n % 256)).toNat = n % 256 :=
    byteOf_toNat_lt _ (Nat.mod_lt _ (by decide))
  have hdiv := Nat.div_add_mod n 256
  simp only [u16OfBytes, u16Bytes, hhi, hlo]
  omega

private theorem byteOf_toNat_self (a : UInt8) : Varint.byteOf a.toNat = a := by
  apply UInt8.toNat_inj.mp
  exact byteOf_toNat_lt a.toNat (UInt8.toNat_lt a)

private theorem u16Bytes_u16OfBytes (p : Bytes) (hp : p.length = 2) :
    u16Bytes (u16OfBytes p) = p := by
  cases p with
  | nil => simp at hp
  | cons hi rest =>
      cases rest with
      | nil => simp at hp
      | cons lo rest2 =>
          cases rest2 with
          | nil =>
              have hhi : hi.toNat < 256 := UInt8.toNat_lt hi
              have hlo : lo.toNat < 256 := UInt8.toNat_lt lo
              have hdiv : (hi.toNat * 256 + lo.toNat) / 256 = hi.toNat := by omega
              have hmod : (hi.toNat * 256 + lo.toNat) % 256 = lo.toNat := by omega
              simp [u16Bytes, u16OfBytes, hdiv, hmod, byteOf_toNat_self]
          | cons _ _ => simp at hp

private theorem u16OfBytes_lt (p : Bytes) (hp : p.length = 2) :
    u16OfBytes p < 65536 := by
  cases p with
  | nil => simp at hp
  | cons hi rest =>
      cases rest with
      | nil => simp at hp
      | cons lo rest2 =>
          cases rest2 with
          | nil =>
              simp [u16OfBytes]
              have hhi : hi.toNat < 256 := UInt8.toNat_lt hi
              have hlo : lo.toNat < 256 := UInt8.toNat_lt lo
              omega
          | cons _ _ => simp at hp

private theorem decodePreferredAddressBytes_bytes_prefix (pa : PreferredAddress)
    (hipv4 : pa.ipv4.length = 4) (hipv6 : pa.ipv6.length = 16)
    (hport4 : pa.ipv4Port < 65536) (hport6 : pa.ipv6Port < 65536)
    (hcid1 : 1 ≤ pa.connectionId.length) (hcid20 : pa.connectionId.length ≤ 20) :
    decodePreferredAddressBytes (preferredAddressBytes pa) =
      match splitParamExact 16 pa.statelessResetToken with
      | .error _ => .error .invalidLength
      | .ok (tok, r6) =>
          match r6 with
          | [] =>
              .ok { ipv4 := pa.ipv4
                    ipv4Port := pa.ipv4Port
                    ipv6 := pa.ipv6
                    ipv6Port := pa.ipv6Port
                    connectionId := pa.connectionId
                    statelessResetToken := tok }
          | _ :: _ => .error .invalidLength := by
  have hcidlen : pa.connectionId.length < 256 := by omega
  have hbyte : (Varint.byteOf pa.connectionId.length).toNat = pa.connectionId.length :=
    byteOf_toNat_lt _ hcidlen
  have hport4dec : u16OfBytes (u16Bytes pa.ipv4Port) = pa.ipv4Port :=
    u16OfBytes_u16Bytes pa.ipv4Port hport4
  have hport6dec : u16OfBytes (u16Bytes pa.ipv6Port) = pa.ipv6Port :=
    u16OfBytes_u16Bytes pa.ipv6Port hport6
  have hsplit4 : splitParamExact 4
      (pa.ipv4 ++ (u16Bytes pa.ipv4Port ++ (pa.ipv6 ++ (u16Bytes pa.ipv6Port
        ++ ([Varint.byteOf pa.connectionId.length]
          ++ (pa.connectionId ++ pa.statelessResetToken)))))) =
      .ok (pa.ipv4, u16Bytes pa.ipv4Port ++ (pa.ipv6 ++ (u16Bytes pa.ipv6Port
        ++ ([Varint.byteOf pa.connectionId.length]
          ++ (pa.connectionId ++ pa.statelessResetToken))))) := by
    rw [← hipv4]
    exact splitParamExact_append _ _
  simp only [decodePreferredAddressBytes, preferredAddressBytes, hsplit4]
  have hsplit2 : splitParamExact 2
      (u16Bytes pa.ipv4Port ++ (pa.ipv6 ++ (u16Bytes pa.ipv6Port
        ++ ([Varint.byteOf pa.connectionId.length]
          ++ (pa.connectionId ++ pa.statelessResetToken))))) =
      .ok (u16Bytes pa.ipv4Port, pa.ipv6 ++ (u16Bytes pa.ipv6Port
        ++ ([Varint.byteOf pa.connectionId.length]
          ++ (pa.connectionId ++ pa.statelessResetToken)))) := by
    simpa [u16Bytes] using splitParamExact_append
      (u16Bytes pa.ipv4Port) (pa.ipv6 ++ (u16Bytes pa.ipv6Port
        ++ ([Varint.byteOf pa.connectionId.length]
          ++ (pa.connectionId ++ pa.statelessResetToken))))
  simp only [hsplit2]
  have hsplit16 : splitParamExact 16
      (pa.ipv6 ++ (u16Bytes pa.ipv6Port
        ++ ([Varint.byteOf pa.connectionId.length]
          ++ (pa.connectionId ++ pa.statelessResetToken)))) =
      .ok (pa.ipv6, u16Bytes pa.ipv6Port
        ++ ([Varint.byteOf pa.connectionId.length]
          ++ (pa.connectionId ++ pa.statelessResetToken))) := by
    rw [← hipv6]
    exact splitParamExact_append _ _
  simp only [hsplit16]
  have hsplit2b : splitParamExact 2
      (u16Bytes pa.ipv6Port ++ ([Varint.byteOf pa.connectionId.length]
        ++ (pa.connectionId ++ pa.statelessResetToken))) =
      .ok (u16Bytes pa.ipv6Port, [Varint.byteOf pa.connectionId.length]
        ++ (pa.connectionId ++ pa.statelessResetToken)) := by
    simpa [u16Bytes] using splitParamExact_append
      (u16Bytes pa.ipv6Port) ([Varint.byteOf pa.connectionId.length]
        ++ (pa.connectionId ++ pa.statelessResetToken))
  simp only [hsplit2b]
  simp only [List.singleton_append, hbyte]
  have hcond : (decide (pa.connectionId.length = 0)
      || decide (pa.connectionId.length > 20)) = false := by
    have h1 : ¬ (pa.connectionId.length = 0) := by omega
    have h2 : ¬ (pa.connectionId.length > 20) := by omega
    simp [h1, h2]
  simp only [hcond, Bool.false_eq_true, ite_false]
  have hsplitcid : splitParamExact pa.connectionId.length
      (pa.connectionId ++ pa.statelessResetToken) =
      .ok (pa.connectionId, pa.statelessResetToken) :=
    splitParamExact_append _ _
  simp only [hsplitcid, hport4dec, hport6dec]
  rfl

private theorem decodePreferredAddressBytes_encode_core (pa : PreferredAddress)
    (hipv4 : pa.ipv4.length = 4) (hipv6 : pa.ipv6.length = 16)
    (hport4 : pa.ipv4Port < 65536) (hport6 : pa.ipv6Port < 65536)
    (hcid1 : 1 ≤ pa.connectionId.length) (hcid20 : pa.connectionId.length ≤ 20)
    (htok : pa.statelessResetToken.length = 16) :
    decodePreferredAddressBytes (preferredAddressBytes pa) = .ok pa := by
  rw [decodePreferredAddressBytes_bytes_prefix pa hipv4 hipv6 hport4 hport6 hcid1 hcid20]
  have hsplittok : splitParamExact 16 pa.statelessResetToken =
      .ok (pa.statelessResetToken, []) := by
    rw [← htok]
    exact splitParamExact_self _
  simp [hsplittok]

private theorem parsePreferredAddressOpt_map_eq_ok (o : Option PreferredAddress)
    (h : ∀ pa, o = some pa → validPreferredAddress pa = true) :
    parsePreferredAddressOpt (o.map preferredAddressBytes) = .ok o := by
  cases o with
  | none => rfl
  | some pa =>
      have hvp := (validPreferredAddress_eq_true).mp (h pa rfl)
      rcases hvp with ⟨hipv4, hipv6, hport4, hport6, hcid1, hcid20, htok⟩
      simp [parsePreferredAddressOpt,
        decodePreferredAddressBytes_encode_core pa hipv4 hipv6 hport4 hport6 hcid1 hcid20 htok]

theorem decodeTransportParameters_encode (tp : TransportParameters) (bs : Bytes)
    (henc : encodeTransportParameters tp = .ok bs) :
    decodeTransportParameters bs = .ok tp := by
  unfold encodeTransportParameters at henc
  by_cases hs : structurallyValid tp = true
  · simp only [hs, ↓reduceIte] at henc
    have hstruct := (structurallyValid_eq_true).mp hs
    rcases hstruct with ⟨hcidOrig, htok, hpa, hcidInit, hcidRetry⟩
    have hdecRaw : decodeRawList bs = .ok (toRaw tp) :=
      decodeRawList_encodeRawList (toRaw tp) bs henc
    have hdistinct : checkRawDistinct [] (toRaw tp) = .ok () :=
      checkRawDistinct_encodeBlocks (paramBlocks tp) []
        (fun p _ h => by simp at h) (paramBlocks_nodup tp)
    have hl0 : lookupRaw 0x00 (toRaw tp) = tp.originalDestinationConnectionId := by
      rw [lookup_toRaw]; simp [paramBlocks, lookupBlocks]
    have hl1 : lookupRaw 0x01 (toRaw tp) = tp.maxIdleTimeout.map Varint.encode := by
      rw [lookup_toRaw]; simp [paramBlocks, lookupBlocks]
    have hl2 : lookupRaw 0x02 (toRaw tp) = tp.statelessResetToken := by
      rw [lookup_toRaw]; simp [paramBlocks, lookupBlocks]
    have hl3 : lookupRaw 0x03 (toRaw tp) = tp.maxUdpPayloadSize.map Varint.encode := by
      rw [lookup_toRaw]; simp [paramBlocks, lookupBlocks]
    have hl4 : lookupRaw 0x04 (toRaw tp) = tp.initialMaxData.map Varint.encode := by
      rw [lookup_toRaw]; simp [paramBlocks, lookupBlocks]
    have hl5 : lookupRaw 0x05 (toRaw tp) =
        tp.initialMaxStreamDataBidiLocal.map Varint.encode := by
      rw [lookup_toRaw]; simp [paramBlocks, lookupBlocks]
    have hl6 : lookupRaw 0x06 (toRaw tp) =
        tp.initialMaxStreamDataBidiRemote.map Varint.encode := by
      rw [lookup_toRaw]; simp [paramBlocks, lookupBlocks]
    have hl7 : lookupRaw 0x07 (toRaw tp) = tp.initialMaxStreamDataUni.map Varint.encode := by
      rw [lookup_toRaw]; simp [paramBlocks, lookupBlocks]
    have hl8 : lookupRaw 0x08 (toRaw tp) = tp.initialMaxStreamsBidi.map Varint.encode := by
      rw [lookup_toRaw]; simp [paramBlocks, lookupBlocks]
    have hl9 : lookupRaw 0x09 (toRaw tp) = tp.initialMaxStreamsUni.map Varint.encode := by
      rw [lookup_toRaw]; simp [paramBlocks, lookupBlocks]
    have hl10 : lookupRaw 0x0a (toRaw tp) = tp.ackDelayExponent.map Varint.encode := by
      rw [lookup_toRaw]; simp [paramBlocks, lookupBlocks]
    have hl11 : lookupRaw 0x0b (toRaw tp) = tp.maxAckDelay.map Varint.encode := by
      rw [lookup_toRaw]; simp [paramBlocks, lookupBlocks]
    have hl12 : lookupRaw 0x0c (toRaw tp) =
        if tp.disableActiveMigration then some [] else none := by
      rw [lookup_toRaw]; simp [paramBlocks, lookupBlocks]
    have hl13 : lookupRaw 0x0d (toRaw tp) = tp.preferredAddress.map preferredAddressBytes := by
      rw [lookup_toRaw]; simp [paramBlocks, lookupBlocks]
    have hl14 : lookupRaw 0x0e (toRaw tp) =
        tp.activeConnectionIdLimit.map Varint.encode := by
      rw [lookup_toRaw]; simp [paramBlocks, lookupBlocks]
    have hl15 : lookupRaw 0x0f (toRaw tp) = tp.initialSourceConnectionId := by
      rw [lookup_toRaw]; simp [paramBlocks, lookupBlocks]
    have hl16 : lookupRaw 0x10 (toRaw tp) = tp.retrySourceConnectionId := by
      rw [lookup_toRaw]; simp [paramBlocks, lookupBlocks]
    have h0 : parseCidOpt (lookupRaw 0x00 (toRaw tp)) =
        .ok tp.originalDestinationConnectionId := by
      rw [hl0]
      exact parseCidOpt_eq_ok (fun cid h => validCid_eq_true.mp hcidOrig cid h)
    have h1 : parseVarintOpt (lookupRaw 0x01 (toRaw tp)) = .ok tp.maxIdleTimeout := by
      rw [hl1]; exact parseVarintOpt_map_eq_ok tp.maxIdleTimeout
    have h2 : parseTokenOpt (lookupRaw 0x02 (toRaw tp)) = .ok tp.statelessResetToken := by
      rw [hl2]
      exact parseTokenOpt_eq_ok (fun tok h => validToken_eq_true.mp htok tok h)
    have h3 : parseVarintOpt (lookupRaw 0x03 (toRaw tp)) = .ok tp.maxUdpPayloadSize := by
      rw [hl3]; exact parseVarintOpt_map_eq_ok tp.maxUdpPayloadSize
    have h4 : parseVarintOpt (lookupRaw 0x04 (toRaw tp)) = .ok tp.initialMaxData := by
      rw [hl4]; exact parseVarintOpt_map_eq_ok tp.initialMaxData
    have h5 : parseVarintOpt (lookupRaw 0x05 (toRaw tp)) =
        .ok tp.initialMaxStreamDataBidiLocal := by
      rw [hl5]; exact parseVarintOpt_map_eq_ok tp.initialMaxStreamDataBidiLocal
    have h6 : parseVarintOpt (lookupRaw 0x06 (toRaw tp)) =
        .ok tp.initialMaxStreamDataBidiRemote := by
      rw [hl6]; exact parseVarintOpt_map_eq_ok tp.initialMaxStreamDataBidiRemote
    have h7 : parseVarintOpt (lookupRaw 0x07 (toRaw tp)) =
        .ok tp.initialMaxStreamDataUni := by
      rw [hl7]; exact parseVarintOpt_map_eq_ok tp.initialMaxStreamDataUni
    have h8 : parseVarintOpt (lookupRaw 0x08 (toRaw tp)) = .ok tp.initialMaxStreamsBidi := by
      rw [hl8]; exact parseVarintOpt_map_eq_ok tp.initialMaxStreamsBidi
    have h9 : parseVarintOpt (lookupRaw 0x09 (toRaw tp)) = .ok tp.initialMaxStreamsUni := by
      rw [hl9]; exact parseVarintOpt_map_eq_ok tp.initialMaxStreamsUni
    have h10 : parseVarintOpt (lookupRaw 0x0a (toRaw tp)) = .ok tp.ackDelayExponent := by
      rw [hl10]; exact parseVarintOpt_map_eq_ok tp.ackDelayExponent
    have h11 : parseVarintOpt (lookupRaw 0x0b (toRaw tp)) = .ok tp.maxAckDelay := by
      rw [hl11]; exact parseVarintOpt_map_eq_ok tp.maxAckDelay
    have h12 : parseDisableMigration (lookupRaw 0x0c (toRaw tp)) =
        .ok tp.disableActiveMigration := by
      rw [hl12]; exact parseDisableMigration_block tp.disableActiveMigration
    have h13 : parsePreferredAddressOpt (lookupRaw 0x0d (toRaw tp)) =
        .ok tp.preferredAddress := by
      rw [hl13]
      exact parsePreferredAddressOpt_map_eq_ok tp.preferredAddress
        (validPreferredAddressOpt_eq_true.mp hpa)
    have h14 : parseVarintOpt (lookupRaw 0x0e (toRaw tp)) =
        .ok tp.activeConnectionIdLimit := by
      rw [hl14]; exact parseVarintOpt_map_eq_ok tp.activeConnectionIdLimit
    have h15 : parseCidOpt (lookupRaw 0x0f (toRaw tp)) =
        .ok tp.initialSourceConnectionId := by
      rw [hl15]
      exact parseCidOpt_eq_ok (fun cid h => validCid_eq_true.mp hcidInit cid h)
    have h16 : parseCidOpt (lookupRaw 0x10 (toRaw tp)) = .ok tp.retrySourceConnectionId := by
      rw [hl16]
      exact parseCidOpt_eq_ok (fun cid h => validCid_eq_true.mp hcidRetry cid h)
    simp only [decodeTransportParameters, hdecRaw, hdistinct, h0, h1, h2, h3, h4, h5,
      h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  · simp [hs] at henc

private def witnessTransportParameters : TransportParameters :=
  { maxIdleTimeout := some ⟨1000, by decide⟩
    initialMaxData := some ⟨1048576, by decide⟩ }

private def witnessBytes : Bytes :=
  [0x01, 0x02, 0x43, 0xe8, 0x04, 0x04, 0x80, 0x10, 0x00, 0x00]

example :
    encodeTransportParameters witnessTransportParameters = .ok witnessBytes
      ∧ decodeTransportParameters witnessBytes = .ok witnessTransportParameters := by
  constructor
  · rfl
  · rfl

private def witnessPreferredAddress : PreferredAddress :=
  { ipv4 := [0xc0, 0x00, 0x02, 0x01]
    ipv4Port := 443
    ipv6 := [0x20, 0x01, 0x0d, 0xb8, 0x00, 0x00, 0x00, 0x00,
             0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01]
    ipv6Port := 8443
    connectionId := [0xaa, 0xbb, 0xcc, 0xdd]
    statelessResetToken :=
      [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
       0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10] }

private def witnessPreferredAddressToken15 : PreferredAddress :=
  { witnessPreferredAddress with statelessResetToken := List.replicate 15 (0 : UInt8) }

private def witnessPreferredAddressToken17 : PreferredAddress :=
  { witnessPreferredAddress with statelessResetToken := List.replicate 17 (0 : UInt8) }

private def witnessPreferredTp : TransportParameters :=
  { preferredAddress := some witnessPreferredAddress }

private def witnessPreferredWire : Bytes :=
  [0x0d, 0x2d,
   0xc0, 0x00, 0x02, 0x01, 0x01, 0xbb,
   0x20, 0x01, 0x0d, 0xb8, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01,
   0x20, 0xfb, 0x04, 0xaa, 0xbb, 0xcc, 0xdd,
   0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
   0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10]

example :
    validPreferredAddress witnessPreferredAddress = true ∧
    validPreferredAddress witnessPreferredAddressToken15 = false := by
  decide

example :
    witnessPreferredAddressToken15.ipv4.length = 4 ∧
    witnessPreferredAddressToken15.ipv6.length = 16 ∧
    witnessPreferredAddressToken15.ipv4Port < 65536 ∧
    witnessPreferredAddressToken15.ipv6Port < 65536 ∧
    1 ≤ witnessPreferredAddressToken15.connectionId.length ∧
    witnessPreferredAddressToken15.connectionId.length ≤ 20 ∧
    witnessPreferredAddressToken15.statelessResetToken.length ≠ 16 ∧
    preferredAddressError witnessPreferredAddressToken15 = .invalidLength := by
  decide

example :
    validPreferredAddress witnessPreferredAddress = true ∧
    decodePreferredAddressBytes (preferredAddressBytes witnessPreferredAddress) =
      .ok witnessPreferredAddress := by
  constructor
  · decide
  · rfl

example :
    (decodePreferredAddressBytes (preferredAddressBytes witnessPreferredAddress) =
        .ok witnessPreferredAddress ↔
      validPreferredAddress witnessPreferredAddress = true ∧
      preferredAddressBytes witnessPreferredAddress =
        preferredAddressBytes witnessPreferredAddress) ∧
    decodePreferredAddressBytes (preferredAddressBytes witnessPreferredAddress) =
      .ok witnessPreferredAddress := by
  have htrue : validPreferredAddress witnessPreferredAddress = true := by decide
  have hdec : decodePreferredAddressBytes (preferredAddressBytes witnessPreferredAddress) =
      .ok witnessPreferredAddress := by rfl
  exact ⟨⟨fun _ => ⟨htrue, rfl⟩, fun _ => hdec⟩, hdec⟩

example :
    witnessPreferredAddressToken15.ipv4.length = 4 ∧
    witnessPreferredAddressToken15.ipv6.length = 16 ∧
    witnessPreferredAddressToken15.ipv4Port < 65536 ∧
    witnessPreferredAddressToken15.ipv6Port < 65536 ∧
    1 ≤ witnessPreferredAddressToken15.connectionId.length ∧
    witnessPreferredAddressToken15.connectionId.length ≤ 20 ∧
    witnessPreferredAddressToken15.statelessResetToken.length ≠ 16 ∧
    decodePreferredAddressBytes (preferredAddressBytes witnessPreferredAddressToken15) =
      .error .invalidLength ∧
    decodePreferredAddressBytes (preferredAddressBytes witnessPreferredAddressToken17) =
      .error .invalidLength := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_⟩
  · rfl
  · rfl

example :
    encodeTransportParameters witnessPreferredTp = .ok witnessPreferredWire ∧
    decodeTransportParameters witnessPreferredWire = .ok witnessPreferredTp := by
  constructor
  · rfl
  · rfl

theorem valid_preferred_address_iff (pa : PreferredAddress) :
    validPreferredAddress pa = true ↔
      pa.ipv4.length = 4 ∧ pa.ipv6.length = 16 ∧
      pa.ipv4Port < 65536 ∧ pa.ipv6Port < 65536 ∧
      1 ≤ pa.connectionId.length ∧ pa.connectionId.length ≤ 20 ∧
      pa.statelessResetToken.length = 16 := by
  exact validPreferredAddress_eq_true

theorem preferredAddressError_statelessResetToken (pa : PreferredAddress)
    (hipv4 : pa.ipv4.length = 4) (hipv6 : pa.ipv6.length = 16)
    (hport4 : pa.ipv4Port < 65536) (hport6 : pa.ipv6Port < 65536)
    (hcid1 : 1 ≤ pa.connectionId.length) (hcid20 : pa.connectionId.length ≤ 20)
    (htok : pa.statelessResetToken.length ≠ 16) :
    preferredAddressError pa = .invalidLength := by
  have hne4 : ¬ (pa.ipv4.length ≠ 4) := by omega
  have hne6 : ¬ (pa.ipv6.length ≠ 16) := by omega
  have hge4 : ¬ (pa.ipv4Port ≥ 65536) := by omega
  have hge6 : ¬ (pa.ipv6Port ≥ 65536) := by omega
  have hcidcond : (decide (pa.connectionId.length = 0)
      || decide (pa.connectionId.length > 20)) = false := by
    have h1 : ¬ (pa.connectionId.length = 0) := by omega
    have h2 : ¬ (pa.connectionId.length > 20) := by omega
    simp [h1, h2]
  have hcidguard : ¬ ((decide (pa.connectionId.length = 0)
      || decide (pa.connectionId.length > 20)) = true) := by
    rw [hcidcond]
    simp
  unfold preferredAddressError
  rw [ite_eq_right hne4, ite_eq_right hne6, ite_eq_right hge4, ite_eq_right hge6,
    ite_eq_right hcidguard, ite_eq_left htok]

theorem decodePreferredAddressBytes_encode (pa : PreferredAddress)
    (h : validPreferredAddress pa = true) :
    decodePreferredAddressBytes (preferredAddressBytes pa) = .ok pa := by
  obtain ⟨hipv4, hipv6, hport4, hport6, hcid1, hcid20, htok⟩ :=
    validPreferredAddress_eq_true.mp h
  exact decodePreferredAddressBytes_encode_core pa hipv4 hipv6 hport4 hport6 hcid1 hcid20 htok

theorem decodePreferredAddressBytes_eq_ok_iff (val : Bytes) (pa : PreferredAddress) :
    decodePreferredAddressBytes val = .ok pa ↔
      validPreferredAddress pa = true ∧ val = preferredAddressBytes pa := by
  constructor
  · intro h
    unfold decodePreferredAddressBytes at h
    cases h4 : splitParamExact 4 val with
    | error e => simp [h4] at h
    | ok p4 =>
        rcases p4 with ⟨ipv4, r1⟩
        simp only [h4] at h
        cases h2 : splitParamExact 2 r1 with
        | error e => simp [h2] at h
        | ok p2 =>
            rcases p2 with ⟨port4, r2⟩
            simp only [h2] at h
            cases h16 : splitParamExact 16 r2 with
            | error e => simp [h16] at h
            | ok p16 =>
                rcases p16 with ⟨ipv6, r3⟩
                simp only [h16] at h
                cases h2b : splitParamExact 2 r3 with
                | error e => simp [h2b] at h
                | ok p2b =>
                    rcases p2b with ⟨port6, r4⟩
                    simp only [h2b] at h
                    cases r4 with
                    | nil => simp at h
                    | cons cidLenByte rest =>
                        dsimp only at h
                        cases hb : (decide (cidLenByte.toNat = 0)
                            || decide (cidLenByte.toNat > 20)) with
                        | true => simp [hb] at h
                        | false =>
                            simp only [hb, Bool.false_eq_true, ite_false] at h
                            cases hcid : splitParamExact cidLenByte.toNat rest with
                            | error e => simp [hcid] at h
                            | ok pc =>
                                rcases pc with ⟨cid, r5⟩
                                simp only [hcid] at h
                                cases h16b : splitParamExact 16 r5 with
                                | error e => simp [h16b] at h
                                | ok pt =>
                                    rcases pt with ⟨tok, r6⟩
                                    simp only [h16b] at h
                                    cases r6 with
                                    | cons _ _ => simp at h
                                    | nil =>
                                        dsimp only at h
                                        injection h with hpa
                                        have d4 := splitParamExact_ok_decomp h4
                                        have d2 := splitParamExact_ok_decomp h2
                                        have d16 := splitParamExact_ok_decomp h16
                                        have d2b := splitParamExact_ok_decomp h2b
                                        have dc := splitParamExact_ok_decomp hcid
                                        have dt := splitParamExact_ok_decomp h16b
                                        have hcidpos : cidLenByte.toNat ≠ 0 := by
                                          intro h0
                                          have hc : (decide (cidLenByte.toNat = 0)
                                              || decide (cidLenByte.toNat > 20)) = true := by
                                            simp [h0]
                                          rw [hb] at hc
                                          cases hc
                                        have hcidle20 : cidLenByte.toNat ≤ 20 := by
                                          by_cases hgt : cidLenByte.toNat > 20
                                          · have hc : (decide (cidLenByte.toNat = 0)
                                                || decide (cidLenByte.toNat > 20)) = true := by
                                              simp [hgt]
                                            rw [hb] at hc
                                            cases hc
                                          · omega
                                        have hval : val = preferredAddressBytes
                                            { ipv4 := ipv4, ipv4Port := u16OfBytes port4,
                                              ipv6 := ipv6, ipv6Port := u16OfBytes port6,
                                              connectionId := cid,
                                              statelessResetToken := tok } := by
                                          rw [d4.1, d2.1, d16.1, d2b.1, dc.1, dt.1]
                                          simp only [List.append_nil]
                                          have hp4 := u16Bytes_u16OfBytes port4 d2.2
                                          have hp6 := u16Bytes_u16OfBytes port6 d2b.2
                                          have hbyteeq : Varint.byteOf cid.length = cidLenByte := by
                                            rw [dc.2]
                                            exact byteOf_toNat_self cidLenByte
                                          simp only [preferredAddressBytes, hp4, hp6, hbyteeq,
                                            List.singleton_append]
                                        cases hpa
                                        refine ⟨(valid_preferred_address_iff _).mpr
                                          ⟨d4.2, d16.2,
                                            u16OfBytes_lt port4 d2.2,
                                            u16OfBytes_lt port6 d2b.2,
                                            (by show 1 ≤ cid.length; omega),
                                            (by show cid.length ≤ 20; omega),
                                            dt.2⟩, hval⟩
  · rintro ⟨hv, rfl⟩
    exact decodePreferredAddressBytes_encode pa hv

theorem decodePreferredAddressBytes_malformed_token (pa : PreferredAddress)
    (hipv4 : pa.ipv4.length = 4) (hipv6 : pa.ipv6.length = 16)
    (hport4 : pa.ipv4Port < 65536) (hport6 : pa.ipv6Port < 65536)
    (hcid1 : 1 ≤ pa.connectionId.length) (hcid20 : pa.connectionId.length ≤ 20)
    (htok : pa.statelessResetToken.length ≠ 16) :
    decodePreferredAddressBytes (preferredAddressBytes pa) = .error .invalidLength := by
  rw [decodePreferredAddressBytes_bytes_prefix pa hipv4 hipv6 hport4 hport6 hcid1 hcid20]
  rcases Nat.lt_or_gt_of_ne htok with hlt | hgt
  · have hnotle : ¬ 16 ≤ pa.statelessResetToken.length := by omega
    simp [splitParamExact, splitParamBytes, hnotle]
  · have hle : 16 ≤ pa.statelessResetToken.length := by omega
    have hdropne : pa.statelessResetToken.drop 16 ≠ [] := by
      intro hnil
      have hlen : (pa.statelessResetToken.drop 16).length = 0 := by rw [hnil]; simp
      rw [List.length_drop] at hlen
      omega
    cases hd : pa.statelessResetToken.drop 16 with
    | nil => exact absurd hd hdropne
    | cons _ _ =>
        simp [splitParamExact, splitParamBytes, hle, hd]

end Quic

#print axioms Quic.decodeTransportParameters_encode
#print axioms Quic.valid_preferred_address_iff
#print axioms Quic.preferredAddressError_statelessResetToken
#print axioms Quic.decodePreferredAddressBytes_encode
#print axioms Quic.decodePreferredAddressBytes_eq_ok_iff
#print axioms Quic.decodePreferredAddressBytes_malformed_token
