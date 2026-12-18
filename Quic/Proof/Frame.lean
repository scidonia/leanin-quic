import Quic.Frame

set_option maxHeartbeats 1000000

/-!
# Frame codec round-trip theorem

`decodeFrame_encode` states that every frame accepted by `encodeFrame` decodes back to the same
typed frame with no bytes left over. The encoder only accepts structurally valid frames and the
total decoder enforces the same field bounds, so the decoded frame is identical.
-/

namespace Quic

private theorem byteOf_toNat (n : Nat) : (Varint.byteOf n).toNat = n % 256 := by
  simp [Varint.byteOf, UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]

private theorem byteOf_toNat_lt (n : Nat) (h : n < 256) : (Varint.byteOf n).toNat = n := by
  rw [byteOf_toNat, Nat.mod_eq_of_lt h]

private theorem splitFrameBytes_append (a b : Bytes) :
    splitFrameBytes a.length (a ++ b) = some (a, b) := by
  simp [splitFrameBytes, Nat.le_add_right]

private theorem splitFrameBytes_self (a : Bytes) :
    splitFrameBytes a.length a = some (a, []) := by
  simpa using splitFrameBytes_append a []

private theorem splitFrameExact_append (a b : Bytes) :
    splitFrameExact a.length (a ++ b) = .ok (a, b) := by
  simp [splitFrameExact, splitFrameBytes_append]

private theorem splitFrameExact_self (a : Bytes) :
    splitFrameExact a.length a = .ok (a, []) := by
  simpa using splitFrameExact_append a []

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

private theorem zeroVarint_eq {v : Varint} (h : v.value = 0) : zeroVarint = v :=
  Varint.ext_value (by simp [zeroVarint, h])

private theorem decodeAckRanges_encode :
    ∀ (ranges : List (Varint × Varint)) (rest : Bytes),
      decodeAckRanges ranges.length (encodeAckRanges ranges ++ rest) = .ok (ranges, rest)
  | [], rest => by simp [decodeAckRanges, encodeAckRanges]
  | (gap, rangeLength) :: ranges, rest => by
      simp [encodeAckRanges, List.length_cons, decodeAckRanges, varint_decode_encode,
        decodeAckRanges_encode ranges rest]

private theorem decodeAckCore_encode (largest delay first : Varint)
    (ranges : List (Varint × Varint)) (rest : Bytes) (hr : ranges.length < 2 ^ 62) :
    decodeAckCore (Varint.encode largest ++ (Varint.encode delay
        ++ (Varint.encode ⟨ranges.length, hr⟩ ++ (Varint.encode first
          ++ (encodeAckRanges ranges ++ rest))))) =
      .ok (largest, delay, first, ranges, rest) := by
  simp [decodeAckCore, varint_decode_encode, decodeAckRanges_encode ranges rest]

private theorem decodeAckCore_encode_nil (largest delay first : Varint)
    (ranges : List (Varint × Varint)) (hr : ranges.length < 2 ^ 62) :
    decodeAckCore (Varint.encode largest ++ (Varint.encode delay
        ++ (Varint.encode ⟨ranges.length, hr⟩ ++ (Varint.encode first
          ++ encodeAckRanges ranges)))) =
      .ok (largest, delay, first, ranges, []) := by
  simpa using decodeAckCore_encode largest delay first ranges [] hr

private theorem decodeStreamOffset_false (bs : Bytes) :
    decodeStreamOffset false bs = .ok (zeroVarint, bs) := by
  simp [decodeStreamOffset]

private theorem decodeStreamOffset_true (v : Varint) (rest : Bytes) :
    decodeStreamOffset true (Varint.encode v ++ rest) = .ok (v, rest) := by
  simp [decodeStreamOffset, varint_decode_encode]

private theorem decodeStreamPayload_noOff (sid : Varint) (fin : Bool) (data rest : Bytes)
    (h : data.length < 2 ^ 62) :
    decodeStreamPayload false true fin
        (Varint.encode sid ++ Varint.encode ⟨data.length, h⟩ ++ data ++ rest) =
      .ok (.stream sid zeroVarint fin data, rest) := by
  simp [decodeStreamPayload, decodeStreamOffset_false, varint_decode_encode,
    decodeVarintBytes, splitFrameBytes_append]

private theorem decodeStreamPayload_off (sid off : Varint) (fin : Bool)
    (data rest : Bytes) (h : data.length < 2 ^ 62) :
    decodeStreamPayload true true fin
        (Varint.encode sid ++ Varint.encode off
          ++ Varint.encode ⟨data.length, h⟩ ++ data ++ rest) =
      .ok (.stream sid off fin data, rest) := by
  simp [decodeStreamPayload, decodeStreamOffset_true, varint_decode_encode,
    decodeVarintBytes, splitFrameBytes_append]

local macro "frame_simp" : tactic =>
  `(tactic| simp [decodeFrame, decodeFrameBody, frameTypeBytes, varint_decode_encode,
    varint_decode_encode_nil, decodeVarintBytes, decodeStreamOffset,
    decodeStreamPayload, splitFrameBytes_append, splitFrameBytes_self])

theorem decodeFrame_encode (f : Frame) (bs : Bytes)
    (henc : encodeFrame f = .ok bs) :
    decodeFrame bs = .ok (f, []) := by
  cases f with
  | padding =>
      simp only [encodeFrame] at henc
      cases henc
      frame_simp
  | ping =>
      simp only [encodeFrame] at henc
      cases henc
      frame_simp
  | ack largest delay first ranges =>
      simp only [encodeFrame] at henc
      split at henc
      · rename_i h
        cases henc
        simp [decodeFrame, decodeFrameBody, frameTypeBytes, varint_decode_encode,
          decodeAckCore_encode_nil largest delay first ranges h]
      · cases henc
  | ackEcn largest delay first ranges ect0 ect1 ecnCe =>
      simp only [encodeFrame] at henc
      split at henc
      · rename_i h
        cases henc
        simp [decodeFrame, decodeFrameBody, frameTypeBytes, varint_decode_encode,
          varint_decode_encode_nil,
          decodeAckCore_encode largest delay first ranges
            (Varint.encode ect0 ++ (Varint.encode ect1 ++ Varint.encode ecnCe)) h]
      · cases henc
  | resetStream streamId errorCode finalSize =>
      simp only [encodeFrame] at henc
      cases henc
      frame_simp
  | stopSending streamId errorCode =>
      simp only [encodeFrame] at henc
      cases henc
      frame_simp
  | crypto offset data =>
      simp only [encodeFrame] at henc
      split at henc
      · rename_i h
        cases henc
        frame_simp
      · cases henc
  | newToken token =>
      simp only [encodeFrame] at henc
      split at henc
      · cases henc
      · rename_i hne
        split at henc
        · rename_i h
          cases henc
          simp [decodeFrame, decodeFrameBody, frameTypeBytes, varint_decode_encode,
            decodeVarintBytes, splitFrameBytes_self, hne]
        · cases henc
  | stream streamId offset fin data =>
      simp only [encodeFrame] at henc
      split at henc
      · rename_i h
        split at henc
        · rename_i hoff
          split at henc
          · rename_i hfin
            cases henc
            simp [decodeFrame, decodeFrameBody, frameTypeBytes, varint_decode_encode,
              decodeVarintBytes, splitFrameBytes_self,
              decodeStreamOffset, decodeStreamPayload, hfin]
            exact zeroVarint_eq hoff
          · rename_i hfin
            cases henc
            simp [decodeFrame, decodeFrameBody, frameTypeBytes, varint_decode_encode,
              decodeVarintBytes, splitFrameBytes_self,
              decodeStreamOffset, decodeStreamPayload, hfin]
            exact zeroVarint_eq hoff
        · rename_i hoff
          split at henc
          · rename_i hfin
            cases henc
            simp [decodeFrame, decodeFrameBody, frameTypeBytes, varint_decode_encode,
              decodeVarintBytes, splitFrameBytes_self,
              decodeStreamOffset, decodeStreamPayload, hfin]
          · rename_i hfin
            cases henc
            simp [decodeFrame, decodeFrameBody, frameTypeBytes, varint_decode_encode,
              decodeVarintBytes, splitFrameBytes_self,
              decodeStreamOffset, decodeStreamPayload, hfin]
      · cases henc
  | maxData maxData =>
      simp only [encodeFrame] at henc
      cases henc
      frame_simp
  | maxStreamData streamId limit =>
      simp only [encodeFrame] at henc
      cases henc
      frame_simp
  | maxStreams bidi maxStreams =>
      simp only [encodeFrame] at henc
      cases henc
      cases bidi <;> frame_simp
  | dataBlocked limit =>
      simp only [encodeFrame] at henc
      cases henc
      frame_simp
  | streamDataBlocked streamId limit =>
      simp only [encodeFrame] at henc
      cases henc
      frame_simp
  | streamsBlocked bidi limit =>
      simp only [encodeFrame] at henc
      cases henc
      cases bidi <;> frame_simp
  | newConnectionId sequenceNumber retirePriorTo cid resetToken =>
      simp only [encodeFrame] at henc
      split at henc
      · cases henc
      · rename_i hcid
        split at henc
        · cases henc
        · rename_i htag
          cases henc
          have hcidProps := hcid
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcidProps
          have hcidpos : cid.length ≠ 0 := by omega
          have hcidupper : ¬ cid.length > 20 := by omega
          have hcidlen : cid.length < 256 := by omega
          have htaglen : resetToken.length = 16 := by
            have := htag
            simpa using this
          have hsplitTok : splitFrameBytes 16 resetToken = some (resetToken, []) := by
            rw [← htaglen]
            exact splitFrameBytes_self resetToken
          simp [decodeFrame, decodeFrameBody, frameTypeBytes, varint_decode_encode,
            hcidpos, hcidupper,
            byteOf_toNat_lt _ hcidlen, splitFrameBytes_append cid resetToken,
            hsplitTok]
  | retireConnectionId sequenceNumber =>
      simp only [encodeFrame] at henc
      cases henc
      frame_simp
  | pathChallenge data =>
      simp only [encodeFrame] at henc
      split at henc
      · cases henc
      · rename_i hlen
        cases henc
        have hlen8 : data.length = 8 := by
          have := hlen
          simpa using this
        have hsplit : splitFrameExact 8 data = .ok (data, []) := by
          rw [← hlen8]
          exact splitFrameExact_self data
        simp [decodeFrame, decodeFrameBody, frameTypeBytes, varint_decode_encode,
          hsplit]
  | pathResponse data =>
      simp only [encodeFrame] at henc
      split at henc
      · cases henc
      · rename_i hlen
        cases henc
        have hlen8 : data.length = 8 := by
          have := hlen
          simpa using this
        have hsplit : splitFrameExact 8 data = .ok (data, []) := by
          rw [← hlen8]
          exact splitFrameExact_self data
        simp [decodeFrame, decodeFrameBody, frameTypeBytes, varint_decode_encode,
          hsplit]
  | connectionClose errorCode frameType reason =>
      simp only [encodeFrame] at henc
      split at henc
      · rename_i h
        cases henc
        frame_simp
      · cases henc
  | connectionCloseApp errorCode reason =>
      simp only [encodeFrame] at henc
      split at henc
      · rename_i h
        cases henc
        frame_simp
      · cases henc
  | handshakeDone =>
      simp only [encodeFrame] at henc
      cases henc
      frame_simp

private def witnessFrame : Frame := .ping

example :
    encodeFrame witnessFrame = .ok [0x01]
      ∧ decodeFrame [0x01] = .ok (witnessFrame, []) := by
  constructor
  · rfl
  · rfl

#print axioms decodeFrame_encode

end Quic
