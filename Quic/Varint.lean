import Quic.Error

/-!
# Variable-length integers (RFC 9000 §16)

A `Varint` carries a value below `2^62`. Encoding always chooses the shortest canonical form:
one byte below `2^6`, two bytes below `2^14`, four bytes below `2^30`, and eight bytes below
`2^62`. Decoding is total and refuses truncated, non-canonical, and out-of-range encodings with
typed `CodecError` values, returning the value together with the unconsumed suffix.
-/

namespace Quic

/-- A QUIC variable-length integer, bounded to 62 bits. -/
structure Varint where
  value : Nat
  isLt : value < 2 ^ 62

namespace Varint

instance : Repr Varint where
  reprPrec v _ := repr v.value

theorem ext_value {a b : Varint} (h : a.value = b.value) : a = b := by
  cases a with
  | mk av ah =>
    cases b with
    | mk bv bh =>
      subst h
      congr

instance : DecidableEq Varint := fun a b =>
  if h : a.value = b.value then
    isTrue (ext_value h)
  else
    isFalse (fun hab => h (congrArg Varint.value hab))

instance : BEq Varint := ⟨fun a b => a.value == b.value⟩

/-- Construct a varint from a natural number, refusing values at or above `2^62`. -/
def ofNat? (n : Nat) : Except CodecError Varint :=
  if h : n < 2 ^ 62 then .ok ⟨n, h⟩ else .error .overflow

/-- A natural number converted to one byte modulo 256. -/
def byteOf (n : Nat) : UInt8 := UInt8.ofNat n

/-- One-byte canonical encoding, for values below `2^6`. -/
def encode1 (n : Nat) : Bytes :=
  [byteOf n]

/-- Two-byte canonical encoding, for values below `2^14`. -/
def encode2 (n : Nat) : Bytes :=
  [byteOf (0x40 + n / 256),
   byteOf (n % 256)]

/-- Four-byte canonical encoding, for values below `2^30`. -/
def encode4 (n : Nat) : Bytes :=
  [byteOf (0x80 + n / 16777216),
   byteOf ((n / 65536) % 256),
   byteOf ((n / 256) % 256),
   byteOf (n % 256)]

/-- Eight-byte canonical encoding, for values below `2^62`. -/
def encode8 (n : Nat) : Bytes :=
  [byteOf (0xC0 + n / 72057594037927936),
   byteOf ((n / 281474976710656) % 256),
   byteOf ((n / 1099511627776) % 256),
   byteOf ((n / 4294967296) % 256),
   byteOf ((n / 16777216) % 256),
   byteOf ((n / 65536) % 256),
   byteOf ((n / 256) % 256),
   byteOf (n % 256)]

/-- Encode a varint in its shortest canonical form. -/
def encode (v : Varint) : Bytes :=
  let n := v.value
  if n < 2 ^ 6 then encode1 n
  else if n < 2 ^ 14 then encode2 n
  else if n < 2 ^ 30 then encode4 n
  else encode8 n

/-- Decode a canonical varint prefix and return the value and remaining bytes. -/
def decode : Bytes → Except CodecError (Varint × Bytes)
  | [] => .error .truncated
  | b0 :: rest =>
      if b0.toNat < 64 then
        let n := b0.toNat
        if h : n < 2 ^ 62 then .ok (⟨n, h⟩, rest) else .error .overflow
      else if b0.toNat < 128 then
        match rest with
        | [] => .error .truncated
        | b1 :: rest1 =>
            let n := (b0.toNat % 64) * 256 + b1.toNat
            if n < 64 then .error .nonCanonical
            else if h : n < 2 ^ 62 then .ok (⟨n, h⟩, rest1) else .error .overflow
      else if b0.toNat < 192 then
        match rest with
        | b1 :: b2 :: b3 :: rest3 =>
            let n := (b0.toNat % 64) * 16777216 + b1.toNat * 65536
              + b2.toNat * 256 + b3.toNat
            if n < 16384 then .error .nonCanonical
            else if h : n < 2 ^ 62 then .ok (⟨n, h⟩, rest3) else .error .overflow
        | _ => .error .truncated
      else
        match rest with
        | b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest7 =>
            let n := (b0.toNat % 64) * 72057594037927936 + b1.toNat * 281474976710656
              + b2.toNat * 1099511627776 + b3.toNat * 4294967296
              + b4.toNat * 16777216 + b5.toNat * 65536
              + b6.toNat * 256 + b7.toNat
            if n < 1073741824 then .error .nonCanonical
            else if h : n < 2 ^ 62 then .ok (⟨n, h⟩, rest7) else .error .overflow
        | _ => .error .truncated

end Varint

end Quic
