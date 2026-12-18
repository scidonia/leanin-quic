import Quic
import QuicCheck.Check

/-!
# Cryptographic primitive check vectors

Pure-Lean reference implementations of the cryptographic primitives the packet-protection core
is parameterised by: SHA-256, HMAC-SHA256, HKDF-SHA256 with the TLS 1.3 HKDF-Expand-Label
encoding, AES-128-GCM, AES-128-ECB header masking, ChaCha20, ChaCha20-Poly1305, and the ChaCha20
header mask. `QuicCheck.TestCrypto.testPrimitives` packages them as a deterministic
`Quic.CryptoPrimitives` value (with fixed-zero `randomBytes`) for the key-schedule and protection
checks.

The groups below pin the primitive implementations against RFC 9001 Appendix A.1 label bytes and
Initial key vectors, Appendix A.5 key-update vectors, the Appendix A.2 AES-ECB header mask, the
Appendix A.5 ChaCha20-Poly1305 authenticated encryption and header mask, and standard SHA-256,
HMAC-SHA256, and AES-128-GCM known-answer vectors.
-/

namespace QuicCheck
namespace TestCrypto

open Quic

/-- One byte from a natural number. -/
def byteOf (n : Nat) : UInt8 := UInt8.ofNat n

/-- ASCII bytes of a string. -/
def asciiBytes (s : String) : Bytes :=
  s.toList.map (fun c => byteOf c.toNat)

/-- Convert one hexadecimal digit to its value. -/
private def hexDigitVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - 48
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 55
  else 0

/-- Decode a hexadecimal string into bytes (non-hexadecimal characters are ignored). -/
def hexBytes (s : String) : Bytes :=
  let cs := (s.toList.filter (fun c =>
    ('0' ≤ c ∧ c ≤ '9') ∨ ('a' ≤ c ∧ c ≤ 'f') ∨ ('A' ≤ c ∧ c ≤ 'F'))).toArray
  let rec go (i : Nat) : Bytes :=
    if i + 1 < cs.size then
      byteOf (hexDigitVal cs[i]! * 16 + hexDigitVal cs[i + 1]!) :: go (i + 2)
    else
      []
  go 0

/-- Element-wise XOR truncated to the shorter byte sequence. -/
def xorLocal : Bytes → Bytes → Bytes
  | a :: as, b :: bs => (a ^^^ b) :: xorLocal as bs
  | _, _ => []

/-- Pad with zero bytes to the next multiple of 16. -/
def pad16 (bs : Bytes) : Bytes :=
  bs ++ List.replicate ((16 - bs.length % 16) % 16) (0 : UInt8)

/-- Big-endian natural number from a byte sequence. -/
def natBE (bs : Bytes) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Big-endian fixed-width encoding of a natural number. -/
def natToBE (n len : Nat) : Bytes :=
  (List.range len).map (fun i => byteOf (n / 256 ^ (len - 1 - i) % 256))

/-- Little-endian natural number from up to 16 bytes. -/
def natLE (bs : Bytes) : Nat :=
  (bs.take 16).reverse.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Little-endian fixed-width encoding of a natural number. -/
def natToLE (n len : Nat) : Bytes :=
  (List.range len).map (fun i => byteOf (n / 256 ^ i % 256))

/-! ## SHA-256 and HMAC-SHA256 -/

private def rotr32 (x : UInt32) (n : Nat) : UInt32 :=
  (x >>> n.toUInt32) ||| (x <<< (32 - n).toUInt32)

private def sha256K : Array UInt32 :=
  #[0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
    0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
    0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
    0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
    0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
    0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
    0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
    0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
    0xc67178f2]

private def sha256Initial : Array UInt32 :=
  #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
    0x5be0cd19]

private def readWordBE (block : Array UInt8) (off : Nat) : UInt32 :=
  (block[off]!.toUInt32 <<< 24) ||| (block[off + 1]!.toUInt32 <<< 16) |||
    (block[off + 2]!.toUInt32 <<< 8) ||| block[off + 3]!.toUInt32

private def shaCompress (state : Array UInt32) (block : Array UInt8) (off : Nat) :
    Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 64
  for i in [0:16] do
    w := w.push (readWordBE block (off + i * 4))
  for i in [16:64] do
    let x := w[i - 15]!
    let y := w[i - 2]!
    let s0 := rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)
    let s1 := rotr32 y 17 ^^^ rotr32 y 19 ^^^ (y >>> 10)
    w := w.push (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := state[0]!
  let mut b := state[1]!
  let mut c := state[2]!
  let mut d := state[3]!
  let mut e := state[4]!
  let mut f := state[5]!
  let mut g := state[6]!
  let mut h := state[7]!
  for i in [0:64] do
    let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let temp1 := h + s1 + ch + sha256K[i]! + w[i]!
    let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let temp2 := s0 + maj
    h := g
    g := f
    f := e
    e := d + temp1
    d := c
    c := b
    b := a
    a := temp1 + temp2
  return #[state[0]! + a, state[1]! + b, state[2]! + c, state[3]! + d,
    state[4]! + e, state[5]! + f, state[6]! + g, state[7]! + h]

/-- SHA-256 over a byte sequence (FIPS 180-4). -/
def sha256 (input : Bytes) : Bytes := Id.run do
  let bitLen := input.length * 8
  let mut msg : Array UInt8 := input.toArray
  msg := msg.push 0x80
  while msg.size % 64 != 56 do
    msg := msg.push 0
  for i in [0:8] do
    msg := msg.push (byteOf (bitLen / 256 ^ (7 - i) % 256))
  let mut state := sha256Initial
  for blk in [0 : msg.size / 64] do
    state := shaCompress state msg (blk * 64)
  let mut out : Array UInt8 := #[]
  for word in state do
    out := out.push (byteOf (word.toNat / 16777216 % 256))
    out := out.push (byteOf (word.toNat / 65536 % 256))
    out := out.push (byteOf (word.toNat / 256 % 256))
    out := out.push (byteOf (word.toNat % 256))
  return out.toList

/-- HMAC-SHA256 (RFC 2104). -/
def hmacSha256 (key msg : Bytes) : Bytes :=
  let normalized := if key.length > 64 then sha256 key else key
  let padded := normalized ++ List.replicate (64 - normalized.length) (0 : UInt8)
  let ipad := xorLocal padded (List.replicate 64 (0x36 : UInt8))
  let opad := xorLocal padded (List.replicate 64 (0x5c : UInt8))
  sha256 (opad ++ sha256 (ipad ++ msg))

/-! ## HKDF-SHA256 and TLS 1.3 HKDF-Expand-Label -/

/-- HKDF-Extract with SHA-256 (RFC 5869 §2.2). -/
def hkdfExtract (salt ikm : Bytes) : Bytes :=
  hmacSha256 salt ikm

/-- HKDF-Expand with SHA-256 (RFC 5869 §2.3). -/
def hkdfExpand (prk info : Bytes) (len : Nat) : Bytes := Id.run do
  let n := (len + 31) / 32
  let mut t : Bytes := []
  let mut out : Bytes := []
  for i in [1 : n + 1] do
    t := hmacSha256 prk (t ++ info ++ [byteOf i])
    out := out ++ t
  return out.take len

/-- The TLS 1.3 `HkdfLabel` encoding with an empty context (RFC 8446 §7.1). -/
def hkdfLabelBytes (label : String) (len : Nat) : Bytes :=
  let labelBytes := asciiBytes "tls13 " ++ asciiBytes label
  [byteOf (len / 256 % 256), byteOf (len % 256), byteOf labelBytes.length] ++
    labelBytes ++ [0]

/-- TLS 1.3 HKDF-Expand-Label with SHA-256 and an empty context. -/
def hkdfExpandLabelBytes (secret : Bytes) (label : String) (len : Nat) : Bytes :=
  hkdfExpand secret (hkdfLabelBytes label len) len

/-! ## AES-128, AES-128-GCM, and AES-ECB header mask -/

private def aesSbox : Array Nat :=
  #[0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
    0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
    0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
    0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
    0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
    0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
    0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
    0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
    0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
    0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
    0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
    0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
    0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
    0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
    0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
    0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16]

private def aesSboxAt (b : Nat) : Nat := aesSbox[b % 256]!

private def xtime (b : Nat) : Nat :=
  let s := (b * 2) % 256
  if b ≥ 128 then s ^^^ 0x1b else s

private def aesRcon (i : Nat) : Nat :=
  match i with
  | 1 => 0x01 | 2 => 0x02 | 3 => 0x04 | 4 => 0x08 | 5 => 0x10
  | 6 => 0x20 | 7 => 0x40 | 8 => 0x80 | 9 => 0x1b | 10 => 0x36
  | _ => 0

private def aesKeyExpansion (key : Bytes) : Array Nat := Id.run do
  let mut w : Array Nat := Array.mkEmpty 176
  for i in [0:16] do
    w := w.push (key[i]!.toNat)
  for i in [4:44] do
    let a := w[(i - 1) * 4]!
    let b := w[(i - 1) * 4 + 1]!
    let c := w[(i - 1) * 4 + 2]!
    let d := w[(i - 1) * 4 + 3]!
    let (t0, t1, t2, t3) :=
      if i % 4 == 0 then
        (aesSboxAt b ^^^ aesRcon (i / 4), aesSboxAt c, aesSboxAt d, aesSboxAt a)
      else
        (a, b, c, d)
    w := w.push (w[(i - 4) * 4]! ^^^ t0)
    w := w.push (w[(i - 4) * 4 + 1]! ^^^ t1)
    w := w.push (w[(i - 4) * 4 + 2]! ^^^ t2)
    w := w.push (w[(i - 4) * 4 + 3]! ^^^ t3)
  return w

private def aesAddRoundKey (st rk : Array Nat) (round : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.mkEmpty 16
  for i in [0:16] do
    out := out.push (st[i]! ^^^ rk[round * 16 + i]!)
  return out

private def aesSubShift (st : Array Nat) : Array Nat := Id.run do
  let mut s : Array Nat := Array.mkEmpty 16
  for i in [0:16] do
    s := s.push (aesSboxAt st[i]!)
  let mut out : Array Nat := Array.mkEmpty 16
  for col in [0:4] do
    for row in [0:4] do
      out := out.push (s[4 * ((col + row) % 4) + row]!)
  return out

private def aesMixColumns (st : Array Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.mkEmpty 16
  for col in [0:4] do
    let a0 := st[4 * col]!
    let a1 := st[4 * col + 1]!
    let a2 := st[4 * col + 2]!
    let a3 := st[4 * col + 3]!
    out := out.push (xtime a0 ^^^ (xtime a1 ^^^ a1) ^^^ a2 ^^^ a3)
    out := out.push (a0 ^^^ xtime a1 ^^^ (xtime a2 ^^^ a2) ^^^ a3)
    out := out.push (a0 ^^^ a1 ^^^ xtime a2 ^^^ (xtime a3 ^^^ a3))
    out := out.push ((xtime a0 ^^^ a0) ^^^ a1 ^^^ a2 ^^^ xtime a3)
  return out

private def aesEncryptBlockWithRK (rk : Array Nat) (block : Bytes) : Bytes := Id.run do
  let mut st : Array Nat := block.toArray.map UInt8.toNat
  st := aesAddRoundKey st rk 0
  for round in [1:10] do
    st := aesSubShift st
    st := aesMixColumns st
    st := aesAddRoundKey st rk round
  st := aesSubShift st
  st := aesAddRoundKey st rk 10
  return st.toList.map UInt8.ofNat

/-- One AES-128 block encryption (ECB). -/
def aesEcbBlock (key block : Bytes) : Bytes :=
  aesEncryptBlockWithRK (aesKeyExpansion key) block

private def ghashMul (x y : Nat) : Nat := Id.run do
  let mut z := 0
  let mut v := y
  for i in [0:128] do
    if (x >>> (127 - i)) &&& 1 == 1 then
      z := z ^^^ v
    if (v &&& 1) == 1 then
      v := (v >>> 1) ^^^ (0xE1 <<< 120)
    else
      v := v >>> 1
  return z

private def ghashData (h : Nat) (data : Bytes) (acc : Nat) : Nat := Id.run do
  let mut acc := acc
  let mut rest := data
  while !rest.isEmpty do
    acc := ghashMul (acc ^^^ natBE (rest.take 16)) h
    rest := rest.drop 16
  return acc

private def aesGcmTag (rk : Array Nat) (nonce aad ct : Bytes) : Bytes :=
  let h := natBE (aesEncryptBlockWithRK rk (List.replicate 16 (0 : UInt8)))
  let aadData := pad16 aad
  let ctData := pad16 ct
  let lenBlock := natToBE (aad.length * 8) 8 ++ natToBE (ct.length * 8) 8
  let s := ghashData h (aadData ++ ctData ++ lenBlock) 0
  let j0 := nonce ++ [0, 0, 0, 1]
  let tagMask := natBE (aesEncryptBlockWithRK rk j0)
  natToBE (s ^^^ tagMask) 16

private def aesGcmCtrXor (rk : Array Nat) (nonce input : Bytes) : Bytes := Id.run do
  let blocks := (input.length + 15) / 16
  let mut out : Bytes := []
  for i in [0:blocks] do
    let ctr := nonce ++ natToBE (2 + i) 4
    let ks := aesEncryptBlockWithRK rk ctr
    let ptBlock := (input.drop (i * 16)).take 16
    out := out ++ xorLocal ks ptBlock
  return out

/-- AES-128-GCM seal: ciphertext followed by the 16-byte tag. -/
def aesGcmSeal (key nonce aad plaintext : Bytes) : Bytes :=
  let rk := aesKeyExpansion key
  let ct := aesGcmCtrXor rk nonce plaintext
  ct ++ aesGcmTag rk nonce aad ct

/-- AES-128-GCM open, refusing a short input or a tag mismatch. -/
def aesGcmOpen (key nonce aad ciphertext : Bytes) : Except CryptoError Bytes :=
  if ciphertext.length < 16 then .error .authenticationFailed
  else
    let ct := ciphertext.take (ciphertext.length - 16)
    let tag := ciphertext.drop (ciphertext.length - 16)
    let rk := aesKeyExpansion key
    if aesGcmTag rk nonce aad ct == tag then
      .ok (aesGcmCtrXor rk nonce ct)
    else
      .error .authenticationFailed

/-! ## ChaCha20, Poly1305, and ChaCha20-Poly1305 -/

private def rotl32 (x : UInt32) (n : Nat) : UInt32 :=
  (x <<< n.toUInt32) ||| (x >>> (32 - n).toUInt32)

private def leWord32 (arr : Array UInt8) (off : Nat) : UInt32 :=
  arr[off]!.toUInt32 ||| (arr[off + 1]!.toUInt32 <<< 8) |||
    (arr[off + 2]!.toUInt32 <<< 16) ||| (arr[off + 3]!.toUInt32 <<< 24)

private def chachaQuarter (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b
  let d := rotl32 (d ^^^ a) 16
  let c := c + d
  let b := rotl32 (b ^^^ c) 12
  let a := a + b
  let d := rotl32 (d ^^^ a) 8
  let c := c + d
  let b := rotl32 (b ^^^ c) 7
  (a, b, c, d)

private def chachaQuarterAt (st : Array UInt32) (i j k l : Nat) : Array UInt32 :=
  let (a', b', c', d') := chachaQuarter st[i]! st[j]! st[k]! st[l]!
  (((st.set! i a').set! j b').set! k c').set! l d'

private def chachaDoubleRound (st : Array UInt32) : Array UInt32 :=
  let st := chachaQuarterAt st 0 4 8 12
  let st := chachaQuarterAt st 1 5 9 13
  let st := chachaQuarterAt st 2 6 10 14
  let st := chachaQuarterAt st 3 7 11 15
  let st := chachaQuarterAt st 0 5 10 15
  let st := chachaQuarterAt st 1 6 11 12
  let st := chachaQuarterAt st 2 7 8 13
  chachaQuarterAt st 3 4 9 14

/-- ChaCha20 block function (RFC 8439 §2.3), serialized to 64 bytes. -/
def chachaBlock (key : Bytes) (counter : Nat) (nonce : Bytes) : Bytes := Id.run do
  let k := key.toArray
  let n := nonce.toArray
  let init : Array UInt32 := #[
    0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
    leWord32 k 0, leWord32 k 4, leWord32 k 8, leWord32 k 12,
    leWord32 k 16, leWord32 k 20, leWord32 k 24, leWord32 k 28,
    UInt32.ofNat (counter % 4294967296),
    leWord32 n 0, leWord32 n 4, leWord32 n 8]
  let mut st := init
  for _ in [0:10] do
    st := chachaDoubleRound st
  let mut out : Array UInt8 := Array.mkEmpty 64
  for i in [0:16] do
    let w := (st[i]! + init[i]!).toNat
    out := out.push (byteOf (w % 256))
    out := out.push (byteOf (w / 256 % 256))
    out := out.push (byteOf (w / 65536 % 256))
    out := out.push (byteOf (w / 16777216 % 256))
  return out.toList

/-- ChaCha20 XOR encryption/decryption (RFC 8439 §2.4). -/
def chacha20Xor (key : Bytes) (counter : Nat) (nonce input : Bytes) : Bytes := Id.run do
  let blocks := (input.length + 63) / 64
  let mut out : Bytes := []
  for i in [0:blocks] do
    let ks := chachaBlock key (counter + i) nonce
    let chunk := (input.drop (i * 64)).take 64
    out := out ++ xorLocal ks chunk
  return out

private def polyClampByte (i v : Nat) : Nat :=
  if i == 3 || i == 7 || i == 11 || i == 15 then v % 16
  else if i == 4 || i == 8 || i == 12 then (v / 4) * 4
  else v

/-- Poly1305 (RFC 8439 §2.5). -/
def poly1305 (key msg : Bytes) : Bytes := Id.run do
  let arr := key.toArray
  let rBytes := (List.range 16).map (fun i => byteOf (polyClampByte i arr[i]!.toNat))
  let r := natLE rBytes
  let s := natLE ((key.drop 16).take 16)
  let p : Nat := 2 ^ 130 - 5
  let mut acc := 0
  let blocks := (msg.length + 15) / 16
  for i in [0:blocks] do
    let blk := (msg.drop (i * 16)).take 16
    let n := natLE blk + 2 ^ (8 * blk.length)
    acc := ((acc + n) * r) % p
  return natToLE ((acc + s) % 2 ^ 128) 16

private def chacha20Poly1305Tag (otk aad ct : Bytes) : Bytes :=
  let macData := pad16 aad ++ pad16 ct ++
    natToLE aad.length 8 ++ natToLE ct.length 8
  poly1305 otk macData

/-- ChaCha20-Poly1305 seal (RFC 8439 §2.8): ciphertext followed by the 16-byte tag. -/
def chacha20Poly1305Seal (key nonce aad plaintext : Bytes) : Bytes :=
  let otk := (chachaBlock key 0 nonce).take 32
  let ct := chacha20Xor key 1 nonce plaintext
  ct ++ chacha20Poly1305Tag otk aad ct

/-- ChaCha20-Poly1305 open, refusing a short input or a tag mismatch. -/
def chacha20Poly1305Open (key nonce aad ciphertext : Bytes) :
    Except CryptoError Bytes :=
  if ciphertext.length < 16 then .error .authenticationFailed
  else
    let ct := ciphertext.take (ciphertext.length - 16)
    let tag := ciphertext.drop (ciphertext.length - 16)
    let otk := (chachaBlock key 0 nonce).take 32
    if chacha20Poly1305Tag otk aad ct == tag then
      .ok (chacha20Xor key 1 nonce ct)
    else
      .error .authenticationFailed

/-- Deterministic pure-Lean reference primitives for the check executable. -/
def testPrimitives : CryptoPrimitives where
  hkdfExtract := fun salt ikm => .ok (hkdfExtract salt ikm)
  hkdfExpandLabel := fun secret label len =>
    if len > 255 * 32 then .error .invalidOutputLength
    else .ok (hkdfExpandLabelBytes secret label len)
  aeadSeal := fun alg key nonce aad plaintext =>
    if key.length ≠ alg.keyLength then .error .invalidKeyLength
    else if nonce.length ≠ alg.ivLength then .error .invalidIvLength
    else
      match alg with
      | .aes128Gcm => .ok (aesGcmSeal key nonce aad plaintext)
      | .chacha20Poly1305 => .ok (chacha20Poly1305Seal key nonce aad plaintext)
  aeadOpen := fun alg key nonce aad ciphertext =>
    if key.length ≠ alg.keyLength then .error .invalidKeyLength
    else if nonce.length ≠ alg.ivLength then .error .invalidIvLength
    else if ciphertext.length < alg.tagLength then .error .authenticationFailed
    else
      match alg with
      | .aes128Gcm => aesGcmOpen key nonce aad ciphertext
      | .chacha20Poly1305 => chacha20Poly1305Open key nonce aad ciphertext
  headerMask := fun alg hpKey sample =>
    if hpKey.length ≠ alg.hpKeyLength then .error .invalidHpKeyLength
    else if sample.length ≠ alg.sampleLength then .error .invalidSampleLength
    else
      match alg with
      | .aes128Gcm => .ok ((aesEcbBlock hpKey sample).take 5)
      | .chacha20Poly1305 =>
          let arr := sample.toArray
          let counter := (leWord32 arr 0).toNat
          let nonce := (sample.drop 4).take 12
          .ok ((chachaBlock hpKey counter nonce).take 5)
  randomBytes := fun n => pure (.ok (List.replicate n (0 : UInt8)))

end TestCrypto
end QuicCheck

namespace QuicCheck
namespace Vectors
namespace Crypto

open Quic
open QuicCheck
open QuicCheck.TestCrypto

private def hb (s : String) : Bytes := hexBytes s

private def a1InitialSalt : Bytes := hb "38762cf7f55934b34d179ae6a4c80cadccbb7f0a"
private def a1Cid : Bytes := hb "8394c8f03e515708"
private def a1InitialSecret : Bytes :=
  hb "7db5df06e7a69e432496adedb00851923595221596ae2ae9fb8115c1e9ed0a44"
private def a1ClientSecret : Bytes :=
  hb "c00cf151ca5be075ed0ebfb5c80323c42d6b7db67881289af4008f1f6c357aea"
private def a1ClientKey : Bytes := hb "1f369613dd76d5467730efcbe3b1a22d"
private def a1ClientIv : Bytes := hb "fa044b2f42a3fd3b46fb255c"
private def a1ClientHp : Bytes := hb "9f50449e04a0e810283a1e9933adedd2"
private def a1ServerSecret : Bytes :=
  hb "3c199828fd139efd216c155ad844cc81fb82fa8d7446fa7d78be803acdda951b"
private def a1ServerKey : Bytes := hb "cf3a5331653c364c88f0f379b6067e37"
private def a1ServerIv : Bytes := hb "0ac1493ca1905853b0bba03e"
private def a1ServerHp : Bytes := hb "c206b8d9b9f0f37644430b490eeaa314"

private def a5Secret : Bytes :=
  hb "9ac312a7f877468ebe69422748ad00a15443f18203a07d6060f688f30f21632b"
private def a5Key : Bytes :=
  hb "c6d98ff3441c3fe1b2182094f69caa2ed4b716b65488960a7a984979fb23e1c8"
private def a5Iv : Bytes := hb "e0459b3474bdd0e44a41c144"
private def a5Hp : Bytes :=
  hb "25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4"
private def a5Ku : Bytes :=
  hb "1223504755036d556342ee9361d253421a826c9ecdf3c7148684b36b714881f9"
private def a5Nonce : Bytes := hb "e0459b3474bdd0e46d417eb0"
private def a5Header : Bytes := hb "4200bff4"
private def a5Plaintext : Bytes := hb "01"
private def a5Ciphertext : Bytes := hb "655e5cd55c41f69080575d7999c25a5bfb"
private def a5Sample : Bytes := hb "5e5cd55c41f69080575d7999c25a5bfb"
private def a5Mask : Bytes := hb "aefefe7d03"

def primitiveCases : List CheckCase :=
  [ checkEq "sha256/empty"
      (hb "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
      (sha256 [])
  , checkEq "sha256/abc"
      (hb "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
      (sha256 (asciiBytes "abc"))
  , checkEq "hmac-sha256/rfc4231-2"
      (hb "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843")
      (hmacSha256 (asciiBytes "Jefe")
        (asciiBytes "what do ya want for nothing?"))
  , checkEq "aes-ecb/a.2-header-mask" (.ok (hb "437b9aec36"))
      (testPrimitives.headerMask .aes128Gcm a1ClientHp
        (hb "d1b1c98dd7689fb8ec11d242b123dc9b"))
  , checkEq "aes-128-gcm/empty"
      (.ok (hb "58e2fccefa7e3061367f1d57a4e7455a"))
      (testPrimitives.aeadSeal .aes128Gcm (hb "00000000000000000000000000000000")
        (hb "000000000000000000000000") [] [])
  , checkEq "aes-128-gcm/one-block"
      (.ok (hb "0388dace60b6a392f328c2b971b2fe78ab6e47d42cec13bdf53a67b21257bddf"))
      (testPrimitives.aeadSeal .aes128Gcm (hb "00000000000000000000000000000000")
        (hb "000000000000000000000000") []
        (hb "00000000000000000000000000000000"))
  , checkEq "aes-128-gcm/aad-round-trip"
      (.ok (hb "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255"))
      (testPrimitives.aeadOpen .aes128Gcm (hb "feffe9928665731c6d6a8f9467308308")
        (hb "cafebabefacedbaddecaf888")
        (hb "feedfacedeadbeeffeedfacedeadbeefabaddad2")
        (hb "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091473f5985da80ce830cfda02da2a218a1744f4c76"))
  , checkEq "aes-128-gcm/aad-seal"
      (.ok (hb "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091473f5985da80ce830cfda02da2a218a1744f4c76"))
      (testPrimitives.aeadSeal .aes128Gcm (hb "feffe9928665731c6d6a8f9467308308")
        (hb "cafebabefacedbaddecaf888")
        (hb "feedfacedeadbeeffeedfacedeadbeefabaddad2")
        (hb "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255"))
  , checkEq "chacha20-poly1305/a.5-seal" (.ok a5Ciphertext)
      (testPrimitives.aeadSeal .chacha20Poly1305 a5Key a5Nonce a5Header a5Plaintext)
  , checkEq "chacha20-poly1305/a.5-open" (.ok a5Plaintext)
      (testPrimitives.aeadOpen .chacha20Poly1305 a5Key a5Nonce a5Header a5Ciphertext)
  , checkEq "chacha20-poly1305/a.5-header-mask" (.ok a5Mask)
      (testPrimitives.headerMask .chacha20Poly1305 a5Hp a5Sample)
  ]

def labelCases : List CheckCase :=
  [ checkEq "a.1/client-in" (hb "00200f746c73313320636c69656e7420696e00")
      (hkdfLabelBytes "client in" 32)
  , checkEq "a.1/server-in" (hb "00200f746c7331332073657276657220696e00")
      (hkdfLabelBytes "server in" 32)
  , checkEq "a.1/quic-key" (hb "00100e746c7331332071756963206b657900")
      (hkdfLabelBytes "quic key" 16)
  , checkEq "a.1/quic-iv" (hb "000c0d746c733133207175696320697600")
      (hkdfLabelBytes "quic iv" 12)
  , checkEq "a.1/quic-hp" (hb "00100d746c733133207175696320687000")
      (hkdfLabelBytes "quic hp" 16)
  ]

def a1Cases : List CheckCase :=
  let initial := hkdfExtract a1InitialSalt a1Cid
  let clientSecret := hkdfExpandLabelBytes initial "client in" 32
  let serverSecret := hkdfExpandLabelBytes initial "server in" 32
  [ checkEq "initial-secret" a1InitialSecret initial
  , checkEq "client-initial-secret" a1ClientSecret clientSecret
  , checkEq "client-key" a1ClientKey (hkdfExpandLabelBytes clientSecret "quic key" 16)
  , checkEq "client-iv" a1ClientIv (hkdfExpandLabelBytes clientSecret "quic iv" 12)
  , checkEq "client-hp" a1ClientHp (hkdfExpandLabelBytes clientSecret "quic hp" 16)
  , checkEq "server-initial-secret" a1ServerSecret serverSecret
  , checkEq "server-key" a1ServerKey (hkdfExpandLabelBytes serverSecret "quic key" 16)
  , checkEq "server-iv" a1ServerIv (hkdfExpandLabelBytes serverSecret "quic iv" 12)
  , checkEq "server-hp" a1ServerHp (hkdfExpandLabelBytes serverSecret "quic hp" 16)
  ]

def a5Cases : List CheckCase :=
  [ checkEq "key" a5Key (hkdfExpandLabelBytes a5Secret "quic key" 32)
  , checkEq "iv" a5Iv (hkdfExpandLabelBytes a5Secret "quic iv" 12)
  , checkEq "hp" a5Hp (hkdfExpandLabelBytes a5Secret "quic hp" 32)
  , checkEq "ku" a5Ku (hkdfExpandLabelBytes a5Secret "quic ku" 32)
  , checkEq "nonce" a5Nonce (nonceBytes a5Iv 654360564)
  ]

def groups : List CheckGroup :=
  [ { name := "crypto/primitives", cases := primitiveCases }
  , { name := "crypto/rfc9001-labels", cases := labelCases }
  , { name := "crypto/rfc9001-a1", cases := a1Cases }
  , { name := "crypto/rfc9001-a5", cases := a5Cases }
  ]

end Crypto
end Vectors
end QuicCheck
