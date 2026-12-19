import QuicCrypto
import Check

/-!
# Vector check support

Hexadecimal conversion and small byte-sequence helpers shared by the vector groups under
`check/Vectors/`. Failure details print hexadecimal bytes and error names rather than raw
byte lists.
-/

namespace QuicCryptoCheck
namespace Vectors
namespace Support

open Quic

private def hexDigitVal (c : Char) : Nat :=
  let n := c.toNat
  if n >= 48 && n <= 57 then n - 48
  else if n >= 97 && n <= 102 then n - 97 + 10
  else if n >= 65 && n <= 70 then n - 65 + 10
  else 0

/-- Decode a hexadecimal string into bytes (non-hexadecimal characters are ignored). -/
def hexBytes (s : String) : Bytes :=
  let cs := (s.toList.filter (fun c =>
    ('0' ≤ c ∧ c ≤ '9') ∨ ('a' ≤ c ∧ c ≤ 'f') ∨ ('A' ≤ c ∧ c ≤ 'F'))).toArray
  let rec go (i : Nat) : Bytes :=
    if i + 1 < cs.size then
      UInt8.ofNat (hexDigitVal cs[i]! * 16 + hexDigitVal cs[i + 1]!) :: go (i + 2)
    else
      []
  go 0

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Lowercase hexadecimal text for a byte sequence. -/
def hexOfBytes (bytes : Bytes) : String :=
  String.ofList (bytes.flatMap fun b =>
    let n := b.toNat
    [hexDigit (n / 16), hexDigit (n % 16)])

private def byteOf (n : Nat) : UInt8 := UInt8.ofNat n

/-- `count` consecutive bytes starting at `start`. -/
def bytesRange (start count : Nat) : Bytes :=
  (List.range count).map (fun i => byteOf (start + i))

/-- `count` copies of `value`. -/
def repeatByte (count : Nat) (value : UInt8) : Bytes :=
  List.replicate count value

/-- The length-`length` slice starting at `start` of `bytes`. -/
def sliceBytes (bytes : Bytes) (start length : Nat) : Bytes :=
  (bytes.drop start).take length

/-- Flip every bit of the byte at `index`, leaving the sequence unchanged when out of range. -/
def flipByteAt (bytes : Bytes) (index : Nat) : Bytes :=
  match index, bytes with
  | 0, b :: rest => (b ^^^ 0xff) :: rest
  | i + 1, b :: rest => b :: flipByteAt rest i
  | _, _ => bytes

/-- The little-endian `UInt32` from the first four bytes of `bytes`, or 0 if shorter. -/
def littleEndian32 (bytes : Bytes) : UInt32 :=
  match bytes with
  | b0 :: b1 :: b2 :: b3 :: _ =>
      b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
        (b3.toUInt32 <<< 24)
  | _ => 0

/-- Extract the bytes from a successful result, or empty bytes on refusal. -/
def okOrEmpty {ε : Type} : Except ε Bytes → Bytes
  | .ok bytes => bytes
  | .error _ => []

/-- Text form of a byte-result: hexadecimal bytes on success, `error:<name>` on refusal. -/
def resultText {ε : Type} [Repr ε] : Except ε Bytes → String
  | .ok bytes => hexOfBytes bytes
  | .error err => s!"error:{reprStr err}"

/-- Check bytes against an expected hexadecimal byte string. -/
def checkBytesEq (label expectedHex : String) (observed : Bytes) : CheckCase :=
  checkEq label expectedHex (hexOfBytes observed)

/-- Check a successful result against an expected hexadecimal byte string. -/
def checkOkHex {ε : Type} [Repr ε] (label expectedHex : String)
    (observed : Except ε Bytes) : CheckCase :=
  checkEq label expectedHex (resultText observed)

/-- Check an expected refusal against an observed byte-result. -/
def checkErr {ε : Type} [Repr ε] (label : String) (expected : ε)
    (observed : Except ε Bytes) : CheckCase :=
  checkEq label (resultText (.error expected)) (resultText observed)

/-- Check that a byte-result succeeds with exactly `expectedSize` bytes. -/
def checkResultSize {ε : Type} [Repr ε] (label : String) (expectedSize : Nat)
    (observed : Except ε Bytes) : CheckCase :=
  match observed with
  | .ok bytes => checkEq label expectedSize bytes.length
  | .error _ => checkEq label s!"ok-length:{expectedSize}" (resultText observed)

end Support
end Vectors
end QuicCryptoCheck
