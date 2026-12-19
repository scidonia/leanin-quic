import Quic
import QuicCrypto
import Check

/-!
# Public-API behavior contract helpers

Scenario-local hexadecimal decoding, byte-sequence helpers, and exact-value comparisons for
the `quic-crypto` behavior groups under `check/Contracts/`. Kept independent of the
vector-check support so the behavior assertions do not depend on coder-owned vector helpers.
-/

namespace QuicCryptoCheck
namespace Contracts
namespace Support

open Quic

private def hexDigitVal (c : Char) : Nat :=
  let n := c.toNat
  if n >= 48 && n <= 57 then n - 48
  else if n >= 97 && n <= 102 then n - 97 + 10
  else if n >= 65 && n <= 70 then n - 65 + 10
  else 0

/-- Decode a hexadecimal string into bytes. -/
def hexBytes (s : String) : Bytes :=
  let cs := (s.toList.filter (fun c =>
    ('0' ≤ c ∧ c ≤ '9') ∨ ('a' ≤ c ∧ c ≤ 'f') ∨ ('A' ≤ c ∧ c ≤ 'F'))).toArray
  let rec go (i : Nat) : Bytes :=
    if i + 1 < cs.size then
      UInt8.ofNat (hexDigitVal cs[i]! * 16 + hexDigitVal cs[i + 1]!) :: go (i + 2)
    else
      []
  go 0

/-- Exact byte-sequence equality, reporting both operands on failure. -/
def checkBytesEq (label : String) (expected observed : Bytes) : CheckCase :=
  checkEq label expected observed

/-- Exact equality on a full `Except CryptoError Bytes` result. -/
def checkResultEq (label : String)
    (expected observed : Except Quic.CryptoError Bytes) : CheckCase :=
  checkEq label expected observed

/-- `count` consecutive bytes starting at `start`. -/
def bytesRange (start count : Nat) : Bytes :=
  (List.range count).map (fun i => UInt8.ofNat (start + i))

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

/-- The length of a successful byte result, or `none` on refusal. -/
def resultLength {ε : Type} : Except ε Bytes → Option Nat
  | .ok bytes => some bytes.length
  | .error _ => none

/-- The first `n` bytes of a successful result, or `none` on refusal. -/
def resultTake {ε : Type} : Except ε Bytes → Nat → Option Bytes
  | .ok bytes, n => some (bytes.take n)
  | .error _, _ => none

end Support
end Contracts
end QuicCryptoCheck
