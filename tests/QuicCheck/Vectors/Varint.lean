import Quic
import QuicCheck.Check

/-!
# Variable-length integer check vectors

RFC 9000 §16 and Appendix A.1 known-answer vectors, size-class boundary cases, and malformed
inputs with valid controls in the same run.
-/

namespace QuicCheck
namespace Vectors
namespace Varint

open Quic
open QuicCheck

private def v (n : Nat) (hn : n < 2 ^ 62) : Varint :=
  ⟨n, hn⟩

private def decodeResult (_input : Bytes) (v : Varint) (rest : Bytes) :
    Except CodecError (Varint × Bytes) :=
  .ok (v, rest)

private def decodeError (_input : Bytes) (err : CodecError) :
    Except CodecError (Varint × Bytes) :=
  .error err

private def ofNatOk (v : Varint) : Except CodecError Varint :=
  .ok v

private def ofNatOverflow : Except CodecError Varint :=
  .error .overflow

private def vector (label : String) (n : Nat) (hn : n < 2 ^ 62) (bytes : Bytes) :
    List CheckCase :=
  let value := v n hn
  [ checkEq s!"{label}/encode" bytes (Varint.encode value)
  , checkEq s!"{label}/decode" (decodeResult bytes value []) (Varint.decode bytes)
  , checkEq s!"{label}/decode-remaining"
      (decodeResult (bytes ++ [0xAA, 0xBB]) value [0xAA, 0xBB])
      (Varint.decode (bytes ++ [0xAA, 0xBB]))
  ]

/-- RFC 9000 Appendix A.1 sample values and the §16 size classes. -/
def rfc9000Cases : List CheckCase :=
  vector "0" 0 (by omega) [0x00] ++
  vector "37" 37 (by omega) [0x25] ++
  vector "15293" 15293 (by omega) [0x7B, 0xBD] ++
  vector "494878333" 494878333 (by omega) [0x9D, 0x7F, 0x3E, 0x7D] ++
  vector "151288809941952652" 151288809941952652 (by omega)
    [0xC2, 0x19, 0x7C, 0x5E, 0xFF, 0x14, 0xE8, 0x8C] ++
  vector "2^62-1" 4611686018427387903 (by omega)
    [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]

/-- Values on both sides of each 1/2/4/8-byte encoding boundary. -/
def boundaryCases : List CheckCase :=
  vector "63" 63 (by omega) [0x3F] ++
  vector "64" 64 (by omega) [0x40, 0x40] ++
  vector "16383" 16383 (by omega) [0x7F, 0xFF] ++
  vector "16384" 16384 (by omega) [0x80, 0x00, 0x40, 0x00] ++
  vector "2^30-1" 1073741823 (by omega) [0xBF, 0xFF, 0xFF, 0xFF] ++
  vector "2^30" 1073741824 (by omega)
    [0xC0, 0x00, 0x00, 0x00, 0x40, 0x00, 0x00, 0x00]

/-- Malformed inputs and valid controls: truncated forms, non-canonical widths, and overflow. -/
def malformedCases : List CheckCase :=
  [ checkEq "truncated/empty" (decodeError [] .truncated) (Varint.decode [])
  , checkEq "truncated/2-byte-0" (decodeError [0x40] .truncated)
      (Varint.decode [0x40])
  , checkEq "truncated/2-byte-1" (decodeError [0x7F] .truncated)
      (Varint.decode [0x7F])
  , checkEq "truncated/4-byte-0" (decodeError [0x80] .truncated)
      (Varint.decode [0x80])
  , checkEq "truncated/4-byte-2" (decodeError [0x80, 0x00] .truncated)
      (Varint.decode [0x80, 0x00])
  , checkEq "truncated/4-byte-3" (decodeError [0x80, 0x00, 0x00] .truncated)
      (Varint.decode [0x80, 0x00, 0x00])
  , checkEq "truncated/8-byte-length-bit-0" (decodeError [0xC0] .truncated)
      (Varint.decode [0xC0])
  , checkEq "truncated/8-byte-length-bit-6" (decodeError [0xC0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] .truncated)
      (Varint.decode [0xC0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
  , checkEq "truncated/8-byte-max-prefix-7-bytes"
      (decodeError [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF] .truncated)
      (Varint.decode [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF])
  , checkEq "non-canonical/2-byte-value-0" (decodeError [0x40, 0x00] .nonCanonical)
      (Varint.decode [0x40, 0x00])
  , checkEq "non-canonical/2-byte-value-37" (decodeError [0x40, 0x25] .nonCanonical)
      (Varint.decode [0x40, 0x25])
  , checkEq "non-canonical/2-byte-value-63" (decodeError [0x40, 0x3F] .nonCanonical)
      (Varint.decode [0x40, 0x3F])
  , checkEq "non-canonical/4-byte-value-0"
      (decodeError [0x80, 0x00, 0x00, 0x00] .nonCanonical)
      (Varint.decode [0x80, 0x00, 0x00, 0x00])
  , checkEq "non-canonical/4-byte-value-37"
      (decodeError [0x80, 0x00, 0x00, 0x25] .nonCanonical)
      (Varint.decode [0x80, 0x00, 0x00, 0x25])
  , checkEq "non-canonical/4-byte-value-15293"
      (decodeError [0x80, 0x00, 0x3B, 0xBD] .nonCanonical)
      (Varint.decode [0x80, 0x00, 0x3B, 0xBD])
  , checkEq "non-canonical/8-byte-value-0"
      (decodeError [0xC0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] .nonCanonical)
      (Varint.decode [0xC0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
  , checkEq "non-canonical/8-byte-value-37"
      (decodeError [0xC0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x25] .nonCanonical)
      (Varint.decode [0xC0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x25])
  , checkEq "non-canonical/8-byte-value-2^30-1"
      (decodeError [0xC0, 0x00, 0x00, 0x00, 0x3F, 0xFF, 0xFF, 0xFF] .nonCanonical)
      (Varint.decode [0xC0, 0x00, 0x00, 0x00, 0x3F, 0xFF, 0xFF, 0xFF])
  -- Valid controls in the same run as the malformed inputs.
  , checkEq "control/2-byte-value-64" (decodeResult [0x40, 0x40] (v 64 (by omega)) [])
      (Varint.decode [0x40, 0x40])
  , checkEq "control/4-byte-value-16384" (decodeResult [0x80, 0x00, 0x40, 0x00] (v 16384 (by omega)) [])
      (Varint.decode [0x80, 0x00, 0x40, 0x00])
  , checkEq "control/8-byte-value-2^30"
      (decodeResult [0xC0, 0x00, 0x00, 0x00, 0x40, 0x00, 0x00, 0x00] (v 1073741824 (by omega)) [])
      (Varint.decode [0xC0, 0x00, 0x00, 0x00, 0x40, 0x00, 0x00, 0x00])
  , checkEq "control/8-byte-max-valid"
      (decodeResult [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]
        (v 4611686018427387903 (by omega)) [])
      (Varint.decode [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF])
  ]

/-- Constructing a varint refuses values at or above `2^62`. -/
def overflowCases : List CheckCase :=
  [ checkEq "ofNat?/2^62" ofNatOverflow (Varint.ofNat? 4611686018427387904)
  , checkEq "ofNat?/2^62-1"
      (ofNatOk (v 4611686018427387903 (by omega)))
      (Varint.ofNat? 4611686018427387903)
  ]

def groups : List CheckGroup :=
  [ { name := "varint/rfc9000", cases := rfc9000Cases }
  , { name := "varint/boundaries", cases := boundaryCases }
  , { name := "varint/malformed", cases := malformedCases }
  , { name := "varint/overflow", cases := overflowCases }
  ]

end Varint
end Vectors
end QuicCheck
