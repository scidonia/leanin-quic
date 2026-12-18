import Quic
import QuicCheck.Check

/-!
# Behavior contracts for `Quic.Varint`

Public-API contract scenarios for the variable-length integer codec: canonical known-answer
vectors with exact bytes, decoded values and preserved suffixes, and malformed inputs refused
with typed errors beside valid controls in the same run.
-/

namespace QuicCheck
namespace Contracts
namespace Varint

open Quic
open QuicCheck

private def v (n : Nat) (hn : n < 2 ^ 62) : Varint :=
  ⟨n, hn⟩

private def okResult (value : Varint) (rest : Bytes) :
    Except CodecError (Varint × Bytes) :=
  .ok (value, rest)

private def errorResult (err : CodecError) :
    Except CodecError (Varint × Bytes) :=
  .error err

private def roundTrip (label : String) (n : Nat) (hn : n < 2 ^ 62) (bytes : Bytes) :
    List CheckCase :=
  let value := v n hn
  [ checkEq s!"{label}/encode" bytes (Varint.encode value)
  , checkEq s!"{label}/decode" (okResult value []) (Varint.decode bytes)
  , checkEq s!"{label}/decode-suffix" (okResult value [0xAA, 0xBB])
      (Varint.decode (bytes ++ [0xAA, 0xBB]))
  ]

/-- RFC 9000 §16/A.1 sample values, size-class boundaries, and `ofNat?` overflow refusal. -/
def canonicalCases : List CheckCase :=
  roundTrip "0" 0 (by omega) [0x00] ++
  roundTrip "37" 37 (by omega) [0x25] ++
  roundTrip "15293" 15293 (by omega) [0x7B, 0xBD] ++
  roundTrip "494878333" 494878333 (by omega) [0x9D, 0x7F, 0x3E, 0x7D] ++
  roundTrip "151288809941952652" 151288809941952652 (by omega)
    [0xC2, 0x19, 0x7C, 0x5E, 0xFF, 0x14, 0xE8, 0x8C] ++
  roundTrip "63" 63 (by omega) [0x3F] ++
  roundTrip "64" 64 (by omega) [0x40, 0x40] ++
  roundTrip "16383" 16383 (by omega) [0x7F, 0xFF] ++
  roundTrip "16384" 16384 (by omega) [0x80, 0x00, 0x40, 0x00] ++
  roundTrip "2^30-1" 1073741823 (by omega) [0xBF, 0xFF, 0xFF, 0xFF] ++
  roundTrip "2^30" 1073741824 (by omega)
    [0xC0, 0x00, 0x00, 0x00, 0x40, 0x00, 0x00, 0x00] ++
  [ checkEq "ofNat?/2^62"
      (.error .overflow : Except CodecError Varint)
      (Varint.ofNat? 4611686018427387904) ]

/-- Truncated and non-canonical inputs refused beside valid controls in the same run. -/
def malformedCases : List CheckCase :=
  [ checkEq "truncated/empty" (errorResult .truncated) (Varint.decode [])
  , checkEq "truncated/2-byte-0" (errorResult .truncated) (Varint.decode [0x40])
  , checkEq "truncated/4-byte-1-byte" (errorResult .truncated)
      (Varint.decode [0x80, 0x00])
  , checkEq "truncated/4-byte-2-bytes" (errorResult .truncated)
      (Varint.decode [0x80, 0x00, 0x00])
  , checkEq "truncated/8-byte-6-bytes" (errorResult .truncated)
      (Varint.decode [0xC0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
  , checkEq "non-canonical/2-byte-0" (errorResult .nonCanonical)
      (Varint.decode [0x40, 0x00])
  , checkEq "non-canonical/2-byte-37" (errorResult .nonCanonical)
      (Varint.decode [0x40, 0x25])
  , checkEq "non-canonical/4-byte-37" (errorResult .nonCanonical)
      (Varint.decode [0x80, 0x00, 0x00, 0x25])
  , checkEq "non-canonical/8-byte-2^30-1" (errorResult .nonCanonical)
      (Varint.decode [0xC0, 0x00, 0x00, 0x00, 0x3F, 0xFF, 0xFF, 0xFF])
  -- Valid controls in the same run as the malformed inputs.
  , checkEq "control/1-byte-37" (okResult (v 37 (by omega)) []) (Varint.decode [0x25])
  , checkEq "control/2-byte-64" (okResult (v 64 (by omega)) []) (Varint.decode [0x40, 0x40])
  , checkEq "control/4-byte-16384" (okResult (v 16384 (by omega)) [])
      (Varint.decode [0x80, 0x00, 0x40, 0x00])
  , checkEq "control/8-byte-2^30" (okResult (v 1073741824 (by omega)) [])
      (Varint.decode [0xC0, 0x00, 0x00, 0x00, 0x40, 0x00, 0x00, 0x00])
  ]

def groups : List CheckGroup :=
  [ { name := "contract/varint/canonical", cases := canonicalCases }
  , { name := "contract/varint/malformed", cases := malformedCases }
  ]

end Varint
end Contracts
end QuicCheck
