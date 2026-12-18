import Quic
import QuicCheck.Check

/-!
# Behavior contracts for `Quic.PacketNumber`

Public-API contract scenarios for packet-number length selection, truncation and RFC 9000
§17.1 / Appendix A.2–A.3 reconstruction: half-window and wrap boundaries, 1..4-byte encoding
vectors, round-trips, and bounded out-of-range inputs beside valid controls in the same run.
-/

namespace QuicCheck
namespace Contracts
namespace PacketNumber

open Quic
open QuicCheck

/-- RFC 9000 §17.1 / Appendix A.2 width selection at half-window and no-acknowledgement
boundaries. -/
def lengthCases : List CheckCase :=
  [ checkEq "boundary/diff-128" 1 (packetNumberLength 1128 (some 1000))
  , checkEq "boundary/diff-129" 2 (packetNumberLength 1129 (some 1000))
  , checkEq "boundary/diff-32768" 2 (packetNumberLength 33768 (some 1000))
  , checkEq "boundary/diff-32769" 3 (packetNumberLength 33769 (some 1000))
  , checkEq "boundary/diff-8388608" 3 (packetNumberLength 8389608 (some 1000))
  , checkEq "boundary/diff-8388609" 4 (packetNumberLength 8389609 (some 1000))
  , checkEq "none/full-127" 1 (packetNumberLength 127 none)
  , checkEq "none/full-128" 2 (packetNumberLength 128 none)
  -- RFC 9000 §17.1 example: largest 0xabe8b3, next 0xac5c02 selects two bytes.
  , checkEq "rfc9000/0xabe8b3-to-0xac5c02" 2
      (packetNumberLength 0xAC5C02 (some 0xABE8B3))
  -- The selected width never exceeds four bytes across the packet-number space.
  , checkEq "none/max-full" 4 (packetNumberLength 4611686018427387903 none)
  ]

/-- 1/2/3/4-byte truncation vectors (RFC 9000 Appendix A.2). -/
def encodeCases : List CheckCase :=
  [ checkEq "1-byte/0x1234" 0x34 (encodePacketNumber 0x1234 1)
  , checkEq "1-byte/0xABCD12" 0x12 (encodePacketNumber 0xABCD12 1)
  , checkEq "2-byte/0x123456" 0x3456 (encodePacketNumber 0x123456 2)
  , checkEq "2-byte/0xABCDEF01" 0xEF01 (encodePacketNumber 0xABCDEF01 2)
  , checkEq "3-byte/0x12345678" 0x345678 (encodePacketNumber 0x12345678 3)
  , checkEq "4-byte/0x123456789A" 0x3456789A (encodePacketNumber 0x123456789A 4)
  , checkEq "4-byte/max-full" 0xFFFFFFFF (encodePacketNumber 4611686018427387903 4)
  ]

/-- Reconstruction vectors for each encoded width, including the RFC 9000 Appendix A.3
example, wrap boundaries, and the upper end of the 62-bit packet-number space. -/
def decodeCases : List CheckCase :=
  [ checkEq "2-byte/rfc9000-appendix-A3" 0xA82F324C
      (decodePacketNumber 0xA82F30EA 0x324C 2)
  , checkEq "1-byte/wrap-add" 256 (decodePacketNumber 254 0 1)
  , checkEq "1-byte/wrap-sub" 255 (decodePacketNumber 255 255 1)
  , checkEq "2-byte/wrap-add" 0x10000 (decodePacketNumber 0xFFFE 0 2)
  , checkEq "3-byte/wrap-add" 0x1000000 (decodePacketNumber 0xFFFFFE 0 3)
  , checkEq "4-byte/wrap-add" 0x100000000 (decodePacketNumber 0xFFFFFFFE 0 4)
  , checkEq "high/near-2^62" 4611686018427387903
      (decodePacketNumber 4611686018427387902 255 1)
  ]

/-- Encode/decode round-trips at each width boundary and near `2^62 - 1`, paired with the
length selection that chooses that width. -/
def windowCases : List CheckCase :=
  [ checkEq "1-byte/boundary-length" 1 (packetNumberLength 1128 (some 1000))
  , checkEq "1-byte/boundary-roundtrip" 1128
      (decodePacketNumber 1000 (encodePacketNumber 1128 1) 1)
  , checkEq "2-byte/boundary-length" 2 (packetNumberLength 1129 (some 1000))
  , checkEq "2-byte/boundary-roundtrip" 1129
      (decodePacketNumber 1000 (encodePacketNumber 1129 2) 2)
  , checkEq "2-byte/half-window-length" 2 (packetNumberLength 33768 (some 1000))
  , checkEq "2-byte/half-window-roundtrip" 33768
      (decodePacketNumber 1000 (encodePacketNumber 33768 2) 2)
  , checkEq "3-byte/boundary-length" 3 (packetNumberLength 33769 (some 1000))
  , checkEq "3-byte/boundary-roundtrip" 33769
      (decodePacketNumber 1000 (encodePacketNumber 33769 3) 3)
  , checkEq "3-byte/half-window-length" 3 (packetNumberLength 8389608 (some 1000))
  , checkEq "3-byte/half-window-roundtrip" 8389608
      (decodePacketNumber 1000 (encodePacketNumber 8389608 3) 3)
  , checkEq "4-byte/boundary-length" 4 (packetNumberLength 8389609 (some 1000))
  , checkEq "4-byte/boundary-roundtrip" 8389609
      (decodePacketNumber 1000 (encodePacketNumber 8389609 4) 4)
  , checkEq "4-byte/half-window-length" 4 (packetNumberLength 2147484648 (some 1000))
  , checkEq "4-byte/half-window-roundtrip" 2147484648
      (decodePacketNumber 1000 (encodePacketNumber 2147484648 4) 4)
  , checkEq "high/near-2^62-roundtrip" 4611686018427387903
      (decodePacketNumber 4611686018427387902
        (encodePacketNumber 4611686018427387903 1) 1)
  ]

/-- Out-of-range widths, truncated values wider than the selected width, and the upper
acknowledgement boundary are bounded as documented, with valid controls in the same run. -/
def boundsCases : List CheckCase :=
  [ checkEq "encode/width-0-as-1" 0x34 (encodePacketNumber 0x1234 0)
  , checkEq "encode/width-5-as-4" 0x3456789A (encodePacketNumber 0x123456789A 5)
  , checkEq "decode/width-0-as-1" 256 (decodePacketNumber 254 0 0)
  , checkEq "decode/width-5-as-4" 0 (decodePacketNumber 254 0 5)
  , checkEq "decode/truncated-256-masked" 256 (decodePacketNumber 255 256 1)
  , checkEq "decode/truncated-0x1FF-masked" 255 (decodePacketNumber 255 0x1FF 1)
  , checkEq "decode/largest-2^62-1" 255 (decodePacketNumber 4611686018427387903 255 1)
  , checkBool "decode/width-0-below-2^62"
      (decodePacketNumber 254 0 0 < 2 ^ 62)
  , checkBool "decode/width-5-below-2^62"
      (decodePacketNumber 254 0 5 < 2 ^ 62)
  , checkBool "decode/truncated-256-below-2^62"
      (decodePacketNumber 255 256 1 < 2 ^ 62)
  , checkBool "decode/truncated-0x1FF-below-2^62"
      (decodePacketNumber 255 0x1FF 1 < 2 ^ 62)
  , checkBool "decode/largest-2^62-1-below-2^62"
      (decodePacketNumber 4611686018427387903 255 1 < 2 ^ 62)
  , checkEq "length/acked-equals-full" 1 (packetNumberLength 100 (some 100))
  , checkEq "length/acked-above-full" 1 (packetNumberLength 100 (some 200))
  -- Valid controls in the same run.
  , checkEq "control/length" 1 (packetNumberLength 1128 (some 1000))
  , checkEq "control/encode" 0x12345678 (encodePacketNumber 0x12345678 4)
  , checkEq "control/decode" 0xA82F324C (decodePacketNumber 0xA82F30EA 0x324C 2)
  , checkEq "control/high-near-2^62" 4611686018427387903
      (decodePacketNumber 4611686018427387902 255 1)
  ]

def groups : List CheckGroup :=
  [ { name := "contract/packetnumber/round-trip"
      cases := lengthCases ++ encodeCases ++ decodeCases ++ windowCases }
  , { name := "contract/packetnumber/bounds", cases := boundsCases }
  ]

end PacketNumber
end Contracts
end QuicCheck
