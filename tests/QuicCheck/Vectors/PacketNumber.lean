import Quic
import QuicCheck.Check

/-!
# Packet number check vectors

Vectors derived from RFC 9000 §17.1 and Appendix A.2–A.3 for length selection, 1/2/3/4-byte
truncation and reconstruction, window boundary cases, and bounded out-of-range inputs with valid
controls in the same run.
-/

namespace QuicCheck
namespace Vectors
namespace PacketNumber

open Quic
open QuicCheck

/-- RFC 9000 Appendix A.2 width selection at the half-window boundaries. -/
def lengthCases : List CheckCase :=
  [ checkEq "none/full-0" 1 (packetNumberLength 0 none)
  , checkEq "none/full-127" 1 (packetNumberLength 127 none)
  , checkEq "none/full-128" 2 (packetNumberLength 128 none)
  , checkEq "none/full-32767" 2 (packetNumberLength 32767 none)
  , checkEq "none/full-32768" 3 (packetNumberLength 32768 none)
  , checkEq "none/full-8388607" 3 (packetNumberLength 8388607 none)
  , checkEq "none/full-8388608" 4 (packetNumberLength 8388608 none)
  , checkEq "none/max-full" 4 (packetNumberLength 4611686018427387903 none)
  , checkEq "some/diff-1" 1 (packetNumberLength 1001 (some 1000))
  , checkEq "some/diff-127" 1 (packetNumberLength 1127 (some 1000))
  , checkEq "some/diff-128" 1 (packetNumberLength 1128 (some 1000))
  , checkEq "some/diff-129" 2 (packetNumberLength 1129 (some 1000))
  , checkEq "some/diff-32767" 2 (packetNumberLength 33767 (some 1000))
  , checkEq "some/diff-32768" 2 (packetNumberLength 33768 (some 1000))
  , checkEq "some/diff-32769" 3 (packetNumberLength 33769 (some 1000))
  , checkEq "some/diff-8388607" 3 (packetNumberLength 8389607 (some 1000))
  , checkEq "some/diff-8388608" 3 (packetNumberLength 8389608 (some 1000))
  , checkEq "some/diff-8388609" 4 (packetNumberLength 8389609 (some 1000))
  -- Wide-difference vector in the §17.1 style: largest acknowledged 0xabe8b3, next 0xac5c02.
  , checkEq "wide/0xabe8b3-to-0xac5c02" 2
      (packetNumberLength 0xAC5C02 (some 0xABE8B3))
  -- Out-of-range acknowledgement inputs stay in the 1..4 range.
  , checkEq "bound/acked-equals-full" 1 (packetNumberLength 100 (some 100))
  , checkEq "bound/acked-above-full" 1 (packetNumberLength 100 (some 200))
  ]

/-- 1/2/3/4-byte truncation and bounded width handling. -/
def encodeCases : List CheckCase :=
  [ checkEq "1-byte/0" 0 (encodePacketNumber 0 1)
  , checkEq "1-byte/255" 255 (encodePacketNumber 255 1)
  , checkEq "1-byte/256-wraps" 0 (encodePacketNumber 256 1)
  , checkEq "1-byte/0x1234" 0x34 (encodePacketNumber 0x1234 1)
  , checkEq "1-byte/0xABCD12" 0x12 (encodePacketNumber 0xABCD12 1)
  , checkEq "2-byte/0x1234" 0x1234 (encodePacketNumber 0x1234 2)
  , checkEq "2-byte/0x123456" 0x3456 (encodePacketNumber 0x123456 2)
  , checkEq "2-byte/0xABCDEF01" 0xEF01 (encodePacketNumber 0xABCDEF01 2)
  , checkEq "3-byte/0x123456" 0x123456 (encodePacketNumber 0x123456 3)
  , checkEq "3-byte/0x12345678" 0x345678 (encodePacketNumber 0x12345678 3)
  , checkEq "4-byte/0x12345678" 0x12345678 (encodePacketNumber 0x12345678 4)
  , checkEq "4-byte/0x123456789A" 0x3456789A (encodePacketNumber 0x123456789A 4)
  , checkEq "4-byte/max-full" 0xFFFFFFFF (encodePacketNumber 4611686018427387903 4)
  -- Out-of-range widths are clamped to 1..4 bytes.
  , checkEq "width-0-bounded-as-1" 0x34 (encodePacketNumber 0x1234 0)
  , checkEq "width-5-bounded-as-4" 0x3456789A (encodePacketNumber 0x123456789A 5)
  , checkEq "full-at-2^62-width-1" 0 (encodePacketNumber 4611686018427387904 1)
  , checkEq "full-at-2^62-width-4" 0 (encodePacketNumber 4611686018427387904 4)
  ]

/-- Reconstruction vectors for each encoded width, including wrap and branch boundaries. -/
def decodeCases : List CheckCase :=
  [ checkEq "1-byte/zero" 0 (decodePacketNumber 0 0 1)
  , checkEq "1-byte/one" 1 (decodePacketNumber 0 1 1)
  , checkEq "1-byte/candidate-255" 255 (decodePacketNumber 0 255 1)
  , checkEq "1-byte/add-wrap" 256 (decodePacketNumber 254 0 1)
  , checkEq "1-byte/sub-wrap" 255 (decodePacketNumber 255 255 1)
  , checkEq "1-byte/sub-guard-hit" 129 (decodePacketNumber 255 129 1)
  -- 2-byte (Appendix A.3 half-window reconstruction and boundaries)
  , checkEq "2-byte/near-expected" 0xA82F324C (decodePacketNumber 0xA82F30EA 0x324C 2)
  , checkEq "2-byte/add-wrap" 0x10000 (decodePacketNumber 0xFFFE 0 2)
  , checkEq "2-byte/same-page" 0x10000 (decodePacketNumber 0xFFFF 0 2)
  , checkEq "2-byte/sub-wrap" 0xFFFF (decodePacketNumber 0xFFFF 0xFFFF 2)
  , checkEq "2-byte/candidate-max" 0xFFFF (decodePacketNumber 0 0xFFFF 2)
  -- 3-byte
  , checkEq "3-byte/add-wrap" 0x1000000 (decodePacketNumber 0xFFFFFE 0 3)
  , checkEq "3-byte/same-page" 0x1000000 (decodePacketNumber 0x1000000 0 3)
  , checkEq "3-byte/sub-wrap" 0xFFFFFF (decodePacketNumber 0x1000000 0xFFFFFF 3)
  -- 4-byte
  , checkEq "4-byte/add-wrap" 0x100000000 (decodePacketNumber 0xFFFFFFFE 0 4)
  , checkEq "4-byte/same-page" 0x100000000 (decodePacketNumber 0xFFFFFFFF 0 4)
  , checkEq "4-byte/sub-wrap" 0xFFFFFFFF (decodePacketNumber 0xFFFFFFFF 0xFFFFFFFF 4)
  -- Upper end of the 62-bit packet-number space.
  , checkEq "high/near-2^62" 4611686018427387903
      (decodePacketNumber 4611686018427387902 255 1)
  ]

/-- Encode/decode round-trips at the half-window boundary for each width, paired with the length
selection that chooses that width. -/
def windowCases : List CheckCase :=
  [ checkEq "1-byte/boundary-length" 1 (packetNumberLength 1128 (some 1000))
  , checkEq "1-byte/boundary-roundtrip" 1128
      (decodePacketNumber 1000 (encodePacketNumber 1128 1) 1)
  , checkEq "1-byte/same-page-roundtrip" 250
      (decodePacketNumber 200 (encodePacketNumber 250 1) 1)
  -- Difference 129 selects two bytes; a one-byte field near the wrap decodes to the wrong window.
  , checkEq "1-byte/over-boundary-length-2" 2 (packetNumberLength 385 (some 255))
  , checkEq "1-byte/over-boundary-roundtrip" 385
      (decodePacketNumber 255 (encodePacketNumber 385 2) 2)
  , checkEq "1-byte/over-boundary-truncated" 129
      (decodePacketNumber 255 (encodePacketNumber 385 1) 1)
  -- 2-byte boundary: difference 32768.
  , checkEq "2-byte/boundary-length" 2 (packetNumberLength 33768 (some 1000))
  , checkEq "2-byte/boundary-roundtrip" 33768
      (decodePacketNumber 1000 (encodePacketNumber 33768 2) 2)
  , checkEq "2-byte/wrap-roundtrip" 131072
      (decodePacketNumber 98304 (encodePacketNumber 131072 2) 2)
  -- 3-byte boundary: difference 8388608.
  , checkEq "3-byte/boundary-length" 3 (packetNumberLength 8389608 (some 1000))
  , checkEq "3-byte/boundary-roundtrip" 8389608
      (decodePacketNumber 1000 (encodePacketNumber 8389608 3) 3)
  -- 4-byte boundary: difference 2^31.
  , checkEq "4-byte/boundary-length" 4
      (packetNumberLength 2147484648 (some 1000))
  , checkEq "4-byte/boundary-roundtrip" 2147484648
      (decodePacketNumber 1000 (encodePacketNumber 2147484648 4) 4)
  , checkEq "4-byte/wrap-roundtrip" 6442450942
      (decodePacketNumber 4294967294 (encodePacketNumber 6442450942 4) 4)
  ]

/-- Out-of-range inputs are bounded as documented, beside valid controls in the same run. -/
def boundsCases : List CheckCase :=
  [ checkEq "width-0/decode-as-1" 256 (decodePacketNumber 254 0 0)
  , checkEq "width-5/decode-as-4" 0 (decodePacketNumber 254 0 5)
  , checkEq "truncated/256-masked" 256 (decodePacketNumber 255 256 1)
  , checkEq "truncated/0x1FF-masked" 255 (decodePacketNumber 255 0x1FF 1)
  , checkEq "largest-2^62-1/bounded" 255
      (decodePacketNumber 4611686018427387903 255 1)
  -- Valid controls in the same run.
  , checkEq "control/length" 1 (packetNumberLength 1128 (some 1000))
  , checkEq "control/encode" 0x12345678 (encodePacketNumber 0x12345678 4)
  , checkEq "control/decode" 0xA82F324C (decodePacketNumber 0xA82F30EA 0x324C 2)
  , checkEq "control/high-near-2^62" 4611686018427387903
      (decodePacketNumber 4611686018427387902 255 1)
  ]

def groups : List CheckGroup :=
  [ { name := "packetnumber/length", cases := lengthCases }
  , { name := "packetnumber/encode", cases := encodeCases }
  , { name := "packetnumber/decode", cases := decodeCases }
  , { name := "packetnumber/window", cases := windowCases }
  , { name := "packetnumber/bounds", cases := boundsCases }
  ]

end PacketNumber
end Vectors
end QuicCheck
