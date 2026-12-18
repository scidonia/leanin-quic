import Quic
import QuicCheck.Check

/-!
# Behavior contracts for `Quic.Packet`

Public-API contract scenarios for the QUIC v1 long and short packet header codec:
exact wire encodings and decoded header/body/trailing bytes for every long header type
and the short header, typed refusals for malformed wire inputs and structurally invalid
headers, and valid controls in the same runs.
-/

namespace QuicCheck
namespace Contracts
namespace Packet

open Quic
open QuicCheck

private def lh (t : LongHeaderType) (v : Nat) (dcid scid token tag : Bytes)
    (pnLength pn payloadLength : Nat) : LongHeader :=
  LongHeader.mk t v dcid scid token tag pnLength pn payloadLength

private def sh (dcid : Bytes) (spin keyPhase : Bool) (pnLength pn : Nat) : ShortHeader :=
  ShortHeader.mk dcid spin keyPhase pnLength pn

private def zeros (n : Nat) : Bytes := List.replicate n (0 : UInt8)

private def longOk (h : LongHeader) (body rest : Bytes) :
    Except CodecError (LongHeader × Bytes × Bytes) :=
  .ok (h, body, rest)

private def longErr (e : CodecError) : Except CodecError (LongHeader × Bytes × Bytes) :=
  .error e

private def shortOk (h : ShortHeader) (payload : Bytes) :
    Except CodecError (ShortHeader × Bytes) :=
  .ok (h, payload)

private def shortErr (e : CodecError) : Except CodecError (ShortHeader × Bytes) :=
  .error e

private def encLongErr (e : CodecError) : Except CodecError Bytes :=
  .error e

private def encShortErr (e : CodecError) : Except CodecError Bytes :=
  .error e

private def initialBody : Bytes := [0xDE, 0xAD, 0xBE]
private def initialHeader : LongHeader :=
  lh .initial 1 [0x01, 0x02] [0x03] [0xAA, 0xBB] [] 2 0x1234 5
private def initialBytes : Bytes :=
  [0xC1, 0x00, 0x00, 0x00, 0x01,
   0x02, 0x01, 0x02,
   0x01, 0x03,
   0x02, 0xAA, 0xBB,
   0x05, 0x12, 0x34,
   0xDE, 0xAD, 0xBE]

private def zeroRttBody : Bytes := [0x42]
private def zeroRttHeader : LongHeader :=
  lh .zeroRtt 1 [0x10, 0x20, 0x30] [] [] [] 1 0x7F 2
private def zeroRttBytes : Bytes :=
  [0xD0, 0x00, 0x00, 0x00, 0x01,
   0x03, 0x10, 0x20, 0x30,
   0x00,
   0x02, 0x7F,
   0x42]

private def handshakeBody : Bytes := [0x99, 0x88]
private def handshakeHeader : LongHeader :=
  lh .handshake 1 [0xAB] [0xCD, 0xEF] [] [] 3 0x010203 5
private def handshakeBytes : Bytes :=
  [0xE2, 0x00, 0x00, 0x00, 0x01,
   0x01, 0xAB,
   0x02, 0xCD, 0xEF,
   0x05, 0x01, 0x02, 0x03,
   0x99, 0x88]

private def retryTag : Bytes :=
  [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
   0x18, 0x19, 0x1A, 0x1B, 0x1C, 0x1D, 0x1E, 0x1F]
private def retryHeader : LongHeader :=
  lh .retry 1 [0x01, 0x02, 0x03] [0x04] [0xAA, 0xBB, 0xCC] retryTag 0 0 0
private def retryBytes : Bytes :=
  [0xF0, 0x00, 0x00, 0x00, 0x01,
   0x03, 0x01, 0x02, 0x03,
   0x01, 0x04,
   0xAA, 0xBB, 0xCC,
   0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
   0x18, 0x19, 0x1A, 0x1B, 0x1C, 0x1D, 0x1E, 0x1F]

private def shortPayload : Bytes := [0x01, 0x02, 0x03]
private def shortHeader : ShortHeader :=
  sh [0xDE, 0xAD, 0xBE, 0xEF] true true 1 0x5A
private def shortBytes : Bytes :=
  [0x64, 0xDE, 0xAD, 0xBE, 0xEF, 0x5A, 0x01, 0x02, 0x03]

private def shortEmptyDcidHeader : ShortHeader :=
  sh [] false false 4 0x01020304
private def shortEmptyDcidPayload : Bytes := [0xFF]
private def shortEmptyDcidBytes : Bytes :=
  [0x43, 0x01, 0x02, 0x03, 0x04, 0xFF]

/-- Valid long-header vectors for every long packet type, including exact wire bytes,
trailing datagram-byte preservation and Retry headers whose Unused low nibble is nonzero
(RFC 9000 §17.2.5 requires receivers to ignore those bits). -/
def roundTripCases : List CheckCase :=
  [ checkEq "initial/encode" (.ok initialBytes)
      (encodeLongHeader initialHeader initialBody)
  , checkEq "initial/decode" (longOk initialHeader initialBody [])
      (decodeLongHeader initialBytes)
  , checkEq "initial/decode-trailing" (longOk initialHeader initialBody [0xFF, 0xEE])
      (decodeLongHeader (initialBytes ++ [0xFF, 0xEE]))
  , checkEq "zeroRtt/encode" (.ok zeroRttBytes)
      (encodeLongHeader zeroRttHeader zeroRttBody)
  , checkEq "zeroRtt/decode" (longOk zeroRttHeader zeroRttBody [])
      (decodeLongHeader zeroRttBytes)
  , checkEq "handshake/encode" (.ok handshakeBytes)
      (encodeLongHeader handshakeHeader handshakeBody)
  , checkEq "handshake/decode" (longOk handshakeHeader handshakeBody [])
      (decodeLongHeader handshakeBytes)
  , checkEq "retry/encode" (.ok retryBytes)
      (encodeLongHeader retryHeader [])
  , checkEq "retry/decode" (longOk retryHeader [] [])
      (decodeLongHeader retryBytes)
  , checkEq "retry/decode-nonzero-unused" (longOk retryHeader [] [])
      (decodeLongHeader (0xF5 :: retryBytes.tail))
  , checkEq "short/encode" (.ok shortBytes)
      (encodeShortHeader shortHeader shortPayload)
  , checkEq "short/decode" (shortOk shortHeader shortPayload)
      (decodeShortHeader 4 shortBytes)
  , checkEq "short-empty-dcid/encode" (.ok shortEmptyDcidBytes)
      (encodeShortHeader shortEmptyDcidHeader shortEmptyDcidPayload)
  , checkEq "short-empty-dcid/decode" (shortOk shortEmptyDcidHeader shortEmptyDcidPayload)
      (decodeShortHeader 0 shortEmptyDcidBytes)
  ]

/-- Malformed long and short wire inputs refused with typed `CodecError` values, paired with
valid controls accepted in the same run. Reserved bits are checked as zero on non-Retry long
headers and short headers; Retry's Unused low nibble is not a reserved-bit refusal. -/
def malformedCases : List CheckCase :=
  [ -- Reserved bits, fixed bit and header form.
    checkEq "reserved/long" (longErr .invalidReservedBits)
      (decodeLongHeader (0xCD :: initialBytes.tail))
  , checkEq "reserved/short" (shortErr .invalidReservedBits)
      (decodeShortHeader 4 (0x7C :: shortBytes.tail))
  , checkEq "fixed/long-clear" (longErr .invalidFixedBit)
      (decodeLongHeader (0x81 :: initialBytes.tail))
  , checkEq "fixed/short-clear" (shortErr .invalidFixedBit)
      (decodeShortHeader 4 (0x24 :: shortBytes.tail))
  , checkEq "form/long-on-short" (longErr .invalidHeader)
      (decodeLongHeader shortBytes)
  , checkEq "form/short-on-long" (shortErr .invalidHeader)
      (decodeShortHeader 4 initialBytes)
  , -- Unsupported version and oversized connection-ID lengths.
    checkEq "version/2" (longErr .unsupportedVersion)
      (decodeLongHeader (0xC1 :: [0x00, 0x00, 0x00, 0x02] ++ initialBytes.drop 5))
  , checkEq "cid/long-dcid-21" (longErr .invalidCidLength)
      (decodeLongHeader ([0xC0, 0x00, 0x00, 0x00, 0x01, 0x15] ++ zeros 21
        ++ [0x00, 0x01, 0x00]))
  , checkEq "cid/long-scid-21" (longErr .invalidCidLength)
      (decodeLongHeader ([0xC0, 0x00, 0x00, 0x00, 0x01, 0x00, 0x15] ++ zeros 21))
  , checkEq "cid/short-dcidlen-21" (shortErr .invalidCidLength)
      (decodeShortHeader 21 shortBytes)
  , -- `Length` smaller than the packet-number field.
    checkEq "length/smaller-than-pn-2" (longErr .invalidLength)
      (decodeLongHeader [0xC1, 0x00, 0x00, 0x00, 0x01,
        0x00, 0x00, 0x00, 0x01, 0xAA])
  , checkEq "length/zero-with-pn-1" (longErr .invalidLength)
      (decodeLongHeader [0xC0, 0x00, 0x00, 0x00, 0x01,
        0x00, 0x00, 0x00, 0x00, 0xAA])
  , -- Truncated version, CID, SCID, token, packet body, Retry tag and short fields.
    checkEq "truncated/empty-long" (longErr .truncated) (decodeLongHeader [])
  , checkEq "truncated/version" (longErr .truncated)
      (decodeLongHeader [0xC1, 0x00, 0x00])
  , checkEq "truncated/dcid" (longErr .truncated)
      (decodeLongHeader [0xC0, 0x00, 0x00, 0x00, 0x01, 0x04, 0x00, 0x01])
  , checkEq "truncated/scid-length" (longErr .truncated)
      (decodeLongHeader [0xC0, 0x00, 0x00, 0x00, 0x01, 0x00])
  , checkEq "truncated/scid" (longErr .truncated)
      (decodeLongHeader [0xC0, 0x00, 0x00, 0x00, 0x01, 0x00, 0x04, 0x00])
  , checkEq "truncated/initial-token" (longErr .truncated)
      (decodeLongHeader [0xC1, 0x00, 0x00, 0x00, 0x01,
        0x00, 0x00, 0x03, 0xAA, 0xBB])
  , checkEq "truncated/length-packet" (longErr .truncated)
      (decodeLongHeader [0xC1, 0x00, 0x00, 0x00, 0x01,
        0x00, 0x00, 0x00, 0x05, 0x12, 0x34])
  , checkEq "truncated/retry-tag" (longErr .truncated)
      (decodeLongHeader [0xF0, 0x00, 0x00, 0x00, 0x01,
        0x00, 0x00, 0xAA, 0xBB, 0xCC])
  , -- Non-canonical varint in the `Length` field.
    checkEq "noncanonical/length" (longErr .nonCanonical)
      (decodeLongHeader [0xC1, 0x00, 0x00, 0x00, 0x01,
        0x00, 0x00, 0x00, 0x40, 0x05, 0x00, 0x00])
  , -- Short header with insufficient DCID or packet-number bytes.
    checkEq "truncated/short-empty" (shortErr .truncated) (decodeShortHeader 0 [])
  , checkEq "truncated/short-dcid" (shortErr .truncated)
      (decodeShortHeader 4 [0x40, 0xDE, 0xAD])
  , checkEq "truncated/short-pn" (shortErr .truncated)
      (decodeShortHeader 2 [0x40, 0xDE, 0xAD])
  , checkEq "truncated/short-pn-4" (shortErr .truncated)
      (decodeShortHeader 1 [0x43, 0xDE, 0x01, 0x02])
  , -- Valid controls in the same run.
    checkEq "control/initial" (longOk initialHeader initialBody [])
      (decodeLongHeader initialBytes)
  , checkEq "control/short" (shortOk shortHeader shortPayload)
      (decodeShortHeader 4 shortBytes)
  ]

/-- Structurally invalid headers refused by the encoders, paired with valid encode controls in
the same run. -/
def encodeRefusalCases : List CheckCase :=
  [ checkEq "encode/version-2" (encLongErr .unsupportedVersion)
      (encodeLongHeader (lh .initial 2 [] [] [] [] 1 0 1) [])
  , checkEq "encode/dcid-21" (encLongErr .invalidCidLength)
      (encodeLongHeader (lh .initial 1 (zeros 21) [] [] [] 1 0 1) [])
  , checkEq "encode/scid-21" (encLongErr .invalidCidLength)
      (encodeLongHeader (lh .initial 1 [] (zeros 21) [] [] 1 0 1) [])
  , checkEq "encode/pn-length-0" (encLongErr .invalidPacketNumberLength)
      (encodeLongHeader (lh .initial 1 [] [] [] [] 0 0 0) [])
  , checkEq "encode/pn-length-5" (encLongErr .invalidPacketNumberLength)
      (encodeLongHeader (lh .initial 1 [] [] [] [] 5 0 5) [])
  , checkEq "encode/pn-too-large-width-1" (encLongErr .invalidValue)
      (encodeLongHeader (lh .initial 1 [] [] [] [] 1 256 1) [])
  , checkEq "encode/pn-too-large-width-2" (encLongErr .invalidValue)
      (encodeLongHeader (lh .initial 1 [] [] [] [] 2 65536 2) [])
  , checkEq "encode/payload-mismatch" (encLongErr .invalidLength)
      (encodeLongHeader (lh .initial 1 [] [] [] [] 1 0 2) [])
  , checkEq "encode/initial-tag" (encLongErr .invalidIntegrityTag)
      (encodeLongHeader (lh .initial 1 [] [] [] [0x00] 1 0 1) [])
  , checkEq "encode/handshake-tag" (encLongErr .invalidIntegrityTag)
      (encodeLongHeader (lh .handshake 1 [] [] [] [0x00] 1 0 1) [])
  , checkEq "encode/zeroRtt-token" (encLongErr .invalidTokenLength)
      (encodeLongHeader (lh .zeroRtt 1 [] [] [0xAA] [] 1 0 1) [])
  , checkEq "encode/handshake-token" (encLongErr .invalidTokenLength)
      (encodeLongHeader (lh .handshake 1 [] [] [0xAA] [] 1 0 1) [])
  , checkEq "encode/retry-pn-length" (encLongErr .invalidPacketNumberLength)
      (encodeLongHeader (lh .retry 1 [] [] [] retryTag 1 0 0) [])
  , checkEq "encode/retry-pn-nonzero" (encLongErr .invalidValue)
      (encodeLongHeader (lh .retry 1 [] [] [] retryTag 0 1 0) [])
  , checkEq "encode/retry-payload-length" (encLongErr .invalidLength)
      (encodeLongHeader (lh .retry 1 [] [] [] retryTag 0 0 1) [])
  , checkEq "encode/retry-body" (encLongErr .invalidLength)
      (encodeLongHeader (lh .retry 1 [] [] [] retryTag 0 0 0) [0x01])
  , checkEq "encode/retry-tag-15" (encLongErr .invalidIntegrityTag)
      (encodeLongHeader (lh .retry 1 [] [] [] (zeros 15) 0 0 0) [])
  , checkEq "encode/retry-tag-17" (encLongErr .invalidIntegrityTag)
      (encodeLongHeader (lh .retry 1 [] [] [] (zeros 17) 0 0 0) [])
  , checkEq "encode/short-dcid-21" (encShortErr .invalidCidLength)
      (encodeShortHeader (sh (zeros 21) false false 1 0) [])
  , checkEq "encode/short-pn-length-0" (encShortErr .invalidPacketNumberLength)
      (encodeShortHeader (sh [] false false 0 0) [])
  , checkEq "encode/short-pn-length-5" (encShortErr .invalidPacketNumberLength)
      (encodeShortHeader (sh [] false false 5 0) [])
  , checkEq "encode/short-pn-too-large" (encShortErr .invalidValue)
      (encodeShortHeader (sh [] false false 1 256) [])
  , -- Valid controls in the same run.
    checkEq "control/encode-initial" (.ok initialBytes)
      (encodeLongHeader initialHeader initialBody)
  , checkEq "control/encode-retry" (.ok retryBytes)
      (encodeLongHeader retryHeader [])
  , checkEq "control/encode-short" (.ok shortBytes)
      (encodeShortHeader shortHeader shortPayload)
  ]

def groups : List CheckGroup :=
  [ { name := "contract/packet/round-trip", cases := roundTripCases }
  , { name := "contract/packet/malformed", cases := malformedCases }
  , { name := "contract/packet/encode-refusals", cases := encodeRefusalCases }
  ]

end Packet
end Contracts
end QuicCheck
