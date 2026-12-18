import Quic.Error
import Quic.Varint

/-!
# Long and short packet headers (RFC 9000 §17.2–§17.3)

The packet header codec parses and emits the unprotected QUIC v1 wire headers, including the
truncated packet-number field but excluding packet protection and header protection.

A long header carries one of four types: Initial, 0-RTT, Handshake or Retry. Initial, 0-RTT and
Handshake headers carry a `Length` field covering the packet number and payload; decoding a long
header returns the header, the packet body after the packet number, and any remaining bytes that
follow the packet in the datagram. A Retry header carries an unencoded token followed by the
16-byte Retry Integrity Tag; the token and tag are framed by the packet boundary.

A short header has no length prefix and no connection-ID length prefix: the destination connection
ID length is supplied by the caller, and the packet payload is everything after the packet number.
Decoding a short header therefore consumes the remainder of the datagram.

All decoders are total and refuse malformed input with typed `CodecError` values. Validated
header fields include the header form and fixed bit, reserved bits (zero on non-Retry long
headers and on short headers; Retry's 4 Unused low bits are ignored at decode and emitted as
zero), QUIC version 1, packet type, connection-ID lengths at most 20 bytes, packet-number
lengths 1..4, Retry token/integrity framing, `Length` large enough for the packet number, and
exact packet/body bounds.
-/

namespace Quic

/-- Long-header packet types (RFC 9000 §17.2). -/
inductive LongHeaderType where
  | initial
  | zeroRtt
  | handshake
  | retry
  deriving Repr, DecidableEq, BEq

/-- A QUIC v1 long header.

For Initial, 0-RTT and Handshake headers `token` holds the Initial token (empty for 0-RTT and
Handshake), `integrityTag` is empty, `pnLength` is 1..4, `packetNumber` is the truncated packet
number value, and `payloadLength` is the `Length` field, equal to the packet-number length plus
the packet body length. A Retry header carries its token in `token`, its 16-byte Retry Integrity
Tag in `integrityTag`, and zero `pnLength`, `packetNumber` and `payloadLength`. -/
structure LongHeader where
  headerType : LongHeaderType
  version : Nat
  dcid : Bytes
  scid : Bytes
  token : Bytes
  integrityTag : Bytes
  pnLength : Nat
  packetNumber : Nat
  payloadLength : Nat
  deriving Repr, DecidableEq, BEq

/-- A QUIC v1 short header. The destination connection ID length is implied by the connection,
not encoded in the header. -/
structure ShortHeader where
  dcid : Bytes
  spin : Bool
  keyPhase : Bool
  pnLength : Nat
  packetNumber : Nat
  deriving Repr, DecidableEq, BEq

/-- The two-bit long packet type code carried in bits 4–5 of the first byte. -/
def longTypeBits : LongHeaderType → Nat
  | .initial => 0
  | .zeroRtt => 1
  | .handshake => 2
  | .retry => 3

/-- Split off the first `n` bytes, returning `none` when fewer than `n` bytes are available. -/
def splitBytesAt (n : Nat) (bs : Bytes) : Option (Bytes × Bytes) :=
  if n ≤ bs.length then some (bs.take n, bs.drop n) else none

/-- Big-endian encoding of a packet number into its 1..4-byte truncated field. -/
def encodePnBytes (n pnLength : Nat) : Bytes :=
  match pnLength with
  | 1 => [Varint.byteOf (n % 256)]
  | 2 => [Varint.byteOf ((n / 256) % 256), Varint.byteOf (n % 256)]
  | 3 => [Varint.byteOf ((n / 65536) % 256),
          Varint.byteOf ((n / 256) % 256),
          Varint.byteOf (n % 256)]
  | _ => [Varint.byteOf ((n / 16777216) % 256),
          Varint.byteOf ((n / 65536) % 256),
          Varint.byteOf ((n / 256) % 256),
          Varint.byteOf (n % 256)]

/-- Decode a big-endian truncated packet number of `pnLength` bytes, returning the value and the
remaining bytes. -/
def decodePnBytes (pnLength : Nat) (bs : Bytes) : Option (Nat × Bytes) :=
  match pnLength with
  | 1 =>
      match bs with
      | b0 :: rest => some (b0.toNat, rest)
      | [] => none
  | 2 =>
      match bs with
      | b0 :: b1 :: rest => some (b0.toNat * 256 + b1.toNat, rest)
      | _ => none
  | 3 =>
      match bs with
      | b0 :: b1 :: b2 :: rest =>
          some (b0.toNat * 65536 + b1.toNat * 256 + b2.toNat, rest)
      | _ => none
  | _ =>
      match bs with
      | b0 :: b1 :: b2 :: b3 :: rest =>
          some (b0.toNat * 16777216 + b1.toNat * 65536
            + b2.toNat * 256 + b3.toNat, rest)
      | _ => none

/-- The fixed 4-byte encoding of QUIC version 1. -/
def version1Bytes : Bytes := [0, 0, 0, 1]

/-- Assemble the wire bytes of a Retry long header (token and integrity tag included). -/
def assembleRetry (h : LongHeader) : Bytes :=
  [Varint.byteOf 0xF0] ++ version1Bytes
    ++ [Varint.byteOf h.dcid.length] ++ h.dcid
    ++ [Varint.byteOf h.scid.length] ++ h.scid
    ++ h.token ++ h.integrityTag

/-- Encode the Initial token field: a canonical varint token length followed by the token. -/
def initialTokenField (tok : Bytes) (htok : tok.length < 2 ^ 62) : Bytes :=
  Varint.encode ⟨tok.length, htok⟩ ++ tok

/-- Encode a `Length` field as a canonical varint. -/
def packetLengthField (n : Nat) (hn : n < 2 ^ 62) : Bytes :=
  Varint.encode ⟨n, hn⟩

/-- Assemble the wire bytes of an Initial, 0-RTT or Handshake long header. -/
def assembleNonRetry (h : LongHeader) (body : Bytes) (type : LongHeaderType)
    (tokenField lengthField : Bytes) : Bytes :=
  let hdrPrefix : Bytes :=
    [Varint.byteOf (0xC0 + longTypeBits type * 16 + (h.pnLength - 1))]
    ++ version1Bytes
    ++ [Varint.byteOf h.dcid.length] ++ h.dcid
    ++ [Varint.byteOf h.scid.length] ++ h.scid
  hdrPrefix ++ tokenField ++ lengthField
    ++ encodePnBytes h.packetNumber h.pnLength ++ body

/-- Validate and encode a Retry long header. -/
def encodeRetryLong (h : LongHeader) (body : Bytes) : Except CodecError Bytes :=
  if h.pnLength != 0 then
    .error .invalidPacketNumberLength
  else if h.packetNumber != 0 then
    .error .invalidValue
  else if h.payloadLength != 0 then
    .error .invalidLength
  else if body.length != 0 then
    .error .invalidLength
  else if h.integrityTag.length != 16 then
    .error .invalidIntegrityTag
  else
    .ok (assembleRetry h)

/-- Validate and encode an Initial long header. -/
def encodeInitialLong (h : LongHeader) (body : Bytes) : Except CodecError Bytes :=
  if h.pnLength < 1 || h.pnLength > 4 then
    .error .invalidPacketNumberLength
  else if h.integrityTag.length != 0 then
    .error .invalidIntegrityTag
  else if h.packetNumber ≥ 2 ^ (8 * h.pnLength) then
    .error .invalidValue
  else if h.payloadLength != h.pnLength + body.length then
    .error .invalidLength
  else if hlen : h.payloadLength < 2 ^ 62 then
    if htok : h.token.length < 2 ^ 62 then
      .ok (assembleNonRetry h body .initial
        (initialTokenField h.token htok)
        (packetLengthField h.payloadLength hlen))
    else
      .error .overflow
  else
    .error .overflow

/-- Validate and encode a 0-RTT or Handshake long header (which carry no token). -/
def encodeNonInitialLong (h : LongHeader) (body : Bytes) (type : LongHeaderType) :
    Except CodecError Bytes :=
  if h.pnLength < 1 || h.pnLength > 4 then
    .error .invalidPacketNumberLength
  else if h.integrityTag.length != 0 then
    .error .invalidIntegrityTag
  else if h.token.length != 0 then
    .error .invalidTokenLength
  else if h.packetNumber ≥ 2 ^ (8 * h.pnLength) then
    .error .invalidValue
  else if h.payloadLength != h.pnLength + body.length then
    .error .invalidLength
  else if hlen : h.payloadLength < 2 ^ 62 then
    .ok (assembleNonRetry h body type [] (packetLengthField h.payloadLength hlen))
  else
    .error .overflow

/-- Encode a long header and its packet body into wire bytes.

Refuses an unsupported version, connection-ID lengths above 20 bytes, an invalid packet-number
length, a packet number that does not fit the selected field width, a payload length that does
not equal the packet-number length plus the body length, non-empty integrity tags on non-Retry
headers, Retry fields inconsistent with Retry framing, and tokens on non-0-RTT/Handshake
headers. -/
def encodeLongHeader (h : LongHeader) (body : Bytes) : Except CodecError Bytes :=
  if h.version != 1 then
    .error .unsupportedVersion
  else if h.dcid.length > 20 || h.scid.length > 20 then
    .error .invalidCidLength
  else
    match h.headerType with
    | .retry => encodeRetryLong h body
    | .initial => encodeInitialLong h body
    | .zeroRtt => encodeNonInitialLong h body .zeroRtt
    | .handshake => encodeNonInitialLong h body .handshake

/-- Encode a short header and its payload into wire bytes. -/
def encodeShortHeader (h : ShortHeader) (payload : Bytes) : Except CodecError Bytes :=
  if h.dcid.length > 20 then
    .error .invalidCidLength
  else if h.pnLength < 1 || h.pnLength > 4 then
    .error .invalidPacketNumberLength
  else if h.packetNumber ≥ 2 ^ (8 * h.pnLength) then
    .error .invalidValue
  else
    let first := Varint.byteOf
      (0x40 + (if h.spin then 32 else 0) + (if h.keyPhase then 4 else 0)
        + (h.pnLength - 1))
    .ok ([first] ++ h.dcid ++ encodePnBytes h.packetNumber h.pnLength ++ payload)

/-- Raw long-header parsing: decode a long header and split a packet from the datagram,
returning the header, the packet body after the packet number, and the remaining bytes. -/
def decodeLongHeaderRaw (bs : Bytes) : Except CodecError (LongHeader × Bytes × Bytes) :=
  match bs with
  | [] => .error .truncated
  | b0 :: rest1 =>
      if (b0.toNat / 64) % 2 != 1 then
        .error .invalidFixedBit
      else if (b0.toNat / 128) % 2 != 1 then
        .error .invalidHeader
      else
        let typeBits := (b0.toNat / 16) % 4
        let pnLength := b0.toNat % 4 + 1
        match rest1 with
        | v0 :: v1 :: v2 :: v3 :: rest2 =>
            let version := v0.toNat * 16777216 + v1.toNat * 65536
              + v2.toNat * 256 + v3.toNat
            if version != 1 then
              .error .unsupportedVersion
            else if typeBits != 3 && (b0.toNat / 4) % 4 != 0 then
              .error .invalidReservedBits
            else
              match rest2 with
              | [] => .error .truncated
              | dlenByte :: rest3 =>
                  let dcidLen := dlenByte.toNat
                  if dcidLen > 20 then
                    .error .invalidCidLength
                  else
                    match splitBytesAt dcidLen rest3 with
                    | none => .error .truncated
                    | some (dcid, rest4) =>
                        match rest4 with
                        | [] => .error .truncated
                        | slenByte :: rest5 =>
                            let scidLen := slenByte.toNat
                            if scidLen > 20 then
                              .error .invalidCidLength
                            else
                              match splitBytesAt scidLen rest5 with
                              | none => .error .truncated
                              | some (scid, rest6) =>
                                  match typeBits with
                                  | 3 =>
                                      if rest6.length < 16 then
                                        .error .truncated
                                      else
                                        let cut := rest6.length - 16
                                        let token := rest6.take cut
                                        let tag := rest6.drop cut
                                        .ok (LongHeader.mk .retry 1 dcid scid token tag 0 0 0,
                                          [], [])
                                  | _ =>
                                      let headerType : LongHeaderType :=
                                        match typeBits with
                                        | 0 => .initial
                                        | 1 => .zeroRtt
                                        | _ => .handshake
                                      let tokenResult : Except CodecError (Bytes × Bytes) :=
                                        if headerType == .initial then
                                          match Varint.decode rest6 with
                                          | .error e => .error e
                                          | .ok (tv, afterLen) =>
                                              match splitBytesAt tv.value afterLen with
                                              | none => .error .truncated
                                              | some (tok, afterTok) =>
                                                  .ok (tok, afterTok)
                                        else
                                          .ok ([], rest6)
                                      match tokenResult with
                                      | .error e => .error e
                                      | .ok (token, afterToken) =>
                                          match Varint.decode afterToken with
                                          | .error e => .error e
                                          | .ok (lenVar, afterLength) =>
                                              let length := lenVar.value
                                              if pnLength > length then
                                                .error .invalidLength
                                              else
                                                match splitBytesAt length afterLength with
                                                | none => .error .truncated
                                                | some (packetPart, remaining) =>
                                                    match splitBytesAt pnLength packetPart with
                                                    | none => .error .truncated
                                                    | some (pnPart, body) =>
                                                        match decodePnBytes pnLength pnPart with
                                                        | none => .error .truncated
                                                        | some (pn, _) =>
                                                            .ok (LongHeader.mk headerType 1
                                                                  dcid scid token [] pnLength
                                                                  pn length,
                                                                body, remaining)
        | _ => .error .truncated

/-- Decode a long header and split a packet from the datagram, returning the header, the packet
body after the packet number, and the remaining bytes. The decoded header and body always satisfy
the packet-boundary invariant `pnLength ≤ payloadLength` and
`body.length = payloadLength - pnLength`. -/
def decodeLongHeader (bs : Bytes) : Except CodecError (LongHeader × Bytes × Bytes) :=
  match decodeLongHeaderRaw bs with
  | .error e => .error e
  | .ok (h, body, rest) =>
      if h.pnLength ≤ h.payloadLength
          ∧ body.length = h.payloadLength - h.pnLength then
        .ok (h, body, rest)
      else
        .error .invalidLength

/-- Decode a short header with a destination connection ID of `dcidLen` bytes, returning the
header and the payload that follows the packet number. -/
def decodeShortHeader (dcidLen : Nat) (bs : Bytes) :
    Except CodecError (ShortHeader × Bytes) :=
  if dcidLen > 20 then
    .error .invalidCidLength
  else
    match bs with
    | [] => .error .truncated
    | b0 :: rest =>
        if (b0.toNat / 64) % 2 != 1 then
          .error .invalidFixedBit
        else if (b0.toNat / 128) % 2 != 0 then
          .error .invalidHeader
        else if (b0.toNat / 8) % 4 != 0 then
          .error .invalidReservedBits
        else
          let spin := (b0.toNat / 32) % 2 == 1
          let keyPhase := (b0.toNat / 4) % 2 == 1
          let pnLength := b0.toNat % 4 + 1
          match splitBytesAt dcidLen rest with
          | none => .error .truncated
          | some (dcid, rest1) =>
              match decodePnBytes pnLength rest1 with
              | none => .error .truncated
              | some (pn, payload) =>
                  .ok (ShortHeader.mk dcid spin keyPhase pnLength pn, payload)

end Quic
