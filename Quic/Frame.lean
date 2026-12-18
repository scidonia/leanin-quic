import Quic.Error
import Quic.Varint

/-!
# Frame codec (RFC 9000 §19)

The frame codec covers every QUIC v1 frame type defined in RFC 9000 §19:

PADDING, PING, ACK, ACK_ECN, RESET_STREAM, STOP_SENDING, CRYPTO, NEW_TOKEN, STREAM (with and
without the LEN bit), MAX_DATA, MAX_STREAM_DATA, MAX_STREAMS (bidi and uni), DATA_BLOCKED,
STREAM_DATA_BLOCKED, STREAMS_BLOCKED (bidi and uni), NEW_CONNECTION_ID, RETIRE_CONNECTION_ID,
PATH_CHALLENGE, PATH_RESPONSE, CONNECTION_CLOSE (transport and application) and HANDSHAKE_DONE.

The DATAGRAM extension (RFC 9221) is not part of this milestone: its frame types and every other
unrecognised type are refused with `CodecError.unknownFrameType`. PADDING is decoded one byte at a
time, so a run of PADDING bytes is a sequence of PADDING frames. A STREAM frame decoded without
the LEN bit consumes the remainder of the input as its data; encoding always sets LEN so an
encoded frame is self-delimiting.

All decoders are total and return typed `CodecError` values. Encoding validates connection-ID
lengths (1..20), the fixed 16-byte reset token, the fixed 8-byte path data, a non-empty NEW_TOKEN
token, and lengths that must fit in a 62-bit varint.
-/

namespace Quic

/-- A QUIC v1 frame. ACK `ranges` holds the additional `(gap, ackRangeLength)` pairs that follow
the first ACK range. STREAM and CRYPTO frames carry their data with the length derived from the
data bytes; encoding always includes the STREAM LEN bit. -/
inductive Frame where
  | padding
  | ping
  | ack (largestAcked : Varint) (ackDelay : Varint) (firstAckRange : Varint)
      (ranges : List (Varint × Varint))
  | ackEcn (largestAcked : Varint) (ackDelay : Varint) (firstAckRange : Varint)
      (ranges : List (Varint × Varint)) (ect0 : Varint) (ect1 : Varint) (ecnCe : Varint)
  | resetStream (streamId : Varint) (errorCode : Varint) (finalSize : Varint)
  | stopSending (streamId : Varint) (errorCode : Varint)
  | crypto (offset : Varint) (data : Bytes)
  | newToken (token : Bytes)
  | stream (streamId : Varint) (offset : Varint) (fin : Bool) (data : Bytes)
  | maxData (maxData : Varint)
  | maxStreamData (streamId : Varint) (limit : Varint)
  | maxStreams (bidi : Bool) (maxStreams : Varint)
  | dataBlocked (limit : Varint)
  | streamDataBlocked (streamId : Varint) (limit : Varint)
  | streamsBlocked (bidi : Bool) (limit : Varint)
  | newConnectionId (sequenceNumber : Varint) (retirePriorTo : Varint) (cid : Bytes)
      (resetToken : Bytes)
  | retireConnectionId (sequenceNumber : Varint)
  | pathChallenge (data : Bytes)
  | pathResponse (data : Bytes)
  | connectionClose (errorCode : Varint) (frameType : Varint) (reason : Bytes)
  | connectionCloseApp (errorCode : Varint) (reason : Bytes)
  | handshakeDone
  deriving Repr, DecidableEq, BEq

/-- The canonical zero varint used when a STREAM frame omits its Offset field. -/
def zeroVarint : Varint := ⟨0, by decide⟩

/-- Split off the first `n` bytes, returning `none` when fewer than `n` bytes are available. -/
def splitFrameBytes (n : Nat) (bs : Bytes) : Option (Bytes × Bytes) :=
  if n ≤ bs.length then some (bs.take n, bs.drop n) else none

/-- Split off exactly `n` bytes, refusing truncation. -/
def splitFrameExact (n : Nat) (bs : Bytes) : Except CodecError (Bytes × Bytes) :=
  match splitFrameBytes n bs with
  | some p => .ok p
  | none => .error .truncated

/-- Encode a canonical varint frame type code as its wire bytes. -/
def frameTypeBytes (code : Nat) (h : code < 2 ^ 62) : Bytes :=
  Varint.encode ⟨code, h⟩

/-- Encode a length-prefixed byte field, refusing lengths at or above `2^62`. -/
def encodeVarintBytes (bs : Bytes) : Except CodecError Bytes :=
  if h : bs.length < 2 ^ 62 then
    .ok (Varint.encode ⟨bs.length, h⟩ ++ bs)
  else
    .error .overflow

/-- Decode a varint length followed by exactly that many bytes, returning the bytes and the
remaining suffix. A declared length exceeding the remaining bytes is `.truncated`. -/
def decodeVarintBytes (bs : Bytes) : Except CodecError (Bytes × Bytes) :=
  match Varint.decode bs with
  | .error e => .error e
  | .ok (len, rest) =>
      match splitFrameBytes len.value rest with
      | some (data, rem) => .ok (data, rem)
      | none => .error .truncated

/-- Encode the additional ACK range pairs as `(gap, rangeLength)` varint pairs. -/
def encodeAckRanges : List (Varint × Varint) → Bytes
  | [] => []
  | (gap, rangeLength) :: rest =>
      Varint.encode gap ++ Varint.encode rangeLength ++ encodeAckRanges rest

/-- Decode `count` additional ACK range pairs. -/
def decodeAckRanges : Nat → Bytes → Except CodecError (List (Varint × Varint) × Bytes)
  | 0, bs => .ok ([], bs)
  | count + 1, bs =>
      match Varint.decode bs with
      | .error e => .error e
      | .ok (gap, rest1) =>
          match Varint.decode rest1 with
          | .error e => .error e
          | .ok (rangeLength, rest2) =>
              match decodeAckRanges count rest2 with
              | .error e => .error e
              | .ok (ranges, rem) => .ok ((gap, rangeLength) :: ranges, rem)

/-- Decode the common ACK fields: largest acknowledged, ACK delay, range count, first ACK range,
and the additional ACK ranges. -/
def decodeAckCore (bs : Bytes) :
    Except CodecError (Varint × Varint × Varint × List (Varint × Varint) × Bytes) :=
  match Varint.decode bs with
  | .error e => .error e
  | .ok (largest, r1) =>
      match Varint.decode r1 with
      | .error e => .error e
      | .ok (delay, r2) =>
          match Varint.decode r2 with
          | .error e => .error e
          | .ok (count, r3) =>
              match Varint.decode r3 with
              | .error e => .error e
              | .ok (first, r4) =>
                  match decodeAckRanges count.value r4 with
                  | .error e => .error e
                  | .ok (ranges, rem) => .ok (largest, delay, first, ranges, rem)

/-- Decode the STREAM Offset field when its OFF bit is present, or yield the zero offset and
leave the bytes untouched when the OFF bit is absent. -/
def decodeStreamOffset (hasOff : Bool) (bs : Bytes) :
    Except CodecError (Varint × Bytes) :=
  if hasOff then
    match Varint.decode bs with
    | .error e => .error e
    | .ok (offset, rem) => .ok (offset, rem)
  else
    .ok (zeroVarint, bs)

/-- Decode the payload of a STREAM frame given its OFF, LEN and FIN bits. Without LEN the
remaining bytes are the frame's data and no bytes are left over. -/
def decodeStreamPayload (hasOff hasLen fin : Bool) (bs : Bytes) :
    Except CodecError (Frame × Bytes) :=
  match Varint.decode bs with
  | .error e => .error e
  | .ok (streamId, r1) =>
      match decodeStreamOffset hasOff r1 with
      | .error e => .error e
      | .ok (offset, r2) =>
          if hasLen then
            match decodeVarintBytes r2 with
            | .error e => .error e
            | .ok (data, rem) => .ok (.stream streamId offset fin data, rem)
          else
            .ok (.stream streamId offset fin r2, [])

/-- Decode a frame payload after its already-decoded frame type value. -/
def decodeFrameBody (ty : Nat) (bs : Bytes) : Except CodecError (Frame × Bytes) :=
  match ty with
  | 0x00 => .ok (.padding, bs)
  | 0x01 => .ok (.ping, bs)
  | 0x02 =>
      match decodeAckCore bs with
      | .error e => .error e
      | .ok (largest, delay, first, ranges, rem) =>
          .ok (.ack largest delay first ranges, rem)
  | 0x03 =>
      match decodeAckCore bs with
      | .error e => .error e
      | .ok (largest, delay, first, ranges, r1) =>
          match Varint.decode r1 with
          | .error e => .error e
          | .ok (ect0, r2) =>
              match Varint.decode r2 with
              | .error e => .error e
              | .ok (ect1, r3) =>
                  match Varint.decode r3 with
                  | .error e => .error e
                  | .ok (ecnCe, rem) =>
                      .ok (.ackEcn largest delay first ranges ect0 ect1 ecnCe, rem)
  | 0x04 =>
      match Varint.decode bs with
      | .error e => .error e
      | .ok (streamId, r1) =>
          match Varint.decode r1 with
          | .error e => .error e
          | .ok (errorCode, r2) =>
              match Varint.decode r2 with
              | .error e => .error e
              | .ok (finalSize, rem) =>
                  .ok (.resetStream streamId errorCode finalSize, rem)
  | 0x05 =>
      match Varint.decode bs with
      | .error e => .error e
      | .ok (streamId, r1) =>
          match Varint.decode r1 with
          | .error e => .error e
          | .ok (errorCode, rem) =>
              .ok (.stopSending streamId errorCode, rem)
  | 0x06 =>
      match Varint.decode bs with
      | .error e => .error e
      | .ok (offset, r1) =>
          match decodeVarintBytes r1 with
          | .error e => .error e
          | .ok (data, rem) => .ok (.crypto offset data, rem)
  | 0x07 =>
      match decodeVarintBytes bs with
      | .error e => .error e
      | .ok (token, rem) =>
          if token.length = 0 then .error .invalidTokenLength
          else .ok (.newToken token, rem)
  | 0x08 => decodeStreamPayload false false false bs
  | 0x09 => decodeStreamPayload false false true bs
  | 0x0a => decodeStreamPayload false true false bs
  | 0x0b => decodeStreamPayload false true true bs
  | 0x0c => decodeStreamPayload true false false bs
  | 0x0d => decodeStreamPayload true false true bs
  | 0x0e => decodeStreamPayload true true false bs
  | 0x0f => decodeStreamPayload true true true bs
  | 0x10 =>
      match Varint.decode bs with
      | .error e => .error e
      | .ok (maxData, rem) => .ok (.maxData maxData, rem)
  | 0x11 =>
      match Varint.decode bs with
      | .error e => .error e
      | .ok (streamId, r1) =>
          match Varint.decode r1 with
          | .error e => .error e
          | .ok (limit, rem) => .ok (.maxStreamData streamId limit, rem)
  | 0x12 =>
      match Varint.decode bs with
      | .error e => .error e
      | .ok (maxStreams, rem) => .ok (.maxStreams true maxStreams, rem)
  | 0x13 =>
      match Varint.decode bs with
      | .error e => .error e
      | .ok (maxStreams, rem) => .ok (.maxStreams false maxStreams, rem)
  | 0x14 =>
      match Varint.decode bs with
      | .error e => .error e
      | .ok (limit, rem) => .ok (.dataBlocked limit, rem)
  | 0x15 =>
      match Varint.decode bs with
      | .error e => .error e
      | .ok (streamId, r1) =>
          match Varint.decode r1 with
          | .error e => .error e
          | .ok (limit, rem) => .ok (.streamDataBlocked streamId limit, rem)
  | 0x16 =>
      match Varint.decode bs with
      | .error e => .error e
      | .ok (limit, rem) => .ok (.streamsBlocked true limit, rem)
  | 0x17 =>
      match Varint.decode bs with
      | .error e => .error e
      | .ok (limit, rem) => .ok (.streamsBlocked false limit, rem)
  | 0x18 =>
      match Varint.decode bs with
      | .error e => .error e
      | .ok (sequenceNumber, r1) =>
          match Varint.decode r1 with
          | .error e => .error e
          | .ok (retirePriorTo, r2) =>
              match r2 with
              | [] => .error .truncated
              | lenByte :: r3 =>
                  let cidLen := lenByte.toNat
                  if cidLen = 0 || cidLen > 20 then
                    .error .invalidCidLength
                  else
                    match splitFrameBytes cidLen r3 with
                    | none => .error .truncated
                    | some (cid, r4) =>
                        match splitFrameBytes 16 r4 with
                        | none => .error .truncated
                        | some (resetToken, rem) =>
                            .ok (.newConnectionId sequenceNumber retirePriorTo cid resetToken,
                              rem)
  | 0x19 =>
      match Varint.decode bs with
      | .error e => .error e
      | .ok (sequenceNumber, rem) => .ok (.retireConnectionId sequenceNumber, rem)
  | 0x1a =>
      match splitFrameExact 8 bs with
      | .error e => .error e
      | .ok (data, rem) => .ok (.pathChallenge data, rem)
  | 0x1b =>
      match splitFrameExact 8 bs with
      | .error e => .error e
      | .ok (data, rem) => .ok (.pathResponse data, rem)
  | 0x1c =>
      match Varint.decode bs with
      | .error e => .error e
      | .ok (errorCode, r1) =>
          match Varint.decode r1 with
          | .error e => .error e
          | .ok (frameType, r2) =>
              match decodeVarintBytes r2 with
              | .error e => .error e
              | .ok (reason, rem) => .ok (.connectionClose errorCode frameType reason, rem)
  | 0x1d =>
      match Varint.decode bs with
      | .error e => .error e
      | .ok (errorCode, r1) =>
          match decodeVarintBytes r1 with
          | .error e => .error e
          | .ok (reason, rem) => .ok (.connectionCloseApp errorCode reason, rem)
  | 0x1e => .ok (.handshakeDone, bs)
  | _ => .error .unknownFrameType

/-- Decode one frame from the start of `bs`, returning the frame and the remaining suffix.
PADDING consumes a single byte. Unknown and DATAGRAM frame types are refused with
`.unknownFrameType`; truncated fields, non-canonical varints and malformed lengths are refused
with the corresponding typed `CodecError`. -/
def decodeFrame (bs : Bytes) : Except CodecError (Frame × Bytes) :=
  match Varint.decode bs with
  | .error e => .error e
  | .ok (fty, rest) => decodeFrameBody fty.value rest

/-- Encode a frame into its wire bytes. STREAM frames always set the LEN bit and include the
LEN field; the OFF bit and Offset field are present exactly when the offset is non-zero.
Refuses invalid connection-ID, reset-token, path-data and NEW_TOKEN lengths and overflowed
length fields. -/
def encodeFrame : Frame → Except CodecError Bytes
  | .padding => .ok (frameTypeBytes 0x00 (by decide))
  | .ping => .ok (frameTypeBytes 0x01 (by decide))
  | .ack largest delay first ranges =>
      if h : ranges.length < 2 ^ 62 then
        .ok (frameTypeBytes 0x02 (by decide)
          ++ Varint.encode largest
          ++ Varint.encode delay
          ++ Varint.encode ⟨ranges.length, h⟩
          ++ Varint.encode first
          ++ encodeAckRanges ranges)
      else
        .error .overflow
  | .ackEcn largest delay first ranges ect0 ect1 ecnCe =>
      if h : ranges.length < 2 ^ 62 then
        .ok (frameTypeBytes 0x03 (by decide)
          ++ Varint.encode largest
          ++ Varint.encode delay
          ++ Varint.encode ⟨ranges.length, h⟩
          ++ Varint.encode first
          ++ encodeAckRanges ranges
          ++ Varint.encode ect0
          ++ Varint.encode ect1
          ++ Varint.encode ecnCe)
      else
        .error .overflow
  | .resetStream streamId errorCode finalSize =>
      .ok (frameTypeBytes 0x04 (by decide)
        ++ Varint.encode streamId
        ++ Varint.encode errorCode
        ++ Varint.encode finalSize)
  | .stopSending streamId errorCode =>
      .ok (frameTypeBytes 0x05 (by decide)
        ++ Varint.encode streamId
        ++ Varint.encode errorCode)
  | .crypto offset data =>
      if h : data.length < 2 ^ 62 then
        .ok (frameTypeBytes 0x06 (by decide)
          ++ Varint.encode offset
          ++ Varint.encode ⟨data.length, h⟩
          ++ data)
      else
        .error .overflow
  | .newToken token =>
      if token.length = 0 then
        .error .invalidTokenLength
      else if h : token.length < 2 ^ 62 then
        .ok (frameTypeBytes 0x07 (by decide)
          ++ Varint.encode ⟨token.length, h⟩
          ++ token)
      else
        .error .overflow
  | .stream streamId offset fin data =>
      if h : data.length < 2 ^ 62 then
        if offset.value = 0 then
          if fin then
            .ok (frameTypeBytes 0x0b (by decide)
              ++ Varint.encode streamId
              ++ Varint.encode ⟨data.length, h⟩
              ++ data)
          else
            .ok (frameTypeBytes 0x0a (by decide)
              ++ Varint.encode streamId
              ++ Varint.encode ⟨data.length, h⟩
              ++ data)
        else
          if fin then
            .ok (frameTypeBytes 0x0f (by decide)
              ++ Varint.encode streamId
              ++ Varint.encode offset
              ++ Varint.encode ⟨data.length, h⟩
              ++ data)
          else
            .ok (frameTypeBytes 0x0e (by decide)
              ++ Varint.encode streamId
              ++ Varint.encode offset
              ++ Varint.encode ⟨data.length, h⟩
              ++ data)
      else
        .error .overflow
  | .maxData maxData =>
      .ok (frameTypeBytes 0x10 (by decide) ++ Varint.encode maxData)
  | .maxStreamData streamId limit =>
      .ok (frameTypeBytes 0x11 (by decide)
        ++ Varint.encode streamId
        ++ Varint.encode limit)
  | .maxStreams bidi maxStreams =>
      .ok (frameTypeBytes (if bidi then 0x12 else 0x13) (by split <;> decide)
        ++ Varint.encode maxStreams)
  | .dataBlocked limit =>
      .ok (frameTypeBytes 0x14 (by decide) ++ Varint.encode limit)
  | .streamDataBlocked streamId limit =>
      .ok (frameTypeBytes 0x15 (by decide)
        ++ Varint.encode streamId
        ++ Varint.encode limit)
  | .streamsBlocked bidi limit =>
      .ok (frameTypeBytes (if bidi then 0x16 else 0x17) (by split <;> decide)
        ++ Varint.encode limit)
  | .newConnectionId sequenceNumber retirePriorTo cid resetToken =>
      if cid.length = 0 || cid.length > 20 then
        .error .invalidCidLength
      else if resetToken.length != 16 then
        .error .invalidLength
      else
        .ok (frameTypeBytes 0x18 (by decide)
          ++ Varint.encode sequenceNumber
          ++ Varint.encode retirePriorTo
          ++ [Varint.byteOf cid.length]
          ++ cid
          ++ resetToken)
  | .retireConnectionId sequenceNumber =>
      .ok (frameTypeBytes 0x19 (by decide) ++ Varint.encode sequenceNumber)
  | .pathChallenge data =>
      if data.length != 8 then
        .error .invalidLength
      else
        .ok (frameTypeBytes 0x1a (by decide) ++ data)
  | .pathResponse data =>
      if data.length != 8 then
        .error .invalidLength
      else
        .ok (frameTypeBytes 0x1b (by decide) ++ data)
  | .connectionClose errorCode frameType reason =>
      if h : reason.length < 2 ^ 62 then
        .ok (frameTypeBytes 0x1c (by decide)
          ++ Varint.encode errorCode
          ++ Varint.encode frameType
          ++ Varint.encode ⟨reason.length, h⟩
          ++ reason)
      else
        .error .overflow
  | .connectionCloseApp errorCode reason =>
      if h : reason.length < 2 ^ 62 then
        .ok (frameTypeBytes 0x1d (by decide)
          ++ Varint.encode errorCode
          ++ Varint.encode ⟨reason.length, h⟩
          ++ reason)
      else
        .error .overflow
  | .handshakeDone => .ok (frameTypeBytes 0x1e (by decide))

end Quic
