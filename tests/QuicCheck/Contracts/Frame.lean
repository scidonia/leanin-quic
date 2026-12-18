import Quic
import QuicCheck.Check

/-!
# Behavior contracts for `Quic.Frame`

Public-API contract scenarios for the QUIC v1 frame codec: exact RFC 9000 §19 wire encodings
and decoded frame/trailing bytes for every frame type, typed refusals for malformed wire inputs
and structurally invalid frames, and valid controls in the same runs.
-/

namespace QuicCheck
namespace Contracts
namespace Frame

open Quic
open QuicCheck

private def v (n : Nat) (h : n < 2 ^ 62) : Varint := ⟨n, h⟩

private def zeros (n : Nat) : Bytes := List.replicate n (0 : UInt8)

private def resetTok : Bytes :=
  [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
   0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10]

private def pathData : Bytes :=
  [0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18]

private def frameOk (f : Frame) (rest : Bytes) : Except CodecError (Frame × Bytes) :=
  .ok (f, rest)

private def frameErr (e : CodecError) : Except CodecError (Frame × Bytes) :=
  .error e

private def encErr (e : CodecError) : Except CodecError Bytes :=
  .error e

private def ackFrame : Frame :=
  .ack (v 10 (by decide)) (v 3 (by decide)) (v 5 (by decide))
    [(v 1 (by decide), v 2 (by decide)), (v 3 (by decide), v 4 (by decide))]
private def ackBytes : Bytes :=
  [0x02, 0x0a, 0x03, 0x02, 0x05, 0x01, 0x02, 0x03, 0x04]

private def ackEcnFrame : Frame :=
  .ackEcn (v 10 (by decide)) (v 3 (by decide)) (v 5 (by decide))
    [(v 1 (by decide), v 2 (by decide))]
    (v 1 (by decide)) (v 2 (by decide)) (v 3 (by decide))
private def ackEcnBytes : Bytes :=
  [0x03, 0x0a, 0x03, 0x01, 0x05, 0x01, 0x02, 0x01, 0x02, 0x03]

private def newCidFrame : Frame :=
  .newConnectionId (v 1 (by decide)) (v 0 (by decide)) [0xaa, 0xbb] resetTok
private def newCidBytes : Bytes :=
  [0x18, 0x01, 0x00, 0x02, 0xaa, 0xbb] ++ resetTok

/-- Exact encode and decode vectors for every RFC 9000 §19 v1 frame type, including STREAM
LEN-present/LEN-absent and OFF/FIN variants, PADDING followed by another byte, ACK ranges, and
trailing bytes preserved after a decoded frame. -/
def vectorCases : List CheckCase :=
  [ -- PADDING is one byte per frame.
    checkEq "padding/encode" (.ok [0x00]) (encodeFrame .padding)
  , checkEq "padding/decode" (frameOk .padding []) (decodeFrame [0x00])
  , checkEq "padding/followed-by-byte" (frameOk .padding [0x01]) (decodeFrame [0x00, 0x01])
  , -- PING.
    checkEq "ping/encode" (.ok [0x01]) (encodeFrame .ping)
  , checkEq "ping/decode" (frameOk .ping []) (decodeFrame [0x01])
  , checkEq "ping/trailing" (frameOk .ping [0x00]) (decodeFrame [0x01, 0x00])
  , -- ACK with additional ranges and trailing bytes.
    checkEq "ack/encode" (.ok ackBytes) (encodeFrame ackFrame)
  , checkEq "ack/decode" (frameOk ackFrame []) (decodeFrame ackBytes)
  , checkEq "ack/trailing" (frameOk ackFrame [0xff]) (decodeFrame (ackBytes ++ [0xff]))
  , checkEq "ack-empty/encode" (.ok [0x02, 0x00, 0x00, 0x00, 0x00])
      (encodeFrame (.ack (v 0 (by decide)) (v 0 (by decide)) (v 0 (by decide)) []))
  , checkEq "ack-empty/decode"
      (frameOk (.ack (v 0 (by decide)) (v 0 (by decide)) (v 0 (by decide)) []) [])
      (decodeFrame [0x02, 0x00, 0x00, 0x00, 0x00])
  , -- ACK_ECN.
    checkEq "ackEcn/encode" (.ok ackEcnBytes) (encodeFrame ackEcnFrame)
  , checkEq "ackEcn/decode" (frameOk ackEcnFrame []) (decodeFrame ackEcnBytes)
  , -- RESET_STREAM.
    checkEq "resetStream/encode" (.ok [0x04, 0x04, 0x00, 0x40, 0x64])
      (encodeFrame (.resetStream (v 4 (by decide)) (v 0 (by decide)) (v 100 (by decide))))
  , checkEq "resetStream/decode"
      (frameOk (.resetStream (v 4 (by decide)) (v 0 (by decide)) (v 100 (by decide))) [])
      (decodeFrame [0x04, 0x04, 0x00, 0x40, 0x64])
  , -- STOP_SENDING.
    checkEq "stopSending/encode" (.ok [0x05, 0x00, 0x2a])
      (encodeFrame (.stopSending (v 0 (by decide)) (v 42 (by decide))))
  , checkEq "stopSending/decode"
      (frameOk (.stopSending (v 0 (by decide)) (v 42 (by decide))) [])
      (decodeFrame [0x05, 0x00, 0x2a])
  , -- CRYPTO.
    checkEq "crypto/encode" (.ok [0x06, 0x05, 0x02, 0xde, 0xad])
      (encodeFrame (.crypto (v 5 (by decide)) [0xde, 0xad]))
  , checkEq "crypto/decode"
      (frameOk (.crypto (v 5 (by decide)) [0xde, 0xad]) [])
      (decodeFrame [0x06, 0x05, 0x02, 0xde, 0xad])
  , -- NEW_TOKEN.
    checkEq "newToken/encode" (.ok [0x07, 0x03, 0xaa, 0xbb, 0xcc])
      (encodeFrame (.newToken [0xaa, 0xbb, 0xcc]))
  , checkEq "newToken/decode"
      (frameOk (.newToken [0xaa, 0xbb, 0xcc]) [])
      (decodeFrame [0x07, 0x03, 0xaa, 0xbb, 0xcc])
  , -- STREAM with LEN set, OFF absent and present, and FIN.
    checkEq "stream/encode-len" (.ok [0x0a, 0x04, 0x02, 0x11, 0x22])
      (encodeFrame (.stream (v 4 (by decide)) (v 0 (by decide)) false [0x11, 0x22]))
  , checkEq "stream/decode-len"
      (frameOk (.stream (v 4 (by decide)) (v 0 (by decide)) false [0x11, 0x22]) [])
      (decodeFrame [0x0a, 0x04, 0x02, 0x11, 0x22])
  , checkEq "stream/decode-len-trailing"
      (frameOk (.stream (v 4 (by decide)) (v 0 (by decide)) false [0x11, 0x22]) [0x01])
      (decodeFrame [0x0a, 0x04, 0x02, 0x11, 0x22, 0x01])
  , checkEq "stream/encode-off-fin" (.ok [0x0f, 0x04, 0x0a, 0x01, 0x33])
      (encodeFrame (.stream (v 4 (by decide)) (v 10 (by decide)) true [0x33]))
  , checkEq "stream/decode-off-fin"
      (frameOk (.stream (v 4 (by decide)) (v 10 (by decide)) true [0x33]) [])
      (decodeFrame [0x0f, 0x04, 0x0a, 0x01, 0x33])
  , checkEq "stream/encode-fin-no-off" (.ok [0x0b, 0x04, 0x02, 0x11, 0x22])
      (encodeFrame (.stream (v 4 (by decide)) (v 0 (by decide)) true [0x11, 0x22]))
  , -- STREAM with LEN absent consumes the remainder.
    checkEq "stream/decode-no-len"
      (frameOk (.stream (v 4 (by decide)) (v 0 (by decide)) false [0x11, 0x22]) [])
      (decodeFrame [0x08, 0x04, 0x11, 0x22])
  , checkEq "stream/decode-no-len-off-fin"
      (frameOk (.stream (v 4 (by decide)) (v 10 (by decide)) true [0x33, 0x44]) [])
      (decodeFrame [0x0d, 0x04, 0x0a, 0x33, 0x44])
  , -- MAX_DATA with a two-byte varint value (RFC 9000 §16 vector 15293 = 0x7b 0xbd).
    checkEq "maxData/encode" (.ok [0x10, 0x7b, 0xbd])
      (encodeFrame (.maxData (v 15293 (by decide))))
  , checkEq "maxData/decode"
      (frameOk (.maxData (v 15293 (by decide))) [])
      (decodeFrame [0x10, 0x7b, 0xbd])
  , -- MAX_STREAM_DATA.
    checkEq "maxStreamData/encode" (.ok [0x11, 0x04, 0x25])
      (encodeFrame (.maxStreamData (v 4 (by decide)) (v 37 (by decide))))
  , checkEq "maxStreamData/decode"
      (frameOk (.maxStreamData (v 4 (by decide)) (v 37 (by decide))) [])
      (decodeFrame [0x11, 0x04, 0x25])
  , -- MAX_STREAMS bidi and uni.
    checkEq "maxStreams-bidi/encode" (.ok [0x12, 0x05])
      (encodeFrame (.maxStreams true (v 5 (by decide))))
  , checkEq "maxStreams-bidi/decode"
      (frameOk (.maxStreams true (v 5 (by decide))) [])
      (decodeFrame [0x12, 0x05])
  , checkEq "maxStreams-uni/encode" (.ok [0x13, 0x06])
      (encodeFrame (.maxStreams false (v 6 (by decide))))
  , checkEq "maxStreams-uni/decode"
      (frameOk (.maxStreams false (v 6 (by decide))) [])
      (decodeFrame [0x13, 0x06])
  , -- DATA_BLOCKED.
    checkEq "dataBlocked/encode" (.ok [0x14, 0x25])
      (encodeFrame (.dataBlocked (v 37 (by decide))))
  , checkEq "dataBlocked/decode"
      (frameOk (.dataBlocked (v 37 (by decide))) [])
      (decodeFrame [0x14, 0x25])
  , -- STREAM_DATA_BLOCKED.
    checkEq "streamDataBlocked/encode" (.ok [0x15, 0x04, 0x25])
      (encodeFrame (.streamDataBlocked (v 4 (by decide)) (v 37 (by decide))))
  , checkEq "streamDataBlocked/decode"
      (frameOk (.streamDataBlocked (v 4 (by decide)) (v 37 (by decide))) [])
      (decodeFrame [0x15, 0x04, 0x25])
  , -- STREAMS_BLOCKED bidi and uni.
    checkEq "streamsBlocked-bidi/encode" (.ok [0x16, 0x05])
      (encodeFrame (.streamsBlocked true (v 5 (by decide))))
  , checkEq "streamsBlocked-bidi/decode"
      (frameOk (.streamsBlocked true (v 5 (by decide))) [])
      (decodeFrame [0x16, 0x05])
  , checkEq "streamsBlocked-uni/encode" (.ok [0x17, 0x06])
      (encodeFrame (.streamsBlocked false (v 6 (by decide))))
  , checkEq "streamsBlocked-uni/decode"
      (frameOk (.streamsBlocked false (v 6 (by decide))) [])
      (decodeFrame [0x17, 0x06])
  , -- NEW_CONNECTION_ID.
    checkEq "newConnectionId/encode" (.ok newCidBytes) (encodeFrame newCidFrame)
  , checkEq "newConnectionId/decode" (frameOk newCidFrame []) (decodeFrame newCidBytes)
  , -- RETIRE_CONNECTION_ID.
    checkEq "retireConnectionId/encode" (.ok [0x19, 0x07])
      (encodeFrame (.retireConnectionId (v 7 (by decide))))
  , checkEq "retireConnectionId/decode"
      (frameOk (.retireConnectionId (v 7 (by decide))) [])
      (decodeFrame [0x19, 0x07])
  , -- PATH_CHALLENGE and PATH_RESPONSE.
    checkEq "pathChallenge/encode" (.ok ([0x1a] ++ pathData))
      (encodeFrame (.pathChallenge pathData))
  , checkEq "pathChallenge/decode" (frameOk (.pathChallenge pathData) [])
      (decodeFrame ([0x1a] ++ pathData))
  , checkEq "pathResponse/encode" (.ok ([0x1b] ++ pathData))
      (encodeFrame (.pathResponse pathData))
  , checkEq "pathResponse/decode" (frameOk (.pathResponse pathData) [])
      (decodeFrame ([0x1b] ++ pathData))
  , -- CONNECTION_CLOSE transport and application.
    checkEq "connectionClose/encode" (.ok [0x1c, 0x00, 0x06, 0x03, 0x62, 0x61, 0x64])
      (encodeFrame (.connectionClose (v 0 (by decide)) (v 6 (by decide)) [0x62, 0x61, 0x64]))
  , checkEq "connectionClose/decode"
      (frameOk (.connectionClose (v 0 (by decide)) (v 6 (by decide)) [0x62, 0x61, 0x64]) [])
      (decodeFrame [0x1c, 0x00, 0x06, 0x03, 0x62, 0x61, 0x64])
  , checkEq "connectionCloseApp/encode" (.ok [0x1d, 0x01, 0x02, 0x6f, 0x6b])
      (encodeFrame (.connectionCloseApp (v 1 (by decide)) [0x6f, 0x6b]))
  , checkEq "connectionCloseApp/decode"
      (frameOk (.connectionCloseApp (v 1 (by decide)) [0x6f, 0x6b]) [])
      (decodeFrame [0x1d, 0x01, 0x02, 0x6f, 0x6b])
  , -- HANDSHAKE_DONE.
    checkEq "handshakeDone/encode" (.ok [0x1e]) (encodeFrame .handshakeDone)
  , checkEq "handshakeDone/decode" (frameOk .handshakeDone []) (decodeFrame [0x1e])
  ]

/-- Malformed wire inputs refused with typed `CodecError` values: unknown/DATAGRAM types,
truncated fields, overlong/non-canonical varints, invalid connection-ID/token lengths, and
malformed STREAM lengths, paired with valid controls in the same run. -/
def malformedCases : List CheckCase :=
  [ -- Unknown and excluded DATAGRAM frame types.
    checkEq "unknown/datagram-0x30" (frameErr .unknownFrameType) (decodeFrame [0x30])
  , checkEq "unknown/datagram-0x31" (frameErr .unknownFrameType) (decodeFrame [0x31])
  , checkEq "unknown/0x1f" (frameErr .unknownFrameType) (decodeFrame [0x1f])
  , checkEq "unknown/0x20" (frameErr .unknownFrameType) (decodeFrame [0x20])
  , checkEq "unknown/two-byte-64" (frameErr .unknownFrameType) (decodeFrame [0x40, 0x40])
  , -- Truncated frame types and fields.
    checkEq "truncated/empty" (frameErr .truncated) (decodeFrame [])
  , checkEq "truncated/type-prefix" (frameErr .truncated) (decodeFrame [0x40])
  , checkEq "noncanonical/type" (frameErr .nonCanonical) (decodeFrame [0x40, 0x01])
  , checkEq "truncated/ack-header" (frameErr .truncated) (decodeFrame [0x02])
  , checkEq "truncated/ack-first-range" (frameErr .truncated)
      (decodeFrame [0x02, 0x01, 0x00, 0x00])
  , checkEq "truncated/ack-range-pair" (frameErr .truncated)
      (decodeFrame [0x02, 0x01, 0x00, 0x01, 0x00, 0x01])
  , checkEq "truncated/reset-stream" (frameErr .truncated) (decodeFrame [0x04, 0x04])
  , checkEq "truncated/stop-sending" (frameErr .truncated) (decodeFrame [0x05, 0x00])
  , checkEq "truncated/crypto-data" (frameErr .truncated)
      (decodeFrame [0x06, 0x01, 0x03, 0xde, 0xad])
  , checkEq "truncated/new-token" (frameErr .truncated)
      (decodeFrame [0x07, 0x03, 0xaa])
  , checkEq "truncated/stream-len-field" (frameErr .truncated)
      (decodeFrame [0x0a, 0x04])
  , checkEq "overlong/stream-len" (frameErr .truncated)
      (decodeFrame [0x0a, 0x04, 0x02, 0x11])
  , checkEq "truncated/max-data" (frameErr .truncated) (decodeFrame [0x10])
  , checkEq "truncated/max-stream-data" (frameErr .truncated)
      (decodeFrame [0x11, 0x04])
  , checkEq "truncated/stream-data-blocked" (frameErr .truncated)
      (decodeFrame [0x15, 0x04])
  , checkEq "truncated/new-cid-length-byte" (frameErr .truncated)
      (decodeFrame [0x18, 0x00, 0x00])
  , checkEq "truncated/new-cid-cid" (frameErr .truncated)
      (decodeFrame [0x18, 0x00, 0x00, 0x02, 0xaa])
  , checkEq "truncated/new-cid-reset-token" (frameErr .truncated)
      (decodeFrame ([0x18, 0x00, 0x00, 0x02, 0xaa, 0xbb] ++ resetTok.drop 1))
  , checkEq "truncated/path-challenge" (frameErr .truncated)
      (decodeFrame [0x1a])
  , checkEq "truncated/path-challenge-short" (frameErr .truncated)
      (decodeFrame ([0x1a] ++ pathData.take 7))
  , checkEq "truncated/path-response" (frameErr .truncated)
      (decodeFrame ([0x1b] ++ pathData.take 7))
  , checkEq "truncated/connection-close-reason" (frameErr .truncated)
      (decodeFrame [0x1c, 0x00, 0x00, 0x03, 0x61])
  , checkEq "truncated/connection-close-app" (frameErr .truncated)
      (decodeFrame [0x1d, 0x01])
  , -- Invalid CID and token lengths and non-canonical inner varints.
    checkEq "invalid/cid-zero" (frameErr .invalidCidLength)
      (decodeFrame [0x18, 0x00, 0x00, 0x00])
  , checkEq "invalid/cid-21" (frameErr .invalidCidLength)
      (decodeFrame ([0x18, 0x00, 0x00, 0x15] ++ zeros 21 ++ resetTok))
  , checkEq "invalid/new-token-empty" (frameErr .invalidTokenLength)
      (decodeFrame [0x07, 0x00])
  , checkEq "noncanonical/ack-largest" (frameErr .nonCanonical)
      (decodeFrame [0x02, 0x40, 0x01, 0x00, 0x00, 0x00])
  , checkEq "noncanonical/stream-id" (frameErr .nonCanonical)
      (decodeFrame [0x08, 0x40, 0x01])
  , -- Valid controls in the same run.
    checkEq "control/ping" (frameOk .ping []) (decodeFrame [0x01])
  , checkEq "control/padding" (frameOk .padding []) (decodeFrame [0x00])
  , checkEq "control/stream-no-len"
      (frameOk (.stream (v 4 (by decide)) (v 0 (by decide)) false [0x11, 0x22]) [])
      (decodeFrame [0x08, 0x04, 0x11, 0x22])
  , checkEq "control/ack" (frameOk ackFrame []) (decodeFrame ackBytes)
  , checkEq "control/new-connection-id" (frameOk newCidFrame []) (decodeFrame newCidBytes)
  ]

/-- Structurally invalid frames refused by `encodeFrame` with typed `CodecError` values,
paired with valid encode controls in the same run. -/
def encodeRefusalCases : List CheckCase :=
  [ checkEq "encode/cid-empty" (encErr .invalidCidLength)
      (encodeFrame (.newConnectionId (v 0 (by decide)) (v 0 (by decide)) [] resetTok))
  , checkEq "encode/cid-21" (encErr .invalidCidLength)
      (encodeFrame (.newConnectionId (v 0 (by decide)) (v 0 (by decide)) (zeros 21) resetTok))
  , checkEq "encode/reset-token-15" (encErr .invalidLength)
      (encodeFrame (.newConnectionId (v 0 (by decide)) (v 0 (by decide)) [0xaa] (zeros 15)))
  , checkEq "encode/reset-token-17" (encErr .invalidLength)
      (encodeFrame (.newConnectionId (v 0 (by decide)) (v 0 (by decide)) [0xaa] (zeros 17)))
  , checkEq "encode/new-token-empty" (encErr .invalidTokenLength)
      (encodeFrame (.newToken []))
  , checkEq "encode/path-challenge-7" (encErr .invalidLength)
      (encodeFrame (.pathChallenge (pathData.take 7)))
  , checkEq "encode/path-challenge-9" (encErr .invalidLength)
      (encodeFrame (.pathChallenge (pathData ++ [0x00])))
  , checkEq "encode/path-response-7" (encErr .invalidLength)
      (encodeFrame (.pathResponse (pathData.take 7)))
  , checkEq "encode/path-response-9" (encErr .invalidLength)
      (encodeFrame (.pathResponse (pathData ++ [0x00])))
  , -- Valid controls in the same run.
    checkEq "control/encode-new-cid" (.ok newCidBytes) (encodeFrame newCidFrame)
  , checkEq "control/encode-path-challenge" (.ok ([0x1a] ++ pathData))
      (encodeFrame (.pathChallenge pathData))
  , checkEq "control/encode-new-token" (.ok [0x07, 0x03, 0xaa, 0xbb, 0xcc])
      (encodeFrame (.newToken [0xaa, 0xbb, 0xcc]))
  ]

def groups : List CheckGroup :=
  [ { name := "contract/frame/vectors", cases := vectorCases }
  , { name := "contract/frame/malformed", cases := malformedCases }
  , { name := "contract/frame/encode-refusals", cases := encodeRefusalCases }
  ]

end Frame
end Contracts
end QuicCheck
