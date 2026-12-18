import Quic
import QuicCheck.Check

/-!
# Transport parameter codec check vectors

Hand-derived RFC 9000 §18 wire vectors for every QUIC v1 transport parameter, including
`preferred_address` with its trailing 16-byte stateless reset token (45-byte value), ascending-ID
encoding, well-formed unknown-parameter skipping, duplicate rejection (known and unknown IDs),
truncation, malformed value and fixed lengths, invalid connection-ID and stateless-reset-token
lengths, and valid controls in the same runs.
-/

namespace QuicCheck
namespace Vectors
namespace TransportParams

open Quic
open QuicCheck

private def v (n : Nat) (h : n < 2 ^ 62) : Varint := ⟨n, h⟩

private def zeros (n : Nat) : Bytes := List.replicate n (0 : UInt8)

private def emptyTp : TransportParameters := {}

private def tpOk (tp : TransportParameters) : Except CodecError TransportParameters :=
  .ok tp

private def tpErr (e : CodecError) : Except CodecError TransportParameters :=
  .error e

private def encErr (e : CodecError) : Except CodecError Bytes :=
  .error e

private def resetTok : Bytes :=
  [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
   0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10]

private def preferredAddr : PreferredAddress :=
  { ipv4 := [0xc0, 0x00, 0x02, 0x01]
    ipv4Port := 443
    ipv6 := [0x20, 0x01, 0x0d, 0xb8, 0x00, 0x00, 0x00, 0x00,
             0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01]
    ipv6Port := 8443
    connectionId := [0xaa, 0xbb, 0xcc, 0xdd]
    statelessResetToken := resetTok }

private def prefPrefixValue : Bytes :=
  [0xc0, 0x00, 0x02, 0x01, 0x01, 0xbb]
    ++ [0x20, 0x01, 0x0d, 0xb8, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01]
    ++ [0x20, 0xfb, 0x04, 0xaa, 0xbb, 0xcc, 0xdd]

private def prefTokenizedValue : Bytes := prefPrefixValue ++ resetTok

private def preferredAddrValue : Bytes := prefTokenizedValue

private def rfcWire : Bytes := [0x0d, 0x2d] ++ prefTokenizedValue
private def tokenlessBlock : Bytes := [0x0d, 0x1d] ++ prefPrefixValue
private def truncatedTokenWire : Bytes :=
  [0x0d, 0x25] ++ prefPrefixValue ++ resetTok.take 8
private def fifteenTokenWire : Bytes :=
  [0x0d, 0x2c] ++ prefPrefixValue ++ resetTok.take 15
private def seventeenTokenWire : Bytes :=
  [0x0d, 0x2e] ++ prefPrefixValue ++ resetTok ++ [0x11]
private def trailingTokenWire : Bytes :=
  [0x0d, 0x2e] ++ prefTokenizedValue ++ [0x00]

private def expectedPrefix : Bytes × Nat × Bytes × Nat × Bytes :=
  ([0xc0, 0x00, 0x02, 0x01], 443,
   [0x20, 0x01, 0x0d, 0xb8, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01], 8443,
   [0xaa, 0xbb, 0xcc, 0xdd])

private def decodePreferredPrefix (wire : Bytes) :
    Except CodecError (Option (Bytes × Nat × Bytes × Nat × Bytes)) :=
  match decodeTransportParameters wire with
  | .error e => .error e
  | .ok tp =>
      .ok (tp.preferredAddress.map
        (fun pa => (pa.ipv4, pa.ipv4Port, pa.ipv6, pa.ipv6Port, pa.connectionId)))

private def reencodeDecoded (wire : Bytes) : Except CodecError Bytes :=
  match decodeTransportParameters wire with
  | .error e => .error e
  | .ok tp => encodeTransportParameters tp

private def prefInvalid : Except CodecError (Option (Bytes × Nat × Bytes × Nat × Bytes)) :=
  .error .invalidLength

private def param0Bytes : Bytes := [0x00, 0x03, 0xaa, 0xbb, 0xcc]
private def param1Bytes : Bytes := [0x01, 0x02, 0x43, 0xe8]
private def param2Bytes : Bytes := [0x02, 0x10] ++ resetTok
private def param3Bytes : Bytes := [0x03, 0x02, 0x44, 0xb0]
private def param4Bytes : Bytes := [0x04, 0x04, 0x80, 0x10, 0x00, 0x00]
private def param5Bytes : Bytes := [0x05, 0x01, 0x25]
private def param6Bytes : Bytes := [0x06, 0x02, 0x7b, 0xbd]
private def param7Bytes : Bytes := [0x07, 0x02, 0x44, 0x00]
private def param8Bytes : Bytes := [0x08, 0x01, 0x0a]
private def param9Bytes : Bytes := [0x09, 0x01, 0x03]
private def param10Bytes : Bytes := [0x0a, 0x01, 0x03]
private def param11Bytes : Bytes := [0x0b, 0x01, 0x19]
private def param12Bytes : Bytes := [0x0c, 0x00]
private def param13Bytes : Bytes := [0x0d, 0x2d] ++ preferredAddrValue
private def param14Bytes : Bytes := [0x0e, 0x01, 0x02]
private def param15Bytes : Bytes := [0x0f, 0x02, 0x11, 0x22]
private def param16Bytes : Bytes := [0x10, 0x03, 0x33, 0x44, 0x55]

private def tp0 : TransportParameters :=
  { originalDestinationConnectionId := some [0xaa, 0xbb, 0xcc] }
private def tp1 : TransportParameters :=
  { maxIdleTimeout := some (v 1000 (by decide)) }
private def tp2 : TransportParameters :=
  { statelessResetToken := some resetTok }
private def tp3 : TransportParameters :=
  { maxUdpPayloadSize := some (v 1200 (by decide)) }
private def tp4 : TransportParameters :=
  { initialMaxData := some (v 1048576 (by decide)) }
private def tp5 : TransportParameters :=
  { initialMaxStreamDataBidiLocal := some (v 37 (by decide)) }
private def tp6 : TransportParameters :=
  { initialMaxStreamDataBidiRemote := some (v 15293 (by decide)) }
private def tp7 : TransportParameters :=
  { initialMaxStreamDataUni := some (v 1024 (by decide)) }
private def tp8 : TransportParameters :=
  { initialMaxStreamsBidi := some (v 10 (by decide)) }
private def tp9 : TransportParameters :=
  { initialMaxStreamsUni := some (v 3 (by decide)) }
private def tp10 : TransportParameters :=
  { ackDelayExponent := some (v 3 (by decide)) }
private def tp11 : TransportParameters :=
  { maxAckDelay := some (v 25 (by decide)) }
private def tp12 : TransportParameters :=
  { disableActiveMigration := true }
private def tp13 : TransportParameters :=
  { preferredAddress := some preferredAddr }
private def tp14 : TransportParameters :=
  { activeConnectionIdLimit := some (v 2 (by decide)) }
private def tp15 : TransportParameters :=
  { initialSourceConnectionId := some [0x11, 0x22] }
private def tp16 : TransportParameters :=
  { retrySourceConnectionId := some [0x33, 0x44, 0x55] }

private def allParams : TransportParameters :=
  { originalDestinationConnectionId := some [0xaa, 0xbb, 0xcc]
    maxIdleTimeout := some ⟨1000, by decide⟩
    statelessResetToken := some resetTok
    maxUdpPayloadSize := some ⟨1200, by decide⟩
    initialMaxData := some ⟨1048576, by decide⟩
    initialMaxStreamDataBidiLocal := some ⟨37, by decide⟩
    initialMaxStreamDataBidiRemote := some ⟨15293, by decide⟩
    initialMaxStreamDataUni := some ⟨1024, by decide⟩
    initialMaxStreamsBidi := some ⟨10, by decide⟩
    initialMaxStreamsUni := some ⟨3, by decide⟩
    ackDelayExponent := some ⟨3, by decide⟩
    maxAckDelay := some ⟨25, by decide⟩
    disableActiveMigration := true
    preferredAddress := some preferredAddr
    activeConnectionIdLimit := some ⟨2, by decide⟩
    initialSourceConnectionId := some [0x11, 0x22]
    retrySourceConnectionId := some [0x33, 0x44, 0x55] }

private def allParamsBytes : Bytes :=
  param0Bytes ++ param1Bytes ++ param2Bytes ++ param3Bytes ++ param4Bytes
    ++ param5Bytes ++ param6Bytes ++ param7Bytes ++ param8Bytes ++ param9Bytes
    ++ param10Bytes ++ param11Bytes ++ param12Bytes ++ param13Bytes ++ param14Bytes
    ++ param15Bytes ++ param16Bytes

private def allWireWithToken : Bytes :=
  param0Bytes ++ param1Bytes ++ param2Bytes ++ param3Bytes ++ param4Bytes
    ++ param5Bytes ++ param6Bytes ++ param7Bytes ++ param8Bytes ++ param9Bytes
    ++ param10Bytes ++ param11Bytes ++ param12Bytes ++ rfcWire ++ param14Bytes
    ++ param15Bytes ++ param16Bytes

/-- Valid encode/decode vectors for each RFC 9000 §18 parameter, ascending-ID encoding,
unknown-parameter skipping and empty parameter blocks, with valid controls. -/
def vectorCases : List CheckCase :=
  [ -- Empty parameter block decodes to all-absent parameters.
    checkEq "empty/decode" (tpOk emptyTp) (decodeTransportParameters [])
  , checkEq "empty/encode" (.ok []) (encodeTransportParameters emptyTp)
  , -- 0x00 original_destination_connection_id.
    checkEq "orig-dcid/encode" (.ok param0Bytes)
      (encodeTransportParameters tp0)
  , checkEq "orig-dcid/decode" (tpOk tp0) (decodeTransportParameters param0Bytes)
  , -- 0x01 max_idle_timeout (two-byte varint 1000).
    checkEq "max-idle/encode" (.ok param1Bytes)
      (encodeTransportParameters tp1)
  , checkEq "max-idle/decode" (tpOk tp1) (decodeTransportParameters param1Bytes)
  , -- 0x02 stateless_reset_token (16 bytes).
    checkEq "reset-token/encode" (.ok param2Bytes)
      (encodeTransportParameters tp2)
  , checkEq "reset-token/decode" (tpOk tp2) (decodeTransportParameters param2Bytes)
  , -- 0x03 max_udp_payload_size (two-byte varint 1200).
    checkEq "max-udp/encode" (.ok param3Bytes)
      (encodeTransportParameters tp3)
  , checkEq "max-udp/decode" (tpOk tp3) (decodeTransportParameters param3Bytes)
  , -- 0x04 initial_max_data (four-byte varint 1048576).
    checkEq "max-data/encode" (.ok param4Bytes)
      (encodeTransportParameters tp4)
  , checkEq "max-data/decode" (tpOk tp4) (decodeTransportParameters param4Bytes)
  , -- 0x05 initial_max_stream_data_bidi_local.
    checkEq "max-stream-bidi-local/encode" (.ok param5Bytes)
      (encodeTransportParameters tp5)
  , checkEq "max-stream-bidi-local/decode" (tpOk tp5)
      (decodeTransportParameters param5Bytes)
  , -- 0x06 initial_max_stream_data_bidi_remote.
    checkEq "max-stream-bidi-remote/encode" (.ok param6Bytes)
      (encodeTransportParameters tp6)
  , checkEq "max-stream-bidi-remote/decode" (tpOk tp6)
      (decodeTransportParameters param6Bytes)
  , -- 0x07 initial_max_stream_data_uni.
    checkEq "max-stream-uni/encode" (.ok param7Bytes)
      (encodeTransportParameters tp7)
  , checkEq "max-stream-uni/decode" (tpOk tp7)
      (decodeTransportParameters param7Bytes)
  , -- 0x08 initial_max_streams_bidi.
    checkEq "max-streams-bidi/encode" (.ok param8Bytes)
      (encodeTransportParameters tp8)
  , checkEq "max-streams-bidi/decode" (tpOk tp8)
      (decodeTransportParameters param8Bytes)
  , -- 0x09 initial_max_streams_uni.
    checkEq "max-streams-uni/encode" (.ok param9Bytes)
      (encodeTransportParameters tp9)
  , checkEq "max-streams-uni/decode" (tpOk tp9)
      (decodeTransportParameters param9Bytes)
  , -- 0x0a ack_delay_exponent.
    checkEq "ack-delay-exponent/encode" (.ok param10Bytes)
      (encodeTransportParameters tp10)
  , checkEq "ack-delay-exponent/decode" (tpOk tp10)
      (decodeTransportParameters param10Bytes)
  , -- 0x0b max_ack_delay.
    checkEq "max-ack-delay/encode" (.ok param11Bytes)
      (encodeTransportParameters tp11)
  , checkEq "max-ack-delay/decode" (tpOk tp11)
      (decodeTransportParameters param11Bytes)
  , -- 0x0c disable_active_migration (zero-length value).
    checkEq "disable-migration/encode" (.ok param12Bytes)
      (encodeTransportParameters tp12)
  , checkEq "disable-migration/decode" (tpOk tp12)
      (decodeTransportParameters param12Bytes)
  , -- 0x0d preferred_address.
    checkEq "preferred-address/encode" (.ok param13Bytes)
      (encodeTransportParameters tp13)
  , checkEq "preferred-address/decode" (tpOk tp13)
      (decodeTransportParameters param13Bytes)
  , -- RFC 9000 §18.2 preferred_address wire carrying the trailing 16-byte token.
    checkEq "preferred-address/rfc-wire-decode-prefix" (.ok (some expectedPrefix))
      (decodePreferredPrefix rfcWire)
  , checkEq "preferred-address/rfc-wire-roundtrip" (.ok rfcWire)
      (reencodeDecoded rfcWire)
  , -- 0x0e active_connection_id_limit.
    checkEq "active-cid-limit/encode" (.ok param14Bytes)
      (encodeTransportParameters tp14)
  , checkEq "active-cid-limit/decode" (tpOk tp14)
      (decodeTransportParameters param14Bytes)
  , -- 0x0f initial_source_connection_id.
    checkEq "initial-scid/encode" (.ok param15Bytes)
      (encodeTransportParameters tp15)
  , checkEq "initial-scid/decode" (tpOk tp15)
      (decodeTransportParameters param15Bytes)
  , -- 0x10 retry_source_connection_id.
    checkEq "retry-scid/encode" (.ok param16Bytes)
      (encodeTransportParameters tp16)
  , checkEq "retry-scid/decode" (tpOk tp16)
      (decodeTransportParameters param16Bytes)
  , -- All parameters encoded in ascending ID order and decoded back.
    checkEq "all/encode" (.ok allParamsBytes) (encodeTransportParameters allParams)
  , checkEq "all/decode" (tpOk allParams) (decodeTransportParameters allParamsBytes)
  , checkEq "preferred-address/all-wire-roundtrip" (.ok allWireWithToken)
      (reencodeDecoded allWireWithToken)
  , -- Well-formed unknown parameters are skipped (one-byte ID, zero length, two-byte ID),
    -- both alone and alongside known parameters.
    checkEq "unknown/one-byte" (tpOk emptyTp)
      (decodeTransportParameters [0x1f, 0x03, 0xaa, 0xbb, 0xcc])
  , checkEq "unknown/zero-length" (tpOk emptyTp)
      (decodeTransportParameters [0x1f, 0x00])
  , checkEq "unknown/two-byte-id" (tpOk emptyTp)
      (decodeTransportParameters [0x7b, 0xbd, 0x02, 0xde, 0xad])
  , checkEq "unknown/before-known" (tpOk tp8)
      (decodeTransportParameters ([0x1f, 0x01, 0xff] ++ param8Bytes))
  , checkEq "unknown/after-known" (tpOk tp8)
      (decodeTransportParameters (param8Bytes ++ [0x1f, 0x01, 0xff]))
  , -- Trailing bytes are preserved as part of the parameter block; an empty CID is valid.
    checkEq "empty-cid/decode" (tpOk { originalDestinationConnectionId := some [] })
      (decodeTransportParameters [0x00, 0x00])
  , checkEq "max-cid-20/decode" (tpOk { originalDestinationConnectionId := some (zeros 20) })
      (decodeTransportParameters ([0x00, 0x14] ++ zeros 20))
  ]

/-- Malformed parameter inputs: duplicate IDs (known and unknown), truncation, malformed value
lengths, invalid fixed lengths and CID lengths, with valid controls in the same run. -/
def malformedCases : List CheckCase :=
  [ -- Duplicate parameter IDs.
    checkEq "duplicate/known" (tpErr .duplicateParameter)
      (decodeTransportParameters ([0x08, 0x01, 0x05] ++ [0x08, 0x01, 0x06]))
  , checkEq "duplicate/known-same-value" (tpErr .duplicateParameter)
      (decodeTransportParameters ([0x08, 0x01, 0x05] ++ [0x08, 0x01, 0x05]))
  , checkEq "duplicate/unknown" (tpErr .duplicateParameter)
      (decodeTransportParameters ([0x1f, 0x01, 0xaa] ++ [0x1f, 0x01, 0xbb]))
  , checkEq "duplicate/unknown-two-byte" (tpErr .duplicateParameter)
      (decodeTransportParameters ([0x7b, 0xbd, 0x00] ++ [0x7b, 0xbd, 0x00]))
  , -- Truncated parameter IDs, lengths and values.
    checkEq "truncated/id" (tpErr .truncated) (decodeTransportParameters [0x40])
  , checkEq "truncated/length" (tpErr .truncated) (decodeTransportParameters [0x01])
  , checkEq "truncated/value" (tpErr .truncated)
      (decodeTransportParameters [0x01, 0x02, 0x43])
  , checkEq "truncated/preferred-address-value" (tpErr .truncated)
      (decodeTransportParameters ([0x0d, 0x2d] ++ preferredAddrValue.take 28))
  , -- Malformed value lengths and non-canonical inner varints.
    checkEq "value/trailing-varint-byte" (tpErr .invalidLength)
      (decodeTransportParameters [0x08, 0x02, 0x05, 0x00])
  , checkEq "value/noncanonical-varint" (tpErr .nonCanonical)
      (decodeTransportParameters [0x08, 0x02, 0x40, 0x01])
  , checkEq "value/truncated-varint" (tpErr .truncated)
      (decodeTransportParameters [0x08, 0x01])
  , checkEq "value/varint-length-prefix" (tpErr .truncated)
      (decodeTransportParameters [0x08, 0x40])
  , checkEq "noncanonical/id" (tpErr .nonCanonical)
      (decodeTransportParameters [0x40, 0x01, 0x01, 0x00])
  , -- Invalid fixed lengths.
    checkEq "reset-token/15" (tpErr .invalidLength)
      (decodeTransportParameters ([0x02, 0x0f] ++ zeros 15))
  , checkEq "reset-token/17" (tpErr .invalidLength)
      (decodeTransportParameters ([0x02, 0x11] ++ zeros 17))
  , checkEq "disable-migration/nonempty" (tpErr .invalidLength)
      (decodeTransportParameters [0x0c, 0x01, 0x00])
  , checkEq "preferred-address/short" (tpErr .invalidLength)
      (decodeTransportParameters [0x0d, 0x02, 0x00, 0x00])
  , checkEq "preferred-address/cid-length-mismatch" (tpErr .invalidLength)
      (decodeTransportParameters ([0x0d, 0x1b] ++ zeros 4 ++ zeros 2 ++ zeros 16
        ++ zeros 2 ++ [0x04] ++ zeros 2))
  , checkEq "preferred-address/trailing-byte" (tpErr .invalidLength)
      (decodeTransportParameters ([0x0d, 0x2e] ++ preferredAddrValue ++ [0x00]))
  , -- A tokenless preferred_address and malformed or trailing token lengths are refused, paired
    -- with the valid token-bearing control in each assertion.
    checkEq "preferred-address/tokenless-rejected" (tpErr .invalidLength)
      (decodeTransportParameters tokenlessBlock)
  , checkEq "preferred-address/token-missing-with-control"
      (.ok (some expectedPrefix), prefInvalid)
      (decodePreferredPrefix rfcWire, decodePreferredPrefix tokenlessBlock)
  , checkEq "preferred-address/token-truncated-8-with-control"
      (.ok (some expectedPrefix), prefInvalid)
      (decodePreferredPrefix rfcWire, decodePreferredPrefix truncatedTokenWire)
  , checkEq "preferred-address/token-15-with-control"
      (.ok (some expectedPrefix), prefInvalid)
      (decodePreferredPrefix rfcWire, decodePreferredPrefix fifteenTokenWire)
  , checkEq "preferred-address/token-17-with-control"
      (.ok (some expectedPrefix), prefInvalid)
      (decodePreferredPrefix rfcWire, decodePreferredPrefix seventeenTokenWire)
  , checkEq "preferred-address/token-trailing-byte-with-control"
      (.ok (some expectedPrefix), prefInvalid)
      (decodePreferredPrefix rfcWire, decodePreferredPrefix trailingTokenWire)
  , -- preferred_address with a zero-length or oversized CID (structurally invalid CID length).
    checkEq "preferred-address/cid-zero" (tpErr .invalidCidLength)
      (decodeTransportParameters ([0x0d, 0x19] ++ zeros 4 ++ zeros 2 ++ zeros 16
        ++ zeros 2 ++ [0x00]))
  , checkEq "preferred-address/cid-21" (tpErr .invalidCidLength)
      (decodeTransportParameters ([0x0d, 0x2e] ++ zeros 4 ++ zeros 2 ++ zeros 16
        ++ zeros 2 ++ [0x15] ++ zeros 21))
  , -- Invalid connection-ID lengths beyond 20 bytes.
    checkEq "orig-dcid/21" (tpErr .invalidCidLength)
      (decodeTransportParameters ([0x00, 0x15] ++ zeros 21))
  , checkEq "initial-scid/21" (tpErr .invalidCidLength)
      (decodeTransportParameters ([0x0f, 0x15] ++ zeros 21))
  , checkEq "retry-scid/21" (tpErr .invalidCidLength)
      (decodeTransportParameters ([0x10, 0x15] ++ zeros 21))
  , -- Valid controls in the same run.
    checkEq "control/max-idle" (tpOk tp1) (decodeTransportParameters param1Bytes)
  , checkEq "control/reset-token" (tpOk tp2) (decodeTransportParameters param2Bytes)
  , checkEq "control/max-cid-20" (tpOk { originalDestinationConnectionId := some (zeros 20) })
      (decodeTransportParameters ([0x00, 0x14] ++ zeros 20))
  , checkEq "control/unknown" (tpOk emptyTp)
      (decodeTransportParameters [0x1f, 0x02, 0xde, 0xad])
  ]

/-- Encoder refusals for structurally invalid fields, paired with valid encode controls. -/
def encodeRefusalCases : List CheckCase :=
  [ checkEq "encode/orig-dcid-21" (encErr .invalidCidLength)
      (encodeTransportParameters
        { originalDestinationConnectionId := some (zeros 21) })
  , checkEq "encode/initial-scid-21" (encErr .invalidCidLength)
      (encodeTransportParameters { initialSourceConnectionId := some (zeros 21) })
  , checkEq "encode/retry-scid-21" (encErr .invalidCidLength)
      (encodeTransportParameters { retrySourceConnectionId := some (zeros 21) })
  , checkEq "encode/reset-token-15" (encErr .invalidLength)
      (encodeTransportParameters { statelessResetToken := some (zeros 15) })
  , checkEq "encode/reset-token-17" (encErr .invalidLength)
      (encodeTransportParameters { statelessResetToken := some (zeros 17) })
  , checkEq "encode/preferred-address-ipv4-short" (encErr .invalidLength)
      (encodeTransportParameters
        { preferredAddress := some { preferredAddr with ipv4 := zeros 3 } })
  , checkEq "encode/preferred-address-ipv6-long" (encErr .invalidLength)
      (encodeTransportParameters
        { preferredAddress := some { preferredAddr with ipv6 := zeros 17 } })
  , checkEq "encode/preferred-address-port4-range" (encErr .invalidValue)
      (encodeTransportParameters
        { preferredAddress := some { preferredAddr with ipv4Port := 65536 } })
  , checkEq "encode/preferred-address-port6-range" (encErr .invalidValue)
      (encodeTransportParameters
        { preferredAddress := some { preferredAddr with ipv6Port := 65536 } })
  , checkEq "encode/preferred-address-cid-empty" (encErr .invalidCidLength)
      (encodeTransportParameters
        { preferredAddress := some { preferredAddr with connectionId := [] } })
  , checkEq "encode/preferred-address-cid-21" (encErr .invalidCidLength)
      (encodeTransportParameters
        { preferredAddress := some { preferredAddr with connectionId := zeros 21 } })
  , checkEq "encode/preferred-address-token-15" (encErr .invalidLength)
      (encodeTransportParameters
        { preferredAddress := some { preferredAddr with statelessResetToken := zeros 15 } })
  , checkEq "encode/preferred-address-token-17" (encErr .invalidLength)
      (encodeTransportParameters
        { preferredAddress := some { preferredAddr with statelessResetToken := zeros 17 } })
  , checkEq "encode/preferred-address-port-before-token" (encErr .invalidValue)
      (encodeTransportParameters
        { preferredAddress := some
            { preferredAddr with
                ipv4Port := 65536
                statelessResetToken := zeros 15 } })
  , checkEq "encode/preferred-address-cid-before-token" (encErr .invalidCidLength)
      (encodeTransportParameters
        { preferredAddress := some
            { preferredAddr with
                connectionId := []
                statelessResetToken := zeros 15 } })
  , -- Valid controls in the same run.
    checkEq "control/encode-orig-dcid-20" (.ok ([0x00, 0x14] ++ zeros 20))
      (encodeTransportParameters { originalDestinationConnectionId := some (zeros 20) })
  , checkEq "control/encode-reset-token" (.ok param2Bytes)
      (encodeTransportParameters tp2)
  , checkEq "control/encode-preferred-address" (.ok param13Bytes)
      (encodeTransportParameters tp13)
  ]

def groups : List CheckGroup :=
  [ { name := "transport-params/vectors", cases := vectorCases }
  , { name := "transport-params/malformed", cases := malformedCases }
  , { name := "transport-params/encode-refusals", cases := encodeRefusalCases }
  ]

end TransportParams
end Vectors
end QuicCheck
