import Quic
import QuicCheck.Check

/-!
# Behavior contracts for `Quic.TransportParams`

Public-API contract scenarios for the QUIC v1 transport parameter codec: exact RFC 9000 §18
wire encodings and round-trips for every v1 parameter (including `preferred_address` with its
trailing 16-byte stateless reset token and 45-byte value / `0x2d` length, empty and
maximum-length connection IDs, and unknown-parameter skipping), typed refusals for malformed
parameter blocks and structurally invalid parameter sets, and valid controls in the same runs.
-/

namespace QuicCheck
namespace Contracts
namespace TransportParams

open Quic
open QuicCheck

private def v (n : Nat) (hn : n < 2 ^ 62) : Varint :=
  ⟨n, hn⟩

private def zeros (n : Nat) : Bytes := List.replicate n (0 : UInt8)

private def encOk (bytes : Bytes) : Except CodecError Bytes := .ok bytes

private def encErr (err : CodecError) : Except CodecError Bytes := .error err

private def decOk (tp : TransportParameters) : Except CodecError TransportParameters := .ok tp

private def decErr (err : CodecError) : Except CodecError TransportParameters := .error err

private def emptyTp : TransportParameters :=
  { originalDestinationConnectionId := none }

private def resetToken : Bytes :=
  [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
   0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10]

private def ipv4 : Bytes := [0xc0, 0x00, 0x02, 0x01]

private def ipv6 : Bytes :=
  [0x20, 0x01, 0x0d, 0xb8, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01]

private def prefCid : Bytes := [0xde, 0xad, 0xbe, 0xef]

private def prefAddr : PreferredAddress :=
  { ipv4 := ipv4
    ipv4Port := 443
    ipv6 := ipv6
    ipv6Port := 4433
    connectionId := prefCid
    statelessResetToken := resetToken }

/-- IPv4 (4) || IPv4 port 443 (2) || IPv6 (16) || IPv6 port 4433 (2) ||
CID length 4 (1) || CID (4): 29 bytes before the trailing 16-byte token. -/
private def prefPrefixValue : Bytes :=
  ipv4 ++ [0x01, 0xbb] ++ ipv6 ++ [0x11, 0x51, 0x04] ++ prefCid

private def prefTokenizedValue : Bytes := prefPrefixValue ++ resetToken

/-- The RFC 9000 §18.2 preferred_address value: 29-byte prefix plus the 16-byte token, 45
bytes (`0x2d`). -/
private def prefAddrValue : Bytes := prefTokenizedValue

private def rfcWire : Bytes := [0x0d, 0x2d] ++ prefTokenizedValue
private def tokenlessBlock : Bytes := [0x0d, 0x1d] ++ prefPrefixValue
private def truncatedTokenWire : Bytes :=
  [0x0d, 0x25] ++ prefPrefixValue ++ resetToken.take 8
private def fifteenTokenWire : Bytes :=
  [0x0d, 0x2c] ++ prefPrefixValue ++ resetToken.take 15
private def seventeenTokenWire : Bytes :=
  [0x0d, 0x2e] ++ prefPrefixValue ++ resetToken ++ [0x11]
private def trailingTokenWire : Bytes :=
  [0x0d, 0x2e] ++ prefTokenizedValue ++ [0x00]

private def expectedPrefix : Bytes × Nat × Bytes × Nat × Bytes :=
  (ipv4, 443, ipv6, 4433, prefCid)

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

private def origCidBytes : Bytes := [0xaa, 0xbb]
private def initSrcCidBytes : Bytes := [0xca, 0xfe]
private def retryCidBytes : Bytes := [0xba, 0xbe]

private def origCidTp : TransportParameters :=
  { originalDestinationConnectionId := some origCidBytes }
private def maxIdleTp : TransportParameters :=
  { maxIdleTimeout := some (v 1000 (by decide)) }
private def resetTokenTp : TransportParameters :=
  { statelessResetToken := some resetToken }
private def maxUdpTp : TransportParameters :=
  { maxUdpPayloadSize := some (v 1200 (by decide)) }
private def maxDataTp : TransportParameters :=
  { initialMaxData := some (v 10000 (by decide)) }
private def bidiLocalTp : TransportParameters :=
  { initialMaxStreamDataBidiLocal := some (v 4096 (by decide)) }
private def bidiRemoteTp : TransportParameters :=
  { initialMaxStreamDataBidiRemote := some (v 8192 (by decide)) }
private def streamUniTp : TransportParameters :=
  { initialMaxStreamDataUni := some (v 2048 (by decide)) }
private def streamsBidiTp : TransportParameters :=
  { initialMaxStreamsBidi := some (v 100 (by decide)) }
private def streamsUniTp : TransportParameters :=
  { initialMaxStreamsUni := some (v 3 (by decide)) }
private def ackDelayExpTp : TransportParameters :=
  { ackDelayExponent := some (v 10 (by decide)) }
private def maxAckDelayTp : TransportParameters :=
  { maxAckDelay := some (v 25 (by decide)) }
private def disableMigrationTp : TransportParameters :=
  { disableActiveMigration := true }
private def preferredTp : TransportParameters :=
  { preferredAddress := some prefAddr }
private def activeCidLimitTp : TransportParameters :=
  { activeConnectionIdLimit := some (v 8 (by decide)) }
private def initSrcTp : TransportParameters :=
  { initialSourceConnectionId := some initSrcCidBytes }
private def retrySrcTp : TransportParameters :=
  { retrySourceConnectionId := some retryCidBytes }

private def origCidWire : Bytes := [0x00, 0x02, 0xaa, 0xbb]
private def maxIdleWire : Bytes := [0x01, 0x02, 0x43, 0xe8]
private def resetTokenWire : Bytes := [0x02, 0x10] ++ resetToken
private def maxUdpWire : Bytes := [0x03, 0x02, 0x44, 0xb0]
private def maxDataWire : Bytes := [0x04, 0x02, 0x67, 0x10]
private def bidiLocalWire : Bytes := [0x05, 0x02, 0x50, 0x00]
private def bidiRemoteWire : Bytes := [0x06, 0x02, 0x60, 0x00]
private def streamUniWire : Bytes := [0x07, 0x02, 0x48, 0x00]
private def streamsBidiWire : Bytes := [0x08, 0x02, 0x40, 0x64]
private def streamsUniWire : Bytes := [0x09, 0x01, 0x03]
private def ackDelayExpWire : Bytes := [0x0a, 0x01, 0x0a]
private def maxAckDelayWire : Bytes := [0x0b, 0x01, 0x19]
private def disableMigrationWire : Bytes := [0x0c, 0x00]
private def preferredAddrWire : Bytes := [0x0d, 0x2d] ++ prefAddrValue
private def activeCidLimitWire : Bytes := [0x0e, 0x01, 0x08]
private def initSrcWire : Bytes := [0x0f, 0x02, 0xca, 0xfe]
private def retrySrcWire : Bytes := [0x10, 0x02, 0xba, 0xbe]

private def allTp : TransportParameters :=
  { originalDestinationConnectionId := some origCidBytes
    maxIdleTimeout := some (v 1000 (by decide))
    statelessResetToken := some resetToken
    maxUdpPayloadSize := some (v 1200 (by decide))
    initialMaxData := some (v 10000 (by decide))
    initialMaxStreamDataBidiLocal := some (v 4096 (by decide))
    initialMaxStreamDataBidiRemote := some (v 8192 (by decide))
    initialMaxStreamDataUni := some (v 2048 (by decide))
    initialMaxStreamsBidi := some (v 100 (by decide))
    initialMaxStreamsUni := some (v 3 (by decide))
    ackDelayExponent := some (v 10 (by decide))
    maxAckDelay := some (v 25 (by decide))
    disableActiveMigration := true
    preferredAddress := some prefAddr
    activeConnectionIdLimit := some (v 8 (by decide))
    initialSourceConnectionId := some initSrcCidBytes
    retrySourceConnectionId := some retryCidBytes }

private def allWire : Bytes :=
  origCidWire ++ maxIdleWire ++ resetTokenWire ++ maxUdpWire ++ maxDataWire
    ++ bidiLocalWire ++ bidiRemoteWire ++ streamUniWire ++ streamsBidiWire
    ++ streamsUniWire ++ ackDelayExpWire ++ maxAckDelayWire ++ disableMigrationWire
    ++ preferredAddrWire ++ activeCidLimitWire ++ initSrcWire ++ retrySrcWire

private def allWireWithToken : Bytes :=
  origCidWire ++ maxIdleWire ++ resetTokenWire ++ maxUdpWire ++ maxDataWire
    ++ bidiLocalWire ++ bidiRemoteWire ++ streamUniWire ++ streamsBidiWire
    ++ streamsUniWire ++ ackDelayExpWire ++ maxAckDelayWire ++ disableMigrationWire
    ++ rfcWire ++ activeCidLimitWire ++ initSrcWire ++ retrySrcWire

private def paramCases (label : String) (tp : TransportParameters) (bytes : Bytes) :
    List CheckCase :=
  [ checkEq s!"{label}/encode" (encOk bytes) (encodeTransportParameters tp)
  , checkEq s!"{label}/decode" (decOk tp) (decodeTransportParameters bytes)
  ]

private def emptyCidTp : TransportParameters :=
  { originalDestinationConnectionId := some [] }

private def emptyCidWire : Bytes := [0x00, 0x00]

private def maxCidTp : TransportParameters :=
  { initialSourceConnectionId := some (zeros 20) }

private def maxCidWire : Bytes := [0x0f, 0x14] ++ zeros 20

/-- Exact RFC 9000 §18 wire vectors for the empty block and each of the 17 v1 parameters,
with encode and decode round-trip, the all-parameters ascending block, unknown-parameter
skipping, and empty/maximum-length connection IDs. -/
def vectorCases : List CheckCase :=
  (paramCases "empty" emptyTp [])
    ++ paramCases "param-00-original-destination-cid" origCidTp origCidWire
    ++ paramCases "param-01-max-idle-timeout" maxIdleTp maxIdleWire
    ++ paramCases "param-02-stateless-reset-token" resetTokenTp resetTokenWire
    ++ paramCases "param-03-max-udp-payload-size" maxUdpTp maxUdpWire
    ++ paramCases "param-04-initial-max-data" maxDataTp maxDataWire
    ++ paramCases "param-05-initial-max-stream-data-bidi-local" bidiLocalTp bidiLocalWire
    ++ paramCases "param-06-initial-max-stream-data-bidi-remote" bidiRemoteTp bidiRemoteWire
    ++ paramCases "param-07-initial-max-stream-data-uni" streamUniTp streamUniWire
    ++ paramCases "param-08-initial-max-streams-bidi" streamsBidiTp streamsBidiWire
    ++ paramCases "param-09-initial-max-streams-uni" streamsUniTp streamsUniWire
    ++ paramCases "param-0a-ack-delay-exponent" ackDelayExpTp ackDelayExpWire
    ++ paramCases "param-0b-max-ack-delay" maxAckDelayTp maxAckDelayWire
    ++ paramCases "param-0c-disable-active-migration" disableMigrationTp disableMigrationWire
    ++ paramCases "param-0d-preferred-address" preferredTp preferredAddrWire
    ++ paramCases "param-0e-active-connection-id-limit" activeCidLimitTp activeCidLimitWire
    ++ paramCases "param-0f-initial-source-cid" initSrcTp initSrcWire
    ++ paramCases "param-10-retry-source-cid" retrySrcTp retrySrcWire
    ++ [ checkEq "all/encode-ascending" (encOk allWire) (encodeTransportParameters allTp)
       , checkEq "all/decode" (decOk allTp) (decodeTransportParameters allWire)
       , -- RFC 9000 §18.2 preferred_address wire carrying the trailing 16-byte token.
         checkEq "preferred-address/rfc-wire-decode-prefix" (.ok (some expectedPrefix))
           (decodePreferredPrefix rfcWire)
       , checkEq "preferred-address/rfc-wire-roundtrip" (.ok rfcWire)
           (reencodeDecoded rfcWire)
       , checkEq "preferred-address/all-wire-roundtrip" (.ok allWireWithToken)
           (reencodeDecoded allWireWithToken)
       , -- Unknown parameters alone and beside known ones are skipped.
         checkEq "unknown/alone" (decOk emptyTp)
           (decodeTransportParameters [0x1f, 0x02, 0xaa, 0xbb])
       , checkEq "unknown/alone-multibyte-id" (decOk emptyTp)
           (decodeTransportParameters [0x40, 0x40, 0x01, 0x99])
       , checkEq "unknown/beside-known"
           (decOk { originalDestinationConnectionId := some origCidBytes,
                    initialMaxStreamsBidi := some (v 100 (by decide)) })
           (decodeTransportParameters
             [0x00, 0x02, 0xaa, 0xbb, 0x1f, 0x01, 0x99, 0x08, 0x02, 0x40, 0x64])
       , -- Empty and maximum-length connection IDs.
         checkEq "cid/empty-encode" (encOk emptyCidWire) (encodeTransportParameters emptyCidTp)
       , checkEq "cid/empty-decode" (decOk emptyCidTp) (decodeTransportParameters emptyCidWire)
       , checkEq "cid/max-20-encode" (encOk maxCidWire) (encodeTransportParameters maxCidTp)
       , checkEq "cid/max-20-decode" (decOk maxCidTp) (decodeTransportParameters maxCidWire)
       ]

/-- Malformed parameter blocks refused with typed `CodecError` values: duplicate known and
unknown IDs, truncated parameter fields, malformed preferred-address values, non-canonical
varints, malformed varint value lengths, invalid fixed lengths and invalid connection-ID
lengths, paired with valid controls in the same run. -/
def malformedCases : List CheckCase :=
  [ -- Duplicate parameter IDs, including unknown IDs.
    checkEq "duplicate/known-streams-bidi" (decErr .duplicateParameter)
      (decodeTransportParameters [0x08, 0x01, 0x01, 0x08, 0x01, 0x02])
  , checkEq "duplicate/known-empty-cids" (decErr .duplicateParameter)
      (decodeTransportParameters [0x00, 0x00, 0x00, 0x00])
  , checkEq "duplicate/unknown" (decErr .duplicateParameter)
      (decodeTransportParameters [0x1f, 0x00, 0x1f, 0x00])
  , checkEq "duplicate/unknown-beside-known" (decErr .duplicateParameter)
      (decodeTransportParameters [0x08, 0x02, 0x40, 0x64, 0x1f, 0x01, 0x99, 0x1f, 0x00])
  , -- Truncated parameter IDs, lengths and values.
    checkEq "truncated/id-prefix" (decErr .truncated) (decodeTransportParameters [0x40])
  , checkEq "truncated/id-only" (decErr .truncated) (decodeTransportParameters [0x00])
  , checkEq "truncated/length-prefix" (decErr .truncated)
      (decodeTransportParameters [0x00, 0x40])
  , checkEq "truncated/value" (decErr .truncated)
      (decodeTransportParameters [0x00, 0x02, 0xaa])
  , checkEq "truncated/unknown-value" (decErr .truncated)
      (decodeTransportParameters [0x1f, 0x05, 0xaa, 0xbb])
  , checkEq "truncated/preferred-address-value" (decErr .truncated)
      (decodeTransportParameters ([0x0d, 0x2d] ++ prefAddrValue.take 28))
  , -- Malformed preferred-address values with valid outer parameter lengths.
    checkEq "malformed/preferred-address-short" (decErr .invalidLength)
      (decodeTransportParameters ([0x0d, 0x04] ++ ipv4))
  , checkEq "malformed/preferred-address-trailing" (decErr .invalidLength)
      (decodeTransportParameters ([0x0d, 0x2e] ++ prefAddrValue ++ [0x00]))
  , -- A tokenless preferred_address and malformed or trailing token lengths are refused, paired
    -- with the valid token-bearing control in each assertion.
    checkEq "preferred-address/tokenless-rejected" (decErr .invalidLength)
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
  , checkEq "malformed/preferred-address-cid-zero" (decErr .invalidCidLength)
      (decodeTransportParameters
        ([0x0d, 0x19] ++ ipv4 ++ [0x01, 0xbb] ++ ipv6 ++ [0x11, 0x51, 0x00]))
  , checkEq "malformed/preferred-address-cid-21" (decErr .invalidCidLength)
      (decodeTransportParameters
        ([0x0d, 0x2e] ++ ipv4 ++ [0x01, 0xbb] ++ ipv6 ++ [0x11, 0x51, 0x15]
          ++ zeros 21))
  , checkEq "malformed/preferred-address-cid-short" (decErr .invalidLength)
      (decodeTransportParameters
        ([0x0d, 0x1d] ++ ipv4 ++ [0x01, 0xbb] ++ ipv6 ++ [0x11, 0x51, 0x05]
          ++ prefCid))
  , -- Non-canonical varints and malformed varint value lengths.
    checkEq "noncanonical/id" (decErr .nonCanonical)
      (decodeTransportParameters [0x40, 0x00, 0x00])
  , checkEq "noncanonical/length" (decErr .nonCanonical)
      (decodeTransportParameters [0x00, 0x40, 0x02, 0xaa, 0xbb])
  , checkEq "noncanonical/varint-value" (decErr .nonCanonical)
      (decodeTransportParameters [0x01, 0x02, 0x40, 0x01])
  , checkEq "malformed/varint-value-trailing" (decErr .invalidLength)
      (decodeTransportParameters [0x01, 0x02, 0x01, 0x00])
  , checkEq "truncated/varint-value-empty" (decErr .truncated)
      (decodeTransportParameters [0x01, 0x00])
  , -- Invalid fixed lengths.
    checkEq "invalid/stateless-reset-token-15" (decErr .invalidLength)
      (decodeTransportParameters ([0x02, 0x0f] ++ zeros 15))
  , checkEq "invalid/stateless-reset-token-17" (decErr .invalidLength)
      (decodeTransportParameters ([0x02, 0x11] ++ zeros 17))
  , checkEq "invalid/disable-active-migration-nonzero" (decErr .invalidLength)
      (decodeTransportParameters [0x0c, 0x01, 0x00])
  , -- Invalid connection-ID lengths.
    checkEq "invalid/original-destination-cid-21" (decErr .invalidCidLength)
      (decodeTransportParameters ([0x00, 0x15] ++ zeros 21))
  , checkEq "invalid/initial-source-cid-21" (decErr .invalidCidLength)
      (decodeTransportParameters ([0x0f, 0x15] ++ zeros 21))
  , -- Valid controls in the same run.
    checkEq "control/decode-empty" (decOk emptyTp) (decodeTransportParameters [])
  , checkEq "control/decode-streams-bidi" (decOk streamsBidiTp)
      (decodeTransportParameters streamsBidiWire)
  , checkEq "control/decode-unknown" (decOk emptyTp)
      (decodeTransportParameters [0x1f, 0x02, 0xaa, 0xbb])
  , checkEq "control/decode-preferred-address" (decOk preferredTp)
      (decodeTransportParameters preferredAddrWire)
  , checkEq "control/decode-reset-token" (decOk resetTokenTp)
      (decodeTransportParameters resetTokenWire)
  , checkEq "control/decode-max-cid" (decOk maxCidTp)
      (decodeTransportParameters maxCidWire)
  ]

/-- Structurally invalid parameter sets refused by `encodeTransportParameters` with typed
`CodecError` values: connection IDs longer than 20 bytes, a stateless reset token that is not
16 bytes, and malformed preferred-address shapes, paired with valid encode controls in the
same run. -/
def encodeRefusalCases : List CheckCase :=
  [ -- Connection IDs longer than 20 bytes.
    checkEq "encode/original-destination-cid-21" (encErr .invalidCidLength)
      (encodeTransportParameters
        { originalDestinationConnectionId := some (zeros 21) })
  , checkEq "encode/initial-source-cid-21" (encErr .invalidCidLength)
      (encodeTransportParameters { initialSourceConnectionId := some (zeros 21) })
  , checkEq "encode/retry-source-cid-21" (encErr .invalidCidLength)
      (encodeTransportParameters { retrySourceConnectionId := some (zeros 21) })
  , -- Stateless reset token not 16 bytes.
    checkEq "encode/stateless-reset-token-15" (encErr .invalidLength)
      (encodeTransportParameters { statelessResetToken := some (zeros 15) })
  , checkEq "encode/stateless-reset-token-17" (encErr .invalidLength)
      (encodeTransportParameters { statelessResetToken := some (zeros 17) })
  , -- Malformed preferred-address shapes.
    checkEq "encode/preferred-address-ipv4-3" (encErr .invalidLength)
      (encodeTransportParameters
        { preferredAddress := some { prefAddr with ipv4 := ipv4.take 3 } })
  , checkEq "encode/preferred-address-ipv6-15" (encErr .invalidLength)
      (encodeTransportParameters
        { preferredAddress := some { prefAddr with ipv6 := ipv6.take 15 } })
  , checkEq "encode/preferred-address-ipv4-port-65536" (encErr .invalidValue)
      (encodeTransportParameters
        { preferredAddress := some { prefAddr with ipv4Port := 65536 } })
  , checkEq "encode/preferred-address-ipv6-port-70000" (encErr .invalidValue)
      (encodeTransportParameters
        { preferredAddress := some { prefAddr with ipv6Port := 70000 } })
  , checkEq "encode/preferred-address-cid-empty" (encErr .invalidCidLength)
      (encodeTransportParameters
        { preferredAddress := some { prefAddr with connectionId := [] } })
  , checkEq "encode/preferred-address-cid-21" (encErr .invalidCidLength)
      (encodeTransportParameters
        { preferredAddress := some { prefAddr with connectionId := zeros 21 } })
  , checkEq "encode/preferred-address-token-15" (encErr .invalidLength)
      (encodeTransportParameters
        { preferredAddress := some { prefAddr with statelessResetToken := zeros 15 } })
  , checkEq "encode/preferred-address-token-17" (encErr .invalidLength)
      (encodeTransportParameters
        { preferredAddress := some { prefAddr with statelessResetToken := zeros 17 } })
  , checkEq "encode/preferred-address-port-before-token" (encErr .invalidValue)
      (encodeTransportParameters
        { preferredAddress := some
            { prefAddr with
                ipv4Port := 65536
                statelessResetToken := zeros 15 } })
  , checkEq "encode/preferred-address-cid-before-token" (encErr .invalidCidLength)
      (encodeTransportParameters
        { preferredAddress := some
            { prefAddr with
                connectionId := []
                statelessResetToken := zeros 15 } })
  , -- Valid encode controls in the same run.
    checkEq "control/encode-empty" (encOk []) (encodeTransportParameters emptyTp)
  , checkEq "control/encode-all" (encOk allWire) (encodeTransportParameters allTp)
  , checkEq "control/encode-preferred-address" (encOk preferredAddrWire)
      (encodeTransportParameters preferredTp)
  , checkEq "control/encode-max-cid" (encOk maxCidWire)
      (encodeTransportParameters maxCidTp)
  , checkEq "control/encode-reset-token" (encOk resetTokenWire)
      (encodeTransportParameters resetTokenTp)
  ]

def groups : List CheckGroup :=
  [ { name := "contract/transport-params/vectors", cases := vectorCases }
  , { name := "contract/transport-params/malformed", cases := malformedCases }
  , { name := "contract/transport-params/encode-refusals", cases := encodeRefusalCases }
  ]

end TransportParams
end Contracts
end QuicCheck
