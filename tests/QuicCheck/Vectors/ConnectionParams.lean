import Quic
import QuicCheck.Check

/-!
# Transport parameter validation check vectors

Check vectors for `Quic.Connection.Params`: structural validity delegated to the transport
parameter codec (including the `preferred_address` trailing 16-byte stateless reset token),
role-dependent connection-ID rules for RFC 9000 §7.3/§7.4/§18.2 (client-forbidden server-only
parameters, required and matched `initial_source_connection_id`, server
`original_destination_connection_id`, conditional `retry_source_connection_id`, and
`preferred_address` with a zero-length server handshake connection ID), forbidden-value bounds,
absent-value and zero-value acceptance, and accepted parameters returned unchanged. Every refusal
is paired with a valid control in the same group.
-/

namespace QuicCheck
namespace Vectors
namespace ConnectionParams

open Quic
open QuicCheck

private def v (n : Nat) (h : n < 2 ^ 62) : Varint := ⟨n, h⟩

private def zeros (n : Nat) : Bytes := List.replicate n (0 : UInt8)

private def cidA : Bytes := [0x11, 0x22]
private def cidB : Bytes := [0x33, 0x44, 0x55]
private def cidC : Bytes := [0x66]
private def odcid : Bytes := [0x0a, 0x0b, 0x0c]
private def retryCid : Bytes := [0x77, 0x88]
private def cid20 : Bytes := zeros 20
private def cid21 : Bytes := zeros 21

private def resetTok : Bytes :=
  [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
   0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10]

private def preferredAddr : PreferredAddress :=
  { ipv4 := [0xc0, 0x00, 0x02, 0x01]
    ipv4Port := 443
    ipv6 := zeros 16
    ipv6Port := 8443
    connectionId := [0xaa, 0xbb, 0xcc, 0xdd]
    statelessResetToken := resetTok }

private def token15Addr : PreferredAddress :=
  { preferredAddr with statelessResetToken := zeros 15 }

private def token17Addr : PreferredAddress :=
  { preferredAddr with statelessResetToken := zeros 17 }

private def serverCtx (clientIscid : Bytes := cidA) : TransportParameterContext :=
  TransportParameterContext.forServer clientIscid

private def clientCtx (serverIscid : Bytes := cidA) (origDcid : Bytes := odcid)
    (retry : Option Bytes := none) : TransportParameterContext :=
  TransportParameterContext.forClient serverIscid origDcid retry

private def retryCtx (serverIscid : Bytes := cidA) (origDcid : Bytes := odcid)
    (retry : Bytes := retryCid) : TransportParameterContext :=
  TransportParameterContext.forClient serverIscid origDcid (some retry)

private def ok (tp : TransportParameters) :
    Except TransportParameterError TransportParameters := .ok tp

private def err (e : TransportParameterError) :
    Except TransportParameterError TransportParameters := .error e

/-- A client's parameters with no server-only parameters and a matching initial source CID. -/
private def clientBase : TransportParameters :=
  { initialSourceConnectionId := some cidA }

/-- A server's parameters with matching original destination and initial source CIDs. -/
private def serverBase : TransportParameters :=
  { originalDestinationConnectionId := some odcid
    initialSourceConnectionId := some cidA }

/-- A valid server response carrying a Retry source connection ID. -/
private def retryBase : TransportParameters :=
  { serverBase with retrySourceConnectionId := some retryCid }

/-- A server response with a zero-length initial source connection ID. -/
private def zeroIscidBase : TransportParameters :=
  { originalDestinationConnectionId := some odcid
    initialSourceConnectionId := some [] }

private def maxVarint : Varint := v 4611686018427387903 (by decide)

/-- Structural refusals from the codec's `validationError`, checked before role rules, paired
with structurally valid controls. -/
def structuralCases : List CheckCase :=
  [ -- Overlong connection IDs in each CID parameter.
    checkEq "overlong/initial-scid" (err (.structurallyInvalid .invalidCidLength))
      (validateTransportParameters (serverCtx cidA)
        { clientBase with initialSourceConnectionId := some cid21 })
  , checkEq "overlong/orig-dcid" (err (.structurallyInvalid .invalidCidLength))
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with originalDestinationConnectionId := some cid21 })
  , checkEq "overlong/retry-scid" (err (.structurallyInvalid .invalidCidLength))
      (validateTransportParameters (retryCtx cidA odcid retryCid)
        { retryBase with retrySourceConnectionId := some cid21 })
  , -- Structural refusal precedes the server-only refusal for a client-sent ODCID.
    checkEq "overlong/orig-dcid-before-client-forbidden"
      (err (.structurallyInvalid .invalidCidLength))
      (validateTransportParameters (serverCtx cidA)
        { clientBase with originalDestinationConnectionId := some cid21 })
  , -- Stateless reset token length refuses with the codec's invalidLength.
    checkEq "token/15" (err (.structurallyInvalid .invalidLength))
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with statelessResetToken := some (zeros 15) })
  , checkEq "token/17" (err (.structurallyInvalid .invalidLength))
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with statelessResetToken := some (zeros 17) })
  , checkEq "token/15-before-client-forbidden" (err (.structurallyInvalid .invalidLength))
      (validateTransportParameters (serverCtx cidA)
        { clientBase with statelessResetToken := some (zeros 15) })
  , -- Malformed preferred address shapes delegate to the codec's refusal classes.
    checkEq "preferred-address/ipv4-short" (err (.structurallyInvalid .invalidLength))
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with
            preferredAddress := some { preferredAddr with ipv4 := zeros 3 } })
  , checkEq "preferred-address/ipv6-long" (err (.structurallyInvalid .invalidLength))
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with
            preferredAddress := some { preferredAddr with ipv6 := zeros 17 } })
  , checkEq "preferred-address/port4-range" (err (.structurallyInvalid .invalidValue))
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with
            preferredAddress := some { preferredAddr with ipv4Port := 65536 } })
  , checkEq "preferred-address/port6-range" (err (.structurallyInvalid .invalidValue))
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with
            preferredAddress := some { preferredAddr with ipv6Port := 65536 } })
  , checkEq "preferred-address/cid-empty" (err (.structurallyInvalid .invalidCidLength))
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with
            preferredAddress := some { preferredAddr with connectionId := [] } })
  , checkEq "preferred-address/cid-21" (err (.structurallyInvalid .invalidCidLength))
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with
            preferredAddress := some { preferredAddr with connectionId := cid21 } })
  , -- Preferred-address stateless reset token length is structurally invalid in both roles and
    -- precedes every later server-only, connection-ID and forbidden-value rule.
    checkEq "preferred-address/token-15-client-role"
      (err (.structurallyInvalid .invalidLength))
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with preferredAddress := some token15Addr })
  , checkEq "preferred-address/token-17-client-role"
      (err (.structurallyInvalid .invalidLength))
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with preferredAddress := some token17Addr })
  , checkEq "preferred-address/token-15-server-role"
      (err (.structurallyInvalid .invalidLength))
      (validateTransportParameters (serverCtx cidA)
        { clientBase with preferredAddress := some token15Addr })
  , checkEq "preferred-address/token-15-before-server-only"
      (err (.structurallyInvalid .invalidLength))
      (validateTransportParameters (serverCtx cidA)
        { clientBase with
            originalDestinationConnectionId := some odcid
            preferredAddress := some token15Addr })
  , checkEq "preferred-address/token-15-before-missing-iscid"
      (err (.structurallyInvalid .invalidLength))
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with
            initialSourceConnectionId := none
            preferredAddress := some token15Addr })
  , checkEq "preferred-address/token-15-before-odcid-and-retry"
      (err (.structurallyInvalid .invalidLength))
      (validateTransportParameters (clientCtx cidA odcid)
        { initialSourceConnectionId := some cidA
          originalDestinationConnectionId := none
          retrySourceConnectionId := some retryCid
          preferredAddress := some token15Addr })
  , checkEq "preferred-address/token-15-before-zero-length-server-cid"
      (err (.structurallyInvalid .invalidLength))
      (validateTransportParameters (clientCtx [] odcid)
        { zeroIscidBase with preferredAddress := some token15Addr })
  , checkEq "preferred-address/token-15-before-forbidden-value"
      (err (.structurallyInvalid .invalidLength))
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with
            maxUdpPayloadSize := some (v 1199 (by decide))
            preferredAddress := some token15Addr })
  , -- Structurally valid controls in the same run.
    checkEq "control/structurally-valid-client" (ok clientBase)
      (validateTransportParameters (serverCtx cidA) clientBase)
  , checkEq "control/structurally-valid-server" (ok serverBase)
      (validateTransportParameters (clientCtx cidA odcid) serverBase)
  , checkEq "control/preferred-address-valid" (ok
      { serverBase with preferredAddress := some preferredAddr })
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with preferredAddress := some preferredAddr })
  , checkEq "control/cid-20-accepted" (ok
      { clientBase with initialSourceConnectionId := some cid20 })
      (validateTransportParameters (serverCtx cid20)
        { clientBase with initialSourceConnectionId := some cid20 })
  ]

/-- A server validating client parameters refuses each client-forbidden server-only parameter with
its exact constructor in parameter-ID order; server controls accept valid parameters in both
roles. -/
def clientForbiddenCases : List CheckCase :=
  [ -- Each server-only parameter alone is refused on the server side.
    checkEq "client-sent/odcid" (err .clientSentOriginalDestinationConnectionId)
      (validateTransportParameters (serverCtx cidA)
        { clientBase with originalDestinationConnectionId := some odcid })
  , checkEq "client-sent/stateless-reset-token" (err .clientSentStatelessResetToken)
      (validateTransportParameters (serverCtx cidA)
        { clientBase with statelessResetToken := some resetTok })
  , checkEq "client-sent/preferred-address" (err .clientSentPreferredAddress)
      (validateTransportParameters (serverCtx cidA)
        { clientBase with preferredAddress := some preferredAddr })
  , checkEq "preferred-address/token-16-server-role-client-forbidden"
      (err .clientSentPreferredAddress)
      (validateTransportParameters (serverCtx cidA)
        { clientBase with preferredAddress := some preferredAddr })
  , checkEq "client-sent/retry-scid" (err .clientSentRetrySourceConnectionId)
      (validateTransportParameters (serverCtx cidA)
        { clientBase with retrySourceConnectionId := some retryCid })
  , -- Multiple server-only parameters report the first in parameter-ID order.
    checkEq "order/odcid-first" (err .clientSentOriginalDestinationConnectionId)
      (validateTransportParameters (serverCtx cidA)
        { clientBase with
            originalDestinationConnectionId := some odcid
            statelessResetToken := some resetTok
            preferredAddress := some preferredAddr
            retrySourceConnectionId := some retryCid })
  , checkEq "order/token-second" (err .clientSentStatelessResetToken)
      (validateTransportParameters (serverCtx cidA)
        { clientBase with
            statelessResetToken := some resetTok
            preferredAddress := some preferredAddr
            retrySourceConnectionId := some retryCid })
  , checkEq "order/preferred-address-third" (err .clientSentPreferredAddress)
      (validateTransportParameters (serverCtx cidA)
        { clientBase with
            preferredAddress := some preferredAddr
            retrySourceConnectionId := some retryCid })
  , -- Valid controls: a server accepts client parameters without server-only fields, and a
    -- client accepts each server-sent server-only parameter subject to its correlation rules.
    checkEq "control/server-accepts-client" (ok
      { clientBase with statelessResetToken := none })
      (validateTransportParameters (serverCtx cidA)
        { clientBase with statelessResetToken := none })
  , checkEq "control/client-accepts-odcid" (ok serverBase)
      (validateTransportParameters (clientCtx cidA odcid) serverBase)
  , checkEq "control/client-accepts-reset-token" (ok
      { serverBase with statelessResetToken := some resetTok })
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with statelessResetToken := some resetTok })
  , checkEq "control/client-accepts-preferred-address" (ok
      { serverBase with preferredAddress := some preferredAddr })
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with preferredAddress := some preferredAddr })
  , checkEq "control/client-accepts-retry-scid" (ok retryBase)
      (validateTransportParameters (retryCtx cidA odcid retryCid) retryBase)
  ]

/-- Both roles require a present `initial_source_connection_id` matching the peer's Initial
Source Connection ID, including zero-length CIDs. -/
def initialScidCases : List CheckCase :=
  [ -- Server validating client parameters.
    checkEq "server/absent" (err .missingInitialSourceConnectionId)
      (validateTransportParameters (serverCtx cidA) {})
  , checkEq "server/mismatch" (err .initialSourceConnectionIdMismatch)
      (validateTransportParameters (serverCtx cidA)
        { initialSourceConnectionId := some cidB })
  , checkEq "server/zero-length-mismatch" (err .initialSourceConnectionIdMismatch)
      (validateTransportParameters (serverCtx cidA)
        { initialSourceConnectionId := some [] })
  , checkEq "server/nonempty-mismatch-empty-expected"
      (err .initialSourceConnectionIdMismatch)
      (validateTransportParameters (serverCtx [])
        { initialSourceConnectionId := some cidC })
  , checkEq "control/server/match" (ok clientBase)
      (validateTransportParameters (serverCtx cidA) clientBase)
  , checkEq "control/server/zero-length-match" (ok
      { initialSourceConnectionId := some [] })
      (validateTransportParameters (serverCtx [])
        { initialSourceConnectionId := some [] })
  , -- Client validating server parameters.
    checkEq "client/absent" (err .missingInitialSourceConnectionId)
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with initialSourceConnectionId := none })
  , checkEq "client/mismatch" (err .initialSourceConnectionIdMismatch)
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with initialSourceConnectionId := some cidB })
  , checkEq "client/zero-length-mismatch" (err .initialSourceConnectionIdMismatch)
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with initialSourceConnectionId := some [] })
  , checkEq "client/nonempty-mismatch-empty-expected"
      (err .initialSourceConnectionIdMismatch)
      (validateTransportParameters (clientCtx [] odcid)
        { serverBase with initialSourceConnectionId := some cidC })
  , checkEq "control/client/match" (ok serverBase)
      (validateTransportParameters (clientCtx cidA odcid) serverBase)
  , checkEq "control/client/zero-length-match" (ok zeroIscidBase)
      (validateTransportParameters (clientCtx [] odcid) zeroIscidBase)
  , -- ISCID absence is reported before a missing original destination connection ID.
    checkEq "order/iscid-before-odcid" (err .missingInitialSourceConnectionId)
      (validateTransportParameters (clientCtx cidA odcid)
        { originalDestinationConnectionId := none
          initialSourceConnectionId := none })
  ]

/-- A client validates the server's `original_destination_connection_id` against the Destination
Connection ID of its first Initial packet, including the pre-Retry value when a Retry occurred. -/
def origDcidCases : List CheckCase :=
  [ checkEq "absent" (err .missingOriginalDestinationConnectionId)
      (validateTransportParameters (clientCtx cidA odcid)
        { initialSourceConnectionId := some cidA })
  , checkEq "mismatch" (err .originalDestinationConnectionIdMismatch)
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with originalDestinationConnectionId := some cidB })
  , checkEq "zero-length/mismatch" (err .originalDestinationConnectionIdMismatch)
      (validateTransportParameters (clientCtx cidA [] )
        { serverBase with originalDestinationConnectionId := some cidC })
  , checkEq "retry-control/accepted" (ok retryBase)
      (validateTransportParameters (retryCtx cidA odcid retryCid) retryBase)
  , checkEq "retry/mismatch-uses-pre-retry-dcid"
      (err .originalDestinationConnectionIdMismatch)
      (validateTransportParameters (retryCtx cidA odcid retryCid)
        { retryBase with originalDestinationConnectionId := some retryCid })
  , checkEq "retry/absent-odcid" (err .missingOriginalDestinationConnectionId)
      (validateTransportParameters (retryCtx cidA odcid retryCid)
        { originalDestinationConnectionId := none
          initialSourceConnectionId := some cidA
          retrySourceConnectionId := some retryCid })
  , -- Valid controls, including a zero-length initial destination connection ID.
    checkEq "control/match" (ok serverBase)
      (validateTransportParameters (clientCtx cidA odcid) serverBase)
  , checkEq "control/zero-length-match" (ok
      { originalDestinationConnectionId := some []
        initialSourceConnectionId := some cidA })
      (validateTransportParameters (clientCtx cidA [])
        { originalDestinationConnectionId := some []
          initialSourceConnectionId := some cidA })
  ]

/-- A client accepts `retry_source_connection_id` only after a Retry packet and only when it
equals the Retry's Source Connection ID; presence without Retry and absence after Retry are
distinct refusals. -/
def retryCases : List CheckCase :=
  [ checkEq "unexpected/no-retry" (err .unexpectedRetrySourceConnectionId)
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with retrySourceConnectionId := some retryCid })
  , checkEq "unexpected/no-retry-empty-cid" (err .unexpectedRetrySourceConnectionId)
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with retrySourceConnectionId := some [] })
  , checkEq "missing/after-retry" (err .missingRetrySourceConnectionId)
      (validateTransportParameters (retryCtx cidA odcid retryCid) serverBase)
  , checkEq "mismatch/after-retry" (err .retrySourceConnectionIdMismatch)
      (validateTransportParameters (retryCtx cidA odcid retryCid)
        { serverBase with retrySourceConnectionId := some cidB })
  , checkEq "mismatch/zero-length-expected" (err .retrySourceConnectionIdMismatch)
      (validateTransportParameters (retryCtx cidA odcid [])
        { serverBase with retrySourceConnectionId := some cidC })
  , -- Valid controls: absent when no Retry occurred, present and equal after Retry, including a
    -- zero-length Retry source CID.
    checkEq "control/no-retry-absent" (ok serverBase)
      (validateTransportParameters (clientCtx cidA odcid) serverBase)
  , checkEq "control/retry-match" (ok retryBase)
      (validateTransportParameters (retryCtx cidA odcid retryCid) retryBase)
  , checkEq "control/retry-zero-length-match" (ok
      { serverBase with retrySourceConnectionId := some [] })
      (validateTransportParameters (retryCtx cidA odcid [])
        { serverBase with retrySourceConnectionId := some [] })
  ]

/-- A server that chose a zero-length handshake connection ID must not provide a preferred
address; a non-empty server connection ID with a preferred address is accepted. -/
def preferredAddressCases : List CheckCase :=
  [ checkEq "zero-length-server-cid" (err .preferredAddressWithZeroLengthConnectionId)
      (validateTransportParameters (clientCtx [] odcid)
        { zeroIscidBase with preferredAddress := some preferredAddr })
  , checkEq "zero-length-server-cid/absent-control" (ok zeroIscidBase)
      (validateTransportParameters (clientCtx [] odcid) zeroIscidBase)
  , checkEq "nonempty-server-cid-control" (ok
      { serverBase with preferredAddress := some preferredAddr })
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with preferredAddress := some preferredAddr })
  , checkEq "preferred-address/token-16-accepted-client" (ok
      { serverBase with preferredAddress := some preferredAddr })
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with preferredAddress := some preferredAddr })
  , -- The original destination connection ID is checked before the preferred-address rule.
    checkEq "order/odcid-before-preferred-address"
      (err .missingOriginalDestinationConnectionId)
      (validateTransportParameters (clientCtx [] odcid)
        { initialSourceConnectionId := some []
          preferredAddress := some preferredAddr })
  , -- Mismatched initial source connection ID is reported before the preferred-address rule.
    checkEq "order/iscid-before-preferred-address" (err .initialSourceConnectionIdMismatch)
      (validateTransportParameters (clientCtx [] odcid)
        { zeroIscidBase with
            initialSourceConnectionId := some cidC
            preferredAddress := some preferredAddr })
  ]

/-- RFC 9000 §18.2 forbidden-value bounds with exact boundary refusals, paired with accepted
values at and beyond each boundary and parameter-ID refusal order. -/
def forbiddenValueCases : List CheckCase :=
  [ -- max_udp_payload_size: present values below 1200 are invalid; no upper bound.
    checkEq "max-udp/1199" (err .invalidMaxUdpPayloadSize)
      (validateTransportParameters (serverCtx cidA)
        { clientBase with maxUdpPayloadSize := some (v 1199 (by decide)) })
  , checkEq "max-udp/0" (err .invalidMaxUdpPayloadSize)
      (validateTransportParameters (serverCtx cidA)
        { clientBase with maxUdpPayloadSize := some (v 0 (by decide)) })
  , checkEq "max-udp/client-role-1199" (err .invalidMaxUdpPayloadSize)
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with maxUdpPayloadSize := some (v 1199 (by decide)) })
  , checkEq "control/max-udp-1200" (ok
      { clientBase with maxUdpPayloadSize := some (v 1200 (by decide)) })
      (validateTransportParameters (serverCtx cidA)
        { clientBase with maxUdpPayloadSize := some (v 1200 (by decide)) })
  , checkEq "control/max-udp-65527" (ok
      { clientBase with maxUdpPayloadSize := some (v 65527 (by decide)) })
      (validateTransportParameters (serverCtx cidA)
        { clientBase with maxUdpPayloadSize := some (v 65527 (by decide)) })
  , checkEq "control/max-udp-varint-max" (ok
      { clientBase with maxUdpPayloadSize := some maxVarint })
      (validateTransportParameters (serverCtx cidA)
        { clientBase with maxUdpPayloadSize := some maxVarint })
  , checkEq "control/max-udp-client-role-1200" (ok
      { serverBase with maxUdpPayloadSize := some (v 1200 (by decide)) })
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with maxUdpPayloadSize := some (v 1200 (by decide)) })
  , -- ack_delay_exponent: present values above 20 are invalid.
    checkEq "ack-delay-exponent/21" (err .invalidAckDelayExponent)
      (validateTransportParameters (serverCtx cidA)
        { clientBase with ackDelayExponent := some (v 21 (by decide)) })
  , checkEq "ack-delay-exponent/client-role-21" (err .invalidAckDelayExponent)
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with ackDelayExponent := some (v 21 (by decide)) })
  , checkEq "control/ack-delay-exponent-0" (ok
      { clientBase with ackDelayExponent := some (v 0 (by decide)) })
      (validateTransportParameters (serverCtx cidA)
        { clientBase with ackDelayExponent := some (v 0 (by decide)) })
  , checkEq "control/ack-delay-exponent-20" (ok
      { clientBase with ackDelayExponent := some (v 20 (by decide)) })
      (validateTransportParameters (serverCtx cidA)
        { clientBase with ackDelayExponent := some (v 20 (by decide)) })
  , -- max_ack_delay: present values at or above 2^14 milliseconds are invalid.
    checkEq "max-ack-delay/16384" (err .invalidMaxAckDelay)
      (validateTransportParameters (serverCtx cidA)
        { clientBase with maxAckDelay := some (v 16384 (by decide)) })
  , checkEq "max-ack-delay/client-role-16384" (err .invalidMaxAckDelay)
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with maxAckDelay := some (v 16384 (by decide)) })
  , checkEq "control/max-ack-delay-0" (ok
      { clientBase with maxAckDelay := some (v 0 (by decide)) })
      (validateTransportParameters (serverCtx cidA)
        { clientBase with maxAckDelay := some (v 0 (by decide)) })
  , checkEq "control/max-ack-delay-16383" (ok
      { clientBase with maxAckDelay := some (v 16383 (by decide)) })
      (validateTransportParameters (serverCtx cidA)
        { clientBase with maxAckDelay := some (v 16383 (by decide)) })
  , -- active_connection_id_limit: present values below 2 are invalid.
    checkEq "active-cid-limit/1" (err .invalidActiveConnectionIdLimit)
      (validateTransportParameters (serverCtx cidA)
        { clientBase with activeConnectionIdLimit := some (v 1 (by decide)) })
  , checkEq "active-cid-limit/0" (err .invalidActiveConnectionIdLimit)
      (validateTransportParameters (serverCtx cidA)
        { clientBase with activeConnectionIdLimit := some (v 0 (by decide)) })
  , checkEq "active-cid-limit/client-role-1" (err .invalidActiveConnectionIdLimit)
      (validateTransportParameters (clientCtx cidA odcid)
        { serverBase with activeConnectionIdLimit := some (v 1 (by decide)) })
  , checkEq "control/active-cid-limit-2" (ok
      { clientBase with activeConnectionIdLimit := some (v 2 (by decide)) })
      (validateTransportParameters (serverCtx cidA)
        { clientBase with activeConnectionIdLimit := some (v 2 (by decide)) })
  , checkEq "control/active-cid-limit-large" (ok
      { clientBase with activeConnectionIdLimit := some maxVarint })
      (validateTransportParameters (serverCtx cidA)
        { clientBase with activeConnectionIdLimit := some maxVarint })
  , -- Forbidden values report the first violation in parameter-ID order.
    checkEq "order/max-udp-first" (err .invalidMaxUdpPayloadSize)
      (validateTransportParameters (serverCtx cidA)
        { clientBase with
            maxUdpPayloadSize := some (v 1199 (by decide))
            ackDelayExponent := some (v 21 (by decide))
            maxAckDelay := some (v 16384 (by decide))
            activeConnectionIdLimit := some (v 1 (by decide)) })
  , checkEq "order/ack-delay-exponent-second" (err .invalidAckDelayExponent)
      (validateTransportParameters (serverCtx cidA)
        { clientBase with
            ackDelayExponent := some (v 21 (by decide))
            maxAckDelay := some (v 16384 (by decide))
            activeConnectionIdLimit := some (v 1 (by decide)) })
  , checkEq "order/max-ack-delay-third" (err .invalidMaxAckDelay)
      (validateTransportParameters (serverCtx cidA)
        { clientBase with
            maxAckDelay := some (v 16384 (by decide))
            activeConnectionIdLimit := some (v 1 (by decide)) })
  ]

/-- Absent optional parameters take RFC defaults and are accepted, zero values for other integer
parameters are valid present values, and accepted parameters are returned unchanged. -/
def acceptedCases : List CheckCase :=
  [ checkEq "absent/server" (ok clientBase)
      (validateTransportParameters (serverCtx cidA) clientBase)
  , checkEq "absent/client" (ok serverBase)
      (validateTransportParameters (clientCtx cidA odcid) serverBase)
  , checkEq "zero/other-integer-parameters" (ok
      { initialSourceConnectionId := some cidA
        maxIdleTimeout := some (v 0 (by decide))
        initialMaxData := some (v 0 (by decide))
        initialMaxStreamDataBidiLocal := some (v 0 (by decide))
        initialMaxStreamDataBidiRemote := some (v 0 (by decide))
        initialMaxStreamDataUni := some (v 0 (by decide))
        initialMaxStreamsBidi := some (v 0 (by decide))
        initialMaxStreamsUni := some (v 0 (by decide)) })
      (validateTransportParameters (serverCtx cidA)
        { initialSourceConnectionId := some cidA
          maxIdleTimeout := some (v 0 (by decide))
          initialMaxData := some (v 0 (by decide))
          initialMaxStreamDataBidiLocal := some (v 0 (by decide))
          initialMaxStreamDataBidiRemote := some (v 0 (by decide))
          initialMaxStreamDataUni := some (v 0 (by decide))
          initialMaxStreamsBidi := some (v 0 (by decide))
          initialMaxStreamsUni := some (v 0 (by decide)) })
  , checkEq "unchanged/client-full-server-parameters" (ok
      { originalDestinationConnectionId := some odcid
        maxIdleTimeout := some (v 0 (by decide))
        statelessResetToken := some resetTok
        maxUdpPayloadSize := some (v 1200 (by decide))
        initialMaxData := some (v 0 (by decide))
        initialMaxStreamDataBidiLocal := some (v 0 (by decide))
        initialMaxStreamDataBidiRemote := some (v 0 (by decide))
        initialMaxStreamDataUni := some (v 0 (by decide))
        initialMaxStreamsBidi := some (v 0 (by decide))
        initialMaxStreamsUni := some (v 0 (by decide))
        ackDelayExponent := some (v 0 (by decide))
        maxAckDelay := some (v 0 (by decide))
        disableActiveMigration := true
        preferredAddress := some preferredAddr
        activeConnectionIdLimit := some (v 2 (by decide))
        initialSourceConnectionId := some cidA
        retrySourceConnectionId := some retryCid })
      (validateTransportParameters (retryCtx cidA odcid retryCid)
        { originalDestinationConnectionId := some odcid
          maxIdleTimeout := some (v 0 (by decide))
          statelessResetToken := some resetTok
          maxUdpPayloadSize := some (v 1200 (by decide))
          initialMaxData := some (v 0 (by decide))
          initialMaxStreamDataBidiLocal := some (v 0 (by decide))
          initialMaxStreamDataBidiRemote := some (v 0 (by decide))
          initialMaxStreamDataUni := some (v 0 (by decide))
          initialMaxStreamsBidi := some (v 0 (by decide))
          initialMaxStreamsUni := some (v 0 (by decide))
          ackDelayExponent := some (v 0 (by decide))
          maxAckDelay := some (v 0 (by decide))
          disableActiveMigration := true
          preferredAddress := some preferredAddr
          activeConnectionIdLimit := some (v 2 (by decide))
          initialSourceConnectionId := some cidA
          retrySourceConnectionId := some retryCid })
  , checkEq "unchanged/server-zero-length-cids" (ok
      { originalDestinationConnectionId := some []
        initialSourceConnectionId := some [] })
      (validateTransportParameters (clientCtx [] [])
        { originalDestinationConnectionId := some []
          initialSourceConnectionId := some [] })
  ]

def groups : List CheckGroup :=
  [ { name := "connection-params/structural", cases := structuralCases }
  , { name := "connection-params/client-forbidden", cases := clientForbiddenCases }
  , { name := "connection-params/initial-scid", cases := initialScidCases }
  , { name := "connection-params/orig-dcid", cases := origDcidCases }
  , { name := "connection-params/retry", cases := retryCases }
  , { name := "connection-params/preferred-address", cases := preferredAddressCases }
  , { name := "connection-params/forbidden-values", cases := forbiddenValueCases }
  , { name := "connection-params/accepted", cases := acceptedCases }
  ]

end ConnectionParams
end Vectors
end QuicCheck
