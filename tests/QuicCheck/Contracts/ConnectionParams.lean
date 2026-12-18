import Quic
import QuicCheck.Check

/-!
# Behavior contracts for `Quic.Connection.Params`

Public-API contracts for transport-parameter validation: structural validity delegated to the
transport-parameter codec (including the `preferred_address` trailing 16-byte stateless reset
token) and checked before role and value rules, client-forbidden server-only parameters in
parameter-ID order, required and matched `initial_source_connection_id` for both roles, server
`original_destination_connection_id` matching the client's first-Initial destination CID,
conditional `retry_source_connection_id`, `preferred_address` with a zero-length server handshake
CID, forbidden-value bounds in both roles, and accepted parameters returned unchanged. Every
refusal is paired with a valid control in the same group.
-/

namespace QuicCheck
namespace Contracts
namespace ConnectionParams

open Quic
open QuicCheck

private def v (n : Nat) (hn : n < 2 ^ 62) : Varint :=
  ⟨n, hn⟩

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

private def preferredAddr20 : PreferredAddress :=
  { preferredAddr with connectionId := cid20 }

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

private def clientBase : TransportParameters :=
  { initialSourceConnectionId := some cidA }

private def serverBase : TransportParameters :=
  { originalDestinationConnectionId := some odcid
    initialSourceConnectionId := some cidA }

private def retryBase : TransportParameters :=
  { serverBase with retrySourceConnectionId := some retryCid }

private def zeroIscidBase : TransportParameters :=
  { originalDestinationConnectionId := some odcid
    initialSourceConnectionId := some [] }

private def maxVarint : Varint := v 4611686018427387903 (by decide)

private def zeroIntegersClient : TransportParameters :=
  { initialSourceConnectionId := some cidA
    maxIdleTimeout := some (v 0 (by decide))
    initialMaxData := some (v 0 (by decide))
    initialMaxStreamDataBidiLocal := some (v 0 (by decide))
    initialMaxStreamDataBidiRemote := some (v 0 (by decide))
    initialMaxStreamDataUni := some (v 0 (by decide))
    initialMaxStreamsBidi := some (v 0 (by decide))
    initialMaxStreamsUni := some (v 0 (by decide)) }

private def zeroIntegersServer : TransportParameters :=
  { originalDestinationConnectionId := some odcid
    initialSourceConnectionId := some cidA
    maxIdleTimeout := some (v 0 (by decide))
    initialMaxData := some (v 0 (by decide))
    initialMaxStreamDataBidiLocal := some (v 0 (by decide))
    initialMaxStreamDataBidiRemote := some (v 0 (by decide))
    initialMaxStreamDataUni := some (v 0 (by decide))
    initialMaxStreamsBidi := some (v 0 (by decide))
    initialMaxStreamsUni := some (v 0 (by decide)) }

private def fullServerTp : TransportParameters :=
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
    ackDelayExponent := some (v 20 (by decide))
    maxAckDelay := some (v 16383 (by decide))
    disableActiveMigration := true
    preferredAddress := some preferredAddr20
    activeConnectionIdLimit := some (v 2 (by decide))
    initialSourceConnectionId := some cid20
    retrySourceConnectionId := some retryCid }

private def fullClientTp : TransportParameters :=
  { maxIdleTimeout := some (v 0 (by decide))
    maxUdpPayloadSize := some (v 1200 (by decide))
    initialMaxData := some (v 0 (by decide))
    initialMaxStreamDataBidiLocal := some (v 0 (by decide))
    initialMaxStreamDataBidiRemote := some (v 0 (by decide))
    initialMaxStreamDataUni := some (v 0 (by decide))
    initialMaxStreamsBidi := some (v 0 (by decide))
    initialMaxStreamsUni := some (v 0 (by decide))
    ackDelayExponent := some (v 20 (by decide))
    maxAckDelay := some (v 16383 (by decide))
    disableActiveMigration := true
    activeConnectionIdLimit := some (v 2 (by decide))
    initialSourceConnectionId := some cid20 }

/-- Accepted parameters are returned unchanged, bound to the exact input `tp`. -/
private def accepts (label : String) (ctx : TransportParameterContext)
    (tp : TransportParameters) : List CheckCase :=
  [ checkEq label (ok tp) (validateTransportParameters ctx tp) ]

/-- A refusal asserts the exact typed error on the exact input `tp`. -/
private def refuses (label : String) (ctx : TransportParameterContext)
    (tp : TransportParameters) (expected : TransportParameterError) : List CheckCase :=
  [ checkEq label (err expected) (validateTransportParameters ctx tp) ]

/-- Structural refusal asserts the codec's `validationError tp` class and binds the
`.structurallyInvalid` payload to that same input `tp`. -/
private def structurallyRefuses (label : String) (ctx : TransportParameterContext)
    (tp : TransportParameters) (expected : CodecError) : List CheckCase :=
  [ checkEq s!"{label}/structurally-invalid" false (structurallyValid tp)
  , checkEq s!"{label}/codec-class" expected (validationError tp)
  , checkEq s!"{label}/refusal" (err (.structurallyInvalid (validationError tp)))
      (validateTransportParameters ctx tp)
  ]

/-- Boundary refusal binds the present varint value of the named parameter to the given
boundary number and asserts the exact refusal on that same input. -/
private def boundaryRefuses (label : String) (ctx : TransportParameterContext)
    (tp : TransportParameters) (field : TransportParameters → Option Varint)
    (expectedValue : Nat) (expected : TransportParameterError) : List CheckCase :=
  [ checkEq s!"{label}/input-bound" (some expectedValue)
      ((field tp).map (fun x => x.value))
  , checkEq s!"{label}/refused" (err expected) (validateTransportParameters ctx tp)
  ]

/-- Boundary acceptance binds the present varint value of the named parameter to the given
boundary number and asserts the input `tp` is returned unchanged. -/
private def boundaryAccepts (label : String) (ctx : TransportParameterContext)
    (tp : TransportParameters) (field : TransportParameters → Option Varint)
    (expectedValue : Nat) : List CheckCase :=
  [ checkEq s!"{label}/input-bound" (some expectedValue)
      ((field tp).map (fun x => x.value))
  , checkEq s!"{label}/accepted" (ok tp) (validateTransportParameters ctx tp)
  ]

/-- Structural validity is delegated to the transport-parameter codec and checked before
role, connection-ID and forbidden-value rules, paired with structurally valid controls. -/
def structuralCases : List CheckCase :=
  structurallyRefuses "overlong/initial-scid" (serverCtx cidA)
      { clientBase with initialSourceConnectionId := some cid21 } .invalidCidLength
    ++ structurallyRefuses "overlong/orig-dcid" (clientCtx cidA odcid)
      { serverBase with originalDestinationConnectionId := some cid21 } .invalidCidLength
    ++ structurallyRefuses "overlong/retry-scid" (retryCtx cidA odcid retryCid)
      { retryBase with retrySourceConnectionId := some cid21 } .invalidCidLength
    ++ structurallyRefuses "token/15" (clientCtx cidA odcid)
      { serverBase with statelessResetToken := some (zeros 15) } .invalidLength
    ++ structurallyRefuses "token/17" (clientCtx cidA odcid)
      { serverBase with statelessResetToken := some (zeros 17) } .invalidLength
    ++ structurallyRefuses "preferred-address/ipv4-3" (clientCtx cidA odcid)
      { serverBase with preferredAddress := some { preferredAddr with ipv4 := zeros 3 } }
      .invalidLength
    ++ structurallyRefuses "preferred-address/ipv6-17" (clientCtx cidA odcid)
      { serverBase with preferredAddress := some { preferredAddr with ipv6 := zeros 17 } }
      .invalidLength
    ++ structurallyRefuses "preferred-address/port4-65536" (clientCtx cidA odcid)
      { serverBase with preferredAddress := some { preferredAddr with ipv4Port := 65536 } }
      .invalidValue
    ++ structurallyRefuses "preferred-address/port6-65536" (clientCtx cidA odcid)
      { serverBase with preferredAddress := some { preferredAddr with ipv6Port := 65536 } }
      .invalidValue
    ++ structurallyRefuses "preferred-address/cid-0" (clientCtx cidA odcid)
      { serverBase with preferredAddress := some { preferredAddr with connectionId := [] } }
      .invalidCidLength
    ++ structurallyRefuses "preferred-address/cid-21" (clientCtx cidA odcid)
      { serverBase with preferredAddress := some { preferredAddr with connectionId := cid21 } }
      .invalidCidLength
    ++ structurallyRefuses "preferred-address/token-15-client-role" (clientCtx cidA odcid)
      { serverBase with preferredAddress := some token15Addr } .invalidLength
    ++ structurallyRefuses "preferred-address/token-17-client-role" (clientCtx cidA odcid)
      { serverBase with preferredAddress := some token17Addr } .invalidLength
    ++ structurallyRefuses "preferred-address/token-15-server-role" (serverCtx cidA)
      { clientBase with preferredAddress := some token15Addr } .invalidLength
    ++ structurallyRefuses "preferred-address/token-15-before-server-only" (serverCtx cidA)
      { clientBase with
          originalDestinationConnectionId := some odcid
          preferredAddress := some token15Addr } .invalidLength
    ++ structurallyRefuses "preferred-address/token-15-before-missing-iscid"
      (clientCtx cidA odcid)
      { serverBase with
          initialSourceConnectionId := none
          preferredAddress := some token15Addr } .invalidLength
    ++ structurallyRefuses "preferred-address/token-15-before-odcid-and-retry"
      (clientCtx cidA odcid)
      { initialSourceConnectionId := some cidA
        originalDestinationConnectionId := none
        retrySourceConnectionId := some retryCid
        preferredAddress := some token15Addr } .invalidLength
    ++ structurallyRefuses "preferred-address/token-15-before-zero-length-server-cid"
      (clientCtx [] odcid)
      { zeroIscidBase with preferredAddress := some token15Addr } .invalidLength
    ++ structurallyRefuses "preferred-address/token-15-before-forbidden-value"
      (clientCtx cidA odcid)
      { serverBase with
          maxUdpPayloadSize := some (v 1199 (by decide))
          preferredAddress := some token15Addr } .invalidLength
    ++ structurallyRefuses "precedence/structural-before-server-only" (serverCtx cidA)
      { clientBase with
          originalDestinationConnectionId := some odcid
          statelessResetToken := some (zeros 15) } .invalidLength
    ++ structurallyRefuses "precedence/structural-before-missing-iscid" (serverCtx cidA)
      { initialSourceConnectionId := none
        retrySourceConnectionId := some cid21 } .invalidCidLength
    ++ structurallyRefuses "precedence/structural-before-forbidden" (clientCtx cidA odcid)
      { serverBase with
          initialSourceConnectionId := some cid21
          maxUdpPayloadSize := some (v 1199 (by decide)) } .invalidCidLength
    ++ structurallyRefuses "precedence/structural-over-role-and-forbidden" (serverCtx cidA)
      { originalDestinationConnectionId := some odcid
        initialSourceConnectionId := none
        statelessResetToken := some (zeros 15)
        maxUdpPayloadSize := some (v 1199 (by decide)) } .invalidLength
    ++ structurallyRefuses "precedence/structural-over-client-rules" (clientCtx cidA odcid)
      { originalDestinationConnectionId := none
        initialSourceConnectionId := some cidB
        statelessResetToken := some (zeros 17)
        preferredAddress := some { preferredAddr with ipv4 := zeros 3 }
        ackDelayExponent := some (v 21 (by decide)) } .invalidLength
    ++ accepts "control/client-parameters" (serverCtx cidA) clientBase
    ++ accepts "control/server-parameters" (clientCtx cidA odcid) serverBase
    ++ accepts "control/cid-20" (serverCtx cid20)
      { clientBase with initialSourceConnectionId := some cid20 }
    ++ accepts "control/reset-token-16" (clientCtx cidA odcid)
      { serverBase with statelessResetToken := some resetTok }
    ++ accepts "control/preferred-address-valid" (clientCtx cidA odcid)
      { serverBase with preferredAddress := some preferredAddr }
    ++ accepts "preferred-address/token-16-accepted-client" (clientCtx cidA odcid)
      { serverBase with preferredAddress := some preferredAddr }

/-- A server validating client parameters refuses every client-sent server-only parameter in
parameter-ID order, before connection-ID and forbidden-value rules, with client-side controls
accepting each server-sent parameter subject to its correlation rules. -/
def clientForbiddenCases : List CheckCase :=
  refuses "client-sent/odcid" (serverCtx cidA)
      { clientBase with originalDestinationConnectionId := some odcid }
      .clientSentOriginalDestinationConnectionId
    ++ refuses "client-sent/stateless-reset-token" (serverCtx cidA)
      { clientBase with statelessResetToken := some resetTok }
      .clientSentStatelessResetToken
    ++ refuses "client-sent/preferred-address" (serverCtx cidA)
      { clientBase with preferredAddress := some preferredAddr }
      .clientSentPreferredAddress
    ++ refuses "preferred-address/token-16-server-role-client-forbidden" (serverCtx cidA)
      { clientBase with preferredAddress := some preferredAddr }
      .clientSentPreferredAddress
    ++ refuses "client-sent/retry-scid" (serverCtx cidA)
      { clientBase with retrySourceConnectionId := some retryCid }
      .clientSentRetrySourceConnectionId
    ++ refuses "order/odcid-first" (serverCtx cidA)
      { clientBase with
          originalDestinationConnectionId := some odcid
          statelessResetToken := some resetTok
          preferredAddress := some preferredAddr
          retrySourceConnectionId := some retryCid }
      .clientSentOriginalDestinationConnectionId
    ++ refuses "order/token-second" (serverCtx cidA)
      { clientBase with
          statelessResetToken := some resetTok
          preferredAddress := some preferredAddr
          retrySourceConnectionId := some retryCid }
      .clientSentStatelessResetToken
    ++ refuses "order/preferred-address-third" (serverCtx cidA)
      { clientBase with
          preferredAddress := some preferredAddr
          retrySourceConnectionId := some retryCid }
      .clientSentPreferredAddress
    ++ refuses "precedence/odcid-before-missing-iscid-and-forbidden" (serverCtx cidA)
      { originalDestinationConnectionId := some odcid
        initialSourceConnectionId := none
        maxUdpPayloadSize := some (v 1199 (by decide)) }
      .clientSentOriginalDestinationConnectionId
    ++ refuses "precedence/token-before-mismatched-iscid-and-forbidden" (serverCtx cidA)
      { initialSourceConnectionId := some cidB
        statelessResetToken := some resetTok
        ackDelayExponent := some (v 21 (by decide)) }
      .clientSentStatelessResetToken
    ++ refuses "precedence/preferred-address-before-missing-iscid" (serverCtx cidA)
      { initialSourceConnectionId := none
        preferredAddress := some preferredAddr }
      .clientSentPreferredAddress
    ++ refuses "precedence/retry-scid-before-mismatched-iscid-and-forbidden" (serverCtx cidA)
      { initialSourceConnectionId := some cidB
        retrySourceConnectionId := some retryCid
        activeConnectionIdLimit := some (v 1 (by decide)) }
      .clientSentRetrySourceConnectionId
    ++ accepts "control/server-accepts-client" (serverCtx cidA) clientBase
    ++ accepts "control/server-accepts-zero-length-iscid" (serverCtx [])
      { initialSourceConnectionId := some [] }
    ++ accepts "control/client-accepts-odcid" (clientCtx cidA odcid) serverBase
    ++ accepts "control/client-accepts-reset-token" (clientCtx cidA odcid)
      { serverBase with statelessResetToken := some resetTok }
    ++ accepts "control/client-accepts-preferred-address" (clientCtx cidA odcid)
      { serverBase with preferredAddress := some preferredAddr }
    ++ accepts "control/client-accepts-retry-scid" (retryCtx cidA odcid retryCid) retryBase

/-- Both roles require a present `initial_source_connection_id` matching the peer's Initial
Source Connection ID, including zero-length CIDs, with documented precedence controls. -/
def initialScidCases : List CheckCase :=
  refuses "server/absent" (serverCtx cidA) {} .missingInitialSourceConnectionId
    ++ refuses "server/mismatch" (serverCtx cidA)
      { initialSourceConnectionId := some cidB } .initialSourceConnectionIdMismatch
    ++ refuses "server/zero-length-mismatch" (serverCtx cidA)
      { initialSourceConnectionId := some [] } .initialSourceConnectionIdMismatch
    ++ refuses "server/nonempty-mismatch-empty-expected" (serverCtx [])
      { initialSourceConnectionId := some cidC } .initialSourceConnectionIdMismatch
    ++ refuses "client/absent" (clientCtx cidA odcid)
      { serverBase with initialSourceConnectionId := none } .missingInitialSourceConnectionId
    ++ refuses "client/mismatch" (clientCtx cidA odcid)
      { serverBase with initialSourceConnectionId := some cidB }
      .initialSourceConnectionIdMismatch
    ++ refuses "client/zero-length-mismatch" (clientCtx cidA odcid)
      { serverBase with initialSourceConnectionId := some [] }
      .initialSourceConnectionIdMismatch
    ++ refuses "client/nonempty-mismatch-empty-expected" (clientCtx [] odcid)
      { serverBase with initialSourceConnectionId := some cidC }
      .initialSourceConnectionIdMismatch
    ++ refuses "precedence/client-iscid-absence-before-odcid" (clientCtx cidA odcid)
      { initialSourceConnectionId := none
        originalDestinationConnectionId := none } .missingInitialSourceConnectionId
    ++ refuses "precedence/client-iscid-mismatch-before-odcid" (clientCtx cidA odcid)
      { initialSourceConnectionId := some cidB
        originalDestinationConnectionId := none } .initialSourceConnectionIdMismatch
    ++ refuses "precedence/server-after-client-forbidden" (serverCtx cidA)
      { initialSourceConnectionId := some cidB
        originalDestinationConnectionId := some odcid }
      .clientSentOriginalDestinationConnectionId
    ++ refuses "precedence/server-iscid-before-forbidden" (serverCtx cidA)
      { initialSourceConnectionId := some cidB
        maxUdpPayloadSize := some (v 1199 (by decide)) }
      .initialSourceConnectionIdMismatch
    ++ accepts "control/server/match" (serverCtx cidA) clientBase
    ++ accepts "control/server/zero-length-match" (serverCtx [])
      { initialSourceConnectionId := some [] }
    ++ accepts "control/client/match" (clientCtx cidA odcid) serverBase
    ++ accepts "control/client/zero-length-match" (clientCtx [] odcid) zeroIscidBase

/-- A client validates the server's `original_destination_connection_id` against its
first-Initial destination CID, including after Retry, before Retry, preferred-address and
forbidden-value rules. -/
def origDcidCases : List CheckCase :=
  refuses "absent" (clientCtx cidA odcid)
      { initialSourceConnectionId := some cidA } .missingOriginalDestinationConnectionId
    ++ refuses "mismatch/nonempty" (clientCtx cidA odcid)
      { serverBase with originalDestinationConnectionId := some cidB }
      .originalDestinationConnectionIdMismatch
    ++ refuses "mismatch/zero-length-expected" (clientCtx cidA [])
      { serverBase with originalDestinationConnectionId := some cidC }
      .originalDestinationConnectionIdMismatch
    ++ refuses "mismatch/nonempty-expected-zero-length-actual" (clientCtx cidA odcid)
      { serverBase with originalDestinationConnectionId := some [] }
      .originalDestinationConnectionIdMismatch
    ++ refuses "retry/mismatch-uses-pre-retry-dcid" (retryCtx cidA odcid retryCid)
      { retryBase with originalDestinationConnectionId := some retryCid }
      .originalDestinationConnectionIdMismatch
    ++ refuses "retry/absent-odcid" (retryCtx cidA odcid retryCid)
      { originalDestinationConnectionId := none
        initialSourceConnectionId := some cidA
        retrySourceConnectionId := some retryCid } .missingOriginalDestinationConnectionId
    ++ refuses "precedence/absent-before-retry" (clientCtx cidA odcid)
      { originalDestinationConnectionId := none
        initialSourceConnectionId := some cidA
        retrySourceConnectionId := some retryCid } .missingOriginalDestinationConnectionId
    ++ refuses "precedence/mismatch-before-retry-preferred-and-forbidden"
      (clientCtx cidA odcid)
      { originalDestinationConnectionId := some cidB
        initialSourceConnectionId := some cidA
        retrySourceConnectionId := some retryCid
        preferredAddress := some preferredAddr
        maxUdpPayloadSize := some (v 1199 (by decide)) }
      .originalDestinationConnectionIdMismatch
    ++ refuses "precedence/absent-before-preferred-address" (clientCtx [] odcid)
      { initialSourceConnectionId := some []
        preferredAddress := some preferredAddr } .missingOriginalDestinationConnectionId
    ++ refuses "precedence/mismatch-before-preferred-address" (clientCtx [] odcid)
      { initialSourceConnectionId := some []
        originalDestinationConnectionId := some cidB
        preferredAddress := some preferredAddr }
      .originalDestinationConnectionIdMismatch
    ++ accepts "control/match" (clientCtx cidA odcid) serverBase
    ++ accepts "control/zero-length-match" (clientCtx cidA [])
      { originalDestinationConnectionId := some []
        initialSourceConnectionId := some cidA }
    ++ accepts "control/zero-length-match-after-retry" (retryCtx cidA [] retryCid)
      { originalDestinationConnectionId := some []
        initialSourceConnectionId := some cidA
        retrySourceConnectionId := some retryCid }
    ++ accepts "control/retry-match" (retryCtx cidA odcid retryCid) retryBase

/-- A client accepts `retry_source_connection_id` only after a Retry packet and only when it
matches the Retry's Source Connection ID; unexpected, missing and mismatched cases are refused
before preferred-address and forbidden-value rules. -/
def retryCases : List CheckCase :=
  refuses "unexpected/no-retry" (clientCtx cidA odcid)
      { serverBase with retrySourceConnectionId := some retryCid }
      .unexpectedRetrySourceConnectionId
    ++ refuses "unexpected/no-retry-empty-cid" (clientCtx cidA odcid)
      { serverBase with retrySourceConnectionId := some [] }
      .unexpectedRetrySourceConnectionId
    ++ refuses "missing/after-retry" (retryCtx cidA odcid retryCid) serverBase
      .missingRetrySourceConnectionId
    ++ refuses "mismatch/after-retry" (retryCtx cidA odcid retryCid)
      { retryBase with retrySourceConnectionId := some cidB }
      .retrySourceConnectionIdMismatch
    ++ refuses "mismatch/zero-length-expected" (retryCtx cidA odcid [])
      { serverBase with retrySourceConnectionId := some cidC }
      .retrySourceConnectionIdMismatch
    ++ refuses "mismatch/nonempty-expected-zero-length-actual" (retryCtx cidA odcid retryCid)
      { retryBase with retrySourceConnectionId := some [] }
      .retrySourceConnectionIdMismatch
    ++ refuses "precedence/before-preferred-address" (clientCtx [] odcid)
      { originalDestinationConnectionId := some odcid
        initialSourceConnectionId := some []
        retrySourceConnectionId := some retryCid
        preferredAddress := some preferredAddr }
      .unexpectedRetrySourceConnectionId
    ++ refuses "precedence/after-retry-missing-before-preferred-address"
      (retryCtx [] odcid retryCid)
      { originalDestinationConnectionId := some odcid
        initialSourceConnectionId := some []
        preferredAddress := some preferredAddr }
      .missingRetrySourceConnectionId
    ++ refuses "precedence/before-forbidden-values" (clientCtx cidA odcid)
      { serverBase with
          retrySourceConnectionId := some retryCid
          maxUdpPayloadSize := some (v 1199 (by decide)) }
      .unexpectedRetrySourceConnectionId
    ++ refuses "precedence/before-forbidden-values-after-retry"
      (retryCtx cidA odcid retryCid)
      { serverBase with ackDelayExponent := some (v 21 (by decide)) }
      .missingRetrySourceConnectionId
    ++ accepts "control/no-retry-absent" (clientCtx cidA odcid) serverBase
    ++ accepts "control/retry-match" (retryCtx cidA odcid retryCid) retryBase
    ++ accepts "control/retry-zero-length-match" (retryCtx cidA odcid [])
      { serverBase with retrySourceConnectionId := some [] }

/-- A server that chose a zero-length handshake connection ID must not provide a preferred
address, with connection-ID and Retry rules checked first and valid controls in the same
group. -/
def preferredAddressCases : List CheckCase :=
  refuses "zero-length-server-cid" (clientCtx [] odcid)
      { zeroIscidBase with preferredAddress := some preferredAddr }
      .preferredAddressWithZeroLengthConnectionId
    ++ refuses "precedence/iscid-absence-before-preferred-address" (clientCtx [] odcid)
      { originalDestinationConnectionId := some odcid
        preferredAddress := some preferredAddr } .missingInitialSourceConnectionId
    ++ refuses "precedence/iscid-mismatch-before-preferred-address" (clientCtx [] odcid)
      { originalDestinationConnectionId := some odcid
        initialSourceConnectionId := some cidC
        preferredAddress := some preferredAddr }
      .initialSourceConnectionIdMismatch
    ++ refuses "precedence/odcid-absence-before-preferred-address" (clientCtx [] odcid)
      { initialSourceConnectionId := some []
        preferredAddress := some preferredAddr } .missingOriginalDestinationConnectionId
    ++ refuses "precedence/odcid-mismatch-before-preferred-address" (clientCtx [] odcid)
      { initialSourceConnectionId := some []
        originalDestinationConnectionId := some cidB
        preferredAddress := some preferredAddr }
      .originalDestinationConnectionIdMismatch
    ++ refuses "precedence/retry-before-preferred-address" (clientCtx [] odcid)
      { zeroIscidBase with
          retrySourceConnectionId := some retryCid
          preferredAddress := some preferredAddr }
      .unexpectedRetrySourceConnectionId
    ++ refuses "precedence/retry-mismatch-before-preferred-address"
      (retryCtx [] odcid retryCid)
      { zeroIscidBase with
          retrySourceConnectionId := some cidB
          preferredAddress := some preferredAddr }
      .retrySourceConnectionIdMismatch
    ++ accepts "control/zero-length-server-cid-no-preferred-address"
      (clientCtx [] odcid) zeroIscidBase
    ++ accepts "control/nonempty-server-cid-preferred-address" (clientCtx cidA odcid)
      { serverBase with preferredAddress := some preferredAddr }

/-- RFC 9000 §18.2 forbidden-value bounds for both roles at exact boundaries, with
parameter-ID precedence and structural/role/connection-ID precedence over forbidden values. -/
def forbiddenValueCases : List CheckCase :=
  boundaryRefuses "max-udp/0-server" (serverCtx cidA)
      { clientBase with maxUdpPayloadSize := some (v 0 (by decide)) }
      (fun tp => tp.maxUdpPayloadSize) 0 .invalidMaxUdpPayloadSize
    ++ boundaryRefuses "max-udp/1199-server" (serverCtx cidA)
      { clientBase with maxUdpPayloadSize := some (v 1199 (by decide)) }
      (fun tp => tp.maxUdpPayloadSize) 1199 .invalidMaxUdpPayloadSize
    ++ boundaryRefuses "max-udp/0-client" (clientCtx cidA odcid)
      { serverBase with maxUdpPayloadSize := some (v 0 (by decide)) }
      (fun tp => tp.maxUdpPayloadSize) 0 .invalidMaxUdpPayloadSize
    ++ boundaryRefuses "max-udp/1199-client" (clientCtx cidA odcid)
      { serverBase with maxUdpPayloadSize := some (v 1199 (by decide)) }
      (fun tp => tp.maxUdpPayloadSize) 1199 .invalidMaxUdpPayloadSize
    ++ boundaryAccepts "control/max-udp-1200-server" (serverCtx cidA)
      { clientBase with maxUdpPayloadSize := some (v 1200 (by decide)) }
      (fun tp => tp.maxUdpPayloadSize) 1200
    ++ boundaryAccepts "control/max-udp-65527-server" (serverCtx cidA)
      { clientBase with maxUdpPayloadSize := some (v 65527 (by decide)) }
      (fun tp => tp.maxUdpPayloadSize) 65527
    ++ boundaryAccepts "control/max-udp-varint-max-server" (serverCtx cidA)
      { clientBase with maxUdpPayloadSize := some maxVarint }
      (fun tp => tp.maxUdpPayloadSize) 4611686018427387903
    ++ boundaryAccepts "control/max-udp-1200-client" (clientCtx cidA odcid)
      { serverBase with maxUdpPayloadSize := some (v 1200 (by decide)) }
      (fun tp => tp.maxUdpPayloadSize) 1200
    ++ boundaryAccepts "control/max-udp-65527-client" (clientCtx cidA odcid)
      { serverBase with maxUdpPayloadSize := some (v 65527 (by decide)) }
      (fun tp => tp.maxUdpPayloadSize) 65527
    ++ boundaryAccepts "control/max-udp-varint-max-client" (clientCtx cidA odcid)
      { serverBase with maxUdpPayloadSize := some maxVarint }
      (fun tp => tp.maxUdpPayloadSize) 4611686018427387903
    ++ boundaryRefuses "ack-delay-exponent/21-server" (serverCtx cidA)
      { clientBase with ackDelayExponent := some (v 21 (by decide)) }
      (fun tp => tp.ackDelayExponent) 21 .invalidAckDelayExponent
    ++ boundaryRefuses "ack-delay-exponent/21-client" (clientCtx cidA odcid)
      { serverBase with ackDelayExponent := some (v 21 (by decide)) }
      (fun tp => tp.ackDelayExponent) 21 .invalidAckDelayExponent
    ++ boundaryAccepts "control/ack-delay-exponent-0-server" (serverCtx cidA)
      { clientBase with ackDelayExponent := some (v 0 (by decide)) }
      (fun tp => tp.ackDelayExponent) 0
    ++ boundaryAccepts "control/ack-delay-exponent-20-server" (serverCtx cidA)
      { clientBase with ackDelayExponent := some (v 20 (by decide)) }
      (fun tp => tp.ackDelayExponent) 20
    ++ boundaryAccepts "control/ack-delay-exponent-0-client" (clientCtx cidA odcid)
      { serverBase with ackDelayExponent := some (v 0 (by decide)) }
      (fun tp => tp.ackDelayExponent) 0
    ++ boundaryAccepts "control/ack-delay-exponent-20-client" (clientCtx cidA odcid)
      { serverBase with ackDelayExponent := some (v 20 (by decide)) }
      (fun tp => tp.ackDelayExponent) 20
    ++ boundaryRefuses "max-ack-delay/16384-server" (serverCtx cidA)
      { clientBase with maxAckDelay := some (v 16384 (by decide)) }
      (fun tp => tp.maxAckDelay) 16384 .invalidMaxAckDelay
    ++ boundaryRefuses "max-ack-delay/16384-client" (clientCtx cidA odcid)
      { serverBase with maxAckDelay := some (v 16384 (by decide)) }
      (fun tp => tp.maxAckDelay) 16384 .invalidMaxAckDelay
    ++ boundaryAccepts "control/max-ack-delay-0-server" (serverCtx cidA)
      { clientBase with maxAckDelay := some (v 0 (by decide)) }
      (fun tp => tp.maxAckDelay) 0
    ++ boundaryAccepts "control/max-ack-delay-16383-server" (serverCtx cidA)
      { clientBase with maxAckDelay := some (v 16383 (by decide)) }
      (fun tp => tp.maxAckDelay) 16383
    ++ boundaryAccepts "control/max-ack-delay-0-client" (clientCtx cidA odcid)
      { serverBase with maxAckDelay := some (v 0 (by decide)) }
      (fun tp => tp.maxAckDelay) 0
    ++ boundaryAccepts "control/max-ack-delay-16383-client" (clientCtx cidA odcid)
      { serverBase with maxAckDelay := some (v 16383 (by decide)) }
      (fun tp => tp.maxAckDelay) 16383
    ++ boundaryRefuses "active-cid-limit/0-server" (serverCtx cidA)
      { clientBase with activeConnectionIdLimit := some (v 0 (by decide)) }
      (fun tp => tp.activeConnectionIdLimit) 0 .invalidActiveConnectionIdLimit
    ++ boundaryRefuses "active-cid-limit/1-server" (serverCtx cidA)
      { clientBase with activeConnectionIdLimit := some (v 1 (by decide)) }
      (fun tp => tp.activeConnectionIdLimit) 1 .invalidActiveConnectionIdLimit
    ++ boundaryRefuses "active-cid-limit/0-client" (clientCtx cidA odcid)
      { serverBase with activeConnectionIdLimit := some (v 0 (by decide)) }
      (fun tp => tp.activeConnectionIdLimit) 0 .invalidActiveConnectionIdLimit
    ++ boundaryRefuses "active-cid-limit/1-client" (clientCtx cidA odcid)
      { serverBase with activeConnectionIdLimit := some (v 1 (by decide)) }
      (fun tp => tp.activeConnectionIdLimit) 1 .invalidActiveConnectionIdLimit
    ++ boundaryAccepts "control/active-cid-limit-2-server" (serverCtx cidA)
      { clientBase with activeConnectionIdLimit := some (v 2 (by decide)) }
      (fun tp => tp.activeConnectionIdLimit) 2
    ++ boundaryAccepts "control/active-cid-limit-varint-max-server" (serverCtx cidA)
      { clientBase with activeConnectionIdLimit := some maxVarint }
      (fun tp => tp.activeConnectionIdLimit) 4611686018427387903
    ++ boundaryAccepts "control/active-cid-limit-2-client" (clientCtx cidA odcid)
      { serverBase with activeConnectionIdLimit := some (v 2 (by decide)) }
      (fun tp => tp.activeConnectionIdLimit) 2
    ++ boundaryAccepts "control/active-cid-limit-varint-max-client" (clientCtx cidA odcid)
      { serverBase with activeConnectionIdLimit := some maxVarint }
      (fun tp => tp.activeConnectionIdLimit) 4611686018427387903
    ++ refuses "order/max-udp-first-server" (serverCtx cidA)
      { clientBase with
          maxUdpPayloadSize := some (v 1199 (by decide))
          ackDelayExponent := some (v 21 (by decide))
          maxAckDelay := some (v 16384 (by decide))
          activeConnectionIdLimit := some (v 1 (by decide)) }
      .invalidMaxUdpPayloadSize
    ++ refuses "order/ack-delay-exponent-second-server" (serverCtx cidA)
      { clientBase with
          ackDelayExponent := some (v 21 (by decide))
          maxAckDelay := some (v 16384 (by decide))
          activeConnectionIdLimit := some (v 1 (by decide)) }
      .invalidAckDelayExponent
    ++ refuses "order/max-ack-delay-third-server" (serverCtx cidA)
      { clientBase with
          maxAckDelay := some (v 16384 (by decide))
          activeConnectionIdLimit := some (v 1 (by decide)) }
      .invalidMaxAckDelay
    ++ refuses "order/max-udp-first-client" (clientCtx cidA odcid)
      { serverBase with
          maxUdpPayloadSize := some (v 1199 (by decide))
          ackDelayExponent := some (v 21 (by decide))
          maxAckDelay := some (v 16384 (by decide))
          activeConnectionIdLimit := some (v 1 (by decide)) }
      .invalidMaxUdpPayloadSize
    ++ refuses "order/ack-delay-exponent-second-client" (clientCtx cidA odcid)
      { serverBase with
          ackDelayExponent := some (v 21 (by decide))
          maxAckDelay := some (v 16384 (by decide))
          activeConnectionIdLimit := some (v 1 (by decide)) }
      .invalidAckDelayExponent
    ++ refuses "order/max-ack-delay-third-client" (clientCtx cidA odcid)
      { serverBase with
          maxAckDelay := some (v 16384 (by decide))
          activeConnectionIdLimit := some (v 1 (by decide)) }
      .invalidMaxAckDelay
    ++ structurallyRefuses "precedence/structural-before-forbidden" (serverCtx cidA)
      { clientBase with
          statelessResetToken := some (zeros 15)
          maxUdpPayloadSize := some (v 1199 (by decide)) } .invalidLength
    ++ refuses "precedence/server-only-before-forbidden" (serverCtx cidA)
      { clientBase with
          originalDestinationConnectionId := some odcid
          maxUdpPayloadSize := some (v 1199 (by decide)) }
      .clientSentOriginalDestinationConnectionId
    ++ refuses "precedence/iscid-before-forbidden-server" (serverCtx cidA)
      { initialSourceConnectionId := none
        maxUdpPayloadSize := some (v 1199 (by decide)) } .missingInitialSourceConnectionId
    ++ refuses "precedence/iscid-before-forbidden-client" (clientCtx cidA odcid)
      { serverBase with
          initialSourceConnectionId := some cidB
          maxUdpPayloadSize := some (v 1199 (by decide)) }
      .initialSourceConnectionIdMismatch
    ++ refuses "precedence/odcid-before-forbidden" (clientCtx cidA odcid)
      { initialSourceConnectionId := some cidA
        maxUdpPayloadSize := some (v 1199 (by decide)) }
      .missingOriginalDestinationConnectionId
    ++ refuses "precedence/retry-before-forbidden" (clientCtx cidA odcid)
      { serverBase with
          retrySourceConnectionId := some retryCid
          maxUdpPayloadSize := some (v 1199 (by decide)) }
      .unexpectedRetrySourceConnectionId

/-- Absent optional parameters take RFC defaults without constraining present values, zero
values for unconstrained integer parameters are accepted, and accepted parameters are returned
unchanged bound to the exact input. -/
def acceptedCases : List CheckCase :=
  accepts "absent-optional/server" (serverCtx cidA) clientBase
    ++ accepts "absent-optional/client" (clientCtx cidA odcid) serverBase
    ++ accepts "defaults-present/server" (serverCtx cidA)
      { clientBase with
          maxUdpPayloadSize := some (v 65527 (by decide))
          ackDelayExponent := some (v 3 (by decide))
          maxAckDelay := some (v 25 (by decide))
          activeConnectionIdLimit := some (v 2 (by decide)) }
    ++ accepts "defaults-present/client" (clientCtx cidA odcid)
      { serverBase with
          maxUdpPayloadSize := some (v 65527 (by decide))
          ackDelayExponent := some (v 3 (by decide))
          maxAckDelay := some (v 25 (by decide))
          activeConnectionIdLimit := some (v 2 (by decide)) }
    ++ accepts "zero/other-integers-server" (serverCtx cidA) zeroIntegersClient
    ++ accepts "zero/other-integers-client" (clientCtx cidA odcid) zeroIntegersServer
    ++ accepts "disable-active-migration/server" (serverCtx cidA)
      { clientBase with disableActiveMigration := true }
    ++ accepts "disable-active-migration/client" (clientCtx cidA odcid)
      { serverBase with disableActiveMigration := true }
    ++ accepts "full-valid-server-parameters"
      (TransportParameterContext.forClient cid20 odcid (some retryCid)) fullServerTp
    ++ accepts "full-valid-client-parameters" (serverCtx cid20) fullClientTp
    ++ accepts "zero-length-handshake-cids" (clientCtx [] [])
      { originalDestinationConnectionId := some []
        initialSourceConnectionId := some [] }
    ++ accepts "zero-length-client-iscid" (serverCtx [])
      { initialSourceConnectionId := some [] }

def groups : List CheckGroup :=
  [ { name := "contract/connection-params/structural", cases := structuralCases }
  , { name := "contract/connection-params/client-forbidden", cases := clientForbiddenCases }
  , { name := "contract/connection-params/initial-scid", cases := initialScidCases }
  , { name := "contract/connection-params/orig-dcid", cases := origDcidCases }
  , { name := "contract/connection-params/retry", cases := retryCases }
  , { name := "contract/connection-params/preferred-address", cases := preferredAddressCases }
  , { name := "contract/connection-params/forbidden-values", cases := forbiddenValueCases }
  , { name := "contract/connection-params/accepted", cases := acceptedCases }
  ]

end ConnectionParams
end Contracts
end QuicCheck
