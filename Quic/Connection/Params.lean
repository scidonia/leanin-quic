import Quic.Error
import Quic.Stream.Id
import Quic.TransportParams

/-!
# Transport-parameter validation (RFC 9000 §7.3, §7.4, §18.2)

`TransportParameterContext` carries the local endpoint's role and the handshake connection-ID
values expected from the peer. `validateTransportParameters` checks a peer's
`TransportParameters` against RFC 9000 role-dependent rules and forbidden-value bounds.

Structural validity is delegated to `Quic.TransportParams.structurallyValid` and
`validationError`: connection IDs are at most 20 bytes, a `stateless_reset_token` is exactly 16
bytes, and a `preferred_address` carries 4- and 16-byte addresses, 16-bit ports and a non-empty
connection ID of at most 20 bytes. A structurally invalid set is refused with
`.structurallyInvalid (validationError tp)`.

The `preferred_address` structural check follows the `Quic.PreferredAddress` model in
`Quic.TransportParams`, which omits the 16-byte stateless reset token that RFC 9000 §18.2
places after the preferred-address connection ID: the modeled value is 4-byte IPv4, 2-byte
IPv4 port, 16-byte IPv6, 2-byte IPv6 port, and a 1- to 20-byte connection ID, and the codec's
encoder and decoder end the value after the connection ID. Full §18.2 wire-level
`preferred_address` support, including that token field, is deferred to a separate codec
repair; this module validates only the modeled shape.

A server validating client parameters refuses the client-forbidden server-only parameters in
parameter-ID order: `original_destination_connection_id`, `stateless_reset_token`,
`preferred_address`, then `retry_source_connection_id`. Both roles require a present
`initial_source_connection_id` equal to the peer's Initial Source Connection ID. A client
validating server parameters requires `original_destination_connection_id` equal to the
Destination Connection ID of its first Initial packet (before any Retry packet),
`retry_source_connection_id` present exactly when a Retry occurred and equal to the Retry's
Source Connection ID, and refuses a `preferred_address` when the server's handshake connection ID
is zero-length.

Present parameter values are checked against RFC 9000 §18.2 bounds: `max_udp_payload_size` below
1200, `ack_delay_exponent` above 20, `max_ack_delay` at or above `2^14`, and
`active_connection_id_limit` below 2 are refused. Absent parameters take their RFC defaults and
are not constrained; other integer parameters accept zero and any varint value. A valid set is
returned unchanged.
-/

namespace Quic

/-- Context for validating a peer's transport parameters under the local endpoint's role
(RFC 9000 §7.3, §7.4, §18.2). -/
structure TransportParameterContext where
  /-- The local endpoint's role: `.client` validates server parameters; `.server` validates
  client parameters. -/
  localRole : Endpoint
  /-- The Source Connection ID the peer used in its first Initial packet; compared with the
  peer's `initial_source_connection_id`. -/
  peerInitialSourceConnectionId : Bytes
  /-- For `.client`, the Destination Connection ID from the client's first Initial packet
  (before any Retry), compared with the server's `original_destination_connection_id`.
  Ignored when `localRole = .server`. -/
  originalDestinationConnectionId : Bytes
  /-- For `.client`, `some cid` when a Retry occurred (expected equal to the Retry's Source
  Connection ID), or `none` when no Retry occurred (server must not send
  `retry_source_connection_id`). Ignored when `localRole = .server`. -/
  retrySourceConnectionId : Option Bytes := none
  deriving Repr, DecidableEq, BEq

namespace TransportParameterContext

/-- Context for a client validating the server's transport parameters. -/
def forClient (serverInitialSourceConnectionId originalDestinationConnectionId : Bytes)
    (retrySourceConnectionId : Option Bytes := none) : TransportParameterContext :=
  { localRole := .client
    peerInitialSourceConnectionId := serverInitialSourceConnectionId
    originalDestinationConnectionId := originalDestinationConnectionId
    retrySourceConnectionId := retrySourceConnectionId }

/-- Context for a server validating the client's transport parameters. -/
def forServer (clientInitialSourceConnectionId : Bytes) : TransportParameterContext :=
  { localRole := .server
    peerInitialSourceConnectionId := clientInitialSourceConnectionId
    originalDestinationConnectionId := []
    retrySourceConnectionId := none }

end TransportParameterContext

/-- The first client-forbidden server-only parameter present in `tp`, in parameter-ID order
(`original_destination_connection_id`, `stateless_reset_token`, `preferred_address`,
`retry_source_connection_id`), or `none` when all four are absent. -/
def serverOnlyParameterError (tp : TransportParameters) : Option TransportParameterError :=
  match tp.originalDestinationConnectionId with
  | some _ => some .clientSentOriginalDestinationConnectionId
  | none =>
      match tp.statelessResetToken with
      | some _ => some .clientSentStatelessResetToken
      | none =>
          match tp.preferredAddress with
          | some _ => some .clientSentPreferredAddress
          | none =>
              match tp.retrySourceConnectionId with
              | some _ => some .clientSentRetrySourceConnectionId
              | none => none

/-- The required `initial_source_connection_id` refusal for either role: absence then mismatch
against the peer's Initial Source Connection ID. -/
def initialSourceConnectionIdError (ctx : TransportParameterContext)
    (tp : TransportParameters) : Option TransportParameterError :=
  match tp.initialSourceConnectionId with
  | none => some .missingInitialSourceConnectionId
  | some cid =>
      if cid = ctx.peerInitialSourceConnectionId then none
      else some .initialSourceConnectionIdMismatch

/-- Refusal for a client-sent `original_destination_connection_id`: absence then mismatch with
the client's first-Initial Destination Connection ID. -/
def originalDestinationConnectionIdError (ctx : TransportParameterContext)
    (tp : TransportParameters) : Option TransportParameterError :=
  match tp.originalDestinationConnectionId with
  | none => some .missingOriginalDestinationConnectionId
  | some cid =>
      if cid = ctx.originalDestinationConnectionId then none
      else some .originalDestinationConnectionIdMismatch

/-- Refusal for `retry_source_connection_id` when validating server parameters: presence without
Retry, absence after Retry, then mismatch with the Retry Source Connection ID. -/
def retrySourceConnectionIdError (expected : Option Bytes) (actual : Option Bytes) :
    Option TransportParameterError :=
  match expected, actual with
  | none, some _ => some .unexpectedRetrySourceConnectionId
  | some _, none => some .missingRetrySourceConnectionId
  | some expectedCid, some actualCid =>
      if actualCid = expectedCid then none else some .retrySourceConnectionIdMismatch
  | none, none => none

/-- Client-side connection-ID refusals after the shared `initial_source_connection_id` check, in
order: `original_destination_connection_id` absence then mismatch, `retry_source_connection_id`
presence/absence/mismatch, and `preferred_address` with a zero-length server handshake
connection ID. -/
def clientConnectionIdError (ctx : TransportParameterContext)
    (tp : TransportParameters) : Option TransportParameterError :=
  match originalDestinationConnectionIdError ctx tp with
  | some e => some e
  | none =>
      match retrySourceConnectionIdError ctx.retrySourceConnectionId
          tp.retrySourceConnectionId with
      | some e => some e
      | none =>
          if ctx.peerInitialSourceConnectionId.length = 0 && tp.preferredAddress.isSome then
            some .preferredAddressWithZeroLengthConnectionId
          else none

/-- Present `max_udp_payload_size` below 1200 is invalid (RFC 9000 §18.2). -/
def maxUdpPayloadSizeError (tp : TransportParameters) : Option TransportParameterError :=
  match tp.maxUdpPayloadSize with
  | some v => if v.value < 1200 then some .invalidMaxUdpPayloadSize else none
  | none => none

/-- Present `ack_delay_exponent` above 20 is invalid (RFC 9000 §18.2). -/
def ackDelayExponentError (tp : TransportParameters) : Option TransportParameterError :=
  match tp.ackDelayExponent with
  | some v => if v.value > 20 then some .invalidAckDelayExponent else none
  | none => none

/-- Present `max_ack_delay` at or above `2^14` milliseconds is invalid (RFC 9000 §18.2). -/
def maxAckDelayError (tp : TransportParameters) : Option TransportParameterError :=
  match tp.maxAckDelay with
  | some v => if v.value ≥ 2 ^ 14 then some .invalidMaxAckDelay else none
  | none => none

/-- Present `active_connection_id_limit` below 2 is invalid (RFC 9000 §18.2). -/
def activeConnectionIdLimitError (tp : TransportParameters) : Option TransportParameterError :=
  match tp.activeConnectionIdLimit with
  | some v => if v.value < 2 then some .invalidActiveConnectionIdLimit else none
  | none => none

/-- The first forbidden parameter value in parameter-ID order: `max_udp_payload_size`,
`ack_delay_exponent`, `max_ack_delay`, then `active_connection_id_limit`. -/
def forbiddenValueError (tp : TransportParameters) : Option TransportParameterError :=
  match maxUdpPayloadSizeError tp with
  | some e => some e
  | none =>
      match ackDelayExponentError tp with
      | some e => some e
      | none =>
          match maxAckDelayError tp with
          | some e => some e
          | none => activeConnectionIdLimitError tp

/-- Role-specific refusal checked before the shared `initial_source_connection_id` check:
server-only parameters when validating client parameters, or no role-only refusal for a client. -/
def roleParameterError (ctx : TransportParameterContext)
    (tp : TransportParameters) : Option TransportParameterError :=
  match ctx.localRole with
  | .server => serverOnlyParameterError tp
  | .client => none

/-- Role-specific connection-ID refusal checked after the shared `initial_source_connection_id`
check: client-side server parameter correlations, or no role-only refusal for a server. -/
def clientRoleParameterError (ctx : TransportParameterContext)
    (tp : TransportParameters) : Option TransportParameterError :=
  match ctx.localRole with
  | .client => clientConnectionIdError ctx tp
  | .server => none

/-- Validate a peer's transport parameters for the local role and handshake connection IDs.

Refusals are checked in this order, returning the first refusal without mutating the input:

1. structural validity from `Quic.TransportParams.structurallyValid` / `validationError`;
2. when `localRole = .server`, client-sent server-only parameters in parameter-ID order:
   `original_destination_connection_id`, `stateless_reset_token`, `preferred_address`,
   `retry_source_connection_id`;
3. `initial_source_connection_id` absence then mismatch with the peer Initial Source
   Connection ID (both roles);
4. when `localRole = .client`: `original_destination_connection_id` absence then mismatch;
   `retry_source_connection_id` unexpected (no Retry), missing (Retry expected) then mismatch;
   `preferred_address` present while the server's Initial Source Connection ID is zero-length;
5. forbidden values in parameter-ID order: `max_udp_payload_size` < 1200,
   `ack_delay_exponent` > 20, `max_ack_delay` ≥ 2^14, `active_connection_id_limit` < 2;
6. otherwise accept and return `tp` unchanged. -/
def validateTransportParameters (ctx : TransportParameterContext)
    (tp : TransportParameters) : Except TransportParameterError TransportParameters :=
  if !structurallyValid tp then
    .error (.structurallyInvalid (validationError tp))
  else
    match roleParameterError ctx tp with
    | some e => .error e
    | none =>
        match initialSourceConnectionIdError ctx tp with
        | some e => .error e
        | none =>
            match clientRoleParameterError ctx tp with
            | some e => .error e
            | none =>
                match forbiddenValueError tp with
                | some e => .error e
                | none => .ok tp

end Quic
