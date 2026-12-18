/-!
# Core wire and stream types

`Bytes` is the pure byte-list representation used by every codec in this milestone. `CodecError`
classifies wire-level refusals, `StreamError` classifies stream and flow-control refusals,
`ConnectionIdError` classifies connection-ID issue and retirement transitions; routing and
stateless-reset token lookup return `Option` rather than `ConnectionIdError`, and
`TransportParameterError` classifies transport-parameter validation refusals. They are plain
inductive types with decidable equality and `Repr` instances so check executables can compare and
print them. Error constructors name refusal classes and never carry connection-ID or
stateless-reset token bytes.
-/

namespace Quic

/-- Byte sequences in the pure protocol core. -/
abbrev Bytes := List UInt8

/-- Refusals produced by wire codecs. -/
inductive CodecError where
  | truncated
  | overflow
  | nonCanonical
  | invalidLength
  | invalidValue
  | invalidFixedBit
  | invalidReservedBits
  | invalidHeader
  | invalidPacketType
  | invalidPacketNumberLength
  | invalidCidLength
  | invalidTokenLength
  | invalidIntegrityTag
  | unsupportedVersion
  | unknownFrameType
  | invalidFrame
  | duplicateParameter
  | invalidParameter
  deriving Repr, DecidableEq, BEq

/-- Refusals produced by stream and flow-control transitions. -/
inductive StreamError where
  | invalidTransition
  | flowControlExceeded
  | streamLimitExceeded
  | finalSizeMismatch
  | streamIdBoundExceeded
  deriving Repr, DecidableEq, BEq

/-- Refusals produced by connection-ID issue and retirement transitions. Routing and
stateless-reset token lookup return `Option`, not this type. -/
inductive ConnectionIdError where
  | invalidCidLength
  | invalidTokenLength
  | duplicateConnectionId
  | duplicateStatelessResetToken
  | unknownSequence
  | alreadyRetired
  | sequenceExhausted
  | activeLimitExceeded
  deriving Repr, DecidableEq, BEq

/-- Refusals produced when validating transport parameters against RFC 9000 role,
connection-ID correlation and value rules. Error values name refusal classes and never carry
connection-ID or token bytes. -/
inductive TransportParameterError where
  | structurallyInvalid (error : CodecError)
  | clientSentOriginalDestinationConnectionId
  | clientSentStatelessResetToken
  | clientSentPreferredAddress
  | clientSentRetrySourceConnectionId
  | missingInitialSourceConnectionId
  | initialSourceConnectionIdMismatch
  | missingOriginalDestinationConnectionId
  | originalDestinationConnectionIdMismatch
  | missingRetrySourceConnectionId
  | unexpectedRetrySourceConnectionId
  | retrySourceConnectionIdMismatch
  | preferredAddressWithZeroLengthConnectionId
  | invalidMaxUdpPayloadSize
  | invalidAckDelayExponent
  | invalidMaxAckDelay
  | invalidActiveConnectionIdLimit
  deriving Repr, DecidableEq, BEq

end Quic
