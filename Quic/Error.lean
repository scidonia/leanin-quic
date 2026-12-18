/-!
# Core wire and stream types

`Bytes` is the pure byte-list representation used by every codec in this milestone. `CodecError`
classifies wire-level refusals, `StreamError` classifies stream and flow-control refusals, and
`ConnectionIdError` classifies connection-ID issue, retirement and routing refusals. They are
plain inductive types with decidable equality and `Repr` instances so check executables can
compare and print them. Error constructors name refusal classes and never carry connection-ID or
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

/-- Refusals produced by connection-ID issue, retirement and routing transitions. -/
inductive ConnectionIdError where
  | invalidCidLength
  | invalidTokenLength
  | duplicateConnectionId
  | unknownSequence
  | alreadyRetired
  | sequenceExhausted
  | activeLimitExceeded
  deriving Repr, DecidableEq, BEq

end Quic
