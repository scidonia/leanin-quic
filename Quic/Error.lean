/-!
# Core wire and stream types

`Bytes` is the pure byte-list representation used by every codec in this milestone. `CodecError`
classifies wire-level refusals and `StreamError` classifies stream and flow-control refusals.
Both are plain inductive types with decidable equality and `Repr` instances so check executables
can compare and print them.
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
  | offsetOutOfRange
  deriving Repr, DecidableEq, BEq

end Quic
