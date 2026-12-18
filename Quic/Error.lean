import Quic.Ack

/-!
# Core wire, stream, and cryptographic refusal types

`Bytes` is the pure byte-list representation used by every codec in this milestone. `CodecError`
classifies wire-level refusals, `StreamError` classifies stream and flow-control refusals,
`CryptoError` classifies cryptographic primitive and key-schedule refusals, `ProtectionError`
classifies packet-protection, header-protection, and usage-limit refusals, `HandshakeError`
classifies raw TLS handshake seam refusals, and `TlsError` classifies RFC 9001 TLS-binding
refusals. `ConnectionIdError` classifies connection-ID issue and retirement transitions; routing
and stateless-reset token lookup return `Option` rather than `ConnectionIdError`,
`TransportParameterError` classifies transport-parameter validation refusals, and
`ConnectionError` classifies connection-engine refusals. They are plain
inductive types with decidable equality and `Repr` instances so check executables can compare
and print them. Error constructors name refusal classes and never carry connection-ID or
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
  | offsetOutOfRange
  deriving Repr, DecidableEq, BEq

/-- Refusals produced by cryptographic primitive and key-schedule operations. -/
inductive CryptoError where
  | invalidKeyLength
  | invalidIvLength
  | invalidHpKeyLength
  | invalidSecretLength
  | invalidSampleLength
  | invalidOutputLength
  | invalidCidLength
  | invalidPacketNumber
  | authenticationFailed
  deriving Repr, DecidableEq, BEq

/-- Refusals produced by packet protection, header protection, and usage-limit transitions. -/
inductive ProtectionError where
  | truncated
  | invalidPacketNumberOffset
  | invalidMaskLength
  | insufficientSample
  | confidentialityLimitExceeded
  | integrityLimitExceeded
  | crypto (cause : CryptoError)
  deriving Repr, DecidableEq, BEq

-- TLS handshake seam refusals.

/-- Refusals produced by the raw TLS handshake seam. -/
inductive HandshakeError where
  | alert (description : UInt8)
  | keyUpdate
  deriving Repr, DecidableEq, BEq

-- RFC 9001 TLS-binding refusals.

/-- Refusals produced by the RFC 9001 TLS binding mapping. -/
inductive TlsError where
  | handshake (cause : HandshakeError)
  | cipherSuiteNotAllowed
  | zeroRttUnsupported
  | secretPhaseNotApplicable
  | cryptoInZeroRtt
  | missingTransportParametersExtension
  | malformedTransportParameters (cause : CodecError)
  | localTransportParametersInvalid (cause : CodecError)
  | alpnNotNegotiated
  | keyUpdateOnlyOneRtt
  | keyUpdateBeforeConfirmed
  | keyUpdateNotAcknowledged
  | crypto (cause : CryptoError)
  | protection (cause : ProtectionError)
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

/-- Refusals produced by the connection engine. Constructors name refusal classes or carry a
typed lower-layer refusal, and never carry connection-ID or token bytes. -/
inductive ConnectionError where
  | invalidState
  | unsupportedFeature
  | connectionClosed
  | invalidConfiguration
  | keysUnavailable
  | handshake (cause : HandshakeError)
  | tls (cause : TlsError)
  | transportParameter (cause : TransportParameterError)
  | connectionId (cause : ConnectionIdError)
  | codec (cause : CodecError)
  | protection (cause : ProtectionError)
  | stream (cause : StreamError)
  | recovery (cause : AckError)
  | streamNotFound
  deriving Repr, DecidableEq, BEq

end Quic
