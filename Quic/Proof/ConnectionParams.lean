import Quic.Connection.Params

/-!
# Transport-parameter validation theorems

The `Quic` transport-parameter validation theorems characterize the structural refusal path,
server-only parameter refusals in parameter-ID order, `initial_source_connection_id` checks for
both roles, client connection-ID correlation rules, forbidden-value bounds and ordered refusals,
and overall acceptance and identity-on-acceptance for `validateTransportParameters`.
`preferred_address_token_refusal` pins the structural refusal of a token-malformed
`preferred_address` to `.structurallyInvalid .invalidLength` before role and correlation rules.
Concrete witness examples check each characterization and its boundary.
-/

namespace Quic

private theorem serverOnlyParameterError_eq_some_iff (tp : TransportParameters)
    (e : TransportParameterError) :
    serverOnlyParameterError tp = some e ↔
      (.clientSentOriginalDestinationConnectionId = e
          ∧ tp.originalDestinationConnectionId ≠ none)
      ∨ (.clientSentStatelessResetToken = e
          ∧ tp.originalDestinationConnectionId = none
          ∧ tp.statelessResetToken ≠ none)
      ∨ (.clientSentPreferredAddress = e
          ∧ tp.originalDestinationConnectionId = none
          ∧ tp.statelessResetToken = none
          ∧ tp.preferredAddress ≠ none)
      ∨ (.clientSentRetrySourceConnectionId = e
          ∧ tp.originalDestinationConnectionId = none
          ∧ tp.statelessResetToken = none
          ∧ tp.preferredAddress = none
          ∧ tp.retrySourceConnectionId ≠ none) := by
  cases h1 : tp.originalDestinationConnectionId <;>
  cases h2 : tp.statelessResetToken <;>
  cases h3 : tp.preferredAddress <;>
  cases h4 : tp.retrySourceConnectionId <;>
  simp [serverOnlyParameterError, h1, h2, h3, h4]

private theorem initialSourceConnectionIdError_eq_some_iff (ctx : TransportParameterContext)
    (tp : TransportParameters) (e : TransportParameterError) :
    initialSourceConnectionIdError ctx tp = some e ↔
      (.missingInitialSourceConnectionId = e ∧ tp.initialSourceConnectionId = none)
      ∨ (.initialSourceConnectionIdMismatch = e
          ∧ ∃ cid : Bytes, tp.initialSourceConnectionId = some cid
              ∧ cid ≠ ctx.peerInitialSourceConnectionId) := by
  cases h : tp.initialSourceConnectionId with
  | none => simp [initialSourceConnectionIdError, h]
  | some cid =>
      by_cases he : cid = ctx.peerInitialSourceConnectionId
      · simp [initialSourceConnectionIdError, h, he]
      · simp [initialSourceConnectionIdError, h, he]

private theorem originalDestinationConnectionIdError_eq_some_iff
    (ctx : TransportParameterContext) (tp : TransportParameters)
    (e : TransportParameterError) :
    originalDestinationConnectionIdError ctx tp = some e ↔
      (.missingOriginalDestinationConnectionId = e
          ∧ tp.originalDestinationConnectionId = none)
      ∨ (.originalDestinationConnectionIdMismatch = e
          ∧ ∃ cid : Bytes, tp.originalDestinationConnectionId = some cid
              ∧ cid ≠ ctx.originalDestinationConnectionId) := by
  cases h : tp.originalDestinationConnectionId with
  | none => simp [originalDestinationConnectionIdError, h]
  | some cid =>
      by_cases he : cid = ctx.originalDestinationConnectionId
      · simp [originalDestinationConnectionIdError, h, he]
      · simp [originalDestinationConnectionIdError, h, he]

private theorem retrySourceConnectionIdError_eq_some_iff (expected actual : Option Bytes)
    (e : TransportParameterError) :
    retrySourceConnectionIdError expected actual = some e ↔
      (.unexpectedRetrySourceConnectionId = e ∧ expected = none ∧ actual ≠ none)
      ∨ (.missingRetrySourceConnectionId = e ∧ expected ≠ none ∧ actual = none)
      ∨ (.retrySourceConnectionIdMismatch = e
          ∧ ∃ expectedCid actualCid : Bytes,
              expected = some expectedCid ∧ actual = some actualCid
              ∧ actualCid ≠ expectedCid) := by
  cases expected with
  | none =>
      cases actual with
      | none => simp [retrySourceConnectionIdError]
      | some a => simp [retrySourceConnectionIdError]
  | some x =>
      cases actual with
      | none => simp [retrySourceConnectionIdError]
      | some a =>
          by_cases h : a = x
          · simp [retrySourceConnectionIdError, h]
          · have h' : x ≠ a := fun hx => h hx.symm
            simp [retrySourceConnectionIdError, h]

private theorem clientConnectionIdError_eq_some_iff (ctx : TransportParameterContext)
    (tp : TransportParameters) (e : TransportParameterError) :
    clientConnectionIdError ctx tp = some e ↔
      originalDestinationConnectionIdError ctx tp = some e
      ∨ (originalDestinationConnectionIdError ctx tp = none
          ∧ retrySourceConnectionIdError ctx.retrySourceConnectionId
              tp.retrySourceConnectionId = some e)
      ∨ (originalDestinationConnectionIdError ctx tp = none
          ∧ retrySourceConnectionIdError ctx.retrySourceConnectionId
              tp.retrySourceConnectionId = none
          ∧ (ctx.peerInitialSourceConnectionId.length = 0
              && tp.preferredAddress.isSome) = true
          ∧ .preferredAddressWithZeroLengthConnectionId = e) := by
  unfold clientConnectionIdError
  cases h1 : originalDestinationConnectionIdError ctx tp with
  | some e1 => simp
  | none =>
      cases h2 : retrySourceConnectionIdError ctx.retrySourceConnectionId
          tp.retrySourceConnectionId with
      | some e2 => simp
      | none =>
          cases hc : (ctx.peerInitialSourceConnectionId.length = 0
              && tp.preferredAddress.isSome) with
          | false => simp
          | true => simp

private theorem maxUdpPayloadSizeError_eq_some_iff (tp : TransportParameters)
    (e : TransportParameterError) :
    maxUdpPayloadSizeError tp = some e ↔
      .invalidMaxUdpPayloadSize = e ∧
        ∃ v : Varint, tp.maxUdpPayloadSize = some v ∧ v.value < 1200 := by
  cases h : tp.maxUdpPayloadSize with
  | none => simp [maxUdpPayloadSizeError, h]
  | some v =>
      by_cases hv : v.value < 1200
      · simp [maxUdpPayloadSizeError, h, hv]
      · simp [maxUdpPayloadSizeError, h, hv]

private theorem ackDelayExponentError_eq_some_iff (tp : TransportParameters)
    (e : TransportParameterError) :
    ackDelayExponentError tp = some e ↔
      .invalidAckDelayExponent = e ∧
        ∃ v : Varint, tp.ackDelayExponent = some v ∧ 20 < v.value := by
  cases h : tp.ackDelayExponent with
  | none => simp [ackDelayExponentError, h]
  | some v =>
      by_cases hv : v.value > 20
      · simp [ackDelayExponentError, h, hv]
      · simp [ackDelayExponentError, h, hv]

private theorem maxAckDelayError_eq_some_iff (tp : TransportParameters)
    (e : TransportParameterError) :
    maxAckDelayError tp = some e ↔
      .invalidMaxAckDelay = e ∧
        ∃ v : Varint, tp.maxAckDelay = some v ∧ 2 ^ 14 ≤ v.value := by
  cases h : tp.maxAckDelay with
  | none => simp [maxAckDelayError, h]
  | some v =>
      by_cases hv : v.value ≥ 2 ^ 14
      · simp [maxAckDelayError, h, hv]
      · simp [maxAckDelayError, h, hv]

private theorem activeConnectionIdLimitError_eq_some_iff (tp : TransportParameters)
    (e : TransportParameterError) :
    activeConnectionIdLimitError tp = some e ↔
      .invalidActiveConnectionIdLimit = e ∧
        ∃ v : Varint, tp.activeConnectionIdLimit = some v ∧ v.value < 2 := by
  cases h : tp.activeConnectionIdLimit with
  | none => simp [activeConnectionIdLimitError, h]
  | some v =>
      by_cases hv : v.value < 2
      · simp [activeConnectionIdLimitError, h, hv]
      · simp [activeConnectionIdLimitError, h, hv]

private theorem forbiddenValueError_eq_some_iff (tp : TransportParameters)
    (e : TransportParameterError) :
    forbiddenValueError tp = some e ↔
      maxUdpPayloadSizeError tp = some e
      ∨ (maxUdpPayloadSizeError tp = none ∧ ackDelayExponentError tp = some e)
      ∨ (maxUdpPayloadSizeError tp = none ∧ ackDelayExponentError tp = none
          ∧ maxAckDelayError tp = some e)
      ∨ (maxUdpPayloadSizeError tp = none ∧ ackDelayExponentError tp = none
          ∧ maxAckDelayError tp = none ∧ activeConnectionIdLimitError tp = some e) := by
  unfold forbiddenValueError
  cases h1 : maxUdpPayloadSizeError tp with
  | some e1 => simp
  | none =>
      cases h2 : ackDelayExponentError tp with
      | some e2 => simp
      | none =>
          cases h3 : maxAckDelayError tp with
          | some e3 => simp
          | none =>
              cases h4 : activeConnectionIdLimitError tp with
              | some e4 => simp
              | none => simp

private theorem validateTransportParameters_eq_chain
    (ctx : TransportParameterContext) (tp : TransportParameters)
    (hstruct : structurallyValid tp = true) :
    validateTransportParameters ctx tp =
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
                  | none => .ok tp := by
  simp only [validateTransportParameters, hstruct]
  rfl

private theorem validateTransportParameters_eq_error_iff
    (ctx : TransportParameterContext) (tp : TransportParameters)
    (hstruct : structurallyValid tp = true) (e : TransportParameterError) :
    validateTransportParameters ctx tp = .error e ↔
      roleParameterError ctx tp = some e
      ∨ (roleParameterError ctx tp = none ∧ initialSourceConnectionIdError ctx tp = some e)
      ∨ (roleParameterError ctx tp = none ∧ initialSourceConnectionIdError ctx tp = none
          ∧ clientRoleParameterError ctx tp = some e)
      ∨ (roleParameterError ctx tp = none ∧ initialSourceConnectionIdError ctx tp = none
          ∧ clientRoleParameterError ctx tp = none ∧ forbiddenValueError tp = some e) := by
  rw [validateTransportParameters_eq_chain ctx tp hstruct]
  cases h1 : roleParameterError ctx tp with
  | some e1 => simp
  | none =>
      cases h2 : initialSourceConnectionIdError ctx tp with
      | some e2 => simp
      | none =>
          cases h3 : clientRoleParameterError ctx tp with
          | some e3 => simp
          | none =>
              cases h4 : forbiddenValueError tp with
              | some e4 => simp
              | none => simp


private theorem serverOnlyParameterError_eq_none_iff (tp : TransportParameters) :
    serverOnlyParameterError tp = none ↔
      tp.originalDestinationConnectionId = none
        ∧ tp.statelessResetToken = none
        ∧ tp.preferredAddress = none
        ∧ tp.retrySourceConnectionId = none := by
  cases h1 : tp.originalDestinationConnectionId <;>
  cases h2 : tp.statelessResetToken <;>
  cases h3 : tp.preferredAddress <;>
  cases h4 : tp.retrySourceConnectionId <;>
  simp [serverOnlyParameterError, h1, h2, h3, h4]

private theorem initialSourceConnectionIdError_eq_none_iff
    (ctx : TransportParameterContext) (tp : TransportParameters) :
    initialSourceConnectionIdError ctx tp = none ↔
      ∃ cid : Bytes, tp.initialSourceConnectionId = some cid
        ∧ cid = ctx.peerInitialSourceConnectionId := by
  cases h : tp.initialSourceConnectionId with
  | none => simp [initialSourceConnectionIdError, h]
  | some cid =>
      by_cases he : cid = ctx.peerInitialSourceConnectionId
      · simp [initialSourceConnectionIdError, h, he]
      · simp [initialSourceConnectionIdError, h, he]

private theorem originalDestinationConnectionIdError_eq_none_iff
    (ctx : TransportParameterContext) (tp : TransportParameters) :
    originalDestinationConnectionIdError ctx tp = none ↔
      tp.originalDestinationConnectionId = some ctx.originalDestinationConnectionId := by
  cases h : tp.originalDestinationConnectionId with
  | none => simp [originalDestinationConnectionIdError, h]
  | some cid =>
      by_cases he : cid = ctx.originalDestinationConnectionId
      · simp [originalDestinationConnectionIdError, h, he]
      · simp [originalDestinationConnectionIdError, h, he]

private theorem retrySourceConnectionIdError_eq_none_iff (expected actual : Option Bytes) :
    retrySourceConnectionIdError expected actual = none ↔ expected = actual := by
  cases expected with
  | none => cases actual <;> simp [retrySourceConnectionIdError]
  | some x =>
      cases actual with
      | none => simp [retrySourceConnectionIdError]
      | some a =>
          by_cases h : a = x
          · simp [retrySourceConnectionIdError, h]
          · have h' : x ≠ a := fun hx => h hx.symm
            simp [retrySourceConnectionIdError, h, h']

private theorem option_isSome_eq_true_iff_ne_none {α : Type} (o : Option α) :
    o.isSome = true ↔ o ≠ none := by
  cases o <;> simp

private theorem preferredCondition_eq_true_iff (ctx : TransportParameterContext)
    (tp : TransportParameters) :
    (ctx.peerInitialSourceConnectionId.length = 0 && tp.preferredAddress.isSome) = true ↔
      ctx.peerInitialSourceConnectionId.length = 0 ∧ tp.preferredAddress ≠ none := by
  cases tp.preferredAddress with
  | none => simp
  | some pa => simp

private theorem clientConnectionIdError_eq_none_iff
    (ctx : TransportParameterContext) (tp : TransportParameters) :
    clientConnectionIdError ctx tp = none ↔
      originalDestinationConnectionIdError ctx tp = none
      ∧ retrySourceConnectionIdError ctx.retrySourceConnectionId
          tp.retrySourceConnectionId = none
      ∧ (ctx.peerInitialSourceConnectionId.length = 0
          && tp.preferredAddress.isSome) ≠ true := by
  unfold clientConnectionIdError
  cases h1 : originalDestinationConnectionIdError ctx tp with
  | some e1 => simp
  | none =>
      cases h2 : retrySourceConnectionIdError ctx.retrySourceConnectionId
          tp.retrySourceConnectionId with
      | some e2 => simp
      | none =>
          cases hc : (ctx.peerInitialSourceConnectionId.length = 0
              && tp.preferredAddress.isSome) with
          | false => simp
          | true => simp

private theorem maxUdpPayloadSizeError_eq_none_iff (tp : TransportParameters) :
    maxUdpPayloadSizeError tp = none ↔
      ∀ v : Varint, tp.maxUdpPayloadSize = some v → 1200 ≤ v.value := by
  cases h : tp.maxUdpPayloadSize with
  | none => simp [maxUdpPayloadSizeError, h]
  | some v =>
      by_cases hv : v.value < 1200
      · have hge : ¬ 1200 ≤ v.value := by omega
        simp [maxUdpPayloadSizeError, h, hv, hge]
      · have hge : 1200 ≤ v.value := by omega
        simp [maxUdpPayloadSizeError, h, hv, hge]

private theorem ackDelayExponentError_eq_none_iff (tp : TransportParameters) :
    ackDelayExponentError tp = none ↔
      ∀ v : Varint, tp.ackDelayExponent = some v → v.value ≤ 20 := by
  cases h : tp.ackDelayExponent with
  | none => simp [ackDelayExponentError, h]
  | some v =>
      by_cases hv : v.value > 20
      · have hle : ¬ v.value ≤ 20 := by omega
        simp [ackDelayExponentError, h, hv, hle]
      · have hle : v.value ≤ 20 := by omega
        simp [ackDelayExponentError, h, hv, hle]

private theorem maxAckDelayError_eq_none_iff (tp : TransportParameters) :
    maxAckDelayError tp = none ↔
      ∀ v : Varint, tp.maxAckDelay = some v → v.value < 2 ^ 14 := by
  cases h : tp.maxAckDelay with
  | none => simp [maxAckDelayError, h]
  | some v =>
      by_cases hv : v.value ≥ 2 ^ 14
      · have hlt : ¬ v.value < 2 ^ 14 := by omega
        simp [maxAckDelayError, h, hv, hlt]
      · have hlt : v.value < 2 ^ 14 := by omega
        simp [maxAckDelayError, h, hv, hlt]

private theorem activeConnectionIdLimitError_eq_none_iff (tp : TransportParameters) :
    activeConnectionIdLimitError tp = none ↔
      ∀ v : Varint, tp.activeConnectionIdLimit = some v → 2 ≤ v.value := by
  cases h : tp.activeConnectionIdLimit with
  | none => simp [activeConnectionIdLimitError, h]
  | some v =>
      by_cases hv : v.value < 2
      · have hge : ¬ 2 ≤ v.value := by omega
        simp [activeConnectionIdLimitError, h, hv, hge]
      · have hge : 2 ≤ v.value := by omega
        simp [activeConnectionIdLimitError, h, hv, hge]

private theorem forbiddenValueError_eq_none_iff (tp : TransportParameters) :
    forbiddenValueError tp = none ↔
      maxUdpPayloadSizeError tp = none
      ∧ ackDelayExponentError tp = none
      ∧ maxAckDelayError tp = none
      ∧ activeConnectionIdLimitError tp = none := by
  unfold forbiddenValueError
  cases h1 : maxUdpPayloadSizeError tp with
  | some e1 => simp
  | none =>
      cases h2 : ackDelayExponentError tp with
      | some e2 => simp
      | none =>
          cases h3 : maxAckDelayError tp with
          | some e3 => simp
          | none =>
              cases h4 : activeConnectionIdLimitError tp with
              | some e4 => simp
              | none => simp

private theorem validateTransportParameters_eq_ok_iff
    (ctx : TransportParameterContext) (tp : TransportParameters)
    (hstruct : structurallyValid tp = true) :
    validateTransportParameters ctx tp = .ok tp ↔
      roleParameterError ctx tp = none
      ∧ initialSourceConnectionIdError ctx tp = none
      ∧ clientRoleParameterError ctx tp = none
      ∧ forbiddenValueError tp = none := by
  rw [validateTransportParameters_eq_chain ctx tp hstruct]
  cases h1 : roleParameterError ctx tp <;>
  cases h2 : initialSourceConnectionIdError ctx tp <;>
  cases h3 : clientRoleParameterError ctx tp <;>
  cases h4 : forbiddenValueError tp <;>
  simp


private theorem roleParameterError_eq_some_iff (ctx : TransportParameterContext)
    (tp : TransportParameters) (e : TransportParameterError) :
    roleParameterError ctx tp = some e ↔
      ctx.localRole = .server ∧ serverOnlyParameterError tp = some e := by
  cases h : ctx.localRole <;> simp [roleParameterError, h]

private theorem clientRoleParameterError_eq_some_iff (ctx : TransportParameterContext)
    (tp : TransportParameters) (e : TransportParameterError) :
    clientRoleParameterError ctx tp = some e ↔
      ctx.localRole = .client ∧ clientConnectionIdError ctx tp = some e := by
  cases h : ctx.localRole <;> simp [clientRoleParameterError, h]

private theorem serverOnlyParameterError_ne_structural (tp : TransportParameters)
    (e : CodecError) :
    serverOnlyParameterError tp ≠ some (.structurallyInvalid e) := by
  intro hx
  have h := (serverOnlyParameterError_eq_some_iff tp (.structurallyInvalid e)).1 hx
  simp at h

private theorem initialSourceConnectionIdError_ne_structural
    (ctx : TransportParameterContext) (tp : TransportParameters) (e : CodecError) :
    initialSourceConnectionIdError ctx tp ≠ some (.structurallyInvalid e) := by
  intro hx
  have h := (initialSourceConnectionIdError_eq_some_iff ctx tp (.structurallyInvalid e)).1 hx
  simp at h

private theorem clientConnectionIdError_ne_structural
    (ctx : TransportParameterContext) (tp : TransportParameters) (e : CodecError) :
    clientConnectionIdError ctx tp ≠ some (.structurallyInvalid e) := by
  intro hx
  have h := (clientConnectionIdError_eq_some_iff ctx tp (.structurallyInvalid e)).1 hx
  simp [originalDestinationConnectionIdError_eq_some_iff,
    retrySourceConnectionIdError_eq_some_iff] at h

private theorem forbiddenValueError_ne_structural (tp : TransportParameters)
    (e : CodecError) :
    forbiddenValueError tp ≠ some (.structurallyInvalid e) := by
  intro hx
  have h := (forbiddenValueError_eq_some_iff tp (.structurallyInvalid e)).1 hx
  simp [maxUdpPayloadSizeError_eq_some_iff, ackDelayExponentError_eq_some_iff,
    maxAckDelayError_eq_some_iff, activeConnectionIdLimitError_eq_some_iff] at h

private theorem roleParameterError_ne_structural (ctx : TransportParameterContext)
    (tp : TransportParameters) (e : CodecError) :
    roleParameterError ctx tp ≠ some (.structurallyInvalid e) := by
  intro hx
  have h := (roleParameterError_eq_some_iff ctx tp (.structurallyInvalid e)).1 hx
  exact serverOnlyParameterError_ne_structural tp e h.2

private theorem clientRoleParameterError_ne_structural (ctx : TransportParameterContext)
    (tp : TransportParameters) (e : CodecError) :
    clientRoleParameterError ctx tp ≠ some (.structurallyInvalid e) := by
  intro hx
  have h := (clientRoleParameterError_eq_some_iff ctx tp (.structurallyInvalid e)).1 hx
  exact clientConnectionIdError_ne_structural ctx tp e h.2

private theorem clientConnectionIdError_missing_odcid_iff
    (ctx : TransportParameterContext) (tp : TransportParameters) :
    clientConnectionIdError ctx tp = some .missingOriginalDestinationConnectionId ↔
      tp.originalDestinationConnectionId = none := by
  rw [clientConnectionIdError_eq_some_iff]
  simp [originalDestinationConnectionIdError_eq_some_iff,
    retrySourceConnectionIdError_eq_some_iff,
    originalDestinationConnectionIdError_eq_none_iff]

private theorem clientConnectionIdError_mismatch_odcid_iff
    (ctx : TransportParameterContext) (tp : TransportParameters) :
    clientConnectionIdError ctx tp = some .originalDestinationConnectionIdMismatch ↔
      ∃ cid : Bytes, tp.originalDestinationConnectionId = some cid
        ∧ cid ≠ ctx.originalDestinationConnectionId := by
  rw [clientConnectionIdError_eq_some_iff]
  simp [originalDestinationConnectionIdError_eq_some_iff,
    retrySourceConnectionIdError_eq_some_iff,
    originalDestinationConnectionIdError_eq_none_iff]

private theorem clientConnectionIdError_unexpected_retry_iff
    (ctx : TransportParameterContext) (tp : TransportParameters) :
    clientConnectionIdError ctx tp = some .unexpectedRetrySourceConnectionId ↔
      tp.originalDestinationConnectionId = some ctx.originalDestinationConnectionId
        ∧ ctx.retrySourceConnectionId = none
        ∧ tp.retrySourceConnectionId ≠ none := by
  rw [clientConnectionIdError_eq_some_iff]
  simp [originalDestinationConnectionIdError_eq_some_iff,
    originalDestinationConnectionIdError_eq_none_iff,
    retrySourceConnectionIdError_eq_some_iff]

private theorem clientConnectionIdError_missing_retry_iff
    (ctx : TransportParameterContext) (tp : TransportParameters) :
    clientConnectionIdError ctx tp = some .missingRetrySourceConnectionId ↔
      tp.originalDestinationConnectionId = some ctx.originalDestinationConnectionId
        ∧ ctx.retrySourceConnectionId ≠ none
        ∧ tp.retrySourceConnectionId = none := by
  rw [clientConnectionIdError_eq_some_iff]
  simp [originalDestinationConnectionIdError_eq_some_iff,
    originalDestinationConnectionIdError_eq_none_iff,
    retrySourceConnectionIdError_eq_some_iff]

private theorem clientConnectionIdError_mismatch_retry_iff
    (ctx : TransportParameterContext) (tp : TransportParameters) :
    clientConnectionIdError ctx tp = some .retrySourceConnectionIdMismatch ↔
      ∃ expected actual : Bytes,
        tp.originalDestinationConnectionId = some ctx.originalDestinationConnectionId
        ∧ ctx.retrySourceConnectionId = some expected
        ∧ tp.retrySourceConnectionId = some actual
        ∧ actual ≠ expected := by
  rw [clientConnectionIdError_eq_some_iff]
  simp [originalDestinationConnectionIdError_eq_some_iff,
    originalDestinationConnectionIdError_eq_none_iff,
    retrySourceConnectionIdError_eq_some_iff]

private theorem clientConnectionIdError_preferred_zero_iff
    (ctx : TransportParameterContext) (tp : TransportParameters) :
    clientConnectionIdError ctx tp = some .preferredAddressWithZeroLengthConnectionId ↔
      tp.originalDestinationConnectionId = some ctx.originalDestinationConnectionId
        ∧ ctx.retrySourceConnectionId = tp.retrySourceConnectionId
        ∧ ctx.peerInitialSourceConnectionId.length = 0
        ∧ tp.preferredAddress ≠ none := by
  rw [clientConnectionIdError_eq_some_iff]
  simp [originalDestinationConnectionIdError_eq_some_iff,
    originalDestinationConnectionIdError_eq_none_iff,
    retrySourceConnectionIdError_eq_some_iff,
    retrySourceConnectionIdError_eq_none_iff,
    option_isSome_eq_true_iff_ne_none]

private theorem clientConnectionIdError_eq_none_fields_iff
    (ctx : TransportParameterContext) (tp : TransportParameters) :
    clientConnectionIdError ctx tp = none ↔
      tp.originalDestinationConnectionId = some ctx.originalDestinationConnectionId
        ∧ ctx.retrySourceConnectionId = tp.retrySourceConnectionId
        ∧ ¬ (ctx.peerInitialSourceConnectionId.length = 0
            ∧ tp.preferredAddress ≠ none) := by
  unfold clientConnectionIdError
  cases h1 : originalDestinationConnectionIdError ctx tp with
  | some e1 =>
      have hne : tp.originalDestinationConnectionId ≠
          some ctx.originalDestinationConnectionId := by
        intro hf
        have he := (originalDestinationConnectionIdError_eq_none_iff ctx tp).2 hf
        rw [h1] at he
        cases he
      simp [hne]
  | none =>
      have h1' := (originalDestinationConnectionIdError_eq_none_iff ctx tp).1 h1
      cases h2 : retrySourceConnectionIdError ctx.retrySourceConnectionId
          tp.retrySourceConnectionId with
      | some e2 =>
          have hne : ctx.retrySourceConnectionId ≠ tp.retrySourceConnectionId := by
            intro heq
            have hn := (retrySourceConnectionIdError_eq_none_iff _ _).2 heq
            rw [h2] at hn
            cases hn
          simp [h1', hne]
      | none =>
          have h2' := (retrySourceConnectionIdError_eq_none_iff _ _).1 h2
          cases hc : (ctx.peerInitialSourceConnectionId.length = 0
              && tp.preferredAddress.isSome) with
          | false =>
              have hnotP : ¬ (ctx.peerInitialSourceConnectionId.length = 0
                  ∧ tp.preferredAddress ≠ none) := by
                intro hp
                have ht := (preferredCondition_eq_true_iff ctx tp).2 hp
                rw [hc] at ht
                cases ht
              have hnotP' : ¬ (ctx.peerInitialSourceConnectionId = []
                  ∧ tp.preferredAddress ≠ none) := by
                simpa using hnotP
              simp [h1', h2', hnotP']
          | true =>
              have hP := (preferredCondition_eq_true_iff ctx tp).1 hc
              simp [h1', h2', hP]

private theorem validateTransportParameters_eq_error_iff_after_iscid
    (ctx : TransportParameterContext) (tp : TransportParameters)
    (hstruct : structurallyValid tp = true)
    (hrole : roleParameterError ctx tp = none)
    (hiscid : initialSourceConnectionIdError ctx tp = none)
    (e : TransportParameterError) :
    validateTransportParameters ctx tp = .error e ↔
      clientRoleParameterError ctx tp = some e
      ∨ (clientRoleParameterError ctx tp = none ∧ forbiddenValueError tp = some e) := by
  rw [validateTransportParameters_eq_error_iff ctx tp hstruct e]
  simp [hrole, hiscid]

private theorem forbiddenValueError_ne_non_invalid
    (tp : TransportParameters) (e : TransportParameterError)
    (h1 : e ≠ .invalidMaxUdpPayloadSize)
    (h2 : e ≠ .invalidAckDelayExponent)
    (h3 : e ≠ .invalidMaxAckDelay)
    (h4 : e ≠ .invalidActiveConnectionIdLimit) :
    forbiddenValueError tp ≠ some e := by
  intro hx
  have h := (forbiddenValueError_eq_some_iff tp e).1 hx
  simp [maxUdpPayloadSizeError_eq_some_iff, ackDelayExponentError_eq_some_iff,
    maxAckDelayError_eq_some_iff, activeConnectionIdLimitError_eq_some_iff] at h
  rcases h with h | h | h | h
  · exact h1 h.1.symm
  · exact h2 h.2.1.symm
  · exact h3 h.2.2.1.symm
  · exact h4 h.2.2.2.1.symm


private theorem validateTransportParameters_eq_error_serverOnly_iff
    (ctx : TransportParameterContext) (tp : TransportParameters)
    (hstruct : structurallyValid tp = true)
    (hserver : ctx.localRole = .server) (e : TransportParameterError)
    (he : e = .clientSentOriginalDestinationConnectionId
        ∨ e = .clientSentStatelessResetToken
        ∨ e = .clientSentPreferredAddress
        ∨ e = .clientSentRetrySourceConnectionId) :
    validateTransportParameters ctx tp = .error e ↔
      serverOnlyParameterError tp = some e := by
  rw [validateTransportParameters_eq_error_iff ctx tp hstruct e]
  simp only [roleParameterError, hserver, clientRoleParameterError]
  rcases he with rfl | rfl | rfl | rfl <;>
  simp [serverOnlyParameterError_eq_some_iff,
    initialSourceConnectionIdError_eq_some_iff,
    forbiddenValueError_eq_some_iff,
    maxUdpPayloadSizeError_eq_some_iff,
    ackDelayExponentError_eq_some_iff,
    maxAckDelayError_eq_some_iff,
    activeConnectionIdLimitError_eq_some_iff]

theorem structural_refusal_iff
    (ctx : TransportParameterContext) (tp : TransportParameters) (e : CodecError) :
    validateTransportParameters ctx tp = .error (.structurallyInvalid e)
      ↔ structurallyValid tp = false ∧ e = validationError tp := by
  cases h : structurallyValid tp with
  | false =>
      simp [validateTransportParameters, h]
      exact ⟨fun h' => h'.symm, fun h' => h'.symm⟩
  | true =>
      have hnot : validateTransportParameters ctx tp ≠
          .error (.structurallyInvalid e) := by
        intro hval
        have hiff := (validateTransportParameters_eq_error_iff ctx tp h
          (.structurallyInvalid e)).1 hval
        rcases hiff with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, _, h4⟩
        · exact roleParameterError_ne_structural ctx tp e h1
        · exact initialSourceConnectionIdError_ne_structural ctx tp e h2
        · exact clientRoleParameterError_ne_structural ctx tp e h3
        · exact forbiddenValueError_ne_structural tp e h4
      simp [hnot]

theorem server_only_refusal_characterization
    (ctx : TransportParameterContext) (tp : TransportParameters)
    (hstruct : structurallyValid tp = true)
    (hserver : ctx.localRole = .server) :
    (validateTransportParameters ctx tp = .error .clientSentOriginalDestinationConnectionId
        ↔ tp.originalDestinationConnectionId ≠ none)
      ∧ (validateTransportParameters ctx tp = .error .clientSentStatelessResetToken
        ↔ tp.originalDestinationConnectionId = none ∧ tp.statelessResetToken ≠ none)
      ∧ (validateTransportParameters ctx tp = .error .clientSentPreferredAddress
        ↔ tp.originalDestinationConnectionId = none
            ∧ tp.statelessResetToken = none
            ∧ tp.preferredAddress ≠ none)
      ∧ (validateTransportParameters ctx tp = .error .clientSentRetrySourceConnectionId
        ↔ tp.originalDestinationConnectionId = none
            ∧ tp.statelessResetToken = none
            ∧ tp.preferredAddress = none
            ∧ tp.retrySourceConnectionId ≠ none)
      ∧ (roleParameterError ctx tp = none
        ↔ tp.originalDestinationConnectionId = none
            ∧ tp.statelessResetToken = none
            ∧ tp.preferredAddress = none
            ∧ tp.retrySourceConnectionId = none) := by
  have h1 : validateTransportParameters ctx tp = .error
        .clientSentOriginalDestinationConnectionId
      ↔ tp.originalDestinationConnectionId ≠ none := by
    rw [validateTransportParameters_eq_error_serverOnly_iff ctx tp hstruct hserver _
      (Or.inl rfl), serverOnlyParameterError_eq_some_iff]
    simp
  have h2 : validateTransportParameters ctx tp = .error
        .clientSentStatelessResetToken
      ↔ tp.originalDestinationConnectionId = none ∧ tp.statelessResetToken ≠ none := by
    rw [validateTransportParameters_eq_error_serverOnly_iff ctx tp hstruct hserver _
      (Or.inr (Or.inl rfl)), serverOnlyParameterError_eq_some_iff]
    simp
  have h3 : validateTransportParameters ctx tp = .error .clientSentPreferredAddress
      ↔ tp.originalDestinationConnectionId = none
          ∧ tp.statelessResetToken = none
          ∧ tp.preferredAddress ≠ none := by
    rw [validateTransportParameters_eq_error_serverOnly_iff ctx tp hstruct hserver _
      (Or.inr (Or.inr (Or.inl rfl))), serverOnlyParameterError_eq_some_iff]
    simp
  have h4 : validateTransportParameters ctx tp = .error .clientSentRetrySourceConnectionId
      ↔ tp.originalDestinationConnectionId = none
          ∧ tp.statelessResetToken = none
          ∧ tp.preferredAddress = none
          ∧ tp.retrySourceConnectionId ≠ none := by
    rw [validateTransportParameters_eq_error_serverOnly_iff ctx tp hstruct hserver _
      (Or.inr (Or.inr (Or.inr rfl))), serverOnlyParameterError_eq_some_iff]
    simp
  have h5 : roleParameterError ctx tp = none
      ↔ tp.originalDestinationConnectionId = none
          ∧ tp.statelessResetToken = none
          ∧ tp.preferredAddress = none
          ∧ tp.retrySourceConnectionId = none := by
    simp [roleParameterError, hserver, serverOnlyParameterError_eq_none_iff]
  exact ⟨h1, h2, h3, h4, h5⟩

theorem initial_source_connection_id_characterization
    (ctx : TransportParameterContext) (tp : TransportParameters)
    (hstruct : structurallyValid tp = true)
    (hrole : roleParameterError ctx tp = none) :
    (validateTransportParameters ctx tp = .error .missingInitialSourceConnectionId
        ↔ tp.initialSourceConnectionId = none)
      ∧ (validateTransportParameters ctx tp = .error .initialSourceConnectionIdMismatch
        ↔ ∃ cid : Bytes, tp.initialSourceConnectionId = some cid
            ∧ cid ≠ ctx.peerInitialSourceConnectionId)
      ∧ (initialSourceConnectionIdError ctx tp = none
        ↔ ∃ cid : Bytes, tp.initialSourceConnectionId = some cid
            ∧ cid = ctx.peerInitialSourceConnectionId) := by
  have h1 : validateTransportParameters ctx tp = .error .missingInitialSourceConnectionId
      ↔ tp.initialSourceConnectionId = none := by
    rw [validateTransportParameters_eq_error_iff ctx tp hstruct _]
    simp [hrole, initialSourceConnectionIdError_eq_some_iff,
      clientRoleParameterError_eq_some_iff, clientConnectionIdError_eq_some_iff,
      originalDestinationConnectionIdError_eq_some_iff,
      retrySourceConnectionIdError_eq_some_iff,
      forbiddenValueError_eq_some_iff,
      maxUdpPayloadSizeError_eq_some_iff,
      ackDelayExponentError_eq_some_iff,
      maxAckDelayError_eq_some_iff,
      activeConnectionIdLimitError_eq_some_iff]
  have h2 : validateTransportParameters ctx tp = .error .initialSourceConnectionIdMismatch
      ↔ ∃ cid : Bytes, tp.initialSourceConnectionId = some cid
          ∧ cid ≠ ctx.peerInitialSourceConnectionId := by
    rw [validateTransportParameters_eq_error_iff ctx tp hstruct _]
    simp [hrole, initialSourceConnectionIdError_eq_some_iff,
      clientRoleParameterError_eq_some_iff, clientConnectionIdError_eq_some_iff,
      originalDestinationConnectionIdError_eq_some_iff,
      retrySourceConnectionIdError_eq_some_iff,
      forbiddenValueError_eq_some_iff,
      maxUdpPayloadSizeError_eq_some_iff,
      ackDelayExponentError_eq_some_iff,
      maxAckDelayError_eq_some_iff,
      activeConnectionIdLimitError_eq_some_iff]
  have h3 := initialSourceConnectionIdError_eq_none_iff ctx tp
  exact ⟨h1, h2, h3⟩

theorem client_connection_id_characterization
    (ctx : TransportParameterContext) (tp : TransportParameters)
    (hstruct : structurallyValid tp = true)
    (hclient : ctx.localRole = .client)
    (hiscid : initialSourceConnectionIdError ctx tp = none) :
    (validateTransportParameters ctx tp = .error .missingOriginalDestinationConnectionId
        ↔ tp.originalDestinationConnectionId = none)
      ∧ (validateTransportParameters ctx tp = .error .originalDestinationConnectionIdMismatch
        ↔ ∃ cid : Bytes, tp.originalDestinationConnectionId = some cid
            ∧ cid ≠ ctx.originalDestinationConnectionId)
      ∧ (validateTransportParameters ctx tp = .error .unexpectedRetrySourceConnectionId
        ↔ tp.originalDestinationConnectionId = some ctx.originalDestinationConnectionId
            ∧ ctx.retrySourceConnectionId = none
            ∧ tp.retrySourceConnectionId ≠ none)
      ∧ (validateTransportParameters ctx tp = .error .missingRetrySourceConnectionId
        ↔ tp.originalDestinationConnectionId = some ctx.originalDestinationConnectionId
            ∧ ctx.retrySourceConnectionId ≠ none
            ∧ tp.retrySourceConnectionId = none)
      ∧ (validateTransportParameters ctx tp = .error .retrySourceConnectionIdMismatch
        ↔ ∃ expected actual : Bytes,
            tp.originalDestinationConnectionId = some ctx.originalDestinationConnectionId
            ∧ ctx.retrySourceConnectionId = some expected
            ∧ tp.retrySourceConnectionId = some actual
            ∧ actual ≠ expected)
      ∧ (validateTransportParameters ctx tp = .error .preferredAddressWithZeroLengthConnectionId
        ↔ tp.originalDestinationConnectionId = some ctx.originalDestinationConnectionId
            ∧ ctx.retrySourceConnectionId = tp.retrySourceConnectionId
            ∧ ctx.peerInitialSourceConnectionId.length = 0
            ∧ tp.preferredAddress ≠ none)
      ∧ (clientRoleParameterError ctx tp = none
        ↔ tp.originalDestinationConnectionId = some ctx.originalDestinationConnectionId
            ∧ ctx.retrySourceConnectionId = tp.retrySourceConnectionId
            ∧ ¬(ctx.peerInitialSourceConnectionId.length = 0
                ∧ tp.preferredAddress ≠ none)) := by
  have hrole : roleParameterError ctx tp = none := by
    simp [roleParameterError, hclient]
  have hval : ∀ e : TransportParameterError, forbiddenValueError tp ≠ some e →
      (validateTransportParameters ctx tp = .error e ↔
        clientConnectionIdError ctx tp = some e) := by
    intro e hforbid
    rw [validateTransportParameters_eq_error_iff_after_iscid ctx tp hstruct hrole hiscid e]
    simp only [clientRoleParameterError, hclient]
    simp [hforbid]
  have h1 : validateTransportParameters ctx tp = .error .missingOriginalDestinationConnectionId
      ↔ tp.originalDestinationConnectionId = none := by
    have hf : forbiddenValueError tp ≠ some .missingOriginalDestinationConnectionId :=
      forbiddenValueError_ne_non_invalid tp .missingOriginalDestinationConnectionId
        (by decide) (by decide) (by decide) (by decide)
    rw [hval _ hf]
    exact clientConnectionIdError_missing_odcid_iff ctx tp
  have h2 : validateTransportParameters ctx tp = .error
        .originalDestinationConnectionIdMismatch
      ↔ ∃ cid : Bytes, tp.originalDestinationConnectionId = some cid
          ∧ cid ≠ ctx.originalDestinationConnectionId := by
    have hf : forbiddenValueError tp ≠ some .originalDestinationConnectionIdMismatch :=
      forbiddenValueError_ne_non_invalid tp .originalDestinationConnectionIdMismatch
        (by decide) (by decide) (by decide) (by decide)
    rw [hval _ hf]
    exact clientConnectionIdError_mismatch_odcid_iff ctx tp
  have h3 : validateTransportParameters ctx tp = .error .unexpectedRetrySourceConnectionId
      ↔ tp.originalDestinationConnectionId = some ctx.originalDestinationConnectionId
          ∧ ctx.retrySourceConnectionId = none
          ∧ tp.retrySourceConnectionId ≠ none := by
    have hf : forbiddenValueError tp ≠ some .unexpectedRetrySourceConnectionId :=
      forbiddenValueError_ne_non_invalid tp .unexpectedRetrySourceConnectionId
        (by decide) (by decide) (by decide) (by decide)
    rw [hval _ hf]
    exact clientConnectionIdError_unexpected_retry_iff ctx tp
  have h4 : validateTransportParameters ctx tp = .error .missingRetrySourceConnectionId
      ↔ tp.originalDestinationConnectionId = some ctx.originalDestinationConnectionId
          ∧ ctx.retrySourceConnectionId ≠ none
          ∧ tp.retrySourceConnectionId = none := by
    have hf : forbiddenValueError tp ≠ some .missingRetrySourceConnectionId :=
      forbiddenValueError_ne_non_invalid tp .missingRetrySourceConnectionId
        (by decide) (by decide) (by decide) (by decide)
    rw [hval _ hf]
    exact clientConnectionIdError_missing_retry_iff ctx tp
  have h5 : validateTransportParameters ctx tp = .error .retrySourceConnectionIdMismatch
      ↔ ∃ expected actual : Bytes,
          tp.originalDestinationConnectionId = some ctx.originalDestinationConnectionId
          ∧ ctx.retrySourceConnectionId = some expected
          ∧ tp.retrySourceConnectionId = some actual
          ∧ actual ≠ expected := by
    have hf : forbiddenValueError tp ≠ some .retrySourceConnectionIdMismatch :=
      forbiddenValueError_ne_non_invalid tp .retrySourceConnectionIdMismatch
        (by decide) (by decide) (by decide) (by decide)
    rw [hval _ hf]
    exact clientConnectionIdError_mismatch_retry_iff ctx tp
  have h6 : validateTransportParameters ctx tp = .error
        .preferredAddressWithZeroLengthConnectionId
      ↔ tp.originalDestinationConnectionId = some ctx.originalDestinationConnectionId
          ∧ ctx.retrySourceConnectionId = tp.retrySourceConnectionId
          ∧ ctx.peerInitialSourceConnectionId.length = 0
          ∧ tp.preferredAddress ≠ none := by
    have hf : forbiddenValueError tp ≠ some .preferredAddressWithZeroLengthConnectionId :=
      forbiddenValueError_ne_non_invalid tp .preferredAddressWithZeroLengthConnectionId
        (by decide) (by decide) (by decide) (by decide)
    rw [hval _ hf]
    exact clientConnectionIdError_preferred_zero_iff ctx tp
  have h7 : clientRoleParameterError ctx tp = none
      ↔ tp.originalDestinationConnectionId = some ctx.originalDestinationConnectionId
          ∧ ctx.retrySourceConnectionId = tp.retrySourceConnectionId
          ∧ ¬(ctx.peerInitialSourceConnectionId.length = 0
              ∧ tp.preferredAddress ≠ none) := by
    unfold clientRoleParameterError
    rw [hclient]
    exact clientConnectionIdError_eq_none_fields_iff ctx tp
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem forbidden_value_bounds_characterization (tp : TransportParameters) :
    (maxUdpPayloadSizeError tp = some .invalidMaxUdpPayloadSize
        ↔ ∃ v : Varint, tp.maxUdpPayloadSize = some v ∧ v.value < 1200)
      ∧ (maxUdpPayloadSizeError tp = none
        ↔ ∀ v : Varint, tp.maxUdpPayloadSize = some v → 1200 ≤ v.value)
      ∧ (ackDelayExponentError tp = some .invalidAckDelayExponent
        ↔ ∃ v : Varint, tp.ackDelayExponent = some v ∧ 20 < v.value)
      ∧ (ackDelayExponentError tp = none
        ↔ ∀ v : Varint, tp.ackDelayExponent = some v → v.value ≤ 20)
      ∧ (maxAckDelayError tp = some .invalidMaxAckDelay
        ↔ ∃ v : Varint, tp.maxAckDelay = some v ∧ 2 ^ 14 ≤ v.value)
      ∧ (maxAckDelayError tp = none
        ↔ ∀ v : Varint, tp.maxAckDelay = some v → v.value < 2 ^ 14)
      ∧ (activeConnectionIdLimitError tp = some .invalidActiveConnectionIdLimit
        ↔ ∃ v : Varint, tp.activeConnectionIdLimit = some v ∧ v.value < 2)
      ∧ (activeConnectionIdLimitError tp = none
        ↔ ∀ v : Varint, tp.activeConnectionIdLimit = some v → 2 ≤ v.value) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using maxUdpPayloadSizeError_eq_some_iff tp .invalidMaxUdpPayloadSize
  · exact maxUdpPayloadSizeError_eq_none_iff tp
  · simpa using ackDelayExponentError_eq_some_iff tp .invalidAckDelayExponent
  · exact ackDelayExponentError_eq_none_iff tp
  · simpa using maxAckDelayError_eq_some_iff tp .invalidMaxAckDelay
  · exact maxAckDelayError_eq_none_iff tp
  · simpa using activeConnectionIdLimitError_eq_some_iff tp .invalidActiveConnectionIdLimit
  · exact activeConnectionIdLimitError_eq_none_iff tp

theorem forbidden_value_refusal_characterization
    (ctx : TransportParameterContext) (tp : TransportParameters)
    (hstruct : structurallyValid tp = true)
    (hrole : roleParameterError ctx tp = none)
    (hiscid : initialSourceConnectionIdError ctx tp = none)
    (hclient : clientRoleParameterError ctx tp = none) :
    (validateTransportParameters ctx tp = .error .invalidMaxUdpPayloadSize
        ↔ maxUdpPayloadSizeError tp = some .invalidMaxUdpPayloadSize)
      ∧ (validateTransportParameters ctx tp = .error .invalidAckDelayExponent
        ↔ maxUdpPayloadSizeError tp = none
            ∧ ackDelayExponentError tp = some .invalidAckDelayExponent)
      ∧ (validateTransportParameters ctx tp = .error .invalidMaxAckDelay
        ↔ maxUdpPayloadSizeError tp = none
            ∧ ackDelayExponentError tp = none
            ∧ maxAckDelayError tp = some .invalidMaxAckDelay)
      ∧ (validateTransportParameters ctx tp = .error .invalidActiveConnectionIdLimit
        ↔ maxUdpPayloadSizeError tp = none
            ∧ ackDelayExponentError tp = none
            ∧ maxAckDelayError tp = none
            ∧ activeConnectionIdLimitError tp = some .invalidActiveConnectionIdLimit)
      ∧ (validateTransportParameters ctx tp = .ok tp
        ↔ forbiddenValueError tp = none) := by
  have hstage : validateTransportParameters ctx tp =
      match forbiddenValueError tp with
      | some e => .error e
      | none => .ok tp := by
    rw [validateTransportParameters_eq_chain ctx tp hstruct]
    simp [hrole, hiscid, hclient]
  have herr : ∀ e : TransportParameterError,
      validateTransportParameters ctx tp = .error e ↔
        forbiddenValueError tp = some e := by
    intro e
    rw [hstage]
    cases hfv : forbiddenValueError tp with
    | none => simp
    | some e' => simp
  have h1 : validateTransportParameters ctx tp = .error .invalidMaxUdpPayloadSize
      ↔ maxUdpPayloadSizeError tp = some .invalidMaxUdpPayloadSize := by
    rw [herr .invalidMaxUdpPayloadSize]
    simp [forbiddenValueError_eq_some_iff,
      maxUdpPayloadSizeError_eq_some_iff, ackDelayExponentError_eq_some_iff,
      maxAckDelayError_eq_some_iff, activeConnectionIdLimitError_eq_some_iff]
  have h2 : validateTransportParameters ctx tp = .error .invalidAckDelayExponent
      ↔ maxUdpPayloadSizeError tp = none
          ∧ ackDelayExponentError tp = some .invalidAckDelayExponent := by
    rw [herr .invalidAckDelayExponent]
    simp [forbiddenValueError_eq_some_iff,
      maxUdpPayloadSizeError_eq_some_iff, ackDelayExponentError_eq_some_iff,
      maxAckDelayError_eq_some_iff, activeConnectionIdLimitError_eq_some_iff]
  have h3 : validateTransportParameters ctx tp = .error .invalidMaxAckDelay
      ↔ maxUdpPayloadSizeError tp = none
          ∧ ackDelayExponentError tp = none
          ∧ maxAckDelayError tp = some .invalidMaxAckDelay := by
    rw [herr .invalidMaxAckDelay]
    simp [forbiddenValueError_eq_some_iff,
      maxUdpPayloadSizeError_eq_some_iff, ackDelayExponentError_eq_some_iff,
      maxAckDelayError_eq_some_iff, activeConnectionIdLimitError_eq_some_iff]
  have h4 : validateTransportParameters ctx tp = .error .invalidActiveConnectionIdLimit
      ↔ maxUdpPayloadSizeError tp = none
          ∧ ackDelayExponentError tp = none
          ∧ maxAckDelayError tp = none
          ∧ activeConnectionIdLimitError tp = some .invalidActiveConnectionIdLimit := by
    rw [herr .invalidActiveConnectionIdLimit]
    simp [forbiddenValueError_eq_some_iff,
      maxUdpPayloadSizeError_eq_some_iff, ackDelayExponentError_eq_some_iff,
      maxAckDelayError_eq_some_iff, activeConnectionIdLimitError_eq_some_iff]
  have h5 : validateTransportParameters ctx tp = .ok tp
      ↔ forbiddenValueError tp = none := by
    rw [hstage]
    cases hfv : forbiddenValueError tp with
    | none => simp
    | some e' => simp
  exact ⟨h1, h2, h3, h4, h5⟩

theorem validate_transport_parameters_spec
    (ctx : TransportParameterContext) (tp tp' : TransportParameters) :
    (validateTransportParameters ctx tp = .ok tp'
      ↔ tp' = tp
        ∧ structurallyValid tp = true
        ∧ roleParameterError ctx tp = none
        ∧ initialSourceConnectionIdError ctx tp = none
        ∧ clientRoleParameterError ctx tp = none
        ∧ forbiddenValueError tp = none)
      ∧ ((∃ e : TransportParameterError, validateTransportParameters ctx tp = .error e)
        ↔ ¬(structurallyValid tp = true
            ∧ roleParameterError ctx tp = none
            ∧ initialSourceConnectionIdError ctx tp = none
            ∧ clientRoleParameterError ctx tp = none
            ∧ forbiddenValueError tp = none)) := by
  cases hstruct : structurallyValid tp with
  | false =>
      simp [validateTransportParameters, hstruct]
  | true =>
      have hchain := validateTransportParameters_eq_chain ctx tp hstruct
      constructor
      · rw [hchain]
        cases h1 : roleParameterError ctx tp <;>
        cases h2 : initialSourceConnectionIdError ctx tp <;>
        cases h3 : clientRoleParameterError ctx tp <;>
        cases h4 : forbiddenValueError tp <;>
        simp [eq_comm]
      · rw [hchain]
        cases h1 : roleParameterError ctx tp <;>
        cases h2 : initialSourceConnectionIdError ctx tp <;>
        cases h3 : clientRoleParameterError ctx tp <;>
        cases h4 : forbiddenValueError tp <;>
        simp [eq_comm]



theorem preferred_address_token_refusal
    (ctx : TransportParameterContext) (tp : TransportParameters) (pa : PreferredAddress)
    (hpa : tp.preferredAddress = some pa)
    (hcidOrig : validCid tp.originalDestinationConnectionId = true)
    (htoken : validToken tp.statelessResetToken = true)
    (hipv4 : pa.ipv4.length = 4) (hipv6 : pa.ipv6.length = 16)
    (hport4 : pa.ipv4Port < 65536) (hport6 : pa.ipv6Port < 65536)
    (hcid1 : 1 ≤ pa.connectionId.length) (hcid20 : pa.connectionId.length ≤ 20)
    (htok : pa.statelessResetToken.length ≠ 16) :
    validateTransportParameters ctx tp = .error (.structurallyInvalid .invalidLength) := by
  have hvpa : validPreferredAddress pa = false := by
    have hvp : validPreferredAddress pa = true ↔
        pa.ipv4.length = 4 ∧ pa.ipv6.length = 16 ∧
        pa.ipv4Port < 65536 ∧ pa.ipv6Port < 65536 ∧
        1 ≤ pa.connectionId.length ∧ pa.connectionId.length ≤ 20 ∧
        pa.statelessResetToken.length = 16 := by
      simp [validPreferredAddress, Bool.and_eq_true, and_assoc]
    cases h : validPreferredAddress pa with
    | false => rfl
    | true => exact absurd (hvp.mp h).2.2.2.2.2.2 htok
  have hpaOpt : validPreferredAddressOpt tp.preferredAddress = false := by
    rw [hpa]
    simp [validPreferredAddressOpt, hvpa]
  have herr : preferredAddressError pa = .invalidLength := by
    have hne4 : ¬ (pa.ipv4.length ≠ 4) := by omega
    have hne6 : ¬ (pa.ipv6.length ≠ 16) := by omega
    have hge4 : ¬ (pa.ipv4Port ≥ 65536) := by omega
    have hge6 : ¬ (pa.ipv6Port ≥ 65536) := by omega
    have hcidcond : (decide (pa.connectionId.length = 0)
        || decide (pa.connectionId.length > 20)) = false := by
      have h1 : ¬ (pa.connectionId.length = 0) := by omega
      have h2 : ¬ (pa.connectionId.length > 20) := by omega
      simp [h1, h2]
    have hcidguard : ¬ ((decide (pa.connectionId.length = 0)
        || decide (pa.connectionId.length > 20)) = true) := by
      rw [hcidcond]
      simp
    unfold preferredAddressError
    rw [ite_eq_right hne4, ite_eq_right hne6, ite_eq_right hge4, ite_eq_right hge6,
      ite_eq_right hcidguard, ite_eq_left htok]
  have hstructFalse : structurallyValid tp = false := by
    simp [structurallyValid, hcidOrig, htoken, hpaOpt]
  have hverr : validationError tp = .invalidLength := by
    unfold validationError
    rw [hcidOrig, htoken, hpaOpt]
    rw [hpa]
    simp [herr]
  simp [validateTransportParameters, hstructFalse, hverr]
private instance exceptDecidableEq {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .ok x, .ok y =>
      if h : x = y then isTrue (by rw [h])
      else isFalse (by intro h'; injection h' with h''; exact h h'')
  | .error x, .error y =>
      if h : x = y then isTrue (by rw [h])
      else isFalse (by intro h'; injection h' with h''; exact h h'')
  | .ok _, .error _ => isFalse (by intro h'; cases h')
  | .error _, .ok _ => isFalse (by intro h'; cases h')

private def witnessV (n : Nat) (hn : n < 2 ^ 62) : Varint :=
  ⟨n, hn⟩

private def witnessCidA : Bytes := [0x11, 0x22]
private def witnessCidB : Bytes := [0x33, 0x44, 0x55]
private def witnessOdCid : Bytes := [0x0a, 0x0b, 0x0c]
private def witnessRetryCid : Bytes := [0x77, 0x88]
private def witnessCid20 : Bytes := List.replicate 20 (0 : UInt8)
private def witnessCid21 : Bytes := List.replicate 21 (0 : UInt8)
private def witnessTok16 : Bytes := List.replicate 16 (0 : UInt8)

private def witnessPreferredAddr : PreferredAddress :=
  { ipv4 := [0xc0, 0x00, 0x02, 0x01]
    ipv4Port := 443
    ipv6 := List.replicate 16 (0 : UInt8)
    ipv6Port := 8443
    connectionId := [0xaa, 0xbb, 0xcc, 0xdd]
    statelessResetToken := witnessTok16 }

private def witnessPreferredAddr20 : PreferredAddress :=
  { witnessPreferredAddr with connectionId := witnessCid20 }

private def witnessPreferredAddrToken15 : PreferredAddress :=
  { witnessPreferredAddr with statelessResetToken := List.replicate 15 (0 : UInt8) }

private def witnessTokenRefusalTp : TransportParameters :=
  { initialSourceConnectionId := some witnessCidA
    preferredAddress := some witnessPreferredAddrToken15 }

private def witnessClientBase : TransportParameters :=
  { initialSourceConnectionId := some witnessCidA }

private def witnessServerBase : TransportParameters :=
  { originalDestinationConnectionId := some witnessOdCid
    initialSourceConnectionId := some witnessCidA }

private def witnessRetryBase : TransportParameters :=
  { witnessServerBase with retrySourceConnectionId := some witnessRetryCid }

private def witnessFullServerTp : TransportParameters :=
  { originalDestinationConnectionId := some witnessOdCid
    maxIdleTimeout := some (witnessV 0 (by decide))
    statelessResetToken := some witnessTok16
    maxUdpPayloadSize := some (witnessV 1200 (by decide))
    initialMaxData := some (witnessV 0 (by decide))
    initialMaxStreamDataBidiLocal := some (witnessV 0 (by decide))
    initialMaxStreamDataBidiRemote := some (witnessV 0 (by decide))
    initialMaxStreamDataUni := some (witnessV 0 (by decide))
    initialMaxStreamsBidi := some (witnessV 0 (by decide))
    initialMaxStreamsUni := some (witnessV 0 (by decide))
    ackDelayExponent := some (witnessV 20 (by decide))
    maxAckDelay := some (witnessV 16383 (by decide))
    disableActiveMigration := true
    preferredAddress := some witnessPreferredAddr20
    activeConnectionIdLimit := some (witnessV 2 (by decide))
    initialSourceConnectionId := some witnessCid20
    retrySourceConnectionId := some witnessRetryCid }

private def witnessMaxVarint : Varint :=
  witnessV 4611686018427387903 (by decide)

example :
    structurallyValid { initialSourceConnectionId := some witnessCid21 } = false ∧
    validationError { initialSourceConnectionId := some witnessCid21 } =
      .invalidCidLength ∧
    validateTransportParameters
        (TransportParameterContext.forServer witnessCidA)
        { initialSourceConnectionId := some witnessCid21 } =
      .error (.structurallyInvalid .invalidCidLength) ∧
    validateTransportParameters
        (TransportParameterContext.forServer witnessCidA)
        { initialSourceConnectionId := some witnessCidA } =
      .ok { initialSourceConnectionId := some witnessCidA } := by
  decide

example :
    validateTransportParameters
        (TransportParameterContext.forServer witnessCidA)
        { initialSourceConnectionId := some witnessCidA
          originalDestinationConnectionId := some witnessOdCid } =
      .error .clientSentOriginalDestinationConnectionId ∧
    validateTransportParameters
        (TransportParameterContext.forServer witnessCidA)
        { initialSourceConnectionId := some witnessCidA
          statelessResetToken := some witnessTok16 } =
      .error .clientSentStatelessResetToken ∧
    validateTransportParameters
        (TransportParameterContext.forServer witnessCidA)
        { initialSourceConnectionId := some witnessCidA
          preferredAddress := some witnessPreferredAddr } =
      .error .clientSentPreferredAddress ∧
    validateTransportParameters
        (TransportParameterContext.forServer witnessCidA)
        { initialSourceConnectionId := some witnessCidA
          retrySourceConnectionId := some witnessRetryCid } =
      .error .clientSentRetrySourceConnectionId ∧
    validateTransportParameters
        (TransportParameterContext.forServer witnessCidA)
        { initialSourceConnectionId := some witnessCidA } =
      .ok { initialSourceConnectionId := some witnessCidA } ∧
    roleParameterError (TransportParameterContext.forServer witnessCidA)
        { initialSourceConnectionId := some witnessCidA } = none := by
  decide

example :
    validateTransportParameters (TransportParameterContext.forServer witnessCidA) {} =
      .error .missingInitialSourceConnectionId ∧
    validateTransportParameters (TransportParameterContext.forServer witnessCidA)
        { initialSourceConnectionId := some witnessCidB } =
      .error .initialSourceConnectionIdMismatch ∧
    validateTransportParameters (TransportParameterContext.forServer witnessCidA)
        { initialSourceConnectionId := some witnessCidA } =
      .ok witnessClientBase ∧
    initialSourceConnectionIdError (TransportParameterContext.forServer witnessCidA)
        { initialSourceConnectionId := some witnessCidA } = none ∧
    validateTransportParameters (TransportParameterContext.forClient witnessCidA witnessOdCid)
        witnessServerBase =
      .ok witnessServerBase ∧
    validateTransportParameters (TransportParameterContext.forServer [])
        { initialSourceConnectionId := some [] } =
      .ok { initialSourceConnectionId := some [] } := by
  decide

example :
    validateTransportParameters
        (TransportParameterContext.forClient witnessCidA witnessOdCid)
        { initialSourceConnectionId := some witnessCidA } =
      .error .missingOriginalDestinationConnectionId ∧
    validateTransportParameters
        (TransportParameterContext.forClient witnessCidA witnessOdCid)
        { initialSourceConnectionId := some witnessCidA
          originalDestinationConnectionId := some witnessCidB } =
      .error .originalDestinationConnectionIdMismatch ∧
    validateTransportParameters
        (TransportParameterContext.forClient witnessCidA witnessOdCid)
        { witnessServerBase with retrySourceConnectionId := some witnessRetryCid } =
      .error .unexpectedRetrySourceConnectionId ∧
    validateTransportParameters
        (TransportParameterContext.forClient witnessCidA witnessOdCid (some witnessRetryCid))
        witnessServerBase =
      .error .missingRetrySourceConnectionId ∧
    validateTransportParameters
        (TransportParameterContext.forClient witnessCidA witnessOdCid (some witnessRetryCid))
        { witnessServerBase with retrySourceConnectionId := some witnessCidB } =
      .error .retrySourceConnectionIdMismatch ∧
    validateTransportParameters (TransportParameterContext.forClient [] witnessOdCid)
        { originalDestinationConnectionId := some witnessOdCid
          initialSourceConnectionId := some []
          preferredAddress := some witnessPreferredAddr } =
      .error .preferredAddressWithZeroLengthConnectionId ∧
    validateTransportParameters
        (TransportParameterContext.forClient witnessCidA witnessOdCid) witnessServerBase =
      .ok witnessServerBase ∧
    clientRoleParameterError
        (TransportParameterContext.forClient witnessCidA witnessOdCid) witnessServerBase =
      none := by
  decide

example :
    maxUdpPayloadSizeError { maxUdpPayloadSize := some (witnessV 1199 (by decide)) } =
      some .invalidMaxUdpPayloadSize ∧
    maxUdpPayloadSizeError { maxUdpPayloadSize := some (witnessV 1200 (by decide)) } = none ∧
    maxUdpPayloadSizeError {} = none ∧
    ackDelayExponentError { ackDelayExponent := some (witnessV 21 (by decide)) } =
      some .invalidAckDelayExponent ∧
    ackDelayExponentError { ackDelayExponent := some (witnessV 20 (by decide)) } = none ∧
    ackDelayExponentError { ackDelayExponent := some (witnessV 0 (by decide)) } = none ∧
    ackDelayExponentError {} = none ∧
    maxAckDelayError { maxAckDelay := some (witnessV 16384 (by decide)) } =
      some .invalidMaxAckDelay ∧
    maxAckDelayError { maxAckDelay := some (witnessV 16383 (by decide)) } = none ∧
    maxAckDelayError { maxAckDelay := some (witnessV 0 (by decide)) } = none ∧
    maxAckDelayError {} = none ∧
    activeConnectionIdLimitError
        { activeConnectionIdLimit := some (witnessV 1 (by decide)) } =
      some .invalidActiveConnectionIdLimit ∧
    activeConnectionIdLimitError
        { activeConnectionIdLimit := some (witnessV 2 (by decide)) } = none ∧
    activeConnectionIdLimitError { activeConnectionIdLimit := some witnessMaxVarint } = none ∧
    activeConnectionIdLimitError {} = none := by
  decide

example :
    validateTransportParameters
        (TransportParameterContext.forClient witnessCidA witnessOdCid)
        { witnessServerBase with maxUdpPayloadSize := some (witnessV 1199 (by decide)) } =
      .error .invalidMaxUdpPayloadSize ∧
    validateTransportParameters
        (TransportParameterContext.forClient witnessCidA witnessOdCid)
        { witnessServerBase with ackDelayExponent := some (witnessV 21 (by decide)) } =
      .error .invalidAckDelayExponent ∧
    validateTransportParameters
        (TransportParameterContext.forClient witnessCidA witnessOdCid)
        { witnessServerBase with maxAckDelay := some (witnessV 16384 (by decide)) } =
      .error .invalidMaxAckDelay ∧
    validateTransportParameters
        (TransportParameterContext.forClient witnessCidA witnessOdCid)
        { witnessServerBase with activeConnectionIdLimit := some (witnessV 1 (by decide)) } =
      .error .invalidActiveConnectionIdLimit ∧
    validateTransportParameters
        (TransportParameterContext.forClient witnessCidA witnessOdCid)
        { witnessServerBase with
          maxUdpPayloadSize := some (witnessV 1199 (by decide))
          ackDelayExponent := some (witnessV 21 (by decide)) } =
      .error .invalidMaxUdpPayloadSize ∧
    validateTransportParameters
        (TransportParameterContext.forClient witnessCidA witnessOdCid) witnessServerBase =
      .ok witnessServerBase := by
  decide

example :
    validateTransportParameters (TransportParameterContext.forServer witnessCidA)
        witnessClientBase =
      .ok witnessClientBase ∧
    validateTransportParameters (TransportParameterContext.forServer witnessCidA) {} =
      .error .missingInitialSourceConnectionId ∧
    validateTransportParameters
        (TransportParameterContext.forClient witnessCid20 witnessOdCid (some witnessRetryCid))
        witnessFullServerTp =
      .ok witnessFullServerTp := by
  decide

example :
    witnessTokenRefusalTp.preferredAddress = some witnessPreferredAddrToken15 ∧
    validCid witnessTokenRefusalTp.originalDestinationConnectionId = true ∧
    validToken witnessTokenRefusalTp.statelessResetToken = true ∧
    witnessPreferredAddrToken15.ipv4.length = 4 ∧
    witnessPreferredAddrToken15.ipv6.length = 16 ∧
    witnessPreferredAddrToken15.ipv4Port < 65536 ∧
    witnessPreferredAddrToken15.ipv6Port < 65536 ∧
    1 ≤ witnessPreferredAddrToken15.connectionId.length ∧
    witnessPreferredAddrToken15.connectionId.length ≤ 20 ∧
    witnessPreferredAddrToken15.statelessResetToken.length ≠ 16 ∧
    validateTransportParameters (TransportParameterContext.forServer [0x11, 0x22])
        witnessTokenRefusalTp =
      .error (.structurallyInvalid .invalidLength) := by
  decide

end Quic
#print axioms Quic.structural_refusal_iff
#print axioms Quic.server_only_refusal_characterization
#print axioms Quic.initial_source_connection_id_characterization
#print axioms Quic.client_connection_id_characterization
#print axioms Quic.forbidden_value_bounds_characterization
#print axioms Quic.forbidden_value_refusal_characterization
#print axioms Quic.validate_transport_parameters_spec
#print axioms Quic.preferred_address_token_refusal
