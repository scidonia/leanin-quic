import Quic.Stream.Id

set_option maxHeartbeats 1000000

/-!
# Stream ID allocation theorem

`StreamIdSpace.allocate_spec` states that consecutive successful allocations stay in the
allocator's endpoint and type class, take successive indices in increasing value order, and
advance the space's next index by one each time.
-/

namespace Quic

private theorem classBits_lt_four (e : Endpoint) (k : StreamType) :
    StreamId.classBits e k < 4 := by
  cases e <;> cases k <;> decide

private theorem mod2_four_add (i b : Nat) : (i * 4 + b) % 2 = b % 2 := by
  have h : i * 4 + b = b + i * 2 * 2 := by omega
  rw [h, Nat.add_mul_mod_self_right]

private theorem mod4_four_add (i b : Nat) (hb : b < 4) : (i * 4 + b) % 4 = b := by
  have h : i * 4 + b = b + i * 4 := by omega
  rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem div4_four_add (i b : Nat) (hb : b < 4) : (i * 4 + b) / 4 = i := by
  have h : i * 4 + b = b + i * 4 := by omega
  rw [h, Nat.add_mul_div_right _ _ (by decide : 0 < 4), Nat.div_eq_of_lt hb]
  omega

private theorem ofParts_ok_value {e : Endpoint} {k : StreamType} {i : Nat} {id : StreamId}
    (h : StreamId.ofParts e k i = .ok id) :
    id.value = i * 4 + StreamId.classBits e k := by
  unfold StreamId.ofParts at h
  dsimp only at h
  split at h
  · rename_i hb
    injection h with hid
    rw [← hid]
  · cases h

private theorem initiator_of_value {id : StreamId} {e : Endpoint} {k : StreamType}
    {i : Nat} (hv : id.value = i * 4 + StreamId.classBits e k) :
    StreamId.initiator id = e := by
  rw [StreamId.initiator, hv, mod2_four_add i (StreamId.classBits e k)]
  cases e <;> cases k <;> simp [StreamId.classBits]

private theorem kind_of_value {id : StreamId} {e : Endpoint} {k : StreamType}
    {i : Nat} (hv : id.value = i * 4 + StreamId.classBits e k) :
    StreamId.kind id = k := by
  rw [StreamId.kind, hv, mod4_four_add i (StreamId.classBits e k) (classBits_lt_four e k)]
  cases e <;> cases k <;> simp [StreamId.classBits]

private theorem index_of_value {id : StreamId} {e : Endpoint} {k : StreamType}
    {i : Nat} (hv : id.value = i * 4 + StreamId.classBits e k) :
    id.index = i := by
  rw [StreamId.index, hv, div4_four_add i (StreamId.classBits e k) (classBits_lt_four e k)]

private theorem allocate_ok {s : StreamIdSpace} {id : StreamId} {s' : StreamIdSpace}
    (h : StreamIdSpace.allocate s = .ok (id, s')) :
    id.value = s.nextIndex * 4 + StreamId.classBits s.endpoint s.kind
      ∧ s' = { s with nextIndex := s.nextIndex + 1 } := by
  by_cases hlim : s.maxStreams ≤ s.nextIndex
  · have hc : StreamIdSpace.allocate s = .error .streamLimitExceeded := by
      simp [StreamIdSpace.allocate, hlim]
    rw [hc] at h
    cases h
  · have hc : StreamIdSpace.allocate s =
        match StreamId.ofParts s.endpoint s.kind s.nextIndex with
        | .error err => .error err
        | .ok id => .ok (id, { s with nextIndex := s.nextIndex + 1 }) := by
      simp [StreamIdSpace.allocate, hlim]
      rfl
    rw [hc] at h
    cases hof : StreamId.ofParts s.endpoint s.kind s.nextIndex with
    | error err =>
        simp only [hof] at h
        cases h
    | ok id0 =>
        simp only [hof] at h
        injection h with hpair
        injection hpair with hid hs'
        subst hid
        subst hs'
        exact ⟨ofParts_ok_value hof, rfl⟩

theorem StreamIdSpace.allocate_spec
    (s : StreamIdSpace) (id₁ id₂ : StreamId) (s₁ s₂ : StreamIdSpace)
    (h₁ : StreamIdSpace.allocate s = .ok (id₁, s₁))
    (h₂ : StreamIdSpace.allocate s₁ = .ok (id₂, s₂)) :
    StreamId.initiator id₁ = s.endpoint
      ∧ StreamId.kind id₁ = s.kind
      ∧ id₁.index = s.nextIndex
      ∧ id₂.index = s.nextIndex + 1
      ∧ s₁.nextIndex = s.nextIndex + 1
      ∧ s₂.nextIndex = s.nextIndex + 2
      ∧ id₁.value < id₂.value
      ∧ id₁ ≠ id₂ := by
  obtain ⟨hv₁, hs₁⟩ := allocate_ok h₁
  obtain ⟨hv₂, hs₂⟩ := allocate_ok h₂
  subst hs₁
  subst hs₂
  have hv₂' : id₂.value = (s.nextIndex + 1) * 4 + StreamId.classBits s.endpoint s.kind := by
    simpa using hv₂
  have hbits : StreamId.classBits s.endpoint s.kind < 4 :=
    classBits_lt_four s.endpoint s.kind
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · exact initiator_of_value hv₁
  · exact kind_of_value hv₁
  · exact index_of_value hv₁
  · exact index_of_value hv₂'
  · omega
  · intro heq
    have hval : id₁.value = id₂.value := congrArg StreamId.value heq
    omega

private def stepSummary (s : StreamIdSpace) : Option (Nat × Nat × Nat) :=
  match StreamIdSpace.allocate s with
  | .ok (id, s') => some (id.value, id.index, s'.nextIndex)
  | .error _ => none

example :
    stepSummary { endpoint := .client, kind := .bidi, nextIndex := 0, maxStreams := 2 } =
      some (0, 0, 1) ∧
    stepSummary { endpoint := .client, kind := .bidi, nextIndex := 1, maxStreams := 2 } =
      some (4, 1, 2) := by
  decide

#print axioms StreamIdSpace.allocate_spec

end Quic
