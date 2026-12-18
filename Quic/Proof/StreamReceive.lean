import Quic.Stream.Receive

set_option maxHeartbeats 1000000

/-!
# Receiving stream state machine theorems

`RecvStream.receiveData_spec` states that accepted data leaves a non-reset stream, stays within
the receive limit, advances the highest offset monotonically, respects and preserves any known
final size, and fixes the final size on a FIN.
`RecvStream.receiveReset_spec` states that an accepted RESET_STREAM fixes the final size and
error code consistently with received data and the receive limit and leaves no further data or
reset transition available.
-/

namespace Quic

private def freshRecv : RecvStream :=
  { state := .recv, highestOffset := 0, finalSize := none, maxData := 10, resetCode := none }

private theorem receiveData_open (s s' : RecvStream) (offset len : Nat) (fin : Bool)
    (hs : s.state = .recv ∨ s.state = .sizeKnown ∨ s.state = .data)
    (h : RecvStream.receiveData s offset len fin = .ok s') :
    s.state ≠ .reset
      ∧ offset + len ≤ s'.maxData
      ∧ s'.highestOffset = max s.highestOffset (offset + len)
      ∧ s'.highestOffset ≤ s'.maxData
      ∧ (∀ f, s.finalSize = some f → offset + len ≤ f ∧ s'.finalSize = some f)
      ∧ (fin = true → s'.finalSize = some (offset + len)) := by
  rcases hs with hs | hs | hs <;>
    simp only [RecvStream.receiveData, hs] at h
  all_goals
    cases hf : s.finalSize with
    | some f =>
        simp only [hf] at h
        by_cases h1 : f < offset + len
        · simp [h1] at h
        · have hle1 : offset + len ≤ f := Nat.le_of_not_lt h1
          simp only [h1, ite_false] at h
          by_cases h2 : f < max s.highestOffset (offset + len)
          · simp [h2] at h
          · have hhigh_le : max s.highestOffset (offset + len) ≤ f := Nat.le_of_not_lt h2
            simp only [h2, ite_false] at h
            cases fin
            · simp only [Bool.false_eq_true, ite_false] at h
              by_cases h3 : s.maxData < max s.highestOffset (offset + len)
              · simp [h3] at h
              · have hmax_le : max s.highestOffset (offset + len) ≤ s.maxData :=
                  Nat.le_of_not_lt h3
                simp only [h3, ite_false] at h
                injection h with heq
                subst s'
                refine ⟨?_, ?_, rfl, hmax_le, ?_, ?_⟩
                · intro hst; rw [hs] at hst; cases hst
                · exact Nat.le_trans (Nat.le_max_right _ _) hmax_le
                · intro f' hf'
                  injection hf' with hfe
                  subst f'
                  exact ⟨hle1, rfl⟩
                · intro hfalse; cases hfalse
            · simp only [ite_true] at h
              by_cases heq_end : offset + len = f
              · simp only [ite_eq_left heq_end] at h
                by_cases h3 : s.maxData < max s.highestOffset (offset + len)
                · simp [h3] at h
                · have hmax_le : max s.highestOffset (offset + len) ≤ s.maxData :=
                    Nat.le_of_not_lt h3
                  simp only [h3, ite_false] at h
                  injection h with heq
                  subst s'
                  refine ⟨?_, ?_, rfl, hmax_le, ?_, ?_⟩
                  · intro hst; rw [hs] at hst; cases hst
                  · exact Nat.le_trans (Nat.le_max_right _ _) hmax_le
                  · intro f' hf'
                    injection hf' with hfe
                    subst f'
                    exact ⟨hle1, rfl⟩
                  · intro _
                    rw [heq_end]
              · simp [heq_end] at h
    | none =>
        simp only [hf] at h
        cases fin
        · simp only [Bool.false_eq_true, ite_false] at h
          by_cases h3 : s.maxData < max s.highestOffset (offset + len)
          · simp [h3] at h
          · have hmax_le : max s.highestOffset (offset + len) ≤ s.maxData :=
              Nat.le_of_not_lt h3
            simp only [h3, ite_false] at h
            injection h with heq
            subst s'
            refine ⟨?_, ?_, rfl, hmax_le, ?_, ?_⟩
            · intro hst; rw [hs] at hst; cases hst
            · exact Nat.le_trans (Nat.le_max_right _ _) hmax_le
            · intro f' hf'
              cases hf'
            · intro hfalse; cases hfalse
        · simp only [ite_true] at h
          by_cases h1 : offset + len < s.highestOffset
          · simp [h1] at h
          · have hhigh_le : s.highestOffset ≤ offset + len := Nat.le_of_not_lt h1
            simp only [h1, ite_false] at h
            by_cases h2 : s.maxData < offset + len
            · simp [h2] at h
            · have hmax_le : offset + len ≤ s.maxData := Nat.le_of_not_lt h2
              simp only [h2, ite_false] at h
              injection h with heq
              subst s'
              refine ⟨?_, hmax_le, ?_, ?_, ?_, ?_⟩
              · intro hst; rw [hs] at hst; cases hst
              · rw [Nat.max_eq_right hhigh_le]
              · simpa using hmax_le
              · intro f' hf'
                cases hf'
              · intro _; rfl

theorem RecvStream.receiveData_spec
    (s s' : RecvStream) (offset len : Nat) (fin : Bool)
    (h : RecvStream.receiveData s offset len fin = .ok s') :
    s.state ≠ .reset
      ∧ offset + len ≤ s'.maxData
      ∧ s'.highestOffset = max s.highestOffset (offset + len)
      ∧ s'.highestOffset ≤ s'.maxData
      ∧ (∀ f, s.finalSize = some f → offset + len ≤ f ∧ s'.finalSize = some f)
      ∧ (fin = true → s'.finalSize = some (offset + len)) := by
  cases hs : s.state with
  | reset => simp [RecvStream.receiveData, hs] at h
  | dataRecvd => simp [RecvStream.receiveData, hs] at h
  | recv => simpa [hs] using receiveData_open s s' offset len fin (Or.inl hs) h
  | sizeKnown => simpa [hs] using receiveData_open s s' offset len fin (Or.inr (Or.inl hs)) h
  | data => simpa [hs] using receiveData_open s s' offset len fin (Or.inr (Or.inr hs)) h

private theorem receiveReset_open (s s' : RecvStream) (code : Varint) (finalSize : Nat)
    (hs : s.state = .recv ∨ s.state = .sizeKnown ∨ s.state = .data)
    (h : RecvStream.receiveReset s code finalSize = .ok s') :
    s'.state = .reset
      ∧ s'.finalSize = some finalSize
      ∧ s'.resetCode = some code
      ∧ s.highestOffset ≤ finalSize
      ∧ finalSize ≤ s'.maxData
      ∧ (∀ offset len fin, RecvStream.receiveData s' offset len fin = .error .invalidTransition)
      ∧ (∀ c f, RecvStream.receiveReset s' c f = .error .invalidTransition) := by
  rcases hs with hs | hs | hs <;>
    simp only [RecvStream.receiveReset, hs] at h
  all_goals
    by_cases hmax : s.maxData < finalSize
    · simp [hmax] at h
    · have hfinal_le : finalSize ≤ s.maxData := Nat.le_of_not_lt hmax
      simp only [hmax, ite_false] at h
      by_cases hhigh : s.highestOffset > finalSize
      · simp [hhigh] at h
      · have hhigh_le : s.highestOffset ≤ finalSize := Nat.le_of_not_gt hhigh
        simp only [hhigh, ite_false] at h
        cases hf : s.finalSize with
        | some f =>
            simp only [hf] at h
            by_cases hfeq : f = finalSize
            · simp only [hfeq, ite_true] at h
              injection h with heq
              subst s'
              refine ⟨rfl, rfl, rfl, hhigh_le, hfinal_le, ?_, ?_⟩
              · intro offset len fin
                simp [RecvStream.receiveData]
              · intro c f'
                simp [RecvStream.receiveReset]
            · simp [hfeq] at h
        | none =>
            simp only [hf] at h
            injection h with heq
            subst s'
            refine ⟨rfl, rfl, rfl, hhigh_le, hfinal_le, ?_, ?_⟩
            · intro offset len fin
              simp [RecvStream.receiveData]
            · intro c f'
              simp [RecvStream.receiveReset]

theorem RecvStream.receiveReset_spec
    (s s' : RecvStream) (code : Varint) (finalSize : Nat)
    (h : RecvStream.receiveReset s code finalSize = .ok s') :
    s'.state = .reset
      ∧ s'.finalSize = some finalSize
      ∧ s'.resetCode = some code
      ∧ s.highestOffset ≤ finalSize
      ∧ finalSize ≤ s'.maxData
      ∧ (∀ offset len fin, RecvStream.receiveData s' offset len fin = .error .invalidTransition)
      ∧ (∀ c f, RecvStream.receiveReset s' c f = .error .invalidTransition) := by
  cases hs : s.state with
  | reset => simp [RecvStream.receiveReset, hs] at h
  | dataRecvd => simp [RecvStream.receiveReset, hs] at h
  | recv => exact receiveReset_open s s' code finalSize (Or.inl hs) h
  | sizeKnown => exact receiveReset_open s s' code finalSize (Or.inr (Or.inl hs)) h
  | data => exact receiveReset_open s s' code finalSize (Or.inr (Or.inr hs)) h

private def receiveDataSummary (s : RecvStream) (offset len : Nat) (fin : Bool) :
    Option (RecvState × Nat × Option Nat) :=
  match RecvStream.receiveData s offset len fin with
  | .ok s' => some (s'.state, s'.highestOffset, s'.finalSize)
  | .error _ => none

private def receiveResetSummary (s : RecvStream) (code : Varint) (finalSize : Nat) :
    Option (RecvState × Nat × Option Nat × Option Nat) :=
  match RecvStream.receiveReset s code finalSize with
  | .ok s' => some (s'.state, s'.highestOffset, s'.finalSize, s'.resetCode.map Varint.value)
  | .error _ => none

example : receiveDataSummary freshRecv 0 5 false = some (.recv, 5, none) := by
  decide

example : receiveResetSummary freshRecv ⟨1, by decide⟩ 0 = some (.reset, 0, some 0, some 1) := by
  decide

#print axioms RecvStream.receiveData_spec
#print axioms RecvStream.receiveReset_spec

end Quic
