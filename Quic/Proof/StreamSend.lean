import Quic.Stream.Send

set_option maxHeartbeats 1000000

/-!
# Sending stream state machine theorems

`SendStream.send_spec` states that accepted sends advance the offset monotonically within the
per-stream limit and fix the final size on FIN; `SendStream.reset_terminal` states that reset
preserves the final size and leaves no send or reset transition available;
`SendStream.onStopSending_spec` states that STOP_SENDING resets an open sender and is ignored
once already reset or in Data Recvd; `SendStream.data_terminal` states that Data Recvd refuses
sends and resets and ignores STOP_SENDING.
-/

namespace Quic

private theorem send_ok_case (s s' : SendStream) (len : Nat) (fin : Bool)
    (hs : s.state = .ready ∨ s.state = .send)
    (h : SendStream.send s len fin = .ok s') :
    s'.nextOffset = s.nextOffset + len
      ∧ s'.nextOffset ≤ s'.maxData
      ∧ s.nextOffset ≤ s'.nextOffset
      ∧ (fin = true → s'.state = .sent ∧ s'.finalSize = some s'.nextOffset)
      ∧ (fin = false → s'.finalSize = s.finalSize) := by
  rcases hs with hs | hs <;> simp only [SendStream.send, hs] at h
  · by_cases hmax : s.maxData < s.nextOffset + len
    · simp [hmax] at h
    · simp only [hmax, ite_false] at h
      have hle : s.nextOffset + len ≤ s.maxData := Nat.le_of_not_lt hmax
      cases fin
      · simp only [Bool.false_eq_true, ite_false] at h
        injection h with heq
        subst s'
        refine ⟨rfl, by simpa using hle, by simp, by simp, by simp⟩
      · simp only [ite_true] at h
        injection h with heq
        subst s'
        refine ⟨rfl, by simpa using hle, by simp, by simp, by simp⟩
  · by_cases hmax : s.maxData < s.nextOffset + len
    · simp [hmax] at h
    · simp only [hmax, ite_false] at h
      have hle : s.nextOffset + len ≤ s.maxData := Nat.le_of_not_lt hmax
      cases fin
      · simp only [Bool.false_eq_true, ite_false] at h
        injection h with heq
        subst s'
        refine ⟨rfl, by simpa using hle, by simp, by simp, by simp⟩
      · simp only [ite_true] at h
        injection h with heq
        subst s'
        refine ⟨rfl, by simpa using hle, by simp, by simp, by simp⟩

theorem SendStream.send_spec
    (s s' : SendStream) (len : Nat) (fin : Bool)
    (h : SendStream.send s len fin = .ok s') :
    s'.nextOffset = s.nextOffset + len
      ∧ s'.nextOffset ≤ s'.maxData
      ∧ s.nextOffset ≤ s'.nextOffset
      ∧ (fin = true → s'.state = .sent ∧ s'.finalSize = some s'.nextOffset)
      ∧ (fin = false → s'.finalSize = s.finalSize) := by
  cases hs : s.state with
  | ready =>
      exact send_ok_case s s' len fin (Or.inl hs) h
  | send =>
      exact send_ok_case s s' len fin (Or.inr hs) h
  | data =>
      simp [SendStream.send, hs] at h
  | sent =>
      simp [SendStream.send, hs] at h
  | reset =>
      simp [SendStream.send, hs] at h

private theorem reset_ok_shape (s s' : SendStream) (code : Varint)
    (h : SendStream.reset s code = .ok s') :
    s'.state = .reset
      ∧ s'.resetCode = some code
      ∧ s'.nextOffset = s.nextOffset
      ∧ s'.maxData = s.maxData
      ∧ (∀ f, s.finalSize = some f → s'.finalSize = some f)
      ∧ (s.finalSize = none → s'.finalSize = some s.nextOffset) := by
  cases hs : s.state with
  | data | reset => simp [SendStream.reset, hs] at h
  | ready | send | sent =>
      simp only [SendStream.reset, hs] at h
      injection h with heq
      subst s'
      refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
      · intro f hf
        rw [hf]
      · intro hn
        rw [hn]

theorem SendStream.reset_terminal
    (s s' : SendStream) (code : Varint)
    (h : SendStream.reset s code = .ok s') :
    s'.state = .reset
      ∧ s'.resetCode = some code
      ∧ s'.nextOffset = s.nextOffset
      ∧ (∀ f, s.finalSize = some f → s'.finalSize = some f)
      ∧ (s.finalSize = none → s'.finalSize = some s.nextOffset)
      ∧ (∀ len fin, SendStream.send s' len fin = .error .invalidTransition)
      ∧ (∀ c, SendStream.reset s' c = .error .invalidTransition) := by
  obtain ⟨hstate, hcode, hoff, _, hpres, hnone⟩ := reset_ok_shape s s' code h
  refine ⟨hstate, hcode, hoff, hpres, hnone, ?_, ?_⟩
  · intro len fin
    simp [SendStream.send, hstate]
  · intro c
    simp [SendStream.reset, hstate]

theorem SendStream.onStopSending_spec
    (s s' : SendStream) (code : Varint)
    (h : SendStream.onStopSending s code = .ok s') :
    ((s.state = .reset ∨ s.state = .data) → s' = s)
      ∧ (s.state ≠ .reset ∧ s.state ≠ .data →
          s'.state = .reset ∧ s'.resetCode = some code) := by
  constructor
  · intro hstate
    rcases hstate with hreset | hdata
    · simp [SendStream.onStopSending, hreset] at h
      exact h.symm
    · simp [SendStream.onStopSending, hdata] at h
      exact h.symm
  · intro hne
    cases hs : s.state with
    | reset => exact absurd hs hne.1
    | data => exact absurd hs hne.2
    | ready | send | sent =>
        have hresetOk : SendStream.reset s code = .ok s' := by
          simpa [SendStream.onStopSending, hs] using h
        obtain ⟨hstate, hcode, _⟩ := reset_ok_shape s s' code hresetOk
        exact ⟨hstate, hcode⟩

theorem SendStream.data_terminal
    (s : SendStream) (len : Nat) (fin : Bool) (code : Varint)
    (hs : s.state = .data) :
    SendStream.send s len fin = .error .invalidTransition
      ∧ SendStream.reset s code = .error .invalidTransition
      ∧ SendStream.onStopSending s code = .ok s := by
  simp [SendStream.send, SendStream.reset, SendStream.onStopSending, hs]

private def freshReady : SendStream :=
  { state := .ready, nextOffset := 0, finalSize := none, maxData := 10, resetCode := none }

private def dataWitness : SendStream :=
  { state := .data, nextOffset := 20, finalSize := some 20, maxData := 100, resetCode := none }

private def sendSummary (s : SendStream) (len : Nat) (fin : Bool) :
    Option (SendState × Nat × Option Nat) :=
  match SendStream.send s len fin with
  | .ok s' => some (s'.state, s'.nextOffset, s'.finalSize)
  | .error _ => none

private def resetSummary (s : SendStream) (code : Varint) :
    Option (SendState × Nat × Option Nat × Option Nat) :=
  match SendStream.reset s code with
  | .ok s' => some (s'.state, s'.nextOffset, s'.finalSize, s'.resetCode.map Varint.value)
  | .error _ => none

private def stopSendingSummary (s : SendStream) (code : Varint) :
    Option (SendState × Nat × Option Nat × Option Nat) :=
  match SendStream.onStopSending s code with
  | .ok s' => some (s'.state, s'.nextOffset, s'.finalSize, s'.resetCode.map Varint.value)
  | .error _ => none

example : sendSummary freshReady 5 false = some (.send, 5, none) := by
  decide

example : resetSummary freshReady ⟨1, by decide⟩ = some (.reset, 0, some 0, some 1) := by
  decide

example : stopSendingSummary freshReady ⟨1, by decide⟩ = some (.reset, 0, some 0, some 1) := by
  decide

example :
    SendStream.send dataWitness 1 false = .error .invalidTransition
      ∧ SendStream.reset dataWitness ⟨1, by decide⟩ = .error .invalidTransition
      ∧ SendStream.onStopSending dataWitness ⟨1, by decide⟩ = .ok dataWitness := by
  simp [SendStream.send, SendStream.reset, SendStream.onStopSending, dataWitness]

#print axioms SendStream.send_spec
#print axioms SendStream.reset_terminal
#print axioms SendStream.onStopSending_spec
#print axioms SendStream.data_terminal

end Quic
