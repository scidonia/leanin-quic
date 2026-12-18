import Quic.Stream.Flow

set_option maxHeartbeats 1000000

/-!
# Flow-control accounting theorem

`FlowTable.advance_spec` states that an accepted advance preserves unique stream keys, respects
the stream limit, raises the stream's highest offset to the maximum of the old offset and the new
offset, charges the connection total only for the increase, stays within connection `MAX_DATA`,
and leaves every other stream's highest offset unchanged.
-/

namespace Quic

namespace FlowTable

private theorem highestList_cons_eq (s : StreamId) (o : Nat)
    (rest : List (StreamId × Nat)) : highestList ((s, o) :: rest) s = o := by
  simp [highestList]

private theorem highestList_cons_ne (s sid : StreamId) (o : Nat)
    (rest : List (StreamId × Nat)) (h : s ≠ sid) :
    highestList ((s, o) :: rest) sid = highestList rest sid := by
  simp [highestList, h]

private theorem highestList_le_totalList (l : List (StreamId × Nat)) (sid : StreamId) :
    highestList l sid ≤ totalList l := by
  induction l with
  | nil => simp [highestList, totalList]
  | cons p rest ih =>
      obtain ⟨s, o⟩ := p
      by_cases h : s = sid
      · subst h
        simp only [highestList, ite_true, totalList]
        exact Nat.le_add_right o (totalList rest)
      · simp [highestList, totalList, h]
        exact Nat.le_trans ih (Nat.le_add_left (totalList rest) o)

private theorem highestList_setOffset_self (l : List (StreamId × Nat))
    (sid : StreamId) (off : Nat) :
    highestList (setOffset l sid off) sid = off := by
  induction l with
  | nil => simp [setOffset, highestList]
  | cons p rest ih =>
      obtain ⟨s, o⟩ := p
      by_cases h : s = sid
      · subst h
        simp [setOffset, highestList]
      · simp [setOffset, highestList, h]
        exact ih

private theorem highestList_setOffset_ne (l : List (StreamId × Nat))
    (sid sid' : StreamId) (off : Nat) (hne : sid' ≠ sid) :
    highestList (setOffset l sid off) sid' = highestList l sid' := by
  induction l with
  | nil =>
      have h : sid ≠ sid' := fun hh => hne hh.symm
      simp [setOffset, highestList, h]
  | cons p rest ih =>
      obtain ⟨s, o⟩ := p
      by_cases h : s = sid
      · subst h
        have h' : s ≠ sid' := fun hh => hne hh.symm
        simp [setOffset, highestList, h']
      · have hset : setOffset ((s, o) :: rest) sid off =
            (s, o) :: setOffset rest sid off := by
          simp [setOffset, h]
        rw [hset]
        by_cases hs' : s = sid'
        · simp [highestList, hs']
        · simp [highestList, hs']
          exact ih

private theorem mem_keys_setOffset_iff (l : List (StreamId × Nat))
    (sid x : StreamId) (off : Nat) :
    x ∈ (setOffset l sid off).map (fun p => p.1) ↔
      x ∈ l.map (fun p => p.1) ∨ x = sid := by
  induction l with
  | nil =>
      simp [setOffset]
  | cons p rest ih =>
      obtain ⟨s, o⟩ := p
      by_cases h : s = sid
      · subst h
        simp [setOffset, or_comm]
      · have hset : setOffset ((s, o) :: rest) sid off =
            (s, o) :: setOffset rest sid off := by
          simp [setOffset, h]
        rw [hset]
        simp only [List.map_cons, List.mem_cons, ih]
        constructor
        · intro hx
          rcases hx with hx | hx | hx
          · exact Or.inl (Or.inl hx)
          · exact Or.inl (Or.inr hx)
          · exact Or.inr hx
        · intro hx
          rcases hx with (hx | hx) | hx
          · exact Or.inl hx
          · exact Or.inr (Or.inl hx)
          · exact Or.inr (Or.inr hx)

private theorem nodup_keys_setOffset (l : List (StreamId × Nat))
    (sid : StreamId) (off : Nat)
    (h : (l.map (fun p => p.1)).Nodup) :
    ((setOffset l sid off).map (fun p => p.1)).Nodup := by
  induction l with
  | nil => simp [setOffset]
  | cons p rest ih =>
      obtain ⟨s, o⟩ := p
      by_cases hsid : s = sid
      · subst hsid
        have hset : setOffset ((s, o) :: rest) s off = (s, off) :: rest := by
          simp [setOffset]
        rw [hset]
        simpa using h
      · have hset : setOffset ((s, o) :: rest) sid off =
            (s, o) :: setOffset rest sid off := by
          simp [setOffset, hsid]
        rw [hset]
        simp only [List.map_cons, List.nodup_cons] at h ⊢
        refine ⟨?_, ih h.2⟩
        intro hmem
        have hmem' := (mem_keys_setOffset_iff rest sid s off).mp hmem
        rcases hmem' with hmem' | heq
        · exact h.1 hmem'
        · exact hsid heq

private theorem totalList_setOffset_add_highest (l : List (StreamId × Nat))
    (sid : StreamId) (off : Nat)
    (h : (l.map (fun p => p.1)).Nodup) :
    totalList (setOffset l sid off) + highestList l sid = totalList l + off := by
  induction l with
  | nil => simp [setOffset, totalList, highestList]
  | cons p rest ih =>
      obtain ⟨s, o⟩ := p
      simp only [List.map_cons, List.nodup_cons] at h
      by_cases hsid : s = sid
      · subst hsid
        have hset : setOffset ((s, o) :: rest) s off = (s, off) :: rest := by
          simp [setOffset]
        rw [hset]
        simp [totalList, highestList]
        omega
      · have hset : setOffset ((s, o) :: rest) sid off =
            (s, o) :: setOffset rest sid off := by
          simp [setOffset, hsid]
        rw [hset]
        have hih := ih h.2
        simp [totalList, highestList, hsid]
        omega

/-- An accepted `FlowTable.advance` preserves well-formedness, obeys the per-stream and
connection limits, charges only the positive increase in the stream's highest offset, and leaves
other streams untouched. -/
theorem advance_spec
    (t t' : FlowTable) (sid : StreamId) (newOffset streamLimit : Nat)
    (hwf : FlowTable.WellFormed t)
    (h : FlowTable.advance t sid newOffset streamLimit = .ok t') :
    FlowTable.WellFormed t'
      ∧ newOffset ≤ streamLimit
      ∧ FlowTable.highest t' sid = max (FlowTable.highest t sid) newOffset
      ∧ FlowTable.total t' =
          FlowTable.total t + (max (FlowTable.highest t sid) newOffset - FlowTable.highest t sid)
      ∧ FlowTable.total t' ≤ t'.maxData
      ∧ (∀ sid', sid' ≠ sid → FlowTable.highest t' sid' = FlowTable.highest t sid') := by
  unfold FlowTable.advance at h
  by_cases hlim : streamLimit < newOffset
  · simp [hlim] at h
  · have hle : newOffset ≤ streamLimit := Nat.le_of_not_lt hlim
    simp only [hlim, ite_false] at h
    by_cases hconn : t.maxData <
        t.total + (max (t.highest sid) newOffset - t.highest sid)
    · simp [hconn] at h
    · have htotal_le : t.total + (max (t.highest sid) newOffset - t.highest sid) ≤ t.maxData :=
        Nat.le_of_not_lt hconn
      simp only [hconn, ite_false] at h
      by_cases hzero : max (t.highest sid) newOffset - t.highest sid = 0
      · simp only [hzero, ite_true] at h
        injection h with heq
        subst t'
        have hmax_le : max (FlowTable.highest t sid) newOffset ≤ FlowTable.highest t sid :=
          Nat.sub_eq_zero_iff_le.mp hzero
        have hmax_eq : max (FlowTable.highest t sid) newOffset = FlowTable.highest t sid :=
          Nat.le_antisymm hmax_le (Nat.le_max_left _ _)
        refine ⟨hwf, hle, ?_, ?_, ?_, ?_⟩
        · rw [hmax_eq]
        · rw [hzero, Nat.add_zero]
        · rw [hzero, Nat.add_zero] at htotal_le
          simpa [FlowTable.total] using htotal_le
        · intro sid' _hne
          simp [FlowTable.highest]
      · simp only [hzero, ite_false] at h
        injection h with heq
        subst t'
        have hwf' : FlowTable.WellFormed
            { t with offsets := setOffset t.offsets sid (max (t.highest sid) newOffset) } := by
          unfold FlowTable.WellFormed
          exact nodup_keys_setOffset t.offsets sid (max (FlowTable.highest t sid) newOffset) hwf
        have hsum := totalList_setOffset_add_highest t.offsets sid
          (max (t.highest sid) newOffset) hwf
        have htot_eq : FlowTable.total
            { t with offsets := setOffset t.offsets sid (max (t.highest sid) newOffset) } =
            FlowTable.total t +
              (max (FlowTable.highest t sid) newOffset - FlowTable.highest t sid) := by
          have hcur_le_next : FlowTable.highest t sid ≤ max (FlowTable.highest t sid) newOffset :=
            Nat.le_max_left _ _
          have hcur_le_total : FlowTable.highest t sid ≤ FlowTable.total t :=
            highestList_le_totalList t.offsets sid
          simp only [FlowTable.total, FlowTable.highest] at hsum ⊢
          omega
        refine ⟨hwf', hle, ?_, htot_eq, ?_, ?_⟩
        · simp only [FlowTable.highest]
          exact highestList_setOffset_self t.offsets sid (max (FlowTable.highest t sid) newOffset)
        · rw [htot_eq]
          simpa [FlowTable.total] using htotal_le
        · intro sid' hne
          simp only [FlowTable.highest]
          exact highestList_setOffset_ne t.offsets sid sid'
            (max (FlowTable.highest t sid) newOffset) hne

private def advanceSummary (t : FlowTable) (sid : StreamId) (newOffset streamLimit : Nat) :
    Option (Nat × List (StreamId × Nat)) :=
  match FlowTable.advance t sid newOffset streamLimit with
  | .ok t' => some (FlowTable.total t', t'.offsets)
  | .error _ => none

private example : FlowTable.WellFormed { maxData := 1000, offsets := [] } := by
  decide

private example : advanceSummary { maxData := 1000, offsets := [] }
      ⟨0, by decide⟩ 100 100 = some (100, [(⟨0, by decide⟩, 100)]) := by
  decide

#print axioms FlowTable.advance_spec

end FlowTable

end Quic
