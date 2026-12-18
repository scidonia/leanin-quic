import Quic.Connection.Ids

set_option maxHeartbeats 1000000

/-!
# Connection-ID manager theorems

The `ConnectionIds` theorems state the sequence-uniqueness, non-reuse, active-routing,
terminal-retirement, stateless-reset token and refusal-preservation behavior of the pure
connection-ID manager in `Quic.Connection.Ids`.
-/

namespace Quic
namespace ConnectionIds

def TokenShapeOk (token : Option Bytes) : Prop :=
  ∀ t, token = some t → t.length = 16

def HasConnectionId (m : ConnectionIds) (cid : Bytes) : Prop :=
  ∃ e ∈ m.entries, e.connectionId = cid

def HasResetToken (m : ConnectionIds) (token : Bytes) : Prop :=
  ∃ e ∈ m.entries, e.statelessResetToken = some token

def TokenPreviouslyIssued (m : ConnectionIds) (token : Option Bytes) : Prop :=
  ∃ t, token = some t ∧ HasResetToken m t

/-- Structural invariant of a connection-ID manager: unique sequence numbers below
`nextSeq`, unique 1-20 byte connection IDs, shaped tokens on every entry, distinct issued
token values across active and retired entries, an active-entry count within the limit, and
`nextSeq` within the 62-bit sequence space. -/
def WellFormed (m : ConnectionIds) : Prop :=
  (m.entries.map (fun e => e.sequence)).Nodup
    ∧ (∀ e ∈ m.entries, e.sequence < m.nextSeq)
    ∧ (m.entries.map (fun e => e.connectionId)).Nodup
    ∧ (∀ e ∈ m.entries,
        1 ≤ e.connectionId.length
          ∧ e.connectionId.length ≤ 20
          ∧ TokenShapeOk e.statelessResetToken)
    ∧ (m.entries.filterMap (fun e => e.statelessResetToken)).Nodup
    ∧ activeCount m ≤ m.activeLimit
    ∧ m.nextSeq ≤ sequenceLimit

private theorem tokenShapeValid_eq_true_iff (token : Option Bytes) :
    tokenShapeValid token = true ↔ TokenShapeOk token := by
  cases token with
  | none =>
      constructor
      · intro _ t ht
        cases ht
      · intro _
        rfl
  | some tok =>
      constructor
      · intro h t ht
        injection ht with hEq
        subst hEq
        simpa [tokenShapeValid] using h
      · intro h
        have htok := h tok rfl
        simpa [tokenShapeValid, htok]

private theorem hasConnectionId_eq_true_iff (l : List ConnectionIdEntry) (cid : Bytes) :
    hasConnectionId l cid = true ↔ ∃ e ∈ l, e.connectionId = cid := by
  induction l with
  | nil => simp [hasConnectionId]
  | cons a rest ih =>
      by_cases h : a.connectionId = cid
      · subst h
        simp [hasConnectionId]
      · simp [hasConnectionId, h, ih]

private theorem hasConnectionId_eq_false_iff (l : List ConnectionIdEntry) (cid : Bytes) :
    hasConnectionId l cid = false ↔ ¬ ∃ e ∈ l, e.connectionId = cid := by
  constructor
  · intro hf hExists
    have ht := (hasConnectionId_eq_true_iff l cid).2 hExists
    rw [hf] at ht
    cases ht
  · intro hneg
    cases hb : hasConnectionId l cid with
    | false => rfl
    | true => exact absurd ((hasConnectionId_eq_true_iff l cid).1 hb) hneg

private theorem hasResetToken_eq_true_iff (l : List ConnectionIdEntry) (token : Bytes) :
    hasResetToken l token = true ↔ ∃ e ∈ l, e.statelessResetToken = some token := by
  induction l with
  | nil => simp [hasResetToken]
  | cons a rest ih =>
      cases ht : a.statelessResetToken with
      | none =>
          simp [hasResetToken, ht, ih]
      | some bound =>
          by_cases hb : bound = token
          · simp [hasResetToken, ht, hb]
          · simp [hasResetToken, ht, hb, ih]

private theorem hasResetToken_eq_false_iff (l : List ConnectionIdEntry) (token : Bytes) :
    hasResetToken l token = false ↔ ¬ ∃ e ∈ l, e.statelessResetToken = some token := by
  constructor
  · intro hf hExists
    have ht := (hasResetToken_eq_true_iff l token).2 hExists
    rw [hf] at ht
    cases ht
  · intro hneg
    cases hb : hasResetToken l token with
    | false => rfl
    | true => exact absurd ((hasResetToken_eq_true_iff l token).1 hb) hneg

private theorem tokenPreviouslyIssued_iff (m : ConnectionIds) (token : Option Bytes) :
    token.elim false (hasResetToken m.entries) = true ↔
      TokenPreviouslyIssued m token := by
  cases token with
  | none =>
      constructor
      · intro h
        cases h
      · intro h
        rcases h with ⟨t, ht, _⟩
        cases ht
  | some t =>
      constructor
      · intro h
        exact ⟨t, rfl, (hasResetToken_eq_true_iff m.entries t).1 h⟩
      · intro h
        rcases h with ⟨t', ht', hHas⟩
        injection ht' with hEq
        subst hEq
        exact (hasResetToken_eq_true_iff m.entries t).2 hHas

private theorem tokenPreviouslyIssued_false_iff (m : ConnectionIds) (token : Option Bytes) :
    token.elim false (hasResetToken m.entries) = false ↔
      ¬ TokenPreviouslyIssued m token := by
  constructor
  · intro hfalse hprev
    exact (Bool.eq_false_iff.mp hfalse) ((tokenPreviouslyIssued_iff m token).2 hprev)
  · intro hnot
    rw [Bool.eq_false_iff]
    intro hgt
    exact hnot ((tokenPreviouslyIssued_iff m token).1 hgt)

private theorem mem_filterMap_token_iff {l : List ConnectionIdEntry} {token : Bytes} :
    token ∈ l.filterMap (fun e => e.statelessResetToken) ↔
      ∃ e ∈ l, e.statelessResetToken = some token := by
  simp [List.mem_filterMap]

private theorem filterMap_append_token (l₁ l₂ : List ConnectionIdEntry) :
    (l₁ ++ l₂).filterMap (fun e => e.statelessResetToken) =
      l₁.filterMap (fun e => e.statelessResetToken) ++
        l₂.filterMap (fun e => e.statelessResetToken) := by
  induction l₁ with
  | nil => simp
  | cons a rest ih =>
      cases ht : a.statelessResetToken <;>
        simp [List.filterMap, ht, ih]

private theorem filterMap_single_primary_entry (sequence : Nat) (cid : Bytes)
    (token : Option Bytes) :
    ([{ sequence := sequence, connectionId := cid,
        statelessResetToken := token,
        status := ConnectionIdStatus.active }] : List ConnectionIdEntry).filterMap
        (fun e => e.statelessResetToken) =
      token.elim [] (fun t => [t]) := by
  cases token <;> simp [List.filterMap]

private theorem token_unique_of_filterMap_nodup {l : List ConnectionIdEntry}
    (hn : (l.filterMap (fun e => e.statelessResetToken)).Nodup)
    {e1 e2 : ConnectionIdEntry} (h1 : e1 ∈ l) (h2 : e2 ∈ l)
    {t : Bytes} (ht1 : e1.statelessResetToken = some t)
    (ht2 : e2.statelessResetToken = some t) : e1 = e2 := by
  induction l with
  | nil => cases h1
  | cons a rest ih =>
      rcases List.mem_cons.mp h1 with h1a | h1'
      · rcases List.mem_cons.mp h2 with h2a | h2'
        · rw [h1a, h2a]
        · rw [h1a] at ht1 ⊢
          exfalso
          have hmem : t ∈ rest.filterMap (fun e => e.statelessResetToken) := by
            rw [List.mem_filterMap]
            exact ⟨e2, h2', ht2⟩
          have hmap : (a :: rest).filterMap (fun e => e.statelessResetToken) =
              t :: rest.filterMap (fun e => e.statelessResetToken) := by
            simp [List.filterMap, ht1]
          rw [hmap, List.nodup_cons] at hn
          exact hn.1 hmem
      · rcases List.mem_cons.mp h2 with h2a | h2'
        · rw [h2a] at ht2 ⊢
          exfalso
          have hmem : t ∈ rest.filterMap (fun e => e.statelessResetToken) := by
            rw [List.mem_filterMap]
            exact ⟨e1, h1', ht1⟩
          have hmap : (a :: rest).filterMap (fun e => e.statelessResetToken) =
              t :: rest.filterMap (fun e => e.statelessResetToken) := by
            simp [List.filterMap, ht2]
          rw [hmap, List.nodup_cons] at hn
          exact hn.1 hmem
        · have htail : (rest.filterMap (fun e => e.statelessResetToken)).Nodup := by
            cases hta : a.statelessResetToken with
            | none =>
                have hmap : (a :: rest).filterMap (fun e => e.statelessResetToken) =
                    rest.filterMap (fun e => e.statelessResetToken) := by
                  simp [List.filterMap, hta]
                rw [hmap] at hn
                exact hn
            | some b =>
                have hmap : (a :: rest).filterMap (fun e => e.statelessResetToken) =
                    b :: rest.filterMap (fun e => e.statelessResetToken) := by
                  simp [List.filterMap, hta]
                rw [hmap, List.nodup_cons] at hn
                exact hn.2
          exact ih htail h1' h2'

private theorem findEntry_mem {l : List ConnectionIdEntry} {sequence : Nat}
    {e : ConnectionIdEntry} (h : findEntry l sequence = some e) :
    e ∈ l ∧ e.sequence = sequence := by
  induction l with
  | nil => simp [findEntry] at h
  | cons a rest ih =>
      simp only [findEntry] at h
      split at h
      · rename_i heq
        injection h with hEq
        subst hEq
        exact ⟨List.mem_cons_self .., heq⟩
      · rename_i _
        obtain ⟨hmem, hseq⟩ := ih h
        exact ⟨List.mem_cons_of_mem a hmem, hseq⟩

private theorem findEntry_isSome_iff {l : List ConnectionIdEntry} {sequence : Nat} :
    (∃ e, findEntry l sequence = some e) ↔ ∃ e ∈ l, e.sequence = sequence := by
  induction l with
  | nil => simp [findEntry]
  | cons a rest ih =>
      by_cases h : a.sequence = sequence
      · simp [findEntry, h]
      · simp [findEntry, h, ih]

private theorem findEntry_none_iff {l : List ConnectionIdEntry} {sequence : Nat} :
    findEntry l sequence = none ↔ ∀ e ∈ l, e.sequence ≠ sequence := by
  constructor
  · intro hnone e he heq
    have hex : ∃ x, findEntry l sequence = some x :=
      findEntry_isSome_iff.2 ⟨e, he, heq⟩
    rcases hex with ⟨x, hx⟩
    rw [hnone] at hx
    cases hx
  · intro hall
    cases hf : findEntry l sequence with
    | none => rfl
    | some x =>
        obtain ⟨hmem, hseq⟩ := findEntry_mem hf
        exact absurd hseq (hall x hmem)

private theorem eq_of_mem_of_map_nodup {α : Type} {f : ConnectionIdEntry → α}
    {l : List ConnectionIdEntry} (hn : (l.map f).Nodup)
    {a b : ConnectionIdEntry} (ha : a ∈ l) (hb : b ∈ l) (hf : f a = f b) : a = b := by
  induction l with
  | nil => cases ha
  | cons x rest ih =>
      rw [List.map_cons, List.nodup_cons] at hn
      obtain ⟨hnot, htail⟩ := hn
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exfalso
          exact hnot (List.mem_map.mpr ⟨b, hb', hf.symm⟩)
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exfalso
          exact hnot (List.mem_map.mpr ⟨a, ha', hf⟩)
        · exact ih htail ha' hb'

private theorem findEntry_eq_some_of_mem_nodup {l : List ConnectionIdEntry}
    {sequence : Nat} {e : ConnectionIdEntry}
    (hnodup : (l.map (fun e => e.sequence)).Nodup)
    (he : e ∈ l) (hseq : e.sequence = sequence) :
    findEntry l sequence = some e := by
  induction l with
  | nil => cases he
  | cons a rest ih =>
      rw [List.map_cons, List.nodup_cons] at hnodup
      obtain ⟨hnot, htail⟩ := hnodup
      rcases List.mem_cons.mp he with rfl | hmem
      · simp [findEntry, hseq]
      · have hne : a.sequence ≠ sequence := by
          intro hA
          apply hnot
          exact List.mem_map.mpr ⟨e, hmem, hseq.trans hA.symm⟩
        simpa [findEntry, hne] using ih htail hmem

private theorem mem_activeList_iff {l : List ConnectionIdEntry} {e : ConnectionIdEntry} :
    e ∈ activeList l ↔ e ∈ l ∧ e.status = ConnectionIdStatus.active := by
  induction l with
  | nil => simp [activeList]
  | cons a rest ih =>
      cases hs : a.status with
      | active =>
          have hdef : activeList (a :: rest) = a :: activeList rest := by
            simp [activeList, hs]
          rw [hdef]
          constructor
          · intro hmem
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact ⟨List.mem_cons_self .., hs⟩
            · obtain ⟨hmem, hst⟩ := ih.mp hrest
              exact ⟨List.mem_cons_of_mem a hmem, hst⟩
          · intro h
            obtain ⟨hmem, hst⟩ := h
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem a (ih.mpr ⟨hrest, hst⟩)
      | retired =>
          have hdef : activeList (a :: rest) = activeList rest := by
            simp [activeList, hs]
          rw [hdef, ih]
          constructor
          · intro h
            exact ⟨List.mem_cons_of_mem a h.1, h.2⟩
          · intro h
            obtain ⟨hmem, hst⟩ := h
            rcases List.mem_cons.mp hmem with rfl | hrest
            · rw [hs] at hst
              cases hst
            · exact ⟨hrest, hst⟩

private theorem activeList_append (a b : List ConnectionIdEntry) :
    activeList (a ++ b) = activeList a ++ activeList b := by
  induction a with
  | nil => simp [activeList]
  | cons e rest ih =>
      cases hs : e.status <;> simp [activeList, hs, ih]

private theorem nodup_map_activeList {l : List ConnectionIdEntry}
    (hn : (l.map (fun e => e.sequence)).Nodup) :
    ((activeList l).map (fun e => e.sequence)).Nodup := by
  induction l with
  | nil => simp [activeList]
  | cons a rest ih =>
      rw [List.map_cons, List.nodup_cons] at hn
      obtain ⟨hnot, htail⟩ := hn
      cases hs : a.status with
      | active =>
          have hact : (activeList (a :: rest)).map (fun e => e.sequence) =
              a.sequence :: (activeList rest).map (fun e => e.sequence) := by
            simp [activeList, hs]
          rw [hact, List.nodup_cons]
          constructor
          · intro hmem
            rcases List.mem_map.mp hmem with ⟨b, hb, hbseq⟩
            have hb' : b ∈ rest := (mem_activeList_iff.mp hb).1
            exact hnot (List.mem_map.mpr ⟨b, hb', hbseq⟩)
          · exact ih htail
      | retired =>
          have hact : activeList (a :: rest) = activeList rest := by
            simp [activeList, hs]
          rw [hact]
          exact ih htail

private theorem activeList_map_retire (l : List ConnectionIdEntry) (sequence : Nat) :
    activeList (l.map (fun e =>
      (if e.sequence = sequence then
        { e with status := ConnectionIdStatus.retired }
      else e))) = (activeList l).filter (fun e => e.sequence ≠ sequence) := by
  induction l with
  | nil => simp [activeList]
  | cons a rest ih =>
      cases hs : a.status with
      | active =>
          by_cases hseq : a.sequence = sequence
          · simp [List.map_cons, activeList, hs, hseq, ih]
          · simp [List.map_cons, activeList, hs, hseq, ih]
      | retired =>
          by_cases hseq : a.sequence = sequence
          · simp [List.map_cons, activeList, hs, hseq, ih]
          · simp [List.map_cons, activeList, hs, hseq, ih]

private theorem length_filter_eq_add_filter_ne (l : List ConnectionIdEntry) (sequence : Nat) :
    (l.filter (fun x => x.sequence = sequence)).length
      + (l.filter (fun x => x.sequence ≠ sequence)).length = l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      by_cases h : a.sequence = sequence
      · have h1 : (fun x : ConnectionIdEntry => decide (x.sequence = sequence)) a = true := by
          simp [h]
        have h2 : ¬ (fun x : ConnectionIdEntry => decide (x.sequence ≠ sequence)) a = true := by
          simp [h]
        rw [List.filter_cons, List.filter_cons]
        rw [if_pos h1, if_neg h2]
        simp only [List.length_cons]
        omega
      · have h1 : ¬ (fun x : ConnectionIdEntry => decide (x.sequence = sequence)) a = true := by
          simp [h]
        have h2 : (fun x : ConnectionIdEntry => decide (x.sequence ≠ sequence)) a = true := by
          simp [h]
        rw [List.filter_cons, List.filter_cons]
        rw [if_neg h1, if_pos h2]
        simp only [List.length_cons]
        omega

private theorem filter_eq_nil_of_forall {l : List ConnectionIdEntry} {sequence : Nat}
    (h : ∀ x ∈ l, x.sequence ≠ sequence) :
    l.filter (fun x => x.sequence = sequence) = [] := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      have ha : a.sequence ≠ sequence := h a (List.mem_cons_self ..)
      have htail : ∀ x ∈ rest, x.sequence ≠ sequence :=
        fun x hx => h x (List.mem_cons_of_mem a hx)
      simp [ha, ih htail]

private theorem length_filter_eq_one_of_mem_nodup {l : List ConnectionIdEntry}
    {sequence : Nat} {e : ConnectionIdEntry}
    (hnodup : (l.map (fun x => x.sequence)).Nodup)
    (he : e ∈ l) (hseq : e.sequence = sequence) :
    (l.filter (fun x => x.sequence = sequence)).length = 1 := by
  induction l with
  | nil => cases he
  | cons a rest ih =>
      rw [List.map_cons, List.nodup_cons] at hnodup
      obtain ⟨hnot, htail⟩ := hnodup
      by_cases ha : a.sequence = sequence
      · have hae : a = e := by
          rcases List.mem_cons.mp he with rfl | hmem
          · rfl
          · exfalso
            apply hnot
            exact List.mem_map.mpr ⟨e, hmem, by rw [hseq, ha]⟩
        subst hae
        have hrestNo : ∀ x ∈ rest, x.sequence ≠ sequence := by
          intro x hx hxseq
          apply hnot
          exact List.mem_map.mpr ⟨x, hx, by rw [hxseq, ha]⟩
        have hnil := filter_eq_nil_of_forall hrestNo
        simp [ha, hnil]
      · have hmem : e ∈ rest := by
          rcases List.mem_cons.mp he with hEq | hmem
          · subst hEq
            exact absurd hseq ha
          · exact hmem
        have hih := ih htail hmem
        simp [ha, hih]

private theorem retireEntry_eq_map (l : List ConnectionIdEntry) (sequence : Nat)
    (hn : (l.map (fun e => e.sequence)).Nodup) :
    retireEntry l sequence =
      l.map (fun e =>
        if e.sequence = sequence then
          { e with status := ConnectionIdStatus.retired }
        else e) := by
  induction l with
  | nil => simp [retireEntry]
  | cons a rest ih =>
      rw [List.map_cons, List.nodup_cons] at hn
      obtain ⟨hnot, htail⟩ := hn
      by_cases hseq : a.sequence = sequence
      · have hrest : ∀ e ∈ rest, e.sequence ≠ sequence := by
          intro e he heq
          apply hnot
          exact List.mem_map.mpr ⟨e, he, heq.trans hseq.symm⟩
        have hmapRest : rest.map (fun e =>
            if e.sequence = sequence then
              { e with status := ConnectionIdStatus.retired }
            else e) = rest := by
          clear htail ih hnot hseq
          induction rest with
          | nil => rfl
          | cons b bs ihb =>
              have hb : b.sequence ≠ sequence := hrest b (List.mem_cons_self ..)
              have hbs : ∀ e ∈ bs, e.sequence ≠ sequence :=
                fun e he => hrest e (List.mem_cons_of_mem b he)
              simp [List.map_cons, hb, ihb hbs]
        simp [retireEntry, List.map_cons, hseq, hmapRest]
      · simp [retireEntry, List.map_cons, hseq, ih htail]

private theorem routeList_some_mem {l : List ConnectionIdEntry} {cid : Bytes}
    {e : ConnectionIdEntry} (h : routeList l cid = some e) :
    e ∈ l ∧ e.status = ConnectionIdStatus.active ∧ e.connectionId = cid := by
  induction l with
  | nil => simp [routeList] at h
  | cons a rest ih =>
      cases hs : a.status with
      | active =>
          simp only [routeList, hs] at h
          by_cases hcid : a.connectionId = cid
          · simp [hcid] at h
            cases h
            exact ⟨List.mem_cons_self .., hs, hcid⟩
          · simp [hcid] at h
            obtain ⟨hmem, hst, hc⟩ := ih h
            exact ⟨List.mem_cons_of_mem a hmem, hst, hc⟩
      | retired =>
          simp only [routeList, hs] at h
          obtain ⟨hmem, hst, hc⟩ := ih h
          exact ⟨List.mem_cons_of_mem a hmem, hst, hc⟩

private theorem routeList_none_iff {l : List ConnectionIdEntry} {cid : Bytes} :
    routeList l cid = none ↔
      ∀ e ∈ l, e.connectionId = cid → e.status = ConnectionIdStatus.retired := by
  induction l with
  | nil => simp [routeList]
  | cons a rest ih =>
      cases hs : a.status with
      | active =>
          simp only [routeList, hs]
          by_cases hcid : a.connectionId = cid
          · simp [hcid, hs]
          · simp [hcid, ih]
      | retired =>
          simp only [routeList, hs]
          simp [ih, hs]

private theorem routeList_active_mem {l : List ConnectionIdEntry}
    (hnodup : (l.map (fun e => e.connectionId)).Nodup)
    {e : ConnectionIdEntry} (he : e ∈ l) (hst : e.status = ConnectionIdStatus.active) :
    routeList l e.connectionId = some e := by
  induction l with
  | nil => cases he
  | cons a rest ih =>
      rw [List.map_cons, List.nodup_cons] at hnodup
      obtain ⟨hnot, htail⟩ := hnodup
      rcases List.mem_cons.mp he with rfl | hmem
      · simp [routeList, hst]
      · have hcidNe : a.connectionId ≠ e.connectionId := by
          intro heq
          apply hnot
          exact List.mem_map.mpr ⟨e, hmem, heq.symm⟩
        cases hs : a.status with
        | active =>
            simp [routeList, hs, hcidNe, ih htail hmem]
        | retired =>
            simp [routeList, hs, ih htail hmem]

private theorem lookupResetTokenList_some {l : List ConnectionIdEntry} {token : Bytes}
    {e : ConnectionIdEntry} (h : lookupResetTokenList l token = some e) :
    e ∈ l ∧ e.status = ConnectionIdStatus.active
      ∧ e.statelessResetToken = some token := by
  induction l with
  | nil => simp [lookupResetTokenList] at h
  | cons a rest ih =>
      cases hs : a.status with
      | active =>
          cases ht : a.statelessResetToken with
          | none =>
              simp only [lookupResetTokenList, hs, ht] at h
              obtain ⟨hmem, hst, htok⟩ := ih h
              exact ⟨List.mem_cons_of_mem a hmem, hst, htok⟩
          | some bound =>
              simp only [lookupResetTokenList, hs, ht] at h
              by_cases hb : bound = token
              · simp [hb] at h
                cases h
                exact ⟨List.mem_cons_self .., hs, by rw [ht, hb]⟩
              · simp [hb] at h
                obtain ⟨hmem, hst, htok⟩ := ih h
                exact ⟨List.mem_cons_of_mem a hmem, hst, htok⟩
      | retired =>
          cases ht : a.statelessResetToken with
          | none =>
              simp only [lookupResetTokenList, hs, ht] at h
              have hih := ih h
              exact ⟨List.mem_cons_of_mem a hih.1, hih.2.1, hih.2.2⟩
          | some val =>
              simp only [lookupResetTokenList, hs, ht] at h
              have hih := ih h
              exact ⟨List.mem_cons_of_mem a hih.1, hih.2.1, hih.2.2⟩

private theorem lookupResetTokenList_none_iff {l : List ConnectionIdEntry} {token : Bytes} :
    lookupResetTokenList l token = none ↔
      ∀ e ∈ l, e.status = ConnectionIdStatus.active →
        e.statelessResetToken ≠ some token := by
  induction l with
  | nil => simp [lookupResetTokenList]
  | cons a rest ih =>
      cases hs : a.status with
      | active =>
          cases ht : a.statelessResetToken with
          | none =>
              simp [lookupResetTokenList, hs, ht, ih]
          | some bound =>
              by_cases hb : bound = token
              · simp [lookupResetTokenList, hs, ht, hb]
              · simp [lookupResetTokenList, hs, ht, hb, ih]
      | retired =>
          cases ht : a.statelessResetToken <;>
            simp [lookupResetTokenList, hs, ht, ih]

private theorem map_retire_sequence (l : List ConnectionIdEntry) (sequence : Nat) :
    (l.map (fun e =>
      if e.sequence = sequence then
        { e with status := ConnectionIdStatus.retired }
      else e)).map (fun e => e.sequence) = l.map (fun e => e.sequence) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      by_cases h : a.sequence = sequence <;>
        simp [List.map_cons, h, ih]

private theorem map_retire_connectionId (l : List ConnectionIdEntry) (sequence : Nat) :
    (l.map (fun e =>
      if e.sequence = sequence then
        { e with status := ConnectionIdStatus.retired }
      else e)).map (fun e => e.connectionId) = l.map (fun e => e.connectionId) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      by_cases h : a.sequence = sequence <;>
        simp [List.map_cons, h, ih]

private theorem filterMap_token_map_retire (l : List ConnectionIdEntry) (sequence : Nat) :
    (l.map (fun e =>
      if e.sequence = sequence then
        { e with status := ConnectionIdStatus.retired }
      else e)).filterMap (fun e => e.statelessResetToken) =
    l.filterMap (fun e => e.statelessResetToken) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      by_cases h : a.sequence = sequence <;>
        cases ht : a.statelessResetToken <;>
          simp [List.map_cons, List.filterMap, h, ht, ih]

private theorem status_retired_of_mem_retireMap {l : List ConnectionIdEntry}
    {sequence : Nat} {x : ConnectionIdEntry}
    (hx : x ∈ l.map (fun e =>
      if e.sequence = sequence then
        { e with status := ConnectionIdStatus.retired }
      else e))
    (hseq : x.sequence = sequence) :
    x.status = ConnectionIdStatus.retired := by
  rcases List.mem_map.mp hx with ⟨e, _, hfx⟩
  by_cases heq : e.sequence = sequence
  · have hxval : x = { e with status := ConnectionIdStatus.retired } := by
      rw [← hfx]
      simp [heq]
    rw [hxval]
  · have hxval : x = e := by
      rw [← hfx]
      simp [heq]
    rw [hxval] at hseq
    exact absurd hseq heq

private theorem connectionId_of_mem_retireMap {l : List ConnectionIdEntry}
    {sequence : Nat} {x : ConnectionIdEntry}
    (hx : x ∈ l.map (fun e =>
      if e.sequence = sequence then
        { e with status := ConnectionIdStatus.retired }
      else e)) :
    ∃ e ∈ l, e.connectionId = x.connectionId ∧ x.sequence = e.sequence ∧
      (x.status = e.status ∨ x.sequence = sequence) := by
  rcases List.mem_map.mp hx with ⟨e, he, hfx⟩
  refine ⟨e, he, ?_, ?_, ?_⟩
  · rw [← hfx]
    by_cases heq : e.sequence = sequence <;> simp [heq]
  · rw [← hfx]
    by_cases heq : e.sequence = sequence <;> simp [heq]
  · by_cases heq : e.sequence = sequence
    · right; rw [← hfx]; simp [heq]
    · left; rw [← hfx]; simp [heq]

private theorem nodup_append_single {α : Type} (l : List α) (x : α) :
    (l ++ [x]).Nodup ↔ l.Nodup ∧ x ∉ l := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      constructor
      · intro h
        rw [List.cons_append, List.nodup_cons] at h
        obtain ⟨hnot, hrest⟩ := h
        rw [ih] at hrest
        obtain ⟨hnodupRest, hxnot⟩ := hrest
        rw [List.mem_append, List.mem_singleton, not_or] at hnot
        refine ⟨?_, ?_⟩
        · rw [List.nodup_cons]
          exact ⟨hnot.1, hnodupRest⟩
        · intro hmem
          rw [List.mem_cons] at hmem
          rcases hmem with hxa | hxr
          · exact hnot.2 hxa.symm
          · exact hxnot hxr
      · rintro ⟨hnodup, hxnot⟩
        rw [List.cons_append, List.nodup_cons]
        obtain ⟨haNotRest, hnodupRest⟩ := List.nodup_cons.mp hnodup
        refine ⟨?_, ?_⟩
        · rw [List.mem_append, List.mem_singleton, not_or]
          refine ⟨haNotRest, ?_⟩
          intro hax
          apply hxnot
          rw [hax]
          exact List.mem_cons_self ..
        · rw [ih]
          exact ⟨hnodupRest, fun hxr => hxnot (List.mem_cons_of_mem a hxr)⟩

private theorem nodup_append_option_token (l : List Bytes) (token : Option Bytes)
    (hn : l.Nodup) (hnot : ∀ t, token = some t → t ∉ l) :
    (l ++ token.elim [] (fun t => [t])).Nodup := by
  cases token with
  | none => simpa using hn
  | some t =>
      show (l ++ [t]).Nodup
      rw [nodup_append_single]
      exact ⟨hn, hnot t rfl⟩

private theorem tokenShapeOk_none : TokenShapeOk none := by
  intro t ht
  cases ht

private theorem tokenShapeOk_some_of_length {t : Bytes} (h : t.length = 16) :
    TokenShapeOk (some t) := by
  intro x hx
  injection hx with hEq
  subst hEq
  exact h

theorem issue_spec
    (m m' : ConnectionIds) (cid : Bytes) (token : Option Bytes) (seq : Nat)
    (hwf : WellFormed m)
    (h : ConnectionIds.issue m cid token = .ok (seq, m')) :
    seq = m.nextSeq
      ∧ m'.nextSeq = m.nextSeq + 1
      ∧ m'.activeLimit = m.activeLimit
      ∧ m'.entries = m.entries ++
          [{ sequence := m.nextSeq, connectionId := cid,
             statelessResetToken := token, status := ConnectionIdStatus.active }]
      ∧ ¬ HasConnectionId m cid
      ∧ ¬ TokenPreviouslyIssued m token
      ∧ (∀ e ∈ m.entries, e.sequence < seq)
      ∧ TokenShapeOk token
      ∧ ConnectionIds.nextSequence m' = seq + 1
      ∧ ConnectionIds.activeCount m' = ConnectionIds.activeCount m + 1
      ∧ WellFormed m' := by
  obtain ⟨hseqNodup, hseqLt, hcidNodup, hentryProps, htokenNodup,
    hactiveLe, hnextLe⟩ := hwf
  unfold ConnectionIds.issue at h
  by_cases h0 : cid.length = 0
  · simp [h0] at h
  · by_cases h20 : cid.length > 20
    · simp [h20] at h
    · have hbad : (cid.length = 0 || cid.length > 20) = false := by simp [h0, h20]
      rw [hbad] at h
      simp only [Bool.false_eq_true, if_false] at h
      cases ht : tokenShapeValid token with
      | false =>
          have hneg : (!tokenShapeValid token) = true := by simp [ht]
          rw [hneg] at h
          simp at h
      | true =>
          have hneg : (!tokenShapeValid token) = false := by simp [ht]
          rw [hneg] at h
          simp only [Bool.false_eq_true, if_false] at h
          cases hcid : hasConnectionId m.entries cid with
          | true =>
              rw [hcid] at h
              simp at h
          | false =>
              rw [hcid] at h
              simp only [Bool.false_eq_true, if_false] at h
              by_cases hprev : TokenPreviouslyIssued m token
              · have hguardTrue := (tokenPreviouslyIssued_iff m token).2 hprev
                rw [if_pos hguardTrue] at h
                simp at h
              · have hguardFalse :=
                  (tokenPreviouslyIssued_false_iff m token).2 hprev
                rw [if_neg (Bool.eq_false_iff.mp hguardFalse)] at h
                by_cases hlim : m.activeLimit ≤ ConnectionIds.activeCount m
                · simp [hlim] at h
                · rw [if_neg hlim] at h
                  by_cases hexh : ConnectionIds.sequenceLimit ≤ m.nextSeq
                  · simp [hexh] at h
                  · rw [if_neg hexh] at h
                    injection h with hpair
                    injection hpair with hseqEq hm'
                    have hseq : seq = m.nextSeq := hseqEq.symm
                    have hm'state : m' = { m with
                        nextSeq := m.nextSeq + 1
                        entries := m.entries ++
                          [{ sequence := m.nextSeq, connectionId := cid,
                             statelessResetToken := token,
                             status := ConnectionIdStatus.active }] } := hm'.symm
                    have hnoHas : ¬ HasConnectionId m cid :=
                      (hasConnectionId_eq_false_iff m.entries cid).1 hcid
                    have hnoTokPrev : ¬ TokenPreviouslyIssued m token := hprev
                    have htok : TokenShapeOk token :=
                      (tokenShapeValid_eq_true_iff token).1 ht
                    have hle20 : cid.length ≤ 20 := Nat.le_of_not_gt h20
                    have hge1 : 1 ≤ cid.length := by omega
                    have hactiveNext : m.nextSeq + 1 ≤ ConnectionIds.sequenceLimit := by
                      have : m.nextSeq < ConnectionIds.sequenceLimit :=
                        Nat.lt_of_not_ge hexh
                      omega
                    have hactiveLt : ConnectionIds.activeCount m < m.activeLimit :=
                      Nat.lt_of_not_ge hlim
                    have hactiveCountEq : ConnectionIds.activeCount m' =
                        ConnectionIds.activeCount m + 1 := by
                      rw [hm'state]
                      simp [ConnectionIds.activeCount, activeList_append, activeList,
                        ConnectionIdStatus.active]
                    have hnotSeq : m.nextSeq ∉ m.entries.map (fun e => e.sequence) := by
                      intro hmem
                      rcases List.mem_map.mp hmem with ⟨e, he, hEq⟩
                      have hlt := hseqLt e he
                      omega
                    have hnotCid : cid ∉ m.entries.map (fun e => e.connectionId) := by
                      intro hmem
                      rcases List.mem_map.mp hmem with ⟨e, he, hEq⟩
                      exact hnoHas ⟨e, he, hEq⟩
                    have hdistinct : ((m.entries ++
                        ([{ sequence := m.nextSeq, connectionId := cid,
                            statelessResetToken := token,
                            status := ConnectionIdStatus.active }] :
                              List ConnectionIdEntry)).filterMap
                            (fun e => e.statelessResetToken)).Nodup := by
                      rw [filterMap_append_token, filterMap_single_primary_entry]
                      refine nodup_append_option_token _ token htokenNodup ?_
                      intro t htEq hmem
                      rcases mem_filterMap_token_iff.1 hmem with ⟨e, he, htokE⟩
                      exact hnoTokPrev ⟨t, htEq, e, he, htokE⟩
                    refine ⟨hseq, ?_, ?_, ?_, hnoHas, hnoTokPrev, ?_, htok,
                      ?_, hactiveCountEq, ?_⟩
                    · rw [hm'state]
                    · rw [hm'state]
                    · rw [hm'state]
                    · intro e he
                      have hlt := hseqLt e he
                      rw [hseq]
                      exact hlt
                    · rw [hm'state]
                      simp [ConnectionIds.nextSequence, hseq]
                    · rw [hm'state]
                      refine ⟨?_, ?_, ?_, ?_, hdistinct, ?_, ?_⟩
                      · rw [List.map_append]
                        simp only [List.map_cons, List.map_nil]
                        rw [nodup_append_single]
                        exact ⟨hseqNodup, hnotSeq⟩
                      · intro e he
                        simp only [List.mem_append, List.mem_singleton] at he
                        rcases he with he | rfl
                        · have hlt := hseqLt e he
                          change e.sequence < m.nextSeq + 1
                          omega
                        · simp
                      · rw [List.map_append]
                        simp only [List.map_cons, List.map_nil]
                        rw [nodup_append_single]
                        exact ⟨hcidNodup, hnotCid⟩
                      · intro e he
                        simp only [List.mem_append, List.mem_singleton] at he
                        rcases he with he | rfl
                        · exact hentryProps e he
                        · exact ⟨hge1, hle20, htok⟩
                      · simp only [ConnectionIds.activeCount] at hactiveLt
                        simp [ConnectionIds.activeCount, activeList_append, activeList,
                          ConnectionIdStatus.active]
                        omega
                      · exact hactiveNext

theorem issue_error_cases
    (m : ConnectionIds) (cid : Bytes) (token : Option Bytes) :
    (ConnectionIds.issue m cid token = .error .invalidCidLength ↔
        cid.length = 0 ∨ cid.length > 20)
      ∧ (ConnectionIds.issue m cid token = .error .invalidTokenLength ↔
          cid.length ≠ 0 ∧ cid.length ≤ 20 ∧ ¬ TokenShapeOk token)
      ∧ (ConnectionIds.issue m cid token = .error .duplicateConnectionId ↔
          cid.length ≠ 0 ∧ cid.length ≤ 20
            ∧ TokenShapeOk token
            ∧ HasConnectionId m cid)
      ∧ (ConnectionIds.issue m cid token = .error .duplicateStatelessResetToken ↔
          cid.length ≠ 0 ∧ cid.length ≤ 20
            ∧ TokenShapeOk token
            ∧ ¬ HasConnectionId m cid
            ∧ TokenPreviouslyIssued m token)
      ∧ (ConnectionIds.issue m cid token = .error .activeLimitExceeded ↔
          cid.length ≠ 0 ∧ cid.length ≤ 20
            ∧ TokenShapeOk token
            ∧ ¬ HasConnectionId m cid
            ∧ ¬ TokenPreviouslyIssued m token
            ∧ m.activeLimit ≤ ConnectionIds.activeCount m)
      ∧ (ConnectionIds.issue m cid token = .error .sequenceExhausted ↔
          cid.length ≠ 0 ∧ cid.length ≤ 20
            ∧ TokenShapeOk token
            ∧ ¬ HasConnectionId m cid
            ∧ ¬ TokenPreviouslyIssued m token
            ∧ ¬ (m.activeLimit ≤ ConnectionIds.activeCount m)
            ∧ ConnectionIds.sequenceLimit ≤ m.nextSeq) := by
  by_cases h0 : cid.length = 0
  · simp [ConnectionIds.issue, h0]
  · by_cases h20 : cid.length > 20
    · have hleFalse : ¬ cid.length ≤ 20 := by omega
      simp [ConnectionIds.issue, h0, h20, hleFalse]
    · have hle20 : cid.length ≤ 20 := Nat.le_of_not_gt h20
      have hlenGood : cid.length ≠ 0 ∧ cid.length ≤ 20 := ⟨h0, hle20⟩
      cases ht : tokenShapeValid token with
      | false =>
          have htokNot : ¬ TokenShapeOk token := by
            rw [← tokenShapeValid_eq_true_iff]
            simp [ht]
          have htokIff : TokenShapeOk token ↔ False := by
            constructor
            · intro h
              exact htokNot h
            · intro h
              cases h
          have hIssue : ConnectionIds.issue m cid token =
              .error .invalidTokenLength := by
            simp [ConnectionIds.issue, h0, h20, ht]
          rw [hIssue]
          simp [h0, h20, hle20, htokIff]
      | true =>
          have htok : TokenShapeOk token := (tokenShapeValid_eq_true_iff token).1 ht
          cases hcid : hasConnectionId m.entries cid with
          | true =>
              have hHas : HasConnectionId m cid :=
                (hasConnectionId_eq_true_iff m.entries cid).1 hcid
              simp [ConnectionIds.issue, h0, h20, ht, hcid, htok, hHas, hlenGood]
          | false =>
              have hNoHas : ¬ HasConnectionId m cid :=
                (hasConnectionId_eq_false_iff m.entries cid).1 hcid
              by_cases hprev : TokenPreviouslyIssued m token
              · have hguardTrue := (tokenPreviouslyIssued_iff m token).2 hprev
                have hIssue : ConnectionIds.issue m cid token =
                    .error .duplicateStatelessResetToken := by
                  simp [ConnectionIds.issue, h0, h20, ht, hcid, hguardTrue]
                rw [hIssue]
                simp [h0, h20, hle20, htok, hNoHas, hprev]
              · have hguardFalse :=
                  (tokenPreviouslyIssued_false_iff m token).2 hprev
                by_cases hlim : m.activeLimit ≤ ConnectionIds.activeCount m
                · have hIssue : ConnectionIds.issue m cid token =
                      .error .activeLimitExceeded := by
                    simp [ConnectionIds.issue, h0, h20, ht, hcid, hguardFalse,
                      hlim]
                  rw [hIssue]
                  simp [h0, h20, hle20, htok, hNoHas, hprev, hlim, hlenGood]
                · by_cases hexh : ConnectionIds.sequenceLimit ≤ m.nextSeq
                  · have hIssue : ConnectionIds.issue m cid token =
                        .error .sequenceExhausted := by
                      simp [ConnectionIds.issue, h0, h20, ht, hcid, hguardFalse,
                        hlim, hexh]
                    rw [hIssue]
                    simp [h0, h20, hle20, htok, hNoHas, hprev, hlim, hexh,
                      hlenGood]
                  · simp [ConnectionIds.issue, h0, h20, ht, hcid, hguardFalse,
                      htok, hNoHas, hprev, hlim, hexh, hlenGood]

theorem retire_spec
    (m m' : ConnectionIds) (sequence : Nat)
    (hwf : WellFormed m)
    (h : ConnectionIds.retire m sequence = .ok m') :
    m'.nextSeq = m.nextSeq
      ∧ m'.activeLimit = m.activeLimit
      ∧ m'.entries =
          m.entries.map (fun e =>
            if e.sequence = sequence then
              { e with status := ConnectionIdStatus.retired }
            else e)
      ∧ WellFormed m'
      ∧ (∀ t : Bytes, HasResetToken m' t ↔ HasResetToken m t)
      ∧ ConnectionIds.isRetired m' sequence = true
      ∧ ConnectionIds.resetTokenOf m' sequence = none
      ∧ (∀ t e, ConnectionIds.lookupResetToken m' t = some e →
          e.sequence ≠ sequence)
      ∧ ConnectionIds.activeCount m' + 1 = ConnectionIds.activeCount m
      ∧ ConnectionIds.retire m' sequence = .error .alreadyRetired
      ∧ (∀ e ∈ m.entries, e.sequence = sequence →
          ConnectionIds.route m' e.connectionId = none) := by
  obtain ⟨hseqNodup, hseqLt, hcidNodup, hentryProps, htokenNodup,
    hactiveLe, hnextLe⟩ := hwf
  unfold ConnectionIds.retire at h
  cases hf : findEntry m.entries sequence with
  | none => simp [hf] at h
  | some e0 =>
      cases hs0 : e0.status with
      | retired => simp [hf, hs0] at h
      | active =>
          simp only [hf, hs0, Except.ok.injEq] at h
          have hm'state : m' = { m with entries := retireEntry m.entries sequence } := h.symm
          obtain ⟨he0mem, he0seq⟩ := findEntry_mem hf
          have hmapEq : retireEntry m.entries sequence =
              m.entries.map (fun e =>
                if e.sequence = sequence then
                  { e with status := ConnectionIdStatus.retired }
                else e) := retireEntry_eq_map m.entries sequence hseqNodup
          have hEntries : m'.entries =
              m.entries.map (fun e =>
                if e.sequence = sequence then
                  { e with status := ConnectionIdStatus.retired }
                else e) := by
            rw [hm'state]
            exact hmapEq
          have hnext : m'.nextSeq = m.nextSeq := by rw [hm'state]
          have hlimit : m'.activeLimit = m.activeLimit := by rw [hm'state]
          have hmapped : ∀ e ∈ m.entries, e.sequence = sequence → e = e0 := by
            intro e he hseq
            exact eq_of_mem_of_map_nodup hseqNodup he he0mem (by rw [hseq, he0seq])
          have hnodupMappedSeq : ((m.entries.map (fun e =>
                if e.sequence = sequence then
                  { e with status := ConnectionIdStatus.retired }
                else e)).map (fun e => e.sequence)).Nodup := by
            rw [map_retire_sequence]
            exact hseqNodup
          have hnodupMappedCid : ((m.entries.map (fun e =>
                if e.sequence = sequence then
                  { e with status := ConnectionIdStatus.retired }
                else e)).map (fun e => e.connectionId)).Nodup := by
            rw [map_retire_connectionId]
            exact hcidNodup
          let e0' : ConnectionIdEntry :=
            if e0.sequence = sequence then
              { e0 with status := ConnectionIdStatus.retired }
            else e0
          have he0'eq : e0' = { e0 with status := ConnectionIdStatus.retired } := by
            simp [e0', he0seq]
          have he0'_mem : e0' ∈ m.entries.map (fun e =>
                if e.sequence = sequence then
                  { e with status := ConnectionIdStatus.retired }
                else e) := by
            apply List.mem_map.mpr
            refine ⟨e0, he0mem, ?_⟩
            rw [if_pos he0seq]
            exact he0'eq.symm
          have he0'_seq : e0'.sequence = sequence := by
            rw [he0'eq]
            exact he0seq
          have hfind' : findEntry m'.entries sequence = some e0' := by
            rw [hEntries]
            exact findEntry_eq_some_of_mem_nodup hnodupMappedSeq he0'_mem he0'_seq
          have he0'_retired : e0'.status = ConnectionIdStatus.retired := by
            rw [he0'eq]
          have hactiveCount : ConnectionIds.activeCount m' + 1 =
              ConnectionIds.activeCount m := by
            have hfil1 : ((activeList m.entries).filter
                (fun x => x.sequence = sequence)).length = 1 := by
              exact length_filter_eq_one_of_mem_nodup
                (nodup_map_activeList hseqNodup)
                (by rw [mem_activeList_iff]; exact ⟨he0mem, hs0⟩)
                he0seq
            have hlen := length_filter_eq_add_filter_ne (activeList m.entries) sequence
            have hcount : ConnectionIds.activeCount m' =
                ((activeList m.entries).filter
                  (fun x => x.sequence ≠ sequence)).length := by
              rw [hm'state]
              simp only [ConnectionIds.activeCount]
              rw [hmapEq]
              rw [activeList_map_retire]
            rw [hcount]
            simp only [ConnectionIds.activeCount]
            omega
          have hwf' : WellFormed m' := by
            rw [hm'state]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hmapEq, map_retire_sequence]
              exact hseqNodup
            · intro e he
              rw [hmapEq] at he
              rcases List.mem_map.mp he with ⟨orig, horig, hfe⟩
              have hseqSame : e.sequence = orig.sequence := by
                rw [← hfe]
                by_cases hcase : orig.sequence = sequence <;> simp [hcase]
              rw [hseqSame]
              exact hseqLt orig horig
            · rw [hmapEq, map_retire_connectionId]
              exact hcidNodup
            · intro e he
              rw [hmapEq] at he
              rcases List.mem_map.mp he with ⟨orig, horig, hfe⟩
              have hcidsame : e.connectionId = orig.connectionId := by
                rw [← hfe]
                by_cases hcase : orig.sequence = sequence <;> simp [hcase]
              have htoksame : e.statelessResetToken = orig.statelessResetToken := by
                rw [← hfe]
                by_cases hcase : orig.sequence = sequence <;> simp [hcase]
              obtain ⟨h1, h2, htok⟩ := hentryProps orig horig
              refine ⟨?_, ?_, ?_⟩
              · rw [hcidsame]; exact h1
              · rw [hcidsame]; exact h2
              · rw [htoksame]; exact htok
            · rw [hmapEq]
              rw [show (m.entries.map (fun e =>
                    if e.sequence = sequence then
                      { e with status := ConnectionIdStatus.retired }
                    else e)).filterMap (fun e => e.statelessResetToken) =
                  m.entries.filterMap (fun e => e.statelessResetToken) from
                filterMap_token_map_retire m.entries sequence]
              exact htokenNodup
            · have hactiveRec : ConnectionIds.activeCount
                  { m with entries := retireEntry m.entries sequence } + 1 =
                    ConnectionIds.activeCount m := by
                rw [← hm'state]
                exact hactiveCount
              change ConnectionIds.activeCount
                  { m with entries := retireEntry m.entries sequence } ≤ m.activeLimit
              omega
            · change m.nextSeq ≤ ConnectionIds.sequenceLimit
              exact hnextLe
          have hHist : ∀ t : Bytes, HasResetToken m' t ↔ HasResetToken m t := by
            intro t
            unfold HasResetToken
            rw [hEntries]
            rw [← mem_filterMap_token_iff (l := m.entries.map (fun e =>
                  if e.sequence = sequence then
                    { e with status := ConnectionIdStatus.retired }
                  else e)) (token := t)]
            rw [← mem_filterMap_token_iff (l := m.entries) (token := t)]
            rw [filterMap_token_map_retire m.entries sequence]
          have hisRetired : ConnectionIds.isRetired m' sequence = true := by
            simp [ConnectionIds.isRetired, hfind', he0'_retired]
          have hresetNone : ConnectionIds.resetTokenOf m' sequence = none := by
            simp [ConnectionIds.resetTokenOf, hfind', he0'_retired]
          have hlookupNe : ∀ t e, ConnectionIds.lookupResetToken m' t = some e →
              e.sequence ≠ sequence := by
            intro t e htHeq
            have hsome := lookupResetTokenList_some (by
              simpa [ConnectionIds.lookupResetToken, hEntries] using htHeq)
            obtain ⟨hmem, hst, _⟩ := hsome
            intro hseq
            have hret := status_retired_of_mem_retireMap hmem hseq
            rw [hst] at hret
            cases hret
          have hretireAgain : ConnectionIds.retire m' sequence = .error .alreadyRetired := by
            simp [ConnectionIds.retire, hfind', he0'_retired]
          have hrouteNone : ∀ e ∈ m.entries, e.sequence = sequence →
              ConnectionIds.route m' e.connectionId = none := by
            intro e he hseq
            have heeq : e = e0 := hmapped e he hseq
            unfold ConnectionIds.route
            rw [hEntries]
            rw [routeList_none_iff]
            intro x hx hcid
            rcases List.mem_map.mp hx with ⟨orig, horig, hfx⟩
            have hxcid : x.connectionId = orig.connectionId := by
              rw [← hfx]
              by_cases hcase : orig.sequence = sequence <;> simp [hcase]
            have horigcid : orig.connectionId = e0.connectionId := by
              rw [← hxcid, hcid, heeq]
            have horigeq : orig = e0 :=
              eq_of_mem_of_map_nodup hcidNodup horig he0mem horigcid
            have horigseq : orig.sequence = sequence := by
              rw [horigeq, he0seq]
            have hxe : x = { orig with status := ConnectionIdStatus.retired } := by
              rw [← hfx]
              simp [horigseq]
            rw [hxe]
          exact ⟨hnext, hlimit, hEntries, hwf', hHist, hisRetired, hresetNone,
            hlookupNe, hactiveCount, hretireAgain, hrouteNone⟩

theorem retire_error_cases
    (m : ConnectionIds) (sequence : Nat)
    (hwf : WellFormed m) :
    (ConnectionIds.retire m sequence = .error .unknownSequence ↔
        ∀ e ∈ m.entries, e.sequence ≠ sequence)
      ∧ (ConnectionIds.retire m sequence = .error .alreadyRetired ↔
          ∃ e ∈ m.entries,
            e.sequence = sequence ∧ e.status = ConnectionIdStatus.retired)
      ∧ ((∃ m', ConnectionIds.retire m sequence = .ok m') ↔
          ∃ e ∈ m.entries,
            e.sequence = sequence ∧ e.status = ConnectionIdStatus.active) := by
  obtain ⟨hseqNodup, _, _, _, _, _, _⟩ := hwf
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      unfold ConnectionIds.retire at h
      cases hf : findEntry m.entries sequence with
      | none => exact findEntry_none_iff.1 hf
      | some e =>
          cases hs : e.status <;> simp [hf, hs] at h
    · intro hall
      unfold ConnectionIds.retire
      rw [findEntry_none_iff.mpr hall]
  · constructor
    · intro h
      unfold ConnectionIds.retire at h
      cases hf : findEntry m.entries sequence with
      | none => simp [hf] at h
      | some e =>
          obtain ⟨hmem, hseq⟩ := findEntry_mem hf
          cases hs : e.status with
          | active => simp [hf, hs] at h
          | retired => exact ⟨e, hmem, hseq, hs⟩
    · rintro ⟨e, he, hseq, hret⟩
      unfold ConnectionIds.retire
      have hsome : ∃ x, findEntry m.entries sequence = some x :=
        findEntry_isSome_iff.2 ⟨e, he, hseq⟩
      rcases hsome with ⟨x, hx⟩
      obtain ⟨hxmem, hxseq⟩ := findEntry_mem hx
      have hxe : x = e :=
        eq_of_mem_of_map_nodup hseqNodup hxmem he (by rw [hxseq, hseq])
      have hxret : x.status = ConnectionIdStatus.retired := by
        rw [hxe]
        exact hret
      rw [hx]
      simp [hxret]
  · constructor
    · rintro ⟨m', hm'⟩
      unfold ConnectionIds.retire at hm'
      cases hf : findEntry m.entries sequence with
      | none => simp [hf] at hm'
      | some e =>
          obtain ⟨hmem, hseq⟩ := findEntry_mem hf
          cases hs : e.status with
          | active => exact ⟨e, hmem, hseq, hs⟩
          | retired => simp [hf, hs] at hm'
    · rintro ⟨e, he, hseq, hst⟩
      have hsome : ∃ x, findEntry m.entries sequence = some x :=
        findEntry_isSome_iff.2 ⟨e, he, hseq⟩
      rcases hsome with ⟨x, hx⟩
      obtain ⟨hxmem, hxseq⟩ := findEntry_mem hx
      have hxe : x = e :=
        eq_of_mem_of_map_nodup hseqNodup hxmem he (by rw [hxseq, hseq])
      have hxst : x.status = ConnectionIdStatus.active := by
        rw [hxe]
        exact hst
      refine ⟨{ m with entries := retireEntry m.entries sequence }, ?_⟩
      unfold ConnectionIds.retire
      rw [hx]
      simp [hxst]

theorem route_spec
    (m : ConnectionIds) (hwf : WellFormed m) :
    (∀ cid e, ConnectionIds.route m cid = some e →
        e ∈ m.entries
          ∧ e.status = ConnectionIdStatus.active
          ∧ e.connectionId = cid)
      ∧ (∀ e ∈ m.entries, e.status = ConnectionIdStatus.active →
          ConnectionIds.route m e.connectionId = some e)
      ∧ (∀ cid, ConnectionIds.route m cid = none ↔
          ∀ e ∈ m.entries, e.connectionId = cid →
            e.status = ConnectionIdStatus.retired) := by
  obtain ⟨_, _, hcidNodup, _, _, _, _⟩ := hwf
  refine ⟨?_, ?_, ?_⟩
  · intro cid e h
    change routeList m.entries cid = some e at h
    exact routeList_some_mem h
  · intro e he hst
    change routeList m.entries e.connectionId = some e
    exact routeList_active_mem hcidNodup he hst
  · intro cid
    change routeList m.entries cid = none ↔
      ∀ e ∈ m.entries, e.connectionId = cid → e.status = ConnectionIdStatus.retired
    exact routeList_none_iff

theorem reset_token_spec
    (m : ConnectionIds) (sequence : Nat) (token : Bytes)
    (hwf : WellFormed m) :
    (∀ e ∈ m.entries, e.status = ConnectionIdStatus.active →
        ConnectionIds.resetTokenOf m e.sequence = e.statelessResetToken)
      ∧ (∀ e, ConnectionIds.lookupResetToken m token = some e →
          e ∈ m.entries
            ∧ e.status = ConnectionIdStatus.active
            ∧ e.statelessResetToken = some token)
      ∧ (ConnectionIds.lookupResetToken m token = none ↔
          ∀ e ∈ m.entries, e.status = ConnectionIdStatus.active →
            e.statelessResetToken ≠ some token)
      ∧ (ConnectionIds.resetTokenOf m sequence = none ↔
          ∀ e ∈ m.entries, e.sequence = sequence →
            e.status = ConnectionIdStatus.retired
              ∨ e.statelessResetToken = none)
      ∧ (∀ t, ConnectionIds.resetTokenOf m sequence = some t →
          ∃ e ∈ m.entries,
            e.sequence = sequence
              ∧ e.status = ConnectionIdStatus.active
              ∧ e.statelessResetToken = some t)
      ∧ (∀ e ∈ m.entries, e.status = ConnectionIdStatus.retired →
          ConnectionIds.resetTokenOf m e.sequence = none
            ∧ ∀ t, e.statelessResetToken = some t →
                ConnectionIds.lookupResetToken m t = none) := by
  obtain ⟨hseqNodup, _, _, _, htokenNodup, _, _⟩ := hwf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he hst
    unfold ConnectionIds.resetTokenOf
    have hfind := findEntry_eq_some_of_mem_nodup hseqNodup he rfl
    rw [hfind]
    cases ht : e.statelessResetToken with
    | none => simp [hst, ht]
    | some t => simp [hst, ht]
  · intro e h
    have h' := lookupResetTokenList_some
      (by simpa [ConnectionIds.lookupResetToken] using h)
    exact h'
  · change lookupResetTokenList m.entries token = none ↔
      ∀ e ∈ m.entries, e.status = ConnectionIdStatus.active →
        e.statelessResetToken ≠ some token
    exact lookupResetTokenList_none_iff
  · cases hf : findEntry m.entries sequence with
    | none =>
        have hred : ConnectionIds.resetTokenOf m sequence = none := by
          unfold ConnectionIds.resetTokenOf
          rw [hf]
        rw [hred]
        constructor
        · intro _ e he hseq
          have hno := (findEntry_none_iff.1 hf) e he
          exact False.elim (hno hseq)
        · intro _
          rfl
    | some e0 =>
        obtain ⟨he0mem, he0seq⟩ := findEntry_mem hf
        have hred : ConnectionIds.resetTokenOf m sequence =
            (match e0.status, e0.statelessResetToken with
             | ConnectionIdStatus.active, some tok => some tok
             | _, _ => none) := by
          unfold ConnectionIds.resetTokenOf
          rw [hf]
          rfl
        rw [hred]
        cases hs : e0.status with
        | active =>
            cases ht : e0.statelessResetToken with
            | none =>
                simp only [hs, ht]
                constructor
                · intro _ e he hseq
                  have heq : e = e0 :=
                    eq_of_mem_of_map_nodup hseqNodup he he0mem
                      (by rw [hseq, he0seq])
                  rw [heq]
                  exact Or.inr ht
                · intro _
                  trivial
            | some t =>
                simp only [hs, ht]
                change (some t = none) ↔
                  (∀ e ∈ m.entries, e.sequence = sequence →
                    e.status = ConnectionIdStatus.retired ∨
                      e.statelessResetToken = none)
                constructor
                · intro hnone
                  cases hnone
                · intro hR
                  have h := hR e0 he0mem he0seq
                  rcases h with hret | htok
                  · rw [hs] at hret
                    cases hret
                  · rw [ht] at htok
                    cases htok
        | retired =>
            cases ht : e0.statelessResetToken with
            | none =>
                simp only [hs, ht]
                constructor
                · intro _ e he hseq
                  have heq : e = e0 :=
                    eq_of_mem_of_map_nodup hseqNodup he he0mem
                      (by rw [hseq, he0seq])
                  rw [heq]
                  exact Or.inl hs
                · intro _
                  trivial
            | some t =>
                simp only [hs, ht]
                constructor
                · intro _ e he hseq
                  have heq : e = e0 :=
                    eq_of_mem_of_map_nodup hseqNodup he he0mem
                      (by rw [hseq, he0seq])
                  rw [heq]
                  exact Or.inl hs
                · intro _
                  trivial
  · intro t h
    cases hf : findEntry m.entries sequence with
    | none =>
        have hred : ConnectionIds.resetTokenOf m sequence = none := by
          unfold ConnectionIds.resetTokenOf
          rw [hf]
        rw [hred] at h
        cases h
    | some e0 =>
        obtain ⟨he0mem, he0seq⟩ := findEntry_mem hf
        have hred : ConnectionIds.resetTokenOf m sequence =
            (match e0.status, e0.statelessResetToken with
             | ConnectionIdStatus.active, some tok => some tok
             | _, _ => none) := by
          unfold ConnectionIds.resetTokenOf
          rw [hf]
          rfl
        rw [hred] at h
        cases hs : e0.status with
        | active =>
            cases ht : e0.statelessResetToken with
            | none =>
                simp only [hs, ht] at h
                change none = some t at h
                cases h
            | some bound =>
                simp only [hs, ht] at h
                change some bound = some t at h
                injection h with hEq
                refine ⟨e0, he0mem, he0seq, hs, ?_⟩
                rw [ht, hEq]
        | retired =>
            cases ht : e0.statelessResetToken with
            | none =>
                simp only [hs, ht] at h
                change none = some t at h
                cases h
            | some bound =>
                simp only [hs, ht] at h
                change none = some t at h
                cases h
  · intro e he hret
    constructor
    · unfold ConnectionIds.resetTokenOf
      have hfind := findEntry_eq_some_of_mem_nodup hseqNodup he rfl
      rw [hfind]
      simp [hret]
    · intro t ht
      change lookupResetTokenList m.entries t = none
      rw [lookupResetTokenList_none_iff]
      intro x hx hxact hxtok
      have hxe := token_unique_of_filterMap_nodup htokenNodup hx he hxtok ht
      rw [hxe] at hxact
      rw [hret] at hxact
      cases hxact

theorem stateless_reset_token_non_reuse
    (m m' : ConnectionIds) (cid : Bytes) (token : Option Bytes) (seq : Nat)
    (hwf : WellFormed m)
    (h : ConnectionIds.issue m cid token = .ok (seq, m')) :
    ¬ TokenPreviouslyIssued m token
      ∧ (∀ t : Bytes, token = some t →
          ∀ e ∈ m'.entries, e.statelessResetToken = some t → e.sequence = seq) := by
  have hspec := issue_spec m m' cid token seq hwf h
  obtain ⟨hseq, _, _, hentries, _, hnoPrev, _, _, _, _, _⟩ := hspec
  refine ⟨hnoPrev, ?_⟩
  intro t ht e hmem htok
  rw [hentries] at hmem
  rcases List.mem_append.mp hmem with hold | hnew
  · exfalso
    exact hnoPrev ⟨t, ht, e, hold, htok⟩
  · rcases List.mem_singleton.mp hnew with heq
    rw [heq]
    exact hseq.symm

private def witnessEntry (seq : Nat) (cid : Bytes) (tok : Option Bytes)
    (st : ConnectionIdStatus) : ConnectionIdEntry :=
  { sequence := seq, connectionId := cid, statelessResetToken := tok, status := st }

private def witnessToken : Bytes :=
  [0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01,
   0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01]

private def witnessToken2 : Bytes :=
  [0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02,
   0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02]

private def witnessToken3 : Bytes :=
  [0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03,
   0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03]

private def retireWitness : ConnectionIds :=
  { nextSeq := 2, activeLimit := 4,
    entries := [witnessEntry 0 [0x0a] (some witnessToken) .active,
                witnessEntry 1 [0x1b] none .active] }

private def retiredWitness : ConnectionIdEntry :=
  witnessEntry 0 [0x0a] none .retired

private def retiredTokenWitness : ConnectionIdEntry :=
  witnessEntry 0 [0x0a] (some witnessToken) .retired

private def activeWitnessSecond : ConnectionIdEntry :=
  witnessEntry 1 [0x1b] none .active

private def retiredManagerWitness : ConnectionIds :=
  { nextSeq := 1, activeLimit := 4, entries := [retiredWitness] }

private def retiredTokenManagerWitness : ConnectionIds :=
  { nextSeq := 1, activeLimit := 4, entries := [retiredTokenWitness] }

private def routeWitness : ConnectionIds :=
  { nextSeq := 2, activeLimit := 4,
    entries := [witnessEntry 0 [0x0a] (some witnessToken) .active,
                witnessEntry 1 [0x1b] none .retired] }

private def routeWitnessEntry : ConnectionIdEntry :=
  witnessEntry 0 [0x0a] (some witnessToken) .active

private def resetTokenWitness : ConnectionIds :=
  { nextSeq := 3, activeLimit := 4,
    entries := [witnessEntry 0 [0x0a] (some witnessToken) .active,
                witnessEntry 1 [0x1b] none .active,
                witnessEntry 2 [0x2a] (some witnessToken3) .retired] }

private def resetTokenWitnessEntry : ConnectionIdEntry :=
  witnessEntry 0 [0x0a] (some witnessToken) .active

private def nonReuseWitness : ConnectionIds :=
  { nextSeq := 2, activeLimit := 4,
    entries := [witnessEntry 0 [0x0b] (some witnessToken) .active,
                witnessEntry 1 [0x1b] (some witnessToken2) .retired] }

example : WellFormed (ConnectionIds.empty 4) := by
  simp [WellFormed, ConnectionIds.empty, ConnectionIds.activeCount, activeList,
    sequenceLimit]

example : WellFormed (ConnectionIds.empty 0) := by
  simp [WellFormed, ConnectionIds.empty, ConnectionIds.activeCount, activeList,
    sequenceLimit]

example : WellFormed retireWitness := by
  simp [WellFormed, retireWitness, witnessEntry, witnessToken, activeList,
    ConnectionIds.activeCount, sequenceLimit, tokenShapeOk_none,
    tokenShapeOk_some_of_length]

example : WellFormed
    { nextSeq := 1, activeLimit := 4,
      entries := [witnessEntry 0 [0x0a] (some witnessToken) .active] } := by
  simp [WellFormed, witnessEntry, witnessToken, activeList,
    ConnectionIds.activeCount, sequenceLimit, tokenShapeOk_none,
    tokenShapeOk_some_of_length]

example : WellFormed retiredTokenManagerWitness := by
  simp [WellFormed, retiredTokenManagerWitness, retiredTokenWitness,
    witnessEntry, witnessToken, activeList, ConnectionIds.activeCount,
    sequenceLimit, tokenShapeOk_some_of_length]

example : WellFormed retiredManagerWitness := by
  simp [WellFormed, retiredManagerWitness, retiredWitness, witnessEntry,
    activeList, ConnectionIds.activeCount, sequenceLimit, tokenShapeOk_none]

example : WellFormed
    { nextSeq := 2, activeLimit := 4,
      entries := [witnessEntry 0 [0x0a] (some witnessToken) .active,
                  witnessEntry 1 [0x1b] none .retired] } := by
  simp [WellFormed, witnessEntry, witnessToken, activeList,
    ConnectionIds.activeCount, sequenceLimit, tokenShapeOk_none,
    tokenShapeOk_some_of_length]

example : WellFormed routeWitness := by
  simp [WellFormed, routeWitness, witnessEntry, witnessToken, activeList,
    ConnectionIds.activeCount, sequenceLimit, tokenShapeOk_none,
    tokenShapeOk_some_of_length]

example : WellFormed resetTokenWitness := by
  have hnodup : ([witnessToken, witnessToken3] : List Bytes).Nodup := by decide
  simp [WellFormed, resetTokenWitness, witnessEntry, witnessToken, witnessToken3,
    activeList, ConnectionIds.activeCount, sequenceLimit, tokenShapeOk_none,
    tokenShapeOk_some_of_length, hnodup]

example : WellFormed nonReuseWitness := by
  have hnodup : ([witnessToken, witnessToken2] : List Bytes).Nodup := by decide
  simp [WellFormed, nonReuseWitness, witnessEntry, witnessToken, witnessToken2,
    activeList, ConnectionIds.activeCount, sequenceLimit, tokenShapeOk_none,
    tokenShapeOk_some_of_length, hnodup]

example :
    ConnectionIds.issue (ConnectionIds.empty 4) [0x0a, 0x0b, 0x0c] none =
      .ok (0, { nextSeq := 1, activeLimit := 4, entries := [{ sequence := 0, connectionId := [0x0a, 0x0b, 0x0c], statelessResetToken := none, status := .active }] }) := by
  rfl

example :
    ConnectionIds.issue (ConnectionIds.empty 4) [0x0a]
        (some (List.replicate 16 0x01)) =
      .ok (0, { nextSeq := 1, activeLimit := 4, entries := [{ sequence := 0, connectionId := [0x0a], statelessResetToken := some (List.replicate 16 0x01), status := .active }] }) := by
  rfl

example :
    ConnectionIds.issue (ConnectionIds.empty 4) [] none =
      .error .invalidCidLength := by
  rfl

example :
    ConnectionIds.issue (ConnectionIds.empty 4) [0x0a]
        (some (List.replicate 15 0)) = .error .invalidTokenLength := by
  rfl

example :
    ConnectionIds.issue
        { nextSeq := 1, activeLimit := 4,
          entries := [witnessEntry 0 [0x0a] none .active] } [0x0a] none =
        .error .duplicateConnectionId := by
  rfl

example :
    ConnectionIds.issue
        { nextSeq := 1, activeLimit := 4,
          entries := [witnessEntry 0 [0x0a] (some witnessToken) .active] }
        [0x0b] (some witnessToken) =
        .error .duplicateStatelessResetToken := by
  rfl

example :
    ConnectionIds.issue
        { nextSeq := 1, activeLimit := 4,
          entries := [witnessEntry 0 [0x0a] (some witnessToken) .retired] }
        [0x0b] (some witnessToken) =
        .error .duplicateStatelessResetToken := by
  rfl

example :
    ConnectionIds.issue
        { nextSeq := 1, activeLimit := 4,
          entries := [witnessEntry 0 [0x0a] (some witnessToken) .active] }
        [0x0b] (some witnessToken2) =
        .ok (1, { nextSeq := 2, activeLimit := 4,
                  entries := [witnessEntry 0 [0x0a] (some witnessToken) .active,
                              witnessEntry 1 [0x0b] (some witnessToken2) .active] }) := by
  rfl

example :
    ConnectionIds.issue
        { nextSeq := 1, activeLimit := 4,
          entries := [witnessEntry 0 [0x0a] (some witnessToken) .active] }
        [0x0b] none =
        .ok (1, { nextSeq := 2, activeLimit := 4,
                  entries := [witnessEntry 0 [0x0a] (some witnessToken) .active,
                              witnessEntry 1 [0x0b] none .active] }) := by
  rfl

example :
    ConnectionIds.issue (ConnectionIds.empty 0) [0x0a] none =
      .error .activeLimitExceeded := by
  rfl

example :
    ConnectionIds.issue
        { nextSeq := ConnectionIds.sequenceLimit, activeLimit := 4, entries := [] }
        [0x0a] none = .error .sequenceExhausted := by
  rfl

example :
    ConnectionIds.issue (ConnectionIds.empty 4) [0x0a] none =
      .ok (0, { nextSeq := 1, activeLimit := 4, entries := [{ sequence := 0, connectionId := [0x0a], statelessResetToken := none, status := .active }] }) := by
  rfl

example :
    ConnectionIds.retire retireWitness 0 =
      .ok { nextSeq := 2, activeLimit := 4,
            entries := [retiredTokenWitness, activeWitnessSecond] } := by
  rfl

example : ConnectionIds.isRetired
    { nextSeq := 2, activeLimit := 4,
      entries := [retiredTokenWitness, activeWitnessSecond] } 0 = true := by
  rfl

example : ConnectionIds.resetTokenOf
    { nextSeq := 2, activeLimit := 4,
      entries := [retiredTokenWitness, activeWitnessSecond] } 0 = none := by
  rfl

example : ConnectionIds.lookupResetToken
    { nextSeq := 2, activeLimit := 4,
      entries := [retiredTokenWitness, activeWitnessSecond] } witnessToken = none := by
  rfl

example : ConnectionIds.route
    { nextSeq := 2, activeLimit := 4,
      entries := [retiredTokenWitness, activeWitnessSecond] } [0x0a] = none := by
  rfl

example : ConnectionIds.retire
    { nextSeq := 2, activeLimit := 4,
      entries := [retiredTokenWitness, activeWitnessSecond] } 0 =
      .error .alreadyRetired := by
  rfl

example : ConnectionIds.activeCount
    { nextSeq := 2, activeLimit := 4,
      entries := [retiredTokenWitness, activeWitnessSecond] } + 1 = 2 := by
  rfl

example : HasResetToken
    { nextSeq := 2, activeLimit := 4,
      entries := [retiredTokenWitness, activeWitnessSecond] } witnessToken := by
  exact ⟨retiredTokenWitness, List.mem_cons_self .., rfl⟩

example :
    ConnectionIds.retire retireWitness 7 = .error .unknownSequence := by
  rfl

example :
    ConnectionIds.retire retiredManagerWitness 0 = .error .alreadyRetired := by
  rfl

example : ∃ m', ConnectionIds.retire retireWitness 0 = .ok m' := by
  exact ⟨_, by rfl⟩

example :
    ConnectionIds.route routeWitness [0x0a] = some routeWitnessEntry := by
  rfl

example : ConnectionIds.route routeWitness [0x1b] = none := by
  rfl

example : ConnectionIds.route routeWitness [0x99] = none := by
  rfl

example : ConnectionIds.resetTokenOf resetTokenWitness 0 = some witnessToken := by
  rfl

example : ConnectionIds.resetTokenOf resetTokenWitness 1 = none := by
  rfl

example : ConnectionIds.resetTokenOf resetTokenWitness 2 = none := by
  rfl

example : ConnectionIds.resetTokenOf resetTokenWitness 9 = none := by
  rfl

example :
    ConnectionIds.lookupResetToken resetTokenWitness witnessToken =
      some resetTokenWitnessEntry := by
  rfl

example :
    ConnectionIds.lookupResetToken resetTokenWitness witnessToken2 = none := by
  rfl

example :
    ConnectionIds.lookupResetToken resetTokenWitness witnessToken3 = none := by
  rfl

example :
    ConnectionIds.issue nonReuseWitness [0x2a] (some witnessToken3) =
      .ok (2, { nextSeq := 3, activeLimit := 4,
                entries := [witnessEntry 0 [0x0b] (some witnessToken) .active,
                            witnessEntry 1 [0x1b] (some witnessToken2) .retired,
                            witnessEntry 2 [0x2a] (some witnessToken3) .active] }) := by
  rfl

end ConnectionIds
end Quic

#print axioms Quic.ConnectionIds.issue_spec
#print axioms Quic.ConnectionIds.issue_error_cases
#print axioms Quic.ConnectionIds.retire_spec
#print axioms Quic.ConnectionIds.retire_error_cases
#print axioms Quic.ConnectionIds.route_spec
#print axioms Quic.ConnectionIds.reset_token_spec
#print axioms Quic.ConnectionIds.stateless_reset_token_non_reuse
