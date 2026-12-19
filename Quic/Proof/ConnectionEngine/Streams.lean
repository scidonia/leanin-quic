import Quic.Connection.Engine.Streams
import Quic.Connection.Engine.Types
import Quic.Proof.StreamData
import Quic.Proof.StreamFlow
import Quic.Proof.StreamSend
import Quic.Proof.StreamId

/-!
# Connection-engine stream-table invariants

Theorems for `StreamTable.write` (flow-control limits, offset consistency, and well-formedness)
and `StreamTable.openStream` (fresh stream allocation, peer credit accounting, preservation of
existing streams, and local space index advance) over the connection engine's stream table and
the delivered stream core.
-/

open Quic

namespace Quic
namespace Connection
namespace Engine

private theorem streamId_beq_eq_true_iff (a b : StreamId) :
    (a == b) = true ↔ a = b := by
  change (a.value == b.value) = true ↔ a = b
  constructor
  · intro h
    exact StreamId.ext_value (beq_iff_eq.mp h)
  · intro h
    subst h
    exact beq_self_eq_true a.value

private theorem any_eq_false_iff (l : List StreamEntry) (p : StreamEntry → Bool) :
    l.any p = false ↔ ∀ e ∈ l, p e = false := by
  constructor
  · intro h e he
    cases hp : p e with
    | true =>
        have : l.any p = true := List.any_eq_true.mpr ⟨e, he, hp⟩
        rw [h] at this
        cases this
    | false => rfl
  · intro h
    cases hany : l.any p with
    | false => rfl
    | true =>
        obtain ⟨e, he, hp⟩ := List.any_eq_true.mp hany
        rw [h e he] at hp
        cases hp

private theorem nodup_append_entry (l : List StreamEntry) (sid : StreamId)
    (entry : StreamEntry) (hid : entry.id = sid)
    (hnodup : (l.map (fun e => e.id.value)).Nodup)
    (hno : ∀ e ∈ l, (e.id == sid) = false) :
    ((l ++ [entry]).map (fun e => e.id.value)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨hnodup, ?_, ?_⟩
  · simp [hid]
  · intro a ha b hb
    rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    intro heq
    rw [hb] at heq
    have hxSid : x.id = sid := by
      rw [StreamId.ext_value heq, hid]
    have hbeq : (x.id == sid) = true := (streamId_beq_eq_true_iff _ _).mpr hxSid
    have hfalse := hno x hx
    rw [hbeq] at hfalse
    cases hfalse

private theorem replacement_find_some
    (f : List StreamEntry → StreamId → StreamEntry → List StreamEntry)
    (hf : ∀ l sid ne,
      f l sid ne =
        match l with
        | [] => []
        | e :: rest => if e.id == sid then ne :: rest else e :: f rest sid ne) :
    ∀ (l : List StreamEntry) (sid : StreamId) (ne e : StreamEntry),
      l.find? (fun x => x.id == sid) = some e →
      ne.id = e.id →
      (f l sid ne).find? (fun x => x.id == sid) = some ne := by
  intro l sid ne
  induction l with
  | nil =>
      intro e h _
      simp at h
  | cons x xs ih =>
      intro e h hne
      rw [List.find?_cons] at h
      cases hb : (x.id == sid) with
      | true =>
          simp only [hb] at h
          injection h with heq
          subst heq
          rw [hf (x :: xs) sid ne]
          have hbne : (ne.id == sid) = true := by
            rw [hne]
            exact hb
          simp [hb, hbne]
      | false =>
          simp only [hb] at h
          rw [hf (x :: xs) sid ne]
          simp only [hb, Bool.false_eq_true, ite_false, List.find?_cons]
          exact ih e h hne

private theorem replacement_map_ids
    (f : List StreamEntry → StreamId → StreamEntry → List StreamEntry)
    (hf : ∀ l sid ne,
      f l sid ne =
        match l with
        | [] => []
        | e :: rest => if e.id == sid then ne :: rest else e :: f rest sid ne) :
    ∀ (l : List StreamEntry) (sid : StreamId) (ne e : StreamEntry),
      l.find? (fun x => x.id == sid) = some e →
      ne.id = e.id →
      (f l sid ne).map (fun x => x.id.value) = l.map (fun x => x.id.value) := by
  intro l sid ne
  induction l with
  | nil =>
      intro e h _
      simp at h
  | cons x xs ih =>
      intro e h hne
      rw [List.find?_cons] at h
      cases hb : (x.id == sid) with
      | true =>
          simp only [hb] at h
          injection h with heq
          subst heq
          rw [hf (x :: xs) sid ne]
          simp [hb, hne]
      | false =>
          simp only [hb] at h
          rw [hf (x :: xs) sid ne]
          simp only [hb, Bool.false_eq_true, ite_false, List.map_cons]
          rw [ih e h hne]

private theorem replacement_forall
    (f : List StreamEntry → StreamId → StreamEntry → List StreamEntry)
    (hf : ∀ l sid ne,
      f l sid ne =
        match l with
        | [] => []
        | e :: rest => if e.id == sid then ne :: rest else e :: f rest sid ne)
    (P : StreamEntry → Prop) :
    ∀ (l : List StreamEntry) (sid : StreamId) (ne e : StreamEntry),
      l.find? (fun x => x.id == sid) = some e →
      ne.id = e.id →
      (∀ x ∈ l, P x) →
      P ne →
      ∀ x ∈ f l sid ne, P x := by
  intro l sid ne
  induction l with
  | nil =>
      intro e h _ _ _ x hx
      simp at h
  | cons x xs ih =>
      intro e h hne hall hneP y hy
      rw [List.find?_cons] at h
      cases hb : (x.id == sid) with
      | true =>
          simp only [hb] at h
          injection h with heq
          subst heq
          rw [hf (x :: xs) sid ne] at hy
          simp only [hb, ite_true, List.mem_cons] at hy
          rcases hy with hy | hy
          · rw [hy]; exact hneP
          · exact hall y (List.mem_cons_of_mem x hy)
      | false =>
          simp only [hb] at h
          rw [hf (x :: xs) sid ne] at hy
          simp only [hb, Bool.false_eq_true, ite_false, List.mem_cons] at hy
          rcases hy with hy | hy
          · rw [hy]; exact hall x (List.mem_cons_self ..)
          · exact ih e h hne (fun z hz => hall z (List.mem_cons_of_mem x hz)) hneP y hy

private theorem replacement_nodup
    (f : List StreamEntry → StreamId → StreamEntry → List StreamEntry)
    (hf : ∀ l sid ne,
      f l sid ne =
        match l with
        | [] => []
        | e :: rest => if e.id == sid then ne :: rest else e :: f rest sid ne)
    (l : List StreamEntry) (sid : StreamId) (ne e : StreamEntry)
    (hentry : l.find? (fun x => x.id == sid) = some e)
    (hne : ne.id = e.id)
    (hnodup : (l.map (fun x => x.id.value)).Nodup) :
    ((f l sid ne).map (fun x => x.id.value)).Nodup := by
  rw [replacement_map_ids f hf l sid ne e hentry hne]
  exact hnodup

private theorem replacement_sendStream_eq
    (f : List StreamEntry → StreamId → StreamEntry → List StreamEntry)
    (hf : ∀ l sid ne,
      f l sid ne =
        match l with
        | [] => []
        | e :: rest => if e.id == sid then ne :: rest else e :: f rest sid ne)
    (l : List StreamEntry) (sid : StreamId) (ne e : StreamEntry)
    (hentry : l.find? (fun x => x.id == sid) = some e)
    (hne : ne.id = e.id)
    (s' : SendStream) (hsend : ne.send = some s') :
    (match (f l sid ne).find? (fun x => x.id == sid) with
     | none => none
     | some e => e.send) = some s' := by
  rw [replacement_find_some f hf l sid ne e hentry hne]
  exact hsend

theorem StreamTable.write_flow_control
    (t t' : StreamTable) (sid : StreamId) (data : Bytes) (fin : Bool)
    (frames : List Frame)
    (hwf : StreamTable.WellFormed t)
    (h : StreamTable.write t sid data fin = .ok (t', frames)) :
    StreamTable.WellFormed t'
      ∧ t'.sendFlow.total ≤ t'.sendFlow.maxData
      ∧ (∃ s, t'.sendStream sid = some s
          ∧ s.nextOffset ≤ s.maxData
          ∧ t'.sendFlow.highest sid = s.nextOffset) := by
  unfold StreamTable.write at h
  cases hfind : t.findEntry sid with
  | none => simp [hfind] at h
  | some e =>
    simp only [hfind] at h
    cases hsend : e.send with
    | none => simp [hsend] at h
    | some s =>
      simp only [hsend] at h
      by_cases hlt : s.nextOffset < t.sendFlow.highest sid
      · simp [hlt] at h
      · simp [hlt] at h
        cases hprod : s.produceStreamFrame sid data fin with
        | error err => simp [hprod] at h
        | ok pair =>
          rcases pair with ⟨frame, s'⟩
          simp only [hprod] at h
          cases hadv : t.sendFlow.advance sid s'.nextOffset s'.maxData with
          | error err => simp [hadv] at h
          | ok flow' =>
            simp only [hadv] at h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨ht', hframes⟩
            subst ht'
            subst hframes
            have hprodSpec := SendStream.produceStreamFrame_spec s s' sid data fin frame hprod
            rcases hprodSpec with ⟨_, _, _, hnext, hnextlimit, _, _⟩
            have hadvSpec := FlowTable.advance_spec t.sendFlow flow' sid s'.nextOffset s'.maxData
              hwf.1 hadv
            rcases hadvSpec with ⟨hflowWF, _, hhigh, _, hflowTot, _⟩
            have hentry : t.entries.find? (fun x => x.id == sid) = some e := by
              simpa [StreamTable.findEntry] using hfind
            have hmemE : e ∈ t.entries := List.mem_of_find?_eq_some hentry
            have hnewSend : ∀ s0,
                ({ e with send := some s' } : StreamEntry).send = some s0 →
                s0.nextOffset ≤ s0.maxData := by
              intro s0 hs0
              injection hs0 with hs0
              subst hs0
              exact hnextlimit
            have hhighestEq : flow'.highest sid = s'.nextOffset := by
              rw [hhigh]
              have hle : t.sendFlow.highest sid ≤ s'.nextOffset := by
                have h1 : t.sendFlow.highest sid ≤ s.nextOffset := Nat.le_of_not_lt hlt
                omega
              exact Nat.max_eq_right hle
            refine ⟨?_, hflowTot, ?_⟩
            · refine ⟨hflowWF, hwf.2.1, hflowTot, hwf.2.2.2.1, ?_, ?_, ?_⟩
              · refine replacement_nodup ?_ ?_ t.entries sid { e with send := some s' } e
                  hentry rfl hwf.2.2.2.2.1
                intro l sid ne
                cases l with
                | nil =>
                    with_unfolding_all change ([] : List StreamEntry) = []; rfl
                | cons x xs =>
                    with_unfolding_all change
                      ((if (x.id == sid) = true then ne :: xs else x :: ?_) =
                       (if (x.id == sid) = true then ne :: xs else x :: ?_))
                    rfl
              · refine replacement_forall ?_ ?_ (fun z => z.recv.Invariant) t.entries sid
                  { e with send := some s' } e hentry rfl
                  (fun z hz => hwf.2.2.2.2.2.1 z hz) ?_
                · intro l sid ne
                  cases l with
                  | nil =>
                      with_unfolding_all change ([] : List StreamEntry) = []; rfl
                  | cons x xs =>
                      with_unfolding_all change
                        ((if (x.id == sid) = true then ne :: xs else x :: ?_) =
                         (if (x.id == sid) = true then ne :: xs else x :: ?_))
                      rfl
                · rw [show ({ e with send := some s' } : StreamEntry).recv = e.recv from rfl]
                  exact hwf.2.2.2.2.2.1 e hmemE
              · refine replacement_forall ?_ ?_
                  (fun z => ∀ s0, z.send = some s0 → s0.nextOffset ≤ s0.maxData)
                  t.entries sid { e with send := some s' } e hentry rfl
                  (fun z hz s1 hs1 => hwf.2.2.2.2.2.2 z hz s1 hs1) hnewSend
                intro l sid ne
                cases l with
                | nil =>
                    with_unfolding_all change ([] : List StreamEntry) = []; rfl
                | cons x xs =>
                    with_unfolding_all change
                      ((if (x.id == sid) = true then ne :: xs else x :: ?_) =
                       (if (x.id == sid) = true then ne :: xs else x :: ?_))
                    rfl
            · refine ⟨s', ?_, hnextlimit, hhighestEq⟩
              unfold StreamTable.sendStream
              refine replacement_sendStream_eq ?_ ?_ t.entries sid
                { e with send := some s' } e hentry rfl s' rfl
              intro l sid ne
              cases l with
              | nil =>
                  with_unfolding_all change ([] : List StreamEntry) = []; rfl
              | cons x xs =>
                  with_unfolding_all change
                    ((if (x.id == sid) = true then ne :: xs else x :: ?_) =
                     (if (x.id == sid) = true then ne :: xs else x :: ?_))
                  rfl

theorem StreamTable.openStream_fresh
    (t t' : StreamTable) (kind : StreamType) (sid : StreamId)
    (hwf : StreamTable.WellFormed t)
    (h : StreamTable.openStream t kind = .ok (sid, t')) :
    StreamTable.WellFormed t'
      ∧ t'.hasStream sid = true
      ∧ t.hasStream sid = false
      ∧ (∀ s, t.hasStream s = true → t'.hasStream s = true)
      ∧ (StreamTable.localSpace t' kind).nextIndex =
          (StreamTable.localSpace t kind).nextIndex + 1 := by
  unfold StreamTable.openStream at h
  cases kind with
  | bidi =>
      simp only [StreamTable.localSpace] at h
      cases halloc : t.localBidi.allocate with
      | error err => simp [halloc] at h
      | ok pair =>
        rcases pair with ⟨sid0, space'⟩
        simp only [halloc] at h
        by_cases hhas : t.hasStream sid0 = true
        · simp [hhas] at h
        · have hhasf : t.hasStream sid0 = false := by
            cases hb : t.hasStream sid0 <;> simp_all
          simp only [hhasf] at h
          simp only [Bool.false_eq_true, ite_false] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hsid, ht'⟩
          subst sid0
          subst t'
          have hallocSpec := StreamIdSpace.allocate_credit_spec t.localBidi sid space' halloc
          have hno : ∀ e ∈ t.entries, (e.id == sid) = false :=
            (any_eq_false_iff t.entries (fun e => e.id == sid)).mp hhasf
          refine ⟨?_, ?_, hhasf, ?_, ?_⟩
          · refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, ?_, ?_, ?_⟩
            · refine nodup_append_entry t.entries sid ?_ ?_ hwf.2.2.2.2.1 hno
              rfl
            · intro x hx
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact hwf.2.2.2.2.2.1 x hx
              · simp [RecvData.Invariant, RecvData.initial]
            · intro x hx s hs
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact hwf.2.2.2.2.2.2 x hx s hs
              · injection hs with hs
                subst hs
                with_unfolding_all change (0 ≤ t.peerBidiRemoteDataLimit)
                omega
          · unfold StreamTable.hasStream
            rw [List.any_eq_true]
            exact ⟨_, List.mem_append.mpr (Or.inr (List.mem_singleton_self _)), by
              simp [streamId_beq_eq_true_iff]⟩
          · intro s hs
            unfold StreamTable.hasStream at hs ⊢
            rw [List.any_eq_true] at hs ⊢
            rcases hs with ⟨x, hx, hpx⟩
            exact ⟨x, List.mem_append.mpr (Or.inl hx), hpx⟩
          · simp only [StreamTable.localSpace]
            exact hallocSpec.2.1
  | uni =>
      simp only [StreamTable.localSpace] at h
      cases halloc : t.localUni.allocate with
      | error err => simp [halloc] at h
      | ok pair =>
        rcases pair with ⟨sid0, space'⟩
        simp only [halloc] at h
        by_cases hhas : t.hasStream sid0 = true
        · simp [hhas] at h
        · have hhasf : t.hasStream sid0 = false := by
            cases hb : t.hasStream sid0 <;> simp_all
          simp only [hhasf] at h
          simp only [Bool.false_eq_true, ite_false] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hsid, ht'⟩
          subst sid0
          subst t'
          have hallocSpec := StreamIdSpace.allocate_credit_spec t.localUni sid space' halloc
          have hno : ∀ e ∈ t.entries, (e.id == sid) = false :=
            (any_eq_false_iff t.entries (fun e => e.id == sid)).mp hhasf
          refine ⟨?_, ?_, hhasf, ?_, ?_⟩
          · refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, ?_, ?_, ?_⟩
            · refine nodup_append_entry t.entries sid ?_ ?_ hwf.2.2.2.2.1 hno
              rfl
            · intro x hx
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact hwf.2.2.2.2.2.1 x hx
              · simp [RecvData.Invariant, RecvData.initial]
            · intro x hx s hs
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact hwf.2.2.2.2.2.2 x hx s hs
              · injection hs with hs
                subst hs
                with_unfolding_all change (0 ≤ t.peerUniDataLimit)
                omega
          · unfold StreamTable.hasStream
            rw [List.any_eq_true]
            exact ⟨_, List.mem_append.mpr (Or.inr (List.mem_singleton_self _)), by
              simp [streamId_beq_eq_true_iff]⟩
          · intro s hs
            unfold StreamTable.hasStream at hs ⊢
            rw [List.any_eq_true] at hs ⊢
            rcases hs with ⟨x, hx, hpx⟩
            exact ⟨x, List.mem_append.mpr (Or.inl hx), hpx⟩
          · simp only [StreamTable.localSpace]
            exact hallocSpec.2.1

private def witnessLocalTp : TransportParameters :=
  { initialMaxData := some ⟨10, by decide⟩
    initialMaxStreamsBidi := some ⟨2, by decide⟩
    initialMaxStreamsUni := some ⟨1, by decide⟩
    initialMaxStreamDataBidiLocal := some ⟨10, by decide⟩ }

private def witnessPeerTp : TransportParameters :=
  { initialMaxData := some ⟨10, by decide⟩
    initialMaxStreamsBidi := some ⟨2, by decide⟩
    initialMaxStreamsUni := some ⟨1, by decide⟩
    initialMaxStreamDataBidiLocal := some ⟨10, by decide⟩
    initialMaxStreamDataBidiRemote := some ⟨10, by decide⟩
    initialMaxStreamDataUni := some ⟨5, by decide⟩ }

private def witnessStreamTable0 : StreamTable :=
  (StreamTable.empty .client witnessLocalTp).applyPeerTransportParameters witnessPeerTp

private def witnessStreamTable1 : StreamTable :=
  match StreamTable.openStream witnessStreamTable0 .bidi with
  | .ok (_, t') => t'
  | .error _ => witnessStreamTable0

private def witnessSid : StreamId := ⟨0, by decide⟩

private def witnessWriteResult : Except StreamError (StreamTable × List Frame) :=
  StreamTable.write witnessStreamTable1 witnessSid [1, 2, 3] false

private def witnessStreamTable2 : StreamTable :=
  match witnessWriteResult with
  | .ok (t', _) => t'
  | .error _ => witnessStreamTable1

private def witnessFrames : List Frame :=
  match witnessWriteResult with
  | .ok (_, fs) => fs
  | .error _ => []

private def witnessSend : SendStream :=
  { state := .send, nextOffset := 3, finalSize := none, maxData := 10, resetCode := none }

example : StreamTable.WellFormed witnessStreamTable1 := by
  decide

example : witnessWriteResult = .ok (witnessStreamTable2, witnessFrames) := by
  rfl

example : StreamTable.WellFormed witnessStreamTable2 := by
  decide

example : witnessStreamTable2.sendFlow.total ≤ witnessStreamTable2.sendFlow.maxData := by
  decide

example : witnessStreamTable2.sendStream witnessSid = some witnessSend := by
  decide

example : witnessStreamTable2.sendFlow.highest witnessSid = 3 := by
  decide

example : StreamTable.write witnessStreamTable1 witnessSid (List.replicate 11 1) false =
    .error .flowControlExceeded := by
  rfl

example : StreamTable.openStream witnessStreamTable0 .bidi =
    .ok (witnessSid, witnessStreamTable1) := by
  rfl

example : StreamTable.WellFormed witnessStreamTable0 := by
  decide

example : witnessStreamTable1.hasStream witnessSid = true := by
  decide

example : witnessStreamTable0.hasStream witnessSid = false := by
  decide

example : (StreamTable.localSpace witnessStreamTable1 .bidi).nextIndex =
    (StreamTable.localSpace witnessStreamTable0 .bidi).nextIndex + 1 := by
  decide

example : StreamTable.openStream (StreamTable.empty .client witnessLocalTp) .bidi =
    .error .streamLimitExceeded := by
  rfl

#print axioms StreamTable.write_flow_control
#print axioms StreamTable.openStream_fresh

end Engine
end Connection
end Quic
