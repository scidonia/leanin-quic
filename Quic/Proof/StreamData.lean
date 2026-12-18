import Quic.Stream.Data
import Quic.Proof.StreamReceive
import Quic.Proof.StreamSend
import Quic.Proof.StreamId

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1000

/-!
# Stream data and final-size consistency theorems

`RecvData.receiveData_spec` states that accepted receive data advances the highest offset within
the receive limit, preserves or fixes the final size consistently with FIN, keeps every buffered
segment and the contiguous prefix within the highest offset, never regresses the contiguous
prefix, and preserves the reassembly invariant.
`RecvData.receiveReset_spec` states that an accepted RESET_STREAM fixes a final size consistent
with all received data and the receive limit, enters the terminal reset state, discards buffered
segments while preserving the contiguous prefix, preserves the invariant, and refuses every later
data or reset transition.
`RecvData.consumeFrame_spec` states that consuming a frame through the stream-data boundary
accepts exactly a STREAM frame whose stream ID matches the target stream and whose payload,
offset, and FIN transition `receiveData` accepts.
`SendStream.produceStreamFrame_spec` states that an accepted STREAM frame production carries
the sender's stream ID, pre-send offset, payload, and FIN flag, stays below the 62-bit offset
bound, and advances the sender exactly as `SendStream.send` does.
`StreamIdSpace.updateMaxStreams_spec` states that an accepted credit update records the new
limit without decreasing the previous limit and preserves the allocator's endpoint, kind, and
next index.
`StreamIdSpace.produceMaxStreamsFrame_spec` states that an accepted MAX_STREAMS production
carries the space's stream kind and the granted limit within the `2^60` bound, never lowers the
limit, and records the new credit on the space.
`StreamIdSpace.consumeMaxStreamsFrame_spec` states that an accepted MAX_STREAMS consumption
carries a bidi flag matching the space kind and a non-decreasing limit, recording the new credit
while preserving the other allocator fields.
`StreamIdSpace.allocate_credit_spec` states that accepted allocation occurs only within the
granted credit, advances the next index by one, and leaves the credit unchanged.
-/

namespace Quic

theorem RecvStream.receiveData_extra_open (s s' : RecvStream) (offset len : Nat) (fin : Bool)
    (hs : s.state = .recv ∨ s.state = .sizeKnown ∨ s.state = .data)
    (h : RecvStream.receiveData s offset len fin = .ok s') :
    s'.state ≠ .reset
      ∧ (∀ f, s.finalSize = none → s'.finalSize = some f →
          f = offset + len ∧ s.highestOffset ≤ offset + len) := by
  rcases hs with hs | hs | hs <;>
    simp only [RecvStream.receiveData, hs] at h
  all_goals
    cases hf : s.finalSize with
    | some f =>
        simp only [hf] at h
        by_cases h1 : f < offset + len
        · simp [h1] at h
        · simp only [h1, ite_false] at h
          by_cases h2 : f < max s.highestOffset (offset + len)
          · simp [h2] at h
          · simp only [h2, ite_false] at h
            cases fin
            · simp only [Bool.false_eq_true, ite_false] at h
              by_cases h3 : s.maxData < max s.highestOffset (offset + len)
              · simp [h3] at h
              · simp only [h3, ite_false] at h
                injection h with heq
                subst s'
                refine ⟨?_, ?_⟩
                · dsimp only
                  simp
                · intro f' hnone hsome
                  cases hnone
            · simp only [ite_true] at h
              by_cases heq_end : offset + len = f
              · simp only [ite_eq_left heq_end] at h
                by_cases h3 : s.maxData < max s.highestOffset (offset + len)
                · simp [h3] at h
                · simp only [h3, ite_false] at h
                  injection h with heq
                  subst s'
                  refine ⟨?_, ?_⟩
                  · dsimp only
                    simp
                  · intro f' hnone hsome
                    cases hnone
              · simp [heq_end] at h
    | none =>
        simp only [hf] at h
        cases fin
        · simp only [Bool.false_eq_true, ite_false] at h
          by_cases h3 : s.maxData < max s.highestOffset (offset + len)
          · simp [h3] at h
          · simp only [h3, ite_false] at h
            injection h with heq
            subst s'
            refine ⟨?_, ?_⟩
            · dsimp only
              simp
            · intro f' hnone hsome
              cases hsome
        · simp only [ite_true] at h
          by_cases h1 : offset + len < s.highestOffset
          · simp [h1] at h
          · simp only [h1, ite_false] at h
            by_cases h2 : s.maxData < offset + len
            · simp [h2] at h
            · simp only [h2, ite_false] at h
              injection h with heq
              subst s'
              refine ⟨?_, ?_⟩
              · dsimp only
                simp
              · intro f' hnone hsome
                injection hsome with hfe
                exact ⟨hfe.symm, Nat.le_of_not_lt h1⟩

theorem RecvStream.receiveData_extra (s s' : RecvStream) (offset len : Nat) (fin : Bool)
    (h : RecvStream.receiveData s offset len fin = .ok s') :
    s'.state ≠ .reset
      ∧ (∀ f, s.finalSize = none → s'.finalSize = some f →
          f = offset + len ∧ s.highestOffset ≤ offset + len) := by
  cases hs : s.state with
  | reset => simp [RecvStream.receiveData, hs] at h
  | dataRecvd => simp [RecvStream.receiveData, hs] at h
  | recv =>
      simpa [hs] using receiveData_extra_open s s' offset len fin (Or.inl hs) h
  | sizeKnown =>
      simpa [hs] using receiveData_extra_open s s' offset len fin (Or.inr (Or.inl hs)) h
  | data =>
      simpa [hs] using receiveData_extra_open s s' offset len fin (Or.inr (Or.inr hs)) h

theorem RecvStream.receiveReset_preserves_open (s s' : RecvStream) (code : Varint)
    (finalSize : Nat)
    (hs : s.state = .recv ∨ s.state = .sizeKnown ∨ s.state = .data)
    (h : RecvStream.receiveReset s code finalSize = .ok s') :
    s'.highestOffset = s.highestOffset ∧ s'.maxData = s.maxData := by
  rcases hs with hs | hs | hs <;>
    simp only [RecvStream.receiveReset, hs] at h
  all_goals
    by_cases hmax : s.maxData < finalSize
    · simp [hmax] at h
    · simp only [hmax, ite_false] at h
      by_cases hhigh : s.highestOffset > finalSize
      · simp [hhigh] at h
      · simp only [hhigh, ite_false] at h
        cases hf : s.finalSize with
        | some f =>
            simp only [hf] at h
            by_cases hfeq : f = finalSize
            · simp only [hfeq, ite_true] at h
              injection h with heq
              subst s'
              exact ⟨rfl, rfl⟩
            · simp [hfeq] at h
        | none =>
            simp only [hf] at h
            injection h with heq
            subst s'
            exact ⟨rfl, rfl⟩

theorem RecvStream.receiveReset_preserves (s s' : RecvStream) (code : Varint)
    (finalSize : Nat)
    (h : RecvStream.receiveReset s code finalSize = .ok s') :
    s'.highestOffset = s.highestOffset ∧ s'.maxData = s.maxData := by
  cases hs : s.state with
  | reset => simp [RecvStream.receiveReset, hs] at h
  | dataRecvd => simp [RecvStream.receiveReset, hs] at h
  | recv =>
      exact receiveReset_preserves_open s s' code finalSize (Or.inl hs) h
  | sizeKnown =>
      exact receiveReset_preserves_open s s' code finalSize (Or.inr (Or.inl hs)) h
  | data =>
      exact receiveReset_preserves_open s s' code finalSize (Or.inr (Or.inr hs)) h

theorem insertSegment_mem_old (seg x : Segment) (segs : List Segment)
    (h : x ∈ segs) : x ∈ insertSegment seg segs := by
  induction segs with
  | nil => cases h
  | cons s rest ih =>
      by_cases hle : seg.offset ≤ s.offset
      · simp only [insertSegment, hle, ite_true]
        exact List.mem_cons_of_mem seg h
      · simp only [insertSegment, hle, ite_false]
        rcases List.mem_cons.mp h with rfl | htail
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem s (ih htail)

theorem insertSegment_self_mem (seg : Segment) (segs : List Segment) :
    seg ∈ insertSegment seg segs := by
  induction segs with
  | nil => simp [insertSegment]
  | cons s rest ih =>
      by_cases hle : seg.offset ≤ s.offset
      · simp [insertSegment, hle]
      · simp only [insertSegment, hle, ite_false]
        exact List.mem_cons_of_mem s ih

theorem insertSegment_mem_cases (seg x : Segment) (segs : List Segment)
    (h : x ∈ insertSegment seg segs) : x = seg ∨ x ∈ segs := by
  induction segs with
  | nil =>
      simp [insertSegment] at h
      exact Or.inl h
  | cons s rest ih =>
      by_cases hle : seg.offset ≤ s.offset
      · simp only [insertSegment, hle, ite_true] at h
        rcases List.mem_cons.mp h with rfl | htail
        · exact Or.inl rfl
        · exact Or.inr htail
      · simp only [insertSegment, hle, ite_false, List.mem_cons] at h
        rcases h with rfl | htail
        · exact Or.inr (List.mem_cons_self ..)
        · rcases ih htail with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem s hmem)

theorem insertSegment_pairwise (seg : Segment) (segs : List Segment)
    (h : segs.Pairwise (fun a b => a.offset ≤ b.offset)) :
    (insertSegment seg segs).Pairwise (fun a b => a.offset ≤ b.offset) := by
  induction segs with
  | nil =>
      simp only [insertSegment]
      exact List.Pairwise.cons (by intro b hb; simp at hb) List.Pairwise.nil
  | cons s rest ih =>
      cases h with
      | cons hhead hrest =>
          by_cases hle : seg.offset ≤ s.offset
          · simp only [insertSegment, hle, ite_true]
            apply List.Pairwise.cons
            · intro b hb
              rcases List.mem_cons.mp hb with rfl | hb'
              · exact hle
              · exact Nat.le_trans hle (hhead b hb')
            · exact List.Pairwise.cons hhead hrest
          · have hgt : s.offset ≤ seg.offset := by omega
            simp only [insertSegment, hle, ite_false]
            apply List.Pairwise.cons
            · intro b hb
              have hb' := insertSegment_mem_cases seg b rest hb
              rcases hb' with rfl | hmem
              · exact hgt
              · exact hhead b hmem
            · exact ih hrest

theorem contiguousEnd_le (segs : List Segment) (acc bound : Nat)
    (hacc : acc ≤ bound)
    (hsegs : ∀ s ∈ segs, s.endOffset ≤ bound) :
    contiguousEnd segs acc ≤ bound := by
  induction segs generalizing acc with
  | nil => simpa [contiguousEnd] using hacc
  | cons s rest ih =>
      by_cases hle : s.offset ≤ acc
      · simp only [contiguousEnd, hle, ite_true]
        apply ih
        · exact Nat.max_le.mpr ⟨hacc, hsegs s (by simp)⟩
        · intro x hx
          exact hsegs x (by simp [hx])
      · simp only [contiguousEnd, hle, ite_false]
        exact hacc

theorem RecvData.receiveData_spec
    (d d' : RecvData) (offset : Nat) (data : Bytes) (fin : Bool)
    (hinv : d.Invariant)
    (h : RecvData.receiveData d offset data fin = .ok d') :
    d.stream.state ≠ .reset
      ∧ d'.stream.state ≠ .reset
      ∧ offset + data.length ≤ d'.stream.maxData
      ∧ d'.stream.highestOffset = max d.stream.highestOffset (offset + data.length)
      ∧ (∀ f, d.stream.finalSize = some f →
          offset + data.length ≤ f ∧ d'.stream.finalSize = some f)
      ∧ (fin = true → d'.stream.finalSize = some (offset + data.length))
      ∧ d.contiguous ≤ d'.contiguous
      ∧ d'.contiguous = max d.contiguous (contiguousEnd d'.segments 0)
      ∧ d'.Invariant := by
  rcases hinv with ⟨hinv_max, hinv_final, hinv_contig, hinv_segs, hinv_sorted⟩
  unfold RecvData.receiveData at h
  cases hr : RecvStream.receiveData d.stream offset data.length fin with
  | error e =>
      simp only [hr] at h
      cases h
  | ok stream' =>
      simp only [hr] at h
      injection h with hd
      have hd_stream : d'.stream = stream' := by rw [← hd]
      have hd_segments : d'.segments =
          (if data.length = 0 then d.segments
           else insertSegment { offset := offset, data := data } d.segments) := by
        rw [← hd]
      have hd_contiguous : d'.contiguous =
          max d.contiguous (contiguousEnd d'.segments 0) := by
        rw [← hd]
      have hspec := RecvStream.receiveData_spec d.stream stream' offset data.length fin hr
      rcases hspec with ⟨hs_state, hs_max, hs_high, hs_high_max, hs_final, hs_fin⟩
      have hextra := RecvStream.receiveData_extra d.stream stream' offset data.length fin hr
      rcases hextra with ⟨hs_state', hs_none_final⟩
      have hstate' : d'.stream.state ≠ .reset := by
        rw [hd_stream]
        exact hs_state'
      have hmax : offset + data.length ≤ d'.stream.maxData := by
        rw [hd_stream]
        exact hs_max
      have hhigh : d'.stream.highestOffset =
          max d.stream.highestOffset (offset + data.length) := by
        rw [hd_stream]
        exact hs_high
      have hfinal : ∀ f, d.stream.finalSize = some f →
          offset + data.length ≤ f ∧ d'.stream.finalSize = some f := by
        intro f hf
        rw [hd_stream]
        exact hs_final f hf
      have hfin : fin = true → d'.stream.finalSize = some (offset + data.length) := by
        intro hff
        rw [hd_stream]
        exact hs_fin hff
      have hseg_bound : ∀ seg, seg ∈ d'.segments → seg.endOffset ≤ d'.stream.highestOffset := by
        intro seg hmem
        rw [hd_segments] at hmem
        by_cases hzero : data.length = 0
        · simp only [hzero, ite_true] at hmem
          have hold := hinv_segs seg hmem
          rw [hhigh]
          exact Nat.le_trans hold (Nat.le_max_left _ _)
        · simp only [hzero, ite_false] at hmem
          rcases insertSegment_mem_cases { offset := offset, data := data } seg
              d.segments hmem with rfl | hmem_old
          · rw [hhigh]
            show offset + data.length ≤ max d.stream.highestOffset (offset + data.length)
            exact Nat.le_max_right _ _
          · have hold := hinv_segs seg hmem_old
            rw [hhigh]
            exact Nat.le_trans hold (Nat.le_max_left _ _)
      have hcontig_bound : contiguousEnd d'.segments 0 ≤ d'.stream.highestOffset := by
        apply contiguousEnd_le
        · exact Nat.zero_le _
        · intro s hmem
          exact hseg_bound s hmem
      have hsorted' : d'.segments.Pairwise (fun a b => a.offset ≤ b.offset) := by
        rw [hd_segments]
        by_cases hzero : data.length = 0
        · simp only [hzero, ite_true]
          exact hinv_sorted
        · simp only [hzero, ite_false]
          exact insertSegment_pairwise { offset := offset, data := data } d.segments hinv_sorted
      refine ⟨hs_state, hstate', hmax, hhigh, hfinal, hfin, ?_, ?_, ?_⟩
      · rw [hd_contiguous]
        exact Nat.le_max_left _ _
      · exact hd_contiguous
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hhigh, hd_stream, ← hs_high]
          exact hs_high_max
        · intro f hf
          by_cases hnone : d.stream.finalSize = none
          · have hf' : stream'.finalSize = some f := by
              rw [← hd_stream]
              exact hf
            have hprop := hs_none_final f hnone hf'
            rw [hprop.1, hhigh]
            exact Nat.max_le.mpr ⟨hprop.2, Nat.le_refl _⟩
          · cases hf0 : d.stream.finalSize with
            | none => exact absurd hf0 hnone
            | some f0 =>
                have hspecf := hs_final f0 hf0
                have hfeq : f = f0 := by
                  have hf' : stream'.finalSize = some f := by
                    rw [← hd_stream]
                    exact hf
                  rw [hspecf.2] at hf'
                  injection hf' with hfe
                  exact hfe.symm
                subst f
                rw [hhigh]
                exact Nat.max_le.mpr ⟨hinv_final f0 hf0, hspecf.1⟩
        · rw [hd_contiguous]
          apply Nat.max_le.mpr
          refine ⟨?_, hcontig_bound⟩
          rw [hhigh]
          exact Nat.le_trans hinv_contig (Nat.le_max_left _ _)
        · exact hseg_bound
        · exact hsorted'

theorem RecvData.receiveReset_spec
    (d d' : RecvData) (code : Varint) (finalSize : Nat)
    (hinv : d.Invariant)
    (h : RecvData.receiveReset d code finalSize = .ok d') :
    d'.stream.state = .reset
      ∧ d'.stream.finalSize = some finalSize
      ∧ d'.stream.resetCode = some code
      ∧ d.stream.highestOffset ≤ finalSize
      ∧ finalSize ≤ d'.stream.maxData
      ∧ (∀ seg, seg ∈ d.segments → seg.endOffset ≤ finalSize)
      ∧ d'.segments = []
      ∧ d'.contiguous = d.contiguous
      ∧ d'.Invariant
      ∧ (∀ offset data fin, RecvData.receiveData d' offset data fin = .error .invalidTransition)
      ∧ (∀ c f, RecvData.receiveReset d' c f = .error .invalidTransition) := by
  rcases hinv with ⟨hinv_max, hinv_final, hinv_contig, hinv_segs, hinv_sorted⟩
  unfold RecvData.receiveReset at h
  cases hr : RecvStream.receiveReset d.stream code finalSize with
  | error e =>
      simp only [hr] at h
      cases h
  | ok stream' =>
      simp only [hr] at h
      injection h with hd
      have hd_stream : d'.stream = stream' := by rw [← hd]
      have hd_segments : d'.segments = [] := by rw [← hd]
      have hd_contiguous : d'.contiguous = d.contiguous := by rw [← hd]
      have hspec := RecvStream.receiveReset_spec d.stream stream' code finalSize hr
      rcases hspec with ⟨hs_state, hs_final, hs_code, hs_high_le, hs_max,
        hs_no_data, hs_no_reset⟩
      have hpres := RecvStream.receiveReset_preserves d.stream stream' code finalSize hr
      rcases hpres with ⟨hpres_high, hpres_max⟩
      have hstate : d'.stream.state = .reset := by
        rw [hd_stream]
        exact hs_state
      have hfinal : d'.stream.finalSize = some finalSize := by
        rw [hd_stream]
        exact hs_final
      have hcode : d'.stream.resetCode = some code := by
        rw [hd_stream]
        exact hs_code
      have hmax : finalSize ≤ d'.stream.maxData := by
        rw [hd_stream]
        exact hs_max
      have hhigh : d'.stream.highestOffset = d.stream.highestOffset := by
        rw [hd_stream]
        exact hpres_high
      have hseg_bound : ∀ seg, seg ∈ d.segments → seg.endOffset ≤ finalSize := by
        intro seg hmem
        exact Nat.le_trans (hinv_segs seg hmem) hs_high_le
      refine ⟨hstate, hfinal, hcode, hs_high_le, hmax, hseg_bound,
        hd_segments, hd_contiguous, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hhigh]
          exact Nat.le_trans hs_high_le hmax
        · intro f hf
          rw [hfinal] at hf
          injection hf with hfe
          subst f
          rw [hhigh]
          exact hs_high_le
        · rw [hd_contiguous, hhigh]
          exact hinv_contig
        · intro seg hmem
          rw [hd_segments] at hmem
          cases hmem
        · rw [hd_segments]
          exact List.Pairwise.nil
      · intro offset data fin
        have hnd := hs_no_data offset data.length fin
        simp [RecvData.receiveData, hd_stream, hnd]
      · intro c f
        have hnr := hs_no_reset c f
        simp [RecvData.receiveReset, hd_stream, hnr]

theorem RecvData.consumeFrame_spec
    (sid : StreamId) (d d' : RecvData) (f : Frame) :
    RecvData.consumeFrame sid d f = .ok d'
      ↔ ∃ fid : Varint, ∃ offset : Varint, ∃ fin : Bool, ∃ data : Bytes,
          f = .stream fid offset fin data
            ∧ fid.value = sid.value
            ∧ RecvData.receiveData d offset.value data fin = .ok d' := by
  cases f with
  | stream fid offset fin data =>
      simp only [RecvData.consumeFrame]
      by_cases h : fid.value = sid.value
      · simp only [h, ite_true]
        constructor
        · intro hd
          exact ⟨fid, offset, fin, data, rfl, h, hd⟩
        · rintro ⟨fid', offset', fin', data', hf, hfid, hd⟩
          cases hf
          exact hd
      · simp only [h, ite_false]
        constructor
        · intro hok
          cases hok
        · rintro ⟨fid', offset', fin', data', hf, hfid, hd⟩
          cases hf
          exact absurd hfid h
  | padding => simp [RecvData.consumeFrame]
  | ping => simp [RecvData.consumeFrame]
  | ack largest delay first ranges => simp [RecvData.consumeFrame]
  | ackEcn largest delay first ranges ect0 ect1 ecnCe => simp [RecvData.consumeFrame]
  | resetStream streamId errorCode finalSize => simp [RecvData.consumeFrame]
  | stopSending streamId errorCode => simp [RecvData.consumeFrame]
  | crypto offset data => simp [RecvData.consumeFrame]
  | newToken token => simp [RecvData.consumeFrame]
  | maxData maxData => simp [RecvData.consumeFrame]
  | maxStreamData streamId limit => simp [RecvData.consumeFrame]
  | maxStreams bidi maxStreams => simp [RecvData.consumeFrame]
  | dataBlocked limit => simp [RecvData.consumeFrame]
  | streamDataBlocked streamId limit => simp [RecvData.consumeFrame]
  | streamsBlocked bidi limit => simp [RecvData.consumeFrame]
  | newConnectionId sequenceNumber retirePriorTo cid resetToken =>
      simp [RecvData.consumeFrame]
  | retireConnectionId sequenceNumber => simp [RecvData.consumeFrame]
  | pathChallenge data => simp [RecvData.consumeFrame]
  | pathResponse data => simp [RecvData.consumeFrame]
  | connectionClose errorCode frameType reason => simp [RecvData.consumeFrame]
  | connectionCloseApp errorCode reason => simp [RecvData.consumeFrame]
  | handshakeDone => simp [RecvData.consumeFrame]

theorem SendStream.produceStreamFrame_spec
    (s s' : SendStream) (sid : StreamId) (data : Bytes) (fin : Bool) (f : Frame)
    (h : SendStream.produceStreamFrame s sid data fin = .ok (f, s')) :
    (∃ off : Varint, f = .stream sid.toVarint off fin data ∧ off.value = s.nextOffset)
      ∧ s.nextOffset < 2 ^ 62
      ∧ SendStream.send s data.length fin = .ok s'
      ∧ s'.nextOffset = s.nextOffset + data.length
      ∧ s'.nextOffset ≤ s'.maxData
      ∧ (fin = true → s'.state = .sent ∧ s'.finalSize = some s'.nextOffset)
      ∧ (fin = false → s'.finalSize = s.finalSize) := by
  unfold SendStream.produceStreamFrame at h
  by_cases hlt : s.nextOffset < 2 ^ 62
  · simp only [hlt, dite_true] at h
    cases hsend : SendStream.send s data.length fin with
    | error e =>
        simp only [hsend] at h
        cases h
    | ok s0 =>
        simp only [hsend] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hf, hs⟩
        subst hs
        have hspec := SendStream.send_spec s s0 data.length fin hsend
        rcases hspec with ⟨hnext, hlimit, _, hfin, hno⟩
        exact ⟨⟨⟨s.nextOffset, hlt⟩, hf.symm, rfl⟩, hlt, rfl, hnext, hlimit,
          hfin, hno⟩
  · simp only [hlt, dite_false] at h
    cases h

example : (RecvData.initial 10).Invariant := by
  simp [RecvData.Invariant, RecvData.initial]

/-- Summarize the observable fields of an accepted receive transition, or `none` on refusal. -/
def recvDataSummary (d : RecvData) (offset : Nat) (data : Bytes) (fin : Bool) :
    Option (RecvState × Nat × Option Nat × Nat × List Segment × Nat) :=
  match RecvData.receiveData d offset data fin with
  | .ok d' => some (d'.stream.state, d'.stream.highestOffset, d'.stream.finalSize,
                    d'.stream.maxData, d'.segments, d'.contiguous)
  | .error _ => none

/-- Summarize the observable fields of an accepted reset transition, or `none` on refusal. -/
def recvResetSummary (d : RecvData) (code : Varint) (finalSize : Nat) :
    Option (RecvState × Nat × Option Nat × Nat × Option Nat × List Segment × Nat) :=
  match RecvData.receiveReset d code finalSize with
  | .ok d' => some (d'.stream.state, d'.stream.highestOffset, d'.stream.finalSize,
                    d'.stream.maxData, d'.stream.resetCode.map Varint.value,
                    d'.segments, d'.contiguous)
  | .error _ => none

/-- The error of a refused receive transition, or `none` on acceptance. -/
def recvDataError (d : RecvData) (offset : Nat) (data : Bytes) (fin : Bool) :
    Option StreamError :=
  match RecvData.receiveData d offset data fin with
  | .ok _ => none
  | .error e => some e

/-- The error of a refused reset transition, or `none` on acceptance. -/
def recvResetError (d : RecvData) (code : Varint) (finalSize : Nat) :
    Option StreamError :=
  match RecvData.receiveReset d code finalSize with
  | .ok _ => none
  | .error e => some e

/-- Summarize the observable fields of an accepted frame consumption, or `none` on refusal. -/
def consumeFrameSummary (sid : StreamId) (d : RecvData) (f : Frame) :
    Option (RecvState × Nat × Option Nat × Nat × List Segment × Nat) :=
  match RecvData.consumeFrame sid d f with
  | .ok d' => some (d'.stream.state, d'.stream.highestOffset, d'.stream.finalSize,
                    d'.stream.maxData, d'.segments, d'.contiguous)
  | .error _ => none

/-- The error of a refused frame consumption, or `none` on acceptance. -/
def consumeFrameError (sid : StreamId) (d : RecvData) (f : Frame) :
    Option StreamError :=
  match RecvData.consumeFrame sid d f with
  | .ok _ => none
  | .error e => some e

example :
    recvDataSummary (RecvData.initial 10) 0 [0xaa, 0xbb] false =
      some (.recv, 2, none, 10, [{ offset := 0, data := [0xaa, 0xbb] }], 2) := by
  decide

example :
    recvDataSummary (RecvData.initial 10) 5 [0xcc] false =
      some (.recv, 6, none, 10, [{ offset := 5, data := [0xcc] }], 0) := by
  decide

example :
    recvResetSummary (RecvData.initial 10) ⟨2, by decide⟩ 5 =
      some (.reset, 0, some 5, 10, some 2, [], 0) := by
  decide

example :
    (match RecvData.receiveReset (RecvData.initial 10) ⟨2, by decide⟩ 5 with
     | .ok d' => recvDataError d' 0 [0xaa] false
     | .error e => some e) = some .invalidTransition := by
  decide

example :
    (match RecvData.receiveReset (RecvData.initial 10) ⟨2, by decide⟩ 5 with
     | .ok d' => recvResetError d' ⟨3, by decide⟩ 5
     | .error e => some e) = some .invalidTransition := by
  decide

example :
    consumeFrameSummary ⟨0, by decide⟩ (RecvData.initial 10)
      (.stream ⟨0, by decide⟩ ⟨0, by decide⟩ false [0x11]) =
        some (.recv, 1, none, 10, [{ offset := 0, data := [0x11] }], 1) := by
  decide

example :
    consumeFrameSummary ⟨0, by decide⟩ (RecvData.initial 10)
      (.stream ⟨0, by decide⟩ ⟨0, by decide⟩ true [0x11]) =
        some (.sizeKnown, 1, some 1, 10, [{ offset := 0, data := [0x11] }], 1) := by
  decide

example :
    consumeFrameError ⟨0, by decide⟩ (RecvData.initial 10) .ping =
      some .invalidTransition := by
  decide

example :
    consumeFrameError ⟨0, by decide⟩ (RecvData.initial 10)
      (.stream ⟨4, by decide⟩ ⟨0, by decide⟩ false [0x11]) =
      some .invalidTransition := by
  decide

private def produceSend : SendStream :=
  { state := .send, nextOffset := 5, finalSize := none, maxData := 10, resetCode := none }

private def streamFrameSummary (s : SendStream) (sid : StreamId) (data : Bytes)
    (fin : Bool) : Option (Frame × SendState × Nat × Option Nat) :=
  match SendStream.produceStreamFrame s sid data fin with
  | .ok (f, s') => some (f, s'.state, s'.nextOffset, s'.finalSize)
  | .error _ => none

private def streamFrameError (s : SendStream) (sid : StreamId) (data : Bytes)
    (fin : Bool) : Option StreamError :=
  match SendStream.produceStreamFrame s sid data fin with
  | .ok _ => none
  | .error e => some e

example :
    streamFrameSummary produceSend ⟨0, by decide⟩ [0xaa, 0xbb] true =
      some (.stream ⟨0, by decide⟩ ⟨5, by decide⟩ true [0xaa, 0xbb], .sent, 7, some 7) := by
  decide

example :
    streamFrameError produceSend ⟨0, by decide⟩
      [0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff] false =
        some .flowControlExceeded := by
  decide

example :
    streamFrameError
      { state := .sent, nextOffset := 5, finalSize := some 5, maxData := 10, resetCode := none }
      ⟨0, by decide⟩ [0xaa] false =
        some .invalidTransition := by
  decide

example :
    streamFrameError
      { state := .reset, nextOffset := 5, finalSize := some 5, maxData := 10,
        resetCode := some ⟨1, by decide⟩ }
      ⟨0, by decide⟩ [0xaa] false =
        some .invalidTransition := by
  decide

example :
    streamFrameError
      { state := .send, nextOffset := 2 ^ 62, finalSize := none, maxData := 2 ^ 62,
        resetCode := none }
      ⟨0, by decide⟩ [] false =
        some .offsetOutOfRange := by
  decide

theorem StreamIdSpace.updateMaxStreams_spec
    (s s' : StreamIdSpace) (limit : Nat)
    (h : StreamIdSpace.updateMaxStreams s limit = .ok s') :
    s'.maxStreams = limit
      ∧ s.maxStreams ≤ limit
      ∧ s'.endpoint = s.endpoint
      ∧ s'.kind = s.kind
      ∧ s'.nextIndex = s.nextIndex := by
  unfold StreamIdSpace.updateMaxStreams at h
  by_cases hlt : limit < s.maxStreams
  · simp only [hlt, ite_true] at h
    cases h
  · simp only [hlt, ite_false] at h
    injection h with hs
    subst hs
    exact ⟨rfl, Nat.le_of_not_lt hlt, rfl, rfl, rfl⟩

theorem StreamIdSpace.produceMaxStreamsFrame_spec
    (s s' : StreamIdSpace) (limit : Nat) (f : Frame)
    (h : StreamIdSpace.produceMaxStreamsFrame s limit = .ok (f, s')) :
    (∃ v : Varint, f = .maxStreams (s.kind == .bidi) v ∧ v.value = limit)
      ∧ limit ≤ 2 ^ 60
      ∧ s.maxStreams ≤ limit
      ∧ s'.maxStreams = limit
      ∧ s'.endpoint = s.endpoint
      ∧ s'.kind = s.kind
      ∧ s'.nextIndex = s.nextIndex := by
  unfold StreamIdSpace.produceMaxStreamsFrame at h
  by_cases hdec : limit < s.maxStreams
  · simp only [hdec, ite_true] at h
    cases h
  · simp only [hdec, ite_false] at h
    by_cases hbound : limit ≤ 2 ^ 60
    · simp only [hbound, dite_true] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hf, hs⟩
      subst hs
      refine ⟨?_, hbound, Nat.le_of_not_lt hdec, rfl, rfl, rfl, rfl⟩
      exact ⟨⟨limit, Nat.lt_of_le_of_lt hbound (by decide)⟩, hf.symm, rfl⟩
    · simp only [hbound, dite_false] at h
      cases h

theorem StreamIdSpace.consumeMaxStreamsFrame_spec
    (s s' : StreamIdSpace) (f : Frame)
    (h : StreamIdSpace.consumeMaxStreamsFrame s f = .ok s') :
    ∃ bidi : Bool, ∃ n : Varint,
      f = .maxStreams bidi n
        ∧ bidi = (s.kind == .bidi)
        ∧ s.maxStreams ≤ n.value
        ∧ s'.maxStreams = n.value
        ∧ s'.endpoint = s.endpoint
        ∧ s'.kind = s.kind
        ∧ s'.nextIndex = s.nextIndex := by
  unfold StreamIdSpace.consumeMaxStreamsFrame at h
  cases f with
  | maxStreams bidi n =>
      by_cases hb : bidi = (s.kind == .bidi)
      · simp only [hb, ite_true] at h
        have hupd := StreamIdSpace.updateMaxStreams_spec s s' n.value h
        rcases hupd with ⟨hmax, hle, hend, hkind, hnext⟩
        exact ⟨bidi, n, rfl, hb, hle, hmax, hend, hkind, hnext⟩
      · simp only [hb, ite_false] at h
        cases h
  | padding => simp at h
  | ping => simp at h
  | ack largest delay first ranges => simp at h
  | ackEcn largest delay first ranges ect0 ect1 ecnCe => simp at h
  | resetStream streamId errorCode finalSize => simp at h
  | stopSending streamId errorCode => simp at h
  | crypto offset data => simp at h
  | newToken token => simp at h
  | stream streamId offset fin data => simp at h
  | maxData maxData => simp at h
  | maxStreamData streamId limit => simp at h
  | dataBlocked limit => simp at h
  | streamDataBlocked streamId limit => simp at h
  | streamsBlocked bidi limit => simp at h
  | newConnectionId sequenceNumber retirePriorTo cid resetToken => simp at h
  | retireConnectionId sequenceNumber => simp at h
  | pathChallenge data => simp at h
  | pathResponse data => simp at h
  | connectionClose errorCode frameType reason => simp at h
  | connectionCloseApp errorCode reason => simp at h
  | handshakeDone => simp at h

theorem StreamIdSpace.allocate_credit_spec
    (s : StreamIdSpace) (id : StreamId) (s' : StreamIdSpace)
    (h : StreamIdSpace.allocate s = .ok (id, s')) :
    s.nextIndex < s.maxStreams
      ∧ s'.nextIndex = s.nextIndex + 1
      ∧ s'.nextIndex ≤ s'.maxStreams
      ∧ s'.maxStreams = s.maxStreams := by
  unfold StreamIdSpace.allocate at h
  by_cases hle : s.maxStreams ≤ s.nextIndex
  · simp only [hle, ite_true] at h
    cases h
  · simp only [hle, ite_false] at h
    have hlt : s.nextIndex < s.maxStreams := Nat.lt_of_not_le hle
    cases hparts : StreamId.ofParts s.endpoint s.kind s.nextIndex with
    | error e =>
        simp only [hparts] at h
        cases h
    | ok sid =>
        simp only [hparts] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, hs⟩
        subst hs
        exact ⟨hlt, rfl, Nat.succ_le_of_lt hlt, rfl⟩

private def maxStreamsSpace (endpoint : Endpoint) (kind : StreamType)
    (nextIndex maxStreams : Nat) : StreamIdSpace :=
  { endpoint := endpoint, kind := kind, nextIndex := nextIndex, maxStreams := maxStreams }

private def maxStreamsUpdateSummary (s : StreamIdSpace) (limit : Nat) :
    Option (Nat × Endpoint × StreamType × Nat) :=
  match StreamIdSpace.updateMaxStreams s limit with
  | .ok s' => some (s'.maxStreams, s'.endpoint, s'.kind, s'.nextIndex)
  | .error _ => none

private def maxStreamsUpdateError (s : StreamIdSpace) (limit : Nat) : Option StreamError :=
  match StreamIdSpace.updateMaxStreams s limit with
  | .ok _ => none
  | .error e => some e

private def maxStreamsProduceSummary (s : StreamIdSpace) (limit : Nat) :
    Option (Frame × Nat × Endpoint × StreamType × Nat) :=
  match StreamIdSpace.produceMaxStreamsFrame s limit with
  | .ok (f, s') => some (f, s'.maxStreams, s'.endpoint, s'.kind, s'.nextIndex)
  | .error _ => none

private def maxStreamsProduceError (s : StreamIdSpace) (limit : Nat) : Option StreamError :=
  match StreamIdSpace.produceMaxStreamsFrame s limit with
  | .ok _ => none
  | .error e => some e

private def maxStreamsConsumeSummary (s : StreamIdSpace) (f : Frame) :
    Option (Nat × Endpoint × StreamType × Nat) :=
  match StreamIdSpace.consumeMaxStreamsFrame s f with
  | .ok s' => some (s'.maxStreams, s'.endpoint, s'.kind, s'.nextIndex)
  | .error _ => none

private def maxStreamsConsumeError (s : StreamIdSpace) (f : Frame) : Option StreamError :=
  match StreamIdSpace.consumeMaxStreamsFrame s f with
  | .ok _ => none
  | .error e => some e

private def allocateSummary (s : StreamIdSpace) :
    Option (Nat × Nat × Endpoint × StreamType × Nat) :=
  match StreamIdSpace.allocate s with
  | .ok (id, s') => some (id.value, s'.nextIndex, s'.endpoint, s'.kind, s'.maxStreams)
  | .error _ => none

private def allocateError (s : StreamIdSpace) : Option StreamError :=
  match StreamIdSpace.allocate s with
  | .ok _ => none
  | .error e => some e

example :
    maxStreamsUpdateSummary (maxStreamsSpace .client .bidi 1 2) 5 =
      some (5, .client, .bidi, 1) := by
  decide

example :
    maxStreamsUpdateError (maxStreamsSpace .client .bidi 1 2) 1 =
      some .flowControlExceeded := by
  decide

example :
    maxStreamsProduceSummary (maxStreamsSpace .client .uni 0 2) 4 =
      some (.maxStreams false ⟨4, by decide⟩, 4, .client, .uni, 0) := by
  decide

example :
    maxStreamsProduceError (maxStreamsSpace .client .uni 0 2) 1 =
      some .flowControlExceeded := by
  decide

example :
    maxStreamsProduceError (maxStreamsSpace .client .uni 0 2) (2 ^ 60 + 1) =
      some .streamIdBoundExceeded := by
  decide

example :
    maxStreamsConsumeSummary (maxStreamsSpace .server .bidi 2 2)
      (.maxStreams true ⟨5, by decide⟩) =
      some (5, .server, .bidi, 2) := by
  decide

example :
    maxStreamsConsumeError (maxStreamsSpace .server .bidi 2 2)
      (.maxStreams false ⟨5, by decide⟩) =
      some .invalidTransition := by
  decide

example :
    maxStreamsConsumeError (maxStreamsSpace .server .bidi 2 2) .ping =
      some .invalidTransition := by
  decide

example :
    maxStreamsConsumeError (maxStreamsSpace .server .bidi 2 2)
      (.maxStreams true ⟨1, by decide⟩) =
      some .flowControlExceeded := by
  decide

example :
    allocateSummary (maxStreamsSpace .client .bidi 0 1) =
      some (0, 1, .client, .bidi, 1) := by
  decide

example :
    allocateError (maxStreamsSpace .client .bidi 1 1) =
      some .streamLimitExceeded := by
  decide

#print axioms RecvData.receiveData_spec
#print axioms RecvData.receiveReset_spec
#print axioms RecvData.consumeFrame_spec
#print axioms SendStream.produceStreamFrame_spec
#print axioms StreamIdSpace.updateMaxStreams_spec
#print axioms StreamIdSpace.produceMaxStreamsFrame_spec
#print axioms StreamIdSpace.consumeMaxStreamsFrame_spec
#print axioms StreamIdSpace.allocate_credit_spec

end Quic
