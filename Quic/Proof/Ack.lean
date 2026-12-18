import Quic.Ack

set_option maxHeartbeats 1000000

/-!
# ACK range and frame-field theorems

`AckRanges.receive_spec` states that receiving a packet number records it exactly once, preserves
every previously recorded packet number, keeps the ranges canonical, and updates the largest
received packet number and arrival time only for a larger packet. `AckRanges.frameFields_decode`
states that the emitted ACK frame fields decode back to the same canonical ranges and largest
acknowledged packet number.
-/

namespace Quic

@[simp] private theorem rangesContain_nil {q : Nat} : ¬ rangesContain [] q := by
  intro h
  rcases h with ⟨_, hr, _⟩
  simp at hr

@[simp] private theorem rangesContain_cons {r : PacketRange} {rs : List PacketRange} {q : Nat} :
    rangesContain (r :: rs) q ↔ r.contains q ∨ rangesContain rs q := by
  constructor
  · rintro ⟨x, hx, hc⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inl hc
    · exact Or.inr ⟨x, hx, hc⟩
  · rintro (hc | ⟨x, hx, hc⟩)
    · exact ⟨r, by simp, hc⟩
    · exact ⟨x, by simp [hx], hc⟩

@[simp] private theorem packetRange_contains_iff (r : PacketRange) (pn : Nat) :
    r.contains pn ↔ r.low ≤ pn ∧ pn ≤ r.high := Iff.rfl

private theorem wellFormed_singleton {r : PacketRange} :
    packetRangesWellFormed [r] ↔ r.low ≤ r.high := Iff.rfl

private theorem wellFormed_cons_cons {r₁ r₂ : PacketRange} {rs : List PacketRange} :
    packetRangesWellFormed (r₁ :: r₂ :: rs) ↔
      r₁.low ≤ r₁.high ∧ packetRangesWellFormed (r₂ :: rs) ∧ r₂.high + 1 < r₁.low := Iff.rfl

private theorem max_eq_left_or_right (a b : Nat) : max a b = a ∨ max a b = b := by
  by_cases h : a ≤ b
  · right; omega
  · left; omega

private theorem max3_eq (a b c : Nat) :
    max a (max b c) = a ∨ max a (max b c) = b ∨ max a (max b c) = c := by
  rcases max_eq_left_or_right a (max b c) with h | h
  · left; exact h
  · rcases max_eq_left_or_right b c with h' | h'
    · right; left; rw [h, h']
    · right; right; rw [h, h']

private theorem insertRange_nil (pn : Nat) :
    AckRanges.insertRange pn [] = [{ low := pn, high := pn }] := rfl

private theorem insertRange_cons (pn : Nat) (r : PacketRange) (rest : List PacketRange) :
    AckRanges.insertRange pn (r :: rest) =
      if r.high + 1 < pn then
        { low := pn, high := pn } :: r :: rest
      else if pn + 1 < r.low then
        r :: AckRanges.insertRange pn rest
      else
        let lo := min pn r.low
        let hi := max pn r.high
        match rest with
        | [] => [{ low := lo, high := hi }]
        | r₂ :: rest₂ =>
            if r₂.high + 1 < lo then
              { low := lo, high := hi } :: r₂ :: rest₂
            else
              { low := min lo r₂.low, high := max hi r₂.high } :: rest₂ := rfl

private theorem insertRange_contains (rs : List PacketRange) (pn q : Nat)
    (h : packetRangesWellFormed rs) :
    rangesContain (AckRanges.insertRange pn rs) q ↔
      rangesContain rs q ∨ q = pn := by
  induction rs generalizing pn q with
  | nil =>
      rw [insertRange_nil]
      simp [rangesContain, PacketRange.contains]
      constructor <;> intro hh <;> omega
  | cons r rest ih =>
      rw [insertRange_cons]
      cases rest with
      | nil =>
          have hle : r.low ≤ r.high := by simpa [packetRangesWellFormed] using h
          by_cases h1 : r.high + 1 < pn
          · have hsing : (pn ≤ q ∧ q ≤ pn) ↔ q = pn := by omega
            simp [h1, hsing]
            simp [or_comm]
          · by_cases h2 : pn + 1 < r.low
            · have hsing : (pn ≤ q ∧ q ≤ pn) ↔ q = pn := by omega
              simp [h1, h2, insertRange_nil, hsing]
            · have hhull : (min pn r.low ≤ q ∧ q ≤ max pn r.high) ↔
                  r.low ≤ q ∧ q ≤ r.high ∨ q = pn := by omega
              simp [h1, h2]
              rw [hhull]
      | cons r₂ rest₂ =>
          rcases wellFormed_cons_cons.mp h with ⟨hrle, hrestwf, hsep⟩
          by_cases h1 : r.high + 1 < pn
          · have hsing : (pn ≤ q ∧ q ≤ pn) ↔ q = pn := by omega
            simp [h1, hsing]
            simp [or_comm]
          · by_cases h2 : pn + 1 < r.low
            · have hih := ih pn q hrestwf
              simp [h1, h2]
              simp [hih]
              simp [or_left_comm, or_comm]
            · by_cases h3 : r₂.high + 1 < min pn r.low
              · have hhull : (min pn r.low ≤ q ∧ q ≤ max pn r.high) ↔
                    r.low ≤ q ∧ q ≤ r.high ∨ q = pn := by omega
                simp [h1, h2, h3]
                rw [hhull]
                simp [or_assoc, or_comm]
              · have hhull : (min pn (min r.low r₂.low) ≤ q ∧
                    q ≤ max pn (max r.high r₂.high)) ↔
                    r.low ≤ q ∧ q ≤ r.high ∨
                      r₂.low ≤ q ∧ q ≤ r₂.high ∨ q = pn := by omega
                simp [h1, h2, h3]
                rw [hhull]
                simp [or_assoc, or_left_comm, or_comm]

private theorem insertRange_high_source (rs : List PacketRange) (pn : Nat) :
    ∀ r ∈ AckRanges.insertRange pn rs,
      r.high = pn ∨ ∃ old ∈ rs, r.high = old.high := by
  induction rs with
  | nil =>
      intro r hr
      rw [insertRange_nil] at hr
      simp at hr
      rw [hr]
      exact Or.inl rfl
  | cons x rest ih =>
      intro r hr
      rw [insertRange_cons] at hr
      by_cases h1 : x.high + 1 < pn
      · simp [h1] at hr
        rcases hr with h | h | hr
        · rw [h]; exact Or.inl rfl
        · rw [h]; exact Or.inr ⟨x, by simp, rfl⟩
        · exact Or.inr ⟨r, by simp [hr], rfl⟩
      · by_cases h2 : pn + 1 < x.low
        · simp [h1, h2] at hr
          rcases hr with h | hr
          · rw [h]; exact Or.inr ⟨x, by simp, rfl⟩
          · rcases ih r hr with hr' | ⟨old, hold, hhigh⟩
            · exact Or.inl hr'
            · exact Or.inr ⟨old, by simp [hold], hhigh⟩
        · cases rest with
          | nil =>
              simp [h1, h2] at hr
              rw [hr]
              rcases max_eq_left_or_right pn x.high with hmax | hmax
              · exact Or.inl hmax
              · exact Or.inr ⟨x, by simp, hmax⟩
          | cons x₂ rest₂ =>
              by_cases h3 : x₂.high + 1 < min pn x.low
              · simp [h1, h2, h3] at hr
                rcases hr with h | h | hr
                · rw [h]
                  dsimp only
                  rcases max_eq_left_or_right pn x.high with hmax | hmax
                  · exact Or.inl hmax
                  · exact Or.inr ⟨x, by simp, hmax⟩
                · rw [h]; exact Or.inr ⟨x₂, by simp, rfl⟩
                · exact Or.inr ⟨r, by simp [hr], rfl⟩
              · simp [h1, h2, h3] at hr
                rcases hr with h | hr
                · rw [h]
                  dsimp only
                  rcases max3_eq pn x.high x₂.high with hmax | hmax | hmax
                  · exact Or.inl hmax
                  · exact Or.inr ⟨x, by simp, hmax⟩
                  · exact Or.inr ⟨x₂, by simp, hmax⟩
                · exact Or.inr ⟨r, by simp [hr], rfl⟩

private theorem insertRange_high_le (rs : List PacketRange) (pn B : Nat)
    (hold : ∀ r ∈ rs, r.high ≤ B) (hpn : pn ≤ B) :
    ∀ r ∈ AckRanges.insertRange pn rs, r.high ≤ B := by
  intro r hr
  rcases insertRange_high_source rs pn r hr with h | ⟨old, holdmem, hhigh⟩
  · rw [h]; exact hpn
  · rw [hhigh]; exact hold old holdmem

private theorem insertRange_high_add_one_lt (rs : List PacketRange) (pn U : Nat)
    (hold : ∀ r ∈ rs, r.high + 1 < U) (hpn : pn + 1 < U) :
    ∀ r ∈ AckRanges.insertRange pn rs, r.high + 1 < U := by
  intro r hr
  rcases insertRange_high_source rs pn r hr with h | ⟨old, holdmem, hhigh⟩
  · rw [h]; exact hpn
  · rw [hhigh]; exact hold old holdmem

private theorem wellFormed_low_le_high (rs : List PacketRange)
    (h : packetRangesWellFormed rs) : ∀ r ∈ rs, r.low ≤ r.high := by
  induction rs with
  | nil => intro r hr; simp at hr
  | cons x xs ih =>
      cases xs with
      | nil =>
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · simpa [packetRangesWellFormed] using h
          · simp at hr
      | cons y ys =>
          rcases wellFormed_cons_cons.mp h with ⟨hxle, hrest, _⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact hxle
          · exact ih hrest r hr

private theorem wellFormed_tail_high_lt : ∀ (r : PacketRange) (rest : List PacketRange),
    packetRangesWellFormed (r :: rest) → ∀ y ∈ rest, y.high + 1 < r.low
  | r, [], _ => by intro y hy; simp at hy
  | r, r₂ :: rest₂, h => by
      rcases wellFormed_cons_cons.mp h with ⟨_, hrestwf, hsep⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hsep
      · have hy' := wellFormed_tail_high_lt r₂ rest₂ hrestwf y hy
        have hle₂ := wellFormed_low_le_high (r₂ :: rest₂) hrestwf r₂ (by simp)
        omega

private theorem packetRangesWellFormed_cons_of_high_lt
    {r : PacketRange} {xs : List PacketRange}
    (hr : r.low ≤ r.high)
    (hxs : packetRangesWellFormed xs)
    (hbound : ∀ y ∈ xs, y.high + 1 < r.low) :
    packetRangesWellFormed (r :: xs) := by
  cases xs with
  | nil => simp [packetRangesWellFormed, hr]
  | cons y ys =>
      simp only [packetRangesWellFormed]
      exact ⟨hr, hxs, hbound y (by simp)⟩

private theorem packetRangesWellFormed_insertRange (rs : List PacketRange) (pn : Nat)
    (h : packetRangesWellFormed rs) :
    packetRangesWellFormed (AckRanges.insertRange pn rs) := by
  induction rs generalizing pn with
  | nil =>
      rw [insertRange_nil]
      simp [packetRangesWellFormed]
  | cons r rest ih =>
      rw [insertRange_cons]
      cases rest with
      | nil =>
          have hle : r.low ≤ r.high := by simpa [packetRangesWellFormed] using h
          by_cases h1 : r.high + 1 < pn
          · simp [h1, packetRangesWellFormed, hle]
          · by_cases h2 : pn + 1 < r.low
            · simp [h1, h2, insertRange_nil, packetRangesWellFormed, hle]
            · simp [h1, h2, packetRangesWellFormed]
              omega
      | cons r₂ rest₂ =>
          rcases wellFormed_cons_cons.mp h with ⟨hrle, hrestwf, hsep⟩
          by_cases h1 : r.high + 1 < pn
          · simp [h1, packetRangesWellFormed]
            exact ⟨hrle, hrestwf, hsep⟩
          · by_cases h2 : pn + 1 < r.low
            · have hwfrest := ih pn hrestwf
              have hold : ∀ y ∈ r₂ :: rest₂, y.high + 1 < r.low := by
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hy
                · exact hsep
                · have hy' := wellFormed_tail_high_lt r₂ rest₂ hrestwf y hy
                  have hle₂ := wellFormed_low_le_high (r₂ :: rest₂) hrestwf r₂ (by simp)
                  omega
              have hbound := insertRange_high_add_one_lt (r₂ :: rest₂) pn r.low hold h2
              simp [h1, h2]
              exact packetRangesWellFormed_cons_of_high_lt hrle hwfrest hbound
            · by_cases h3 : r₂.high + 1 < min pn r.low
              · simp [h1, h2, h3]
                rw [wellFormed_cons_cons]
                refine ⟨?_, hrestwf, h3⟩
                dsimp only
                omega
              · cases rest₂ with
                | nil =>
                    simp [h1, h2, h3, packetRangesWellFormed]
                    omega
                | cons r₃ rest₃ =>
                    rcases wellFormed_cons_cons.mp hrestwf with
                      ⟨hr₂le, hrest₃wf, hsep₂⟩
                    simp [h1, h2, h3]
                    rw [wellFormed_cons_cons]
                    refine ⟨?_, hrest₃wf, ?_⟩
                    · dsimp only; omega
                    · dsimp only; omega

private theorem receive_range_high_source
    (s : AckRanges) (pn : Nat) (now : Time) :
    ∀ r ∈ (AckRanges.receive s pn now).ranges,
      r.high = pn ∨ ∃ old ∈ s.ranges, r.high = old.high := by
  rcases s with ⟨rs, lr, lt, exp⟩
  simpa only [AckRanges.receive] using insertRange_high_source rs pn

private theorem receive_high_le
    (s : AckRanges) (pn B : Nat) (now : Time)
    (hold : ∀ r ∈ s.ranges, r.high ≤ B) (hpn : pn ≤ B) :
    ∀ r ∈ (AckRanges.receive s pn now).ranges, r.high ≤ B := by
  intro r hr
  rcases receive_range_high_source s pn now r hr with h | ⟨old, holdmem, hhigh⟩
  · rw [h]; exact hpn
  · rw [hhigh]; exact hold old holdmem

private theorem receive_high_add_one_lt
    (s : AckRanges) (pn U : Nat) (now : Time)
    (hold : ∀ r ∈ s.ranges, r.high + 1 < U) (hpn : pn + 1 < U) :
    ∀ r ∈ (AckRanges.receive s pn now).ranges, r.high + 1 < U := by
  intro r hr
  rcases receive_range_high_source s pn now r hr with h | ⟨old, holdmem, hhigh⟩
  · rw [h]; exact hpn
  · rw [hhigh]; exact hold old holdmem

private theorem packetRangesWellFormed_receive
    (s : AckRanges) (pn : Nat) (now : Time)
    (h : packetRangesWellFormed s.ranges) :
    packetRangesWellFormed (AckRanges.receive s pn now).ranges := by
  rcases s with ⟨rs, lr, lt, exp⟩
  simpa only [AckRanges.receive] using packetRangesWellFormed_insertRange rs pn h

private theorem receive_wellFormed
    (s : AckRanges) (pn : Nat) (now : Time)
    (hwf : AckRanges.WellFormed s) :
    AckRanges.WellFormed (AckRanges.receive s pn now) := by
  rcases hwf with ⟨hexp, hrf, hlg⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [AckRanges.receive, hexp]
  · exact packetRangesWellFormed_receive s pn now hrf
  · cases hl : s.largestReceived with
    | none =>
        simp only [hl] at hlg
        rcases hlg with ⟨hrnil, _⟩
        simp only [AckRanges.receive, hl, hrnil]
        refine ⟨?_, ?_, ?_⟩
        · simp [insertRange_nil]
        · intro r hr
          rw [insertRange_nil] at hr
          simp at hr
          rw [hr]
          simp
        · simp
    | some l =>
        simp only [hl] at hlg
        rcases hlg with ⟨hrcont, hhigh, htsome⟩
        simp only [AckRanges.receive, hl]
        refine ⟨?_, ?_, ?_⟩
        · have hmem := (insertRange_contains s.ranges pn (max l pn) hrf).2 ?_
          · exact hmem
          · by_cases hple : pn ≤ l
            · left
              have hmax : max l pn = l := by omega
              rw [hmax]
              exact hrcont
            · right
              omega
        · intro r hr
          exact receive_high_le s pn (max l pn) now
            (fun y hy => by have := hhigh y hy; omega)
            (by omega) r hr
        · by_cases hgt : pn > l
          · simp [hgt]
          · have hnot : ¬ pn > l := hgt
            rw [ite_eq_right hnot]
            exact htsome

theorem AckRanges.receive_spec (s : AckRanges) (pn : Nat) (now : Time)
    (hwf : AckRanges.WellFormed s) :
    AckRanges.WellFormed (AckRanges.receive s pn now)
      ∧ AckRanges.contains (AckRanges.receive s pn now) pn
      ∧ (∀ q, AckRanges.contains (AckRanges.receive s pn now) q ↔
          AckRanges.contains s q ∨ q = pn)
      ∧ (match s.largestReceived with
          | none =>
              (AckRanges.receive s pn now).largestReceived = some pn
                ∧ (AckRanges.receive s pn now).largestReceivedTime = some now
          | some l =>
              (AckRanges.receive s pn now).largestReceived = some (max l pn)
                ∧ ((pn > l) →
                    (AckRanges.receive s pn now).largestReceivedTime = some now)
                ∧ ((pn ≤ l) →
                    (AckRanges.receive s pn now).largestReceivedTime =
                      s.largestReceivedTime)) := by
  refine ⟨receive_wellFormed s pn now hwf, ?_, ?_, ?_⟩
  · -- contains pn
    change rangesContain (AckRanges.receive s pn now).ranges pn
    simp only [AckRanges.receive]
    exact (insertRange_contains s.ranges pn pn hwf.2.1).2 (Or.inr rfl)
  · intro q
    change rangesContain (AckRanges.receive s pn now).ranges q ↔
      rangesContain s.ranges q ∨ q = pn
    simp only [AckRanges.receive]
    exact insertRange_contains s.ranges pn q hwf.2.1
  · cases hl : s.largestReceived with
    | none =>
        simp [AckRanges.receive, hl]
    | some l =>
        simp only [AckRanges.receive, hl]
        refine ⟨trivial, ?_, ?_⟩
        · intro hgt
          simp [hgt]
        · intro hle
          have hnot : ¬ pn > l := by omega
          simp [hnot]

private theorem additionalRanges_single (r : PacketRange) :
    AckRanges.additionalRanges [r] = [] := rfl

private theorem additionalRanges_cons_cons (r₁ r₂ : PacketRange) (rest : List PacketRange) :
    AckRanges.additionalRanges (r₁ :: r₂ :: rest) =
      (r₁.low - r₂.high - 2, r₂.high - r₂.low) ::
        AckRanges.additionalRanges (r₂ :: rest) := rfl

private theorem decodeAdditional_nil (prevLow : Nat) :
    AckRanges.decodeAdditional prevLow [] = some [] := rfl

private theorem decodeAdditional_cons (prevLow gap len : Nat) (rest : List (Nat × Nat)) :
    AckRanges.decodeAdditional prevLow ((gap, len) :: rest) =
      if gap + 2 > prevLow then none
      else
        let nextHigh := prevLow - gap - 2
        if len > nextHigh then none
        else
          let nextLow := nextHigh - len
          match AckRanges.decodeAdditional nextLow rest with
          | some tail => some ({ low := nextLow, high := nextHigh } :: tail)
          | none => none := rfl

private theorem decodeAdditional_additionalRanges
    (r : PacketRange) (rest : List PacketRange)
    (h : packetRangesWellFormed (r :: rest)) :
    AckRanges.decodeAdditional r.low (AckRanges.additionalRanges (r :: rest)) = some rest := by
  induction rest generalizing r with
  | nil =>
      rw [additionalRanges_single, decodeAdditional_nil]
  | cons r₂ rest₂ ih =>
      rcases wellFormed_cons_cons.mp h with ⟨hrle, hrestwf, hsep⟩
      have hle₂ : r₂.low ≤ r₂.high :=
        wellFormed_low_le_high (r₂ :: rest₂) hrestwf r₂ (by simp)
      rw [additionalRanges_cons_cons, decodeAdditional_cons]
      have hgap : ¬ r.low - r₂.high - 2 + 2 > r.low := by omega
      rw [ite_eq_right hgap]
      dsimp only
      have hnextHigh : r.low - (r.low - r₂.high - 2) - 2 = r₂.high := by omega
      rw [hnextHigh]
      have hlen : ¬ r₂.high - r₂.low > r₂.high := by omega
      rw [ite_eq_right hlen]
      have hnextLow : r₂.high - (r₂.high - r₂.low) = r₂.low := by omega
      rw [hnextLow, ih r₂ hrestwf]

theorem AckRanges.frameFields_decode (s : AckRanges) (now : Time) (f : AckFrameFields)
    (hwf : AckRanges.WellFormed s)
    (hf : AckRanges.frameFields s now = some f) :
    ∃ ack, decodeAck s.ackDelayExponent f.largestAcked f.ackDelayRaw
        f.firstAckRange f.ranges = .ok ack
      ∧ ack.ranges = s.ranges
      ∧ ack.largestAcked = f.largestAcked := by
  rcases hwf with ⟨hexp, hrf, _⟩
  cases hr : s.ranges with
  | nil =>
      simp [AckRanges.frameFields, hr] at hf
  | cons r rest =>
      have hcanon : packetRangesWellFormed (r :: rest) := by
        simpa [hr] using hrf
      have hle : r.low ≤ r.high :=
        wellFormed_low_le_high (r :: rest) hcanon r (by simp)
      have hf' : (some { largestAcked := r.high,
                         ackDelayRaw := AckRanges.ackDelayRaw s now,
                         firstAckRange := r.high - r.low,
                         ranges := AckRanges.additionalRanges (r :: rest) } :
            Option AckFrameFields) = some f := by
        simpa [AckRanges.frameFields, hr] using hf
      have hfeq : f = { largestAcked := r.high,
                        ackDelayRaw := AckRanges.ackDelayRaw s now,
                        firstAckRange := r.high - r.low,
                        ranges := AckRanges.additionalRanges (r :: rest) } := by
        injection hf' with h
        exact h.symm
      subst f
      refine ⟨{ ranges := r :: rest,
                ackDelay := AckRanges.ackDelayRaw s now * 2 ^ s.ackDelayExponent,
                largestAcked := r.high }, ?_, rfl, rfl⟩
      have hnotexp : ¬ s.ackDelayExponent > 20 := by omega
      have hnotfirst : ¬ r.high - r.low > r.high := by omega
      have hfirstLow : r.high - (r.high - r.low) = r.low := by omega
      simp only [decodeAck]
      rw [ite_eq_right hnotexp, ite_eq_right hnotfirst]
      rw [hfirstLow, decodeAdditional_additionalRanges r rest hcanon]

example : AckRanges.WellFormed (AckRanges.empty 3) := by
  simp [AckRanges.WellFormed, AckRanges.empty, packetRangesWellFormed]
example : (AckRanges.receive (AckRanges.empty 3) 5 100).ranges =
    [{ low := 5, high := 5 }] := by
  decide

example : AckRanges.frameFields
    (AckRanges.receive (AckRanges.empty 3) 5 100) 100 =
  some { largestAcked := 5, ackDelayRaw := 0, firstAckRange := 0, ranges := [] } := by
  decide

#print axioms AckRanges.receive_spec
#print axioms AckRanges.frameFields_decode

end Quic
