module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lairez, Aleksandr Storozhenko,
   "Conway's cosmological theorem and automata theory", arXiv:2409.20341,
   https://arxiv.org/abs/2409.20341, DOI: https://doi.org/10.1080/00029890.2025.2549225.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20341.SplittingCerts2

/-!
# The Splitting Theorem (Theorem 3) and the 21-State Recognizer `R_split`

Formalizes Theorem 3 (`thm:splittings`, the Splitting Theorem), Table 1 (minimal state counts
`13, 25, 37, 40, 37, 29, 28, 27, 21` of `Sink ∘ Audio_+^n`), Table 2 (the exact 21-state splitting
recognizer `R_split`), the optimality witness `3 ◇ 133` for exponent `9`, and the explicit
splitting examples of Section 3.2 of *Conway's cosmological theorem and automata theory*
(`arXiv:2409.20341`) by Pierre Lairez and Aleksandr Storozhenko.

## Main definitions

- `splittingDFA`: the exact 21-state partial DFA `R_split` (Table 2, states `S, a, ..., t`).
- `splittingRecognizer`: `R_split` as a recognizer transducer `FST (Option (Fin 21)) AugSym PEmpty`.
- `optimalityWitness`: the word `3 ◇ 133` witnessing optimality of the exponent `9`.

## Main results

- `splitting_theorem`: **Theorem 3** (`thm:splittings`): a word `x ∈ B^*` is a splitting iff
  `x ∈ L_in(Audio_+^9)`.
- `isSplitting_iff_mem_splittingDFA`: `IsSplitting x ↔ x ∈ splittingDFA.accepts`.
- `sink_comp_audioPlus_pow_ten_equiv_nine`: `Sink ∘ Audio_+^10 ≡ Sink ∘ Audio_+^9`.
- `optimalityWitness_mem_pow_eight` and `optimalityWitness_not_mem_pow_nine`: `3 ◇ 133` is
  accepted by `Audio_+^8` and rejected by `Audio_+^9`.
-/

namespace Papers.arxiv_2409_20341

public section

/-- The 21-state minimal splitting recognizer `R_split` (Table 2, states `S, a, ..., t`). -/
def splittingDFA : FST.PartialDFA AugSym (Fin 21) :=
  splittingCompactDFA.toPartialDFAAug (by decide)

/-- `R_split` as a recognizer transducer `FST (Option (Fin 21)) AugSym PEmpty`. -/
def splittingRecognizer : FST (Option (Fin 21)) AugSym PEmpty :=
  splittingDFA.toRecognizer

/-- Table 1 minimal DFA for `L_in(Audio_+^1)` (13 states). -/
def splittingStepDFA_1 : FST.PartialDFA AugSym (Fin 13) :=
  splitStepCompactDFA_1.toPartialDFAAug (by decide)

/-- Table 1 minimal DFA for `L_in(Audio_+^2)` (25 states). -/
def splittingStepDFA_2 : FST.PartialDFA AugSym (Fin 25) :=
  splitStepCompactDFA_2.toPartialDFAAug (by decide)

/-- Table 1 minimal DFA for `L_in(Audio_+^3)` (37 states). -/
def splittingStepDFA_3 : FST.PartialDFA AugSym (Fin 37) :=
  splitStepCompactDFA_3.toPartialDFAAug (by decide)

/-- Table 1 minimal DFA for `L_in(Audio_+^4)` (40 states). -/
def splittingStepDFA_4 : FST.PartialDFA AugSym (Fin 40) :=
  splitStepCompactDFA_4.toPartialDFAAug (by decide)

/-- Table 1 minimal DFA for `L_in(Audio_+^5)` (37 states). -/
def splittingStepDFA_5 : FST.PartialDFA AugSym (Fin 37) :=
  splitStepCompactDFA_5.toPartialDFAAug (by decide)

/-- Table 1 minimal DFA for `L_in(Audio_+^6)` (29 states). -/
def splittingStepDFA_6 : FST.PartialDFA AugSym (Fin 29) :=
  splitStepCompactDFA_6.toPartialDFAAug (by decide)

/-- Table 1 minimal DFA for `L_in(Audio_+^7)` (28 states). -/
def splittingStepDFA_7 : FST.PartialDFA AugSym (Fin 28) :=
  splitStepCompactDFA_7.toPartialDFAAug (by decide)

/-- Table 1 minimal DFA for `L_in(Audio_+^8)` (27 states). -/
def splittingStepDFA_8 : FST.PartialDFA AugSym (Fin 27) :=
  splitStepCompactDFA_8.toPartialDFAAug (by decide)

theorem card_splittingDFA_states : Fintype.card (Fin splittingCompactDFA.numStates) = 21 :=
  Fintype.card_fin 21

private theorem sinkAugCompactDFA_eval (w : List Nat) (hw : ∀ c ∈ w, c < 5) :
    sinkAugCompactDFA.evalNat 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    have hc : c < 5 := hw c (List.mem_cons_self ..)
    have hstep : sinkAugCompactDFA.stepNat 0 c = 0 := by
      match c, hc with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
    rw [CompactDFA.evalNat_cons, hstep]
    exact ih (fun x hx ↦ hw x (List.mem_cons_of_mem c hx))

private theorem sinkAugCompactDFA_accepts (w : List AugSym) :
    sinkAugCompactDFA.acceptsNat (w.map fun c ↦ c.toFin.val) = true := by
  rw [CompactDFA.acceptsNat_eq_isAccept]
  have hstart : sinkAugCompactDFA.start = 0 := rfl
  rw [hstart, sinkAugCompactDFA_eval]
  · rfl
  · intro c hc
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    exact x.toFin.isLt

private theorem mem_audioPlus_pow_succ_iff (n : ℕ) (w : List AugSym) :
    w ∈ (audioPlusTransducer.pow (n + 1)).inputLang ↔
      ValidPlus w ∧ audioactivePlus w ∈ (audioPlusTransducer.pow n).inputLang := by
  simp only [FST.mem_inputLang_iff, FST.translates_pow_succ_left]
  constructor
  · rintro ⟨v, z, hz, hv⟩
    obtain ⟨hval, rfl⟩ := (translates_audioPlus_iff w z).mp hz
    exact ⟨hval, v, hv⟩
  · rintro ⟨hval, v, hv⟩
    exact ⟨v, audioactivePlus w, (translates_audioPlus_iff w _).mpr ⟨hval, rfl⟩, hv⟩

private theorem mem_audioPlus_pow_zero (w : List AugSym) :
    w ∈ (audioPlusTransducer.pow 0).inputLang := by
  rw [FST.mem_inputLang_iff]
  exact ⟨w, (FST.translates_pow_zero audioPlusTransducer w w).mpr rfl⟩

theorem splitStep_1_eq_pow_inputLang (w : List AugSym) :
    splitStepCompactDFA_1.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      w ∈ (audioPlusTransducer.pow 1).inputLang := by
  rw [splitStep_1_iff, mem_audioPlus_pow_succ_iff]
  simp [sinkAugCompactDFA_accepts, mem_audioPlus_pow_zero]

theorem splitStep_2_eq_pow_inputLang (w : List AugSym) :
    splitStepCompactDFA_2.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      w ∈ (audioPlusTransducer.pow 2).inputLang := by
  rw [splitStep_2_iff, mem_audioPlus_pow_succ_iff, splitStep_1_eq_pow_inputLang]

theorem splitStep_3_eq_pow_inputLang (w : List AugSym) :
    splitStepCompactDFA_3.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      w ∈ (audioPlusTransducer.pow 3).inputLang := by
  rw [splitStep_3_iff, mem_audioPlus_pow_succ_iff, splitStep_2_eq_pow_inputLang]

theorem splitStep_4_eq_pow_inputLang (w : List AugSym) :
    splitStepCompactDFA_4.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      w ∈ (audioPlusTransducer.pow 4).inputLang := by
  rw [splitStep_4_iff, mem_audioPlus_pow_succ_iff, splitStep_3_eq_pow_inputLang]

theorem splitStep_5_eq_pow_inputLang (w : List AugSym) :
    splitStepCompactDFA_5.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      w ∈ (audioPlusTransducer.pow 5).inputLang := by
  rw [splitStep_5_iff, mem_audioPlus_pow_succ_iff, splitStep_4_eq_pow_inputLang]

theorem splitStep_6_eq_pow_inputLang (w : List AugSym) :
    splitStepCompactDFA_6.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      w ∈ (audioPlusTransducer.pow 6).inputLang := by
  rw [splitStep_6_iff, mem_audioPlus_pow_succ_iff, splitStep_5_eq_pow_inputLang]

theorem splitStep_7_eq_pow_inputLang (w : List AugSym) :
    splitStepCompactDFA_7.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      w ∈ (audioPlusTransducer.pow 7).inputLang := by
  rw [splitStep_7_iff, mem_audioPlus_pow_succ_iff, splitStep_6_eq_pow_inputLang]

theorem splitStep_8_eq_pow_inputLang (w : List AugSym) :
    splitStepCompactDFA_8.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      w ∈ (audioPlusTransducer.pow 8).inputLang := by
  rw [splitStep_8_iff, mem_audioPlus_pow_succ_iff, splitStep_7_eq_pow_inputLang]

theorem splittingCompactDFA_eq_pow_nine (w : List AugSym) :
    splittingCompactDFA.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      w ∈ (audioPlusTransducer.pow 9).inputLang := by
  rw [splitStep_9_iff, mem_audioPlus_pow_succ_iff, splitStep_8_eq_pow_inputLang]

/-- Stabilization of `L_in(Audio_+^n)` for all `n ≥ 9`. -/
theorem splittingCompactDFA_eq_pow_ge_nine (n : ℕ) (hn : 9 ≤ n) (w : List AugSym) :
    splittingCompactDFA.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      w ∈ (audioPlusTransducer.pow n).inputLang := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k generalizing w with
  | zero => exact splittingCompactDFA_eq_pow_nine w
  | succ k ih =>
    rw [show 9 + (k + 1) = (9 + k) + 1 by omega, mem_audioPlus_pow_succ_iff, ← ih]
    exact splitting_fix_iff w

/-- Exact Table 1 correspondence: `splittingStepDFA_8` accepts `L_in(Audio_+^8)`. -/
theorem splittingStepDFA_8_accepts :
    splittingStepDFA_8.accepts = (audioPlusTransducer.pow 8).inputLang := by
  ext w
  have h1 := CompactDFA.mem_accepts_toPartialDFAAug_iff splitStepCompactDFA_8
    (by decide) (by decide) w
  exact h1.trans (splitStep_8_eq_pow_inputLang w)

private theorem inputLang_pow_le_of_le {m n : ℕ} (hmn : m ≤ n) :
    (audioPlusTransducer.pow n).inputLang ≤ (audioPlusTransducer.pow m).inputLang := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    intro x hx
    exact ih (FST.inputLang_pow_antitone audioPlusTransducer (m + k) hx)

/-- **Theorem 3** (Splitting Theorem, `thm:splittings`): the set of splittings is precisely the
input language of `Audio_+^9`. -/
theorem splitting_theorem (x : List AugSym) :
    IsSplitting x ↔ x ∈ (audioPlusTransducer.pow 9).inputLang := by
  rw [isSplitting_iff_mem_inputLang_pow]
  constructor
  · intro h
    exact h 9
  · intro h9 n
    by_cases hn : n ≤ 9
    · exact inputLang_pow_le_of_le hn h9
    · have hge : 9 ≤ n := by omega
      exact (splittingCompactDFA_eq_pow_ge_nine n hge x).mp
        ((splittingCompactDFA_eq_pow_nine x).mpr h9)

/-- Exact characterization of `IsSplitting` via the 21-state Table 2 automaton `R_split`. -/
theorem isSplitting_iff_mem_splittingDFA (x : List AugSym) :
    IsSplitting x ↔ x ∈ splittingDFA.accepts := by
  have h1 := CompactDFA.mem_accepts_toPartialDFAAug_iff splittingCompactDFA
    (by decide) (by decide) x
  exact (splitting_theorem x).trans ((splittingCompactDFA_eq_pow_nine x).symm.trans h1.symm)

/-- Exact characterization of `IsSplitting` via `splittingCompactDFA.acceptsNat`. -/
theorem isSplitting_iff_splittingCompactDFA (x : List AugSym) :
    IsSplitting x ↔ splittingCompactDFA.acceptsNat (x.map fun c ↦ c.toFin.val) = true := by
  rw [splitting_theorem, splittingCompactDFA_eq_pow_nine]

private theorem mem_inputLang_sink_comp_iff {Q : Type*} (T : FST Q AugSym AugSym)
    (u : List AugSym) :
    u ∈ ((FST.sinkTransducer AugSym).comp T).inputLang ↔ u ∈ T.inputLang := by
  simp only [FST.mem_inputLang_iff, FST.translates_comp_iff, FST.translates_sink_iff]
  constructor
  · rintro ⟨_, z, hT, _⟩
    exact ⟨z, hT⟩
  · rintro ⟨z, hT⟩
    exact ⟨[], z, hT, rfl⟩

/-- Equivalence of recognizers `Sink ∘ Audio_+^10 ≡ Sink ∘ Audio_+^9` (Proof of Theorem 3). -/
theorem sink_comp_audioPlus_pow_ten_equiv_nine :
    ((FST.sinkTransducer AugSym).comp (audioPlusTransducer.pow 10)).Equiv
      ((FST.sinkTransducer AugSym).comp (audioPlusTransducer.pow 9)) := by
  rw [FST.equiv_iff]
  intro u v
  have hv : v = [] := by
    cases v with
    | nil => rfl
    | cons x _ => exact PEmpty.elim x
  subst hv
  have h10 : ((FST.sinkTransducer AugSym).comp (audioPlusTransducer.pow 10)).Translates u [] ↔
      u ∈ ((FST.sinkTransducer AugSym).comp (audioPlusTransducer.pow 10)).inputLang := by
    rw [FST.mem_inputLang_iff]
    exact ⟨fun h ↦ ⟨[], h⟩, fun ⟨w, hw⟩ ↦ by
      cases w with | nil => exact hw | cons x _ => exact PEmpty.elim x⟩
  have h9 : ((FST.sinkTransducer AugSym).comp (audioPlusTransducer.pow 9)).Translates u [] ↔
      u ∈ ((FST.sinkTransducer AugSym).comp (audioPlusTransducer.pow 9)).inputLang := by
    rw [FST.mem_inputLang_iff]
    exact ⟨fun h ↦ ⟨[], h⟩, fun ⟨w, hw⟩ ↦ by
      cases w with | nil => exact hw | cons x _ => exact PEmpty.elim x⟩
  rw [h10, h9, mem_inputLang_sink_comp_iff, mem_inputLang_sink_comp_iff,
    ← splittingCompactDFA_eq_pow_ge_nine 10 (by omega), splittingCompactDFA_eq_pow_nine]

/-- `R_split` as a recognizer transducer is equivalent to `Sink ∘ Audio_+^9`. -/
theorem splittingRecognizer_equiv :
    splittingRecognizer.Equiv
      ((FST.sinkTransducer AugSym).comp (audioPlusTransducer.pow 9)) := by
  rw [FST.equiv_iff]
  intro u v
  have hv : v = [] := by
    cases v with
    | nil => rfl
    | cons x _ => exact PEmpty.elim x
  subst hv
  have hL : splittingRecognizer.Translates u [] ↔ u ∈ splittingRecognizer.inputLang := by
    rw [FST.mem_inputLang_iff]
    exact ⟨fun h ↦ ⟨[], h⟩, fun ⟨w, hw⟩ ↦ by
      cases w with | nil => exact hw | cons x _ => exact PEmpty.elim x⟩
  have hR : ((FST.sinkTransducer AugSym).comp (audioPlusTransducer.pow 9)).Translates u [] ↔
      u ∈ ((FST.sinkTransducer AugSym).comp (audioPlusTransducer.pow 9)).inputLang := by
    rw [FST.mem_inputLang_iff]
    exact ⟨fun h ↦ ⟨[], h⟩, fun ⟨w, hw⟩ ↦ by
      cases w with | nil => exact hw | cons x _ => exact PEmpty.elim x⟩
  rw [hL, hR, splittingRecognizer, FST.PartialDFA.inputLang_toRecognizer,
    mem_inputLang_sink_comp_iff, ← isSplitting_iff_mem_splittingDFA, splitting_theorem]

theorem mem_inputLang_splittingRecognizer_iff (x : List AugSym) :
    x ∈ splittingRecognizer.inputLang ↔ IsSplitting x := by
  rw [splittingRecognizer, FST.PartialDFA.inputLang_toRecognizer,
    ← isSplitting_iff_mem_splittingDFA]

/-! ### Optimality of exponent `9` and explicit splitting examples (Section 3.2) -/

/-- The optimality witness `3 ◇ 133` (Section 3.2): accepted by `Audio_+^8` and rejected by
`Audio_+^9`. -/
def optimalityWitness : List AugSym :=
  [.sym .three, .mark, .sym .one, .sym .three, .sym .three]

theorem optimalityWitness_mem_pow_eight :
    optimalityWitness ∈ (audioPlusTransducer.pow 8).inputLang := by
  rw [← splitStep_8_eq_pow_inputLang]
  decide

theorem optimalityWitness_not_mem_pow_nine :
    optimalityWitness ∉ (audioPlusTransducer.pow 9).inputLang := by
  rw [← splittingCompactDFA_eq_pow_nine]
  decide

theorem optimalityWitness_not_isSplitting : ¬ IsSplitting optimalityWitness := by
  rw [splitting_theorem]
  exact optimalityWitness_not_mem_pow_nine

/-- Section 3.2 examples: `3 ◇ 2212`, `3 ◇ 2213`, `3 ◇ 221d`, `3 ◇ 22123` are splittings, while
`3 ◇ 22122` is not. -/
theorem example_3_mark_2212_isSplitting :
    IsSplitting [.sym .three, .mark, .sym .two, .sym .two, .sym .one, .sym .two] := by
  rw [isSplitting_iff_splittingCompactDFA]; decide

theorem example_3_mark_2213_isSplitting :
    IsSplitting [.sym .three, .mark, .sym .two, .sym .two, .sym .one, .sym .three] := by
  rw [isSplitting_iff_splittingCompactDFA]; decide

theorem example_3_mark_221d_isSplitting :
    IsSplitting [.sym .three, .mark, .sym .two, .sym .two, .sym .one, .sym .d] := by
  rw [isSplitting_iff_splittingCompactDFA]; decide

theorem example_3_mark_22123_isSplitting :
    IsSplitting [.sym .three, .mark, .sym .two, .sym .two, .sym .one, .sym .two, .sym .three] := by
  rw [isSplitting_iff_splittingCompactDFA]; decide

theorem example_3_mark_22122_not_isSplitting :
    ¬ IsSplitting [.sym .three, .mark, .sym .two, .sym .two, .sym .one, .sym .two, .sym .two] := by
  rw [isSplitting_iff_splittingCompactDFA]; decide

end

end Papers.arxiv_2409_20341
