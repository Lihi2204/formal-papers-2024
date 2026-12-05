module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Borobia, Roberto Canogar, "A
   simplification of the C-realizability criterion for the Nonnegative Inverse Eigenvalue
   Problem for integers", arXiv:2401.07857 (v1), https://arxiv.org/abs/2401.07857v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07857.MoveLaws

/-!
# Move Swaps, Type 2 Prefix Reordering, and Backward Bubbling

Admissibility and commutativity of swapped state moves (Lemma 18), swapping valid moves of type 2
and reordering $C^*_{\mathbb{Z},3}$-realizing sequences to place all type 2 moves first (Lemma 19,
Corollary 20, and Section 8.2 grouped prefix), swapping valid moves of types 1–3 with invalid
moves of type 2 (Lemmas 21–23, Corollary 24, and sharpness examples), and recursive backward
bubbling of an invalid type 2 move (Section 7 Case 6B) from Borobia and Canogar
(`arXiv:2401.07857v1`).

## Main declarations

* `Papers.arxiv_2401_07857.StateMove.isAdmissible_swap_of_not_last_type1`,
  `Papers.arxiv_2401_07857.StateMove.isAdmissible_swap`,
  `Papers.arxiv_2401_07857.StateMove.apply_comm_of_not_both_isType1`,
  `Papers.arxiv_2401_07857.exampleSwapType1Noncomm`
* `Papers.arxiv_2401_07857.StateMove.isDominantPos_apply_type2_self`,
  `Papers.arxiv_2401_07857.StateMove.isValid_swap_type2`,
  `Papers.arxiv_2401_07857.exampleSwapType2Counterpart`,
  `Papers.arxiv_2401_07857.ValidMoveSeq1To3.exists_type2_prefix`,
  `Papers.arxiv_2401_07857.IsCStarZ3RealizableList.exists_type2_prefix`,
  `Papers.arxiv_2401_07857.IsCStarZ3Realizable.exists_type2_prefix`,
  `Papers.arxiv_2401_07857.IsCStarZ3Realizable.exists_grouped_type2_prefix`
* `Papers.arxiv_2401_07857.StateMove.swap_type1_valid_type2_invalid`,
  `Papers.arxiv_2401_07857.StateMove.swap_type2_valid_type2_invalid_cases`,
  `Papers.arxiv_2401_07857.StateMove.not_both_isInvalid_swap_type2_valid_type2_invalid`,
  `Papers.arxiv_2401_07857.StateMove.swap_type3_valid_type2_invalid_cases`,
  `Papers.arxiv_2401_07857.StateMove.not_both_isInvalid_swap_type3_valid_type2_invalid`,
  `Papers.arxiv_2401_07857.exampleSwapType3Type2SameTarget`,
  `Papers.arxiv_2401_07857.StateMove.swap_valid_type2_invalid_trichotomy`,
  `Papers.arxiv_2401_07857.StateMove.not_both_isInvalid_swap_valid_type2_invalid`,
  `Papers.arxiv_2401_07857.exists_bubble_invalid_type2`

## Source correspondence

* Section 5: `StateMove.isAdmissible_swap_of_not_last_type1`,
  `StateMove.isAdmissible_swap`, `StateMove.apply_comm_of_not_both_isType1`,
  `exampleSwapType1Noncomm`.
* Subsection 5.1:
  `StateMove.isValid_swap_type2`, `exampleSwapType2Counterpart`,
  `ValidMoveSeq1To3.exists_type2_prefix`, `IsCStarZ3RealizableList.exists_type2_prefix`,
  `IsCStarZ3Realizable.exists_type2_prefix`.
* Subsection 5.2 (–):
  `StateMove.swap_type1_valid_type2_invalid`, `StateMove.swap_type2_valid_type2_invalid_cases`,
  `StateMove.not_both_isInvalid_swap_type2_valid_type2_invalid`,
  `StateMove.swap_type3_valid_type2_invalid_cases`,
  `StateMove.not_both_isInvalid_swap_type3_valid_type2_invalid`, `exampleSwapType3Type2SameTarget`,
  `StateMove.swap_valid_type2_invalid_trichotomy`,
  `StateMove.not_both_isInvalid_swap_valid_type2_invalid`.
* Section 7 Case 6B:
  `exists_bubble_invalid_type2`.
* Subsection 8.2:
  `IsCStarZ3Realizable.exists_grouped_type2_prefix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_07857

/-! ### 1. Admissibility and Commutativity of Swapped Moves (Lemma 18) -/

namespace StateMove

private def moveDelta : StateMove → ℕ → ℤ
  | type1 _, _ => 0
  | type2 i, k => if k = i then 1 else 0
  | type3 i j, k | type4 i j, k => if k = i then 1 else if k = j then -1 else 0
  | type5 i j, k | type6 i j, k => if k = i then 1 else if k = j then 1 else 0

private theorem entry_apply_eq_add_moveDelta {M : StateMove} {Φ : IntTupleState}
    (hadm : M.IsAdmissible Φ) {k : ℕ} (_hk : k < Φ.totalLen) :
    (M.apply Φ).entry k = Φ.entry k + moveDelta M k := by
  have h3 {i j : ℕ} (hi : i < Φ.totalLen) (hj : j < Φ.totalLen) (hij : i ≠ j) :
      ((type3 i j).apply Φ).entry k =
        Φ.entry k + (if k = i then 1 else if k = j then -1 else 0) := by
    rw [entry_apply_type3 hi hj hij]
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hki]; omega
      · simp [hki, hkj]
  have h5 {i j : ℕ} (hi : i < Φ.totalLen) (hj : j < Φ.totalLen) (hij : i ≠ j) :
      ((type5 i j).apply Φ).entry k =
        Φ.entry k + (if k = i then 1 else if k = j then 1 else 0) := by
    rw [entry_apply_type5 hi hj hij]
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  cases M with
  | type1 d => simp [moveDelta]
  | type2 i =>
    rw [isAdmissible_type2_iff] at hadm; rw [entry_apply_type2, moveDelta]
    by_cases hki : k = i <;> simp [hki, hadm]
  | type3 i j => exact h3 hadm.1 hadm.2.1 hadm.2.2
  | type4 i j => exact h3 hadm.1 hadm.2.1 hadm.2.2
  | type5 i j => exact h5 hadm.1 hadm.2.1 hadm.2.2
  | type6 i j => exact h5 hadm.1 hadm.2.1 hadm.2.2

/-- Admissibility of swapped moves (partition-general form): if `M₁` is admissible on `Φ` and `M₂`
is admissible on `M₁.apply Φ`, then swapping `M₁` and `M₂` yields an admissible pair unless `M₁`
concatenates the last two tuples of `Φ` (`d + 2 = Φ.numTuples`) and `M₂` is of type 1. -/
theorem isAdmissible_swap_of_not_last_type1 {M₁ M₂ : StateMove} {Φ : IntTupleState}
    (h₁ : M₁.IsAdmissible Φ) (h₂ : M₂.IsAdmissible (M₁.apply Φ))
    (hexc : ¬ ((∃ d, d + 2 = Φ.numTuples ∧ M₁ = type1 d) ∧ M₂.isType1)) :
    M₂.IsAdmissible Φ ∧ M₁.IsAdmissible (M₂.apply Φ) := by
  by_cases ht1 : M₁.isType1
  · cases M₁ with
    | type1 d =>
      rw [isAdmissible_type1_iff] at h₁
      by_cases ht2 : M₂.isType1
      · cases M₂ with
        | type1 g =>
          rw [isAdmissible_type1_iff, numTuples_apply_type1] at h₂
          simp only [h₁, ↓reduceIte] at h₂
          have hne : d + 2 ≠ Φ.numTuples := fun h ↦ hexc ⟨⟨d, h, rfl⟩, trivial⟩
          have hg : g + 1 < Φ.numTuples := by omega
          refine ⟨isAdmissible_type1_iff.mpr hg, ?_⟩
          rw [isAdmissible_type1_iff, numTuples_apply_type1]; simp only [hg, ↓reduceIte]; omega
        | type2 _ | type3 _ _ | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd ht2 id
      · have hM₂ : M₂.IsAdmissible Φ := by
          cases M₂ with
          | type1 _ => exact absurd trivial ht2
          | type2 _ | type3 _ _ | type4 _ _ | type5 _ _ | type6 _ _ => simpa using h₂
        exact ⟨hM₂, isAdmissible_type1_iff.mpr (by rwa [numTuples_apply_of_not_isType1 ht2])⟩
    | type2 _ | type3 _ _ | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd ht1 id
  · refine ⟨(isAdmissible_of_sizes_eq (sizes_apply_of_not_isType1 ht1 Φ)).mp h₂, ?_⟩
    cases M₁ with
    | type1 _ => exact absurd trivial ht1
    | type2 _ | type3 _ _ | type4 _ _ | type5 _ _ | type6 _ _ => simpa using h₁

/-- **Lemma 18.** Swapping two consecutive admissible moves `M₁`
and `M₂` on `Φ ∈ ℤ^{n,p}` yields an admissible pair unless `M₁ = type1 (p - 2)` and `M₂` is of
type 1. -/
theorem isAdmissible_swap {n p : ℕ} {M₁ M₂ : StateMove} {Φ : IntTupleState}
    (hΦ : Φ.InZnp n p) (h₁ : M₁.IsAdmissible Φ) (h₂ : M₂.IsAdmissible (M₁.apply Φ))
    (hexc : ¬ (M₁ = type1 (p - 2) ∧ M₂.isType1)) :
    M₂.IsAdmissible Φ ∧ M₁.IsAdmissible (M₂.apply Φ) := by
  refine isAdmissible_swap_of_not_last_type1 h₁ h₂ fun ⟨⟨d, hd, hEq⟩, ht2⟩ ↦ ?_
  rw [hΦ.numTuples_eq] at hd; exact hexc ⟨by rw [hEq]; congr 1; omega, ht2⟩

/-- Commutativity of swapped moves when not both are of type 1: if `M₁` is admissible on `Φ`, `M₂`
is admissible on `M₁.apply Φ`, and `¬ (M₁.isType1 ∧ M₂.isType1)`, then
`M₁.apply (M₂.apply Φ) = M₂.apply (M₁.apply Φ)`. -/
theorem apply_comm_of_not_both_isType1 {M₁ M₂ : StateMove} {Φ : IntTupleState}
    (h₁ : M₁.IsAdmissible Φ) (h₂ : M₂.IsAdmissible (M₁.apply Φ))
    (hnot1 : ¬ (M₁.isType1 ∧ M₂.isType1)) :
    M₁.apply (M₂.apply Φ) = M₂.apply (M₁.apply Φ) := by
  have ⟨h₂_adm, h₁_adm⟩ := isAdmissible_swap_of_not_last_type1 h₁ h₂
    (fun ⟨⟨_, _, hEq⟩, ht2⟩ ↦ hnot1 ⟨hEq ▸ trivial, ht2⟩)
  apply IntTupleState.ext_sizes_entry
  · by_cases ht1 : M₁.isType1
    · have ht2 : ¬ M₂.isType1 := fun h ↦ hnot1 ⟨ht1, h⟩
      cases M₁ with
      | type1 d =>
        rw [sizes_apply_type1, sizes_apply_of_not_isType1 ht2,
          sizes_apply_of_not_isType1 ht2, sizes_apply_type1]
      | type2 _ | type3 _ _ | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd ht1 id
    · by_cases ht2 : M₂.isType1
      · cases M₂ with
        | type1 d =>
          rw [sizes_apply_of_not_isType1 ht1, sizes_apply_type1,
            sizes_apply_type1, sizes_apply_of_not_isType1 ht1]
        | type2 _ | type3 _ _ | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd ht2 id
      · rw [sizes_apply_of_not_isType1 ht1, sizes_apply_of_not_isType1 ht2,
          sizes_apply_of_not_isType1 ht2, sizes_apply_of_not_isType1 ht1]
  · intro k hk; have hk0 : k < Φ.totalLen := by simpa using hk
    rw [entry_apply_eq_add_moveDelta h₁_adm (by simpa using hk0),
      entry_apply_eq_add_moveDelta h₂_adm hk0, entry_apply_eq_add_moveDelta h₂ (by simpa using hk0),
      entry_apply_eq_add_moveDelta h₁ hk0]; omega

end StateMove

/-- Section 5 benchmark illustrating non-commutativity of two admissible `type1` moves on
`((0), (1), (2), (3))`. -/
theorem exampleSwapType1Noncomm :
    let Φ : IntTupleState := ⟨[[0], [1], [2], [3]]⟩
    (StateMove.type1 0).IsAdmissible Φ ∧
    (StateMove.type1 1).IsAdmissible ((StateMove.type1 0).apply Φ) ∧
    (StateMove.type1 1).IsAdmissible Φ ∧
    (StateMove.type1 0).IsAdmissible ((StateMove.type1 1).apply Φ) ∧
    (StateMove.type1 1).apply ((StateMove.type1 0).apply Φ) = ⟨[[0, 1], [2, 3]]⟩ ∧
    (StateMove.type1 0).apply ((StateMove.type1 1).apply Φ) = ⟨[[0, 1, 2], [3]]⟩ ∧
    (StateMove.type1 1).apply ((StateMove.type1 0).apply Φ) ≠
      (StateMove.type1 0).apply ((StateMove.type1 1).apply Φ) := by decide

/-! ### 2. Subsection 5.1: Swapping a Valid Move of Type 2 and $T_2$-Prefix Reordering -/

namespace StateMove

/-- Position `i` remains dominant after applying `type2 i` to a state where `i` is dominant. -/
theorem isDominantPos_apply_type2_self {i : ℕ} {Φ : IntTupleState} (hi : Φ.IsDominantPos i) :
    ((type2 i).apply Φ).IsDominantPos i := by
  rw [IntTupleState.isDominantPos_iff]; refine ⟨by simpa using hi.lt, fun x hx ↦ ?_⟩
  have hx0 : Φ.SameTuple i x := (sameTuple_apply_of_not_isType1 (by simp) Φ i x).mp hx
  rw [entry_apply_type2_self hi.lt]
  by_cases hxi : x = i
  · subst hxi; rw [entry_apply_type2_self hi.lt, abs_of_nonneg (by have := hi.nonneg; omega)]
  · rw [entry_apply_type2_of_ne Φ hxi]; have := hi.abs_le hx0; omega

private theorem isDominantPos_apply_type2_of_lt {i k : ℕ} {Φ : IntTupleState}
    (hi : Φ.IsDominantPos i) (hk_lt : k < Φ.totalLen) (hki : k ≠ i)
    (hlt : Φ.SameTuple k i → Φ.entry k < Φ.entry i) :
    ((type2 k).apply Φ).IsDominantPos i := by
  rw [IntTupleState.isDominantPos_iff]; refine ⟨by simpa using hi.lt, fun x hx ↦ ?_⟩
  have hx0 : Φ.SameTuple i x := (sameTuple_apply_of_not_isType1 (by simp) Φ i x).mp hx
  rw [entry_apply_type2_of_ne Φ hki.symm]
  by_cases hxk : x = k
  · subst hxk; rw [entry_apply_type2_self hk_lt]
    have := hi.abs_le hx0; have := hlt hx0.symm; have := neg_le_abs (Φ.entry x)
    by_cases h0 : 0 ≤ Φ.entry x + 1
    · rw [abs_of_nonneg h0]; omega
    · rw [abs_of_neg (by omega)]; omega
  · rw [entry_apply_type2_of_ne Φ hxk]; exact hi.abs_le hx0

/-- **Lemma 19.** Swapping a valid move `M` of types 1–3 followed by a valid
`type2 i` move preserves validity of both moves and the resulting state. -/
theorem isValid_swap_type2 {M : StateMove} {i : ℕ} {Φ₁ : IntTupleState}
    (hM13 : M.isType1To3) (hM : M.IsValid Φ₁) (hT2 : (type2 i).IsValid (M.apply Φ₁)) :
    (type2 i).IsValid Φ₁ ∧ M.IsValid ((type2 i).apply Φ₁) ∧
      M.apply ((type2 i).apply Φ₁) = (type2 i).apply (M.apply Φ₁) := by
  have hi_dom : Φ₁.IsDominantPos i := isDominantPos_of_isValid hM hT2
  have hcomm := apply_comm_of_not_both_isType1 hM.isAdmissible hT2.isAdmissible (by simp)
  refine ⟨hi_dom, ?_, hcomm⟩
  cases M with
  | type1 d => rw [isValid_type1_iff, numTuples_apply_of_not_isType1 (by simp)]; exact hM
  | type2 j =>
    rw [isValid_type2_iff] at hM ⊢
    by_cases hij : i = j
    · exact hij ▸ isDominantPos_apply_type2_self hi_dom
    · refine isDominantPos_apply_type2_of_lt hM hi_dom.lt hij fun hst ↦ ?_
      have h1 := hT2.abs_le ((sameTuple_apply_of_not_isType1 (by simp) Φ₁ i j).mpr hst)
      rw [entry_apply_type2_self hM.lt, entry_apply_type2_of_ne Φ₁ hij] at h1
      have := hM.le hst.symm; have := hM.nonneg
      have : Φ₁.entry j + 1 ≤ |Φ₁.entry j + 1| := le_abs_self _; omega
  | type3 j k =>
    rcases hM with ⟨hjk, hst_jk, hj_dom, hk0⟩
    have hst' : ((type2 i).apply Φ₁).SameTuple j k :=
      (sameTuple_apply_of_not_isType1 (by simp) Φ₁ j k).mpr hst_jk
    by_cases hij : i = j
    · subst hij
      exact ⟨hjk, hst', isDominantPos_apply_type2_self hi_dom,
        by rwa [entry_apply_type2_of_ne Φ₁ (Ne.symm hjk)]⟩
    · have hnot_st : ¬ Φ₁.SameTuple j i := fun hji ↦ by
        have h1 := hT2.abs_le ((sameTuple_apply_of_not_isType1 (by simp) Φ₁ i j).mpr hji.symm)
        rw [entry_apply_type3 hst_jk.left_lt hst_jk.right_lt hjk,
          entry_apply_type3 hst_jk.left_lt hst_jk.right_lt hjk] at h1
        simp only [↓reduceIte, hij] at h1
        have := hj_dom.le hji; have := hj_dom.nonneg
        have : Φ₁.entry j + 1 ≤ |Φ₁.entry j + 1| := le_abs_self _
        by_cases hik : i = k <;> simp only [hik, ↓reduceIte] at h1 <;> omega
      have hki : k ≠ i := fun h ↦ hnot_st (h ▸ hst_jk)
      exact ⟨hjk, hst',
        isDominantPos_apply_type2_of_lt hj_dom hi_dom.lt hij (fun h ↦ absurd h.symm hnot_st),
        by rwa [entry_apply_type2_of_ne Φ₁ hki]⟩
  | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd hM13 id

end StateMove

/-- Subsection 5.1 benchmark showing that the converse direction of `isValid_swap_type2` fails on
`((1, 2), (7))`: `type2 1` followed by `type1 0` is valid, whereas after swapping, `type2 1` becomes
invalid. -/
theorem exampleSwapType2Counterpart :
    let Φ : IntTupleState := ⟨[[1, 2], [7]]⟩
    ValidMoveSeq1To3 Φ [StateMove.type2 1, StateMove.type1 0] (singleTupleState [1, 3, 7]) ∧
    applyMoves [StateMove.type2 1, StateMove.type1 0] Φ = singleTupleState [1, 3, 7] ∧
    (StateMove.type1 0).IsValid Φ ∧
    (StateMove.type2 1).IsInvalid ((StateMove.type1 0).apply Φ) ∧
    applyMoves [StateMove.type1 0, StateMove.type2 1] Φ = singleTupleState [1, 3, 7] := by decide

/-- Every valid sequence of moves of types 1–3 can be reordered so that all `type2` moves appear at
the beginning of the sequence, preserving total length and the final state. -/
theorem ValidMoveSeq1To3.exists_type2_prefix {Φ Ψ : IntTupleState} {ms : List StateMove}
    (hms : ValidMoveSeq1To3 Φ ms Ψ) :
    ∃ ms₂ ms₁₃ : List StateMove,
      ValidMoveSeq1To3 Φ (ms₂ ++ ms₁₃) Ψ ∧
      (∀ M ∈ ms₂, M.isType2) ∧
      (∀ M ∈ ms₁₃, M.isType1 ∨ M.isType3) ∧
      ms₂.length + ms₁₃.length = ms.length := by
  induction ms generalizing Φ with
  | nil =>
    rw [validMoveSeq1To3_nil] at hms; subst hms
    exact ⟨[], [], by simp, by simp, by simp, rfl⟩
  | cons M ms ih =>
    rw [validMoveSeq1To3_cons] at hms
    rcases hms with ⟨hM13, hMV, hms_tail⟩
    obtain ⟨ms₂, ms₁₃, hvalid, h₂, h₁₃, hlen⟩ := ih hms_tail
    by_cases hM2 : M.isType2
    · refine ⟨M :: ms₂, ms₁₃, ?_, ?_, h₁₃, by simp; omega⟩
      · simpa only [List.cons_append, validMoveSeq1To3_cons] using ⟨hM13, hMV, hvalid⟩
      · intro N hN; rcases List.mem_cons.mp hN with rfl | hN
        · exact hM2
        · exact h₂ N hN
    · have hM13' : M.isType1 ∨ M.isType3 := by
        rcases (StateMove.isType1To3_iff M).mp hM13 with h | h | h
        · exact Or.inl h
        · exact absurd h hM2
        · exact Or.inr h
      have hpush : ∀ (ts : List StateMove) (Θ Ξ : IntTupleState),
          (∀ K ∈ ts, K.isType2) → M.IsValid Θ → ValidMoveSeq1To3 (M.apply Θ) ts Ξ →
          ∃ Ξ', ValidMoveSeq1To3 Θ ts Ξ' ∧ M.IsValid Ξ' ∧ M.apply Ξ' = Ξ := by
        intro ts; induction ts with
        | nil =>
          intro Θ Ξ _ hNV hval; rw [validMoveSeq1To3_nil] at hval
          exact ⟨Θ, by simp, hNV, hval⟩
        | cons K ts iht =>
          intro Θ Ξ hts hNV hval
          have hK2 : K.isType2 := hts K List.mem_cons_self
          cases K with
          | type2 idx =>
            rw [validMoveSeq1To3_cons] at hval; rcases hval with ⟨_, hKV, hval_tail⟩
            obtain ⟨hKV0, hNV1, hcomm⟩ := StateMove.isValid_swap_type2 hM13 hNV hKV
            obtain ⟨Ξ', hts0, hM_end, heq_end⟩ := iht ((StateMove.type2 idx).apply Θ) Ξ
              (fun L hL ↦ hts L (List.mem_cons_of_mem _ hL)) hNV1 (hcomm ▸ hval_tail)
            exact ⟨Ξ', by rw [validMoveSeq1To3_cons]; exact ⟨trivial, hKV0, hts0⟩, hM_end, heq_end⟩
          | type1 _ | type3 _ _ | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd hK2 id
      rw [validMoveSeq1To3_append] at hvalid
      obtain ⟨Ξ', hms₂_0, hM_mid, hcomm_ms₂⟩ :=
        hpush ms₂ Φ (applyMoves ms₂ (M.apply Φ)) h₂ hMV hvalid.1
      refine ⟨ms₂, M :: ms₁₃, ?_, h₂, ?_, by simp; omega⟩
      · rw [validMoveSeq1To3_append, hms₂_0.applyMoves_eq, validMoveSeq1To3_cons]
        exact ⟨hms₂_0, hM13, hM_mid, hcomm_ms₂.symm ▸ hvalid.2⟩
      · intro N hN; rcases List.mem_cons.mp hN with rfl | hN
        · exact hM13'
        · exact h₁₃ N hN

/-- **Corollary 20 (, list version).** Any $C^*_{\mathbb{Z},3}$-realizable
integer list `l` can be obtained from `initialState l.length` by a valid sequence of moves of
types 1–3 in which all `type2` moves occur at the beginning. -/
theorem IsCStarZ3RealizableList.exists_type2_prefix {l : List ℤ}
    (h : IsCStarZ3RealizableList l) :
    ∃ ms₂ ms₁₃ : List StateMove,
      ValidMoveSeq1To3 (initialState l.length) (ms₂ ++ ms₁₃) (singleTupleState l) ∧
      (∀ M ∈ ms₂, M.isType2) ∧
      (∀ M ∈ ms₁₃, M.isType1 ∨ M.isType3) := by
  obtain ⟨ms, hms⟩ := (isCStarZ3RealizableList_def l).mp h
  obtain ⟨ms₂, ms₁₃, hval, h₂, h₁₃, _⟩ := hms.exists_type2_prefix
  exact ⟨ms₂, ms₁₃, hval, h₂, h₁₃⟩

/-- **Corollary 20 (, tuple version).** Any $C^*_{\mathbb{Z},3}$-realizable
$n$-tuple `v` can be obtained from `initialState n` by a valid sequence of moves of types 1–3 in
which all `type2` moves occur at the beginning. -/
theorem IsCStarZ3Realizable.exists_type2_prefix {n : ℕ} {v : Fin n → ℤ}
    (h : IsCStarZ3Realizable v) :
    ∃ ms₂ ms₁₃ : List StateMove,
      ValidMoveSeq1To3 (initialState n) (ms₂ ++ ms₁₃) (singleTupleState (List.ofFn v)) ∧
      (∀ M ∈ ms₂, M.isType2) ∧
      (∀ M ∈ ms₁₃, M.isType1 ∨ M.isType3) := by
  obtain ⟨ms₂, ms₁₃, hval, h₂, h₁₃⟩ :=
    IsCStarZ3RealizableList.exists_type2_prefix ((isCStarZ3Realizable_def v).mp h)
  rw [List.length_ofFn] at hval; exact ⟨ms₂, ms₁₃, hval, h₂, h₁₃⟩

private theorem singletonBlock_totalLen {n : ℕ} {Φ : IntTupleState}
    (hsz : Φ.sizes = (initialState n).sizes) : Φ.totalLen = n := by
  rw [← IntTupleState.sizes_sum, hsz, IntTupleState.sizes_sum, initialState_totalLen]

private theorem singletonBlock_type2_valid {n : ℕ} {Φ : IntTupleState}
    (hsz : Φ.sizes = (initialState n).sizes) (hnn : ∀ k < n, 0 ≤ Φ.entry k) {i : ℕ}
    (hi : i < n) : (StateMove.type2 i).IsValid Φ := by
  rw [StateMove.isValid_type2_iff, IntTupleState.isDominantPos_iff]
  refine ⟨by rw [singletonBlock_totalLen hsz]; exact hi, fun j hj ↦ ?_⟩
  rw [IntTupleState.sameTuple_of_sizes_eq hsz, sameTuple_initialState_iff] at hj
  rcases hj with ⟨_, rfl⟩; rw [abs_of_nonneg (hnn i hi)]

private theorem type2_seq_preserves_singletonBlock {n : ℕ} {Φ Θ : IntTupleState}
    {ms : List StateMove} (hms : ValidMoveSeq1To3 Φ ms Θ) (h₂ : ∀ M ∈ ms, M.isType2)
    (hsz : Φ.sizes = (initialState n).sizes) (hnn : ∀ k < n, 0 ≤ Φ.entry k) :
    Θ.sizes = (initialState n).sizes ∧ ∀ k < n, 0 ≤ Θ.entry k := by
  induction ms generalizing Φ with
  | nil => rw [validMoveSeq1To3_nil] at hms; subst hms; exact ⟨hsz, hnn⟩
  | cons M ms ih =>
    rw [validMoveSeq1To3_cons] at hms; rcases hms with ⟨_, hMV, hms_tail⟩
    have hM2 := h₂ M List.mem_cons_self
    cases M with
    | type2 i =>
      have htot := singletonBlock_totalLen hsz
      refine ih hms_tail (fun N hN ↦ h₂ N (List.mem_cons_of_mem _ hN))
        (by rw [StateMove.sizes_apply_of_not_isType1 (by simp), hsz]) (fun k hk ↦ ?_)
      have hkn := hnn k hk
      by_cases hki : k = i
      · subst hki; rw [StateMove.entry_apply_type2_self hMV.lt]; omega
      · rw [StateMove.entry_apply_type2_of_ne Φ hki]; exact hkn
    | type1 _ | type3 _ _ | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd hM2 id

private theorem validMoveSeq1To3_replicate_type2 {n : ℕ} (Φ : IntTupleState)
    (hsz : Φ.sizes = (initialState n).sizes) (hnn : ∀ k < n, 0 ≤ Φ.entry k)
    {i : ℕ} (hi : i < n) (m : ℕ) :
    let Ψ := Φ.setEntry i (Φ.entry i + m)
    ValidMoveSeq1To3 Φ (List.replicate m (StateMove.type2 i)) Ψ ∧
    Ψ.sizes = (initialState n).sizes ∧ ∀ k < n, 0 ≤ Ψ.entry k := by
  induction m generalizing Φ with
  | zero =>
    have hz : Φ.setEntry i (Φ.entry i + (0 : ℕ)) = Φ := by simp
    rw [hz]; exact ⟨by simp, hsz, hnn⟩
  | succ m ih =>
    have hi_lt : i < Φ.totalLen := by rw [singletonBlock_totalLen hsz]; exact hi
    have hv := singletonBlock_type2_valid hsz hnn hi
    have hsz1 : ((StateMove.type2 i).apply Φ).sizes = (initialState n).sizes := by
      rw [StateMove.sizes_apply_of_not_isType1 (by simp), hsz]
    have hnn1 : ∀ k < n, 0 ≤ ((StateMove.type2 i).apply Φ).entry k := fun k hk ↦ by
      have hkn := hnn k hk
      by_cases hki : k = i
      · subst hki; rw [StateMove.entry_apply_type2_self hi_lt]; omega
      · rw [StateMove.entry_apply_type2_of_ne Φ hki]; exact hkn
    obtain ⟨hseq, hsz_end, hnn_end⟩ := ih ((StateMove.type2 i).apply Φ) hsz1 hnn1
    have hset : ((StateMove.type2 i).apply Φ).setEntry i
        (((StateMove.type2 i).apply Φ).entry i + (m : ℤ)) =
        Φ.setEntry i (Φ.entry i + ((m + 1 : ℕ) : ℤ)) := by
      rw [StateMove.apply_type2_eq_setEntry hi_lt, IntTupleState.entry_setEntry_self hi_lt,
        IntTupleState.setEntry_setEntry_same]
      congr 1; push_cast; omega
    rw [hset] at hseq hsz_end hnn_end
    exact ⟨by rw [List.replicate_succ, validMoveSeq1To3_cons]; exact ⟨trivial, hv, hseq⟩,
      hsz_end, hnn_end⟩

private theorem validMoveSeq1To3_flatMap_replicate_type2 {n : ℕ} (a : Fin n → ℕ)
    (l : List (Fin n)) (hl : l.Nodup) (Φ : IntTupleState)
    (hsz : Φ.sizes = (initialState n).sizes) (hnn : ∀ k < n, 0 ≤ Φ.entry k) :
    ∃ Ψ : IntTupleState,
      ValidMoveSeq1To3 Φ (l.flatMap fun k ↦ List.replicate (a k) (StateMove.type2 k.1)) Ψ ∧
      Ψ.sizes = (initialState n).sizes ∧
      (∀ k < n, 0 ≤ Ψ.entry k) ∧
      (∀ k : Fin n, Ψ.entry k.1 = if k ∈ l then Φ.entry k.1 + a k else Φ.entry k.1) := by
  induction l generalizing Φ with
  | nil => exact ⟨Φ, by simp, hsz, hnn, fun k ↦ by simp⟩
  | cons k ks ih =>
    rw [List.nodup_cons] at hl; obtain ⟨hk_nmem, hks⟩ := hl
    obtain ⟨hrep, hsz1, hnn1⟩ := validMoveSeq1To3_replicate_type2 Φ hsz hnn k.2 (a k)
    set Φ₁ := Φ.setEntry k.1 (Φ.entry k.1 + a k)
    obtain ⟨Ψ, htail, hsz2, hnn2, hent⟩ := ih hks Φ₁ hsz1 hnn1
    refine ⟨Ψ, ?_, hsz2, hnn2, fun j ↦ ?_⟩
    · rw [List.flatMap_cons, validMoveSeq1To3_append, hrep.applyMoves_eq]; exact ⟨hrep, htail⟩
    · have htot := singletonBlock_totalLen hsz
      rw [hent j]; simp only [List.mem_cons]
      by_cases hjk : j = k
      · subst hjk; simp only [hk_nmem, ↓reduceIte, true_or]
        dsimp [Φ₁]; rw [IntTupleState.entry_setEntry_self (by omega)]
      · simp only [hjk, false_or]; dsimp [Φ₁]
        rw [IntTupleState.entry_setEntry_of_ne Φ _ (Fin.val_ne_of_ne hjk)]

private theorem flatten_map_singleton {α β : Type*} (l : List α) (f : α → β) :
    (l.map fun x ↦ [f x]).flatten = l.map f := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

private theorem entry_singletonBlock {n : ℕ} (a : Fin n → ℕ) {k : ℕ} (hk : k < n) :
    (⟨(List.ofFn a).map fun x : ℕ ↦ [(x : ℤ)]⟩ : IntTupleState).entry k = (a ⟨k, hk⟩ : ℤ) := by
  set Θ : IntTupleState := ⟨(List.ofFn a).map fun x : ℕ ↦ [(x : ℤ)]⟩
  have hflat : Θ.flatten = List.ofFn fun j : Fin n ↦ (a j : ℤ) := by
    dsimp [Θ]; rw [IntTupleState.flatten_mk, flatten_map_singleton, List.map_ofFn]; rfl
  have htot : Θ.totalLen = n := by simp [IntTupleState.totalLen_def, hflat]
  rw [IntTupleState.entry_eq_getElem (by omega)]; simp [hflat]

/-- **Subsection 8.2:** Every $C^*_{\mathbb{Z},3}$-realizable
$n$-tuple `v` is realized from `initialState n` by a grouped sequence of `a k` copies of
`type2 k` (`0 ≤ k < n`), reaching `⟨(List.ofFn a).map ([·])⟩`, followed solely by valid moves
of types 1 and 3. -/
theorem IsCStarZ3Realizable.exists_grouped_type2_prefix {n : ℕ} {v : Fin n → ℤ}
    (h : IsCStarZ3Realizable v) :
    ∃ (a : Fin n → ℕ) (ms₁₃ : List StateMove),
      let ms₂ := (List.finRange n).flatMap fun k ↦ List.replicate (a k) (StateMove.type2 k.1)
      let Θ : IntTupleState := ⟨(List.ofFn a).map fun x : ℕ ↦ [(x : ℤ)]⟩
      ValidMoveSeq1To3 (initialState n) ms₂ Θ ∧
      ValidMoveSeq1To3 Θ ms₁₃ (singleTupleState (List.ofFn v)) ∧
      ValidMoveSeq1To3 (initialState n) (ms₂ ++ ms₁₃) (singleTupleState (List.ofFn v)) ∧
      (∀ M ∈ ms₂, M.isType2) ∧
      (∀ M ∈ ms₁₃, M.isType1 ∨ M.isType3) := by
  obtain ⟨ms₂₀, ms₁₃, hval, h₂, h₁₃⟩ := h.exists_type2_prefix
  rw [validMoveSeq1To3_append] at hval
  set Θ₀ := applyMoves ms₂₀ (initialState n)
  obtain ⟨hsz, hnn⟩ := type2_seq_preserves_singletonBlock hval.1 h₂ rfl (fun _ _ ↦ by simp)
  let a : Fin n → ℕ := fun k ↦ (Θ₀.entry k.1).toNat
  let Θ : IntTupleState := ⟨(List.ofFn a).map fun x : ℕ ↦ [(x : ℤ)]⟩
  have hΘ_sz : Θ.sizes = (initialState n).sizes := by
    simp [Θ, IntTupleState.sizes_mk, Function.comp_def, List.ofFn_const]
  have hΘ_eq : Θ₀ = Θ := by
    apply IntTupleState.ext_sizes_entry (hsz.trans hΘ_sz.symm); intro k hk
    have hkn : k < n := by rw [← singletonBlock_totalLen hsz]; exact hk
    rw [entry_singletonBlock a hkn]; exact (Int.toNat_of_nonneg (hnn k hkn)).symm
  obtain ⟨Ψ, hseq, hszΨ, _, hentΨ⟩ := validMoveSeq1To3_flatMap_replicate_type2 a
    (List.finRange n) (List.nodup_finRange n) (initialState n) rfl (fun _ _ ↦ by simp)
  have hΨ_eq : Ψ = Θ := by
    apply IntTupleState.ext_sizes_entry (hszΨ.trans hΘ_sz.symm); intro k hk
    have hkn : k < n := by rw [← singletonBlock_totalLen hszΨ]; exact hk
    have he1 := hentΨ ⟨k, hkn⟩
    simp only [List.mem_finRange, ↓reduceIte, initialState_entry, zero_add] at he1
    rw [he1, entry_singletonBlock a hkn]
  subst hΨ_eq
  have hms₁₃ : ValidMoveSeq1To3 Θ ms₁₃ (singleTupleState (List.ofFn v)) := by
    rw [← hΘ_eq]; exact hval.2
  refine ⟨a, ms₁₃, hseq, hms₁₃, ?_, ?_, h₁₃⟩
  · rw [validMoveSeq1To3_append, hseq.applyMoves_eq]; exact ⟨hseq, hms₁₃⟩
  · intro M hM
    simp only [List.mem_flatMap, List.mem_finRange, List.mem_replicate, true_and] at hM
    rcases hM with ⟨k, _, rfl⟩; trivial

/-! ### 3. Subsection 5.2: Swapping a Valid Move of Types 1–3 with an Invalid Move of Type 2 -/

namespace StateMove

/-- **Lemma 21.** Swapping a valid `type1 d` move followed by an
invalid `type2 i` move leaves `type2 i` admissible (valid or invalid), keeps `type1 d` valid on
`(type2 i).apply Φ₁`, and preserves the resulting state. -/
theorem swap_type1_valid_type2_invalid {d i : ℕ} {Φ₁ : IntTupleState}
    (h1 : (type1 d).IsValid Φ₁) (h2 : (type2 i).IsInvalid ((type1 d).apply Φ₁)) :
    (type2 i).IsAdmissible Φ₁ ∧ ((type2 i).IsValid Φ₁ ∨ (type2 i).IsInvalid Φ₁) ∧
      (type1 d).IsValid ((type2 i).apply Φ₁) ∧
      (type1 d).apply ((type2 i).apply Φ₁) = (type2 i).apply ((type1 d).apply Φ₁) := by
  have hi : i < Φ₁.totalLen := by simpa using h2.isAdmissible
  have hcomm := apply_comm_of_not_both_isType1 h1.isAdmissible h2.isAdmissible (by simp)
  refine ⟨hi, if hv : (type2 i).IsValid Φ₁ then Or.inl hv else Or.inr ⟨hi, hv⟩, ?_, hcomm⟩
  rw [isValid_type1_iff, numTuples_apply_of_not_isType1 (by simp)]; exact h1

/-- **Lemma 22.** Structural classification when swapping a valid
`type2 i` move with an invalid `type2 k` move: the moves commute, `k ≠ i`, and either `type2 k` is
invalid on `Φ₁` and `type2 i` is valid on `(type2 k).apply Φ₁`, or `type2 k` is valid on `Φ₁`,
`type2 i` is invalid on `(type2 k).apply Φ₁`, `Φ₁.SameTuple k i`, and `Φ₁.entry k = Φ₁.entry i`. -/
theorem swap_type2_valid_type2_invalid_cases {i k : ℕ} {Φ₁ : IntTupleState}
    (hi : (type2 i).IsValid Φ₁) (hk : (type2 k).IsInvalid ((type2 i).apply Φ₁)) :
    ((type2 i).apply ((type2 k).apply Φ₁) = (type2 k).apply ((type2 i).apply Φ₁)) ∧
    ((type2 k).IsInvalid Φ₁ ∧ (type2 i).IsValid ((type2 k).apply Φ₁) ∨
      (type2 k).IsValid Φ₁ ∧ (type2 i).IsInvalid ((type2 k).apply Φ₁) ∧
        k ≠ i ∧ Φ₁.SameTuple k i ∧ Φ₁.entry k = Φ₁.entry i) := by
  rw [isValid_type2_iff] at hi
  have hk_lt : k < Φ₁.totalLen := by simpa using hk.isAdmissible
  have hki : k ≠ i := fun h ↦ hk.not_isValid (by subst h; exact isDominantPos_apply_type2_self hi)
  refine ⟨apply_comm_of_not_both_isType1 (isAdmissible_type2_iff.mpr hi.lt) hk.isAdmissible
    (by simp), ?_⟩
  by_cases hst : Φ₁.SameTuple k i
  · rcases lt_or_eq_of_le (hi.le hst.symm) with hlt | heq
    · exact Or.inl ⟨⟨hk_lt, fun hk_dom ↦ by have := hk_dom.le hst; omega⟩,
        isDominantPos_apply_type2_of_lt hi hk_lt hki fun _ ↦ hlt⟩
    · right
      have hk_dom : Φ₁.IsDominantPos k := IntTupleState.isDominantPos_iff.mpr
        ⟨hk_lt, fun x hx ↦ heq.symm ▸ hi.abs_le (hst.symm.trans hx)⟩
      refine ⟨hk_dom, ⟨by simpa using hi.lt, fun hi_dom' ↦ ?_⟩, hki, hst, heq⟩
      have h1 := hi_dom'.abs_le ((sameTuple_apply_of_not_isType1 (by simp) Φ₁ i k).mpr hst.symm)
      rw [entry_apply_type2_self hk_lt, entry_apply_type2_of_ne Φ₁ hki.symm] at h1
      have := hk_dom.nonneg; have : Φ₁.entry k + 1 ≤ |Φ₁.entry k + 1| := le_abs_self _; omega
  · refine Or.inl ⟨⟨hk_lt, fun hk_dom ↦ hk.not_isValid ?_⟩,
      isDominantPos_apply_type2_of_lt hi hk_lt hki fun h ↦ absurd h hst⟩
    exact isDominantPos_apply_type2_of_lt hk_dom hi.lt hki.symm fun h ↦ absurd h.symm hst

/-- Swapping a valid `type2 i` move followed by an invalid `type2 k` move never makes both moves
invalid. -/
theorem not_both_isInvalid_swap_type2_valid_type2_invalid {i k : ℕ} {Φ₁ : IntTupleState}
    (hi : (type2 i).IsValid Φ₁) (hk : (type2 k).IsInvalid ((type2 i).apply Φ₁)) :
    (type2 k).IsAdmissible Φ₁ ∧ (type2 i).IsAdmissible ((type2 k).apply Φ₁) ∧
      ¬ ((type2 k).IsInvalid Φ₁ ∧ (type2 i).IsInvalid ((type2 k).apply Φ₁)) := by
  have ⟨_, hcases⟩ := swap_type2_valid_type2_invalid_cases hi hk
  have hadm := isAdmissible_swap_of_not_last_type1 hi.isAdmissible hk.isAdmissible (by simp)
  refine ⟨hadm.1, hadm.2, fun ⟨hk_inv, hi_inv⟩ ↦ ?_⟩
  rcases hcases with ⟨_, hi_val⟩ | ⟨hk_val, _⟩
  · exact hi_inv.not_isValid hi_val
  · exact hk_inv.not_isValid hk_val

/-- **Lemma 23.** Structural classification when swapping a valid
`type3 i j` move with an invalid `type2 k` move for `k ≠ j`: the moves commute, and either
`type2 k` is invalid on `Φ₁` and `type3 i j` is valid on `(type2 k).apply Φ₁`, or `type2 k` is
valid on `Φ₁`, `type3 i j` is invalid on `(type2 k).apply Φ₁`, `k ≠ i`, `Φ₁.SameTuple k i`, and
`Φ₁.entry k = Φ₁.entry i`. -/
theorem swap_type3_valid_type2_invalid_cases {i j k : ℕ} {Φ₁ : IntTupleState}
    (h3 : (type3 i j).IsValid Φ₁) (hk : (type2 k).IsInvalid ((type3 i j).apply Φ₁))
    (hkj : k ≠ j) :
    ((type3 i j).apply ((type2 k).apply Φ₁) = (type2 k).apply ((type3 i j).apply Φ₁)) ∧
    ((type2 k).IsInvalid Φ₁ ∧ (type3 i j).IsValid ((type2 k).apply Φ₁) ∨
      (type2 k).IsValid Φ₁ ∧ (type3 i j).IsInvalid ((type2 k).apply Φ₁) ∧
        k ≠ i ∧ Φ₁.SameTuple k i ∧ Φ₁.entry k = Φ₁.entry i) := by
  have hk_lt : k < Φ₁.totalLen := by simpa using hk.isAdmissible
  have hcomm := apply_comm_of_not_both_isType1 h3.isAdmissible hk.isAdmissible (by simp)
  rcases h3 with ⟨hij, hst_ij, hi_dom, hj0⟩
  have hki : k ≠ i := fun h ↦ hk.not_isValid <| by
    subst h; rw [isValid_type2_iff, IntTupleState.isDominantPos_iff]
    refine ⟨by simpa using hk_lt, fun x hx ↦ ?_⟩
    have hx0 : Φ₁.SameTuple k x := (sameTuple_apply_of_not_isType1 (by simp) Φ₁ k x).mp hx
    rw [entry_apply_type3 hst_ij.left_lt hst_ij.right_lt hij,
      entry_apply_type3 hst_ij.left_lt hst_ij.right_lt hij]; simp only [↓reduceIte]
    by_cases hxk : x = k
    · subst hxk; simp only [↓reduceIte]; rw [abs_of_nonneg (by have := hi_dom.nonneg; omega)]
    · by_cases hxj : x = j
      · subst hxj; simp only [hxk, ↓reduceIte]
        have := hi_dom.abs_le hst_ij; rw [abs_of_nonpos hj0] at this
        rw [abs_of_neg (by omega)]; omega
      · simp only [hxk, hxj, ↓reduceIte]; have := hi_dom.abs_le hx0; omega
  have hst_ij' : ((type2 k).apply Φ₁).SameTuple i j :=
    (sameTuple_apply_of_not_isType1 (by simp) Φ₁ i j).mpr hst_ij
  have hj0' : ((type2 k).apply Φ₁).entry j ≤ 0 := by rwa [entry_apply_type2_of_ne Φ₁ hkj.symm]
  refine ⟨hcomm, ?_⟩
  by_cases hst_ki : Φ₁.SameTuple k i
  · rcases lt_or_eq_of_le (hi_dom.le hst_ki.symm) with hlt | heq
    · exact Or.inl ⟨⟨hk_lt, fun hk_dom ↦ by have := hk_dom.le hst_ki; omega⟩,
        ⟨hij, hst_ij', isDominantPos_apply_type2_of_lt hi_dom hk_lt hki fun _ ↦ hlt, hj0'⟩⟩
    · right
      have hk_dom : Φ₁.IsDominantPos k := IntTupleState.isDominantPos_iff.mpr
        ⟨hk_lt, fun x hx ↦ heq.symm ▸ hi_dom.abs_le (hst_ki.symm.trans hx)⟩
      refine ⟨hk_dom, ⟨⟨by simpa using hst_ij.left_lt, by simpa using hst_ij.right_lt, hij⟩,
        fun h3' ↦ ?_⟩, hki, hst_ki, heq⟩
      have h1 := h3'.2.2.1.abs_le
        ((sameTuple_apply_of_not_isType1 (by simp) Φ₁ i k).mpr hst_ki.symm)
      rw [entry_apply_type2_self hk_lt, entry_apply_type2_of_ne Φ₁ hki.symm] at h1
      have := hk_dom.nonneg; have : Φ₁.entry k + 1 ≤ |Φ₁.entry k + 1| := le_abs_self _; omega
  · refine Or.inl ⟨⟨hk_lt, fun hk_dom ↦ hk.not_isValid ?_⟩,
      ⟨hij, hst_ij', isDominantPos_apply_type2_of_lt hi_dom hk_lt hki fun h ↦ absurd h hst_ki,
        hj0'⟩⟩
    rw [isValid_type2_iff, IntTupleState.isDominantPos_iff]
    refine ⟨by simpa using hk_lt, fun x hx ↦ ?_⟩
    have hx0 : Φ₁.SameTuple k x := (sameTuple_apply_of_not_isType1 (by simp) Φ₁ k x).mp hx
    have hxi : x ≠ i := fun h ↦ hst_ki (h ▸ hx0)
    have hxj : x ≠ j := fun h ↦ hst_ki ((h ▸ hx0).trans hst_ij.symm)
    rw [entry_apply_type3 hst_ij.left_lt hst_ij.right_lt hij,
      entry_apply_type3 hst_ij.left_lt hst_ij.right_lt hij]
    simpa [hxi, hxj, hki, hkj] using hk_dom.abs_le hx0

/-- Swapping a valid `type3 i j` move followed by an invalid `type2 k` move with `k ≠ j` never makes
both moves invalid. -/
theorem not_both_isInvalid_swap_type3_valid_type2_invalid {i j k : ℕ} {Φ₁ : IntTupleState}
    (h3 : (type3 i j).IsValid Φ₁) (hk : (type2 k).IsInvalid ((type3 i j).apply Φ₁))
    (hkj : k ≠ j) :
    (type2 k).IsAdmissible Φ₁ ∧ (type3 i j).IsAdmissible ((type2 k).apply Φ₁) ∧
      ¬ ((type2 k).IsInvalid Φ₁ ∧ (type3 i j).IsInvalid ((type2 k).apply Φ₁)) := by
  have ⟨_, hcases⟩ := swap_type3_valid_type2_invalid_cases h3 hk hkj
  have hadm := isAdmissible_swap_of_not_last_type1 h3.isAdmissible hk.isAdmissible (by simp)
  refine ⟨hadm.1, hadm.2, fun ⟨hk_inv, h3_inv⟩ ↦ ?_⟩
  rcases hcases with ⟨_, h3_val⟩ | ⟨hk_val, _⟩
  · exact h3_inv.not_isValid h3_val
  · exact hk_inv.not_isValid hk_val

/-- **Corollary 24.** Trichotomy when swapping a valid move `M` of
types 1–3 (`M ≠ type3 i k`) with an invalid `type2 k` move: the moves commute, and after swapping
either (a) both moves are valid, (b) `type2 k` is valid and `M` is invalid, or (c) `type2 k` is
invalid and `M` is valid. -/
theorem swap_valid_type2_invalid_trichotomy {M : StateMove} {k : ℕ} {Φ₁ : IntTupleState}
    (hM13 : M.isType1To3) (hne : ∀ i, M ≠ type3 i k)
    (hM : M.IsValid Φ₁) (hk : (type2 k).IsInvalid (M.apply Φ₁)) :
    M.apply ((type2 k).apply Φ₁) = (type2 k).apply (M.apply Φ₁) ∧
      (((type2 k).IsValid Φ₁ ∧ M.IsValid ((type2 k).apply Φ₁)) ∨
        ((type2 k).IsValid Φ₁ ∧ M.IsInvalid ((type2 k).apply Φ₁)) ∨
        ((type2 k).IsInvalid Φ₁ ∧ M.IsValid ((type2 k).apply Φ₁))) := by
  cases M with
  | type1 d =>
    obtain ⟨_, hor, hd_val, hcomm⟩ := swap_type1_valid_type2_invalid hM hk
    exact ⟨hcomm, hor.elim (fun hv ↦ Or.inl ⟨hv, hd_val⟩) (fun hi ↦ Or.inr (Or.inr ⟨hi, hd_val⟩))⟩
  | type2 i =>
    obtain ⟨hcomm, hcases⟩ := swap_type2_valid_type2_invalid_cases hM hk
    exact ⟨hcomm, hcases.elim (fun h ↦ Or.inr (Or.inr h))
      (fun ⟨hv, hi, _⟩ ↦ Or.inr (Or.inl ⟨hv, hi⟩))⟩
  | type3 i j =>
    obtain ⟨hcomm, hcases⟩ := swap_type3_valid_type2_invalid_cases hM hk (fun h ↦ hne i (h ▸ rfl))
    exact ⟨hcomm, hcases.elim (fun h ↦ Or.inr (Or.inr h))
      (fun ⟨hv, hi, _⟩ ↦ Or.inr (Or.inl ⟨hv, hi⟩))⟩
  | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd hM13 id

/-- Swapping a valid move `M` of types 1–3 (`M ≠ type3 i k`) with an invalid `type2 k` move never
produces two invalid moves. -/
theorem not_both_isInvalid_swap_valid_type2_invalid {M : StateMove} {k : ℕ} {Φ₁ : IntTupleState}
    (hM13 : M.isType1To3) (hne : ∀ i, M ≠ type3 i k)
    (hM : M.IsValid Φ₁) (hk : (type2 k).IsInvalid (M.apply Φ₁)) :
    (type2 k).IsAdmissible Φ₁ ∧ M.IsAdmissible ((type2 k).apply Φ₁) ∧
      ¬ ((type2 k).IsInvalid Φ₁ ∧ M.IsInvalid ((type2 k).apply Φ₁)) := by
  have hadm := isAdmissible_swap_of_not_last_type1 hM.isAdmissible hk.isAdmissible (by simp)
  obtain ⟨_, htri⟩ := swap_valid_type2_invalid_trichotomy hM13 hne hM hk
  refine ⟨hadm.1, hadm.2, fun ⟨hk_inv, hM_inv⟩ ↦ ?_⟩
  rcases htri with ⟨hk_val, _⟩ | ⟨hk_val, _⟩ | ⟨_, hM_val⟩
  · exact hk_inv.not_isValid hk_val
  · exact hk_inv.not_isValid hk_val
  · exact hM_inv.not_isValid hM_val

end StateMove

/-- Sharpness benchmark for the `k ≠ j` hypothesis in
`not_both_isInvalid_swap_type3_valid_type2_invalid`: on `(0, 1)`, `type3 1 0` is valid and `type2 0`
is invalid after it, while after swapping both `type2 0` and `type3 1 0` become invalid. -/
theorem exampleSwapType3Type2SameTarget :
    let Φ := singleTupleState [0, 1]
    (StateMove.type3 1 0).IsValid Φ ∧
    (StateMove.type2 0).IsInvalid ((StateMove.type3 1 0).apply Φ) ∧
    (StateMove.type2 0).IsInvalid Φ ∧
    (StateMove.type3 1 0).IsInvalid ((StateMove.type2 0).apply Φ) ∧
    applyMoves [StateMove.type3 1 0, StateMove.type2 0] Φ = singleTupleState [0, 2] ∧
    applyMoves [StateMove.type2 0, StateMove.type3 1 0] Φ = singleTupleState [0, 2] := by decide

/-- **Section 7 Case 6B backward-bubbling procedure.** Algorithmic backward-bubbling of an invalid
`type2 j` move across a `ValidMoveSeq1To3 Φ₀ ms Φ_k` containing no `type3 g j` move, when
`type2 j` is valid on `Φ₀` and invalid on `Φ_k`: either `ms ++ [type2 j]` reorders into a valid
sequence of moves of types 1–3 from `Φ₀` to `(type2 j).apply Φ_k`, or `ms` decomposes as
`pfx ++ [M_p] ++ sfx` where `M_p` is `type2 g` or `type3 g h` (`g ≠ j`, `h ≠ j`) at
`Φ_p = applyMoves pfx Φ₀` with `Φ_p.SameTuple j g` and `Φ_p.entry j = Φ_p.entry g`. -/
theorem exists_bubble_invalid_type2 {Φ₀ Φ_k : IntTupleState} {ms : List StateMove} {j : ℕ}
    (hms : ValidMoveSeq1To3 Φ₀ ms Φ_k) (hno3 : ∀ g, StateMove.type3 g j ∉ ms)
    (hj_start : (StateMove.type2 j).IsValid Φ₀)
    (hj_end : (StateMove.type2 j).IsInvalid Φ_k) :
    (∃ ms', ValidMoveSeq1To3 Φ₀ ms' ((StateMove.type2 j).apply Φ_k)) ∨
    ∃ pfx M_p sfx, ms = pfx ++ [M_p] ++ sfx ∧
      (let Φ_p := applyMoves pfx Φ₀;
        (StateMove.type2 j).IsValid Φ_p ∧
        M_p.IsInvalid ((StateMove.type2 j).apply Φ_p) ∧
        ValidMoveSeq1To3 (M_p.apply ((StateMove.type2 j).apply Φ_p)) sfx
          ((StateMove.type2 j).apply Φ_k) ∧
        ((∃ g, M_p = StateMove.type2 g ∧ j ≠ g ∧ Φ_p.SameTuple j g ∧
            Φ_p.entry j = Φ_p.entry g) ∨
          (∃ g h, M_p = StateMove.type3 g h ∧ j ≠ g ∧ j ≠ h ∧ Φ_p.SameTuple j g ∧
            Φ_p.entry j = Φ_p.entry g))) := by
  let Outcome (ls : List StateMove) (Ψ_k : IntTupleState) : Prop :=
    (∃ ms', ValidMoveSeq1To3 Φ₀ ms' ((StateMove.type2 j).apply Ψ_k)) ∨
    ∃ pfx M_p sfx, ls = pfx ++ [M_p] ++ sfx ∧ let Φ_p := applyMoves pfx Φ₀;
      (StateMove.type2 j).IsValid Φ_p ∧ M_p.IsInvalid ((StateMove.type2 j).apply Φ_p) ∧
      ValidMoveSeq1To3 (M_p.apply ((StateMove.type2 j).apply Φ_p)) sfx
        ((StateMove.type2 j).apply Ψ_k) ∧
      ((∃ g, M_p = StateMove.type2 g ∧ j ≠ g ∧ Φ_p.SameTuple j g ∧ Φ_p.entry j = Φ_p.entry g) ∨
        (∃ g h, M_p = StateMove.type3 g h ∧ j ≠ g ∧ j ≠ h ∧ Φ_p.SameTuple j g ∧
          Φ_p.entry j = Φ_p.entry g))
  suffices ∀ (rev : List StateMove) (Ψ_k : IntTupleState),
      ValidMoveSeq1To3 Φ₀ rev.reverse Ψ_k → (∀ g, StateMove.type3 g j ∉ rev.reverse) →
      (StateMove.type2 j).IsInvalid Ψ_k → Outcome rev.reverse Ψ_k by
    simpa [Outcome] using this ms.reverse Φ_k (by simpa) (by simpa) hj_end
  intro rev; induction rev with
  | nil =>
    intro Ψ_k hval _ hj0; simp only [List.reverse_nil, validMoveSeq1To3_nil] at hval
    subst hval; exact absurd hj_start hj0.not_isValid
  | cons M rev ih =>
    intro Ψ_k; simp only [List.reverse_cons]; intro hval hno hj_inv
    rw [validMoveSeq1To3_append] at hval; rcases hval with ⟨hinit, htail⟩
    rw [validMoveSeq1To3_cons, validMoveSeq1To3_nil] at htail
    rcases htail with ⟨hM13, hMV, hM_eq⟩
    set Ψ := applyMoves rev.reverse Φ₀; subst hM_eq
    have hcont (hj_Ψ : (StateMove.type2 j).IsInvalid Ψ)
        (hMV' : M.IsValid ((StateMove.type2 j).apply Ψ))
        (hcomm : M.apply ((StateMove.type2 j).apply Ψ) = (StateMove.type2 j).apply (M.apply Ψ)) :
        Outcome (rev.reverse ++ [M]) (M.apply Ψ) := by
      rcases ih Ψ hinit (fun g hm ↦ hno g (by simp [hm])) hj_Ψ with ⟨ms', hms'⟩ |
          ⟨pfx, M_p, sfx, hEq, hj_p, hMp_inv, hsfx, hcases⟩
      · refine Or.inl ⟨ms' ++ [M], ?_⟩
        rw [validMoveSeq1To3_append, hms'.applyMoves_eq, validMoveSeq1To3_cons,
          validMoveSeq1To3_nil]
        exact ⟨hms', hM13, hMV', hcomm⟩
      · refine Or.inr ⟨pfx, M_p, sfx ++ [M], by simp [hEq], hj_p, hMp_inv, ?_, hcases⟩
        rw [validMoveSeq1To3_append, hsfx.applyMoves_eq, validMoveSeq1To3_cons,
          validMoveSeq1To3_nil]
        exact ⟨hsfx, hM13, hMV', hcomm⟩
    cases M with
    | type1 d =>
      obtain ⟨_, hor, hd_val, hcomm⟩ := StateMove.swap_type1_valid_type2_invalid hMV hj_inv
      rcases hor with hj_val | hj_Ψ
      · refine Or.inl ⟨rev.reverse ++ [StateMove.type2 j, StateMove.type1 d], ?_⟩
        rw [validMoveSeq1To3_append, hinit.applyMoves_eq, validMoveSeq1To3_cons,
          validMoveSeq1To3_cons, validMoveSeq1To3_nil]
        exact ⟨hinit, trivial, hj_val, trivial, hd_val, hcomm⟩
      · exact hcont hj_Ψ hd_val hcomm
    | type2 g =>
      obtain ⟨hcomm, hcases⟩ := StateMove.swap_type2_valid_type2_invalid_cases hMV hj_inv
      rcases hcases with ⟨hj_Ψ, hg_val⟩ | ⟨hj_val, hg_inv, hjg, hst, heq⟩
      · exact hcont hj_Ψ hg_val hcomm
      · refine Or.inr ⟨rev.reverse, StateMove.type2 g, [], by simp, hj_val, hg_inv, ?_,
          Or.inl ⟨g, rfl, hjg, hst, heq⟩⟩
        rw [validMoveSeq1To3_nil]; exact hcomm
    | type3 g h =>
      have hjh : j ≠ h := fun heq ↦ hno g (by subst heq; simp)
      obtain ⟨hcomm, hcases⟩ := StateMove.swap_type3_valid_type2_invalid_cases hMV hj_inv hjh
      rcases hcases with ⟨hj_Ψ, h3_val⟩ | ⟨hj_val, h3_inv, hjg, hst, heq⟩
      · exact hcont hj_Ψ h3_val hcomm
      · refine Or.inr ⟨rev.reverse, StateMove.type3 g h, [], by simp, hj_val, h3_inv, ?_,
          Or.inr ⟨g, h, rfl, hjg, hjh, hst, heq⟩⟩
        rw [validMoveSeq1To3_nil]; exact hcomm
    | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd hM13 id

end Papers.arxiv_2401_07857
