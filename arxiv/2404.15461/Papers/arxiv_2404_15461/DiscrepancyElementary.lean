module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nino Guallart, "Modal Semantics for
   Reasoning with Probability and Uncertainty", arXiv:2404.15461 (v1),
   https://arxiv.org/abs/2404.15461. Original paper copyright (c) 2024 Nino Guallart, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Capacity.BasicProbAssignment
public import Papers.arxiv_2404_15461.ElementarySets

import Mathlib.Data.Fintype.Powerset

/-!
# Counterexamples for Elementary-Set Disjointness, Core Decomposition, and Additivity

This module formalizes machine-checked counterexamples and sharpness witnesses under standard Lean
axioms for the elementary-set and certainty-core discrepancies in Section 5 of Nino Guallart,
*Modal Semantics for Reasoning with Probability and Uncertainty* (`arXiv:2404.15461v1`,
`main.tex`), all constructed on finite nonempty world carriers using
Dempster–Shafer belief functions and belief neighbourhood frames satisfying the standing assumptions
of the paper:

1. **Overlapping elementary sets in $N_{> 0}(w)^{\mathcal{NC}}$**:
   `BeliefNbhdFrame.erratum3Frame` on `Fin 3` (with basic probability assignment `1 / 2` on
   `{0, 1}` and `1 / 2` on `{1, 2}`) has `elementarySets 0 = {{0, 1}, {1, 2}}`
   (`BeliefNbhdFrame.erratum3Frame_elementarySets`), which overlap at `1` and are not pairwise
   disjoint (`BeliefNbhdFrame.erratum3_not_pairwiseDisjoint_elementarySets`).
2. **Strict inclusion $\bigcup N_{> 0}(w)^{\mathcal{NC}} \subsetneq \bigcap N_1(w)$**:
   `BeliefNbhdFrame.erratum4Frame` on `Fin 2` (with basic probability assignment `1 / 2` on `{0}`
   and `1 / 2` on `Set.univ`) has pairwise-disjoint elementary sets `{{0}}` and certainty core
   `(erratum4Frame.nbhdGe 1).core 0 = Set.univ`, witnessing `(erratum4Frame.nbhdGe 1).core 0 ≠
   ⋃₀ (erratum4Frame.elementarySets 0)` (`BeliefNbhdFrame.erratum4_core_ne_sUnion_elementarySets`).
3. **Non-additive belief neighbourhood frames with unit elementary-belief sum**:
   `BeliefNbhdFrame.erratum5Frame` on `Fin 3` (with basic probability assignment `2 / 5` on
   `{0, 1}` and `3 / 5` on `{2}`) has pairwise-disjoint elementary sets `{{0, 1}, {2}}` whose
   beliefs sum to `1` at every world and certainty core `Set.univ`, yet is not additive
   (`BeliefNbhdFrame.erratum5_not_isAdditive`).

## Main declarations

- `Papers.arxiv_2404_15461.BeliefNbhdFrame.erratum3Mass`, `BeliefNbhdFrame.erratum3Frame`,
  `BeliefNbhdFrame.erratum3Frame_elementarySets`,
  `BeliefNbhdFrame.erratum3_not_pairwiseDisjoint_elementarySets`: three-world belief frame with
  overlapping elementary sets.
- `Papers.arxiv_2404_15461.BeliefNbhdFrame.erratum4Mass`, `BeliefNbhdFrame.erratum4Frame`,
  `BeliefNbhdFrame.erratum4Frame_core_nbhdGe_one`,
  `BeliefNbhdFrame.erratum4Frame_elementarySets`,
  `BeliefNbhdFrame.erratum4_pairwiseDisjoint_elementarySets`,
  `BeliefNbhdFrame.erratum4_core_ne_sUnion_elementarySets`: two-world belief frame whose certainty
  core strictly contains the union of its elementary sets.
- `Papers.arxiv_2404_15461.BeliefNbhdFrame.erratum5Mass`, `BeliefNbhdFrame.erratum5Frame`,
  `BeliefNbhdFrame.erratum5Frame_elementarySets`,
  `BeliefNbhdFrame.erratum5_pairwiseDisjoint_elementarySets`,
  `BeliefNbhdFrame.erratum5_tsum_elementarySets_eq_one`,
  `BeliefNbhdFrame.erratum5Frame_core_nbhdGe_one`,
  `BeliefNbhdFrame.erratum5_not_isAdditive`: three-world non-additive partition belief frame whose
  elementary-set beliefs sum to `1`.

## Source correspondence

- `main.tex`, Section 5 (`\label{sec:NMC}`, lines 440–445):
  `BeliefNbhdFrame.erratum3Mass`, `BeliefNbhdFrame.erratum3Frame`,
  `BeliefNbhdFrame.erratum3Frame_elementarySets`,
  `BeliefNbhdFrame.erratum3_not_pairwiseDisjoint_elementarySets`.
- `main.tex`, Section 5 (`\label{decomp-core}`, lines 475–485):
  `BeliefNbhdFrame.erratum4Mass`, `BeliefNbhdFrame.erratum4Frame`,
  `BeliefNbhdFrame.erratum4Frame_core_nbhdGe_one`,
  `BeliefNbhdFrame.erratum4Frame_elementarySets`,
  `BeliefNbhdFrame.erratum4_pairwiseDisjoint_elementarySets`,
  `BeliefNbhdFrame.erratum4_core_ne_sUnion_elementarySets`.
- `main.tex`, Section 5 (`\label{moon-zappa}`, lines 505–511):
  `BeliefNbhdFrame.erratum5Mass`, `BeliefNbhdFrame.erratum5Frame`,
  `BeliefNbhdFrame.erratum5Frame_elementarySets`,
  `BeliefNbhdFrame.erratum5_pairwiseDisjoint_elementarySets`,
  `BeliefNbhdFrame.erratum5_tsum_elementarySets_eq_one`,
  `BeliefNbhdFrame.erratum5Frame_core_nbhdGe_one`,
  `BeliefNbhdFrame.erratum5_not_isAdditive`.

## Formalization Notes

- **Section 5, line 440 (disjointness of elementary sets)**: minimal positive-belief subsets form a
  `⊆`-antichain, which need not be pairwise disjoint when non-singleton focal elements overlap.
- **Section 5, `\label{decomp-core}` (lines 475–485)**: in line 480, `b(w, A) = 0` does not imply
  `b(w, \bigcap N_1(w) \setminus A) = 1` when a non-minimal focal element (such as `W` itself) has
  positive mass; consequently `\bigcup N_{> 0}(w)^{\mathcal{NC}}` can be a proper subset of
  `\bigcap N_1(w)` even when elementary sets are pairwise disjoint.
- **Section 5, `\label{moon-zappa}` (lines 505–511)**: unit sum of beliefs over
  `N_{> 0}(w)^{\mathcal{NC}}` holds whenever all focal elements are pairwise incomparable (for
  example a partition with a multi-world block `{0, 1}`), without forcing singletons or additivity;
  additivity requires in addition that every elementary set be a singleton.
-/

@[expose] public section

namespace Papers.arxiv_2404_15461

namespace BeliefNbhdFrame

/-! ### Shared Two-Focal-Set Mass Helpers -/

section TwoFocalHelpers

private lemma indicator_singleton_nonneg_aux {α : Type*} (x : α) {c : ℝ} (hc : 0 ≤ c) (y : α) :
    0 ≤ Set.indicator {x} (fun _ ↦ c) y := by
  by_cases hy : y = x
  · subst hy; simp [hc]
  · simp [hy]

private lemma sum_indicator_singleton_aux {α : Type*} [Fintype α] (x : α) (c : ℝ) :
    (∑ y : α, Set.indicator {x} (fun _ ↦ c) y) = c := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; exact Set.indicator_of_notMem hy _
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

private lemma sum_subset_indicator_singleton_aux {W : Type*} [Fintype (Set W)] (S X : Set W)
    (c : ℝ) :
    (∑ B : Set W, Set.indicator {B : Set W | B ⊆ X} (Set.indicator {S} (fun _ ↦ c)) B) =
      Set.indicator {T : Set W | T ⊆ X} (fun _ ↦ c) S := by
  rw [Finset.sum_eq_single S]
  · by_cases hSX : S ⊆ X <;> simp [hSX]
  · intro B _ hBS
    by_cases hBX : B ⊆ X
    · rw [Set.indicator_of_mem hBX, Set.indicator_of_notMem hBS]
    · exact Set.indicator_of_notMem hBX _
  · intro hS; exact False.elim (hS (Finset.mem_univ S))

private lemma isBasicProbAssignment_twoFocal {W : Type*} [Finite W] {S₁ S₂ : Set W}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsum : c₁ + c₂ = 1) :
    MeasureTheory.IsBasicProbAssignment
      (fun A ↦ Set.indicator {S₁} (fun _ ↦ c₁) A + Set.indicator {S₂} (fun _ ↦ c₂) A) := by
  classical
  cases nonempty_fintype (Set W)
  rw [MeasureTheory.isBasicProbAssignment_iff]
  refine ⟨?_, fun A ↦ add_nonneg (indicator_singleton_nonneg_aux S₁ hc₁ A)
    (indicator_singleton_nonneg_aux S₂ hc₂ A), ?_⟩
  · have h1 : (∅ : Set W) ∉ ({S₁} : Set (Set W)) :=
      fun h ↦ hS₁.ne_empty (Set.mem_singleton_iff.mp h).symm
    have h2 : (∅ : Set W) ∉ ({S₂} : Set (Set W)) :=
      fun h ↦ hS₂.ne_empty (Set.mem_singleton_iff.mp h).symm
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
  · rw [tsum_fintype]
    simp only [Finset.sum_add_distrib, sum_indicator_singleton_aux]
    exact hsum

private lemma beliefOfMass_twoFocal_eq {W : Type*} [Finite W] (S₁ S₂ : Set W) (c₁ c₂ : ℝ)
    (X : Set W) :
    MeasureTheory.beliefOfMass
      (fun A ↦ Set.indicator {S₁} (fun _ ↦ c₁) A + Set.indicator {S₂} (fun _ ↦ c₂) A) X =
      Set.indicator {T : Set W | T ⊆ X} (fun _ ↦ c₁) S₁ +
      Set.indicator {T : Set W | T ⊆ X} (fun _ ↦ c₂) S₂ := by
  classical
  cases nonempty_fintype (Set W)
  rw [MeasureTheory.beliefOfMass_def, tsum_fintype]
  have hsp : ∀ B : Set W,
      Set.indicator {B : Set W | B ⊆ X}
        (fun A ↦ Set.indicator {S₁} (fun _ ↦ c₁) A + Set.indicator {S₂} (fun _ ↦ c₂) A) B =
        Set.indicator {B : Set W | B ⊆ X} (Set.indicator {S₁} (fun _ ↦ c₁)) B +
        Set.indicator {B : Set W | B ⊆ X} (Set.indicator {S₂} (fun _ ↦ c₂)) B := by
    intro B
    by_cases hBX : B ⊆ X <;> simp [hBX]
  simp_rw [hsp, Finset.sum_add_distrib, sum_subset_indicator_singleton_aux]

private lemma elementarySets_eq_pair_of_twoFocal {W : Type*} (F : BeliefNbhdFrame W) (w : W)
    {S₁ S₂ : Set W} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn12 : ¬ S₁ ⊆ S₂) (hn21 : ¬ S₂ ⊆ S₁)
    (heval : ∀ X : Set W, F.b w X =
      Set.indicator {T : Set W | T ⊆ X} (fun _ ↦ c₁) S₁ +
      Set.indicator {T : Set W | T ⊆ X} (fun _ ↦ c₂) S₂) :
    F.elementarySets w = {S₁, S₂} := by
  have hb_pos_iff : ∀ X : Set W, 0 < F.b w X ↔ S₁ ⊆ X ∨ S₂ ⊆ X := by
    intro X
    rw [heval X]
    by_cases h1 : S₁ ⊆ X <;> by_cases h2 : S₂ ⊆ X <;>
      simp only [Set.mem_ofPred_eq, h1, h2, Set.indicator_of_mem, Set.indicator_of_notMem,
        not_false_eq_true, or_true, true_or, or_self, iff_true, iff_false, not_lt]
    · linarith
    · linarith
    · linarith
    · linarith
  ext E
  rw [mem_elementarySets_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hpos, hmin⟩
    rcases (hb_pos_iff E).mp hpos with h1 | h2
    · left
      by_contra hne
      have hS1pos : 0 < F.b w S₁ := (hb_pos_iff S₁).mpr (Or.inl Set.Subset.rfl)
      linarith [hmin S₁ (ssubset_of_subset_of_ne h1 (Ne.symm hne))]
    · right
      by_contra hne
      have hS2pos : 0 < F.b w S₂ := (hb_pos_iff S₂).mpr (Or.inr Set.Subset.rfl)
      linarith [hmin S₂ (ssubset_of_subset_of_ne h2 (Ne.symm hne))]
  · rintro (hE | hE)
    · rw [hE]
      refine ⟨(hb_pos_iff S₁).mpr (Or.inl Set.Subset.rfl), fun Y hY ↦ ?_⟩
      apply le_antisymm _ (F.b_nonneg w Y)
      rw [← not_lt, hb_pos_iff Y]
      rintro (h1 | h2)
      · exact hY.not_subset h1
      · exact hn21 (h2.trans hY.subset)
    · rw [hE]
      refine ⟨(hb_pos_iff S₂).mpr (Or.inr Set.Subset.rfl), fun Y hY ↦ ?_⟩
      apply le_antisymm _ (F.b_nonneg w Y)
      rw [← not_lt, hb_pos_iff Y]
      rintro (h1 | h2)
      · exact hn12 (h1.trans hY.subset)
      · exact hY.not_subset h2

end TwoFocalHelpers

/-! ### Discrepancy 3: Overlapping Elementary Sets in $N_{> 0}(w)^{\mathcal{NC}}$ -/

/-- Basic probability assignment on `Fin 3` assigning `1 / 2` to `{0, 1}`, `1 / 2` to `{1, 2}`, and
`0` to all other subsets. -/
noncomputable def erratum3Mass (A : Set (Fin 3)) : ℝ :=
  Set.indicator {{0, 1}} (fun _ ↦ 1 / 2) A +
  Set.indicator {{1, 2}} (fun _ ↦ 1 / 2) A

/-- Definitional expansion of `BeliefNbhdFrame.erratum3Mass`. -/
lemma erratum3Mass_def (A : Set (Fin 3)) :
    erratum3Mass A =
      Set.indicator {{0, 1}} (fun _ ↦ 1 / 2) A +
      Set.indicator {{1, 2}} (fun _ ↦ 1 / 2) A := rfl

/-- `BeliefNbhdFrame.erratum3Mass` is a Shafer basic probability assignment on `Fin 3`. -/
theorem isBasicProbAssignment_erratum3Mass :
    MeasureTheory.IsBasicProbAssignment erratum3Mass :=
  isBasicProbAssignment_twoFocal (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num)

/-- Three-world belief neighbourhood frame on `Fin 3` induced by `BeliefNbhdFrame.erratum3Mass`. -/
noncomputable def erratum3Frame : BeliefNbhdFrame (Fin 3) where
  b _ := MeasureTheory.beliefOfMass erratum3Mass
  isBelief _ := isBasicProbAssignment_erratum3Mass.isBeliefFunction_beliefOfMass

/-- Definitional expansion of `BeliefNbhdFrame.erratum3Frame`. -/
lemma erratum3Frame_def :
    erratum3Frame.b = fun _ ↦ MeasureTheory.beliefOfMass erratum3Mass := rfl

/-- Closed-form belief evaluation on `BeliefNbhdFrame.erratum3Frame`. -/
theorem erratum3Frame_b_eq (w : Fin 3) (X : Set (Fin 3)) :
    erratum3Frame.b w X =
      Set.indicator {T : Set (Fin 3) | T ⊆ X} (fun _ ↦ 1 / 2) {0, 1} +
      Set.indicator {T : Set (Fin 3) | T ⊆ X} (fun _ ↦ 1 / 2) {1, 2} :=
  beliefOfMass_twoFocal_eq {0, 1} {1, 2} (1 / 2) (1 / 2) X

/-- At world `0` in `erratum3Frame`, the elementary sets are `{0, 1}` and `{1, 2}`. -/
@[simp]
theorem erratum3Frame_elementarySets :
    erratum3Frame.elementarySets 0 = {{0, 1}, {1, 2}} := by
  refine elementarySets_eq_pair_of_twoFocal erratum3Frame 0 (by norm_num) (by norm_num)
    (fun h ↦ ?_) (fun h ↦ ?_) (erratum3Frame_b_eq 0)
  · have hmem : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := h (by simp)
    simp at hmem
  · have hmem : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h (by simp)
    simp at hmem

/-- The elementary sets of `erratum3Frame` at world `0` are not pairwise disjoint, since
`1 ∈ ({0, 1} : Set (Fin 3)) ∩ {1, 2}`. -/
theorem erratum3_not_pairwiseDisjoint_elementarySets :
    ¬ (erratum3Frame.elementarySets 0).PairwiseDisjoint id := by
  intro hdisj
  rw [erratum3Frame_elementarySets] at hdisj
  have hne : ({0, 1} : Set (Fin 3)) ≠ {1, 2} := by
    intro h
    have hmem : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := h ▸ by simp
    simp at hmem
  have hd := hdisj (by simp) (by simp) hne
  exact Set.disjoint_left.mp hd (by simp : (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3))) (by simp)

/-! ### Discrepancy 4: Strict Inclusion $\bigcup N_{> 0}(w)^{\mathcal{NC}} \subsetneq$ Core -/

/-- Basic probability assignment on `Fin 2` assigning `1 / 2` to `{0}`, `1 / 2` to `Set.univ`, and
`0` to all other subsets. -/
noncomputable def erratum4Mass (A : Set (Fin 2)) : ℝ :=
  Set.indicator {{0}} (fun _ ↦ 1 / 2) A +
  Set.indicator {Set.univ} (fun _ ↦ 1 / 2) A

/-- Definitional expansion of `BeliefNbhdFrame.erratum4Mass`. -/
lemma erratum4Mass_def (A : Set (Fin 2)) :
    erratum4Mass A =
      Set.indicator {{0}} (fun _ ↦ 1 / 2) A +
      Set.indicator {Set.univ} (fun _ ↦ 1 / 2) A := rfl

/-- `BeliefNbhdFrame.erratum4Mass` is a Shafer basic probability assignment on `Fin 2`. -/
theorem isBasicProbAssignment_erratum4Mass :
    MeasureTheory.IsBasicProbAssignment erratum4Mass :=
  isBasicProbAssignment_twoFocal (by simp) Set.univ_nonempty (by norm_num) (by norm_num)
    (by norm_num)

/-- Two-world belief neighbourhood frame on `Fin 2` induced by `BeliefNbhdFrame.erratum4Mass`. -/
noncomputable def erratum4Frame : BeliefNbhdFrame (Fin 2) where
  b _ := MeasureTheory.beliefOfMass erratum4Mass
  isBelief _ := isBasicProbAssignment_erratum4Mass.isBeliefFunction_beliefOfMass

/-- Definitional expansion of `BeliefNbhdFrame.erratum4Frame`. -/
lemma erratum4Frame_def :
    erratum4Frame.b = fun _ ↦ MeasureTheory.beliefOfMass erratum4Mass := rfl

/-- Closed-form belief evaluation on `BeliefNbhdFrame.erratum4Frame`. -/
theorem erratum4Frame_b_eq (w : Fin 2) (X : Set (Fin 2)) :
    erratum4Frame.b w X =
      Set.indicator {T : Set (Fin 2) | T ⊆ X} (fun _ ↦ 1 / 2) {0} +
      Set.indicator {T : Set (Fin 2) | T ⊆ X} (fun _ ↦ 1 / 2) Set.univ :=
  beliefOfMass_twoFocal_eq {0} Set.univ (1 / 2) (1 / 2) X

/-- At every world `w` of `erratum4Frame`, the local certainty core
`(erratum4Frame.nbhdGe 1).core w` is `Set.univ`. -/
@[simp]
theorem erratum4Frame_core_nbhdGe_one (w : Fin 2) :
    (erratum4Frame.nbhdGe 1).core w = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun v ↦ NeighborhoodFrame.mem_core_iff.mpr fun X hX ↦ ?_
  rw [mem_nbhdGe_one_box_iff, erratum4Frame_b_eq] at hX
  have huniv : (Set.univ : Set (Fin 2)) ⊆ X := by
    by_contra hnot
    rw [Set.indicator_of_notMem (a := Set.univ) hnot] at hX
    by_cases h0 : ({0} : Set (Fin 2)) ⊆ X
    · rw [Set.indicator_of_mem h0] at hX; norm_num at hX
    · rw [Set.indicator_of_notMem h0] at hX; norm_num at hX
  exact huniv (Set.mem_univ v)

/-- At every world `w` of `erratum4Frame`, `{0}` is the unique elementary set. -/
@[simp]
theorem erratum4Frame_elementarySets (w : Fin 2) :
    erratum4Frame.elementarySets w = {{0}} := by
  have hb_pos_iff : ∀ X : Set (Fin 2), 0 < erratum4Frame.b w X ↔ ({0} : Set (Fin 2)) ⊆ X := by
    intro X
    rw [erratum4Frame_b_eq]
    by_cases h0 : ({0} : Set (Fin 2)) ⊆ X
    · rw [Set.indicator_of_mem h0]
      by_cases hu : (Set.univ : Set (Fin 2)) ⊆ X
      · rw [Set.indicator_of_mem hu]; simp [h0]
      · rw [Set.indicator_of_notMem hu]; simp [h0]
    · have hu : ¬ (Set.univ : Set (Fin 2)) ⊆ X := fun h ↦ h0 ((Set.subset_univ _).trans h)
      rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem hu]
      simp [h0]
  ext E
  rw [mem_elementarySets_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hpos, hmin⟩
    have hsub : ({0} : Set (Fin 2)) ⊆ E := (hb_pos_iff E).mp hpos
    by_contra hne
    have h0pos : 0 < erratum4Frame.b w {0} := (hb_pos_iff {0}).mpr Set.Subset.rfl
    linarith [hmin {0} (ssubset_of_subset_of_ne hsub (Ne.symm hne))]
  · rintro rfl
    refine ⟨(hb_pos_iff {0}).mpr Set.Subset.rfl, fun Y hY ↦ ?_⟩
    rw [Set.ssubset_singleton_iff.mp hY, erratum4Frame.b_empty]

/-- The elementary sets of `erratum4Frame` at every world `w` are pairwise disjoint. -/
theorem erratum4_pairwiseDisjoint_elementarySets (w : Fin 2) :
    (erratum4Frame.elementarySets w).PairwiseDisjoint id := by
  rw [erratum4Frame_elementarySets]
  exact Set.pairwiseDisjoint_singleton {0} id

/-- World `1 : Fin 2` belongs to `(erratum4Frame.nbhdGe 1).core 0` yet does not belong to
`⋃₀ (erratum4Frame.elementarySets 0)`. -/
theorem erratum4_mem_core_and_notMem_sUnion_elementarySets :
    (1 : Fin 2) ∈ (erratum4Frame.nbhdGe 1).core 0 ∧
      (1 : Fin 2) ∉ ⋃₀ (erratum4Frame.elementarySets 0) := by
  rw [erratum4Frame_core_nbhdGe_one, erratum4Frame_elementarySets, Set.sUnion_singleton]
  simp

/-- In `erratum4Frame` at world `0`, the local certainty core `(erratum4Frame.nbhdGe 1).core 0`
does not equal `⋃₀ (erratum4Frame.elementarySets 0)`, despite pairwise disjointness of
`erratum4Frame.elementarySets 0`. -/
theorem erratum4_core_ne_sUnion_elementarySets :
    (erratum4Frame.nbhdGe 1).core 0 ≠ ⋃₀ (erratum4Frame.elementarySets 0) := by
  intro hEq
  obtain ⟨hmem, hnotMem⟩ := erratum4_mem_core_and_notMem_sUnion_elementarySets
  exact hnotMem (hEq ▸ hmem)

/-! ### Discrepancy 5: Non-Additive Belief Frames with Elementary Belief Sum Equal to $1$ -/

/-- Basic probability assignment on `Fin 3` assigning `2 / 5` to `{0, 1}`, `3 / 5` to `{2}`, and
`0` to all other subsets. -/
noncomputable def erratum5Mass (A : Set (Fin 3)) : ℝ :=
  Set.indicator {{0, 1}} (fun _ ↦ 2 / 5) A +
  Set.indicator {{2}} (fun _ ↦ 3 / 5) A

/-- Definitional expansion of `BeliefNbhdFrame.erratum5Mass`. -/
lemma erratum5Mass_def (A : Set (Fin 3)) :
    erratum5Mass A =
      Set.indicator {{0, 1}} (fun _ ↦ 2 / 5) A +
      Set.indicator {{2}} (fun _ ↦ 3 / 5) A := rfl

/-- `BeliefNbhdFrame.erratum5Mass` is a Shafer basic probability assignment on `Fin 3`. -/
theorem isBasicProbAssignment_erratum5Mass :
    MeasureTheory.IsBasicProbAssignment erratum5Mass :=
  isBasicProbAssignment_twoFocal (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num)

/-- Three-world partition belief neighbourhood frame on `Fin 3` induced by
`BeliefNbhdFrame.erratum5Mass`. -/
noncomputable def erratum5Frame : BeliefNbhdFrame (Fin 3) where
  b _ := MeasureTheory.beliefOfMass erratum5Mass
  isBelief _ := isBasicProbAssignment_erratum5Mass.isBeliefFunction_beliefOfMass

/-- Definitional expansion of `BeliefNbhdFrame.erratum5Frame`. -/
lemma erratum5Frame_def :
    erratum5Frame.b = fun _ ↦ MeasureTheory.beliefOfMass erratum5Mass := rfl

/-- Closed-form belief evaluation on `BeliefNbhdFrame.erratum5Frame`. -/
theorem erratum5Frame_b_eq (w : Fin 3) (X : Set (Fin 3)) :
    erratum5Frame.b w X =
      Set.indicator {T : Set (Fin 3) | T ⊆ X} (fun _ ↦ 2 / 5) {0, 1} +
      Set.indicator {T : Set (Fin 3) | T ⊆ X} (fun _ ↦ 3 / 5) {2} :=
  beliefOfMass_twoFocal_eq {0, 1} {2} (2 / 5) (3 / 5) X

/-- At every world `w` of `erratum5Frame`, the elementary sets are `{0, 1}` and `{2}`. -/
@[simp]
theorem erratum5Frame_elementarySets (w : Fin 3) :
    erratum5Frame.elementarySets w = {{0, 1}, {2}} := by
  refine elementarySets_eq_pair_of_twoFocal erratum5Frame w (by norm_num) (by norm_num)
    (fun h ↦ ?_) (fun h ↦ ?_) (erratum5Frame_b_eq w)
  · have hmem : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := h (by simp)
    simp at hmem
  · have hmem : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h (by simp)
    simp at hmem

private lemma erratum5_disjoint_pair : Disjoint ({0, 1} : Set (Fin 3)) {2} := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [Set.mem_singleton_iff] at hx2
  subst hx2
  simp at hx1

/-- At every world `w` of `erratum5Frame`, `erratum5Frame.elementarySets w` is pairwise disjoint. -/
theorem erratum5_pairwiseDisjoint_elementarySets (w : Fin 3) :
    (erratum5Frame.elementarySets w).PairwiseDisjoint id := by
  rw [erratum5Frame_elementarySets]
  intro E₁ h₁ E₂ h₂ hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact absurd rfl hne
  · exact erratum5_disjoint_pair
  · exact erratum5_disjoint_pair.symm
  · exact absurd rfl hne

/-- At every world `w` of `erratum5Frame`, the beliefs of all elementary sets sum to `1`. -/
theorem erratum5_tsum_elementarySets_eq_one (w : Fin 3) :
    ∑' E : Set (Fin 3), Set.indicator (erratum5Frame.elementarySets w) (erratum5Frame.b w) E =
      1 := by
  classical
  cases nonempty_fintype (Set (Fin 3))
  have hne : ({0, 1} : Set (Fin 3)) ≠ {2} := by
    intro h
    have hmem : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := h ▸ by simp
    simp at hmem
  have hsplit : ∀ E : Set (Fin 3),
      Set.indicator ({{0, 1}, {2}} : Set (Set (Fin 3))) (erratum5Frame.b w) E =
        Set.indicator {{0, 1}} (fun _ ↦ erratum5Frame.b w {0, 1}) E +
        Set.indicator {{2}} (fun _ ↦ erratum5Frame.b w {2}) E := by
    intro E
    by_cases h1 : E = {0, 1}
    · subst h1; simp [hne]
    · by_cases h2 : E = {2}
      · subst h2; simp [hne.symm]
      · simp [h1, h2]
  have hb01 : erratum5Frame.b w {0, 1} = 2 / 5 := by
    rw [erratum5Frame_b_eq, Set.indicator_of_mem Set.Subset.rfl, Set.indicator_of_notMem]
    · norm_num
    · intro h
      have hmem : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h (Set.mem_singleton 2)
      simp at hmem
  have hb2 : erratum5Frame.b w {2} = 3 / 5 := by
    rw [erratum5Frame_b_eq, Set.indicator_of_notMem, Set.indicator_of_mem Set.Subset.rfl]
    · norm_num
    · intro h
      have hmem : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := h (by simp)
      simp at hmem
  rw [tsum_fintype, erratum5Frame_elementarySets]
  simp_rw [hsplit, Finset.sum_add_distrib, sum_indicator_singleton_aux, hb01, hb2]
  norm_num

/-- At every world `w` of `erratum5Frame`, the local certainty core
`(erratum5Frame.nbhdGe 1).core w` equals `Set.univ`. -/
@[simp]
theorem erratum5Frame_core_nbhdGe_one (w : Fin 3) :
    (erratum5Frame.nbhdGe 1).core w = Set.univ := by
  rw [erratum5Frame.core_nbhdGe_one_eq_sUnion_of_pairwiseDisjoint_of_tsum_eq_one
      (erratum5_pairwiseDisjoint_elementarySets w) (erratum5_tsum_elementarySets_eq_one w),
    erratum5Frame_elementarySets]
  ext ⟨n, hn⟩
  rcases n with _ | _ | _ | n <;> simp
  omega

/-- At every world `w` of `erratum5Frame`, the positive-belief neighbourhood
`(erratum5Frame.nbhdGt 0).toLocal w` is nonempty. -/
theorem erratum5_nbhdGt_zero_nonempty (w : Fin 3) :
    ((erratum5Frame.nbhdGt 0).toLocal w).Nonempty :=
  ⟨Set.univ, mem_nbhdGt_toLocal_iff.mpr (by rw [erratum5Frame.b_univ]; norm_num)⟩

/-- Despite having pairwise-disjoint elementary sets whose beliefs sum to `1` and nonempty
positive-belief neighbourhoods at every world, `erratum5Frame` is not additive because
`erratum5Frame.b 0 ({0} ∪ {1}) = 2 / 5 ≠ 0 + 0 = erratum5Frame.b 0 {0} + erratum5Frame.b 0 {1}`. -/
theorem erratum5_not_isAdditive : ¬ erratum5Frame.IsAdditive := by
  intro hF
  have hadd := (isAdditive_iff.mp hF 0).map_sup_disjoint
    (Set.disjoint_singleton.mpr (by decide : (0 : Fin 3) ≠ 1))
  change erratum5Frame.b 0 ({0} ∪ {1}) = erratum5Frame.b 0 {0} + erratum5Frame.b 0 {1} at hadd
  have hunion : ({0} : Set (Fin 3)) ∪ {1} = {0, 1} := by ext x; simp [or_comm]
  have hb01 : erratum5Frame.b 0 {0, 1} = 2 / 5 := by
    rw [erratum5Frame_b_eq, Set.indicator_of_mem Set.Subset.rfl, Set.indicator_of_notMem]
    · norm_num
    · intro h
      have hmem : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h (Set.mem_singleton 2)
      simp at hmem
  have hb0 : erratum5Frame.b 0 {0} = 0 := by
    rw [erratum5Frame_b_eq, Set.indicator_of_notMem, Set.indicator_of_notMem, add_zero]
    · intro h
      have hmem : (2 : Fin 3) ∈ ({0} : Set (Fin 3)) := h (Set.mem_singleton 2)
      simp at hmem
    · intro h
      have hmem : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h (by simp)
      simp at hmem
  have hb1 : erratum5Frame.b 0 {1} = 0 := by
    rw [erratum5Frame_b_eq, Set.indicator_of_notMem, Set.indicator_of_notMem, add_zero]
    · intro h
      have hmem : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := h (Set.mem_singleton 2)
      simp at hmem
    · intro h
      have hmem : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := h (by simp)
      simp at hmem
  rw [hunion, hb01, hb0, hb1] at hadd
  norm_num at hadd

end BeliefNbhdFrame

end Papers.arxiv_2404_15461
