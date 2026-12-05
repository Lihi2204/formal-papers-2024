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

public import Papers.arxiv_2404_15461.BeliefFrame
public import Papers.arxiv_2404_15461.KripkeConsequence

import Mathlib.Data.Fintype.Powerset

/-!
# Counterexamples for Inclusion–Exclusion Equality and Threshold Neighbourhoods

This module formalizes machine-checked counterexamples and sharpness witnesses under standard Lean
axioms for the first two statement discrepancies in Nino Guallart, *Modal Semantics for Reasoning
with Probability and Uncertainty* (`arXiv:2404.15461v1`, `main.tex`),
all constructed on finite nonempty world carriers using Dempster–Shafer belief functions and
belief neighbourhood frames satisfying the standing assumptions of the paper:

1. **Equality vs. inequality in inclusion–exclusion superadditivity**:
   `SatisfiesLiteralInclusionExclusionEq` formalizes the literal equality printed in Section 2
   (`main.tex` line 74, item 3). We prove that this literal equality is equivalent to
   `MeasureTheory.IsBooleanProbMeasure` on every Boolean algebra
   (`satisfiesLiteralInclusionExclusionEq_iff_isBooleanProbMeasure`), collapsing all belief
   functions to finitely additive probability measures, and is refuted by both the vacuous belief
   function (`not_satisfiesLiteralInclusionExclusionEq_vacuousBelief`,
   `BeliefNbhdFrame.erratum1_vacuousBelief_not_literal_eq`) and the four-world belief neighbourhood
   frame of Section 4.2 (`BeliefNbhdFrame.erratum1_example2Frame_not_literal_eq`).
2. **Threshold neighbourhood properties and Table 1 values**:
   - On every nonempty carrier, `F.nbhdGe 1` fails complement closure because `Set.univ` belongs to
     `(F.nbhdGe 1).toLocal w` whereas `Set.univᶜ = ∅` does not
     (`BeliefNbhdFrame.erratum2_univ_mem_and_compl_notMem_nbhdGe_one`,
     `BeliefNbhdFrame.erratum2_nbhdGe_one_not_complClosed_example1`,
     `BeliefNbhdFrame.erratum2_nbhdGe_one_not_complClosed_example2`).
   - On the four-world additive belief neighbourhood frame `BeliefNbhdFrame.erratum2Example1Frame`
     induced by the probabilistic Kripke frame `example1Frame` of Section 4.1, the intermediate
     threshold neighbourhood `nbhdGe (1 / 2)` is globally augmented across all four worlds while
     remaining distinct from both `nbhdGe 0` and `nbhdGe 1` both locally at world `0` and globally
     (`BeliefNbhdFrame.erratum2_intermediate_augmented_at_world`,
     `BeliefNbhdFrame.erratum2_example1_nbhdGe_half_isAugmented_and_distinct`).
   - Retaining the unmodified entry `3 / 5` (`0.6`) for `{3}ᶜ` ($W \setminus \{w_4\}$) in Table 1
     (`BeliefNbhdFrame.erratum2RawTable1Fn`) violates 2-monotonicity on `{0}ᶜ` and `{3}ᶜ`
     (`9 / 10 + 3 / 5 > 1 + 2 / 5`) and therefore does not define a belief function
     (`BeliefNbhdFrame.erratum2_rawTable1_not_isBeliefFunction`).

## Main declarations

- `Papers.arxiv_2404_15461.SatisfiesLiteralInclusionExclusionEq`,
  `satisfiesLiteralInclusionExclusionEq_iff_isBooleanProbMeasure`,
  `not_satisfiesLiteralInclusionExclusionEq_vacuousBelief`,
  `BeliefNbhdFrame.erratum1_example2Frame_not_literal_eq`,
  `BeliefNbhdFrame.erratum1_vacuousBelief_not_literal_eq`: literal inclusion–exclusion equality
  characterization and non-additive belief function witnesses.
- `Papers.arxiv_2404_15461.BeliefNbhdFrame.erratum2Example1Frame`,
  `BeliefNbhdFrame.erratum2_univ_mem_and_compl_notMem_nbhdGe_one`,
  `BeliefNbhdFrame.erratum2_nbhdGe_one_not_complClosed_example1`,
  `BeliefNbhdFrame.erratum2_nbhdGe_one_not_complClosed_example2`,
  `BeliefNbhdFrame.erratum2_intermediate_augmented_at_world`,
  `BeliefNbhdFrame.erratum2_example1_nbhdGe_half_isAugmented_and_distinct`,
  `BeliefNbhdFrame.erratum2RawTable1Fn`,
  `BeliefNbhdFrame.erratum2_rawTable1_not_isBeliefFunction`: threshold neighbourhood counterexamples
  and Table 1 2-monotonicity refutation.

## Source correspondence

- `main.tex`, Section 2 (`\label{sect-0}`, line 74 vs. Section 4.2,
  line 292): `SatisfiesLiteralInclusionExclusionEq`,
  `satisfiesLiteralInclusionExclusionEq_iff_isBooleanProbMeasure`,
  `not_satisfiesLiteralInclusionExclusionEq_vacuousBelief`,
  `BeliefNbhdFrame.erratum1_example2Frame_not_literal_eq`,
  `BeliefNbhdFrame.erratum1_vacuousBelief_not_literal_eq`.
- `main.tex`, Section 4.2 (`\label{propertiesn}`, lines 366–374, and `\label{example2}`, Table
  1, lines 384–392):
  `BeliefNbhdFrame.erratum2Example1Frame`,
  `BeliefNbhdFrame.erratum2_univ_mem_and_compl_notMem_nbhdGe_one`,
  `BeliefNbhdFrame.erratum2_nbhdGe_one_not_complClosed_example1`,
  `BeliefNbhdFrame.erratum2_nbhdGe_one_not_complClosed_example2`,
  `BeliefNbhdFrame.erratum2_intermediate_augmented_at_world`,
  `BeliefNbhdFrame.erratum2_example1_nbhdGe_half_isAugmented_and_distinct`,
  `BeliefNbhdFrame.erratum2RawTable1Fn`,
  `BeliefNbhdFrame.erratum2_rawTable1_not_isBeliefFunction`.

## Formalization Notes

- **Section 2, line 74 (inclusion–exclusion equality vs. inequality)**: item 3 of the belief
  function definition prints `$=$` where `$\geqslant$` is intended (as printed in line 292);
  requiring `$=$` for all finite unions forces finite additivity (`n = 2` on disjoint elements).
- **Section 4.2, `\label{propertiesn}` items 1–2 (lines 370–371) and `\label{example2}` Table 1
  (line 387)**: `N_1(w)` is never closed under complement on a nonempty world set; for a fixed model
  (including the additive belief frame induced by `\label{example1}`), intermediate thresholds such
  as `α = 1 / 2` can be globally augmented while distinct from `N_{\geqslant 0}` and `N_1`; and in
  Table 1, printing `b(W \setminus \{w_4\}) = 0.6` instead of `0.5` violates 2-monotonicity against
  `b(W \setminus \{w_1\}) = 0.9`, `b(W) = 1`, and `b(\{w_2, w_3\}) = 0.4`.
-/

@[expose] public section

namespace Papers.arxiv_2404_15461

universe w

/-! ### Discrepancy 1: Inclusion–Exclusion Equality vs. Superadditivity Inequality -/

/-- Literal equality variant of the Dempster–Shafer inclusion–exclusion condition on a Boolean
algebra, asserting `f ⊤ = 1`, `f ⊥ = 0`, nonnegativity, and exact alternating inclusion–exclusion
equality of every positive finite order `n`. -/
def SatisfiesLiteralInclusionExclusionEq {α : Type*} [BooleanAlgebra α] (f : α → ℝ) : Prop :=
  f ⊤ = 1 ∧ f ⊥ = 0 ∧ (∀ a : α, 0 ≤ f a) ∧
    ∀ ⦃n : ℕ⦄, 0 < n → ∀ A : Fin n → α,
      f (Finset.univ.sup A) =
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
          (-1 : ℝ) ^ (J.card + 1) * f (J.inf A)

/-- Definitional unfolding of `SatisfiesLiteralInclusionExclusionEq`. -/
theorem satisfiesLiteralInclusionExclusionEq_def {α : Type*} [BooleanAlgebra α] (f : α → ℝ) :
    SatisfiesLiteralInclusionExclusionEq f ↔
      f ⊤ = 1 ∧ f ⊥ = 0 ∧ (∀ a : α, 0 ≤ f a) ∧
        ∀ ⦃n : ℕ⦄, 0 < n → ∀ A : Fin n → α,
          f (Finset.univ.sup A) =
            ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
              (-1 : ℝ) ^ (J.card + 1) * f (J.inf A) :=
  Iff.rfl

/-- Logical characterization of `SatisfiesLiteralInclusionExclusionEq`. -/
@[simp, grind =]
theorem satisfiesLiteralInclusionExclusionEq_iff {α : Type*} [BooleanAlgebra α] {f : α → ℝ} :
    SatisfiesLiteralInclusionExclusionEq f ↔
      f ⊤ = 1 ∧ f ⊥ = 0 ∧ (∀ a : α, 0 ≤ f a) ∧
        ∀ ⦃n : ℕ⦄, 0 < n → ∀ A : Fin n → α,
          f (Finset.univ.sup A) =
            ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
              (-1 : ℝ) ^ (J.card + 1) * f (J.inf A) :=
  Iff.rfl

private lemma fin_two_univ_eq : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
  decide

private lemma fin_two_powerset_erase_empty :
    (Finset.univ : Finset (Fin 2)).powerset.erase ∅ = {{0}, {1}, {0, 1}} := by
  decide

/-- Replacing the superadditivity inequality `≥` in the definition of a belief function by literal
equality `=` on a Boolean algebra is equivalent to `MeasureTheory.IsBooleanProbMeasure`, collapsing
all belief functions to finitely additive probability measures. -/
theorem satisfiesLiteralInclusionExclusionEq_iff_isBooleanProbMeasure {α : Type*}
    [BooleanAlgebra α] {f : α → ℝ} :
    SatisfiesLiteralInclusionExclusionEq f ↔ MeasureTheory.IsBooleanProbMeasure f := by
  constructor
  · rintro ⟨htop, hbot, hnn, heq⟩
    rw [MeasureTheory.isBooleanProbMeasure_iff, MeasureTheory.isFinitelyAdditive_iff]
    refine ⟨hnn, htop, hbot, fun a b hab ↦ ?_⟩
    have h2 := heq (by omega : 0 < 2) ![a, b]
    have hmem0 : ({0} : Finset (Fin 2)) ∉ ({{1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
    have hmem1 : ({1} : Finset (Fin 2)) ∉ ({{0, 1}} : Finset (Finset (Fin 2))) := by decide
    have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    rw [fin_two_powerset_erase_empty, fin_two_univ_eq, Finset.sup_insert, Finset.sup_singleton,
      Finset.sum_insert hmem0, Finset.sum_insert hmem1, Finset.sum_singleton] at h2
    have hinf01 : ({0, 1} : Finset (Fin 2)).inf ![a, b] = ⊥ := by
      rw [Finset.inf_insert, Finset.inf_singleton]
      exact hab.eq_bot
    simp only [Finset.card_singleton, Finset.inf_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.card_insert_of_notMem h01, hinf01,
      hbot, mul_zero, add_zero] at h2
    norm_num at h2
    exact h2
  · intro hf
    refine ⟨hf.map_top, hf.map_bot, hf.nonneg, fun n hn A ↦ ?_⟩
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact hf.isFinitelyAdditive.sup_eq_inclusionExclusion hne A

/-- On every nontrivial carrier `W`, the vacuous belief function `MeasureTheory.vacuousBelief W`
refutes `SatisfiesLiteralInclusionExclusionEq`. -/
theorem not_satisfiesLiteralInclusionExclusionEq_vacuousBelief {W : Type*} [Nontrivial W] :
    ¬ SatisfiesLiteralInclusionExclusionEq (MeasureTheory.vacuousBelief W) := by
  intro h
  exact MeasureTheory.not_isFinitelyAdditive_vacuousBelief
    (satisfiesLiteralInclusionExclusionEq_iff_isBooleanProbMeasure.mp h).isFinitelyAdditive

namespace BeliefNbhdFrame

/-- The belief valuation `example2Frame.b 0` on `Fin 4` refutes literal inclusion–exclusion
equality while satisfying `MeasureTheory.IsBeliefFunction`. -/
theorem erratum1_example2Frame_not_literal_eq :
    ¬ SatisfiesLiteralInclusionExclusionEq (example2Frame.b 0) := by
  intro h
  have hb := satisfiesLiteralInclusionExclusionEq_iff_isBooleanProbMeasure.mp h
  have hdisj : Disjoint ({0, 1} : Set (Fin 4)) {2, 3} := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
    rcases hx1 with rfl | rfl <;> simp at hx2
  have hunion : ({0, 1} : Set (Fin 4)) ∪ {2, 3} = Set.univ := by
    ext ⟨n, hn⟩
    rcases n with _ | _ | _ | _ | n <;> simp
    omega
  have hadd := hb.isFinitelyAdditive.map_sup_disjoint hdisj
  change example2Frame.b 0 ({0, 1} ∪ {2, 3}) =
    example2Frame.b 0 {0, 1} + example2Frame.b 0 {2, 3} at hadd
  rw [hunion] at hadd
  linarith [example2Frame_strict_superadditive]

/-- On `Fin 2`, `MeasureTheory.vacuousBelief (Fin 2)` is a Dempster–Shafer belief function that
refutes `SatisfiesLiteralInclusionExclusionEq`. -/
theorem erratum1_vacuousBelief_not_literal_eq :
    MeasureTheory.IsBeliefFunction (MeasureTheory.vacuousBelief (Fin 2)) ∧
      ¬ SatisfiesLiteralInclusionExclusionEq (MeasureTheory.vacuousBelief (Fin 2)) :=
  ⟨MeasureTheory.isBeliefFunction_vacuousBelief,
    not_satisfiesLiteralInclusionExclusionEq_vacuousBelief⟩

/-! ### Discrepancy 2: Threshold Neighbourhood Properties and Unmodified Table 1 Values -/

/-- Four-world additive belief neighbourhood frame on `Fin 4` induced by the probabilistic Kripke
frame `example1Frame` via `b w X := example1Frame.prob w X`. -/
noncomputable def erratum2Example1Frame : BeliefNbhdFrame (Fin 4) where
  b w X := example1Frame.prob w X
  isBelief w := by
    have heq : (fun X ↦ example1Frame.prob w X) = example1Frame.bel w := by
      funext X
      exact (example1Frame.bel_eq_prob w X).symm
    rw [heq]
    exact example1Frame.isBeliefFunction_bel w

/-- Definitional expansion of `BeliefNbhdFrame.erratum2Example1Frame`. -/
lemma erratum2Example1Frame_def :
    erratum2Example1Frame.b = fun w X ↦ example1Frame.prob w X := rfl

/-- Pointwise belief evaluation on `BeliefNbhdFrame.erratum2Example1Frame`. -/
@[simp, grind =]
theorem erratum2Example1Frame_b (w : Fin 4) (X : Set (Fin 4)) :
    erratum2Example1Frame.b w X = example1Frame.prob w X := rfl

/-- At every world `w` of any belief neighbourhood frame `F`, `Set.univ` belongs to
`(F.nbhdGe 1).toLocal w` whereas its complement `Set.univᶜ = ∅` does not. -/
theorem erratum2_univ_mem_and_compl_notMem_nbhdGe_one {W : Type w} (F : BeliefNbhdFrame W)
    (w : W) :
    Set.univ ∈ (F.nbhdGe 1).toLocal w ∧ Set.univᶜ ∉ (F.nbhdGe 1).toLocal w := by
  rw [mem_nbhdGe_one_toLocal_iff, Set.compl_univ, mem_nbhdGe_one_toLocal_iff, F.b_univ, F.b_empty]
  exact ⟨rfl, zero_ne_one⟩

/-- On the four-world belief neighbourhood frame `erratum2Example1Frame`, the certainty
neighbourhood frame `nbhdGe 1` is not closed under complement. -/
theorem erratum2_nbhdGe_one_not_complClosed_example1 :
    ¬ (erratum2Example1Frame.nbhdGe 1).IsComplClosed :=
  erratum2Example1Frame.not_isComplClosed_nbhdGe_one

/-- On the four-world belief neighbourhood frame `example2Frame`, the certainty neighbourhood frame
`nbhdGe 1` is not closed under complement. -/
theorem erratum2_nbhdGe_one_not_complClosed_example2 :
    ¬ (example2Frame.nbhdGe 1).IsComplClosed :=
  example2Frame.not_isComplClosed_nbhdGe_one

private lemma sum_fin_four_real (f : Fin 4 → ℝ) :
    ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  simp [huniv, add_assoc]

private lemma erratum2Example1Frame_mem_nbhdGe_half_box_iff (w : Fin 4) (X : Set (Fin 4)) :
    w ∈ (erratum2Example1Frame.nbhdGe (1 / 2)).box X ↔
      ({if w.val < 2 then (2 : Fin 4) else 3} : Set (Fin 4)) ⊆ X := by
  classical
  rw [mem_nbhdGe_box_iff, erratum2Example1Frame_b, ProbKripkeFrame.prob_eq_sum_indicator,
    sum_fin_four_real, example1Frame_μ, Set.singleton_subset_iff]
  simp only [Set.indicator_apply]
  have hw : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases hw with rfl | rfl | rfl | rfl
  · simp only [Fin.val_zero, Nat.ofNat_pos, ↓reduceIte, example1Matrix_def]
    by_cases h1 : (1 : Fin 4) ∈ X <;> by_cases h2 : (2 : Fin 4) ∈ X <;>
      simp [h1, h2] <;> norm_num
  · simp only [Fin.val_one, Nat.one_lt_ofNat, ↓reduceIte, example1Matrix_def]
    by_cases h0 : (0 : Fin 4) ∈ X <;> by_cases h2 : (2 : Fin 4) ∈ X <;>
      simp [h0, h2] <;> norm_num
  · simp only [Fin.val_two, Nat.lt_irrefl, ↓reduceIte, example1Matrix_def]
    by_cases h2 : (2 : Fin 4) ∈ X <;> by_cases h3 : (3 : Fin 4) ∈ X <;>
      simp [h2, h3] <;> norm_num
  · have h32 : ¬ ((3 : Fin 4).val < 2) := by decide
    simp only [h32, ↓reduceIte, example1Matrix_def]
    by_cases h3 : (3 : Fin 4) ∈ X
    · simp only [h3, ↓reduceIte]
      norm_num
    · simp [h3]

private lemma erratum2Example1Frame_core_nbhdGe_half (w : Fin 4) :
    (erratum2Example1Frame.nbhdGe (1 / 2)).core w =
      ({if w.val < 2 then (2 : Fin 4) else 3} : Set (Fin 4)) := by
  ext v
  rw [NeighborhoodFrame.mem_core_iff]
  simp only [erratum2Example1Frame_mem_nbhdGe_half_box_iff, Set.singleton_subset_iff,
    Set.mem_singleton_iff]
  exact ⟨fun h ↦ h {if w.val < 2 then 2 else 3} rfl, fun hv _ hX ↦ hv.symm ▸ hX⟩

private lemma erratum2Example1Frame_nbhdGe_half_toLocal_zero_ne_zero :
    (erratum2Example1Frame.nbhdGe (1 / 2)).toLocal 0 ≠
      (erratum2Example1Frame.nbhdGe 0).toLocal 0 := by
  intro hEq
  have hmem0 : (∅ : Set (Fin 4)) ∈ (erratum2Example1Frame.nbhdGe 0).toLocal 0 := by
    rw [erratum2Example1Frame.nbhdGe_zero_toLocal_eq_univ]
    exact Set.mem_univ ∅
  have hmemHalf : (∅ : Set (Fin 4)) ∈ (erratum2Example1Frame.nbhdGe (1 / 2)).toLocal 0 :=
    hEq.symm ▸ hmem0
  rw [mem_nbhdGe_toLocal_iff, erratum2Example1Frame.b_empty] at hmemHalf
  linarith

private lemma erratum2Example1Frame_nbhdGe_half_toLocal_zero_ne_one :
    (erratum2Example1Frame.nbhdGe (1 / 2)).toLocal 0 ≠
      (erratum2Example1Frame.nbhdGe 1).toLocal 0 := by
  intro hEq
  have hmemHalf : ({2} : Set (Fin 4)) ∈ (erratum2Example1Frame.nbhdGe (1 / 2)).toLocal 0 := by
    rw [NeighborhoodFrame.mem_toLocal_iff, erratum2Example1Frame_mem_nbhdGe_half_box_iff]
    simp
  have hmemOne : ({2} : Set (Fin 4)) ∈ (erratum2Example1Frame.nbhdGe 1).toLocal 0 :=
    hEq ▸ hmemHalf
  rw [mem_nbhdGe_one_toLocal_iff, erratum2Example1Frame_b, ProbKripkeFrame.prob_singleton,
    example1Frame_μ, example1Matrix_def] at hmemOne
  norm_num at hmemOne

/-- At world `0` ($w_1$) and threshold `α = 1 / 2` in `erratum2Example1Frame`, the local
neighbourhood `(nbhdGe (1 / 2)).toLocal 0` is distinct from both `(nbhdGe 0).toLocal 0` and
`(nbhdGe 1).toLocal 0` while its local core is `{2}` and belongs to `(nbhdGe (1 / 2)).toLocal 0`. -/
theorem erratum2_intermediate_augmented_at_world :
    (erratum2Example1Frame.nbhdGe (1 / 2)).toLocal 0 ≠
      (erratum2Example1Frame.nbhdGe 0).toLocal 0 ∧
    (erratum2Example1Frame.nbhdGe (1 / 2)).toLocal 0 ≠
      (erratum2Example1Frame.nbhdGe 1).toLocal 0 ∧
    (erratum2Example1Frame.nbhdGe (1 / 2)).core 0 = ({2} : Set (Fin 4)) ∧
    (erratum2Example1Frame.nbhdGe (1 / 2)).core 0 ∈
      (erratum2Example1Frame.nbhdGe (1 / 2)).toLocal 0 := by
  refine ⟨erratum2Example1Frame_nbhdGe_half_toLocal_zero_ne_zero,
    erratum2Example1Frame_nbhdGe_half_toLocal_zero_ne_one,
    erratum2Example1Frame_core_nbhdGe_half 0, ?_⟩
  rw [erratum2Example1Frame_core_nbhdGe_half 0, NeighborhoodFrame.mem_toLocal_iff,
    erratum2Example1Frame_mem_nbhdGe_half_box_iff]

/-- Across all four worlds of `erratum2Example1Frame`, the intermediate threshold neighbourhood
frame `erratum2Example1Frame.nbhdGe (1 / 2)` is globally augmented as a `NeighborhoodFrame (Fin 4)`
while remaining distinct from both `erratum2Example1Frame.nbhdGe 0` and
`erratum2Example1Frame.nbhdGe 1`. -/
theorem erratum2_example1_nbhdGe_half_isAugmented_and_distinct :
    (erratum2Example1Frame.nbhdGe (1 / 2)).IsAugmented ∧
    erratum2Example1Frame.nbhdGe (1 / 2) ≠ erratum2Example1Frame.nbhdGe 0 ∧
    erratum2Example1Frame.nbhdGe (1 / 2) ≠ erratum2Example1Frame.nbhdGe 1 := by
  refine ⟨NeighborhoodFrame.isAugmented_iff_forall_mem_box_iff_core_subset.mpr fun w X ↦ ?_,
    fun hEq ↦ erratum2Example1Frame_nbhdGe_half_toLocal_zero_ne_zero (by rw [hEq]),
    fun hEq ↦ erratum2Example1Frame_nbhdGe_half_toLocal_zero_ne_one (by rw [hEq])⟩
  rw [erratum2Example1Frame_mem_nbhdGe_half_box_iff, erratum2Example1Frame_core_nbhdGe_half]

/-- Set function on `Fin 4` matching `example2Frame.b 0` on all subsets except `{3}ᶜ`
($W \setminus \{w_4\}$), where it retains the unmodified value `3 / 5` (`0.6`) printed in Table 1.
-/
noncomputable def erratum2RawTable1Fn (X : Set (Fin 4)) : ℝ :=
  example2Frame.b 0 X + Set.indicator {{3}ᶜ} (fun _ ↦ 1 / 10) X

/-- Definitional expansion of `BeliefNbhdFrame.erratum2RawTable1Fn`. -/
lemma erratum2RawTable1Fn_def (X : Set (Fin 4)) :
    erratum2RawTable1Fn X =
      example2Frame.b 0 X + Set.indicator {{3}ᶜ} (fun _ ↦ 1 / 10) X := rfl

/-- Evaluation `erratum2RawTable1Fn ({0}ᶜ) = 9 / 10`. -/
@[simp]
theorem erratum2RawTable1Fn_compl_zero : erratum2RawTable1Fn ({0}ᶜ) = 9 / 10 := by
  classical
  have hne : (({0} : Set (Fin 4))ᶜ) ∉ ({{3}ᶜ} : Set (Set (Fin 4))) := by
    rw [Set.mem_singleton_iff]
    intro h
    have hmem : (0 : Fin 4) ∈ ({0} : Set (Fin 4))ᶜ := h.symm ▸ by simp
    exact hmem (Set.mem_singleton 0)
  rw [erratum2RawTable1Fn_def, Set.indicator_of_notMem hne, add_zero, example2Frame_b_eq]
  have hp : ∀ {a b : Fin 4} {Y : Set (Fin 4)}, ({a, b} : Set (Fin 4)) ⊆ Y ↔ a ∈ Y ∧ b ∈ Y := by
    intro a b Y; rw [Set.insert_subset_iff, Set.singleton_subset_iff]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.singleton_subset_iff, hp,
    Set.mem_compl_iff, Set.mem_singleton_iff]
  norm_num

/-- Unmodified Table 1 evaluation `erratum2RawTable1Fn ({3}ᶜ) = 3 / 5`. -/
@[simp]
theorem erratum2RawTable1Fn_compl_three : erratum2RawTable1Fn ({3}ᶜ) = 3 / 5 := by
  rw [erratum2RawTable1Fn_def, example2Frame_b_compl_three, Set.indicator_of_mem (by simp)]
  norm_num

/-- Evaluation `erratum2RawTable1Fn {1, 2} = 2 / 5`. -/
@[simp]
theorem erratum2RawTable1Fn_one_two : erratum2RawTable1Fn {1, 2} = 2 / 5 := by
  classical
  have hne : ({1, 2} : Set (Fin 4)) ∉ ({{3}ᶜ} : Set (Set (Fin 4))) := by
    rw [Set.mem_singleton_iff]
    intro h
    have hmem : (0 : Fin 4) ∈ ({1, 2} : Set (Fin 4)) := h.symm ▸ by simp
    simp at hmem
  rw [erratum2RawTable1Fn_def, Set.indicator_of_notMem hne, add_zero, example2Frame_b_eq]
  have hp : ∀ {a b : Fin 4} {Y : Set (Fin 4)}, ({a, b} : Set (Fin 4)) ⊆ Y ↔ a ∈ Y ∧ b ∈ Y := by
    intro a b Y; rw [Set.insert_subset_iff, Set.singleton_subset_iff]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.singleton_subset_iff, hp,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  norm_num

/-- Normalization `erratum2RawTable1Fn Set.univ = 1`. -/
@[simp]
theorem erratum2RawTable1Fn_univ : erratum2RawTable1Fn Set.univ = 1 := by
  have hne : (Set.univ : Set (Fin 4)) ∉ ({{3}ᶜ} : Set (Set (Fin 4))) := by
    rw [Set.mem_singleton_iff]
    intro h
    have hmem : (3 : Fin 4) ∈ ({3} : Set (Fin 4))ᶜ := h ▸ Set.mem_univ 3
    exact hmem (Set.mem_singleton 3)
  rw [erratum2RawTable1Fn_def, example2Frame.b_univ, Set.indicator_of_notMem hne, add_zero]

/-- Retaining the unmodified entry `erratum2RawTable1Fn ({3}ᶜ) = 3 / 5` violates 2-monotonicity on
`{0}ᶜ` and `{3}ᶜ`: `9 / 10 + 3 / 5 = 3 / 2 > 7 / 5 = 1 + 2 / 5`. -/
theorem erratum2_rawTable1_violates_two_monotonicity :
    erratum2RawTable1Fn ({0}ᶜ ∪ {3}ᶜ) + erratum2RawTable1Fn ({0}ᶜ ∩ {3}ᶜ) <
      erratum2RawTable1Fn ({0}ᶜ) + erratum2RawTable1Fn ({3}ᶜ) := by
  have hunion : (({0} : Set (Fin 4))ᶜ ∪ {3}ᶜ) = Set.univ := by
    ext x
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  have hinter : (({0} : Set (Fin 4))ᶜ ∩ {3}ᶜ) = {1, 2} := by
    ext x
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  rw [hunion, hinter, erratum2RawTable1Fn_univ, erratum2RawTable1Fn_one_two,
    erratum2RawTable1Fn_compl_zero, erratum2RawTable1Fn_compl_three]
  norm_num

/-- The unmodified Table 1 set function `erratum2RawTable1Fn` is not a Dempster–Shafer belief
function on `Set (Fin 4)`. -/
theorem erratum2_rawTable1_not_isBeliefFunction :
    ¬ MeasureTheory.IsBeliefFunction erratum2RawTable1Fn := by
  intro hb
  have h2 := hb.sup_add_inf_ge ({0}ᶜ) ({3}ᶜ)
  change erratum2RawTable1Fn ({0}ᶜ) + erratum2RawTable1Fn ({3}ᶜ) ≤
    erratum2RawTable1Fn ({0}ᶜ ∪ {3}ᶜ) + erratum2RawTable1Fn ({0}ᶜ ∩ {3}ᶜ) at h2
  linarith [erratum2_rawTable1_violates_two_monotonicity]

end BeliefNbhdFrame

end Papers.arxiv_2404_15461
