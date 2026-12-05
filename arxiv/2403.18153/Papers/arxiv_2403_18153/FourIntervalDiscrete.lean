/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Aldous, Madelyn Cruz, Shi Feng,
   "Markov chains and mappings of distributions on compact spaces II: Numerics and Conjectures",
   arXiv:2403.18153, https://arxiv.org/abs/2403.18153. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18153.UnitInterval

import Mathlib.Tactic.FinCases

/-!
# Discrete Four-Point Example Within the Unit Interval

Formalizes the Section 7.4 discrete four-point example on $\{0, 0.4, 0.6, 1\} \subset [0, 1]$
for `nearestKernel` and `nearestStationary` ($\pi_{3,4}$) under standard Lean axioms:

* **Embedded 4-point space (`fourIntervalPoint`, `fourIntervalUniformProb`)**: defines the
  embedding of $\{0, 2/5, 3/5, 1\}$ into `unitInterval` and its uniform distribution.
* **Transition matrix & invariance (`fourIntervalTransition`,
  `nearestKernel_fourIntervalUniformProb_three_four`,
  `nearestStationary_fourIntervalUniformProb`)**:
  verifies the exact doubly-stochastic $\frac{1}{256} M$ transition probabilities and proves that
  `fourIntervalUniformProb` is $\pi_{3,4}$-invariant.

## Main declarations

* `Papers.arxiv_2403_18153.fourIntervalPoint`,
  `Papers.arxiv_2403_18153.fourIntervalUniformProb`,
  `Papers.arxiv_2403_18153.fourIntervalTransition`,
  `Papers.arxiv_2403_18153.nearestKernel_fourIntervalUniformProb_three_four`,
  `Papers.arxiv_2403_18153.nearestStationary_fourIntervalUniformProb`: uniform distribution on
  $\{0, 0.4, 0.6, 1\}$, exact $\frac{1}{256} M$ transition matrix, and $\pi_{3,4}$-invariance.

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 7.4
  (Proposition, lines 1167–1183).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18153

open MeasureTheory Set Filter Topology ProbabilityTheory Finset
open scoped ENNReal NNReal ProbabilityTheory

section DiscreteFourPointExample

private def fourIntervalScaled : Fin 4 → ℕ := ![0, 2, 3, 5]

private def fourIntervalDistNat (i u : Fin 4) : ℕ :=
  Int.natAbs ((fourIntervalScaled i : ℤ) - (fourIntervalScaled u : ℤ))

/-- The four points $\{0, 0.4, 0.6, 1\}$ embedded in `unitInterval`. -/
def fourIntervalPoint (i : Fin 4) : unitInterval :=
  ⟨(fourIntervalScaled i : ℝ) / 5,
    by fin_cases i <;> norm_num [fourIntervalScaled],
    by fin_cases i <;> norm_num [fourIntervalScaled]⟩

/-- Definitional unfolding of `fourIntervalPoint`. -/
theorem fourIntervalPoint_def (i : Fin 4) :
    fourIntervalPoint i =
      ⟨((![0, 2, 3, 5] : Fin 4 → ℕ) i : ℝ) / 5,
        by fin_cases i <;> norm_num,
        by fin_cases i <;> norm_num⟩ := by rfl

/-- Value of `fourIntervalPoint 0`. -/
@[simp]
theorem fourIntervalPoint_zero : fourIntervalPoint 0 = 0 := by
  apply Subtype.ext; norm_num [fourIntervalPoint, fourIntervalScaled]

/-- Value of `fourIntervalPoint 1`. -/
@[simp]
theorem fourIntervalPoint_one : (fourIntervalPoint 1 : ℝ) = 2 / 5 := by
  norm_num [fourIntervalPoint, fourIntervalScaled]

/-- Value of `fourIntervalPoint 2`. -/
@[simp]
theorem fourIntervalPoint_two : (fourIntervalPoint 2 : ℝ) = 3 / 5 := by
  norm_num [fourIntervalPoint, fourIntervalScaled]

/-- Value of `fourIntervalPoint 3`. -/
@[simp]
theorem fourIntervalPoint_three : fourIntervalPoint 3 = 1 := by
  apply Subtype.ext; norm_num [fourIntervalPoint, fourIntervalScaled]

/-- `fourIntervalPoint` is injective. -/
theorem fourIntervalPoint_injective : Function.Injective fourIntervalPoint := by
  intro i j hij
  have hval := congrArg (fun x : unitInterval ↦ (x : ℝ)) hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | (dsimp [fourIntervalPoint, fourIntervalScaled] at hval; norm_num at hval)

private lemma fourIntervalPoint_dist (i u : Fin 4) :
    dist (fourIntervalPoint i) (fourIntervalPoint u) = (fourIntervalDistNat i u : ℝ) / 5 := by
  rw [Subtype.dist_eq, Real.dist_eq, fourIntervalDistNat]
  change |(fourIntervalScaled i : ℝ) / 5 - (fourIntervalScaled u : ℝ) / 5| =
    ((Int.natAbs ((fourIntervalScaled i : ℤ) - (fourIntervalScaled u : ℤ)) : ℤ) : ℝ) / 5
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5), Int.natCast_natAbs,
    Int.cast_abs]; push_cast; rfl

private lemma fourIntervalDistNat_inj (i u v : Fin 4)
    (h : fourIntervalDistNat i u = fourIntervalDistNat i v) : u = v := by
  revert h; fin_cases i <;> fin_cases u <;> fin_cases v <;> decide

/-- The uniform probability measure on $\{0, 2/5, 3/5, 1\} \subset [0, 1]$ is a probability
measure. -/
theorem isProbabilityMeasure_fourIntervalUniformProb :
    IsProbabilityMeasure ((4 : ℝ≥0∞)⁻¹ •
      (Measure.dirac (fourIntervalPoint 0) + Measure.dirac (fourIntervalPoint 1) +
        Measure.dirac (fourIntervalPoint 2) + Measure.dirac (fourIntervalPoint 3))) := ⟨by
  simp only [smul_apply, add_apply, measure_univ, smul_eq_mul]
  norm_num only
  exact ENNReal.inv_mul_cancel (by norm_num) (ENNReal.natCast_ne_top 4)⟩

/-- The uniform distribution on $\{0, 0.4, 0.6, 1\}$ inside `unitInterval`. -/
def fourIntervalUniformProb : ProbabilityMeasure unitInterval :=
  ⟨(4 : ℝ≥0∞)⁻¹ •
      (Measure.dirac (fourIntervalPoint 0) + Measure.dirac (fourIntervalPoint 1) +
        Measure.dirac (fourIntervalPoint 2) + Measure.dirac (fourIntervalPoint 3)),
    isProbabilityMeasure_fourIntervalUniformProb⟩

/-- Definitional unfolding of `fourIntervalUniformProb`. -/
theorem fourIntervalUniformProb_def :
    fourIntervalUniformProb =
      ⟨(4 : ℝ≥0∞)⁻¹ •
          (Measure.dirac (fourIntervalPoint 0) + Measure.dirac (fourIntervalPoint 1) +
            Measure.dirac (fourIntervalPoint 2) + Measure.dirac (fourIntervalPoint 3)),
        isProbabilityMeasure_fourIntervalUniformProb⟩ := by rfl

/-- Underlying measure of `fourIntervalUniformProb`. -/
theorem coe_fourIntervalUniformProb :
    (fourIntervalUniformProb : Measure unitInterval) =
      (4 : ℝ≥0∞)⁻¹ •
        (Measure.dirac (fourIntervalPoint 0) + Measure.dirac (fourIntervalPoint 1) +
          Measure.dirac (fourIntervalPoint 2) + Measure.dirac (fourIntervalPoint 3)) := by rfl

/-- Each of the four points carries mass `4⁻¹` under `fourIntervalUniformProb`. -/
@[simp]
theorem fourIntervalUniformProb_singleton (i : Fin 4) :
    (fourIntervalUniformProb : Measure unitInterval) {fourIntervalPoint i} = (4 : ℝ≥0∞)⁻¹ := by
  rw [coe_fourIntervalUniformProb, smul_apply, add_apply, add_apply, add_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  fin_cases i <;>
    simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply,
      fourIntervalPoint_injective.eq_iff, Fin.isValue, Fin.ext_iff, Fin.val_zero, Fin.val_one,
      Fin.val_two] <;>
    norm_num

private def fourIntervalTransitionInt : Fin 4 → Fin 4 → ℕ :=
  ![![13, 67, 109, 67], ![109, 13, 67, 67], ![67, 67, 13, 109], ![67, 109, 67, 13]]

/-- The exact $\pi_{3,4}$ transition matrix $\frac{1}{256} M$ on $\{0, 0.4, 0.6, 1\}$. -/
def fourIntervalTransition (i j : Fin 4) : ℝ :=
  (fourIntervalTransitionInt i j : ℝ) / 256

/-- Definitional unfolding of `fourIntervalTransition`. -/
theorem fourIntervalTransition_def (i j : Fin 4) :
    fourIntervalTransition i j =
      ((![![13, 67, 109, 67], ![109, 13, 67, 67], ![67, 67, 13, 109],
        ![67, 109, 67, 13]] : Fin 4 → Fin 4 → ℕ) i j : ℝ) / 256 := by rfl

private def fourCloserRank (i j : Fin 4) : Fin 4 :=
  ⟨#{u : Fin 4 | fourIntervalDistNat i u < fourIntervalDistNat i j}, by
    have hlt : #{u : Fin 4 | fourIntervalDistNat i u < fourIntervalDistNat i j} <
        (Finset.univ : Finset (Fin 4)).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦
        (Finset.mem_filter.mp (h ▸ Finset.mem_univ j)).2.false)
    simpa [Fintype.card_fin] using hlt⟩

private def fourRankTag (i j u : Fin 4) : Fin 3 :=
  if fourIntervalDistNat i u < fourIntervalDistNat i j then 0
  else if u = j then 1
  else 2

private def fourRankCount (r : Fin 4) : ℕ :=
  ∑ t : Fin 4 → Fin 3,
    if #{m : Fin 4 | t m = 0} < 3 ∧ 3 ≤ #{m : Fin 4 | t m = 0} + #{m : Fin 4 | t m = 1}
    then ∏ m : Fin 4, if t m = 0 then (r : ℕ) else if t m = 1 then 1 else 3 - (r : ℕ)
    else 0

private lemma fourRankCount_eq (i j : Fin 4) :
    fourRankCount (fourCloserRank i j) = fourIntervalTransitionInt i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Exact $\pi_{3,4}$ transition probabilities on $\{0, 0.4, 0.6, 1\}$ (Section 7.4 of
`mappings_long.tex`). -/
theorem nearestKernel_fourIntervalUniformProb_three_four (i j : Fin 4) :
    (nearestKernel fourIntervalUniformProb 3 4 (fourIntervalPoint i)).real
        {fourIntervalPoint j} =
      fourIntervalTransition i j := by
  classical
  let ν : Measure (Fin 4) := (uniformProb (Fin 4) : Measure (Fin 4))
  have hmap_ν : ν.map fourIntervalPoint = (fourIntervalUniformProb : Measure unitInterval) := by
    ext A hA
    rw [Measure.map_apply Measurable.of_discrete hA, coe_fourIntervalUniformProb]
    simp only [ν, coe_uniformProb, Fintype.card_fin, smul_apply, add_apply, smul_eq_mul,
      Measure.count_apply (Measurable.of_discrete hA), Measure.dirac_apply' _ hA]
    have henc : ((fourIntervalPoint ⁻¹' A).encard : ℝ≥0∞) =
        ∑ k : Fin 4, A.indicator (1 : unitInterval → ℝ≥0∞) (fourIntervalPoint k) := by
      rw [(Set.toFinite (fourIntervalPoint ⁻¹' A)).encard_eq_coe_toFinset_card,
        ENat.toENNReal_coe]
      have hset : (Set.toFinite (fourIntervalPoint ⁻¹' A)).toFinset =
          Finset.univ.filter fun k : Fin 4 ↦ fourIntervalPoint k ∈ A := by
        ext k; simp
      rw [hset, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : fourIntervalPoint k ∈ A <;> simp [hk]
    rw [henc, Fin.sum_univ_four]
    simp only [Nat.cast_ofNat]
  let Φ : (Fin 4 → Fin 4) → (Fin 4 → unitInterval) := fun z m ↦ fourIntervalPoint (z m)
  have hpi_map : (Measure.pi fun _ : Fin 4 ↦ ν).map Φ =
      Measure.pi fun _ : Fin 4 ↦ (fourIntervalUniformProb : Measure unitInterval) := by
    dsimp [Φ]; rw [Measure.pi_map_pi (fun _ ↦ Measurable.of_discrete.aemeasurable)]
    simp_rw [hmap_ν]
  have hker_eq : nearestKernel fourIntervalUniformProb 3 4 (fourIntervalPoint i)
      {fourIntervalPoint j} =
      ∫⁻ z : Fin 4 → Fin 4,
        ((tieGroup (fourIntervalPoint i) (Φ z) 3).card : ℝ≥0∞)⁻¹ *
          ∑ m ∈ tieGroup (fourIntervalPoint i) (Φ z) 3,
            ({fourIntervalPoint j} : Set unitInterval).indicator 1 (Φ z m)
        ∂(Measure.pi fun _ : Fin 4 ↦ ν) := by
    rw [nearestKernel_apply_of_le (by decide) (by decide) (fourIntervalPoint i)
      (measurableSet_singleton _), ← hpi_map,
      lintegral_map (measurable_nearestStepKernel_eval (by decide) (by decide)
        (fourIntervalPoint i) (measurableSet_singleton _)) Measurable.of_discrete]
  have hpi_sing : ∀ z : Fin 4 → Fin 4, (Measure.pi fun _ : Fin 4 ↦ ν) {z} = (256 : ℝ≥0∞)⁻¹ := by
    intro z
    rw [Measure.pi_singleton]
    have h4 : ∀ m : Fin 4, ν {z m} = (4 : ℝ≥0∞)⁻¹ := fun m ↦ by simp [ν, uniformProb_singleton]
    simp_rw [h4, Fin.prod_univ_four]
    norm_num [← ENNReal.mul_inv]
  have hterm : ∀ z : Fin 4 → Fin 4,
      ((tieGroup (fourIntervalPoint i) (Φ z) 3).card : ℝ≥0∞)⁻¹ *
          ∑ m ∈ tieGroup (fourIntervalPoint i) (Φ z) 3,
            ({fourIntervalPoint j} : Set unitInterval).indicator 1 (Φ z m) =
        if #{m : Fin 4 | fourRankTag i j (z m) = 0} < 3 ∧
            3 ≤ #{m : Fin 4 | fourRankTag i j (z m) = 0} +
              #{m : Fin 4 | fourRankTag i j (z m) = 1}
        then (1 : ℝ≥0∞) else 0 := by
    intro z
    have htag0 : ∀ m : Fin 4,
        fourRankTag i j (z m) = 0 ↔ fourIntervalDistNat i (z m) < fourIntervalDistNat i j :=
      fun m ↦ by dsimp [fourRankTag]; split_ifs with h1 h2 <;> simp [h1]
    have htag1 : ∀ m : Fin 4, fourRankTag i j (z m) = 1 ↔ z m = j := fun m ↦ by
      dsimp [fourRankTag]; split_ifs with h1 h2
      · exact iff_of_false (by decide) fun hm ↦ by rw [hm] at h1; exact h1.false
      · exact iff_of_true rfl h2
      · exact iff_of_false (by decide) h2
    have hdist_lt : ∀ m₁ m₂ : Fin 4,
        dist (fourIntervalPoint i) (Φ z m₁) < dist (fourIntervalPoint i) (Φ z m₂) ↔
          fourIntervalDistNat i (z m₁) < fourIntervalDistNat i (z m₂) := fun m₁ m₂ ↦ by
      dsimp [Φ]; rw [fourIntervalPoint_dist, fourIntervalPoint_dist]
      exact (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 5)).trans Nat.cast_lt
    have hdist_eq : ∀ m₁ m₂ : Fin 4,
        dist (fourIntervalPoint i) (Φ z m₁) = dist (fourIntervalPoint i) (Φ z m₂) ↔
          z m₁ = z m₂ := fun m₁ m₂ ↦ by
      dsimp [Φ]; rw [fourIntervalPoint_dist, fourIntervalPoint_dist]
      refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
      exact fourIntervalDistNat_inj i (z m₁) (z m₂) (by
        exact_mod_cast (div_left_inj₀ (by norm_num : (5 : ℝ) ≠ 0)).mp heq)
    by_cases hcond :
        #{m : Fin 4 | fourRankTag i j (z m) = 0} < 3 ∧
          3 ≤ #{m : Fin 4 | fourRankTag i j (z m) = 0} +
            #{m : Fin 4 | fourRankTag i j (z m) = 1}
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
      obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (by omega :
        0 < (Finset.univ.filter fun m : Fin 4 ↦ fourRankTag i j (z m) = 1).card)
      have hzm₀ : z m₀ = j := (htag1 m₀).mp (Finset.mem_filter.mp hm₀).2
      have hm₀_tie : m₀ ∈ tieGroup (fourIntervalPoint i) (Φ z) 3 := by
        rw [mem_tieGroup, closerCount_def, tieCount_def]
        have hc : (Finset.univ.filter fun n : Fin 4 ↦
            dist (fourIntervalPoint i) (Φ z n) < dist (fourIntervalPoint i) (Φ z m₀)) =
            Finset.univ.filter fun n : Fin 4 ↦ fourRankTag i j (z n) = 0 := by
          ext n; simp [hdist_lt, hzm₀, htag0]
        have ht : (Finset.univ.filter fun n : Fin 4 ↦
            dist (fourIntervalPoint i) (Φ z n) = dist (fourIntervalPoint i) (Φ z m₀)) =
            Finset.univ.filter fun n : Fin 4 ↦ fourRankTag i j (z n) = 1 := by
          ext n; simp [hdist_eq, hzm₀, htag1]
        rwa [hc, ht]
      have hall : ∀ m ∈ tieGroup (fourIntervalPoint i) (Φ z) 3,
          ({fourIntervalPoint j} : Set unitInterval).indicator
            (1 : unitInterval → ℝ≥0∞) (Φ z m) = 1 := fun m hm ↦ by
        have hzm : z m = j :=
          ((hdist_eq m m₀).mp (dist_eq_of_mem_tieGroup hm hm₀_tie)).trans hzm₀
        simp [Φ, hzm]
      have hsum1 :
          ∑ m ∈ tieGroup (fourIntervalPoint i) (Φ z) 3,
            ({fourIntervalPoint j} : Set unitInterval).indicator
              (1 : unitInterval → ℝ≥0∞) (Φ z m) =
          ((tieGroup (fourIntervalPoint i) (Φ z) 3).card : ℝ≥0∞) := by
        calc
          ∑ m ∈ tieGroup (fourIntervalPoint i) (Φ z) 3,
              ({fourIntervalPoint j} : Set unitInterval).indicator
                (1 : unitInterval → ℝ≥0∞) (Φ z m)
              = ∑ _m ∈ tieGroup (fourIntervalPoint i) (Φ z) 3, (1 : ℝ≥0∞) :=
            Finset.sum_congr rfl hall
          _ = ((tieGroup (fourIntervalPoint i) (Φ z) 3).card : ℝ≥0∞) := by simp
      rw [hsum1]
      have hcard0 : ((tieGroup (fourIntervalPoint i) (Φ z) 3).card : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (tieGroup_nonempty (fourIntervalPoint i) (Φ z) (by decide)
          (by decide)).card_pos.ne'
      exact ENNReal.inv_mul_cancel hcard0 (ENNReal.natCast_ne_top _)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
      have hzero : ∀ m ∈ tieGroup (fourIntervalPoint i) (Φ z) 3,
          ({fourIntervalPoint j} : Set unitInterval).indicator
            (1 : unitInterval → ℝ≥0∞) (Φ z m) = 0 := fun m hm ↦ by
        by_contra hne
        have hmem : Φ z m = fourIntervalPoint j := by
          by_contra hm'
          exact hne (Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hm') _)
        have hzm : z m = j := fourIntervalPoint_injective hmem
        apply hcond
        rw [mem_tieGroup, closerCount_def, tieCount_def] at hm
        have hc : (Finset.univ.filter fun n : Fin 4 ↦
            dist (fourIntervalPoint i) (Φ z n) < dist (fourIntervalPoint i) (Φ z m)) =
            Finset.univ.filter fun n : Fin 4 ↦ fourRankTag i j (z n) = 0 := by
          ext n; simp [hdist_lt, hzm, htag0]
        have ht : (Finset.univ.filter fun n : Fin 4 ↦
            dist (fourIntervalPoint i) (Φ z n) = dist (fourIntervalPoint i) (Φ z m)) =
            Finset.univ.filter fun n : Fin 4 ↦ fourRankTag i j (z n) = 1 := by
          ext n; simp [hdist_eq, hzm, htag1]
        rwa [hc, ht] at hm
      have hsum0 :
          ∑ m ∈ tieGroup (fourIntervalPoint i) (Φ z) 3,
            ({fourIntervalPoint j} : Set unitInterval).indicator
              (1 : unitInterval → ℝ≥0∞) (Φ z m) = 0 :=
        Finset.sum_eq_zero hzero
      rw [hsum0, mul_zero]
  rw [measureReal_def, hker_eq, lintegral_fintype]
  simp_rw [hpi_sing, hterm, ← Finset.sum_mul]
  have hsum_nat :
      (∑ z : Fin 4 → Fin 4,
          if #{m : Fin 4 | fourRankTag i j (z m) = 0} < 3 ∧
              3 ≤ #{m : Fin 4 | fourRankTag i j (z m) = 0} +
                #{m : Fin 4 | fourRankTag i j (z m) = 1}
          then (1 : ℕ) else 0) = fourIntervalTransitionInt i j := by
    let Φtag : (Fin 4 → Fin 4) → (Fin 4 → Fin 3) := fun z m ↦ fourRankTag i j (z m)
    have hfib :
        (∑ z : Fin 4 → Fin 4,
            if #{m : Fin 4 | Φtag z m = 0} < 3 ∧
                3 ≤ #{m : Fin 4 | Φtag z m = 0} + #{m : Fin 4 | Φtag z m = 1}
            then (1 : ℕ) else 0) =
          ∑ t : Fin 4 → Fin 3, ∑ z ∈ Finset.univ.filter (fun z ↦ Φtag z = t),
            if #{m : Fin 4 | t m = 0} < 3 ∧
                3 ≤ #{m : Fin 4 | t m = 0} + #{m : Fin 4 | t m = 1}
            then (1 : ℕ) else 0 := by
      rw [← Finset.sum_fiberwise Finset.univ Φtag]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
      rw [(Finset.mem_filter.mp hz).2]
    have hcard_fib : ∀ t : Fin 4 → Fin 3,
        (Finset.univ.filter (fun z : Fin 4 → Fin 4 ↦ Φtag z = t)).card =
          ∏ m : Fin 4, if t m = 0 then (fourCloserRank i j : ℕ)
            else if t m = 1 then 1 else 3 - (fourCloserRank i j : ℕ) := fun t ↦ by
      let e : {z : Fin 4 → Fin 4 // Φtag z = t} ≃
          ∀ m : Fin 4, {u : Fin 4 // fourRankTag i j u = t m} :=
        { toFun := fun z m ↦ ⟨z.1 m, congrFun z.2 m⟩
          invFun := fun g ↦ ⟨fun m ↦ (g m).1, funext fun m ↦ (g m).2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [Fintype.card_subtype]
      have h0 : #{u : Fin 4 | fourRankTag i j u = 0} = (fourCloserRank i j : ℕ) := by
        change #{u : Fin 4 | fourRankTag i j u = 0} =
          #{u : Fin 4 | fourIntervalDistNat i u < fourIntervalDistNat i j}
        refine congrArg Finset.card ?_
        ext u
        simp only [fourRankTag, Fin.isValue, ite_eq_left_iff, not_lt, mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro h
          by_contra hlt
          have h12 := h (not_lt.mp hlt)
          split_ifs at h12 <;> simp at h12
        · intro hlt hge
          exact absurd hlt (not_lt.mpr hge)
      have h1 : #{u : Fin 4 | fourRankTag i j u = 1} = 1 := by
        rw [Finset.card_eq_one]; refine ⟨j, ?_⟩
        ext u; rw [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨_, hu⟩ ↦ ?_, fun hu ↦ ⟨Finset.mem_univ u, ?_⟩⟩
        · dsimp [fourRankTag] at hu; split_ifs at hu with hlt heq
          · exact absurd hu (by decide)
          · exact heq
          · exact absurd hu (by decide)
        · subst hu; dsimp [fourRankTag]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have h2 : #{u : Fin 4 | fourRankTag i j u = 2} = 3 - (fourCloserRank i j : ℕ) := by
        have htot :
            #{u : Fin 4 | fourRankTag i j u = 0} + #{u : Fin 4 | fourRankTag i j u = 1} +
              #{u : Fin 4 | fourRankTag i j u = 2} = 4 := by
          have hs : (∑ k : Fin 3, #{u : Fin 4 | fourRankTag i j u = k}) = 4 := by
            rw [Finset.sum_card_fiberwise_eq_card_filter]; simp
          simpa [Fin.sum_univ_three, add_assoc] using hs
        omega
      generalize t m = k
      fin_cases k <;> simp [h0, h1, h2]
    rw [hfib]
    have heq_rc :
        (∑ t : Fin 4 → Fin 3, ∑ _z ∈ Finset.univ.filter (fun z ↦ Φtag z = t),
            if #{m : Fin 4 | t m = 0} < 3 ∧
                3 ≤ #{m : Fin 4 | t m = 0} + #{m : Fin 4 | t m = 1}
            then (1 : ℕ) else 0) =
          fourRankCount (fourCloserRank i j) := by
      dsimp [fourRankCount]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard_fib]; split_ifs <;> simp
    rw [heq_rc, fourRankCount_eq i j]
  have hsum_enn :
      (∑ z : Fin 4 → Fin 4,
          if #{m : Fin 4 | fourRankTag i j (z m) = 0} < 3 ∧
              3 ≤ #{m : Fin 4 | fourRankTag i j (z m) = 0} +
                #{m : Fin 4 | fourRankTag i j (z m) = 1}
          then (1 : ℝ≥0∞) else 0) = (fourIntervalTransitionInt i j : ℝ≥0∞) := by
    rw [← hsum_nat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp
  rw [hsum_enn, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast, fourIntervalTransition_def]
  dsimp [fourIntervalTransitionInt]; ring

/-- The uniform distribution on $\{0, 0.4, 0.6, 1\}$ is a fixed point of $\pi_{3,4}$ (Section 7.4
of `mappings_long.tex`). -/
theorem nearestStationary_fourIntervalUniformProb :
    nearestStationary fourIntervalUniformProb 3 4 = fourIntervalUniformProb := by
  classical
  refine (eq_nearestStationary_of_invariant fourIntervalUniformProb (by decide) (by decide)
    (by decide) ?_).symm
  rw [Kernel.Invariant]
  ext A hA
  let θ := fourIntervalUniformProb
  let S : Set unitInterval :=
    {fourIntervalPoint 0, fourIntervalPoint 1, fourIntervalPoint 2, fourIntervalPoint 3}
  have hS_meas : MeasurableSet S := (Set.toFinite S).measurableSet
  have hmem : ∀ i : Fin 4, fourIntervalPoint i ∈ S := fun i ↦ by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hθ_compl : (θ : Measure unitInterval) Sᶜ = 0 := by
    rw [coe_fourIntervalUniformProb, smul_apply, add_apply, add_apply, add_apply, smul_eq_mul,
      Measure.dirac_apply' _ hS_meas.compl, Measure.dirac_apply' _ hS_meas.compl,
      Measure.dirac_apply' _ hS_meas.compl, Measure.dirac_apply' _ hS_meas.compl,
      Set.indicator_of_notMem (not_not.mpr (hmem 0)),
      Set.indicator_of_notMem (not_not.mpr (hmem 1)),
      Set.indicator_of_notMem (not_not.mpr (hmem 2)),
      Set.indicator_of_notMem (not_not.mpr (hmem 3))]
    simp
  have hker_compl : ∀ s, nearestKernel θ 3 4 s Sᶜ = 0 := fun s ↦
    le_antisymm ((nearestKernel_le_mul (θ := θ) (by decide) (by decide) s
      hS_meas.compl).trans (by rw [hθ_compl, mul_zero])) zero_le
  have hsplit_meas : ∀ (ν : Measure unitInterval), ν Sᶜ = 0 →
      ν A = ∑ j : Fin 4, if fourIntervalPoint j ∈ A then ν {fourIntervalPoint j} else 0 := by
    intro ν hν
    have hA_diff : ν (A \ S) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hν
    have hA_eq : ν A = ν (A ∩ S) := by
      have hadd := measure_inter_add_sdiff A hS_meas (μ := ν)
      rw [← hadd, hA_diff, add_zero]
    have hAS : A ∩ S =
        ⋃ j : Fin 4, if fourIntervalPoint j ∈ A then {fourIntervalPoint j} else ∅ := by
      ext x; simp only [Set.mem_inter_iff, S, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_iUnion]
      constructor
      · rintro ⟨hxA, rfl | rfl | rfl | rfl⟩
        · exact ⟨0, by simp only [hxA, ↓reduceIte, Set.mem_singleton_iff]⟩
        · exact ⟨1, by simp only [hxA, ↓reduceIte, Set.mem_singleton_iff]⟩
        · exact ⟨2, by simp only [hxA, ↓reduceIte, Set.mem_singleton_iff]⟩
        · exact ⟨3, by simp only [hxA, ↓reduceIte, Set.mem_singleton_iff]⟩
      · rintro ⟨j, hj⟩; split_ifs at hj with hjA
        · rw [Set.mem_singleton_iff.mp hj]; exact ⟨hjA, hmem j⟩
        · exact False.elim hj
    have hdisj : Pairwise (Function.onFun Disjoint fun j : Fin 4 ↦
        if fourIntervalPoint j ∈ A then ({fourIntervalPoint j} : Set unitInterval) else ∅) := by
      intro j₁ j₂ hne
      dsimp only [Function.onFun]
      by_cases h1 : fourIntervalPoint j₁ ∈ A <;>
        by_cases h2 : fourIntervalPoint j₂ ∈ A <;>
        simp [h1, h2, fourIntervalPoint_injective.ne hne]
    have hmeas_j : ∀ j : Fin 4, MeasurableSet
        (if fourIntervalPoint j ∈ A then ({fourIntervalPoint j} : Set unitInterval) else ∅) :=
      fun j ↦ by split_ifs <;> simp
    rw [hA_eq, hAS, measure_iUnion hdisj hmeas_j, tsum_fintype]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  have hbind_eq : ((θ : Measure unitInterval).bind (nearestKernel θ 3 4)) A =
      (4 : ℝ≥0∞)⁻¹ * ∑ i : Fin 4, nearestKernel θ 3 4 (fourIntervalPoint i) A := by
    rw [Measure.bind_apply hA (Kernel.aemeasurable _), coe_fourIntervalUniformProb,
      lintegral_smul_measure, lintegral_add_measure, lintegral_add_measure, lintegral_add_measure,
      lintegral_dirac' _ ((nearestKernel θ 3 4).measurable_coe hA),
      lintegral_dirac' _ ((nearestKernel θ 3 4).measurable_coe hA),
      lintegral_dirac' _ ((nearestKernel θ 3 4).measurable_coe hA),
      lintegral_dirac' _ ((nearestKernel θ 3 4).measurable_coe hA), Fin.sum_univ_four]
    rfl
  rw [hbind_eq, hsplit_meas (θ : Measure unitInterval) hθ_compl]
  simp_rw [fun i ↦ hsplit_meas (nearestKernel θ 3 4 (fourIntervalPoint i)) (hker_compl _),
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [θ]
  by_cases hj : fourIntervalPoint j ∈ A
  · simp only [hj, ↓reduceIte, ← Finset.mul_sum, fourIntervalUniformProb_singleton]
    have hcol_real : ∑ i : Fin 4,
        (nearestKernel fourIntervalUniformProb 3 4 (fourIntervalPoint i)).real
          {fourIntervalPoint j} = 1 := by
      simp_rw [nearestKernel_fourIntervalUniformProb_three_four]
      fin_cases j <;>
        norm_num [Fin.sum_univ_four, fourIntervalTransition, fourIntervalTransitionInt]
    have hcol_enn :
        (∑ i : Fin 4,
          nearestKernel fourIntervalUniformProb 3 4 (fourIntervalPoint i) {fourIntervalPoint j}) =
          1 := by
      have hsum :
          (∑ i : Fin 4,
            nearestKernel fourIntervalUniformProb 3 4 (fourIntervalPoint i)
              {fourIntervalPoint j}) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top _ _
      rw [← ENNReal.toReal_eq_toReal_iff' hsum ENNReal.one_ne_top,
        ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _, ENNReal.toReal_one]
      simpa only [measureReal_def] using hcol_real
    rw [hcol_enn, mul_one]
  · simp [hj]

end DiscreteFourPointExample

end Papers.arxiv_2403_18153
