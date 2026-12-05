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

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2403_18153.Feller

/-!
# Counterexample to the Feller Property of `nearestKernel`

Constructs the probability measure $\theta = \frac{1}{3}(\delta_0 + \delta_1 + \lambda)$ on the
compact interval `[0, 1]` (`unitInterval`), verifies that independent $\theta$-samples have
positive probability of tying in distance from $1/2$, and proves that the nearest-sample Markov
kernel `Papers.arxiv_2403_18153.nearestKernel` with $(j, k) = (1, 2)$ fails the Feller property
at $1/2$. All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_18153.fellerCounterexampleMeasure`,
  `Papers.arxiv_2403_18153.fellerCounterexampleMeasure_def`,
  `Papers.arxiv_2403_18153.coe_fellerCounterexampleMeasure`: the probability measure
  $\frac{1}{3}(\delta_0 + \delta_1 + \lambda)$ on `unitInterval`.
* `Papers.arxiv_2403_18153.not_hasNoDistTiesAt_fellerCounterexample`: distance ties occur with
  positive probability under `fellerCounterexampleMeasure` at `1 / 2 : unitInterval`.
* `Papers.arxiv_2403_18153.not_isFellerKernel_fellerCounterexample`:
  `nearestKernel fellerCounterexampleMeasure 1 2` is not a Feller kernel because expectations fail
  to be continuous at `1 / 2 : unitInterval`.

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 2.1
  (`\label{sec:Feller}`, lines 308–316): counterexample $\theta = \frac{1}{3}(\delta_0 + \delta_1
  + \lambda)$ on $S = [0, 1]$ where weak continuity of $K(x_i, \cdot)$ at $1/2$ fails due to
  distance ties.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18153

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-- The counterexample probability measure $\frac{1}{3}(\delta_0 + \delta_1 + \lambda)$ on
`[0, 1]`. -/
def fellerCounterexampleMeasure : ProbabilityMeasure unitInterval :=
  ⟨(3 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1 + volume), ⟨by
    simp only [smul_apply, FunLike.coe_add, Pi.add_apply, measure_univ, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩⟩

/-- Underlying measure of `fellerCounterexampleMeasure`. -/
@[simp, grind =]
theorem coe_fellerCounterexampleMeasure :
    (fellerCounterexampleMeasure : Measure unitInterval) =
      (3 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1 + volume) := by
  rfl

/-- Characterization of `fellerCounterexampleMeasure` as a `ProbabilityMeasure` subtype. -/
theorem fellerCounterexampleMeasure_def :
    fellerCounterexampleMeasure =
      ⟨(3 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1 + volume),
        coe_fellerCounterexampleMeasure ▸ fellerCounterexampleMeasure.prop⟩ :=
  Subtype.ext coe_fellerCounterexampleMeasure

/-- Two independent samples from `fellerCounterexampleMeasure` have positive probability of lying
at equal distance from `1 / 2 : unitInterval`, witnessed by the atom pair `(0, 1)`. -/
theorem not_hasNoDistTiesAt_fellerCounterexample :
    ¬ HasNoDistTiesAt fellerCounterexampleMeasure
        ⟨1 / 2, ⟨one_half_pos.le, one_half_lt_one.le⟩⟩ := by
  rw [hasNoDistTiesAt_iff]
  intro hzero
  let xHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  have hsub : ({(0 : unitInterval)} ×ˢ {(1 : unitInterval)} :
      Set (unitInterval × unitInterval)) ⊆
      {p : unitInterval × unitInterval | dist xHalf p.1 = dist xHalf p.2} := by
    rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    simp only [Set.mem_singleton_iff] at hy₁ hy₂
    subst hy₁ hy₂
    simp [Subtype.dist_eq, Real.dist_eq, xHalf]
    norm_num
  have hprod_zero : ((fellerCounterexampleMeasure : Measure unitInterval).prod
      (fellerCounterexampleMeasure : Measure unitInterval))
      ({(0 : unitInterval)} ×ˢ {(1 : unitInterval)}) = 0 :=
    measure_mono_null hsub hzero
  rw [Measure.prod_prod] at hprod_zero
  have h0_ne : (fellerCounterexampleMeasure : Measure unitInterval) {0} ≠ 0 := by
    rw [coe_fellerCounterexampleMeasure]
    simp [smul_eq_mul]
  have h1_ne : (fellerCounterexampleMeasure : Measure unitInterval) {1} ≠ 0 := by
    rw [coe_fellerCounterexampleMeasure]
    simp [smul_eq_mul]
  exact mul_ne_zero h0_ne h1_ne hprod_zero

private lemma volume_dist_eq_null (x₀ y₀ : unitInterval) :
    (volume : Measure unitInterval) {y : unitInterval | dist x₀ y₀ = dist x₀ y} = 0 := by
  have hsub : {y : unitInterval | dist x₀ y₀ = dist x₀ y} ⊆
      ({⟨max 0 (min 1 ((x₀ : ℝ) + dist x₀ y₀)),
          ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩⟩,
        ⟨max 0 (min 1 ((x₀ : ℝ) - dist x₀ y₀)),
          ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩⟩} : Set unitInterval) := by
    intro y hy
    simp only [Set.mem_ofPred_eq, Subtype.dist_eq, Real.dist_eq] at hy
    have hy_abs : |(x₀ : ℝ) - y| = dist x₀ y₀ := hy.symm
    rcases (abs_eq (dist_nonneg (x := x₀) (y := y₀))).mp hy_abs with h | h
    · right
      apply Subtype.ext
      have hy_val : (y : ℝ) = (x₀ : ℝ) - dist x₀ y₀ := by linarith
      have hy_mem := y.2
      simp only [Set.mem_Icc] at hy_mem
      simp [← hy_val, min_eq_right hy_mem.2, max_eq_right hy_mem.1]
    · left
      apply Subtype.ext
      have hy_val : (y : ℝ) = (x₀ : ℝ) + dist x₀ y₀ := by linarith
      have hy_mem := y.2
      simp only [Set.mem_Icc] at hy_mem
      simp [← hy_val, min_eq_right hy_mem.2, max_eq_right hy_mem.1]
  refine measure_mono_null hsub ?_
  exact Set.Finite.measure_zero (Set.toFinite _) _

private lemma tieGroup_two_eq_univ_of_eq {S : Type*} [PseudoMetricSpace S] (x y₀ y₁ : S)
    (h : dist x y₀ = dist x y₁) : tieGroup x ![y₀, y₁] 1 = Finset.univ := by
  ext i
  suffices i ∈ tieGroup x ![y₀, y₁] 1 by simp [this]
  rw [mem_tieGroup, closerCount_def, tieCount_def, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> simp [h]

private lemma tieGroup_two_eq_zero_of_lt {S : Type*} [PseudoMetricSpace S] (x y₀ y₁ : S)
    (h : dist x y₀ < dist x y₁) : tieGroup x ![y₀, y₁] 1 = {0} := by
  ext i
  fin_cases i
  · refine iff_of_true ?_ (Finset.mem_singleton_self _)
    rw [mem_tieGroup, closerCount_def, tieCount_def, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [h.not_gt]
  · refine iff_of_false ?_ (by decide)
    rw [mem_tieGroup, closerCount_def, tieCount_def, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [h]

private lemma tieGroup_two_eq_one_of_lt {S : Type*} [PseudoMetricSpace S] (x y₀ y₁ : S)
    (h : dist x y₁ < dist x y₀) : tieGroup x ![y₀, y₁] 1 = {1} := by
  ext i
  fin_cases i
  · refine iff_of_false ?_ (by decide)
    rw [mem_tieGroup, closerCount_def, tieCount_def, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [h]
  · refine iff_of_true ?_ (Finset.mem_singleton_self _)
    rw [mem_tieGroup, closerCount_def, tieCount_def, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [h.not_gt]

private def fellerTestBCF : BoundedContinuousFunction unitInterval ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y : unitInterval ↦ max 0 (1 - 4 * (y : ℝ)))
    (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_subtype_val)))
    1 fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      have hy0 : (0 : ℝ) ≤ y := y.2.1
      exact max_le zero_le_one (by linarith)

private lemma fellerTestBCF_norm_le : ‖fellerTestBCF‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).mpr fun y ↦ by
    change ‖max 0 (1 - 4 * (y : ℝ))‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
    have hy0 : (0 : ℝ) ≤ y := y.2.1
    exact max_le zero_le_one (by linarith)

private lemma fellerTestBCF_zero : fellerTestBCF 0 = 1 := by
  change max (0 : ℝ) (1 - 4 * ((0 : unitInterval) : ℝ)) = 1
  simp

private lemma fellerTestBCF_one : fellerTestBCF 1 = 0 := by
  change max (0 : ℝ) (1 - 4 * ((1 : unitInterval) : ℝ)) = 0
  norm_num

private def fellerStepAvg (f : BoundedContinuousFunction unitInterval ℝ) (x : unitInterval)
    (p : unitInterval × unitInterval) : ℝ :=
  if dist x p.1 < dist x p.2 then f p.1
  else if dist x p.2 < dist x p.1 then f p.2
  else (2 : ℝ)⁻¹ * (f p.1 + f p.2)

private lemma fellerStepAvg_eq_tieGroup (f : BoundedContinuousFunction unitInterval ℝ)
    (x : unitInterval) (p : unitInterval × unitInterval) :
    ((tieGroup x ![p.1, p.2] 1).card : ℝ)⁻¹ *
        ∑ i ∈ tieGroup x ![p.1, p.2] 1, f (![p.1, p.2] i) =
      fellerStepAvg f x p := by
  rcases lt_trichotomy (dist x p.1) (dist x p.2) with hlt | heq | hgt
  · rw [tieGroup_two_eq_zero_of_lt x p.1 p.2 hlt]
    simp [fellerStepAvg, hlt]
  · rw [tieGroup_two_eq_univ_of_eq x p.1 p.2 heq]
    simp [fellerStepAvg, heq, Fin.sum_univ_two]
  · rw [tieGroup_two_eq_one_of_lt x p.1 p.2 hgt]
    simp [fellerStepAvg, hgt, hgt.not_gt]

private lemma measurable_fellerStepAvg (f : BoundedContinuousFunction unitInterval ℝ)
    (x : unitInterval) : Measurable (fellerStepAvg f x) := by
  have h1 : Measurable fun p : unitInterval × unitInterval ↦ dist x p.1 :=
    (continuous_const.dist continuous_fst).measurable
  have h2 : Measurable fun p : unitInterval × unitInterval ↦ dist x p.2 :=
    (continuous_const.dist continuous_snd).measurable
  have hf1 : Measurable fun p : unitInterval × unitInterval ↦ f p.1 :=
    f.continuous.measurable.comp measurable_fst
  have hf2 : Measurable fun p : unitInterval × unitInterval ↦ f p.2 :=
    f.continuous.measurable.comp measurable_snd
  refine Measurable.ite (measurableSet_lt h1 h2) hf1 ?_
  exact Measurable.ite (measurableSet_lt h2 h1) hf2 (measurable_const.mul (hf1.add hf2))

private lemma norm_fellerStepAvg_le (f : BoundedContinuousFunction unitInterval ℝ) (hf : ‖f‖ ≤ 1)
    (x : unitInterval) (p : unitInterval × unitInterval) :
    ‖fellerStepAvg f x p‖ ≤ 1 := by
  rw [← fellerStepAvg_eq_tieGroup f x p]
  exact
    (norm_tieGroup_avg_le (j := 1) (k := 2) (by decide) (by decide) f x ![p.1, p.2]).trans hf

private lemma integrable_fellerStepAvg (f : BoundedContinuousFunction unitInterval ℝ)
    (hf : ‖f‖ ≤ 1) (x : unitInterval) (m : Measure (unitInterval × unitInterval))
    [IsFiniteMeasure m] :
    Integrable (fellerStepAvg f x) m :=
  Integrable.of_bound (measurable_fellerStepAvg f x).stronglyMeasurable.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (norm_fellerStepAvg_le f hf x))

private lemma fellerCounterexample_prod_decomp :
    ((fellerCounterexampleMeasure : Measure unitInterval).prod
        (fellerCounterexampleMeasure : Measure unitInterval)) =
      ((3 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)⁻¹) •
        ((Measure.dirac (0 : unitInterval) + Measure.dirac (1 : unitInterval)).prod
            (Measure.dirac (0 : unitInterval) + Measure.dirac (1 : unitInterval)) +
          ((Measure.dirac (0 : unitInterval) + Measure.dirac (1 : unitInterval)).prod
              (volume : Measure unitInterval) +
            (volume : Measure unitInterval).prod
              (Measure.dirac (0 : unitInterval) + Measure.dirac (1 : unitInterval)) +
            (volume : Measure unitInterval).prod (volume : Measure unitInterval))) := by
  let ν : Measure unitInterval :=
    Measure.dirac (0 : unitInterval) + Measure.dirac (1 : unitInterval)
  let vol : Measure unitInterval := (volume : Measure unitInterval)
  have hμ_eq : (fellerCounterexampleMeasure : Measure unitInterval) =
      (3 : ℝ≥0∞)⁻¹ • (ν + vol) := by
    simp [ν, vol, add_assoc]
  have hfin_c : IsFiniteMeasure ((3 : ℝ≥0∞)⁻¹ • (ν + vol)) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (by simp) (measure_lt_top (ν + vol) Set.univ)⟩
  rw [hμ_eq, Measure.prod_smul_left]
  have hright : (ν + vol).prod ((3 : ℝ≥0∞)⁻¹ • (ν + vol)) =
      (3 : ℝ≥0∞)⁻¹ • ((ν + vol).prod (ν + vol)) := by
    ext s hs
    rw [Measure.prod_apply hs, smul_apply, Measure.prod_apply hs, smul_eq_mul]
    simp_rw [smul_apply, smul_eq_mul]
    rw [lintegral_const_mul _ (measurable_measure_prodMk_left hs)]
  have hsplit : (ν + vol).prod (ν + vol) =
      ν.prod ν + (ν.prod vol + vol.prod ν + vol.prod vol) := by
    rw [Measure.add_prod, Measure.prod_add (μ := ν) (ν := ν) vol,
      Measure.prod_add (μ := vol) (ν := ν) vol]
    ac_rfl
  rw [hright, smul_smul, hsplit]

private lemma fellerCounterexample_rho_null (xHalf : unitInterval) :
    ((Measure.dirac (0 : unitInterval) + Measure.dirac (1 : unitInterval)).prod
          (volume : Measure unitInterval) +
        (volume : Measure unitInterval).prod
          (Measure.dirac (0 : unitInterval) + Measure.dirac (1 : unitInterval)) +
        (volume : Measure unitInterval).prod (volume : Measure unitInterval))
      {p : unitInterval × unitInterval | dist xHalf p.1 = dist xHalf p.2} = 0 := by
  let ν : Measure unitInterval :=
    Measure.dirac (0 : unitInterval) + Measure.dirac (1 : unitInterval)
  let vol : Measure unitInterval := (volume : Measure unitInterval)
  let D₀ : Set (unitInterval × unitInterval) := {p | dist xHalf p.1 = dist xHalf p.2}
  have hD₀_meas : MeasurableSet D₀ :=
    (isClosed_eq (continuous_const.dist continuous_fst)
      (continuous_const.dist continuous_snd)).measurableSet
  have h1 : (ν.prod vol) D₀ = 0 := by
    rw [Measure.prod_apply hD₀_meas]
    have h0 : ∀ y₀ : unitInterval, vol (Prod.mk y₀ ⁻¹' D₀) = 0 := fun y₀ ↦
      volume_dist_eq_null xHalf y₀
    simp [h0]
  have h2 : (vol.prod ν) D₀ = 0 := by
    rw [Measure.prod_apply_symm hD₀_meas]
    have h0 : ∀ y₁ : unitInterval, vol ((fun x ↦ (x, y₁)) ⁻¹' D₀) = 0 := fun y₁ ↦ by
      have heq : (fun x ↦ (x, y₁)) ⁻¹' D₀ =
          {y₀ : unitInterval | dist xHalf y₁ = dist xHalf y₀} := by
        ext y₀
        simp [D₀, eq_comm]
      rw [heq]
      exact volume_dist_eq_null xHalf y₁
    simp [h0]
  have h3 : (vol.prod vol) D₀ = 0 := by
    rw [Measure.prod_apply hD₀_meas]
    have h0 : ∀ y₀ : unitInterval, vol (Prod.mk y₀ ⁻¹' D₀) = 0 := fun y₀ ↦
      volume_dist_eq_null xHalf y₀
    simp [h0]
  simp only [FunLike.coe_add, Pi.add_apply]
  change (ν.prod vol) D₀ + (vol.prod ν) D₀ + (vol.prod vol) D₀ = 0
  rw [h1, h2, h3]
  norm_num

/-- `nearestKernel fellerCounterexampleMeasure 1 2` is not a Feller kernel: expectations fail to
be continuous at `1 / 2 : unitInterval`. -/
theorem not_isFellerKernel_fellerCounterexample :
    ¬ IsFellerKernel (nearestKernel fellerCounterexampleMeasure 1 2) := by
  intro hF
  let ν : Measure unitInterval :=
    Measure.dirac (0 : unitInterval) + Measure.dirac (1 : unitInterval)
  let vol : Measure unitInterval := (volume : Measure unitInterval)
  let ρ : Measure (unitInterval × unitInterval) := ν.prod vol + vol.prod ν + vol.prod vol
  have hνν : ν.prod ν =
      Measure.dirac (0, 0) + Measure.dirac (0, 1) +
        Measure.dirac (1, 0) + Measure.dirac (1, 1) := by
    simp only [ν, Measure.add_prod, Measure.prod_add, Measure.dirac_prod_dirac]
    ac_rfl
  have hint_νν : ∀ x : unitInterval,
      ∫ p, fellerStepAvg fellerTestBCF x p ∂(ν.prod ν) =
        fellerStepAvg fellerTestBCF x (0, 0) + fellerStepAvg fellerTestBCF x (0, 1) +
          fellerStepAvg fellerTestBCF x (1, 0) + fellerStepAvg fellerTestBCF x (1, 1) := by
    intro x
    have hi := fun m [IsFiniteMeasure m] ↦
      integrable_fellerStepAvg fellerTestBCF fellerTestBCF_norm_le x m
    rw [hνν,
      integral_add_measure (((hi _).add_measure (hi _)).add_measure (hi _)) (hi _),
      integral_add_measure ((hi _).add_measure (hi _)) (hi _),
      integral_add_measure (hi _) (hi _)]
    simp only [integral_dirac' _ _ (measurable_fellerStepAvg fellerTestBCF x).stronglyMeasurable]
  have hint_ker : ∀ x : unitInterval,
      ∫ y, fellerTestBCF y ∂nearestKernel fellerCounterexampleMeasure 1 2 x =
        (1 / 9 : ℝ) *
          (∫ p, fellerStepAvg fellerTestBCF x p ∂(ν.prod ν) +
            ∫ p, fellerStepAvg fellerTestBCF x p ∂ρ) := by
    intro x
    rw [integral_nearestKernel (j := 1) (k := 2) (by decide) (by decide) x fellerTestBCF]
    have hmp := measurePreserving_finTwoArrow (fellerCounterexampleMeasure : Measure unitInterval)
    have heq_fn : (fun q : Fin 2 → unitInterval ↦
        ((tieGroup x q 1).card : ℝ)⁻¹ * ∑ i ∈ tieGroup x q 1, fellerTestBCF (q i)) =
        fun q ↦ fellerStepAvg fellerTestBCF x (MeasurableEquiv.finTwoArrow q) := by
      ext q
      have hq : ![q 0, q 1] = q := by ext i; fin_cases i <;> rfl
      conv_lhs => rw [← hq]
      rw [fellerStepAvg_eq_tieGroup fellerTestBCF x (q 0, q 1)]
      rfl
    have hi := fun m [IsFiniteMeasure m] ↦
      integrable_fellerStepAvg fellerTestBCF fellerTestBCF_norm_le x m
    rw [heq_fn, hmp.integral_comp' (fellerStepAvg fellerTestBCF x),
      fellerCounterexample_prod_decomp]
    change ∫ p, fellerStepAvg fellerTestBCF x p ∂(((3 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)⁻¹) •
      (ν.prod ν + ρ)) = _
    rw [integral_smul_measure, integral_add_measure (hi _) (hi _), smul_eq_mul]
    congr 1
    simp [ENNReal.toReal_mul]
    norm_num
  let xHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let xn : ℕ → unitInterval := fun n ↦ ⟨1 / 2 - 1 / ((n : ℝ) + 4), ⟨by
    have h4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith, by
    have hpos : 0 < 1 / ((n : ℝ) + 4) := by positivity
    linarith⟩⟩
  have hxn_tend : Tendsto xn atTop (𝓝 xHalf) := by
    rw [tendsto_subtype_rng]
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [xn, xHalf] using tendsto_const_nhds.sub h1
  have hG00 : ∀ x : unitInterval, fellerStepAvg fellerTestBCF x (0, 0) = 1 := fun x ↦ by
    simp [fellerStepAvg, fellerTestBCF_zero]
    norm_num
  have hG11 : ∀ x : unitInterval, fellerStepAvg fellerTestBCF x (1, 1) = 0 := fun x ↦ by
    simp [fellerStepAvg, fellerTestBCF_one]
  have hxn_νν : ∀ n : ℕ, ∫ p, fellerStepAvg fellerTestBCF (xn n) p ∂(ν.prod ν) = 3 := fun n ↦ by
    have hlt : dist (xn n) 0 < dist (xn n) 1 := by
      simp only [Subtype.dist_eq, Real.dist_eq, xn]
      have hpos : 0 < 1 / ((n : ℝ) + 4) := by positivity
      have h4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hle : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      rw [Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, abs_of_nonneg (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    have hG01 : fellerStepAvg fellerTestBCF (xn n) (0, 1) = 1 := by
      simp [fellerStepAvg, hlt, fellerTestBCF_zero]
    have hG10 : fellerStepAvg fellerTestBCF (xn n) (1, 0) = 1 := by
      simp [fellerStepAvg, hlt, hlt.not_gt, fellerTestBCF_zero]
    rw [hint_νν, hG00, hG11, hG01, hG10]
    norm_num
  have hxHalf_νν : ∫ p, fellerStepAvg fellerTestBCF xHalf p ∂(ν.prod ν) = 2 := by
    have heq : dist xHalf 0 = dist xHalf 1 := by
      simp [Subtype.dist_eq, Real.dist_eq, xHalf]
      norm_num
    have hG01 : fellerStepAvg fellerTestBCF xHalf (0, 1) = 1 / 2 := by
      simp [fellerStepAvg, heq, fellerTestBCF_zero, fellerTestBCF_one]
    have hG10 : fellerStepAvg fellerTestBCF xHalf (1, 0) = 1 / 2 := by
      simp [fellerStepAvg, heq.symm, fellerTestBCF_zero, fellerTestBCF_one]
    rw [hint_νν, hG00, hG11, hG01, hG10]
    norm_num
  have hρ_null : ρ {p : unitInterval × unitInterval | dist xHalf p.1 = dist xHalf p.2} = 0 :=
    fellerCounterexample_rho_null xHalf
  have hρ_tend : Tendsto (fun n ↦ ∫ p, fellerStepAvg fellerTestBCF (xn n) p ∂ρ) atTop
      (𝓝 (∫ p, fellerStepAvg fellerTestBCF xHalf p ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦
        (measurable_fellerStepAvg fellerTestBCF (xn n)).stronglyMeasurable.aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦
        Filter.Eventually.of_forall
          (norm_fellerStepAvg_le fellerTestBCF fellerTestBCF_norm_le (xn n)))
      ?_
    have hae : ∀ᵐ p ∂ρ, dist xHalf p.1 ≠ dist xHalf p.2 := by
      simpa [ae_iff] using hρ_null
    filter_upwards [hae] with p hp
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · have hopen : IsOpen {x : unitInterval | dist x p.1 < dist x p.2} :=
        isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
      have hnhds : ∀ᶠ n in atTop, dist (xn n) p.1 < dist (xn n) p.2 :=
        hxn_tend.eventually (hopen.mem_nhds hlt)
      exact tendsto_const_nhds.congr' (hnhds.mono fun n hn ↦ by
        simp [fellerStepAvg, hlt, hn])
    · have hopen : IsOpen {x : unitInterval | dist x p.2 < dist x p.1} :=
        isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
      have hnhds : ∀ᶠ n in atTop, dist (xn n) p.2 < dist (xn n) p.1 :=
        hxn_tend.eventually (hopen.mem_nhds hgt)
      exact tendsto_const_nhds.congr' (hnhds.mono fun n hn ↦ by
        simp [fellerStepAvg, hgt, hgt.not_gt, hn, hn.not_gt])
  have hF_tend : Tendsto
      (fun n ↦ ∫ y, fellerTestBCF y ∂nearestKernel fellerCounterexampleMeasure 1 2 (xn n))
      atTop (𝓝 (∫ y, fellerTestBCF y ∂nearestKernel fellerCounterexampleMeasure 1 2 xHalf)) :=
    (isFellerKernel_iff.mp hF fellerTestBCF).continuousAt.tendsto.comp hxn_tend
  have hLHS_tend : Tendsto
      (fun n ↦ ∫ y, fellerTestBCF y ∂nearestKernel fellerCounterexampleMeasure 1 2 (xn n))
      atTop (𝓝 ((1 / 9 : ℝ) * (3 + ∫ p, fellerStepAvg fellerTestBCF xHalf p ∂ρ))) := by
    have heq :
        (fun n ↦ ∫ y, fellerTestBCF y ∂nearestKernel fellerCounterexampleMeasure 1 2 (xn n)) =
        fun n ↦ (1 / 9 : ℝ) * (3 + ∫ p, fellerStepAvg fellerTestBCF (xn n) p ∂ρ) := by
      ext n
      rw [hint_ker, hxn_νν]
    rw [heq]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.add hρ_tend)
  have hEq := tendsto_nhds_unique hLHS_tend hF_tend
  rw [hint_ker, hxHalf_νν] at hEq
  linarith

end Papers.arxiv_2403_18153
