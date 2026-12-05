module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "Conditional uncorrelation
   equals independence", arXiv:2406.01849, https://arxiv.org/abs/2406.01849, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130175. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.Probability.Independence.Integration

/-!
# Rectangle-Conditioned Moments, Signed Radon–Nikodym Derivatives, and Weighted Pushforwards

This module formalizes the measure-theoretic conditioning, signed Radon–Nikodym differentiation,
Besicovitch ball differentiation, weighted pushforward measures, and two-atom counterexamples
underlying the characterization of stochastic independence via rectangle-conditioned uncorrelation
(`arXiv:2406.01849`).

## Main declarations

* `integral_cond_eq_div_measureReal`, `integral_cond_eq_integral_indicator_div`,
  `covariance_eq_sub_of_integrable`.
* `rectEvent`, `measurableSet_rectEvent`, `condRectCov`, `condRectStdDev`, `condRectCorr`,
  `condRectCorr_eq_div_condRectStdDev`, `memLp_two_cond_rectEvent_of_subset_Icc`,
  `memLp_two_cond_rectEvent_right_of_subset_Icc`, `integrable_mul_cond_rectEvent_of_subset_Icc`,
  `condRectCov_eq_sub_of_subset_Icc`, `abs_condRectCorr_le_one_of_subset_Icc`,
  `cond_rectEvent_of_indepFun`, `integral_mul_cond_rectEvent_of_indepFun`,
  `condRectCov_eq_zero_of_indepFun`, `condRectCorr_eq_zero_of_indepFun`.
* `signedMeasure_apply_eq_setIntegral_rnDeriv`, `ae_eq_of_forall_setIntegral_eq`,
  `signedMeasure_rnDeriv_ae_eq_of_setIntegral_eq`, `signedMeasure_rnDeriv_chain_rule`,
  `signedMeasure_rnDeriv_eq_div_rnDeriv`, `ae_tendsto_measureReal_closedBall_div_rnDeriv`,
  `ae_tendsto_signedMeasure_closedBall_div_rnDeriv`, `ae_tendsto_measureReal_Icc_div_rnDeriv`,
  `ae_tendsto_signedMeasure_Icc_div_rnDeriv`.
* `weightedPushforwardMeasure`, `weightedSignedPushforwardMeasure`,
  `isFiniteMeasure_weightedPushforwardMeasure`, `weightedPushforwardMeasure_real_apply`,
  `weightedSignedPushforwardMeasure_apply`, `integrable_id_weightedPushforwardMeasure`,
  `weightedSignedPushforwardMeasure_eq_setIntegral`,
  `weightedSignedPushforwardMeasure_absolutelyContinuous`,
  `rnDeriv_weightedSignedPushforwardMeasure`, `marginalWeightedDensity`,
  `integrable_marginalWeightedDensity`,
  `weightedPushforwardMeasure_real_eq_setIntegral_marginalWeightedDensity`,
  `integrable_mul_marginalWeightedDensity`,
  `weightedSignedPushforwardMeasure_eq_setIntegral_mul_marginalWeightedDensity`,
  `exists_jointDensity_weightedPushforward_witness`.
* `twoPointMeasureOne`, `twoPointMeasureTwo`, `isProbabilityMeasure_twoPointMeasureOne`,
  `isProbabilityMeasure_twoPointMeasureTwo`, `twoPointMeasureTwo_absolutelyContinuous`,
  `twoPointMeasureOne_Iic_ne_zero_iff`, `twoPointMeasureTwo_div_twoPointMeasureOne_Iic`,
  `rnDeriv_twoPointMeasureTwo_zero`, `rnDeriv_twoPointMeasureTwo_one`,
  `rnDeriv_twoPointMeasureTwo_one_ne_of_ne`.

## Source correspondence

* `arXiv:2406.01849`: Section 2, Section 3 (Lemma 3 and joint-density example), and Section 4
  (Remark 1).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_01849

open MeasureTheory ProbabilityTheory Filter Set
open scoped MeasureTheory ProbabilityTheory ENNReal Topology

/-! ### 1. Conditional Expectation on Events and `L¹` Covariance -/

section ConditionalExpectationAndCovariance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The expectation of `Z` under `P[|U]` equals `(∫ ω in U, Z ω ∂P) / P.real U`. -/
theorem integral_cond_eq_div_measureReal (P : Measure Ω) (U : Set Ω) (Z : Ω → ℝ) :
    ∫ ω, Z ω ∂(P[|U]) = (∫ ω in U, Z ω ∂P) / P.real U := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    smul_eq_mul, inv_mul_eq_div]

/-- For measurable `U`, `∫ ω, Z ω ∂(P[|U]) = (∫ ω, U.indicator Z ω ∂P) / P.real U`. -/
theorem integral_cond_eq_integral_indicator_div (P : Measure Ω) {U : Set Ω} (hU : MeasurableSet U)
    (Z : Ω → ℝ) : ∫ ω, Z ω ∂(P[|U]) = (∫ ω, U.indicator Z ω ∂P) / P.real U := by
  rw [integral_cond_eq_div_measureReal, integral_indicator hU]

/-- Under a probability measure `P`, `cov[X, Y; P] = P[X * Y] - P[X] * P[Y]` for `L¹` pairs. -/
theorem covariance_eq_sub_of_integrable {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) (hXY : Integrable (X * Y) P) :
    cov[X, Y; P] = P[X * Y] - P[X] * P[Y] := by
  simp_rw [covariance, sub_mul, mul_sub]; repeat rw [integral_sub]
  · simp_rw [integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]
    change (P[X * Y] - P[X] * P[Y]) - (P[X] * P[Y] - P[X] * P[Y]) = P[X * Y] - P[X] * P[Y]; ring
  · exact hY.const_mul _
  · exact integrable_const _
  · exact hXY
  · exact hX.mul_const _
  · exact hXY.sub (hX.mul_const _)
  · exact (hY.const_mul _).sub (integrable_const _)

end ConditionalExpectationAndCovariance

/-! ### 2. Rectangle-Conditioned Covariance, Standard Deviation, and Correlation -/

section RectangleConditioning

variable {Ω : Type*}

/-- The rectangle conditioning event `{ω | X ω ∈ A ∧ Y ω ∈ B} = X ⁻¹' A ∩ Y ⁻¹' B`. -/
def rectEvent (X Y : Ω → ℝ) (A B : Set ℝ) : Set Ω := X ⁻¹' A ∩ Y ⁻¹' B

/-- Definitional unfolding of `rectEvent`. -/
theorem rectEvent_def (X Y : Ω → ℝ) (A B : Set ℝ) : rectEvent X Y A B = X ⁻¹' A ∩ Y ⁻¹' B := by rfl

@[simp, grind =] theorem mem_rectEvent_iff {X Y : Ω → ℝ} {A B : Set ℝ} {ω : Ω} :
    ω ∈ rectEvent X Y A B ↔ X ω ∈ A ∧ Y ω ∈ B := by rfl

/-- `rectEvent X Y A B` is the preimage of `A ×ˢ B` under `ω ↦ (X ω, Y ω)`. -/
theorem rectEvent_eq_preimage_prod (X Y : Ω → ℝ) (A B : Set ℝ) :
    rectEvent X Y A B = (fun ω ↦ (X ω, Y ω)) ⁻¹' (A ×ˢ B) := by rfl

/-- Swapping `(X, A)` and `(Y, B)` leaves `rectEvent` unchanged. -/
theorem rectEvent_comm (X Y : Ω → ℝ) (A B : Set ℝ) : rectEvent X Y A B = rectEvent Y X B A := by
  exact Set.inter_comm _ _

variable [MeasurableSpace Ω]

/-- `rectEvent X Y A B` is measurable whenever `X`, `Y`, `A`, and `B` are measurable. -/
theorem measurableSet_rectEvent {X Y : Ω → ℝ} {A B : Set ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hA : MeasurableSet A) (hB : MeasurableSet B) : MeasurableSet (rectEvent X Y A B) :=
  (hX hA).inter (hY hB)

/-- Covariance of `X` and `Y` conditioned on `rectEvent X Y A B` under `P`. -/
def condRectCov (X Y : Ω → ℝ) (A B : Set ℝ) (P : Measure Ω) : ℝ := cov[X, Y; P[|rectEvent X Y A B]]

/-- Definitional unfolding of `condRectCov`. -/
theorem condRectCov_def (X Y : Ω → ℝ) (A B : Set ℝ) (P : Measure Ω) :
    condRectCov X Y A B P = cov[X, Y; P[|rectEvent X Y A B]] := by rfl

/-- Conditional standard deviation of `Z` given `rectEvent X Y A B` under `P`. -/
def condRectStdDev (Z X Y : Ω → ℝ) (A B : Set ℝ) (P : Measure Ω) : ℝ :=
  √Var[Z; P[|rectEvent X Y A B]]

/-- Definitional unfolding of `condRectStdDev`. -/
theorem condRectStdDev_def (Z X Y : Ω → ℝ) (A B : Set ℝ) (P : Measure Ω) :
    condRectStdDev Z X Y A B P = √Var[Z; P[|rectEvent X Y A B]] := by rfl

/-- Pearson linear correlation of `X` and `Y` conditioned on `rectEvent X Y A B` under `P`. -/
def condRectCorr (X Y : Ω → ℝ) (A B : Set ℝ) (P : Measure Ω) : ℝ :=
  pearsonCorr X Y (P[|rectEvent X Y A B])

/-- Definitional unfolding of `condRectCorr`. -/
theorem condRectCorr_def (X Y : Ω → ℝ) (A B : Set ℝ) (P : Measure Ω) :
    condRectCorr X Y A B P = pearsonCorr X Y (P[|rectEvent X Y A B]) := by rfl

/-- Symmetry of `condRectCov` under simultaneous swap of `(X, A)` and `(Y, B)`. -/
theorem condRectCov_comm (X Y : Ω → ℝ) (A B : Set ℝ) (P : Measure Ω) :
    condRectCov X Y A B P = condRectCov Y X B A P := by
  rw [condRectCov_def, condRectCov_def, rectEvent_comm, covariance_comm]

/-- Invariance of `condRectStdDev` under swapping `(X, A)` and `(Y, B)`. -/
theorem condRectStdDev_comm (Z X Y : Ω → ℝ) (A B : Set ℝ) (P : Measure Ω) :
    condRectStdDev Z X Y A B P = condRectStdDev Z Y X B A P := by
  rw [condRectStdDev_def, condRectStdDev_def, rectEvent_comm]

/-- Symmetry of `condRectCorr` under simultaneous swap of `(X, A)` and `(Y, B)`. -/
theorem condRectCorr_comm (X Y : Ω → ℝ) (A B : Set ℝ) (P : Measure Ω) :
    condRectCorr X Y A B P = condRectCorr Y X B A P := by
  rw [condRectCorr_def, condRectCorr_def, rectEvent_comm, pearsonCorr_comm]

/-- `condRectCorr` as `condRectCov` divided by the product of conditional standard deviations. -/
theorem condRectCorr_eq_div_condRectStdDev (X Y : Ω → ℝ) (A B : Set ℝ) (P : Measure Ω) :
    condRectCorr X Y A B P =
      condRectCov X Y A B P / (condRectStdDev X X Y A B P * condRectStdDev Y X Y A B P) := by
  rw [condRectCorr_def, pearsonCorr_def, condRectCov_def, condRectStdDev_def, condRectStdDev_def]

@[simp, grind =] theorem condRectCov_zero_left (Y : Ω → ℝ) (A B : Set ℝ) (P : Measure Ω) :
    condRectCov 0 Y A B P = 0 := by simp [condRectCov]

@[simp, grind =] theorem condRectCov_zero_right (X : Ω → ℝ) (A B : Set ℝ) (P : Measure Ω) :
    condRectCov X 0 A B P = 0 := by simp [condRectCov]

@[simp] theorem condRectStdDev_nonneg (Z X Y : Ω → ℝ) (A B : Set ℝ) (P : Measure Ω) :
    0 ≤ condRectStdDev Z X Y A B P := Real.sqrt_nonneg _

@[simp, grind =] theorem condRectStdDev_zero (X Y : Ω → ℝ) (A B : Set ℝ) (P : Measure Ω) :
    condRectStdDev 0 X Y A B P = 0 := by simp [condRectStdDev]

@[simp, grind =] theorem condRectCorr_zero_left (Y : Ω → ℝ) (A B : Set ℝ) (P : Measure Ω) :
    condRectCorr 0 Y A B P = 0 := by simp [condRectCorr]

@[simp, grind =] theorem condRectCorr_zero_right (X : Ω → ℝ) (A B : Set ℝ) (P : Measure Ω) :
    condRectCorr X 0 A B P = 0 := by simp [condRectCorr]

/-- Any measurable real random variable `X` is in `L²(P[|rectEvent X Y A B])` whenever
`A ⊆ [a, b]`, without global moment assumptions. -/
theorem memLp_two_cond_rectEvent_of_subset_Icc {X Y : Ω → ℝ} {A B : Set ℝ} {a b : ℝ}
    (hX : Measurable X) (hA : A ⊆ Set.Icc a b) (P : Measure Ω) :
    MemLp X 2 (P[|rectEvent X Y A B]) := by
  set C : ℝ := max |a| |b|
  refine MemLp.of_bound hX.aestronglyMeasurable C ?_
  have hN_meas : MeasurableSet {ω | C < ‖X ω‖} := measurableSet_lt measurable_const hX.norm
  have hdisj : rectEvent X Y A B ∩ {ω | C < ‖X ω‖} = ∅ := by
    ext ω
    simp only [mem_inter_iff, mem_rectEvent_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false,
      not_and, not_lt]
    intro hω
    obtain ⟨haX, hXb⟩ := hA hω.1
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(le_trans (neg_le_neg (le_max_left |a| |b|)) (neg_abs_le a)).trans haX,
      hXb.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
  have hnull : (P[|rectEvent X Y A B]) {ω | C < ‖X ω‖} = 0 := by
    rw [cond_apply' hN_meas, hdisj, measure_empty, mul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with ω hω using not_lt.mp hω

/-- Any measurable real random variable `Y` is in `L²(P[|rectEvent X Y A B])` when `B ⊆ [c, d]`. -/
theorem memLp_two_cond_rectEvent_right_of_subset_Icc {X Y : Ω → ℝ} {A B : Set ℝ} {c d : ℝ}
    (hY : Measurable Y) (hB : B ⊆ Set.Icc c d) (P : Measure Ω) :
    MemLp Y 2 (P[|rectEvent X Y A B]) := by
  rw [rectEvent_comm]
  exact memLp_two_cond_rectEvent_of_subset_Icc hY hB P

/-- On any bounded rectangle `A ×ˢ B ⊆ [a, b] ×ˢ [c, d]`, `X * Y` is integrable under
`P[|rectEvent X Y A B]` without global moment assumptions. -/
theorem integrable_mul_cond_rectEvent_of_subset_Icc {X Y : Ω → ℝ} {A B : Set ℝ} {a b c d : ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hA : A ⊆ Set.Icc a b) (hB : B ⊆ Set.Icc c d)
    (P : Measure Ω) : Integrable (X * Y) (P[|rectEvent X Y A B]) :=
  (memLp_two_cond_rectEvent_of_subset_Icc hX hA P).integrable_mul
    (memLp_two_cond_rectEvent_right_of_subset_Icc hY hB P)

/-- On any bounded rectangle `A ×ˢ B ⊆ [a, b] ×ˢ [c, d]`, `condRectCov X Y A B P` equals
`E[XY | U] - E[X | U] * E[Y | U]` without global moment assumptions. -/
theorem condRectCov_eq_sub_of_subset_Icc {X Y : Ω → ℝ} {A B : Set ℝ} {a b c d : ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hA : A ⊆ Set.Icc a b) (hB : B ⊆ Set.Icc c d)
    (P : Measure Ω) :
    condRectCov X Y A B P =
      (P[|rectEvent X Y A B])[X * Y] - (P[|rectEvent X Y A B])[X] * (P[|rectEvent X Y A B])[Y] := by
  rw [condRectCov_def]
  rcases eq_zero_or_isProbabilityMeasure (P[|rectEvent X Y A B]) with h0 | hprob
  · simp [h0]
  · exact covariance_eq_sub (memLp_two_cond_rectEvent_of_subset_Icc hX hA P)
      (memLp_two_cond_rectEvent_right_of_subset_Icc hY hB P)

/-- On any bounded rectangle `A ×ˢ B ⊆ [a, b] ×ˢ [c, d]`, `|condRectCorr X Y A B P| ≤ 1`. -/
theorem abs_condRectCorr_le_one_of_subset_Icc {X Y : Ω → ℝ} {A B : Set ℝ} {a b c d : ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hA : A ⊆ Set.Icc a b) (hB : B ⊆ Set.Icc c d)
    (P : Measure Ω) : |condRectCorr X Y A B P| ≤ 1 :=
  abs_pearsonCorr_le_one (memLp_two_cond_rectEvent_of_subset_Icc hX hA P)
    (memLp_two_cond_rectEvent_right_of_subset_Icc hY hB P)

/-- Independence of measurable `X, Y : Ω → ℝ` under finite `P` is preserved on `rectEvent`. -/
theorem cond_rectEvent_of_indepFun {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hXY : X ⟂ᵢ[P] Y) (hX : Measurable X) (hY : Measurable Y) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : X ⟂ᵢ[P[|rectEvent X Y A B]] Y := by
  set U := rectEvent X Y A B
  have hU : MeasurableSet U := measurableSet_rectEvent hX hY hA hB
  rcases eq_or_ne (P U) 0 with hPU0 | hPU0
  · rw [cond_eq_zero_of_meas_eq_zero hPU0, indepFun_iff_measure_inter_preimage_eq_mul]; simp
  · have hPU_eq : P U = P (X ⁻¹' A) * P (Y ⁻¹' B) := hXY.measure_inter_preimage_eq_mul A B hA hB
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro C D hC hD
    rw [cond_apply hU, cond_apply hU, cond_apply hU]
    have h1 : U ∩ (X ⁻¹' C ∩ Y ⁻¹' D) = X ⁻¹' (A ∩ C) ∩ Y ⁻¹' (B ∩ D) := by
      ext ω; simp [U, rectEvent]; tauto
    have h2 : U ∩ X ⁻¹' C = X ⁻¹' (A ∩ C) ∩ Y ⁻¹' B := by ext ω; simp [U, rectEvent]; tauto
    have h3 : U ∩ Y ⁻¹' D = X ⁻¹' A ∩ Y ⁻¹' (B ∩ D) := by ext ω; simp [U, rectEvent]; tauto
    rw [h1, h2, h3, hXY.measure_inter_preimage_eq_mul (A ∩ C) (B ∩ D) (hA.inter hC) (hB.inter hD),
      hXY.measure_inter_preimage_eq_mul (A ∩ C) B (hA.inter hC) hB,
      hXY.measure_inter_preimage_eq_mul A (B ∩ D) hA (hB.inter hD)]
    calc (P U)⁻¹ * (P (X ⁻¹' (A ∩ C)) * P (Y ⁻¹' (B ∩ D)))
      _ = ((P U)⁻¹ * P U) * ((P U)⁻¹ * (P (X ⁻¹' (A ∩ C)) * P (Y ⁻¹' (B ∩ D)))) := by
          rw [ENNReal.inv_mul_cancel hPU0 (measure_ne_top P U), one_mul]
      _ = ((P U)⁻¹ * (P (X ⁻¹' A) * P (Y ⁻¹' B))) *
            ((P U)⁻¹ * (P (X ⁻¹' (A ∩ C)) * P (Y ⁻¹' (B ∩ D)))) := by rw [hPU_eq]
      _ = (P U)⁻¹ * (P (X ⁻¹' (A ∩ C)) * P (Y ⁻¹' B)) *
            ((P U)⁻¹ * (P (X ⁻¹' A) * P (Y ⁻¹' (B ∩ D)))) := by ac_rfl

/-- If measurable `X, Y` are independent under finite `P`, `E[XY | U] = E[X | U] * E[Y | U]`. -/
theorem integral_mul_cond_rectEvent_of_indepFun {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hXY : X ⟂ᵢ[P] Y) (hX : Measurable X) (hY : Measurable Y) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (P[|rectEvent X Y A B])[X * Y] = (P[|rectEvent X Y A B])[X] * (P[|rectEvent X Y A B])[Y] :=
  (cond_rectEvent_of_indepFun hXY hX hY hA hB).integral_mul_eq_mul_integral
    hX.aestronglyMeasurable hY.aestronglyMeasurable

private lemma covariance_eq_zero_of_indepFun_of_measurable {μ : Measure Ω}
    [IsZeroOrProbabilityMeasure μ] {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[μ] Y)
    (hX : Measurable X) (hY : Measurable Y) : cov[X, Y; μ] = 0 := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hprob
  · exact covariance_zero_measure
  · have hsub : (fun ω ↦ X ω - μ[X]) ⟂ᵢ[μ] (fun ω ↦ Y ω - μ[Y]) :=
      hXY.comp (measurable_id.sub_const _) (measurable_id.sub_const _)
    have hmul := hsub.integral_mul_eq_mul_integral (hX.sub_const _).aestronglyMeasurable
      (hY.sub_const _).aestronglyMeasurable
    rw [covariance]; change μ[(fun ω ↦ X ω - μ[X]) * (fun ω ↦ Y ω - μ[Y])] = 0; rw [hmul]
    have hzero : (∫ ω, (X ω - μ[X]) ∂μ) = 0 := by
      by_cases hXi : Integrable X μ
      · rw [integral_sub hXi (integrable_const _), integral_const, probReal_univ, one_smul,
          sub_self]
      · simp [integral_undef hXi]
    rw [hzero, zero_mul]

/-- Independent measurable `X, Y` under finite `P` satisfy `condRectCov X Y A B P = 0`. -/
theorem condRectCov_eq_zero_of_indepFun {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hXY : X ⟂ᵢ[P] Y) (hX : Measurable X) (hY : Measurable Y) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : condRectCov X Y A B P = 0 :=
  covariance_eq_zero_of_indepFun_of_measurable (cond_rectEvent_of_indepFun hXY hX hY hA hB) hX hY

/-- Independent measurable `X, Y` under finite `P` satisfy `condRectCorr X Y A B P = 0`. -/
theorem condRectCorr_eq_zero_of_indepFun {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hXY : X ⟂ᵢ[P] Y) (hX : Measurable X) (hY : Measurable Y) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : condRectCorr X Y A B P = 0 := by
  rw [condRectCorr_eq_div_condRectStdDev, condRectCov_eq_zero_of_indepFun hXY hX hY hA hB, zero_div]

end RectangleConditioning

/-! ### 3. Signed-Measure Radon–Nikodym, Chain Rule, and Besicovitch Differentiation -/

section SignedRadonNikodymAndBesicovitch

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Signed Radon–Nikodym set-integral formula for `Q ≪ᵥ P.toENNRealVectorMeasure`. -/
theorem signedMeasure_apply_eq_setIntegral_rnDeriv {P : Measure Ω} [SigmaFinite P]
    {Q : SignedMeasure Ω} (hQP : Q ≪ᵥ P.toENNRealVectorMeasure) {A : Set Ω}
    (hA : MeasurableSet A) : Q A = ∫ x in A, Q.rnDeriv P x ∂P := by
  conv_lhs => rw [← SignedMeasure.withDensityᵥ_rnDeriv_eq Q P hQP]
  exact withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv Q P) hA

/-- Almost-everywhere uniqueness of Radon–Nikodym densities from matching set integrals. -/
theorem ae_eq_of_forall_setIntegral_eq {P : Measure Ω} {h₁ h₂ : Ω → ℝ}
    (hh₁ : Integrable h₁ P) (hh₂ : Integrable h₂ P)
    (heq : ∀ A, MeasurableSet A → ∫ x in A, h₁ x ∂P = ∫ x in A, h₂ x ∂P) : h₁ =ᵐ[P] h₂ :=
  hh₁.ae_eq_of_forall_setIntegral_eq h₁ h₂ hh₂ fun A hA _ ↦ heq A hA

/-- Characterization of `Q ≪ᵥ P.toENNRealVectorMeasure` and `Q.rnDeriv P =ᵐ[P] h`. -/
theorem signedMeasure_rnDeriv_ae_eq_of_setIntegral_eq {P : Measure Ω} [SigmaFinite P]
    {Q : SignedMeasure Ω} {h : Ω → ℝ} (hh : Integrable h P)
    (hQ : ∀ A, MeasurableSet A → Q A = ∫ x in A, h x ∂P) :
    Q ≪ᵥ P.toENNRealVectorMeasure ∧ Q.rnDeriv P =ᵐ[P] h := by
  have hQ_eq : Q = P.withDensityᵥ h := by ext A hA; rw [hQ A hA, withDensityᵥ_apply hh hA]
  have hQP : Q ≪ᵥ P.toENNRealVectorMeasure := hQ_eq ▸ Measure.withDensityᵥ_absolutelyContinuous P h
  refine ⟨hQP, ae_eq_of_forall_setIntegral_eq (SignedMeasure.integrable_rnDeriv Q P) hh ?_⟩
  intro A hA; rw [← signedMeasure_apply_eq_setIntegral_rnDeriv hQP hA, hQ A hA]

/-- Three-measure Radon–Nikodym chain rule with positivity indicator. -/
theorem signedMeasure_rnDeriv_chain_rule {P Q₁ : Measure Ω} [IsFiniteMeasure Q₁]
    {Q₂ : SignedMeasure Ω} (hQ₁P : Q₁ ≪ P) (hQ₂Q₁ : Q₂ ≪ᵥ Q₁.toENNRealVectorMeasure)
    {h₁ h₂ : Ω → ℝ} (hh₁_nonneg : 0 ≤ᵐ[P] h₁) (hh₁ : Integrable h₁ P)
    (hQ₁ : ∀ A, MeasurableSet A → Q₁.real A = ∫ x in A, h₁ x ∂P)
    (hh₂ : Integrable h₂ P) (hQ₂ : ∀ A, MeasurableSet A → Q₂ A = ∫ x in A, h₂ x ∂P) :
    Q₂.rnDeriv Q₁ =ᵐ[Q₁] fun x ↦ (h₂ x / h₁ x) * {z | 0 < h₁ z}.indicator 1 x := by
  set h₁' : Ω → ℝ := hh₁.1.mk h₁; set h₂' : Ω → ℝ := hh₂.1.mk h₂
  have hh₁'_meas : Measurable h₁' := hh₁.1.measurable_mk
  have hh₁_ae : h₁ =ᵐ[P] h₁' := hh₁.1.ae_eq_mk
  have hh₂_ae : h₂ =ᵐ[P] h₂' := hh₂.1.ae_eq_mk
  have hh₁'_nonneg : 0 ≤ᵐ[P] h₁' := hh₁_nonneg.trans_eq hh₁_ae
  have hh₁'_int : Integrable h₁' P := hh₁.congr hh₁_ae
  have hh₂'_int : Integrable h₂' P := hh₂.congr hh₂_ae
  set w : Ω → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (h₁' x)
  have hw_meas : Measurable w := hh₁'_meas.ennreal_ofReal
  have hQ₁_wd : Q₁ = P.withDensity w := by
    ext A hA; rw [← ENNReal.ofReal_toReal (measure_ne_top Q₁ A), ← measureReal_def, hQ₁ A hA,
      setIntegral_congr_ae hA (hh₁_ae.mono fun _ hx _ ↦ hx),
      ofReal_integral_eq_lintegral_ofReal hh₁'_int.integrableOn (ae_restrict_of_ae hh₁'_nonneg),
      withDensity_apply _ hA]
  set Z₀ : Set Ω := {x | h₁' x ≤ 0}
  have hZ₀_meas : MeasurableSet Z₀ := measurableSet_le hh₁'_meas measurable_const
  have hh₂'_zero_on_Z₀ : h₂' =ᵐ[P.restrict Z₀] 0 := by
    refine hh₂'_int.integrableOn.ae_eq_zero_of_forall_setIntegral_eq_zero fun B hB _ ↦ ?_
    rw [Measure.restrict_restrict hB]
    have hBZ₀_meas : MeasurableSet (B ∩ Z₀) := hB.inter hZ₀_meas
    have hQ₁_BZ₀ : Q₁ (B ∩ Z₀) = 0 := by
      rw [hQ₁_wd, withDensity_apply _ hBZ₀_meas]
      exact (setLIntegral_eq_zero_iff hBZ₀_meas hw_meas).mpr
        (.of_forall fun x hx ↦ ENNReal.ofReal_eq_zero.mpr hx.2)
    have hQ₂_BZ₀ : Q₂ (B ∩ Z₀) = 0 :=
      hQ₂Q₁ (by rw [Measure.toENNRealVectorMeasure_apply_measurable hBZ₀_meas, hQ₁_BZ₀])
    rw [← setIntegral_congr_ae hBZ₀_meas (hh₂_ae.mono fun _ hx _ ↦ hx), ← hQ₂ (B ∩ Z₀) hBZ₀_meas,
      hQ₂_BZ₀]
  set φ : Ω → ℝ := fun x ↦ (h₂' x / h₁' x) * {z | 0 < h₁' z}.indicator 1 x
  have hwφ_ae : (fun x ↦ (w x).toReal • φ x) =ᵐ[P] h₂' := by
    filter_upwards [hh₁'_nonneg, (ae_restrict_iff' hZ₀_meas).mp hh₂'_zero_on_Z₀]
      with x hx_nonneg hx_zero
    simp only [w, φ, smul_eq_mul]
    rcases lt_or_ge 0 (h₁' x) with hx_pos | hx_le
    · rw [ENNReal.toReal_ofReal hx_pos.le, indicator_of_mem hx_pos, Pi.one_apply, mul_one,
        mul_div_cancel₀ _ hx_pos.ne']
    · simp [le_antisymm hx_le hx_nonneg, hx_zero hx_le]
  have hφ_int : Integrable φ Q₁ := by
    rw [hQ₁_wd, integrable_withDensity_iff_integrable_smul' hw_meas
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hh₂'_int.congr hwφ_ae.symm
  have hQ₂_φ : ∀ A, MeasurableSet A → Q₂ A = ∫ x in A, φ x ∂Q₁ := fun A hA ↦ by
    rw [hQ₁_wd, setIntegral_withDensity_eq_setIntegral_toReal_smul hw_meas
      (ae_restrict_of_ae (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)) φ hA,
      setIntegral_congr_ae hA (hwφ_ae.mono fun _ hx _ ↦ hx),
      ← setIntegral_congr_ae hA (hh₂_ae.mono fun _ hx _ ↦ hx), hQ₂ A hA]
  refine (signedMeasure_rnDeriv_ae_eq_of_setIntegral_eq hφ_int hQ₂_φ).2.trans ?_
  filter_upwards [hQ₁P.ae_le hh₁_ae, hQ₁P.ae_le hh₂_ae] with x hx₁ hx₂
  have hind : {z | 0 < h₁' z}.indicator (1 : Ω → ℝ) x = {z | 0 < h₁ z}.indicator (1 : Ω → ℝ) x := by
    by_cases hpos : 0 < h₁ x
    · have hpos' : 0 < h₁' x := hx₁ ▸ hpos; rw [indicator_of_mem hpos', indicator_of_mem hpos]
    · have hpos' : ¬ 0 < h₁' x := hx₁ ▸ hpos
      rw [indicator_of_notMem hpos', indicator_of_notMem hpos]
  simp only [φ, hx₁, hx₂, hind]

/-- Direct Radon–Nikodym form of the three-measure chain rule. -/
theorem signedMeasure_rnDeriv_eq_div_rnDeriv {P Q₁ : Measure Ω} [SigmaFinite P]
    [IsFiniteMeasure Q₁] {Q₂ : SignedMeasure Ω} (hQ₁P : Q₁ ≪ P)
    (hQ₂Q₁ : Q₂ ≪ᵥ Q₁.toENNRealVectorMeasure) :
    Q₂.rnDeriv Q₁ =ᵐ[Q₁] fun x ↦ (Q₂.rnDeriv P x / (Q₁.rnDeriv P x).toReal) *
      {z | 0 < (Q₁.rnDeriv P z).toReal}.indicator 1 x := by
  have hQ₂P : Q₂ ≪ᵥ P.toENNRealVectorMeasure := VectorMeasure.AbsolutelyContinuous.mk fun A hA hPA ↦
    hQ₂Q₁ (by rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at hPA ⊢; exact hQ₁P hPA)
  exact signedMeasure_rnDeriv_chain_rule hQ₁P hQ₂Q₁ (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top Q₁ Set.univ)))
    (fun A _ ↦ (Measure.setIntegral_toReal_rnDeriv hQ₁P A).symm)
    (SignedMeasure.integrable_rnDeriv Q₂ P)
    (fun A hA ↦ signedMeasure_apply_eq_setIntegral_rnDeriv hQ₂P hA)

private lemma ae_tendsto_measureReal_closedBall_div_rnDeriv_of_normedSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (Q P : Measure E) [IsFiniteMeasure Q] [IsFiniteMeasure P] :
    ∀ᵐ x ∂P, Tendsto (fun ε : ℝ ↦ Q.real (Metric.closedBall x ε) / P.real (Metric.closedBall x ε))
      (𝓝[>] 0) (𝓝 ((Q.rnDeriv P x).toReal)) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv Q P, Measure.rnDeriv_lt_top Q P] with x hx htop
  simpa only [Function.comp_def, ENNReal.toReal_div, measureReal_def] using
    (ENNReal.tendsto_toReal htop.ne).comp hx

private lemma ae_tendsto_signedMeasure_closedBall_div_rnDeriv_of_normedSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (Q : SignedMeasure E) (P : Measure E) [IsFiniteMeasure P] :
    ∀ᵐ x ∂P, Tendsto (fun ε : ℝ ↦ Q (Metric.closedBall x ε) / P.real (Metric.closedBall x ε))
      (𝓝[>] 0) (𝓝 (Q.rnDeriv P x)) := by
  set Qpos := Q.toJordanDecomposition.posPart; set Qneg := Q.toJordanDecomposition.negPart
  filter_upwards [ae_tendsto_measureReal_closedBall_div_rnDeriv_of_normedSpace Qpos P,
    ae_tendsto_measureReal_closedBall_div_rnDeriv_of_normedSpace Qneg P] with x hpos hneg
  have hsub : Tendsto (fun ε : ℝ ↦ Qpos.real (Metric.closedBall x ε) /
      P.real (Metric.closedBall x ε) - Qneg.real (Metric.closedBall x ε) /
      P.real (Metric.closedBall x ε)) (𝓝[>] 0) (𝓝 (Q.rnDeriv P x)) := hpos.sub hneg
  refine hsub.congr fun ε ↦ ?_
  have hQ_eq : Q (Metric.closedBall x ε) =
      Qpos.real (Metric.closedBall x ε) - Qneg.real (Metric.closedBall x ε) := by
    conv_lhs => rw [← Q.toSignedMeasure_toJordanDecomposition]
    exact Measure.toSignedMeasure_sub_apply Metric.isClosed_closedBall.measurableSet
  rw [hQ_eq, sub_div]

/-- Besicovitch Euclidean differentiation for finite Borel measures on
`EuclideanSpace ℝ (Fin n)`. -/
theorem ae_tendsto_measureReal_closedBall_div_rnDeriv {n : ℕ}
    (Q P : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure Q] [IsFiniteMeasure P] :
    ∀ᵐ x ∂P, Tendsto (fun ε : ℝ ↦ Q.real (Metric.closedBall x ε) / P.real (Metric.closedBall x ε))
      (𝓝[>] 0) (𝓝 ((Q.rnDeriv P x).toReal)) :=
  ae_tendsto_measureReal_closedBall_div_rnDeriv_of_normedSpace Q P

/-- Besicovitch Euclidean differentiation for signed Borel measures on
`EuclideanSpace ℝ (Fin n)`. -/
theorem ae_tendsto_signedMeasure_closedBall_div_rnDeriv {n : ℕ}
    (Q : SignedMeasure (EuclideanSpace ℝ (Fin n))) (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure P] :
    ∀ᵐ x ∂P, Tendsto (fun ε : ℝ ↦ Q (Metric.closedBall x ε) / P.real (Metric.closedBall x ε))
      (𝓝[>] 0) (𝓝 (Q.rnDeriv P x)) :=
  ae_tendsto_signedMeasure_closedBall_div_rnDeriv_of_normedSpace Q P

/-- One-dimensional Besicovitch differentiation for finite Borel measures on `ℝ`. -/
theorem ae_tendsto_measureReal_Icc_div_rnDeriv (Q P : Measure ℝ) [IsFiniteMeasure Q]
    [IsFiniteMeasure P] :
    ∀ᵐ x ∂P,
      Tendsto (fun ε : ℝ ↦ Q.real (Set.Icc (x - ε) (x + ε)) / P.real (Set.Icc (x - ε) (x + ε)))
        (𝓝[>] 0) (𝓝 ((Q.rnDeriv P x).toReal)) := by
  simpa only [Real.closedBall_eq_Icc] using
    ae_tendsto_measureReal_closedBall_div_rnDeriv_of_normedSpace Q P

/-- One-dimensional Besicovitch differentiation for signed Borel measures on `ℝ`. -/
theorem ae_tendsto_signedMeasure_Icc_div_rnDeriv (Q : SignedMeasure ℝ) (P : Measure ℝ)
    [IsFiniteMeasure P] :
    ∀ᵐ x ∂P,
      Tendsto (fun ε : ℝ ↦ Q (Set.Icc (x - ε) (x + ε)) / P.real (Set.Icc (x - ε) (x + ε)))
        (𝓝[>] 0) (𝓝 (Q.rnDeriv P x)) := by
  simpa only [Real.closedBall_eq_Icc] using
    ae_tendsto_signedMeasure_closedBall_div_rnDeriv_of_normedSpace Q P

end SignedRadonNikodymAndBesicovitch

/-! ### 4. Weighted Pushforward Measures and Joint Lebesgue Density Specialization -/

section WeightedPushforwardAndJointDensity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The nonnegative Borel measure `Q₁(A) = E[1_A(X) Z]` on `ℝ`. -/
def weightedPushforwardMeasure (X Z : Ω → ℝ) (P : Measure Ω) : Measure ℝ :=
  (P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))).map X

/-- Definitional unfolding of `weightedPushforwardMeasure`. -/
theorem weightedPushforwardMeasure_def (X Z : Ω → ℝ) (P : Measure Ω) :
    weightedPushforwardMeasure X Z P = (P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))).map X := by
  rfl

/-- The signed Borel measure `Q₂(A) = E[1_A(X) X Z]` on `ℝ`. -/
def weightedSignedPushforwardMeasure (X Z : Ω → ℝ) (P : Measure Ω) : SignedMeasure ℝ :=
  (P.withDensityᵥ (fun ω ↦ X ω * Z ω)).map X

/-- Definitional unfolding of `weightedSignedPushforwardMeasure`. -/
theorem weightedSignedPushforwardMeasure_def (X Z : Ω → ℝ) (P : Measure Ω) :
    weightedSignedPushforwardMeasure X Z P = (P.withDensityᵥ (fun ω ↦ X ω * Z ω)).map X := by rfl

/-- Whenever `Z` is `P`-integrable, `weightedPushforwardMeasure X Z P` is a finite measure. -/
theorem isFiniteMeasure_weightedPushforwardMeasure {X Z : Ω → ℝ} {P : Measure Ω}
    (hZ_int : Integrable Z P) : IsFiniteMeasure (weightedPushforwardMeasure X Z P) := by
  rw [weightedPushforwardMeasure_def]
  have : IsFiniteMeasure (P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))) :=
    isFiniteMeasure_withDensity_ofReal hZ_int.2
  infer_instance

/-- Evaluation of `(weightedPushforwardMeasure X Z P).real A` as `∫ ω in X ⁻¹' A, Z ω ∂P`. -/
@[simp] theorem weightedPushforwardMeasure_real_apply {X Z : Ω → ℝ} {P : Measure Ω}
    (hX : Measurable X) (hZ_nonneg : ∀ ω, 0 ≤ Z ω) (hZ_int : Integrable Z P) {A : Set ℝ}
    (hA : MeasurableSet A) :
    (weightedPushforwardMeasure X Z P).real A = ∫ ω in X ⁻¹' A, Z ω ∂P := by
  rw [weightedPushforwardMeasure_def, map_measureReal_apply hX hA, measureReal_def,
    withDensity_apply _ (hX hA),
    ← ofReal_integral_eq_lintegral_ofReal hZ_int.integrableOn (.of_forall hZ_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg (hX hA) fun ω _ ↦ hZ_nonneg ω)]

/-- Evaluation of `weightedSignedPushforwardMeasure X Z P A` as `∫ ω in X ⁻¹' A, X ω * Z ω ∂P`. -/
@[simp] theorem weightedSignedPushforwardMeasure_apply {X Z : Ω → ℝ} {P : Measure Ω}
    (hX : Measurable X) (hXZ_int : Integrable (fun ω ↦ X ω * Z ω) P) {A : Set ℝ}
    (hA : MeasurableSet A) :
    weightedSignedPushforwardMeasure X Z P A = ∫ ω in X ⁻¹' A, X ω * Z ω ∂P := by
  rw [weightedSignedPushforwardMeasure_def, VectorMeasure.map_apply _ hX hA,
    withDensityᵥ_apply hXZ_int (hX hA)]

/-- Under `Z ≥ 0` and `Integrable (fun ω ↦ X ω * Z ω) P`, `id` is `Q₁`-integrable. -/
theorem integrable_id_weightedPushforwardMeasure {X Z : Ω → ℝ} {P : Measure Ω} (hX : Measurable X)
    (hZ : Measurable Z) (hZ_nonneg : ∀ ω, 0 ≤ Z ω)
    (hXZ_int : Integrable (fun ω ↦ X ω * Z ω) P) :
    Integrable id (weightedPushforwardMeasure X Z P) := by
  rw [weightedPushforwardMeasure_def,
    integrable_map_measure aestronglyMeasurable_id hX.aemeasurable]
  change Integrable X (P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω)))
  rw [integrable_withDensity_iff_integrable_smul' hZ.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact hXZ_int.congr (.of_forall fun ω ↦ by simp [ENNReal.toReal_ofReal (hZ_nonneg ω), mul_comm])

/-- For every Borel set `A ⊆ ℝ`, `Q₂ A = ∫ x in A, x ∂Q₁`. -/
theorem weightedSignedPushforwardMeasure_eq_setIntegral {X Z : Ω → ℝ} {P : Measure Ω}
    (hX : Measurable X) (hZ : Measurable Z) (hZ_nonneg : ∀ ω, 0 ≤ Z ω)
    (hXZ_int : Integrable (fun ω ↦ X ω * Z ω) P) {A : Set ℝ} (hA : MeasurableSet A) :
    weightedSignedPushforwardMeasure X Z P A =
      ∫ x in A, x ∂(weightedPushforwardMeasure X Z P) := by
  rw [weightedSignedPushforwardMeasure_apply hX hXZ_int hA, weightedPushforwardMeasure_def,
    setIntegral_map hA (f := fun x : ℝ ↦ x) aestronglyMeasurable_id hX.aemeasurable,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hZ.ennreal_ofReal
      (ae_restrict_of_ae (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)) X (hX hA)]
  exact setIntegral_congr_fun (hX hA) fun ω _ ↦ by
    simp [ENNReal.toReal_ofReal (hZ_nonneg ω), mul_comm]

/-- `weightedSignedPushforwardMeasure X Z P ≪ᵥ weightedPushforwardMeasure X Z P`. -/
theorem weightedSignedPushforwardMeasure_absolutelyContinuous {X Z : Ω → ℝ} {P : Measure Ω}
    (hX : Measurable X) (hZ : Measurable Z) (hZ_nonneg : ∀ ω, 0 ≤ Z ω)
    (hXZ_int : Integrable (fun ω ↦ X ω * Z ω) P) :
    weightedSignedPushforwardMeasure X Z P ≪ᵥ
      (weightedPushforwardMeasure X Z P).toENNRealVectorMeasure := by
  have heq : weightedSignedPushforwardMeasure X Z P =
      (weightedPushforwardMeasure X Z P).withDensityᵥ id := by
    ext A hA; rw [weightedSignedPushforwardMeasure_eq_setIntegral hX hZ hZ_nonneg hXZ_int hA,
      withDensityᵥ_apply (integrable_id_weightedPushforwardMeasure hX hZ hZ_nonneg hXZ_int) hA]; rfl
  exact heq ▸ Measure.withDensityᵥ_absolutelyContinuous _ _

/-- Weighted pushforward Radon–Nikodym identity: `dQ₂ / dQ₁ = id` almost everywhere. -/
theorem rnDeriv_weightedSignedPushforwardMeasure {X Z : Ω → ℝ} {P : Measure Ω} (hX : Measurable X)
    (hZ : Measurable Z) (hZ_nonneg : ∀ ω, 0 ≤ Z ω) (hZ_int : Integrable Z P)
    (hXZ_int : Integrable (fun ω ↦ X ω * Z ω) P) :
    (weightedSignedPushforwardMeasure X Z P).rnDeriv (weightedPushforwardMeasure X Z P) =ᵐ[
      weightedPushforwardMeasure X Z P] id := by
  have : IsFiniteMeasure (weightedPushforwardMeasure X Z P) :=
    isFiniteMeasure_weightedPushforwardMeasure hZ_int
  exact (signedMeasure_rnDeriv_ae_eq_of_setIntegral_eq
    (integrable_id_weightedPushforwardMeasure hX hZ hZ_nonneg hXZ_int) fun A hA ↦
      weightedSignedPushforwardMeasure_eq_setIntegral hX hZ hZ_nonneg hXZ_int hA).2

/-- The marginal weighted Lebesgue density `h(x) = ∫ z, z * f (x, z)`. -/
def marginalWeightedDensity (f : ℝ × ℝ → ℝ) (x : ℝ) : ℝ := ∫ z, z * f (x, z)

/-- Definitional unfolding of `marginalWeightedDensity`. -/
theorem marginalWeightedDensity_def (f : ℝ × ℝ → ℝ) (x : ℝ) :
    marginalWeightedDensity f x = ∫ z, z * f (x, z) := by rfl

private lemma map_prodMk_eq_withDensity {X Z : Ω → ℝ} {P : Measure Ω} (hX : Measurable X)
    (hZ : Measurable Z) {f : ℝ × ℝ → ℝ}
    (hf_dens : ∀ D, MeasurableSet D →
      P ((fun ω ↦ (X ω, Z ω)) ⁻¹' D) = ∫⁻ p in D, ENNReal.ofReal (f p)) :
    P.map (fun ω ↦ (X ω, Z ω)) =
      (volume : Measure (ℝ × ℝ)).withDensity (fun p ↦ ENNReal.ofReal (f p)) := by
  ext D hD; rw [Measure.map_apply (hX.prodMk hZ) hD, hf_dens D hD, withDensity_apply _ hD]

private lemma integrable_comp_jointDensity {X Z : Ω → ℝ} {P : Measure Ω} (hX : Measurable X)
    (hZ : Measurable Z) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable (fun ω ↦ g (X ω, Z ω)) P) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ p, 0 ≤ f p)
    (hf_dens : ∀ D, MeasurableSet D →
      P ((fun ω ↦ (X ω, Z ω)) ⁻¹' D) = ∫⁻ p in D, ENNReal.ofReal (f p)) :
    Integrable (fun p : ℝ × ℝ ↦ g p * f p) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hmap : Integrable g (P.map (fun ω ↦ (X ω, Z ω))) :=
    (integrable_map_measure hg_meas.aestronglyMeasurable (hX.prodMk hZ).aemeasurable).mpr hg_int
  rw [map_prodMk_eq_withDensity hX hZ hf_dens,
    integrable_withDensity_iff_integrable_smul' hf_meas.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), Measure.volume_eq_prod] at hmap
  exact hmap.congr (.of_forall fun p ↦ by simp [ENNReal.toReal_ofReal (hf_nonneg p), mul_comm])

private lemma setIntegral_preimage_eq_fubini {X Z : Ω → ℝ} {P : Measure Ω} (hX : Measurable X)
    (hZ : Measurable Z) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable (fun ω ↦ g (X ω, Z ω)) P) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ p, 0 ≤ f p)
    (hf_dens : ∀ D, MeasurableSet D →
      P ((fun ω ↦ (X ω, Z ω)) ⁻¹' D) = ∫⁻ p in D, ENNReal.ofReal (f p))
    {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ ω in X ⁻¹' A, g (X ω, Z ω) ∂P = ∫ x in A, ∫ z, g (x, z) * f (x, z) := by
  have hint := integrable_comp_jointDensity hX hZ hg_meas hg_int hf_meas hf_nonneg hf_dens
  have hpre : X ⁻¹' A = (fun ω ↦ (X ω, Z ω)) ⁻¹' (A ×ˢ Set.univ) := by ext ω; simp
  rw [hpre, ← setIntegral_map (hA.prod .univ) hg_meas.aestronglyMeasurable
    (hX.prodMk hZ).aemeasurable (μ := P), map_prodMk_eq_withDensity hX hZ hf_dens,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hf_meas.ennreal_ofReal
      (ae_restrict_of_ae (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)) g (hA.prod .univ),
    Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hcongr : ∫ p, (ENNReal.ofReal (f p)).toReal • g p
      ∂((volume : Measure ℝ).restrict A).prod volume =
      ∫ p, g p * f p ∂((volume : Measure ℝ).restrict A).prod volume :=
    integral_congr_ae (.of_forall fun p ↦ by simp [ENNReal.toReal_ofReal (hf_nonneg p), mul_comm])
  have hint_restrict : Integrable (fun p : ℝ × ℝ ↦ g p * f p)
      (((volume : Measure ℝ).restrict A).prod volume) := by
    nth_rw 2 [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
    rw [Measure.prod_restrict]
    exact hint.integrableOn
  rw [hcongr, integral_prod _ hint_restrict]

/-- When `(X, Z)` has joint Lebesgue density `f ≥ 0` and `Z` is `P`-integrable,
`marginalWeightedDensity f` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_marginalWeightedDensity {X Z : Ω → ℝ} {P : Measure Ω} (hX : Measurable X)
    (hZ : Measurable Z) (hZ_int : Integrable Z P) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ p, 0 ≤ f p)
    (hf_dens : ∀ D, MeasurableSet D →
      P ((fun ω ↦ (X ω, Z ω)) ⁻¹' D) = ∫⁻ p in D, ENNReal.ofReal (f p)) :
    Integrable (marginalWeightedDensity f) (volume : Measure ℝ) :=
  (integrable_comp_jointDensity hX hZ measurable_snd hZ_int hf_meas hf_nonneg
    hf_dens).integral_prod_left

/-- Fubini representation of `weightedPushforwardMeasure` under a joint Lebesgue density:
`(weightedPushforwardMeasure X Z P).real A = ∫ x in A, marginalWeightedDensity f x` for every Borel
set `A ⊆ ℝ`. -/
theorem weightedPushforwardMeasure_real_eq_setIntegral_marginalWeightedDensity {X Z : Ω → ℝ}
    {P : Measure Ω} (hX : Measurable X) (hZ : Measurable Z) (hZ_nonneg : ∀ ω, 0 ≤ Z ω)
    (hZ_int : Integrable Z P) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ p, 0 ≤ f p)
    (hf_dens : ∀ D, MeasurableSet D →
      P ((fun ω ↦ (X ω, Z ω)) ⁻¹' D) = ∫⁻ p in D, ENNReal.ofReal (f p))
    {A : Set ℝ} (hA : MeasurableSet A) :
    (weightedPushforwardMeasure X Z P).real A = ∫ x in A, marginalWeightedDensity f x := by
  rw [weightedPushforwardMeasure_real_apply hX hZ_nonneg hZ_int hA]
  exact setIntegral_preimage_eq_fubini hX hZ measurable_snd hZ_int hf_meas hf_nonneg hf_dens hA

/-- When `(X, Z)` has joint Lebesgue density `f ≥ 0` and `X * Z` is `P`-integrable,
`x ↦ x * marginalWeightedDensity f x` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_mul_marginalWeightedDensity {X Z : Ω → ℝ} {P : Measure Ω} (hX : Measurable X)
    (hZ : Measurable Z) (hXZ_int : Integrable (fun ω ↦ X ω * Z ω) P) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ p, 0 ≤ f p)
    (hf_dens : ∀ D, MeasurableSet D →
      P ((fun ω ↦ (X ω, Z ω)) ⁻¹' D) = ∫⁻ p in D, ENNReal.ofReal (f p)) :
    Integrable (fun x ↦ x * marginalWeightedDensity f x) (volume : Measure ℝ) := by
  have hint := (integrable_comp_jointDensity (g := fun p : ℝ × ℝ ↦ p.1 * p.2) hX hZ
    (measurable_fst.mul measurable_snd) hXZ_int hf_meas hf_nonneg hf_dens).integral_prod_left
  refine hint.congr (.of_forall fun x ↦ ?_)
  dsimp only; simp_rw [mul_assoc]; rw [integral_const_mul, marginalWeightedDensity_def]

/-- Fubini representation of `weightedSignedPushforwardMeasure` under a joint Lebesgue density:
`weightedSignedPushforwardMeasure X Z P A = ∫ x in A, x * marginalWeightedDensity f x` for every
Borel set `A ⊆ ℝ`. -/
theorem weightedSignedPushforwardMeasure_eq_setIntegral_mul_marginalWeightedDensity {X Z : Ω → ℝ}
    {P : Measure Ω} (hX : Measurable X) (hZ : Measurable Z)
    (hXZ_int : Integrable (fun ω ↦ X ω * Z ω) P) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ p, 0 ≤ f p)
    (hf_dens : ∀ D, MeasurableSet D →
      P ((fun ω ↦ (X ω, Z ω)) ⁻¹' D) = ∫⁻ p in D, ENNReal.ofReal (f p))
    {A : Set ℝ} (hA : MeasurableSet A) :
    weightedSignedPushforwardMeasure X Z P A = ∫ x in A, x * marginalWeightedDensity f x := by
  rw [weightedSignedPushforwardMeasure_apply hX hXZ_int hA,
    setIntegral_preimage_eq_fubini (g := fun p : ℝ × ℝ ↦ p.1 * p.2) hX hZ
      (measurable_fst.mul measurable_snd) hXZ_int hf_meas hf_nonneg hf_dens hA]
  refine setIntegral_congr_fun hA fun x _ ↦ ?_
  dsimp only; simp_rw [mul_assoc]; rw [integral_const_mul, marginalWeightedDensity_def]

/-- Concrete 2D Lebesgue non-vacuity witness: on `ℝ × ℝ` equipped with Lebesgue measure restricted
to `[0, 1] × [1, 2]`, `X(x, z) = x`, `Z(x, z) = max 0 z`, and `f = ([0, 1] ×ˢ [1, 2]).indicator 1`
jointly satisfy all hypotheses of the weighted pushforward and Fubini theorems with strictly
positive weighted mass. -/
theorem exists_jointDensity_weightedPushforward_witness :
    ∃ (P : Measure (ℝ × ℝ)) (X Z f : ℝ × ℝ → ℝ),
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Z ∧ (∀ p, 0 ≤ Z p) ∧
      Integrable Z P ∧ Integrable (fun p ↦ X p * Z p) P ∧ Measurable f ∧ (∀ p, 0 ≤ f p) ∧
      (∀ D, MeasurableSet D →
        P ((fun p ↦ (X p, Z p)) ⁻¹' D) = ∫⁻ p in D, ENNReal.ofReal (f p)) ∧
      0 < (weightedPushforwardMeasure X Z P).real Set.univ := by
  let S : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 1 2
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  let P : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).restrict S
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      Real.volume_Icc]
    norm_num⟩
  let X : ℝ × ℝ → ℝ := Prod.fst
  let Z : ℝ × ℝ → ℝ := fun p ↦ max 0 p.2
  let f : ℝ × ℝ → ℝ := S.indicator 1
  have hX : Measurable X := measurable_fst
  have hZ : Measurable Z := measurable_const.max measurable_snd
  have hZ_nonneg : ∀ p, 0 ≤ Z p := fun _ ↦ le_max_left 0 _
  have hZ_int : Integrable Z P := Integrable.of_bound hZ.aestronglyMeasurable 2 <| by
    filter_upwards [ae_restrict_mem hS_meas] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nonneg p)]; exact max_le (by norm_num) hp.2.2
  have hXZ_int : Integrable (fun p ↦ X p * Z p) P :=
    Integrable.of_bound (hX.mul hZ).aestronglyMeasurable 2 <| by
      filter_upwards [ae_restrict_mem hS_meas] with p hp
      have hZp : Z p ≤ 2 := max_le (by norm_num) hp.2.2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.1.1 (hZ_nonneg p))]
      nlinarith [hp.1.1, hp.1.2, hZ_nonneg p]
  have hf_dens : ∀ D, MeasurableSet D →
      P ((fun p ↦ (X p, Z p)) ⁻¹' D) = ∫⁻ p in D, ENNReal.ofReal (f p) := fun D hD ↦ by
    have hinter : (fun p ↦ (X p, Z p)) ⁻¹' D ∩ S = D ∩ S := by
      ext ⟨x, z⟩; simp only [S, X, Z, mem_inter_iff, mem_preimage, mem_prod, mem_Icc]
      exact ⟨fun ⟨hD', hx, hz⟩ ↦ ⟨by rwa [max_eq_right (by linarith [hz.1])] at hD', hx, hz⟩,
        fun ⟨hD', hx, hz⟩ ↦ ⟨by rwa [max_eq_right (by linarith [hz.1])], hx, hz⟩⟩
    have hfn : (fun p ↦ ENNReal.ofReal (f p)) = S.indicator (fun _ ↦ 1) := by
      ext p; by_cases hp : p ∈ S <;> simp [f, hp]
    rw [Measure.restrict_apply ((hX.prodMk hZ) hD), hinter, hfn, setLIntegral_indicator hS_meas,
      setLIntegral_one, Set.inter_comm]
  have hpos : 0 < (weightedPushforwardMeasure X Z P).real Set.univ := by
    rw [weightedPushforwardMeasure_real_apply hX hZ_nonneg hZ_int .univ, preimage_univ,
      setIntegral_univ]
    have hle : ∫ _ : ℝ × ℝ, (1 : ℝ) ∂P ≤ ∫ p, Z p ∂P := by
      refine integral_mono_ae (integrable_const _) hZ_int ?_
      filter_upwards [ae_restrict_mem hS_meas] with p hp using le_trans hp.2.1 (le_max_right 0 p.2)
    rw [integral_const, probReal_univ, one_smul] at hle
    linarith
  exact ⟨P, X, Z, f, hP_prob, hX, hZ, hZ_nonneg, hZ_int, hXZ_int, measurable_one.indicator hS_meas,
    fun p ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) p, hf_dens, hpos⟩

end WeightedPushforwardAndJointDensity

/-! ### 5. Non-Determination of Radon–Nikodym Derivatives by Left Half-Interval Ratios -/

section TwoAtomCumulativeQuotient

/-- The two-point Borel measure `a δ_0 + (1 - a) δ_1` on `ℝ` parameterized by `a : ℝ`. -/
def twoPointMeasureOne (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal (1 - a) • Measure.dirac 1

/-- Definitional unfolding of `twoPointMeasureOne`. -/
theorem twoPointMeasureOne_def (a : ℝ) :
    twoPointMeasureOne a =
      ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal (1 - a) • Measure.dirac 1 := by rfl

/-- The two-point Borel measure `(a / 2) δ_0 + (1 - a / 2) δ_1` on `ℝ` parameterized by `a : ℝ`. -/
def twoPointMeasureTwo (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (a / 2) • Measure.dirac 0 + ENNReal.ofReal (1 - a / 2) • Measure.dirac 1

/-- Definitional unfolding of `twoPointMeasureTwo`. -/
theorem twoPointMeasureTwo_def (a : ℝ) :
    twoPointMeasureTwo a =
      ENNReal.ofReal (a / 2) • Measure.dirac 0 + ENNReal.ofReal (1 - a / 2) • Measure.dirac 1 := by
  rfl

private lemma twoPointMeasureOne_apply_measurable (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    twoPointMeasureOne a S =
      ENNReal.ofReal a * S.indicator 1 0 + ENNReal.ofReal (1 - a) * S.indicator 1 1 := by
  rw [twoPointMeasureOne_def, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hS,
    Measure.dirac_apply' _ hS, smul_eq_mul, smul_eq_mul]

/-- For `a ∈ (0, 1)`, `twoPointMeasureOne a` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_twoPointMeasureOne {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (twoPointMeasureOne a) := ⟨by
  rw [twoPointMeasureOne_apply_measurable a .univ]
  simp [← ENNReal.ofReal_add ha.1.le (sub_nonneg.mpr ha.2.le)]⟩

/-- For `a ∈ (0, 1)`, `twoPointMeasureTwo a` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_twoPointMeasureTwo {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (twoPointMeasureTwo a) :=
  isProbabilityMeasure_twoPointMeasureOne (a := a / 2) ⟨by linarith [ha.1], by linarith [ha.2]⟩

private def twoPointDensity (a : ℝ) (x : ℝ) : ℝ≥0∞ :=
  if x = 0 then ENNReal.ofReal (1 / 2) else ENNReal.ofReal ((1 - a / 2) / (1 - a))

private lemma measurable_twoPointDensity (a : ℝ) : Measurable (twoPointDensity a) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const

private lemma twoPointMeasureTwo_eq_withDensity {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    twoPointMeasureTwo a = (twoPointMeasureOne a).withDensity (twoPointDensity a) := by
  classical
  have h1a : 0 < 1 - a := sub_pos.mpr ha.2
  ext S hS
  rw [withDensity_apply _ hS, twoPointMeasureOne_def, Measure.restrict_add,
    Measure.restrict_smul, Measure.restrict_smul, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, twoPointMeasureTwo_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS]
  congr 1
  · rw [setLIntegral_dirac]
    by_cases h0 : (0 : ℝ) ∈ S
    · simp only [twoPointDensity, h0, ↓reduceIte, smul_eq_mul, indicator_of_mem h0, Pi.one_apply,
        mul_one, ← ENNReal.ofReal_mul ha.1.le]
      ring_nf
    · simp [h0]
  · rw [setLIntegral_dirac]
    by_cases h1 : (1 : ℝ) ∈ S
    · have h10 : (1 : ℝ) ≠ 0 := one_ne_zero
      simp only [twoPointDensity, h1, h10, ↓reduceIte, smul_eq_mul, indicator_of_mem h1,
        Pi.one_apply, mul_one, ← ENNReal.ofReal_mul h1a.le, mul_div_cancel₀ _ h1a.ne']
    · simp [h1]

/-- For `a ∈ (0, 1)`, `twoPointMeasureTwo a ≪ twoPointMeasureOne a`. -/
theorem twoPointMeasureTwo_absolutelyContinuous {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    twoPointMeasureTwo a ≪ twoPointMeasureOne a := by
  rw [twoPointMeasureTwo_eq_withDensity ha]; exact withDensity_absolutelyContinuous _ _

/-- For `a ∈ (0, 1)`, `twoPointMeasureOne a (Iic t) ≠ 0 ↔ 0 ≤ t`. -/
@[simp] theorem twoPointMeasureOne_Iic_ne_zero_iff {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    twoPointMeasureOne a (Set.Iic t) ≠ 0 ↔ 0 ≤ t := by
  rw [twoPointMeasureOne_apply_measurable a measurableSet_Iic]
  refine ⟨fun hne ↦ ?_, fun ht ↦ ?_⟩
  · by_contra! ht
    simp [show (0 : ℝ) ∉ Set.Iic t from not_le.mpr ht,
      show (1 : ℝ) ∉ Set.Iic t from not_le.mpr (ht.trans zero_lt_one)] at hne
  · simp [show (0 : ℝ) ∈ Set.Iic t from ht, (ENNReal.ofReal_pos.mpr ha.1).ne']

/-- Cumulative ratio on `Iic t` for `a ∈ (0, 1)` and `0 ≤ t`, independent of `a`. -/
theorem twoPointMeasureTwo_div_twoPointMeasureOne_Iic {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (twoPointMeasureTwo a).real (Set.Iic t) / (twoPointMeasureOne a).real (Set.Iic t) =
      if t < 1 then 1 / 2 else 1 := by
  have eval_Iic (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
      (twoPointMeasureOne b).real (Set.Iic t) = if t < 1 then b else 1 := by
    rw [measureReal_def, twoPointMeasureOne_apply_measurable b measurableSet_Iic]
    have h0 : (0 : ℝ) ∈ Set.Iic t := ht
    split_ifs with ht1
    · simp [h0, show (1 : ℝ) ∉ Set.Iic t from not_le.mpr ht1, ENNReal.toReal_ofReal hb.1.le]
    · simp [h0, show (1 : ℝ) ∈ Set.Iic t from not_lt.mp ht1,
        ← ENNReal.ofReal_add hb.1.le (sub_nonneg.mpr hb.2.le)]
  change (twoPointMeasureOne (a / 2)).real (Set.Iic t) /
      (twoPointMeasureOne a).real (Set.Iic t) = if t < 1 then 1 / 2 else 1
  rw [eval_Iic (a / 2) ⟨by linarith [ha.1], by linarith [ha.2]⟩, eval_Iic a ha]
  split_ifs with ht1
  · field_simp [ha.1.ne']
  · norm_num

private lemma rnDeriv_twoPointMeasureTwo_eval {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ}
    (hx : twoPointMeasureOne a {x} ≠ 0) :
    (twoPointMeasureTwo a).rnDeriv (twoPointMeasureOne a) x = twoPointDensity a x := by
  have : IsProbabilityMeasure (twoPointMeasureOne a) := isProbabilityMeasure_twoPointMeasureOne ha
  have hrn : (twoPointMeasureTwo a).rnDeriv (twoPointMeasureOne a) =ᵐ[twoPointMeasureOne a]
      twoPointDensity a := by
    rw [twoPointMeasureTwo_eq_withDensity ha]
    exact Measure.rnDeriv_withDensity _ (measurable_twoPointDensity a)
  by_contra hne; exact hx (measure_mono_null (singleton_subset_iff.mpr hne) hrn)

/-- Radon–Nikodym derivative of `twoPointMeasureTwo a` wrt `twoPointMeasureOne a` at `0`. -/
theorem rnDeriv_twoPointMeasureTwo_zero {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ((twoPointMeasureTwo a).rnDeriv (twoPointMeasureOne a) 0).toReal = 1 / 2 := by
  have h0_ne : twoPointMeasureOne a {0} ≠ 0 := by
    rw [twoPointMeasureOne_apply_measurable a (measurableSet_singleton 0)]
    simp [(ENNReal.ofReal_pos.mpr ha.1).ne']
  rw [rnDeriv_twoPointMeasureTwo_eval ha h0_ne, twoPointDensity, ite_eq_left rfl,
    ENNReal.toReal_ofReal (by norm_num)]

/-- Radon–Nikodym derivative of `twoPointMeasureTwo a` wrt `twoPointMeasureOne a` at `1`. -/
theorem rnDeriv_twoPointMeasureTwo_one {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ((twoPointMeasureTwo a).rnDeriv (twoPointMeasureOne a) 1).toReal =
      (1 - a / 2) / (1 - a) := by
  have h1_ne : twoPointMeasureOne a {1} ≠ 0 := by
    rw [twoPointMeasureOne_apply_measurable a (measurableSet_singleton 1)]
    simp [(ENNReal.ofReal_pos.mpr (sub_pos.mpr ha.2)).ne']
  rw [rnDeriv_twoPointMeasureTwo_eval ha h1_ne, twoPointDensity, ite_eq_right one_ne_zero,
    ENNReal.toReal_ofReal (div_nonneg (by linarith [ha.2]) (sub_nonneg.mpr ha.2.le))]

/-- Injectivity of `((twoPointMeasureTwo a).rnDeriv (twoPointMeasureOne a) 1).toReal` on
`(0, 1)`. -/
theorem rnDeriv_twoPointMeasureTwo_one_ne_of_ne {a₁ a₂ : ℝ} (ha₁ : a₁ ∈ Set.Ioo (0 : ℝ) 1)
    (ha₂ : a₂ ∈ Set.Ioo (0 : ℝ) 1) (hne : a₁ ≠ a₂) :
    ((twoPointMeasureTwo a₁).rnDeriv (twoPointMeasureOne a₁) 1).toReal ≠
      ((twoPointMeasureTwo a₂).rnDeriv (twoPointMeasureOne a₂) 1).toReal := by
  rw [rnDeriv_twoPointMeasureTwo_one ha₁, rnDeriv_twoPointMeasureTwo_one ha₂]; intro heq
  rw [div_eq_div_iff (sub_pos.mpr ha₁.2).ne' (sub_pos.mpr ha₂.2).ne'] at heq
  exact hne (by linarith)

end TwoAtomCumulativeQuotient

end Papers.arxiv_2406_01849
