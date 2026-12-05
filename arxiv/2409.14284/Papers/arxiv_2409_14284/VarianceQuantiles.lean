module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Flood, Sayed Mostafa, "Survey Data
   Integration for Distribution Function Estimation", arXiv:2409.14284,
   https://arxiv.org/abs/2409.14284. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14284.FiniteSampleMoments

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Uniform
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Variance Estimation, Alternative Estimators, and Quantiles

This module formalizes the finite-sample unbiasedness of the two-component benchmark variance
estimator (Theorem 3), the bias analysis of the naive and plug-in CDF estimators (Section 3.3),
and the CDF, quantile, Woodruff interval, RMSER, and bootstrap properties (Section 3.4) from Flood
and Mostafa, *Survey Data Integration for Distribution Function Estimation* (`arXiv:2409.14284`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_14284.integrable_varEstComp1At`,
  `Papers.arxiv_2409_14284.integrable_varEstComp2At`,
  `Papers.arxiv_2409_14284.integrable_varEstAt`,
  `Papers.arxiv_2409_14284.integral_varEstComp1At_eq`,
  `Papers.arxiv_2409_14284.integral_varEstComp2At_eq`,
  `Papers.arxiv_2409_14284.integral_varEstAt_eq_variance_residualCdfEstAt`: exact finite-sample
  unbiasedness of the two-component variance estimator.
* `Papers.arxiv_2409_14284.bias_naiveCdfEst_eq`,
  `Papers.arxiv_2409_14284.bias_naiveCdfEst_eq_zero_of_const_cdf`,
  `Papers.arxiv_2409_14284.bias_naiveCdfEst_eq_zero_of_epps`,
  `Papers.arxiv_2409_14284.integral_pluginCdfEstAt_eq`,
  `Papers.arxiv_2409_14284.bias_pluginCdfEstAt_eq`,
  `Papers.arxiv_2409_14284.bias_pluginCdfEstAt_eq_zero_of_zero_error`,
  `Papers.arxiv_2409_14284.exists_pluginCdfEstAt_biased`: exact bias characterizations for the
  naive and plug-in CDF estimators.
* `Papers.arxiv_2409_14284.isCdf_naiveCdfEst`,
  `Papers.arxiv_2409_14284.isCdf_empResidualCdf`,
  `Papers.arxiv_2409_14284.isCdf_residualCdfEstAt`,
  `Papers.arxiv_2409_14284.isCdf_pluginCdfEstAt`,
  `Papers.arxiv_2409_14284.residualCdfEstAt_lt_of_sum_inv_lt`,
  `Papers.arxiv_2409_14284.residualQuantileEstAt_le_iff`,
  `Papers.arxiv_2409_14284.pluginQuantileEstAt_le_iff`,
  `Papers.arxiv_2409_14284.woodruffLower_le_quantile`,
  `Papers.arxiv_2409_14284.quantile_le_woodruffUpper`,
  `Papers.arxiv_2409_14284.woodruffLower_le_woodruffUpper`,
  `Papers.arxiv_2409_14284.woodruffVarEst_eq_of_isCdf_linear`,
  `Papers.arxiv_2409_14284.rmser_eq_one_self`,
  `Papers.arxiv_2409_14284.rmser_lt_one_iff`: CDF/quantile Galois properties, sub-unit
  weight collapse bound, Woodruff interval and delta-method identities, and RMSER/bootstrap
  properties.

## Source correspondence

Source file: `manuscript.tex`.

* `\label{theorem_3}`: `integral_varEstComp1At_eq`, `integral_varEstComp2At_eq`,
  `integral_varEstAt_eq_variance_residualCdfEstAt`.
* `\label{asymp_bias_naive}`, `\label{sec:plugcdf}`: `bias_naiveCdfEst_eq`,
  `bias_naiveCdfEst_eq_zero_of_const_cdf`, `bias_naiveCdfEst_eq_zero_of_epps`,
  `integral_pluginCdfEstAt_eq`, `bias_pluginCdfEstAt_eq`,
  `bias_pluginCdfEstAt_eq_zero_of_zero_error`, `exists_pluginCdfEstAt_biased`.
* `\label{sec:quante}`, `\label{var_q}`, `\label{rrmse_def}`: `isCdf_naiveCdfEst`,
  `isCdf_empResidualCdf`, `isCdf_residualCdfEstAt`, `isCdf_pluginCdfEstAt`,
  `residualCdfEstAt_lt_of_sum_inv_lt`, `residualQuantileEstAt_le_iff`,
  `pluginQuantileEstAt_le_iff`, `woodruffLower_le_quantile`, `quantile_le_woodruffUpper`,
  `woodruffVarEst_eq_of_isCdf_linear`, `rmser_lt_one_iff`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_14284

/-! ### 1. Exact Unbiasedness of the Two-Component Variance Estimator (Theorem 3) -/

section Theorem3

private lemma abs_nat_sub_one_inv_le_one (k : ℕ) : |((k : ℝ) - 1)⁻¹| ≤ 1 := by
  rcases k with _ | _ | k
  · norm_num
  · norm_num
  · have hk : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
    rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]; exact inv_le_one_of_one_le₀ hk

private lemma integrable_double_sum_varEst_of_bound {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} [IsFiniteMeasure μ] (A B : Ω → Finset U)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (F : Ω → U → U → ℝ) (M : U → U → ℝ)
    (hF_meas : ∀ u v : U, Measurable fun ω ↦ F ω u v) (hF_bd : ∀ ω u v, |F ω u v| ≤ M u v) :
    Integrable (fun ω ↦ (((#(B ω) : ℝ) - 1) * (Fintype.card U : ℝ) ^ 2)⁻¹ *
      ∑ h ∈ A ω, ∑ i ∈ A ω, F ω h i) μ := by
  have hmeas : Measurable fun ω ↦ (((#(B ω) : ℝ) - 1) * (Fintype.card U : ℝ) ^ 2)⁻¹ *
      ∑ h ∈ A ω, ∑ i ∈ A ω, F ω h i := by
    refine (((measurable_finset_card_real hB_meas).sub measurable_const).mul
      measurable_const).inv.mul ?_
    have hsum : ∀ ω, (∑ h ∈ A ω, ∑ i ∈ A ω, F ω h i) =
        ∑ u : U, ∑ v : U, {ω' | u ∈ A ω' ∧ v ∈ A ω'}.indicator (fun ω' ↦ F ω' u v) ω :=
      fun ω ↦ double_sum_sample_eq_sum_indicator_dep A F ω
    simp_rw [hsum]
    exact Finset.measurable_sum Finset.univ fun u _ ↦ Finset.measurable_sum Finset.univ fun v _ ↦
      (hF_meas u v).indicator ((hA_meas u).inter (hA_meas v))
  refine (integrable_const (((Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ u : U, ∑ v : U, M u v)).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, mul_inv, abs_mul, abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
  · calc |((#(B ω) : ℝ) - 1)⁻¹| * |((Fintype.card U : ℝ) ^ 2)⁻¹|
        ≤ 1 * |((Fintype.card U : ℝ) ^ 2)⁻¹| :=
          mul_le_mul_of_nonneg_right (abs_nat_sub_one_inv_le_one #(B ω)) (abs_nonneg _)
      _ = ((Fintype.card U : ℝ) ^ 2)⁻¹ := by rw [one_mul, abs_of_nonneg (by positivity)]
  · calc |∑ h ∈ A ω, ∑ i ∈ A ω, F ω h i| ≤ ∑ h ∈ A ω, |∑ i ∈ A ω, F ω h i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ A ω, ∑ i ∈ A ω, |F ω h i| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ A ω, ∑ i ∈ A ω, M h i :=
          Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun i _ ↦ hF_bd ω h i
      _ ≤ ∑ h ∈ A ω, ∑ v : U, M h v := Finset.sum_le_sum fun h _ ↦
          Finset.sum_le_univ_sum_of_nonneg fun v ↦ (abs_nonneg (F ω h v)).trans (hF_bd ω h v)
      _ ≤ ∑ u : U, ∑ v : U, M u v := Finset.sum_le_univ_sum_of_nonneg fun u ↦
          Finset.sum_nonneg fun v _ ↦ (abs_nonneg (F ω u v)).trans (hF_bd ω u v)

private lemma empResidualCdf_mem_Icc {U : Type*} {p q : ℕ} (B : Finset U) (y : U → ℝ)
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (r : ℝ) :
    0 ≤ empResidualCdf B y X m ν β r ∧ empResidualCdf B y X m ν β r ≤ 1 :=
  ⟨empResidualCdf_nonneg B y X m ν β r, empResidualCdf_le_one B y X m ν β r⟩

/-- On any finite measure space, `ω ↦ varEstComp1At μ A B Y X m ν β t ω` is integrable. -/
theorem integrable_varEstComp1At {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (A B : Ω → Finset U) (Y : Ω → U → ℝ)
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u) :
    Integrable (fun ω ↦ varEstComp1At μ A B Y X m ν β t ω) μ := by
  let R : U → ℝ := fun u ↦ stdThreshold X m ν u t β
  let w : U → U → ℝ := fun u v ↦ (jointInclusionProb μ A u v)⁻¹ * (jointInclusionProb μ A u v /
    (ProbabilityTheory.inclusionProb μ A u * ProbabilityTheory.inclusionProb μ A v) - 1)
  let F : Ω → U → U → ℝ := fun ω u v ↦ w u v * ((#(B ω) : ℝ) *
    empResidualCdf (B ω) (Y ω) X m ν β (R u) * empResidualCdf (B ω) (Y ω) X m ν β (R v) -
    empResidualCdf (B ω) (Y ω) X m ν β (min (R u) (R v)))
  simp_rw [varEstComp1At_apply]
  refine integrable_double_sum_varEst_of_bound A B hA_meas hB_meas F
    (fun u v ↦ |w u v| * ((Fintype.card U : ℝ) + 1)) (fun u v ↦ measurable_const.mul
      ((((measurable_finset_card_real hB_meas).mul
        (measurable_empResidualCdf_comp X m ν β (R u) hB_meas hY_meas)).mul
        (measurable_empResidualCdf_comp X m ν β (R v) hB_meas hY_meas)).sub
        (measurable_empResidualCdf_comp X m ν β (min (R u) (R v)) hB_meas hY_meas)))
    fun ω u v ↦ ?_
  dsimp only [F]; rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 := empResidualCdf_mem_Icc (B ω) (Y ω) X m ν β (R u)
  have h2 := empResidualCdf_mem_Icc (B ω) (Y ω) X m ν β (R v)
  have h3 := empResidualCdf_mem_Icc (B ω) (Y ω) X m ν β (min (R u) (R v))
  have hcard : (#(B ω) : ℝ) ≤ Fintype.card U := mod_cast (B ω).card_le_univ
  have hprod : 0 ≤ (#(B ω) : ℝ) * empResidualCdf (B ω) (Y ω) X m ν β (R u) *
      empResidualCdf (B ω) (Y ω) X m ν β (R v) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h1.1) h2.1
  have hprod_le : (#(B ω) : ℝ) * empResidualCdf (B ω) (Y ω) X m ν β (R u) *
      empResidualCdf (B ω) (Y ω) X m ν β (R v) ≤ Fintype.card U := by
    have hA := mul_le_mul_of_nonneg_left h1.2 (Nat.cast_nonneg #(B ω))
    have hB := mul_le_mul hA h2.2 h2.1 (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
    linarith
  rw [abs_le]; constructor <;> linarith

/-- On any finite measure space, `ω ↦ varEstComp2At μ A B Y X m ν β t ω` is integrable. -/
theorem integrable_varEstComp2At {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (A B : Ω → Finset U) (Y : Ω → U → ℝ)
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u) :
    Integrable (fun ω ↦ varEstComp2At μ A B Y X m ν β t ω) μ := by
  let R : U → ℝ := fun u ↦ stdThreshold X m ν u t β
  let w : U → U → ℝ := fun u v ↦ (jointInclusionProb μ A u v)⁻¹ * (jointInclusionProb μ A u v /
    (ProbabilityTheory.inclusionProb μ A u * ProbabilityTheory.inclusionProb μ A v))
  let F : Ω → U → U → ℝ := fun ω u v ↦ w u v * (empResidualCdf (B ω) (Y ω) X m ν β
    (min (R u) (R v)) - empResidualCdf (B ω) (Y ω) X m ν β (R u) *
      empResidualCdf (B ω) (Y ω) X m ν β (R v))
  simp_rw [varEstComp2At_apply]
  refine integrable_double_sum_varEst_of_bound A B hA_meas hB_meas F (fun u v ↦ |w u v|)
    (fun u v ↦ measurable_const.mul ((measurable_empResidualCdf_comp X m ν β (min (R u) (R v))
      hB_meas hY_meas).sub ((measurable_empResidualCdf_comp X m ν β (R u) hB_meas hY_meas).mul
      (measurable_empResidualCdf_comp X m ν β (R v) hB_meas hY_meas)))) fun ω u v ↦ ?_
  dsimp only [F]; rw [abs_mul]; refine mul_le_of_le_one_right (abs_nonneg _) ?_
  have h1 := empResidualCdf_mem_Icc (B ω) (Y ω) X m ν β (R u)
  have h2 := empResidualCdf_mem_Icc (B ω) (Y ω) X m ν β (R v)
  have h3 := empResidualCdf_mem_Icc (B ω) (Y ω) X m ν β (min (R u) (R v))
  have hprod : 0 ≤ empResidualCdf (B ω) (Y ω) X m ν β (R u) *
      empResidualCdf (B ω) (Y ω) X m ν β (R v) ∧ empResidualCdf (B ω) (Y ω) X m ν β (R u) *
      empResidualCdf (B ω) (Y ω) X m ν β (R v) ≤ 1 :=
    ⟨mul_nonneg h1.1 h2.1, (mul_le_of_le_one_right h1.1 h2.2).trans h1.2⟩
  rw [abs_le]; constructor <;> linarith

/-- On any finite measure space, `ω ↦ varEstAt μ A B Y X m ν β t ω` is integrable. -/
theorem integrable_varEstAt {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (A B : Ω → Finset U) (Y : Ω → U → ℝ)
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u) :
    Integrable (fun ω ↦ varEstAt μ A B Y X m ν β t ω) μ := by
  simp_rw [varEstAt_apply]
  exact (integrable_varEstComp1At A B Y X m ν β t hA_meas hB_meas hY_meas).add
    (integrable_varEstComp2At A B Y X m ν β t hA_meas hB_meas hY_meas)

private lemma integral_empResidualCdf_mul_cond {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {p q : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ] {μ_ε_star : Measure ℝ}
    [IsProbabilityMeasure μ_ε_star] {A B : Ω → Finset U} {Y : Ω → U → ℝ}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q))
    {nB : ℕ} (hnB : 1 ≤ nB) (hcardB : ∀ ω, #(B ω) = nB)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u)
    (hPseudo : HasCondIIDPseudoResiduals μ A B Y X m ν β_star μ_ε_star)
    {sA sB : Finset U} (hS0 : μ {ω | A ω = sA ∧ B ω = sB} ≠ 0) (r₁ r₂ : ℝ) :
    ∫ ω, empResidualCdf (B ω) (Y ω) X m ν β_star r₁ *
        empResidualCdf (B ω) (Y ω) X m ν β_star r₂ ∂(μ[| {ω | A ω = sA ∧ B ω = sB}]) =
      (ProbabilityTheory.cdf μ_ε_star (min r₁ r₂) -
        ProbabilityTheory.cdf μ_ε_star r₁ * ProbabilityTheory.cdf μ_ε_star r₂) / (nB : ℝ) +
        ProbabilityTheory.cdf μ_ε_star r₁ * ProbabilityTheory.cdf μ_ε_star r₂ := by
  have _ : IsProbabilityMeasure (μ[| {ω | A ω = sA ∧ B ω = sB}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hS0
  have hcov := ProbabilityTheory.covariance_eq_sub
    (memLp_empResidualCdf_cond_sample (μ := μ) X m ν β_star hB_meas hY_meas r₁ (A := A) (sA := sA)
      (sB := sB))
    (memLp_empResidualCdf_cond_sample (μ := μ) X m ν β_star hB_meas hY_meas r₂ (A := A) (sA := sA)
      (sB := sB))
  rw [covariance_empResidualCdf_cond_sample X m ν β_star hnB hcardB hA_meas hB_meas hY_meas
      hPseudo hS0,
    integral_empResidualCdf_cond_sample X m ν β_star hnB hcardB hA_meas hB_meas hY_meas
      hPseudo hS0 r₁,
    integral_empResidualCdf_cond_sample X m ν β_star hnB hcardB hA_meas hB_meas hY_meas
      hPseudo hS0 r₂] at hcov
  change _ = (∫ ω, empResidualCdf (B ω) (Y ω) X m ν β_star r₁ *
    empResidualCdf (B ω) (Y ω) X m ν β_star r₂ ∂(μ[| {ω | A ω = sA ∧ B ω = sB}])) -
      ProbabilityTheory.cdf μ_ε_star r₁ * ProbabilityTheory.cdf μ_ε_star r₂ at hcov
  linarith

private lemma integral_varEst_doubleSum_eq {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A B : Ω → Finset U)
    {nB : ℕ} (hnB : 2 ≤ nB) (hcardB : ∀ ω, #(B ω) = nB)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (F : Ω → U → U → ℝ) (G_term : U → U → ℝ) (C_g : ℝ)
    (hf_int : Integrable (fun ω ↦ (((#(B ω) : ℝ) - 1) * (Fintype.card U : ℝ) ^ 2)⁻¹ *
      ∑ h ∈ A ω, ∑ i ∈ A ω, F ω h i) μ)
    (hF_cond_int : ∀ sA sB : Finset U, μ {ω | A ω = sA ∧ B ω = sB} ≠ 0 → ∀ h i : U,
      Integrable (fun ω ↦ F ω h i) (μ[| {ω | A ω = sA ∧ B ω = sB}]))
    (hF_cond_eq : ∀ sA sB : Finset U, μ {ω | A ω = sA ∧ B ω = sB} ≠ 0 → ∀ h i : U,
      ∫ ω, F ω h i ∂(μ[| {ω | A ω = sA ∧ B ω = sB}]) =
        (((nB : ℝ) - 1) * (Fintype.card U : ℝ) ^ 2) * C_g * G_term h i) :
    ∫ ω, (((#(B ω) : ℝ) - 1) * (Fintype.card U : ℝ) ^ 2)⁻¹ *
        ∑ h ∈ A ω, ∑ i ∈ A ω, F ω h i ∂μ =
      C_g * ∑ u : U, ∑ v : U, jointInclusionProb μ A u v * G_term u v := by
  by_cases hU : Fintype.card U = 0
  · have : IsEmpty U := Fintype.card_eq_zero_iff.mp hU; simp [Finset.eq_empty_of_isEmpty (A _)]
  have hU_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  have hnB1_ne : (nB : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < nB := by exact_mod_cast (by omega : 1 < nB)
    linarith
  let g : Ω → ℝ := fun ω ↦ C_g * ∑ h ∈ A ω, ∑ i ∈ A ω, G_term h i
  have hfg := integral_eq_of_cond_sample_eq hA_meas hB_meas hf_int
    ((integrable_double_sum_sample hA_meas G_term).const_mul C_g) fun sA sB hS0 ↦ by
      have _ : IsProbabilityMeasure (μ[| {ω | A ω = sA ∧ B ω = sB}]) :=
        ProbabilityTheory.cond_isProbabilityMeasure hS0
      have hfa : (fun ω ↦ (((#(B ω) : ℝ) - 1) * (Fintype.card U : ℝ) ^ 2)⁻¹ *
            ∑ h ∈ A ω, ∑ i ∈ A ω, F ω h i) =ᵐ[μ[| {ω | A ω = sA ∧ B ω = sB}]] fun ω ↦
          (((nB : ℝ) - 1) * (Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ h ∈ sA, ∑ i ∈ sA, F ω h i := by
        filter_upwards [ProbabilityTheory.ae_cond_mem (measurableSet_condSampleEvent hA_meas hB_meas
          sA sB)] with ω hω using by rw [hω.1, hcardB ω]
      have hga : g =ᵐ[μ[| {ω | A ω = sA ∧ B ω = sB}]]
          fun _ ↦ C_g * ∑ h ∈ sA, ∑ i ∈ sA, G_term h i := by
        filter_upwards [ProbabilityTheory.ae_cond_mem (measurableSet_condSampleEvent hA_meas hB_meas
          sA sB)] with ω hω using by dsimp only [g]; rw [hω.1]
      rw [integral_congr_ae hfa, integral_congr_ae hga, integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_finsetSum sA fun h _ ↦
          integrable_finsetSum sA fun i _ ↦ hF_cond_int sA sB hS0 h i]
      have hsum : (∑ h ∈ sA, ∫ ω, ∑ i ∈ sA, F ω h i ∂(μ[| {ω | A ω = sA ∧ B ω = sB}])) =
          (((nB : ℝ) - 1) * (Fintype.card U : ℝ) ^ 2) * C_g * ∑ h ∈ sA, ∑ i ∈ sA, G_term h i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [integral_finsetSum sA fun i _ ↦ hF_cond_int sA sB hS0 h i, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hF_cond_eq sA sB hS0 h i
      rw [hsum]; field_simp [hnB1_ne, hU_ne]
  rw [hfg, integral_const_mul, integral_double_sum_sample_eq hA_meas]

/-- Exact finite-sample unbiasedness of `varEstComp1At` for `residualCdfVarComp1`. -/
theorem integral_varEstComp1At_eq {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_ε_star : Measure ℝ}
    [IsProbabilityMeasure μ_ε_star] {A B : Ω → Finset U} {Y : Ω → U → ℝ}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    {nB : ℕ} (hnB : 2 ≤ nB) (hcardB : ∀ ω, #(B ω) = nB)
    (hπ₂ : ∀ u v : U, 0 < jointInclusionProb μ A u v)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u)
    (hPseudo : HasCondIIDPseudoResiduals μ A B Y X m ν β_star μ_ε_star) :
    ∫ ω, varEstComp1At μ A B Y X m ν β_star t ω ∂μ =
      residualCdfVarComp1 μ A X m ν (ProbabilityTheory.cdf μ_ε_star) β_star t := by
  have hπ : ∀ u : U, 0 < ProbabilityTheory.inclusionProb μ A u :=
    fun u ↦ jointInclusionProb_self μ A u ▸ hπ₂ u u
  let G : ℝ → ℝ := ProbabilityTheory.cdf μ_ε_star
  let R : U → ℝ := fun u ↦ stdThreshold X m ν u t β_star
  let w : U → U → ℝ := fun h i ↦ (jointInclusionProb μ A h i)⁻¹ * (jointInclusionProb μ A h i /
    (ProbabilityTheory.inclusionProb μ A h * ProbabilityTheory.inclusionProb μ A i) - 1)
  let F : Ω → U → U → ℝ := fun ω h i ↦ w h i * ((#(B ω) : ℝ) *
    empResidualCdf (B ω) (Y ω) X m ν β_star (R h) *
    empResidualCdf (B ω) (Y ω) X m ν β_star (R i) -
    empResidualCdf (B ω) (Y ω) X m ν β_star (min (R h) (R i)))
  have hnB_ne : (nB : ℝ) ≠ 0 := by exact_mod_cast (by omega : nB ≠ 0)
  have hf_int := integrable_varEstComp1At (μ := μ) A B Y X m ν β_star t hA_meas hB_meas hY_meas
  have hae (sA sB : Finset U) (h i : U) :
      (fun ω ↦ F ω h i) =ᵐ[μ[| {ω | A ω = sA ∧ B ω = sB}]] fun ω ↦
        w h i * ((nB : ℝ) * (empResidualCdf (B ω) (Y ω) X m ν β_star (R h) *
          empResidualCdf (B ω) (Y ω) X m ν β_star (R i)) -
          empResidualCdf (B ω) (Y ω) X m ν β_star (min (R h) (R i))) := by
    filter_upwards [ProbabilityTheory.ae_cond_mem (measurableSet_condSampleEvent hA_meas hB_meas
      sA sB)] with ω _ using by simp only [F, hcardB ω]; ring
  simp_rw [varEstComp1At_apply] at hf_int ⊢
  rw [integral_varEst_doubleSum_eq A B hnB hcardB hA_meas hB_meas F
    (fun h i ↦ w h i * G (R h) * G (R i)) ((Fintype.card U : ℝ) ^ 2)⁻¹ hf_int]
  · rw [residualCdfVarComp1_apply]
    exact congrArg _ (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      dsimp only [w, G, R]; field_simp [(hπ₂ u v).ne', (hπ u).ne', (hπ v).ne'])
  · intro sA sB _ h i
    exact (((integrable_empResidualCdf_mul_cond_sample (μ := μ) X m ν β_star hB_meas hY_meas
      (R h) (R i) (A := A) (sA := sA) (sB := sB)).const_mul (nB : ℝ)).sub
      (integrable_empResidualCdf_cond_sample (μ := μ) X m ν β_star hB_meas hY_meas
        (min (R h) (R i)) (A := A) (sA := sA) (sB := sB))).const_mul (w h i) |>.congr
      (hae sA sB h i).symm
  · intro sA sB hS0 h i
    have hm := (integrable_empResidualCdf_mul_cond_sample (μ := μ) X m ν β_star hB_meas hY_meas
      (R h) (R i) (A := A) (sA := sA) (sB := sB)).const_mul (nB : ℝ)
    have h3 := integrable_empResidualCdf_cond_sample (μ := μ) X m ν β_star hB_meas hY_meas
      (min (R h) (R i)) (A := A) (sA := sA) (sB := sB)
    rw [integral_congr_ae (hae sA sB h i), integral_const_mul, integral_sub hm h3,
      integral_const_mul,
      integral_empResidualCdf_mul_cond X m ν β_star (by omega : 1 ≤ nB) hcardB hA_meas hB_meas
        hY_meas hPseudo hS0 (R h) (R i),
      integral_empResidualCdf_cond_sample X m ν β_star (by omega : 1 ≤ nB) hcardB hA_meas hB_meas
        hY_meas hPseudo hS0 (min (R h) (R i))]
    have hU : (Fintype.card U : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨h⟩).ne'
    dsimp only [G]; field_simp [hnB_ne, hU]; ring

/-- Exact finite-sample unbiasedness of `varEstComp2At` for `residualCdfVarComp2`. -/
theorem integral_varEstComp2At_eq {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_ε_star : Measure ℝ}
    [IsProbabilityMeasure μ_ε_star] {A B : Ω → Finset U} {Y : Ω → U → ℝ}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    {nB : ℕ} (hnB : 2 ≤ nB) (hcardB : ∀ ω, #(B ω) = nB)
    (hπ₂ : ∀ u v : U, 0 < jointInclusionProb μ A u v)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u)
    (hPseudo : HasCondIIDPseudoResiduals μ A B Y X m ν β_star μ_ε_star) :
    ∫ ω, varEstComp2At μ A B Y X m ν β_star t ω ∂μ =
      residualCdfVarComp2 μ A X m ν nB (ProbabilityTheory.cdf μ_ε_star) β_star t := by
  let G : ℝ → ℝ := ProbabilityTheory.cdf μ_ε_star
  let R : U → ℝ := fun u ↦ stdThreshold X m ν u t β_star
  let w : U → U → ℝ := fun h i ↦ (jointInclusionProb μ A h i)⁻¹ * (jointInclusionProb μ A h i /
    (ProbabilityTheory.inclusionProb μ A h * ProbabilityTheory.inclusionProb μ A i))
  let F : Ω → U → U → ℝ := fun ω h i ↦ w h i * (empResidualCdf (B ω) (Y ω) X m ν β_star
    (min (R h) (R i)) - empResidualCdf (B ω) (Y ω) X m ν β_star (R h) *
      empResidualCdf (B ω) (Y ω) X m ν β_star (R i))
  have hnB_ne : (nB : ℝ) ≠ 0 := by exact_mod_cast (by omega : nB ≠ 0)
  have hf_int := integrable_varEstComp2At (μ := μ) A B Y X m ν β_star t hA_meas hB_meas hY_meas
  simp_rw [varEstComp2At_apply] at hf_int ⊢
  rw [integral_varEst_doubleSum_eq A B hnB hcardB hA_meas hB_meas F
    (fun h i ↦ w h i * (G (min (R h) (R i)) - G (R h) * G (R i)))
    ((nB : ℝ) * (Fintype.card U : ℝ) ^ 2)⁻¹ hf_int]
  · rw [residualCdfVarComp2_apply]
    exact congrArg _ (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      dsimp only [w, G, R]; field_simp [(hπ₂ u v).ne'])
  · intro sA sB _ h i
    exact ((integrable_empResidualCdf_cond_sample (μ := μ) X m ν β_star hB_meas hY_meas
      (min (R h) (R i)) (A := A) (sA := sA) (sB := sB)).sub
      (integrable_empResidualCdf_mul_cond_sample (μ := μ) X m ν β_star hB_meas hY_meas
        (R h) (R i) (A := A) (sA := sA) (sB := sB))).const_mul (w h i)
  · intro sA sB hS0 h i
    have hm := integrable_empResidualCdf_mul_cond_sample (μ := μ) X m ν β_star hB_meas hY_meas
      (R h) (R i) (A := A) (sA := sA) (sB := sB)
    have h3 := integrable_empResidualCdf_cond_sample (μ := μ) X m ν β_star hB_meas hY_meas
      (min (R h) (R i)) (A := A) (sA := sA) (sB := sB)
    dsimp only [F]
    rw [integral_const_mul, integral_sub h3 hm,
      integral_empResidualCdf_mul_cond X m ν β_star (by omega : 1 ≤ nB) hcardB hA_meas hB_meas
        hY_meas hPseudo hS0 (R h) (R i),
      integral_empResidualCdf_cond_sample X m ν β_star (by omega : 1 ≤ nB) hcardB hA_meas hB_meas
        hY_meas hPseudo hS0 (min (R h) (R i))]
    have hU : (Fintype.card U : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨h⟩).ne'
    dsimp only [G]; field_simp [hnB_ne, hU]; ring

/-- Exact finite-sample unbiasedness of the two-component benchmark variance estimator `varEstAt`
for `Var[residualCdfEstAt μ A B Y X m ν β_star t; μ]`. -/
theorem integral_varEstAt_eq_variance_residualCdfEstAt {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {p q : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_ε_star : Measure ℝ}
    [IsProbabilityMeasure μ_ε_star] {A B : Ω → Finset U} {Y : Ω → U → ℝ}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    {nB : ℕ} (hnB : 2 ≤ nB) (hcardB : ∀ ω, #(B ω) = nB)
    (hπ₂ : ∀ u v : U, 0 < jointInclusionProb μ A u v)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u)
    (hPseudo : HasCondIIDPseudoResiduals μ A B Y X m ν β_star μ_ε_star) :
    ∫ ω, varEstAt μ A B Y X m ν β_star t ω ∂μ =
      Var[fun ω ↦ residualCdfEstAt μ A B Y X m ν β_star t ω; μ] := by
  have hπ : ∀ u : U, 0 < ProbabilityTheory.inclusionProb μ A u :=
    fun u ↦ jointInclusionProb_self μ A u ▸ hπ₂ u u
  have hsum : (fun ω ↦ varEstAt μ A B Y X m ν β_star t ω) =
      fun ω ↦ varEstComp1At μ A B Y X m ν β_star t ω +
        varEstComp2At μ A B Y X m ν β_star t ω :=
    funext fun ω ↦ varEstAt_apply μ A B Y X m ν β_star t ω
  rw [hsum, integral_add (integrable_varEstComp1At A B Y X m ν β_star t hA_meas hB_meas hY_meas)
    (integrable_varEstComp2At A B Y X m ν β_star t hA_meas hB_meas hY_meas),
    integral_varEstComp1At_eq X m ν β_star t hnB hcardB hπ₂ hA_meas hB_meas hY_meas hPseudo,
    integral_varEstComp2At_eq X m ν β_star t hnB hcardB hπ₂ hA_meas hB_meas hY_meas hPseudo,
    variance_residualCdfEstAt_eq X m ν β_star t (by omega : 1 ≤ nB) hcardB hπ hA_meas hB_meas
      hY_meas hPseudo]

end Theorem3

/-! ### 2. Finite-Sample Bias of Naive and Plug-In CDF Estimators (Section 3.3) -/

section AlternativeEstimators

/-- Exact finite-sample bias of the naive sample-`B` empirical CDF estimator `naiveCdfEst` under
fixed-size sample `B` (`#(B ω) = nB ≥ 1`) independent of `ε`:
`∫ ω, (naiveCdfEst (B ω) (Y ω) t - popCdf (Y ω) t) ∂μ =`
`N⁻¹ * ∑ u, ((N / n_B) * π_u^B - 1) * cdf μ_ε (R_u(t; β))`. -/
theorem bias_naiveCdfEst_eq {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_ε : Measure ℝ} [IsProbabilityMeasure μ_ε]
    [Nonempty U] {B : Ω → Finset U} {Y ε : Ω → U → ℝ} (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    {nB : ℕ} (hnB : 1 ≤ nB) (hcardB : ∀ ω, #(B ω) = nB)
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u)
    (hIndepB : ProbabilityTheory.IndepFun B ε μ)
    (hLaw : ∀ u, ProbabilityTheory.HasLaw (fun ω ↦ ε ω u) μ_ε μ)
    (hν : ∀ u, 0 < ν (X u)) (hY : ∀ ω u, Y ω u = m (X u) β + ν (X u) * ε ω u) :
    ∫ ω, (naiveCdfEst (B ω) (Y ω) t - popCdf (Y ω) t) ∂μ =
      (Fintype.card U : ℝ)⁻¹ * ∑ u : U,
        (((Fintype.card U : ℝ) / (nB : ℝ)) * ProbabilityTheory.inclusionProb μ B u - 1) *
          ProbabilityTheory.cdf μ_ε (stdThreshold X m ν u t β) := by
  classical
  have hnB_pos : (0 : ℝ) < nB := Nat.cast_pos.mpr hnB
  have hU_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hε_aem : AEMeasurable ε μ := AEMeasurable.of_eval fun u ↦ (hLaw u).aemeasurable
  let ε' : Ω → U → ℝ := hε_aem.mk ε
  have hIndepB' := hIndepB.congr EventuallyEq.rfl hε_aem.ae_eq_mk
  have hεu_ae : ∀ u, (fun ω ↦ ε ω u) =ᵐ[μ] (fun ω ↦ ε' ω u) := fun u ↦
    hε_aem.ae_eq_mk.mono fun ω hω ↦ congrFun hω u
  let T : U → Ω → ℝ := fun u ω ↦
    {ω' | u ∈ B ω'}.indicator (fun ω' ↦ if Y ω' u ≤ t then (1 : ℝ) else 0) ω
  have hT_int : ∀ u, Integrable (T u) μ := fun u ↦ by
    have hm : Measurable (T u) := by
      have hind : (fun ω' ↦ if Y ω' u ≤ t then (1 : ℝ) else 0) =
          fun ω' ↦ (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (Y ω' u) := by
        ext ω'; simp only [Set.indicator_apply, Set.mem_Iic]
      dsimp only [T]; rw [hind]
      exact ((measurable_const.indicator measurableSet_Iic).comp (hY_meas u)).indicator (hB_meas u)
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    dsimp only [T]; rw [Set.indicator_apply]
    split_ifs <;> simp
  have hnaive_eq : (fun ω ↦ naiveCdfEst (B ω) (Y ω) t) =
      fun ω ↦ (nB : ℝ)⁻¹ * ∑ u : U, T u ω := funext fun ω ↦ by
    rw [naiveCdfEst_apply, hcardB ω, sum_sample_eq_sum_indicator_dep B
      (fun ω' u ↦ if Y ω' u ≤ t then (1 : ℝ) else 0) ω]
  have hT_eval : ∀ u, ∫ ω, T u ω ∂μ = ProbabilityTheory.inclusionProb μ B u *
      ProbabilityTheory.cdf μ_ε (stdThreshold X m ν u t β) := fun u ↦ by
    let Su : Set Ω := {ω | u ∈ B ω}
    let Eu : Set Ω := {ω | ε' ω u ≤ stdThreshold X m ν u t β}
    have hT_ae : T u =ᵐ[μ] (Su ∩ Eu).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hεu_ae u] with ω hω
      dsimp only [T]
      have hle : Y ω u ≤ t ↔ ε' ω u ≤ stdThreshold X m ν u t β := by
        rw [hY ω u, hω, add_mul_le_iff_le_stdThreshold X m ν (hν u)]
      rw [Set.indicator_apply, Set.indicator_apply]
      split_ifs <;> simp_all [Su, Eu]; linarith
    have hSu_pre : Su = B ⁻¹' {s : Finset U | u ∈ s} := rfl
    have hEu_pre : Eu = ε' ⁻¹' ((fun e : U → ℝ ↦ e u) ⁻¹'
        Set.Iic (stdThreshold X m ν u t β)) := rfl
    have hEu_cod : MeasurableSet ((fun e : U → ℝ ↦ e u) ⁻¹'
        Set.Iic (stdThreshold X m ν u t β)) := measurable_pi_apply u measurableSet_Iic
    have hindep_meas : μ (Su ∩ Eu) = μ Su * μ Eu := by
      rw [hSu_pre, hEu_pre]
      exact hIndepB'.measure_inter_preimage_eq_mul _ _ (measurableSet_mem_finset u) hEu_cod
    have hEu_real : (μ Eu).toReal = ProbabilityTheory.cdf μ_ε (stdThreshold X m ν u t β) := by
      have hm' : Measurable (fun ω ↦ ε' ω u) := (measurable_pi_apply u).comp hε_aem.measurable_mk
      rw [ProbabilityTheory.cdf_eq_real, Measure.real_def, ← (hLaw u).map_eq,
        Measure.map_congr (hεu_ae u), Measure.map_apply hm' measurableSet_Iic]
      rfl
    rw [integral_congr_ae hT_ae, integral_indicator ((hB_meas u).inter
      (hEu_pre ▸ hε_aem.measurable_mk hEu_cod)), setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, hindep_meas, ENNReal.toReal_mul, ProbabilityTheory.inclusionProb_def,
      Measure.real_def, hEu_real]
  have hnaive_int : Integrable (fun ω ↦ naiveCdfEst (B ω) (Y ω) t) μ := by
    rw [hnaive_eq]; exact (integrable_finsetSum Finset.univ fun u _ ↦ hT_int u).const_mul _
  rw [integral_sub hnaive_int (integrable_popCdf Y t hY_meas), hnaive_eq, integral_const_mul,
    integral_finsetSum Finset.univ fun u _ ↦ hT_int u,
    integral_popCdf_eq X m ν β t hY hν hLaw]
  simp_rw [hT_eval, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  field_simp [hU_ne, hnB_pos.ne']

/-- When `G(R_u(t; β)) = c` is constant across the population, `naiveCdfEst` is unbiased. -/
theorem bias_naiveCdfEst_eq_zero_of_const_cdf {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {p q : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_ε : Measure ℝ}
    [IsProbabilityMeasure μ_ε] [Nonempty U] {B : Ω → Finset U} {Y ε : Ω → U → ℝ}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t c : ℝ)
    {nB : ℕ} (hnB : 1 ≤ nB) (hcardB : ∀ ω, #(B ω) = nB)
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u)
    (hIndepB : ProbabilityTheory.IndepFun B ε μ)
    (hLaw : ∀ u, ProbabilityTheory.HasLaw (fun ω ↦ ε ω u) μ_ε μ)
    (hν : ∀ u, 0 < ν (X u)) (hY : ∀ ω u, Y ω u = m (X u) β + ν (X u) * ε ω u)
    (hc : ∀ u, ProbabilityTheory.cdf μ_ε (stdThreshold X m ν u t β) = c) :
    ∫ ω, (naiveCdfEst (B ω) (Y ω) t - popCdf (Y ω) t) ∂μ = 0 := by
  have hnB_ne : (nB : ℝ) ≠ 0 := (Nat.cast_pos.mpr hnB).ne'
  have hsum_pi : ∑ u : U, ProbabilityTheory.inclusionProb μ B u = nB := by
    have h1 := integral_sum_sample_eq (μ := μ) hB_meas (fun _ ↦ (1 : ℝ))
    simp_rw [mul_one] at h1
    rw [← h1]
    have hcard_eq : (fun ω ↦ ∑ _i ∈ B ω, (1 : ℝ)) = fun _ ↦ (nB : ℝ) :=
      funext fun ω ↦ by simp [hcardB ω]
    rw [hcard_eq, integral_const, probReal_univ, one_smul]
  rw [bias_naiveCdfEst_eq X m ν β t hnB hcardB hB_meas hY_meas hIndepB hLaw hν hY]
  simp_rw [hc, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_pi,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [div_mul_cancel₀ _ hnB_ne, sub_self, zero_mul, mul_zero]

/-- Under equal-probability sampling `π_u^B = n_B / N`, `naiveCdfEst` is unbiased. -/
theorem bias_naiveCdfEst_eq_zero_of_epps {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_ε : Measure ℝ} [IsProbabilityMeasure μ_ε]
    [Nonempty U] {B : Ω → Finset U} {Y ε : Ω → U → ℝ} (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    {nB : ℕ} (hnB : 1 ≤ nB) (hcardB : ∀ ω, #(B ω) = nB)
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u)
    (hIndepB : ProbabilityTheory.IndepFun B ε μ)
    (hLaw : ∀ u, ProbabilityTheory.HasLaw (fun ω ↦ ε ω u) μ_ε μ)
    (hν : ∀ u, 0 < ν (X u)) (hY : ∀ ω u, Y ω u = m (X u) β + ν (X u) * ε ω u)
    (hepps : ∀ u : U, ProbabilityTheory.inclusionProb μ B u = (nB : ℝ) / (Fintype.card U : ℝ)) :
    ∫ ω, (naiveCdfEst (B ω) (Y ω) t - popCdf (Y ω) t) ∂μ = 0 := by
  have hnB_ne : (nB : ℝ) ≠ 0 := (Nat.cast_pos.mpr hnB).ne'
  have hU_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [bias_naiveCdfEst_eq X m ν β t hnB hcardB hB_meas hY_meas hIndepB hLaw hν hY]
  simp_rw [hepps]
  have hzero : ∀ u : U, ((Fintype.card U : ℝ) / (nB : ℝ) * ((nB : ℝ) / (Fintype.card U : ℝ)) - 1) *
      ProbabilityTheory.cdf μ_ε (stdThreshold X m ν u t β) = 0 := fun u ↦ by
    field_simp [hnB_ne, hU_ne]; ring
  rw [Finset.sum_eq_zero fun u _ ↦ hzero u, mul_zero]

/-- Exact design expectation of the mass-imputation plug-in CDF estimator `pluginCdfEstAt` at fixed
`β`: `∫ ω, pluginCdfEstAt μ A X m β t ω ∂μ = N⁻¹ * ∑ u, 1(m(X_u; β) ≤ t)`. -/
theorem integral_pluginCdfEstAt_eq {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → Finset U}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (β : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    (hπ : ∀ u : U, 0 < ProbabilityTheory.inclusionProb μ A u)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω}) :
    ∫ ω, pluginCdfEstAt μ A X m β t ω ∂μ =
      (Fintype.card U : ℝ)⁻¹ * ∑ u : U, if m (X u) β ≤ t then 1 else 0 := by
  simp_rw [pluginCdfEstAt_apply]
  rw [integral_const_mul, integral_sum_sample_eq hA_meas]
  exact congrArg _ (Finset.sum_congr rfl fun u _ ↦
    by rw [← mul_assoc, mul_inv_cancel₀ (hπ u).ne', one_mul])

/-- Exact design-model bias of `pluginCdfEstAt` at the true parameter `β`:
`∫ ω, (pluginCdfEstAt μ A X m β t ω - popCdf (Y ω) t) ∂μ =`
`N⁻¹ * ∑ u, (1(m(X_u; β) ≤ t) - cdf μ_ε (R_u(t; β)))`. -/
theorem bias_pluginCdfEstAt_eq {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_ε : Measure ℝ} [IsProbabilityMeasure μ_ε]
    {A : Ω → Finset U} {Y ε : Ω → U → ℝ} (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    (hπ : ∀ u : U, 0 < ProbabilityTheory.inclusionProb μ A u)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u)
    (hY : ∀ ω u, Y ω u = m (X u) β + ν (X u) * ε ω u)
    (hν : ∀ u, 0 < ν (X u)) (hLaw : ∀ u, ProbabilityTheory.HasLaw (fun ω ↦ ε ω u) μ_ε μ) :
    ∫ ω, (pluginCdfEstAt μ A X m β t ω - popCdf (Y ω) t) ∂μ =
      (Fintype.card U : ℝ)⁻¹ * ∑ u : U,
        ((if m (X u) β ≤ t then (1 : ℝ) else 0) -
          ProbabilityTheory.cdf μ_ε (stdThreshold X m ν u t β)) := by
  have hplugin_int : Integrable (fun ω ↦ pluginCdfEstAt μ A X m β t ω) μ := by
    simp_rw [pluginCdfEstAt_apply]; exact (integrable_sum_sample hA_meas _).const_mul _
  rw [integral_sub hplugin_int (integrable_popCdf Y t hY_meas),
    integral_pluginCdfEstAt_eq X m β t hπ hA_meas,
    integral_popCdf_eq X m ν β t hY hν hLaw, ← mul_sub, ← Finset.sum_sub_distrib]

/-- When the model noise term vanishes identically (`∀ ω u, ν (X u) * ε ω u = 0`), `pluginCdfEstAt`
is unbiased for `popCdf` at the true parameter `β`. -/
theorem bias_pluginCdfEstAt_eq_zero_of_zero_error {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {p q : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Finset U} {Y ε : Ω → U → ℝ}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    (hπ : ∀ u : U, 0 < ProbabilityTheory.inclusionProb μ A u)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hY : ∀ ω u, Y ω u = m (X u) β + ν (X u) * ε ω u)
    (hzero : ∀ ω u, ν (X u) * ε ω u = 0) :
    ∫ ω, (pluginCdfEstAt μ A X m β t ω - popCdf (Y ω) t) ∂μ = 0 := by
  have hYeq : ∀ ω u, Y ω u = m (X u) β := fun ω u ↦ by rw [hY ω u, hzero ω u, add_zero]
  have hpop : (fun ω ↦ popCdf (Y ω) t) =
      fun _ ↦ (Fintype.card U : ℝ)⁻¹ * ∑ u : U, if m (X u) β ≤ t then (1 : ℝ) else 0 :=
    funext fun ω ↦ by simp only [popCdf_apply, hYeq ω]
  have hplugin_int : Integrable (fun ω ↦ pluginCdfEstAt μ A X m β t ω) μ := by
    simp_rw [pluginCdfEstAt_apply]; exact (integrable_sum_sample hA_meas _).const_mul _
  rw [integral_sub hplugin_int (hpop ▸ integrable_const _),
    integral_pluginCdfEstAt_eq X m β t hπ hA_meas, hpop, integral_const, probReal_univ,
    one_smul, sub_self]

/-- Witness showing `pluginCdfEstAt` is generally biased for `popCdf` even at the true parameter
`β` under SRS (`N = 2`, `n_A = 1`) and standard normal errors. -/
theorem exists_pluginCdfEstAt_biased :
    ∃ (Ω U : Type) (_ : MeasurableSpace Ω) (_ : Fintype U) (_ : Nonempty U)
      (p q : ℕ) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (μ_ε : Measure ℝ)
      (_ : IsProbabilityMeasure μ_ε) (A : Ω → Finset U) (Y ε : Ω → U → ℝ)
      (X : U → EuclideanSpace ℝ (Fin p))
      (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
      (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t : ℝ),
      (∀ u : U, 0 < ProbabilityTheory.inclusionProb μ A u) ∧
      (∀ u : U, MeasurableSet {ω | u ∈ A ω}) ∧
      (∀ u : U, Measurable fun ω ↦ Y ω u) ∧
      (∀ u, 0 < ν (X u)) ∧ (∀ ω u, Y ω u = m (X u) β + ν (X u) * ε ω u) ∧
      (∀ u, ProbabilityTheory.HasLaw (fun ω ↦ ε ω u) μ_ε μ) ∧
      ∫ ω, (pluginCdfEstAt μ A X m β t ω - popCdf (Y ω) t) ∂μ ≠ 0 := by
  let μ_d : Measure (Fin 2) := Measure.uniformOfFinset Finset.univ
  have _ : IsProbabilityMeasure μ_d := ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, filter_true, card_univ, Fintype.card_fin, Nat.cast_ofNat]
    exact ENNReal.div_self (by norm_num) (by norm_num)⟩
  let μ_e : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let μ : Measure (Fin 2 × (Fin 2 → ℝ)) := μ_d.prod μ_e
  let A : Fin 2 × (Fin 2 → ℝ) → Finset (Fin 2) := fun ω ↦ {ω.1}
  let ε : Fin 2 × (Fin 2 → ℝ) → Fin 2 → ℝ := Prod.snd
  let X : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let m : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  let ν : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  let β : EuclideanSpace ℝ (Fin 1) := 0
  let μ_ε : Measure ℝ := gaussianReal 0 1
  have hA_meas : ∀ u : Fin 2, MeasurableSet {ω : Fin 2 × (Fin 2 → ℝ) | u ∈ A ω} := fun u ↦
    measurable_fst
      (MeasurableSet.of_discrete : MeasurableSet {k : Fin 2 | u ∈ ({k} : Finset (Fin 2))})
  have hY_meas : ∀ u : Fin 2, Measurable fun ω : Fin 2 × (Fin 2 → ℝ) ↦ ε ω u := fun u ↦
    (continuous_apply u |>.comp continuous_snd).measurable
  have hLaw : ∀ u : Fin 2, ProbabilityTheory.HasLaw (fun ω : Fin 2 × (Fin 2 → ℝ) ↦ ε ω u) μ_ε μ :=
    fun u ↦ ((MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) u).comp
      MeasureTheory.measurePreserving_snd).hasLaw
  have hπ : ∀ u : Fin 2, 0 < ProbabilityTheory.inclusionProb μ A u := fun u ↦ by
    have hpre : {ω : Fin 2 × (Fin 2 → ℝ) | u ∈ A ω} = ({u} : Set (Fin 2)) ×ˢ Set.univ := by
      ext ω; simp [A, eq_comm]
    rw [ProbabilityTheory.inclusionProb_def, Measure.real, hpre, Measure.prod_prod,
      measure_univ, mul_one, Measure.uniformOfFinset_apply_singleton]
    simp
  have hplugin_int : Integrable (fun ω ↦ pluginCdfEstAt μ A X m β 0 ω) μ := by
    simp_rw [pluginCdfEstAt_apply]
    exact (integrable_sum_sample hA_meas _).const_mul _
  refine ⟨Fin 2 × (Fin 2 → ℝ), Fin 2, inferInstance, inferInstance, inferInstance, 1, 1,
    μ, inferInstance, μ_ε, inferInstance, A, ε, ε, X, m, ν, β, 0, hπ, hA_meas, hY_meas,
    fun _ ↦ zero_lt_one, fun ω u ↦ by simp [m, ν, ε], hLaw, ?_⟩
  rw [integral_sub hplugin_int (integrable_popCdf ε 0 hY_meas),
    integral_pluginCdfEstAt_eq X m β 0 hπ hA_meas,
    integral_popCdf_eq X m ν β 0 (fun ω u ↦ by simp [m, ν, ε]) (fun _ ↦ zero_lt_one) hLaw]
  have hG0 : ProbabilityTheory.cdf μ_ε 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  simp [m, X, stdThreshold_apply, hG0]; norm_num

end AlternativeEstimators

/-! ### 3. CDF Properties, Quantiles, Woodruff Intervals, and RMSER/Bootstrap (Section 3.4) -/

section Quantiles

private lemma tendsto_finset_sum' {α ι : Type*} {l : Filter α} (s : Finset ι) (f : ι → α → ℝ)
    (a : ι → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma isCdf_step (a : ℝ) : ProbabilityTheory.IsCdf (fun t ↦ if a ≤ t then (1 : ℝ) else 0) :=
  ⟨fun _ _ hxy ↦ by split_ifs <;> linarith,
   fun x ↦ by
     by_cases hx : a ≤ x
     · refine (continuousWithinAt_const :
         ContinuousWithinAt (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ici x) x).congr
           (fun y hy ↦ by simp only [Set.mem_Ici] at hy; split_ifs <;> linarith)
           (by split_ifs; linarith)
     · refine ContinuousWithinAt.congr_of_eventuallyEq
         (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici x) x) ?_
         (by split_ifs; linarith)
       exact Filter.mem_of_superset (nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge hx)))
         fun y hy ↦ by
           simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hy ⊢; split_ifs <;> linarith,
   tendsto_const_nhds.congr' (eventually_atBot.mpr
     ⟨a - 1, fun y hy ↦ by dsimp only; split_ifs <;> linarith⟩),
   tendsto_const_nhds.congr' (eventually_atTop.mpr
     ⟨a, fun y hy ↦ by dsimp only; split_ifs <;> linarith⟩)⟩

private lemma isCdf_weighted_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (F : ι → ℝ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hF : ∀ i ∈ s, ProbabilityTheory.IsCdf (F i))
    (hsum : ∑ i ∈ s, w i = 1) :
    ProbabilityTheory.IsCdf (fun t ↦ ∑ i ∈ s, w i * F i t) :=
  ⟨fun _ _ hxy ↦
      Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ((hF i hi).monotone hxy) (hw i hi),
   fun x ↦ tendsto_finset_sum' s (fun i t ↦ w i * F i t) (fun i ↦ w i * F i x) fun i hi ↦
     tendsto_const_nhds.mul ((hF i hi).continuousWithinAt_Ici x),
   by simpa only [mul_zero, Finset.sum_const_zero] using
     tendsto_finset_sum' s (fun i t ↦ w i * F i t) (fun i ↦ w i * 0) fun i hi ↦
       tendsto_const_nhds.mul (hF i hi).tendsto_atBot,
   by simpa only [mul_one, hsum] using
     tendsto_finset_sum' s (fun i t ↦ w i * F i t) (fun i ↦ w i * 1) fun i hi ↦
       tendsto_const_nhds.mul (hF i hi).tendsto_atTop⟩

/-- On any nonempty sample `B ω`, `t ↦ naiveCdfEst (B ω) (Y ω) t` is a valid CDF (`IsCdf`). -/
theorem isCdf_naiveCdfEst {Ω U : Type*} (B : Ω → Finset U) (Y : Ω → U → ℝ) (ω : Ω)
    (hB : (B ω).Nonempty) :
    ProbabilityTheory.IsCdf (fun t ↦ naiveCdfEst (B ω) (Y ω) t) := by
  have hsum : ∑ _j ∈ B ω, (#(B ω) : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hB.card_pos.ne')]
  have heq : (fun t ↦ naiveCdfEst (B ω) (Y ω) t) =
      fun t ↦ ∑ j ∈ B ω, (#(B ω) : ℝ)⁻¹ * (if Y ω j ≤ t then (1 : ℝ) else 0) :=
    funext fun t ↦ by rw [naiveCdfEst_apply, Finset.mul_sum]
  rw [heq]
  exact isCdf_weighted_sum (B ω) (fun _ ↦ (#(B ω) : ℝ)⁻¹)
    (fun j t ↦ if Y ω j ≤ t then (1 : ℝ) else 0)
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) (fun j _ ↦ isCdf_step (Y ω j)) hsum

/-- On any nonempty sample `B`, `empResidualCdf B y X m ν β` is a valid CDF (`IsCdf`). -/
theorem isCdf_empResidualCdf {U : Type*} {p q : ℕ} {B : Finset U} (hB : B.Nonempty)
    (y : U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) :
    ProbabilityTheory.IsCdf (empResidualCdf B y X m ν β) := by
  have hsum : ∑ _j ∈ B, (#B : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hB.card_pos.ne')]
  have heq : empResidualCdf B y X m ν β =
      fun t ↦ ∑ j ∈ B, (#B : ℝ)⁻¹ * (if modelResidual y X m ν j β ≤ t then 1 else 0) :=
    funext fun t ↦ by rw [empResidualCdf_apply, Finset.mul_sum]
  rw [heq]
  exact isCdf_weighted_sum B (fun _ ↦ (#B : ℝ)⁻¹)
    (fun j t ↦ if modelResidual y X m ν j β ≤ t then 1 else 0)
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    (fun j _ ↦ isCdf_step (modelResidual y X m ν j β)) hsum

/-- When `(B ω).Nonempty`, `0 < ν (X i)` on `A ω`, and the sampling weights on `A ω` sum to `N`,
`t ↦ residualCdfEstAt μ A B Y X m ν β t ω` satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_residualCdfEstAt {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    (μ : Measure Ω) (A B : Ω → Finset U) (Y : Ω → U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (ω : Ω)
    (hB : (B ω).Nonempty) (hν : ∀ i ∈ A ω, 0 < ν (X i))
    (hweight : ∑ i ∈ A ω, (Fintype.card U : ℝ)⁻¹ * (ProbabilityTheory.inclusionProb μ A i)⁻¹ = 1) :
    ProbabilityTheory.IsCdf (fun t ↦ residualCdfEstAt μ A B Y X m ν β t ω) := by
  simpa only [residualCdfEstAt_apply, Finset.mul_sum, ← mul_assoc, stdThreshold_apply] using
    isCdf_weighted_sum (A ω)
      (fun i ↦ (Fintype.card U : ℝ)⁻¹ * (ProbabilityTheory.inclusionProb μ A i)⁻¹)
      (fun i t ↦ empResidualCdf (B ω) (Y ω) X m ν β ((t - m (X i) β) / ν (X i)))
      (fun i _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (inv_nonneg.mpr (ProbabilityTheory.inclusionProb_nonneg μ A i)))
      (fun i hi ↦ (isCdf_empResidualCdf hB (Y ω) X m ν β).comp_sub_div (m (X i) β) (hν i hi))
      hweight

/-- When the sampling weights on `A ω` sum to `N`, `t ↦ pluginCdfEstAt μ A X m β t ω` satisfies
`ProbabilityTheory.IsCdf`. -/
theorem isCdf_pluginCdfEstAt {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    (μ : Measure Ω) (A : Ω → Finset U) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (β : EuclideanSpace ℝ (Fin q)) (ω : Ω)
    (hweight : ∑ i ∈ A ω, (Fintype.card U : ℝ)⁻¹ * (ProbabilityTheory.inclusionProb μ A i)⁻¹ = 1) :
    ProbabilityTheory.IsCdf (fun t ↦ pluginCdfEstAt μ A X m β t ω) := by
  simpa only [pluginCdfEstAt_apply, Finset.mul_sum, ← mul_assoc] using
    isCdf_weighted_sum (A ω)
      (fun i ↦ (Fintype.card U : ℝ)⁻¹ * (ProbabilityTheory.inclusionProb μ A i)⁻¹)
      (fun i t ↦ if m (X i) β ≤ t then 1 else 0)
      (fun i _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (inv_nonneg.mpr (ProbabilityTheory.inclusionProb_nonneg μ A i)))
      (fun i _ ↦ isCdf_step (m (X i) β)) hweight

/-- When the finite-sample normalized Horvitz--Thompson weights sum to strictly less than `α`,
`residualCdfEstAt μ A B Y X m ν β t ω < α` for every threshold `t : ℝ`. -/
theorem residualCdfEstAt_lt_of_sum_inv_lt {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {p q : ℕ} (μ : Measure Ω) (A B : Ω → Finset U) (Y : Ω → U → ℝ)
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (ω : Ω) {α : ℝ}
    (hsum : (Fintype.card U : ℝ)⁻¹ * ∑ i ∈ A ω, (ProbabilityTheory.inclusionProb μ A i)⁻¹ < α)
    (t : ℝ) :
    residualCdfEstAt μ A B Y X m ν β t ω < α := by
  have hle : residualCdfEstAt μ A B Y X m ν β t ω ≤
      (Fintype.card U : ℝ)⁻¹ * ∑ i ∈ A ω, (ProbabilityTheory.inclusionProb μ A i)⁻¹ := by
    rw [residualCdfEstAt_apply]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right
      (inv_nonneg.mpr (ProbabilityTheory.inclusionProb_nonneg μ A i))
      (empResidualCdf_le_one _ _ _ _ _ _ _)) (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact hle.trans_lt hsum

/-- When the finite-sample normalized Horvitz--Thompson weights sum to strictly less than `α`,
`residualQuantileEstAt` collapses to `0 = sInf ∅`. -/
theorem residualQuantileEstAt_eq_zero_of_sum_inv_lt {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {p q : ℕ} (μ : Measure Ω) (A B : Ω → Finset U) (Y : Ω → U → ℝ)
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (ω : Ω) {α : ℝ}
    (hsum : (Fintype.card U : ℝ)⁻¹ * ∑ i ∈ A ω, (ProbabilityTheory.inclusionProb μ A i)⁻¹ < α) :
    residualQuantileEstAt μ A B Y X m ν β α ω = 0 := by
  rw [residualQuantileEstAt_apply, ProbabilityTheory.genInvCdf_apply]
  have hemp : {t : ℝ | α ≤ residualCdfEstAt μ A B Y X m ν β t ω} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦
      not_le_of_gt (residualCdfEstAt_lt_of_sum_inv_lt μ A B Y X m ν β ω hsum t) ht
  rw [hemp, Real.sInf_empty]

/-- Galois characterization of `residualQuantileEstAt` at interior quantile levels `α ∈ (0, 1)`. -/
theorem residualQuantileEstAt_le_iff {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    (μ : Measure Ω) (A B : Ω → Finset U) (Y : Ω → U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (ω : Ω)
    (hB : (B ω).Nonempty) (hν : ∀ i ∈ A ω, 0 < ν (X i))
    (hweight : ∑ i ∈ A ω, (Fintype.card U : ℝ)⁻¹ * (ProbabilityTheory.inclusionProb μ A i)⁻¹ = 1)
    {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    residualQuantileEstAt μ A B Y X m ν β α ω ≤ t ↔ α ≤ residualCdfEstAt μ A B Y X m ν β t ω :=
  (isCdf_residualCdfEstAt μ A B Y X m ν β ω hB hν hweight).genInvCdf_le_iff hα.1 hα.2

/-- Galois characterization of `pluginQuantileEstAt` at interior quantile levels `α ∈ (0, 1)`. -/
theorem pluginQuantileEstAt_le_iff {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    (μ : Measure Ω) (A : Ω → Finset U) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (β : EuclideanSpace ℝ (Fin q)) (ω : Ω)
    (hweight : ∑ i ∈ A ω, (Fintype.card U : ℝ)⁻¹ * (ProbabilityTheory.inclusionProb μ A i)⁻¹ = 1)
    {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    pluginQuantileEstAt μ A X m β α ω ≤ t ↔ α ≤ pluginCdfEstAt μ A X m β t ω :=
  (isCdf_pluginCdfEstAt μ A X m β ω hweight).genInvCdf_le_iff hα.1 hα.2

/-- Woodruff lower limit `T̂_LL ≤ T̂(α)`. -/
theorem woodruffLower_le_quantile {F_hat : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F_hat)
    {α z se : ℝ} (hz : 0 ≤ z) (hse : 0 ≤ se) (hlo : 0 < α - z * se) (hhi : α < 1) :
    woodruffLower F_hat α z se ≤ ProbabilityTheory.genInvCdf F_hat α :=
  hF.genInvCdf_mono hlo (by nlinarith) hhi

/-- Woodruff upper limit `T̂(α) ≤ T̂_UL`. -/
theorem quantile_le_woodruffUpper {F_hat : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F_hat)
    {α z se : ℝ} (hz : 0 ≤ z) (hse : 0 ≤ se) (hlo : 0 < α) (hhi : α + z * se < 1) :
    ProbabilityTheory.genInvCdf F_hat α ≤ woodruffUpper F_hat α z se :=
  hF.genInvCdf_mono hlo (by nlinarith) hhi

/-- Woodruff lower limit is bounded by the Woodruff upper limit `T̂_LL ≤ T̂_UL`. -/
theorem woodruffLower_le_woodruffUpper {F_hat : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F_hat)
    {α z se : ℝ} (hz : 0 ≤ z) (hse : 0 ≤ se) (hlo : 0 < α - z * se) (hhi : α + z * se < 1) :
    woodruffLower F_hat α z se ≤ woodruffUpper F_hat α z se :=
  hF.genInvCdf_mono hlo (by nlinarith) hhi

/-- Nonnegativity of `woodruffVarEst`. -/
theorem woodruffVarEst_nonneg (F_hat : ℝ → ℝ) (α z se : ℝ) :
    0 ≤ woodruffVarEst F_hat α z se := sq_nonneg _

/-- Exact delta-method identity for `woodruffVarEst` on a strictly increasing CDF matching linear
endpoints at `α ± z * se` with slope `f > 0`: `woodruffVarEst F_hat α z se = (se / f) ^ 2`. -/
theorem woodruffVarEst_eq_of_isCdf_linear {F_hat : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F_hat)
    (hstrict : StrictMono F_hat) {α z se q0 f : ℝ} (hz : 0 < z) (hse : 0 ≤ se) (hf : 0 < f)
    (hlo_mem : 0 < α - z * se) (hhi_mem : α + z * se < 1)
    (hlo : F_hat (q0 - z * se / f) = α - z * se)
    (hhi : F_hat (q0 + z * se / f) = α + z * se) :
    woodruffVarEst F_hat α z se = (se / f) ^ 2 := by
  have hinv : ∀ {u x₀ : ℝ}, 0 < u → u < 1 → F_hat x₀ = u →
      ProbabilityTheory.genInvCdf F_hat u = x₀ := fun {u x₀} hu0 hu1 hx ↦
    eq_of_forall_ge_iff fun x ↦ by rw [hF.genInvCdf_le_iff hu0 hu1, ← hx, hstrict.le_iff_le]
  have hzse : 0 ≤ z * se := mul_nonneg hz.le hse
  rw [woodruffVarEst_apply, hinv hlo_mem (by linarith) hlo, hinv (by linarith) hhi_mem hhi]
  field_simp [hz.ne', hf.ne']; ring

/-- Nonnegativity of `rmser`. -/
theorem rmser_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (θ_hat θ_pi θ : Ω → ℝ) :
    0 ≤ rmser μ θ_hat θ_pi θ := Real.sqrt_nonneg _

/-- Benchmark normalization `rmser μ θ_pi θ_pi θ = 1` whenever `0 < mse μ θ_pi θ`. -/
theorem rmser_eq_one_self {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (θ_pi θ : Ω → ℝ)
    (hpos : 0 < mse μ θ_pi θ) : rmser μ θ_pi θ_pi θ = 1 := by
  rw [rmser_apply, ← mse_apply, div_self hpos.ne', Real.sqrt_one]

/-- Efficiency characterization: `rmser μ θ_hat θ_pi θ < 1 ↔ mse μ θ_hat θ < mse μ θ_pi θ`. -/
theorem rmser_lt_one_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θ_hat θ_pi θ : Ω → ℝ) (hpos : 0 < mse μ θ_pi θ) :
    rmser μ θ_hat θ_pi θ < 1 ↔ mse μ θ_hat θ < mse μ θ_pi θ := by
  rw [rmser_apply, ← mse_apply, ← mse_apply, Real.sqrt_lt' one_pos, one_pow, div_lt_one hpos]

/-- Nonnegativity of `bootCdfVarEst`. -/
theorem bootCdfVarEst_nonneg {L : ℕ} (F_rep : Fin L → ℝ → ℝ) (F_hat : ℝ → ℝ) (t : ℝ) :
    0 ≤ bootCdfVarEst F_rep F_hat t :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `bootQuantileSeAt`. -/
theorem bootQuantileSeAt_nonneg {L : ℕ} (F_rep : Fin L → ℝ → ℝ) (F_hat : ℝ → ℝ) (α : ℝ) :
    0 ≤ bootQuantileSeAt F_rep F_hat α := Real.sqrt_nonneg _

/-- Nonnegativity of `bootQuantileVarEst`. -/
theorem bootQuantileVarEst_nonneg {L : ℕ} (F_rep : Fin L → ℝ → ℝ) (F_hat : ℝ → ℝ) (α z : ℝ) :
    0 ≤ bootQuantileVarEst F_rep F_hat α z := sq_nonneg _

end Quantiles

end Papers.arxiv_2409_14284
