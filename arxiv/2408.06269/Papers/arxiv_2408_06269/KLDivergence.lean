module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou-Faycal, Ibrahim
   Issa, "Testing the Isotropic Cauchy Hypothesis", arXiv:2408.06269 (v1),
   https://arxiv.org/abs/2408.06269, DOI: https://doi.org/10.3390/e26121084. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06269.RadialIntegrals
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import PaperLib.Statistics.Bayesian.MisspecifiedLikelihood
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Density

/-!
# Kullback–Leibler Divergence Between Isotropic Gaussian and Cauchy Laws

This module formalizes the exact finite-$n$ Kullback–Leibler divergence results from Appendix A
(`\label{app:KL}`) of Fahs, Abou-Faycal, and Issa (`arXiv:2408.06269v1`), establishing:

1. Scale invariance of the Kullback–Leibler divergence between `gaussianLaw` and `cauchyLaw`,
   reducing general scale parameters `(σ, γ)` to `(ξ / √2, 1)` with `ξ = xiParam σ γ`.
2. Divergence `D(p_C ‖ p_G) = ⊤` for every `n ≥ 1`.
3. Exact finite formula `\eqref{eq:dpnqn}` for `D(p_G ‖ p_C)` in terms of `klIntegral`.

The asymptotic equivalence `D(p_G ‖ p_C) ~ (1 / 2) * log n` is proved in `KLDivergenceAsymp`.

## Main declarations

* `Papers.«arxiv-2408.06269».klDiv_gaussianLaw_cauchyLaw_eq_scaled`,
  `Papers.«arxiv-2408.06269».klDiv_cauchyLaw_gaussianLaw_eq_scaled`: scale invariance of `klDiv`.
* `Papers.«arxiv-2408.06269».klDiv_cauchyLaw_gaussianLaw_eq_top`: `D(p_C ‖ p_G) = ⊤` for `n ≥ 1`.
* `Papers.«arxiv-2408.06269».klIntegral`, `Papers.«arxiv-2408.06269».klIntegral_integrable`,
  `Papers.«arxiv-2408.06269».integrable_llr_gaussianLaw_cauchyLaw`,
  `Papers.«arxiv-2408.06269».klDiv_gaussianLaw_cauchyLaw_ne_top`,
  `Papers.«arxiv-2408.06269».toReal_klDiv_gaussianLaw_cauchyLaw_eq`: exact `\eqref{eq:dpnqn}`.

## Source correspondence

* `Arxiv.tex`:
  - Appendix A (`\label{app:KL}`), lines 1059–1095, Eq. `\eqref{eq:dpnqn}`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology

open scoped ENNReal

namespace Papers.arxiv_2408_06269

/-! ### Scale invariance of `klDiv` between `gaussianLaw` and `cauchyLaw` -/

/-- Invariance of `InformationTheory.klDiv` under a measurable equivalence. -/
lemma klDiv_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) ?_
  have hle := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable] at hle
  simpa [e.symm_comp_self] using hle

private def invSmulMeasurableEquiv (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) where
  toFun y := γ⁻¹ • y
  invFun y := γ • y
  left_inv y := smul_inv_smul₀ hγ.ne' y
  right_inv y := inv_smul_smul₀ hγ.ne' y
  measurable_toFun := measurable_const_smul γ⁻¹
  measurable_invFun := measurable_const_smul γ

private lemma map_inv_smul_cauchyLaw_div (n : ℕ) {c γ : ℝ} (hc : 0 < c) :
    (cauchyLaw n γ).map (fun y : EuclideanSpace ℝ (Fin n) ↦ c⁻¹ • y) = cauchyLaw n (γ / c) := by
  rw [cauchyLaw_def, cauchyLaw_def]
  have hS : (γ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg γ)
  have hL : (fun y : EuclideanSpace ℝ (Fin n) ↦ c⁻¹ • y) =
      fun y ↦ (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin y + 0 := by ext y i; simp
  rw [hL, TauCeti.Probability.map_affine_multivariateTMeasure 0 hS 1]
  have hm : (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin 0 + 0 = 0 := by simp
  have hcov : c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) *
      (γ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) *
      (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).transpose =
      (γ / c) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one,
      smul_smul]
    congr 1; field_simp [hc.ne']
  rw [hm, hcov]

private lemma klDiv_pair_eq_scaled (n : ℕ) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    InformationTheory.klDiv (gaussianLaw n σ) (cauchyLaw n γ) =
      InformationTheory.klDiv (gaussianLaw n (xiParam σ γ / Real.sqrt 2)) (cauchyLaw n 1) ∧
    InformationTheory.klDiv (cauchyLaw n γ) (gaussianLaw n σ) =
      InformationTheory.klDiv (cauchyLaw n 1) (gaussianLaw n (xiParam σ γ / Real.sqrt 2)) := by
  have := isProbabilityMeasure_gaussianLaw n σ
  have := isProbabilityMeasure_cauchyLaw n hγ
  have := isProbabilityMeasure_gaussianLaw n 1
  have := isProbabilityMeasure_cauchyLaw n (div_pos hγ hσ)
  let e₁ := invSmulMeasurableEquiv n hσ
  let e₂ := invSmulMeasurableEquiv n (div_pos hγ hσ)
  have hxi1 : xiParam σ σ / Real.sqrt 2 = 1 := by
    rw [xiParam_apply]; field_simp [hσ.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
  have hxi2 : xiParam 1 (γ / σ) = xiParam σ γ := by
    rw [xiParam_apply, xiParam_apply]; field_simp [hσ.ne', hγ.ne']
  have hG1 : (gaussianLaw n σ).map e₁ = gaussianLaw n 1 := by
    rw [show (e₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
        fun y ↦ σ⁻¹ • y from rfl, map_inv_smul_gaussianLaw, hxi1]
  have hC1 : (cauchyLaw n γ).map e₁ = cauchyLaw n (γ / σ) :=
    map_inv_smul_cauchyLaw_div n hσ
  have hG2 : (gaussianLaw n 1).map e₂ = gaussianLaw n (xiParam σ γ / Real.sqrt 2) := by
    rw [show (e₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
        fun y ↦ (γ / σ)⁻¹ • y from rfl, map_inv_smul_gaussianLaw, hxi2]
  have hC2 : (cauchyLaw n (γ / σ)).map e₂ = cauchyLaw n 1 :=
    map_inv_smul_cauchyLaw n (div_pos hγ hσ)
  refine ⟨?_, ?_⟩
  · rw [← klDiv_map_equiv (gaussianLaw n σ) (cauchyLaw n γ) e₁, hG1, hC1,
      ← klDiv_map_equiv (gaussianLaw n 1) (cauchyLaw n (γ / σ)) e₂, hG2, hC2]
  · rw [← klDiv_map_equiv (cauchyLaw n γ) (gaussianLaw n σ) e₁, hC1, hG1,
      ← klDiv_map_equiv (cauchyLaw n (γ / σ)) (gaussianLaw n 1) e₂, hC2, hG2]

/-- Scaling invariance of `D(p_G ‖ p_C)`: reducing `(σ, γ)` to `(xiParam σ γ / √2, 1)`. -/
theorem klDiv_gaussianLaw_cauchyLaw_eq_scaled (n : ℕ) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    InformationTheory.klDiv (gaussianLaw n σ) (cauchyLaw n γ) =
      InformationTheory.klDiv (gaussianLaw n (xiParam σ γ / Real.sqrt 2)) (cauchyLaw n 1) :=
  (klDiv_pair_eq_scaled n hσ hγ).1

/-- Scaling invariance of `D(p_C ‖ p_G)`: reducing `(σ, γ)` to `(xiParam σ γ / √2, 1)`. -/
theorem klDiv_cauchyLaw_gaussianLaw_eq_scaled (n : ℕ) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    InformationTheory.klDiv (cauchyLaw n γ) (gaussianLaw n σ) =
      InformationTheory.klDiv (cauchyLaw n 1) (gaussianLaw n (xiParam σ γ / Real.sqrt 2)) :=
  (klDiv_pair_eq_scaled n hσ hγ).2

/-! ### Divergence `D(p_C ‖ p_G) = ⊤` -/

private lemma cauchyPDF_one_const_pos (n : ℕ) :
    0 < Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) := by
  have hgn : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma logLikelihoodRatio_cauchy_gaussian_scaled (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (y : EuclideanSpace ℝ (Fin n)) :
    logLikelihoodRatio (cauchyPDF n 1) (gaussianPDF n (ξ / Real.sqrt 2)) y =
      Real.log (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) *
          (Real.pi ^ ((n : ℝ) / 2) * ξ ^ n)) +
        ‖y‖ ^ 2 / ξ ^ 2 - (((n : ℝ) + 1) / 2) * Real.log (1 + ‖y‖ ^ 2) := by
  have hcC := cauchyPDF_one_const_pos n
  have hcG : 0 < Real.pi ^ ((n : ℝ) / 2) * ξ ^ n := by positivity
  have h1y : 0 < 1 + ‖y‖ ^ 2 := by positivity
  rw [logLikelihoodRatio_apply, cauchyPDF_one_eq, gaussianPDF_scaled_eq n hξ]
  have hdiv :
      (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) *
          (1 + ‖y‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2))) /
        ((Real.pi ^ ((n : ℝ) / 2) * ξ ^ n)⁻¹ * Real.exp (-‖y‖ ^ 2 / ξ ^ 2)) =
      (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) *
          (Real.pi ^ ((n : ℝ) / 2) * ξ ^ n)) *
        (Real.exp (‖y‖ ^ 2 / ξ ^ 2) * (1 + ‖y‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2))) := by
    rw [div_eq_mul_inv, mul_inv, inv_inv, ← Real.exp_neg, neg_div, neg_neg]; ring
  rw [hdiv, Real.log_mul (mul_pos hcC hcG).ne' (by positivity),
    Real.log_mul (Real.exp_ne_zero _) (Real.rpow_pos_of_pos h1y _).ne',
    Real.log_exp, Real.log_rpow h1y]
  ring

private lemma log_one_add_le_linear {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ δ * t + (δ - 1 - Real.log δ) := by
  have h1t : 0 < 1 + t := by linarith
  have hle := Real.log_le_sub_one_of_pos (mul_pos hδ h1t)
  rw [Real.log_mul hδ.ne' h1t.ne'] at hle
  linarith

/-- For every `n ≥ 1` and `σ, γ > 0`, the KL divergence `D(p_C ‖ p_G)` is infinite (`⊤`). -/
theorem klDiv_cauchyLaw_gaussianLaw_eq_top {n : ℕ} (hn : 1 ≤ n) {σ γ : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) :
    InformationTheory.klDiv (cauchyLaw n γ) (gaussianLaw n σ) = ⊤ := by
  have : NeZero n := ⟨by omega⟩
  rw [klDiv_cauchyLaw_gaussianLaw_eq_scaled n hσ hγ]
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  have hσs : 0 < ξ / Real.sqrt 2 := by positivity
  let pC := cauchyPDF n 1
  let pG := gaussianPDF n (ξ / Real.sqrt 2)
  let μC := cauchyLaw n 1
  let μG := gaussianLaw n (ξ / Real.sqrt 2)
  have := isProbabilityMeasure_cauchyLaw n zero_lt_one
  refine InformationTheory.klDiv_of_not_integrable fun h_int ↦ ?_
  have h_ac : μC ≪ volume := by
    dsimp [μC]; rw [cauchyLaw_eq_withDensity n zero_lt_one]
    exact withDensity_absolutelyContinuous volume _
  have hllr_ae : MeasureTheory.llr μC μG =ᵐ[μC] logLikelihoodRatio pC pG := by
    refine h_ac.ae_eq ?_
    dsimp [μC, μG, pC, pG]
    rw [cauchyLaw_eq_withDensity n zero_lt_one, gaussianLaw_eq_withDensity n hσs]
    exact llr_withDensity_ae_eq volume (measurable_cauchyPDF n 1)
      (measurable_gaussianPDF n (ξ / Real.sqrt 2))
      (ae_of_all _ fun y ↦ ⟨cauchyPDF_pos n zero_lt_one y, gaussianPDF_pos n hσs y⟩)
  let c₀ : ℝ := Real.log (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) *
      (Real.pi ^ ((n : ℝ) / 2) * ξ ^ n))
  let δ : ℝ := 1 / (ξ ^ 2 * ((n : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  let C : ℝ := -c₀ + (((n : ℝ) + 1) / 2) * (δ - 1 - Real.log δ)
  have hbound_ae : ∀ᵐ y ∂μC, ‖‖y‖ ^ 2‖ ≤ 2 * ξ ^ 2 * (|MeasureTheory.llr μC μG y| + |C|) := by
    filter_upwards [hllr_ae] with y hy
    rw [hy, Real.norm_of_nonneg (sq_nonneg ‖y‖), logLikelihoodRatio_cauchy_gaussian_scaled n hξ y]
    have hlog := log_one_add_le_linear hδ (sq_nonneg ‖y‖)
    have hlin : (((n : ℝ) + 1) / 2) * Real.log (1 + ‖y‖ ^ 2) ≤
        ‖y‖ ^ 2 / (2 * ξ ^ 2) + (((n : ℝ) + 1) / 2) * (δ - 1 - Real.log δ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ ((n : ℝ) + 1) / 2)
      have hδeq : (((n : ℝ) + 1) / 2) * (δ * ‖y‖ ^ 2) = ‖y‖ ^ 2 / (2 * ξ ^ 2) := by
        dsimp [δ]; field_simp [hξ.ne']
      linarith
    have hhalf : ‖y‖ ^ 2 / ξ ^ 2 - ‖y‖ ^ 2 / (2 * ξ ^ 2) = ‖y‖ ^ 2 / (2 * ξ ^ 2) := by ring
    have hle1 : ‖y‖ ^ 2 / (2 * ξ ^ 2) ≤ c₀ + ‖y‖ ^ 2 / ξ ^ 2 -
        (((n : ℝ) + 1) / 2) * Real.log (1 + ‖y‖ ^ 2) + C := by
      dsimp [c₀, C] at hlin ⊢; linarith [hhalf]
    have hle2 : ‖y‖ ^ 2 ≤ 2 * ξ ^ 2 * (c₀ + ‖y‖ ^ 2 / ξ ^ 2 -
        (((n : ℝ) + 1) / 2) * Real.log (1 + ‖y‖ ^ 2) + C) := by
      calc ‖y‖ ^ 2 = 2 * ξ ^ 2 * (‖y‖ ^ 2 / (2 * ξ ^ 2)) := by field_simp [hξ.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hle1 (by positivity)
    exact hle2.trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_abs_self _) (le_abs_self _)) (by positivity))
  have h_dom_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      2 * ξ ^ 2 * (|MeasureTheory.llr μC μG y| + |C|)) μC :=
    (h_int.abs.add (integrable_const |C|)).const_mul (2 * ξ ^ 2)
  have h_sq_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) μC :=
    h_dom_int.mono'
      (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2).aestronglyMeasurable
      hbound_ae
  have h_vol_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ pC y * ‖y‖ ^ 2) volume := by
    have heq : μC = volume.withDensity (fun y ↦ ENNReal.ofReal (pC y)) :=
      cauchyLaw_eq_withDensity n zero_lt_one
    rw [heq] at h_sq_int
    exact (TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_cauchyPDF n 1).aemeasurable
      (ae_of_all _ fun y ↦ cauchyPDF_nonneg n 1 y)).mp h_sq_int
  have h_fin : (∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (pC y * ‖y‖ ^ 2)) < ⊤ := by
    have h2 := h_vol_int.2
    rw [HasFiniteIntegral] at h2
    have hnorm : (fun y : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (pC y * ‖y‖ ^ 2)) =
        fun y ↦ ‖pC y * ‖y‖ ^ 2‖ₑ := by
      ext y
      rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (cauchyPDF_nonneg n 1 y) (sq_nonneg _))]
    simpa only [hnorm] using h2
  have hmeas_en : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (pC y * ‖y‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_cauchyPDF n 1).mul (by fun_prop))
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas_en] at h_fin
  let cC : ℝ := Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2)
  have hcC_pos : 0 < cC := cauchyPDF_one_const_pos n
  have hinner : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ
          (EuclideanSpace ℝ (Fin n)) - 1)) *
          ENNReal.ofReal (pC (r • (u : EuclideanSpace ℝ (Fin n))) *
            ‖r • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2)) =
        ENNReal.ofReal cC * ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (n + 1) * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2))) := by
    intro u
    have hcongr : EqOn
        (fun r : ℝ ↦ ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1)) *
          ENNReal.ofReal (pC (r • (u : EuclideanSpace ℝ (Fin n))) *
            ‖r • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2))
        (fun r : ℝ ↦ ENNReal.ofReal cC *
          ENNReal.ofReal (r ^ (n + 1) * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)))) (Ioi 0) := by
      intro r hr
      dsimp only
      have hru : ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
      rw [finrank_euclideanSpace_fin, show pC (r • (u : EuclideanSpace ℝ (Fin n))) =
          cauchyPDF n 1 (r • (u : EuclideanSpace ℝ (Fin n))) from rfl,
        cauchyPDF_one_eq, hru, ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
        ← ENNReal.ofReal_mul hcC_pos.le]
      congr 1
      have hpow : r ^ (n - 1) * r ^ 2 = r ^ (n + 1) := by rw [← pow_add]; congr 1; omega
      rw [← hpow]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
    exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (by fun_prop))
  simp_rw [hinner, lintegral_const] at h_fin
  have hlower : ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (n + 1) * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2))) = ⊤ := by
    rw [eq_top_iff]
    let c₀_lb : ℝ := (1 / 2 : ℝ) ^ (((n : ℝ) + 1) / 2)
    have hc0_pos : 0 < c₀_lb := by positivity
    have hmono : ∫⁻ _ in Ioi (1 : ℝ), ENNReal.ofReal c₀_lb ≤
        ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (n + 1) * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2))) := by
      refine (setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_).trans
        (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))
      apply ENNReal.ofReal_le_ofReal
      have hr1 : 1 < r := hr
      have hr_pos : 0 < r := zero_lt_one.trans hr1
      have hrpow_le : (2 * r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) ≤
          (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith)
          (neg_nonpos.mpr (by positivity))
      have hprod : r ^ (n + 1) * (2 * r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) = c₀_lb := by
        rw [Real.mul_rpow zero_le_two (sq_nonneg r), ← Real.rpow_two r,
          ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast r (n + 1)]
        have h12 : (2 : ℝ) ^ (-(((n : ℝ) + 1) / 2)) = c₀_lb := by
          dsimp [c₀_lb]; rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
        have hrexp : r ^ ((n + 1 : ℕ) : ℝ) * r ^ (2 * -(((n : ℝ) + 1) / 2)) = 1 := by
          rw [← Real.rpow_add hr_pos]
          have : ((n + 1 : ℕ) : ℝ) + 2 * -(((n : ℝ) + 1) / 2) = 0 := by push_cast; ring
          rw [this, Real.rpow_zero]
        rw [mul_left_comm, hrexp, mul_one, h12]
      exact hprod.symm.trans_le (mul_le_mul_of_nonneg_left hrpow_le (pow_nonneg hr_pos.le _))
    have htop_const : ∫⁻ _ in Ioi (1 : ℝ), ENNReal.ofReal c₀_lb = ⊤ := by
      rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc0_pos).ne']
    exact htop_const.symm.le.trans hmono
  have hsph : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ ≠ 0 := by
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
    have hgn : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [hlower, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcC_pos).ne', ENNReal.top_mul hsph] at h_fin
  exact h_fin.ne rfl

/-! ### Exact formula `\eqref{eq:dpnqn}` for `D(p_G ‖ p_C)` -/

/-- The integral `I_n(ξ) = Γ(n/2)⁻¹ ∫₀^∞ e^{-r} log(1 + ξ² r) r^{n/2 - 1} dr`
from Eq. `\eqref{eq:integ1}`. -/
def klIntegral (n : ℕ) (ξ : ℝ) : ℝ :=
  (Real.Gamma ((n : ℝ) / 2))⁻¹ *
    ∫ r in Ioi (0 : ℝ), Real.exp (-r) * Real.log (1 + ξ ^ 2 * r) * r ^ ((n : ℝ) / 2 - 1)

/-- Unfolding lemma for `klIntegral`. -/
theorem klIntegral_def (n : ℕ) (ξ : ℝ) :
    klIntegral n ξ =
      (Real.Gamma ((n : ℝ) / 2))⁻¹ *
        ∫ r in Ioi (0 : ℝ), Real.exp (-r) * Real.log (1 + ξ ^ 2 * r) * r ^ ((n : ℝ) / 2 - 1) := by
  rfl

private lemma rpow_add_half_sub_one {r k : ℝ} (n : ℕ) (hr : 0 < r) :
    r ^ k * r ^ ((n : ℝ) / 2 - 1) = r ^ (((n : ℝ) / 2 + k) - 1) := by
  rw [← Real.rpow_add hr]
  congr 1; ring

private lemma rpow_one_add_half_sub_one {r : ℝ} (n : ℕ) (hr : 0 < r) :
    r * r ^ ((n : ℝ) / 2 - 1) = r ^ (((n : ℝ) / 2 + 1) - 1) := by
  simpa only [Real.rpow_one] using rpow_add_half_sub_one (k := 1) n hr

/-- Integrability of the `klIntegral` integrand on `(0, ∞)` for `n ≥ 1`. -/
theorem klIntegral_integrable {n : ℕ} (hn : 1 ≤ n) (ξ : ℝ) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-r) * Real.log (1 + ξ ^ 2 * r) * r ^ ((n : ℝ) / 2 - 1))
      (Ioi 0) volume := by
  have hgam : IntegrableOn (fun r : ℝ ↦ Real.exp (-r) * r ^ (((n : ℝ) / 2 + 1) - 1))
      (Ioi 0) volume := Real.GammaIntegral_convergent (by positivity)
  refine (hgam.const_mul (ξ ^ 2)).mono'
    (by fun_prop : Measurable fun r : ℝ ↦
      Real.exp (-r) * Real.log (1 + ξ ^ 2 * r) * r ^ ((n : ℝ) / 2 - 1)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr_pos : 0 < r := hr
  have hlog_nn : 0 ≤ Real.log (1 + ξ ^ 2 * r) :=
    Real.log_nonneg (by nlinarith [sq_nonneg ξ, hr_pos.le])
  have hlog_le : Real.log (1 + ξ ^ 2 * r) ≤ ξ ^ 2 * r := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ξ ^ 2 * r); linarith
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hlog_nn)
    (Real.rpow_nonneg hr_pos.le _))]
  calc Real.exp (-r) * Real.log (1 + ξ ^ 2 * r) * r ^ ((n : ℝ) / 2 - 1)
      ≤ Real.exp (-r) * (ξ ^ 2 * r) * r ^ ((n : ℝ) / 2 - 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog_le (Real.exp_nonneg _))
          (Real.rpow_nonneg hr_pos.le _)
    _ = ξ ^ 2 * (Real.exp (-r) * r ^ (((n : ℝ) / 2 + 1) - 1)) := by
        rw [← rpow_one_add_half_sub_one n hr_pos]; ring

private lemma integrable_and_integral_gaussianLaw_scaled_comp_norm_sq {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : 0 < ξ) (g : ℝ → ℝ) (hg_meas : Measurable g)
    (hg_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * g t * t ^ ((n : ℝ) / 2 - 1))
      (Ioi 0) volume) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ g (‖y‖ ^ 2 / ξ ^ 2))
      (gaussianLaw n (ξ / Real.sqrt 2)) ∧
      ∫ y : EuclideanSpace ℝ (Fin n), g (‖y‖ ^ 2 / ξ ^ 2)
          ∂(gaussianLaw n (ξ / Real.sqrt 2)) =
        (Real.Gamma ((n : ℝ) / 2))⁻¹ *
          ∫ t in Ioi (0 : ℝ), Real.exp (-t) * g t * t ^ ((n : ℝ) / 2 - 1) := by
  have hσs : 0 < ξ / Real.sqrt 2 := by positivity
  let pG := gaussianPDF n (ξ / Real.sqrt 2)
  have hpG_eq : ∀ y, pG y = (Real.pi ^ ((n : ℝ) / 2) * ξ ^ n)⁻¹ * Real.exp (-‖y‖ ^ 2 / ξ ^ 2) :=
    gaussianPDF_scaled_eq n hξ
  have hpow_u : ∀ {u : ℝ}, 0 < u →
      u ^ ((2 : ℝ) - 1) * (u ^ 2) ^ ((n : ℝ) / 2 - 1) = u ^ (n - 1) := fun {u} hu ↦ by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le, ← Real.rpow_add hu]
    have hexp : (2 : ℝ) - 1 + 2 * ((n : ℝ) / 2 - 1) = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_pred hn]; ring
    rw [Nat.cast_ofNat, hexp, Real.rpow_natCast]
  have h_rpow_eq : EqOn
      (fun u : ℝ ↦ (|(2 : ℝ)| * u ^ ((2 : ℝ) - 1)) •
        (Real.exp (-u ^ (2 : ℝ)) * g (u ^ (2 : ℝ)) * (u ^ (2 : ℝ)) ^ ((n : ℝ) / 2 - 1)))
      (fun u : ℝ ↦ 2 * (u ^ (n - 1) * Real.exp (-u ^ 2) * g (u ^ 2))) (Ioi 0) := by
    intro u hu; dsimp only
    simp only [smul_eq_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), Real.rpow_two]
    calc 2 * u ^ ((2 : ℝ) - 1) * (Real.exp (-u ^ 2) * g (u ^ 2) * (u ^ 2) ^ ((n : ℝ) / 2 - 1))
        = 2 * ((u ^ ((2 : ℝ) - 1) * (u ^ 2) ^ ((n : ℝ) / 2 - 1)) *
            Real.exp (-u ^ 2) * g (u ^ 2)) := by ring
      _ = 2 * (u ^ (n - 1) * Real.exp (-u ^ 2) * g (u ^ 2)) := by rw [hpow_u hu]
  have hint_u : IntegrableOn
      (fun u : ℝ ↦ u ^ (n - 1) * Real.exp (-u ^ 2) * g (u ^ 2)) (Ioi 0) volume := by
    have h_rpow := (integrableOn_Ioi_comp_rpow_iff
      (fun t : ℝ ↦ Real.exp (-t) * g t * t ^ ((n : ℝ) / 2 - 1))
      (by norm_num : (2 : ℝ) ≠ 0)).mpr hg_int
    have h2 : IntegrableOn (fun u : ℝ ↦ 2 * (u ^ (n - 1) * Real.exp (-u ^ 2) * g (u ^ 2)))
        (Ioi 0) volume := h_rpow.congr_fun h_rpow_eq measurableSet_Ioi
    exact IntegrableOn.congr_fun (h2.const_mul (2 : ℝ)⁻¹)
      (fun u _ ↦ by ring) measurableSet_Ioi
  have hint_r : IntegrableOn
      (fun r : ℝ ↦ r ^ (n - 1) * ((Real.pi ^ ((n : ℝ) / 2) * ξ ^ n)⁻¹ *
        Real.exp (-r ^ 2 / ξ ^ 2) * g (r ^ 2 / ξ ^ 2))) (Ioi 0) volume := by
    have h_comp := (integrableOn_Ioi_comp_mul_right_iff
      (fun u : ℝ ↦ u ^ (n - 1) * Real.exp (-u ^ 2) * g (u ^ 2)) 0 (inv_pos.mpr hξ)).mpr
      (by simpa [zero_mul] using hint_u)
    have h_eq : EqOn
        (fun r : ℝ ↦ ((Real.pi ^ ((n : ℝ) / 2) * ξ ^ n)⁻¹ * ξ ^ (n - 1)) *
          ((r * ξ⁻¹) ^ (n - 1) * Real.exp (-(r * ξ⁻¹) ^ 2) * g ((r * ξ⁻¹) ^ 2)))
        (fun r : ℝ ↦ r ^ (n - 1) * ((Real.pi ^ ((n : ℝ) / 2) * ξ ^ n)⁻¹ *
          Real.exp (-r ^ 2 / ξ ^ 2) * g (r ^ 2 / ξ ^ 2))) (Ioi 0) := by
      intro r _; dsimp only
      have h1 : ξ ^ (n - 1) * (r * ξ⁻¹) ^ (n - 1) = r ^ (n - 1) := by
        rw [mul_pow, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hξ.ne', one_pow, mul_one]
      have h2 : (r * ξ⁻¹) ^ 2 = r ^ 2 / ξ ^ 2 := by rw [mul_pow, inv_pow, div_eq_mul_inv]
      rw [h2, show -(r ^ 2 / ξ ^ 2) = -r ^ 2 / ξ ^ 2 by ring]
      calc ((Real.pi ^ ((n : ℝ) / 2) * ξ ^ n)⁻¹ * ξ ^ (n - 1)) *
            ((r * ξ⁻¹) ^ (n - 1) * Real.exp (-r ^ 2 / ξ ^ 2) * g (r ^ 2 / ξ ^ 2))
          = (ξ ^ (n - 1) * (r * ξ⁻¹) ^ (n - 1)) * ((Real.pi ^ ((n : ℝ) / 2) * ξ ^ n)⁻¹ *
              Real.exp (-r ^ 2 / ξ ^ 2) * g (r ^ 2 / ξ ^ 2)) := by ring
        _ = _ := by rw [h1]
    exact IntegrableOn.congr_fun
      (h_comp.const_mul ((Real.pi ^ ((n : ℝ) / 2) * ξ ^ n)⁻¹ * ξ ^ (n - 1))) h_eq measurableSet_Ioi
  have hf_meas : Measurable (fun r : ℝ ↦ (Real.pi ^ ((n : ℝ) / 2) * ξ ^ n)⁻¹ *
      Real.exp (-r ^ 2 / ξ ^ 2) * g (r ^ 2 / ξ ^ 2)) := by fun_prop
  have hrad := integral_radial_euclideanSpace hn hf_meas hint_r
  have heq_y : (fun y : EuclideanSpace ℝ (Fin n) ↦
      (Real.pi ^ ((n : ℝ) / 2) * ξ ^ n)⁻¹ * Real.exp (-‖y‖ ^ 2 / ξ ^ 2) *
        g (‖y‖ ^ 2 / ξ ^ 2)) = fun y ↦ pG y * g (‖y‖ ^ 2 / ξ ^ 2) := by
    ext y; rw [hpG_eq y]
  have hint_vol : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      pG y * g (‖y‖ ^ 2 / ξ ^ 2)) volume := by simpa only [heq_y] using hrad.1
  have hdens := gaussianLaw_eq_withDensity n hσs
  have hint_law : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ g (‖y‖ ^ 2 / ξ ^ 2))
      (gaussianLaw n (ξ / Real.sqrt 2)) := by
    rw [hdens]
    exact (TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_gaussianPDF n (ξ / Real.sqrt 2)).aemeasurable
      (ae_of_all _ fun y ↦ gaussianPDF_nonneg n (ξ / Real.sqrt 2) y)).mpr hint_vol
  refine ⟨hint_law, ?_⟩
  rw [hdens, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_gaussianPDF n (ξ / Real.sqrt 2)).aemeasurable
    (ae_of_all _ fun y ↦ gaussianPDF_nonneg n (ξ / Real.sqrt 2) y)]
  change ∫ y : EuclideanSpace ℝ (Fin n), pG y * g (‖y‖ ^ 2 / ξ ^ 2) = _
  rw [← heq_y, hrad.2]
  have h_r_eq : ∫ r in Ioi (0 : ℝ),
      r ^ (n - 1) * ((Real.pi ^ ((n : ℝ) / 2) * ξ ^ n)⁻¹ * Real.exp (-r ^ 2 / ξ ^ 2) *
        g (r ^ 2 / ξ ^ 2)) =
      (Real.pi ^ ((n : ℝ) / 2) * ξ ^ n)⁻¹ *
        ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-r ^ 2 / ξ ^ 2) * g (r ^ 2 / ξ ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring
  have h_scale : ∫ r in Ioi (0 : ℝ),
      r ^ (n - 1) * Real.exp (-r ^ 2 / ξ ^ 2) * g (r ^ 2 / ξ ^ 2) =
      ξ ^ n * ∫ u in Ioi (0 : ℝ), u ^ (n - 1) * Real.exp (-u ^ 2) * g (u ^ 2) := by
    have hcomp := integral_comp_mul_left_Ioi
      (fun r : ℝ ↦ r ^ (n - 1) * Real.exp (-r ^ 2 / ξ ^ 2) * g (r ^ 2 / ξ ^ 2)) 0 hξ
    rw [mul_zero, smul_eq_mul] at hcomp
    have hleft : ∫ u in Ioi (0 : ℝ),
        (ξ * u) ^ (n - 1) * Real.exp (-(ξ * u) ^ 2 / ξ ^ 2) * g ((ξ * u) ^ 2 / ξ ^ 2) =
        ξ ^ (n - 1) * ∫ u in Ioi (0 : ℝ), u ^ (n - 1) * Real.exp (-u ^ 2) * g (u ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [show (ξ * u) ^ 2 / ξ ^ 2 = u ^ 2 by field_simp [hξ.ne'],
        show -(ξ * u) ^ 2 / ξ ^ 2 = -u ^ 2 by field_simp [hξ.ne'], mul_pow]; ring
    have hpow_n : ξ * ξ ^ (n - 1) = ξ ^ n := by
      have : n = 1 + (n - 1) := by omega
      conv_rhs => rw [this, pow_add, pow_one]
    rw [hleft] at hcomp
    rw [← hpow_n, mul_assoc, hcomp, ← mul_assoc, mul_inv_cancel₀ hξ.ne', one_mul]
  have h_rpow : 2 * ∫ u in Ioi (0 : ℝ), u ^ (n - 1) * Real.exp (-u ^ 2) * g (u ^ 2) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * g t * t ^ ((n : ℝ) / 2 - 1) := by
    have hcomp := integral_comp_rpow_Ioi_of_pos
      (g := fun t : ℝ ↦ Real.exp (-t) * g t * t ^ ((n : ℝ) / 2 - 1)) zero_lt_two
    rw [← hcomp, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    simpa only [abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] using (h_rpow_eq hu).symm
  have hpi : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := by positivity
  rw [h_r_eq, h_scale, ← h_rpow]
  field_simp [hpi, hξ.ne']

private lemma logLikelihoodRatio_gaussian_cauchy_scaled (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (y : EuclideanSpace ℝ (Fin n)) :
    logLikelihoodRatio (gaussianPDF n (ξ / Real.sqrt 2)) (cauchyPDF n 1) y =
      -((n : ℝ) / 2) * Real.log (Real.pi * ξ ^ 2) -
        Real.log (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2)) -
        ‖y‖ ^ 2 / ξ ^ 2 + (((n : ℝ) + 1) / 2) * Real.log (1 + ‖y‖ ^ 2) := by
  have h_inv := logLikelihoodRatio_cauchy_gaussian_scaled n hξ y
  have h_neg : logLikelihoodRatio (gaussianPDF n (ξ / Real.sqrt 2)) (cauchyPDF n 1) y =
      -logLikelihoodRatio (cauchyPDF n 1) (gaussianPDF n (ξ / Real.sqrt 2)) y := by
    simp only [logLikelihoodRatio_apply, ← Real.log_inv, inv_div]
  have hcC := cauchyPDF_one_const_pos n
  have hpi : 0 < Real.pi ^ ((n : ℝ) / 2) * ξ ^ n := by positivity
  have hlog : Real.log (Real.pi ^ ((n : ℝ) / 2) * ξ ^ n) =
      ((n : ℝ) / 2) * Real.log (Real.pi * ξ ^ 2) := by
    have heq : Real.pi ^ ((n : ℝ) / 2) * ξ ^ n = (Real.pi * ξ ^ 2) ^ ((n : ℝ) / 2) := by
      rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg ξ), ← Real.rpow_natCast ξ 2,
        ← Real.rpow_mul hξ.le, ← Real.rpow_natCast ξ n]
      congr 2; ring
    rw [heq, Real.log_rpow (by positivity)]
  rw [h_neg, h_inv, Real.log_mul hcC.ne' hpi.ne', hlog]
  ring

private lemma klDiv_gaussianLaw_cauchyLaw_scaled_aux {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : 0 < ξ) :
    InformationTheory.klDiv (gaussianLaw n (ξ / Real.sqrt 2)) (cauchyLaw n 1) ≠ ⊤ ∧
      (InformationTheory.klDiv (gaussianLaw n (ξ / Real.sqrt 2)) (cauchyLaw n 1)).toReal =
        -(n : ℝ) / 2 * Real.log (Real.pi * Real.exp 1 * ξ ^ 2) -
          Real.log (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2)) +
          ((n : ℝ) + 1) / 2 * klIntegral n ξ := by
  have hσs : 0 < ξ / Real.sqrt 2 := by positivity
  let μ := gaussianLaw n (ξ / Real.sqrt 2)
  let ν := cauchyLaw n 1
  have := isProbabilityMeasure_gaussianLaw n (ξ / Real.sqrt 2)
  have := isProbabilityMeasure_cauchyLaw n zero_lt_one
  have h_ac : μ ≪ ν := by
    dsimp [μ, ν]
    rw [gaussianLaw_eq_withDensity n hσs, cauchyLaw_eq_withDensity n zero_lt_one]
    exact (withDensity_absolutelyContinuous volume _).trans
      (withDensity_absolutelyContinuous' (measurable_cauchyPDF n 1).ennreal_ofReal.aemeasurable
        (ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.mpr (cauchyPDF_pos n zero_lt_one y)).ne'))
  have h_ac_vol : μ ≪ volume := by
    dsimp [μ]; rw [gaussianLaw_eq_withDensity n hσs]
    exact withDensity_absolutelyContinuous volume _
  have hllr_ae : MeasureTheory.llr μ ν =ᵐ[μ]
      logLikelihoodRatio (gaussianPDF n (ξ / Real.sqrt 2)) (cauchyPDF n 1) := by
    refine h_ac_vol.ae_eq ?_
    dsimp [μ, ν]
    rw [gaussianLaw_eq_withDensity n hσs, cauchyLaw_eq_withDensity n zero_lt_one]
    exact llr_withDensity_ae_eq volume (measurable_gaussianPDF n (ξ / Real.sqrt 2))
      (measurable_cauchyPDF n 1)
      (ae_of_all _ fun y ↦ ⟨gaussianPDF_pos n hσs y, cauchyPDF_pos n zero_lt_one y⟩)
  have h_id_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t * t ^ ((n : ℝ) / 2 - 1))
      (Ioi 0) volume :=
    (Real.GammaIntegral_convergent (by positivity : 0 < (n : ℝ) / 2 + 1)).congr_fun
      (fun t ht ↦ by dsimp only; rw [← rpow_one_add_half_sub_one n ht]; ring) measurableSet_Ioi
  have h_t := integrable_and_integral_gaussianLaw_scaled_comp_norm_sq hn hξ
    (fun t : ℝ ↦ t) measurable_id h_id_int
  have h_log := integrable_and_integral_gaussianLaw_scaled_comp_norm_sq hn hξ
    (fun t : ℝ ↦ Real.log (1 + ξ ^ 2 * t)) (by fun_prop) (klIntegral_integrable hn ξ)
  have h_log_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log (1 + ξ ^ 2 * (‖y‖ ^ 2 / ξ ^ 2))) =
      fun y ↦ Real.log (1 + ‖y‖ ^ 2) := by
    ext y; congr 1; field_simp [hξ.ne']
  rw [h_log_eq] at h_log
  let c₀ : ℝ := -((n : ℝ) / 2) * Real.log (Real.pi * ξ ^ 2) -
      Real.log (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2))
  have h_llr_eq : logLikelihoodRatio (gaussianPDF n (ξ / Real.sqrt 2)) (cauchyPDF n 1) =
      fun y ↦ c₀ - ‖y‖ ^ 2 / ξ ^ 2 + (((n : ℝ) + 1) / 2) * Real.log (1 + ‖y‖ ^ 2) := by
    ext y; exact logLikelihoodRatio_gaussian_cauchy_scaled n hξ y
  have hc₀_sub : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ c₀ - ‖y‖ ^ 2 / ξ ^ 2) μ :=
    (integrable_const c₀).sub h_t.1
  have hlog_mul : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (((n : ℝ) + 1) / 2) * Real.log (1 + ‖y‖ ^ 2)) μ := h_log.1.const_mul _
  have h_int_rhs : Integrable
      (fun y ↦ c₀ - ‖y‖ ^ 2 / ξ ^ 2 + (((n : ℝ) + 1) / 2) * Real.log (1 + ‖y‖ ^ 2)) μ :=
    hc₀_sub.add hlog_mul
  have h_int_llr : Integrable (MeasureTheory.llr μ ν) μ :=
    h_int_rhs.congr (by filter_upwards [hllr_ae] with y hy; rw [hy, h_llr_eq])
  refine ⟨InformationTheory.klDiv_ne_top h_ac h_int_llr, ?_⟩
  rw [InformationTheory.toReal_klDiv_of_measure_eq h_ac (by simp [μ, ν]),
    integral_congr_ae hllr_ae, h_llr_eq, integral_add hc₀_sub hlog_mul,
    integral_sub (integrable_const c₀) h_t.1, integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul, h_t.2, h_log.2]
  have h_gamma_t : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t * t ^ ((n : ℝ) / 2 - 1) =
      ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) := by
    rw [← Real.Gamma_add_one (by positivity : (n : ℝ) / 2 ≠ 0),
      Real.Gamma_eq_integral (by positivity : 0 < (n : ℝ) / 2 + 1)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [← rpow_one_add_half_sub_one n ht]; ring
  have hgn : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [h_gamma_t, show (Real.Gamma ((n : ℝ) / 2))⁻¹ * (((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)) =
      (n : ℝ) / 2 by field_simp [hgn], ← klIntegral_def]
  have hlog_pi : Real.log (Real.pi * Real.exp 1 * ξ ^ 2) =
      Real.log (Real.pi * ξ ^ 2) + 1 := by
    rw [show Real.pi * Real.exp 1 * ξ ^ 2 = (Real.pi * ξ ^ 2) * Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  dsimp [c₀]; rw [hlog_pi]; ring

/-- For `n ≥ 1` and `σ, γ > 0`, the KL divergence `D(p_G ‖ p_C)` is finite. -/
theorem klDiv_gaussianLaw_cauchyLaw_ne_top {n : ℕ} (hn : 1 ≤ n) {σ γ : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) :
    InformationTheory.klDiv (gaussianLaw n σ) (cauchyLaw n γ) ≠ ⊤ := by
  rw [klDiv_gaussianLaw_cauchyLaw_eq_scaled n hσ hγ]
  exact (klDiv_gaussianLaw_cauchyLaw_scaled_aux hn (xiParam_pos hσ hγ)).1

/-- For `n ≥ 1` and `σ, γ > 0`, `llr (gaussianLaw n σ) (cauchyLaw n γ)` is integrable under
`gaussianLaw n σ`. -/
theorem integrable_llr_gaussianLaw_cauchyLaw {n : ℕ} (hn : 1 ≤ n) {σ γ : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) :
    Integrable (MeasureTheory.llr (gaussianLaw n σ) (cauchyLaw n γ)) (gaussianLaw n σ) :=
  (InformationTheory.klDiv_ne_top_iff.mp (klDiv_gaussianLaw_cauchyLaw_ne_top hn hσ hγ)).2

/-- Exact formula `\eqref{eq:dpnqn}` for `D(p_G ‖ p_C)` (`n ≥ 1`, `σ, γ > 0`). -/
theorem toReal_klDiv_gaussianLaw_cauchyLaw_eq {n : ℕ} (hn : 1 ≤ n) {σ γ : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) :
    (InformationTheory.klDiv (gaussianLaw n σ) (cauchyLaw n γ)).toReal =
      -(n : ℝ) / 2 * Real.log (Real.pi * Real.exp 1 * (xiParam σ γ) ^ 2) -
        Real.log (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2)) +
        ((n : ℝ) + 1) / 2 * klIntegral n (xiParam σ γ) := by
  rw [klDiv_gaussianLaw_cauchyLaw_eq_scaled n hσ hγ]
  exact (klDiv_gaussianLaw_cauchyLaw_scaled_aux hn (xiParam_pos hσ hγ)).2

end Papers.arxiv_2408_06269
