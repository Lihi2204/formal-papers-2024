module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reihaneh Malekian, Hao Xing, Arian Maleki,
   "Is Speckle Noise More Challenging to Mitigate Than Additive Noise?", arXiv:2409.16585,
   https://arxiv.org/abs/2409.16585, DOI: https://doi.org/10.1109/tit.2025.3578430. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.LocalPolynomial
public import Papers.arxiv_2409_16585.Model

import Mathlib.MeasureTheory.Integral.Layercake
import Papers.arxiv_2409_16585.BumpAndHypotheses
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Speckle $L^\infty$ Minimax Risk Upper Bound via Local Polynomial Estimation

Formalizes `\label{lem:proof:subexp}` (`L1445–1447`), the clamped square-root transfer
(`L1556`), score discretization, filtered Bernstein concentration, layer-cake tail integration,
and the $L^\infty([0, 1])$ local-polynomial minimax upper bound of `\label{l_infty}` (`L294–300`,
`L1336–1560`) from `arXiv:2409.16585`
(`ex_article_ReviewPhase2.tex`).

## Main declarations

* Sub-exponential bounds & normalized residuals:
  `speckle_subexp_three_terms`, `speckle_subexp_terms_of_boundedHolder`,
  `speckleNormalizedResidual`, `speckleNormalizedResidual_def`,
  `speckleNormalizedResidual_apply`, `measurable_speckleNormalizedResidual`,
  `iIndepFun_speckleNormalizedResidual`, `hasSubexponentialMGF_speckleNormalizedResidual`,
  `integral_speckleNormalizedResidual`, `integral_abs_speckleNormalizedResidual_le`.
* Square-root transfer & LPE estimators: `abs_sqrt_max_zero_sub_le`,
  `speckleSqEstimator`, `speckleSqEstimator_def`, `speckleSqEstimator_apply`,
  `measurable_speckleSqEstimator`, `speckleLpeEstimatorLInf`, `speckleLpeEstimatorLInf_def`,
  `speckleLpeEstimatorLInf_apply`, `measurable_speckleLpeEstimatorLInf`,
  `speckleSqEstimator_sub_sq_eq`, `exists_speckleSqBias_bound`.
* Discretization, Bernstein tail & expectation: `speckleScoreSup_tail_le`,
  `exists_integral_speckleScoreSup_le`, `exists_lInfRiskOnUnit_speckleLpeEstimatorLInf_le`.
* Bandwidth choice & `l_infty` upper bound: `speckleBandwidthLInf`,
  `speckleBandwidthLInf_def`, `speckleBandwidthLInf_apply`, `speckleBandwidthLInf_pos`,
  `speckleMinimaxRiskLInf_upper_nonasymptotic`,
  `speckleMinimaxRiskLInf_toReal_upper_nonasymptotic`,
  `speckleMinimaxRiskLInf_upper_of_le_rpow`, `speckleMinimaxRiskLInf_upper_of_isLittleO`,
  `speckleMinimaxRiskLInf_le_ofReal_of_isLittleO`, `speckleUpperLInfty_nonvacuity_witness`.

## Source correspondence & errata

`ex_article_ReviewPhase2.tex`: `\label{lem:proof:subexp}`
(`L1445–1447`), `L1336–1560`, and the upper bound of `\label{l_infty}` (`L294–300`).
Repairs the source discrepancies documented in `Counterexamples.lean`: `+ h_n ^ β` in place of
`h_n ^ (-β)` (`L1549`), the factor `2` in Bernstein concentration (`L404`, `L1453`), and the
missing factor `2` in the square-root exponential tail integral (`L1526`), avoided here via split
linear exponential bounds, together with nonnegative clamping `max 0` in the `L1556` square-root
transfer. Uses `M = n ^ 4` in score discretization so discretization error decays unconditionally
for all `β > 0`. Note that the upper bound holds without `h_low < 1`, `η < 1`, or `0 ≤ σ n`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_16585

/-! ### 1. Sub-Exponential Norm Bounds (`lem:proof:subexp`) and Normalized Residuals -/
section SubexpAndResiduals

private lemma gaussianReal_psi2_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X P ≠ ⊤ ∧
      orliczPsiNorm 2 X P ≤ 2 * Real.sqrt (v : ℝ) := by
  have he := eLuxemburgNorm_expPowerYoung_two_le_of_hasLaw_gaussianReal hX
  refine ⟨(he.trans_lt ENNReal.ofReal_lt_top).ne, ?_⟩
  rw [orliczPsiNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma eLuxemburgNorm_expPowerYoung_one_sq_sub_mean_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal 0 v) P) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ Z ω ^ 2 - (v : ℝ)) P ≠ ⊤ ∧
      orliczPsiNorm 1 (fun ω ↦ Z ω ^ 2 - (v : ℝ)) P ≤ 12 * (v : ℝ) := by
  obtain ⟨hZ2_fin, hZ2_norm⟩ := gaussianReal_psi2_le hZ
  have hZsq_meas : AEStronglyMeasurable (fun ω ↦ Z ω ^ 2) P :=
    hZ.aemeasurable.aestronglyMeasurable.pow 2
  have hZsq_fin : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ Z ω ^ 2) P ≠ ⊤ := by
    rw [eLuxemburgNorm_expPowerYoung_one_sq]; exact ENNReal.pow_ne_top hZ2_fin
  have hZsq_norm : orliczPsiNorm 1 (fun ω ↦ Z ω ^ 2) P ≤ 4 * (v : ℝ) := by
    rw [orliczPsiNorm_one_sq_eq]
    have hsq := pow_le_pow_left₀ (orliczPsiNorm_nonneg 2 Z P) hZ2_norm 2
    rwa [mul_pow, Real.sq_sqrt v.coe_nonneg, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
  have hZsq_int : ∫ ω, Z ω ^ 2 ∂P = (v : ℝ) := by
    have hm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (P.map Z) :=
      (measurable_id.pow_const 2).aestronglyMeasurable
    calc ∫ ω, Z ω ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂(P.map Z) := (integral_map hZ.aemeasurable hm).symm
      _ = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v := by rw [hZ.map_eq]
      _ = (v : ℝ) := by simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v
  have hsub_fin :
      MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ Z ω ^ 2 - (v : ℝ)) P ≠ ⊤ := by
    have he := eLuxemburgNorm_expPowerYoung_one_sub_integral_le hZsq_meas hZsq_fin
    rw [hZsq_int] at he
    exact (he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZsq_fin.lt_top)).ne
  have hsub_norm : orliczPsiNorm 1 (fun ω ↦ Z ω ^ 2 - (v : ℝ)) P ≤ 12 * (v : ℝ) := by
    have hn := (orliczPsiNorm_one_sub_integral_le hZsq_meas hZsq_fin).2.2
    rw [hZsq_int] at hn
    exact hn.trans ((mul_le_mul_of_nonneg_left hZsq_norm (by norm_num)).trans_eq (by ring))
  exact ⟨hsub_fin, hsub_norm⟩

/-- **Sub-exponential norm bound** for standard Gaussians `ξ, τ ~ N(0, 1)`
and any scalar `c` with `|c| ≤ 1`: `c^2 * (ξ^2 - 1)`, `τ^2 - 1`, and `c * ξ * τ` all have
finite `expPowerYoung 1` Luxemburg norm and `orliczPsiNorm 1` at most `12`. -/
theorem speckle_subexp_three_terms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ τ : Ω → ℝ}
    (hξ : HasLaw ξ (gaussianReal 0 1) P) (hτ : HasLaw τ (gaussianReal 0 1) P)
    {c : ℝ} (hc : |c| ≤ 1) :
    (MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ c ^ 2 * (ξ ω ^ 2 - 1)) P ≠ ⊤ ∧
        orliczPsiNorm 1 (fun ω ↦ c ^ 2 * (ξ ω ^ 2 - 1)) P ≤ 12) ∧
      (MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ τ ω ^ 2 - 1) P ≠ ⊤ ∧
        orliczPsiNorm 1 (fun ω ↦ τ ω ^ 2 - 1) P ≤ 12) ∧
      MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ c * ξ ω * τ ω) P ≠ ⊤ ∧
      orliczPsiNorm 1 (fun ω ↦ c * ξ ω * τ ω) P ≤ 12 := by
  obtain ⟨hξ_fin, hξ_sq_raw⟩ := eLuxemburgNorm_expPowerYoung_one_sq_sub_mean_le hξ
  obtain ⟨hτ_fin, hτ_sq_raw⟩ := eLuxemburgNorm_expPowerYoung_one_sq_sub_mean_le hτ
  have hξ_fin' : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ ξ ω ^ 2 - 1) P ≠ ⊤ := by
    simpa using hξ_fin
  have hτ_fin' : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ τ ω ^ 2 - 1) P ≠ ⊤ := by
    simpa using hτ_fin
  have hξ_sq : orliczPsiNorm 1 (fun ω ↦ ξ ω ^ 2 - 1) P ≤ 12 := by simpa using hξ_sq_raw
  have hτ_sq : orliczPsiNorm 1 (fun ω ↦ τ ω ^ 2 - 1) P ≤ 12 := by simpa using hτ_sq_raw
  have hc_sq : c ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg c) hc 2).trans_eq (one_pow 2)
  have hsm1 : (fun ω ↦ c ^ 2 * (ξ ω ^ 2 - 1)) = (c ^ 2) • fun ω ↦ ξ ω ^ 2 - 1 := rfl
  have h1_fin :
      MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ c ^ 2 * (ξ ω ^ 2 - 1)) P ≠ ⊤ := by
    rw [hsm1, MeasureTheory.eLuxemburgNorm_const_smul (isYoungFunction_expPowerYoung le_rfl)]
    exact ENNReal.mul_ne_top eNorm_ne_top hξ_fin'
  have h1 : orliczPsiNorm 1 (fun ω ↦ c ^ 2 * (ξ ω ^ 2 - 1)) P ≤ 12 := by
    rw [hsm1, orliczPsiNorm_const_smul zero_lt_one, abs_of_nonneg (sq_nonneg c)]
    exact (mul_le_mul hc_sq hξ_sq (orliczPsiNorm_nonneg 1 _ P) zero_le_one).trans_eq (one_mul 12)
  obtain ⟨hξ2_fin, hξ2_norm⟩ := gaussianReal_psi2_le hξ
  obtain ⟨hτ2_fin, hτ2_norm⟩ := gaussianReal_psi2_le hτ
  rw [NNReal.coe_one, Real.sqrt_one, mul_one] at hξ2_norm hτ2_norm
  obtain ⟨hmul_fin, hmul_le⟩ := orliczPsiNorm_one_mul_le_of_finite
    hξ.aemeasurable.aestronglyMeasurable hτ.aemeasurable.aestronglyMeasurable hξ2_fin hτ2_fin
  have hmul_norm : orliczPsiNorm 1 (fun ω ↦ ξ ω * τ ω) P ≤ 4 :=
    hmul_le.trans ((mul_le_mul hξ2_norm hτ2_norm (orliczPsiNorm_nonneg 2 τ P) zero_le_two).trans_eq
      (by norm_num))
  have hsm3 : (fun ω ↦ c * ξ ω * τ ω) = c • fun ω ↦ ξ ω * τ ω := by ext ω; simp [mul_assoc]
  have h3_fin :
      MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ c * ξ ω * τ ω) P ≠ ⊤ := by
    rw [hsm3, MeasureTheory.eLuxemburgNorm_const_smul (isYoungFunction_expPowerYoung le_rfl)]
    exact ENNReal.mul_ne_top eNorm_ne_top hmul_fin
  have h3 : orliczPsiNorm 1 (fun ω ↦ c * ξ ω * τ ω) P ≤ 12 := by
    rw [hsm3, orliczPsiNorm_const_smul zero_lt_one]
    exact (mul_le_mul hc (hmul_norm.trans (by norm_num : (4 : ℝ) ≤ 12))
      (orliczPsiNorm_nonneg 1 _ P) zero_le_one).trans_eq (one_mul 12)
  exact ⟨⟨h1_fin, h1⟩, ⟨hτ_fin', hτ_sq⟩, h3_fin, h3⟩

/-- **Sub-exponential norm bound** formulated directly for
`f ∈ boundedHolderClass h_low β L` (`0 < h_low`), `0 < σ`, `ξ ~ N(0, 1)`, and `τ ~ N(0, σ^2)`. -/
theorem speckle_subexp_terms_of_boundedHolder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {σ h_low β L : ℝ} (hh₀ : 0 < h_low)
    (hσ : 0 < σ) {f : ℝ → ℝ} (hf : f ∈ boundedHolderClass h_low β L)
    {ξ τ : Ω → ℝ} (hξ : HasLaw ξ (gaussianReal 0 1) P)
    (hτ : HasLaw τ (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P) (i : Fin n) :
    (MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
          (fun ω ↦ f (gridPoint n i) ^ 2 * (ξ ω ^ 2 - 1)) P ≠ ⊤ ∧
        orliczPsiNorm 1 (fun ω ↦ f (gridPoint n i) ^ 2 * (ξ ω ^ 2 - 1)) P ≤ 12) ∧
      (MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
          (fun ω ↦ τ ω ^ 2 / σ ^ 2 - 1) P ≠ ⊤ ∧
        orliczPsiNorm 1 (fun ω ↦ τ ω ^ 2 / σ ^ 2 - 1) P ≤ 12) ∧
      MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
          (fun ω ↦ f (gridPoint n i) * ξ ω * τ ω / σ) P ≠ ⊤ ∧
      orliczPsiNorm 1 (fun ω ↦ f (gridPoint n i) * ξ ω * τ ω / σ) P ≤ 12 := by
  let τ₀ : Ω → ℝ := fun ω ↦ σ⁻¹ * τ ω
  have hτ₀_law : HasLaw τ₀ (gaussianReal 0 1) P := by
    have hmap : (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (σ⁻¹ * ·) =
        gaussianReal 0 1 := by
      rw [gaussianReal_map_const_mul, mul_zero]
      refine congrArg (gaussianReal 0) (NNReal.coe_injective ?_)
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one]
      field_simp [hσ.ne']
    have hY : HasLaw (fun x : ℝ ↦ σ⁻¹ * x) (gaussianReal 0 1)
        (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) :=
      ⟨(measurable_const.mul measurable_id).aemeasurable, hmap⟩
    exact hY.comp hτ
  have hf_mem := (mem_boundedHolderClass_iff.mp hf).2 (gridPoint n i) (gridPoint_mem_Icc hn i)
  have hfi : |f (gridPoint n i)| ≤ 1 := abs_le.mpr ⟨by linarith [hf_mem.1, hh₀], hf_mem.2⟩
  have hthree := speckle_subexp_three_terms hξ hτ₀_law hfi
  have hτ2 : (fun ω ↦ τ ω ^ 2 / σ ^ 2 - 1) = fun ω ↦ τ₀ ω ^ 2 - 1 := by
    ext ω; dsimp [τ₀]; rw [mul_pow, inv_pow, div_eq_inv_mul]
  have hτ3 : (fun ω ↦ f (gridPoint n i) * ξ ω * τ ω / σ) =
      fun ω ↦ f (gridPoint n i) * ξ ω * τ₀ ω := by ext ω; dsimp [τ₀]; ring
  rw [hτ2, hτ3]; exact hthree

/-- Normalized squared-observation residual
`ζ_i(y) = (y_i^2 - (f(i/n)^2 + σ^2)) / max 1 (σ^2)`. -/
def speckleNormalizedResidual (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) (i : Fin n) (y : Fin n → ℝ) : ℝ :=
  (y i ^ 2 - (f (gridPoint n i) ^ 2 + σ ^ 2)) / max 1 (σ ^ 2)
/-- Definitional unfolding of `speckleNormalizedResidual`. -/
theorem speckleNormalizedResidual_def (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    speckleNormalizedResidual n σ f i =
      fun y ↦ (y i ^ 2 - (f (gridPoint n i) ^ 2 + σ ^ 2)) / max 1 (σ ^ 2) := rfl
/-- Pointwise evaluation of `speckleNormalizedResidual`. -/
@[simp, grind =]
theorem speckleNormalizedResidual_apply (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) (i : Fin n)
    (y : Fin n → ℝ) :
    speckleNormalizedResidual n σ f i y =
      (y i ^ 2 - (f (gridPoint n i) ^ 2 + σ ^ 2)) / max 1 (σ ^ 2) := rfl
/-- Measurability of `speckleNormalizedResidual n σ f i`. -/
theorem measurable_speckleNormalizedResidual (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    Measurable (speckleNormalizedResidual n σ f i) := by
  simp only [speckleNormalizedResidual_def]
  exact (((measurable_pi_apply i).pow_const 2).sub measurable_const).div_const _

/-- Under `speckleSampleMeasure n σ f`, the normalized residuals `speckleNormalizedResidual n σ f`
are mutually independent. -/
theorem iIndepFun_speckleNormalizedResidual (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) :
    iIndepFun (speckleNormalizedResidual n σ f) (speckleSampleMeasure n σ f) := by
  have hpi : iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) ↦ y i) (speckleSampleMeasure n σ f) := by
    rw [speckleSampleMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  let g : Fin n → ℝ → ℝ := fun i u ↦ (u ^ 2 - (f (gridPoint n i) ^ 2 + σ ^ 2)) / max 1 (σ ^ 2)
  exact hpi.comp g fun _ ↦ ((measurable_id.pow_const 2).sub measurable_const).div_const _

private lemma eval_sq_speckleSampleMeasure (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    HasLaw (fun y : Fin n → ℝ ↦ y i) (gaussianReal 0 (speckleVariance n σ f i))
        (speckleSampleMeasure n σ f) ∧
      Integrable (fun y : Fin n → ℝ ↦ y i ^ 2) (speckleSampleMeasure n σ f) ∧
      ∫ y : Fin n → ℝ, y i ^ 2 ∂speckleSampleMeasure n σ f =
        (speckleVariance n σ f i : ℝ) := by
  let P := speckleSampleMeasure n σ f; let v : ℝ≥0 := speckleVariance n σ f i
  have hY : HasLaw (fun y : Fin n → ℝ ↦ y i) (gaussianReal 0 v) P := by
    refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
    dsimp [P]; rw [speckleSampleMeasure_def]
    exact (measurePreserving_eval (fun j ↦ gaussianReal 0 (speckleVariance n σ f j)) i).map_eq
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by simp)).integrable_sq
  have h2' : Integrable (fun x : ℝ ↦ x ^ 2) (P.map fun y : Fin n → ℝ ↦ y i) := by
    rwa [hY.map_eq]
  have hYsq_int_ble : Integrable (fun y : Fin n → ℝ ↦ y i ^ 2) P :=
    (integrable_map_measure h2'.aestronglyMeasurable hY.aemeasurable).mp h2'
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (P.map fun y : Fin n → ℝ ↦ y i) :=
    (measurable_id.pow_const 2).aestronglyMeasurable
  have hYsq_val : ∫ y : Fin n → ℝ, y i ^ 2 ∂P = (v : ℝ) := by
    calc ∫ y : Fin n → ℝ, y i ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂(P.map fun y : Fin n → ℝ ↦ y i) :=
          (integral_map hY.aemeasurable hm).symm
      _ = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v := by rw [hY.map_eq]
      _ = (v : ℝ) := by simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v
  exact ⟨hY, hYsq_int_ble, hYsq_val⟩

private lemma speckleVariance_le_two_max {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) {h_low β L : ℝ}
    (hh₀ : 0 ≤ h_low) {f : ℝ → ℝ} (hf : f ∈ boundedHolderClass h_low β L) (i : Fin n) :
    (speckleVariance n σ f i : ℝ) ≤ 2 * max 1 (σ ^ 2) := by
  have hf_mem := (mem_boundedHolderClass_iff.mp hf).2 (gridPoint n i) (gridPoint_mem_Icc hn i)
  have hf_sq : f (gridPoint n i) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ f (gridPoint n i) := hh₀.trans hf_mem.1; nlinarith [hf_mem.2]
  rw [coe_speckleVariance]; linarith [le_max_left (1 : ℝ) (σ ^ 2), le_max_right (1 : ℝ) (σ ^ 2)]

/-- Under `speckleSampleMeasure n σ f` with `1 ≤ n`, `0 ≤ h_low`, and
`f ∈ boundedHolderClass h_low β L`, every normalized residual `speckleNormalizedResidual n σ f i`
satisfies `HasSubexponentialMGF` with universal parameter `216`. -/
theorem hasSubexponentialMGF_speckleNormalizedResidual {n : ℕ} (hn : 1 ≤ n) (σ : ℝ)
    {h_low β L : ℝ} (hh₀ : 0 ≤ h_low) {f : ℝ → ℝ} (hf : f ∈ boundedHolderClass h_low β L)
    (i : Fin n) :
    TauCeti.Probability.HasSubexponentialMGF (speckleNormalizedResidual n σ f i) 216
      (speckleSampleMeasure n σ f) := by
  let P := speckleSampleMeasure n σ f; let v : ℝ≥0 := speckleVariance n σ f i
  obtain ⟨hY, _, _⟩ := eval_sq_speckleSampleMeasure n σ f i
  obtain ⟨hsub_fin, hsub_norm⟩ := eLuxemburgNorm_expPowerYoung_one_sq_sub_mean_le hY
  set M : ℝ := max 1 (σ ^ 2)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hv_le : (v : ℝ) ≤ 2 * M := speckleVariance_le_two_max hn σ hh₀ hf i
  have hζ_eq : speckleNormalizedResidual n σ f i =
      M⁻¹ • fun y : Fin n → ℝ ↦ y i ^ 2 - (v : ℝ) := by
    ext y; simp only [speckleNormalizedResidual_apply, Pi.smul_apply, smul_eq_mul, v,
      coe_speckleVariance, M, div_eq_inv_mul]
  have hζ_fin :
      MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (speckleNormalizedResidual n σ f i) P ≠ ⊤ := by
    rw [hζ_eq, MeasureTheory.eLuxemburgNorm_const_smul_of_map_zero (expPowerYoung_zero zero_lt_one)]
    exact ENNReal.mul_ne_top eNorm_ne_top hsub_fin
  have hζ_norm : orliczPsiNorm 1 (speckleNormalizedResidual n σ f i) P ≤ 24 := by
    rw [hζ_eq, orliczPsiNorm_const_smul zero_lt_one, abs_of_pos (inv_pos.mpr hM_pos)]
    calc M⁻¹ * orliczPsiNorm 1 (fun y : Fin n → ℝ ↦ y i ^ 2 - (v : ℝ)) P ≤ M⁻¹ * (12 * (v : ℝ)) :=
          mul_le_mul_of_nonneg_left hsub_norm (inv_pos.mpr hM_pos).le
      _ ≤ M⁻¹ * (12 * (2 * M)) := by gcongr
      _ = 24 := by field_simp [hM_pos.ne']; ring
  simpa only [show (9 : ℝ) * 24 = 216 by norm_num] using
    hasSubexponentialMGF_of_orliczPsiNorm_one_le (by norm_num : (0 : ℝ) < 24)
      (measurable_speckleNormalizedResidual n σ f i).aestronglyMeasurable hζ_fin hζ_norm

/-- Every normalized residual `speckleNormalizedResidual n σ f i` is centered under
`speckleSampleMeasure n σ f`. -/
theorem integral_speckleNormalizedResidual {n : ℕ} (σ : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    ∫ y, speckleNormalizedResidual n σ f i y ∂speckleSampleMeasure n σ f = 0 := by
  obtain ⟨_, hYsq_integrable, hYsq_int⟩ := eval_sq_speckleSampleMeasure n σ f i
  have hrew : (fun y : Fin n → ℝ ↦ speckleNormalizedResidual n σ f i y) =
      fun y ↦ (y i ^ 2 - (speckleVariance n σ f i : ℝ)) / max 1 (σ ^ 2) := by
    ext y; simp [speckleNormalizedResidual_apply, coe_speckleVariance]
  rw [hrew, integral_div, integral_sub hYsq_integrable (integrable_const _), hYsq_int,
    integral_const, probReal_univ, one_smul, sub_self, zero_div]

/-- Uniform absolute first-moment bound `E|ζ_i| ≤ 4` for `speckleNormalizedResidual`. -/
theorem integral_abs_speckleNormalizedResidual_le {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) {h_low β L : ℝ}
    (hh₀ : 0 ≤ h_low) {f : ℝ → ℝ} (hf : f ∈ boundedHolderClass h_low β L) (i : Fin n) :
    ∫ y, |speckleNormalizedResidual n σ f i y| ∂speckleSampleMeasure n σ f ≤ 4 := by
  let P := speckleSampleMeasure n σ f; let v : ℝ≥0 := speckleVariance n σ f i
  obtain ⟨_, hYsq_integrable, hYsq_int⟩ := eval_sq_speckleSampleMeasure n σ f i
  set M : ℝ := max 1 (σ ^ 2)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hv_le : (v : ℝ) ≤ 2 * M := speckleVariance_le_two_max hn σ hh₀ hf i
  have hpt : ∀ y : Fin n → ℝ,
      |speckleNormalizedResidual n σ f i y| ≤ M⁻¹ * (y i ^ 2 + (v : ℝ)) := fun y ↦ by
    rw [speckleNormalizedResidual_apply, abs_div, abs_of_pos hM_pos, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hM_pos).le
    exact (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (sq_nonneg _)])
      (by rw [abs_of_nonneg (by positivity : 0 ≤ f (gridPoint n i) ^ 2 + σ ^ 2)]; rfl))
  have hint_rhs : Integrable (fun y : Fin n → ℝ ↦ M⁻¹ * (y i ^ 2 + (v : ℝ))) P :=
    (hYsq_integrable.add (integrable_const _)).const_mul _
  have hint_lhs : Integrable (fun y : Fin n → ℝ ↦ |speckleNormalizedResidual n σ f i y|) P :=
    (hasSubexponentialMGF_speckleNormalizedResidual hn σ hh₀ hf i).integrable.abs
  calc ∫ y, |speckleNormalizedResidual n σ f i y| ∂P ≤ ∫ y, M⁻¹ * (y i ^ 2 + (v : ℝ)) ∂P :=
        integral_mono hint_lhs hint_rhs hpt
    _ = M⁻¹ * ((v : ℝ) + (v : ℝ)) := by
        rw [integral_const_mul, integral_add hYsq_integrable (integrable_const _), hYsq_int,
          integral_const, probReal_univ, one_smul]
    _ ≤ M⁻¹ * (2 * (2 * M)) := by gcongr; linarith
    _ = 4 := by field_simp [hM_pos.ne']; ring

end SubexpAndResiduals

/-! ### 2. Clamped Square-Root Transfer and LPE Estimator Definitions -/
section SqrtTransferAndEstimator

/-- **Clamped square-root transfer**: for `0 < h_low ≤ a` and arbitrary `u : ℝ`,
`|√(max 0 u) - a| ≤ |u - a^2| / h_low`. -/
theorem abs_sqrt_max_zero_sub_le {h_low a : ℝ} (hh : 0 < h_low) (ha : h_low ≤ a) (u : ℝ) :
    |Real.sqrt (max 0 u) - a| ≤ |u - a ^ 2| / h_low := by
  have ha_pos : 0 < a := hh.trans_le ha
  rcases le_or_gt 0 u with hu | hu
  · rw [max_eq_right hu]
    have hden_ge : h_low ≤ Real.sqrt u + a := by linarith [Real.sqrt_nonneg u]
    have hden_pos : 0 < Real.sqrt u + a := hh.trans_le hden_ge
    have hprod : |Real.sqrt u - a| * (Real.sqrt u + a) = |u - a ^ 2| := by
      rw [← abs_of_pos hden_pos, ← abs_mul]; congr 1
      calc (Real.sqrt u - a) * (Real.sqrt u + a) = Real.sqrt u ^ 2 - a ^ 2 := by ring
        _ = u - a ^ 2 := by rw [Real.sq_sqrt hu]
    rw [le_div_iff₀ hh]
    exact (mul_le_mul_of_nonneg_left hden_ge (abs_nonneg _)).trans_eq hprod
  · rw [max_eq_left hu.le, Real.sqrt_zero, zero_sub, abs_neg, abs_of_pos ha_pos,
      abs_of_neg (by nlinarith : u - a ^ 2 < 0), neg_sub, le_div_iff₀ hh]
    nlinarith

/-- Local polynomial estimator `gHat_n(y; x)` of `f(x)^2` from `y_i^2 - σ^2`. -/
def speckleSqEstimator (β : ℝ) (n : ℕ) (σ h : ℝ) (y : Fin n → ℝ) (x : ℝ) : ℝ :=
  localPolynomialEstimator (Real.holderOrder β) n h (fun i ↦ y i ^ 2 - σ ^ 2) x
/-- Definitional unfolding of `speckleSqEstimator`. -/
theorem speckleSqEstimator_def (β : ℝ) (n : ℕ) (σ h : ℝ) (y : Fin n → ℝ) :
    speckleSqEstimator β n σ h y =
      localPolynomialEstimator (Real.holderOrder β) n h (fun i ↦ y i ^ 2 - σ ^ 2) := rfl
/-- Pointwise evaluation of `speckleSqEstimator`. -/
@[simp, grind =]
theorem speckleSqEstimator_apply (β : ℝ) (n : ℕ) (σ h : ℝ) (y : Fin n → ℝ) (x : ℝ) :
    speckleSqEstimator β n σ h y x =
      localPolynomialEstimator (Real.holderOrder β) n h (fun i ↦ y i ^ 2 - σ ^ 2) x := rfl

/-- Joint Borel measurability of `(y, x) ↦ speckleSqEstimator β n σ h y x`. -/
theorem measurable_speckleSqEstimator (β : ℝ) (n : ℕ) (σ h : ℝ) :
    Measurable (Function.uncurry (speckleSqEstimator β n σ h)) := by
  let φ : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ := fun p ↦ (fun i ↦ p.1 i ^ 2 - σ ^ 2, p.2)
  have hφ : Measurable φ :=
    (measurable_pi_iff.mpr fun i ↦
      (((measurable_pi_apply i).comp measurable_fst).pow_const 2).sub measurable_const).prodMk
      measurable_snd
  exact (measurable_localPolynomialEstimator (Real.holderOrder β) n h).comp hφ

/-- Thresholded local-polynomial estimator `fHat_n(y; x) = √(max 0 (gHat_n(y; x)))` of `f(x)`. -/
def speckleLpeEstimatorLInf (β : ℝ) (n : ℕ) (σ h : ℝ) (y : Fin n → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (max 0 (speckleSqEstimator β n σ h y x))
/-- Definitional unfolding of `speckleLpeEstimatorLInf`. -/
theorem speckleLpeEstimatorLInf_def (β : ℝ) (n : ℕ) (σ h : ℝ) (y : Fin n → ℝ) :
    speckleLpeEstimatorLInf β n σ h y =
      fun x ↦ Real.sqrt (max 0 (speckleSqEstimator β n σ h y x)) := rfl
/-- Pointwise evaluation of `speckleLpeEstimatorLInf`. -/
@[simp, grind =]
theorem speckleLpeEstimatorLInf_apply (β : ℝ) (n : ℕ) (σ h : ℝ) (y : Fin n → ℝ) (x : ℝ) :
    speckleLpeEstimatorLInf β n σ h y x = Real.sqrt (max 0 (speckleSqEstimator β n σ h y x)) := rfl
/-- Joint Borel measurability of `(y, x) ↦ speckleLpeEstimatorLInf β n σ h y x`. -/
theorem measurable_speckleLpeEstimatorLInf (β : ℝ) (n : ℕ) (σ h : ℝ) :
    Measurable (Function.uncurry (speckleLpeEstimatorLInf β n σ h)) :=
  Real.continuous_sqrt.measurable.comp
    (measurable_const.max (measurable_speckleSqEstimator β n σ h))

/-- Algebraic bias–variance decomposition of `speckleSqEstimator β n σ h y x - f x ^ 2`. -/
theorem speckleSqEstimator_sub_sq_eq (β : ℝ) (n : ℕ) (σ h : ℝ) (y : Fin n → ℝ) (f : ℝ → ℝ)
    (x : ℝ) :
    speckleSqEstimator β n σ h y x - f x ^ 2 =
      (localPolynomialEstimator (Real.holderOrder β) n h (fun i ↦ f (gridPoint n i) ^ 2) x -
          f x ^ 2) +
        max 1 (σ ^ 2) * ∑ i : Fin n,
          speckleNormalizedResidual n σ f i y *
            equispacedRectWeight (Real.holderOrder β) n h x i := by
  have hM : max 1 (σ ^ 2) ≠ 0 := by positivity
  simp only [speckleSqEstimator_apply, localPolynomialEstimator_apply, Finset.mul_sum]
  have hpt : ∀ i : Fin n,
      (y i ^ 2 - σ ^ 2) * equispacedRectWeight (Real.holderOrder β) n h x i =
        f (gridPoint n i) ^ 2 * equispacedRectWeight (Real.holderOrder β) n h x i +
          max 1 (σ ^ 2) * (speckleNormalizedResidual n σ f i y *
            equispacedRectWeight (Real.holderOrder β) n h x i) := fun i ↦ by
    rw [speckleNormalizedResidual_apply]; field_simp [hM]; ring
  simp_rw [hpt, Finset.sum_add_distrib]; ring

/-- Uniform `O(h^β)` bias bound for `localPolynomialEstimator` applied to `f^2` over
`f ∈ boundedHolderClass h_low β L`. -/
theorem exists_speckleSqBias_bound {h_low β L : ℝ} (hh₀ : 0 ≤ h_low) (hβ : 0 < β) (hL : 0 < L) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {h : ℝ}, 0 < h → h ≤ 1 / 2 →
      lpeMinEffectiveSample (Real.holderOrder β) ≤ (n : ℝ) * h →
      ∀ {f : ℝ → ℝ}, f ∈ boundedHolderClass h_low β L → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |localPolynomialEstimator (Real.holderOrder β) n h (fun i ↦ f (gridPoint n i) ^ 2) x -
        f x ^ 2| ≤ C * h ^ β := by
  obtain ⟨C_sq, hC_sq, hsq⟩ := exists_holderClass_sq hβ hL
  set k := Real.holderOrder β
  refine ⟨lpeWeightBound k * C_sq / (k.factorial : ℝ),
    div_pos (mul_pos (lpeWeightBound_pos k) hC_sq) (Nat.cast_pos.mpr (Nat.factorial_pos k)),
    fun {n} hn {h} hh₀' hh₁ hnh {f} hf x hx ↦ ?_⟩
  have hbd : ∀ z ∈ Set.Icc (0 : ℝ) 1, |f z| ≤ 1 := fun z hz ↦
    abs_le.mpr ⟨by linarith [(mem_boundedHolderClass_iff.mp hf).2 z hz |>.1],
      (mem_boundedHolderClass_iff.mp hf).2 z hz |>.2⟩
  have hfsq_holder : Real.IsBetaHolderOn β C_sq 0 1 (fun z ↦ f z ^ 2) :=
    mem_holderClass_iff.mp (hsq f (mem_boundedHolderClass_iff.mp hf).1 hbd)
  have hbias := abs_localPolynomialEstimator_sub_le_of_isBetaHolderOn hβ hfsq_holder hn hh₀' hh₁
    hnh hx
  have hfun : (fun i : Fin n ↦ f (lpeGridPoint n i) ^ 2) = fun i : Fin n ↦ f (gridPoint n i) ^ 2 :=
    funext fun i ↦ by rw [lpeGridPoint_apply, gridPoint_apply]
  rwa [hfun] at hbias

end SqrtTransferAndEstimator

/-! ### 3. Filtered Bernstein Concentration and Layer-Cake Tail Expectation -/
section DiscretizationAndConcentration

private lemma one_half_lt_log_two : 1 / 2 < Real.log 2 := by
  refine (Real.lt_log_iff_exp_lt two_pos).mpr ?_
  rw [← neg_neg (1 / 2 : ℝ), Real.exp_neg]
  have hexp := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr (by linarith)

private lemma one_lt_log_four : 1 < Real.log 4 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow, Nat.cast_ofNat]
  linarith [one_half_lt_log_two]

private lemma card_filter_abs_gridPoint_sub_div_le {n : ℕ} {h x' : ℝ} (hh : 0 < h)
    (hnh : 1 ≤ (n : ℝ) * h) :
    ((Finset.univ.filter fun i : Fin n ↦ |(lpeGridPoint n i - x') / h| ≤ 1).card : ℝ) ≤
      3 * (n : ℝ) * h := by
  have hn_pos : (0 : ℝ) < n := by
    by_contra hle; linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hh.le]
  let S := Finset.univ.filter fun i : Fin n ↦ |(lpeGridPoint n i - x') / h| ≤ 1
  by_cases hS : S.Nonempty
  · set i₀ := S.min' hS; set i₁ := S.max' hS
    have hi₀₁ : i₀.1 ≤ i₁.1 := S.min'_le i₁ (S.max'_mem hS)
    have hcard_nat : S.card ≤ i₁.1 - i₀.1 + 1 := by
      have hinj : S.card ≤ (Finset.Icc i₀.1 i₁.1).card := Finset.card_le_card_of_injOn Fin.val
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩)
        (fun _ _ _ _ heq ↦ Fin.ext heq)
      have hcard_icc : (Finset.Icc i₀.1 i₁.1).card = i₁.1 + 1 - i₀.1 := Nat.card_Icc _ _
      omega
    have hcard_r : (S.card : ℝ) ≤ (i₁ : ℝ) - (i₀ : ℝ) + 1 := by
      have hcast : (S.card : ℝ) ≤ ((i₁.1 - i₀.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      rwa [Nat.cast_add, Nat.cast_sub hi₀₁, Nat.cast_one] at hcast
    have hi₀_mem := (Finset.mem_filter.mp (S.min'_mem hS)).2
    have hi₁_mem := (Finset.mem_filter.mp (S.max'_mem hS)).2
    rw [abs_div, abs_of_pos hh, div_le_one hh, lpeGridPoint_apply, abs_le] at hi₀_mem hi₁_mem
    have hlow : (n : ℝ) * x' - (n : ℝ) * h - 1 ≤ (i₀ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hi₀_mem.1 hn_pos.le
      rw [sub_mul, div_mul_cancel₀ _ hn_pos.ne'] at hmul; linarith
    have hhigh : (i₁ : ℝ) ≤ (n : ℝ) * x' + (n : ℝ) * h - 1 := by
      have hmul := mul_le_mul_of_nonneg_right hi₁_mem.2 hn_pos.le
      rw [sub_mul, div_mul_cancel₀ _ hn_pos.ne'] at hmul; linarith
    linarith
  · change (S.card : ℝ) ≤ 3 * (n : ℝ) * h
    rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]; linarith

private lemma equispacedRectScore_eq_zero_of_one_lt_abs {k n : ℕ} {h x' : ℝ} {i : Fin n}
    (hi : 1 < |(lpeGridPoint n i - x') / h|) (r : Fin (k + 1)) :
    equispacedRectScore k n h x' i r = 0 := by
  have hnot : (lpeGridPoint n i - x') / h ∉ Set.Icc (-1 : ℝ) 1 := fun hmem ↦
    hi.not_ge (abs_le.mpr hmem)
  rw [equispacedRectScore_apply, rectKernel_apply, Set.indicator_of_notMem hnot, zero_mul]

private lemma abs_equispacedRectScore_le_half (k n : ℕ) (h x' : ℝ) (i : Fin n)
    (r : Fin (k + 1)) : |equispacedRectScore k n h x' i r| ≤ 1 / 2 := by
  by_cases hi : 1 < |(lpeGridPoint n i - x') / h|
  · rw [equispacedRectScore_eq_zero_of_one_lt_abs hi r, abs_zero]; norm_num
  · have hmem : (lpeGridPoint n i - x') / h ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (not_lt.mp hi)
    have hrect : rectKernel ((lpeGridPoint n i - x') / h) = 1 / 2 := by
      rw [rectKernel_apply, Set.indicator_of_mem hmem]
    have hbas : |lpeBasisVec k ((lpeGridPoint n i - x') / h) r| ≤ 1 :=
      (abs_lpeBasisVec_le (not_lt.mp hi) r).trans
        ((div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr
          (by exact_mod_cast Nat.factorial_pos (r : ℕ)))
    rw [equispacedRectScore_apply, hrect, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_of_le_one_right (by norm_num) hbas

private lemma hasSubexponentialMGF_const_mul_of_abs_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {K : ℝ}
    (hX : TauCeti.Probability.HasSubexponentialMGF X K μ) {c : ℝ} (hc : |c| ≤ 1) :
    TauCeti.Probability.HasSubexponentialMGF (fun ω ↦ c * X ω) K μ := by
  have hmean : μ[fun ω ↦ c * X ω] = c * μ[X] := integral_const_mul c X
  have hcenter : ∀ ω, c * X ω - μ[fun ω' ↦ c * X ω'] = c * (X ω - μ[X]) := fun ω ↦ by
    rw [hmean, mul_sub]
  have htc : ∀ t : ℝ, |t| ≤ K⁻¹ → |t * c| ≤ K⁻¹ := fun t ht ↦ by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg t) hc).trans ht
  refine ⟨hX.parameter_pos, hX.integrable.const_mul c, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [hcenter, mul_assoc] using hX.integrable_exp_mul_centered (t * c) (htc t ht)
  · have hmgf_eq : mgf (fun ω ↦ c * X ω - μ[fun ω' ↦ c * X ω']) μ t =
        mgf (fun ω ↦ X ω - μ[X]) μ (t * c) := by simp only [mgf, hcenter, mul_assoc]
    have hc_sq : c ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg c) hc 2).trans_eq (one_pow 2)
    have hexp_le : K ^ 2 * (t * c) ^ 2 ≤ K ^ 2 * t ^ 2 := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg K) (sq_nonneg t)) hc_sq
    rw [hmgf_eq]; exact (hX.centered_mgf_le (t * c) (htc t ht)).trans (Real.exp_le_exp.mpr hexp_le)

private lemma coord_score_tail_le {k n : ℕ} (hn : 1 ≤ n) {σ h h_low β L : ℝ} (hh₀ : 0 < h)
    (hnh : 1 ≤ (n : ℝ) * h) (hh_low : 0 ≤ h_low) {f : ℝ → ℝ}
    (hf : f ∈ boundedHolderClass h_low β L) (x' : ℝ) (r : Fin (k + 1)) {t : ℝ} (ht : 0 < t) :
    (speckleSampleMeasure n σ f).real
        {y | t ≤ |∑ i : Fin n,
          equispacedRectScore k n h x' i r * speckleNormalizedResidual n σ f i y|} ≤
      2 * Real.exp (-t ^ 2 / (4 * (3 * ((n : ℝ) * h) * 216 ^ 2 + 216 * t))) := by
  let P := speckleSampleMeasure n σ f
  let S := Finset.univ.filter fun i : Fin n ↦ |(lpeGridPoint n i - x') / h| ≤ 1
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦
    equispacedRectScore k n h x' i r * speckleNormalizedResidual n σ f i y
  have hsum_sub : ∀ y : Fin n → ℝ, (∑ i : Fin n, X i y) = ∑ i ∈ S, X i y := fun y ↦ by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    have hi_gt : 1 < |(lpeGridPoint n i - x') / h| := by
      by_contra hle; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hle⟩)
    change equispacedRectScore k n h x' i r * speckleNormalizedResidual n σ f i y = 0
    rw [equispacedRectScore_eq_zero_of_one_lt_abs hi_gt r, zero_mul]
  have hX_indep : iIndepFun X P :=
    (iIndepFun_speckleNormalizedResidual n σ f).comp
      (fun i u ↦ equispacedRectScore k n h x' i r * u) fun _ ↦ measurable_const.mul measurable_id
  have hX_sub : ∀ i ∈ S, TauCeti.Probability.HasSubexponentialMGF (X i) 216 P := fun i _ ↦
    hasSubexponentialMGF_const_mul_of_abs_le_one
      (hasSubexponentialMGF_speckleNormalizedResidual hn σ hh_low hf i)
      ((abs_equispacedRectScore_le_half k n h x' i r).trans (by norm_num))
  have hX_mean : ∀ i ∈ S, P[X i] = 0 := fun i _ ↦ by
    change ∫ y, equispacedRectScore k n h x' i r * speckleNormalizedResidual n σ f i y ∂P = 0
    rw [integral_const_mul, integral_speckleNormalizedResidual σ f i, mul_zero]
  have hbern := hX_indep.measureReal_abs_sum_ge_le_of_hasSubexponentialMGF (s := S) (K := 216)
    (t := t) (by norm_num) hX_sub hX_mean ht
  have hcard : (S.card : ℝ) ≤ 3 * (n : ℝ) * h := card_filter_abs_gridPoint_sub_div_le hh₀ hnh
  have hexp_le : -t ^ 2 / (4 * ((S.card : ℝ) * 216 ^ 2 + 216 * t)) ≤
      -t ^ 2 / (4 * (3 * ((n : ℝ) * h) * 216 ^ 2 + 216 * t)) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    refine div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) ?_; nlinarith
  have hset_eq : {y | t ≤ |∑ i : Fin n,
      equispacedRectScore k n h x' i r * speckleNormalizedResidual n σ f i y|} =
      {y | t ≤ |∑ i ∈ S, X i y|} := by
    ext y; simp only [Set.mem_ofPred_eq]; rw [hsum_sub y]
  rw [hset_eq]
  exact hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two)

/-- Union-bound Bernstein tail probability for the discretized score supremum over
`T : Finset ℝ`. -/
theorem speckleScoreSup_tail_le {k n : ℕ} (hn : 1 ≤ n) {σ h h_low β L : ℝ} (hh₀ : 0 < h)
    (hnh : 1 ≤ (n : ℝ) * h) (hh_low : 0 ≤ h_low) {f : ℝ → ℝ}
    (hf : f ∈ boundedHolderClass h_low β L) (T : Finset ℝ) (hT : T.Nonempty) {s : ℝ}
    (hs : 0 < s) :
    (speckleSampleMeasure n σ f).real
        {y | s ≤ T.sup' hT fun x' ↦
          (Real.sqrt ((n : ℝ) * h))⁻¹ *
            ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x' i‖} ≤
      2 * (T.card : ℝ) * ((k : ℝ) + 1) *
        Real.exp (-s ^ 2 / (12 * ((k : ℝ) + 1) * 216 ^ 2 +
          4 * ((k : ℝ) + 1) * 216 * s / Real.sqrt ((n : ℝ) * h))) := by
  let P := speckleSampleMeasure n σ f
  have hnh_pos : 0 < (n : ℝ) * h := by linarith
  have hL_pos : 0 < Real.sqrt ((n : ℝ) * h) := Real.sqrt_pos.mpr hnh_pos
  have hL_sq : Real.sqrt ((n : ℝ) * h) ^ 2 = (n : ℝ) * h := Real.sq_sqrt hnh_pos.le
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hm_ge1 : 1 ≤ Real.sqrt ((k : ℝ) + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let t : ℝ := s * Real.sqrt ((n : ℝ) * h) / Real.sqrt ((k : ℝ) + 1)
  have ht_pos : 0 < t := by positivity
  let idxSet : Finset (ℝ × Fin (k + 1)) := T ×ˢ (Finset.univ : Finset (Fin (k + 1)))
  let E : ℝ × Fin (k + 1) → Set (Fin n → ℝ) := fun p ↦
    {y | t ≤ |∑ i : Fin n,
      equispacedRectScore k n h p.1 i p.2 * speckleNormalizedResidual n σ f i y|}
  have hsub :
      {y | s ≤ T.sup' hT fun x' ↦
        (Real.sqrt ((n : ℝ) * h))⁻¹ *
          ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x' i‖} ⊆
        ⋃ p ∈ idxSet, E p := by
    intro y hy; simp only [Set.mem_ofPred_eq] at hy
    obtain ⟨x', hx', hsup_eq⟩ := Finset.exists_mem_eq_sup' hT (fun x' ↦
      (Real.sqrt ((n : ℝ) * h))⁻¹ *
        ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x' i‖)
    rw [hsup_eq] at hy
    let v : EuclideanSpace ℝ (Fin (k + 1)) :=
      ∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x' i
    have hv_norm : s * Real.sqrt ((n : ℝ) * h) ≤ ‖v‖ := by
      have hmul := mul_le_mul_of_nonneg_right hy hL_pos.le
      rwa [mul_right_comm, inv_mul_cancel₀ hL_pos.ne', one_mul] at hmul
    have hex_r : ∃ r : Fin (k + 1), t ≤ |v r| := by
      by_contra hno; push Not at hno
      have hlt_sq : ‖v‖ ^ 2 < (s * Real.sqrt ((n : ℝ) * h)) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hsum_lt : ∑ r : Fin (k + 1), (v r) ^ 2 < ∑ _ : Fin (k + 1), t ^ 2 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦ by
            rw [← sq_abs (v r)]; exact pow_lt_pow_left₀ (hno r) (abs_nonneg _) two_ne_zero
        refine hsum_lt.trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
        dsimp [t]; rw [div_pow, mul_pow, Real.sq_sqrt hk_pos.le]; field_simp [hk_pos.ne']
      linarith [pow_le_pow_left₀ (mul_nonneg hs.le hL_pos.le) hv_norm 2]
    obtain ⟨r, hr⟩ := hex_r
    have hv_r : v r = ∑ i : Fin n,
        equispacedRectScore k n h x' i r * speckleNormalizedResidual n σ f i y := by
      dsimp [v]; simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    exact Set.mem_iUnion₂.mpr ⟨(x', r), Finset.mem_product.mpr ⟨hx', Finset.mem_univ r⟩,
      by simpa only [E, Set.mem_ofPred_eq, hv_r] using hr⟩
  have hunion : P.real (⋃ p ∈ idxSet, E p) ≤ ∑ p ∈ idxSet, P.real (E p) := by
    have hme := measure_biUnion_finset_le (μ := P) idxSet E
    have hto := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _) hme
    rwa [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _)] at hto
  have hterm : ∀ p ∈ idxSet, P.real (E p) ≤
      2 * Real.exp (-s ^ 2 / (12 * ((k : ℝ) + 1) * 216 ^ 2 +
        4 * ((k : ℝ) + 1) * 216 * s / Real.sqrt ((n : ℝ) * h))) := fun p _ ↦ by
    refine (coord_score_tail_le hn hh₀ hnh hh_low hf p.1 p.2 ht_pos).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    rw [neg_div, neg_div, neg_le_neg_iff]
    have hnum_eq : t ^ 2 = s ^ 2 * ((n : ℝ) * h) / ((k : ℝ) + 1) := by
      dsimp [t]; rw [div_pow, mul_pow, hL_sq, Real.sq_sqrt hk_pos.le]
    have hden_le : 4 * (3 * ((n : ℝ) * h) * 216 ^ 2 + 216 * t) ≤
        ((n : ℝ) * h) * (12 * 216 ^ 2 + 4 * 216 * s / Real.sqrt ((n : ℝ) * h)) := by
      have hkt : t ≤ s * Real.sqrt ((n : ℝ) * h) :=
        div_le_self (mul_nonneg hs.le hL_pos.le) hm_ge1
      have hsq_m : Real.sqrt ((n : ℝ) * h) * Real.sqrt ((n : ℝ) * h) = (n : ℝ) * h :=
        Real.mul_self_sqrt hnh_pos.le
      have hdiv_s : ((n : ℝ) * h) * (4 * 216 * s / Real.sqrt ((n : ℝ) * h)) =
          4 * 216 * (s * Real.sqrt ((n : ℝ) * h)) := by
        calc ((n : ℝ) * h) * (4 * 216 * s / Real.sqrt ((n : ℝ) * h)) =
              (Real.sqrt ((n : ℝ) * h) * Real.sqrt ((n : ℝ) * h)) *
                (4 * 216 * s / Real.sqrt ((n : ℝ) * h)) := by rw [hsq_m]
          _ = 4 * 216 * (s * Real.sqrt ((n : ℝ) * h)) := by field_simp [hL_pos.ne']
      rw [mul_add, mul_add ((n : ℝ) * h), hdiv_s]; nlinarith
    refine (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hden_le).trans_eq' ?_
    rw [hnum_eq]; field_simp [hnh_pos.ne', hk_pos.ne', hL_pos.ne']
  calc P.real {y | s ≤ T.sup' hT fun x' ↦ (Real.sqrt ((n : ℝ) * h))⁻¹ *
          ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x' i‖} ≤
        P.real (⋃ p ∈ idxSet, E p) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ p ∈ idxSet, P.real (E p) := hunion
    _ ≤ ∑ _ ∈ idxSet, 2 * Real.exp (-s ^ 2 / (12 * ((k : ℝ) + 1) * 216 ^ 2 +
          4 * ((k : ℝ) + 1) * 216 * s / Real.sqrt ((n : ℝ) * h))) := Finset.sum_le_sum hterm
    _ = 2 * (T.card : ℝ) * ((k : ℝ) + 1) * Real.exp (-s ^ 2 / (12 * ((k : ℝ) + 1) * 216 ^ 2 +
          4 * ((k : ℝ) + 1) * 216 * s / Real.sqrt ((n : ℝ) * h))) := by
        rw [Finset.sum_const, nsmul_eq_mul]; dsimp [idxSet]
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one]; ring

private lemma lintegral_Ioi_exp_neg_mul {t₀ lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ s in Set.Ioi t₀, ENNReal.ofReal (Real.exp (-lam * s)) =
      ENNReal.ofReal (lam⁻¹ * Real.exp (-lam * t₀)) := by
  let g : ℝ → ℝ := fun s ↦ -lam⁻¹ * Real.exp (-lam * s)
  have hg_cont : ContinuousWithinAt g (Set.Ici t₀) t₀ := by dsimp [g]; fun_prop
  have hg_deriv : ∀ s ∈ Set.Ioi t₀, HasDerivAt g (Real.exp (-lam * s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -lam * x) (-lam) s := by
      simpa using (hasDerivAt_id s).const_mul (-lam)
    refine (h1.exp.const_mul (-lam⁻¹)).congr_deriv ?_; field_simp [hlam.ne']
  have hg_nn : ∀ s ∈ Set.Ioi t₀, 0 ≤ Real.exp (-lam * s) := fun _ _ ↦ (Real.exp_pos _).le
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ Real.exp (-(lam * s))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hlam)
    simpa [g, neg_mul] using h1.const_mul (-lam⁻¹)
  have hint : IntegrableOn (fun s ↦ Real.exp (-lam * s)) (Set.Ioi t₀) :=
    integrableOn_Ioi_deriv_of_nonneg hg_cont hg_deriv hg_nn hg_tend
  have hval : ∫ s in Set.Ioi t₀, Real.exp (-lam * s) = lam⁻¹ * Real.exp (-lam * t₀) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hg_cont hg_deriv hg_nn hg_tend]; simp [g]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ (Real.exp_pos _).le), hval]

private lemma norm_equispacedRectScore_le_sqrt_three (k n : ℕ) (h x' : ℝ) (i : Fin n) :
    ‖equispacedRectScore k n h x' i‖ ≤ Real.sqrt 3 := by
  by_cases hi : 1 < |(lpeGridPoint n i - x') / h|
  · have hz : equispacedRectScore k n h x' i = 0 := PiLp.ext fun r ↦ by
      rw [PiLp.zero_apply, equispacedRectScore_eq_zero_of_one_lt_abs hi r]
    rw [hz, norm_zero]; positivity
  · have hmem : (lpeGridPoint n i - x') / h ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (not_lt.mp hi)
    have hrect : rectKernel ((lpeGridPoint n i - x') / h) = 1 / 2 := by
      rw [rectKernel_apply, Set.indicator_of_mem hmem]
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 3)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (by norm_num)]
    have hsum_eq : ∑ r : Fin (k + 1), equispacedRectScore k n h x' i r ^ 2 =
        (1 / 4 : ℝ) * ∑ r : Fin (k + 1), lpeBasisVec k ((lpeGridPoint n i - x') / h) r ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [equispacedRectScore_apply, hrect]; ring
    rw [hsum_eq]; linarith [sum_lpeBasisVec_sq_le (k := k) (not_lt.mp hi)]

private lemma measurable_sup_score {k n : ℕ} (σ h : ℝ) (f : ℝ → ℝ) (T : Finset ℝ)
    (hT : T.Nonempty) :
    Measurable fun y : Fin n → ℝ ↦ T.sup' hT fun x' ↦
      (Real.sqrt ((n : ℝ) * h))⁻¹ *
        ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x' i‖ := by
  let g : ℝ → (Fin n → ℝ) → ℝ := fun x' y ↦
    (Real.sqrt ((n : ℝ) * h))⁻¹ *
      ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x' i‖
  have hg : ∀ x' ∈ T, Measurable (g x') := fun x' _ ↦ Measurable.const_mul
    (Continuous.measurable continuous_norm |>.comp (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_speckleNormalizedResidual n σ f i).smul_const _)) _
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a => simpa [g] using hg a (Finset.mem_singleton_self a)
  | cons a s _ hs ih =>
    simp_rw [Finset.sup'_cons hs]
    exact (hg a (Finset.mem_cons_self a s)).max (ih fun b hb ↦ hg b (Finset.mem_cons_of_mem hb))

private lemma sup_score_nonneg {k n : ℕ} (σ h : ℝ) (f : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty)
    (y : Fin n → ℝ) :
    0 ≤ T.sup' hT fun x' ↦ (Real.sqrt ((n : ℝ) * h))⁻¹ *
      ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x' i‖ := by
  obtain ⟨x₀, hx₀⟩ := hT
  exact le_trans (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))
    (Finset.le_sup' (fun x' ↦ (Real.sqrt ((n : ℝ) * h))⁻¹ *
      ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x' i‖) hx₀)

private lemma integrable_sup_score {k n : ℕ} (hn : 1 ≤ n) {σ h h_low β L : ℝ}
    (hh_low : 0 ≤ h_low) {f : ℝ → ℝ} (hf : f ∈ boundedHolderClass h_low β L)
    (T : Finset ℝ) (hT : T.Nonempty) :
    Integrable (fun y : Fin n → ℝ ↦ T.sup' hT fun x' ↦
      (Real.sqrt ((n : ℝ) * h))⁻¹ *
        ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x' i‖)
      (speckleSampleMeasure n σ f) := by
  let P := speckleSampleMeasure n σ f
  have hdom_int : Integrable (fun y : Fin n → ℝ ↦
      ((Real.sqrt ((n : ℝ) * h))⁻¹ * Real.sqrt 3) *
        ∑ i : Fin n, |speckleNormalizedResidual n σ f i y|) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      (hasSubexponentialMGF_speckleNormalizedResidual hn σ hh_low hf i).integrable.abs).const_mul _
  refine hdom_int.mono' (measurable_sup_score σ h f T hT).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sup_score_nonneg σ h f T hT y)]
  refine Finset.sup'_le hT _ fun x' _ ↦ ?_
  calc
    (Real.sqrt ((n : ℝ) * h))⁻¹ *
        ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x' i‖ ≤
        (Real.sqrt ((n : ℝ) * h))⁻¹ *
          ∑ i : Fin n, |speckleNormalizedResidual n σ f i y| * Real.sqrt 3 := by
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_equispacedRectScore_le_sqrt_three k n h x' i)
        (abs_nonneg _)
    _ = ((Real.sqrt ((n : ℝ) * h))⁻¹ * Real.sqrt 3) *
          ∑ i : Fin n, |speckleNormalizedResidual n σ f i y| := by rw [← Finset.sum_mul]; ring

/-- **Expected discretized score supremum**: for `n ≥ 2`, `1 ≤ n * h`, and
`Real.log n ≤ n * h`, the expected supremum over `T` (`|T| ≤ 16 n^4`) is `≤ C_k √(log n)` with
`C_k > 0` depending only on `k`. -/
theorem exists_integral_speckleScoreSup_le (k : ℕ) :
    ∃ C > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {σ h h_low β L : ℝ}, 0 < h → 1 ≤ (n : ℝ) * h →
      Real.log n ≤ (n : ℝ) * h → 0 ≤ h_low → ∀ {f : ℝ → ℝ},
      f ∈ boundedHolderClass h_low β L → ∀ {T : Finset ℝ} (hT : T.Nonempty),
      T.card ≤ 16 * n ^ 4 →
      Integrable (fun y : Fin n → ℝ ↦ T.sup' hT fun x' ↦
        (Real.sqrt ((n : ℝ) * h))⁻¹ *
          ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x' i‖)
        (speckleSampleMeasure n σ f) ∧
      ∫ y : Fin n → ℝ, (T.sup' hT fun x' ↦
        (Real.sqrt ((n : ℝ) * h))⁻¹ *
          ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x' i‖)
        ∂speckleSampleMeasure n σ f ≤ C * Real.sqrt (Real.log n) := by
  let C₁ : ℝ := 12 * ((k : ℝ) + 1) * 216 ^ 2
  let C₂ : ℝ := 4 * ((k : ℝ) + 1) * 216
  let C₀ : ℝ := max (Real.sqrt (8 * C₁)) (8 * C₂)
  let B : ℝ := 32 * ((k : ℝ) + 1) * (4 * C₁ / C₀ + 4 * C₂)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  refine ⟨C₀ + 2 * B, by positivity, fun {n} hn {σ h h_low β L} hh₀ hnh hlog hh_low {f} hf
      {T} hT hT_card ↦ ?_⟩
  let P := speckleSampleMeasure n σ f
  let Z : (Fin n → ℝ) → ℝ := fun y ↦ T.sup' hT fun x' ↦
    (Real.sqrt ((n : ℝ) * h))⁻¹ *
      ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x' i‖
  have hZ_int : Integrable Z P := integrable_sup_score (by omega) hh_low hf T hT
  refine ⟨hZ_int, ?_⟩
  have hZ_meas : Measurable Z := measurable_sup_score σ h f T hT
  have hZ_nn : ∀ y, 0 ≤ Z y := sup_score_nonneg σ h f T hT
  have hlog_ge_half : 1 / 2 < Real.log n :=
    one_half_lt_log_two.trans_le (Real.log_le_log two_pos (by exact_mod_cast hn))
  have hsqrt_log_gt_half : 1 / 2 < Real.sqrt (Real.log n) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  let t₀ : ℝ := C₀ * Real.sqrt (Real.log n)
  let Lnh : ℝ := Real.sqrt ((n : ℝ) * h)
  have ht₀_pos : 0 < t₀ := mul_pos hC₀_pos (by linarith)
  have hL_ge_sqrt : Real.sqrt (Real.log n) ≤ Lnh := Real.sqrt_le_sqrt hlog
  have hL_gt_half : 1 / 2 < Lnh := hsqrt_log_gt_half.trans_le hL_ge_sqrt
  have hLnh_pos : 0 < Lnh := by linarith
  let lam₁ : ℝ := t₀ / (2 * C₁); let lam₂ : ℝ := Lnh / (2 * C₂)
  have hlam₁_pos : 0 < lam₁ := div_pos ht₀_pos (by positivity)
  have hlam₂_pos : 0 < lam₂ := div_pos hLnh_pos (by positivity)
  have hlam₁_t₀ : 4 * Real.log n ≤ lam₁ * t₀ := by
    have hC₀_sq : 8 * C₁ ≤ C₀ ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 8 * C₁)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
    have hlt_eq : lam₁ * t₀ = C₀ ^ 2 / (2 * C₁) * Real.log n := by
      dsimp [lam₁, t₀]
      rw [show C₀ * Real.sqrt (Real.log n) / (2 * C₁) * (C₀ * Real.sqrt (Real.log n)) =
          C₀ ^ 2 / (2 * C₁) * (Real.sqrt (Real.log n) * Real.sqrt (Real.log n)) by ring,
        Real.mul_self_sqrt (by linarith)]
    calc 4 * Real.log n = (8 * C₁) / (2 * C₁) * Real.log n := by field_simp [hC₁_pos.ne']; norm_num
      _ ≤ (C₀ ^ 2) / (2 * C₁) * Real.log n := by gcongr
      _ = lam₁ * t₀ := hlt_eq.symm
  have hlam₂_t₀ : 4 * Real.log n ≤ lam₂ * t₀ := by
    have hC₀_ge : 8 * C₂ ≤ C₀ := le_max_right _ _
    have h4_eq : 4 * Real.log n =
        (Real.sqrt (Real.log n) / (2 * C₂)) * (8 * C₂ * Real.sqrt (Real.log n)) := by
      calc 4 * Real.log n = 4 * (Real.sqrt (Real.log n) * Real.sqrt (Real.log n)) := by
            rw [Real.mul_self_sqrt (by linarith)]
        _ = (Real.sqrt (Real.log n) / (2 * C₂)) * (8 * C₂ * Real.sqrt (Real.log n)) := by
            field_simp [hC₂_pos.ne']; ring
    rw [h4_eq]; exact mul_le_mul (div_le_div_of_nonneg_right hL_ge_sqrt (by positivity))
      (mul_le_mul_of_nonneg_right hC₀_ge (Real.sqrt_nonneg _)) (by positivity) (by positivity)
  have hexp_split : ∀ s : ℝ, t₀ < s →
      Real.exp (-s ^ 2 / (C₁ + C₂ * s / Lnh)) ≤
        Real.exp (-lam₁ * s) + Real.exp (-lam₂ * s) := fun s hs ↦ by
    have hs0 : 0 < s := ht₀_pos.trans hs; have hden : 0 < C₁ + C₂ * s / Lnh := by positivity
    rcases le_or_gt (C₂ * s / Lnh) C₁ with hle | hgt
    · have hexp : lam₁ * s ≤ s ^ 2 / (C₁ + C₂ * s / Lnh) := by
        dsimp [lam₁]; rw [div_mul_eq_mul_div]
        exact div_le_div₀ (by positivity) (by nlinarith) hden (by linarith)
      exact (Real.exp_le_exp.mpr (by rw [neg_div, neg_mul]; exact neg_le_neg hexp)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have hexp : lam₂ * s ≤ s ^ 2 / (C₁ + C₂ * s / Lnh) := by
        dsimp [lam₂]; rw [show (Lnh / (2 * C₂)) * s = s ^ 2 / (2 * (C₂ * s / Lnh)) by
          field_simp [hC₂_pos.ne', hLnh_pos.ne', hs0.ne']]
        exact div_le_div_of_nonneg_left (sq_nonneg s) hden (by linarith)
      exact (Real.exp_le_exp.mpr (by rw [neg_div, neg_mul]; exact neg_le_neg hexp)).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hlayer : ∫ y, Z y ∂P = (∫⁻ s in Set.Ioi (0 : ℝ), P {y | s ≤ Z y}).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hZ_nn) hZ_meas.aestronglyMeasurable,
      lintegral_eq_lintegral_meas_le P (ae_of_all _ hZ_nn) hZ_meas.aemeasurable]
  have hsplit_union : (∫⁻ s in Set.Ioi (0 : ℝ), P {y | s ≤ Z y}) =
      (∫⁻ s in Set.Ioc (0 : ℝ) t₀, P {y | s ≤ Z y}) +
        (∫⁻ s in Set.Ioi t₀, P {y | s ≤ Z y}) := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) t₀) (Set.Ioi t₀) := Set.disjoint_left.mpr fun _ h1 h2 ↦
      not_lt_of_ge (Set.mem_Ioc.mp h1).2 (Set.mem_Ioi.mp h2)
    rw [← Set.Ioc_union_Ioi_eq_Ioi ht₀_pos.le,
      Measure.restrict_union hdisj measurableSet_Ioi, lintegral_add_measure]
  have hpart1 : (∫⁻ s in Set.Ioc (0 : ℝ) t₀, P {y | s ≤ Z y}) ≤ ENNReal.ofReal t₀ :=
    (setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one).trans_eq
      (by simp [Real.volume_Ioc])
  let A : ℝ := 2 * (T.card : ℝ) * ((k : ℝ) + 1)
  have hA_nn : 0 ≤ A := by positivity
  have hpart2 : (∫⁻ s in Set.Ioi t₀, P {y | s ≤ Z y}) ≤
      ENNReal.ofReal (A * (lam₁⁻¹ * Real.exp (-lam₁ * t₀) + lam₂⁻¹ * Real.exp (-lam₂ * t₀))) := by
    have hpt : ∀ s ∈ Set.Ioi t₀, P {y | s ≤ Z y} ≤
        ENNReal.ofReal (A * (Real.exp (-lam₁ * s) + Real.exp (-lam₂ * s))) := fun s hs ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]; refine ENNReal.ofReal_le_ofReal ?_
      change P.real {y | s ≤ Z y} ≤ A * (Real.exp (-lam₁ * s) + Real.exp (-lam₂ * s))
      exact (speckleScoreSup_tail_le (k := k) (by omega) hh₀ hnh hh_low hf T hT
        (ht₀_pos.trans (Set.mem_Ioi.mp hs))).trans
        (mul_le_mul_of_nonneg_left (hexp_split s (Set.mem_Ioi.mp hs)) hA_nn)
    have hm1 : Measurable fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-lam₁ * s)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
    calc (∫⁻ s in Set.Ioi t₀, P {y | s ≤ Z y}) ≤
          ∫⁻ s in Set.Ioi t₀, ENNReal.ofReal (A * (Real.exp (-lam₁ * s) + Real.exp (-lam₂ * s))) :=
        setLIntegral_mono' measurableSet_Ioi hpt
      _ = ENNReal.ofReal A * ∫⁻ s in Set.Ioi t₀,
            (ENNReal.ofReal (Real.exp (-lam₁ * s)) + ENNReal.ofReal (Real.exp (-lam₂ * s))) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          rw [ENNReal.ofReal_mul hA_nn, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      _ = ENNReal.ofReal A * ((∫⁻ s in Set.Ioi t₀, ENNReal.ofReal (Real.exp (-lam₁ * s))) +
            (∫⁻ s in Set.Ioi t₀, ENNReal.ofReal (Real.exp (-lam₂ * s)))) := by
          rw [lintegral_add_left hm1]
      _ = ENNReal.ofReal (A * (lam₁⁻¹ * Real.exp (-lam₁ * t₀) +
            lam₂⁻¹ * Real.exp (-lam₂ * t₀))) := by
          rw [lintegral_Ioi_exp_neg_mul hlam₁_pos, lintegral_Ioi_exp_neg_mul hlam₂_pos,
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hA_nn]
  have hval_bound : A * (lam₁⁻¹ * Real.exp (-lam₁ * t₀) + lam₂⁻¹ * Real.exp (-lam₂ * t₀)) ≤ B := by
    have hexp_n4 : Real.exp (-4 * Real.log n) = ((n : ℝ) ^ 4)⁻¹ := by
      have hn_pos : (0 : ℝ) < n := by positivity
      rw [show (-4 : ℝ) * Real.log n = Real.log (((n : ℝ) ^ 4)⁻¹) by
        rw [Real.log_inv, Real.log_pow]; ring]
      exact Real.exp_log (by positivity)
    have he1 : Real.exp (-lam₁ * t₀) ≤ ((n : ℝ) ^ 4)⁻¹ := by
      rw [← hexp_n4, neg_mul]; exact Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (-lam₂ * t₀) ≤ ((n : ℝ) ^ 4)⁻¹ := by
      rw [← hexp_n4, neg_mul]; exact Real.exp_le_exp.mpr (by linarith)
    have hl1 : lam₁⁻¹ ≤ 4 * C₁ / C₀ := by
      dsimp [lam₁, t₀]; rw [inv_div]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hsqrt_log_gt_half.le hC₀_pos.le)).trans_eq (by ring)
    have hl2 : lam₂⁻¹ ≤ 4 * C₂ := by
      dsimp [lam₂]; rw [inv_div]
      exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) hL_gt_half.le).trans_eq
        (by ring)
    have hA_le : A ≤ 32 * ((k : ℝ) + 1) * (n : ℝ) ^ 4 := by
      have hTc : (T.card : ℝ) ≤ 16 * (n : ℝ) ^ 4 := by exact_mod_cast hT_card
      dsimp [A]; nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity]
    have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
    calc A * (lam₁⁻¹ * Real.exp (-lam₁ * t₀) + lam₂⁻¹ * Real.exp (-lam₂ * t₀)) ≤
          (32 * ((k : ℝ) + 1) * (n : ℝ) ^ 4) *
            ((4 * C₁ / C₀) * ((n : ℝ) ^ 4)⁻¹ + (4 * C₂) * ((n : ℝ) ^ 4)⁻¹) := by gcongr
      _ = B := by dsimp [B]; field_simp [hn4_pos.ne']
  have hsum_enn : (∫⁻ s in Set.Ioi (0 : ℝ), P {y | s ≤ Z y}) ≤ ENNReal.ofReal (t₀ + B) := by
    rw [hsplit_union, ENNReal.ofReal_add ht₀_pos.le hB_pos.le]
    exact add_le_add hpart1 (hpart2.trans (ENNReal.ofReal_le_ofReal hval_bound))
  have hreal_bound : ∫ y, Z y ∂P ≤ t₀ + B := by
    rw [hlayer]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enn).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg ht₀_pos.le hB_pos.le))
  exact hreal_bound.trans (by dsimp [t₀]; nlinarith)

/-- Risk upper bound (`lInfRiskOnUnit`) for `speckleLpeEstimatorLInf β n σ h` when `2 ≤ n`,
`0 < h ≤ 1 / 2`, `lpeMinEffectiveSample k ≤ n * h`, and `Real.log n ≤ n * h`. -/
theorem exists_lInfRiskOnUnit_speckleLpeEstimatorLInf_le {h_low β L : ℝ} (hh₀ : 0 < h_low)
    (hβ : 0 < β) (hL : 0 < L) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
      ∀ {n : ℕ}, 2 ≤ n → ∀ {σ h : ℝ}, 0 < h → h ≤ 1 / 2 →
      lpeMinEffectiveSample (Real.holderOrder β) ≤ (n : ℝ) * h →
      Real.log n ≤ (n : ℝ) * h →
      ∀ {f : ℝ → ℝ}, f ∈ boundedHolderClass h_low β L →
      lInfRiskOnUnit (speckleSampleMeasure n σ f) (speckleLpeEstimatorLInf β n σ h) f ≤
        ENNReal.ofReal (C₁ * h ^ β +
          C₂ * max 1 (σ ^ 2) * Real.sqrt (Real.log n / ((n : ℝ) * h)) +
          C₃ * max 1 (σ ^ 2) / ((n : ℝ) ^ 4 * h ^ 2)) := by
  set k := Real.holderOrder β
  obtain ⟨C_bias, hC_bias, hbias⟩ := exists_speckleSqBias_bound hh₀.le hβ hL
  obtain ⟨C_sup, hC_sup, hsup_int⟩ := exists_integral_speckleScoreSup_le k
  have hlam_pos : 0 < lpeEigenLower k := lpeEigenLower_pos k
  let C₁ : ℝ := C_bias / h_low
  let C₂ : ℝ := (lpeEigenLower k)⁻¹ * C_sup / h_low
  let C₃ : ℝ := 4 * (lpeEigenLower k)⁻¹ / h_low
  refine ⟨C₁, div_pos hC_bias hh₀, C₂, div_pos (mul_pos (inv_pos.mpr hlam_pos) hC_sup) hh₀,
    C₃, div_pos (mul_pos (by norm_num) (inv_pos.mpr hlam_pos)) hh₀, ?_⟩
  intro n hn σ h hh_pos hh_half hnh hlog f hf
  have hn1 : 1 ≤ n := by omega
  have hnh1 : 1 ≤ (n : ℝ) * h :=
    by linarith [(le_max_left 4 _ : 4 ≤ lpeMinEffectiveSample k).trans hnh]
  obtain ⟨T, _, hT_ne, hT_card_raw, hT_approx⟩ :=
    exists_finset_equispacedRectScore_approx k (n := n) (M := n ^ 4)
      (Nat.one_le_pow 4 n (by omega)) hh_pos
  have hT_card : T.card ≤ 16 * n ^ 4 := by
    have hn_le_n4 : n ≤ n ^ 4 := Nat.le_self_pow (by decide) n; omega
  let P := speckleSampleMeasure n σ f
  let Z : (Fin n → ℝ) → ℝ := fun y ↦ T.sup' hT_ne fun x' ↦
    (Real.sqrt ((n : ℝ) * h))⁻¹ *
      ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x' i‖
  let Sabs : (Fin n → ℝ) → ℝ := fun y ↦ ∑ i : Fin n, |speckleNormalizedResidual n σ f i y|
  let a₂ : ℝ := (lpeEigenLower k)⁻¹ / Real.sqrt ((n : ℝ) * h)
  let a₃ : ℝ := (lpeEigenLower k)⁻¹ / ((n : ℝ) ^ 5 * h ^ 2)
  let g : (Fin n → ℝ) → ℝ := fun y ↦
    (C_bias * h ^ β + max 1 (σ ^ 2) * (a₂ * Z y + a₃ * Sabs y)) / h_low
  obtain ⟨hZ_int, hZ_exp⟩ := hsup_int hn hh_pos hnh1 hlog hh₀.le hf hT_ne hT_card
  have hSabs_int : Integrable Sabs P := integrable_finsetSum Finset.univ fun i _ ↦
    (hasSubexponentialMGF_speckleNormalizedResidual hn1 σ hh₀.le hf i).integrable.abs
  have hg_int : Integrable g P := ((integrable_const _).add (((hZ_int.const_mul _).add
    (hSabs_int.const_mul _)).const_mul _)).div_const _
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ by
    have hZ_nn := sup_score_nonneg (k := k) σ h f T hT_ne y
    have hS_nn : 0 ≤ Sabs y := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hM_nn : 0 ≤ max 1 (σ ^ 2) := le_trans zero_le_one (le_max_left _ _)
    have ha2_nn : 0 ≤ a₂ := by dsimp [a₂]; positivity
    have ha3_nn : 0 ≤ a₃ := by dsimp [a₃]; positivity
    exact div_nonneg (add_nonneg (mul_nonneg hC_bias.le (Real.rpow_nonneg hh_pos.le _))
      (mul_nonneg hM_nn (add_nonneg (mul_nonneg ha2_nn hZ_nn) (mul_nonneg ha3_nn hS_nn)))) hh₀.le
  have hpt_bound : ∀ y : Fin n → ℝ,
      eLpNorm (fun x ↦ speckleLpeEstimatorLInf β n σ h y x - f x) ⊤
        (volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal (g y) := fun y ↦ by
    have hfa := (mem_boundedHolderClass_iff.mp hf).1.contDiffOn.continuousOn.aestronglyMeasurable
      (μ := volume) measurableSet_Icc
    have hye : AEStronglyMeasurable (fun x ↦ speckleLpeEstimatorLInf β n σ h y x - f x)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      ((measurable_speckleLpeEstimatorLInf β n σ h).comp
        measurable_prodMk_left).aestronglyMeasurable.sub hfa
    rw [eLpNorm_exponent_top hye]
    refine eLpNormEssSup_le_of_ae_eNorm_bound
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_
    have hfx_lo : h_low ≤ f x := ((mem_boundedHolderClass_iff.mp hf).2 x hx).1
    have hsqrt_le : |speckleLpeEstimatorLInf β n σ h y x - f x| ≤
        |speckleSqEstimator β n σ h y x - f x ^ 2| / h_low := by
      rw [speckleLpeEstimatorLInf_apply]
      exact abs_sqrt_max_zero_sub_le hh₀ hfx_lo (speckleSqEstimator β n σ h y x)
    have hdec := speckleSqEstimator_sub_sq_eq β n σ h y f x
    have hbias_x := hbias hn1 hh_pos hh_half hnh hf x hx
    obtain ⟨x', hx', _, hscore_x⟩ := hT_approx x hx
    have hwt_le := abs_sum_mul_equispacedRectWeight_le_norm_sum_equispacedRectScore hn1 hh_pos
      hh_half hnh hx (fun i ↦ speckleNormalizedResidual n σ f i y)
    have hnorm_split :
        ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x i‖ ≤
          ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x' i‖ +
            (1 / ((n ^ 4 : ℕ) * h)) * Sabs y := by
      have heq : (∑ i : Fin n, speckleNormalizedResidual n σ f i y •
            equispacedRectScore k n h x i) =
          (∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x' i) +
            ∑ i : Fin n, speckleNormalizedResidual n σ f i y •
              (equispacedRectScore k n h x i - equispacedRectScore k n h x' i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_add, add_sub_cancel]
      have htail_norm :
          ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y •
            (equispacedRectScore k n h x i - equispacedRectScore k n h x' i)‖ ≤
            (1 / ((n ^ 4 : ℕ) * h)) * Sabs y := by
        refine (norm_sum_le _ _).trans ?_
        dsimp [Sabs]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, mul_comm (1 / ((n ^ 4 : ℕ) * h))]
        exact mul_le_mul_of_nonneg_left (hscore_x i) (abs_nonneg _)
      rw [heq]; exact (norm_add_le _ _).trans (add_le_add le_rfl htail_norm)
    have hwt_bound : |∑ i : Fin n, speckleNormalizedResidual n σ f i y *
        equispacedRectWeight k n h x i| ≤ a₂ * Z y + a₃ * Sabs y := by
      have hnh_pos : 0 < (n : ℝ) * h := by linarith
      have hZ_ge : (Real.sqrt ((n : ℝ) * h))⁻¹ *
          ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x' i‖ ≤
          Z y := Finset.le_sup' (fun x'' ↦ (Real.sqrt ((n : ℝ) * h))⁻¹ *
        ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y • equispacedRectScore k n h x'' i‖) hx'
      refine hwt_le.trans ((mul_le_mul_of_nonneg_left hnorm_split (by positivity)).trans ?_)
      rw [mul_add]; refine add_le_add ?_ (le_of_eq (by dsimp [a₃]; push_cast; ring))
      calc
        ((lpeEigenLower k)⁻¹ / ((n : ℝ) * h)) *
            ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y •
              equispacedRectScore k n h x' i‖ =
            a₂ * ((Real.sqrt ((n : ℝ) * h))⁻¹ *
              ‖∑ i : Fin n, speckleNormalizedResidual n σ f i y •
                equispacedRectScore k n h x' i‖) := by
          dsimp [a₂]
          field_simp [hnh_pos.ne', (Real.sqrt_pos.mpr hnh_pos).ne']
          rw [Real.sq_sqrt hnh_pos.le]; ring
        _ ≤ a₂ * Z y := mul_le_mul_of_nonneg_left hZ_ge (by dsimp [a₂]; positivity)
    have hsq_bound : |speckleSqEstimator β n σ h y x - f x ^ 2| ≤ h_low * g y := by
      have hg_eq : h_low * g y = C_bias * h ^ β + max 1 (σ ^ 2) * (a₂ * Z y + a₃ * Sabs y) := by
        dsimp [g]; field_simp [hh₀.ne']
      rw [hg_eq, hdec]; refine (abs_add_le _ _).trans (add_le_add hbias_x ?_)
      rw [abs_mul, abs_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
      exact mul_le_mul_of_nonneg_left hwt_bound (le_trans zero_le_one (le_max_left _ _))
    exact hsqrt_le.trans ((div_le_iff₀ hh₀).mpr (by linarith))
  have hrisk := lInfRiskOnUnit_le_of_integrable hg_int (ae_of_all _ hg_nn) (ae_of_all _ hpt_bound)
  have hSabs_exp : ∫ y, Sabs y ∂P ≤ 4 * (n : ℝ) := by
    have hsum : ∫ y, Sabs y ∂P = ∑ i : Fin n, ∫ y, |speckleNormalizedResidual n σ f i y| ∂P :=
      integral_finsetSum Finset.univ fun i _ ↦
        (hasSubexponentialMGF_speckleNormalizedResidual hn1 σ hh₀.le hf i).integrable.abs
    have hterm : ∀ i : Fin n, ∫ y, |speckleNormalizedResidual n σ f i y| ∂P ≤ 4 :=
      integral_abs_speckleNormalizedResidual_le hn1 σ hh₀.le hf
    rw [hsum]
    calc ∑ i : Fin n, ∫ y, |speckleNormalizedResidual n σ f i y| ∂P ≤ ∑ _ : Fin n, (4 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 4 * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hlin : ∫ y, g y ∂P = (C_bias * h ^ β + max 1 (σ ^ 2) *
      (a₂ * ∫ y, Z y ∂P + a₃ * ∫ y, Sabs y ∂P)) / h_low := by
    have h1 : Integrable (fun _ : Fin n → ℝ ↦ C_bias * h ^ β) P := integrable_const _
    have haZ := hZ_int.const_mul a₂; have haS := hSabs_int.const_mul a₃
    have h2 : Integrable (fun y : Fin n → ℝ ↦ max 1 (σ ^ 2) * (a₂ * Z y + a₃ * Sabs y)) P :=
      (haZ.add haS).const_mul _
    calc ∫ y, (C_bias * h ^ β + max 1 (σ ^ 2) * (a₂ * Z y + a₃ * Sabs y)) / h_low ∂P
        = (∫ y, (C_bias * h ^ β + max 1 (σ ^ 2) * (a₂ * Z y + a₃ * Sabs y)) ∂P) / h_low :=
            integral_div h_low _
      _ = ((∫ _ : Fin n → ℝ, C_bias * h ^ β ∂P) +
            ∫ y, max 1 (σ ^ 2) * (a₂ * Z y + a₃ * Sabs y) ∂P) / h_low := by
            rw [integral_add h1 h2]
      _ = (C_bias * h ^ β + max 1 (σ ^ 2) * (a₂ * ∫ y, Z y ∂P + a₃ * ∫ y, Sabs y ∂P)) / h_low := by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
              integral_add haZ haS, integral_const_mul, integral_const_mul]
  have hg_exp : ∫ y, g y ∂P ≤ C₁ * h ^ β +
      C₂ * max 1 (σ ^ 2) * Real.sqrt (Real.log n / ((n : ℝ) * h)) +
      C₃ * max 1 (σ ^ 2) / ((n : ℝ) ^ 4 * h ^ 2) := by
    rw [hlin]
    have hM_nn : 0 ≤ max 1 (σ ^ 2) := le_trans zero_le_one (le_max_left _ _)
    have ha2_nn : 0 ≤ a₂ := by dsimp [a₂]; positivity
    have ha3_nn : 0 ≤ a₃ := by dsimp [a₃]; positivity
    have hdiv_sqrt : (Real.sqrt ((n : ℝ) * h))⁻¹ * Real.sqrt (Real.log n) =
        Real.sqrt (Real.log n / ((n : ℝ) * h)) := by
      rw [Real.sqrt_div (Real.log_natCast_nonneg n), div_eq_inv_mul, mul_comm]
    have hn_pos : (0 : ℝ) < n := by positivity
    calc (C_bias * h ^ β + max 1 (σ ^ 2) * (a₂ * ∫ y, Z y ∂P + a₃ * ∫ y, Sabs y ∂P)) / h_low ≤
          (C_bias * h ^ β + max 1 (σ ^ 2) *
            (a₂ * (C_sup * Real.sqrt (Real.log n)) + a₃ * (4 * (n : ℝ)))) / h_low := by gcongr
      _ = C₁ * h ^ β + C₂ * max 1 (σ ^ 2) * Real.sqrt (Real.log n / ((n : ℝ) * h)) +
            C₃ * max 1 (σ ^ 2) / ((n : ℝ) ^ 4 * h ^ 2) := by
          dsimp [C₁, C₂, C₃, a₂, a₃]; rw [← hdiv_sqrt]
          field_simp [hh₀.ne', hn_pos.ne', hh_pos.ne']; ring
  exact hrisk.trans (ENNReal.ofReal_le_ofReal hg_exp)

end DiscretizationAndConcentration

/-! ### 4. Bandwidth Choice and `thm:l_infty` Upper Bound (`L294–300`, `L1553–1558`) -/
section MinimaxUpperBound

/-- Optimal $L^\infty$ bandwidth `h_n = c_k * (max 1 (σ^4) * log n / n)^{1 / (2β + 1)}`. -/
def speckleBandwidthLInf (β : ℝ) (n : ℕ) (σ : ℝ) : ℝ :=
  lpeMinEffectiveSample (Real.holderOrder β) *
    (max 1 (σ ^ 4) * Real.log n / n) ^ (1 / (2 * β + 1))
/-- Definitional unfolding of `speckleBandwidthLInf`. -/
theorem speckleBandwidthLInf_def (β : ℝ) (n : ℕ) (σ : ℝ) :
    speckleBandwidthLInf β n σ =
      lpeMinEffectiveSample (Real.holderOrder β) *
        (max 1 (σ ^ 4) * Real.log n / n) ^ (1 / (2 * β + 1)) := rfl
/-- Pointwise evaluation of `speckleBandwidthLInf`. -/
@[simp, grind =]
theorem speckleBandwidthLInf_apply (β : ℝ) (n : ℕ) (σ : ℝ) :
    speckleBandwidthLInf β n σ =
      lpeMinEffectiveSample (Real.holderOrder β) *
        (max 1 (σ ^ 4) * Real.log n / n) ^ (1 / (2 * β + 1)) := rfl

/-- Positivity of `speckleBandwidthLInf β n σ` for `2 ≤ n`. -/
theorem speckleBandwidthLInf_pos (β : ℝ) {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    0 < speckleBandwidthLInf β n σ := by
  rw [speckleBandwidthLInf_apply]
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hr_pos : 0 < max 1 (σ ^ 4) * Real.log n / n :=
    div_pos (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hlog) (by positivity)
  exact mul_pos (lpeMinEffectiveSample_pos _) (Real.rpow_pos_of_pos hr_pos _)

private lemma lpeMinEffectiveSample_le_mul_bandwidth {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 4 ≤ n)
    (σ : ℝ) :
    lpeMinEffectiveSample (Real.holderOrder β) ≤ (n : ℝ) * speckleBandwidthLInf β n σ := by
  rw [speckleBandwidthLInf_apply]
  have hlog : 1 ≤ Real.log n :=
    one_lt_log_four.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hbase : 1 ≤ (n : ℝ) ^ (2 * β + 1) * (max 1 (σ ^ 4) * Real.log n / n) := by
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [Real.rpow_add hn_pos, Real.rpow_one,
      show (n : ℝ) ^ (2 * β) * (n : ℝ) * (max 1 (σ ^ 4) * Real.log n / n) =
        (n : ℝ) ^ (2 * β) * (max 1 (σ ^ 4) * Real.log n) by field_simp [hn_pos.ne']]
    have h1 : 1 ≤ (n : ℝ) ^ (2 * β) := Real.one_le_rpow hn1 (by linarith)
    have h2 : 1 ≤ max 1 (σ ^ 4) * Real.log n :=
      one_le_mul_of_one_le_of_one_le (le_max_left _ _) hlog
    nlinarith
  have hr_nn : 0 ≤ max 1 (σ ^ 4) * Real.log n / n := by positivity
  have hfac : 1 ≤ (n : ℝ) * (max 1 (σ ^ 4) * Real.log n / n) ^ (1 / (2 * β + 1)) := by
    conv_rhs => arg 1; rw [← show ((n : ℝ) ^ (2 * β + 1)) ^ (1 / (2 * β + 1)) = n by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith), Real.rpow_one]]
    rw [← Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hr_nn]
    exact Real.one_le_rpow hbase (by positivity)
  calc lpeMinEffectiveSample (Real.holderOrder β) ≤ lpeMinEffectiveSample (Real.holderOrder β) *
        ((n : ℝ) * (max 1 (σ ^ 4) * Real.log n / n) ^ (1 / (2 * β + 1))) :=
      le_mul_of_one_le_right (lpeMinEffectiveSample_pos _).le hfac
    _ = (n : ℝ) * (lpeMinEffectiveSample (Real.holderOrder β) *
        (max 1 (σ ^ 4) * Real.log n / n) ^ (1 / (2 * β + 1))) := by ring

private lemma log_le_mul_bandwidth {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 4 ≤ n) (σ : ℝ) :
    Real.log n ≤ (n : ℝ) * speckleBandwidthLInf β n σ := by
  rw [speckleBandwidthLInf_apply]
  have hlog1 : 1 ≤ Real.log n :=
    one_lt_log_four.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlog_le_n : Real.log n ≤ n :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hpow_log : Real.log n ^ (2 * β / (2 * β + 1)) ≤ (n : ℝ) ^ (2 * β / (2 * β + 1)) :=
    Real.rpow_le_rpow (by linarith) hlog_le_n (by positivity)
  have hmax1 : 1 ≤ max 1 (σ ^ 4) ^ (1 / (2 * β + 1)) :=
    Real.one_le_rpow (le_max_left _ _) (by positivity)
  have hck1 : 1 ≤ lpeMinEffectiveSample (Real.holderOrder β) :=
    (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left 4 _)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsplit : (n : ℝ) * (max 1 (σ ^ 4) * Real.log n / n) ^ (1 / (2 * β + 1)) =
      max 1 (σ ^ 4) ^ (1 / (2 * β + 1)) * ((n : ℝ) ^ (2 * β / (2 * β + 1)) *
        Real.log n ^ (1 / (2 * β + 1))) := by
    rw [Real.div_rpow (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (by linarith)) hn_pos.le,
      Real.mul_rpow (le_trans zero_le_one (le_max_left _ _)) (by linarith)]
    have hnp : (n : ℝ) / (n : ℝ) ^ (1 / (2 * β + 1)) = (n : ℝ) ^ (2 * β / (2 * β + 1)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hn_pos]; congr 1; field_simp [(by linarith : 2 * β + 1 ≠ 0)]; ring
    rw [← hnp]; ring
  have hprod_nn : 0 ≤ (n : ℝ) ^ (2 * β / (2 * β + 1)) * Real.log n ^ (1 / (2 * β + 1)) :=
    mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg (by linarith) _)
  calc Real.log n = Real.log n ^ (2 * β / (2 * β + 1)) * Real.log n ^ (1 / (2 * β + 1)) := by
        rw [← Real.rpow_add (by linarith), show 2 * β / (2 * β + 1) + 1 / (2 * β + 1) = 1 by
          field_simp [(by linarith : 2 * β + 1 ≠ 0)], Real.rpow_one]
    _ ≤ (n : ℝ) ^ (2 * β / (2 * β + 1)) * Real.log n ^ (1 / (2 * β + 1)) :=
        mul_le_mul_of_nonneg_right hpow_log (Real.rpow_nonneg (by linarith) _)
    _ ≤ max 1 (σ ^ 4) ^ (1 / (2 * β + 1)) *
          ((n : ℝ) ^ (2 * β / (2 * β + 1)) * Real.log n ^ (1 / (2 * β + 1))) :=
        le_mul_of_one_le_left hprod_nn hmax1
    _ ≤ lpeMinEffectiveSample (Real.holderOrder β) *
          (max 1 (σ ^ 4) ^ (1 / (2 * β + 1)) *
            ((n : ℝ) ^ (2 * β / (2 * β + 1)) * Real.log n ^ (1 / (2 * β + 1)))) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity) hprod_nn) hck1
    _ = (n : ℝ) * (lpeMinEffectiveSample (Real.holderOrder β) *
          (max 1 (σ ^ 4) * Real.log n / n) ^ (1 / (2 * β + 1))) := by rw [← hsplit]; ring

private lemma rpow_neg_three_halves_le_rate {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 4 ≤ n) (σ : ℝ) :
    (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (max 1 (σ ^ 4) * Real.log n / n) ^ (β / (2 * β + 1)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog1 : 1 ≤ Real.log n :=
    one_lt_log_four.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hr_ge : (n : ℝ)⁻¹ ≤ max 1 (σ ^ 4) * Real.log n / n := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by nlinarith [le_max_left (1 : ℝ) (σ ^ 4), hlog1]) hn_pos.le
  have hrate_lt : β / (2 * β + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  have hn32 : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hinv_half : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n : ℝ)⁻¹ ^ (β / (2 * β + 1)) := by
    rw [Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  exact hn32.trans (hinv_half.trans (Real.rpow_le_rpow (by positivity) hr_ge (by positivity)))

/-- **Non-asymptotic speckle $L^\infty$ minimax upper bound**: for all `0 < h_low`, `0 < β`,
`0 < L`, `n ≥ 4`, and `σ ^ 4 ≤ n`, the minimax risk is bounded by
`C * (max 1 (σ ^ 4) * log n / n) ^ (β / (2 * β + 1))` with `C > 0` depending only on
`h_low, β, L`. -/
theorem speckleMinimaxRiskLInf_upper_nonasymptotic {h_low β L : ℝ} (hh₀ : 0 < h_low)
    (hβ : 0 < β) (hL : 0 < L) :
    ∃ C > 0, ∀ {n : ℕ}, 4 ≤ n → ∀ {σ : ℝ}, σ ^ 4 ≤ (n : ℝ) →
      speckleMinimaxRiskLInf n σ h_low β L ≤
        ENNReal.ofReal (C * (max 1 (σ ^ 4) * Real.log n / n) ^ (β / (2 * β + 1))) := by
  set k := Real.holderOrder β
  obtain ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, hrisk_est⟩ :=
    exists_lInfRiskOnUnit_speckleLpeEstimatorLInf_le hh₀ hβ hL
  let c_k : ℝ := lpeMinEffectiveSample k
  have hck_pos : 0 < c_k := lpeMinEffectiveSample_pos k
  let C : ℝ := max ((2 * c_k) ^ β) (C₁ * c_k ^ β + C₂ * (Real.sqrt c_k)⁻¹ + C₃)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {n} hn {σ} hσ4 ↦ ?_⟩
  let r : ℝ := max 1 (σ ^ 4) * Real.log n / n
  have hn2 : 2 ≤ n := by omega
  have hlog1 : 1 ≤ Real.log n :=
    one_lt_log_four.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hr_pos : 0 < r :=
    div_pos (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (by linarith)) (by positivity)
  let h : ℝ := speckleBandwidthLInf β n σ
  have hh_pos : 0 < h := speckleBandwidthLInf_pos β hn2 σ
  rcases le_or_gt h (1 / 2) with hh_half | hh_gt
  · have hnh := lpeMinEffectiveSample_le_mul_bandwidth hβ hn σ
    have hlog := log_le_mul_bandwidth hβ hn σ
    have hnh1 : 1 ≤ (n : ℝ) * h := by linarith [(le_max_left 4 _ : 4 ≤ c_k).trans hnh]
    have hminimax : speckleMinimaxRiskLInf n σ h_low β L ≤
        ENNReal.ofReal (C₁ * h ^ β +
          C₂ * max 1 (σ ^ 2) * Real.sqrt (Real.log n / ((n : ℝ) * h)) +
          C₃ * max 1 (σ ^ 2) / ((n : ℝ) ^ 4 * h ^ 2)) := by
      rw [speckleMinimaxRiskLInf_def]
      exact iInf₂_le_of_le (speckleLpeEstimatorLInf β n σ h)
        (measurable_speckleLpeEstimatorLInf β n σ h)
        (iSup₂_le fun f hf ↦ hrisk_est hn2 hh_pos hh_half hnh hlog hf)
    have hM_eq_sqrt : max 1 (σ ^ 2) = Real.sqrt (max 1 (σ ^ 4)) := by
      rw [← Real.sqrt_sq (le_trans zero_le_one (le_max_left _ _))]; congr 1
      rcases le_total 1 (σ ^ 2) with h1 | h1
      · have h14 : 1 ≤ σ ^ 4 := by nlinarith
        rw [max_eq_right h1, max_eq_right h14]; ring
      · have h14 : σ ^ 4 ≤ 1 := by nlinarith [sq_nonneg σ]
        rw [max_eq_left h1, max_eq_left h14]; norm_num
    have hterm1 : h ^ β = c_k ^ β * r ^ (β / (2 * β + 1)) := by
      dsimp [h, speckleBandwidthLInf, c_k, r]
      rw [Real.mul_rpow hck_pos.le (Real.rpow_nonneg hr_pos.le _), ← Real.rpow_mul hr_pos.le]
      congr 2; ring
    have hterm2 : max 1 (σ ^ 2) * Real.sqrt (Real.log n / ((n : ℝ) * h)) =
        (Real.sqrt c_k)⁻¹ * r ^ (β / (2 * β + 1)) := by
      rw [hM_eq_sqrt, ← Real.sqrt_mul (le_trans zero_le_one (le_max_left _ _)),
        show max 1 (σ ^ 4) * (Real.log n / ((n : ℝ) * h)) = r / h by dsimp [r]; ring]
      have hr_div : r / h = c_k⁻¹ * r ^ (2 * β / (2 * β + 1)) := by
        calc r / h = c_k⁻¹ * (r ^ (1 : ℝ) / r ^ (1 / (2 * β + 1))) := by
              rw [Real.rpow_one]; dsimp [h, speckleBandwidthLInf, c_k]; ring
          _ = c_k⁻¹ * r ^ (1 - 1 / (2 * β + 1)) := by rw [← Real.rpow_sub hr_pos]
          _ = c_k⁻¹ * r ^ (2 * β / (2 * β + 1)) := by
              congr 2; field_simp [(by linarith : 2 * β + 1 ≠ 0)]; ring
      rw [hr_div, Real.sqrt_mul (inv_nonneg.mpr hck_pos.le), Real.sqrt_inv]
      simp_rw [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul hr_pos.le]; congr 2; ring
    have hterm3 : max 1 (σ ^ 2) / ((n : ℝ) ^ 4 * h ^ 2) ≤ r ^ (β / (2 * β + 1)) := by
      have hM_le_sqrt_n : max 1 (σ ^ 2) ≤ Real.sqrt n := by
        rw [hM_eq_sqrt]; exact Real.sqrt_le_sqrt (max_le (by exact_mod_cast (by omega : 1 ≤ n)) hσ4)
      have hden_ge : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 * h ^ 2 := by
        calc (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * 1 ^ 2 := by ring
          _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) * h) ^ 2 := by gcongr
          _ = (n : ℝ) ^ 4 * h ^ 2 := by ring
      have hn32 : Real.sqrt n / (n : ℝ) ^ 2 = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hn_pos : (0 : ℝ) < n := by positivity
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]
        congr 1; norm_num
      calc max 1 (σ ^ 2) / ((n : ℝ) ^ 4 * h ^ 2) ≤ Real.sqrt n / (n : ℝ) ^ 2 :=
            div_le_div₀ (Real.sqrt_nonneg _) hM_le_sqrt_n (by positivity) hden_ge
        _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := hn32
        _ ≤ r ^ (β / (2 * β + 1)) := rpow_neg_three_halves_le_rate hβ hn σ
    refine hminimax.trans (ENNReal.ofReal_le_ofReal ?_)
    calc C₁ * h ^ β + C₂ * max 1 (σ ^ 2) * Real.sqrt (Real.log n / ((n : ℝ) * h)) +
          C₃ * max 1 (σ ^ 2) / ((n : ℝ) ^ 4 * h ^ 2) ≤
          C₁ * (c_k ^ β * r ^ (β / (2 * β + 1))) +
            C₂ * ((Real.sqrt c_k)⁻¹ * r ^ (β / (2 * β + 1))) +
            C₃ * r ^ (β / (2 * β + 1)) := by
          rw [hterm1, mul_assoc C₂, hterm2, mul_div_assoc C₃]; gcongr
      _ = (C₁ * c_k ^ β + C₂ * (Real.sqrt c_k)⁻¹ + C₃) * r ^ (β / (2 * β + 1)) := by ring
      _ ≤ C * r ^ (β / (2 * β + 1)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr_pos.le _)
  · have htriv : speckleMinimaxRiskLInf n σ h_low β L ≤ 1 :=
      speckleMinimaxRiskLInf_le_one n σ hh₀.le
    have hpow_gt : (1 / (2 * c_k)) ^ β < r ^ (β / (2 * β + 1)) := by
      have hdiv : 1 / (2 * c_k) < r ^ (1 / (2 * β + 1)) := by
        dsimp [h, speckleBandwidthLInf, c_k] at hh_gt
        exact (div_lt_iff₀' (by positivity)).mpr (by linarith)
      have hpow := Real.rpow_lt_rpow (by positivity) hdiv hβ
      rwa [← Real.rpow_mul hr_pos.le,
        show (1 / (2 * β + 1)) * β = β / (2 * β + 1) by ring] at hpow
    have h1_le : 1 ≤ C * r ^ (β / (2 * β + 1)) := by
      have h2k_eq : (2 * c_k) ^ β * (1 / (2 * c_k)) ^ β = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity), mul_one_div_cancel (by positivity),
          Real.one_rpow]
      calc 1 = (2 * c_k) ^ β * (1 / (2 * c_k)) ^ β := h2k_eq.symm
        _ ≤ (2 * c_k) ^ β * r ^ (β / (2 * β + 1)) :=
            mul_le_mul_of_nonneg_left hpow_gt.le (by positivity)
        _ ≤ C * r ^ (β / (2 * β + 1)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr_pos.le _)
    exact htriv.trans (ENNReal.one_le_ofReal.mpr h1_le)

/-- Real-valued (`toReal`) non-asymptotic speckle $L^\infty$ minimax upper bound. -/
theorem speckleMinimaxRiskLInf_toReal_upper_nonasymptotic {h_low β L : ℝ} (hh₀ : 0 < h_low)
    (hβ : 0 < β) (hL : 0 < L) :
    ∃ C > 0, ∀ {n : ℕ}, 4 ≤ n → ∀ {σ : ℝ}, σ ^ 4 ≤ (n : ℝ) →
      (speckleMinimaxRiskLInf n σ h_low β L).toReal ≤
        C * (max 1 (σ ^ 4) * Real.log n / n) ^ (β / (2 * β + 1)) := by
  obtain ⟨C, hC, hbd⟩ := speckleMinimaxRiskLInf_upper_nonasymptotic hh₀ hβ hL
  refine ⟨C, hC, fun {n} hn {σ} hσ4 ↦ ?_⟩
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hr_nn : 0 ≤ max 1 (σ ^ 4) * Real.log n / n := by positivity
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbd hn hσ4)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg hr_nn _)))

/-- **Non-asymptotic speckle $L^\infty$ minimax upper bound for `σ^4 ≤ n^(1-η)`**: there exist
`N₀(β, L, h_low, η) ≥ 4` and `C > 0` such that `speckleBandwidthLInf β n σ ≤ 1 / 2` and the
minimax `L^∞` risk is bounded by `C * (max 1 (σ^4) * log n / n)^{β/(2β+1)}` for all `n ≥ N₀`
and `σ ^ 4 ≤ n ^ (1 - η)`. -/
theorem speckleMinimaxRiskLInf_upper_of_le_rpow {h_low β L η : ℝ} (hh₀ : 0 < h_low)
    (hβ : 0 < β) (hL : 0 < L) (hη0 : 0 < η) :
    ∃ (N₀ : ℕ) (C : ℝ), 4 ≤ N₀ ∧ 0 < C ∧
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {σ : ℝ}, σ ^ 4 ≤ (n : ℝ) ^ (1 - η) →
        speckleBandwidthLInf β n σ ≤ 1 / 2 ∧
        (speckleMinimaxRiskLInf n σ h_low β L).toReal ≤
          C * (max 1 (σ ^ 4) * Real.log n / n) ^ (β / (2 * β + 1)) := by
  obtain ⟨C, hC_pos, hbd⟩ := speckleMinimaxRiskLInf_toReal_upper_nonasymptotic hh₀ hβ hL
  let c_k : ℝ := lpeMinEffectiveSample (Real.holderOrder β)
  have hck_pos : 0 < c_k := lpeMinEffectiveSample_pos _
  have hlim1 : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [Real.rpow_one]
  have hlimη : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ η) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hη0).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ max (Real.log n / n) (Real.log n / (n : ℝ) ^ η))
      atTop (𝓝 0) := by simpa only [max_self] using hlim1.max hlimη
  have hsmall : 0 < (1 / (2 * c_k)) ^ (2 * β + 1) := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hsmall))
  refine ⟨max 4 N₁, C, le_max_left 4 N₁, hC_pos, fun {n} hn {σ} hσ4 ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_left 4 N₁).trans hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hσ4_le_n : σ ^ 4 ≤ (n : ℝ) :=
    hσ4.trans ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans_eq (Real.rpow_one _))
  have hlog_nn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hr_le : max 1 (σ ^ 4) * Real.log n / n ≤
      max (Real.log n / n) (Real.log n / (n : ℝ) ^ η) := by
    rw [max_mul_of_nonneg _ _ hlog_nn, one_mul, div_eq_mul_inv, div_eq_mul_inv (Real.log n),
      div_eq_mul_inv (Real.log n), max_mul_of_nonneg _ _ (inv_nonneg.mpr hn_pos.le)]
    refine max_le_max le_rfl ?_
    calc σ ^ 4 * Real.log n * (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (1 - η) * Real.log n * (n : ℝ)⁻¹ := by gcongr
      _ = Real.log n * ((n : ℝ) ^ η)⁻¹ := by
          rw [Real.rpow_sub hn_pos, Real.rpow_one]; field_simp [hn_pos.ne']
  have hdist : max (Real.log n / n) (Real.log n / (n : ℝ) ^ η) < (1 / (2 * c_k)) ^ (2 * β + 1) := by
    have hbn := hN₁ n ((le_max_right 4 N₁).trans hn)
    have hnn : 0 ≤ max (Real.log n / n) (Real.log n / (n : ℝ) ^ η) :=
      le_max_of_le_left (div_nonneg hlog_nn hn_pos.le)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hbn
  have hh_half : speckleBandwidthLInf β n σ ≤ 1 / 2 := by
    rw [speckleBandwidthLInf_apply]
    have hpow : (max 1 (σ ^ 4) * Real.log n / n) ^ (1 / (2 * β + 1)) ≤
        ((1 / (2 * c_k)) ^ (2 * β + 1)) ^ (1 / (2 * β + 1)) :=
      Real.rpow_le_rpow (by positivity) (hr_le.trans hdist.le) (by positivity)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith), Real.rpow_one] at hpow
    exact (mul_le_mul_of_nonneg_left hpow hck_pos.le).trans_eq (by field_simp [hck_pos.ne'])
  exact ⟨hh_half, hbd hn4 hσ4_le_n⟩

/-- **Asymptotic speckle $L^\infty$ minimax upper bound**:
for `0 < h_low`, `0 < β`, `0 < L`, `0 < η`, and `σ n ^ 4 = o(n^{1 - η})`,
`(speckleMinimaxRiskLInf n (σ n) h_low β L).toReal ≤
C * (max 1 (σ n ^ 4) * log n / n)^{β / (2β + 1)}` eventually as `n → ∞`. -/
theorem speckleMinimaxRiskLInf_upper_of_isLittleO {h_low β L η : ℝ} (hh0 : 0 < h_low)
    (hβ : 0 < β) (hL : 0 < L) (hη0 : 0 < η) {σ : ℕ → ℝ}
    (hσ : (fun n ↦ σ n ^ 4) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - η))) :
    ∃ C > 0, ∀ᶠ n in atTop, (speckleMinimaxRiskLInf n (σ n) h_low β L).toReal ≤
      C * (max 1 (σ n ^ 4) * Real.log n / n) ^ (β / (2 * β + 1)) := by
  obtain ⟨N₀, C, _, hC_pos, hbd⟩ := speckleMinimaxRiskLInf_upper_of_le_rpow hh0 hβ hL hη0
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop N₀, hσ.bound zero_lt_one] with n hn hσb
  have hσ_le : σ n ^ 4 ≤ (n : ℝ) ^ (1 - η) := by
    rwa [Real.norm_of_nonneg (by positivity), one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hσb
  exact (hbd hn hσ_le).2

/-- `ENNReal.ofReal` form of the asymptotic speckle $L^\infty$ minimax upper bound. -/
theorem speckleMinimaxRiskLInf_le_ofReal_of_isLittleO {h_low β L η : ℝ} (hh0 : 0 < h_low)
    (hβ : 0 < β) (hL : 0 < L) (hη0 : 0 < η) {σ : ℕ → ℝ}
    (hσ : (fun n ↦ σ n ^ 4) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - η))) :
    ∃ C > 0, ∀ᶠ n in atTop, speckleMinimaxRiskLInf n (σ n) h_low β L ≤
      ENNReal.ofReal (C * (max 1 (σ n ^ 4) * Real.log n / n) ^ (β / (2 * β + 1))) := by
  obtain ⟨C, hC_pos, hev⟩ := speckleMinimaxRiskLInf_upper_of_isLittleO hh0 hβ hL hη0 hσ
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hev] with n hn
  have hfin : speckleMinimaxRiskLInf n (σ n) h_low β L ≠ ⊤ :=
    ((speckleMinimaxRiskLInf_le_one n (σ n) hh0.le).trans_lt ENNReal.one_lt_top).ne
  exact (ENNReal.ofReal_toReal hfin).symm.trans_le (ENNReal.ofReal_le_ofReal hn)

/-- Intended-domain non-vacuity witness at `h_low = 1 / 4`, `β = 3 / 2`, `L = 1`, `η = 1 / 2`,
`σ ≡ 1`: exhibits a genuine non-constant Hölder function in `boundedHolderClass (1 / 4) (3 / 2) 1`,
verifies `σ_n^4 = o(n^{1 - η})`, and confirms the asymptotic `l_infty` minimax upper bound. -/
theorem speckleUpperLInfty_nonvacuity_witness :
    linearHolderWitness ∈ boundedHolderClass (1 / 4) (3 / 2) 1 ∧
      linearHolderWitness 0 ≠ linearHolderWitness 1 ∧
      ∃ C > 0, ∀ᶠ n in atTop,
        (speckleMinimaxRiskLInf n 1 (1 / 4) (3 / 2) 1).toReal ≤
          C * (max 1 ((1 : ℝ) ^ 4) * Real.log n / n) ^ ((3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) + 1)) := by
  have hσ : (fun _ : ℕ ↦ (1 : ℝ) ^ 4) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
    have h1 : Tendsto (fun n : ℕ ↦ ‖(n : ℝ) ^ (1 / 2 : ℝ)‖) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).congr fun n ↦
          (Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)).symm
    have h1' : Tendsto (fun n : ℕ ↦ ‖(n : ℝ) ^ (1 - (1 / 2 : ℝ))‖) atTop atTop := by
      simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using h1
    exact isLittleO_const_left.mpr (Or.inr h1')
  exact ⟨linearHolderWitness_mem_boundedHolderClass.1, linearHolderWitness_mem_boundedHolderClass.2,
    speckleMinimaxRiskLInf_upper_of_isLittleO (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hσ⟩

end MinimaxUpperBound

end Papers.arxiv_2409_16585

end
