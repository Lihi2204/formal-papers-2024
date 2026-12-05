/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Boyi Liu, Zhuoran Yang, Zhaoran
   Wang, Mengdi Wang, "Double Duality: Variational Primal-Dual Policy Optimization for
   Constrained Reinforcement Learning", arXiv:2402.10810 (v1), https://arxiv.org/abs/2402.10810v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_10810/README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Probability.MonteCarlo.Ergodicity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian Chi-Squared, Expectation Difference, and Total-Variation Bounds

Isotropic multivariate Gaussian divergence identities and expectation bounds used in the KNR
simulation and confidence-ball analyses:

1. Exact closed-form Pearson `χ²`-divergence between two isotropic multivariate Gaussians
   `𝒩(μ₁, σ² I)` and `𝒩(μ₂, σ² I)` (`lem:chi-square-distance`, repaired exponent `‖μ₁ - μ₂‖² / σ²`).
2. Expectation difference bound
   `𝔼_{𝒩₁}[g] - 𝔼_{𝒩₂}[g] ≤ exp(B² / σ²) * (‖μ₁ - μ₂‖ / σ) * √(𝔼_{𝒩₁}[g²])`
   for nonnegative `L²(𝒩₁)` functions when `‖μ₁‖, ‖μ₂‖ ≤ B` (`main.tex:1882-1910`).
3. Pinsker total-variation bound `tvDist(𝒩(μ₁, σ² I), 𝒩(μ₂, σ² I)) ≤ min (‖μ₁ - μ₂‖ / σ) 2` and
   the resulting bounded-function expectation difference bound (`main.tex:850`).

## Main declarations

* `Papers.arxiv_2402_10810.chiSqDiv_multivariateGaussian_iso`,
  `Papers.arxiv_2402_10810.toReal_chiSqDiv_multivariateGaussian_iso`: repaired Pearson
  `χ²`-divergence for isotropic Gaussians (`lem:chi-square-distance`).
* `Papers.arxiv_2402_10810.integrable_of_memLp_two_multivariateGaussian_iso`,
  `Papers.arxiv_2402_10810.integral_sub_integral_le_multivariateGaussian_iso`: expectation
  difference under two bounded-mean isotropic Gaussians (`main.tex:1882-1910`).
* `Papers.arxiv_2402_10810.tvDist_multivariateGaussian_iso_le`,
  `Papers.arxiv_2402_10810.abs_integral_sub_integral_le_multivariateGaussian_iso`: Gaussian TV
  and bounded expectation-difference bounds (`main.tex:850`).

## Source correspondence

Read against `main.tex` (`arXiv:2402.10810v1`, Section 4.1 and
Appendix E):
* Appendix E (`lem:chi-square-distance`, `main.tex:1852-1880`):
  `chiSqDiv_multivariateGaussian_iso`, `toReal_chiSqDiv_multivariateGaussian_iso`.
* Appendix E (`main.tex:1882-1910`):
  `integral_sub_integral_le_multivariateGaussian_iso`.
* Section 4.1 (`lem:simulation-lemma1`, `main.tex:850`):
  `tvDist_multivariateGaussian_iso_le`, `abs_integral_sub_integral_le_multivariateGaussian_iso`.

## Formalization Notes

* `lem:chi-square-distance` (`main.tex:1855`, also quoted at `1895`): the displayed formula had
  exponent `‖μ₁ - μ₂‖² / (2σ²)` instead of the true `‖μ₁ - μ₂‖² / σ²` obtained in its proof
  (`1877`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real InformationTheory TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2402_10810

section IsoGaussianHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private lemma posDef_sq_smul_one {σ : ℝ} (hσ : 0 < σ) :
    ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_pos hσ)

private lemma inv_sq_smul_one {σ : ℝ} (hσ : 0 < σ) :
    ((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ = (σ⁻¹ ^ 2) • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← mul_pow,
    mul_inv_cancel₀ hσ.ne', one_pow, one_smul]

private lemma inner_inv_sq_smul_one {σ : ℝ} (hσ : 0 < σ) (z : EuclideanSpace ℝ ι) :
    ⟪z, (((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹).toEuclideanLin z⟫ = ‖z‖ ^ 2 / σ ^ 2 := by
  have hone : (1 : Matrix ι ι ℝ).toEuclideanLin z = z := by
    ext i
    simp [Matrix.toEuclideanLin]
  rw [inv_sq_smul_one hσ, map_smul, LinearMap.smul_apply, hone, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inv_pow, div_eq_mul_inv, mul_comm]

omit [DecidableEq ι] in
private lemma norm_sq_sub_sub_eq (z μ₁ μ₂ : EuclideanSpace ℝ ι) :
    2 * ‖z - μ₂‖ ^ 2 - ‖z - μ₁‖ ^ 2 =
      ‖z - ((2 : ℝ) • μ₂ - μ₁)‖ ^ 2 - 2 * ‖μ₁ - μ₂‖ ^ 2 := by
  have h2 : z - ((2 : ℝ) • μ₂ - μ₁) = (z - μ₂) - (μ₂ - μ₁) := by module
  have h1 : z - μ₁ = (z - μ₂) + (μ₂ - μ₁) := by module
  rw [h2, h1, norm_sub_sq_real (z - μ₂) (μ₂ - μ₁), norm_add_sq_real (z - μ₂) (μ₂ - μ₁),
    norm_sub_rev μ₁ μ₂]
  ring

private lemma pdf_sq_div_pdf_eq {σ : ℝ} (hσ : 0 < σ) (μ₁ μ₂ z : EuclideanSpace ℝ ι) :
    let S := (σ ^ 2) • (1 : Matrix ι ι ℝ)
    multivariateGaussianPDFReal μ₂ S z ^ 2 / multivariateGaussianPDFReal μ₁ S z =
      Real.exp (‖μ₁ - μ₂‖ ^ 2 / σ ^ 2) *
        multivariateGaussianPDFReal ((2 : ℝ) • μ₂ - μ₁) S z := by
  dsimp only
  have hS : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef := posDef_sq_smul_one hσ
  simp only [multivariateGaussianPDFReal_def, inner_inv_sq_smul_one hσ]
  have hA : (0 : ℝ) < (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
      ((σ ^ 2) • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2) := by
    have hdet : 0 < ((σ ^ 2) • (1 : Matrix ι ι ℝ)).det := hS.det_pos
    positivity
  have hpow : ∀ (A E₁ E₂ : ℝ), A ≠ 0 →
      (A * E₂) ^ 2 / (A * E₁) = A * (E₂ ^ 2 / E₁) := fun A E₁ E₂ hA0 ↦ by
    field_simp [hA0]
  rw [hpow _ _ _ hA.ne', ← Real.exp_nat_mul, ← Real.exp_sub, mul_left_comm (Real.exp _)]
  congr 1
  rw [← Real.exp_add]
  congr 1
  have hs : 2 * ‖z - μ₂‖ ^ 2 - ‖z - μ₁‖ ^ 2 =
      ‖z - ((2 : ℝ) • μ₂ - μ₁)‖ ^ 2 - 2 * ‖μ₁ - μ₂‖ ^ 2 := norm_sq_sub_sub_eq z μ₁ μ₂
  have hne : σ ≠ 0 := hσ.ne'
  push_cast
  have h1 : 2 * (-(‖z - μ₂‖ ^ 2 / σ ^ 2) / 2) - -(‖z - μ₁‖ ^ 2 / σ ^ 2) / 2 =
      -(2 * ‖z - μ₂‖ ^ 2 - ‖z - μ₁‖ ^ 2) / (2 * σ ^ 2) := by
    field_simp [hne]; ring
  have h2 : ‖μ₁ - μ₂‖ ^ 2 / σ ^ 2 + -(‖z - ((2 : ℝ) • μ₂ - μ₁)‖ ^ 2 / σ ^ 2) / 2 =
      -(‖z - ((2 : ℝ) • μ₂ - μ₁)‖ ^ 2 - 2 * ‖μ₁ - μ₂‖ ^ 2) / (2 * σ ^ 2) := by
    field_simp [hne]; ring
  rw [h1, h2, hs]

private lemma lintegral_pdf_eq_one {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m : EuclideanSpace ℝ ι) :
    ∫⁻ z, multivariateGaussianPDF m S z ∂volume = 1 := by
  have huniv : (volume.withDensity (multivariateGaussianPDF m S)) Set.univ = 1 := by
    rw [← multivariateGaussian_eq_withDensity hS m, measure_univ]
  simpa [withDensity_apply _ MeasurableSet.univ] using huniv

private lemma lintegral_pdf_sq_div_pdf_eq {σ : ℝ} (hσ : 0 < σ) (μ₁ μ₂ : EuclideanSpace ℝ ι) :
    let S := (σ ^ 2) • (1 : Matrix ι ι ℝ)
    ∫⁻ z, ENNReal.ofReal
        (multivariateGaussianPDFReal μ₂ S z ^ 2 / multivariateGaussianPDFReal μ₁ S z)
      ∂volume = ENNReal.ofReal (Real.exp (‖μ₁ - μ₂‖ ^ 2 / σ ^ 2)) := by
  intro S
  have hS : S.PosDef := posDef_sq_smul_one hσ
  have hcongr : (fun z ↦ ENNReal.ofReal
      (multivariateGaussianPDFReal μ₂ S z ^ 2 / multivariateGaussianPDFReal μ₁ S z)) =
      fun z ↦ ENNReal.ofReal (Real.exp (‖μ₁ - μ₂‖ ^ 2 / σ ^ 2)) *
        multivariateGaussianPDF ((2 : ℝ) • μ₂ - μ₁) S z := by
    ext z
    rw [pdf_sq_div_pdf_eq hσ μ₁ μ₂ z, ENNReal.ofReal_mul (Real.exp_pos _).le,
      multivariateGaussianPDF_def]
  rw [hcongr, lintegral_const_mul _ (measurable_multivariateGaussianPDF _ _),
    lintegral_pdf_eq_one hS, mul_one]

private lemma pdfRatio_eq_exp_neg {σ : ℝ} (hσ : 0 < σ) (μ₁ μ₂ z : EuclideanSpace ℝ ι) :
    let S := (σ ^ 2) • (1 : Matrix ι ι ℝ)
    multivariateGaussianPDFReal μ₂ S z / multivariateGaussianPDFReal μ₁ S z =
      Real.exp (-(‖μ₁ - μ₂‖ ^ 2 / (2 * σ ^ 2) + ⟪μ₁ - μ₂, z - μ₁⟫ / σ ^ 2)) := by
  dsimp only
  have hS : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef := posDef_sq_smul_one hσ
  simp only [multivariateGaussianPDFReal_def, inner_inv_sq_smul_one hσ]
  have hA : (0 : ℝ) < (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
      ((σ ^ 2) • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2) := by
    have hdet : 0 < ((σ ^ 2) • (1 : Matrix ι ι ℝ)).det := hS.det_pos
    positivity
  rw [mul_div_mul_left _ _ hA.ne', ← Real.exp_sub]
  congr 1
  have hsq : ‖z - μ₂‖ ^ 2 - ‖z - μ₁‖ ^ 2 =
      2 * ⟪μ₁ - μ₂, z - μ₁⟫ + ‖μ₁ - μ₂‖ ^ 2 := by
    have h : z - μ₂ = (z - μ₁) + (μ₁ - μ₂) := by module
    rw [h, norm_add_sq_real, real_inner_comm (z - μ₁) (μ₁ - μ₂)]
    ring
  have hne : σ ≠ 0 := hσ.ne'
  calc -(‖z - μ₂‖ ^ 2 / σ ^ 2) / 2 - -(‖z - μ₁‖ ^ 2 / σ ^ 2) / 2
      = -(‖z - μ₂‖ ^ 2 - ‖z - μ₁‖ ^ 2) / (2 * σ ^ 2) := by field_simp [hne]; ring
    _ = -(2 * ⟪μ₁ - μ₂, z - μ₁⟫ + ‖μ₁ - μ₂‖ ^ 2) / (2 * σ ^ 2) := by rw [hsq]
    _ = -(‖μ₁ - μ₂‖ ^ 2 / (2 * σ ^ 2) + ⟪μ₁ - μ₂, z - μ₁⟫ / σ ^ 2) := by
        field_simp [hne]; ring

end IsoGaussianHelpers

section ChiSquaredDivergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Repaired `lem:chi-square-distance` (`main.tex:1852-1880`)**: the Pearson `χ²`-divergence
between two isotropic multivariate Gaussians `𝒩(μ₂, σ² I)` and `𝒩(μ₁, σ² I)` equals
`exp(‖μ₁ - μ₂‖² / σ²) - 1` (repairing the source typo `‖μ₁ - μ₂‖² / (2σ²)` in `1855`). -/
theorem chiSqDiv_multivariateGaussian_iso {σ : ℝ} (hσ : 0 < σ)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) :
    chiSqDiv (multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
        (multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) =
      ENNReal.ofReal (Real.exp (‖μ₁ - μ₂‖ ^ 2 / σ ^ 2) - 1) := by
  let S : Matrix ι ι ℝ := (σ ^ 2) • (1 : Matrix ι ι ℝ)
  have hS : S.PosDef := posDef_sq_smul_one hσ
  let N₁ := multivariateGaussian μ₁ S
  let N₂ := multivariateGaussian μ₂ S
  let p₁ := multivariateGaussianPDFReal μ₁ S
  let p₂ := multivariateGaussianPDFReal μ₂ S
  have hac : N₂ ≪ N₁ := multivariateGaussian_absolutelyContinuous_multivariateGaussian μ₂ μ₁ hS hS
  have hrn_div : N₂.rnDeriv N₁ =ᵐ[N₁] fun z ↦ N₂.rnDeriv volume z / N₁.rnDeriv volume z :=
    Measure.rnDeriv_eq_div
      (multivariateGaussian_absolutelyContinuous_volume μ₂ hS)
      (multivariateGaussian_absolutelyContinuous_volume μ₁ hS)
  have hrn₁ : N₁.rnDeriv volume =ᵐ[N₁] multivariateGaussianPDF μ₁ S :=
    (multivariateGaussian_absolutelyContinuous_volume μ₁ hS).ae_le
      (rnDeriv_multivariateGaussian hS μ₁)
  have hrn₂ : N₂.rnDeriv volume =ᵐ[N₁] multivariateGaussianPDF μ₂ S :=
    (multivariateGaussian_absolutelyContinuous_volume μ₁ hS).ae_le
      (rnDeriv_multivariateGaussian hS μ₂)
  have hrn_eq : N₂.rnDeriv N₁ =ᵐ[N₁] fun z ↦ ENNReal.ofReal (p₂ z / p₁ z) := by
    filter_upwards [hrn_div, hrn₁, hrn₂] with z hdiv h1 h2
    rw [hdiv, h1, h2, multivariateGaussianPDF_def, multivariateGaussianPDF_def,
      ENNReal.ofReal_div_of_pos (multivariateGaussianPDFReal_pos hS.det_pos μ₁ z)]
  have hchi : chiSqDiv N₂ N₁ =
      ∫⁻ z, ENNReal.ofReal ((p₂ z / p₁ z - 1) ^ 2) ∂N₁ := by
    rw [chiSqDiv_of_ac hac]
    refine lintegral_congr_ae ?_
    filter_upwards [hrn_eq] with z hz
    rw [hz, ENNReal.toReal_ofReal (div_nonneg (multivariateGaussianPDFReal_nonneg μ₂ S z)
      (multivariateGaussianPDFReal_nonneg μ₁ S z))]
  have hm_sq : Measurable (fun z ↦ ENNReal.ofReal ((p₂ z / p₁ z - 1) ^ 2)) :=
    (((measurable_multivariateGaussianPDFReal μ₂ S).div
      (measurable_multivariateGaussianPDFReal μ₁ S) |>.sub
      measurable_const).pow_const 2).ennreal_ofReal
  have hvol : chiSqDiv N₂ N₁ =
      ∫⁻ z, ENNReal.ofReal ((p₂ z / p₁ z - 1) ^ 2 * p₁ z) ∂volume := by
    rw [hchi]
    have hN1 : N₁ = volume.withDensity (multivariateGaussianPDF μ₁ S) :=
      multivariateGaussian_eq_withDensity hS μ₁
    rw [hN1, lintegral_withDensity_eq_lintegral_mul volume
      (measurable_multivariateGaussianPDF μ₁ S) hm_sq]
    refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_)
    rw [Pi.mul_apply, multivariateGaussianPDF_def,
      ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg μ₁ S z), mul_comm]
  have hpt : ∀ z,
      ENNReal.ofReal ((p₂ z / p₁ z - 1) ^ 2 * p₁ z) + ENNReal.ofReal (2 * p₂ z) =
        ENNReal.ofReal (p₂ z ^ 2 / p₁ z) + ENNReal.ofReal (p₁ z) := fun z ↦ by
    have hp₁ : 0 < p₁ z := multivariateGaussianPDFReal_pos hS.det_pos μ₁ z
    have hp₂ : 0 ≤ p₂ z := multivariateGaussianPDFReal_nonneg μ₂ S z
    rw [← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) hp₁.le) (by positivity),
      ← ENNReal.ofReal_add (div_nonneg (sq_nonneg _) hp₁.le) hp₁.le]
    congr 1
    field_simp [hp₁.ne']
    ring
  have hm₁ : Measurable (fun z ↦ ENNReal.ofReal ((p₂ z / p₁ z - 1) ^ 2 * p₁ z)) := by
    have hp1 : Measurable p₁ := measurable_multivariateGaussianPDFReal μ₁ S
    have hp2 : Measurable p₂ := measurable_multivariateGaussianPDFReal μ₂ S
    exact (((hp2.div hp1).sub measurable_const).pow_const 2 |>.mul hp1).ennreal_ofReal
  have hm₃ : Measurable (fun z ↦ ENNReal.ofReal (p₂ z ^ 2 / p₁ z)) :=
    (((measurable_multivariateGaussianPDFReal μ₂ S).pow_const 2).div
      (measurable_multivariateGaussianPDFReal μ₁ S)).ennreal_ofReal
  have hadd : chiSqDiv N₂ N₁ + 2 = ENNReal.ofReal (Real.exp (‖μ₁ - μ₂‖ ^ 2 / σ ^ 2)) + 1 := by
    have hsum := lintegral_congr_ae (ae_of_all volume hpt)
    rw [lintegral_add_left hm₁, lintegral_add_left hm₃] at hsum
    have h2p₂ : ∫⁻ z, ENNReal.ofReal (2 * p₂ z) ∂volume = 2 := by
      have hc : (fun z ↦ ENNReal.ofReal (2 * p₂ z)) =
          fun z ↦ 2 * multivariateGaussianPDF μ₂ S z := funext fun z ↦ by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, multivariateGaussianPDF_def]
      rw [hc, lintegral_const_mul _ (measurable_multivariateGaussianPDF _ _),
        lintegral_pdf_eq_one hS, mul_one]
    have h1p₁ : ∫⁻ z, ENNReal.ofReal (p₁ z) ∂volume = 1 := by
      simpa [p₁, multivariateGaussianPDF_def] using lintegral_pdf_eq_one hS μ₁
    rw [← hvol, h2p₂, lintegral_pdf_sq_div_pdf_eq hσ μ₁ μ₂, h1p₁] at hsum
    exact hsum
  have h1le : (1 : ℝ) ≤ Real.exp (‖μ₁ - μ₂‖ ^ 2 / σ ^ 2) :=
    Real.one_le_exp (div_nonneg (sq_nonneg _) (sq_nonneg σ))
  have h2eq : ENNReal.ofReal (Real.exp (‖μ₁ - μ₂‖ ^ 2 / σ ^ 2)) + 1 =
      ENNReal.ofReal (Real.exp (‖μ₁ - μ₂‖ ^ 2 / σ ^ 2) - 1) + 2 := by
    have lhs_eq : ENNReal.ofReal (Real.exp (‖μ₁ - μ₂‖ ^ 2 / σ ^ 2)) + 1 =
        ENNReal.ofReal (Real.exp (‖μ₁ - μ₂‖ ^ 2 / σ ^ 2) + 1) := by
      rw [ENNReal.ofReal_add (Real.exp_pos _).le zero_le_one, ENNReal.ofReal_one]
    have rhs_eq : ENNReal.ofReal (Real.exp (‖μ₁ - μ₂‖ ^ 2 / σ ^ 2) - 1) + 2 =
        ENNReal.ofReal ((Real.exp (‖μ₁ - μ₂‖ ^ 2 / σ ^ 2) - 1) + 2) := by
      rw [ENNReal.ofReal_add (sub_nonneg.2 h1le) zero_le_two, ENNReal.ofReal_ofNat]
    rw [lhs_eq, rhs_eq]
    congr 1
    ring
  rw [h2eq] at hadd
  exact (ENNReal.add_left_inj (by simp : (2 : ℝ≥0∞) ≠ ⊤)).1 hadd

/-- Real-valued form of `chiSqDiv_multivariateGaussian_iso`. -/
theorem toReal_chiSqDiv_multivariateGaussian_iso {σ : ℝ} (hσ : 0 < σ)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) :
    (chiSqDiv (multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
        (multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))).toReal =
      Real.exp (‖μ₁ - μ₂‖ ^ 2 / σ ^ 2) - 1 := by
  rw [chiSqDiv_multivariateGaussian_iso hσ μ₁ μ₂,
    ENNReal.toReal_ofReal (sub_nonneg.2 (Real.one_le_exp (div_nonneg (sq_nonneg _) (sq_nonneg σ))))]

end ChiSquaredDivergence

section ExpectationDifference

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma memLp_two_pdfRatio_iso {σ : ℝ} (hσ : 0 < σ) (μ₁ μ₂ : EuclideanSpace ℝ ι) :
    let S : Matrix ι ι ℝ := (σ ^ 2) • (1 : Matrix ι ι ℝ)
    MemLp (fun z ↦ multivariateGaussianPDFReal μ₂ S z / multivariateGaussianPDFReal μ₁ S z)
      2 (multivariateGaussian μ₁ S) := by
  intro S
  have hS : S.PosDef := posDef_sq_smul_one hσ
  let p₁ := multivariateGaussianPDFReal μ₁ S
  let p₂ := multivariateGaussianPDFReal μ₂ S
  have hm : Measurable (fun z ↦ p₂ z / p₁ z) :=
    (measurable_multivariateGaussianPDFReal μ₂ S).div (measurable_multivariateGaussianPDFReal μ₁ S)
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hcongr : (fun z ↦ ‖‖p₂ z / p₁ z‖ ^ 2‖ₑ) =
      fun z ↦ ENNReal.ofReal ((p₂ z / p₁ z) ^ 2) := funext fun z ↦ by
    rw [Real.norm_eq_abs, sq_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  rw [hcongr, multivariateGaussian_eq_withDensity hS μ₁,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_multivariateGaussianPDF μ₁ S)
      ((hm.pow_const 2).ennreal_ofReal)]
  have hmul : (fun z ↦ (multivariateGaussianPDF μ₁ S *
      fun z ↦ ENNReal.ofReal ((p₂ z / p₁ z) ^ 2)) z) =
      fun z ↦ ENNReal.ofReal (p₂ z ^ 2 / p₁ z) := funext fun z ↦ by
    have hp₁ : 0 < p₁ z := multivariateGaussianPDFReal_pos hS.det_pos μ₁ z
    rw [Pi.mul_apply, multivariateGaussianPDF_def, ← ENNReal.ofReal_mul (le_of_lt hp₁)]
    congr 1
    field_simp [hp₁.ne']
  rw [hmul, lintegral_pdf_sq_div_pdf_eq hσ μ₁ μ₂]
  exact ENNReal.ofReal_lt_top

private lemma withDensity_pdfRatio_iso {σ : ℝ} (hσ : 0 < σ) (μ₁ μ₂ : EuclideanSpace ℝ ι) :
    let S : Matrix ι ι ℝ := (σ ^ 2) • (1 : Matrix ι ι ℝ)
    multivariateGaussian μ₂ S =
      (multivariateGaussian μ₁ S).withDensity
        (fun z ↦ ENNReal.ofReal
          (multivariateGaussianPDFReal μ₂ S z / multivariateGaussianPDFReal μ₁ S z)) := by
  intro S
  have hS : S.PosDef := posDef_sq_smul_one hσ
  have hm : Measurable (fun z ↦ ENNReal.ofReal
      (multivariateGaussianPDFReal μ₂ S z / multivariateGaussianPDFReal μ₁ S z)) :=
    ((measurable_multivariateGaussianPDFReal μ₂ S).div
      (measurable_multivariateGaussianPDFReal μ₁ S)).ennreal_ofReal
  rw [multivariateGaussian_eq_withDensity hS μ₁, multivariateGaussian_eq_withDensity hS μ₂,
    ← withDensity_mul volume (measurable_multivariateGaussianPDF μ₁ S) hm]
  congr 1
  ext z
  have hp₁ : 0 < multivariateGaussianPDFReal μ₁ S z :=
    multivariateGaussianPDFReal_pos hS.det_pos μ₁ z
  rw [Pi.mul_apply, multivariateGaussianPDF_def, multivariateGaussianPDF_def,
    ← ENNReal.ofReal_mul hp₁.le, mul_div_cancel₀ _ hp₁.ne']

/-- Every `L²`-integrable function under `𝒩(μ₁, σ² I)` is `L¹`-integrable under `𝒩(μ₂, σ² I)`. -/
theorem integrable_of_memLp_two_multivariateGaussian_iso {σ : ℝ} (hσ : 0 < σ)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {g : EuclideanSpace ℝ ι → ℝ}
    (hg : MemLp g 2 (multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))) :
    Integrable g (multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  let S : Matrix ι ι ℝ := (σ ^ 2) • (1 : Matrix ι ι ℝ)
  let r : EuclideanSpace ℝ ι → ℝ≥0 := fun z ↦
    (multivariateGaussianPDFReal μ₂ S z / multivariateGaussianPDFReal μ₁ S z).toNNReal
  have hr_meas : Measurable r :=
    ((measurable_multivariateGaussianPDFReal μ₂ S).div
      (measurable_multivariateGaussianPDFReal μ₁ S)).real_toNNReal
  have hr_coe : (fun z ↦ (r z : ℝ≥0∞)) = fun z ↦ ENNReal.ofReal
      (multivariateGaussianPDFReal μ₂ S z / multivariateGaussianPDFReal μ₁ S z) := rfl
  rw [withDensity_pdfRatio_iso hσ μ₁ μ₂, ← hr_coe,
    integrable_withDensity_iff_integrable_smul hr_meas]
  have hmul : Integrable (fun z ↦ (r z : ℝ) * g z) (multivariateGaussian μ₁ S) := by
    refine ((memLp_two_pdfRatio_iso hσ μ₁ μ₂).integrable_mul hg).congr (ae_of_all _ fun z ↦ ?_)
    have hnn : 0 ≤ multivariateGaussianPDFReal μ₂ S z / multivariateGaussianPDFReal μ₁ S z :=
      div_nonneg (multivariateGaussianPDFReal_nonneg μ₂ S z)
        (multivariateGaussianPDFReal_nonneg μ₁ S z)
    simp [r, S, Real.coe_toNNReal _ hnn]
  simpa only [NNReal.smul_def, smul_eq_mul] using hmul

/-- **Expectation difference under two Gaussians (`main.tex:1882-1910`)**: for
`𝒩₁ = 𝒩(μ₁, σ² I)` and `𝒩₂ = 𝒩(μ₂, σ² I)` with `‖μ₁‖ ≤ B` and `‖μ₂‖ ≤ B`, and any
nonnegative `g ∈ L²(𝒩₁)`,
`∫ z, g z ∂𝒩₁ - ∫ z, g z ∂𝒩₂ ≤ exp(B² / σ²) * (‖μ₁ - μ₂‖ / σ) * √(∫ z, g z ^ 2 ∂𝒩₁)`. -/
theorem integral_sub_integral_le_multivariateGaussian_iso {σ B : ℝ} (hσ : 0 < σ)
    {μ₁ μ₂ : EuclideanSpace ℝ ι} (hμ₁ : ‖μ₁‖ ≤ B) (hμ₂ : ‖μ₂‖ ≤ B)
    {g : EuclideanSpace ℝ ι → ℝ} (hg_nn : ∀ z, 0 ≤ g z)
    (hg : MemLp g 2 (multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))) :
    ∫ z, g z ∂multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) -
        ∫ z, g z ∂multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) ≤
      Real.exp (B ^ 2 / σ ^ 2) * (‖μ₁ - μ₂‖ / σ) *
        Real.sqrt (∫ z, g z ^ 2 ∂multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  let S : Matrix ι ι ℝ := (σ ^ 2) • (1 : Matrix ι ι ℝ)
  have hS : S.PosDef := posDef_sq_smul_one hσ
  let N₁ := multivariateGaussian μ₁ S
  let N₂ := multivariateGaussian μ₂ S
  let p₁ := multivariateGaussianPDFReal μ₁ S
  let p₂ := multivariateGaussianPDFReal μ₂ S
  let r : EuclideanSpace ℝ ι → ℝ≥0 := fun z ↦ (p₂ z / p₁ z).toNNReal
  have hr_meas : Measurable r :=
    ((measurable_multivariateGaussianPDFReal μ₂ S).div
      (measurable_multivariateGaussianPDFReal μ₁ S)).real_toNNReal
  have hr_coe : (fun z ↦ (r z : ℝ≥0∞)) = fun z ↦ ENNReal.ofReal (p₂ z / p₁ z) := rfl
  have hint_g1 : Integrable g N₁ := hg.integrable one_le_two
  have hint_rg : Integrable (fun z ↦ g z * (p₂ z / p₁ z)) N₁ :=
    hg.integrable_mul (memLp_two_pdfRatio_iso hσ μ₁ μ₂)
  have hN2_int : ∫ z, g z ∂N₂ = ∫ z, g z * (p₂ z / p₁ z) ∂N₁ := by
    have hN2 : N₂ = N₁.withDensity (fun z ↦ (r z : ℝ≥0∞)) := by
      rw [hr_coe]
      exact withDensity_pdfRatio_iso hσ μ₁ μ₂
    rw [hN2, integral_withDensity_eq_integral_smul hr_meas g]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hnn : 0 ≤ p₂ z / p₁ z := div_nonneg (multivariateGaussianPDFReal_nonneg μ₂ S z)
      (multivariateGaussianPDFReal_nonneg μ₁ S z)
    simp [r, NNReal.smul_def, Real.coe_toNNReal _ hnn, mul_comm]
  have hdiff_eq : ∫ z, g z ∂N₁ - ∫ z, g z ∂N₂ = ∫ z, g z * (1 - p₂ z / p₁ z) ∂N₁ := by
    rw [hN2_int, ← integral_sub hint_g1 hint_rg]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    ring
  let u : ℝ := ‖μ₁ - μ₂‖ / σ
  let v : EuclideanSpace ℝ ι := (σ ^ 2)⁻¹ • (μ₁ - μ₂)
  let L : EuclideanSpace ℝ ι → ℝ := fun z ↦ ⟪μ₁ - μ₂, z - μ₁⟫ / σ ^ 2
  let y : EuclideanSpace ℝ ι → ℝ := fun z ↦ u ^ 2 / 2 + L z
  have hy_eq : ∀ z, 1 - p₂ z / p₁ z = 1 - Real.exp (-y z) := fun z ↦ by
    have hr := pdfRatio_eq_exp_neg hσ μ₁ μ₂ z
    change p₂ z / p₁ z =
      Real.exp (-(‖μ₁ - μ₂‖ ^ 2 / (2 * σ ^ 2) + ⟪μ₁ - μ₂, z - μ₁⟫ / σ ^ 2)) at hr
    rw [hr]
    congr 2
    dsimp only [y, u, L]
    field_simp [hσ.ne']
  have hL_mem : MemLp L 2 N₁ := by
    have hsub : MemLp (fun z : EuclideanSpace ℝ ι ↦ z - μ₁) 2 N₁ :=
      IsGaussian.memLp_two_id.sub (memLp_const μ₁)
    have hclm : MemLp (fun z : EuclideanSpace ℝ ι ↦
        ((σ ^ 2)⁻¹ • innerSL ℝ (μ₁ - μ₂)) (z - μ₁)) 2 N₁ :=
      hsub.continuousLinearMap_comp ((σ ^ 2)⁻¹ • innerSL ℝ (μ₁ - μ₂))
    refine hclm.ae_eq (ae_of_all _ fun z ↦ ?_)
    simp only [L, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      smul_eq_mul, div_eq_inv_mul]
  have hy_mem : MemLp y 2 N₁ := (memLp_const (u ^ 2 / 2)).add hL_mem
  have hpt : ∀ z, g z * (1 - p₂ z / p₁ z) ≤ g z * |y z| := fun z ↦ by
    rw [hy_eq z]
    refine mul_le_mul_of_nonneg_left ?_ (hg_nn z)
    have hexp : -y z + 1 ≤ Real.exp (-y z) := Real.add_one_le_exp (-y z)
    exact (by linarith : 1 - Real.exp (-y z) ≤ y z).trans (le_abs_self _)
  have hint_diff : Integrable (fun z ↦ g z * (1 - p₂ z / p₁ z)) N₁ := by
    refine (hint_g1.sub hint_rg).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [Pi.sub_apply]
    ring
  have hint_abs : Integrable (fun z ↦ g z * |y z|) N₁ := hg.integrable_mul hy_mem.abs
  have hmono : ∫ z, g z * (1 - p₂ z / p₁ z) ∂N₁ ≤ ∫ z, g z * |y z| ∂N₁ :=
    integral_mono hint_diff hint_abs hpt
  have hcs : ∫ z, g z * |y z| ∂N₁ ≤
      Real.sqrt (∫ z, g z ^ 2 ∂N₁) * Real.sqrt (∫ z, y z ^ 2 ∂N₁) := by
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by simp
    have hg' : MemLp g (ENNReal.ofReal 2) N₁ := by simpa only [h2] using hg
    have hy' : MemLp (fun z ↦ |y z|) (ENNReal.ofReal 2) N₁ := by
      have habs : MemLp (fun z ↦ |y z|) 2 N₁ := hy_mem.abs
      simpa only [h2] using habs
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ hg_nn) (ae_of_all _ fun z ↦ abs_nonneg (y z)) hg' hy'
    refine hhold.trans_eq ?_
    have hpow2 : ∀ (x : ℝ), 0 ≤ x → x ^ (2 : ℝ) = x ^ (2 : ℕ) :=
      fun x _ ↦ Real.rpow_natCast x 2
    have hfg : ∫ z, g z ^ (2 : ℝ) ∂N₁ = ∫ z, g z ^ 2 ∂N₁ :=
      integral_congr_ae (ae_of_all _ fun z ↦ hpow2 _ (hg_nn z))
    have hfy : ∫ z, |y z| ^ (2 : ℝ) ∂N₁ = ∫ z, y z ^ 2 ∂N₁ :=
      integral_congr_ae (ae_of_all _ fun z ↦ (hpow2 _ (abs_nonneg _)).trans (sq_abs _))
    rw [hfg, hfy, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hL_int : ∫ z, L z ∂N₁ = 0 := by
    have h1 : (fun z ↦ L z) = fun z ↦ ⟪v, z - μ₁⟫ := funext fun z ↦ by
      simp only [L, v, real_inner_smul_left, div_eq_inv_mul]
    have hint_sub : Integrable (fun z : EuclideanSpace ℝ ι ↦ z - μ₁) N₁ :=
      IsGaussian.integrable_id.sub (integrable_const μ₁)
    have h0 : ∫ z, z - μ₁ ∂N₁ = 0 := by
      rw [integral_sub (f := fun z ↦ z) IsGaussian.integrable_id (integrable_const μ₁),
        integral_id_multivariateGaussian, integral_const, probReal_univ, one_smul, sub_self]
    rw [h1, integral_inner hint_sub, h0, inner_zero_right]
  have hL2_int : ∫ z, L z ^ 2 ∂N₁ = u ^ 2 := by
    let Bmat : Matrix ι ι ℝ := Matrix.vecMulVec (μ₁ - μ₂).ofLp (μ₁ - μ₂).ofLp
    have hBsym : Bmat.IsHermitian := (Matrix.posSemidef_vecMulVec_self_star _).isHermitian
    have hptB : ∀ z, L z ^ 2 = (σ ^ 4)⁻¹ * ⟪z - μ₁, Bmat.toEuclideanLin (z - μ₁)⟫ := fun z ↦ by
      have hdot : ⟪z - μ₁, Bmat.toEuclideanLin (z - μ₁)⟫ = ⟪μ₁ - μ₂, z - μ₁⟫ ^ 2 := by
        have h1 : ⟪z - μ₁, Bmat.toEuclideanLin (z - μ₁)⟫ =
            (z - μ₁).ofLp ⬝ᵥ Bmat.mulVec (z - μ₁).ofLp := by
          simp [PiLp.inner_apply, dotProduct, mul_comm, Matrix.mulVec_sub]
        have hmul : Bmat.mulVec (z - μ₁).ofLp =
            ((μ₁ - μ₂).ofLp ⬝ᵥ (z - μ₁).ofLp) • (μ₁ - μ₂).ofLp := by
          ext i
          simp only [Bmat, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
            smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        have hsum : (μ₁ - μ₂).ofLp ⬝ᵥ (z - μ₁).ofLp = ⟪μ₁ - μ₂, z - μ₁⟫ := by
          simp [dotProduct, PiLp.inner_apply, mul_comm]
        rw [h1, hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm (z - μ₁).ofLp, hsum, sq]
      rw [hdot]
      dsimp only [L]
      ring
    rw [integral_congr_ae (ae_of_all _ hptB), integral_const_mul,
      integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id hBsym μ₁,
      integral_id_multivariateGaussian, sub_self, map_zero, inner_zero_right, add_zero,
      covMatrix_multivariateGaussian μ₁ hS.posSemidef]
    have htr : (Bmat * S).trace = σ ^ 2 * ‖μ₁ - μ₂‖ ^ 2 := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_vecMulVec, PiLp.norm_sq_eq_of_L2]
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [htr]
    dsimp only [u]
    field_simp [hσ.ne']
  have hy2_int : ∫ z, y z ^ 2 ∂N₁ = u ^ 2 * (1 + u ^ 2 / 4) := by
    have hy_exp : ∀ z, y z ^ 2 = ((u ^ 2 / 2) ^ 2 + u ^ 2 * L z) + L z ^ 2 := fun z ↦ by
      dsimp only [y]; ring
    have hintL : Integrable L N₁ := hL_mem.integrable one_le_two
    have hintL2 : Integrable (fun z ↦ L z ^ 2) N₁ := by
      have hmul : Integrable (fun z ↦ L z * L z) N₁ := hL_mem.integrable_mul hL_mem
      simpa only [sq] using hmul
    rw [integral_congr_ae (ae_of_all _ hy_exp),
      integral_add (f := fun z ↦ (u ^ 2 / 2) ^ 2 + u ^ 2 * L z)
        ((integrable_const _).add (hintL.const_mul _)) hintL2,
      integral_add (f := fun _ ↦ (u ^ 2 / 2) ^ 2) (integrable_const _) (hintL.const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, hL_int, mul_zero, add_zero, hL2_int]
    ring
  have hu_le : u ≤ 2 * B / σ := by
    have hnorm : ‖μ₁ - μ₂‖ ≤ 2 * B := (norm_sub_le μ₁ μ₂).trans (by linarith)
    exact div_le_div_of_nonneg_right hnorm hσ.le
  have hy2_bound : ∫ z, y z ^ 2 ∂N₁ ≤ (Real.exp (B ^ 2 / σ ^ 2) * u) ^ 2 := by
    rw [hy2_int]
    have hu4 : u ^ 2 / 4 ≤ B ^ 2 / σ ^ 2 := by
      have hu0 : 0 ≤ u := div_nonneg (norm_nonneg (μ₁ - μ₂)) hσ.le
      have hsq : u ^ 2 ≤ (2 * B / σ) ^ 2 := sq_le_sq' (by linarith) hu_le
      linarith [show (2 * B / σ) ^ 2 / 4 = B ^ 2 / σ ^ 2 by ring]
    have hexp1 : B ^ 2 / σ ^ 2 + 1 ≤ Real.exp (B ^ 2 / σ ^ 2) :=
      Real.add_one_le_exp (B ^ 2 / σ ^ 2)
    have hexp1' : 1 + B ^ 2 / σ ^ 2 ≤ Real.exp (B ^ 2 / σ ^ 2) := by linarith
    have hexp2 : Real.exp (B ^ 2 / σ ^ 2) ≤ (Real.exp (B ^ 2 / σ ^ 2)) ^ 2 :=
      le_self_pow₀ (Real.one_le_exp (by positivity)) (by norm_num)
    calc u ^ 2 * (1 + u ^ 2 / 4)
        ≤ u ^ 2 * (1 + B ^ 2 / σ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ u ^ 2 * (Real.exp (B ^ 2 / σ ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left (hexp1'.trans hexp2) (sq_nonneg _)
      _ = (Real.exp (B ^ 2 / σ ^ 2) * u) ^ 2 := by ring
  have hsqrt_y : Real.sqrt (∫ z, y z ^ 2 ∂N₁) ≤ Real.exp (B ^ 2 / σ ^ 2) * u :=
    Real.sqrt_le_iff.2 ⟨by positivity, hy2_bound⟩
  calc ∫ z, g z ∂N₁ - ∫ z, g z ∂N₂
      = ∫ z, g z * (1 - p₂ z / p₁ z) ∂N₁ := hdiff_eq
    _ ≤ ∫ z, g z * |y z| ∂N₁ := hmono
    _ ≤ Real.sqrt (∫ z, g z ^ 2 ∂N₁) * Real.sqrt (∫ z, y z ^ 2 ∂N₁) := hcs
    _ ≤ Real.sqrt (∫ z, g z ^ 2 ∂N₁) * (Real.exp (B ^ 2 / σ ^ 2) * u) :=
        mul_le_mul_of_nonneg_left hsqrt_y (Real.sqrt_nonneg _)
    _ = Real.exp (B ^ 2 / σ ^ 2) * (‖μ₁ - μ₂‖ / σ) * Real.sqrt (∫ z, g z ^ 2 ∂N₁) := by
        dsimp only [u]; ring

end ExpectationDifference

section GaussianTV

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Gaussian Total-Variation Bound (`main.tex:850`)**: by Pinsker's inequality and the
equal-covariance Gaussian KL formula,
`tvDist (𝒩(μ₁, σ² I)) (𝒩(μ₂, σ² I)) ≤ min (‖μ₁ - μ₂‖ / σ) 2`. -/
theorem tvDist_multivariateGaussian_iso_le {σ : ℝ} (hσ : 0 < σ)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) :
    tvDist (multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
        (multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) ≤
      min (‖μ₁ - μ₂‖ / σ) 2 := by
  let S : Matrix ι ι ℝ := (σ ^ 2) • (1 : Matrix ι ι ℝ)
  have hS : S.PosDef := posDef_sq_smul_one hσ
  let N₁ := multivariateGaussian μ₁ S
  let N₂ := multivariateGaussian μ₂ S
  have h2 : tvDist N₁ N₂ ≤ 2 := by
    calc tvDist N₁ N₂ ≤ N₁.real Set.univ + N₂.real Set.univ := tvDist_le_add
      _ = 2 := by simp [probReal_univ]; norm_num
  have hpinsker : etvDist N₁ N₂ ^ 2 ≤ 2 * klDiv N₁ N₂ := TauCeti.etvDist_sq_le_two_mul_klDiv
  have hkl : (klDiv N₁ N₂).toReal = 2⁻¹ * (‖μ₁ - μ₂‖ / σ) ^ 2 := by
    rw [toReal_klDiv_multivariateGaussian_same_cov μ₁ μ₂ hS, inner_inv_sq_smul_one hσ,
      norm_sub_rev μ₂ μ₁, div_pow]
  have hne_kl : klDiv N₁ N₂ ≠ ⊤ := klDiv_multivariateGaussian_ne_top hS hS
  have hsq : tvDist N₁ N₂ ^ 2 ≤ (‖μ₁ - μ₂‖ / σ) ^ 2 := by
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hne_kl) hpinsker
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat, hkl] at htoReal
    change tvDist N₁ N₂ ^ 2 ≤ 2 * (2⁻¹ * (‖μ₁ - μ₂‖ / σ) ^ 2) at htoReal
    linarith
  have hnorm : tvDist N₁ N₂ ≤ ‖μ₁ - μ₂‖ / σ := by
    have hu : 0 ≤ ‖μ₁ - μ₂‖ / σ := div_nonneg (norm_nonneg _) hσ.le
    nlinarith [tvDist_nonneg (μ := N₁) (ν := N₂), sq_nonneg (tvDist N₁ N₂ - ‖μ₁ - μ₂‖ / σ)]
  exact le_min hnorm h2

/-- **Bounded measurable expectation difference under two isotropic Gaussians (`main.tex:850`)**:
for measurable `h` with `|h z| ≤ M` everywhere,
`|∫ z, h z ∂𝒩(μ₁, σ² I) - ∫ z, h z ∂𝒩(μ₂, σ² I)| ≤ M * min (‖μ₁ - μ₂‖ / σ) 2`. -/
theorem abs_integral_sub_integral_le_multivariateGaussian_iso {σ M : ℝ} (hσ : 0 < σ)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {h : EuclideanSpace ℝ ι → ℝ} (hh : Measurable h)
    (hM : ∀ z, |h z| ≤ M) :
    |∫ z, h z ∂multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) -
        ∫ z, h z ∂multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ))| ≤
      M * min (‖μ₁ - μ₂‖ / σ) 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg (h 0)).trans (hM 0)
  calc |∫ z, h z ∂multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) -
          ∫ z, h z ∂multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ))|
      ≤ M * tvDist (multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
          (multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) :=
        abs_integral_sub_integral_le_mul_tvDist hh hM
    _ ≤ M * min (‖μ₁ - μ₂‖ / σ) 2 :=
        mul_le_mul_of_nonneg_left (tvDist_multivariateGaussian_iso_le hσ μ₁ μ₂) hM0

end GaussianTV

end Papers.arxiv_2402_10810
