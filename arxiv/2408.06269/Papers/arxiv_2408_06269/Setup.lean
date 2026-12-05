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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.MultivariateT.Basic
public import TauCeti.Probability.Distributions.MultivariateT.PDF

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Problem Setup and Likelihood Ratio Test for Isotropic Cauchy vs. Gaussian Testing

This module defines the binary hypothesis test between an $n$-dimensional isotropic Gaussian law
$\mathcal{N}(0, \sigma^2 I_n)$ and an $n$-dimensional isotropic Cauchy law
$\mathcal{C}(0, \gamma)$ ($\sigma, \gamma > 0$), formalizes the scaling reduction to
$(\xi / \sqrt{2}, 1)$ with $\xi = \sqrt{2}\sigma / \gamma$, and introduces the radial
likelihood ratio $\ell(r)$ and error probabilities from Section 2 and Section 4.1 of
Fahs, Abou-Faycal, and Issa (`arXiv:2408.06269v1`).

## Main declarations

* `Papers.«arxiv-2408.06269».xiParam`: dimensionless scale ratio $\xi = \sqrt{2}\sigma / \gamma$.
* `Papers.«arxiv-2408.06269».gaussianLaw`, `Papers.«arxiv-2408.06269».cauchyLaw`: canonical
  isotropic Gaussian and Cauchy (multivariate $t$ with $\nu = 1$) laws.
* `Papers.«arxiv-2408.06269».gaussianPDF`, `Papers.«arxiv-2408.06269».cauchyPDF`: closed-form
  densities and scaling pushforward lemmas.
* `Papers.«arxiv-2408.06269».radialLikelihoodRatio`, `Papers.«arxiv-2408.06269».etaZero`,
  `Papers.«arxiv-2408.06269».rMax`, `Papers.«arxiv-2408.06269».etaMax`: radial profile
  $\ell(r)$ and its critical thresholds.
* `Papers.«arxiv-2408.06269».lrtAcceptGaussian`, `Papers.«arxiv-2408.06269».pFalseAlarm`,
  `Papers.«arxiv-2408.06269».pMiss`, `Papers.«arxiv-2408.06269».pDetect`,
  `Papers.«arxiv-2408.06269».bayesError`: LRT acceptance region, error probabilities, scaling
  invariance, and monotonicity in $\eta$.

## Source correspondence

* `Arxiv.tex`:
  - Section 2 (`\label{sec:PF}`), Eq. `\eqref{NPdet}`, Eq. `\eqref{eq:cauchypdfn}`.
  - Section 4.1 (`Preliminaries`), Eq. `\eqref{eq:eta0}`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2408_06269

/-! ### Dimensionless parameter and canonical probability laws -/

/-- Dimensionless scale ratio `ξ = √2 * σ / γ`. -/
def xiParam (σ γ : ℝ) : ℝ :=
  Real.sqrt 2 * σ / γ

/-- Unfolding lemma for `xiParam`. -/
theorem xiParam_def (σ γ : ℝ) : xiParam σ γ = Real.sqrt 2 * σ / γ := by rfl

/-- Evaluation lemma for `xiParam`. -/
@[simp]
theorem xiParam_apply (σ γ : ℝ) : xiParam σ γ = Real.sqrt 2 * σ / γ := by rfl

/-- Positivity of `xiParam` for positive scale parameters. -/
theorem xiParam_pos {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) : 0 < xiParam σ γ := by
  rw [xiParam_apply]
  positivity

/-- Canonical `n`-dimensional isotropic Gaussian law `N(0, σ² Iₙ)` on `EuclideanSpace ℝ (Fin n)`. -/
def gaussianLaw (n : ℕ) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Unfolding lemma for `gaussianLaw`. -/
theorem gaussianLaw_def (n : ℕ) (σ : ℝ) :
    gaussianLaw n σ = multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by rfl

/-- Every isotropic Gaussian law is a probability measure. -/
theorem isProbabilityMeasure_gaussianLaw (n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (gaussianLaw n σ) := by
  rw [gaussianLaw_def]
  infer_instance

/-- Canonical `n`-dimensional isotropic Cauchy law `C(0, γ)` realized as `multivariateTMeasure`
with location `0`, scale matrix `γ² Iₙ`, and `ν = 1` degrees of freedom. -/
def cauchyLaw (n : ℕ) (γ : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.Probability.multivariateTMeasure 0 (γ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) 1

/-- Unfolding lemma for `cauchyLaw`. -/
theorem cauchyLaw_def (n : ℕ) (γ : ℝ) :
    cauchyLaw n γ =
      TauCeti.Probability.multivariateTMeasure 0 (γ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 := by
  rfl

/-- Positive definiteness of `c • 1` on `Fin n` for `0 < c`. -/
private lemma posDef_smul_one (n : ℕ) {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hc

/-- Every isotropic Cauchy law with `γ > 0` is a probability measure. -/
theorem isProbabilityMeasure_cauchyLaw (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    IsProbabilityMeasure (cauchyLaw n γ) := by
  rw [cauchyLaw_def]
  exact TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure 0 zero_lt_one
    (posDef_smul_one n (sq_pos_of_pos hγ)).posSemidef

/-- Lebesgue density of the isotropic Gaussian law `N(0, σ² Iₙ)`. -/
def gaussianPDF (n : ℕ) (σ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) y

/-- Unfolding lemma for `gaussianPDF`. -/
theorem gaussianPDF_def (n : ℕ) (σ : ℝ) :
    gaussianPDF n σ = fun y ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
        y := by
  rfl

/-- Lebesgue density of the isotropic Cauchy law `C(0, γ)`. -/
def cauchyPDF (n : ℕ) (γ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.Probability.multivariateTPDFReal 0 (γ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 y

/-- Unfolding lemma for `cauchyPDF`. -/
theorem cauchyPDF_def (n : ℕ) (γ : ℝ) :
    cauchyPDF n γ = fun y ↦
      TauCeti.Probability.multivariateTPDFReal 0 (γ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 y := by
  rfl

/-- Explicit closed form of `gaussianPDF` for `σ > 0`. -/
theorem gaussianPDF_eq (n : ℕ) {σ : ℝ} (hσ : 0 < σ) (y : EuclideanSpace ℝ (Fin n)) :
    gaussianPDF n σ y =
      (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianPDF_def]
  dsimp only
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hdet : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).det = (σ ^ 2) ^ n := by
    simp
  have hinv : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [Units.smul_def] using
      Matrix.inv_smul' (1 : Matrix (Fin n) (Fin n) ℝ)
        (Units.mk0 (σ ^ 2) (sq_pos_of_pos hσ).ne') (by simp)
  simp only [Fintype.card_fin, sub_zero, hdet, hinv, map_smul, Matrix.toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply]
  have hrpow : (2 * Real.pi) ^ (-(n : ℝ) / 2) * ((σ ^ 2) ^ n) ^ (-(1 : ℝ) / 2) =
      (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) := by
    rw [← Real.rpow_natCast (σ ^ 2) n, ← Real.rpow_mul (sq_pos_of_pos hσ).le,
      Real.mul_rpow (by positivity) (sq_pos_of_pos hσ).le]
    congr 1
    ring_nf
  have hexp : -⟪y, (σ ^ 2)⁻¹ • y⟫ / 2 = -‖y‖ ^ 2 / (2 * σ ^ 2) := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [hrpow, hexp]

/-- Explicit scaled form `gaussianPDF n (ξ / √2)` matching `p_G(y)` in the paper. -/
theorem gaussianPDF_scaled_eq (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (y : EuclideanSpace ℝ (Fin n)) :
    gaussianPDF n (ξ / Real.sqrt 2) y =
      (Real.pi ^ ((n : ℝ) / 2) * ξ ^ n)⁻¹ * Real.exp (-‖y‖ ^ 2 / ξ ^ 2) := by
  have hσ : 0 < ξ / Real.sqrt 2 := by positivity
  rw [gaussianPDF_eq n hσ y]
  have h2σ : 2 * (ξ / Real.sqrt 2) ^ 2 = ξ ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    field_simp
  rw [mul_right_comm 2 Real.pi _, h2σ, Real.mul_rpow (sq_pos_of_pos hξ).le Real.pi_pos.le,
    mul_comm ((ξ ^ 2) ^ (-(n : ℝ) / 2))]
  have hr1 : Real.pi ^ (-(n : ℝ) / 2) = (Real.pi ^ ((n : ℝ) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg Real.pi_pos.le]
  have hr2 : (ξ ^ 2) ^ (-(n : ℝ) / 2) = (ξ ^ n)⁻¹ := by
    rw [← Real.rpow_natCast ξ 2, ← Real.rpow_mul hξ.le, ← Real.rpow_natCast ξ n,
      ← Real.rpow_neg hξ.le]
    congr 1
    ring
  rw [hr1, hr2, mul_inv]

/-- Explicit closed form of `cauchyPDF` for `γ > 0`. -/
theorem cauchyPDF_eq (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (y : EuclideanSpace ℝ (Fin n)) :
    cauchyPDF n γ y =
      Real.Gamma (((n : ℝ) + 1) / 2) / (Real.pi ^ (((n : ℝ) + 1) / 2) * γ ^ n) *
        (1 + ‖y‖ ^ 2 / γ ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
  rw [cauchyPDF_def]
  dsimp only
  have hS : (γ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    posDef_smul_one n (sq_pos_of_pos hγ)
  rw [TauCeti.Probability.multivariateTPDFReal_of_posDef 0 zero_lt_one hS]
  have hdet : (γ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).det = (γ ^ 2) ^ n := by
    simp
  have hinv : (γ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      (γ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [Units.smul_def] using
      Matrix.inv_smul' (1 : Matrix (Fin n) (Fin n) ℝ)
        (Units.mk0 (γ ^ 2) (sq_pos_of_pos hγ).ne') (by simp)
  simp only [Fintype.card_fin, sub_zero, hdet, hinv, map_smul, Matrix.toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, div_one, one_mul]
  have hsqrt : Real.sqrt ((γ ^ 2) ^ n) = γ ^ n := by
    rw [← pow_mul, mul_comm 2 n, pow_mul, Real.sqrt_sq (pow_nonneg hγ.le n)]
  have hgam : Real.Gamma ((1 : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) =
      Real.pi ^ (((n : ℝ) + 1) / 2) := by
    rw [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    congr 1
    ring
  rw [hsqrt, hgam]
  have hinn : ⟪y, (γ ^ 2)⁻¹ • y⟫ = ‖y‖ ^ 2 / γ ^ 2 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hexp : -((1 + (n : ℝ)) / 2) = -(((n : ℝ) + 1) / 2) := by ring
  have hadd : (1 + (n : ℝ)) / 2 = ((n : ℝ) + 1) / 2 := by ring
  rw [hinn, hexp, hadd]

/-- Canonical scaled Cauchy PDF at `γ = 1` matching Eq. `(eq:cauchypdfn)`. -/
theorem cauchyPDF_one_eq (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    cauchyPDF n 1 y =
      Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) *
        (1 + ‖y‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
  simpa [one_pow] using cauchyPDF_eq n zero_lt_one y

/-- Nonnegativity of `gaussianPDF`. -/
theorem gaussianPDF_nonneg (n : ℕ) (σ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ gaussianPDF n σ y :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 _ y

/-- Positivity of `gaussianPDF` for `σ > 0`. -/
theorem gaussianPDF_pos (n : ℕ) {σ : ℝ} (hσ : 0 < σ) (y : EuclideanSpace ℝ (Fin n)) :
    0 < gaussianPDF n σ y := by
  rw [gaussianPDF_eq n hσ y]
  positivity

/-- Nonnegativity of `cauchyPDF`. -/
theorem cauchyPDF_nonneg (n : ℕ) (γ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ cauchyPDF n γ y :=
  TauCeti.Probability.multivariateTPDFReal_nonneg 0 _ 1 y

/-- Positivity of `cauchyPDF` for `γ > 0`. -/
theorem cauchyPDF_pos (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (y : EuclideanSpace ℝ (Fin n)) :
    0 < cauchyPDF n γ y := by
  rw [cauchyPDF_eq n hγ y]
  positivity

/-- Measurability of `gaussianPDF`. -/
@[fun_prop]
theorem measurable_gaussianPDF (n : ℕ) (σ : ℝ) : Measurable (gaussianPDF n σ) :=
  TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 _

/-- Measurability of `cauchyPDF`. -/
@[fun_prop]
theorem measurable_cauchyPDF (n : ℕ) (γ : ℝ) : Measurable (cauchyPDF n γ) :=
  TauCeti.Probability.measurable_multivariateTPDFReal 0 _ 1

/-- Density presentation of `gaussianLaw` for `σ > 0`. -/
theorem gaussianLaw_eq_withDensity (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    gaussianLaw n σ = volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDF n σ y)) := by
  rw [gaussianLaw_def,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_smul_one n (sq_pos_of_pos hσ))]
  congr 1
  funext y
  rw [TauCeti.Probability.multivariateGaussianPDF_def, gaussianPDF_def]

/-- Density presentation of `cauchyLaw` for `γ > 0`. -/
theorem cauchyLaw_eq_withDensity (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    cauchyLaw n γ = volume.withDensity (fun y ↦ ENNReal.ofReal (cauchyPDF n γ y)) := by
  rw [cauchyLaw_def,
    TauCeti.Probability.multivariateTMeasure_eq_withDensity 0 zero_lt_one
      (posDef_smul_one n (sq_pos_of_pos hγ))]
  congr 1
  funext y
  rw [TauCeti.Probability.multivariateTPDF_eq_ofReal, cauchyPDF_def]

/-- Scaling pushforward of `gaussianLaw n σ` by `γ⁻¹`. -/
theorem map_inv_smul_gaussianLaw (n : ℕ) (σ γ : ℝ) :
    (gaussianLaw n σ).map (fun y : EuclideanSpace ℝ (Fin n) ↦ γ⁻¹ • y) =
      gaussianLaw n (xiParam σ γ / Real.sqrt 2) := by
  rw [gaussianLaw_def, gaussianLaw_def]
  have hS : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hL : (fun y : EuclideanSpace ℝ (Fin n) ↦ γ⁻¹ • y) =
      fun y ↦ (γ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin y + 0 := by
    ext y i
    simp
  rw [hL, TauCeti.Probability.map_affine_multivariateGaussian 0 hS]
  have hm : (γ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin 0 + 0 = 0 := by simp
  have hcov : γ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) *
      (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) *
      (γ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).transpose =
      (xiParam σ γ / Real.sqrt 2) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one,
      smul_smul]
    congr 1
    rw [xiParam_apply]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  rw [hm, hcov]

/-- Scaling pushforward of `cauchyLaw n γ` by `γ⁻¹` gives `cauchyLaw n 1`. -/
theorem map_inv_smul_cauchyLaw (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    (cauchyLaw n γ).map (fun y : EuclideanSpace ℝ (Fin n) ↦ γ⁻¹ • y) = cauchyLaw n 1 := by
  rw [cauchyLaw_def, cauchyLaw_def]
  have hS : (γ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg γ)
  have hL : (fun y : EuclideanSpace ℝ (Fin n) ↦ γ⁻¹ • y) =
      fun y ↦ (γ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin y + 0 := by
    ext y i
    simp
  rw [hL, TauCeti.Probability.map_affine_multivariateTMeasure 0 hS 1]
  have hm : (γ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin 0 + 0 = 0 := by simp
  have hcov : γ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) *
      (γ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) *
      (γ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).transpose =
      (1 : ℝ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, one_pow]
    congr 1
    field_simp [hγ.ne']
  rw [hm, hcov]

/-! ### Radial likelihood ratio and critical values -/

/-- Radial likelihood ratio `ℓ(r)` of the scaled Gaussian PDF to the unit Cauchy PDF. -/
def radialLikelihoodRatio (n : ℕ) (ξ r : ℝ) : ℝ :=
  Real.sqrt Real.pi / (Real.Gamma (((n : ℝ) + 1) / 2) * ξ ^ n) *
    Real.exp (-r ^ 2 / ξ ^ 2) * (1 + r ^ 2) ^ (((n : ℝ) + 1) / 2)

/-- Unfolding lemma for `radialLikelihoodRatio`. -/
theorem radialLikelihoodRatio_def (n : ℕ) (ξ : ℝ) :
    radialLikelihoodRatio n ξ = fun r ↦
      Real.sqrt Real.pi / (Real.Gamma (((n : ℝ) + 1) / 2) * ξ ^ n) *
        Real.exp (-r ^ 2 / ξ ^ 2) * (1 + r ^ 2) ^ (((n : ℝ) + 1) / 2) := by
  rfl

/-- Evaluation lemma for `radialLikelihoodRatio`. -/
@[simp]
theorem radialLikelihoodRatio_apply (n : ℕ) (ξ r : ℝ) :
    radialLikelihoodRatio n ξ r =
      Real.sqrt Real.pi / (Real.Gamma (((n : ℝ) + 1) / 2) * ξ ^ n) *
        Real.exp (-r ^ 2 / ξ ^ 2) * (1 + r ^ 2) ^ (((n : ℝ) + 1) / 2) := by
  rfl

/-- Continuity of `radialLikelihoodRatio n ξ`. -/
@[fun_prop]
theorem continuous_radialLikelihoodRatio (n : ℕ) (ξ : ℝ) :
    Continuous (radialLikelihoodRatio n ξ) := by
  have hbase : ∀ r : ℝ, 1 + r ^ 2 ≠ 0 := fun r ↦ by positivity
  rw [radialLikelihoodRatio_def]
  exact ((continuous_const.mul (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const
    (ξ ^ 2)))).mul ((continuous_const.add (continuous_pow 2)).rpow continuous_const fun r ↦
      Or.inl (hbase r)))

/-- Positivity of `radialLikelihoodRatio` for `ξ > 0`. -/
theorem radialLikelihoodRatio_pos (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    0 < radialLikelihoodRatio n ξ r := by
  rw [radialLikelihoodRatio_apply]
  have hgam : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hbase : 0 < 1 + r ^ 2 := by positivity
  positivity

/-- The likelihood ratio `p_G(y) / p_C(y)` equals `radialLikelihoodRatio n ξ (‖γ⁻¹ • y‖)`. -/
theorem gaussianPDF_div_cauchyPDF (n : ℕ) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (y : EuclideanSpace ℝ (Fin n)) :
    gaussianPDF n σ y / cauchyPDF n γ y =
      radialLikelihoodRatio n (xiParam σ γ) (‖γ⁻¹ • y‖) := by
  rw [gaussianPDF_eq n hσ y, cauchyPDF_eq n hγ y, radialLikelihoodRatio_apply]
  have hnorm : ‖γ⁻¹ • y‖ ^ 2 = ‖y‖ ^ 2 / γ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hγ).le, mul_pow, inv_pow, div_eq_inv_mul]
  rw [hnorm]
  have h1r : 0 < 1 + ‖y‖ ^ 2 / γ ^ 2 := by positivity
  have hexp : -‖y‖ ^ 2 / (2 * σ ^ 2) = -(‖y‖ ^ 2 / γ ^ 2) / (xiParam σ γ) ^ 2 := by
    rw [xiParam_apply, div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    field_simp [hσ.ne', hγ.ne']
  have hrpow : (1 + ‖y‖ ^ 2 / γ ^ 2) ^ (-(((n : ℝ) + 1) / 2)) =
      ((1 + ‖y‖ ^ 2 / γ ^ 2) ^ (((n : ℝ) + 1) / 2))⁻¹ :=
    Real.rpow_neg h1r.le _
  have hcof : (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) /
      (Real.Gamma (((n : ℝ) + 1) / 2) / (Real.pi ^ (((n : ℝ) + 1) / 2) * γ ^ n)) =
      Real.sqrt Real.pi / (Real.Gamma (((n : ℝ) + 1) / 2) * (xiParam σ γ) ^ n) := by
    have h2s : (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) =
        (Real.pi ^ ((n : ℝ) / 2))⁻¹ * ((Real.sqrt 2 * σ) ^ n)⁻¹ := by
      have h2eq : 2 * Real.pi * σ ^ 2 = Real.pi * (Real.sqrt 2 * σ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]
        ring
      rw [h2eq, Real.mul_rpow Real.pi_pos.le (sq_nonneg (Real.sqrt 2 * σ)),
        ← Real.rpow_natCast (Real.sqrt 2 * σ) 2, ← Real.rpow_mul (by positivity)]
      have hexp' : (2 : ℝ) * (-(n : ℝ) / 2) = -((n : ℝ)) := by ring
      rw [Nat.cast_ofNat, hexp', Real.rpow_neg (by positivity), Real.rpow_natCast, neg_div,
        Real.rpow_neg Real.pi_pos.le]
    rw [h2s]
    have hpi : Real.pi ^ (((n : ℝ) + 1) / 2) * (Real.pi ^ ((n : ℝ) / 2))⁻¹ = Real.sqrt Real.pi := by
      rw [← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow]
      congr 1
      ring
    rw [xiParam_apply, div_pow]
    have hgam : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hsq : Real.sqrt 2 * σ ≠ 0 := by positivity
    have hpi_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := by positivity
    calc
      (Real.pi ^ ((n : ℝ) / 2))⁻¹ * ((Real.sqrt 2 * σ) ^ n)⁻¹ /
          (Real.Gamma (((n : ℝ) + 1) / 2) / (Real.pi ^ (((n : ℝ) + 1) / 2) * γ ^ n))
        = (Real.pi ^ (((n : ℝ) + 1) / 2) * (Real.pi ^ ((n : ℝ) / 2))⁻¹) /
            (Real.Gamma (((n : ℝ) + 1) / 2) * ((Real.sqrt 2 * σ) ^ n / γ ^ n)) := by
          field_simp [hgam, hγ.ne', hsq, hpi_ne]
      _ = Real.sqrt Real.pi /
            (Real.Gamma (((n : ℝ) + 1) / 2) * ((Real.sqrt 2 * σ) ^ n / γ ^ n)) := by
          rw [hpi]
  rw [hrpow, hexp, ← hcof]
  field_simp

/-- The value `η₀ = ℓ(0)` at the origin (`\eqref{eq:eta0}`). -/
def etaZero (n : ℕ) (ξ : ℝ) : ℝ :=
  Real.sqrt Real.pi / (Real.Gamma (((n : ℝ) + 1) / 2) * ξ ^ n)

/-- Evaluation lemma for `etaZero`. -/
@[simp]
theorem etaZero_apply (n : ℕ) (ξ : ℝ) :
    etaZero n ξ = Real.sqrt Real.pi / (Real.Gamma (((n : ℝ) + 1) / 2) * ξ ^ n) := by rfl

/-- Positivity of `etaZero` for `ξ > 0`. -/
theorem etaZero_pos (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) : 0 < etaZero n ξ := by
  have hgam : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [etaZero_apply]
  positivity

/-- The radial likelihood ratio at `r = 0` equals `η₀`. -/
theorem radialLikelihoodRatio_zero (n : ℕ) (ξ : ℝ) :
    radialLikelihoodRatio n ξ 0 = etaZero n ξ := by
  simp [radialLikelihoodRatio_apply, etaZero_apply]

/-- Peak radius `r_max = √(ξ² * (n + 1) / 2 - 1)`. -/
def rMax (n : ℕ) (ξ : ℝ) : ℝ :=
  Real.sqrt (ξ ^ 2 * ((n : ℝ) + 1) / 2 - 1)

/-- Evaluation lemma for `rMax`. -/
@[simp]
theorem rMax_apply (n : ℕ) (ξ : ℝ) :
    rMax n ξ = Real.sqrt (ξ ^ 2 * ((n : ℝ) + 1) / 2 - 1) := by rfl

/-- Maximum value `η_max = ℓ(r_max)` of the radial likelihood ratio. -/
def etaMax (n : ℕ) (ξ : ℝ) : ℝ :=
  Real.exp (1 / ξ ^ 2) *
    (((n : ℝ) + 1) / 2 * ξ ^ 2 * Real.exp (-1)) ^ (((n : ℝ) + 1) / 2) * etaZero n ξ

/-- Evaluation lemma for `etaMax`. -/
@[simp]
theorem etaMax_apply (n : ℕ) (ξ : ℝ) :
    etaMax n ξ = Real.exp (1 / ξ ^ 2) *
      (((n : ℝ) + 1) / 2 * ξ ^ 2 * Real.exp (-1)) ^ (((n : ℝ) + 1) / 2) * etaZero n ξ := by
  rfl

/-- Positivity of `etaMax` for `ξ > 0`. -/
theorem etaMax_pos (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) : 0 < etaMax n ξ := by
  have h0 : 0 < etaZero n ξ := etaZero_pos n hξ
  rw [etaMax_apply]
  positivity

/-- Value of `radialLikelihoodRatio` at `rMax n ξ` when `2 ≤ ξ² * (n + 1)`. -/
theorem radialLikelihoodRatio_rMax (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (hn : 2 ≤ ξ ^ 2 * ((n : ℝ) + 1)) :
    radialLikelihoodRatio n ξ (rMax n ξ) = etaMax n ξ := by
  have hr : 0 ≤ ξ ^ 2 * ((n : ℝ) + 1) / 2 - 1 := by linarith
  have hsq : (rMax n ξ) ^ 2 = ξ ^ 2 * ((n : ℝ) + 1) / 2 - 1 := by
    rw [rMax_apply, Real.sq_sqrt hr]
  rw [radialLikelihoodRatio_apply, etaMax_apply, etaZero_apply, hsq]
  have h1 : 1 + (ξ ^ 2 * ((n : ℝ) + 1) / 2 - 1) = ((n : ℝ) + 1) / 2 * ξ ^ 2 := by ring
  have hexp : -(ξ ^ 2 * ((n : ℝ) + 1) / 2 - 1) / ξ ^ 2 =
      1 / ξ ^ 2 + (-1) * (((n : ℝ) + 1) / 2) := by
    field_simp [hξ.ne']
    ring
  rw [h1, hexp, Real.exp_add]
  have hbase : 0 ≤ ((n : ℝ) + 1) / 2 * ξ ^ 2 := by positivity
  have hrpow : (((n : ℝ) + 1) / 2 * ξ ^ 2 * Real.exp (-1)) ^ (((n : ℝ) + 1) / 2) =
      (((n : ℝ) + 1) / 2 * ξ ^ 2) ^ (((n : ℝ) + 1) / 2) *
        Real.exp (-1 * (((n : ℝ) + 1) / 2)) := by
    rw [Real.mul_rpow hbase (Real.exp_nonneg _), ← Real.exp_mul]
  rw [hrpow]
  ring

/-! ### LRT acceptance region, error probabilities, and scaling invariance -/

/-- LRT acceptance region for the Gaussian hypothesis `H_G`: `{y | η * p_C(y) ≤ p_G(y)}`. -/
def lrtAcceptGaussian (n : ℕ) (σ γ η : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | η * cauchyPDF n γ y ≤ gaussianPDF n σ y}

/-- Membership characterization for `lrtAcceptGaussian`. -/
@[simp]
theorem mem_lrtAcceptGaussian_iff (n : ℕ) (σ γ η : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ lrtAcceptGaussian n σ γ η ↔ η * cauchyPDF n γ y ≤ gaussianPDF n σ y := by
  rfl

/-- Measurability of `lrtAcceptGaussian`. -/
theorem measurableSet_lrtAcceptGaussian (n : ℕ) (σ γ η : ℝ) :
    MeasurableSet (lrtAcceptGaussian n σ γ η) :=
  measurableSet_le (measurable_const.mul (measurable_cauchyPDF n γ)) (measurable_gaussianPDF n σ)

/-- Characterization of `lrtAcceptGaussian` in terms of `radialLikelihoodRatio`. -/
theorem mem_lrtAcceptGaussian_iff_radial (n : ℕ) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (η : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ lrtAcceptGaussian n σ γ η ↔
      η ≤ radialLikelihoodRatio n (xiParam σ γ) (‖γ⁻¹ • y‖) := by
  rw [mem_lrtAcceptGaussian_iff, ← gaussianPDF_div_cauchyPDF n hσ hγ y,
    le_div_iff₀ (cauchyPDF_pos n hγ y)]

/-- Type-I false alarm probability `P_F = P_{C|G} = P(decide H_C | H_G)`. -/
def pFalseAlarm (n : ℕ) (σ γ η : ℝ) : ℝ :=
  (gaussianLaw n σ).real (lrtAcceptGaussian n σ γ η)ᶜ

/-- Unfolding lemma for `pFalseAlarm`. -/
theorem pFalseAlarm_def (n : ℕ) (σ γ η : ℝ) :
    pFalseAlarm n σ γ η = (gaussianLaw n σ).real (lrtAcceptGaussian n σ γ η)ᶜ := by rfl

/-- Type-II miss probability `1 - P_D = P_{G|C} = P(decide H_G | H_C)`. -/
def pMiss (n : ℕ) (σ γ η : ℝ) : ℝ :=
  (cauchyLaw n γ).real (lrtAcceptGaussian n σ γ η)

/-- Unfolding lemma for `pMiss`. -/
theorem pMiss_def (n : ℕ) (σ γ η : ℝ) :
    pMiss n σ γ η = (cauchyLaw n γ).real (lrtAcceptGaussian n σ γ η) := by rfl

/-- Detection probability `P_D = 1 - (1 - P_D) = P(decide H_C | H_C)`. -/
def pDetect (n : ℕ) (σ γ η : ℝ) : ℝ :=
  1 - pMiss n σ γ η

/-- Unfolding lemma for `pDetect`. -/
theorem pDetect_def (n : ℕ) (σ γ η : ℝ) :
    pDetect n σ γ η = 1 - pMiss n σ γ η := by rfl

/-- Total Bayesian probability of error `P_e = π_G * P_F + (1 - π_G) * (1 - P_D)`. -/
def bayesError (n : ℕ) (σ γ πG η : ℝ) : ℝ :=
  πG * pFalseAlarm n σ γ η + (1 - πG) * pMiss n σ γ η

/-- Unfolding lemma for `bayesError`. -/
theorem bayesError_def (n : ℕ) (σ γ πG η : ℝ) :
    bayesError n σ γ πG η = πG * pFalseAlarm n σ γ η + (1 - πG) * pMiss n σ γ η := by rfl

/-- `0 ≤ pFalseAlarm ≤ 1`. -/
theorem pFalseAlarm_mem_Icc (n : ℕ) (σ γ η : ℝ) :
    pFalseAlarm n σ γ η ∈ Set.Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_gaussianLaw n σ
  rw [pFalseAlarm_def]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- `0 ≤ pMiss ≤ 1`. -/
theorem pMiss_mem_Icc (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (σ η : ℝ) :
    pMiss n σ γ η ∈ Set.Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_cauchyLaw n hγ
  rw [pMiss_def]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- `pFalseAlarm` is monotone nondecreasing in the threshold `η`. -/
theorem pFalseAlarm_mono (n : ℕ) (σ γ : ℝ) :
    Monotone (pFalseAlarm n σ γ) := by
  intro η₁ η₂ hle
  have := isProbabilityMeasure_gaussianLaw n σ
  rw [pFalseAlarm_def, pFalseAlarm_def]
  refine measureReal_mono ?_
  intro y hy
  simp only [mem_compl_iff, mem_lrtAcceptGaussian_iff, not_le] at hy ⊢
  exact lt_of_lt_of_le hy (mul_le_mul_of_nonneg_right hle (cauchyPDF_nonneg n γ y))

/-- `pMiss` is monotone nonincreasing (antitone) in the threshold `η`. -/
theorem pMiss_anti (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) :
    Antitone (pMiss n σ γ) := by
  intro η₁ η₂ hle
  have := isProbabilityMeasure_cauchyLaw n hγ
  rw [pMiss_def, pMiss_def]
  refine measureReal_mono ?_
  intro y hy
  simp only [mem_lrtAcceptGaussian_iff] at hy ⊢
  exact (mul_le_mul_of_nonneg_right hle (cauchyPDF_nonneg n γ y)).trans hy

/-- Complementary relation `1 - pFalseAlarm` equals the Gaussian acceptance probability. -/
theorem one_sub_pFalseAlarm_eq (n : ℕ) (σ γ η : ℝ) :
    1 - pFalseAlarm n σ γ η = (gaussianLaw n σ).real (lrtAcceptGaussian n σ γ η) := by
  have := isProbabilityMeasure_gaussianLaw n σ
  rw [pFalseAlarm_def, measureReal_compl (measurableSet_lrtAcceptGaussian n σ γ η),
    probReal_univ, sub_sub_cancel]

/-- Scaling invariance of `pFalseAlarm`: reducing `(σ, γ)` to `(xiParam σ γ / √2, 1)`. -/
theorem pFalseAlarm_eq_scaled (n : ℕ) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (η : ℝ) :
    pFalseAlarm n σ γ η = pFalseAlarm n (xiParam σ γ / Real.sqrt 2) 1 η := by
  have hξ : 0 < xiParam σ γ := xiParam_pos hσ hγ
  have hσs : 0 < xiParam σ γ / Real.sqrt 2 := by positivity
  have hxi : xiParam (xiParam σ γ / Real.sqrt 2) 1 = xiParam σ γ := by
    rw [xiParam_apply, div_one, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two)]
  have hpre : (fun y : EuclideanSpace ℝ (Fin n) ↦ γ⁻¹ • y) ⁻¹'
      (lrtAcceptGaussian n (xiParam σ γ / Real.sqrt 2) 1 η)ᶜ =
      (lrtAcceptGaussian n σ γ η)ᶜ := by
    ext y
    simp only [mem_preimage, mem_compl_iff, not_iff_not]
    rw [mem_lrtAcceptGaussian_iff_radial n hσs zero_lt_one,
      mem_lrtAcceptGaussian_iff_radial n hσ hγ, hxi, inv_one, one_smul]
  rw [pFalseAlarm_def, pFalseAlarm_def, ← map_inv_smul_gaussianLaw n σ γ]
  simp only [measureReal_def]
  rw [Measure.map_apply (by fun_prop) (measurableSet_lrtAcceptGaussian n _ 1 η).compl, hpre]

/-- Scaling invariance of `pMiss`: reducing `(σ, γ)` to `(xiParam σ γ / √2, 1)`. -/
theorem pMiss_eq_scaled (n : ℕ) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (η : ℝ) :
    pMiss n σ γ η = pMiss n (xiParam σ γ / Real.sqrt 2) 1 η := by
  have hξ : 0 < xiParam σ γ := xiParam_pos hσ hγ
  have hσs : 0 < xiParam σ γ / Real.sqrt 2 := by positivity
  have hxi : xiParam (xiParam σ γ / Real.sqrt 2) 1 = xiParam σ γ := by
    rw [xiParam_apply, div_one, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two)]
  have hpre : (fun y : EuclideanSpace ℝ (Fin n) ↦ γ⁻¹ • y) ⁻¹'
      lrtAcceptGaussian n (xiParam σ γ / Real.sqrt 2) 1 η =
      lrtAcceptGaussian n σ γ η := by
    ext y
    simp only [mem_preimage]
    rw [mem_lrtAcceptGaussian_iff_radial n hσs zero_lt_one,
      mem_lrtAcceptGaussian_iff_radial n hσ hγ, hxi, inv_one, one_smul]
  rw [pMiss_def, pMiss_def, ← map_inv_smul_cauchyLaw n hγ]
  simp only [measureReal_def]
  rw [Measure.map_apply (by fun_prop) (measurableSet_lrtAcceptGaussian n _ 1 η), hpre]

end Papers.arxiv_2408_06269
