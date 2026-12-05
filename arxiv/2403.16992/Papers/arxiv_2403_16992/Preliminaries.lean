module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Green, Jonathan Lindbloom, Anne Gelb,
   "Complex-Valued Signal Recovery using the Bayesian LASSO", arXiv:2403.16992,
   https://arxiv.org/abs/2403.16992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
public import TauCeti.Probability.Distributions.InverseGaussian.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Bayesian Formulation and Real-Valued Bayesian LASSO Preliminaries

This module formalizes the Bayesian inverse-problem building blocks and the real-valued Bayesian
LASSO (RVBL) hierarchical model and full conditional distributions from Green, Lindbloom, and Gelb,
"Complex-Valued Signal Recovery using the Bayesian LASSO" (`arXiv:2403.16992v1`), under standard
Lean axioms.

## Main declarations

* **Likelihood**:
  - `complexGaussianNoisePDF`, `complexGaussianNoisePDF_eq_properComplexGaussianPDFReal`,
    `integral_complexGaussianNoisePDF_eq_one`: centered isotropic complex Gaussian noise density and
    its identification with `TauCeti.Probability.properComplexGaussianPDFReal`.
  - `complexLikelihood`, `complexLikelihood_eq_properComplexGaussianPDFReal`,
    `integral_complexLikelihood_eq_one`: complex linear-inverse Gaussian likelihood density.
* **Priors and hyperprior**:
  - `splitMagPhase`, `norm_splitMagPhase_apply`, `norm_splitMagPhase_sq`: magnitude–phase
    decomposition `z = g ⊙ exp(i φ)`.
  - `sparseMagPriorKernel`, `sparseTransformPriorKernel`: sparsity-promoting Laplace-type
    magnitude and transform-domain prior kernels.
  - `uniformPhasePriorPDF`, `setIntegral_uniformPhasePriorPDF_eq_one`,
    `integral_uniformPhasePriorPDF_eq_one`: uniform phase prior on `[-π, π)^n` integrating to `1`.
  - `gammaHyperpriorPDF`, `integral_gammaHyperpriorPDF_eq_one`: conjugate gamma hyperprior on the
    inverse-squared scale `η⁻²`.
* **Gaussian–exponential scale mixture**:
  - `laplace_eq_integral_gaussian_mul_exponential`: univariate Gaussian–exponential scale mixture
    representation of `TauCeti.Probability.laplacePDFReal 0 η z`.
  - `prod_laplace_eq_integral_prod_factors`, `prod_laplace_eq_integral_prod`: multivariate
    product-of-Laplace representation as a `k`-fold integral over `(0, ∞)^k`.
* **RVBL hierarchical model and full conditionals**:
  - `rvblPrecision`, `rvblMean`, `posDef_rvblPrecision`: posterior precision matrix and mean of the
    real-valued signal conditional, together with positive definiteness when `L` has trivial kernel.
  - `rvblLikelihoodPDF`, `rvblPriorKernel`, `rvblTauSqHyperpriorPDF`, `rvblJointPosteriorKernel`:
    hierarchical model factors and joint posterior kernel.
  - `rvbl_completion_of_square`, `rvbl_x_cond_eq_const_mul_multivariateGaussianPDFReal`: full
    conditional for the signal `x` as a multivariate Gaussian density.
  - `rvbl_tauInv_kernel_eq_const_mul_inverseGaussianPDFReal`,
    `rvbl_tauInv_cond_eq_const_mul_inverseGaussianPDFReal`: full conditional for `ν_j² = (τ_j²)⁻¹`
    as an inverse Gaussian density when `(L *ᵥ x) j ≠ 0`.
  - `rvbl_tau_zero_kernel_eq_const_mul_gammaPDFReal`,
    `rvbl_tau_cond_zero_eq_const_mul_gammaPDFReal`: degenerate `Γ(1/2, η⁻² / 2)` conditional for
    `τ_j²` when `(L *ᵥ x) j = 0`.
  - `rvbl_etaInvSq_kernel_eq_const_mul_gammaPDFReal`,
    `rvbl_etaInvSq_cond_eq_const_mul_gammaPDFReal`: conjugate `Γ(r + k, δ + 2⁻¹ ∑ τ_j²)`
    conditional for `η⁻²`.

## Source correspondence

* Section 2.1 (`2_preliminaries.tex`):
  - `\label{eq:likelihood}`: `complexGaussianNoisePDF`,
    `complexGaussianNoisePDF_eq_properComplexGaussianPDFReal`, `complexLikelihood`,
    `complexLikelihood_eq_properComplexGaussianPDFReal`.
* Section 2.2 (`2_preliminaries.tex`):
  - `\label{eq:splitmagphase}`: `splitMagPhase`.
  - `\label{eq:prior_signal}`: `sparseMagPriorKernel`.
  - `\label{eq:prior_edge}`: `sparseTransformPriorKernel`.
  - `\label{eqn:phaseprior}`: `uniformPhasePriorPDF`, `setIntegral_uniformPhasePriorPDF_eq_one`,
    `integral_uniformPhasePriorPDF_eq_one`.
  - `\label{eq:hyperprior}`: `gammaHyperpriorPDF`, `integral_gammaHyperpriorPDF_eq_one`.
* Section 3 (`2_preliminaries.tex`):
  - `\label{eq:scalemix}`: `laplace_eq_integral_gaussian_mul_exponential`.
  - `\label{eq:simplified_mix}`: `prod_laplace_eq_integral_prod`.
  - `\label{eq:RVBL_x_cond}`: `rvblPrecision`, `rvblMean`, `posDef_rvblPrecision`,
    `rvbl_completion_of_square`, `rvbl_x_cond_eq_const_mul_multivariateGaussianPDFReal`.
  - `\label{eq:inversegauss_edgeL1}`: `rvbl_tauInv_kernel_eq_const_mul_inverseGaussianPDFReal`,
    `rvbl_tauInv_cond_eq_const_mul_inverseGaussianPDFReal`.
  - `\label{eq:Lis0condition}`: `rvbl_tau_zero_kernel_eq_const_mul_gammaPDFReal`,
    `rvbl_tau_cond_zero_eq_const_mul_gammaPDFReal`.
  - `\label{eq:eta_conditional}`: `rvbl_etaInvSq_kernel_eq_const_mul_gammaPDFReal`,
    `rvbl_etaInvSq_cond_eq_const_mul_gammaPDFReal`.

## Formalization notes

* In `2_preliminaries.tex` (`\label{eq:prior_signal}`), the printed prefactor `(2 * η)⁻¹ ^ n` in
  `sparseMagPriorKernel` integrates over `Fin n → ℂ` to `(Real.pi * η) ^ n` rather than `1`; the
  normalized 2D radial Laplace density `normalizedSparseMagPriorPDF` is defined and verified in
  `CVBLConditionals` (with counterexample in `ErrataExamples`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ComplexOrder RealInnerProductSpace Matrix

namespace Papers.arxiv_2403_16992

noncomputable section

/-! ### Section 2.1: Complex Gaussian Noise and Likelihood -/

/-- Centered isotropic complex Gaussian noise density on `Fin m → ℂ` with componentwise variance
`σ²`, returning `0` when `σ ≤ 0`. -/
def complexGaussianNoisePDF {m : ℕ} (σ : ℝ) (ε : Fin m → ℂ) : ℝ :=
  if 0 < σ then
    1 / (Real.pi ^ m * σ ^ (2 * m)) * Real.exp (-(∑ i, ‖ε i‖ ^ 2) / σ ^ 2)
  else 0

/-- Defining formula for `complexGaussianNoisePDF`. -/
theorem complexGaussianNoisePDF_def {m : ℕ} (σ : ℝ) (ε : Fin m → ℂ) :
    complexGaussianNoisePDF σ ε =
      if 0 < σ then
        1 / (Real.pi ^ m * σ ^ (2 * m)) * Real.exp (-(∑ i, ‖ε i‖ ^ 2) / σ ^ 2)
      else 0 := rfl

/-- Explicit formula for `complexGaussianNoisePDF` when `0 < σ`. -/
@[simp]
theorem complexGaussianNoisePDF_of_pos {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (ε : Fin m → ℂ) :
    complexGaussianNoisePDF σ ε =
      1 / (Real.pi ^ m * σ ^ (2 * m)) * Real.exp (-(∑ i, ‖ε i‖ ^ 2) / σ ^ 2) :=
  ite_eq_left hσ

/-- `complexGaussianNoisePDF` vanishes when `σ ≤ 0`. -/
@[simp]
theorem complexGaussianNoisePDF_of_nonpos {m : ℕ} {σ : ℝ} (hσ : σ ≤ 0) (ε : Fin m → ℂ) :
    complexGaussianNoisePDF σ ε = 0 :=
  ite_eq_right (not_lt.mpr hσ)

/-- `complexGaussianNoisePDF` is nonnegative everywhere. -/
theorem complexGaussianNoisePDF_nonneg {m : ℕ} (σ : ℝ) (ε : Fin m → ℂ) :
    0 ≤ complexGaussianNoisePDF σ ε := by
  rw [complexGaussianNoisePDF_def]; split_ifs <;> positivity

/-- `complexGaussianNoisePDF` is strictly positive when `0 < σ`. -/
theorem complexGaussianNoisePDF_pos {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (ε : Fin m → ℂ) :
    0 < complexGaussianNoisePDF σ ε := by
  rw [complexGaussianNoisePDF_of_pos hσ]; positivity

/-- Measurability of `complexGaussianNoisePDF σ`. -/
@[fun_prop]
theorem measurable_complexGaussianNoisePDF {m : ℕ} (σ : ℝ) :
    Measurable (complexGaussianNoisePDF (m := m) σ) := by
  by_cases hσ : 0 < σ
  · rw [show complexGaussianNoisePDF (m := m) σ = fun ε ↦
        1 / (Real.pi ^ m * σ ^ (2 * m)) * Real.exp (-(∑ i, ‖ε i‖ ^ 2) / σ ^ 2) from
      funext (complexGaussianNoisePDF_of_pos hσ)]
    fun_prop
  · rw [show complexGaussianNoisePDF (m := m) σ = fun _ ↦ (0 : ℝ) from
      funext (complexGaussianNoisePDF_of_nonpos (not_lt.mp hσ))]
    exact measurable_const

private lemma posDef_ofReal_smul_one {m : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ((σ : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ)).PosDef := by
  rw [Matrix.smul_one_eq_diagonal, ← Complex.ofReal_pow]
  exact Matrix.PosDef.diagonal fun _ ↦ Complex.pos_iff.mpr ⟨sq_pos_of_pos hσ, rfl⟩

private lemma inv_ofReal_smul_one {m : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ((σ : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹ =
      (((σ ^ 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (sq_pos_of_pos hσ).ne', Complex.ofReal_one, one_smul]

private lemma det_re_ofReal_smul_one {m : ℕ} (σ : ℝ) :
    ((σ : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ)).det.re = σ ^ (2 * m) := by
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, Complex.ofReal_re, ← pow_mul]

private lemma re_star_dotProduct_inv_smul_one {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (ε : Fin m → ℂ) :
    (star ε ⬝ᵥ (((σ : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹ *ᵥ ε)).re =
      (∑ i, ‖ε i‖ ^ 2) / σ ^ 2 := by
  rw [inv_ofReal_smul_one hσ, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul, dotProduct, Complex.re_sum, inv_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- For `0 < σ`, `complexGaussianNoisePDF σ ε` equals the real-valued proper complex Gaussian
density `TauCeti.Probability.properComplexGaussianPDFReal 0 ((σ ^ 2 : ℂ) • 1) ε`. -/
theorem complexGaussianNoisePDF_eq_properComplexGaussianPDFReal {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (ε : Fin m → ℂ) :
    complexGaussianNoisePDF σ ε =
      TauCeti.Probability.properComplexGaussianPDFReal 0
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) ε := by
  have hC := posDef_ofReal_smul_one (m := m) hσ
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 ε hC, sub_zero,
    re_star_dotProduct_inv_smul_one hσ ε, det_re_ofReal_smul_one σ, Fintype.card_fin,
    complexGaussianNoisePDF_of_pos hσ, neg_div]
  ring

/-- For `0 < σ`, `complexGaussianNoisePDF σ` integrates to `1` over `Fin m → ℂ`. -/
theorem integral_complexGaussianNoisePDF_eq_one {m : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ∫ ε : Fin m → ℂ, complexGaussianNoisePDF σ ε = 1 := by
  simp_rw [complexGaussianNoisePDF_eq_properComplexGaussianPDFReal hσ]
  exact TauCeti.Probability.integral_properComplexGaussianPDFReal_eq_one 0
    (posDef_ofReal_smul_one hσ)

/-- Complex Gaussian likelihood density `f_{Y|Z}(y | z) = f_E(y - F *ᵥ z)` for the linear
observation model `y = F *ᵥ z + ε`. -/
def complexLikelihood {m n : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℂ)
    (z : Fin n → ℂ) (y : Fin m → ℂ) : ℝ :=
  complexGaussianNoisePDF σ (y - F *ᵥ z)

/-- Defining formula for `complexLikelihood`. -/
theorem complexLikelihood_def {m n : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℂ)
    (z : Fin n → ℂ) (y : Fin m → ℂ) :
    complexLikelihood σ F z y = complexGaussianNoisePDF σ (y - F *ᵥ z) := rfl

/-- Explicit formula for `complexLikelihood` when `0 < σ`. -/
@[simp]
theorem complexLikelihood_of_pos {m n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (F : Matrix (Fin m) (Fin n) ℂ) (z : Fin n → ℂ) (y : Fin m → ℂ) :
    complexLikelihood σ F z y =
      1 / (Real.pi ^ m * σ ^ (2 * m)) * Real.exp (-(∑ i, ‖(y - F *ᵥ z) i‖ ^ 2) / σ ^ 2) :=
  complexGaussianNoisePDF_of_pos hσ _

/-- `complexLikelihood` vanishes when `σ ≤ 0`. -/
@[simp]
theorem complexLikelihood_of_nonpos {m n : ℕ} {σ : ℝ} (hσ : σ ≤ 0)
    (F : Matrix (Fin m) (Fin n) ℂ) (z : Fin n → ℂ) (y : Fin m → ℂ) :
    complexLikelihood σ F z y = 0 :=
  complexGaussianNoisePDF_of_nonpos hσ _

/-- `complexLikelihood` is nonnegative everywhere. -/
theorem complexLikelihood_nonneg {m n : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℂ)
    (z : Fin n → ℂ) (y : Fin m → ℂ) : 0 ≤ complexLikelihood σ F z y :=
  complexGaussianNoisePDF_nonneg σ _

/-- Measurability of `complexLikelihood σ F z` in the observation `y`. -/
@[fun_prop]
theorem measurable_complexLikelihood {m n : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℂ)
    (z : Fin n → ℂ) : Measurable (complexLikelihood σ F z) :=
  (measurable_complexGaussianNoisePDF σ).comp (measurable_id.sub measurable_const)

/-- For `0 < σ`, `complexLikelihood σ F z y` equals the proper complex Gaussian density with mean
`F *ᵥ z` and covariance `(σ ^ 2 : ℂ) • 1`. -/
theorem complexLikelihood_eq_properComplexGaussianPDFReal {m n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (F : Matrix (Fin m) (Fin n) ℂ) (z : Fin n → ℂ) (y : Fin m → ℂ) :
    complexLikelihood σ F z y =
      TauCeti.Probability.properComplexGaussianPDFReal (F *ᵥ z)
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) y := by
  have hC := posDef_ofReal_smul_one (m := m) hσ
  rw [complexLikelihood_of_pos hσ,
    TauCeti.Probability.properComplexGaussianPDFReal_of_posDef (F *ᵥ z) y hC,
    re_star_dotProduct_inv_smul_one hσ (y - F *ᵥ z), det_re_ofReal_smul_one σ, Fintype.card_fin,
    neg_div]
  ring

/-- For `0 < σ`, `complexLikelihood σ F z` integrates to `1` over `y : Fin m → ℂ`. -/
theorem integral_complexLikelihood_eq_one {m n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (F : Matrix (Fin m) (Fin n) ℂ) (z : Fin n → ℂ) :
    ∫ y : Fin m → ℂ, complexLikelihood σ F z y = 1 := by
  simp_rw [complexLikelihood_eq_properComplexGaussianPDFReal hσ]
  exact TauCeti.Probability.integral_properComplexGaussianPDFReal_eq_one (F *ᵥ z)
    (posDef_ofReal_smul_one hσ)

/-! ### Section 2.2: Magnitude–Phase Splitting, Priors, and Hyperprior -/

/-- Componentwise magnitude–phase representation `(g ⊙ exp(i φ))_j = g_j * exp(i φ_j)` of a
complex signal from real magnitude `g` and phase `φ`. -/
def splitMagPhase {n : ℕ} (g φ : Fin n → ℝ) : Fin n → ℂ :=
  fun j ↦ (g j : ℂ) * Complex.exp (Complex.I * (φ j : ℂ))

/-- Defining formula for `splitMagPhase`. -/
theorem splitMagPhase_def {n : ℕ} (g φ : Fin n → ℝ) :
    splitMagPhase g φ = fun j ↦ (g j : ℂ) * Complex.exp (Complex.I * (φ j : ℂ)) := rfl

/-- Coordinate evaluation of `splitMagPhase`. -/
@[simp]
theorem splitMagPhase_apply {n : ℕ} (g φ : Fin n → ℝ) (j : Fin n) :
    splitMagPhase g φ j = (g j : ℂ) * Complex.exp (Complex.I * (φ j : ℂ)) := rfl

/-- For nonnegative `g j`, the complex modulus of `splitMagPhase g φ j` equals `g j`. -/
theorem norm_splitMagPhase_apply {n : ℕ} {g : Fin n → ℝ} (φ : Fin n → ℝ) {j : Fin n}
    (hg : 0 ≤ g j) : ‖splitMagPhase g φ j‖ = g j := by
  rw [splitMagPhase_apply, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hg]

/-- Squared Euclidean norm of `splitMagPhase g φ` equals `∑ j, g j ^ 2`. -/
theorem norm_splitMagPhase_sq {n : ℕ} (g φ : Fin n → ℝ) :
    ∑ j, ‖splitMagPhase g φ j‖ ^ 2 = ∑ j, g j ^ 2 := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [splitMagPhase_apply, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- Unnormalized Laplace-magnitude prior kernel `(2η)⁻ⁿ * exp (- (∑ j, ‖z j‖) / η)` for
complex signals with sparse magnitude (returning `0` for `η ≤ 0`). -/
def sparseMagPriorKernel {n : ℕ} (η : ℝ) (z : Fin n → ℂ) : ℝ :=
  if 0 < η then (2 * η)⁻¹ ^ n * Real.exp (-(∑ j, ‖z j‖) / η) else 0

/-- Defining formula for `sparseMagPriorKernel`. -/
theorem sparseMagPriorKernel_def {n : ℕ} (η : ℝ) (z : Fin n → ℂ) :
    sparseMagPriorKernel η z =
      if 0 < η then (2 * η)⁻¹ ^ n * Real.exp (-(∑ j, ‖z j‖) / η) else 0 := rfl

/-- Explicit formula for `sparseMagPriorKernel` when `0 < η`. -/
@[simp]
theorem sparseMagPriorKernel_of_pos {n : ℕ} {η : ℝ} (hη : 0 < η) (z : Fin n → ℂ) :
    sparseMagPriorKernel η z = (2 * η)⁻¹ ^ n * Real.exp (-(∑ j, ‖z j‖) / η) :=
  ite_eq_left hη

/-- `sparseMagPriorKernel` vanishes when `η ≤ 0`. -/
@[simp]
theorem sparseMagPriorKernel_of_nonpos {n : ℕ} {η : ℝ} (hη : η ≤ 0) (z : Fin n → ℂ) :
    sparseMagPriorKernel η z = 0 :=
  ite_eq_right (not_lt.mpr hη)

/-- `sparseMagPriorKernel` is nonnegative everywhere. -/
theorem sparseMagPriorKernel_nonneg {n : ℕ} (η : ℝ) (z : Fin n → ℂ) :
    0 ≤ sparseMagPriorKernel η z := by
  rw [sparseMagPriorKernel_def]; split_ifs <;> positivity

/-- Expression of `sparseMagPriorKernel` in real and imaginary coordinates
`√((z j).re ^ 2 + (z j).im ^ 2)`. -/
theorem sparseMagPriorKernel_eq_re_im {n : ℕ} {η : ℝ} (hη : 0 < η) (z : Fin n → ℂ) :
    sparseMagPriorKernel η z =
      (2 * η)⁻¹ ^ n * Real.exp (-(∑ j, Real.sqrt ((z j).re ^ 2 + (z j).im ^ 2)) / η) := by
  rw [sparseMagPriorKernel_of_pos hη]
  have hsum : ∑ j, ‖z j‖ = ∑ j, Real.sqrt ((z j).re ^ 2 + (z j).im ^ 2) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
  rw [hsum]

/-- Expression of `sparseMagPriorKernel` on `a + i b` for real coordinate vectors `a, b`. -/
theorem sparseMagPriorKernel_add_I {n : ℕ} {η : ℝ} (hη : 0 < η) (a b : Fin n → ℝ) :
    sparseMagPriorKernel η (fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I) =
      (2 * η)⁻¹ ^ n * Real.exp (-(∑ j, Real.sqrt (a j ^ 2 + b j ^ 2)) / η) := by
  rw [sparseMagPriorKernel_eq_re_im hη]; simp

/-- For `0 < η`, `sparseMagPriorKernel η z` equals the product of centered 1D Laplace densities
evaluated at the coordinate moduli `‖z j‖`. -/
theorem sparseMagPriorKernel_eq_prod_laplacePDFReal {n : ℕ} {η : ℝ} (hη : 0 < η)
    (z : Fin n → ℂ) :
    sparseMagPriorKernel η z = ∏ j : Fin n, TauCeti.Probability.laplacePDFReal 0 η ‖z j‖ := by
  rw [sparseMagPriorKernel_of_pos hη]
  simp_rw [TauCeti.Probability.laplacePDFReal_of_pos hη, sub_zero, abs_norm,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- Measurability of `sparseMagPriorKernel η`. -/
@[fun_prop]
theorem measurable_sparseMagPriorKernel {n : ℕ} (η : ℝ) :
    Measurable (sparseMagPriorKernel (n := n) η) := by
  by_cases hη : 0 < η
  · rw [show sparseMagPriorKernel (n := n) η = fun z ↦
        (2 * η)⁻¹ ^ n * Real.exp (-(∑ j, ‖z j‖) / η) from
      funext (sparseMagPriorKernel_of_pos hη)]
    fun_prop
  · rw [show sparseMagPriorKernel (n := n) η = fun _ ↦ (0 : ℝ) from
      funext (sparseMagPriorKernel_of_nonpos (not_lt.mp hη))]
    exact measurable_const

/-- Unnormalized Laplace-type prior kernel on positive magnitude vectors `g : Fin n → ℝ` with
sparsifying transform matrix `L : Matrix (Fin k) (Fin n) ℝ`, vanishing outside the positive
orthant `(0, ∞)^n` or when `η ≤ 0`. -/
def sparseTransformPriorKernel {n k : ℕ} (η : ℝ) (L : Matrix (Fin k) (Fin n) ℝ)
    (g : Fin n → ℝ) : ℝ :=
  if 0 < η ∧ ∀ j, 0 < g j then
    (2 * η)⁻¹ ^ k * Real.exp (-(∑ i, |(L *ᵥ g) i|) / η)
  else 0

/-- Defining formula for `sparseTransformPriorKernel`. -/
theorem sparseTransformPriorKernel_def {n k : ℕ} (η : ℝ) (L : Matrix (Fin k) (Fin n) ℝ)
    (g : Fin n → ℝ) :
    sparseTransformPriorKernel η L g =
      if 0 < η ∧ ∀ j, 0 < g j then
        (2 * η)⁻¹ ^ k * Real.exp (-(∑ i, |(L *ᵥ g) i|) / η)
      else 0 := rfl

/-- Explicit formula for `sparseTransformPriorKernel` on positive magnitude vectors with
`0 < η`. -/
@[simp]
theorem sparseTransformPriorKernel_of_pos {n k : ℕ} {η : ℝ} (hη : 0 < η)
    (L : Matrix (Fin k) (Fin n) ℝ) {g : Fin n → ℝ} (hg : ∀ j, 0 < g j) :
    sparseTransformPriorKernel η L g = (2 * η)⁻¹ ^ k * Real.exp (-(∑ i, |(L *ᵥ g) i|) / η) :=
  ite_eq_left ⟨hη, hg⟩

/-- `sparseTransformPriorKernel` is nonnegative everywhere. -/
theorem sparseTransformPriorKernel_nonneg {n k : ℕ} (η : ℝ) (L : Matrix (Fin k) (Fin n) ℝ)
    (g : Fin n → ℝ) : 0 ≤ sparseTransformPriorKernel η L g := by
  rw [sparseTransformPriorKernel_def]
  split_ifs with h
  · have := h.1; positivity
  · exact le_rfl

/-- On the positive orthant with `0 < η`, `sparseTransformPriorKernel η L g` factors as a product
of centered Laplace densities evaluated at `(L *ᵥ g) i`. -/
theorem sparseTransformPriorKernel_eq_prod_laplacePDFReal {n k : ℕ} {η : ℝ} (hη : 0 < η)
    (L : Matrix (Fin k) (Fin n) ℝ) {g : Fin n → ℝ} (hg : ∀ j, 0 < g j) :
    sparseTransformPriorKernel η L g =
      ∏ i : Fin k, TauCeti.Probability.laplacePDFReal 0 η ((L *ᵥ g) i) := by
  rw [sparseTransformPriorKernel_of_pos hη L hg]
  simp_rw [TauCeti.Probability.laplacePDFReal_of_pos hη, sub_zero,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- Measurability of `sparseTransformPriorKernel η L`. -/
@[fun_prop]
theorem measurable_sparseTransformPriorKernel {n k : ℕ} (η : ℝ)
    (L : Matrix (Fin k) (Fin n) ℝ) :
    Measurable (sparseTransformPriorKernel η L) := by
  by_cases hη : 0 < η
  · rw [show sparseTransformPriorKernel η L = fun g ↦
        if 0 < η ∧ ∀ j, 0 < g j then
          (2 * η)⁻¹ ^ k * Real.exp (-(∑ i, |(L *ᵥ g) i|) / η)
        else 0 from funext (sparseTransformPriorKernel_def η L)]
    refine Measurable.ite ?_ ?_ measurable_const
    · have : {g : Fin n → ℝ | 0 < η ∧ ∀ j, 0 < g j} =
          Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)) := by
        ext g; simp [hη]
      rw [this]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
    · have hsum : Measurable fun g : Fin n → ℝ ↦ ∑ i, |(L *ᵥ g) i| := by
        refine Finset.measurable_sum _ fun i _ ↦ ?_
        have hrow : Measurable fun g : Fin n → ℝ ↦ ∑ j, L i j * g j :=
          Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
        exact continuous_abs.measurable.comp hrow
      exact measurable_const.mul ((hsum.neg.div_const η).exp)
  · rw [show sparseTransformPriorKernel η L = fun _ ↦ (0 : ℝ) from
      funext fun g ↦ ite_eq_right fun h ↦ hη h.1]
    exact measurable_const

/-- Uniform phase prior density `(2π)⁻ⁿ * 1_{[-π, π)^n}(φ)` on `Fin n → ℝ`. -/
def uniformPhasePriorPDF {n : ℕ} (φ : Fin n → ℝ) : ℝ :=
  if ∀ i, φ i ∈ Set.Ico (-Real.pi) Real.pi then (2 * Real.pi)⁻¹ ^ n else 0

/-- Defining formula for `uniformPhasePriorPDF`. -/
theorem uniformPhasePriorPDF_def {n : ℕ} (φ : Fin n → ℝ) :
    uniformPhasePriorPDF φ =
      if ∀ i, φ i ∈ Set.Ico (-Real.pi) Real.pi then (2 * Real.pi)⁻¹ ^ n else 0 := rfl

/-- Value of `uniformPhasePriorPDF` inside `[-π, π)^n`. -/
@[simp]
theorem uniformPhasePriorPDF_of_mem {n : ℕ} {φ : Fin n → ℝ}
    (hφ : φ ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Ico (-Real.pi) Real.pi)) :
    uniformPhasePriorPDF φ = (2 * Real.pi)⁻¹ ^ n :=
  ite_eq_left (Set.mem_univ_pi.mp hφ)

/-- `uniformPhasePriorPDF` vanishes outside `[-π, π)^n`. -/
@[simp]
theorem uniformPhasePriorPDF_of_notMem {n : ℕ} {φ : Fin n → ℝ}
    (hφ : φ ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Ico (-Real.pi) Real.pi)) :
    uniformPhasePriorPDF φ = 0 :=
  ite_eq_right fun h ↦ hφ (Set.mem_univ_pi.mpr h)

/-- `uniformPhasePriorPDF` is nonnegative everywhere. -/
theorem uniformPhasePriorPDF_nonneg {n : ℕ} (φ : Fin n → ℝ) :
    0 ≤ uniformPhasePriorPDF φ := by
  rw [uniformPhasePriorPDF_def]; split_ifs <;> positivity

/-- Measurability of `uniformPhasePriorPDF`. -/
@[fun_prop]
theorem measurable_uniformPhasePriorPDF {n : ℕ} :
    Measurable (uniformPhasePriorPDF (n := n)) := by
  rw [show (uniformPhasePriorPDF (n := n)) = fun φ ↦
      if ∀ i, φ i ∈ Set.Ico (-Real.pi) Real.pi then (2 * Real.pi)⁻¹ ^ n else 0 from
    funext uniformPhasePriorPDF_def]
  have hset : {φ : Fin n → ℝ | ∀ i, φ i ∈ Set.Ico (-Real.pi) Real.pi} =
      Set.univ.pi (fun _ : Fin n ↦ Set.Ico (-Real.pi) Real.pi) := by ext φ; simp
  refine Measurable.ite ?_ measurable_const measurable_const
  rw [hset]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- The integral of `uniformPhasePriorPDF` over `[-π, π)^n` equals `1`. -/
theorem setIntegral_uniformPhasePriorPDF_eq_one (n : ℕ) :
    ∫ φ in Set.univ.pi (fun _ : Fin n ↦ Set.Ico (-Real.pi) Real.pi),
      uniformPhasePriorPDF φ = 1 := by
  let S : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n ↦ Set.Ico (-Real.pi) Real.pi)
  have hcongr : ∫ φ in S, uniformPhasePriorPDF φ = ∫ _ in S, (2 * Real.pi)⁻¹ ^ n :=
    setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
      fun _ hφ ↦ uniformPhasePriorPDF_of_mem hφ
  have hvol : (volume : Measure (Fin n → ℝ)).real S = (2 * Real.pi) ^ n := by
    dsimp only [S]
    rw [Measure.real, volume_pi_pi]
    simp only [Real.volume_Ico, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * Real.pi),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * Real.pi) ^ n)]
  rw [hcongr, setIntegral_const, smul_eq_mul, hvol, ← mul_pow,
    mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_pow]

/-- The integral of `uniformPhasePriorPDF` over `Fin n → ℝ` equals `1`. -/
theorem integral_uniformPhasePriorPDF_eq_one (n : ℕ) :
    ∫ φ : Fin n → ℝ, uniformPhasePriorPDF φ = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.univ.pi (fun _ : Fin n ↦ Set.Ico (-Real.pi) Real.pi))
      (fun φ hφ ↦ uniformPhasePriorPDF_of_notMem hφ),
    setIntegral_uniformPhasePriorPDF_eq_one]

/-- Gamma hyperprior probability density on `η⁻²` with shape `r > 0` and rate `δ > 0`, defined
via `ProbabilityTheory.gammaPDFReal` and vanishing unless `0 < r ∧ 0 < δ`. -/
def gammaHyperpriorPDF (r δ x : ℝ) : ℝ :=
  if 0 < r ∧ 0 < δ then ProbabilityTheory.gammaPDFReal r δ x else 0

/-- Defining formula for `gammaHyperpriorPDF`. -/
theorem gammaHyperpriorPDF_def (r δ x : ℝ) :
    gammaHyperpriorPDF r δ x =
      if 0 < r ∧ 0 < δ then ProbabilityTheory.gammaPDFReal r δ x else 0 := rfl

/-- When `0 < r` and `0 < δ`, `gammaHyperpriorPDF r δ x` equals
`ProbabilityTheory.gammaPDFReal r δ x`. -/
@[simp]
theorem gammaHyperpriorPDF_of_pos {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (x : ℝ) :
    gammaHyperpriorPDF r δ x = ProbabilityTheory.gammaPDFReal r δ x :=
  ite_eq_left ⟨hr, hδ⟩

/-- `gammaHyperpriorPDF` vanishes unless both `r > 0` and `δ > 0`. -/
@[simp]
theorem gammaHyperpriorPDF_of_not_pos {r δ : ℝ} (h : ¬ (0 < r ∧ 0 < δ)) (x : ℝ) :
    gammaHyperpriorPDF r δ x = 0 :=
  ite_eq_right h

/-- Explicit gamma density formula for `gammaHyperpriorPDF` when `0 < r`, `0 < δ`, and `0 < x`. -/
theorem gammaHyperpriorPDF_of_pos_of_pos {r δ x : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hx : 0 < x) :
    gammaHyperpriorPDF r δ x =
      δ ^ r / Real.Gamma r * x ^ (r - 1) * Real.exp (-(δ * x)) := by
  rw [gammaHyperpriorPDF_of_pos hr hδ, ProbabilityTheory.gammaPDFReal, ite_eq_left hx.le]

/-- `gammaHyperpriorPDF` is nonnegative everywhere. -/
theorem gammaHyperpriorPDF_nonneg (r δ x : ℝ) : 0 ≤ gammaHyperpriorPDF r δ x := by
  rw [gammaHyperpriorPDF_def]
  split_ifs with h
  · exact ProbabilityTheory.gammaPDFReal_nonneg h.1 h.2 x
  · exact le_rfl

/-- Measurability of `gammaHyperpriorPDF r δ`. -/
@[fun_prop]
theorem measurable_gammaHyperpriorPDF (r δ : ℝ) : Measurable (gammaHyperpriorPDF r δ) := by
  by_cases h : 0 < r ∧ 0 < δ
  · rw [show gammaHyperpriorPDF r δ = ProbabilityTheory.gammaPDFReal r δ from
      funext (gammaHyperpriorPDF_of_pos h.1 h.2)]
    exact ProbabilityTheory.measurable_gammaPDFReal r δ
  · rw [show gammaHyperpriorPDF r δ = fun _ ↦ (0 : ℝ) from
      funext (gammaHyperpriorPDF_of_not_pos h)]
    exact measurable_const

/-- For `0 < r` and `0 < δ`, `gammaHyperpriorPDF r δ` integrates to `1` over `ℝ`. -/
theorem integral_gammaHyperpriorPDF_eq_one {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∫ x : ℝ, gammaHyperpriorPDF r δ x = 1 := by
  simp_rw [gammaHyperpriorPDF_of_pos hr hδ]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (ProbabilityTheory.gammaPDFReal_nonneg hr hδ))
    (ProbabilityTheory.measurable_gammaPDFReal r δ).aestronglyMeasurable]
  change (∫⁻ x, ProbabilityTheory.gammaPDF r δ x).toReal = 1
  rw [ProbabilityTheory.lintegral_gammaPDF_eq_one hr hδ, ENNReal.toReal_one]

/-! ### Section 3: Gaussian–Exponential Scale Mixture of the Laplace Distribution -/

private lemma gaussian_mul_exponential_eq_of_pos {η z s : ℝ} (hs : 0 < s) :
    (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(z ^ 2) / (2 * s)) *
        ProbabilityTheory.exponentialPDFReal (2 * η ^ 2)⁻¹ s =
      (Real.sqrt (2 * Real.pi))⁻¹ * (2 * η ^ 2)⁻¹ *
        ProbabilityTheory.gigKernel (1 / 2) (η ^ 2)⁻¹ (z ^ 2) s := by
  rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal, ite_eq_left hs.le,
    Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one,
    ProbabilityTheory.gigKernel_of_pos _ _ _ hs]
  have hsqrt : (Real.sqrt (2 * Real.pi * s))⁻¹ =
      (Real.sqrt (2 * Real.pi))⁻¹ * s ^ ((1 / 2 : ℝ) - 1) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), mul_inv]
    simp_rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_neg hs.le]
    congr 2
    norm_num
  have hexp : -(z ^ 2) / (2 * s) + -((2 * η ^ 2)⁻¹ * s) =
      -((η ^ 2)⁻¹ * s + z ^ 2 / s) / 2 := by
    field_simp
    ring
  rw [hsqrt]
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * s ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(z ^ 2) / (2 * s)) *
        ((2 * η ^ 2)⁻¹ * Real.exp (-((2 * η ^ 2)⁻¹ * s)))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (2 * η ^ 2)⁻¹ *
          (s ^ ((1 / 2 : ℝ) - 1) *
            (Real.exp (-(z ^ 2) / (2 * s)) * Real.exp (-((2 * η ^ 2)⁻¹ * s)))) := by ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (2 * η ^ 2)⁻¹ *
          (s ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((η ^ 2)⁻¹ * s + z ^ 2 / s) / 2)) := by
        rw [← Real.exp_add, hexp]

private lemma gaussian_mul_exponential_zero_eq_of_pos {η s : ℝ} (hs : 0 < s) :
    (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(0 ^ 2 : ℝ) / (2 * s)) *
        ProbabilityTheory.exponentialPDFReal (2 * η ^ 2)⁻¹ s =
      (Real.sqrt (2 * Real.pi))⁻¹ * (2 * η ^ 2)⁻¹ *
        (s ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((2 * η ^ 2)⁻¹ * s))) := by
  rw [gaussian_mul_exponential_eq_of_pos hs, ProbabilityTheory.gigKernel_of_pos _ _ _ hs,
    zero_pow two_ne_zero, zero_div, add_zero]
  congr 2
  ring_nf

/-- Integrability on `(0, ∞)` of the Gaussian–exponential scale-mixture integrand. -/
theorem integrableOn_gaussian_mul_exponential_Ioi {η : ℝ} (hη : 0 < η) (z : ℝ) :
    IntegrableOn
      (fun s : ℝ ↦ (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(z ^ 2) / (2 * s)) *
        ProbabilityTheory.exponentialPDFReal (2 * η ^ 2)⁻¹ s)
      (Set.Ioi 0) := by
  by_cases hz : z = 0
  · subst hz
    have hgamma : IntegrableOn
        (fun s : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * η ^ 2)⁻¹ *
          (s ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((2 * η ^ 2)⁻¹ * s))))
        (Set.Ioi 0) := by
      have h := Real.GammaIntegral_convergent (s := (1 / 2 : ℝ)) (by norm_num)
      have hcomp := (integrableOn_Ioi_comp_mul_left_iff
        (fun x ↦ Real.exp (-x) * x ^ ((1 / 2 : ℝ) - 1)) 0
        (by positivity : 0 < (2 * η ^ 2)⁻¹)).mpr (by simpa using h)
      have hpow : IntegrableOn
          (fun x : ℝ ↦ ((2 * η ^ 2)⁻¹) ^ ((1 / 2 : ℝ) - 1) *
            (Real.exp (-((2 * η ^ 2)⁻¹ * x)) * x ^ ((1 / 2 : ℝ) - 1)))
          (Set.Ioi 0) := by
        refine IntegrableOn.congr_fun hcomp (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
        rw [Real.mul_rpow (by positivity) hx.le]
        ring
      have hres := Integrable.const_mul hpow (((2 * η ^ 2)⁻¹) ^ ((1 / 2 : ℝ) - 1))⁻¹
      have hint : IntegrableOn
          (fun s : ℝ ↦ Real.exp (-((2 * η ^ 2)⁻¹ * s)) * s ^ ((1 / 2 : ℝ) - 1))
          (Set.Ioi 0) := by
        refine IntegrableOn.congr_fun hres (fun x _ ↦ ?_) measurableSet_Ioi
        rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne', one_mul]
      exact IntegrableOn.congr_fun
        (Integrable.const_mul hint ((Real.sqrt (2 * Real.pi))⁻¹ * (2 * η ^ 2)⁻¹))
        (fun s _ ↦ by ring) measurableSet_Ioi
    exact IntegrableOn.congr_fun hgamma
      (fun s hs ↦ (gaussian_mul_exponential_zero_eq_of_pos hs).symm) measurableSet_Ioi
  · have hgig : IntegrableOn
        (fun s : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * η ^ 2)⁻¹ *
          ProbabilityTheory.gigKernel (1 / 2) (η ^ 2)⁻¹ (z ^ 2) s)
        (Set.Ioi 0) :=
      Integrable.const_mul
        (ProbabilityTheory.integrableOn_gigKernel_Ioi (1 / 2) (by positivity)
          (sq_pos_of_ne_zero hz)) _
    exact IntegrableOn.congr_fun hgig
      (fun s hs ↦ (gaussian_mul_exponential_eq_of_pos hs).symm) measurableSet_Ioi

/-- **Gaussian–exponential scale mixture of the Laplace distribution**: for `0 < η` and `z : ℝ`,
the centered Laplace density `TauCeti.Probability.laplacePDFReal 0 η z` equals the integral over
`s ∈ (0, ∞)` of the centered Gaussian density of variance `s` against the exponential density of
rate `(2 * η ^ 2)⁻¹`. -/
theorem laplace_eq_integral_gaussian_mul_exponential {η : ℝ} (hη : 0 < η) (z : ℝ) :
    TauCeti.Probability.laplacePDFReal 0 η z =
      ∫ s in Set.Ioi (0 : ℝ),
        (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(z ^ 2) / (2 * s)) *
          ProbabilityTheory.exponentialPDFReal (2 * η ^ 2)⁻¹ s := by
  rw [TauCeti.Probability.laplacePDFReal_of_pos hη, sub_zero]
  by_cases hz : z = 0
  · subst hz
    rw [abs_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
      setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ gaussian_mul_exponential_zero_eq_of_pos hs,
      integral_const_mul, setIntegral_congr_fun measurableSet_Ioi (fun s _ ↦ by rfl),
      integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2)
        (by positivity : 0 < (2 * η ^ 2)⁻¹),
      Real.Gamma_one_half_eq, one_div, inv_inv, ← Real.sqrt_eq_rpow]
    have hsqrt_eta : Real.sqrt (2 * η ^ 2) * Real.sqrt Real.pi = Real.sqrt (2 * Real.pi) * η := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2), Real.sqrt_sq hη.le, mul_assoc,
        mul_comm η (Real.sqrt Real.pi), ← mul_assoc,
        ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
    rw [hsqrt_eta]
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne, hη.ne']
  · rw [setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ gaussian_mul_exponential_eq_of_pos hs,
      integral_const_mul, ProbabilityTheory.integral_gigKernel_Ioi (1 / 2)
        (by positivity : 0 < (η ^ 2)⁻¹) (sq_pos_of_ne_zero hz),
      ProbabilityTheory.gigNormConst_def]
    have harg : Real.sqrt ((η ^ 2)⁻¹ * z ^ 2) = |z| / η := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hη.le, Real.sqrt_sq_eq_abs,
        inv_mul_eq_div]
    have harg_pos : 0 < |z| / η := div_pos (abs_pos.mpr hz) hη
    have hpow : (z ^ 2 / (η ^ 2)⁻¹) ^ ((1 / 2 : ℝ) / 2) = Real.sqrt (|z| * η) := by
      have hsq : z ^ 2 / (η ^ 2)⁻¹ = (|z| * η) ^ 2 := by rw [mul_pow, sq_abs, div_inv_eq_mul]
      rw [hsq, ← Real.rpow_natCast (|z| * η) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) / 2) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    rw [harg, hpow, Real.besselK_one_half harg_pos]
    have hprod_sqrt : Real.sqrt (|z| * η) * Real.sqrt (Real.pi / (2 * (|z| / η))) =
        Real.sqrt (2 * Real.pi) * η / 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      have hinside : |z| * η * (Real.pi / (2 * (|z| / η))) = (2 * Real.pi) * (η / 2) ^ 2 := by
        have habs : |z| ≠ 0 := abs_ne_zero.mpr hz
        field_simp [habs, hη.ne']
      rw [hinside, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      ring
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    calc
      (2 * η)⁻¹ * Real.exp (-|z| / η)
        = (Real.sqrt (2 * Real.pi))⁻¹ * (2 * η ^ 2)⁻¹ * 2 *
            (Real.sqrt (2 * Real.pi) * η / 2) * Real.exp (-(|z| / η)) := by
          rw [neg_div]; field_simp [hne, hη.ne']
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (2 * η ^ 2)⁻¹ * 2 *
            (Real.sqrt (|z| * η) * Real.sqrt (Real.pi / (2 * (|z| / η)))) *
            Real.exp (-(|z| / η)) := by rw [hprod_sqrt]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (2 * η ^ 2)⁻¹ *
            (2 * Real.sqrt (|z| * η) *
              (Real.sqrt (Real.pi / (2 * (|z| / η))) * Real.exp (-(|z| / η)))) := by ring

/-- Factored form of the multivariate Gaussian–exponential scale mixture: the product over `Fin k`
of centered Laplace densities at `(L *ᵥ x) i` equals the `k`-fold integral over `(0, ∞)^k` of the
product of coordinatewise Gaussian and exponential factors. -/
theorem prod_laplace_eq_integral_prod_factors {k n : ℕ} {η : ℝ} (hη : 0 < η)
    (L : Matrix (Fin k) (Fin n) ℝ) (x : Fin n → ℝ) :
    (∏ i : Fin k, TauCeti.Probability.laplacePDFReal 0 η ((L *ᵥ x) i)) =
      ∫ s in Set.univ.pi (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)),
        ∏ i : Fin k,
          ((Real.sqrt (2 * Real.pi * s i))⁻¹ * Real.exp (-((L *ᵥ x) i ^ 2) / (2 * s i)) *
            ProbabilityTheory.exponentialPDFReal (2 * η ^ 2)⁻¹ (s i)) := by
  have hpi : (volume : Measure (Fin k → ℝ)).restrict
      (Set.univ.pi (fun _ : Fin k ↦ Set.Ioi (0 : ℝ))) =
      Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hpi, integral_fintype_prod_eq_prod (fun i t ↦
    (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-((L *ᵥ x) i ^ 2) / (2 * t)) *
      ProbabilityTheory.exponentialPDFReal (2 * η ^ 2)⁻¹ t)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact laplace_eq_integral_gaussian_mul_exponential hη ((L *ᵥ x) i)

private lemma inv_diagonal_of_pos {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) :
    (Matrix.diagonal s)⁻¹ = Matrix.diagonal (fun i ↦ (s i)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [(hs i).ne']
  · simp [Matrix.diagonal_apply_ne, hij]

private lemma prod_sqrt_eq_sqrt_prod {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) :
    ∏ i : Fin k, Real.sqrt (s i) = Real.sqrt (∏ i : Fin k, s i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ih (fun i ↦ hs i.succ),
      Real.sqrt_mul (hs 0).le]

/-- Multivariate Gaussian–exponential scale mixture of the Laplace prior: for `0 < η`,
`L : Matrix (Fin k) (Fin n) ℝ`, and `x : Fin n → ℝ`, the product of Laplace densities at
`(L *ᵥ x) i` equals the `k`-fold integral over `(0, ∞)^k` of the multivariate Gaussian density in
`L *ᵥ x` with covariance `D(s)` multiplied by the product of exponential scale densities. -/
theorem prod_laplace_eq_integral_prod {k n : ℕ} {η : ℝ} (hη : 0 < η)
    (L : Matrix (Fin k) (Fin n) ℝ) (x : Fin n → ℝ) :
    (∏ i : Fin k, TauCeti.Probability.laplacePDFReal 0 η ((L *ᵥ x) i)) =
      ∫ s in Set.univ.pi (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)),
        ((2 * Real.pi) ^ ((k : ℝ) / 2) * Real.sqrt (Matrix.diagonal s).det)⁻¹ *
          Real.exp (-2⁻¹ * ((L *ᵥ x) ⬝ᵥ (Matrix.diagonal s)⁻¹ *ᵥ (L *ᵥ x))) *
          ((2 ^ k * η ^ (2 * k))⁻¹ * Real.exp (-(∑ i, s i) / (2 * η ^ 2))) := by
  rw [prod_laplace_eq_integral_prod_factors hη L x]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun s hs ↦ ?_
  have hspos : ∀ i, 0 < s i := fun i ↦ hs i trivial
  have hsqrt_pi : (Real.sqrt (2 * Real.pi))⁻¹ ^ k = ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ := by
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 * Real.pi) ^ (1 / 2 : ℝ)) k,
      ← Real.rpow_mul (by positivity)]
    congr 2; ring
  have hsqrt_det :
      (∏ i : Fin k, (Real.sqrt (s i))⁻¹) = (Real.sqrt (Matrix.diagonal s).det)⁻¹ := by
    rw [Matrix.det_diagonal, Finset.prod_inv_distrib, prod_sqrt_eq_sqrt_prod hspos]
  have hquad : (L *ᵥ x) ⬝ᵥ (Matrix.diagonal s)⁻¹ *ᵥ (L *ᵥ x) =
      ∑ i : Fin k, (L *ᵥ x) i ^ 2 / s i := by
    rw [inv_diagonal_of_pos hspos, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_diagonal]; ring
  have hexp_gauss : (∏ i : Fin k, Real.exp (-((L *ᵥ x) i ^ 2) / (2 * s i))) =
      Real.exp (-2⁻¹ * ((L *ᵥ x) ⬝ᵥ (Matrix.diagonal s)⁻¹ *ᵥ (L *ᵥ x))) := by
    rw [← Real.exp_sum, hquad, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hexp_pdf : (∏ i : Fin k, ProbabilityTheory.exponentialPDFReal (2 * η ^ 2)⁻¹ (s i)) =
      (2 ^ k * η ^ (2 * k))⁻¹ * Real.exp (-(∑ i, s i) / (2 * η ^ 2)) := by
    have hterm : ∀ i : Fin k,
        ProbabilityTheory.exponentialPDFReal (2 * η ^ 2)⁻¹ (s i) =
          (2 * η ^ 2)⁻¹ * Real.exp (-(s i) / (2 * η ^ 2)) := fun i ↦ by
      rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal,
        ite_eq_left (hspos i).le, Real.rpow_one, Real.Gamma_one, div_one, sub_self,
        Real.rpow_zero, mul_one, neg_mul_eq_neg_mul]
      congr 2; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib, inv_pow, mul_pow, pow_mul]
  have hprod_sqrt : (∏ i : Fin k, (Real.sqrt (2 * Real.pi * s i))⁻¹) =
      ((2 * Real.pi) ^ ((k : ℝ) / 2) * Real.sqrt (Matrix.diagonal s).det)⁻¹ := by
    have hfac : ∀ i : Fin k, (Real.sqrt (2 * Real.pi * s i))⁻¹ =
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (s i))⁻¹ := fun i ↦ by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), mul_inv]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hsqrt_pi, hsqrt_det, mul_inv]
  simp_rw [Finset.prod_mul_distrib, hprod_sqrt, hexp_gauss, hexp_pdf]

/-! ### Section 3: RVBL Hierarchical Model and Full Conditionals -/

/-- Posterior precision matrix `G = σ⁻² • Fᵀ * F + Lᵀ * D(τSq⁻¹) * L` of the real-valued
Bayesian LASSO conditional distribution on `x`. -/
def rvblPrecision {m n k : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin k) (Fin n) ℝ) (τSq : Fin k → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (σ ^ 2)⁻¹ • (Fᵀ * F) + Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L

/-- Defining formula for `rvblPrecision`. -/
theorem rvblPrecision_def {m n k : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin k) (Fin n) ℝ) (τSq : Fin k → ℝ) :
    rvblPrecision σ F L τSq =
      (σ ^ 2)⁻¹ • (Fᵀ * F) + Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L := rfl

/-- Symmetry of `rvblPrecision`. -/
theorem isSymm_rvblPrecision {m n k : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin k) (Fin n) ℝ) (τSq : Fin k → ℝ) :
    (rvblPrecision σ F L τSq).IsSymm := by
  rw [rvblPrecision_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Hermitianness of the real matrix `rvblPrecision`. -/
theorem isHermitian_rvblPrecision {m n k : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin k) (Fin n) ℝ) (τSq : Fin k → ℝ) :
    (rvblPrecision σ F L τSq).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_rvblPrecision σ F L τSq)

/-- Positive definiteness of `rvblPrecision σ F L τSq` when `0 < σ`, `∀ j, 0 < τSq j`, and `L`
has trivial kernel. -/
theorem posDef_rvblPrecision {m n k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (F : Matrix (Fin m) (Fin n) ℝ) {L : Matrix (Fin k) (Fin n) ℝ}
    {τSq : Fin k → ℝ} (hτ : ∀ j, 0 < τSq j)
    (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥) :
    (rvblPrecision σ F L τSq).PosDef := by
  have h1 : ((σ ^ 2)⁻¹ • (Fᵀ * F)).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self F).smul (inv_pos.mpr (sq_pos_of_pos hσ)).le
  have hdiag : (Matrix.diagonal (fun j ↦ (τSq j)⁻¹)).PosDef :=
    Matrix.PosDef.diagonal fun j ↦ inv_pos.mpr (hτ j)
  have hinj : Function.Injective L.mulVec := by
    simpa [Matrix.coe_mulVecLin] using LinearMap.ker_eq_bot.mp hL
  have h2 : (Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag.conjTranspose_mul_mul_same hinj
  exact Matrix.PosDef.posSemidef_add h1 h2

/-- Conditional posterior mean `xbar = σ⁻² • G⁻¹ *ᵥ (Fᵀ *ᵥ y)` of the RVBL Gaussian step. -/
def rvblMean {m n k : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin k) (Fin n) ℝ) (τSq : Fin k → ℝ) (y : Fin m → ℝ) : Fin n → ℝ :=
  (σ ^ 2)⁻¹ • ((rvblPrecision σ F L τSq)⁻¹ *ᵥ (Fᵀ *ᵥ y))

/-- Defining formula for `rvblMean`. -/
theorem rvblMean_def {m n k : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin k) (Fin n) ℝ) (τSq : Fin k → ℝ) (y : Fin m → ℝ) :
    rvblMean σ F L τSq y = (σ ^ 2)⁻¹ • ((rvblPrecision σ F L τSq)⁻¹ *ᵥ (Fᵀ *ᵥ y)) := rfl

/-- Applying `rvblPrecision` to `rvblMean` recovers `(σ ^ 2)⁻¹ • (Fᵀ *ᵥ y)` whenever
`rvblPrecision` is positive definite. -/
theorem rvblPrecision_mulVec_rvblMean {m n k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (F : Matrix (Fin m) (Fin n) ℝ) {L : Matrix (Fin k) (Fin n) ℝ}
    {τSq : Fin k → ℝ} (hτ : ∀ j, 0 < τSq j)
    (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥) (y : Fin m → ℝ) :
    rvblPrecision σ F L τSq *ᵥ rvblMean σ F L τSq y = (σ ^ 2)⁻¹ • (Fᵀ *ᵥ y) := by
  have hG := posDef_rvblPrecision hσ F hτ hL
  rw [rvblMean_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hG.isUnit), Matrix.one_mulVec]

/-- Real Gaussian likelihood `f_{Y|X}(y | x)` for the RVBL hierarchical model with noise variance
`σ²`, returning `0` when `σ ≤ 0`. -/
def rvblLikelihoodPDF {m n : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  if 0 < σ then
    (2 * Real.pi * σ ^ 2) ^ (-(m : ℝ) / 2) *
      Real.exp (-(2 * σ ^ 2)⁻¹ * ∑ i, (y i - (F *ᵥ x) i) ^ 2)
  else 0

/-- Defining formula for `rvblLikelihoodPDF`. -/
theorem rvblLikelihoodPDF_def {m n : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    rvblLikelihoodPDF σ F x y =
      if 0 < σ then
        (2 * Real.pi * σ ^ 2) ^ (-(m : ℝ) / 2) *
          Real.exp (-(2 * σ ^ 2)⁻¹ * ∑ i, (y i - (F *ᵥ x) i) ^ 2)
      else 0 := rfl

/-- Explicit formula for `rvblLikelihoodPDF` when `0 < σ`. -/
@[simp]
theorem rvblLikelihoodPDF_of_pos {m n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (F : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    rvblLikelihoodPDF σ F x y =
      (2 * Real.pi * σ ^ 2) ^ (-(m : ℝ) / 2) *
        Real.exp (-(2 * σ ^ 2)⁻¹ * ∑ i, (y i - (F *ᵥ x) i) ^ 2) :=
  ite_eq_left hσ

/-- `rvblLikelihoodPDF` is nonnegative everywhere. -/
theorem rvblLikelihoodPDF_nonneg {m n : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : 0 ≤ rvblLikelihoodPDF σ F x y := by
  rw [rvblLikelihoodPDF_def]; split_ifs <;> positivity

/-- For `0 < σ`, `rvblLikelihoodPDF σ F x y` equals the product of coordinatewise real Gaussian
densities `ProbabilityTheory.gaussianPDFReal ((F *ᵥ x) i) (Real.toNNReal (σ ^ 2)) (y i)`. -/
theorem rvblLikelihoodPDF_eq_prod_gaussianPDFReal {m n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (F : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    rvblLikelihoodPDF σ F x y =
      ∏ i : Fin m,
        ProbabilityTheory.gaussianPDFReal ((F *ᵥ x) i) (Real.toNNReal (σ ^ 2)) (y i) := by
  have hfac : ∀ i : Fin m,
      ProbabilityTheory.gaussianPDFReal ((F *ᵥ x) i) (Real.toNNReal (σ ^ 2)) (y i) =
        (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          Real.exp (-(2 * σ ^ 2)⁻¹ * (y i - (F *ᵥ x) i) ^ 2) := fun i ↦ by
    rw [ProbabilityTheory.gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg σ)]
    ring_nf
  have hconst :
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ^ m = (2 * Real.pi * σ ^ 2) ^ (-(m : ℝ) / 2) := by
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 * Real.pi * σ ^ 2) ^ (1 / 2 : ℝ)) m,
      ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
    congr 1; ring
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.mul_sum, hconst, rvblLikelihoodPDF_of_pos hσ]

/-- Conditional prior kernel `|D(τSq)|^(-1/2) * exp (- 2⁻¹ * (L x)ᵀ D(τSq⁻¹) (L x))` on `x`
given scale parameters `τSq`, vanishing unless `∀ j, 0 < τSq j`. -/
def rvblPriorKernel {n k : ℕ} (L : Matrix (Fin k) (Fin n) ℝ) (τSq : Fin k → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  if ∀ j, 0 < τSq j then
    (Matrix.diagonal τSq).det ^ (-(1 : ℝ) / 2) *
      Real.exp (-2⁻¹ * ((L *ᵥ x) ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ (L *ᵥ x))))
  else 0

/-- Defining formula for `rvblPriorKernel`. -/
theorem rvblPriorKernel_def {n k : ℕ} (L : Matrix (Fin k) (Fin n) ℝ) (τSq : Fin k → ℝ)
    (x : Fin n → ℝ) :
    rvblPriorKernel L τSq x =
      if ∀ j, 0 < τSq j then
        (Matrix.diagonal τSq).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-2⁻¹ * ((L *ᵥ x) ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ (L *ᵥ x))))
      else 0 := rfl

/-- Explicit formula for `rvblPriorKernel` when all `τSq j` are positive. -/
@[simp]
theorem rvblPriorKernel_of_pos {n k : ℕ} (L : Matrix (Fin k) (Fin n) ℝ) {τSq : Fin k → ℝ}
    (hτ : ∀ j, 0 < τSq j) (x : Fin n → ℝ) :
    rvblPriorKernel L τSq x =
      (Matrix.diagonal τSq).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-2⁻¹ * ((L *ᵥ x) ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ (L *ᵥ x)))) :=
  ite_eq_left hτ

/-- `rvblPriorKernel` is nonnegative everywhere. -/
theorem rvblPriorKernel_nonneg {n k : ℕ} (L : Matrix (Fin k) (Fin n) ℝ) (τSq : Fin k → ℝ)
    (x : Fin n → ℝ) : 0 ≤ rvblPriorKernel L τSq x := by
  rw [rvblPriorKernel_def]
  split_ifs with h
  · have hdet : 0 < (Matrix.diagonal τSq).det := by
      rw [Matrix.det_diagonal]; exact Finset.prod_pos fun j _ ↦ h j
    positivity
  · exact le_rfl

/-- Product exponential hyperprior density `∏ j, (η⁻² / 2) * exp (- τSq_j * η⁻² / 2)` for the
scale variables `τSq` given `η⁻²`, vanishing when `ηInvSq ≤ 0`. -/
def rvblTauSqHyperpriorPDF {k : ℕ} (ηInvSq : ℝ) (τSq : Fin k → ℝ) : ℝ :=
  if 0 < ηInvSq then
    ∏ j : Fin k, ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j)
  else 0

/-- Defining formula for `rvblTauSqHyperpriorPDF`. -/
theorem rvblTauSqHyperpriorPDF_def {k : ℕ} (ηInvSq : ℝ) (τSq : Fin k → ℝ) :
    rvblTauSqHyperpriorPDF ηInvSq τSq =
      if 0 < ηInvSq then
        ∏ j : Fin k, ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j)
      else 0 := rfl

/-- Explicit formula for `rvblTauSqHyperpriorPDF` when `0 < ηInvSq`. -/
@[simp]
theorem rvblTauSqHyperpriorPDF_of_pos {k : ℕ} {ηInvSq : ℝ} (hη : 0 < ηInvSq) (τSq : Fin k → ℝ) :
    rvblTauSqHyperpriorPDF ηInvSq τSq =
      ∏ j : Fin k, ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j) :=
  ite_eq_left hη

/-- `rvblTauSqHyperpriorPDF` is nonnegative everywhere. -/
theorem rvblTauSqHyperpriorPDF_nonneg {k : ℕ} (ηInvSq : ℝ) (τSq : Fin k → ℝ) :
    0 ≤ rvblTauSqHyperpriorPDF ηInvSq τSq := by
  rw [rvblTauSqHyperpriorPDF_def]
  split_ifs with h
  · exact Finset.prod_nonneg fun j _ ↦
      ProbabilityTheory.exponentialPDFReal_nonneg (by positivity) _
  · exact le_rfl

/-- Unnormalized RVBL joint posterior kernel over `(x, τSq, ηInvSq)` given observation `y`. -/
def rvblJointPosteriorKernel {m n k : ℕ} (r δ σ : ℝ) (F : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℝ) (x : Fin n → ℝ) (τSq : Fin k → ℝ)
    (ηInvSq : ℝ) : ℝ :=
  rvblLikelihoodPDF σ F x y * rvblPriorKernel L τSq x * rvblTauSqHyperpriorPDF ηInvSq τSq *
    gammaHyperpriorPDF r δ ηInvSq

/-- Defining formula for `rvblJointPosteriorKernel`. -/
theorem rvblJointPosteriorKernel_def {m n k : ℕ} (r δ σ : ℝ) (F : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℝ) (x : Fin n → ℝ) (τSq : Fin k → ℝ)
    (ηInvSq : ℝ) :
    rvblJointPosteriorKernel r δ σ F L y x τSq ηInvSq =
      rvblLikelihoodPDF σ F x y * rvblPriorKernel L τSq x * rvblTauSqHyperpriorPDF ηInvSq τSq *
        gammaHyperpriorPDF r δ ηInvSq := rfl

/-- `rvblJointPosteriorKernel` is nonnegative everywhere. -/
theorem rvblJointPosteriorKernel_nonneg {m n k : ℕ} (r δ σ : ℝ) (F : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℝ) (x : Fin n → ℝ) (τSq : Fin k → ℝ)
    (ηInvSq : ℝ) : 0 ≤ rvblJointPosteriorKernel r δ σ F L y x τSq ηInvSq :=
  mul_nonneg (mul_nonneg
      (mul_nonneg (rvblLikelihoodPDF_nonneg σ F x y) (rvblPriorKernel_nonneg L τSq x))
      (rvblTauSqHyperpriorPDF_nonneg ηInvSq τSq))
    (gammaHyperpriorPDF_nonneg r δ ηInvSq)

/-- Completion-of-the-square identity for the RVBL conditional exponent in `x`. -/
theorem rvbl_completion_of_square {m n k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (F : Matrix (Fin m) (Fin n) ℝ) {L : Matrix (Fin k) (Fin n) ℝ}
    {τSq : Fin k → ℝ} (hτ : ∀ j, 0 < τSq j)
    (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥)
    (y : Fin m → ℝ) (x : Fin n → ℝ) :
    -(2 * σ ^ 2)⁻¹ * ∑ i, (y i - (F *ᵥ x) i) ^ 2 -
        2⁻¹ * ((L *ᵥ x) ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ (L *ᵥ x))) =
      -2⁻¹ * ((x - rvblMean σ F L τSq y) ⬝ᵥ
          (rvblPrecision σ F L τSq *ᵥ (x - rvblMean σ F L τSq y))) +
        (2⁻¹ * (rvblMean σ F L τSq y ⬝ᵥ
            (rvblPrecision σ F L τSq *ᵥ rvblMean σ F L τSq y)) -
          (2 * σ ^ 2)⁻¹ * (y ⬝ᵥ y)) := by
  set G := rvblPrecision σ F L τSq
  set xbar := rvblMean σ F L τSq y
  have hGxbar : G *ᵥ xbar = (σ ^ 2)⁻¹ • (Fᵀ *ᵥ y) :=
    rvblPrecision_mulVec_rvblMean hσ F hτ hL y
  have hGsymm : Gᵀ = G := (isSymm_rvblPrecision σ F L τSq).eq
  have hsymm_dot : xbar ⬝ᵥ (G *ᵥ x) = x ⬝ᵥ (G *ᵥ xbar) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hGsymm, dotProduct_comm]
  have hL_quad : (L *ᵥ x) ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ (L *ᵥ x)) =
      x ⬝ᵥ ((Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L) *ᵥ x) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm]
  have hF_quad : (F *ᵥ x) ⬝ᵥ (F *ᵥ x) = x ⬝ᵥ ((Fᵀ * F) *ᵥ x) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ← Matrix.mulVec_mulVec, dotProduct_comm]
  have hy_Fx : ∑ i, (y i - (F *ᵥ x) i) ^ 2 =
      y ⬝ᵥ y - 2 * (x ⬝ᵥ (Fᵀ *ᵥ y)) + x ⬝ᵥ ((Fᵀ * F) *ᵥ x) := by
    have h1 : ∑ i, (y i - (F *ᵥ x) i) ^ 2 = (y - F *ᵥ x) ⬝ᵥ (y - F *ᵥ x) := by
      simp [dotProduct, sq]
    have hyF : (y ᵥ* F) ⬝ᵥ x = x ⬝ᵥ (Fᵀ *ᵥ y) := by
      rw [← Matrix.mulVec_transpose, dotProduct_comm]
    rw [h1, dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm (F *ᵥ x) y,
      Matrix.dotProduct_mulVec, hyF, hF_quad]
    ring
  have hG_quad : x ⬝ᵥ (G *ᵥ x) =
      (σ ^ 2)⁻¹ * (x ⬝ᵥ ((Fᵀ * F) *ᵥ x)) +
        x ⬝ᵥ ((Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L) *ᵥ x) := by
    rw [show G = (σ ^ 2)⁻¹ • (Fᵀ * F) + Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L from rfl,
      Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hdiff_quad : (x - xbar) ⬝ᵥ (G *ᵥ (x - xbar)) =
      x ⬝ᵥ (G *ᵥ x) - 2 * (σ ^ 2)⁻¹ * (x ⬝ᵥ (Fᵀ *ᵥ y)) + xbar ⬝ᵥ (G *ᵥ xbar) := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsymm_dot, hGxbar,
      dotProduct_smul, smul_eq_mul]
    ring
  rw [hy_Fx, hL_quad, hdiff_quad, hG_quad]
  ring

/-- Full conditional density of `x` in the RVBL model: as a function of
`x : EuclideanSpace ℝ (Fin n)`, the joint posterior kernel is a positive constant multiple of the
multivariate Gaussian density with mean `rvblMean σ F L τSq y` and covariance
`(rvblPrecision σ F L τSq)⁻¹`. -/
theorem rvbl_x_cond_eq_const_mul_multivariateGaussianPDFReal {m n k : ℕ}
    {r δ σ ηInvSq : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < ηInvSq)
    (F : Matrix (Fin m) (Fin n) ℝ) {L : Matrix (Fin k) (Fin n) ℝ}
    {τSq : Fin k → ℝ} (hτ : ∀ j, 0 < τSq j)
    (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥) (y : Fin m → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      rvblJointPosteriorKernel r δ σ F L y x.ofLp τSq ηInvSq =
        C * TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 (rvblMean σ F L τSq y))
          (rvblPrecision σ F L τSq)⁻¹ x := by
  set G := rvblPrecision σ F L τSq
  set xbar := rvblMean σ F L τSq y
  have hG : G.PosDef := posDef_rvblPrecision hσ F hτ hL
  have hGinv_pos : 0 < G⁻¹.det := hG.inv.det_pos
  let normConst : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * G⁻¹.det ^ (-(1 : ℝ) / 2)
  have hnorm_pos : 0 < normConst := by positivity
  let preFactor : ℝ :=
    (2 * Real.pi * σ ^ 2) ^ (-(m : ℝ) / 2) * (Matrix.diagonal τSq).det ^ (-(1 : ℝ) / 2) *
      rvblTauSqHyperpriorPDF ηInvSq τSq * gammaHyperpriorPDF r δ ηInvSq
  have htau_pos : 0 < rvblTauSqHyperpriorPDF ηInvSq τSq := by
    rw [rvblTauSqHyperpriorPDF_of_pos hη]
    exact Finset.prod_pos fun j _ ↦
      ProbabilityTheory.exponentialPDFReal_pos (by positivity) (hτ j)
  have hgamma_pos : 0 < gammaHyperpriorPDF r δ ηInvSq := by
    rw [gammaHyperpriorPDF_of_pos hr hδ]
    exact ProbabilityTheory.gammaPDFReal_pos hr hδ hη
  have hdet_diag_pos : 0 < (Matrix.diagonal τSq).det := by
    rw [Matrix.det_diagonal]; exact Finset.prod_pos fun j _ ↦ hτ j
  have hpre_pos : 0 < preFactor := by positivity
  let expConst : ℝ := Real.exp (2⁻¹ * (xbar ⬝ᵥ (G *ᵥ xbar)) - (2 * σ ^ 2)⁻¹ * (y ⬝ᵥ y))
  refine ⟨preFactor * expConst * normConst⁻¹, by positivity, fun x ↦ ?_⟩
  have hcomp := rvbl_completion_of_square hσ F hτ hL y x.ofLp
  have hinv : G⁻¹⁻¹ = G := by
    have : Invertible G := hG.isUnit.invertible
    exact Matrix.inv_inv_of_invertible G
  have hinner : ⟪x - WithLp.toLp 2 xbar, G.toEuclideanLin (x - WithLp.toLp 2 xbar)⟫ =
      (x.ofLp - xbar) ⬝ᵥ (G *ᵥ (x.ofLp - xbar)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toLpLin_apply, star_trivial, WithLp.ofLp_sub, WithLp.ofLp_toLp]
    rw [dotProduct_comm]
  rw [rvblJointPosteriorKernel_def, rvblLikelihoodPDF_of_pos hσ, rvblPriorKernel_of_pos L hτ,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, hinv, hinner]
  have hGauss :
      Real.exp (-(2 * σ ^ 2)⁻¹ * ∑ i, (y i - (F *ᵥ x.ofLp) i) ^ 2) *
          Real.exp (-2⁻¹ * ((L *ᵥ x.ofLp) ⬝ᵥ
            (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ (L *ᵥ x.ofLp)))) =
        expConst * Real.exp (-((x.ofLp - xbar) ⬝ᵥ (G *ᵥ (x.ofLp - xbar))) / 2) := by
    rw [← Real.exp_add, show -(2 * σ ^ 2)⁻¹ * ∑ i, (y i - (F *ᵥ x.ofLp) i) ^ 2 +
        -2⁻¹ * ((L *ᵥ x.ofLp) ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ (L *ᵥ x.ofLp))) =
      -(2 * σ ^ 2)⁻¹ * ∑ i, (y i - (F *ᵥ x.ofLp) i) ^ 2 -
        2⁻¹ * ((L *ᵥ x.ofLp) ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ (L *ᵥ x.ofLp))) by ring,
      hcomp, Real.exp_add, mul_comm (Real.exp _)]
    congr 2; ring
  calc
    (2 * Real.pi * σ ^ 2) ^ (-(m : ℝ) / 2) *
        Real.exp (-(2 * σ ^ 2)⁻¹ * ∑ i, (y i - (F *ᵥ x.ofLp) i) ^ 2) *
        ((Matrix.diagonal τSq).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-2⁻¹ * ((L *ᵥ x.ofLp) ⬝ᵥ
            (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ (L *ᵥ x.ofLp))))) *
        rvblTauSqHyperpriorPDF ηInvSq τSq * gammaHyperpriorPDF r δ ηInvSq
      = preFactor * (Real.exp (-(2 * σ ^ 2)⁻¹ * ∑ i, (y i - (F *ᵥ x.ofLp) i) ^ 2) *
          Real.exp (-2⁻¹ * ((L *ᵥ x.ofLp) ⬝ᵥ
            (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ (L *ᵥ x.ofLp))))) := by
        dsimp only [preFactor]; ring
    _ = preFactor * expConst * Real.exp (-((x.ofLp - xbar) ⬝ᵥ (G *ᵥ (x.ofLp - xbar))) / 2) := by
        rw [hGauss]; ring
    _ = preFactor * expConst * normConst⁻¹ *
          (normConst * Real.exp (-((x.ofLp - xbar) ⬝ᵥ (G *ᵥ (x.ofLp - xbar))) / 2)) := by
        dsimp only [normConst] at hnorm_pos ⊢
        field_simp [hnorm_pos.ne']

/-- Explicit 1D kernel proportionality for `νSq = (τ_j²)⁻¹` against the inverse Gaussian density
when `0 < ηInvSq` and `lxj ≠ 0`. -/
theorem rvbl_tauInv_kernel_eq_const_mul_inverseGaussianPDFReal {ηInvSq lxj : ℝ}
    (hη : 0 < ηInvSq) (hlx : lxj ≠ 0) (νSq : ℝ) :
    (if 0 < νSq then νSq ^ (-(3 : ℝ) / 2) * Real.exp (-lxj ^ 2 * νSq / 2 - ηInvSq / (2 * νSq))
      else 0) =
      (Real.sqrt (2 * Real.pi / ηInvSq) * Real.exp (-Real.sqrt ηInvSq * |lxj|)) *
        TauCeti.Probability.inverseGaussianPDFReal
          (Real.sqrt (ηInvSq / lxj ^ 2)) ηInvSq νSq := by
  have hμ : 0 < Real.sqrt (ηInvSq / lxj ^ 2) :=
    Real.sqrt_pos.mpr (div_pos hη (sq_pos_of_ne_zero hlx))
  rcases le_or_gt νSq 0 with hν | hν
  · rw [ite_eq_right (not_lt.mpr hν), TauCeti.Probability.inverseGaussianPDFReal_of_nonpos hν,
      mul_zero]
  · rw [ite_eq_left hν, TauCeti.Probability.inverseGaussianPDFReal_of_pos hμ hη hν]
    have hμsq : (Real.sqrt (ηInvSq / lxj ^ 2)) ^ 2 = ηInvSq / lxj ^ 2 :=
      Real.sq_sqrt (div_nonneg hη.le (sq_nonneg lxj))
    have hμeq : Real.sqrt (ηInvSq / lxj ^ 2) = Real.sqrt ηInvSq / |lxj| := by
      rw [Real.sqrt_div hη.le, Real.sqrt_sq_eq_abs]
    have hsqrt_ν : Real.sqrt (ηInvSq / (2 * Real.pi * νSq ^ 3)) =
        Real.sqrt (ηInvSq / (2 * Real.pi)) * νSq ^ (-(3 : ℝ) / 2) := by
      rw [show ηInvSq / (2 * Real.pi * νSq ^ 3) = (ηInvSq / (2 * Real.pi)) * (νSq ^ 3)⁻¹ by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_inv]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast νSq 3, ← Real.rpow_mul hν.le,
        ← Real.rpow_neg hν.le]
      congr 1; norm_num
    have hsqrt_const :
        Real.sqrt (2 * Real.pi / ηInvSq) * Real.sqrt (ηInvSq / (2 * Real.pi)) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show (2 * Real.pi / ηInvSq) * (ηInvSq / (2 * Real.pi)) = 1 by
          field_simp [hη.ne', Real.pi_ne_zero],
        Real.sqrt_one]
    have hexp_alg :
        -(ηInvSq * (νSq - Real.sqrt (ηInvSq / lxj ^ 2)) ^ 2) /
            (2 * (Real.sqrt (ηInvSq / lxj ^ 2)) ^ 2 * νSq) =
          (-lxj ^ 2 * νSq / 2 - ηInvSq / (2 * νSq)) + Real.sqrt ηInvSq * |lxj| := by
      rw [hμsq, hμeq]
      have habs : |lxj| ≠ 0 := abs_ne_zero.mpr hlx
      have hsq : |lxj| ^ 2 = lxj ^ 2 := sq_abs lxj
      field_simp [hη.ne', hlx, habs, hν.ne']
      ring_nf
      rw [Real.sq_sqrt hη.le, show |lxj| ^ 3 = |lxj| ^ 2 * |lxj| by ring, hsq]
      ring
    rw [hsqrt_ν, hexp_alg, Real.exp_add]
    have hexp_neg : Real.exp (-Real.sqrt ηInvSq * |lxj|) = Real.exp (-(Real.sqrt ηInvSq * |lxj|)) :=
      congrArg Real.exp (neg_mul _ _)
    rw [hexp_neg]
    calc
      νSq ^ (-(3 : ℝ) / 2) * Real.exp (-lxj ^ 2 * νSq / 2 - ηInvSq / (2 * νSq))
        = (Real.sqrt (2 * Real.pi / ηInvSq) * Real.sqrt (ηInvSq / (2 * Real.pi))) *
            (Real.exp (-(Real.sqrt ηInvSq * |lxj|)) * Real.exp (Real.sqrt ηInvSq * |lxj|)) *
            (νSq ^ (-(3 : ℝ) / 2) * Real.exp (-lxj ^ 2 * νSq / 2 - ηInvSq / (2 * νSq))) := by
          rw [hsqrt_const, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, one_mul]
      _ = (Real.sqrt (2 * Real.pi / ηInvSq) * Real.exp (-(Real.sqrt ηInvSq * |lxj|))) *
            (Real.sqrt (ηInvSq / (2 * Real.pi)) * νSq ^ (-(3 : ℝ) / 2) *
              (Real.exp (-lxj ^ 2 * νSq / 2 - ηInvSq / (2 * νSq)) *
                Real.exp (Real.sqrt ηInvSq * |lxj|))) := by ring

private lemma rvbl_tau_split_factor {m n k : ℕ} {r δ σ ηInvSq : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < ηInvSq)
    (F : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin k) (Fin n) ℝ)
    (y : Fin m → ℝ) (x : Fin n → ℝ) {τSq : Fin k → ℝ} (j : Fin k)
    (hτ : ∀ i ≠ j, 0 < τSq i) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      rvblJointPosteriorKernel r δ σ F L y x (Function.update τSq j t) ηInvSq =
        C * (if 0 < t then
          t ^ (-(1 : ℝ) / 2) * Real.exp (-((L *ᵥ x) j) ^ 2 / (2 * t) - t * ηInvSq / 2)
        else 0) := by
  let restProd : ℝ :=
    ∏ i ∈ Finset.univ.erase j,
      ((τSq i) ^ (-(1 : ℝ) / 2) * Real.exp (-((L *ᵥ x) i) ^ 2 / (2 * τSq i)) *
        ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq i))
  have hrest_pos : 0 < restProd := by
    refine Finset.prod_pos fun i hi ↦ ?_
    have hi_pos : 0 < τSq i := hτ i (Finset.ne_of_mem_erase hi)
    have hexp_pos : 0 < ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq i) :=
      ProbabilityTheory.exponentialPDFReal_pos (by positivity) hi_pos
    positivity
  let baseConst : ℝ :=
    rvblLikelihoodPDF σ F x y * gammaHyperpriorPDF r δ ηInvSq * (2⁻¹ * ηInvSq) * restProd
  have hlike_pos : 0 < rvblLikelihoodPDF σ F x y := by
    rw [rvblLikelihoodPDF_of_pos hσ]; positivity
  have hgamma_pos : 0 < gammaHyperpriorPDF r δ ηInvSq := by
    rw [gammaHyperpriorPDF_of_pos hr hδ]; exact ProbabilityTheory.gammaPDFReal_pos hr hδ hη
  refine ⟨baseConst, by positivity, fun t ↦ ?_⟩
  rcases le_or_gt t 0 with ht | ht
  · have hnot : ¬ ∀ i, 0 < Function.update τSq j t i := fun h ↦ by
      have htj := h j; rw [Function.update_self] at htj; exact ht.not_gt htj
    rw [rvblJointPosteriorKernel_def, rvblPriorKernel_def, ite_eq_right hnot,
      ite_eq_right (not_lt.mpr ht), mul_zero, zero_mul, zero_mul, mul_zero]
  · have hall : ∀ i, 0 < Function.update τSq j t i := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simpa using ht
      · simpa [hij] using hτ i hij
    have hdiag_det : (Matrix.diagonal (Function.update τSq j t)).det ^ (-(1 : ℝ) / 2) =
        ∏ i : Fin k, (Function.update τSq j t i) ^ (-(1 : ℝ) / 2) := by
      rw [Matrix.det_diagonal]
      exact (Real.finsetProd_rpow Finset.univ _ (fun i _ ↦ (hall i).le) _).symm
    have hprior_exp :
        Real.exp (-2⁻¹ * ((L *ᵥ x) ⬝ᵥ
            (Matrix.diagonal (fun i ↦ (Function.update τSq j t i)⁻¹) *ᵥ (L *ᵥ x)))) =
          ∏ i : Fin k, Real.exp (-((L *ᵥ x) i) ^ 2 / (2 * Function.update τSq j t i)) := by
      have hdot : (L *ᵥ x) ⬝ᵥ
          (Matrix.diagonal (fun i ↦ (Function.update τSq j t i)⁻¹) *ᵥ (L *ᵥ x)) =
          ∑ i : Fin k, (L *ᵥ x) i ^ 2 / Function.update τSq j t i := by
        rw [dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.mulVec_diagonal]; ring
      rw [hdot, Finset.mul_sum, ← Real.exp_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hprod_split :
        (∏ i : Fin k, (Function.update τSq j t i) ^ (-(1 : ℝ) / 2) *
            Real.exp (-((L *ᵥ x) i) ^ 2 / (2 * Function.update τSq j t i)) *
            ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (Function.update τSq j t i)) =
          (t ^ (-(1 : ℝ) / 2) * Real.exp (-((L *ᵥ x) j) ^ 2 / (2 * t)) *
            ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) t) * restProd := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hexp_t : ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) t =
        (2⁻¹ * ηInvSq) * Real.exp (-(t * ηInvSq / 2)) := by
      rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal, ite_eq_left ht.le,
        Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
      congr 2; ring
    have hadd : Real.exp (-((L *ᵥ x) j) ^ 2 / (2 * t)) * Real.exp (-(t * ηInvSq / 2)) =
        Real.exp (-((L *ᵥ x) j) ^ 2 / (2 * t) - t * ηInvSq / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [rvblJointPosteriorKernel_def, rvblPriorKernel_of_pos L hall,
      rvblTauSqHyperpriorPDF_of_pos hη, hdiag_det, hprior_exp, ite_eq_left ht]
    calc
      rvblLikelihoodPDF σ F x y *
          ((∏ i : Fin k, (Function.update τSq j t i) ^ (-(1 : ℝ) / 2)) *
            (∏ i : Fin k, Real.exp (-((L *ᵥ x) i) ^ 2 / (2 * Function.update τSq j t i)))) *
          (∏ i : Fin k,
            ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (Function.update τSq j t i)) *
          gammaHyperpriorPDF r δ ηInvSq
        = rvblLikelihoodPDF σ F x y * gammaHyperpriorPDF r δ ηInvSq *
            ∏ i : Fin k, ((Function.update τSq j t i) ^ (-(1 : ℝ) / 2) *
              Real.exp (-((L *ᵥ x) i) ^ 2 / (2 * Function.update τSq j t i)) *
              ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (Function.update τSq j t i)) := by
          simp_rw [Finset.prod_mul_distrib]; ring
      _ = rvblLikelihoodPDF σ F x y * gammaHyperpriorPDF r δ ηInvSq *
            ((t ^ (-(1 : ℝ) / 2) * Real.exp (-((L *ᵥ x) j) ^ 2 / (2 * t)) *
              ((2⁻¹ * ηInvSq) * Real.exp (-(t * ηInvSq / 2)))) * restProd) := by
          rw [hprod_split, hexp_t]
      _ = baseConst * (t ^ (-(1 : ℝ) / 2) *
            (Real.exp (-((L *ᵥ x) j) ^ 2 / (2 * t)) * Real.exp (-(t * ηInvSq / 2)))) := by
          dsimp only [baseConst]; ring
      _ = baseConst *
            (t ^ (-(1 : ℝ) / 2) * Real.exp (-((L *ᵥ x) j) ^ 2 / (2 * t) - t * ηInvSq / 2)) := by
          rw [hadd]

/-- Full conditional density for `ν_j² = (τ_j²)⁻¹` under the RVBL hierarchical model when
`0 < ηInvSq` and `(L *ᵥ x) j ≠ 0`: pulling the joint posterior kernel back along `νSq ↦ νSq⁻¹`
with Jacobian `νSq ^ (-2 : ℝ)` yields a positive constant multiple of
`TauCeti.Probability.inverseGaussianPDFReal (Real.sqrt (ηInvSq / (L *ᵥ x) j ^ 2)) ηInvSq νSq`. -/
theorem rvbl_tauInv_cond_eq_const_mul_inverseGaussianPDFReal {m n k : ℕ}
    {r δ σ ηInvSq : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < ηInvSq)
    (F : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin k) (Fin n) ℝ)
    (y : Fin m → ℝ) (x : Fin n → ℝ) {τSq : Fin k → ℝ} (j : Fin k)
    (hτ : ∀ i ≠ j, 0 < τSq i) (hlx : (L *ᵥ x) j ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ νSq : ℝ,
      rvblJointPosteriorKernel r δ σ F L y x (Function.update τSq j νSq⁻¹) ηInvSq *
          νSq ^ (-2 : ℝ) =
        C * TauCeti.Probability.inverseGaussianPDFReal
          (Real.sqrt (ηInvSq / (L *ᵥ x) j ^ 2)) ηInvSq νSq := by
  obtain ⟨C0, hC0_pos, hsplit⟩ := rvbl_tau_split_factor hr hδ hσ hη F L y x j hτ
  let K : ℝ := Real.sqrt (2 * Real.pi / ηInvSq) * Real.exp (-Real.sqrt ηInvSq * |(L *ᵥ x) j|)
  have hK_pos : 0 < K := by positivity
  refine ⟨C0 * K, mul_pos hC0_pos hK_pos, fun νSq ↦ ?_⟩
  rw [hsplit νSq⁻¹]
  rcases le_or_gt νSq 0 with hν | hν
  · have hinv : νSq⁻¹ ≤ 0 := inv_nonpos.mpr hν
    rw [ite_eq_right (not_lt.mpr hinv), TauCeti.Probability.inverseGaussianPDFReal_of_nonpos hν,
      mul_zero, zero_mul, mul_zero]
  · have hinv : 0 < νSq⁻¹ := inv_pos.mpr hν
    have hrpow_inv : (νSq⁻¹) ^ (-(1 : ℝ) / 2) = νSq ^ (1 / 2 : ℝ) := by
      rw [Real.inv_rpow hν.le, ← Real.rpow_neg hν.le]; norm_num
    have hexp_inv : -((L *ᵥ x) j) ^ 2 / (2 * νSq⁻¹) - νSq⁻¹ * ηInvSq / 2 =
        -((L *ᵥ x) j) ^ 2 * νSq / 2 - ηInvSq / (2 * νSq) := by
      field_simp [hν.ne']
    have hpow : νSq ^ (1 / 2 : ℝ) * νSq ^ (-2 : ℝ) = νSq ^ (-(3 : ℝ) / 2) := by
      rw [← Real.rpow_add hν]; norm_num
    have hk := rvbl_tauInv_kernel_eq_const_mul_inverseGaussianPDFReal hη hlx νSq
    rw [ite_eq_left hν] at hk
    rw [ite_eq_left hinv, hrpow_inv, hexp_inv]
    calc
      C0 * (νSq ^ (1 / 2 : ℝ) * Real.exp (-((L *ᵥ x) j) ^ 2 * νSq / 2 - ηInvSq / (2 * νSq))) *
          νSq ^ (-2 : ℝ)
        = C0 * ((νSq ^ (1 / 2 : ℝ) * νSq ^ (-2 : ℝ)) *
            Real.exp (-((L *ᵥ x) j) ^ 2 * νSq / 2 - ηInvSq / (2 * νSq))) := by ring
      _ = C0 * (νSq ^ (-(3 : ℝ) / 2) *
            Real.exp (-((L *ᵥ x) j) ^ 2 * νSq / 2 - ηInvSq / (2 * νSq))) := by rw [hpow]
      _ = C0 * K * TauCeti.Probability.inverseGaussianPDFReal
            (Real.sqrt (ηInvSq / (L *ᵥ x) j ^ 2)) ηInvSq νSq := by rw [hk]; ring

/-- Explicit 1D kernel proportionality for `τ_j²` when `(L *ᵥ x) j = 0`, matching
`ProbabilityTheory.gammaPDFReal (1 / 2) (ηInvSq / 2)`. -/
theorem rvbl_tau_zero_kernel_eq_const_mul_gammaPDFReal {ηInvSq : ℝ} (hη : 0 < ηInvSq)
    (τjSq : ℝ) :
    (if 0 < τjSq then τjSq ^ (-(1 : ℝ) / 2) * Real.exp (-(τjSq * ηInvSq / 2)) else 0) =
      (Real.sqrt Real.pi / (ηInvSq / 2) ^ (1 / 2 : ℝ)) *
        ProbabilityTheory.gammaPDFReal (1 / 2) (ηInvSq / 2) τjSq := by
  have hhalf : (0 : ℝ) < ηInvSq / 2 := half_pos hη
  rcases le_or_gt τjSq 0 with hτ | hτ
  · rw [ite_eq_right (not_lt.mpr hτ)]
    rcases hτ.eq_or_lt with rfl | hlt
    · rw [ProbabilityTheory.gammaPDFReal, ite_eq_left le_rfl,
        show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.zero_rpow (by norm_num),
        mul_zero, zero_mul, mul_zero]
    · rw [ProbabilityTheory.gammaPDFReal, ite_eq_right (not_le.mpr hlt), mul_zero]
  · rw [ite_eq_left hτ, ProbabilityTheory.gammaPDFReal, ite_eq_left hτ.le,
      Real.Gamma_one_half_eq]
    have hne : (ηInvSq / 2) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hhalf _).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by norm_num,
      show -(ηInvSq / 2 * τjSq) = -(τjSq * ηInvSq / 2) by ring]
    field_simp [hne, hpi]

/-- Full conditional density for `τ_j²` in the degenerate case `(L *ᵥ x) j = 0`: the joint
posterior kernel as a function of `τ_j²` is a positive constant multiple of
`ProbabilityTheory.gammaPDFReal (1 / 2) (ηInvSq / 2)`. -/
theorem rvbl_tau_cond_zero_eq_const_mul_gammaPDFReal {m n k : ℕ}
    {r δ σ ηInvSq : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < ηInvSq)
    (F : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin k) (Fin n) ℝ)
    (y : Fin m → ℝ) (x : Fin n → ℝ) {τSq : Fin k → ℝ} (j : Fin k)
    (hτ : ∀ i ≠ j, 0 < τSq i) (hlx : (L *ᵥ x) j = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ τjSq : ℝ,
      rvblJointPosteriorKernel r δ σ F L y x (Function.update τSq j τjSq) ηInvSq =
        C * ProbabilityTheory.gammaPDFReal (1 / 2) (ηInvSq / 2) τjSq := by
  obtain ⟨C0, hC0_pos, hsplit⟩ := rvbl_tau_split_factor hr hδ hσ hη F L y x j hτ
  let K : ℝ := Real.sqrt Real.pi / (ηInvSq / 2) ^ (1 / 2 : ℝ)
  refine ⟨C0 * K, mul_pos hC0_pos (by positivity), fun τjSq ↦ ?_⟩
  rw [hsplit τjSq, hlx]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, zero_sub]
  rw [rvbl_tau_zero_kernel_eq_const_mul_gammaPDFReal hη τjSq]
  dsimp only [K]; ring

/-- Explicit 1D kernel proportionality for `η⁻²` against
`ProbabilityTheory.gammaPDFReal (r + k) (δ + 2⁻¹ * ∑ j, τSq j)`. -/
theorem rvbl_etaInvSq_kernel_eq_const_mul_gammaPDFReal {k : ℕ} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) {τSq : Fin k → ℝ} (hτ : ∀ j, 0 ≤ τSq j)
    {ηInvSq : ℝ} (hη : 0 < ηInvSq) :
    ηInvSq ^ (r + (k : ℝ) - 1) * Real.exp (-ηInvSq * (δ + 2⁻¹ * ∑ j, τSq j)) =
      (Real.Gamma (r + k) / (δ + 2⁻¹ * ∑ j, τSq j) ^ (r + k)) *
        ProbabilityTheory.gammaPDFReal (r + k) (δ + 2⁻¹ * ∑ j, τSq j) ηInvSq := by
  have hsum : 0 ≤ ∑ j, τSq j := Finset.sum_nonneg fun j _ ↦ hτ j
  have hrk : 0 < r + (k : ℝ) := by positivity
  have hrate : 0 < δ + 2⁻¹ * ∑ j, τSq j := by positivity
  rw [ProbabilityTheory.gammaPDFReal, ite_eq_left hη.le]
  have hgam : Real.Gamma (r + k) ≠ 0 := (Real.Gamma_pos_of_pos hrk).ne'
  have hpow : (δ + 2⁻¹ * ∑ j, τSq j) ^ (r + (k : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hrate _).ne'
  rw [show -((δ + 2⁻¹ * ∑ j, τSq j) * ηInvSq) = -ηInvSq * (δ + 2⁻¹ * ∑ j, τSq j) by ring]
  field_simp [hgam, hpow]

/-- Full conditional density for `η⁻²` under the RVBL hierarchical model: for `0 < ηInvSq`, the
joint posterior kernel as a function of `ηInvSq` is a positive constant multiple of
`ProbabilityTheory.gammaPDFReal (r + k) (δ + 2⁻¹ * ∑ j, τSq j) ηInvSq`. -/
theorem rvbl_etaInvSq_cond_eq_const_mul_gammaPDFReal {m n k : ℕ}
    {r δ σ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ)
    (F : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin k) (Fin n) ℝ)
    (y : Fin m → ℝ) (x : Fin n → ℝ) {τSq : Fin k → ℝ} (hτ : ∀ j, 0 < τSq j) :
    ∃ C : ℝ, 0 < C ∧ ∀ ηInvSq : ℝ, 0 < ηInvSq →
      rvblJointPosteriorKernel r δ σ F L y x τSq ηInvSq =
        C * ProbabilityTheory.gammaPDFReal (r + k) (δ + 2⁻¹ * ∑ j, τSq j) ηInvSq := by
  have hlike_pos : 0 < rvblLikelihoodPDF σ F x y := by
    rw [rvblLikelihoodPDF_of_pos hσ]; positivity
  have hprior_pos : 0 < rvblPriorKernel L τSq x := by
    rw [rvblPriorKernel_of_pos L hτ]
    have hdet : 0 < (Matrix.diagonal τSq).det := by
      rw [Matrix.det_diagonal]; exact Finset.prod_pos fun j _ ↦ hτ j
    positivity
  have hsum : 0 ≤ ∑ j, τSq j := Finset.sum_nonneg fun j _ ↦ (hτ j).le
  have hrk : 0 < r + (k : ℝ) := by positivity
  have hrate : 0 < δ + 2⁻¹ * ∑ j, τSq j := by positivity
  let C : ℝ :=
    rvblLikelihoodPDF σ F x y * rvblPriorKernel L τSq x * (2⁻¹ ^ k * (δ ^ r / Real.Gamma r)) *
      (Real.Gamma (r + k) / (δ + 2⁻¹ * ∑ j, τSq j) ^ (r + k))
  have hC_pos : 0 < C := by
    have hG : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
    have hGk : 0 < Real.Gamma (r + k) := Real.Gamma_pos_of_pos hrk
    positivity
  refine ⟨C, hC_pos, fun ηInvSq hη ↦ ?_⟩
  have htau_prod :
      rvblTauSqHyperpriorPDF ηInvSq τSq =
        2⁻¹ ^ k * ηInvSq ^ (k : ℝ) * Real.exp (-(2⁻¹ * ηInvSq * ∑ j, τSq j)) := by
    rw [rvblTauSqHyperpriorPDF_of_pos hη]
    have hfac : ∀ j : Fin k,
        ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j) =
          (2⁻¹ * ηInvSq) * Real.exp (-(2⁻¹ * ηInvSq * τSq j)) := fun j ↦ by
      rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal,
        ite_eq_left (hτ j).le, Real.rpow_one, Real.Gamma_one, div_one, sub_self,
        Real.rpow_zero, mul_one]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    rw [← Real.rpow_natCast ηInvSq k]
    congr 2
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hrpow : ηInvSq ^ (k : ℝ) * ηInvSq ^ (r - 1) = ηInvSq ^ (r + (k : ℝ) - 1) := by
    rw [← Real.rpow_add hη]; congr 1; ring
  have hexp :
      Real.exp (-(2⁻¹ * ηInvSq * ∑ j, τSq j)) * Real.exp (-(δ * ηInvSq)) =
        Real.exp (-ηInvSq * (δ + 2⁻¹ * ∑ j, τSq j)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [rvblJointPosteriorKernel_def, htau_prod, gammaHyperpriorPDF_of_pos_of_pos hr hδ hη]
  calc
    rvblLikelihoodPDF σ F x y * rvblPriorKernel L τSq x *
        (2⁻¹ ^ k * ηInvSq ^ (k : ℝ) * Real.exp (-(2⁻¹ * ηInvSq * ∑ j, τSq j))) *
        (δ ^ r / Real.Gamma r * ηInvSq ^ (r - 1) * Real.exp (-(δ * ηInvSq)))
      = rvblLikelihoodPDF σ F x y * rvblPriorKernel L τSq x * (2⁻¹ ^ k * (δ ^ r / Real.Gamma r)) *
          ((ηInvSq ^ (k : ℝ) * ηInvSq ^ (r - 1)) *
            (Real.exp (-(2⁻¹ * ηInvSq * ∑ j, τSq j)) * Real.exp (-(δ * ηInvSq)))) := by ring
    _ = rvblLikelihoodPDF σ F x y * rvblPriorKernel L τSq x * (2⁻¹ ^ k * (δ ^ r / Real.Gamma r)) *
          (ηInvSq ^ (r + (k : ℝ) - 1) * Real.exp (-ηInvSq * (δ + 2⁻¹ * ∑ j, τSq j))) := by
        rw [hrpow, hexp]
    _ = C * ProbabilityTheory.gammaPDFReal (r + k) (δ + 2⁻¹ * ∑ j, τSq j) ηInvSq := by
        rw [rvbl_etaInvSq_kernel_eq_const_mul_gammaPDFReal hr hδ (fun j ↦ (hτ j).le) hη]
        dsimp only [C]; ring

end

end Papers.arxiv_2403_16992
