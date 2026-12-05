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

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Papers.arxiv_2403_16992.PhasePosterior
public import Papers.arxiv_2403_16992.Preliminaries
public import Papers.arxiv_2403_16992.ProposedMethods

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gamma.Measurability

/-!
# Complex-Valued Bayesian LASSO: Radial Laplace Normalization and Sparse-Magnitude Conditionals

This module formalizes the complex radial Laplace prior normalization (`eq:prior_signal`), the 2D
Gaussian scale-mixture correction, and the joint posterior kernel and full conditional
distributions of the sparse-magnitude complex-valued Bayesian LASSO (CVBL) model
(`eq:posterior_signalL1`) from Green, Lindbloom, and Gelb (`arXiv:2403.16992v1`) under standard
Lean axioms.

## Main declarations

* **Complex radial Laplace prior normalization (`eq:prior_signal`)**:
  - `integral_sparseMagPriorKernel`, `normalizedSparseMagPriorPDF`,
    `sparseMagPriorKernel_eq_mul_normalizedSparseMagPriorPDF`,
    `integral_normalizedSparseMagPriorPDF_eq_one`.
* **2D Gaussian scale-mixture and CVBL sparse-magnitude model (`eq:posterior_signalL1`)**:
  - `integral_unnorm_gaussian2d`, `gaussian2d_mul_gamma_three_halves_eq_Ioi`,
    `normalizedSparseMagPriorPDF_eq_integral_gaussian2d_mul_gamma`,
    `gaussian2d_gamma_three_halves_tauInv_eq_const_mul_inverseGaussianPDFReal`.
  - `cvblSparseMagJointPosteriorKernel`,
    `cvblSparseMag_a_cond_eq_const_mul_multivariateGaussianPDFReal`,
    `tilted_cvblSparseMag_a_eq_multivariateGaussian`,
    `cvblSparseMag_b_cond_eq_const_mul_multivariateGaussianPDFReal`,
    `tilted_cvblSparseMag_b_eq_multivariateGaussian`,
    `cvblSparseMag_tauInv_cond_eq_const_mul_inverseGaussianPDFReal`,
    `cvblSparseMag_tau_cond_zero_eq_const_mul_gammaPDFReal`,
    `cvblSparseMag_etaInvSq_cond_eq_const_mul_gammaPDFReal`.

## Source correspondence

* `2_preliminaries.tex`:
  - `eq:prior_signal`.
* `3_proposed_methods.tex`:
  - `eq:posterior_signalL1`, `eq:condA_signalL1`, `eq:condB_signalL1`, `eq:tau_cond_signal`,
    `eq:invgauss_signalL1`, and the conditional on `η⁻²` (`3_proposed_methods.tex:92-93`).

## Formalization notes

* In `2_preliminaries.tex` (`eq:prior_signal`), the factor `(2 * η)⁻¹ ^ n` integrates over
  `Fin n → ℂ` to `(Real.pi * η) ^ n` rather than `1`; `normalizedSparseMagPriorPDF` supplies the
  normalized 2D radial Laplace density `(2 * Real.pi * η ^ 2)⁻¹ ^ n * exp (-(∑ j, ‖z j‖) / η)`.
* In `3_proposed_methods.tex` (`eq:posterior_signalL1`), `(Real.sqrt τjSq)⁻¹ * exp (-(a_j² + b_j²) /
  (2 * τjSq))` integrates over `ℝ × ℝ` to `2 * Real.pi * Real.sqrt τjSq`; the normalized 2D
  isotropic Gaussian paired with `Gamma(3 / 2, η⁻² / 2)` marginalizes to
  `normalizedSparseMagPriorPDF` while preserving the inverse Gaussian conditional for `ν_j²`.
-/

public section

namespace Papers.arxiv_2403_16992

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped ENNReal NNReal ComplexConjugate ProbabilityTheory Matrix RealInnerProductSpace

/-! ### Complex radial Laplace prior normalization (`eq:prior_signal`) -/

private lemma integral_exp_neg_norm_div_complex {η : ℝ} (hη : 0 < η) :
    ∫ z : ℂ, Real.exp (-‖z‖ / η) = 2 * Real.pi * η ^ 2 := by
  rw [← Complex.integral_comp_polarCoord_symm]
  simp_rw [polarCoord_target, smul_eq_mul, Complex.norm_polarCoord_symm]
  have hcongr :
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          p.1 * Real.exp (-|p.1| / η) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (p.1 ^ ((2 : ℝ) - 1) * Real.exp (-(η⁻¹ * p.1))) * (1 : ℝ) := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    rw [abs_of_pos hp.1, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_one]
    congr 2
    ring
  have hprod :
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (p.1 ^ ((2 : ℝ) - 1) * Real.exp (-(η⁻¹ * p.1))) * (1 : ℝ) =
        (∫ r in Set.Ioi (0 : ℝ), r ^ ((2 : ℝ) - 1) * Real.exp (-(η⁻¹ * r))) *
          ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) :=
    setIntegral_prod_mul (μ := volume) (ν := volume)
      (fun r ↦ r ^ ((2 : ℝ) - 1) * Real.exp (-(η⁻¹ * r)))
      (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 0) (Set.Ioo (-Real.pi) Real.pi)
  rw [hcongr, hprod,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (inv_pos.mpr hη),
    setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo, sub_neg_eq_add,
    ← two_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi),
    one_div, inv_inv, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show ((2 : ℕ) : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
    mul_one]
  ring

/-- The unnormalized complex radial Laplace kernel `sparseMagPriorKernel η` integrates over
`Fin n → ℂ` to `(Real.pi * η) ^ n` when `0 < η`. -/
theorem integral_sparseMagPriorKernel {n : ℕ} {η : ℝ} (hη : 0 < η) :
    ∫ z : Fin n → ℂ, sparseMagPriorKernel η z = (Real.pi * η) ^ n := by
  have hfn : (fun z : Fin n → ℂ ↦ sparseMagPriorKernel η z) =
      fun z ↦ (2 * η)⁻¹ ^ n * ∏ j : Fin n, Real.exp (-‖z j‖ / η) := by
    funext z
    rw [sparseMagPriorKernel_of_pos hη, ← Real.exp_sum]
    congr 2
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    simp_rw [neg_div]
  rw [hfn, integral_const_mul,
    integral_fintype_prod_volume_eq_pow (fun w : ℂ ↦ Real.exp (-‖w‖ / η)),
    Fintype.card_fin, integral_exp_neg_norm_div_complex hη, ← mul_pow]
  congr 1
  field_simp [hη.ne']

/-- Normalized 2D radial Laplace probability density
`(2π η²)⁻ⁿ * exp (-(∑ j, ‖z j‖) / η)` on `Fin n → ℂ`, vanishing when `η ≤ 0`. -/
def normalizedSparseMagPriorPDF {n : ℕ} (η : ℝ) (z : Fin n → ℂ) : ℝ :=
  if 0 < η then (2 * Real.pi * η ^ 2)⁻¹ ^ n * Real.exp (-(∑ j, ‖z j‖) / η) else 0

/-- Defining formula for `normalizedSparseMagPriorPDF`. -/
theorem normalizedSparseMagPriorPDF_def {n : ℕ} (η : ℝ) (z : Fin n → ℂ) :
    normalizedSparseMagPriorPDF η z =
      if 0 < η then (2 * Real.pi * η ^ 2)⁻¹ ^ n * Real.exp (-(∑ j, ‖z j‖) / η) else 0 := by
  rw [normalizedSparseMagPriorPDF]

/-- Explicit formula for `normalizedSparseMagPriorPDF` when `0 < η`. -/
@[simp]
theorem normalizedSparseMagPriorPDF_of_pos {n : ℕ} {η : ℝ} (hη : 0 < η) (z : Fin n → ℂ) :
    normalizedSparseMagPriorPDF η z =
      (2 * Real.pi * η ^ 2)⁻¹ ^ n * Real.exp (-(∑ j, ‖z j‖) / η) := by
  rw [normalizedSparseMagPriorPDF_def, ite_eq_left hη]

/-- `normalizedSparseMagPriorPDF` vanishes when `η ≤ 0`. -/
@[simp]
theorem normalizedSparseMagPriorPDF_of_nonpos {n : ℕ} {η : ℝ} (hη : η ≤ 0) (z : Fin n → ℂ) :
    normalizedSparseMagPriorPDF η z = 0 := by
  rw [normalizedSparseMagPriorPDF_def, ite_eq_right (not_lt.mpr hη)]

/-- `normalizedSparseMagPriorPDF` is nonnegative everywhere. -/
theorem normalizedSparseMagPriorPDF_nonneg {n : ℕ} (η : ℝ) (z : Fin n → ℂ) :
    0 ≤ normalizedSparseMagPriorPDF η z := by
  rw [normalizedSparseMagPriorPDF_def]
  split_ifs <;> positivity

/-- Measurability of `normalizedSparseMagPriorPDF η`. -/
@[fun_prop]
theorem measurable_normalizedSparseMagPriorPDF {n : ℕ} (η : ℝ) :
    Measurable (normalizedSparseMagPriorPDF (n := n) η) := by
  by_cases hη : 0 < η
  · rw [show normalizedSparseMagPriorPDF (n := n) η = fun z ↦
        (2 * Real.pi * η ^ 2)⁻¹ ^ n * Real.exp (-(∑ j, ‖z j‖) / η) from
      funext (normalizedSparseMagPriorPDF_of_pos hη)]
    fun_prop
  · rw [show normalizedSparseMagPriorPDF (n := n) η = fun _ ↦ (0 : ℝ) from
      funext (normalizedSparseMagPriorPDF_of_nonpos (not_lt.mp hη))]
    exact measurable_const

/-- For `0 < η`, `sparseMagPriorKernel η z` differs from `normalizedSparseMagPriorPDF η z` by
the normalizing factor `(Real.pi * η) ^ n`. -/
theorem sparseMagPriorKernel_eq_mul_normalizedSparseMagPriorPDF {n : ℕ} {η : ℝ} (hη : 0 < η)
    (z : Fin n → ℂ) :
    sparseMagPriorKernel η z = (Real.pi * η) ^ n * normalizedSparseMagPriorPDF η z := by
  rw [sparseMagPriorKernel_of_pos hη, normalizedSparseMagPriorPDF_of_pos hη, ← mul_assoc,
    ← mul_pow]
  congr 2
  field_simp [hη.ne', Real.pi_ne_zero]

/-- For `0 < η`, `normalizedSparseMagPriorPDF η` integrates to `1` over `Fin n → ℂ`. -/
theorem integral_normalizedSparseMagPriorPDF_eq_one {n : ℕ} {η : ℝ} (hη : 0 < η) :
    ∫ z : Fin n → ℂ, normalizedSparseMagPriorPDF η z = 1 := by
  have hfn : (fun z : Fin n → ℂ ↦ normalizedSparseMagPriorPDF η z) =
      fun z ↦ (Real.pi * η)⁻¹ ^ n * sparseMagPriorKernel η z := by
    funext z
    rw [sparseMagPriorKernel_eq_mul_normalizedSparseMagPriorPDF hη z, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (by positivity), one_pow, one_mul]
  rw [hfn, integral_const_mul, integral_sparseMagPriorKernel hη, ← mul_pow,
    inv_mul_cancel₀ (by positivity), one_pow]

/-! ### 2D Gaussian scale-mixture correction and CVBL sparse-magnitude conditionals -/

/-- The factor `(Real.sqrt τjSq)⁻¹ * exp (-(a² + b²) / (2 τjSq))` integrates over `ℝ × ℝ` to
`2π √τjSq` (unnormalized as a 2D density in `(a, b)`). -/
theorem integral_unnorm_gaussian2d {τjSq : ℝ} (hτ : 0 < τjSq) :
    ∫ p : ℝ × ℝ, (Real.sqrt τjSq)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * τjSq)) =
      2 * Real.pi * Real.sqrt τjSq := by
  have hfn : (fun p : ℝ × ℝ ↦ (Real.sqrt τjSq)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * τjSq))) =
      fun p ↦ (Real.sqrt τjSq)⁻¹ *
        (Real.exp (-(2 * τjSq)⁻¹ * p.1 ^ 2) * Real.exp (-(2 * τjSq)⁻¹ * p.2 ^ 2)) := by
    funext p
    rw [← Real.exp_add]
    congr 2
    ring
  rw [hfn, integral_const_mul, show (∫ p : ℝ × ℝ,
      Real.exp (-(2 * τjSq)⁻¹ * p.1 ^ 2) * Real.exp (-(2 * τjSq)⁻¹ * p.2 ^ 2)) =
      (∫ x : ℝ, Real.exp (-(2 * τjSq)⁻¹ * x ^ 2)) *
        (∫ y : ℝ, Real.exp (-(2 * τjSq)⁻¹ * y ^ 2)) from
      integral_prod_mul (μ := volume) (ν := volume)
        (fun x : ℝ ↦ Real.exp (-(2 * τjSq)⁻¹ * x ^ 2))
        (fun y : ℝ ↦ Real.exp (-(2 * τjSq)⁻¹ * y ^ 2)),
    integral_gaussian, ← Real.sqrt_mul (by positivity)]
  have hrad : Real.pi / (2 * τjSq)⁻¹ * (Real.pi / (2 * τjSq)⁻¹) = (2 * Real.pi * τjSq) ^ 2 := by
    field_simp [hτ.ne']
  rw [hrad, Real.sqrt_sq (by positivity)]
  conv_lhs => rhs; rhs; rw [← Real.mul_self_sqrt hτ.le]
  have hsq : Real.sqrt τjSq ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  field_simp [hsq]

private lemma gamma_three_halves_eq : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

/-- True 2D isotropic Gaussian density `(2π τjSq)⁻¹ * exp (-(a_j² + b_j²) / (2 τjSq))` mixed
against `Gamma(3/2, η⁻² / 2)` over `τjSq ∈ (0, ∞)` yields the single-coordinate normalized 2D
radial Laplace density `(2π η²)⁻¹ * exp (-√(a_j² + b_j²) / η)`. -/
theorem gaussian2d_mul_gamma_three_halves_eq_Ioi {η : ℝ} (hη : 0 < η) (aj bj : ℝ) :
    ∫ τjSq in Set.Ioi (0 : ℝ),
      (2 * Real.pi * τjSq)⁻¹ * Real.exp (-(aj ^ 2 + bj ^ 2) / (2 * τjSq)) *
        ProbabilityTheory.gammaPDFReal (3 / 2) (2⁻¹ * η⁻¹ ^ 2) τjSq =
      (2 * Real.pi * η ^ 2)⁻¹ * Real.exp (-Real.sqrt (aj ^ 2 + bj ^ 2) / η) := by
  set c : ℝ :=
    (2 * Real.pi)⁻¹ * ((2⁻¹ * η⁻¹ ^ 2) ^ (3 / 2 : ℝ) / Real.Gamma (3 / 2)) *
      (Real.sqrt (2 * Real.pi) * (2 * η ^ 2))
  have hc_val : c = (2 * Real.pi * η ^ 2)⁻¹ * (2 * η) := by
    have hpow : (2⁻¹ * η⁻¹ ^ 2) ^ (3 / 2 : ℝ) =
        (Real.sqrt 2 * 2 * η ^ 3)⁻¹ := by
      have hsq : 2⁻¹ * η⁻¹ ^ 2 = (Real.sqrt 2 * η) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, mul_pow, Real.sq_sqrt (by norm_num), mul_inv]
        ring
      rw [hsq, ← Real.rpow_mul (by positivity), show (-2 : ℝ) * (3 / 2 : ℝ) = -3 by norm_num,
        Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        mul_pow, show Real.sqrt 2 ^ 3 = Real.sqrt 2 * Real.sqrt 2 ^ 2 by ring,
        Real.sq_sqrt (by norm_num)]
    have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) _
    dsimp [c]
    rw [hpow, gamma_three_halves_eq, hsqrt2pi]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hpi, h2, hη.ne']
  have hcongr :
      EqOn
        (fun τjSq : ℝ ↦ (2 * Real.pi * τjSq)⁻¹ * Real.exp (-(aj ^ 2 + bj ^ 2) / (2 * τjSq)) *
          ProbabilityTheory.gammaPDFReal (3 / 2) (2⁻¹ * η⁻¹ ^ 2) τjSq)
        (fun τjSq : ℝ ↦ c * ((Real.sqrt (2 * Real.pi * τjSq))⁻¹ *
          Real.exp (-(Real.sqrt (aj ^ 2 + bj ^ 2) ^ 2) / (2 * τjSq)) *
          ProbabilityTheory.exponentialPDFReal (2 * η ^ 2)⁻¹ τjSq))
        (Set.Ioi (0 : ℝ)) := by
    intro τjSq (hτ : 0 < τjSq)
    dsimp only
    rw [ProbabilityTheory.gammaPDFReal, ite_eq_left hτ.le, ProbabilityTheory.exponentialPDFReal,
      ProbabilityTheory.gammaPDFReal, ite_eq_left hτ.le, Real.rpow_one, Real.Gamma_one, div_one,
      sub_self, Real.rpow_zero, mul_one, Real.sq_sqrt (by positivity),
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
      show 2⁻¹ * η⁻¹ ^ 2 = (2 * η ^ 2)⁻¹ by ring]
    have hsqrt : (Real.sqrt (2 * Real.pi * τjSq))⁻¹ =
        (Real.sqrt (2 * Real.pi))⁻¹ * τjSq ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), mul_inv]
      conv_lhs => rhs; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ.le]
    have hrpow : τjSq⁻¹ * τjSq ^ (1 / 2 : ℝ) = τjSq ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one τjSq, ← Real.rpow_add hτ]
      congr 1; norm_num
    rw [hsqrt]
    dsimp [c]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    calc
      (2 * Real.pi * τjSq)⁻¹ * Real.exp (-(aj ^ 2 + bj ^ 2) / (2 * τjSq)) *
          ((2 * η ^ 2)⁻¹ ^ (3 / 2 : ℝ) / Real.Gamma (3 / 2) * τjSq ^ (1 / 2 : ℝ) *
            Real.exp (-((2 * η ^ 2)⁻¹ * τjSq)))
        = (2 * Real.pi)⁻¹ * ((2 * η ^ 2)⁻¹ ^ (3 / 2 : ℝ) / Real.Gamma (3 / 2)) *
            (τjSq⁻¹ * τjSq ^ (1 / 2 : ℝ)) *
            (Real.exp (-(aj ^ 2 + bj ^ 2) / (2 * τjSq)) *
              Real.exp (-((2 * η ^ 2)⁻¹ * τjSq))) := by ring
      _ = (2 * Real.pi)⁻¹ * ((2 * η ^ 2)⁻¹ ^ (3 / 2 : ℝ) / Real.Gamma (3 / 2)) *
            τjSq ^ (-(1 / 2 : ℝ)) *
            (Real.exp (-(aj ^ 2 + bj ^ 2) / (2 * τjSq)) *
              Real.exp (-((2 * η ^ 2)⁻¹ * τjSq))) := by rw [hrpow]
      _ = _ := by
          rw [show 2⁻¹ * η⁻¹ ^ 2 = (2 * η ^ 2)⁻¹ by ring]
          field_simp [hpi, hη.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    ← laplace_eq_integral_gaussian_mul_exponential hη (Real.sqrt (aj ^ 2 + bj ^ 2)),
    TauCeti.Probability.laplacePDFReal_of_pos hη, sub_zero,
    abs_of_nonneg (Real.sqrt_nonneg _), hc_val]
  have : (2 * η) ≠ 0 := by positivity
  calc
    (2 * Real.pi * η ^ 2)⁻¹ * (2 * η) * ((2 * η)⁻¹ * Real.exp (-Real.sqrt (aj ^ 2 + bj ^ 2) / η))
      = (2 * Real.pi * η ^ 2)⁻¹ * ((2 * η) * (2 * η)⁻¹) *
          Real.exp (-Real.sqrt (aj ^ 2 + bj ^ 2) / η) := by ring
    _ = (2 * Real.pi * η ^ 2)⁻¹ * Real.exp (-Real.sqrt (aj ^ 2 + bj ^ 2) / η) := by
        rw [mul_inv_cancel₀ this, mul_one]

/-- Multivariate scale-mixture identity: integrating the product of normalized 2D isotropic Gaussian
densities mixed against `Gamma(3/2, η⁻² / 2)` over `(0, ∞)^n` yields
`normalizedSparseMagPriorPDF η (a + i b)`. -/
theorem normalizedSparseMagPriorPDF_eq_integral_gaussian2d_mul_gamma {n : ℕ} {η : ℝ}
    (hη : 0 < η) (a b : Fin n → ℝ) :
    normalizedSparseMagPriorPDF η (fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I) =
      ∫ τSq in Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
        ∏ j : Fin n,
          ((2 * Real.pi * τSq j)⁻¹ * Real.exp (-(a j ^ 2 + b j ^ 2) / (2 * τSq j)) *
            ProbabilityTheory.gammaPDFReal (3 / 2) (2⁻¹ * η⁻¹ ^ 2) (τSq j)) := by
  have hpi : (volume : Measure (Fin n → ℝ)).restrict
      (Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ))) =
      Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hpi, integral_fintype_prod_eq_prod (fun j t ↦
      (2 * Real.pi * t)⁻¹ * Real.exp (-(a j ^ 2 + b j ^ 2) / (2 * t)) *
        ProbabilityTheory.gammaPDFReal (3 / 2) (2⁻¹ * η⁻¹ ^ 2) t)]
  simp_rw [gaussian2d_mul_gamma_three_halves_eq_Ioi hη, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    normalizedSparseMagPriorPDF_of_pos hη]
  congr 2
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  simp_rw [neg_div]
  refine congrArg Finset.univ.sum ?_
  funext j
  congr 2
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [sq]

/-- Under the corrected 2D Gaussian + `Gamma(3/2, ηInvSq / 2)` mixture, the conditional density for
`ν_j² = (τ_j²)⁻¹` (when `aj² + bj² ≠ 0`) remains exact inverse Gaussian
`inverseGaussianPDFReal (√(ηInvSq / (aj² + bj²))) ηInvSq νSq`. -/
theorem gaussian2d_gamma_three_halves_tauInv_eq_const_mul_inverseGaussianPDFReal
    {ηInvSq aj bj : ℝ} (hη : 0 < ηInvSq) (hab : aj ^ 2 + bj ^ 2 ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ νSq : ℝ,
      (if 0 < νSq then
        (2 * Real.pi * νSq⁻¹)⁻¹ * Real.exp (-(aj ^ 2 + bj ^ 2) / (2 * νSq⁻¹)) *
          ProbabilityTheory.gammaPDFReal (3 / 2) (2⁻¹ * ηInvSq) νSq⁻¹ * νSq ^ (-2 : ℝ)
      else 0) =
        C * TauCeti.Probability.inverseGaussianPDFReal
          (Real.sqrt (ηInvSq / (aj ^ 2 + bj ^ 2))) ηInvSq νSq := by
  set lxj : ℝ := Real.sqrt (aj ^ 2 + bj ^ 2)
  have hlx : lxj ≠ 0 := (Real.sqrt_pos.mpr
    (lt_of_le_of_ne (by positivity) (Ne.symm hab))).ne'
  have hlxsq : lxj ^ 2 = aj ^ 2 + bj ^ 2 := Real.sq_sqrt (by positivity)
  set C₀ : ℝ := (2 * Real.pi)⁻¹ * ((2⁻¹ * ηInvSq) ^ (3 / 2 : ℝ) / Real.Gamma (3 / 2))
  have hC₀ : 0 < C₀ := by
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    positivity
  set K : ℝ := Real.sqrt (2 * Real.pi / ηInvSq) * Real.exp (-Real.sqrt ηInvSq * |lxj|)
  refine ⟨C₀ * K, by positivity, fun νSq ↦ ?_⟩
  rcases le_or_gt νSq 0 with hν | hν
  · rw [ite_eq_right (not_lt.mpr hν), TauCeti.Probability.inverseGaussianPDFReal_of_nonpos hν,
      mul_zero]
  · have hinv_pos : 0 < νSq⁻¹ := inv_pos.mpr hν
    have hk := rvbl_tauInv_kernel_eq_const_mul_inverseGaussianPDFReal hη hlx νSq
    rw [ite_eq_left hν] at hk
    rw [ite_eq_left hν, ProbabilityTheory.gammaPDFReal, ite_eq_left hinv_pos.le,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.inv_rpow hν.le, ← Real.rpow_neg hν.le,
      mul_inv, inv_inv]
    have hrpow : νSq * νSq ^ (-(1 / 2 : ℝ)) * νSq ^ (-2 : ℝ) = νSq ^ (-(3 : ℝ) / 2) := by
      conv_lhs =>
        lhs; lhs; rw [← Real.rpow_one νSq]
      rw [← Real.rpow_add hν, ← Real.rpow_add hν]
      congr 1; norm_num
    have hexp : -(aj ^ 2 + bj ^ 2) / (2 * νSq⁻¹) + -(2⁻¹ * ηInvSq * νSq⁻¹) =
        -lxj ^ 2 * νSq / 2 - ηInvSq / (2 * νSq) := by
      rw [hlxsq]; field_simp [hν.ne']; ring
    calc
      (2 * Real.pi)⁻¹ * νSq * Real.exp (-(aj ^ 2 + bj ^ 2) / (2 * νSq⁻¹)) *
          ((2⁻¹ * ηInvSq) ^ (3 / 2 : ℝ) / Real.Gamma (3 / 2) * νSq ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(2⁻¹ * ηInvSq * νSq⁻¹))) * νSq ^ (-2 : ℝ)
        = C₀ * (νSq * νSq ^ (-(1 / 2 : ℝ)) * νSq ^ (-2 : ℝ)) *
            (Real.exp (-(aj ^ 2 + bj ^ 2) / (2 * νSq⁻¹)) *
              Real.exp (-(2⁻¹ * ηInvSq * νSq⁻¹))) := by dsimp [C₀]; ring
      _ = C₀ * (νSq ^ (-(3 : ℝ) / 2) *
            Real.exp (-lxj ^ 2 * νSq / 2 - ηInvSq / (2 * νSq))) := by
          rw [hrpow, ← Real.exp_add, hexp]; ring
      _ = C₀ * K * TauCeti.Probability.inverseGaussianPDFReal
            (Real.sqrt (ηInvSq / (aj ^ 2 + bj ^ 2))) ηInvSq νSq := by
          rw [hk, hlxsq]; dsimp [K]; ring

/-- Joint posterior kernel `cvblSparseMagJointPosteriorKernel` for the sparse-magnitude CVBL model
over `(a, b, τSq, ηInvSq)`. -/
def cvblSparseMagJointPosteriorKernel {m n : ℕ} (r δ σ : ℝ) (F : Matrix (Fin m) (Fin n) ℂ)
    (y : Fin m → ℂ) (a b : Fin n → ℝ) (τSq : Fin n → ℝ) (ηInvSq : ℝ) : ℝ :=
  complexLikelihood σ F (fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I) y *
    gammaHyperpriorPDF r δ ηInvSq *
    ∏ j : Fin n,
      if 0 < τSq j then
        (τSq j) ^ (-(1 : ℝ) / 2) * Real.exp (-(a j ^ 2 + b j ^ 2) / (2 * τSq j)) *
          ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j)
      else 0

/-- Defining formula for `cvblSparseMagJointPosteriorKernel`. -/
theorem cvblSparseMagJointPosteriorKernel_def {m n : ℕ} (r δ σ : ℝ)
    (F : Matrix (Fin m) (Fin n) ℂ) (y : Fin m → ℂ) (a b : Fin n → ℝ)
    (τSq : Fin n → ℝ) (ηInvSq : ℝ) :
    cvblSparseMagJointPosteriorKernel r δ σ F y a b τSq ηInvSq =
      complexLikelihood σ F (fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I) y *
        gammaHyperpriorPDF r δ ηInvSq *
        ∏ j : Fin n,
          if 0 < τSq j then
            (τSq j) ^ (-(1 : ℝ) / 2) * Real.exp (-(a j ^ 2 + b j ^ 2) / (2 * τSq j)) *
              ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j)
          else 0 := by
  rw [cvblSparseMagJointPosteriorKernel]

/-- `cvblSparseMagJointPosteriorKernel` is nonnegative everywhere. -/
theorem cvblSparseMagJointPosteriorKernel_nonneg {m n : ℕ} (r δ σ : ℝ)
    (F : Matrix (Fin m) (Fin n) ℂ) (y : Fin m → ℂ) (a b : Fin n → ℝ)
    (τSq : Fin n → ℝ) (ηInvSq : ℝ) :
    0 ≤ cvblSparseMagJointPosteriorKernel r δ σ F y a b τSq ηInvSq := by
  rw [cvblSparseMagJointPosteriorKernel_def]
  rcases lt_or_ge ηInvSq 0 with hη | hη
  · have hgam : gammaHyperpriorPDF r δ ηInvSq = 0 := by
      rw [gammaHyperpriorPDF_def]
      split_ifs
      · rw [ProbabilityTheory.gammaPDFReal, ite_eq_right (not_le.mpr hη)]
      · rfl
    rw [hgam, mul_zero, zero_mul]
  · refine mul_nonneg (mul_nonneg (complexLikelihood_nonneg _ _ _ _)
      (gammaHyperpriorPDF_nonneg _ _ _)) (Finset.prod_nonneg fun j _ ↦ ?_)
    split_ifs with h
    · have hexp : 0 ≤ ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j) := by
        rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal,
          ite_eq_left h.le, Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero,
          mul_one]
        positivity
      positivity
    · exact le_rfl

private lemma measurable_matrix_inv {n : ℕ} :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M⁻¹) := by
  have hdet : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.det) :=
    continuous_id.matrix_det.measurable
  have hadj : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.adjugate) :=
    continuous_id.matrix_adjugate.measurable
  rw [show (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate from
    funext fun M ↦ by ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact hdet.inv.smul hadj

private lemma integral_multivariateGaussianPDFReal_eq_one {n : ℕ}
    {m : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∫ x : EuclideanSpace ℝ (Fin n),
      TauCeti.Probability.multivariateGaussianPDFReal m S x = 1 := by
  have hν : ProbabilityTheory.multivariateGaussian m S =
      volume.withDensity (fun x ↦
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x)) := by
    simpa only [TauCeti.Probability.multivariateGaussianPDF_def] using
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS m
  have hm : AEMeasurable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume :=
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aemeasurable
  have hnn : 0 ≤ᵐ[volume] TauCeti.Probability.multivariateGaussianPDFReal m S :=
    ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S)
  have hint := TauCeti.Probability.integrable_of_eq_withDensity hν hm hnn
  have hlint : ∫⁻ x : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x) = 1 := by
    have huniv := withDensity_apply
      (fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x))
      (MeasurableSet.univ (α := EuclideanSpace ℝ (Fin n))) (μ := volume)
    rw [← hν, Measure.restrict_univ, measure_univ] at huniv
    exact huniv.symm
  have hmass : ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin n),
      TauCeti.Probability.multivariateGaussianPDFReal m S x) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn, hlint, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S _) zero_le_one).mp hmass

private lemma tilted_log_eq_multivariateGaussian {n : ℕ}
    {m : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} (hC : 0 < C)
    (hp : ∀ x, p x = C * TauCeti.Probability.multivariateGaussianPDFReal m S x) :
    volume.tilted (fun x ↦ Real.log (p x)) = ProbabilityTheory.multivariateGaussian m S := by
  have hexp : ∀ x, Real.exp (Real.log (p x)) = p x := fun x ↦ by
    refine Real.exp_log ?_
    rw [hp x]
    exact mul_pos hC (TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos m x)
  have hZ : ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (Real.log (p x)) = C := by
    simp_rw [hexp, hp, integral_const_mul, integral_multivariateGaussianPDFReal_eq_one hS, mul_one]
  rw [Measure.tilted, TauCeti.Probability.multivariateGaussian_eq_withDensity hS m]
  congr 1; funext x
  rw [hexp x, hZ, hp x, mul_div_cancel_left₀ _ hC.ne',
    TauCeti.Probability.multivariateGaussianPDF_def]

private lemma exp_neg_quad_eq_const_mul_multivariateGaussianPDFReal {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (mean : Fin n → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Real.exp (-((1 / 2 : ℝ) * ((x.ofLp - mean) ⬝ᵥ (P *ᵥ (x.ofLp - mean))) + c)) =
      (Real.exp (-c) * (2 * Real.pi) ^ ((n : ℝ) / 2) * P⁻¹.det ^ ((1 : ℝ) / 2)) *
        TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 mean) P⁻¹ x := by
  have hdet : 0 < P⁻¹.det := hP.inv.det_pos
  have hinv : P⁻¹⁻¹ = P := by
    let _ := hP.isUnit.invertible
    exact Matrix.inv_inv_of_invertible P
  have hinner : ⟪x - WithLp.toLp 2 mean, P⁻¹⁻¹.toEuclideanLin (x - WithLp.toLp 2 mean)⟫ =
      (x.ofLp - mean) ⬝ᵥ (P *ᵥ (x.ofLp - mean)) := by
    rw [hinv, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toLpLin_apply, star_trivial, WithLp.ofLp_sub, WithLp.ofLp_toLp,
      dotProduct_comm]
  have hpi : (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  have hdet_pow : P⁻¹.det ^ ((1 : ℝ) / 2) * P⁻¹.det ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hdet, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, hinner,
    show -((1 / 2 : ℝ) * ((x.ofLp - mean) ⬝ᵥ (P *ᵥ (x.ofLp - mean))) + c) =
      -c + -((x.ofLp - mean) ⬝ᵥ (P *ᵥ (x.ofLp - mean))) / 2 by ring, Real.exp_add]
  calc
    Real.exp (-c) * Real.exp (-((x.ofLp - mean) ⬝ᵥ (P *ᵥ (x.ofLp - mean))) / 2)
      = Real.exp (-c) * (((2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2)) *
          (P⁻¹.det ^ ((1 : ℝ) / 2) * P⁻¹.det ^ (-(1 : ℝ) / 2))) *
          Real.exp (-((x.ofLp - mean) ⬝ᵥ (P *ᵥ (x.ofLp - mean))) / 2) := by
        rw [hpi, hdet_pow, mul_one, mul_one]
    _ = _ := by ring

private lemma cvblSparseMag_quad_cond_helper {m n : ℕ} {r δ σ ηInvSq : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < ηInvSq)
    (F : Matrix (Fin m) (Fin n) ℂ) (y : Fin m → ℂ) {τSq : Fin n → ℝ} (hτ : ∀ j, 0 < τSq j)
    (v mean : Fin n → ℝ) (c : ℝ) (zfn : (Fin n → ℝ) → Fin n → ℂ)
    (hsq : ∀ (u : Fin n → ℝ) (j : Fin n),
      ‖(zfn u j)‖ ^ 2 = u j ^ 2 + v j ^ 2)
    (hcomp : ∀ u : Fin n → ℝ,
      ‖WithLp.toLp 2 (y - F *ᵥ zfn u)‖ ^ 2 / σ ^ 2 +
          (1 / 2 : ℝ) * (u ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ u)) =
        (1 / 2 : ℝ) * ((u - mean) ⬝ᵥ (cvblSparseMagPrecision F σ τSq *ᵥ (u - mean))) + c) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin n),
      complexLikelihood σ F (zfn u.ofLp) y * gammaHyperpriorPDF r δ ηInvSq *
          (∏ j : Fin n, if 0 < τSq j then
            (τSq j) ^ (-(1 : ℝ) / 2) * Real.exp (-(‖zfn u.ofLp j‖ ^ 2) / (2 * τSq j)) *
              ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j) else 0) =
        C * TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 mean) (cvblSparseMagPrecision F σ τSq)⁻¹ u := by
  set P := cvblSparseMagPrecision F σ τSq
  have hP := posDef_cvblSparseMagPrecision F hσ hτ
  have hdet := hP.inv.det_pos
  set rest : ℝ := (Real.pi ^ m * σ ^ (2 * m))⁻¹ * gammaHyperpriorPDF r δ ηInvSq *
    ∏ j : Fin n, ((τSq j) ^ (-(1 : ℝ) / 2) * Real.exp (-v j ^ 2 / (2 * τSq j)) *
      ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j))
  have hgam : 0 < gammaHyperpriorPDF r δ ηInvSq := by
    rw [gammaHyperpriorPDF_of_pos hr hδ]; exact ProbabilityTheory.gammaPDFReal_pos hr hδ hη
  have hrest : 0 < rest := mul_pos (mul_pos (by positivity) hgam) (Finset.prod_pos fun j _ ↦ by
    have hτj := hτ j
    have hexpj := ProbabilityTheory.exponentialPDFReal_pos (by positivity : 0 < 2⁻¹ * ηInvSq) hτj
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hτj _) (Real.exp_pos _)) hexpj)
  refine ⟨rest * (Real.exp (-c) * (2 * Real.pi) ^ ((n : ℝ) / 2) * P⁻¹.det ^ ((1 : ℝ) / 2)),
    by positivity, fun u ↦ ?_⟩
  have hquad : ∑ j : Fin n, u.ofLp j ^ 2 / (2 * τSq j) =
      (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ u.ofLp)) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_diagonal]; ring
  have hprod : (∏ j : Fin n, if 0 < τSq j then
      (τSq j) ^ (-(1 : ℝ) / 2) * Real.exp (-(‖zfn u.ofLp j‖ ^ 2) / (2 * τSq j)) *
        ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j) else 0) =
      (∏ j : Fin n, ((τSq j) ^ (-(1 : ℝ) / 2) * Real.exp (-v j ^ 2 / (2 * τSq j)) *
        ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j))) *
        Real.exp (-((1 / 2 : ℝ) *
          (u.ofLp ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ u.ofLp)))) := by
    have hfac : ∀ j : Fin n, (if 0 < τSq j then
        (τSq j) ^ (-(1 : ℝ) / 2) * Real.exp (-(‖zfn u.ofLp j‖ ^ 2) / (2 * τSq j)) *
          ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j) else 0) =
        ((τSq j) ^ (-(1 : ℝ) / 2) * Real.exp (-v j ^ 2 / (2 * τSq j)) *
          ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j)) *
          Real.exp (-(u.ofLp j ^ 2 / (2 * τSq j))) := fun j ↦ by
      rw [ite_eq_left (hτ j), hsq u.ofLp j, show -(u.ofLp j ^ 2 + v j ^ 2) / (2 * τSq j) =
        -v j ^ 2 / (2 * τSq j) + -(u.ofLp j ^ 2 / (2 * τSq j)) by ring, Real.exp_add]
      ring
    simp_rw [hfac, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, hquad]
  have hnorm : ∑ i : Fin m, ‖(y - F *ᵥ zfn u.ofLp) i‖ ^ 2 =
      ‖WithLp.toLp 2 (y - F *ᵥ zfn u.ofLp)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
  rw [complexLikelihood_of_pos hσ, hnorm, hprod, one_div]
  have hexp_all :
      Real.exp (-(‖WithLp.toLp 2 (y - F *ᵥ zfn u.ofLp)‖ ^ 2) / σ ^ 2) *
        Real.exp (-((1 / 2 : ℝ) *
          (u.ofLp ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ u.ofLp)))) =
        Real.exp (-((1 / 2 : ℝ) * ((u.ofLp - mean) ⬝ᵥ (P *ᵥ (u.ofLp - mean))) + c)) := by
    rw [← Real.exp_add, neg_div]
    congr 1; linarith [hcomp u.ofLp]
  calc
    (Real.pi ^ m * σ ^ (2 * m))⁻¹ *
        Real.exp (-(‖WithLp.toLp 2 (y - F *ᵥ zfn u.ofLp)‖ ^ 2) / σ ^ 2) *
        gammaHyperpriorPDF r δ ηInvSq *
        ((∏ j : Fin n, ((τSq j) ^ (-(1 : ℝ) / 2) * Real.exp (-v j ^ 2 / (2 * τSq j)) *
          ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j))) *
          Real.exp (-((1 / 2 : ℝ) *
            (u.ofLp ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ u.ofLp)))))
      = rest * (Real.exp (-(‖WithLp.toLp 2 (y - F *ᵥ zfn u.ofLp)‖ ^ 2) / σ ^ 2) *
          Real.exp (-((1 / 2 : ℝ) *
            (u.ofLp ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ u.ofLp))))) := by
        dsimp only [rest]; ring
    _ = rest * Real.exp (-((1 / 2 : ℝ) * ((u.ofLp - mean) ⬝ᵥ (P *ᵥ (u.ofLp - mean))) + c)) := by
        rw [hexp_all]
    _ = _ := by
        rw [exp_neg_quad_eq_const_mul_multivariateGaussianPDFReal hP mean c u, ← mul_assoc]

/-- Full conditional density for `a` in the sparse-magnitude CVBL model: as a function of
`a : EuclideanSpace ℝ (Fin n)`, `cvblSparseMagJointPosteriorKernel` is a positive constant multiple
of `multivariateGaussianPDFReal (WithLp.toLp 2 ā) G⁻¹`. -/
theorem cvblSparseMag_a_cond_eq_const_mul_multivariateGaussianPDFReal {m n : ℕ}
    {r δ σ ηInvSq : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < ηInvSq)
    (F : Matrix (Fin m) (Fin n) ℂ) (y : Fin m → ℂ) (b : Fin n → ℝ)
    {τSq : Fin n → ℝ} (hτ : ∀ j, 0 < τSq j) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : EuclideanSpace ℝ (Fin n),
      cvblSparseMagJointPosteriorKernel r δ σ F y a.ofLp b τSq ηInvSq =
        C * TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 (cvblSparseMagMeanA F σ τSq y b))
          (cvblSparseMagPrecision F σ τSq)⁻¹ a := by
  set y1 := splitVecReIm y - splitMatrixNegImRe F *ᵥ b
  set meanA := cvblSparseMagMeanA F σ τSq y b
  set cA := (y1 ⬝ᵥ y1) / σ ^ 2 - (1 / 2 : ℝ) * (meanA ⬝ᵥ (cvblSparseMagPrecision F σ τSq *ᵥ meanA))
  have hsq : ∀ (u : Fin n → ℝ) (j : Fin n),
      ‖(u j : ℂ) + (b j : ℂ) * Complex.I‖ ^ 2 = u j ^ 2 + b j ^ 2 := fun u j ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  obtain ⟨C, hC, hprop⟩ := cvblSparseMag_quad_cond_helper hr hδ hσ hη F y hτ b meanA cA
    (fun u j ↦ (u j : ℂ) + (b j : ℂ) * Complex.I) hsq
    (fun u ↦ cvblSparseMag_completionA F hσ hτ y u b)
  refine ⟨C, hC, fun a ↦ ?_⟩
  rw [cvblSparseMagJointPosteriorKernel_def]
  simpa [hsq a.ofLp] using hprop a

/-- Tilted measure identification for the `a` conditional in the sparse-magnitude CVBL model. -/
theorem tilted_cvblSparseMag_a_eq_multivariateGaussian {m n : ℕ}
    {r δ σ ηInvSq : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < ηInvSq)
    (F : Matrix (Fin m) (Fin n) ℂ) (y : Fin m → ℂ) (b : Fin n → ℝ)
    {τSq : Fin n → ℝ} (hτ : ∀ j, 0 < τSq j) :
    volume.tilted (fun a : EuclideanSpace ℝ (Fin n) ↦
        Real.log (cvblSparseMagJointPosteriorKernel r δ σ F y a.ofLp b τSq ηInvSq)) =
      ProbabilityTheory.multivariateGaussian
        (WithLp.toLp 2 (cvblSparseMagMeanA F σ τSq y b))
        (cvblSparseMagPrecision F σ τSq)⁻¹ := by
  obtain ⟨C, hC, hprop⟩ :=
    cvblSparseMag_a_cond_eq_const_mul_multivariateGaussianPDFReal hr hδ hσ hη F y b hτ
  exact tilted_log_eq_multivariateGaussian (posDef_cvblSparseMagPrecision F hσ hτ).inv hC hprop

/-- Full conditional density for `b` in the sparse-magnitude CVBL model: as a function of
`b : EuclideanSpace ℝ (Fin n)`, `cvblSparseMagJointPosteriorKernel` is a positive constant multiple
of `multivariateGaussianPDFReal (WithLp.toLp 2 b̄) G⁻¹`. -/
theorem cvblSparseMag_b_cond_eq_const_mul_multivariateGaussianPDFReal {m n : ℕ}
    {r δ σ ηInvSq : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < ηInvSq)
    (F : Matrix (Fin m) (Fin n) ℂ) (y : Fin m → ℂ) (a : Fin n → ℝ)
    {τSq : Fin n → ℝ} (hτ : ∀ j, 0 < τSq j) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : EuclideanSpace ℝ (Fin n),
      cvblSparseMagJointPosteriorKernel r δ σ F y a b.ofLp τSq ηInvSq =
        C * TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 (cvblSparseMagMeanB F σ τSq y a))
          (cvblSparseMagPrecision F σ τSq)⁻¹ b := by
  set y2 := splitVecReIm y - splitMatrixReIm F *ᵥ a
  set meanB := cvblSparseMagMeanB F σ τSq y a
  set cB := (y2 ⬝ᵥ y2) / σ ^ 2 - (1 / 2 : ℝ) * (meanB ⬝ᵥ (cvblSparseMagPrecision F σ τSq *ᵥ meanB))
  have hsq : ∀ (u : Fin n → ℝ) (j : Fin n),
      ‖(a j : ℂ) + (u j : ℂ) * Complex.I‖ ^ 2 = u j ^ 2 + a j ^ 2 := fun u j ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq, add_comm]
  obtain ⟨C, hC, hprop⟩ := cvblSparseMag_quad_cond_helper hr hδ hσ hη F y hτ a meanB cB
    (fun u j ↦ (a j : ℂ) + (u j : ℂ) * Complex.I) hsq
    (fun u ↦ cvblSparseMag_completionB F hσ hτ y a u)
  refine ⟨C, hC, fun b ↦ ?_⟩
  rw [cvblSparseMagJointPosteriorKernel_def]
  have hcomm : ∀ j : Fin n, a j ^ 2 + b.ofLp j ^ 2 = ‖(a j : ℂ) + (b.ofLp j : ℂ) * Complex.I‖ ^ 2 :=
    fun j ↦ by rw [hsq b.ofLp j, add_comm]
  simp_rw [hcomm]
  exact hprop b

/-- Tilted measure identification for the `b` conditional in the sparse-magnitude CVBL model. -/
theorem tilted_cvblSparseMag_b_eq_multivariateGaussian {m n : ℕ}
    {r δ σ ηInvSq : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < ηInvSq)
    (F : Matrix (Fin m) (Fin n) ℂ) (y : Fin m → ℂ) (a : Fin n → ℝ)
    {τSq : Fin n → ℝ} (hτ : ∀ j, 0 < τSq j) :
    volume.tilted (fun b : EuclideanSpace ℝ (Fin n) ↦
        Real.log (cvblSparseMagJointPosteriorKernel r δ σ F y a b.ofLp τSq ηInvSq)) =
      ProbabilityTheory.multivariateGaussian
        (WithLp.toLp 2 (cvblSparseMagMeanB F σ τSq y a))
        (cvblSparseMagPrecision F σ τSq)⁻¹ := by
  obtain ⟨C, hC, hprop⟩ :=
    cvblSparseMag_b_cond_eq_const_mul_multivariateGaussianPDFReal hr hδ hσ hη F y a hτ
  exact tilted_log_eq_multivariateGaussian (posDef_cvblSparseMagPrecision F hσ hτ).inv hC hprop

private lemma cvblSparseMag_eq_const_mul_rvbl {m n : ℕ} {σ ηInvSq : ℝ} (hσ : 0 < σ)
    (hη : 0 < ηInvSq) (r δ : ℝ) (F : Matrix (Fin m) (Fin n) ℂ) (y : Fin m → ℂ)
    (a b : Fin n → ℝ) (τSq : Fin n → ℝ) :
    0 < complexLikelihood σ F (fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I) y /
        rvblLikelihoodPDF 1 (0 : Matrix (Fin 1) (Fin n) ℝ) (fun _ ↦ 1) 0 ∧
      cvblSparseMagJointPosteriorKernel r δ σ F y a b τSq ηInvSq =
        (complexLikelihood σ F (fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I) y /
            rvblLikelihoodPDF 1 (0 : Matrix (Fin 1) (Fin n) ℝ) (fun _ ↦ 1) 0) *
          rvblJointPosteriorKernel r δ 1 (0 : Matrix (Fin 1) (Fin n) ℝ)
            (Matrix.diagonal fun j ↦ Real.sqrt (a j ^ 2 + b j ^ 2)) 0 (fun _ ↦ 1) τSq ηInvSq := by
  set F₀ : Matrix (Fin 1) (Fin n) ℝ := 0
  set L₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun j ↦ Real.sqrt (a j ^ 2 + b j ^ 2)
  set x₀ : Fin n → ℝ := fun _ ↦ 1
  set y₀ : Fin 1 → ℝ := 0
  have hlike1 : 0 < complexLikelihood σ F (fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I) y := by
    rw [complexLikelihood_of_pos hσ]; positivity
  have hlike2 : 0 < rvblLikelihoodPDF 1 F₀ x₀ y₀ := by
    rw [rvblLikelihoodPDF_of_pos one_pos]; positivity
  refine ⟨div_pos hlike1 hlike2, ?_⟩
  rw [cvblSparseMagJointPosteriorKernel_def, rvblJointPosteriorKernel_def]
  by_cases hτ : ∀ j, 0 < τSq j
  · have hdet : (Matrix.diagonal τSq).det ^ (-(1 : ℝ) / 2) =
        ∏ j : Fin n, (τSq j) ^ (-(1 : ℝ) / 2) := by
      rw [Matrix.det_diagonal]
      exact (Real.finsetProd_rpow Finset.univ _ (fun j _ ↦ (hτ j).le) _).symm
    have hL : L₀ *ᵥ x₀ = fun j ↦ Real.sqrt (a j ^ 2 + b j ^ 2) := by
      ext j; simp [L₀, x₀, Matrix.mulVec_diagonal]
    have hexp_dot : Real.exp (-2⁻¹ * ((L₀ *ᵥ x₀) ⬝ᵥ
        (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ (L₀ *ᵥ x₀)))) =
        ∏ j : Fin n, Real.exp (-(a j ^ 2 + b j ^ 2) / (2 * τSq j)) := by
      have hdot : (L₀ *ᵥ x₀) ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ (L₀ *ᵥ x₀)) =
          ∑ j : Fin n, (a j ^ 2 + b j ^ 2) / τSq j := by
        rw [hL, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mulVec_diagonal]
        calc
          Real.sqrt (a j ^ 2 + b j ^ 2) * ((τSq j)⁻¹ * Real.sqrt (a j ^ 2 + b j ^ 2))
            = Real.sqrt (a j ^ 2 + b j ^ 2) ^ 2 * (τSq j)⁻¹ := by ring
          _ = (a j ^ 2 + b j ^ 2) / τSq j := by rw [Real.sq_sqrt (by positivity), div_eq_mul_inv]
      rw [hdot, Finset.mul_sum, ← Real.exp_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [rvblPriorKernel_of_pos L₀ hτ, rvblTauSqHyperpriorPDF_of_pos hη, hdet, hexp_dot]
    have hprod_eq : (∏ j : Fin n, if 0 < τSq j then
        (τSq j) ^ (-(1 : ℝ) / 2) * Real.exp (-(a j ^ 2 + b j ^ 2) / (2 * τSq j)) *
          ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j) else 0) =
        ((∏ j : Fin n, (τSq j) ^ (-(1 : ℝ) / 2)) *
          ∏ j : Fin n, Real.exp (-(a j ^ 2 + b j ^ 2) / (2 * τSq j))) *
          ∏ j : Fin n, ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j) := by
      have hite : ∀ j, (if 0 < τSq j then
          (τSq j) ^ (-(1 : ℝ) / 2) * Real.exp (-(a j ^ 2 + b j ^ 2) / (2 * τSq j)) *
            ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j) else 0) =
          (τSq j) ^ (-(1 : ℝ) / 2) * Real.exp (-(a j ^ 2 + b j ^ 2) / (2 * τSq j)) *
            ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j) :=
        fun j ↦ ite_eq_left (hτ j)
      simp_rw [hite, Finset.prod_mul_distrib]
    rw [hprod_eq]
    set cL := complexLikelihood σ F (fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I) y
    set rL := rvblLikelihoodPDF 1 F₀ x₀ y₀
    set pT := ∏ j : Fin n, (τSq j) ^ (-(1 : ℝ) / 2)
    set pE := ∏ j : Fin n, Real.exp (-(a j ^ 2 + b j ^ 2) / (2 * τSq j))
    set pH := ∏ j : Fin n, ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j)
    set gH := gammaHyperpriorPDF r δ ηInvSq
    calc
      cL * gH * (pT * pE * pH) = (cL / rL) * (rL * pT * pE * pH * gH) := by
        field_simp [hlike2.ne']
      _ = (cL / rL) * (rL * (pT * pE) * pH * gH) := by ring
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp hτ
    have hzero : (∏ j : Fin n, if 0 < τSq j then
        (τSq j) ^ (-(1 : ℝ) / 2) * Real.exp (-(a j ^ 2 + b j ^ 2) / (2 * τSq j)) *
          ProbabilityTheory.exponentialPDFReal (2⁻¹ * ηInvSq) (τSq j) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    rw [hzero, mul_zero, rvblPriorKernel_def, ite_eq_right hτ, mul_zero, zero_mul, zero_mul,
      mul_zero]

/-- Full conditional density for `ν_j² = (τ_j²)⁻¹` in the sparse-magnitude CVBL model when
`a j ^ 2 + b j ^ 2 ≠ 0`. -/
theorem cvblSparseMag_tauInv_cond_eq_const_mul_inverseGaussianPDFReal {m n : ℕ}
    {r δ σ ηInvSq : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < ηInvSq)
    (F : Matrix (Fin m) (Fin n) ℂ) (y : Fin m → ℂ) (a b : Fin n → ℝ)
    {τSq : Fin n → ℝ} (j : Fin n) (hτ : ∀ i ≠ j, 0 < τSq i) (hab : a j ^ 2 + b j ^ 2 ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ νSq : ℝ,
      cvblSparseMagJointPosteriorKernel r δ σ F y a b (Function.update τSq j νSq⁻¹) ηInvSq *
          νSq ^ (-2 : ℝ) =
        C * TauCeti.Probability.inverseGaussianPDFReal
          (Real.sqrt (ηInvSq / (a j ^ 2 + b j ^ 2))) ηInvSq νSq := by
  let L₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (a i ^ 2 + b i ^ 2)
  have hLj : (L₀ *ᵥ fun _ ↦ 1) j = Real.sqrt (a j ^ 2 + b j ^ 2) := by
    simp [L₀, Matrix.mulVec_diagonal]
  have hlx : (L₀ *ᵥ fun _ ↦ 1) j ≠ 0 := by
    rw [hLj]; exact (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hab))).ne'
  obtain ⟨C1, hC1, hrvbl⟩ := rvbl_tauInv_cond_eq_const_mul_inverseGaussianPDFReal
    hr hδ one_pos hη (0 : Matrix (Fin 1) (Fin n) ℝ) L₀ 0 (fun _ ↦ 1) j hτ hlx
  have ⟨hc₀, _⟩ := cvblSparseMag_eq_const_mul_rvbl hσ hη r δ F y a b τSq
  refine ⟨_ * C1, mul_pos hc₀ hC1, fun νSq ↦ ?_⟩
  have heq := (cvblSparseMag_eq_const_mul_rvbl hσ hη r δ F y a b
    (Function.update τSq j νSq⁻¹)).2
  have hlxsq : (L₀ *ᵥ fun _ ↦ 1) j ^ 2 = a j ^ 2 + b j ^ 2 := by
    rw [hLj, Real.sq_sqrt (by positivity)]
  rw [heq, mul_assoc, hrvbl νSq, hlxsq]; ring

/-- Degenerate `Gamma(1/2, ηInvSq / 2)` conditional for `τ_j²` in the sparse-magnitude CVBL model
when `a j = 0 ∧ b j = 0`. -/
theorem cvblSparseMag_tau_cond_zero_eq_const_mul_gammaPDFReal {m n : ℕ}
    {r δ σ ηInvSq : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < ηInvSq)
    (F : Matrix (Fin m) (Fin n) ℂ) (y : Fin m → ℂ) (a b : Fin n → ℝ)
    {τSq : Fin n → ℝ} (j : Fin n) (hτ : ∀ i ≠ j, 0 < τSq i) (ha : a j = 0) (hb : b j = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ τjSq : ℝ,
      cvblSparseMagJointPosteriorKernel r δ σ F y a b (Function.update τSq j τjSq) ηInvSq =
        C * ProbabilityTheory.gammaPDFReal (1 / 2) (ηInvSq / 2) τjSq := by
  let L₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (a i ^ 2 + b i ^ 2)
  have hlx : (L₀ *ᵥ fun _ ↦ 1) j = 0 := by simp [L₀, Matrix.mulVec_diagonal, ha, hb]
  obtain ⟨C1, hC1, hrvbl⟩ := rvbl_tau_cond_zero_eq_const_mul_gammaPDFReal
    hr hδ one_pos hη (0 : Matrix (Fin 1) (Fin n) ℝ) L₀ 0 (fun _ ↦ 1) j hτ hlx
  have ⟨hc₀, _⟩ := cvblSparseMag_eq_const_mul_rvbl hσ hη r δ F y a b τSq
  refine ⟨_ * C1, mul_pos hc₀ hC1, fun τjSq ↦ ?_⟩
  rw [(cvblSparseMag_eq_const_mul_rvbl hσ hη r δ F y a b (Function.update τSq j τjSq)).2,
    hrvbl τjSq, mul_assoc]

/-- Conjugate `Gamma(r + n, δ + 2⁻¹ * ∑ j, τSq j)` conditional for `η⁻²` in the sparse-magnitude
CVBL model. -/
theorem cvblSparseMag_etaInvSq_cond_eq_const_mul_gammaPDFReal {m n : ℕ}
    {r δ σ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ)
    (F : Matrix (Fin m) (Fin n) ℂ) (y : Fin m → ℂ) (a b : Fin n → ℝ)
    {τSq : Fin n → ℝ} (hτ : ∀ j, 0 < τSq j) :
    ∃ C : ℝ, 0 < C ∧ ∀ ηInvSq : ℝ, 0 < ηInvSq →
      cvblSparseMagJointPosteriorKernel r δ σ F y a b τSq ηInvSq =
        C * ProbabilityTheory.gammaPDFReal (r + n) (δ + 2⁻¹ * ∑ j, τSq j) ηInvSq := by
  let L₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (a i ^ 2 + b i ^ 2)
  obtain ⟨C1, hC1, hrvbl⟩ := rvbl_etaInvSq_cond_eq_const_mul_gammaPDFReal
    hr hδ one_pos (0 : Matrix (Fin 1) (Fin n) ℝ) L₀ 0 (fun _ ↦ 1) hτ
  have ⟨hc₀, _⟩ := cvblSparseMag_eq_const_mul_rvbl hσ one_pos r δ F y a b τSq
  refine ⟨_ * C1, mul_pos hc₀ hC1, fun ηInvSq hη ↦ ?_⟩
  rw [(cvblSparseMag_eq_const_mul_rvbl hσ hη r δ F y a b τSq).2, hrvbl ηInvSq hη, mul_assoc]

end

end Papers.arxiv_2403_16992

end
