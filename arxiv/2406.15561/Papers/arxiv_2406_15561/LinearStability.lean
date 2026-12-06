module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Coghi, "Current fluctuations of a
   self-interacting diffusion on a ring", arXiv:2406.15561 (v1),
   https://arxiv.org/abs/2406.15561v1, DOI: https://doi.org/10.1088/1751-8121/ad9788. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15561.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Linear Stability of the Uniform Ring Stationary Density

Linearization of the time-dependent Fokker–Planck operator around `(2π)⁻¹`, Fourier-mode
decoupling, mode evolution with exponential decay of higher harmonics, and spectral stability.

## Main declarations

* `linearizedFPOp`, `_def`, `_apply`, `modeEigenvalue`, `ringFPOperator_uniform`,
  `linearization_around_uniform`, `isRingDensity_uniform_perturb_iff`: linearized operator,
  eigenvalues, uniform stationarity, and density perturbation.
* `integral_cos_mul_cexp`, `linearizedFPOp_cexp_one`, `linearizedFPOp_cexp_neg_one`,
  `integral_cos_mul_cexp_of_ne`, `linearizedFPOp_cexp_other`, `integral_cos_mul_of_orthog_trig`,
  `linearizedFPOp_orthog_higher_modes`: mode decoupling and higher-mode orthogonality.
* `firstModeAmplitude_solves_ode`, `higherModeAmplitude_solves_ode_and_decays`,
  `linearizedFPOp_fourierSeries`, `linearizedFP_fourierSeries_solves_pde`,
  `linearizedFP_higherModes_decay`: mode ODEs, Fourier-series PDE, and higher-mode decay.
* `stabilityEigenvalue_re`, `linearStability_strict_iff`, `linearStability_nonstrict_iff`,
  `linearStability_boundary_counterexample`, `linearStability_phi_zero`,
  `linearStability_phi_pi_iff`: spectral stability criterion and phase-diagram boundary.

## Source correspondence

* `SIDRing_JPAResub.tex` (`arXiv:2406.15561v1`):
  §2.2.2 Eq. (20) (`:260–264`) and Appendix B Eqs. (103)–(115) (`:931–1020`).

## Formalization Notes

* Line `:1019` writes `Re(λ) < 0 ↔ (c / D) cos φ ≥ -1 / 2`, mixing strict `< 0` with non-strict
  `≥ -1 / 2` (failing at `c / D = 1 / 2`, `φ = π` where `Re(λ) = 0`); Eq. (20) (`:263`) states
  `(c / D) cos φ ≥ -1 / 2`. Both sharp equivalences and the counterexample are proved here.
* Footnote `:998` states `a_k = a_{-k}` instead of `a_{-k} = star (a_k)` for real `η^⊥`, and
  Eq. (112) (`:1001`) writes `∑_{k ≥ 2}` while the full higher-mode expansion ranges over `|k| ≥ 2`.
-/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology Complex

namespace Papers.arxiv_2406_15561

private lemma ci {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) :
    IntervalIntegrable f volume 0 (2 * π) := hf.intervalIntegrable _ _

/-! ### Linearized Fokker–Planck operator around `(2π)⁻¹` -/

/-- Linearized Fokker–Planck operator around `(2π)⁻¹`, sending `η : ℝ → ℂ` and `θ : ℝ` to
`-(c / π) (∫_0^{2π} cos(θ₁ - θ + φ) η(θ₁) dθ₁) + (D / 2) η''(θ)`. -/
@[nolint defsWithUnderscore]
def linearizedFPOp (c D φ : ℝ) (η : ℝ → ℂ) (θ : ℝ) : ℂ :=
  -(c / π : ℂ) * (∫ θ₁ in (0 : ℝ)..(2 * π), (Real.cos (θ₁ - θ + φ) : ℂ) * η θ₁) +
    ((D / 2 : ℝ) : ℂ) * deriv (deriv η) θ

/-- Function-level unfolding of `linearizedFPOp`. -/
theorem linearizedFPOp_def (c D φ : ℝ) (η : ℝ → ℂ) : linearizedFPOp c D φ η = fun θ ↦
    -(c / π : ℂ) * (∫ θ₁ in (0 : ℝ)..(2 * π), (Real.cos (θ₁ - θ + φ) : ℂ) * η θ₁) +
      ((D / 2 : ℝ) : ℂ) * deriv (deriv η) θ := by rfl

/-- Pointwise evaluation of `linearizedFPOp`. -/
@[simp] theorem linearizedFPOp_apply (c D φ : ℝ) (η : ℝ → ℂ) (θ : ℝ) :
    linearizedFPOp c D φ η θ =
      -(c / π : ℂ) * (∫ θ₁ in (0 : ℝ)..(2 * π), (Real.cos (θ₁ - θ + φ) : ℂ) * η θ₁) +
        ((D / 2 : ℝ) : ℂ) * deriv (deriv η) θ := by rfl

private theorem integral_sin_sub_add_two_pi (t φ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.sin (θ - t + φ) = 0 := by
  rw [show (fun θ ↦ Real.sin (θ - t + φ)) = fun θ ↦ Real.sin (θ + (φ - t)) by ext; ring_nf,
    intervalIntegral.integral_comp_add_right Real.sin (φ - t), integral_sin,
    show 2 * π + (φ - t) = (0 + (φ - t)) + 2 * π by ring, Real.cos_add_two_pi, sub_self]

private theorem effectiveDrift_uniform_add_mul (c φ ε : ℝ) {η : ℝ → ℝ}
    (hη : Continuous η) (t : ℝ) :
    effectiveDrift c φ (fun s ↦ (2 * π)⁻¹ + ε * η s) t = ε * effectiveDrift c φ η t := by
  rw [effectiveDrift_apply, effectiveDrift_apply, show (fun θ ↦ 2 * c * Real.sin (θ - t + φ) *
      ((2 * π)⁻¹ + ε * η θ)) = fun θ ↦ 2 * c * (2 * π)⁻¹ * Real.sin (θ - t + φ) + ε *
      (2 * c * Real.sin (θ - t + φ) * η θ) by ext; ring, intervalIntegral.integral_add
      (ci (by fun_prop)) (ci (by fun_prop)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_sub_add_two_pi]; ring

private theorem hasDerivAt_effectiveDrift (c φ : ℝ) {η : ℝ → ℝ} (hη : Continuous η) (θ : ℝ) :
    HasDerivAt (effectiveDrift c φ η)
      (2 * c * ∫ θ₁ in (0 : ℝ)..(2 * π), Real.cos (θ₁ - θ + φ) * η θ₁) θ := by
  let A := alpha1Phi φ η; let B := alpha2Phi φ η
  rw [show effectiveDrift c φ η = fun t ↦ -2 * c * (Real.cos t * B - Real.sin t * A) by
    ext t; simp only [effectiveDrift_apply, A, B, alpha1Phi_apply, alpha2Phi_apply]
    rw [show (fun θ₁ ↦ 2 * c * Real.sin (θ₁ - t + φ) * η θ₁) = fun θ₁ ↦ (2 * c * Real.cos t) *
        (Real.sin (θ₁ + φ) * η θ₁) - (2 * c * Real.sin t) * (Real.cos (θ₁ + φ) * η θ₁) by
        ext θ₁; rw [show θ₁ - t + φ = (θ₁ + φ) - t by ring, Real.sin_sub]; ring,
      intervalIntegral.integral_sub (ci (by fun_prop)) (ci (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring]
  convert (((Real.hasDerivAt_cos θ).mul_const B).fun_sub
    ((Real.hasDerivAt_sin θ).mul_const A)).const_mul (-2 * c) using 1
  simp only [A, B, alpha1Phi_apply, alpha2Phi_apply]
  rw [show (fun θ₁ ↦ Real.cos (θ₁ - θ + φ) * η θ₁) = fun θ₁ ↦ Real.cos θ *
      (Real.cos (θ₁ + φ) * η θ₁) + Real.sin θ * (Real.sin (θ₁ + φ) * η θ₁) by
      ext θ₁; rw [show θ₁ - θ + φ = (θ₁ + φ) - θ by ring, Real.cos_sub]; ring,
    intervalIntegral.integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring

private theorem linearizedFPOp_ofReal_re (c D φ : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (θ : ℝ) :
    (linearizedFPOp c D φ (fun t ↦ (η t : ℂ)) θ).re =
      -(c / π) * (∫ θ₁ in (0 : ℝ)..(2 * π), Real.cos (θ₁ - θ + φ) * η θ₁) +
        (D / 2) * deriv (deriv η) θ := by
  have hd1 : deriv (fun t : ℝ ↦ (η t : ℂ)) = fun t ↦ ((deriv η t : ℝ) : ℂ) := by
    ext t; exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hη.differentiable (by decide) t).hasDerivAt)).deriv
  have hd2 : deriv (deriv (fun t : ℝ ↦ (η t : ℂ))) θ = ((deriv (deriv η) θ : ℝ) : ℂ) := by
    rw [hd1]; exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ
      (hη.differentiable_deriv_two θ).hasDerivAt).deriv
  rw [linearizedFPOp_apply, hd2, show (∫ θ₁ in (0 : ℝ)..(2 * π), (Real.cos (θ₁ - θ + φ) : ℂ) *
      (η θ₁ : ℂ)) = ((∫ θ₁ in (0 : ℝ)..(2 * π), Real.cos (θ₁ - θ + φ) * η θ₁ : ℝ) : ℂ) by
    simp_rw [← Complex.ofReal_mul]; exact intervalIntegral.integral_ofReal, ← Complex.ofReal_div]
  simp

/-- The uniform ring density `(2π)⁻¹` is a stationary zero of `ringFPOperator`. -/
theorem ringFPOperator_uniform (c D φ θ : ℝ) :
    ringFPOperator c D φ (fun _ : ℝ ↦ (2 * π)⁻¹) θ = 0 := by
  rw [ringFPOperator_apply, show effectiveDrift c φ (fun _ : ℝ ↦ (2 * π)⁻¹) = fun _ ↦ 0 from by
    ext t; simpa using effectiveDrift_uniform_add_mul c φ 0 continuous_const (η := fun _ ↦ 0) t]
  simp

/-- Linearization of `ringFPOperator` around `(2π)⁻¹` along `(2π)⁻¹ + ε η`. -/
theorem linearization_around_uniform (c D φ : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (θ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ ringFPOperator c D φ (fun t ↦ (2 * π)⁻¹ + ε * η t) θ)
      (linearizedFPOp c D φ (fun t ↦ (η t : ℂ)) θ).re 0 := by
  have hη1 := hη.differentiable (by decide)
  have hF := hasDerivAt_effectiveDrift c φ hη.continuous θ
  let Q : ℝ := deriv (fun t ↦ effectiveDrift c φ η t * η t) θ
  have hring : ∀ ε : ℝ, ringFPOperator c D φ (fun t ↦ (2 * π)⁻¹ + ε * η t) θ =
      ε * (-(c / π) * (∫ θ₁ in (0 : ℝ)..(2 * π), Real.cos (θ₁ - θ + φ) * η θ₁) +
        (D / 2) * deriv (deriv η) θ) - ε ^ 2 * Q := fun ε ↦ by
    have hd1 : deriv (fun t ↦ (ε * (2 * π)⁻¹) * effectiveDrift c φ η t +
        ε ^ 2 * (effectiveDrift c φ η t * η t)) θ = (ε * (2 * π)⁻¹) *
        (2 * c * ∫ θ₁ in (0 : ℝ)..(2 * π), Real.cos (θ₁ - θ + φ) * η θ₁) + ε ^ 2 * Q :=
      ((hF.const_mul (ε * (2 * π)⁻¹)).fun_add
        ((hF.differentiableAt.mul (hη1 θ)).hasDerivAt.const_mul (ε ^ 2))).deriv
    rw [ringFPOperator_apply, show (fun t ↦ effectiveDrift c φ (fun s ↦ (2 * π)⁻¹ + ε * η s) t *
        ((2 * π)⁻¹ + ε * η t)) = fun t ↦ (ε * (2 * π)⁻¹) * effectiveDrift c φ η t +
          ε ^ 2 * (effectiveDrift c φ η t * η t) by
      ext t; rw [effectiveDrift_uniform_add_mul c φ ε hη.continuous t]; ring, hd1,
      show deriv (fun t ↦ (2 * π)⁻¹ + ε * η t) = fun t ↦ ε * deriv η t by
        ext t; exact (((hη1 t).hasDerivAt.const_mul ε).const_add (2 * π)⁻¹).deriv,
      deriv_const_mul _ (hη.differentiable_deriv_two θ)]
    field_simp [Real.pi_ne_zero]; ring
  rw [funext hring, linearizedFPOp_ofReal_re c D φ hη θ]
  simpa using
    ((hasDerivAt_id (0 : ℝ)).mul_const _).fun_sub ((hasDerivAt_pow 2 (0 : ℝ)).mul_const Q)

/-- Characterization of when `(2π)⁻¹ + ε η` (`ε ≠ 0`) is a valid `IsRingDensity`. -/
theorem isRingDensity_uniform_perturb_iff {η : ℝ → ℝ} (hη : Continuous η) {ε : ℝ}
    (hε : ε ≠ 0) : IsRingDensity (fun θ ↦ (2 * π)⁻¹ + ε * η θ) ↔ Function.Periodic η (2 * π) ∧
      (∀ θ, -(2 * π)⁻¹ < ε * η θ) ∧ ∫ θ in (0 : ℝ)..(2 * π), η θ = 0 := by
  rw [isRingDensity_iff]
  refine and_congr ⟨fun h θ ↦ mul_left_cancel₀ hε (add_left_cancel (h θ)),
    fun h θ ↦ by simp [h θ]⟩ (and_congr (forall_congr' fun _ ↦
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩) ?_)
  rw [intervalIntegral.integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_inv_cancel₀ Real.two_pi_pos.ne', intervalIntegral.integral_const_mul]
  exact ⟨fun h ↦ mul_left_cancel₀ hε (by linarith), fun h ↦ by rw [h]; ring⟩

/-! ### Exact Fourier mode decoupling and higher-mode orthogonality -/

private theorem integral_cexp_int_mul_I (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * (n : ℂ) * θ) =
      if n = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hn
  · subst hn; simp [Complex.real_smul]
  · rw [show (fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * θ)) = fun θ : ℝ ↦
      Complex.exp ((Complex.I * (n : ℂ)) * (θ : ℂ)) by ext; ring_nf,
      integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)),
      show (Complex.I * (n : ℂ)) * ((2 * π : ℝ) : ℂ) = (n : ℂ) * (2 * (π : ℂ) * Complex.I)
        by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, sub_self, zero_div]

/-- Interaction kernel Fourier integral: `∫_0^{2π} cos(θ₁ - θ + φ) e^{i k θ₁} dθ₁`. -/
theorem integral_cos_mul_cexp (k : ℤ) (θ φ : ℝ) :
    ∫ θ₁ in (0 : ℝ)..(2 * π),
        (Real.cos (θ₁ - θ + φ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * θ₁) =
      if k = 1 then (π : ℂ) * Complex.exp (Complex.I * (θ - φ))
      else if k = -1 then (π : ℂ) * Complex.exp (-Complex.I * (θ - φ)) else 0 := by
  rw [show (fun θ₁ : ℝ ↦ (Real.cos (θ₁ - θ + φ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * θ₁)) =
      fun θ₁ : ℝ ↦ (Complex.exp (Complex.I * (φ - θ)) / 2) *
          Complex.exp (Complex.I * ((k + 1 : ℤ) : ℂ) * θ₁) +
        (Complex.exp (-Complex.I * (φ - θ)) / 2) *
          Complex.exp (Complex.I * ((k - 1 : ℤ) : ℂ) * θ₁) by
      ext θ₁; have hc : (Real.cos (θ₁ - θ + φ) : ℂ) = (Complex.exp (Complex.I * (θ₁ - θ + φ)) +
          Complex.exp (-Complex.I * (θ₁ - θ + φ))) / 2 := by
        rw [Complex.ofReal_cos, Complex.cos]; push_cast; ring_nf
      rw [hc, add_div, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
        show Complex.exp (Complex.I * (θ₁ - θ + φ)) * Complex.exp (Complex.I * (k : ℂ) * θ₁) =
          Complex.exp (Complex.I * (φ - θ)) * Complex.exp (Complex.I * ((k + 1 : ℤ) : ℂ) * θ₁) by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring,
        show Complex.exp (-Complex.I * (θ₁ - θ + φ)) * Complex.exp (Complex.I * (k : ℂ) * θ₁) =
          Complex.exp (-Complex.I * (φ - θ)) * Complex.exp (Complex.I * ((k - 1 : ℤ) : ℂ) * θ₁) by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring]; ring,
    intervalIntegral.integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cexp_int_mul_I (k + 1), integral_cexp_int_mul_I (k - 1)]
  by_cases hk1 : k = 1
  · subst hk1; simp only [reduceIte, Int.reduceAdd, OfNat.ofNat_ne_zero, mul_zero, sub_self,
      zero_add]; rw [show -Complex.I * ((φ : ℂ) - θ) = Complex.I * ((θ : ℂ) - φ) by ring]; ring
  · by_cases hkm1 : k = -1
    · subst hkm1; simp only [hk1, reduceIte, show ((-1 : ℤ) + 1 = 0) by decide,
        show ((-1 : ℤ) - 1 ≠ 0) by decide, mul_zero, add_zero]
      rw [show Complex.I * ((φ : ℂ) - θ) = -Complex.I * ((θ : ℂ) - φ) by ring]; ring
    · simp [hk1, hkm1, show k + 1 ≠ 0 by omega, show k - 1 ≠ 0 by omega]

private theorem hasDerivAt_cexp_term (a : ℂ) (k : ℤ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * Complex.exp (Complex.I * (k : ℂ) * t))
      (a * (Complex.I * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * θ)) θ := by
  have hlin : HasDerivAt (fun z : ℂ ↦ Complex.I * (k : ℂ) * z) (Complex.I * (k : ℂ)) (θ : ℂ) :=
    by simpa using (hasDerivAt_id (θ : ℂ)).const_mul (Complex.I * (k : ℂ))
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (((Complex.hasDerivAt_exp _).comp (θ : ℂ) hlin).comp_ofReal).const_mul a

private theorem deriv_deriv_cexp_mul (k : ℤ) (θ : ℝ) :
    deriv (deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * t))) θ =
      -((k : ℂ) ^ 2) * Complex.exp (Complex.I * (k : ℂ) * θ) := by
  rw [show deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * t)) = fun t : ℝ ↦ Complex.I *
      (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * t) by
      ext t; simpa using (hasDerivAt_cexp_term 1 k t).deriv,
    (hasDerivAt_cexp_term (Complex.I * (k : ℂ)) k θ).deriv, show (Complex.I * (k : ℂ)) *
      (Complex.I * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * θ) = (Complex.I * Complex.I) *
      ((k : ℂ) ^ 2) * Complex.exp (Complex.I * (k : ℂ) * θ) by ring, Complex.I_mul_I]; ring

/-- Exact eigenvalue of `linearizedFPOp c D φ` on `e^{i k θ}`. -/
@[nolint defsWithUnderscore]
def modeEigenvalue (c D φ : ℝ) (k : ℤ) : ℂ :=
  if k = 1 then -(c : ℂ) * Complex.exp (-Complex.I * φ) - ((D / 2 : ℝ) : ℂ)
  else if k = -1 then -(c : ℂ) * Complex.exp (Complex.I * φ) - ((D / 2 : ℝ) : ℂ)
  else -(((D / 2 : ℝ) * (k : ℝ) ^ 2 : ℝ) : ℂ)

/-- Pointwise unfolding of `modeEigenvalue`. -/
theorem modeEigenvalue_def (c D φ : ℝ) (k : ℤ) :
    modeEigenvalue c D φ k =
      if k = 1 then -(c : ℂ) * Complex.exp (-Complex.I * φ) - ((D / 2 : ℝ) : ℂ)
      else if k = -1 then -(c : ℂ) * Complex.exp (Complex.I * φ) - ((D / 2 : ℝ) : ℂ)
      else -(((D / 2 : ℝ) * (k : ℝ) ^ 2 : ℝ) : ℂ) := by rfl

/-- Unfolding of `modeEigenvalue` at `k = 1`. -/
@[simp] theorem modeEigenvalue_one (c D φ : ℝ) :
    modeEigenvalue c D φ 1 = -(c : ℂ) * Complex.exp (-Complex.I * φ) - ((D / 2 : ℝ) : ℂ) := by
  simp [modeEigenvalue]

/-- Unfolding of `modeEigenvalue` at `k = -1`. -/
@[simp] theorem modeEigenvalue_neg_one (c D φ : ℝ) :
    modeEigenvalue c D φ (-1) = -(c : ℂ) * Complex.exp (Complex.I * φ) - ((D / 2 : ℝ) : ℂ) := by
  simp [modeEigenvalue]

/-- Unfolding of `modeEigenvalue` away from `±1`. -/
theorem modeEigenvalue_of_ne (c D φ : ℝ) {k : ℤ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    modeEigenvalue c D φ k = -(((D / 2 : ℝ) * (k : ℝ) ^ 2 : ℝ) : ℂ) := by
  simp [modeEigenvalue, hk1, hkm1]

private theorem linearizedFPOp_cexp_int (c D φ θ : ℝ) (k : ℤ) :
    linearizedFPOp c D φ (fun t ↦ Complex.exp (Complex.I * (k : ℂ) * t)) θ =
      modeEigenvalue c D φ k * Complex.exp (Complex.I * (k : ℂ) * θ) := by
  rw [linearizedFPOp_apply, integral_cos_mul_cexp k θ φ, deriv_deriv_cexp_mul k θ]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hk1 : k = 1
  · subst hk1; simp only [modeEigenvalue_one, reduceIte, Int.cast_one, one_pow, mul_one]
    rw [show Complex.exp (Complex.I * ((θ : ℂ) - φ)) = Complex.exp (-Complex.I * φ) *
      Complex.exp (Complex.I * θ) by rw [← Complex.exp_add]; ring_nf]; field_simp [hpi]; ring
  · by_cases hkm1 : k = -1
    · subst hkm1; simp only [modeEigenvalue_neg_one, show (-1 : ℤ) ≠ 1 by decide, reduceIte,
        Int.cast_neg, Int.cast_one, neg_sq, one_pow, mul_neg, mul_one]
      rw [show Complex.exp (-Complex.I * ((θ : ℂ) - φ)) = Complex.exp (Complex.I * φ) *
        Complex.exp (-Complex.I * θ) by rw [← Complex.exp_add]; ring_nf]; field_simp [hpi]; ring
    · simp only [modeEigenvalue_of_ne c D φ hk1 hkm1, hk1, hkm1, reduceIte]; push_cast; ring

/-- Eigenvalue action of `linearizedFPOp` on the fundamental Fourier mode `e^{iθ}`. -/
theorem linearizedFPOp_cexp_one (c D φ θ : ℝ) :
    linearizedFPOp c D φ (fun t ↦ Complex.exp (Complex.I * t)) θ = (-(c : ℂ) *
      Complex.exp (-Complex.I * φ) - ((D / 2 : ℝ) : ℂ)) * Complex.exp (Complex.I * θ) := by
  simpa using linearizedFPOp_cexp_int c D φ θ 1

/-- Eigenvalue action of `linearizedFPOp` on the conjugate fundamental mode `e^{-iθ}`. -/
theorem linearizedFPOp_cexp_neg_one (c D φ θ : ℝ) :
    linearizedFPOp c D φ (fun t ↦ Complex.exp (-Complex.I * t)) θ = (-(c : ℂ) *
      Complex.exp (Complex.I * φ) - ((D / 2 : ℝ) : ℂ)) * Complex.exp (-Complex.I * θ) := by
  simpa [mul_comm] using linearizedFPOp_cexp_int c D φ θ (-1)

/-- Vanishing of the linearized interaction integral on all modes `k ≠ ±1`. -/
theorem integral_cos_mul_cexp_of_ne (φ θ : ℝ) {k : ℤ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    ∫ θ₁ in (0 : ℝ)..(2 * π), (Real.cos (θ₁ - θ + φ) : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * θ₁) = 0 := by rw [integral_cos_mul_cexp]; simp [hk1, hkm1]

/-- Eigenvalue action of `linearizedFPOp` on every mode `k ≠ ±1`. -/
theorem linearizedFPOp_cexp_other (c D φ θ : ℝ) {k : ℤ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    linearizedFPOp c D φ (fun t ↦ Complex.exp (Complex.I * (k : ℂ) * t)) θ =
      -(((D / 2 : ℝ) * (k : ℝ) ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * θ) := by
  rw [linearizedFPOp_cexp_int, modeEigenvalue_of_ne c D φ hk1 hkm1]

/-- Orthogonality to `cos` and `sin` on `[0, 2π]` yields orthogonality to `cos(· - θ + φ)`. -/
theorem integral_cos_mul_of_orthog_trig {η : ℝ → ℂ} (hη : Continuous η)
    (hcos : ∫ θ₁ in (0 : ℝ)..(2 * π), (Real.cos θ₁ : ℂ) * η θ₁ = 0)
    (hsin : ∫ θ₁ in (0 : ℝ)..(2 * π), (Real.sin θ₁ : ℂ) * η θ₁ = 0) (θ φ : ℝ) :
    ∫ θ₁ in (0 : ℝ)..(2 * π), (Real.cos (θ₁ - θ + φ) : ℂ) * η θ₁ = 0 := by
  rw [show (fun θ₁ : ℝ ↦ (Real.cos (θ₁ - θ + φ) : ℂ) * η θ₁) = fun θ₁ : ℝ ↦
      (Real.cos (φ - θ) : ℂ) * ((Real.cos θ₁ : ℂ) * η θ₁) -
        (Real.sin (φ - θ) : ℂ) * ((Real.sin θ₁ : ℂ) * η θ₁) by
      ext θ₁; rw [show θ₁ - θ + φ = (φ - θ) + θ₁ by ring, Real.cos_add]; push_cast; ring,
    intervalIntegral.integral_sub (ci (by fun_prop)) (ci (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos, hsin]; simp

/-- If `η` is continuous and orthogonal to `e^{±iθ}` on `[0, 2π]`, the convolution integral
vanishes and `linearizedFPOp` reduces to `(D / 2) η''`. -/
theorem linearizedFPOp_orthog_higher_modes (c D φ θ : ℝ) {η : ℝ → ℂ} (hη : Continuous η)
    (hp : ∫ θ₁ in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * θ₁) * η θ₁ = 0)
    (hm : ∫ θ₁ in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * θ₁) * η θ₁ = 0) :
    (∫ θ₁ in (0 : ℝ)..(2 * π), (Real.cos (θ₁ - θ + φ) : ℂ) * η θ₁ = 0) ∧
      linearizedFPOp c D φ η θ = ((D / 2 : ℝ) : ℂ) * deriv (deriv η) θ := by
  have horth : ∀ (a b : ℂ) (f : ℝ → ℂ), (∀ θ₁ : ℝ, f θ₁ = a * (Complex.exp (Complex.I * θ₁) *
      η θ₁) + b * (Complex.exp (-Complex.I * θ₁) * η θ₁)) → ∫ θ₁ in (0 : ℝ)..(2 * π), f θ₁ = 0 :=
    fun a b f hf ↦ by
      rw [funext hf, intervalIntegral.integral_add (ci (by fun_prop)) (ci (by fun_prop)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hp, hm]; simp
  have hcos := horth (1 / 2) (1 / 2) (fun θ₁ ↦ (Real.cos θ₁ : ℂ) * η θ₁) fun θ₁ ↦ by
    rw [Complex.ofReal_cos, Complex.cos]; ring_nf
  have hsin := horth (1 / (2 * Complex.I)) (-(1 / (2 * Complex.I)))
      (fun θ₁ ↦ (Real.sin θ₁ : ℂ) * η θ₁) fun θ₁ ↦ by
    rw [Complex.ofReal_sin, Complex.sin]; field_simp [Complex.I_ne_zero]
    ring_nf; rw [Complex.I_sq]; ring
  have hker := integral_cos_mul_of_orthog_trig hη hcos hsin θ φ
  exact ⟨hker, by rw [linearizedFPOp_apply, hker, mul_zero, zero_add]⟩

/-! ### Time-dependent mode solutions, Fourier-series PDE, and higher-mode decay -/

private theorem re_neg_ofReal_mul (r s : ℝ) : (-(r : ℂ) * (s : ℂ)).re = -(r * s) := by
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]; ring

private theorem norm_cexp_int_mul_I (k : ℤ) (θ : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * θ)‖ = 1 := by rw [Complex.norm_exp]; simp [Complex.mul_re]

private theorem hasDerivAt_cexp_const_mul (μ a₀ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a₀ * Complex.exp (μ * s)) (μ * (a₀ * Complex.exp (μ * t))) t := by
  have hlin : HasDerivAt (fun z : ℂ ↦ μ * z) μ (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul μ
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (((Complex.hasDerivAt_exp _).comp (t : ℂ) hlin).comp_ofReal).const_mul a₀

/-- Exponential time-evolution `d(t) = d₀ exp(λ₁ t)` solves `d'(t) = (-(c e^{-iφ} + D/2)) d`. -/
theorem firstModeAmplitude_solves_ode (c D φ : ℝ) (d₀ : ℂ) (t : ℝ) :
    let lam : ℂ := -(c : ℂ) * Complex.exp (-Complex.I * φ) - ((D / 2 : ℝ) : ℂ)
    let d : ℝ → ℂ := fun s ↦ d₀ * Complex.exp (lam * s)
    HasDerivAt d (lam * d t) t := by intro lam d; exact hasDerivAt_cexp_const_mul lam d₀ t

/-- Higher-mode amplitude `a(t) = a₀ exp(-(D k² / 2) t)` solves `a' = -(D k² / 2) a` and decays
to `0` as `t → ∞` for `0 < D` and `2 ≤ |k|`. -/
theorem higherModeAmplitude_solves_ode_and_decays (D : ℝ) (k : ℤ) (a₀ : ℂ) :
    let mu : ℂ := -(((D / 2 : ℝ) * (k : ℝ) ^ 2 : ℝ) : ℂ)
    let a : ℝ → ℂ := fun s ↦ a₀ * Complex.exp (mu * s)
    (∀ t : ℝ, HasDerivAt a (mu * a t) t) ∧
      (0 < D → 2 ≤ |k| → Tendsto (fun t : ℝ ↦ ‖a t‖) atTop (𝓝 0)) := by
  intro mu a; refine ⟨fun t ↦ hasDerivAt_cexp_const_mul mu a₀ t, fun hD hk ↦ ?_⟩
  rw [show (fun t : ℝ ↦ ‖a t‖) = fun t : ℝ ↦ ‖a₀‖ * Real.exp (-((D / 2) * (k : ℝ) ^ 2) * t)
    from by ext t; rw [norm_mul, Complex.norm_exp, re_neg_ofReal_mul, neg_mul]]
  have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk
    nlinarith [sq_abs (k : ℝ)]
  simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
    (neg_lt_zero.mpr (by positivity : 0 < (D / 2) * (k : ℝ) ^ 2)) tendsto_id)).const_mul ‖a₀‖

private theorem deriv_fourierSeries {c : ℤ → ℂ} (hc0 : Summable fun k : ℤ ↦ ‖c k‖)
    (hc1 : Summable fun k : ℤ ↦ |(k : ℝ)| * ‖c k‖) :
    deriv (fun ϑ : ℝ ↦ ∑' k : ℤ, c k * Complex.exp (Complex.I * (k : ℂ) * (ϑ : ℂ))) =
      fun ϑ : ℝ ↦ ∑' k : ℤ, c k * (Complex.I * (k : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (ϑ : ℂ)) := by
  ext ϑ; exact (hasDerivAt_tsum hc1 (y₀ := (0 : ℝ))
    (g := fun k (s : ℝ) ↦ c k * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)))
    (g' := fun k (s : ℝ) ↦ c k * (Complex.I * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * s))
    (fun k s ↦ hasDerivAt_cexp_term (c k) k s) (fun k s ↦ by rw [norm_mul, norm_mul,
      norm_cexp_int_mul_I, mul_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
      mul_comm]) (Summable.of_norm_bounded hc0 fun k ↦ by
      rw [norm_mul, norm_cexp_int_mul_I, mul_one]) ϑ).deriv

private theorem secondDeriv_fourierSeries {b : ℤ → ℂ} (hb0 : Summable fun k : ℤ ↦ ‖b k‖)
    (hb1 : Summable fun k : ℤ ↦ |(k : ℝ)| * ‖b k‖)
    (hb2 : Summable fun k : ℤ ↦ (k : ℝ) ^ 2 * ‖b k‖) :
    deriv (deriv (fun ϑ : ℝ ↦ ∑' k : ℤ, b k * Complex.exp (Complex.I * (k : ℂ) * (ϑ : ℂ)))) =
      fun ϑ : ℝ ↦ ∑' k : ℤ, b k * -((k : ℂ) ^ 2) *
        Complex.exp (Complex.I * (k : ℂ) * (ϑ : ℂ)) := by
  rw [deriv_fourierSeries hb0 hb1, deriv_fourierSeries (c := fun k ↦ b k * (Complex.I * (k : ℂ)))
    (by simpa [norm_mul, Complex.norm_I, Complex.norm_intCast, mul_comm] using hb1)
    (by convert hb2 using 1; ext k; rw [norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast, ← sq_abs (k : ℝ)]; ring)]
  ext ϑ; refine tsum_congr fun k ↦ ?_
  rw [show b k * (Complex.I * (k : ℂ)) * (Complex.I * (k : ℂ)) =
    b k * ((Complex.I * Complex.I) * (k : ℂ) ^ 2) by ring, Complex.I_mul_I]; ring

private theorem integral_cos_mul_tsum {b : ℤ → ℂ} (hb0 : Summable fun k : ℤ ↦ ‖b k‖)
    (θ φ : ℝ) : (∫ θ₁ in (0 : ℝ)..(2 * π), (Real.cos (θ₁ - θ + φ) : ℂ) *
        ∑' k : ℤ, b k * Complex.exp (Complex.I * (k : ℂ) * θ₁)) = ∑' k : ℤ, b k *
      ∫ θ₁ in (0 : ℝ)..(2 * π), (Real.cos (θ₁ - θ + φ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * θ₁) := by
  have hint : ∀ k : ℤ, IntegrableOn (fun θ₁ ↦ (Real.cos (θ₁ - θ + φ) : ℂ) *
      (b k * Complex.exp (Complex.I * (k : ℂ) * θ₁))) (Ioc 0 (2 * π)) volume :=
    fun k ↦ (ci (by fun_prop)).1
  rw [show (fun θ₁ : ℝ ↦ (Real.cos (θ₁ - θ + φ) : ℂ) * ∑' k : ℤ, b k * Complex.exp (Complex.I *
      (k : ℂ) * θ₁)) = fun θ₁ ↦ ∑' k : ℤ, (Real.cos (θ₁ - θ + φ) : ℂ) *
      (b k * Complex.exp (Complex.I * (k : ℂ) * θ₁)) by ext; exact tsum_mul_left.symm,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    (MeasureTheory.integral_tsum_of_summable_integral_norm hint <|
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ (setIntegral_mono_on (hint k).norm
          (continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
          fun θ₁ _ ↦ by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_int_mul_I,
              mul_one]
            exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans_eq
          (by simp [Real.volume_real_Ioc_of_le Real.two_pi_pos.le]))
        (hb0.const_smul (2 * π))).symm]
  refine tsum_congr fun k ↦ ?_
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le, ← intervalIntegral.integral_const_mul]
  congr 1; ext θ₁; ring

/-- Action of `linearizedFPOp` on a Fourier series with `∑' k : ℤ, (1 + k²) ‖b k‖ < ∞`. -/
theorem linearizedFPOp_fourierSeries (c D φ θ : ℝ) {b : ℤ → ℂ}
    (hb : Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) * ‖b k‖)) :
    linearizedFPOp c D φ (fun ϑ ↦ ∑' k : ℤ, b k * Complex.exp (Complex.I * (k : ℂ) * ϑ)) θ =
      ∑' k : ℤ, modeEigenvalue c D φ k * b k * Complex.exp (Complex.I * (k : ℂ) * θ) := by
  have hb0 : Summable (fun k : ℤ ↦ ‖b k‖) := hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [sq_nonneg (k : ℝ)])
  have hb1 : Summable (fun k : ℤ ↦ |(k : ℝ)| * ‖b k‖) := hb.of_nonneg_of_le
    (fun _ ↦ by positivity) fun k ↦ mul_le_mul_of_nonneg_right
      (by nlinarith [sq_abs (k : ℝ), abs_nonneg (k : ℝ)]) (norm_nonneg _)
  have hb2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * ‖b k‖) := hb.of_nonneg_of_le
    (fun _ ↦ by positivity) fun k ↦ mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have ht1 : Summable fun k : ℤ ↦ -(c / π : ℂ) * (b k * ∫ θ₁ in (0 : ℝ)..(2 * π),
      (Real.cos (θ₁ - θ + φ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * θ₁)) := by
    convert ((hasSum_ite_eq (1 : ℤ) (-(c / π : ℂ) * (b 1 * ((π : ℂ) * Complex.exp (Complex.I *
        (θ - φ)))))).summable).add (hasSum_ite_eq (-1 : ℤ) (-(c / π : ℂ) * (b (-1) *
        ((π : ℂ) * Complex.exp (-Complex.I * (θ - φ)))))).summable using 1
    ext k; rw [integral_cos_mul_cexp k θ φ]
    by_cases hk1 : k = 1 <;> by_cases hkm1 : k = -1 <;> simp [hk1, hkm1]
  have ht2 : Summable fun k : ℤ ↦ ((D / 2 : ℝ) : ℂ) * (b k * -((k : ℂ) ^ 2) *
      Complex.exp (Complex.I * (k : ℂ) * θ)) := (Summable.of_norm_bounded hb2 fun k ↦ by
    rw [norm_mul, norm_mul, norm_cexp_int_mul_I, mul_one, norm_neg, norm_pow,
      Complex.norm_intCast, sq_abs, mul_comm]).const_smul ((D / 2 : ℝ) : ℂ)
  rw [linearizedFPOp_apply, integral_cos_mul_tsum hb0, secondDeriv_fourierSeries hb0 hb1 hb2,
    ← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add ht1 ht2]
  refine tsum_congr fun k ↦ ?_
  have hk := linearizedFPOp_cexp_int c D φ θ k
  rw [linearizedFPOp_apply, deriv_deriv_cexp_mul k θ] at hk
  calc -(c / π : ℂ) * (b k * ∫ θ₁ in (0 : ℝ)..(2 * π), (Real.cos (θ₁ - θ + φ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * θ₁)) + ((D / 2 : ℝ) : ℂ) * (b k * -((k : ℂ) ^ 2) *
          Complex.exp (Complex.I * (k : ℂ) * θ)) = b k * (-(c / π : ℂ) * (∫ θ₁ in (0 : ℝ)..(2 * π),
          (Real.cos (θ₁ - θ + φ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * θ₁)) +
          ((D / 2 : ℝ) : ℂ) * (-((k : ℂ) ^ 2) * Complex.exp (Complex.I * (k : ℂ) * θ))) := by ring
    _ = modeEigenvalue c D φ k * b k * Complex.exp (Complex.I * (k : ℂ) * θ) := by rw [hk]; ring

private lemma summable_ite_two (c1 c2 : ℝ) {f : ℤ → ℝ} (hf : Summable f) :
    Summable (fun k : ℤ ↦ if k = 1 then c1 else if k = -1 then c2 else f k) := by
  convert hf.add (((hasSum_ite_eq (1 : ℤ) (c1 - f 1)).summable).add
    (hasSum_ite_eq (-1 : ℤ) (c2 - f (-1))).summable) using 1
  ext k; by_cases hk1 : k = 1 <;> by_cases hkm1 : k = -1 <;> simp [hk1, hkm1]

/-- A Fourier series `η(t, θ) = ∑' k : ℤ, a₀(k) exp(λ_k t) exp(i k θ)` with
`∑' k : ℤ, (1 + k²) ‖a₀ k‖ < ∞` solves `∂_t η(t, θ) = linearizedFPOp c D φ (η t) θ`. -/
theorem linearizedFP_fourierSeries_solves_pde (c : ℝ) {D : ℝ} (hD : 0 ≤ D) (φ : ℝ)
    {a₀ : ℤ → ℂ} (ha₀ : Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) * ‖a₀ k‖))
    {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    let a : ℤ → ℝ → ℂ := fun k s ↦ a₀ k * Complex.exp (modeEigenvalue c D φ k * s)
    let η : ℝ → ℝ → ℂ := fun s ϑ ↦ ∑' k : ℤ, a k s * Complex.exp (Complex.I * (k : ℂ) * ϑ)
    HasDerivAt (fun s : ℝ ↦ η s θ) (linearizedFPOp c D φ (η t) θ) t := by
  intro a η
  have hmode_le : ∀ k : ℤ, k ≠ 1 → k ≠ -1 → ∀ s : ℝ, 0 ≤ s →
      ‖Complex.exp (modeEigenvalue c D φ k * s)‖ ≤ 1 := fun k hk1 hkm1 s hs ↦ by
    rw [modeEigenvalue_of_ne c D φ hk1 hkm1, Complex.norm_exp, re_neg_ofReal_mul]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hbt : Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) * ‖a k t‖) :=
    (summable_ite_two (2 * ‖a 1 t‖) (2 * ‖a (-1) t‖) ha₀).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ by
      by_cases hk1 : k = 1; · subst hk1; norm_num
      by_cases hkm1 : k = -1; · subst hkm1; norm_num
      simp only [hk1, hkm1, reduceIte]
      have hm := mul_le_of_le_one_right (norm_nonneg (a₀ k)) (hmode_le k hk1 hkm1 t ht.le)
      exact mul_le_mul_of_nonneg_left (by simpa [a, norm_mul] using hm) (by positivity)
  rw [linearizedFPOp_fourierSeries c D φ θ hbt]
  let C : ℤ → ℝ := fun j ↦
    ‖a₀ j‖ * ‖modeEigenvalue c D φ j‖ * Real.exp (‖modeEigenvalue c D φ j‖ * (t + 1))
  let u : ℤ → ℝ := fun k ↦
    if k = 1 then C 1 else if k = -1 then C (-1) else ((D / 2) * (k : ℝ) ^ 2) * ‖a₀ k‖
  have hu : Summable u := summable_ite_two (C 1) (C (-1)) ((ha₀.const_smul (D / 2)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun k ↦ by
      simp only [smul_eq_mul]; nlinarith [norm_nonneg (a₀ k), sq_nonneg (k : ℝ)])
  have hg0 : Summable (fun k : ℤ ↦ a k t * Complex.exp (Complex.I * (k : ℂ) * θ)) :=
    Summable.of_norm_bounded (hbt.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦
      le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [sq_nonneg (k : ℝ)])) fun k ↦ by
      rw [norm_mul, norm_cexp_int_mul_I, mul_one]
  refine hasDerivAt_tsum_of_isPreconnected (y₀ := t) hu
    (isOpen_Ioo (a := (0 : ℝ)) (b := t + 1)) isPreconnected_Ioo
    (g := fun k s ↦ a k s * Complex.exp (Complex.I * (k : ℂ) * θ))
    (g' := fun k s ↦ modeEigenvalue c D φ k * a k s * Complex.exp (Complex.I * (k : ℂ) * θ))
    (fun k s _ ↦ ?_) (fun k s hs ↦ ?_) ⟨ht, by linarith⟩ hg0 ⟨ht, by linarith⟩
  · simpa [a, mul_assoc, mul_left_comm, mul_comm] using
      (hasDerivAt_cexp_const_mul (modeEigenvalue c D φ k) (a₀ k) s).mul_const
        (Complex.exp (Complex.I * (k : ℂ) * θ))
  · simp only [a, norm_mul, norm_cexp_int_mul_I, mul_one]
    have hexp : ∀ j : ℤ, ‖a₀ j‖ * ‖modeEigenvalue c D φ j‖ *
        ‖Complex.exp (modeEigenvalue c D φ j * s)‖ ≤ C j := fun j ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      rw [show (modeEigenvalue c D φ j * (s : ℂ)).re = (modeEigenvalue c D φ j).re * s by simp]
      exact (mul_le_mul_of_nonneg_right (Complex.re_le_norm _) hs.1.le).trans
        (mul_le_mul_of_nonneg_left hs.2.le (norm_nonneg _))
    by_cases hk1 : k = 1; · subst hk1; simpa [u, mul_assoc, mul_left_comm, mul_comm] using hexp 1
    by_cases hkm1 : k = -1
    · subst hkm1; simp only [u, hk1, reduceIte]
      simpa [mul_assoc, mul_left_comm, mul_comm] using hexp (-1)
    have hml := hmode_le k hk1 hkm1 s hs.1.le
    rw [modeEigenvalue_of_ne c D φ hk1 hkm1] at hml ⊢
    simp only [u, hk1, hkm1, reduceIte]
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hml (norm_nonneg (a₀ k)))
      (by positivity : 0 ≤ D / 2 * (k : ℝ) ^ 2)

/-- When `a₀ 0 = a₀ 1 = a₀ (-1) = 0`, `η^⊥(t, θ)` decays exponentially to `0` for `0 < D`. -/
theorem linearizedFP_higherModes_decay (c : ℝ) {D : ℝ} (hD : 0 < D) (φ : ℝ)
    {a₀ : ℤ → ℂ} (ha₀ : Summable (fun k : ℤ ↦ ‖a₀ k‖))
    (h0 : a₀ 0 = 0) (h1 : a₀ 1 = 0) (hm1 : a₀ (-1) = 0) (θ : ℝ) :
    let a : ℤ → ℝ → ℂ := fun k s ↦ a₀ k * Complex.exp (modeEigenvalue c D φ k * s)
    let η : ℝ → ℝ → ℂ := fun s ϑ ↦ ∑' k : ℤ, a k s * Complex.exp (Complex.I * (k : ℂ) * ϑ)
    Tendsto (fun t : ℝ ↦ ‖η t θ‖) atTop (𝓝 0) := by
  intro a η
  have hbd : ∀ t : ℝ, 0 ≤ t →
      ‖η t θ‖ ≤ (∑' k : ℤ, ‖a₀ k‖) * Real.exp (-(2 * D) * t) := fun t ht ↦ by
    have hterm : ∀ k : ℤ, ‖a k t * Complex.exp (Complex.I * (k : ℂ) * θ)‖ ≤
        ‖a₀ k‖ * Real.exp (-(2 * D) * t) := fun k ↦ by
      by_cases hk0 : k = 0; · simp [a, hk0, h0]
      by_cases hk1 : k = 1; · simp [a, hk1, h1]
      by_cases hkm1 : k = -1; · simp [a, hkm1, hm1]
      have hk4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have h4 : (4 : ℤ) ≤ k ^ 2 := by
          rcases (by omega : (2 : ℤ) ≤ k ∨ k ≤ -2) with h | h <;> nlinarith
        exact_mod_cast h4
      have hexp_le : ‖Complex.exp (modeEigenvalue c D φ k * t)‖ ≤ Real.exp (-(2 * D) * t) := by
        rw [modeEigenvalue_of_ne c D φ hk1 hkm1, Complex.norm_exp, re_neg_ofReal_mul]
        exact Real.exp_le_exp.mpr
          (by linarith [mul_le_mul_of_nonneg_right hk4 (mul_nonneg hD.le ht)])
      simpa [a, norm_mul, norm_cexp_int_mul_I] using
        mul_le_mul_of_nonneg_left hexp_le (norm_nonneg (a₀ k))
    have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (ha₀.mul_right _)
    exact (norm_tsum_le_tsum_norm hsn).trans
      ((hsn.tsum_le_tsum hterm (ha₀.mul_right _)).trans_eq tsum_mul_right)
  have hexp_lim :
      Tendsto (fun t : ℝ ↦ (∑' k : ℤ, ‖a₀ k‖) * Real.exp (-(2 * D) * t)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * D) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (show -(2 * D) < 0 by linarith) tendsto_id)
    simpa only [mul_zero] using h0.const_mul (∑' k : ℤ, ‖a₀ k‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hbd t ht

/-! ### Spectral stability criterion and phase-diagram boundary -/

/-- Real part of the fundamental-mode eigenvalue `-(c e^{-iφ} + D/2)`. -/
theorem stabilityEigenvalue_re (c D φ : ℝ) :
    (-(c : ℂ) * Complex.exp (-Complex.I * φ) - ((D / 2 : ℝ) : ℂ)).re =
      -c * Real.cos φ - D / 2 := by
  rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, mul_one]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
    Real.cos_neg]; ring

/-- Strict spectral stability criterion `Re(λ) < 0 ↔ (c / D) cos φ > -1 / 2` for `0 < D`. -/
theorem linearStability_strict_iff (c : ℝ) {D : ℝ} (hD : 0 < D) (φ : ℝ) :
    (-(c : ℂ) * Complex.exp (-Complex.I * φ) - ((D / 2 : ℝ) : ℂ)).re < 0 ↔
      (c / D) * Real.cos φ > -1 / 2 := by
  rw [stabilityEigenvalue_re, gt_iff_lt, div_mul_eq_mul_div, lt_div_iff₀ hD]
  constructor <;> intro <;> linarith

/-- Non-strict spectral stability criterion `Re(λ) ≤ 0 ↔ (c / D) cos φ ≥ -1 / 2` for `0 < D`. -/
theorem linearStability_nonstrict_iff (c : ℝ) {D : ℝ} (hD : 0 < D) (φ : ℝ) :
    (-(c : ℂ) * Complex.exp (-Complex.I * φ) - ((D / 2 : ℝ) : ℂ)).re ≤ 0 ↔
      (c / D) * Real.cos φ ≥ -1 / 2 := by
  rw [stabilityEigenvalue_re, ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hD]
  constructor <;> intro <;> linarith

/-- Boundary witness: at `c = 1 / 2`, `D = 1`, `φ = π`, `(c / D) cos φ = -1 / 2` while
`Re(λ) = 0`, refuting strict `< 0` on the boundary. -/
theorem linearStability_boundary_counterexample : let c : ℝ := 1 / 2; let D : ℝ := 1
    let φ : ℝ := π; 0 < c ∧ 0 < D ∧ (c / D) * Real.cos φ ≥ -1 / 2 ∧
      ¬ (-(c : ℂ) * Complex.exp (-Complex.I * φ) - ((D / 2 : ℝ) : ℂ)).re < 0 := by
  intro c D φ; refine ⟨by norm_num, by norm_num, by norm_num [c, D, φ, Real.cos_pi], ?_⟩
  rw [stabilityEigenvalue_re, Real.cos_pi]; norm_num [c, D]

/-- For `φ = 0` and `0 < c, 0 < D`, the uniform density is unconditionally strictly stable. -/
theorem linearStability_phi_zero {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    (-(c : ℂ) * Complex.exp (-Complex.I * (0 : ℝ)) - ((D / 2 : ℝ) : ℂ)).re < 0 := by
  rw [stabilityEigenvalue_re, Real.cos_zero]; linarith

/-- At `φ = π` with `0 < D`, non-strict stability holds iff `c / D ≤ 1 / 2`, and strict
stability holds iff `c / D < 1 / 2`. -/
theorem linearStability_phi_pi_iff (c : ℝ) {D : ℝ} (hD : 0 < D) :
    ((-(c : ℂ) * Complex.exp (-Complex.I * π) - ((D / 2 : ℝ) : ℂ)).re ≤ 0 ↔ c / D ≤ 1 / 2) ∧
      ((-(c : ℂ) * Complex.exp (-Complex.I * π) - ((D / 2 : ℝ) : ℂ)).re < 0 ↔ c / D < 1 / 2) := by
  rw [linearStability_nonstrict_iff c hD π, linearStability_strict_iff c hD π, Real.cos_pi]
  constructor <;> constructor <;> intro <;> linarith

end Papers.arxiv_2406_15561
