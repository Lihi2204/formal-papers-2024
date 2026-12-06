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

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import PaperLib.Probability.LargeDeviations.GartnerEllis
public import PaperLib.Probability.StochasticDifferentialEquation.EulerMaruyama
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2406_15561.Defs
public import Papers.arxiv_2406_15561.PerturbationTheory

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2406_15561.AdiabaticApproximation
import Papers.arxiv_2406_15561.FokkerPlanck
import Papers.arxiv_2406_15561.PhaseDiagram
import Papers.arxiv_2406_15561.VariationalEulerLagrange

/-!
# Small-Current Rate Expansion, Asymptotic Variance, Mean-Field XY Model, and Monte Carlo

Formalization of §3.2.5 (`:706–735`), §4.1–§4.2 (`:741–821`), Appendix C (`:1023–1064`), and
Appendix D (`:1066–1089`) of `arXiv:2406.15561v1`, under standard Lean axioms.

## Main declarations

* §3.2.5: `alpha3_uniform`, `alpha4_uniform`, `alpha5_uniform`, `pertG_uniform`,
  `pertGExact_uniform`, `c1Exact_uniform_trig`, `pertSolution_uniform`,
  `pertSolution_uniform_fixedPoint_eq_zero`, `level25RateRingFinal_small_omega_expansion`,
  `asymptoticVarianceC_uniform`, `pertGExact_odd_of_even_odd`,
  `pertSolution_pertGExact_odd_of_even`.
* §4.1–§4.2: `gibbsDensity_polar_eq_shift`, `effectiveDrift_shift`, `actionResidual1_shift`,
  `pertOp_shift`, `pertGExact_shift`, `pertG_shift`, `asymptoticVarianceC_shift`,
  `asymptoticVarianceC_gibbs_polar_invariant`, `asymptoticVarianceC_o2_circle`,
  `pertEqExact_rot_invariant`, `asymptoticVarianceC_pos`, `asymptoticVarianceC_le_brownian`,
  `asymptoticVarianceC_lt_brownian_of_nonconst`, `brownian_rate_le_smallOmegaRateC`,
  `brownian_rate_lt_smallOmegaRateC_of_nonconst`, `selfRepelling_variance_and_rate_eq_brownian`,
  `ensembleCurrent_law_of_total_prob`, `ensembleCurrent_ergodic_collapse`,
  `ensembleCurrent_conditioned_circle_collapse`.
* Appendix C: `hasDerivAt_xyHamiltonian`, `neg_deriv_xyHamiltonian_eq`,
  `erratum_xyGradient_factor_two`, `xyHamiltonian_eq_kuramotoOrderParam`,
  `xyHamiltonian_add_const`, `xyDrift_eq_kuramotoMeanField`, `measureDrift_empirical_eq_xySum`,
  `deanMeanFieldDrift`, `deanMeanFieldDrift_eq_effectiveDrift`, `deanMeanField_eq_ringFPOperator`.
* Appendix D: `discreteEmpOcc`, `discreteEmpOcc_def`, `isProbabilityMeasure_discreteEmpOcc`,
  `discreteEmpOcc_weights_sum_one`, `measureDrift_discreteEmpOcc_eq`,
  `eulerMaruyamaStep_eq_probabilityTheory`, `emNoise_hasLaw_standardNormal`, `emNoise_indepFun`,
  `paperDiscreteEmpOcc`, `paperDiscreteEmpOcc_def`, `paperDiscreteEmpOcc_succ`,
  `isProbabilityMeasure_paperDiscreteEmpOcc`, `measureDrift_paperDiscreteEmpOcc_eq`,
  `paperEulerMaruyamaStep`, `paperEulerMaruyamaStep_apply`, `paperEulerMaruyamaStep_eq_sum`.

## Source correspondence & errata

* `SIDRing_JPAResub.tex` (`arXiv:2406.15561v1`):
  §3.2.5 Eqs. (85)–(89) (`:706–735`), §4.1–§4.2 Eqs. (90)–(94) (`:741–821`),
  Appendix C Eqs. (117)–(122) (`:1023–1064`), Appendix D Eqs. (123)–(125) (`:1066–1089`).
* Erratum at Eq. (118) (`:1038`): `-dH_N / dθ_i` of the symmetric double sum
  `xyHamiltonian (-2 * c) π` equals `(4 * c / N) * ∑ j, sin (θ j - θ i)`, twice the literal
  `(2 * c / N) * ∑ j, sin (θ j - θ i)` written in `:1038` (`erratum_xyGradient_factor_two`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Finset Asymptotics ProbabilityTheory
open scoped Real Topology NNReal ENNReal

namespace Papers.arxiv_2406_15561

private lemma ci {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f volume a b := hf.intervalIntegrable a b

private lemma gibbsDensity_contDiff {n : WithTop ℕ∞} (c D φ α₁ α₂ : ℝ) :
    ContDiff ℝ n (gibbsDensity c D φ α₁ α₂) := by
  rw [gibbsDensity_def]
  have hcos : ContDiff ℝ n (fun θ : ℝ ↦ Real.cos (θ - φ)) :=
    Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)
  have hsin : ContDiff ℝ n (fun θ : ℝ ↦ Real.sin (θ - φ)) :=
    Real.contDiff_sin.comp (contDiff_id.sub contDiff_const)
  exact (Real.contDiff_exp.comp
    (contDiff_const.mul ((hcos.mul contDiff_const).add (hsin.mul contDiff_const)))).div_const _

private lemma integral_periodic_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) (s : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), f (θ - s) = ∫ θ in (0 : ℝ)..(2 * π), f θ := by
  have hf' : Function.Periodic (fun t ↦ f (t - s)) (2 * π) := fun t ↦ by
    dsimp only; rw [show t + 2 * π - s = t - s + 2 * π by ring, hf]
  have hc := (intervalIntegral.integral_comp_add_right (fun t ↦ f (t - s)) s
    (a := 0) (b := 2 * π)).symm
  rw [zero_add, add_comm (2 * π) s] at hc
  have hs := (hf'.intervalIntegral_add_eq 0 s).trans hc
  simpa only [zero_add, add_sub_cancel_right] using hs

/-! ### Section 3.2.5: Uniform Moments, Perturbative Solution, and Small-`ω` Expansion -/

/-- Second-harmonic cosine moment of the uniform ring density: `α₃[(2π)⁻¹] = 1 / 2`. -/
theorem alpha3_uniform : alpha3 (fun _ : ℝ ↦ (2 * π)⁻¹) = 1 / 2 := by
  rw [alpha3_apply,
    show (fun θ : ℝ ↦ (2 * π)⁻¹ * Real.cos θ ^ 2) =
      fun θ ↦ (2 * π)⁻¹ * (fun t ↦ Real.cos t ^ 2) θ from rfl,
    intervalIntegral.integral_const_mul, ← Dynamics.phaseAverage_def,
    Dynamics.phaseAverage_sq_cos]

/-- Mixed second-harmonic moment of the uniform ring density: `α₄[(2π)⁻¹] = 0`. -/
theorem alpha4_uniform : alpha4 (fun _ : ℝ ↦ (2 * π)⁻¹) = 0 := by
  have hd : ∀ θ : ℝ, HasDerivAt (fun t ↦ Real.sin t ^ 2 / 2) (Real.cos θ * Real.sin θ) θ :=
    fun θ ↦ (((Real.hasDerivAt_sin θ).pow 2).div_const 2).congr_deriv (by ring)
  have hint : ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * Real.sin θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
      (ci (Real.continuous_cos.mul Real.continuous_sin) 0 (2 * π))]
    simp [Real.sin_two_pi, Real.sin_zero]
  rw [alpha4_apply,
    show (fun θ : ℝ ↦ (2 * π)⁻¹ * Real.cos θ * Real.sin θ) =
      fun θ ↦ (2 * π)⁻¹ * (Real.cos θ * Real.sin θ) from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul, hint, mul_zero]

/-- Second-harmonic sine moment of the uniform ring density: `α₅[(2π)⁻¹] = 1 / 2`. -/
theorem alpha5_uniform : alpha5 (fun _ : ℝ ↦ (2 * π)⁻¹) = 1 / 2 := by
  rw [alpha5_apply,
    show (fun θ : ℝ ↦ (2 * π)⁻¹ * Real.sin θ ^ 2) =
      fun θ ↦ (2 * π)⁻¹ * (fun t ↦ Real.sin t ^ 2) θ from rfl,
    intervalIntegral.integral_const_mul, ← Dynamics.phaseAverage_def,
    Dynamics.phaseAverage_sq_sin]

/-- Source term `pertG` evaluated at the uniform density `(2π)⁻¹` (`:711`). -/
theorem pertG_uniform (c D : ℝ) (ρ₁ : ℝ → ℝ) (θ : ℝ) :
    pertG c D (fun _ : ℝ ↦ (2 * π)⁻¹) ρ₁ θ =
      -(4 * c / (π * D) - 4 * c ^ 2 / (π * D ^ 2)) *
        (alpha1 ρ₁ * Real.cos θ + alpha2 ρ₁ * Real.sin θ) := by
  rw [pertG_apply, alpha1_uniform, alpha2_uniform, alpha3_uniform, alpha4_uniform, alpha5_uniform]
  ring

/-- Exact source term `pertGExact` agrees with `pertG` on the uniform density `(2π)⁻¹`. -/
theorem pertGExact_uniform (c D : ℝ) (ρ₁ : ℝ → ℝ) (θ : ℝ) :
    pertGExact c D (fun _ : ℝ ↦ (2 * π)⁻¹) ρ₁ θ =
      -(4 * c / (π * D) - 4 * c ^ 2 / (π * D ^ 2)) *
        (alpha1 ρ₁ * Real.cos θ + alpha2 ρ₁ * Real.sin θ) := by
  rw [pertGExact_apply, alpha1_uniform, alpha2_uniform, alpha3_uniform, alpha4_uniform,
    alpha5_uniform]
  ring

private lemma integral_id_mul_cos (θ : ℝ) :
    ∫ t in (0 : ℝ)..θ, t * Real.cos t = θ * Real.sin θ + Real.cos θ - 1 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ s * Real.sin s + Real.cos s) (t * Real.cos t) t :=
    fun t ↦ (((hasDerivAt_id t).mul (Real.hasDerivAt_sin t)).add
      (Real.hasDerivAt_cos t)).congr_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (ci (continuous_id.mul Real.continuous_cos) 0 θ)]
  simp

private lemma integral_id_mul_sin (θ : ℝ) :
    ∫ t in (0 : ℝ)..θ, t * Real.sin t = -θ * Real.cos θ + Real.sin θ := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ -s * Real.cos s + Real.sin s) (t * Real.sin t) t :=
    fun t ↦ ((((hasDerivAt_id t).neg.mul (Real.hasDerivAt_cos t)).add
      (Real.hasDerivAt_sin t)).congr_deriv (by simp))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (ci (continuous_id.mul Real.continuous_sin) 0 θ)]
  simp

/-- Periodicity constant `c1Exact` on the uniform background `(2π)⁻¹` for a first-harmonic source
`θ ↦ A * (a₁ * cos θ + a₂ * sin θ)`. -/
theorem c1Exact_uniform_trig (A a₁ a₂ : ℝ) :
    c1Exact (fun _ : ℝ ↦ (2 * π)⁻¹) (fun θ ↦ A * (a₁ * Real.cos θ + a₂ * Real.sin θ)) =
      -A * a₂ := by
  rw [c1Exact_apply]
  have hρinv : ∀ θ : ℝ, ∫ θ₁ in (0 : ℝ)..θ, (((2 * π)⁻¹ : ℝ)⁻¹) = (2 * π) * θ := fun θ ↦ by
    simp [inv_inv]; ring
  simp_rw [hρinv]
  have hg0 : ∫ θ in (0 : ℝ)..(2 * π), A * (a₁ * Real.cos θ + a₂ * Real.sin θ) = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (ci (by fun_prop) 0 (2 * π))
        (ci (by fun_prop) 0 (2 * π)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos, integral_sin]
    simp [Real.sin_two_pi, Real.cos_two_pi]
  have hnum : ∫ θ in (0 : ℝ)..(2 * π),
      A * (a₁ * Real.cos θ + a₂ * Real.sin θ) * ((2 * π) * θ) = -4 * π ^ 2 * A * a₂ := by
    rw [show (fun θ : ℝ ↦ A * (a₁ * Real.cos θ + a₂ * Real.sin θ) * ((2 * π) * θ)) =
        fun θ ↦ (A * (2 * π) * a₁) * (θ * Real.cos θ) + (A * (2 * π) * a₂) * (θ * Real.sin θ)
        from funext fun _ ↦ by ring,
      intervalIntegral.integral_add (ci (by fun_prop) 0 (2 * π)) (ci (by fun_prop) 0 (2 * π)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id_mul_cos, integral_id_mul_sin]
    simp [Real.sin_two_pi, Real.cos_two_pi]
    ring
  rw [hg0, hnum, sub_zero]
  field_simp [Real.pi_ne_zero]
  ring

/-- Explicit first-order perturbation solution `pertSolution` on the uniform background `(2π)⁻¹`
matching Eq. (85) (`:711`). -/
theorem pertSolution_uniform (c D : ℝ) (hD : D ≠ 0) (ρ₁ : ℝ → ℝ) (θ : ℝ) :
    let ρ₀ : ℝ → ℝ := fun _ ↦ (2 * π)⁻¹
    let A : ℝ := -(4 * c / (π * D) - 4 * c ^ 2 / (π * D ^ 2))
    let g := pertG c D ρ₀ ρ₁
    let c₀tilde : ℝ := -2 * π * A * alpha1 ρ₁
    pertSolution ρ₀ g c₀tilde (c1Exact ρ₀ g) θ =
      (4 * c / (π * D) - 4 * c ^ 2 / (π * D ^ 2)) *
        (alpha1 ρ₁ * Real.cos θ + alpha2 ρ₁ * Real.sin θ) := by
  intro ρ₀ A g c₀tilde
  have hg : g = fun t ↦ A * (alpha1 ρ₁ * Real.cos t + alpha2 ρ₁ * Real.sin t) :=
    funext (pertG_uniform c D ρ₁)
  have hc1 : c1Exact ρ₀ g = -A * alpha2 ρ₁ := by
    rw [hg]; exact c1Exact_uniform_trig A (alpha1 ρ₁) (alpha2 ρ₁)
  rw [pertSolution_apply, hc1]
  have hρinv : ∀ t : ℝ, ∫ θ₁ in (0 : ℝ)..t, (ρ₀ θ₁)⁻¹ = (2 * π) * t := fun t ↦ by
    simp [ρ₀, inv_inv]; ring
  simp_rw [hρinv, hg]
  have hG : ∫ θ₂ in (0 : ℝ)..θ, A * (alpha1 ρ₁ * Real.cos θ₂ + alpha2 ρ₁ * Real.sin θ₂) =
      A * (alpha1 ρ₁ * Real.sin θ + alpha2 ρ₁ * (1 - Real.cos θ)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (ci (by fun_prop) 0 θ) (ci (by fun_prop) 0 θ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos, integral_sin]
    simp only [Real.sin_zero, sub_zero, Real.cos_zero]
  have hJ : ∫ θ₂ in (0 : ℝ)..θ,
      A * (alpha1 ρ₁ * Real.cos θ₂ + alpha2 ρ₁ * Real.sin θ₂) * ((2 * π) * θ₂) =
      A * (2 * π) * (alpha1 ρ₁ * (θ * Real.sin θ + Real.cos θ - 1) +
        alpha2 ρ₁ * (-θ * Real.cos θ + Real.sin θ)) := by
    rw [show (fun θ₂ : ℝ ↦ A * (alpha1 ρ₁ * Real.cos θ₂ + alpha2 ρ₁ * Real.sin θ₂) *
          ((2 * π) * θ₂)) =
        fun θ₂ ↦ (A * (2 * π) * alpha1 ρ₁) * (θ₂ * Real.cos θ₂) +
          (A * (2 * π) * alpha2 ρ₁) * (θ₂ * Real.sin θ₂) from funext fun _ ↦ by ring,
      intervalIntegral.integral_add (ci (by fun_prop) 0 θ) (ci (by fun_prop) 0 θ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id_mul_cos, integral_id_mul_sin]
    ring
  rw [hG, hJ]
  dsimp only [ρ₀, A, c₀tilde]
  field_simp [Real.pi_ne_zero, hD]
  ring

/-- Self-consistency of the uniform perturbation solution (Eq. (85), `:711–713`): any fixed
point `ρ₁` satisfies `(1 - 2c/D)² α₁[ρ₁] = 0` and `(1 - 2c/D)² α₂[ρ₁] = 0`, forcing `ρ₁ = 0`
whenever `c / D ≠ 1 / 2` (and `D ≠ 0`). -/
theorem pertSolution_uniform_fixedPoint_eq_zero (c D : ℝ) (hD : D ≠ 0) {ρ₁ : ℝ → ℝ}
    (hfp : ∀ θ, ρ₁ θ =
      (4 * c / (π * D) - 4 * c ^ 2 / (π * D ^ 2)) *
        (alpha1 ρ₁ * Real.cos θ + alpha2 ρ₁ * Real.sin θ)) :
    ((1 - 2 * c / D) ^ 2 * alpha1 ρ₁ = 0 ∧ (1 - 2 * c / D) ^ 2 * alpha2 ρ₁ = 0) ∧
      (c / D ≠ 1 / 2 → ∀ θ, ρ₁ θ = 0) := by
  let K : ℝ := 4 * c / (π * D) - 4 * c ^ 2 / (π * D ^ 2)
  have hcs : ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * Real.sin θ = 0 := by
    have ha := alpha4_uniform
    rw [alpha4_apply, show (fun θ : ℝ ↦ (2 * π)⁻¹ * Real.cos θ * Real.sin θ) =
      fun θ ↦ (2 * π)⁻¹ * (Real.cos θ * Real.sin θ) from funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul, mul_eq_zero] at ha
    exact ha.resolve_left (inv_ne_zero Real.two_pi_pos.ne')
  have hcos2 : ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ ^ 2 = π := by
    rw [integral_cos_sq]
    simp [Real.sin_two_pi]
  have hsin2 : ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ ^ 2 = π := by
    rw [integral_sin_sq]
    simp [Real.sin_two_pi]
  have h1 : alpha1 ρ₁ = (4 * c / D - 4 * c ^ 2 / D ^ 2) * alpha1 ρ₁ := by
    nth_rw 1 [alpha1_apply]
    rw [show (fun θ : ℝ ↦ ρ₁ θ * Real.cos θ) =
        fun θ ↦ (K * alpha1 ρ₁) * Real.cos θ ^ 2 + (K * alpha2 ρ₁) * (Real.cos θ * Real.sin θ)
        from funext fun θ ↦ by rw [hfp θ]; dsimp only [K]; ring,
      intervalIntegral.integral_add (ci (by fun_prop) 0 (2 * π)) (ci (by fun_prop) 0 (2 * π)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hcos2, hcs, mul_zero, add_zero]
    dsimp only [K]; field_simp [Real.pi_ne_zero, hD]
  have h2 : alpha2 ρ₁ = (4 * c / D - 4 * c ^ 2 / D ^ 2) * alpha2 ρ₁ := by
    nth_rw 1 [alpha2_apply]
    rw [show (fun θ : ℝ ↦ ρ₁ θ * Real.sin θ) =
        fun θ ↦ (K * alpha1 ρ₁) * (Real.cos θ * Real.sin θ) + (K * alpha2 ρ₁) * Real.sin θ ^ 2
        from funext fun θ ↦ by rw [hfp θ]; dsimp only [K]; ring,
      intervalIntegral.integral_add (ci (by fun_prop) 0 (2 * π)) (ci (by fun_prop) 0 (2 * π)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hsin2, hcs, mul_zero, zero_add]
    dsimp only [K]; field_simp [Real.pi_ne_zero, hD]
  have he1 : (1 - 2 * c / D) ^ 2 * alpha1 ρ₁ = 0 := by
    calc (1 - 2 * c / D) ^ 2 * alpha1 ρ₁
        = alpha1 ρ₁ - (4 * c / D - 4 * c ^ 2 / D ^ 2) * alpha1 ρ₁ := by ring
      _ = 0 := sub_eq_zero.mpr h1
  have he2 : (1 - 2 * c / D) ^ 2 * alpha2 ρ₁ = 0 := by
    calc (1 - 2 * c / D) ^ 2 * alpha2 ρ₁
        = alpha2 ρ₁ - (4 * c / D - 4 * c ^ 2 / D ^ 2) * alpha2 ρ₁ := by ring
      _ = 0 := sub_eq_zero.mpr h2
  refine ⟨⟨he1, he2⟩, fun hne θ ↦ ?_⟩
  have hsq : (1 - 2 * c / D) ^ 2 ≠ 0 := pow_ne_zero 2 (fun h0 ↦ hne (by
    rw [show 2 * c / D = 2 * (c / D) by ring] at h0; linarith))
  have ha1 : alpha1 ρ₁ = 0 := (mul_eq_zero.mp he1).resolve_left hsq
  have ha2 : alpha2 ρ₁ = 0 := (mul_eq_zero.mp he2).resolve_left hsq
  rw [hfp θ, ha1, ha2]; ring

/-- Small-`ω` Taylor expansion of the contracted level-2.5 rate functional (Eqs. (86)–(87),
`:720–722`): expanding around any zero-current `C¹` `IsRingDensity` `ρ₀` via
`ρ₀ + ω ρ₁ + (ω²/2) ρ₂` yields `I(0) = 0`, `I'(0) = 0`, and
`I(ω) = (ω² / 2) (asymptoticVarianceC c D π ρ₀ ρ₁)⁻¹ + o(ω²)` as `ω → 0`, with the second-order
bookkeeping perturbation `ρ₂` canceling out at order `ω²`. -/
theorem level25RateRingFinal_small_omega_expansion (c D : ℝ) (hD : 0 < D) {ρ₀ ρ₁ ρ₂ : ℝ → ℝ}
    (hρ₀_dens : IsRingDensity ρ₀) (hρ₀_cd : ContDiff ℝ 1 ρ₀) (hρ₁_cd : ContDiff ℝ 1 ρ₁)
    (hρ₂_cd : ContDiff ℝ 1 ρ₂) (hJ : ∀ θ, ringFPCurrent c D π ρ₀ θ = 0) :
    let I : ℝ → ℝ := fun ω ↦
      level25RateRingFinal c D π (fun θ ↦ ρ₀ θ + ω * ρ₁ θ + (ω ^ 2 / 2) * ρ₂ θ) ω
    I 0 = 0 ∧ HasDerivAt I 0 0 ∧
      (fun ω ↦ I ω - (ω ^ 2 / 2) * (asymptoticVarianceC c D π ρ₀ ρ₁)⁻¹) =o[𝓝 (0 : ℝ)]
        (fun ω ↦ ω ^ 2) := by
  intro I
  obtain ⟨_, hpos₀, _⟩ := (isRingDensity_iff ρ₀).mp hρ₀_dens
  let ρw : ℝ → ℝ → ℝ := fun ω θ ↦ ρ₀ θ + ω * ρ₁ θ + (ω ^ 2 / 2) * ρ₂ θ
  have hI0 : I 0 = 0 := by
    have hρw0 : ρw 0 = ρ₀ := funext fun θ ↦ by simp [ρw]
    dsimp only [I]
    change level25RateRingFinal c D π (ρw 0) 0 = 0
    rw [hρw0]
    exact (level25RateRingFinal_eq_zero_iff c D π hD hρ₀_dens hρ₀_cd 0).mpr ⟨rfl, hJ⟩
  have hcomp_Icc : IsCompact (Icc (0 : ℝ) (2 * π)) := isCompact_Icc
  have hne_Icc : (Icc (0 : ℝ) (2 * π)).Nonempty := ⟨0, le_rfl, Real.two_pi_pos.le⟩
  obtain ⟨θ₀, _, hmin₀⟩ := hcomp_Icc.exists_isMinOn hne_Icc hρ₀_cd.continuous.continuousOn
  have hm₀ : 0 < ρ₀ θ₀ := hpos₀ θ₀
  obtain ⟨M₁, hM₁⟩ := hcomp_Icc.bddAbove_image hρ₁_cd.continuous.abs.continuousOn
  obtain ⟨M₂, hM₂⟩ := hcomp_Icc.bddAbove_image hρ₂_cd.continuous.abs.continuousOn
  have hM₁_nn : 0 ≤ M₁ := le_trans (abs_nonneg (ρ₁ 0)) (hM₁ ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, rfl⟩)
  have hM₂_nn : 0 ≤ M₂ := le_trans (abs_nonneg (ρ₂ 0)) (hM₂ ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, rfl⟩)
  let δ : ℝ := min 1 (ρ₀ θ₀ / (2 * (M₁ + M₂ / 2 + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hm₀ (by positivity))
  have hρw_lb : ∀ ω ∈ Icc (-δ) δ, ∀ θ ∈ Icc (0 : ℝ) (2 * π), ρ₀ θ₀ / 2 ≤ ρw ω θ := by
    intro ω hω θ hθ
    have hω_abs : |ω| ≤ δ := abs_le.mpr hω
    have hω1 : |ω| ≤ 1 := hω_abs.trans (min_le_left _ _)
    have hω_sq : |ω ^ 2 / 2| ≤ |ω| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, sq]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hω1) (by positivity)
    have hr1 : |ρ₁ θ| ≤ M₁ := hM₁ ⟨θ, hθ, rfl⟩
    have hr2 : |ρ₂ θ| ≤ M₂ := hM₂ ⟨θ, hθ, rfl⟩
    have hbound : |ω * ρ₁ θ + (ω ^ 2 / 2) * ρ₂ θ| ≤ ρ₀ θ₀ / 2 := by
      calc |ω * ρ₁ θ + (ω ^ 2 / 2) * ρ₂ θ|
          ≤ |ω| * |ρ₁ θ| + |ω ^ 2 / 2| * |ρ₂ θ| := (abs_add_le _ _).trans
            (by rw [abs_mul, abs_mul])
        _ ≤ |ω| * M₁ + (|ω| / 2) * M₂ :=
            add_le_add (mul_le_mul_of_nonneg_left hr1 (abs_nonneg _))
              ((mul_le_mul_of_nonneg_left hr2 (abs_nonneg _)).trans
                (mul_le_mul_of_nonneg_right hω_sq hM₂_nn))
        _ ≤ δ * (M₁ + M₂ / 2 + 1) := by
            have hle : |ω| * M₁ + |ω| / 2 * M₂ = |ω| * (M₁ + M₂ / 2) := by ring
            rw [hle]
            exact mul_le_mul hω_abs (by linarith) (by positivity) hδ.le
        _ ≤ (ρ₀ θ₀ / (2 * (M₁ + M₂ / 2 + 1))) * (M₁ + M₂ / 2 + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ρ₀ θ₀ / 2 := by field_simp [show M₁ + M₂ / 2 + 1 ≠ 0 by positivity]
    have h0 : ρ₀ θ₀ ≤ ρ₀ θ := hmin₀ hθ
    dsimp only [ρw]
    linarith [neg_abs_le (ω * ρ₁ θ + ω ^ 2 / 2 * ρ₂ θ)]
  let Q : ℝ → ℝ → ℝ := fun ω θ ↦
    ((deriv ρ₁ θ * ρ₀ θ - deriv ρ₀ θ * ρ₁ θ) +
        (ω / 2) * (deriv ρ₂ θ * ρ₀ θ - deriv ρ₀ θ * ρ₂ θ)) / (2 * ρw ω θ * ρ₀ θ) -
      (effectiveDrift c π ρ₁ θ + (ω / 2) * effectiveDrift c π ρ₂ θ) / D
  have hQ_eq : ∀ ω ∈ Icc (-δ) δ, ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      deriv (ρw ω) θ / (2 * ρw ω θ) - effectiveDrift c π (ρw ω) θ / D = ω * Q ω θ := by
    intro ω hω θ hθ
    have hρw_pos : 0 < ρw ω θ := lt_of_lt_of_le (half_pos hm₀) (hρw_lb ω hω θ hθ)
    have hderiv : deriv (ρw ω) θ = deriv ρ₀ θ + ω * deriv ρ₁ θ + (ω ^ 2 / 2) * deriv ρ₂ θ := by
      have hd := ((hρ₀_cd.differentiable_one θ).hasDerivAt.add
        ((hρ₁_cd.differentiable_one θ).hasDerivAt.const_mul ω)).add
        ((hρ₂_cd.differentiable_one θ).hasDerivAt.const_mul (ω ^ 2 / 2))
      exact hd.deriv
    have hF : effectiveDrift c π (ρw ω) θ =
        effectiveDrift c π ρ₀ θ + ω * effectiveDrift c π ρ₁ θ +
          (ω ^ 2 / 2) * effectiveDrift c π ρ₂ θ := by
      have hi0 := ci hρ₀_cd.continuous 0 (2 * π)
      have hi1 := ci hρ₁_cd.continuous 0 (2 * π)
      have hi2 := ci hρ₂_cd.continuous 0 (2 * π)
      have hiw : IntervalIntegrable (ρw ω) volume 0 (2 * π) :=
        ci ((hρ₀_cd.continuous.add ((continuous_const (y := ω)).mul hρ₁_cd.continuous)).add
          ((continuous_const (y := ω ^ 2 / 2)).mul hρ₂_cd.continuous)) 0 (2 * π)
      rw [effectiveDrift_eq_trig c π hiw, effectiveDrift_eq_trig c π hi0,
        effectiveDrift_eq_trig c π hi1, effectiveDrift_eq_trig c π hi2]
      have ha1 : alpha1 (ρw ω) = alpha1 ρ₀ + ω * alpha1 ρ₁ + (ω ^ 2 / 2) * alpha1 ρ₂ := by
        rw [alpha1_apply, alpha1_apply, alpha1_apply, alpha1_apply]
        have heq : (fun t ↦ ρw ω t * Real.cos t) = fun t ↦
            ρ₀ t * Real.cos t + ω * (ρ₁ t * Real.cos t) + (ω ^ 2 / 2) * (ρ₂ t * Real.cos t) :=
          funext fun t ↦ by dsimp [ρw]; ring
        rw [heq, intervalIntegral.integral_add
            ((hi0.mul_continuousOn Real.continuous_cos.continuousOn).add
              ((hi1.mul_continuousOn Real.continuous_cos.continuousOn).const_mul ω))
            ((hi2.mul_continuousOn Real.continuous_cos.continuousOn).const_mul _),
          intervalIntegral.integral_add
            (hi0.mul_continuousOn Real.continuous_cos.continuousOn)
            ((hi1.mul_continuousOn Real.continuous_cos.continuousOn).const_mul ω),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have ha2 : alpha2 (ρw ω) = alpha2 ρ₀ + ω * alpha2 ρ₁ + (ω ^ 2 / 2) * alpha2 ρ₂ := by
        rw [alpha2_apply, alpha2_apply, alpha2_apply, alpha2_apply]
        have heq : (fun t ↦ ρw ω t * Real.sin t) = fun t ↦
            ρ₀ t * Real.sin t + ω * (ρ₁ t * Real.sin t) + (ω ^ 2 / 2) * (ρ₂ t * Real.sin t) :=
          funext fun t ↦ by dsimp [ρw]; ring
        rw [heq, intervalIntegral.integral_add
            ((hi0.mul_continuousOn Real.continuous_sin.continuousOn).add
              ((hi1.mul_continuousOn Real.continuous_sin.continuousOn).const_mul ω))
            ((hi2.mul_continuousOn Real.continuous_sin.continuousOn).const_mul _),
          intervalIntegral.integral_add
            (hi0.mul_continuousOn Real.continuous_sin.continuousOn)
            ((hi1.mul_continuousOn Real.continuous_sin.continuousOn).const_mul ω),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [ha1, ha2]; ring
    have hJθ : deriv ρ₀ θ / (2 * ρ₀ θ) = effectiveDrift c π ρ₀ θ / D := by
      have h0 := hJ θ; rw [ringFPCurrent_apply] at h0
      field_simp [hD.ne', (hpos₀ θ).ne']; linarith
    rw [hderiv, hF]
    calc (deriv ρ₀ θ + ω * deriv ρ₁ θ + ω ^ 2 / 2 * deriv ρ₂ θ) / (2 * ρw ω θ) -
          (effectiveDrift c π ρ₀ θ + ω * effectiveDrift c π ρ₁ θ +
            ω ^ 2 / 2 * effectiveDrift c π ρ₂ θ) / D
        = ((deriv ρ₀ θ + ω * deriv ρ₁ θ + ω ^ 2 / 2 * deriv ρ₂ θ) / (2 * ρw ω θ) -
            deriv ρ₀ θ / (2 * ρ₀ θ)) -
          (ω * effectiveDrift c π ρ₁ θ + ω ^ 2 / 2 * effectiveDrift c π ρ₂ θ) / D := by
            rw [hJθ]; ring
      _ = ω * Q ω θ := by
            dsimp only [Q]
            field_simp [hD.ne', (hpos₀ θ).ne', hρw_pos.ne']
            dsimp only [ρw]
            ring
  let G : ℝ → ℝ → ℝ := fun ω θ ↦ ρw ω θ * (Q ω θ) ^ 2 + (ρw ω θ)⁻¹ / (4 * π ^ 2 * D ^ 2)
  let H : ℝ → ℝ := fun ω ↦ D * ∫ θ in (0 : ℝ)..(2 * π), G ω θ
  have hI_eq : ∀ ω ∈ Icc (-δ) δ, I ω = (ω ^ 2 / 2) * H ω := by
    intro ω hω
    dsimp only [I, H]
    rw [level25RateRingFinal_apply]
    have hcongr : ∫ θ in (0 : ℝ)..(2 * π),
        (ρw ω θ * (deriv (ρw ω) θ / (2 * ρw ω θ) - effectiveDrift c π (ρw ω) θ / D) ^ 2 +
          ω ^ 2 / (4 * π ^ 2 * D ^ 2) * (ρw ω θ)⁻¹) =
        ∫ θ in (0 : ℝ)..(2 * π), ω ^ 2 * G ω θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le Real.two_pi_pos.le] at hθ
      rw [hQ_eq ω hω θ hθ]
      dsimp only [G]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    ring
  have hQ0 : ∀ θ, Q 0 θ =
      (1 / 2 : ℝ) * deriv (fun t ↦ ρ₁ t / ρ₀ t) θ - effectiveDrift c π ρ₁ θ / D := fun θ ↦ by
    have hd : deriv (fun t ↦ ρ₁ t / ρ₀ t) θ =
        (deriv ρ₁ θ * ρ₀ θ - ρ₁ θ * deriv ρ₀ θ) / ρ₀ θ ^ 2 :=
      ((hρ₁_cd.differentiable_one θ).hasDerivAt.fun_div
        (hρ₀_cd.differentiable_one θ).hasDerivAt (hpos₀ θ).ne').deriv
    rw [hd]
    dsimp only [Q, ρw]
    simp only [zero_mul, add_zero, zero_pow two_ne_zero, zero_div]
    field_simp [hD.ne', (hpos₀ θ).ne']
  have hH0 : H 0 = (asymptoticVarianceC c D π ρ₀ ρ₁)⁻¹ := by
    rw [asymptoticVarianceC_apply, inv_inv]
    dsimp only [H]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [G]
    rw [hQ0 θ]
    simp [ρw]
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2)
      (Icc (-δ) δ ×ˢ Icc (0 : ℝ) (2 * π)) := by
    have hρw_cont : Continuous (fun p : ℝ × ℝ ↦ ρw p.1 p.2) :=
      (hρ₀_cd.continuous.comp continuous_snd).add
        (continuous_fst.mul (hρ₁_cd.continuous.comp continuous_snd)) |>.add
        (((continuous_fst.pow 2).div_const 2).mul (hρ₂_cd.continuous.comp continuous_snd))
    have hF1 : Continuous (effectiveDrift c π ρ₁) :=
      (effectiveDrift_smooth c π (ci hρ₁_cd.continuous 0 (2 * π))).continuous
    have hF2 : Continuous (effectiveDrift c π ρ₂) :=
      (effectiveDrift_smooth c π (ci hρ₂_cd.continuous 0 (2 * π))).continuous
    have hQ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Q p.1 p.2)
        (Icc (-δ) δ ×ˢ Icc (0 : ℝ) (2 * π)) := by
      have hnum : Continuous fun p : ℝ × ℝ ↦
          (deriv ρ₁ p.2 * ρ₀ p.2 - deriv ρ₀ p.2 * ρ₁ p.2) +
            (p.1 / 2) * (deriv ρ₂ p.2 * ρ₀ p.2 - deriv ρ₀ p.2 * ρ₂ p.2) :=
        (((hρ₁_cd.continuous_deriv_one.comp continuous_snd).mul
            (hρ₀_cd.continuous.comp continuous_snd)).sub
          ((hρ₀_cd.continuous_deriv_one.comp continuous_snd).mul
            (hρ₁_cd.continuous.comp continuous_snd))).add
        ((continuous_fst.div_const 2).mul
          (((hρ₂_cd.continuous_deriv_one.comp continuous_snd).mul
            (hρ₀_cd.continuous.comp continuous_snd)).sub
          ((hρ₀_cd.continuous_deriv_one.comp continuous_snd).mul
            (hρ₂_cd.continuous.comp continuous_snd))))
      have hden : Continuous fun p : ℝ × ℝ ↦ 2 * ρw p.1 p.2 * ρ₀ p.2 :=
        (continuous_const.mul hρw_cont).mul (hρ₀_cd.continuous.comp continuous_snd)
      have hden_ne : ∀ p ∈ Icc (-δ) δ ×ˢ Icc (0 : ℝ) (2 * π), 2 * ρw p.1 p.2 * ρ₀ p.2 ≠ 0 :=
        fun p hp ↦ mul_ne_zero (mul_ne_zero two_ne_zero
          (lt_of_lt_of_le (half_pos hm₀) (hρw_lb p.1 hp.1 p.2 hp.2)).ne') (hpos₀ p.2).ne'
      exact (hnum.continuousOn.div hden.continuousOn hden_ne).sub
        (((hF1.comp continuous_snd).add
          ((continuous_fst.div_const 2).mul (hF2.comp continuous_snd))).div_const D).continuousOn
    have hinv : ContinuousOn (fun p : ℝ × ℝ ↦ (ρw p.1 p.2)⁻¹)
        (Icc (-δ) δ ×ˢ Icc (0 : ℝ) (2 * π)) :=
      hρw_cont.continuousOn.inv₀ fun p hp ↦
        (lt_of_lt_of_le (half_pos hm₀) (hρw_lb p.1 hp.1 p.2 hp.2)).ne'
    exact (hρw_cont.continuousOn.mul (hQ_cont.pow 2)).add (hinv.div_const _)
  have hcomp_box : IsCompact (Icc (-δ) δ ×ˢ Icc (0 : ℝ) (2 * π)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp_box.bddAbove_image hG_cont.norm
  have hH_tend : Tendsto H (𝓝 (0 : ℝ)) (𝓝 (H 0)) := by
    refine Tendsto.const_mul D ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ B) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ] with ω hω
      have hcont : ContinuousOn (G ω) (uIoc (0 : ℝ) (2 * π)) := by
        rw [uIoc_of_le Real.two_pi_pos.le]
        exact (hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun θ hθ ↦ ⟨hω, Ioc_subset_Icc_self hθ⟩)
      exact hcont.aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ] with ω hω
      refine ae_of_all _ fun θ hθ ↦ ?_
      rw [uIoc_of_le Real.two_pi_pos.le] at hθ
      exact hB ⟨(ω, θ), ⟨hω, Ioc_subset_Icc_self hθ⟩, rfl⟩
    · refine ae_of_all _ fun θ hθ ↦ ?_
      rw [uIoc_of_le Real.two_pi_pos.le] at hθ
      have hca := hG_cont.continuousWithinAt (x := (0, θ)) ⟨⟨by linarith [hδ], hδ.le⟩,
        Ioc_subset_Icc_self hθ⟩
      have hnh : Icc (-δ) δ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ
      have hmap : ContinuousWithinAt (fun ω : ℝ ↦ (ω, θ)) (Icc (-δ) δ) 0 :=
        (continuous_id.prodMk (continuous_const (y := θ))).continuousWithinAt
      have hc0 : ContinuousWithinAt (fun ω ↦ G ω θ) (Icc (-δ) δ) 0 :=
        hca.comp (f := fun ω : ℝ ↦ (ω, θ)) hmap fun ω hω ↦ ⟨hω, Set.Ioc_subset_Icc_self hθ⟩
      exact (hc0.continuousAt hnh).tendsto
  have hderiv0 : HasDerivAt I 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope,
      show slope I 0 = fun ω ↦ (I ω - I 0) / (ω - 0) from funext fun ω ↦ slope_def_field I 0 ω]
    have hcont : Tendsto (fun ω : ℝ ↦ (ω / 2) * H ω) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ω : ℝ ↦ (ω / 2) * H ω) (𝓝 0) (𝓝 ((0 / 2) * H 0)) :=
        ((continuous_id.div_const 2).tendsto 0).mul hH_tend
      rw [zero_div, zero_mul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine hcont.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ),
      self_mem_nhdsWithin] with ω hω hne
    rw [hI_eq ω hω, hI0, sub_zero, sub_zero]
    field_simp [hne]
  have hlo : (fun ω ↦ I ω - (ω ^ 2 / 2) * (asymptoticVarianceC c D π ρ₀ ρ₁)⁻¹) =o[𝓝 (0 : ℝ)]
      (fun ω ↦ ω ^ 2) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have ht : Tendsto (fun ω : ℝ ↦ (H ω - H 0) / 2) (𝓝 0) (𝓝 0) := by
        simpa [sub_self] using (hH_tend.sub (tendsto_const_nhds (x := H 0))).div_const 2
      refine ht.congr' ?_
      filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ] with ω hω
      by_cases h0 : ω = 0
      · simp [h0, hI0]
      · rw [hI_eq ω hω, hH0]; field_simp [h0]
    · filter_upwards with ω hω
      have h0 : ω = 0 := sq_eq_zero_iff.mp hω
      simp [h0, hI0]
  exact ⟨hI0, hderiv0, hlo⟩

/-- In the self-repelling regime (`ρ₀ = (2π)⁻¹`, `ρ₁ = 0`), `asymptoticVarianceC = D`
(Eq. (90), `:747`). -/
theorem asymptoticVarianceC_uniform (c D : ℝ) (hD : 0 < D) :
    asymptoticVarianceC c D π (fun _ : ℝ ↦ (2 * π)⁻¹) (fun _ ↦ 0) = D := by
  rw [asymptoticVarianceC_apply]
  have heq : (fun θ : ℝ ↦ (2 * π)⁻¹ * ((1 / 2 : ℝ) *
        deriv (fun _ : ℝ ↦ (0 : ℝ) / (2 * π)⁻¹) θ -
        effectiveDrift c π (fun _ ↦ (0 : ℝ)) θ / D) ^ 2 +
      ((2 * π)⁻¹)⁻¹ / (4 * π ^ 2 * D ^ 2)) = fun _ ↦ (2 * π) / (4 * π ^ 2 * D ^ 2) := by
    ext θ
    have hF : effectiveDrift c π (fun _ : ℝ ↦ (0 : ℝ)) θ = 0 := by simp [effectiveDrift_apply]
    have hd : deriv (fun _ : ℝ ↦ (0 : ℝ) / (2 * π)⁻¹) θ = 0 := by simp [deriv_const]
    rw [hF, hd]; simp [inv_inv]
  rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hprod : D * ((2 * π) * ((2 * π) / (4 * π ^ 2 * D ^ 2))) = D⁻¹ := by
    field_simp [hD.ne', Real.pi_ne_zero]; ring
  rw [hprod, inv_inv]

private lemma periodic_zero_mean_of_odd {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hper : Function.Periodic f (2 * π)) (hodd : ∀ θ, f (-θ) = -f θ) :
    ∫ θ in (0 : ℝ)..(2 * π), f θ = 0 := by
  have hs := hper.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at hs
  have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π) f
  rw [neg_zero, intervalIntegral.integral_congr fun θ _ ↦ hodd θ,
    intervalIntegral.integral_neg] at hc
  rw [hs, ← intervalIntegral.integral_add_adjacent_intervals
    (ci hf_cont (-π) 0) (ci hf_cont 0 π)]; linarith

/-- Odd parity of `pertGExact c D ρ₀ ρ₁` when `ρ₀` is even and `ρ₁` is odd (`:716`, Fig. 2). -/
theorem pertGExact_odd_of_even_odd (c D : ℝ) {ρ₀ ρ₁ : ℝ → ℝ}
    (hρ₀_per : Function.Periodic ρ₀ (2 * π)) (hρ₀_cont : Continuous ρ₀)
    (hρ₀_even : ∀ θ, ρ₀ (-θ) = ρ₀ θ)
    (hρ₁_per : Function.Periodic ρ₁ (2 * π)) (hρ₁_cont : Continuous ρ₁)
    (hρ₁_odd : ∀ θ, ρ₁ (-θ) = -ρ₁ θ) (θ : ℝ) :
    pertGExact c D ρ₀ ρ₁ (-θ) = -pertGExact c D ρ₀ ρ₁ θ := by
  have hcos : ∀ t, Real.cos (t + 2 * π) = Real.cos t := Real.cos_add_two_pi
  have hsin : ∀ t, Real.sin (t + 2 * π) = Real.sin t := Real.sin_add_two_pi
  have ha2 : alpha2 ρ₀ = 0 := by rw [alpha2_apply]; exact (periodic_zero_mean_of_odd
    (by fun_prop) (fun t ↦ by simp [hρ₀_per t, hsin t]) (fun t ↦ by simp [hρ₀_even t]))
  have ha4 : alpha4 ρ₀ = 0 := by rw [alpha4_apply]; exact (periodic_zero_mean_of_odd
    (by fun_prop) (fun t ↦ by simp [hρ₀_per t, hcos t, hsin t]) (fun t ↦ by simp [hρ₀_even t]))
  have ha1 : alpha1 ρ₁ = 0 := by rw [alpha1_apply]; exact (periodic_zero_mean_of_odd
    (by fun_prop) (fun t ↦ by simp [hρ₁_per t, hcos t]) (fun t ↦ by simp [hρ₁_odd t]))
  have ha3 : alpha3 ρ₁ = 0 := by rw [alpha3_apply]; exact (periodic_zero_mean_of_odd
    (by fun_prop) (fun t ↦ by simp [hρ₁_per t, hcos t]) (fun t ↦ by simp [hρ₁_odd t]))
  have ha5 : alpha5 ρ₁ = 0 := by rw [alpha5_apply]; exact (periodic_zero_mean_of_odd
    (by fun_prop) (fun t ↦ by simp [hρ₁_per t, hsin t]) (fun t ↦ by simp [hρ₁_odd t]))
  rw [pertGExact_apply, pertGExact_apply, ha2, ha4, ha1, ha3, ha5,
    hρ₀_even θ, Real.cos_neg, Real.sin_neg]; ring

/-- Odd antisymmetry of `pertSolution ρ₀ g 0 (c1Exact ρ₀ g)` (`:716`, Fig. 2). -/
theorem pertSolution_pertGExact_odd_of_even (c D : ℝ) {ρ₀ ρ₁ : ℝ → ℝ}
    (hρ₀_per : Function.Periodic ρ₀ (2 * π)) (hρ₀_cont : Continuous ρ₀)
    (hρ₀_pos : ∀ θ, 0 < ρ₀ θ) (hρ₀_even : ∀ θ, ρ₀ (-θ) = ρ₀ θ)
    (hρ₁_per : Function.Periodic ρ₁ (2 * π)) (hρ₁_cont : Continuous ρ₁)
    (hρ₁_odd : ∀ θ, ρ₁ (-θ) = -ρ₁ θ) :
    let g := pertGExact c D ρ₀ ρ₁
    let f := pertSolution ρ₀ g 0 (c1Exact ρ₀ g)
    (∀ θ, f (-θ) = -f θ) ∧ Function.Periodic f (2 * π) ∧
      (∀ θ, f (2 * π - θ) = -f θ) ∧ (∫ θ in (0 : ℝ)..(2 * π), f θ = 0) ∧
      f 0 = 0 ∧ f π = 0 ∧ f (2 * π) = 0 := by
  intro g f
  obtain ⟨hf_odd, hf_per, hf_pi, hf_mean⟩ := pertSolution_odd_of_even_odd (g := g) hρ₀_cont
    hρ₀_pos hρ₀_per hρ₀_even
    (by
      rw [show g = fun θ ↦ pertGExact c D ρ₀ ρ₁ θ from rfl]
      simp_rw [pertGExact_apply]; fun_prop)
    (fun θ ↦ by dsimp only [g]; simp [pertGExact_apply, hρ₀_per θ, Real.cos_add_two_pi,
      Real.sin_add_two_pi])
    (pertGExact_odd_of_even_odd c D hρ₀_per hρ₀_cont hρ₀_even hρ₁_per hρ₁_cont hρ₁_odd)
  have hf0 : f 0 = 0 := by have h := hf_odd 0; rw [neg_zero] at h; linarith
  exact ⟨hf_odd, hf_per, hf_pi, hf_mean, hf0,
    by have h := hf_pi π; rw [show 2 * π - π = π by ring] at h; linarith,
    by have hp : f (0 + 2 * π) = f 0 := hf_per 0; rwa [zero_add, hf0] at hp⟩

/-! ### Section 4.1–4.2: `O(2)` Symmetry, Brownian Bound, and Ensemble Conditioning -/

/-- Exact rotational shift identity for the self-consistent Gibbs family in polar coordinates:
shifting `(α₁, α₂) = (r cos ψ, r sin ψ)` shifts the density argument by `θ ↦ θ - ψ`. -/
theorem gibbsDensity_polar_eq_shift (c D r ψ θ : ℝ) :
    gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ) θ =
      gibbsDensity c D π r 0 (θ - ψ) := by
  rw [gibbsDensity_apply, gibbsDensity_apply]
  have hZ : gibbsZ c D π (r * Real.cos ψ) (r * Real.sin ψ) = gibbsZ c D π r 0 := by
    have h0 : gibbsZ c D π r 0 = gibbsZ c D π (r * Real.cos 0) (r * Real.sin 0) := by simp
    rw [h0, gibbsZ_polar, gibbsZ_polar]
  have hexp : -(4 * c / D) * (Real.cos (θ - π) * (r * Real.cos ψ) +
      Real.sin (θ - π) * (r * Real.sin ψ)) =
      -(4 * c / D) * (Real.cos ((θ - ψ) - π) * r + Real.sin ((θ - ψ) - π) * 0) := by
    have hc := Real.cos_sub (θ - π) ψ
    rw [show θ - π - ψ = (θ - ψ) - π by ring] at hc
    rw [hc]; ring
  rw [hZ, hexp]

/-- `O(2)` rotational equivariance of `effectiveDrift` on `2π`-periodic profiles. -/
theorem effectiveDrift_shift (c φ : ℝ) {ρ : ℝ → ℝ} (hρ_per : Function.Periodic ρ (2 * π))
    (ψ θ : ℝ) :
    effectiveDrift c φ (fun t ↦ ρ (t - ψ)) θ = effectiveDrift c φ ρ (θ - ψ) := by
  rw [effectiveDrift_apply, effectiveDrift_apply]
  congr 1
  have hper : Function.Periodic (fun t ↦ 2 * c * Real.sin (t - (θ - ψ) + φ) * ρ t) (2 * π) :=
    fun t ↦ by
      dsimp only
      rw [show t + 2 * π - (θ - ψ) + φ = t - (θ - ψ) + φ + 2 * π by ring,
        Real.sin_add_two_pi, hρ_per t]
  rw [← integral_periodic_shift hper ψ]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show t - ψ - (θ - ψ) + φ = t - θ + φ by ring]

/-- `O(2)` rotational equivariance of `actionResidual1` on `2π`-periodic `C¹` profiles. -/
theorem actionResidual1_shift (c D : ℝ) {ρ₀ ρ₁ : ℝ → ℝ}
    (hρ₁_per : Function.Periodic ρ₁ (2 * π))
    (hρ₀_cd : ContDiff ℝ 1 ρ₀) (hρ₁_cd : ContDiff ℝ 1 ρ₁)
    (hρ₀_pos : ∀ θ, 0 < ρ₀ θ) (ψ θ : ℝ) :
    actionResidual1 c D (fun t ↦ ρ₀ (t - ψ)) (fun t ↦ ρ₁ (t - ψ)) θ =
      actionResidual1 c D ρ₀ ρ₁ (θ - ψ) := by
  rw [actionResidual1_apply, actionResidual1_apply, effectiveDrift_shift c π hρ₁_per ψ θ]
  have hd : HasDerivAt (fun t ↦ ρ₁ (t - ψ) / ρ₀ (t - ψ))
      (deriv (fun t ↦ ρ₁ t / ρ₀ t) (θ - ψ)) θ := by
    have hdiff : DifferentiableAt ℝ (fun t ↦ ρ₁ t / ρ₀ t) (θ - ψ) :=
      (hρ₁_cd.differentiable_one (θ - ψ)).div (hρ₀_cd.differentiable_one (θ - ψ))
        (hρ₀_pos (θ - ψ)).ne'
    have hsub : HasDerivAt (fun t : ℝ ↦ t - ψ) 1 θ := (hasDerivAt_id' θ).sub_const ψ
    simpa only [Function.comp_def, mul_one] using hdiff.hasDerivAt.comp θ hsub
  rw [hd.deriv]

private lemma alpha1_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) (hfc : Continuous f)
    (ψ : ℝ) :
    alpha1 (fun θ ↦ f (θ - ψ)) = Real.cos ψ * alpha1 f - Real.sin ψ * alpha2 f := by
  rw [alpha1_apply, alpha1_apply, alpha2_apply]
  have hper : Function.Periodic (fun t ↦ f t * Real.cos (t + ψ)) (2 * π) := fun t ↦ by
    dsimp only; rw [hf t, show t + 2 * π + ψ = t + ψ + 2 * π by ring, Real.cos_add_two_pi]
  have hid : (fun t ↦ f (t - ψ) * Real.cos t) = fun t ↦ f (t - ψ) * Real.cos ((t - ψ) + ψ) := by
    ext t; rw [sub_add_cancel]
  rw [hid, integral_periodic_shift hper ψ]
  have hs : (fun t ↦ f t * Real.cos (t + ψ)) =
      fun t ↦ Real.cos ψ * (f t * Real.cos t) - Real.sin ψ * (f t * Real.sin t) := by
    ext t; rw [Real.cos_add]; ring
  rw [hs, intervalIntegral.integral_sub (ci (by fun_prop) 0 (2 * π)) (ci (by fun_prop) 0 (2 * π)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma alpha2_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) (hfc : Continuous f)
    (ψ : ℝ) :
    alpha2 (fun θ ↦ f (θ - ψ)) = Real.sin ψ * alpha1 f + Real.cos ψ * alpha2 f := by
  rw [alpha2_apply, alpha1_apply, alpha2_apply]
  have hper : Function.Periodic (fun t ↦ f t * Real.sin (t + ψ)) (2 * π) := fun t ↦ by
    dsimp only; rw [hf t, show t + 2 * π + ψ = t + ψ + 2 * π by ring, Real.sin_add_two_pi]
  have hid : (fun t ↦ f (t - ψ) * Real.sin t) = fun t ↦ f (t - ψ) * Real.sin ((t - ψ) + ψ) := by
    ext t; rw [sub_add_cancel]
  rw [hid, integral_periodic_shift hper ψ]
  have hs : (fun t ↦ f t * Real.sin (t + ψ)) =
      fun t ↦ Real.sin ψ * (f t * Real.cos t) + Real.cos ψ * (f t * Real.sin t) := by
    ext t; rw [Real.sin_add]; ring
  rw [hs, intervalIntegral.integral_add (ci (by fun_prop) 0 (2 * π)) (ci (by fun_prop) 0 (2 * π)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma trig_combo1_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) (hfc : Continuous f)
    (ψ θ : ℝ) :
    alpha2 (fun t ↦ f (t - ψ)) * Real.cos θ - alpha1 (fun t ↦ f (t - ψ)) * Real.sin θ =
      alpha2 f * Real.cos (θ - ψ) - alpha1 f * Real.sin (θ - ψ) := by
  rw [alpha1_shift hf hfc ψ, alpha2_shift hf hfc ψ, Real.cos_sub, Real.sin_sub]; ring

private lemma trig_combo2_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) (hfc : Continuous f)
    (ψ θ : ℝ) :
    alpha1 (fun t ↦ f (t - ψ)) * Real.cos θ + alpha2 (fun t ↦ f (t - ψ)) * Real.sin θ =
      alpha1 f * Real.cos (θ - ψ) + alpha2 f * Real.sin (θ - ψ) := by
  rw [alpha1_shift hf hfc ψ, alpha2_shift hf hfc ψ, Real.cos_sub, Real.sin_sub]; ring

private lemma trig_quad_eq_integral {f : ℝ → ℝ} (hfc : Continuous f) (a b θ : ℝ) :
    a * (alpha3 f * Real.sin θ - alpha4 f * Real.cos θ) +
        b * (alpha5 f * Real.cos θ - alpha4 f * Real.sin θ) =
      ∫ t in (0 : ℝ)..(2 * π), f t * (a * Real.cos t - b * Real.sin t) * Real.sin (θ - t) := by
  have hid : (fun t ↦ f t * (a * Real.cos t - b * Real.sin t) * Real.sin (θ - t)) =
      fun t ↦ (a * Real.sin θ) * (f t * Real.cos t ^ 2) -
        (a * Real.cos θ + b * Real.sin θ) * (f t * Real.cos t * Real.sin t) +
        (b * Real.cos θ) * (f t * Real.sin t ^ 2) := by
    ext t; rw [Real.sin_sub]; ring
  rw [hid,
    intervalIntegral.integral_add ((ci (by fun_prop) 0 (2 * π)).sub (ci (by fun_prop) 0 (2 * π)))
      (ci (by fun_prop) 0 (2 * π)),
    intervalIntegral.integral_sub (ci (by fun_prop) 0 (2 * π)) (ci (by fun_prop) 0 (2 * π)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← alpha3_apply, ← alpha4_apply, ← alpha5_apply]
  ring

private lemma trig_quad_shift {ρ₀ ρ₁ : ℝ → ℝ}
    (hρ₀_per : Function.Periodic ρ₀ (2 * π)) (hρ₀_cont : Continuous ρ₀)
    (hρ₁_per : Function.Periodic ρ₁ (2 * π)) (hρ₁_cont : Continuous ρ₁) (ψ θ : ℝ) :
    alpha2 (fun t ↦ ρ₀ (t - ψ)) *
          (alpha3 (fun t ↦ ρ₁ (t - ψ)) * Real.sin θ -
            alpha4 (fun t ↦ ρ₁ (t - ψ)) * Real.cos θ) +
        alpha1 (fun t ↦ ρ₀ (t - ψ)) *
          (alpha5 (fun t ↦ ρ₁ (t - ψ)) * Real.cos θ -
            alpha4 (fun t ↦ ρ₁ (t - ψ)) * Real.sin θ) =
      alpha2 ρ₀ * (alpha3 ρ₁ * Real.sin (θ - ψ) - alpha4 ρ₁ * Real.cos (θ - ψ)) +
        alpha1 ρ₀ * (alpha5 ρ₁ * Real.cos (θ - ψ) - alpha4 ρ₁ * Real.sin (θ - ψ)) := by
  have hc₁ : Continuous (fun t ↦ ρ₁ (t - ψ)) := hρ₁_cont.comp (continuous_id.sub continuous_const)
  rw [trig_quad_eq_integral hc₁ _ _ θ, trig_quad_eq_integral hρ₁_cont _ _ (θ - ψ)]
  have hper : Function.Periodic
      (fun u ↦ ρ₁ u * (alpha2 ρ₀ * Real.cos u - alpha1 ρ₀ * Real.sin u) *
        Real.sin ((θ - ψ) - u)) (2 * π) := fun u ↦ by
    dsimp only
    rw [hρ₁_per u, Real.cos_add_two_pi, Real.sin_add_two_pi,
      show θ - ψ - (u + 2 * π) = θ - ψ - u - 2 * π by ring, Real.sin_sub_two_pi]
  rw [← integral_periodic_shift hper ψ]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [trig_combo1_shift hρ₀_per hρ₀_cont ψ t, show θ - ψ - (t - ψ) = θ - t by ring]

/-- `O(2)` rotational equivariance of the differential operator `pertOp`. -/
theorem pertOp_shift (c D : ℝ) {ρ₀ ρ₁ : ℝ → ℝ}
    (hρ₀_per : Function.Periodic ρ₀ (2 * π)) (hρ₀_cont : Continuous ρ₀)
    (hρ₁_cd : ContDiff ℝ 2 ρ₁) (ψ θ : ℝ) :
    pertOp c D (fun t ↦ ρ₀ (t - ψ)) (fun t ↦ ρ₁ (t - ψ)) θ = pertOp c D ρ₀ ρ₁ (θ - ψ) := by
  have hd1 : deriv (fun t ↦ ρ₁ (t - ψ)) = fun t ↦ deriv ρ₁ (t - ψ) := funext fun t ↦ by
    have hd := (hρ₁_cd.differentiable (by decide) (t - ψ)).hasDerivAt.comp t
      ((hasDerivAt_id' t).sub_const ψ)
    simpa only [Function.comp_def, mul_one] using hd.deriv
  have hd2 : deriv (deriv (fun t ↦ ρ₁ (t - ψ))) θ = deriv (deriv ρ₁) (θ - ψ) := by
    rw [hd1]
    have hd := (hρ₁_cd.differentiable_deriv_two (θ - ψ)).hasDerivAt.comp θ
      ((hasDerivAt_id' θ).sub_const ψ)
    simpa only [Function.comp_def, mul_one] using hd.deriv
  rw [pertOp_apply, pertOp_apply, congrFun hd1 θ, hd2,
    trig_combo1_shift hρ₀_per hρ₀_cont ψ θ, trig_combo2_shift hρ₀_per hρ₀_cont ψ θ]

/-- `O(2)` rotational equivariance of `pertGExact`. -/
theorem pertGExact_shift (c D : ℝ) {ρ₀ ρ₁ : ℝ → ℝ}
    (hρ₀_per : Function.Periodic ρ₀ (2 * π)) (hρ₀_cont : Continuous ρ₀)
    (hρ₁_per : Function.Periodic ρ₁ (2 * π)) (hρ₁_cont : Continuous ρ₁) (ψ θ : ℝ) :
    pertGExact c D (fun t ↦ ρ₀ (t - ψ)) (fun t ↦ ρ₁ (t - ψ)) θ =
      pertGExact c D ρ₀ ρ₁ (θ - ψ) := by
  rw [pertGExact_apply, pertGExact_apply,
    trig_combo1_shift hρ₀_per hρ₀_cont ψ θ,
    trig_combo1_shift hρ₁_per hρ₁_cont ψ θ]
  have hc2 :
      alpha2 (fun t ↦ ρ₁ (t - ψ)) * Real.sin θ + alpha1 (fun t ↦ ρ₁ (t - ψ)) * Real.cos θ =
        alpha2 ρ₁ * Real.sin (θ - ψ) + alpha1 ρ₁ * Real.cos (θ - ψ) := by
    linarith [trig_combo2_shift hρ₁_per hρ₁_cont ψ θ]
  have hq1 := trig_quad_shift hρ₀_per hρ₀_cont hρ₁_per hρ₁_cont ψ θ
  have hq2 := trig_quad_shift hρ₁_per hρ₁_cont hρ₀_per hρ₀_cont ψ θ
  have hsum :
      alpha2 (fun t ↦ ρ₀ (t - ψ)) *
            (alpha3 (fun t ↦ ρ₁ (t - ψ)) * Real.sin θ -
              alpha4 (fun t ↦ ρ₁ (t - ψ)) * Real.cos θ) +
          alpha1 (fun t ↦ ρ₀ (t - ψ)) *
            (alpha5 (fun t ↦ ρ₁ (t - ψ)) * Real.cos θ -
              alpha4 (fun t ↦ ρ₁ (t - ψ)) * Real.sin θ) +
          alpha2 (fun t ↦ ρ₁ (t - ψ)) *
            (alpha3 (fun t ↦ ρ₀ (t - ψ)) * Real.sin θ -
              alpha4 (fun t ↦ ρ₀ (t - ψ)) * Real.cos θ) +
          alpha1 (fun t ↦ ρ₁ (t - ψ)) *
            (alpha5 (fun t ↦ ρ₀ (t - ψ)) * Real.cos θ -
              alpha4 (fun t ↦ ρ₀ (t - ψ)) * Real.sin θ) =
        alpha2 ρ₀ * (alpha3 ρ₁ * Real.sin (θ - ψ) - alpha4 ρ₁ * Real.cos (θ - ψ)) +
          alpha1 ρ₀ * (alpha5 ρ₁ * Real.cos (θ - ψ) - alpha4 ρ₁ * Real.sin (θ - ψ)) +
          alpha2 ρ₁ * (alpha3 ρ₀ * Real.sin (θ - ψ) - alpha4 ρ₀ * Real.cos (θ - ψ)) +
          alpha1 ρ₁ * (alpha5 ρ₀ * Real.cos (θ - ψ) - alpha4 ρ₀ * Real.sin (θ - ψ)) := by
    linarith [hq1, hq2]
  rw [hc2, hsum]

/-- `O(2)` rotational equivariance of `pertG`. -/
theorem pertG_shift (c D : ℝ) {ρ₀ ρ₁ : ℝ → ℝ}
    (hρ₀_per : Function.Periodic ρ₀ (2 * π)) (hρ₀_cont : Continuous ρ₀)
    (hρ₁_per : Function.Periodic ρ₁ (2 * π)) (hρ₁_cont : Continuous ρ₁) (ψ θ : ℝ) :
    pertG c D (fun t ↦ ρ₀ (t - ψ)) (fun t ↦ ρ₁ (t - ψ)) θ = pertG c D ρ₀ ρ₁ (θ - ψ) := by
  rw [pertG_apply, pertG_apply,
    trig_combo1_shift hρ₀_per hρ₀_cont ψ θ,
    trig_combo1_shift hρ₁_per hρ₁_cont ψ θ]
  have hc2 :
      alpha2 (fun t ↦ ρ₁ (t - ψ)) * Real.sin θ + alpha1 (fun t ↦ ρ₁ (t - ψ)) * Real.cos θ =
        alpha2 ρ₁ * Real.sin (θ - ψ) + alpha1 ρ₁ * Real.cos (θ - ψ) := by
    linarith [trig_combo2_shift hρ₁_per hρ₁_cont ψ θ]
  have hq1 := trig_quad_shift hρ₀_per hρ₀_cont hρ₁_per hρ₁_cont ψ θ
  have hq2 := trig_quad_shift hρ₁_per hρ₁_cont hρ₀_per hρ₀_cont ψ θ
  have hsum :
      alpha2 (fun t ↦ ρ₀ (t - ψ)) *
            (alpha3 (fun t ↦ ρ₁ (t - ψ)) * Real.sin θ -
              alpha4 (fun t ↦ ρ₁ (t - ψ)) * Real.cos θ) +
          alpha1 (fun t ↦ ρ₀ (t - ψ)) *
            (alpha5 (fun t ↦ ρ₁ (t - ψ)) * Real.cos θ -
              alpha4 (fun t ↦ ρ₁ (t - ψ)) * Real.sin θ) +
          alpha2 (fun t ↦ ρ₁ (t - ψ)) *
            (alpha3 (fun t ↦ ρ₀ (t - ψ)) * Real.sin θ -
              alpha4 (fun t ↦ ρ₀ (t - ψ)) * Real.cos θ) +
          alpha1 (fun t ↦ ρ₁ (t - ψ)) *
            (alpha5 (fun t ↦ ρ₀ (t - ψ)) * Real.cos θ -
              alpha4 (fun t ↦ ρ₀ (t - ψ)) * Real.sin θ) =
        alpha2 ρ₀ * (alpha3 ρ₁ * Real.sin (θ - ψ) - alpha4 ρ₁ * Real.cos (θ - ψ)) +
          alpha1 ρ₀ * (alpha5 ρ₁ * Real.cos (θ - ψ) - alpha4 ρ₁ * Real.sin (θ - ψ)) +
          alpha2 ρ₁ * (alpha3 ρ₀ * Real.sin (θ - ψ) - alpha4 ρ₀ * Real.cos (θ - ψ)) +
          alpha1 ρ₁ * (alpha5 ρ₀ * Real.cos (θ - ψ) - alpha4 ρ₀ * Real.sin (θ - ψ)) := by
    linarith [hq1, hq2]
  rw [hc2, hsum]

/-- `O(2)` rotational invariance of `asymptoticVarianceC`: shifting both `ρ₀` and `ρ₁` by
`θ ↦ θ - ψ` leaves `σ_c²` unchanged. -/
theorem asymptoticVarianceC_shift (c D : ℝ) {ρ₀ ρ₁ : ℝ → ℝ}
    (hρ₀_per : Function.Periodic ρ₀ (2 * π)) (hρ₁_per : Function.Periodic ρ₁ (2 * π))
    (hρ₀_cd : ContDiff ℝ 1 ρ₀) (hρ₁_cd : ContDiff ℝ 1 ρ₁)
    (hρ₀_pos : ∀ θ, 0 < ρ₀ θ) (ψ : ℝ) :
    asymptoticVarianceC c D π (fun t ↦ ρ₀ (t - ψ)) (fun t ↦ ρ₁ (t - ψ)) =
      asymptoticVarianceC c D π ρ₀ ρ₁ := by
  rw [asymptoticVarianceC_apply, asymptoticVarianceC_apply]
  congr 2
  have hcongr : ∫ θ in (0 : ℝ)..(2 * π),
      ((fun t ↦ ρ₀ (t - ψ)) θ * ((1 / 2 : ℝ) *
          deriv (fun t ↦ ρ₁ (t - ψ) / ρ₀ (t - ψ)) θ -
          effectiveDrift c π (fun t ↦ ρ₁ (t - ψ)) θ / D) ^ 2 +
        (ρ₀ (θ - ψ))⁻¹ / (4 * π ^ 2 * D ^ 2)) =
      ∫ θ in (0 : ℝ)..(2 * π),
        (ρ₀ (θ - ψ) * (actionResidual1 c D ρ₀ ρ₁ (θ - ψ)) ^ 2 +
          (ρ₀ (θ - ψ))⁻¹ / (4 * π ^ 2 * D ^ 2)) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      have hs := actionResidual1_shift c D hρ₁_per hρ₀_cd hρ₁_cd hρ₀_pos ψ θ
      rw [actionResidual1_apply] at hs
      rw [hs]
  have hper_int : Function.Periodic
      (fun u ↦ ρ₀ u * (actionResidual1 c D ρ₀ ρ₁ u) ^ 2 + (ρ₀ u)⁻¹ / (4 * π ^ 2 * D ^ 2))
      (2 * π) := fun u ↦ by
    dsimp only
    have hp_dr : Function.Periodic (effectiveDrift c π ρ₁) (2 * π) := effectiveDrift_periodic c π ρ₁
    have hd : deriv (fun t ↦ ρ₁ t / ρ₀ t) (u + 2 * π) = deriv (fun t ↦ ρ₁ t / ρ₀ t) u := by
      have hper_q : Function.Periodic (fun t ↦ ρ₁ t / ρ₀ t) (2 * π) := fun t ↦ by
        simp [hρ₁_per t, hρ₀_per t]
      have hdiff_q : Differentiable ℝ (fun t ↦ ρ₁ t / ρ₀ t) := fun t ↦
        (hρ₁_cd.differentiable_one t).div (hρ₀_cd.differentiable_one t) (hρ₀_pos t).ne'
      have hcomp := (hdiff_q (u + 2 * π)).hasDerivAt.comp u ((hasDerivAt_id' u).add_const (2 * π))
      have hfun : (fun t ↦ ρ₁ (t + 2 * π) / ρ₀ (t + 2 * π)) = fun t ↦ ρ₁ t / ρ₀ t :=
        funext hper_q
      have hd_eq : deriv (fun t ↦ ρ₁ (t + 2 * π) / ρ₀ (t + 2 * π)) u =
          deriv (fun t ↦ ρ₁ t / ρ₀ t) (u + 2 * π) := by
        simpa only [Function.comp_def, mul_one] using hcomp.deriv
      rw [← hd_eq, hfun]
    rw [hρ₀_per u, actionResidual1_apply, actionResidual1_apply, hd, hp_dr u]
  rw [hcongr, integral_periodic_shift hper_int ψ]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [actionResidual1_apply]

/-- Analytical `O(2)` invariance of `asymptoticVarianceC` along the polar circle
`(r cos ψ, r sin ψ)` (`:749`). -/
theorem asymptoticVarianceC_gibbs_polar_invariant (c D r ψ : ℝ) {ρ₁ : ℝ → ℝ}
    (hρ₁_per : Function.Periodic ρ₁ (2 * π)) (hρ₁_cd : ContDiff ℝ 1 ρ₁) :
    asymptoticVarianceC c D π (gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ))
        (fun θ ↦ ρ₁ (θ - ψ)) =
      asymptoticVarianceC c D π (gibbsDensity c D π r 0) ρ₁ := by
  rw [show gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ) =
      fun θ ↦ gibbsDensity c D π r 0 (θ - ψ) from
    funext (gibbsDensity_polar_eq_shift c D r ψ)]
  have hcd0 : ContDiff ℝ 1 (gibbsDensity c D π r 0) := gibbsDensity_contDiff c D π r 0
  exact asymptoticVarianceC_shift c D (gibbsDensity_periodic c D π r 0) hρ₁_per
    hcd0 hρ₁_cd (gibbsDensity_pos c D π r 0) ψ

/-- Analytical `O(2)` invariance of `asymptoticVarianceC` across all points `(α₁, α₂)` on the
circle `α₁² + α₂² = r²` (`0 ≤ r`). -/
theorem asymptoticVarianceC_o2_circle (c D r α₁ α₂ : ℝ) (hr : 0 ≤ r)
    (hcirc : α₁ ^ 2 + α₂ ^ 2 = r ^ 2) {ρ₁ : ℝ → ℝ}
    (hρ₁_per : Function.Periodic ρ₁ (2 * π)) (hρ₁_cd : ContDiff ℝ 1 ρ₁) :
    ∃ ψ : ℝ, asymptoticVarianceC c D π (gibbsDensity c D π α₁ α₂) (fun θ ↦ ρ₁ (θ - ψ)) =
      asymptoticVarianceC c D π (gibbsDensity c D π r 0) ρ₁ := by
  let z : ℂ := ⟨α₁, α₂⟩
  have hnorm : ‖z‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z, ← sq, hcirc, Real.sqrt_sq hr]
  have h1 : α₁ = r * Real.cos z.arg := by simpa [z, hnorm] using (Complex.norm_mul_cos_arg z).symm
  have h2 : α₂ = r * Real.sin z.arg := by simpa [z, hnorm] using (Complex.norm_mul_sin_arg z).symm
  rw [h1, h2]
  exact ⟨z.arg, asymptoticVarianceC_gibbs_polar_invariant c D r z.arg hρ₁_per hρ₁_cd⟩

/-- `O(2)` invariance of the full perturbative problem (`pertEqExact = 0`, `2π`-periodicity,
zero mean, and `asymptoticVarianceC`) under rotational shifts `θ ↦ θ - ψ`. -/
theorem pertEqExact_rot_invariant (c D r ψ : ℝ) {ρ₁ : ℝ → ℝ}
    (hρ₁_per : Function.Periodic ρ₁ (2 * π)) (hρ₁_cd : ContDiff ℝ 2 ρ₁)
    (hmean : ∫ θ in (0 : ℝ)..(2 * π), ρ₁ θ = 0)
    (hsol : ∀ θ, pertEqExact c D (gibbsDensity c D π r 0) ρ₁ θ = 0) :
    let ρ₁_rot : ℝ → ℝ := fun θ ↦ ρ₁ (θ - ψ)
    Function.Periodic ρ₁_rot (2 * π) ∧
      (∫ θ in (0 : ℝ)..(2 * π), ρ₁_rot θ = 0) ∧
      (∀ θ, pertEqExact c D (gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ)) ρ₁_rot θ = 0) ∧
      asymptoticVarianceC c D π (gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ)) ρ₁_rot =
        asymptoticVarianceC c D π (gibbsDensity c D π r 0) ρ₁ := by
  intro ρ₁_rot
  have hρ₀_cd : ContDiff ℝ 1 (gibbsDensity c D π r 0) := gibbsDensity_contDiff c D π r 0
  have hper_rot : Function.Periodic ρ₁_rot (2 * π) := fun θ ↦ by
    dsimp only [ρ₁_rot]; rw [show θ + 2 * π - ψ = θ - ψ + 2 * π by ring, hρ₁_per]
  have hmean_rot : ∫ θ in (0 : ℝ)..(2 * π), ρ₁_rot θ = 0 := by
    dsimp only [ρ₁_rot]; rw [integral_periodic_shift hρ₁_per ψ, hmean]
  have hsol_rot : ∀ θ,
      pertEqExact c D (gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ)) ρ₁_rot θ = 0 := by
    intro θ
    rw [show gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ) =
        fun t ↦ gibbsDensity c D π r 0 (t - ψ) from
      funext (gibbsDensity_polar_eq_shift c D r ψ),
      pertEqExact_apply,
      pertOp_shift c D (gibbsDensity_periodic c D π r 0) hρ₀_cd.continuous hρ₁_cd ψ θ,
      pertGExact_shift c D (gibbsDensity_periodic c D π r 0) hρ₀_cd.continuous hρ₁_per
        hρ₁_cd.continuous ψ θ,
      ← pertEqExact_apply, hsol (θ - ψ)]
  exact ⟨hper_rot, hmean_rot, hsol_rot,
    asymptoticVarianceC_gibbs_polar_invariant c D r ψ hρ₁_per (hρ₁_cd.of_le (by decide))⟩

private lemma asymptoticVarianceC_denom_ge (c D : ℝ) (hD : 0 < D) {ρ₀ ρ₁ : ℝ → ℝ}
    (hρ₀_dens : IsRingDensity ρ₀) (hρ₀_cd : ContDiff ℝ 1 ρ₀) (hρ₁_cd : ContDiff ℝ 1 ρ₁) :
    1 / D ≤ D * ∫ θ in (0 : ℝ)..(2 * π),
      ρ₀ θ * ((1 / 2 : ℝ) * deriv (fun t ↦ ρ₁ t / ρ₀ t) θ -
        effectiveDrift c π ρ₁ θ / D) ^ 2 + (ρ₀ θ)⁻¹ / (4 * π ^ 2 * D ^ 2) := by
  obtain ⟨_, hpos₀, _⟩ := (isRingDensity_iff ρ₀).mp hρ₀_dens
  have hres_cont : Continuous (fun θ ↦ (1 / 2 : ℝ) * deriv (fun t ↦ ρ₁ t / ρ₀ t) θ -
      effectiveDrift c π ρ₁ θ / D) := by
    have hq_cd : ContDiff ℝ 1 (fun t ↦ ρ₁ t / ρ₀ t) :=
      hρ₁_cd.div hρ₀_cd (fun θ ↦ (hpos₀ θ).ne')
    exact (continuous_const.mul hq_cd.continuous_deriv_one).sub
      ((effectiveDrift_smooth c π (ci hρ₁_cd.continuous 0 (2 * π))).continuous.div_const D)
  have h1i : IntervalIntegrable
      (fun θ ↦ ρ₀ θ * ((1 / 2 : ℝ) * deriv (fun t ↦ ρ₁ t / ρ₀ t) θ -
        effectiveDrift c π ρ₁ θ / D) ^ 2) volume 0 (2 * π) :=
    ci (hρ₀_cd.continuous.mul (hres_cont.pow 2)) 0 (2 * π)
  have h2i : IntervalIntegrable (fun θ ↦ (ρ₀ θ)⁻¹ / (4 * π ^ 2 * D ^ 2)) volume 0 (2 * π) :=
    ci ((hρ₀_cd.continuous.inv₀ fun θ ↦ (hpos₀ θ).ne').div_const _) 0 (2 * π)
  have h1_nn : 0 ≤ D * ∫ θ in (0 : ℝ)..(2 * π),
      ρ₀ θ * ((1 / 2 : ℝ) * deriv (fun t ↦ ρ₁ t / ρ₀ t) θ -
        effectiveDrift c π ρ₁ θ / D) ^ 2 :=
    mul_nonneg hD.le (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦
      mul_nonneg (hpos₀ θ).le (sq_nonneg _))
  have hcs := four_pi_sq_le_integral_inv_of_isRingDensity hρ₀_dens hρ₀_cd.continuous
  have h2_le : 1 / D ≤ D * ∫ θ in (0 : ℝ)..(2 * π), (ρ₀ θ)⁻¹ / (4 * π ^ 2 * D ^ 2) := by
    rw [intervalIntegral.integral_div,
      show 1 / D = D * ((4 * π ^ 2) / (4 * π ^ 2 * D ^ 2)) by
        field_simp [hD.ne', Real.pi_ne_zero]]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcs (by positivity)) hD.le
  rw [intervalIntegral.integral_add h1i h2i, mul_add]
  exact le_add_of_nonneg_of_le h1_nn h2_le

/-- Positivity of `asymptoticVarianceC` for any `0 < D` and `C¹` `IsRingDensity` `ρ₀`. -/
theorem asymptoticVarianceC_pos (c D : ℝ) (hD : 0 < D) {ρ₀ ρ₁ : ℝ → ℝ}
    (hρ₀_dens : IsRingDensity ρ₀) (hρ₀_cd : ContDiff ℝ 1 ρ₀) (hρ₁_cd : ContDiff ℝ 1 ρ₁) :
    0 < asymptoticVarianceC c D π ρ₀ ρ₁ := by
  rw [asymptoticVarianceC_apply]
  exact inv_pos.mpr (lt_of_lt_of_le (one_div_pos.mpr hD)
    (asymptoticVarianceC_denom_ge c D hD hρ₀_dens hρ₀_cd hρ₁_cd))

/-- Brownian upper bound (`:744–752`): `asymptoticVarianceC c D π ρ₀ ρ₁ ≤ D` for any `0 < D` and
`C¹` `IsRingDensity` `ρ₀`. -/
theorem asymptoticVarianceC_le_brownian (c D : ℝ) (hD : 0 < D) {ρ₀ ρ₁ : ℝ → ℝ}
    (hρ₀_dens : IsRingDensity ρ₀) (hρ₀_cd : ContDiff ℝ 1 ρ₀) (hρ₁_cd : ContDiff ℝ 1 ρ₁) :
    asymptoticVarianceC c D π ρ₀ ρ₁ ≤ D := by
  rw [asymptoticVarianceC_apply]
  have hge := asymptoticVarianceC_denom_ge c D hD hρ₀_dens hρ₀_cd hρ₁_cd
  rw [one_div] at hge
  exact (inv_le_comm₀ (lt_of_lt_of_le (inv_pos.mpr hD) hge) hD).mpr hge

/-- Strict Brownian upper bound: whenever `ρ₀` is non-constant (e.g. a localized Gibbs
solution for `c / D > 1 / 2`), `asymptoticVarianceC c D π ρ₀ ρ₁ < D`. -/
theorem asymptoticVarianceC_lt_brownian_of_nonconst (c D : ℝ) (hD : 0 < D) {ρ₀ ρ₁ : ℝ → ℝ}
    (hρ₀_dens : IsRingDensity ρ₀) (hρ₀_cd : ContDiff ℝ 1 ρ₀) (hρ₁_cd : ContDiff ℝ 1 ρ₁)
    (hnonconst : ∃ θ₁ θ₂, ρ₀ θ₁ ≠ ρ₀ θ₂) :
    asymptoticVarianceC c D π ρ₀ ρ₁ < D := by
  obtain ⟨_, hpos₀, _⟩ := (isRingDensity_iff ρ₀).mp hρ₀_dens
  rw [asymptoticVarianceC_apply]
  have hres_cont : Continuous (fun θ ↦ (1 / 2 : ℝ) * deriv (fun t ↦ ρ₁ t / ρ₀ t) θ -
      effectiveDrift c π ρ₁ θ / D) := by
    have hq_cd : ContDiff ℝ 1 (fun t ↦ ρ₁ t / ρ₀ t) :=
      hρ₁_cd.div hρ₀_cd (fun θ ↦ (hpos₀ θ).ne')
    exact (continuous_const.mul hq_cd.continuous_deriv_one).sub
      ((effectiveDrift_smooth c π (ci hρ₁_cd.continuous 0 (2 * π))).continuous.div_const D)
  have h1i : IntervalIntegrable
      (fun θ ↦ ρ₀ θ * ((1 / 2 : ℝ) * deriv (fun t ↦ ρ₁ t / ρ₀ t) θ -
        effectiveDrift c π ρ₁ θ / D) ^ 2) volume 0 (2 * π) :=
    ci (hρ₀_cd.continuous.mul (hres_cont.pow 2)) 0 (2 * π)
  have h2i : IntervalIntegrable (fun θ ↦ (ρ₀ θ)⁻¹ / (4 * π ^ 2 * D ^ 2)) volume 0 (2 * π) :=
    ci ((hρ₀_cd.continuous.inv₀ fun θ ↦ (hpos₀ θ).ne').div_const _) 0 (2 * π)
  have h1_nn : 0 ≤ D * ∫ θ in (0 : ℝ)..(2 * π),
      ρ₀ θ * ((1 / 2 : ℝ) * deriv (fun t ↦ ρ₁ t / ρ₀ t) θ -
        effectiveDrift c π ρ₁ θ / D) ^ 2 :=
    mul_nonneg hD.le (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦
      mul_nonneg (hpos₀ θ).le (sq_nonneg _))
  have hcs := four_pi_sq_lt_integral_inv_of_nonconst hρ₀_dens hρ₀_cd.continuous hnonconst
  have h2_lt : D⁻¹ < D * ∫ θ in (0 : ℝ)..(2 * π), (ρ₀ θ)⁻¹ / (4 * π ^ 2 * D ^ 2) := by
    rw [intervalIntegral.integral_div,
      show D⁻¹ = D * ((4 * π ^ 2) / (4 * π ^ 2 * D ^ 2)) by
        field_simp [hD.ne', Real.pi_ne_zero]]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hcs (by positivity)) hD
  have hden : D⁻¹ < D * ∫ θ in (0 : ℝ)..(2 * π),
      ρ₀ θ * ((1 / 2 : ℝ) * deriv (fun t ↦ ρ₁ t / ρ₀ t) θ -
        effectiveDrift c π ρ₁ θ / D) ^ 2 + (ρ₀ θ)⁻¹ / (4 * π ^ 2 * D ^ 2) := by
    rw [intervalIntegral.integral_add h1i h2i, mul_add]
    exact lt_add_of_nonneg_of_lt h1_nn h2_lt
  exact (inv_lt_comm₀ (lt_trans (inv_pos.mpr hD) hden) hD).mpr hden

/-- Brownian lower bound on the contracted rate `I_c(ω) = (ω² / 2) σ_c⁻²` (`:816`, Fig. 4). -/
theorem brownian_rate_le_smallOmegaRateC (c D ω : ℝ) (hD : 0 < D) {ρ₀ ρ₁ : ℝ → ℝ}
    (hρ₀_dens : IsRingDensity ρ₀) (hρ₀_cd : ContDiff ℝ 1 ρ₀) (hρ₁_cd : ContDiff ℝ 1 ρ₁) :
    ω ^ 2 / (2 * D) ≤ (ω ^ 2 / 2) * (asymptoticVarianceC c D π ρ₀ ρ₁)⁻¹ := by
  rw [show ω ^ 2 / (2 * D) = (ω ^ 2 / 2) * D⁻¹ by ring]
  exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hD
    (asymptoticVarianceC_pos c D hD hρ₀_dens hρ₀_cd hρ₁_cd)).mpr
    (asymptoticVarianceC_le_brownian c D hD hρ₀_dens hρ₀_cd hρ₁_cd)) (by positivity)

/-- Strict Brownian lower bound on `I_c(ω)` for `ω ≠ 0` and non-constant `ρ₀` (`:816`, Fig. 4). -/
theorem brownian_rate_lt_smallOmegaRateC_of_nonconst (c D ω : ℝ) (hD : 0 < D)
    {ρ₀ ρ₁ : ℝ → ℝ} (hρ₀_dens : IsRingDensity ρ₀) (hρ₀_cd : ContDiff ℝ 1 ρ₀)
    (hρ₁_cd : ContDiff ℝ 1 ρ₁) (hω : ω ≠ 0) (hnonconst : ∃ θ₁ θ₂, ρ₀ θ₁ ≠ ρ₀ θ₂) :
    ω ^ 2 / (2 * D) < (ω ^ 2 / 2) * (asymptoticVarianceC c D π ρ₀ ρ₁)⁻¹ := by
  rw [show ω ^ 2 / (2 * D) = (ω ^ 2 / 2) * D⁻¹ by ring]
  exact mul_lt_mul_of_pos_left ((inv_lt_inv₀ hD
    (asymptoticVarianceC_pos c D hD hρ₀_dens hρ₀_cd hρ₁_cd)).mpr
    (asymptoticVarianceC_lt_brownian_of_nonconst c D hD hρ₀_dens hρ₀_cd hρ₁_cd hnonconst))
    (div_pos (sq_pos_of_ne_zero hω) two_pos)

/-- Self-repelling regime unification (`:744–752`, `:816–820`): at `ρ₀ = (2π)⁻¹`, `ρ₁ = 0`,
`σ_c²[0]`, `σ_a²`, and `I_c`, `I_a`, `I_D` all coincide with Brownian motion of diffusivity `D`. -/
theorem selfRepelling_variance_and_rate_eq_brownian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {θ : ℝ → Ω → ℝ} {c D : ℝ}
    (hD : 0 < D) (h : IsAdiabaticProcess P W θ c D 0 0) (ω : ℝ) :
    asymptoticVarianceC c D π (fun _ : ℝ ↦ (2 * π)⁻¹) (fun _ ↦ 0) = D ∧
      level25RateRingFinal c D π (fun _ : ℝ ↦ (2 * π)⁻¹) ω = ω ^ 2 / (2 * D) ∧
      gartnerEllisRate (fun k : ℝ ↦ D * k ^ 2 / 2) ω = ENNReal.ofReal (ω ^ 2 / (2 * D)) ∧
      Tendsto (fun t : ℝ ↦ t * variance (fun x ↦ currentObservable (fun s ↦ θ s x) t) P)
        atTop (𝓝 D) :=
  ⟨asymptoticVarianceC_uniform c D hD, level25RateRingFinal_uniform c D π hD ω,
    adiabatic_zeroMoments_rateFunction hD ω, (adiabatic_zeroMoments_concentration hD h).2⟩

/-- Law of total probability / conditioning identity for the ensemble current distribution
(Eq. (91), `:781`): `P.real A = ∫ ω, P[A.indicator (fun _ ↦ 1) | m] ω ∂P` for `m ≤ mΩ`. -/
theorem ensembleCurrent_law_of_total_prob {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (P : Measure[mΩ] Ω) [IsFiniteMeasure P]
    {A : Set Ω} (hA : MeasurableSet[mΩ] A) :
    ∫ ω, (P[A.indicator (fun _ ↦ (1 : ℝ)) | m]) ω ∂P = P.real A := by
  have : SigmaFinite (P.trim hm) :=
    (@MeasureTheory.isFiniteMeasure_trim Ω m mΩ P hm ‹_›).toSigmaFinite
  rw [MeasureTheory.integral_condExp hm, MeasureTheory.integral_indicator (μ := P) hA,
    setIntegral_const, smul_eq_mul, mul_one]

/-- Ergodic `O(2)` collapse of the conditioned ensemble integral (Eqs. (91)–(93), `:781–800`):
if `ν` is supported on `α₁² + α₂² = r²` and `f = C` on that circle, then `∫ p, f p ∂ν = C`. -/
theorem ensembleCurrent_ergodic_collapse (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (r C : ℝ) (hsupp : ν {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = r ^ 2}ᶜ = 0)
    {f : ℝ × ℝ → ℝ} (hconst : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = r ^ 2 → f p = C) :
    ∫ p, f p ∂ν = C := by
  have hae : f =ᵐ[ν] fun _ ↦ C := by
    rw [EventuallyEq, ae_iff]
    exact measure_mono_null (fun p hp ↦ fun hcirc ↦ hp (hconst p hcirc)) hsupp
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- End-to-end conditioned ensemble-current collapse on `α₁² + α₂² = r²` (Eqs. (91)–(93)). -/
theorem ensembleCurrent_conditioned_circle_collapse {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {a : Ω → ℝ × ℝ} (ha : Measurable a)
    {A : Set Ω} (hA : MeasurableSet A) {f : ℝ × ℝ → ℝ} (hf : Measurable f) (r C : ℝ)
    (hcond : (P[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap a inferInstance]) =ᵐ[P]
      fun ω ↦ f (a ω))
    (hsupp : (P.map a) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = r ^ 2}ᶜ = 0)
    (hconst : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = r ^ 2 → f p = C) :
    P.real A = C := by
  rw [← ensembleCurrent_law_of_total_prob (MeasurableSpace.comap a inferInstance)
      ha.comap_le P hA,
    integral_congr_ae hcond, ← integral_map ha.aemeasurable hf.aestronglyMeasurable]
  exact ensembleCurrent_ergodic_collapse (P.map a) r C hsupp hconst

/-! ### Appendix C: Mean-Field XY Model, Kuramoto Order Parameter, and Dean's Equation -/

private lemma integral_fintype_dirac {ι : Type*} [Fintype ι] (x : ι → ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(∑ i : ι, Measure.dirac (x i)) = ∑ i : ι, f (x i) := by
  have hint : Integrable f (Measure.sum fun i : ι ↦ Measure.dirac (x i)) :=
    integrable_sum_measure (fun _ ↦ integrable_dirac eNorm_lt_top) Summable.of_finite
  rw [← Measure.sum_fintype, integral_sum_measure hint, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ integral_dirac f (x i)

/-- Exact partial derivative of the symmetric double-sum mean-field XY Hamiltonian
`xyHamiltonian (-2 * c) π` with respect to coordinate `k`: the factor `4 * c / N` arises because
both `(k, j)` and `(i, k)` terms depend on `θ k`. -/
theorem hasDerivAt_xyHamiltonian {N : ℕ} (c : ℝ) (θ : Fin N → ℝ) (k : Fin N) :
    HasDerivAt (fun t ↦ xyHamiltonian (-2 * c) π (Function.update θ k t))
      (-(4 * c / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ k)) (θ k) := by
  let g : Fin N → Fin N → ℝ → ℝ := fun i j t ↦
    Real.cos ((Function.update θ k t) j - (Function.update θ k t) i)
  have hxy : (fun t ↦ xyHamiltonian (-2 * c) π (Function.update θ k t)) =
      fun t ↦ -(2 * c / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, g i j t := by
    ext t
    rw [xyHamiltonian_apply]
    have hcos : ∀ i j : Fin N,
        Real.cos (Function.update θ k t j - Function.update θ k t i + π) = -g i j t := fun i j ↦
      Real.cos_add_pi _
    simp_rw [hcos, Finset.sum_neg_distrib]
    ring
  have hterm : ∀ i j : Fin N, HasDerivAt (g i j)
      ((if i = k then Real.sin (θ j - θ k) else 0) +
        (if j = k then Real.sin (θ i - θ k) else 0)) (θ k) := by
    intro i j
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst i; subst j
      have hg : g k k = fun _ ↦ (1 : ℝ) := funext fun t ↦ by simp [g]
      rw [hg]
      simpa using hasDerivAt_const (θ k) (1 : ℝ)
    · subst i
      have hg : g k j = fun t ↦ Real.cos (θ j - t) := funext fun t ↦ by simp [g, hj]
      rw [hg]
      simp only [ite_true, hj, ite_false, add_zero]
      have harg : HasDerivAt (fun t ↦ θ j - t) (-1) (θ k) :=
        ((hasDerivAt_const (θ k) (θ j)).fun_sub (hasDerivAt_id' (θ k))).congr_deriv (by ring)
      exact harg.cos.congr_deriv (by ring)
    · subst j
      have hg : g i k = fun t ↦ Real.cos (t - θ i) := funext fun t ↦ by simp [g, hi]
      rw [hg]
      simp only [hi, ite_false, ite_true, zero_add]
      have harg : HasDerivAt (fun t ↦ t - θ i) 1 (θ k) :=
        (hasDerivAt_id' (θ k)).sub_const (θ i)
      refine harg.cos.congr_deriv ?_
      rw [mul_one, ← Real.sin_neg (θ k - θ i)]
      congr 1
      ring
    · have hg : g i j = fun _ ↦ Real.cos (θ j - θ i) := funext fun t ↦ by simp [g, hi, hj]
      rw [hg]
      simp only [hi, hj, ite_false, add_zero]
      exact hasDerivAt_const (θ k) _
  have hsum : HasDerivAt (fun t ↦ ∑ i : Fin N, ∑ j : Fin N, g i j t)
      (2 * ∑ j : Fin N, Real.sin (θ j - θ k)) (θ k) := by
    have hs := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦
      HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) ↦ hterm i j
    refine hs.congr_deriv ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hfirst : ∀ i : Fin N,
        (∑ j : Fin N, if i = k then Real.sin (θ j - θ k) else 0) =
          if i = k then ∑ j : Fin N, Real.sin (θ j - θ k) else 0 := fun i ↦ by
      by_cases hi : i = k <;> simp [hi]
    simp only [hfirst, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [hxy]
  exact (hsum.const_mul (-(2 * c / (N : ℝ)))).congr_deriv (by ring)

/-- Negative gradient force `-∂H_N/∂θ_i` of the symmetric mean-field XY Hamiltonian
`xyHamiltonian (-2 * c) π`. -/
theorem neg_deriv_xyHamiltonian_eq {N : ℕ} (c : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    -deriv (fun t ↦ xyHamiltonian (-2 * c) π (Function.update θ i t)) (θ i) =
      (4 * c / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) := by
  rw [(hasDerivAt_xyHamiltonian c θ i).deriv]; ring

/-- Disproof of the literal Eq. (118) factor (`2c/N` in `:1038`) as `-dH_N/dθ_i`:
because `H_N = (2c/N) ∑_{i,j} cos(θ_j - θ_i + π)` sums over all ordered pairs `(i, j)`,
`-∂H_N/∂θ_0 = 2 ≠ 1` at `N = 2, c = 1, θ = ![0, π/2]`. -/
theorem erratum_xyGradient_factor_two :
    ¬ (∀ (N : ℕ) (c : ℝ) (θ : Fin N → ℝ) (i : Fin N), 0 < N → 0 < c →
      -deriv (fun t ↦ xyHamiltonian (-2 * c) π (Function.update θ i t)) (θ i) =
        (2 * c / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i)) := by
  intro hall
  let θ : Fin 2 → ℝ := ![0, π / 2]
  have h := hall 2 1 θ 0 (by norm_num) zero_lt_one
  rw [neg_deriv_xyHamiltonian_eq] at h
  simp only [Nat.cast_ofNat, Fin.sum_univ_two, θ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.sin_zero, zero_add, sub_zero, Real.sin_pi_div_two] at h
  norm_num at h

/-- Bridge from `xyHamiltonian` to `Dynamics.kuramotoOrderParam`: for any phase vector `θ`,
`xyHamiltonian B φ θ = -B * N * cos φ * (kuramotoOrderParam N θ)²` (using antisymmetry of the
sine double sum). -/
theorem xyHamiltonian_eq_kuramotoOrderParam {N : ℕ} (B φ : ℝ) (θ : Fin N → ℝ) :
    xyHamiltonian B φ θ = -B * (N : ℝ) * Real.cos φ * (Dynamics.kuramotoOrderParam N θ) ^ 2 := by
  by_cases hN : N = 0
  · subst hN; simp [xyHamiltonian_apply, Dynamics.kuramotoOrderParam_zero]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hsin : ∑ i : Fin N, ∑ j : Fin N, Real.sin (θ j - θ i) = 0 := by
    have hswap : ∑ i : Fin N, ∑ j : Fin N, Real.sin (θ j - θ i) =
        - ∑ i : Fin N, ∑ j : Fin N, Real.sin (θ j - θ i) := by
      nth_rw 1 [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [← Real.sin_neg (θ j - θ i)]
        congr 1
        ring
    linarith
  have hcos_sum : ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ j - θ i + φ) =
      Real.cos φ * ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ j - θ i) := by
    simp_rw [Real.cos_add, Finset.sum_sub_distrib, ← Finset.sum_mul, hsin, zero_mul, sub_zero]
    rw [mul_comm _ (Real.cos φ), Finset.mul_sum]
  have hnorm_sq : (Dynamics.kuramotoOrderParam N θ) ^ 2 =
      (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ j - θ i) := by
    rw [Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def, norm_mul, mul_pow]
    have hc : ‖((N : ℝ) : ℂ)⁻¹‖ ^ 2 = (N : ℝ)⁻¹ ^ 2 := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg N)]
    let z : ℂ := ∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))
    have hz : ‖z‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ j - θ i) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_inj, Complex.normSq_eq_conj_mul_self,
        ← Complex.re_add_im (starRingEnd ℂ z * z)]
      have him : (starRingEnd ℂ z * z).im = 0 := by simp [Complex.mul_im, mul_comm]
      have hre : (starRingEnd ℂ z * z).re = ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ j - θ i) := by
        have hconj : starRingEnd ℂ z = ∑ i : Fin N, Complex.exp (-Complex.I * (θ i : ℂ)) := by
          simp only [z, map_sum, ← Complex.exp_conj]
          refine Finset.sum_congr rfl fun i _ ↦ by
            simp [Complex.conj_I, Complex.conj_ofReal]
        rw [hconj, Finset.sum_mul]
        simp_rw [z, Finset.mul_sum, ← Complex.exp_add, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show -Complex.I * (θ i : ℂ) + Complex.I * (θ j : ℂ) =
            ((θ j - θ i : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      rw [hre, him]; simp
    rw [hc, hz]
  rw [xyHamiltonian_apply, hcos_sum, hnorm_sq]
  field_simp [hN_ne]

/-- Global `O(2)` rotational invariance of `xyHamiltonian` via
`Dynamics.kuramotoOrderParam_add_const`. -/
theorem xyHamiltonian_add_const {N : ℕ} (B φ : ℝ) (θ : Fin N → ℝ) (ψ : ℝ) :
    xyHamiltonian B φ (fun j ↦ θ j + ψ) = xyHamiltonian B φ θ := by
  rw [xyHamiltonian_eq_kuramotoOrderParam, xyHamiltonian_eq_kuramotoOrderParam,
    Dynamics.kuramotoOrderParam_add_const]

/-- Single-spin Kuramoto drift representation via `Dynamics.kuramotoMeanField`. -/
theorem xyDrift_eq_kuramotoMeanField {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) :
    (1 / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) =
      (Dynamics.kuramotoMeanField N θ * Complex.exp (-Complex.I * (θ i : ℂ))).im := by
  rw [Dynamics.kuramotoMeanField_def, mul_assoc, Finset.sum_mul, Complex.mul_im]
  have hre : (((N : ℝ) : ℂ)⁻¹).re = (N : ℝ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  have him : (((N : ℝ) : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_inv, Complex.ofReal_im]
  rw [hre, him, zero_mul, add_zero, one_div, Complex.im_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_add, show Complex.I * (θ j : ℂ) + -Complex.I * (θ i : ℂ) =
      ((θ j - θ i : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]

/-- Empirical measure drift bridge for finite spin ensembles (Eq. (120), `:1050`):
evaluating `measureDrift c π` on `N⁻¹ ∑ δ_{θ_j}` recovers `(2c/N) ∑ sin(θ_j - θ_i)`. -/
theorem measureDrift_empirical_eq_xySum {N : ℕ} (hN : 0 < N) (c : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    measureDrift c π
        (((N : ℝ≥0)⁻¹ : ℝ≥0∞) • ∑ j : Fin N, Measure.dirac (θ j)) (θ i) =
      (2 * c / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [measureDrift_apply, integral_smul_measure, integral_fintype_dirac]
  simp only [Real.sin_add_pi, mul_neg, Finset.sum_neg_distrib, neg_neg,
    ENNReal.toReal_inv, ENNReal.coe_toReal, NNReal.coe_natCast, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Mean-field drift of the deterministic `N → ∞` Dean equation (Eq. (121), `:1055`). -/
@[nolint defsWithUnderscore]
def deanMeanFieldDrift (c : ℝ) (ρ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  2 * c * ∫ θ₁ in (0 : ℝ)..(2 * π), Real.sin (θ₁ - θ) * ρ θ₁

/-- Equivalence between Dean's mean-field drift (`:1055`) and `effectiveDrift c π`. -/
theorem deanMeanFieldDrift_eq_effectiveDrift (c : ℝ) (ρ : ℝ → ℝ) (θ : ℝ) :
    deanMeanFieldDrift c ρ θ = effectiveDrift c π ρ θ := by
  rw [deanMeanFieldDrift, effectiveDrift_apply, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
  rw [Real.sin_add_pi]; ring

/-- In the `N → ∞` noiseless and stationary limit (`:1055–1063`), Dean's equation reduces
identically to the stationary ring Fokker–Planck equation `ringFPOperator c D π ρ θ = 0`. -/
theorem deanMeanField_eq_ringFPOperator (c D : ℝ) (ρ : ℝ → ℝ) (θ : ℝ) :
    -deriv (fun t ↦ deanMeanFieldDrift c ρ t * ρ t) θ + (D / 2) * deriv (deriv ρ) θ =
      ringFPOperator c D π ρ θ := by
  rw [ringFPOperator_apply,
    show (fun t ↦ deanMeanFieldDrift c ρ t * ρ t) = fun t ↦ effectiveDrift c π ρ t * ρ t from
      funext fun t ↦ by rw [deanMeanFieldDrift_eq_effectiveDrift]]

/-! ### Appendix D: Euler–Maruyama Monte Carlo Discretization -/

/-- Time-discretized empirical occupation measure `ρ̂_n` on `Fin (n + 1)` nodes
(Eq. (124), `:1077`). -/
@[nolint defsWithUnderscore]
def discreteEmpOcc {n : ℕ} (θhat : Fin (n + 1) → ℝ) : Measure ℝ :=
  ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0∞)) • ∑ l : Fin (n + 1), Measure.dirac (θhat l)

/-- Unfolding of `discreteEmpOcc`. -/
theorem discreteEmpOcc_def {n : ℕ} (θhat : Fin (n + 1) → ℝ) :
    discreteEmpOcc θhat =
      ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0∞)) • ∑ l : Fin (n + 1), Measure.dirac (θhat l) := by rfl

/-- `discreteEmpOcc θhat` is a probability measure on `ℝ` (`:1087`). -/
theorem isProbabilityMeasure_discreteEmpOcc {n : ℕ} (θhat : Fin (n + 1) → ℝ) :
    IsProbabilityMeasure (discreteEmpOcc θhat) := by
  refine ⟨?_⟩
  rw [discreteEmpOcc, smul_apply, ← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, tsum_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  rw [← ENNReal.coe_natCast, ENNReal.inv_mul_cancel]
  · simp
  · exact ENNReal.coe_ne_top

/-- The discrete empirical weights `(n + 1)⁻¹` sum to `1` (`:1087`). -/
theorem discreteEmpOcc_weights_sum_one (n : ℕ) :
    ∑ _ : Fin (n + 1), (1 / ((n + 1 : ℕ) : ℝ)) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

/-- Evaluating `measureDrift c π` against `discreteEmpOcc θhat` yields the exact Euler–Maruyama
drift integral in Eq. (123) (`:1072`). -/
theorem measureDrift_discreteEmpOcc_eq (c : ℝ) {n : ℕ} (θhat : Fin (n + 1) → ℝ) (x : ℝ) :
    measureDrift c π (discreteEmpOcc θhat) x =
      (1 / ((n + 1 : ℕ) : ℝ)) * ∑ l : Fin (n + 1), 2 * c * Real.sin (θhat l - x) := by
  rw [measureDrift_apply, discreteEmpOcc, integral_smul_measure, integral_fintype_dirac]
  simp only [Real.sin_add_pi, mul_neg, Finset.sum_neg_distrib, neg_neg,
    ENNReal.toReal_inv, ENNReal.coe_toReal, NNReal.coe_natCast, smul_eq_mul, one_div]

/-- Bridge between the paper's `eulerMaruyamaStep` (`Defs.lean:647`, `:1072`) and the canonical
`ProbabilityTheory.eulerMaruyamaStep` (`EulerMaruyama.lean`). -/
theorem eulerMaruyamaStep_eq_probabilityTheory (c D dt : ℝ) (hdt : 0 ≤ dt) (hD : 0 ≤ D)
    {n : ℕ} (θhat : Fin (n + 1) → ℝ) (ξ : ℝ) :
    eulerMaruyamaStep c D dt θhat ξ =
      ProbabilityTheory.eulerMaruyamaStep
        (measureDrift c π (discreteEmpOcc θhat)) (fun _ ↦ Real.sqrt D)
        (θhat ⟨n, Nat.lt_succ_self n⟩) dt (Real.sqrt dt * ξ) := by
  have hsqrt : Real.sqrt (dt * D) = Real.sqrt dt * Real.sqrt D := by
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
    rw [Real.sq_sqrt (mul_nonneg hdt hD), mul_pow, Real.sq_sqrt hdt, Real.sq_sqrt hD]
  rw [eulerMaruyamaStep_apply, ProbabilityTheory.eulerMaruyamaStep_apply,
    measureDrift_discreteEmpOcc_eq, hsqrt]
  ring

/-- Normalized Brownian increments `ξ_n = (W_{t_{n+1}} - W_{t_n}) / √(t_{n+1} - t_n)` are
standard Gaussian random variables `𝒩(0, 1)` with expectation `0` and variance `1`
(Eq. (125), `:1083–1085`). -/
theorem emNoise_hasLaw_standardNormal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) {s t : ℝ≥0} (hst : s < t) :
    let ξ : Ω → ℝ := fun ω ↦ (Real.sqrt ((t : ℝ) - s))⁻¹ * (W t ω - W s ω)
    HasLaw ξ (gaussianReal 0 1) P ∧ ∫ ω, ξ ω ∂P = 0 ∧ variance ξ P = 1 := by
  intro ξ
  have : IsProbabilityMeasure P :=
    (hW.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hdt : 0 < (t : ℝ) - s := sub_pos.mpr hst
  have hsub : HasLaw (W t - W s) (gaussianReal 0 (t - s)) P :=
    hW.toIsPreBrownianReal.hasLaw_sub_of_le hst.le
  have hmul := gaussianReal_const_mul hsub (Real.sqrt ((t : ℝ) - s))⁻¹
  have hv : NNReal.mk (((Real.sqrt ((t : ℝ) - s))⁻¹) ^ 2) (sq_nonneg _) * (t - s) = 1 := by
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_sub hst.le, NNReal.coe_one, inv_pow,
      Real.sq_sqrt hdt.le, inv_mul_cancel₀ hdt.ne']
  rw [mul_zero, hv] at hmul
  have hξ_law : HasLaw ξ (gaussianReal 0 1) P := hmul
  have hint : ∫ ω, ξ ω ∂P = 0 := by
    rw [← integral_id_gaussianReal (μ := 0) (v := 1), ← hξ_law.map_eq]
    exact (integral_map hξ_law.aemeasurable aestronglyMeasurable_id).symm
  have hvar : variance ξ P = 1 := by
    rw [hξ_law.variance_eq, variance_id_gaussianReal]; simp
  exact ⟨hξ_law, hint, hvar⟩

/-- Independence of non-overlapping normalized Euler–Maruyama Gaussian increments
`ξ_m` and `ξ_n` for `t₀ ≤ t₁ ≤ t₂ ≤ t₃` (`:1085`), via `ProbabilityTheory.indepFun_past_sub`. -/
theorem emNoise_indepFun {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {t₀ t₁ t₂ t₃ : ℝ≥0} (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) :
    IndepFun
      (fun ω ↦ (Real.sqrt ((t₁ : ℝ) - t₀))⁻¹ * (W t₁ ω - W t₀ ω))
      (fun ω ↦ (Real.sqrt ((t₃ : ℝ) - t₂))⁻¹ * (W t₃ ω - W t₂ ω)) P := by
  have hm0 : StronglyMeasurable[ℱ t₂] (W t₀) :=
    (hW.adapted.stronglyAdapted t₀).mono (ℱ.mono (h01.trans h12))
  have hm1 : StronglyMeasurable[ℱ t₂] (W t₁) :=
    (hW.adapted.stronglyAdapted t₁).mono (ℱ.mono h12)
  have hsub_indep : IndepFun (W t₁ - W t₀) (W t₃ - W t₂) P :=
    ProbabilityTheory.indepFun_past_sub hW h23 (hm1.sub hm0)
  exact hsub_indep.comp (measurable_const_mul _) (measurable_const_mul _)

/-- Literal Appendix D empirical occupation measure `ρ̂_n` (Eq. (124), `:1077–1079`). -/
@[nolint defsWithUnderscore]
def paperDiscreteEmpOcc (n : ℕ) (θhat : ℕ → ℝ) : Measure ℝ :=
  if n = 0 then Measure.dirac 0
  else ((n : ℝ≥0)⁻¹ : ℝ≥0∞) • ∑ l ∈ Finset.range n, Measure.dirac (θhat l)

/-- Unfolding of `paperDiscreteEmpOcc`. -/
theorem paperDiscreteEmpOcc_def (n : ℕ) (θhat : ℕ → ℝ) :
    paperDiscreteEmpOcc n θhat =
      if n = 0 then Measure.dirac 0
      else ((n : ℝ≥0)⁻¹ : ℝ≥0∞) • ∑ l ∈ Finset.range n, Measure.dirac (θhat l) := by rfl

/-- Bridge from `paperDiscreteEmpOcc (m + 1)` to `Fin (m + 1)`-indexed `discreteEmpOcc`. -/
theorem paperDiscreteEmpOcc_succ (m : ℕ) (θhat : ℕ → ℝ) :
    paperDiscreteEmpOcc (m + 1) θhat = discreteEmpOcc (fun l : Fin (m + 1) ↦ θhat l) := by
  rw [paperDiscreteEmpOcc, discreteEmpOcc,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
  congr 1; exact (Fin.sum_univ_eq_sum_range _ (m + 1)).symm

/-- `paperDiscreteEmpOcc n θhat` is a probability measure on `ℝ` (`:1087`). -/
theorem isProbabilityMeasure_paperDiscreteEmpOcc (n : ℕ) (θhat : ℕ → ℝ) :
    IsProbabilityMeasure (paperDiscreteEmpOcc n θhat) := by
  rcases n with _ | m
  · rw [paperDiscreteEmpOcc, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; infer_instance
  · rw [paperDiscreteEmpOcc_succ]; exact isProbabilityMeasure_discreteEmpOcc _

/-- Drift evaluation against `paperDiscreteEmpOcc n θhat` for `0 < n` (Eq. (123), `:1072`). -/
theorem measureDrift_paperDiscreteEmpOcc_eq (c : ℝ) {n : ℕ} (hn : 0 < n) (θhat : ℕ → ℝ)
    (x : ℝ) :
    measureDrift c π (paperDiscreteEmpOcc n θhat) x =
      (1 / (n : ℝ)) * ∑ l ∈ Finset.range n, 2 * c * Real.sin (θhat l - x) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [paperDiscreteEmpOcc_succ, measureDrift_discreteEmpOcc_eq]
  congr 1; exact Fin.sum_univ_eq_sum_range (fun l ↦ 2 * c * Real.sin (θhat l - x)) (m + 1)

/-- Literal Appendix D Euler–Maruyama step at `n` (Eq. (123), `:1072`; `+measureDrift` since
`measureDrift c π` absorbs `-1` via `sin(θ - x + π) = -sin(θ - x)`). -/
@[nolint defsWithUnderscore]
def paperEulerMaruyamaStep (c D dt : ℝ) (n : ℕ) (θhat : ℕ → ℝ) (ξ : ℝ) : ℝ :=
  θhat n + Real.sqrt (dt * D) * ξ +
    dt * measureDrift c π (paperDiscreteEmpOcc n θhat) (θhat n)

/-- Pointwise unfolding of `paperEulerMaruyamaStep`. -/
@[simp] theorem paperEulerMaruyamaStep_apply (c D dt : ℝ) (n : ℕ) (θhat : ℕ → ℝ) (ξ : ℝ) :
    paperEulerMaruyamaStep c D dt n θhat ξ = θhat n + Real.sqrt (dt * D) * ξ +
      dt * measureDrift c π (paperDiscreteEmpOcc n θhat) (θhat n) := by rfl

/-- Finite-sum evaluation of `paperEulerMaruyamaStep` for `0 < n` (`:1072`). -/
theorem paperEulerMaruyamaStep_eq_sum (c D dt : ℝ) {n : ℕ} (hn : 0 < n) (θhat : ℕ → ℝ) (ξ : ℝ) :
    paperEulerMaruyamaStep c D dt n θhat ξ = θhat n + Real.sqrt (dt * D) * ξ +
      dt * ((1 / (n : ℝ)) * ∑ l ∈ Finset.range n, 2 * c * Real.sin (θhat l - θhat n)) := by
  rw [paperEulerMaruyamaStep_apply, measureDrift_paperDiscreteEmpOcc_eq c hn θhat (θhat n)]

end Papers.arxiv_2406_15561
