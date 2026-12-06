module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Benson, Justin T. Webster, "Resonance
   and Periodic Solutions for Harmonic Oscillators with General Forcing", arXiv:2407.17144 (v1),
   https://arxiv.org/abs/2407.17144v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.Quasiperiodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Undamped Sinusoidal Harmonic Oscillators

Classical $C^2$ theory of undamped harmonic oscillators with sinusoidal forcing, covering
homogeneous energy conservation and well-posedness, non-resonant beats, the limit to resonance,
periodicity dichotomies (including the forcing-period uniqueness criterion), resonant unbounded
response, and concrete resonant and non-resonant sine-forced examples. All results are proved
under standard Lean axioms.

## Main declarations

* `homogeneousOscillator`, `homogeneousOscillator_def`, `homogeneousOscillator_zero`,
  `deriv_homogeneousOscillator`, `deriv_homogeneousOscillator_zero`,
  `contDiff_homogeneousOscillator`, `homogeneousOscillator_ode`,
  `homogeneous_oscillator_energy_eq`, `eq_homogeneousOscillator_of_ode`,
  `lipschitz_homogeneousOscillator`
* `sinusoidalParticular`, `sinusoidalParticular_def`, `sinusoidalParticular_zero`,
  `sinusoidalOscillator`, `sinusoidalOscillator_def`, `sinusoidalOscillator_zero`,
  `deriv_sinusoidalParticular_zero`, `contDiff_sinusoidalParticular`,
  `contDiff_sinusoidalOscillator`, `deriv_sinusoidalOscillator_zero`,
  `sinusoidalParticular_ode`, `sinusoidalOscillator_ode`, `eq_sinusoidalOscillator_of_ode`,
  `sinusoidalOscillator_bounded`, `sinusoidalParticular_eq_beat`,
  `tendsto_sinusoidalParticular_resonance`, `sinusoidalOscillator_specialIC_eq`,
  `periodic_sinusoidalOscillator_specialIC`,
  `periodic_sinusoidalOscillator_forcing_period_unique_of_not_nat_mul`,
  `unique_forcing_period_when_forcing_freq_double_natural`,
  `periodic_sinusoidalOscillator_forcing_period_of_nat_mul`,
  `isPosPeriodic_sinusoidalOscillator_iff`
* `resonantCosParticular`, `resonantCosParticular_def`, `resonantCosParticular_zero`,
  `resonantCosOscillator`, `resonantCosOscillator_def`, `resonantCosOscillator_zero`,
  `deriv_resonantCosParticular_zero`, `contDiff_resonantCosParticular`,
  `contDiff_resonantCosOscillator`, `deriv_resonantCosOscillator_zero`,
  `resonantCosParticular_ode`, `resonantCosOscillator_ode`, `eq_resonantCosOscillator_of_ode`,
  `resonantCosOscillator_unbounded`, `not_isPosPeriodic_resonantCosOscillator`,
  `not_periodic_on_nonneg_resonantCosOscillator`, `sineResonantExample_unique_solution`,
  `sineResonantExample_unbounded`, `sineNonResonantExample_unique_solution`,
  `sineNonResonantExample_bounded`, `sineNonResonantExample_periodic`

## Source correspondence

* Isaac Benson and Justin T. Webster, *Resonance and Periodic Solutions for Harmonic Oscillators
  with General Forcing*, arXiv:2407.17144 (v1), Sections 2.1–2.2:
  * Homogeneous oscillator, energy identity, and well-posedness: Eq. (2.4)
  * Non-resonant sinusoidal forcing, beats, and limit to resonance: Eqs. (2.1), (2.8)
  * Resonant sinusoidal forcing and concrete sine examples: Eq. (2.9)

## Formalization Notes

* In `arXiv:2407.17144` (v1), Section 2.2, the parenthetical remark regarding uniqueness of
  `(2 * π / ω)`-periodic solutions states that if `ω` is an integer multiple of `ω₀`, there are
  infinitely many solutions of period `2 * π / ω`. In fact, in the non-resonant regime `ω ≠ ω₀`,
  infinitely many `(2 * π / ω)`-periodic solutions arise when `ω₀ = k * ω` for an integer `k ≥ 2`
  (`periodic_sinusoidalOscillator_forcing_period_of_nat_mul`; at `k = 1`, `ω = ω₀` is resonant and
  no periodic solution exists for `A₀ > 0`); when `ω` is an integer multiple of `ω₀` strictly
  greater than `ω₀`, the forcing-period solution is unique. The theorem
  `unique_forcing_period_when_forcing_freq_double_natural` exhibits this for `ω₀ = 1`, `ω = 2`
  (`ω = 2 * ω₀`), and `A₀ = 1`, where `(x₀, x₁) = (-(1 / 3), 0)` is the unique initial data
  yielding a `(2 * π / 2)`-periodic solution.
-/

namespace Papers.arxiv_2407_17144

open scoped Topology
open Filter MeasureTheory Set

public section

/-! ### Private helpers -/

private lemma differentiable_of_contDiff_two {x : ℝ → ℝ} (hx : ContDiff ℝ 2 x) :
    Differentiable ℝ x ∧ Differentiable ℝ (deriv x) :=
  ⟨hx.differentiable (by decide),
   (hx.iterate_deriv' 1 1 : ContDiff ℝ 1 (deriv x)).differentiable (by decide)⟩

private lemma hasDerivAt_const_mul_cos (c ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Real.cos (ω * s)) (-c * ω * Real.sin (ω * t)) t := by
  convert ((hasDerivAt_const_mul ω).cos).const_mul c using 1; ring

private lemma hasDerivAt_const_mul_sin (c ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Real.sin (ω * s)) (c * ω * Real.cos (ω * t)) t := by
  convert ((hasDerivAt_const_mul ω).sin).const_mul c using 1; ring

private lemma second_order_diff_ode {x₁ x₂ : ℝ → ℝ} (hx₁ : ContDiff ℝ 2 x₁)
    (hx₂ : ContDiff ℝ 2 x₂) (d ω₀ : ℝ) {f₁ f₂ : ℝ → ℝ}
    (h₁ : ∀ t, deriv (deriv x₁) t + d * deriv x₁ t + ω₀ ^ 2 * x₁ t = f₁ t)
    (h₂ : ∀ t, deriv (deriv x₂) t + d * deriv x₂ t + ω₀ ^ 2 * x₂ t = f₂ t) (t : ℝ) :
    deriv (deriv (fun s ↦ x₁ s - x₂ s)) t + d * deriv (fun s ↦ x₁ s - x₂ s) t +
      ω₀ ^ 2 * (x₁ t - x₂ t) = f₁ t - f₂ t := by
  obtain ⟨d10, d11⟩ := differentiable_of_contDiff_two hx₁
  obtain ⟨d20, d21⟩ := differentiable_of_contDiff_two hx₂
  rw [show deriv (fun s ↦ x₁ s - x₂ s) = fun s ↦ deriv x₁ s - deriv x₂ s from
      funext fun s ↦ deriv_fun_sub (d10 s) (d20 s), deriv_fun_sub (d11 t) (d21 t)]
  linarith [h₁ t, h₂ t]

private lemma second_order_add_ode {x₁ x₂ : ℝ → ℝ} (hx₁ : ContDiff ℝ 2 x₁)
    (hx₂ : ContDiff ℝ 2 x₂) (d ω₀ : ℝ) {f₁ f₂ : ℝ → ℝ}
    (h₁ : ∀ t, deriv (deriv x₁) t + d * deriv x₁ t + ω₀ ^ 2 * x₁ t = f₁ t)
    (h₂ : ∀ t, deriv (deriv x₂) t + d * deriv x₂ t + ω₀ ^ 2 * x₂ t = f₂ t) (t : ℝ) :
    deriv (deriv (fun s ↦ x₁ s + x₂ s)) t + d * deriv (fun s ↦ x₁ s + x₂ s) t +
      ω₀ ^ 2 * (x₁ t + x₂ t) = f₁ t + f₂ t := by
  obtain ⟨d10, d11⟩ := differentiable_of_contDiff_two hx₁
  obtain ⟨d20, d21⟩ := differentiable_of_contDiff_two hx₂
  rw [show deriv (fun s ↦ x₁ s + x₂ s) = fun s ↦ deriv x₁ s + deriv x₂ s from
      funext fun s ↦ deriv_fun_add (d10 s) (d20 s), deriv_fun_add (d11 t) (d21 t)]
  linarith [h₁ t, h₂ t]

private lemma eq_zero_of_energy_sum_zero {ω₀ a b : ℝ} (hω₀ : ω₀ ≠ 0)
    (h : ω₀ ^ 2 * a ^ 2 + b ^ 2 = 0) : a = 0 := by
  have hz : ω₀ ^ 2 * a ^ 2 = 0 := by
    linarith [mul_nonneg (sq_nonneg ω₀) (sq_nonneg a), sq_nonneg b]
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hω₀))

private lemma unique_of_ode_sol {x x_sol : ℝ → ℝ} {ω₀ : ℝ} {f : ℝ → ℝ} (hω₀ : ω₀ ≠ 0)
    (hx : ContDiff ℝ 2 x) (hsol : ContDiff ℝ 2 x_sol)
    (hx_ode : ∀ t, deriv (deriv x) t + ω₀ ^ 2 * x t = f t)
    (hsol_ode : ∀ t, deriv (deriv x_sol) t + ω₀ ^ 2 * x_sol t = f t)
    (h0 : x 0 = x_sol 0) (h1 : deriv x 0 = deriv x_sol 0) (t : ℝ) : x t = x_sol t := by
  let y : ℝ → ℝ := fun s ↦ x s - x_sol s
  obtain ⟨hdx, _⟩ := differentiable_of_contDiff_two hx
  obtain ⟨hds, _⟩ := differentiable_of_contDiff_two hsol
  obtain ⟨hx0, hx1⟩ := differentiable_of_contDiff_two (hx.sub hsol)
  have hderiv : ∀ s, HasDerivAt (fun u ↦ ω₀ ^ 2 * (y u) ^ 2 + (deriv y u) ^ 2) 0 s := fun s ↦ by
    convert ((hx0 s).hasDerivAt.fun_pow 2).const_mul (ω₀ ^ 2) |>.add
      ((hx1 s).hasDerivAt.fun_pow 2) using 1
    have hs := second_order_diff_ode hx hsol 0 ω₀ (fun u ↦ by simpa using hx_ode u)
      (fun u ↦ by simpa using hsol_ode u) s
    simp only [zero_mul, add_zero] at hs; linear_combination -2 * deriv y s * hs
  have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
    (fun u ↦ (hderiv u).deriv) t 0
  rw [show y 0 = 0 from sub_eq_zero.mpr h0,
    show deriv y 0 = 0 from by rw [deriv_fun_sub (hdx 0) (hds 0), h1, sub_self]] at hconst
  exact sub_eq_zero.mp (eq_zero_of_energy_sum_zero hω₀ (by simpa [y] using hconst))

/-! ### Section 2.1: Undamped homogeneous oscillator and energy identity -/

/-- Classical displacement of the undamped homogeneous harmonic oscillator with natural angular
frequency `ω₀` and initial data `(x₀, x₁)` at `t = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def homogeneousOscillator (ω₀ x₀ x₁ t : ℝ) : ℝ :=
  x₀ * Real.cos (ω₀ * t) + (x₁ / ω₀) * Real.sin (ω₀ * t)

/-- Defining formula for `homogeneousOscillator`. -/
lemma homogeneousOscillator_def (ω₀ x₀ x₁ t : ℝ) :
    homogeneousOscillator ω₀ x₀ x₁ t =
      x₀ * Real.cos (ω₀ * t) + (x₁ / ω₀) * Real.sin (ω₀ * t) := by
  unfold homogeneousOscillator; rfl

@[simp] lemma homogeneousOscillator_zero (ω₀ x₀ x₁ : ℝ) :
    homogeneousOscillator ω₀ x₀ x₁ 0 = x₀ := by simp [homogeneousOscillator_def]

private lemma hasDerivAt_homogeneousOscillator (ω₀ x₀ x₁ t : ℝ) :
    HasDerivAt (homogeneousOscillator ω₀ x₀ x₁)
      (-x₀ * ω₀ * Real.sin (ω₀ * t) + (x₁ / ω₀) * ω₀ * Real.cos (ω₀ * t)) t :=
  (hasDerivAt_const_mul_cos x₀ ω₀ t).add (hasDerivAt_const_mul_sin (x₁ / ω₀) ω₀ t)

/-- Derivative of `homogeneousOscillator ω₀ x₀ x₁` at any `t` when `ω₀ ≠ 0`. -/
lemma deriv_homogeneousOscillator {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (x₀ x₁ t : ℝ) :
    deriv (homogeneousOscillator ω₀ x₀ x₁) t =
      -x₀ * ω₀ * Real.sin (ω₀ * t) + x₁ * Real.cos (ω₀ * t) := by
  rw [(hasDerivAt_homogeneousOscillator ω₀ x₀ x₁ t).deriv, div_mul_cancel₀ _ hω₀]

@[simp] lemma deriv_homogeneousOscillator_zero {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (x₀ x₁ : ℝ) :
    deriv (homogeneousOscillator ω₀ x₀ x₁) 0 = x₁ := by simp [deriv_homogeneousOscillator hω₀]

/-- `homogeneousOscillator ω₀ x₀ x₁` is smooth (`C^n` for every `n`). -/
theorem contDiff_homogeneousOscillator (n : WithTop ℕ∞) (ω₀ x₀ x₁ : ℝ) :
    ContDiff ℝ n (homogeneousOscillator ω₀ x₀ x₁) :=
  (contDiff_const.mul (contDiff_const.mul contDiff_id).cos).add
    (contDiff_const.mul (contDiff_const.mul contDiff_id).sin)

/-- `homogeneousOscillator ω₀ x₀ x₁` solves `x'' + ω₀^2 x = 0` when `ω₀ ≠ 0`. -/
theorem homogeneousOscillator_ode {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (x₀ x₁ t : ℝ) :
    deriv (deriv (homogeneousOscillator ω₀ x₀ x₁)) t +
      ω₀ ^ 2 * homogeneousOscillator ω₀ x₀ x₁ t = 0 := by
  have hd1 : deriv (homogeneousOscillator ω₀ x₀ x₁) =
      fun s ↦ -x₀ * ω₀ * Real.sin (ω₀ * s) + x₁ * Real.cos (ω₀ * s) :=
    funext fun s ↦ deriv_homogeneousOscillator hω₀ x₀ x₁ s
  have hd2 :=
    (hasDerivAt_const_mul_sin (-x₀ * ω₀) ω₀ t).fun_add (hasDerivAt_const_mul_cos x₁ ω₀ t)
  change deriv (deriv (homogeneousOscillator ω₀ x₀ x₁)) t + _ = _
  rw [hd1, hd2.deriv, homogeneousOscillator_def]; field_simp [hω₀]; ring

/-- **Homogeneous energy conservation identity**: any `C^2` solution `x` to `x'' + ω₀^2 x = 0`
preserves `ω₀^2 * (x t)^2 + (x' t)^2` for all `t : ℝ`. -/
theorem homogeneous_oscillator_energy_eq {x : ℝ → ℝ} {ω₀ : ℝ} (hx : ContDiff ℝ 2 x)
    (hode : ∀ t, deriv (deriv x) t + ω₀ ^ 2 * x t = 0) (t : ℝ) :
    ω₀ ^ 2 * (x t) ^ 2 + (deriv x t) ^ 2 = ω₀ ^ 2 * (x 0) ^ 2 + (deriv x 0) ^ 2 := by
  obtain ⟨hx0, hx1⟩ := differentiable_of_contDiff_two hx
  have hderiv : ∀ s, HasDerivAt (fun u ↦ ω₀ ^ 2 * (x u) ^ 2 + (deriv x u) ^ 2) 0 s := fun s ↦ by
    convert ((hx0 s).hasDerivAt.fun_pow 2).const_mul (ω₀ ^ 2) |>.add
      ((hx1 s).hasDerivAt.fun_pow 2) using 1
    have hs := hode s; linear_combination -2 * deriv x s * hs
  exact is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
    (fun u ↦ (hderiv u).deriv) t 0

/-- Uniqueness of classical `C^2` solutions to the undamped homogeneous harmonic oscillator Cauchy
problem when `ω₀ ≠ 0`. -/
theorem eq_homogeneousOscillator_of_ode {x : ℝ → ℝ} {ω₀ x₀ x₁ : ℝ} (hω₀ : ω₀ ≠ 0)
    (hx : ContDiff ℝ 2 x) (hode : ∀ t, deriv (deriv x) t + ω₀ ^ 2 * x t = 0)
    (hx0 : x 0 = x₀) (hx1 : deriv x 0 = x₁) (t : ℝ) :
    x t = homogeneousOscillator ω₀ x₀ x₁ t :=
  unique_of_ode_sol hω₀ hx (contDiff_homogeneousOscillator 2 ω₀ x₀ x₁) hode
    (homogeneousOscillator_ode hω₀ x₀ x₁) (by simp [hx0])
    (by simp [hx1, deriv_homogeneousOscillator_zero hω₀]) t

/-- Continuous (Lipschitz) dependence of the undamped homogeneous oscillator on initial data
`(x₀, x₁)`, deduced from the energy identity (`0 < ω₀`). -/
theorem lipschitz_homogeneousOscillator {ω₀ : ℝ} (hω₀ : 0 < ω₀) (x₀ y₀ x₁ y₁ t : ℝ) :
    |homogeneousOscillator ω₀ x₀ x₁ t - homogeneousOscillator ω₀ y₀ y₁ t| ≤
      Real.sqrt ((x₀ - y₀) ^ 2 + ((x₁ - y₁) / ω₀) ^ 2) := by
  rw [show homogeneousOscillator ω₀ x₀ x₁ t - homogeneousOscillator ω₀ y₀ y₁ t =
      homogeneousOscillator ω₀ (x₀ - y₀) (x₁ - y₁) t by simp [homogeneousOscillator_def]; ring]
  have hE := homogeneous_oscillator_energy_eq
    (contDiff_homogeneousOscillator 2 ω₀ (x₀ - y₀) (x₁ - y₁))
    (homogeneousOscillator_ode hω₀.ne' (x₀ - y₀) (x₁ - y₁)) t
  simp only [homogeneousOscillator_zero, deriv_homogeneousOscillator_zero hω₀.ne'] at hE
  have hle : ω₀ ^ 2 * (homogeneousOscillator ω₀ (x₀ - y₀) (x₁ - y₁) t) ^ 2 ≤
      ω₀ ^ 2 * (x₀ - y₀) ^ 2 + (x₁ - y₁) ^ 2 := by
    linarith [sq_nonneg (deriv (homogeneousOscillator ω₀ (x₀ - y₀) (x₁ - y₁)) t)]
  have hdiv := div_le_div_of_nonneg_right hle (sq_pos_of_pos hω₀).le
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hω₀.ne'), add_div,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hω₀.ne'), ← div_pow] at hdiv
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hdiv

/-! ### Section 2.1–2.2: Non-resonant sinusoidal forcing, beats, and periodicity -/

/-- Particular solution with zero initial position and velocity for the non-resonant sinusoidal
oscillator `x'' + ω₀^2 x = A₀ cos(ω t)` when `ω ≠ ω₀`. -/
@[nolint defsWithUnderscore]
noncomputable def sinusoidalParticular (ω₀ ω A₀ t : ℝ) : ℝ :=
  (A₀ / (ω₀ ^ 2 - ω ^ 2)) * (Real.cos (ω * t) - Real.cos (ω₀ * t))

/-- Defining formula for `sinusoidalParticular`. -/
lemma sinusoidalParticular_def (ω₀ ω A₀ t : ℝ) :
    sinusoidalParticular ω₀ ω A₀ t =
      (A₀ / (ω₀ ^ 2 - ω ^ 2)) * (Real.cos (ω * t) - Real.cos (ω₀ * t)) := by
  unfold sinusoidalParticular; rfl

@[simp] lemma sinusoidalParticular_zero (ω₀ ω A₀ : ℝ) :
    sinusoidalParticular ω₀ ω A₀ 0 = 0 := by simp [sinusoidalParticular_def]

/-- Full Cauchy solution to `x'' + ω₀^2 x = A₀ cos(ω t)` with initial data `(x₀, x₁)` in the
non-resonant regime `ω ≠ ω₀`. -/
@[nolint defsWithUnderscore]
noncomputable def sinusoidalOscillator (ω₀ ω A₀ x₀ x₁ t : ℝ) : ℝ :=
  homogeneousOscillator ω₀ x₀ x₁ t + sinusoidalParticular ω₀ ω A₀ t

/-- Defining formula for `sinusoidalOscillator`. -/
lemma sinusoidalOscillator_def (ω₀ ω A₀ x₀ x₁ t : ℝ) :
    sinusoidalOscillator ω₀ ω A₀ x₀ x₁ t =
      homogeneousOscillator ω₀ x₀ x₁ t + sinusoidalParticular ω₀ ω A₀ t := by
  unfold sinusoidalOscillator; rfl

@[simp] lemma sinusoidalOscillator_zero (ω₀ ω A₀ x₀ x₁ : ℝ) :
    sinusoidalOscillator ω₀ ω A₀ x₀ x₁ 0 = x₀ := by simp [sinusoidalOscillator_def]

private lemma hasDerivAt_sinusoidalParticular (ω₀ ω A₀ t : ℝ) :
    HasDerivAt (sinusoidalParticular ω₀ ω A₀)
      ((A₀ / (ω₀ ^ 2 - ω ^ 2)) * (-ω * Real.sin (ω * t) + ω₀ * Real.sin (ω₀ * t))) t := by
  have h1 := (hasDerivAt_const_mul ω (x := t)).cos
  have h2 := (hasDerivAt_const_mul ω₀ (x := t)).cos
  change HasDerivAt
    (fun s : ℝ ↦ (A₀ / (ω₀ ^ 2 - ω ^ 2)) * (Real.cos (ω * s) - Real.cos (ω₀ * s))) _ t
  convert (h1.fun_sub h2).const_mul (A₀ / (ω₀ ^ 2 - ω ^ 2)) using 1; ring

@[simp] lemma deriv_sinusoidalParticular_zero (ω₀ ω A₀ : ℝ) :
    deriv (sinusoidalParticular ω₀ ω A₀) 0 = 0 := by
  rw [(hasDerivAt_sinusoidalParticular ω₀ ω A₀ 0).deriv]; simp

/-- `sinusoidalParticular ω₀ ω A₀` is smooth (`C^n` for every `n`). -/
theorem contDiff_sinusoidalParticular (n : WithTop ℕ∞) (ω₀ ω A₀ : ℝ) :
    ContDiff ℝ n (sinusoidalParticular ω₀ ω A₀) :=
  contDiff_const.mul
    ((contDiff_const.mul contDiff_id).cos.sub (contDiff_const.mul contDiff_id).cos)

/-- `sinusoidalOscillator ω₀ ω A₀ x₀ x₁` is smooth (`C^n` for every `n`). -/
theorem contDiff_sinusoidalOscillator (n : WithTop ℕ∞) (ω₀ ω A₀ x₀ x₁ : ℝ) :
    ContDiff ℝ n (sinusoidalOscillator ω₀ ω A₀ x₀ x₁) :=
  (contDiff_homogeneousOscillator n ω₀ x₀ x₁).add (contDiff_sinusoidalParticular n ω₀ ω A₀)

@[simp] lemma deriv_sinusoidalOscillator_zero {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (ω A₀ x₀ x₁ : ℝ) :
    deriv (sinusoidalOscillator ω₀ ω A₀ x₀ x₁) 0 = x₁ := by
  have heq : sinusoidalOscillator ω₀ ω A₀ x₀ x₁ =
      fun t ↦ homogeneousOscillator ω₀ x₀ x₁ t + sinusoidalParticular ω₀ ω A₀ t := rfl
  rw [heq, deriv_fun_add (hasDerivAt_homogeneousOscillator ω₀ x₀ x₁ 0).differentiableAt
    (hasDerivAt_sinusoidalParticular ω₀ ω A₀ 0).differentiableAt,
    deriv_homogeneousOscillator_zero hω₀, deriv_sinusoidalParticular_zero, add_zero]

/-- `sinusoidalParticular` solves `x'' + ω₀^2 x = A₀ cos(ω t)` when `ω₀^2 - ω^2 ≠ 0`. -/
theorem sinusoidalParticular_ode {ω₀ ω : ℝ} (hω : ω₀ ^ 2 - ω ^ 2 ≠ 0) (A₀ t : ℝ) :
    deriv (deriv (sinusoidalParticular ω₀ ω A₀)) t +
      ω₀ ^ 2 * sinusoidalParticular ω₀ ω A₀ t = A₀ * Real.cos (ω * t) := by
  let c := A₀ / (ω₀ ^ 2 - ω ^ 2)
  have hd1 : deriv (sinusoidalParticular ω₀ ω A₀) =
      fun s ↦ (-c * ω) * Real.sin (ω * s) + (c * ω₀) * Real.sin (ω₀ * s) :=
    funext fun s ↦ by rw [(hasDerivAt_sinusoidalParticular ω₀ ω A₀ s).deriv]; simp only [c]; ring
  have hd2 :=
    (hasDerivAt_const_mul_sin (-c * ω) ω t).fun_add (hasDerivAt_const_mul_sin (c * ω₀) ω₀ t)
  rw [hd1, hd2.deriv, sinusoidalParticular_def]; simp only [c]; field_simp [hω]; ring

/-- `sinusoidalOscillator ω₀ ω A₀ x₀ x₁` solves `x'' + ω₀^2 x = A₀ cos(ω t)` when
`0 < ω₀`, `0 < ω`, and `ω ≠ ω₀`. -/
theorem sinusoidalOscillator_ode {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω) (hne : ω ≠ ω₀)
    (A₀ x₀ x₁ t : ℝ) :
    deriv (deriv (sinusoidalOscillator ω₀ ω A₀ x₀ x₁)) t +
      ω₀ ^ 2 * sinusoidalOscillator ω₀ ω A₀ x₀ x₁ t = A₀ * Real.cos (ω * t) := by
  have heq : sinusoidalOscillator ω₀ ω A₀ x₀ x₁ =
      fun s ↦ homogeneousOscillator ω₀ x₀ x₁ s + sinusoidalParticular ω₀ ω A₀ s := rfl
  have hsq : ω₀ ^ 2 - ω ^ 2 ≠ 0 := fun h0 ↦ by
    rcases mul_eq_zero.mp (show (ω₀ - ω) * (ω₀ + ω) = 0 by linarith) with h1 | h2 <;>
      [exact hne (by linarith); linarith]
  have hadd := second_order_add_ode (contDiff_homogeneousOscillator 2 ω₀ x₀ x₁)
    (contDiff_sinusoidalParticular 2 ω₀ ω A₀) 0 ω₀
    (fun s ↦ by simpa using homogeneousOscillator_ode hω₀.ne' x₀ x₁ s)
    (fun s ↦ by simpa using sinusoidalParticular_ode hsq A₀ s) t
  rw [heq]; simpa using hadd

/-- Uniqueness of classical `C^2` solutions to `x'' + ω₀^2 x = A₀ cos(ω t)` with `x 0 = x₀`,
`x' 0 = x₁` when `0 < ω₀`, `0 < ω`, and `ω ≠ ω₀`. -/
theorem eq_sinusoidalOscillator_of_ode {x : ℝ → ℝ} {ω₀ ω A₀ x₀ x₁ : ℝ} (hω₀ : 0 < ω₀)
    (hω : 0 < ω) (hne : ω ≠ ω₀) (hx : ContDiff ℝ 2 x)
    (hode : ∀ t, deriv (deriv x) t + ω₀ ^ 2 * x t = A₀ * Real.cos (ω * t))
    (hx0 : x 0 = x₀) (hx1 : deriv x 0 = x₁) (t : ℝ) :
    x t = sinusoidalOscillator ω₀ ω A₀ x₀ x₁ t :=
  unique_of_ode_sol hω₀.ne' hx (contDiff_sinusoidalOscillator 2 ω₀ ω A₀ x₀ x₁) hode
    (sinusoidalOscillator_ode hω₀ hω hne A₀ x₀ x₁) (by simp [hx0])
    (by simp [hx1, deriv_sinusoidalOscillator_zero hω₀.ne']) t

/-- Every non-resonant sinusoidal oscillator solution is globally bounded on `ℝ`. -/
theorem sinusoidalOscillator_bounded (ω₀ ω A₀ x₀ x₁ : ℝ) :
    ∃ M : ℝ, ∀ t : ℝ, |sinusoidalOscillator ω₀ ω A₀ x₀ x₁ t| ≤ M := by
  refine ⟨|x₀| + |x₁ / ω₀| + |A₀ / (ω₀ ^ 2 - ω ^ 2)| * 2, fun t ↦ ?_⟩
  rw [sinusoidalOscillator_def, homogeneousOscillator_def, sinusoidalParticular_def]
  have h1 : |x₀ * Real.cos (ω₀ * t)| ≤ |x₀| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 : |(x₁ / ω₀) * Real.sin (ω₀ * t)| ≤ |x₁ / ω₀| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have h3 : |(A₀ / (ω₀ ^ 2 - ω ^ 2)) * (Real.cos (ω * t) - Real.cos (ω₀ * t))| ≤
      |A₀ / (ω₀ ^ 2 - ω ^ 2)| * 2 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
      linarith [Real.abs_cos_le_one (ω * t), Real.abs_cos_le_one (ω₀ * t)])) (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)

/-- **Beat / amplitude-modulation identity**: the zero-initial-data particular solution decomposes
as a product of slow-envelope and fast-oscillation sine waves. -/
theorem sinusoidalParticular_eq_beat (ω₀ ω A₀ t : ℝ) :
    sinusoidalParticular ω₀ ω A₀ t =
      (2 * A₀ / (ω₀ ^ 2 - ω ^ 2)) * Real.sin ((ω₀ - ω) / 2 * t) *
        Real.sin ((ω₀ + ω) / 2 * t) := by
  rw [sinusoidalParticular_def, Real.cos_sub_cos,
    show (ω * t + ω₀ * t) / 2 = (ω₀ + ω) / 2 * t by ring,
    show (ω * t - ω₀ * t) / 2 = -((ω₀ - ω) / 2 * t) by ring, Real.sin_neg]; ring

/-- **Limit to resonance**: as the forcing frequency `ω` approaches `ω₀` (`ω ≠ ω₀`, `ω₀ ≠ 0`),
the non-resonant particular solution converges pointwise to the resonant growing envelope
`(A₀ / (2 * ω₀)) * t * sin (ω₀ * t)`. -/
theorem tendsto_sinusoidalParticular_resonance {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (A₀ t : ℝ) :
    Tendsto (fun ω ↦ sinusoidalParticular ω₀ ω A₀ t) (𝓝[≠] ω₀)
      (𝓝 ((A₀ / (2 * ω₀)) * t * Real.sin (ω₀ * t))) := by
  let g : ℝ → ℝ := fun ω ↦ Real.cos (ω * t)
  have hg : HasDerivAt g (-Real.sin (ω₀ * t) * t) ω₀ :=
    (by simpa using (hasDerivAt_id ω₀).mul_const t : HasDerivAt (fun ω : ℝ ↦ ω * t) t ω₀).cos
  have hquot : Tendsto (fun ω : ℝ ↦ -(A₀ / (ω₀ + ω))) (𝓝[≠] ω₀) (𝓝 (-(A₀ / (2 * ω₀)))) := by
    have hsum : ω₀ + ω₀ ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hω₀
    have hcont : ContinuousAt (fun ω : ℝ ↦ -(A₀ / (ω₀ + ω))) ω₀ :=
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) hsum).neg
    simpa [two_mul] using hcont.continuousWithinAt.tendsto
  have hprod := hquot.mul hg.tendsto_slope
  rw [show -(A₀ / (2 * ω₀)) * (-Real.sin (ω₀ * t) * t) =
      (A₀ / (2 * ω₀)) * t * Real.sin (ω₀ * t) by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  rw [sinusoidalParticular_def, slope_def_field]
  simp only [g, show ω₀ ^ 2 - ω ^ 2 = (ω₀ + ω) * -(ω - ω₀) by ring]
  field_simp [sub_ne_zero.mpr hω]

/-- With the distinguished initial data `(x̃₀, 0)` where `x̃₀ = A₀ / (ω₀^2 - ω^2)`, the
homogeneous part cancels the free oscillation in `sinusoidalParticular`, leaving a pure forced
cosine response. -/
theorem sinusoidalOscillator_specialIC_eq (ω₀ ω A₀ t : ℝ) :
    sinusoidalOscillator ω₀ ω A₀ (A₀ / (ω₀ ^ 2 - ω ^ 2)) 0 t =
      (A₀ / (ω₀ ^ 2 - ω ^ 2)) * Real.cos (ω * t) := by
  simp only [sinusoidalOscillator_def, homogeneousOscillator_def, sinusoidalParticular_def]; ring

/-- In the non-resonant regime (`0 < ω₀`, `0 < ω`, `ω ≠ ω₀`), the distinguished initial data
`(A₀ / (ω₀^2 - ω^2), 0)` yields a classical solution to `x'' + ω₀^2 x = A₀ cos(ω t)` with the
forcing period `2 * π / ω`, regardless of whether `ω` and `ω₀` are commensurate. -/
theorem periodic_sinusoidalOscillator_specialIC {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω)
    (hne : ω ≠ ω₀) (A₀ : ℝ) :
    (∀ t, deriv (deriv (sinusoidalOscillator ω₀ ω A₀ (A₀ / (ω₀ ^ 2 - ω ^ 2)) 0)) t +
      ω₀ ^ 2 * sinusoidalOscillator ω₀ ω A₀ (A₀ / (ω₀ ^ 2 - ω ^ 2)) 0 t =
      A₀ * Real.cos (ω * t)) ∧
    Function.Periodic (sinusoidalOscillator ω₀ ω A₀ (A₀ / (ω₀ ^ 2 - ω ^ 2)) 0)
      (2 * Real.pi / ω) := by
  refine ⟨sinusoidalOscillator_ode hω₀ hω hne A₀ _ 0, fun t ↦ ?_⟩
  simp only [sinusoidalOscillator_specialIC_eq]
  have hmul : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by field_simp [hω.ne']
  rw [hmul, Real.cos_add_two_pi]

private lemma periodic_homogeneous_iff {ω₀ : ℝ} (hω₀ : 0 < ω₀) {P : ℝ} (c₁ c₂ : ℝ) :
    Function.Periodic (fun t ↦ c₁ * Real.cos (ω₀ * t) + c₂ * Real.sin (ω₀ * t)) P ↔
      (c₁ = 0 ∧ c₂ = 0) ∨ ∃ k : ℤ, ω₀ * P = 2 * Real.pi * k := by
  constructor
  · intro hper; by_cases hzero : c₁ = 0 ∧ c₂ = 0
    · exact Or.inl hzero
    · right
      have h0 := hper 0; have hneg := hper (-P)
      simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, zero_add] at h0
      simp only [neg_add_cancel, mul_zero, Real.cos_zero, mul_one, Real.sin_zero, add_zero] at hneg
      have hneg' : c₁ * Real.cos (ω₀ * P) - c₂ * Real.sin (ω₀ * P) = c₁ := by
        simpa [mul_neg, Real.cos_neg, Real.sin_neg, sub_eq_add_neg, mul_comm, mul_left_comm] using
          hneg.symm
      have hcos_eq : c₁ * Real.cos (ω₀ * P) = c₁ := by linarith
      have hsin_eq : c₂ * Real.sin (ω₀ * P) = 0 := by linarith
      have hcos_one : Real.cos (ω₀ * P) = 1 := by
        by_cases hc1 : c₁ = 0
        · have hc2 : c₂ ≠ 0 := fun h2 ↦ hzero ⟨hc1, h2⟩
          have hsin0 : Real.sin (ω₀ * P) = 0 := (mul_eq_zero.mp hsin_eq).resolve_left hc2
          have hcos_sq : Real.cos (ω₀ * P) ^ 2 = 1 := by
            have h0s : Real.sin (ω₀ * P) ^ 2 = 0 := by simp [hsin0]
            linarith [Real.sin_sq_add_cos_sq (ω₀ * P)]
          rcases sq_eq_one_iff.mp hcos_sq with h1 | hneg1
          · exact h1
          · exfalso
            have hper2 := hper (Real.pi / (2 * ω₀))
            have h1 : ω₀ * (Real.pi / (2 * ω₀) + P) = ω₀ * P + Real.pi / 2 := by
              field_simp [hω₀.ne']; ring
            have h2 : ω₀ * (Real.pi / (2 * ω₀)) = Real.pi / 2 := by field_simp [hω₀.ne']
            simp only [hc1, zero_mul, zero_add, h1, h2, Real.sin_add_pi_div_two, hneg1,
              Real.sin_pi_div_two, mul_one, mul_neg] at hper2
            exact hc2 (by linarith)
        · exact mul_left_cancel₀ hc1 (by simpa using hcos_eq)
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (ω₀ * P)).1 hcos_one
      exact ⟨k, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨k, hk⟩)
    · intro t; simp
    · intro t; dsimp only
      rw [show ω₀ * (t + P) = ω₀ * t + k * (2 * Real.pi) by linarith,
        Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- **Uniqueness of the forcing-period solution in the non-resonant non-integer-multiple case**:
if `0 < ω₀`, `0 < ω`, and `ω₀` is not a positive integer multiple of `ω`, then the distinguished
initial data `(A₀ / (ω₀^2 - ω^2), 0)` is the **unique** initial data yielding a
`(2 * π / ω)`-periodic solution. -/
theorem periodic_sinusoidalOscillator_forcing_period_unique_of_not_nat_mul {ω₀ ω : ℝ}
    (hω₀ : 0 < ω₀) (hω : 0 < ω) (hnot : ∀ k : ℕ, 0 < k → ω₀ ≠ (k : ℝ) * ω) (A₀ x₀ x₁ : ℝ) :
    Function.Periodic (sinusoidalOscillator ω₀ ω A₀ x₀ x₁) (2 * Real.pi / ω) ↔
      x₀ = A₀ / (ω₀ ^ 2 - ω ^ 2) ∧ x₁ = 0 := by
  have hPpos : 0 < 2 * Real.pi / ω := div_pos Real.two_pi_pos hω
  have hdecomp : sinusoidalOscillator ω₀ ω A₀ x₀ x₁ = fun t ↦
      ((x₀ - A₀ / (ω₀ ^ 2 - ω ^ 2)) * Real.cos (ω₀ * t) + (x₁ / ω₀) * Real.sin (ω₀ * t)) +
      (A₀ / (ω₀ ^ 2 - ω ^ 2)) * Real.cos (ω * t) := by
    funext t
    simp only [sinusoidalOscillator_def, homogeneousOscillator_def, sinusoidalParticular_def]; ring
  have hcos_per : Function.Periodic (fun t ↦ (A₀ / (ω₀ ^ 2 - ω ^ 2)) * Real.cos (ω * t))
      (2 * Real.pi / ω) := fun t ↦ by
    dsimp only; rw [show ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi by field_simp [hω.ne'],
      Real.cos_add_two_pi]
  have hiff : Function.Periodic (sinusoidalOscillator ω₀ ω A₀ x₀ x₁) (2 * Real.pi / ω) ↔
      Function.Periodic (fun t ↦ (x₀ - A₀ / (ω₀ ^ 2 - ω ^ 2)) * Real.cos (ω₀ * t) +
        (x₁ / ω₀) * Real.sin (ω₀ * t)) (2 * Real.pi / ω) := by
    rw [hdecomp]; constructor <;> intro h t <;> linarith [h t, hcos_per t]
  rw [hiff, periodic_homogeneous_iff hω₀]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨k, hk⟩)
    · exact ⟨sub_eq_zero.mp h1, (div_eq_zero_iff.mp h2).resolve_right hω₀.ne'⟩
    · exfalso
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        have hpos : 0 < ω₀ * (2 * Real.pi / ω) := mul_pos hω₀ hPpos
        rw [hk] at hpos; exact (mul_pos_iff_of_pos_left Real.two_pi_pos).mp hpos
      have hkZ : (0 : ℤ) < k := by exact_mod_cast hk_pos
      lift k to ℕ using hkZ.le
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      have hmul := congrArg (fun u ↦ u * (ω / (2 * Real.pi))) hk
      exact hnot k (by exact_mod_cast hkZ) (by
        calc ω₀ = (ω₀ * (2 * Real.pi / ω)) * (ω / (2 * Real.pi)) := by field_simp [hω.ne', hpi]
          _ = (2 * Real.pi * (k : ℝ)) * (ω / (2 * Real.pi)) := hmul
          _ = (k : ℝ) * ω := by field_simp [hpi])
  · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨by ring, by simp⟩

/-- Counterexample showing that taking `ω` to be an integer multiple of `ω₀` does not yield
infinitely many `(2 * π / ω)`-periodic solutions: for `ω₀ = 1`, `ω = 2` (so `ω = 2 * ω₀`), and
`A₀ = 1`, `(x₀, x₁) = (-(1 / 3), 0)` is the unique initial data with a `(2 * π / 2)`-periodic
solution. -/
theorem unique_forcing_period_when_forcing_freq_double_natural (x₀ x₁ : ℝ) :
    Function.Periodic (sinusoidalOscillator 1 2 1 x₀ x₁) (2 * Real.pi / 2) ↔
      x₀ = -(1 / 3) ∧ x₁ = 0 := by
  have hnot : ∀ k : ℕ, 0 < k → (1 : ℝ) ≠ (k : ℝ) * 2 := fun k hk h ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hiff := periodic_sinusoidalOscillator_forcing_period_unique_of_not_nat_mul
    (ω₀ := 1) (ω := 2) zero_lt_one two_pos hnot 1 x₀ x₁
  have hval : (1 : ℝ) / ((1 : ℝ) ^ 2 - (2 : ℝ) ^ 2) = -(1 / 3) := by norm_num
  rwa [hval] at hiff

/-- **Subharmonic multiplicity for the forcing period**: when `0 < ω` and `ω₀ = k * ω` for an
integer `k ≥ 2` (non-resonant subharmonic regime), **every** initial condition `(x₀, x₁)` produces
a classical `(2 * π / ω)`-periodic solution to `x'' + ω₀^2 x = A₀ cos(ω t)`. -/
theorem periodic_sinusoidalOscillator_forcing_period_of_nat_mul {ω₀ ω : ℝ} (hω : 0 < ω)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : ω₀ = (k : ℝ) * ω) (A₀ x₀ x₁ : ℝ) :
    (∀ t, deriv (deriv (sinusoidalOscillator ω₀ ω A₀ x₀ x₁)) t +
      ω₀ ^ 2 * sinusoidalOscillator ω₀ ω A₀ x₀ x₁ t = A₀ * Real.cos (ω * t)) ∧
    Function.Periodic (sinusoidalOscillator ω₀ ω A₀ x₀ x₁) (2 * Real.pi / ω) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hω₀ : 0 < ω₀ := by rw [hk]; nlinarith
  have hne : ω ≠ ω₀ := by rw [hk]; nlinarith
  refine ⟨sinusoidalOscillator_ode hω₀ hω hne A₀ x₀ x₁, fun t ↦ ?_⟩
  simp only [sinusoidalOscillator_def, homogeneousOscillator_def, sinusoidalParticular_def]
  rw [show ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi by field_simp [hω.ne'],
    show ω₀ * (t + 2 * Real.pi / ω) = ω₀ * t + (k : ℕ) * (2 * Real.pi) by
      rw [hk]; field_simp [hω.ne'],
    Real.cos_add_two_pi, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

private lemma bohr_exp_integrand_bound (X α : ℝ) (hα : α ≠ 0) :
    ‖∫ t in (0 : ℝ)..X, Complex.exp (Complex.I * (α : ℂ) * (t : ℂ))‖ ≤ 2 / |α| := by
  let G : ℝ → ℂ := fun t ↦
    (1 / (Complex.I * (α : ℂ))) * Complex.exp (Complex.I * (α : ℂ) * (t : ℂ))
  have hG : ∀ t ∈ uIcc (0 : ℝ) X,
      HasDerivAt G (Complex.exp (Complex.I * (α : ℂ) * (t : ℂ))) t :=
    fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ Complex.I * (α : ℂ) * (s : ℂ))
          (Complex.I * (α : ℂ)) t := by
        simpa [mul_assoc] using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (α : ℂ))
      refine (hd.cexp.const_mul (1 / (Complex.I * (α : ℂ)))).congr_deriv ?_
      have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
      field_simp [Complex.I_ne_zero, hαC]
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (t : ℂ))) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable 0 X)]
  have hnorm_e : ∀ u : ℝ, ‖Complex.exp (Complex.I * (α : ℂ) * (u : ℂ))‖ = 1 := fun u ↦ by
    rw [Complex.norm_exp, show (Complex.I * (α : ℂ) * (u : ℂ)).re = 0 by simp [mul_assoc],
      Real.exp_zero]
  calc ‖G X - G 0‖ ≤ ‖G X‖ + ‖G 0‖ := norm_sub_le _ _
    _ = 2 / |α| := by simp only [G, norm_mul, hnorm_e, mul_one, norm_div, norm_one,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; ring

private lemma tendsto_exp_mul_I_bohr_zero {γ : ℝ} (hγ : γ ≠ 0) :
    Tendsto (fun X : ℝ ↦ (X : ℂ)⁻¹ *
      ∫ t in (0 : ℝ)..X, Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_id (a := 2 / |γ|))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hX.le, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (bohr_exp_integrand_bound X γ hγ) hX.le

private lemma real_sin_ofReal_eq_exp (x : ℝ) :
    (Real.sin x : ℂ) =
      (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I)) /
        (2 * Complex.I) := by
  have hdiff : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I) =
      2 * Complex.sin (x : ℂ) * Complex.I := by
    rw [← Complex.cos_add_sin_I, ← Complex.cos_sub_sin_I]; ring
  rw [Complex.ofReal_sin, hdiff]; field_simp [Complex.I_ne_zero]

private lemma real_cos_ofReal_eq_exp (x : ℝ) :
    (Real.cos x : ℂ) =
      (Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I)) / 2 := by
  rw [Complex.ofReal_cos, ← Complex.cos_add_sin_I, ← Complex.cos_sub_sin_I]; ring

private lemma trig_bohr_coeff_split (f : ℝ → ℝ) (β γ₁ γ₂ : ℝ) (c₁ c₂ : ℂ)
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (hadd_eq : ∀ t : ℝ, (f t : ℂ) * Complex.exp (-(Complex.I * (β : ℂ) * (t : ℂ))) =
      c₁ * Complex.exp (Complex.I * (γ₁ : ℂ) * (t : ℂ)) +
        c₂ * Complex.exp (Complex.I * (γ₂ : ℂ) * (t : ℂ))) :
    Real.HasBohrFourierCoeff f β 0 := by
  rw [Real.hasBohrFourierCoeff_def]
  have hlim := ((tendsto_exp_mul_I_bohr_zero hγ₁).const_mul c₁).add
    ((tendsto_exp_mul_I_bohr_zero hγ₂).const_mul c₂)
  rw [mul_zero, mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X _
  have hc1 : Continuous (fun t : ℝ ↦ c₁ * Complex.exp (Complex.I * (γ₁ : ℂ) * (t : ℂ))) := by
    fun_prop
  have hc2 : Continuous (fun t : ℝ ↦ c₂ * Complex.exp (Complex.I * (γ₂ : ℂ) * (t : ℂ))) := by
    fun_prop
  have hint := intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) 0 X)
    (hc2.intervalIntegrable (μ := volume) 0 X)
  rw [show (fun t : ℝ ↦ (f t : ℂ) * Complex.exp (-(Complex.I * (β : ℂ) * (t : ℂ)))) = _ from
      funext hadd_eq, hint, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]; ring

private lemma trig_bohr_coeff_const_split (f : ℝ → ℝ) (α γ : ℝ) (c₀ c₁ : ℂ) (hγ : γ ≠ 0)
    (hadd_eq : ∀ t : ℝ, (f t : ℂ) * Complex.exp (-(Complex.I * (α : ℂ) * (t : ℂ))) =
      c₀ + c₁ * Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ))) :
    Real.HasBohrFourierCoeff f α c₀ := by
  rw [Real.hasBohrFourierCoeff_def]
  have hlim :=
    tendsto_const_nhds (x := c₀) |>.add ((tendsto_exp_mul_I_bohr_zero hγ).const_mul c₁)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  have hXne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hc0 : Continuous (fun _ : ℝ ↦ c₀) := continuous_const
  have hc : Continuous (fun t : ℝ ↦ c₁ * Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ))) := by
    fun_prop
  have hint := intervalIntegral.integral_add (hc0.intervalIntegrable (μ := volume) 0 X)
    (hc.intervalIntegrable (μ := volume) 0 X)
  rw [show (fun t : ℝ ↦ (f t : ℂ) * Complex.exp (-(Complex.I * (α : ℂ) * (t : ℂ)))) = _ from
      funext hadd_eq, hint, intervalIntegral.integral_const, Complex.real_smul, sub_zero,
    intervalIntegral.integral_const_mul, mul_add]
  field_simp [hXne]

private lemma exp_I_diff (α β t : ℝ) :
    Complex.exp (((α * t : ℝ) : ℂ) * Complex.I) * Complex.exp (-(Complex.I * (β : ℂ) * (t : ℂ))) =
      Complex.exp (Complex.I * ((α - β : ℝ) : ℂ) * (t : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma exp_neg_I_add (α β t : ℝ) :
    Complex.exp (-((α * t : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(Complex.I * (β : ℂ) * (t : ℂ))) =
      Complex.exp (Complex.I * ((-(α + β) : ℝ) : ℂ) * (t : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma sin_mul_hasBohrFourierCoeff {α : ℝ} (hα : α ≠ 0) :
    Real.HasBohrFourierCoeff (fun t ↦ Real.sin (α * t)) α (-Complex.I / 2) :=
  trig_bohr_coeff_const_split _ α (-(2 * α)) (-Complex.I / 2) (Complex.I / 2)
    (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hα)) fun t ↦ by
    rw [real_sin_ofReal_eq_exp]
    have he1 := exp_I_diff α α t; have he2 := exp_neg_I_add α α t
    rw [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero] at he1
    rw [show -(α + α) = -(2 * α) by ring] at he2
    have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc ((Complex.exp (↑(α * t) * Complex.I) - Complex.exp (-↑(α * t) * Complex.I)) /
            (2 * Complex.I)) * Complex.exp (-(Complex.I * ↑α * ↑t))
        = (1 - Complex.exp (Complex.I * ↑(-(2 * α)) * ↑t)) / (2 * Complex.I) := by
            linear_combination (he1 - he2) / (2 * Complex.I)
      _ = -Complex.I / 2 + (Complex.I / 2) * Complex.exp (Complex.I * ↑(-(2 * α)) * ↑t) := by
            field_simp [Complex.I_ne_zero]
            linear_combination (1 - Complex.exp (Complex.I * ↑(-(2 * α)) * ↑t)) * hi

private lemma cos_mul_hasBohrFourierCoeff {α : ℝ} (hα : α ≠ 0) :
    Real.HasBohrFourierCoeff (fun t ↦ Real.cos (α * t)) α (1 / 2) :=
  trig_bohr_coeff_const_split _ α (-(2 * α)) (1 / 2) (1 / 2)
    (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hα)) fun t ↦ by
    rw [real_cos_ofReal_eq_exp]
    have he1 := exp_I_diff α α t; have he2 := exp_neg_I_add α α t
    rw [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero] at he1
    rw [show -(α + α) = -(2 * α) by ring] at he2
    linear_combination (he1 + he2) / 2

private lemma hasBohrFourierCoeff_trig_of_ne {α β : ℝ} (hαβ : α ≠ β) (hαnβ : α ≠ -β) :
    Real.HasBohrFourierCoeff (fun t ↦ Real.cos (α * t)) β 0 ∧
      Real.HasBohrFourierCoeff (fun t ↦ Real.sin (α * t)) β 0 := by
  have h1 : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have h2 : -(α + β) ≠ 0 := neg_ne_zero.mpr (fun h ↦ hαnβ (by linarith))
  refine ⟨trig_bohr_coeff_split _ β (α - β) (-(α + β)) (1 / 2) (1 / 2) h1 h2 fun t ↦ by
      rw [real_cos_ofReal_eq_exp]; linear_combination (exp_I_diff α β t + exp_neg_I_add α β t) / 2,
    trig_bohr_coeff_split _ β (α - β) (-(α + β)) (1 / (2 * Complex.I))
      (-(1 / (2 * Complex.I))) h1 h2 fun t ↦ by
      rw [real_sin_ofReal_eq_exp]
      linear_combination (exp_I_diff α β t - exp_neg_I_add α β t) / (2 * Complex.I)⟩

/-- **General periodicity characterization for the non-resonant sinusoidal oscillator**:
when `0 < ω₀`, `0 < ω`, `ω ≠ ω₀`, `0 < A₀`, and `(x₀, x₁) ≠ (A₀ / (ω₀^2 - ω^2), 0)`,
the Cauchy solution `sinusoidalOscillator ω₀ ω A₀ x₀ x₁` has a positive period if and only if
`ω` and `ω₀` are commensurate (`∃ q : ℚ, q ≠ 0 ∧ ω = (q : ℝ) * ω₀`). -/
theorem isPosPeriodic_sinusoidalOscillator_iff {ω₀ ω A₀ x₀ x₁ : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω)
    (hne : ω ≠ ω₀) (hA₀ : 0 < A₀) (hIC : (x₀, x₁) ≠ (A₀ / (ω₀ ^ 2 - ω ^ 2), 0)) :
    Function.IsPosPeriodic (sinusoidalOscillator ω₀ ω A₀ x₀ x₁) ↔
      ∃ q : ℚ, q ≠ 0 ∧ ω = (q : ℝ) * ω₀ := by
  let c₁ : ℝ := x₀ - A₀ / (ω₀ ^ 2 - ω ^ 2)
  let c₂ : ℝ := x₁ / ω₀
  let C : ℝ := A₀ / (ω₀ ^ 2 - ω ^ 2)
  have hdecomp : ∀ t, sinusoidalOscillator ω₀ ω A₀ x₀ x₁ t =
      c₁ * Real.cos (ω₀ * t) + c₂ * Real.sin (ω₀ * t) + C * Real.cos (ω * t) := fun t ↦ by
    simp only [c₁, c₂, C, sinusoidalOscillator_def, homogeneousOscillator_def,
      sinusoidalParticular_def]; ring
  have hc_ne : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
    by_contra h
    push Not at h
    apply hIC
    ext
    · exact sub_eq_zero.mp h.1
    · exact (div_eq_zero_iff.mp h.2).resolve_right hω₀.ne'
  have hC_ne : C ≠ 0 := div_ne_zero hA₀.ne' fun h0 ↦ by
    rcases mul_eq_zero.mp (show (ω₀ - ω) * (ω₀ + ω) = 0 by linarith) with ha | hb <;>
      [exact hne (by linarith); linarith]
  constructor
  · intro hper; by_contra hnotq
    have hirr : Irrational (ω / ω₀) := by
      rw [irrational_iff_ne_rational]; intro a b hb hab; apply hnotq
      refine ⟨(a : ℚ) / (b : ℚ), ?_, ?_⟩
      · intro hq0
        have ha0 : a = 0 := by
          exact_mod_cast (div_eq_zero_iff.mp hq0).resolve_right (Int.cast_ne_zero.mpr hb)
        subst ha0; simp only [Int.cast_zero, zero_div] at hab
        exact hω.ne' ((div_eq_zero_iff.mp hab).resolve_right hω₀.ne')
      · push_cast; rw [show ω = (ω / ω₀) * ω₀ by field_simp [hω₀.ne'], hab]
    have hc1 : Continuous (fun t ↦ c₁ * Real.cos (ω₀ * t) + c₂ * Real.sin (ω₀ * t)) := by fun_prop
    have hc2 : Continuous (fun t ↦ C * Real.cos (ω * t)) := by fun_prop
    have hhw : Real.HasBohrFourierCoeff
        (fun t ↦ c₁ * Real.cos (ω₀ * t) + c₂ * Real.sin (ω₀ * t)) ω 0 := by
      have ht := hasBohrFourierCoeff_trig_of_ne hne.symm (by linarith)
      simpa using (ht.1.const_mul c₁).add (by fun_prop) (by fun_prop) (ht.2.const_mul c₂)
    have hsw : Real.HasBohrFourierCoeff
        (sinusoidalOscillator ω₀ ω A₀ x₀ x₁) ω ((C : ℂ) * (1 / 2)) :=
      (Real.HasBohrFourierCoeff.congr (fun t ↦ (hdecomp t).symm)) <| by
        simpa using hhw.add hc1 hc2 ((cos_mul_hasBohrFourierCoeff hω.ne').const_mul C)
    have hhw0 : Real.HasBohrFourierCoeff
        (fun t ↦ c₁ * Real.cos (ω₀ * t) + c₂ * Real.sin (ω₀ * t)) ω₀
        ((c₁ : ℂ) * (1 / 2) + (c₂ : ℂ) * (-Complex.I / 2)) :=
      ((cos_mul_hasBohrFourierCoeff hω₀.ne').const_mul c₁).add (by fun_prop) (by fun_prop)
        ((sin_mul_hasBohrFourierCoeff hω₀.ne').const_mul c₂)
    have hsw0 : Real.HasBohrFourierCoeff (sinusoidalOscillator ω₀ ω A₀ x₀ x₁) ω₀
        ((c₁ : ℂ) * (1 / 2) + (c₂ : ℂ) * (-Complex.I / 2)) :=
      (Real.HasBohrFourierCoeff.congr (fun t ↦ (hdecomp t).symm)) <| by
        have ht := hasBohrFourierCoeff_trig_of_ne hne (by linarith)
        simpa using hhw0.add hc1 hc2 (ht.1.const_mul C)
    have hCw_ne : (C : ℂ) * (1 / 2) ≠ 0 := by simp [Complex.ofReal_ne_zero.mpr hC_ne]
    have hhom_ne : (c₁ : ℂ) * (1 / 2) + (c₂ : ℂ) * (-Complex.I / 2) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.neg_re, Complex.I_re, zero_mul, sub_zero, Complex.zero_re] at hre
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.div_ofNat_im, Complex.div_ofNat_re, Complex.neg_im, Complex.I_im, Complex.one_im,
        Complex.one_re, zero_mul, add_zero, Complex.zero_im] at him
      rcases hc_ne with hc1' | hc2'
      · exact hc1' (by linarith)
      · exact hc2' (by linarith)
    exact (Real.not_isPosPeriodic_of_incommensurable_bohrCoeffs
      (contDiff_sinusoidalOscillator 2 ω₀ ω A₀ x₀ x₁).continuous hirr hsw hsw0 hCw_ne hhom_ne) hper
  · rintro ⟨q, _, hq⟩
    have hq_pos : 0 < q := by exact_mod_cast (mul_pos_iff_of_pos_right hω₀).mp (hq ▸ hω)
    let P : ℝ := (q.den : ℝ) * (2 * Real.pi / ω₀)
    have hP_pos : 0 < P := mul_pos (by exact_mod_cast q.pos) (div_pos Real.two_pi_pos hω₀)
    rw [Function.isPosPeriodic_iff]; refine ⟨P, hP_pos, fun t ↦ ?_⟩
    rw [hdecomp (t + P), hdecomp t]
    have h1 : ω₀ * (t + P) = ω₀ * t + (q.den : ℕ) * (2 * Real.pi) := by
      simp only [P]; field_simp [hω₀.ne']
    have h2 : ω * (t + P) = ω * t + (q.num.natAbs : ℕ) * (2 * Real.pi) := by
      have hq_cast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
        exact_mod_cast q.num_div_den.symm
      have hnum_eq : (q.num : ℝ) = (q.num.natAbs : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr hq_pos).le]
      simp only [P, hq, hq_cast, hnum_eq]
      field_simp [hω₀.ne', Nat.cast_ne_zero.mpr q.pos.ne']
    rw [h1, h2, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
      Real.cos_add_nat_mul_two_pi]

/-! ### Section 2.1–2.2: Resonant sinusoidal forcing and concrete sine examples -/

/-- Particular solution with zero initial position and velocity for the resonant cosine
oscillator `x'' + ω₀^2 x = A₀ cos(ω₀ t)`. -/
@[nolint defsWithUnderscore]
noncomputable def resonantCosParticular (ω₀ A₀ t : ℝ) : ℝ :=
  (A₀ / (2 * ω₀)) * t * Real.sin (ω₀ * t)

/-- Defining formula for `resonantCosParticular`. -/
lemma resonantCosParticular_def (ω₀ A₀ t : ℝ) :
    resonantCosParticular ω₀ A₀ t = (A₀ / (2 * ω₀)) * t * Real.sin (ω₀ * t) := by
  unfold resonantCosParticular; rfl

@[simp] lemma resonantCosParticular_zero (ω₀ A₀ : ℝ) :
    resonantCosParticular ω₀ A₀ 0 = 0 := by simp [resonantCosParticular_def]

/-- Full Cauchy solution to the resonant oscillator `x'' + ω₀^2 x = A₀ cos(ω₀ t)` with initial
data `(x₀, x₁)` at `t = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def resonantCosOscillator (ω₀ A₀ x₀ x₁ t : ℝ) : ℝ :=
  homogeneousOscillator ω₀ x₀ x₁ t + resonantCosParticular ω₀ A₀ t

/-- Defining formula for `resonantCosOscillator`. -/
lemma resonantCosOscillator_def (ω₀ A₀ x₀ x₁ t : ℝ) :
    resonantCosOscillator ω₀ A₀ x₀ x₁ t =
      homogeneousOscillator ω₀ x₀ x₁ t + resonantCosParticular ω₀ A₀ t := by
  unfold resonantCosOscillator; rfl

@[simp] lemma resonantCosOscillator_zero (ω₀ A₀ x₀ x₁ : ℝ) :
    resonantCosOscillator ω₀ A₀ x₀ x₁ 0 = x₀ := by simp [resonantCosOscillator_def]

private lemma hasDerivAt_resonantCosParticular (ω₀ A₀ t : ℝ) :
    HasDerivAt (resonantCosParticular ω₀ A₀)
      ((A₀ / (2 * ω₀)) * Real.sin (ω₀ * t) +
        (A₀ / (2 * ω₀)) * t * (Real.cos (ω₀ * t) * ω₀)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (A₀ / (2 * ω₀)) * s) (A₀ / (2 * ω₀)) t :=
    hasDerivAt_const_mul _
  have h2 := (hasDerivAt_const_mul ω₀ (x := t)).sin
  change HasDerivAt (fun s : ℝ ↦ ((A₀ / (2 * ω₀)) * s) * Real.sin (ω₀ * s)) _ t
  exact h1.mul h2

@[simp] lemma deriv_resonantCosParticular_zero (ω₀ A₀ : ℝ) :
    deriv (resonantCosParticular ω₀ A₀) 0 = 0 := by
  rw [(hasDerivAt_resonantCosParticular ω₀ A₀ 0).deriv]; simp

/-- `resonantCosParticular ω₀ A₀` is smooth (`C^n` for every `n`). -/
theorem contDiff_resonantCosParticular (n : WithTop ℕ∞) (ω₀ A₀ : ℝ) :
    ContDiff ℝ n (resonantCosParticular ω₀ A₀) := by
  rw [show resonantCosParticular ω₀ A₀ = fun t ↦ ((A₀ / (2 * ω₀)) * t) * Real.sin (ω₀ * t) from
    funext fun t ↦ by simp [resonantCosParticular_def, mul_assoc]]
  exact (contDiff_const.mul contDiff_id).mul (contDiff_const.mul contDiff_id).sin

/-- `resonantCosOscillator ω₀ A₀ x₀ x₁` is smooth (`C^n` for every `n`). -/
theorem contDiff_resonantCosOscillator (n : WithTop ℕ∞) (ω₀ A₀ x₀ x₁ : ℝ) :
    ContDiff ℝ n (resonantCosOscillator ω₀ A₀ x₀ x₁) :=
  (contDiff_homogeneousOscillator n ω₀ x₀ x₁).add (contDiff_resonantCosParticular n ω₀ A₀)

@[simp] lemma deriv_resonantCosOscillator_zero {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (A₀ x₀ x₁ : ℝ) :
    deriv (resonantCosOscillator ω₀ A₀ x₀ x₁) 0 = x₁ := by
  have heq : resonantCosOscillator ω₀ A₀ x₀ x₁ =
      fun t ↦ homogeneousOscillator ω₀ x₀ x₁ t + resonantCosParticular ω₀ A₀ t := rfl
  rw [heq, deriv_fun_add (hasDerivAt_homogeneousOscillator ω₀ x₀ x₁ 0).differentiableAt
    (hasDerivAt_resonantCosParticular ω₀ A₀ 0).differentiableAt,
    deriv_homogeneousOscillator_zero hω₀, deriv_resonantCosParticular_zero, add_zero]

/-- `resonantCosParticular` solves the resonant ODE `x'' + ω₀^2 x = A₀ cos(ω₀ t)` when
`ω₀ ≠ 0`. -/
theorem resonantCosParticular_ode {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (A₀ t : ℝ) :
    deriv (deriv (resonantCosParticular ω₀ A₀)) t +
      ω₀ ^ 2 * resonantCosParticular ω₀ A₀ t = A₀ * Real.cos (ω₀ * t) := by
  have hd1 : deriv (resonantCosParticular ω₀ A₀) = fun s ↦
      (A₀ / (2 * ω₀)) * Real.sin (ω₀ * s) + (A₀ / 2) * s * Real.cos (ω₀ * s) :=
    funext fun s ↦ by rw [(hasDerivAt_resonantCosParticular ω₀ A₀ s).deriv]; field_simp [hω₀]
  have hb1 : HasDerivAt (fun s : ℝ ↦ (A₀ / 2) * s) (A₀ / 2) t := hasDerivAt_const_mul _
  have hb := hb1.fun_mul (hasDerivAt_const_mul ω₀ (x := t)).cos
  rw [hd1, ((hasDerivAt_const_mul_sin (A₀ / (2 * ω₀)) ω₀ t).fun_add hb).deriv,
    resonantCosParticular_def]; field_simp [hω₀]; ring

/-- `resonantCosOscillator ω₀ A₀ x₀ x₁` solves the resonant ODE `x'' + ω₀^2 x = A₀ cos(ω₀ t)`
when `ω₀ ≠ 0`. -/
theorem resonantCosOscillator_ode {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (A₀ x₀ x₁ t : ℝ) :
    deriv (deriv (resonantCosOscillator ω₀ A₀ x₀ x₁)) t +
      ω₀ ^ 2 * resonantCosOscillator ω₀ A₀ x₀ x₁ t = A₀ * Real.cos (ω₀ * t) := by
  have heq : resonantCosOscillator ω₀ A₀ x₀ x₁ =
      fun s ↦ homogeneousOscillator ω₀ x₀ x₁ s + resonantCosParticular ω₀ A₀ s := rfl
  have hadd := second_order_add_ode (contDiff_homogeneousOscillator 2 ω₀ x₀ x₁)
    (contDiff_resonantCosParticular 2 ω₀ A₀) 0 ω₀
    (fun s ↦ by simpa using homogeneousOscillator_ode hω₀ x₀ x₁ s)
    (fun s ↦ by simpa using resonantCosParticular_ode hω₀ A₀ s) t
  rw [heq]; simpa using hadd

/-- Uniqueness of classical `C^2` solutions to the resonant Cauchy problem
`x'' + ω₀^2 x = A₀ cos(ω₀ t)`, `x 0 = x₀`, `x' 0 = x₁` (`ω₀ ≠ 0`). -/
theorem eq_resonantCosOscillator_of_ode {x : ℝ → ℝ} {ω₀ A₀ x₀ x₁ : ℝ} (hω₀ : ω₀ ≠ 0)
    (hx : ContDiff ℝ 2 x) (hode : ∀ t, deriv (deriv x) t + ω₀ ^ 2 * x t = A₀ * Real.cos (ω₀ * t))
    (hx0 : x 0 = x₀) (hx1 : deriv x 0 = x₁) (t : ℝ) :
    x t = resonantCosOscillator ω₀ A₀ x₀ x₁ t :=
  unique_of_ode_sol hω₀ hx (contDiff_resonantCosOscillator 2 ω₀ A₀ x₀ x₁) hode
    (resonantCosOscillator_ode hω₀ A₀ x₀ x₁) (by simp [hx0])
    (by simp [hx1, deriv_resonantCosOscillator_zero hω₀]) t

/-- **Unbounded resonant response**: for `0 < ω₀`, `0 < A₀`, and every initial data `(x₀, x₁)`,
`resonantCosOscillator ω₀ A₀ x₀ x₁` is unbounded on `[0, ∞)`. -/
theorem resonantCosOscillator_unbounded {ω₀ A₀ : ℝ} (hω₀ : 0 < ω₀) (hA₀ : 0 < A₀)
    (x₀ x₁ L : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ L < |resonantCosOscillator ω₀ A₀ x₀ x₁ t| := by
  let M : ℝ := |x₀| + |x₁ / ω₀|; let c : ℝ := A₀ / (2 * ω₀)
  have hc : 0 < c := div_pos hA₀ (mul_pos two_pos hω₀)
  obtain ⟨n : ℕ, hn⟩ := exists_nat_gt ((max L 0 + M) / (c * (2 * Real.pi / ω₀)))
  let t : ℝ := (Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) / ω₀
  have ht0 : 0 ≤ t := div_nonneg (by positivity) hω₀.le
  have hwt : ω₀ * t = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by
    simp only [t]; field_simp [hω₀.ne']
  have hsin : Real.sin (ω₀ * t) = 1 := by
    rw [hwt, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hhom_bound : |homogeneousOscillator ω₀ x₀ x₁ t| ≤ M := by
    rw [homogeneousOscillator_def]
    have h1 : |x₀ * Real.cos (ω₀ * t)| ≤ |x₀| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have h2 : |(x₁ / ω₀) * Real.sin (ω₀ * t)| ≤ |x₁ / ω₀| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have ht_ge : (n : ℝ) * (2 * Real.pi / ω₀) ≤ t := by
    simp only [t]
    have h1 : (n : ℝ) * (2 * Real.pi) ≤ Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by
      linarith [Real.pi_pos]
    calc _ = (n : ℝ) * (2 * Real.pi) / ω₀ := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h1 hω₀.le
  have hgrowth : max L 0 + M < c * t := by
    have hpos : 0 < c * (2 * Real.pi / ω₀) := mul_pos hc (div_pos Real.two_pi_pos hω₀)
    have hstep := mul_lt_mul_of_pos_right hn hpos
    rw [div_mul_cancel₀ _ hpos.ne'] at hstep
    calc max L 0 + M < (n : ℝ) * (c * (2 * Real.pi / ω₀)) := hstep
      _ = c * ((n : ℝ) * (2 * Real.pi / ω₀)) := by ring
      _ ≤ c * t := mul_le_mul_of_nonneg_left ht_ge hc.le
  have habs_part : |resonantCosParticular ω₀ A₀ t| = c * t := by
    rw [resonantCosParticular_def, hsin, mul_one, abs_of_nonneg (mul_nonneg hc.le ht0)]
  refine ⟨t, ht0, ?_⟩
  have htri : |resonantCosParticular ω₀ A₀ t| - |homogeneousOscillator ω₀ x₀ x₁ t| ≤
      |resonantCosOscillator ω₀ A₀ x₀ x₁ t| := by
    rw [resonantCosOscillator_def]
    simpa [add_comm] using abs_sub_abs_le_abs_add (resonantCosParticular ω₀ A₀ t)
      (homogeneousOscillator ω₀ x₀ x₁ t)
  linarith [le_max_left L 0]

private lemma unbounded_not_periodic_on_nonneg {f : ℝ → ℝ} (hf : Continuous f)
    (hunb : ∀ L : ℝ, ∃ t : ℝ, 0 ≤ t ∧ L < |f t|) (T : ℝ) (hT : 0 < T) :
    ¬ (∀ t : ℝ, 0 ≤ t → f (t + T) = f t) := fun hper ↦ by
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨t, ht0, ht⟩ := hunb M
  let k : ℕ := ⌊t / T⌋₊; let u : ℝ := t - (k : ℝ) * T
  have hu0 : 0 ≤ u := by linarith [(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht0 hT.le))]
  have huT : u ≤ T := by linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))]
  have hshift : ∀ m : ℕ, ∀ s : ℝ, 0 ≤ s → f (s + (m : ℝ) * T) = f s := fun m ↦ by
    induction m with
    | zero => intro s _; simp
    | succ m ih =>
      intro s hs; have hnn : 0 ≤ s + (m : ℝ) * T := by positivity
      calc f (s + ((m + 1 : ℕ) : ℝ) * T) = f ((s + (m : ℝ) * T) + T) := by
              congr 1; push_cast; ring
        _ = f (s + (m : ℝ) * T) := hper _ hnn
        _ = f s := ih s hs
  have hle : |f t| ≤ M := by
    rw [show f t = f u by simpa [u] using hshift k u hu0]; exact hM u ⟨hu0, huT⟩
  linarith

/-- Because every resonant solution with `0 < A₀` is unbounded on `[0, ∞)`, it cannot have any
positive period on `ℝ`. -/
theorem not_isPosPeriodic_resonantCosOscillator {ω₀ A₀ : ℝ} (hω₀ : 0 < ω₀) (hA₀ : 0 < A₀)
    (x₀ x₁ : ℝ) : ¬ Function.IsPosPeriodic (resonantCosOscillator ω₀ A₀ x₀ x₁) := by
  rw [Function.isPosPeriodic_iff]; rintro ⟨T, hT, hper⟩
  exact unbounded_not_periodic_on_nonneg (contDiff_resonantCosOscillator 2 ω₀ A₀ x₀ x₁).continuous
    (resonantCosOscillator_unbounded hω₀ hA₀ x₀ x₁) T hT (fun t _ ↦ hper t)

/-- Stronger one-sided non-periodicity: no resonant solution with `0 < A₀` is periodic with
period `T > 0` even when restricted to `[0, ∞)`. -/
theorem not_periodic_on_nonneg_resonantCosOscillator {ω₀ A₀ : ℝ} (hω₀ : 0 < ω₀) (hA₀ : 0 < A₀)
    (x₀ x₁ T : ℝ) (hT : 0 < T) :
    ¬ (∀ t : ℝ, 0 ≤ t →
      resonantCosOscillator ω₀ A₀ x₀ x₁ (t + T) = resonantCosOscillator ω₀ A₀ x₀ x₁ t) :=
  unbounded_not_periodic_on_nonneg (contDiff_resonantCosOscillator 2 ω₀ A₀ x₀ x₁).continuous
    (resonantCosOscillator_unbounded hω₀ hA₀ x₀ x₁) T hT

/-- Concrete resonant sine-forced example: `x'' + x = sin t` with `x 0 = 0`, `x' 0 = 0` has the
unique classical `C^2` solution `t ↦ (1 / 2) * sin t - (1 / 2) * t * cos t`. -/
theorem sineResonantExample_unique_solution {x : ℝ → ℝ} (hx : ContDiff ℝ 2 x)
    (hode : ∀ t, deriv (deriv x) t + x t = Real.sin t) (hx0 : x 0 = 0) (hx1 : deriv x 0 = 0)
    (t : ℝ) :
    x t = (1 / 2 : ℝ) * Real.sin t - (1 / 2 : ℝ) * t * Real.cos t := by
  let x_sol : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * Real.sin s - (1 / 2 : ℝ) * s * Real.cos s
  have hsol_cd : ContDiff ℝ 2 x_sol :=
    (contDiff_const.mul Real.contDiff_sin).sub
      ((contDiff_const.mul contDiff_id).mul Real.contDiff_cos)
  have hd1 : ∀ s, HasDerivAt x_sol ((1 / 2 : ℝ) * s * Real.sin s) s := fun s ↦ by
    have hb1 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u) (1 / 2 : ℝ) s := hasDerivAt_const_mul _
    convert ((Real.hasDerivAt_sin s).const_mul (1 / 2 : ℝ)).fun_sub
      (hb1.fun_mul (Real.hasDerivAt_cos s)) using 1; ring
  have hd2 : ∀ s, deriv (deriv x_sol) s + (1 : ℝ) ^ 2 * x_sol s = Real.sin s := fun s ↦ by
    have hd1' : deriv x_sol = _ := funext fun u ↦ (hd1 u).deriv
    have ha : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u) (1 / 2 : ℝ) s := hasDerivAt_const_mul _
    rw [hd1', (ha.fun_mul (Real.hasDerivAt_sin s)).deriv]; simp only [x_sol]; ring
  exact unique_of_ode_sol one_ne_zero hx hsol_cd (fun s ↦ by simpa using hode s) hd2
    (by simp [hx0, x_sol]) (by rw [hx1, (hd1 0).deriv]; simp) t

/-- The resonant sine-forced solution `t ↦ (1 / 2) * sin t - (1 / 2) * t * cos t` is unbounded on
`[0, ∞)`. -/
theorem sineResonantExample_unbounded (L : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ L < |(1 / 2 : ℝ) * Real.sin t - (1 / 2 : ℝ) * t * Real.cos t| := by
  obtain ⟨n : ℕ, hn⟩ := exists_nat_gt ((max L 0) / Real.pi)
  let t : ℝ := (n : ℝ) * (2 * Real.pi)
  have hval : |(1 / 2 : ℝ) * Real.sin t - (1 / 2 : ℝ) * t * Real.cos t| = (n : ℝ) * Real.pi := by
    rw [show Real.sin t = 0 by simpa [t] using Real.sin_add_nat_mul_two_pi 0 n,
      Real.cos_nat_mul_two_pi n, mul_zero, zero_sub, mul_one, abs_neg,
      abs_of_nonneg (by positivity)]
    simp only [t]; ring
  refine ⟨t, by positivity, ?_⟩
  rw [hval]; linarith [(div_lt_iff₀ Real.pi_pos).mp hn, le_max_left L 0]

/-- Concrete non-resonant sine-forced example: `x'' + x = sin (2 * t)` with `x 0 = 0`, `x' 0 = 0`
has the unique classical `C^2` solution `t ↦ (2 / 3) * sin t - (1 / 3) * sin (2 * t)`. -/
theorem sineNonResonantExample_unique_solution {x : ℝ → ℝ} (hx : ContDiff ℝ 2 x)
    (hode : ∀ t, deriv (deriv x) t + x t = Real.sin (2 * t)) (hx0 : x 0 = 0) (hx1 : deriv x 0 = 0)
    (t : ℝ) :
    x t = (2 / 3 : ℝ) * Real.sin t - (1 / 3 : ℝ) * Real.sin (2 * t) := by
  let x_sol : ℝ → ℝ := fun s ↦ (2 / 3 : ℝ) * Real.sin s - (1 / 3 : ℝ) * Real.sin (2 * s)
  have hsol_cd : ContDiff ℝ 2 x_sol :=
    (contDiff_const.mul Real.contDiff_sin).sub
      (contDiff_const.mul (contDiff_const.mul contDiff_id).sin)
  have hd1 : ∀ s,
      HasDerivAt x_sol ((2 / 3 : ℝ) * Real.cos s - (2 / 3 : ℝ) * Real.cos (2 * s)) s :=
    fun s ↦ by
      have ha :
          HasDerivAt (fun u : ℝ ↦ (2 / 3 : ℝ) * Real.sin u) ((2 / 3 : ℝ) * Real.cos s) s :=
        (Real.hasDerivAt_sin s).const_mul (2 / 3 : ℝ)
      have hb : HasDerivAt (fun u : ℝ ↦ (1 / 3 : ℝ) * Real.sin (2 * u))
          ((2 / 3 : ℝ) * Real.cos (2 * s)) s := by
        convert hasDerivAt_const_mul_sin (1 / 3 : ℝ) 2 s using 1; ring
      exact ha.fun_sub hb
  have hd2 : ∀ s, deriv (deriv x_sol) s + (1 : ℝ) ^ 2 * x_sol s = Real.sin (2 * s) := fun s ↦ by
    have hd1' : deriv x_sol = _ := funext fun u ↦ (hd1 u).deriv
    have ha : HasDerivAt (fun u : ℝ ↦ (2 / 3 : ℝ) * Real.cos u)
        (-(2 / 3 : ℝ) * Real.sin s) s := by
      convert (Real.hasDerivAt_cos s).const_mul (2 / 3 : ℝ) using 1; ring
    have hb : HasDerivAt (fun u : ℝ ↦ (2 / 3 : ℝ) * Real.cos (2 * u))
        (-(4 / 3 : ℝ) * Real.sin (2 * s)) s := by
      convert hasDerivAt_const_mul_cos (2 / 3 : ℝ) 2 s using 1; ring
    rw [hd1', (ha.fun_sub hb).deriv]; simp only [x_sol]; ring
  exact unique_of_ode_sol one_ne_zero hx hsol_cd (fun s ↦ by simpa using hode s) hd2
    (by simp [hx0, x_sol]) (by rw [hx1, (hd1 0).deriv]; simp) t

/-- The non-resonant sine-forced solution `t ↦ (2 / 3) * sin t - (1 / 3) * sin (2 * t)` is bounded
by `1`. -/
theorem sineNonResonantExample_bounded (t : ℝ) :
    |(2 / 3 : ℝ) * Real.sin t - (1 / 3 : ℝ) * Real.sin (2 * t)| ≤ 1 := by
  have h1 : |(2 / 3 : ℝ) * Real.sin t| ≤ 2 / 3 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]; nlinarith [Real.abs_sin_le_one t]
  have h2 : |(1 / 3 : ℝ) * Real.sin (2 * t)| ≤ 1 / 3 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]; nlinarith [Real.abs_sin_le_one (2 * t)]
  exact (abs_sub _ _).trans (by linarith)

/-- The non-resonant sine-forced solution `t ↦ (2 / 3) * sin t - (1 / 3) * sin (2 * t)` is
`2 * π`-periodic. -/
theorem sineNonResonantExample_periodic :
    Function.Periodic (fun t : ℝ ↦ (2 / 3 : ℝ) * Real.sin t - (1 / 3 : ℝ) * Real.sin (2 * t))
      (2 * Real.pi) := fun t ↦ by
  dsimp only
  rw [Real.sin_add_two_pi, show 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi]

end

end Papers.arxiv_2407_17144
