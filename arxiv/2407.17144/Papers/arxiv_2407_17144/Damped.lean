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
# Damped Harmonic Oscillators

Classical $C^2$ theory of damped harmonic oscillators with sinusoidal forcing: damped homogeneous
energy identity, Cauchy uniqueness, uniform exponential decay across all damping regimes, explicit
homogeneous solutions, the exact steady-state periodic solution, asymptotic convergence,
initial-data periodicity characterizations, and source discrepancy counterexamples.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_17144`:

* `damped_homogeneous_energy_eq`, `eq_of_damped_ode`, `damped_homogeneous_exp_decay`,
  `exists_damped_homogeneous_solution`
* `dampedSteadyStatePaperFormula`, `dampedSteadyStatePaperFormula_def`,
  `not_damped_ode_dampedSteadyStatePaperFormula_nonresonant`,
  `not_damped_ode_dampedSteadyStatePaperFormula_resonant`
* `dampedSteadyState`, `dampedSteadyState_def`, `dampedSteadyState_denom_pos`,
  `contDiff_dampedSteadyState`, `dampedSteadyState_ode`, `periodic_dampedSteadyState`,
  `dampedSteadyState_zero`, `deriv_dampedSteadyState_zero`
* `existsUnique_damped_sinusoidal_solution`, `tendsto_damped_solution_steadyState`,
  `isPosPeriodic_damped_solution_iff`, `periodic_on_nonneg_damped_solution_iff`,
  `not_isPosPeriodic_damped_solution_of_neg_steadyState_transient`,
  `exists_not_isPosPeriodic_damped_solution_of_neg_steadyState_transient`

## Source correspondence

* Isaac Benson and Justin T. Webster, *Resonance and Periodic Solutions for Harmonic Oscillators
  with General Forcing*, arXiv:2407.17144 (v1), Section 2.3:
  * Damped Cauchy problem, general solution, energy identity, and uniform exponential decay across
    all damping regimes: Eqs. (2.10), (2.11)
  * Steady-state periodic solution, asymptotic convergence, and initial-data compatibility:
    Eqs. (2.12), (2.14)

## Formalization Notes

* In `arXiv:2407.17144` (v1), Section 2.3 (Eq. (2.12)), the printed steady-state
  formula for `\ddot{x} + d\dot{x} + \omega_0^2 x = A_0 \cos(\omega t)` is
  `(A_0 (\omega_0^2 - \omega^2)^2 / (\omega_0^2 - \omega^2 + (\omega d)^2)) \cos(\omega t) -
  (A_0 (\omega_0^2 - \omega^2) / (\omega_0^2 - \omega^2 + (\omega d)^2)) \sin(\omega t)` instead
  of `(A_0 (\omega_0^2 - \omega^2) / ((\omega_0^2 - \omega^2)^2 + (\omega d)^2)) \cos(\omega t) +
  (A_0 \omega d / ((\omega_0^2 - \omega^2)^2 + (\omega d)^2)) \sin(\omega t)`. The printed formula
  does not solve the damped ODE on valid positive parameters, both non-resonant
  (`\omega_0 = 2, d = 1, \omega = 1, A_0 = 1`) and resonant (`\omega_0 = 1, d = 1, \omega = 1,
  A_0 = 1`).
* In `arXiv:2407.17144` (v1), Section 2.3 (Eq. (2.14)), the compatibility condition for
  selecting the purely periodic solution from `x = x_h + x_p` is written as `x_h(0) = -x_p(0)`
  and `\dot{x}_h(0) = -\dot{x}_p(0)` rather than `x_h(0) = 0` and `\dot{x}_h(0) = 0` (i.e.,
  `x(0) = x_p(0)` and `\dot{x}(0) = \dot{x}_p(0)`). Choosing `x_h(0) = -x_p(0)` and
  `\dot{x}_h(0) = -\dot{x}_p(0)` instead gives `x(0) = 0` and `\dot{x}(0) = 0`, which retains a
  nontrivial decaying transient whenever `(x_p(0), \dot{x}_p(0)) \neq (0, 0)`; for
  `\omega_0 = 1, d = 1, \omega = 1, A_0 = 1` (where `x_p(t) = \sin t` and `\dot{x}_p(0) = 1`),
  the resulting solution with `x(0) = 0` and `\dot{x}(0) = 0` is not positively periodic.
-/

namespace Papers.arxiv_2407_17144

open scoped Topology
open Filter MeasureTheory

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

private lemma hasDerivAt_const_mul_exp (c r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Real.exp (r * s)) (c * r * Real.exp (r * t)) t := by
  convert ((hasDerivAt_const_mul r).exp).const_mul c using 1; ring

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

/-! ### Damped harmonic oscillators, decay, steady state, and counterexamples -/

/-- **Damped homogeneous energy identity**: any `C^2` solution `x_h` to
`x_h'' + d x_h' + ω₀^2 x_h = 0` satisfies
`ω₀^2 * (x_h t)^2 + (x_h' t)^2 + 2 d ∫ s in 0..t, (x_h' s)^2 = ω₀^2 * (x_h 0)^2 + (x_h' 0)^2`. -/
theorem damped_homogeneous_energy_eq {x_h : ℝ → ℝ} {d ω₀ : ℝ} (hx : ContDiff ℝ 2 x_h)
    (hode : ∀ t, deriv (deriv x_h) t + d * deriv x_h t + ω₀ ^ 2 * x_h t = 0) (t : ℝ) :
    ω₀ ^ 2 * (x_h t) ^ 2 + (deriv x_h t) ^ 2 + 2 * d * ∫ s in (0 : ℝ)..t, (deriv x_h s) ^ 2 =
      ω₀ ^ 2 * (x_h 0) ^ 2 + (deriv x_h 0) ^ 2 := by
  obtain ⟨hx0, hx1⟩ := differentiable_of_contDiff_two hx
  have hE_deriv : ∀ s, HasDerivAt (fun u ↦ ω₀ ^ 2 * (x_h u) ^ 2 + (deriv x_h u) ^ 2)
      (-2 * d * (deriv x_h s) ^ 2) s := fun s ↦ by
    convert ((hx0 s).hasDerivAt.fun_pow 2).const_mul (ω₀ ^ 2) |>.add
      ((hx1 s).hasDerivAt.fun_pow 2) using 1
    have hs := hode s; linear_combination -2 * deriv x_h s * hs
  have hint : IntervalIntegrable (fun s ↦ -2 * d * (deriv x_h s) ^ 2) volume 0 t :=
    ((continuous_const.mul ((hx1.continuous).pow 2))).intervalIntegrable 0 t
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hE_deriv s) hint
  rw [intervalIntegral.integral_const_mul] at hFTC; linarith

/-- Uniqueness of classical `C^2` solutions to the damped harmonic oscillator Cauchy problem
`x'' + d x' + ω₀^2 x = f(t)`, `x 0 = x₀`, `x' 0 = x₁` for `0 ≤ d` and `ω₀ ≠ 0`. -/
theorem eq_of_damped_ode {x y : ℝ → ℝ} {d ω₀ : ℝ} {f : ℝ → ℝ} (hd : 0 ≤ d) (hω₀ : ω₀ ≠ 0)
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hx_ode : ∀ t, deriv (deriv x) t + d * deriv x t + ω₀ ^ 2 * x t = f t)
    (hy_ode : ∀ t, deriv (deriv y) t + d * deriv y t + ω₀ ^ 2 * y t = f t)
    (h0 : x 0 = y 0) (h1 : deriv x 0 = deriv y 0) (t : ℝ) : x t = y t := by
  let z : ℝ → ℝ := fun s ↦ x s - y s
  have hz_cd : ContDiff ℝ 2 z := hx.sub hy
  obtain ⟨hx0, _⟩ := differentiable_of_contDiff_two hx
  obtain ⟨hy0, _⟩ := differentiable_of_contDiff_two hy
  have hz_ode : ∀ s, deriv (deriv z) s + d * deriv z s + ω₀ ^ 2 * z s = 0 := fun s ↦ by
    simpa [z] using second_order_diff_ode hx hy d ω₀ hx_ode hy_ode s
  have hz0 : z 0 = 0 := sub_eq_zero.mpr h0
  have hz1 : deriv z 0 = 0 := by rw [deriv_fun_sub (hx0 0) (hy0 0)]; exact sub_eq_zero.mpr h1
  rcases le_total 0 t with ht | ht
  · have hE := damped_homogeneous_energy_eq hz_cd hz_ode t; rw [hz0, hz1] at hE
    have hmul1 : 0 ≤ 2 * d * ∫ s in (0 : ℝ)..t, (deriv z s) ^ 2 :=
      mul_nonneg (mul_nonneg zero_le_two hd)
        (intervalIntegral.integral_nonneg ht fun s _ ↦ sq_nonneg _)
    have hsum0 : ω₀ ^ 2 * (z t) ^ 2 + (deriv z t) ^ 2 = 0 := by
      linarith [mul_nonneg (sq_nonneg ω₀) (sq_nonneg (z t)), sq_nonneg (deriv z t)]
    exact sub_eq_zero.mp (eq_zero_of_energy_sum_zero hω₀ hsum0)
  · obtain ⟨hz_d0', hz_d1'⟩ := differentiable_of_contDiff_two hz_cd
    let G : ℝ → ℝ := fun s ↦ Real.exp (2 * d * s) * (ω₀ ^ 2 * (z s) ^ 2 + (deriv z s) ^ 2)
    have hG_deriv : ∀ s, HasDerivAt G
        (2 * d * ω₀ ^ 2 * Real.exp (2 * d * s) * (z s) ^ 2) s := fun s ↦ by
      have hE : HasDerivAt (fun u ↦ ω₀ ^ 2 * (z u) ^ 2 + (deriv z u) ^ 2)
          (-2 * d * (deriv z s) ^ 2) s := by
        convert ((hz_d0' s).hasDerivAt.fun_pow 2).const_mul (ω₀ ^ 2) |>.add
          ((hz_d1' s).hasDerivAt.fun_pow 2) using 1
        have hs := hz_ode s; linear_combination -2 * deriv z s * hs
      convert ((hasDerivAt_const_mul (2 * d)).exp).mul hE using 1; ring
    have hG_mono : Monotone G := monotone_of_hasDerivAt_nonneg hG_deriv fun s ↦
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hd) (sq_nonneg _))
        (Real.exp_pos _).le) (sq_nonneg _)
    have hGt0 : G t = 0 := le_antisymm ((hG_mono ht).trans_eq (by simp [G, hz0, hz1]))
      (mul_nonneg (Real.exp_pos _).le
        (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))
    exact sub_eq_zero.mp (eq_zero_of_energy_sum_zero hω₀
      ((mul_eq_zero.mp hGt0).resolve_left (Real.exp_pos _).ne'))

private lemma damped_lyapunov_decay_rate {d ω₀ : ℝ} (hd : 0 < d) (hω₀ : 0 < ω₀) :
    let ε := min (min (d / 2) (1 / 2)) (min (ω₀ ^ 2 / 2) (d * ω₀ ^ 2 / (2 * (d ^ 2 + 1))))
    let μ := min (ω₀ ^ 2) 1 / 2
    let κ := min (ε * ω₀ ^ 2) (d / 2)
    let A := max (ω₀ ^ 2 + ε * d + ε) (1 + ε)
    0 < ε ∧ 0 < μ ∧ 0 < κ ∧ 0 < A ∧ ∀ x v : ℝ,
      μ * (x ^ 2 + v ^ 2) ≤ (ω₀ ^ 2 + ε * d) * x ^ 2 + 2 * ε * (x * v) + v ^ 2 ∧
      (ω₀ ^ 2 + ε * d) * x ^ 2 + 2 * ε * (x * v) + v ^ 2 ≤ A * (x ^ 2 + v ^ 2) ∧
      κ * (x ^ 2 + v ^ 2) ≤ 2 * ε * ω₀ ^ 2 * x ^ 2 + 2 * (d - ε) * v ^ 2 := by
  intro ε μ κ A
  have hε_pos : 0 < ε :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hε_d2 : ε ≤ d / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_half : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_w2 : ε ≤ ω₀ ^ 2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hμ1 : μ ≤ ω₀ ^ 2 / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hμ2 : μ ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  refine ⟨hε_pos, by positivity, lt_min (by positivity) (by positivity),
    lt_of_lt_of_le (by positivity) (le_max_right _ _), fun x v ↦ ?_⟩
  have hcross : |2 * ε * (x * v)| ≤ ε * x ^ 2 + ε * v ^ 2 := by
    have hab : |x * v| ≤ x ^ 2 / 2 + v ^ 2 / 2 := by
      rw [abs_mul]; nlinarith [sq_abs x, sq_abs v, sq_nonneg (|x| - |v|)]
    calc |2 * ε * (x * v)| = (2 * ε) * |x * v| := by rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (2 * ε) * (x ^ 2 / 2 + v ^ 2 / 2) := by gcongr
      _ = ε * x ^ 2 + ε * v ^ 2 := by ring
  have hneg := neg_le_abs (2 * ε * (x * v)); have hpos := le_abs_self (2 * ε * (x * v))
  have hx_l := mul_le_mul_of_nonneg_right
    (by linarith [mul_nonneg hε_pos.le hd.le] : μ ≤ ω₀ ^ 2 + ε * d - ε) (sq_nonneg x)
  have hv_l := mul_le_mul_of_nonneg_right (by linarith : μ ≤ 1 - ε) (sq_nonneg v)
  have hx_u : _ ≤ A * x ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg x)
  have hv_u : _ ≤ A * v ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg v)
  have hx_k : κ * x ^ 2 ≤ 2 * ε * ω₀ ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right
    ((min_le_left _ _).trans (by nlinarith [sq_nonneg ω₀, hε_pos])) (sq_nonneg x)
  have hv_k := mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (by linarith) : κ ≤ 2 * (d - ε)) (sq_nonneg v)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Uniform exponential decay of damped homogeneous solutions**: for every `d > 0` and
`ω₀ > 0` (covering underdamped, critically damped, and overdamped regimes uniformly), there exists
`γ > 0` such that every `C^2` solution `x_h` to `x_h'' + d x_h' + ω₀^2 x_h = 0` satisfies
`|x_h t| ≤ K * exp (-γ * t)` and `|x_h' t| ≤ K * exp (-γ * t)` for all `t ≥ 0` and some `K > 0`. -/
theorem damped_homogeneous_exp_decay {d ω₀ : ℝ} (hd : 0 < d) (hω₀ : 0 < ω₀) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {x_h : ℝ → ℝ}, ContDiff ℝ 2 x_h →
      (∀ t, deriv (deriv x_h) t + d * deriv x_h t + ω₀ ^ 2 * x_h t = 0) →
      ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t →
        |x_h t| ≤ K * Real.exp (-γ * t) ∧ |deriv x_h t| ≤ K * Real.exp (-γ * t) := by
  let ε := min (min (d / 2) (1 / 2)) (min (ω₀ ^ 2 / 2) (d * ω₀ ^ 2 / (2 * (d ^ 2 + 1))))
  let μ := min (ω₀ ^ 2) 1 / 2
  let κ := min (ε * ω₀ ^ 2) (d / 2)
  let A := max (ω₀ ^ 2 + ε * d + ε) (1 + ε)
  obtain ⟨_, hμ_pos, hκ_pos, hA_pos, hquad⟩ := damped_lyapunov_decay_rate hd hω₀
  let γ : ℝ := κ / (2 * A)
  refine ⟨γ, by positivity, fun {x_h} hx hode ↦ ?_⟩
  obtain ⟨hx0, hx1⟩ := differentiable_of_contDiff_two hx
  let V : ℝ → ℝ := fun t ↦
    (ω₀ ^ 2 + ε * d) * (x_h t) ^ 2 + 2 * ε * (x_h t * deriv x_h t) + (deriv x_h t) ^ 2
  have hV_deriv : ∀ t, HasDerivAt V
      (-(2 * ε * ω₀ ^ 2 * (x_h t) ^ 2 + 2 * (d - ε) * (deriv x_h t) ^ 2)) t := fun t ↦ by
    have h1 := ((hx0 t).hasDerivAt.fun_pow 2).const_mul (ω₀ ^ 2 + ε * d)
    have h2 := ((hx0 t).hasDerivAt.fun_mul (hx1 t).hasDerivAt).const_mul (2 * ε)
    convert (h1.fun_add h2).fun_add ((hx1 t).hasDerivAt.fun_pow 2) using 1
    have ht := hode t; linear_combination (-2 * ε * x_h t - 2 * deriv x_h t) * ht
  let W : ℝ → ℝ := fun t ↦ Real.exp (2 * γ * t) * V t
  have hW_deriv : ∀ t, HasDerivAt W
      (Real.exp (2 * γ * t) *
        (2 * γ * V t - (2 * ε * ω₀ ^ 2 * (x_h t) ^ 2 + 2 * (d - ε) * (deriv x_h t) ^ 2))) t :=
    fun t ↦ by
      convert ((hasDerivAt_const_mul (2 * γ)).exp).fun_mul (hV_deriv t) using 1; ring
  have hW_anti : Antitone W := antitone_of_hasDerivAt_nonpos hW_deriv fun t ↦ by
    obtain ⟨_, hup, hdiss⟩ := hquad (x_h t) (deriv x_h t)
    have h1 := mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ 2 * γ)
    have h2 : 2 * γ * (A * ((x_h t) ^ 2 + (deriv x_h t) ^ 2)) =
        κ * ((x_h t) ^ 2 + (deriv x_h t) ^ 2) := by
      have hA_ne : A ≠ 0 := hA_pos.ne'; simp only [γ]; field_simp [hA_ne]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  let K : ℝ := Real.sqrt (max (V 0) 1 / μ)
  have hK_pos : 0 < K :=
    Real.sqrt_pos.mpr (div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hμ_pos)
  refine ⟨K, hK_pos, fun t ht ↦ ?_⟩
  have hVt_le : V t ≤ max (V 0) 1 * Real.exp (-(2 * γ * t)) := by
    have hmul : Real.exp (2 * γ * t) * V t ≤ max (V 0) 1 :=
      (hW_anti ht).trans ((by simp [W] : W 0 = V 0) ▸ le_max_left _ _)
    calc V t = (Real.exp (2 * γ * t) * V t) * Real.exp (-(2 * γ * t)) := by
            rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
      _ ≤ max (V 0) 1 * Real.exp (-(2 * γ * t)) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
  have hsum_le : (x_h t) ^ 2 + (deriv x_h t) ^ 2 ≤ (K * Real.exp (-γ * t)) ^ 2 := by
    obtain ⟨hlow, _, _⟩ := hquad (x_h t) (deriv x_h t)
    have hdiv : (x_h t) ^ 2 + (deriv x_h t) ^ 2 ≤ (max (V 0) 1 / μ) * Real.exp (-(2 * γ * t)) :=
      calc _ ≤ V t / μ := (le_div_iff₀ hμ_pos).mpr (by linarith)
        _ ≤ (max (V 0) 1 * Real.exp (-(2 * γ * t))) / μ :=
            div_le_div_of_nonneg_right hVt_le hμ_pos.le
        _ = (max (V 0) 1 / μ) * Real.exp (-(2 * γ * t)) := by ring
    have hexp_sq : Real.exp (-(2 * γ * t)) = (Real.exp (-γ * t)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow, Real.sq_sqrt (by positivity), ← hexp_sq]; exact hdiv
  have hKexp_nonneg : 0 ≤ K * Real.exp (-γ * t) := mul_nonneg hK_pos.le (Real.exp_pos _).le
  exact ⟨abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans hsum_le) hKexp_nonneg,
    abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans hsum_le) hKexp_nonneg⟩

/-- Explicit classical `C^2` solution to the damped homogeneous Cauchy problem
`x'' + d x' + ω₀^2 x = 0`, `x 0 = x₀`, `x' 0 = x₁` for arbitrary real parameters `d, ω₀ : ℝ`,
covering all three discriminant regimes (`d^2 < 4 * ω₀^2` underdamped, `d^2 = 4 * ω₀^2`
critically damped, and `4 * ω₀^2 < d^2` overdamped). -/
theorem exists_damped_homogeneous_solution (d ω₀ x₀ x₁ : ℝ) :
    ∃ x_h : ℝ → ℝ, ContDiff ℝ 2 x_h ∧
      (∀ t, deriv (deriv x_h) t + d * deriv x_h t + ω₀ ^ 2 * x_h t = 0) ∧
      x_h 0 = x₀ ∧ deriv x_h 0 = x₁ := by
  let α : ℝ := d / 2
  rcases lt_trichotomy (d ^ 2) (4 * ω₀ ^ 2) with h_under | h_crit | h_over
  · let β : ℝ := Real.sqrt (ω₀ ^ 2 - α ^ 2)
    have hβ_sq : β ^ 2 = ω₀ ^ 2 - α ^ 2 := Real.sq_sqrt (by simp only [α]; linarith)
    have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by simp only [α]; linarith)
    let c₂ : ℝ := (x₁ + α * x₀) / β
    let x_h : ℝ → ℝ := fun t ↦ Real.exp (-α * t) * (x₀ * Real.cos (β * t) + c₂ * Real.sin (β * t))
    have hx_cd : ContDiff ℝ 2 x_h := (contDiff_const.mul contDiff_id).exp.mul
      ((contDiff_const.mul (contDiff_const.mul contDiff_id).cos).add
        (contDiff_const.mul (contDiff_const.mul contDiff_id).sin))
    have hd1 : ∀ t, HasDerivAt x_h (Real.exp (-α * t) *
        ((c₂ * β - α * x₀) * Real.cos (β * t) - (x₀ * β + α * c₂) * Real.sin (β * t))) t :=
      fun t ↦ by
        convert ((hasDerivAt_const_mul (-α)).exp).fun_mul
          ((hasDerivAt_const_mul_cos x₀ β t).fun_add (hasDerivAt_const_mul_sin c₂ β t)) using 1
        ring
    refine ⟨x_h, hx_cd, fun t ↦ ?_, by simp [x_h], ?_⟩
    · have hd1' : deriv x_h = _ := funext fun u ↦ (hd1 u).deriv
      have h2 := (hasDerivAt_const_mul_cos (c₂ * β - α * x₀) β t).fun_sub
        (hasDerivAt_const_mul_sin (x₀ * β + α * c₂) β t)
      rw [hd1', (((hasDerivAt_const_mul (-α)).exp).fun_mul h2).deriv]
      dsimp only [x_h]; rw [show ω₀ ^ 2 = α ^ 2 + β ^ 2 by linarith, show d = 2 * α by ring]; ring
    · rw [(hd1 0).deriv]; simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero,
        mul_one, sub_zero, one_mul, c₂]; field_simp [hβ_pos.ne']; ring
  · let x_h : ℝ → ℝ := fun t ↦ Real.exp (-α * t) * (x₀ + (x₁ + α * x₀) * t)
    have hx_cd : ContDiff ℝ 2 x_h :=
      (contDiff_const.mul contDiff_id).exp.mul (contDiff_const.add (contDiff_const.mul contDiff_id))
    have ha : ∀ t, HasDerivAt (fun u : ℝ ↦ x₀ + (x₁ + α * x₀) * u) (x₁ + α * x₀) t := fun t ↦ by
      simpa using (hasDerivAt_const t x₀).fun_add (hasDerivAt_const_mul (x₁ + α * x₀))
    have hd1 : ∀ t, HasDerivAt x_h
        (Real.exp (-α * t) * ((x₁ + α * x₀) - α * (x₀ + (x₁ + α * x₀) * t))) t := fun t ↦ by
      convert ((hasDerivAt_const_mul (-α)).exp).fun_mul (ha t) using 1; ring
    refine ⟨x_h, hx_cd, fun t ↦ ?_, by simp [x_h], ?_⟩
    · have hd1' : deriv x_h = _ := funext fun u ↦ (hd1 u).deriv
      have h2 : HasDerivAt (fun u ↦ (x₁ + α * x₀) - α * (x₀ + (x₁ + α * x₀) * u))
          (-α * (x₁ + α * x₀)) t := by
        convert (hasDerivAt_const t (x₁ + α * x₀)).fun_sub ((ha t).const_mul α) using 1; ring
      rw [hd1', (((hasDerivAt_const_mul (-α)).exp).fun_mul h2).deriv]
      dsimp only [x_h]
      rw [show ω₀ ^ 2 = α ^ 2 by simp only [α]; linarith, show d = 2 * α by ring]; ring
    · rw [(hd1 0).deriv]; simp only [mul_zero, Real.exp_zero, add_zero, one_mul]; ring
  · let δ : ℝ := Real.sqrt (α ^ 2 - ω₀ ^ 2)
    have hδ_sq : δ ^ 2 = α ^ 2 - ω₀ ^ 2 := Real.sq_sqrt (by simp only [α]; linarith)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by simp only [α]; linarith)
    let r₁ : ℝ := -α + δ; let r₂ : ℝ := -α - δ
    let c₁ : ℝ := (x₁ - r₂ * x₀) / (2 * δ); let c₂ : ℝ := (r₁ * x₀ - x₁) / (2 * δ)
    let x_h : ℝ → ℝ := fun t ↦ c₁ * Real.exp (r₁ * t) + c₂ * Real.exp (r₂ * t)
    have hx_cd : ContDiff ℝ 2 x_h :=
      (contDiff_const.mul (contDiff_const.mul contDiff_id).exp).add
        (contDiff_const.mul (contDiff_const.mul contDiff_id).exp)
    have hd1 : ∀ t, HasDerivAt x_h
        (c₁ * r₁ * Real.exp (r₁ * t) + c₂ * r₂ * Real.exp (r₂ * t)) t := fun t ↦
      (hasDerivAt_const_mul_exp c₁ r₁ t).fun_add (hasDerivAt_const_mul_exp c₂ r₂ t)
    have hr1 : r₁ ^ 2 + d * r₁ + ω₀ ^ 2 = 0 := by simp only [r₁, α] at *; linarith [hδ_sq]
    have hr2 : r₂ ^ 2 + d * r₂ + ω₀ ^ 2 = 0 := by simp only [r₂, α] at *; linarith [hδ_sq]
    refine ⟨x_h, hx_cd, fun t ↦ ?_, ?_, ?_⟩
    · have hd1' : deriv x_h = _ := funext fun u ↦ (hd1 u).deriv
      have hadd := (hasDerivAt_const_mul_exp (c₁ * r₁) r₁ t).fun_add
        (hasDerivAt_const_mul_exp (c₂ * r₂) r₂ t)
      rw [hd1', hadd.deriv]; dsimp only [x_h]
      linear_combination c₁ * Real.exp (r₁ * t) * hr1 + c₂ * Real.exp (r₂ * t) * hr2
    · simp only [x_h, mul_zero, Real.exp_zero, mul_one, c₁, c₂, r₁, r₂]
      field_simp [hδ_pos.ne']; ring
    · rw [(hd1 0).deriv]; simp only [mul_zero, Real.exp_zero, mul_one, c₁, c₂, r₁, r₂]
      field_simp [hδ_pos.ne']; ring

/-- Exact transcription of the printed steady-state formula in the source preprint for the damped
oscillator `x'' + d x' + ω₀^2 x = A₀ cos(ω t)` (see Formalization Notes). -/
@[nolint defsWithUnderscore]
noncomputable def dampedSteadyStatePaperFormula (ω₀ d ω A₀ t : ℝ) : ℝ :=
  (A₀ * (ω₀ ^ 2 - ω ^ 2) ^ 2 / (ω₀ ^ 2 - ω ^ 2 + (ω * d) ^ 2)) * Real.cos (ω * t) -
    (A₀ * (ω₀ ^ 2 - ω ^ 2) / (ω₀ ^ 2 - ω ^ 2 + (ω * d) ^ 2)) * Real.sin (ω * t)

/-- Defining formula for `dampedSteadyStatePaperFormula`. -/
lemma dampedSteadyStatePaperFormula_def (ω₀ d ω A₀ t : ℝ) :
    dampedSteadyStatePaperFormula ω₀ d ω A₀ t =
      (A₀ * (ω₀ ^ 2 - ω ^ 2) ^ 2 / (ω₀ ^ 2 - ω ^ 2 + (ω * d) ^ 2)) * Real.cos (ω * t) -
        (A₀ * (ω₀ ^ 2 - ω ^ 2) / (ω₀ ^ 2 - ω ^ 2 + (ω * d) ^ 2)) * Real.sin (ω * t) := by
  unfold dampedSteadyStatePaperFormula; rfl

private lemma dampedSteadyStatePaperFormula_ode_eval (ω₀ d ω A₀ t : ℝ) :
    let a := A₀ * (ω₀ ^ 2 - ω ^ 2) ^ 2 / (ω₀ ^ 2 - ω ^ 2 + (ω * d) ^ 2)
    let b := A₀ * (ω₀ ^ 2 - ω ^ 2) / (ω₀ ^ 2 - ω ^ 2 + (ω * d) ^ 2)
    deriv (deriv (dampedSteadyStatePaperFormula ω₀ d ω A₀)) t +
      d * deriv (dampedSteadyStatePaperFormula ω₀ d ω A₀) t +
      ω₀ ^ 2 * dampedSteadyStatePaperFormula ω₀ d ω A₀ t =
      (a * (ω₀ ^ 2 - ω ^ 2) - b * d * ω) * Real.cos (ω * t) +
        (-a * d * ω - b * (ω₀ ^ 2 - ω ^ 2)) * Real.sin (ω * t) := by
  intro a b
  have hd1 : ∀ s, HasDerivAt (dampedSteadyStatePaperFormula ω₀ d ω A₀)
      (-a * ω * Real.sin (ω * s) - b * ω * Real.cos (ω * s)) s := fun s ↦
    (hasDerivAt_const_mul_cos a ω s).fun_sub (hasDerivAt_const_mul_sin b ω s)
  have hd1' : deriv (dampedSteadyStatePaperFormula ω₀ d ω A₀) = _ := funext fun s ↦ (hd1 s).deriv
  have hd2 :=
    (hasDerivAt_const_mul_sin (-a * ω) ω t).fun_sub (hasDerivAt_const_mul_cos (b * ω) ω t)
  rw [hd1', hd2.deriv, dampedSteadyStatePaperFormula_def]; dsimp only [a, b]; ring

/-- **Source erratum counterexample (non-resonant parameters)**: for `ω₀ = 2`, `d = 1`, `ω = 1`,
`A₀ = 1` (all strictly positive), the printed formula `dampedSteadyStatePaperFormula` fails to
solve `x'' + d x' + ω₀^2 x = A₀ cos(ω t)`. -/
theorem not_damped_ode_dampedSteadyStatePaperFormula_nonresonant :
    ¬ (∀ t : ℝ,
      deriv (deriv (dampedSteadyStatePaperFormula 2 1 1 1)) t +
        1 * deriv (dampedSteadyStatePaperFormula 2 1 1 1) t +
        2 ^ 2 * dampedSteadyStatePaperFormula 2 1 1 1 t =
        1 * Real.cos (1 * t)) := fun h ↦ by
  have h0 := h 0; rw [dampedSteadyStatePaperFormula_ode_eval] at h0; norm_num at h0

/-- **Source erratum counterexample (resonant-frequency parameters)**: for `ω₀ = 1`, `d = 1`,
`ω = 1`, `A₀ = 1` (all strictly positive), the printed formula `dampedSteadyStatePaperFormula`
evaluates identically to `0`, failing to solve `x'' + x' + x = cos t`. -/
theorem not_damped_ode_dampedSteadyStatePaperFormula_resonant :
    ¬ (∀ t : ℝ,
      deriv (deriv (dampedSteadyStatePaperFormula 1 1 1 1)) t +
        1 * deriv (dampedSteadyStatePaperFormula 1 1 1 1) t +
        1 ^ 2 * dampedSteadyStatePaperFormula 1 1 1 1 t =
        1 * Real.cos (1 * t)) := fun h ↦ by
  have h0 := h 0; rw [dampedSteadyStatePaperFormula_ode_eval] at h0; norm_num at h0

/-- Exact repaired steady-state periodic solution for the damped sinusoidally forced oscillator
`x'' + d x' + ω₀^2 x = A₀ cos(ω t)`. -/
@[nolint defsWithUnderscore]
noncomputable def dampedSteadyState (ω₀ d ω A₀ t : ℝ) : ℝ :=
  (A₀ * (ω₀ ^ 2 - ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (ω * d) ^ 2)) * Real.cos (ω * t) +
    (A₀ * ω * d / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (ω * d) ^ 2)) * Real.sin (ω * t)

/-- Defining formula for `dampedSteadyState`. -/
lemma dampedSteadyState_def (ω₀ d ω A₀ t : ℝ) :
    dampedSteadyState ω₀ d ω A₀ t =
      (A₀ * (ω₀ ^ 2 - ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (ω * d) ^ 2)) * Real.cos (ω * t) +
        (A₀ * ω * d / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (ω * d) ^ 2)) * Real.sin (ω * t) := by
  unfold dampedSteadyState; rfl

/-- The steady-state resonance denominator `(ω₀^2 - ω^2)^2 + (ω * d)^2` is strictly positive
whenever `0 < d` and `0 < ω`. -/
theorem dampedSteadyState_denom_pos {d ω : ℝ} (hd : 0 < d) (hω : 0 < ω) (ω₀ : ℝ) :
    0 < (ω₀ ^ 2 - ω ^ 2) ^ 2 + (ω * d) ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hω hd))

/-- `dampedSteadyState ω₀ d ω A₀` is smooth (`C^n` for every `n`). -/
theorem contDiff_dampedSteadyState (n : WithTop ℕ∞) (ω₀ d ω A₀ : ℝ) :
    ContDiff ℝ n (dampedSteadyState ω₀ d ω A₀) :=
  (contDiff_const.mul (contDiff_const.mul contDiff_id).cos).add
    (contDiff_const.mul (contDiff_const.mul contDiff_id).sin)

private lemma hasDerivAt_dampedSteadyState (ω₀ d ω A₀ t : ℝ) :
    HasDerivAt (dampedSteadyState ω₀ d ω A₀)
      (-(A₀ * (ω₀ ^ 2 - ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (ω * d) ^ 2)) * ω * Real.sin (ω * t) +
        (A₀ * ω * d / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (ω * d) ^ 2)) * ω * Real.cos (ω * t)) t :=
  (hasDerivAt_const_mul_cos _ ω t).fun_add (hasDerivAt_const_mul_sin _ ω t)

/-- `dampedSteadyState ω₀ d ω A₀` solves `x'' + d x' + ω₀^2 x = A₀ cos(ω t)` whenever
`0 < d` and `0 < ω` (including at resonance `ω = ω₀`). -/
theorem dampedSteadyState_ode {d ω : ℝ} (hd : 0 < d) (hω : 0 < ω) (ω₀ A₀ t : ℝ) :
    deriv (deriv (dampedSteadyState ω₀ d ω A₀)) t +
      d * deriv (dampedSteadyState ω₀ d ω A₀) t +
      ω₀ ^ 2 * dampedSteadyState ω₀ d ω A₀ t = A₀ * Real.cos (ω * t) := by
  let D : ℝ := (ω₀ ^ 2 - ω ^ 2) ^ 2 + (ω * d) ^ 2
  have hD : D ≠ 0 := (dampedSteadyState_denom_pos hd hω ω₀).ne'
  let a : ℝ := A₀ * (ω₀ ^ 2 - ω ^ 2) / D; let b : ℝ := A₀ * ω * d / D
  have hd1 : deriv (dampedSteadyState ω₀ d ω A₀) =
      fun s ↦ -a * ω * Real.sin (ω * s) + b * ω * Real.cos (ω * s) :=
    funext fun s ↦ (hasDerivAt_dampedSteadyState ω₀ d ω A₀ s).deriv
  have hd2 :=
    (hasDerivAt_const_mul_sin (-a * ω) ω t).fun_add (hasDerivAt_const_mul_cos (b * ω) ω t)
  rw [hd1, hd2.deriv, dampedSteadyState_def]
  dsimp only [a, b]; field_simp [hD]; simp only [D]; ring

/-- `dampedSteadyState ω₀ d ω A₀` is periodic with period `2 * π / ω` (`ω ≠ 0`). -/
theorem periodic_dampedSteadyState {ω : ℝ} (hω : ω ≠ 0) (ω₀ d A₀ : ℝ) :
    Function.Periodic (dampedSteadyState ω₀ d ω A₀) (2 * Real.pi / ω) := fun t ↦ by
  simp only [dampedSteadyState_def]
  rw [show ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi by field_simp [hω],
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Initial displacement of `dampedSteadyState ω₀ d ω A₀` at `t = 0`. -/
@[simp] lemma dampedSteadyState_zero (ω₀ d ω A₀ : ℝ) :
    dampedSteadyState ω₀ d ω A₀ 0 =
      A₀ * (ω₀ ^ 2 - ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (ω * d) ^ 2) := by
  simp [dampedSteadyState_def]

/-- Initial velocity of `dampedSteadyState ω₀ d ω A₀` at `t = 0`. -/
@[simp] lemma deriv_dampedSteadyState_zero (ω₀ d ω A₀ : ℝ) :
    deriv (dampedSteadyState ω₀ d ω A₀) 0 =
      A₀ * ω ^ 2 * d / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (ω * d) ^ 2) := by
  rw [(hasDerivAt_dampedSteadyState ω₀ d ω A₀ 0).deriv]
  simp only [mul_zero, Real.sin_zero, mul_one, Real.cos_zero, zero_add]; ring

/-- **Existence and uniqueness of classical `C^2` solutions to the damped sinusoidal Cauchy
problem**: for any `0 < d`, `0 < ω₀`, `0 < ω`, `A₀ : ℝ`, and arbitrary initial data `(x₀, x₁)`,
there exists a unique `C^2` solution to `x'' + d x' + ω₀^2 x = A₀ cos(ω t)` with
`x 0 = x₀` and `x' 0 = x₁`. -/
theorem existsUnique_damped_sinusoidal_solution {d ω₀ ω : ℝ} (hd : 0 < d) (hω₀ : 0 < ω₀)
    (hω : 0 < ω) (A₀ x₀ x₁ : ℝ) :
    ∃! x : ℝ → ℝ, ContDiff ℝ 2 x ∧
      (∀ t, deriv (deriv x) t + d * deriv x t + ω₀ ^ 2 * x t = A₀ * Real.cos (ω * t)) ∧
      x 0 = x₀ ∧ deriv x 0 = x₁ := by
  let x_p := dampedSteadyState ω₀ d ω A₀
  have hp_cd : ContDiff ℝ 2 x_p := contDiff_dampedSteadyState 2 ω₀ d ω A₀
  obtain ⟨x_h, hh_cd, hh_ode, hh0, hh1⟩ :=
    exists_damped_homogeneous_solution d ω₀ (x₀ - x_p 0) (x₁ - deriv x_p 0)
  let x : ℝ → ℝ := fun t ↦ x_h t + x_p t
  have hx_cd : ContDiff ℝ 2 x := hh_cd.add hp_cd
  have hx_ode : ∀ t, deriv (deriv x) t + d * deriv x t + ω₀ ^ 2 * x t = A₀ * Real.cos (ω * t) :=
    fun t ↦ by
      simpa [x] using second_order_add_ode hh_cd hp_cd d ω₀ hh_ode
        (dampedSteadyState_ode hd hω ω₀ A₀) t
  have hx0 : x 0 = x₀ := by simp [x, hh0]
  have hx1 : deriv x 0 = x₁ := by
    rw [deriv_fun_add ((differentiable_of_contDiff_two hh_cd).1 0)
      ((differentiable_of_contDiff_two hp_cd).1 0), hh1]; ring
  exact ⟨x, ⟨hx_cd, hx_ode, hx0, hx1⟩, fun y ⟨hy_cd, hy_ode, hy0, hy1⟩ ↦ funext fun t ↦
    eq_of_damped_ode hd.le hω₀.ne' hy_cd hx_cd hy_ode hx_ode (hy0.trans hx0.symm)
      (hy1.trans hx1.symm) t⟩

/-- **Asymptotic convergence to the steady-state periodic solution**: every `C^2` solution `x` to
`x'' + d x' + ω₀^2 x = A₀ cos(ω t)` (`0 < d`, `0 < ω₀`, `0 < ω`) converges to
`dampedSteadyState ω₀ d ω A₀` as `t → +∞`. -/
theorem tendsto_damped_solution_steadyState {x : ℝ → ℝ} {d ω₀ ω A₀ : ℝ} (hd : 0 < d)
    (hω₀ : 0 < ω₀) (hω : 0 < ω) (hx : ContDiff ℝ 2 x)
    (hode : ∀ t, deriv (deriv x) t + d * deriv x t + ω₀ ^ 2 * x t = A₀ * Real.cos (ω * t)) :
    Tendsto (fun t ↦ x t - dampedSteadyState ω₀ d ω A₀ t) atTop (𝓝 0) := by
  let x_h : ℝ → ℝ := fun t ↦ x t - dampedSteadyState ω₀ d ω A₀ t
  obtain ⟨γ, hγ, hdecay⟩ := damped_homogeneous_exp_decay hd hω₀
  obtain ⟨K, -, hK⟩ := hdecay (hx.sub (contDiff_dampedSteadyState 2 ω₀ d ω A₀)) fun t ↦ by
    simpa [x_h] using second_order_diff_ode hx (contDiff_dampedSteadyState 2 ω₀ d ω A₀) d ω₀
      hode (dampedSteadyState_ode hd hω ω₀ A₀) t
  have hexp_lim : Tendsto (fun t : ℝ ↦ K * Real.exp (-γ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hγ)).mpr tendsto_id)).const_mul K
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_lim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [Real.norm_eq_abs, x_h] using (hK t ht).1

private lemma periodic_on_nonneg_damped_solution_iff_aux {x : ℝ → ℝ} {d ω₀ ω A₀ : ℝ}
    (hd : 0 < d) (hω₀ : 0 < ω₀) (hω : 0 < ω) (hx : ContDiff ℝ 2 x)
    (hode : ∀ t, deriv (deriv x) t + d * deriv x t + ω₀ ^ 2 * x t = A₀ * Real.cos (ω * t))
    (hper : ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 ≤ t → x (t + T) = x t) :
    x 0 = dampedSteadyState ω₀ d ω A₀ 0 ∧ deriv x 0 = deriv (dampedSteadyState ω₀ d ω A₀) 0 := by
  obtain ⟨T, hT, hperT⟩ := hper
  let P₀ : ℝ := 2 * Real.pi / ω; have hP₀ : 0 < P₀ := div_pos Real.two_pi_pos hω
  let y : ℝ → ℝ := fun t ↦ x t - dampedSteadyState ω₀ d ω A₀ t
  have hy_lim : Tendsto y atTop (𝓝 0) := tendsto_damped_solution_steadyState hd hω₀ hω hx hode
  have hy_zero_everywhere : ∀ t₀ : ℝ, 0 ≤ t₀ → y t₀ = 0 := fun t₀ _ ↦ by
    have hxp_per_T : ∀ t : ℝ,
        dampedSteadyState ω₀ d ω A₀ (t + T) = dampedSteadyState ω₀ d ω A₀ t := fun t ↦ by
      let g : ℝ → ℝ := fun s ↦ dampedSteadyState ω₀ d ω A₀ (s + T) - dampedSteadyState ω₀ d ω A₀ s
      have hg_per : Function.Periodic g P₀ := fun s ↦ by
        have hxp := periodic_dampedSteadyState hω.ne' ω₀ d A₀
        simp only [g, show s + P₀ + T = s + T + P₀ by ring, P₀, hxp (s + T), hxp s]
      have hg_lim : Tendsto g atTop (𝓝 0) := by
        have hlim2 := hy_lim.sub (hy_lim.comp (tendsto_atTop_add_const_right _ T tendsto_id))
        rw [sub_zero] at hlim2
        refine hlim2.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
        dsimp only [Function.comp_apply, id_eq, y, g]; rw [hperT s hs]; ring
      have hseq : Tendsto (fun n : ℕ ↦ g (t + (n : ℝ) * P₀)) atTop (𝓝 0) := hg_lim.comp
        (tendsto_atTop_add_const_left _ t (tendsto_natCast_atTop_atTop.atTop_mul_const hP₀))
      simp_rw [fun n : ℕ ↦ hg_per.nat_mul n t] at hseq
      exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hseq)
    have hy_nat : ∀ n : ℕ, y (t₀ + (n : ℝ) * T) = y t₀ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show t₀ + ((n + 1 : ℕ) : ℝ) * T = (t₀ + (n : ℝ) * T) + T by push_cast; ring,
          show y ((t₀ + (n : ℝ) * T) + T) = y (t₀ + (n : ℝ) * T) from by
            simp only [y]; rw [hperT _ (by positivity), hxp_per_T], ih]
    have hseq : Tendsto (fun n : ℕ ↦ y (t₀ + (n : ℝ) * T)) atTop (𝓝 0) := hy_lim.comp
      (tendsto_atTop_add_const_left _ t₀ (tendsto_natCast_atTop_atTop.atTop_mul_const hT))
    simp_rw [hy_nat] at hseq; exact tendsto_nhds_unique tendsto_const_nhds hseq
  have hy0 : y 0 = 0 := hy_zero_everywhere 0 le_rfl
  have hp_d := (differentiable_of_contDiff_two (contDiff_dampedSteadyState 2 ω₀ d ω A₀)).1
  have hy_diff : Differentiable ℝ y := (differentiable_of_contDiff_two hx).1.sub hp_d
  have hderiv_y0 : deriv y 0 = 0 := (uniqueDiffWithinAt_Ici 0).eq_deriv _
    (hy_diff 0).hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const 0 _ 0).congr (fun s hs ↦ hy_zero_everywhere s hs) hy0)
  have hderiv_sub : deriv y 0 = deriv x 0 - deriv (dampedSteadyState ω₀ d ω A₀) 0 :=
    deriv_fun_sub ((differentiable_of_contDiff_two hx).1 0) (hp_d 0)
  exact ⟨sub_eq_zero.mp hy0, sub_eq_zero.mp (hderiv_sub ▸ hderiv_y0)⟩

/-- **Initial-data characterization of periodic damped solutions (global `ℝ` periodicity)**:
a classical `C^2` solution `x` to `x'' + d x' + ω₀^2 x = A₀ cos(ω t)` (`0 < d`, `0 < ω₀`,
`0 < ω`) is positively periodic (`Function.IsPosPeriodic x`) if and only if
`x 0 = dampedSteadyState ω₀ d ω A₀ 0` and `deriv x 0 = deriv (dampedSteadyState ω₀ d ω A₀) 0`
(equivalently, `x = dampedSteadyState ω₀ d ω A₀`). -/
theorem isPosPeriodic_damped_solution_iff {x : ℝ → ℝ} {d ω₀ ω A₀ : ℝ} (hd : 0 < d)
    (hω₀ : 0 < ω₀) (hω : 0 < ω) (hx : ContDiff ℝ 2 x)
    (hode : ∀ t, deriv (deriv x) t + d * deriv x t + ω₀ ^ 2 * x t = A₀ * Real.cos (ω * t)) :
    Function.IsPosPeriodic x ↔
      (x 0 = dampedSteadyState ω₀ d ω A₀ 0 ∧
        deriv x 0 = deriv (dampedSteadyState ω₀ d ω A₀) 0) := by
  constructor
  · rw [Function.isPosPeriodic_iff]; rintro ⟨T, hT, hper⟩
    exact periodic_on_nonneg_damped_solution_iff_aux hd hω₀ hω hx hode ⟨T, hT, fun t _ ↦ hper t⟩
  · rintro ⟨h0, h1⟩
    rw [show x = dampedSteadyState ω₀ d ω A₀ from funext fun t ↦
        eq_of_damped_ode hd.le hω₀.ne' hx (contDiff_dampedSteadyState 2 ω₀ d ω A₀)
          hode (dampedSteadyState_ode hd hω ω₀ A₀) h0 h1 t, Function.isPosPeriodic_iff]
    exact ⟨2 * Real.pi / ω, div_pos Real.two_pi_pos hω, periodic_dampedSteadyState hω.ne' ω₀ d A₀⟩

/-- **Initial-data characterization of periodic damped solutions (one-sided `[0, ∞)`
periodicity)**: a classical `C^2` solution `x` to `x'' + d x' + ω₀^2 x = A₀ cos(ω t)` (`0 < d`,
`0 < ω₀`, `0 < ω`) is positively periodic on `[0, ∞)` if and only if
`x = dampedSteadyState ω₀ d ω A₀`, i.e. if and only if its initial data matches
`dampedSteadyState ω₀ d ω A₀` at `t = 0`. -/
theorem periodic_on_nonneg_damped_solution_iff {x : ℝ → ℝ} {d ω₀ ω A₀ : ℝ} (hd : 0 < d)
    (hω₀ : 0 < ω₀) (hω : 0 < ω) (hx : ContDiff ℝ 2 x)
    (hode : ∀ t, deriv (deriv x) t + d * deriv x t + ω₀ ^ 2 * x t = A₀ * Real.cos (ω * t)) :
    (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 ≤ t → x (t + T) = x t) ↔
      x = dampedSteadyState ω₀ d ω A₀ :=
  ⟨fun hper ↦ by
      obtain ⟨h0, h1⟩ := periodic_on_nonneg_damped_solution_iff_aux hd hω₀ hω hx hode hper
      exact funext fun t ↦ eq_of_damped_ode hd.le hω₀.ne' hx
        (contDiff_dampedSteadyState 2 ω₀ d ω A₀) hode (dampedSteadyState_ode hd hω ω₀ A₀) h0 h1 t,
   fun h ↦ h ▸ ⟨2 * Real.pi / ω, div_pos Real.two_pi_pos hω,
      fun t _ ↦ periodic_dampedSteadyState hω.ne' ω₀ d A₀ t⟩⟩

/-- **Source erratum counterexample (initial-data compatibility condition)**: for `ω₀ = 1`, `d = 1`,
`ω = 1`, `A₀ = 1`, setting the transient `x_h` in `x = x_h + x_p` to `x_h 0 = -x_p 0` and
`deriv x_h 0 = -deriv x_p 0` gives `x 0 = 0` and `deriv x 0 = 0`; any `C^2` solution `x` to
`x'' + x' + x = cos t` with those initial conditions fails to be positively periodic because
`deriv (dampedSteadyState 1 1 1 1) 0 = 1 ≠ 0` (see Formalization Notes). -/
theorem not_isPosPeriodic_damped_solution_of_neg_steadyState_transient {x : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hode : ∀ t, deriv (deriv x) t + deriv x t + x t = Real.cos t)
    (h0 : x 0 = 0) (h1 : deriv x 0 = 0) : ¬ Function.IsPosPeriodic x := fun hper ↦ by
  have hode' : ∀ t, deriv (deriv x) t + (1 : ℝ) * deriv x t + (1 : ℝ) ^ 2 * x t =
      (1 : ℝ) * Real.cos ((1 : ℝ) * t) := fun t ↦ by simpa using hode t
  have hmatch :=
    (isPosPeriodic_damped_solution_iff zero_lt_one zero_lt_one zero_lt_one hx hode').mp hper
  rw [h0, h1, dampedSteadyState_zero, deriv_dampedSteadyState_zero] at hmatch; norm_num at hmatch

/-- Non-vacuity witness for `not_isPosPeriodic_damped_solution_of_neg_steadyState_transient`: for
`ω₀ = 1`, `d = 1`, `ω = 1`, `A₀ = 1`, there exists a `C^2` solution `x` to `x'' + x' + x = cos t`
with `x 0 = 0` and `deriv x 0 = 0` that is not positively periodic. -/
theorem exists_not_isPosPeriodic_damped_solution_of_neg_steadyState_transient :
    ∃ x : ℝ → ℝ, ContDiff ℝ 2 x ∧ (∀ t, deriv (deriv x) t + deriv x t + x t = Real.cos t) ∧
      x 0 = 0 ∧ deriv x 0 = 0 ∧ ¬ Function.IsPosPeriodic x := by
  obtain ⟨x, ⟨hx, hode, h0, h1⟩, -⟩ :=
    existsUnique_damped_sinusoidal_solution zero_lt_one zero_lt_one zero_lt_one 1 0 0
  have hode' : ∀ t, deriv (deriv x) t + deriv x t + x t = Real.cos t := fun t ↦ by
    simpa using hode t
  exact ⟨x, hx, hode', h0, h1,
    not_isPosPeriodic_damped_solution_of_neg_steadyState_transient hx hode' h0 h1⟩

end

end Papers.arxiv_2407_17144
