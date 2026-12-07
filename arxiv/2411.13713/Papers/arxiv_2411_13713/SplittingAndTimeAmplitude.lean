module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, Nikolay A. Kudryashov,
   "Closed-form solutions of the nonlinear Schr\"odinger equation with arbitrary dispersion and
   potential", arXiv:2411.13713 (v2), https://arxiv.org/abs/2411.13713v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13713.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Splitting-Principle and Time-Dependent Amplitude Solutions of the GNLSE

Formalization of Sections 3.2 (Case 2) and 3.3 of Polyanin and Kudryashov (`arXiv:2411.13713v2`),
constructing exact closed-form solutions of the general nonlinear Schrödinger equation
`\eqref{eq01}`:
$$i u_t + [f(|u|) u]_{xx} + g(|u|) u = 0.$$

## Main declarations

- `splitting_reduction`: splitting-principle reduction for `r = r(x)` and
  `\varphi(x, t) = a(t) I_0(x) + b(t)` (`\eqref{eq33}`--`\eqref{eq35}`).
- `splitting_parametric_solution_ne_zero`: parametric solution `\eqref{eq37}` and ODE `\eqref{eq36}`
  in Subcase 2.1 (`A_1 \ne 0`).
- `splitting_time_coeffs_pos`, `splitting_time_coeffs_neg`, `splitting_time_coeffs_zero`:
  elementary time-coefficient solutions `\eqref{eq38}`--`\eqref{eq39}` for `A_1 B_1 > 0`,
  `A_1 B_1 < 0`, and `B_1 = 0`.
- `splitting_example5_solution`: closed-form solution of Example 5 (`\eqref{eq39*}`).
- `splitting_parametric_solution_zero`: parametric solution `\eqref{eq40**}` and elementary
  time-coefficient formulas in Subcase 2.2 (`A_1 = 0`).
- `time_amplitude_ode_system`: reduction of `r = r(t)`, `\varphi = a(t) x^2 + b(t) x + c(t)`
  (`\eqref{eq09}`) to the 4-ODE system `\eqref{eq10}`.
- `time_amplitude_first_integrals`: first integrals `a = C_1 r^2`, `b = C_2 r^2`
  (`\eqref{eq10*}`).
- `time_amplitude_quadrature_solution`, `time_amplitude_specialized_solution`: general quadrature
  solution (`\eqref{eq11}`--`\eqref{eq12}`) and spatially shifted specialization (`\eqref{eq12*}`).
- `time_amplitude_power_dispersion_solution`: power-law dispersion closed-form solution of
  Example 6.

## Source correspondence

- `main.tex` (`arXiv:2411.13713v2`), Section 3.2 Case 2
  (`\eqref{eq33}`--`\eqref{eq40**}`, Example 5, lines 613--720) and Section 3.3
  (`\eqref{eq09}`--`\eqref{eq12*}`, Example 6, lines 721--778).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2411_13713

public section

private theorem hasDerivAt_zpow_neg_two {h hx : ℝ → ℝ} {x : ℝ}
    (hh_ne : h x ≠ 0) (hhx : HasDerivAt h (hx x) x) :
    HasDerivAt (fun y ↦ (h y) ^ (-2 : ℤ)) (-2 * (h x) ^ (-3 : ℤ) * hx x) x := by
  have hsq : HasDerivAt (fun y ↦ (h y) ^ 2) ((2 : ℕ) * (h x) ^ 1 * hx x) x :=
    hhx.pow 2
  have hinv : HasDerivAt (fun y ↦ ((h y) ^ 2)⁻¹)
      (-((2 : ℕ) * (h x) ^ 1 * hx x) / ((h x) ^ 2) ^ 2) x :=
    hsq.inv (pow_ne_zero 2 hh_ne)
  have heq : (fun y ↦ ((h y) ^ 2)⁻¹) = (fun y ↦ (h y) ^ (-2 : ℤ)) := by
    ext y
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  rw [heq] at hinv
  refine hinv.congr_deriv ?_
  rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  push_cast
  field_simp [hh_ne]

private theorem sech_sq_eq_one_sub_tanh_sq (u : ℝ) :
    1 / Real.cosh u ^ 2 = 1 - Real.tanh u ^ 2 := by
  have hcosh : Real.cosh u ≠ 0 := ne_of_gt (Real.cosh_pos u)
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh]
  linarith [Real.cosh_sq_sub_sinh_sq u]

private theorem sec_sq_eq_one_add_tan_sq {u : ℝ} (hcos : Real.cos u ≠ 0) :
    1 / Real.cos u ^ 2 = 1 + Real.tan u ^ 2 := by
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hcos]
  linarith [Real.sin_sq_add_cos_sq u]

/-- Splitting-principle reduction for time-periodic solutions with spatially varying amplitude
`r = r(x)` and phase `\varphi(x, t) = a(t) I_0(x) + b(t)` (`Section 3.2`, Case 2,
`\eqref{eq33}`--`\eqref{eq35}`, lines 613--633): when `(a, b)` satisfies the Riccati-type ODE
system `a'(t) = -A_1 a(t)^2 + B_1`, `b'(t) = -A_2 a(t)^2 + B_2` (`\eqref{eq33}`) on `I_t`,
`I_0'(x) = h(x)^{-2}` with `h(x) = r(x) f(r(x)) \ne 0` and `r(x) > 0` on an open spatial set `I_x`,
and the integro-differential system `\eqref{eq34}`--`\eqref{eq35}` holds,
`u(x, t) = r(x) e^{i (a(t) I_0(x) + b(t))}` solves `\eqref{eq01}` on `I_x \times I_t`. -/
theorem splitting_reduction {I_x I_t : Set ℝ} (hIx : IsOpen I_x)
    {f g r hx hxx I₀ a b : ℝ → ℝ} {A₁ B₁ A₂ B₂ : ℝ}
    (hr_pos : ∀ x ∈ I_x, 0 < r x)
    (hh_ne : ∀ x ∈ I_x, r x * f (r x) ≠ 0)
    (hhx : ∀ x ∈ I_x, HasDerivAt (fun y ↦ r y * f (r y)) (hx x) x)
    (hhxx : ∀ x ∈ I_x, HasDerivAt hx (hxx x) x)
    (hI₀ : ∀ x ∈ I_x, HasDerivAt I₀ ((r x * f (r x)) ^ (-2 : ℤ)) x)
    (ha : ∀ t ∈ I_t, HasDerivAt a (-A₁ * a t ^ 2 + B₁) t)
    (hb : ∀ t ∈ I_t, HasDerivAt b (-A₂ * a t ^ 2 + B₂) t)
    (heq34 : ∀ x ∈ I_x,
      A₁ * I₀ x + A₂ - (r x)⁻¹ * (r x * f (r x)) ^ (-3 : ℤ) = 0)
    (heq35 : ∀ x ∈ I_x,
      -B₁ * I₀ x - B₂ + (r x)⁻¹ * (hxx x + r x * g (r x)) = 0) :
    IsGNLSESolutionOn (I_x ×ˢ I_t) f g
      (polarWave (fun x _ ↦ r x) (fun x t ↦ a t * I₀ x + b t)) := by
  let r₂ : ℝ → ℝ → ℝ := fun x _ ↦ r x
  let φ : ℝ → ℝ → ℝ := fun x t ↦ a t * I₀ x + b t
  let h : ℝ → ℝ := fun x ↦ r x * f (r x)
  let h₂ : ℝ → ℝ → ℝ := fun x _ ↦ h x
  let hx₂ : ℝ → ℝ → ℝ := fun x _ ↦ hx x
  let hxx₂ : ℝ → ℝ → ℝ := fun x _ ↦ hxx x
  let φt : ℝ → ℝ → ℝ := fun x t ↦ (-A₁ * a t ^ 2 + B₁) * I₀ x + (-A₂ * a t ^ 2 + B₂)
  let φx : ℝ → ℝ → ℝ := fun x t ↦ a t * (h x) ^ (-2 : ℤ)
  let φxx : ℝ → ℝ → ℝ := fun x t ↦ a t * (-2 * (h x) ^ (-3 : ℤ) * hx x)
  have hnhds : ∀ x ∈ I_x, ∀ᶠ y in nhds x, y ∈ I_x := fun x hx_mem ↦ hIx.eventually_mem hx_mem
  have hφt : ∀ x, ∀ t ∈ I_t, HasDerivAt (fun s ↦ φ x s) (φt x t) t := by
    intro x t ht
    exact ((ha t ht).mul_const (I₀ x)).add (hb t ht)
  have hφx : ∀ x ∈ I_x, ∀ t, HasDerivAt (fun y ↦ φ y t) (φx x t) x := by
    intro x hx_mem t
    exact ((hI₀ x hx_mem).const_mul (a t)).add_const (b t)
  have hφxx : ∀ x ∈ I_x, ∀ t, HasDerivAt (fun y ↦ φx y t) (φxx x t) x := by
    intro x hx_mem t
    exact (hasDerivAt_zpow_neg_two (h := h) (hh_ne x hx_mem) (hhx x hx_mem)).const_mul (a t)
  have h1 : ∀ x ∈ I_x, ∀ t,
      HasDerivAt (fun y ↦ nlsDispersion f (polarWave r₂ φ) y t)
        (((hx₂ x t : ℂ) + Complex.I * (h₂ x t : ℂ) * (φx x t : ℂ)) *
          Complex.exp ((φ x t : ℂ) * Complex.I)) x := by
    intro x hx_mem t
    exact nlsDispersion_polarWave_hasDerivAt_x (h := h₂) (hx := hx₂)
      ((hnhds x hx_mem).mono fun y hy ↦ le_of_lt (hr_pos y hy))
      (Filter.Eventually.of_forall fun _ ↦ rfl)
      (hhx x hx_mem) (hφx x hx_mem t)
  have h2 : ∀ x ∈ I_x, ∀ t,
      HasDerivAt (fun y ↦ deriv (fun z ↦ nlsDispersion f (polarWave r₂ φ) z t) y)
        ((((hxx₂ x t - h₂ x t * (φx x t) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * hx₂ x t * φx x t + h₂ x t * φxx x t : ℝ) : ℂ)) *
          Complex.exp ((φ x t : ℂ) * Complex.I)) x := by
    intro x hx_mem t
    exact nlsDispersion_polarWave_hasSecondDerivAt_x (h := h₂) (hx := hx₂) (hxx := hxx₂)
      ((hnhds x hx_mem).mono fun y hy ↦ h1 y hy t)
      (hhx x hx_mem) (hhxx x hx_mem) (hφx x hx_mem t) (hφxx x hx_mem t)
  refine isGNLSESolutionOn_of_hasDerivAt
    (ut := fun x t ↦ (((0 : ℝ) : ℂ) + Complex.I * (r₂ x t : ℂ) * (φt x t : ℂ)) *
      Complex.exp ((φ x t : ℂ) * Complex.I))
    (wx := fun x t ↦ ((hx₂ x t : ℂ) + Complex.I * (h₂ x t : ℂ) * (φx x t : ℂ)) *
      Complex.exp ((φ x t : ℂ) * Complex.I))
    (wxx := fun x t ↦ (((hxx₂ x t - h₂ x t * (φx x t) ^ 2 : ℝ) : ℂ) +
      Complex.I * ((2 * hx₂ x t * φx x t + h₂ x t * φxx x t : ℝ) : ℂ)) *
      Complex.exp ((φ x t : ℂ) * Complex.I))
    (fun p hp ↦ polarWave_hasDerivAt_t (r := r₂) (φ := φ) (rt := fun _ _ ↦ 0) (φt := φt)
      (hasDerivAt_const p.2 (r p.1)) (hφt p.1 p.2 hp.2))
    (fun p hp ↦ (hnhds p.1 hp.1).mono fun y hy ↦ h1 y hy p.2)
    (fun p hp ↦ (h2 p.1 hp.1 p.2).congr_of_eventuallyEq
      ((hnhds p.1 hp.1).mono fun y hy ↦ (h1 y hy p.2).deriv.symm)) ?_
  intro p hp
  rcases hp with ⟨hx_mem, ht_mem⟩
  have hr_ne : r p.1 ≠ 0 := ne_of_gt (hr_pos p.1 hx_mem)
  have hh_p : h p.1 ≠ 0 := hh_ne p.1 hx_mem
  have hre : -r p.1 * φt p.1 p.2 + hxx p.1 - h p.1 * (φx p.1 p.2) ^ 2 +
      r p.1 * g (r p.1) = 0 := by
    have h34 := heq34 p.1 hx_mem
    have h35 := heq35 p.1 hx_mem
    have hpow : h p.1 * ((h p.1) ^ (-2 : ℤ)) ^ 2 = (h p.1) ^ (-3 : ℤ) := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl,
        show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      field_simp [hh_p]
    have hid : -r p.1 * φt p.1 p.2 + hxx p.1 - h p.1 * (φx p.1 p.2) ^ 2 +
        r p.1 * g (r p.1) =
        r p.1 * a p.2 ^ 2 * (A₁ * I₀ p.1 + A₂ - (r p.1)⁻¹ * (h p.1) ^ (-3 : ℤ)) +
        r p.1 * (-B₁ * I₀ p.1 - B₂ + (r p.1)⁻¹ * (hxx p.1 + r p.1 * g (r p.1))) := by
      dsimp only [φt, φx, r₂, h₂]
      rw [mul_pow,
        show h p.1 * (a p.2 ^ 2 * ((h p.1) ^ (-2 : ℤ)) ^ 2) =
          a p.2 ^ 2 * (h p.1 * ((h p.1) ^ (-2 : ℤ)) ^ 2) by ring,
        hpow]
      field_simp [hr_ne]
      ring
    rw [hid, h34, h35]
    ring
  have him : 2 * hx p.1 * φx p.1 p.2 + h p.1 * φxx p.1 p.2 = 0 := by
    dsimp only [φx, φxx]
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl,
      show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    field_simp [hh_p]
    ring
  rw [polarWave_norm (le_of_lt (hr_pos p.1 hx_mem)), polarWave_apply]
  set E := Complex.exp ((φ p.1 p.2 : ℂ) * Complex.I)
  have hcomb : Complex.I * ((((0 : ℝ) : ℂ) + Complex.I * (r p.1 : ℂ) * (φt p.1 p.2 : ℂ)) * E) +
      ((((hxx p.1 - h p.1 * (φx p.1 p.2) ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * hx p.1 * φx p.1 p.2 + h p.1 * φxx p.1 p.2 : ℝ) : ℂ)) * E) +
      (g (r p.1) : ℂ) * ((r p.1 : ℂ) * E) =
      (((-r p.1 * φt p.1 p.2 + hxx p.1 - h p.1 * (φx p.1 p.2) ^ 2 +
          r p.1 * g (r p.1) : ℝ) : ℂ) +
        Complex.I * ((2 * hx p.1 * φx p.1 p.2 + h p.1 * φxx p.1 p.2 : ℝ) : ℂ)) * E := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  dsimp only [r₂, h₂, hx₂, hxx₂]
  rw [hcomb, hre, him]
  simp

/-- Parametric solution of the integro-differential system `\eqref{eq34}`--`\eqref{eq35}` and
equivalent ODE `\eqref{eq36}` in Subcase 2.1 (`A_1 \ne 0`, `\eqref{eq37}`, lines 634--658):
for any twice-differentiable `h(x)` and primitive `J(x)` with `J'(x) = h(x)^{-2}`, setting
`r(x) = h(x)^{-3} (A_1 J(x) + A_2)^{-1}`, `f(r(x)) = h(x)^4 (A_1 J(x) + A_2)`, and
`g(r(x)) = B_2 - B_1 (A_2 / A_1) + (B_1 / A_1 - h(x)^3 h''(x)) (A_1 J(x) + A_2)` satisfies
`r(x) f(r(x)) = h(x)`, `\eqref{eq34}`, `\eqref{eq36}`, and `\eqref{eq35}`, and yields an exact
solution of `\eqref{eq01}` whenever `r(x) > 0` and `(a, b)` solves `\eqref{eq33}`. -/
theorem splitting_parametric_solution_ne_zero {I_x I_t : Set ℝ} (hIx : IsOpen I_x)
    {f g r h hx hxx J a b : ℝ → ℝ} {A₁ B₁ A₂ B₂ : ℝ}
    (hA₁ : A₁ ≠ 0)
    (hh_ne : ∀ x ∈ I_x, h x ≠ 0)
    (hS_ne : ∀ x ∈ I_x, A₁ * J x + A₂ ≠ 0)
    (hr_pos : ∀ x ∈ I_x, 0 < r x)
    (hr_eq : ∀ x ∈ I_x, r x = (h x) ^ (-3 : ℤ) * (A₁ * J x + A₂)⁻¹)
    (hf_eq : ∀ x ∈ I_x, f (r x) = (h x) ^ (4 : ℤ) * (A₁ * J x + A₂))
    (hg_eq : ∀ x ∈ I_x,
      g (r x) = B₂ - B₁ * (A₂ / A₁) + (B₁ / A₁ - (h x) ^ 3 * hxx x) * (A₁ * J x + A₂))
    (hhx : ∀ x ∈ I_x, HasDerivAt h (hx x) x)
    (hhxx : ∀ x ∈ I_x, HasDerivAt hx (hxx x) x)
    (hJ : ∀ x ∈ I_x, HasDerivAt J ((h x) ^ (-2 : ℤ)) x)
    (ha : ∀ t ∈ I_t, HasDerivAt a (-A₁ * a t ^ 2 + B₁) t)
    (hb : ∀ t ∈ I_t, HasDerivAt b (-A₂ * a t ^ 2 + B₂) t) :
    (∀ x ∈ I_x, r x * f (r x) = h x) ∧
    (∀ x ∈ I_x, A₁ * J x + A₂ - (r x)⁻¹ * (h x) ^ (-3 : ℤ) = 0) ∧
    (∀ x ∈ I_x,
      hxx x - (B₁ / A₁) * (h x) ^ (-3 : ℤ) + (B₁ * (A₂ / A₁) - B₂) * r x + r x * g (r x) = 0) ∧
    (∀ x ∈ I_x, -B₁ * J x - B₂ + (r x)⁻¹ * (hxx x + r x * g (r x)) = 0) ∧
    IsGNLSESolutionOn (I_x ×ˢ I_t) f g
      (polarWave (fun x _ ↦ r x) (fun x t ↦ a t * J x + b t)) := by
  have hrf : ∀ x ∈ I_x, r x * f (r x) = h x := by
    intro x hx_mem
    rw [hf_eq x hx_mem, hr_eq x hx_mem,
      show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    have hh_x := hh_ne x hx_mem
    have hS_x := hS_ne x hx_mem
    field_simp [hh_x, hS_x]
  have h34 : ∀ x ∈ I_x, A₁ * J x + A₂ - (r x)⁻¹ * (h x) ^ (-3 : ℤ) = 0 := by
    intro x hx_mem
    rw [hr_eq x hx_mem, show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    have hh_x := hh_ne x hx_mem
    have hS_x := hS_ne x hx_mem
    field_simp [hh_x, hS_x]
    ring
  have h36 : ∀ x ∈ I_x,
      hxx x - (B₁ / A₁) * (h x) ^ (-3 : ℤ) + (B₁ * (A₂ / A₁) - B₂) * r x + r x * g (r x) = 0 := by
    intro x hx_mem
    rw [hg_eq x hx_mem, hr_eq x hx_mem,
      show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    have hh_x := hh_ne x hx_mem
    have hS_x := hS_ne x hx_mem
    field_simp [hA₁, hh_x, hS_x]
    ring
  have h35 : ∀ x ∈ I_x, -B₁ * J x - B₂ + (r x)⁻¹ * (hxx x + r x * g (r x)) = 0 := by
    intro x hx_mem
    rw [hg_eq x hx_mem, hr_eq x hx_mem,
      show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    have hh_x := hh_ne x hx_mem
    have hS_x := hS_ne x hx_mem
    have hS_x' : J x * A₁ + A₂ ≠ 0 := by rwa [mul_comm]
    field_simp [hA₁, hh_x, hS_x, hS_x']
    ring
  have hnhds : ∀ x ∈ I_x, ∀ᶠ y in nhds x, y ∈ I_x := fun x hx_mem ↦ hIx.eventually_mem hx_mem
  refine ⟨hrf, h34, h36, h35, ?_⟩
  refine splitting_reduction hIx hr_pos
    (fun x hx_mem ↦ by rw [hrf x hx_mem]; exact hh_ne x hx_mem)
    (fun x hx_mem ↦ (hhx x hx_mem).congr_of_eventuallyEq
      ((hnhds x hx_mem).mono fun y hy ↦ hrf y hy))
    hhxx
    (fun x hx_mem ↦ by rw [hrf x hx_mem]; exact hJ x hx_mem)
    ha hb
    (fun x hx_mem ↦ by rw [hrf x hx_mem]; exact h34 x hx_mem)
    h35

/-- Elementary hyperbolic-tangent time coefficients `a(t)` and `b(t)` solving `\eqref{eq33}`
when `A_1 B_1 > 0` (`\eqref{eq38}`--`\eqref{eq39}`, first branch, lines 663, 668). -/
theorem splitting_time_coeffs_pos {A₁ B₁ A₂ B₂ C₁ C₂ : ℝ} (hAB : 0 < A₁ * B₁) (t : ℝ) :
    let ω := Real.sqrt (A₁ * B₁)
    let a : ℝ → ℝ := fun s ↦ (B₁ / ω) * Real.tanh (ω * s + C₁)
    let b : ℝ → ℝ := fun s ↦
      (B₂ - A₂ * (B₁ / A₁)) * s + (A₂ * B₁ / (A₁ * ω)) * Real.tanh (ω * s + C₁) + C₂
    HasDerivAt a (-A₁ * a t ^ 2 + B₁) t ∧ HasDerivAt b (-A₂ * a t ^ 2 + B₂) t := by
  dsimp only
  set ω := Real.sqrt (A₁ * B₁)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hAB
  have hω_ne : ω ≠ 0 := ne_of_gt hω_pos
  have hω_sq : ω ^ 2 = A₁ * B₁ := Real.sq_sqrt (le_of_lt hAB)
  have hAB_ne : A₁ * B₁ ≠ 0 := ne_of_gt hAB
  have hA₁ : A₁ ≠ 0 := left_ne_zero_of_mul hAB_ne
  have hlin : HasDerivAt (fun s ↦ ω * s + C₁) ω t := by
    simpa using ((hasDerivAt_id t).const_mul ω).add_const C₁
  have htanh : HasDerivAt (fun s ↦ Real.tanh (ω * s + C₁))
      ((1 - Real.tanh (ω * t + C₁) ^ 2) * ω) t := by
    have hd := (Real.hasDerivAt_tanh (ω * t + C₁)).comp t hlin
    refine hd.congr_deriv ?_
    rw [sech_sq_eq_one_sub_tanh_sq]
  refine ⟨?_, ?_⟩
  · refine (htanh.const_mul (B₁ / ω)).congr_deriv ?_
    calc
      (B₁ / ω) * ((1 - Real.tanh (ω * t + C₁) ^ 2) * ω)
        = B₁ - B₁ ^ 2 / ω ^ 2 * A₁ * Real.tanh (ω * t + C₁) ^ 2 := by
          rw [hω_sq]
          field_simp [hA₁, hAB_ne]
      _ = -A₁ * ((B₁ / ω) * Real.tanh (ω * t + C₁)) ^ 2 + B₁ := by
          field_simp [hω_ne]
          ring
  · have hlin2 : HasDerivAt (fun s ↦ (B₂ - A₂ * (B₁ / A₁)) * s) (B₂ - A₂ * (B₁ / A₁)) t := by
      simpa using (hasDerivAt_id t).const_mul (B₂ - A₂ * (B₁ / A₁))
    refine ((hlin2.add (htanh.const_mul (A₂ * B₁ / (A₁ * ω)))).add_const C₂).congr_deriv ?_
    calc
      B₂ - A₂ * (B₁ / A₁) + (A₂ * B₁ / (A₁ * ω)) * ((1 - Real.tanh (ω * t + C₁) ^ 2) * ω)
        = B₂ - A₂ * B₁ ^ 2 / ω ^ 2 * Real.tanh (ω * t + C₁) ^ 2 := by
          rw [hω_sq]
          field_simp [hA₁, hAB_ne]
          ring
      _ = -A₂ * ((B₁ / ω) * Real.tanh (ω * t + C₁)) ^ 2 + B₂ := by
          field_simp [hω_ne]
          ring

/-- Elementary tangent time coefficients `a(t)` and `b(t)` solving `\eqref{eq33}` when
`A_1 B_1 < 0` and `\cos(\sqrt{|A_1 B_1|} t + C_1) \ne 0` (`\eqref{eq38}`--`\eqref{eq39}`,
second branch, lines 664, 669). -/
theorem splitting_time_coeffs_neg {A₁ B₁ A₂ B₂ C₁ C₂ t : ℝ} (hAB : A₁ * B₁ < 0)
    (hcos : Real.cos (Real.sqrt |A₁ * B₁| * t + C₁) ≠ 0) :
    let ω := Real.sqrt |A₁ * B₁|
    let a : ℝ → ℝ := fun s ↦ (B₁ / ω) * Real.tan (ω * s + C₁)
    let b : ℝ → ℝ := fun s ↦
      (B₂ - A₂ * (B₁ / A₁)) * s + (A₂ * B₁ / (A₁ * ω)) * Real.tan (ω * s + C₁) + C₂
    HasDerivAt a (-A₁ * a t ^ 2 + B₁) t ∧ HasDerivAt b (-A₂ * a t ^ 2 + B₂) t := by
  dsimp only
  set ω := Real.sqrt |A₁ * B₁|
  have habs_pos : 0 < |A₁ * B₁| := abs_pos.mpr (ne_of_lt hAB)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr habs_pos
  have hω_ne : ω ≠ 0 := ne_of_gt hω_pos
  have hω_sq : ω ^ 2 = -(A₁ * B₁) := by
    rw [Real.sq_sqrt (le_of_lt habs_pos), abs_of_neg hAB]
  have hAB_ne : A₁ * B₁ ≠ 0 := ne_of_lt hAB
  have hA₁ : A₁ ≠ 0 := left_ne_zero_of_mul hAB_ne
  have hlin : HasDerivAt (fun s ↦ ω * s + C₁) ω t := by
    simpa using ((hasDerivAt_id t).const_mul ω).add_const C₁
  have htan : HasDerivAt (fun s ↦ Real.tan (ω * s + C₁))
      ((1 + Real.tan (ω * t + C₁) ^ 2) * ω) t := by
    have hd := (Real.hasDerivAt_tan hcos).comp t hlin
    refine hd.congr_deriv ?_
    rw [sec_sq_eq_one_add_tan_sq hcos]
  refine ⟨?_, ?_⟩
  · refine (htan.const_mul (B₁ / ω)).congr_deriv ?_
    calc
      (B₁ / ω) * ((1 + Real.tan (ω * t + C₁) ^ 2) * ω)
        = B₁ - B₁ ^ 2 / ω ^ 2 * A₁ * Real.tan (ω * t + C₁) ^ 2 := by
          rw [hω_sq]
          field_simp [hA₁, hAB_ne]
          ring
      _ = -A₁ * ((B₁ / ω) * Real.tan (ω * t + C₁)) ^ 2 + B₁ := by
          field_simp [hω_ne]
          ring
  · have hlin2 : HasDerivAt (fun s ↦ (B₂ - A₂ * (B₁ / A₁)) * s) (B₂ - A₂ * (B₁ / A₁)) t := by
      simpa using (hasDerivAt_id t).const_mul (B₂ - A₂ * (B₁ / A₁))
    refine ((hlin2.add (htan.const_mul (A₂ * B₁ / (A₁ * ω)))).add_const C₂).congr_deriv ?_
    calc
      B₂ - A₂ * (B₁ / A₁) + (A₂ * B₁ / (A₁ * ω)) * ((1 + Real.tan (ω * t + C₁) ^ 2) * ω)
        = B₂ - A₂ * B₁ ^ 2 / ω ^ 2 * Real.tan (ω * t + C₁) ^ 2 := by
          rw [hω_sq]
          field_simp [hA₁, hAB_ne]
          ring
      _ = -A₂ * ((B₁ / ω) * Real.tan (ω * t + C₁)) ^ 2 + B₂ := by
          field_simp [hω_ne]
          ring

/-- Elementary rational time coefficients `a(t)` and `b(t)` solving `\eqref{eq33}` when
`B_1 = 0`, `A_1 \ne 0`, and `A_1 t + C_1 \ne 0` (`\eqref{eq38}`--`\eqref{eq39}`, third branch,
lines 666, 671). -/
theorem splitting_time_coeffs_zero {A₁ A₂ B₂ C₁ C₂ t : ℝ} (hA₁ : A₁ ≠ 0)
    (ht : A₁ * t + C₁ ≠ 0) :
    let a : ℝ → ℝ := fun s ↦ (A₁ * s + C₁)⁻¹
    let b : ℝ → ℝ := fun s ↦ A₂ / (A₁ * (A₁ * s + C₁)) + B₂ * s + C₂
    HasDerivAt a (-A₁ * a t ^ 2 + 0) t ∧ HasDerivAt b (-A₂ * a t ^ 2 + B₂) t := by
  dsimp only
  have hlin : HasDerivAt (fun s ↦ A₁ * s + C₁) A₁ t := by
    simpa using ((hasDerivAt_id t).const_mul A₁).add_const C₁
  have hinv : HasDerivAt (fun s ↦ (A₁ * s + C₁)⁻¹) (-A₁ / (A₁ * t + C₁) ^ 2) t :=
    hlin.inv ht
  refine ⟨?_, ?_⟩
  · refine hinv.congr_deriv ?_
    field_simp [ht]
    ring
  · have hlin2 : HasDerivAt (fun s ↦ B₂ * s) B₂ t := by
      simpa using (hasDerivAt_id t).const_mul B₂
    have heq : (fun s ↦ A₂ / (A₁ * (A₁ * s + C₁)) + B₂ * s + C₂) =
        (fun s ↦ (A₂ / A₁) * (A₁ * s + C₁)⁻¹ + B₂ * s + C₂) := by
      ext s
      field_simp [hA₁]
    rw [heq]
    refine (((hinv.const_mul (A₂ / A₁)).add hlin2).add_const C₂).congr_deriv ?_
    field_simp [hA₁, ht]

/-- Exact closed-form solution of Example 5 (`\eqref{eq39*}`, lines 677--697): for constant
dispersion `f(\rho) = 1` and potential
`g(\rho) = B_2 + (B_1 / A_1) \rho^{-4} - \frac{3}{16} A_1^2 \rho^4` (`A_1 > 0`),
`u(x, t) = r(x) e^{i \varphi(x, t)}` with `r(x) = \sqrt{2 / (A_1 (x + C_3))}` and
`\varphi(x, t) = \frac{1}{4} A_1 a(t) (x + C_3)^2 + b(t)` solves `\eqref{eq01}` on
`{x | 0 < x + C_3} \times I_t` whenever `a'(t) = -A_1 a(t)^2 + B_1` and `b'(t) = B_2`
(corresponding to `A_2 = 0` in `\eqref{eq33}`--`\eqref{eq39}`). -/
theorem splitting_example5_solution {I_t : Set ℝ} {a b : ℝ → ℝ} {A₁ B₁ B₂ C₃ : ℝ}
    (hA₁ : 0 < A₁)
    (ha : ∀ t ∈ I_t, HasDerivAt a (-A₁ * a t ^ 2 + B₁) t)
    (hb : ∀ t ∈ I_t, HasDerivAt b B₂ t) :
    let r : ℝ → ℝ := fun x ↦ Real.sqrt (2 / (A₁ * (x + C₃)))
    let φ : ℝ → ℝ → ℝ := fun x t ↦ (1 / 4 : ℝ) * A₁ * a t * (x + C₃) ^ 2 + b t
    let g : ℝ → ℝ := fun ρ ↦ B₂ + (B₁ / A₁) * ρ ^ (-4 : ℤ) - (3 / 16 : ℝ) * A₁ ^ 2 * ρ ^ 4
    IsGNLSESolutionOn ({x : ℝ | 0 < x + C₃} ×ˢ I_t) (fun _ ↦ 1) g
      (polarWave (fun x _ ↦ r x) φ) := by
  dsimp only
  let I_x : Set ℝ := {x : ℝ | 0 < x + C₃}
  have hIx : IsOpen I_x := isOpen_lt continuous_const (continuous_id.add continuous_const)
  let r : ℝ → ℝ := fun x ↦ Real.sqrt (2 / (A₁ * (x + C₃)))
  let hx : ℝ → ℝ := fun x ↦ -r x / (2 * (x + C₃))
  let hxx : ℝ → ℝ := fun x ↦ 3 * r x / (4 * (x + C₃) ^ 2)
  let I₀ : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * A₁ * (x + C₃) ^ 2
  have hA₁_ne : A₁ ≠ 0 := ne_of_gt hA₁
  have hr_pos : ∀ x ∈ I_x, 0 < r x := by
    intro x hx_mem
    exact Real.sqrt_pos.mpr (div_pos two_pos (mul_pos hA₁ hx_mem))
  have hr_sq : ∀ x ∈ I_x, r x ^ 2 = 2 / (A₁ * (x + C₃)) := by
    intro x hx_mem
    exact Real.sq_sqrt (le_of_lt (div_pos two_pos (mul_pos hA₁ hx_mem)))
  have hrx : ∀ x ∈ I_x, HasDerivAt r (hx x) x := by
    intro x hx_mem
    have hx_ne : x + C₃ ≠ 0 := ne_of_gt hx_mem
    have hu_ne : 2 / (A₁ * (x + C₃)) ≠ 0 := ne_of_gt (div_pos two_pos (mul_pos hA₁ hx_mem))
    have hu : HasDerivAt (fun y ↦ 2 / (A₁ * (y + C₃))) (-2 / (A₁ * (x + C₃) ^ 2)) x := by
      have hden : HasDerivAt (fun y ↦ A₁ * (y + C₃)) A₁ x := by
        simpa using ((hasDerivAt_id x).add_const C₃).const_mul A₁
      have hinv := hden.inv (mul_ne_zero hA₁_ne hx_ne)
      have heq : (fun y ↦ 2 / (A₁ * (y + C₃))) = (fun y ↦ 2 * (A₁ * (y + C₃))⁻¹) := by
        ext y
        ring
      rw [heq]
      refine (hinv.const_mul 2).congr_deriv ?_
      field_simp [hA₁_ne, hx_ne]
    refine ((Real.hasDerivAt_sqrt hu_ne).comp x hu).congr_deriv ?_
    have hr_ne : r x ≠ 0 := ne_of_gt (hr_pos x hx_mem)
    have hsq := hr_sq x hx_mem
    dsimp only [hx]
    have hmul : (1 / (2 * r x) * (-2 / (A₁ * (x + C₃) ^ 2))) * (2 * r x * (x + C₃)) =
        (-r x / (2 * (x + C₃))) * (2 * r x * (x + C₃)) := by
      have h1 : (1 / (2 * r x) * (-2 / (A₁ * (x + C₃) ^ 2))) * (2 * r x * (x + C₃)) =
          -(2 / (A₁ * (x + C₃))) := by
        field_simp [hA₁_ne, hx_ne, hr_ne]
      have h2 : (-r x / (2 * (x + C₃))) * (2 * r x * (x + C₃)) = -(r x ^ 2) := by
        field_simp [hx_ne]
      rw [h1, h2, hsq]
    exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hr_ne) hx_ne) hmul
  have hrxx : ∀ x ∈ I_x, HasDerivAt hx (hxx x) x := by
    intro x hx_mem
    have hx_ne : x + C₃ ≠ 0 := ne_of_gt hx_mem
    have hnum : HasDerivAt (fun y ↦ -r y) (-hx x) x := (hrx x hx_mem).neg
    have hden : HasDerivAt (fun y ↦ 2 * (y + C₃)) 2 x := by
      simpa using ((hasDerivAt_id x).add_const C₃).const_mul 2
    refine (hnum.div hden (mul_ne_zero two_ne_zero hx_ne)).congr_deriv ?_
    dsimp only [hx, hxx]
    field_simp [hx_ne]
    ring
  have hI₀ : ∀ x ∈ I_x, HasDerivAt I₀ ((r x * 1) ^ (-2 : ℤ)) x := by
    intro x hx_mem
    have hx_ne : x + C₃ ≠ 0 := ne_of_gt hx_mem
    have hd : HasDerivAt I₀ ((1 / 4 : ℝ) * A₁ * ((2 : ℕ) * (x + C₃) ^ 1 * 1)) x :=
      (((hasDerivAt_id x).add_const C₃).pow 2).const_mul ((1 / 4 : ℝ) * A₁)
    refine hd.congr_deriv ?_
    rw [mul_one, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, mul_one,
      hr_sq x hx_mem]
    push_cast
    field_simp [hA₁_ne, hx_ne]
    norm_num
  have heq34 : ∀ x ∈ I_x, A₁ * I₀ x + 0 - (r x)⁻¹ * (r x * 1) ^ (-3 : ℤ) = 0 := by
    intro x hx_mem
    have hx_ne : x + C₃ ≠ 0 := ne_of_gt hx_mem
    have hr_ne : r x ≠ 0 := ne_of_gt (hr_pos x hx_mem)
    rw [mul_one, show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    have h4 : (r x)⁻¹ * ((r x ^ 3)⁻¹) = (r x ^ 2)⁻¹ ^ 2 := by
      field_simp [hr_ne]
    rw [h4, hr_sq x hx_mem]
    dsimp only [I₀]
    field_simp [hA₁_ne, hx_ne]
    ring
  have heq35 : ∀ x ∈ I_x,
      -B₁ * I₀ x - B₂ + (r x)⁻¹ * (hxx x + r x *
        (B₂ + (B₁ / A₁) * (r x) ^ (-4 : ℤ) - (3 / 16 : ℝ) * A₁ ^ 2 * (r x) ^ 4)) = 0 := by
    intro x hx_mem
    have hx_ne : x + C₃ ≠ 0 := ne_of_gt hx_mem
    have hr_ne : r x ≠ 0 := ne_of_gt (hr_pos x hx_mem)
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    have h4 : (r x) ^ 4 = (r x ^ 2) ^ 2 := by ring
    have hdiv : (r x)⁻¹ * (hxx x + r x *
        (B₂ + (B₁ / A₁) * ((r x ^ 2) ^ 2)⁻¹ - (3 / 16 : ℝ) * A₁ ^ 2 * (r x ^ 2) ^ 2)) =
        3 / (4 * (x + C₃) ^ 2) + B₂ + (B₁ / A₁) * ((r x ^ 2) ^ 2)⁻¹ -
          (3 / 16 : ℝ) * A₁ ^ 2 * (r x ^ 2) ^ 2 := by
      dsimp only [hxx]
      field_simp [hr_ne, hx_ne]
      ring
    rw [h4, hdiv, hr_sq x hx_mem]
    dsimp only [I₀]
    field_simp [hA₁_ne, hx_ne]
    ring
  have hred := splitting_reduction
    (f := fun _ ↦ 1)
    (g := fun ρ ↦ B₂ + (B₁ / A₁) * ρ ^ (-4 : ℤ) - (3 / 16 : ℝ) * A₁ ^ 2 * ρ ^ 4)
    (r := r) (I₀ := I₀) (A₂ := 0) hIx hr_pos
    (fun x hx_mem ↦ by rw [mul_one]; exact ne_of_gt (hr_pos x hx_mem))
    (fun x hx_mem ↦ by simpa only [mul_one] using hrx x hx_mem)
    hrxx hI₀ ha
    (fun t ht ↦ by simpa only [neg_zero, zero_mul, zero_add] using hb t ht)
    heq34 heq35
  have hφ_eq : (fun x t ↦ a t * I₀ x + b t) =
      (fun x t ↦ (1 / 4 : ℝ) * A₁ * a t * (x + C₃) ^ 2 + b t) := by
    ext x t
    dsimp only [I₀]
    ring
  rwa [hφ_eq] at hred

/-- Elementary time coefficients `(a, b)` solving `\eqref{eq33}` when `A_1 = 0` and `B_1 \ne 0`
(`Subcase 2.2`, line 717). -/
theorem splitting_time_coeffs_subcase22_ne_zero {A₂ B₁ B₂ C₁ C₂ : ℝ} (hB₁ : B₁ ≠ 0) (t : ℝ) :
    let a : ℝ → ℝ := fun s ↦ B₁ * s + C₁
    let b : ℝ → ℝ := fun s ↦ -(A₂ / (3 * B₁)) * (B₁ * s + C₁) ^ 3 + B₂ * s + C₂
    HasDerivAt a (-0 * a t ^ 2 + B₁) t ∧ HasDerivAt b (-A₂ * a t ^ 2 + B₂) t := by
  dsimp only
  have ha : HasDerivAt (fun s ↦ B₁ * s + C₁) B₁ t := by
    simpa using ((hasDerivAt_id t).const_mul B₁).add_const C₁
  have hcube : HasDerivAt (fun s ↦ (B₁ * s + C₁) ^ 3)
      ((3 : ℕ) * (B₁ * t + C₁) ^ 2 * B₁) t := ha.pow 3
  have hlin : HasDerivAt (fun s ↦ B₂ * s) B₂ t := by
    simpa using (hasDerivAt_id t).const_mul B₂
  refine ⟨ha.congr_deriv (by ring), ?_⟩
  refine (((hcube.const_mul (-(A₂ / (3 * B₁)))).add hlin).add_const C₂).congr_deriv ?_
  push_cast
  field_simp [hB₁]

/-- Elementary time coefficients `(a, b)` solving `\eqref{eq33}` when `A_1 = 0` and `B_1 = 0`
(`Subcase 2.2`, degenerate linear-in-`t` branch). -/
theorem splitting_time_coeffs_subcase22_zero (A₂ B₂ C₁ C₂ t : ℝ) :
    let a : ℝ → ℝ := fun _ ↦ C₁
    let b : ℝ → ℝ := fun s ↦ (B₂ - A₂ * C₁ ^ 2) * s + C₂
    HasDerivAt a (-0 * a t ^ 2 + 0) t ∧ HasDerivAt b (-A₂ * a t ^ 2 + B₂) t := by
  dsimp only
  refine ⟨(hasDerivAt_const t C₁).congr_deriv (by ring), ?_⟩
  have hb : HasDerivAt (fun s ↦ (B₂ - A₂ * C₁ ^ 2) * s + C₂) (B₂ - A₂ * C₁ ^ 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (B₂ - A₂ * C₁ ^ 2)).add_const C₂
  exact hb.congr_deriv (by ring)

/-- Parametric solution of `\eqref{eq34}`--`\eqref{eq35}` in Subcase 2.2 (`A_1 = 0`,
`\eqref{eq40**}`, lines 699--720): for any twice-differentiable `h(x) \ne 0` and primitive
`J(x)` with `J'(x) = h(x)^{-2}`, setting `r(x) = A_2^{-1} h(x)^{-3}`, `f(r(x)) = A_2 h(x)^4`,
and `g(r(x)) = B_1 J(x) + B_2 - A_2 h(x)^3 h''(x)` (`A_2 \ne 0`) solves `\eqref{eq34}` and
`\eqref{eq35}` with `A_1 = 0`, and yields exact solutions of `\eqref{eq01}` together with
elementary time-coefficient formulas. -/
theorem splitting_parametric_solution_zero {I_x I_t : Set ℝ} (hIx : IsOpen I_x)
    {f g r h hx hxx J a b : ℝ → ℝ} {B₁ A₂ B₂ : ℝ}
    (hA₂ : A₂ ≠ 0)
    (hh_ne : ∀ x ∈ I_x, h x ≠ 0)
    (hr_pos : ∀ x ∈ I_x, 0 < r x)
    (hr_eq : ∀ x ∈ I_x, r x = A₂⁻¹ * (h x) ^ (-3 : ℤ))
    (hf_eq : ∀ x ∈ I_x, f (r x) = A₂ * (h x) ^ (4 : ℤ))
    (hg_eq : ∀ x ∈ I_x, g (r x) = B₁ * J x + B₂ - A₂ * (h x) ^ 3 * hxx x)
    (hhx : ∀ x ∈ I_x, HasDerivAt h (hx x) x)
    (hhxx : ∀ x ∈ I_x, HasDerivAt hx (hxx x) x)
    (hJ : ∀ x ∈ I_x, HasDerivAt J ((h x) ^ (-2 : ℤ)) x)
    (ha : ∀ t ∈ I_t, HasDerivAt a B₁ t)
    (hb : ∀ t ∈ I_t, HasDerivAt b (-A₂ * a t ^ 2 + B₂) t) :
    (∀ x ∈ I_x, r x * f (r x) = h x) ∧
    (∀ x ∈ I_x, 0 * J x + A₂ - (r x)⁻¹ * (h x) ^ (-3 : ℤ) = 0) ∧
    (∀ x ∈ I_x, -B₁ * J x - B₂ + (r x)⁻¹ * (hxx x + r x * g (r x)) = 0) ∧
    IsGNLSESolutionOn (I_x ×ˢ I_t) f g
      (polarWave (fun x _ ↦ r x) (fun x t ↦ a t * J x + b t)) := by
  have hrf : ∀ x ∈ I_x, r x * f (r x) = h x := by
    intro x hx_mem
    rw [hf_eq x hx_mem, hr_eq x hx_mem,
      show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    have hh_x := hh_ne x hx_mem
    field_simp [hA₂, hh_x]
  have h34 : ∀ x ∈ I_x, 0 * J x + A₂ - (r x)⁻¹ * (h x) ^ (-3 : ℤ) = 0 := by
    intro x hx_mem
    rw [hr_eq x hx_mem, show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    have hh_x := hh_ne x hx_mem
    field_simp [hA₂, hh_x]
    ring
  have h35 : ∀ x ∈ I_x, -B₁ * J x - B₂ + (r x)⁻¹ * (hxx x + r x * g (r x)) = 0 := by
    intro x hx_mem
    rw [hg_eq x hx_mem, hr_eq x hx_mem,
      show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    have hh_x := hh_ne x hx_mem
    field_simp [hA₂, hh_x]
    ring
  have hnhds : ∀ x ∈ I_x, ∀ᶠ y in nhds x, y ∈ I_x := fun x hx_mem ↦ hIx.eventually_mem hx_mem
  refine ⟨hrf, h34, h35, ?_⟩
  refine splitting_reduction (A₁ := 0) hIx hr_pos
    (fun x hx_mem ↦ by rw [hrf x hx_mem]; exact hh_ne x hx_mem)
    (fun x hx_mem ↦ (hhx x hx_mem).congr_of_eventuallyEq
      ((hnhds x hx_mem).mono fun y hy ↦ hrf y hy))
    hhxx
    (fun x hx_mem ↦ by rw [hrf x hx_mem]; exact hJ x hx_mem)
    (fun t ht ↦ by simpa only [neg_zero, zero_mul, zero_add] using ha t ht)
    hb
    (fun x hx_mem ↦ by rw [hrf x hx_mem]; exact h34 x hx_mem)
    h35

/-- Generalized separable solutions with purely time-dependent amplitude `r = r(t)` and
quadratic spatial phase `\varphi(x, t) = a(t) x^2 + b(t) x + c(t)` (`Section 3.3`,
`\eqref{eq09}`--`\eqref{eq10}`, lines 721--740): if `r(t) > 0` and `(a, b, c, r)` solves the
4-ODE system `\eqref{eq10}` on `I_t`, then `u(x, t) = r(t) e^{i \varphi(x, t)}` solves
`\eqref{eq01}` on `\mathbb{R} \times I_t`. -/
theorem time_amplitude_ode_system {I_t : Set ℝ} {f g r a b c : ℝ → ℝ}
    (hr_pos : ∀ t ∈ I_t, 0 < r t)
    (ha : ∀ t ∈ I_t, HasDerivAt a (-4 * a t ^ 2 * f (r t)) t)
    (hb : ∀ t ∈ I_t, HasDerivAt b (-4 * a t * b t * f (r t)) t)
    (hc : ∀ t ∈ I_t, HasDerivAt c (-b t ^ 2 * f (r t) + g (r t)) t)
    (hr : ∀ t ∈ I_t, HasDerivAt r (-2 * a t * r t * f (r t)) t) :
    IsGNLSESolutionOn (Set.univ ×ˢ I_t) f g
      (polarWave (fun _ t ↦ r t) (fun x t ↦ a t * x ^ 2 + b t * x + c t)) := by
  let r₂ : ℝ → ℝ → ℝ := fun _ t ↦ r t
  let φ : ℝ → ℝ → ℝ := fun x t ↦ a t * x ^ 2 + b t * x + c t
  let h₂ : ℝ → ℝ → ℝ := fun _ t ↦ r t * f (r t)
  let rt : ℝ → ℝ → ℝ := fun _ t ↦ -2 * a t * r t * f (r t)
  let φt : ℝ → ℝ → ℝ := fun x t ↦
    (-4 * a t ^ 2 * f (r t)) * x ^ 2 + (-4 * a t * b t * f (r t)) * x +
      (-b t ^ 2 * f (r t) + g (r t))
  let φx : ℝ → ℝ → ℝ := fun x t ↦ 2 * a t * x + b t
  let φxx : ℝ → ℝ → ℝ := fun _ t ↦ 2 * a t
  have hφt : ∀ x, ∀ t ∈ I_t, HasDerivAt (fun s ↦ φ x s) (φt x t) t := by
    intro x t ht
    exact (((ha t ht).mul_const (x ^ 2)).add ((hb t ht).mul_const x)).add (hc t ht)
  have hφx : ∀ x t, HasDerivAt (fun y ↦ φ y t) (φx x t) x := by
    intro x t
    have h1 : HasDerivAt (fun y ↦ a t * y ^ 2) (a t * ((2 : ℕ) * x ^ 1 * 1)) x :=
      ((hasDerivAt_id x).pow 2).const_mul (a t)
    have h2 : HasDerivAt (fun y ↦ b t * y) (b t * 1) x := (hasDerivAt_id x).const_mul (b t)
    refine ((h1.add h2).add_const (c t)).congr_deriv ?_
    push_cast
    ring
  have hφxx : ∀ x t, HasDerivAt (fun y ↦ φx y t) (φxx x t) x := by
    intro x t
    simpa [φx, φxx] using ((hasDerivAt_id x).const_mul (2 * a t)).add_const (b t)
  have h1 : ∀ x, ∀ t ∈ I_t,
      HasDerivAt (fun y ↦ nlsDispersion f (polarWave r₂ φ) y t)
        ((((0 : ℝ) : ℂ) + Complex.I * (h₂ x t : ℂ) * (φx x t : ℂ)) *
          Complex.exp ((φ x t : ℂ) * Complex.I)) x := by
    intro x t ht
    exact nlsDispersion_polarWave_hasDerivAt_x (h := h₂) (hx := fun _ _ ↦ 0)
      (Filter.Eventually.of_forall fun _ ↦ le_of_lt (hr_pos t ht))
      (Filter.Eventually.of_forall fun _ ↦ rfl)
      (hasDerivAt_const x (r t * f (r t))) (hφx x t)
  have h2 : ∀ x, ∀ t ∈ I_t,
      HasDerivAt (fun y ↦ deriv (fun z ↦ nlsDispersion f (polarWave r₂ φ) z t) y)
        (((((0 : ℝ) - h₂ x t * (φx x t) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * (0 : ℝ) * φx x t + h₂ x t * φxx x t : ℝ) : ℂ)) *
          Complex.exp ((φ x t : ℂ) * Complex.I)) x := by
    intro x t ht
    exact nlsDispersion_polarWave_hasSecondDerivAt_x
      (h := h₂) (hx := fun _ _ ↦ 0) (hxx := fun _ _ ↦ 0)
      (Filter.Eventually.of_forall fun y ↦ h1 y t ht)
      (hasDerivAt_const x (r t * f (r t))) (hasDerivAt_const x (0 : ℝ)) (hφx x t) (hφxx x t)
  refine isGNLSESolutionOn_of_hasDerivAt
    (ut := fun x t ↦ (((rt x t : ℂ) + Complex.I * (r₂ x t : ℂ) * (φt x t : ℂ)) *
      Complex.exp ((φ x t : ℂ) * Complex.I)))
    (wx := fun x t ↦ ((((0 : ℝ) : ℂ) + Complex.I * (h₂ x t : ℂ) * (φx x t : ℂ)) *
      Complex.exp ((φ x t : ℂ) * Complex.I)))
    (wxx := fun x t ↦ (((((0 : ℝ) - h₂ x t * (φx x t) ^ 2 : ℝ) : ℂ) +
      Complex.I * ((2 * (0 : ℝ) * φx x t + h₂ x t * φxx x t : ℝ) : ℂ)) *
      Complex.exp ((φ x t : ℂ) * Complex.I)))
    (fun p hp ↦ polarWave_hasDerivAt_t (r := r₂) (φ := φ) (rt := rt) (φt := φt)
      (hr p.2 hp.2) (hφt p.1 p.2 hp.2))
    (fun p hp ↦ Filter.Eventually.of_forall fun y ↦ h1 y p.2 hp.2)
    (fun p hp ↦ (h2 p.1 p.2 hp.2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (h1 y p.2 hp.2).deriv.symm)) ?_
  intro p hp
  have ht := hp.2
  have hre : -r p.2 * φt p.1 p.2 + (0 : ℝ) - h₂ p.1 p.2 * (φx p.1 p.2) ^ 2 +
      r p.2 * g (r p.2) = 0 := by
    dsimp only [φt, h₂, φx]
    ring
  have him : rt p.1 p.2 + 2 * (0 : ℝ) * φx p.1 p.2 + h₂ p.1 p.2 * φxx p.1 p.2 = 0 := by
    dsimp only [rt, h₂, φxx]
    ring
  rw [polarWave_norm (le_of_lt (hr_pos p.2 ht)), polarWave_apply]
  set E := Complex.exp ((φ p.1 p.2 : ℂ) * Complex.I)
  have hcomb : Complex.I * (((rt p.1 p.2 : ℂ) + Complex.I * (r p.2 : ℂ) * (φt p.1 p.2 : ℂ)) * E) +
      (((((0 : ℝ) - h₂ p.1 p.2 * (φx p.1 p.2) ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * (0 : ℝ) * φx p.1 p.2 + h₂ p.1 p.2 * φxx p.1 p.2 : ℝ) : ℂ)) * E) +
      (g (r p.2) : ℂ) * ((r p.2 : ℂ) * E) =
      (((-r p.2 * φt p.1 p.2 + (0 : ℝ) - h₂ p.1 p.2 * (φx p.1 p.2) ^ 2 +
          r p.2 * g (r p.2) : ℝ) : ℂ) +
        Complex.I * ((rt p.1 p.2 + 2 * (0 : ℝ) * φx p.1 p.2 +
          h₂ p.1 p.2 * φxx p.1 p.2 : ℝ) : ℂ)) * E := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  dsimp only [r₂]
  rw [hcomb, hre, him]
  simp

/-- First integrals `a(t) = C_1 r(t)^2` and `b(t) = C_2 r(t)^2` of the 4-ODE system
`\eqref{eq10}` (`Section 3.3`, `\eqref{eq10*}`, lines 742--747): if `r'(t) = -2 a(t) r(t) f(r(t))`,
then `a(t)` and `b(t)` satisfy the first two equations of `\eqref{eq10}`. -/
theorem time_amplitude_first_integrals {f r a b : ℝ → ℝ} {C₁ C₂ t : ℝ}
    (ha_eq : ∀ s, a s = C₁ * r s ^ 2)
    (hb_eq : ∀ s, b s = C₂ * r s ^ 2)
    (hr : HasDerivAt r (-2 * a t * r t * f (r t)) t) :
    HasDerivAt a (-4 * a t ^ 2 * f (r t)) t ∧ HasDerivAt b (-4 * a t * b t * f (r t)) t := by
  have hr2 : HasDerivAt (fun s ↦ r s ^ 2) ((2 : ℕ) * r t ^ 1 * (-2 * a t * r t * f (r t))) t :=
    hr.pow 2
  have ha_fn : a = fun s ↦ C₁ * r s ^ 2 := funext ha_eq
  have hb_fn : b = fun s ↦ C₂ * r s ^ 2 := funext hb_eq
  refine ⟨?_, ?_⟩
  · rw [ha_fn]
    refine (hr2.const_mul C₁).congr_deriv ?_
    dsimp only
    rw [ha_eq t]
    push_cast
    ring
  · rw [hb_fn]
    refine (hr2.const_mul C₂).congr_deriv ?_
    dsimp only
    push_cast
    ring

private theorem hasDerivAt_of_implicit_quadrature {I_t : Set ℝ} (hIt : IsOpen I_t)
    {f r F_r : ℝ → ℝ} {C₁ C₃ : ℝ}
    (hr_pos : ∀ t ∈ I_t, 0 < r t)
    (hf_ne : ∀ t ∈ I_t, f (r t) ≠ 0)
    (hr_diff : ∀ t ∈ I_t, DifferentiableAt ℝ r t)
    (hFr : ∀ t ∈ I_t, HasDerivAt F_r ((r t ^ 3 * f (r t))⁻¹) (r t))
    (himpl : ∀ t ∈ I_t, F_r (r t) = -2 * C₁ * t - C₃) :
    ∀ t ∈ I_t, HasDerivAt r (-2 * (C₁ * r t ^ 2) * r t * f (r t)) t := by
  intro t ht
  have hd_comp : HasDerivAt (fun s ↦ F_r (r s)) ((r t ^ 3 * f (r t))⁻¹ * deriv r t) t :=
    (hFr t ht).comp t (hr_diff t ht).hasDerivAt
  have hev : (fun s ↦ F_r (r s)) =ᶠ[nhds t] (fun s ↦ -2 * C₁ * s - C₃) :=
    (hIt.eventually_mem ht).mono fun s hs ↦ himpl s hs
  have hd_lin : HasDerivAt (fun s ↦ -2 * C₁ * s - C₃) (-2 * C₁) t := by
    simpa using ((hasDerivAt_id t).const_mul (-2 * C₁)).sub_const C₃
  have huniq : (r t ^ 3 * f (r t))⁻¹ * deriv r t = -2 * C₁ :=
    (hd_comp.congr_of_eventuallyEq hev.symm).unique hd_lin
  have hr_ne : r t ≠ 0 := ne_of_gt (hr_pos t ht)
  have hf_t := hf_ne t ht
  have hden_ne : r t ^ 3 * f (r t) ≠ 0 := mul_ne_zero (pow_ne_zero 3 hr_ne) hf_t
  have hderiv : deriv r t = -2 * (C₁ * r t ^ 2) * r t * f (r t) := by
    calc
      deriv r t = (r t ^ 3 * f (r t)) * ((r t ^ 3 * f (r t))⁻¹ * deriv r t) := by
        field_simp [hr_ne, hf_t]
      _ = (r t ^ 3 * f (r t)) * (-2 * C₁) := by rw [huniq]
      _ = -2 * (C₁ * r t ^ 2) * r t * f (r t) := by ring
  exact hderiv ▸ (hr_diff t ht).hasDerivAt

/-- Quadrature solution for time-dependent amplitude `r = r(t)` (`Section 3.3`, `\eqref{eq11}`
and `\eqref{eq12}`, lines 748--759): if `r(t) > 0` is differentiable on an open time interval
`I_t` and satisfies the implicit quadrature relation `F_r(r(t)) = -2 C_1 t - C_3` where
`F_r'(\rho) = (\rho^3 f(\rho))^{-1}` (`f(r(t)) \ne 0`), and `J_1, J_2` are primitives of
`r^4 f(r)` and `g(r)` on `I_t`, then
`u(x, t) = r(t) \exp(i (C_1 r(t)^2 x^2 + C_2 r(t)^2 x - C_2^2 J_1(t) + J_2(t) + C_4))`
solves `\eqref{eq01}` on `\mathbb{R} \times I_t`. -/
theorem time_amplitude_quadrature_solution {I_t : Set ℝ} (hIt : IsOpen I_t)
    {f g r F_r J₁ J₂ : ℝ → ℝ} {C₁ C₂ C₃ C₄ : ℝ}
    (hr_pos : ∀ t ∈ I_t, 0 < r t)
    (hf_ne : ∀ t ∈ I_t, f (r t) ≠ 0)
    (hr_diff : ∀ t ∈ I_t, DifferentiableAt ℝ r t)
    (hFr : ∀ t ∈ I_t, HasDerivAt F_r ((r t ^ 3 * f (r t))⁻¹) (r t))
    (himpl : ∀ t ∈ I_t, F_r (r t) = -2 * C₁ * t - C₃)
    (hJ₁ : ∀ t ∈ I_t, HasDerivAt J₁ (r t ^ 4 * f (r t)) t)
    (hJ₂ : ∀ t ∈ I_t, HasDerivAt J₂ (g (r t)) t) :
    IsGNLSESolutionOn (Set.univ ×ˢ I_t) f g
      (polarWave (fun _ t ↦ r t)
        (fun x t ↦ C₁ * r t ^ 2 * x ^ 2 + C₂ * r t ^ 2 * x + (-C₂ ^ 2 * J₁ t + J₂ t + C₄))) := by
  let a : ℝ → ℝ := fun t ↦ C₁ * r t ^ 2
  let b : ℝ → ℝ := fun t ↦ C₂ * r t ^ 2
  let c : ℝ → ℝ := fun t ↦ -C₂ ^ 2 * J₁ t + J₂ t + C₄
  have hr : ∀ t ∈ I_t, HasDerivAt r (-2 * a t * r t * f (r t)) t :=
    hasDerivAt_of_implicit_quadrature hIt hr_pos hf_ne hr_diff hFr himpl
  have hab : ∀ t ∈ I_t,
      HasDerivAt a (-4 * a t ^ 2 * f (r t)) t ∧ HasDerivAt b (-4 * a t * b t * f (r t)) t :=
    fun t ht ↦ time_amplitude_first_integrals (fun _ ↦ rfl) (fun _ ↦ rfl) (hr t ht)
  have hc : ∀ t ∈ I_t, HasDerivAt c (-b t ^ 2 * f (r t) + g (r t)) t := by
    intro t ht
    refine ((((hJ₁ t ht).const_mul (-C₂ ^ 2)).add (hJ₂ t ht)).add_const C₄).congr_deriv ?_
    dsimp only [b]
    ring
  exact time_amplitude_ode_system hr_pos (fun t ht ↦ (hab t ht).1) (fun t ht ↦ (hab t ht).2) hc hr

/-- Specialized spatially shifted time-dependent amplitude solution (`Section 3.3`,
`\eqref{eq12*}`, lines 760--770): setting `C_2 = 0` and shifting `x \mapsto x + A` gives
`u(x, t) = r(t) \exp(i (C_1 r(t)^2 (x + A)^2 + J_2(t) + C_4))` solving `\eqref{eq01}` on
`\mathbb{R} \times I_t`. -/
theorem time_amplitude_specialized_solution {I_t : Set ℝ} (hIt : IsOpen I_t)
    {f g r F_r J₂ : ℝ → ℝ} {C₁ C₃ C₄ A : ℝ}
    (hr_pos : ∀ t ∈ I_t, 0 < r t)
    (hf_ne : ∀ t ∈ I_t, f (r t) ≠ 0)
    (hr_diff : ∀ t ∈ I_t, DifferentiableAt ℝ r t)
    (hFr : ∀ t ∈ I_t, HasDerivAt F_r ((r t ^ 3 * f (r t))⁻¹) (r t))
    (himpl : ∀ t ∈ I_t, F_r (r t) = -2 * C₁ * t - C₃)
    (hJ₂ : ∀ t ∈ I_t, HasDerivAt J₂ (g (r t)) t) :
    IsGNLSESolutionOn (Set.univ ×ˢ I_t) f g
      (polarWave (fun _ t ↦ r t) (fun x t ↦ C₁ * r t ^ 2 * (x + A) ^ 2 + J₂ t + C₄)) := by
  let a : ℝ → ℝ := fun t ↦ C₁ * r t ^ 2
  let b : ℝ → ℝ := fun t ↦ 2 * A * C₁ * r t ^ 2
  let c : ℝ → ℝ := fun t ↦ A ^ 2 * C₁ * r t ^ 2 + J₂ t + C₄
  have hr : ∀ t ∈ I_t, HasDerivAt r (-2 * a t * r t * f (r t)) t :=
    hasDerivAt_of_implicit_quadrature hIt hr_pos hf_ne hr_diff hFr himpl
  have hab : ∀ t ∈ I_t,
      HasDerivAt a (-4 * a t ^ 2 * f (r t)) t ∧ HasDerivAt b (-4 * a t * b t * f (r t)) t :=
    fun t ht ↦ time_amplitude_first_integrals (fun _ ↦ rfl) (fun _ ↦ rfl) (hr t ht)
  have hc : ∀ t ∈ I_t, HasDerivAt c (-b t ^ 2 * f (r t) + g (r t)) t := by
    intro t ht
    have hr2 : HasDerivAt (fun s ↦ r s ^ 2)
        ((2 : ℕ) * r t ^ 1 * (-2 * a t * r t * f (r t))) t := (hr t ht).pow 2
    refine (((hr2.const_mul (A ^ 2 * C₁)).add (hJ₂ t ht)).add_const C₄).congr_deriv ?_
    dsimp only [a, b]
    push_cast
    ring
  have hsol := time_amplitude_ode_system hr_pos
    (fun t ht ↦ (hab t ht).1) (fun t ht ↦ (hab t ht).2) hc hr
  have hφ_eq : (fun x t ↦ a t * x ^ 2 + b t * x + c t) =
      (fun x t ↦ C₁ * r t ^ 2 * (x + A) ^ 2 + J₂ t + C₄) := by
    ext x t
    dsimp only [a, b, c]
    ring
  rwa [hφ_eq] at hsol

/-- Power-law dispersion closed-form solution of Example 6 (`Section 3.3`, lines 772--777):
for `f(\rho) = a \rho^k` with `k + 2 \ne 0` and `a (k + 2) (2 C_1 t + C_3) > 0` on `I_t`, setting
`r(t) = [a (k + 2) (2 C_1 t + C_3)]^{-1/(k + 2)}` yields an exact solution
`u(x, t) = r(t) \exp(i (C_1 r(t)^2 (x + A)^2 + J_2(t) + C_4))` of `\eqref{eq01}` whenever
`J_2'(t) = g(r(t))`. -/
theorem time_amplitude_power_dispersion_solution {I_t : Set ℝ} {g J₂ : ℝ → ℝ}
    {a k C₁ C₃ C₄ A : ℝ}
    (hk : k + 2 ≠ 0)
    (hu_pos : ∀ t ∈ I_t, 0 < a * (k + 2) * (2 * C₁ * t + C₃))
    (hJ₂ : ∀ t ∈ I_t,
      HasDerivAt J₂ (g ((a * (k + 2) * (2 * C₁ * t + C₃)) ^ (-(1 / (k + 2))))) t) :
    let r : ℝ → ℝ := fun t ↦ (a * (k + 2) * (2 * C₁ * t + C₃)) ^ (-(1 / (k + 2)))
    IsGNLSESolutionOn (Set.univ ×ˢ I_t) (fun ρ ↦ a * ρ ^ k) g
      (polarWave (fun _ t ↦ r t) (fun x t ↦ C₁ * r t ^ 2 * (x + A) ^ 2 + J₂ t + C₄)) := by
  dsimp only
  let p : ℝ := -(1 / (k + 2))
  let u : ℝ → ℝ := fun t ↦ a * (k + 2) * (2 * C₁ * t + C₃)
  let r : ℝ → ℝ := fun t ↦ (u t) ^ p
  let f : ℝ → ℝ := fun ρ ↦ a * ρ ^ k
  let a_c : ℝ → ℝ := fun t ↦ C₁ * r t ^ 2
  let b_c : ℝ → ℝ := fun t ↦ 2 * A * C₁ * r t ^ 2
  let c_c : ℝ → ℝ := fun t ↦ A ^ 2 * C₁ * r t ^ 2 + J₂ t + C₄
  have hr_pos : ∀ t ∈ I_t, 0 < r t := fun t ht ↦ Real.rpow_pos_of_pos (hu_pos t ht) p
  have hr : ∀ t ∈ I_t, HasDerivAt r (-2 * a_c t * r t * f (r t)) t := by
    intro t ht
    have hu_t : 0 < u t := hu_pos t ht
    have hu_deriv : HasDerivAt u (a * (k + 2) * (2 * C₁)) t := by
      have hlin : HasDerivAt (fun s ↦ 2 * C₁ * s + C₃) (2 * C₁) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * C₁)).add_const C₃
      exact hlin.const_mul (a * (k + 2))
    have hr_deriv : HasDerivAt r (p * (u t) ^ (p - 1) * (a * (k + 2) * (2 * C₁))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu_t))).comp t hu_deriv
    refine hr_deriv.congr_deriv ?_
    have hpow_eq : (r t) ^ 2 * r t * (r t) ^ k = (u t) ^ (p - 1) := by
      have h3 : (r t) ^ 2 * r t = (r t) ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = (2 : ℝ) + 1 by norm_num, Real.rpow_add (hr_pos t ht),
          Real.rpow_two, Real.rpow_one]
      rw [h3, ← Real.rpow_add (hr_pos t ht)]
      dsimp only [r]
      rw [← Real.rpow_mul (le_of_lt hu_t)]
      congr 1
      dsimp only [p]
      field_simp [hk]
      ring
    calc
      p * (u t) ^ (p - 1) * (a * (k + 2) * (2 * C₁))
        = -2 * C₁ * a * (u t) ^ (p - 1) := by
          dsimp only [p]
          field_simp [hk]
      _ = -2 * C₁ * a * ((r t) ^ 2 * r t * (r t) ^ k) := by rw [hpow_eq]
      _ = -2 * a_c t * r t * f (r t) := by
          dsimp only [a_c, f]
          ring
  have hab : ∀ t ∈ I_t,
      HasDerivAt a_c (-4 * a_c t ^ 2 * f (r t)) t ∧
      HasDerivAt b_c (-4 * a_c t * b_c t * f (r t)) t :=
    fun t ht ↦ time_amplitude_first_integrals (fun _ ↦ rfl) (fun _ ↦ rfl) (hr t ht)
  have hc : ∀ t ∈ I_t, HasDerivAt c_c (-b_c t ^ 2 * f (r t) + g (r t)) t := by
    intro t ht
    have hr2 : HasDerivAt (fun s ↦ r s ^ 2)
        ((2 : ℕ) * r t ^ 1 * (-2 * a_c t * r t * f (r t))) t := (hr t ht).pow 2
    refine (((hr2.const_mul (A ^ 2 * C₁)).add (hJ₂ t ht)).add_const C₄).congr_deriv ?_
    dsimp only [a_c, b_c]
    push_cast
    ring
  have hsol := time_amplitude_ode_system hr_pos
    (fun t ht ↦ (hab t ht).1) (fun t ht ↦ (hab t ht).2) hc hr
  have hφ_eq : (fun x t ↦ a_c t * x ^ 2 + b_c t * x + c_c t) =
      (fun x t ↦ C₁ * r t ^ 2 * (x + A) ^ 2 + J₂ t + C₄) := by
    ext x t
    dsimp only [a_c, b_c, c_c]
    ring
  rwa [hφ_eq] at hsol

end

end Papers.arxiv_2411_13713
