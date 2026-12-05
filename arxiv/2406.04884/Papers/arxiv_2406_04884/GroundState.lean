module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedetta Bertoli, Benjamin D. Goddard,
   Grigorios A. Pavliotis, "Stability of stationary states for mean field models with
   multichromatic interaction potentials", arXiv:2406.04884 (v1),
   https://arxiv.org/abs/2406.04884v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04884.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Ground-State Transformation and Rayleigh–Schrödinger Projections

Formalization of Section 4 (introduction) of Bertoli–Goddard–Pavliotis:
the ground-state transformation mapping the rescaled linearized Fokker–Planck operator to a
symmetric non-positive Schrödinger operator `H f = f'' - Φ f`, together with the general
first- and second-order Rayleigh–Schrödinger projection identities.

## Main declarations

- `groundState_transformation_exp`, `groundState_transformation`
- `schrodingerOp_groundState_eq_zero`
- `integral_mul_deriv_eq_neg_periodic`, `l2Inner_iteratedDeriv_two_symm`,
  `l2Inner_schrodingerOp_symm`
- `l2Inner_schrodingerOp_groundState_eq`, `l2Inner_schrodingerOp_groundState_nonpos`,
  `eigenvalue_nonpos_of_schrodingerOp_groundState`
- `perturbation_order_one_proj`, `perturbation_order_two_proj`

## Source correspondence

- `main.tex` (`arXiv:2406.04884v1`):
  Section 4 (Eq. `(e:McK_Vl)`, ground-state transformation lines 727–770, and Rayleigh–Schrödinger
  perturbation setup lines 790–825).
-/

@[expose] public section

namespace Papers.arxiv_2406_04884

open Real MeasureTheory

/-! ### Ground-state transformation to a Schrödinger operator -/

/-- If `f` is `C²`, then `deriv f` is `C¹`. -/
theorem contDiff_one_deriv_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have h2 : ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) f := by
    convert hf using 1
    norm_num
  exact (contDiff_succ_iff_deriv.mp h2).2.2

/-- Exponential form of the ground-state transformation:
`exp(β U / 2) * (β L)(exp(-β U / 2) f) = f'' - ((β²/4)(U')² - (β/2) U'') f`. -/
theorem groundState_transformation_exp (β : ℝ) {U f : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    Real.exp (β * U x / 2) *
        rescaledFokkerPlanckOp β U (fun y ↦ Real.exp (-β * U y / 2) * f y) x =
      schrodingerOp (groundStatePotential β U) f x := by
  set E : ℝ → ℝ := fun y ↦ Real.exp (-β * U y / 2)
  have hU1 : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hU'1 : Differentiable ℝ (deriv U) :=
    (contDiff_one_deriv_two hU).differentiable one_ne_zero
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'1 : Differentiable ℝ (deriv f) :=
    (contDiff_one_deriv_two hf).differentiable one_ne_zero
  have hE_deriv : ∀ y, HasDerivAt E (-(β / 2) * deriv U y * E y) y := by
    intro y
    have h1 := (Real.hasDerivAt_exp (-β * U y / 2)).comp y
      (((hU1 y).hasDerivAt.const_mul (-β)).div_const 2)
    change HasDerivAt (Real.exp ∘ fun t ↦ -β * U t / 2) _ y
    convert h1 using 1
    simp only [E]; ring
  have hEf_deriv : ∀ y, HasDerivAt (fun t ↦ E t * f t)
      (E y * (deriv f y - (β / 2) * deriv U y * f y)) y := by
    intro y
    have h1 := (hE_deriv y).fun_mul (hf1 y).hasDerivAt
    convert h1 using 1
    ring
  have hdEf : deriv (fun t ↦ E t * f t) =
      fun y ↦ E y * (deriv f y - (β / 2) * deriv U y * f y) := by
    ext y; exact (hEf_deriv y).deriv
  have hderiv_sum : HasDerivAt
      (fun y ↦ deriv (fun t ↦ E t * f t) y + β * (deriv U y * (E y * f y)))
      (rescaledFokkerPlanckOp β U (fun y ↦ E y * f y) x) x := by
    rw [rescaledFokkerPlanckOp_apply]
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : DifferentiableAt ℝ (deriv (fun t ↦ E t * f t)) x := by
      rw [hdEf]
      exact ((hE_deriv x).differentiableAt).fun_mul
        ((hf'1 x).sub (((hU'1 x).const_mul (β / 2)).mul (hf1 x)))
    have h2 : DifferentiableAt ℝ (fun y ↦ deriv U y * (E y * f y)) x :=
      (hU'1 x).fun_mul ((hE_deriv x).differentiableAt.fun_mul (hf1 x))
    exact h1.hasDerivAt.fun_add (h2.hasDerivAt.const_mul β)
  have hflux : (fun y ↦ deriv (fun t ↦ E t * f t) y + β * (deriv U y * (E y * f y))) =
      fun y ↦ E y * (deriv f y + (β / 2) * deriv U y * f y) := by
    ext y; rw [hdEf]; ring
  rw [hflux] at hderiv_sum
  have hRHS : HasDerivAt (fun y ↦ E y * (deriv f y + (β / 2) * deriv U y * f y))
      (E x * (iteratedDeriv 2 f x - groundStatePotential β U x * f x)) x := by
    have hinner : HasDerivAt (fun y ↦ deriv f y + (β / 2) * deriv U y * f y)
        (iteratedDeriv 2 f x +
          ((β / 2) * iteratedDeriv 2 U x * f x + (β / 2) * deriv U x * deriv f x)) x := by
      have hf2 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hf'1 x).hasDerivAt
      have hU2 : HasDerivAt (deriv U) (iteratedDeriv 2 U x) x := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hU'1 x).hasDerivAt
      have hprod := (hU2.const_mul (β / 2)).fun_mul (hf1 x).hasDerivAt
      exact hf2.fun_add hprod
    have htot := (hE_deriv x).fun_mul hinner
    convert htot using 1
    rw [groundStatePotential_apply]
    ring
  have heq : rescaledFokkerPlanckOp β U (fun y ↦ E y * f y) x =
      E x * schrodingerOp (groundStatePotential β U) f x :=
    hderiv_sum.unique hRHS
  rw [heq]
  have hcancel : Real.exp (β * U x / 2) * E x = 1 := by
    simp only [E, ← Real.exp_add]
    have : β * U x / 2 + -β * U x / 2 = 0 := by ring
    rw [this, Real.exp_zero]
  rw [← mul_assoc, hcancel, one_mul]

/-- Ground-state transformation `H f = ρ_∞^{-1/2} (β L)(ρ_∞^{1/2} f) = f'' - Φ f`
for `ρ_∞(x) = Z⁻¹ exp(-β U(x))` (`Z > 0`). -/
theorem groundState_transformation (β : ℝ) {Z : ℝ} (hZ : 0 < Z) {U f : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    (Z⁻¹ * Real.exp (-β * U x)) ^ (-(1 / 2 : ℝ)) *
        rescaledFokkerPlanckOp β U (fun y ↦ (Z⁻¹ * Real.exp (-β * U y)) ^ (1 / 2 : ℝ) * f y) x =
      schrodingerOp (groundStatePotential β U) f x := by
  have hpow_pos : ∀ y, (Z⁻¹ * Real.exp (-β * U y)) ^ (1 / 2 : ℝ) =
      Z ^ (-(1 / 2 : ℝ)) * Real.exp (-β * U y / 2) := by
    intro y
    rw [Real.mul_rpow (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le,
      Real.inv_rpow hZ.le, ← Real.rpow_neg hZ.le, ← Real.exp_mul]
    congr 2; ring
  have hpow_neg : (Z⁻¹ * Real.exp (-β * U x)) ^ (-(1 / 2 : ℝ)) =
      Z ^ (1 / 2 : ℝ) * Real.exp (β * U x / 2) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le,
      Real.inv_rpow hZ.le, ← Real.rpow_neg hZ.le, neg_neg, ← Real.exp_mul]
    congr 2; ring
  have hfun : (fun y ↦ (Z⁻¹ * Real.exp (-β * U y)) ^ (1 / 2 : ℝ) * f y) =
      fun y ↦ Z ^ (-(1 / 2 : ℝ)) * (Real.exp (-β * U y / 2) * f y) := by
    ext y; rw [hpow_pos y, mul_assoc]
  rw [hpow_neg, hfun]
  set c : ℝ := Z ^ (-(1 / 2 : ℝ))
  have hlin : rescaledFokkerPlanckOp β U (fun y ↦ c * (Real.exp (-β * U y / 2) * f y)) x =
      c * rescaledFokkerPlanckOp β U (fun y ↦ Real.exp (-β * U y / 2) * f y) x := by
    rw [rescaledFokkerPlanckOp_apply, rescaledFokkerPlanckOp_apply]
    have h1 : iteratedDeriv 2 (fun y ↦ c * (Real.exp (-β * U y / 2) * f y)) x =
        c * iteratedDeriv 2 (fun y ↦ Real.exp (-β * U y / 2) * f y) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
      have hd : deriv (fun y ↦ c * (Real.exp (-β * U y / 2) * f y)) =
          fun y ↦ c * deriv (fun t ↦ Real.exp (-β * U t / 2) * f t) y := by
        ext y; exact deriv_const_mul_field c
      rw [hd, deriv_const_mul_field]
    have h2 : deriv (fun t ↦ deriv U t * (c * (Real.exp (-β * U t / 2) * f t))) x =
        c * deriv (fun t ↦ deriv U t * (Real.exp (-β * U t / 2) * f t)) x := by
      have : (fun t ↦ deriv U t * (c * (Real.exp (-β * U t / 2) * f t))) =
          fun t ↦ c * (deriv U t * (Real.exp (-β * U t / 2) * f t)) := by ext t; ring
      rw [this, deriv_const_mul_field]
    rw [h1, h2]; ring
  rw [hlin]
  have hZcancel : Z ^ (1 / 2 : ℝ) * c = 1 := by
    simp only [c, ← Real.rpow_add hZ, add_neg_cancel, Real.rpow_zero]
  calc Z ^ (1 / 2 : ℝ) * Real.exp (β * U x / 2) *
        (c * rescaledFokkerPlanckOp β U (fun y ↦ Real.exp (-β * U y / 2) * f y) x)
      = (Z ^ (1 / 2 : ℝ) * c) *
          (Real.exp (β * U x / 2) *
            rescaledFokkerPlanckOp β U (fun y ↦ Real.exp (-β * U y / 2) * f y) x) := by ring
    _ = schrodingerOp (groundStatePotential β U) f x := by
          rw [hZcancel, one_mul, groundState_transformation_exp β hU hf x]

/-- The ground state `ρ_∞^{1/2}` lies in the kernel of `H`: `H(ρ_∞^{1/2}) = 0`. -/
theorem schrodingerOp_groundState_eq_zero (β : ℝ) {Z : ℝ} (hZ : 0 < Z) {U : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (x : ℝ) :
    schrodingerOp (groundStatePotential β U)
      (fun y ↦ (Z⁻¹ * Real.exp (-β * U y)) ^ (1 / 2 : ℝ)) x = 0 := by
  have hpow : (fun y ↦ (Z⁻¹ * Real.exp (-β * U y)) ^ (1 / 2 : ℝ)) =
      fun y ↦ Z ^ (-(1 / 2 : ℝ)) * Real.exp (-β * U y / 2) := by
    ext y
    rw [Real.mul_rpow (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le,
      Real.inv_rpow hZ.le, ← Real.rpow_neg hZ.le, ← Real.exp_mul]
    congr 2; ring
  have hU1 : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hU'1 : Differentiable ℝ (deriv U) :=
    (contDiff_one_deriv_two hU).differentiable one_ne_zero
  have hd1 : ∀ y, HasDerivAt (fun t ↦ Real.exp (-β * U t / 2))
      (-(β / 2) * deriv U y * Real.exp (-β * U y / 2)) y := by
    intro y
    have h1 := (Real.hasDerivAt_exp (-β * U y / 2)).comp y
      (((hU1 y).hasDerivAt.const_mul (-β)).div_const 2)
    change HasDerivAt (Real.exp ∘ fun t ↦ -β * U t / 2) _ y
    convert h1 using 1
    ring
  have hd2 : HasDerivAt (fun y ↦ -(β / 2) * deriv U y * Real.exp (-β * U y / 2))
      (groundStatePotential β U x * Real.exp (-β * U x / 2)) x := by
    have hU2 : HasDerivAt (deriv U) (iteratedDeriv 2 U x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hU'1 x).hasDerivAt
    have h1 := (hU2.const_mul (-(β / 2))).fun_mul (hd1 x)
    convert h1 using 1
    rw [groundStatePotential_apply]
    ring
  have hE2 : iteratedDeriv 2 (fun y ↦ Real.exp (-β * U y / 2)) x =
      groundStatePotential β U x * Real.exp (-β * U x / 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv (fun t ↦ Real.exp (-β * U t / 2)) =
        fun y ↦ -(β / 2) * deriv U y * Real.exp (-β * U y / 2) := by
      ext y; exact (hd1 y).deriv
    rw [hfun, hd2.deriv]
  rw [hpow, schrodingerOp_apply]
  have hscale : iteratedDeriv 2 (fun y ↦ Z ^ (-(1 / 2 : ℝ)) * Real.exp (-β * U y / 2)) x =
      Z ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 (fun y ↦ Real.exp (-β * U y / 2)) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    have hd : deriv (fun y ↦ Z ^ (-(1 / 2 : ℝ)) * Real.exp (-β * U y / 2)) =
        fun y ↦ Z ^ (-(1 / 2 : ℝ)) * deriv (fun t ↦ Real.exp (-β * U t / 2)) y := by
      ext y; exact deriv_const_mul_field (Z ^ (-(1 / 2 : ℝ)))
    rw [hd, deriv_const_mul_field]
  rw [hscale, hE2]; ring

/-! ### Symmetry and non-positivity of `H` in `L²(0, 2π)` -/

/-- Periodic integration by parts on `[0, 2π]`:
`∫_0^{2π} u(x) v'(x) dx = -∫_0^{2π} u'(x) v(x) dx` for `C¹` `2π`-periodic `u, v`. -/
theorem integral_mul_deriv_eq_neg_periodic {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (huper : Function.Periodic u (2 * π))
    (hv : ContDiff ℝ 1 v) (hvper : Function.Periodic v (2 * π)) :
    ∫ x in (0 : ℝ)..(2 * π), u x * deriv v x =
      -∫ x in (0 : ℝ)..(2 * π), deriv u x * v x := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 2 * π)
    (u := u) (v := v) (u' := deriv u) (v' := deriv v)
    (fun x _ ↦ (hu.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ (hv.differentiable one_ne_zero x).hasDerivAt)
    ((hu.continuous_deriv le_rfl).intervalIntegrable _ _)
    ((hv.continuous_deriv le_rfl).intervalIntegrable _ _)
  have hu2 : u (2 * π) = u 0 := by simpa using huper 0
  have hv2 : v (2 * π) = v 0 := by simpa using hvper 0
  rw [hu2, hv2, sub_self, zero_sub] at hibp
  exact hibp

/-- `H_0 f = f''` is symmetric (formally self-adjoint) on `C²` `2π`-periodic functions
in `L²(0, 2π)`. -/
theorem l2Inner_iteratedDeriv_two_symm {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hfper : Function.Periodic f (2 * π))
    (hg : ContDiff ℝ 2 g) (hgper : Function.Periodic g (2 * π)) :
    l2Inner f (iteratedDeriv 2 g) = l2Inner (iteratedDeriv 2 f) g := by
  rw [l2Inner_def, l2Inner_def]
  have hf'per : Function.Periodic (deriv f) (2 * π) := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ f (t + 2 * π)) (deriv f (x + 2 * π)) x := by
      simpa [Function.comp_def] using
        (hf.differentiable (by norm_num) (x + 2 * π)).hasDerivAt.comp x
          ((hasDerivAt_id x).add_const (2 * π))
    have h2 : (fun t ↦ f (t + 2 * π)) = f := funext hfper
    rw [h2] at h1
    exact h1.deriv.symm
  have hg'per : Function.Periodic (deriv g) (2 * π) := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ g (t + 2 * π)) (deriv g (x + 2 * π)) x := by
      simpa [Function.comp_def] using
        (hg.differentiable (by norm_num) (x + 2 * π)).hasDerivAt.comp x
          ((hasDerivAt_id x).add_const (2 * π))
    have h2 : (fun t ↦ g (t + 2 * π)) = g := funext hgper
    rw [h2] at h1
    exact h1.deriv.symm
  have h1 : (fun x ↦ f x * iteratedDeriv 2 g x) = fun x ↦ f x * deriv (deriv g) x := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h2 : (fun x ↦ iteratedDeriv 2 f x * g x) = fun x ↦ g x * deriv (deriv f) x := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, mul_comm]
  rw [h1, h2,
    integral_mul_deriv_eq_neg_periodic (hf.of_le (by norm_num)) hfper
      (contDiff_one_deriv_two hg) hg'per,
    integral_mul_deriv_eq_neg_periodic (hg.of_le (by norm_num)) hgper
      (contDiff_one_deriv_two hf) hf'per]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _

/-- The Schrödinger operator `H f = f'' - Φ f` is symmetric on `C²` `2π`-periodic functions
in `L²(0, 2π)`. -/
theorem l2Inner_schrodingerOp_symm {Φ f g : ℝ → ℝ} (hΦ : Continuous Φ)
    (hf : ContDiff ℝ 2 f) (hfper : Function.Periodic f (2 * π))
    (hg : ContDiff ℝ 2 g) (hgper : Function.Periodic g (2 * π)) :
    l2Inner f (schrodingerOp Φ g) = l2Inner (schrodingerOp Φ f) g := by
  have hf2 : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 le_rfl
  have hg2 : Continuous (iteratedDeriv 2 g) := hg.continuous_iteratedDeriv 2 le_rfl
  have hLHS : l2Inner f (schrodingerOp Φ g) =
      l2Inner f (iteratedDeriv 2 g) - ∫ x in (0 : ℝ)..(2 * π), f x * (Φ x * g x) := by
    simp only [l2Inner_def, schrodingerOp_apply]
    have hsub : (fun x ↦ f x * (iteratedDeriv 2 g x - Φ x * g x)) =
        fun x ↦ f x * iteratedDeriv 2 g x - f x * (Φ x * g x) := by ext x; ring
    have hi1 : IntervalIntegrable (fun x ↦ f x * iteratedDeriv 2 g x) volume 0 (2 * π) :=
      (hf.continuous.mul hg2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x ↦ f x * (Φ x * g x)) volume 0 (2 * π) :=
      (hf.continuous.mul (hΦ.mul hg.continuous)).intervalIntegrable _ _
    rw [hsub, intervalIntegral.integral_sub hi1 hi2]
  have hRHS : l2Inner (schrodingerOp Φ f) g =
      l2Inner (iteratedDeriv 2 f) g - ∫ x in (0 : ℝ)..(2 * π), (Φ x * f x) * g x := by
    simp only [l2Inner_def, schrodingerOp_apply]
    have hsub : (fun x ↦ (iteratedDeriv 2 f x - Φ x * f x) * g x) =
        fun x ↦ iteratedDeriv 2 f x * g x - (Φ x * f x) * g x := by ext x; ring
    have hi1 : IntervalIntegrable (fun x ↦ iteratedDeriv 2 f x * g x) volume 0 (2 * π) :=
      (hf2.mul hg.continuous).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x ↦ (Φ x * f x) * g x) volume 0 (2 * π) :=
      ((hΦ.mul hf.continuous).mul hg.continuous).intervalIntegrable _ _
    rw [hsub, intervalIntegral.integral_sub hi1 hi2]
  rw [hLHS, hRHS, l2Inner_iteratedDeriv_two_symm hf hfper hg hgper]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ by ring

/-- Exact Dirichlet-form identity for the ground-state Schrödinger operator:
`⟨f, H f⟩ = -∫_0^{2π} exp(-β U(x)) (d/dx (exp(β U(x)/2) f(x)))² dx`. -/
theorem l2Inner_schrodingerOp_groundState_eq (β : ℝ) {U f : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hUper : Function.Periodic U (2 * π))
    (hf : ContDiff ℝ 2 f) (hfper : Function.Periodic f (2 * π)) :
    l2Inner f (schrodingerOp (groundStatePotential β U) f) =
      -∫ x in (0 : ℝ)..(2 * π),
        Real.exp (-β * U x) * (deriv (fun y ↦ Real.exp (β * U y / 2) * f y) x) ^ 2 := by
  set g : ℝ → ℝ := fun y ↦ Real.exp (β * U y / 2) * f y
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  have hEplus : ContDiff ℝ 2 (fun y ↦ Real.exp (β * U y / 2)) :=
    Real.contDiff_exp.comp ((contDiff_const.mul hU).div_const 2)
  have hEminus : ContDiff ℝ 2 (fun y ↦ Real.exp (-β * U y)) :=
    Real.contDiff_exp.comp (contDiff_const.mul hU)
  have hg2 : ContDiff ℝ 2 g := hEplus.mul hf
  have hg1 : ContDiff ℝ 1 g := hg2.of_le (by norm_num)
  have hgper : Function.Periodic g (2 * π) := fun x ↦ by
    simp only [g, hUper x, hfper x]
  have hdgper : Function.Periodic (deriv g) (2 * π) := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ g (t + 2 * π)) (deriv g (x + 2 * π)) x := by
      simpa [Function.comp_def] using
        (hg1.differentiable one_ne_zero (x + 2 * π)).hasDerivAt.comp x
          ((hasDerivAt_id x).add_const (2 * π))
    have h2 : (fun t ↦ g (t + 2 * π)) = g := funext hgper
    rw [h2] at h1
    exact h1.deriv.symm
  have hflux : ∀ x,
      f x * schrodingerOp (groundStatePotential β U) f x =
        g x * deriv (fun y ↦ Real.exp (-β * U y) * deriv g y) x := by
    intro x
    rw [← groundState_transformation_exp β hU hf x]
    have hsub : (fun y ↦ Real.exp (-β * U y / 2) * f y) =
        fun y ↦ Real.exp (-β * U y) * g y := by
      ext y
      simp only [g, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hres : rescaledFokkerPlanckOp β U (fun y ↦ Real.exp (-β * U y) * g y) x =
        deriv (fun y ↦ Real.exp (-β * U y) * deriv g y) x := by
      rw [rescaledFokkerPlanckOp_apply, iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : ∀ y, deriv (fun t ↦ Real.exp (-β * U t) * g t) y +
          β * (deriv U y * (Real.exp (-β * U y) * g y)) =
          Real.exp (-β * U y) * deriv g y := by
        intro y
        have hE' : HasDerivAt (fun t ↦ Real.exp (-β * U t))
            (Real.exp (-β * U y) * (-β * deriv U y)) y := by
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (-β * U y)).comp y
            ((hU1.differentiable one_ne_zero y).hasDerivAt.const_mul (-β))
        have hmul := hE'.fun_mul (hg1.differentiable one_ne_zero y).hasDerivAt
        rw [hmul.deriv]; ring
      have hdiff1 : DifferentiableAt ℝ (deriv (fun t ↦ Real.exp (-β * U t) * g t)) x :=
        (contDiff_one_deriv_two (hEminus.mul hg2)).differentiable one_ne_zero x
      have hdiff2 : DifferentiableAt ℝ (fun t ↦ deriv U t * (Real.exp (-β * U t) * g t)) x :=
        ((contDiff_one_deriv_two hU).differentiable one_ne_zero x).fun_mul
          ((hEminus.differentiable (by norm_num) x).fun_mul (hg1.differentiable one_ne_zero x))
      have hsum := hdiff1.hasDerivAt.fun_add (hdiff2.hasDerivAt.const_mul β)
      have heqfun : (fun y ↦ deriv (fun t ↦ Real.exp (-β * U t) * g t) y +
          β * (deriv U y * (Real.exp (-β * U y) * g y))) =
          fun y ↦ Real.exp (-β * U y) * deriv g y := funext hd1
      rw [heqfun] at hsum
      exact hsum.deriv.symm
    rw [hsub, hres]
    simp only [g]; ring
  rw [l2Inner_def]
  rw [intervalIntegral.integral_congr (fun x _ ↦ hflux x)]
  have hv1 : ContDiff ℝ 1 (fun y ↦ Real.exp (-β * U y) * deriv g y) :=
    (hEminus.of_le (by norm_num)).mul (contDiff_one_deriv_two hg2)
  have hvper : Function.Periodic (fun y ↦ Real.exp (-β * U y) * deriv g y) (2 * π) := fun x ↦ by
    simp only [hUper x, hdgper x]
  rw [integral_mul_deriv_eq_neg_periodic hg1 hgper hv1 hvper]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ by ring

/-- Non-positivity of the ground-state Schrödinger quadratic form: `⟨f, H f⟩ ≤ 0`. -/
theorem l2Inner_schrodingerOp_groundState_nonpos (β : ℝ) {U f : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hUper : Function.Periodic U (2 * π))
    (hf : ContDiff ℝ 2 f) (hfper : Function.Periodic f (2 * π)) :
    l2Inner f (schrodingerOp (groundStatePotential β U) f) ≤ 0 := by
  rw [l2Inner_schrodingerOp_groundState_eq β hU hUper hf hfper]
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..(2 * π),
      Real.exp (-β * U x) * (deriv (fun y ↦ Real.exp (β * U y / 2) * f y) x) ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) fun x _ ↦
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  linarith

/-- Every eigenvalue `E` of the ground-state Schrödinger operator `H` with a nonzero
`C²` `2π`-periodic eigenfunction is non-positive (`E ≤ 0`). -/
theorem eigenvalue_nonpos_of_schrodingerOp_groundState (β E : ℝ) {U f : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hUper : Function.Periodic U (2 * π))
    (hf : ContDiff ℝ 2 f) (hfper : Function.Periodic f (2 * π))
    (hf_nz : ∃ x ∈ Set.Icc (0 : ℝ) (2 * π), f x ≠ 0)
    (heig : ∀ x, schrodingerOp (groundStatePotential β U) f x = E * f x) :
    E ≤ 0 := by
  have hle := l2Inner_schrodingerOp_groundState_nonpos β hU hUper hf hfper
  have hlhs : l2Inner f (schrodingerOp (groundStatePotential β U) f) =
      E * ∫ x in (0 : ℝ)..(2 * π), (f x) ^ 2 := by
    rw [l2Inner_def]
    have hcongr : ∀ x, f x * schrodingerOp (groundStatePotential β U) f x = E * (f x) ^ 2 :=
      fun x ↦ by rw [heig x]; ring
    rw [intervalIntegral.integral_congr (fun x _ ↦ hcongr x),
      intervalIntegral.integral_const_mul]
  rw [hlhs] at hle
  obtain ⟨x₀, hx₀, hfx₀⟩ := hf_nz
  have hpos : 0 < ∫ x in (0 : ℝ)..(2 * π), (f x) ^ 2 :=
    intervalIntegral.integral_pos (by positivity) (hf.continuous.pow 2).continuousOn
      (fun x _ ↦ sq_nonneg _) ⟨x₀, hx₀, sq_pos_of_ne_zero hfx₀⟩
  nlinarith

/-! ### Rayleigh–Schrödinger perturbation projection formulas -/

/-- First-order Rayleigh–Schrödinger projection identity:
if `H_0 ψ_0 = E_0 ψ_0`, `⟨ψ_0, ψ_0⟩ = 1`, and `H_0 ψ_1 + H_1 ψ_0 = E_0 ψ_1 + E_1 ψ_0`,
then `E_1 = ⟨ψ_0, H_1 ψ_0⟩`. -/
theorem perturbation_order_one_proj {E₀ E₁ : ℝ} {ψ₀ ψ₁ H₁ψ₀ : ℝ → ℝ}
    (hψ₀ : ContDiff ℝ 2 ψ₀) (hψ₀per : Function.Periodic ψ₀ (2 * π))
    (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₁per : Function.Periodic ψ₁ (2 * π))
    (hH₁ : Continuous H₁ψ₀)
    (heig0 : ∀ x, iteratedDeriv 2 ψ₀ x = E₀ * ψ₀ x)
    (hnorm : l2Inner ψ₀ ψ₀ = 1)
    (hord1 : ∀ x, iteratedDeriv 2 ψ₁ x + H₁ψ₀ x = E₀ * ψ₁ x + E₁ * ψ₀ x) :
    E₁ = l2Inner ψ₀ H₁ψ₀ := by
  have hψ₁2 : Continuous (iteratedDeriv 2 ψ₁) := hψ₁.continuous_iteratedDeriv 2 le_rfl
  have hLHS : l2Inner ψ₀ (fun x ↦ iteratedDeriv 2 ψ₁ x + H₁ψ₀ x) =
      l2Inner ψ₀ (iteratedDeriv 2 ψ₁) + l2Inner ψ₀ H₁ψ₀ := by
    simp only [l2Inner_def]
    have hmul : (fun x ↦ ψ₀ x * (iteratedDeriv 2 ψ₁ x + H₁ψ₀ x)) =
        fun x ↦ ψ₀ x * iteratedDeriv 2 ψ₁ x + ψ₀ x * H₁ψ₀ x := by ext x; ring
    have hi1 : IntervalIntegrable (fun x ↦ ψ₀ x * iteratedDeriv 2 ψ₁ x) volume 0 (2 * π) :=
      (hψ₀.continuous.mul hψ₁2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x ↦ ψ₀ x * H₁ψ₀ x) volume 0 (2 * π) :=
      (hψ₀.continuous.mul hH₁).intervalIntegrable _ _
    rw [hmul, intervalIntegral.integral_add hi1 hi2]
  have hRHS : l2Inner ψ₀ (fun x ↦ E₀ * ψ₁ x + E₁ * ψ₀ x) =
      E₀ * l2Inner ψ₀ ψ₁ + E₁ * l2Inner ψ₀ ψ₀ := by
    simp only [l2Inner_def]
    have hmul : (fun x ↦ ψ₀ x * (E₀ * ψ₁ x + E₁ * ψ₀ x)) =
        fun x ↦ E₀ * (ψ₀ x * ψ₁ x) + E₁ * (ψ₀ x * ψ₀ x) := by ext x; ring
    have hi1 : IntervalIntegrable (fun x ↦ E₀ * (ψ₀ x * ψ₁ x)) volume 0 (2 * π) :=
      ((hψ₀.continuous.mul hψ₁.continuous).const_mul E₀).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x ↦ E₁ * (ψ₀ x * ψ₀ x)) volume 0 (2 * π) :=
      ((hψ₀.continuous.mul hψ₀.continuous).const_mul E₁).intervalIntegrable _ _
    rw [hmul, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsymm : l2Inner ψ₀ (iteratedDeriv 2 ψ₁) = E₀ * l2Inner ψ₀ ψ₁ := by
    rw [l2Inner_iteratedDeriv_two_symm hψ₀ hψ₀per hψ₁ hψ₁per]
    simp only [l2Inner_def]
    have hcongr : ∀ x, iteratedDeriv 2 ψ₀ x * ψ₁ x = E₀ * (ψ₀ x * ψ₁ x) :=
      fun x ↦ by rw [heig0 x]; ring
    rw [intervalIntegral.integral_congr (fun x _ ↦ hcongr x),
      intervalIntegral.integral_const_mul]
  have heq : l2Inner ψ₀ (fun x ↦ iteratedDeriv 2 ψ₁ x + H₁ψ₀ x) =
      l2Inner ψ₀ (fun x ↦ E₀ * ψ₁ x + E₁ * ψ₀ x) := by
    simp only [l2Inner_def]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [hord1 x]
  rw [hLHS, hRHS, hsymm, hnorm, mul_one] at heq
  linarith

/-- Second-order Rayleigh–Schrödinger projection identity (when `E_1 = 0`):
if `H_0 ψ_0 = E_0 ψ_0`, `⟨ψ_0, ψ_0⟩ = 1`, and `H_0 ψ_2 + H_1 ψ_1 + H_2 ψ_0 = E_0 ψ_2 + E_2 ψ_0`,
then `E_2 = ⟨ψ_0, H_1 ψ_1 + H_2 ψ_0⟩`. -/
theorem perturbation_order_two_proj {E₀ E₂ : ℝ} {ψ₀ ψ₂ H₁ψ₁ H₂ψ₀ : ℝ → ℝ}
    (hψ₀ : ContDiff ℝ 2 ψ₀) (hψ₀per : Function.Periodic ψ₀ (2 * π))
    (hψ₂ : ContDiff ℝ 2 ψ₂) (hψ₂per : Function.Periodic ψ₂ (2 * π))
    (hH₁ : Continuous H₁ψ₁) (hH₂ : Continuous H₂ψ₀)
    (heig0 : ∀ x, iteratedDeriv 2 ψ₀ x = E₀ * ψ₀ x)
    (hnorm : l2Inner ψ₀ ψ₀ = 1)
    (hord2 : ∀ x, iteratedDeriv 2 ψ₂ x + H₁ψ₁ x + H₂ψ₀ x = E₀ * ψ₂ x + E₂ * ψ₀ x) :
    E₂ = l2Inner ψ₀ (fun x ↦ H₁ψ₁ x + H₂ψ₀ x) :=
  perturbation_order_one_proj hψ₀ hψ₀per hψ₂ hψ₂per (hH₁.add hH₂) heig0 hnorm
    (fun x ↦ by linarith [hord2 x])

end Papers.arxiv_2406_04884
