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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2406_04884.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2406_04884.GroundState
import Papers.arxiv_2406_04884.TrigIntegrals

/-!
# Perturbation Theory for the Noisy Kuramoto Model

Formalization of Section 4.1 of Bertoli–Goddard–Pavliotis: second-order Rayleigh–Schrödinger
eigenvalue perturbation theory for the ground-state Schrödinger operator of the noisy Kuramoto
model `W(x) = -cos(x)` near the critical inverse temperature `β_c = 2`.

## Main declarations

- `periodicConv_kuramoto_even`, `groundStatePotential_kuramoto`
- `kuramoto_coeff_asymp`, `kuramoto_coeff_sq_asymp`,
  `kuramotoGroundStateOp_asymp`, `kuramotoPerturbOp_asymp`, `kuramotoPerturbOp_shift_equiv`
- `contDiff_evenMode`, `evenMode_periodic`, `l2Inner_evenMode_self`, `iteratedDeriv_two_evenMode`
- `kuramoto_E1_eq_zero`, `kuramoto_order_one_eigenvalue`,
  `kuramotoPsi1_solves_ode`, `kuramotoPsi1_solves_order_one`,
  `kuramoto_inner_H1_psi1`, `kuramoto_inner_H2_psi0`, `kuramoto_E2`,
  `kuramoto_order_two_eigenvalue`

## Source correspondence

- `main.tex` (`arXiv:2406.04884v1`):
  Section 4.1 (Kuramoto perturbation theory, Eq. `(eigenvalues)`, lines 771–920).
-/

@[expose] public section

namespace Papers.arxiv_2406_04884

open Real MeasureTheory Filter Asymptotics
open scoped Topology

/-! ### Section 4.1: Kuramoto effective potential and asymptotics -/

/-- For the Kuramoto interaction `W(x) = -cos(x)` and an even `2π`-periodic density `ρ_∞`,
`U(x) = (W ⋆ ρ_∞)(x) = -r cos(x)` where `r = cosineMoment ρ_∞ 1`. -/
theorem periodicConv_kuramoto_even {ρ : ℝ → ℝ} (hρint : IntervalIntegrable ρ volume 0 (2 * π))
    (hper : Function.Periodic ρ (2 * π)) (heven : Function.Even ρ) (x : ℝ) :
    periodicConv (fun t ↦ -Real.cos t) ρ x = -(cosineMoment ρ 1) * Real.cos x := by
  have hW : (fun t : ℝ ↦ -Real.cos t) = cosPoly (fun _ ↦ -1) 1 := by
    ext t; simp [cosPoly_apply]
  rw [hW, periodicConv_cosPoly hρint x]
  simp [sineMoment_eq_zero_of_even hper heven 1]

/-- Ground-state Schrödinger potential for the Kuramoto model `U(x) = -r cos(x)`:
`Φ(x) = (β² / 4) (r sin(x))² - (β / 2) (r cos(x))`. -/
theorem groundStatePotential_kuramoto (β r x : ℝ) :
    groundStatePotential β (fun t ↦ -r * Real.cos t) x =
      β ^ 2 / 4 * (r * Real.sin x) ^ 2 - β / 2 * (r * Real.cos x) := by
  have hd1 : ∀ t, deriv (fun s ↦ -r * Real.cos s) t = r * Real.sin t := fun t ↦ by
    have h := (Real.hasDerivAt_cos t).const_mul (-r)
    rw [h.deriv]; ring
  have hd2 : iteratedDeriv 2 (fun t ↦ -r * Real.cos t) x = r * Real.cos x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
    exact ((Real.hasDerivAt_sin x).const_mul r).deriv
  rw [groundStatePotential_apply, hd1 x, hd2]

/-- Asymptotic expansion of `(β / 2) r(β)` near `β = 2(1 + δ²)` for the Kuramoto lower-bound
approximation `r(β) = √(1 - 2 / β)`: `(β / 2) r(β) = δ + O(δ³)` as `δ → 0⁺`. -/
theorem kuramoto_coeff_asymp :
    (fun δ : ℝ ↦ (1 + δ ^ 2) * Real.sqrt (1 - 2 / (2 * (1 + δ ^ 2))) - δ) =O[𝓝[>] (0 : ℝ)]
      (fun δ : ℝ ↦ δ ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ ?_⟩
  have h1 : 0 < 1 + δ ^ 2 := by positivity
  have hfrac : 1 - 2 / (2 * (1 + δ ^ 2)) = δ ^ 2 / (1 + δ ^ 2) := by
    field_simp [h1.ne']; ring
  have hsq : (1 + δ ^ 2) * Real.sqrt (1 - 2 / (2 * (1 + δ ^ 2))) = δ * Real.sqrt (1 + δ ^ 2) := by
    rw [hfrac, Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ.le]
    have hs : Real.sqrt (1 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
    have hmul : Real.sqrt (1 + δ ^ 2) * Real.sqrt (1 + δ ^ 2) = 1 + δ ^ 2 :=
      Real.mul_self_sqrt h1.le
    field_simp [hs]
    nlinarith [hmul]
  have hdiff : δ * Real.sqrt (1 + δ ^ 2) - δ = δ ^ 3 / (Real.sqrt (1 + δ ^ 2) + 1) := by
    have hden : 0 < Real.sqrt (1 + δ ^ 2) + 1 := by positivity
    rw [eq_div_iff hden.ne']
    nlinarith [Real.sq_sqrt h1.le]
  rw [hsq, hdiff, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_pos (div_pos (pow_pos hδ 3) (by positivity)), abs_of_pos (pow_pos hδ 3)]
  have hden : 1 ≤ Real.sqrt (1 + δ ^ 2) + 1 := by linarith [Real.sqrt_nonneg (1 + δ ^ 2)]
  exact div_le_self (pow_nonneg hδ.le 3) hden

/-- Asymptotic expansion of `((β / 2) r(β))²` near `β = 2(1 + δ²)`:
`((β / 2) r(β))² = δ² + O(δ³)` as `δ → 0⁺`. -/
theorem kuramoto_coeff_sq_asymp :
    (fun δ : ℝ ↦ ((1 + δ ^ 2) * Real.sqrt (1 - 2 / (2 * (1 + δ ^ 2)))) ^ 2 - δ ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  refine Filter.eventually_of_mem hmem fun δ ⟨hδ0, hδ1⟩ ↦ ?_
  have h1 : 0 < 1 + δ ^ 2 := by positivity
  have hfrac : 1 - 2 / (2 * (1 + δ ^ 2)) = δ ^ 2 / (1 + δ ^ 2) := by
    field_simp [h1.ne']; ring
  have hval : ((1 + δ ^ 2) * Real.sqrt (1 - 2 / (2 * (1 + δ ^ 2)))) ^ 2 - δ ^ 2 = δ ^ 4 := by
    rw [mul_pow, hfrac, Real.sq_sqrt (div_nonneg (sq_nonneg δ) h1.le)]
    field_simp [h1.ne']; ring
  rw [hval, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_pos (pow_pos hδ0 4), abs_of_pos (pow_pos hδ0 3)]
  nlinarith [pow_pos hδ0 3]

/-! ### Perturbation operators and unperturbed modes -/

/-- First-order Kuramoto perturbation operator `H_1 f(x) = -cos(x) f(x)`. -/
noncomputable def kuramotoH1 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -Real.cos x * f x

/-- Second-order Kuramoto perturbation operator `H_2 f(x) = -sin²(x) f(x)`. -/
noncomputable def kuramotoH2 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -Real.sin x ^ 2 * f x

/-- Truncated perturbed Kuramoto Schrödinger operator
`H(δ) f(x) = f''(x) - δ cos(x) f(x) - δ² sin²(x) f(x)`. -/
noncomputable def kuramotoPerturbOp (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 2 f x + δ * kuramotoH1 f x + δ ^ 2 * kuramotoH2 f x

/-- Translation by `π` conjugates the ground-state expansion `f'' + δ cos(x) f - δ² sin²(x) f`
to `kuramotoPerturbOp δ` (preserving all eigenvalues). -/
theorem kuramotoPerturbOp_shift_equiv (δ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    kuramotoPerturbOp δ (fun t ↦ f (t + π)) x =
      schrodingerOp (fun t ↦ δ ^ 2 * Real.sin t ^ 2 - δ * Real.cos t) f (x + π) := by
  have h1 : ∀ t, deriv (fun s ↦ f (s + π)) t = deriv f (t + π) := fun t ↦ by
    simpa [Function.comp_def] using
      ((hf.differentiable (by norm_num) (t + π)).hasDerivAt.comp t
        ((hasDerivAt_id t).add_const π)).deriv
  have h2 : iteratedDeriv 2 (fun t ↦ f (t + π)) x = iteratedDeriv 2 f (x + π) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, funext h1]
    have h2' : ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) f := by convert hf using 1; norm_num
    have hf' : Differentiable ℝ (deriv f) :=
      (contDiff_succ_iff_deriv.mp h2').2.2.differentiable one_ne_zero
    simpa [Function.comp_def] using
      ((hf' (x + π)).hasDerivAt.comp x ((hasDerivAt_id x).add_const π)).deriv
  unfold kuramotoPerturbOp kuramotoH1 kuramotoH2
  rw [schrodingerOp_apply]
  dsimp only
  rw [h2, Real.cos_add_pi, Real.sin_add_pi]
  ring

/-- Unshifted `O(δ³)` asymptotic expansion of the Kuramoto ground-state Schrödinger operator
at `β = 2(1 + δ²)` and `r(δ) = √(1 - 2 / (2(1 + δ²)))`:
`H f(x) = f''(x) - δ H_1 f(x) + δ² H_2 f(x) + O(δ³)` as `δ → 0⁺`. -/
theorem kuramotoGroundStateOp_asymp (f : ℝ → ℝ) (x : ℝ) :
    (fun δ : ℝ ↦
      schrodingerOp
        (groundStatePotential (2 * (1 + δ ^ 2))
          (fun t ↦ -Real.sqrt (1 - 2 / (2 * (1 + δ ^ 2))) * Real.cos t)) f x -
      (iteratedDeriv 2 f x - δ * kuramotoH1 f x + δ ^ 2 * kuramotoH2 f x))
    =O[𝓝[>] (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 3) := by
  have hEq : (fun δ : ℝ ↦
      schrodingerOp
        (groundStatePotential (2 * (1 + δ ^ 2))
          (fun t ↦ -Real.sqrt (1 - 2 / (2 * (1 + δ ^ 2))) * Real.cos t)) f x -
      (iteratedDeriv 2 f x - δ * kuramotoH1 f x + δ ^ 2 * kuramotoH2 f x)) =
      fun δ : ℝ ↦
        (Real.cos x * f x) *
          ((1 + δ ^ 2) * Real.sqrt (1 - 2 / (2 * (1 + δ ^ 2))) - δ) +
        (-Real.sin x ^ 2 * f x) *
          (((1 + δ ^ 2) * Real.sqrt (1 - 2 / (2 * (1 + δ ^ 2)))) ^ 2 - δ ^ 2) := by
    ext δ
    rw [schrodingerOp_apply, groundStatePotential_kuramoto]
    unfold kuramotoH1 kuramotoH2
    ring
  rw [hEq]
  exact (kuramoto_coeff_asymp.const_mul_left _).add
    (kuramoto_coeff_sq_asymp.const_mul_left _)

/-- Shifted (`y ↦ y + π`) `O(δ³)` asymptotic expansion of the Kuramoto ground-state Schrödinger
operator at `β = 2(1 + δ²)` and `r(δ) = √(1 - 2 / (2(1 + δ²)))`:
translating the potential by `π` yields `kuramotoPerturbOp δ f x + O(δ³)` as `δ → 0⁺`. -/
theorem kuramotoPerturbOp_asymp (f : ℝ → ℝ) (x : ℝ) :
    (fun δ : ℝ ↦
      schrodingerOp
        (fun y ↦ groundStatePotential (2 * (1 + δ ^ 2))
          (fun t ↦ -Real.sqrt (1 - 2 / (2 * (1 + δ ^ 2))) * Real.cos t) (y + π)) f x -
      kuramotoPerturbOp δ f x)
    =O[𝓝[>] (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 3) := by
  have hEq : (fun δ : ℝ ↦
      schrodingerOp
        (fun y ↦ groundStatePotential (2 * (1 + δ ^ 2))
          (fun t ↦ -Real.sqrt (1 - 2 / (2 * (1 + δ ^ 2))) * Real.cos t) (y + π)) f x -
      kuramotoPerturbOp δ f x) =
      fun δ : ℝ ↦
        (-Real.cos x * f x) *
          ((1 + δ ^ 2) * Real.sqrt (1 - 2 / (2 * (1 + δ ^ 2))) - δ) +
        (-Real.sin x ^ 2 * f x) *
          (((1 + δ ^ 2) * Real.sqrt (1 - 2 / (2 * (1 + δ ^ 2)))) ^ 2 - δ ^ 2) := by
    ext δ
    rw [schrodingerOp_apply, groundStatePotential_kuramoto, Real.cos_add_pi, Real.sin_add_pi]
    unfold kuramotoPerturbOp kuramotoH1 kuramotoH2
    ring
  rw [hEq]
  exact (kuramoto_coeff_asymp.const_mul_left _).add
    (kuramoto_coeff_sq_asymp.const_mul_left _)

/-- Each normalized cosine mode `evenMode m` is smooth (`C^∞`). -/
theorem contDiff_evenMode {k : WithTop ℕ∞} (m : ℕ) : ContDiff ℝ k (evenMode m) := by
  rw [evenMode_def]
  fun_prop

/-- Each normalized cosine mode `evenMode m` is continuous. -/
theorem continuous_evenMode (m : ℕ) : Continuous (evenMode m) :=
  (contDiff_evenMode (k := 0) m).continuous

/-- Each normalized cosine mode `evenMode m` is `2π`-periodic. -/
theorem evenMode_periodic (m : ℕ) : Function.Periodic (evenMode m) (2 * π) := by
  intro x
  simp only [evenMode_apply]
  have h : (m : ℝ) * (x + 2 * π) = (m : ℝ) * x + (m : ℝ) * (2 * π) := by ring
  rw [h, Real.cos_add_nat_mul_two_pi]

/-- Normalization of `evenMode m`: `⟨ψ_0^{(m)}, ψ_0^{(m)}⟩ = 1` for all `m ≥ 1`. -/
theorem l2Inner_evenMode_self {m : ℕ} (hm : m ≠ 0) :
    l2Inner (evenMode m) (evenMode m) = 1 := by
  simp only [l2Inner_def, evenMode_apply]
  have hEq : (fun x : ℝ ↦ (Real.sqrt π)⁻¹ * Real.cos ((m : ℝ) * x) *
      ((Real.sqrt π)⁻¹ * Real.cos ((m : ℝ) * x))) =
      fun x ↦ ((Real.sqrt π)⁻¹) ^ 2 * Real.cos ((m : ℝ) * x) ^ 2 := by ext x; ring
  rw [hEq, intervalIntegral.integral_const_mul, integral_cos_sq_nat_mul hm, inv_pow,
    Real.sq_sqrt Real.pi_pos.le, inv_mul_cancel₀ Real.pi_pos.ne']

/-- Unperturbed eigenvalue equation `H_0 ψ_0^{(m)} = -m² ψ_0^{(m)}`. -/
theorem iteratedDeriv_two_evenMode (m : ℕ) (x : ℝ) :
    iteratedDeriv 2 (evenMode m) x = -((m : ℝ) ^ 2) * evenMode m x := by
  have hd1 : ∀ t, deriv (evenMode m) t = -(Real.sqrt π)⁻¹ * (m : ℝ) * Real.sin ((m : ℝ) * t) := by
    intro t
    have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos ((m : ℝ) * y))
        (-Real.sin ((m : ℝ) * t) * (m : ℝ)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos ((m : ℝ) * t)).comp t
        ((hasDerivAt_id t).const_mul (m : ℝ))
    have h := hcos.const_mul (Real.sqrt π)⁻¹
    change deriv (fun y : ℝ ↦ (Real.sqrt π)⁻¹ * Real.cos ((m : ℝ) * y)) t = _
    rw [h.deriv]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin ((m : ℝ) * y))
      (Real.cos ((m : ℝ) * x) * (m : ℝ)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin ((m : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (m : ℝ))
  have h := hsin.const_mul (-(Real.sqrt π)⁻¹ * (m : ℝ))
  change deriv (fun y : ℝ ↦ (-(Real.sqrt π)⁻¹ * (m : ℝ)) * Real.sin ((m : ℝ) * y)) x = _
  rw [h.deriv, evenMode_apply]; ring

/-! ### First- and second-order Kuramoto perturbation corrections -/

/-- First-order Kuramoto perturbation correction vanishes: `E_1 = ⟨ψ_0^{(m)}, H_1 ψ_0^{(m)}⟩ = 0`
for all `m : ℕ`. -/
theorem kuramoto_E1_eq_zero (m : ℕ) :
    l2Inner (evenMode m) (kuramotoH1 (evenMode m)) = 0 := by
  unfold kuramotoH1
  simp only [l2Inner_def, evenMode_apply]
  have hEq : (fun x : ℝ ↦ (Real.sqrt π)⁻¹ * Real.cos ((m : ℝ) * x) *
      (-Real.cos x * ((Real.sqrt π)⁻¹ * Real.cos ((m : ℝ) * x)))) =
      fun x ↦ -(((Real.sqrt π)⁻¹) ^ 2) *
        (Real.cos ((m : ℝ) * x) ^ 2 * Real.cos (((1 : ℕ) : ℝ) * x)) := by
    ext x; simp; ring
  rw [hEq, intervalIntegral.integral_const_mul, integral_cos_sq_mul_cos Nat.one_ne_zero]
  have h2m : 2 * m ≠ 1 := by omega
  simp [h2m]

/-- Explicit periodic solution `ψ_1^{(m)}` to the first-order Kuramoto inhomogeneous ODE
`ψ_1'' + m² ψ_1 = π^{-1/2} cos(x) cos(m x)`. -/
noncomputable def kuramotoPsi1 (m : ℕ) (C₁ C₂ x : ℝ) : ℝ :=
  ((4 * (m : ℝ) ^ 2 - 1) * Real.sqrt π)⁻¹ *
      (2 * (m : ℝ) * Real.sin x * Real.sin ((m : ℝ) * x) + Real.cos x * Real.cos ((m : ℝ) * x)) +
    C₂ * Real.sin ((m : ℝ) * x) + C₁ * Real.cos ((m : ℝ) * x)

/-- Verification that `kuramotoPsi1 m C₁ C₂` solves the inhomogeneous ODE
`ψ_1'' + m² ψ_1 = π^{-1/2} cos(x) cos(m x)` for all `m ≥ 1` and `C₁, C₂ ∈ ℝ`. -/
theorem kuramotoPsi1_solves_ode {m : ℕ} (hm : m ≠ 0) (C₁ C₂ x : ℝ) :
    iteratedDeriv 2 (kuramotoPsi1 m C₁ C₂) x + (m : ℝ) ^ 2 * kuramotoPsi1 m C₁ C₂ x =
      (Real.sqrt π)⁻¹ * Real.cos x * Real.cos ((m : ℝ) * x) := by
  set a : ℝ := ((4 * (m : ℝ) ^ 2 - 1) * Real.sqrt π)⁻¹
  have hden : (4 * (m : ℝ) ^ 2 - 1) ≠ 0 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    nlinarith
  have hd1 : deriv (kuramotoPsi1 m C₁ C₂) = fun t ↦
      a * ((m : ℝ) * Real.cos t * Real.sin ((m : ℝ) * t) +
        (2 * (m : ℝ) ^ 2 - 1) * Real.sin t * Real.cos ((m : ℝ) * t)) +
      C₂ * (m : ℝ) * Real.cos ((m : ℝ) * t) - C₁ * (m : ℝ) * Real.sin ((m : ℝ) * t) := by
    ext t
    have hsm : HasDerivAt (fun y ↦ Real.sin ((m : ℝ) * y))
        (Real.cos ((m : ℝ) * t) * (m : ℝ)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin ((m : ℝ) * t)).comp t
        ((hasDerivAt_id t).const_mul (m : ℝ))
    have hcm : HasDerivAt (fun y ↦ Real.cos ((m : ℝ) * y))
        (-Real.sin ((m : ℝ) * t) * (m : ℝ)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos ((m : ℝ) * t)).comp t
        ((hasDerivAt_id t).const_mul (m : ℝ))
    have ht1 := (((Real.hasDerivAt_sin t).const_mul (2 * (m : ℝ))).fun_mul hsm).fun_add
      ((Real.hasDerivAt_cos t).fun_mul hcm)
    have htot := ((ht1.const_mul a).fun_add (hsm.const_mul C₂)).fun_add (hcm.const_mul C₁)
    change deriv (fun y ↦ a * (2 * (m : ℝ) * Real.sin y * Real.sin ((m : ℝ) * y) +
      Real.cos y * Real.cos ((m : ℝ) * y)) +
      C₂ * Real.sin ((m : ℝ) * y) + C₁ * Real.cos ((m : ℝ) * y)) t = _
    rw [htot.deriv]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  have hsm : HasDerivAt (fun y ↦ Real.sin ((m : ℝ) * y))
      (Real.cos ((m : ℝ) * x) * (m : ℝ)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin ((m : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (m : ℝ))
  have hcm : HasDerivAt (fun y ↦ Real.cos ((m : ℝ) * y))
      (-Real.sin ((m : ℝ) * x) * (m : ℝ)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos ((m : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (m : ℝ))
  have ht2 := (((Real.hasDerivAt_cos x).const_mul (m : ℝ)).fun_mul hsm).fun_add
    (((Real.hasDerivAt_sin x).const_mul (2 * (m : ℝ) ^ 2 - 1)).fun_mul hcm)
  have htot2 := ((ht2.const_mul a).fun_add (hcm.const_mul (C₂ * (m : ℝ)))).fun_sub
    (hsm.const_mul (C₁ * (m : ℝ)))
  rw [htot2.deriv]
  unfold kuramotoPsi1
  have ha : a * (4 * (m : ℝ) ^ 2 - 1) = (Real.sqrt π)⁻¹ := by
    simp only [a, mul_inv]
    field_simp [hden]
  calc _ = (a * (4 * (m : ℝ) ^ 2 - 1)) * (Real.cos x * Real.cos ((m : ℝ) * x)) := by ring
    _ = (Real.sqrt π)⁻¹ * Real.cos x * Real.cos ((m : ℝ) * x) := by rw [ha]; ring

/-- Second-order Kuramoto inner product `⟨ψ_0^{(m)}, H_1 ψ_1^{(m)}⟩`:
equals `-5/12` for `m = 1` and `-1 / (2 (4 m² - 1))` for `m ≥ 2` (independent of `C₁, C₂`). -/
theorem kuramoto_inner_H1_psi1 {m : ℕ} (hm : m ≠ 0) (C₁ C₂ : ℝ) :
    l2Inner (evenMode m) (kuramotoH1 (kuramotoPsi1 m C₁ C₂)) =
      if m = 1 then -(5 / 12 : ℝ) else -(1 / (2 * (4 * (m : ℝ) ^ 2 - 1))) := by
  set a : ℝ := ((4 * (m : ℝ) ^ 2 - 1) * Real.sqrt π)⁻¹
  simp only [l2Inner_def, evenMode_apply]
  unfold kuramotoH1 kuramotoPsi1
  have hEq : (fun x : ℝ ↦ (Real.sqrt π)⁻¹ * Real.cos ((m : ℝ) * x) *
      (-Real.cos x * (a * (2 * (m : ℝ) * Real.sin x * Real.sin ((m : ℝ) * x) +
        Real.cos x * Real.cos ((m : ℝ) * x)) +
        C₂ * Real.sin ((m : ℝ) * x) + C₁ * Real.cos ((m : ℝ) * x)))) =
      fun x ↦ (-((Real.sqrt π)⁻¹ * a * (2 * (m : ℝ)))) *
          (Real.cos ((m : ℝ) * x) * Real.cos (((1 : ℕ) : ℝ) * x) *
            Real.sin ((m : ℝ) * x) * Real.sin (((1 : ℕ) : ℝ) * x)) +
        (-((Real.sqrt π)⁻¹ * a)) *
          (Real.cos ((m : ℝ) * x) ^ 2 * Real.cos (((1 : ℕ) : ℝ) * x) ^ 2) +
        (-((Real.sqrt π)⁻¹ * C₂)) *
          (Real.cos ((m : ℝ) * x) * Real.cos (((1 : ℕ) : ℝ) * x) * Real.sin ((m : ℝ) * x)) +
        (-((Real.sqrt π)⁻¹ * C₁)) *
          (Real.cos ((m : ℝ) * x) ^ 2 * Real.cos (((1 : ℕ) : ℝ) * x)) := by
    ext x; simp; ring
  have hi1 : IntervalIntegrable
      (fun x : ℝ ↦ (-((Real.sqrt π)⁻¹ * a * (2 * (m : ℝ)))) *
        (Real.cos ((m : ℝ) * x) * Real.cos (((1 : ℕ) : ℝ) * x) *
          Real.sin ((m : ℝ) * x) * Real.sin (((1 : ℕ) : ℝ) * x))) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ (-((Real.sqrt π)⁻¹ * a)) *
        (Real.cos ((m : ℝ) * x) ^ 2 * Real.cos (((1 : ℕ) : ℝ) * x) ^ 2)) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi3 : IntervalIntegrable
      (fun x : ℝ ↦ (-((Real.sqrt π)⁻¹ * C₂)) *
        (Real.cos ((m : ℝ) * x) * Real.cos (((1 : ℕ) : ℝ) * x) * Real.sin ((m : ℝ) * x)))
      volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi4 : IntervalIntegrable
      (fun x : ℝ ↦ (-((Real.sqrt π)⁻¹ * C₁)) *
        (Real.cos ((m : ℝ) * x) ^ 2 * Real.cos (((1 : ℕ) : ℝ) * x))) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hEq, intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
    intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_cos_cos_sin_sin hm, integral_cos_sq_mul_cos_sq hm Nat.one_ne_zero,
    integral_cos_mul_cos_mul_sin, integral_cos_sq_mul_cos Nat.one_ne_zero]
  have h2m : 2 * m ≠ 1 := by omega
  simp only [h2m, ↓reduceIte, mul_zero, add_zero]
  have hsqrt0 : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ha_mul : (Real.sqrt π)⁻¹ * a * π = (4 * (m : ℝ) ^ 2 - 1)⁻¹ := by
    simp only [a, mul_inv]
    have hinv : (Real.sqrt π)⁻¹ * (Real.sqrt π)⁻¹ * π = 1 := by
      field_simp [hsqrt0]; rw [Real.sq_sqrt Real.pi_pos.le]
    calc (Real.sqrt π)⁻¹ * ((4 * (m : ℝ) ^ 2 - 1)⁻¹ * (Real.sqrt π)⁻¹) * π
        = (4 * (m : ℝ) ^ 2 - 1)⁻¹ * ((Real.sqrt π)⁻¹ * (Real.sqrt π)⁻¹ * π) := by ring
      _ = (4 * (m : ℝ) ^ 2 - 1)⁻¹ := by rw [hinv, mul_one]
  by_cases hm1 : m = 1
  · subst hm1
    simp only [↓reduceIte, Nat.cast_one]
    have ha1 : (Real.sqrt π)⁻¹ * a * π = (3 : ℝ)⁻¹ := by
      rw [ha_mul]; norm_num
    calc -((Real.sqrt π)⁻¹ * a * (2 * 1)) * (π / 4) + -((Real.sqrt π)⁻¹ * a) * (3 * π / 4)
        = -(5 / 4 : ℝ) * ((Real.sqrt π)⁻¹ * a * π) := by ring
      _ = -(5 / 12 : ℝ) := by rw [ha1]; ring
  · simp only [hm1, ↓reduceIte, mul_zero, zero_add]
    have hden : 4 * (m : ℝ) ^ 2 - 1 ≠ 0 := by
      have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      nlinarith
    calc -((Real.sqrt π)⁻¹ * a) * (π / 2)
        = -(1 / 2 : ℝ) * ((Real.sqrt π)⁻¹ * a * π) := by ring
      _ = -(1 / (2 * (4 * (m : ℝ) ^ 2 - 1))) := by rw [ha_mul]; field_simp [hden]

/-- Second-order Kuramoto inner product `⟨ψ_0^{(m)}, H_2 ψ_0^{(m)}⟩`:
equals `-1/4` for `m = 1` and `-1/2` for `m ≥ 2`. -/
theorem kuramoto_inner_H2_psi0 {m : ℕ} (hm : m ≠ 0) :
    l2Inner (evenMode m) (kuramotoH2 (evenMode m)) =
      if m = 1 then -(1 / 4 : ℝ) else -(1 / 2 : ℝ) := by
  unfold kuramotoH2
  simp only [l2Inner_def, evenMode_apply]
  have hEq : (fun x : ℝ ↦ (Real.sqrt π)⁻¹ * Real.cos ((m : ℝ) * x) *
      (-Real.sin x ^ 2 * ((Real.sqrt π)⁻¹ * Real.cos ((m : ℝ) * x)))) =
      fun x ↦ -(((Real.sqrt π)⁻¹) ^ 2) *
        (Real.cos ((m : ℝ) * x) ^ 2 * Real.sin (((1 : ℕ) : ℝ) * x) ^ 2) := by
    ext x; simp; ring
  rw [hEq, intervalIntegral.integral_const_mul, integral_cos_sq_mul_sin_sq hm Nat.one_ne_zero,
    inv_pow, Real.sq_sqrt Real.pi_pos.le]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  split_ifs <;> field_simp [hpi]

/-- Second-order Kuramoto eigenvalue correction `E_2 = ⟨ψ_0^{(m)}, H_1 ψ_1^{(m)} + H_2 ψ_0^{(m)}⟩`:
equals `-2/3` for `m = 1` (giving `E = -1 - (2/3) δ²`) and
`-1 / (2 (4 m² - 1)) - 1 / 2` for `m ≥ 2`. -/
theorem kuramoto_E2 {m : ℕ} (hm : m ≠ 0) (C₁ C₂ : ℝ) :
    l2Inner (evenMode m) (fun x ↦ kuramotoH1 (kuramotoPsi1 m C₁ C₂) x + kuramotoH2 (evenMode m) x) =
      if m = 1 then -(2 / 3 : ℝ) else -(1 / (2 * (4 * (m : ℝ) ^ 2 - 1))) - 1 / 2 := by
  have hadd : l2Inner (evenMode m)
      (fun x ↦ kuramotoH1 (kuramotoPsi1 m C₁ C₂) x + kuramotoH2 (evenMode m) x) =
      l2Inner (evenMode m) (kuramotoH1 (kuramotoPsi1 m C₁ C₂)) +
        l2Inner (evenMode m) (kuramotoH2 (evenMode m)) := by
    simp only [l2Inner_def]
    have h1 : (fun x ↦ evenMode m x *
        (kuramotoH1 (kuramotoPsi1 m C₁ C₂) x + kuramotoH2 (evenMode m) x)) =
        fun x ↦ evenMode m x * kuramotoH1 (kuramotoPsi1 m C₁ C₂) x +
          evenMode m x * kuramotoH2 (evenMode m) x := by ext x; ring
    have hc1 : Continuous (fun x ↦ evenMode m x * kuramotoH1 (kuramotoPsi1 m C₁ C₂) x) := by
      unfold kuramotoH1 kuramotoPsi1; simp only [evenMode_apply]; fun_prop
    have hc2 : Continuous (fun x ↦ evenMode m x * kuramotoH2 (evenMode m) x) := by
      unfold kuramotoH2; simp only [evenMode_apply]; fun_prop
    rw [h1, intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  rw [hadd, kuramoto_inner_H1_psi1 hm C₁ C₂, kuramoto_inner_H2_psi0 hm]
  split_ifs <;> ring

/-! ### Rayleigh–Schrödinger eigenvalue projection wiring -/

/-- Additivity of `l2Inner` in the second argument for continuous functions on `ℝ`. -/
theorem l2Inner_add_right {f g₁ g₂ : ℝ → ℝ} (hf : Continuous f)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    l2Inner f (fun x ↦ g₁ x + g₂ x) = l2Inner f g₁ + l2Inner f g₂ := by
  simp only [l2Inner_def]
  have hmul : (fun x ↦ f x * (g₁ x + g₂ x)) = fun x ↦ f x * g₁ x + f x * g₂ x := by
    ext x; ring
  have hi1 : IntervalIntegrable (fun x ↦ f x * g₁ x) volume 0 (2 * π) :=
    (Continuous.mul hf hg₁).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ f x * g₂ x) volume 0 (2 * π) :=
    (Continuous.mul hf hg₂).intervalIntegrable _ _
  rw [hmul, intervalIntegral.integral_add hi1 hi2]

/-- For a symmetric multiplication perturbation `H_1 f(x) = v(x) f(x)`, any two `C²`
`2π`-periodic solutions `ψ₁, φ₁` of the inhomogeneous first-order equation
`f''(x) + v(x) ψ₀(x) = E₀ f(x)` share the same inner product `⟨ψ₀, v ψ₁⟩ = ⟨ψ₀, v φ₁⟩`. -/
theorem l2Inner_mul_perturbation_order_one_eq {E₀ : ℝ} {v ψ₀ ψ₁ φ₁ : ℝ → ℝ}
    (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₁per : Function.Periodic ψ₁ (2 * π))
    (hφ₁ : ContDiff ℝ 2 φ₁) (hφ₁per : Function.Periodic φ₁ (2 * π))
    (hψ₁_eq : ∀ x, iteratedDeriv 2 ψ₁ x + v x * ψ₀ x = E₀ * ψ₁ x)
    (hφ₁_eq : ∀ x, iteratedDeriv 2 φ₁ x + v x * ψ₀ x = E₀ * φ₁ x) :
    l2Inner ψ₀ (fun x ↦ v x * ψ₁ x) = l2Inner ψ₀ (fun x ↦ v x * φ₁ x) := by
  have hψ₁2 : Continuous (iteratedDeriv 2 ψ₁) := hψ₁.continuous_iteratedDeriv 2 le_rfl
  have hφ₁2 : Continuous (iteratedDeriv 2 φ₁) := hφ₁.continuous_iteratedDeriv 2 le_rfl
  have hLHS : l2Inner ψ₀ (fun x ↦ v x * ψ₁ x) =
      E₀ * l2Inner φ₁ ψ₁ - l2Inner (iteratedDeriv 2 φ₁) ψ₁ := by
    simp only [l2Inner_def]
    have hpt : (fun x ↦ ψ₀ x * (v x * ψ₁ x)) =
        fun x ↦ E₀ * (φ₁ x * ψ₁ x) - iteratedDeriv 2 φ₁ x * ψ₁ x := by
      ext x
      have hx : v x * ψ₀ x = E₀ * φ₁ x - iteratedDeriv 2 φ₁ x := by linarith [hφ₁_eq x]
      calc ψ₀ x * (v x * ψ₁ x) = (v x * ψ₀ x) * ψ₁ x := by ring
        _ = (E₀ * φ₁ x - iteratedDeriv 2 φ₁ x) * ψ₁ x := by rw [hx]
        _ = E₀ * (φ₁ x * ψ₁ x) - iteratedDeriv 2 φ₁ x * ψ₁ x := by ring
    have hi1 : IntervalIntegrable (fun x ↦ E₀ * (φ₁ x * ψ₁ x)) volume 0 (2 * π) :=
      ((hφ₁.continuous.mul hψ₁.continuous).const_mul E₀).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x ↦ iteratedDeriv 2 φ₁ x * ψ₁ x) volume 0 (2 * π) :=
      (hφ₁2.mul hψ₁.continuous).intervalIntegrable _ _
    rw [hpt, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
  have hRHS : l2Inner ψ₀ (fun x ↦ v x * φ₁ x) =
      E₀ * l2Inner φ₁ ψ₁ - l2Inner φ₁ (iteratedDeriv 2 ψ₁) := by
    simp only [l2Inner_def]
    have hpt : (fun x ↦ ψ₀ x * (v x * φ₁ x)) =
        fun x ↦ E₀ * (φ₁ x * ψ₁ x) - φ₁ x * iteratedDeriv 2 ψ₁ x := by
      ext x
      have hx : v x * ψ₀ x = E₀ * ψ₁ x - iteratedDeriv 2 ψ₁ x := by linarith [hψ₁_eq x]
      calc ψ₀ x * (v x * φ₁ x) = φ₁ x * (v x * ψ₀ x) := by ring
        _ = φ₁ x * (E₀ * ψ₁ x - iteratedDeriv 2 ψ₁ x) := by rw [hx]
        _ = E₀ * (φ₁ x * ψ₁ x) - φ₁ x * iteratedDeriv 2 ψ₁ x := by ring
    have hi1 : IntervalIntegrable (fun x ↦ E₀ * (φ₁ x * ψ₁ x)) volume 0 (2 * π) :=
      ((hφ₁.continuous.mul hψ₁.continuous).const_mul E₀).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x ↦ φ₁ x * iteratedDeriv 2 ψ₁ x) volume 0 (2 * π) :=
      (hφ₁.continuous.mul hψ₁2).intervalIntegrable _ _
    rw [hpt, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
  rw [hLHS, hRHS, l2Inner_iteratedDeriv_two_symm hφ₁ hφ₁per hψ₁ hψ₁per]

/-- Any `C²` `2π`-periodic solution `(ψ₁, E₁)` of the first-order Kuramoto Rayleigh–Schrödinger
equation around `evenMode m` (`m ≠ 0`) satisfies `E₁ = 0`. -/
theorem kuramoto_order_one_eigenvalue {m : ℕ} (hm : m ≠ 0) {E₁ : ℝ} {ψ₁ : ℝ → ℝ}
    (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₁per : Function.Periodic ψ₁ (2 * π))
    (hord1 : ∀ x,
      iteratedDeriv 2 ψ₁ x + kuramotoH1 (evenMode m) x =
        -((m : ℝ) ^ 2) * ψ₁ x + E₁ * evenMode m x) :
    E₁ = 0 := by
  have hproj := perturbation_order_one_proj (contDiff_evenMode m) (evenMode_periodic m)
    hψ₁ hψ₁per (by unfold kuramotoH1; simp only [evenMode_apply]; fun_prop)
    (iteratedDeriv_two_evenMode m) (l2Inner_evenMode_self hm) hord1
  rw [hproj, kuramoto_E1_eq_zero]

/-- For `m ≠ 0`, `kuramotoPsi1 m C₁ C₂` is `C^∞`, `2π`-periodic, and solves the first-order
Kuramoto Rayleigh–Schrödinger equation around `evenMode m` with `E₁ = 0`. -/
theorem kuramotoPsi1_solves_order_one {m : ℕ} (hm : m ≠ 0) (C₁ C₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (kuramotoPsi1 m C₁ C₂) ∧
      Function.Periodic (kuramotoPsi1 m C₁ C₂) (2 * π) ∧
      ∀ x, iteratedDeriv 2 (kuramotoPsi1 m C₁ C₂) x + kuramotoH1 (evenMode m) x =
        -((m : ℝ) ^ 2) * kuramotoPsi1 m C₁ C₂ x := by
  refine ⟨by unfold kuramotoPsi1; fun_prop, fun x ↦ ?_, fun x ↦ ?_⟩
  · unfold kuramotoPsi1
    have hm2pi : (m : ℝ) * (x + 2 * π) = (m : ℝ) * x + (m : ℝ) * (2 * π) := by ring
    rw [Real.sin_add_two_pi, Real.cos_add_two_pi, hm2pi,
      Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]
  · have hode := kuramotoPsi1_solves_ode hm C₁ C₂ x
    unfold kuramotoH1
    rw [evenMode_apply]
    linarith

/-- Any `C²` `2π`-periodic solutions `ψ₁, ψ₂` of the first- and second-order Kuramoto
Rayleigh–Schrödinger equations around `evenMode m` (`m ≠ 0`) have `E₁ = 0` and
`E₂ = -2/3` for `m = 1` or `E₂ = -1 / (2 (4 m² - 1)) - 1 / 2` for `m ≠ 1`. -/
theorem kuramoto_order_two_eigenvalue {m : ℕ} (hm : m ≠ 0) {E₁ E₂ : ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₁per : Function.Periodic ψ₁ (2 * π))
    (hψ₂ : ContDiff ℝ 2 ψ₂) (hψ₂per : Function.Periodic ψ₂ (2 * π))
    (hord1 : ∀ x,
      iteratedDeriv 2 ψ₁ x + kuramotoH1 (evenMode m) x =
        -((m : ℝ) ^ 2) * ψ₁ x + E₁ * evenMode m x)
    (hord2 : ∀ x,
      iteratedDeriv 2 ψ₂ x + kuramotoH1 ψ₁ x + kuramotoH2 (evenMode m) x =
        -((m : ℝ) ^ 2) * ψ₂ x + E₁ * ψ₁ x + E₂ * evenMode m x) :
    E₁ = 0 ∧
      E₂ = if m = 1 then -(2 / 3 : ℝ) else -(1 / (2 * (4 * (m : ℝ) ^ 2 - 1))) - 1 / 2 := by
  have hE1 : E₁ = 0 := kuramoto_order_one_eigenvalue hm hψ₁ hψ₁per hord1
  refine ⟨hE1, ?_⟩
  have hord1' : ∀ x, iteratedDeriv 2 ψ₁ x + (-Real.cos x) * evenMode m x =
      -((m : ℝ) ^ 2) * ψ₁ x := fun x ↦ by
    have h := hord1 x
    unfold kuramotoH1 at h
    rw [hE1] at h
    linarith
  have hord2' : ∀ x,
      iteratedDeriv 2 ψ₂ x + kuramotoH1 ψ₁ x + kuramotoH2 (evenMode m) x =
        -((m : ℝ) ^ 2) * ψ₂ x + E₂ * evenMode m x := fun x ↦ by
    have h := hord2 x
    rw [hE1] at h
    linarith
  obtain ⟨hφ₁_smooth, hφ₁_per, hφ₁_ord1⟩ := kuramotoPsi1_solves_order_one hm 0 0
  have hφ₁_ord1' : ∀ x,
      iteratedDeriv 2 (kuramotoPsi1 m 0 0) x + (-Real.cos x) * evenMode m x =
        -((m : ℝ) ^ 2) * kuramotoPsi1 m 0 0 x := fun x ↦ by
    simpa [kuramotoH1] using hφ₁_ord1 x
  have hE2_proj : E₂ = l2Inner (evenMode m)
      (fun x ↦ kuramotoH1 ψ₁ x + kuramotoH2 (evenMode m) x) :=
    perturbation_order_two_proj (contDiff_evenMode m) (evenMode_periodic m)
      hψ₂ hψ₂per (by unfold kuramotoH1; exact continuous_cos.neg.mul hψ₁.continuous)
      (by unfold kuramotoH2; simp only [evenMode_apply]; fun_prop)
      (iteratedDeriv_two_evenMode m) (l2Inner_evenMode_self hm) hord2'
  have hH1_eq : l2Inner (evenMode m) (kuramotoH1 ψ₁) =
      l2Inner (evenMode m) (kuramotoH1 (kuramotoPsi1 m 0 0)) :=
    l2Inner_mul_perturbation_order_one_eq hψ₁ hψ₁per
      (hφ₁_smooth.of_le (by norm_num)) hφ₁_per hord1' hφ₁_ord1'
  rw [hE2_proj,
    l2Inner_add_right (continuous_evenMode m)
      (by unfold kuramotoH1; exact continuous_cos.neg.mul hψ₁.continuous)
      (by unfold kuramotoH2; simp only [evenMode_apply]; fun_prop),
    hH1_eq,
    ← l2Inner_add_right (continuous_evenMode m)
      (by unfold kuramotoH1; exact continuous_cos.neg.mul hφ₁_smooth.continuous)
      (by unfold kuramotoH2; simp only [evenMode_apply]; fun_prop),
    kuramoto_E2 hm 0 0]

end Papers.arxiv_2406_04884
