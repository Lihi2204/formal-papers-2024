module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedetta Bertoli, Benjamin D. Goddard,
   Grigorios A. Pavliotis, "Stability of stationary states for mean field models with
   multichromatic interaction potentials", arXiv:2406.04884 (v3),
   https://arxiv.org/abs/2406.04884v3. Original paper copyright (c) 2025 the author(s), licensed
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
import Papers.arxiv_2406_04884.KuramotoPerturb
import Papers.arxiv_2406_04884.TrigIntegrals

/-!
# Perturbation Theory for Higher-Order Harmonic Potentials

Formalization of Section 4.2 of Bertoli–Goddard–Pavliotis: second-order Rayleigh–Schrödinger
eigenvalue perturbation theory for the higher-order harmonic potential `W(x) = -cos(n x)`,
including the quadratic exponential truncation of the self-consistency equation near `β_c = 2`,
first- and second-order eigenvalue corrections, and formal verifications of two arithmetic
discrepancies in `arXiv:2406.04884v3` (lines 1016 and 1106).

## Main declarations

- `groundStatePotential_harmonic`, `harmonic_trunc_num`, `harmonic_trunc_den`,
  `harmonic_truncated_selfConsistency_root`
- `harmonicPerturbOp`, `harmonicPerturbOp_eq_shifted_groundState`, `harmonicPerturbOp_asymp`
- `harmonic_E1`, `harmonic_E_order1_even`, `harmonic_order_one_eigenvalue`,
  `harmonicPsi1_solves_ode`, `harmonicPsi1_solves_order_one`,
  `harmonic_inner_H1_psi1`, `harmonic_inner_H2_psi0`, `harmonic_E2`,
  `harmonic_order_two_eigenvalue`
- `harmonic_E2_line1016_counterexample`, `harmonic_E2_line1106_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2406.04884v3`):
  Section 4.2 (lines 930–1109).

## Formalization Notes

- Section 4.2, lines 1016 and 1106: for `m = n ≥ 1`, `E_2 = -5 n² / 12 - n² / 4 = -2 n² / 3`
  (discrepancy with `+2 n² / 3` on line 1016 and `-n² / 6` on line 1106).
-/

@[expose] public section

namespace Papers.arxiv_2406_04884

open Real MeasureTheory Filter Asymptotics
open scoped Topology

/-! ### Section 4.2: Higher-order harmonic potential `W(x) = -cos(n x)` -/

/-- Ground-state Schrödinger potential for the higher-harmonic effective potential
`U(x) = -r cos(n x)`:
`Φ(x) = (n²/2) ((β²/2) r² sin²(n x) - β r cos(n x))`. -/
theorem groundStatePotential_harmonic (β r : ℝ) (n : ℕ) (x : ℝ) :
    groundStatePotential β (fun t ↦ -r * Real.cos ((n : ℝ) * t)) x =
      ((n : ℝ) ^ 2 / 2) *
        ((β ^ 2 / 2) * r ^ 2 * Real.sin ((n : ℝ) * x) ^ 2 -
          β * r * Real.cos ((n : ℝ) * x)) := by
  have hd1 : ∀ t, deriv (fun s ↦ -r * Real.cos ((n : ℝ) * s)) t =
      (n : ℝ) * r * Real.sin ((n : ℝ) * t) := fun t ↦ by
    have hcos : HasDerivAt (fun s ↦ Real.cos ((n : ℝ) * s))
        (-Real.sin ((n : ℝ) * t) * (n : ℝ)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos ((n : ℝ) * t)).comp t
        ((hasDerivAt_id t).const_mul (n : ℝ))
    rw [(hcos.const_mul (-r)).deriv]; ring
  have hd2 : iteratedDeriv 2 (fun t ↦ -r * Real.cos ((n : ℝ) * t)) x =
      (n : ℝ) ^ 2 * r * Real.cos ((n : ℝ) * x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
    have hsin : HasDerivAt (fun s ↦ Real.sin ((n : ℝ) * s))
        (Real.cos ((n : ℝ) * x) * (n : ℝ)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin ((n : ℝ) * x)).comp x
        ((hasDerivAt_id x).const_mul (n : ℝ))
    rw [(hsin.const_mul ((n : ℝ) * r)).deriv]; ring
  rw [groundStatePotential_apply, hd1 x, hd2]; ring

/-- Translation by `π / n` conjugates the ground-state harmonic Schrödinger operator
`f'' - (n²/2)((β²/2) r² sin²(n x) - β r cos(n x)) f` to the `+ β r cos(n x)` form in Section 4.2
(preserving all eigenvalues). -/
theorem harmonicPerturbOp_shift_equiv {n : ℕ} (hn : n ≠ 0) (β r : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (x : ℝ) :
    schrodingerOp
        (fun t ↦ ((n : ℝ) ^ 2 / 2) *
          ((β ^ 2 / 2) * r ^ 2 * Real.sin ((n : ℝ) * t) ^ 2 + β * r * Real.cos ((n : ℝ) * t)))
        (fun t ↦ f (t + π / (n : ℝ))) x =
      schrodingerOp (groundStatePotential β (fun t ↦ -r * Real.cos ((n : ℝ) * t))) f
        (x + π / (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : ∀ t, deriv (fun s ↦ f (s + π / (n : ℝ))) t = deriv f (t + π / (n : ℝ)) := fun t ↦ by
    simpa [Function.comp_def] using
      ((hf.differentiable (by norm_num) (t + π / (n : ℝ))).hasDerivAt.comp t
        ((hasDerivAt_id t).add_const (π / (n : ℝ)))).deriv
  have h2 : iteratedDeriv 2 (fun t ↦ f (t + π / (n : ℝ))) x =
      iteratedDeriv 2 f (x + π / (n : ℝ)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, funext h1]
    have h2' : ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) f := by convert hf using 1; norm_num
    have hf' : Differentiable ℝ (deriv f) :=
      (contDiff_succ_iff_deriv.mp h2').2.2.differentiable one_ne_zero
    simpa [Function.comp_def] using
      ((hf' (x + π / (n : ℝ))).hasDerivAt.comp x
        ((hasDerivAt_id x).add_const (π / (n : ℝ)))).deriv
  rw [schrodingerOp_apply, schrodingerOp_apply, groundStatePotential_harmonic, h2]
  have harg : (n : ℝ) * (x + π / (n : ℝ)) = (n : ℝ) * x + π := by field_simp [hn']
  rw [harg, Real.cos_add_pi, Real.sin_add_pi]
  ring

/-- Quadratic exponential truncation numerator integral for `W(x) = -cos(n x)`:
`∫_0^{2π} cos(n x) (1 + β r cos(n x) + (β r)²/2 cos²(n x)) dx = β r π`. -/
theorem harmonic_trunc_num {n : ℕ} (hn : n ≠ 0) (β r : ℝ) :
    ∫ x in (0 : ℝ)..(2 * π),
      Real.cos ((n : ℝ) * x) *
        (1 + β * r * Real.cos ((n : ℝ) * x) + (β * r) ^ 2 / 2 * Real.cos ((n : ℝ) * x) ^ 2) =
      β * r * π := by
  have hEq : (fun x : ℝ ↦ Real.cos ((n : ℝ) * x) *
      (1 + β * r * Real.cos ((n : ℝ) * x) + (β * r) ^ 2 / 2 * Real.cos ((n : ℝ) * x) ^ 2)) =
      fun x ↦ Real.cos ((n : ℝ) * x) + (β * r) * Real.cos ((n : ℝ) * x) ^ 2 +
        ((β * r) ^ 2 / 2) * Real.cos ((n : ℝ) * x) ^ 3 := by ext x; ring
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ Real.cos ((n : ℝ) * x)) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ (β * r) * Real.cos ((n : ℝ) * x) ^ 2)
      volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi3 : IntervalIntegrable (fun x : ℝ ↦ ((β * r) ^ 2 / 2) * Real.cos ((n : ℝ) * x) ^ 3)
      volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hEq, intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_nat_mul hn, integral_cos_sq_nat_mul hn, integral_cos_cube_nat_mul hn]
  ring

/-- Quadratic exponential truncation denominator integral for `W(x) = -cos(n x)`:
`∫_0^{2π} (1 + β r cos(n x) + (β r)²/2 cos²(n x)) dx = 2π + (β² / 2) r² π`. -/
theorem harmonic_trunc_den {n : ℕ} (hn : n ≠ 0) (β r : ℝ) :
    ∫ x in (0 : ℝ)..(2 * π),
      (1 + β * r * Real.cos ((n : ℝ) * x) + (β * r) ^ 2 / 2 * Real.cos ((n : ℝ) * x) ^ 2) =
      2 * π + β ^ 2 / 2 * r ^ 2 * π := by
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ β * r * Real.cos ((n : ℝ) * x)) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi3 : IntervalIntegrable (fun x : ℝ ↦ (β * r) ^ 2 / 2 * Real.cos ((n : ℝ) * x) ^ 2)
      volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_nat_mul hn, integral_cos_sq_nat_mul hn]
  ring

/-- Exact positive root of the quadratic exponential truncation of the self-consistency equation
at `β = 2(1 + ε)` (`ε > 0`): `r = (β r π) / (2π + (β²/2) r² π) ↔ r = √ε / (1 + ε)`. -/
theorem harmonic_truncated_selfConsistency_root {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    let β := 2 * (1 + ε)
    r = (β * r * π) / (2 * π + β ^ 2 / 2 * r ^ 2 * π) ↔ r = Real.sqrt ε / (1 + ε) := by
  intro β
  have h1ε : 0 < 1 + ε := by linarith
  have hden : 0 < 2 * π + β ^ 2 / 2 * r ^ 2 * π := by positivity
  have hpi : (0 : ℝ) < π := Real.pi_pos
  constructor
  · intro h
    rw [eq_div_iff hden.ne'] at h
    have hsq : ((1 + ε) * r) ^ 2 = ε := by
      have hmul : r * π * (2 + β ^ 2 / 2 * r ^ 2 - β) = 0 := by linarith
      have hfactor : 2 + β ^ 2 / 2 * r ^ 2 - β = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (mul_pos hr hpi).ne'
      simp only [β] at hfactor
      nlinarith
    have hsqrt : (1 + ε) * r = Real.sqrt ε := by
      have hnn : 0 ≤ (1 + ε) * r := by positivity
      rw [← Real.sqrt_sq hnn, hsq]
    rw [eq_div_iff h1ε.ne', mul_comm]
    exact hsqrt
  · intro h
    rw [h, eq_div_iff (by positivity)]
    have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    simp only [β]
    field_simp [h1ε.ne']
    nlinarith [hsq]

/-! ### Perturbation operators and eigenvalue corrections -/

/-- First-order harmonic perturbation operator `H_1^{(n)} f(x) = -n² cos(n x) f(x)`. -/
noncomputable def harmonicH1 (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -((n : ℝ) ^ 2) * Real.cos ((n : ℝ) * x) * f x

/-- Second-order harmonic perturbation operator `H_2^{(n)} f(x) = -n² sin²(n x) f(x)`. -/
noncomputable def harmonicH2 (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -((n : ℝ) ^ 2) * Real.sin ((n : ℝ) * x) ^ 2 * f x

/-- Truncated perturbed higher-harmonic Schrödinger operator
`H^{(n)}(δ) f(x) = f''(x) + δ H_1^{(n)} f(x) + δ² H_2^{(n)} f(x)`. -/
noncomputable def harmonicPerturbOp (n : ℕ) (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 2 f x + δ * harmonicH1 n f x + δ ^ 2 * harmonicH2 n f x

/-- Pointwise evaluation of `harmonicPerturbOp`. -/
theorem harmonicPerturbOp_apply (n : ℕ) (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    harmonicPerturbOp n δ f x =
      iteratedDeriv 2 f x + δ * harmonicH1 n f x + δ ^ 2 * harmonicH2 n f x := rfl

/-- At the quadratic-truncation root `r = δ / (1 + δ²)` and `β = 2(1 + δ²)`, translating the
higher-harmonic ground-state potential by `π / n` (`n ≠ 0`) produces `harmonicPerturbOp n δ`
identically (with zero remainder). -/
theorem harmonicPerturbOp_eq_shifted_groundState {n : ℕ} (hn : n ≠ 0) (δ : ℝ)
    (f : ℝ → ℝ) (x : ℝ) :
    schrodingerOp
      (fun y ↦ groundStatePotential (2 * (1 + δ ^ 2))
        (fun t ↦ -(δ / (1 + δ ^ 2)) * Real.cos ((n : ℝ) * t)) (y + π / (n : ℝ))) f x =
      harmonicPerturbOp n δ f x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1δ : 1 + δ ^ 2 ≠ 0 := by positivity
  have harg : (n : ℝ) * (x + π / (n : ℝ)) = (n : ℝ) * x + π := by field_simp [hn']
  rw [schrodingerOp_apply, groundStatePotential_harmonic, harg, Real.cos_add_pi, Real.sin_add_pi,
    harmonicPerturbOp_apply]
  unfold harmonicH1 harmonicH2
  field_simp [h1δ]
  ring

/-- At the square-root approximation `r(δ) = √(1 - 2 / (2(1 + δ²)))` and `β = 2(1 + δ²)`,
translating the higher-harmonic ground-state potential by `π / n` (`n ≠ 0`) yields
`harmonicPerturbOp n δ f x + O(δ³)` as `δ → 0⁺`. -/
theorem harmonicPerturbOp_asymp {n : ℕ} (hn : n ≠ 0) (f : ℝ → ℝ) (x : ℝ) :
    (fun δ : ℝ ↦
      schrodingerOp
        (fun y ↦ groundStatePotential (2 * (1 + δ ^ 2))
          (fun t ↦ -Real.sqrt (1 - 2 / (2 * (1 + δ ^ 2))) * Real.cos ((n : ℝ) * t))
          (y + π / (n : ℝ))) f x -
      harmonicPerturbOp n δ f x)
    =O[𝓝[>] (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 3) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have harg : (n : ℝ) * (x + π / (n : ℝ)) = (n : ℝ) * x + π := by field_simp [hn']
  have hEq : (fun δ : ℝ ↦
      schrodingerOp
        (fun y ↦ groundStatePotential (2 * (1 + δ ^ 2))
          (fun t ↦ -Real.sqrt (1 - 2 / (2 * (1 + δ ^ 2))) * Real.cos ((n : ℝ) * t))
          (y + π / (n : ℝ))) f x -
      harmonicPerturbOp n δ f x) =
      fun δ : ℝ ↦
        (-((n : ℝ) ^ 2) * Real.cos ((n : ℝ) * x) * f x) *
          ((1 + δ ^ 2) * Real.sqrt (1 - 2 / (2 * (1 + δ ^ 2))) - δ) +
        (-((n : ℝ) ^ 2) * Real.sin ((n : ℝ) * x) ^ 2 * f x) *
          (((1 + δ ^ 2) * Real.sqrt (1 - 2 / (2 * (1 + δ ^ 2)))) ^ 2 - δ ^ 2) := by
    ext δ
    rw [schrodingerOp_apply, groundStatePotential_harmonic, harg, Real.cos_add_pi, Real.sin_add_pi,
      harmonicPerturbOp_apply]
    unfold harmonicH1 harmonicH2
    ring
  rw [hEq]
  exact (kuramoto_coeff_asymp.const_mul_left _).add
    (kuramoto_coeff_sq_asymp.const_mul_left _)

/-- First-order eigenvalue correction `E_1 = ⟨ψ_0^{(m)}, H_1^{(n)} ψ_0^{(m)}⟩` for
`W(x) = -cos(n x)`: equals `-n²/2` if `2 m = n` and `0` otherwise. -/
theorem harmonic_E1 {m n : ℕ} (hn : n ≠ 0) :
    l2Inner (evenMode m) (harmonicH1 n (evenMode m)) =
      if 2 * m = n then -((n : ℝ) ^ 2 / 2) else 0 := by
  unfold harmonicH1
  simp only [l2Inner_def, evenMode_apply]
  have hEq : (fun x : ℝ ↦ (Real.sqrt π)⁻¹ * Real.cos ((m : ℝ) * x) *
      (-((n : ℝ) ^ 2) * Real.cos ((n : ℝ) * x) *
        ((Real.sqrt π)⁻¹ * Real.cos ((m : ℝ) * x)))) =
      fun x ↦ -((n : ℝ) ^ 2 * ((Real.sqrt π)⁻¹) ^ 2) *
        (Real.cos ((m : ℝ) * x) ^ 2 * Real.cos ((n : ℝ) * x)) := by ext x; ring
  rw [hEq, intervalIntegral.integral_const_mul, integral_cos_sq_mul_cos hn, inv_pow,
    Real.sq_sqrt Real.pi_pos.le]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  split_ifs
  · field_simp [hpi]
  · ring

/-- When `n = 2 m` is even, the first-order perturbed eigenvalue equals
`-n² / 2 * (1/2 + δ)`. -/
theorem harmonic_E_order1_even {m : ℕ} (δ : ℝ) :
    -((m : ℝ) ^ 2) + δ * (-(((2 * m : ℕ) : ℝ) ^ 2 / 2)) =
      -(((2 * m : ℕ) : ℝ) ^ 2 / 2) * (1 / 2 + δ) := by
  push_cast; ring

/-- Explicit periodic solution `ψ_1` to `ψ_1'' + m² ψ_1 = π^{-1/2} n² cos(n x) cos(m x)`
when `2 m ≠ n`. -/
noncomputable def harmonicPsi1 (n m : ℕ) (C₁ C₂ x : ℝ) : ℝ :=
  -((Real.sqrt π)⁻¹ / ((n : ℝ) ^ 2 - 4 * (m : ℝ) ^ 2)) *
      (2 * (m : ℝ) * (n : ℝ) * Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) +
        (n : ℝ) ^ 2 * Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x)) +
    C₂ * Real.sin ((m : ℝ) * x) + C₁ * Real.cos ((m : ℝ) * x)

/-- Verification that `harmonicPsi1 n m C₁ C₂` solves the first-order ODE
`ψ_1'' + m² ψ_1 = π^{-1/2} n² cos(n x) cos(m x)` whenever `2 m ≠ n`. -/
theorem harmonicPsi1_solves_ode {n m : ℕ} (h2m : 2 * m ≠ n) (C₁ C₂ x : ℝ) :
    iteratedDeriv 2 (harmonicPsi1 n m C₁ C₂) x + (m : ℝ) ^ 2 * harmonicPsi1 n m C₁ C₂ x =
      (Real.sqrt π)⁻¹ * (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) := by
  set c : ℝ := -((Real.sqrt π)⁻¹ / ((n : ℝ) ^ 2 - 4 * (m : ℝ) ^ 2))
  have hden : (n : ℝ) ^ 2 - 4 * (m : ℝ) ^ 2 ≠ 0 := by
    intro h0
    have hfac : ((n : ℝ) - 2 * (m : ℝ)) * ((n : ℝ) + 2 * (m : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · have : (n : ℝ) = 2 * (m : ℝ) := by linarith
      exact h2m (by exact_mod_cast this.symm)
    · have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hmn0 : (m : ℝ) = 0 ∧ (n : ℝ) = 0 := ⟨by linarith, by linarith⟩
      exact h2m (by
        have hm' : m = 0 := by exact_mod_cast hmn0.1
        have hn' : n = 0 := by exact_mod_cast hmn0.2
        omega)
  have hd1 : deriv (harmonicPsi1 n m C₁ C₂) = fun t ↦
      c * ((2 * (m : ℝ) ^ 2 * (n : ℝ) - (n : ℝ) ^ 3) * Real.cos ((m : ℝ) * t) *
            Real.sin ((n : ℝ) * t) +
          (m : ℝ) * (n : ℝ) ^ 2 * Real.sin ((m : ℝ) * t) * Real.cos ((n : ℝ) * t)) +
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
    have hsn : HasDerivAt (fun y ↦ Real.sin ((n : ℝ) * y))
        (Real.cos ((n : ℝ) * t) * (n : ℝ)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin ((n : ℝ) * t)).comp t
        ((hasDerivAt_id t).const_mul (n : ℝ))
    have hcn : HasDerivAt (fun y ↦ Real.cos ((n : ℝ) * y))
        (-Real.sin ((n : ℝ) * t) * (n : ℝ)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos ((n : ℝ) * t)).comp t
        ((hasDerivAt_id t).const_mul (n : ℝ))
    have ht1 := ((hsm.const_mul (2 * (m : ℝ) * (n : ℝ))).fun_mul hsn).fun_add
      ((hcm.const_mul ((n : ℝ) ^ 2)).fun_mul hcn)
    have htot := ((ht1.const_mul c).fun_add (hsm.const_mul C₂)).fun_add (hcm.const_mul C₁)
    change deriv (fun y ↦ c * (2 * (m : ℝ) * (n : ℝ) * Real.sin ((m : ℝ) * y) *
      Real.sin ((n : ℝ) * y) + (n : ℝ) ^ 2 * Real.cos ((m : ℝ) * y) * Real.cos ((n : ℝ) * y)) +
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
  have hsn : HasDerivAt (fun y ↦ Real.sin ((n : ℝ) * y))
      (Real.cos ((n : ℝ) * x) * (n : ℝ)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin ((n : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (n : ℝ))
  have hcn : HasDerivAt (fun y ↦ Real.cos ((n : ℝ) * y))
      (-Real.sin ((n : ℝ) * x) * (n : ℝ)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos ((n : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (n : ℝ))
  have ht2 := ((hcm.const_mul (2 * (m : ℝ) ^ 2 * (n : ℝ) - (n : ℝ) ^ 3)).fun_mul hsn).fun_add
    ((hsm.const_mul ((m : ℝ) * (n : ℝ) ^ 2)).fun_mul hcn)
  have htot2 := ((ht2.const_mul c).fun_add (hcm.const_mul (C₂ * (m : ℝ)))).fun_sub
    (hsm.const_mul (C₁ * (m : ℝ)))
  rw [htot2.deriv]
  unfold harmonicPsi1
  have hc : -c * ((n : ℝ) ^ 2 - 4 * (m : ℝ) ^ 2) = (Real.sqrt π)⁻¹ := by
    simp only [c]; field_simp [hden]
  calc _ = (-c * ((n : ℝ) ^ 2 - 4 * (m : ℝ) ^ 2)) *
        ((n : ℝ) ^ 2 * Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x)) := by ring
    _ = (Real.sqrt π)⁻¹ * (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) := by
          rw [hc]; ring

/-- Second-order harmonic inner product `⟨ψ_0^{(m)}, H_1^{(n)} ψ_1⟩` when `2 m ≠ n`:
equals `-5 n² / 12` if `m = n` and `n⁴ / (2 (n² - 4 m²))` if `m ≠ n` (for all `C₁, C₂`). -/
theorem harmonic_inner_H1_psi1 {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (h2m : 2 * m ≠ n)
    (C₁ C₂ : ℝ) :
    l2Inner (evenMode m) (harmonicH1 n (harmonicPsi1 n m C₁ C₂)) =
      if m = n then -(5 * (n : ℝ) ^ 2 / 12)
      else (n : ℝ) ^ 4 / (2 * ((n : ℝ) ^ 2 - 4 * (m : ℝ) ^ 2)) := by
  set c : ℝ := -((Real.sqrt π)⁻¹ / ((n : ℝ) ^ 2 - 4 * (m : ℝ) ^ 2))
  unfold harmonicH1 harmonicPsi1
  simp only [l2Inner_def, evenMode_apply]
  have hEq : (fun x : ℝ ↦ (Real.sqrt π)⁻¹ * Real.cos ((m : ℝ) * x) *
      (-((n : ℝ) ^ 2) * Real.cos ((n : ℝ) * x) *
        (c * (2 * (m : ℝ) * (n : ℝ) * Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) +
            (n : ℝ) ^ 2 * Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x)) +
          C₂ * Real.sin ((m : ℝ) * x) + C₁ * Real.cos ((m : ℝ) * x)))) =
      fun x ↦ (-((Real.sqrt π)⁻¹ * (n : ℝ) ^ 2 * c * (2 * (m : ℝ) * (n : ℝ)))) *
          (Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) *
            Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x)) +
        (-((Real.sqrt π)⁻¹ * (n : ℝ) ^ 2 * c * (n : ℝ) ^ 2)) *
          (Real.cos ((m : ℝ) * x) ^ 2 * Real.cos ((n : ℝ) * x) ^ 2) +
        (-((Real.sqrt π)⁻¹ * (n : ℝ) ^ 2 * C₂)) *
          (Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) * Real.sin ((m : ℝ) * x)) +
        (-((Real.sqrt π)⁻¹ * (n : ℝ) ^ 2 * C₁)) *
          (Real.cos ((m : ℝ) * x) ^ 2 * Real.cos ((n : ℝ) * x)) := by ext x; ring
  have hi1 : IntervalIntegrable
      (fun x : ℝ ↦ (-((Real.sqrt π)⁻¹ * (n : ℝ) ^ 2 * c * (2 * (m : ℝ) * (n : ℝ)))) *
        (Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) *
          Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x))) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ (-((Real.sqrt π)⁻¹ * (n : ℝ) ^ 2 * c * (n : ℝ) ^ 2)) *
        (Real.cos ((m : ℝ) * x) ^ 2 * Real.cos ((n : ℝ) * x) ^ 2)) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi3 : IntervalIntegrable
      (fun x : ℝ ↦ (-((Real.sqrt π)⁻¹ * (n : ℝ) ^ 2 * C₂)) *
        (Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) * Real.sin ((m : ℝ) * x)))
      volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi4 : IntervalIntegrable
      (fun x : ℝ ↦ (-((Real.sqrt π)⁻¹ * (n : ℝ) ^ 2 * C₁)) *
        (Real.cos ((m : ℝ) * x) ^ 2 * Real.cos ((n : ℝ) * x))) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hEq, intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
    intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_cos_cos_sin_sin hm, integral_cos_sq_mul_cos_sq hm hn,
    integral_cos_mul_cos_mul_sin, integral_cos_sq_mul_cos hn]
  simp only [h2m, ↓reduceIte, mul_zero, add_zero]
  have hsqrt0 : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hc_mul : -((Real.sqrt π)⁻¹ * c * π) = ((n : ℝ) ^ 2 - 4 * (m : ℝ) ^ 2)⁻¹ := by
    simp only [c]
    have hinv : (Real.sqrt π)⁻¹ * (Real.sqrt π)⁻¹ * π = 1 := by
      field_simp [hsqrt0]; rw [Real.sq_sqrt Real.pi_pos.le]
    calc -((Real.sqrt π)⁻¹ * -((Real.sqrt π)⁻¹ / ((n : ℝ) ^ 2 - 4 * (m : ℝ) ^ 2)) * π)
        = ((n : ℝ) ^ 2 - 4 * (m : ℝ) ^ 2)⁻¹ * ((Real.sqrt π)⁻¹ * (Real.sqrt π)⁻¹ * π) := by ring
      _ = ((n : ℝ) ^ 2 - 4 * (m : ℝ) ^ 2)⁻¹ := by rw [hinv, mul_one]
  by_cases hmn : m = n
  · cases hmn
    simp only [↓reduceIte]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hden' : (n : ℝ) ^ 2 - 4 * (n : ℝ) ^ 2 = -3 * (n : ℝ) ^ 2 := by ring
    calc -((Real.sqrt π)⁻¹ * (n : ℝ) ^ 2 * c * (2 * (n : ℝ) * (n : ℝ))) * (π / 4) +
          -((Real.sqrt π)⁻¹ * (n : ℝ) ^ 2 * c * (n : ℝ) ^ 2) * (3 * π / 4)
        = (5 / 4 : ℝ) * (n : ℝ) ^ 4 * (-((Real.sqrt π)⁻¹ * c * π)) := by ring
      _ = (5 / 4 : ℝ) * (n : ℝ) ^ 4 * (-3 * (n : ℝ) ^ 2)⁻¹ := by rw [hc_mul, hden']
      _ = -(5 * (n : ℝ) ^ 2 / 12) := by field_simp [hn']; ring
  · simp only [hmn, ↓reduceIte, mul_zero, zero_add]
    have hden : (n : ℝ) ^ 2 - 4 * (m : ℝ) ^ 2 ≠ 0 := by
      intro h0
      have hfac : ((n : ℝ) - 2 * (m : ℝ)) * ((n : ℝ) + 2 * (m : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · have : (n : ℝ) = 2 * (m : ℝ) := by linarith
        exact h2m (by exact_mod_cast this.symm)
      · have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
    calc -((Real.sqrt π)⁻¹ * (n : ℝ) ^ 2 * c * (n : ℝ) ^ 2) * (π / 2)
        = ((n : ℝ) ^ 4 / 2) * (-((Real.sqrt π)⁻¹ * c * π)) := by ring
      _ = (n : ℝ) ^ 4 / (2 * ((n : ℝ) ^ 2 - 4 * (m : ℝ) ^ 2)) := by
            rw [hc_mul]; field_simp [hden]

/-- Second-order harmonic inner product `⟨ψ_0^{(m)}, H_2^{(n)} ψ_0^{(m)}⟩`:
equals `-n²/4` if `m = n` and `-n²/2` if `m ≠ n`. -/
theorem harmonic_inner_H2_psi0 {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) :
    l2Inner (evenMode m) (harmonicH2 n (evenMode m)) =
      if m = n then -((n : ℝ) ^ 2 / 4) else -((n : ℝ) ^ 2 / 2) := by
  unfold harmonicH2
  simp only [l2Inner_def, evenMode_apply]
  have hEq : (fun x : ℝ ↦ (Real.sqrt π)⁻¹ * Real.cos ((m : ℝ) * x) *
      (-((n : ℝ) ^ 2) * Real.sin ((n : ℝ) * x) ^ 2 *
        ((Real.sqrt π)⁻¹ * Real.cos ((m : ℝ) * x)))) =
      fun x ↦ -((n : ℝ) ^ 2 * ((Real.sqrt π)⁻¹) ^ 2) *
        (Real.cos ((m : ℝ) * x) ^ 2 * Real.sin ((n : ℝ) * x) ^ 2) := by ext x; ring
  rw [hEq, intervalIntegral.integral_const_mul, integral_cos_sq_mul_sin_sq hm hn,
    inv_pow, Real.sq_sqrt Real.pi_pos.le]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  split_ifs <;> field_simp [hpi]

/-- Second-order harmonic eigenvalue correction `E_2` when `2 m ≠ n`:
equals `-2 n² / 3` if `m = n` and `n⁴ / (2 (n² - 4 m²)) - n² / 2` if `m ≠ n`. -/
theorem harmonic_E2 {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (h2m : 2 * m ≠ n) (C₁ C₂ : ℝ) :
    l2Inner (evenMode m)
        (fun x ↦ harmonicH1 n (harmonicPsi1 n m C₁ C₂) x + harmonicH2 n (evenMode m) x) =
      if m = n then -(2 * (n : ℝ) ^ 2 / 3)
      else (n : ℝ) ^ 4 / (2 * ((n : ℝ) ^ 2 - 4 * (m : ℝ) ^ 2)) - (n : ℝ) ^ 2 / 2 := by
  have hadd : l2Inner (evenMode m)
      (fun x ↦ harmonicH1 n (harmonicPsi1 n m C₁ C₂) x + harmonicH2 n (evenMode m) x) =
      l2Inner (evenMode m) (harmonicH1 n (harmonicPsi1 n m C₁ C₂)) +
        l2Inner (evenMode m) (harmonicH2 n (evenMode m)) := by
    simp only [l2Inner_def]
    have h1 : (fun x ↦ evenMode m x *
        (harmonicH1 n (harmonicPsi1 n m C₁ C₂) x + harmonicH2 n (evenMode m) x)) =
        fun x ↦ evenMode m x * harmonicH1 n (harmonicPsi1 n m C₁ C₂) x +
          evenMode m x * harmonicH2 n (evenMode m) x := by ext x; ring
    have hc1 : Continuous (fun x ↦ evenMode m x * harmonicH1 n (harmonicPsi1 n m C₁ C₂) x) := by
      unfold harmonicH1 harmonicPsi1; simp only [evenMode_apply]; fun_prop
    have hc2 : Continuous (fun x ↦ evenMode m x * harmonicH2 n (evenMode m) x) := by
      unfold harmonicH2; simp only [evenMode_apply]; fun_prop
    rw [h1, intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  rw [hadd, harmonic_inner_H1_psi1 hn hm h2m C₁ C₂, harmonic_inner_H2_psi0 hn hm]
  split_ifs <;> ring

/-- Any `C²` `2π`-periodic solution `(ψ₁, E₁)` of the first-order higher-harmonic
Rayleigh–Schrödinger equation around `evenMode m` (`n ≠ 0`, `m ≠ 0`) satisfies
`E₁ = -n² / 2` if `2 m = n` and `E₁ = 0` otherwise. -/
theorem harmonic_order_one_eigenvalue {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    {E₁ : ℝ} {ψ₁ : ℝ → ℝ}
    (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₁per : Function.Periodic ψ₁ (2 * π))
    (hord1 : ∀ x,
      iteratedDeriv 2 ψ₁ x + harmonicH1 n (evenMode m) x =
        -((m : ℝ) ^ 2) * ψ₁ x + E₁ * evenMode m x) :
    E₁ = if 2 * m = n then -((n : ℝ) ^ 2 / 2) else 0 := by
  have hproj := perturbation_order_one_proj (contDiff_evenMode m) (evenMode_periodic m)
    hψ₁ hψ₁per (by unfold harmonicH1; simp only [evenMode_apply]; fun_prop)
    (iteratedDeriv_two_evenMode m) (l2Inner_evenMode_self hm) hord1
  rw [hproj, harmonic_E1 hn]

/-- The explicit first-order higher-harmonic solution `harmonicPsi1 n m C₁ C₂` is smooth
(`C^∞`). -/
theorem contDiff_harmonicPsi1 {k : WithTop ℕ∞} (n m : ℕ) (C₁ C₂ : ℝ) :
    ContDiff ℝ k (harmonicPsi1 n m C₁ C₂) := by
  unfold harmonicPsi1
  fun_prop

/-- The explicit first-order higher-harmonic solution `harmonicPsi1 n m C₁ C₂` is `2π`-periodic. -/
theorem harmonicPsi1_periodic (n m : ℕ) (C₁ C₂ : ℝ) :
    Function.Periodic (harmonicPsi1 n m C₁ C₂) (2 * π) := by
  intro x
  unfold harmonicPsi1
  have hm2pi : (m : ℝ) * (x + 2 * π) = (m : ℝ) * x + (m : ℝ) * (2 * π) := by ring
  have hn2pi : (n : ℝ) * (x + 2 * π) = (n : ℝ) * x + (n : ℝ) * (2 * π) := by ring
  rw [hm2pi, hn2pi, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi,
    Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

/-- When `2 m ≠ n`, `harmonicPsi1 n m C₁ C₂` solves the first-order higher-harmonic
Rayleigh–Schrödinger equation around `evenMode m` with `E₁ = 0`. -/
theorem harmonicPsi1_solves_order_one {n m : ℕ} (h2m : 2 * m ≠ n) (C₁ C₂ x : ℝ) :
    iteratedDeriv 2 (harmonicPsi1 n m C₁ C₂) x + harmonicH1 n (evenMode m) x =
      -((m : ℝ) ^ 2) * harmonicPsi1 n m C₁ C₂ x := by
  have hode := harmonicPsi1_solves_ode h2m C₁ C₂ x
  unfold harmonicH1
  rw [evenMode_apply]
  linarith

/-- When `2 m ≠ n` (`n ≠ 0`, `m ≠ 0`), any `C²` `2π`-periodic solutions `ψ₁, ψ₂` of the
first- and second-order higher-harmonic Rayleigh–Schrödinger equations around `evenMode m`
satisfy `E₁ = 0` and `E₂ = -2 n² / 3` if `m = n` or
`E₂ = n⁴ / (2 (n² - 4 m²)) - n² / 2` if `m ≠ n`. -/
theorem harmonic_order_two_eigenvalue {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (h2m : 2 * m ≠ n)
    {E₁ E₂ : ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₁per : Function.Periodic ψ₁ (2 * π))
    (hψ₂ : ContDiff ℝ 2 ψ₂) (hψ₂per : Function.Periodic ψ₂ (2 * π))
    (hord1 : ∀ x,
      iteratedDeriv 2 ψ₁ x + harmonicH1 n (evenMode m) x =
        -((m : ℝ) ^ 2) * ψ₁ x + E₁ * evenMode m x)
    (hord2 : ∀ x,
      iteratedDeriv 2 ψ₂ x + harmonicH1 n ψ₁ x + harmonicH2 n (evenMode m) x =
        -((m : ℝ) ^ 2) * ψ₂ x + E₁ * ψ₁ x + E₂ * evenMode m x) :
    E₁ = 0 ∧
      E₂ = if m = n then -(2 * (n : ℝ) ^ 2 / 3)
        else (n : ℝ) ^ 4 / (2 * ((n : ℝ) ^ 2 - 4 * (m : ℝ) ^ 2)) - (n : ℝ) ^ 2 / 2 := by
  have hE1 : E₁ = 0 := by
    rw [harmonic_order_one_eigenvalue hn hm hψ₁ hψ₁per hord1]
    simp [h2m]
  refine ⟨hE1, ?_⟩
  have hord1' : ∀ x,
      iteratedDeriv 2 ψ₁ x + (-((n : ℝ) ^ 2) * Real.cos ((n : ℝ) * x)) * evenMode m x =
        -((m : ℝ) ^ 2) * ψ₁ x := fun x ↦ by
    have h := hord1 x
    unfold harmonicH1 at h
    rw [hE1] at h
    linarith
  have hord2' : ∀ x,
      iteratedDeriv 2 ψ₂ x + harmonicH1 n ψ₁ x + harmonicH2 n (evenMode m) x =
        -((m : ℝ) ^ 2) * ψ₂ x + E₂ * evenMode m x := fun x ↦ by
    have h := hord2 x
    rw [hE1] at h
    linarith
  have hφ₁_ord1' : ∀ x,
      iteratedDeriv 2 (harmonicPsi1 n m 0 0) x +
          (-((n : ℝ) ^ 2) * Real.cos ((n : ℝ) * x)) * evenMode m x =
        -((m : ℝ) ^ 2) * harmonicPsi1 n m 0 0 x := fun x ↦ by
    simpa [harmonicH1] using harmonicPsi1_solves_order_one h2m 0 0 x
  have hH1_cont : Continuous (fun x ↦ harmonicH1 n ψ₁ x) := by
    unfold harmonicH1
    exact (Continuous.mul (by fun_prop) hψ₁.continuous)
  have hH1_φcont : Continuous (fun x ↦ harmonicH1 n (harmonicPsi1 n m 0 0) x) := by
    unfold harmonicH1
    exact (Continuous.mul (by fun_prop) (contDiff_harmonicPsi1 (k := 0) n m 0 0).continuous)
  have hH2_cont : Continuous (fun x ↦ harmonicH2 n (evenMode m) x) := by
    unfold harmonicH2; simp only [evenMode_apply]; fun_prop
  have hE2_proj : E₂ = l2Inner (evenMode m)
      (fun x ↦ harmonicH1 n ψ₁ x + harmonicH2 n (evenMode m) x) :=
    perturbation_order_two_proj (contDiff_evenMode m) (evenMode_periodic m)
      hψ₂ hψ₂per hH1_cont hH2_cont
      (iteratedDeriv_two_evenMode m) (l2Inner_evenMode_self hm) hord2'
  have hH1_eq : l2Inner (evenMode m) (harmonicH1 n ψ₁) =
      l2Inner (evenMode m) (harmonicH1 n (harmonicPsi1 n m 0 0)) :=
    l2Inner_mul_perturbation_order_one_eq hψ₁ hψ₁per
      (contDiff_harmonicPsi1 n m 0 0) (harmonicPsi1_periodic n m 0 0) hord1' hφ₁_ord1'
  rw [hE2_proj,
    l2Inner_add_right (continuous_evenMode m) hH1_cont hH2_cont,
    hH1_eq,
    ← l2Inner_add_right (continuous_evenMode m) hH1_φcont hH2_cont,
    harmonic_E2 hn hm h2m 0 0]

/-! ### Compiled source discrepancies in Section 4.2 (lines 1016 and 1106) -/

/-- Counterexample to Section 4.2, line 1016 (`E_2 = +2 n² / 3`): for every `n ≥ 1`,
the exact value `E_2 = -5 n² / 12 - n² / 4 = -2 n² / 3` is strictly negative and distinct from
`+2 n² / 3`. -/
theorem harmonic_E2_line1016_counterexample {n : ℕ} (hn : n ≠ 0) (C₁ C₂ : ℝ) :
    l2Inner (evenMode n)
        (fun x ↦ harmonicH1 n (harmonicPsi1 n n C₁ C₂) x + harmonicH2 n (evenMode n) x) ≠
      2 * (n : ℝ) ^ 2 / 3 := by
  rw [harmonic_E2 hn hn (by omega) C₁ C₂]
  simp only [↓reduceIte]
  have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Nat.cast_ne_zero.mpr hn)
  linarith

/-- Counterexample to Section 4.2, line 1106 (`E_n = -n² - δ² (n² / 6)`): for every `n ≥ 1`
and `δ ≠ 0`, the true second-order perturbed eigenvalue `-n² - δ² (2 n² / 3)` differs from
`-n² - δ² (n² / 6)`. -/
theorem harmonic_E2_line1106_counterexample {n : ℕ} (hn : n ≠ 0) {δ : ℝ} (hδ : δ ≠ 0)
    (C₁ C₂ : ℝ) :
    -((n : ℝ) ^ 2) + δ ^ 2 * l2Inner (evenMode n)
        (fun x ↦ harmonicH1 n (harmonicPsi1 n n C₁ C₂) x + harmonicH2 n (evenMode n) x) ≠
      -((n : ℝ) ^ 2) - δ ^ 2 * ((n : ℝ) ^ 2 / 6) := by
  rw [harmonic_E2 hn hn (by omega) C₁ C₂]
  simp only [↓reduceIte]
  have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Nat.cast_ne_zero.mpr hn)
  have hδ' : (0 : ℝ) < δ ^ 2 := sq_pos_of_ne_zero hδ
  nlinarith

end Papers.arxiv_2406_04884
