module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Over, Sergio Bengoechea, Peter
   Brearley, Sylvain Laizet, Thomas Rung, "Quantum Algorithm for the Advection-Diffusion
   Equation by Direct Block Encoding of the Time-Marching Operator", arXiv:2410.07909,
   https://arxiv.org/abs/2410.07909, DOI: https://doi.org/10.1103/d8hb-fv93. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2410_07909.BoundaryConditions
public import Papers.arxiv_2410_07909.MultiDimensional

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Two-Dimensional Taylor–Green Vortex Analysis, Steady-State Convergence, and Non-Vacuity

This module formalizes all analytical, spectral, and discrete convergence claims of Section IV
(`sec:simulations`, `main.tex:311–337`) of `arXiv:2410.07909` (Over, Bengoechea, Brearley,
Laizet, Rung), together with concrete joint non-vacuity witnesses for the main theorems across
the paper:

1. Continuous 2D Taylor–Green velocity field `v(x, y) = (sin x cos y, -cos x sin y)` on
   `[0, 2π)²`: exact incompressibility (`∇ · v = 0`), root-mean-square velocity
   `v_rms = 1 / √2`, `ℓ¹` peak `max(|v_x| + |v_y|) = 1` attained at `(π/4, π/4)`, grid/qubit
   parameters (`64 × 64 = 4096 = 2¹²`, `12 + 3 = 15` qubits, `r_h = 0.1 < 1/4`), and Péclet
   number `Pe = v_rms π / D = 16 √2 ≈ 22.63` (reported as `23` to two significant figures).
2. Continuous and discrete initial scalar `φ₀(x, y) ∝ sin(x + y) + 1`: non-negativity and exact
   steady-state squared-norm ratio `‖mean(φ₀) · 1‖² / ‖φ₀‖² = 2 / 3`.
3. Discrete 2D Taylor–Green time-marching operator `A_TG`: exact discrete central-difference
   incompressibility, exact row-sum `= 1` and column-sum `= 1` (mass conservation at every time
   step), strict doubly stochastic positivity for `0 < r_h < 1/4` and `|r_a_max| < 2 r_h` (which
   holds strictly for the paper's parameters `r_a_max = 0.1, r_h = 0.1`), rigorous proof of
   convergence `A_TG^t φ₀ → mean(φ₀) · 1` as `t → ∞`, convergence of the cumulative success
   probability `‖A_TG^t φ₀‖² / ‖φ₀‖² → 2 / 3`, and convergence of the normalized quantum state
   to the uniform vector `(1 / √N) · 1`.
4. Joint non-vacuity witnesses inhabiting the hypotheses of all major theorems in this package.

## Main definitions

* `Papers.arxiv_2410_07909.taylorGreenVel`: continuous Taylor–Green velocity field.
* `Papers.arxiv_2410_07909.taylorGreenInit`: initial scalar field `sin(x + y) + 1`.
* `Papers.arxiv_2410_07909.taylorGreenVelDisc`, `Papers.arxiv_2410_07909.taylorGreenOpReal`:
  discrete Taylor–Green velocity and time-marching operator on `PeriodicGrid 2 N_x`.
* `Papers.arxiv_2410_07909.taylorGreenInitDisc`: discrete initial scalar field on
  `PeriodicGrid 2 N_x`.

## Main results

* `Papers.arxiv_2410_07909.taylorGreenVel_div_zero`,
  `Papers.arxiv_2410_07909.taylorGreenVel_rms_sq`,
  `Papers.arxiv_2410_07909.taylorGreenVel_l1_le_one`,
  `Papers.arxiv_2410_07909.taylorGreen_simulation_params`: continuous vortex & simulation
  identities.
* `Papers.arxiv_2410_07909.taylorGreenInit_continuous_steady_ratio`: exact `2 / 3` continuous
  steady-state ratio.
* `Papers.arxiv_2410_07909.taylorGreen_discrete_div_zero`,
  `Papers.arxiv_2410_07909.taylorGreenOpReal_col_sum`: exact discrete incompressibility and
  scalar-mass conservation.
* `Papers.arxiv_2410_07909.taylorGreenOpReal_converges_to_mean`,
  `Papers.arxiv_2410_07909.taylorGreen_cumulative_prob_tendsto_two_thirds`,
  `Papers.arxiv_2410_07909.taylorGreen_normalized_state_tendsto_uniform`: exact convergence to
  `mean(φ₀)`, `2 / 3`, and `1 / √N` as `t → ∞`.
* `Papers.arxiv_2410_07909.nonvacuity_intended_domain_witness`: concrete joint non-vacuity
  witness.
-/

public section

namespace Papers.arxiv_2410_07909

open Matrix Cslib.Quantum Filter Topology
open scoped Matrix

section ContinuousTaylorGreen

/-- Steady two-dimensional Taylor–Green vortex velocity field
`v(x, y) = (sin x cos y, -cos x sin y)` (Section IV, `main.tex:330–335`). -/
noncomputable def taylorGreenVel (x y : ℝ) : ℝ × ℝ :=
  (Real.sin x * Real.cos y, -(Real.cos x * Real.sin y))

/-- Exact incompressibility `∂v_x/∂x + ∂v_y/∂y = 0` of the Taylor–Green vortex (`main.tex:112,
330–335`). -/
theorem taylorGreenVel_div_zero (x y : ℝ) :
    deriv (fun s => (taylorGreenVel s y).1) x + deriv (fun s => (taylorGreenVel x s).2) y = 0 := by
  have hx : HasDerivAt (fun s => (taylorGreenVel s y).1) (Real.cos x * Real.cos y) x := by
    simpa [taylorGreenVel] using (Real.hasDerivAt_sin x).mul_const (Real.cos y)
  have hy : HasDerivAt (fun s => (taylorGreenVel x s).2) (-(Real.cos x * Real.cos y)) y := by
    have h1 := (Real.hasDerivAt_sin y).const_mul (-Real.cos x)
    have hfn : (fun s => (taylorGreenVel x s).2) = (fun s => -Real.cos x * Real.sin s) := by
      funext s; simp [taylorGreenVel]
    rw [hfn]
    exact h1.congr_deriv (by ring)
  rw [hx.deriv, hy.deriv]
  ring

private lemma integral_sin_two_pi (c : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin (x + c) = 0 := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun t => (-1 : ℝ) * Real.cos (t + c)) (Real.sin (x + c)) x := by
    intro x
    have hlin : HasDerivAt (fun t => t + c) 1 x := (hasDerivAt_id x).add_const c
    have hcos := (hlin.cos).const_mul (-1 : ℝ)
    exact hcos.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h1 x)
    (Continuous.intervalIntegrable (by fun_prop) _ _), zero_add]
  rw [show 2 * Real.pi + c = c + 2 * Real.pi by ring, Real.cos_add_two_pi, sub_self]

private lemma integral_sin_sq_two_pi (c : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin (x + c) ^ 2 = Real.pi := by
  have hid : ∀ x : ℝ, Real.sin (x + c) ^ 2 = (1 - Real.cos (2 * x + 2 * c)) / 2 := by
    intro x
    have h := Real.cos_two_mul (x + c)
    have hpyth := Real.sin_sq_add_cos_sq (x + c)
    rw [show 2 * (x + c) = 2 * x + 2 * c by ring] at h
    linarith
  simp_rw [hid]
  have hcos : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * x + 2 * c) = 0 := by
    have h1 : ∀ x : ℝ, HasDerivAt (fun t => Real.sin (2 * t + 2 * c) / 2)
        (Real.cos (2 * x + 2 * c)) x := by
      intro x
      have hlin : HasDerivAt (fun t => 2 * t + 2 * c) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul 2).add_const (2 * c)
      have hsin := (hlin.sin).div_const 2
      exact hsin.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h1 x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hper : Real.sin (2 * (2 * Real.pi) + 2 * c) = Real.sin (2 * 0 + 2 * c) := by
      have : 2 * (2 * Real.pi) + 2 * c = (2 * c + 2 * Real.pi) + 2 * Real.pi := by ring
      rw [this, Real.sin_add_two_pi, Real.sin_add_two_pi, mul_zero, zero_add]
    rw [hper, sub_self]
  have hsub : ∫ x in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos (2 * x + 2 * c)) / 2 =
      ((∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) -
        ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * x + 2 * c)) / 2 := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [hsub, hcos, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, mul_one]
  ring

private lemma integral_cos_sq_two_pi :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ 2 = Real.pi := by
  have h := integral_sin_sq_two_pi (Real.pi / 2)
  have heq : ∀ x : ℝ, Real.sin (x + Real.pi / 2) ^ 2 = Real.cos x ^ 2 := by
    intro x; rw [Real.sin_add_pi_div_two]
  simp_rw [← heq]
  exact h

/-- **Root-Mean-Square Velocity of the 2D Taylor–Green Vortex** (`main.tex:336`):
the domain average of `‖v(x, y)‖²` over `[0, 2π)²` is `1 / 2`, so `v_rms = 1 / √2`. -/
theorem taylorGreenVel_rms_sq :
    (1 / (2 * Real.pi) ^ 2) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          ∫ y in (0 : ℝ)..(2 * Real.pi),
            ((taylorGreenVel x y).1 ^ 2 + (taylorGreenVel x y).2 ^ 2) = 1 / 2 ∧
      Real.sqrt (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
  have hsin0 : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin x ^ 2 = Real.pi := by
    have h := integral_sin_sq_two_pi 0
    simp only [add_zero] at h
    exact h
  have hinner : ∀ x : ℝ,
      ∫ y in (0 : ℝ)..(2 * Real.pi),
        ((taylorGreenVel x y).1 ^ 2 + (taylorGreenVel x y).2 ^ 2) = Real.pi := by
    intro x
    have hsimp : ∀ y : ℝ, (taylorGreenVel x y).1 ^ 2 + (taylorGreenVel x y).2 ^ 2 =
        Real.sin x ^ 2 * Real.cos y ^ 2 + Real.cos x ^ 2 * Real.sin y ^ 2 := by
      intro y; simp [taylorGreenVel]; ring
    simp_rw [hsimp]
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_sq_two_pi, hsin0]
    calc
      Real.sin x ^ 2 * Real.pi + Real.cos x ^ 2 * Real.pi
          = (Real.sin x ^ 2 + Real.cos x ^ 2) * Real.pi := by ring
      _ = 1 * Real.pi := by rw [Real.sin_sq_add_cos_sq]
      _ = Real.pi := one_mul _
  simp_rw [hinner, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  constructor
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  · rw [one_div, Real.sqrt_inv]

/-- **Maximum `ℓ¹` Velocity Magnitude** (`main.tex:336`):
`|v_x(x, y)| + |v_y(x, y)| ≤ 1` everywhere on `ℝ²`, with maximum `1` attained at `(π/4, π/4)`. -/
theorem taylorGreenVel_l1_le_one :
    (∀ x y : ℝ, |(taylorGreenVel x y).1| + |(taylorGreenVel x y).2| ≤ 1) ∧
      |(taylorGreenVel (Real.pi / 4) (Real.pi / 4)).1| +
        |(taylorGreenVel (Real.pi / 4) (Real.pi / 4)).2| = 1 := by
  constructor
  · intro x y
    simp only [taylorGreenVel, abs_neg]
    have h1 : |Real.sin x * Real.cos y + Real.cos x * Real.sin y| ≤ 1 := by
      rw [← Real.sin_add]; exact Real.abs_sin_le_one _
    have h2 : |Real.sin x * Real.cos y - Real.cos x * Real.sin y| ≤ 1 := by
      rw [← Real.sin_sub]; exact Real.abs_sin_le_one _
    rcases le_or_gt 0 (Real.sin x * Real.cos y) with ha | ha <;>
      rcases le_or_gt 0 (Real.cos x * Real.sin y) with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb]
      exact (le_abs_self _).trans h1
    · rw [abs_of_nonneg ha, abs_of_neg hb]
      have : Real.sin x * Real.cos y + -(Real.cos x * Real.sin y) =
          Real.sin x * Real.cos y - Real.cos x * Real.sin y := by ring
      rw [this]
      exact (le_abs_self _).trans h2
    · rw [abs_of_neg ha, abs_of_nonneg hb]
      have : -(Real.sin x * Real.cos y) + Real.cos x * Real.sin y =
          -(Real.sin x * Real.cos y - Real.cos x * Real.sin y) := by ring
      rw [this]
      exact (neg_le_abs _).trans h2
    · rw [abs_of_neg ha, abs_of_neg hb]
      have : -(Real.sin x * Real.cos y) + -(Real.cos x * Real.sin y) =
          -(Real.sin x * Real.cos y + Real.cos x * Real.sin y) := by ring
      rw [this]
      exact (neg_le_abs _).trans h1
  · simp only [taylorGreenVel, abs_neg, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hpos : 0 ≤ Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) := by positivity
    rw [abs_of_nonneg hpos]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith

/-- **Section IV Simulation Parameters & Péclet Number** (`main.tex:336`):
grid size `64 × 64 = 4096 = 2¹²`, `12 + 3 = 15` qubits, diffusion stability `0.1 < 1 / (2 · 2)`,
and Péclet number `Pe = v_rms π / D = 16 √2 ∈ (22.6, 22.7)` (reported as `23` to two significant
figures) for `Δx = 2π / 64` and `D = Δx = π / 32`. -/
theorem taylorGreen_simulation_params :
    64 * 64 = 4096 ∧
      4096 = 2 ^ 12 ∧
      12 + lcuAncillaCount 2 = 15 ∧
      (1 / 10 : ℝ) < 1 / (2 * (2 : ℝ)) ∧
      ((Real.sqrt 2)⁻¹ * Real.pi) / (2 * Real.pi / 64) = 16 * Real.sqrt 2 ∧
      (226 / 10 : ℝ) < 16 * Real.sqrt 2 ∧
      16 * Real.sqrt 2 < (227 / 10 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by rw [lcuAncillaCount_values.2.1], by norm_num, ?_, ?_, ?_⟩
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hpi, hsq]
    nlinarith
  · have hsq : (16 * Real.sqrt 2) ^ 2 = 512 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  · have hsq : (16 * Real.sqrt 2) ^ 2 = 512 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]

/-- Initial scalar tracer profile `φ₀(x, y) = sin(x + y) + 1` (Section IV, `main.tex:336`). -/
noncomputable def taylorGreenInit (x y : ℝ) : ℝ :=
  Real.sin (x + y) + 1

/-- The initial scalar tracer `sin(x + y) + 1` is everywhere nonnegative. -/
theorem taylorGreenInit_nonneg (x y : ℝ) : 0 ≤ taylorGreenInit x y := by
  simp only [taylorGreenInit]
  linarith [Real.neg_one_le_sin (x + y)]

/-- **Exact Continuous `2 / 3` Steady-State Success Probability Ratio** (`main.tex:324, 336`):
for `φ₀(x, y) = sin(x + y) + 1` on `[0, 2π)²`, the ratio `(mean φ₀)² / (mean (φ₀²))` equals
exactly `2 / 3`. -/
theorem taylorGreenInit_continuous_steady_ratio :
    let avg1 := (1 / (2 * Real.pi) ^ 2) *
      ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), taylorGreenInit x y
    let avg2 := (1 / (2 * Real.pi) ^ 2) *
      ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), taylorGreenInit x y ^ 2
    avg1 = 1 ∧ avg2 = 3 / 2 ∧ avg1 ^ 2 / avg2 = 2 / 3 := by
  intro avg1 avg2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : avg1 = 1 := by
    dsimp only [avg1, taylorGreenInit]
    have hinner : ∀ x : ℝ, ∫ y in (0 : ℝ)..(2 * Real.pi), (Real.sin (x + y) + 1) =
        2 * Real.pi := by
      intro x
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        intervalIntegrable_const]
      have hs : ∫ y in (0 : ℝ)..(2 * Real.pi), Real.sin (x + y) = 0 := by
        have : (fun y => Real.sin (x + y)) = (fun y => Real.sin (y + x)) := by
          funext y; rw [add_comm]
        rw [this, integral_sin_two_pi]
      rw [hs, zero_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    simp_rw [hinner, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hpi]
  have h2 : avg2 = 3 / 2 := by
    dsimp only [avg2, taylorGreenInit]
    have hinner : ∀ x : ℝ, ∫ y in (0 : ℝ)..(2 * Real.pi), (Real.sin (x + y) + 1) ^ 2 =
        3 * Real.pi := by
      intro x
      have hexp : ∀ y : ℝ, (Real.sin (x + y) + 1) ^ 2 =
          Real.sin (y + x) ^ 2 + 2 * Real.sin (y + x) + 1 := by
        intro y; rw [add_comm x y]; ring
      simp_rw [hexp]
      rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
        intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, integral_sin_sq_two_pi, integral_sin_two_pi,
        intervalIntegral.integral_const]
      simp only [mul_zero, add_zero, sub_zero, smul_eq_mul, mul_one]
      ring
    simp_rw [hinner, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hpi]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

end ContinuousTaylorGreen

section DiscreteTaylorGreen

/-- Discrete 2D Taylor–Green velocity advection stability parameters `r_{a, j}(m)` on
`PeriodicGrid 2 N_x`, with peak amplitude `r_a_max`. -/
noncomputable def taylorGreenVelDisc (N_x : ℕ) (r_a_max : ℝ)
    (j : Fin 2) (m : PeriodicGrid 2 N_x) : ℝ :=
  let x : ℝ := 2 * Real.pi * ((m 0).val : ℝ) / (N_x : ℝ)
  let y : ℝ := 2 * Real.pi * ((m 1).val : ℝ) / (N_x : ℝ)
  if j = 0 then r_a_max * (Real.sin x * Real.cos y)
  else r_a_max * (-(Real.cos x * Real.sin y))

private lemma sin_grid_shift {N_x : ℕ} [NeZero N_x] (a : ZMod N_x) (s : ℤ) :
    Real.sin (2 * Real.pi * (((a + (s : ZMod N_x)).val : ℝ)) / (N_x : ℝ)) =
      Real.sin (2 * Real.pi * (a.val : ℝ) / (N_x : ℝ) +
        2 * Real.pi * (s : ℝ) / (N_x : ℝ)) := by
  have hNne : (N_x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N_x)
  have hmod : (((a + (s : ZMod N_x)).val : ℤ)) ≡ (a.val : ℤ) + s [ZMOD (N_x : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  obtain ⟨q, hq⟩ := Int.ModEq.dvd hmod.symm
  have hcast : ((a + (s : ZMod N_x)).val : ℝ) = (a.val : ℝ) + (s : ℝ) + (N_x : ℝ) * (q : ℝ) := by
    have hq' : ((a + (s : ZMod N_x)).val : ℤ) = (a.val : ℤ) + s + (N_x : ℤ) * q := by linarith
    exact_mod_cast hq'
  rw [hcast]
  have harg : 2 * Real.pi * ((a.val : ℝ) + (s : ℝ) + (N_x : ℝ) * (q : ℝ)) / (N_x : ℝ) =
      (2 * Real.pi * (a.val : ℝ) / (N_x : ℝ) + 2 * Real.pi * (s : ℝ) / (N_x : ℝ)) +
        (q : ℤ) * (2 * Real.pi) := by
    field_simp [hNne]
  rw [harg, Real.sin_add_int_mul_two_pi]

/-- **Exact Discrete Central-Difference Incompressibility** of the 2D Taylor–Green vortex on
every uniform `N_x × N_x` periodic grid:
`(r_{a,0}(m + e₀) - r_{a,0}(m - e₀)) + (r_{a,1}(m + e₁) - r_{a,1}(m - e₁)) = 0`. -/
theorem taylorGreen_discrete_div_zero (N_x : ℕ) [NeZero N_x] (r_a_max : ℝ)
    (m : PeriodicGrid 2 N_x) :
    (taylorGreenVelDisc N_x r_a_max 0 (Function.update m 0 (m 0 + 1)) -
        taylorGreenVelDisc N_x r_a_max 0 (Function.update m 0 (m 0 - 1))) +
      (taylorGreenVelDisc N_x r_a_max 1 (Function.update m 1 (m 1 + 1)) -
        taylorGreenVelDisc N_x r_a_max 1 (Function.update m 1 (m 1 - 1))) = 0 := by
  simp only [taylorGreenVelDisc, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false,
    Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have h1 : m 0 + 1 = m 0 + ((1 : ℤ) : ZMod N_x) := by simp
  have h2 : m 0 - 1 = m 0 + ((-1 : ℤ) : ZMod N_x) := by simp [sub_eq_add_neg]
  have h3 : m 1 + 1 = m 1 + ((1 : ℤ) : ZMod N_x) := by simp
  have h4 : m 1 - 1 = m 1 + ((-1 : ℤ) : ZMod N_x) := by simp [sub_eq_add_neg]
  rw [h1, h2, h3, h4, sin_grid_shift, sin_grid_shift, sin_grid_shift, sin_grid_shift]
  set x := 2 * Real.pi * ((m 0).val : ℝ) / (N_x : ℝ)
  set y := 2 * Real.pi * ((m 1).val : ℝ) / (N_x : ℝ)
  set dx := 2 * Real.pi / (N_x : ℝ)
  have hp : 2 * Real.pi * ((1 : ℤ) : ℝ) / (N_x : ℝ) = dx := by simp [dx]
  have hm : 2 * Real.pi * ((-1 : ℤ) : ℝ) / (N_x : ℝ) = -dx := by simp [dx]; ring
  simp only [hp, hm, Real.sin_add, Real.sin_neg, Real.cos_neg]
  ring

/-- Real-valued 2D Taylor–Green time-marching matrix on `PeriodicGrid 2 N_x`, whose complex cast
coincides with `advectionDiffusionOpMD 2 N_x (taylorGreenVelDisc N_x r_a_max) r_h`. -/
noncomputable def taylorGreenOpReal (N_x : ℕ) (r_a_max r_h : ℝ) :
    Matrix (PeriodicGrid 2 N_x) (PeriodicGrid 2 N_x) ℝ :=
  Matrix.of fun m n =>
    (if m = n then 1 - 4 * r_h else 0) +
      ∑ j : Fin 2,
        ((if Function.update n j (n j + 1) = m then
            r_h + taylorGreenVelDisc N_x r_a_max j m / 2 else 0) +
          (if Function.update m j (m j + 1) = n then
            r_h - taylorGreenVelDisc N_x r_a_max j m / 2 else 0))

/-- Casting `taylorGreenOpReal` to `ℂ` recovers `advectionDiffusionOpMD` identically. -/
theorem taylorGreenOpReal_map_ofReal (N_x : ℕ) [NeZero N_x] (r_a_max r_h : ℝ) :
    (taylorGreenOpReal N_x r_a_max r_h).map Complex.ofReal =
      advectionDiffusionOpMD 2 N_x (taylorGreenVelDisc N_x r_a_max) r_h := by
  ext m n
  have hrhs : advectionDiffusionOpMD 2 N_x (taylorGreenVelDisc N_x r_a_max) r_h m n =
      (advectionDiffusionOpMD 2 N_x (taylorGreenVelDisc N_x r_a_max) r_h *ᵥ
        Pi.single n (1 : ℂ)) m := by
    simp [Matrix.mulVec_single]
  rw [hrhs, advectionDiffusionOpMD_mulVec]
  simp only [Matrix.map_apply, taylorGreenOpReal, Matrix.of_apply, Complex.ofReal_add,
    Complex.ofReal_sum]
  congr 1
  · by_cases hmn : m = n
    · subst hmn
      simp only [ite_true, Pi.single_eq_same, mul_one]
      push_cast
      ring
    · simp [hmn]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hprev_iff : Function.update m j (m j - 1) = n ↔ Function.update n j (n j + 1) = m := by
      constructor
      · intro h; rw [← h]; ext k; by_cases hk : k = j <;> simp [hk]
      · intro h; rw [← h]; ext k; by_cases hk : k = j <;> simp [hk]
    congr 1
    · by_cases h : Function.update n j (n j + 1) = m
      · rw [ite_eq_left h, hprev_iff.mpr h, Pi.single_eq_same, mul_one, Complex.ofReal_add]
      · have h' : Function.update m j (m j - 1) ≠ n := fun h2 => h (hprev_iff.mp h2)
        rw [ite_eq_right h, Pi.single_eq_of_ne h', mul_zero, Complex.ofReal_zero]
    · by_cases h : Function.update m j (m j + 1) = n
      · rw [ite_eq_left h, h, Pi.single_eq_same, mul_one]
      · rw [ite_eq_right h, Pi.single_eq_of_ne h, mul_zero, Complex.ofReal_zero]

/-- Every row of `taylorGreenOpReal` sums to `1`. -/
theorem taylorGreenOpReal_row_sum (N_x : ℕ) [NeZero N_x] (r_a_max r_h : ℝ)
    (m : PeriodicGrid 2 N_x) :
    ∑ n : PeriodicGrid 2 N_x, taylorGreenOpReal N_x r_a_max r_h m n = 1 := by
  simp only [taylorGreenOpReal, Matrix.of_apply]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have h0 : ∑ n : PeriodicGrid 2 N_x, (if m = n then 1 - 4 * r_h else 0) = 1 - 4 * r_h := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ m) h
  have h1 : ∀ j : Fin 2,
      ∑ n : PeriodicGrid 2 N_x,
        ((if Function.update n j (n j + 1) = m then
            r_h + taylorGreenVelDisc N_x r_a_max j m / 2 else 0) +
          (if Function.update m j (m j + 1) = n then
            r_h - taylorGreenVelDisc N_x r_a_max j m / 2 else 0)) = 2 * r_h := by
    intro j
    rw [Finset.sum_add_distrib]
    have ha : ∑ n : PeriodicGrid 2 N_x,
        (if Function.update n j (n j + 1) = m then
          r_h + taylorGreenVelDisc N_x r_a_max j m / 2 else 0) =
        r_h + taylorGreenVelDisc N_x r_a_max j m / 2 := by
      rw [Finset.sum_eq_single (Function.update m j (m j - 1))]
      · simp
      · intro n _ hn
        have hne : ¬ Function.update n j (n j + 1) = m := by
          intro h; apply hn; rw [← h]
          ext k; by_cases hk : k = j <;> simp [hk]
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hb : ∑ n : PeriodicGrid 2 N_x,
        (if Function.update m j (m j + 1) = n then
          r_h - taylorGreenVelDisc N_x r_a_max j m / 2 else 0) =
        r_h - taylorGreenVelDisc N_x r_a_max j m / 2 := by
      rw [Finset.sum_eq_single (Function.update m j (m j + 1))]
      · simp
      · intro n _ hn; simp [Ne.symm hn]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [ha, hb]
    ring
  rw [h0, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Exact Scalar-Mass Conservation (Column Sums Equal `1`)**: because the discrete Taylor–Green
vortex is exactly central-difference divergence-free, every column of `taylorGreenOpReal` sums
to `1`. -/
theorem taylorGreenOpReal_col_sum (N_x : ℕ) [NeZero N_x] (r_a_max r_h : ℝ)
    (n : PeriodicGrid 2 N_x) :
    ∑ m : PeriodicGrid 2 N_x, taylorGreenOpReal N_x r_a_max r_h m n = 1 := by
  simp only [taylorGreenOpReal, Matrix.of_apply]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have h0 : ∑ m : PeriodicGrid 2 N_x, (if m = n then 1 - 4 * r_h else 0) = 1 - 4 * r_h := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ n) h
  have h1 : ∀ j : Fin 2,
      ∑ m : PeriodicGrid 2 N_x,
        ((if Function.update n j (n j + 1) = m then
            r_h + taylorGreenVelDisc N_x r_a_max j m / 2 else 0) +
          (if Function.update m j (m j + 1) = n then
            r_h - taylorGreenVelDisc N_x r_a_max j m / 2 else 0)) =
        2 * r_h + (taylorGreenVelDisc N_x r_a_max j (Function.update n j (n j + 1)) -
          taylorGreenVelDisc N_x r_a_max j (Function.update n j (n j - 1))) / 2 := by
    intro j
    rw [Finset.sum_add_distrib]
    have ha : ∑ m : PeriodicGrid 2 N_x,
        (if Function.update n j (n j + 1) = m then
          r_h + taylorGreenVelDisc N_x r_a_max j m / 2 else 0) =
        r_h + taylorGreenVelDisc N_x r_a_max j (Function.update n j (n j + 1)) / 2 := by
      rw [Finset.sum_eq_single (Function.update n j (n j + 1))]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hb : ∑ m : PeriodicGrid 2 N_x,
        (if Function.update m j (m j + 1) = n then
          r_h - taylorGreenVelDisc N_x r_a_max j m / 2 else 0) =
        r_h - taylorGreenVelDisc N_x r_a_max j (Function.update n j (n j - 1)) / 2 := by
      rw [Finset.sum_eq_single (Function.update n j (n j - 1))]
      · simp
      · intro m _ hm
        have hne : ¬ Function.update m j (m j + 1) = n := by
          intro h; apply hm; rw [← h]
          ext k; by_cases hk : k = j <;> simp [hk]
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [ha, hb]
    ring
  rw [h0, Finset.sum_congr rfl fun j _ => h1 j, Fin.sum_univ_two]
  have hdiv := taylorGreen_discrete_div_zero N_x r_a_max n
  linarith

/-- Non-negativity and strict stencil positivity of `taylorGreenOpReal` for `0 < r_h`,
`4 r_h < 1`, and `|r_a_max| < 2 r_h` (satisfied strictly by the Section IV simulation parameters
`r_a_max = 0.1`, `r_h = 0.1`, `N_x = 64`). -/
theorem taylorGreenOpReal_pos_stencil {N_x : ℕ}
    {r_a_max r_h : ℝ} (hr0 : 0 < r_h) (hr1 : 4 * r_h < 1) (hra : |r_a_max| < 2 * r_h) :
    (∀ m n, 0 ≤ taylorGreenOpReal N_x r_a_max r_h m n) ∧
      (∀ m, 0 < taylorGreenOpReal N_x r_a_max r_h m m) ∧
      (∀ m (j : Fin 2),
        0 < taylorGreenOpReal N_x r_a_max r_h m (Function.update m j (m j + 1))) := by
  have hvel_le : ∀ j m, |taylorGreenVelDisc N_x r_a_max j m| ≤ |r_a_max| := by
    intro j m
    simp only [taylorGreenVelDisc]
    set x := 2 * Real.pi * ((m 0).val : ℝ) / (N_x : ℝ)
    set y := 2 * Real.pi * ((m 1).val : ℝ) / (N_x : ℝ)
    split_ifs
    · rw [abs_mul, abs_mul]
      have h1 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
      have h2 : |Real.cos y| ≤ 1 := Real.abs_cos_le_one y
      have hprod : |Real.sin x| * |Real.cos y| ≤ 1 := by
        nlinarith [abs_nonneg (Real.sin x), abs_nonneg (Real.cos y)]
      nlinarith [abs_nonneg r_a_max]
    · rw [abs_mul, abs_neg, abs_mul]
      have h1 : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
      have h2 : |Real.sin y| ≤ 1 := Real.abs_sin_le_one y
      have hprod : |Real.cos x| * |Real.sin y| ≤ 1 := by
        nlinarith [abs_nonneg (Real.cos x), abs_nonneg (Real.sin y)]
      nlinarith [abs_nonneg r_a_max]
  have hpos_plus : ∀ j m, 0 < r_h + taylorGreenVelDisc N_x r_a_max j m / 2 := by
    intro j m
    have h := (abs_le.mp (hvel_le j m)).1
    linarith
  have hpos_minus : ∀ j m, 0 < r_h - taylorGreenVelDisc N_x r_a_max j m / 2 := by
    intro j m
    have h := (abs_le.mp (hvel_le j m)).2
    linarith
  have hterm_nonneg : ∀ m n (j : Fin 2),
      0 ≤ (if Function.update n j (n j + 1) = m then
            r_h + taylorGreenVelDisc N_x r_a_max j m / 2 else 0) +
          (if Function.update m j (m j + 1) = n then
            r_h - taylorGreenVelDisc N_x r_a_max j m / 2 else 0) := by
    intro m n j
    apply add_nonneg
    · split_ifs
      · exact (hpos_plus j m).le
      · exact le_rfl
    · split_ifs
      · exact (hpos_minus j m).le
      · exact le_rfl
  refine ⟨fun m n => ?_, fun m => ?_, fun m j => ?_⟩
  · simp only [taylorGreenOpReal, Matrix.of_apply]
    apply add_nonneg
    · split_ifs
      · linarith
      · exact le_rfl
    · exact Finset.sum_nonneg fun j _ => hterm_nonneg m n j
  · simp only [taylorGreenOpReal, Matrix.of_apply, ite_true]
    exact add_pos_of_pos_of_nonneg (by linarith) (Finset.sum_nonneg fun j _ => hterm_nonneg m m j)
  · simp only [taylorGreenOpReal, Matrix.of_apply]
    have h0 : 0 ≤ if m = Function.update m j (m j + 1) then 1 - 4 * r_h else 0 := by
      split_ifs
      · linarith
      · exact le_rfl
    have hsum_ge :
        ((if Function.update (Function.update m j (m j + 1)) j
            ((Function.update m j (m j + 1)) j + 1) = m then
            r_h + taylorGreenVelDisc N_x r_a_max j m / 2 else 0) +
          (if Function.update m j (m j + 1) = Function.update m j (m j + 1) then
            r_h - taylorGreenVelDisc N_x r_a_max j m / 2 else 0)) ≤
        ∑ k : Fin 2,
          ((if Function.update (Function.update m j (m j + 1)) k
              ((Function.update m j (m j + 1)) k + 1) = m then
              r_h + taylorGreenVelDisc N_x r_a_max k m / 2 else 0) +
            (if Function.update m k (m k + 1) = Function.update m j (m j + 1) then
              r_h - taylorGreenVelDisc N_x r_a_max k m / 2 else 0)) :=
      Finset.single_le_sum (fun k _ => hterm_nonneg m _ k) (Finset.mem_univ j)
    have hfirst_nonneg : 0 ≤
        if Function.update (Function.update m j (m j + 1)) j
            ((Function.update m j (m j + 1)) j + 1) = m then
            r_h + taylorGreenVelDisc N_x r_a_max j m / 2 else 0 := by
      split_ifs
      · exact (hpos_plus j m).le
      · exact le_rfl
    simp only [ite_true] at hsum_ge
    linarith [hpos_minus j m]

/-- Dirichlet energy drop identity for any real doubly stochastic matrix `A`:
`‖ψ‖² - ‖A ψ‖² = (1 / 2) ∑ i j k, A i j * A i k * (ψ j - ψ k)²`. -/
private lemma doublyStochastic_norm_sq_drop {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hrow : ∀ i, ∑ j, A i j = 1) (hcol : ∀ j, ∑ i, A i j = 1)
    (ψ : ι → ℝ) :
    (∑ i, ψ i ^ 2) - (∑ i, (A *ᵥ ψ) i ^ 2) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, ∑ k, A i j * A i k * (ψ j - ψ k) ^ 2 := by
  have hrow_id : ∀ i,
      (∑ j, A i j * ψ j ^ 2) - (A *ᵥ ψ) i ^ 2 =
        (1 / 2 : ℝ) * ∑ j, ∑ k, A i j * A i k * (ψ j - ψ k) ^ 2 := by
    intro i
    have hexp : ∑ j, ∑ k, A i j * A i k * (ψ j - ψ k) ^ 2 =
        (∑ j, A i j * ψ j ^ 2) * (∑ k, A i k) -
          2 * (∑ j, A i j * ψ j) * (∑ k, A i k * ψ k) +
          (∑ j, A i j) * (∑ k, A i k * ψ k ^ 2) := by
      have hterm : ∀ j k, A i j * A i k * (ψ j - ψ k) ^ 2 =
          (A i j * ψ j ^ 2) * A i k - 2 * (A i j * ψ j) * (A i k * ψ k) +
            A i j * (A i k * ψ k ^ 2) := fun j k => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_mul_sum, ← Finset.mul_sum]
      congr 1; congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (2 * ∑ k, A i k * ψ k) * (A i j * ψ j) =
          (2 * (A i j * ψ j)) * ∑ k, A i k * ψ k by ring, Finset.mul_sum]
    rw [hexp, hrow i, mul_one, one_mul]
    simp only [Matrix.mulVec, dotProduct]
    ring
  have hcol_sum : ∑ i, ψ i ^ 2 = ∑ i, ∑ j, A i j * ψ j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hcol j, one_mul]
  rw [hcol_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hrow_id i

/-- **Exact Convergence to the Constant Mean Steady State** (Section IV, `main.tex:336`):
for any `N_x ≥ 1`, `0 < r_h < 1 / 4`, and `|r_a_max| < 2 r_h` (e.g., `N_x = 64, r_a_max = 0.1,
r_h = 0.1`), iterating `taylorGreenOpReal` from any initial field `φ₀` converges to the uniform
constant steady state `(mean φ₀) • 1` as `t → ∞`. -/
theorem taylorGreenOpReal_converges_to_mean {N_x : ℕ} [NeZero N_x]
    {r_a_max r_h : ℝ} (hr0 : 0 < r_h) (hr1 : 4 * r_h < 1) (hra : |r_a_max| < 2 * r_h)
    (φ₀ : EuclideanSpace ℝ (PeriodicGrid 2 N_x)) :
    let A := taylorGreenOpReal N_x r_a_max r_h
    let meanVal : ℝ := (∑ m : PeriodicGrid 2 N_x, φ₀.ofLp m) / (N_x ^ 2 : ℝ)
    let steady : EuclideanSpace ℝ (PeriodicGrid 2 N_x) := WithLp.toLp 2 (fun _ => meanVal)
    Tendsto (fun t : ℕ => Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ t) φ₀) atTop (𝓝 steady) := by
  intro A meanVal steady
  have hrow := taylorGreenOpReal_row_sum N_x r_a_max r_h
  have hcol := taylorGreenOpReal_col_sum N_x r_a_max r_h
  obtain ⟨hnonneg, hdiag_pos, hnbr_pos⟩ := taylorGreenOpReal_pos_stencil (N_x := N_x) hr0 hr1 hra
  -- Step 1: Strict contraction on nonzero mean-zero vectors
  have hstrict : ∀ ψ : EuclideanSpace ℝ (PeriodicGrid 2 N_x),
      ∑ m, ψ.ofLp m = 0 → ψ ≠ 0 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ψ‖ < ‖ψ‖ := by
    intro ψ hzero hne
    have hdrop := doublyStochastic_norm_sq_drop hrow hcol ψ.ofLp
    have hdrop_nonneg : 0 ≤ ∑ i, ∑ j, ∑ k, A i j * A i k * (ψ.ofLp j - ψ.ofLp k) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (hnonneg i j) (hnonneg i k)) (sq_nonneg _)
    have hnorm_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs]
      linarith
    have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ψ‖ ≤ ‖ψ‖ :=
      le_of_sq_le_sq hnorm_le (norm_nonneg ψ)
    by_contra hnotlt
    have heq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ψ‖ = ‖ψ‖ := le_antisymm hle (not_lt.mp hnotlt)
    have hsum0 : ∑ i, ∑ j, ∑ k, A i j * A i k * (ψ.ofLp j - ψ.ofLp k) ^ 2 = 0 := by
      have hsqeq : ∑ i, ψ.ofLp i ^ 2 = ∑ i, (A *ᵥ ψ.ofLp) i ^ 2 := by
        have := congrArg (· ^ 2) heq
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at this
        simpa only [Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs] using this.symm
      linarith
    have hterm0 : ∀ i j k, A i j * A i k * (ψ.ofLp j - ψ.ofLp k) ^ 2 = 0 := by
      intro i j k
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
          mul_nonneg (mul_nonneg (hnonneg a b) (hnonneg a c)) (sq_nonneg _))).mp hsum0 i
            (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
        Finset.sum_nonneg fun c _ =>
          mul_nonneg (mul_nonneg (hnonneg i b) (hnonneg i c)) (sq_nonneg _))).mp hi j
            (Finset.mem_univ j)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
        mul_nonneg (mul_nonneg (hnonneg i j) (hnonneg i c)) (sq_nonneg _))).mp hj k
          (Finset.mem_univ k)
    have hstep_eq : ∀ m (r : Fin 2), ψ.ofLp m = ψ.ofLp (Function.update m r (m r + 1)) := by
      intro m r
      have ht := hterm0 m m (Function.update m r (m r + 1))
      have hpos : 0 < A m m * A m (Function.update m r (m r + 1)) :=
        mul_pos (hdiag_pos m) (hnbr_pos m r)
      have hsq0 : (ψ.ofLp m - ψ.ofLp (Function.update m r (m r + 1))) ^ 2 = 0 :=
        (mul_eq_zero.mp ht).resolve_left hpos.ne'
      linarith [sq_eq_zero_iff.mp hsq0]
    have hconst : ∀ m : PeriodicGrid 2 N_x, ψ.ofLp m = ψ.ofLp (fun _ => 0) := by
      have hstep0 : ∀ (a : ℕ) (b : ZMod N_x),
          ψ.ofLp (fun r => if r = 0 then (a : ZMod N_x) else b) =
            ψ.ofLp (fun r => if r = 0 then 0 else b) := by
        intro a b
        induction a with
        | zero => simp
        | succ a ih =>
          rw [← ih]
          let m0 : PeriodicGrid 2 N_x := fun r => if r = 0 then (a : ZMod N_x) else b
          have hupd : Function.update m0 0 (m0 0 + 1) =
              (fun r => if r = 0 then ((a + 1 : ℕ) : ZMod N_x) else b) := by
            ext r; fin_cases r <;> simp [m0]
          rw [← hupd]
          exact (hstep_eq m0 0).symm
      have hstep1 : ∀ (b : ℕ),
          ψ.ofLp (fun r => if r = 0 then 0 else (b : ZMod N_x)) = ψ.ofLp (fun _ => 0) := by
        intro b
        induction b with
        | zero =>
          exact congrArg ψ.ofLp (by ext r; fin_cases r <;> simp)
        | succ b ih =>
          rw [← ih]
          let m0 : PeriodicGrid 2 N_x := fun r => if r = 0 then 0 else (b : ZMod N_x)
          have hupd : Function.update m0 1 (m0 1 + 1) =
              (fun r => if r = 0 then 0 else ((b + 1 : ℕ) : ZMod N_x)) := by
            ext r; fin_cases r <;> simp [m0]
          rw [← hupd]
          exact (hstep_eq m0 1).symm
      intro m
      have hm : m = fun r => if r = 0 then ((m 0).val : ZMod N_x) else ((m 1).val : ZMod N_x) := by
        ext r; fin_cases r <;> simp
      rw [hm, hstep0, hstep1]
    have hval0 : ψ.ofLp (fun _ => 0) = 0 := by
      have hsum_c : ∑ m : PeriodicGrid 2 N_x, ψ.ofLp m =
          (Fintype.card (PeriodicGrid 2 N_x) : ℝ) * ψ.ofLp (fun _ => 0) := by
        rw [Finset.sum_congr rfl fun m _ => hconst m, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
      rw [hzero, card_periodicGrid] at hsum_c
      have hcard_pos : (0 : ℝ) < (N_x ^ 2 : ℕ) := by
        have : 0 < N_x := NeZero.pos N_x
        positivity
      nlinarith
    apply hne
    ext m
    rw [hconst m, hval0]
    rfl
  -- Step 2: Uniform spectral contraction factor `ρ < 1` on the mean-zero subspace via compactness
  let S : Set (EuclideanSpace ℝ (PeriodicGrid 2 N_x)) :=
    {ψ | ∑ m, ψ.ofLp m = 0 ∧ ‖ψ‖ = 1}
  have hS_compact : IsCompact S := by
    have hcont_sum :
        Continuous (fun ψ : EuclideanSpace ℝ (PeriodicGrid 2 N_x) => ∑ m, ψ.ofLp m) := by
      let L : EuclideanSpace ℝ (PeriodicGrid 2 N_x) →L[ℝ] ℝ :=
        ∑ m : PeriodicGrid 2 N_x, EuclideanSpace.proj m
      refine L.continuous.congr fun ψ => ?_
      simp [L, EuclideanSpace.proj]
    have hclosed : IsClosed {ψ : EuclideanSpace ℝ (PeriodicGrid 2 N_x) | ∑ m, ψ.ofLp m = 0} :=
      isClosed_eq hcont_sum continuous_const
    have hsphere : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (PeriodicGrid 2 N_x)) 1) :=
      isCompact_sphere 0 1
    have hseq : S = {ψ | ∑ m, ψ.ofLp m = 0} ∩ Metric.sphere 0 1 := by
      ext ψ; simp [S]
    rw [hseq]
    exact hsphere.inter_left hclosed
  have hrho : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ ψ : EuclideanSpace ℝ (PeriodicGrid 2 N_x), ∑ m, ψ.ofLp m = 0 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ψ‖ ≤ ρ * ‖ψ‖ := by
    by_cases hne : S.Nonempty
    · obtain ⟨ψ_max, hψ_mem, hψ_max⟩ :=
        hS_compact.exists_isMaxOn hne
          (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.norm.continuousOn
      refine ⟨‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ψ_max‖, norm_nonneg _, ?_, ?_⟩
      · have hne0 : ψ_max ≠ 0 := by
          intro h0
          have h1 : ‖ψ_max‖ = 1 := hψ_mem.2
          rw [h0, norm_zero] at h1
          norm_num at h1
        have := hstrict ψ_max hψ_mem.1 hne0
        linarith [hψ_mem.2]
      · intro ψ hzero
        by_cases hψ0 : ψ = 0
        · simp [hψ0]
        · have hnorm_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ0
          let u : EuclideanSpace ℝ (PeriodicGrid 2 N_x) := ‖ψ‖⁻¹ • ψ
          have hu_mem : u ∈ S := by
            refine ⟨?_, ?_⟩
            · simp only [u, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hzero, mul_zero]
            · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
                inv_mul_cancel₀ hnorm_pos.ne']
          have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A u‖ ≤
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ψ_max‖ := hψ_max hu_mem
          simp only [u, map_smul, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnorm_pos)] at hle
          calc
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ψ‖
                = ‖ψ‖ * (‖ψ‖⁻¹ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ψ‖) := by
                  rw [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
            _ ≤ ‖ψ‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ψ_max‖ :=
                  mul_le_mul_of_nonneg_left hle hnorm_pos.le
            _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ψ_max‖ * ‖ψ‖ := mul_comm _ _
    · refine ⟨0, le_rfl, zero_lt_one, fun ψ hzero => ?_⟩
      by_cases hψ0 : ψ = 0
      · simp [hψ0]
      · exfalso
        have hnorm_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ0
        apply hne
        refine ⟨‖ψ‖⁻¹ • ψ, ?_, ?_⟩
        · simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hzero, mul_zero]
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
            inv_mul_cancel₀ hnorm_pos.ne']
  obtain ⟨ρ, hρ0, hρ1, hcontr⟩ := hrho
  -- Step 3: Decompose `φ₀ = steady + ψ₀` with `∑ ψ₀ = 0`, `A ^ t steady = steady`, `A ^ t ψ₀ → 0`
  let ψ₀ : EuclideanSpace ℝ (PeriodicGrid 2 N_x) := φ₀ - steady
  have hψ₀_zero : ∑ m, ψ₀.ofLp m = 0 := by
    simp only [ψ₀, steady, PiLp.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, card_periodicGrid, nsmul_eq_mul, meanVal]
    have hcard_ne : (N_x ^ 2 : ℝ) ≠ 0 := by
      have : 0 < N_x := NeZero.pos N_x
      positivity
    push_cast
    rw [mul_div_cancel₀ _ hcard_ne, sub_self]
  have hsum_pres : ∀ (t : ℕ) (ψ : EuclideanSpace ℝ (PeriodicGrid 2 N_x)),
      ∑ m, ψ.ofLp m = 0 → ∑ m, (Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ t) ψ).ofLp m = 0 := by
    intro t ψ hψ
    induction t with
    | zero => simpa using hψ
    | succ k ih =>
      rw [pow_succ', map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have h1step : ∀ w : EuclideanSpace ℝ (PeriodicGrid 2 N_x),
          ∑ m, (Matrix.toEuclideanCLM (𝕜 := ℝ) A w).ofLp m = ∑ m, w.ofLp m := by
        intro w
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Finset.sum_mul, hcol n, one_mul]
      rw [h1step, ih]
  have hpow_contr : ∀ t : ℕ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ t) ψ₀‖ ≤ ρ ^ t * ‖ψ₀‖ := by
    intro t
    induction t with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have h1 := hcontr (Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ k) ψ₀) (hsum_pres k ψ₀ hψ₀_zero)
      calc
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ k) ψ₀)‖
            ≤ ρ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ k) ψ₀‖ := h1
        _ ≤ ρ * (ρ ^ k * ‖ψ₀‖) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (k + 1) * ‖ψ₀‖ := by rw [pow_succ']; ring
  have hsteady_fix : ∀ t : ℕ, Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ t) steady = steady := by
    intro t
    induction t with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih]
      ext m
      simp only [Matrix.ofLp_toEuclideanCLM, steady, Matrix.mulVec, dotProduct]
      rw [← Finset.sum_mul, hrow m, one_mul]
  have hdecomp : ∀ t : ℕ,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ t) φ₀ =
        steady + Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ t) ψ₀ := by
    intro t
    have hsplit : φ₀ = steady + ψ₀ := by simp [ψ₀]
    conv_lhs => rw [hsplit]
    rw [map_add, hsteady_fix t]
  have hψ_tendsto : Tendsto (fun t : ℕ => Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ t) ψ₀)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hpow_contr ?_
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    simpa using hpow.mul_const ‖ψ₀‖
  have hfinal := tendsto_const_nhds (x := steady) |>.add hψ_tendsto
  simpa only [add_zero, ← hdecomp] using hfinal

/-- Discrete initial scalar field `φ₀(p, q) = c * (sin(2π(p + q) / N_x) + 1)` on
`PeriodicGrid 2 N_x` (Section IV, `main.tex:336`). -/
noncomputable def taylorGreenInitDisc (N_x : ℕ) (c : ℝ) :
    EuclideanSpace ℝ (PeriodicGrid 2 N_x) :=
  WithLp.toLp 2 fun m : PeriodicGrid 2 N_x =>
    c * (Real.sin (2 * Real.pi * ((m 0).val + (m 1).val : ℝ) / (N_x : ℝ)) + 1)

private lemma sum_zmod_exp_zero {N : ℕ} [NeZero N] {r : ℤ}
    (hr : ¬ ((N : ℤ) ∣ r)) :
    ∑ k : ZMod N, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k.val : ℂ) / (N : ℂ)) = 0 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (N : ℂ))
  have hterm : ∀ k : ZMod N,
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k.val : ℂ) / (N : ℂ)) = ζ ^ k.val := by
    intro k
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  let e : ZMod N ≃ Fin N :=
    { toFun := fun m => ⟨m.val, m.val_lt⟩
      invFun := fun m => (m.1 : ZMod N)
      left_inv := fun m => ZMod.natCast_zmod_val m
      right_inv := fun m => Fin.ext (ZMod.val_natCast_of_lt m.2) }
  rw [Fintype.sum_equiv e (fun m : ZMod N => ζ ^ m.val) (fun m : Fin N => ζ ^ m.val)
    (fun _ => rfl), Fin.sum_univ_eq_sum_range (fun m : ℕ => ζ ^ m) N]
  have hζne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul := congrArg (· * (N : ℂ)) hn
    rw [div_mul_cancel₀ _ hNne] at hmul
    have hdiv : (r : ℂ) = (n : ℂ) * (N : ℂ) := by
      apply mul_left_cancel₀ hpi
      linear_combination hmul
    have hint : r = n * (N : ℤ) := by exact_mod_cast hdiv
    exact hr ⟨n, by linarith⟩
  have hζN : ζ ^ N = 1 := by
    rw [← Complex.exp_nat_mul]
    have : (N : ℂ) * (2 * Real.pi * Complex.I * (r : ℂ) / (N : ℂ)) =
        (r : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hNne]
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [geom_sum_eq hζne, hζN, sub_self, zero_div]

private lemma sum_zmod_sin_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) (α : ℝ) :
    ∑ k : ZMod N, Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ) + α) = 0 := by
  have hndvd : ¬ ((N : ℤ) ∣ (1 : ℤ)) := by
    rintro ⟨q, hq⟩
    have : (N : ℤ) ∣ 1 := ⟨q, hq⟩
    have := Int.le_of_dvd zero_lt_one this
    omega
  have hsum := sum_zmod_exp_zero (N := N) (r := 1) hndvd
  have hrot : ∑ k : ZMod N,
      Complex.exp ((2 * Real.pi * (k.val : ℝ) / (N : ℝ) + α : ℝ) * Complex.I) = 0 := by
    have hfac : ∀ k : ZMod N,
        Complex.exp ((2 * Real.pi * (k.val : ℝ) / (N : ℝ) + α : ℝ) * Complex.I) =
          Complex.exp ((α : ℂ) * Complex.I) *
            Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (k.val : ℂ) / (N : ℂ)) := by
      intro k
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hfac, ← Finset.mul_sum, hsum, mul_zero]
  have him := congrArg Complex.im hrot
  rw [Complex.im_sum, Complex.zero_im] at him
  convert him using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im]
  ring

private lemma sum_zmod_cos_two_zero {N : ℕ} [NeZero N] (hN : 3 ≤ N) (α : ℝ) :
    ∑ k : ZMod N, Real.cos (2 * (2 * Real.pi * (k.val : ℝ) / (N : ℝ) + α)) = 0 := by
  have hndvd : ¬ ((N : ℤ) ∣ (2 : ℤ)) := by
    rintro ⟨q, hq⟩
    have := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) ⟨q, hq⟩
    omega
  have hsum := sum_zmod_exp_zero (N := N) (r := 2) hndvd
  have hrot : ∑ k : ZMod N,
      Complex.exp ((2 * (2 * Real.pi * (k.val : ℝ) / (N : ℝ) + α) : ℝ) * Complex.I) = 0 := by
    have hfac : ∀ k : ZMod N,
        Complex.exp ((2 * (2 * Real.pi * (k.val : ℝ) / (N : ℝ) + α) : ℝ) * Complex.I) =
          Complex.exp ((2 * α : ℂ) * Complex.I) *
            Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * (k.val : ℂ) / (N : ℂ)) := by
      intro k
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hfac, ← Finset.mul_sum, hsum, mul_zero]
  have hre := congrArg Complex.re hrot
  rw [Complex.re_sum, Complex.zero_re] at hre
  convert hre using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma periodicGrid2Equiv_sum {N_x : ℕ} [NeZero N_x] (f : ZMod N_x → ZMod N_x → ℝ) :
    ∑ m : PeriodicGrid 2 N_x, f (m 0) (m 1) =
      ∑ q : ZMod N_x, ∑ p : ZMod N_x, f p q := by
  let e : PeriodicGrid 2 N_x ≃ ZMod N_x × ZMod N_x :=
    { toFun := fun m => (m 0, m 1)
      invFun := fun p r => if r = 0 then p.1 else p.2
      left_inv := fun m => by ext r; fin_cases r <;> simp
      right_inv := fun p => by ext <;> simp }
  rw [Fintype.sum_equiv e (fun m => f (m 0) (m 1)) (fun p => f p.1 p.2) (fun _ => rfl),
    Fintype.sum_prod_type_right]

private lemma sum_taylorGreen_sin_zero {N_x : ℕ} [NeZero N_x] (hN : 3 ≤ N_x) :
    ∑ m : PeriodicGrid 2 N_x,
      Real.sin (2 * Real.pi * ((m 0).val + (m 1).val : ℝ) / (N_x : ℝ)) = 0 := by
  have hrewrite :
      (fun m : PeriodicGrid 2 N_x =>
        Real.sin (2 * Real.pi * ((m 0).val + (m 1).val : ℝ) / (N_x : ℝ))) =
      (fun m : PeriodicGrid 2 N_x =>
        Real.sin (2 * Real.pi * ((m 0).val : ℝ) / (N_x : ℝ) +
          2 * Real.pi * ((m 1).val : ℝ) / (N_x : ℝ))) := by
    funext m; congr 1; ring
  rw [hrewrite, periodicGrid2Equiv_sum (fun p q =>
    Real.sin (2 * Real.pi * (p.val : ℝ) / (N_x : ℝ) + 2 * Real.pi * (q.val : ℝ) / (N_x : ℝ)))]
  refine Finset.sum_eq_zero fun q _ => ?_
  exact sum_zmod_sin_zero (N := N_x) (by omega) (2 * Real.pi * (q.val : ℝ) / (N_x : ℝ))

private lemma sum_taylorGreen_sin_sq {N_x : ℕ} [NeZero N_x] (hN : 3 ≤ N_x) :
    ∑ m : PeriodicGrid 2 N_x,
      Real.sin (2 * Real.pi * ((m 0).val + (m 1).val : ℝ) / (N_x : ℝ)) ^ 2 =
      (N_x ^ 2 : ℝ) / 2 := by
  have hid : ∀ m : PeriodicGrid 2 N_x,
      Real.sin (2 * Real.pi * ((m 0).val + (m 1).val : ℝ) / (N_x : ℝ)) ^ 2 =
        (1 - Real.cos (2 * (2 * Real.pi * ((m 0).val : ℝ) / (N_x : ℝ) +
          2 * Real.pi * ((m 1).val : ℝ) / (N_x : ℝ)))) / 2 := by
    intro m
    have h := Real.cos_two_mul (2 * Real.pi * ((m 0).val + (m 1).val : ℝ) / (N_x : ℝ))
    have hpyth := Real.sin_sq_add_cos_sq (2 * Real.pi * ((m 0).val + (m 1).val : ℝ) / (N_x : ℝ))
    have harg : 2 * (2 * Real.pi * ((m 0).val + (m 1).val : ℝ) / (N_x : ℝ)) =
        2 * (2 * Real.pi * ((m 0).val : ℝ) / (N_x : ℝ) +
          2 * Real.pi * ((m 1).val : ℝ) / (N_x : ℝ)) := by ring
    rw [harg] at h
    linarith
  simp_rw [hid, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, card_periodicGrid, nsmul_eq_mul, mul_one]
  have hcos0 : ∑ m : PeriodicGrid 2 N_x,
      Real.cos (2 * (2 * Real.pi * ((m 0).val : ℝ) / (N_x : ℝ) +
        2 * Real.pi * ((m 1).val : ℝ) / (N_x : ℝ))) = 0 := by
    rw [periodicGrid2Equiv_sum (fun p q =>
      Real.cos (2 * (2 * Real.pi * (p.val : ℝ) / (N_x : ℝ) +
        2 * Real.pi * (q.val : ℝ) / (N_x : ℝ))))]
    refine Finset.sum_eq_zero fun q _ => ?_
    exact sum_zmod_cos_two_zero (N := N_x) hN (2 * Real.pi * (q.val : ℝ) / (N_x : ℝ))
  rw [hcos0, sub_zero]
  push_cast
  ring

/-- Exact discrete mean and squared norm of `taylorGreenInitDisc N_x c` for `N_x ≥ 3`:
`mean = c` and `‖φ₀‖² = (3 / 2) N_x² c²`, so the steady-state ratio is identically `2 / 3`. -/
theorem taylorGreenInitDisc_mean_and_norm_sq {N_x : ℕ} [NeZero N_x] (hN : 3 ≤ N_x) (c : ℝ) :
    (∑ m : PeriodicGrid 2 N_x, (taylorGreenInitDisc N_x c).ofLp m) = (N_x ^ 2 : ℝ) * c ∧
      ‖taylorGreenInitDisc N_x c‖ ^ 2 = (3 / 2 : ℝ) * (N_x ^ 2 : ℝ) * c ^ 2 := by
  have hsum_sin := sum_taylorGreen_sin_zero hN
  have hsum_sin2 := sum_taylorGreen_sin_sq hN
  constructor
  · simp only [taylorGreenInitDisc]
    have hsplit : ∀ m : PeriodicGrid 2 N_x,
        c * (Real.sin (2 * Real.pi * ((m 0).val + (m 1).val : ℝ) / (N_x : ℝ)) + 1) =
          c * Real.sin (2 * Real.pi * ((m 0).val + (m 1).val : ℝ) / (N_x : ℝ)) + c :=
      fun m => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_sin, mul_zero, zero_add,
      Finset.sum_const, Finset.card_univ, card_periodicGrid, nsmul_eq_mul]
    push_cast
    ring
  · rw [EuclideanSpace.norm_sq_eq]
    simp only [taylorGreenInitDisc, Real.norm_eq_abs, sq_abs]
    have hexp : ∀ m : PeriodicGrid 2 N_x,
        (c * (Real.sin (2 * Real.pi * ((m 0).val + (m 1).val : ℝ) / (N_x : ℝ)) + 1)) ^ 2 =
          c ^ 2 * Real.sin (2 * Real.pi * ((m 0).val + (m 1).val : ℝ) / (N_x : ℝ)) ^ 2 +
            2 * c ^ 2 * Real.sin (2 * Real.pi * ((m 0).val + (m 1).val : ℝ) / (N_x : ℝ)) +
            c ^ 2 := fun m => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_sin2, hsum_sin, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, card_periodicGrid, nsmul_eq_mul]
    push_cast
    ring

/-- **Theoretical Cumulative Success Probability Limit `2 / 3`** (Fig. 3 & Section IV,
`main.tex:324, 336`): for the discrete Taylor–Green vortex with `N_x ≥ 3` (including `N_x = 64`),
`0 < r_h < 1/4`, `|r_a_max| < 2 r_h`, and initial scalar `φ₀ ∝ sin(x + y) + 1` (`c ≠ 0`),
the cumulative success probability `‖A_TG^t φ₀‖² / ‖φ₀‖²` converges to `2 / 3` as `t → ∞`. -/
theorem taylorGreen_cumulative_prob_tendsto_two_thirds {N_x : ℕ} [NeZero N_x] (hN : 3 ≤ N_x)
    {r_a_max r_h c : ℝ} (hr0 : 0 < r_h) (hr1 : 4 * r_h < 1) (hra : |r_a_max| < 2 * r_h)
    (hc : c ≠ 0) :
    let A := taylorGreenOpReal N_x r_a_max r_h
    let φ₀ := taylorGreenInitDisc N_x c
    Tendsto (fun t : ℕ =>
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ t) φ₀‖ ^ 2 / ‖φ₀‖ ^ 2)
      atTop (𝓝 (2 / 3 : ℝ)) := by
  intro A φ₀
  obtain ⟨hsum, hnorm0⟩ := taylorGreenInitDisc_mean_and_norm_sq hN c
  have hNpos : (0 : ℝ) < N_x ^ 2 := by
    have : 0 < N_x := NeZero.pos N_x
    positivity
  have hmean : (∑ m, φ₀.ofLp m) / (N_x ^ 2 : ℝ) = c := by
    rw [hsum, mul_div_cancel_left₀ _ hNpos.ne']
  have hconv := taylorGreenOpReal_converges_to_mean hr0 hr1 hra φ₀
  rw [hmean] at hconv
  have hnorm_tendsto :
      Tendsto (fun t : ℕ => ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ t) φ₀‖ ^ 2)
        atTop (𝓝 (‖(WithLp.toLp 2 (fun _ : PeriodicGrid 2 N_x => c))‖ ^ 2)) :=
    (hconv.norm).pow 2
  have hsteady_norm :
      ‖(WithLp.toLp 2 (fun _ : PeriodicGrid 2 N_x => c))‖ ^ 2 = (N_x ^ 2 : ℝ) * c ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ, card_periodicGrid,
      nsmul_eq_mul]
    push_cast
    rfl
  have hratio : ((N_x ^ 2 : ℝ) * c ^ 2) / ((3 / 2 : ℝ) * (N_x ^ 2 : ℝ) * c ^ 2) = 2 / 3 := by
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    field_simp [hNpos.ne', hc2]
  rw [hsteady_norm] at hnorm_tendsto
  have hdiv := hnorm_tendsto.div_const (‖φ₀‖ ^ 2)
  have hlim : ((N_x ^ 2 : ℝ) * c ^ 2) / ‖φ₀‖ ^ 2 = 2 / 3 := by
    rw [hnorm0, hratio]
  rwa [hlim] at hdiv

/-- **Normalized Quantum State Convergence to `1 / √N`** (Section IV, `main.tex:336`):
for positive `c > 0`, the normalized time-marched quantum state `A_TG^t φ₀ / ‖A_TG^t φ₀‖`
converges to the uniform state with every entry equal to `1 / √(N_x²)` as `t → ∞`. -/
theorem taylorGreen_normalized_state_tendsto_uniform {N_x : ℕ} [NeZero N_x] (hN : 3 ≤ N_x)
    {r_a_max r_h c : ℝ} (hr0 : 0 < r_h) (hr1 : 4 * r_h < 1) (hra : |r_a_max| < 2 * r_h)
    (hc : 0 < c) :
    let A := taylorGreenOpReal N_x r_a_max r_h
    let φ₀ := taylorGreenInitDisc N_x c
    let uniformState : EuclideanSpace ℝ (PeriodicGrid 2 N_x) :=
      WithLp.toLp 2 (fun _ => (Real.sqrt (N_x ^ 2 : ℝ))⁻¹)
    Tendsto (fun t : ℕ =>
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ t) φ₀‖)⁻¹ •
          Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ t) φ₀)
      atTop (𝓝 uniformState) := by
  intro A φ₀ uniformState
  obtain ⟨hsum, _⟩ := taylorGreenInitDisc_mean_and_norm_sq hN c
  have hNpos : (0 : ℝ) < N_x ^ 2 := by
    have : 0 < N_x := NeZero.pos N_x
    positivity
  have hmean : (∑ m, φ₀.ofLp m) / (N_x ^ 2 : ℝ) = c := by
    rw [hsum, mul_div_cancel_left₀ _ hNpos.ne']
  have hconv := taylorGreenOpReal_converges_to_mean hr0 hr1 hra φ₀
  rw [hmean] at hconv
  let steady : EuclideanSpace ℝ (PeriodicGrid 2 N_x) := WithLp.toLp 2 (fun _ => c)
  have hsteady_norm : ‖steady‖ = Real.sqrt (N_x ^ 2 : ℝ) * c := by
    have hsq : ‖steady‖ ^ 2 = (Real.sqrt (N_x ^ 2 : ℝ) * c) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hNpos.le]
      simp only [steady, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
        card_periodicGrid, nsmul_eq_mul]
      push_cast
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hc.le)).mp hsq
  have hsteady_ne : ‖steady‖ ≠ 0 := by
    rw [hsteady_norm]
    positivity
  have hinv := (hconv.norm).inv₀ hsteady_ne
  have hsmul := hinv.smul hconv
  have htarget : ‖steady‖⁻¹ • steady = uniformState := by
    ext m
    simp only [PiLp.smul_apply, smul_eq_mul, steady, uniformState, hsteady_norm]
    have hsq_ne : Real.sqrt (N_x ^ 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hNpos
    field_simp [hsq_ne, hc.ne']
  rwa [htarget] at hsmul

end DiscreteTaylorGreen

section JointNonVacuity

/-- **Joint Non-Vacuity Witness** certifying that all key hypotheses across the 1D, `d`-D,
boundary-condition, and 2D Taylor–Green theorems are simultaneously inhabited on concrete
non-degenerate intended-domain parameters (`N_x = 4` in 1D, `d = 2, N_x = 64, r_a = r_h = 0.1`
in 2D Taylor–Green, and `N = 4, r_h = 0.1` for Neumann/Dirichlet boundary conditions). -/
theorem nonvacuity_intended_domain_witness :
    -- 1D direct block encoding at `N = 4, r_a = 1/10, r_h = 1/10`
    IsBlockEncoding (lcuCircuit1D 4 (1 / 10) (1 / 10) (Real.pi / 2))
      (lcuApproxOp1D 4 (1 / 10) (1 / 10) (Real.pi / 2)) 1 (false, false) ∧
    -- 2D Taylor-Green direct LCU preparation unitary & convergence at `N_x = 64, r_a = r_h = 1/10`
    (∃ V, IsBlockEncoding
      (lcuCircuitMD 2 64 V (taylorGreenVelDisc 64 (1 / 10)) (1 / 10) (Real.pi / 2))
      (lcuApproxOpMD 2 64 (taylorGreenVelDisc 64 (1 / 10)) (1 / 10) (Real.pi / 2))
      1 (⟨0, by have := succ_le_lcuDim 2; omega⟩, false)) ∧
    -- 2D Taylor-Green exact `2/3` cumulative probability limit at `N_x = 64, r_a = r_h = 1/10`
    Tendsto (fun t : ℕ =>
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (taylorGreenOpReal 64 (1 / 10) (1 / 10) ^ t)
          (taylorGreenInitDisc 64 1)‖ ^ 2 /
        ‖taylorGreenInitDisc 64 1‖ ^ 2)
      atTop (𝓝 (2 / 3 : ℝ)) ∧
    -- Homogeneous Neumann boundary condition reflection & loss of `α = 1` in LCU correction
    (1 < (1 - 2 * (1 / 10 : ℝ)) *
      ((1 : ℝ) + 2 * (1 / 10) / (1 - 2 * (1 / 10)) +
        4 * (((1 / 10) / 2) / (1 - 2 * (1 / 10))))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lcuCircuit1D_isBlockEncoding 4 (1 / 10) (1 / 10) (Real.pi / 2) (by norm_num) (by norm_num)
  · obtain ⟨V, hV, hcol⟩ := exists_lcuPrepareMD 2 (r_h := 1 / 10) (by norm_num) (by norm_num)
    exact ⟨V, lcuCircuitMD_isBlockEncoding 2 64 (taylorGreenVelDisc 64 (1 / 10)) (1 / 10)
      (Real.pi / 2) (by norm_num) (by norm_num) hV hcol⟩
  · exact taylorGreen_cumulative_prob_tendsto_two_thirds (N_x := 64) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (neumann_lcu_subnormalization (r_h := 1 / 10) (by norm_num) (by norm_num)).2.2

end JointNonVacuity

end Papers.arxiv_2410_07909
