module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutthikiat Sungkeetanon, Joseph S.
   Gaglione, Robert L. Chapman, Tyler M. Kelly, Howard A. Cushman, Blakeley H. Odom, Bryan
   MacGavin, Gafar A. Elamin, Nathan J. Washuta, Jonathan E. Crosmer, Adam C. DeVoria, John W.
   Sanders, "Unconditionally stable symplectic integrators for the Navier-Stokes equations and
   other dissipative systems", arXiv:2411.13569, https://arxiv.org/abs/2411.13569v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.ZetaValues

/-!
# Unsteady Channel Poiseuille Flow via MacKay Dissipative Symplectic Integrators

Formalization of the unsteady planar Poiseuille flow analysis for MacKay-type discrete
variational integrators applied to the spatial-temporal least-squares Lagrangian of the
non-dimensionalized Navier-Stokes channel flow equation, proved under standard Lean axioms.

## Main declarations
- PDE residual, steady-state profile, and exact Fourier series solution: `poiseuilleResidual`,
  `poiseuilleSteady`, `poiseuilleSteady_pde`, `poiseuilleExactTerm`, `poiseuilleExact`,
  `summable_poiseuilleExactTerm`, `poiseuilleExact_zero_time`, `poiseuilleExact_neg_one`,
  `poiseuilleExact_one`, `poiseuilleExact_zero_space`, `hasSum_poiseuilleSteady_fourier`,
  `tendsto_poiseuilleExact_atTop`, `poiseuilleExact_pde`.
- Parabolic shape-function ansatz and spatial least-squares Lagrangian: `poiseuilleAnsatz`,
  `poiseuilleAnsatzResidual`, `poiseuilleResidual_poiseuilleAnsatz`, `poiseuilleLagrangian`,
  `integral_half_sq_poiseuilleAnsatzResidual`.
- MacKay discrete Lagrangian, discrete momenta, Method I, and Method II:
  `poiseuilleDiscreteLagrangian`, `poiseuille_scalarDiscreteMomentumMinus`,
  `poiseuille_scalarDiscreteMomentumPlus`, `poiseuilleMethod1Step`, `poiseuilleMethod1Factor`,
  `poiseuilleMethod1_iff`, `poiseuilleMethod1Step_sub_steady`,
  `tendsto_poiseuilleMethod1_iterate`, `tendsto_poiseuilleMethod1Step_atTop`,
  `poiseuilleMethod2Step`, `poiseuilleMethod2Factor`, `poiseuilleMethod2_iff`,
  `poiseuilleMethod2Step_sub_steady`, `tendsto_poiseuilleMethod2_iterate`,
  `tendsto_poiseuilleMethod2Step_sub_steady_atTop`.
- Domain-averaged ODE comparison, truncation orders, centerline error, and shape-function floor:
  `integral_poiseuilleAnsatzResidual`, `poiseuilleDomainAvgExact`,
  `poiseuilleDomainAvgExact_ode`, `poiseuilleImplicitEulerStep`,
  `poiseuilleImplicitEuler_local_truncation_bound`, `poiseuilleMethod2Step_eq_crankNicolson`,
  `poiseuilleMethod2_local_truncation_bound`, `poiseuilleRK4Step`,
  `poiseuilleMethod1CenterlineError`, `poiseuilleMethod2CenterlineError`,
  `tendsto_poiseuilleMethod1CenterlineError`, `tendsto_poiseuilleMethod2CenterlineError`,
  `not_exists_poiseuilleAnsatz_exact_solution`, `not_poiseuilleAnsatz_centerline_exact_pde`.

## Source correspondence
- `Sandersetal2024arXiv.tex` (`arXiv:2411.13569`, Section 5): `\label{eq:NS}`,
  `\label{fig:poiseuille2}`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2411_13569

open Filter Topology

/-! ### 1. Channel Poiseuille PDE Residual, Steady Profile & Exact Fourier Solution -/

/-- Non-dimensionalized planar channel Navier-Stokes PDE residual
$\mathcal{R}(u) = -\gamma - \partial_{yy} u + \partial_t u$ for constant pressure gradient
$\gamma$. -/
@[expose] noncomputable def poiseuilleResidual (γ : ℝ) (u : ℝ → ℝ → ℝ) (y t : ℝ) : ℝ :=
  -γ - deriv (deriv (fun z ↦ u z t)) y + deriv (fun s ↦ u y s) t

lemma poiseuilleResidual_def (γ : ℝ) (u : ℝ → ℝ → ℝ) (y t : ℝ) :
    poiseuilleResidual γ u y t =
      -γ - deriv (deriv (fun z ↦ u z t)) y + deriv (fun s ↦ u y s) t := rfl

/-- Steady-state parabolic Poiseuille velocity profile $u_\infty(y) = \frac{1}{2}\gamma(1 - y^2)$
on the channel $y \in [-1, 1]$. -/
@[expose] noncomputable def poiseuilleSteady (γ y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * γ * (1 - y ^ 2)

lemma poiseuilleSteady_def (γ y : ℝ) :
    poiseuilleSteady γ y = (1 / 2 : ℝ) * γ * (1 - y ^ 2) := rfl

@[simp, grind =]
lemma poiseuilleSteady_neg_one (γ : ℝ) : poiseuilleSteady γ (-1) = 0 := by
  rw [poiseuilleSteady_def]; ring

@[simp, grind =]
lemma poiseuilleSteady_one (γ : ℝ) : poiseuilleSteady γ 1 = 0 := by
  rw [poiseuilleSteady_def]; ring

@[simp, grind =]
lemma poiseuilleSteady_zero (γ : ℝ) : poiseuilleSteady γ 0 = (1 / 2 : ℝ) * γ := by
  rw [poiseuilleSteady_def]; ring

/-- First spatial derivative of `poiseuilleSteady γ`. -/
theorem hasDerivAt_poiseuilleSteady (γ y : ℝ) :
    HasDerivAt (poiseuilleSteady γ) (-γ * y) y :=
  ((((hasDerivAt_id y).pow 2).const_sub (1 : ℝ)).const_mul ((1 / 2 : ℝ) * γ)).congr_deriv
    (by simp; ring)

/-- Pointwise first spatial derivative `deriv (poiseuilleSteady γ) y = -γ * y`. -/
theorem deriv_poiseuilleSteady (γ y : ℝ) :
    deriv (poiseuilleSteady γ) y = -γ * y :=
  (hasDerivAt_poiseuilleSteady γ y).deriv

/-- Second spatial derivative of `poiseuilleSteady γ`. -/
theorem hasDerivAt_deriv_poiseuilleSteady (γ y : ℝ) :
    HasDerivAt (deriv (poiseuilleSteady γ)) (-γ) y := by
  rw [show deriv (poiseuilleSteady γ) = fun z ↦ -γ * z from funext (deriv_poiseuilleSteady γ)]
  simpa using (hasDerivAt_id y).const_mul (-γ)

/-- Pointwise second spatial derivative `deriv (deriv (poiseuilleSteady γ)) y = -γ`. -/
theorem deriv_deriv_poiseuilleSteady (γ y : ℝ) :
    deriv (deriv (poiseuilleSteady γ)) y = -γ :=
  (hasDerivAt_deriv_poiseuilleSteady γ y).deriv

/-- The steady-state profile `poiseuilleSteady γ` satisfies $-\gamma - \partial_{yy} u_\infty = 0$
everywhere on $\mathbb{R}$. -/
theorem poiseuilleSteady_pde (γ y : ℝ) :
    -γ - deriv (deriv (poiseuilleSteady γ)) y = 0 := by
  rw [deriv_deriv_poiseuilleSteady]; ring

private noncomputable def oddFreq (m : ℕ) : ℝ :=
  ((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2

private lemma oddFreq_pos (m : ℕ) : 0 < oddFreq m := by
  unfold oddFreq; positivity

private lemma oddFreq_ge_succ (m : ℕ) : ((m + 1 : ℕ) : ℝ) ≤ oddFreq m := by
  unfold oddFreq
  have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hm : ((m + 1 : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m + 1 ≤ 2 * m + 1)
  nlinarith

/-- Individual $m$-th odd Fourier mode of the exact unsteady Poiseuille velocity profile. -/
@[expose] noncomputable def poiseuilleExactTerm (γ y t : ℝ) (m : ℕ) : ℝ :=
  (16 * γ / (((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3)) *
    Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi * (y + 1) / 2) *
    (1 - Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2 * t))

lemma poiseuilleExactTerm_def (γ y t : ℝ) (m : ℕ) :
    poiseuilleExactTerm γ y t m =
      (16 * γ / (((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3)) *
        Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi * (y + 1) / 2) *
        (1 - Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2 * t)) := rfl

/-- Exact unsteady Poiseuille velocity series $u(y, t)$ solving the channel flow initial-boundary
value problem from rest. -/
@[expose] noncomputable def poiseuilleExact (γ y t : ℝ) : ℝ :=
  ∑' m : ℕ, poiseuilleExactTerm γ y t m

lemma poiseuilleExact_def (γ y t : ℝ) :
    poiseuilleExact γ y t = ∑' m : ℕ, poiseuilleExactTerm γ y t m := rfl

private lemma summable_inv_succ_sq : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) :=
  ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)).comp_injective Nat.succ_injective

private lemma odd_cube_ge_succ_sq (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 3 := by
  have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
  have h2 : ((m + 1 : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m + 1 ≤ 2 * m + 1)
  nlinarith [sq_nonneg ((m + 1 : ℕ) : ℝ), sq_nonneg ((2 * m + 1 : ℕ) : ℝ)]

private lemma norm_poiseuilleExactTerm_le (γ y : ℝ) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    ‖poiseuilleExactTerm γ y t m‖ ≤
      (16 * |γ| / Real.pi ^ 3) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
  rw [poiseuilleExactTerm_def, Real.norm_eq_abs, abs_mul, abs_mul]
  have hodd_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3 := by positivity
  have habs_coeff : |16 * γ / (((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3)| =
      (16 * |γ| / Real.pi ^ 3) * (1 / ((2 * m + 1 : ℕ) : ℝ) ^ 3) := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_of_pos hodd_pos]; ring
  have habs_exp : |1 - Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2 * t)| ≤ 1 := by
    have hle1 : Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2)])
    have hpos := Real.exp_pos (-(((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2 * t)
    rw [abs_of_nonneg (by linarith)]; linarith
  have hinv_le : (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 3 ≤ 1 / ((m + 1 : ℕ) : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (odd_cube_ge_succ_sq m)
  rw [habs_coeff]
  calc
    (16 * |γ| / Real.pi ^ 3) * (1 / ((2 * m + 1 : ℕ) : ℝ) ^ 3) *
        |Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi * (y + 1) / 2)| *
        |1 - Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2 * t)|
      ≤ (16 * |γ| / Real.pi ^ 3) * (1 / ((2 * m + 1 : ℕ) : ℝ) ^ 3) * 1 * 1 := by
        gcongr; exact Real.abs_sin_le_one _
    _ ≤ (16 * |γ| / Real.pi ^ 3) * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
        nlinarith [show 0 ≤ 16 * |γ| / Real.pi ^ 3 by positivity]

/-- For every $t \ge 0$, the exact Poiseuille Fourier series is absolutely summable. -/
theorem summable_poiseuilleExactTerm (γ y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (poiseuilleExactTerm γ y t) :=
  .of_norm_bounded (summable_inv_succ_sq.mul_left _) (norm_poiseuilleExactTerm_le γ y ht)

/-- Initial condition $u(y, 0) = 0$ for all $y \in \mathbb{R}$. -/
@[simp, grind =]
theorem poiseuilleExact_zero_time (γ y : ℝ) : poiseuilleExact γ y 0 = 0 := by
  simp [poiseuilleExact_def, poiseuilleExactTerm_def]

/-- No-slip boundary condition $u(-1, t) = 0$ at the lower plate $y = -1$. -/
@[simp, grind =]
theorem poiseuilleExact_neg_one (γ t : ℝ) : poiseuilleExact γ (-1) t = 0 := by
  simp [poiseuilleExact_def, poiseuilleExactTerm_def]

/-- No-slip boundary condition $u(1, t) = 0$ at the upper plate $y = 1$. -/
@[simp, grind =]
theorem poiseuilleExact_one (γ t : ℝ) : poiseuilleExact γ 1 t = 0 := by
  have hterm : ∀ m : ℕ, poiseuilleExactTerm γ 1 t m = 0 := fun m ↦ by
    rw [poiseuilleExactTerm_def,
      show ((2 * m + 1 : ℕ) : ℝ) * Real.pi * (1 + 1) / 2 =
        ((2 * m + 1 : ℕ) : ℝ) * Real.pi by ring, Real.sin_nat_mul_pi]; ring
  simp [poiseuilleExact_def, hterm]

private lemma sin_odd_mul_pi_div_two (m : ℕ) :
    Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2) = (-1 : ℝ) ^ m := by
  rw [show ((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2 = Real.pi / 2 + (m : ℝ) * Real.pi by
    push_cast; ring, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]

/-- Centerline velocity expansion $u(0, t)$ at $y = 0$. -/
theorem poiseuilleExact_zero_space (γ t : ℝ) :
    poiseuilleExact γ 0 t =
      ∑' m : ℕ, (16 * γ / (((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3)) * (-1 : ℝ) ^ m *
        (1 - Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2 * t)) := by
  rw [poiseuilleExact_def]; congr 1 with m
  rw [poiseuilleExactTerm_def,
    show ((2 * m + 1 : ℕ) : ℝ) * Real.pi * (0 + 1) / 2 =
      ((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2 by ring, sin_odd_mul_pi_div_two]

private lemma sin_sum_half_shift_even (y : ℝ) (m : ℕ) :
    Real.sin (2 * Real.pi * ((2 * m : ℕ) : ℝ) * ((y + 1) / 4)) +
      Real.sin (2 * Real.pi * ((2 * m : ℕ) : ℝ) * ((1 - y) / 4)) = 0 := by
  have h1 : 2 * Real.pi * ((2 * m : ℕ) : ℝ) * ((y + 1) / 4) = (m : ℝ) * Real.pi * (y + 1) := by
    push_cast; ring
  have h2 : 2 * Real.pi * ((2 * m : ℕ) : ℝ) * ((1 - y) / 4) =
      -((m : ℝ) * Real.pi * (y + 1)) + ((2 * m : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [h1, h2, Real.sin_add_nat_mul_pi, Real.sin_neg]; simp [pow_mul]

private lemma sin_sum_half_shift_odd (y : ℝ) (m : ℕ) :
    Real.sin (2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ) * ((y + 1) / 4)) +
      Real.sin (2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ) * ((1 - y) / 4)) =
      2 * Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi * (y + 1) / 2) := by
  have h1 : 2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ) * ((y + 1) / 4) =
      ((2 * m + 1 : ℕ) : ℝ) * Real.pi * (y + 1) / 2 := by ring
  have h2 : 2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ) * ((1 - y) / 4) =
      -(((2 * m + 1 : ℕ) : ℝ) * Real.pi * (y + 1) / 2) + ((2 * m + 1 : ℕ) : ℝ) * Real.pi := by ring
  rw [h1, h2, Real.sin_add_nat_mul_pi, Real.sin_neg]; simp [pow_add, pow_mul]; ring

private lemma zeta_sin_k1_value (x : ℝ) :
    (-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1 + 1) / 2 / ((2 * 1 + 1).factorial : ℝ) *
      (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1 + 1))).eval x =
      (2 * Real.pi ^ 3 / 3) * (x ^ 3 - (3 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * x) := by
  have hb3 : Polynomial.bernoulli 3 =
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X - Polynomial.C (3 / 2 : ℚ) * Polynomial.X ^ 2 +
        Polynomial.X ^ 3 := by
    rw [Polynomial.bernoulli_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose,
      _root_.bernoulli]
    ext n
    rcases n with _ | _ | _ | _ | n <;>
      norm_num [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_monomial]
  have heval : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 3)).eval x =
      x ^ 3 - (3 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * x := by rw [hb3]; simp; ring
  change (-1 : ℝ) ^ 2 * (2 * Real.pi) ^ 3 / 2 / ((3 : ℕ).factorial : ℝ) *
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 3)).eval x = _
  have hfact : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [heval, hfact]; ring

private lemma hasSum_odd_of_even_zero {f : ℕ → ℝ} {s : ℝ}
    (heven : HasSum (fun m : ℕ ↦ f (2 * m)) 0) (htot : HasSum f s) :
    HasSum (fun m : ℕ ↦ f (2 * m + 1)) s := by
  have hinj2 : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b h ↦ by dsimp at h; omega
  have hinj2p1 : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun a b h ↦ by dsimp at h; omega
  have heven_if : HasSum (fun n : ℕ ↦ if Even n then f n else 0) 0 := by
    have hcomp : HasSum ((fun n : ℕ ↦ if Even n then f n else 0) ∘ fun m : ℕ ↦ 2 * m) 0 := by
      have h1 :
          ((fun n : ℕ ↦ if Even n then f n else 0) ∘ fun m : ℕ ↦ 2 * m) =
            fun m : ℕ ↦ f (2 * m) :=
        funext fun m ↦ ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul m) h
      rw [h1]; exact heven
    refine (hinj2.hasSum_iff ?_).mp hcomp
    intro n hn; simp only [Set.mem_range, not_exists] at hn
    exact ite_eq_right_iff.mpr fun ⟨m, hm⟩ ↦ absurd (by omega : 2 * m = n) (hn m)
  have hodd_if : HasSum (fun n : ℕ ↦ if ¬Even n then f n else 0) s := by
    have h2 :
        (fun n : ℕ ↦ f n - if Even n then f n else 0) =
          (fun n : ℕ ↦ if ¬Even n then f n else 0) :=
      funext fun n ↦ by by_cases hn : Even n <;> simp [hn]
    rw [← h2]
    simpa using htot.sub heven_if
  have h3 :
      ((fun n : ℕ ↦ if ¬Even n then f n else 0) ∘ fun m : ℕ ↦ 2 * m + 1) =
        fun m : ℕ ↦ f (2 * m + 1) :=
    funext fun m ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩) h
  rw [← h3]
  refine (hinj2p1.hasSum_iff ?_).mpr hodd_if
  intro n hn; simp only [Set.mem_range, not_exists] at hn
  exact ite_eq_right_iff.mpr fun hodd ↦ by
    rw [Nat.not_even_iff_odd] at hodd
    rcases hodd with ⟨m, rfl⟩
    exact absurd rfl (hn m)

/-- Exact odd-harmonic Fourier series representation of the steady parabolic Poiseuille profile
$u_\infty(y) = \frac{1}{2}\gamma(1 - y^2)$ for all $y \in [-1, 1]$. -/
theorem hasSum_poiseuilleSteady_fourier (γ : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum
      (fun m : ℕ ↦ (16 * γ / (((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3)) *
        Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi * (y + 1) / 2))
      (poiseuilleSteady γ y) := by
  rcases hy with ⟨hy_lo, hy_hi⟩
  have hs1 := hasSum_one_div_nat_pow_mul_sin one_ne_zero
    (show (y + 1) / 4 ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
  have hs2 := hasSum_one_div_nat_pow_mul_sin one_ne_zero
    (show (1 - y) / 4 ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
  rw [zeta_sin_k1_value] at hs1 hs2
  have hadd := hs1.add hs2
  have hval :
      (2 * Real.pi ^ 3 / 3) *
          (((y + 1) / 4) ^ 3 - (3 / 2 : ℝ) * ((y + 1) / 4) ^ 2 + (1 / 2 : ℝ) * ((y + 1) / 4)) +
        (2 * Real.pi ^ 3 / 3) *
          (((1 - y) / 4) ^ 3 - (3 / 2 : ℝ) * ((1 - y) / 4) ^ 2 + (1 / 2 : ℝ) * ((1 - y) / 4)) =
        (Real.pi ^ 3 / 16) * (1 - y ^ 2) := by ring
  rw [hval] at hadd
  have heven : HasSum (fun m : ℕ ↦
      1 / ((2 * m : ℕ) : ℝ) ^ (2 * 1 + 1) *
        Real.sin (2 * Real.pi * ((2 * m : ℕ) : ℝ) * ((y + 1) / 4)) +
      1 / ((2 * m : ℕ) : ℝ) ^ (2 * 1 + 1) *
        Real.sin (2 * Real.pi * ((2 * m : ℕ) : ℝ) * ((1 - y) / 4))) 0 := by
    convert hasSum_zero with m
    rw [← mul_add, sin_sum_half_shift_even, mul_zero]
  have hodd := (hasSum_odd_of_even_zero heven hadd).mul_left (8 * γ / Real.pi ^ 3)
  convert hodd using 1
  · ext m; rw [← mul_add, sin_sum_half_shift_odd]; field_simp [Real.pi_ne_zero]; ring
  · rw [poiseuilleSteady_def]; field_simp [Real.pi_ne_zero]; ring

/-- Long-time convergence $u(y, t) \to u_\infty(y)$ as $t \to \infty$ for all $y \in [-1, 1]$. -/
theorem tendsto_poiseuilleExact_atTop (γ : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    Tendsto (fun t : ℝ ↦ poiseuilleExact γ y t) atTop (nhds (poiseuilleSteady γ y)) := by
  rw [← (hasSum_poiseuilleSteady_fourier γ hy).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence
    (summable_inv_succ_sq.mul_left (16 * |γ| / Real.pi ^ 3)) (fun m ↦ ?_)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht m
        exact norm_poiseuilleExactTerm_le γ y ht m)
  have hneg : -(((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2 < 0 := by
    have : 0 < (((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2 := by positivity
    linarith
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2 * t))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
  simpa [poiseuilleExactTerm_def] using
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul
      ((16 * γ / (((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3)) *
        Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi * (y + 1) / 2)))

private noncomputable def poiseuilleSteadyTerm (γ y : ℝ) (m : ℕ) : ℝ :=
  (16 * γ / (((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3)) *
    Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi * (y + 1) / 2)

private noncomputable def poiseuilleTransientTerm (γ y t : ℝ) (m : ℕ) : ℝ :=
  poiseuilleSteadyTerm γ y m * Real.exp (-oddFreq m ^ 2 * t)

private lemma poiseuilleExactTerm_eq_sub (γ y t : ℝ) (m : ℕ) :
    poiseuilleExactTerm γ y t m = poiseuilleSteadyTerm γ y m - poiseuilleTransientTerm γ y t m := by
  rw [poiseuilleExactTerm_def, poiseuilleTransientTerm, poiseuilleSteadyTerm, oddFreq]; ring

private lemma summable_poiseuilleTransientTerm {γ y t : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (ht : 0 ≤ t) : Summable (poiseuilleTransientTerm γ y t) := by
  have heq : poiseuilleTransientTerm γ y t =
      fun m ↦ poiseuilleSteadyTerm γ y m - poiseuilleExactTerm γ y t m := by
    ext m; linarith [poiseuilleExactTerm_eq_sub γ y t m]
  have hsum_s : Summable (poiseuilleSteadyTerm γ y) :=
    (hasSum_poiseuilleSteady_fourier γ hy).summable
  rw [heq]; exact hsum_s.sub (summable_poiseuilleExactTerm γ y ht)

private lemma poiseuilleExact_eq_steady_sub {γ y t : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    poiseuilleExact γ y t = poiseuilleSteady γ y - ∑' m : ℕ, poiseuilleTransientTerm γ y t m := by
  have hs_steady := hasSum_poiseuilleSteady_fourier γ hy
  have hsum_s : Summable (poiseuilleSteadyTerm γ y) := hs_steady.summable
  rw [poiseuilleExact_def, ← hs_steady.tsum_eq]
  change (∑' m : ℕ, poiseuilleExactTerm γ y t m) =
    (∑' m : ℕ, poiseuilleSteadyTerm γ y m) - ∑' m : ℕ, poiseuilleTransientTerm γ y t m
  rw [← hsum_s.tsum_sub (summable_poiseuilleTransientTerm hy ht)]
  refine tsum_congr fun m ↦ poiseuilleExactTerm_eq_sub γ y t m

private lemma exp_neg_oddFreq_sq_le {t₀ : ℝ} (ht₀ : 0 < t₀) (m : ℕ) :
    Real.exp (-oddFreq m ^ 2 * t₀) ≤ (2 / t₀ ^ 2) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
  have ha : 1 ≤ oddFreq m := by
    have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
    linarith [oddFreq_ge_succ m]
  have hx : 0 < oddFreq m ^ 2 * t₀ := by positivity
  have htaylor := Real.sum_le_exp_of_nonneg hx.le 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at htaylor
  have hinv : Real.exp (-oddFreq m ^ 2 * t₀) = (Real.exp (oddFreq m ^ 2 * t₀))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hinv]
  have hle2 : (Real.exp (oddFreq m ^ 2 * t₀))⁻¹ ≤ 2 / (oddFreq m ^ 2 * t₀) ^ 2 := by
    rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]; linarith
  have hsq_ge : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ oddFreq m ^ 2 := by
    have := oddFreq_ge_succ m; nlinarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity]
  have hpow4 : ((m + 1 : ℕ) : ℝ) ^ 2 * t₀ ^ 2 ≤ (oddFreq m ^ 2 * t₀) ^ 2 := by
    have ha2 : 1 ≤ oddFreq m ^ 2 := by nlinarith
    have ha4 : oddFreq m ^ 2 ≤ oddFreq m ^ 4 := by nlinarith [sq_nonneg (oddFreq m)]
    calc ((m + 1 : ℕ) : ℝ) ^ 2 * t₀ ^ 2 ≤ oddFreq m ^ 2 * t₀ ^ 2 := by gcongr
      _ ≤ oddFreq m ^ 4 * t₀ ^ 2 := by gcongr
      _ = (oddFreq m ^ 2 * t₀) ^ 2 := by ring
  calc (Real.exp (oddFreq m ^ 2 * t₀))⁻¹ ≤ 2 / (oddFreq m ^ 2 * t₀) ^ 2 := hle2
    _ ≤ 2 / (((m + 1 : ℕ) : ℝ) ^ 2 * t₀ ^ 2) := by gcongr
    _ = (2 / t₀ ^ 2) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by ring

private lemma norm_oddFreq_sq_mul_transient_le (γ y : ℝ) {t₀ s : ℝ} (ht₀ : 0 < t₀) (hs : t₀ ≤ s)
    (m : ℕ) :
    ‖-oddFreq m ^ 2 * poiseuilleTransientTerm γ y s m‖ ≤
      (8 * |γ| / (Real.pi * t₀ ^ 2)) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
  rw [poiseuilleTransientTerm, poiseuilleSteadyTerm, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_neg, abs_of_pos (sq_pos_of_pos (oddFreq_pos m)), abs_of_pos (Real.exp_pos _)]
  have hodd_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3 := by positivity
  have hcoeff : oddFreq m ^ 2 * |16 * γ / (((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3)| =
      (4 * |γ| / Real.pi) * (1 / ((2 * m + 1 : ℕ) : ℝ)) := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_of_pos hodd_pos, oddFreq]
    field_simp [Real.pi_ne_zero, (show ((2 * m + 1 : ℕ) : ℝ) ≠ 0 by positivity)]; ring
  have h1le : (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * m + 1)
  have hexp_le : Real.exp (-oddFreq m ^ 2 * s) ≤ Real.exp (-oddFreq m ^ 2 * t₀) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_pos_of_pos (oddFreq_pos m)])
  calc
    oddFreq m ^ 2 *
        (|16 * γ / (((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3)| *
          |Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi * (y + 1) / 2)| *
          Real.exp (-oddFreq m ^ 2 * s))
      = (oddFreq m ^ 2 * |16 * γ / (((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3)|) *
          |Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi * (y + 1) / 2)| *
          Real.exp (-oddFreq m ^ 2 * s) := by ring
    _ ≤ ((4 * |γ| / Real.pi) * 1) * 1 *
          ((2 / t₀ ^ 2) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2)) := by
        rw [hcoeff]; gcongr
        · exact Real.abs_sin_le_one _
        · exact hexp_le.trans (exp_neg_oddFreq_sq_le ht₀ m)
    _ = (8 * |γ| / (Real.pi * t₀ ^ 2)) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by ring

private lemma hasDerivAt_poiseuilleExact_time (γ : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ poiseuilleExact γ y s)
      (∑' m : ℕ, oddFreq m ^ 2 * poiseuilleTransientTerm γ y t m) t := by
  have ht0 : 0 < t / 2 := half_pos ht
  have hseries : HasDerivAt (fun s ↦ ∑' m : ℕ, poiseuilleTransientTerm γ y s m)
      (∑' m : ℕ, -oddFreq m ^ 2 * poiseuilleTransientTerm γ y t m) t := by
    refine hasDerivAt_tsum_of_isPreconnected
      (u := fun m ↦ (8 * |γ| / (Real.pi * (t / 2) ^ 2)) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2))
      (summable_inv_succ_sq.mul_left _) isOpen_Ioi (convex_Ioi (t / 2)).isPreconnected
      (fun m s _ ↦ ?_) (fun m s hs ↦ norm_oddFreq_sq_mul_transient_le γ y ht0 (le_of_lt hs) m)
      (show t / 2 < t by linarith) (summable_poiseuilleTransientTerm hy ht.le)
      (show t / 2 < t by linarith)
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-oddFreq m ^ 2 * r))
        (Real.exp (-oddFreq m ^ 2 * s) * (-oddFreq m ^ 2)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-oddFreq m ^ 2)).exp
    convert hexp.const_mul (poiseuilleSteadyTerm γ y m) using 1
    · ext r; rw [poiseuilleTransientTerm]
    · rw [poiseuilleTransientTerm]; ring
  have hsub : HasDerivAt (fun s ↦ poiseuilleSteady γ y - ∑' m : ℕ, poiseuilleTransientTerm γ y s m)
      (0 - ∑' m : ℕ, -oddFreq m ^ 2 * poiseuilleTransientTerm γ y t m) t :=
    (hasDerivAt_const t _).sub hseries
  rw [zero_sub, ← tsum_neg] at hsub
  have hcongr : (fun s ↦ poiseuilleExact γ y s) =ᶠ[nhds t]
      fun s ↦ poiseuilleSteady γ y - ∑' m : ℕ, poiseuilleTransientTerm γ y s m := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact poiseuilleExact_eq_steady_sub hy (le_of_lt hs)
  convert hsub.congr_of_eventuallyEq hcongr using 1
  refine tsum_congr fun m ↦ ?_; ring

private lemma hasDerivAt_deriv_poiseuilleExact_space (γ : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (fun z ↦ poiseuilleExact γ z t))
      (-γ + ∑' m : ℕ, oddFreq m ^ 2 * poiseuilleTransientTerm γ y t m) y := by
  let g0 : ℕ → ℝ → ℝ := fun m z ↦ poiseuilleTransientTerm γ z t m
  let g1 : ℕ → ℝ → ℝ := fun m z ↦
    (16 * γ / (((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3)) *
      (Real.cos (oddFreq m * (z + 1)) * oddFreq m) * Real.exp (-oddFreq m ^ 2 * t)
  let g2 : ℕ → ℝ → ℝ := fun m z ↦ -oddFreq m ^ 2 * poiseuilleTransientTerm γ z t m
  have harg_eq : ∀ m w, oddFreq m * (w + 1) =
      ((2 * m + 1 : ℕ) : ℝ) * Real.pi * (w + 1) / 2 := fun m w ↦ by unfold oddFreq; ring
  have hg01 : ∀ m z, HasDerivAt (g0 m) (g1 m z) z := fun m z ↦ by
    have harg : HasDerivAt (fun w : ℝ ↦ oddFreq m * (w + 1)) (oddFreq m) z := by
      simpa using ((hasDerivAt_id z).add_const (1 : ℝ)).const_mul (oddFreq m)
    have hfn : (fun w : ℝ ↦ (16 * γ / (((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3)) *
        Real.sin (oddFreq m * (w + 1)) * Real.exp (-oddFreq m ^ 2 * t)) = g0 m := by
      ext w; dsimp only [g0]; rw [poiseuilleTransientTerm, poiseuilleSteadyTerm, harg_eq]
    have hder := (harg.sin.const_mul (16 * γ / (((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3))).mul_const
      (Real.exp (-oddFreq m ^ 2 * t))
    rw [hfn] at hder
    exact hder.congr_deriv (by dsimp only [g1])
  have hg12 : ∀ m z, HasDerivAt (g1 m) (g2 m z) z := fun m z ↦ by
    have harg : HasDerivAt (fun w : ℝ ↦ oddFreq m * (w + 1)) (oddFreq m) z := by
      simpa using ((hasDerivAt_id z).add_const (1 : ℝ)).const_mul (oddFreq m)
    exact (((harg.cos.mul_const (oddFreq m)).const_mul
      (16 * γ / (((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3))).mul_const
      (Real.exp (-oddFreq m ^ 2 * t))).congr_deriv
      (by dsimp only [g2]; rw [poiseuilleTransientTerm, poiseuilleSteadyTerm, harg_eq]; ring)
  have hg1_bound : ∀ m z, ‖g1 m z‖ ≤
      (8 * |γ| / Real.pi ^ 2) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := fun m z ↦ by
    simp only [g1, Real.norm_eq_abs, abs_mul, abs_of_pos (oddFreq_pos m),
      abs_of_pos (Real.exp_pos _)]
    have hodd_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3 := by positivity
    have hcoeff : |16 * γ / (((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3)| * oddFreq m =
        (8 * |γ| / Real.pi ^ 2) * (1 / ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_of_pos hodd_pos, oddFreq]
      field_simp [Real.pi_ne_zero, (show ((2 * m + 1 : ℕ) : ℝ) ≠ 0 by positivity)]; ring
    have hexp_le : Real.exp (-oddFreq m ^ 2 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_pos_of_pos (oddFreq_pos m)])
    have hinv_le : (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      have : ((m + 1 : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m + 1 ≤ 2 * m + 1)
      nlinarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity]
    calc
      |16 * γ / (((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3)| *
          (|Real.cos (oddFreq m * (z + 1))| * oddFreq m) * Real.exp (-oddFreq m ^ 2 * t)
        = (|16 * γ / (((2 * m + 1 : ℕ) : ℝ) ^ 3 * Real.pi ^ 3)| * oddFreq m) *
            |Real.cos (oddFreq m * (z + 1))| * Real.exp (-oddFreq m ^ 2 * t) := by ring
      _ ≤ ((8 * |γ| / Real.pi ^ 2) * (1 / ((m + 1 : ℕ) : ℝ) ^ 2)) * 1 * 1 := by
          rw [hcoeff]; gcongr; exact Real.abs_cos_le_one _
      _ = (8 * |γ| / Real.pi ^ 2) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by ring
  have hg1_0 : Summable fun m ↦ g1 m 0 :=
    .of_norm_bounded (summable_inv_succ_sq.mul_left _) (fun m ↦ hg1_bound m 0)
  have hderiv1 : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, deriv (fun w ↦ poiseuilleExact γ w t) z =
      deriv (poiseuilleSteady γ) z - ∑' m : ℕ, g1 m z := fun z hz ↦ by
    have h1 := hasDerivAt_tsum (summable_inv_succ_sq.mul_left (8 * |γ| / Real.pi ^ 2))
      hg01 hg1_bound (summable_poiseuilleTransientTerm (y := 0) (by norm_num) ht.le) z
    have hcongr : (fun w ↦ poiseuilleExact γ w t) =ᶠ[nhds z]
        fun w ↦ poiseuilleSteady γ w - ∑' m : ℕ, g0 m w := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
      exact poiseuilleExact_eq_steady_sub (Set.Ioo_subset_Icc_self hw) ht.le
    rw [hcongr.deriv_eq, deriv_poiseuilleSteady]
    exact ((hasDerivAt_poiseuilleSteady γ z).sub h1).deriv
  have h2 := hasDerivAt_tsum (summable_inv_succ_sq.mul_left (8 * |γ| / (Real.pi * t ^ 2)))
    hg12 (fun m z ↦ norm_oddFreq_sq_mul_transient_le γ z ht le_rfl m) hg1_0 y
  have hfull : HasDerivAt (fun z ↦ deriv (poiseuilleSteady γ) z - ∑' m : ℕ, g1 m z)
      (-γ + ∑' m : ℕ, oddFreq m ^ 2 * poiseuilleTransientTerm γ y t m) y := by
    convert (hasDerivAt_deriv_poiseuilleSteady γ y).sub h2 using 1
    rw [sub_eq_add_neg, ← tsum_neg]
    congr 1
    refine tsum_congr (fun m : ℕ ↦ ?_); dsimp only [g2]; ring
  have hcongr2 : deriv (fun w ↦ poiseuilleExact γ w t) =ᶠ[nhds y]
      fun z ↦ deriv (poiseuilleSteady γ) z - ∑' m : ℕ, g1 m z := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    exact hderiv1 z hz
  exact hfull.congr_of_eventuallyEq hcongr2

/-- Exact PDE satisfaction $-\gamma - \partial_{yy} u + \partial_t u = 0$ for `poiseuilleExact`
on the open channel interior $y \in (-1, 1)$ at every positive time $t > 0$. -/
theorem poiseuilleExact_pde (γ : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1) {t : ℝ} (ht : 0 < t) :
    poiseuilleResidual γ (poiseuilleExact γ) y t = 0 := by
  rw [poiseuilleResidual_def,
    (hasDerivAt_deriv_poiseuilleExact_space γ hy ht).deriv,
    (hasDerivAt_poiseuilleExact_time γ (Set.Ioo_subset_Icc_self hy) ht).deriv]
  ring

/-! ### 2. Parabolic Shape-Function Ansatz & Spatial Least-Squares Lagrangian -/

/-- Parabolic trial velocity profile $\hat{u}(y, t) = v(t)(1 - y^2)$ satisfying the no-slip
boundary conditions $\hat{u}(\pm 1, t) = 0$. -/
@[expose] def poiseuilleAnsatz (v : ℝ → ℝ) (y t : ℝ) : ℝ :=
  v t * (1 - y ^ 2)

lemma poiseuilleAnsatz_def (v : ℝ → ℝ) (y t : ℝ) :
    poiseuilleAnsatz v y t = v t * (1 - y ^ 2) := rfl

@[simp, grind =]
lemma poiseuilleAnsatz_neg_one (v : ℝ → ℝ) (t : ℝ) : poiseuilleAnsatz v (-1) t = 0 := by
  rw [poiseuilleAnsatz_def]; ring

@[simp, grind =]
lemma poiseuilleAnsatz_one (v : ℝ → ℝ) (t : ℝ) : poiseuilleAnsatz v 1 t = 0 := by
  rw [poiseuilleAnsatz_def]; ring

@[simp, grind =]
lemma poiseuilleAnsatz_zero (v : ℝ → ℝ) (t : ℝ) : poiseuilleAnsatz v 0 t = v t := by
  rw [poiseuilleAnsatz_def]; ring

/-- Pointwise PDE residual $\hat{\mathcal{R}}(v, \dot{v}; y) = -\gamma + 2v + \dot{v}(1 - y^2)$
obtained upon substituting $\hat{u}(y, t) = v(t)(1 - y^2)$ into the Navier-Stokes equation. -/
@[expose] def poiseuilleAnsatzResidual (γ v w y : ℝ) : ℝ :=
  -γ + 2 * v + w * (1 - y ^ 2)

lemma poiseuilleAnsatzResidual_def (γ v w y : ℝ) :
    poiseuilleAnsatzResidual γ v w y = -γ + 2 * v + w * (1 - y ^ 2) := rfl

/-- Evaluating `poiseuilleResidual` on `poiseuilleAnsatz v` yields `poiseuilleAnsatzResidual`. -/
theorem poiseuilleResidual_poiseuilleAnsatz {v : ℝ → ℝ} {t : ℝ} (hv : DifferentiableAt ℝ v t)
    (γ y : ℝ) :
    poiseuilleResidual γ (poiseuilleAnsatz v) y t =
      poiseuilleAnsatzResidual γ (v t) (deriv v t) y := by
  rw [poiseuilleResidual_def, poiseuilleAnsatzResidual_def]
  have hy1 : ∀ z : ℝ, HasDerivAt (fun x ↦ poiseuilleAnsatz v x t) (-2 * v t * z) z := fun z ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ poiseuilleAnsatz v x t) (v t * (-2 * z)) z := by
      simpa [poiseuilleAnsatz_def] using
        (((hasDerivAt_id z).pow 2).const_sub (1 : ℝ)).const_mul (v t)
    convert h1 using 1; ring
  have hy2 : HasDerivAt (deriv (fun x ↦ poiseuilleAnsatz v x t)) (-2 * v t) y := by
    rw [show deriv (fun x ↦ poiseuilleAnsatz v x t) = fun z ↦ -2 * v t * z from
      funext fun z ↦ (hy1 z).deriv]
    simpa using (hasDerivAt_id y).const_mul (-2 * v t)
  have ht1 : HasDerivAt (fun s ↦ poiseuilleAnsatz v y s) (deriv v t * (1 - y ^ 2)) t := by
    simpa [poiseuilleAnsatz_def] using hv.hasDerivAt.mul_const (1 - y ^ 2)
  rw [hy2.deriv, ht1.deriv]; ring

/-- Spatial least-squares second-order Lagrangian
$L(v, \dot{v}) = \int_{-1}^{+1} \frac{1}{2} \hat{\mathcal{R}}^2\,\mathrm{d}y$ for the parabolic
ansatz. -/
@[expose] noncomputable def poiseuilleLagrangian (γ v w : ℝ) : ℝ :=
  γ ^ 2 - 4 * γ * v + 4 * v ^ 2 + (4 / 3 : ℝ) * (-γ + 2 * v) * w + (8 / 15 : ℝ) * w ^ 2

lemma poiseuilleLagrangian_def (γ v w : ℝ) :
    poiseuilleLagrangian γ v w =
      γ ^ 2 - 4 * γ * v + 4 * v ^ 2 + (4 / 3 : ℝ) * (-γ + 2 * v) * w + (8 / 15 : ℝ) * w ^ 2 := rfl

/-- Exact evaluation of the spatial integral
$\int_{-1}^{1} \frac{1}{2}\hat{\mathcal{R}}^2\,\mathrm{d}y$ as `poiseuilleLagrangian γ v w`. -/
theorem integral_half_sq_poiseuilleAnsatzResidual (γ v w : ℝ) :
    (∫ y in (-1 : ℝ)..1, (1 / 2 : ℝ) * (poiseuilleAnsatzResidual γ v w y) ^ 2) =
      poiseuilleLagrangian γ v w := by
  let c₀ : ℝ := (1 / 2 : ℝ) * (-γ + 2 * v + w) ^ 2
  let c₂ : ℝ := -w * (-γ + 2 * v + w)
  let c₄ : ℝ := (1 / 2 : ℝ) * w ^ 2
  have hpoly : (fun y : ℝ ↦ (1 / 2 : ℝ) * (poiseuilleAnsatzResidual γ v w y) ^ 2) =
      fun y : ℝ ↦ (c₀ + c₂ * y ^ 2) + c₄ * y ^ 4 := by
    ext y; rw [poiseuilleAnsatzResidual_def]; dsimp [c₀, c₂, c₄]; ring
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ c₀) MeasureTheory.volume (-1) 1 :=
    intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun y : ℝ ↦ c₂ * y ^ 2) MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun y : ℝ ↦ c₄ * y ^ 4) MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
  have hsplit : (∫ y in (-1 : ℝ)..1, (c₀ + c₂ * y ^ 2) + c₄ * y ^ 4) =
      (∫ _ in (-1 : ℝ)..1, c₀) + c₂ * (∫ y in (-1 : ℝ)..1, y ^ 2) +
        c₄ * (∫ y in (-1 : ℝ)..1, y ^ 4) := by
    rw [intervalIntegral.integral_add (hi0.add hi2) hi4,
      intervalIntegral.integral_add hi0 hi2,
      intervalIntegral.integral_const_mul c₂ (fun y : ℝ ↦ y ^ 2),
      intervalIntegral.integral_const_mul c₄ (fun y : ℝ ↦ y ^ 4)]
  rw [hpoly, hsplit, intervalIntegral.integral_const, integral_pow, integral_pow,
    poiseuilleLagrangian_def]
  dsimp [c₀, c₂, c₄]; norm_num; ring

/-! ### 3. MacKay Discrete Lagrangian, Momenta, Method I & Method II -/

/-- MacKay trapezoidal-forward-difference discrete Lagrangian $L_h(v_0, v_1)$ with constant step
size $h$ for the unsteady Poiseuille least-squares Lagrangian. -/
@[expose] noncomputable def poiseuilleDiscreteLagrangian (γ h v₀ v₁ : ℝ) : ℝ :=
  (h / 2) * poiseuilleLagrangian γ v₀ ((v₁ - v₀) / h) +
    (h / 2) * poiseuilleLagrangian γ v₁ ((v₁ - v₀) / h)

lemma poiseuilleDiscreteLagrangian_def (γ h v₀ v₁ : ℝ) :
    poiseuilleDiscreteLagrangian γ h v₀ v₁ =
      (h / 2) * poiseuilleLagrangian γ v₀ ((v₁ - v₀) / h) +
        (h / 2) * poiseuilleLagrangian γ v₁ ((v₁ - v₀) / h) := rfl

private lemma hasDerivAt_poiseuilleLagrangian_comp (γ : ℝ) {v w : ℝ → ℝ} {dv dw x : ℝ}
    (hv : HasDerivAt v dv x) (hw : HasDerivAt w dw x) :
    HasDerivAt (fun z ↦ poiseuilleLagrangian γ (v z) (w z))
      ((-4 * γ + 8 * v x + (8 / 3 : ℝ) * w x) * dv +
        ((4 / 3 : ℝ) * (-γ + 2 * v x) + (16 / 15 : ℝ) * w x) * dw) x := by
  have ha := ((hasDerivAt_const x (γ ^ 2)).sub (hv.const_mul (4 * γ))).add
    ((hv.pow 2).const_mul 4)
  have hb := (((hv.const_mul 2).const_add (-γ)).mul hw).const_mul (4 / 3 : ℝ)
  have hc := (hw.pow 2).const_mul (8 / 15 : ℝ)
  convert (ha.add hb).add hc using 1
  · ext z; rw [poiseuilleLagrangian_def]; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      Pi.pow_apply]; ring
  · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring

private lemma hasDerivAt_poiseuilleDiscreteLagrangian_left (γ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (v₀ v₁ : ℝ) :
    HasDerivAt (fun x ↦ poiseuilleDiscreteLagrangian γ h x v₁)
      (-(16 / (15 * h) * v₁ - (16 / (15 * h) - 8 / 3 + 4 * h) * v₀ +
        (2 * h - 4 / 3) * γ)) v₀ := by
  have hd : HasDerivAt (fun x ↦ (v₁ - x) / h) (-1 / h) v₀ := by
    simpa [neg_div] using ((hasDerivAt_id v₀).const_sub v₁).div_const h
  have h1 := hasDerivAt_poiseuilleLagrangian_comp γ (hasDerivAt_id v₀) hd
  have h2 := hasDerivAt_poiseuilleLagrangian_comp γ (hasDerivAt_const v₀ v₁) hd
  convert (h1.const_mul (h / 2)).add (h2.const_mul (h / 2)) using 1
  · ext x; rw [poiseuilleDiscreteLagrangian_def]; rfl
  · simp only [id_eq]; field_simp [hh]; ring

private lemma hasDerivAt_poiseuilleDiscreteLagrangian_right (γ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (v₀ v₁ : ℝ) :
    HasDerivAt (fun y ↦ poiseuilleDiscreteLagrangian γ h v₀ y)
      ((16 / (15 * h) + 8 / 3 + 4 * h) * v₁ - 16 / (15 * h) * v₀ -
        (2 * h + 4 / 3) * γ) v₁ := by
  have hd : HasDerivAt (fun y ↦ (y - v₀) / h) (1 / h) v₁ := by
    simpa using ((hasDerivAt_id v₁).sub_const v₀).div_const h
  have h1 := hasDerivAt_poiseuilleLagrangian_comp γ (hasDerivAt_const v₁ v₀) hd
  have h2 := hasDerivAt_poiseuilleLagrangian_comp γ (hasDerivAt_id v₁) hd
  convert (h1.const_mul (h / 2)).add (h2.const_mul (h / 2)) using 1
  · ext y; rw [poiseuilleDiscreteLagrangian_def]; rfl
  · simp only [id_eq]; field_simp [hh]; ring

/-- Closed-form left discrete momentum $p_n = -\partial_{v_n} L_h(v_n, v_{n+1})$ for the
unsteady Poiseuille discrete Lagrangian with step size $h \neq 0$. -/
theorem poiseuille_scalarDiscreteMomentumMinus (γ : ℝ) {h : ℝ} (hh : h ≠ 0) (v₀ v₁ : ℝ) :
    VariationalIntegrator.scalarDiscreteMomentumMinus
        (poiseuilleDiscreteLagrangian γ h) v₀ v₁ =
      16 / (15 * h) * v₁ - (16 / (15 * h) - 8 / 3 + 4 * h) * v₀ + (2 * h - 4 / 3) * γ := by
  rw [VariationalIntegrator.scalarDiscreteMomentumMinus_def,
    (hasDerivAt_poiseuilleDiscreteLagrangian_left γ hh v₀ v₁).deriv, neg_neg]

/-- Closed-form right discrete momentum $p_{n+1} = +\partial_{v_{n+1}} L_h(v_n, v_{n+1})$ for the
unsteady Poiseuille discrete Lagrangian with step size $h \neq 0$. -/
theorem poiseuille_scalarDiscreteMomentumPlus (γ : ℝ) {h : ℝ} (hh : h ≠ 0) (v₀ v₁ : ℝ) :
    VariationalIntegrator.scalarDiscreteMomentumPlus
        (poiseuilleDiscreteLagrangian γ h) v₀ v₁ =
      (16 / (15 * h) + 8 / 3 + 4 * h) * v₁ - 16 / (15 * h) * v₀ - (2 * h + 4 / 3) * γ := by
  rw [VariationalIntegrator.scalarDiscreteMomentumPlus_def,
    (hasDerivAt_poiseuilleDiscreteLagrangian_right γ hh v₀ v₁).deriv]

/-- Method I ($p_{n+1} = 0$) single-step update for unsteady Poiseuille flow. -/
@[expose] noncomputable def poiseuilleMethod1Step (γ h v : ℝ) : ℝ :=
  ((8 / 15 : ℝ) * v + γ * h ^ 2 + (2 / 3 : ℝ) * γ * h) /
    ((8 / 15 : ℝ) + 2 * h ^ 2 + (4 / 3 : ℝ) * h)

lemma poiseuilleMethod1Step_def (γ h v : ℝ) :
    poiseuilleMethod1Step γ h v =
      ((8 / 15 : ℝ) * v + γ * h ^ 2 + (2 / 3 : ℝ) * γ * h) /
        ((8 / 15 : ℝ) + 2 * h ^ 2 + (4 / 3 : ℝ) * h) := rfl

/-- Steady-state error contraction factor of Method I for unsteady Poiseuille flow. -/
@[expose] noncomputable def poiseuilleMethod1Factor (h : ℝ) : ℝ :=
  (8 / 15 : ℝ) / ((8 / 15 : ℝ) + 2 * h ^ 2 + (4 / 3 : ℝ) * h)

lemma poiseuilleMethod1Factor_def (h : ℝ) :
    poiseuilleMethod1Factor h =
      (8 / 15 : ℝ) / ((8 / 15 : ℝ) + 2 * h ^ 2 + (4 / 3 : ℝ) * h) := rfl

/-- For $h > 0$, the Method I momentum condition $p_{n+1} = 0$ is equivalent to
$v_1 = \mathrm{poiseuilleMethod1Step}\ \gamma\ h\ v_0$. -/
theorem poiseuilleMethod1_iff (γ : ℝ) {h : ℝ} (hh : 0 < h) (v₀ v₁ : ℝ) :
    VariationalIntegrator.scalarDiscreteMomentumPlus
        (poiseuilleDiscreteLagrangian γ h) v₀ v₁ = 0 ↔
      v₁ = poiseuilleMethod1Step γ h v₀ := by
  rw [poiseuille_scalarDiscreteMomentumPlus γ hh.ne' v₀ v₁, poiseuilleMethod1Step_def]
  have hden : 0 < (8 / 15 : ℝ) + 2 * h ^ 2 + (4 / 3 : ℝ) * h := by positivity
  constructor
  · intro hp
    rw [eq_div_iff hden.ne']
    have hmul : (h / 2) *
        ((16 / (15 * h) + 8 / 3 + 4 * h) * v₁ - 16 / (15 * h) * v₀ - (2 * h + 4 / 3) * γ) = 0 := by
      rw [hp, mul_zero]
    have hexp : (h / 2) *
        ((16 / (15 * h) + 8 / 3 + 4 * h) * v₁ - 16 / (15 * h) * v₀ - (2 * h + 4 / 3) * γ) =
        v₁ * ((8 / 15 : ℝ) + 2 * h ^ 2 + (4 / 3 : ℝ) * h) -
          ((8 / 15 : ℝ) * v₀ + γ * h ^ 2 + (2 / 3 : ℝ) * γ * h) := by
      field_simp [hh.ne']; ring
    linarith
  · intro hv1; rw [hv1]; field_simp [hh.ne', hden.ne']; ring

/-- Exact steady-state error contraction identity for Method I. -/
theorem poiseuilleMethod1Step_sub_steady (γ : ℝ) {h : ℝ} (hh : 0 < h) (v : ℝ) :
    poiseuilleMethod1Step γ h v - (1 / 2 : ℝ) * γ =
      poiseuilleMethod1Factor h * (v - (1 / 2 : ℝ) * γ) := by
  rw [poiseuilleMethod1Step_def, poiseuilleMethod1Factor_def]
  have hden : 0 < (8 / 15 : ℝ) + 2 * h ^ 2 + (4 / 3 : ℝ) * h := by positivity
  field_simp [hden.ne']; ring

/-- For every $h > 0$, the Method I contraction factor lies strictly in $(0, 1)$. -/
theorem poiseuilleMethod1Factor_pos_and_lt_one {h : ℝ} (hh : 0 < h) :
    0 < poiseuilleMethod1Factor h ∧ poiseuilleMethod1Factor h < 1 := by
  rw [poiseuilleMethod1Factor_def]
  have hden : 0 < (8 / 15 : ℝ) + 2 * h ^ 2 + (4 / 3 : ℝ) * h := by positivity
  refine ⟨div_pos (by norm_num) hden, (div_lt_one hden).mpr ?_⟩
  nlinarith [sq_pos_of_ne_zero hh.ne']

private lemma tendsto_affine_contraction {step : ℝ → ℝ} {c r : ℝ} (hr : |r| < 1)
    (hstep : ∀ v : ℝ, step v - c = r * (v - c)) (v₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ step^[n] v₀) atTop (nhds c) := by
  have herr : ∀ n : ℕ, step^[n] v₀ - c = r ^ n * (v₀ - c) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', hstep, ih]; ring
  have hlim : Tendsto (fun n : ℕ ↦ r ^ n * (v₀ - c) + c) atTop (nhds c) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).mul_const (v₀ - c)).add_const c
  exact hlim.congr fun n ↦ by linarith [herr n]

/-- Unconditional convergence of Method I iterates to the steady centerline velocity
$\frac{1}{2}\gamma$ for any $h > 0$ and any initial value $v_0 \in \mathbb{R}$. -/
theorem tendsto_poiseuilleMethod1_iterate (γ : ℝ) {h : ℝ} (hh : 0 < h) (v₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ (poiseuilleMethod1Step γ h)^[n] v₀) atTop (nhds ((1 / 2 : ℝ) * γ)) := by
  have hpos := (poiseuilleMethod1Factor_pos_and_lt_one hh).1
  have hlt := (poiseuilleMethod1Factor_pos_and_lt_one hh).2
  have habs : |poiseuilleMethod1Factor h| < 1 := by rwa [abs_of_pos hpos]
  exact tendsto_affine_contraction habs (poiseuilleMethod1Step_sub_steady γ hh) v₀

/-- Large-step steady-state limit $\lim_{h \to \infty} v_{n+1} = \frac{1}{2}\gamma$ of Method I. -/
theorem tendsto_poiseuilleMethod1Step_atTop (γ v : ℝ) :
    Tendsto (fun h : ℝ ↦ poiseuilleMethod1Step γ h v) atTop (nhds ((1 / 2 : ℝ) * γ)) := by
  have hnum : Tendsto (fun h : ℝ ↦ (8 / 15 : ℝ) * v * (h⁻¹) ^ 2 + γ + (2 / 3 : ℝ) * γ * h⁻¹)
      atTop (nhds ((8 / 15 : ℝ) * v * 0 ^ 2 + γ + (2 / 3 : ℝ) * γ * 0)) :=
    (((tendsto_inv_atTop_zero.pow 2).const_mul ((8 / 15 : ℝ) * v)).add_const γ).add
      (tendsto_inv_atTop_zero.const_mul ((2 / 3 : ℝ) * γ))
  have hden : Tendsto (fun h : ℝ ↦ (8 / 15 : ℝ) * (h⁻¹) ^ 2 + 2 + (4 / 3 : ℝ) * h⁻¹)
      atTop (nhds ((8 / 15 : ℝ) * 0 ^ 2 + 2 + (4 / 3 : ℝ) * 0)) :=
    (((tendsto_inv_atTop_zero.pow 2).const_mul (8 / 15 : ℝ)).add_const 2).add
      (tendsto_inv_atTop_zero.const_mul (4 / 3 : ℝ))
  have hdiv := hnum.div hden (by norm_num)
  rw [show ((8 / 15 : ℝ) * v * 0 ^ 2 + γ + (2 / 3 : ℝ) * γ * 0) /
      ((8 / 15 : ℝ) * 0 ^ 2 + 2 + (4 / 3 : ℝ) * 0) = (1 / 2 : ℝ) * γ by ring] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  simp only [Pi.div_apply, poiseuilleMethod1Step_def]
  have hd : 0 < (8 / 15 : ℝ) + 2 * h ^ 2 + (4 / 3 : ℝ) * h := by positivity
  have hd' : 0 < (8 / 15 : ℝ) * (h⁻¹) ^ 2 + 2 + (4 / 3 : ℝ) * h⁻¹ := by positivity
  field_simp [hh.ne', hd.ne', hd'.ne']

/-- Method II ($p_{n+1} - p_n = 0$) single-step update for unsteady Poiseuille flow. -/
@[expose] noncomputable def poiseuilleMethod2Step (γ h v : ℝ) : ℝ :=
  ((1 - (3 / 2 : ℝ) * h) * v + (3 / 2 : ℝ) * γ * h) / (1 + (3 / 2 : ℝ) * h)

lemma poiseuilleMethod2Step_def (γ h v : ℝ) :
    poiseuilleMethod2Step γ h v =
      ((1 - (3 / 2 : ℝ) * h) * v + (3 / 2 : ℝ) * γ * h) / (1 + (3 / 2 : ℝ) * h) := rfl

/-- Steady-state error amplification factor of Method II for unsteady Poiseuille flow. -/
@[expose] noncomputable def poiseuilleMethod2Factor (h : ℝ) : ℝ :=
  (1 - (3 / 2 : ℝ) * h) / (1 + (3 / 2 : ℝ) * h)

lemma poiseuilleMethod2Factor_def (h : ℝ) :
    poiseuilleMethod2Factor h = (1 - (3 / 2 : ℝ) * h) / (1 + (3 / 2 : ℝ) * h) := rfl

/-- For $h > 0$, the Method II discrete momentum conservation condition $p_{n+1} - p_n = 0$ is
equivalent to $v_1 = \mathrm{poiseuilleMethod2Step}\ \gamma\ h\ v_0$. -/
theorem poiseuilleMethod2_iff (γ : ℝ) {h : ℝ} (hh : 0 < h) (v₀ v₁ : ℝ) :
    VariationalIntegrator.scalarDiscreteMomentumPlus
        (poiseuilleDiscreteLagrangian γ h) v₀ v₁ -
      VariationalIntegrator.scalarDiscreteMomentumMinus
        (poiseuilleDiscreteLagrangian γ h) v₀ v₁ = 0 ↔
      v₁ = poiseuilleMethod2Step γ h v₀ := by
  rw [poiseuille_scalarDiscreteMomentumPlus γ hh.ne' v₀ v₁,
    poiseuille_scalarDiscreteMomentumMinus γ hh.ne' v₀ v₁, poiseuilleMethod2Step_def]
  have hden : 0 < 1 + (3 / 2 : ℝ) * h := by positivity
  have hfac : ((16 / (15 * h) + 8 / 3 + 4 * h) * v₁ - 16 / (15 * h) * v₀ - (2 * h + 4 / 3) * γ) -
      (16 / (15 * h) * v₁ - (16 / (15 * h) - 8 / 3 + 4 * h) * v₀ + (2 * h - 4 / 3) * γ) =
      (8 / 3 : ℝ) * ((1 + (3 / 2 : ℝ) * h) * v₁ -
        ((1 - (3 / 2 : ℝ) * h) * v₀ + (3 / 2 : ℝ) * γ * h)) := by ring
  rw [hfac, mul_eq_zero]
  constructor
  · rintro (h0 | hlin)
    · norm_num at h0
    · rw [eq_div_iff hden.ne']; linarith
  · intro hv1; right; rw [hv1]; field_simp [hden.ne']; ring

/-- Exact steady-state error contraction identity for Method II. -/
theorem poiseuilleMethod2Step_sub_steady (γ : ℝ) {h : ℝ} (hh : 0 < h) (v : ℝ) :
    poiseuilleMethod2Step γ h v - (1 / 2 : ℝ) * γ =
      poiseuilleMethod2Factor h * (v - (1 / 2 : ℝ) * γ) := by
  rw [poiseuilleMethod2Step_def, poiseuilleMethod2Factor_def]
  have hden : 0 < 1 + (3 / 2 : ℝ) * h := by positivity
  field_simp [hden.ne']; ring

/-- For every $h > 0$, the Method II amplification factor satisfies $|r(h)| < 1$. -/
theorem abs_poiseuilleMethod2Factor_lt_one {h : ℝ} (hh : 0 < h) :
    |poiseuilleMethod2Factor h| < 1 := by
  rw [poiseuilleMethod2Factor_def, abs_div, abs_of_pos (by positivity : 0 < 1 + (3 / 2 : ℝ) * h),
    div_lt_one (by positivity : 0 < 1 + (3 / 2 : ℝ) * h), abs_lt]
  constructor <;> linarith

/-- Unconditional convergence of Method II iterates to the steady centerline velocity
$\frac{1}{2}\gamma$ for any $h > 0$ and any initial value $v_0 \in \mathbb{R}$. -/
theorem tendsto_poiseuilleMethod2_iterate (γ : ℝ) {h : ℝ} (hh : 0 < h) (v₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ (poiseuilleMethod2Step γ h)^[n] v₀) atTop (nhds ((1 / 2 : ℝ) * γ)) :=
  tendsto_affine_contraction (abs_poiseuilleMethod2Factor_lt_one hh)
    (poiseuilleMethod2Step_sub_steady γ hh) v₀

/-- Large-step sign-reversal limit of Method II: as $h \to \infty$, the steady-state error flips
sign without damping. -/
theorem tendsto_poiseuilleMethod2Step_sub_steady_atTop (γ v : ℝ) :
    Tendsto (fun h : ℝ ↦ poiseuilleMethod2Step γ h v - (1 / 2 : ℝ) * γ)
      atTop (nhds (-(v - (1 / 2 : ℝ) * γ))) := by
  have hfac : Tendsto poiseuilleMethod2Factor atTop (nhds (-1)) := by
    have hdiv := (tendsto_inv_atTop_zero.sub_const (3 / 2 : ℝ)).div
      (tendsto_inv_atTop_zero.add_const (3 / 2 : ℝ)) (by norm_num)
    rw [show (0 - (3 / 2 : ℝ)) / (0 + (3 / 2 : ℝ)) = -1 by norm_num] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    simp only [Pi.div_apply, poiseuilleMethod2Factor_def]
    field_simp [hh.ne', (by positivity : 0 < 1 + (3 / 2 : ℝ) * h).ne',
      (by positivity : 0 < h⁻¹ + (3 / 2 : ℝ)).ne']
  have hlim : Tendsto (fun h : ℝ ↦ poiseuilleMethod2Factor h * (v - (1 / 2 : ℝ) * γ))
      atTop (nhds (-1 * (v - (1 / 2 : ℝ) * γ))) := hfac.mul_const (v - (1 / 2 : ℝ) * γ)
  rw [neg_one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  exact (poiseuilleMethod2Step_sub_steady γ hh v).symm

/-! ### 4. Domain-Averaged ODE Comparison, Centerline Error & Shape-Function Floor -/

/-- Exact spatial integral of the parabolic ansatz residual:
$\int_{-1}^{1} \hat{\mathcal{R}}\,\mathrm{d}y = -2\gamma + 4v + \frac{4}{3}\dot{v}$. -/
theorem integral_poiseuilleAnsatzResidual (γ v w : ℝ) :
    (∫ y in (-1 : ℝ)..1, poiseuilleAnsatzResidual γ v w y) =
      -2 * γ + 4 * v + (4 / 3 : ℝ) * w := by
  have hpoly : (fun y : ℝ ↦ poiseuilleAnsatzResidual γ v w y) =
      fun y : ℝ ↦ (-γ + 2 * v + w) + (-w) * y ^ 2 := by
    ext y; rw [poiseuilleAnsatzResidual_def]; ring
  have hlin : (∫ y in (-1 : ℝ)..1, (-γ + 2 * v + w) + (-w) * y ^ 2) =
      (∫ _ in (-1 : ℝ)..1, (-γ + 2 * v + w)) + (-w) * ∫ y in (-1 : ℝ)..1, y ^ 2 := by
    rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul (-w) (fun y : ℝ ↦ y ^ 2)]
  rw [hpoly, hlin, intervalIntegral.integral_const, integral_pow]
  norm_num; ring

/-- Exact solution $v(t) = \frac{1}{2}\gamma(1 - e^{-3t})$ to the domain-averaged ODE
$-2\gamma + 4v + \frac{4}{3}\dot{v} = 0$, $v(0) = 0$. -/
@[expose] noncomputable def poiseuilleDomainAvgExact (γ t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * γ * (1 - Real.exp (-3 * t))

lemma poiseuilleDomainAvgExact_def (γ t : ℝ) :
    poiseuilleDomainAvgExact γ t = (1 / 2 : ℝ) * γ * (1 - Real.exp (-3 * t)) := rfl

@[simp, grind =]
lemma poiseuilleDomainAvgExact_zero (γ : ℝ) : poiseuilleDomainAvgExact γ 0 = 0 := by
  simp [poiseuilleDomainAvgExact_def]

/-- Derivative identity $\dot{v}(t) = \frac{3}{2}\gamma - 3v(t)$ for `poiseuilleDomainAvgExact`. -/
theorem hasDerivAt_poiseuilleDomainAvgExact (γ t : ℝ) :
    HasDerivAt (poiseuilleDomainAvgExact γ)
      ((3 / 2 : ℝ) * γ - 3 * poiseuilleDomainAvgExact γ t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -3 * s) (-3) t := by
    simpa using (hasDerivAt_id t).const_mul (-3 : ℝ)
  convert ((h1.exp).const_sub (1 : ℝ)).const_mul ((1 / 2 : ℝ) * γ) using 1
  · ext s; rw [poiseuilleDomainAvgExact_def]
  · rw [poiseuilleDomainAvgExact_def]; ring

/-- `poiseuilleDomainAvgExact` solves the domain-averaged ODE
$-2\gamma + 4v(t) + \frac{4}{3}\dot{v}(t) = 0$ for all $t \in \mathbb{R}$. -/
theorem poiseuilleDomainAvgExact_ode (γ t : ℝ) :
    -2 * γ + 4 * poiseuilleDomainAvgExact γ t +
      (4 / 3 : ℝ) * deriv (poiseuilleDomainAvgExact γ) t = 0 := by
  rw [(hasDerivAt_poiseuilleDomainAvgExact γ t).deriv]; ring

/-- Long-time convergence of `poiseuilleDomainAvgExact γ` to $\frac{1}{2}\gamma$. -/
theorem tendsto_poiseuilleDomainAvgExact (γ : ℝ) :
    Tendsto (poiseuilleDomainAvgExact γ) atTop (nhds ((1 / 2 : ℝ) * γ)) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-3 * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hlim : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * γ * (1 - Real.exp (-3 * t)))
      atTop (nhds ((1 / 2 : ℝ) * γ * (1 - 0))) :=
    (tendsto_const_nhds.sub hexp).const_mul ((1 / 2 : ℝ) * γ)
  rw [show ((1 / 2 : ℝ) * γ * (1 - 0)) = (1 / 2 : ℝ) * γ by ring] at hlim
  exact hlim.congr fun t ↦ (poiseuilleDomainAvgExact_def γ t).symm

/-- Implicit Euler single-step update $v_{n+1} = (v_n + \frac{3}{2}\gamma h)/(1 + 3h)$ for the
domain-averaged ODE $\dot{v} = \frac{3}{2}\gamma - 3v$. -/
@[expose] noncomputable def poiseuilleImplicitEulerStep (γ h v : ℝ) : ℝ :=
  (v + (3 / 2 : ℝ) * γ * h) / (1 + 3 * h)

lemma poiseuilleImplicitEulerStep_def (γ h v : ℝ) :
    poiseuilleImplicitEulerStep γ h v = (v + (3 / 2 : ℝ) * γ * h) / (1 + 3 * h) := rfl

/-- Characterization of `poiseuilleImplicitEulerStep` via
$v_1 - v_0 = h(\frac{3}{2}\gamma - 3v_1)$ for $h \ge 0$. -/
theorem poiseuilleImplicitEulerStep_iff (γ : ℝ) {h : ℝ} (hh : 0 ≤ h) (v₀ v₁ : ℝ) :
    v₁ - v₀ = h * ((3 / 2 : ℝ) * γ - 3 * v₁) ↔
      v₁ = poiseuilleImplicitEulerStep γ h v₀ := by
  rw [poiseuilleImplicitEulerStep_def, eq_div_iff (by linarith : (1 + 3 * h) ≠ 0)]
  constructor <;> intro heq <;> linarith

/-- Second-order ($O(h^2)$) local truncation error bound of implicit Euler relative to
`poiseuilleDomainAvgExact`. -/
theorem poiseuilleImplicitEuler_local_truncation_bound (γ t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |poiseuilleImplicitEulerStep γ h (poiseuilleDomainAvgExact γ t) -
        poiseuilleDomainAvgExact γ (t + h)| ≤
      9 * |poiseuilleDomainAvgExact γ t - (1 / 2 : ℝ) * γ| * h ^ 2 := by
  have hden : 0 < 1 + 3 * h := by linarith
  have hexp_split : poiseuilleDomainAvgExact γ (t + h) - (1 / 2 : ℝ) * γ =
      Real.exp (-3 * h) * (poiseuilleDomainAvgExact γ t - (1 / 2 : ℝ) * γ) := by
    rw [poiseuilleDomainAvgExact_def, poiseuilleDomainAvgExact_def,
      show -3 * (t + h) = -3 * h + -3 * t by ring, Real.exp_add]; ring
  have hstep_split : poiseuilleImplicitEulerStep γ h (poiseuilleDomainAvgExact γ t) -
      (1 / 2 : ℝ) * γ =
      (1 / (1 + 3 * h)) * (poiseuilleDomainAvgExact γ t - (1 / 2 : ℝ) * γ) := by
    rw [poiseuilleImplicitEulerStep_def]; field_simp [hden.ne']; ring
  have hlow : Real.exp (-3 * h) ≤ 1 / (1 + 3 * h) := by
    rw [show Real.exp (-3 * h) = (Real.exp (3 * h))⁻¹ by rw [← Real.exp_neg]; congr 1; ring,
      one_div]
    exact inv_anti₀ hden (by linarith [Real.add_one_le_exp (3 * h)])
  have hhigh : 1 / (1 + 3 * h) - Real.exp (-3 * h) ≤ 9 * h ^ 2 := by
    have hmul : (1 + 3 * h) * (1 - 3 * h) ≤ (1 + 3 * h) * Real.exp (-3 * h) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-3 * h)]) hden.le
    rw [div_sub' hden.ne', div_le_iff₀ hden]; nlinarith [sq_nonneg h]
  rw [show poiseuilleImplicitEulerStep γ h (poiseuilleDomainAvgExact γ t) -
      poiseuilleDomainAvgExact γ (t + h) =
      (1 / (1 + 3 * h) - Real.exp (-3 * h)) * (poiseuilleDomainAvgExact γ t - (1 / 2 : ℝ) * γ) by
    linarith [hexp_split, hstep_split], abs_mul, abs_of_nonneg (sub_nonneg.mpr hlow)]
  calc
    (1 / (1 + 3 * h) - Real.exp (-3 * h)) * |poiseuilleDomainAvgExact γ t - (1 / 2 : ℝ) * γ|
      ≤ (9 * h ^ 2) * |poiseuilleDomainAvgExact γ t - (1 / 2 : ℝ) * γ| := by gcongr
    _ = 9 * |poiseuilleDomainAvgExact γ t - (1 / 2 : ℝ) * γ| * h ^ 2 := by ring

/-- Method II coincides identically with the trapezoidal / Crank-Nicolson discretization
$v_1 - v_0 = \frac{h}{2}(f(v_0) + f(v_1))$ of the domain-averaged ODE
$\dot{v} = \frac{3}{2}\gamma - 3v$. -/
theorem poiseuilleMethod2Step_eq_crankNicolson (γ : ℝ) {h : ℝ} (hh : 0 ≤ h) (v₀ v₁ : ℝ) :
    v₁ - v₀ = (h / 2) * (((3 / 2 : ℝ) * γ - 3 * v₀) + ((3 / 2 : ℝ) * γ - 3 * v₁)) ↔
      v₁ = poiseuilleMethod2Step γ h v₀ := by
  rw [poiseuilleMethod2Step_def, eq_div_iff (by linarith : (1 + (3 / 2 : ℝ) * h) ≠ 0)]
  constructor <;> intro heq <;> linarith

private lemma exp_neg_ge_taylor3 {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have hanti : AntitoneOn (fun y : ℝ ↦ Real.exp (-y) - (1 - y + y ^ 2 / 2)) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop) (by fun_prop) fun y _ ↦ ?_
    have h1 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-y)) y := by
      simpa using (hasDerivAt_id y).neg.exp
    have h2 : HasDerivAt (fun z : ℝ ↦ 1 - z + z ^ 2 / 2) (-1 + y) y :=
      (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
        (((hasDerivAt_id y).pow 2).div_const 2)).congr_deriv (by norm_num)
    have hd : HasDerivAt (fun z : ℝ ↦ Real.exp (-z) - (1 - z + z ^ 2 / 2))
        (-Real.exp (-y) - (-1 + y)) y := h1.sub h2
    rw [hd.deriv]; linarith [Real.add_one_le_exp (-y)]
  have hquad : ∀ y : ℝ, 0 ≤ y → Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := fun y hy ↦ by
    have h0 := hanti (le_refl (0 : ℝ)) hy hy
    simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, add_zero, sub_self] at h0
    linarith
  have hmono : MonotoneOn (fun y : ℝ ↦ Real.exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6))
      (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun y hy ↦ ?_
    have hy0 : 0 ≤ y := interior_subset hy
    have h1 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-y)) y := by
      simpa using (hasDerivAt_id y).neg.exp
    have h2 : HasDerivAt (fun z : ℝ ↦ 1 - z + z ^ 2 / 2 - z ^ 3 / 6) (-1 + y - y ^ 2 / 2) y :=
      ((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
        (((hasDerivAt_id y).pow 2).div_const 2)).sub
        (((hasDerivAt_id y).pow 3).div_const 6)).congr_deriv (by norm_num; ring)
    have hd : HasDerivAt (fun z : ℝ ↦ Real.exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6))
        (-Real.exp (-y) - (-1 + y - y ^ 2 / 2)) y := h1.sub h2
    rw [hd.deriv]; linarith [hquad y hy0]
  have h0 := hmono (le_refl (0 : ℝ)) hx hx
  simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero, sub_self] at h0
  linarith

/-- Third-order ($O(h^3)$) Crank-Nicolson local truncation error bound of Method II relative to
`poiseuilleDomainAvgExact`. -/
theorem poiseuilleMethod2_local_truncation_bound (γ t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |poiseuilleMethod2Step γ h (poiseuilleDomainAvgExact γ t) -
        poiseuilleDomainAvgExact γ (t + h)| ≤
      (27 / 4 : ℝ) * |poiseuilleDomainAvgExact γ t - (1 / 2 : ℝ) * γ| * h ^ 3 := by
  have hden : 0 < 1 + (3 / 2 : ℝ) * h := by linarith
  have hexp_split : poiseuilleDomainAvgExact γ (t + h) - (1 / 2 : ℝ) * γ =
      Real.exp (-3 * h) * (poiseuilleDomainAvgExact γ t - (1 / 2 : ℝ) * γ) := by
    rw [poiseuilleDomainAvgExact_def, poiseuilleDomainAvgExact_def,
      show -3 * (t + h) = -3 * h + -3 * t by ring, Real.exp_add]; ring
  have hstep_split : poiseuilleMethod2Step γ h (poiseuilleDomainAvgExact γ t) -
      (1 / 2 : ℝ) * γ =
      poiseuilleMethod2Factor h * (poiseuilleDomainAvgExact γ t - (1 / 2 : ℝ) * γ) := by
    rw [poiseuilleMethod2Step_def, poiseuilleMethod2Factor_def]; field_simp [hden.ne']; ring
  have hfac_bound : |poiseuilleMethod2Factor h - Real.exp (-3 * h)| ≤ (27 / 4 : ℝ) * h ^ 3 := by
    set D : ℝ := 1 + 3 * h + (3 * h) ^ 2 / 2 + (3 * h) ^ 3 / 6
    have hD_ge1 : 1 ≤ D := by dsimp [D]; nlinarith [sq_nonneg h, pow_nonneg hh 3]
    have hD_pos : 0 < D := by linarith
    have htaylor := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 3 * h) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at htaylor
    have hD_le_exp : D ≤ Real.exp (3 * h) := by dsimp [D]; linarith
    have hexp_hi : Real.exp (-3 * h) ≤ D⁻¹ := by
      rw [show Real.exp (-3 * h) = (Real.exp (3 * h))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
      exact inv_anti₀ hD_pos hD_le_exp
    have hexp_lo := exp_neg_ge_taylor3 (by linarith : 0 ≤ 3 * h)
    rw [← neg_mul] at hexp_lo
    rw [poiseuilleMethod2Factor_def, abs_le]
    constructor
    · have h1 : -(27 / 4 * h ^ 3) ≤ (1 - 3 / 2 * h) / (1 + 3 / 2 * h) - D⁻¹ := by
        rw [le_sub_iff_add_le,
          show -(27 / 4 * h ^ 3) + D⁻¹ = (1 - 27 / 4 * h ^ 3 * D) / D by
            field_simp [hD_pos.ne']; ring,
          div_le_div_iff₀ hD_pos hden]
        have hh3_den : 0 ≤ h ^ 3 * (1 + (3 / 2 : ℝ) * h) := mul_nonneg (pow_nonneg hh 3) hden.le
        dsimp [D]; nlinarith [pow_nonneg hh 3, pow_nonneg hh 4]
      linarith
    · have h2 : (1 - 3 / 2 * h) / (1 + 3 / 2 * h) -
          (1 - 3 * h + (3 * h) ^ 2 / 2 - (3 * h) ^ 3 / 6) ≤ 27 / 4 * h ^ 3 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hden]
        nlinarith [pow_nonneg hh 3, pow_nonneg hh 4]
      linarith
  rw [show poiseuilleMethod2Step γ h (poiseuilleDomainAvgExact γ t) -
      poiseuilleDomainAvgExact γ (t + h) =
      (poiseuilleMethod2Factor h - Real.exp (-3 * h)) *
        (poiseuilleDomainAvgExact γ t - (1 / 2 : ℝ) * γ) by linarith [hexp_split, hstep_split],
    abs_mul]
  calc
    |poiseuilleMethod2Factor h - Real.exp (-3 * h)| *
        |poiseuilleDomainAvgExact γ t - (1 / 2 : ℝ) * γ|
      ≤ ((27 / 4 : ℝ) * h ^ 3) * |poiseuilleDomainAvgExact γ t - (1 / 2 : ℝ) * γ| := by gcongr
    _ = (27 / 4 : ℝ) * |poiseuilleDomainAvgExact γ t - (1 / 2 : ℝ) * γ| * h ^ 3 := by ring

/-- Classical explicit fourth-order Runge-Kutta (RK4) single-step update for the domain-averaged
ODE $\dot{v} = \frac{3}{2}\gamma - 3v$. -/
@[expose] noncomputable def poiseuilleRK4Step (γ h v : ℝ) : ℝ :=
  let f : ℝ → ℝ := fun w ↦ (3 / 2 : ℝ) * γ - 3 * w
  let k₁ := f v
  let k₂ := f (v + (h / 2) * k₁)
  let k₃ := f (v + (h / 2) * k₂)
  let k₄ := f (v + h * k₃)
  v + (h / 6) * (k₁ + 2 * k₂ + 2 * k₃ + k₄)

lemma poiseuilleRK4Step_def (γ h v : ℝ) :
    poiseuilleRK4Step γ h v =
      let f : ℝ → ℝ := fun w ↦ (3 / 2 : ℝ) * γ - 3 * w
      let k₁ := f v
      let k₂ := f (v + (h / 2) * k₁)
      let k₃ := f (v + (h / 2) * k₂)
      let k₄ := f (v + h * k₃)
      v + (h / 6) * (k₁ + 2 * k₂ + 2 * k₃ + k₄) := rfl

/-- Polynomial amplification expansion of `poiseuilleRK4Step` matching the degree-4 Taylor
polynomial of $e^{-3h}$. -/
theorem poiseuilleRK4Step_sub_steady (γ h v : ℝ) :
    poiseuilleRK4Step γ h v - (1 / 2 : ℝ) * γ =
      (1 - 3 * h + (9 / 2 : ℝ) * h ^ 2 - (9 / 2 : ℝ) * h ^ 3 + (27 / 8 : ℝ) * h ^ 4) *
        (v - (1 / 2 : ℝ) * γ) := by
  rw [poiseuilleRK4Step_def]; dsimp only; ring

/-- Absolute centerline velocity error $|v_n^{(1)} - u(0, n h)|$ of Method I at step $n$. -/
@[expose] noncomputable def poiseuilleMethod1CenterlineError (γ h : ℝ) (n : ℕ) : ℝ :=
  |(poiseuilleMethod1Step γ h)^[n] 0 - poiseuilleExact γ 0 (n * h)|

lemma poiseuilleMethod1CenterlineError_def (γ h : ℝ) (n : ℕ) :
    poiseuilleMethod1CenterlineError γ h n =
      |(poiseuilleMethod1Step γ h)^[n] 0 - poiseuilleExact γ 0 (n * h)| := rfl

/-- Absolute centerline velocity error $|v_n^{(2)} - u(0, n h)|$ of Method II at step $n$. -/
@[expose] noncomputable def poiseuilleMethod2CenterlineError (γ h : ℝ) (n : ℕ) : ℝ :=
  |(poiseuilleMethod2Step γ h)^[n] 0 - poiseuilleExact γ 0 (n * h)|

lemma poiseuilleMethod2CenterlineError_def (γ h : ℝ) (n : ℕ) :
    poiseuilleMethod2CenterlineError γ h n =
      |(poiseuilleMethod2Step γ h)^[n] 0 - poiseuilleExact γ 0 (n * h)| := rfl

private lemma tendsto_poiseuilleExact_centerline_step (γ : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ poiseuilleExact γ 0 ((n : ℝ) * h)) atTop (nhds ((1 / 2 : ℝ) * γ)) := by
  have h0 := tendsto_poiseuilleExact_atTop γ (y := 0) (by norm_num)
  rw [poiseuilleSteady_zero] at h0
  exact h0.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hh)

/-- For every fixed step size $h > 0$, the Method I centerline error vanishes as $n \to \infty$. -/
theorem tendsto_poiseuilleMethod1CenterlineError (γ : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (poiseuilleMethod1CenterlineError γ h) atTop (nhds 0) := by
  have hsub : Tendsto (fun n : ℕ ↦ (poiseuilleMethod1Step γ h)^[n] 0 - poiseuilleExact γ 0 (n * h))
      atTop (nhds 0) := by
    simpa using (tendsto_poiseuilleMethod1_iterate γ hh 0).sub
      (tendsto_poiseuilleExact_centerline_step γ hh)
  have habs := hsub.abs
  rw [abs_zero] at habs
  exact habs

/-- For every fixed step size $h > 0$, the Method II centerline error vanishes as $n \to \infty$. -/
theorem tendsto_poiseuilleMethod2CenterlineError (γ : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (poiseuilleMethod2CenterlineError γ h) atTop (nhds 0) := by
  have hsub : Tendsto (fun n : ℕ ↦ (poiseuilleMethod2Step γ h)^[n] 0 - poiseuilleExact γ 0 (n * h))
      atTop (nhds 0) := by
    simpa using (tendsto_poiseuilleMethod2_iterate γ hh 0).sub
      (tendsto_poiseuilleExact_centerline_step γ hh)
  have habs := hsub.abs
  rw [abs_zero] at habs
  exact habs

/-- Persistent shape-function modeling floor: for any pressure gradient $\gamma \neq 0$, no
single-mode parabolic profile $\hat{u}(y, t) = v(t)(1 - y^2)$ with $v(0) = 0$ and $v$ continuous
at $0$ and differentiable on $(0, \infty)$ can satisfy the channel Navier-Stokes PDE
$\mathcal{R}(\hat{u}) = 0$ on $(-1, 1) \times (0, \infty)$. -/
theorem not_exists_poiseuilleAnsatz_exact_solution {γ : ℝ} (hγ : γ ≠ 0) {v : ℝ → ℝ}
    (hv0 : v 0 = 0) (hv_cont : ContinuousAt v 0) (hv_diff : ∀ t > 0, DifferentiableAt ℝ v t) :
    ¬ ∀ y ∈ Set.Ioo (-1 : ℝ) 1, ∀ t > 0, poiseuilleResidual γ (poiseuilleAnsatz v) y t = 0 := by
  intro hres
  have hv_const : ∀ t > 0, v t = (1 / 2 : ℝ) * γ := by
    intro t ht
    have h0 := hres 0 (by norm_num) t ht
    have hhalf := hres (1 / 2 : ℝ) (by norm_num) t ht
    rw [poiseuilleResidual_poiseuilleAnsatz (hv_diff t ht),
      poiseuilleAnsatzResidual_def] at h0 hhalf
    linarith
  have hseq : Tendsto (fun n : ℕ ↦ v (1 / ((n + 1 : ℕ) : ℝ))) atTop (nhds (v 0)) := by
    refine hv_cont.tendsto.comp ?_
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [one_div] using hinv
  rw [hv0] at hseq
  have hseq' : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ) * γ) atTop (nhds 0) :=
    hseq.congr fun n ↦ hv_const _ (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
  exact hγ (by linarith [tendsto_const_nhds_iff.mp hseq'])

/-- Even when driven by the exact centerline velocity $v(t) = u(0, t)$, the single-mode parabolic
ansatz $\hat{u}(y, t) = u(0, t)(1 - y^2)$ cannot satisfy the PDE $\mathcal{R} = 0$ on
$(-1, 1) \times (0, \infty)$ for $\gamma \neq 0$. -/
theorem not_poiseuilleAnsatz_centerline_exact_pde {γ : ℝ} (hγ : γ ≠ 0) :
    ¬ ∀ y ∈ Set.Ioo (-1 : ℝ) 1, ∀ t > 0,
      poiseuilleResidual γ (poiseuilleAnsatz (fun s ↦ poiseuilleExact γ 0 s)) y t = 0 := by
  intro hres
  have hv_const : ∀ t > 0, poiseuilleExact γ 0 t = (1 / 2 : ℝ) * γ := by
    intro t ht
    have hdiff : DifferentiableAt ℝ (fun s ↦ poiseuilleExact γ 0 s) t :=
      (hasDerivAt_poiseuilleExact_time γ (y := 0) (by norm_num) ht).differentiableAt
    have h0 := hres 0 (by norm_num) t ht
    have hhalf := hres (1 / 2 : ℝ) (by norm_num) t ht
    rw [poiseuilleResidual_poiseuilleAnsatz hdiff, poiseuilleAnsatzResidual_def] at h0 hhalf
    linarith
  have ht0 : Tendsto (fun s : ℝ ↦ poiseuilleExact γ 0 s) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (poiseuilleExact γ 0 0)) := by
    rw [poiseuilleExact_def]
    refine tendsto_tsum_of_dominated_convergence
      (summable_inv_succ_sq.mul_left (16 * |γ| / Real.pi ^ 3)) (fun m ↦ ?_) ?_
    · have hcont : Continuous (fun s : ℝ ↦ poiseuilleExactTerm γ 0 s m) := by
        unfold poiseuilleExactTerm; fun_prop
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs m
      exact norm_poiseuilleExactTerm_le γ 0 (le_of_lt hs) m
  have hseq : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n ↦
      one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))⟩
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [one_div] using hinv
  have hlim := ht0.comp hseq
  rw [poiseuilleExact_zero_time] at hlim
  have hlim' : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ) * γ) atTop (nhds 0) :=
    hlim.congr fun n ↦ hv_const _ (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
  exact hγ (by linarith [tendsto_const_nhds_iff.mp hlim'])

end Papers.arxiv_2411_13569
