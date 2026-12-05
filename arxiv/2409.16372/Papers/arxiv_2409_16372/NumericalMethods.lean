module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Bolle, Ibrahim Jarra, Jeffery A.
   Secrest, "An Exposition on the Kaniadakis \kappa-Deformed Decay Differential Equation",
   arXiv:2409.16372 (v1), https://arxiv.org/abs/2409.16372. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16372.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Adams
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Numerical Methods for the $\kappa$-Deformed Decay ODE (`arXiv:2409.16372v1`, §8)

Formalizes Section 8 (Numerical Methods: Euler, Adams–Bashforth 2-step, RK4) of Bolle, Jarra,
and Secrest (`arXiv:2409.16372v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2409.16372».kappaDecaySlope`,
  `Papers.«arxiv-2409.16372».norm_kappaDecaySlope_sub_le`,
  `Papers.«arxiv-2409.16372».lipschitzWith_kappaDecaySlope`: slope $G_\kappa(x, y)$ with
  Lipschitz constant $L = 1$.
* `Papers.«arxiv-2409.16372».kappaEulerStep`, `Papers.«arxiv-2409.16372».kappaEulerSeq`,
  `Papers.«arxiv-2409.16372».kappaEulerStep_local_error_le`,
  `Papers.«arxiv-2409.16372».kappaEulerSeq_global_error_le`: forward Euler step via
  `forwardEulerStep` and $O(h^2)/O(h)$ error bounds (§8.1).
* `Papers.«arxiv-2409.16372».kappaAB2Step`,
  `Papers.«arxiv-2409.16372».ab2_isConsistentOfOrder_two`,
  `Papers.«arxiv-2409.16372».ab2_isZeroStable`,
  `Papers.«arxiv-2409.16372».kappaAB2Step_local_error_le`,
  `Papers.«arxiv-2409.16372».kappaAB2Step_local_error_isBigO`,
  `Papers.«arxiv-2409.16372».kappaAB2Step_local_consistency`: AB2 via
  `LinearMultistep.ab2`, zero-stability, and $O(h^3)$ local truncation error (§8.2).
* `Papers.«arxiv-2409.16372».kappaRK4Stage1_eq`,
  `Papers.«arxiv-2409.16372».kappaRK4Stage2_eq`,
  `Papers.«arxiv-2409.16372».kappaRK4Stage3_eq`,
  `Papers.«arxiv-2409.16372».kappaRK4Stage4_eq`,
  `Papers.«arxiv-2409.16372».kappaRK4Step_eq`,
  `Papers.«arxiv-2409.16372».kappaRK4Trajectory_lip`,
  `Papers.«arxiv-2409.16372».kappaRK4Step_zero_param`,
  `Papers.«arxiv-2409.16372».rk4StabilityPoly_neg_sub_exp_neg_isBigO`,
  `Papers.«arxiv-2409.16372».kappaRK4Step_zero_param_local_error_isBigO`,
  `Papers.«arxiv-2409.16372».kappaRK4Step_local_error_isBigO`,
  `Papers.«arxiv-2409.16372».kappaRK4Step_local_consistency`,
  `Papers.«arxiv-2409.16372».kappaRK4Trajectory_global_error_le`: RK4 stages,
  `rk4StabilityPoly` bound, sharp fourth-order $O(h^5)$ local truncation error for all
  $\kappa \in \mathbb{R}$, fourth-order local consistency, and $O(h^4)$ global trajectory bound
  (§8.3).

## Source correspondence

`IOPLaTeXGuidelines.tex` (`arXiv:2409.16372v1`):
* Lines 570–597 (§8.1 Euler): `norm_kappaDecaySlope_sub_le`,
  `lipschitzWith_kappaDecaySlope`, `kappaEulerStep`, `kappaEulerStep_eq_tangentLine`,
  `kappaEulerSeq`, `kappaEulerSeq_eq_prod`, `kappaEulerSeq_zero_param`,
  `iteratedDeriv_two_kExp_neg`, `kappaEulerStep_local_error_le`,
  `kappaEulerSeq_global_error_le_of_le_one`, `kappaEulerSeq_global_error_le`.
* Lines 598–610 (§8.2 Adams): `kappaAB2Step`, `ab2_isConsistentOfOrder_two`, `ab2_isZeroStable`,
  `kappaAB2Step_local_error_le`, `kappaAB2Step_local_error_isBigO`,
  `kappaAB2Step_local_consistency`.
* Lines 611–632 (§8.3 RK4): `kappaRK4Stage1_eq`, `kappaRK4Stage2_eq`, `kappaRK4Stage3_eq`,
  `kappaRK4Stage4_eq`, `kappaRK4Step_eq`, `kappaRK4Trajectory_lip`,
  `kappaRK4Step_zero_param`, `rk4StabilityPoly_neg_sub_exp_neg_isBigO`,
  `kappaRK4Step_zero_param_local_error_isBigO`, `kappaRK4Step_local_error_isBigO`,
  `kappaRK4Step_local_consistency`, `kappaRK4Trajectory_global_error_le`.

## Source discrepancies

See `Papers/arxiv-2409.16372/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2409.16372/Counterexamples.lean` for discrepancies in
`IOPLaTeXGuidelines.tex` (`arXiv:2409.16372v1`) within §§8.2–8.3
(line 605 and lines 622–628).
-/

public section

open Asymptotics Filter Set
open scoped Topology

namespace Papers.arxiv_2409_16372

/-! ### 1. Numerical Slope Field and Lipschitz Bound (§8) -/

private lemma one_le_sqrt_one_add_sq (κ x : ℝ) : 1 ≤ √(1 + κ ^ 2 * x ^ 2) :=
  Real.one_le_sqrt.mpr (by linarith [mul_nonneg (sq_nonneg κ) (sq_nonneg x)])

private lemma sqrt_one_add_sq_pos (κ x : ℝ) : 0 < √(1 + κ ^ 2 * x ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

/-- Uniform state-variable Lipschitz bound with constant $L = 1$ for `kappaDecaySlope`. -/
theorem norm_kappaDecaySlope_sub_le (κ x y₁ y₂ : ℝ) :
    ‖kappaDecaySlope κ x y₁ - kappaDecaySlope κ x y₂‖ ≤ 1 * ‖y₁ - y₂‖ := by
  have hdiff : kappaDecaySlope κ x y₁ - kappaDecaySlope κ x y₂ =
      -((y₁ - y₂) / √(1 + κ ^ 2 * x ^ 2)) := by
    simp only [kappaDecaySlope_apply]; ring
  rw [hdiff, Real.norm_eq_abs, abs_neg, abs_div,
    abs_of_pos (sqrt_one_add_sq_pos κ x), Real.norm_eq_abs, one_mul]
  exact div_le_self (abs_nonneg _) (one_le_sqrt_one_add_sq κ x)

/-- Global Lipschitz constant $1$ for `kappaDecaySlope κ x` in the state variable. -/
theorem lipschitzWith_kappaDecaySlope (κ x : ℝ) :
    LipschitzWith 1 (kappaDecaySlope κ x) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  simpa only [Real.dist_eq, Real.norm_eq_abs, NNReal.coe_one] using
    norm_kappaDecaySlope_sub_le κ x y₁ y₂

/-! ### 2. Euler's Method (§8.1) -/

/-- One forward Euler step of size $h$ from $(x, y)$ for the $\kappa$-decay ODE, built via
`forwardEulerStep`. -/
noncomputable def kappaEulerStep (κ h x y : ℝ) : ℝ :=
  forwardEulerStep (kappaDecaySlope κ x) h y

/-- Function-level unfolding of `kappaEulerStep`. -/
lemma kappaEulerStep_def (κ h x : ℝ) :
    kappaEulerStep κ h x = fun y ↦ forwardEulerStep (kappaDecaySlope κ x) h y := by
  rfl

/-- Explicit multiplicative evaluation formula for `kappaEulerStep`:
$y_{n+1} = y_n (1 - h / \sqrt{1 + \kappa^2 x_n^2})$. -/
@[simp]
theorem kappaEulerStep_apply (κ h x y : ℝ) :
    kappaEulerStep κ h x y = y * (1 - h / √(1 + κ ^ 2 * x ^ 2)) := by
  simp only [kappaEulerStep, forwardEulerStep_apply, smul_eq_mul, kappaDecaySlope_apply]
  ring

/-- Tangent-line characterization of Euler's step:
$f_0 + G_\kappa(x_0, f_0)(x_1 - x_0)$. -/
theorem kappaEulerStep_eq_tangentLine (κ x₀ x₁ y₀ : ℝ) :
    kappaEulerStep κ (x₁ - x₀) x₀ y₀ = y₀ + kappaDecaySlope κ x₀ y₀ * (x₁ - x₀) := by
  rw [kappaEulerStep_def]
  dsimp only
  rw [forwardEulerStep_apply, smul_eq_mul]
  ring

/-- Recursive sequence of forward Euler iterates with step size $h$ starting from $(x_0, y_0)$. -/
noncomputable def kappaEulerSeq (κ h x₀ y₀ : ℝ) : ℕ → ℝ
  | 0 => y₀
  | n + 1 => kappaEulerStep κ h (x₀ + (n : ℝ) * h) (kappaEulerSeq κ h x₀ y₀ n)

/-- Initial iterate of `kappaEulerSeq`. -/
@[simp]
lemma kappaEulerSeq_zero (κ h x₀ y₀ : ℝ) : kappaEulerSeq κ h x₀ y₀ 0 = y₀ := by
  rfl

/-- Recursive step relation for `kappaEulerSeq`. -/
@[simp]
lemma kappaEulerSeq_succ (κ h x₀ y₀ : ℝ) (n : ℕ) :
    kappaEulerSeq κ h x₀ y₀ (n + 1) =
      kappaEulerStep κ h (x₀ + (n : ℝ) * h) (kappaEulerSeq κ h x₀ y₀ n) := by
  rfl

/-- Closed-form product representation of `kappaEulerSeq`. -/
theorem kappaEulerSeq_eq_prod (κ h x₀ y₀ : ℝ) (n : ℕ) :
    kappaEulerSeq κ h x₀ y₀ n =
      y₀ * ∏ i ∈ Finset.range n, (1 - h / √(1 + κ ^ 2 * (x₀ + (i : ℝ) * h) ^ 2)) := by
  induction n with
  | zero => simp
  | succ k ih => rw [kappaEulerSeq_succ, kappaEulerStep_apply, ih, Finset.prod_range_succ]; ring

/-- Classical limit $\kappa = 0$ of `kappaEulerSeq`: $y_n = y_0 (1 - h)^n$. -/
theorem kappaEulerSeq_zero_param (h x₀ y₀ : ℝ) (n : ℕ) :
    kappaEulerSeq 0 h x₀ y₀ n = y₀ * (1 - h) ^ n := by
  rw [kappaEulerSeq_eq_prod]; simp [Finset.prod_const, Finset.card_range]

private lemma hasDerivAt_inv_sqrt_one_add_sq (κ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (√(1 + κ ^ 2 * s ^ 2))⁻¹)
      (-(κ ^ 2 * t) / (1 + κ ^ 2 * t ^ 2) / √(1 + κ ^ 2 * t ^ 2)) t := by
  have hpos : 0 < 1 + κ ^ 2 * t ^ 2 := by positivity
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 + κ ^ 2 * s ^ 2) (2 * κ ^ 2 * t) t := by
    simpa using (((hasDerivAt_pow 2 t).const_mul (κ ^ 2)).const_add 1).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ √(1 + κ ^ 2 * s ^ 2))
      (κ ^ 2 * t / √(1 + κ ^ 2 * t ^ 2)) t :=
    (HasDerivAt.sqrt hinner hpos.ne').congr_deriv (by ring)
  refine (hsqrt.inv (sqrt_one_add_sq_pos κ t).ne').congr_deriv ?_
  set w : ℝ := √(1 + κ ^ 2 * t ^ 2)
  have hw2 : w ^ 2 = 1 + κ ^ 2 * t ^ 2 := Real.sq_sqrt hpos.le
  have hne : w ≠ 0 := (sqrt_one_add_sq_pos κ t).ne'
  field_simp [hne]; rw [hw2]

private lemma hasDerivAt_firstDeriv_kExp_neg (κ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -(Real.kExp κ (-s)) / √(1 + κ ^ 2 * s ^ 2))
      ((1 + κ ^ 2 * t / √(1 + κ ^ 2 * t ^ 2)) / (1 + κ ^ 2 * t ^ 2) * Real.kExp κ (-t)) t := by
  have hfun : (fun s : ℝ ↦ -(Real.kExp κ (-s)) / √(1 + κ ^ 2 * s ^ 2)) =
      fun s ↦ -(Real.kExp κ (-s)) * (√(1 + κ ^ 2 * s ^ 2))⁻¹ := by ext s; ring
  rw [hfun]
  have hy : HasDerivAt (fun s : ℝ ↦ -(Real.kExp κ (-s)))
      (Real.kExp κ (-t) / √(1 + κ ^ 2 * t ^ 2)) t :=
    ((Real.hasDerivAt_kExp_neg κ t).neg).congr_deriv (by ring)
  refine (hy.mul (hasDerivAt_inv_sqrt_one_add_sq κ t)).congr_deriv ?_
  set w : ℝ := √(1 + κ ^ 2 * t ^ 2)
  have hw2 : w ^ 2 = 1 + κ ^ 2 * t ^ 2 := Real.sq_sqrt (by positivity)
  have hne : w ≠ 0 := (sqrt_one_add_sq_pos κ t).ne'
  field_simp [hne]
  rw [mul_assoc (Real.kExp κ (-t)) w,
    show w * (w + t * κ ^ 2) = w ^ 2 + t * w * κ ^ 2 by ring, hw2]
  ring

/-- Explicit formula for the second derivative of $t \mapsto \exp_\kappa(-t)$:
$\frac{\mathrm{d}^2}{\mathrm{d}t^2}\exp_\kappa(-t) =
\frac{1 + \kappa^2 t / \sqrt{1 + \kappa^2 t^2}}{1 + \kappa^2 t^2}\exp_\kappa(-t)$. -/
theorem iteratedDeriv_two_kExp_neg (κ t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ Real.kExp κ (-s)) t =
      (1 + κ ^ 2 * t / √(1 + κ ^ 2 * t ^ 2)) / (1 + κ ^ 2 * t ^ 2) * Real.kExp κ (-t) := by
  have h1 : deriv (fun s : ℝ ↦ Real.kExp κ (-s)) =
      fun s ↦ -(Real.kExp κ (-s)) / √(1 + κ ^ 2 * s ^ 2) :=
    funext fun s ↦ (Real.hasDerivAt_kExp_neg κ s).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  exact (hasDerivAt_firstDeriv_kExp_neg κ t).deriv

private lemma abs_secondDeriv_kExp_neg_le (κ t : ℝ) :
    |iteratedDeriv 2 (fun s : ℝ ↦ Real.kExp κ (-s)) t| ≤ (1 + |κ|) * Real.kExp κ (-t) := by
  rw [iteratedDeriv_two_kExp_neg, abs_mul, abs_of_pos (Real.kExp_pos κ (-t))]
  have hkt : |κ * t| ≤ √(1 + κ ^ 2 * t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [show (κ * t) ^ 2 = κ ^ 2 * t ^ 2 by ring])
  have hfrac : |κ ^ 2 * t / √(1 + κ ^ 2 * t ^ 2)| ≤ |κ| := by
    rw [show κ ^ 2 * t / √(1 + κ ^ 2 * t ^ 2) = κ * ((κ * t) / √(1 + κ ^ 2 * t ^ 2)) by ring,
      abs_mul, abs_div, abs_of_pos (sqrt_one_add_sq_pos κ t)]
    exact mul_le_of_le_one_right (abs_nonneg κ) ((div_le_one (sqrt_one_add_sq_pos κ t)).mpr hkt)
  have hnum : |1 + κ ^ 2 * t / √(1 + κ ^ 2 * t ^ 2)| ≤ 1 + |κ| :=
    (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have hdiv : |(1 + κ ^ 2 * t / √(1 + κ ^ 2 * t ^ 2)) / (1 + κ ^ 2 * t ^ 2)| ≤ 1 + |κ| := by
    rw [abs_div, abs_of_pos (show 0 < 1 + κ ^ 2 * t ^ 2 by positivity)]
    exact (div_le_self (abs_nonneg _)
      (by linarith [mul_nonneg (sq_nonneg κ) (sq_nonneg t)])).trans hnum
  exact mul_le_mul_of_nonneg_right hdiv (Real.kExp_pos κ (-t)).le

private lemma kExp_neg_sub_kappaEulerStep_eq_lagrange (κ h x : ℝ) (hh : h ≠ 0) :
    ∃ c ∈ uIoo x (x + h),
      Real.kExp κ (-(x + h)) - kappaEulerStep κ h x (Real.kExp κ (-x)) =
        iteratedDeriv 2 (fun t : ℝ ↦ Real.kExp κ (-t)) c * h ^ 2 / 2 := by
  have hxne : x ≠ x + h := fun heq ↦ hh (by linarith)
  have hcd : ContDiff ℝ 2 (fun t : ℝ ↦ Real.kExp κ (-t)) :=
    (Real.contDiff_kExp κ).comp contDiff_neg
  obtain ⟨c, hc_mem, hc_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hxne hcd.contDiffOn
  have htay : taylorWithinEval (fun t : ℝ ↦ Real.kExp κ (-t)) 1 (uIcc x (x + h)) x (x + h) =
      kappaEulerStep κ h x (Real.kExp κ (-x)) := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, iteratedDerivWithin_zero, iteratedDerivWithin_one,
      (Real.hasDerivAt_kExp_neg κ x).differentiableAt.derivWithin
        ((uniqueDiffOn_uIcc hxne) x left_mem_uIcc),
      (Real.hasDerivAt_kExp_neg κ x).deriv, kappaEulerStep_apply]
    simp only [Nat.factorial_zero, pow_zero, smul_eq_mul, Nat.factorial_one, Nat.cast_one,
      inv_one, pow_one, one_mul, add_sub_cancel_left]; ring
  refine ⟨c, hc_mem, ?_⟩
  rw [← htay, hc_eq]; simp only [add_sub_cancel_left, Nat.factorial]; norm_num

private lemma kappaEulerStep_local_error_le_of_forall {κ h x B : ℝ}
    (hB : ∀ c ∈ uIoo x (x + h), B ≤ c) :
    |Real.kExp κ (-(x + h)) - kappaEulerStep κ h x (Real.kExp κ (-x))| ≤
      (1 + |κ|) / 2 * Real.kExp κ (-B) * h ^ 2 := by
  by_cases hh : h = 0
  · subst hh; simp
  · obtain ⟨c, hc_mem, hc_eq⟩ := kExp_neg_sub_kappaEulerStep_eq_lagrange κ h x hh
    have h2 : |iteratedDeriv 2 (fun t : ℝ ↦ Real.kExp κ (-t)) c| ≤
        (1 + |κ|) * Real.kExp κ (-B) :=
      (abs_secondDeriv_kExp_neg_le κ c).trans (mul_le_mul_of_nonneg_left
        ((Real.strictMono_kExp κ).monotone (neg_le_neg (hB c hc_mem))) (by positivity))
    rw [hc_eq, abs_div, abs_mul, abs_two, abs_sq]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg h))
      (by norm_num)).trans_eq (by ring)

/-- Exact one-step local truncation error bound $O(h^2)$ for `kappaEulerStep` applied to
$y(t) = \exp_\kappa(-t)$:
$|\exp_\kappa(-(x + h)) - \text{Euler}_\kappa(h, x, \exp_\kappa(-x))| \le
\frac{1 + |\kappa|}{2} \exp_\kappa(-(x - |h|))\, h^2$. -/
theorem kappaEulerStep_local_error_le (κ h x : ℝ) :
    |Real.kExp κ (-(x + h)) - kappaEulerStep κ h x (Real.kExp κ (-x))| ≤
      (1 + |κ|) / 2 * Real.kExp κ (-(x - |h|)) * h ^ 2 := by
  refine kappaEulerStep_local_error_le_of_forall fun c hc ↦ ?_
  rcases le_total 0 h with h0 | h0
  · rw [uIoo_of_le (by linarith)] at hc; rw [abs_of_nonneg h0]; linarith [hc.1]
  · rw [uIoo_of_ge (by linarith)] at hc; rw [abs_of_nonpos h0]; linarith [hc.1]

private lemma kappaEulerSeq_step_le {κ h x₀ y₀ A : ℝ} (hh : 0 ≤ h)
    (hstep : ∀ k : ℕ, |1 - h / √(1 + κ ^ 2 * (x₀ + (k : ℝ) * h) ^ 2)| ≤ A) (k : ℕ) :
    |kappaEulerSeq κ h x₀ y₀ (k + 1) - Real.kExp κ (-(x₀ + ((k + 1 : ℕ) : ℝ) * h))| ≤
      A * |kappaEulerSeq κ h x₀ y₀ k - Real.kExp κ (-(x₀ + (k : ℝ) * h))| +
        (1 + |κ|) / 2 * Real.kExp κ (-x₀) * h ^ 2 := by
  set xk : ℝ := x₀ + (k : ℝ) * h; set yk : ℝ := kappaEulerSeq κ h x₀ y₀ k
  set zk : ℝ := Real.kExp κ (-xk)
  have hsplit : kappaEulerSeq κ h x₀ y₀ (k + 1) -
        Real.kExp κ (-(x₀ + ((k + 1 : ℕ) : ℝ) * h)) =
      (kappaEulerStep κ h xk yk - kappaEulerStep κ h xk zk) +
        (kappaEulerStep κ h xk zk - Real.kExp κ (-(xk + h))) := by
    rw [kappaEulerSeq_succ, show x₀ + ((k + 1 : ℕ) : ℝ) * h = xk + h by push_cast; ring]; ring
  have hlip : |kappaEulerStep κ h xk yk - kappaEulerStep κ h xk zk| ≤ A * |yk - zk| := by
    rw [show kappaEulerStep κ h xk yk - kappaEulerStep κ h xk zk =
        (yk - zk) * (1 - h / √(1 + κ ^ 2 * xk ^ 2)) by simp only [kappaEulerStep_apply]; ring,
      abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hstep k) (abs_nonneg _)
  have hloc : |kappaEulerStep κ h xk zk - Real.kExp κ (-(xk + h))| ≤
      (1 + |κ|) / 2 * Real.kExp κ (-x₀) * h ^ 2 := by
    rw [abs_sub_comm]
    refine kappaEulerStep_local_error_le_of_forall fun c hc ↦ ?_
    rw [uIoo_of_le (by linarith)] at hc
    have hx0 : x₀ ≤ xk := by
      dsimp [xk]; linarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hh]
    linarith [hc.1]
  rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hlip hloc)

/-- Non-expansive global Euler error bound for step sizes $0 \le h \le 1$ over $n$ steps starting
at $(x_0, y_0)$. -/
theorem kappaEulerSeq_global_error_le_of_le_one {κ h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (x₀ y₀ : ℝ) (n : ℕ) :
    |kappaEulerSeq κ h x₀ y₀ n - Real.kExp κ (-(x₀ + (n : ℝ) * h))| ≤
      |y₀ - Real.kExp κ (-x₀)| + (n : ℝ) * ((1 + |κ|) / 2 * Real.kExp κ (-x₀) * h ^ 2) := by
  have hstep : ∀ k : ℕ, |1 - h / √(1 + κ ^ 2 * (x₀ + (k : ℝ) * h) ^ 2)| ≤ 1 := fun k ↦ by
    have h1 : h / √(1 + κ ^ 2 * (x₀ + (k : ℝ) * h) ^ 2) ≤ 1 :=
      (div_le_one (sqrt_one_add_sq_pos κ _)).mpr (hh1.trans (one_le_sqrt_one_add_sq κ _))
    have h0 : 0 ≤ h / √(1 + κ ^ 2 * (x₀ + (k : ℝ) * h) ^ 2) :=
      div_nonneg hh0 (sqrt_one_add_sq_pos κ _).le
    rw [abs_of_nonneg (by linarith)]; linarith
  induction n with
  | zero => simp
  | succ k ih =>
    refine (kappaEulerSeq_step_le hh0 hstep k).trans ?_
    rw [one_mul]
    refine (add_le_add ih (le_refl _)).trans_eq ?_
    push_cast
    ring

/-- Unconditional global $O(h)$ Euler error bound for every step size $h \ge 0$ and step count
$n \in \mathbb{N}$:
$|y_n - \exp_\kappa(-(x_0 + n h))| \le
e^{n h} |y_0 - \exp_\kappa(-x_0)| + (e^{n h} - 1)\,\frac{1 + |\kappa|}{2} \exp_\kappa(-x_0)\,h$.
-/
theorem kappaEulerSeq_global_error_le {κ h : ℝ} (hh : 0 ≤ h) (x₀ y₀ : ℝ) (n : ℕ) :
    |kappaEulerSeq κ h x₀ y₀ n - Real.kExp κ (-(x₀ + (n : ℝ) * h))| ≤
      Real.exp ((n : ℝ) * h) * |y₀ - Real.kExp κ (-x₀)| +
        (Real.exp ((n : ℝ) * h) - 1) * ((1 + |κ|) / 2 * Real.kExp κ (-x₀) * h) := by
  set C : ℝ := (1 + |κ|) / 2 * Real.kExp κ (-x₀)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (Real.kExp_pos κ (-x₀)).le
  have hstep : ∀ k : ℕ, |1 - h / √(1 + κ ^ 2 * (x₀ + (k : ℝ) * h) ^ 2)| ≤ 1 + h := fun k ↦
    (abs_sub _ _).trans (by
      have hd := div_le_self hh (one_le_sqrt_one_add_sq κ (x₀ + (k : ℝ) * h))
      rw [abs_one, abs_of_nonneg (div_nonneg hh (sqrt_one_add_sq_pos κ _).le)]; linarith)
  have hgeom : ∀ m : ℕ, |kappaEulerSeq κ h x₀ y₀ m - Real.kExp κ (-(x₀ + (m : ℝ) * h))| ≤
      (1 + h) ^ m * |y₀ - Real.kExp κ (-x₀)| +
        (C * h ^ 2) * ∑ j ∈ Finset.range m, (1 + h) ^ j := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      refine (kappaEulerSeq_step_le hh hstep k).trans ?_
      refine (add_le_add (mul_le_mul_of_nonneg_left ih (by linarith)) (le_refl _)).trans_eq ?_
      rw [Finset.sum_range_succ', pow_zero, mul_add, mul_add, ← mul_assoc (1 + h),
        ← pow_succ', mul_left_comm _ (C * h ^ 2), Finset.mul_sum,
        Finset.sum_congr rfl fun j _ ↦ (pow_succ' (1 + h) j).symm]
      ring
  have hsum_id : h ^ 2 * ∑ j ∈ Finset.range n, (1 + h) ^ j = ((1 + h) ^ n - 1) * h := by
    have hg := geom_sum_mul (1 + h) n; rw [show 1 + h - 1 = h by ring] at hg
    rw [show h ^ 2 * ∑ j ∈ Finset.range n, (1 + h) ^ j =
      ((∑ j ∈ Finset.range n, (1 + h) ^ j) * h) * h by ring, hg]
  have hpow_le : (1 + h) ^ n ≤ Real.exp ((n : ℝ) * h) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp h]) n
  calc |kappaEulerSeq κ h x₀ y₀ n - Real.kExp κ (-(x₀ + (n : ℝ) * h))|
      ≤ (1 + h) ^ n * |y₀ - Real.kExp κ (-x₀)| +
          C * (h ^ 2 * ∑ j ∈ Finset.range n, (1 + h) ^ j) := by
        simpa only [mul_assoc] using hgeom n
    _ = (1 + h) ^ n * |y₀ - Real.kExp κ (-x₀)| + ((1 + h) ^ n - 1) * (C * h) := by
        rw [hsum_id]; ring
    _ ≤ Real.exp ((n : ℝ) * h) * |y₀ - Real.kExp κ (-x₀)| +
          (Real.exp ((n : ℝ) * h) - 1) * (C * h) := by gcongr

/-! ### 3. Adams–Bashforth 2-Step Method (§8.2) -/

/-- One explicit two-step Adams–Bashforth ($\mathrm{AB}2$) step for the $\kappa$-decay ODE
using `LinearMultistep.adamsBashforthStep` with weights $(3/2, -1/2)$. -/
noncomputable def kappaAB2Step (κ h x_prev x_curr y_prev y_curr : ℝ) : ℝ :=
  LinearMultistep.adamsBashforthStep ![3 / 2, -1 / 2] h y_curr
    ![kappaDecaySlope κ x_curr y_curr, kappaDecaySlope κ x_prev y_prev]

/-- Function-level unfolding of `kappaAB2Step`. -/
lemma kappaAB2Step_def (κ h x_prev x_curr y_prev : ℝ) :
    kappaAB2Step κ h x_prev x_curr y_prev = fun y_curr ↦
      LinearMultistep.adamsBashforthStep ![3 / 2, -1 / 2] h y_curr
        ![kappaDecaySlope κ x_curr y_curr, kappaDecaySlope κ x_prev y_prev] := by
  rfl

/-- Explicit evaluation formula for `kappaAB2Step` (correcting line 605 of the paper):
$y_{n+1} = y_n + \frac{3}{2} h G_\kappa(x_n, y_n) - \frac{1}{2} h G_\kappa(x_{n-1}, y_{n-1})$. -/
@[simp]
theorem kappaAB2Step_apply (κ h x_prev x_curr y_prev y_curr : ℝ) :
    kappaAB2Step κ h x_prev x_curr y_prev y_curr =
      y_curr + 3 / 2 * h * (-(y_curr / √(1 + κ ^ 2 * x_curr ^ 2))) -
        1 / 2 * h * (-(y_prev / √(1 + κ ^ 2 * x_prev ^ 2))) := by
  simp only [kappaAB2Step, LinearMultistep.adamsBashforthStep_apply, Fin.sum_univ_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, kappaDecaySlope_apply]
  ring

/-- `LinearMultistep.ab2` is consistent of order $2$ (from `PaperLib`). -/
theorem ab2_isConsistentOfOrder_two : LinearMultistep.ab2.IsConsistentOfOrder 2 :=
  LinearMultistep.isConsistentOfOrder_ab2

/-- `LinearMultistep.ab2` is zero-stable (from `PaperLib`). -/
theorem ab2_isZeroStable : LinearMultistep.ab2.IsZeroStable := by
  rw [LinearMultistep.ab2_def]; exact LinearMultistep.isZeroStable_adamsBashforth (by decide) _

private lemma ab2_defect_kExp_neg_eq (κ x h : ℝ) :
    LinearMultistep.ab2.multistepDefect (fun t : ℝ ↦ Real.kExp κ (-t))
        (deriv (fun t : ℝ ↦ Real.kExp κ (-t))) (x - h) h =
      Real.kExp κ (-(x + h)) -
        kappaAB2Step κ h (x - h) x (Real.kExp κ (-(x - h))) (Real.kExp κ (-x)) := by
  have hderiv : ∀ t : ℝ, deriv (fun s : ℝ ↦ Real.kExp κ (-s)) t =
      -(Real.kExp κ (-t)) / √(1 + κ ^ 2 * t ^ 2) := fun t ↦ (Real.hasDerivAt_kExp_neg κ t).deriv
  rw [LinearMultistep.multistepDefect_apply, LinearMultistep.ab2_def,
    LinearMultistep.adamsBashforth_alpha, LinearMultistep.adamsBashforth_beta]
  simp [Fin.sum_univ_three, LinearMultistep.adamsAlpha_def,
    LinearMultistep.adamsBashforthBeta_def, hderiv, kappaAB2Step_apply]
  ring_nf

private lemma ab2_defect_kExp_neg_rev_eq (κ x h : ℝ) :
    LinearMultistep.ab2.multistepDefect (fun t : ℝ ↦ Real.kExp κ t)
        (deriv (fun t : ℝ ↦ Real.kExp κ t)) (-(x - h)) (-h) =
      Real.kExp κ (-(x + h)) -
        kappaAB2Step κ h (x - h) x (Real.kExp κ (-(x - h))) (Real.kExp κ (-x)) := by
  have hderiv : ∀ t : ℝ, deriv (fun s : ℝ ↦ Real.kExp κ s) t =
      Real.kExp κ t / √(1 + κ ^ 2 * t ^ 2) := fun t ↦ (Real.hasDerivAt_kExp κ t).deriv
  rw [LinearMultistep.multistepDefect_apply, LinearMultistep.ab2_def,
    LinearMultistep.adamsBashforth_alpha, LinearMultistep.adamsBashforth_beta]
  simp [Fin.sum_univ_three, LinearMultistep.adamsAlpha_def,
    LinearMultistep.adamsBashforthBeta_def, hderiv, kappaAB2Step_apply]
  ring_nf

/-- Explicit $O(|h|^3)$ local truncation error bound for `kappaAB2Step` on compact step
neighborhoods $|h| \le R$: there exists $C \ge 0$ (depending on $\kappa, x, R$) such that
$|\exp_\kappa(-(x + h)) - \mathrm{AB2}_\kappa(h)| \le C |h|^3$ for all $|h| \le R$. -/
theorem kappaAB2Step_local_error_le (κ x R : ℝ) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ R →
      |Real.kExp κ (-(x + h)) -
        kappaAB2Step κ h (x - h) x (Real.kExp κ (-(x - h))) (Real.kExp κ (-x))| ≤
          C * |h| ^ 3 := by
  let gNeg : ℝ → ℝ := fun t ↦ Real.kExp κ (-t); let gPos : ℝ → ℝ := fun t ↦ Real.kExp κ t
  have hcdNeg : ContDiff ℝ (2 + 1 : ℕ) gNeg := (Real.contDiff_kExp κ).comp contDiff_neg
  have hcdPos : ContDiff ℝ (2 + 1 : ℕ) gPos := Real.contDiff_kExp κ
  obtain ⟨s₁, _, hs₁⟩ := isCompact_Icc.exists_isMaxOn
    (⟨x, ⟨by linarith, by linarith⟩⟩ : (Set.Icc (x - R) (x + R)).Nonempty)
    (hcdNeg.continuous_iteratedDeriv 3 le_rfl).abs.continuousOn
  obtain ⟨s₂, _, hs₂⟩ := isCompact_Icc.exists_isMaxOn
    (⟨-x, ⟨by linarith, by linarith⟩⟩ : (Set.Icc (-(x + R)) (-(x - R))).Nonempty)
    (hcdPos.continuous_iteratedDeriv 3 le_rfl).abs.continuousOn
  set M₁ : ℝ := |iteratedDeriv 3 gNeg s₁|; set M₂ : ℝ := |iteratedDeriv 3 gPos s₂|
  set M : ℝ := max M₁ M₂
  set F : ℝ := ∑ j : Fin 3,
      ((((j : ℕ) : ℝ) ^ (2 + 1) / ((2 + 1).factorial : ℝ)) * |LinearMultistep.ab2.alpha j| +
        (((j : ℕ) : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ)) * |LinearMultistep.ab2.beta j|)
  refine ⟨M * F, mul_nonneg (le_trans (abs_nonneg _) (le_max_left M₁ M₂))
    (Finset.sum_nonneg fun _ _ ↦ by positivity), fun h hh ↦ ?_⟩
  rcases le_total 0 h with hh0 | hh0
  · have hsub : Set.Icc (x - h) (x - h + (2 : ℝ) * h) ⊆ Set.Icc (x - R) (x + R) := fun s hs ↦
      ⟨by linarith [hs.1, (abs_of_nonneg hh0) ▸ hh], by linarith [hs.2, (abs_of_nonneg hh0) ▸ hh]⟩
    have hbd : ∀ s ∈ Set.Icc (x - h) (x - h + (2 : ℝ) * h), ‖iteratedDeriv 3 gNeg s‖ ≤ M :=
      fun s hs ↦ by rw [Real.norm_eq_abs]; exact (hs₁ (hsub hs)).trans (le_max_left M₁ M₂)
    have hdef := LinearMultistep.norm_multistepDefect_le_of_isConsistentOfOrder
      LinearMultistep.ab2 (p := 2) (by decide) LinearMultistep.isConsistentOfOrder_ab2 hcdNeg
      hh0 hbd
    rw [ab2_defect_kExp_neg_eq, Real.norm_eq_abs] at hdef
    rw [abs_of_nonneg hh0]; exact hdef.trans_eq (by dsimp [F]; ring)
  · have hsub : Set.Icc (-(x - h)) (-(x - h) + (2 : ℝ) * (-h)) ⊆
        Set.Icc (-(x + R)) (-(x - R)) := fun s hs ↦
      ⟨by linarith [hs.1, (abs_of_nonpos hh0) ▸ hh], by linarith [hs.2, (abs_of_nonpos hh0) ▸ hh]⟩
    have hbd : ∀ s ∈ Set.Icc (-(x - h)) (-(x - h) + (2 : ℝ) * (-h)),
        ‖iteratedDeriv 3 gPos s‖ ≤ M := fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact (hs₂ (hsub hs)).trans (le_max_right M₁ M₂)
    have hdef := LinearMultistep.norm_multistepDefect_le_of_isConsistentOfOrder
      LinearMultistep.ab2 (p := 2) (by decide) LinearMultistep.isConsistentOfOrder_ab2 hcdPos
      (neg_nonneg.mpr hh0) hbd
    rw [ab2_defect_kExp_neg_rev_eq, Real.norm_eq_abs] at hdef
    rw [abs_of_nonpos hh0]; exact hdef.trans_eq (by dsimp [F]; ring)

/-- Second-order $O(h^3)$ local truncation error asymptotic for `kappaAB2Step` on
$y(t) = \exp_\kappa(-t)$ as $h \to 0$. -/
theorem kappaAB2Step_local_error_isBigO (κ x : ℝ) :
    (fun h : ℝ ↦ Real.kExp κ (-(x + h)) -
        kappaAB2Step κ h (x - h) x (Real.kExp κ (-(x - h))) (Real.kExp κ (-x)))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  obtain ⟨C, _, hC⟩ := kappaAB2Step_local_error_le κ x 1 zero_le_one
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with h hh
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  simpa [Real.norm_eq_abs, abs_pow] using hC h hh.le

/-- Second-order local consistency of `kappaAB2Step` on $y(t) = \exp_\kappa(-t)$: dividing the
local truncation error by $h^2$ tends to $0$ as $h \to 0$. -/
theorem kappaAB2Step_local_consistency (κ x : ℝ) :
    Tendsto (fun h : ℝ ↦
      (Real.kExp κ (-(x + h)) -
        kappaAB2Step κ h (x - h) x (Real.kExp κ (-(x - h))) (Real.kExp κ (-x))) / h ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := kappaAB2Step_local_error_le κ x 1 zero_le_one
  refine squeeze_zero_norm' (a := fun h : ℝ ↦ C * |h|) ?_ ?_
  · filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos))
        self_mem_nhdsWithin] with h ⟨hh1, hh0⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh1
    rw [Real.norm_eq_abs, abs_div, abs_sq, div_le_iff₀ (sq_pos_of_ne_zero hh0)]
    calc |Real.kExp κ (-(x + h)) -
            kappaAB2Step κ h (x - h) x (Real.kExp κ (-(x - h))) (Real.kExp κ (-x))|
        ≤ C * |h| ^ 3 := hC h hh1.le
      _ = C * |h| * h ^ 2 := by rw [show |h| ^ 3 = |h| * |h| ^ 2 by ring, sq_abs]; ring
  · simpa using ((tendsto_const_nhds (x := C)).mul (continuous_abs.tendsto (0 : ℝ))).mono_left
      nhdsWithin_le_nhds

/-! ### 4. Fourth-Order Runge–Kutta Method (§8.3) -/

/-- First stage $K_1 = -y / \sqrt{1 + \kappa^2 x^2}$ of RK4 on `kappaDecaySlope κ` (line 622). -/
theorem kappaRK4Stage1_eq (κ x y : ℝ) :
    rk4Stage1 (kappaDecaySlope κ) x y = -(y / √(1 + κ ^ 2 * x ^ 2)) := by
  simp [rk4Stage1_apply, kappaDecaySlope_apply]

/-- Second stage $K_2 = -(y + \frac{h}{2} K_1) / \sqrt{1 + \kappa^2 (x + h/2)^2}$ of RK4 on
`kappaDecaySlope κ` (restoring the factor $h$ omitted on line 623). -/
theorem kappaRK4Stage2_eq (κ h x y : ℝ) :
    rk4Stage2 (kappaDecaySlope κ) h x y =
      -((y + (h / 2) * rk4Stage1 (kappaDecaySlope κ) x y) /
        √(1 + κ ^ 2 * (x + h / 2) ^ 2)) := by
  simp [rk4Stage2_apply, kappaDecaySlope_apply, smul_eq_mul]

/-- Third stage $K_3 = -(y + \frac{h}{2} K_2) / \sqrt{1 + \kappa^2 (x + h/2)^2}$ of RK4 on
`kappaDecaySlope κ` (restoring the factor $h$ omitted on line 624). -/
theorem kappaRK4Stage3_eq (κ h x y : ℝ) :
    rk4Stage3 (kappaDecaySlope κ) h x y =
      -((y + (h / 2) * rk4Stage2 (kappaDecaySlope κ) h x y) /
        √(1 + κ ^ 2 * (x + h / 2) ^ 2)) := by
  simp [rk4Stage3_apply, kappaDecaySlope_apply, smul_eq_mul]

/-- Fourth stage $K_4 = -(y + h K_3) / \sqrt{1 + \kappa^2 (x + h)^2}$ of RK4 on
`kappaDecaySlope κ` (restoring the factor $h$ omitted on line 628). -/
theorem kappaRK4Stage4_eq (κ h x y : ℝ) :
    rk4Stage4 (kappaDecaySlope κ) h x y =
      -((y + h * rk4Stage3 (kappaDecaySlope κ) h x y) /
        √(1 + κ ^ 2 * (x + h) ^ 2)) := by
  simp [rk4Stage4_apply, kappaDecaySlope_apply, smul_eq_mul]

/-- Explicit weighted-increment formula for `rk4Step (kappaDecaySlope κ)`. -/
theorem kappaRK4Step_eq (κ h x y : ℝ) :
    rk4Step (kappaDecaySlope κ) h x y =
      y + (h / 6) * (rk4Stage1 (kappaDecaySlope κ) x y +
        2 * rk4Stage2 (kappaDecaySlope κ) h x y +
        2 * rk4Stage3 (kappaDecaySlope κ) h x y +
        rk4Stage4 (kappaDecaySlope κ) h x y) := by
  simpa [smul_eq_mul] using rk4Step_eq_add_div_six_smul (kappaDecaySlope κ) h x y

/-- Multi-step Lipschitz stability bound for `rk4Trajectory (kappaDecaySlope κ)` governed by
`rk4StabilityPoly |h|` (via `norm_rk4Trajectory_sub_le` with $L = 1$). -/
theorem kappaRK4Trajectory_lip (κ h x₀ y₁ y₂ : ℝ) (k : ℕ) :
    |rk4Trajectory (kappaDecaySlope κ) h x₀ y₁ k -
        rk4Trajectory (kappaDecaySlope κ) h x₀ y₂ k| ≤
      (rk4StabilityPoly |h|) ^ k * |y₁ - y₂| := by
  simpa [Real.norm_eq_abs, mul_one] using
    norm_rk4Trajectory_sub_le (norm_kappaDecaySlope_sub_le κ) h x₀ y₁ y₂ k

/-- At $\kappa = 0$, one RK4 step for the decay ODE multiplies the state by
`rk4StabilityPoly (-h)`. -/
theorem kappaRK4Step_zero_param (h x y : ℝ) :
    rk4Step (kappaDecaySlope 0) h x y = rk4StabilityPoly (-h) * y := by
  have hfun : kappaDecaySlope 0 = fun _ z ↦ (-1 : ℝ) * z := by
    ext _ z
    simp [kappaDecaySlope_apply]
  rw [hfun, rk4Step_mul_autonomous]
  ring_nf

private lemma taylor_lagrange_sum_isBigO {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1 : ℕ) f)
    (x : ℝ) :
    (fun h : ℝ ↦ f (x + h) -
      ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x * h ^ k / (k.factorial : ℝ))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (n + 1)) := by
  obtain ⟨c₀, _, hc₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨x, ⟨by linarith, by linarith⟩⟩ : (Set.Icc (x - 1) (x + 1)).Nonempty)
    (hf.continuous_iteratedDeriv (n + 1) le_rfl).abs.continuousOn
  set M : ℝ := |iteratedDeriv (n + 1) f c₀|
  refine IsBigO.of_bound (M / ((n + 1).factorial : ℝ)) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with h hh
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hh
  by_cases hh0 : h = 0
  · subst hh0
    simp only [add_zero, zero_pow (Nat.succ_ne_zero n), mul_zero, Finset.sum_range_succ',
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, iteratedDeriv_zero, norm_zero]
    rw [Finset.sum_eq_zero fun k _ ↦ by rw [zero_pow (Nat.succ_ne_zero k), mul_zero, zero_div],
      zero_add, sub_self, Real.norm_eq_abs, abs_zero]
  · have hxne : x ≠ x + h := fun e ↦ hh0 (by linarith)
    obtain ⟨c, hc_mem, hc_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hxne hf.contDiffOn
    have hc_in : c ∈ Set.Icc (x - 1) (x + 1) := by
      rcases le_total 0 h with h0 | h0
      · rw [uIoo_of_le (by linarith)] at hc_mem
        exact ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
      · rw [uIoo_of_ge (by linarith)] at hc_mem
        exact ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
    have htay : taylorWithinEval f n (uIcc x (x + h)) x (x + h) =
        ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x * h ^ k / (k.factorial : ℝ) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : (k : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (Nat.le_succ_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxne)
        (hf.contDiffAt.of_le hk_le) left_mem_uIcc, add_sub_cancel_left, smul_eq_mul]
      ring
    rw [htay, add_sub_cancel_left] at hc_eq
    have hfac : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hc_eq, abs_div, abs_mul, abs_pow, abs_of_pos hfac]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hc₀ hc_in) (by positivity))
      hfac.le).trans_eq (by ring)

private lemma iteratedDeriv_exp_neg (m : ℕ) :
    iteratedDeriv m (fun t : ℝ ↦ Real.exp (-t)) = fun t ↦ (-1 : ℝ) ^ m * Real.exp (-t) := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    ext t
    have h1 : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) ^ r * Real.exp (-s))
        ((-1 : ℝ) ^ r * -Real.exp (-t)) t := by
      simpa using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_mul
        ((-1 : ℝ) ^ r)
    rw [h1.deriv]
    ring

/-- Fifth-order local truncation error of `rk4StabilityPoly (-h)` against $\exp(-h)$ as
$h \to 0$. -/
theorem rk4StabilityPoly_neg_sub_exp_neg_isBigO :
    (fun h : ℝ ↦ rk4StabilityPoly (-h) - Real.exp (-h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
  have hcd : ContDiff ℝ (4 + 1 : ℕ) (fun t : ℝ ↦ Real.exp (-t)) :=
    Real.contDiff_exp.comp contDiff_neg
  have hsum : ∀ h : ℝ,
      ∑ k ∈ Finset.range 5,
        iteratedDeriv k (fun t : ℝ ↦ Real.exp (-t)) 0 * h ^ k / (k.factorial : ℝ) =
        rk4StabilityPoly (-h) := fun h ↦ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_exp_neg, neg_zero, Real.exp_zero, mul_one, Nat.factorial,
      rk4StabilityPoly_apply]
    norm_num
    ring
  refine ((taylor_lagrange_sum_isBigO hcd 0).neg_left).congr_left fun h ↦ ?_
  rw [zero_add, hsum h]
  ring

/-- At $\kappa = 0$, the one-step local truncation error of RK4 on $y(t) = \exp(-t)$ is
$O(h^5)$ as $h \to 0$. -/
theorem kappaRK4Step_zero_param_local_error_isBigO (x : ℝ) :
    (fun h : ℝ ↦
      rk4Step (kappaDecaySlope 0) h x (Real.kExp 0 (-x)) - Real.kExp 0 (-(x + h)))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
  have heq : (fun h : ℝ ↦
      rk4Step (kappaDecaySlope 0) h x (Real.kExp 0 (-x)) - Real.kExp 0 (-(x + h))) =
      fun h ↦ Real.exp (-x) * (rk4StabilityPoly (-h) - Real.exp (-h)) := by
    ext h
    rw [kappaRK4Step_zero_param, Real.kExp_zero_param, Real.kExp_zero_param,
      show -(x + h) = -x + -h by ring, Real.exp_add]
    ring
  rw [heq]
  exact rk4StabilityPoly_neg_sub_exp_neg_isBigO.const_mul_left _

private lemma add_isBigO {f₁ f₂ g : ℝ → ℝ}
    (h₁ : f₁ =O[𝓝 0] g) (h₂ : f₂ =O[𝓝 0] g) :
    (fun h ↦ f₁ h + f₂ h) =O[𝓝 0] g :=
  (h₁.add h₂).congr_left fun _ ↦ rfl

private lemma sub_isBigO {f₁ f₂ g : ℝ → ℝ}
    (h₁ : f₁ =O[𝓝 0] g) (h₂ : f₂ =O[𝓝 0] g) :
    (fun h ↦ f₁ h - f₂ h) =O[𝓝 0] g :=
  (h₁.sub h₂).congr_left fun _ ↦ rfl

private lemma factor_pow_isBigO {f p : ℝ → ℝ} (m : ℕ)
    (hfac : ∀ h : ℝ, f h = h ^ m * p h) (hp : Continuous p) :
    f =O[𝓝 0] (fun h : ℝ ↦ h ^ m) :=
  (((isBigO_refl (fun h : ℝ ↦ h ^ m) (𝓝 0)).mul
    ((hp.continuousAt (x := 0)).isBigO_one ℝ)).congr_left fun h ↦ (hfac h).symm).congr_right
    fun h ↦ mul_one (h ^ m)

private lemma mul_sub_mul_isBigO {u v w z : ℝ → ℝ} {m : ℕ}
    (huv : (fun h ↦ u h - v h) =O[𝓝 0] (fun h : ℝ ↦ h ^ m))
    (hwz : (fun h ↦ w h - z h) =O[𝓝 0] (fun h : ℝ ↦ h ^ m))
    (hv : Continuous v) (hw : Continuous w) :
    (fun h ↦ u h * w h - v h * z h) =O[𝓝 0] (fun h : ℝ ↦ h ^ m) := by
  have hw1 : w =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := (hw.continuousAt (x := 0)).isBigO_one ℝ
  have hv1 : v =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := (hv.continuousAt (x := 0)).isBigO_one ℝ
  have h1 : (fun h ↦ (u h - v h) * w h) =O[𝓝 0] (fun h : ℝ ↦ h ^ m) :=
    (huv.mul hw1).congr (fun _ ↦ rfl) (fun h ↦ mul_one (h ^ m))
  have h2 : (fun h ↦ v h * (w h - z h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ m) :=
    (hv1.mul hwz).congr (fun _ ↦ rfl) (fun h ↦ one_mul (h ^ m))
  exact (add_isBigO h1 h2).congr_left fun h ↦ by ring

private lemma iteratedDeriv_shift (g : ℝ → ℝ) (x : ℝ) :
    ∀ k : ℕ, iteratedDeriv k (fun h : ℝ ↦ g (x + h)) 0 = iteratedDeriv k g x
  | 0 => by simp
  | k + 1 => by
    have hderiv : deriv (fun h : ℝ ↦ g (x + h)) = fun h ↦ deriv g (x + h) := by
      ext h
      exact deriv_comp_const_add g x h
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_shift (deriv g) x k, ← iteratedDeriv_succ']

private noncomputable def rk4CubicJet (a₀ a₁ a₂ a₃ t : ℝ) : ℝ :=
  a₀ + a₁ * t + a₂ * t ^ 2 / 2 + a₃ * t ^ 3 / 6

private lemma continuous_rk4CubicJet (a₀ a₁ a₂ a₃ : ℝ) :
    Continuous (rk4CubicJet a₀ a₁ a₂ a₃) := by
  change Continuous (fun t ↦ a₀ + a₁ * t + a₂ * t ^ 2 / 2 + a₃ * t ^ 3 / 6)
  fun_prop

private noncomputable def rk4QuarticJet (a₀ a₁ a₂ a₃ h : ℝ) : ℝ :=
  a₀ * h + a₁ * h ^ 2 / 2 + a₂ * h ^ 3 / 6 + a₃ * h ^ 4 / 24

private lemma continuous_rk4QuarticJet (a₀ a₁ a₂ a₃ : ℝ) :
    Continuous (rk4QuarticJet a₀ a₁ a₂ a₃) := by
  change Continuous (fun h ↦ a₀ * h + a₁ * h ^ 2 / 2 + a₂ * h ^ 3 / 6 + a₃ * h ^ 4 / 24)
  fun_prop

private noncomputable def rk4LinInc (a₀ : ℝ) (uh u1 : ℝ → ℝ) (h : ℝ) : ℝ :=
  (1 / 6 : ℝ) * (a₀ + 4 * uh h + u1 h) +
    (h / 6) * (uh h * (a₀ + uh h + u1 h)) +
    (h ^ 2 / 12) * ((a₀ + u1 h) * uh h ^ 2) +
    (h ^ 3 / 24) * (a₀ * (uh h ^ 2 * u1 h))

private noncomputable def rk4Order4Poly (a₀ a₁ a₂ a₃ h : ℝ) : ℝ :=
  1 + a₀ * h + (a₁ / 2 + a₀ ^ 2 / 2) * h ^ 2 +
    (a₂ / 6 + a₀ * a₁ / 2 + a₀ ^ 3 / 6) * h ^ 3 +
    (a₃ / 24 + a₀ * a₂ / 6 + a₁ ^ 2 / 8 + a₀ ^ 2 * a₁ / 4 + a₀ ^ 4 / 24) * h ^ 4

private lemma rk4LinInc_amp_sub_isBigO (a₀ : ℝ) {u_h v_h u_1 v_1 : ℝ → ℝ}
    (hu_h : Continuous u_h) (hv_h : Continuous v_h)
    (hu_1 : Continuous u_1) (hv_1 : Continuous v_1)
    (ha_half_tay : (fun h : ℝ ↦ u_h h - v_h h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4))
    (ha_tay : (fun h : ℝ ↦ u_1 h - v_1 h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4)) :
    (fun h : ℝ ↦
      (1 + h * rk4LinInc a₀ u_h u_1 h) - (1 + h * rk4LinInc a₀ v_h v_1 h))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
  have hG_diff : (fun h : ℝ ↦ rk4LinInc a₀ u_h u_1 h - rk4LinInc a₀ v_h v_1 h)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
    have ht1 : (fun h : ℝ ↦ (1 / 6 : ℝ) * (a₀ + 4 * u_h h + u_1 h) -
        (1 / 6 : ℝ) * (a₀ + 4 * v_h h + v_1 h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) :=
      ((add_isBigO (ha_half_tay.const_mul_left 4) ha_tay).const_mul_left (1 / 6)).congr_left
        fun h ↦ by ring
    have hsum3 : (fun h : ℝ ↦ (a₀ + u_h h + u_1 h) - (a₀ + v_h h + v_1 h)) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ 4) :=
      (add_isBigO ha_half_tay ha_tay).congr_left fun h ↦ by ring
    have hp2 := mul_sub_mul_isBigO ha_half_tay hsum3 hv_h ((continuous_const.add hu_h).add hu_1)
    have ht2 : (fun h : ℝ ↦ (h / 6) * (u_h h * (a₀ + u_h h + u_1 h)) -
        (h / 6) * (v_h h * (a₀ + v_h h + v_1 h))) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
      have hh6 : (fun h : ℝ ↦ h / 6) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
        ((continuous_id.div_const 6).continuousAt (x := (0 : ℝ))).isBigO_one ℝ
      exact (hh6.mul hp2).congr (fun h ↦ by ring) (fun _ ↦ one_mul _)
    have huh_sq : (fun h : ℝ ↦ u_h h ^ 2 - v_h h ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) :=
      (mul_sub_mul_isBigO ha_half_tay ha_half_tay hv_h hu_h).congr_left fun h ↦ by ring
    have ha0_u1 : (fun h : ℝ ↦ (a₀ + u_1 h) - (a₀ + v_1 h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) :=
      ha_tay.congr_left fun h ↦ by ring
    have hp3 := mul_sub_mul_isBigO ha0_u1 huh_sq (continuous_const.add hv_1) (hu_h.pow 2)
    have ht3 : (fun h : ℝ ↦ (h ^ 2 / 12) * ((a₀ + u_1 h) * u_h h ^ 2) -
        (h ^ 2 / 12) * ((a₀ + v_1 h) * v_h h ^ 2)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
      have hh12 : (fun h : ℝ ↦ h ^ 2 / 12) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
        (((continuous_pow 2).div_const 12).continuousAt (x := (0 : ℝ))).isBigO_one ℝ
      exact (hh12.mul hp3).congr (fun h ↦ by ring) (fun _ ↦ one_mul _)
    have hp4 := (mul_sub_mul_isBigO huh_sq ha_tay (hv_h.pow 2) hu_1).const_mul_left a₀
    have ht4 : (fun h : ℝ ↦ (h ^ 3 / 24) * (a₀ * (u_h h ^ 2 * u_1 h)) -
        (h ^ 3 / 24) * (a₀ * (v_h h ^ 2 * v_1 h))) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
      have hh24 : (fun h : ℝ ↦ h ^ 3 / 24) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
        (((continuous_pow 3).div_const 24).continuousAt (x := (0 : ℝ))).isBigO_one ℝ
      exact (hh24.mul hp4).congr (fun h ↦ by ring) (fun _ ↦ one_mul _)
    exact (add_isBigO (add_isBigO (add_isBigO ht1 ht2) ht3) ht4).congr_left
      fun h ↦ by simp only [rk4LinInc]; ring
  exact (((isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).mul hG_diff).congr_right fun h ↦ by ring).congr_left
    fun h ↦ by ring

private lemma rk4LinInc_cubicJet_sub_order4Poly_isBigO (a₀ a₁ a₂ a₃ : ℝ) :
    (fun h : ℝ ↦
      (1 + h * rk4LinInc a₀ (fun s ↦ rk4CubicJet a₀ a₁ a₂ a₃ (s / 2))
        (rk4CubicJet a₀ a₁ a₂ a₃) h) - rk4Order4Poly a₀ a₁ a₂ a₃ h)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
  let v_h : ℝ → ℝ := fun h ↦ rk4CubicJet a₀ a₁ a₂ a₃ (h / 2)
  let v_1 : ℝ → ℝ := rk4CubicJet a₀ a₁ a₂ a₃
  have hQa_cont : Continuous v_1 := continuous_rk4CubicJet a₀ a₁ a₂ a₃
  have hv_h : Continuous v_h := hQa_cont.comp (by fun_prop)
  have hv_1 : Continuous v_1 := hQa_cont
  have hR_eq : ∀ h : ℝ,
      (1 + h * rk4LinInc a₀ v_h v_1 h) - rk4Order4Poly a₀ a₁ a₂ a₃ h =
        ((1 / 6 : ℝ) * h ^ 2 * (v_h h * (a₀ + v_h h + v_1 h)) -
          ((a₀ ^ 2 / 2) * h ^ 2 + (a₀ * a₁ / 2) * h ^ 3 +
            (a₀ * a₂ / 6 + a₁ ^ 2 / 8) * h ^ 4)) +
        ((1 / 12 : ℝ) * h ^ 3 * ((a₀ + v_1 h) * v_h h ^ 2) -
          ((a₀ ^ 3 / 6) * h ^ 3 + (a₀ ^ 2 * a₁ / 4) * h ^ 4)) +
        ((1 / 24 : ℝ) * h ^ 4 * (a₀ * (v_h h ^ 2 * v_1 h)) - (a₀ ^ 4 / 24) * h ^ 4) := fun h ↦ by
    simp only [rk4Order4Poly, rk4LinInc, v_h, v_1, rk4CubicJet]
    ring
  let v_h2 : ℝ → ℝ := fun h ↦ a₀ + a₁ * (h / 2) + a₂ * (h / 2) ^ 2 / 2
  let v_12 : ℝ → ℝ := fun h ↦ a₀ + a₁ * h + a₂ * h ^ 2 / 2
  have hv_h2 : Continuous v_h2 := by dsimp [v_h2]; fun_prop
  have hd_vh2 : (fun h : ℝ ↦ v_h h - v_h2 h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) :=
    ((isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝 0)).const_mul_left (a₃ / 48)).congr_left
      fun h ↦ by simp only [v_h, v_h2, rk4CubicJet]; ring
  have hd_v12 : (fun h : ℝ ↦ v_1 h - v_12 h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) :=
    ((isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝 0)).const_mul_left (a₃ / 6)).congr_left
      fun h ↦ by simp only [v_1, v_12, rk4CubicJet]; ring
  have hd_sum2 : (fun h : ℝ ↦ (a₀ + v_h h + v_1 h) - (a₀ + v_h2 h + v_12 h)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 3) :=
    (add_isBigO hd_vh2 hd_v12).congr_left fun h ↦ by ring
  have hp2_sub := mul_sub_mul_isBigO hd_vh2 hd_sum2 hv_h2 ((continuous_const.add hv_h).add hv_1)
  have hp2_rem : (fun h : ℝ ↦ (1 / 6 : ℝ) * h ^ 2 * (v_h2 h * (a₀ + v_h2 h + v_12 h)) -
      ((a₀ ^ 2 / 2) * h ^ 2 + (a₀ * a₁ / 2) * h ^ 3 + (a₀ * a₂ / 6 + a₁ ^ 2 / 8) * h ^ 4))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) :=
    factor_pow_isBigO (p := fun h : ℝ ↦ a₁ * a₂ / 12 + 5 * a₂ ^ 2 / 384 * h) 5
      (fun h ↦ by dsimp [v_h2, v_12]; ring) (by fun_prop)
  have hb2 : (fun h : ℝ ↦ (1 / 6 : ℝ) * h ^ 2 * (v_h h * (a₀ + v_h h + v_1 h)) -
      ((a₀ ^ 2 / 2) * h ^ 2 + (a₀ * a₁ / 2) * h ^ 3 + (a₀ * a₂ / 6 + a₁ ^ 2 / 8) * h ^ 4))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
    have hm : (fun h : ℝ ↦ (1 / 6 : ℝ) * h ^ 2 *
        (v_h h * (a₀ + v_h h + v_1 h) - v_h2 h * (a₀ + v_h2 h + v_12 h)))
        =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) :=
      (((isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0)).const_mul_left (1 / 6 : ℝ)).mul
        hp2_sub).congr_right fun h ↦ by ring
    exact (add_isBigO hm hp2_rem).congr_left fun h ↦ by ring
  let v_h1 : ℝ → ℝ := fun h ↦ a₀ + a₁ * (h / 2)
  let v_11 : ℝ → ℝ := fun h ↦ a₀ + a₁ * h
  have hv_h1 : Continuous v_h1 := by dsimp [v_h1]; fun_prop
  have hv_11 : Continuous v_11 := by dsimp [v_11]; fun_prop
  have hd_vh1 : (fun h : ℝ ↦ v_h h - v_h1 h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) :=
    factor_pow_isBigO (p := fun h : ℝ ↦ a₂ / 8 + a₃ / 48 * h) 2
      (fun h ↦ by simp only [v_h, v_h1, rk4CubicJet]; ring) (by fun_prop)
  have hd_v11 : (fun h : ℝ ↦ v_1 h - v_11 h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) :=
    factor_pow_isBigO (p := fun h : ℝ ↦ a₂ / 2 + a₃ / 6 * h) 2
      (fun h ↦ by simp only [v_1, v_11, rk4CubicJet]; ring) (by fun_prop)
  have hd_vh1_sq : (fun h : ℝ ↦ v_h h ^ 2 - v_h1 h ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) :=
    (mul_sub_mul_isBigO hd_vh1 hd_vh1 hv_h1 hv_h).congr_left fun h ↦ by ring
  have hd_a0_v11 : (fun h : ℝ ↦ (a₀ + v_1 h) - (a₀ + v_11 h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) :=
    hd_v11.congr_left fun h ↦ by ring
  have hp3_sub := mul_sub_mul_isBigO hd_a0_v11 hd_vh1_sq (continuous_const.add hv_11)
    (hv_h.pow 2)
  have hp3_rem : (fun h : ℝ ↦ (1 / 12 : ℝ) * h ^ 3 * ((a₀ + v_11 h) * v_h1 h ^ 2) -
      ((a₀ ^ 3 / 6) * h ^ 3 + (a₀ ^ 2 * a₁ / 4) * h ^ 4)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) :=
    factor_pow_isBigO (p := fun h : ℝ ↦ a₀ * a₁ ^ 2 / 8 + a₁ ^ 3 / 48 * h) 5
      (fun h ↦ by dsimp [v_h1, v_11]; ring) (by fun_prop)
  have hb3 : (fun h : ℝ ↦ (1 / 12 : ℝ) * h ^ 3 * ((a₀ + v_1 h) * v_h h ^ 2) -
      ((a₀ ^ 3 / 6) * h ^ 3 + (a₀ ^ 2 * a₁ / 4) * h ^ 4)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
    have hm : (fun h : ℝ ↦ (1 / 12 : ℝ) * h ^ 3 *
        ((a₀ + v_1 h) * v_h h ^ 2 - (a₀ + v_11 h) * v_h1 h ^ 2))
        =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) :=
      (((isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝 0)).const_mul_left (1 / 12 : ℝ)).mul
        hp3_sub).congr_right fun h ↦ by ring
    exact (add_isBigO hm hp3_rem).congr_left fun h ↦ by ring
  have hd_vh0 : (fun h : ℝ ↦ v_h h - (fun _ ↦ a₀) h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) :=
    factor_pow_isBigO (p := fun h : ℝ ↦ a₁ / 2 + a₂ / 8 * h + a₃ / 48 * h ^ 2) 1
      (fun h ↦ by simp only [v_h, rk4CubicJet]; ring) (by fun_prop)
  have hd_v10 : (fun h : ℝ ↦ v_1 h - (fun _ ↦ a₀) h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) :=
    factor_pow_isBigO (p := fun h : ℝ ↦ a₁ + a₂ / 2 * h + a₃ / 6 * h ^ 2) 1
      (fun h ↦ by simp only [v_1, rk4CubicJet]; ring) (by fun_prop)
  have hd_vh0_sq : (fun h : ℝ ↦ v_h h ^ 2 - (fun _ ↦ a₀ ^ 2) h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) :=
    (mul_sub_mul_isBigO hd_vh0 hd_vh0 continuous_const hv_h).congr_left fun h ↦ by ring
  have hp4_sub := (mul_sub_mul_isBigO hd_vh0_sq hd_v10 continuous_const hv_1).const_mul_left a₀
  have hb4 : (fun h : ℝ ↦ (1 / 24 : ℝ) * h ^ 4 * (a₀ * (v_h h ^ 2 * v_1 h)) -
      (a₀ ^ 4 / 24) * h ^ 4) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) :=
    ((((isBigO_refl (fun h : ℝ ↦ h ^ 4) (𝓝 0)).const_mul_left (1 / 24 : ℝ)).mul
      hp4_sub).congr_right fun h ↦ by ring).congr_left fun h ↦ by ring
  exact (add_isBigO (add_isBigO hb2 hb3) hb4).congr_left fun h ↦ (hR_eq h).symm

private lemma exp_sub_rk4Order4Poly_isBigO (a₀ a₁ a₂ a₃ : ℝ) {I : ℝ → ℝ}
    (hI_cont : Continuous I) (hI0 : I 0 = 0)
    (hI_tay : (fun h : ℝ ↦ I h - rk4QuarticJet a₀ a₁ a₂ a₃ h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5)) :
    (fun h : ℝ ↦ Real.exp (I h) - rk4Order4Poly a₀ a₁ a₂ a₃ h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
  let QI : ℝ → ℝ := rk4QuarticJet a₀ a₁ a₂ a₃
  have hQI_cont : Continuous QI := continuous_rk4QuarticJet a₀ a₁ a₂ a₃
  have hI_tend : Tendsto I (𝓝 0) (𝓝 0) := by simpa [hI0] using hI_cont.tendsto 0
  have hQI_O : QI =O[𝓝 0] (fun h : ℝ ↦ h) :=
    (factor_pow_isBigO (p := fun h : ℝ ↦ a₀ + a₁ / 2 * h + a₂ / 6 * h ^ 2 + a₃ / 24 * h ^ 3) 1
      (fun h ↦ by simp only [QI, rk4QuarticJet]; ring) (by fun_prop)).congr_right fun h ↦ pow_one h
  have hI_O : I =O[𝓝 0] (fun h : ℝ ↦ h) := by
    have h51 : (fun h : ℝ ↦ h ^ 5) =O[𝓝 0] (fun h : ℝ ↦ h) :=
      (isLittleO_pow_pow (by norm_num : 1 < 5)).isBigO.congr_right fun h ↦ pow_one h
    exact (add_isBigO (hI_tay.trans h51) hQI_O).congr_left fun h ↦ sub_add_cancel (I h) (QI h)
  have hexp_R4 : (fun h : ℝ ↦ Real.exp (I h) - rk4StabilityPoly (I h)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 5) := by
    have hneg : (fun u : ℝ ↦ Real.exp u - rk4StabilityPoly u) =O[𝓝 0] (fun u : ℝ ↦ u ^ 5) := by
      have hc := rk4StabilityPoly_neg_sub_exp_neg_isBigO.comp_tendsto
        (by simpa using continuous_neg.tendsto (0 : ℝ))
      have hn5 : (fun u : ℝ ↦ (-u) ^ 5) =O[𝓝 0] (fun u : ℝ ↦ u ^ 5) :=
        (isBigO_refl (fun u : ℝ ↦ u ^ 5) (𝓝 0)).neg_left.congr_left fun u ↦ by ring
      exact ((hc.trans hn5).neg_left).congr_left fun u ↦ by
        simp only [Function.comp_apply, neg_neg]
        ring
    have hI5 : (fun h : ℝ ↦ I h ^ 5) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by simpa using hI_O.pow 5
    exact (hneg.comp_tendsto hI_tend).trans hI5
  have hR4_QI : (fun h : ℝ ↦ rk4StabilityPoly (I h) - rk4StabilityPoly (QI h)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 5) := by
    have hI2 : (fun h : ℝ ↦ I h ^ 2 - QI h ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) :=
      (mul_sub_mul_isBigO hI_tay hI_tay hQI_cont hI_cont).congr_left fun h ↦ by ring
    have hI3 : (fun h : ℝ ↦ I h ^ 3 - QI h ^ 3) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) :=
      (mul_sub_mul_isBigO hI2 hI_tay (hQI_cont.pow 2) hI_cont).congr_left fun h ↦ by ring
    have hI4 : (fun h : ℝ ↦ I h ^ 4 - QI h ^ 4) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) :=
      (mul_sub_mul_isBigO hI3 hI_tay (hQI_cont.pow 3) hI_cont).congr_left fun h ↦ by ring
    exact (add_isBigO (add_isBigO (add_isBigO hI_tay (hI2.const_mul_left (1 / 2)))
      (hI3.const_mul_left (1 / 6))) (hI4.const_mul_left (1 / 24))).congr_left fun h ↦ by
        simp only [rk4StabilityPoly_apply]
        ring
  have hQI_T4 : (fun h : ℝ ↦ rk4StabilityPoly (QI h) - rk4Order4Poly a₀ a₁ a₂ a₃ h)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
    let QI2 : ℝ → ℝ := fun h ↦ a₀ * h + a₁ * h ^ 2 / 2 + a₂ * h ^ 3 / 6
    have hsq_sub : (fun h : ℝ ↦ QI h ^ 2 / 2 - QI2 h ^ 2 / 2) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) :=
      factor_pow_isBigO
        (p := fun h : ℝ ↦ (a₃ / 24) * (a₀ + a₁ / 2 * h + a₂ / 6 * h ^ 2 + a₃ / 48 * h ^ 3)) 5
        (fun h ↦ by simp only [QI, QI2, rk4QuarticJet]; ring) (by fun_prop)
    have hsq_rem : (fun h : ℝ ↦ QI2 h ^ 2 / 2 -
        ((a₀ ^ 2 / 2) * h ^ 2 + (a₀ * a₁ / 2) * h ^ 3 + (a₀ * a₂ / 6 + a₁ ^ 2 / 8) * h ^ 4))
        =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) :=
      factor_pow_isBigO (p := fun h : ℝ ↦ a₁ * a₂ / 12 + a₂ ^ 2 / 72 * h) 5
        (fun h ↦ by dsimp [QI2]; ring) (by fun_prop)
    have hcub : (fun h : ℝ ↦ QI h ^ 3 / 6 - ((a₀ ^ 3 / 6) * h ^ 3 + (a₀ ^ 2 * a₁ / 4) * h ^ 4))
        =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
      let w : ℝ → ℝ := fun h ↦ a₁ / 2 + a₂ / 6 * h + a₃ / 24 * h ^ 2
      exact factor_pow_isBigO
        (p := fun h : ℝ ↦
          a₀ ^ 2 * (a₂ / 12 + a₃ / 48 * h) + a₀ * w h ^ 2 / 2 + h * w h ^ 3 / 6) 5
        (fun h ↦ by simp only [QI, rk4QuarticJet, w]; ring) (by dsimp [w]; fun_prop)
    have hquar : (fun h : ℝ ↦ QI h ^ 4 / 24 - (a₀ ^ 4 / 24) * h ^ 4) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ 5) := by
      let w : ℝ → ℝ := fun h ↦ a₁ / 2 + a₂ / 6 * h + a₃ / 24 * h ^ 2
      exact factor_pow_isBigO
        (p := fun h : ℝ ↦
          (4 * a₀ ^ 3 * w h + 6 * a₀ ^ 2 * h * w h ^ 2 +
            4 * a₀ * h ^ 2 * w h ^ 3 + h ^ 3 * w h ^ 4) / 24) 5
        (fun h ↦ by simp only [QI, rk4QuarticJet, w]; ring) (by dsimp [w]; fun_prop)
    exact (add_isBigO (add_isBigO (add_isBigO hsq_sub hsq_rem) hcub) hquar).congr_left
      fun h ↦ by simp only [rk4StabilityPoly_apply, QI, rk4QuarticJet, QI2, rk4Order4Poly]; ring
  exact (add_isBigO (add_isBigO hexp_R4 hR4_QI) hQI_T4).congr_left fun h ↦ by
    rw [sub_add_sub_cancel, sub_add_sub_cancel]

private lemma rk4Step_kappaDecaySlope_factor (κ h x y : ℝ) :
    rk4Step (kappaDecaySlope κ) h x y =
      y * (1 + h * rk4LinInc (-(1 / √(1 + κ ^ 2 * x ^ 2)))
        (fun s ↦ -(1 / √(1 + κ ^ 2 * (x + s / 2) ^ 2)))
        (fun s ↦ -(1 / √(1 + κ ^ 2 * (x + s) ^ 2))) h) := by
  rw [rk4Step_apply, rk4Increment_apply, rk4Stage4_apply, rk4Stage3_apply,
    rk4Stage2_apply, rk4Stage1_apply]
  simp only [smul_eq_mul, kappaDecaySlope_apply, rk4LinInc]
  ring

/-- Sharp fourth-order local truncation error bound $O(h^5)$ as $h \to 0$ for `rk4Step` applied
to the $\kappa$-decay ODE for every deformation parameter $\kappa \in \mathbb{R}$ (§8.3). -/
theorem kappaRK4Step_local_error_isBigO (κ x : ℝ) :
    (fun h : ℝ ↦
      rk4Step (kappaDecaySlope κ) h x (Real.kExp κ (-x)) - Real.kExp κ (-(x + h)))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
  let a : ℝ → ℝ := fun t ↦ -(1 / √(1 + κ ^ 2 * t ^ 2))
  have ha_cd : ∀ m : ℕ, ContDiff ℝ m a := fun m ↦ by
    have hsqrt : ContDiff ℝ m (fun t : ℝ ↦ √(1 + κ ^ 2 * t ^ 2)) :=
      (by fun_prop : ContDiff ℝ m (fun s : ℝ ↦ 1 + κ ^ 2 * s ^ 2)).sqrt fun t ↦ by positivity
    exact (contDiff_const.div hsqrt fun t ↦ (sqrt_one_add_sq_pos κ t).ne').neg
  have ha_cont : Continuous a := (ha_cd 0).continuous
  let a₀ : ℝ := a x
  let a₁ : ℝ := iteratedDeriv 1 a x
  let a₂ : ℝ := iteratedDeriv 2 a x
  let a₃ : ℝ := iteratedDeriv 3 a x
  have hQa_cont : Continuous (rk4CubicJet a₀ a₁ a₂ a₃) := continuous_rk4CubicJet a₀ a₁ a₂ a₃
  have hu_h : Continuous (fun h : ℝ ↦ a (x + h / 2)) := ha_cont.comp (by fun_prop)
  have hv_h : Continuous (fun h : ℝ ↦ rk4CubicJet a₀ a₁ a₂ a₃ (h / 2)) :=
    hQa_cont.comp (by fun_prop)
  have hu_1 : Continuous (fun h : ℝ ↦ a (x + h)) := ha_cont.comp (by fun_prop)
  have ha_tay : (fun h : ℝ ↦ a (x + h) - rk4CubicJet a₀ a₁ a₂ a₃ h)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
    refine (taylor_lagrange_sum_isBigO (ha_cd 4) x).congr_left fun h ↦ ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, Nat.factorial, rk4CubicJet, a₀, a₁, a₂, a₃]
    push_cast
    ring
  have ha_half_tay : (fun h : ℝ ↦ a (x + h / 2) - rk4CubicJet a₀ a₁ a₂ a₃ (h / 2))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
    have hhalf : Tendsto (fun h : ℝ ↦ h / 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.div_const 2).tendsto (0 : ℝ)
    have hh4 : (fun h : ℝ ↦ (h / 2) ^ 4) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) :=
      ((isBigO_refl (fun h : ℝ ↦ h ^ 4) (𝓝 0)).const_mul_left (1 / 16 : ℝ)).congr_left
        fun h ↦ by ring
    exact (ha_tay.comp_tendsto hhalf).trans hh4
  have hamp_diff := rk4LinInc_amp_sub_isBigO a₀ hu_h hv_h hu_1 hQa_cont ha_half_tay ha_tay
  have hpoly_F := rk4LinInc_cubicJet_sub_order4Poly_isBigO a₀ a₁ a₂ a₃
  let I : ℝ → ℝ := fun h ↦ Real.kNum κ x - Real.kNum κ (x + h)
  have hI_cd : ContDiff ℝ (4 + 1 : ℕ) I :=
    contDiff_const.sub ((Real.contDiff_kNum κ).comp (contDiff_const.add contDiff_id))
  have hI_deriv : deriv I = fun h ↦ a (x + h) := by
    ext h
    have hk := (Real.hasDerivAt_kNum κ (x + h)).comp h ((hasDerivAt_id' h).const_add x)
    have hd := (hk.const_sub (Real.kNum κ x)).deriv
    simpa [I, a] using hd
  have hI_iter : ∀ k : ℕ, iteratedDeriv (k + 1) I 0 = iteratedDeriv k a x := fun k ↦ by
    rw [iteratedDeriv_succ', hI_deriv, iteratedDeriv_shift a x k]
  have hI_tay : (fun h : ℝ ↦ I h - rk4QuarticJet a₀ a₁ a₂ a₃ h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
    refine (taylor_lagrange_sum_isBigO hI_cd 0).congr_left fun h ↦ ?_
    simp only [zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedDeriv_zero, hI_iter 0, hI_iter 1, hI_iter 2, hI_iter 3, Nat.factorial]
    have hI0 : I 0 = 0 := by simp [I]
    rw [hI0]
    simp only [rk4QuarticJet, a₀, a₁, a₂, a₃]
    push_cast
    ring
  have hexp_T4 := exp_sub_rk4Order4Poly_isBigO a₀ a₁ a₂ a₃ hI_cd.continuous (by simp [I]) hI_tay
  have hF_exp : (fun h : ℝ ↦
      (1 + h * rk4LinInc a₀ (fun s ↦ a (x + s / 2)) (fun s ↦ a (x + s)) h) - Real.exp (I h))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) :=
    (sub_isBigO (add_isBigO hamp_diff hpoly_F) hexp_T4).congr_left fun _ ↦ by
      rw [sub_add_sub_cancel, sub_sub_sub_cancel_right]
  have hstep_eq : ∀ h : ℝ,
      rk4Step (kappaDecaySlope κ) h x (Real.kExp κ (-x)) - Real.kExp κ (-(x + h)) =
        Real.kExp κ (-x) *
          ((1 + h * rk4LinInc a₀ (fun s ↦ a (x + s / 2)) (fun s ↦ a (x + s)) h) - Real.exp (I h)) :=
    fun h ↦ by
      have hex : Real.kExp κ (-(x + h)) = Real.kExp κ (-x) * Real.exp (I h) := by
        simp only [Real.kExp_def, Real.kNum_neg, I, ← Real.exp_add]
        congr 1
        ring
      rw [rk4Step_kappaDecaySlope_factor, hex, mul_sub]
  simp_rw [hstep_eq]
  exact hF_exp.const_mul_left (Real.kExp κ (-x))

/-- Fourth-order local consistency of `rk4Step (kappaDecaySlope κ)` on $y(t) = \exp_\kappa(-t)$:
dividing the one-step local truncation error by $h^4$ tends to $0$ as $h \to 0$ (§8.3). -/
theorem kappaRK4Step_local_consistency (κ x : ℝ) :
    Tendsto (fun h : ℝ ↦
      (rk4Step (kappaDecaySlope κ) h x (Real.kExp κ (-x)) - Real.kExp κ (-(x + h))) / h ^ 4)
      (𝓝[≠] 0) (𝓝 0) := by
  have hO := (kappaRK4Step_local_error_isBigO κ x).mono
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hdiv : (fun h : ℝ ↦
      (rk4Step (kappaDecaySlope κ) h x (Real.kExp κ (-x)) - Real.kExp κ (-(x + h))) / h ^ 4)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h) := by
    refine (hO.mul (isBigO_refl (fun h : ℝ ↦ (h ^ 4)⁻¹) (𝓝[≠] 0))).congr'
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm) ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    field_simp [hh]
  have ho : (fun h : ℝ ↦
      (rk4Step (kappaDecaySlope κ) h x (Real.kExp κ (-x)) - Real.kExp κ (-(x + h))) / h ^ 4)
      =o[𝓝[≠] 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    hdiv.trans_isLittleO (by
      rw [Asymptotics.isLittleO_one_iff]
      exact tendsto_id.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))))
  rwa [Asymptotics.isLittleO_one_iff] at ho

/-- Discrete Grönwall fourth-order global trajectory error bound for `rk4Trajectory` on
`kappaDecaySlope κ`: if the one-step local truncation defects along the grid points are bounded
by $C_{\mathrm{loc}}\,h^5$ ($h \ge 0$), then after $n$ steps
$|y_n - \exp_\kappa(-(x_0 + n h))| \le e^{n h} |y_0 - \exp_\kappa(-x_0)| +
C_{\mathrm{loc}}\,h^4\,\mathrm{gronwallEnvelope}\,1\,(n h)$ (§8.3). -/
theorem kappaRK4Trajectory_global_error_le {κ h x₀ y₀ C_loc : ℝ} {n : ℕ}
    (hh : 0 ≤ h) (hC : 0 ≤ C_loc)
    (hloc : ∀ m < n,
      |rk4Step (kappaDecaySlope κ) h (x₀ + (m : ℝ) * h)
          (Real.kExp κ (-(x₀ + (m : ℝ) * h))) -
        Real.kExp κ (-(x₀ + ((m : ℝ) + 1) * h))| ≤ C_loc * h ^ 5) :
    |rk4Trajectory (kappaDecaySlope κ) h x₀ y₀ n - Real.kExp κ (-(x₀ + (n : ℝ) * h))| ≤
      Real.exp ((n : ℝ) * h) * |y₀ - Real.kExp κ (-x₀)| +
        C_loc * h ^ 4 * gronwallEnvelope 1 ((n : ℝ) * h) := by
  have hrk_le_exp : rk4StabilityPoly h ≤ Real.exp h := by
    have hsum := Real.sum_le_exp_of_nonneg hh 5
    refine le_trans (le_of_eq ?_) hsum
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, rk4StabilityPoly_apply]
    push_cast
    ring
  have hgeom : ∀ k ≤ n,
      |rk4Trajectory (kappaDecaySlope κ) h x₀ y₀ k - Real.kExp κ (-(x₀ + (k : ℝ) * h))| ≤
        (Real.exp h) ^ k * |y₀ - Real.kExp κ (-x₀)| +
          C_loc * h ^ 5 * ∑ j ∈ Finset.range k, (Real.exp h) ^ j := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < n := Nat.lt_of_succ_le hk
      have hm_ih := ih hm_lt.le
      set xm : ℝ := x₀ + (m : ℝ) * h
      set ym : ℝ := rk4Trajectory (kappaDecaySlope κ) h x₀ y₀ m
      set zm : ℝ := Real.kExp κ (-xm)
      have hsplit : rk4Trajectory (kappaDecaySlope κ) h x₀ y₀ (m + 1) -
            Real.kExp κ (-(x₀ + ((m + 1 : ℕ) : ℝ) * h)) =
          (rk4Step (kappaDecaySlope κ) h xm ym - rk4Step (kappaDecaySlope κ) h xm zm) +
            (rk4Step (kappaDecaySlope κ) h xm zm - Real.kExp κ (-(x₀ + ((m : ℝ) + 1) * h))) := by
        rw [rk4Trajectory_succ, Nat.cast_add, Nat.cast_one]
        ring
      have hstab : |rk4Step (kappaDecaySlope κ) h xm ym - rk4Step (kappaDecaySlope κ) h xm zm| ≤
          Real.exp h * |ym - zm| := by
        have hlip := norm_rk4Step_sub_le (norm_kappaDecaySlope_sub_le κ) h xm ym zm
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh, mul_one] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_right hrk_le_exp (abs_nonneg _))
      have h1 := (abs_add_le _ _).trans (add_le_add hstab (hloc m hm_lt))
      rw [hsplit]
      calc |rk4Step (kappaDecaySlope κ) h xm ym - rk4Step (kappaDecaySlope κ) h xm zm +
              (rk4Step (kappaDecaySlope κ) h xm zm - Real.kExp κ (-(x₀ + ((m : ℝ) + 1) * h)))|
          ≤ Real.exp h * |ym - zm| + C_loc * h ^ 5 := h1
        _ ≤ Real.exp h * ((Real.exp h) ^ m * |y₀ - Real.kExp κ (-x₀)| +
              C_loc * h ^ 5 * ∑ j ∈ Finset.range m, (Real.exp h) ^ j) + C_loc * h ^ 5 :=
            add_le_add (mul_le_mul_of_nonneg_left hm_ih (Real.exp_pos h).le) le_rfl
        _ = (Real.exp h) ^ (m + 1) * |y₀ - Real.kExp κ (-x₀)| +
              C_loc * h ^ 5 * ∑ j ∈ Finset.range (m + 1), (Real.exp h) ^ j := by
            rw [Finset.sum_range_succ']
            simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]
            ring
  have hexp_pow : (Real.exp h) ^ n = Real.exp ((n : ℝ) * h) := by
    rw [← Real.exp_nat_mul]
  have hsum_le : h * ∑ j ∈ Finset.range n, (Real.exp h) ^ j ≤
      gronwallEnvelope 1 ((n : ℝ) * h) := by
    rcases hh.eq_or_lt with rfl | hh_pos
    · simp
    · have hexp_gt1 : 1 < Real.exp h := Real.one_lt_exp_iff.mpr hh_pos
      have hsub_pos : 0 < Real.exp h - 1 := sub_pos.mpr hexp_gt1
      have hh_le : h ≤ Real.exp h - 1 := by linarith [Real.add_one_le_exp h]
      rw [geom_sum_eq hexp_gt1.ne', hexp_pow, gronwallEnvelope_of_ne_zero one_ne_zero,
        one_mul, div_one]
      have hnum_nonneg : 0 ≤ Real.exp ((n : ℝ) * h) - 1 := by
        rw [← hexp_pow]
        exact sub_nonneg.mpr (one_le_pow₀ hexp_gt1.le)
      calc h * ((Real.exp ((n : ℝ) * h) - 1) / (Real.exp h - 1))
          = (h / (Real.exp h - 1)) * (Real.exp ((n : ℝ) * h) - 1) := by ring
        _ ≤ 1 * (Real.exp ((n : ℝ) * h) - 1) :=
            mul_le_mul_of_nonneg_right ((div_le_one hsub_pos).mpr hh_le) hnum_nonneg
        _ = Real.exp ((n : ℝ) * h) - 1 := one_mul _
  calc |rk4Trajectory (kappaDecaySlope κ) h x₀ y₀ n - Real.kExp κ (-(x₀ + (n : ℝ) * h))|
      ≤ Real.exp ((n : ℝ) * h) * |y₀ - Real.kExp κ (-x₀)| +
          C_loc * h ^ 4 * (h * ∑ j ∈ Finset.range n, (Real.exp h) ^ j) := by
        refine (hgeom n le_rfl).trans_eq ?_
        rw [hexp_pow]
        ring
    _ ≤ Real.exp ((n : ℝ) * h) * |y₀ - Real.kExp κ (-x₀)| +
          C_loc * h ^ 4 * gronwallEnvelope 1 ((n : ℝ) * h) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hC (pow_nonneg hh 4)))

end Papers.arxiv_2409_16372
