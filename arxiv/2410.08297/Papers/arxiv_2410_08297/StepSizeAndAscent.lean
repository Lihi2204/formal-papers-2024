module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Bresch, Dirk A. Lorenz, Felix
   Schneppe, Maximilian Winkler, "Matrix-Free Stochastic Calculation of Operator Norms Without
   Using Adjoints", arXiv:2410.08297 (v3), https://arxiv.org/abs/2410.08297, DOI:
   https://doi.org/10.1137/25m1772277. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2410_08297.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Exact Line-Search Stepsize, Ascent Identity, and Sublinear Cross-Term Decay

This module formalizes the exact one-dimensional Rayleigh-quotient line search, the closed-form
optimal stepsize, the per-iteration ascent formula, almost-sure vanishing of the cross-term
coefficients, and the sublinear minimum-square decay rate for Jonas Bresch, Dirk A. Lorenz, Felix
Schneppe, and Maximilian Winkler, *"Matrix-Free Stochastic Calculation of Operator Norms Without
Using Adjoints"* (`arXiv:2410.08297v3`), under standard Lean axioms.

## Main Results

* `lineSearchObj_eq_add_div`, `hasDerivAt_lineSearchObj`, `tendsto_lineSearchObj_atTop`,
  `tendsto_lineSearchObj_atBot`: rational decomposition, derivative, and asymptotic limits of the
  one-dimensional line-search objective.
* `stepSize_eq_div_of_ne_zero`, `stepSize_quad_eq`, `stepA_mul_stepSize_sub_stepB`: algebraic
  identities and quadratic optimality equation satisfied by `stepSize`.
* `lineSearchObj_lt_stepSize`, `isMaxOn_rayleigh_iff_eq_stepSize`,
  `isMaxOn_lineSearchObj_zero_of_stepB_neg`, `not_exists_isMaxOn_lineSearchObj_of_stepB_pos`,
  `lineSearchObj_lt_norm_sq_of_stepA_zero_of_stepB_pos`, `sSup_range_lineSearchObj_of_stepB_pos`,
  `lineSearchObj_eq_const_of_stepB_eq_zero`: complete characterization of global maximizers and
  supremum non-attainment of the line-search objective across all sign regimes of $a_k$ and $b_k$.
* `norm_stepUpdate_sq_sub`, `ascent_formula`, `monotone_norm_apply_algV`,
  `exists_tendsto_norm_apply_algV`: exact step ascent $\tau_k a_k$, monotonicity, and convergence
  of $\|A v^k\|$.
* `tendsto_algA_zero`, `ae_tendsto_algA_zero`: convergence $a_k \to 0$ along unit-initialized
  trajectories.
* `sum_algA_sq_le_two_opNorm_pow_four`, `min_algA_sq_le`, `ae_min_algA_sq_le`,
  `min_algA_mul_algTau_le`, `ae_min_algA_mul_algTau_le`: deterministic and almost-sure $O(1/n)$
  minimum rates for $a_k^2$ and $a_k \tau_k$.
-/

public section

namespace Papers.arxiv_2410_08297

open scoped InnerProductSpace Real Topology
open Filter MeasureTheory

variable {d m : ℕ}

/-! ### Rational expansion, derivative, and limits of the line-search objective -/

section LineSearchCalculus

variable (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
  (v x : EuclideanSpace ℝ (Fin d))

/-- Expresses `lineSearchObj A v x τ` as `‖A v‖ ^ 2` plus a rational perturbation in `stepA` and
`stepB`. -/
theorem lineSearchObj_eq_add_div (τ : ℝ) :
    lineSearchObj A v x τ =
      ‖A v‖ ^ 2 + (2 * stepA A v x * τ + stepB A v x * τ ^ 2) / (1 + τ ^ 2) := by
  have hden : 1 + τ ^ 2 ≠ 0 := by positivity
  rw [lineSearchObj_apply, stepA_apply, stepB_apply, norm_add_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hden]
  ring

private theorem lineSearchObj_eq_norm_right_add_div (τ : ℝ) :
    lineSearchObj A v x τ =
      ‖A x‖ ^ 2 + (2 * stepA A v x * τ - stepB A v x) / (1 + τ ^ 2) := by
  have hden : 1 + τ ^ 2 ≠ 0 := by positivity
  rw [lineSearchObj_eq_add_div, stepB_apply]
  field_simp [hden]
  ring

/-- Exact derivative of the one-dimensional line-search objective `lineSearchObj A v x` at `τ`. -/
theorem hasDerivAt_lineSearchObj (τ : ℝ) :
    HasDerivAt (lineSearchObj A v x)
      (2 * (stepA A v x + stepB A v x * τ - stepA A v x * τ ^ 2) / (1 + τ ^ 2) ^ 2) τ := by
  have hfn : lineSearchObj A v x =
      fun t ↦ ‖A v‖ ^ 2 + (2 * stepA A v x * t + stepB A v x * t ^ 2) / (1 + t ^ 2) :=
    funext (lineSearchObj_eq_add_div A v x)
  rw [hfn]
  have hp : HasDerivAt (fun t : ℝ ↦ 2 * stepA A v x * t + stepB A v x * t ^ 2)
      (2 * stepA A v x * 1 + stepB A v x * ((2 : ℕ) * τ ^ (2 - 1))) τ :=
    ((hasDerivAt_id τ).const_mul (2 * stepA A v x)).add
      ((hasDerivAt_pow 2 τ).const_mul (stepB A v x))
  have hq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (0 + (2 : ℕ) * τ ^ (2 - 1)) τ :=
    (hasDerivAt_const τ (1 : ℝ)).add (hasDerivAt_pow 2 τ)
  have hdiv := hp.div hq (by positivity : 1 + τ ^ 2 ≠ 0)
  have htot := (hasDerivAt_const τ (‖A v‖ ^ 2)).add hdiv
  convert htot using 1
  push_cast
  ring

/-- Formula for `deriv (lineSearchObj A v x) τ`. -/
theorem deriv_lineSearchObj (τ : ℝ) :
    deriv (lineSearchObj A v x) τ =
      2 * (stepA A v x + stepB A v x * τ - stepA A v x * τ ^ 2) / (1 + τ ^ 2) ^ 2 :=
  (hasDerivAt_lineSearchObj A v x τ).deriv

/-- As `τ → +∞`, `lineSearchObj A v x τ` converges to `‖A x‖ ^ 2`. -/
theorem tendsto_lineSearchObj_atTop :
    Tendsto (lineSearchObj A v x) atTop (𝓝 (‖A x‖ ^ 2)) := by
  have hfn : lineSearchObj A v x =
      fun τ ↦ ‖A x‖ ^ 2 + (2 * stepA A v x * τ - stepB A v x) / (1 + τ ^ 2) :=
    funext (lineSearchObj_eq_norm_right_add_div A v x)
  rw [hfn]
  have hrem : Tendsto (fun τ : ℝ ↦ (2 * stepA A v x * τ - stepB A v x) / (1 + τ ^ 2))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set C := 2 * |stepA A v x| + |stepB A v x|
    have hub : Tendsto (fun τ : ℝ ↦ C * τ⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ
    have hτ_pos : 0 < τ := by linarith
    have hden_pos : 0 < 1 + τ ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    have hnum : |2 * stepA A v x * τ - stepB A v x| ≤ C * τ := by
      have h1 : |2 * stepA A v x * τ - stepB A v x| ≤
          |2 * stepA A v x * τ| + |stepB A v x| := abs_sub _ _
      have h2 : |2 * stepA A v x * τ| = 2 * |stepA A v x| * τ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_of_pos hτ_pos]
      have h3 : |stepB A v x| ≤ |stepB A v x| * τ := le_mul_of_one_le_right (abs_nonneg _) hτ
      linarith
    calc |2 * stepA A v x * τ - stepB A v x| / (1 + τ ^ 2)
        ≤ (C * τ) / τ ^ 2 := by
          have hCτ : 0 ≤ C * τ := mul_nonneg (by positivity) hτ_pos.le
          exact div_le_div₀ hCτ hnum (sq_pos_of_pos hτ_pos) (by linarith)
      _ = C * τ⁻¹ := by
          rw [sq, mul_div_mul_right C τ hτ_pos.ne', div_eq_mul_inv]
  simpa using (tendsto_const_nhds (x := ‖A x‖ ^ 2)).add hrem

/-- As `τ → -∞`, `lineSearchObj A v x τ` converges to `‖A x‖ ^ 2`. -/
theorem tendsto_lineSearchObj_atBot :
    Tendsto (lineSearchObj A v x) atBot (𝓝 (‖A x‖ ^ 2)) := by
  have heq : lineSearchObj A v x = fun τ ↦ lineSearchObj A v (-x) (-τ) := by
    ext τ
    simp [lineSearchObj_apply, smul_neg, neg_smul, neg_neg]
  rw [heq, ← norm_neg (A x), ← map_neg A x]
  exact (tendsto_lineSearchObj_atTop A v (-x)).comp tendsto_neg_atBot_atTop

end LineSearchCalculus

/-! ### Algebraic properties of the closed-form optimal stepsize -/

section StepSizeAlgebra

variable {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}

/-- Whenever `stepA A v x ≠ 0`, `stepSize A v x` equals
`(stepB A v x + √(stepB A v x ^ 2 + 4 * stepA A v x ^ 2)) / (2 * stepA A v x)` regardless of the
sign of `stepA A v x`. -/
theorem stepSize_eq_div_of_ne_zero {v x : EuclideanSpace ℝ (Fin d)} (ha : stepA A v x ≠ 0) :
    stepSize A v x =
      (stepB A v x + √(stepB A v x ^ 2 + 4 * stepA A v x ^ 2)) / (2 * stepA A v x) := by
  set a := stepA A v x
  set b := stepB A v x
  have ha_abs_pos : 0 < 2 * |a| := by positivity
  have hrad : b ^ 2 / (4 * a ^ 2) + 1 = (b ^ 2 + 4 * a ^ 2) / (2 * |a|) ^ 2 := by
    have hsq : (2 * |a|) ^ 2 = 4 * a ^ 2 := by rw [mul_pow, sq_abs]; norm_num
    rw [hsq]
    field_simp [pow_ne_zero 2 ha]
  have hsqrt : √(b ^ 2 / (4 * a ^ 2) + 1) = √(b ^ 2 + 4 * a ^ 2) / (2 * |a|) := by
    rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_sq ha_abs_pos.le]
  rw [stepSize_apply, hsqrt, ← add_div]
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
    ring
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos]
    ring

/-- When `stepA A v x ≠ 0`, the product `stepA A v x * stepSize A v x` simplifies to
`(stepB A v x + √(stepB A v x ^ 2 + 4 * stepA A v x ^ 2)) / 2`. -/
theorem stepA_mul_stepSize_of_ne_zero {v x : EuclideanSpace ℝ (Fin d)} (ha : stepA A v x ≠ 0) :
    stepA A v x * stepSize A v x =
      (stepB A v x + √(stepB A v x ^ 2 + 4 * stepA A v x ^ 2)) / 2 := by
  rw [stepSize_eq_div_of_ne_zero ha]
  field_simp [ha]

/-- Closed-form expression for `stepA A v x * stepSize A v x` across both `stepA = 0` and
`stepA ≠ 0`. -/
theorem stepA_mul_stepSize_eq (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v x : EuclideanSpace ℝ (Fin d)) :
    stepA A v x * stepSize A v x =
      if stepA A v x = 0 then 0
      else (stepB A v x + √(stepB A v x ^ 2 + 4 * stepA A v x ^ 2)) / 2 := by
  split_ifs with ha
  · rw [ha, zero_mul]
  · exact stepA_mul_stepSize_of_ne_zero ha

/-- Whenever `stepA A v x ≠ 0`, the ascent product `stepA A v x * stepSize A v x` is strictly
positive. -/
theorem stepA_mul_stepSize_pos {v x : EuclideanSpace ℝ (Fin d)} (ha : stepA A v x ≠ 0) :
    0 < stepA A v x * stepSize A v x := by
  rw [stepA_mul_stepSize_of_ne_zero ha]
  have hlt : |stepB A v x| < √(stepB A v x ^ 2 + 4 * stepA A v x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_ne_zero ha])
  have hneg : -stepB A v x ≤ |stepB A v x| := neg_le_abs _
  linarith

/-- The ascent product `stepA A v x * stepSize A v x` is always nonnegative. -/
theorem stepA_mul_stepSize_nonneg (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v x : EuclideanSpace ℝ (Fin d)) : 0 ≤ stepA A v x * stepSize A v x := by
  by_cases ha : stepA A v x = 0
  · rw [ha, zero_mul]
  · exact (stepA_mul_stepSize_pos ha).le

/-- `stepSize A v x = 0` if and only if `stepA A v x = 0`. -/
theorem stepSize_eq_zero_iff (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v x : EuclideanSpace ℝ (Fin d)) : stepSize A v x = 0 ↔ stepA A v x = 0 := by
  refine ⟨fun h0 ↦ ?_, stepSize_of_stepA_eq_zero⟩
  by_contra ha
  have hpos := stepA_mul_stepSize_pos ha
  rw [h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- `stepSize A v x` is strictly positive if and only if `stepA A v x` is strictly positive. -/
theorem stepSize_pos_iff (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v x : EuclideanSpace ℝ (Fin d)) : 0 < stepSize A v x ↔ 0 < stepA A v x := by
  constructor
  · intro hτ
    have ha : stepA A v x ≠ 0 := fun h0 ↦ by
      rw [stepSize_of_stepA_eq_zero h0] at hτ
      exact lt_irrefl 0 hτ
    exact pos_of_mul_pos_left (stepA_mul_stepSize_pos ha) hτ.le
  · intro ha
    exact pos_of_mul_pos_right (stepA_mul_stepSize_pos ha.ne') ha.le

/-- `stepSize A v x` is strictly negative if and only if `stepA A v x` is strictly negative. -/
theorem stepSize_neg_iff (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v x : EuclideanSpace ℝ (Fin d)) : stepSize A v x < 0 ↔ stepA A v x < 0 := by
  constructor
  · intro hτ
    have ha : stepA A v x ≠ 0 := fun h0 ↦ by
      rw [stepSize_of_stepA_eq_zero h0] at hτ
      exact lt_irrefl 0 hτ
    exact neg_of_mul_pos_left (stepA_mul_stepSize_pos ha) hτ.le
  · intro ha
    exact neg_of_mul_pos_right (stepA_mul_stepSize_pos ha.ne) ha.le

/-- Algebraic cross-term identity $a \tau (a \tau - b) = a^2$, valid for all `v` and `x`. -/
theorem stepA_mul_stepSize_sub_stepB
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v x : EuclideanSpace ℝ (Fin d)) :
    stepA A v x * stepSize A v x * (stepA A v x * stepSize A v x - stepB A v x) =
      stepA A v x ^ 2 := by
  by_cases ha : stepA A v x = 0
  · rw [ha]; ring
  · rw [stepA_mul_stepSize_of_ne_zero ha]
    set b := stepB A v x
    set s := √(b ^ 2 + 4 * stepA A v x ^ 2)
    have hs : s ^ 2 = b ^ 2 + 4 * stepA A v x ^ 2 := Real.sq_sqrt (by positivity)
    calc (b + s) / 2 * ((b + s) / 2 - b) = (s ^ 2 - b ^ 2) / 4 := by ring
      _ = stepA A v x ^ 2 := by rw [hs]; ring

/-- Quadratic optimality equation $-a \tau^2 + b \tau + a = 0$ satisfied by `stepSize A v x` for
all vectors `v` and `x`. -/
theorem stepSize_quad_eq (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v x : EuclideanSpace ℝ (Fin d)) :
    -stepA A v x * stepSize A v x ^ 2 + stepB A v x * stepSize A v x + stepA A v x = 0 := by
  by_cases ha : stepA A v x = 0
  · rw [stepSize_of_stepA_eq_zero ha, ha]; ring
  · refine mul_left_cancel₀ ha (by linear_combination -stepA_mul_stepSize_sub_stepB A v x)

/-- Rationalized form of `stepSize A v x` valid whenever `stepB A v x < 0` (including at
`stepA A v x = 0`), removing the apparent singularity as `stepA A v x → 0`. -/
theorem stepSize_eq_of_stepB_neg {v x : EuclideanSpace ℝ (Fin d)} (hb : stepB A v x < 0) :
    stepSize A v x =
      2 * stepA A v x / (√(stepB A v x ^ 2 + 4 * stepA A v x ^ 2) - stepB A v x) := by
  by_cases ha : stepA A v x = 0
  · rw [stepSize_of_stepA_eq_zero ha, ha]; simp
  · rw [stepSize_eq_div_of_ne_zero ha]
    set b := stepB A v x
    set s := √(b ^ 2 + 4 * stepA A v x ^ 2)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hden_ne : s - b ≠ 0 := by linarith
    have hs_sq : s ^ 2 = b ^ 2 + 4 * stepA A v x ^ 2 := Real.sq_sqrt (by positivity)
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero ha) hden_ne]
    linear_combination hs_sq

/-- When `stepB A v x ≤ -c₀` with `0 ≤ c₀`, the squared stepsize is bounded by
`c₀ * stepSize A v x ^ 2 ≤ stepA A v x * stepSize A v x`. -/
theorem mul_stepSize_sq_le_stepA_mul_stepSize {v x : EuclideanSpace ℝ (Fin d)} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hb : stepB A v x ≤ -c₀) :
    c₀ * stepSize A v x ^ 2 ≤ stepA A v x * stepSize A v x := by
  by_cases ha : stepA A v x = 0
  · rw [stepSize_of_stepA_eq_zero ha, ha]; simp
  · have hpos := stepA_mul_stepSize_pos ha
    have hquad := stepSize_quad_eq A v x
    have hτ_ne : stepSize A v x ≠ 0 := (stepSize_eq_zero_iff A v x).not.mpr ha
    have hτ_sq_pos : 0 < stepSize A v x ^ 2 := sq_pos_of_ne_zero hτ_ne
    have hprod : stepA A v x * stepSize A v x * (1 - stepSize A v x ^ 2) =
        -stepB A v x * stepSize A v x ^ 2 := by linear_combination stepSize A v x * hquad
    have hnb : 0 ≤ -stepB A v x := by linarith
    have hsub_nonneg : 0 ≤ 1 - stepSize A v x ^ 2 := by
      rcases eq_or_lt_of_le hnb with hb0 | hbn
      · rw [← hb0, zero_mul] at hprod
        have := (mul_eq_zero.mp hprod).resolve_left hpos.ne'
        linarith
      · have hrhs : 0 < -stepB A v x * stepSize A v x ^ 2 := mul_pos hbn hτ_sq_pos
        exact (pos_of_mul_pos_right (hprod.symm ▸ hrhs) hpos.le).le
    calc c₀ * stepSize A v x ^ 2
        ≤ -stepB A v x * stepSize A v x ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) hτ_sq_pos.le
      _ = stepA A v x * stepSize A v x * (1 - stepSize A v x ^ 2) := hprod.symm
      _ ≤ stepA A v x * stepSize A v x * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (stepSize A v x)]) hpos.le
      _ = stepA A v x * stepSize A v x := mul_one _

end StepSizeAlgebra

/-! ### Global maximization of the one-dimensional line-search objective -/

section StepSizeOptimality

variable {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}

/-- When `stepA A v x ≠ 0`, `deriv (lineSearchObj A v x) τ = 0` holds if and only if `τ` equals
one of the two critical roots `stepB / (2 * stepA) ± √(stepB ^ 2 / (4 * stepA ^ 2) + 1)`. -/
theorem deriv_lineSearchObj_eq_zero_iff {v x : EuclideanSpace ℝ (Fin d)} (ha : stepA A v x ≠ 0)
    (τ : ℝ) :
    deriv (lineSearchObj A v x) τ = 0 ↔
      τ = stepB A v x / (2 * stepA A v x) + √(stepB A v x ^ 2 / (4 * stepA A v x ^ 2) + 1) ∨
        τ = stepB A v x / (2 * stepA A v x) - √(stepB A v x ^ 2 / (4 * stepA A v x ^ 2) + 1) := by
  set a := stepA A v x
  set b := stepB A v x
  set r := √(b ^ 2 / (4 * a ^ 2) + 1)
  have hr_sq : r ^ 2 = b ^ 2 / (4 * a ^ 2) + 1 := Real.sq_sqrt (by positivity)
  have hden : (1 + τ ^ 2) ^ 2 ≠ 0 := by positivity
  rw [deriv_lineSearchObj, div_eq_zero_iff, or_iff_left hden, mul_eq_zero,
    or_iff_right (two_ne_zero' ℝ)]
  have hfac : a + b * τ - a * τ ^ 2 =
      -a * ((τ - (b / (2 * a) + r)) * (τ - (b / (2 * a) - r))) := by
    have hcalc : (τ - (b / (2 * a) + r)) * (τ - (b / (2 * a) - r)) =
        (τ - b / (2 * a)) ^ 2 - r ^ 2 := by ring
    rw [hcalc, hr_sq]; field_simp [ha]; ring
  rw [hfac, mul_eq_zero, or_iff_right (neg_ne_zero.mpr ha), mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Evaluating `lineSearchObj A v x` at `stepSize A v x` yields
`‖A v‖ ^ 2 + stepA A v x * stepSize A v x`. -/
theorem lineSearchObj_stepSize (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v x : EuclideanSpace ℝ (Fin d)) :
    lineSearchObj A v x (stepSize A v x) = ‖A v‖ ^ 2 + stepA A v x * stepSize A v x := by
  set τ := stepSize A v x
  have hden : 1 + τ ^ 2 ≠ 0 := by positivity
  have hquad := stepSize_quad_eq A v x
  rw [lineSearchObj_eq_add_div]
  congr 1
  rw [div_eq_iff hden]
  linear_combination τ * hquad

private theorem stepA_mul_stepSize_mul_sub_lineSearchObj
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v x : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    stepA A v x * stepSize A v x * (1 + τ ^ 2) *
        (lineSearchObj A v x (stepSize A v x) - lineSearchObj A v x τ) =
      stepA A v x ^ 2 * (τ - stepSize A v x) ^ 2 := by
  set τ₀ := stepSize A v x
  have hden : 1 + τ ^ 2 ≠ 0 := by positivity
  have hquad := stepSize_quad_eq A v x
  have hdiff : (1 + τ ^ 2) * (lineSearchObj A v x τ₀ - lineSearchObj A v x τ) =
      stepA A v x * τ₀ * (1 + τ ^ 2) - (2 * stepA A v x * τ + stepB A v x * τ ^ 2) := by
    rw [lineSearchObj_stepSize, lineSearchObj_eq_add_div]
    field_simp [hden]
    ring
  calc stepA A v x * τ₀ * (1 + τ ^ 2) * (lineSearchObj A v x τ₀ - lineSearchObj A v x τ)
      = stepA A v x * τ₀ * ((1 + τ ^ 2) * (lineSearchObj A v x τ₀ - lineSearchObj A v x τ)) :=
        mul_assoc _ _ _
    _ = stepA A v x * τ₀ *
          (stepA A v x * τ₀ * (1 + τ ^ 2) - (2 * stepA A v x * τ + stepB A v x * τ ^ 2)) := by
        rw [hdiff]
    _ = stepA A v x ^ 2 * (τ - τ₀) ^ 2 := by
        linear_combination -stepA A v x * τ ^ 2 * hquad

/-- When `stepA A v x ≠ 0`, `stepSize A v x` strictly dominates every other stepsize `τ` under
`lineSearchObj A v x`. -/
theorem lineSearchObj_lt_stepSize {v x : EuclideanSpace ℝ (Fin d)} (ha : stepA A v x ≠ 0)
    {τ : ℝ} (hτ : τ ≠ stepSize A v x) :
    lineSearchObj A v x τ < lineSearchObj A v x (stepSize A v x) := by
  have hid := stepA_mul_stepSize_mul_sub_lineSearchObj A v x τ
  have hfac : 0 < stepA A v x * stepSize A v x * (1 + τ ^ 2) :=
    mul_pos (stepA_mul_stepSize_pos ha) (by positivity)
  have hrhs : 0 < stepA A v x ^ 2 * (τ - stepSize A v x) ^ 2 :=
    mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero (sub_ne_zero.mpr hτ))
  have hsub : 0 < lineSearchObj A v x (stepSize A v x) - lineSearchObj A v x τ :=
    pos_of_mul_pos_right (hid.symm ▸ hrhs) hfac.le
  linarith

/-- When `stepA A v x ≠ 0`, `lineSearchObj A v x` is globally bounded above by its value at
`stepSize A v x`. -/
theorem lineSearchObj_le_stepSize {v x : EuclideanSpace ℝ (Fin d)} (ha : stepA A v x ≠ 0)
    (τ : ℝ) : lineSearchObj A v x τ ≤ lineSearchObj A v x (stepSize A v x) := by
  rcases eq_or_ne τ (stepSize A v x) with rfl | hne
  · exact le_rfl
  · exact (lineSearchObj_lt_stepSize ha hne).le

/-- When `stepA A v x ≠ 0`, `stepSize A v x` is the unique global maximizer of
`lineSearchObj A v x` on `ℝ`. -/
theorem isMaxOn_lineSearchObj_iff_eq_stepSize {v x : EuclideanSpace ℝ (Fin d)}
    (ha : stepA A v x ≠ 0) (τ : ℝ) :
    IsMaxOn (lineSearchObj A v x) Set.univ τ ↔ τ = stepSize A v x := by
  rw [isMaxOn_iff]
  refine ⟨fun hmax ↦ ?_, fun h ↦ h ▸ fun t _ ↦ lineSearchObj_le_stepSize ha t⟩
  by_contra hne
  linarith [hmax (stepSize A v x) trivial, lineSearchObj_lt_stepSize ha hne]

/-- For orthonormal `v` and `x` with `stepA A v x ≠ 0`, `stepSize A v x` is the unique global
maximizer of the Rayleigh quotient `t ↦ ‖A (v + t • x)‖ ^ 2 / ‖v + t • x‖ ^ 2` over `ℝ`. -/
theorem isMaxOn_rayleigh_iff_eq_stepSize {v x : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (hx : ‖x‖ = 1) (hvx : ⟪v, x⟫_ℝ = 0) (ha : stepA A v x ≠ 0) (τ : ℝ) :
    IsMaxOn (fun t : ℝ ↦ ‖A (v + t • x)‖ ^ 2 / ‖v + t • x‖ ^ 2) Set.univ τ ↔
      τ = stepSize A v x := by
  have hfn : (fun t : ℝ ↦ ‖A (v + t • x)‖ ^ 2 / ‖v + t • x‖ ^ 2) = lineSearchObj A v x :=
    funext fun t ↦ (lineSearchObj_eq_rayleigh hv hx hvx t).symm
  rw [hfn]
  exact isMaxOn_lineSearchObj_iff_eq_stepSize ha τ

/-- When `stepA A v x = 0` and `stepB A v x < 0`, `τ = 0` is the unique global maximizer of
`lineSearchObj A v x`. -/
theorem isMaxOn_lineSearchObj_zero_of_stepB_neg {v x : EuclideanSpace ℝ (Fin d)}
    (ha : stepA A v x = 0) (hb : stepB A v x < 0) (τ : ℝ) :
    IsMaxOn (lineSearchObj A v x) Set.univ τ ↔ τ = 0 := by
  rw [isMaxOn_iff]
  constructor
  · intro hmax
    by_contra hne
    have h0 := hmax 0 trivial
    rw [lineSearchObj_zero, lineSearchObj_eq_add_div, ha] at h0
    have hneg : (2 * 0 * τ + stepB A v x * τ ^ 2) / (1 + τ ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_ne_zero hne]) (by positivity)
    linarith
  · rintro rfl t _
    rw [lineSearchObj_zero, lineSearchObj_eq_add_div, ha]
    have hle : (2 * 0 * t + stepB A v x * t ^ 2) / (1 + t ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg t]) (by positivity)
    linarith

/-- When `stepA A v x = 0` and `0 < stepB A v x`, `lineSearchObj A v x` does not attain a global
maximum on `ℝ`. -/
theorem not_exists_isMaxOn_lineSearchObj_of_stepB_pos {v x : EuclideanSpace ℝ (Fin d)}
    (ha : stepA A v x = 0) (hb : 0 < stepB A v x) :
    ¬ ∃ τ : ℝ, IsMaxOn (lineSearchObj A v x) Set.univ τ := by
  rintro ⟨τ, hmax⟩
  set t := |τ| + 1
  have ht_sq : τ ^ 2 < t ^ 2 := by
    have : |τ| < t := by linarith
    nlinarith [sq_abs τ, abs_nonneg τ]
  have hle := isMaxOn_iff.mp hmax t trivial
  rw [lineSearchObj_eq_add_div A v x t, lineSearchObj_eq_add_div A v x τ, ha] at hle
  have hdiff : 0 < (2 * 0 * t + stepB A v x * t ^ 2) / (1 + t ^ 2) -
      (2 * 0 * τ + stepB A v x * τ ^ 2) / (1 + τ ^ 2) := by
    have hd1 : 0 < 1 + t ^ 2 := by positivity
    have hd2 : 0 < 1 + τ ^ 2 := by positivity
    rw [div_sub_div _ _ hd1.ne' hd2.ne']
    refine div_pos ?_ (mul_pos hd1 hd2)
    nlinarith
  linarith

/-- When `stepA A v x = 0` and `0 < stepB A v x`, `lineSearchObj A v x τ` is strictly less than
its asymptotic limit `‖A x‖ ^ 2` for every `τ : ℝ`. -/
theorem lineSearchObj_lt_norm_sq_of_stepA_zero_of_stepB_pos {v x : EuclideanSpace ℝ (Fin d)}
    (ha : stepA A v x = 0) (hb : 0 < stepB A v x) (τ : ℝ) :
    lineSearchObj A v x τ < ‖A x‖ ^ 2 := by
  rw [lineSearchObj_eq_norm_right_add_div A v x τ, ha]
  have hneg : (2 * 0 * τ - stepB A v x) / (1 + τ ^ 2) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith

/-- When `stepA A v x = 0` and `0 < stepB A v x`, the supremum of `lineSearchObj A v x` over `ℝ`
equals `‖A x‖ ^ 2` and is not attained by any `τ : ℝ`. -/
theorem sSup_range_lineSearchObj_of_stepB_pos {v x : EuclideanSpace ℝ (Fin d)}
    (ha : stepA A v x = 0) (hb : 0 < stepB A v x) :
    sSup (Set.range (lineSearchObj A v x)) = ‖A x‖ ^ 2 ∧
      sSup (Set.range (lineSearchObj A v x)) ∉ Set.range (lineSearchObj A v x) := by
  have hub : ∀ y ∈ Set.range (lineSearchObj A v x), y ≤ ‖A x‖ ^ 2 := by
    rintro y ⟨τ, rfl⟩
    exact (lineSearchObj_lt_norm_sq_of_stepA_zero_of_stepB_pos ha hb τ).le
  have hbdd : BddAbove (Set.range (lineSearchObj A v x)) := ⟨‖A x‖ ^ 2, hub⟩
  have hle : sSup (Set.range (lineSearchObj A v x)) ≤ ‖A x‖ ^ 2 :=
    csSup_le (Set.range_nonempty _) hub
  have hge : ‖A x‖ ^ 2 ≤ sSup (Set.range (lineSearchObj A v x)) :=
    le_of_tendsto (tendsto_lineSearchObj_atTop A v x)
      (Filter.Eventually.of_forall fun τ ↦ le_csSup hbdd ⟨τ, rfl⟩)
  have hsSup : sSup (Set.range (lineSearchObj A v x)) = ‖A x‖ ^ 2 := le_antisymm hle hge
  refine ⟨hsSup, ?_⟩
  rw [hsSup]
  rintro ⟨τ, hτ⟩
  exact (lineSearchObj_lt_norm_sq_of_stepA_zero_of_stepB_pos ha hb τ).ne hτ

/-- When `stepA A v x = 0` and `stepB A v x = 0`, `lineSearchObj A v x` is identically equal to
`‖A v‖ ^ 2`. -/
theorem lineSearchObj_eq_const_of_stepB_eq_zero {v x : EuclideanSpace ℝ (Fin d)}
    (ha : stepA A v x = 0) (hb : stepB A v x = 0) (τ : ℝ) :
    lineSearchObj A v x τ = ‖A v‖ ^ 2 := by
  rw [lineSearchObj_eq_add_div, ha, hb]
  simp

end StepSizeOptimality

/-! ### Per-step ascent formula, monotonicity, and norm convergence -/

section AscentAndMonotonicity

/-- For orthonormal `v` and `x`, `stepUpdate A v x` coincides with normalizing
`v + stepSize A v x • x` by its Euclidean norm. -/
theorem stepUpdate_eq_norm_inv_smul
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v x : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) (hvx : ⟪v, x⟫_ℝ = 0) :
    stepUpdate A v x =
      (‖v + stepSize A v x • x‖)⁻¹ • (v + stepSize A v x • x) := by
  set τ := stepSize A v x
  have hnorm_sq : ‖v + τ • x‖ ^ 2 = 1 + τ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, hvx, mul_zero, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, hv, hx, one_pow, mul_one, sq_abs]
  rw [stepUpdate_apply, ← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Squared operator image norm of `stepUpdate A v x` equals `lineSearchObj A v x` evaluated at
`stepSize A v x`. -/
theorem norm_apply_stepUpdate_sq (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v x : EuclideanSpace ℝ (Fin d)) :
    ‖A (stepUpdate A v x)‖ ^ 2 = lineSearchObj A v x (stepSize A v x) := by
  set τ := stepSize A v x
  have hpos : 0 < 1 + τ ^ 2 := by positivity
  rw [stepUpdate_apply, map_smul, map_add, map_smul, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, inv_pow, Real.sq_sqrt hpos.le, lineSearchObj_apply, inv_mul_eq_div]

/-- Deterministic single-step ascent formula
`‖A (stepUpdate A v x)‖ ^ 2 - ‖A v‖ ^ 2 = stepSize A v x * stepA A v x`. -/
theorem norm_stepUpdate_sq_sub (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v x : EuclideanSpace ℝ (Fin d)) :
    ‖A (stepUpdate A v x)‖ ^ 2 - ‖A v‖ ^ 2 = stepSize A v x * stepA A v x := by
  rw [norm_apply_stepUpdate_sq, lineSearchObj_stepSize]; ring

section StochasticAscent

variable {Ω : Type*}

/-- Per-iteration objective ascent identity `‖A v^{k+1}‖ ^ 2 - ‖A v^k‖ ^ 2 = τ_k * a_k`. -/
theorem ascent_formula (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v₀ : Ω → EuclideanSpace ℝ (Fin d)) (y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) :
    ‖A (algV A v₀ y (k + 1) ω)‖ ^ 2 - ‖A (algV A v₀ y k ω)‖ ^ 2 =
      algTau A v₀ y k ω * algA A v₀ y k ω := by
  rw [algV_succ_eq_stepUpdate, algTau_apply, algA_apply]
  exact norm_stepUpdate_sq_sub A (algV A v₀ y k ω) (algX A v₀ y k ω)

/-- The squared image norms `k ↦ ‖A (algV A v₀ y k ω)‖ ^ 2` are monotonically nondecreasing. -/
theorem monotone_norm_sq_apply_algV
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v₀ : Ω → EuclideanSpace ℝ (Fin d)) (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    Monotone (fun k ↦ ‖A (algV A v₀ y k ω)‖ ^ 2) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hasc := ascent_formula A v₀ y k ω
  have hnn : 0 ≤ algTau A v₀ y k ω * algA A v₀ y k ω := by
    rw [mul_comm, algA_apply, algTau_apply]; exact stepA_mul_stepSize_nonneg A _ _
  linarith

/-- The image norms `k ↦ ‖A (algV A v₀ y k ω)‖` are monotonically nondecreasing. -/
theorem monotone_norm_apply_algV
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v₀ : Ω → EuclideanSpace ℝ (Fin d)) (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    Monotone (fun k ↦ ‖A (algV A v₀ y k ω)‖) := fun i j hij ↦ by
  nlinarith [monotone_norm_sq_apply_algV A v₀ y ω hij,
    norm_nonneg (A (algV A v₀ y i ω)), norm_nonneg (A (algV A v₀ y j ω))]

/-- Whenever `algA A v₀ y k ω ≠ 0` for every iteration `k`, the sequence
`k ↦ ‖A (algV A v₀ y k ω)‖` is strictly increasing. -/
theorem strictMono_norm_apply_algV
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω}
    (ha : ∀ k, algA A v₀ y k ω ≠ 0) :
    StrictMono (fun k ↦ ‖A (algV A v₀ y k ω)‖) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hasc := ascent_formula A v₀ y k ω
  have hpos : 0 < algTau A v₀ y k ω * algA A v₀ y k ω := by
    rw [mul_comm, algA_apply, algTau_apply]
    exact stepA_mul_stepSize_pos (by simpa [algA_apply] using ha k)
  nlinarith [norm_nonneg (A (algV A v₀ y k ω)), norm_nonneg (A (algV A v₀ y (k + 1) ω))]

section UnitInit

variable {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
  {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-- For unit-norm initial vectors `v₀`, every iterate satisfies `‖A (algV A v₀ y k ω)‖ ≤ ‖A‖`. -/
theorem norm_apply_algV_le_opNorm (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (k : ℕ) (ω : Ω) :
    ‖A (algV A v₀ y k ω)‖ ≤ ‖A‖ := by
  calc ‖A (algV A v₀ y k ω)‖ ≤ ‖A‖ * ‖algV A v₀ y k ω‖ := A.le_opNorm _
    _ = ‖A‖ := by rw [norm_algV hv₀ k ω, mul_one]

/-- Along every sample path with unit-norm initialization, `‖A (algV A v₀ y k ω)‖` converges to a
limit bounded above by `‖A‖`. -/
theorem exists_tendsto_norm_apply_algV (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (ω : Ω) :
    ∃ L ≤ ‖A‖, Tendsto (fun k ↦ ‖A (algV A v₀ y k ω)‖) atTop (𝓝 L) := by
  have hbdd : BddAbove (Set.range fun k ↦ ‖A (algV A v₀ y k ω)‖) :=
    ⟨‖A‖, by rintro _ ⟨k, rfl⟩; exact norm_apply_algV_le_opNorm hv₀ k ω⟩
  exact ⟨⨆ k, ‖A (algV A v₀ y k ω)‖, ciSup_le fun k ↦ norm_apply_algV_le_opNorm hv₀ k ω,
    tendsto_atTop_ciSup (monotone_norm_apply_algV A v₀ y ω) hbdd⟩

/-! ### Vanishing of the cross-term coefficients $a_k$ -/

/-- Uniform bound `|algB A v₀ y k ω| ≤ ‖A‖ ^ 2` along unit-initialized trajectories. -/
theorem abs_algB_le_opNorm_sq (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (k : ℕ) (ω : Ω) :
    |algB A v₀ y k ω| ≤ ‖A‖ ^ 2 := by
  rw [algB_apply, stepB_apply]
  have hxv : ‖A (algX A v₀ y k ω)‖ ≤ ‖A‖ := by
    calc ‖A (algX A v₀ y k ω)‖ ≤ ‖A‖ * ‖algX A v₀ y k ω‖ := A.le_opNorm _
      _ ≤ ‖A‖ * 1 := by
          rw [algX_apply]
          exact mul_le_mul_of_nonneg_left (norm_orthSearchDir_le_one _ _) (norm_nonneg A)
      _ = ‖A‖ := mul_one _
  have hx_sq := pow_le_pow_left₀ (norm_nonneg _) hxv 2
  have hv_sq : ‖A (algV A v₀ y k ω)‖ ^ 2 ≤ ‖A‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_apply_algV_le_opNorm hv₀ k ω) 2
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg ‖A (algX A v₀ y k ω)‖],
    by nlinarith [sq_nonneg ‖A (algV A v₀ y k ω)‖]⟩

/-- Along every unit-initialized sample path, the step ascent
`algTau A v₀ y k ω * algA A v₀ y k ω` converges to `0` as `k → ∞`. -/
theorem tendsto_algTau_mul_algA_zero (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (ω : Ω) :
    Tendsto (fun k ↦ algTau A v₀ y k ω * algA A v₀ y k ω) atTop (𝓝 0) := by
  obtain ⟨L, -, hL⟩ := exists_tendsto_norm_apply_algV (A := A) (y := y) hv₀ ω
  have hsq : Tendsto (fun k ↦ ‖A (algV A v₀ y k ω)‖ ^ 2) atTop (𝓝 (L ^ 2)) := hL.pow 2
  have hsub := ((tendsto_add_atTop_iff_nat 1).mpr hsq).sub hsq
  rw [sub_self] at hsub
  simpa only [ascent_formula] using hsub

/-- Along every unit-initialized sample path, `algA A v₀ y k ω` converges to `0` as `k → ∞`. -/
theorem tendsto_algA_zero (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (ω : Ω) :
    Tendsto (fun k ↦ algA A v₀ y k ω) atTop (𝓝 0) := by
  have hprod : Tendsto (fun k ↦ algA A v₀ y k ω * algTau A v₀ y k ω) atTop (𝓝 0) := by
    simpa only [mul_comm] using tendsto_algTau_mul_algA_zero (A := A) (y := y) hv₀ ω
  have hub : Tendsto (fun k ↦ algA A v₀ y k ω * algTau A v₀ y k ω *
      (algA A v₀ y k ω * algTau A v₀ y k ω + ‖A‖ ^ 2)) atTop (𝓝 0) := by
    simpa using hprod.mul (hprod.add tendsto_const_nhds)
  have hsq : Tendsto (fun k ↦ (algA A v₀ y k ω) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
      (fun k ↦ sq_nonneg _) fun k ↦ ?_
    have hid : (algA A v₀ y k ω) ^ 2 = algA A v₀ y k ω * algTau A v₀ y k ω *
        (algA A v₀ y k ω * algTau A v₀ y k ω - algB A v₀ y k ω) := by
      rw [algA_apply, algTau_apply, algB_apply]; exact (stepA_mul_stepSize_sub_stepB A _ _).symm
    have hnn : 0 ≤ algA A v₀ y k ω * algTau A v₀ y k ω := by
      rw [algA_apply, algTau_apply]; exact stepA_mul_stepSize_nonneg A _ _
    have hb : -algB A v₀ y k ω ≤ ‖A‖ ^ 2 :=
      (neg_le_abs _).trans (abs_algB_le_opNorm_sq (A := A) (y := y) hv₀ k ω)
    rw [hid]; exact mul_le_mul_of_nonneg_left (by linarith) hnn
  have habs : Tendsto (fun k ↦ |algA A v₀ y k ω|) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using (Real.continuous_sqrt.tendsto 0).comp hsq
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)

/-- Almost-sure vanishing of `algA A v₀ y k ω` as `k → ∞` under any measure `P`. -/
theorem ae_tendsto_algA_zero [MeasurableSpace Ω] (P : Measure Ω) (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ algA A v₀ y k ω) atTop (𝓝 0) :=
  Filter.Eventually.of_forall (tendsto_algA_zero hv₀)

/-! ### Sublinear decay rates for $a_k^2$ and $a_k \tau_k$ -/

/-- Per-step bound `(algA A v₀ y k ω) ^ 2 ≤ 2 * ‖A‖ ^ 2 * (‖A v^{k+1}‖ ^ 2 - ‖A v^k‖ ^ 2)`. -/
theorem algA_sq_le_two_opNorm_sq_mul_ascent (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (k : ℕ) (ω : Ω) :
    (algA A v₀ y k ω) ^ 2 ≤
      2 * ‖A‖ ^ 2 * (‖A (algV A v₀ y (k + 1) ω)‖ ^ 2 - ‖A (algV A v₀ y k ω)‖ ^ 2) := by
  have hasc : algA A v₀ y k ω * algTau A v₀ y k ω =
      ‖A (algV A v₀ y (k + 1) ω)‖ ^ 2 - ‖A (algV A v₀ y k ω)‖ ^ 2 := by
    rw [mul_comm, ascent_formula]
  have hid : (algA A v₀ y k ω) ^ 2 = algA A v₀ y k ω * algTau A v₀ y k ω *
      (algA A v₀ y k ω * algTau A v₀ y k ω - algB A v₀ y k ω) := by
    rw [algA_apply, algTau_apply, algB_apply]; exact (stepA_mul_stepSize_sub_stepB A _ _).symm
  have hnn : 0 ≤ algA A v₀ y k ω * algTau A v₀ y k ω := by
    rw [algA_apply, algTau_apply]; exact stepA_mul_stepSize_nonneg A _ _
  have hv_next : ‖A (algV A v₀ y (k + 1) ω)‖ ^ 2 ≤ ‖A‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_apply_algV_le_opNorm hv₀ (k + 1) ω) 2
  have hb : -algB A v₀ y k ω ≤ ‖A‖ ^ 2 :=
    (neg_le_abs _).trans (abs_algB_le_opNorm_sq (A := A) (y := y) hv₀ k ω)
  calc (algA A v₀ y k ω) ^ 2
      = algA A v₀ y k ω * algTau A v₀ y k ω *
          (algA A v₀ y k ω * algTau A v₀ y k ω - algB A v₀ y k ω) := hid
    _ ≤ algA A v₀ y k ω * algTau A v₀ y k ω * (2 * ‖A‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖A (algV A v₀ y k ω)‖]) hnn
    _ = 2 * ‖A‖ ^ 2 * (‖A (algV A v₀ y (k + 1) ω)‖ ^ 2 - ‖A (algV A v₀ y k ω)‖ ^ 2) := by
        rw [hasc, mul_comm]

/-- Telescoping sum identity for the cumulative step ascents over `0 ≤ k ≤ n`. -/
theorem sum_algA_mul_algTau_eq (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v₀ : Ω → EuclideanSpace ℝ (Fin d)) (y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.Iic n, algA A v₀ y k ω * algTau A v₀ y k ω =
      ‖A (algV A v₀ y (n + 1) ω)‖ ^ 2 - ‖A (algV A v₀ y 0 ω)‖ ^ 2 := by
  rw [← Nat.range_succ_eq_Iic]
  have hcongr : ∀ k, algA A v₀ y k ω * algTau A v₀ y k ω =
      ‖A (algV A v₀ y (k + 1) ω)‖ ^ 2 - ‖A (algV A v₀ y k ω)‖ ^ 2 := fun k ↦ by
    rw [mul_comm, ascent_formula]
  simp_rw [hcongr]
  exact Finset.sum_range_sub (fun k ↦ ‖A (algV A v₀ y k ω)‖ ^ 2) (n + 1)

/-- Cumulative ascent bound over `0 ≤ k ≤ n` bounded above by `‖A‖ ^ 2`. -/
theorem sum_algA_mul_algTau_le_opNorm_sq (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (n : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.Iic n, algA A v₀ y k ω * algTau A v₀ y k ω ≤ ‖A‖ ^ 2 := by
  rw [sum_algA_mul_algTau_eq]
  have hv_next : ‖A (algV A v₀ y (n + 1) ω)‖ ^ 2 ≤ ‖A‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_apply_algV_le_opNorm hv₀ (n + 1) ω) 2
  linarith [sq_nonneg ‖A (algV A v₀ y 0 ω)‖]

/-- Partial-sum bound `∑ k ∈ Finset.Iic n, (algA A v₀ y k ω) ^ 2 ≤ 2 * ‖A‖ ^ 4`. -/
theorem sum_algA_sq_le_two_opNorm_pow_four (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (n : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.Iic n, (algA A v₀ y k ω) ^ 2 ≤ 2 * ‖A‖ ^ 4 := by
  calc ∑ k ∈ Finset.Iic n, (algA A v₀ y k ω) ^ 2
      ≤ ∑ k ∈ Finset.Iic n,
          2 * ‖A‖ ^ 2 * (‖A (algV A v₀ y (k + 1) ω)‖ ^ 2 - ‖A (algV A v₀ y k ω)‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ algA_sq_le_two_opNorm_sq_mul_ascent hv₀ k ω
    _ = 2 * ‖A‖ ^ 2 * ∑ k ∈ Finset.Iic n, algA A v₀ y k ω * algTau A v₀ y k ω := by
        rw [← Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm (algA _ _ _ _ _), ascent_formula]
    _ ≤ 2 * ‖A‖ ^ 2 * ‖A‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_algA_mul_algTau_le_opNorm_sq hv₀ n ω) (by positivity)
    _ = 2 * ‖A‖ ^ 4 := by ring

private theorem inf'_Iic_le_div_of_sum_le {f : ℕ → ℝ} {n : ℕ} {C : ℝ}
    (hsum : ∑ k ∈ Finset.Iic n, f k ≤ C) :
    (Finset.Iic n).inf' Finset.nonempty_Iic f ≤ C / ((n : ℝ) + 1) := by
  rw [le_div_iff₀' (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hle : ∑ _k ∈ Finset.Iic n, (Finset.Iic n).inf' Finset.nonempty_Iic f ≤
      ∑ k ∈ Finset.Iic n, f k := Finset.sum_le_sum fun k hk ↦ Finset.inf'_le f hk
  rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hle
  exact hle.trans hsum

/-- Deterministic $O(1/n)$ decay bound on $\min_{0 \le k \le n} a_k^2$ along unit-initialized
trajectories. -/
theorem min_algA_sq_le (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (n : ℕ) (ω : Ω) :
    (Finset.Iic n).inf' Finset.nonempty_Iic (fun k ↦ (algA A v₀ y k ω) ^ 2) ≤
      2 * ‖A‖ ^ 4 / ((n : ℝ) + 1) :=
  inf'_Iic_le_div_of_sum_le (sum_algA_sq_le_two_opNorm_pow_four hv₀ n ω)

/-- Almost-sure $O(1/n)$ decay bound on $\min_{0 \le k \le n} a_k^2$ under any measure `P`. -/
theorem ae_min_algA_sq_le [MeasurableSpace Ω] (P : Measure Ω) (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (n : ℕ) :
    ∀ᵐ ω ∂P, (Finset.Iic n).inf' Finset.nonempty_Iic (fun k ↦ (algA A v₀ y k ω) ^ 2) ≤
      2 * ‖A‖ ^ 4 / ((n : ℝ) + 1) :=
  Filter.Eventually.of_forall (min_algA_sq_le hv₀ n)

/-- Deterministic $O(1/n)$ decay bound on $\min_{0 \le k \le n} a_k \tau_k$ along unit-initialized
trajectories. -/
theorem min_algA_mul_algTau_le (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (n : ℕ) (ω : Ω) :
    (Finset.Iic n).inf' Finset.nonempty_Iic (fun k ↦ algA A v₀ y k ω * algTau A v₀ y k ω) ≤
      ‖A‖ ^ 2 / ((n : ℝ) + 1) :=
  inf'_Iic_le_div_of_sum_le (sum_algA_mul_algTau_le_opNorm_sq hv₀ n ω)

/-- Almost-sure $O(1/n)$ decay bound on $\min_{0 \le k \le n} a_k \tau_k$ under a measure `P`. -/
theorem ae_min_algA_mul_algTau_le [MeasurableSpace Ω] (P : Measure Ω) (hv₀ : ∀ ω, ‖v₀ ω‖ = 1)
    (n : ℕ) :
    ∀ᵐ ω ∂P, (Finset.Iic n).inf' Finset.nonempty_Iic
      (fun k ↦ algA A v₀ y k ω * algTau A v₀ y k ω) ≤ ‖A‖ ^ 2 / ((n : ℝ) + 1) :=
  Filter.Eventually.of_forall (min_algA_mul_algTau_le hv₀ n)

end UnitInit

end StochasticAscent

end AscentAndMonotonicity

end Papers.arxiv_2410_08297
end
