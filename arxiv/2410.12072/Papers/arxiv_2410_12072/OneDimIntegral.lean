module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Tanganelli Castrillón, "An improved
   stability result for Grünbaum's inequality", arXiv:2410.12072,
   https://arxiv.org/abs/2410.12072, DOI: https://doi.org/10.1007/s12220-025-02079-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Grunbaum

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# One-Dimensional Integrals, Grünbaum Constant Bounds, and Sign-Change Inequalities

One-dimensional analytic foundations for Luca Tanganelli Castrillón,
*An improved stability result for Grünbaum's inequality* (`arXiv:2410.12072`), proved in Lean with
standard Lean axioms:

1. **Grünbaum constant and numerical inequalities**: definition of
   `grunbaumConst n = (n / (n + 1 : ℝ)) ^ n`, bounds
   `1 / 3 < (Real.exp 1)⁻¹ < grunbaumConst n ≤ 1 / 2`, the exponent estimate
   `(n ^ (3 / 2 : ℝ)) ^ (1 / (n : ℝ)) ≤ 2`, and the mean-value bound
   `t ^ (1 / (n : ℝ)) - (grunbaumConst n) ^ (1 / (n : ℝ)) ≤ 3 * (t - grunbaumConst n)`.
2. **One-dimensional truncated-cone integrals**: closed-form evaluations of
   `∫ t in Icc u v, (c * (1 - t / r)) ^ k`, its specialization `v = r`, and its first moment
   `∫ t in Icc u r, t * (c * (1 - t / r)) ^ k`.
3. **Sign-change first-moment and $L^1$ estimates**: for `f ∈ L¹(ℝ)` with `x * f x ∈ L¹(ℝ)`,
   `∫ f = 0`, `f ≤ 0` on `(-∞, w)`, and `f ≥ 0` on `(w, ∞)`, we have `0 ≤ ∫ x, x * f x`, and
   if `|f| ≤ M` everywhere, `∫ x, |f x| ≤ 2 * Real.sqrt (M * ∫ x, x * f x)`.
4. **Translation sign witness and repair**: the explicit step function `erratumStepFunc` shows
   that shifting by `x - w` reverses the sign-change threshold relative to `0`, whereas shifting
   by `x + w` preserves both the sign-change threshold at `0` and the first moment
   `∫ x, x * f x`.

## Main declarations (inside `Papers.arxiv_2410_12072`)

- `grunbaumConst`, `grunbaumConst_def`, `grunbaumConst_zero`,
  `grunbaumConst_one`, `grunbaumConst_pos`, `grunbaumConst_lt_one`,
  `grunbaumConst_le_half`, `one_div_three_lt_inv_exp`,
  `one_div_three_lt_grunbaumConst`, `pow_three_halves_rpow_inv_le_two`,
  `rpow_sub_grunbaumConst_le`: Grünbaum constant $q_n$ and numerical inequalities.
- `integral_one_sub_div_pow`, `integral_one_sub_div_pow_right`,
  `integral_mul_one_sub_div_pow_right`: one-dimensional truncated-cone volume and
  first-moment formulas.
- `integral_mul_nonneg_of_sign_change`, `integral_abs_le_two_sqrt_mul_integral_mul`:
  first-moment positivity and $L^1$ upper bound for bounded zero-integral functions with a single
  sign change.
- `erratumStepFunc`, `erratumStepFunc_def`,
  `erratumStepFunc_of_mem_Ioc`, `erratumStepFunc_of_mem_Ioo`,
  `erratumStepFunc_of_notMem`, `integrable_erratumStepFunc`,
  `integrable_mul_erratumStepFunc`, `integral_erratumStepFunc`,
  `integral_mul_erratumStepFunc`, `integral_abs_erratumStepFunc`,
  `erratumStepFunc_nonpos_of_lt`, `erratumStepFunc_nonneg_of_gt`,
  `abs_erratumStepFunc_le_one`, `not_sign_change_sub_shift_erratumStepFunc`,
  `sign_change_add_shift`, `integral_mul_add_shift`: witness and translation repair
  for the sign-change threshold reduction.

## Source correspondence

`main.tex`:
- `\eqref{grunbaum}` (line 88): `grunbaumConst` and its bounds.
- Lemma `\ref{intxf}` (lines 148–165): `integral_mul_nonneg_of_sign_change` and
  `integral_abs_le_two_sqrt_mul_integral_mul`.
- Cone volume and centroid integrals (lines 251–252, 366–367, 518):
  `integral_one_sub_div_pow`, `integral_one_sub_div_pow_right`,
  `integral_mul_one_sub_div_pow_right`.
- Line 397 (`(n^{3/2})^{1/n} \le 2`): `pow_three_halves_rpow_inv_le_two`.
- Line 542 (mean-value bound for $t^{1/n} - q_n^{1/n}$): `rpow_sub_grunbaumConst_le`.

## Formalization Notes

* `main.tex`, Step 2 of Lemma `\ref{intxf}` (line 160):
  writes `f(x - w)` rather than `f(x + w)` when translating the sign-change threshold `w` to `0`.
  For `w = 1`, `erratumStepFunc` satisfies all hypotheses of the lemma with bound `M = 1`,
  yet `x ↦ erratumStepFunc (x - 1)` is negative at `x = 1 / 2 > 0`
  (`not_sign_change_sub_shift_erratumStepFunc`). Using `x ↦ f (x + w)` instead preserves the
  zero-threshold sign condition (`sign_change_add_shift`) and the first moment
  (`integral_mul_add_shift`).
-/

@[expose] public section

namespace Papers.arxiv_2410_12072

open Convex Set MeasureTheory

section GrunbaumConst

/-- Grünbaum's constant $q_n = (n / (n + 1))^n$. -/
noncomputable def grunbaumConst (n : ℕ) : ℝ :=
  ((n : ℝ) / ((n : ℝ) + 1)) ^ n

/-- Unfolding identity for `grunbaumConst`. -/
theorem grunbaumConst_def (n : ℕ) :
    grunbaumConst n = ((n : ℝ) / ((n : ℝ) + 1)) ^ n :=
  rfl

@[simp, grind =]
theorem grunbaumConst_zero : grunbaumConst 0 = 1 := by
  simp [grunbaumConst_def]

@[simp, grind =]
theorem grunbaumConst_one : grunbaumConst 1 = 2⁻¹ := by
  simp [grunbaumConst_def]
  norm_num

/-- Positivity of Grünbaum's constant `grunbaumConst n` for `n ≥ 1`. -/
theorem grunbaumConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < grunbaumConst n := by
  rw [grunbaumConst_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  positivity

/-- Strictly below `1` bound for `grunbaumConst n` when `n ≥ 1`. -/
theorem grunbaumConst_lt_one {n : ℕ} (hn : 1 ≤ n) : grunbaumConst n < 1 := by
  rw [grunbaumConst_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlt : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact pow_lt_one₀ (by positivity) hlt (by omega)

/-- Upper bound `grunbaumConst n ≤ 1 / 2` for `n ≥ 1` via Bernoulli's inequality. -/
theorem grunbaumConst_le_half {n : ℕ} (hn : 1 ≤ n) : grunbaumConst n ≤ 1 / 2 := by
  rw [grunbaumConst_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h0 : (-2 : ℝ) ≤ 1 / (n : ℝ) := by
    have hnn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith
  have hbern : (2 : ℝ) ≤ (1 + 1 / (n : ℝ)) ^ n := by
    have h := one_add_mul_le_pow h0 n
    have hmul : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
    linarith
  have hrew : ((n : ℝ) / ((n : ℝ) + 1)) ^ n = ((1 + 1 / (n : ℝ)) ^ n)⁻¹ := by
    calc ((n : ℝ) / ((n : ℝ) + 1)) ^ n
        = (((n : ℝ) + 1) / (n : ℝ))⁻¹ ^ n := by rw [inv_div]
      _ = (1 + 1 / (n : ℝ))⁻¹ ^ n := by rw [add_div, div_self hn_pos.ne']
      _ = ((1 + 1 / (n : ℝ)) ^ n)⁻¹ := inv_pow _ _
  rw [hrew]
  simpa [one_div] using inv_anti₀ (by norm_num) hbern

/-- Numerical lower bound `1 / 3 < (Real.exp 1)⁻¹`. -/
theorem one_div_three_lt_inv_exp : (1 : ℝ) / 3 < (Real.exp 1)⁻¹ := by
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [one_div]
  exact inv_strictAnti₀ (Real.exp_pos 1) hexp

/-- Dimension-free lower bound `1 / 3 < grunbaumConst n` for all `n ≥ 1`. -/
theorem one_div_three_lt_grunbaumConst {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / 3 < grunbaumConst n := by
  rw [grunbaumConst_def]
  exact one_div_three_lt_inv_exp.trans (inv_exp_lt_pow_div_add_one hn)

private lemma nat_cube_le_four_pow (n : ℕ) : n ^ 3 ≤ 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases lt_or_ge k 3 with hk3 | hk3
    · interval_cases k <;> norm_num
    · have hk2 : 9 ≤ k ^ 2 := by nlinarith
      have h1 : 3 * k ^ 2 ≤ k ^ 3 := by nlinarith
      have h2 : 3 * k + 1 ≤ k ^ 3 := by nlinarith
      calc (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + (3 * k + 1) := by ring
        _ ≤ 4 * k ^ 3 := by linarith
        _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (k + 1) := by ring

/-- Exponent bound `(n ^ (3 / 2 : ℝ)) ^ (1 / (n : ℝ)) ≤ 2` for `n ≥ 1`. -/
theorem pow_three_halves_rpow_inv_le_two {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / (n : ℝ)) ≤ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2n_ne : 2 * n ≠ 0 := by omega
  have hpow_le : (((n : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / (n : ℝ))) ^ (2 * n) ≤ (2 : ℝ) ^ (2 * n) := by
    rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    have hexp : (3 / 2 : ℝ) * (1 / (n : ℝ)) * ((2 * n : ℕ) : ℝ) = (3 : ℕ) := by
      push_cast
      field_simp [hn_pos.ne']
    rw [hexp, Real.rpow_natCast, show (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n by rw [pow_mul]; norm_num]
    exact_mod_cast nat_cube_le_four_pow n
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) h2n_ne).mp hpow_le

/-- Mean-value bound on `[grunbaumConst n, 1]` for `n ≥ 2`:
`t ^ (1 / (n : ℝ)) - (grunbaumConst n) ^ (1 / (n : ℝ)) ≤ 3 * (t - grunbaumConst n)`. -/
theorem rpow_sub_grunbaumConst_le {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (hqt : grunbaumConst n ≤ t) (ht1 : t ≤ 1) :
    t ^ (1 / (n : ℝ)) - (grunbaumConst n) ^ (1 / (n : ℝ)) ≤ 3 * (t - grunbaumConst n) := by
  rcases eq_or_lt_of_le hqt with rfl | hlt
  · simp
  · have hq_pos : 0 < grunbaumConst n := grunbaumConst_pos (by omega)
    have hq_gt : (1 : ℝ) / 3 < grunbaumConst n := one_div_three_lt_grunbaumConst (by omega)
    let f : ℝ → ℝ := fun x ↦ x ^ (1 / (n : ℝ))
    let f' : ℝ → ℝ := fun x ↦ (1 / (n : ℝ)) * x ^ (1 / (n : ℝ) - 1)
    have hcont : ContinuousOn f (Icc (grunbaumConst n) t) := by
      refine continuousOn_id.rpow_const fun x hx ↦ Or.inl ?_
      exact (lt_of_lt_of_le hq_pos hx.1).ne'
    have hderiv : ∀ x ∈ Ioo (grunbaumConst n) t, HasDerivAt f (f' x) x := fun x hx ↦
      Real.hasDerivAt_rpow_const (Or.inl (lt_trans hq_pos hx.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have hξ_gt : (1 : ℝ) / 3 < ξ := lt_trans hq_gt hξ.1
    have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp_neg : 1 / (n : ℝ) - 1 ≤ 0 := by
      have : 1 / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    have hexp_ge : (-1 : ℝ) ≤ 1 / (n : ℝ) - 1 := by
      have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      linarith
    have hξ_pow_le : ξ ^ (1 / (n : ℝ) - 1) ≤ (1 / 3 : ℝ) ^ (1 / (n : ℝ) - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hξ_gt.le hexp_neg
    have hthird_le : (1 / 3 : ℝ) ^ (1 / (n : ℝ) - 1) ≤ (1 / 3 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_ge
    have hthird_val : (1 / 3 : ℝ) ^ (-1 : ℝ) = 3 := by norm_num
    have hinv_le : 1 / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hf'_le : f' ξ ≤ 3 := by
      dsimp only [f']
      have h1 : ξ ^ (1 / (n : ℝ) - 1) ≤ 3 := hξ_pow_le.trans (hthird_le.trans_eq hthird_val)
      have h2 : 0 ≤ ξ ^ (1 / (n : ℝ) - 1) := Real.rpow_nonneg (by linarith) _
      nlinarith
    have hsub_pos : 0 < t - grunbaumConst n := sub_pos.mpr hlt
    have hdiff : t ^ (1 / (n : ℝ)) - (grunbaumConst n) ^ (1 / (n : ℝ)) =
        f' ξ * (t - grunbaumConst n) := by
      dsimp only [f] at hslope
      rw [hslope]
      field_simp [hsub_pos.ne']
    rw [hdiff]
    nlinarith

end GrunbaumConst

section TruncatedConeIntegrals

/-- Closed-form integral of `(c * (1 - t / r)) ^ k` over `[u, v]` for `0 < r` and `u ≤ v`. -/
theorem integral_one_sub_div_pow {k : ℕ} {c r u v : ℝ} (hr : 0 < r) (huv : u ≤ v) :
    ∫ t in Icc u v, (c * (1 - t / r)) ^ k =
      c ^ k * r / ((k : ℝ) + 1) * ((1 - u / r) ^ (k + 1) - (1 - v / r) ^ (k + 1)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv]
  let F : ℝ → ℝ := fun t ↦ -(c ^ k * r / ((k : ℝ) + 1)) * (1 - t / r) ^ (k + 1)
  have hderiv : ∀ t ∈ uIcc u v, HasDerivAt F ((c * (1 - t / r)) ^ k) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s / r) (-(1 / r)) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ s / r) (1 / r) t := (hasDerivAt_id t).div_const r
      convert (hasDerivAt_const t (1 : ℝ)).sub ha using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s / r) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (1 - t / r) ^ k * (-(1 / r))) t := by
      convert h1.pow (k + 1) using 1
      simp
    have h3 := h2.const_mul (-(c ^ k * r / ((k : ℝ) + 1)))
    convert h3 using 1
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [mul_pow]
    field_simp [hr.ne', hk1]
  have hcont : Continuous (fun t : ℝ ↦ (c * (1 - t / r)) ^ k) :=
    (continuous_const.mul (continuous_const.sub (continuous_id.div_const r))).pow k
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)]
  simp only [F]
  ring

/-- Right-endpoint specialization `v = r` of `integral_one_sub_div_pow`. -/
theorem integral_one_sub_div_pow_right {k : ℕ} {c r u : ℝ} (hr : 0 < r) (hur : u ≤ r) :
    ∫ t in Icc u r, (c * (1 - t / r)) ^ k =
      c ^ k * r / ((k : ℝ) + 1) * (1 - u / r) ^ (k + 1) := by
  rw [integral_one_sub_div_pow hr hur, div_self hr.ne', sub_self,
    zero_pow (Nat.succ_ne_zero k), sub_zero]

/-- Closed-form first-moment integral of `t * (c * (1 - t / r)) ^ k` over `[u, r]` for
`0 < r` and `u ≤ r`, giving cone volume times centroid coordinate `u + (r - u) / (k + 2)`. -/
theorem integral_mul_one_sub_div_pow_right {k : ℕ} {c r u : ℝ} (hr : 0 < r) (hur : u ≤ r) :
    ∫ t in Icc u r, t * (c * (1 - t / r)) ^ k =
      (c ^ k * r / ((k : ℝ) + 1) * (1 - u / r) ^ (k + 1)) * (u + (r - u) / ((k : ℝ) + 2)) := by
  have hcont1 : Continuous (fun t : ℝ ↦ (c * (1 - t / r)) ^ k) :=
    (continuous_const.mul (continuous_const.sub (continuous_id.div_const r))).pow k
  have hcont2 : Continuous (fun t : ℝ ↦ (1 - t / r) ^ (k + 1)) :=
    (continuous_const.sub (continuous_id.div_const r)).pow (k + 1)
  have heq : ∀ t : ℝ, t * (c * (1 - t / r)) ^ k =
      r * (c * (1 - t / r)) ^ k - c ^ k * r * (1 - t / r) ^ (k + 1) := fun t ↦ by
    have htr : t = r - r * (1 - t / r) := by
      field_simp [hr.ne']
      ring
    rw [mul_pow, pow_succ]
    nth_rw 1 [htr]
    ring
  simp_rw [heq]
  rw [integral_sub (hcont1.const_mul r).continuousOn.integrableOn_Icc
        (hcont2.const_mul (c ^ k * r)).continuousOn.integrableOn_Icc,
      integral_const_mul, integral_const_mul, integral_one_sub_div_pow_right hr hur]
  have h2 : ∫ t in Icc u r, (1 - t / r) ^ (k + 1) =
      r / ((k : ℝ) + 2) * (1 - u / r) ^ (k + 2) := by
    have h := integral_one_sub_div_pow_right (k := k + 1) (c := (1 : ℝ)) hr hur
    simpa [one_mul, one_pow, Nat.cast_add, Nat.cast_one, add_assoc,
      (by norm_num : (1 : ℝ) + 1 = 2)] using h
  rw [h2, pow_succ]
  set P : ℝ := (1 - u / r) ^ (k + 1)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have halg : r * (1 / ((k : ℝ) + 1) - (1 - u / r) / ((k : ℝ) + 2)) =
      (1 / ((k : ℝ) + 1)) * (u + (r - u) / ((k : ℝ) + 2)) := by
    field_simp [hr.ne', hk1, hk2]
    ring
  calc r * (c ^ k * r / ((k : ℝ) + 1) * P) - c ^ k * r * (r / ((k : ℝ) + 2) * (P * (1 - u / r)))
      = c ^ k * r * P * (r * (1 / ((k : ℝ) + 1) - (1 - u / r) / ((k : ℝ) + 2))) := by ring
    _ = c ^ k * r * P * ((1 / ((k : ℝ) + 1)) * (u + (r - u) / ((k : ℝ) + 2))) := by rw [halg]
    _ = (c ^ k * r / ((k : ℝ) + 1) * P) * (u + (r - u) / ((k : ℝ) + 2)) := by ring

end TruncatedConeIntegrals

section SignChangeInequalities

/-- First-moment nonnegativity for a zero-integral function changing sign from nonpositive to
nonnegative at `w`. -/
theorem integral_mul_nonneg_of_sign_change {f : ℝ → ℝ} {w : ℝ}
    (hf : Integrable f) (hxf : Integrable (fun x ↦ x * f x)) (hint : ∫ x, f x = 0)
    (hneg : ∀ x < w, f x ≤ 0) (hpos : ∀ x > w, 0 ≤ f x) :
    0 ≤ ∫ x, x * f x := by
  have hnn : (0 : ℝ → ℝ) ≤ fun x ↦ (x - w) * f x := fun x ↦ by
    rcases lt_trichotomy x w with hlt | rfl | hgt
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (hneg x hlt)
    · simp
    · exact mul_nonneg (sub_nonneg.mpr hgt.le) (hpos x hgt)
  have hrew : (fun x ↦ (x - w) * f x) = fun x ↦ x * f x - w * f x :=
    funext fun x ↦ by ring
  have hge : 0 ≤ ∫ x, (x - w) * f x := integral_nonneg hnn
  rw [hrew, integral_sub hxf (hf.const_mul w), integral_const_mul, hint, mul_zero, sub_zero] at hge
  exact hge

private lemma step_one_halfline_moment {ψ : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hψ_int : IntegrableOn ψ (Ici (0 : ℝ)))
    (hxψ_int : IntegrableOn (fun x ↦ x * ψ x) (Ici (0 : ℝ)))
    (hψ_nn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ ψ x) (hψ_le : ∀ x ∈ Ici (0 : ℝ), ψ x ≤ M) :
    (∫ x in Ici (0 : ℝ), ψ x) ^ 2 / (2 * M) ≤ ∫ x in Ici (0 : ℝ), x * ψ x := by
  set I : ℝ := ∫ x in Ici (0 : ℝ), ψ x
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Ici hψ_nn
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · rw [← hI0, sq, zero_mul, zero_div]
    exact setIntegral_nonneg measurableSet_Ici fun x hx ↦ mul_nonneg hx (hψ_nn x hx)
  · have hIM_pos : 0 < I / M := div_pos hI_pos hM
    let φ : ℝ → ℝ := (Icc (0 : ℝ) (I / M)).indicator (fun _ ↦ M)
    have hφ_int : IntegrableOn φ (Ici (0 : ℝ)) :=
      ((integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (C := M) (hs := isCompact_Icc.measure_lt_top.ne))).integrableOn
    have hxφ_int : IntegrableOn (fun x ↦ x * φ x) (Ici (0 : ℝ)) := by
      have heq : (fun x ↦ x * φ x) = (Icc (0 : ℝ) (I / M)).indicator (fun x ↦ x * M) := by
        ext x
        by_cases hx : x ∈ Icc (0 : ℝ) (I / M) <;> simp [φ, hx]
      rw [heq]
      exact ((integrable_indicator_iff measurableSet_Icc).mpr
        ((continuous_id.mul continuous_const).continuousOn.integrableOn_Icc)).integrableOn
    have hφ_eval : ∫ x in Ici (0 : ℝ), φ x = I := by
      have hind : (Ici (0 : ℝ)).indicator φ = (Icc (0 : ℝ) (I / M)).indicator (fun _ ↦ M) := by
        ext x
        by_cases hx : x ∈ Icc (0 : ℝ) (I / M)
        · simp [φ, hx, hx.1]
        · simp [φ, hx]
      rw [← integral_indicator measurableSet_Ici, hind, integral_indicator measurableSet_Icc,
        setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hIM_pos.le, sub_zero]
      field_simp [hM.ne']
    have hxφ_eval : ∫ x in Ici (0 : ℝ), x * φ x = I ^ 2 / (2 * M) := by
      have h_id : ∫ x in Icc (0 : ℝ) (I / M), x * M = I ^ 2 / (2 * M) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hIM_pos.le,
          intervalIntegral.integral_mul_const, integral_id]
        field_simp [hM.ne']
        ring
      have hind' : (Ici (0 : ℝ)).indicator (fun x ↦ x * φ x) =
          (Icc (0 : ℝ) (I / M)).indicator (fun x ↦ x * M) := by
        ext x
        by_cases hx : x ∈ Icc (0 : ℝ) (I / M)
        · simp [φ, hx, hx.1]
        · simp [φ, hx]
      rw [← integral_indicator measurableSet_Ici, hind', integral_indicator measurableSet_Icc, h_id]
    have hnn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ (x - I / M) * (ψ x - φ x) := fun x hx ↦ by
      by_cases hle : x ≤ I / M
      · have hmem : x ∈ Icc (0 : ℝ) (I / M) := ⟨hx, hle⟩
        have hφx : φ x = M := indicator_of_mem hmem _
        rw [hφx]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (hψ_le x hx))
      · push Not at hle
        have hnot : x ∉ Icc (0 : ℝ) (I / M) := fun hm ↦ (not_le_of_gt hle) hm.2
        have hφx : φ x = 0 := indicator_of_notMem hnot _
        rw [hφx, sub_zero]
        exact mul_nonneg (sub_nonneg.mpr hle.le) (hψ_nn x hx)
    have hge : 0 ≤ ∫ x in Ici (0 : ℝ), (x - I / M) * (ψ x - φ x) :=
      setIntegral_nonneg measurableSet_Ici hnn
    have hlin : ∫ x in Ici (0 : ℝ), (x - I / M) * (ψ x - φ x) =
        ((∫ x in Ici (0 : ℝ), x * ψ x) - ∫ x in Ici (0 : ℝ), x * φ x) -
          (I / M) * ((∫ x in Ici (0 : ℝ), ψ x) - ∫ x in Ici (0 : ℝ), φ x) := by
      have hrew : (fun x ↦ (x - I / M) * (ψ x - φ x)) =
          fun x ↦ (x * ψ x - x * φ x) - (I / M) * (ψ x - φ x) :=
        funext fun x ↦ by ring
      have h1 : IntegrableOn (fun x ↦ x * ψ x - x * φ x) (Ici (0 : ℝ)) := hxψ_int.sub hxφ_int
      have h2 : IntegrableOn (fun x ↦ (I / M) * (ψ x - φ x)) (Ici (0 : ℝ)) :=
        (hψ_int.sub hφ_int).const_mul (I / M)
      rw [hrew, integral_sub h1 h2, integral_sub hxψ_int hxφ_int, integral_const_mul,
        integral_sub hψ_int hφ_int]
    rw [hlin, hφ_eval, hxφ_eval, sub_self, mul_zero, sub_zero] at hge
    linarith

/-- Translating a function by `+w` maps the sign-change threshold `w` to `0`. -/
theorem sign_change_add_shift {f : ℝ → ℝ} {w : ℝ}
    (hneg : ∀ x < w, f x ≤ 0) (hpos : ∀ x > w, 0 ≤ f x) :
    (∀ x < 0, f (x + w) ≤ 0) ∧ (∀ x > 0, 0 ≤ f (x + w)) :=
  ⟨fun x hx ↦ hneg (x + w) (by linarith), fun x hx ↦ hpos (x + w) (by linarith)⟩

/-- Translating a zero-integral function by `+w` leaves its first moment unchanged. -/
theorem integral_mul_add_shift {f : ℝ → ℝ} (w : ℝ) (hf : Integrable f)
    (hxf : Integrable (fun x ↦ x * f x)) (hint : ∫ x, f x = 0) :
    ∫ x, x * f (x + w) = ∫ x, x * f x := by
  have hrew : (fun x ↦ x * f (x + w)) = fun x ↦ (x + w) * f (x + w) - w * f (x + w) :=
    funext fun x ↦ by ring
  have h1 : Integrable (fun x ↦ (x + w) * f (x + w)) := hxf.comp_add_right w
  have h2 : Integrable (fun x ↦ w * f (x + w)) := (hf.comp_add_right w).const_mul w
  rw [hrew, integral_sub h1 h2, integral_const_mul,
    integral_add_right_eq_self (fun y ↦ y * f y) w,
    integral_add_right_eq_self f w, hint, mul_zero, sub_zero]

private lemma integrable_mul_add_shift {f : ℝ → ℝ} (w : ℝ) (hf : Integrable f)
    (hxf : Integrable (fun x ↦ x * f x)) :
    Integrable (fun x ↦ x * f (x + w)) := by
  have hrew : (fun x ↦ x * f (x + w)) = fun x ↦ (x + w) * f (x + w) - w * f (x + w) :=
    funext fun x ↦ by ring
  rw [hrew]
  exact (hxf.comp_add_right w).sub ((hf.comp_add_right w).const_mul w)

private lemma integral_eq_add_Iio_Ioi {h : ℝ → ℝ} (hh : Integrable h) :
    ∫ x, h x = (∫ x in Iio (0 : ℝ), h x) + ∫ x in Ioi (0 : ℝ), h x := by
  have hae_ne : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
    ← integral_add (hh.indicator measurableSet_Iio) (hh.indicator measurableSet_Ioi)]
  refine integral_congr_ae (hae_ne.mono fun x hx ↦ ?_)
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · simp [hlt, not_lt.mpr hlt.le]
  · simp [hgt, not_lt.mpr hgt.le]

private lemma integral_abs_le_two_sqrt_mul_integral_mul_zero {g : ℝ → ℝ}
    (hg : Integrable g) (hxg : Integrable (fun x ↦ x * g x)) (hint : ∫ x, g x = 0)
    (hneg : ∀ x < 0, g x ≤ 0) (hpos : ∀ x > 0, 0 ≤ g x)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ x, |g x| ≤ M) :
    ∫ x, |g x| ≤ 2 * Real.sqrt (M * ∫ x, x * g x) := by
  let ψ₁ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator g
  let ψ₂ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun x ↦ -g (-x))
  have hneg_emb : MeasurableEmbedding (fun x : ℝ ↦ -x) :=
    (Homeomorph.neg ℝ).measurableEmbedding
  have hneg_mp : MeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
    ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
  have hg_neg_int : Integrable (fun x ↦ -g (-x)) :=
    ((hneg_mp.integrable_comp_emb hneg_emb).mpr hg).neg
  have hxg_neg_int : Integrable (fun x ↦ x * (-g (-x))) := by
    have heq : (fun x ↦ x * (-g (-x))) = fun x ↦ (-x) * g (-x) := funext fun x ↦ by ring
    rw [heq]
    exact (hneg_mp.integrable_comp_emb hneg_emb).mpr hxg
  have hψ₁_int : Integrable ψ₁ := hg.indicator measurableSet_Ioi
  have hψ₂_int : Integrable ψ₂ := hg_neg_int.indicator measurableSet_Ioi
  have hxψ₁_int : Integrable (fun x ↦ x * ψ₁ x) := by
    have heq : (fun x ↦ x * ψ₁ x) = (Ioi (0 : ℝ)).indicator (fun x ↦ x * g x) := by
      ext x; by_cases hx : 0 < x <;> simp [ψ₁, hx]
    rw [heq]
    exact hxg.indicator measurableSet_Ioi
  have hxψ₂_int : Integrable (fun x ↦ x * ψ₂ x) := by
    have heq : (fun x ↦ x * ψ₂ x) = (Ioi (0 : ℝ)).indicator (fun x ↦ x * (-g (-x))) := by
      ext x; by_cases hx : 0 < x <;> simp [ψ₂, hx]
    rw [heq]
    exact hxg_neg_int.indicator measurableSet_Ioi
  have hψ₁_nn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ ψ₁ x := fun x _ ↦ by
    by_cases hx : 0 < x
    · simp [ψ₁, hx, hpos x hx]
    · simp [ψ₁, hx]
  have hψ₂_nn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ ψ₂ x := fun x _ ↦ by
    by_cases hx : 0 < x
    · rw [show ψ₂ x = -g (-x) by simp [ψ₂, hx], neg_nonneg]
      exact hneg (-x) (by linarith)
    · simp [ψ₂, hx]
  have hψ₁_le : ∀ x ∈ Ici (0 : ℝ), ψ₁ x ≤ M := fun x _ ↦ by
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp only [ψ₁, indicator_of_mem hx]
      exact (le_abs_self (g x)).trans (hM x)
    · simp only [ψ₁, indicator_of_notMem hx]
      exact hM_pos.le
  have hψ₂_le : ∀ x ∈ Ici (0 : ℝ), ψ₂ x ≤ M := fun x _ ↦ by
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp only [ψ₂, indicator_of_mem hx]
      exact (neg_le_abs (g (-x))).trans (hM (-x))
    · simp only [ψ₂, indicator_of_notMem hx]
      exact hM_pos.le
  have hstep1 := step_one_halfline_moment hM_pos hψ₁_int.integrableOn hxψ₁_int.integrableOn
    hψ₁_nn hψ₁_le
  have hstep2 := step_one_halfline_moment hM_pos hψ₂_int.integrableOn hxψ₂_int.integrableOn
    hψ₂_nn hψ₂_le
  have hg_split : ∫ x, g x = (∫ x in Iio (0 : ℝ), g x) + ∫ x in Ioi (0 : ℝ), g x :=
    integral_eq_add_Iio_Ioi hg
  have hψ₁_Ioi : ∫ x in Ici (0 : ℝ), ψ₁ x = ∫ x in Ioi (0 : ℝ), g x := by
    rw [integral_Ici_eq_integral_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    simp [ψ₁, hx]
  have hψ₂_Iio : ∫ x in Ici (0 : ℝ), ψ₂ x = -(∫ x in Iio (0 : ℝ), g x) := by
    rw [integral_Ici_eq_integral_Ioi]
    have h1 : ∫ x in Ioi (0 : ℝ), ψ₂ x = ∫ x in Ioi (0 : ℝ), -g (-x) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp [ψ₂, hx]
    rw [h1, integral_neg, integral_comp_neg_Ioi, neg_zero, integral_Iic_eq_integral_Iio]
  have hI_eq : ∫ x in Ici (0 : ℝ), ψ₂ x = ∫ x in Ici (0 : ℝ), ψ₁ x := by
    linarith [hint, hg_split, hψ₁_Ioi, hψ₂_Iio]
  have habs_split : ∫ x, |g x| = (∫ x in Iio (0 : ℝ), |g x|) + ∫ x in Ioi (0 : ℝ), |g x| :=
    integral_eq_add_Iio_Ioi hg.abs
  have habs_Ioi : ∫ x in Ioi (0 : ℝ), |g x| = ∫ x in Ici (0 : ℝ), ψ₁ x := by
    rw [hψ₁_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ abs_of_nonneg (hpos x hx)
  have habs_Iio : ∫ x in Iio (0 : ℝ), |g x| = ∫ x in Ici (0 : ℝ), ψ₂ x := by
    rw [hψ₂_Iio, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Iio fun x hx ↦ abs_of_nonpos (hneg x hx)
  have habs_eq : ∫ x, |g x| = 2 * ∫ x in Ici (0 : ℝ), ψ₁ x := by linarith
  have hmom_split : ∫ x, x * g x =
      (∫ x in Iio (0 : ℝ), x * g x) + ∫ x in Ioi (0 : ℝ), x * g x :=
    integral_eq_add_Iio_Ioi hxg
  have hmom₁ : ∫ x in Ici (0 : ℝ), x * ψ₁ x = ∫ x in Ioi (0 : ℝ), x * g x := by
    rw [integral_Ici_eq_integral_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp [ψ₁, hx]
  have hmom₂ : ∫ x in Ici (0 : ℝ), x * ψ₂ x = ∫ x in Iio (0 : ℝ), x * g x := by
    rw [integral_Ici_eq_integral_Ioi]
    have h1 : ∫ x in Ioi (0 : ℝ), x * ψ₂ x = ∫ x in Ioi (0 : ℝ), (-x) * g (-x) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp [ψ₂, hx]
    rw [h1, integral_comp_neg_Ioi (0 : ℝ) (fun y ↦ y * g y), neg_zero, integral_Iic_eq_integral_Iio]
  have hmom_eq : ∫ x, x * g x =
      (∫ x in Ici (0 : ℝ), x * ψ₁ x) + ∫ x in Ici (0 : ℝ), x * ψ₂ x := by linarith
  set J : ℝ := ∫ x in Ici (0 : ℝ), ψ₁ x
  have hJ_nn : 0 ≤ J := setIntegral_nonneg measurableSet_Ici hψ₁_nn
  rw [hI_eq] at hstep2
  have hJ_sq : J ^ 2 / M ≤ ∫ x, x * g x := by
    have hsum : J ^ 2 / M = J ^ 2 / (2 * M) + J ^ 2 / (2 * M) := by ring
    linarith
  have hsq : (2 * J) ^ 2 ≤ 4 * (M * ∫ x, x * g x) := by
    have h1 : J ^ 2 ≤ (∫ x, x * g x) * M := (div_le_iff₀ hM_pos).mp hJ_sq
    linarith
  have hsqrt : 2 * J ≤ Real.sqrt (4 * (M * ∫ x, x * g x)) :=
    Real.le_sqrt_of_sq_le hsq
  have h4 : Real.sqrt (4 * (M * ∫ x, x * g x)) = 2 * Real.sqrt (M * ∫ x, x * g x) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  linarith

/-- $L^1$ upper bound for a bounded zero-integral function with a single sign change at `w`:
`∫ x, |f x| ≤ 2 * Real.sqrt (M * ∫ x, x * f x)`. -/
theorem integral_abs_le_two_sqrt_mul_integral_mul {f : ℝ → ℝ} {w : ℝ}
    (hf : Integrable f) (hxf : Integrable (fun x ↦ x * f x)) (hint : ∫ x, f x = 0)
    (hneg : ∀ x < w, f x ≤ 0) (hpos : ∀ x > w, 0 ≤ f x)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    ∫ x, |f x| ≤ 2 * Real.sqrt (M * ∫ x, x * f x) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  rcases eq_or_lt_of_le hM_nn with rfl | hM_pos
  · have hf0 : ∀ x, |f x| = 0 := fun x ↦ le_antisymm (hM x) (abs_nonneg _)
    simp [hf0]
  · let g : ℝ → ℝ := fun x ↦ f (x + w)
    have hg : Integrable g := hf.comp_add_right w
    have hxg : Integrable (fun x ↦ x * g x) := integrable_mul_add_shift w hf hxf
    have hg_int : ∫ x, g x = 0 := by rw [integral_add_right_eq_self f w, hint]
    obtain ⟨hneg0, hpos0⟩ := sign_change_add_shift hneg hpos
    have hmain := integral_abs_le_two_sqrt_mul_integral_mul_zero hg hxg hg_int hneg0 hpos0 hM_pos
      fun x ↦ hM (x + w)
    have habs_shift : ∫ x, |g x| = ∫ x, |f x| := integral_add_right_eq_self (fun y ↦ |f y|) w
    have hmom_shift : ∫ x, x * g x = ∫ x, x * f x := integral_mul_add_shift w hf hxf hint
    rwa [habs_shift, hmom_shift] at hmain

end SignChangeInequalities

section ErratumWitness

/-- Step-function witness `Ioc 1 3 - Ioo (-1) 1` satisfying the hypotheses of the sign-change
lemma at threshold `w = 1` with bound `M = 1`, illustrating why translating by `x - 1` fails
while translating by `x + 1` succeeds. -/
noncomputable def erratumStepFunc (x : ℝ) : ℝ :=
  (Ioc (1 : ℝ) 3).indicator (fun _ ↦ 1) x - (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ 1) x

/-- Unfolding identity for `erratumStepFunc`. -/
theorem erratumStepFunc_def (x : ℝ) :
    erratumStepFunc x =
      (Ioc (1 : ℝ) 3).indicator (fun _ ↦ 1) x - (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ 1) x :=
  rfl

@[simp, grind =]
theorem erratumStepFunc_of_mem_Ioc {x : ℝ} (hx : x ∈ Ioc (1 : ℝ) 3) :
    erratumStepFunc x = 1 := by
  have hnot : x ∉ Ioo (-1 : ℝ) 1 := fun h ↦ (not_lt_of_ge hx.1.le) h.2
  simp [erratumStepFunc_def, hx, hnot]

@[simp, grind =]
theorem erratumStepFunc_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    erratumStepFunc x = -1 := by
  have hnot : x ∉ Ioc (1 : ℝ) 3 := fun h ↦ (not_lt_of_ge h.1.le) hx.2
  simp [erratumStepFunc_def, hx, hnot]

@[simp, grind =]
theorem erratumStepFunc_of_notMem {x : ℝ} (h1 : x ∉ Ioc (1 : ℝ) 3)
    (h2 : x ∉ Ioo (-1 : ℝ) 1) : erratumStepFunc x = 0 := by
  simp [erratumStepFunc_def, h1, h2]

/-- Integrability of `erratumStepFunc` on `ℝ`. -/
theorem integrable_erratumStepFunc : Integrable erratumStepFunc := by
  have h1 : Integrable ((Ioc (1 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
  have h2 : Integrable ((Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne))
  have heq : erratumStepFunc =
      (Ioc (1 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ)) - (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) :=
    funext erratumStepFunc_def
  rw [heq]
  exact h1.sub h2

/-- Integrability of `x ↦ x * erratumStepFunc x` on `ℝ`. -/
theorem integrable_mul_erratumStepFunc : Integrable (fun x ↦ x * erratumStepFunc x) := by
  have heq : (fun x ↦ x * erratumStepFunc x) =
      (Ioc (1 : ℝ) 3).indicator (fun x ↦ x) - (Ioo (-1 : ℝ) 1).indicator (fun x ↦ x) := by
    ext x
    by_cases h1 : x ∈ Ioc (1 : ℝ) 3
    · have h2 : x ∉ Ioo (-1 : ℝ) 1 := fun h ↦ (not_lt_of_ge h1.1.le) h.2
      simp [h1, h2]
    · by_cases h2 : x ∈ Ioo (-1 : ℝ) 1
      · simp [h1, h2]
      · simp [h1, h2]
  rw [heq]
  have hint1 : Integrable ((Ioc (1 : ℝ) 3).indicator (fun x : ℝ ↦ x)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hint2 : Integrable ((Ioo (-1 : ℝ) 1).indicator (fun x : ℝ ↦ x)) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (continuous_id.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  exact hint1.sub hint2

/-- Zero total integral `∫ x, erratumStepFunc x = 0`. -/
theorem integral_erratumStepFunc : ∫ x, erratumStepFunc x = 0 := by
  have h1 : Integrable ((Ioc (1 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
  have h2 : Integrable ((Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne))
  have heq : erratumStepFunc = fun x ↦
      (Ioc (1 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ)) x -
        (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x :=
    funext erratumStepFunc_def
  rw [heq, integral_sub h1 h2, integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioo, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    Real.volume_real_Ioc_of_le (by norm_num), Real.volume_real_Ioo_of_le (by norm_num)]
  norm_num

/-- First moment `∫ x, x * erratumStepFunc x = 4`. -/
theorem integral_mul_erratumStepFunc : ∫ x, x * erratumStepFunc x = 4 := by
  have heq : (fun x ↦ x * erratumStepFunc x) = fun x ↦
      (Ioc (1 : ℝ) 3).indicator (fun x ↦ x) x - (Ioo (-1 : ℝ) 1).indicator (fun x ↦ x) x := by
    ext x
    by_cases h1 : x ∈ Ioc (1 : ℝ) 3
    · have h2 : x ∉ Ioo (-1 : ℝ) 1 := fun h ↦ (not_lt_of_ge h1.1.le) h.2
      simp [h1, h2]
    · by_cases h2 : x ∈ Ioo (-1 : ℝ) 1
      · simp [h1, h2]
      · simp [h1, h2]
  have hint1 : Integrable ((Ioc (1 : ℝ) 3).indicator (fun x : ℝ ↦ x)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hint2 : Integrable ((Ioo (-1 : ℝ) 1).indicator (fun x : ℝ ↦ x)) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (continuous_id.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  rw [heq, integral_sub hint1 hint2, integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id, integral_id]
  norm_num

/-- Total $L^1$ norm `∫ x, |erratumStepFunc x| = 4`, attaining equality in
`integral_abs_le_two_sqrt_mul_integral_mul`. -/
theorem integral_abs_erratumStepFunc : ∫ x, |erratumStepFunc x| = 4 := by
  have heq : (fun x ↦ |erratumStepFunc x|) = fun x ↦
      (Ioc (1 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ)) x +
        (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x
    by_cases h1 : x ∈ Ioc (1 : ℝ) 3
    · have h2 : x ∉ Ioo (-1 : ℝ) 1 := fun h ↦ (not_lt_of_ge h1.1.le) h.2
      simp [h1, h2]
    · by_cases h2 : x ∈ Ioo (-1 : ℝ) 1
      · simp [h1, h2]
      · simp [h1, h2]
  have hint1 : Integrable ((Ioc (1 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
  have hint2 : Integrable ((Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne))
  rw [heq, integral_add hint1 hint2, integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioo, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    Real.volume_real_Ioc_of_le (by norm_num), Real.volume_real_Ioo_of_le (by norm_num)]
  norm_num

/-- `erratumStepFunc x ≤ 0` for all `x < 1`. -/
theorem erratumStepFunc_nonpos_of_lt {x : ℝ} (hx : x < 1) : erratumStepFunc x ≤ 0 := by
  have hnot : x ∉ Ioc (1 : ℝ) 3 := fun h ↦ (not_le_of_gt hx) h.1.le
  by_cases hmem : x ∈ Ioo (-1 : ℝ) 1
  · simp [hmem]
  · simp [hnot, hmem]

/-- `0 ≤ erratumStepFunc x` for all `1 < x`. -/
theorem erratumStepFunc_nonneg_of_gt {x : ℝ} (hx : 1 < x) : 0 ≤ erratumStepFunc x := by
  have hnot : x ∉ Ioo (-1 : ℝ) 1 := fun h ↦ (not_le_of_gt hx) h.2.le
  by_cases hmem : x ∈ Ioc (1 : ℝ) 3
  · simp [hmem]
  · simp [hmem, hnot]

/-- Uniform bound `|erratumStepFunc x| ≤ 1` for all `x : ℝ`. -/
theorem abs_erratumStepFunc_le_one (x : ℝ) : |erratumStepFunc x| ≤ 1 := by
  by_cases h1 : x ∈ Ioc (1 : ℝ) 3
  · simp [h1]
  · by_cases h2 : x ∈ Ioo (-1 : ℝ) 1
    · simp [h2]
    · simp [h1, h2]

/-- Counterexample showing that shifting `erratumStepFunc` by `x - 1` breaks the `x > 0`
nonnegativity condition (at `x = 1 / 2`, `erratumStepFunc (1 / 2 - 1) = -1 < 0`). -/
theorem not_sign_change_sub_shift_erratumStepFunc :
    ¬ (∀ x > (0 : ℝ), 0 ≤ erratumStepFunc (x - 1)) := by
  intro h
  have hval := h (1 / 2) (by norm_num)
  have hmem : (1 / 2 : ℝ) - 1 ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  rw [erratumStepFunc_of_mem_Ioo hmem] at hval
  norm_num at hval

end ErratumWitness

end Papers.arxiv_2410_12072
