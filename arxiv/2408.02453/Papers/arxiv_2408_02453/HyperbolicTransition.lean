module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Melentijević, "Best constants in
   reverse Riesz-type inequalities for analytic and co-analytic projections", arXiv:2408.02453,
   https://arxiv.org/abs/2408.02453, DOI: https://doi.org/10.1016/j.jmaa.2025.129336. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Hyperbolic-Trigonometric Transition Estimate for Large Exponents

Establishes elementary hyperbolic, logarithmic, and trigonometric Taylor bounds together with the
transition-point inequality at $y_0 = \pi / (4 \sqrt{p})$ (Section 6, Lemma 6.1) for $p \ge 4$:
$$
  \frac{1}{\cos^p \frac{\pi}{2p}}
    \le \frac{\cosh^{p - 2} \frac{\pi \sqrt{p}}{4(p - 1)}
      \sinh \frac{\pi \sqrt{p}}{4(p - 1)}}
      {\cosh^{p - 1} \frac{\pi}{4 \sqrt{p}} \sinh \frac{\pi}{4 \sqrt{p}}}.
$$

## Main declarations

* `inv_cos_rpow_le_cosh_rpow_mul_sinh_div`: Section 6, Lemma 6.1 transition estimate at
  $y_0 = \pi / (4 \sqrt{p})$ for $p \ge 4$.

## Source correspondence

* `main.tex` (`arXiv:2408.02453v3`), Section 6, Lemma 6.1
  (lines 549–602): `inv_cos_rpow_le_cosh_rpow_mul_sinh_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02453

open Real Set
open scoped Real

/-! ### 1. Monotonicity combinators and elementary Taylor bounds -/

/-- Monotonicity-from-zero nonnegativity criterion on `[0, ∞)`. -/
theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hf0 : 0 ≤ f 0) (hf' : ∀ x ≥ 0, 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x :=
  hf0.trans (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y hy ↦ (hf y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hf y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ by rw [(hf y (interior_subset hy)).deriv]; exact hf' y (interior_subset hy))
    (mem_Ici.mpr le_rfl) hx hx)

/-- Monotonicity-from-zero nonnegativity criterion on `[0, b]`. -/
theorem nonneg_of_hasDerivAt_nonneg_Icc {f f' : ℝ → ℝ} {b : ℝ}
    (hf : ∀ x ∈ Icc 0 b, HasDerivAt f (f' x) x) (hf0 : 0 ≤ f 0)
    (hf' : ∀ x ∈ Icc 0 b, 0 ≤ f' x) {x : ℝ} (hx : x ∈ Icc 0 b) : 0 ≤ f x :=
  hf0.trans (monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
    (fun y hy ↦ (hf y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hf y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ by rw [(hf y (interior_subset hy)).deriv]; exact hf' y (interior_subset hy))
    ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1)

/-- Derivative nonnegativity criterion for `MonotoneOn` on `[a, ∞)`. -/
theorem monotoneOn_of_hasDerivAt_nonneg_Ici {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x ≥ a, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ a, 0 ≤ f' x) : MonotoneOn f (Ici a) :=
  monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun y hy ↦ (hf y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hf y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    fun y hy ↦ by rw [(hf y (interior_subset hy)).deriv]; exact hf' y (interior_subset hy)

/-- Derivative nonpositivity criterion for `AntitoneOn` on `[a, b]`. -/
theorem antitoneOn_of_hasDerivAt_nonpos_Icc {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Icc a b, f' x ≤ 0) :
    AntitoneOn f (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun y hy ↦ (hf y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hf y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    fun y hy ↦ by rw [(hf y (interior_subset hy)).deriv]; exact hf' y (interior_subset hy)

private lemma hasDerivAt_const_add_div_pow (c d : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ c + z ^ n / d) (n * x ^ (n - 1) / d) x := by
  have h1 : HasDerivAt (fun z : ℝ ↦ z ^ n / d) (n * x ^ (n - 1) / d) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_pow n x).mul_const d⁻¹
  simpa using h1.const_add c

private lemma hasDerivAt_id_add_cube_div_six (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ z + z ^ 3 / 6) (1 + y ^ 2 / 2) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 3 / 6) (y ^ 2 / 2) y := by
    convert (hasDerivAt_pow 3 y).div_const 6 using 1; ring
  exact (hasDerivAt_id' y).fun_add h1

private lemma hasDerivAt_log_one_add (y : ℝ) (hy : 1 + y ≠ 0) :
    HasDerivAt (fun z : ℝ ↦ log (1 + z)) (1 / (1 + y)) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 y := by
    simpa using (hasDerivAt_id' y).const_add (1 : ℝ)
  exact (h1.log hy).congr_deriv (by rw [one_div])

private lemma pi_sq_gt_rat : (493 / 50 : ℝ) < π ^ 2 := by nlinarith [pi_gt_d4]

private lemma pi_sq_lt_rat : π ^ 2 < (987 / 100 : ℝ) := by nlinarith [pi_pos, pi_lt_d4]

/-- Positivity `0 < cos (π / (2 * p))` for `4 ≤ p`. -/
theorem cos_pi_div_two_mul_pos {p : ℝ} (hp : 4 ≤ p) : 0 < cos (π / (2 * p)) := by
  refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · linarith [div_pos pi_pos (by positivity : 0 < 2 * p), pi_pos]
  · rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [pi_pos]

private lemma self_le_sinh {x : ℝ} (hx : 0 ≤ x) : x ≤ sinh x := by
  rw [← sub_nonneg]
  exact nonneg_of_hasDerivAt_nonneg (f := fun z ↦ sinh z - z)
    (fun y _ ↦ (hasDerivAt_sinh y).fun_sub (hasDerivAt_id' y))
    (by simp) (fun y _ ↦ by linarith [one_le_cosh y]) hx

/-- Quadratic Taylor lower bound `1 + x ^ 2 / 2 ≤ cosh x` for `0 ≤ x`. -/
theorem one_add_sq_div_two_le_cosh {x : ℝ} (hx : 0 ≤ x) : 1 + x ^ 2 / 2 ≤ cosh x := by
  rw [← sub_nonneg]
  refine nonneg_of_hasDerivAt_nonneg (f := fun z ↦ cosh z - (1 + z ^ 2 / 2))
    (f' := fun y ↦ sinh y - y) (fun y _ ↦ ?_) (by norm_num)
    (fun y hy ↦ sub_nonneg.mpr (self_le_sinh hy)) hx
  have hd : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2 / 2) y y := by
    convert hasDerivAt_const_add_div_pow 1 2 2 y using 1; ring
  exact (hasDerivAt_cosh y).fun_sub hd

/-- Cubic Taylor lower bound `x + x ^ 3 / 6 ≤ sinh x` for `0 ≤ x`. -/
theorem add_cube_div_six_le_sinh {x : ℝ} (hx : 0 ≤ x) : x + x ^ 3 / 6 ≤ sinh x := by
  rw [← sub_nonneg]
  exact nonneg_of_hasDerivAt_nonneg (f := fun z ↦ sinh z - (z + z ^ 3 / 6))
    (fun y _ ↦ (hasDerivAt_sinh y).fun_sub (hasDerivAt_id_add_cube_div_six y))
    (by norm_num) (fun y hy ↦ sub_nonneg.mpr (one_add_sq_div_two_le_cosh hy)) hx

private lemma sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  rw [← sub_nonneg]
  refine nonneg_of_hasDerivAt_nonneg (f := fun z ↦ z * cosh z - sinh z) (f' := fun y ↦ y * sinh y)
    (fun y _ ↦ (((hasDerivAt_id' y).fun_mul (hasDerivAt_cosh y)).fun_sub
      (hasDerivAt_sinh y)).congr_deriv (by ring))
    (by simp) (fun y hy ↦ mul_nonneg hy (sinh_nonneg_iff.mpr hy)) hx

/-- Gaussian upper bound `cosh x ≤ exp (x ^ 2 / 2)` for `0 ≤ x`. -/
theorem cosh_le_exp_sq_div_two {x : ℝ} (hx : 0 ≤ x) : cosh x ≤ exp (x ^ 2 / 2) := by
  have h1 : 0 ≤ 1 - exp (-(x ^ 2 / 2)) * cosh x := by
    refine nonneg_of_hasDerivAt_nonneg (f := fun z ↦ 1 - exp (-(z ^ 2 / 2)) * cosh z)
      (f' := fun y ↦ exp (-(y ^ 2 / 2)) * (y * cosh y - sinh y)) (fun y _ ↦ ?_)
      (by simp) (fun y hy ↦ mul_nonneg (exp_pos _).le (sub_nonneg.mpr (sinh_le_mul_cosh hy))) hx
    have hq : HasDerivAt (fun z : ℝ ↦ -(z ^ 2 / 2)) (-y) y := by
      convert ((hasDerivAt_pow 2 y).div_const 2).neg using 1; ring
    have hexp := hq.exp.congr_deriv (by ring : exp (-(y ^ 2 / 2)) * -y = -y * exp (-(y ^ 2 / 2)))
    exact ((hasDerivAt_const y (1 : ℝ)).fun_sub
      (hexp.fun_mul (hasDerivAt_cosh y))).congr_deriv (by ring)
  have h2 : exp (-(x ^ 2 / 2)) * cosh x ≤ 1 := by linarith
  calc cosh x = exp (x ^ 2 / 2) * (exp (-(x ^ 2 / 2)) * cosh x) := by
        rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    _ ≤ exp (x ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
    _ = exp (x ^ 2 / 2) := mul_one _

private lemma mul_cosh_le_one_add_sq_div_two_mul_sinh {x : ℝ} (hx : 0 ≤ x) :
    x * cosh x ≤ (1 + x ^ 2 / 2) * sinh x := by
  rw [← sub_nonneg]
  refine nonneg_of_hasDerivAt_nonneg (f := fun z ↦ (1 + z ^ 2 / 2) * sinh z - z * cosh z)
    (f' := fun y ↦ y ^ 2 / 2 * cosh y) (fun y _ ↦ ?_)
    (by norm_num) (fun y _ ↦ mul_nonneg (by positivity) (cosh_pos y).le) hx
  have hd1 : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2 / 2) y y := by
    convert hasDerivAt_const_add_div_pow 1 2 2 y using 1; ring
  exact ((hd1.fun_mul (hasDerivAt_sinh y)).fun_sub
    ((hasDerivAt_id' y).fun_mul (hasDerivAt_cosh y))).congr_deriv (by ring)

private lemma cosh_div_one_add_sq_div_two_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    cosh a / (1 + a ^ 2 / 2) ≤ cosh b / (1 + b ^ 2 / 2) := by
  refine monotoneOn_of_hasDerivAt_nonneg_Ici (f := fun z ↦ cosh z / (1 + z ^ 2 / 2))
    (f' := fun y ↦ ((1 + y ^ 2 / 2) * sinh y - y * cosh y) / (1 + y ^ 2 / 2) ^ 2)
    (a := 0) (fun y _ ↦ ?_) (fun y hy ↦ ?_) ha (ha.trans hab) hab
  · have hd : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2 / 2) y y := by
      convert hasDerivAt_const_add_div_pow 1 2 2 y using 1; ring
    exact ((hasDerivAt_cosh y).fun_div hd (by positivity)).congr_deriv (by ring)
  · exact div_nonneg (sub_nonneg.mpr (mul_cosh_le_one_add_sq_div_two_mul_sinh hy)) (by positivity)

private lemma one_add_sq_div_two_mul_sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) :
    (1 + x ^ 2 / 2) * sinh x ≤ (x + x ^ 3 / 6) * cosh x := by
  rw [← sub_nonneg]
  refine nonneg_of_hasDerivAt_nonneg
    (f := fun z ↦ (z + z ^ 3 / 6) * cosh z - (1 + z ^ 2 / 2) * sinh z)
    (f' := fun y ↦ y ^ 3 / 6 * sinh y) (fun y _ ↦ ?_)
    (by norm_num) (fun y hy ↦ mul_nonneg (by positivity) (sinh_nonneg_iff.mpr hy)) hx
  have hd2 : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2 / 2) y y := by
    convert hasDerivAt_const_add_div_pow 1 2 2 y using 1; ring
  exact (((hasDerivAt_id_add_cube_div_six y).fun_mul (hasDerivAt_cosh y)).fun_sub
    (hd2.fun_mul (hasDerivAt_sinh y))).congr_deriv (by ring)

private lemma sinh_div_add_cube_div_six_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    sinh a / (a + a ^ 3 / 6) ≤ sinh b / (b + b ^ 3 / 6) := by
  refine monotoneOn_of_hasDerivAt_nonneg_Ici (f := fun z ↦ sinh z / (z + z ^ 3 / 6))
    (f' := fun y ↦ ((y + y ^ 3 / 6) * cosh y - (1 + y ^ 2 / 2) * sinh y) / (y + y ^ 3 / 6) ^ 2)
    (a := a) (fun y hy ↦ ?_) (fun y hy ↦ ?_) le_rfl hab hab
  · have hy0 : 0 < y := ha.trans_le hy
    exact ((hasDerivAt_sinh y).fun_div (hasDerivAt_id_add_cube_div_six y)
      (by positivity)).congr_deriv (by ring)
  · exact div_nonneg
      (sub_nonneg.mpr (one_add_sq_div_two_mul_sinh_le_mul_cosh (ha.le.trans hy))) (by positivity)

/-- Cubic alternating Taylor lower bound `1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ exp (-t)` for `0 ≤ t`. -/
theorem exp_neg_ge_cubic {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ exp (-t) := by
  have hquad : ∀ y ≥ 0, exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
    intro y hy; rw [← sub_nonneg]
    refine nonneg_of_hasDerivAt_nonneg (f := fun z ↦ 1 - z + z ^ 2 / 2 - exp (-z))
      (f' := fun z ↦ -1 + z + exp (-z)) (fun z _ ↦ ?_)
      (by norm_num) (fun z _ ↦ by linarith [add_one_le_exp (-z)]) hy
    have hp : HasDerivAt (fun w : ℝ ↦ 1 - w + w ^ 2 / 2) (-1 + z) z := by
      convert ((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id' z)).fun_add
        ((hasDerivAt_pow 2 z).div_const 2) using 1; ring
    have he : HasDerivAt (fun w : ℝ ↦ exp (-w)) (-exp (-z)) z :=
      (hasDerivAt_neg z).exp.congr_deriv (by ring)
    exact (hp.fun_sub he).congr_deriv (by ring)
  rw [← sub_nonneg]
  refine nonneg_of_hasDerivAt_nonneg (f := fun z ↦ exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6))
    (f' := fun y ↦ 1 - y + y ^ 2 / 2 - exp (-y)) (fun y _ ↦ ?_)
    (by norm_num) (fun y hy ↦ sub_nonneg.mpr (hquad y hy)) ht
  have he : HasDerivAt (fun w : ℝ ↦ exp (-w)) (-exp (-y)) y :=
    (hasDerivAt_neg y).exp.congr_deriv (by ring)
  have hp : HasDerivAt (fun w : ℝ ↦ 1 - w + w ^ 2 / 2 - w ^ 3 / 6) (-1 + y - y ^ 2 / 2) y := by
    convert (((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)).fun_add
      ((hasDerivAt_pow 2 y).div_const 2)).fun_sub ((hasDerivAt_pow 3 y).div_const 6) using 1; ring
  exact (he.fun_sub hp).congr_deriv (by ring)

private lemma log_sub_log_ge_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) / b ≤ log b - log a := by
  have h1 : 1 + (log a - log b) ≤ a / b :=
    (show 1 + (log a - log b) = log a - log b + 1 by ring).symm ▸
      (add_one_le_exp (log a - log b)).trans_eq (by rw [exp_sub, exp_log ha, exp_log hb])
  rw [sub_div, div_self hb.ne']; linarith

/-- Quadratic Taylor lower bound `u - u ^ 2 / 2 ≤ log (1 + u)` for `0 ≤ u`. -/
theorem log_one_add_ge_sub_sq {u : ℝ} (hu : 0 ≤ u) : u - u ^ 2 / 2 ≤ log (1 + u) := by
  rw [← sub_nonneg]
  refine nonneg_of_hasDerivAt_nonneg (f := fun z ↦ log (1 + z) - (z - z ^ 2 / 2))
    (f' := fun y ↦ y ^ 2 / (1 + y)) (fun y hy ↦ ?_) (by simp) (fun y hy ↦ by positivity) hu
  have hp : HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / 2) (1 - y) y := by
    convert (hasDerivAt_id' y).fun_sub ((hasDerivAt_pow 2 y).div_const 2) using 1; ring
  exact ((hasDerivAt_log_one_add y (by positivity)).fun_sub hp).congr_deriv (by field_simp; ring)

/-- Cubic remainder lower bound for `log (1 + u)` on `[0, c]`. -/
theorem log_one_add_ge_cubic_div {c u : ℝ} (hc : 0 ≤ c) (hu : u ∈ Icc 0 c) :
    u - u ^ 2 / 2 + u ^ 3 / (3 * (1 + c)) ≤ log (1 + u) := by
  rw [← sub_nonneg]
  refine nonneg_of_hasDerivAt_nonneg_Icc
    (f := fun z ↦ log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / (3 * (1 + c))))
    (f' := fun y ↦ y ^ 2 * (c - y) / ((1 + y) * (1 + c)))
    (fun y hy ↦ ?_) (by simp) (fun y hy ↦ ?_) hu
  · have hy1 : (1 + y) ≠ 0 := by linarith [hy.1]
    have hc1 : (1 + c) ≠ 0 := by linarith
    have hp : HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / 2 + z ^ 3 / (3 * (1 + c)))
        (1 - y + y ^ 2 / (1 + c)) y := by
      convert ((hasDerivAt_id' y).fun_sub ((hasDerivAt_pow 2 y).div_const 2)).fun_add
        ((hasDerivAt_pow 3 y).div_const (3 * (1 + c))) using 1; field_simp; ring
    exact ((hasDerivAt_log_one_add y hy1).fun_sub hp).congr_deriv (by field_simp; ring)
  · exact div_nonneg (mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy.2))
      (mul_nonneg (by linarith [hy.1]) (by linarith))

/-- Quadratic remainder upper bound for `log (1 + u)` on `[0, c]`. -/
theorem log_one_add_le_sub_sq_div {c u : ℝ} (hc : 0 ≤ c) (hu : u ∈ Icc 0 c) :
    log (1 + u) ≤ u - u ^ 2 / (2 * (1 + c)) := by
  rw [← sub_nonneg]
  refine nonneg_of_hasDerivAt_nonneg_Icc (f := fun z ↦ z - z ^ 2 / (2 * (1 + c)) - log (1 + z))
    (f' := fun y ↦ y * (c - y) / ((1 + y) * (1 + c))) (fun y hy ↦ ?_) (by simp) (fun y hy ↦ ?_) hu
  · have hy1 : (1 + y) ≠ 0 := by linarith [hy.1]
    have hc1 : (1 + c) ≠ 0 := by linarith
    have hp : HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / (2 * (1 + c))) (1 - y / (1 + c)) y := by
      convert (hasDerivAt_id' y).fun_sub ((hasDerivAt_pow 2 y).div_const (2 * (1 + c))) using 1
      field_simp; ring
    exact (hp.fun_sub (hasDerivAt_log_one_add y hy1)).congr_deriv (by field_simp; ring)
  · exact div_nonneg (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))
      (mul_nonneg (by linarith [hy.1]) (by linarith))

private lemma neg_log_one_sub_ge_quad {x : ℝ} (hx : x ∈ Icc 0 (1 / 4)) :
    x + x ^ 2 / 2 ≤ -log (1 - x) := by
  rw [← sub_nonneg]
  refine nonneg_of_hasDerivAt_nonneg_Icc (f := fun z ↦ -log (1 - z) - (z + z ^ 2 / 2))
    (f' := fun y ↦ y ^ 2 / (1 - y)) (fun y hy ↦ ?_)
    (by simp) (fun y hy ↦ div_nonneg (sq_nonneg y) (by linarith [hy.2])) hx
  have hy1 : (1 - y) ≠ 0 := by linarith [hy.2]
  have h1my : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y := by
    simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)
  have hlog : HasDerivAt (fun z : ℝ ↦ -log (1 - z)) (1 / (1 - y)) y :=
    (h1my.log hy1).neg.congr_deriv (by ring)
  have hp : HasDerivAt (fun z : ℝ ↦ z + z ^ 2 / 2) (1 + y) y := by
    convert (hasDerivAt_id' y).fun_add ((hasDerivAt_pow 2 y).div_const 2) using 1; ring
  exact (hlog.fun_sub hp).congr_deriv (by field_simp; ring)

/-- Quartic Taylor lower bound for `log (1 - x)` on `[0, 1 / 4]`. -/
theorem log_one_sub_ge_quartic {x : ℝ} (hx : x ∈ Icc 0 (1 / 4)) :
    -x - x ^ 2 / 2 - x ^ 3 / 3 - x ^ 4 / 3 ≤ log (1 - x) := by
  rw [← sub_nonneg, sub_eq_add_neg]
  have hrw : ∀ z : ℝ, log (1 - z) + -(-z - z ^ 2 / 2 - z ^ 3 / 3 - z ^ 4 / 3) =
      log (1 - z) + (z + z ^ 2 / 2 + z ^ 3 / 3 + z ^ 4 / 3) := fun z ↦ by ring
  rw [hrw]
  refine nonneg_of_hasDerivAt_nonneg_Icc
    (f := fun z ↦ log (1 - z) + (z + z ^ 2 / 2 + z ^ 3 / 3 + z ^ 4 / 3))
    (f' := fun y ↦ y ^ 3 * (1 - 4 * y) / (3 * (1 - y))) (fun y hy ↦ ?_) (by simp) (fun y hy ↦ ?_) hx
  · have hy1 : (1 - y) ≠ 0 := by linarith [hy.2]
    have h1my : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y := by
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)
    have hlog : HasDerivAt (fun z : ℝ ↦ log (1 - z)) (-1 / (1 - y)) y :=
      (h1my.log hy1).congr_deriv (by ring)
    have hp : HasDerivAt (fun z : ℝ ↦ z + z ^ 2 / 2 + z ^ 3 / 3 + z ^ 4 / 3)
        (1 + y + y ^ 2 + 4 * y ^ 3 / 3) y := by
      convert (((hasDerivAt_id' y).fun_add ((hasDerivAt_pow 2 y).div_const 2)).fun_add
        ((hasDerivAt_pow 3 y).div_const 3)).fun_add ((hasDerivAt_pow 4 y).div_const 3) using 1
      ring
    exact (hlog.fun_add hp).congr_deriv (by field_simp; ring)
  · exact div_nonneg (mul_nonneg (pow_nonneg hy.1 3) (by linarith [hy.2])) (by linarith [hy.2])

/-- Quartic Taylor lower bound `t ^ 2 / 2 - t ^ 4 / 24 ≤ 1 - cos t` for `0 ≤ t`. -/
theorem one_sub_cos_ge_quartic {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 2 - t ^ 4 / 24 ≤ 1 - cos t := by
  rw [← sub_nonneg]
  refine nonneg_of_hasDerivAt_nonneg (f := fun z ↦ 1 - cos z - (z ^ 2 / 2 - z ^ 4 / 24))
    (f' := fun y ↦ sin y - (y - y ^ 3 / 6)) (fun y _ ↦ ?_) (by norm_num)
    (fun y hy ↦ sub_nonneg.mpr (sin_ge_sub_cube hy)) ht
  have hc : HasDerivAt (fun z : ℝ ↦ 1 - cos z) (sin y) y := by
    convert (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_cos y) using 1; ring
  have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2 - z ^ 4 / 24) (y - y ^ 3 / 6) y := by
    convert ((hasDerivAt_pow 2 y).div_const 2).fun_sub ((hasDerivAt_pow 4 y).div_const 24) using 1
    ring
  exact hc.fun_sub hp

private lemma sin_le_quintic {t : ℝ} (ht : 0 ≤ t) : sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  rw [← sub_nonneg]
  refine nonneg_of_hasDerivAt_nonneg (f := fun z ↦ z - z ^ 3 / 6 + z ^ 5 / 120 - sin z)
    (f' := fun y ↦ 1 - cos y - (y ^ 2 / 2 - y ^ 4 / 24)) (fun y _ ↦ ?_) (by norm_num)
    (fun y hy ↦ sub_nonneg.mpr (one_sub_cos_ge_quartic hy)) ht
  have hp : HasDerivAt (fun z : ℝ ↦ z - z ^ 3 / 6 + z ^ 5 / 120)
      (1 - y ^ 2 / 2 + y ^ 4 / 24) y := by
    convert ((hasDerivAt_id' y).fun_sub ((hasDerivAt_pow 3 y).div_const 6)).fun_add
      ((hasDerivAt_pow 5 y).div_const 120) using 1; ring
  exact (hp.fun_sub (hasDerivAt_sin y)).congr_deriv (by ring)

/-- Quartic lower bound `-θ ^ 2 / 2 - θ ^ 4 / 10 ≤ log (cos θ)` on `[0, 2 / 5]`. -/
theorem log_cos_ge_quartic {θ : ℝ} (hθ : θ ∈ Icc 0 (2 / 5)) :
    -θ ^ 2 / 2 - θ ^ 4 / 10 ≤ log (cos θ) := by
  rw [← sub_nonneg]
  rw [show log (cos θ) - (-θ ^ 2 / 2 - θ ^ 4 / 10) = log (cos θ) + (θ ^ 2 / 2 + θ ^ 4 / 10)
    by ring]
  refine nonneg_of_hasDerivAt_nonneg_Icc (f := fun z ↦ log (cos z) + (z ^ 2 / 2 + z ^ 4 / 10))
    (f' := fun y ↦ ((y + 2 * y ^ 3 / 5) * cos y - sin y) / cos y) (fun y hy ↦ ?_)
    (by simp) (fun y hy ↦ ?_) hθ
  · have hcos : 0 < cos y :=
      cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_gt_three], by linarith [hy.2, pi_gt_three]⟩
    have hlc : HasDerivAt (fun z : ℝ ↦ log (cos z)) (-sin y / cos y) y :=
      ((hasDerivAt_cos y).log hcos.ne').congr_deriv (by ring)
    have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2 + z ^ 4 / 10) (y + 2 * y ^ 3 / 5) y := by
      convert ((hasDerivAt_pow 2 y).div_const 2).fun_add ((hasDerivAt_pow 4 y).div_const 10) using 1
      ring
    exact (hlc.fun_add hp).congr_deriv (by field_simp; ring)
  · have hcos : 0 < cos y :=
      cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_gt_three], by linarith [hy.2, pi_gt_three]⟩
    refine div_nonneg ?_ hcos.le
    have h1 : (y + 2 * y ^ 3 / 5) * (1 - y ^ 2 / 2) ≤ (y + 2 * y ^ 3 / 5) * cos y :=
      mul_le_mul_of_nonneg_left one_sub_sq_div_two_le_cos (by have := hy.1; positivity)
    have h2 : sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 120 := sin_le_quintic hy.1
    have h3 : 0 ≤ (y + 2 * y ^ 3 / 5) * (1 - y ^ 2 / 2) - (y - y ^ 3 / 6 + y ^ 5 / 120) := by
      rw [show (y + 2 * y ^ 3 / 5) * (1 - y ^ 2 / 2) - (y - y ^ 3 / 6 + y ^ 5 / 120) =
        y ^ 3 * (1 / 15 - 5 / 24 * y ^ 2) by ring]
      exact mul_nonneg (pow_nonneg hy.1 3) (by nlinarith [hy.1, hy.2])
    linarith

/-- Cubic lower bound `θ + θ ^ 3 / 3 ≤ tan θ` on `[0, 1]`. -/
theorem tan_ge_add_cube_div_three {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    θ + θ ^ 3 / 3 ≤ tan θ := by
  rw [← sub_nonneg]
  refine nonneg_of_hasDerivAt_nonneg_Icc (f := fun z ↦ tan z - (z + z ^ 3 / 3))
    (f' := fun y ↦ 1 / cos y ^ 2 - 1 - y ^ 2) (fun y hy ↦ ?_) (by simp) (fun y hy ↦ ?_) hθ
  · have hcos : 0 < cos y :=
      cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_gt_three], by linarith [hy.2, pi_gt_three]⟩
    have hp : HasDerivAt (fun z : ℝ ↦ z + z ^ 3 / 3) (1 + y ^ 2) y := by
      convert (hasDerivAt_id' y).fun_add ((hasDerivAt_pow 3 y).div_const 3) using 1; ring
    exact ((hasDerivAt_tan hcos.ne').fun_sub hp).congr_deriv (by ring)
  · have hy_pi : y < π / 2 := by linarith [hy.2, pi_gt_three]
    have hcos : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_gt_three], hy_pi⟩
    have htan : y ≤ tan y := le_tan hy.1 hy_pi
    have hid : 1 / cos y ^ 2 - 1 = tan y ^ 2 := by
      rw [tan_eq_sin_div_cos, div_pow]; field_simp; linarith [sin_sq_add_cos_sq y]
    rw [show 1 / cos y ^ 2 - 1 - y ^ 2 = (1 / cos y ^ 2 - 1) - y ^ 2 by ring, hid]
    nlinarith [hy.1]

/-! ### 2. Hyperbolic-trigonometric bound at $y_0 = \pi / (4 \sqrt{p})$ -/

private lemma transition_log_nonneg {p : ℝ} (hp : 4 ≤ p) :
    0 ≤ log (p / (p - 1)) + p * log (cos (π / (2 * p))) +
      (p - 2) * (log (1 + π ^ 2 * p / (32 * (p - 1) ^ 2)) - log (1 + π ^ 2 / (32 * p))) +
      (log (1 + π ^ 2 * p / (96 * (p - 1) ^ 2)) - log (1 + π ^ 2 / (96 * p))) -
      log (cosh (π / (4 * √p))) := by
  set x : ℝ := 1 / p
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hx0 : 0 < x := by positivity
  have hx4 : x ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hp
  have hx_mem : x ∈ Icc 0 (1 / 4) := ⟨hx0.le, hx4⟩
  have h1mx : 1 - x = (p - 1) / p := by rw [show x = 1 / p from rfl]; field_simp
  have h_term1 : 1 + x / 2 ≤ p * log (p / (p - 1)) := by
    have h_eq : log (p / (p - 1)) = -log (1 - x) := by rw [h1mx, ← log_inv, inv_div]
    rw [h_eq]
    have hmul := mul_le_mul_of_nonneg_left (neg_log_one_sub_ge_quad hx_mem) hp0.le
    have hid : p * (x + x ^ 2 / 2) = 1 + x / 2 := by
      rw [show x = 1 / p from rfl]; field_simp
    linarith
  have h_term2 : -π ^ 2 / 8 - π ^ 4 * x ^ 2 / 160 ≤ p ^ 2 * log (cos (π / (2 * p))) := by
    have hθ_eq : π / (2 * p) = π * x / 2 := by rw [show x = 1 / p from rfl]; ring
    have hlc := log_cos_ge_quartic (θ := π * x / 2) ⟨by positivity, by nlinarith [pi_lt_d4]⟩
    rw [hθ_eq]
    have hmul := mul_le_mul_of_nonneg_left hlc (sq_nonneg p)
    have hid : p ^ 2 * (-(π * x / 2) ^ 2 / 2 - (π * x / 2) ^ 4 / 10) =
        -π ^ 2 / 8 - π ^ 4 * x ^ 2 / 160 := by
      rw [show x = 1 / p from rfl]; field_simp; ring
    linarith
  have h_term3 : -π ^ 2 / 32 ≤ -p * log (cosh (π / (4 * √p))) := by
    have hlogc : log (cosh (π / (4 * √p))) ≤ π ^ 2 / (32 * p) := by
      calc log (cosh (π / (4 * √p))) ≤ log (exp ((π / (4 * √p)) ^ 2 / 2)) :=
            log_le_log (cosh_pos _) (cosh_le_exp_sq_div_two (by positivity))
        _ = (π / (4 * √p)) ^ 2 / 2 := log_exp _
        _ = π ^ 2 / (32 * p) := by rw [div_pow, mul_pow, sq_sqrt hp0.le]; ring
    have hmul := mul_le_mul_of_nonneg_left hlogc hp0.le
    have hsimp : p * (π ^ 2 / (32 * p)) = π ^ 2 / 32 := by field_simp
    linarith
  have h_term4 : (1 - 2 * x) * (2 - x) * (493 / 50) /
      (32 * (1 - x) ^ 2 + (987 / 100) * x) ≤
      p * (p - 2) * (log (1 + π ^ 2 * p / (32 * (p - 1) ^ 2)) - log (1 + π ^ 2 / (32 * p))) := by
    have hmv := log_sub_log_ge_div
      (a := 1 + π ^ 2 / (32 * p)) (b := 1 + π ^ 2 * p / (32 * (p - 1) ^ 2))
      (by positivity) (by positivity)
    have h_alg : (1 + π ^ 2 * p / (32 * (p - 1) ^ 2) - (1 + π ^ 2 / (32 * p))) /
        (1 + π ^ 2 * p / (32 * (p - 1) ^ 2)) =
        x ^ 2 * (2 - x) * π ^ 2 / (32 * (1 - x) ^ 2 + π ^ 2 * x) := by
      rw [h1mx, show x = 1 / p from rfl]; field_simp; ring
    rw [h_alg] at hmv
    have hp_factor : p * (p - 2) * (x ^ 2 * (2 - x) * π ^ 2 / (32 * (1 - x) ^ 2 + π ^ 2 * x)) =
        (1 - 2 * x) * (2 - x) * π ^ 2 / (32 * (1 - x) ^ 2 + π ^ 2 * x) := by
      rw [show x = 1 / p from rfl]; field_simp
    have hmul := mul_le_mul_of_nonneg_left hmv (mul_nonneg hp0.le (by linarith : 0 ≤ p - 2))
    rw [hp_factor] at hmul
    have hden_pos : 0 < 32 * (1 - x) ^ 2 + π ^ 2 * x := by
      have : 0 < 1 - x := by linarith
      positivity
    have hfrac : (1 - 2 * x) * (2 - x) * (493 / 50) / (32 * (1 - x) ^ 2 + (987 / 100) * x) ≤
        (1 - 2 * x) * (2 - x) * π ^ 2 / (32 * (1 - x) ^ 2 + π ^ 2 * x) := by
      have hnum_nn : 0 ≤ (1 - 2 * x) * (2 - x) := mul_nonneg (by linarith) (by linarith)
      refine div_le_div₀ (mul_nonneg hnum_nn (by positivity)) ?_ hden_pos ?_
      · exact mul_le_mul_of_nonneg_left pi_sq_gt_rat.le hnum_nn
      · exact add_le_add_right (mul_le_mul_of_nonneg_right pi_sq_lt_rat.le hx0.le) _
    exact hfrac.trans hmul
  have h_term5 : (493 / 50) * x * (1 + x) / 48 ≤
      p * (log (1 + π ^ 2 * p / (96 * (p - 1) ^ 2)) - log (1 + π ^ 2 / (96 * p))) := by
    have hmv := log_sub_log_ge_div
      (a := 1 + π ^ 2 / (96 * p)) (b := 1 + π ^ 2 * p / (96 * (p - 1) ^ 2))
      (by positivity) (by positivity)
    have h_alg : (1 + π ^ 2 * p / (96 * (p - 1) ^ 2) - (1 + π ^ 2 / (96 * p))) /
        (1 + π ^ 2 * p / (96 * (p - 1) ^ 2)) =
        x ^ 2 * (2 - x) * π ^ 2 / (96 * (1 - x) ^ 2 + π ^ 2 * x) := by
      rw [h1mx, show x = 1 / p from rfl]; field_simp; ring
    rw [h_alg] at hmv
    have hmul := mul_le_mul_of_nonneg_left hmv hp0.le
    have hp_cancel : p * (x ^ 2 * (2 - x) * π ^ 2 / (96 * (1 - x) ^ 2 + π ^ 2 * x)) =
        x * (2 - x) * π ^ 2 / (96 * (1 - x) ^ 2 + π ^ 2 * x) := by
      rw [show x = 1 / p from rfl]; field_simp
    rw [hp_cancel] at hmul
    have hden_pos : 0 < 96 * (1 - x) ^ 2 + π ^ 2 * x := by
      have : 0 < 1 - x := by linarith
      positivity
    have hden_le : 96 * (1 - x) ^ 2 + π ^ 2 * x ≤ 96 * (1 - 3 / 2 * x) := by
      have h1 : π ^ 2 * x ≤ (987 / 100) * x := mul_le_mul_of_nonneg_right pi_sq_lt_rat.le hx0.le
      nlinarith
    have hden2_pos : 0 < 96 * (1 - 3 / 2 * x) := by linarith
    have hfrac : (493 / 50) * x * (1 + x) / 48 ≤
        x * (2 - x) * π ^ 2 / (96 * (1 - x) ^ 2 + π ^ 2 * x) := by
      have h_id : (493 / 50 : ℝ) * x * (1 + x) / 48 =
          x * ((2 + 2 * x) * (1 - 3 / 2 * x)) * (493 / 50) / (96 * (1 - 3 / 2 * x)) := by
        rw [eq_div_iff hden2_pos.ne']; ring
      rw [h_id]
      have hx2x : 0 ≤ x * (2 - x) := mul_nonneg hx0.le (by linarith)
      refine div_le_div₀ (mul_nonneg hx2x (by positivity)) ?_ hden_pos hden_le
      have hpi2 : x * ((2 + 2 * x) * (1 - 3 / 2 * x)) * (493 / 50) ≤
          x * (2 - x) * (493 / 50) := by
        have : 0 ≤ (493 / 50 : ℝ) * x := by positivity
        nlinarith
      exact hpi2.trans (mul_le_mul_of_nonneg_left pi_sq_gt_rat.le hx2x)
    exact hfrac.trans hmul
  have hD_pos : 0 < 32 * (1 - x) ^ 2 + (987 / 100) * x := by nlinarith
  have h_poly : 0 ≤ (1 + x / 2 - 5 * (987 / 100) / 32 - (987 / 100) ^ 2 * x ^ 2 / 160 +
      (493 / 50) * x * (1 + x) / 48) * (32 * (1 - x) ^ 2 + (987 / 100) * x) +
      (1 - 2 * x) * (2 - x) * (493 / 50) := by
    rw [show (1 + x / 2 - 5 * (987 / 100) / 32 - (987 / 100) ^ 2 * x ^ 2 / 160 +
        (493 / 50) * x * (1 + x) / 48) * (32 * (1 - x) ^ 2 + (987 / 100) * x) +
        (1 - 2 * x) * (2 - x) * (493 / 50) =
      (15168 / 25 : ℝ) * (1 / 4 - x) ^ 4 + (7784053 / 3000 : ℝ) * x * (1 / 4 - x) ^ 3 +
        (126155437 / 37500 : ℝ) * x ^ 2 * (1 / 4 - x) ^ 2 +
        (61950516397 / 40000000 : ℝ) * x ^ 3 * (1 / 4 - x) +
        (6386888397 / 40000000 : ℝ) * x ^ 4 by ring]
    have hu : 0 ≤ 1 / 4 - x := sub_nonneg.mpr hx4; positivity
  have h_sum_rat : 0 ≤ (1 + x / 2 - 5 * (987 / 100) / 32 - (987 / 100) ^ 2 * x ^ 2 / 160 +
      (493 / 50) * x * (1 + x) / 48) +
      (1 - 2 * x) * (2 - x) * (493 / 50) / (32 * (1 - x) ^ 2 + (987 / 100) * x) := by
    set A := 1 + x / 2 - 5 * (987 / 100) / 32 - (987 / 100) ^ 2 * x ^ 2 / 160 +
      (493 / 50) * x * (1 + x) / 48
    rw [show A + (1 - 2 * x) * (2 - x) * (493 / 50) / (32 * (1 - x) ^ 2 + (987 / 100) * x) =
      (A * (32 * (1 - x) ^ 2 + (987 / 100) * x) + (1 - 2 * x) * (2 - x) * (493 / 50)) /
        (32 * (1 - x) ^ 2 + (987 / 100) * x) by field_simp [hD_pos.ne']]
    exact div_nonneg h_poly hD_pos.le
  have h_pi_lb : 1 + x / 2 - 5 * (987 / 100) / 32 - (987 / 100) ^ 2 * x ^ 2 / 160 ≤
      (1 + x / 2) + (-π ^ 2 / 8 - π ^ 4 * x ^ 2 / 160) + (-π ^ 2 / 32) := by
    have h4 : π ^ 4 ≤ (987 / 100) ^ 2 := by nlinarith [pi_sq_lt_rat, sq_nonneg π]
    nlinarith [pi_sq_lt_rat, sq_nonneg x]
  rw [show p ^ 2 * log (cos (π / (2 * p))) = p * (p * log (cos (π / (2 * p)))) by ring] at h_term2
  have h_pL : 0 ≤ p * (log (p / (p - 1)) + p * log (cos (π / (2 * p))) +
      (p - 2) * (log (1 + π ^ 2 * p / (32 * (p - 1) ^ 2)) - log (1 + π ^ 2 / (32 * p))) +
      (log (1 + π ^ 2 * p / (96 * (p - 1) ^ 2)) - log (1 + π ^ 2 / (96 * p))) -
      log (cosh (π / (4 * √p)))) := by
    rw [show p * (log (p / (p - 1)) + p * log (cos (π / (2 * p))) +
        (p - 2) * (log (1 + π ^ 2 * p / (32 * (p - 1) ^ 2)) - log (1 + π ^ 2 / (32 * p))) +
        (log (1 + π ^ 2 * p / (96 * (p - 1) ^ 2)) - log (1 + π ^ 2 / (96 * p))) -
        log (cosh (π / (4 * √p)))) =
      p * log (p / (p - 1)) + p * (p * log (cos (π / (2 * p)))) +
        p * (p - 2) * (log (1 + π ^ 2 * p / (32 * (p - 1) ^ 2)) - log (1 + π ^ 2 / (32 * p))) +
        p * (log (1 + π ^ 2 * p / (96 * (p - 1) ^ 2)) - log (1 + π ^ 2 / (96 * p))) +
        (-p * log (cosh (π / (4 * √p)))) by ring]
    linarith
  exact nonneg_of_mul_nonneg_right h_pL hp0

/-- For $p \ge 4$, the hyperbolic-trigonometric ratio at $y_0 = \frac{\pi}{4\sqrt{p}}$ satisfies
$$
  \frac{1}{\cos^p \frac{\pi}{2p}} \le
    \frac{\cosh^{p - 2}\frac{\pi\sqrt{p}}{4(p - 1)} \sinh\frac{\pi\sqrt{p}}{4(p - 1)}}
         {\cosh^{p - 1}\frac{\pi}{4\sqrt{p}} \sinh\frac{\pi}{4\sqrt{p}}}.
$$ -/
theorem inv_cos_rpow_le_cosh_rpow_mul_sinh_div {p : ℝ} (hp : 4 ≤ p) :
    1 / Real.cos (Real.pi / (2 * p)) ^ p ≤
      Real.cosh (Real.pi * Real.sqrt p / (4 * (p - 1))) ^ (p - 2) *
        Real.sinh (Real.pi * Real.sqrt p / (4 * (p - 1))) /
      (Real.cosh (Real.pi / (4 * Real.sqrt p)) ^ (p - 1) *
        Real.sinh (Real.pi / (4 * Real.sqrt p))) := by
  set a : ℝ := π / (4 * √p)
  set b : ℝ := π * √p / (4 * (p - 1))
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hsqrt0 : 0 < √p := sqrt_pos.mpr hp0
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := by
    change π / (4 * √p) ≤ π * √p / (4 * (p - 1))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : √p * √p = p := mul_self_sqrt hp0.le; nlinarith [pi_pos]
  have hcos_pos : 0 < cos (π / (2 * p)) := cos_pi_div_two_mul_pos hp
  have ha_sq : a ^ 2 = π ^ 2 / (16 * p) := by
    change (π / (4 * √p)) ^ 2 = π ^ 2 / (16 * p); rw [div_pow, mul_pow, sq_sqrt hp0.le]; ring
  have hb_sq : b ^ 2 = π ^ 2 * p / (16 * (p - 1) ^ 2) := by
    change (π * √p / (4 * (p - 1))) ^ 2 = π ^ 2 * p / (16 * (p - 1) ^ 2)
    rw [div_pow, mul_pow, sq_sqrt hp0.le]; ring
  have h_sinh_ratio : (p / (p - 1)) * (1 + π ^ 2 * p / (96 * (p - 1) ^ 2)) /
      (1 + π ^ 2 / (96 * p)) ≤ sinh b / sinh a := by
    have hmono := sinh_div_add_cube_div_six_le ha0 hab
    have hs_pos : 0 < sinh a := sinh_pos_iff.mpr ha0
    have h_div_id : (b + b ^ 3 / 6) / (a + a ^ 3 / 6) =
        (p / (p - 1)) * (1 + π ^ 2 * p / (96 * (p - 1) ^ 2)) / (1 + π ^ 2 / (96 * p)) := by
      have hba : b / a = p / (p - 1) := by
        change (π * √p / (4 * (p - 1))) / (π / (4 * √p)) = p / (p - 1)
        have hsq : √p * √p = p := mul_self_sqrt hp0.le
        field_simp [pi_pos.ne', hsqrt0.ne']; nlinarith [hsq]
      calc (b + b ^ 3 / 6) / (a + a ^ 3 / 6) =
            (b / a) * (1 + b ^ 2 / 6) / (1 + a ^ 2 / 6) := by field_simp [ha0.ne']
        _ = (p / (p - 1)) * (1 + π ^ 2 * p / (96 * (p - 1) ^ 2)) / (1 + π ^ 2 / (96 * p)) := by
          rw [hba, ha_sq, hb_sq]; field_simp; ring
    rw [← h_div_id, div_le_div_iff₀ (by positivity) hs_pos]
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hmono; nlinarith
  have h_cosh_ratio : (1 + π ^ 2 * p / (32 * (p - 1) ^ 2)) ^ (p - 2) /
      (1 + π ^ 2 / (32 * p)) ^ (p - 2) ≤ cosh b ^ (p - 2) / cosh a ^ (p - 2) := by
    have hmono := cosh_div_one_add_sq_div_two_le ha0.le hab
    have hratio : (1 + b ^ 2 / 2) / (1 + a ^ 2 / 2) ≤ cosh b / cosh a := by
      rw [div_le_div_iff₀ (by positivity) (cosh_pos a)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at hmono; nlinarith
    have h_rew : (1 + π ^ 2 * p / (32 * (p - 1) ^ 2)) / (1 + π ^ 2 / (32 * p)) =
        (1 + b ^ 2 / 2) / (1 + a ^ 2 / 2) := by rw [ha_sq, hb_sq]; field_simp; ring
    rw [← div_rpow (by positivity) (by positivity), h_rew,
      ← div_rpow (cosh_pos b).le (cosh_pos a).le]
    exact rpow_le_rpow (by positivity) hratio (by linarith)
  have h_exp : 1 ≤ (p / (p - 1)) * cos (π / (2 * p)) ^ p *
      ((1 + π ^ 2 * p / (32 * (p - 1) ^ 2)) / (1 + π ^ 2 / (32 * p))) ^ (p - 2) *
      ((1 + π ^ 2 * p / (96 * (p - 1) ^ 2)) / (1 + π ^ 2 / (96 * p))) / cosh a := by
    have h_eq : exp (log (p / (p - 1)) + p * log (cos (π / (2 * p))) +
        (p - 2) * (log (1 + π ^ 2 * p / (32 * (p - 1) ^ 2)) - log (1 + π ^ 2 / (32 * p))) +
        (log (1 + π ^ 2 * p / (96 * (p - 1) ^ 2)) - log (1 + π ^ 2 / (96 * p))) -
        log (cosh a)) =
        (p / (p - 1)) * cos (π / (2 * p)) ^ p *
        ((1 + π ^ 2 * p / (32 * (p - 1) ^ 2)) / (1 + π ^ 2 / (32 * p))) ^ (p - 2) *
        ((1 + π ^ 2 * p / (96 * (p - 1) ^ 2)) / (1 + π ^ 2 / (96 * p))) / cosh a := by
      rw [exp_sub, exp_add, exp_add, exp_add, exp_log (by positivity),
        exp_log (cosh_pos a), rpow_def_of_pos hcos_pos,
        rpow_def_of_pos (div_pos (by positivity) (by positivity)),
        ← log_div (by positivity) (by positivity), ← log_div (by positivity) (by positivity),
        exp_log (div_pos (by positivity) (by positivity))]
      rw [mul_comm (log (cos (π / (2 * p)))) p,
        mul_comm (log ((1 + π ^ 2 * p / (32 * (p - 1) ^ 2)) / (1 + π ^ 2 / (32 * p)))) (p - 2)]
    rw [← h_eq]; exact one_le_exp (transition_log_nonneg hp)
  have h_prod : 1 ≤ cos (π / (2 * p)) ^ p *
      (cosh b ^ (p - 2) * sinh b / (cosh a ^ (p - 1) * sinh a)) := by
    have h1 : (p / (p - 1)) * cos (π / (2 * p)) ^ p *
        ((1 + π ^ 2 * p / (32 * (p - 1) ^ 2)) / (1 + π ^ 2 / (32 * p))) ^ (p - 2) *
        ((1 + π ^ 2 * p / (96 * (p - 1) ^ 2)) / (1 + π ^ 2 / (96 * p))) / cosh a ≤
        cos (π / (2 * p)) ^ p *
        (cosh b ^ (p - 2) * sinh b / (cosh a ^ (p - 1) * sinh a)) := by
      have h_pow_split : cosh a ^ (p - 1) = cosh a ^ (p - 2) * cosh a := by
        rw [show p - 1 = (p - 2) + 1 by ring, rpow_add (cosh_pos a), rpow_one]
      have h_lhs_rw : (p / (p - 1)) * cos (π / (2 * p)) ^ p *
          ((1 + π ^ 2 * p / (32 * (p - 1) ^ 2)) / (1 + π ^ 2 / (32 * p))) ^ (p - 2) *
          ((1 + π ^ 2 * p / (96 * (p - 1) ^ 2)) / (1 + π ^ 2 / (96 * p))) / cosh a =
          cos (π / (2 * p)) ^ p *
          ((((1 + π ^ 2 * p / (32 * (p - 1) ^ 2)) ^ (p - 2) / (1 + π ^ 2 / (32 * p)) ^ (p - 2)) *
            ((p / (p - 1)) * (1 + π ^ 2 * p / (96 * (p - 1) ^ 2)) /
              (1 + π ^ 2 / (96 * p)))) / cosh a) := by
        rw [div_rpow (by positivity) (by positivity)]; ring
      have h_rhs_rw : cos (π / (2 * p)) ^ p *
          (cosh b ^ (p - 2) * sinh b / (cosh a ^ (p - 1) * sinh a)) =
          cos (π / (2 * p)) ^ p *
          (((cosh b ^ (p - 2) / cosh a ^ (p - 2)) * (sinh b / sinh a)) / cosh a) := by
        rw [h_pow_split]; ring
      rw [h_lhs_rw, h_rhs_rw]; gcongr
    exact h_exp.trans h1
  have hcos_p : 0 < cos (π / (2 * p)) ^ p := rpow_pos_of_pos hcos_pos p
  rw [div_le_iff₀ hcos_p]
  have h_comm : cos (π / (2 * p)) ^ p * (cosh b ^ (p - 2) * sinh b / (cosh a ^ (p - 1) * sinh a)) =
      cosh b ^ (p - 2) * sinh b / (cosh a ^ (p - 1) * sinh a) * cos (π / (2 * p)) ^ p :=
    mul_comm _ _
  linarith


end Papers.arxiv_2408_02453
