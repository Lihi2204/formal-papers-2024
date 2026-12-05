module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović, Nikola Tuneski, "An
   improvement of the estimates of the modulus of the Hankel determinants of second and third
   order for the class $\mathcal{S}$ of univalent functions", arXiv:2411.12378,
   https://arxiv.org/abs/2411.12378v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12378.SecondHankelBound

/-!
# Third Hankel Determinant Bound $|H_3(1)| \le 1.6787\ldots$ for the Class $\mathcal{S}$

This module formalizes Section 2, Part $(ii)$ (`main.tex`, lines 425–468) and the third-Hankel
statements of Theorems 1 and 2 (`\label{19-th 1}` and `\label{19-th 2}`):

* Boundary analysis of $F_2(x, y)$ on $\partial D_1$:
  - On $y = 0$, $0 \le x \le 1$:
    $F_2(x, 0) = (\frac{2}{\sqrt{7}} + 2x^3)\sqrt{1 - x^2} + \frac{4}{5}(1 - x^2)$, with strict
    negativity of the partial derivative
    $\frac{\partial F_2}{\partial x}(x, 0) =
      -\frac{8}{5} x - \frac{x(\frac{2}{\sqrt{7}} + 8x^3 - 6x)}{\sqrt{1 - x^2}} < 0$
    for $0 < x < 1$ and maximum $F_2(x, 0) \le F_2(0, 0) = \frac{2}{\sqrt{7}} + \frac{4}{5}
    = 1.5559\ldots$.
  - On $x = 0$, $0 \le y \le 1/\sqrt{3}$:
    $F_2(0, y) = \frac{2}{\sqrt{7}}\sqrt{1 - 3y^2} + 2y^3 - \frac{12}{5} y^2 + \frac{4}{5}
    \le F_2(0, 0) = 1.5559\ldots$.
  - On $y = \frac{1}{\sqrt{3}}\sqrt{1 - x^2}$, $0 \le x \le 1$:
    $F_2(x, \frac{1}{\sqrt{3}}\sqrt{1 - x^2}) = \frac{2}{3\sqrt{3}}(1 - x^2)^{3/2} + x^2(1 - x^2)
    \le \frac{7}{16} = 0.4375$, attained at $x = 1/2$.
* Global maximum analysis of $F_2(x, y)$ on $D_1$, proving that
  $\sup_{(x, y) \in D_1} F_2(x, y) = 1.6787106\ldots \in (1.678710, 1.678711)$.
* Theorem 2$(ii)$ (`norm_taylorHankelDet_three_one_le_hankelF2Max`): for every $f \in \mathcal{S}$,
  $|H_3(1)(f)| \le \sup_{D_1} F_2 = 1.6787106\ldots < 1.678711$, together with the literature
  comparison bound
  $4/9 \le \sup_{f \in \mathcal{S}} |H_3(1)(f)| \le \sup_{D_1} F_2 \le (32 + \sqrt{285}) / 15$
  of Theorem 1$(ii)$ (`sSup_norm_taylorHankelDet_three_one_bounds`).

## Main declarations

* `Papers.arxiv_2411_12378.hankelBoundF2_zero_right`,
  `Papers.arxiv_2411_12378.hankelBoundF2_zero_zero`,
  `Papers.arxiv_2411_12378.hankelBoundF2_one_zero`,
  `Papers.arxiv_2411_12378.hasDerivAt_hankelBoundF2_zero_right`,
  `Papers.arxiv_2411_12378.hankelBoundF2_partial_x_zero_right_lt_zero`,
  `Papers.arxiv_2411_12378.deriv_hankelBoundF2_zero_right_lt_zero`,
  `Papers.arxiv_2411_12378.hankelBoundF2_zero_right_le_zero_zero`: boundary analysis of $F_2$ on
  $y = 0$.
* `Papers.arxiv_2411_12378.hankelBoundF2_zero_left`,
  `Papers.arxiv_2411_12378.hankelBoundF2_zero_inv_sqrt_three`,
  `Papers.arxiv_2411_12378.hankelBoundF2_zero_inv_sqrt_three_ne_one_fourth`,
  `Papers.arxiv_2411_12378.hasDerivAt_hankelBoundF2_zero_left`,
  `Papers.arxiv_2411_12378.deriv_hankelBoundF2_zero_left_le_zero`,
  `Papers.arxiv_2411_12378.deriv_hankelBoundF2_zero_left_zero_ne_printed`,
  `Papers.arxiv_2411_12378.hankelBoundF2_zero_left_le_zero_zero`: boundary analysis of $F_2$ on
  $x = 0$ and sharp repairs of the two intermediate boundary-calculation slips (`main.tex:452,454`).
* `Papers.arxiv_2411_12378.hankelBoundF2_upper_boundary`,
  `Papers.arxiv_2411_12378.hankelBoundF2_upper_boundary_half`,
  `Papers.arxiv_2411_12378.hankelBoundF2_upper_boundary_le`: boundary analysis of $F_2$ on
  $y = \frac{1}{\sqrt{3}}\sqrt{1 - x^2}$.
* `Papers.arxiv_2411_12378.hankelBoundF2_le_on_D1`,
  `Papers.arxiv_2411_12378.hankelF2Max`,
  `Papers.arxiv_2411_12378.hankelF2Max_gt`,
  `Papers.arxiv_2411_12378.hankelF2Max_le`: global supremum of $F_2$ on $D_1$ in
  $(1.678710, 1.678711]$.
* `Papers.arxiv_2411_12378.norm_taylorHankelDet_three_one_le_hankelF2Max`,
  `Papers.arxiv_2411_12378.norm_taylorHankelDet_three_one_le_1678711`: Theorem 2$(ii)$.
* `Papers.arxiv_2411_12378.taylorHankelDet_three_one_rootTransformDisc_three_koebeFun`,
  `Papers.arxiv_2411_12378.sSup_norm_taylorHankelDet_three_one_bounds`: Theorem 1$(ii)$.
* `Papers.arxiv_2411_12378.not_forall_sum_four_oddGrunskyCoeff_typo`: counterexample to the
  printed duplicate-term inequality at `main.tex:282`.

## Source correspondence

In `main.tex`:

* `\label{19-th 1}` (lines 200–208, third-Hankel estimate):
  `taylorHankelDet_three_one_rootTransformDisc_three_koebeFun`,
  `sSup_norm_taylorHankelDet_three_one_bounds`.
* `\label{19-th 2}` (lines 213–219, part $(ii)$):
  `norm_taylorHankelDet_three_one_le_hankelF2Max`,
  `norm_taylorHankelDet_three_one_le_1678711`,
  `hankelF2Max_gt`, `hankelF2Max_le`.
* Line 282 intermediate display: `not_forall_sum_four_oddGrunskyCoeff_typo` (repaired by
  `sum_four_oddGrunskyCoeff_sq_le_one` in `Defs.lean`).
* Section 2, Part $(ii)$ (lines 425–468): `hankelBoundF2_zero_right`, `hankelBoundF2_one_zero`,
  `hasDerivAt_hankelBoundF2_zero_right`, `hankelBoundF2_partial_x_zero_right_lt_zero`,
  `deriv_hankelBoundF2_zero_right_lt_zero`, `hankelBoundF2_zero_right_le_zero_zero`,
  `hankelBoundF2_zero_left`, `hankelBoundF2_zero_inv_sqrt_three`,
  `hankelBoundF2_zero_inv_sqrt_three_ne_one_fourth`, `hasDerivAt_hankelBoundF2_zero_left`,
  `deriv_hankelBoundF2_zero_left_le_zero`, `deriv_hankelBoundF2_zero_left_zero_ne_printed`,
  `hankelBoundF2_zero_left_le_zero_zero`, `hankelBoundF2_upper_boundary`,
  `hankelBoundF2_upper_boundary_half`, `hankelBoundF2_upper_boundary_le`, `hankelBoundF2_le_on_D1`.

## Formalization notes

See `Papers/arxiv_2411_12378/README.md` (`## Formalization Notes`) for three minor repairable
intermediate slips in `main.tex` (lines 282, 452, and 454), all
formally disproved and sharply repaired here without affecting Theorems 1 or 2.
-/

public section

open Complex PaperLib.Complex Filter Metric Set

namespace Papers.arxiv_2411_12378

/-! ### Helper rational bounds on $2 / \sqrt{7}$ -/

private lemma two_div_sqrt_seven_gt : (7559289 / 10000000 : ℝ) < 2 / Real.sqrt 7 := by
  rw [lt_div_iff₀ (by positivity)]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma two_div_sqrt_seven_lt : 2 / Real.sqrt 7 < 1753 / 2319 := by
  rw [div_lt_iff₀ (by positivity)]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-! ### Boundary $y = 0$ of $D_1$ (`main.tex:442-447`) -/

/-- On the lower boundary $y = 0$,
$F_2(x, 0) = (\frac{2}{\sqrt{7}} + 2x^3)\sqrt{1 - x^2} + \frac{4}{5}(1 - x^2)$ (lines 443–445). -/
theorem hankelBoundF2_zero_right (x : ℝ) :
    hankelBoundF2 x 0 =
      (2 / Real.sqrt 7 + 2 * x ^ 3) * Real.sqrt (1 - x ^ 2) + 4 / 5 * (1 - x ^ 2) := by
  rw [hankelBoundF2_apply]
  have h0 : 1 - x ^ 2 - 3 * (0 : ℝ) ^ 2 = 1 - x ^ 2 := by ring
  rw [h0]
  ring

/-- Value of $F_2$ at $(0, 0)$: $F_2(0, 0) = \frac{2}{\sqrt{7}} + \frac{4}{5}$ (line 446). -/
theorem hankelBoundF2_zero_zero : hankelBoundF2 0 0 = 2 / Real.sqrt 7 + 4 / 5 := by
  rw [hankelBoundF2_zero_right]
  norm_num

/-- Value of $F_2$ at $(1, 0)$: $F_2(1, 0) = 0$ (line 446). -/
theorem hankelBoundF2_one_zero : hankelBoundF2 1 0 = 0 := by
  rw [hankelBoundF2_zero_right]
  norm_num

/-- Numerical enclosure $1.5559 < F_2(0, 0) < 1.5560$ (line 446). -/
theorem hankelBoundF2_zero_zero_bounds :
    15559 / 10000 < hankelBoundF2 0 0 ∧ hankelBoundF2 0 0 < 15560 / 10000 := by
  rw [hankelBoundF2_zero_zero]
  exact ⟨by linarith [two_div_sqrt_seven_gt], by linarith [two_div_sqrt_seven_lt]⟩

/-- Derivative of $x \mapsto F_2(x, 0)$ for $0 < x < 1$ (line 446):
$\frac{\partial F_2}{\partial x}(x, 0) =
-\frac{8}{5} x - \frac{x(\frac{2}{\sqrt{7}} + 8x^3 - 6x)}{\sqrt{1 - x^2}}$. -/
theorem hasDerivAt_hankelBoundF2_zero_right {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t ↦ hankelBoundF2 t 0)
      (-(8 / 5) * x - x * (2 / Real.sqrt 7 + 8 * x ^ 3 - 6 * x) / Real.sqrt (1 - x ^ 2)) x := by
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hrad_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr h1mx2
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1mx2.le
  have hr : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub h1
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2))
      (-(2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x :=
    hr.sqrt h1mx2.ne'
  have hpoly : HasDerivAt (fun t : ℝ ↦ 2 / Real.sqrt 7 + 2 * t ^ 3) (6 * x ^ 2) x := by
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3) (6 * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).const_mul (2 : ℝ) using 1
      ring
    simpa using (hasDerivAt_const x (2 / Real.sqrt 7)).fun_add h3
  have hterm2 : HasDerivAt (fun t : ℝ ↦ 4 / 5 * (1 - t ^ 2)) (-(8 / 5) * x) x := by
    convert hr.const_mul (4 / 5 : ℝ) using 1
    ring
  have h7_ne : Real.sqrt 7 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have htot := (hpoly.fun_mul hsqrt).fun_add hterm2
  convert htot using 1
  · ext t; exact hankelBoundF2_zero_right t
  · field_simp [hrad_ne, h7_ne]
    ring_nf
    rw [hsq]
    ring

/-- Strict negativity of $\frac{\partial F_2}{\partial x}(x, 0)$ for $0 < x < 1$ (line 446):
$-\frac{8}{5} x - \frac{x(\frac{2}{\sqrt{7}} + 8x^3 - 6x)}{\sqrt{1 - x^2}} < 0$. -/
theorem hankelBoundF2_partial_x_zero_right_lt_zero {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    -(8 / 5) * x - x * (2 / Real.sqrt 7 + 8 * x ^ 3 - 6 * x) / Real.sqrt (1 - x ^ 2) < 0 := by
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hrad_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1mx2
  have hc7 : (3 / 4 : ℝ) < 2 / Real.sqrt 7 := by linarith [two_div_sqrt_seven_gt]
  have hnum_pos : 0 < 8 / 5 * Real.sqrt (1 - x ^ 2) + (2 / Real.sqrt 7 + 8 * x ^ 3 - 6 * x) := by
    rcases le_or_gt x (4 / 5) with hle | hgt
    · have hquad : 1 - 5 / 8 * x ^ 2 ≤ Real.sqrt (1 - x ^ 2) := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [Real.sq_sqrt h1mx2.le]
        have : 1 - x ^ 2 - (1 - 5 / 8 * x ^ 2) ^ 2 =
            25 / 64 * x ^ 2 * (16 / 25 - x ^ 2) := by ring
        have hx2 : x ^ 2 ≤ 16 / 25 := by nlinarith
        nlinarith [sq_nonneg x]
      have hpoly : 0 < 8 / 5 * (1 - 5 / 8 * x ^ 2) + (3 / 4 + 8 * x ^ 3 - 6 * x) := by
        have hid : 8 / 5 * (1 - 5 / 8 * x ^ 2) + (3 / 4 + 8 * x ^ 3 - 6 * x) =
            (8 * x + 23 / 3) * (x - 13 / 24) ^ 2 + 1 / 24 * (1 - x) + 509 / 8640 := by ring
        rw [hid]
        positivity
      linarith
    · have hpoly : 0 < 3 / 4 + 8 * x ^ 3 - 6 * x := by
        have hid : 3 / 4 + 8 * x ^ 3 - 6 * x =
            2 * (2 * x - 1) ^ 2 * (x + 1) - 5 / 4 := by ring
        have h2x : (3 / 5 : ℝ) < 2 * x - 1 := by linarith
        have hx1' : (9 / 5 : ℝ) < x + 1 := by linarith
        have hsq : (3 / 5 : ℝ) ^ 2 < (2 * x - 1) ^ 2 := by nlinarith
        rw [hid]
        nlinarith
      linarith
  have hrew : -(8 / 5) * x - x * (2 / Real.sqrt 7 + 8 * x ^ 3 - 6 * x) / Real.sqrt (1 - x ^ 2) =
      -(x * (8 / 5 * Real.sqrt (1 - x ^ 2) + (2 / Real.sqrt 7 + 8 * x ^ 3 - 6 * x)) /
        Real.sqrt (1 - x ^ 2)) := by
    field_simp [hrad_pos.ne']
    ring
  rw [hrew]
  exact neg_lt_zero.mpr (div_pos (mul_pos hx0 hnum_pos) hrad_pos)

/-- Strict negativity of `deriv (fun t ↦ hankelBoundF2 t 0) x` for $0 < x < 1$ (line 446). -/
theorem deriv_hankelBoundF2_zero_right_lt_zero {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    deriv (fun t ↦ hankelBoundF2 t 0) x < 0 := by
  rw [(hasDerivAt_hankelBoundF2_zero_right hx0 hx1).deriv]
  exact hankelBoundF2_partial_x_zero_right_lt_zero hx0 hx1

/-- On the lower boundary $y = 0$, $0 \le x \le 1$,
$F_2(x, 0) \le F_2(0, 0) = \frac{2}{\sqrt{7}} + \frac{4}{5}$ (lines 443–447). -/
theorem hankelBoundF2_zero_right_le_zero_zero {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    hankelBoundF2 x 0 ≤ hankelBoundF2 0 0 := by
  have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (1 - x ^ 2) ≤ 1 - 1 / 2 * x ^ 2 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by nlinarith) ?_
    rw [Real.sq_sqrt h1mx2]
    nlinarith [sq_nonneg (x ^ 2)]
  have hc7 : (3 / 8 : ℝ) < 1 / Real.sqrt 7 := by
    have h := two_div_sqrt_seven_gt
    have h2 : (2 : ℝ) / Real.sqrt 7 = 2 * (1 / Real.sqrt 7) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 2 / Real.sqrt 7 + 2 * x ^ 3)
  have hdiff : 0 ≤ x ^ 2 * (1 / Real.sqrt 7 + 4 / 5 - 2 * x + x ^ 3) := by
    refine mul_nonneg (sq_nonneg x) ?_
    have hid : 3 / 8 + 4 / 5 - 2 * x + x ^ 3 =
        (x + 8 / 5) * (x - 4 / 5) ^ 2 + 2 / 25 * (1 - x) + 71 / 1000 := by ring
    have hpos : 0 ≤ (x + 8 / 5) * (x - 4 / 5) ^ 2 + 2 / 25 * (1 - x) + 71 / 1000 := by
      have : 0 ≤ 1 - x := by linarith
      positivity
    linarith
  have hexp : (2 / Real.sqrt 7 + 2 * x ^ 3) * (1 - 1 / 2 * x ^ 2) + 4 / 5 * (1 - x ^ 2) =
      2 / Real.sqrt 7 + 4 / 5 - x ^ 2 * (1 / Real.sqrt 7 + 4 / 5 - 2 * x + x ^ 3) := by ring
  rw [hankelBoundF2_zero_right, hankelBoundF2_zero_zero]
  linarith

/-! ### Boundary $x = 0$ of $D_1$ (`main.tex:449-456`) -/

/-- On the left boundary $x = 0$,
$F_2(0, y) = \frac{2}{\sqrt{7}}\sqrt{1 - 3y^2} + 2y^3 - \frac{12}{5}y^2 + \frac{4}{5}$
(lines 450–451). -/
theorem hankelBoundF2_zero_left (y : ℝ) :
    hankelBoundF2 0 y =
      2 / Real.sqrt 7 * Real.sqrt (1 - 3 * y ^ 2) + 2 * y ^ 3 - 12 / 5 * y ^ 2 + 4 / 5 := by
  rw [hankelBoundF2_apply]
  have h0 : 1 - (0 : ℝ) ^ 2 - 3 * y ^ 2 = 1 - 3 * y ^ 2 := by ring
  rw [h0]
  ring

/-- Sharp endpoint value on $x = 0$ (repairing `main.tex:452`):
$F_2(0, \frac{1}{\sqrt{3}}) = \frac{2}{3\sqrt{3}}$. -/
theorem hankelBoundF2_zero_inv_sqrt_three :
    hankelBoundF2 0 (1 / Real.sqrt 3) = 2 / (3 * Real.sqrt 3) := by
  rw [hankelBoundF2_zero_left]
  have hsq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hcube : (1 / Real.sqrt 3) ^ 3 = 1 / (3 * Real.sqrt 3) := by
    rw [pow_succ', hsq]
    ring
  have hrad : 1 - 3 * (1 / Real.sqrt 3) ^ 2 = 0 := by rw [hsq]; norm_num
  rw [hrad, Real.sqrt_zero, mul_zero, zero_add, hsq, hcube]
  ring

/-- Disproof of the printed endpoint value $F_2(0, \frac{1}{\sqrt{3}}) = \frac{1}{4}$ at
`main.tex:452`: the exact value is $\frac{2}{3\sqrt{3}} \neq \frac{1}{4}$. -/
theorem hankelBoundF2_zero_inv_sqrt_three_ne_one_fourth :
    hankelBoundF2 0 (1 / Real.sqrt 3) ≠ 1 / 4 := by
  rw [hankelBoundF2_zero_inv_sqrt_three]
  intro h
  have h3ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h8 : 8 = 3 * Real.sqrt 3 := by
    field_simp [h3ne] at h
    linarith
  have hsq := congrArg (· ^ 2) h8
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Sharp derivative on $x = 0$ for $1 - 3y^2 > 0$ (repairing `main.tex:454`):
$\frac{\partial F_2}{\partial y}(0, y) =
-\frac{6y}{\sqrt{7}\sqrt{1 - 3y^2}} - 6y(\frac{4}{5} - y)$. -/
theorem hasDerivAt_hankelBoundF2_zero_left {y : ℝ} (hy : 0 < 1 - 3 * y ^ 2) :
    HasDerivAt (fun s ↦ hankelBoundF2 0 s)
      (-(6 * y / (Real.sqrt 7 * Real.sqrt (1 - 3 * y ^ 2))) - 6 * y * (4 / 5 - y)) y := by
  have hrad_ne : Real.sqrt (1 - 3 * y ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hy
  have h7_ne : Real.sqrt 7 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hr : HasDerivAt (fun s : ℝ ↦ 1 - 3 * s ^ 2) (-(6 * y)) y := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * y) y := by
      convert (hasDerivAt_pow 2 y).const_mul (3 : ℝ) using 1
      ring
    simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub h1
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - 3 * s ^ 2))
      (-(6 * y) / (2 * Real.sqrt (1 - 3 * y ^ 2))) y :=
    hr.sqrt hy.ne'
  have h1 := hsqrt.const_mul (2 / Real.sqrt 7)
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 3) (6 * y ^ 2) y := by
    convert (hasDerivAt_pow 3 y).const_mul (2 : ℝ) using 1
    ring
  have h3 : HasDerivAt (fun s : ℝ ↦ 12 / 5 * s ^ 2) (24 / 5 * y) y := by
    convert (hasDerivAt_pow 2 y).const_mul (12 / 5 : ℝ) using 1
    ring
  have htot := ((h1.fun_add h2).fun_sub h3).fun_add (hasDerivAt_const y (4 / 5 : ℝ))
  convert htot using 1
  · ext s; exact hankelBoundF2_zero_left s
  · field_simp [hrad_ne, h7_ne]
    ring

/-- On $x = 0$, the corrected partial derivative satisfies
$\frac{\partial F_2}{\partial y}(0, y) \le 0$ for all $0 \le y < \frac{1}{\sqrt{3}}$
(lines 454–455). -/
theorem deriv_hankelBoundF2_zero_left_le_zero {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1 / Real.sqrt 3) :
    deriv (fun s ↦ hankelBoundF2 0 s) y ≤ 0 := by
  have hy_pos : 0 < 1 - 3 * y ^ 2 := by
    have hsq : y ^ 2 < (1 / Real.sqrt 3) ^ 2 := pow_lt_pow_left₀ hy1 hy0 two_ne_zero
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    linarith
  rw [(hasDerivAt_hankelBoundF2_zero_left hy_pos).deriv]
  have h3 : (5 / 4 : ℝ) < Real.sqrt 3 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hy_lt : y < 4 / 5 := by
    have hinv : 1 / Real.sqrt 3 < 4 / 5 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  have hterm1 : 0 ≤ 6 * y / (Real.sqrt 7 * Real.sqrt (1 - 3 * y ^ 2)) := by positivity
  have hterm2 : 0 ≤ 6 * y * (4 / 5 - y) := by nlinarith
  linarith

/-- Disproof of the printed derivative formula at `main.tex:454` (which omits the factor $y$ in the
first term): at $y = 0$, the actual derivative is $0$, whereas the printed formula evaluates to
$-6 / \sqrt{7} \neq 0$. -/
theorem deriv_hankelBoundF2_zero_left_zero_ne_printed :
    deriv (fun s ↦ hankelBoundF2 0 s) 0 ≠
      -(6 / Real.sqrt 7) * (1 / Real.sqrt (1 - 3 * (0 : ℝ) ^ 2)) - 6 * 0 * (4 / 5 - 0) := by
  have hd := (hasDerivAt_hankelBoundF2_zero_left (y := 0) (by norm_num)).deriv
  rw [hd]
  have h7ne : Real.sqrt 7 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp only [mul_zero, zero_div, sub_zero, neg_zero, sq, Real.sqrt_one, div_one, mul_one]
  intro h
  have : (6 : ℝ) / Real.sqrt 7 = 0 := by linarith
  exact (div_ne_zero (by norm_num) h7ne) this

/-- On the left boundary $x = 0$, $0 \le y \le 1/\sqrt{3}$,
$F_2(0, y) \le F_2(0, 0) = \frac{2}{\sqrt{7}} + \frac{4}{5}$ (lines 455–456). -/
theorem hankelBoundF2_zero_left_le_zero_zero {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / Real.sqrt 3) : hankelBoundF2 0 y ≤ hankelBoundF2 0 0 := by
  have hy_sq : y ^ 2 ≤ 1 / 3 := by
    have hsq : y ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := pow_le_pow_left₀ hy0 hy1 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hsqrt : Real.sqrt (1 - 3 * y ^ 2) ≤ 1 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [Real.sq_sqrt (by linarith), one_pow]
    linarith [sq_nonneg y]
  have h3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hy_le_one : y ≤ 1 := hy1.trans (div_le_one_of_le₀ h3 (by positivity))
  have hy_cubic : 2 * y ^ 3 - 12 / 5 * y ^ 2 ≤ 0 := by
    have : 2 * y ^ 3 - 12 / 5 * y ^ 2 = -2 * y ^ 2 * (6 / 5 - y) := by ring
    rw [this]
    nlinarith [sq_nonneg y]
  have hmul := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 2 / Real.sqrt 7)
  rw [hankelBoundF2_zero_left, hankelBoundF2_zero_zero]
  linarith

/-! ### Boundary $y = \frac{1}{\sqrt{3}}\sqrt{1 - x^2}$ of $D_1$ (`main.tex:458-461`) -/

/-- On the upper boundary $y = \frac{1}{\sqrt{3}}\sqrt{1 - x^2}$ ($0 \le x \le 1$),
$F_2(x, \frac{1}{\sqrt{3}}\sqrt{1 - x^2}) = \frac{2}{3\sqrt{3}}(\sqrt{1 - x^2})^3 + x^2(1 - x^2)$
(line 459). -/
theorem hankelBoundF2_upper_boundary {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    hankelBoundF2 x (1 / Real.sqrt 3 * Real.sqrt (1 - x ^ 2)) =
      2 / (3 * Real.sqrt 3) * (Real.sqrt (1 - x ^ 2)) ^ 3 + x ^ 2 * (1 - x ^ 2) := by
  have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hysq : (1 / Real.sqrt 3 * Real.sqrt (1 - x ^ 2)) ^ 2 = 1 / 3 * (1 - x ^ 2) := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h1mx2]
  have hycube : (1 / Real.sqrt 3 * Real.sqrt (1 - x ^ 2)) ^ 3 =
      1 / (3 * Real.sqrt 3) * (Real.sqrt (1 - x ^ 2)) ^ 3 := by
    have h3 : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
      rw [pow_succ', Real.sq_sqrt (by norm_num)]; ring
    rw [mul_pow, div_pow, one_pow, h3]
  have hrad : 1 - x ^ 2 - 3 * (1 / Real.sqrt 3 * Real.sqrt (1 - x ^ 2)) ^ 2 = 0 := by
    rw [hysq]; ring
  rw [hankelBoundF2_apply, hrad, Real.sqrt_zero, mul_zero, zero_add, hysq, hycube]
  ring

/-- At $x = 1/2$, the upper-boundary value is $F_2(1/2, 1/2) = 7 / 16 = 0.4375$ (line 460). -/
theorem hankelBoundF2_upper_boundary_half :
    hankelBoundF2 (1 / 2) (1 / Real.sqrt 3 * Real.sqrt (1 - (1 / 2) ^ 2)) = 7 / 16 := by
  rw [hankelBoundF2_upper_boundary (by norm_num) (by norm_num)]
  have hrad : (1 : ℝ) - (1 / 2) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h3 : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
    rw [pow_succ', Real.sq_sqrt (by norm_num)]; ring
  have h3ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [hrad, Real.sqrt_sq (by positivity), div_pow, h3]
  field_simp [h3ne]
  norm_num

/-- On the upper boundary $y = \frac{1}{\sqrt{3}}\sqrt{1 - x^2}$ ($0 \le x \le 1$),
$F_2(x, \frac{1}{\sqrt{3}}\sqrt{1 - x^2}) \le 7 / 16 = 0.4375$ (line 461). -/
theorem hankelBoundF2_upper_boundary_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    hankelBoundF2 x (1 / Real.sqrt 3 * Real.sqrt (1 - x ^ 2)) ≤ 7 / 16 := by
  rw [hankelBoundF2_upper_boundary hx0 hx1]
  have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  let s : ℝ := Real.sqrt (1 - x ^ 2)
  have hs_pos : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1mx2
  have hx2 : x ^ 2 = 1 - s ^ 2 := by linarith
  have h3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_cube : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
    rw [pow_succ', h3_sq]; ring
  have h3_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hid : 7 / 16 - (2 / (3 * Real.sqrt 3) * s ^ 3 + x ^ 2 * (1 - x ^ 2)) =
      (s - Real.sqrt 3 / 2) ^ 2 * (s ^ 2 + 7 / (3 * Real.sqrt 3) * s + 7 / 12) := by
    rw [hx2]
    field_simp [h3_ne]
    linear_combination (2304 * s ^ 3 + 36 * Real.sqrt 3 * s ^ 2) * h3_sq -
      (612 * s ^ 2 + 336) * h3_cube
  have hnonneg : 0 ≤ 7 / 16 - (2 / (3 * Real.sqrt 3) * s ^ 3 + x ^ 2 * (1 - x ^ 2)) := by
    rw [hid]
    positivity
  linarith

/-! ### Global maximum of $F_2$ on $D_1$ and Theorems 1$(ii)$ and 2$(ii)$ (`main.tex:460-468`) -/

/-- For every $(x, y) \in D_1$, $F_2(x, y) \le 1678711 / 1000000$ (lines 465–467). -/
theorem hankelBoundF2_le_on_D1 {x y : ℝ} (hxy : (x, y) ∈ hankelDomainD1) :
    hankelBoundF2 x y ≤ 1678711 / 1000000 := by
  have hrad : 0 ≤ 1 - x ^ 2 - 3 * y ^ 2 :=
    sub_sq_sub_three_mul_sq_nonneg_of_mem_hankelDomainD1 hxy
  rw [mem_hankelDomainD1_iff] at hxy
  rcases hxy with ⟨hx0, hx1, hy0, hy1⟩
  let t : ℝ := Real.sqrt (1 - x ^ 2 - 3 * y ^ 2)
  have ht_pos : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = 1 - x ^ 2 - 3 * y ^ 2 := Real.sq_sqrt hrad
  have ht_le_one : t ≤ 1 :=
    Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg x, sq_nonneg y])
  have hc7 : 2 / Real.sqrt 7 ≤ 1753 / 2319 := two_div_sqrt_seven_lt.le
  have hy_le : y ≤ 3 / 5 := by
    have h1 : y ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
  rcases le_or_gt x (1 / 4) with hx_small | hx_large
  · have ht_quad : t ≤ 1 - 1 / 2 * x ^ 2 - 3 / 2 * y ^ 2 := by
      have : 1 - 1 / 2 * x ^ 2 - 3 / 2 * y ^ 2 - t = (t - 1) ^ 2 / 2 := by
        linear_combination -ht_sq / 2
      nlinarith [sq_nonneg (t - 1)]
    have h1 : (2 / Real.sqrt 7 + 4 * x * y + 2 * x ^ 3) * t ≤
        1753 / 2319 * (1 - 1 / 2 * x ^ 2 - 3 / 2 * y ^ 2) + 4 * x * y + 2 * x ^ 3 := by
      have ha : 2 / Real.sqrt 7 * t ≤ 1753 / 2319 * (1 - 1 / 2 * x ^ 2 - 3 / 2 * y ^ 2) := by
        calc 2 / Real.sqrt 7 * t ≤ 1753 / 2319 * t :=
              mul_le_mul_of_nonneg_right hc7 ht_pos
          _ ≤ 1753 / 2319 * (1 - 1 / 2 * x ^ 2 - 3 / 2 * y ^ 2) :=
              mul_le_mul_of_nonneg_left ht_quad (by norm_num)
      have hb : (4 * x * y + 2 * x ^ 3) * t ≤ 4 * x * y + 2 * x ^ 3 := by
        simpa using mul_le_mul_of_nonneg_left ht_le_one (by positivity : 0 ≤ 4 * x * y + 2 * x ^ 3)
      linarith
    have hx2_le : x ^ 2 ≤ 1 / 16 := by nlinarith
    have hid : 1678711 / 1000000 -
        (1753 / 2319 * (1 - 1 / 2 * x ^ 2 - 3 / 2 * y ^ 2) + 4 * x * y + 2 * x ^ 3 +
          3 * x ^ 2 * y ^ 2 + 2 * y ^ 3 + 4 / 5 - 4 / 5 * x ^ 2 - 12 / 5 * y ^ 2) =
        2 * (y - x) ^ 2 + 2 * x ^ 2 * (1 / 4 - x) + 3 * y ^ 2 * (1 / 16 - x ^ 2) +
          2 * y ^ 2 * (3 / 5 - y) + 9053 / 61840 * y ^ 2 +
          15329 / 11595 * (1 / 16 - x ^ 2) + 93118309 / 2319000000 := by ring
    have hrem : 0 ≤ 1678711 / 1000000 -
        (1753 / 2319 * (1 - 1 / 2 * x ^ 2 - 3 / 2 * y ^ 2) + 4 * x * y + 2 * x ^ 3 +
          3 * x ^ 2 * y ^ 2 + 2 * y ^ 3 + 4 / 5 - 4 / 5 * x ^ 2 - 12 / 5 * y ^ 2) := by
      rw [hid]
      have : 0 ≤ 1 / 4 - x := by linarith
      have : 0 ≤ 1 / 16 - x ^ 2 := by linarith
      have : 0 ≤ 3 / 5 - y := by linarith
      positivity
    rw [hankelBoundF2_apply]
    change (2 / Real.sqrt 7 + 4 * x * y + 2 * x ^ 3) * t + 4 / 5 - 4 / 5 * x ^ 2 -
      12 / 5 * y ^ 2 + 3 * x ^ 2 * y ^ 2 + 2 * y ^ 3 ≤ 1678711 / 1000000
    linarith
  · let T : ℝ := ((62 / 85) ^ 2 + 1 - x ^ 2 - 3 * y ^ 2) / (2 * (62 / 85))
    have ht_T : t ≤ T := by
      have hT : T - t = (t - 62 / 85) ^ 2 / (2 * (62 / 85)) := by
        dsimp [T]
        linear_combination -85 / 124 * ht_sq
      have : 0 ≤ T - t := by rw [hT]; positivity
      linarith
    have h1 : (2 / Real.sqrt 7 + 4 * x * y + 2 * x ^ 3) * t ≤
        (1753 / 2319 + 4 * x * y + 2 * x ^ 3) * T := by
      calc (2 / Real.sqrt 7 + 4 * x * y + 2 * x ^ 3) * t
          ≤ (1753 / 2319 + 4 * x * y + 2 * x ^ 3) * t :=
            mul_le_mul_of_nonneg_right (by linarith) ht_pos
        _ ≤ (1753 / 2319 + 4 * x * y + 2 * x ^ 3) * T :=
            mul_le_mul_of_nonneg_left ht_T (by positivity)
    let A : ℝ := -(3 * x ^ 2 - 12 / 5 - 3 * (1753 / 2319 + 2 * x ^ 3) / (2 * (62 / 85)) +
      (2 - 6 * x / (62 / 85)) * (2 * (13 / 63)))
    let B : ℝ := 4 * x * ((62 / 85) ^ 2 + 1 - x ^ 2) / (2 * (62 / 85)) -
      (2 - 6 * x / (62 / 85)) * (13 / 63) ^ 2
    let C : ℝ := (1753 / 2319 + 2 * x ^ 3) * ((62 / 85) ^ 2 + 1 - x ^ 2) / (2 * (62 / 85)) +
      4 / 5 * (1 - x ^ 2)
    let Q : ℝ := -A * y ^ 2 + B * y + C
    have hQ_ge : (1753 / 2319 + 4 * x * y + 2 * x ^ 3) * T + 3 * x ^ 2 * y ^ 2 + 2 * y ^ 3 +
        4 / 5 - 4 / 5 * x ^ 2 - 12 / 5 * y ^ 2 ≤ Q := by
      have hid : Q - ((1753 / 2319 + 4 * x * y + 2 * x ^ 3) * T + 3 * x ^ 2 * y ^ 2 +
          2 * y ^ 3 + 4 / 5 - 4 / 5 * x ^ 2 - 12 / 5 * y ^ 2) =
          (6 * x / (62 / 85) - 2) * y * (y - 13 / 63) ^ 2 := by
        dsimp [Q, A, B, C, T]
        ring
      have hpos : 0 ≤ (6 * x / (62 / 85) - 2) * y * (y - 13 / 63) ^ 2 := by
        have : 0 ≤ 6 * x / (62 / 85) - 2 := by linarith
        positivity
      linarith
    have hA_pos : 0 < A := by
      have hid : A = 255 / 62 * x ^ 3 + 3 * x * (1 - x) + 257 / 651 * x +
          94479167 / 30193380 := by
        dsimp [A]
        ring
      rw [hid]
      have : 0 ≤ 1 - x := by linarith
      positivity
    have hD_pos : 0 ≤ 4 * A * (1678711 / 1000000 - Q) := by
      have hid : 4 * A * (1678711 / 1000000 - Q) =
          (2 * A * y - B) ^ 2 +
          (x - 7 / 12) ^ 2 *
            (21675 / 961 * x ^ 6 + 18955 / 1922 * x ^ 5 +
              6336947 / 322896 * x ^ 3 * (1 - x) +
              578334896203 / 31823822520 * x ^ 3 +
              74597585652077 / 2376178748160 * x ^ 2 +
              1307457721761362449 / 80196032750400000 * x +
              1989489319107984499080173 / 18590021010819832896000000) +
          3 * (x - 2109 / 3620) ^ 2 +
          4076789928045544927591459 / 4715052993564917771658240000000 * (1 - x) +
          567170237834267482847851 / 1228291115970692864885760000000 * x := by
        dsimp [Q, A, B, C]
        ring
      rw [hid]
      have : 0 ≤ 1 - x := by linarith
      positivity
    have hQ_le : Q ≤ 1678711 / 1000000 := by nlinarith
    rw [hankelBoundF2_apply]
    change (2 / Real.sqrt 7 + 4 * x * y + 2 * x ^ 3) * t + 4 / 5 - 4 / 5 * x ^ 2 -
      12 / 5 * y ^ 2 + 3 * x ^ 2 * y ^ 2 + 2 * y ^ 3 ≤ 1678711 / 1000000
    linarith

/-- The supremum $\sup_{(x, y) \in D_1} F_2(x, y) = 1.6787106\ldots$ of $F_2$ over $D_1$
(lines 466–467). -/
noncomputable def hankelF2Max : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ hankelBoundF2 p.1 p.2) '' hankelDomainD1)

@[simp]
theorem hankelF2Max_def :
    hankelF2Max = sSup ((fun p : ℝ × ℝ ↦ hankelBoundF2 p.1 p.2) '' hankelDomainD1) := by rfl

/-- For every $(x, y) \in D_1$, $F_2(x, y) \le \text{hankelF2Max}$. -/
theorem hankelBoundF2_le_hankelF2Max_on_D1 {x y : ℝ} (hxy : (x, y) ∈ hankelDomainD1) :
    hankelBoundF2 x y ≤ hankelF2Max := by
  rw [hankelF2Max_def]
  refine le_csSup ⟨1678711 / 1000000, ?_⟩ ⟨(x, y), hxy, rfl⟩
  rintro _ ⟨⟨u, v⟩, huv, rfl⟩
  exact hankelBoundF2_le_on_D1 huv

/-- Upper bound $\text{hankelF2Max} \le 1.678711$ (lines 466–467). -/
theorem hankelF2Max_le : hankelF2Max ≤ 1678711 / 1000000 := by
  rw [hankelF2Max_def]
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ hankelDomainD1 := by
    rw [mem_hankelDomainD1_iff]
    exact ⟨le_rfl, zero_le_one, le_rfl, by positivity⟩
  refine csSup_le ⟨hankelBoundF2 0 0, ⟨(0, 0), h00, rfl⟩⟩ ?_
  rintro _ ⟨⟨u, v⟩, huv, rfl⟩
  exact hankelBoundF2_le_on_D1 huv

/-- Lower bound $1.678710 < \text{hankelF2Max}$ (witnessed at $(7/12, 13/63) \in D_1$,
lines 465–467). -/
theorem hankelF2Max_gt : (1678710 / 1000000 : ℝ) < hankelF2Max := by
  have hmem : ((7 / 12 : ℝ), (13 / 63 : ℝ)) ∈ hankelDomainD1 := by
    rw [mem_hankelDomainD1_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have ht : (7293711 / 10000000 : ℝ) <
      Real.sqrt (1 - (7 / 12 : ℝ) ^ 2 - 3 * (13 / 63 : ℝ) ^ 2) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hc7 := two_div_sqrt_seven_gt
  have hval : (1678710 / 1000000 : ℝ) < hankelBoundF2 (7 / 12) (13 / 63) := by
    rw [hankelBoundF2_apply]
    nlinarith
  exact hval.trans_le (hankelBoundF2_le_hankelF2Max_on_D1 hmem)

/-- **Theorem 2$(ii)$** (`\label{19-th 2}`, lines 213–218 and 467–468): for every normalized
univalent function $f \in \mathcal{S}$,
$|H_3(1)(f)| \le \text{hankelF2Max} = 1.6787106\ldots$. -/
theorem norm_taylorHankelDet_three_one_le_hankelF2Max {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorHankelDet f 3 1‖ ≤ hankelF2Max :=
  (norm_taylorHankelDet_three_one_le_hankelBoundF2 hf).trans
    (hankelBoundF2_le_hankelF2Max_on_D1 (mem_hankelDomainD1_oddGrunskyCoeff hf))

/-- Numerical form of **Theorem 2$(ii)$**: for every $f \in \mathcal{S}$,
$|H_3(1)(f)| \le 1.678711$. -/
theorem norm_taylorHankelDet_three_one_le_1678711 {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorHankelDet f 3 1‖ ≤ 1678711 / 1000000 :=
  (norm_taylorHankelDet_three_one_le_hankelF2Max hf).trans hankelF2Max_le

/-- For the 3-fold symmetric Koebe root transform $f_3(z) = z / (1 - z^3)^{2/3} \in \mathcal{S}$,
$H_3(1)(f_3) = -4 / 9$ and $|H_3(1)(f_3)| = 4 / 9$. -/
theorem taylorHankelDet_three_one_rootTransformDisc_three_koebeFun :
    taylorHankelDet (rootTransformDisc 3 koebeFun) 3 1 = -4 / 9 := by
  have hk : IsSchlicht koebeFun := isSchlicht_koebeFun
  have hf3 : IsSchlicht (rootTransformDisc 3 koebeFun) :=
    PaperLib.Complex.IsSchlicht.isSchlicht_rootTransformDisc hk (by norm_num)
  have hne : ∀ z ∈ ball (0 : ℂ) 1, dslope koebeFun 0 z ≠ 0 := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hk.isNormalizedAnalytic.dslope_zero]; exact one_ne_zero
    · rw [hk.isNormalizedAnalytic.dslope_eq_div hz0]
      exact div_ne_zero
        (fun hfz ↦ hz0 (hk.injOn hz (mem_ball_self one_pos) (hfz.trans hk.map_zero.symm))) hz0
  have ha2 : taylorCoeffZero (rootTransformDisc 3 koebeFun) 2 = 0 :=
    taylorCoeffZero_rootTransformDisc_eq_zero_of_mod_ne (by norm_num) hk.isNormalizedAnalytic hne
      (by norm_num)
  have ha3 : taylorCoeffZero (rootTransformDisc 3 koebeFun) 3 = 0 :=
    taylorCoeffZero_rootTransformDisc_eq_zero_of_mod_ne (by norm_num) hk.isNormalizedAnalytic hne
      (by norm_num)
  have ha4 : taylorCoeffZero (rootTransformDisc 3 koebeFun) 4 = 2 / 3 := by
    have h := taylorCoeffZero_rootTransformDisc_add_one (by norm_num : 1 ≤ 3)
      hk.isNormalizedAnalytic hne
    rw [taylorCoeffZero_koebeFun 2] at h
    linear_combination h
  have ha5 : taylorCoeffZero (rootTransformDisc 3 koebeFun) 5 = 0 :=
    taylorCoeffZero_rootTransformDisc_eq_zero_of_mod_ne (by norm_num) hk.isNormalizedAnalytic hne
      (by norm_num)
  rw [taylorHankelDet_three_one hf3.isNormalizedAnalytic, ha2, ha3, ha4, ha5]
  norm_num

/-- **Theorem 1$(ii)$** (`\label{19-th 1}`, lines 200–208) improved by Theorem 2$(ii)$: the sharp
upper bound $B = \sup_{f \in \mathcal{S}} |H_3(1)(f)|$ satisfies
$4 / 9 \le B \le \text{hankelF2Max} \le (32 + \sqrt{285}) / 15$. -/
theorem sSup_norm_taylorHankelDet_three_one_bounds :
    4 / 9 ≤ sSup ((fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 3 1‖) '' {f | IsSchlicht f}) ∧
      sSup ((fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 3 1‖) '' {f | IsSchlicht f}) ≤ hankelF2Max ∧
      hankelF2Max ≤ (32 + Real.sqrt 285) / 15 := by
  let S : Set ℝ := (fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 3 1‖) '' {f | IsSchlicht f}
  have hbdd : BddAbove S := ⟨hankelF2Max, by
    rintro _ ⟨f, hf, rfl⟩
    exact norm_taylorHankelDet_three_one_le_hankelF2Max hf⟩
  have hf3_mem : (4 / 9 : ℝ) ∈ S :=
    ⟨rootTransformDisc 3 koebeFun,
      PaperLib.Complex.IsSchlicht.isSchlicht_rootTransformDisc isSchlicht_koebeFun (by norm_num),
      by
      dsimp
      rw [taylorHankelDet_three_one_rootTransformDisc_three_koebeFun]
      norm_num⟩
  have h285 : (16 : ℝ) ≤ Real.sqrt 285 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨le_csSup hbdd hf3_mem, csSup_le ⟨4 / 9, hf3_mem⟩ ?_,
    by linarith [hankelF2Max_le, h285]⟩
  rintro _ ⟨f, hf, rfl⟩
  exact norm_taylorHankelDet_three_one_le_hankelF2Max hf

/-- Counterexample to the literal printed display at `main.tex:282`,
$|\omega_{11}|^2 + 3|\omega_{13}|^2 + 5|\omega_{15}|^2 + 7|\omega_{15}|^2 \le 1$
(which repeats $|\omega_{15}|^2$ in place of $|\omega_{17}|^2$; repaired by
`sum_four_oddGrunskyCoeff_sq_le_one`): for the 3-fold symmetric Koebe transform
$f_3(z) = z / (1 - z^3)^{2/3} \in \mathcal{S}$, $\omega_{11} = \omega_{13} = 0$ and
$\omega_{15} = 1 / 3$, so the left-hand side equals $4 / 3 > 1$. -/
theorem not_forall_sum_four_oddGrunskyCoeff_typo :
    ¬ ∀ f : ℂ → ℂ, IsSchlicht f →
      ‖oddGrunskyCoeff f 1 1‖ ^ 2 + 3 * ‖oddGrunskyCoeff f 1 3‖ ^ 2 +
        5 * ‖oddGrunskyCoeff f 1 5‖ ^ 2 + 7 * ‖oddGrunskyCoeff f 1 5‖ ^ 2 ≤ 1 := by
  intro hall
  let f3 : ℂ → ℂ := rootTransformDisc 3 koebeFun
  have hk : IsSchlicht koebeFun := isSchlicht_koebeFun
  have hf3 : IsSchlicht f3 :=
    PaperLib.Complex.IsSchlicht.isSchlicht_rootTransformDisc hk (by norm_num)
  have hne : ∀ z ∈ ball (0 : ℂ) 1, dslope koebeFun 0 z ≠ 0 := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hk.isNormalizedAnalytic.dslope_zero]; exact one_ne_zero
    · rw [hk.isNormalizedAnalytic.dslope_eq_div hz0]
      exact div_ne_zero
        (fun hfz ↦ hz0 (hk.injOn hz (mem_ball_self one_pos) (hfz.trans hk.map_zero.symm))) hz0
  have ha2 : taylorCoeffZero f3 2 = 0 :=
    taylorCoeffZero_rootTransformDisc_eq_zero_of_mod_ne (by norm_num) hk.isNormalizedAnalytic hne
      (by norm_num)
  have ha3 : taylorCoeffZero f3 3 = 0 :=
    taylorCoeffZero_rootTransformDisc_eq_zero_of_mod_ne (by norm_num) hk.isNormalizedAnalytic hne
      (by norm_num)
  have ha4 : taylorCoeffZero f3 4 = 2 / 3 := by
    have h := taylorCoeffZero_rootTransformDisc_add_one (by norm_num : 1 ≤ 3)
      hk.isNormalizedAnalytic hne
    rw [taylorCoeffZero_koebeFun 2] at h
    linear_combination h
  have hw11 : oddGrunskyCoeff f3 1 1 = 0 := by
    have h := taylorCoeffZero_two_eq_oddGrunskyCoeff hf3
    rw [ha2] at h
    linear_combination -(1 / 2 : ℂ) * h
  have hw13 : oddGrunskyCoeff f3 1 3 = 0 := by
    have h := taylorCoeffZero_three_eq_oddGrunskyCoeff hf3
    rw [ha3, hw11] at h
    linear_combination -(1 / 2 : ℂ) * h
  have hw15 : oddGrunskyCoeff f3 1 5 = 1 / 3 := by
    have h := taylorCoeffZero_four_eq_oddGrunskyCoeff_one_five hf3
    rw [ha4, hw11, hw13] at h
    linear_combination -(1 / 2 : ℂ) * h
  have hineq := hall f3 hf3
  rw [hw11, hw13, hw15] at hineq
  norm_num at hineq

end Papers.arxiv_2411_12378
