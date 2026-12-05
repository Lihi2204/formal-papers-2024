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

public import Papers.arxiv_2411_12378.GrunskyIdentities

/-!
# Second Hankel Determinant Bound $|H_2(2)| \le 1.3614\ldots$ for the Class $\mathcal{S}$

This module formalizes Section 2, Part $(i)$ (`main.tex`, lines 309–359) and the second-Hankel
statements of Theorems 1 and 2 (`\label{19-th 1}` and `\label{19-th 2}`):

* Interior critical point analysis of $F_1(x, y)$ on $D_1$, showing that the unique interior
  stationary point is $(x_1, y_1) = (\sqrt{11/30}, \frac{1}{30}\sqrt{281/2})$ with value
  $F_1(x_1, y_1) = 1079/900 = 1.19888\ldots$.
* Boundary analysis of $F_1(x, y)$ on $\partial D_1$:
  - On $y = 0$, $0 \le x \le 1$: $F_1(x, 0) = \frac{4}{\sqrt{5}} x \sqrt{1 - x^2} + x^4$ attains its
    unique maximum at the root $x_0 = 0.91810738\ldots \in (0, 1)$ of
    $5x^8 - 5x^6 + 4x^4 - 4x^2 + 1 = 0$, with maximum value
    $F_1(x_0, 0) = 1.3614356\ldots \in (1.3614356, 1.3614357)$.
  - On $x = 0$, $0 \le y \le 1/\sqrt{3}$: $F_1(0, y) = 4y^2 \le 4/3 = 1.333\ldots$.
  - On $y = \frac{1}{\sqrt{3}}\sqrt{1 - x^2}$, $0 \le x \le 1$:
    $F_1(x, \frac{1}{\sqrt{3}}\sqrt{1 - x^2}) = \frac{1}{3}(3x^4 - 4x^2 + 4) \le 4/3$.
* Global maximum theorem `hankelBoundF1_le_hankelF1Max_on_D1`: for all $(x, y) \in D_1$,
  $F_1(x, y) \le F_1(x_0, 0)$.
* Theorem 2$(i)$ (`norm_taylorHankelDet_two_two_le_hankelF1Max`): for every $f \in \mathcal{S}$,
  $|H_2(2)| \le F_1(x_0, 0) = 1.3614\ldots < 1.3615$, together with the literature comparison bound
  $1 \le \sup_{f \in \mathcal{S}} |H_2(2)| \le F_1(x_0, 0) \le 11/3$ of Theorem 1$(i)$
  (`sSup_norm_taylorHankelDet_two_two_bounds`).

## Main declarations

* `Papers.arxiv_2411_12378.hankelF1CritX`, `Papers.arxiv_2411_12378.hankelF1CritY`,
  `Papers.arxiv_2411_12378.mem_hankelDomainD1_crit`,
  `Papers.arxiv_2411_12378.hankelBoundF1_crit_eq`,
  `Papers.arxiv_2411_12378.hasDerivAt_hankelBoundF1_crit`,
  `Papers.arxiv_2411_12378.eq_hankelF1Crit_of_partials_eq_zero`: unique interior critical point
  $(x_1, y_1) \in D_1$ and $F_1(x_1, y_1) = 1079/900$.
* `Papers.arxiv_2411_12378.hankelF1BoundaryPoly`, `Papers.arxiv_2411_12378.hankelF1OptX`,
  `Papers.arxiv_2411_12378.hankelF1Max`,
  `Papers.arxiv_2411_12378.hasDerivAt_hankelBoundF1_zero_right_optX`,
  `Papers.arxiv_2411_12378.hankelBoundF1_zero_right_le_hankelF1Max`: root
  $x_0 = 0.91810738\ldots$ of $5x^8 - 5x^6 + 4x^4 - 4x^2 + 1 = 0$ and maximum
  $F_1(x, 0) \le F_1(x_0, 0) = 1.3614356\ldots$.
* `Papers.arxiv_2411_12378.hankelBoundF1_zero_left_le`,
  `Papers.arxiv_2411_12378.hankelBoundF1_upper_boundary`,
  `Papers.arxiv_2411_12378.hankelBoundF1_upper_boundary_le`: bounds on the other two boundary arcs
  of $D_1$.
* `Papers.arxiv_2411_12378.hankelBoundF1_le_hankelF1Max_on_D1`: global bound
  $F_1(x, y) \le F_1(x_0, 0)$ on $D_1$.
* `Papers.arxiv_2411_12378.norm_taylorHankelDet_two_two_le_hankelF1Max`,
  `Papers.arxiv_2411_12378.norm_taylorHankelDet_two_two_lt_13614357`: Theorem 2$(i)$.
* `Papers.arxiv_2411_12378.taylorHankelDet_two_two_koebeFun`,
  `Papers.arxiv_2411_12378.sSup_norm_taylorHankelDet_two_two_bounds`: Theorem 1$(i)$.

## Source correspondence

In `main.tex`:

* `\label{19-th 1}` (lines 200–208, second-Hankel estimate): `taylorHankelDet_two_two_koebeFun`,
  `sSup_norm_taylorHankelDet_two_two_bounds`.
* `\label{19-th 2}` (lines 213–219, part $(i)$): `norm_taylorHankelDet_two_two_le_hankelF1Max`,
  `norm_taylorHankelDet_two_two_lt_13614357`, `hankelF1Max_gt`, `hankelF1Max_lt`.
* Section 2, Part $(i)$ (lines 329–359): `hankelF1CritX`, `hankelF1CritY`,
  `hankelBoundF1_crit_eq`, `hasDerivAt_hankelBoundF1_crit`,
  `eq_hankelF1Crit_of_partials_eq_zero`, `hankelF1BoundaryPoly`, `hankelF1OptX`, `hankelF1Max`,
  `hasDerivAt_hankelBoundF1_zero_right_optX`, `hankelBoundF1_zero_right_le_hankelF1Max`,
  `hankelBoundF1_zero_left_le`, `hankelBoundF1_upper_boundary`, `hankelBoundF1_upper_boundary_le`,
  `hankelBoundF1_le_hankelF1Max_on_D1`.

## Formalization Notes

None.
-/

public section

open Complex Filter Metric Set

namespace Papers.arxiv_2411_12378

/-! ### Interior critical point $(x_1, y_1)$ of $F_1$ on $D_1$ (`main.tex:337-340`) -/

/-- First coordinate $x_1 = \sqrt{11/30}$ of the unique interior critical point of $F_1$ on $D_1$
(line 338). -/
noncomputable def hankelF1CritX : ℝ := Real.sqrt (11 / 30)

@[simp]
theorem hankelF1CritX_def : hankelF1CritX = Real.sqrt (11 / 30) := by rfl

/-- Second coordinate $y_1 = \frac{1}{30}\sqrt{281/2}$ of the unique interior critical point of
$F_1$ on $D_1$ (line 338). -/
noncomputable def hankelF1CritY : ℝ := 1 / 30 * Real.sqrt (281 / 2)

@[simp]
theorem hankelF1CritY_def : hankelF1CritY = 1 / 30 * Real.sqrt (281 / 2) := by rfl

theorem hankelF1CritX_sq : hankelF1CritX ^ 2 = 11 / 30 := by
  rw [hankelF1CritX_def, Real.sq_sqrt (by norm_num)]

theorem hankelF1CritY_sq : hankelF1CritY ^ 2 = 281 / 1800 := by
  rw [hankelF1CritY_def, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem one_sub_critX_sq_sub_three_critY_sq :
    1 - hankelF1CritX ^ 2 - 3 * hankelF1CritY ^ 2 = 33 / 200 := by
  rw [hankelF1CritX_sq, hankelF1CritY_sq]
  norm_num

/-- The critical point $(x_1, y_1) = (\sqrt{11/30}, \frac{1}{30}\sqrt{281/2})$ lies in $D_1$. -/
theorem mem_hankelDomainD1_crit : (hankelF1CritX, hankelF1CritY) ∈ hankelDomainD1 := by
  rw [mem_hankelDomainD1_iff]
  refine ⟨by rw [hankelF1CritX_def]; positivity, ?_, by rw [hankelF1CritY_def]; positivity, ?_⟩
  · rw [hankelF1CritX_def, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [hankelF1CritY_def]
    have h1 : (1 / 30 * Real.sqrt (281 / 2)) ^ 2 ≤
        (1 / Real.sqrt 3 * Real.sqrt (1 - hankelF1CritX ^ 2)) ^ 2 := by
      rw [hankelF1CritX_sq, mul_pow, mul_pow, div_pow, div_pow,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1

/-- Value of $F_1$ at the interior critical point $(x_1, y_1)$ (line 340):
$F_1(x_1, y_1) = 1079 / 900 = 1.19888\ldots$. -/
theorem hankelBoundF1_crit_eq : hankelBoundF1 hankelF1CritX hankelF1CritY = 1079 / 900 := by
  have hsq : hankelF1CritX ^ 4 = (hankelF1CritX ^ 2) ^ 2 := by ring
  have hprod : Real.sqrt (11 / 30) * Real.sqrt (33 / 200) = 11 / 100 * Real.sqrt 5 := by
    have h1 : (11 / 30 : ℝ) * (33 / 200) = (11 / 100) ^ 2 * 5 := by norm_num
    rw [← Real.sqrt_mul (by norm_num), h1, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have h5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [hankelBoundF1_apply, one_sub_critX_sq_sub_three_critY_sq, hsq, hankelF1CritX_sq,
    hankelF1CritY_sq, hankelF1CritX_def, mul_assoc (4 / Real.sqrt 5), hprod]
  field_simp [h5]
  norm_num

/-- Partial derivative $\frac{\partial F_1}{\partial x}(x, y)$ whenever $1 - x^2 - 3y^2 > 0$. -/
theorem hasDerivAt_hankelBoundF1_x {x y : ℝ} (hpos : 0 < 1 - x ^ 2 - 3 * y ^ 2) :
    HasDerivAt (fun t ↦ hankelBoundF1 t y)
      (4 * x ^ 3 +
        4 / Real.sqrt 5 *
          ((1 - 2 * x ^ 2 - 3 * y ^ 2) / Real.sqrt (1 - x ^ 2 - 3 * y ^ 2))) x := by
  have hr : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 - 3 * y ^ 2) (-(2 * x)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have h2 := ((hasDerivAt_const x (1 : ℝ)).fun_sub h1).fun_sub (hasDerivAt_const x (3 * y ^ 2))
    simpa using h2
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2 - 3 * y ^ 2))
      (-(2 * x) / (2 * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2))) x :=
    hr.sqrt hpos.ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ 4 / Real.sqrt 5 * t) (4 / Real.sqrt 5) x := by
    simpa using (hasDerivAt_id x).const_mul (4 / Real.sqrt 5)
  have hprod := hlin.fun_mul hsqrt
  have hpow4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
    simpa using (hasDerivAt_pow 4 x)
  have htot := (hprod.fun_add hpow4).fun_add (hasDerivAt_const x (4 * y ^ 2))
  have hrad_ne : Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have h5_ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) ^ 2 = 1 - x ^ 2 - 3 * y ^ 2 :=
    Real.sq_sqrt hpos.le
  convert htot using 1
  · ext t; exact hankelBoundF1_apply t y
  · field_simp [hrad_ne, h5_ne]
    linear_combination -4 * hsq

/-- Partial derivative $\frac{\partial F_1}{\partial y}(x, y)$ whenever $1 - x^2 - 3y^2 > 0$. -/
theorem hasDerivAt_hankelBoundF1_y {x y : ℝ} (hpos : 0 < 1 - x ^ 2 - 3 * y ^ 2) :
    HasDerivAt (fun s ↦ hankelBoundF1 x s)
      (y * (8 - 12 * x / (Real.sqrt 5 * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2)))) y := by
  have hr : HasDerivAt (fun s : ℝ ↦ 1 - x ^ 2 - 3 * s ^ 2) (-(6 * y)) y := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * y) y := by
      convert (hasDerivAt_pow 2 y).const_mul (3 : ℝ) using 1
      ring
    simpa using (hasDerivAt_const y (1 - x ^ 2)).fun_sub h1
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - x ^ 2 - 3 * s ^ 2))
      (-(6 * y) / (2 * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2))) y :=
    hr.sqrt hpos.ne'
  have hterm1 := hsqrt.const_mul (4 / Real.sqrt 5 * x)
  have hterm3 : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 2) (8 * y) y := by
    convert (hasDerivAt_pow 2 y).const_mul (4 : ℝ) using 1
    ring
  have htot := (hterm1.fun_add (hasDerivAt_const y (x ^ 4))).fun_add hterm3
  have hrad_ne : Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have h5_ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  convert htot using 1
  · ext s; exact hankelBoundF1_apply x s
  · field_simp [hrad_ne, h5_ne]
    ring

/-- At the interior critical point $(x_1, y_1)$, both partial-derivative expressions of $F_1$
(lines 337–338) vanish. -/
theorem hankelBoundF1_partials_crit_eq_zero :
    4 * hankelF1CritX ^ 3 +
        4 / Real.sqrt 5 *
          ((1 - 2 * hankelF1CritX ^ 2 - 3 * hankelF1CritY ^ 2) /
            Real.sqrt (1 - hankelF1CritX ^ 2 - 3 * hankelF1CritY ^ 2)) = 0 ∧
      hankelF1CritY *
        (8 - 12 * hankelF1CritX /
          (Real.sqrt 5 * Real.sqrt (1 - hankelF1CritX ^ 2 - 3 * hankelF1CritY ^ 2))) = 0 := by
  have hcube : hankelF1CritX ^ 3 = 11 / 30 * Real.sqrt (11 / 30) := by
    rw [pow_succ', hankelF1CritX_sq, hankelF1CritX_def]; ring
  have hrad : Real.sqrt (1 - hankelF1CritX ^ 2 - 3 * hankelF1CritY ^ 2) =
      3 / (2 * Real.sqrt 5) * Real.sqrt (11 / 30) := by
    rw [one_sub_critX_sq_sub_three_critY_sq]
    have h1 : (33 / 200 : ℝ) = (3 / 2) ^ 2 / 5 * (11 / 30) := by norm_num
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_sq (by norm_num)]
    ring
  have hx_ne : Real.sqrt (11 / 30) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h5_ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · have hnum : 1 - 2 * hankelF1CritX ^ 2 - 3 * hankelF1CritY ^ 2 = -121 / 600 := by
      rw [hankelF1CritX_sq, hankelF1CritY_sq]; norm_num
    rw [hcube, hnum, hrad]
    field_simp [hx_ne, h5_ne]
    rw [Real.sq_sqrt (by norm_num)]
    ring
  · rw [hrad, hankelF1CritX_def]
    have hpar : 8 - 12 * Real.sqrt (11 / 30) /
        (Real.sqrt 5 * (3 / (2 * Real.sqrt 5) * Real.sqrt (11 / 30))) = 0 := by
      field_simp [hx_ne, h5_ne]
      ring
    rw [hpar, mul_zero]

/-- At the interior critical point $(x_1, y_1)$, both actual partial derivatives
$\frac{\partial F_1}{\partial x}(x_1, y_1)$ and $\frac{\partial F_1}{\partial y}(x_1, y_1)$
vanish (lines 337–338). -/
theorem hasDerivAt_hankelBoundF1_crit :
    HasDerivAt (fun x ↦ hankelBoundF1 x hankelF1CritY) 0 hankelF1CritX ∧
      HasDerivAt (fun y ↦ hankelBoundF1 hankelF1CritX y) 0 hankelF1CritY := by
  have hpos : 0 < 1 - hankelF1CritX ^ 2 - 3 * hankelF1CritY ^ 2 := by
    rw [one_sub_critX_sq_sub_three_critY_sq]; norm_num
  have hzero := hankelBoundF1_partials_crit_eq_zero
  exact ⟨hzero.1 ▸ hasDerivAt_hankelBoundF1_x hpos, hzero.2 ▸ hasDerivAt_hankelBoundF1_y hpos⟩

/-- Uniqueness of the interior critical point of $F_1$ in $D_1$ (lines 337–338): any
$(x, y)$ with $x > 0$, $y > 0$, and $1 - x^2 - 3y^2 > 0$ where both partial derivatives of $F_1$
vanish must equal $(x_1, y_1) = (\sqrt{11/30}, \frac{1}{30}\sqrt{281/2})$. -/
theorem eq_hankelF1Crit_of_partials_eq_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hpos : 0 < 1 - x ^ 2 - 3 * y ^ 2)
    (hdx : deriv (fun t ↦ hankelBoundF1 t y) x = 0)
    (hdy : deriv (fun s ↦ hankelBoundF1 x s) y = 0) :
    x = hankelF1CritX ∧ y = hankelF1CritY := by
  have hx0 := (hasDerivAt_hankelBoundF1_x hpos).deriv.symm.trans hdx
  have hy0 := (hasDerivAt_hankelBoundF1_y hpos).deriv.symm.trans hdy
  have hrad_pos : 0 < Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) := Real.sqrt_pos.mpr hpos
  have h5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hy_fac : 8 - 12 * x / (Real.sqrt 5 * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2)) = 0 :=
    (mul_eq_zero.mp hy0).resolve_left hy.ne'
  have hrad_eq : Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) = 3 * x / (2 * Real.sqrt 5) := by
    have h1 : 8 * (Real.sqrt 5 * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2)) = 12 * x := by
      have hne : Real.sqrt 5 * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) ≠ 0 := by positivity
      field_simp [hne] at hy_fac
      linarith
    field_simp [h5_pos.ne']
    linarith
  have hrad_sq : 1 - x ^ 2 - 3 * y ^ 2 = 9 / 20 * x ^ 2 := by
    have h1 := congrArg (· ^ 2) hrad_eq
    rw [Real.sq_sqrt hpos.le, div_pow, mul_pow, mul_pow, h5_sq] at h1
    linarith
  have hnum : 1 - 2 * x ^ 2 - 3 * y ^ 2 = -(11 / 20) * x ^ 2 := by linarith
  rw [hnum, hrad_eq] at hx0
  have hx_eq : 4 * x ^ 3 - 22 / 15 * x = 0 := by
    have hdiv : 4 / Real.sqrt 5 * (-(11 / 20) * x ^ 2 / (3 * x / (2 * Real.sqrt 5))) =
        -(22 / 15) * x := by
      field_simp [h5_pos.ne', hx.ne']
      ring
    linarith
  have hx_sq : x ^ 2 = 11 / 30 := by
    have hfac : x * (4 * x ^ 2 - 22 / 15) = 0 := by linarith
    linarith [(mul_eq_zero.mp hfac).resolve_left hx.ne']
  have hy_sq : y ^ 2 = 281 / 1800 := by linarith
  refine ⟨?_, ?_⟩
  · rw [hankelF1CritX_def, ← Real.sqrt_sq hx.le, hx_sq]
  · rw [hankelF1CritY_def]
    refine le_antisymm ?_ ?_ <;> refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    · rw [hy_sq, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    · rw [hy_sq, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-! ### Boundary $y = 0$: octic polynomial $5x^8 - 5x^6 + 4x^4 - 4x^2 + 1$ and $F_1(x_0, 0)$ -/

/-- On the lower boundary $y = 0$, $F_1(x, 0) = \frac{4}{\sqrt{5}} x \sqrt{1 - x^2} + x^4$
(line 346). -/
theorem hankelBoundF1_zero_right (x : ℝ) :
    hankelBoundF1 x 0 = 4 / Real.sqrt 5 * x * Real.sqrt (1 - x ^ 2) + x ^ 4 := by
  simp [hankelBoundF1_apply]

/-- The octic boundary polynomial $P(x) = 5x^8 - 5x^6 + 4x^4 - 4x^2 + 1$ whose unique root in
$(0, 1)$ is the maximizer $x_0 = 0.9181\ldots$ of $F_1(x, 0)$ (line 348). -/
def hankelF1BoundaryPoly (x : ℝ) : ℝ :=
  5 * x ^ 8 - 5 * x ^ 6 + 4 * x ^ 4 - 4 * x ^ 2 + 1

theorem hankelF1BoundaryPoly_def :
    hankelF1BoundaryPoly = fun x : ℝ ↦ 5 * x ^ 8 - 5 * x ^ 6 + 4 * x ^ 4 - 4 * x ^ 2 + 1 := by
  rfl

@[simp]
theorem hankelF1BoundaryPoly_apply (x : ℝ) :
    hankelF1BoundaryPoly x = 5 * x ^ 8 - 5 * x ^ 6 + 4 * x ^ 4 - 4 * x ^ 2 + 1 := by rfl

/-- Existence of the root $x_0 \in (918107379 / 1000000000, 918107380 / 1000000000)$ of
$5x^8 - 5x^6 + 4x^4 - 4x^2 + 1 = 0$ (line 348). -/
theorem exists_root_hankelF1BoundaryPoly :
    ∃ x₀ : ℝ, 918107379 / 1000000000 < x₀ ∧ x₀ < 918107380 / 1000000000 ∧
      hankelF1BoundaryPoly x₀ = 0 := by
  have hab : (918107379 / 1000000000 : ℝ) ≤ 918107380 / 1000000000 := by norm_num
  have hcont : ContinuousOn hankelF1BoundaryPoly
      (Icc (918107379 / 1000000000) (918107380 / 1000000000)) := by
    rw [hankelF1BoundaryPoly_def]
    refine Continuous.continuousOn ?_
    exact (((((continuous_const : Continuous fun _ : ℝ ↦ (5 : ℝ)).mul (continuous_pow 8)).sub
      ((continuous_const : Continuous fun _ : ℝ ↦ (5 : ℝ)).mul (continuous_pow 6))).add
      ((continuous_const : Continuous fun _ : ℝ ↦ (4 : ℝ)).mul (continuous_pow 4))).sub
      ((continuous_const : Continuous fun _ : ℝ ↦ (4 : ℝ)).mul (continuous_pow 2))).add
      (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
  have ha : hankelF1BoundaryPoly (918107379 / 1000000000) < 0 := by
    rw [hankelF1BoundaryPoly_apply]
    norm_num
  have hb : 0 < hankelF1BoundaryPoly (918107380 / 1000000000) := by
    rw [hankelF1BoundaryPoly_apply]
    norm_num
  have h0 : (0 : ℝ) ∈ hankelF1BoundaryPoly ''
      Ioo (918107379 / 1000000000) (918107380 / 1000000000) :=
    intermediate_value_Ioo hab hcont (mem_Ioo.mpr ⟨ha, hb⟩)
  rcases h0 with ⟨x₀, ⟨hx1, hx2⟩, hx0⟩
  exact ⟨x₀, hx1, hx2, hx0⟩

/-- The boundary maximizer $x_0 = 0.91810738\ldots \in (0, 1)$ of $F_1(x, 0)$ satisfying
$5x_0^8 - 5x_0^6 + 4x_0^4 - 4x_0^2 + 1 = 0$ (line 348). -/
noncomputable def hankelF1OptX : ℝ := Classical.choose exists_root_hankelF1BoundaryPoly

theorem hankelF1OptX_gt : (918107379 / 1000000000 : ℝ) < hankelF1OptX :=
  (Classical.choose_spec exists_root_hankelF1BoundaryPoly).1

theorem hankelF1OptX_lt : hankelF1OptX < 918107380 / 1000000000 :=
  (Classical.choose_spec exists_root_hankelF1BoundaryPoly).2.1

theorem hankelF1BoundaryPoly_optX : hankelF1BoundaryPoly hankelF1OptX = 0 :=
  (Classical.choose_spec exists_root_hankelF1BoundaryPoly).2.2

theorem hankelF1OptX_mem_Ioo : hankelF1OptX ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨by linarith [hankelF1OptX_gt], by linarith [hankelF1OptX_lt]⟩

/-- The maximum value $F_1(x_0, 0) = 1.3614356\ldots$ of $F_1$ on $D_1$ (line 349). -/
noncomputable def hankelF1Max : ℝ := hankelBoundF1 hankelF1OptX 0

@[simp]
theorem hankelF1Max_def : hankelF1Max = hankelBoundF1 hankelF1OptX 0 := by rfl

/-- At $x_0$, $\sqrt{5} x_0^3 \sqrt{1 - x_0^2} = 2x_0^2 - 1$. -/
theorem sqrt_five_mul_optX_cube_mul_sqrt :
    Real.sqrt 5 * hankelF1OptX ^ 3 * Real.sqrt (1 - hankelF1OptX ^ 2) =
      2 * hankelF1OptX ^ 2 - 1 := by
  have hx_gt := hankelF1OptX_gt
  have hx_lt := hankelF1OptX_lt
  have hpoly := hankelF1BoundaryPoly_optX
  rw [hankelF1BoundaryPoly_apply] at hpoly
  have h1 : 0 ≤ 1 - hankelF1OptX ^ 2 := by nlinarith
  have h2 : 0 ≤ 2 * hankelF1OptX ^ 2 - 1 := by nlinarith
  have h3 : 0 ≤ Real.sqrt 5 * hankelF1OptX ^ 3 * Real.sqrt (1 - hankelF1OptX ^ 2) := by positivity
  have hsq : (Real.sqrt 5 * hankelF1OptX ^ 3 * Real.sqrt (1 - hankelF1OptX ^ 2)) ^ 2 =
      (2 * hankelF1OptX ^ 2 - 1) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h1]
    linear_combination -hpoly
  nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq]

/-- Stationary condition $\frac{d}{dx} F_1(x, 0) = 0$ at $x = x_0$ (lines 347–348):
$4 x_0^3 - \frac{4}{\sqrt{5}} \frac{2x_0^2 - 1}{\sqrt{1 - x_0^2}} = 0$. -/
theorem hankelBoundF1_zero_right_deriv_optX :
    4 * hankelF1OptX ^ 3 -
      4 / Real.sqrt 5 * ((2 * hankelF1OptX ^ 2 - 1) / Real.sqrt (1 - hankelF1OptX ^ 2)) = 0 := by
  have hx_gt := hankelF1OptX_gt
  have hx_lt := hankelF1OptX_lt
  have hrad : Real.sqrt (1 - hankelF1OptX ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by nlinarith)
  have h5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [← sqrt_five_mul_optX_cube_mul_sqrt]
  field_simp [hrad, h5]
  ring

/-- The derivative of $x \mapsto F_1(x, 0)$ vanishes at $x_0$ (lines 347–348). -/
theorem hasDerivAt_hankelBoundF1_zero_right_optX :
    HasDerivAt (fun x ↦ hankelBoundF1 x 0) 0 hankelF1OptX := by
  have hx_gt := hankelF1OptX_gt
  have hx_lt := hankelF1OptX_lt
  have hpos : 0 < 1 - hankelF1OptX ^ 2 - 3 * (0 : ℝ) ^ 2 := by nlinarith
  have hd := hasDerivAt_hankelBoundF1_x hpos
  have hzero := hankelBoundF1_zero_right_deriv_optX
  have heq : 4 * hankelF1OptX ^ 3 +
      4 / Real.sqrt 5 *
        ((1 - 2 * hankelF1OptX ^ 2 - 3 * (0 : ℝ) ^ 2) /
          Real.sqrt (1 - hankelF1OptX ^ 2 - 3 * (0 : ℝ) ^ 2)) = 0 := by
    have h0 : 1 - hankelF1OptX ^ 2 - 3 * (0 : ℝ) ^ 2 = 1 - hankelF1OptX ^ 2 := by ring
    rw [h0]
    linear_combination hzero
  rwa [heq] at hd

/-- Rational expression for $F_1(x_0, 0)$ in terms of $u_0 = x_0^2$:
$F_1(x_0, 0) = \frac{8}{5} - \frac{4}{5 x_0^2} + x_0^4$. -/
theorem hankelF1Max_eq_rat :
    hankelF1Max = 8 / 5 - 4 / (5 * hankelF1OptX ^ 2) + hankelF1OptX ^ 4 := by
  have hx_gt := hankelF1OptX_gt
  have hx0 : hankelF1OptX ≠ 0 := by linarith
  have h5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hrel := sqrt_five_mul_optX_cube_mul_sqrt
  rw [hankelF1Max_def, hankelBoundF1_zero_right]
  have hmul : 4 / Real.sqrt 5 * hankelF1OptX * Real.sqrt (1 - hankelF1OptX ^ 2) =
      4 * (2 * hankelF1OptX ^ 2 - 1) / (5 * hankelF1OptX ^ 2) := by
    rw [eq_div_iff (by positivity)]
    have h5sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    calc 4 / Real.sqrt 5 * hankelF1OptX * Real.sqrt (1 - hankelF1OptX ^ 2) *
          (5 * hankelF1OptX ^ 2)
        = 4 / Real.sqrt 5 * (Real.sqrt 5 * Real.sqrt 5) *
            (hankelF1OptX ^ 3 * Real.sqrt (1 - hankelF1OptX ^ 2)) := by
          rw [h5sq]; ring
      _ = 4 * (Real.sqrt 5 * hankelF1OptX ^ 3 * Real.sqrt (1 - hankelF1OptX ^ 2)) := by
          field_simp [h5]
      _ = 4 * (2 * hankelF1OptX ^ 2 - 1) := by rw [hrel]
  rw [hmul]
  field_simp [hx0]
  ring

/-- Lower numerical bound $1.3614356 < F_1(x_0, 0)$ (line 349). -/
theorem hankelF1Max_gt : (13614356 / 10000000 : ℝ) < hankelF1Max := by
  have hx_gt := hankelF1OptX_gt
  have hu : (918107379 / 1000000000 : ℝ) ^ 2 < hankelF1OptX ^ 2 := by nlinarith
  have hu_pos : (0 : ℝ) < (918107379 / 1000000000 : ℝ) ^ 2 := by positivity
  have hinv : 4 / (5 * hankelF1OptX ^ 2) < 4 / (5 * (918107379 / 1000000000 : ℝ) ^ 2) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  have hpow : ((918107379 / 1000000000 : ℝ) ^ 2) ^ 2 < hankelF1OptX ^ 4 := by
    have : hankelF1OptX ^ 4 = (hankelF1OptX ^ 2) ^ 2 := by ring
    rw [this]
    nlinarith
  rw [hankelF1Max_eq_rat]
  linarith

/-- Upper numerical bound $F_1(x_0, 0) < 1.3614357$ (line 349). -/
theorem hankelF1Max_lt : hankelF1Max < 13614357 / 10000000 := by
  have hx_gt := hankelF1OptX_gt
  have hx_lt := hankelF1OptX_lt
  have hu : hankelF1OptX ^ 2 < (918107380 / 1000000000 : ℝ) ^ 2 := by nlinarith
  have hinv : 4 / (5 * (918107380 / 1000000000 : ℝ) ^ 2) < 4 / (5 * hankelF1OptX ^ 2) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  have hpow : hankelF1OptX ^ 4 < ((918107380 / 1000000000 : ℝ) ^ 2) ^ 2 := by
    have : hankelF1OptX ^ 4 = (hankelF1OptX ^ 2) ^ 2 := by ring
    rw [this]
    nlinarith
  rw [hankelF1Max_eq_rat]
  linarith

/-- For every $x \in [0, 1]$, $F_1(x, 0) \le F_1(x_0, 0)$ (`main.tex:341-349`). -/
theorem hankelBoundF1_zero_right_le_hankelF1Max {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    hankelBoundF1 x 0 ≤ hankelF1Max := by
  have hx_gt := hankelF1OptX_gt
  have hx0_ne : hankelF1OptX ≠ 0 := by linarith
  have hpoly := hankelF1BoundaryPoly_optX
  rw [hankelF1BoundaryPoly_apply] at hpoly
  have hid : 5 * hankelF1OptX ^ 4 *
      (5 * (hankelF1Max - x ^ 4) ^ 2 - 16 * x ^ 2 * (1 - x ^ 2)) =
      16 * (5 * hankelF1OptX ^ 8 - 5 * hankelF1OptX ^ 6 + 4 * hankelF1OptX ^ 4 -
        4 * hankelF1OptX ^ 2 + 1) +
      (x ^ 2 - hankelF1OptX ^ 2) ^ 2 *
        (25 * hankelF1OptX ^ 4 * (x ^ 2 + hankelF1OptX ^ 2) ^ 2 + 40 * hankelF1OptX ^ 2) := by
    rw [hankelF1Max_eq_rat]
    field_simp [hx0_ne]
    ring
  have hnonneg : 0 ≤ 5 * hankelF1OptX ^ 4 *
      (5 * (hankelF1Max - x ^ 4) ^ 2 - 16 * x ^ 2 * (1 - x ^ 2)) := by
    rw [hid, hpoly, mul_zero, zero_add]
    positivity
  have hdiff : 16 * x ^ 2 * (1 - x ^ 2) ≤ 5 * (hankelF1Max - x ^ 4) ^ 2 := by
    have hpos : 0 < 5 * hankelF1OptX ^ 4 := by positivity
    nlinarith
  have hx4 : x ^ 4 ≤ 1 := pow_le_one₀ hx0 hx1
  have hM_sub : 0 ≤ hankelF1Max - x ^ 4 := by linarith [hankelF1Max_gt]
  have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hsqrt : 4 * x * Real.sqrt (1 - x ^ 2) ≤ Real.sqrt 5 * (hankelF1Max - x ^ 4) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h1mx2, Real.sq_sqrt (by norm_num)]
    linarith
  have hdiv : 4 / Real.sqrt 5 * x * Real.sqrt (1 - x ^ 2) ≤ hankelF1Max - x ^ 4 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  rw [hankelBoundF1_zero_right]
  linarith

/-! ### Remaining boundary arcs of $D_1$ (`main.tex:351-358`) -/

/-- On the left boundary $x = 0$, $F_1(0, y) = 4y^2$ (line 352). -/
theorem hankelBoundF1_zero_left (y : ℝ) : hankelBoundF1 0 y = 4 * y ^ 2 := by
  rw [hankelBoundF1_apply]
  ring

/-- On the left boundary $x = 0$, $0 \le y \le 1/\sqrt{3}$, $F_1(0, y) \le 4/3$ (line 352). -/
theorem hankelBoundF1_zero_left_le {y : ℝ} (hy : y ^ 2 ≤ 1 / 3) :
    hankelBoundF1 0 y ≤ 4 / 3 := by
  rw [hankelBoundF1_zero_left]
  linarith

/-- On the upper boundary $y = \frac{1}{\sqrt{3}}\sqrt{1 - x^2}$ ($0 \le x \le 1$),
$F_1(x, \frac{1}{\sqrt{3}}\sqrt{1 - x^2}) = \frac{1}{3}(3x^4 - 4x^2 + 4)$ (line 355). -/
theorem hankelBoundF1_upper_boundary {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    hankelBoundF1 x (1 / Real.sqrt 3 * Real.sqrt (1 - x ^ 2)) =
      1 / 3 * (3 * x ^ 4 - 4 * x ^ 2 + 4) := by
  have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hysq : (1 / Real.sqrt 3 * Real.sqrt (1 - x ^ 2)) ^ 2 = 1 / 3 * (1 - x ^ 2) := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h1mx2]
  have hrad : 1 - x ^ 2 - 3 * (1 / Real.sqrt 3 * Real.sqrt (1 - x ^ 2)) ^ 2 = 0 := by
    rw [hysq]; ring
  rw [hankelBoundF1_apply, hrad, Real.sqrt_zero, mul_zero, zero_add, hysq]
  ring

/-- On the upper boundary $y = \frac{1}{\sqrt{3}}\sqrt{1 - x^2}$ ($0 \le x \le 1$),
$F_1(x, \frac{1}{\sqrt{3}}\sqrt{1 - x^2}) \le 4/3 = 1.333\ldots$ (line 355). -/
theorem hankelBoundF1_upper_boundary_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    hankelBoundF1 x (1 / Real.sqrt 3 * Real.sqrt (1 - x ^ 2)) ≤ 4 / 3 := by
  rw [hankelBoundF1_upper_boundary hx0 hx1]
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg x]

/-! ### Global maximum of $F_1$ on $D_1$ and Theorems 1$(i)$ and 2$(i)$ -/

/-- Global maximum theorem on $D_1$ (line 358): for every $(x, y) \in D_1$,
$F_1(x, y) \le F_1(x_0, 0) = \text{hankelF1Max}$. -/
theorem hankelBoundF1_le_hankelF1Max_on_D1 {x y : ℝ} (hxy : (x, y) ∈ hankelDomainD1) :
    hankelBoundF1 x y ≤ hankelF1Max := by
  have hrad : 0 ≤ 1 - x ^ 2 - 3 * y ^ 2 :=
    sub_sq_sub_three_mul_sq_nonneg_of_mem_hankelDomainD1 hxy
  rw [mem_hankelDomainD1_iff] at hxy
  rcases hxy with ⟨hx0, hx1, hy0, hy1⟩
  have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  let t : ℝ := Real.sqrt (1 - x ^ 2 - 3 * y ^ 2)
  have ht_sq : t ^ 2 = 1 - x ^ 2 - 3 * y ^ 2 := Real.sq_sqrt hrad
  have hF1_t : hankelBoundF1 x y =
      4 / 3 - x ^ 2 * (11 / 15 - x ^ 2) - 4 / 3 * (t - 3 / (2 * Real.sqrt 5) * x) ^ 2 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h5ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rw [hankelBoundF1_apply]
    change 4 / Real.sqrt 5 * x * t + x ^ 4 + 4 * y ^ 2 = _
    have hy_t : 4 * y ^ 2 = 4 / 3 * (1 - x ^ 2 - t ^ 2) := by linarith
    rw [hy_t]
    calc 4 / Real.sqrt 5 * x * t + x ^ 4 + 4 / 3 * (1 - x ^ 2 - t ^ 2)
        = 4 / 3 - x ^ 2 * (11 / 15 - x ^ 2) - 4 / 3 * t ^ 2 +
            4 / Real.sqrt 5 * x * t - 3 / 5 * x ^ 2 := by ring
      _ = 4 / 3 - x ^ 2 * (11 / 15 - x ^ 2) - 4 / 3 * t ^ 2 +
            4 / Real.sqrt 5 * x * t - 3 / (Real.sqrt 5 ^ 2) * x ^ 2 := by rw [h5]
      _ = 4 / 3 - x ^ 2 * (11 / 15 - x ^ 2) -
            4 / 3 * (t - 3 / (2 * Real.sqrt 5) * x) ^ 2 := by
          field_simp [h5ne]; ring
  rcases le_or_gt (x ^ 2) (11 / 15) with hx_small | hx_large
  · have hle : hankelBoundF1 x y ≤ 4 / 3 := by
      rw [hF1_t]
      have h1 : 0 ≤ x ^ 2 * (11 / 15 - x ^ 2) := mul_nonneg (sq_nonneg x) (by linarith)
      have h2 : 0 ≤ 4 / 3 * (t - 3 / (2 * Real.sqrt 5) * x) ^ 2 := by positivity
      linarith
    linarith [hankelF1Max_gt]
  · have hs : t ≤ Real.sqrt (1 - x ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
    have hdiff : hankelBoundF1 x 0 - hankelBoundF1 x y =
        (Real.sqrt (1 - x ^ 2) - t) *
          (4 / Real.sqrt 5 * x - 4 / 3 * (Real.sqrt (1 - x ^ 2) + t)) := by
      rw [hankelBoundF1_zero_right, hankelBoundF1_apply]
      change 4 / Real.sqrt 5 * x * Real.sqrt (1 - x ^ 2) + x ^ 4 -
        (4 / Real.sqrt 5 * x * t + x ^ 4 + 4 * y ^ 2) = _
      have hy_t : 4 * y ^ 2 = 4 / 3 * ((Real.sqrt (1 - x ^ 2)) ^ 2 - t ^ 2) := by
        rw [Real.sq_sqrt h1mx2, ht_sq]; ring
      rw [hy_t]
      ring
    have hfactor : 0 ≤ 4 / Real.sqrt 5 * x - 4 / 3 * (Real.sqrt (1 - x ^ 2) + t) := by
      have hsum : 4 / 3 * (Real.sqrt (1 - x ^ 2) + t) ≤ 8 / 3 * Real.sqrt (1 - x ^ 2) := by
        linarith
      have hlt : 8 / 3 * Real.sqrt (1 - x ^ 2) ≤ 4 / Real.sqrt 5 * x := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt h1mx2, Real.sq_sqrt (by norm_num)]
        linarith
      linarith
    have hle0 : hankelBoundF1 x y ≤ hankelBoundF1 x 0 := by
      have : 0 ≤ hankelBoundF1 x 0 - hankelBoundF1 x y := by
        rw [hdiff]
        exact mul_nonneg (sub_nonneg.mpr hs) hfactor
      linarith
    exact hle0.trans (hankelBoundF1_zero_right_le_hankelF1Max hx0 hx1)

/-- **Theorem 2$(i)$** (`\label{19-th 2}`, lines 213–217 and 358–359): for every normalized
univalent function $f \in \mathcal{S}$,
$|H_2(2)(f)| \le F_1(x_0, 0) = 1.3614356\ldots$. -/
theorem norm_taylorHankelDet_two_two_le_hankelF1Max {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorHankelDet f 2 2‖ ≤ hankelF1Max :=
  (norm_taylorHankelDet_two_two_le_hankelBoundF1 hf).trans
    (hankelBoundF1_le_hankelF1Max_on_D1 (mem_hankelDomainD1_oddGrunskyCoeff hf))

/-- Numerical form of **Theorem 2$(i)$**: for every $f \in \mathcal{S}$,
$|H_2(2)(f)| < 1.3614357$. -/
theorem norm_taylorHankelDet_two_two_lt_13614357 {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorHankelDet f 2 2‖ < 13614357 / 10000000 :=
  (norm_taylorHankelDet_two_two_le_hankelF1Max hf).trans_lt hankelF1Max_lt

/-- Literature comparison bound from Theorem 1 (`\label{19-th 1}`, line 204): for every
$f \in \mathcal{S}$, $|H_2(2)(f)| \le 11 / 3$. -/
theorem norm_taylorHankelDet_two_two_le_eleven_thirds {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorHankelDet f 2 2‖ ≤ 11 / 3 := by
  linarith [norm_taylorHankelDet_two_two_lt_13614357 hf]

/-- Taylor coefficients of the Koebe function $k(z) = z / (1 - z)^2$:
$a_n(k) = n$ for all $n$. -/
theorem taylorCoeffZero_koebeFun (n : ℕ) : taylorCoeffZero koebeFun n = (n : ℂ) := by
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ (m : ℂ) * z ^ m) (koebeFun z) := by
    intro z hz
    rw [← rotatedKoebeFun_zero z, ← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine (hasSum_rotatedKoebeFun 0 hz).congr_fun fun m ↦ ?_
    simp [Nat.cast_add]
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum n

/-- For the Koebe function $k \in \mathcal{S}$, $H_2(2)(k) = -1$ and $|H_2(2)(k)| = 1$. -/
theorem taylorHankelDet_two_two_koebeFun : taylorHankelDet koebeFun 2 2 = -1 := by
  rw [taylorHankelDet_two_two, taylorCoeffZero_koebeFun 2, taylorCoeffZero_koebeFun 3,
    taylorCoeffZero_koebeFun 4]
  norm_num

/-- **Theorem 1$(i)$** (`\label{19-th 1}`, lines 200–208) improved by Theorem 2$(i)$: the sharp
upper bound $A = \sup_{f \in \mathcal{S}} |H_2(2)(f)|$ satisfies
$1 \le A \le \text{hankelF1Max} \le 11 / 3$. -/
theorem sSup_norm_taylorHankelDet_two_two_bounds :
    1 ≤ sSup ((fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 2 2‖) '' {f | IsSchlicht f}) ∧
      sSup ((fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 2 2‖) '' {f | IsSchlicht f}) ≤ hankelF1Max ∧
      hankelF1Max ≤ 11 / 3 := by
  let S : Set ℝ := (fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 2 2‖) '' {f | IsSchlicht f}
  have hbdd : BddAbove S := ⟨hankelF1Max, by
    rintro _ ⟨f, hf, rfl⟩
    exact norm_taylorHankelDet_two_two_le_hankelF1Max hf⟩
  have hkoebe_mem : (1 : ℝ) ∈ S := ⟨koebeFun, isSchlicht_koebeFun, by
    dsimp
    rw [taylorHankelDet_two_two_koebeFun, norm_neg, norm_one]⟩
  refine ⟨le_csSup hbdd hkoebe_mem, csSup_le ⟨1, hkoebe_mem⟩ ?_, by linarith [hankelF1Max_lt]⟩
  rintro _ ⟨f, hf, rfl⟩
  exact norm_taylorHankelDet_two_two_le_hankelF1Max hf

end Papers.arxiv_2411_12378
