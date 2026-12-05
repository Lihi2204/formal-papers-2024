module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milutin Obradović, Nikola Tuneski, "Improvements of certain results of the class \mathcal{S} of
univalent functions", arXiv:2411.13102 (v1), https://arxiv.org/abs/2411.13102v1. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.Norm

import Mathlib.Tactic.Positivity

/-!
# Auxiliary Algebraic Maxima and Witnesses (`arXiv:2411.13102`)

Purely algebraic (calculus-free) upper bounds and explicit attaining-point witness inequalities for
all auxiliary optimization problems arising from Grunsky coefficient estimates in Milutin
Obradović and Nikola Tuneski, *Improvements of certain results of the class $\mathcal{S}$ of
univalent functions* (`arXiv:2411.13102v1`).

All global upper bounds are certified using quadratic AM–GM envelopes, Cauchy–Schwarz / Lagrange
identities, and exact rational sum-of-squares Taylor certificates.

## Main declarations

- `Papers.arxiv_2411_13102.grunskyAuxF1`, `Papers.arxiv_2411_13102.grunskyAuxF1_def`,
  `Papers.arxiv_2411_13102.grunskyAuxF1_apply`, `Papers.arxiv_2411_13102.grunskyAuxF1_lt`,
  `Papers.arxiv_2411_13102.grunskyAuxF1_witness`.
- `Papers.arxiv_2411_13102.grunskyAuxF2`, `Papers.arxiv_2411_13102.grunskyAuxF2_def`,
  `Papers.arxiv_2411_13102.grunskyAuxF2_apply`, `Papers.arxiv_2411_13102.grunskyAuxF2_le`,
  `Papers.arxiv_2411_13102.grunskyAuxF2_half`,
  `Papers.arxiv_2411_13102.grunskyAuxF2_max_bounds`.
- `Papers.arxiv_2411_13102.grunskyAuxF3`, `Papers.arxiv_2411_13102.grunskyAuxF3_def`,
  `Papers.arxiv_2411_13102.grunskyAuxF3_apply`, `Papers.arxiv_2411_13102.grunskyAuxF3_lt`,
  `Papers.arxiv_2411_13102.grunskyAuxF3_witness`.
- `Papers.arxiv_2411_13102.grunskyAuxF4`, `Papers.arxiv_2411_13102.grunskyAuxF4_def`,
  `Papers.arxiv_2411_13102.grunskyAuxF4_apply`, `Papers.arxiv_2411_13102.grunskyAuxF4_le`,
  `Papers.arxiv_2411_13102.grunskyAuxF4_half`.
- `Papers.arxiv_2411_13102.grunskyAuxF6`, `Papers.arxiv_2411_13102.grunskyAuxF6_def`,
  `Papers.arxiv_2411_13102.grunskyAuxF6_apply`, `Papers.arxiv_2411_13102.grunskyAuxF6_lt`,
  `Papers.arxiv_2411_13102.grunskyAuxF6_witness`.
- `Papers.arxiv_2411_13102.bound_th4_part1`,
  `Papers.arxiv_2411_13102.three_fourths_add_inv_sqrt_seven_bounds`,
  `Papers.arxiv_2411_13102.three_fourths_add_inv_sqrt_seven_le`.
- `Papers.arxiv_2411_13102.grunskyAuxF2_max_le_th2`,
  `Papers.arxiv_2411_13102.th5_bound_le_th2`,
  `Papers.arxiv_2411_13102.norm_H3_a3_zero_lt`.
- `Papers.arxiv_2411_13102.bound_th6_part2`,
  `Papers.arxiv_2411_13102.two_div_sqrt_seven_bounds`.

## Source correspondence

Corresponds to the optimization bounds in `main.tex`:
-  (`\eqref{eq 13}` and $F_1$): `bound_th4_part1`,
  `three_fourths_add_inv_sqrt_seven_bounds`, `grunskyAuxF1`, `grunskyAuxF1_lt`,
  `grunskyAuxF1_witness`.
-  ($F_2, F_3, F_4$, and $|H_3(1)|$): `grunskyAuxF2`, `grunskyAuxF2_le`,
  `grunskyAuxF2_half`, `grunskyAuxF2_max_bounds`, `grunskyAuxF3`, `grunskyAuxF3_lt`,
  `grunskyAuxF3_witness`, `grunskyAuxF4`, `grunskyAuxF4_le`, `grunskyAuxF4_half`,
  `norm_H3_a3_zero_lt`.
-  ($F_6$ and odd $|a_5| - |a_3|$ bound): `grunskyAuxF6`, `grunskyAuxF6_lt`,
  `grunskyAuxF6_witness`, `bound_th6_part2`, `two_div_sqrt_seven_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_13102

/-! ### Auxiliary optimization functions -/

/-- Auxiliary function $F_1(y)$ bounding $|H_3(1)|$ in terms of $|\omega_{13}|$ when $a_2 = 0$. -/
noncomputable def grunskyAuxF1 (y : ℝ) : ℝ :=
  2 * y ^ 3 + 4 / 5 * (1 - 3 * y ^ 2) + 4 / Real.sqrt 7 * y * Real.sqrt (1 - 3 * y ^ 2)

/-- Definitional formula for `grunskyAuxF1`. -/
theorem grunskyAuxF1_def :
    grunskyAuxF1 = fun y ↦
      2 * y ^ 3 + 4 / 5 * (1 - 3 * y ^ 2) + 4 / Real.sqrt 7 * y * Real.sqrt (1 - 3 * y ^ 2) := by
  rfl

/-- Pointwise evaluation formula for `grunskyAuxF1`. -/
@[simp, grind =]
theorem grunskyAuxF1_apply (y : ℝ) :
    grunskyAuxF1 y =
      2 * y ^ 3 + 4 / 5 * (1 - 3 * y ^ 2) + 4 / Real.sqrt 7 * y * Real.sqrt (1 - 3 * y ^ 2) := by
  rfl

/-- Auxiliary function $F_2(x)$ bounding $|a_4|$ in terms of $|\omega_{11}|$ when $a_3 = 0$. -/
noncomputable def grunskyAuxF2 (x : ℝ) : ℝ :=
  2 / Real.sqrt 5 * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) + 5 * x ^ 3

/-- Definitional formula for `grunskyAuxF2`. -/
theorem grunskyAuxF2_def :
    grunskyAuxF2 = fun x ↦
      2 / Real.sqrt 5 * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) + 5 * x ^ 3 := by
  rfl

/-- Pointwise evaluation formula for `grunskyAuxF2`. -/
@[simp, grind =]
theorem grunskyAuxF2_apply (x : ℝ) :
    grunskyAuxF2 x = 2 / Real.sqrt 5 * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) + 5 * x ^ 3 := by
  rfl

/-- Auxiliary function $F_3(x)$ bounding $|a_5|$ in terms of $|\omega_{11}|$ when $a_3 = 0$. -/
noncomputable def grunskyAuxF3 (x : ℝ) : ℝ :=
  (2 / Real.sqrt 7 + 6 / Real.sqrt 5 * x) * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) +
    25 / 4 * x ^ 4

/-- Definitional formula for `grunskyAuxF3`. -/
theorem grunskyAuxF3_def :
    grunskyAuxF3 = fun x ↦
      (2 / Real.sqrt 7 + 6 / Real.sqrt 5 * x) * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) +
        25 / 4 * x ^ 4 := by
  rfl

/-- Pointwise evaluation formula for `grunskyAuxF3`. -/
@[simp, grind =]
theorem grunskyAuxF3_apply (x : ℝ) :
    grunskyAuxF3 x =
      (2 / Real.sqrt 7 + 6 / Real.sqrt 5 * x) * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) +
        25 / 4 * x ^ 4 := by
  rfl

/-- Auxiliary function $F_4(x)$ bounding $|H_2(2)|$ in terms of $|\omega_{11}|$ when $a_3 = 0$. -/
noncomputable def grunskyAuxF4 (x : ℝ) : ℝ :=
  4 / Real.sqrt 5 * x * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) + 10 * x ^ 4

/-- Definitional formula for `grunskyAuxF4`. -/
theorem grunskyAuxF4_def :
    grunskyAuxF4 = fun x ↦
      4 / Real.sqrt 5 * x * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) + 10 * x ^ 4 := by
  rfl

/-- Pointwise evaluation formula for `grunskyAuxF4`. -/
@[simp, grind =]
theorem grunskyAuxF4_apply (x : ℝ) :
    grunskyAuxF4 x = 4 / Real.sqrt 5 * x * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) + 10 * x ^ 4 := by
  rfl

/-- Auxiliary function $F_6(x, y)$ bounding $|a_4| - |a_3|$ in terms of $|\omega_{11}|$ and
$|\omega_{13}|$. -/
noncomputable def grunskyAuxF6 (x y : ℝ) : ℝ :=
  2 / Real.sqrt 5 * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) + 4 * x * y + x ^ 3

/-- Definitional formula for `grunskyAuxF6`. -/
theorem grunskyAuxF6_def :
    grunskyAuxF6 = fun x y ↦
      2 / Real.sqrt 5 * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) + 4 * x * y + x ^ 3 := by
  rfl

/-- Pointwise evaluation formula for `grunskyAuxF6`. -/
@[simp, grind =]
theorem grunskyAuxF6_apply (x y : ℝ) :
    grunskyAuxF6 x y = 2 / Real.sqrt 5 * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) + 4 * x * y + x ^ 3 := by
  rfl

/-! ### Algebraic helper lemmas -/

private lemma div_sqrt_lt_of_sq {a k r : ℝ} (ha : 0 < a) (hr : 0 < r) (h : k ^ 2 < a * r ^ 2) :
    k / Real.sqrt a < r := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  rw [div_lt_iff₀ hs]
  nlinarith [Real.sq_sqrt ha.le, mul_pos hs hr]

private lemma lt_div_sqrt_of_sq {a k r : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (h : a * r ^ 2 < k ^ 2) :
    r < k / Real.sqrt a := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  rw [lt_div_iff₀ hs]
  nlinarith [Real.sq_sqrt ha.le, sq_nonneg (k - Real.sqrt a * r), sq_nonneg (k + Real.sqrt a * r)]

private lemma rad_a3_zero_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    0 ≤ 1 - x ^ 2 - 27 / 4 * x ^ 4 := by
  have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
  have hx4 : x ^ 4 ≤ 1 / 16 := by nlinarith
  linarith

private lemma sqrt_le_amgm {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) :
    Real.sqrt u ≤ (c ^ 2 + u) / (2 * c) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (c - Real.sqrt u), Real.sq_sqrt hu]

private lemma quad_pos_of_disc {a b c t : ℝ} (ha : 0 < a) (hdisc : b ^ 2 < 4 * a * c) :
    0 < c + b * t + a * t ^ 2 := by
  nlinarith [sq_nonneg (2 * a * t + b)]

private lemma cubic_lt_of_taylor {x xs M b0 b1 b2 b3 : ℝ}
    (hx : 0 ≤ x) (hb3 : b3 ≤ 0)
    (hc2e : let c2 := -(b2 + 3 * b3 * xs); let c3 := -b3; 0 < c2 - c3 * xs)
    (hdisc :
      let c0 := M - (b0 + b1 * xs + b2 * xs ^ 2 + b3 * xs ^ 3)
      let c1 := -(b1 + 2 * b2 * xs + 3 * b3 * xs ^ 2)
      let c2 := -(b2 + 3 * b3 * xs)
      let c3 := -b3
      c1 ^ 2 < 4 * (c2 - c3 * xs) * c0) :
    b0 + b1 * x + b2 * x ^ 2 + b3 * x ^ 3 < M := by
  dsimp only at hc2e hdisc
  set t : ℝ := x - xs
  set c0 : ℝ := M - (b0 + b1 * xs + b2 * xs ^ 2 + b3 * xs ^ 3)
  set c1 : ℝ := -(b1 + 2 * b2 * xs + 3 * b3 * xs ^ 2)
  set c2 : ℝ := -(b2 + 3 * b3 * xs)
  set c3 : ℝ := -b3
  have hid : M - (b0 + b1 * x + b2 * x ^ 2 + b3 * x ^ 3) =
      (c0 + c1 * t + (c2 - c3 * xs) * t ^ 2) + c3 * x * t ^ 2 := by
    dsimp only [t, c0, c1, c2, c3]
    ring
  have hq : 0 < c0 + c1 * t + (c2 - c3 * xs) * t ^ 2 := quad_pos_of_disc hc2e hdisc
  have hrem : 0 ≤ c3 * x * t ^ 2 := mul_nonneg (mul_nonneg (neg_nonneg.mpr hb3) hx) (sq_nonneg t)
  linarith

private lemma quintic_lt_of_taylor {x xs M b0 b1 b2 b3 b4 b5 c2e : ℝ}
    (hx : 0 ≤ x) (hc2e : 0 < c2e) (hb5 : b5 ≤ 0)
    (hc4e : let c4 := -(b4 + 5 * b5 * xs); let c5 := -b5; 0 < c4 - c5 * xs)
    (hd1 :
      let c0 := M - (b0 + b1 * xs + b2 * xs ^ 2 + b3 * xs ^ 3 + b4 * xs ^ 4 + b5 * xs ^ 5)
      let c1 := -(b1 + 2 * b2 * xs + 3 * b3 * xs ^ 2 + 4 * b4 * xs ^ 3 + 5 * b5 * xs ^ 4)
      c1 ^ 2 < 4 * c2e * c0)
    (hd2 :
      let c2 := -(b2 + 3 * b3 * xs + 6 * b4 * xs ^ 2 + 10 * b5 * xs ^ 3)
      let c3 := -(b3 + 4 * b4 * xs + 10 * b5 * xs ^ 2)
      let c4 := -(b4 + 5 * b5 * xs)
      let c5 := -b5
      c3 ^ 2 < 4 * (c4 - c5 * xs) * (c2 - c2e)) :
    b0 + b1 * x + b2 * x ^ 2 + b3 * x ^ 3 + b4 * x ^ 4 + b5 * x ^ 5 < M := by
  dsimp only at hc4e hd1 hd2
  set t : ℝ := x - xs
  set c0 : ℝ := M - (b0 + b1 * xs + b2 * xs ^ 2 + b3 * xs ^ 3 + b4 * xs ^ 4 + b5 * xs ^ 5)
  set c1 : ℝ := -(b1 + 2 * b2 * xs + 3 * b3 * xs ^ 2 + 4 * b4 * xs ^ 3 + 5 * b5 * xs ^ 4)
  set c2 : ℝ := -(b2 + 3 * b3 * xs + 6 * b4 * xs ^ 2 + 10 * b5 * xs ^ 3)
  set c3 : ℝ := -(b3 + 4 * b4 * xs + 10 * b5 * xs ^ 2)
  set c4 : ℝ := -(b4 + 5 * b5 * xs)
  set c5 : ℝ := -b5
  have hid : M - (b0 + b1 * x + b2 * x ^ 2 + b3 * x ^ 3 + b4 * x ^ 4 + b5 * x ^ 5) =
      (c0 + c1 * t + c2e * t ^ 2) +
        t ^ 2 * ((c2 - c2e) + c3 * t + (c4 - c5 * xs) * t ^ 2) +
        c5 * x * t ^ 4 := by
    dsimp only [t, c0, c1, c2, c3, c4, c5]
    ring
  have h1 : 0 < c0 + c1 * t + c2e * t ^ 2 := quad_pos_of_disc hc2e hd1
  have h2 : 0 < (c2 - c2e) + c3 * t + (c4 - c5 * xs) * t ^ 2 := quad_pos_of_disc hc4e hd2
  have h3 : 0 ≤ t ^ 2 * ((c2 - c2e) + c3 * t + (c4 - c5 * xs) * t ^ 2) :=
    mul_nonneg (sq_nonneg t) h2.le
  have h4 : 0 ≤ c5 * x * t ^ 4 := mul_nonneg (mul_nonneg (neg_nonneg.mpr hb5) hx) (by positivity)
  linarith

/-! ### Case `a₂ = 0` bounds and witnesses -/

/-- Upper bound for `2 / √7 * √(1 - 3 * y ^ 2) + 3 * y ^ 2` on `0 ≤ y ≤ 1 / 2`. -/
theorem bound_th4_part1 {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    2 / Real.sqrt 7 * Real.sqrt (1 - 3 * y ^ 2) + 3 * y ^ 2 ≤ 3 / 4 + 1 / Real.sqrt 7 := by
  set u : ℝ := Real.sqrt (1 - 3 * y ^ 2)
  have hu2 : u ^ 2 = 1 - 3 * y ^ 2 := Real.sq_sqrt (by nlinarith)
  have hu_ge : 1 / 2 ≤ u := by
    nlinarith [Real.sqrt_nonneg (1 - 3 * y ^ 2), sq_nonneg (u - 1 / 2)]
  have hs7 : 2 / Real.sqrt 7 < 1 := div_sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num)
  have hfac : 0 ≤ (u - 1 / 2) * (u + 1 / 2 - 2 / Real.sqrt 7) :=
    mul_nonneg (by linarith) (by linarith)
  linarith [show (3 / 4 + 1 / Real.sqrt 7) - (2 / Real.sqrt 7 * u + 3 * y ^ 2) =
      (u - 1 / 2) * (u + 1 / 2 - 2 / Real.sqrt 7) by
    have h3y : 3 * y ^ 2 = 1 - u ^ 2 := by linarith
    rw [h3y]; ring]

/-- Rational enclosure `(1.12796, 1.12797)` for `3 / 4 + 1 / √7`. -/
theorem three_fourths_add_inv_sqrt_seven_bounds :
    (1.12796 : ℝ) < 3 / 4 + 1 / Real.sqrt 7 ∧ 3 / 4 + 1 / Real.sqrt 7 < 1.12797 := by
  have hlo : (0.37796 : ℝ) < 1 / Real.sqrt 7 :=
    lt_div_sqrt_of_sq (by norm_num) (by norm_num) (by norm_num)
  have hhi : 1 / Real.sqrt 7 < (0.37797 : ℝ) :=
    div_sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Global strict upper bound `grunskyAuxF1 y < 1.02609` on `0 ≤ y ≤ 1 / 2`. -/
theorem grunskyAuxF1_lt {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    grunskyAuxF1 y < 1.02609 := by
  rw [grunskyAuxF1_apply]
  have hr7 : 4 / Real.sqrt 7 < 4 * (1259 / 3331 : ℝ) :=
    div_sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num)
  have hu : 0 ≤ 1 - 3 * y ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (1 - 3 * y ^ 2) ≤
      ((112 / 129 : ℝ) ^ 2 + (1 - 3 * y ^ 2)) / (2 * (112 / 129)) :=
    sqrt_le_amgm hu (by norm_num)
  have hstep1 : 4 / Real.sqrt 7 * y * Real.sqrt (1 - 3 * y ^ 2) ≤
      4 * (1259 / 3331) * y * (((112 / 129 : ℝ) ^ 2 + (1 - 3 * y ^ 2)) / (2 * (112 / 129))) := by
    have h2 : 0 ≤ y * Real.sqrt (1 - 3 * y ^ 2) := mul_nonneg hy0 (Real.sqrt_nonneg _)
    have h3 : 4 / Real.sqrt 7 * (y * Real.sqrt (1 - 3 * y ^ 2)) ≤
        4 * (1259 / 3331) * (y * Real.sqrt (1 - 3 * y ^ 2)) :=
      mul_le_mul_of_nonneg_right hr7.le h2
    have h4 : 4 * (1259 / 3331 : ℝ) * (y * Real.sqrt (1 - 3 * y ^ 2)) ≤
        4 * (1259 / 3331) * (y * (((112 / 129 : ℝ) ^ 2 + (1 - 3 * y ^ 2)) / (2 * (112 / 129)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt hy0) (by norm_num)
    linarith
  have hpoly : (4 / 5 : ℝ) + (2 * (1259 / 3331) * ((112 / 129) ^ 2 + 1) / (112 / 129)) * y +
      (-12 / 5) * y ^ 2 + (2 - 6 * (1259 / 3331) / (112 / 129)) * y ^ 3 < 1.02609 :=
    cubic_lt_of_taylor (xs := 43 / 150) hy0 (by norm_num) (by norm_num) (by norm_num)
  have hrew : 2 * y ^ 3 + 4 / 5 * (1 - 3 * y ^ 2) +
      4 * (1259 / 3331) * y * (((112 / 129 : ℝ) ^ 2 + (1 - 3 * y ^ 2)) / (2 * (112 / 129))) =
      (4 / 5 : ℝ) + (2 * (1259 / 3331) * ((112 / 129) ^ 2 + 1) / (112 / 129)) * y +
        (-12 / 5) * y ^ 2 + (2 - 6 * (1259 / 3331) / (112 / 129)) * y ^ 3 := by
    ring
  linarith

/-- Explicit attaining witness `(1.026 : ℝ) < grunskyAuxF1 (0.28667 : ℝ)`. -/
theorem grunskyAuxF1_witness : (1.026 : ℝ) < grunskyAuxF1 (0.28667 : ℝ) := by
  rw [grunskyAuxF1_apply]
  have hr7 : 4 * (0.3779 : ℝ) < 4 / Real.sqrt 7 :=
    lt_div_sqrt_of_sq (by norm_num) (by norm_num) (by norm_num)
  have hs : (0.868 : ℝ) < Real.sqrt (1 - 3 * (0.28667 : ℝ) ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hmul : 4 * (0.3779 : ℝ) * 0.28667 * 0.868 <
      4 / Real.sqrt 7 * 0.28667 * Real.sqrt (1 - 3 * (0.28667 : ℝ) ^ 2) :=
    mul_lt_mul' (by nlinarith) hs (by norm_num) (by positivity)
  linarith [show (1.026 : ℝ) < 2 * (0.28667 : ℝ) ^ 3 + 4 / 5 * (1 - 3 * 0.28667 ^ 2) +
      4 * 0.3779 * 0.28667 * 0.868 by norm_num]

/-! ### Case `a₃ = 0` bounds and witnesses -/

/-- Exact value of `grunskyAuxF2` at `x = 1 / 2`. -/
theorem grunskyAuxF2_half :
    grunskyAuxF2 (1 / 2) = 1 / 4 * Real.sqrt (21 / 5) + 5 / 8 := by
  rw [grunskyAuxF2_apply]
  have h1 : (1 - (1 / 2 : ℝ) ^ 2 - 27 / 4 * (1 / 2 : ℝ) ^ 4 : ℝ) = 21 / 64 := by norm_num
  rw [h1, Real.sqrt_div (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), Real.sqrt_div (by norm_num)]
  ring

/-- Global upper bound for `grunskyAuxF2` on `0 ≤ x ≤ 1 / 2`. -/
theorem grunskyAuxF2_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    grunskyAuxF2 x ≤ 1 / 4 * Real.sqrt (21 / 5) + 5 / 8 := by
  rw [grunskyAuxF2_apply]
  have hu : 0 ≤ 1 - x ^ 2 - 27 / 4 * x ^ 4 := rad_a3_zero_nonneg hx0 hx
  have hs105_pos : 0 < Real.sqrt 105 := Real.sqrt_pos.mpr (by norm_num)
  have hs21_pos : 0 < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs105_eq : Real.sqrt 5 * Real.sqrt 21 = Real.sqrt 105 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsqrt : Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) ≤
      ((Real.sqrt 21 / 8) ^ 2 + (1 - x ^ 2 - 27 / 4 * x ^ 4)) / (2 * (Real.sqrt 21 / 8)) :=
    sqrt_le_amgm hu (by positivity)
  have h1 : 2 / Real.sqrt 5 * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) ≤
      1 / 4 * Real.sqrt (21 / 5) +
        (8 / Real.sqrt 105) * ((1 - x ^ 2 - 27 / 4 * x ^ 4) - 21 / 64) := by
    have hm := mul_le_mul_of_nonneg_left hsqrt (div_nonneg zero_le_two hs5_pos.le)
    have hid : 2 / Real.sqrt 5 *
        (((Real.sqrt 21 / 8) ^ 2 + (1 - x ^ 2 - 27 / 4 * x ^ 4)) / (2 * (Real.sqrt 21 / 8))) =
        1 / 4 * Real.sqrt (21 / 5) +
          (8 / Real.sqrt 105) * ((1 - x ^ 2 - 27 / 4 * x ^ 4) - 21 / 64) := by
      rw [Real.sqrt_div (by norm_num)]
      have h21_2 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
      have h21_3 : Real.sqrt 21 ^ 3 = 21 * Real.sqrt 21 := by
        calc
          Real.sqrt 21 ^ 3 = Real.sqrt 21 ^ 2 * Real.sqrt 21 := by ring
          _ = 21 * Real.sqrt 21 := by rw [h21_2]
      field_simp [hs5_pos.ne', hs21_pos.ne', hs105_pos.ne']
      rw [← hs105_eq]
      ring_nf
      rw [h21_3]
      ring
    linarith
  have hs105_ge : (10 : ℝ) ≤ Real.sqrt 105 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have h8div : 8 / Real.sqrt 105 ≤ (4 / 5 : ℝ) := by
    rw [div_le_iff₀ hs105_pos]
    linarith
  have hpoly_nonneg : 0 ≤ (1 / 2 - x) * (5 * (x ^ 2 + 1 / 2 * x + 1 / 4) -
      (8 / Real.sqrt 105) * (27 / 4 * x ^ 3 + 27 / 8 * x ^ 2 + 43 / 16 * x + 43 / 32)) := by
    have hcoeff : 0 ≤ 27 / 4 * x ^ 3 + 27 / 8 * x ^ 2 + 43 / 16 * x + 43 / 32 := by positivity
    have hlow : (8 / Real.sqrt 105) * (27 / 4 * x ^ 3 + 27 / 8 * x ^ 2 + 43 / 16 * x + 43 / 32) ≤
        (4 / 5) * (27 / 4 * x ^ 3 + 27 / 8 * x ^ 2 + 43 / 16 * x + 43 / 32) :=
      mul_le_mul_of_nonneg_right h8div hcoeff
    have hrem : 0 ≤ 5 * (x ^ 2 + 1 / 2 * x + 1 / 4) -
        (4 / 5) * (27 / 4 * x ^ 3 + 27 / 8 * x ^ 2 + 43 / 16 * x + 43 / 32) := by
      have hid2 : 5 * (x ^ 2 + 1 / 2 * x + 1 / 4) -
          (4 / 5) * (27 / 4 * x ^ 3 + 27 / 8 * x ^ 2 + 43 / 16 * x + 43 / 32) =
          7 / 40 + 1 / 20 * x * (7 - 8 * x) + 27 / 10 * x ^ 2 * (1 - 2 * x) := by ring
      have h78 : 0 ≤ 7 - 8 * x := by linarith
      have h12 : 0 ≤ 1 - 2 * x := by linarith
      linarith [show 0 ≤ 1 / 20 * x * (7 - 8 * x) + 27 / 10 * x ^ 2 * (1 - 2 * x) by positivity]
    exact mul_nonneg (by linarith) (by linarith)
  have hdiff : (1 / 4 * Real.sqrt (21 / 5) + 5 / 8) -
      (1 / 4 * Real.sqrt (21 / 5) +
        (8 / Real.sqrt 105) * ((1 - x ^ 2 - 27 / 4 * x ^ 4) - 21 / 64) + 5 * x ^ 3) =
      (1 / 2 - x) * (5 * (x ^ 2 + 1 / 2 * x + 1 / 4) -
        (8 / Real.sqrt 105) * (27 / 4 * x ^ 3 + 27 / 8 * x ^ 2 + 43 / 16 * x + 43 / 32)) := by
    ring
  linarith

/-- Rational enclosure `(1.1373, 1.1374)` for `1 / 4 * √(21 / 5) + 5 / 8`. -/
theorem grunskyAuxF2_max_bounds :
    (1.1373 : ℝ) < 1 / 4 * Real.sqrt (21 / 5) + 5 / 8 ∧
      1 / 4 * Real.sqrt (21 / 5) + 5 / 8 < 1.1374 := by
  have hlo : (2.0492 : ℝ) < Real.sqrt (21 / 5) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt (21 / 5) < (2.0496 : ℝ) :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  constructor <;> linarith

/-- Global strict upper bound `grunskyAuxF3 x < 1.674896578` on `0 ≤ x ≤ 1 / 2`. -/
theorem grunskyAuxF3_lt {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    grunskyAuxF3 x < 1.674896578 := by
  rw [grunskyAuxF3_apply]
  have hr7 : 2 / Real.sqrt 7 < 2 * (56641 / 149858 : ℝ) :=
    div_sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num)
  have hr5 : 6 / Real.sqrt 5 < 6 * (75025 / 167761 : ℝ) :=
    div_sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num)
  have hu : 0 ≤ 1 - x ^ 2 - 27 / 4 * x ^ 4 := rad_a3_zero_nonneg hx0 hx
  have hsqrt : Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) ≤
      ((74481 / 100000 : ℝ) ^ 2 + (1 - x ^ 2 - 27 / 4 * x ^ 4)) / (2 * (74481 / 100000)) :=
    sqrt_le_amgm hu (by norm_num)
  have hlin : 2 / Real.sqrt 7 + 6 / Real.sqrt 5 * x ≤
      2 * (56641 / 149858) + 6 * (75025 / 167761) * x := by
    have h2 : 6 / Real.sqrt 5 * x ≤ 6 * (75025 / 167761 : ℝ) * x :=
      mul_le_mul_of_nonneg_right hr5.le hx0
    linarith
  have hprod : (2 / Real.sqrt 7 + 6 / Real.sqrt 5 * x) * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) ≤
      (2 * (56641 / 149858) + 6 * (75025 / 167761) * x) *
        (((74481 / 100000 : ℝ) ^ 2 + (1 - x ^ 2 - 27 / 4 * x ^ 4)) / (2 * (74481 / 100000))) :=
    mul_le_mul hlin hsqrt (Real.sqrt_nonneg _) (by positivity)
  have hpoly :
      (56641 / 149858 : ℝ) * ((74481 / 100000) ^ 2 + 1) / (74481 / 100000) +
        (3 * (75025 / 167761) * ((74481 / 100000) ^ 2 + 1) / (74481 / 100000)) * x +
        (-(56641 / 149858) / (74481 / 100000)) * x ^ 2 +
        (-3 * (75025 / 167761) / (74481 / 100000)) * x ^ 3 +
        (25 / 4 - 27 / 4 * (56641 / 149858) / (74481 / 100000)) * x ^ 4 +
        (-81 / 4 * (75025 / 167761) / (74481 / 100000)) * x ^ 5 < 1.674896578 :=
    quintic_lt_of_taylor (xs := 43957899 / 100000000) (c2e := 4) hx0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrew : (2 * (56641 / 149858 : ℝ) + 6 * (75025 / 167761) * x) *
      (((74481 / 100000 : ℝ) ^ 2 + (1 - x ^ 2 - 27 / 4 * x ^ 4)) / (2 * (74481 / 100000))) +
      25 / 4 * x ^ 4 =
      (56641 / 149858 : ℝ) * ((74481 / 100000) ^ 2 + 1) / (74481 / 100000) +
        (3 * (75025 / 167761) * ((74481 / 100000) ^ 2 + 1) / (74481 / 100000)) * x +
        (-(56641 / 149858) / (74481 / 100000)) * x ^ 2 +
        (-3 * (75025 / 167761) / (74481 / 100000)) * x ^ 3 +
        (25 / 4 - 27 / 4 * (56641 / 149858) / (74481 / 100000)) * x ^ 4 +
        (-81 / 4 * (75025 / 167761) / (74481 / 100000)) * x ^ 5 := by
    ring
  linarith

/-- Explicit attaining witness `(1.674896577 : ℝ) < grunskyAuxF3 (0.43957885 : ℝ)`. -/
theorem grunskyAuxF3_witness : (1.674896577 : ℝ) < grunskyAuxF3 (0.43957885 : ℝ) := by
  rw [grunskyAuxF3_apply]
  have hr7 : 2 * (68833 / 182115 : ℝ) < 2 / Real.sqrt 7 :=
    lt_div_sqrt_of_sq (by norm_num) (by norm_num) (by norm_num)
  have hr5 : 6 * (121393 / 271443 : ℝ) < 6 / Real.sqrt 5 :=
    lt_div_sqrt_of_sq (by norm_num) (by norm_num) (by norm_num)
  have hs : (483470 / 649119 : ℝ) <
      Real.sqrt (1 - (0.43957885 : ℝ) ^ 2 - 27 / 4 * (0.43957885 : ℝ) ^ 4) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlin : 2 * (68833 / 182115 : ℝ) + 6 * (121393 / 271443) * 0.43957885 <
      2 / Real.sqrt 7 + 6 / Real.sqrt 5 * 0.43957885 := by
    nlinarith
  have hmul : (2 * (68833 / 182115 : ℝ) + 6 * (121393 / 271443) * 0.43957885) * (483470 / 649119) <
      (2 / Real.sqrt 7 + 6 / Real.sqrt 5 * 0.43957885) *
        Real.sqrt (1 - (0.43957885 : ℝ) ^ 2 - 27 / 4 * (0.43957885 : ℝ) ^ 4) :=
    mul_lt_mul' hlin.le hs (by norm_num) (by positivity)
  linarith [show (1.674896577 : ℝ) <
      (2 * (68833 / 182115 : ℝ) + 6 * (121393 / 271443) * 0.43957885) * (483470 / 649119) +
        25 / 4 * (0.43957885 : ℝ) ^ 4 by norm_num]

/-- Exact value of `grunskyAuxF4` at `x = 1 / 2`. -/
theorem grunskyAuxF4_half :
    grunskyAuxF4 (1 / 2) = 1 / 4 * Real.sqrt (21 / 5) + 5 / 8 := by
  have hid : grunskyAuxF4 (1 / 2) = 2 * (1 / 2) * grunskyAuxF2 (1 / 2) := by
    rw [grunskyAuxF4_apply, grunskyAuxF2_apply]
    ring
  rw [hid, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, grunskyAuxF2_half]

/-- Global upper bound for `grunskyAuxF4` on `0 ≤ x ≤ 1 / 2`. -/
theorem grunskyAuxF4_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    grunskyAuxF4 x ≤ 1 / 4 * Real.sqrt (21 / 5) + 5 / 8 := by
  have hid : grunskyAuxF4 x = 2 * x * grunskyAuxF2 x := by
    rw [grunskyAuxF4_apply, grunskyAuxF2_apply]
    ring
  have hf2_nonneg : 0 ≤ grunskyAuxF2 x := by
    rw [grunskyAuxF2_apply]
    positivity
  calc
    grunskyAuxF4 x = 2 * x * grunskyAuxF2 x := hid
    _ ≤ 1 * grunskyAuxF2 x := mul_le_mul_of_nonneg_right (by linarith) hf2_nonneg
    _ = grunskyAuxF2 x := one_mul _
    _ ≤ 1 / 4 * Real.sqrt (21 / 5) + 5 / 8 := grunskyAuxF2_le hx0 hx

/-- Coupled Grunsky upper bound `‖-(4 * z ^ 2) - 4 * x ^ 3 * z - 8 * x ^ 2 * w‖ < 0.6647958756`
for `|H_3(1)|` when `a_3 = 0`. -/
theorem norm_H3_a3_zero_lt {x : ℝ} {z w : ℂ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
    (hzw : 5 * ‖z‖ ^ 2 + 7 * ‖w‖ ^ 2 ≤ 1 - x ^ 2 - 27 / 4 * x ^ 4)
    (hz : ‖z + ((11 / 6 * x ^ 3 : ℝ) : ℂ)‖ ≤ 1 / 3 * Real.sqrt (1 - 27 / 4 * x ^ 4)) :
    ‖-(4 * z ^ 2) - 4 * (x : ℂ) ^ 3 * z - 8 * (x : ℂ) ^ 2 * w‖ < 0.6647958756 := by
  have htri : ‖-(4 * z ^ 2) - 4 * (x : ℂ) ^ 3 * z - 8 * (x : ℂ) ^ 2 * w‖ ≤
      4 * ‖z‖ * ‖z + (x : ℂ) ^ 3‖ + 8 * x ^ 2 * ‖w‖ := by
    have hrew : -(4 * z ^ 2) - 4 * (x : ℂ) ^ 3 * z - 8 * (x : ℂ) ^ 2 * w =
        -(4 * z * (z + (x : ℂ) ^ 3)) - 8 * (x : ℂ) ^ 2 * w := by ring
    rw [hrew]
    calc
      ‖-(4 * z * (z + (x : ℂ) ^ 3)) - 8 * (x : ℂ) ^ 2 * w‖
          ≤ ‖-(4 * z * (z + (x : ℂ) ^ 3))‖ + ‖8 * (x : ℂ) ^ 2 * w‖ := norm_sub_le _ _
      _ = 4 * ‖z‖ * ‖z + (x : ℂ) ^ 3‖ + 8 * x ^ 2 * ‖w‖ := by
        rw [norm_neg, Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat,
          Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_pow,
          Complex.norm_of_nonneg hx0]
  have hrad : 1 - 27 / 4 * x ^ 4 ≤ 1 := by nlinarith [sq_nonneg x]
  have hrad0 : 0 ≤ 1 - 27 / 4 * x ^ 4 := by
    linarith [rad_a3_zero_nonneg hx0 hx, sq_nonneg x]
  by_cases hx14 : x ≤ 1 / 4
  · have hsqrt1 : Real.sqrt (1 - 27 / 4 * x ^ 4) ≤ 1 := Real.sqrt_le_one.mpr hrad
    have hzx3 : ‖z + (x : ℂ) ^ 3‖ ≤ 133 / 384 := by
      have hsplit : z + (x : ℂ) ^ 3 =
          (z + ((11 / 6 * x ^ 3 : ℝ) : ℂ)) - ((5 / 6 * x ^ 3 : ℝ) : ℂ) := by
        push_cast; ring
      have hx3 : 0 ≤ 5 / 6 * x ^ 3 := by positivity
      have h56 : ‖((5 / 6 * x ^ 3 : ℝ) : ℂ)‖ = 5 / 6 * x ^ 3 := Complex.norm_of_nonneg hx3
      have hsub := norm_sub_le (z + ((11 / 6 * x ^ 3 : ℝ) : ℂ)) ((5 / 6 * x ^ 3 : ℝ) : ℂ)
      rw [← hsplit, h56] at hsub
      have hx3_le : x ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := by nlinarith [sq_nonneg x]
      linarith
    have hR : 5 * ‖z‖ ^ 2 + 7 * ‖w‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    have hx2_le : x ^ 2 ≤ 1 / 16 := by nlinarith
    have hlin : 4 * ‖z‖ * ‖z + (x : ℂ) ^ 3‖ + 8 * x ^ 2 * ‖w‖ ≤
        (133 / 96 : ℝ) * ‖z‖ + (1 / 2 : ℝ) * ‖w‖ := by
      have h1 : 4 * ‖z‖ * ‖z + (x : ℂ) ^ 3‖ ≤ (133 / 96 : ℝ) * ‖z‖ := by
        nlinarith [norm_nonneg z]
      have h2 : 8 * x ^ 2 * ‖w‖ ≤ (1 / 2 : ℝ) * ‖w‖ := by
        nlinarith [norm_nonneg w]
      linarith
    have hcs : 35 * ((133 / 96 : ℝ) * ‖z‖ + (1 / 2 : ℝ) * ‖w‖) ^ 2 ≤
        (7 * (133 / 96 : ℝ) ^ 2 + 5 * (1 / 2 : ℝ) ^ 2) * (5 * ‖z‖ ^ 2 + 7 * ‖w‖ ^ 2) := by
      nlinarith [sq_nonneg (7 * (133 / 96 : ℝ) * ‖w‖ - 5 * (1 / 2 : ℝ) * ‖z‖)]
    have hsq_lt : ((133 / 96 : ℝ) * ‖z‖ + (1 / 2 : ℝ) * ‖w‖) ^ 2 < (0.6647958756 : ℝ) ^ 2 := by
      nlinarith
    have hpos : (133 / 96 : ℝ) * ‖z‖ + (1 / 2 : ℝ) * ‖w‖ < 0.6647958756 := by
      nlinarith [norm_nonneg z, norm_nonneg w]
    linarith
  · have hxgt : 1 / 4 < x := lt_of_not_ge hx14
    have hid : ‖z + (x : ℂ) ^ 3‖ ^ 2 =
        6 / 11 * ‖z + ((11 / 6 * x ^ 3 : ℝ) : ℂ)‖ ^ 2 + 5 / 11 * ‖z‖ ^ 2 - 5 / 6 * x ^ 6 := by
      have hre : ((x : ℂ) ^ 3) = ((x ^ 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [hre, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
      ring
    have hz_sq : ‖z + ((11 / 6 * x ^ 3 : ℝ) : ℂ)‖ ^ 2 ≤ 1 / 9 * (1 - 27 / 4 * x ^ 4) := by
      have hsq : ‖z + ((11 / 6 * x ^ 3 : ℝ) : ℂ)‖ ^ 2 ≤
          (1 / 3 * Real.sqrt (1 - 27 / 4 * x ^ 4)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hz 2
      rwa [mul_pow, Real.sq_sqrt hrad0, show ((1 / 3 : ℝ) ^ 2 = 1 / 9) by norm_num] at hsq
    have hzx3_sq : ‖z + (x : ℂ) ^ 3‖ ^ 2 ≤
        2 / 33 * (1 - 27 / 4 * x ^ 4) + 5 / 11 * ‖z‖ ^ 2 - 5 / 6 * x ^ 6 := by
      linarith
    have ham1 : 4 * ‖z‖ * ‖z + (x : ℂ) ^ 3‖ ≤ 2 * (‖z‖ ^ 2 + ‖z + (x : ℂ) ^ 3‖ ^ 2) := by
      nlinarith [sq_nonneg (‖z‖ - ‖z + (x : ℂ) ^ 3‖)]
    have ham2 : 8 * x ^ 2 * ‖w‖ ≤ 224 / 55 * ‖w‖ ^ 2 + 55 / 14 * x ^ 4 := by
      nlinarith [sq_nonneg (56 * ‖w‖ - 55 * x ^ 2)]
    have hsum : 4 * ‖z‖ * ‖z + (x : ℂ) ^ 3‖ + 8 * x ^ 2 * ‖w‖ ≤
        116 / 165 - 32 / 55 * x ^ 2 - 629 / 770 * x ^ 4 - 5 / 3 * x ^ 6 := by
      linarith
    have hx2 : 1 / 16 < x ^ 2 := by nlinarith
    have hx4 : 1 / 256 < x ^ 4 := by nlinarith [sq_nonneg x]
    have hx6 : 0 ≤ x ^ 6 := by positivity
    linarith

/-! ### Coefficient-difference bounds and witnesses -/

/-- Global strict upper bound `grunskyAuxF6 x y < 1.75186` on `0 ≤ x ≤ 1`, `0 ≤ y`,
`3 * y ^ 2 ≤ 1 - x ^ 2`. -/
theorem grunskyAuxF6_lt {x y : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1) (hy0 : 0 ≤ y)
    (hy : 3 * y ^ 2 ≤ 1 - x ^ 2) : grunskyAuxF6 x y < 1.75186 := by
  rw [grunskyAuxF6_apply]
  set r : ℝ := Real.sqrt (1 - x ^ 2 - 3 * y ^ 2)
  have hr0 : 0 ≤ 1 - x ^ 2 - 3 * y ^ 2 := by linarith
  have hr2 : r ^ 2 = 1 - x ^ 2 - 3 * y ^ 2 := Real.sq_sqrt hr0
  have hcs_sq : (2 / Real.sqrt 5 * r + 4 * x * y) ^ 2 ≤ (4 / 5 + 16 / 3 * x ^ 2) * (1 - x ^ 2) := by
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hdiv5 : 2 / Real.sqrt 5 = 2 / 5 * Real.sqrt 5 := by
      rw [div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne']
      nlinarith [hs5]
    have hlag : 15 * ((4 / 5 + 16 / 3 * x ^ 2) * (r ^ 2 + 3 * y ^ 2) -
        (2 / Real.sqrt 5 * r + 4 * x * y) ^ 2) = (6 * y - 4 * Real.sqrt 5 * x * r) ^ 2 := by
      rw [hdiv5]
      ring_nf
      rw [hs5]
      ring
    have hr3y : r ^ 2 + 3 * y ^ 2 = 1 - x ^ 2 := by linarith
    rw [hr3y] at hlag
    nlinarith [sq_nonneg (6 * y - 4 * Real.sqrt 5 * x * r)]
  have hq0 : 0 ≤ (4 / 5 + 16 / 3 * x ^ 2) * (1 - x ^ 2) := by
    have hx1 : 0 ≤ 1 - x ^ 2 := by
      rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
      exact mul_nonneg (sub_nonneg.mpr hx) (add_nonneg zero_le_one hx0)
    exact mul_nonneg (by positivity) hx1
  have hterm_nonneg : 0 ≤ 2 / Real.sqrt 5 * r + 4 * x * y := by positivity
  have hle_sqrt : 2 / Real.sqrt 5 * r + 4 * x * y ≤
      Real.sqrt ((4 / 5 + 16 / 3 * x ^ 2) * (1 - x ^ 2)) := by
    rw [← Real.sqrt_sq hterm_nonneg]
    exact Real.sqrt_le_sqrt hcs_sq
  have hamgm : Real.sqrt ((4 / 5 + 16 / 3 * x ^ 2) * (1 - x ^ 2)) ≤
      ((7 / 6 : ℝ) ^ 2 + (4 / 5 + 16 / 3 * x ^ 2) * (1 - x ^ 2)) / (2 * (7 / 6)) :=
    sqrt_le_amgm hq0 (by norm_num)
  have hpoly : ((7 / 6 : ℝ) ^ 2 + 4 / 5) / (2 * (7 / 6)) + 0 * x +
      (68 / 15 / (2 * (7 / 6))) * x ^ 2 + 1 * x ^ 3 +
      (-(16 / 3) / (2 * (7 / 6))) * x ^ 4 + 0 * x ^ 5 < 1.75186 :=
    quintic_lt_of_taylor (xs := 46 / 55) (c2e := 3 / 10) hx0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrew : ((7 / 6 : ℝ) ^ 2 + (4 / 5 + 16 / 3 * x ^ 2) * (1 - x ^ 2)) / (2 * (7 / 6)) + x ^ 3 =
      ((7 / 6 : ℝ) ^ 2 + 4 / 5) / (2 * (7 / 6)) + 0 * x +
        (68 / 15 / (2 * (7 / 6))) * x ^ 2 + 1 * x ^ 3 +
        (-(16 / 3) / (2 * (7 / 6))) * x ^ 4 + 0 * x ^ 5 := by
    ring
  linarith

/-- Explicit attaining witness `(1.75185 : ℝ) < grunskyAuxF6 (0.83634 : ℝ) (0.2872 : ℝ)`
inside the domain `3 * y ^ 2 ≤ 1 - x ^ 2`. -/
theorem grunskyAuxF6_witness :
    (1.75185 : ℝ) < grunskyAuxF6 (0.83634 : ℝ) (0.2872 : ℝ) ∧
      3 * (0.2872 : ℝ) ^ 2 ≤ 1 - (0.83634 : ℝ) ^ 2 := by
  refine ⟨?_, by norm_num⟩
  rw [grunskyAuxF6_apply]
  have hr5 : 2 * (0.447213 : ℝ) < 2 / Real.sqrt 5 :=
    lt_div_sqrt_of_sq (by norm_num) (by norm_num) (by norm_num)
  have hs : (0.230399 : ℝ) < Real.sqrt (1 - (0.83634 : ℝ) ^ 2 - 3 * (0.2872 : ℝ) ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hmul : 2 * (0.447213 : ℝ) * 0.230399 <
      2 / Real.sqrt 5 * Real.sqrt (1 - (0.83634 : ℝ) ^ 2 - 3 * (0.2872 : ℝ) ^ 2) :=
    mul_lt_mul' hr5.le hs (by norm_num) (by positivity)
  linarith [show (1.75185 : ℝ) < 2 * (0.447213 : ℝ) * 0.230399 + 4 * 0.83634 * 0.2872 +
      (0.83634 : ℝ) ^ 3 by norm_num]

/-- Upper bound for `2 / √7 * √(1 - 3 * y ^ 2) + y ^ 2` on `0 ≤ y ≤ 1 / 2`. -/
theorem bound_th6_part2 {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    2 / Real.sqrt 7 * Real.sqrt (1 - 3 * y ^ 2) + y ^ 2 ≤ 2 / Real.sqrt 7 := by
  set u : ℝ := Real.sqrt (1 - 3 * y ^ 2)
  have hu2 : u ^ 2 = 1 - 3 * y ^ 2 := Real.sq_sqrt (by nlinarith)
  have hu_le : u ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have h23 : (2 / 3 : ℝ) < 2 / Real.sqrt 7 :=
    lt_div_sqrt_of_sq (by norm_num) (by norm_num) (by norm_num)
  have hfac : 0 ≤ (1 - u) * (2 / Real.sqrt 7 - (1 + u) / 3) :=
    mul_nonneg (by linarith) (by linarith)
  have hdiff : 2 / Real.sqrt 7 - (2 / Real.sqrt 7 * u + y ^ 2) =
      (1 - u) * (2 / Real.sqrt 7 - (1 + u) / 3) := by
    have hy2 : y ^ 2 = (1 - u ^ 2) / 3 := by linarith
    rw [hy2]
    ring
  linarith

/-- Rational enclosure `(0.7559, 0.7560)` for `2 / √7`. -/
theorem two_div_sqrt_seven_bounds :
    (0.7559 : ℝ) < 2 / Real.sqrt 7 ∧ 2 / Real.sqrt 7 < 0.7560 := by
  have hlo : (0.7559 : ℝ) < 2 / Real.sqrt 7 :=
    lt_div_sqrt_of_sq (by norm_num) (by norm_num) (by norm_num)
  have hhi : 2 / Real.sqrt 7 < (0.7560 : ℝ) :=
    div_sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hlo, hhi⟩

/-- Comparison bound `3 / 4 + 1 / √7 ≤ 5 / 4 + 1 / √15`. -/
theorem three_fourths_add_inv_sqrt_seven_le :
    3 / 4 + 1 / Real.sqrt 7 ≤ 5 / 4 + 1 / Real.sqrt 15 := by
  have h1 : 3 / 4 + 1 / Real.sqrt 7 < 1.12797 := three_fourths_add_inv_sqrt_seven_bounds.2
  have h2 : (0 : ℝ) < 1 / Real.sqrt 15 := by positivity
  linarith

/-- Comparison bound `1 / 4 * √(21 / 5) + 5 / 8 ≤ (√37 + 13) / 12`. -/
theorem grunskyAuxF2_max_le_th2 :
    1 / 4 * Real.sqrt (21 / 5) + 5 / 8 ≤ (Real.sqrt 37 + 13) / 12 := by
  have h1 : 1 / 4 * Real.sqrt (21 / 5) + 5 / 8 < 1.1374 := grunskyAuxF2_max_bounds.2
  have h2 : (6 : ℝ) < Real.sqrt 37 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- Comparison bound `1.674896578 ≤ 1 / 4 * √(757 / 15) + 1`. -/
theorem th5_bound_le_th2 :
    (1.674896578 : ℝ) ≤ 1 / 4 * Real.sqrt (757 / 15) + 1 := by
  have h1 : (7 : ℝ) < Real.sqrt (757 / 15) := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

end Papers.arxiv_2411_13102
