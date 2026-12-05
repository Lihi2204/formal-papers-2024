module

/- Source paper attribution (adapted work):
   Adapted from: Luis Chiner Carrillo, "Generalized Loci on Real Inner Product Vector Spaces",
   arXiv:2402.17884v1, https://arxiv.org/abs/2402.17884v1.
   Copyright (c) 2024 Luis Chiner Carrillo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensor is implied.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Triangle Geometry and Projection Norm Bounds in Real Inner Product Spaces

Triangle identities (Law of Cosines, Law of Sines, and orthogonal-projection decomposition of
`‖x + y‖ ^ 2`) together with two-vector and iterated `(m + 1)`-vector projection norm bounds and
multi-vector triangle inequalities on arbitrary real inner product spaces (without
finite-dimensionality assumptions).

## Main declarations

- **Law of Cosines for vector sums**:
  - `Papers.arxiv_2402_17884.norm_add_sq_eq_norm_sq_add_norm_sq_add_two_mul_cos_angle`.
- **Law of Sines and non-degeneracy characterization**:
  - `Papers.arxiv_2402_17884.linearIndependent_pair_iff_abs_inner_lt_norm_mul_norm`,
    `Papers.arxiv_2402_17884.norm_sq_mul_norm_sq_sub_inner_sq_pos`,
    `Papers.arxiv_2402_17884.sin_angle_pos_of_abs_inner_lt`,
    `Papers.arxiv_2402_17884.sin_angle_left_add_pos_of_abs_inner_lt`,
    `Papers.arxiv_2402_17884.sin_angle_right_add_pos_of_abs_inner_lt`,
    `Papers.arxiv_2402_17884.norm_add_div_sin_angle_eq`,
    `Papers.arxiv_2402_17884.norm_div_sin_angle_left_add_eq`,
    `Papers.arxiv_2402_17884.norm_div_sin_angle_right_add_eq`,
    `Papers.arxiv_2402_17884.law_of_sines_add`,
    `Papers.arxiv_2402_17884.law_of_sines_add_of_linearIndependent`,
    `Papers.arxiv_2402_17884.norm_add_mul_sin_angle_left_add`.
- **Squared length decomposition and two-vector projection bounds**:
  - `Papers.arxiv_2402_17884.norm_add_sq_eq_norm_sq_mul_sin_angle_sq_add`,
    `Papers.arxiv_2402_17884.normAddLower`, `Papers.arxiv_2402_17884.normAddUpper`,
    `Papers.arxiv_2402_17884.normAddLower_def`, `Papers.arxiv_2402_17884.normAddUpper_def`,
    `normAddUpper_nonneg`, `normAddLower_le_norm_add`,
    `Papers.arxiv_2402_17884.norm_add_sq_le_add_sq_div`,
    `Papers.arxiv_2402_17884.norm_add_le_normAddUpper`,
    `Papers.arxiv_2402_17884.normAddLower_le_normAddUpper`,
    `Papers.arxiv_2402_17884.normAddUpper_sq`.
- **Iterated `(m + 1)`-vector projection norm bounds and multi-vector triangle inequality**:
  - `Papers.arxiv_2402_17884.iteratedTailSum`, `Papers.arxiv_2402_17884.iteratedNormLower`,
    `Papers.arxiv_2402_17884.iteratedNormSqUpper`, `Papers.arxiv_2402_17884.iteratedNormUpper`,
    `Papers.arxiv_2402_17884.iteratedTailSum_def`, `Papers.arxiv_2402_17884.iteratedNormLower_def`,
    `iteratedNormSqUpper_def`, `iteratedNormUpper_def`,
    `Papers.arxiv_2402_17884.iteratedNormSqUpper_nonneg`,
    `Papers.arxiv_2402_17884.iteratedNormUpper_nonneg`,
    `Papers.arxiv_2402_17884.iteratedNormLower_eq_normAddLower`,
    `Papers.arxiv_2402_17884.iteratedNormLower_le_norm_sum`,
    `Papers.arxiv_2402_17884.norm_sum_sq_le_iteratedNormSqUpper`,
    `Papers.arxiv_2402_17884.norm_sum_le_iteratedNormUpper`,
    `iteratedNormLower_two`, `iteratedNormUpper_two`,
    `Papers.arxiv_2402_17884.norm_sum_smul_le_sum_abs_mul_norm`,
    `Papers.arxiv_2402_17884.norm_sum_smul_le_sum_mul_norm_of_nonneg`.

## Source correspondence

Formalizes results from Luis Chiner Carrillo, *Generalized Loci on Real Inner Product Vector
Spaces*, `arXiv:2402.17884v1`:

- Section 2.1, Theorem 6 (lines 408–451):
  `Papers.arxiv_2402_17884.norm_add_sq_eq_norm_sq_add_norm_sq_add_two_mul_cos_angle`.
- Section 2.1, Theorem 7 (lines 453–526):
  `Papers.arxiv_2402_17884.linearIndependent_pair_iff_abs_inner_lt_norm_mul_norm`,
  `Papers.arxiv_2402_17884.norm_add_div_sin_angle_eq`,
  `Papers.arxiv_2402_17884.norm_div_sin_angle_left_add_eq`,
  `Papers.arxiv_2402_17884.norm_div_sin_angle_right_add_eq`,
  `Papers.arxiv_2402_17884.law_of_sines_add`,
  `Papers.arxiv_2402_17884.law_of_sines_add_of_linearIndependent`,
  `Papers.arxiv_2402_17884.norm_add_mul_sin_angle_left_add`.
- Section 2.1, Theorem 8 (lines 530–583):
  `Papers.arxiv_2402_17884.norm_add_sq_eq_norm_sq_mul_sin_angle_sq_add`.
- Section 3.1, two-vector norm bounds (lines 746–759):
  `Papers.arxiv_2402_17884.normAddLower`, `Papers.arxiv_2402_17884.normAddUpper`,
  `Papers.arxiv_2402_17884.normAddLower_le_norm_add`,
  `Papers.arxiv_2402_17884.norm_add_sq_le_add_sq_div`,
  `Papers.arxiv_2402_17884.norm_add_le_normAddUpper`.
- Section 3.2, multi-vector triangle inequality and iterated projection norm bounds
  (lines 1564–1670):
  `Papers.arxiv_2402_17884.norm_sum_smul_le_sum_abs_mul_norm`,
  `Papers.arxiv_2402_17884.norm_sum_smul_le_sum_mul_norm_of_nonneg`,
  `Papers.arxiv_2402_17884.iteratedTailSum`, `Papers.arxiv_2402_17884.iteratedNormLower`,
  `Papers.arxiv_2402_17884.iteratedNormSqUpper`, `Papers.arxiv_2402_17884.iteratedNormUpper`,
  `Papers.arxiv_2402_17884.iteratedNormLower_le_norm_sum`,
  `Papers.arxiv_2402_17884.norm_sum_sq_le_iteratedNormSqUpper`,
  `Papers.arxiv_2402_17884.norm_sum_le_iteratedNormUpper`.
-/

@[expose] public section

open scoped InnerProductSpace
open InnerProductGeometry

namespace Papers.arxiv_2402_17884

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Law of Cosines for vector sums -/

/-- The Law of Cosines for the sum of two vectors in a real inner product space:
`‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ‖x‖ * ‖y‖ * Real.cos (angle x y)`. Holds unconditionally
for all `x y : V`. -/
theorem norm_add_sq_eq_norm_sq_add_norm_sq_add_two_mul_cos_angle (x y : V) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ‖x‖ * ‖y‖ * Real.cos (angle x y) := by
  rw [norm_add_sq_real, ← cos_angle_mul_norm_mul_norm x y]
  ring

/-! ### Law of Sines and non-degenerate vector triangles -/

/-- Two vectors in a real inner product space are linearly independent over `ℝ` if and only if
the strict Cauchy–Schwarz inequality `|⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖` holds. -/
theorem linearIndependent_pair_iff_abs_inner_lt_norm_mul_norm {x y : V} :
    LinearIndependent ℝ ![x, y] ↔ |⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖ := by
  rw [lt_iff_le_and_ne, and_iff_right (abs_real_inner_le_norm x y), linearIndependent_fin2]
  have htfae : |⟪x, y⟫_ℝ| = ‖x‖ * ‖y‖ ↔ y = 0 ∨ ∃ r : ℝ, x = r • y := by
    rw [real_inner_comm, mul_comm ‖x‖ ‖y‖]
    simpa only [Real.norm_eq_abs] using (norm_inner_eq_norm_tfae ℝ y x).out 1 3
  have hne : |⟪x, y⟫_ℝ| ≠ ‖x‖ * ‖y‖ ↔ y ≠ 0 ∧ ∀ r : ℝ, r • y ≠ x := by
    simpa only [not_or, not_exists, ne_eq, eq_comm] using not_congr htfae
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using hne.symm

private lemma left_ne_zero_of_abs_inner_lt {x y : V} (h : |⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖) : x ≠ 0 := by
  rintro rfl
  simp at h

private lemma right_ne_zero_of_abs_inner_lt {x y : V} (h : |⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖) : y ≠ 0 := by
  rintro rfl
  simp at h

private lemma add_ne_zero_of_abs_inner_lt {x y : V} (h : |⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖) : x + y ≠ 0 := by
  intro hxy
  have hy : y = -x := eq_neg_of_add_eq_zero_right hxy
  rw [hy, inner_neg_right, abs_neg, norm_neg, real_inner_self_eq_norm_mul_norm,
    abs_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg x))] at h
  exact lt_irrefl _ h

private lemma inner_sq_sub_eq_norm_sq (x y : V) :
    ⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ - ⟪x, y⟫_ℝ * ⟪x, y⟫_ℝ = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, sq ⟪x, y⟫_ℝ]

/-- Under the strict Cauchy–Schwarz inequality `|⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖`, the Gram determinant
`‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2` is strictly positive. -/
theorem norm_sq_mul_norm_sq_sub_inner_sq_pos {x y : V} (h : |⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖) :
    0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 := by
  have hsq : |⟪x, y⟫_ℝ| ^ 2 < (‖x‖ * ‖y‖) ^ 2 :=
    pow_lt_pow_left₀ h (abs_nonneg _) (by norm_num)
  rw [sq_abs, mul_pow] at hsq
  linarith

/-- Under the strict Cauchy–Schwarz inequality `|⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖`, the sine of `angle x y`
is strictly positive. -/
theorem sin_angle_pos_of_abs_inner_lt {x y : V} (h : |⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖) :
    0 < Real.sin (angle x y) := by
  have hx : x ≠ 0 := left_ne_zero_of_abs_inner_lt h
  have hy : y ≠ 0 := right_ne_zero_of_abs_inner_lt h
  rw [sin_angle hx hy, inner_sq_sub_eq_norm_sq]
  exact div_pos (Real.sqrt_pos.mpr (norm_sq_mul_norm_sq_sub_inner_sq_pos h))
    (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))

/-- Under the strict Cauchy–Schwarz inequality `|⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖`, the sine of
`angle x (x + y)` is strictly positive. -/
theorem sin_angle_left_add_pos_of_abs_inner_lt {x y : V} (h : |⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖) :
    0 < Real.sin (angle x (x + y)) := by
  have hx : x ≠ 0 := left_ne_zero_of_abs_inner_lt h
  have hxy : x + y ≠ 0 := add_ne_zero_of_abs_inner_lt h
  rw [sin_angle_add hx hxy, inner_sq_sub_eq_norm_sq]
  exact div_pos (Real.sqrt_pos.mpr (norm_sq_mul_norm_sq_sub_inner_sq_pos h))
    (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hxy))

/-- Under the strict Cauchy–Schwarz inequality `|⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖`, the sine of
`angle y (x + y)` is strictly positive. -/
theorem sin_angle_right_add_pos_of_abs_inner_lt {x y : V} (h : |⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖) :
    0 < Real.sin (angle y (x + y)) := by
  have h' : |⟪y, x⟫_ℝ| < ‖y‖ * ‖x‖ := by
    rwa [real_inner_comm, mul_comm ‖y‖ ‖x‖]
  simpa only [add_comm y x] using sin_angle_left_add_pos_of_abs_inner_lt h'

/-- Under `|⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖`, the ratio `‖x + y‖ / Real.sin (angle x y)` equals the
symmetric Gram-determinant quotient
`‖x‖ * ‖y‖ * ‖x + y‖ / Real.sqrt (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2)`. -/
theorem norm_add_div_sin_angle_eq {x y : V} (h : |⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖) :
    ‖x + y‖ / Real.sin (angle x y) =
      ‖x‖ * ‖y‖ * ‖x + y‖ / Real.sqrt (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2) := by
  rw [sin_angle (left_ne_zero_of_abs_inner_lt h) (right_ne_zero_of_abs_inner_lt h),
    inner_sq_sub_eq_norm_sq, div_div_eq_mul_div]
  ring

/-- Under `|⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖`, the ratio `‖y‖ / Real.sin (angle x (x + y))` equals the
symmetric Gram-determinant quotient
`‖x‖ * ‖y‖ * ‖x + y‖ / Real.sqrt (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2)`. -/
theorem norm_div_sin_angle_left_add_eq {x y : V} (h : |⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖) :
    ‖y‖ / Real.sin (angle x (x + y)) =
      ‖x‖ * ‖y‖ * ‖x + y‖ / Real.sqrt (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2) := by
  rw [sin_angle_add (left_ne_zero_of_abs_inner_lt h) (add_ne_zero_of_abs_inner_lt h),
    inner_sq_sub_eq_norm_sq, div_div_eq_mul_div]
  ring

/-- Under `|⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖`, the ratio `‖x‖ / Real.sin (angle y (x + y))` equals the
symmetric Gram-determinant quotient
`‖x‖ * ‖y‖ * ‖x + y‖ / Real.sqrt (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2)`. -/
theorem norm_div_sin_angle_right_add_eq {x y : V} (h : |⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖) :
    ‖x‖ / Real.sin (angle y (x + y)) =
      ‖x‖ * ‖y‖ * ‖x + y‖ / Real.sqrt (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2) := by
  have h' : |⟪y, x⟫_ℝ| < ‖y‖ * ‖x‖ := by
    rwa [real_inner_comm, mul_comm ‖y‖ ‖x‖]
  have hsym := norm_div_sin_angle_left_add_eq h'
  rw [add_comm y x] at hsym
  rw [hsym, real_inner_comm y x]
  ring_nf

/-- The Law of Sines for a non-degenerate triangle with vector sides `x`, `y`, and `x + y` under
the strict Cauchy–Schwarz condition `|⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖`. -/
theorem law_of_sines_add {x y : V} (h : |⟪x, y⟫_ℝ| < ‖x‖ * ‖y‖) :
    ‖x‖ / Real.sin (angle y (x + y)) = ‖y‖ / Real.sin (angle x (x + y)) ∧
    ‖y‖ / Real.sin (angle x (x + y)) = ‖x + y‖ / Real.sin (angle x y) :=
  ⟨(norm_div_sin_angle_right_add_eq h).trans (norm_div_sin_angle_left_add_eq h).symm,
    (norm_div_sin_angle_left_add_eq h).trans (norm_add_div_sin_angle_eq h).symm⟩

/-- The Law of Sines for a triangle with linearly independent vector sides `x` and `y` and third
side `x + y`. -/
theorem law_of_sines_add_of_linearIndependent {x y : V} (h : LinearIndependent ℝ ![x, y]) :
    ‖x‖ / Real.sin (angle y (x + y)) = ‖y‖ / Real.sin (angle x (x + y)) ∧
    ‖y‖ / Real.sin (angle x (x + y)) = ‖x + y‖ / Real.sin (angle x y) :=
  law_of_sines_add (linearIndependent_pair_iff_abs_inner_lt_norm_mul_norm.mp h)

/-- Cross-multiplied Law of Sines identity `‖x + y‖ * Real.sin (angle x (x + y)) =
‖y‖ * Real.sin (angle x y)`, holding unconditionally for all `x y : V` (including degenerate and
collinear configurations). -/
theorem norm_add_mul_sin_angle_left_add (x y : V) :
    ‖x + y‖ * Real.sin (angle x (x + y)) = ‖y‖ * Real.sin (angle x y) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp [hx]
  rcases eq_or_ne (x + y) 0 with hxy | hxy
  · have hyx : y = -x := eq_neg_of_add_eq_zero_right hxy
    simp [hyx, hx]
  rw [sin_angle_add hx hxy, sin_angle hx hy]
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hxy' : ‖x + y‖ ≠ 0 := norm_ne_zero_iff.mpr hxy
  field_simp

/-! ### Orthogonal-projection squared-length identity and two-vector norm bounds -/

/-- Orthogonal-projection decomposition of `‖x + y‖ ^ 2` along a nonzero vector `x`:
`‖x + y‖ ^ 2 = ‖y‖ ^ 2 * Real.sin (angle x y) ^ 2 + (‖x‖ ^ 2 + ⟪x, y⟫_ℝ) ^ 2 / ‖x‖ ^ 2`. -/
theorem norm_add_sq_eq_norm_sq_mul_sin_angle_sq_add {x : V} (hx : x ≠ 0) (y : V) :
    ‖x + y‖ ^ 2 =
      ‖y‖ ^ 2 * Real.sin (angle x y) ^ 2 + (‖x‖ ^ 2 + ⟪x, y⟫_ℝ) ^ 2 / ‖x‖ ^ 2 := by
  have hmul : ‖y‖ ^ 2 * Real.sin (angle x y) ^ 2 =
      ‖x + y‖ ^ 2 * Real.sin (angle x (x + y)) ^ 2 := by
    rw [← mul_pow, ← norm_add_mul_sin_angle_left_add x y, mul_pow]
  rw [hmul]
  rcases eq_or_ne (x + y) 0 with hxy | hxy
  · have hyx : y = -x := eq_neg_of_add_eq_zero_right hxy
    simp [hyx]
  have hcos : ‖x + y‖ ^ 2 * Real.cos (angle x (x + y)) ^ 2 =
      (‖x‖ ^ 2 + ⟪x, y⟫_ℝ) ^ 2 / ‖x‖ ^ 2 := by
    rw [cos_angle, inner_add_right, real_inner_self_eq_norm_sq]
    have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hxy' : ‖x + y‖ ≠ 0 := norm_ne_zero_iff.mpr hxy
    field_simp
  rw [← hcos, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]

/-- Projection lower bound `(‖x‖ ^ 2 + ⟪x, y⟫_ℝ) / ‖x‖` for `‖x + y‖` along `x`. -/
noncomputable def normAddLower (x y : V) : ℝ :=
  (‖x‖ ^ 2 + ⟪x, y⟫_ℝ) / ‖x‖

/-- Projection upper bound `Real.sqrt (‖y‖ ^ 2 + (‖x‖ ^ 2 + ⟪x, y⟫_ℝ) ^ 2 / ‖x‖ ^ 2)` for
`‖x + y‖` along `x`. -/
noncomputable def normAddUpper (x y : V) : ℝ :=
  Real.sqrt (‖y‖ ^ 2 + (‖x‖ ^ 2 + ⟪x, y⟫_ℝ) ^ 2 / ‖x‖ ^ 2)

/-- Definitional unfolding lemma for `normAddLower`. -/
theorem normAddLower_def (x y : V) :
    normAddLower x y = (‖x‖ ^ 2 + ⟪x, y⟫_ℝ) / ‖x‖ :=
  rfl

/-- Definitional unfolding lemma for `normAddUpper`. -/
theorem normAddUpper_def (x y : V) :
    normAddUpper x y = Real.sqrt (‖y‖ ^ 2 + (‖x‖ ^ 2 + ⟪x, y⟫_ℝ) ^ 2 / ‖x‖ ^ 2) :=
  rfl

@[simp]
theorem normAddLower_zero_left (y : V) : normAddLower 0 y = 0 := by
  simp [normAddLower_def]

@[simp]
theorem normAddLower_zero_right (x : V) : normAddLower x 0 = ‖x‖ := by
  rw [normAddLower_def, inner_zero_right, add_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx)]

@[simp]
theorem normAddUpper_zero_left (y : V) : normAddUpper 0 y = ‖y‖ := by
  simp [normAddUpper_def]

@[simp]
theorem normAddUpper_zero_right (x : V) : normAddUpper x 0 = ‖x‖ := by
  rw [normAddUpper_def, norm_zero, sq, mul_zero, zero_add, inner_zero_right, add_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [show (‖x‖ ^ 2) ^ 2 / ‖x‖ ^ 2 = ‖x‖ ^ 2 by field_simp, Real.sqrt_sq (norm_nonneg x)]

/-- The two-vector projection upper bound `normAddUpper x y` is always nonnegative. -/
theorem normAddUpper_nonneg (x y : V) : 0 ≤ normAddUpper x y :=
  Real.sqrt_nonneg _

/-- The square of `normAddUpper x y` equals `‖y‖ ^ 2 + (‖x‖ ^ 2 + ⟪x, y⟫_ℝ) ^ 2 / ‖x‖ ^ 2`. -/
@[simp]
theorem normAddUpper_sq (x y : V) :
    normAddUpper x y ^ 2 = ‖y‖ ^ 2 + (‖x‖ ^ 2 + ⟪x, y⟫_ℝ) ^ 2 / ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Lower bound `normAddLower x y ≤ ‖x + y‖` for any nonzero `x : V` and arbitrary `y : V`. -/
theorem normAddLower_le_norm_add {x : V} (hx : x ≠ 0) (y : V) :
    normAddLower x y ≤ ‖x + y‖ := by
  rw [normAddLower_def]
  have hsq : ((‖x‖ ^ 2 + ⟪x, y⟫_ℝ) / ‖x‖) ^ 2 ≤ ‖x + y‖ ^ 2 := by
    rw [div_pow, norm_add_sq_eq_norm_sq_mul_sin_angle_sq_add hx y]
    have hnonneg : 0 ≤ ‖y‖ ^ 2 * Real.sin (angle x y) ^ 2 := by positivity
    linarith
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (norm_nonneg _))

/-- Squared projection upper bound `‖x + y‖ ^ 2 ≤ ‖y‖ ^ 2 + (‖x‖ ^ 2 + ⟪x, y⟫_ℝ) ^ 2 / ‖x‖ ^ 2`
for any nonzero `x : V` and arbitrary `y : V`. -/
theorem norm_add_sq_le_add_sq_div {x : V} (hx : x ≠ 0) (y : V) :
    ‖x + y‖ ^ 2 ≤ ‖y‖ ^ 2 + (‖x‖ ^ 2 + ⟪x, y⟫_ℝ) ^ 2 / ‖x‖ ^ 2 := by
  rw [norm_add_sq_eq_norm_sq_mul_sin_angle_sq_add hx y]
  have hsin : ‖y‖ ^ 2 * Real.sin (angle x y) ^ 2 ≤ ‖y‖ ^ 2 := by
    calc
      ‖y‖ ^ 2 * Real.sin (angle x y) ^ 2 ≤ ‖y‖ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (sq_nonneg _)
      _ = ‖y‖ ^ 2 := mul_one _
  linarith

/-- Upper bound `‖x + y‖ ≤ normAddUpper x y` for any nonzero `x : V` and arbitrary `y : V`. -/
theorem norm_add_le_normAddUpper {x : V} (hx : x ≠ 0) (y : V) :
    ‖x + y‖ ≤ normAddUpper x y :=
  Real.le_sqrt_of_sq_le (norm_add_sq_le_add_sq_div hx y)

/-- Comparison `normAddLower x y ≤ normAddUpper x y` between the two-vector projection bounds for
any nonzero `x : V` and arbitrary `y : V`. -/
theorem normAddLower_le_normAddUpper {x : V} (hx : x ≠ 0) (y : V) :
    normAddLower x y ≤ normAddUpper x y :=
  (normAddLower_le_norm_add hx y).trans (norm_add_le_normAddUpper hx y)

end InnerProduct

/-! ### Iterated `(m + 1)`-vector projection norm bounds -/

section IteratedTail

variable {V : Type*} [AddCommMonoid V]

/-- Strict tail sum `∑_{k > j} u k` of an `(m + 1)`-tuple `u : Fin (m + 1) → V` starting after
index `j : Fin m`. -/
def iteratedTailSum {m : ℕ} (u : Fin (m + 1) → V) (j : Fin m) : V :=
  ∑ k : Fin (m + 1) with j.val < k.val, u k

/-- Definitional unfolding lemma for `iteratedTailSum`. -/
theorem iteratedTailSum_def {m : ℕ} (u : Fin (m + 1) → V) (j : Fin m) :
    iteratedTailSum u j = ∑ k : Fin (m + 1) with j.val < k.val, u k :=
  rfl

@[simp]
theorem iteratedTailSum_zero {m : ℕ} (u : Fin (m + 2) → V) :
    iteratedTailSum u 0 = ∑ k : Fin (m + 1), u k.succ := by
  rw [iteratedTailSum_def]
  symm
  refine Finset.sum_nbij Fin.succ ?_ ?_ ?_ ?_
  · intro k _
    simp
  · intro a _ b _ hab
    exact Fin.succ_injective _ hab
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_filter] at hk
    have hk' : 0 < k.val := by simpa only [Fin.val_zero] using hk.2
    exact ⟨k.pred (Fin.pos_iff_ne_zero.mp hk'), Finset.mem_coe.mpr (Finset.mem_univ _),
      Fin.succ_pred k _⟩
  · intro _ _
    rfl

@[simp]
theorem iteratedTailSum_succ {m : ℕ} (u : Fin (m + 2) → V) (j : Fin m) :
    iteratedTailSum u j.succ = iteratedTailSum (fun k ↦ u k.succ) j := by
  rw [iteratedTailSum_def, iteratedTailSum_def]
  symm
  refine Finset.sum_nbij Fin.succ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hk ⊢
    exact Nat.succ_lt_succ hk
  · intro a _ b _ hab
    exact Fin.succ_injective _ hab
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_filter] at hk
    have hk' : j.val + 1 < k.val := by simpa only [Fin.val_succ] using hk.2
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, Fin.val_zero] at hk'
      exact Nat.not_lt_zero _ hk'
    refine ⟨k.pred hk0, ?_, Fin.succ_pred k hk0⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpred : (k.pred hk0).val + 1 = k.val := by
      have := congrArg Fin.val (Fin.succ_pred k hk0)
      simpa only [Fin.val_succ] using this
    omega
  · intro _ _
    rfl

end IteratedTail

section IteratedBounds

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Projection lower bound `(‖u 0‖ ^ 2 + ⟪u 0, ∑ k : Fin m, u k.succ⟫_ℝ) / ‖u 0‖` for the norm of
an `(m + 1)`-vector sum `∑ r, u r`. -/
noncomputable def iteratedNormLower {m : ℕ} (u : Fin (m + 1) → V) : ℝ :=
  (‖u 0‖ ^ 2 + ⟪u 0, ∑ k : Fin m, u k.succ⟫_ℝ) / ‖u 0‖

/-- Iterated squared-norm projection upper bound
`(∑ j : Fin m, (‖u j.castSucc‖ ^ 2 + ⟪u j.castSucc, iteratedTailSum u j⟫_ℝ) ^ 2 /
‖u j.castSucc‖ ^ 2) + ‖u (Fin.last m)‖ ^ 2` for `‖∑ r, u r‖ ^ 2`. -/
noncomputable def iteratedNormSqUpper {m : ℕ} (u : Fin (m + 1) → V) : ℝ :=
  (∑ j : Fin m,
      (‖u j.castSucc‖ ^ 2 + ⟪u j.castSucc, iteratedTailSum u j⟫_ℝ) ^ 2 / ‖u j.castSucc‖ ^ 2) +
    ‖u (Fin.last m)‖ ^ 2

/-- Iterated projection upper bound `Real.sqrt (iteratedNormSqUpper u)` for `‖∑ r, u r‖`. -/
noncomputable def iteratedNormUpper {m : ℕ} (u : Fin (m + 1) → V) : ℝ :=
  Real.sqrt (iteratedNormSqUpper u)

/-- Definitional unfolding lemma for `iteratedNormLower`. -/
theorem iteratedNormLower_def {m : ℕ} (u : Fin (m + 1) → V) :
    iteratedNormLower u = (‖u 0‖ ^ 2 + ⟪u 0, ∑ k : Fin m, u k.succ⟫_ℝ) / ‖u 0‖ :=
  rfl

/-- Definitional unfolding lemma for `iteratedNormSqUpper`. -/
theorem iteratedNormSqUpper_def {m : ℕ} (u : Fin (m + 1) → V) :
    iteratedNormSqUpper u =
      (∑ j : Fin m,
          (‖u j.castSucc‖ ^ 2 + ⟪u j.castSucc, iteratedTailSum u j⟫_ℝ) ^ 2 / ‖u j.castSucc‖ ^ 2) +
        ‖u (Fin.last m)‖ ^ 2 :=
  rfl

/-- Definitional unfolding lemma for `iteratedNormUpper`. -/
theorem iteratedNormUpper_def {m : ℕ} (u : Fin (m + 1) → V) :
    iteratedNormUpper u = Real.sqrt (iteratedNormSqUpper u) :=
  rfl

/-- Nonnegativity of the iterated squared-norm upper bound `iteratedNormSqUpper u`. -/
theorem iteratedNormSqUpper_nonneg {m : ℕ} (u : Fin (m + 1) → V) :
    0 ≤ iteratedNormSqUpper u := by
  rw [iteratedNormSqUpper_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (sq_nonneg _)

/-- Nonnegativity of the iterated norm upper bound `iteratedNormUpper u`. -/
theorem iteratedNormUpper_nonneg {m : ℕ} (u : Fin (m + 1) → V) :
    0 ≤ iteratedNormUpper u :=
  Real.sqrt_nonneg _

@[simp]
theorem iteratedNormUpper_sq {m : ℕ} (u : Fin (m + 1) → V) :
    iteratedNormUpper u ^ 2 = iteratedNormSqUpper u :=
  Real.sq_sqrt (iteratedNormSqUpper_nonneg u)

@[simp]
theorem iteratedNormSqUpper_zero (u : Fin 1 → V) :
    iteratedNormSqUpper u = ‖u 0‖ ^ 2 := by
  simp [iteratedNormSqUpper_def]

@[simp]
theorem iteratedNormUpper_zero (u : Fin 1 → V) :
    iteratedNormUpper u = ‖u 0‖ := by
  rw [iteratedNormUpper_def, iteratedNormSqUpper_zero, Real.sqrt_sq (norm_nonneg _)]

@[simp]
theorem iteratedNormLower_zero (u : Fin 1 → V) :
    iteratedNormLower u = ‖u 0‖ := by
  rw [iteratedNormLower_def, Fin.sum_univ_zero]
  simpa only [normAddLower_def] using normAddLower_zero_right (u 0)

/-- One-step recursion peeling off the leading term `u 0` of `iteratedNormSqUpper u`. -/
theorem iteratedNormSqUpper_succ {m : ℕ} (u : Fin (m + 2) → V) :
    iteratedNormSqUpper u =
      (‖u 0‖ ^ 2 + ⟪u 0, ∑ k : Fin (m + 1), u k.succ⟫_ℝ) ^ 2 / ‖u 0‖ ^ 2 +
        iteratedNormSqUpper (fun k ↦ u k.succ) := by
  rw [iteratedNormSqUpper_def, iteratedNormSqUpper_def, Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, iteratedTailSum_zero, iteratedTailSum_succ,
    Fin.castSucc_succ, Fin.succ_last]
  ring

/-- `iteratedNormLower u` equals the two-vector lower bound `normAddLower` applied to the head
`u 0` and tail sum `∑ k : Fin m, u k.succ`. -/
theorem iteratedNormLower_eq_normAddLower {m : ℕ} (u : Fin (m + 1) → V) :
    iteratedNormLower u = normAddLower (u 0) (∑ k : Fin m, u k.succ) :=
  rfl

/-- Lower bound `iteratedNormLower u ≤ ‖∑ r, u r‖` whenever the leading vector `u 0` is nonzero. -/
theorem iteratedNormLower_le_norm_sum {m : ℕ} {u : Fin (m + 1) → V} (hu0 : u 0 ≠ 0) :
    iteratedNormLower u ≤ ‖∑ r, u r‖ := by
  rw [iteratedNormLower_eq_normAddLower, Fin.sum_univ_succ]
  exact normAddLower_le_norm_add hu0 _

/-- Iterated squared-norm upper bound `‖∑ r, u r‖ ^ 2 ≤ iteratedNormSqUpper u` whenever every
prefix vector `u j.castSucc` (`j : Fin m`) is nonzero. -/
theorem norm_sum_sq_le_iteratedNormSqUpper {m : ℕ} {u : Fin (m + 1) → V}
    (hu : ∀ j : Fin m, u j.castSucc ≠ 0) :
    ‖∑ r, u r‖ ^ 2 ≤ iteratedNormSqUpper u := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_one, iteratedNormSqUpper_zero]
  | succ m ih =>
    rw [Fin.sum_univ_succ, iteratedNormSqUpper_succ]
    have h0 : u 0 ≠ 0 := by simpa using hu 0
    have hstep := norm_add_sq_le_add_sq_div h0 (∑ k : Fin (m + 1), u k.succ)
    have htail : ∀ j : Fin m, (fun k : Fin (m + 1) ↦ u k.succ) j.castSucc ≠ 0 := by
      intro j
      simpa [Fin.castSucc_succ] using hu j.succ
    have hih := ih (u := fun k : Fin (m + 1) ↦ u k.succ) htail
    linarith

/-- Iterated norm upper bound `‖∑ r, u r‖ ≤ iteratedNormUpper u` whenever every prefix vector
`u j.castSucc` (`j : Fin m`) is nonzero. -/
theorem norm_sum_le_iteratedNormUpper {m : ℕ} {u : Fin (m + 1) → V}
    (hu : ∀ j : Fin m, u j.castSucc ≠ 0) :
    ‖∑ r, u r‖ ≤ iteratedNormUpper u :=
  Real.le_sqrt_of_sq_le (norm_sum_sq_le_iteratedNormSqUpper hu)

/-- Specialization of `iteratedNormLower` to two vectors `![a, b]`, recovering
`normAddLower a b`. -/
@[simp]
theorem iteratedNormLower_two (a b : V) :
    iteratedNormLower ![a, b] = normAddLower a b := by
  simp [iteratedNormLower_eq_normAddLower]

/-- Specialization of `iteratedNormUpper` to two vectors `![a, b]`, recovering
`normAddUpper a b`. -/
@[simp]
theorem iteratedNormUpper_two (a b : V) :
    iteratedNormUpper ![a, b] = normAddUpper a b := by
  rw [iteratedNormUpper_def, iteratedNormSqUpper_succ, normAddUpper_def]
  simp only [Matrix.cons_val_zero, iteratedNormSqUpper_zero, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Fin.sum_univ_one]
  simp only [Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [add_comm]

end IteratedBounds

/-! ### Multi-vector triangle inequalities for linear combinations -/

section MultiTriangle

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Triangle inequality for a real linear combination `∑ r, β r • u r` of `m` vectors:
`‖∑ r, β r • u r‖ ≤ ∑ r, |β r| * ‖u r‖`. -/
theorem norm_sum_smul_le_sum_abs_mul_norm {m : ℕ} (β : Fin m → ℝ) (u : Fin m → V) :
    ‖∑ r, β r • u r‖ ≤ ∑ r, |β r| * ‖u r‖ :=
  calc
    ‖∑ r, β r • u r‖ ≤ ∑ r, ‖β r • u r‖ := norm_sum_le _ _
    _ = ∑ r, |β r| * ‖u r‖ := by simp [norm_smul]

/-- Triangle inequality for a nonnegative real linear combination `∑ r, β r • u r` of `m` vectors:
`‖∑ r, β r • u r‖ ≤ ∑ r, β r * ‖u r‖`. -/
theorem norm_sum_smul_le_sum_mul_norm_of_nonneg {m : ℕ} {β : Fin m → ℝ}
    (hβ : ∀ r, 0 ≤ β r) (u : Fin m → V) :
    ‖∑ r, β r • u r‖ ≤ ∑ r, β r * ‖u r‖ := by
  calc
    ‖∑ r, β r • u r‖ ≤ ∑ r, |β r| * ‖u r‖ := norm_sum_smul_le_sum_abs_mul_norm β u
    _ = ∑ r, β r * ‖u r‖ := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [abs_of_nonneg (hβ r)]

end MultiTriangle

end Papers.arxiv_2402_17884
