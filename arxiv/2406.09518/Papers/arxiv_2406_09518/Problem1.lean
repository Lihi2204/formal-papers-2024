module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Report on the 50th Annual USA
   Mathematical Olympiad", arXiv:2406.09518 (v1), https://arxiv.org/abs/2406.09518. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Problem 1: Concurrency of Lines from Outward Rectangles

This module formalizes Problem 1 (proposed by Ankan Bhattacharya) and its solution from
Bela Bajnok's report on the 50th Annual USA Mathematical Olympiad (`arXiv:2406.09518`, v1):
given an acute triangle `ABC` and rectangles `BCC₁B₂`, `CAA₁C₂`, and `ABB₁A₂` erected outside
`ABC` such that `∠BC₁C + ∠CA₁A + ∠AB₁B = π`, the lines `B₁C₂`, `C₁A₂`, and `A₁B₂` are concurrent
at the common intersection point `P` of the circumcircles of the three rectangles.

All definitions and theorems are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2406_09518

open scoped Affine EuclideanGeometry RealInnerProductSpace

/-- The two-dimensional Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-! ### Acute Triangles -/

/-- A nondegenerate triangle `ABC` in the Euclidean plane whose interior angles at `A`, `B`,
and `C` are all strictly acute. -/
def IsAcuteTriangle (A B C : Plane) : Prop :=
  ¬Collinear ℝ ({A, B, C} : Set Plane) ∧
    0 < inner ℝ (B - A) (C - A) ∧
    0 < inner ℝ (A - B) (C - B) ∧
    0 < inner ℝ (A - C) (B - C)

/-- Unfolding characterization of `IsAcuteTriangle`. -/
theorem isAcuteTriangle_iff (A B C : Plane) :
    IsAcuteTriangle A B C ↔
      ¬Collinear ℝ ({A, B, C} : Set Plane) ∧
        0 < inner ℝ (B - A) (C - A) ∧
        0 < inner ℝ (A - B) (C - B) ∧
        0 < inner ℝ (A - C) (B - C) :=
  Iff.rfl

/-- Positivity of the inner product of two vectors is equivalent to their unoriented angle
being strictly less than `π / 2`. -/
@[simp]
theorem inner_pos_iff_angle_lt_pi_div_two (u v : Plane) :
    0 < inner ℝ u v ↔ InnerProductGeometry.angle u v < Real.pi / 2 := by
  rw [← not_le, InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle, not_le]

/-- Positivity of `⟪A - B, C - B⟫` is equivalent to `∠ A B C < π / 2`. -/
theorem euclidean_inner_pos_iff_angle_lt_pi_div_two (A B C : Plane) :
    0 < inner ℝ (A - B) (C - B) ↔ ∠ A B C < Real.pi / 2 :=
  inner_pos_iff_angle_lt_pi_div_two (A - B) (C - B)

/-- In an acute triangle `ABC`, the angle at `A` is strictly less than `π / 2`. -/
theorem IsAcuteTriangle.angle_A_lt {A B C : Plane} (h : IsAcuteTriangle A B C) :
    ∠ B A C < Real.pi / 2 :=
  (euclidean_inner_pos_iff_angle_lt_pi_div_two B A C).mp h.2.1

/-- In an acute triangle `ABC`, the angle at `B` is strictly less than `π / 2`. -/
theorem IsAcuteTriangle.angle_B_lt {A B C : Plane} (h : IsAcuteTriangle A B C) :
    ∠ A B C < Real.pi / 2 :=
  (euclidean_inner_pos_iff_angle_lt_pi_div_two A B C).mp h.2.2.1

/-- In an acute triangle `ABC`, the angle at `C` is strictly less than `π / 2`. -/
theorem IsAcuteTriangle.angle_C_lt {A B C : Plane} (h : IsAcuteTriangle A B C) :
    ∠ A C B < Real.pi / 2 :=
  (euclidean_inner_pos_iff_angle_lt_pi_div_two A C B).mp h.2.2.2

/-- Vertices `A` and `B` of an acute triangle are distinct. -/
theorem IsAcuteTriangle.ne_AB {A B C : Plane} (h : IsAcuteTriangle A B C) : A ≠ B := by
  rintro rfl
  have hset : ({A, A, C} : Set Plane) = {A, C} := by ext x; simp
  have hc := h.1
  rw [hset] at hc
  exact hc (collinear_pair ℝ A C)

/-- Vertices `B` and `C` of an acute triangle are distinct. -/
theorem IsAcuteTriangle.ne_BC {A B C : Plane} (h : IsAcuteTriangle A B C) : B ≠ C := by
  rintro rfl
  have hset : ({A, B, B} : Set Plane) = {A, B} := by ext x; simp
  have hc := h.1
  rw [hset] at hc
  exact hc (collinear_pair ℝ A B)

/-- Vertices `C` and `A` of an acute triangle are distinct. -/
theorem IsAcuteTriangle.ne_CA {A B C : Plane} (h : IsAcuteTriangle A B C) : C ≠ A := by
  rintro rfl
  have hset : ({C, B, C} : Set Plane) = {C, B} := by ext x; simp [or_comm]
  have hc := h.1
  rw [hset] at hc
  exact hc (collinear_pair ℝ C B)

/-! ### Outward Rectangles and Circumcircles -/

/-- `IsOutwardRectangle X Y Z₁ W₂ Opp` states that `X Y Z₁ W₂` is a nondegenerate rectangle
erected on segment `XY` on the opposite side of line `XY` from `Opp`. -/
def IsOutwardRectangle (X Y Z₁ W₂ Opp : Plane) : Prop :=
  W₂ - X = Z₁ - Y ∧
    inner ℝ (W₂ - X) (Y - X) = 0 ∧
    W₂ ≠ X ∧
    Y ≠ X ∧
    inner ℝ (W₂ - X) (Opp - X) < 0

/-- Unfolding characterization of `IsOutwardRectangle`. -/
theorem isOutwardRectangle_iff (X Y Z₁ W₂ Opp : Plane) :
    IsOutwardRectangle X Y Z₁ W₂ Opp ↔
      W₂ - X = Z₁ - Y ∧
        inner ℝ (W₂ - X) (Y - X) = 0 ∧
        W₂ ≠ X ∧
        Y ≠ X ∧
        inner ℝ (W₂ - X) (Opp - X) < 0 :=
  Iff.rfl

/-- The circumcircle of rectangle `X Y Z₁ W₂`, defined with diameter `X Z₁`. -/
noncomputable def rectCircumcircle (X _Y Z₁ _W₂ : Plane) : EuclideanGeometry.Sphere Plane :=
  EuclideanGeometry.Sphere.mk (midpoint ℝ X Z₁) (dist X Z₁ / 2)

/-- Unfolding lemma for `rectCircumcircle`. -/
theorem rectCircumcircle_def (X Y Z₁ W₂ : Plane) :
    rectCircumcircle X Y Z₁ W₂ = EuclideanGeometry.Sphere.mk (midpoint ℝ X Z₁) (dist X Z₁ / 2) :=
  rfl

/-- Right angle at corner `X` of `IsOutwardRectangle X Y Z₁ W₂ Opp`. -/
theorem IsOutwardRectangle.inner_W₂_X_Y {X Y Z₁ W₂ Opp : Plane}
    (h : IsOutwardRectangle X Y Z₁ W₂ Opp) :
    inner ℝ (W₂ - X) (Y - X) = 0 :=
  h.2.1

/-- Right angle at corner `Y` of `IsOutwardRectangle X Y Z₁ W₂ Opp`. -/
theorem IsOutwardRectangle.inner_Z₁_Y_X {X Y Z₁ W₂ Opp : Plane}
    (h : IsOutwardRectangle X Y Z₁ W₂ Opp) :
    inner ℝ (Z₁ - Y) (X - Y) = 0 := by
  have h1 : Z₁ - Y = W₂ - X := h.1.symm
  have h2 : X - Y = -(Y - X) := by abel
  rw [h1, h2, inner_neg_right, h.2.1, neg_zero]

/-- Right angle at corner `Z₁` of `IsOutwardRectangle X Y Z₁ W₂ Opp`. -/
theorem IsOutwardRectangle.inner_Y_Z₁_W₂ {X Y Z₁ W₂ Opp : Plane}
    (h : IsOutwardRectangle X Y Z₁ W₂ Opp) :
    inner ℝ (Y - Z₁) (W₂ - Z₁) = 0 := by
  have hW₂ : W₂ = X + (Z₁ - Y) := sub_eq_iff_eq_add'.mp h.1
  have h1 : Y - Z₁ = -(W₂ - X) := by rw [hW₂]; abel
  have h2 : W₂ - Z₁ = -(Y - X) := by rw [hW₂]; abel
  rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg, h.2.1]

/-- Right angle at corner `W₂` of `IsOutwardRectangle X Y Z₁ W₂ Opp`. -/
theorem IsOutwardRectangle.inner_Z₁_W₂_X {X Y Z₁ W₂ Opp : Plane}
    (h : IsOutwardRectangle X Y Z₁ W₂ Opp) :
    inner ℝ (Z₁ - W₂) (X - W₂) = 0 := by
  have hW₂ : W₂ = X + (Z₁ - Y) := sub_eq_iff_eq_add'.mp h.1
  have h1 : Z₁ - W₂ = Y - X := by rw [hW₂]; abel
  have h2 : X - W₂ = -(W₂ - X) := by abel
  rw [h1, h2, inner_neg_right, real_inner_comm, h.2.1, neg_zero]

/-- In a rectangle `X Y Z₁ W₂`, Thales' orthogonality on diagonal `X Z₁` is equivalent to
Thales' orthogonality on diagonal `Y W₂`. -/
theorem IsOutwardRectangle.inner_diag_iff {X Y Z₁ W₂ Opp : Plane}
    (h : IsOutwardRectangle X Y Z₁ W₂ Opp) (P : Plane) :
    inner ℝ (P - X) (P - Z₁) = 0 ↔ inner ℝ (P - Y) (P - W₂) = 0 := by
  have hW₂ : W₂ = X + (Z₁ - Y) := sub_eq_iff_eq_add'.mp h.1
  have hPX : P - Z₁ = (P - X) - (Y - X) - (W₂ - X) := by rw [hW₂]; abel
  have hPY : P - Y = (P - X) - (Y - X) := by abel
  have hPW : P - W₂ = (P - X) - (W₂ - X) := by abel
  have horth : inner ℝ (W₂ - X) (Y - X) = 0 := h.2.1
  have horth' : inner ℝ (Y - X) (W₂ - X) = 0 := by rw [real_inner_comm, horth]
  rw [hPX, hPY, hPW]
  generalize P - X = u, Y - X = v, W₂ - X = w at horth horth' ⊢
  simp only [inner_sub_left, inner_sub_right, horth']
  rw [real_inner_comm v u]
  ring_nf

/-- Thales' theorem: `P` lies on the circumcircle of `X Y Z₁ W₂` if and only if
`⟪P - X, P - Z₁⟫ = 0`. -/
theorem IsOutwardRectangle.mem_rectCircumcircle_iff {X Y Z₁ W₂ Opp : Plane}
    (_h : IsOutwardRectangle X Y Z₁ W₂ Opp) (P : Plane) :
    P ∈ rectCircumcircle X Y Z₁ W₂ ↔ inner ℝ (P - X) (P - Z₁) = 0 := by
  rw [rectCircumcircle_def, EuclideanGeometry.mem_sphere]
  have hmid : P - midpoint ℝ X Z₁ = (1 / 2 : ℝ) • ((P - X) + (P - Z₁)) := by
    rw [midpoint_eq_smul_add, smul_add]
    norm_num
    module
  have hhalf : Z₁ - X = (P - X) - (P - Z₁) := by abel
  have hdist : dist X Z₁ / 2 = ‖(1 / 2 : ℝ) • ((P - X) - (P - Z₁))‖ := by
    rw [dist_eq_norm_vsub', vsub_eq_sub, hhalf, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  rw [dist_eq_norm, hmid, hdist]
  constructor
  · intro hnorm
    have hsq : ‖(1 / 2 : ℝ) • ((P - X) + (P - Z₁))‖ ^ 2 =
        ‖(1 / 2 : ℝ) • ((P - X) - (P - Z₁))‖ ^ 2 := by rw [hnorm]
    simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow] at hsq
    have hsq' : ‖(P - X) + (P - Z₁)‖ ^ 2 = ‖(P - X) - (P - Z₁)‖ ^ 2 := by linarith
    rw [norm_add_sq_real (P - X) (P - Z₁), norm_sub_sq_real (P - X) (P - Z₁)] at hsq'
    linarith
  · intro horth
    have hsq : ‖(1 / 2 : ℝ) • ((P - X) + (P - Z₁))‖ ^ 2 =
        ‖(1 / 2 : ℝ) • ((P - X) - (P - Z₁))‖ ^ 2 := by
      simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow,
        norm_add_sq_real (P - X) (P - Z₁), norm_sub_sq_real (P - X) (P - Z₁), horth]
      ring
    have hnn1 : 0 ≤ ‖(1 / 2 : ℝ) • ((P - X) + (P - Z₁))‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖(1 / 2 : ℝ) • ((P - X) - (P - Z₁))‖ := norm_nonneg _
    nlinarith

/-- Thales' theorem in terms of the second diagonal `Y W₂`. -/
theorem IsOutwardRectangle.mem_rectCircumcircle_iff_diag₂ {X Y Z₁ W₂ Opp : Plane}
    (h : IsOutwardRectangle X Y Z₁ W₂ Opp) (P : Plane) :
    P ∈ rectCircumcircle X Y Z₁ W₂ ↔ inner ℝ (P - Y) (P - W₂) = 0 := by
  rw [h.mem_rectCircumcircle_iff, h.inner_diag_iff]

/-- Every vertex `X`, `Y`, `Z₁`, `W₂` lies on `rectCircumcircle X Y Z₁ W₂`. -/
theorem IsOutwardRectangle.vertices_mem_rectCircumcircle {X Y Z₁ W₂ Opp : Plane}
    (h : IsOutwardRectangle X Y Z₁ W₂ Opp) :
    X ∈ rectCircumcircle X Y Z₁ W₂ ∧
      Y ∈ rectCircumcircle X Y Z₁ W₂ ∧
      Z₁ ∈ rectCircumcircle X Y Z₁ W₂ ∧
      W₂ ∈ rectCircumcircle X Y Z₁ W₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.mem_rectCircumcircle_iff]; simp
  · rw [h.mem_rectCircumcircle_iff_diag₂]; simp
  · rw [h.mem_rectCircumcircle_iff]; simp
  · rw [h.mem_rectCircumcircle_iff_diag₂]; simp

/-! ### Two-Dimensional Coordinate and Inscribed Angle Helpers -/

private lemma plane_inner_eq (x y : Plane) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma plane_norm_sq_eq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, plane_inner_eq]
  ring

private def det2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma det2_sub_left (u v w : Plane) : det2 (u - v) w = det2 u w - det2 v w := by
  simp only [det2, PiLp.sub_apply]
  ring

private lemma det2_sub_right (u v w : Plane) : det2 u (v - w) = det2 u v - det2 u w := by
  simp only [det2, PiLp.sub_apply]; ring

private lemma det2_self (u : Plane) : det2 u u = 0 := by simp only [det2]; ring

private lemma det2_skew (u v : Plane) : det2 u v = -det2 v u := by simp only [det2]; ring

private lemma norm_sq_mul_inner_sub_inner_mul_inner (u v w : Plane) :
    ‖w‖ ^ 2 * inner ℝ u v - inner ℝ v w * inner ℝ u w = det2 u w * det2 v w := by
  simp only [plane_norm_sq_eq, plane_inner_eq, det2]; ring

private lemma orth_basis_coords {e₁ e₂ : Plane} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0)
    (horth : inner ℝ e₁ e₂ = 0) (w : Plane) :
    w = (inner ℝ w e₁ / ‖e₁‖ ^ 2) • e₁ + (inner ℝ w e₂ / ‖e₂‖ ^ 2) • e₂ := by
  have he₁_sq : ‖e₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he₁)
  have he₂_sq : ‖e₂‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he₂)
  have horth' : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, horth]
  set u := inner ℝ w e₁ / ‖e₁‖ ^ 2; set v := inner ℝ w e₂ / ‖e₂‖ ^ 2
  set r := w - (u • e₁ + v • e₂)
  have hr₁ : inner ℝ r e₁ = 0 := by
    simp only [r, u, v, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, horth']; field_simp; ring
  have hr₂ : inner ℝ r e₂ = 0 := by
    simp only [r, u, v, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, horth]; field_simp; ring
  have hdet_sq : (det2 e₁ e₂) ^ 2 = ‖e₁‖ ^ 2 * ‖e₂‖ ^ 2 := by
    have h0 : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 = 0 := by simpa [plane_inner_eq] using horth
    simp only [det2, plane_norm_sq_eq]; linear_combination -(e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) * h0
  have hdet_ne : det2 e₁ e₂ ≠ 0 := by
    intro h0; rw [h0] at hdet_sq; exact mul_ne_zero he₁_sq he₂_sq (by linarith)
  have hr₁' : r 0 * e₁ 0 + r 1 * e₁ 1 = 0 := by simpa [plane_inner_eq] using hr₁
  have hr₂' : r 0 * e₂ 0 + r 1 * e₂ 1 = 0 := by simpa [plane_inner_eq] using hr₂
  have hr0 : r 0 = 0 := by
    have hmul : r 0 * det2 e₁ e₂ = 0 := by
      simp only [det2]; linear_combination e₂ 1 * hr₁' - e₁ 1 * hr₂'
    exact (mul_eq_zero.mp hmul).resolve_right hdet_ne
  have hr1 : r 1 = 0 := by
    have hmul : r 1 * det2 e₁ e₂ = 0 := by
      simp only [det2]; linear_combination -e₂ 0 * hr₁' + e₁ 0 * hr₂'
    exact (mul_eq_zero.mp hmul).resolve_right hdet_ne
  have hr_zero : r = 0 := by
    ext i; fin_cases i <;> simp [hr0, hr1]
  exact sub_eq_zero.mp hr_zero

private lemma mem_affineSpan_pair_of_inner_eq_zero {O P X Y : Plane}
    (hOP : P ≠ O) (hXY : X ≠ Y)
    (hX : inner ℝ (P - O) (P - X) = 0) (hY : inner ℝ (P - O) (P - Y) = 0) :
    P ∈ line[ℝ, X, Y] := by
  set u := P - O; set v₁ := X - P; set v₂ := Y - P
  have hu : u ≠ 0 := sub_ne_zero.mpr hOP
  have hu₁ : u 0 * v₁ 0 + u 1 * v₁ 1 = 0 := by
    have : inner ℝ u v₁ = 0 := by
      have : v₁ = -(P - X) := by simp [v₁]
      rw [this, inner_neg_right, hX, neg_zero]
    simpa [plane_inner_eq] using this
  have hu₂ : u 0 * v₂ 0 + u 1 * v₂ 1 = 0 := by
    have : inner ℝ u v₂ = 0 := by
      have : v₂ = -(P - Y) := by simp [v₂]
      rw [this, inner_neg_right, hY, neg_zero]
    simpa [plane_inner_eq] using this
  have hdet : det2 v₁ v₂ = 0 := by
    have h0 : u 0 * det2 v₁ v₂ = 0 := by
      simp only [det2]; linear_combination v₂ 1 * hu₁ - v₁ 1 * hu₂
    have h1 : u 1 * det2 v₁ v₂ = 0 := by
      simp only [det2]; linear_combination -v₂ 0 * hu₁ + v₁ 0 * hu₂
    by_contra hd
    apply hu; ext i; fin_cases i <;> simp [(mul_eq_zero.mp h0).resolve_right hd,
      (mul_eq_zero.mp h1).resolve_right hd]
  have hYX : Y - X ≠ 0 := sub_ne_zero.mpr hXY.symm
  have hYX_coord : (Y - X) 0 ≠ 0 ∨ (Y - X) 1 ≠ 0 := by
    by_contra h; push Not at h; apply hYX; ext i; fin_cases i <;> simp [h.1, h.2]
  have hdet' : det2 (Y - X) v₂ = 0 := by
    have : v₁ = -(Y - X) + v₂ := by simp [v₁, v₂]
    rw [this] at hdet; simp only [det2, PiLp.add_apply, PiLp.neg_apply] at hdet ⊢; linarith
  have hdet_coord : (Y - X) 0 * (Y 1 - P 1) - (Y - X) 1 * (Y 0 - P 0) = 0 := by
    simpa [det2, v₂] using hdet'
  have hcol : ∃ t : ℝ, P - X = t • (Y - X) := by
    rcases hYX_coord with h0 | h1
    · refine ⟨(P 0 - X 0) / (Y - X) 0, ?_⟩; ext i; fin_cases i
      · change P 0 - X 0 = ((P 0 - X 0) / (Y - X) 0) * (Y - X) 0; field_simp
      · change P 1 - X 1 = ((P 0 - X 0) / (Y - X) 0) * (Y - X) 1
        field_simp; simp only [PiLp.sub_apply] at hdet_coord ⊢; linear_combination -hdet_coord
    · refine ⟨(P 1 - X 1) / (Y - X) 1, ?_⟩; ext i; fin_cases i
      · change P 0 - X 0 = ((P 1 - X 1) / (Y - X) 1) * (Y - X) 0
        field_simp; simp only [PiLp.sub_apply] at hdet_coord ⊢; linear_combination hdet_coord
      · change P 1 - X 1 = ((P 1 - X 1) / (Y - X) 1) * (Y - X) 1; field_simp
  rcases hcol with ⟨t, ht⟩
  have hP : P = AffineMap.lineMap X Y t := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    calc P = (P - X) + X := by abel
      _ = t • (Y - X) + X := by rw [ht]
  rw [hP]; exact AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) (p₁ := X) (p₂ := Y) t

/-- In a rectangle `X Y Z₁ W₂`, the angle `∠ X Z₁ Y` is strictly acute (`< π / 2`). -/
theorem IsOutwardRectangle.angle_diag_lt_pi_div_two {X Y Z₁ W₂ Opp : Plane}
    (h : IsOutwardRectangle X Y Z₁ W₂ Opp) :
    ∠ X Z₁ Y < Real.pi / 2 := by
  rw [← euclidean_inner_pos_iff_angle_lt_pi_div_two]
  have hW₂ : W₂ = X + (Z₁ - Y) := sub_eq_iff_eq_add'.mp h.1
  have hXZ₁ : X - Z₁ = -(Y - X) - (W₂ - X) := by rw [hW₂]; abel
  have hYZ₁ : Y - Z₁ = -(W₂ - X) := by rw [hW₂]; abel
  have horth : inner ℝ (Y - X) (W₂ - X) = 0 := by rw [real_inner_comm, h.2.1]
  have hpos : 0 < ‖W₂ - X‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.2.2.1))
  rw [hXZ₁, hYZ₁]
  generalize Y - X = u, W₂ - X = v at horth hpos ⊢
  simp only [inner_sub_left, inner_neg_left, inner_neg_right, horth, real_inner_self_eq_norm_sq]
  linarith

/-- Cosine of `∠ X Z₁ Y` in an outward rectangle `X Y Z₁ W₂`. -/
theorem IsOutwardRectangle.cos_angle_diag {X Y Z₁ W₂ Opp : Plane}
    (h : IsOutwardRectangle X Y Z₁ W₂ Opp) :
    Real.cos (∠ X Z₁ Y) = ‖W₂ - X‖ / Real.sqrt (‖Y - X‖ ^ 2 + ‖W₂ - X‖ ^ 2) := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
  have hW₂ : W₂ = X + (Z₁ - Y) := sub_eq_iff_eq_add'.mp h.1
  have hXZ₁ : X - Z₁ = -(Y - X) - (W₂ - X) := by rw [hW₂]; abel
  have hYZ₁ : Y - Z₁ = -(W₂ - X) := by rw [hW₂]; abel
  have horth : inner ℝ (Y - X) (W₂ - X) = 0 := by rw [real_inner_comm, h.2.1]
  have hnum : inner ℝ (X - Z₁) (Y - Z₁) = ‖W₂ - X‖ ^ 2 := by
    rw [hXZ₁, hYZ₁]
    generalize Y - X = u, W₂ - X = v at horth ⊢
    simp only [inner_sub_left, inner_neg_left, inner_neg_right, horth, real_inner_self_eq_norm_sq]
    ring
  have hnorm1 : ‖X - Z₁‖ = Real.sqrt (‖Y - X‖ ^ 2 + ‖W₂ - X‖ ^ 2) := by
    have hsq : ‖X - Z₁‖ ^ 2 = ‖Y - X‖ ^ 2 + ‖W₂ - X‖ ^ 2 := by
      rw [hXZ₁, ← real_inner_self_eq_norm_sq]
      generalize Y - X = u, W₂ - X = v at horth ⊢
      have horth' : inner ℝ v u = 0 := by rw [real_inner_comm, horth]
      simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right, horth,
        horth', real_inner_self_eq_norm_sq]
      ring
    rw [← Real.sqrt_sq (norm_nonneg (X - Z₁)), hsq]
  have hnorm2 : ‖Y - Z₁‖ = ‖W₂ - X‖ := by rw [hYZ₁, norm_neg]
  have hb_ne : ‖W₂ - X‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.2.2.1)
  rw [vsub_eq_sub, vsub_eq_sub, hnum, hnorm1, hnorm2, sq]
  field_simp

/-- Inscribed-angle supplementary relation on `rectCircumcircle X Y Z₁ W₂`: if `P` lies on the
circumcircle (`⟪P - X, P - Z₁⟫ = 0`) and on the `Opp`-side of `XY` (`⟪W₂ - X, P - X⟫ < 0`), then
`∠ X P Y + ∠ X Z₁ Y = π`. -/
theorem IsOutwardRectangle.angle_add_angle_eq_pi {X Y Z₁ W₂ Opp : Plane}
    (h : IsOutwardRectangle X Y Z₁ W₂ Opp) {P : Plane}
    (hcirc : inner ℝ (P - X) (P - Z₁) = 0)
    (hside : inner ℝ (W₂ - X) (P - X) < 0) :
    ∠ X P Y + ∠ X Z₁ Y = Real.pi := by
  set e₁ := Y - X
  set e₂ := W₂ - X
  have he₁ : e₁ ≠ 0 := sub_ne_zero.mpr h.2.2.2.1
  have he₂ : e₂ ≠ 0 := sub_ne_zero.mpr h.2.2.1
  have horth : inner ℝ e₁ e₂ = 0 := by rw [real_inner_comm, h.2.1]
  have horth' : inner ℝ e₂ e₁ = 0 := h.2.1
  set a := ‖e₁‖
  set b := ‖e₂‖
  have ha : 0 < a := norm_pos_iff.mpr he₁
  have hb : 0 < b := norm_pos_iff.mpr he₂
  set u := inner ℝ (P - X) e₁ / a ^ 2
  set v := inner ℝ (P - X) e₂ / b ^ 2
  have hPX : P - X = u • e₁ + v • e₂ := orth_basis_coords he₁ he₂ horth (P - X)
  have hv : v < 0 := by
    have hnum : inner ℝ (P - X) e₂ < 0 := by rw [real_inner_comm]; exact hside
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hb)
  have hW₂ : W₂ = X + (Z₁ - Y) := sub_eq_iff_eq_add'.mp h.1
  have hZ₁X : Z₁ - X = e₁ + e₂ := by simp only [e₁, e₂]; rw [hW₂]; abel
  have hPZ₁ : P - Z₁ = (u - 1) • e₁ + (v - 1) • e₂ := by
    calc
      P - Z₁ = (P - X) - (Z₁ - X) := by abel
      _ = (u • e₁ + v • e₂) - (e₁ + e₂) := by rw [hPX, hZ₁X]
      _ = (u - 1) • e₁ + (v - 1) • e₂ := by module
  have hD : u * (u - 1) * a ^ 2 + v * (v - 1) * b ^ 2 = 0 := by
    have h0 := hcirc
    rw [hPX, hPZ₁] at h0
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, horth', real_inner_self_eq_norm_sq] at h0
    linear_combination h0
  have hXP : X - P = (-u) • e₁ + (-v) • e₂ := by
    have : X - P = -(P - X) := by abel
    rw [this, hPX]; module
  have hYP : Y - P = (1 - u) • e₁ + (-v) • e₂ := by
    calc
      Y - P = (Y - X) - (P - X) := by abel
      _ = e₁ - (u • e₁ + v • e₂) := by rw [hPX]
      _ = (1 - u) • e₁ + (-v) • e₂ := by module
  have hnum : inner ℝ (X - P) (Y - P) = v * b ^ 2 := by
    rw [hXP, hYP]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, horth', real_inner_self_eq_norm_sq]
    linear_combination hD
  have hXP_sq : ‖X - P‖ ^ 2 = u * a ^ 2 + v * b ^ 2 := by
    rw [hXP, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, horth', real_inner_self_eq_norm_sq]
    linear_combination hD
  have hYP_sq : ‖Y - P‖ ^ 2 = (1 - u) * a ^ 2 + v * b ^ 2 := by
    rw [hYP, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, horth', real_inner_self_eq_norm_sq]
    linear_combination hD
  have hprod_sq : (‖X - P‖ * ‖Y - P‖) ^ 2 = ((-v) * b * Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
    have hsq_pos : 0 ≤ a ^ 2 + b ^ 2 := by positivity
    calc
      (‖X - P‖ * ‖Y - P‖) ^ 2 = ‖X - P‖ ^ 2 * ‖Y - P‖ ^ 2 := by ring
      _ = (u * a ^ 2 + v * b ^ 2) * ((1 - u) * a ^ 2 + v * b ^ 2) := by rw [hXP_sq, hYP_sq]
      _ = v ^ 2 * b ^ 2 * (a ^ 2 + b ^ 2) -
          a ^ 2 * (u * (u - 1) * a ^ 2 + v * (v - 1) * b ^ 2) := by ring
      _ = v ^ 2 * b ^ 2 * (a ^ 2 + b ^ 2) := by rw [hD]; ring
      _ = ((-v) * b) ^ 2 * (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
          rw [Real.sq_sqrt hsq_pos]; ring
      _ = ((-v) * b * Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by ring
  have hprod : ‖X - P‖ * ‖Y - P‖ = (-v) * b * Real.sqrt (a ^ 2 + b ^ 2) := by
    have hnn1 : 0 ≤ ‖X - P‖ * ‖Y - P‖ := by positivity
    have hnn2 : 0 ≤ (-v) * b * Real.sqrt (a ^ 2 + b ^ 2) := by
      have : 0 < -v := neg_pos.mpr hv
      positivity
    nlinarith
  have hcos_eq : Real.cos (∠ X P Y) = Real.cos (Real.pi - ∠ X Z₁ Y) := by
    rw [Real.cos_pi_sub, h.cos_angle_diag, EuclideanGeometry.angle,
      InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub, hnum, hprod]
    change v * b ^ 2 / (-v * b * Real.sqrt (a ^ 2 + b ^ 2)) =
      -(b / Real.sqrt (a ^ 2 + b ^ 2))
    have hv_ne : v ≠ 0 := ne_of_lt hv
    have hb_ne : b ≠ 0 := ne_of_gt hb
    have hs_ne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    field_simp
  have hmem1 : ∠ X P Y ∈ Set.Icc 0 Real.pi :=
    ⟨EuclideanGeometry.angle_nonneg X P Y, EuclideanGeometry.angle_le_pi X P Y⟩
  have hmem2 : Real.pi - ∠ X Z₁ Y ∈ Set.Icc 0 Real.pi := by
    refine ⟨?_, ?_⟩
    · linarith [EuclideanGeometry.angle_le_pi X Z₁ Y]
    · linarith [EuclideanGeometry.angle_nonneg X Z₁ Y]
  have hang : ∠ X P Y = Real.pi - ∠ X Z₁ Y :=
    Real.injOn_cos hmem1 hmem2 hcos_eq
  linarith

/-- Converse inscribed-angle theorem on `rectCircumcircle X Y Z₁ W₂`: if `P` lies on the
`Opp`-side of `XY` (`⟪W₂ - X, P - X⟫ < 0`) and `∠ X P Y + ∠ X Z₁ Y = π`, then `P` lies on the
circumcircle (`⟪P - X, P - Z₁⟫ = 0`). -/
theorem IsOutwardRectangle.inner_diag_eq_zero_of_angle_add_eq_pi {X Y Z₁ W₂ Opp : Plane}
    (h : IsOutwardRectangle X Y Z₁ W₂ Opp) {P : Plane}
    (hside : inner ℝ (W₂ - X) (P - X) < 0)
    (hang : ∠ X P Y + ∠ X Z₁ Y = Real.pi) :
    inner ℝ (P - X) (P - Z₁) = 0 := by
  set e₁ := Y - X
  set e₂ := W₂ - X
  have he₁ : e₁ ≠ 0 := sub_ne_zero.mpr h.2.2.2.1
  have he₂ : e₂ ≠ 0 := sub_ne_zero.mpr h.2.2.1
  have horth : inner ℝ e₁ e₂ = 0 := by rw [real_inner_comm, h.2.1]
  have horth' : inner ℝ e₂ e₁ = 0 := h.2.1
  obtain ⟨a, ha_eq⟩ : ∃ a, a = ‖e₁‖ := ⟨_, rfl⟩
  obtain ⟨b, hb_eq⟩ : ∃ b, b = ‖e₂‖ := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_eq]; exact norm_pos_iff.mpr he₁
  have hb : 0 < b := by rw [hb_eq]; exact norm_pos_iff.mpr he₂
  set u := inner ℝ (P - X) e₁ / a ^ 2
  set v := inner ℝ (P - X) e₂ / b ^ 2
  have hPX : P - X = u • e₁ + v • e₂ := by
    simpa only [u, v, ha_eq, hb_eq] using orth_basis_coords he₁ he₂ horth (P - X)
  have hv : v < 0 :=
    div_neg_of_neg_of_pos (by rw [real_inner_comm]; exact hside) (sq_pos_of_pos hb)
  have hW₂ : W₂ = X + (Z₁ - Y) := sub_eq_iff_eq_add'.mp h.1
  have hZ₁X : Z₁ - X = e₁ + e₂ := by simp only [e₁, e₂]; rw [hW₂]; abel
  have hPZ₁ : P - Z₁ = (u - 1) • e₁ + (v - 1) • e₂ := by
    calc P - Z₁ = (P - X) - (Z₁ - X) := by abel
      _ = (u • e₁ + v • e₂) - (e₁ + e₂) := by rw [hPX, hZ₁X]
      _ = (u - 1) • e₁ + (v - 1) • e₂ := by module
  obtain ⟨D, hD⟩ : ∃ D, D = inner ℝ (P - X) (P - Z₁) := ⟨_, rfl⟩
  rw [← hD]
  have hD_eq : D = u * (u - 1) * a ^ 2 + v * (v - 1) * b ^ 2 := by
    rw [hD, hPX, hPZ₁]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, horth', real_inner_self_eq_norm_sq, ← ha_eq, ← hb_eq]; ring
  have hXP : X - P = (-u) • e₁ + (-v) • e₂ := by
    have : X - P = -(P - X) := by abel
    rw [this, hPX]; module
  have hYP : Y - P = (1 - u) • e₁ + (-v) • e₂ := by
    calc Y - P = (Y - X) - (P - X) := by abel
      _ = e₁ - (u • e₁ + v • e₂) := by rw [hPX]
      _ = (1 - u) • e₁ + (-v) • e₂ := by module
  have hnum : inner ℝ (X - P) (Y - P) = D + v * b ^ 2 := by
    rw [hXP, hYP, hD_eq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, horth', real_inner_self_eq_norm_sq, ← ha_eq, ← hb_eq]; ring
  have hXP_sq : ‖X - P‖ ^ 2 = D + u * a ^ 2 + v * b ^ 2 := by
    rw [hXP, ← real_inner_self_eq_norm_sq, hD_eq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, horth', real_inner_self_eq_norm_sq, ← ha_eq, ← hb_eq]; ring
  have hYP_sq : ‖Y - P‖ ^ 2 = D + (1 - u) * a ^ 2 + v * b ^ 2 := by
    rw [hYP, ← real_inner_self_eq_norm_sq, hD_eq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, horth', real_inner_self_eq_norm_sq, ← ha_eq, ← hb_eq]; ring
  have hcos : Real.cos (∠ X P Y) = -b / Real.sqrt (a ^ 2 + b ^ 2) := by
    have hpi : ∠ X P Y = Real.pi - ∠ X Z₁ Y := by linarith
    rw [hpi, Real.cos_pi_sub, h.cos_angle_diag, ← ha_eq, ← hb_eq]; ring
  have hP_ne_X : P ≠ X := by
    intro hPX0; have : v = 0 := by simp [v, hPX0]
    linarith
  have hP_ne_Y : P ≠ Y := by
    intro hPY0; have : P - X = e₁ := by simp [e₁, hPY0]
    have : v = 0 := by simp [v, this, horth]
    linarith
  have hdenom_pos : 0 < ‖X - P‖ * ‖Y - P‖ :=
    mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hP_ne_X.symm))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hP_ne_Y.symm))
  have hs_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcross : (D + v * b ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) = -b * (‖X - P‖ * ‖Y - P‖) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
      hnum] at hcos
    exact (div_eq_div_iff (ne_of_gt hdenom_pos) (ne_of_gt hs_pos)).mp hcos
  have hnum_neg : D + v * b ^ 2 < 0 := by
    have hrhs : -b * (‖X - P‖ * ‖Y - P‖) < 0 := by nlinarith
    nlinarith
  have hsq : (D + v * b ^ 2) ^ 2 * (a ^ 2 + b ^ 2) =
      b ^ 2 * (D + u * a ^ 2 + v * b ^ 2) * (D + (1 - u) * a ^ 2 + v * b ^ 2) := by
    calc (D + v * b ^ 2) ^ 2 * (a ^ 2 + b ^ 2)
          = ((D + v * b ^ 2) * Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ = (-b * (‖X - P‖ * ‖Y - P‖)) ^ 2 := congr_arg (· ^ 2) hcross
      _ = b ^ 2 * (‖X - P‖ ^ 2 * ‖Y - P‖ ^ 2) := by ring
      _ = b ^ 2 * (D + u * a ^ 2 + v * b ^ 2) * (D + (1 - u) * a ^ 2 + v * b ^ 2) := by
            rw [hXP_sq, hYP_sq]; ring
  have hzero : (D + v * b ^ 2) ^ 2 * (a ^ 2 + b ^ 2) -
      b ^ 2 * (D + u * a ^ 2 + v * b ^ 2) * (D + (1 - u) * a ^ 2 + v * b ^ 2) = 0 :=
    sub_eq_zero.mpr hsq
  have hfac : a ^ 2 * D * (D + 2 * v * b ^ 2) = 0 := by
    calc a ^ 2 * D * (D + 2 * v * b ^ 2)
          = (D + v * b ^ 2) ^ 2 * (a ^ 2 + b ^ 2) -
              b ^ 2 * (D + u * a ^ 2 + v * b ^ 2) * (D + (1 - u) * a ^ 2 + v * b ^ 2) +
              b ^ 2 * a ^ 2 * (D - (u * (u - 1) * a ^ 2 + v * (v - 1) * b ^ 2)) := by ring
      _ = 0 + b ^ 2 * a ^ 2 * ((u * (u - 1) * a ^ 2 + v * (v - 1) * b ^ 2) -
            (u * (u - 1) * a ^ 2 + v * (v - 1) * b ^ 2)) := by rw [hzero]; nth_rw 1 [hD_eq]
      _ = 0 := by ring
  have hD2_neg : D + 2 * v * b ^ 2 < 0 := by
    have : v * b ^ 2 < 0 := mul_neg_of_neg_of_pos hv (sq_pos_of_pos hb); linarith
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (ne_of_lt hD2_neg))).resolve_left
    (ne_of_gt (sq_pos_of_pos ha))

/-- Swapping the base edge `XY` of an outward rectangle `X Y Z₁ W₂` produces the same rectangle
viewed from base `YX`: `IsOutwardRectangle Y X W₂ Z₁ Opp`. -/
theorem IsOutwardRectangle.symm_base {X Y Z₁ W₂ Opp : Plane}
    (h : IsOutwardRectangle X Y Z₁ W₂ Opp) :
    IsOutwardRectangle Y X W₂ Z₁ Opp := by
  refine ⟨h.1.symm, h.inner_Z₁_Y_X,
    sub_ne_zero.mp (by rw [h.1.symm]; exact sub_ne_zero.mpr h.2.2.1),
    h.2.2.2.1.symm, ?_⟩
  have hOpp : Opp - Y = (Opp - X) - (Y - X) := by abel
  rw [h.1.symm, hOpp, inner_sub_right, h.2.1, sub_zero]
  exact h.2.2.2.2

/-- Symmetry of the inscribed corner angles on the two diagonals: `∠ X Z₁ Y = ∠ Y W₂ X`. -/
theorem IsOutwardRectangle.angle_diag_symm {X Y Z₁ W₂ Opp : Plane}
    (h : IsOutwardRectangle X Y Z₁ W₂ Opp) :
    ∠ X Z₁ Y = ∠ Y W₂ X := by
  apply Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  rw [h.cos_angle_diag, h.symm_base.cos_angle_diag, h.1, norm_sub_rev X Y]

/-! ### Altitude Foot and Concurrency Proof -/

/-- The orthogonal projection (foot of the altitude) from `A` onto the line `B₁C₂`. -/
noncomputable def altitudeFoot (A B₁ C₂ : Plane) : Plane :=
  B₁ + ((inner ℝ (A - B₁) (C₂ - B₁)) / ‖C₂ - B₁‖ ^ 2) • (C₂ - B₁)

/-- Unfolding lemma for `altitudeFoot`. -/
theorem altitudeFoot_def (A B₁ C₂ : Plane) :
    altitudeFoot A B₁ C₂ = B₁ + ((inner ℝ (A - B₁) (C₂ - B₁)) / ‖C₂ - B₁‖ ^ 2) • (C₂ - B₁) :=
  rfl

/-- `altitudeFoot A B₁ C₂` lies on the line `line[ℝ, B₁, C₂]`. -/
theorem altitudeFoot_mem_line (A B₁ C₂ : Plane) :
    altitudeFoot A B₁ C₂ ∈ line[ℝ, B₁, C₂] := by
  rw [altitudeFoot_def]
  set t := inner ℝ (A - B₁) (C₂ - B₁) / ‖C₂ - B₁‖ ^ 2
  have hP : B₁ + t • (C₂ - B₁) = AffineMap.lineMap B₁ C₂ t := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; abel
  rw [hP]
  exact AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) (p₁ := B₁) (p₂ := C₂) t

/-- The altitude foot from `A` onto `line[ℝ, B₁, C₂]` is symmetric in `B₁` and `C₂`. -/
theorem altitudeFoot_symm (A B₁ C₂ : Plane) :
    altitudeFoot A B₁ C₂ = altitudeFoot A C₂ B₁ := by
  by_cases h : B₁ = C₂
  · subst h; rfl
  have hw : C₂ - B₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hw_sq : ‖C₂ - B₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hvec : B₁ - C₂ = -(C₂ - B₁) := by abel
  have hnorm : ‖B₁ - C₂‖ ^ 2 = ‖C₂ - B₁‖ ^ 2 := by rw [hvec, norm_neg]
  have hnum : inner ℝ (A - C₂) (B₁ - C₂) =
      ‖C₂ - B₁‖ ^ 2 - inner ℝ (A - B₁) (C₂ - B₁) := by
    have h1 : A - C₂ = (A - B₁) - (C₂ - B₁) := by abel
    rw [h1, hvec, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  rw [altitudeFoot_def, altitudeFoot_def, hnorm, hnum, hvec, smul_neg, ← sub_eq_add_neg]
  have hcoeff : inner ℝ (A - B₁) (C₂ - B₁) / ‖C₂ - B₁‖ ^ 2 +
      (‖C₂ - B₁‖ ^ 2 - inner ℝ (A - B₁) (C₂ - B₁)) / ‖C₂ - B₁‖ ^ 2 = 1 := by
    field_simp; ring
  have hsub1 : (inner ℝ (A - B₁) (C₂ - B₁) / ‖C₂ - B₁‖ ^ 2) • (C₂ - B₁) +
      ((‖C₂ - B₁‖ ^ 2 - inner ℝ (A - B₁) (C₂ - B₁)) / ‖C₂ - B₁‖ ^ 2) • (C₂ - B₁) =
      C₂ - B₁ := by
    rw [← add_smul, hcoeff, one_smul]
  calc
    B₁ + (inner ℝ (A - B₁) (C₂ - B₁) / ‖C₂ - B₁‖ ^ 2) • (C₂ - B₁)
        = B₁ + ((C₂ - B₁) -
            ((‖C₂ - B₁‖ ^ 2 - inner ℝ (A - B₁) (C₂ - B₁)) / ‖C₂ - B₁‖ ^ 2) • (C₂ - B₁)) := by
          congr 1; exact eq_sub_of_add_eq hsub1
    _ = C₂ - ((‖C₂ - B₁‖ ^ 2 - inner ℝ (A - B₁) (C₂ - B₁)) / ‖C₂ - B₁‖ ^ 2) • (C₂ - B₁) := by
          abel

/-- The altitude vector `altitudeFoot A B₁ C₂ - A` is orthogonal to `C₂ - B₁`. -/
theorem inner_altitudeFoot_sub_self (A : Plane) {B₁ C₂ : Plane} (h : B₁ ≠ C₂) :
    inner ℝ (altitudeFoot A B₁ C₂ - A) (C₂ - B₁) = 0 := by
  have hw : C₂ - B₁ ≠ 0 := sub_ne_zero.mpr h.symm
  have hw_sq : ‖C₂ - B₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  rw [altitudeFoot_def]
  have hsplit : B₁ + (inner ℝ (A - B₁) (C₂ - B₁) / ‖C₂ - B₁‖ ^ 2) • (C₂ - B₁) - A =
      -(A - B₁) + (inner ℝ (A - B₁) (C₂ - B₁) / ‖C₂ - B₁‖ ^ 2) • (C₂ - B₁) := by abel
  rw [hsplit, inner_add_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- Thales orthogonality at the altitude foot: `⟪P - A, P - B₁⟫ = 0`. -/
theorem inner_altitudeFoot_sub_left (A : Plane) {B₁ C₂ : Plane} (h : B₁ ≠ C₂) :
    inner ℝ (altitudeFoot A B₁ C₂ - A) (altitudeFoot A B₁ C₂ - B₁) = 0 := by
  have hsub : altitudeFoot A B₁ C₂ - B₁ =
      (inner ℝ (A - B₁) (C₂ - B₁) / ‖C₂ - B₁‖ ^ 2) • (C₂ - B₁) := by
    rw [altitudeFoot_def]; abel
  rw [hsub, inner_smul_right, inner_altitudeFoot_sub_self A h, mul_zero]

/-- Thales orthogonality at the altitude foot: `⟪P - A, P - C₂⟫ = 0`. -/
theorem inner_altitudeFoot_sub_right (A : Plane) {B₁ C₂ : Plane} (h : B₁ ≠ C₂) :
    inner ℝ (altitudeFoot A B₁ C₂ - A) (altitudeFoot A B₁ C₂ - C₂) = 0 := by
  rw [altitudeFoot_symm]
  exact inner_altitudeFoot_sub_left A h.symm

/-- Symmetry of `IsAcuteTriangle` in its second and third vertices. -/
theorem IsAcuteTriangle.symm_BC {A B C : Plane} (h : IsAcuteTriangle A B C) :
    IsAcuteTriangle A C B := by
  refine ⟨?_, ?_, h.2.2.2, h.2.2.1⟩
  · have hset : ({A, C, B} : Set Plane) = {A, B, C} := by ext x; simp [or_comm]
    rw [hset]
    exact h.1
  · rw [real_inner_comm]
    exact h.2.1

private lemma acute_outward_scalar_bounds {α β γ δ c h₁ : ℝ}
    (hc : 0 < c) (hh₁ : 0 < h₁) (hα : 0 < α) (hβ : β < 0) (hδ : δ < 0)
    (horth : α * γ * c ^ 2 + β * δ * h₁ ^ 2 = 0)
    (hC_acute : 0 < β ^ 2 * h₁ ^ 2 - α * (1 - α) * c ^ 2)
    (hlen : h₁ ^ 2 * (γ ^ 2 * c ^ 2 + δ ^ 2 * h₁ ^ 2) <
      c ^ 2 * (α ^ 2 * c ^ 2 + β ^ 2 * h₁ ^ 2)) :
    ((1 - α) * δ - (1 - β) * γ) * ((β + δ) - (α + γ)) < 0 := by
  have hrel : α ^ 2 * c ^ 2 * (γ ^ 2 * c ^ 2 + δ ^ 2 * h₁ ^ 2) =
      δ ^ 2 * h₁ ^ 2 * (α ^ 2 * c ^ 2 + β ^ 2 * h₁ ^ 2) := by
    have h1 : α * γ * c ^ 2 = -(β * δ * h₁ ^ 2) := by linarith
    have hsq : (α * γ * c ^ 2) ^ 2 = (-(β * δ * h₁ ^ 2)) ^ 2 := congr_arg (· ^ 2) h1
    linear_combination hsq
  have hAC_pos : 0 < α ^ 2 * c ^ 2 + β ^ 2 * h₁ ^ 2 := by positivity
  have hmul_ineq : δ ^ 2 * h₁ ^ 4 * (α ^ 2 * c ^ 2 + β ^ 2 * h₁ ^ 2) <
      α ^ 2 * c ^ 4 * (α ^ 2 * c ^ 2 + β ^ 2 * h₁ ^ 2) := by
    calc
      δ ^ 2 * h₁ ^ 4 * (α ^ 2 * c ^ 2 + β ^ 2 * h₁ ^ 2)
          = h₁ ^ 2 * (δ ^ 2 * h₁ ^ 2 * (α ^ 2 * c ^ 2 + β ^ 2 * h₁ ^ 2)) := by ring
      _ = h₁ ^ 2 * (α ^ 2 * c ^ 2 * (γ ^ 2 * c ^ 2 + δ ^ 2 * h₁ ^ 2)) := by rw [hrel]
      _ = α ^ 2 * c ^ 2 * (h₁ ^ 2 * (γ ^ 2 * c ^ 2 + δ ^ 2 * h₁ ^ 2)) := by ring
      _ < α ^ 2 * c ^ 2 * (c ^ 2 * (α ^ 2 * c ^ 2 + β ^ 2 * h₁ ^ 2)) :=
          mul_lt_mul_of_pos_left hlen (by positivity)
      _ = α ^ 2 * c ^ 4 * (α ^ 2 * c ^ 2 + β ^ 2 * h₁ ^ 2) := by ring
  have hsq_lt : (-δ * h₁ ^ 2) ^ 2 < (α * c ^ 2) ^ 2 := by
    have : δ ^ 2 * h₁ ^ 4 < α ^ 2 * c ^ 4 :=
      lt_of_mul_lt_mul_right hmul_ineq (le_of_lt hAC_pos)
    linarith
  have hδ_bound : 0 < α * c ^ 2 + δ * h₁ ^ 2 := by
    have h1 : 0 < -δ * h₁ ^ 2 := mul_pos (neg_pos.mpr hδ) (sq_pos_of_pos hh₁)
    have h2 : 0 < α * c ^ 2 := mul_pos hα (sq_pos_of_pos hc)
    nlinarith
  have hfac1 : (β + δ) - (α + γ) < 0 := by
    have hprod : α * c ^ 2 * ((β + δ) - (α + γ)) =
        β * (α * c ^ 2 + δ * h₁ ^ 2) - α ^ 2 * c ^ 2 + α * δ * c ^ 2 -
          (α * γ * c ^ 2 + β * δ * h₁ ^ 2) := by ring
    rw [horth, sub_zero] at hprod
    have h1 : β * (α * c ^ 2 + δ * h₁ ^ 2) < 0 := mul_neg_of_neg_of_pos hβ hδ_bound
    have h2 : 0 < α ^ 2 * c ^ 2 := by positivity
    have h3 : α * δ * c ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα hδ) (sq_pos_of_pos hc)
    exact neg_of_mul_neg_right (by linarith : α * c ^ 2 * ((β + δ) - (α + γ)) < 0)
      (by positivity)
  have hfac2 : 0 < (1 - α) * δ - (1 - β) * γ := by
    have hβ_ineq : β ^ 2 * h₁ ^ 2 < β * (β - 1) * h₁ ^ 2 := by
      have : 0 < -β * h₁ ^ 2 := mul_pos (neg_pos.mpr hβ) (sq_pos_of_pos hh₁)
      linarith
    have hprod : α * c ^ 2 * ((1 - α) * δ - (1 - β) * γ) =
        (-δ) * (β * (β - 1) * h₁ ^ 2 - α * (1 - α) * c ^ 2) -
          (1 - β) * (α * γ * c ^ 2 + β * δ * h₁ ^ 2) := by ring
    rw [horth, mul_zero, sub_zero] at hprod
    have hmul : 0 < α * c ^ 2 * ((1 - α) * δ - (1 - β) * γ) := by
      rw [hprod]; exact mul_pos (neg_pos.mpr hδ) (by linarith)
    exact pos_of_mul_pos_right hmul (by positivity)
  exact mul_neg_of_pos_of_neg hfac2 hfac1

private lemma acute_outward_side_and_ne {A B C B₁ A₂ A₁ C₂ : Plane}
    (hABC : IsAcuteTriangle A B C)
    (hC : IsOutwardRectangle A B B₁ A₂ C)
    (hB : IsOutwardRectangle C A A₁ C₂ B)
    (hsum : Real.pi / 2 < ∠ C A₁ A + ∠ A B₁ B) :
    B₁ ≠ C₂ ∧ inner ℝ (C₂ - C) (altitudeFoot A B₁ C₂ - C) < 0 := by
  set e₁ := B - A; set e₂ := A₂ - A
  have he₁ : e₁ ≠ 0 := sub_ne_zero.mpr hC.2.2.2.1
  have he₂ : e₂ ≠ 0 := sub_ne_zero.mpr hC.2.2.1
  have horth : inner ℝ e₁ e₂ = 0 := by rw [real_inner_comm, hC.2.1]
  have horth' : inner ℝ e₂ e₁ = 0 := hC.2.1
  obtain ⟨c, hc_eq⟩ : ∃ c, c = ‖e₁‖ := ⟨_, rfl⟩
  obtain ⟨h₁, hh₁_eq⟩ : ∃ h₁, h₁ = ‖e₂‖ := ⟨_, rfl⟩
  have hc : 0 < c := hc_eq ▸ norm_pos_iff.mpr he₁
  have hh₁ : 0 < h₁ := hh₁_eq ▸ norm_pos_iff.mpr he₂
  obtain ⟨α, hα_eq⟩ : ∃ α, α = inner ℝ (C - A) e₁ / c ^ 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ_eq⟩ : ∃ β, β = inner ℝ (C - A) e₂ / h₁ ^ 2 := ⟨_, rfl⟩
  have hCA : C - A = α • e₁ + β • e₂ := by
    rw [hα_eq, hβ_eq, hc_eq, hh₁_eq]; exact orth_basis_coords he₁ he₂ horth (C - A)
  obtain ⟨γ, hγ_eq⟩ : ∃ γ, γ = inner ℝ (C₂ - C) e₁ / c ^ 2 := ⟨_, rfl⟩
  obtain ⟨δ, hδ_eq⟩ : ∃ δ, δ = inner ℝ (C₂ - C) e₂ / h₁ ^ 2 := ⟨_, rfl⟩
  have hC₂C : C₂ - C = γ • e₁ + δ • e₂ := by
    rw [hγ_eq, hδ_eq, hc_eq, hh₁_eq]; exact orth_basis_coords he₁ he₂ horth (C₂ - C)
  have hα : 0 < α := by
    rw [hα_eq]; exact div_pos (by rw [real_inner_comm]; exact hABC.2.1) (sq_pos_of_pos hc)
  have hβ : β < 0 := by
    rw [hβ_eq]
    exact div_neg_of_neg_of_pos (by rw [real_inner_comm]; exact hC.2.2.2.2) (sq_pos_of_pos hh₁)
  have horth_C₂ : α * γ * c ^ 2 + β * δ * h₁ ^ 2 = 0 := by
    have h0 : inner ℝ (C₂ - C) (A - C) = 0 := hB.2.1
    have hAC_eq : A - C = (-α) • e₁ + (-β) • e₂ := by
      have : A - C = -(C - A) := by abel
      rw [this, hCA]; module
    rw [hC₂C, hAC_eq] at h0
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, horth', real_inner_self_eq_norm_sq, ← hc_eq, ← hh₁_eq] at h0
    linarith
  have hγ : γ < 0 := by
    have hside_B : inner ℝ (C₂ - C) (B - C) < 0 := hB.2.2.2.2
    have hBC_eq : B - C = (1 - α) • e₁ + (-β) • e₂ := by
      calc B - C = (B - A) - (C - A) := by abel
        _ = e₁ - (α • e₁ + β • e₂) := by rw [hCA]
        _ = (1 - α) • e₁ + (-β) • e₂ := by module
    rw [hC₂C, hBC_eq] at hside_B
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, horth', real_inner_self_eq_norm_sq, ← hc_eq, ← hh₁_eq] at hside_B
    exact neg_of_mul_neg_left (by linarith : γ * c ^ 2 < 0) (sq_nonneg c)
  have hδ : δ < 0 := by
    have hpos1 : 0 < -(α * γ * c ^ 2) := by
      have : α * γ < 0 := mul_neg_of_pos_of_neg hα hγ
      have : 0 < c ^ 2 := sq_pos_of_pos hc; nlinarith
    have hβδ : 0 < β * δ := pos_of_mul_pos_left (by linarith : 0 < β * δ * h₁ ^ 2) (sq_nonneg h₁)
    by_contra hδ_ge; push Not at hδ_ge
    have : β * δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hβ) hδ_ge; linarith
  have hA₂_eq : A₂ = A + (B₁ - B) := sub_eq_iff_eq_add'.mp hC.1
  have hB₁A : B₁ - A = e₁ + e₂ := by simp only [e₁, e₂]; rw [hA₂_eq]; abel
  have hB₁_ne_C₂ : B₁ ≠ C₂ := by
    intro h_eq
    have h1 : inner ℝ (B₁ - A) (C₂ - C) < 0 := by
      rw [hB₁A, hC₂C]
      simp only [inner_add_left, inner_add_right, inner_smul_right, horth, horth',
        real_inner_self_eq_norm_sq, ← hc_eq, ← hh₁_eq]
      have : γ * c ^ 2 < 0 := mul_neg_of_neg_of_pos hγ (sq_pos_of_pos hc)
      have : δ * h₁ ^ 2 < 0 := mul_neg_of_neg_of_pos hδ (sq_pos_of_pos hh₁); linarith
    have h2 : 0 < inner ℝ (C₂ - A) (C₂ - C) := by
      have hsplit : C₂ - A = (C - A) + (C₂ - C) := by abel
      have horth_AC : inner ℝ (C - A) (C₂ - C) = 0 := by
        have : C - A = -(A - C) := by abel
        rw [this, inner_neg_left, real_inner_comm, hB.2.1, neg_zero]
      rw [hsplit, inner_add_left, horth_AC, zero_add, real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hB.2.2.1))
    rw [h_eq] at h1; linarith
  refine ⟨hB₁_ne_C₂, ?_⟩
  set θ₁ := ∠ C A₁ A; set θ₂ := ∠ A B₁ B
  have hθ₁_pos : 0 < θ₁ := by
    by_contra h0
    have heq0 : θ₁ = 0 := le_antisymm (not_lt.mp h0) (EuclideanGeometry.angle_nonneg C A₁ A)
    have hcos0 : Real.cos θ₁ = 1 := by rw [heq0, Real.cos_zero]
    rw [hB.cos_angle_diag] at hcos0
    have ha_pos : 0 < ‖A - C‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hB.2.2.2.1)
    have hs_pos : 0 < Real.sqrt (‖A - C‖ ^ 2 + ‖C₂ - C‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq := congr_arg (· ^ 2) ((div_eq_one_iff_eq (ne_of_gt hs_pos)).mp hcos0)
    rw [Real.sq_sqrt (by positivity)] at hsq; nlinarith
  have hθ₂_pos : 0 < θ₂ := by
    by_contra h0
    have heq0 : θ₂ = 0 := le_antisymm (not_lt.mp h0) (EuclideanGeometry.angle_nonneg A B₁ B)
    have hcos0 : Real.cos θ₂ = 1 := by rw [heq0, Real.cos_zero]
    rw [hC.cos_angle_diag] at hcos0
    have hs_pos : 0 < Real.sqrt (‖B - A‖ ^ 2 + ‖A₂ - A‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq := congr_arg (· ^ 2) ((div_eq_one_iff_eq (ne_of_gt hs_pos)).mp hcos0)
    rw [Real.sq_sqrt (by positivity)] at hsq; nlinarith
  have hθ₁_lt : θ₁ < Real.pi / 2 := hB.angle_diag_lt_pi_div_two
  have hθ₂_lt : θ₂ < Real.pi / 2 := hC.angle_diag_lt_pi_div_two
  have hcos_sum_neg : Real.cos (θ₁ + θ₂) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hsum (by linarith)
  rw [Real.cos_add] at hcos_sum_neg
  have hcos1_nn : 0 ≤ Real.cos θ₁ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcos2_nn : 0 ≤ Real.cos θ₂ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsin1_nn : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsin2_nn : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcos_sq_sum : (Real.cos θ₁) ^ 2 + (Real.cos θ₂) ^ 2 < 1 := by
    have hprod_lt : Real.cos θ₁ * Real.cos θ₂ < Real.sin θ₁ * Real.sin θ₂ := by linarith
    have hsq_lt : (Real.cos θ₁ * Real.cos θ₂) ^ 2 < (Real.sin θ₁ * Real.sin θ₂) ^ 2 :=
      sq_lt_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg hcos1_nn hcos2_nn),
          abs_of_nonneg (mul_nonneg hsin1_nn hsin2_nn)]
        exact hprod_lt)
    have hs1 : (Real.sin θ₁) ^ 2 = 1 - (Real.cos θ₁) ^ 2 := Real.sin_sq θ₁
    have hs2 : (Real.sin θ₂) ^ 2 = 1 - (Real.cos θ₂) ^ 2 := Real.sin_sq θ₂; nlinarith
  have hcos1_sq : (Real.cos θ₁) ^ 2 = ‖C₂ - C‖ ^ 2 / (‖A - C‖ ^ 2 + ‖C₂ - C‖ ^ 2) := by
    rw [hB.cos_angle_diag, div_pow, Real.sq_sqrt (by positivity)]
  have hcos2_sq : (Real.cos θ₂) ^ 2 = h₁ ^ 2 / (c ^ 2 + h₁ ^ 2) := by
    rw [hC.cos_angle_diag, div_pow, Real.sq_sqrt (by positivity)]
    simp only [e₁, e₂, ← hc_eq, ← hh₁_eq]
  have hlen_ineq : h₁ ^ 2 * ‖C₂ - C‖ ^ 2 < c ^ 2 * ‖A - C‖ ^ 2 := by
    rw [hcos1_sq, hcos2_sq] at hcos_sq_sum
    have hd1 : 0 < ‖A - C‖ ^ 2 + ‖C₂ - C‖ ^ 2 := by
      have : 0 < ‖C₂ - C‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hB.2.2.1); positivity
    have hd2 : 0 < c ^ 2 + h₁ ^ 2 := by positivity
    have hmul : (‖C₂ - C‖ ^ 2 / (‖A - C‖ ^ 2 + ‖C₂ - C‖ ^ 2) + h₁ ^ 2 / (c ^ 2 + h₁ ^ 2)) *
        ((‖A - C‖ ^ 2 + ‖C₂ - C‖ ^ 2) * (c ^ 2 + h₁ ^ 2)) <
        1 * ((‖A - C‖ ^ 2 + ‖C₂ - C‖ ^ 2) * (c ^ 2 + h₁ ^ 2)) :=
      mul_lt_mul_of_pos_right hcos_sq_sum (mul_pos hd1 hd2)
    have hclear : (‖C₂ - C‖ ^ 2 / (‖A - C‖ ^ 2 + ‖C₂ - C‖ ^ 2) + h₁ ^ 2 / (c ^ 2 + h₁ ^ 2)) *
        ((‖A - C‖ ^ 2 + ‖C₂ - C‖ ^ 2) * (c ^ 2 + h₁ ^ 2)) =
        ‖C₂ - C‖ ^ 2 * (c ^ 2 + h₁ ^ 2) + h₁ ^ 2 * (‖A - C‖ ^ 2 + ‖C₂ - C‖ ^ 2) := by
      have hd1_ne : ‖A - C‖ ^ 2 + ‖C₂ - C‖ ^ 2 ≠ 0 := ne_of_gt hd1
      have hd2_ne : c ^ 2 + h₁ ^ 2 ≠ 0 := ne_of_gt hd2; field_simp
    linarith
  have hAC_sq : ‖A - C‖ ^ 2 = α ^ 2 * c ^ 2 + β ^ 2 * h₁ ^ 2 := by
    have : A - C = -(C - A) := by abel
    rw [this, norm_neg, hCA, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, horth', real_inner_self_eq_norm_sq, ← hc_eq, ← hh₁_eq]; ring
  have hC₂C_sq : ‖C₂ - C‖ ^ 2 = γ ^ 2 * c ^ 2 + δ ^ 2 * h₁ ^ 2 := by
    rw [hC₂C, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, horth', real_inner_self_eq_norm_sq, ← hc_eq, ← hh₁_eq]; ring
  have hC_acute : 0 < β ^ 2 * h₁ ^ 2 - α * (1 - α) * c ^ 2 := by
    have hCa := hABC.2.2.2
    have hAC_eq : A - C = (-α) • e₁ + (-β) • e₂ := by
      have : A - C = -(C - A) := by abel
      rw [this, hCA]; module
    have hBC_eq : B - C = (1 - α) • e₁ + (-β) • e₂ := by
      calc B - C = (B - A) - (C - A) := by abel
        _ = e₁ - (α • e₁ + β • e₂) := by rw [hCA]
        _ = (1 - α) • e₁ + (-β) • e₂ := by module
    rw [hAC_eq, hBC_eq] at hCa
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, horth', real_inner_self_eq_norm_sq, ← hc_eq, ← hh₁_eq] at hCa
    linarith
  have hscal := acute_outward_scalar_bounds hc hh₁ hα hβ hδ horth_C₂ hC_acute
    (by rwa [hAC_sq, hC₂C_sq] at hlen_ineq)
  have hdet_sq : (det2 e₁ e₂) ^ 2 = c ^ 2 * h₁ ^ 2 := by
    have h0 : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 = 0 := by simpa [plane_inner_eq] using horth
    simp only [det2, hc_eq, hh₁_eq, plane_norm_sq_eq]
    linear_combination -(e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) * h0
  have hC₂A : C₂ - A = (α + γ) • e₁ + (β + δ) • e₂ := by
    calc C₂ - A = (C - A) + (C₂ - C) := by abel
      _ = (α • e₁ + β • e₂) + (γ • e₁ + δ • e₂) := by rw [hCA, hC₂C]
      _ = (α + γ) • e₁ + (β + δ) • e₂ := by module
  have hB₁C : B₁ - C = (1 - α) • e₁ + (1 - β) • e₂ := by
    calc B₁ - C = (B₁ - A) - (C - A) := by abel
      _ = (e₁ + e₂) - (α • e₁ + β • e₂) := by rw [hB₁A, hCA]
      _ = (1 - α) • e₁ + (1 - β) • e₂ := by module
  have hdet1 : det2 (B₁ - A) (C₂ - A) = ((β + δ) - (α + γ)) * det2 e₁ e₂ := by
    rw [hB₁A, hC₂A]; simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdet2 : det2 (B₁ - C) (C₂ - C) = ((1 - α) * δ - (1 - β) * γ) * det2 e₁ e₂ := by
    rw [hB₁C, hC₂C]; simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdet_prod_neg : det2 (B₁ - C) (C₂ - C) * det2 (B₁ - A) (C₂ - A) < 0 := by
    rw [hdet1, hdet2]
    have heq : (((1 - α) * δ - (1 - β) * γ) * det2 e₁ e₂) * (((β + δ) - (α + γ)) * det2 e₁ e₂) =
        (((1 - α) * δ - (1 - β) * γ) * ((β + δ) - (α + γ))) * (det2 e₁ e₂) ^ 2 := by ring
    rw [heq, hdet_sq]; exact mul_neg_of_neg_of_pos hscal (by positivity)
  obtain ⟨P, hP_eq⟩ : ∃ P, P = altitudeFoot A B₁ C₂ := ⟨_, rfl⟩
  rw [← hP_eq]
  have hP_sub : P - A = (B₁ - A) + (inner ℝ (A - B₁) (C₂ - B₁) / ‖C₂ - B₁‖ ^ 2) • (C₂ - B₁) := by
    rw [hP_eq, altitudeFoot_def]; abel
  have hw_sq_pos : 0 < ‖C₂ - B₁‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hB₁_ne_C₂.symm))
  have hw_sq_ne : ‖C₂ - B₁‖ ^ 2 ≠ 0 := ne_of_gt hw_sq_pos
  have hlagrange : ‖C₂ - B₁‖ ^ 2 * inner ℝ (C₂ - C) (P - A) =
      det2 (B₁ - C) (C₂ - C) * det2 (B₁ - A) (C₂ - A) := by
    have h1 : ‖C₂ - B₁‖ ^ 2 * inner ℝ (C₂ - C) (P - A) =
        ‖C₂ - B₁‖ ^ 2 * inner ℝ (C₂ - C) (B₁ - A) -
          inner ℝ (B₁ - A) (C₂ - B₁) * inner ℝ (C₂ - C) (C₂ - B₁) := by
      rw [hP_sub, inner_add_right, inner_smul_right]
      have hneg : inner ℝ (A - B₁) (C₂ - B₁) = -inner ℝ (B₁ - A) (C₂ - B₁) := by
        have : A - B₁ = -(B₁ - A) := by abel
        rw [this, inner_neg_left]
      rw [hneg, mul_add, ← mul_assoc, mul_div_cancel₀ _ hw_sq_ne]; ring
    have hdet_eq1 : det2 (C₂ - C) (C₂ - B₁) = det2 (B₁ - C) (C₂ - C) := by
      have : C₂ - B₁ = (C₂ - C) - (B₁ - C) := by abel
      rw [this, det2_sub_right, det2_self, zero_sub, det2_skew, neg_neg]
    have hdet_eq2 : det2 (B₁ - A) (C₂ - B₁) = det2 (B₁ - A) (C₂ - A) := by
      have : C₂ - B₁ = (C₂ - A) - (B₁ - A) := by abel
      rw [this, det2_sub_right, det2_self, sub_zero]
    rw [h1, norm_sq_mul_inner_sub_inner_mul_inner, hdet_eq1, hdet_eq2]
  have hPA_neg : inner ℝ (C₂ - C) (P - A) < 0 :=
    neg_of_mul_neg_right (hlagrange.trans_lt hdet_prod_neg) (le_of_lt hw_sq_pos)
  have hPC_eq : P - C = (P - A) - (C - A) := by abel
  have horth_AC' : inner ℝ (C₂ - C) (C - A) = 0 := by
    have : C - A = -(A - C) := by abel
    rw [this, inner_neg_right, hB.2.1, neg_zero]
  rw [hPC_eq, inner_sub_right, horth_AC', sub_zero]; exact hPA_neg

private lemma outward_opposite_vertices_ne {A B C C₁ B₂ B₁ A₂ : Plane}
    (hABC : IsAcuteTriangle A B C)
    (hA : IsOutwardRectangle B C C₁ B₂ A)
    (hC : IsOutwardRectangle A B B₁ A₂ C) :
    C₁ ≠ A₂ := by
  set f₁ := C - B
  set f₂ := B₂ - B
  have hf₁ : f₁ ≠ 0 := sub_ne_zero.mpr hA.2.2.2.1
  have hf₂ : f₂ ≠ 0 := sub_ne_zero.mpr hA.2.2.1
  have horth : inner ℝ f₁ f₂ = 0 := by rw [real_inner_comm, hA.2.1]
  have horth' : inner ℝ f₂ f₁ = 0 := hA.2.1
  obtain ⟨a, ha_eq⟩ : ∃ a, a = ‖f₁‖ := ⟨_, rfl⟩
  obtain ⟨b, hb_eq⟩ : ∃ b, b = ‖f₂‖ := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_eq]; exact norm_pos_iff.mpr hf₁
  have hb : 0 < b := by rw [hb_eq]; exact norm_pos_iff.mpr hf₂
  set x₁ := inner ℝ (A - B) f₁ / a ^ 2
  set y₁ := inner ℝ (A - B) f₂ / b ^ 2
  have hAB : A - B = x₁ • f₁ + y₁ • f₂ := by
    simpa only [x₁, y₁, ha_eq, hb_eq] using orth_basis_coords hf₁ hf₂ horth (A - B)
  set x₂ := inner ℝ (A₂ - A) f₁ / a ^ 2
  set y₂ := inner ℝ (A₂ - A) f₂ / b ^ 2
  have hA₂A : A₂ - A = x₂ • f₁ + y₂ • f₂ := by
    simpa only [x₂, y₂, ha_eq, hb_eq] using orth_basis_coords hf₁ hf₂ horth (A₂ - A)
  have hx₁ : 0 < x₁ := div_pos hABC.2.2.1 (sq_pos_of_pos ha)
  have hy₁ : y₁ < 0 :=
    div_neg_of_neg_of_pos (by rw [real_inner_comm]; exact hA.2.2.2.2) (sq_pos_of_pos hb)
  have horth_A₂ : x₁ * x₂ * a ^ 2 + y₁ * y₂ * b ^ 2 = 0 := by
    have h0 : inner ℝ (A₂ - A) (B - A) = 0 := hC.2.1
    have hBA_eq : B - A = (-x₁) • f₁ + (-y₁) • f₂ := by
      have : B - A = -(A - B) := by abel
      rw [this, hAB]; module
    rw [hA₂A, hBA_eq] at h0
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, horth', real_inner_self_eq_norm_sq, ← ha_eq, ← hb_eq] at h0
    linear_combination -h0
  have hx₂ : x₂ < 0 := by
    have hside_C : inner ℝ (A₂ - A) (C - A) < 0 := hC.2.2.2.2
    have hCA_eq : C - A = (1 - x₁) • f₁ + (-y₁) • f₂ := by
      have : C - A = f₁ - (A - B) := by simp only [f₁]; abel
      rw [this, hAB]; module
    rw [hA₂A, hCA_eq] at hside_C
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, horth', real_inner_self_eq_norm_sq, ← ha_eq, ← hb_eq] at hside_C
    exact neg_of_mul_neg_left (by linear_combination hside_C + horth_A₂ : x₂ * a ^ 2 < 0)
      (sq_nonneg a)
  have hy₂ : y₂ < 0 := by
    have hpos1 : 0 < -(x₁ * x₂ * a ^ 2) := by
      have : x₁ * x₂ < 0 := mul_neg_of_pos_of_neg hx₁ hx₂
      have : 0 < a ^ 2 := sq_pos_of_pos ha
      nlinarith
    have hy₁₂ : 0 < y₁ * y₂ := pos_of_mul_pos_left (by linarith : 0 < y₁ * y₂ * b ^ 2) (sq_nonneg b)
    by_contra hy₂_ge; push Not at hy₂_ge
    have : y₁ * y₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hy₁) hy₂_ge
    linarith
  intro heq
  have h1 : 0 < inner ℝ f₂ (C₁ - B) := by
    have hC₁B : C₁ - B = f₁ + f₂ := by
      have hC₁ : C₁ = C + (B₂ - B) := sub_eq_iff_eq_add'.mp hA.1.symm
      simp only [f₁, f₂]; rw [hC₁]; abel
    rw [hC₁B, inner_add_right, horth', zero_add, real_inner_self_eq_norm_sq, ← hb_eq]
    exact sq_pos_of_pos hb
  have h2 : inner ℝ f₂ (A₂ - B) < 0 := by
    have hA₂B : A₂ - B = (x₁ + x₂) • f₁ + (y₁ + y₂) • f₂ := by
      have : A₂ - B = (A - B) + (A₂ - A) := by abel
      rw [this, hAB, hA₂A]; module
    rw [hA₂B, inner_add_right, inner_smul_right, inner_smul_right, horth', mul_zero, zero_add,
      real_inner_self_eq_norm_sq, ← hb_eq]
    exact mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hb)
  rw [heq] at h1; linarith

private lemma angle_le_of_smul {A Q P C : Plane} {t₀ : ℝ}
    (hQ : Q ≠ A) (ht₀ : 1 < t₀) (hPA : P - A = t₀ • (Q - A)) :
    ∠ A P C ≤ ∠ A Q C := by
  by_contra hlt; push Not at hlt
  have hcos_lt : Real.cos (∠ A P C) < Real.cos (∠ A Q C) :=
    Real.strictAntiOn_cos
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ hlt
  set w := Q - A; set w' : Plane := !₂[-w 1, w 0]
  have hw : w ≠ 0 := sub_ne_zero.mpr hQ
  have horth : inner ℝ w w' = 0 := by
    simp only [plane_inner_eq, w', Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hnorm_w' : ‖w'‖ ^ 2 = ‖w‖ ^ 2 := by
    simp only [plane_norm_sq_eq, w', Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hw' : w' ≠ 0 := fun h0 =>
    hw (norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [← hnorm_w', h0]; simp)))
  obtain ⟨a, ha_eq⟩ : ∃ a, a = ‖w‖ := ⟨_, rfl⟩
  have ha : 0 < a := ha_eq ▸ norm_pos_iff.mpr hw
  obtain ⟨x, hx_eq⟩ : ∃ x, x = inner ℝ (C - A) w / a ^ 2 := ⟨_, rfl⟩
  obtain ⟨y, hy_eq⟩ : ∃ y, y = inner ℝ (C - A) w' / a ^ 2 := ⟨_, rfl⟩
  have hCA : C - A = x • w + y • w' := by
    have h := orth_basis_coords hw hw' horth (C - A)
    rw [hnorm_w', ← ha_eq] at h; rw [hx_eq, hy_eq]; exact h
  have hcos_formula : ∀ {R : Plane} {t : ℝ}, 0 < t → R - A = t • w →
      Real.cos (∠ A R C) = (t - x) / Real.sqrt ((t - x) ^ 2 + y ^ 2) := by
    intro R t ht hRA
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
    have hAR : A - R = (-t) • w := by rw [← neg_sub, hRA, neg_smul]
    have hCR : C - R = (x - t) • w + y • w' := by
      calc C - R = (C - A) - (R - A) := by abel
        _ = (x • w + y • w') - t • w := by rw [hCA, hRA]
        _ = (x - t) • w + y • w' := by module
    have hin : inner ℝ (A - R) (C - R) = t * (t - x) * a ^ 2 := by
      rw [hAR, hCR, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
        inner_smul_right, horth, real_inner_self_eq_norm_sq, ← ha_eq]; simp; ring
    have hn1 : ‖A - R‖ = t * a := by
      rw [hAR, norm_smul, Real.norm_of_nonpos (by linarith), ← ha_eq]; ring
    have horth' : inner ℝ w' w = 0 := by rw [real_inner_comm, horth]
    have hn2_sq : ‖C - R‖ ^ 2 = (Real.sqrt ((t - x) ^ 2 + y ^ 2) * a) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hCR, mul_pow, Real.sq_sqrt (by positivity)]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, horth, horth', real_inner_self_eq_norm_sq, hnorm_w', ← ha_eq]
      ring
    have hn2 : ‖C - R‖ = Real.sqrt ((t - x) ^ 2 + y ^ 2) * a := by
      have := congr_arg Real.sqrt hn2_sq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at this
    rw [vsub_eq_sub, vsub_eq_sub, hin, hn1, hn2]
    by_cases h0 : (t - x) ^ 2 + y ^ 2 = 0
    · have htx : t - x = 0 := by nlinarith [sq_nonneg (t - x), sq_nonneg y]
      rw [h0, htx]; simp
    · have hs_pos : 0 < Real.sqrt ((t - x) ^ 2 + y ^ 2) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
      field_simp
  rw [hcos_formula (by linarith) hPA, hcos_formula zero_lt_one (by simp [w])] at hcos_lt
  set u₁ := 1 - x; set u₂ := t₀ - x
  have hu_lt : u₁ < u₂ := by simp only [u₁, u₂]; linarith
  set s₁ := Real.sqrt (u₁ ^ 2 + y ^ 2); set s₂ := Real.sqrt (u₂ ^ 2 + y ^ 2)
  have hs₁ : 0 ≤ s₁ := Real.sqrt_nonneg _; have hs₂ : 0 ≤ s₂ := Real.sqrt_nonneg _
  have hs₁_sq : s₁ ^ 2 = u₁ ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hs₂_sq : s₂ ^ 2 = u₂ ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hmid : u₁ ≤ 0 ∧ 0 ≤ u₂
  · linarith [div_nonpos_of_nonpos_of_nonneg hmid.1 hs₁, div_nonneg hmid.2 hs₂]
  · push Not at hmid
    have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (by
      by_cases hu₁ : u₁ ≤ 0
      · have : 0 < u₁ ^ 2 := sq_pos_of_ne_zero (ne_of_lt (lt_trans hu_lt (hmid hu₁))); positivity
      · push Not at hu₁; positivity)
    have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr (by
      by_cases hu₁ : u₁ ≤ 0
      · have : 0 < u₂ ^ 2 := sq_pos_of_ne_zero (ne_of_lt (hmid hu₁)); positivity
      · push Not at hu₁
        have : 0 < u₂ ^ 2 := sq_pos_of_ne_zero (ne_of_gt (lt_trans hu₁ hu_lt)); positivity)
    rw [div_lt_div_iff₀ hs₂_pos hs₁_pos] at hcos_lt
    have hdiff_sq : (u₁ * s₂) ^ 2 - (u₂ * s₁) ^ 2 = (u₁ ^ 2 - u₂ ^ 2) * y ^ 2 := by
      rw [mul_pow, mul_pow, hs₁_sq, hs₂_sq]; ring
    have hy_nn : 0 ≤ y ^ 2 := sq_nonneg y
    by_cases hu₁ : u₁ ≤ 0
    · have hu₂ : u₂ < 0 := hmid hu₁
      have h1 : u₁ * s₂ < 0 := mul_neg_of_neg_of_pos (by linarith) hs₂_pos
      have h2 : u₂ * s₁ < 0 := mul_neg_of_neg_of_pos hu₂ hs₁_pos
      have hsq_lt : (u₁ * s₂) ^ 2 < (u₂ * s₁) ^ 2 := by nlinarith
      have hsq_ge : (u₂ * s₁) ^ 2 ≤ (u₁ * s₂) ^ 2 := by
        have : 0 ≤ (u₁ ^ 2 - u₂ ^ 2) * y ^ 2 := mul_nonneg (by nlinarith) hy_nn
        linarith
      linarith
    · push Not at hu₁
      have h1 : 0 < u₁ * s₂ := mul_pos hu₁ hs₂_pos
      have h2 : 0 < u₂ * s₁ := mul_pos (by linarith) hs₁_pos
      have hsq_lt : (u₂ * s₁) ^ 2 < (u₁ * s₂) ^ 2 := by nlinarith
      have hsq_ge : (u₁ * s₂) ^ 2 ≤ (u₂ * s₁) ^ 2 := by
        have : (u₁ ^ 2 - u₂ ^ 2) * y ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hy_nn
        linarith
      linarith

private lemma acute_interior_angle_sum {A B C P : Plane}
    (hABC : IsAcuteTriangle A B C) {s r : ℝ} (hs_pos : 0 < s) (hr_pos : 0 < r)
    (hPA_sr : P - A = s • (B - A) + r • (C - A))
    (hang_gt : Real.pi < ∠ A P C + ∠ A P B) :
    s + r < 1 ∧ ∠ A P C + ∠ A P B + ∠ B P C = 2 * Real.pi := by
  obtain ⟨t₀, ht₀_eq⟩ : ∃ t₀, t₀ = s + r := ⟨_, rfl⟩
  have ht₀_pos : 0 < t₀ := by rw [ht₀_eq]; exact add_pos hs_pos hr_pos
  have ht₀_ne : t₀ ≠ 0 := ne_of_gt ht₀_pos
  obtain ⟨Q, hQ_eq⟩ : ∃ Q, Q = A + (s / t₀) • (B - A) + (r / t₀) • (C - A) := ⟨_, rfl⟩
  have hQ_sbtw : Sbtw ℝ B Q C := by
    rw [sbtw_iff_mem_image_Ioo_and_ne]
    refine ⟨⟨r / t₀, ⟨div_pos hr_pos ht₀_pos, (div_lt_one ht₀_pos).mpr (by linarith)⟩, ?_⟩,
      hABC.ne_BC⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    have h1 : 1 - r / t₀ = s / t₀ := by rw [ht₀_eq]; field_simp; ring
    calc
      (r / t₀) • (C - B) + B = (1 - r / t₀) • (B - A) + (r / t₀) • (C - A) + A := by module
      _ = Q := by rw [h1, hQ_eq]; abel
  have hPA_t₀ : P - A = t₀ • (Q - A) := by
    have hQA : Q - A = (s / t₀) • (B - A) + (r / t₀) • (C - A) := by rw [hQ_eq]; abel
    rw [hPA_sr, hQA, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ht₀_ne,
      mul_div_cancel₀ _ ht₀_ne]
  have hA_ne_P : A ≠ P := by
    intro hAP0
    have h0 : s • (B - A) + r • (C - A) = 0 := by rw [← hPA_sr, ← hAP0, sub_self]
    apply hABC.1
    refine (collinear_iff_of_mem (Set.mem_insert A _)).mpr ⟨B - A, fun x hx => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | hxC
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · rw [hxC]; refine ⟨-(s / r), ?_⟩
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hC_sub : C - A = (-(s / r)) • (B - A) := by
        have h1 : r • (C - A) = (-s) • (B - A) := by
          calc
            r • (C - A) = (s • (B - A) + r • (C - A)) - s • (B - A) := by module
            _ = (-s) • (B - A) := by rw [h0]; module
        calc
          C - A = r⁻¹ • (r • (C - A)) := by rw [smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
          _ = (-(s / r)) • (B - A) := by rw [h1, smul_smul]; congr 1; ring
      rw [← hC_sub, vadd_eq_add, sub_add_cancel]
  have hQ_ne_A : Q ≠ A := by
    intro hQA0
    rw [hQA0, sub_self, smul_zero] at hPA_t₀
    exact hA_ne_P (sub_eq_zero.mp hPA_t₀).symm
  have ht₀_lt : t₀ < 1 := by
    by_contra hge; push Not at hge
    have hsum_A : ∠ A Q C + ∠ A Q B = Real.pi := by
      rw [EuclideanGeometry.angle_comm A Q C, EuclideanGeometry.angle_comm A Q B, add_comm]
      exact InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (A - Q)
        hQ_sbtw.angle₁₂₃_eq_pi
    have hle_sum : ∠ A P C + ∠ A P B ≤ ∠ A Q C + ∠ A Q B := by
      rcases eq_or_lt_of_le hge with ht1 | ht1
      · have hPQ : P = Q := sub_left_inj.mp (by rw [hPA_t₀, ← ht1, one_smul])
        rw [hPQ]
      · linarith [angle_le_of_smul hQ_ne_A ht1 hPA_t₀ (C := C),
          angle_le_of_smul hQ_ne_A ht1 hPA_t₀ (C := B)]
    linarith
  have hAPQ : Sbtw ℝ A P Q := by
    rw [sbtw_iff_mem_image_Ioo_and_ne]
    refine ⟨⟨t₀, ⟨ht₀_pos, ht₀_lt⟩, ?_⟩, hQ_ne_A.symm⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← hPA_t₀]; abel
  have hang_sum_2pi : ∠ A P C + ∠ A P B + ∠ B P C = 2 * Real.pi := by
    have hQPC : ∠ Q P C = Real.pi - ∠ A P C := by
      have hsum := InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (C - P)
        hAPQ.angle₁₂₃_eq_pi
      rw [vsub_eq_sub, vsub_eq_sub] at hsum
      change ∠ A P C + ∠ Q P C = Real.pi at hsum
      linarith
    have hQPB : ∠ Q P B = Real.pi - ∠ A P B := by
      have hsum := InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (B - P)
        hAPQ.angle₁₂₃_eq_pi
      rw [vsub_eq_sub, vsub_eq_sub] at hsum
      change ∠ A P B + ∠ Q P B = Real.pi at hsum
      linarith
    have hBPC : ∠ B P Q + ∠ Q P C = ∠ B P C := EuclideanGeometry.angle_add_angle_eq_of_sbtw hQ_sbtw
    rw [EuclideanGeometry.angle_comm B P Q] at hBPC
    linarith
  exact ⟨ht₀_eq ▸ ht₀_lt, hang_sum_2pi⟩

/-- **USAMO 2021, Problem 1** (proposed by Ankan Bhattacharya; Bela Bajnok, *Report on the 50th
Annual USA Mathematical Olympiad*, `arXiv:2406.09518` v1):
If rectangles `BCC₁B₂`, `CAA₁C₂`, and `ABB₁A₂` are erected outside an acute triangle `ABC` and
`∠ BC₁C + ∠ CA₁A + ∠ AB₁B = π`, then the lines `B₁C₂`, `C₁A₂`, and `A₁B₂` are concurrent at the
common intersection point of the circumcircles of the three rectangles. -/
theorem usamo2021_problem1 {A B C C₁ B₂ A₁ C₂ B₁ A₂ : Plane}
    (hABC : IsAcuteTriangle A B C)
    (hA : IsOutwardRectangle B C C₁ B₂ A)
    (hB : IsOutwardRectangle C A A₁ C₂ B)
    (hC : IsOutwardRectangle A B B₁ A₂ C)
    (hang : ∠ B C₁ C + ∠ C A₁ A + ∠ A B₁ B = Real.pi) :
    ∃ P : Plane,
      P ∈ rectCircumcircle B C C₁ B₂ ∧
      P ∈ rectCircumcircle C A A₁ C₂ ∧
      P ∈ rectCircumcircle A B B₁ A₂ ∧
      P ∈ line[ℝ, B₁, C₂] ∧
      P ∈ line[ℝ, C₁, A₂] ∧
      P ∈ line[ℝ, A₁, B₂] := by
  have hsum_BC : Real.pi / 2 < ∠ C A₁ A + ∠ A B₁ B := by linarith [hA.angle_diag_lt_pi_div_two]
  obtain ⟨hB₁_ne_C₂, hside_B⟩ := acute_outward_side_and_ne hABC hC hB hsum_BC
  have hsum_CB : Real.pi / 2 < ∠ B A₂ A + ∠ A C₂ C := by
    rw [← hC.angle_diag_symm, ← hB.angle_diag_symm]; linarith
  obtain ⟨_, hside_C'⟩ := acute_outward_side_and_ne hABC.symm_BC hB.symm_base hC.symm_base hsum_CB
  obtain ⟨P, hP_eq⟩ : ∃ P, P = altitudeFoot A B₁ C₂ := ⟨_, rfl⟩
  have hside_B' : inner ℝ (C₂ - C) (P - C) < 0 := hP_eq ▸ hside_B
  have hside_C : inner ℝ (A₂ - A) (P - A) < 0 := by
    have h1 : inner ℝ (B₁ - B) (P - B) < 0 := by rw [hP_eq, altitudeFoot_symm]; exact hside_C'
    have hPB : P - B = (P - A) - (B - A) := by abel
    rw [hC.1.symm, hPB, inner_sub_right, hC.2.1, sub_zero] at h1; exact h1
  have hP_line1 : P ∈ line[ℝ, B₁, C₂] := hP_eq ▸ altitudeFoot_mem_line A B₁ C₂
  have horth_PB₁ : inner ℝ (P - A) (P - B₁) = 0 :=
    hP_eq ▸ inner_altitudeFoot_sub_left A hB₁_ne_C₂
  have horth_PC₂ : inner ℝ (P - A) (P - C₂) = 0 :=
    hP_eq ▸ inner_altitudeFoot_sub_right A hB₁_ne_C₂
  have hP_ωB : P ∈ rectCircumcircle C A A₁ C₂ := (hB.mem_rectCircumcircle_iff_diag₂ P).mpr horth_PC₂
  have hP_ωC : P ∈ rectCircumcircle A B B₁ A₂ := (hC.mem_rectCircumcircle_iff P).mpr horth_PB₁
  have horth_PC_PA₁ : inner ℝ (P - C) (P - A₁) = 0 := (hB.inner_diag_iff P).mpr horth_PC₂
  have horth_PB_PA₂ : inner ℝ (P - B) (P - A₂) = 0 := (hC.inner_diag_iff P).mp horth_PB₁
  have hang_APC : ∠ A P C + ∠ C A₁ A = Real.pi := by
    rw [EuclideanGeometry.angle_comm A P C]; exact hB.angle_add_angle_eq_pi horth_PC_PA₁ hside_B'
  have hang_APB : ∠ A P B + ∠ A B₁ B = Real.pi :=
    hC.angle_add_angle_eq_pi horth_PB₁ hside_C
  have hdet_u_ne : det2 (B - A) (C - A) ≠ 0 := by
    intro hdet0; apply hABC.1
    have hu₁_ne : B - A ≠ 0 := sub_ne_zero.mpr hABC.ne_AB.symm
    have hu₁_coord : (B - A) 0 ≠ 0 ∨ (B - A) 1 ≠ 0 := by
      by_contra h; push Not at h; apply hu₁_ne; ext i; fin_cases i <;> simp [h.1, h.2]
    have hdet_coord : (B - A) 0 * (C - A) 1 - (B - A) 1 * (C - A) 0 = 0 := hdet0
    have hcol : ∃ t : ℝ, C - A = t • (B - A) := by
      rcases hu₁_coord with h0 | h1
      · refine ⟨(C - A) 0 / (B - A) 0, ?_⟩; ext i; fin_cases i
        · change (C - A) 0 = ((C - A) 0 / (B - A) 0) * (B - A) 0; field_simp
        · change (C - A) 1 = ((C - A) 0 / (B - A) 0) * (B - A) 1
          field_simp; linear_combination hdet_coord
      · refine ⟨(C - A) 1 / (B - A) 1, ?_⟩; ext i; fin_cases i
        · change (C - A) 0 = ((C - A) 1 / (B - A) 1) * (B - A) 0
          field_simp; linear_combination -hdet_coord
        · change (C - A) 1 = ((C - A) 1 / (B - A) 1) * (B - A) 1; field_simp
    rcases hcol with ⟨t, ht⟩
    refine (collinear_iff_of_mem (Set.mem_insert A _)).mpr ⟨B - A, fun x hx => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | hxC
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · rw [hxC]; exact ⟨t, by rw [← ht, vadd_eq_add, sub_add_cancel]⟩
  obtain ⟨s, hs_eq⟩ : ∃ s, s = det2 (P - A) (C - A) / det2 (B - A) (C - A) := ⟨_, rfl⟩
  obtain ⟨r, hr_eq⟩ : ∃ r, r = det2 (B - A) (P - A) / det2 (B - A) (C - A) := ⟨_, rfl⟩
  have hPA_sr : P - A = s • (B - A) + r • (C - A) := by
    rw [hs_eq, hr_eq]; ext i; fin_cases i
    · change (P - A) 0 = (det2 (P - A) (C - A) / det2 (B - A) (C - A)) * (B - A) 0 +
        (det2 (B - A) (P - A) / det2 (B - A) (C - A)) * (C - A) 0
      field_simp; simp only [det2]; ring
    · change (P - A) 1 = (det2 (P - A) (C - A) / det2 (B - A) (C - A)) * (B - A) 1 +
        (det2 (B - A) (P - A) / det2 (B - A) (C - A)) * (C - A) 1
      field_simp; simp only [det2]; ring
  have hs_pos : 0 < s := by
    have horth_CA : inner ℝ (C₂ - C) (C - A) = 0 := by
      have : C - A = -(A - C) := by abel
      rw [this, inner_neg_right, hB.2.1, neg_zero]
    have hBA_BC : inner ℝ (C₂ - C) (B - A) = inner ℝ (C₂ - C) (B - C) := by
      have : B - A = (B - C) + (C - A) := by abel
      rw [this, inner_add_right, horth_CA, add_zero]
    have hid : inner ℝ (C₂ - C) (P - A) = s * inner ℝ (C₂ - C) (B - C) := by
      rw [hPA_sr, inner_add_right, inner_smul_right, inner_smul_right, horth_CA, mul_zero,
        add_zero, hBA_BC]
    have hPA_neg : inner ℝ (C₂ - C) (P - A) < 0 := by
      have : P - C = (P - A) - (C - A) := by abel
      rw [this, inner_sub_right, horth_CA, sub_zero] at hside_B'; exact hside_B'
    rw [hid] at hPA_neg; exact pos_of_mul_neg_left hPA_neg (le_of_lt hB.2.2.2.2)
  have hr_pos : 0 < r := by
    have hid : inner ℝ (A₂ - A) (P - A) = r * inner ℝ (A₂ - A) (C - A) := by
      rw [hPA_sr, inner_add_right, inner_smul_right, inner_smul_right, hC.2.1, mul_zero, zero_add]
    rw [hid] at hside_C; exact pos_of_mul_neg_left hside_C (le_of_lt hC.2.2.2.2)
  have hBC₁C_pos : 0 < ∠ B C₁ C := by
    by_contra h0
    have heq0 : ∠ B C₁ C = 0 := le_antisymm (not_lt.mp h0) (EuclideanGeometry.angle_nonneg B C₁ C)
    have hcos0 : Real.cos (∠ B C₁ C) = 1 := by rw [heq0, Real.cos_zero]
    rw [hA.cos_angle_diag] at hcos0
    have hb_pos : 0 < ‖C - B‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hA.2.2.2.1)
    have hs_pos' : 0 < Real.sqrt (‖C - B‖ ^ 2 + ‖B₂ - B‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq := congr_arg (· ^ 2) ((div_eq_one_iff_eq (ne_of_gt hs_pos')).mp hcos0)
    rw [Real.sq_sqrt (by positivity)] at hsq; nlinarith
  have hang_gt : Real.pi < ∠ A P C + ∠ A P B := by linarith
  obtain ⟨hsr_lt, hang_sum_2pi⟩ := acute_interior_angle_sum hABC hs_pos hr_pos hPA_sr hang_gt
  have hPB_decomp : P - B = (1 - (s + r)) • (A - B) + r • (C - B) := by
    calc
      P - B = (P - A) - (B - A) := by abel
      _ = (s • (B - A) + r • (C - A)) - (B - A) := by rw [hPA_sr]
      _ = (1 - (s + r)) • (A - B) + r • (C - B) := by module
  have hside_A : inner ℝ (B₂ - B) (P - B) < 0 := by
    rw [hPB_decomp, inner_add_right, inner_smul_right, inner_smul_right, hA.2.1, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg (by linarith) hA.2.2.2.2
  have hang_BPC : ∠ B P C + ∠ B C₁ C = Real.pi := by linarith
  have horth_PB_PC₁ : inner ℝ (P - B) (P - C₁) = 0 :=
    hA.inner_diag_eq_zero_of_angle_add_eq_pi hside_A hang_BPC
  have hP_ωA : P ∈ rectCircumcircle B C C₁ B₂ := (hA.mem_rectCircumcircle_iff P).mpr horth_PB_PC₁
  have horth_PC_PB₂ : inner ℝ (P - C) (P - B₂) = 0 := (hA.inner_diag_iff P).mp horth_PB_PC₁
  have hP_ne_B : P ≠ B := by
    intro hPB0
    have : 1 - (s + r) = 0 := by
      have h1 : inner ℝ (B₂ - B) (P - B) = (1 - (s + r)) * inner ℝ (B₂ - B) (A - B) := by
        rw [hPB_decomp, inner_add_right, inner_smul_right, inner_smul_right, hA.2.1, mul_zero,
          add_zero]
      rw [hPB0, sub_self, inner_zero_right] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_right (ne_of_lt hA.2.2.2.2)
    linarith
  have hP_ne_C : P ≠ C := by
    intro hPC0
    have : s = 0 := by
      have hPC_decomp : P - C = s • (B - C) + (1 - (s + r)) • (A - C) := by
        calc
          P - C = (P - A) - (C - A) := by abel
          _ = (s • (B - A) + r • (C - A)) - (C - A) := by rw [hPA_sr]
          _ = s • (B - C) + (1 - (s + r)) • (A - C) := by module
      have h1 : inner ℝ (C₂ - C) (P - C) = s * inner ℝ (C₂ - C) (B - C) := by
        rw [hPC_decomp, inner_add_right, inner_smul_right, inner_smul_right, hB.2.1, mul_zero,
          add_zero]
      rw [hPC0, sub_self, inner_zero_right] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_right (ne_of_lt hB.2.2.2.2)
    linarith
  have hC₁_ne_A₂ : C₁ ≠ A₂ := outward_opposite_vertices_ne hABC hA hC
  have hA₁_ne_B₂ : A₁ ≠ B₂ :=
    (outward_opposite_vertices_ne hABC.symm_BC hA.symm_base hB.symm_base).symm
  have hP_line2 : P ∈ line[ℝ, C₁, A₂] :=
    mem_affineSpan_pair_of_inner_eq_zero hP_ne_B hC₁_ne_A₂ horth_PB_PC₁ horth_PB_PA₂
  have hP_line3 : P ∈ line[ℝ, A₁, B₂] :=
    mem_affineSpan_pair_of_inner_eq_zero hP_ne_C hA₁_ne_B₂ horth_PC_PA₁ horth_PC_PB₂
  exact ⟨P, hP_ωA, hP_ωB, hP_ωC, hP_line1, hP_line2, hP_line3⟩

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity of `usamo2021_problem1`: an equilateral triangle with outward rectangles of
aspect ratio `√3 : 1` satisfies all hypotheses of Problem 1. -/
theorem usamo2021_problem1_nonvacuous :
    ∃ A B C C₁ B₂ A₁ C₂ B₁ A₂ : Plane,
      IsAcuteTriangle A B C ∧
      IsOutwardRectangle B C C₁ B₂ A ∧
      IsOutwardRectangle C A A₁ C₂ B ∧
      IsOutwardRectangle A B B₁ A₂ C ∧
      ∠ B C₁ C + ∠ C A₁ A + ∠ A B₁ B = Real.pi := by
  set s := Real.sqrt 3
  have hs_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  set A : Plane := !₂[0, s]; set B : Plane := !₂[-1, 0]; set C : Plane := !₂[1, 0]
  set C₁ : Plane := !₂[1, -2 / s]; set B₂ : Plane := !₂[-1, -2 / s]
  set A₁ : Plane := !₂[1, s + 1 / s]; set C₂ : Plane := !₂[2, 1 / s]
  set B₁ : Plane := !₂[-2, 1 / s]; set A₂ : Plane := !₂[-1, s + 1 / s]
  have hABC : IsAcuteTriangle A B C := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hcol
      rw [collinear_iff_of_mem (Set.mem_insert A _)] at hcol
      rcases hcol with ⟨v, hv⟩
      rcases hv B (by simp) with ⟨tB, htB⟩; rcases hv C (by simp) with ⟨tC, htC⟩
      have hB0 : -1 = tB * v 0 := by simpa [A, B] using congr_arg (fun z : Plane => z 0) htB
      have hB1 : -s = tB * v 1 := by
        have h := congr_arg (fun z : Plane => z 1) htB; simp [A, B] at h; linarith
      have hC0 : 1 = tC * v 0 := by simpa [A, C] using congr_arg (fun z : Plane => z 0) htC
      have hC1 : -s = tC * v 1 := by
        have h := congr_arg (fun z : Plane => z 1) htC; simp [A, C] at h; linarith
      have hv0 : v 0 = 0 := by
        have hsum : (tB + tC) * v 0 = 0 := by linarith
        have hdiff : (tB - tC) * v 1 = 0 := by linarith
        rcases mul_eq_zero.mp hsum with hBC | hv0
        · have ht_eq : tB = -tC := by linarith
          rw [ht_eq] at hdiff
          have hzero : tC * v 1 = 0 := by linarith
          rw [hzero] at hC1; exact False.elim (hs_ne (by linarith))
        · exact hv0
      rw [hv0, mul_zero] at hB0; norm_num at hB0
    · simp only [plane_inner_eq, A, B, C, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.sub_apply]; nlinarith
    · simp only [plane_inner_eq, A, B, C, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.sub_apply]; norm_num
    · simp only [plane_inner_eq, A, B, C, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.sub_apply]; norm_num
  have hA : IsOutwardRectangle B C C₁ B₂ A := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [B, C, C₁, B₂]
    · simp only [plane_inner_eq, B, C, B₂, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.sub_apply]; ring
    · intro h; have h1 := congr_arg (fun z : Plane => z 1) h
      simp only [B₂, B, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      exact div_ne_zero (by norm_num) hs_ne h1
    · intro h; have h0 := congr_arg (fun z : Plane => z 0) h; simp [C, B] at h0; norm_num at h0
    · simp only [plane_inner_eq, A, B, B₂, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.sub_apply]
      have hinv : s⁻¹ * s = 1 := inv_mul_cancel₀ hs_ne
      have : (-1 - -1) * (0 - -1) + (-2 / s - 0) * (s - 0) = -2 * (s⁻¹ * s) := by ring
      linarith
  have hB : IsOutwardRectangle C A A₁ C₂ B := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [C, A, A₁, C₂]; ring
    · simp only [plane_inner_eq, C, A, C₂, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.sub_apply]; field_simp; ring
    · intro h; have h0 := congr_arg (fun z : Plane => z 0) h; simp [C₂, C] at h0
    · intro h; have h0 := congr_arg (fun z : Plane => z 0) h; simp [A, C] at h0
    · simp only [plane_inner_eq, B, C, C₂, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.sub_apply]; norm_num
  have hC : IsOutwardRectangle A B B₁ A₂ C := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [A, B, B₁, A₂]; ring
    · simp only [plane_inner_eq, A, B, A₂, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.sub_apply]; field_simp; ring
    · intro h; have h0 := congr_arg (fun z : Plane => z 0) h; simp [A₂, A] at h0
    · intro h; have h0 := congr_arg (fun z : Plane => z 0) h; simp [B, A] at h0
    · simp only [plane_inner_eq, C, A, A₂, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.sub_apply]
      have hinv : s⁻¹ * s = 1 := inv_mul_cancel₀ hs_ne
      have : (-1 - 0) * (1 - 0) + (s + 1 / s - s) * (0 - s) = -1 - s⁻¹ * s := by ring
      linarith
  have hsqrt : Real.sqrt (4 + (2 / s) ^ 2) = 4 / s := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 / s)]
    congr 1; field_simp; norm_num at hs_sq ⊢; linarith
  have hang_of_cos : ∀ {X Y Z₁ W₂ Opp : Plane}, IsOutwardRectangle X Y Z₁ W₂ Opp →
      ‖Y - X‖ ^ 2 = 4 → ‖W₂ - X‖ ^ 2 = (2 / s) ^ 2 → ∠ X Z₁ Y = Real.pi / 3 := by
    intro X Y Z₁ W₂ Opp hR hlen1 hlen2
    apply Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [hR.cos_angle_diag, Real.cos_pi_div_three]
    have hnn1 : 0 ≤ ‖W₂ - X‖ := norm_nonneg _
    have hnn2 : 0 ≤ 2 / s := by positivity
    have hW : ‖W₂ - X‖ = 2 / s := by nlinarith
    rw [hlen1, hW, hsqrt]; field_simp; norm_num
  have hang1 : ∠ B C₁ C = Real.pi / 3 := by
    refine hang_of_cos hA ?_ ?_
    · simp only [plane_norm_sq_eq, B, C, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.sub_apply]; norm_num
    · simp only [plane_norm_sq_eq, B₂, B, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.sub_apply]; ring
  have hang2 : ∠ C A₁ A = Real.pi / 3 := by
    refine hang_of_cos hB ?_ ?_
    · simp only [plane_norm_sq_eq, A, C, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.sub_apply]; nlinarith
    · simp only [plane_norm_sq_eq, C₂, C, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.sub_apply]; field_simp; norm_num at hs_sq ⊢; linarith
  have hang3 : ∠ A B₁ B = Real.pi / 3 := by
    refine hang_of_cos hC ?_ ?_
    · simp only [plane_norm_sq_eq, A, B, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.sub_apply]; nlinarith
    · simp only [plane_norm_sq_eq, A₂, A, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.sub_apply]; field_simp; norm_num at hs_sq ⊢; linarith
  refine ⟨A, B, C, C₁, B₂, A₁, C₂, B₁, A₂, hABC, hA, hB, hC, ?_⟩
  linarith

end Papers.arxiv_2406_09518
