module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iñaki Garay, Etera R. Livine, "Geometric
   Formula for 2d Ising Zeros: Examples & Numerics", arXiv:2409.11109v4,
   https://arxiv.org/abs/2409.11109v4, DOI: https://doi.org/10.1016/j.geomphys.2024.105406.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Three-Dimensional Polyhedral Geometry and Dihedral Phases for 2d Ising Zeros

This module develops the three-dimensional Euclidean vector, triangle-normal, and dihedral-angle
geometry underlying the polyhedral formula for zeros of the two-dimensional inhomogeneous Ising
partition function in Iñaki Garay and Etera R. Livine, *Geometric Formula for 2d Ising Zeros:
Examples & Numerics* (`arXiv:2409.11109v4`).

Given oriented triangles embedded in `EuclideanSpace ℝ (Fin 3)`, we construct outward area-weighted
normal vectors via `InnerProductGeometry.cross3`, establish their cyclic and permutation
symmetries, relate their Euclidean norms to triangle areas and non-collinearity, and prove that
independent positive radial rescalings of the vertices preserve the sign of the normal's projection
onto every vertex position vector. For two adjacent triangles `(A, B, C)` and `(B, A, D)` sharing
an oriented edge `AB`, we prove that the cross product of their outward normals is collinear with
`B - A`, define the unsigned and convex-positive signed dihedral angles, and derive exact algebraic
formulas for `cos`, `sin`, `exp(i θ)`, and `exp(i θ / 2)` valid uniformly across convex and concave
folds, including the `π` dihedral angle of a degenerate triangular pancake and explicit convex and
concave right-angle benchmarks.

All results in this module hold under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2409_11109.vec3`, `Papers.arxiv_2409_11109.cross3_vec3`: coordinate constructor
  for `EuclideanSpace ℝ (Fin 3)` with linear, inner-product, norm, distance, and cross-product
  coordinate lemmas (reusing `InnerProductGeometry.cross3` and
  `InnerProductGeometry.tripleProduct3` from
  `PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix`).
* `Papers.arxiv_2409_11109.triangleNormal`: outward area-weighted normal
  `(1 / 2) • InnerProductGeometry.cross3 (B - A) (C - A)`, with `triangleNormal_vec3`,
  `norm_triangleNormal`, `triangleNormal_ne_zero_iff`, `inner_triangleNormal_smul`, and
  `inner_triangleNormal_smul_pos_iff`.
* `Papers.arxiv_2409_11109.unsignedDihedralAngle`,
  `Papers.arxiv_2409_11109.dihedralTripleProduct`,
  `Papers.arxiv_2409_11109.signedDihedralAngle`: dihedral angle and convexity-sensitive sign
  prescription with `cross3_triangleNormal_eq_smul_edge`, `cos_signedDihedralAngle`,
  `sin_signedDihedralAngle`, `exp_I_signedDihedralAngle`, `exp_I_half_signedDihedralAngle`,
  `signedDihedralAngle_pancake`, `signedDihedralAngle_convex_benchmark`, and
  `signedDihedralAngle_concave_benchmark`.

## Source correspondence

In `IsingCheck-arxiv-vf.tex` (`arXiv:2409.11109v4`):
* Section I.A (`\label{sec:orientation}`, lines 561–716) and `\label{fig:normals}`:
  `Papers.arxiv_2409_11109.vec3`, `Papers.arxiv_2409_11109.cross3_vec3`,
  `Papers.arxiv_2409_11109.triangleNormal`, `Papers.arxiv_2409_11109.triangleNormal_vec3`,
  `Papers.arxiv_2409_11109.unsignedDihedralAngle`,
  `Papers.arxiv_2409_11109.dihedralTripleProduct`,
  `Papers.arxiv_2409_11109.cross3_triangleNormal_eq_smul_edge`,
  `Papers.arxiv_2409_11109.signedDihedralAngle`,
  `Papers.arxiv_2409_11109.cos_signedDihedralAngle`,
  `Papers.arxiv_2409_11109.sin_signedDihedralAngle`,
  `Papers.arxiv_2409_11109.exp_I_signedDihedralAngle`,
  `Papers.arxiv_2409_11109.exp_I_half_signedDihedralAngle`,
  `Papers.arxiv_2409_11109.signedDihedralAngle_convex_benchmark`,
  `Papers.arxiv_2409_11109.signedDihedralAngle_concave_benchmark`.
* Section I.B (`\label{fig:Thetagraph}`, lines 731–842, triangular pancake dihedral angle `π`):
  `Papers.arxiv_2409_11109.signedDihedralAngle_pancake`.
* Section III.A (`\label{sec_nummethod}`, lines 1853–1918, radial vertex rescaling orientation
  invariance): `Papers.arxiv_2409_11109.inner_triangleNormal_smul`,
  `Papers.arxiv_2409_11109.inner_triangleNormal_smul_pos_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11109

open InnerProductGeometry
open scoped EuclideanGeometry InnerProductSpace Matrix

/-! ### 1. Three-dimensional Euclidean vectors and cross product -/

/-- Coordinate constructor for a vector `(x, y, z)` in three-dimensional Euclidean space
`EuclideanSpace ℝ (Fin 3)`. -/
def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- Definitional unfolding of `vec3` in terms of `WithLp.toLp 2`. -/
theorem vec3_def (x y z : ℝ) : vec3 x y z = WithLp.toLp 2 ![x, y, z] := by rfl

@[simp, grind =] theorem vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := by rfl

@[simp, grind =] theorem vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := by rfl

@[simp, grind =] theorem vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := by rfl

@[simp, grind =] theorem vec3_zero : vec3 0 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =] theorem vec3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ + vec3 x₂ y₂ z₂ = vec3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =] theorem vec3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂ = vec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =] theorem vec3_neg (x y z : ℝ) : -vec3 x y z = vec3 (-x) (-y) (-z) := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =]
theorem vec3_smul (r x y z : ℝ) : r • vec3 x y z = vec3 (r * x) (r * y) (r * z) := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =]
theorem inner_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪vec3 x₁ y₁ z₁, vec3 x₂ y₂ z₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

/-- The squared Euclidean norm of `vec3 x y z` equals `x ^ 2 + y ^ 2 + z ^ 2`. -/
theorem norm_sq_vec3 (x y z : ℝ) : ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [add_assoc]

/-- The Euclidean norm of `vec3 x y z` equals `√(x ^ 2 + y ^ 2 + z ^ 2)`. -/
theorem norm_vec3 (x y z : ℝ) : ‖vec3 x y z‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec3]

/-- The Euclidean distance between `vec3 x₁ y₁ z₁` and `vec3 x₂ y₂ z₂`. -/
theorem dist_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    dist (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2) := by
  rw [dist_eq_norm, vec3_sub, norm_vec3]

@[simp, grind =]
theorem vec3_inj {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} :
    vec3 x₁ y₁ z₁ = vec3 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h,
      by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h,
      by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

@[simp, grind =]
theorem vec3_eq_zero_iff {x y z : ℝ} : vec3 x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  rw [← vec3_zero, vec3_inj]

/-- Coordinate formula for `InnerProductGeometry.cross3` applied to two `vec3` vectors. -/
@[simp, grind =] theorem cross3_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    InnerProductGeometry.cross3 (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) =
      vec3 (y₁ * z₂ - z₁ * y₂) (z₁ * x₂ - x₁ * z₂) (x₁ * y₂ - y₁ * x₂) := by
  ext i
  fin_cases i <;> simp [InnerProductGeometry.cross3_def, vec3_def, cross_apply]

/-! ### 2. Outward area-weighted triangle normal and radial rescaling invariance -/

/-- Outward area-weighted normal vector `(1 / 2) • ((B - A) × (C - A))` of an oriented triangle
with ordered vertices `A, B, C` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def triangleNormal (A B C : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • InnerProductGeometry.cross3 (B - A) (C - A)

/-- Definitional unfolding of `triangleNormal`. -/
theorem triangleNormal_def (A B C : EuclideanSpace ℝ (Fin 3)) :
    triangleNormal A B C = (1 / 2 : ℝ) • InnerProductGeometry.cross3 (B - A) (C - A) := by rfl

/-- Coordinate formula for `triangleNormal` applied to three `vec3` vertices. -/
@[simp, grind =]
theorem triangleNormal_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : ℝ) :
    triangleNormal (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) (vec3 x₃ y₃ z₃) =
      vec3 ((1 / 2) * ((y₂ - y₁) * (z₃ - z₁) - (z₂ - z₁) * (y₃ - y₁)))
        ((1 / 2) * ((z₂ - z₁) * (x₃ - x₁) - (x₂ - x₁) * (z₃ - z₁)))
        ((1 / 2) * ((x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁))) := by
  rw [triangleNormal_def, vec3_sub, vec3_sub, cross3_vec3, vec3_smul]

@[simp, grind =] theorem triangleNormal_self_AB (A C : EuclideanSpace ℝ (Fin 3)) :
    triangleNormal A A C = 0 := by simp [triangleNormal_def]

@[simp, grind =] theorem triangleNormal_self_AC (A B : EuclideanSpace ℝ (Fin 3)) :
    triangleNormal A B A = 0 := by simp [triangleNormal_def]

@[simp, grind =] theorem triangleNormal_self_BC (A B : EuclideanSpace ℝ (Fin 3)) :
    triangleNormal A B B = 0 := by simp [triangleNormal_def]

/-- Expression of `triangleNormal A B C` using edges rooted at `B`:
`(1 / 2) • ((C - B) × (A - B))`. -/
theorem triangleNormal_eq_cyclic_B (A B C : EuclideanSpace ℝ (Fin 3)) :
    triangleNormal A B C = (1 / 2 : ℝ) • cross3 (C - B) (A - B) := by
  have hCB : C - B = (C - A) - (B - A) := by abel
  have hAB : A - B = -(B - A) := by abel
  rw [hCB, hAB, cross3_sub_left, cross3_neg_right, cross3_neg_right, cross3_self, neg_zero,
    sub_zero, ← cross3_anticomm (B - A) (C - A), triangleNormal_def]

/-- Expression of `triangleNormal A B C` using edges rooted at `C`:
`(1 / 2) • ((A - C) × (B - C))`. -/
theorem triangleNormal_eq_cyclic_C (A B C : EuclideanSpace ℝ (Fin 3)) :
    triangleNormal A B C = (1 / 2 : ℝ) • cross3 (A - C) (B - C) := by
  have hAC : A - C = -(C - A) := by abel
  have hBC : B - C = (B - A) - (C - A) := by abel
  rw [hAC, hBC, cross3_sub_right, cross3_neg_left, cross3_neg_left, cross3_self, neg_zero,
    sub_zero, ← cross3_anticomm (B - A) (C - A), triangleNormal_def]

/-- Cyclic vertex permutation `(A, B, C) ↦ (B, C, A)` preserves `triangleNormal`. -/
theorem triangleNormal_perm_BCA (A B C : EuclideanSpace ℝ (Fin 3)) :
    triangleNormal B C A = triangleNormal A B C :=
  (triangleNormal_eq_cyclic_B A B C).symm

/-- Cyclic vertex permutation `(A, B, C) ↦ (C, A, B)` preserves `triangleNormal`. -/
theorem triangleNormal_perm_CAB (A B C : EuclideanSpace ℝ (Fin 3)) :
    triangleNormal C A B = triangleNormal A B C :=
  (triangleNormal_eq_cyclic_C A B C).symm

/-- Swapping the first two vertices reverses the orientation of `triangleNormal`. -/
theorem triangleNormal_swap_AB (A B C : EuclideanSpace ℝ (Fin 3)) :
    triangleNormal B A C = -triangleNormal A B C := by
  rw [triangleNormal_eq_cyclic_B B A C, cross3_anticomm (C - A) (B - A), smul_neg,
    triangleNormal_def]

/-- Swapping the last two vertices reverses the orientation of `triangleNormal`. -/
theorem triangleNormal_swap_BC (A B C : EuclideanSpace ℝ (Fin 3)) :
    triangleNormal A C B = -triangleNormal A B C := by
  rw [triangleNormal_def A C B, cross3_anticomm (C - A) (B - A), smul_neg, triangleNormal_def]

/-- Swapping the first and third vertices reverses the orientation of `triangleNormal`. -/
theorem triangleNormal_swap_AC (A B C : EuclideanSpace ℝ (Fin 3)) :
    triangleNormal C B A = -triangleNormal A B C := by
  rw [triangleNormal_perm_CAB B A C, triangleNormal_swap_AB]

/-- Outward normal of the neighboring triangle `(B, A, D)` expressed at vertex `B`. -/
theorem triangleNormal_neighbor_BA_BD (A B D : EuclideanSpace ℝ (Fin 3)) :
    triangleNormal B A D = (1 / 2 : ℝ) • cross3 (A - B) (D - B) := by rfl

/-- Outward normal of the neighboring triangle `(B, A, D)` expressed at vertex `A`. -/
theorem triangleNormal_neighbor_AD_AB (A B D : EuclideanSpace ℝ (Fin 3)) :
    triangleNormal B A D = (1 / 2 : ℝ) • cross3 (D - A) (B - A) :=
  triangleNormal_eq_cyclic_B B A D

/-- Outward normal of the neighboring triangle `(B, A, D)` expressed at vertex `D`. -/
theorem triangleNormal_neighbor_DB_DA (A B D : EuclideanSpace ℝ (Fin 3)) :
    triangleNormal B A D = (1 / 2 : ℝ) • cross3 (B - D) (A - D) :=
  triangleNormal_eq_cyclic_C B A D

/-- The norm of `triangleNormal A B C` equals the Euclidean area
`(1 / 2) * dist A B * dist A C * sin (∠ B A C)` of triangle `ABC`. -/
theorem norm_triangleNormal (A B C : EuclideanSpace ℝ (Fin 3)) :
    ‖triangleNormal A B C‖ = (1 / 2 : ℝ) * dist A B * dist A C * Real.sin (∠ B A C) := by
  rw [triangleNormal_def, norm_smul, Real.norm_of_nonneg (by norm_num),
    InnerProductGeometry.cross3_def, InnerProductGeometry.norm_ofLp_crossProduct,
    ← dist_eq_norm, ← dist_eq_norm, dist_comm B A, dist_comm C A]
  change (1 / 2 : ℝ) * (dist A B * dist A C * Real.sin (∠ B A C)) = _
  ring

/-- The outward normal `triangleNormal A B C` vanishes if and only if `A`, `B`, `C` are
collinear. -/
theorem triangleNormal_eq_zero_iff {A B C : EuclideanSpace ℝ (Fin 3)} :
    triangleNormal A B C = 0 ↔ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [← norm_eq_zero, norm_triangleNormal, Set.insert_comm A B {C},
    EuclideanGeometry.collinear_iff_eq_or_eq_or_sin_eq_zero]
  simp only [mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, dist_eq_zero,
    eq_comm (a := A)]
  tauto

/-- The outward normal `triangleNormal A B C` is nonzero if and only if `A`, `B`, `C` are not
collinear. -/
theorem triangleNormal_ne_zero_iff {A B C : EuclideanSpace ℝ (Fin 3)} :
    triangleNormal A B C ≠ 0 ↔ ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3))) :=
  triangleNormal_eq_zero_iff.not

/-- The inner product of `triangleNormal A B C` with vertex `A` equals half the scalar triple
product `(1 / 2) * ⟪cross3 B C, A⟫_ℝ`. -/
theorem inner_triangleNormal_vertex_eq_half_triple (A B C : EuclideanSpace ℝ (Fin 3)) :
    ⟪triangleNormal A B C, A⟫_ℝ = (1 / 2 : ℝ) * ⟪cross3 B C, A⟫_ℝ := by
  rw [triangleNormal_def, real_inner_smul_left]
  congr 1
  rw [cross3_sub_left, cross3_sub_right, cross3_sub_right, cross3_self, sub_zero,
    inner_sub_left, inner_sub_left]
  simp

/-- The projection of `triangleNormal A B C` onto `B` equals its projection onto `A`. -/
theorem inner_triangleNormal_vertex_B (A B C : EuclideanSpace ℝ (Fin 3)) :
    ⟪triangleNormal A B C, B⟫_ℝ = ⟪triangleNormal A B C, A⟫_ℝ := by
  rw [← sub_eq_zero, ← inner_sub_right, triangleNormal_def, real_inner_smul_left,
    InnerProductGeometry.inner_cross3_left_self, mul_zero]

/-- The projection of `triangleNormal A B C` onto `C` equals its projection onto `A`. -/
theorem inner_triangleNormal_vertex_C (A B C : EuclideanSpace ℝ (Fin 3)) :
    ⟪triangleNormal A B C, C⟫_ℝ = ⟪triangleNormal A B C, A⟫_ℝ := by
  rw [← sub_eq_zero, ← inner_sub_right, triangleNormal_def, real_inner_smul_left,
    InnerProductGeometry.inner_cross3_right_self, mul_zero]

/-- Under independent radial rescalings `(A, B, C) ↦ (rA • A, rB • B, rC • C)`, the inner product
`⟪triangleNormal (rA • A) (rB • B) (rC • C), rA • A⟫_ℝ` scales by `rA * rB * rC`. -/
theorem inner_triangleNormal_smul (rA rB rC : ℝ) (A B C : EuclideanSpace ℝ (Fin 3)) :
    ⟪triangleNormal (rA • A) (rB • B) (rC • C), rA • A⟫_ℝ =
      (rA * rB * rC) * ⟪triangleNormal A B C, A⟫_ℝ := by
  rw [inner_triangleNormal_vertex_eq_half_triple, inner_triangleNormal_vertex_eq_half_triple,
    cross3_smul_left, cross3_smul_right, smul_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Independent strictly positive radial rescalings `(rA • A, rB • B, rC • C)` preserve the
outward orientation condition `0 < ⟪triangleNormal A B C, A⟫_ℝ`. -/
theorem inner_triangleNormal_smul_pos_iff {rA rB rC : ℝ} (hrA : 0 < rA) (hrB : 0 < rB)
    (hrC : 0 < rC) (A B C : EuclideanSpace ℝ (Fin 3)) :
    0 < ⟪triangleNormal (rA • A) (rB • B) (rC • C), rA • A⟫_ℝ ↔
      0 < ⟪triangleNormal A B C, A⟫_ℝ := by
  rw [inner_triangleNormal_smul]
  exact mul_pos_iff_of_pos_left (mul_pos (mul_pos hrA hrB) hrC)

/-! ### 3. Dihedral angles, shared-edge collinearity, and convex/concave complex phases -/

/-- Unsigned dihedral angle `θ_{AB} ∈ [0, π]` between the outward normals of two triangles
`(A, B, C)` and `(B, A, D)` sharing the oriented edge `AB`. -/
noncomputable def unsignedDihedralAngle (A B C D : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  InnerProductGeometry.angle (triangleNormal A B C) (triangleNormal B A D)

/-- Definitional unfolding of `unsignedDihedralAngle`. -/
theorem unsignedDihedralAngle_def (A B C D : EuclideanSpace ℝ (Fin 3)) :
    unsignedDihedralAngle A B C D =
      InnerProductGeometry.angle (triangleNormal A B C) (triangleNormal B A D) := by rfl

/-- The unsigned dihedral angle is always nonnegative. -/
theorem unsignedDihedralAngle_nonneg (A B C D : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ unsignedDihedralAngle A B C D := by
  rw [unsignedDihedralAngle_def]
  exact InnerProductGeometry.angle_nonneg _ _

/-- The unsigned dihedral angle is at most `π`. -/
theorem unsignedDihedralAngle_le_pi (A B C D : EuclideanSpace ℝ (Fin 3)) :
    unsignedDihedralAngle A B C D ≤ Real.pi := by
  rw [unsignedDihedralAngle_def]
  exact InnerProductGeometry.angle_le_pi _ _

/-- Reversing the shared edge `(A, B, C, D) ↦ (B, A, D, C)` preserves `unsignedDihedralAngle`. -/
theorem unsignedDihedralAngle_swap (A B C D : EuclideanSpace ℝ (Fin 3)) :
    unsignedDihedralAngle B A D C = unsignedDihedralAngle A B C D := by
  rw [unsignedDihedralAngle_def, unsignedDihedralAngle_def]
  exact InnerProductGeometry.angle_comm _ _

/-- The inner product of the two outward triangle normals equals the product of their norms
(triangle areas) times `cos (unsignedDihedralAngle A B C D)`. -/
theorem inner_triangleNormal_eq_mul_cos_unsignedDihedralAngle
    (A B C D : EuclideanSpace ℝ (Fin 3)) :
    ⟪triangleNormal A B C, triangleNormal B A D⟫_ℝ =
      ‖triangleNormal A B C‖ * ‖triangleNormal B A D‖ *
        Real.cos (unsignedDihedralAngle A B C D) := by
  rw [unsignedDihedralAngle_def, mul_comm, InnerProductGeometry.cos_angle_mul_norm_mul_norm]

/-- Cosine of `unsignedDihedralAngle A B C D` as the normalized inner product of the two outward
triangle normals. -/
theorem cos_unsignedDihedralAngle (A B C D : EuclideanSpace ℝ (Fin 3)) :
    Real.cos (unsignedDihedralAngle A B C D) =
      ⟪triangleNormal A B C, triangleNormal B A D⟫_ℝ /
        (‖triangleNormal A B C‖ * ‖triangleNormal B A D‖) := by
  rw [unsignedDihedralAngle_def]
  exact InnerProductGeometry.cos_angle _ _

/-- Scalar triple product `⟪N_{ABC} × N_{BAD}, B - A⟫_ℝ` detecting whether the fold along the
shared edge `AB` is convex (`> 0`) or concave (`< 0`). -/
noncomputable def dihedralTripleProduct (A B C D : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪cross3 (triangleNormal A B C) (triangleNormal B A D), B - A⟫_ℝ

/-- Definitional unfolding of `dihedralTripleProduct`. -/
theorem dihedralTripleProduct_def (A B C D : EuclideanSpace ℝ (Fin 3)) :
    dihedralTripleProduct A B C D =
      ⟪cross3 (triangleNormal A B C) (triangleNormal B A D), B - A⟫_ℝ := by rfl

/-- The cross product `triangleNormal A B C × triangleNormal B A D` is automatically collinear
with the shared edge vector `B - A`. -/
theorem cross3_triangleNormal_eq_smul_edge (A B C D : EuclideanSpace ℝ (Fin 3)) :
    cross3 (triangleNormal A B C) (triangleNormal B A D) =
      ((1 / 4 : ℝ) * ⟪cross3 (D - A) (C - A), B - A⟫_ℝ) • (B - A) := by
  rw [triangleNormal_def A B C, triangleNormal_neighbor_AD_AB A B D,
    cross3_anticomm (B - A) (C - A), smul_neg, cross3_neg_left, cross3_smul_left,
    cross3_smul_right, cross3_cross3_left, inner_cross3_self, zero_smul, sub_zero,
    smul_smul, ← neg_smul, smul_smul]
  congr 1
  have hperm : ⟪C - A, cross3 (D - A) (B - A)⟫_ℝ = -⟪cross3 (D - A) (C - A), B - A⟫_ℝ := by
    rw [← tripleProduct3_def, tripleProduct3_swap_outer, tripleProduct3_def, real_inner_comm]
  rw [hperm]
  ring

/-- Explicit formula for `dihedralTripleProduct A B C D` in terms of `‖B - A‖ ^ 2` and the vertex
triple product `⟪(D - A) × (C - A), B - A⟫_ℝ`. -/
theorem dihedralTripleProduct_eq_quarter_norm_sq_mul (A B C D : EuclideanSpace ℝ (Fin 3)) :
    dihedralTripleProduct A B C D =
      (1 / 4 : ℝ) * ‖B - A‖ ^ 2 * ⟪cross3 (D - A) (C - A), B - A⟫_ℝ := by
  rw [dihedralTripleProduct_def, cross3_triangleNormal_eq_smul_edge, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  ring

/-- Because `N_{ABC} × N_{BAD}` is collinear with `B - A`, the absolute value of
`dihedralTripleProduct A B C D` equals `‖N_{ABC} × N_{BAD}‖ * ‖B - A‖`. -/
theorem abs_dihedralTripleProduct_eq_norm_cross3_mul (A B C D : EuclideanSpace ℝ (Fin 3)) :
    |dihedralTripleProduct A B C D| =
      ‖cross3 (triangleNormal A B C) (triangleNormal B A D)‖ * ‖B - A‖ := by
  rw [dihedralTripleProduct_def, cross3_triangleNormal_eq_smul_edge, real_inner_smul_left,
    real_inner_self_eq_norm_sq, abs_mul, abs_of_nonneg (sq_nonneg ‖B - A‖), norm_smul,
    Real.norm_eq_abs, sq, mul_assoc]

/-- Reversing the shared edge `(A, B, C, D) ↦ (B, A, D, C)` preserves `dihedralTripleProduct`. -/
theorem dihedralTripleProduct_swap (A B C D : EuclideanSpace ℝ (Fin 3)) :
    dihedralTripleProduct B A D C = dihedralTripleProduct A B C D := by
  have hAB : A - B = -(B - A) := by abel
  rw [dihedralTripleProduct_def, cross3_anticomm (triangleNormal B A D), hAB, inner_neg_left,
    inner_neg_right, neg_neg, dihedralTripleProduct_def]

/-- Signed dihedral angle across the shared edge `AB`, equal to `+unsignedDihedralAngle` on
convex/flat configurations (`0 ≤ dihedralTripleProduct`) and `-unsignedDihedralAngle` on strictly
concave configurations (`dihedralTripleProduct < 0`). -/
noncomputable def signedDihedralAngle (A B C D : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if 0 ≤ dihedralTripleProduct A B C D then unsignedDihedralAngle A B C D
  else -unsignedDihedralAngle A B C D

/-- Definitional unfolding of `signedDihedralAngle`. -/
theorem signedDihedralAngle_def (A B C D : EuclideanSpace ℝ (Fin 3)) :
    signedDihedralAngle A B C D =
      if 0 ≤ dihedralTripleProduct A B C D then unsignedDihedralAngle A B C D
      else -unsignedDihedralAngle A B C D := by rfl

/-- On convex or coplanar folds (`0 ≤ dihedralTripleProduct`), `signedDihedralAngle` agrees with
`unsignedDihedralAngle`. -/
theorem signedDihedralAngle_of_nonneg {A B C D : EuclideanSpace ℝ (Fin 3)}
    (h : 0 ≤ dihedralTripleProduct A B C D) :
    signedDihedralAngle A B C D = unsignedDihedralAngle A B C D := by
  simp [signedDihedralAngle_def, h]

/-- On strictly concave folds (`dihedralTripleProduct < 0`), `signedDihedralAngle` is the negation
of `unsignedDihedralAngle`. -/
theorem signedDihedralAngle_of_neg {A B C D : EuclideanSpace ℝ (Fin 3)}
    (h : dihedralTripleProduct A B C D < 0) :
    signedDihedralAngle A B C D = -unsignedDihedralAngle A B C D := by
  simp [signedDihedralAngle_def, not_le.mpr h]

/-- Reversing the shared edge `(A, B, C, D) ↦ (B, A, D, C)` preserves `signedDihedralAngle`, so
the signed dihedral angle is intrinsic to the unoriented edge `{A, B}` of an oriented surface. -/
theorem signedDihedralAngle_swap (A B C D : EuclideanSpace ℝ (Fin 3)) :
    signedDihedralAngle B A D C = signedDihedralAngle A B C D := by
  rw [signedDihedralAngle_def, dihedralTripleProduct_swap, unsignedDihedralAngle_swap,
    signedDihedralAngle_def]

/-- For a non-degenerate triangular pancake (`D = C`, where `(A, B, C)` and `(B, A, C)` are glued
with opposite normals), the signed dihedral angle is `π`. -/
theorem signedDihedralAngle_pancake {A B C : EuclideanSpace ℝ (Fin 3)}
    (h : triangleNormal A B C ≠ 0) :
    signedDihedralAngle A B C C = Real.pi := by
  have hT : dihedralTripleProduct A B C C = 0 := by
    rw [dihedralTripleProduct_def, triangleNormal_swap_AB A B C, cross3_neg_right, cross3_self,
      neg_zero, inner_zero_left]
  rw [signedDihedralAngle_of_nonneg (le_of_eq hT.symm), unsignedDihedralAngle_def,
    triangleNormal_swap_AB A B C, InnerProductGeometry.angle_self_neg_of_ne_zero h]

/-- Cosine of `signedDihedralAngle A B C D`, given by the normalized inner product of the two
outward triangle normals. -/
theorem cos_signedDihedralAngle (A B C D : EuclideanSpace ℝ (Fin 3)) :
    Real.cos (signedDihedralAngle A B C D) =
      ⟪triangleNormal A B C, triangleNormal B A D⟫_ℝ /
        (‖triangleNormal A B C‖ * ‖triangleNormal B A D‖) := by
  rw [signedDihedralAngle_def]
  split_ifs
  · exact cos_unsignedDihedralAngle A B C D
  · rw [Real.cos_neg, cos_unsignedDihedralAngle]

/-- Sine of `signedDihedralAngle A B C D` for two non-degenerate adjacent triangles:
`dihedralTripleProduct A B C D / (‖N_{ABC}‖ * ‖N_{BAD}‖ * ‖B - A‖)` holds identically across both
convex and concave folds without case split. -/
theorem sin_signedDihedralAngle {A B C D : EuclideanSpace ℝ (Fin 3)}
    (h1 : triangleNormal A B C ≠ 0) (h2 : triangleNormal B A D ≠ 0) :
    Real.sin (signedDihedralAngle A B C D) =
      dihedralTripleProduct A B C D /
        (‖triangleNormal A B C‖ * ‖triangleNormal B A D‖ * ‖B - A‖) := by
  have hBA : B - A ≠ 0 := by
    intro h0
    apply h1
    rw [triangleNormal_def, h0, cross3_zero_left, smul_zero]
  have hn1 : 0 < ‖triangleNormal A B C‖ := norm_pos_iff.mpr h1
  have hn2 : 0 < ‖triangleNormal B A D‖ := norm_pos_iff.mpr h2
  have hnBA : 0 < ‖B - A‖ := norm_pos_iff.mpr hBA
  have hden : ‖triangleNormal A B C‖ * ‖triangleNormal B A D‖ * ‖B - A‖ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hn1.ne' hn2.ne') hnBA.ne'
  have habs : |dihedralTripleProduct A B C D| =
      Real.sin (unsignedDihedralAngle A B C D) *
        (‖triangleNormal A B C‖ * ‖triangleNormal B A D‖ * ‖B - A‖) := by
    rw [abs_dihedralTripleProduct_eq_norm_cross3_mul, InnerProductGeometry.cross3_def,
      InnerProductGeometry.norm_ofLp_crossProduct, ← unsignedDihedralAngle_def]
    ring
  rw [eq_div_iff hden, signedDihedralAngle_def]
  split_ifs with hT
  · rw [← abs_of_nonneg hT, habs]
  · rw [Real.sin_neg]
    linarith [habs, abs_of_neg (not_le.mp hT)]

/-- Full-angle complex phase `exp(i * signedDihedralAngle A B C D)` expressed rationally in terms
of the outward triangle normals and shared edge length. -/
theorem exp_I_signedDihedralAngle {A B C D : EuclideanSpace ℝ (Fin 3)}
    (h1 : triangleNormal A B C ≠ 0) (h2 : triangleNormal B A D ≠ 0) :
    Complex.exp (Complex.I * (signedDihedralAngle A B C D : ℂ)) =
      ((⟪triangleNormal A B C, triangleNormal B A D⟫_ℝ : ℂ) +
          Complex.I * ((dihedralTripleProduct A B C D / ‖B - A‖ : ℝ) : ℂ)) /
        ((‖triangleNormal A B C‖ * ‖triangleNormal B A D‖ : ℝ) : ℂ) := by
  have hn : (‖triangleNormal A B C‖ * ‖triangleNormal B A D‖ : ℝ) ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2)
  have hnC : ((‖triangleNormal A B C‖ * ‖triangleNormal B A D‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hn
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_signedDihedralAngle, sin_signedDihedralAngle h1 h2, ← div_div]
  push_cast
  field_simp [hnC]

/-- Half-angle complex phase `exp(i * signedDihedralAngle A B C D / 2)` expressed via half-angle
cosine and sine radicals with the convex/concave sign factor. -/
theorem exp_I_half_signedDihedralAngle (A B C D : EuclideanSpace ℝ (Fin 3)) :
    Complex.exp (Complex.I * ((signedDihedralAngle A B C D / 2 : ℝ) : ℂ)) =
      (Real.sqrt ((1 + Real.cos (unsignedDihedralAngle A B C D)) / 2) : ℂ) +
        Complex.I *
          (((if 0 ≤ dihedralTripleProduct A B C D then 1 else -1 : ℝ) *
              Real.sqrt ((1 - Real.cos (unsignedDihedralAngle A B C D)) / 2) : ℝ) : ℂ) := by
  set θ := unsignedDihedralAngle A B C D
  have hθ0 : 0 ≤ θ / 2 := by linarith [unsignedDihedralAngle_nonneg A B C D]
  have hθpi : θ / 2 ≤ Real.pi / 2 := by linarith [unsignedDihedralAngle_le_pi A B C D]
  have hcos_nonneg : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθpi⟩
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hcos2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (θ / 2)
    rwa [mul_div_cancel₀ _ two_ne_zero] at h
  have hcos_half : Real.sqrt ((1 + Real.cos θ) / 2) = Real.cos (θ / 2) := by
    have h1 : (1 + Real.cos θ) / 2 = Real.cos (θ / 2) ^ 2 := by
      rw [hcos2]
      ring
    rw [h1, Real.sqrt_sq hcos_nonneg]
  have hsin_half : Real.sqrt ((1 - Real.cos θ) / 2) = Real.sin (θ / 2) := by
    have h2 : (1 - Real.cos θ) / 2 = Real.sin (θ / 2) ^ 2 := by
      rw [hcos2, Real.cos_sq']
      ring
    rw [h2, Real.sqrt_sq hsin_nonneg]
  rw [hcos_half, hsin_half, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, signedDihedralAngle_def]
  split_ifs
  · push_cast
    ring
  · rw [neg_div, Real.cos_neg, Real.sin_neg]
    push_cast
    ring

/-- Concrete convex fold benchmark: two orthogonal triangles flexed outward along edge `AB` have
positive `dihedralTripleProduct` (`4 > 0`) and signed dihedral angle `+π / 2`. -/
theorem signedDihedralAngle_convex_benchmark :
    dihedralTripleProduct (vec3 0 1 1) (vec3 0 (-1) 1) (vec3 1 0 0) (vec3 (-1) 0 0) = 4 ∧
      signedDihedralAngle (vec3 0 1 1) (vec3 0 (-1) 1) (vec3 1 0 0) (vec3 (-1) 0 0) =
        Real.pi / 2 := by
  have hN1 : triangleNormal (vec3 0 1 1) (vec3 0 (-1) 1) (vec3 1 0 0) = vec3 1 0 1 := by
    rw [triangleNormal_vec3, vec3_inj]; norm_num
  have hN2 : triangleNormal (vec3 0 (-1) 1) (vec3 0 1 1) (vec3 (-1) 0 0) = vec3 (-1) 0 1 := by
    rw [triangleNormal_vec3, vec3_inj]; norm_num
  have hT : dihedralTripleProduct (vec3 0 1 1) (vec3 0 (-1) 1) (vec3 1 0 0) (vec3 (-1) 0 0) =
      4 := by
    rw [dihedralTripleProduct_def, hN1, hN2, vec3_sub, cross3_vec3, inner_vec3]; norm_num
  refine ⟨hT, ?_⟩
  rw [signedDihedralAngle_of_nonneg (by linarith), unsignedDihedralAngle_def, hN1, hN2,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, inner_vec3]
  norm_num

/-- Concrete concave fold benchmark: reflecting the opposite vertices inward across edge `AB` gives
negative `dihedralTripleProduct` (`-4 < 0`) and signed dihedral angle `-π / 2`. -/
theorem signedDihedralAngle_concave_benchmark :
    dihedralTripleProduct (vec3 0 1 1) (vec3 0 (-1) 1) (vec3 1 0 2) (vec3 (-1) 0 2) = -4 ∧
      signedDihedralAngle (vec3 0 1 1) (vec3 0 (-1) 1) (vec3 1 0 2) (vec3 (-1) 0 2) =
        -(Real.pi / 2) := by
  have hN1 : triangleNormal (vec3 0 1 1) (vec3 0 (-1) 1) (vec3 1 0 2) = vec3 (-1) 0 1 := by
    rw [triangleNormal_vec3, vec3_inj]; norm_num
  have hN2 : triangleNormal (vec3 0 (-1) 1) (vec3 0 1 1) (vec3 (-1) 0 2) = vec3 1 0 1 := by
    rw [triangleNormal_vec3, vec3_inj]; norm_num
  have hT : dihedralTripleProduct (vec3 0 1 1) (vec3 0 (-1) 1) (vec3 1 0 2) (vec3 (-1) 0 2) =
      -4 := by
    rw [dihedralTripleProduct_def, hN1, hN2, vec3_sub, cross3_vec3, inner_vec3]; norm_num
  have horth : ⟪vec3 (-1) 0 1, vec3 1 0 1⟫_ℝ = 0 := by rw [inner_vec3]; norm_num
  refine ⟨hT, ?_⟩
  rw [signedDihedralAngle_of_neg (by linarith), unsignedDihedralAngle_def, hN1, hN2,
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp horth]

end Papers.arxiv_2409_11109
