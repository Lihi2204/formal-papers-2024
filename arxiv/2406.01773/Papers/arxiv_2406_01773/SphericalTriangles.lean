module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Nasonov, Gaiane Panina, Dirk Siersma,
   "Concurrent normals problem for convex polytopes and Euclidean distance degree",
   arXiv:2406.01773v2, https://arxiv.org/abs/2406.01773. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Triangle
public import PaperLib.Geometry.Sphere.VoronoiComparison

/-!
# Spherical Triangles, Nice Triangles, and the Seven-Condition Skewness Characterization

Foundational spherical-triangle definitions and the skewness characterization from Section 4
(`ConcNormals.tex`, lines 599–696) of Nasonov–Panina–Siersma, *Concurrent normals problem for
convex polytopes and Euclidean distance degree* (`arXiv:2406.01773v2`), under standard Lean
axioms:

- **Spherical triangles, distances, angles, and orthogonal projection** (lines 604–608): `S2`,
  `normalizeS2`, `SphericalTriangle`, `sphericalDist`, `sphericalAngle`,
  `SphericalTriangle.inSphericalInterior`, and `SphericalProjectsTo`.
- **Nice and skew spherical triangles** (lines 611–621, Definition `\label{dfnNice}`):
  `SphericalTriangle.IsNice`, `SphericalTriangle.IsSkew`, `SphericalTriangle.swapAB`,
  `SphericalTriangle.cycle`, and `SphericalTriangle.isNice_of_inner_nonneg`.
- **Seven-condition classification of skew triangles** (lines 626–696, Lemma `\label{LemmaNice}`):
  `SphericalTriangle.IsSkewOrdered`, `SphericalTriangle.SatisfiesSkewConditions`,
  `SphericalTriangle.isSkewOrdered_iff_inner`, and
  `SphericalTriangle.isSkew_iff_seven_conditions`.

## Formalization Notes

- In Lemma `\label{LemmaNice}` (`ConcNormals.tex`, line 637), condition (7) is written with strict
  inequality $|AZ| > \pi / 2$. On the boundary locus $|AZ| = \pi / 2$ (realized with rational
  inner products $\langle B, C \rangle = 4/5$, $\langle C, A \rangle = -7/10$,
  $\langle A, B \rangle = -13/56$; see `skewTriangle_boundary_dist_AZ_eq_pi_div_two` in
  `SphericalDuality.lean`), every interior point $X$ projecting to $BC$ still satisfies
  $|XA| > \pi / 2$, so the triangle remains skew while every vertex relabeling fails the strict
  conjunction. Using $|AZ| \ge \pi / 2$ yields the exact equivalence and polar self-duality.
-/

public section

open Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace Papers.arxiv_2406_01773

/-! ### 1. Spherical triangles, distances, angles, and geodesic projection -/

/-- The unit $2$-sphere $S^2 \subset \mathbb{R}^3$. -/
noncomputable abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Every point on $S^2$ has Euclidean norm $1$. -/
theorem norm_s2 (X : S2) : ‖X.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp X.2

/-- Radial projection of a nonzero vector in $\mathbb{R}^3$ onto $S^2$. -/
noncomputable def normalizeS2 (v : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0) : S2 :=
  ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])⟩

/-- Coercion of `normalizeS2 v hv` to $\mathbb{R}^3$. -/
@[simp, grind =]
theorem normalizeS2_val (v : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0) :
    (normalizeS2 v hv).1 = ‖v‖⁻¹ • v := by rfl

/-- Inner product with `normalizeS2` on the left. -/
theorem inner_normalizeS2_left (v : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0)
    (w : EuclideanSpace ℝ (Fin 3)) :
    ⟪(normalizeS2 v hv).1, w⟫ = ⟪v, w⟫ / ‖v‖ := by
  rw [normalizeS2_val, real_inner_smul_left, div_eq_inv_mul]

/-- Inner product with `normalizeS2` on the right. -/
theorem inner_normalizeS2_right (w v : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0) :
    ⟪w, (normalizeS2 v hv).1⟫ = ⟪w, v⟫ / ‖v‖ := by
  rw [real_inner_comm, inner_normalizeS2_left, real_inner_comm]

/-- Radial normalization of a positive scalar multiple of a unit vector recovers that vector. -/
theorem normalizeS2_eq_of_smul {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) {X : S2} {c : ℝ}
    (hc : 0 < c) (h : v = c • X.1) : normalizeS2 v hv = X := by
  apply Subtype.ext
  rw [normalizeS2_val, h, norm_smul, Real.norm_eq_abs, abs_of_pos hc, norm_s2 X, mul_one,
    inv_smul_smul₀ hc.ne']

/-- A nondegenerate **spherical triangle** on $S^2$ contained in an open hemisphere. -/
@[ext]
structure SphericalTriangle where
  /-- First vertex on $S^2$. -/
  A : S2
  /-- Second vertex on $S^2$. -/
  B : S2
  /-- Third vertex on $S^2$. -/
  C : S2
  /-- Linear independence of the three vertex rays in $\mathbb{R}^3$. -/
  linearIndependent : LinearIndependent ℝ ![A.1, B.1, C.1]
  /-- Existence of an open hemisphere containing all three vertices. -/
  exists_openHemisphere :
    ∃ v : EuclideanSpace ℝ (Fin 3), 0 < ⟪A.1, v⟫ ∧ 0 < ⟪B.1, v⟫ ∧ 0 < ⟪C.1, v⟫

/-- The intrinsic spherical distance $|XY| \in [0, \pi]$ between two points on $S^2$. -/
noncomputable def sphericalDist (X Y : S2) : ℝ := angle X.1 Y.1

/-- Definitional unfolding of `sphericalDist`. -/
theorem sphericalDist_def (X Y : S2) : sphericalDist X Y = angle X.1 Y.1 := by rfl

/-- The spherical angle $\angle ABC \in [0, \pi]$ at vertex $B$ of the geodesic hinge $ABC$. -/
noncomputable def sphericalAngle (A B C : S2) : ℝ := InnerProductGeometry.sphericalAngle A B C

/-- Definitional unfolding of `sphericalAngle`. -/
theorem sphericalAngle_def (A B C : S2) :
    sphericalAngle A B C = InnerProductGeometry.sphericalAngle A B C := by rfl

/-- Cosine of spherical distance equals the ambient Euclidean inner product. -/
@[simp, grind =]
theorem cos_sphericalDist (X Y : S2) : cos (sphericalDist X Y) = ⟪X.1, Y.1⟫ := by
  rw [sphericalDist_def, cos_angle, norm_s2 X, norm_s2 Y, one_mul, div_one]

/-- Spherical distance is nonnegative. -/
theorem sphericalDist_nonneg (X Y : S2) : 0 ≤ sphericalDist X Y := by
  rw [sphericalDist_def]; exact angle_nonneg X.1 Y.1

/-- Spherical distance is at most $\pi$. -/
theorem sphericalDist_le_pi (X Y : S2) : sphericalDist X Y ≤ π := by
  rw [sphericalDist_def]; exact angle_le_pi X.1 Y.1

/-- Symmetry of spherical distance. -/
theorem sphericalDist_comm (X Y : S2) : sphericalDist X Y = sphericalDist Y X := by
  rw [sphericalDist_def, sphericalDist_def, angle_comm]

private lemma cos_pos_iff_lt_pi_div_two {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    0 < cos θ ↔ θ < π / 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ cos_pos_of_mem_Ioo ⟨by linarith, h⟩⟩
  by_contra hle; push Not at hle
  linarith [cos_nonpos_of_pi_div_two_le_of_le hle (by linarith : θ ≤ π + π / 2)]

private lemma cos_neg_iff_pi_div_two_lt {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    cos θ < 0 ↔ π / 2 < θ := by
  refine ⟨fun h ↦ ?_, fun h ↦ cos_neg_of_pi_div_two_lt_of_lt h (by linarith)⟩
  by_contra hle; push Not at hle
  linarith [cos_nonneg_of_mem_Icc ⟨(by linarith : -(π / 2) ≤ θ), hle⟩]

/-- Spherical distance is strictly less than $\pi / 2$ iff the inner product is positive. -/
@[simp, grind =] theorem sphericalDist_lt_pi_div_two_iff {X Y : S2} :
    sphericalDist X Y < π / 2 ↔ 0 < ⟪X.1, Y.1⟫ := by
  rw [← cos_sphericalDist, cos_pos_iff_lt_pi_div_two (sphericalDist_nonneg X Y)
    (sphericalDist_le_pi X Y)]

/-- Spherical distance is strictly greater than $\pi / 2$ iff the inner product is negative. -/
@[simp, grind =] theorem pi_div_two_lt_sphericalDist_iff {X Y : S2} :
    π / 2 < sphericalDist X Y ↔ ⟪X.1, Y.1⟫ < 0 := by
  rw [← cos_sphericalDist, cos_neg_iff_pi_div_two_lt (sphericalDist_nonneg X Y)
    (sphericalDist_le_pi X Y)]

/-- Spherical distance is at least $\pi / 2$ iff the inner product is nonpositive. -/
@[simp, grind =] theorem pi_div_two_le_sphericalDist_iff {X Y : S2} :
    π / 2 ≤ sphericalDist X Y ↔ ⟪X.1, Y.1⟫ ≤ 0 := by
  rw [← not_lt, sphericalDist_lt_pi_div_two_iff, not_lt]

/-- Spherical distance equals $\pi / 2$ iff the unit vectors are orthogonal. -/
@[simp, grind =] theorem sphericalDist_eq_pi_div_two_iff {X Y : S2} :
    sphericalDist X Y = π / 2 ↔ ⟪X.1, Y.1⟫ = 0 := by
  rw [le_antisymm_iff, ← not_lt (a := π / 2), pi_div_two_lt_sphericalDist_iff,
    pi_div_two_le_sphericalDist_iff, not_lt, ← le_antisymm_iff, eq_comm (a := (0 : ℝ))]

/-- Spherical law of cosines expressing $\cos(\angle ABC)$ in terms of pairwise inner products. -/
theorem cos_sphericalAngle_eq (A B C : S2) :
    cos (sphericalAngle A B C) = (⟪A.1, C.1⟫ - ⟪A.1, B.1⟫ * ⟪B.1, C.1⟫) /
      (√(1 - ⟪A.1, B.1⟫ ^ 2) * √(1 - ⟪B.1, C.1⟫ ^ 2)) := by
  rw [sphericalAngle_def, InnerProductGeometry.sphericalAngle_def, cos_angle]
  set u := A.1 - ⟪B.1, A.1⟫ • B.1; set v := C.1 - ⟪B.1, C.1⟫ • B.1
  have huv : ⟪u, v⟫ = ⟪A.1, C.1⟫ - ⟪A.1, B.1⟫ * ⟪B.1, C.1⟫ := by
    dsimp [u, v]; rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_s2 B, real_inner_comm A.1 B.1]; ring
  have hu : ‖u‖ = √(1 - ⟪A.1, B.1⟫ ^ 2) := by
    have hsq : ‖u‖ ^ 2 = 1 - ⟪A.1, B.1⟫ ^ 2 := by
      dsimp [u]; rw [norm_sub_sq_real, norm_s2 A, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, norm_s2 B, real_inner_comm B.1 A.1]; ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg u)]
  have hv : ‖v‖ = √(1 - ⟪B.1, C.1⟫ ^ 2) := by
    have hsq : ‖v‖ ^ 2 = 1 - ⟪B.1, C.1⟫ ^ 2 := by
      dsimp [v]; rw [norm_sub_sq_real, norm_s2 C, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, norm_s2 B, real_inner_comm B.1 C.1]; ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg v)]
  rw [huv, hu, hv]

/-- Criterion for a spherical angle $\angle ABC$ to be strictly acute. -/
theorem sphericalAngle_lt_pi_div_two_iff {A B C : S2}
    (hAB : ⟪A.1, B.1⟫ ^ 2 < 1) (hBC : ⟪B.1, C.1⟫ ^ 2 < 1) :
    sphericalAngle A B C < π / 2 ↔ 0 < ⟪A.1, C.1⟫ - ⟪A.1, B.1⟫ * ⟪B.1, C.1⟫ := by
  have hden : 0 < √(1 - ⟪A.1, B.1⟫ ^ 2) * √(1 - ⟪B.1, C.1⟫ ^ 2) :=
    mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
  rw [sphericalAngle_def, InnerProductGeometry.sphericalAngle_def,
    ← cos_pos_iff_lt_pi_div_two (angle_nonneg _ _) (angle_le_pi _ _),
    ← InnerProductGeometry.sphericalAngle_def, ← sphericalAngle_def,
    cos_sphericalAngle_eq A B C, div_pos_iff_of_pos_right hden]

/-- Criterion for a spherical angle $\angle ABC$ to be strictly obtuse. -/
theorem pi_div_two_lt_sphericalAngle_iff {A B C : S2}
    (hAB : ⟪A.1, B.1⟫ ^ 2 < 1) (hBC : ⟪B.1, C.1⟫ ^ 2 < 1) :
    π / 2 < sphericalAngle A B C ↔ ⟪A.1, C.1⟫ - ⟪A.1, B.1⟫ * ⟪B.1, C.1⟫ < 0 := by
  have hden : 0 < √(1 - ⟪A.1, B.1⟫ ^ 2) * √(1 - ⟪B.1, C.1⟫ ^ 2) :=
    mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
  rw [sphericalAngle_def, InnerProductGeometry.sphericalAngle_def,
    ← cos_neg_iff_pi_div_two_lt (angle_nonneg _ _) (angle_le_pi _ _),
    ← InnerProductGeometry.sphericalAngle_def, ← sphericalAngle_def,
    cos_sphericalAngle_eq A B C, div_lt_iff₀ hden, zero_mul]

/-- Open spherical interior of a spherical triangle $T$: unit vectors expressed as strictly
positive linear combinations of the three vertices. -/
def SphericalTriangle.inSphericalInterior (T : SphericalTriangle) (X : S2) : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ X.1 = a • T.A.1 + b • T.B.1 + c • T.C.1

/-- Definitional characterization of `SphericalTriangle.inSphericalInterior`. -/
theorem SphericalTriangle.inSphericalInterior_def (T : SphericalTriangle) (X : S2) :
    T.inSphericalInterior X ↔
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ X.1 = a • T.A.1 + b • T.B.1 + c • T.C.1 := by rfl

/-- $X \in S^2$ **projects orthogonally** to the open spherical geodesic segment $YZ$, i.e., $X$
lies in the intersection of the two open hemispheres bounded by the great circles through $Y$ and
$Z$ orthogonal to $YZ$. -/
def SphericalProjectsTo (X Y Z : S2) : Prop :=
  0 < ⟪X.1, Y.1⟫ - ⟪X.1, Z.1⟫ * ⟪Y.1, Z.1⟫ ∧ 0 < ⟪X.1, Z.1⟫ - ⟪X.1, Y.1⟫ * ⟪Y.1, Z.1⟫

/-- Definitional characterization of `SphericalProjectsTo`. -/
theorem sphericalProjectsTo_def (X Y Z : S2) :
    SphericalProjectsTo X Y Z ↔
      0 < ⟪X.1, Y.1⟫ - ⟪X.1, Z.1⟫ * ⟪Y.1, Z.1⟫ ∧
      0 < ⟪X.1, Z.1⟫ - ⟪X.1, Y.1⟫ * ⟪Y.1, Z.1⟫ := by rfl

/-- Symmetry of orthogonal projection in the segment endpoints. -/
theorem sphericalProjectsTo_comm (X Y Z : S2) :
    SphericalProjectsTo X Y Z ↔ SphericalProjectsTo X Z Y := by
  rw [sphericalProjectsTo_def, sphericalProjectsTo_def, real_inner_comm Z.1 Y.1, and_comm]

private lemma sphericalProjectsTo_normalizeS2 {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    {Y Z : S2} :
    SphericalProjectsTo (normalizeS2 v hv) Y Z ↔
      0 < ⟪v, Y.1⟫ - ⟪v, Z.1⟫ * ⟪Y.1, Z.1⟫ ∧ 0 < ⟪v, Z.1⟫ - ⟪v, Y.1⟫ * ⟪Y.1, Z.1⟫ := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [sphericalProjectsTo_def]; simp only [inner_normalizeS2_left]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, ← sub_div,
    div_pos_iff_of_pos_right hn, div_pos_iff_of_pos_right hn]

/-! ### 2. Nice and skew spherical triangles (`\label{dfnNice}` and `\label{LemmaNice}`) -/

/-- A spherical triangle $T$ is **nice** if there exists a point $X$ in its open spherical
interior that projects orthogonally to all three edges and has spherical distance strictly less
than $\pi / 2$ to each vertex. -/
def SphericalTriangle.IsNice (T : SphericalTriangle) : Prop :=
  ∃ X : S2, T.inSphericalInterior X ∧ SphericalProjectsTo X T.A T.B ∧
    SphericalProjectsTo X T.B T.C ∧ SphericalProjectsTo X T.C T.A ∧
    sphericalDist X T.A < π / 2 ∧ sphericalDist X T.B < π / 2 ∧ sphericalDist X T.C < π / 2

/-- Definitional characterization of `SphericalTriangle.IsNice`. -/
theorem SphericalTriangle.isNice_def (T : SphericalTriangle) :
    T.IsNice ↔ ∃ X : S2, T.inSphericalInterior X ∧ SphericalProjectsTo X T.A T.B ∧
      SphericalProjectsTo X T.B T.C ∧ SphericalProjectsTo X T.C T.A ∧
      sphericalDist X T.A < π / 2 ∧ sphericalDist X T.B < π / 2 ∧
      sphericalDist X T.C < π / 2 := by rfl

/-- A spherical triangle is **skew** if it is not nice. -/
def SphericalTriangle.IsSkew (T : SphericalTriangle) : Prop := ¬ T.IsNice

/-- Definitional characterization of `SphericalTriangle.IsSkew`. -/
theorem SphericalTriangle.isSkew_def (T : SphericalTriangle) : T.IsSkew ↔ ¬ T.IsNice := by rfl

/-- Ordered seven-condition skewness predicate for a fixed vertex triple $(A, B, C)$, with
$|AZ| \ge \pi / 2$ for the point $Z$ on the open edge $AC$ such that $ZB \perp BC$. -/
def SphericalTriangle.IsSkewOrdered (A B C : S2) : Prop :=
  π / 2 < sphericalDist C A ∧ sphericalDist B C < π / 2 ∧
  π / 2 < sphericalAngle A B C ∧ sphericalAngle B A C < π / 2 ∧
  sphericalAngle B C A < π / 2 ∧ π / 2 < sphericalDist B A ∧
  ∃ Z : S2, (∃ u v : ℝ, 0 < u ∧ 0 < v ∧ Z.1 = u • A.1 + v • C.1) ∧
    ⟪Z.1, B.1⟫ * ⟪B.1, C.1⟫ = ⟪Z.1, C.1⟫ ∧ π / 2 ≤ sphericalDist A Z

/-- Definitional characterization of `SphericalTriangle.IsSkewOrdered`. -/
theorem SphericalTriangle.isSkewOrdered_def (A B C : S2) :
    SphericalTriangle.IsSkewOrdered A B C ↔
      π / 2 < sphericalDist C A ∧ sphericalDist B C < π / 2 ∧
      π / 2 < sphericalAngle A B C ∧ sphericalAngle B A C < π / 2 ∧
      sphericalAngle B C A < π / 2 ∧ π / 2 < sphericalDist B A ∧
      ∃ Z : S2, (∃ u v : ℝ, 0 < u ∧ 0 < v ∧ Z.1 = u • A.1 + v • C.1) ∧
        ⟪Z.1, B.1⟫ * ⟪B.1, C.1⟫ = ⟪Z.1, C.1⟫ ∧ π / 2 ≤ sphericalDist A Z := by rfl

/-- Disjunction of `SphericalTriangle.IsSkewOrdered` over all six vertex permutations of $T$. -/
def SphericalTriangle.SatisfiesSkewConditions (T : SphericalTriangle) : Prop :=
  SphericalTriangle.IsSkewOrdered T.A T.B T.C ∨ SphericalTriangle.IsSkewOrdered T.A T.C T.B ∨
  SphericalTriangle.IsSkewOrdered T.B T.A T.C ∨ SphericalTriangle.IsSkewOrdered T.B T.C T.A ∨
  SphericalTriangle.IsSkewOrdered T.C T.A T.B ∨ SphericalTriangle.IsSkewOrdered T.C T.B T.A

/-- Definitional characterization of `SphericalTriangle.SatisfiesSkewConditions`. -/
theorem SphericalTriangle.satisfiesSkewConditions_def (T : SphericalTriangle) :
    T.SatisfiesSkewConditions ↔
      SphericalTriangle.IsSkewOrdered T.A T.B T.C ∨ SphericalTriangle.IsSkewOrdered T.A T.C T.B ∨
      SphericalTriangle.IsSkewOrdered T.B T.A T.C ∨ SphericalTriangle.IsSkewOrdered T.B T.C T.A ∨
      SphericalTriangle.IsSkewOrdered T.C T.A T.B ∨ SphericalTriangle.IsSkewOrdered T.C T.B T.A :=
  by rfl

/-- Strict positivity of the Gram determinant of the three unit vertex rays of $T$. -/
theorem SphericalTriangle.gramDet_pos (T : SphericalTriangle) :
    0 < 1 + 2 * ⟪T.B.1, T.C.1⟫ * ⟪T.C.1, T.A.1⟫ * ⟪T.A.1, T.B.1⟫ -
      ⟪T.B.1, T.C.1⟫ ^ 2 - ⟪T.C.1, T.A.1⟫ ^ 2 - ⟪T.A.1, T.B.1⟫ ^ 2 := by
  have hne := EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr T.linearIndependent
  rw [← EuclideanSpace.tripleProd_sq_of_norm_one (norm_s2 T.A) (norm_s2 T.B) (norm_s2 T.C)]
  exact sq_pos_of_ne_zero hne

/-- Pairwise inner products of distinct vertices of a spherical triangle lie strictly in
$(-1, 1)$. -/
theorem SphericalTriangle.inner_sq_lt_one (T : SphericalTriangle) :
    ⟪T.B.1, T.C.1⟫ ^ 2 < 1 ∧ ⟪T.C.1, T.A.1⟫ ^ 2 < 1 ∧ ⟪T.A.1, T.B.1⟫ ^ 2 < 1 := by
  have hΔ := T.gramDet_pos
  have hcs : ∀ X Y : S2, ⟪X.1, Y.1⟫ ^ 2 ≤ 1 := fun X Y ↦ by
    have h := abs_real_inner_le_norm X.1 Y.1; rw [norm_s2 X, norm_s2 Y, mul_one] at h
    nlinarith [abs_nonneg ⟪X.1, Y.1⟫, sq_abs ⟪X.1, Y.1⟫]
  have hp_le := hcs T.B T.C; have hq_le := hcs T.C T.A; have hr_le := hcs T.A T.B
  set p := ⟪T.B.1, T.C.1⟫; set q := ⟪T.C.1, T.A.1⟫; set r := ⟪T.A.1, T.B.1⟫
  have hpr : 0 < (1 - p ^ 2) * (1 - r ^ 2) := by
    have : (1 - p ^ 2) * (1 - r ^ 2) =
        (1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2) + (q - p * r) ^ 2 := by ring
    nlinarith [sq_nonneg (q - p * r)]
  have hpq : 0 < (1 - p ^ 2) * (1 - q ^ 2) := by
    have : (1 - p ^ 2) * (1 - q ^ 2) =
        (1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2) + (r - p * q) ^ 2 := by ring
    nlinarith [sq_nonneg (r - p * q)]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Swapping the first two vertices of a spherical triangle. -/
def SphericalTriangle.swapAB (T : SphericalTriangle) : SphericalTriangle where
  A := T.B; B := T.A; C := T.C
  linearIndependent := by
    have h : ![T.B.1, T.A.1, T.C.1] = ![T.A.1, T.B.1, T.C.1] ∘ Equiv.swap (0 : Fin 3) 1 := by
      ext i; fin_cases i <;> rfl
    rw [h]; exact T.linearIndependent.comp _ (Equiv.injective _)
  exists_openHemisphere :=
    let ⟨v, hA, hB, hC⟩ := T.exists_openHemisphere; ⟨v, hB, hA, hC⟩

@[simp, grind =] theorem SphericalTriangle.swapAB_A (T : SphericalTriangle) : T.swapAB.A = T.B :=
  by rfl
@[simp, grind =] theorem SphericalTriangle.swapAB_B (T : SphericalTriangle) : T.swapAB.B = T.A :=
  by rfl
@[simp, grind =] theorem SphericalTriangle.swapAB_C (T : SphericalTriangle) : T.swapAB.C = T.C :=
  by rfl
@[simp, grind =] theorem SphericalTriangle.swapAB_swapAB (T : SphericalTriangle) :
    T.swapAB.swapAB = T := by ext1 <;> rfl

/-- Cyclic rotation $(A, B, C) \mapsto (B, C, A)$ of a spherical triangle. -/
def SphericalTriangle.cycle (T : SphericalTriangle) : SphericalTriangle where
  A := T.B; B := T.C; C := T.A
  linearIndependent := by
    have h : ![T.B.1, T.C.1, T.A.1] = ![T.A.1, T.B.1, T.C.1] ∘ ![1, 2, 0] := by
      ext i; fin_cases i <;> rfl
    rw [h]; exact T.linearIndependent.comp _ (by decide)
  exists_openHemisphere :=
    let ⟨v, hA, hB, hC⟩ := T.exists_openHemisphere; ⟨v, hB, hC, hA⟩

@[simp, grind =] theorem SphericalTriangle.cycle_A (T : SphericalTriangle) : T.cycle.A = T.B :=
  by rfl
@[simp, grind =] theorem SphericalTriangle.cycle_B (T : SphericalTriangle) : T.cycle.B = T.C :=
  by rfl
@[simp, grind =] theorem SphericalTriangle.cycle_C (T : SphericalTriangle) : T.cycle.C = T.A :=
  by rfl
@[simp, grind =] theorem SphericalTriangle.cycle_cycle_cycle (T : SphericalTriangle) :
    T.cycle.cycle.cycle = T := by ext1 <;> rfl

private lemma SphericalTriangle.isNice_swapAB (T : SphericalTriangle) :
    T.swapAB.IsNice ↔ T.IsNice := by
  constructor <;> rintro ⟨X, ⟨a, b, c, ha, hb, hc, hX⟩, h1, h2, h3, hA, hB, hC⟩
  · exact ⟨X, ⟨b, a, c, hb, ha, hc, by rw [hX, swapAB_A, swapAB_B, swapAB_C]; module⟩,
      (sphericalProjectsTo_comm X T.A T.B).mpr h1, (sphericalProjectsTo_comm X T.B T.C).mpr h3,
      (sphericalProjectsTo_comm X T.C T.A).mpr h2, hB, hA, hC⟩
  · exact ⟨X, ⟨b, a, c, hb, ha, hc, by rw [hX, swapAB_A, swapAB_B, swapAB_C]; module⟩,
      (sphericalProjectsTo_comm X T.A T.B).mp h1, (sphericalProjectsTo_comm X T.C T.A).mp h3,
      (sphericalProjectsTo_comm X T.B T.C).mp h2, hB, hA, hC⟩

private lemma SphericalTriangle.isNice_cycle (T : SphericalTriangle) :
    T.cycle.IsNice ↔ T.IsNice := by
  constructor <;> rintro ⟨X, ⟨a, b, c, ha, hb, hc, hX⟩, h1, h2, h3, hA, hB, hC⟩
  · exact ⟨X, ⟨c, a, b, hc, ha, hb, by rw [hX, cycle_A, cycle_B, cycle_C]; module⟩,
      h3, h1, h2, hC, hA, hB⟩
  · exact ⟨X, ⟨b, c, a, hb, hc, ha, by rw [hX, cycle_A, cycle_B, cycle_C]; module⟩,
      h2, h3, h1, hB, hC, hA⟩

private lemma inner_linComb3 (T : SphericalTriangle) (a b c : ℝ) :
    ⟪a • T.A.1 + b • T.B.1 + c • T.C.1, T.A.1⟫ = a + b * ⟪T.A.1, T.B.1⟫ + c * ⟪T.C.1, T.A.1⟫ ∧
    ⟪a • T.A.1 + b • T.B.1 + c • T.C.1, T.B.1⟫ = a * ⟪T.A.1, T.B.1⟫ + b + c * ⟪T.B.1, T.C.1⟫ ∧
    ⟪a • T.A.1 + b • T.B.1 + c • T.C.1, T.C.1⟫ = a * ⟪T.C.1, T.A.1⟫ + b * ⟪T.B.1, T.C.1⟫ + c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_s2 T.A, real_inner_comm T.A.1 T.B.1]
    ring
  · rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_s2 T.B, real_inner_comm T.B.1 T.C.1]
    ring
  · rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_s2 T.C, real_inner_comm T.C.1 T.A.1]
    ring

/-- Inner-product reformulation of `SphericalTriangle.IsSkewOrdered T.A T.B T.C`. -/
theorem SphericalTriangle.isSkewOrdered_iff_inner (T : SphericalTriangle) :
    SphericalTriangle.IsSkewOrdered T.A T.B T.C ↔
      ⟪T.C.1, T.A.1⟫ < 0 ∧ 0 < ⟪T.B.1, T.C.1⟫ ∧
      ⟪T.C.1, T.A.1⟫ - ⟪T.A.1, T.B.1⟫ * ⟪T.B.1, T.C.1⟫ < 0 ∧
      0 < ⟪T.B.1, T.C.1⟫ - ⟪T.A.1, T.B.1⟫ * ⟪T.C.1, T.A.1⟫ ∧
      0 < ⟪T.A.1, T.B.1⟫ - ⟪T.B.1, T.C.1⟫ * ⟪T.C.1, T.A.1⟫ ∧ ⟪T.A.1, T.B.1⟫ < 0 ∧
      1 - ⟪T.B.1, T.C.1⟫ ^ 2 - ⟪T.C.1, T.A.1⟫ ^ 2 +
        ⟪T.B.1, T.C.1⟫ * ⟪T.C.1, T.A.1⟫ * ⟪T.A.1, T.B.1⟫ ≤ 0 := by
  obtain ⟨hp2, hq2, hr2⟩ := T.inner_sq_lt_one
  have hAC2 : ⟪T.A.1, T.C.1⟫ ^ 2 < 1 := by rwa [real_inner_comm]
  have hBA2 : ⟪T.B.1, T.A.1⟫ ^ 2 < 1 := by rwa [real_inner_comm]
  rw [SphericalTriangle.isSkewOrdered_def, pi_div_two_lt_sphericalDist_iff,
    sphericalDist_lt_pi_div_two_iff, pi_div_two_lt_sphericalAngle_iff hr2 hp2,
    sphericalAngle_lt_pi_div_two_iff hBA2 hAC2, sphericalAngle_lt_pi_div_two_iff hp2 hq2,
    pi_div_two_lt_sphericalDist_iff]
  simp only [pi_div_two_le_sphericalDist_iff, real_inner_comm T.A.1 T.B.1,
    real_inner_comm T.C.1 T.A.1]
  set p := ⟪T.B.1, T.C.1⟫; set q := ⟪T.C.1, T.A.1⟫; set r := ⟪T.A.1, T.B.1⟫
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, Z, ⟨u, v, hu, hv, hZ⟩, horth, hAZ⟩ ↦
    ⟨h1, h2, h3, h4, h5, h6, ?_⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦
    ⟨h1, h2, h3, h4, h5, h6, ?_⟩⟩
  · have horth' : (u * r + v * p) * p = u * q + v := by
      have : ⟪u • T.A.1 + v • T.C.1, T.B.1⟫ * p = ⟪u • T.A.1 + v • T.C.1, T.C.1⟫ := by rwa [← hZ]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_s2 T.C,
        real_inner_comm T.B.1 T.C.1, real_inner_comm T.C.1 T.A.1] at this
      dsimp [p, q, r] at this ⊢; linarith
    have hZA : u + v * q ≤ 0 := by
      have : ⟪T.A.1, u • T.A.1 + v • T.C.1⟫ ≤ 0 := by rwa [← hZ]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_s2 T.A, real_inner_comm T.C.1 T.A.1] at this
      dsimp [q] at this ⊢; linarith
    have hprod : u * (1 - p ^ 2 - q ^ 2 + p * q * r) =
        (u + v * q) * (1 - p ^ 2) + q * ((u * r + v * p) * p - (u * q + v)) := by ring
    rw [horth', sub_self, mul_zero, add_zero] at hprod
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hZA (by linarith : (0 : ℝ) ≤ 1 - p ^ 2)]
  · set u := 1 - p ^ 2; set v := p * r - q
    obtain ⟨w, hwA, _, hwC⟩ := T.exists_openHemisphere
    have hZ_ne : u • T.A.1 + v • T.C.1 ≠ 0 := by
      intro h0; have h0w : ⟪u • T.A.1 + v • T.C.1, w⟫ = 0 := by rw [h0, inner_zero_left]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h0w; nlinarith
    let Z := normalizeS2 (u • T.A.1 + v • T.C.1) hZ_ne
    refine ⟨Z, ⟨u / ‖u • T.A.1 + v • T.C.1‖, v / ‖u • T.A.1 + v • T.C.1‖,
      div_pos (by linarith) (norm_pos_iff.mpr hZ_ne),
      div_pos (by linarith) (norm_pos_iff.mpr hZ_ne), ?_⟩, ?_, ?_⟩
    · rw [normalizeS2_val, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
    · simp only [Z, inner_normalizeS2_left]
      have hne : ‖u • T.A.1 + v • T.C.1‖ ≠ 0 := norm_ne_zero_iff.mpr hZ_ne
      rw [div_mul_eq_mul_div, div_eq_div_iff hne hne]; congr 1
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_s2 T.C,
        real_inner_comm T.B.1 T.C.1, real_inner_comm T.C.1 T.A.1]
      dsimp [u, v, p, q, r]; ring
    · simp only [Z, inner_normalizeS2_right]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (norm_nonneg _)
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_s2 T.A, real_inner_comm T.C.1 T.A.1]
      dsimp [u, v, p, q, r]; linarith

private lemma isSkew_of_isSkewOrdered (T : SphericalTriangle)
    (h : SphericalTriangle.IsSkewOrdered T.A T.B T.C) : T.IsSkew := by
  obtain ⟨hq, hp, _, _, _, hr, hZ7⟩ := T.isSkewOrdered_iff_inner.mp h
  obtain ⟨hp2, _, _⟩ := T.inner_sq_lt_one
  rintro ⟨X, ⟨a, b, c, ha, hb, hc, hX⟩, _, hBC, _, hA, _, _⟩
  rw [sphericalDist_lt_pi_div_two_iff] at hA
  obtain ⟨hxA, hxB, hxC⟩ := inner_linComb3 T a b c
  rw [← hX] at hxA hxB hxC
  set p := ⟪T.B.1, T.C.1⟫; set q := ⟪T.C.1, T.A.1⟫; set r := ⟪T.A.1, T.B.1⟫
  have hprojC : 0 < a * (q - r * p) + c * (1 - p ^ 2) := by
    have := hBC.2; rw [hxC, hxB] at this; dsimp [p, q, r] at this ⊢; linarith
  have hcomb : (1 - p ^ 2) * (a + b * r + c * q) =
      a * (1 - p ^ 2 - q ^ 2 + p * q * r) + (1 - p ^ 2) * (b * r) +
        q * (a * (q - r * p) + c * (1 - p ^ 2)) := by ring
  dsimp [p, q, r] at hxA
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hZ7,
    mul_neg_of_pos_of_neg (by linarith : (0 : ℝ) < 1 - p ^ 2) (mul_neg_of_pos_of_neg hb hr),
    mul_neg_of_neg_of_pos hq hprojC]

private lemma pos_add_mul_of_le_div {a₀ a₁ ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ a₀ / (|a₁| + 1)) : 0 < a₀ + ε * a₁ := by
  have h1 : ε * (|a₁| + 1) ≤ a₀ := (le_div_iff₀ (by positivity)).mp hε1
  nlinarith [neg_abs_le a₁]

private lemma isNice_of_pos_coeffs (T : SphericalTriangle) {a b c xA xB xC : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hxA : xA = a + b * ⟪T.A.1, T.B.1⟫ + c * ⟪T.C.1, T.A.1⟫)
    (hxB : xB = a * ⟪T.A.1, T.B.1⟫ + b + c * ⟪T.B.1, T.C.1⟫)
    (hxC : xC = a * ⟪T.C.1, T.A.1⟫ + b * ⟪T.B.1, T.C.1⟫ + c)
    (hA : 0 < xA) (hB : 0 < xB) (hC : 0 < xC)
    (hAB1 : 0 < xA - xB * ⟪T.A.1, T.B.1⟫) (hAB2 : 0 < xB - xA * ⟪T.A.1, T.B.1⟫)
    (hBC1 : 0 < xB - xC * ⟪T.B.1, T.C.1⟫) (hBC2 : 0 < xC - xB * ⟪T.B.1, T.C.1⟫)
    (hCA1 : 0 < xC - xA * ⟪T.C.1, T.A.1⟫) (hCA2 : 0 < xA - xC * ⟪T.C.1, T.A.1⟫) :
    T.IsNice := by
  obtain ⟨w, hwA, hwB, hwC⟩ := T.exists_openHemisphere
  set v := a • T.A.1 + b • T.B.1 + c • T.C.1
  have hv : v ≠ 0 := by
    intro h0; have h1 : ⟪v, w⟫ = 0 := by rw [h0, inner_zero_left]
    dsimp [v] at h1; rw [inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left] at h1; nlinarith
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨hvA, hvB, hvC⟩ := inner_linComb3 T a b c
  change ⟪v, T.A.1⟫ = _ at hvA; change ⟪v, T.B.1⟫ = _ at hvB; change ⟪v, T.C.1⟫ = _ at hvC
  rw [← hxA] at hvA; rw [← hxB] at hvB; rw [← hxC] at hvC
  refine ⟨normalizeS2 v hv, ⟨a / ‖v‖, b / ‖v‖, c / ‖v‖, div_pos ha hn, div_pos hb hn,
    div_pos hc hn, ?_⟩,
    (sphericalProjectsTo_normalizeS2 hv).mpr ⟨hvA ▸ hvB ▸ hAB1, hvB ▸ hvA ▸ hAB2⟩,
    (sphericalProjectsTo_normalizeS2 hv).mpr ⟨hvB ▸ hvC ▸ hBC1, hvC ▸ hvB ▸ hBC2⟩,
    (sphericalProjectsTo_normalizeS2 hv).mpr ⟨hvC ▸ hvA ▸ hCA1, hvA ▸ hvC ▸ hCA2⟩,
    sphericalDist_lt_pi_div_two_iff.mpr (by rw [inner_normalizeS2_left, hvA]; positivity),
    sphericalDist_lt_pi_div_two_iff.mpr (by rw [inner_normalizeS2_left, hvB]; positivity),
    sphericalDist_lt_pi_div_two_iff.mpr (by rw [inner_normalizeS2_left, hvC]; positivity)⟩
  rw [normalizeS2_val]; dsimp [v]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul,
    div_eq_inv_mul]

private lemma isNice_of_circumcenter_interior (T : SphericalTriangle)
    (hp : 0 < 1 + ⟪T.B.1, T.C.1⟫ - ⟪T.C.1, T.A.1⟫ - ⟪T.A.1, T.B.1⟫)
    (hq : 0 < 1 + ⟪T.C.1, T.A.1⟫ - ⟪T.B.1, T.C.1⟫ - ⟪T.A.1, T.B.1⟫)
    (hr : 0 < 1 + ⟪T.A.1, T.B.1⟫ - ⟪T.B.1, T.C.1⟫ - ⟪T.C.1, T.A.1⟫) : T.IsNice := by
  obtain ⟨hp2, hq2, hr2⟩ := T.inner_sq_lt_one; have hΔ := T.gramDet_pos
  set p := ⟪T.B.1, T.C.1⟫; set q := ⟪T.C.1, T.A.1⟫; set r := ⟪T.A.1, T.B.1⟫
  have hp1 : 0 < 1 - p := by by_contra h; push Not at h; nlinarith
  have hq1 : 0 < 1 - q := by by_contra h; push Not at h; nlinarith
  have hr1 : 0 < 1 - r := by by_contra h; push Not at h; nlinarith
  set Δ := 1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2
  exact isNice_of_pos_coeffs T (mul_pos hp1 hp) (mul_pos hq1 hq) (mul_pos hr1 hr)
    (xA := Δ) (xB := Δ) (xC := Δ) (by dsimp [Δ, p, q, r]; ring) (by dsimp [Δ, p, q, r]; ring)
    (by dsimp [Δ, p, q, r]; ring) hΔ hΔ hΔ
    (by nlinarith [mul_pos hΔ hr1]) (by nlinarith [mul_pos hΔ hr1])
    (by nlinarith [mul_pos hΔ hp1]) (by nlinarith [mul_pos hΔ hp1])
    (by nlinarith [mul_pos hΔ hq1]) (by nlinarith [mul_pos hΔ hq1])

private lemma sin_bisector_pos (x y z sx sz : ℝ)
    (hΔ : 0 < 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2)
    (hsx : 0 < sx) (hsz : 0 < sz) (hsx2 : sx ^ 2 = 1 - x ^ 2) (hsz2 : sz ^ 2 = 1 - z ^ 2) :
    0 < sx * (1 - z ^ 2) + sz * (y - x * z) := by
  have hsq : (y - x * z) ^ 2 < (sx * sz) ^ 2 := by
    linarith [show (sx * sz) ^ 2 - (y - x * z) ^ 2 =
      1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2 by rw [mul_pow, hsx2, hsz2]; ring]
  have habs : |y - x * z| < sx * sz := by
    nlinarith [abs_nonneg (y - x * z), sq_abs (y - x * z), mul_pos hsx hsz]
  rw [show sx * (1 - z ^ 2) + sz * (y - x * z) = sz * (sx * sz + (y - x * z)) by
    rw [← hsz2]; ring]
  exact mul_pos hsz (by linarith [(abs_lt.mp habs).1])

/-- Every spherical triangle with nonnegative pairwise inner products (all edge lengths at most
$\pi / 2$) is nice, witnessed by its spherical incenter. -/
theorem SphericalTriangle.isNice_of_inner_nonneg (T : SphericalTriangle)
    (hp : 0 ≤ ⟪T.B.1, T.C.1⟫) (hq : 0 ≤ ⟪T.C.1, T.A.1⟫) (hr : 0 ≤ ⟪T.A.1, T.B.1⟫) :
    T.IsNice := by
  obtain ⟨hp2, hq2, hr2⟩ := T.inner_sq_lt_one; have hΔ := T.gramDet_pos
  set p := ⟪T.B.1, T.C.1⟫; set q := ⟪T.C.1, T.A.1⟫; set r := ⟪T.A.1, T.B.1⟫
  set sA := √(1 - p ^ 2); set sB := √(1 - q ^ 2); set sC := √(1 - r ^ 2)
  have hsA : 0 < sA := Real.sqrt_pos.mpr (by linarith)
  have hsB : 0 < sB := Real.sqrt_pos.mpr (by linarith)
  have hsC : 0 < sC := Real.sqrt_pos.mpr (by linarith)
  have hsA2 : sA ^ 2 = 1 - p ^ 2 := Real.sq_sqrt (by linarith)
  have hsB2 : sB ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by linarith)
  have hsC2 : sC ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by linarith)
  refine isNice_of_pos_coeffs T hsA hsB hsC rfl rfl rfl (by positivity) (by positivity)
    (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · linarith [sin_bisector_pos p q r sA sC hΔ hsA hsC hsA2 hsC2]
  · linarith [sin_bisector_pos q p r sB sC (by linarith) hsB hsC hsB2 hsC2]
  · linarith [sin_bisector_pos q r p sB sA (by linarith) hsB hsA hsB2 hsA2]
  · linarith [sin_bisector_pos r q p sC sA (by linarith) hsC hsA hsC2 hsA2]
  · linarith [sin_bisector_pos r p q sC sB (by linarith) hsC hsB hsC2 hsB2]
  · linarith [sin_bisector_pos p r q sA sB (by linarith) hsA hsB hsA2 hsB2]

private lemma isNice_of_nonneg_r (T : SphericalTriangle)
    (hp : 0 < ⟪T.B.1, T.C.1⟫) (hr : 0 ≤ ⟪T.A.1, T.B.1⟫)
    (hP : 0 < ⟪T.B.1, T.C.1⟫ - ⟪T.C.1, T.A.1⟫ * ⟪T.A.1, T.B.1⟫)
    (hR : 0 < ⟪T.A.1, T.B.1⟫ - ⟪T.B.1, T.C.1⟫ * ⟪T.C.1, T.A.1⟫) : T.IsNice := by
  obtain ⟨hp2, hq2, hr2⟩ := T.inner_sq_lt_one; have hΔ := T.gramDet_pos
  set p := ⟪T.B.1, T.C.1⟫; set q := ⟪T.C.1, T.A.1⟫; set r := ⟪T.A.1, T.B.1⟫
  set α := √(1 - p ^ 2); set γ := √(1 - r ^ 2)
  have hα : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hγ : 0 < γ := Real.sqrt_pos.mpr (by linarith)
  have hα2 : α ^ 2 = 1 - p ^ 2 := Real.sq_sqrt (by linarith)
  have hγ2 : γ ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by linarith)
  let c0 := if 0 < r then r / (|α + γ * q| + 1) else 1
  let c1 := 1 / (|α * r + γ * p| + 1); let c2 := p / (|α * q + γ| + 1)
  let c5 := (p - q * r) / (|(α * q + γ) - (α + γ * q) * q| + 1)
  let c6 := (r - p * q) / (|(α + γ * q) - (α * q + γ) * q| + 1)
  let ε := min c0 (min (min c1 c2) (min c5 c6))
  have hε : 0 < ε := by
    have hc0 : 0 < c0 := by dsimp [c0]; split_ifs <;> positivity
    dsimp [ε, c1, c2, c5, c6]; positivity
  refine isNice_of_pos_coeffs T (mul_pos hε hα) zero_lt_one (mul_pos hε hγ)
    (xA := r + ε * (α + γ * q)) (xB := 1 + ε * (α * r + γ * p)) (xC := p + ε * (α * q + γ))
    (by ring) (by ring) (by ring) ?_
    (pos_add_mul_of_le_div hε
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    (pos_add_mul_of_le_div hε
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    ?_ ?_ ?_ ?_ ?_ ?_
  · rcases eq_or_lt_of_le hr with hr0 | hrp
    · rw [← hr0, zero_add]
      have hlt := (abs_lt.mp (show |q| < α by nlinarith [abs_nonneg q, sq_abs q, hα])).1
      rw [show γ = 1 by simp [γ, ← hr0], one_mul]; exact mul_pos hε (by linarith)
    · have hc0_eq : c0 = r / (|α + γ * q| + 1) := ite_eq_left_iff.mpr fun h ↦ absurd hrp h
      exact pos_add_mul_of_le_div hε (hc0_eq ▸ min_le_left c0 _)
  · nlinarith [sin_bisector_pos p q r α γ hΔ hα hγ hα2 hγ2]
  · nlinarith [mul_pos (mul_pos hε hγ) hP]
  · nlinarith [mul_pos (mul_pos hε hα) hR]
  · nlinarith [sin_bisector_pos r q p γ α (by nlinarith) hγ hα hγ2 hα2]
  · rw [show p + ε * (α * q + γ) - (r + ε * (α + γ * q)) * q =
      (p - q * r) + ε * ((α * q + γ) - (α + γ * q) * q) by ring]
    exact pos_add_mul_of_le_div hε
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  · rw [show r + ε * (α + γ * q) - (p + ε * (α * q + γ)) * q =
      (r - p * q) + ε * ((α + γ * q) - (α * q + γ) * q) by ring]
    exact pos_add_mul_of_le_div hε
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

private lemma isNice_of_neg_r_pos_zA (T : SphericalTriangle)
    (hp : 0 < ⟪T.B.1, T.C.1⟫) (hq : ⟪T.C.1, T.A.1⟫ < 0) (hr : ⟪T.A.1, T.B.1⟫ < 0)
    (hQ : ⟪T.C.1, T.A.1⟫ - ⟪T.A.1, T.B.1⟫ * ⟪T.B.1, T.C.1⟫ < 0)
    (hR : 0 < ⟪T.A.1, T.B.1⟫ - ⟪T.B.1, T.C.1⟫ * ⟪T.C.1, T.A.1⟫)
    (hzA : 0 < 1 - ⟪T.B.1, T.C.1⟫ ^ 2 - ⟪T.C.1, T.A.1⟫ ^ 2 +
      ⟪T.B.1, T.C.1⟫ * ⟪T.C.1, T.A.1⟫ * ⟪T.A.1, T.B.1⟫) :
    T.IsNice := by
  obtain ⟨hp2, hq2, hr2⟩ := T.inner_sq_lt_one
  have hΔ := T.gramDet_pos
  set p := ⟪T.B.1, T.C.1⟫; set q := ⟪T.C.1, T.A.1⟫; set r := ⟪T.A.1, T.B.1⟫
  set zA := 1 - p ^ 2 - q ^ 2 + p * q * r; set R := r - p * q
  have h1p : 0 < 1 - p ^ 2 := by linarith
  have hR_zAr : 0 < R - zA * r := by nlinarith
  have hpR_zAq : 0 < p * R - zA * q := by nlinarith
  have hzA_pRq : 0 < zA - p * R * q := by nlinarith [mul_pos hp hR]
  let c1 := zA / (|r + q| + 1)
  let c2 := (1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2) / (|q - p * r| + 1)
  let c3 := (R - zA * r) / (|1 - r ^ 2 + p - q * r| + 1)
  let c4 := (p * R - zA * q) / (|p - q * r + 1 - q ^ 2| + 1)
  let c5 := (zA - p * R * q) / (|R| + 1)
  let ε := min (min c1 c2) (min c3 (min c4 c5))
  have hε : 0 < ε := by dsimp [ε, c1, c2, c3, c4, c5]; positivity
  refine isNice_of_pos_coeffs T h1p hε (c := p * r - q + ε) (by linarith)
    (xA := zA + ε * (r + q)) (xB := R + ε * (1 + p)) (xC := p * R + ε * (p + 1))
    (by dsimp [zA]; ring) (by dsimp [R]; ring) (by dsimp [R]; ring)
    (pos_add_mul_of_le_div hε ((min_le_left _ _).trans (min_le_left _ _)))
    (by nlinarith [mul_pos hε (show (0 : ℝ) < 1 + p by linarith)])
    (by nlinarith [mul_pos hp hR, mul_pos hε (show (0 : ℝ) < p + 1 by linarith)])
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [show zA + ε * (r + q) - (R + ε * (1 + p)) * r =
      (1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2) + ε * (q - p * r) by dsimp [zA, R]; ring]
    exact pos_add_mul_of_le_div hε ((min_le_left _ _).trans (min_le_right _ _))
  · rw [show R + ε * (1 + p) - (zA + ε * (r + q)) * r =
      (R - zA * r) + ε * (1 - r ^ 2 + p - q * r) by ring]
    exact pos_add_mul_of_le_div hε ((min_le_right _ _).trans (min_le_left _ _))
  · rw [show R + ε * (1 + p) - (p * R + ε * (p + 1)) * p =
      (1 - p ^ 2) * R + ε * (1 - p ^ 2) by ring]
    nlinarith [mul_pos h1p hR, mul_pos hε h1p]
  · rw [show p * R + ε * (p + 1) - (R + ε * (1 + p)) * p = ε * (1 - p ^ 2) by ring]
    exact mul_pos hε h1p
  · rw [show p * R + ε * (p + 1) - (zA + ε * (r + q)) * q =
      (p * R - zA * q) + ε * (p - q * r + 1 - q ^ 2) by ring]
    exact pos_add_mul_of_le_div hε
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  · rw [show zA + ε * (r + q) - (p * R + ε * (p + 1)) * q =
      (zA - p * R * q) + ε * R by dsimp [R]; ring]
    exact pos_add_mul_of_le_div hε
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

private lemma not_isNice_implies_skewOrdered_longest (T : SphericalTriangle) (hskew : T.IsSkew)
    (hqp : ⟪T.C.1, T.A.1⟫ ≤ ⟪T.B.1, T.C.1⟫) (hqr : ⟪T.C.1, T.A.1⟫ ≤ ⟪T.A.1, T.B.1⟫) :
    SphericalTriangle.IsSkewOrdered T.A T.B T.C ∨
    SphericalTriangle.IsSkewOrdered T.C T.B T.A := by
  obtain ⟨hp2, hq2, hr2⟩ := T.inner_sq_lt_one
  set p := ⟪T.B.1, T.C.1⟫; set q := ⟪T.C.1, T.A.1⟫; set r := ⟪T.A.1, T.B.1⟫
  have hq_neg : q < 0 := by
    by_contra hq_nn; push Not at hq_nn
    exact hskew (T.isNice_of_inner_nonneg (by linarith) hq_nn (by linarith))
  have hq_nonpos : 1 + q - p - r ≤ 0 := by
    by_contra hpos; push Not at hpos
    exact hskew (isNice_of_circumcenter_interior T (by linarith) hpos (by linarith))
  have hq_gt : -1 < q := by by_contra h; push Not at h; nlinarith
  have hp_lt : p < 1 := by by_contra h; push Not at h; nlinarith
  have hr_lt : r < 1 := by by_contra h; push Not at h; nlinarith
  have hpr_pos : 0 < p + r := by linarith
  have hQ_neg : q - r * p < 0 := by
    have : 0 < (1 - p) * (1 - r) := mul_pos (by linarith) (by linarith)
    linarith [show (1 - p) * (1 - r) = (1 + q - p - r) - (q - r * p) by ring]
  have hP_pos : 0 < p - r * q := by
    by_contra hle; push Not at hle; rcases le_or_gt r 0 with hr0 | hrp
    · nlinarith [mul_le_mul_of_nonpos_left hq_gt.le hr0]
    · nlinarith [mul_pos (show (0 : ℝ) < 1 + q by linarith) (show (0 : ℝ) < 1 - r by linarith)]
  have hR_pos : 0 < r - p * q := by
    by_contra hle; push Not at hle; rcases le_or_gt p 0 with hp0 | hpp
    · nlinarith [mul_le_mul_of_nonpos_left hq_gt.le hp0]
    · nlinarith [mul_pos (show (0 : ℝ) < 1 + q by linarith) (show (0 : ℝ) < 1 - p by linarith)]
  have h_one_side : ∀ T' : SphericalTriangle, T'.IsSkew →
      ⟪T'.C.1, T'.A.1⟫ < 0 → 0 < ⟪T'.B.1, T'.C.1⟫ →
      ⟪T'.C.1, T'.A.1⟫ - ⟪T'.A.1, T'.B.1⟫ * ⟪T'.B.1, T'.C.1⟫ < 0 →
      0 < ⟪T'.B.1, T'.C.1⟫ - ⟪T'.A.1, T'.B.1⟫ * ⟪T'.C.1, T'.A.1⟫ →
      0 < ⟪T'.A.1, T'.B.1⟫ - ⟪T'.B.1, T'.C.1⟫ * ⟪T'.C.1, T'.A.1⟫ →
      SphericalTriangle.IsSkewOrdered T'.A T'.B T'.C := by
    intro T' hsk' hq' hp' hQ' hP' hR'
    have hP'' : 0 < ⟪T'.B.1, T'.C.1⟫ - ⟪T'.C.1, T'.A.1⟫ * ⟪T'.A.1, T'.B.1⟫ := by
      linarith [mul_comm ⟪T'.A.1, T'.B.1⟫ ⟪T'.C.1, T'.A.1⟫]
    have hr'_neg : ⟪T'.A.1, T'.B.1⟫ < 0 := by
      by_contra hnn; push Not at hnn; exact hsk' (isNice_of_nonneg_r T' hp' hnn hP'' hR')
    have hzA'_nonpos : 1 - ⟪T'.B.1, T'.C.1⟫ ^ 2 - ⟪T'.C.1, T'.A.1⟫ ^ 2 +
        ⟪T'.B.1, T'.C.1⟫ * ⟪T'.C.1, T'.A.1⟫ * ⟪T'.A.1, T'.B.1⟫ ≤ 0 := by
      by_contra hzA'; push Not at hzA'
      exact hsk' (isNice_of_neg_r_pos_zA T' hp' hq' hr'_neg hQ' hR' hzA')
    exact T'.isSkewOrdered_iff_inner.mpr ⟨hq', hp', hQ', hP', hR', hr'_neg, hzA'_nonpos⟩
  rcases lt_or_ge 0 p with hpp | hp0
  · exact Or.inl (h_one_side T hskew hq_neg hpp hQ_neg hP_pos hR_pos)
  · have hrp : 0 < r := by linarith
    let T' := T.cycle.swapAB
    have hT'_sk : T'.IsSkew := fun hn ↦ hskew (T.isNice_cycle.mp (T.cycle.isNice_swapAB.mp hn))
    have hres : SphericalTriangle.IsSkewOrdered T'.A T'.B T'.C := by
      refine h_one_side T' hT'_sk ?_ ?_ ?_ ?_ ?_ <;>
      · simp only [T', SphericalTriangle.swapAB_A, SphericalTriangle.swapAB_B,
          SphericalTriangle.swapAB_C, SphericalTriangle.cycle_A, SphericalTriangle.cycle_B,
          SphericalTriangle.cycle_C, real_inner_comm T.C.1 T.A.1, real_inner_comm T.B.1 T.C.1,
          real_inner_comm T.A.1 T.B.1]
        dsimp [p, q, r] at *; linarith
    simp only [T', SphericalTriangle.swapAB_A, SphericalTriangle.swapAB_B,
      SphericalTriangle.swapAB_C, SphericalTriangle.cycle_A, SphericalTriangle.cycle_B,
      SphericalTriangle.cycle_C] at hres
    exact Or.inr hres

/-- A spherical triangle $T$ on $S^2$ is skew if and only if, up to a permutation of its vertices
$(A, B, C)$, all seven conditions of `IsSkewOrdered` hold (with the non-strict bound
$|AZ| \ge \pi / 2$ in condition (7)). -/
theorem SphericalTriangle.isSkew_iff_seven_conditions (T : SphericalTriangle) :
    T.IsSkew ↔ T.SatisfiesSkewConditions := by
  rw [T.satisfiesSkewConditions_def]
  constructor
  · intro hskew
    rcases le_total ⟪T.C.1, T.A.1⟫ ⟪T.B.1, T.C.1⟫ with hqp | hpq
    · rcases le_total ⟪T.C.1, T.A.1⟫ ⟪T.A.1, T.B.1⟫ with hqr | hrq
      · rcases not_isNice_implies_skewOrdered_longest T hskew hqp hqr with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))
      · rcases not_isNice_implies_skewOrdered_longest T.cycle
            (fun hn ↦ hskew (T.isNice_cycle.mp hn)) hrq (hrq.trans hqp) with ha | hb
        · simp only [cycle_A, cycle_B, cycle_C] at ha; exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
        · simp only [cycle_A, cycle_B, cycle_C] at hb; exact Or.inr (Or.inl hb)
    · rcases le_total ⟪T.B.1, T.C.1⟫ ⟪T.A.1, T.B.1⟫ with hpr | hrp
      · rcases not_isNice_implies_skewOrdered_longest T.cycle.cycle
            (fun hn ↦ hskew (T.isNice_cycle.mp (T.cycle.isNice_cycle.mp hn))) hpr hpq with ha | hb
        · simp only [cycle_A, cycle_B, cycle_C] at ha
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))
        · simp only [cycle_A, cycle_B, cycle_C] at hb; exact Or.inr (Or.inr (Or.inl hb))
      · rcases not_isNice_implies_skewOrdered_longest T.cycle
            (fun hn ↦ hskew (T.isNice_cycle.mp hn)) (hrp.trans hpq) hrp with ha | hb
        · simp only [cycle_A, cycle_B, cycle_C] at ha; exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
        · simp only [cycle_A, cycle_B, cycle_C] at hb; exact Or.inr (Or.inl hb)
  · rintro (h | h | h | h | h | h)
    · exact isSkew_of_isSkewOrdered T h
    · refine fun hn ↦ isSkew_of_isSkewOrdered T.cycle.cycle.swapAB ?_
        (T.cycle.cycle.isNice_swapAB.mpr (T.cycle.isNice_cycle.mpr (T.isNice_cycle.mpr hn)))
      simpa only [swapAB_A, swapAB_B, swapAB_C, cycle_A, cycle_B, cycle_C] using h
    · refine fun hn ↦ isSkew_of_isSkewOrdered T.swapAB ?_ (T.isNice_swapAB.mpr hn)
      simpa only [swapAB_A, swapAB_B, swapAB_C] using h
    · refine fun hn ↦ isSkew_of_isSkewOrdered T.cycle ?_ (T.isNice_cycle.mpr hn)
      simpa only [cycle_A, cycle_B, cycle_C] using h
    · refine fun hn ↦ isSkew_of_isSkewOrdered T.cycle.cycle ?_
        (T.cycle.isNice_cycle.mpr (T.isNice_cycle.mpr hn))
      simpa only [cycle_A, cycle_B, cycle_C] using h
    · refine fun hn ↦ isSkew_of_isSkewOrdered T.cycle.swapAB ?_
        (T.cycle.isNice_swapAB.mpr (T.isNice_cycle.mpr hn))
      simpa only [swapAB_A, swapAB_B, swapAB_C, cycle_A, cycle_B, cycle_C] using h

end Papers.arxiv_2406_01773
