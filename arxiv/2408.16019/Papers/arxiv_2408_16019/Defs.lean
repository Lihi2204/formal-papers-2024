module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Everett, "A piecewise contractive
   map on triangles", arXiv:2408.16019, https://arxiv.org/abs/2408.16019. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.Topology.Algebra.ContinuousAffineMap

import Mathlib.Analysis.Convex.Between
import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Planar Triangle Line Arrangements, Piecewise Orthogonal Projection, and Fixed Points

Foundational geometric and dynamical objects for the piecewise contractive projection map on
arrangements of three pairwise nonparallel, nonconcurrent lines in $\mathbb{R}^2$, formalized in
standard Lean axioms: Euclidean plane coordinates (`Plane2D`, `pt2`), line-arrangement and
triangle duality (`TriangleArrangement`, `space`, `vertex`, `triangle`, `ofTriangle`, `boundary`,
`lineAt`, `lineCoord`, `interiorAngle`, `lineAngle`), farthest-line orthogonal projection
(`lineProj`, `lineDist`, `projMap`, `orbit`, `fixedSet`, `preimageClosure`, `activeSpace`),
bisector and exterior fixed-point classification (`3 ≤ fixedSet.ncard ≤ 6`), and canonical
isosceles, equilateral, and right-isosceles benchmark arrangements.

## Main declarations

* `Plane2D`, `pt2`, `finrank_plane2D`, `TriangleArrangement`, `TriangleArrangement.space`,
  `TriangleArrangement.interPoint`, `TriangleArrangement.vertex`, `TriangleArrangement.triangle`,
  `TriangleArrangement.ofTriangle`, `TriangleArrangement.edge`, `TriangleArrangement.openEdge`,
  `TriangleArrangement.boundary`, `TriangleArrangement.lineAt`, `TriangleArrangement.lineCoord`.
* `TriangleArrangement.interiorAngle`, `TriangleArrangement.lineAngle`,
  `TriangleArrangement.lineProj`, `TriangleArrangement.lineDist`, `TriangleArrangement.projMap`,
  `TriangleArrangement.orbit`, `TriangleArrangement.IsFixedPt`, `TriangleArrangement.fixedSet`,
  `TriangleArrangement.preimageClosure`, `TriangleArrangement.nonPreimageSpace`,
  `TriangleArrangement.activeSpace`.
* `TriangleArrangement.bisectorPoint`, `TriangleArrangement.exteriorFixedPoint`,
  `TriangleArrangement.fixedSet_finite`, `TriangleArrangement.ncard_fixedSet_le_six`,
  `isoscelesArrangement`, `equilateralArrangement`, `rightIsoscelesArrangement`.

## Source correspondence

* `main.tex` (`\label{sec1}`, lines 62--95):
  - Lines 64--65 ($X$, vertices $A, B, C$, $Q$, $\partial Q \subset X$): `TriangleArrangement`,
    `TriangleArrangement.space`, `TriangleArrangement.vertex`, `TriangleArrangement.triangle`,
    `TriangleArrangement.boundary`, `TriangleArrangement.boundary_subset_space`.
  - `\label{def1}` (lines 66--73, $T : X \to X$, orbits, fixed points, $\Omega$, $X'$):
    `TriangleArrangement.projMap`, `TriangleArrangement.projMap_of_mem_line`,
    `TriangleArrangement.orbit`, `TriangleArrangement.IsFixedPt`, `TriangleArrangement.fixedSet`,
    `TriangleArrangement.preimageClosure`, `TriangleArrangement.nonPreimageSpace`,
    `TriangleArrangement.activeSpace`.
  - Lines 90--95 (bisectors, exterior fixed points, finiteness of $\mathrm{Fix}(T)$):
    `TriangleArrangement.bisectorPoint`, `TriangleArrangement.angle_bisectorPoint_left`,
    `TriangleArrangement.angle_bisectorPoint_right`, `TriangleArrangement.isFixedPt_bisectorPoint`,
    `TriangleArrangement.exists_exteriorFixedPt_of_dist_ne`, `TriangleArrangement.fixedSet_finite`.

## Formalization Notes

None in this foundational section. Line 94 remarks informally "there may exist two other fixed
points for each line, exterior to the boundary of the triangle"; on each single line $L_i$ there is
one interior bisector fixed point and at most one exterior fixed point (when the two adjacent sides
have distinct lengths), so $|\mathrm{Fix}(T) \cap L_i| \le 2$ and $3 \le |\mathrm{Fix}(T)| \le 6$.
-/

public section
noncomputable section

open Affine EuclideanGeometry Module Set
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2408_16019

/-! ### Euclidean plane and coordinate constructors -/

/-- The Euclidean plane $\mathbb{R}^2$ equipped with its standard $L^2$ metric and inner product. -/
abbrev Plane2D : Type := EuclideanSpace ℝ (Fin 2)
/-- Constructs a point $(x, y)$ in the Euclidean plane `Plane2D`. -/
def pt2 (x y : ℝ) : Plane2D := !₂[x, y]
theorem pt2_def (x y : ℝ) : pt2 x y = !₂[x, y] := by rfl
@[simp] theorem pt2_apply_zero (x y : ℝ) : pt2 x y 0 = x := by rfl
@[simp] theorem pt2_apply_one (x y : ℝ) : pt2 x y 1 = y := by rfl
@[simp] theorem pt2_eta (p : Plane2D) : pt2 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
@[simp] theorem pt2_zero : pt2 0 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp] theorem pt2_neg (x y : ℝ) : -pt2 x y = pt2 (-x) (-y) := by ext i; fin_cases i <;> rfl
@[simp] theorem smul_pt2 (c x y : ℝ) : c • pt2 x y = pt2 (c * x) (c * y) := by
  ext i; fin_cases i <;> rfl
@[simp] theorem pt2_add (x₁ y₁ x₂ y₂ : ℝ) : pt2 x₁ y₁ + pt2 x₂ y₂ = pt2 (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> rfl
@[simp] theorem pt2_sub (x₁ y₁ x₂ y₂ : ℝ) : pt2 x₁ y₁ - pt2 x₂ y₂ = pt2 (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> rfl
theorem pt2_vsub (x₁ y₁ x₂ y₂ : ℝ) : pt2 x₁ y₁ -ᵥ pt2 x₂ y₂ = pt2 (x₁ - x₂) (y₁ - y₂) :=
  pt2_sub x₁ y₁ x₂ y₂
theorem pt2_vadd (x₁ y₁ x₂ y₂ : ℝ) : pt2 x₁ y₁ +ᵥ pt2 x₂ y₂ = pt2 (x₁ + x₂) (y₁ + y₂) :=
  pt2_add x₁ y₁ x₂ y₂
@[simp] theorem pt2_eq_iff {x₁ y₁ x₂ y₂ : ℝ} : pt2 x₁ y₁ = pt2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩,
    fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
@[simp] theorem inner_pt2 (x₁ y₁ x₂ y₂ : ℝ) : ⟪pt2 x₁ y₁, pt2 x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
/-- Squared Euclidean norm of `pt2 x y`. -/
theorem norm_sq_pt2 (x y : ℝ) : ‖pt2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
/-- Euclidean norm of `pt2 x y`. -/
theorem norm_pt2 (x y : ℝ) : ‖pt2 x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_pt2]
/-- Squared Euclidean distance between `pt2 x₁ y₁` and `pt2 x₂ y₂`. -/
theorem dist_sq_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, pt2_sub, norm_sq_pt2]
/-- Euclidean distance between `pt2 x₁ y₁` and `pt2 x₂ y₂`. -/
theorem dist_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) = √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm, pt2_sub, norm_pt2]
theorem finrank_plane2D : finrank ℝ Plane2D = 2 := finrank_euclideanSpace_fin

/-! ### Arrangements of three pairwise nonparallel, nonconcurrent lines -/

/-- An arrangement of three pairwise nonparallel, nonconcurrent affine lines in `Plane2D`. -/
@[ext] structure TriangleArrangement where
  /-- The three affine lines $L_0, L_1, L_2$ in `Plane2D`. -/
  line : Fin 3 → AffineSubspace ℝ Plane2D
  /-- Each of the three lines is nonempty. -/
  nonempty_line : ∀ i, (line i : Set Plane2D).Nonempty
  /-- Each of the three lines has $1$-dimensional direction submodule. -/
  finrank_direction : ∀ i, finrank ℝ (line i).direction = 1
  /-- Distinct lines in the arrangement are not parallel. -/
  not_parallel : ∀ ⦃i j⦄, i ≠ j → ¬AffineSubspace.Parallel (line i) (line j)
  /-- The three lines have empty common intersection. -/
  nonconcurrent : (line 0 : Set Plane2D) ∩ (line 1 : Set Plane2D) ∩ (line 2 : Set Plane2D) = ∅

namespace TriangleArrangement

/-- Each line of a `TriangleArrangement` is a nonempty subtype. -/
instance instNonemptyLine (A : TriangleArrangement) (i : Fin 3) : Nonempty (A.line i) :=
  (A.nonempty_line i).to_subtype
/-- Each line direction in `Plane2D` admits orthogonal projections. -/
instance instHasOrthogonalProjectionLine (A : TriangleArrangement) (i : Fin 3) :
    (A.line i).direction.HasOrthogonalProjection := inferInstance

/-- The union space $X = L_0 \cup L_1 \cup L_2 \subset \mathbb{R}^2$ of the arrangement. -/
def space (A : TriangleArrangement) : Set Plane2D := ⋃ i : Fin 3, (A.line i : Set Plane2D)
theorem space_def (A : TriangleArrangement) : A.space = ⋃ i : Fin 3, (A.line i : Set Plane2D) := by
  rfl
@[simp] theorem mem_space_iff {A : TriangleArrangement} {x : Plane2D} :
    x ∈ A.space ↔ ∃ i : Fin 3, x ∈ A.line i := by simp [space]
theorem line_subset_space (A : TriangleArrangement) (i : Fin 3) :
    (A.line i : Set Plane2D) ⊆ A.space :=
  subset_iUnion (fun j : Fin 3 ↦ (A.line j : Set Plane2D)) i

/-- Two lines of `A` fail to be parallel iff their directions (and hence the lines) are distinct. -/
theorem not_parallel_iff (A : TriangleArrangement) (i j : Fin 3) :
    ¬AffineSubspace.Parallel (A.line i) (A.line j) ↔
      A.line i ≠ A.line j ∧ (A.line i).direction ≠ (A.line j).direction := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  have hi : A.line i ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot _).mp (A.nonempty_line i)
  have hj : A.line j ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot _).mp (A.nonempty_line j)
  refine ⟨fun h ↦ ⟨?_, fun hd ↦ h ⟨hd, by simp [hi, hj]⟩⟩, fun ⟨_, hd⟩ ⟨hd', _⟩ ↦ hd hd'⟩
  exact fun hline ↦ h ⟨congrArg AffineSubspace.direction hline, by simp [hi, hj]⟩

/-- The $1$-dimensional directions of two distinct lines in `Plane2D` are complementary. -/
theorem isCompl_direction {A : TriangleArrangement} {i j : Fin 3} (hij : i ≠ j) :
    IsCompl (A.line i).direction (A.line j).direction := by
  set U := (A.line i).direction; set W := (A.line j).direction
  have hU : finrank ℝ U = 1 := A.finrank_direction i
  have hW : finrank ℝ W = 1 := A.finrank_direction j
  have hne : U ≠ W := ((A.not_parallel_iff i j).mp (A.not_parallel hij)).2
  have hinf0 : finrank ℝ (U ⊓ W : Submodule ℝ Plane2D) = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hU ▸ Submodule.finrank_mono inf_le_left) with
      h0 | h1
    · exact h0
    · exact (hne ((Submodule.eq_of_le_of_finrank_eq inf_le_left (h1.trans hU.symm)).symm.trans
        (Submodule.eq_of_le_of_finrank_eq inf_le_right (h1.trans hW.symm)))).elim
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hp : finrank ℝ Plane2D = 2 := finrank_plane2D
  exact ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hinf0),
    codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq (by omega))⟩

/-- Any two distinct lines of `A` intersect in a singleton. -/
theorem exists_inter_eq_singleton {A : TriangleArrangement} {j k : Fin 3} (hjk : j ≠ k) :
    ∃ p : Plane2D, (A.line j : Set Plane2D) ∩ (A.line k : Set Plane2D) = {p} :=
  AffineSubspace.inter_eq_singleton_of_nonempty_of_isCompl (A.nonempty_line j) (A.nonempty_line k)
    (A.isCompl_direction hjk)
/-- The unique intersection point of two distinct lines `A.line j` and `A.line k`. -/
def interPoint (A : TriangleArrangement) (j k : Fin 3) (hjk : j ≠ k) : Plane2D :=
  (A.exists_inter_eq_singleton hjk).choose
theorem inter_line_eq_singleton_interPoint (A : TriangleArrangement) {j k : Fin 3} (hjk : j ≠ k) :
    (A.line j : Set Plane2D) ∩ (A.line k : Set Plane2D) = {A.interPoint j k hjk} :=
  (A.exists_inter_eq_singleton hjk).choose_spec
theorem interPoint_mem_left (A : TriangleArrangement) {j k : Fin 3} (hjk : j ≠ k) :
    A.interPoint j k hjk ∈ A.line j :=
  ((A.inter_line_eq_singleton_interPoint hjk).symm ▸ mem_singleton _).1
theorem interPoint_mem_right (A : TriangleArrangement) {j k : Fin 3} (hjk : j ≠ k) :
    A.interPoint j k hjk ∈ A.line k :=
  ((A.inter_line_eq_singleton_interPoint hjk).symm ▸ mem_singleton _).2
theorem eq_interPoint_of_mem {A : TriangleArrangement} {j k : Fin 3} (hjk : j ≠ k) {p : Plane2D}
    (hj : p ∈ A.line j) (hk : p ∈ A.line k) : p = A.interPoint j k hjk := by
  have hp : p ∈ (A.line j : Set Plane2D) ∩ (A.line k : Set Plane2D) := ⟨hj, hk⟩
  rwa [A.inter_line_eq_singleton_interPoint hjk, mem_singleton_iff] at hp
theorem interPoint_symm (A : TriangleArrangement) {j k : Fin 3} (hjk : j ≠ k) :
    A.interPoint k j hjk.symm = A.interPoint j k hjk :=
  A.eq_interPoint_of_mem hjk (A.interPoint_mem_right hjk.symm) (A.interPoint_mem_left hjk.symm)

/-- Cyclic index distinctness `i + 1 ≠ i + 2` in `Fin 3`. -/
theorem succ_one_ne_succ_two (i : Fin 3) : i + 1 ≠ i + 2 :=
  (by decide : ∀ m : Fin 3, m + 1 ≠ m + 2) i
/-- Opposite-vertex indexing: `A.vertex i` is the unique intersection point of `A.line (i + 1)`
and `A.line (i + 2)`. -/
def vertex (A : TriangleArrangement) (i : Fin 3) : Plane2D :=
  A.interPoint (i + 1) (i + 2) (succ_one_ne_succ_two i)
theorem vertex_def (A : TriangleArrangement) (i : Fin 3) :
    A.vertex i = A.interPoint (i + 1) (i + 2) (succ_one_ne_succ_two i) := by rfl
/-- Whenever `i, j, k` are pairwise distinct in `Fin 3`, `A.line j ∩ A.line k = {A.vertex i}`. -/
theorem inter_line_eq_singleton_vertex {A : TriangleArrangement} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (A.line j : Set Plane2D) ∩ (A.line k : Set Plane2D) = {A.vertex i} := by
  rcases (by decide : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (b = a + 1 ∧ c = a + 2) ∨ (b = a + 2 ∧ c = a + 1)) i j k hij hik hjk with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact A.inter_line_eq_singleton_interPoint (succ_one_ne_succ_two i)
  · rw [inter_comm]; exact A.inter_line_eq_singleton_interPoint (succ_one_ne_succ_two i)
/-- Equivalently, if `{i, j, k} = Finset.univ`, then `A.line j ∩ A.line k = {A.vertex i}`. -/
theorem inter_line_eq_singleton_vertex_of_univ {A : TriangleArrangement} {i j k : Fin 3}
    (huniv : ({i, j, k} : Finset (Fin 3)) = Finset.univ) :
    (A.line j : Set Plane2D) ∩ (A.line k : Set Plane2D) = {A.vertex i} := by
  have hd := (by decide : ∀ a b c : Fin 3, ({a, b, c} : Finset (Fin 3)) = Finset.univ →
    a ≠ b ∧ a ≠ c ∧ b ≠ c) i j k huniv
  exact A.inter_line_eq_singleton_vertex hd.1 hd.2.1 hd.2.2
theorem interPoint_eq_vertex (A : TriangleArrangement) {j k : Fin 3} (hjk : j ≠ k) :
    A.interPoint j k hjk = A.vertex (-(j + k)) := by
  have hd := (by decide : ∀ b c : Fin 3, b ≠ c → -(b + c) ≠ b ∧ -(b + c) ≠ c) j k hjk
  have hinter := A.inter_line_eq_singleton_vertex hd.1 hd.2 hjk
  rw [A.inter_line_eq_singleton_interPoint hjk] at hinter
  exact singleton_eq_singleton_iff.mp hinter
theorem eq_vertex_of_mem_lines {A : TriangleArrangement} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {p : Plane2D}
    (hj : p ∈ A.line j) (hk : p ∈ A.line k) : p = A.vertex i := by
  have hp : p ∈ (A.line j : Set Plane2D) ∩ (A.line k : Set Plane2D) := ⟨hj, hk⟩
  rwa [A.inter_line_eq_singleton_vertex hij hik hjk, mem_singleton_iff] at hp
/-- Incidence characterization: `A.vertex i` lies on `A.line j` if and only if `j ≠ i`. -/
@[simp] theorem vertex_mem_line {A : TriangleArrangement} {i j : Fin 3} :
    A.vertex i ∈ A.line j ↔ j ≠ i := by
  have h1 := A.interPoint_mem_left (succ_one_ne_succ_two i)
  have h2 := A.interPoint_mem_right (succ_one_ne_succ_two i)
  refine ⟨fun hji hjeq ↦ ?_, fun hjne ↦ ?_⟩
  · subst hjeq
    have hall : A.vertex j ∈
        (A.line 0 : Set Plane2D) ∩ (A.line 1 : Set Plane2D) ∩ (A.line 2 : Set Plane2D) := by
      fin_cases j
      · exact ⟨⟨hji, h1⟩, h2⟩
      · exact ⟨⟨h2, hji⟩, h1⟩
      · exact ⟨⟨h1, h2⟩, hji⟩
    rw [A.nonconcurrent] at hall; exact hall
  · rcases (by decide : ∀ a b : Fin 3, b ≠ a → b = a + 1 ∨ b = a + 2) i j hjne with rfl | rfl
    · exact h1
    · exact h2
theorem vertex_mem_space (A : TriangleArrangement) (i : Fin 3) : A.vertex i ∈ A.space :=
  A.line_subset_space (i + 1) (vertex_mem_line.mpr ((by decide : ∀ m : Fin 3, m + 1 ≠ m) i))
/-- The three vertices of a `TriangleArrangement` are pairwise distinct. -/
theorem vertex_injective (A : TriangleArrangement) : Function.Injective A.vertex := by
  intro i j hij; by_contra hne
  have hmem : A.vertex j ∈ A.line i := vertex_mem_line.mpr hne
  rw [← hij] at hmem; exact (vertex_mem_line.mp hmem) rfl
@[simp] theorem vertex_eq_vertex_iff {A : TriangleArrangement} {i j : Fin 3} :
    A.vertex i = A.vertex j ↔ i = j := A.vertex_injective.eq_iff
theorem vertex_ne_vertex {A : TriangleArrangement} {i j : Fin 3} (hij : i ≠ j) :
    A.vertex i ≠ A.vertex j := A.vertex_injective.ne hij
/-- Each line `A.line i` is the affine span of `A.vertex (i + 1)` and `A.vertex (i + 2)`. -/
theorem line_eq_affineSpan (A : TriangleArrangement) (i : Fin 3) :
    A.line i = line[ℝ, A.vertex (i + 1), A.vertex (i + 2)] := by
  have hp : A.vertex (i + 1) ∈ A.line i :=
    vertex_mem_line.mpr ((by decide : ∀ m : Fin 3, m ≠ m + 1) i)
  have hq : A.vertex (i + 2) ∈ A.line i :=
    vertex_mem_line.mpr ((by decide : ∀ m : Fin 3, m ≠ m + 2) i)
  have hpq := A.vertex_ne_vertex (succ_one_ne_succ_two i)
  have hfin : finrank ℝ line[ℝ, A.vertex (i + 1), A.vertex (i + 2)].direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair_rev]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq.symm)
  have hdir := Submodule.eq_of_le_of_finrank_eq
    (AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hp hq))
    (hfin.trans (A.finrank_direction i).symm)
  exact ((AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ _ _) hp).mpr
    hdir).symm
theorem direction_line_eq_span (A : TriangleArrangement) (i : Fin 3) :
    (A.line i).direction = ℝ ∙ (A.vertex (i + 2) -ᵥ A.vertex (i + 1)) := by
  rw [A.line_eq_affineSpan i, direction_affineSpan, vectorSpan_pair_rev]
/-- The three vertices of a `TriangleArrangement` are affinely independent in `Plane2D`. -/
theorem affineIndependent_vertex (A : TriangleArrangement) : AffineIndependent ℝ A.vertex := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ A.vertex 0, Fintype.linearIndependent_iff]
  intro g hg i
  let i₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩; let i₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
  have hsum : g i₁ • (A.vertex 1 -ᵥ A.vertex 0) + g i₂ • (A.vertex 2 -ᵥ A.vertex 0) = 0 := by
    have hsub : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i₁, i₂} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp [i₁, i₂] at hx ⊢
    rwa [hsub, Finset.sum_pair (by decide : i₁ ≠ i₂)] at hg
  have hv1_mem : A.vertex 1 -ᵥ A.vertex 0 ∈ (A.line 2).direction :=
    AffineSubspace.vsub_mem_direction (by simp) (by simp)
  have hg2 : g i₂ = 0 := by
    by_contra hne; have h1 := eq_neg_of_add_eq_zero_right hsum
    have hv2_eq : A.vertex 2 -ᵥ A.vertex 0 = (-((g i₂)⁻¹ * g i₁)) • (A.vertex 1 -ᵥ A.vertex 0) := by
      rw [← inv_smul_smul₀ hne (A.vertex 2 -ᵥ A.vertex 0), h1, smul_neg, smul_smul, neg_smul]
    have hmem2 := AffineSubspace.vadd_mem_of_mem_direction
      (hv2_eq ▸ Submodule.smul_mem _ _ hv1_mem) (by simp : A.vertex 0 ∈ A.line 2)
    rw [vsub_vadd] at hmem2; exact (vertex_mem_line.mp hmem2) rfl
  rw [hg2, zero_smul, add_zero] at hsum
  have hg1 : g i₁ = 0 :=
    (smul_eq_zero.mp hsum).resolve_right (vsub_ne_zero.mpr (A.vertex_ne_vertex (by decide)))
  rcases i with ⟨x, hx⟩; fin_cases x
  · exact (hx rfl).elim
  · exact hg1
  · exact hg2
/-- The Euclidean triangle $Q = \triangle ABC$ formed by the three intersection vertices of `A`. -/
def triangle (A : TriangleArrangement) : Affine.Triangle ℝ Plane2D :=
  ⟨A.vertex, A.affineIndependent_vertex⟩
theorem triangle_def (A : TriangleArrangement) :
    A.triangle = ⟨A.vertex, A.affineIndependent_vertex⟩ := by rfl
@[simp] theorem triangle_points (A : TriangleArrangement) : A.triangle.points = A.vertex := by rfl
/-- Any three distinct vertices of `A` are non-collinear. -/
theorem not_collinear_vertices {A : TriangleArrangement} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬Collinear ℝ ({A.vertex i, A.vertex j, A.vertex k} : Set Plane2D) := by
  have hset : ({A.vertex i, A.vertex j, A.vertex k} : Set Plane2D) = range A.vertex := by
    ext p; simp only [mem_insert_iff, mem_singleton_iff, mem_range]
    refine ⟨by rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩, fun ⟨m, hm⟩ ↦ ?_⟩; subst hm
    rcases (by decide : ∀ a b c m : Fin 3, a ≠ b → a ≠ c → b ≠ c → m = a ∨ m = b ∨ m = c)
      i j k m hij hik hjk with rfl | rfl | rfl <;> simp
  rw [hset, collinear_iff_finrank_le_one,
    A.affineIndependent_vertex.finrank_vectorSpan (Fintype.card_fin 3)]; omega
private theorem not_range_triangle_subset_line (T : Affine.Triangle ℝ Plane2D)
    {p q : Plane2D} (hpq : p ≠ q) (hsub : range T.points ⊆ (line[ℝ, p, q] : Set Plane2D)) :
    False := by
  have hle := Submodule.finrank_mono
    (direction_affineSpan ℝ (range T.points) ▸ AffineSubspace.direction_le (affineSpan_le.mpr hsub))
  have h2 := T.independent.finrank_vectorSpan (Fintype.card_fin 3)
  have h1 : finrank ℝ line[ℝ, p, q].direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair_rev,
      finrank_span_singleton (vsub_ne_zero.mpr hpq.symm)]
  omega
private theorem ofTriangle_inter_aux (T : Affine.Triangle ℝ Plane2D) (i : Fin 3) :
    (line[ℝ, T.points (i + 2), T.points i] : Set Plane2D) ∩
      (line[ℝ, T.points i, T.points (i + 1)] : Set Plane2D) = {T.points i} := by
  refine Subset.antisymm (fun p ⟨hp1, hp2⟩ ↦ ?_) (singleton_subset_iff.mpr
    ⟨right_mem_affineSpan_pair ℝ _ _, left_mem_affineSpan_pair ℝ _ _⟩)
  rw [mem_singleton_iff]; by_contra hne
  have hi2 := T.independent.injective.ne ((by decide : ∀ m : Fin 3, m + 2 ≠ m) i)
  have hi1 := T.independent.injective.ne ((by decide : ∀ m : Fin 3, m ≠ m + 1) i)
  have hd1 : line[ℝ, p, T.points i].direction = line[ℝ, T.points (i + 2), T.points i].direction :=
    Submodule.eq_of_le_of_finrank_eq
      (AffineSubspace.direction_le
        (affineSpan_pair_le_of_mem_of_mem hp1 (right_mem_affineSpan_pair ℝ _ _)))
      (by rw [direction_affineSpan, vectorSpan_pair_rev,
            finrank_span_singleton (vsub_ne_zero.mpr (Ne.symm hne)), direction_affineSpan,
            vectorSpan_pair_rev, finrank_span_singleton (vsub_ne_zero.mpr hi2.symm)])
  have hd2 : line[ℝ, p, T.points i].direction = line[ℝ, T.points i, T.points (i + 1)].direction :=
    Submodule.eq_of_le_of_finrank_eq
      (AffineSubspace.direction_le
        (affineSpan_pair_le_of_mem_of_mem hp2 (left_mem_affineSpan_pair ℝ _ _)))
      (by rw [direction_affineSpan, vectorSpan_pair_rev,
            finrank_span_singleton (vsub_ne_zero.mpr (Ne.symm hne)), direction_affineSpan,
            vectorSpan_pair_rev, finrank_span_singleton (vsub_ne_zero.mpr hi1.symm)])
  have heq := (AffineSubspace.eq_iff_direction_eq_of_mem
    (right_mem_affineSpan_pair ℝ (T.points (i + 2)) (T.points i))
    (left_mem_affineSpan_pair ℝ (T.points i) (T.points (i + 1)))).mpr (hd1.symm.trans hd2)
  refine not_range_triangle_subset_line T hi2 ?_; rintro _ ⟨m, rfl⟩
  rcases (by decide : ∀ a m : Fin 3, m = a ∨ m = a + 1 ∨ m = a + 2) i m with rfl | rfl | rfl
  · exact right_mem_affineSpan_pair ℝ _ _
  · rw [heq]; exact right_mem_affineSpan_pair ℝ _ _
  · exact left_mem_affineSpan_pair ℝ _ _
/-- Constructs a `TriangleArrangement` from any non-degenerate Euclidean triangle `T` in `Plane2D`
by taking `line i` to be `affineSpan ℝ {T.points (i + 1), T.points (i + 2)}`. -/
def ofTriangle (T : Affine.Triangle ℝ Plane2D) : TriangleArrangement where
  line i := line[ℝ, T.points (i + 1), T.points (i + 2)]
  nonempty_line i := ⟨T.points (i + 1), left_mem_affineSpan_pair ℝ _ _⟩
  finrank_direction i := by
    rw [direction_affineSpan, vectorSpan_pair_rev]
    exact finrank_span_singleton
      (vsub_ne_zero.mpr (T.independent.injective.ne (succ_one_ne_succ_two i).symm))
  not_parallel := by
    intro i j hij hpar; set k : Fin 3 := -(i + j)
    have hki : T.points k ∈ line[ℝ, T.points (i + 1), T.points (i + 2)] := by
      rcases (by decide : ∀ a b : Fin 3, a ≠ b → -(a + b) = a + 1 ∨ -(a + b) = a + 2)
        i j hij with h1 | h2
      · change T.points (-(i + j)) ∈ _; rw [h1]; exact left_mem_affineSpan_pair ℝ _ _
      · change T.points (-(i + j)) ∈ _; rw [h2]; exact right_mem_affineSpan_pair ℝ _ _
    have hkj : T.points k ∈ line[ℝ, T.points (j + 1), T.points (j + 2)] := by
      rcases (by decide : ∀ a b : Fin 3, a ≠ b → -(a + b) = b + 1 ∨ -(a + b) = b + 2)
        i j hij with h1 | h2
      · change T.points (-(i + j)) ∈ _; rw [h1]; exact left_mem_affineSpan_pair ℝ _ _
      · change T.points (-(i + j)) ∈ _; rw [h2]; exact right_mem_affineSpan_pair ℝ _ _
    have heq := (AffineSubspace.eq_iff_direction_eq_of_mem hki hkj).mpr hpar.direction_eq
    refine not_range_triangle_subset_line T (T.independent.injective.ne (succ_one_ne_succ_two i)) ?_
    rintro _ ⟨m, rfl⟩
    rcases (by decide : ∀ a b m : Fin 3, a ≠ b →
      m = a + 1 ∨ m = a + 2 ∨ m = b + 1 ∨ m = b + 2) i j m hij with rfl | rfl | rfl | rfl
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
    · rw [heq]; exact left_mem_affineSpan_pair ℝ _ _
    · rw [heq]; exact right_mem_affineSpan_pair ℝ _ _
  nonconcurrent := by
    rw [eq_empty_iff_forall_notMem]; rintro p ⟨⟨hp0, hp1⟩, hp2⟩
    have hp_mem : p ∈ (line[ℝ, T.points (0 + 2), T.points 0] : Set Plane2D) ∩
        (line[ℝ, T.points 0, T.points (0 + 1)] : Set Plane2D) := ⟨hp1, hp2⟩
    rw [ofTriangle_inter_aux T 0, mem_singleton_iff] at hp_mem
    have h01 : T.points 0 ∈ (line[ℝ, T.points (1 + 2), T.points 1] : Set Plane2D) ∩
        (line[ℝ, T.points 1, T.points (1 + 1)] : Set Plane2D) := ⟨hp_mem ▸ hp2, hp_mem ▸ hp0⟩
    rw [ofTriangle_inter_aux T 1, mem_singleton_iff] at h01
    exact T.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1) h01
@[simp] theorem ofTriangle_line (T : Affine.Triangle ℝ Plane2D) (i : Fin 3) :
    (ofTriangle T).line i = line[ℝ, T.points (i + 1), T.points (i + 2)] := by rfl
@[simp] theorem ofTriangle_vertex_apply (T : Affine.Triangle ℝ Plane2D) (i : Fin 3) :
    (ofTriangle T).vertex i = T.points i := by
  symm; refine (ofTriangle T).eq_vertex_of_mem_lines
    ((by decide : ∀ m : Fin 3, m ≠ m + 1) i) ((by decide : ∀ m : Fin 3, m ≠ m + 2) i)
    (succ_one_ne_succ_two i) ?_ ?_
  · rw [ofTriangle_line, (by decide : ∀ m : Fin 3, m + 1 + 2 = m) i]
    exact right_mem_affineSpan_pair ℝ (T.points (i + 1 + 1)) (T.points i)
  · rw [ofTriangle_line, (by decide : ∀ m : Fin 3, m + 2 + 1 = m) i]
    exact left_mem_affineSpan_pair ℝ (T.points i) (T.points (i + 2 + 2))
@[simp] theorem ofTriangle_vertex (T : Affine.Triangle ℝ Plane2D) :
    (ofTriangle T).vertex = T.points := funext (ofTriangle_vertex_apply T)
@[simp] theorem ofTriangle_triangle (A : TriangleArrangement) : ofTriangle A.triangle = A := by
  ext i p; simp [← A.line_eq_affineSpan i]
@[simp] theorem triangle_ofTriangle (T : Affine.Triangle ℝ Plane2D) :
    (ofTriangle T).triangle = T := by ext i; simp

/-! ### Edges, boundary, and 1D affine parameterization of arrangement lines -/

/-- Length of the triangle side opposite `A.vertex i`. -/
def sideLength (A : TriangleArrangement) (i : Fin 3) : ℝ :=
  dist (A.vertex (i + 1)) (A.vertex (i + 2))
theorem sideLength_def (A : TriangleArrangement) (i : Fin 3) :
    A.sideLength i = dist (A.vertex (i + 1)) (A.vertex (i + 2)) := by rfl
theorem sideLength_pos (A : TriangleArrangement) (i : Fin 3) : 0 < A.sideLength i :=
  dist_pos.mpr (A.vertex_ne_vertex (succ_one_ne_succ_two i))
theorem sideLength_ne_zero (A : TriangleArrangement) (i : Fin 3) : A.sideLength i ≠ 0 :=
  (A.sideLength_pos i).ne'
/-- Closed triangle edge opposite `A.vertex i`: `[A.vertex (i + 1) -[ℝ] A.vertex (i + 2)]`. -/
def edge (A : TriangleArrangement) (i : Fin 3) : Set Plane2D :=
  segment ℝ (A.vertex (i + 1)) (A.vertex (i + 2))
theorem edge_def (A : TriangleArrangement) (i : Fin 3) :
    A.edge i = segment ℝ (A.vertex (i + 1)) (A.vertex (i + 2)) := by rfl
/-- Open triangle edge opposite `A.vertex i`. -/
def openEdge (A : TriangleArrangement) (i : Fin 3) : Set Plane2D :=
  openSegment ℝ (A.vertex (i + 1)) (A.vertex (i + 2))
theorem openEdge_def (A : TriangleArrangement) (i : Fin 3) :
    A.openEdge i = openSegment ℝ (A.vertex (i + 1)) (A.vertex (i + 2)) := by rfl
/-- The triangle boundary $\partial Q = \bigcup_{i=0}^2 \mathrm{edge}_i$. -/
def boundary (A : TriangleArrangement) : Set Plane2D := ⋃ i : Fin 3, A.edge i
theorem boundary_def (A : TriangleArrangement) : A.boundary = ⋃ i : Fin 3, A.edge i := by rfl
@[simp] theorem mem_boundary_iff {A : TriangleArrangement} {x : Plane2D} :
    x ∈ A.boundary ↔ ∃ i : Fin 3, x ∈ A.edge i := by simp [boundary]
theorem openEdge_subset_edge (A : TriangleArrangement) (i : Fin 3) : A.openEdge i ⊆ A.edge i :=
  openSegment_subset_segment ℝ _ _
theorem edge_subset_line (A : TriangleArrangement) (i : Fin 3) :
    A.edge i ⊆ (A.line i : Set Plane2D) := by
  rw [edge, segment_eq_image_lineMap, A.line_eq_affineSpan i]
  rintro _ ⟨t, _, rfl⟩; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
theorem openEdge_subset_line (A : TriangleArrangement) (i : Fin 3) :
    A.openEdge i ⊆ (A.line i : Set Plane2D) :=
  (A.openEdge_subset_edge i).trans (A.edge_subset_line i)
theorem edge_subset_boundary (A : TriangleArrangement) (i : Fin 3) : A.edge i ⊆ A.boundary :=
  subset_iUnion A.edge i
theorem openEdge_subset_boundary (A : TriangleArrangement) (i : Fin 3) :
    A.openEdge i ⊆ A.boundary := (A.openEdge_subset_edge i).trans (A.edge_subset_boundary i)
/-- The triangle boundary $\partial Q$ is contained in the arrangement space $X$. -/
theorem boundary_subset_space (A : TriangleArrangement) : A.boundary ⊆ A.space :=
  iUnion_mono A.edge_subset_line
theorem left_vertex_mem_edge (A : TriangleArrangement) (i : Fin 3) :
    A.vertex (i + 1) ∈ A.edge i := left_mem_segment ℝ _ _
theorem right_vertex_mem_edge (A : TriangleArrangement) (i : Fin 3) :
    A.vertex (i + 2) ∈ A.edge i := right_mem_segment ℝ _ _
theorem vertex_mem_boundary (A : TriangleArrangement) (i : Fin 3) : A.vertex i ∈ A.boundary :=
  mem_boundary_iff.mpr ⟨i + 2, by
    simpa [(by decide : ∀ m : Fin 3, m + 2 + 1 = m) i] using A.left_vertex_mem_edge (i + 2)⟩
/-- Affine parameterization `t ↦ AffineMap.lineMap (A.vertex (i + 1)) (A.vertex (i + 2)) t` of
`A.line i`. -/
def lineAt (A : TriangleArrangement) (i : Fin 3) (t : ℝ) : Plane2D :=
  AffineMap.lineMap (A.vertex (i + 1)) (A.vertex (i + 2)) t
theorem lineAt_def (A : TriangleArrangement) (i : Fin 3) (t : ℝ) :
    A.lineAt i t = AffineMap.lineMap (A.vertex (i + 1)) (A.vertex (i + 2)) t := by rfl
@[simp] theorem lineAt_zero (A : TriangleArrangement) (i : Fin 3) :
    A.lineAt i 0 = A.vertex (i + 1) := AffineMap.lineMap_apply_zero _ _
@[simp] theorem lineAt_one (A : TriangleArrangement) (i : Fin 3) :
    A.lineAt i 1 = A.vertex (i + 2) := AffineMap.lineMap_apply_one _ _
@[simp] theorem lineAt_mem_line (A : TriangleArrangement) (i : Fin 3) (t : ℝ) :
    A.lineAt i t ∈ A.line i := by
  rw [A.line_eq_affineSpan i]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
/-- Distance scaling along `A.lineAt i`: pairwise distances equal `|s - t| * A.sideLength i`. -/
theorem dist_lineAt (A : TriangleArrangement) (i : Fin 3) (s t : ℝ) :
    dist (A.lineAt i s) (A.lineAt i t) = |s - t| * A.sideLength i := by
  rw [lineAt, lineAt, dist_eq_norm, AffineMap.lineMap_apply_module',
    AffineMap.lineMap_apply_module', add_sub_add_right_eq_sub, ← sub_smul, norm_smul,
    Real.norm_eq_abs, sideLength, dist_comm, dist_eq_norm]
/-- Orthogonal coordinate functional along `A.line i`, inverse to `A.lineAt i` on `A.line i`. -/
def lineCoord (A : TriangleArrangement) (i : Fin 3) (x : Plane2D) : ℝ :=
  ⟪x -ᵥ A.vertex (i + 1), A.vertex (i + 2) -ᵥ A.vertex (i + 1)⟫ / A.sideLength i ^ 2
theorem lineCoord_def (A : TriangleArrangement) (i : Fin 3) (x : Plane2D) :
    A.lineCoord i x =
      ⟪x -ᵥ A.vertex (i + 1), A.vertex (i + 2) -ᵥ A.vertex (i + 1)⟫ / A.sideLength i ^ 2 := by rfl
@[simp] theorem lineCoord_lineAt (A : TriangleArrangement) (i : Fin 3) (t : ℝ) :
    A.lineCoord i (A.lineAt i t) = t := by
  have hsq : A.sideLength i ^ 2 ≠ 0 := pow_ne_zero 2 (A.sideLength_ne_zero i)
  have hnorm : ⟪A.vertex (i + 2) - A.vertex (i + 1), A.vertex (i + 2) - A.vertex (i + 1)⟫ =
      A.sideLength i ^ 2 := by
    rw [real_inner_self_eq_norm_sq, sideLength, dist_comm, dist_eq_norm]
  rw [lineCoord, lineAt, AffineMap.lineMap_apply_module', vsub_eq_sub, vsub_eq_sub,
    add_sub_cancel_right, real_inner_smul_left, hnorm, mul_div_cancel_right₀ t hsq]
theorem lineAt_injective (A : TriangleArrangement) (i : Fin 3) :
    Function.Injective (A.lineAt i) := Function.LeftInverse.injective (A.lineCoord_lineAt i)
@[simp] theorem lineAt_eq_lineAt_iff {A : TriangleArrangement} {i : Fin 3} {s t : ℝ} :
    A.lineAt i s = A.lineAt i t ↔ s = t := (A.lineAt_injective i).eq_iff
@[simp] theorem lineCoord_vertex_succ_one (A : TriangleArrangement) (i : Fin 3) :
    A.lineCoord i (A.vertex (i + 1)) = 0 := by simpa using A.lineCoord_lineAt i 0
@[simp] theorem lineCoord_vertex_succ_two (A : TriangleArrangement) (i : Fin 3) :
    A.lineCoord i (A.vertex (i + 2)) = 1 := by simpa using A.lineCoord_lineAt i 1
theorem exists_lineAt_of_mem_line {A : TriangleArrangement} {i : Fin 3} {x : Plane2D}
    (hx : x ∈ A.line i) : ∃ t : ℝ, A.lineAt i t = x := by
  have hdir : x -ᵥ A.vertex (i + 1) ∈ (A.line i).direction :=
    AffineSubspace.vsub_mem_direction hx
      (vertex_mem_line.mpr ((by decide : ∀ m : Fin 3, m ≠ m + 1) i))
  rw [A.direction_line_eq_span i, Submodule.mem_span_singleton] at hdir
  rcases hdir with ⟨t, ht⟩
  exact ⟨t, by rw [lineAt, AffineMap.lineMap_apply, ht, vsub_vadd]⟩
@[simp] theorem range_lineAt (A : TriangleArrangement) (i : Fin 3) :
    range (A.lineAt i) = (A.line i : Set Plane2D) := by
  ext x; exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ A.lineAt_mem_line i t, fun hx ↦ A.exists_lineAt_of_mem_line hx⟩
theorem lineAt_lineCoord {A : TriangleArrangement} {i : Fin 3} {x : Plane2D}
    (hx : x ∈ A.line i) : A.lineAt i (A.lineCoord i x) = x := by
  rcases A.exists_lineAt_of_mem_line hx with ⟨t, rfl⟩; rw [A.lineCoord_lineAt i t]
theorem dist_eq_abs_lineCoord_sub_mul_sideLength {A : TriangleArrangement} {i : Fin 3}
    {x y : Plane2D} (hx : x ∈ A.line i) (hy : y ∈ A.line i) :
    dist x y = |A.lineCoord i x - A.lineCoord i y| * A.sideLength i := by
  conv_lhs => rw [← A.lineAt_lineCoord hx, ← A.lineAt_lineCoord hy]
  exact A.dist_lineAt i _ _
theorem continuous_lineAt (A : TriangleArrangement) (i : Fin 3) : Continuous (A.lineAt i) :=
  AffineMap.lineMap_continuous
theorem continuous_lineCoord (A : TriangleArrangement) (i : Fin 3) :
    Continuous (A.lineCoord i) := by unfold lineCoord; fun_prop
@[simp] theorem lineAt_mem_edge_iff {A : TriangleArrangement} {i : Fin 3} {t : ℝ} :
    A.lineAt i t ∈ A.edge i ↔ t ∈ Icc (0 : ℝ) 1 := by
  rw [edge, segment_eq_image_lineMap]
  exact ⟨fun ⟨s, hs, hst⟩ ↦ A.lineAt_injective i hst.symm ▸ hs, fun ht ↦ ⟨t, ht, rfl⟩⟩
@[simp] theorem lineAt_mem_openEdge_iff {A : TriangleArrangement} {i : Fin 3} {t : ℝ} :
    A.lineAt i t ∈ A.openEdge i ↔ t ∈ Ioo (0 : ℝ) 1 := by
  rw [openEdge, openSegment_eq_image_lineMap]
  exact ⟨fun ⟨s, hs, hst⟩ ↦ A.lineAt_injective i hst.symm ▸ hs, fun ht ↦ ⟨t, ht, rfl⟩⟩
theorem mem_edge_iff_of_mem_line {A : TriangleArrangement} {i : Fin 3} {x : Plane2D}
    (hx : x ∈ A.line i) : x ∈ A.edge i ↔ A.lineCoord i x ∈ Icc (0 : ℝ) 1 := by
  conv_lhs => rw [← A.lineAt_lineCoord hx]
  exact A.lineAt_mem_edge_iff
theorem mem_openEdge_iff_of_mem_line {A : TriangleArrangement} {i : Fin 3} {x : Plane2D}
    (hx : x ∈ A.line i) : x ∈ A.openEdge i ↔ A.lineCoord i x ∈ Ioo (0 : ℝ) 1 := by
  conv_lhs => rw [← A.lineAt_lineCoord hx]
  exact A.lineAt_mem_openEdge_iff
/-- The intersection of `A.line i` with $\partial Q$ is precisely `A.edge i`. -/
@[simp] theorem line_inter_boundary (A : TriangleArrangement) (i : Fin 3) :
    (A.line i : Set Plane2D) ∩ A.boundary = A.edge i := by
  refine Subset.antisymm ?_ (subset_inter (A.edge_subset_line i) (A.edge_subset_boundary i))
  rintro x ⟨hxi, hxb⟩; rcases mem_boundary_iff.mp hxb with ⟨j, hxj⟩
  by_cases hij : j = i; · exact hij ▸ hxj
  · have hxj_line : x ∈ A.line j := A.edge_subset_line j hxj
    rcases (by decide : ∀ a b : Fin 3, b ≠ a → b = a + 1 ∨ b = a + 2) i j hij with rfl | rfl
    · exact A.eq_vertex_of_mem_lines ((by decide : ∀ m : Fin 3, m + 2 ≠ m) i)
        (succ_one_ne_succ_two i).symm ((by decide : ∀ m : Fin 3, m ≠ m + 1) i) hxi hxj_line ▸
        A.right_vertex_mem_edge i
    · exact A.eq_vertex_of_mem_lines ((by decide : ∀ m : Fin 3, m + 1 ≠ m) i)
        (succ_one_ne_succ_two i) ((by decide : ∀ m : Fin 3, m ≠ m + 2) i) hxi hxj_line ▸
        A.left_vertex_mem_edge i
theorem lineAt_mem_boundary_iff {A : TriangleArrangement} {i : Fin 3} {t : ℝ} :
    A.lineAt i t ∈ A.boundary ↔ t ∈ Icc (0 : ℝ) 1 := by
  rw [← A.lineAt_mem_edge_iff, ← A.line_inter_boundary i, mem_inter_iff]
  exact ⟨fun h ↦ ⟨A.lineAt_mem_line i t, h⟩, And.right⟩

/-! ### Interior angles, acute line-intersection angles, and orthogonal projection scaling -/

/-- The interior angle of $Q = \triangle ABC$ at `A.vertex i`. -/
def interiorAngle (A : TriangleArrangement) (i : Fin 3) : ℝ :=
  ∠ (A.vertex (i + 1)) (A.vertex i) (A.vertex (i + 2))
theorem interiorAngle_def (A : TriangleArrangement) (i : Fin 3) :
    A.interiorAngle i = ∠ (A.vertex (i + 1)) (A.vertex i) (A.vertex (i + 2)) := by rfl
theorem interiorAngle_pos (A : TriangleArrangement) (i : Fin 3) : 0 < A.interiorAngle i :=
  angle_pos_of_not_collinear <| A.not_collinear_vertices
    ((by decide : ∀ m : Fin 3, m + 1 ≠ m) i) (succ_one_ne_succ_two i)
    ((by decide : ∀ m : Fin 3, m ≠ m + 2) i)
theorem interiorAngle_lt_pi (A : TriangleArrangement) (i : Fin 3) : A.interiorAngle i < π :=
  angle_lt_pi_of_not_collinear <| A.not_collinear_vertices
    ((by decide : ∀ m : Fin 3, m + 1 ≠ m) i) (succ_one_ne_succ_two i)
    ((by decide : ∀ m : Fin 3, m ≠ m + 2) i)
theorem sin_interiorAngle_pos (A : TriangleArrangement) (i : Fin 3) :
    0 < Real.sin (A.interiorAngle i) :=
  Real.sin_pos_of_pos_of_lt_pi (A.interiorAngle_pos i) (A.interiorAngle_lt_pi i)
/-- The three interior angles $\alpha, \beta, \gamma$ of $Q$ sum to $\pi$. -/
theorem sum_interiorAngle_eq_pi (A : TriangleArrangement) : ∑ i : Fin 3, A.interiorAngle i = π := by
  rw [Fin.sum_univ_three]
  change ∠ (A.vertex 1) (A.vertex 0) (A.vertex 2) + ∠ (A.vertex 2) (A.vertex 1) (A.vertex 0) +
    ∠ (A.vertex 0) (A.vertex 2) (A.vertex 1) = π
  linarith [angle_add_angle_add_angle_eq_pi (A.vertex 2)
    (A.vertex_ne_vertex (by decide : (0 : Fin 3) ≠ 1))]
/-- Acute intersection angle in $(0, \pi / 2]$ between `A.line i` and `A.line j`
($0$ when `i = j`). -/
def lineAngle (A : TriangleArrangement) (i j : Fin 3) : ℝ :=
  if i = j then 0 else min (A.interiorAngle (-(i + j))) (π - A.interiorAngle (-(i + j)))
theorem lineAngle_def (A : TriangleArrangement) (i j : Fin 3) :
    A.lineAngle i j =
      if i = j then 0 else min (A.interiorAngle (-(i + j))) (π - A.interiorAngle (-(i + j))) := by
  rfl
@[simp] theorem lineAngle_self (A : TriangleArrangement) (i : Fin 3) : A.lineAngle i i = 0 := by
  simp [lineAngle]
theorem lineAngle_comm (A : TriangleArrangement) (i j : Fin 3) :
    A.lineAngle i j = A.lineAngle j i := by
  by_cases hij : i = j; · subst hij; rfl
  · simp [lineAngle, hij, Ne.symm hij, add_comm]
theorem lineAngle_eq_min_interiorAngle {A : TriangleArrangement} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    A.lineAngle i j = min (A.interiorAngle k) (π - A.interiorAngle k) := by
  have hk := (by decide : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → -(a + b) = c) i j k hij hik hjk
  simp [lineAngle, hij, hk]
theorem lineAngle_eq_min_interiorAngle_of_univ {A : TriangleArrangement} {i j k : Fin 3}
    (huniv : ({i, j, k} : Finset (Fin 3)) = Finset.univ) :
    A.lineAngle i j = min (A.interiorAngle k) (π - A.interiorAngle k) := by
  have hd := (by decide : ∀ a b c : Fin 3, ({a, b, c} : Finset (Fin 3)) = Finset.univ →
    a ≠ b ∧ a ≠ c ∧ b ≠ c) i j k huniv
  exact A.lineAngle_eq_min_interiorAngle hd.1 hd.2.1 hd.2.2
/-- For distinct lines `i ≠ j`, `0 < A.lineAngle i j ≤ π / 2`. -/
theorem lineAngle_pos_and_le_pi_div_two {A : TriangleArrangement} {i j : Fin 3} (hij : i ≠ j) :
    0 < A.lineAngle i j ∧ A.lineAngle i j ≤ π / 2 := by
  simp only [lineAngle, hij, ↓reduceIte]
  refine ⟨lt_min (A.interiorAngle_pos _) (sub_pos.mpr (A.interiorAngle_lt_pi _)), ?_⟩
  rcases le_total (A.interiorAngle (-(i + j))) (π / 2) with hle | hge
  · exact (min_le_left _ _).trans hle
  · exact (min_le_right _ _).trans (by linarith)
theorem lineAngle_pos {A : TriangleArrangement} {i j : Fin 3} (hij : i ≠ j) :
    0 < A.lineAngle i j := (A.lineAngle_pos_and_le_pi_div_two hij).1
theorem lineAngle_le_pi_div_two {A : TriangleArrangement} {i j : Fin 3} (hij : i ≠ j) :
    A.lineAngle i j ≤ π / 2 := (A.lineAngle_pos_and_le_pi_div_two hij).2
theorem cos_lineAngle_nonneg (A : TriangleArrangement) (i j : Fin 3) :
    0 ≤ Real.cos (A.lineAngle i j) := by
  by_cases hij : i = j; · subst hij; simp
  · exact Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, A.lineAngle_pos hij], A.lineAngle_le_pi_div_two hij⟩
theorem cos_lineAngle_lt_one {A : TriangleArrangement} {i j : Fin 3} (hij : i ≠ j) :
    Real.cos (A.lineAngle i j) < 1 := by
  rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
    ⟨(A.lineAngle_pos hij).le, by linarith [A.lineAngle_le_pi_div_two hij, Real.pi_pos]⟩
    (A.lineAngle_pos hij)
theorem cos_lineAngle_eq_abs_cos_interiorAngle {A : TriangleArrangement} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Real.cos (A.lineAngle i j) = |Real.cos (A.interiorAngle k)| := by
  rw [A.lineAngle_eq_min_interiorAngle hij hik hjk]
  have h0 := A.interiorAngle_pos k; have hpi := A.interiorAngle_lt_pi k
  rcases le_or_gt (A.interiorAngle k) (π / 2) with hle | hgt
  · rw [min_eq_left (by linarith), abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩)]
  · rw [min_eq_right (by linarith), Real.cos_pi_sub,
      abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hgt.le (by linarith))]
theorem sin_lineAngle_eq_sin_interiorAngle {A : TriangleArrangement} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Real.sin (A.lineAngle i j) = Real.sin (A.interiorAngle k) := by
  rw [A.lineAngle_eq_min_interiorAngle hij hik hjk]
  rcases le_total (A.interiorAngle k) (π - A.interiorAngle k) with hle | hge
  · rw [min_eq_left hle]
  · rw [min_eq_right hge, Real.sin_pi_sub]
/-- Orthogonal projection onto `A.line i` in `Plane2D`, defined via `Submodule.starProjection`. -/
def lineProj (A : TriangleArrangement) (i : Fin 3) (x : Plane2D) : Plane2D :=
  (A.line i).direction.starProjection (x -ᵥ A.vertex (i + 1)) +ᵥ A.vertex (i + 1)
theorem lineProj_def (A : TriangleArrangement) (i : Fin 3) (x : Plane2D) :
    A.lineProj i x =
      (A.line i).direction.starProjection (x -ᵥ A.vertex (i + 1)) +ᵥ A.vertex (i + 1) := by rfl
/-- Orthogonal projection onto `A.line i` bundled as a continuous affine map on `Plane2D`. -/
def lineProjAffine (A : TriangleArrangement) (i : Fin 3) : Plane2D →ᴬ[ℝ] Plane2D where
  toFun := A.lineProj i
  linear := (A.line i).direction.starProjection.toLinearMap
  map_vadd' p v := by
    simp only [lineProj, vadd_eq_add, vsub_eq_sub, ContinuousLinearMap.coe_coe]
    rw [show v + p - A.vertex (i + 1) = v + (p - A.vertex (i + 1)) by abel, map_add]; abel
  cont := (((A.line i).direction.starProjection.continuous.comp
    (continuous_id.sub continuous_const)).add continuous_const)
theorem lineProjAffine_def (A : TriangleArrangement) (i : Fin 3) :
    (A.lineProjAffine i : Plane2D → Plane2D) = A.lineProj i := by rfl
@[simp] theorem lineProjAffine_apply (A : TriangleArrangement) (i : Fin 3) (x : Plane2D) :
    A.lineProjAffine i x = A.lineProj i x := by rfl
/-- Perpendicular distance from `x` to `A.line i`: `dist x (A.lineProj i x)`. -/
def lineDist (A : TriangleArrangement) (i : Fin 3) (x : Plane2D) : ℝ := dist x (A.lineProj i x)
theorem lineDist_def (A : TriangleArrangement) (i : Fin 3) (x : Plane2D) :
    A.lineDist i x = dist x (A.lineProj i x) := by rfl
@[simp] theorem lineProj_mem_line (A : TriangleArrangement) (i : Fin 3) (x : Plane2D) :
    A.lineProj i x ∈ A.line i :=
  AffineSubspace.vadd_mem_of_mem_direction (Submodule.starProjection_apply_mem _ _)
    (vertex_mem_line.mpr ((by decide : ∀ m : Fin 3, m ≠ m + 1) i))
theorem vsub_lineProj_mem_orthogonal (A : TriangleArrangement) (i : Fin 3) (x : Plane2D) :
    x -ᵥ A.lineProj i x ∈ (A.line i).directionᗮ := by
  have heq : x -ᵥ A.lineProj i x =
      (x -ᵥ A.vertex (i + 1)) - (A.line i).direction.starProjection (x -ᵥ A.vertex (i + 1)) := by
    simp only [lineProj, vsub_eq_sub, vadd_eq_add]; abel
  exact heq ▸ Submodule.sub_starProjection_mem_orthogonal _
theorem lineProj_eq_iff {A : TriangleArrangement} {i : Fin 3} {x q : Plane2D} :
    A.lineProj i x = q ↔ q ∈ A.line i ∧ x -ᵥ q ∈ (A.line i).directionᗮ := by
  refine ⟨fun h ↦ h ▸ ⟨A.lineProj_mem_line i x, A.vsub_lineProj_mem_orthogonal i x⟩,
    fun ⟨hq, horth⟩ ↦ ?_⟩
  have hmem_orth : q -ᵥ A.lineProj i x ∈ (A.line i).directionᗮ := by
    have heq : q -ᵥ A.lineProj i x = (x -ᵥ A.lineProj i x) - (x -ᵥ q) := by
      simp only [vsub_eq_sub]; abel
    exact heq ▸ Submodule.sub_mem _ (A.vsub_lineProj_mem_orthogonal i x) horth
  have hzero : q -ᵥ A.lineProj i x = 0 := by
    rw [← Submodule.mem_bot ℝ, ← Submodule.inf_orthogonal_eq_bot (A.line i).direction]
    exact ⟨AffineSubspace.vsub_mem_direction hq (A.lineProj_mem_line i x), hmem_orth⟩
  exact (vsub_eq_zero_iff_eq.mp hzero).symm
@[simp] theorem lineProj_eq_self_iff {A : TriangleArrangement} {i : Fin 3} {x : Plane2D} :
    A.lineProj i x = x ↔ x ∈ A.line i := by
  rw [lineProj_eq_iff, vsub_self]; exact ⟨And.left, fun hx ↦ ⟨hx, Submodule.zero_mem _⟩⟩
theorem lineProj_of_mem_line {A : TriangleArrangement} {i : Fin 3} {x : Plane2D}
    (hx : x ∈ A.line i) : A.lineProj i x = x := lineProj_eq_self_iff.mpr hx
@[simp] theorem lineProj_idem (A : TriangleArrangement) (i : Fin 3) (x : Plane2D) :
    A.lineProj i (A.lineProj i x) = A.lineProj i x :=
  A.lineProj_of_mem_line (A.lineProj_mem_line i x)
theorem angle_self_lineProj {A : TriangleArrangement} {i : Fin 3} (x : Plane2D) {q : Plane2D}
    (hq : q ∈ A.line i) : ∠ x (A.lineProj i x) q = π / 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  exact (Submodule.mem_orthogonal' _ _).mp (A.vsub_lineProj_mem_orthogonal i x) _
    (AffineSubspace.vsub_mem_direction hq (A.lineProj_mem_line i x))
theorem continuous_lineProj (A : TriangleArrangement) (i : Fin 3) : Continuous (A.lineProj i) :=
  (A.lineProjAffine i).continuous
theorem continuous_lineDist (A : TriangleArrangement) (i : Fin 3) : Continuous (A.lineDist i) :=
  continuous_id.dist (A.continuous_lineProj i)
theorem lineProj_lineMap (A : TriangleArrangement) (i : Fin 3) (x y : Plane2D) (t : ℝ) :
    A.lineProj i (AffineMap.lineMap x y t) =
      AffineMap.lineMap (A.lineProj i x) (A.lineProj i y) t :=
  (A.lineProjAffine i : Plane2D →ᵃ[ℝ] Plane2D).apply_lineMap x y t
/-- Explicit coordinate formula for `A.lineProj i` via `lineAt` and `lineCoord`. -/
theorem lineProj_eq_lineAt_lineCoord (A : TriangleArrangement) (i : Fin 3) (x : Plane2D) :
    A.lineProj i x = A.lineAt i (A.lineCoord i x) := by
  rw [lineProj_eq_iff]
  refine ⟨A.lineAt_mem_line i (A.lineCoord i x), (Submodule.mem_orthogonal' _ _).mpr ?_⟩
  intro u hu; rw [A.direction_line_eq_span i, Submodule.mem_span_singleton] at hu
  rcases hu with ⟨r, rfl⟩; set w := A.vertex (i + 2) - A.vertex (i + 1)
  have hsq : A.sideLength i ^ 2 ≠ 0 := pow_ne_zero 2 (A.sideLength_ne_zero i)
  have hw : ⟪w, w⟫ = A.sideLength i ^ 2 := by
    rw [real_inner_self_eq_norm_sq, sideLength, dist_comm, dist_eq_norm]
  have hvsub : x -ᵥ A.lineAt i (A.lineCoord i x) =
      (x - A.vertex (i + 1)) - A.lineCoord i x • w := by
    rw [lineAt, AffineMap.lineMap_apply_module', vsub_eq_sub]; abel
  rw [hvsub, vsub_eq_sub, real_inner_smul_right, inner_sub_left, real_inner_smul_left, hw,
    lineCoord, vsub_eq_sub, vsub_eq_sub, div_mul_cancel₀ _ hsq, sub_self, mul_zero]
@[simp] theorem lineCoord_lineProj (A : TriangleArrangement) (i : Fin 3) (x : Plane2D) :
    A.lineCoord i (A.lineProj i x) = A.lineCoord i x := by
  rw [A.lineProj_eq_lineAt_lineCoord i x, A.lineCoord_lineAt]
theorem lineDist_nonneg (A : TriangleArrangement) (i : Fin 3) (x : Plane2D) :
    0 ≤ A.lineDist i x := dist_nonneg
@[simp] theorem lineDist_eq_zero_iff {A : TriangleArrangement} {i : Fin 3} {x : Plane2D} :
    A.lineDist i x = 0 ↔ x ∈ A.line i := by
  rw [lineDist, dist_comm, dist_eq_zero, lineProj_eq_self_iff]
theorem lineDist_pos_iff {A : TriangleArrangement} {i : Fin 3} {x : Plane2D} :
    0 < A.lineDist i x ↔ x ∉ A.line i := by
  rw [lt_iff_le_and_ne, and_iff_right (A.lineDist_nonneg i x), ne_comm, Ne, A.lineDist_eq_zero_iff]
/-- Pairwise distance scaling under orthogonal projection from `A.line i` onto `A.line j`:
`dist (A.lineProj j x) (A.lineProj j y) = cos (lineAngle i j) * dist x y` for `x, y ∈ A.line i`. -/
theorem dist_lineProj_eq_cos_lineAngle_mul_dist {A : TriangleArrangement} {i j : Fin 3}
    {x y : Plane2D} (hx : x ∈ A.line i) (hy : y ∈ A.line i) :
    dist (A.lineProj j x) (A.lineProj j y) = Real.cos (A.lineAngle i j) * dist x y := by
  by_cases hij : i = j
  · subst hij
    rw [A.lineProj_of_mem_line hx, A.lineProj_of_mem_line hy, A.lineAngle_self, Real.cos_zero,
      one_mul]
  · obtain ⟨k, hk⟩ : ∃ k : Fin 3, -(i + j) = k := ⟨-(i + j), rfl⟩
    have hik : i ≠ k := hk ▸ (by decide : ∀ a b : Fin 3, a ≠ b → a ≠ -(a + b)) i j hij
    have hjk : j ≠ k := hk ▸ (by decide : ∀ a b : Fin 3, a ≠ b → b ≠ -(a + b)) i j hij
    set z := A.vertex k; set u := A.vertex j -ᵥ z; set w := A.vertex i -ᵥ z
    have hu_ne : u ≠ 0 := vsub_ne_zero.mpr (A.vertex_ne_vertex hjk)
    have hw_ne : w ≠ 0 := vsub_ne_zero.mpr (A.vertex_ne_vertex hik)
    have hdir_i : (A.line i).direction = ℝ ∙ u :=
      (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (AffineSubspace.vsub_mem_direction (vertex_mem_line.mpr hij) (vertex_mem_line.mpr hik)))
        (by rw [finrank_span_singleton hu_ne, A.finrank_direction i])).symm
    have hdir_j : (A.line j).direction = ℝ ∙ w :=
      (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (AffineSubspace.vsub_mem_direction (vertex_mem_line.mpr (Ne.symm hij))
          (vertex_mem_line.mpr hjk)))
        (by rw [finrank_span_singleton hw_ne, A.finrank_direction j])).symm
    rcases Submodule.mem_span_singleton.mp
      (hdir_i ▸ AffineSubspace.vsub_mem_direction hx hy) with ⟨c, hc⟩
    have hp_sub : A.lineProj j x -ᵥ A.lineProj j y = (c * (⟪u, w⟫ / ‖w‖ ^ 2)) • w := by
      have hp_orth : (x -ᵥ y) - (c * (⟪u, w⟫ / ‖w‖ ^ 2)) • w ∈ (A.line j).directionᗮ := by
        rw [hdir_j, Submodule.mem_orthogonal_singleton_iff_inner_left, ← hc, inner_sub_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_assoc,
          div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)), sub_self]
      have hproj_y : A.lineProj j x = (c * (⟪u, w⟫ / ‖w‖ ^ 2)) • w +ᵥ A.lineProj j y := by
        rw [lineProj_eq_iff]
        refine ⟨AffineSubspace.vadd_mem_of_mem_direction
          (hdir_j ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
          (A.lineProj_mem_line j y), ?_⟩
        have hv : x -ᵥ ((c * (⟪u, w⟫ / ‖w‖ ^ 2)) • w +ᵥ A.lineProj j y) =
            ((x -ᵥ y) - (c * (⟪u, w⟫ / ‖w‖ ^ 2)) • w) + (y -ᵥ A.lineProj j y) := by
          simp only [vsub_eq_sub, vadd_eq_add]; abel
        exact hv ▸ Submodule.add_mem _ hp_orth (A.vsub_lineProj_mem_orthogonal j y)
      rw [hproj_y, vadd_vsub]
    have hang_eq : InnerProductGeometry.angle u w = A.interiorAngle k := by
      change ∠ (A.vertex j) (A.vertex k) (A.vertex i) =
        ∠ (A.vertex (k + 1)) (A.vertex k) (A.vertex (k + 2))
      rcases (by decide : ∀ a b c : Fin 3, a ≠ b → -(a + b) = c →
        (b = c + 1 ∧ a = c + 2) ∨ (b = c + 2 ∧ a = c + 1)) i j k hij hk with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact angle_comm _ _ _
    have hinner : |⟪u, w⟫| = |Real.cos (A.interiorAngle k)| * (‖u‖ * ‖w‖) := by
      rw [← hang_eq, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm u w, abs_mul,
        abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg w))]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    rw [dist_eq_norm, ← vsub_eq_sub, hp_sub, norm_smul, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos (pow_pos hw_pos 2), hinner, A.cos_lineAngle_eq_abs_cos_interiorAngle hij hik hjk,
      dist_eq_norm x y, ← vsub_eq_sub, ← hc, norm_smul, Real.norm_eq_abs]
    field_simp [hw_pos.ne']
/-- Right-triangle adjacent-leg formula: for `x ∈ A.line i` and `{z} = A.line i ∩ A.line j`,
`dist (A.lineProj j x) z = cos (lineAngle i j) * dist x z`. -/
theorem dist_lineProj_inter_eq_cos_lineAngle_mul_dist {A : TriangleArrangement} {i j : Fin 3}
    {x z : Plane2D} (hx : x ∈ A.line i)
    (hz : (A.line i : Set Plane2D) ∩ (A.line j : Set Plane2D) = {z}) :
    dist (A.lineProj j x) z = Real.cos (A.lineAngle i j) * dist x z := by
  have hz_mem : z ∈ (A.line i : Set Plane2D) ∩ (A.line j : Set Plane2D) := hz.symm ▸ mem_singleton z
  simpa [A.lineProj_of_mem_line hz_mem.2] using
    A.dist_lineProj_eq_cos_lineAngle_mul_dist (j := j) hx hz_mem.1
/-- Right-triangle opposite-leg formula: for `x ∈ A.line i` and `j ≠ i` with
`{z} = A.line i ∩ A.line j`, `A.lineDist j x = sin (lineAngle i j) * dist x z`. -/
theorem lineDist_eq_sin_lineAngle_mul_dist {A : TriangleArrangement} {i j : Fin 3}
    (hij : i ≠ j) {x z : Plane2D} (hx : x ∈ A.line i)
    (hz : (A.line i : Set Plane2D) ∩ (A.line j : Set Plane2D) = {z}) :
    A.lineDist j x = Real.sin (A.lineAngle i j) * dist x z := by
  have hz_mem : z ∈ (A.line i : Set Plane2D) ∩ (A.line j : Set Plane2D) := hz.symm ▸ mem_singleton z
  have hpyth := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two x (A.lineProj j x) z).mpr
    (A.angle_self_lineProj x hz_mem.2)
  have hcos := A.dist_lineProj_inter_eq_cos_lineAngle_mul_dist hx hz
  rw [dist_comm (A.lineProj j x) z] at hcos; rw [hcos] at hpyth
  have hsq : A.lineDist j x ^ 2 = (Real.sin (A.lineAngle i j) * dist x z) ^ 2 := by
    unfold lineDist
    linear_combination -hpyth + dist x z ^ 2 * (Real.sin_sq_add_cos_sq (A.lineAngle i j)).symm
  have hsin_nn : 0 ≤ Real.sin (A.lineAngle i j) * dist x z :=
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (A.lineAngle_pos hij).le
      (by linarith [A.lineAngle_le_pi_div_two hij, Real.pi_pos])) dist_nonneg
  exact (sq_eq_sq₀ (A.lineDist_nonneg j x) hsin_nn).mp hsq

/-! ### Piecewise projection map $T$, orbits, fixed points, $\Omega$, and $X'$ -/

/-- Piecewise orthogonal projection map $T : \mathrm{Plane2D} \to \mathrm{Plane2D}$ projecting $x$
onto the unique strictly farthest line among $L_0, L_1, L_2$ when one exists, and fixing $x$
otherwise. Restricted to $X$, this coincides everywhere with the source map $T : X \to X$. -/
def projMap (A : TriangleArrangement) (x : Plane2D) : Plane2D :=
  if A.lineDist 1 x < A.lineDist 0 x ∧ A.lineDist 2 x < A.lineDist 0 x then A.lineProj 0 x
  else if A.lineDist 0 x < A.lineDist 1 x ∧ A.lineDist 2 x < A.lineDist 1 x then A.lineProj 1 x
  else if A.lineDist 0 x < A.lineDist 2 x ∧ A.lineDist 1 x < A.lineDist 2 x then A.lineProj 2 x
  else x
theorem projMap_def (A : TriangleArrangement) (x : Plane2D) :
    A.projMap x =
      if A.lineDist 1 x < A.lineDist 0 x ∧ A.lineDist 2 x < A.lineDist 0 x then A.lineProj 0 x
      else if A.lineDist 0 x < A.lineDist 1 x ∧ A.lineDist 2 x < A.lineDist 1 x then
        A.lineProj 1 x
      else if A.lineDist 0 x < A.lineDist 2 x ∧ A.lineDist 1 x < A.lineDist 2 x then
        A.lineProj 2 x
      else x := by rfl
/-- If `m` strictly maximizes `A.lineDist · x`, then `A.projMap x = A.lineProj m x`. -/
theorem projMap_eq_lineProj_of_strictMax {A : TriangleArrangement} {m : Fin 3} {x : Plane2D}
    (hm : ∀ r : Fin 3, r ≠ m → A.lineDist r x < A.lineDist m x) :
    A.projMap x = A.lineProj m x := by
  unfold projMap; rcases (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) m with rfl | rfl | rfl
  · split_ifs with c0
    · rfl
    all_goals exact (c0 ⟨hm 1 (by decide), hm 2 (by decide)⟩).elim
  · split_ifs with c0 c1
    · exact (lt_asymm (hm 0 (by decide)) c0.1).elim
    · rfl
    all_goals exact (c1 ⟨hm 0 (by decide), hm 2 (by decide)⟩).elim
  · split_ifs with c0 c1 c2
    · exact (lt_asymm (hm 0 (by decide)) c0.2).elim
    · exact (lt_asymm (hm 1 (by decide)) c1.2).elim
    · rfl
    · exact (c2 ⟨hm 0 (by decide), hm 1 (by decide)⟩).elim

/-- If no index strictly beats the other two in `A.lineDist · x`, then `A.projMap x = x`. -/
theorem projMap_eq_self_of_not_strictMax {A : TriangleArrangement} {x : Plane2D}
    (h : ¬∃ m : Fin 3, ∀ r : Fin 3, r ≠ m → A.lineDist r x < A.lineDist m x) :
    A.projMap x = x := by
  unfold projMap; split_ifs with c0 c1 c2
  · refine (h ⟨0, fun r hr ↦ ?_⟩).elim
    rcases (by decide : ∀ r : Fin 3, r ≠ 0 → r = 1 ∨ r = 2) r hr with rfl | rfl
    · exact c0.1
    · exact c0.2
  · refine (h ⟨1, fun r hr ↦ ?_⟩).elim
    rcases (by decide : ∀ r : Fin 3, r ≠ 1 → r = 0 ∨ r = 2) r hr with rfl | rfl
    · exact c1.1
    · exact c1.2
  · refine (h ⟨2, fun r hr ↦ ?_⟩).elim
    rcases (by decide : ∀ r : Fin 3, r ≠ 2 → r = 0 ∨ r = 1) r hr with rfl | rfl
    · exact c2.1
    · exact c2.2
  · rfl
/-- Exact characterization of `projMap` for `x ∈ A.line i` and pairwise distinct `i, j, k`. -/
theorem projMap_of_mem_line {A : TriangleArrangement} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Plane2D} (hx : x ∈ A.line i) :
    A.projMap x =
      if A.lineDist k x < A.lineDist j x then A.lineProj j x
      else if A.lineDist j x < A.lineDist k x then A.lineProj k x else x := by
  have hdi : A.lineDist i x = 0 := A.lineDist_eq_zero_iff.mpr hx
  split_ifs with hkj hjk_lt
  · refine A.projMap_eq_lineProj_of_strictMax fun r hr ↦ ?_
    rcases (by decide : ∀ a b c r : Fin 3, a ≠ b → a ≠ c → b ≠ c → r ≠ b → r = a ∨ r = c)
      i j k r hij hik hjk hr with rfl | rfl
    · rw [hdi]; exact (A.lineDist_nonneg k x).trans_lt hkj
    · exact hkj
  · refine A.projMap_eq_lineProj_of_strictMax fun r hr ↦ ?_
    rcases (by decide : ∀ a b c r : Fin 3, a ≠ b → a ≠ c → b ≠ c → r ≠ c → r = a ∨ r = b)
      i j k r hij hik hjk hr with rfl | rfl
    · rw [hdi]; exact (A.lineDist_nonneg j x).trans_lt hjk_lt
    · exact hjk_lt
  · have heq : A.lineDist j x = A.lineDist k x := le_antisymm (not_lt.mp hkj) (not_lt.mp hjk_lt)
    refine A.projMap_eq_self_of_not_strictMax ?_; rintro ⟨m, hm⟩
    rcases (by decide : ∀ a b c m : Fin 3, a ≠ b → a ≠ c → b ≠ c → m = a ∨ m = b ∨ m = c)
      i j k m hij hik hjk with rfl | rfl | rfl
    · linarith [hm j hij.symm, A.lineDist_nonneg j x, hdi]
    · exact lt_irrefl _ (heq ▸ hm k hjk.symm)
    · exact lt_irrefl _ (heq ▸ hm j hjk)
theorem projMap_of_gt {A : TriangleArrangement} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Plane2D} (hx : x ∈ A.line i)
    (hgt : A.lineDist k x < A.lineDist j x) : A.projMap x = A.lineProj j x := by
  rw [A.projMap_of_mem_line hij hik hjk hx]; simp [hgt]
theorem projMap_of_eq {A : TriangleArrangement} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Plane2D} (hx : x ∈ A.line i)
    (heq : A.lineDist j x = A.lineDist k x) : A.projMap x = x := by
  rw [A.projMap_of_mem_line hij hik hjk hx, heq]; simp
theorem projMap_mem_triple {A : TriangleArrangement} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Plane2D} (hx : x ∈ A.line i) :
    A.projMap x ∈ ({x, A.lineProj j x, A.lineProj k x} : Set Plane2D) := by
  rw [A.projMap_of_mem_line hij hik hjk hx]; split_ifs <;> simp
/-- Every vertex `A.vertex i` projects under `T` to its opposite altitude foot. -/
@[simp] theorem projMap_vertex (A : TriangleArrangement) (i : Fin 3) :
    A.projMap (A.vertex i) = A.lineProj i (A.vertex i) := by
  refine A.projMap_eq_lineProj_of_strictMax fun r hr ↦ ?_
  rw [A.lineDist_eq_zero_iff.mpr (vertex_mem_line.mpr hr)]; exact A.lineDist_pos_iff.mpr (by simp)
/-- The union space $X$ is forward invariant under $T$. -/
theorem projMap_mem_space {A : TriangleArrangement} {x : Plane2D} (hx : x ∈ A.space) :
    A.projMap x ∈ A.space := by
  unfold projMap; split_ifs
  · exact A.line_subset_space 0 (A.lineProj_mem_line 0 x)
  · exact A.line_subset_space 1 (A.lineProj_mem_line 1 x)
  · exact A.line_subset_space 2 (A.lineProj_mem_line 2 x)
  · exact hx
theorem iterate_projMap_mem_space {A : TriangleArrangement} {x : Plane2D} (hx : x ∈ A.space)
    (n : ℕ) : A.projMap^[n] x ∈ A.space := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact A.projMap_mem_space ih
/-- The forward orbit $\mathcal{O}(x) = \{T^n(x) : n \in \mathbb{N}\}$ of $x$ under `projMap`. -/
def orbit (A : TriangleArrangement) (x : Plane2D) : Set Plane2D := range fun n : ℕ ↦ A.projMap^[n] x
theorem orbit_def (A : TriangleArrangement) (x : Plane2D) :
    A.orbit x = range fun n : ℕ ↦ A.projMap^[n] x := by rfl
@[simp] theorem mem_orbit_iff {A : TriangleArrangement} {x y : Plane2D} :
    y ∈ A.orbit x ↔ ∃ n : ℕ, A.projMap^[n] x = y := by rfl
theorem orbit_subset_space {A : TriangleArrangement} {x : Plane2D} (hx : x ∈ A.space) :
    A.orbit x ⊆ A.space := by rintro _ ⟨n, rfl⟩; exact A.iterate_projMap_mem_space hx n
/-- Predicate stating that `x` is a fixed point of `T` in `X`. -/
def IsFixedPt (A : TriangleArrangement) (x : Plane2D) : Prop := x ∈ A.space ∧ A.projMap x = x
theorem isFixedPt_def (A : TriangleArrangement) (x : Plane2D) :
    A.IsFixedPt x = (x ∈ A.space ∧ A.projMap x = x) := by rfl
@[simp] theorem isFixedPt_iff {A : TriangleArrangement} {x : Plane2D} :
    A.IsFixedPt x ↔ x ∈ A.space ∧ A.projMap x = x := by rfl
theorem IsFixedPt.iterate_eq {A : TriangleArrangement} {x : Plane2D} (h : A.IsFixedPt x)
    (n : ℕ) : A.projMap^[n] x = x := Function.IsFixedPt.iterate h.2 n
/-- The set of fixed points of `T` in `X`. -/
def fixedSet (A : TriangleArrangement) : Set Plane2D := {x ∈ A.space | A.projMap x = x}
theorem fixedSet_def (A : TriangleArrangement) :
    A.fixedSet = {x ∈ A.space | A.projMap x = x} := by rfl
@[simp] theorem mem_fixedSet_iff {A : TriangleArrangement} {x : Plane2D} :
    x ∈ A.fixedSet ↔ A.IsFixedPt x := by rfl
/-- On `A.line i`, `x` is fixed by `T` iff `A.lineDist (i + 1) x = A.lineDist (i + 2) x`. -/
theorem isFixedPt_of_mem_line_iff {A : TriangleArrangement} {i : Fin 3} {x : Plane2D}
    (hx : x ∈ A.line i) : A.IsFixedPt x ↔ A.lineDist (i + 1) x = A.lineDist (i + 2) x := by
  have hij : i ≠ i + 1 := (by decide : ∀ m : Fin 3, m ≠ m + 1) i
  have hik : i ≠ i + 2 := (by decide : ∀ m : Fin 3, m ≠ m + 2) i
  have hjk : i + 1 ≠ i + 2 := succ_one_ne_succ_two i
  refine ⟨fun ⟨_, hfix⟩ ↦ ?_,
    fun heq ↦ ⟨A.line_subset_space i hx, A.projMap_of_eq hij hik hjk hx heq⟩⟩
  rw [A.projMap_of_mem_line hij hik hjk hx] at hfix; split_ifs at hfix with h1 h2
  · linarith [A.lineDist_eq_zero_iff.mpr (hfix ▸ A.lineProj_mem_line (i + 1) x),
      A.lineDist_nonneg (i + 2) x]
  · linarith [A.lineDist_eq_zero_iff.mpr (hfix ▸ A.lineProj_mem_line (i + 2) x),
      A.lineDist_nonneg (i + 1) x]
  · exact le_antisymm (not_lt.mp h1) (not_lt.mp h2)
/-- No intersection vertex of the arrangement is a fixed point of `T`. -/
theorem not_isFixedPt_vertex (A : TriangleArrangement) (i : Fin 3) :
    ¬A.IsFixedPt (A.vertex i) := by
  rintro ⟨_, hfix⟩; rw [A.projMap_vertex i] at hfix
  exact (vertex_mem_line.mp (hfix ▸ A.lineProj_mem_line i (A.vertex i))) rfl
theorem vertex_notMem_fixedSet (A : TriangleArrangement) (i : Fin 3) :
    A.vertex i ∉ A.fixedSet := A.not_isFixedPt_vertex i
/-- The set $\Omega \subset X$ of fixed points and iterated preimages in $X$ of fixed points. -/
def preimageClosure (A : TriangleArrangement) : Set Plane2D :=
  {x ∈ A.space | ∃ k : ℕ, A.projMap^[k] x ∈ A.fixedSet}
theorem preimageClosure_def (A : TriangleArrangement) :
    A.preimageClosure = {x ∈ A.space | ∃ k : ℕ, A.projMap^[k] x ∈ A.fixedSet} := by rfl
@[simp] theorem mem_preimageClosure_iff {A : TriangleArrangement} {x : Plane2D} :
    x ∈ A.preimageClosure ↔ x ∈ A.space ∧ ∃ k : ℕ, A.projMap^[k] x ∈ A.fixedSet := by rfl
theorem fixedSet_subset_preimageClosure (A : TriangleArrangement) :
    A.fixedSet ⊆ A.preimageClosure := fun _ hx ↦ ⟨hx.1, 0, hx⟩
/-- For `x ∈ A.space`, `A.projMap x ∈ A.preimageClosure` iff `x ∈ A.preimageClosure`. -/
theorem projMap_mem_preimageClosure_iff {A : TriangleArrangement} {x : Plane2D}
    (hx : x ∈ A.space) : A.projMap x ∈ A.preimageClosure ↔ x ∈ A.preimageClosure := by
  refine ⟨fun ⟨_, k, hk⟩ ↦ ⟨hx, k + 1, ?_⟩, fun ⟨_, k, hk⟩ ↦ ⟨A.projMap_mem_space hx, ?_⟩⟩
  · rwa [Function.iterate_succ_apply]
  · rcases k with _ | k
    · change x ∈ A.fixedSet at hk; rw [hk.2]; exact ⟨0, hk⟩
    · exact ⟨k, by rwa [← Function.iterate_succ_apply]⟩
/-- The strict non-preimage locus $X \setminus \Omega$. -/
def nonPreimageSpace (A : TriangleArrangement) : Set Plane2D := A.space \ A.preimageClosure
theorem nonPreimageSpace_def (A : TriangleArrangement) :
    A.nonPreimageSpace = A.space \ A.preimageClosure := by rfl
@[simp] theorem mem_nonPreimageSpace_iff {A : TriangleArrangement} {x : Plane2D} :
    x ∈ A.nonPreimageSpace ↔ x ∈ A.space ∧ x ∉ A.preimageClosure := by rfl
theorem projMap_mem_nonPreimageSpace {A : TriangleArrangement} {x : Plane2D}
    (hx : x ∈ A.nonPreimageSpace) : A.projMap x ∈ A.nonPreimageSpace :=
  ⟨A.projMap_mem_space hx.1, mt (A.projMap_mem_preimageClosure_iff hx.1).mp hx.2⟩
/-- The active space $X' = (X \setminus \Omega) \cup \{A, B, C\}$ from the source paper. -/
def activeSpace (A : TriangleArrangement) : Set Plane2D :=
  (A.space \ A.preimageClosure) ∪ range A.vertex
theorem activeSpace_def (A : TriangleArrangement) :
    A.activeSpace = (A.space \ A.preimageClosure) ∪ range A.vertex := by rfl
@[simp] theorem mem_activeSpace_iff {A : TriangleArrangement} {x : Plane2D} :
    x ∈ A.activeSpace ↔ (x ∈ A.space ∧ x ∉ A.preimageClosure) ∨ ∃ i : Fin 3, A.vertex i = x := by
  rfl
theorem vertex_mem_activeSpace (A : TriangleArrangement) (i : Fin 3) :
    A.vertex i ∈ A.activeSpace := .inr ⟨i, rfl⟩
theorem activeSpace_subset_space (A : TriangleArrangement) : A.activeSpace ⊆ A.space := by
  rintro x (hx | ⟨i, rfl⟩)
  · exact hx.1
  · exact A.vertex_mem_space i

/-! ### Bisector points, angle bisection, exterior fixed points, and finiteness of `fixedSet` -/

/-- Affine parameter $c / (c + b) \in (0, 1)$ dividing `A.edge i` in the ratio of adjacent sides. -/
def bisectorRatio (A : TriangleArrangement) (i : Fin 3) : ℝ :=
  dist (A.vertex i) (A.vertex (i + 1)) /
    (dist (A.vertex i) (A.vertex (i + 1)) + dist (A.vertex i) (A.vertex (i + 2)))
theorem bisectorRatio_def (A : TriangleArrangement) (i : Fin 3) :
    A.bisectorRatio i =
      dist (A.vertex i) (A.vertex (i + 1)) /
        (dist (A.vertex i) (A.vertex (i + 1)) + dist (A.vertex i) (A.vertex (i + 2))) := by rfl
theorem bisectorRatio_mem_Ioo (A : TriangleArrangement) (i : Fin 3) :
    A.bisectorRatio i ∈ Ioo (0 : ℝ) 1 := by
  have hc : 0 < dist (A.vertex i) (A.vertex (i + 1)) :=
    dist_pos.mpr (A.vertex_ne_vertex ((by decide : ∀ m : Fin 3, m ≠ m + 1) i))
  have hb : 0 < dist (A.vertex i) (A.vertex (i + 2)) :=
    dist_pos.mpr (A.vertex_ne_vertex ((by decide : ∀ m : Fin 3, m ≠ m + 2) i))
  exact ⟨div_pos hc (add_pos hc hb), (div_lt_one (add_pos hc hb)).mpr (by linarith)⟩
/-- The interior angle-bisector point $H_i$ on `A.openEdge i` opposite `A.vertex i`. -/
def bisectorPoint (A : TriangleArrangement) (i : Fin 3) : Plane2D := A.lineAt i (A.bisectorRatio i)
theorem bisectorPoint_def (A : TriangleArrangement) (i : Fin 3) :
    A.bisectorPoint i = A.lineAt i (A.bisectorRatio i) := by rfl
@[simp] theorem lineCoord_bisectorPoint (A : TriangleArrangement) (i : Fin 3) :
    A.lineCoord i (A.bisectorPoint i) = A.bisectorRatio i :=
  A.lineCoord_lineAt i (A.bisectorRatio i)
theorem bisectorPoint_mem_openEdge (A : TriangleArrangement) (i : Fin 3) :
    A.bisectorPoint i ∈ A.openEdge i :=
  A.lineAt_mem_openEdge_iff.mpr (A.bisectorRatio_mem_Ioo i)
theorem bisectorPoint_mem_edge (A : TriangleArrangement) (i : Fin 3) :
    A.bisectorPoint i ∈ A.edge i := A.openEdge_subset_edge i (A.bisectorPoint_mem_openEdge i)
theorem bisectorPoint_mem_boundary (A : TriangleArrangement) (i : Fin 3) :
    A.bisectorPoint i ∈ A.boundary := A.openEdge_subset_boundary i (A.bisectorPoint_mem_openEdge i)
@[simp] theorem bisectorPoint_mem_line (A : TriangleArrangement) (i : Fin 3) :
    A.bisectorPoint i ∈ A.line i := A.lineAt_mem_line i (A.bisectorRatio i)
/-- Along `A.lineAt i t`, perpendicular distance to `A.line (i + 2)` scales as `|t|`. -/
theorem lineDist_succ_two_lineAt (A : TriangleArrangement) (i : Fin 3) (t : ℝ) :
    A.lineDist (i + 2) (A.lineAt i t) = |t| * A.lineDist (i + 2) (A.vertex (i + 2)) := by
  have hb_mem : A.vertex (i + 1) ∈ A.line (i + 2) :=
    vertex_mem_line.mpr ((by decide : ∀ m : Fin 3, m + 2 ≠ m + 1) i)
  have hproj : A.lineProj (i + 2) (A.lineAt i t) =
      AffineMap.lineMap (A.vertex (i + 1)) (A.lineProj (i + 2) (A.vertex (i + 2))) t := by
    rw [lineAt, A.lineProj_lineMap, A.lineProj_of_mem_line hb_mem]
  rw [lineDist, hproj, lineAt, dist_eq_norm, AffineMap.lineMap_apply_module',
    AffineMap.lineMap_apply_module', add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
    Real.norm_eq_abs, lineDist, dist_eq_norm]; congr 2; abel
/-- Along `A.lineAt i t`, perpendicular distance to `A.line (i + 1)` scales as `|1 - t|`. -/
theorem lineDist_succ_one_lineAt (A : TriangleArrangement) (i : Fin 3) (t : ℝ) :
    A.lineDist (i + 1) (A.lineAt i t) = |1 - t| * A.lineDist (i + 1) (A.vertex (i + 1)) := by
  have hc_mem : A.vertex (i + 2) ∈ A.line (i + 1) :=
    vertex_mem_line.mpr (succ_one_ne_succ_two i)
  have hlm : A.lineAt i t = AffineMap.lineMap (A.vertex (i + 2)) (A.vertex (i + 1)) (1 - t) :=
    (AffineMap.lineMap_apply_one_sub _ _ _).symm
  have hproj : A.lineProj (i + 1) (A.lineAt i t) =
      AffineMap.lineMap (A.vertex (i + 2)) (A.lineProj (i + 1) (A.vertex (i + 1))) (1 - t) := by
    rw [hlm, A.lineProj_lineMap, A.lineProj_of_mem_line hc_mem]
  rw [lineDist, hproj, hlm, dist_eq_norm, AffineMap.lineMap_apply_module',
    AffineMap.lineMap_apply_module', add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
    Real.norm_eq_abs, lineDist, dist_eq_norm]; congr 2; abel
theorem lineDist_succ_two_vertex (A : TriangleArrangement) (i : Fin 3) :
    A.lineDist (i + 2) (A.vertex (i + 2)) =
      Real.sin (A.interiorAngle i) * dist (A.vertex i) (A.vertex (i + 2)) := by
  have hinter := A.inter_line_eq_singleton_vertex
    ((by decide : ∀ m : Fin 3, m ≠ m + 1) i) ((by decide : ∀ m : Fin 3, m ≠ m + 2) i)
    (succ_one_ne_succ_two i)
  rw [A.lineDist_eq_sin_lineAngle_mul_dist (succ_one_ne_succ_two i)
      (vertex_mem_line.mpr (succ_one_ne_succ_two i)) hinter,
    A.sin_lineAngle_eq_sin_interiorAngle (k := i) (succ_one_ne_succ_two i)
      ((by decide : ∀ m : Fin 3, m + 1 ≠ m) i) ((by decide : ∀ m : Fin 3, m + 2 ≠ m) i), dist_comm]
theorem lineDist_succ_one_vertex (A : TriangleArrangement) (i : Fin 3) :
    A.lineDist (i + 1) (A.vertex (i + 1)) =
      Real.sin (A.interiorAngle i) * dist (A.vertex i) (A.vertex (i + 1)) := by
  have hinter := A.inter_line_eq_singleton_vertex
    ((by decide : ∀ m : Fin 3, m ≠ m + 2) i) ((by decide : ∀ m : Fin 3, m ≠ m + 1) i)
    (succ_one_ne_succ_two i).symm
  rw [A.lineDist_eq_sin_lineAngle_mul_dist (succ_one_ne_succ_two i).symm
      (vertex_mem_line.mpr ((by decide : ∀ m : Fin 3, m + 2 ≠ m + 1) i)) hinter,
    A.sin_lineAngle_eq_sin_interiorAngle (k := i) (succ_one_ne_succ_two i).symm
      ((by decide : ∀ m : Fin 3, m + 2 ≠ m) i) ((by decide : ∀ m : Fin 3, m + 1 ≠ m) i), dist_comm]
/-- Algebraic fixed-point criterion along `A.lineAt i`: `A.lineAt i t` is a fixed point iff
`|1 - t| * dist (A.vertex i) (A.vertex (i + 1)) = |t| * dist (A.vertex i) (A.vertex (i + 2))`. -/
theorem isFixedPt_lineAt_iff (A : TriangleArrangement) (i : Fin 3) (t : ℝ) :
    A.IsFixedPt (A.lineAt i t) ↔
      |1 - t| * dist (A.vertex i) (A.vertex (i + 1)) =
        |t| * dist (A.vertex i) (A.vertex (i + 2)) := by
  rw [A.isFixedPt_of_mem_line_iff (A.lineAt_mem_line i t), A.lineDist_succ_one_lineAt,
    A.lineDist_succ_two_lineAt, A.lineDist_succ_one_vertex, A.lineDist_succ_two_vertex]
  have hsin : Real.sin (A.interiorAngle i) ≠ 0 := (A.sin_interiorAngle_pos i).ne'
  exact ⟨fun h ↦ mul_left_cancel₀ hsin (by linarith),
    fun h ↦ by linear_combination Real.sin (A.interiorAngle i) * h⟩
/-- `A.bisectorPoint i` is equidistant from `A.line (i + 1)` and `A.line (i + 2)`. -/
theorem lineDist_bisectorPoint_eq (A : TriangleArrangement) (i : Fin 3) :
    A.lineDist (i + 1) (A.bisectorPoint i) = A.lineDist (i + 2) (A.bisectorPoint i) := by
  rw [bisectorPoint, A.lineDist_succ_one_lineAt, A.lineDist_succ_two_lineAt,
    A.lineDist_succ_one_vertex, A.lineDist_succ_two_vertex]
  have ht := A.bisectorRatio_mem_Ioo i
  rw [abs_of_pos (sub_pos.mpr ht.2), abs_of_pos ht.1, bisectorRatio]
  have hc : 0 < dist (A.vertex i) (A.vertex (i + 1)) :=
    dist_pos.mpr (A.vertex_ne_vertex ((by decide : ∀ m : Fin 3, m ≠ m + 1) i))
  have hb : 0 < dist (A.vertex i) (A.vertex (i + 2)) :=
    dist_pos.mpr (A.vertex_ne_vertex ((by decide : ∀ m : Fin 3, m ≠ m + 2) i))
  field_simp [(add_pos hc hb).ne']; ring
/-- Every bisector point is a fixed point of `T`. -/
theorem isFixedPt_bisectorPoint (A : TriangleArrangement) (i : Fin 3) :
    A.IsFixedPt (A.bisectorPoint i) :=
  (A.isFixedPt_of_mem_line_iff (A.bisectorPoint_mem_line i)).mpr (A.lineDist_bisectorPoint_eq i)
@[simp] theorem projMap_bisectorPoint (A : TriangleArrangement) (i : Fin 3) :
    A.projMap (A.bisectorPoint i) = A.bisectorPoint i := (A.isFixedPt_bisectorPoint i).2
/-- `A.bisectorPoint i` is the unique fixed point of `T` on the closed edge `A.edge i`. -/
theorem isFixedPt_and_mem_edge_iff {A : TriangleArrangement} {i : Fin 3} {x : Plane2D} :
    (A.IsFixedPt x ∧ x ∈ A.edge i) ↔ x = A.bisectorPoint i := by
  refine ⟨fun ⟨hfix, hxe⟩ ↦ ?_,
    fun hx ↦ hx ▸ ⟨A.isFixedPt_bisectorPoint i, A.bisectorPoint_mem_edge i⟩⟩
  have hxl : x ∈ A.line i := A.edge_subset_line i hxe
  set t := A.lineCoord i x; have hxt : A.lineAt i t = x := A.lineAt_lineCoord hxl
  have ht : t ∈ Icc (0 : ℝ) 1 := (A.mem_edge_iff_of_mem_line hxl).mp hxe
  rw [← hxt, A.isFixedPt_lineAt_iff, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    at hfix
  have hc : 0 < dist (A.vertex i) (A.vertex (i + 1)) :=
    dist_pos.mpr (A.vertex_ne_vertex ((by decide : ∀ m : Fin 3, m ≠ m + 1) i))
  have hb : 0 < dist (A.vertex i) (A.vertex (i + 2)) :=
    dist_pos.mpr (A.vertex_ne_vertex ((by decide : ∀ m : Fin 3, m ≠ m + 2) i))
  have ht_eq : t = A.bisectorRatio i := by
    rw [bisectorRatio, eq_div_iff (add_pos hc hb).ne']; linarith
  rw [← hxt, ht_eq, ← bisectorPoint_def]
private theorem sbtw_bisectorPoint (A : TriangleArrangement) (i : Fin 3) :
    Sbtw ℝ (A.vertex (i + 1)) (A.bisectorPoint i) (A.vertex (i + 2)) := by
  have ht := A.bisectorRatio_mem_Ioo i
  refine ⟨mem_segment_iff_wbtw.mp (A.bisectorPoint_mem_edge i), ?_, ?_⟩
  · rw [bisectorPoint_def, ← A.lineAt_zero i]; exact (A.lineAt_injective i).ne ht.1.ne'
  · rw [bisectorPoint_def, ← A.lineAt_one i]; exact (A.lineAt_injective i).ne ht.2.ne
/-- Angle-bisection characterization of `A.bisectorPoint i` (left half-angle):
`∠ (A.vertex (i + 1)) (A.vertex i) (A.bisectorPoint i) = A.interiorAngle i / 2`. -/
theorem angle_bisectorPoint_left (A : TriangleArrangement) (i : Fin 3) :
    ∠ (A.vertex (i + 1)) (A.vertex i) (A.bisectorPoint i) = A.interiorAngle i / 2 := by
  set p₀ := A.vertex i; set p₁ := A.vertex (i + 1); set p₂ := A.vertex (i + 2)
  set H := A.bisectorPoint i; have ht := A.bisectorRatio_mem_Ioo i
  have hsbtw : Sbtw ℝ p₁ H p₂ := A.sbtw_bisectorPoint i
  have hsum : ∠ p₁ p₀ H + ∠ H p₀ p₂ = A.interiorAngle i := angle_add_angle_eq_of_sbtw hsbtw
  have hsupp : ∠ p₁ H p₀ + ∠ p₂ H p₀ = π := by
    simpa [angle_comm] using angle_add_angle_eq_pi_of_angle_eq_pi p₀ hsbtw.angle₁₂₃_eq_pi
  have hsin_H : Real.sin (∠ p₁ H p₀) = Real.sin (∠ p₂ H p₀) := by
    rw [show ∠ p₁ H p₀ = π - ∠ p₂ H p₀ by linarith, Real.sin_pi_sub]
  have hd₁ : dist p₁ H = A.bisectorRatio i * A.sideLength i := by
    simpa [p₁, H, bisectorPoint_def, abs_of_pos ht.1] using A.dist_lineAt i 0 (A.bisectorRatio i)
  have hd₂ : dist p₂ H = (1 - A.bisectorRatio i) * A.sideLength i := by
    have h := A.dist_lineAt i 1 (A.bisectorRatio i)
    rwa [A.lineAt_one, abs_of_pos (sub_pos.mpr ht.2)] at h
  set c := dist p₀ p₁; set b := dist p₀ p₂
  have hc : 0 < c := dist_pos.mpr (A.vertex_ne_vertex ((by decide : ∀ m : Fin 3, m ≠ m + 1) i))
  have hb : 0 < b := dist_pos.mpr (A.vertex_ne_vertex ((by decide : ∀ m : Fin 3, m ≠ m + 2) i))
  have hratio : (1 - A.bisectorRatio i) * c = A.bisectorRatio i * b := by
    change (1 - c / (c + b)) * c = (c / (c + b)) * b; field_simp [(add_pos hc hb).ne']; ring
  have hsin_eq : Real.sin (∠ p₁ p₀ H) = Real.sin (∠ H p₀ p₂) := by
    rw [angle_comm p₁ p₀ H]; refine mul_left_cancel₀ (mul_pos hc hb).ne' ?_
    calc
      c * b * Real.sin (∠ H p₀ p₁) = b * (Real.sin (∠ H p₀ p₁) * c) := by ring
      _ = b * (Real.sin (∠ p₁ H p₀) * dist p₁ H) := by
        rw [sin_angle_mul_dist_eq_sin_angle_mul_dist H p₀ p₁]
      _ = Real.sin (∠ p₂ H p₀) * ((1 - A.bisectorRatio i) * c) * A.sideLength i := by
        rw [hsin_H, hd₁]; linear_combination Real.sin (∠ p₂ H p₀) * A.sideLength i * (-hratio)
      _ = c * (Real.sin (∠ p₂ H p₀) * dist p₂ H) := by rw [hd₂]; ring
      _ = c * b * Real.sin (∠ H p₀ p₂) := by
        rw [← sin_angle_mul_dist_eq_sin_angle_mul_dist H p₀ p₂]; ring
  have hdiff_zero : Real.sin ((∠ p₁ p₀ H - ∠ H p₀ p₂) / 2) = 0 := by
    have hsub : Real.sin (∠ p₁ p₀ H) - Real.sin (∠ H p₀ p₂) = 0 := sub_eq_zero.mpr hsin_eq
    rw [Real.sin_sub_sin] at hsub
    have hcos_pos : 0 < Real.cos ((∠ p₁ p₀ H + ∠ H p₀ p₂) / 2) := by
      rw [hsum]; exact Real.cos_pos_of_mem_Ioo
        ⟨by linarith [A.interiorAngle_pos i, Real.pi_pos], by linarith [A.interiorAngle_lt_pi i]⟩
    nlinarith
  have heq_half : (∠ p₁ p₀ H - ∠ H p₀ p₂) / 2 = 0 :=
    Real.injOn_sin
      ⟨by linarith [angle_nonneg p₁ p₀ H, angle_nonneg H p₀ p₂, A.interiorAngle_lt_pi i],
        by linarith [angle_nonneg p₁ p₀ H, angle_nonneg H p₀ p₂, A.interiorAngle_lt_pi i]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by simpa using hdiff_zero)
  linarith
/-- Angle-bisection characterization of `A.bisectorPoint i` (right half-angle):
`∠ (A.bisectorPoint i) (A.vertex i) (A.vertex (i + 2)) = A.interiorAngle i / 2`. -/
theorem angle_bisectorPoint_right (A : TriangleArrangement) (i : Fin 3) :
    ∠ (A.bisectorPoint i) (A.vertex i) (A.vertex (i + 2)) = A.interiorAngle i / 2 := by
  have hsum := angle_add_angle_eq_of_sbtw (p := A.vertex i) (A.sbtw_bisectorPoint i)
  linarith [A.angle_bisectorPoint_left i, hsum, A.interiorAngle_def i]
theorem bisectorPoint_injective (A : TriangleArrangement) :
    Function.Injective A.bisectorPoint := by
  intro i j hij; by_contra hne
  have hv := A.eq_vertex_of_mem_lines
    ((by decide : ∀ a b : Fin 3, a ≠ b → -(a + b) ≠ a) i j hne)
    ((by decide : ∀ a b : Fin 3, a ≠ b → -(a + b) ≠ b) i j hne)
    hne (A.bisectorPoint_mem_line i) (hij ▸ A.bisectorPoint_mem_line j)
  exact A.not_isFixedPt_vertex (-(i + j)) (hv ▸ A.isFixedPt_bisectorPoint i)
/-- The fixed points of `T` on $\partial Q$ are precisely the three bisector points. -/
theorem fixedSet_inter_boundary (A : TriangleArrangement) :
    A.fixedSet ∩ A.boundary = range A.bisectorPoint := by
  ext x; simp only [mem_inter_iff, mem_fixedSet_iff, mem_boundary_iff, mem_range]
  refine ⟨fun ⟨hfix, i, hxe⟩ ↦ ⟨i, (A.isFixedPt_and_mem_edge_iff.mp ⟨hfix, hxe⟩).symm⟩, ?_⟩
  rintro ⟨i, rfl⟩; exact ⟨A.isFixedPt_bisectorPoint i, i, A.bisectorPoint_mem_edge i⟩
/-- Affine parameter $c / (c - b)$ of the exterior fixed point on `A.line i` when `c ≠ b`. -/
def exteriorFixedRatio (A : TriangleArrangement) (i : Fin 3) : ℝ :=
  dist (A.vertex i) (A.vertex (i + 1)) /
    (dist (A.vertex i) (A.vertex (i + 1)) - dist (A.vertex i) (A.vertex (i + 2)))
theorem exteriorFixedRatio_def (A : TriangleArrangement) (i : Fin 3) :
    A.exteriorFixedRatio i =
      dist (A.vertex i) (A.vertex (i + 1)) /
        (dist (A.vertex i) (A.vertex (i + 1)) - dist (A.vertex i) (A.vertex (i + 2))) := by rfl
/-- The exterior fixed point on `A.line i` when
`dist (A.vertex i) (A.vertex (i + 1)) ≠ dist (A.vertex i) (A.vertex (i + 2))`. -/
def exteriorFixedPoint (A : TriangleArrangement) (i : Fin 3) : Plane2D :=
  A.lineAt i (A.exteriorFixedRatio i)
theorem exteriorFixedPoint_def (A : TriangleArrangement) (i : Fin 3) :
    A.exteriorFixedPoint i = A.lineAt i (A.exteriorFixedRatio i) := by rfl
theorem exteriorFixedRatio_notMem_Icc {A : TriangleArrangement} {i : Fin 3}
    (hne : dist (A.vertex i) (A.vertex (i + 1)) ≠ dist (A.vertex i) (A.vertex (i + 2))) :
    A.exteriorFixedRatio i ∉ Icc (0 : ℝ) 1 := by
  have hc : 0 < dist (A.vertex i) (A.vertex (i + 1)) :=
    dist_pos.mpr (A.vertex_ne_vertex ((by decide : ∀ m : Fin 3, m ≠ m + 1) i))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact fun h ↦ not_lt.mpr h.1 (div_neg_of_pos_of_neg hc (sub_neg.mpr hlt))
  · have hb : 0 < dist (A.vertex i) (A.vertex (i + 2)) :=
      dist_pos.mpr (A.vertex_ne_vertex ((by decide : ∀ m : Fin 3, m ≠ m + 2) i))
    exact fun h ↦ not_lt.mpr h.2 ((one_lt_div (sub_pos.mpr hgt)).mpr (by linarith))
theorem isFixedPt_exteriorFixedPoint {A : TriangleArrangement} {i : Fin 3}
    (hne : dist (A.vertex i) (A.vertex (i + 1)) ≠ dist (A.vertex i) (A.vertex (i + 2))) :
    A.IsFixedPt (A.exteriorFixedPoint i) := by
  rw [exteriorFixedPoint, A.isFixedPt_lineAt_iff]
  set c := dist (A.vertex i) (A.vertex (i + 1)); set b := dist (A.vertex i) (A.vertex (i + 2))
  have hc : 0 < c := dist_pos.mpr (A.vertex_ne_vertex ((by decide : ∀ m : Fin 3, m ≠ m + 1) i))
  have hb : 0 < b := dist_pos.mpr (A.vertex_ne_vertex ((by decide : ∀ m : Fin 3, m ≠ m + 2) i))
  have h1 : 1 - A.exteriorFixedRatio i = -(b / (c - b)) := by
    change 1 - c / (c - b) = -(b / (c - b)); field_simp [sub_ne_zero.mpr hne]; ring
  rw [h1, exteriorFixedRatio_def, abs_neg, abs_div, abs_div, abs_of_pos hb, abs_of_pos hc]; ring
theorem exteriorFixedPoint_notMem_boundary {A : TriangleArrangement} {i : Fin 3}
    (hne : dist (A.vertex i) (A.vertex (i + 1)) ≠ dist (A.vertex i) (A.vertex (i + 2))) :
    A.exteriorFixedPoint i ∉ A.boundary := by
  rw [exteriorFixedPoint, A.lineAt_mem_boundary_iff]; exact A.exteriorFixedRatio_notMem_Icc hne
/-- Whenever the two sides meeting at `A.vertex i` have distinct lengths, there exists an exterior
fixed point of `T` on `A.line i` outside $\partial Q$. -/
theorem exists_exteriorFixedPt_of_dist_ne {A : TriangleArrangement} {i : Fin 3}
    (hne : dist (A.vertex i) (A.vertex (i + 1)) ≠ dist (A.vertex i) (A.vertex (i + 2))) :
    ∃ x ∈ A.line i, A.IsFixedPt x ∧ x ∉ A.boundary :=
  ⟨A.exteriorFixedPoint i, A.lineAt_mem_line i _, A.isFixedPt_exteriorFixedPoint hne,
    A.exteriorFixedPoint_notMem_boundary hne⟩
/-- Exact classification of `A.fixedSet ∩ A.line i`: `{bisectorPoint i}` in the isosceles case and
`{bisectorPoint i, exteriorFixedPoint i}` otherwise. -/
theorem fixedSet_inter_line (A : TriangleArrangement) (i : Fin 3) :
    A.fixedSet ∩ (A.line i : Set Plane2D) =
      if dist (A.vertex i) (A.vertex (i + 1)) = dist (A.vertex i) (A.vertex (i + 2)) then
        {A.bisectorPoint i}
      else {A.bisectorPoint i, A.exteriorFixedPoint i} := by
  set c := dist (A.vertex i) (A.vertex (i + 1)); set b := dist (A.vertex i) (A.vertex (i + 2))
  have hc : 0 < c := dist_pos.mpr (A.vertex_ne_vertex ((by decide : ∀ m : Fin 3, m ≠ m + 1) i))
  have hb : 0 < b := dist_pos.mpr (A.vertex_ne_vertex ((by decide : ∀ m : Fin 3, m ≠ m + 2) i))
  ext x; split_ifs with hcb
  · simp only [mem_inter_iff, mem_fixedSet_iff, SetLike.mem_coe, mem_singleton_iff]
    refine ⟨fun ⟨hfix, hxl⟩ ↦ ?_,
      fun hx ↦ hx ▸ ⟨A.isFixedPt_bisectorPoint i, A.bisectorPoint_mem_line i⟩⟩
    set t := A.lineCoord i x; have hxt : A.lineAt i t = x := A.lineAt_lineCoord hxl
    rw [← hxt, A.isFixedPt_lineAt_iff] at hfix
    change |1 - t| * c = |t| * b at hfix; rw [hcb] at hfix
    rcases abs_eq_abs.mp (mul_right_cancel₀ hb.ne' hfix) with hpos | hneg
    · have ht_half : t = 1 / 2 := by linarith
      have hr_half : A.bisectorRatio i = 1 / 2 := by
        change c / (c + b) = 1 / 2; rw [hcb]; field_simp [hb.ne']; ring
      rw [← hxt, ht_half, ← hr_half, ← bisectorPoint_def]
    · linarith
  · simp only [mem_inter_iff, mem_fixedSet_iff, SetLike.mem_coe, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hfix, hxl⟩ ↦ ?_, ?_⟩
    · set t := A.lineCoord i x; have hxt : A.lineAt i t = x := A.lineAt_lineCoord hxl
      rw [← hxt, A.isFixedPt_lineAt_iff] at hfix; change |1 - t| * c = |t| * b at hfix
      have hsq : ((1 - t) * c) ^ 2 = (t * b) ^ 2 := by
        rw [mul_pow, mul_pow, ← sq_abs (1 - t), ← sq_abs t, ← mul_pow, ← mul_pow, hfix]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · left; have ht_eq : t = A.bisectorRatio i := by
          change t = c / (c + b); rw [eq_div_iff (add_pos hc hb).ne']; linarith
        rw [← hxt, ht_eq, ← bisectorPoint_def]
      · right; have ht_eq : t = A.exteriorFixedRatio i := by
          change t = c / (c - b); rw [eq_div_iff (sub_ne_zero.mpr hcb)]; linarith
        rw [← hxt, ht_eq, ← exteriorFixedPoint_def]
    · rintro (rfl | rfl)
      · exact ⟨A.isFixedPt_bisectorPoint i, A.bisectorPoint_mem_line i⟩
      · exact ⟨A.isFixedPt_exteriorFixedPoint hcb, A.lineAt_mem_line i _⟩
theorem ncard_fixedSet_inter_line_le_two (A : TriangleArrangement) (i : Fin 3) :
    (A.fixedSet ∩ (A.line i : Set Plane2D)).ncard ≤ 2 := by
  rw [A.fixedSet_inter_line i]; split_ifs
  · simp
  · exact (ncard_insert_le _ _).trans (by simp)
theorem finite_fixedSet_inter_line (A : TriangleArrangement) (i : Fin 3) :
    (A.fixedSet ∩ (A.line i : Set Plane2D)).Finite := by
  rw [A.fixedSet_inter_line i]; split_ifs
  · exact finite_singleton _
  · exact (finite_singleton _).insert _
/-- Every `TriangleArrangement` has only finitely many fixed points under `T`. -/
theorem fixedSet_finite (A : TriangleArrangement) : A.fixedSet.Finite := by
  have hsub : A.fixedSet ⊆ A.space := fun _ hx ↦ hx.1
  have heq : A.fixedSet = ⋃ i : Fin 3, (A.fixedSet ∩ (A.line i : Set Plane2D)) := by
    rw [← inter_iUnion, ← space_def, inter_eq_self_of_subset_left hsub]
  rw [heq]; exact finite_iUnion A.finite_fixedSet_inter_line
/-- Every `TriangleArrangement` has at most $6$ fixed points under `T`. -/
theorem ncard_fixedSet_le_six (A : TriangleArrangement) : A.fixedSet.ncard ≤ 6 := by
  have heq : A.fixedSet =
      (A.fixedSet ∩ (A.line 0 : Set Plane2D)) ∪
        ((A.fixedSet ∩ (A.line 1 : Set Plane2D)) ∪ (A.fixedSet ∩ (A.line 2 : Set Plane2D))) := by
    ext x; simp only [mem_union, mem_inter_iff]; refine ⟨fun hx ↦ ?_, ?_⟩
    · rcases mem_space_iff.mp hx.1 with ⟨i, hi⟩; fin_cases i
      · exact .inl ⟨hx, hi⟩
      · exact .inr (.inl ⟨hx, hi⟩)
      · exact .inr (.inr ⟨hx, hi⟩)
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  rw [heq]
  have hu := (ncard_union_le (A.fixedSet ∩ (A.line 0 : Set Plane2D))
    ((A.fixedSet ∩ (A.line 1 : Set Plane2D)) ∪ (A.fixedSet ∩ (A.line 2 : Set Plane2D)))).trans
    (Nat.add_le_add_left (ncard_union_le _ _) _)
  linarith [hu, A.ncard_fixedSet_inter_line_le_two 0,
    A.ncard_fixedSet_inter_line_le_two 1, A.ncard_fixedSet_inter_line_le_two 2]
/-- Every `TriangleArrangement` has at least $3$ fixed points under `T`. -/
theorem three_le_ncard_fixedSet (A : TriangleArrangement) : 3 ≤ A.fixedSet.ncard := by
  have hsub : range A.bisectorPoint ⊆ A.fixedSet := by
    rintro _ ⟨i, rfl⟩; exact A.isFixedPt_bisectorPoint i
  have hcard : (range A.bisectorPoint).ncard = 3 := by
    rw [ncard_range_of_injective A.bisectorPoint_injective, Nat.card_fin]
  rw [← hcard]; exact ncard_le_ncard hsub A.fixedSet_finite

end TriangleArrangement

/-! ### Canonical benchmark arrangements: isosceles, equilateral, and right-isosceles -/

private def isoscelesVertices (α : ℝ) : Fin 3 → Plane2D :=
  ![pt2 0 (Real.cos (α / 2)), pt2 (-Real.sin (α / 2)) 0, pt2 (Real.sin (α / 2)) 0]
private theorem affineIndependent_isoscelesVertices {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) :
    AffineIndependent ℝ (isoscelesVertices α) := by
  have hsin : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (isoscelesVertices α) 0,
    Fintype.linearIndependent_iff]; intro g hg i
  let i₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩; let i₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
  have hsum : g i₁ • (pt2 (-Real.sin (α / 2)) 0 -ᵥ pt2 0 (Real.cos (α / 2))) +
      g i₂ • (pt2 (Real.sin (α / 2)) 0 -ᵥ pt2 0 (Real.cos (α / 2))) = 0 := by
    have hsub : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i₁, i₂} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp [i₁, i₂] at hx ⊢
    rwa [hsub, Finset.sum_pair (by decide : i₁ ≠ i₂)] at hg
  rw [← pt2_zero] at hsum; simp only [pt2_vsub, smul_pt2, pt2_add, pt2_eq_iff] at hsum
  have hdiff : g i₁ - g i₂ = 0 := by nlinarith [hsum.1, hsin]
  have hadd : g i₁ + g i₂ = 0 := by nlinarith [hsum.2, hcos]
  rcases i with ⟨x, hx⟩; fin_cases x
  · exact (hx rfl).elim
  · change g i₁ = 0; linarith
  · change g i₂ = 0; linarith
/-- Canonical unit-leg isosceles `TriangleArrangement` with apex angle $\alpha \in (0, \pi)$ at
`vertex 0 = pt2 0 (cos (α / 2))` and base vertices `pt2 (∓ sin (α / 2)) 0`. -/
def isoscelesArrangement (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) : TriangleArrangement :=
  TriangleArrangement.ofTriangle ⟨isoscelesVertices α, affineIndependent_isoscelesVertices hα0 hαpi⟩
@[simp] theorem isoscelesArrangement_vertex_zero (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) :
    (isoscelesArrangement α hα0 hαpi).vertex 0 = pt2 0 (Real.cos (α / 2)) := by
  simp [isoscelesArrangement, isoscelesVertices]
@[simp] theorem isoscelesArrangement_vertex_one (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) :
    (isoscelesArrangement α hα0 hαpi).vertex 1 = pt2 (-Real.sin (α / 2)) 0 := by
  simp [isoscelesArrangement, isoscelesVertices]
@[simp] theorem isoscelesArrangement_vertex_two (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) :
    (isoscelesArrangement α hα0 hαpi).vertex 2 = pt2 (Real.sin (α / 2)) 0 := by
  simp [isoscelesArrangement, isoscelesVertices]
theorem isoscelesArrangement_dist_zero_one (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) :
    dist ((isoscelesArrangement α hα0 hαpi).vertex 0)
      ((isoscelesArrangement α hα0 hαpi).vertex 1) = 1 := by
  rw [isoscelesArrangement_vertex_zero, isoscelesArrangement_vertex_one, dist_pt2,
    show (0 - -Real.sin (α / 2)) ^ 2 + (Real.cos (α / 2) - 0) ^ 2 = 1 by
      nlinarith [Real.sin_sq_add_cos_sq (α / 2)], Real.sqrt_one]
theorem isoscelesArrangement_dist_zero_two (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) :
    dist ((isoscelesArrangement α hα0 hαpi).vertex 0)
      ((isoscelesArrangement α hα0 hαpi).vertex 2) = 1 := by
  rw [isoscelesArrangement_vertex_zero, isoscelesArrangement_vertex_two, dist_pt2,
    show (0 - Real.sin (α / 2)) ^ 2 + (Real.cos (α / 2) - 0) ^ 2 = 1 by
      nlinarith [Real.sin_sq_add_cos_sq (α / 2)], Real.sqrt_one]
theorem isoscelesArrangement_dist_one_two (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) :
    dist ((isoscelesArrangement α hα0 hαpi).vertex 1)
      ((isoscelesArrangement α hα0 hαpi).vertex 2) = 2 * Real.sin (α / 2) := by
  have hsin : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [isoscelesArrangement_vertex_one, isoscelesArrangement_vertex_two, dist_pt2,
    show (-Real.sin (α / 2) - Real.sin (α / 2)) ^ 2 + (0 - 0) ^ 2 =
      (2 * Real.sin (α / 2)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
@[simp] theorem isoscelesArrangement_interiorAngle_zero (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) :
    (isoscelesArrangement α hα0 hαpi).interiorAngle 0 = α := by
  set A := isoscelesArrangement α hα0 hαpi
  rw [TriangleArrangement.interiorAngle_def]; change ∠ (A.vertex 1) (A.vertex 0) (A.vertex 2) = α
  have hlaw := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    (A.vertex 1) (A.vertex 0) (A.vertex 2)
  rw [dist_comm (A.vertex 1) (A.vertex 0), dist_comm (A.vertex 2) (A.vertex 0),
    isoscelesArrangement_dist_zero_one α hα0 hαpi, isoscelesArrangement_dist_zero_two α hα0 hαpi,
    isoscelesArrangement_dist_one_two α hα0 hαpi] at hlaw
  have hcos_double : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (α / 2)]
  exact Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨hα0.le, hαpi.le⟩
    (by nlinarith [hlaw, hcos_double])
@[simp] theorem isoscelesArrangement_interiorAngle_one (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) :
    (isoscelesArrangement α hα0 hαpi).interiorAngle 1 = (π - α) / 2 := by
  set A := isoscelesArrangement α hα0 hαpi
  have hd : dist (A.vertex 0) (A.vertex 1) = dist (A.vertex 0) (A.vertex 2) := by
    rw [isoscelesArrangement_dist_zero_one α hα0 hαpi,
      isoscelesArrangement_dist_zero_two α hα0 hαpi]
  have h12 : A.interiorAngle 1 = A.interiorAngle 2 := by
    change ∠ (A.vertex 2) (A.vertex 1) (A.vertex 0) = ∠ (A.vertex 0) (A.vertex 2) (A.vertex 1)
    rw [angle_comm]; exact angle_eq_angle_of_dist_eq hd
  have hsum := A.sum_interiorAngle_eq_pi
  rw [Fin.sum_univ_three, isoscelesArrangement_interiorAngle_zero] at hsum; linarith
@[simp] theorem isoscelesArrangement_interiorAngle_two (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) :
    (isoscelesArrangement α hα0 hαpi).interiorAngle 2 = (π - α) / 2 := by
  have hsum := (isoscelesArrangement α hα0 hαpi).sum_interiorAngle_eq_pi
  rw [Fin.sum_univ_three, isoscelesArrangement_interiorAngle_zero,
    isoscelesArrangement_interiorAngle_one] at hsum; linarith
/-- Canonical unit-side equilateral `TriangleArrangement` ($\alpha = \pi / 3$). -/
def equilateralArrangement : TriangleArrangement :=
  isoscelesArrangement (π / 3) (by positivity) (by linarith [Real.pi_pos])
theorem equilateralArrangement_def :
    equilateralArrangement =
      isoscelesArrangement (π / 3) (by positivity) (by linarith [Real.pi_pos]) := by rfl
@[simp] theorem equilateralArrangement_interiorAngle (i : Fin 3) :
    equilateralArrangement.interiorAngle i = π / 3 := by
  rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) i with rfl | rfl | rfl
  · simp [equilateralArrangement]
  · rw [equilateralArrangement, isoscelesArrangement_interiorAngle_one]; ring
  · rw [equilateralArrangement, isoscelesArrangement_interiorAngle_two]; ring
@[simp] theorem equilateralArrangement_sideLength (i : Fin 3) :
    equilateralArrangement.sideLength i = 1 := by
  rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) i with rfl | rfl | rfl
  · change dist (equilateralArrangement.vertex 1) (equilateralArrangement.vertex 2) = 1
    rw [equilateralArrangement, isoscelesArrangement_dist_one_two,
      show π / 3 / 2 = π / 6 by ring, Real.sin_pi_div_six]; ring
  · change dist (equilateralArrangement.vertex 2) (equilateralArrangement.vertex 0) = 1
    rw [dist_comm, equilateralArrangement, isoscelesArrangement_dist_zero_two]
  · change dist (equilateralArrangement.vertex 0) (equilateralArrangement.vertex 1) = 1
    rw [equilateralArrangement, isoscelesArrangement_dist_zero_one]
/-- Canonical unit-leg right-isosceles `TriangleArrangement` ($\alpha = \pi / 2$). -/
def rightIsoscelesArrangement : TriangleArrangement :=
  isoscelesArrangement (π / 2) (by positivity) (by linarith [Real.pi_pos])
theorem rightIsoscelesArrangement_def :
    rightIsoscelesArrangement =
      isoscelesArrangement (π / 2) (by positivity) (by linarith [Real.pi_pos]) := by rfl
@[simp] theorem rightIsoscelesArrangement_interiorAngle_zero :
    rightIsoscelesArrangement.interiorAngle 0 = π / 2 := by simp [rightIsoscelesArrangement]
@[simp] theorem rightIsoscelesArrangement_interiorAngle_one :
    rightIsoscelesArrangement.interiorAngle 1 = π / 4 := by
  rw [rightIsoscelesArrangement, isoscelesArrangement_interiorAngle_one]; ring
@[simp] theorem rightIsoscelesArrangement_interiorAngle_two :
    rightIsoscelesArrangement.interiorAngle 2 = π / 4 := by
  rw [rightIsoscelesArrangement, isoscelesArrangement_interiorAngle_two]; ring

end Papers.arxiv_2408_16019

end
