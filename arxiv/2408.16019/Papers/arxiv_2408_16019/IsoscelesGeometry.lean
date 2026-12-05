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

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2408_16019.Defs

import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Boundary-Restricted Projection Map, Reflection Symmetry, and 1D Isosceles Transitions

Boundary forward invariance on acute and right triangles, the general boundary-restricted
projection map $T_{\partial Q} : \partial Q \to \partial Q$, horizontal reflection equivariance
(`reflectX`), and exact one-dimensional coordinate parameterizations and single-step transition
formulas along the base and legs of `isoscelesArrangement`, formalized in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2408_16019.TriangleArrangement.IsAcuteOrRight`,
  `Papers.arxiv_2408_16019.TriangleArrangement.projMap_mem_boundary_of_isAcuteOrRight`,
  `Papers.arxiv_2408_16019.TriangleArrangement.edgeProjDist`,
  `Papers.arxiv_2408_16019.TriangleArrangement.boundaryProjMap`,
  `Papers.arxiv_2408_16019.TriangleArrangement.boundaryProjMap_mem_boundary`,
  `Papers.arxiv_2408_16019.TriangleArrangement.boundaryProjMap_eq_projMap_of_isAcuteOrRight`,
  `Papers.arxiv_2408_16019.TriangleArrangement.boundaryOrbit`,
  `Papers.arxiv_2408_16019.TriangleArrangement.boundaryFixedSet`,
  `Papers.arxiv_2408_16019.TriangleArrangement.boundaryPreimageClosure`.
* `Papers.arxiv_2408_16019.reflectX`,
  `Papers.arxiv_2408_16019.isoscelesArrangement_projMap_reflectX`,
  `Papers.arxiv_2408_16019.isoscelesArrangement_boundaryProjMap_reflectX`.
* `Papers.arxiv_2408_16019.isoscelesBaseAngle`, `Papers.arxiv_2408_16019.basePt`,
  `Papers.arxiv_2408_16019.leftLegPt`, `Papers.arxiv_2408_16019.rightLegPt`,
  `Papers.arxiv_2408_16019.isoscelesLegBisectorCoord`,
  `Papers.arxiv_2408_16019.projMap_basePt_of_pos`,
  `Papers.arxiv_2408_16019.projMap_basePt_of_neg`,
  `Papers.arxiv_2408_16019.projMap_leftLegPt_of_gt`,
  `Papers.arxiv_2408_16019.projMap_leftLegPt_of_lt`,
  `Papers.arxiv_2408_16019.projMap_rightLegPt_of_gt`,
  `Papers.arxiv_2408_16019.projMap_rightLegPt_of_lt`.

## Source correspondence

* `main.tex` (`\label{sec3}`, line 240): restriction of $T$ to
  the triangle boundary $\partial Q \to \partial Q$ (including obtuse single-edge projection)
  and parameterization of isosceles triangles with interior angles $\alpha$ and
  $\beta = \gamma = (\pi - \alpha) / 2$.
-/

public section
noncomputable section

open Affine EuclideanGeometry Module Set
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2408_16019

/-! ### Boundary forward invariance and boundary-restricted projection map $T_{\partial Q}$ -/

namespace TriangleArrangement

/-- An open triangle edge `A.openEdge i` is disjoint from every other arrangement line `A.line j`
(`i ≠ j`). -/
theorem disjoint_openEdge_line {A : TriangleArrangement} {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (A.openEdge i) (A.line j) := by
  rw [disjoint_left]
  intro x hxi hxj
  have hxl : x ∈ A.line i := A.openEdge_subset_line i hxi
  have hcoord : A.lineCoord i x ∈ Ioo (0 : ℝ) 1 := (A.mem_openEdge_iff_of_mem_line hxl).mp hxi
  rcases (by decide : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ b = a + 2) i j hij with rfl | rfl
  · have hx_eq := A.eq_vertex_of_mem_lines
      ((by decide : ∀ m : Fin 3, m + 2 ≠ m) i) (succ_one_ne_succ_two i).symm
      ((by decide : ∀ m : Fin 3, m ≠ m + 1) i) hxl hxj
    rw [hx_eq, A.lineCoord_vertex_succ_two i] at hcoord
    exact lt_irrefl (1 : ℝ) hcoord.2
  · have hx_eq := A.eq_vertex_of_mem_lines
      ((by decide : ∀ m : Fin 3, m + 1 ≠ m) i) (succ_one_ne_succ_two i)
      ((by decide : ∀ m : Fin 3, m ≠ m + 2) i) hxl hxj
    rw [hx_eq, A.lineCoord_vertex_succ_one i] at hcoord
    exact lt_irrefl (0 : ℝ) hcoord.1

/-- Distinct open edges of `A` are disjoint. -/
theorem disjoint_openEdge {A : TriangleArrangement} {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (A.openEdge i) (A.openEdge j) :=
  (A.disjoint_openEdge_line hij).mono_right (A.openEdge_subset_line j)

/-- Exact cosine formula for the affine coordinate of the opposite altitude foot
`A.lineProj j (A.vertex j)` along `A.line j`. -/
theorem lineCoord_vertex (A : TriangleArrangement) (j : Fin 3) :
    A.lineCoord j (A.vertex j) =
      Real.cos (A.interiorAngle (j + 1)) * dist (A.vertex j) (A.vertex (j + 1)) /
        A.sideLength j := by
  have hang : A.interiorAngle (j + 1) =
      InnerProductGeometry.angle (A.vertex j -ᵥ A.vertex (j + 1))
        (A.vertex (j + 2) -ᵥ A.vertex (j + 1)) := by
    rw [A.interiorAngle_def (j + 1),
      (by decide : ∀ m : Fin 3, m + 1 + 1 = m + 2) j,
      (by decide : ∀ m : Fin 3, m + 1 + 2 = m) j, angle_comm]
    rfl
  have hinner : ⟪A.vertex j -ᵥ A.vertex (j + 1), A.vertex (j + 2) -ᵥ A.vertex (j + 1)⟫ =
      Real.cos (A.interiorAngle (j + 1)) *
        (‖A.vertex j -ᵥ A.vertex (j + 1)‖ * ‖A.vertex (j + 2) -ᵥ A.vertex (j + 1)‖) := by
    rw [hang, InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  have hn1 : ‖A.vertex j -ᵥ A.vertex (j + 1)‖ = dist (A.vertex j) (A.vertex (j + 1)) :=
    (dist_eq_norm _ _).symm
  have hn2 : ‖A.vertex (j + 2) -ᵥ A.vertex (j + 1)‖ = A.sideLength j := by
    rw [A.sideLength_def, dist_comm, dist_eq_norm]; rfl
  rw [A.lineCoord_def, hinner, hn1, hn2, ← mul_assoc, sq,
    mul_div_mul_right _ _ (A.sideLength_ne_zero j)]

/-- Complementary cosine formula `1 - A.lineCoord j (A.vertex j)` along `A.line j`. -/
theorem one_sub_lineCoord_vertex (A : TriangleArrangement) (j : Fin 3) :
    1 - A.lineCoord j (A.vertex j) =
      Real.cos (A.interiorAngle (j + 2)) * dist (A.vertex j) (A.vertex (j + 2)) /
        A.sideLength j := by
  have hang : A.interiorAngle (j + 2) =
      InnerProductGeometry.angle (A.vertex j -ᵥ A.vertex (j + 2))
        (A.vertex (j + 1) -ᵥ A.vertex (j + 2)) := by
    rw [A.interiorAngle_def (j + 2),
      (by decide : ∀ m : Fin 3, m + 2 + 1 = m) j,
      (by decide : ∀ m : Fin 3, m + 2 + 2 = m + 1) j]
    rfl
  have hinner : ⟪A.vertex j -ᵥ A.vertex (j + 2), A.vertex (j + 1) -ᵥ A.vertex (j + 2)⟫ =
      Real.cos (A.interiorAngle (j + 2)) *
        (‖A.vertex j -ᵥ A.vertex (j + 2)‖ * ‖A.vertex (j + 1) -ᵥ A.vertex (j + 2)‖) := by
    rw [hang, InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  have hn1 : ‖A.vertex j -ᵥ A.vertex (j + 2)‖ = dist (A.vertex j) (A.vertex (j + 2)) :=
    (dist_eq_norm _ _).symm
  have hn2 : ‖A.vertex (j + 1) -ᵥ A.vertex (j + 2)‖ = A.sideLength j := by
    rw [A.sideLength_def, dist_eq_norm]; rfl
  have hsq : ⟪A.vertex (j + 2) -ᵥ A.vertex (j + 1), A.vertex (j + 2) -ᵥ A.vertex (j + 1)⟫ =
      A.sideLength j ^ 2 := by
    rw [real_inner_self_eq_norm_sq, A.sideLength_def, dist_comm, dist_eq_norm]; rfl
  have hdiff : A.sideLength j ^ 2 -
      ⟪A.vertex j -ᵥ A.vertex (j + 1), A.vertex (j + 2) -ᵥ A.vertex (j + 1)⟫ =
      ⟪A.vertex j -ᵥ A.vertex (j + 2), A.vertex (j + 1) -ᵥ A.vertex (j + 2)⟫ := by
    rw [← hsq]
    have hv : A.vertex j -ᵥ A.vertex (j + 2) =
        (A.vertex j -ᵥ A.vertex (j + 1)) - (A.vertex (j + 2) -ᵥ A.vertex (j + 1)) := by
      simp only [vsub_eq_sub]; abel
    have hw : A.vertex (j + 1) -ᵥ A.vertex (j + 2) =
        -(A.vertex (j + 2) -ᵥ A.vertex (j + 1)) := by
      simp only [vsub_eq_sub]; abel
    rw [hv, hw, inner_neg_right, inner_sub_left]; ring
  have hne : A.sideLength j ^ 2 ≠ 0 := pow_ne_zero 2 (A.sideLength_ne_zero j)
  rw [A.lineCoord_def, one_sub_div hne, hdiff, hinner, hn1, hn2, ← mul_assoc, sq,
    mul_div_mul_right _ _ (A.sideLength_ne_zero j)]

/-- Predicate stating that every interior angle of `A` is at most $\pi / 2$ (acute or right
triangle). -/
def IsAcuteOrRight (A : TriangleArrangement) : Prop :=
  ∀ i : Fin 3, A.interiorAngle i ≤ π / 2

theorem isAcuteOrRight_def (A : TriangleArrangement) :
    A.IsAcuteOrRight = ∀ i : Fin 3, A.interiorAngle i ≤ π / 2 := by rfl

@[simp, grind =] theorem isAcuteOrRight_iff {A : TriangleArrangement} :
    A.IsAcuteOrRight ↔ ∀ i : Fin 3, A.interiorAngle i ≤ π / 2 := by rfl

/-- When `A` is acute or right, every vertex projects orthogonally into every closed edge. -/
theorem lineProj_vertex_mem_edge_of_isAcuteOrRight {A : TriangleArrangement}
    (hA : A.IsAcuteOrRight) (j m : Fin 3) :
    A.lineProj j (A.vertex m) ∈ A.edge j := by
  rcases (by decide : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2) j m with rfl | rfl | rfl
  · rw [A.mem_edge_iff_of_mem_line (A.lineProj_mem_line m (A.vertex m)), A.lineCoord_lineProj]
    have hc1 : 0 ≤ Real.cos (A.interiorAngle (m + 1)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [A.interiorAngle_pos (m + 1), Real.pi_pos], hA _⟩
    have hc2 : 0 ≤ Real.cos (A.interiorAngle (m + 2)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [A.interiorAngle_pos (m + 2), Real.pi_pos], hA _⟩
    have h0 : 0 ≤ A.lineCoord m (A.vertex m) := by
      rw [A.lineCoord_vertex]
      exact div_nonneg (mul_nonneg hc1 dist_nonneg) (A.sideLength_pos m).le
    have h1 : 0 ≤ 1 - A.lineCoord m (A.vertex m) := by
      rw [A.one_sub_lineCoord_vertex]
      exact div_nonneg (mul_nonneg hc2 dist_nonneg) (A.sideLength_pos m).le
    exact ⟨h0, by linarith⟩
  · rw [A.lineProj_of_mem_line (vertex_mem_line.mpr ((by decide : ∀ k : Fin 3, k ≠ k + 1) j))]
    exact A.left_vertex_mem_edge j
  · rw [A.lineProj_of_mem_line (vertex_mem_line.mpr ((by decide : ∀ k : Fin 3, k ≠ k + 2) j))]
    exact A.right_vertex_mem_edge j

/-- When `A` is acute or right, every point of $\partial Q$ projects orthogonally into `A.edge j`
for every `j`. -/
theorem lineProj_mem_edge_of_isAcuteOrRight {A : TriangleArrangement} (hA : A.IsAcuteOrRight)
    (j : Fin 3) {x : Plane2D} (hx : x ∈ A.boundary) :
    A.lineProj j x ∈ A.edge j := by
  rcases A.mem_boundary_iff.mp hx with ⟨i, hxi⟩
  have hxl : x ∈ A.line i := A.edge_subset_line i hxi
  have ht : A.lineCoord i x ∈ Icc (0 : ℝ) 1 := (A.mem_edge_iff_of_mem_line hxl).mp hxi
  have hv1 := A.lineProj_vertex_mem_edge_of_isAcuteOrRight hA j (i + 1)
  have hv2 := A.lineProj_vertex_mem_edge_of_isAcuteOrRight hA j (i + 2)
  rw [A.edge_def] at hv1 hv2 ⊢
  rw [← A.lineAt_lineCoord hxl, A.lineAt_def, A.lineProj_lineMap]
  exact Convex.lineMap_mem (convex_segment _ _) hv1 hv2 ht

/-- When `A` is acute or right, $\partial Q$ is forward invariant under `A.projMap`. -/
theorem projMap_mem_boundary_of_isAcuteOrRight {A : TriangleArrangement} (hA : A.IsAcuteOrRight)
    {x : Plane2D} (hx : x ∈ A.boundary) :
    A.projMap x ∈ A.boundary := by
  rw [A.projMap_def]
  split_ifs
  · exact A.edge_subset_boundary 0 (A.lineProj_mem_edge_of_isAcuteOrRight hA 0 hx)
  · exact A.edge_subset_boundary 1 (A.lineProj_mem_edge_of_isAcuteOrRight hA 1 hx)
  · exact A.edge_subset_boundary 2 (A.lineProj_mem_edge_of_isAcuteOrRight hA 2 hx)
  · exact hx

/-- Iterated forward invariance of $\partial Q$ under `A.projMap` when `A` is acute or right. -/
theorem iterate_projMap_mem_boundary_of_isAcuteOrRight {A : TriangleArrangement}
    (hA : A.IsAcuteOrRight) {x : Plane2D} (hx : x ∈ A.boundary) (n : ℕ) :
    A.projMap^[n] x ∈ A.boundary := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact A.projMap_mem_boundary_of_isAcuteOrRight hA ih

/-- `A.lineProj i x` lies in the closed edge `A.edge i` iff `A.lineCoord i x ∈ [0, 1]`. -/
@[simp, grind =] theorem lineProj_mem_edge_iff {A : TriangleArrangement} {i : Fin 3}
    {x : Plane2D} :
    A.lineProj i x ∈ A.edge i ↔ 0 ≤ A.lineCoord i x ∧ A.lineCoord i x ≤ 1 := by
  rw [A.mem_edge_iff_of_mem_line (A.lineProj_mem_line i x), A.lineCoord_lineProj, mem_Icc]

/-- Effective perpendicular distance from `x` to the closed edge `A.edge i`: equals `A.lineDist i x`
when `A.lineProj i x ∈ A.edge i` (equivalently `0 ≤ A.lineCoord i x ≤ 1`) and `0` otherwise. -/
def edgeProjDist (A : TriangleArrangement) (i : Fin 3) (x : Plane2D) : ℝ :=
  if 0 ≤ A.lineCoord i x ∧ A.lineCoord i x ≤ 1 then A.lineDist i x else 0

theorem edgeProjDist_def (A : TriangleArrangement) (i : Fin 3) (x : Plane2D) :
    A.edgeProjDist i x =
      if 0 ≤ A.lineCoord i x ∧ A.lineCoord i x ≤ 1 then A.lineDist i x else 0 := by rfl

theorem edgeProjDist_of_lineProj_mem_edge {A : TriangleArrangement} {i : Fin 3} {x : Plane2D}
    (h : A.lineProj i x ∈ A.edge i) :
    A.edgeProjDist i x = A.lineDist i x := by
  have hc := A.lineProj_mem_edge_iff.mp h
  simp [edgeProjDist_def, hc]

theorem edgeProjDist_of_lineProj_notMem_edge {A : TriangleArrangement} {i : Fin 3} {x : Plane2D}
    (h : A.lineProj i x ∉ A.edge i) :
    A.edgeProjDist i x = 0 := by
  have hc := mt A.lineProj_mem_edge_iff.mpr h
  simp [edgeProjDist_def, hc]

theorem edgeProjDist_nonneg (A : TriangleArrangement) (i : Fin 3) (x : Plane2D) :
    0 ≤ A.edgeProjDist i x := by
  rw [edgeProjDist_def]; split_ifs
  · exact A.lineDist_nonneg i x
  · exact le_rfl

theorem edgeProjDist_le_lineDist (A : TriangleArrangement) (i : Fin 3) (x : Plane2D) :
    A.edgeProjDist i x ≤ A.lineDist i x := by
  rw [edgeProjDist_def]; split_ifs
  · exact le_rfl
  · exact A.lineDist_nonneg i x

theorem edgeProjDist_of_mem_line {A : TriangleArrangement} {i : Fin 3} {x : Plane2D}
    (hx : x ∈ A.line i) : A.edgeProjDist i x = 0 := by
  rw [edgeProjDist_def]; split_ifs
  · exact A.lineDist_eq_zero_iff.mpr hx
  · rfl

@[simp, grind =] theorem edgeProjDist_pos_iff {A : TriangleArrangement} {i : Fin 3} {x : Plane2D} :
    0 < A.edgeProjDist i x ↔ x ∉ A.line i ∧ A.lineProj i x ∈ A.edge i := by
  rw [A.lineProj_mem_edge_iff, edgeProjDist_def]; split_ifs with hmem
  · rw [A.lineDist_pos_iff]; exact ⟨fun h ↦ ⟨h, hmem⟩, And.left⟩
  · exact ⟨fun h ↦ (lt_irrefl 0 h).elim, fun ⟨_, h⟩ ↦ (hmem h).elim⟩

/-- Boundary-restricted piecewise projection map $T_{\partial Q} : \mathrm{Plane2D} \to
\mathrm{Plane2D}$ projecting `x` onto the unique closed edge `A.edge i` of strictly largest
positive `edgeProjDist` when one exists, and fixing `x` otherwise. On $\partial Q$, this maps
$\partial Q \to \partial Q$, agrees with `projMap` on all acute and right triangles, and maps to
the unique admissible edge projection when only one perpendicular edge projection exists in an
obtuse triangle. -/
def boundaryProjMap (A : TriangleArrangement) (x : Plane2D) : Plane2D :=
  if A.edgeProjDist 1 x < A.edgeProjDist 0 x ∧ A.edgeProjDist 2 x < A.edgeProjDist 0 x then
    A.lineProj 0 x
  else if A.edgeProjDist 0 x < A.edgeProjDist 1 x ∧ A.edgeProjDist 2 x < A.edgeProjDist 1 x then
    A.lineProj 1 x
  else if A.edgeProjDist 0 x < A.edgeProjDist 2 x ∧ A.edgeProjDist 1 x < A.edgeProjDist 2 x then
    A.lineProj 2 x
  else x

theorem boundaryProjMap_def (A : TriangleArrangement) (x : Plane2D) :
    A.boundaryProjMap x =
      if A.edgeProjDist 1 x < A.edgeProjDist 0 x ∧ A.edgeProjDist 2 x < A.edgeProjDist 0 x then
        A.lineProj 0 x
      else if A.edgeProjDist 0 x < A.edgeProjDist 1 x ∧
          A.edgeProjDist 2 x < A.edgeProjDist 1 x then
        A.lineProj 1 x
      else if A.edgeProjDist 0 x < A.edgeProjDist 2 x ∧
          A.edgeProjDist 1 x < A.edgeProjDist 2 x then
        A.lineProj 2 x
      else x := by rfl

/-- If `m` strictly maximizes `A.edgeProjDist · x`, then `A.boundaryProjMap x = A.lineProj m x`. -/
theorem boundaryProjMap_eq_lineProj_of_strictMax {A : TriangleArrangement} {m : Fin 3}
    {x : Plane2D} (hm : ∀ r : Fin 3, r ≠ m → A.edgeProjDist r x < A.edgeProjDist m x) :
    A.boundaryProjMap x = A.lineProj m x := by
  rw [boundaryProjMap_def]
  rcases (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) m with rfl | rfl | rfl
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

/-- Whenever `m` strictly maximizes `A.lineDist · x` and `A.lineProj m x ∈ A.edge m`,
`A.boundaryProjMap x` coincides with `A.lineProj m x` (and hence with `A.projMap x`). -/
theorem boundaryProjMap_eq_lineProj_of_lineDist_strictMax {A : TriangleArrangement} {m : Fin 3}
    {x : Plane2D} (hm : ∀ r : Fin 3, r ≠ m → A.lineDist r x < A.lineDist m x)
    (hedge : A.lineProj m x ∈ A.edge m) :
    A.boundaryProjMap x = A.lineProj m x := by
  refine A.boundaryProjMap_eq_lineProj_of_strictMax fun r hr ↦ ?_
  exact (A.edgeProjDist_le_lineDist r x).trans_lt
    ((A.edgeProjDist_of_lineProj_mem_edge hedge).symm ▸ hm r hr)

/-- On `A.line i` (`i, j, k` distinct), if `A.lineProj j x ∈ A.edge j`, `x ∉ A.line j`, and
`A.lineProj k x ∉ A.edge k`, then `A.boundaryProjMap x = A.lineProj j x` (unique admissible
edge projection in an obtuse triangle). -/
theorem boundaryProjMap_eq_of_unique_edgeProj {A : TriangleArrangement} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Plane2D} (hx : x ∈ A.line i)
    (hxj : x ∉ A.line j) (hj_in : A.lineProj j x ∈ A.edge j)
    (hk_out : A.lineProj k x ∉ A.edge k) :
    A.boundaryProjMap x = A.lineProj j x := by
  have hj_pos : 0 < A.edgeProjDist j x := A.edgeProjDist_pos_iff.mpr ⟨hxj, hj_in⟩
  refine A.boundaryProjMap_eq_lineProj_of_strictMax fun r hr ↦ ?_
  rcases (by decide : ∀ a b c r : Fin 3, a ≠ b → a ≠ c → b ≠ c → r ≠ b → r = a ∨ r = c)
    i j k r hij hik hjk hr with rfl | rfl
  · rwa [A.edgeProjDist_of_mem_line hx]
  · rw [A.edgeProjDist_of_lineProj_notMem_edge hk_out]; exact hj_pos

/-- The triangle boundary $\partial Q$ is forward invariant under `A.boundaryProjMap` for every
`TriangleArrangement` (acute, right, or obtuse). -/
theorem boundaryProjMap_mem_boundary {A : TriangleArrangement} {x : Plane2D}
    (hx : x ∈ A.boundary) : A.boundaryProjMap x ∈ A.boundary := by
  rw [boundaryProjMap_def]
  split_ifs with c0 c1 c2
  · have h0 : 0 < A.edgeProjDist 0 x := (A.edgeProjDist_nonneg 1 x).trans_lt c0.1
    exact A.edge_subset_boundary 0 (A.edgeProjDist_pos_iff.mp h0).2
  · have h1 : 0 < A.edgeProjDist 1 x := (A.edgeProjDist_nonneg 0 x).trans_lt c1.1
    exact A.edge_subset_boundary 1 (A.edgeProjDist_pos_iff.mp h1).2
  · have h2 : 0 < A.edgeProjDist 2 x := (A.edgeProjDist_nonneg 0 x).trans_lt c2.1
    exact A.edge_subset_boundary 2 (A.edgeProjDist_pos_iff.mp h2).2
  · exact hx

/-- Iterated forward invariance of $\partial Q$ under `A.boundaryProjMap`. -/
theorem iterate_boundaryProjMap_mem_boundary {A : TriangleArrangement} {x : Plane2D}
    (hx : x ∈ A.boundary) (n : ℕ) : A.boundaryProjMap^[n] x ∈ A.boundary := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact A.boundaryProjMap_mem_boundary ih

/-- When `A` is acute or right, `A.boundaryProjMap` agrees identically with `A.projMap` on
$\partial Q$. -/
theorem boundaryProjMap_eq_projMap_of_isAcuteOrRight {A : TriangleArrangement}
    (hA : A.IsAcuteOrRight) {x : Plane2D} (hx : x ∈ A.boundary) :
    A.boundaryProjMap x = A.projMap x := by
  have hd : ∀ i : Fin 3, A.edgeProjDist i x = A.lineDist i x := fun i ↦
    A.edgeProjDist_of_lineProj_mem_edge (A.lineProj_mem_edge_of_isAcuteOrRight hA i hx)
  rw [boundaryProjMap_def, A.projMap_def, hd 0, hd 1, hd 2]

/-- Iterates of `A.boundaryProjMap` and `A.projMap` agree on $\partial Q$ when `A` is acute or
right. -/
theorem iterate_boundaryProjMap_eq_projMap_of_isAcuteOrRight {A : TriangleArrangement}
    (hA : A.IsAcuteOrRight) {x : Plane2D} (hx : x ∈ A.boundary) (n : ℕ) :
    A.boundaryProjMap^[n] x = A.projMap^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      A.boundaryProjMap_eq_projMap_of_isAcuteOrRight hA
        (A.iterate_projMap_mem_boundary_of_isAcuteOrRight hA hx n)]

/-- The forward orbit of `x` under `A.boundaryProjMap`. -/
def boundaryOrbit (A : TriangleArrangement) (x : Plane2D) : Set Plane2D :=
  range fun n : ℕ ↦ A.boundaryProjMap^[n] x

theorem boundaryOrbit_def (A : TriangleArrangement) (x : Plane2D) :
    A.boundaryOrbit x = range fun n : ℕ ↦ A.boundaryProjMap^[n] x := by rfl

@[simp, grind =] theorem mem_boundaryOrbit_iff {A : TriangleArrangement} {x y : Plane2D} :
    y ∈ A.boundaryOrbit x ↔ ∃ n : ℕ, A.boundaryProjMap^[n] x = y := by rfl

/-- Fixed-point set of `A.boundaryProjMap` in $\partial Q$. -/
def boundaryFixedSet (A : TriangleArrangement) : Set Plane2D :=
  {x ∈ A.boundary | A.boundaryProjMap x = x}

theorem boundaryFixedSet_def (A : TriangleArrangement) :
    A.boundaryFixedSet = {x ∈ A.boundary | A.boundaryProjMap x = x} := by rfl

@[simp, grind =] theorem mem_boundaryFixedSet_iff {A : TriangleArrangement} {x : Plane2D} :
    x ∈ A.boundaryFixedSet ↔ x ∈ A.boundary ∧ A.boundaryProjMap x = x := by rfl

/-- Iterated preimage closure in $\partial Q$ of `A.boundaryFixedSet` under `A.boundaryProjMap`. -/
def boundaryPreimageClosure (A : TriangleArrangement) : Set Plane2D :=
  {x ∈ A.boundary | ∃ k : ℕ, A.boundaryProjMap^[k] x ∈ A.boundaryFixedSet}

theorem boundaryPreimageClosure_def (A : TriangleArrangement) :
    A.boundaryPreimageClosure =
      {x ∈ A.boundary | ∃ k : ℕ, A.boundaryProjMap^[k] x ∈ A.boundaryFixedSet} := by rfl

@[simp, grind =] theorem mem_boundaryPreimageClosure_iff {A : TriangleArrangement} {x : Plane2D} :
    x ∈ A.boundaryPreimageClosure ↔
      x ∈ A.boundary ∧ ∃ k : ℕ, A.boundaryProjMap^[k] x ∈ A.boundaryFixedSet := by rfl

theorem not_eventually_fixedPt_of_minimalPeriod_ge_two {f : Plane2D → Plane2D}
    {p : Plane2D} (hge : 2 ≤ Function.minimalPeriod f p) (k : ℕ) :
    f (f^[k] p) ≠ f^[k] p := by
  intro hfix
  set n := Function.minimalPeriod f p
  have hn_pos : 0 < n := by omega
  have hper : Function.IsPeriodicPt f n p := Function.isPeriodicPt_minimalPeriod f p
  have hiter_ge : ∀ m : ℕ, k ≤ m → f^[m] p = f^[k] p := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm, Function.iterate_add_apply]
    exact Function.IsFixedPt.iterate hfix d
  have hkn : k ≤ (k + 1) * n := by nlinarith
  have hp_eq : p = f^[k] p := by
    calc
      p = (f^[n])^[k + 1] p := (Function.IsFixedPt.iterate hper (k + 1)).symm
      _ = f^[(k + 1) * n] p := by rw [← Function.iterate_mul, mul_comm]
      _ = f^[k] p := hiter_ge ((k + 1) * n) hkn
  have hp_fix : Function.IsPeriodicPt f 1 p := by
    change f p = p; rw [hp_eq]; exact hfix
  have hle1 : n ≤ 1 := hp_fix.minimalPeriod_le Nat.one_pos
  omega

/-- No periodic point of `A.projMap` of minimal period at least `2` lies in `A.preimageClosure`. -/
theorem notMem_preimageClosure_of_minimalPeriod_ge_two {A : TriangleArrangement} {p : Plane2D}
    (hge : 2 ≤ Function.minimalPeriod A.projMap p) :
    p ∉ A.preimageClosure := by
  rw [A.mem_preimageClosure_iff]
  rintro ⟨_, k, hk⟩
  rw [A.mem_fixedSet_iff, A.isFixedPt_iff] at hk
  exact not_eventually_fixedPt_of_minimalPeriod_ge_two hge k hk.2

/-- No periodic point of `A.boundaryProjMap` of minimal period at least `2` lies in
`A.boundaryPreimageClosure`. -/
theorem notMem_boundaryPreimageClosure_of_minimalPeriod_ge_two {A : TriangleArrangement}
    {p : Plane2D} (hge : 2 ≤ Function.minimalPeriod A.boundaryProjMap p) :
    p ∉ A.boundaryPreimageClosure := by
  rw [A.mem_boundaryPreimageClosure_iff]
  rintro ⟨_, k, hk⟩
  rw [A.mem_boundaryFixedSet_iff] at hk
  exact not_eventually_fixedPt_of_minimalPeriod_ge_two hge k hk.2

end TriangleArrangement

/-! ### Horizontal reflection `reflectX` and equivariance on `isoscelesArrangement` -/

/-- Horizontal reflection $(x, y) \mapsto (-x, y)$ across the vertical symmetry axis in
`Plane2D`. -/
def reflectX (p : Plane2D) : Plane2D := pt2 (-p 0) (p 1)

theorem reflectX_def (p : Plane2D) : reflectX p = pt2 (-p 0) (p 1) := by rfl

@[simp, grind =] theorem reflectX_pt2 (x y : ℝ) : reflectX (pt2 x y) = pt2 (-x) y := by
  simp [reflectX_def]

@[simp] theorem reflectX_apply_zero (p : Plane2D) : reflectX p 0 = -p 0 := by simp [reflectX_def]
@[simp] theorem reflectX_apply_one (p : Plane2D) : reflectX p 1 = p 1 := by simp [reflectX_def]

theorem reflectX_involutive : Function.Involutive reflectX := fun p ↦ by
  conv_lhs => rw [← pt2_eta p, reflectX_pt2, reflectX_pt2, neg_neg]
  exact pt2_eta p

@[simp] theorem reflectX_reflectX (p : Plane2D) : reflectX (reflectX p) = p :=
  reflectX_involutive p

theorem reflectX_injective : Function.Injective reflectX := reflectX_involutive.injective

@[simp] theorem reflectX_eq_reflectX_iff {p q : Plane2D} :
    reflectX p = reflectX q ↔ p = q := reflectX_injective.eq_iff

theorem reflectX_add (p q : Plane2D) : reflectX (p + q) = reflectX p + reflectX q := by
  conv_lhs => rw [← pt2_eta p, ← pt2_eta q, pt2_add, reflectX_pt2]
  conv_rhs => rw [← pt2_eta p, ← pt2_eta q, reflectX_pt2, reflectX_pt2, pt2_add]
  rw [pt2_eq_iff]; exact ⟨by ring, rfl⟩

theorem reflectX_sub (p q : Plane2D) : reflectX (p - q) = reflectX p - reflectX q := by
  conv_lhs => rw [← pt2_eta p, ← pt2_eta q, pt2_sub, reflectX_pt2]
  conv_rhs => rw [← pt2_eta p, ← pt2_eta q, reflectX_pt2, reflectX_pt2, pt2_sub]
  rw [pt2_eq_iff]; exact ⟨by ring, rfl⟩

theorem reflectX_smul (c : ℝ) (p : Plane2D) : reflectX (c • p) = c • reflectX p := by
  conv_lhs => rw [← pt2_eta p, smul_pt2, reflectX_pt2]
  conv_rhs => rw [← pt2_eta p, reflectX_pt2, smul_pt2]
  simp

theorem reflectX_lineMap (p q : Plane2D) (t : ℝ) :
    reflectX (AffineMap.lineMap p q t) = AffineMap.lineMap (reflectX p) (reflectX q) t := by
  rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module', reflectX_add,
    reflectX_smul, reflectX_sub]

@[simp] theorem inner_reflectX (p q : Plane2D) : ⟪reflectX p, reflectX q⟫ = ⟪p, q⟫ := by
  conv_rhs => rw [← pt2_eta p, ← pt2_eta q]
  rw [reflectX_def, reflectX_def, inner_pt2, inner_pt2]; ring

@[simp] theorem dist_reflectX (p q : Plane2D) : dist (reflectX p) (reflectX q) = dist p q := by
  conv_rhs => rw [← pt2_eta p, ← pt2_eta q]
  rw [reflectX_def, reflectX_def, dist_pt2, dist_pt2]
  congr 1; ring

/-- Horizontal reflection permutes the vertices of `isoscelesArrangement α` by `i ↦ -i`
(fixing apex `0` and swapping base vertices `1` and `2`). -/
theorem reflectX_isoscelesArrangement_vertex (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (i : Fin 3) :
    reflectX ((isoscelesArrangement α hα0 hαpi).vertex i) =
      (isoscelesArrangement α hα0 hαpi).vertex (-i) := by
  rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) i with rfl | rfl | rfl
  · rw [(by decide : -(0 : Fin 3) = 0), isoscelesArrangement_vertex_zero, reflectX_pt2, neg_zero]
  · rw [(by decide : -(1 : Fin 3) = 2), isoscelesArrangement_vertex_one,
      isoscelesArrangement_vertex_two, reflectX_pt2, neg_neg]
  · rw [(by decide : -(2 : Fin 3) = 1), isoscelesArrangement_vertex_two,
      isoscelesArrangement_vertex_one, reflectX_pt2]

/-- `reflectX` maps `(isoscelesArrangement α).lineAt i t` to `lineAt (-i) (1 - t)`. -/
theorem reflectX_isoscelesArrangement_lineAt (α : ℝ) (hα0 : 0 < α) (hαpi : α < π)
    (i : Fin 3) (t : ℝ) :
    reflectX ((isoscelesArrangement α hα0 hαpi).lineAt i t) =
      (isoscelesArrangement α hα0 hαpi).lineAt (-i) (1 - t) := by
  set B := isoscelesArrangement α hα0 hαpi
  rw [B.lineAt_def, B.lineAt_def, reflectX_lineMap,
    reflectX_isoscelesArrangement_vertex, reflectX_isoscelesArrangement_vertex,
    (by decide : ∀ m : Fin 3, -(m + 1) = -m + 2) i,
    (by decide : ∀ m : Fin 3, -(m + 2) = -m + 1) i,
    AffineMap.lineMap_apply_one_sub]

@[simp] theorem reflectX_mem_isoscelesArrangement_line_iff {α : ℝ} {hα0 : 0 < α} {hαpi : α < π}
    {i : Fin 3} {p : Plane2D} :
    reflectX p ∈ (isoscelesArrangement α hα0 hαpi).line i ↔
      p ∈ (isoscelesArrangement α hα0 hαpi).line (-i) := by
  set B := isoscelesArrangement α hα0 hαpi
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases B.exists_lineAt_of_mem_line h with ⟨t, ht⟩
    have hp : p = reflectX (B.lineAt i t) := by rw [ht, reflectX_reflectX]
    rw [hp, reflectX_isoscelesArrangement_lineAt]
    exact B.lineAt_mem_line (-i) (1 - t)
  · rcases B.exists_lineAt_of_mem_line h with ⟨t, rfl⟩
    rw [reflectX_isoscelesArrangement_lineAt, neg_neg]
    exact B.lineAt_mem_line i (1 - t)

theorem reflectX_mem_isoscelesArrangement_space_iff {α : ℝ} {hα0 : 0 < α} {hαpi : α < π}
    {p : Plane2D} :
    reflectX p ∈ (isoscelesArrangement α hα0 hαpi).space ↔
      p ∈ (isoscelesArrangement α hα0 hαpi).space := by
  simp only [TriangleArrangement.mem_space_iff, reflectX_mem_isoscelesArrangement_line_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨-i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨-i, by simpa using hi⟩⟩

@[simp] theorem reflectX_mem_isoscelesArrangement_edge_iff {α : ℝ} {hα0 : 0 < α} {hαpi : α < π}
    {i : Fin 3} {p : Plane2D} :
    reflectX p ∈ (isoscelesArrangement α hα0 hαpi).edge i ↔
      p ∈ (isoscelesArrangement α hα0 hαpi).edge (-i) := by
  set B := isoscelesArrangement α hα0 hαpi
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hl : reflectX p ∈ B.line i := B.edge_subset_line i h
    rcases B.exists_lineAt_of_mem_line hl with ⟨t, ht⟩
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := B.lineAt_mem_edge_iff.mp (ht.symm ▸ h)
    have hp : p = B.lineAt (-i) (1 - t) := by
      rw [← reflectX_isoscelesArrangement_lineAt, ht, reflectX_reflectX]
    rw [hp, B.lineAt_mem_edge_iff]
    exact ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩
  · have hl : p ∈ B.line (-i) := B.edge_subset_line (-i) h
    rcases B.exists_lineAt_of_mem_line hl with ⟨t, rfl⟩
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := B.lineAt_mem_edge_iff.mp h
    rw [reflectX_isoscelesArrangement_lineAt, neg_neg, B.lineAt_mem_edge_iff]
    exact ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩

@[simp] theorem reflectX_mem_isoscelesArrangement_openEdge_iff {α : ℝ} {hα0 : 0 < α}
    {hαpi : α < π} {i : Fin 3} {p : Plane2D} :
    reflectX p ∈ (isoscelesArrangement α hα0 hαpi).openEdge i ↔
      p ∈ (isoscelesArrangement α hα0 hαpi).openEdge (-i) := by
  set B := isoscelesArrangement α hα0 hαpi
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hl : reflectX p ∈ B.line i := B.openEdge_subset_line i h
    rcases B.exists_lineAt_of_mem_line hl with ⟨t, ht⟩
    have ht_mem : t ∈ Ioo (0 : ℝ) 1 := B.lineAt_mem_openEdge_iff.mp (ht.symm ▸ h)
    have hp : p = B.lineAt (-i) (1 - t) := by
      rw [← reflectX_isoscelesArrangement_lineAt, ht, reflectX_reflectX]
    rw [hp, B.lineAt_mem_openEdge_iff]
    exact ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩
  · have hl : p ∈ B.line (-i) := B.openEdge_subset_line (-i) h
    rcases B.exists_lineAt_of_mem_line hl with ⟨t, rfl⟩
    have ht_mem : t ∈ Ioo (0 : ℝ) 1 := B.lineAt_mem_openEdge_iff.mp h
    rw [reflectX_isoscelesArrangement_lineAt, neg_neg, B.lineAt_mem_openEdge_iff]
    exact ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩

theorem reflectX_mem_isoscelesArrangement_boundary_iff {α : ℝ} {hα0 : 0 < α}
    {hαpi : α < π} {p : Plane2D} :
    reflectX p ∈ (isoscelesArrangement α hα0 hαpi).boundary ↔
      p ∈ (isoscelesArrangement α hα0 hαpi).boundary := by
  simp only [TriangleArrangement.mem_boundary_iff, reflectX_mem_isoscelesArrangement_edge_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨-i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨-i, by simpa using hi⟩⟩

/-- Orthogonal projection equivariance under `reflectX` on `isoscelesArrangement α`. -/
theorem isoscelesArrangement_lineProj_reflectX (α : ℝ) (hα0 : 0 < α) (hαpi : α < π)
    (i : Fin 3) (p : Plane2D) :
    (isoscelesArrangement α hα0 hαpi).lineProj i (reflectX p) =
      reflectX ((isoscelesArrangement α hα0 hαpi).lineProj (-i) p) := by
  set B := isoscelesArrangement α hα0 hαpi
  rw [B.lineProj_eq_iff]
  refine ⟨reflectX_mem_isoscelesArrangement_line_iff.mpr (B.lineProj_mem_line (-i) p),
    (Submodule.mem_orthogonal' _ _).mpr ?_⟩
  intro u hu
  rw [B.direction_line_eq_span i, Submodule.mem_span_singleton] at hu
  rcases hu with ⟨r, rfl⟩
  have hdir : reflectX (B.vertex (i + 2) -ᵥ B.vertex (i + 1)) ∈ (B.line (-i)).direction := by
    rw [vsub_eq_sub, reflectX_sub, reflectX_isoscelesArrangement_vertex,
      reflectX_isoscelesArrangement_vertex, ← vsub_eq_sub]
    exact AffineSubspace.vsub_mem_direction
      (B.vertex_mem_line.mpr ((by decide : ∀ m : Fin 3, -m ≠ -(m + 2)) i))
      (B.vertex_mem_line.mpr ((by decide : ∀ m : Fin 3, -m ≠ -(m + 1)) i))
  have horth := (Submodule.mem_orthogonal' _ _).mp (B.vsub_lineProj_mem_orthogonal (-i) p) _ hdir
  rw [vsub_eq_sub, ← reflectX_sub, real_inner_smul_right, ← inner_reflectX, reflectX_reflectX,
    ← vsub_eq_sub, horth, mul_zero]

@[simp] theorem isoscelesArrangement_lineDist_reflectX (α : ℝ) (hα0 : 0 < α) (hαpi : α < π)
    (i : Fin 3) (p : Plane2D) :
    (isoscelesArrangement α hα0 hαpi).lineDist i (reflectX p) =
      (isoscelesArrangement α hα0 hαpi).lineDist (-i) p := by
  set B := isoscelesArrangement α hα0 hαpi
  rw [B.lineDist_def, B.lineDist_def, isoscelesArrangement_lineProj_reflectX, dist_reflectX]

@[simp] theorem isoscelesArrangement_edgeProjDist_reflectX (α : ℝ) (hα0 : 0 < α) (hαpi : α < π)
    (i : Fin 3) (p : Plane2D) :
    (isoscelesArrangement α hα0 hαpi).edgeProjDist i (reflectX p) =
      (isoscelesArrangement α hα0 hαpi).edgeProjDist (-i) p := by
  set B := isoscelesArrangement α hα0 hαpi
  by_cases h : B.lineProj (-i) p ∈ B.edge (-i)
  · have hr : B.lineProj i (reflectX p) ∈ B.edge i := by
      rw [isoscelesArrangement_lineProj_reflectX, reflectX_mem_isoscelesArrangement_edge_iff]
      exact h
    rw [B.edgeProjDist_of_lineProj_mem_edge hr, B.edgeProjDist_of_lineProj_mem_edge h,
      isoscelesArrangement_lineDist_reflectX]
  · have hr : B.lineProj i (reflectX p) ∉ B.edge i := by
      rwa [isoscelesArrangement_lineProj_reflectX, reflectX_mem_isoscelesArrangement_edge_iff]
    rw [B.edgeProjDist_of_lineProj_notMem_edge hr, B.edgeProjDist_of_lineProj_notMem_edge h]

/-- `projMap` commutes with horizontal reflection `reflectX` on `isoscelesArrangement α`. -/
theorem isoscelesArrangement_projMap_reflectX (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (p : Plane2D) :
    (isoscelesArrangement α hα0 hαpi).projMap (reflectX p) =
      reflectX ((isoscelesArrangement α hα0 hαpi).projMap p) := by
  set B := isoscelesArrangement α hα0 hαpi
  have hd0 : B.lineDist 0 (reflectX p) = B.lineDist 0 p :=
    (by decide : -(0 : Fin 3) = 0) ▸ isoscelesArrangement_lineDist_reflectX α hα0 hαpi 0 p
  have hd1 : B.lineDist 1 (reflectX p) = B.lineDist 2 p :=
    (by decide : -(1 : Fin 3) = 2) ▸ isoscelesArrangement_lineDist_reflectX α hα0 hαpi 1 p
  have hd2 : B.lineDist 2 (reflectX p) = B.lineDist 1 p :=
    (by decide : -(2 : Fin 3) = 1) ▸ isoscelesArrangement_lineDist_reflectX α hα0 hαpi 2 p
  have hp0 : B.lineProj 0 (reflectX p) = reflectX (B.lineProj 0 p) :=
    (by decide : -(0 : Fin 3) = 0) ▸ isoscelesArrangement_lineProj_reflectX α hα0 hαpi 0 p
  have hp1 : B.lineProj 1 (reflectX p) = reflectX (B.lineProj 2 p) :=
    (by decide : -(1 : Fin 3) = 2) ▸ isoscelesArrangement_lineProj_reflectX α hα0 hαpi 1 p
  have hp2 : B.lineProj 2 (reflectX p) = reflectX (B.lineProj 1 p) :=
    (by decide : -(2 : Fin 3) = 1) ▸ isoscelesArrangement_lineProj_reflectX α hα0 hαpi 2 p
  rw [B.projMap_def (reflectX p), B.projMap_def p, hd0, hd1, hd2, hp0, hp1, hp2]
  by_cases h0 : B.lineDist 1 p < B.lineDist 0 p ∧ B.lineDist 2 p < B.lineDist 0 p
  · simp [h0]
  · have h0' : ¬(B.lineDist 2 p < B.lineDist 0 p ∧ B.lineDist 1 p < B.lineDist 0 p) :=
      fun h ↦ h0 ⟨h.2, h.1⟩
    simp only [h0, h0', ↓reduceIte]
    by_cases h1 : B.lineDist 0 p < B.lineDist 1 p ∧ B.lineDist 2 p < B.lineDist 1 p
    · have hn2 : ¬(B.lineDist 0 p < B.lineDist 2 p ∧ B.lineDist 1 p < B.lineDist 2 p) :=
        fun h ↦ lt_asymm h1.2 h.2
      simp [h1, hn2]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : B.lineDist 0 p < B.lineDist 2 p ∧ B.lineDist 1 p < B.lineDist 2 p
      · simp [h2]
      · simp [h2]

theorem isoscelesArrangement_iterate_projMap_reflectX (α : ℝ) (hα0 : 0 < α) (hαpi : α < π)
    (n : ℕ) (p : Plane2D) :
    (isoscelesArrangement α hα0 hαpi).projMap^[n] (reflectX p) =
      reflectX ((isoscelesArrangement α hα0 hαpi).projMap^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      isoscelesArrangement_projMap_reflectX]

/-- `boundaryProjMap` commutes with horizontal reflection `reflectX` on
`isoscelesArrangement α`. -/
theorem isoscelesArrangement_boundaryProjMap_reflectX (α : ℝ) (hα0 : 0 < α) (hαpi : α < π)
    (p : Plane2D) :
    (isoscelesArrangement α hα0 hαpi).boundaryProjMap (reflectX p) =
      reflectX ((isoscelesArrangement α hα0 hαpi).boundaryProjMap p) := by
  set B := isoscelesArrangement α hα0 hαpi
  have hd0 : B.edgeProjDist 0 (reflectX p) = B.edgeProjDist 0 p :=
    (by decide : -(0 : Fin 3) = 0) ▸ isoscelesArrangement_edgeProjDist_reflectX α hα0 hαpi 0 p
  have hd1 : B.edgeProjDist 1 (reflectX p) = B.edgeProjDist 2 p :=
    (by decide : -(1 : Fin 3) = 2) ▸ isoscelesArrangement_edgeProjDist_reflectX α hα0 hαpi 1 p
  have hd2 : B.edgeProjDist 2 (reflectX p) = B.edgeProjDist 1 p :=
    (by decide : -(2 : Fin 3) = 1) ▸ isoscelesArrangement_edgeProjDist_reflectX α hα0 hαpi 2 p
  have hp0 : B.lineProj 0 (reflectX p) = reflectX (B.lineProj 0 p) :=
    (by decide : -(0 : Fin 3) = 0) ▸ isoscelesArrangement_lineProj_reflectX α hα0 hαpi 0 p
  have hp1 : B.lineProj 1 (reflectX p) = reflectX (B.lineProj 2 p) :=
    (by decide : -(1 : Fin 3) = 2) ▸ isoscelesArrangement_lineProj_reflectX α hα0 hαpi 1 p
  have hp2 : B.lineProj 2 (reflectX p) = reflectX (B.lineProj 1 p) :=
    (by decide : -(2 : Fin 3) = 1) ▸ isoscelesArrangement_lineProj_reflectX α hα0 hαpi 2 p
  rw [B.boundaryProjMap_def (reflectX p), B.boundaryProjMap_def p, hd0, hd1, hd2, hp0, hp1, hp2]
  by_cases h0 : B.edgeProjDist 1 p < B.edgeProjDist 0 p ∧ B.edgeProjDist 2 p < B.edgeProjDist 0 p
  · simp [h0]
  · have h0' :
        ¬(B.edgeProjDist 2 p < B.edgeProjDist 0 p ∧ B.edgeProjDist 1 p < B.edgeProjDist 0 p) :=
      fun h ↦ h0 ⟨h.2, h.1⟩
    simp only [h0, h0', ↓reduceIte]
    by_cases h1 : B.edgeProjDist 0 p < B.edgeProjDist 1 p ∧ B.edgeProjDist 2 p < B.edgeProjDist 1 p
    · have hn2 :
          ¬(B.edgeProjDist 0 p < B.edgeProjDist 2 p ∧ B.edgeProjDist 1 p < B.edgeProjDist 2 p) :=
        fun h ↦ lt_asymm h1.2 h.2
      simp [h1, hn2]
    · simp only [h1, ↓reduceIte]
      by_cases h2 :
          B.edgeProjDist 0 p < B.edgeProjDist 2 p ∧ B.edgeProjDist 1 p < B.edgeProjDist 2 p
      · simp [h2]
      · simp [h2]

theorem isoscelesArrangement_iterate_boundaryProjMap_reflectX (α : ℝ) (hα0 : 0 < α)
    (hαpi : α < π) (n : ℕ) (p : Plane2D) :
    (isoscelesArrangement α hα0 hαpi).boundaryProjMap^[n] (reflectX p) =
      reflectX ((isoscelesArrangement α hα0 hαpi).boundaryProjMap^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      isoscelesArrangement_boundaryProjMap_reflectX]

/-! ### Exact 1D coordinates and single-step transition formulas on `isoscelesArrangement α` -/

/-- Equal base angle $\beta = (\pi - \alpha) / 2$ of an isosceles triangle with apex angle
$\alpha$. -/
def isoscelesBaseAngle (α : ℝ) : ℝ := (π - α) / 2

theorem isoscelesBaseAngle_def (α : ℝ) : isoscelesBaseAngle α = (π - α) / 2 := by rfl

@[simp] theorem cos_isoscelesBaseAngle (α : ℝ) :
    Real.cos (isoscelesBaseAngle α) = Real.sin (α / 2) := by
  rw [isoscelesBaseAngle_def, show (π - α) / 2 = π / 2 - α / 2 by ring, Real.cos_pi_div_two_sub]

@[simp] theorem sin_isoscelesBaseAngle (α : ℝ) :
    Real.sin (isoscelesBaseAngle α) = Real.cos (α / 2) := by
  rw [isoscelesBaseAngle_def, show (π - α) / 2 = π / 2 - α / 2 by ring, Real.sin_pi_div_two_sub]

/-- Acute or right characterization of `isoscelesArrangement α`: holds when `α ≤ π / 2`. -/
theorem isAcuteOrRight_isoscelesArrangement {α : ℝ} (hα0 : 0 < α) (hαpi : α < π)
    (hαle : α ≤ π / 2) :
    (isoscelesArrangement α hα0 hαpi).IsAcuteOrRight := by
  intro i
  rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) i with rfl | rfl | rfl
  · simpa using hαle
  · rw [isoscelesArrangement_interiorAngle_one]; linarith
  · rw [isoscelesArrangement_interiorAngle_two]; linarith

/-- Centered coordinate point `(w, 0)` along the horizontal base `line 0` of
`isoscelesArrangement α`. -/
def basePt (w : ℝ) : Plane2D := pt2 w 0

theorem basePt_def (w : ℝ) : basePt w = pt2 w 0 := by rfl

@[simp] theorem reflectX_basePt (w : ℝ) : reflectX (basePt w) = basePt (-w) := by
  simp [basePt_def]

@[simp] theorem basePt_eq_basePt_iff {w₁ w₂ : ℝ} : basePt w₁ = basePt w₂ ↔ w₁ = w₂ := by
  simp [basePt_def]

theorem basePt_eq_lineAt (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (w : ℝ) :
    basePt w =
      (isoscelesArrangement α hα0 hαpi).lineAt 0 ((w / Real.sin (α / 2) + 1) / 2) := by
  set B := isoscelesArrangement α hα0 hαpi
  have hs : Real.sin (α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  rw [B.lineAt_def 0, AffineMap.lineMap_apply_module']
  change basePt w = ((w / Real.sin (α / 2) + 1) / 2) • (B.vertex 2 - B.vertex 1) + B.vertex 1
  rw [isoscelesArrangement_vertex_one, isoscelesArrangement_vertex_two, basePt_def]
  simp only [pt2_sub, smul_pt2, pt2_add, pt2_eq_iff]
  exact ⟨by field_simp [hs]; ring, by ring⟩

@[simp] theorem basePt_mem_line_zero (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (w : ℝ) :
    basePt w ∈ (isoscelesArrangement α hα0 hαpi).line 0 := by
  rw [basePt_eq_lineAt α hα0 hαpi w]
  exact (isoscelesArrangement α hα0 hαpi).lineAt_mem_line 0 _

@[simp] theorem basePt_mem_edge_zero_iff {α : ℝ} {hα0 : 0 < α} {hαpi : α < π} {w : ℝ} :
    basePt w ∈ (isoscelesArrangement α hα0 hαpi).edge 0 ↔
      w ∈ Icc (-Real.sin (α / 2)) (Real.sin (α / 2)) := by
  have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [basePt_eq_lineAt α hα0 hαpi w, TriangleArrangement.lineAt_mem_edge_iff, mem_Icc, mem_Icc]
  constructor
  · rintro ⟨h0, h1⟩
    have hdiv0 : -1 ≤ w / Real.sin (α / 2) := by linarith
    have hdiv1 : w / Real.sin (α / 2) ≤ 1 := by linarith
    exact ⟨by rwa [le_div_iff₀ hs, neg_one_mul] at hdiv0,
      by rwa [div_le_iff₀ hs, one_mul] at hdiv1⟩
  · rintro ⟨h0, h1⟩
    have hdiv0 : -1 ≤ w / Real.sin (α / 2) := by rwa [le_div_iff₀ hs, neg_one_mul]
    have hdiv1 : w / Real.sin (α / 2) ≤ 1 := by rwa [div_le_iff₀ hs, one_mul]
    exact ⟨by linarith, by linarith⟩

@[simp] theorem basePt_mem_openEdge_zero_iff {α : ℝ} {hα0 : 0 < α} {hαpi : α < π} {w : ℝ} :
    basePt w ∈ (isoscelesArrangement α hα0 hαpi).openEdge 0 ↔
      w ∈ Ioo (-Real.sin (α / 2)) (Real.sin (α / 2)) := by
  have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [basePt_eq_lineAt α hα0 hαpi w, TriangleArrangement.lineAt_mem_openEdge_iff, mem_Ioo, mem_Ioo]
  constructor
  · rintro ⟨h0, h1⟩
    have hdiv0 : -1 < w / Real.sin (α / 2) := by linarith
    have hdiv1 : w / Real.sin (α / 2) < 1 := by linarith
    exact ⟨by rwa [lt_div_iff₀ hs, neg_one_mul] at hdiv0,
      by rwa [div_lt_iff₀ hs, one_mul] at hdiv1⟩
  · rintro ⟨h0, h1⟩
    have hdiv0 : -1 < w / Real.sin (α / 2) := by rwa [lt_div_iff₀ hs, neg_one_mul]
    have hdiv1 : w / Real.sin (α / 2) < 1 := by rwa [div_lt_iff₀ hs, one_mul]
    exact ⟨by linarith, by linarith⟩

/-- Apex-measured coordinate point along the left leg `line 2` (`u = 0` at apex `vertex 0`,
`u = 1` at `vertex 1`). -/
def leftLegPt (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (u : ℝ) : Plane2D :=
  (isoscelesArrangement α hα0 hαpi).lineAt 2 u

theorem leftLegPt_def (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (u : ℝ) :
    leftLegPt α hα0 hαpi u = (isoscelesArrangement α hα0 hαpi).lineAt 2 u := by rfl

theorem leftLegPt_eq_pt2 (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (u : ℝ) :
    leftLegPt α hα0 hαpi u = pt2 (-u * Real.sin (α / 2)) ((1 - u) * Real.cos (α / 2)) := by
  rw [leftLegPt_def, TriangleArrangement.lineAt_def, AffineMap.lineMap_apply_module']
  change u • ((isoscelesArrangement α hα0 hαpi).vertex 1 -
      (isoscelesArrangement α hα0 hαpi).vertex 0) +
    (isoscelesArrangement α hα0 hαpi).vertex 0 = _
  rw [isoscelesArrangement_vertex_zero, isoscelesArrangement_vertex_one]
  simp only [pt2_sub, smul_pt2, pt2_add, pt2_eq_iff]
  exact ⟨by ring, by ring⟩

@[simp] theorem leftLegPt_mem_line_two (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (u : ℝ) :
    leftLegPt α hα0 hαpi u ∈ (isoscelesArrangement α hα0 hαpi).line 2 :=
  (isoscelesArrangement α hα0 hαpi).lineAt_mem_line 2 u

@[simp] theorem leftLegPt_mem_edge_two_iff {α : ℝ} {hα0 : 0 < α} {hαpi : α < π} {u : ℝ} :
    leftLegPt α hα0 hαpi u ∈ (isoscelesArrangement α hα0 hαpi).edge 2 ↔ u ∈ Icc (0 : ℝ) 1 :=
  TriangleArrangement.lineAt_mem_edge_iff

@[simp] theorem leftLegPt_mem_openEdge_two_iff {α : ℝ} {hα0 : 0 < α} {hαpi : α < π} {u : ℝ} :
    leftLegPt α hα0 hαpi u ∈ (isoscelesArrangement α hα0 hαpi).openEdge 2 ↔ u ∈ Ioo (0 : ℝ) 1 :=
  TriangleArrangement.lineAt_mem_openEdge_iff

/-- Apex-measured coordinate point along the right leg `line 1` (`v = 0` at apex `vertex 0`,
`v = 1` at `vertex 2`). -/
def rightLegPt (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (v : ℝ) : Plane2D :=
  (isoscelesArrangement α hα0 hαpi).lineAt 1 (1 - v)

theorem rightLegPt_def (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (v : ℝ) :
    rightLegPt α hα0 hαpi v = (isoscelesArrangement α hα0 hαpi).lineAt 1 (1 - v) := by rfl

theorem rightLegPt_eq_pt2 (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (v : ℝ) :
    rightLegPt α hα0 hαpi v = pt2 (v * Real.sin (α / 2)) ((1 - v) * Real.cos (α / 2)) := by
  rw [rightLegPt_def, TriangleArrangement.lineAt_def, AffineMap.lineMap_apply_module']
  change (1 - v) • ((isoscelesArrangement α hα0 hαpi).vertex 0 -
      (isoscelesArrangement α hα0 hαpi).vertex 2) +
    (isoscelesArrangement α hα0 hαpi).vertex 2 = _
  rw [isoscelesArrangement_vertex_zero, isoscelesArrangement_vertex_two]
  simp only [pt2_sub, smul_pt2, pt2_add, pt2_eq_iff]
  exact ⟨by ring, by ring⟩

@[simp] theorem reflectX_leftLegPt (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (u : ℝ) :
    reflectX (leftLegPt α hα0 hαpi u) = rightLegPt α hα0 hαpi u := by
  rw [leftLegPt_def, reflectX_isoscelesArrangement_lineAt]; rfl

@[simp] theorem reflectX_rightLegPt (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (v : ℝ) :
    reflectX (rightLegPt α hα0 hαpi v) = leftLegPt α hα0 hαpi v := by
  rw [← reflectX_leftLegPt, reflectX_reflectX]

@[simp] theorem rightLegPt_mem_line_one (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (v : ℝ) :
    rightLegPt α hα0 hαpi v ∈ (isoscelesArrangement α hα0 hαpi).line 1 :=
  (isoscelesArrangement α hα0 hαpi).lineAt_mem_line 1 (1 - v)

@[simp] theorem rightLegPt_mem_edge_one_iff {α : ℝ} {hα0 : 0 < α} {hαpi : α < π} {v : ℝ} :
    rightLegPt α hα0 hαpi v ∈ (isoscelesArrangement α hα0 hαpi).edge 1 ↔ v ∈ Icc (0 : ℝ) 1 := by
  rw [rightLegPt_def, TriangleArrangement.lineAt_mem_edge_iff, mem_Icc, mem_Icc]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

@[simp] theorem rightLegPt_mem_openEdge_one_iff {α : ℝ} {hα0 : 0 < α} {hαpi : α < π} {v : ℝ} :
    rightLegPt α hα0 hαpi v ∈ (isoscelesArrangement α hα0 hαpi).openEdge 1 ↔ v ∈ Ioo (0 : ℝ) 1 := by
  rw [rightLegPt_def, TriangleArrangement.lineAt_mem_openEdge_iff, mem_Ioo, mem_Ioo]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Apex-measured coordinate $(1 + 2 \sin(\alpha / 2))^{-1}$ of the leg bisector points
`bisectorPoint 2` and `bisectorPoint 1` on `isoscelesArrangement α`. -/
def isoscelesLegBisectorCoord (α : ℝ) : ℝ :=
  1 / (1 + 2 * Real.sin (α / 2))

theorem isoscelesLegBisectorCoord_def (α : ℝ) :
    isoscelesLegBisectorCoord α = 1 / (1 + 2 * Real.sin (α / 2)) := by rfl

theorem isoscelesLegBisectorCoord_mem_Ioo {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) :
    isoscelesLegBisectorCoord α ∈ Ioo (0 : ℝ) 1 := by
  have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [isoscelesLegBisectorCoord_def]
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

@[simp] theorem isoscelesArrangement_bisectorPoint_zero (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) :
    (isoscelesArrangement α hα0 hαpi).bisectorPoint 0 = basePt 0 := by
  set B := isoscelesArrangement α hα0 hαpi
  rw [B.bisectorPoint_def, B.bisectorRatio_def]
  change B.lineAt 0 (dist (B.vertex 0) (B.vertex 1) /
      (dist (B.vertex 0) (B.vertex 1) + dist (B.vertex 0) (B.vertex 2))) = basePt 0
  rw [isoscelesArrangement_dist_zero_one, isoscelesArrangement_dist_zero_two,
    basePt_eq_lineAt α hα0 hαpi 0]
  congr 1; norm_num

@[simp] theorem isoscelesArrangement_bisectorPoint_two (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) :
    (isoscelesArrangement α hα0 hαpi).bisectorPoint 2 =
      leftLegPt α hα0 hαpi (isoscelesLegBisectorCoord α) := by
  set B := isoscelesArrangement α hα0 hαpi
  rw [B.bisectorPoint_def, B.bisectorRatio_def, leftLegPt_def, isoscelesLegBisectorCoord_def]
  change B.lineAt 2 (dist (B.vertex 2) (B.vertex 0) /
      (dist (B.vertex 2) (B.vertex 0) + dist (B.vertex 2) (B.vertex 1))) = _
  rw [dist_comm (B.vertex 2) (B.vertex 0), dist_comm (B.vertex 2) (B.vertex 1),
    isoscelesArrangement_dist_zero_two, isoscelesArrangement_dist_one_two]

@[simp] theorem isoscelesArrangement_bisectorPoint_one (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) :
    (isoscelesArrangement α hα0 hαpi).bisectorPoint 1 =
      rightLegPt α hα0 hαpi (isoscelesLegBisectorCoord α) := by
  set B := isoscelesArrangement α hα0 hαpi
  have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [B.bisectorPoint_def, B.bisectorRatio_def, rightLegPt_def, isoscelesLegBisectorCoord_def]
  change B.lineAt 1 (dist (B.vertex 1) (B.vertex 2) /
      (dist (B.vertex 1) (B.vertex 2) + dist (B.vertex 1) (B.vertex 0))) = _
  rw [dist_comm (B.vertex 1) (B.vertex 0), isoscelesArrangement_dist_one_two,
    isoscelesArrangement_dist_zero_one]
  congr 1; field_simp [(by positivity : 1 + 2 * Real.sin (α / 2) ≠ 0)]; ring

/-- Orthogonal projection of `basePt w` onto the left leg `line 2` of `isoscelesArrangement α`. -/
theorem lineProj_two_basePt (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (w : ℝ) :
    (isoscelesArrangement α hα0 hαpi).lineProj 2 (basePt w) =
      leftLegPt α hα0 hαpi
        (Real.sin (isoscelesBaseAngle α) ^ 2 - w * Real.cos (isoscelesBaseAngle α)) := by
  set B := isoscelesArrangement α hα0 hαpi
  rw [B.lineProj_eq_iff]
  refine ⟨leftLegPt_mem_line_two α hα0 hαpi _, (Submodule.mem_orthogonal' _ _).mpr ?_⟩
  intro z hz
  rw [B.direction_line_eq_span 2, Submodule.mem_span_singleton] at hz
  rcases hz with ⟨r, rfl⟩
  change ⟪basePt w -ᵥ leftLegPt α hα0 hαpi _, r • (B.vertex 1 -ᵥ B.vertex 0)⟫ = 0
  rw [real_inner_smul_right, basePt_def, leftLegPt_eq_pt2, sin_isoscelesBaseAngle,
    cos_isoscelesBaseAngle, isoscelesArrangement_vertex_zero, isoscelesArrangement_vertex_one,
    pt2_vsub, pt2_vsub, inner_pt2]
  linear_combination r * (w * Real.sin (α / 2) - Real.cos (α / 2) ^ 2) *
    Real.sin_sq_add_cos_sq (α / 2)

/-- Orthogonal projection of `basePt w` onto the right leg `line 1` of `isoscelesArrangement α`. -/
theorem lineProj_one_basePt (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (w : ℝ) :
    (isoscelesArrangement α hα0 hαpi).lineProj 1 (basePt w) =
      rightLegPt α hα0 hαpi
        (Real.sin (isoscelesBaseAngle α) ^ 2 + w * Real.cos (isoscelesBaseAngle α)) := by
  have h := isoscelesArrangement_lineProj_reflectX α hα0 hαpi 1 (basePt (-w))
  rw [(by decide : -(1 : Fin 3) = 2), reflectX_basePt, neg_neg, lineProj_two_basePt,
    reflectX_leftLegPt, neg_mul, sub_neg_eq_add] at h
  exact h

/-- Orthogonal projection of `leftLegPt u` onto the base `line 0` of `isoscelesArrangement α`. -/
theorem lineProj_zero_leftLegPt (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (u : ℝ) :
    (isoscelesArrangement α hα0 hαpi).lineProj 0 (leftLegPt α hα0 hαpi u) =
      basePt (-u * Real.cos (isoscelesBaseAngle α)) := by
  set B := isoscelesArrangement α hα0 hαpi
  rw [B.lineProj_eq_iff]
  refine ⟨basePt_mem_line_zero α hα0 hαpi _, (Submodule.mem_orthogonal' _ _).mpr ?_⟩
  intro z hz
  rw [B.direction_line_eq_span 0, Submodule.mem_span_singleton] at hz
  rcases hz with ⟨r, rfl⟩
  change ⟪leftLegPt α hα0 hαpi u -ᵥ basePt _, r • (B.vertex 2 -ᵥ B.vertex 1)⟫ = 0
  rw [real_inner_smul_right, leftLegPt_eq_pt2, basePt_def, cos_isoscelesBaseAngle,
    isoscelesArrangement_vertex_one, isoscelesArrangement_vertex_two, pt2_vsub, pt2_vsub, inner_pt2]
  ring

/-- Orthogonal projection of `rightLegPt v` onto the base `line 0` of `isoscelesArrangement α`. -/
theorem lineProj_zero_rightLegPt (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (v : ℝ) :
    (isoscelesArrangement α hα0 hαpi).lineProj 0 (rightLegPt α hα0 hαpi v) =
      basePt (v * Real.cos (isoscelesBaseAngle α)) := by
  have h := isoscelesArrangement_lineProj_reflectX α hα0 hαpi 0 (leftLegPt α hα0 hαpi v)
  rw [(by decide : -(0 : Fin 3) = 0), reflectX_leftLegPt, lineProj_zero_leftLegPt,
    reflectX_basePt, neg_mul, neg_neg] at h
  exact h

/-- Orthogonal projection of `leftLegPt u` onto the opposite leg `line 1` of
`isoscelesArrangement α`. -/
theorem lineProj_one_leftLegPt (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (u : ℝ) :
    (isoscelesArrangement α hα0 hαpi).lineProj 1 (leftLegPt α hα0 hαpi u) =
      rightLegPt α hα0 hαpi (u * Real.cos α) := by
  set B := isoscelesArrangement α hα0 hαpi
  have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  rw [B.lineProj_eq_iff]
  refine ⟨rightLegPt_mem_line_one α hα0 hαpi _, (Submodule.mem_orthogonal' _ _).mpr ?_⟩
  intro z hz
  rw [B.direction_line_eq_span 1, Submodule.mem_span_singleton] at hz
  rcases hz with ⟨r, rfl⟩
  change ⟪leftLegPt α hα0 hαpi u -ᵥ rightLegPt α hα0 hαpi (u * Real.cos α),
    r • (B.vertex 0 -ᵥ B.vertex 2)⟫ = 0
  rw [real_inner_smul_right, leftLegPt_eq_pt2, rightLegPt_eq_pt2, isoscelesArrangement_vertex_zero,
    isoscelesArrangement_vertex_two, pt2_vsub, pt2_vsub, inner_pt2, hcos]
  linear_combination -2 * r * u * Real.sin (α / 2) ^ 2 * Real.sin_sq_add_cos_sq (α / 2)

/-- Orthogonal projection of `rightLegPt v` onto the opposite leg `line 2` of
`isoscelesArrangement α`. -/
theorem lineProj_two_rightLegPt (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (v : ℝ) :
    (isoscelesArrangement α hα0 hαpi).lineProj 2 (rightLegPt α hα0 hαpi v) =
      leftLegPt α hα0 hαpi (v * Real.cos α) := by
  have h := isoscelesArrangement_lineProj_reflectX α hα0 hαpi 2 (leftLegPt α hα0 hαpi v)
  rw [(by decide : -(2 : Fin 3) = 1), reflectX_leftLegPt, lineProj_one_leftLegPt,
    reflectX_rightLegPt] at h
  exact h

private theorem lineDist_one_lt_two_basePt {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) {w : ℝ}
    (hw : 0 < w) :
    (isoscelesArrangement α hα0 hαpi).lineDist 1 (basePt w) <
      (isoscelesArrangement α hα0 hαpi).lineDist 2 (basePt w) := by
  set B := isoscelesArrangement α hα0 hαpi
  have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
  set t := (w / Real.sin (α / 2) + 1) / 2
  have hd1 : B.lineDist 1 (basePt w) = |1 - t| * Real.sin α := by
    rw [basePt_eq_lineAt α hα0 hαpi w]
    change B.lineDist (0 + 1) (B.lineAt 0 t) = _
    rw [B.lineDist_succ_one_lineAt 0, B.lineDist_succ_one_vertex 0]
    change |1 - t| * (Real.sin (B.interiorAngle 0) * dist (B.vertex 0) (B.vertex 1)) = _
    rw [isoscelesArrangement_interiorAngle_zero, isoscelesArrangement_dist_zero_one, mul_one]
  have hd2 : B.lineDist 2 (basePt w) = |t| * Real.sin α := by
    rw [basePt_eq_lineAt α hα0 hαpi w]
    change B.lineDist (0 + 2) (B.lineAt 0 t) = _
    rw [B.lineDist_succ_two_lineAt 0, B.lineDist_succ_two_vertex 0]
    change |t| * (Real.sin (B.interiorAngle 0) * dist (B.vertex 0) (B.vertex 2)) = _
    rw [isoscelesArrangement_interiorAngle_zero, isoscelesArrangement_dist_zero_two, mul_one]
  have hsq : |1 - t| ^ 2 < |t| ^ 2 := by
    rw [sq_abs, sq_abs]
    have hdiff : t ^ 2 - (1 - t) ^ 2 = w / Real.sin (α / 2) := by
      change ((w / Real.sin (α / 2) + 1) / 2) ^ 2 -
        (1 - (w / Real.sin (α / 2) + 1) / 2) ^ 2 = w / Real.sin (α / 2)
      ring
    linarith [div_pos hw hs]
  have habs : |1 - t| < |t| := by nlinarith [abs_nonneg (1 - t), abs_nonneg t]
  rw [hd1, hd2]
  exact mul_lt_mul_of_pos_right habs hsin

/-- Single-step transition from the right half-base (`0 < w`): `projMap` projects `basePt w`
onto the left leg at coordinate $\sin^2\beta - w\cos\beta$. -/
theorem projMap_basePt_of_pos {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) {w : ℝ} (hw : 0 < w) :
    (isoscelesArrangement α hα0 hαpi).projMap (basePt w) =
      leftLegPt α hα0 hαpi
        (Real.sin (isoscelesBaseAngle α) ^ 2 - w * Real.cos (isoscelesBaseAngle α)) := by
  rw [(isoscelesArrangement α hα0 hαpi).projMap_of_gt (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1)
      (basePt_mem_line_zero α hα0 hαpi w) (lineDist_one_lt_two_basePt hα0 hαpi hw),
    lineProj_two_basePt]

/-- Single-step transition from the left half-base (`w < 0`): `projMap` projects `basePt w`
onto the right leg at coordinate $\sin^2\beta + w\cos\beta$. -/
theorem projMap_basePt_of_neg {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) {w : ℝ} (hw : w < 0) :
    (isoscelesArrangement α hα0 hαpi).projMap (basePt w) =
      rightLegPt α hα0 hαpi
        (Real.sin (isoscelesBaseAngle α) ^ 2 + w * Real.cos (isoscelesBaseAngle α)) := by
  have h := isoscelesArrangement_projMap_reflectX α hα0 hαpi (basePt (-w))
  rw [reflectX_basePt, neg_neg, projMap_basePt_of_pos hα0 hαpi (neg_pos.mpr hw),
    reflectX_leftLegPt, neg_mul, sub_neg_eq_add] at h
  exact h

private theorem lineDist_zero_leftLegPt (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (u : ℝ) :
    (isoscelesArrangement α hα0 hαpi).lineDist 0 (leftLegPt α hα0 hαpi u) =
      |1 - u| * Real.sin ((isoscelesArrangement α hα0 hαpi).interiorAngle 2) := by
  set B := isoscelesArrangement α hα0 hαpi
  rw [leftLegPt_def]
  change B.lineDist (2 + 1) (B.lineAt 2 u) = _
  rw [B.lineDist_succ_one_lineAt 2, B.lineDist_succ_one_vertex 2]
  change |1 - u| * (Real.sin (B.interiorAngle 2) * dist (B.vertex 2) (B.vertex 0)) = _
  rw [dist_comm, isoscelesArrangement_dist_zero_two, mul_one]

private theorem lineDist_one_leftLegPt (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (u : ℝ) :
    (isoscelesArrangement α hα0 hαpi).lineDist 1 (leftLegPt α hα0 hαpi u) =
      2 * Real.cos (isoscelesBaseAngle α) * |u| *
        Real.sin ((isoscelesArrangement α hα0 hαpi).interiorAngle 2) := by
  set B := isoscelesArrangement α hα0 hαpi
  rw [leftLegPt_def]
  change B.lineDist (2 + 2) (B.lineAt 2 u) = _
  rw [B.lineDist_succ_two_lineAt 2, B.lineDist_succ_two_vertex 2]
  change |u| * (Real.sin (B.interiorAngle 2) * dist (B.vertex 2) (B.vertex 1)) = _
  rw [dist_comm, isoscelesArrangement_dist_one_two, cos_isoscelesBaseAngle]; ring

/-- Single-step transition on the lower left leg (`|1 - u| < 2 * cos β * |u|`): `projMap`
projects `leftLegPt u` across to `rightLegPt (u * cos α)`. -/
theorem projMap_leftLegPt_of_gt {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) {u : ℝ}
    (hu : |1 - u| < 2 * Real.cos (isoscelesBaseAngle α) * |u|) :
    (isoscelesArrangement α hα0 hαpi).projMap (leftLegPt α hα0 hαpi u) =
      rightLegPt α hα0 hαpi (u * Real.cos α) := by
  set B := isoscelesArrangement α hα0 hαpi
  have hlt : B.lineDist 0 (leftLegPt α hα0 hαpi u) < B.lineDist 1 (leftLegPt α hα0 hαpi u) := by
    rw [lineDist_zero_leftLegPt, lineDist_one_leftLegPt]
    exact mul_lt_mul_of_pos_right hu (B.sin_interiorAngle_pos 2)
  rw [B.projMap_of_gt (by decide : (2 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 0)
      (by decide : (1 : Fin 3) ≠ 0) (leftLegPt_mem_line_two α hα0 hαpi u) hlt,
    lineProj_one_leftLegPt]

/-- Single-step transition on the lower right leg (`|1 - v| < 2 * cos β * |v|`): `projMap`
projects `rightLegPt v` across to `leftLegPt (v * cos α)`. -/
theorem projMap_rightLegPt_of_gt {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) {v : ℝ}
    (hv : |1 - v| < 2 * Real.cos (isoscelesBaseAngle α) * |v|) :
    (isoscelesArrangement α hα0 hαpi).projMap (rightLegPt α hα0 hαpi v) =
      leftLegPt α hα0 hαpi (v * Real.cos α) := by
  have h := isoscelesArrangement_projMap_reflectX α hα0 hαpi (leftLegPt α hα0 hαpi v)
  simpa [projMap_leftLegPt_of_gt hα0 hαpi hv] using h

/-- Single-step transition on the upper left leg (`2 * cos β * |u| < |1 - u|`): `projMap`
projects `leftLegPt u` onto the base at `basePt (-u * cos β)`. -/
theorem projMap_leftLegPt_of_lt {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) {u : ℝ}
    (hu : 2 * Real.cos (isoscelesBaseAngle α) * |u| < |1 - u|) :
    (isoscelesArrangement α hα0 hαpi).projMap (leftLegPt α hα0 hαpi u) =
      basePt (-u * Real.cos (isoscelesBaseAngle α)) := by
  set B := isoscelesArrangement α hα0 hαpi
  have hlt : B.lineDist 1 (leftLegPt α hα0 hαpi u) < B.lineDist 0 (leftLegPt α hα0 hαpi u) := by
    rw [lineDist_zero_leftLegPt, lineDist_one_leftLegPt]
    exact mul_lt_mul_of_pos_right hu (B.sin_interiorAngle_pos 2)
  rw [B.projMap_of_gt (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 1) (leftLegPt_mem_line_two α hα0 hαpi u) hlt,
    lineProj_zero_leftLegPt]

/-- Single-step transition on the upper right leg (`2 * cos β * |v| < |1 - v|`): `projMap`
projects `rightLegPt v` onto the base at `basePt (v * cos β)`. -/
theorem projMap_rightLegPt_of_lt {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) {v : ℝ}
    (hv : 2 * Real.cos (isoscelesBaseAngle α) * |v| < |1 - v|) :
    (isoscelesArrangement α hα0 hαpi).projMap (rightLegPt α hα0 hαpi v) =
      basePt (v * Real.cos (isoscelesBaseAngle α)) := by
  have h := isoscelesArrangement_projMap_reflectX α hα0 hαpi (leftLegPt α hα0 hαpi v)
  simpa [projMap_leftLegPt_of_lt hα0 hαpi hv] using h

theorem projMap_leftLegPt_of_mem_Ioo_lower {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) {u : ℝ}
    (hu : u ∈ Ioo (isoscelesLegBisectorCoord α) 1) :
    (isoscelesArrangement α hα0 hαpi).projMap (leftLegPt α hα0 hαpi u) =
      rightLegPt α hα0 hαpi (u * Real.cos α) := by
  have hb := isoscelesLegBisectorCoord_mem_Ioo hα0 hαpi
  have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hu_pos : 0 < u := hb.1.trans hu.1
  have hgt : 1 < u * (1 + 2 * Real.sin (α / 2)) :=
    (div_lt_iff₀ (by positivity)).mp hu.1
  refine projMap_leftLegPt_of_gt hα0 hαpi ?_
  rw [cos_isoscelesBaseAngle, abs_of_pos (sub_pos.mpr hu.2), abs_of_pos hu_pos]
  linarith

theorem projMap_rightLegPt_of_mem_Ioo_lower {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) {v : ℝ}
    (hv : v ∈ Ioo (isoscelesLegBisectorCoord α) 1) :
    (isoscelesArrangement α hα0 hαpi).projMap (rightLegPt α hα0 hαpi v) =
      leftLegPt α hα0 hαpi (v * Real.cos α) := by
  have h := isoscelesArrangement_projMap_reflectX α hα0 hαpi (leftLegPt α hα0 hαpi v)
  simpa [projMap_leftLegPt_of_mem_Ioo_lower hα0 hαpi hv] using h

theorem projMap_leftLegPt_of_mem_Ioo_upper {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) {u : ℝ}
    (hu : u ∈ Ioo 0 (isoscelesLegBisectorCoord α)) :
    (isoscelesArrangement α hα0 hαpi).projMap (leftLegPt α hα0 hαpi u) =
      basePt (-u * Real.cos (isoscelesBaseAngle α)) := by
  have hb := isoscelesLegBisectorCoord_mem_Ioo hα0 hαpi
  have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hu_lt1 : u < 1 := hu.2.trans hb.2
  have hlt : u * (1 + 2 * Real.sin (α / 2)) < 1 :=
    (lt_div_iff₀ (by positivity)).mp hu.2
  refine projMap_leftLegPt_of_lt hα0 hαpi ?_
  rw [cos_isoscelesBaseAngle, abs_of_pos hu.1, abs_of_pos (sub_pos.mpr hu_lt1)]
  linarith

theorem projMap_rightLegPt_of_mem_Ioo_upper {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) {v : ℝ}
    (hv : v ∈ Ioo 0 (isoscelesLegBisectorCoord α)) :
    (isoscelesArrangement α hα0 hαpi).projMap (rightLegPt α hα0 hαpi v) =
      basePt (v * Real.cos (isoscelesBaseAngle α)) := by
  have h := isoscelesArrangement_projMap_reflectX α hα0 hαpi (leftLegPt α hα0 hαpi v)
  simpa [projMap_leftLegPt_of_mem_Ioo_upper hα0 hαpi hv] using h

/-- For `w ∈ Ioo 0 (sin (α / 2))`, `basePt w` projects into `openEdge 2`, so `boundaryProjMap`
agrees with `projMap` at `basePt w`. -/
theorem boundaryProjMap_basePt_of_pos {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) {w : ℝ}
    (hw0 : 0 < w) (hw1 : w < Real.sin (α / 2))
    (himg : Real.sin (isoscelesBaseAngle α) ^ 2 - w * Real.cos (isoscelesBaseAngle α) ∈
      Icc (0 : ℝ) 1) :
    (isoscelesArrangement α hα0 hαpi).boundaryProjMap (basePt w) =
      leftLegPt α hα0 hαpi
        (Real.sin (isoscelesBaseAngle α) ^ 2 - w * Real.cos (isoscelesBaseAngle α)) := by
  set B := isoscelesArrangement α hα0 hαpi
  have hmem : leftLegPt α hα0 hαpi
      (Real.sin (isoscelesBaseAngle α) ^ 2 - w * Real.cos (isoscelesBaseAngle α)) ∈ B.edge 2 :=
    leftLegPt_mem_edge_two_iff.mpr himg
  rw [← lineProj_two_basePt α hα0 hαpi w] at hmem
  rw [B.boundaryProjMap_eq_lineProj_of_lineDist_strictMax _ hmem, lineProj_two_basePt]
  intro r hr
  rcases (by decide : ∀ m : Fin 3, m ≠ 2 → m = 0 ∨ m = 1) r hr with rfl | rfl
  · rw [B.lineDist_eq_zero_iff.mpr (basePt_mem_line_zero α hα0 hαpi w), B.lineDist_pos_iff]
    intro h2
    have hbw : basePt w ∈ B.openEdge 0 := basePt_mem_openEdge_zero_iff.mpr ⟨by linarith, hw1⟩
    exact (B.disjoint_openEdge_line (by decide : (0 : Fin 3) ≠ 2)).le_bot ⟨hbw, h2⟩
  · exact lineDist_one_lt_two_basePt hα0 hαpi hw0

theorem boundaryProjMap_basePt_of_neg {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) {w : ℝ}
    (hw0 : w < 0) (hw1 : -Real.sin (α / 2) < w)
    (himg : Real.sin (isoscelesBaseAngle α) ^ 2 + w * Real.cos (isoscelesBaseAngle α) ∈
      Icc (0 : ℝ) 1) :
    (isoscelesArrangement α hα0 hαpi).boundaryProjMap (basePt w) =
      rightLegPt α hα0 hαpi
        (Real.sin (isoscelesBaseAngle α) ^ 2 + w * Real.cos (isoscelesBaseAngle α)) := by
  have h := isoscelesArrangement_boundaryProjMap_reflectX α hα0 hαpi (basePt (-w))
  have himg' : Real.sin (isoscelesBaseAngle α) ^ 2 - (-w) * Real.cos (isoscelesBaseAngle α) ∈
      Icc (0 : ℝ) 1 := by
    simpa [neg_mul, sub_neg_eq_add] using himg
  rw [reflectX_basePt, neg_neg,
    boundaryProjMap_basePt_of_pos hα0 hαpi (neg_pos.mpr hw0) (by linarith) himg',
    reflectX_leftLegPt, neg_mul, sub_neg_eq_add] at h
  exact h

theorem boundaryProjMap_leftLegPt_of_mem_Ioo_upper {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) {u : ℝ}
    (hu : u ∈ Ioo 0 (isoscelesLegBisectorCoord α)) :
    (isoscelesArrangement α hα0 hαpi).boundaryProjMap (leftLegPt α hα0 hαpi u) =
      basePt (-u * Real.cos (isoscelesBaseAngle α)) := by
  set B := isoscelesArrangement α hα0 hαpi
  have hb := isoscelesLegBisectorCoord_mem_Ioo hα0 hαpi
  have hu1 : u < 1 := hu.2.trans hb.2
  have hs_pos : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hu_le : u * Real.cos (isoscelesBaseAngle α) ≤ Real.sin (α / 2) := by
    rw [cos_isoscelesBaseAngle]; nlinarith [hu1.le, hs_pos]
  have himg : basePt (-u * Real.cos (isoscelesBaseAngle α)) ∈ B.edge 0 := by
    rw [basePt_mem_edge_zero_iff, neg_mul]
    exact ⟨by linarith, by rw [cos_isoscelesBaseAngle]; nlinarith [hu.1.le, hs_pos]⟩
  rw [← lineProj_zero_leftLegPt α hα0 hαpi u] at himg
  have hlt : B.lineDist 1 (leftLegPt α hα0 hαpi u) < B.lineDist 0 (leftLegPt α hα0 hαpi u) := by
    have hlt_raw : 2 * Real.cos (isoscelesBaseAngle α) * |u| < |1 - u| := by
      have hlt' : u * (1 + 2 * Real.sin (α / 2)) < 1 :=
        (lt_div_iff₀ (by positivity)).mp (isoscelesLegBisectorCoord_def α ▸ hu.2)
      rw [cos_isoscelesBaseAngle, abs_of_pos hu.1, abs_of_pos (sub_pos.mpr hu1)]
      linarith
    rw [lineDist_zero_leftLegPt, lineDist_one_leftLegPt]
    exact mul_lt_mul_of_pos_right hlt_raw (B.sin_interiorAngle_pos 2)
  rw [B.boundaryProjMap_eq_lineProj_of_lineDist_strictMax _ himg, lineProj_zero_leftLegPt]
  intro r hr
  rcases (by decide : ∀ m : Fin 3, m ≠ 0 → m = 1 ∨ m = 2) r hr with rfl | rfl
  · exact hlt
  · rw [B.lineDist_eq_zero_iff.mpr (leftLegPt_mem_line_two α hα0 hαpi u), B.lineDist_pos_iff]
    intro h0
    exact (B.disjoint_openEdge_line (by decide : (2 : Fin 3) ≠ 0)).le_bot
      ⟨leftLegPt_mem_openEdge_two_iff.mpr ⟨hu.1, hu1⟩, h0⟩

theorem boundaryProjMap_rightLegPt_of_mem_Ioo_upper {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) {v : ℝ}
    (hv : v ∈ Ioo 0 (isoscelesLegBisectorCoord α)) :
    (isoscelesArrangement α hα0 hαpi).boundaryProjMap (rightLegPt α hα0 hαpi v) =
      basePt (v * Real.cos (isoscelesBaseAngle α)) := by
  have h := isoscelesArrangement_boundaryProjMap_reflectX α hα0 hαpi (leftLegPt α hα0 hαpi v)
  rw [reflectX_leftLegPt, boundaryProjMap_leftLegPt_of_mem_Ioo_upper hα0 hαpi hv,
    reflectX_basePt, neg_mul, neg_neg] at h
  exact h


end Papers.arxiv_2408_16019

end
