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
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2408_16019.Defs
public import Papers.arxiv_2408_16019.Intervals
public import Papers.arxiv_2408_16019.IsoscelesGeometry

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Papers.arxiv_2408_16019.Isosceles

/-!
# Acute Scalene Degenerate Trapping Arrangement and Non-Convergence Counterexample

Explicit construction and asymptotic orbit analysis of a strictly acute, scalene Euclidean triangle
arrangement `degenerateAcuteArrangement` admitting a return-period-$4$ trapping interval whose
lower endpoint is the base bisector fixed point `bisectorPoint 0`, formalized in Lean with standard
axioms. Every interior point of this degenerate trapping interval lies in $\partial Q \cap
(X \setminus \Omega)$, never reaches a fixed point in finitely many iterations, fails to converge
to any single point in $\mathbb{R}^2$, accumulates along its $4r$ and $4r + 1$ subsequences at two
distinct points (`bisectorPoint 0` and its orthogonal projection onto `line 2`), and fails to
converge to any periodic orbit of either `projMap` or `boundaryProjMap`.

## Main declarations

* `TriangleArrangement.lineDist_succ_one_lt_succ_two_lineAt_iff`,
  `TriangleArrangement.lineDist_succ_two_lt_succ_one_lineAt_iff`,
  `TriangleArrangement.projMap_lineAt_of_mem_Ioo_right`,
  `TriangleArrangement.projMap_lineAt_of_mem_Ioo_left`.
* `Papers.arxiv_2408_16019.degenerateAcuteTriangle`,
  `Papers.arxiv_2408_16019.degenerateAcuteArrangement`,
  `Papers.arxiv_2408_16019.degenerateAcuteArrangement_interiorAngle_lt_pi_div_two`,
  `Papers.arxiv_2408_16019.degenerateAcuteArrangement_isAcuteOrRight`,
  `Papers.arxiv_2408_16019.degenerateAcuteArrangement_sideLength_injective`.
* `Papers.arxiv_2408_16019.degenerateBaseBisectorParam`,
  `Papers.arxiv_2408_16019.degenerateContractionFactor`,
  `Papers.arxiv_2408_16019.degenerateStepCoord1`,
  `Papers.arxiv_2408_16019.degenerateStepCoord2`,
  `Papers.arxiv_2408_16019.degenerateStepCoord3`,
  `Papers.arxiv_2408_16019.degenerateStepCoord4`,
  `Papers.arxiv_2408_16019.degenerateIntervalWidth`,
  `Papers.arxiv_2408_16019.degenerateTrappingInterval`,
  `Papers.arxiv_2408_16019.degenerateTrappingInterval_isTrappingInterval`,
  `Papers.arxiv_2408_16019.degenerateTrappingInterval_minReturnPeriod`.
* `Papers.arxiv_2408_16019.degenerateInitialPt`,
  `Papers.arxiv_2408_16019.degenerateSecondLimitPt`,
  `Papers.arxiv_2408_16019.counterexample_cor4_4_degenerateAcuteArrangement`.

## Source correspondence

* `main.tex` (`\label{sec3}`, lines 264--268): degenerate trapping
  intervals abutting a bisector point and the global trichotomy corollary following `\label{lem10}`.

## Formalization Notes

* In `main.tex` (lines 264--268), the unnumbered corollary after
  `\label{lem10}` states that for every $x \in X$, $T^k(x)$ converges to a fixed point or periodic
  orbit as $k \to \infty$, or reaches a fixed point in finitely many iterations, arguing on line 264
  that when a trapping interval has a bisector point as an endpoint the induced return map converges
  to that bisector fixed point. While the $4$-step return map $T^4$ on `degenerateTrappingInterval`
  indeed contracts toward `bisectorPoint 0` (`tendsto_iterate_four_mul_degenerateInitialPt`),
  `bisectorPoint 0` is fixed by the $1$-step map $T$ rather than generating a period-$4$ orbit,
  whereas $T^{4r+1}(x_0)$ converges to `degenerateSecondLimitPt = lineProj 2 (bisectorPoint 0) ≠
  bisectorPoint 0`. Consequently, for `x₀ = degenerateInitialPt ∈ boundary ∩ nonPreimageSpace` on
  the strictly acute scalene arrangement `degenerateAcuteArrangement`, the full forward orbit under
  both `projMap` and `boundaryProjMap` never hits a fixed point, does not converge to any point, and
  does not converge to any periodic orbit (`counterexample_cor4_4_degenerateAcuteArrangement`).
-/

public section
noncomputable section

open Affine EuclideanGeometry Filter Function Metric Module Set
open scoped EuclideanGeometry Real RealInnerProductSpace Topology

namespace Papers.arxiv_2408_16019

/-! ### Open-edge branch comparison with `bisectorRatio` on general arrangements -/

namespace TriangleArrangement

/-- Along an open edge parameter `t ∈ Ioo 0 1`, perpendicular distance to `A.line (i + 1)` is
strictly smaller than perpendicular distance to `A.line (i + 2)` if and only if
`A.bisectorRatio i < t`. -/
theorem lineDist_succ_one_lt_succ_two_lineAt_iff {A : TriangleArrangement} {i : Fin 3} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    A.lineDist (i + 1) (A.lineAt i t) < A.lineDist (i + 2) (A.lineAt i t) ↔
      A.bisectorRatio i < t := by
  rw [A.lineDist_succ_one_lineAt, A.lineDist_succ_two_lineAt, A.lineDist_succ_one_vertex,
    A.lineDist_succ_two_vertex, abs_of_pos (sub_pos.mpr ht.2), abs_of_pos ht.1,
    A.bisectorRatio_def]
  set c := dist (A.vertex i) (A.vertex (i + 1))
  set b := dist (A.vertex i) (A.vertex (i + 2))
  have hc : 0 < c := dist_pos.mpr (A.vertex_ne_vertex ((by decide : ∀ m : Fin 3, m ≠ m + 1) i))
  have hb : 0 < b := dist_pos.mpr (A.vertex_ne_vertex ((by decide : ∀ m : Fin 3, m ≠ m + 2) i))
  have hs : 0 < Real.sin (A.interiorAngle i) := A.sin_interiorAngle_pos i
  rw [div_lt_iff₀ (add_pos hc hb)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcb : (1 - t) * c < t * b :=
      lt_of_mul_lt_mul_left (by linarith : Real.sin (A.interiorAngle i) * ((1 - t) * c) <
        Real.sin (A.interiorAngle i) * (t * b)) hs.le
    linarith
  · have hcb : (1 - t) * c < t * b := by linarith
    nlinarith

/-- Along an open edge parameter `t ∈ Ioo 0 1`, perpendicular distance to `A.line (i + 2)` is
strictly smaller than perpendicular distance to `A.line (i + 1)` if and only if
`t < A.bisectorRatio i`. -/
theorem lineDist_succ_two_lt_succ_one_lineAt_iff {A : TriangleArrangement} {i : Fin 3} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    A.lineDist (i + 2) (A.lineAt i t) < A.lineDist (i + 1) (A.lineAt i t) ↔
      t < A.bisectorRatio i := by
  rw [A.lineDist_succ_one_lineAt, A.lineDist_succ_two_lineAt, A.lineDist_succ_one_vertex,
    A.lineDist_succ_two_vertex, abs_of_pos (sub_pos.mpr ht.2), abs_of_pos ht.1,
    A.bisectorRatio_def]
  set c := dist (A.vertex i) (A.vertex (i + 1))
  set b := dist (A.vertex i) (A.vertex (i + 2))
  have hc : 0 < c := dist_pos.mpr (A.vertex_ne_vertex ((by decide : ∀ m : Fin 3, m ≠ m + 1) i))
  have hb : 0 < b := dist_pos.mpr (A.vertex_ne_vertex ((by decide : ∀ m : Fin 3, m ≠ m + 2) i))
  have hs : 0 < Real.sin (A.interiorAngle i) := A.sin_interiorAngle_pos i
  rw [lt_div_iff₀ (add_pos hc hb)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcb : t * b < (1 - t) * c :=
      lt_of_mul_lt_mul_left (by linarith : Real.sin (A.interiorAngle i) * (t * b) <
        Real.sin (A.interiorAngle i) * ((1 - t) * c)) hs.le
    linarith
  · have hcb : t * b < (1 - t) * c := by linarith
    nlinarith

/-- For `t ∈ Ioo (A.bisectorRatio i) 1`, `A.projMap` projects `A.lineAt i t` orthogonally onto
`A.line (i + 2)`. -/
theorem projMap_lineAt_of_mem_Ioo_right {A : TriangleArrangement} {i : Fin 3} {t : ℝ}
    (ht : t ∈ Ioo (A.bisectorRatio i) 1) :
    A.projMap (A.lineAt i t) = A.lineProj (i + 2) (A.lineAt i t) := by
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨(A.bisectorRatio_mem_Ioo i).1.trans ht.1, ht.2⟩
  exact A.projMap_of_gt ((by decide : ∀ m : Fin 3, m ≠ m + 2) i)
    ((by decide : ∀ m : Fin 3, m ≠ m + 1) i) (succ_one_ne_succ_two i).symm
    (A.lineAt_mem_line i t) ((A.lineDist_succ_one_lt_succ_two_lineAt_iff ht01).mpr ht.1)

/-- For `t ∈ Ioo 0 (A.bisectorRatio i)`, `A.projMap` projects `A.lineAt i t` orthogonally onto
`A.line (i + 1)`. -/
theorem projMap_lineAt_of_mem_Ioo_left {A : TriangleArrangement} {i : Fin 3} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (A.bisectorRatio i)) :
    A.projMap (A.lineAt i t) = A.lineProj (i + 1) (A.lineAt i t) := by
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (A.bisectorRatio_mem_Ioo i).2⟩
  exact A.projMap_of_gt ((by decide : ∀ m : Fin 3, m ≠ m + 1) i)
    ((by decide : ∀ m : Fin 3, m ≠ m + 2) i) (succ_one_ne_succ_two i)
    (A.lineAt_mem_line i t) ((A.lineDist_succ_two_lt_succ_one_lineAt_iff ht01).mpr ht.2)

/-- An open-edge point `A.lineAt i t` (`t ∈ Ioo 0 1`) with `t ≠ A.bisectorRatio i` is not a fixed
point of `A.projMap`. -/
theorem lineAt_notMem_fixedSet_of_mem_Ioo_ne {A : TriangleArrangement} {i : Fin 3} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hne : t ≠ A.bisectorRatio i) :
    A.lineAt i t ∉ A.fixedSet := by
  intro hfix
  have hedge : A.lineAt i t ∈ A.edge i :=
    A.openEdge_subset_edge i (A.lineAt_mem_openEdge_iff.mpr ht)
  have heq : A.lineAt i t = A.bisectorPoint i :=
    A.isFixedPt_and_mem_edge_iff.mp ⟨A.mem_fixedSet_iff.mp hfix, hedge⟩
  rw [A.bisectorPoint_def, A.lineAt_eq_lineAt_iff] at heq
  exact hne heq

end TriangleArrangement

/-! ### Construction, side lengths, and strict acuteness of `degenerateAcuteArrangement` -/

private theorem sqrt2_sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem sqrt2_cube : (√2 : ℝ) ^ 3 = 2 * √2 := by rw [pow_succ, sqrt2_sq]

private theorem sqrt2_bounds : (14142 / 10000 : ℝ) < √2 ∧ √2 < (14143 / 10000 : ℝ) :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Affine independence of the vertices `![pt2 14 (7 + 7 * √2), pt2 0 0, pt2 (17 - √2) 0]`. -/
theorem affineIndependent_degenerateAcuteVertices :
    AffineIndependent ℝ ![pt2 14 (7 + 7 * √2), pt2 0 0, pt2 (17 - √2) 0] := by
  have hy : 0 < 7 + 7 * √2 := by linarith [sqrt2_bounds.1]
  have hx : 0 < 17 - √2 := by linarith [sqrt2_bounds.2]
  rw [affineIndependent_iff_linearIndependent_vsub ℝ
    ![pt2 14 (7 + 7 * √2), pt2 0 0, pt2 (17 - √2) 0] 1, Fintype.linearIndependent_iff]
  intro g hg i
  let i₀ : {x : Fin 3 // x ≠ 1} := ⟨0, by decide⟩
  let i₂ : {x : Fin 3 // x ≠ 1} := ⟨2, by decide⟩
  have hsum : g i₀ • (pt2 14 (7 + 7 * √2) -ᵥ pt2 0 0) +
      g i₂ • (pt2 (17 - √2) 0 -ᵥ pt2 0 0) = 0 := by
    have hsub : (Finset.univ : Finset {x : Fin 3 // x ≠ 1}) = {i₀, i₂} := by
      ext ⟨x, hne⟩; fin_cases x <;> simp [i₀, i₂] at hne ⊢
    rwa [hsub, Finset.sum_pair (by decide : i₀ ≠ i₂)] at hg
  rw [← pt2_zero] at hsum
  simp only [pt2_vsub, smul_pt2, pt2_add, pt2_eq_iff] at hsum
  have hg0 : g i₀ = 0 := by nlinarith [hsum.2, hy]
  have hg2 : g i₂ = 0 := by nlinarith [hsum.1, hg0, hx]
  rcases i with ⟨x, hne⟩; fin_cases x
  · exact hg0
  · exact (hne rfl).elim
  · exact hg2

/-- The non-degenerate acute scalene Euclidean triangle in `Plane2D` with vertices
$A = (14, 7 + 7\sqrt{2})$, $B = (0, 0)$, and $C = (17 - \sqrt{2}, 0)$. -/
def degenerateAcuteTriangle : Affine.Triangle ℝ Plane2D :=
  ⟨![pt2 14 (7 + 7 * √2), pt2 0 0, pt2 (17 - √2) 0], affineIndependent_degenerateAcuteVertices⟩

/-- Definitional unfolding of `degenerateAcuteTriangle`. -/
theorem degenerateAcuteTriangle_def :
    degenerateAcuteTriangle =
      ⟨![pt2 14 (7 + 7 * √2), pt2 0 0, pt2 (17 - √2) 0],
        affineIndependent_degenerateAcuteVertices⟩ := by rfl

/-- Vertex map of `degenerateAcuteTriangle`. -/
@[simp] theorem degenerateAcuteTriangle_points :
    degenerateAcuteTriangle.points = ![pt2 14 (7 + 7 * √2), pt2 0 0, pt2 (17 - √2) 0] := by rfl

/-- The strictly acute scalene `TriangleArrangement` generated by `degenerateAcuteTriangle`. -/
def degenerateAcuteArrangement : TriangleArrangement :=
  TriangleArrangement.ofTriangle degenerateAcuteTriangle

/-- Definitional unfolding of `degenerateAcuteArrangement`. -/
theorem degenerateAcuteArrangement_def :
    degenerateAcuteArrangement = TriangleArrangement.ofTriangle degenerateAcuteTriangle := by rfl

/-- Apex vertex `vertex 0 = (14, 7 + 7√2)` of `degenerateAcuteArrangement`. -/
@[simp] theorem degenerateAcuteArrangement_vertex_zero :
    degenerateAcuteArrangement.vertex 0 = pt2 14 (7 + 7 * √2) := by
  simp [degenerateAcuteArrangement_def]

/-- Left base vertex `vertex 1 = (0, 0)` of `degenerateAcuteArrangement`. -/
@[simp] theorem degenerateAcuteArrangement_vertex_one :
    degenerateAcuteArrangement.vertex 1 = pt2 0 0 := by
  simp [degenerateAcuteArrangement_def]

/-- Right base vertex `vertex 2 = (17 - √2, 0)` of `degenerateAcuteArrangement`. -/
@[simp] theorem degenerateAcuteArrangement_vertex_two :
    degenerateAcuteArrangement.vertex 2 = pt2 (17 - √2) 0 := by
  simp [degenerateAcuteArrangement_def]

private abbrev degArr : TriangleArrangement := degenerateAcuteArrangement

/-- Squared distance `343 + 98 * √2` between `vertex 0` and `vertex 1` of
`degenerateAcuteArrangement`. -/
theorem degenerateAcuteArrangement_dist_sq_zero_one :
    dist (degenerateAcuteArrangement.vertex 0) (degenerateAcuteArrangement.vertex 1) ^ 2 =
      343 + 98 * √2 := by
  rw [degenerateAcuteArrangement_vertex_zero, degenerateAcuteArrangement_vertex_one, dist_sq_pt2]
  ring_nf; rw [sqrt2_sq]; ring

/-- Squared distance `158 + 92 * √2` between `vertex 0` and `vertex 2` of
`degenerateAcuteArrangement`. -/
theorem degenerateAcuteArrangement_dist_sq_zero_two :
    dist (degenerateAcuteArrangement.vertex 0) (degenerateAcuteArrangement.vertex 2) ^ 2 =
      158 + 92 * √2 := by
  rw [degenerateAcuteArrangement_vertex_zero, degenerateAcuteArrangement_vertex_two, dist_sq_pt2]
  ring_nf; rw [sqrt2_sq]; ring

/-- Exact base length `17 - √2` between `vertex 1` and `vertex 2` of
`degenerateAcuteArrangement`. -/
theorem degenerateAcuteArrangement_dist_one_two :
    dist (degenerateAcuteArrangement.vertex 1) (degenerateAcuteArrangement.vertex 2) = 17 - √2 := by
  have hx : 0 ≤ 17 - √2 := by linarith [sqrt2_bounds.2]
  rw [degenerateAcuteArrangement_vertex_one, degenerateAcuteArrangement_vertex_two, dist_pt2,
    show (0 - (17 - √2)) ^ 2 + (0 - 0) ^ 2 = (17 - √2) ^ 2 by ring, Real.sqrt_sq hx]

/-- Exact algebraic ratio `dist (vertex 0) (vertex 1) = (2 - √2 / 2) * dist (vertex 0) (vertex 2)`
in $\mathbb{Q}(\sqrt{2})$ between the two legs meeting at the apex `vertex 0`. -/
theorem degenerateAcuteArrangement_dist_zero_one_eq :
    dist (degenerateAcuteArrangement.vertex 0) (degenerateAcuteArrangement.vertex 1) =
      (2 - √2 / 2) *
        dist (degenerateAcuteArrangement.vertex 0) (degenerateAcuteArrangement.vertex 2) := by
  have hfac_nn : 0 ≤ (2 - √2 / 2) * dist (degArr.vertex 0) (degArr.vertex 2) :=
    mul_nonneg (by linarith [sqrt2_bounds.2]) dist_nonneg
  refine (sq_eq_sq₀ dist_nonneg hfac_nn).mp ?_
  rw [mul_pow, degenerateAcuteArrangement_dist_sq_zero_one,
    degenerateAcuteArrangement_dist_sq_zero_two]
  ring_nf; simp only [sqrt2_cube, sqrt2_sq]; ring

/-- Strict ordering `sideLength 0 < sideLength 1 < sideLength 2` of the three side lengths of
`degenerateAcuteArrangement`. -/
theorem degenerateAcuteArrangement_sideLength_strictMono :
    degenerateAcuteArrangement.sideLength 0 < degenerateAcuteArrangement.sideLength 1 ∧
      degenerateAcuteArrangement.sideLength 1 < degenerateAcuteArrangement.sideLength 2 := by
  have hs0 : degArr.sideLength 0 ^ 2 = 291 - 34 * √2 := by
    rw [degArr.sideLength_def, show (0 : Fin 3) + 1 = 1 from rfl,
      show (0 : Fin 3) + 2 = 2 from rfl, degenerateAcuteArrangement_dist_one_two]
    ring_nf; rw [sqrt2_sq]; ring
  have hs1 : degArr.sideLength 1 ^ 2 = 158 + 92 * √2 := by
    rw [degArr.sideLength_def, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, dist_comm, degenerateAcuteArrangement_dist_sq_zero_two]
  have hs2 : degArr.sideLength 2 ^ 2 = 343 + 98 * √2 := by
    rw [degArr.sideLength_def, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl, degenerateAcuteArrangement_dist_sq_zero_one]
  refine ⟨?_, ?_⟩
  · by_contra hle
    nlinarith [not_lt.mp hle, degArr.sideLength_pos 0, degArr.sideLength_pos 1, hs0, hs1,
      sqrt2_bounds.1]
  · by_contra hle
    nlinarith [not_lt.mp hle, degArr.sideLength_pos 1, degArr.sideLength_pos 2, hs1, hs2,
      sqrt2_bounds.1, sqrt2_bounds.2]

/-- `degenerateAcuteArrangement` is scalene: its three side lengths are pairwise distinct. -/
theorem degenerateAcuteArrangement_sideLength_injective :
    Function.Injective degenerateAcuteArrangement.sideLength := by
  obtain ⟨h01, h12⟩ := degenerateAcuteArrangement_sideLength_strictMono
  have h02 : degenerateAcuteArrangement.sideLength 0 < degenerateAcuteArrangement.sideLength 2 :=
    h01.trans h12
  intro i j hij
  rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) i with rfl | rfl | rfl <;>
    rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) j with rfl | rfl | rfl <;>
    first | rfl | linarith

private theorem angle_lt_pi_div_two_of_inner_pos {p₁ p₂ p₃ : Plane2D}
    (h : 0 < ⟪p₁ -ᵥ p₂, p₃ -ᵥ p₂⟫) : ∠ p₁ p₂ p₃ < π / 2 := by
  change InnerProductGeometry.angle (p₁ -ᵥ p₂) (p₃ -ᵥ p₂) < π / 2
  rw [← not_le, ← InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle]
  linarith

/-- Every interior angle of `degenerateAcuteArrangement` is strictly acute (`< π / 2`). -/
theorem degenerateAcuteArrangement_interiorAngle_lt_pi_div_two (i : Fin 3) :
    degenerateAcuteArrangement.interiorAngle i < π / 2 := by
  rw [degArr.interiorAngle_def]
  fin_cases i
  · refine angle_lt_pi_div_two_of_inner_pos ?_
    change 0 < ⟪degArr.vertex 1 -ᵥ degArr.vertex 0, degArr.vertex 2 -ᵥ degArr.vertex 0⟫
    rw [degenerateAcuteArrangement_vertex_zero, degenerateAcuteArrangement_vertex_one,
      degenerateAcuteArrangement_vertex_two, pt2_vsub, pt2_vsub, inner_pt2]
    have heq : (0 - 14) * (17 - √2 - 14) + (0 - (7 + 7 * √2)) * (0 - (7 + 7 * √2)) =
        105 + 112 * √2 := by ring_nf; rw [sqrt2_sq]; ring
    linarith [heq, sqrt2_bounds.1]
  · refine angle_lt_pi_div_two_of_inner_pos ?_
    change 0 < ⟪degArr.vertex 2 -ᵥ degArr.vertex 1, degArr.vertex 0 -ᵥ degArr.vertex 1⟫
    rw [degenerateAcuteArrangement_vertex_zero, degenerateAcuteArrangement_vertex_one,
      degenerateAcuteArrangement_vertex_two, pt2_vsub, pt2_vsub, inner_pt2]
    nlinarith [sqrt2_bounds.2]
  · refine angle_lt_pi_div_two_of_inner_pos ?_
    change 0 < ⟪degArr.vertex 0 -ᵥ degArr.vertex 2, degArr.vertex 1 -ᵥ degArr.vertex 2⟫
    rw [degenerateAcuteArrangement_vertex_zero, degenerateAcuteArrangement_vertex_one,
      degenerateAcuteArrangement_vertex_two, pt2_vsub, pt2_vsub, inner_pt2]
    nlinarith [sqrt2_bounds.2]

/-- `degenerateAcuteArrangement` satisfies `IsAcuteOrRight`, so `boundaryProjMap` coincides with
`projMap` on the entire triangle boundary $\partial Q$. -/
theorem degenerateAcuteArrangement_isAcuteOrRight : degenerateAcuteArrangement.IsAcuteOrRight :=
  degArr.isAcuteOrRight_iff.mpr fun i ↦
    (degenerateAcuteArrangement_interiorAngle_lt_pi_div_two i).le

/-! ### Exact base bisector parameter and 4-step orthogonal projection formulas -/

/-- Exact affine coordinate `(11 - √2) / 17` of `bisectorPoint 0` along `line 0` of
`degenerateAcuteArrangement`. -/
def degenerateBaseBisectorParam : ℝ := (11 - √2) / 17

/-- Definitional unfolding of `degenerateBaseBisectorParam`. -/
theorem degenerateBaseBisectorParam_def : degenerateBaseBisectorParam = (11 - √2) / 17 := by rfl

/-- On `degenerateAcuteArrangement`, `bisectorRatio 0` equals `(11 - √2) / 17`. -/
@[simp] theorem degenerateAcuteArrangement_bisectorRatio_zero :
    degenerateAcuteArrangement.bisectorRatio 0 = degenerateBaseBisectorParam := by
  rw [degArr.bisectorRatio_def, show (0 : Fin 3) + 1 = 1 from rfl,
    show (0 : Fin 3) + 2 = 2 from rfl, degenerateAcuteArrangement_dist_zero_one_eq,
    degenerateBaseBisectorParam_def]
  set b := dist (degArr.vertex 0) (degArr.vertex 2)
  have hb_pos : 0 < b := dist_pos.mpr (degArr.vertex_ne_vertex (by decide))
  have hden : (2 - √2 / 2) * b + b ≠ 0 := by nlinarith [sqrt2_bounds.2]
  rw [div_eq_div_iff hden (by norm_num)]
  have hid : (2 - √2 / 2) * 17 = (11 - √2) * (3 - √2 / 2) := by
    ring_nf; rw [sqrt2_sq]; ring
  calc
    (2 - √2 / 2) * b * 17 = ((2 - √2 / 2) * 17) * b := by ring
    _ = ((11 - √2) * (3 - √2 / 2)) * b := by rw [hid]
    _ = (11 - √2) * ((2 - √2 / 2) * b + b) := by ring

/-- `lineAt 0 degenerateBaseBisectorParam` is the base bisector fixed point `bisectorPoint 0`. -/
theorem degenerateAcuteArrangement_lineAt_zero_baseBisector :
    degenerateAcuteArrangement.lineAt 0 degenerateBaseBisectorParam =
      degenerateAcuteArrangement.bisectorPoint 0 := by
  rw [degArr.bisectorPoint_def, degenerateAcuteArrangement_bisectorRatio_zero]

/-- Exact 4-step return contraction factor `(14 - 4 * √2) / 41 ∈ (0, 1)` on
`degenerateAcuteArrangement`. -/
def degenerateContractionFactor : ℝ := (14 - 4 * √2) / 41

/-- Definitional unfolding of `degenerateContractionFactor`. -/
theorem degenerateContractionFactor_def :
    degenerateContractionFactor = (14 - 4 * √2) / 41 := by rfl

/-- Positivity `0 < degenerateContractionFactor`. -/
theorem degenerateContractionFactor_pos : 0 < degenerateContractionFactor := by
  rw [degenerateContractionFactor_def]; linarith [sqrt2_bounds.2]

/-- Strict contraction bound `degenerateContractionFactor < 1`. -/
theorem degenerateContractionFactor_lt_one : degenerateContractionFactor < 1 := by
  rw [degenerateContractionFactor_def]; linarith [sqrt2_bounds.1]

/-- First-step affine coordinate along `line 2` after projecting `lineAt 0 (t₀ + ε)` onto
`line 2`. -/
def degenerateStepCoord1 (ε : ℝ) : ℝ := (7 + 4 * √2) / 17 + (-6 + 2 * √2) / 7 * ε

/-- Definitional unfolding of `degenerateStepCoord1`. -/
theorem degenerateStepCoord1_def (ε : ℝ) :
    degenerateStepCoord1 ε = (7 + 4 * √2) / 17 + (-6 + 2 * √2) / 7 * ε := by rfl

/-- Second-step affine coordinate along `line 1` after projecting `lineAt 2 (u₁ ε)` onto
`line 1`. -/
def degenerateStepCoord2 (ε : ℝ) : ℝ := (25 - 10 * √2) / 34 + (√2 - 1) * ε

/-- Definitional unfolding of `degenerateStepCoord2`. -/
theorem degenerateStepCoord2_def (ε : ℝ) :
    degenerateStepCoord2 ε = (25 - 10 * √2) / 34 + (√2 - 1) * ε := by rfl

/-- Third-step affine coordinate along `line 2` after projecting `lineAt 1 (u₂ ε)` onto
`line 2`. -/
def degenerateStepCoord3 (ε : ℝ) : ℝ := (7 + 4 * √2) / 34 + (-3 + √2) / 7 * ε

/-- Definitional unfolding of `degenerateStepCoord3`. -/
theorem degenerateStepCoord3_def (ε : ℝ) :
    degenerateStepCoord3 ε = (7 + 4 * √2) / 34 + (-3 + √2) / 7 * ε := by rfl

/-- Fourth-step return coordinate `t₀ + degenerateContractionFactor * ε` along `line 0`. -/
def degenerateStepCoord4 (ε : ℝ) : ℝ :=
  degenerateBaseBisectorParam + degenerateContractionFactor * ε

/-- Definitional unfolding of `degenerateStepCoord4`. -/
theorem degenerateStepCoord4_def (ε : ℝ) :
    degenerateStepCoord4 ε = degenerateBaseBisectorParam + degenerateContractionFactor * ε := by rfl

private theorem degen_lineAt_zero (t : ℝ) : degArr.lineAt 0 t = pt2 (t * (17 - √2)) 0 := by
  rw [degArr.lineAt_def, AffineMap.lineMap_apply_module', show (0 : Fin 3) + 1 = 1 from rfl,
    show (0 : Fin 3) + 2 = 2 from rfl, degenerateAcuteArrangement_vertex_one,
    degenerateAcuteArrangement_vertex_two]
  simp

private theorem degen_lineAt_one (t : ℝ) :
    degArr.lineAt 1 t = pt2 ((1 - t) * (17 - √2) + t * 14) (t * (7 + 7 * √2)) := by
  rw [degArr.lineAt_def, AffineMap.lineMap_apply_module', show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, degenerateAcuteArrangement_vertex_two,
    degenerateAcuteArrangement_vertex_zero, pt2_sub, smul_pt2, pt2_add, pt2_eq_iff]
  exact ⟨by ring, by ring⟩

private theorem degen_lineAt_two (t : ℝ) :
    degArr.lineAt 2 t = pt2 ((1 - t) * 14) ((1 - t) * (7 + 7 * √2)) := by
  rw [degArr.lineAt_def, AffineMap.lineMap_apply_module', show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, degenerateAcuteArrangement_vertex_zero,
    degenerateAcuteArrangement_vertex_one, pt2_sub, smul_pt2, pt2_add, pt2_eq_iff]
  exact ⟨by ring, by ring⟩

private theorem degen_lineProj_eq_of_inner_zero {j : Fin 3} {p : Plane2D} {u : ℝ}
    (horth : ⟪p -ᵥ degArr.lineAt j u, degArr.vertex (j + 2) -ᵥ degArr.vertex (j + 1)⟫ = 0) :
    degArr.lineProj j p = degArr.lineAt j u :=
  degArr.lineProj_eq_iff.mpr ⟨degArr.lineAt_mem_line j u, by
    rw [degArr.direction_line_eq_span j, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact horth⟩

/-- Exact Step-1 orthogonal projection from `line 0` onto `line 2` on
`degenerateAcuteArrangement`. -/
theorem degenerateAcuteArrangement_lineProj_step1 (ε : ℝ) :
    degenerateAcuteArrangement.lineProj 2
        (degenerateAcuteArrangement.lineAt 0 (degenerateBaseBisectorParam + ε)) =
      degenerateAcuteArrangement.lineAt 2 (degenerateStepCoord1 ε) := by
  refine degen_lineProj_eq_of_inner_zero ?_
  rw [degen_lineAt_zero, degen_lineAt_two, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, degenerateAcuteArrangement_vertex_zero,
    degenerateAcuteArrangement_vertex_one, pt2_vsub, pt2_vsub, inner_pt2,
    degenerateBaseBisectorParam_def, degenerateStepCoord1_def]
  ring_nf; simp only [sqrt2_cube, sqrt2_sq]; ring

/-- Exact Step-2 orthogonal projection from `line 2` onto `line 1` on
`degenerateAcuteArrangement`. -/
theorem degenerateAcuteArrangement_lineProj_step2 (ε : ℝ) :
    degenerateAcuteArrangement.lineProj 1
        (degenerateAcuteArrangement.lineAt 2 (degenerateStepCoord1 ε)) =
      degenerateAcuteArrangement.lineAt 1 (degenerateStepCoord2 ε) := by
  refine degen_lineProj_eq_of_inner_zero ?_
  rw [degen_lineAt_two, degen_lineAt_one, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, degenerateAcuteArrangement_vertex_two,
    degenerateAcuteArrangement_vertex_zero, pt2_vsub, pt2_vsub, inner_pt2,
    degenerateStepCoord1_def, degenerateStepCoord2_def]
  ring_nf; simp only [sqrt2_cube, sqrt2_sq]; ring

/-- Exact Step-3 orthogonal projection from `line 1` onto `line 2` on
`degenerateAcuteArrangement`. -/
theorem degenerateAcuteArrangement_lineProj_step3 (ε : ℝ) :
    degenerateAcuteArrangement.lineProj 2
        (degenerateAcuteArrangement.lineAt 1 (degenerateStepCoord2 ε)) =
      degenerateAcuteArrangement.lineAt 2 (degenerateStepCoord3 ε) := by
  refine degen_lineProj_eq_of_inner_zero ?_
  rw [degen_lineAt_one, degen_lineAt_two, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, degenerateAcuteArrangement_vertex_zero,
    degenerateAcuteArrangement_vertex_one, pt2_vsub, pt2_vsub, inner_pt2,
    degenerateStepCoord2_def, degenerateStepCoord3_def]
  ring_nf; simp only [sqrt2_cube, sqrt2_sq]; ring

/-- Exact Step-4 orthogonal projection returning from `line 2` onto `line 0` on
`degenerateAcuteArrangement`. -/
theorem degenerateAcuteArrangement_lineProj_step4 (ε : ℝ) :
    degenerateAcuteArrangement.lineProj 0
        (degenerateAcuteArrangement.lineAt 2 (degenerateStepCoord3 ε)) =
      degenerateAcuteArrangement.lineAt 0 (degenerateStepCoord4 ε) := by
  refine degen_lineProj_eq_of_inner_zero ?_
  rw [degen_lineAt_two, degen_lineAt_zero, show (0 : Fin 3) + 1 = 1 from rfl,
    show (0 : Fin 3) + 2 = 2 from rfl, degenerateAcuteArrangement_vertex_one,
    degenerateAcuteArrangement_vertex_two, pt2_vsub, pt2_vsub, inner_pt2,
    degenerateStepCoord3_def, degenerateStepCoord4_def, degenerateBaseBisectorParam_def,
    degenerateContractionFactor_def]
  ring_nf; simp only [sqrt2_cube, sqrt2_sq]; ring

/-! ### Branch bounds, `degenerateIntervalWidth`, and trapping interval `Ia ∈ omegaComponents` -/

/-- Tight rational enclosure `4152 / 10000 < bisectorRatio 1 < 4153 / 10000` on
`degenerateAcuteArrangement`. -/
theorem degenerateAcuteArrangement_bisectorRatio_one_bounds :
    (4152 / 10000 : ℝ) < degenerateAcuteArrangement.bisectorRatio 1 ∧
      degenerateAcuteArrangement.bisectorRatio 1 < (4153 / 10000 : ℝ) := by
  rw [degArr.bisectorRatio_def, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, degenerateAcuteArrangement_dist_one_two,
    dist_comm (degArr.vertex 1) (degArr.vertex 0)]
  set d := dist (degArr.vertex 0) (degArr.vertex 1)
  have hd_pos : 0 < d := dist_pos.mpr (degArr.vertex_ne_vertex (by decide))
  have hd_sq := degenerateAcuteArrangement_dist_sq_zero_one
  have hd_lo : (21945 / 1000 : ℝ) < d := by
    by_contra hle; nlinarith [not_lt.mp hle, hd_pos, hd_sq, sqrt2_bounds.1]
  have hd_hi : d < (21946 / 1000 : ℝ) := by
    by_contra hge; nlinarith [not_lt.mp hge, hd_pos, hd_sq, sqrt2_bounds.2]
  have hden : 0 < 17 - √2 + d := by linarith [sqrt2_bounds.2]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]; linarith [sqrt2_bounds.2]
  · rw [div_lt_iff₀ hden]; linarith [sqrt2_bounds.1]

/-- Tight rational enclosure `521 / 1000 < bisectorRatio 2 < 522 / 1000` on
`degenerateAcuteArrangement`. -/
theorem degenerateAcuteArrangement_bisectorRatio_two_bounds :
    (521 / 1000 : ℝ) < degenerateAcuteArrangement.bisectorRatio 2 ∧
      degenerateAcuteArrangement.bisectorRatio 2 < (522 / 1000 : ℝ) := by
  rw [degArr.bisectorRatio_def, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, dist_comm (degArr.vertex 2) (degArr.vertex 0),
    dist_comm (degArr.vertex 2) (degArr.vertex 1), degenerateAcuteArrangement_dist_one_two]
  set b := dist (degArr.vertex 0) (degArr.vertex 2)
  have hb_pos : 0 < b := dist_pos.mpr (degArr.vertex_ne_vertex (by decide))
  have hb_sq := degenerateAcuteArrangement_dist_sq_zero_two
  have hb_lo : (16973 / 1000 : ℝ) < b := by
    by_contra hle; nlinarith [not_lt.mp hle, hb_pos, hb_sq, sqrt2_bounds.1]
  have hb_hi : b < (16974 / 1000 : ℝ) := by
    by_contra hge; nlinarith [not_lt.mp hge, hb_pos, hb_sq, sqrt2_bounds.2]
  have hden : 0 < b + (17 - √2) := by linarith [sqrt2_bounds.2]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]; linarith [sqrt2_bounds.1]
  · rw [div_lt_iff₀ hden]; linarith [sqrt2_bounds.2]

/-- Exact width `(bisectorRatio 1 - (25 - 10 * √2) / 34) * (√2 + 1)` of the degenerate trapping
interval along `line 0`, chosen so that `degenerateStepCoord2` reaches `bisectorRatio 1` at the
right endpoint. -/
def degenerateIntervalWidth : ℝ :=
  (degenerateAcuteArrangement.bisectorRatio 1 - (25 - 10 * √2) / 34) * (√2 + 1)

/-- Definitional unfolding of `degenerateIntervalWidth`. -/
theorem degenerateIntervalWidth_def :
    degenerateIntervalWidth =
      (degenerateAcuteArrangement.bisectorRatio 1 - (25 - 10 * √2) / 34) * (√2 + 1) := by rfl

/-- Rational enclosure `1 / 5 < degenerateIntervalWidth < 1 / 4`. -/
theorem degenerateIntervalWidth_bounds :
    (1 / 5 : ℝ) < degenerateIntervalWidth ∧ degenerateIntervalWidth < (1 / 4 : ℝ) := by
  rw [degenerateIntervalWidth_def]
  obtain ⟨hb1_lo, hb1_hi⟩ := degenerateAcuteArrangement_bisectorRatio_one_bounds
  refine ⟨?_, ?_⟩ <;> nlinarith [sqrt2_bounds.1, sqrt2_bounds.2]

/-- Positivity `0 < degenerateIntervalWidth`. -/
theorem degenerateIntervalWidth_pos : 0 < degenerateIntervalWidth :=
  by linarith [degenerateIntervalWidth_bounds.1]

/-- At `ε = degenerateIntervalWidth`, `degenerateStepCoord2 ε` equals `bisectorRatio 1`. -/
theorem degenerateStepCoord2_width :
    degenerateStepCoord2 degenerateIntervalWidth =
      degenerateAcuteArrangement.bisectorRatio 1 := by
  rw [degenerateStepCoord2_def, degenerateIntervalWidth_def]
  have hid : (√2 - 1) * (√2 + 1) = (1 : ℝ) := by ring_nf; rw [sqrt2_sq]; ring
  calc
    (25 - 10 * √2) / 34 + (√2 - 1) * ((degArr.bisectorRatio 1 - (25 - 10 * √2) / 34) * (√2 + 1)) =
        (25 - 10 * √2) / 34 +
          (degArr.bisectorRatio 1 - (25 - 10 * √2) / 34) * ((√2 - 1) * (√2 + 1)) := by ring
    _ = degArr.bisectorRatio 1 := by rw [hid]; ring

private theorem degen_coord0_mem_Ioo {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ degenerateIntervalWidth) :
    degenerateBaseBisectorParam + ε ∈ Ioo (degArr.bisectorRatio 0) 1 := by
  rw [degenerateAcuteArrangement_bisectorRatio_zero]
  refine ⟨by linarith, ?_⟩
  rw [degenerateBaseBisectorParam_def]
  linarith [sqrt2_bounds.1, degenerateIntervalWidth_bounds.2]

private theorem degen_coord1_mem_Ioo {ε : ℝ} (hε0 : 0 ≤ ε) (hε_le : ε ≤ degenerateIntervalWidth) :
    degenerateStepCoord1 ε ∈ Ioo (degArr.bisectorRatio 2) 1 := by
  rw [degenerateStepCoord1_def]
  obtain ⟨_, hb2_hi⟩ := degenerateAcuteArrangement_bisectorRatio_two_bounds
  have hsl : (-6 + 2 * √2) / 7 < 0 := by linarith [sqrt2_bounds.2]
  refine ⟨?_, ?_⟩
  · nlinarith [sqrt2_bounds.1, sqrt2_bounds.2, degenerateIntervalWidth_bounds.2]
  · nlinarith [sqrt2_bounds.2]

private theorem degen_coord2_mem_Ioo {ε : ℝ} (hε : ε ∈ Ioo 0 degenerateIntervalWidth) :
    degenerateStepCoord2 ε ∈ Ioo 0 (degArr.bisectorRatio 1) := by
  have hsl : 0 < √2 - 1 := by linarith [sqrt2_bounds.1]
  refine ⟨?_, ?_⟩
  · rw [degenerateStepCoord2_def]; nlinarith [hε.1, sqrt2_bounds.2]
  · rw [← degenerateStepCoord2_width, degenerateStepCoord2_def, degenerateStepCoord2_def]
    nlinarith [hε.2]

private theorem degen_coord3_mem_Ioo {ε : ℝ} (hε0 : 0 ≤ ε) (hε_le : ε ≤ degenerateIntervalWidth) :
    degenerateStepCoord3 ε ∈ Ioo 0 (degArr.bisectorRatio 2) := by
  rw [degenerateStepCoord3_def]
  obtain ⟨hb2_lo, _⟩ := degenerateAcuteArrangement_bisectorRatio_two_bounds
  have hsl : (-3 + √2) / 7 < 0 := by linarith [sqrt2_bounds.2]
  refine ⟨?_, ?_⟩
  · nlinarith [sqrt2_bounds.1, sqrt2_bounds.2, degenerateIntervalWidth_bounds.2]
  · nlinarith [sqrt2_bounds.2]

/-- The upper endpoint `lineAt 0 (degenerateBaseBisectorParam + degenerateIntervalWidth)` reaches
`bisectorPoint 1` in exactly $2$ iterations of `projMap`. -/
theorem degenerateAcuteArrangement_projMap_sq_upperEndpoint :
    degenerateAcuteArrangement.projMap^[2]
        (degenerateAcuteArrangement.lineAt 0
          (degenerateBaseBisectorParam + degenerateIntervalWidth)) =
      degenerateAcuteArrangement.bisectorPoint 1 := by
  have hc0 := degen_coord0_mem_Ioo degenerateIntervalWidth_pos le_rfl
  have hc1 := degen_coord1_mem_Ioo degenerateIntervalWidth_pos.le le_rfl
  change degArr.projMap (degArr.projMap _) = _
  rw [degArr.projMap_lineAt_of_mem_Ioo_right hc0, show (0 : Fin 3) + 2 = 2 from rfl,
    degenerateAcuteArrangement_lineProj_step1, degArr.projMap_lineAt_of_mem_Ioo_right hc1,
    show (2 : Fin 3) + 2 = 1 from rfl, degenerateAcuteArrangement_lineProj_step2,
    degenerateStepCoord2_width, degArr.bisectorPoint_def]

/-- The upper endpoint `lineAt 0 (degenerateBaseBisectorParam + degenerateIntervalWidth)` belongs
to `preimageClosure`. -/
theorem degenerateAcuteArrangement_upperEndpoint_mem_preimageClosure :
    degenerateAcuteArrangement.lineAt 0
        (degenerateBaseBisectorParam + degenerateIntervalWidth) ∈
      degenerateAcuteArrangement.preimageClosure :=
  degArr.mem_preimageClosure_iff.mpr
    ⟨degArr.line_subset_space 0 (degArr.lineAt_mem_line 0 _), 2,
      degenerateAcuteArrangement_projMap_sq_upperEndpoint.symm ▸
        degArr.mem_fixedSet_iff.mpr (degArr.isFixedPt_bisectorPoint 1)⟩

/-- Exact $4$-step `projMap` trajectory for every interior offset
`ε ∈ Ioo 0 degenerateIntervalWidth` above `degenerateBaseBisectorParam`. -/
theorem degenerateAcuteArrangement_projMap_four_steps {ε : ℝ}
    (hε : ε ∈ Ioo 0 degenerateIntervalWidth) :
    let x := degenerateAcuteArrangement.lineAt 0 (degenerateBaseBisectorParam + ε)
    degenerateAcuteArrangement.projMap x =
        degenerateAcuteArrangement.lineAt 2 (degenerateStepCoord1 ε) ∧
      degenerateAcuteArrangement.projMap^[2] x =
        degenerateAcuteArrangement.lineAt 1 (degenerateStepCoord2 ε) ∧
      degenerateAcuteArrangement.projMap^[3] x =
        degenerateAcuteArrangement.lineAt 2 (degenerateStepCoord3 ε) ∧
      degenerateAcuteArrangement.projMap^[4] x =
        degenerateAcuteArrangement.lineAt 0
          (degenerateBaseBisectorParam + degenerateContractionFactor * ε) := by
  have hc0 := degen_coord0_mem_Ioo hε.1 hε.2.le
  have hc1 := degen_coord1_mem_Ioo hε.1.le hε.2.le
  have hc2 := degen_coord2_mem_Ioo hε
  have hc3 := degen_coord3_mem_Ioo hε.1.le hε.2.le
  have hs1 : degArr.projMap (degArr.lineAt 0 (degenerateBaseBisectorParam + ε)) =
      degArr.lineAt 2 (degenerateStepCoord1 ε) := by
    rw [degArr.projMap_lineAt_of_mem_Ioo_right hc0, show (0 : Fin 3) + 2 = 2 from rfl,
      degenerateAcuteArrangement_lineProj_step1]
  have hs2 : degArr.projMap^[2] (degArr.lineAt 0 (degenerateBaseBisectorParam + ε)) =
      degArr.lineAt 1 (degenerateStepCoord2 ε) := by
    change degArr.projMap (degArr.projMap _) = _
    rw [hs1, degArr.projMap_lineAt_of_mem_Ioo_right hc1, show (2 : Fin 3) + 2 = 1 from rfl,
      degenerateAcuteArrangement_lineProj_step2]
  have hs3 : degArr.projMap^[3] (degArr.lineAt 0 (degenerateBaseBisectorParam + ε)) =
      degArr.lineAt 2 (degenerateStepCoord3 ε) := by
    rw [Function.iterate_succ_apply' degArr.projMap 2, hs2,
      degArr.projMap_lineAt_of_mem_Ioo_left hc2, show (1 : Fin 3) + 1 = 2 from rfl,
      degenerateAcuteArrangement_lineProj_step3]
  have hs4 : degArr.projMap^[4] (degArr.lineAt 0 (degenerateBaseBisectorParam + ε)) =
      degArr.lineAt 0 (degenerateBaseBisectorParam + degenerateContractionFactor * ε) := by
    rw [Function.iterate_succ_apply' degArr.projMap 3, hs3,
      degArr.projMap_lineAt_of_mem_Ioo_left hc3, show (2 : Fin 3) + 1 = 0 from rfl,
      degenerateAcuteArrangement_lineProj_step4, degenerateStepCoord4_def]
  exact ⟨hs1, hs2, hs3, hs4⟩

private theorem contraction_pow_mul_mem_Ioo {ε : ℝ} (hε : ε ∈ Ioo 0 degenerateIntervalWidth)
    (r : ℕ) : degenerateContractionFactor ^ r * ε ∈ Ioo 0 degenerateIntervalWidth := by
  have hp_pos : 0 < degenerateContractionFactor ^ r := pow_pos degenerateContractionFactor_pos r
  have hp_le : degenerateContractionFactor ^ r ≤ 1 :=
    pow_le_one₀ degenerateContractionFactor_pos.le degenerateContractionFactor_lt_one.le
  exact ⟨mul_pos hp_pos hε.1, (mul_le_of_le_one_left hε.1.le hp_le).trans_lt hε.2⟩

/-- Closed-form $4r$-step return formula on `degenerateAcuteArrangement` for every
`ε ∈ Ioo 0 degenerateIntervalWidth`. -/
theorem degenerateAcuteArrangement_iterate_four_mul {ε : ℝ}
    (hε : ε ∈ Ioo 0 degenerateIntervalWidth) (r : ℕ) :
    degenerateAcuteArrangement.projMap^[4 * r]
        (degenerateAcuteArrangement.lineAt 0 (degenerateBaseBisectorParam + ε)) =
      degenerateAcuteArrangement.lineAt 0
        (degenerateBaseBisectorParam + degenerateContractionFactor ^ r * ε) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, add_comm (4 * r) 4, Function.iterate_add_apply, ih,
      (degenerateAcuteArrangement_projMap_four_steps (contraction_pow_mul_mem_Ioo hε r)).2.2.2,
      pow_succ', mul_assoc]

/-- No forward iterate of `lineAt 0 (degenerateBaseBisectorParam + ε)` (`ε ∈ Ioo 0 δ`) ever enters
`fixedSet`. -/
theorem degenerateAcuteArrangement_iterate_notMem_fixedSet {ε : ℝ}
    (hε : ε ∈ Ioo 0 degenerateIntervalWidth) (k : ℕ) :
    degenerateAcuteArrangement.projMap^[k]
        (degenerateAcuteArrangement.lineAt 0 (degenerateBaseBisectorParam + ε)) ∉
      degenerateAcuteArrangement.fixedSet := by
  have hk_div : k = k % 4 + 4 * (k / 4) := (Nat.mod_add_div k 4).symm
  rw [hk_div, Function.iterate_add_apply, degenerateAcuteArrangement_iterate_four_mul hε (k / 4)]
  set η := degenerateContractionFactor ^ (k / 4) * ε
  have hη : η ∈ Ioo 0 degenerateIntervalWidth := contraction_pow_mul_mem_Ioo hε (k / 4)
  have hsteps := degenerateAcuteArrangement_projMap_four_steps hη
  have hc0 := degen_coord0_mem_Ioo hη.1 hη.2.le
  have hc1 := degen_coord1_mem_Ioo hη.1.le hη.2.le
  have hc2 := degen_coord2_mem_Ioo hη
  have hc3 := degen_coord3_mem_Ioo hη.1.le hη.2.le
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · rw [h0, Function.iterate_zero_apply]
    exact degArr.lineAt_notMem_fixedSet_of_mem_Ioo_ne
      ⟨(degArr.bisectorRatio_mem_Ioo 0).1.trans hc0.1, hc0.2⟩ hc0.1.ne'
  · rw [h1, Function.iterate_one, hsteps.1]
    exact degArr.lineAt_notMem_fixedSet_of_mem_Ioo_ne
      ⟨(degArr.bisectorRatio_mem_Ioo 2).1.trans hc1.1, hc1.2⟩ hc1.1.ne'
  · rw [h2, hsteps.2.1]
    exact degArr.lineAt_notMem_fixedSet_of_mem_Ioo_ne
      ⟨hc2.1, hc2.2.trans (degArr.bisectorRatio_mem_Ioo 1).2⟩ hc2.2.ne
  · rw [h3, hsteps.2.2.1]
    exact degArr.lineAt_notMem_fixedSet_of_mem_Ioo_ne
      ⟨hc3.1, hc3.2.trans (degArr.bisectorRatio_mem_Ioo 2).2⟩ hc3.2.ne

/-- Every parameter `u ∈ Ioo degenerateBaseBisectorParam
(degenerateBaseBisectorParam + degenerateIntervalWidth)` lies outside `preimageClosure`. -/
theorem degenerateAcuteArrangement_notMem_preimageClosure_of_mem_Ioo {u : ℝ}
    (hu : u ∈ Ioo degenerateBaseBisectorParam
      (degenerateBaseBisectorParam + degenerateIntervalWidth)) :
    degenerateAcuteArrangement.lineAt 0 u ∉ degenerateAcuteArrangement.preimageClosure := by
  intro hpre
  rcases (degArr.mem_preimageClosure_iff.mp hpre).2 with ⟨k, hk⟩
  have hε : u - degenerateBaseBisectorParam ∈ Ioo 0 degenerateIntervalWidth :=
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hu_eq : u = degenerateBaseBisectorParam + (u - degenerateBaseBisectorParam) := by ring
  rw [hu_eq] at hk
  exact degenerateAcuteArrangement_iterate_notMem_fixedSet hε k hk

/-- The degenerate open trapping interval along `edge 0` of `degenerateAcuteArrangement` whose
left endpoint is `bisectorPoint 0` and whose right endpoint maps to `bisectorPoint 1` in $2$
iterations. -/
def degenerateTrappingInterval : Set Plane2D :=
  openSegment ℝ (degenerateAcuteArrangement.lineAt 0 degenerateBaseBisectorParam)
    (degenerateAcuteArrangement.lineAt 0
      (degenerateBaseBisectorParam + degenerateIntervalWidth))

/-- Definitional unfolding of `degenerateTrappingInterval`. -/
theorem degenerateTrappingInterval_def :
    degenerateTrappingInterval =
      openSegment ℝ (degenerateAcuteArrangement.lineAt 0 degenerateBaseBisectorParam)
        (degenerateAcuteArrangement.lineAt 0
          (degenerateBaseBisectorParam + degenerateIntervalWidth)) := by rfl

private theorem degenerateTrappingInterval_image_and_openOmega :
    degenerateTrappingInterval =
      degArr.lineAt 0 '' Ioo degenerateBaseBisectorParam
        (degenerateBaseBisectorParam + degenerateIntervalWidth) ∧
      degenerateTrappingInterval ∈ degArr.openOmegaIntervals := by
  rw [degenerateTrappingInterval_def]
  refine degArr.openSegment_mem_openOmegaIntervals
    (by linarith [degenerateIntervalWidth_pos]) ?_
    degenerateAcuteArrangement_upperEndpoint_mem_preimageClosure
    (fun u hu ↦ degenerateAcuteArrangement_notMem_preimageClosure_of_mem_Ioo hu)
  rw [degenerateAcuteArrangement_lineAt_zero_baseBisector]
  exact degArr.fixedSet_subset_preimageClosure
    (degArr.mem_fixedSet_iff.mpr (degArr.isFixedPt_bisectorPoint 0))

/-- Parameter-interval image characterization of `degenerateTrappingInterval`. -/
theorem degenerateTrappingInterval_eq_image_Ioo :
    degenerateTrappingInterval =
      degenerateAcuteArrangement.lineAt 0 '' Ioo degenerateBaseBisectorParam
        (degenerateBaseBisectorParam + degenerateIntervalWidth) :=
  degenerateTrappingInterval_image_and_openOmega.1

/-- `degenerateTrappingInterval` belongs to `openOmegaIntervals`. -/
theorem degenerateTrappingInterval_mem_openOmegaIntervals :
    degenerateTrappingInterval ∈ degenerateAcuteArrangement.openOmegaIntervals :=
  degenerateTrappingInterval_image_and_openOmega.2

/-- `degenerateTrappingInterval` is a genuine continuity component in `omegaComponents`. -/
theorem degenerateTrappingInterval_mem_omegaComponents :
    degenerateTrappingInterval ∈ degenerateAcuteArrangement.omegaComponents :=
  degArr.openOmegaIntervals_subset_omegaComponents
    degenerateTrappingInterval_mem_openOmegaIntervals

private theorem degenerateTrappingInterval_return_and_disjoint :
    degArr.projMap^[4] '' degenerateTrappingInterval ⊆ degenerateTrappingInterval ∧
      ∀ r, 1 ≤ r → r < 4 →
        Disjoint (degArr.projMap^[r] '' degenerateTrappingInterval)
          degenerateTrappingInterval := by
  have hIa_line : degenerateTrappingInterval ⊆ (degArr.line 0 : Set Plane2D) := by
    rw [degenerateTrappingInterval_eq_image_Ioo]
    rintro _ ⟨u, _, rfl⟩; exact degArr.lineAt_mem_line 0 u
  refine ⟨?_, fun r hr1 hr4 ↦ ?_⟩
  · rw [degenerateTrappingInterval_eq_image_Ioo]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hε : u - degenerateBaseBisectorParam ∈ Ioo 0 degenerateIntervalWidth :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hu_eq : u = degenerateBaseBisectorParam + (u - degenerateBaseBisectorParam) := by ring
    rw [hu_eq, (degenerateAcuteArrangement_projMap_four_steps hε).2.2.2]
    have hη := contraction_pow_mul_mem_Ioo hε 1
    rw [pow_one] at hη
    exact ⟨_, ⟨by linarith [hη.1], by linarith [hη.2]⟩, rfl⟩
  · have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr_cases with rfl | rfl | rfl
    · refine (degArr.disjoint_openEdge_line (by decide : (2 : Fin 3) ≠ 0)).mono ?_ hIa_line
      rw [degenerateTrappingInterval_eq_image_Ioo]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hε : u - degenerateBaseBisectorParam ∈ Ioo 0 degenerateIntervalWidth :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu_eq : u = degenerateBaseBisectorParam + (u - degenerateBaseBisectorParam) := by ring
      rw [Function.iterate_one, hu_eq, (degenerateAcuteArrangement_projMap_four_steps hε).1,
        degArr.lineAt_mem_openEdge_iff]
      have hc1 := degen_coord1_mem_Ioo hε.1.le hε.2.le
      exact ⟨(degArr.bisectorRatio_mem_Ioo 2).1.trans hc1.1, hc1.2⟩
    · refine (degArr.disjoint_openEdge_line (by decide : (1 : Fin 3) ≠ 0)).mono ?_ hIa_line
      rw [degenerateTrappingInterval_eq_image_Ioo]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hε : u - degenerateBaseBisectorParam ∈ Ioo 0 degenerateIntervalWidth :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu_eq : u = degenerateBaseBisectorParam + (u - degenerateBaseBisectorParam) := by ring
      rw [hu_eq, (degenerateAcuteArrangement_projMap_four_steps hε).2.1,
        degArr.lineAt_mem_openEdge_iff]
      have hc2 := degen_coord2_mem_Ioo hε
      exact ⟨hc2.1, hc2.2.trans (degArr.bisectorRatio_mem_Ioo 1).2⟩
    · refine (degArr.disjoint_openEdge_line (by decide : (2 : Fin 3) ≠ 0)).mono ?_ hIa_line
      rw [degenerateTrappingInterval_eq_image_Ioo]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hε : u - degenerateBaseBisectorParam ∈ Ioo 0 degenerateIntervalWidth :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu_eq : u = degenerateBaseBisectorParam + (u - degenerateBaseBisectorParam) := by ring
      rw [hu_eq, (degenerateAcuteArrangement_projMap_four_steps hε).2.2.1,
        degArr.lineAt_mem_openEdge_iff]
      have hc3 := degen_coord3_mem_Ioo hε.1.le hε.2.le
      exact ⟨hc3.1, hc3.2.trans (degArr.bisectorRatio_mem_Ioo 2).2⟩

/-- `degenerateTrappingInterval` is a trapping interval of `degenerateAcuteArrangement`. -/
theorem degenerateTrappingInterval_isTrappingInterval :
    degenerateAcuteArrangement.IsTrappingInterval degenerateTrappingInterval :=
  degArr.isTrappingInterval_iff.mpr ⟨degenerateTrappingInterval_mem_omegaComponents, 4, by omega,
    degenerateTrappingInterval_return_and_disjoint.1,
    degenerateTrappingInterval_return_and_disjoint.2⟩

/-- `degenerateTrappingInterval` has minimal return period $4$. -/
theorem degenerateTrappingInterval_minReturnPeriod :
    degenerateAcuteArrangement.minReturnPeriod degenerateTrappingInterval = 4 :=
  degenerateTrappingInterval_isTrappingInterval.minReturnPeriod_eq_of_spec (by omega)
    degenerateTrappingInterval_return_and_disjoint.1
    degenerateTrappingInterval_return_and_disjoint.2

/-! ### Asymptotics of `degenerateInitialPt` and non-convergence to periodic orbits -/

/-- Explicit initial point `lineAt 0 (degenerateBaseBisectorParam + 1 / 10)` inside
`degenerateTrappingInterval`. -/
def degenerateInitialPt : Plane2D :=
  degenerateAcuteArrangement.lineAt 0 (degenerateBaseBisectorParam + 1 / 10)

/-- Definitional unfolding of `degenerateInitialPt`. -/
theorem degenerateInitialPt_def :
    degenerateInitialPt =
      degenerateAcuteArrangement.lineAt 0 (degenerateBaseBisectorParam + 1 / 10) := by rfl

/-- Second asymptotic cluster point `lineAt 2 ((7 + 4 * √2) / 17)` attained along the `4r + 1`
subsequence of `degenerateInitialPt`. -/
def degenerateSecondLimitPt : Plane2D :=
  degenerateAcuteArrangement.lineAt 2 ((7 + 4 * √2) / 17)

/-- Definitional unfolding of `degenerateSecondLimitPt`. -/
theorem degenerateSecondLimitPt_def :
    degenerateSecondLimitPt = degenerateAcuteArrangement.lineAt 2 ((7 + 4 * √2) / 17) := by rfl

/-- `degenerateSecondLimitPt` is the orthogonal projection of `bisectorPoint 0` onto `line 2`. -/
theorem degenerateSecondLimitPt_eq_lineProj_bisectorPoint :
    degenerateSecondLimitPt =
      degenerateAcuteArrangement.lineProj 2 (degenerateAcuteArrangement.bisectorPoint 0) := by
  have h := degenerateAcuteArrangement_lineProj_step1 0
  rw [add_zero, degenerateAcuteArrangement_lineAt_zero_baseBisector, degenerateStepCoord1_def,
    mul_zero, add_zero, ← degenerateSecondLimitPt_def] at h
  exact h.symm

/-- `degenerateSecondLimitPt` is distinct from `bisectorPoint 0`. -/
theorem degenerateSecondLimitPt_ne_bisectorPoint_zero :
    degenerateSecondLimitPt ≠ degenerateAcuteArrangement.bisectorPoint 0 := by
  intro heq
  have hmem2 : degenerateSecondLimitPt ∈ degArr.openEdge 2 := by
    rw [degenerateSecondLimitPt_def, degArr.lineAt_mem_openEdge_iff]
    exact ⟨by linarith [sqrt2_bounds.1], by linarith [sqrt2_bounds.2]⟩
  have hmem0 : degArr.bisectorPoint 0 ∈ degArr.line 0 := degArr.bisectorPoint_mem_line 0
  exact Set.disjoint_left.mp (degArr.disjoint_openEdge_line (by decide : (2 : Fin 3) ≠ 0))
    hmem2 (heq ▸ hmem0)

private theorem tenth_mem_Ioo_width : (1 / 10 : ℝ) ∈ Ioo 0 degenerateIntervalWidth :=
  ⟨by norm_num, by linarith [degenerateIntervalWidth_bounds.1]⟩

/-- `degenerateInitialPt` belongs to `degenerateTrappingInterval`. -/
theorem degenerateInitialPt_mem_trappingInterval :
    degenerateInitialPt ∈ degenerateTrappingInterval := by
  rw [degenerateInitialPt_def, degenerateTrappingInterval_eq_image_Ioo]
  exact ⟨degenerateBaseBisectorParam + 1 / 10,
    ⟨by linarith, by linarith [tenth_mem_Ioo_width.2]⟩, rfl⟩

/-- `degenerateInitialPt` lies on the triangle boundary $\partial Q$. -/
theorem degenerateInitialPt_mem_boundary :
    degenerateInitialPt ∈ degenerateAcuteArrangement.boundary := by
  rw [degenerateInitialPt_def, degArr.lineAt_mem_boundary_iff]
  have hc0 := degen_coord0_mem_Ioo tenth_mem_Ioo_width.1 tenth_mem_Ioo_width.2.le
  exact ⟨((degArr.bisectorRatio_mem_Ioo 0).1.trans hc0.1).le, hc0.2.le⟩

/-- `degenerateInitialPt` belongs to `nonPreimageSpace` ($X \setminus \Omega$). -/
theorem degenerateInitialPt_mem_nonPreimageSpace :
    degenerateInitialPt ∈ degenerateAcuteArrangement.nonPreimageSpace :=
  degArr.omegaComponent_subset_nonPreimageSpace degenerateTrappingInterval_mem_omegaComponents
    degenerateInitialPt_mem_trappingInterval

/-- Iterates of `boundaryProjMap` and `projMap` coincide on `degenerateInitialPt`. -/
theorem iterate_boundaryProjMap_degenerateInitialPt (k : ℕ) :
    degenerateAcuteArrangement.boundaryProjMap^[k] degenerateInitialPt =
      degenerateAcuteArrangement.projMap^[k] degenerateInitialPt :=
  degArr.iterate_boundaryProjMap_eq_projMap_of_isAcuteOrRight
    degenerateAcuteArrangement_isAcuteOrRight degenerateInitialPt_mem_boundary k

/-- `degenerateInitialPt` never reaches `fixedSet` or `boundaryFixedSet` under `projMap` or
`boundaryProjMap`. -/
theorem iterate_degenerateInitialPt_notMem_fixedSet (k : ℕ) :
    degenerateAcuteArrangement.projMap^[k] degenerateInitialPt ∉
        degenerateAcuteArrangement.fixedSet ∧
      degenerateAcuteArrangement.boundaryProjMap^[k] degenerateInitialPt ∉
        degenerateAcuteArrangement.fixedSet ∧
      degenerateAcuteArrangement.boundaryProjMap^[k] degenerateInitialPt ∉
        degenerateAcuteArrangement.boundaryFixedSet := by
  have hnfix : degArr.projMap^[k] degenerateInitialPt ∉ degArr.fixedSet := by
    rw [degenerateInitialPt_def]
    exact degenerateAcuteArrangement_iterate_notMem_fixedSet tenth_mem_Ioo_width k
  rw [iterate_boundaryProjMap_degenerateInitialPt]
  refine ⟨hnfix, hnfix, fun hbf ↦ hnfix ?_⟩
  obtain ⟨hb, heq⟩ := degArr.mem_boundaryFixedSet_iff.mp hbf
  rw [degArr.boundaryProjMap_eq_projMap_of_isAcuteOrRight
    degenerateAcuteArrangement_isAcuteOrRight hb] at heq
  exact degArr.mem_fixedSet_iff.mpr
    (degArr.isFixedPt_iff.mpr ⟨degArr.boundary_subset_space hb, heq⟩)

/-- Neither `projMap^[k] degenerateInitialPt` nor `boundaryProjMap^[k] degenerateInitialPt`
converges to any point `q : Plane2D` as `k → ∞`. -/
theorem not_tendsto_iterate_degenerateInitialPt (q : Plane2D) :
    ¬Tendsto (fun k ↦ degenerateAcuteArrangement.projMap^[k] degenerateInitialPt) atTop (𝓝 q) ∧
      ¬Tendsto (fun k ↦ degenerateAcuteArrangement.boundaryProjMap^[k] degenerateInitialPt)
        atTop (𝓝 q) := by
  obtain ⟨hsp, hnpre⟩ := degArr.mem_nonPreimageSpace_iff.mp
    degenerateInitialPt_mem_nonPreimageSpace
  have hnp := degArr.not_tendsto_iterate_projMap_of_notMem_preimageClosure hsp hnpre q
  refine ⟨hnp, ?_⟩
  simpa only [iterate_boundaryProjMap_degenerateInitialPt] using hnp

/-- The $4r$-return subsequence `projMap^[4 * r] degenerateInitialPt` converges to
`bisectorPoint 0`. -/
theorem tendsto_iterate_four_mul_degenerateInitialPt :
    Tendsto (fun r ↦ degenerateAcuteArrangement.projMap^[4 * r] degenerateInitialPt)
      atTop (𝓝 (degenerateAcuteArrangement.bisectorPoint 0)) := by
  have hpow : Tendsto (fun r : ℕ ↦ degenerateContractionFactor ^ r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one degenerateContractionFactor_pos.le
      degenerateContractionFactor_lt_one
  have hparam : Tendsto
      (fun r : ℕ ↦ degenerateBaseBisectorParam + degenerateContractionFactor ^ r * (1 / 10))
      atTop (𝓝 degenerateBaseBisectorParam) := by
    simpa using tendsto_const_nhds.add (hpow.mul_const (1 / 10 : ℝ))
  have hline := ((degArr.continuous_lineAt 0).tendsto degenerateBaseBisectorParam).comp hparam
  rw [degenerateAcuteArrangement_lineAt_zero_baseBisector] at hline
  refine hline.congr fun r ↦ ?_
  dsimp only [Function.comp_apply]
  rw [degenerateInitialPt_def,
    degenerateAcuteArrangement_iterate_four_mul tenth_mem_Ioo_width r]

/-- The shifted subsequence `projMap^[4 * r + 1] degenerateInitialPt` converges to
`degenerateSecondLimitPt`. -/
theorem tendsto_iterate_four_mul_add_one_degenerateInitialPt :
    Tendsto (fun r ↦ degenerateAcuteArrangement.projMap^[4 * r + 1] degenerateInitialPt)
      atTop (𝓝 degenerateSecondLimitPt) := by
  have hpow : Tendsto (fun r : ℕ ↦ degenerateContractionFactor ^ r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one degenerateContractionFactor_pos.le
      degenerateContractionFactor_lt_one
  have hparam : Tendsto
      (fun r : ℕ ↦ degenerateStepCoord1 (degenerateContractionFactor ^ r * (1 / 10)))
      atTop (𝓝 ((7 + 4 * √2) / 17)) := by
    have h1 := (tendsto_const_nhds (x := (7 + 4 * √2) / 17)).add
      ((hpow.mul_const (1 / 10 : ℝ)).const_mul ((-6 + 2 * √2) / 7))
    simpa [degenerateStepCoord1_def] using h1
  have hline := ((degArr.continuous_lineAt 2).tendsto ((7 + 4 * √2) / 17)).comp hparam
  rw [← degenerateSecondLimitPt_def] at hline
  refine hline.congr fun r ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Function.iterate_succ_apply', degenerateInitialPt_def,
    degenerateAcuteArrangement_iterate_four_mul tenth_mem_Ioo_width r,
    (degenerateAcuteArrangement_projMap_four_steps
      (contraction_pow_mul_mem_Ioo tenth_mem_Ioo_width r)).1]

private theorem not_tendsto_periodicOrbit_of_two_cluster_pts {f : Plane2D → Plane2D}
    {x₀ z₀ z₁ : Plane2D} (hne : z₀ ≠ z₁) (hfix : f z₀ = z₀)
    (ht0 : Tendsto (fun r : ℕ ↦ f^[4 * r] x₀) atTop (𝓝 z₀))
    (ht1 : Tendsto (fun r : ℕ ↦ f^[4 * r + 1] x₀) atTop (𝓝 z₁))
    {p : Plane2D} (hp : p ∈ Function.periodicPts f) :
    ¬Tendsto (fun k : ℕ ↦ Metric.infDist (f^[k] x₀) (Set.range fun n : ℕ ↦ f^[n] p))
        atTop (𝓝 0) ∧
      ¬Tendsto (fun k : ℕ ↦ dist (f^[k] x₀) (f^[k] p)) atTop (𝓝 0) := by
  set orb : Set Plane2D := Set.range fun n : ℕ ↦ f^[n] p
  rcases hp with ⟨m, hm_pos, hper⟩
  have horb_ne : orb.Nonempty := ⟨p, 0, rfl⟩
  have horb_fin : orb.Finite := by
    refine ((Finset.range m).finite_toSet.image (fun r : ℕ ↦ f^[r] p)).subset ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨n % m, Finset.mem_range.mpr (Nat.mod_lt n hm_pos), ?_⟩
    change f^[n % m] p = f^[n] p
    conv_rhs => rw [← Nat.mod_add_div n m, Function.iterate_add_apply,
      (hper.mul_const (n / m)).eq]
  have horb_cl : IsClosed orb := horb_fin.isClosed
  have hn_inf : ¬Tendsto (fun k : ℕ ↦ Metric.infDist (f^[k] x₀) orb) atTop (𝓝 0) := by
    intro hinf
    have hg0 : Tendsto (fun r : ℕ ↦ 4 * r) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
    have hg1 : Tendsto (fun r : ℕ ↦ 4 * r + 1) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
    have hcont := Metric.continuous_infDist_pt orb
    have hz0_inf : Metric.infDist z₀ orb = 0 :=
      tendsto_nhds_unique ((hcont.tendsto z₀).comp ht0) (hinf.comp hg0)
    have hz1_inf : Metric.infDist z₁ orb = 0 :=
      tendsto_nhds_unique ((hcont.tendsto z₁).comp ht1) (hinf.comp hg1)
    have hz0_mem : z₀ ∈ orb := (horb_cl.mem_iff_infDist_zero horb_ne).mpr hz0_inf
    have hz1_mem : z₁ ∈ orb := (horb_cl.mem_iff_infDist_zero horb_ne).mpr hz1_inf
    rcases hz0_mem with ⟨a, ha⟩
    change f^[a] p = z₀ at ha
    have ha_le : a ≤ m * (a + 1) := by nlinarith
    have hp_eq_z0 : p = z₀ := by
      calc
        p = f^[m * (a + 1)] p := (hper.mul_const (a + 1)).eq.symm
        _ = f^[(m * (a + 1) - a) + a] p := by rw [Nat.sub_add_cancel ha_le]
        _ = f^[m * (a + 1) - a] z₀ := by rw [Function.iterate_add_apply, ha]
        _ = z₀ := Function.IsFixedPt.iterate hfix _
    rcases hz1_mem with ⟨b, hb⟩
    change f^[b] p = z₁ at hb
    rw [hp_eq_z0, Function.IsFixedPt.iterate hfix b] at hb
    exact hne hb
  refine ⟨hn_inf, fun hdist ↦ hn_inf ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist
    (fun k ↦ Metric.infDist_nonneg)
    (fun k ↦ Metric.infDist_le_dist_of_mem ⟨k, rfl⟩)

/-- For every periodic point `p` of `projMap`, `degenerateInitialPt` neither converges in
`Metric.infDist` to `orbit p` nor shadows `p` in pairwise distance `dist (T^[k] x₀) (T^[k] p)`. -/
theorem not_tendsto_periodicOrbit_projMap_degenerateInitialPt {p : Plane2D}
    (hp : p ∈ Function.periodicPts degenerateAcuteArrangement.projMap) :
    ¬Tendsto (fun k ↦ Metric.infDist
        (degenerateAcuteArrangement.projMap^[k] degenerateInitialPt)
        (degenerateAcuteArrangement.orbit p)) atTop (𝓝 0) ∧
      ¬Tendsto (fun k ↦ dist (degenerateAcuteArrangement.projMap^[k] degenerateInitialPt)
        (degenerateAcuteArrangement.projMap^[k] p)) atTop (𝓝 0) := by
  rw [degArr.orbit_def]
  exact not_tendsto_periodicOrbit_of_two_cluster_pts
    degenerateSecondLimitPt_ne_bisectorPoint_zero.symm
    (degArr.projMap_bisectorPoint 0)
    tendsto_iterate_four_mul_degenerateInitialPt
    tendsto_iterate_four_mul_add_one_degenerateInitialPt hp

/-- For every periodic point `p` of `boundaryProjMap`, `degenerateInitialPt` neither converges in
`Metric.infDist` to `boundaryOrbit p` nor shadows `p` in pairwise distance. -/
theorem not_tendsto_periodicOrbit_boundaryProjMap_degenerateInitialPt {p : Plane2D}
    (hp : p ∈ Function.periodicPts degenerateAcuteArrangement.boundaryProjMap) :
    ¬Tendsto (fun k ↦ Metric.infDist
        (degenerateAcuteArrangement.boundaryProjMap^[k] degenerateInitialPt)
        (degenerateAcuteArrangement.boundaryOrbit p)) atTop (𝓝 0) ∧
      ¬Tendsto (fun k ↦ dist
        (degenerateAcuteArrangement.boundaryProjMap^[k] degenerateInitialPt)
        (degenerateAcuteArrangement.boundaryProjMap^[k] p)) atTop (𝓝 0) := by
  have hfix_b : degArr.boundaryProjMap (degArr.bisectorPoint 0) = degArr.bisectorPoint 0 := by
    rw [degArr.boundaryProjMap_eq_projMap_of_isAcuteOrRight
      degenerateAcuteArrangement_isAcuteOrRight (degArr.bisectorPoint_mem_boundary 0),
      degArr.projMap_bisectorPoint 0]
  have ht0_b : Tendsto (fun r ↦ degArr.boundaryProjMap^[4 * r] degenerateInitialPt)
      atTop (𝓝 (degArr.bisectorPoint 0)) := by
    simpa only [iterate_boundaryProjMap_degenerateInitialPt] using
      tendsto_iterate_four_mul_degenerateInitialPt
  have ht1_b : Tendsto (fun r ↦ degArr.boundaryProjMap^[4 * r + 1] degenerateInitialPt)
      atTop (𝓝 degenerateSecondLimitPt) := by
    simpa only [iterate_boundaryProjMap_degenerateInitialPt] using
      tendsto_iterate_four_mul_add_one_degenerateInitialPt
  rw [degArr.boundaryOrbit_def]
  exact not_tendsto_periodicOrbit_of_two_cluster_pts
    degenerateSecondLimitPt_ne_bisectorPoint_zero.symm hfix_b ht0_b ht1_b hp

/-- Complete counterexample on the strictly acute scalene triangle `degenerateAcuteArrangement`
refuting the global asymptotic trichotomy: `degenerateInitialPt` lies in the return-period-$4$
trapping interval `degenerateTrappingInterval ⊆ boundary ∩ nonPreimageSpace`, never reaches a fixed
point in finitely many iterations, does not converge to any point in `Plane2D`, accumulates along
its $4r$ and $4r + 1$ subsequences at `bisectorPoint 0` and `degenerateSecondLimitPt ≠
bisectorPoint 0`, and does not converge to any periodic orbit of either `projMap` or
`boundaryProjMap`. -/
theorem counterexample_cor4_4_degenerateAcuteArrangement :
    (∀ i : Fin 3, degenerateAcuteArrangement.interiorAngle i < π / 2) ∧
      Function.Injective degenerateAcuteArrangement.sideLength ∧
      degenerateAcuteArrangement.IsTrappingInterval degenerateTrappingInterval ∧
      degenerateAcuteArrangement.minReturnPeriod degenerateTrappingInterval = 4 ∧
      degenerateInitialPt ∈ degenerateTrappingInterval ∧
      degenerateInitialPt ∈ degenerateAcuteArrangement.boundary ∧
      degenerateInitialPt ∈ degenerateAcuteArrangement.nonPreimageSpace ∧
      (∀ k : ℕ, degenerateAcuteArrangement.projMap^[k] degenerateInitialPt ∉
        degenerateAcuteArrangement.fixedSet) ∧
      (∀ k : ℕ, degenerateAcuteArrangement.boundaryProjMap^[k] degenerateInitialPt ∉
          degenerateAcuteArrangement.fixedSet ∧
        degenerateAcuteArrangement.boundaryProjMap^[k] degenerateInitialPt ∉
          degenerateAcuteArrangement.boundaryFixedSet) ∧
      (∀ q : Plane2D,
        ¬Tendsto (fun k ↦ degenerateAcuteArrangement.projMap^[k] degenerateInitialPt)
            atTop (𝓝 q) ∧
          ¬Tendsto (fun k ↦ degenerateAcuteArrangement.boundaryProjMap^[k] degenerateInitialPt)
            atTop (𝓝 q)) ∧
      Tendsto (fun r ↦ degenerateAcuteArrangement.projMap^[4 * r] degenerateInitialPt)
        atTop (𝓝 (degenerateAcuteArrangement.bisectorPoint 0)) ∧
      Tendsto (fun r ↦ degenerateAcuteArrangement.projMap^[4 * r + 1] degenerateInitialPt)
        atTop (𝓝 degenerateSecondLimitPt) ∧
      degenerateSecondLimitPt ≠ degenerateAcuteArrangement.bisectorPoint 0 ∧
      (∀ p ∈ Function.periodicPts degenerateAcuteArrangement.projMap,
        ¬Tendsto (fun k ↦ Metric.infDist
            (degenerateAcuteArrangement.projMap^[k] degenerateInitialPt)
            (degenerateAcuteArrangement.orbit p)) atTop (𝓝 0) ∧
          ¬Tendsto (fun k ↦ dist (degenerateAcuteArrangement.projMap^[k] degenerateInitialPt)
            (degenerateAcuteArrangement.projMap^[k] p)) atTop (𝓝 0)) ∧
      (∀ p ∈ Function.periodicPts degenerateAcuteArrangement.boundaryProjMap,
        ¬Tendsto (fun k ↦ Metric.infDist
            (degenerateAcuteArrangement.boundaryProjMap^[k] degenerateInitialPt)
            (degenerateAcuteArrangement.boundaryOrbit p)) atTop (𝓝 0) ∧
          ¬Tendsto (fun k ↦ dist
            (degenerateAcuteArrangement.boundaryProjMap^[k] degenerateInitialPt)
            (degenerateAcuteArrangement.boundaryProjMap^[k] p)) atTop (𝓝 0)) :=
  ⟨degenerateAcuteArrangement_interiorAngle_lt_pi_div_two,
    degenerateAcuteArrangement_sideLength_injective,
    degenerateTrappingInterval_isTrappingInterval,
    degenerateTrappingInterval_minReturnPeriod,
    degenerateInitialPt_mem_trappingInterval,
    degenerateInitialPt_mem_boundary,
    degenerateInitialPt_mem_nonPreimageSpace,
    fun k ↦ (iterate_degenerateInitialPt_notMem_fixedSet k).1,
    fun k ↦ (iterate_degenerateInitialPt_notMem_fixedSet k).2,
    not_tendsto_iterate_degenerateInitialPt,
    tendsto_iterate_four_mul_degenerateInitialPt,
    tendsto_iterate_four_mul_add_one_degenerateInitialPt,
    degenerateSecondLimitPt_ne_bisectorPoint_zero,
    fun _ hp ↦ not_tendsto_periodicOrbit_projMap_degenerateInitialPt hp,
    fun _ hp ↦ not_tendsto_periodicOrbit_boundaryProjMap_degenerateInitialPt hp⟩

end Papers.arxiv_2408_16019

end
