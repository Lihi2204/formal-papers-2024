module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "The Largest Empty Sphere
   Problem in 3D Hollowed Point Clouds", arXiv:2401.07593, https://arxiv.org/abs/2401.07593.
   Original paper copyright (c) 2024 Netzer Moriya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements, models, and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Geometry.Convex.MinkowskiCaratheodory

/-!
# Convex Hull Vertices, Point-to-Segment Distance, and Minimal Distance Scoring

This module formalizes the convex-hull vertex decomposition and Minimal Distance Scoring (MDS)
step of the Maximal Internal Envelope approach to the Largest Empty Sphere Problem in
three-dimensional hollowed point clouds.

Given a finite point cloud $P$, its extreme-point vertex subset $P_{\mathrm{CH}}$ and interior
cloud $P \setminus P_{\mathrm{CH}}$ partition $P$, every segment $L_{ij} = [u, v]$ admits a
closed-form orthogonal projection point with exact Euclidean point-to-segment distance
$d(L_{ij}, p)$, and the average interior-cloud distance $\mathrm{MDS}(L_{ij})$ attains its
minimum over distinct convex-hull vertex pairs whenever $P \setminus P_{\mathrm{CH}}$ is
nonempty.

## Main declarations

- **Convex hull vertices and interior cloud**:
  - `LargestEmptySphere.convexHullVertices`, `LargestEmptySphere.convexHullVertices_def`,
    `LargestEmptySphere.mem_convexHullVertices_iff`, `LargestEmptySphere.convexHullVertices_subset`,
    `LargestEmptySphere.coe_convexHullVertices_eq_extremePoints`,
    `LargestEmptySphere.convexHull_convexHullVertices`,
    `LargestEmptySphere.convexHullVertices_nonempty_iff`,
    `LargestEmptySphere.convexHullVertices_empty`, `LargestEmptySphere.convexHullVertices_singleton`
  - `LargestEmptySphere.interiorCloud`, `LargestEmptySphere.interiorCloud_def`,
    `LargestEmptySphere.mem_interiorCloud_iff`, `LargestEmptySphere.interiorCloud_subset`,
    `LargestEmptySphere.disjoint_interiorCloud_convexHullVertices`,
    `LargestEmptySphere.card_interiorCloud_add_card_convexHullVertices`,
    `LargestEmptySphere.interiorCloud_subset_convexHull`,
    `LargestEmptySphere.interiorCloud_subset_convexHullVertices`
- **Line segments and Euclidean point-to-segment distance**:
  - `LargestEmptySphere.segDist`, `LargestEmptySphere.segDist_def`,
    `LargestEmptySphere.segDist_nonneg`, `LargestEmptySphere.segDist_symm`,
    `LargestEmptySphere.segDist_self`, `LargestEmptySphere.segDist_eq_zero_iff`,
    `LargestEmptySphere.segDist_le_dist_of_mem`, `LargestEmptySphere.segDist_le_min_endpoints`,
    `LargestEmptySphere.lipschitzWith_segDist`, `LargestEmptySphere.continuous_segDist`
  - `LargestEmptySphere.segProjParam`, `LargestEmptySphere.segProjParam_def`,
    `LargestEmptySphere.segProjParam_self`, `LargestEmptySphere.segProjParam_mem_Icc`,
    `LargestEmptySphere.segProj`, `LargestEmptySphere.segProj_def`,
    `LargestEmptySphere.segProj_self`, `LargestEmptySphere.segProj_mem_segment`,
    `LargestEmptySphere.inner_sub_segProj_le_zero`, `LargestEmptySphere.dist_segProj_le`,
    `LargestEmptySphere.segDist_eq_dist_segProj`, `LargestEmptySphere.eq_segProj_of_dist_eq_segDist`
- **Minimal Distance Scoring and optimal hull segments**:
  - `LargestEmptySphere.mdsScore`, `LargestEmptySphere.mdsScore_def`,
    `LargestEmptySphere.mdsScore_eq_sum`, `LargestEmptySphere.mdsScore_nonneg`,
    `LargestEmptySphere.mdsScore_symm`, `LargestEmptySphere.mdsScore_eq_zero_iff`,
    `LargestEmptySphere.mdsScore_le_avg_dist_of_mem`
  - `LargestEmptySphere.IsBestHullSegment`, `LargestEmptySphere.isBestHullSegment_def`,
    `LargestEmptySphere.isBestHullSegment_iff`, `LargestEmptySphere.IsBestHullSegment.symm`,
    `LargestEmptySphere.exists_isBestHullSegment`,
    `LargestEmptySphere.two_le_card_convexHullVertices_of_interiorCloud_nonempty`,
    `LargestEmptySphere.exists_isBestHullSegment_of_interiorCloud_nonempty`

## Source correspondence

Source paper: Netzer Moriya, *The Largest Empty Sphere Problem in 3D Hollowed Point Clouds*,
`arXiv:2401.07593` (`Largest_Empty_Sphere_Problem_4.tex`).

- Section 4 (lines 164--179) and Table 1 (lines 265--285, Steps 1--4):
  `convexHullVertices`, `interiorCloud`, `segDist`, `segProj`, `mdsScore`.
- Section 4.1.1 Equation (1) (lines 206--216): `mdsScore`, `mdsScore_eq_sum`, `mdsScore_nonneg`,
  `mdsScore_symm`, `mdsScore_eq_zero_iff`, `mdsScore_le_avg_dist_of_mem`.
- Table 1 Step 5 and Section 4.1.1 optimal segment selection (lines 228--240, 270--275):
  `IsBestHullSegment`, `exists_isBestHullSegment`,
  `two_le_card_convexHullVertices_of_interiorCloud_nonempty`,
  `exists_isBestHullSegment_of_interiorCloud_nonempty`.
-/

public section

namespace Papers.arxiv_2401_07593

namespace LargestEmptySphere

/-! ### 1. Convex Hull Vertices and Interior Cloud -/

section ConvexHullVertices

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The finite set $P_{\mathrm{CH}}$ of extreme-point vertices of the convex hull of $P$. -/
noncomputable def convexHullVertices (P : Finset E) : Finset E := by
  classical
  exact P.filter (fun p ↦ p ∈ Set.extremePoints ℝ (convexHull ℝ (P : Set E)))

/-- Definitional unfolding of `convexHullVertices`. -/
lemma convexHullVertices_def (P : Finset E) :
    convexHullVertices P = by
      classical
      exact P.filter (fun p ↦ p ∈ Set.extremePoints ℝ (convexHull ℝ (P : Set E))) :=
  by rfl

/-- Membership characterization for `convexHullVertices`. -/
@[grind =]
lemma mem_convexHullVertices_iff {P : Finset E} {p : E} :
    p ∈ convexHullVertices P ↔
      p ∈ P ∧ p ∈ Set.extremePoints ℝ (convexHull ℝ (P : Set E)) := by
  classical
  rw [convexHullVertices_def, Finset.mem_filter]

/-- Every convex hull vertex of $P$ belongs to $P$. -/
lemma convexHullVertices_subset (P : Finset E) : convexHullVertices P ⊆ P := by
  intro p hp
  exact (mem_convexHullVertices_iff.mp hp).1

/-- As a set, `convexHullVertices P` coincides with the extreme points of
`convexHull ℝ (P : Set E)`. -/
theorem coe_convexHullVertices_eq_extremePoints (P : Finset E) :
    (convexHullVertices P : Set E) = Set.extremePoints ℝ (convexHull ℝ (P : Set E)) := by
  ext p
  simp only [Finset.mem_coe, mem_convexHullVertices_iff, and_iff_right_iff_imp]
  exact fun hp ↦ extremePoints_convexHull_subset hp

/-- The convex hull vertices of the empty point cloud form the empty finset. -/
@[simp]
theorem convexHullVertices_empty : convexHullVertices (∅ : Finset E) = ∅ := by
  ext p
  simp [mem_convexHullVertices_iff]

/-- The unique convex hull vertex of a singleton `{p}` is `p`. -/
@[simp]
theorem convexHullVertices_singleton (p : E) :
    convexHullVertices ({p} : Finset E) = {p} := by
  ext q
  simp [mem_convexHullVertices_iff, convexHull_singleton]

/-- The interior cloud $P \setminus P_{\mathrm{CH}}$ of points not among the convex hull vertices.
-/
noncomputable def interiorCloud (P : Finset E) : Finset E := by
  classical
  exact P \ convexHullVertices P

/-- Definitional unfolding of `interiorCloud`. -/
lemma interiorCloud_def (P : Finset E) :
    interiorCloud P = by
      classical
      exact P \ convexHullVertices P :=
  by rfl

/-- Membership characterization for `interiorCloud`. -/
@[grind =]
lemma mem_interiorCloud_iff {P : Finset E} {p : E} :
    p ∈ interiorCloud P ↔ p ∈ P ∧ p ∉ convexHullVertices P := by
  classical
  rw [interiorCloud_def, Finset.mem_sdiff]

/-- Every point of the interior cloud belongs to $P$. -/
lemma interiorCloud_subset (P : Finset E) : interiorCloud P ⊆ P := by
  intro p hp
  exact (mem_interiorCloud_iff.mp hp).1

/-- The interior cloud and the convex hull vertices are disjoint. -/
lemma disjoint_interiorCloud_convexHullVertices (P : Finset E) :
    Disjoint (interiorCloud P) (convexHullVertices P) := by
  rw [Finset.disjoint_left]
  intro p hp
  exact (mem_interiorCloud_iff.mp hp).2

/-- The cardinalities of `interiorCloud P` and `convexHullVertices P` sum to `P.card`. -/
theorem card_interiorCloud_add_card_convexHullVertices (P : Finset E) :
    (interiorCloud P).card + (convexHullVertices P).card = P.card := by
  classical
  rw [interiorCloud_def]
  exact Finset.card_sdiff_add_card_eq_card (convexHullVertices_subset P)

/-- Every point of `interiorCloud P` lies in the convex hull of $P$. -/
theorem interiorCloud_subset_convexHull (P : Finset E) :
    (interiorCloud P : Set E) ⊆ convexHull ℝ (P : Set E) :=
  (Finset.coe_subset.mpr (interiorCloud_subset P)).trans (subset_convexHull ℝ (P : Set E))

end ConvexHullVertices

section FiniteDimensionalHull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, the convex hull of `convexHullVertices P` equals
the convex hull of $P$. -/
theorem convexHull_convexHullVertices (P : Finset E) :
    convexHull ℝ (convexHullVertices P : Set E) = convexHull ℝ (P : Set E) := by
  rw [coe_convexHullVertices_eq_extremePoints]
  exact (P.finite_toSet.isCompact_convexHull ℝ).convexHull_extremePoints
    (convex_convexHull ℝ (P : Set E))

/-- The set of convex hull vertices of $P$ is nonempty if and only if $P$ is nonempty. -/
@[simp]
theorem convexHullVertices_nonempty_iff {P : Finset E} :
    (convexHullVertices P).Nonempty ↔ P.Nonempty := by
  refine ⟨fun h ↦ h.mono (convexHullVertices_subset P), fun h ↦ ?_⟩
  by_contra h_empty
  rw [Finset.not_nonempty_iff_eq_empty] at h_empty
  have hcov := convexHull_convexHullVertices P
  rw [h_empty, Finset.coe_empty, convexHull_empty] at hcov
  obtain ⟨p, hp⟩ := h
  have hp_hull : p ∈ convexHull ℝ (P : Set E) := subset_convexHull ℝ (P : Set E) hp
  rw [← hcov] at hp_hull
  exact hp_hull

/-- Every point of `interiorCloud P` lies in the convex hull of `convexHullVertices P`. -/
theorem interiorCloud_subset_convexHullVertices (P : Finset E) :
    (interiorCloud P : Set E) ⊆ convexHull ℝ (convexHullVertices P : Set E) := by
  rw [convexHull_convexHullVertices]
  exact interiorCloud_subset_convexHull P

end FiniteDimensionalHull

/-! ### 2. Line Segments and Point-to-Segment Distance -/

section SegDist

variable {E : Type*} [NormedAddCommGroup E] [Module ℝ E]

/-- Euclidean point-to-segment distance $d([u, v], p) = \inf_{x \in [u, v]} d(p, x)$. -/
noncomputable def segDist (u v p : E) : ℝ :=
  Metric.infDist p (segment ℝ u v)

/-- Definitional unfolding of `segDist`. -/
lemma segDist_def (u v p : E) : segDist u v p = Metric.infDist p (segment ℝ u v) :=
  by rfl

/-- Point-to-segment distance is nonnegative. -/
lemma segDist_nonneg (u v p : E) : 0 ≤ segDist u v p :=
  Metric.infDist_nonneg

/-- Point-to-segment distance is symmetric in the segment endpoints. -/
lemma segDist_symm (u v p : E) : segDist u v p = segDist v u p := by
  rw [segDist_def, segDist_def, segment_symm]

/-- Distance to a degenerate segment `[u, u]` equals `dist p u`. -/
@[simp]
lemma segDist_self (u p : E) : segDist u u p = dist p u := by
  simp [segDist_def]

/-- The point-to-segment distance is bounded above by the distance to any point on the segment. -/
lemma segDist_le_dist_of_mem {u v p x : E} (hx : x ∈ segment ℝ u v) :
    segDist u v p ≤ dist p x :=
  Metric.infDist_le_dist_of_mem hx

/-- The point-to-segment distance is bounded above by the distances to the two endpoints. -/
lemma segDist_le_min_endpoints (u v p : E) :
    segDist u v p ≤ min (dist p u) (dist p v) :=
  le_min (segDist_le_dist_of_mem (left_mem_segment ℝ u v))
    (segDist_le_dist_of_mem (right_mem_segment ℝ u v))

/-- Point-to-segment distance is $1$-Lipschitz in the query point. -/
lemma lipschitzWith_segDist (u v : E) : LipschitzWith 1 (segDist u v) :=
  Metric.lipschitz_infDist_pt (segment ℝ u v)

/-- Point-to-segment distance is continuous in the query point. -/
@[continuity, fun_prop]
lemma continuous_segDist (u v : E) : Continuous (segDist u v) :=
  (lipschitzWith_segDist u v).continuous

end SegDist

section SegDistZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isCompact_segment (u v : E) : IsCompact (segment ℝ u v) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

/-- A point has distance zero to a segment `[u, v]` if and only if it belongs to `[u, v]`. -/
@[simp]
theorem segDist_eq_zero_iff (u v p : E) : segDist u v p = 0 ↔ p ∈ segment ℝ u v := by
  rw [segDist_def]
  exact ((isCompact_segment u v).isClosed.mem_iff_infDist_zero
    ⟨u, left_mem_segment ℝ u v⟩).symm

end SegDistZero

section SegProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Clamped affine parameter $t \in [0, 1]$ for the orthogonal projection of $p$ onto $[u, v]$,
returning $0$ when $u = v$. -/
noncomputable def segProjParam (u v p : E) : ℝ := by
  classical
  exact if u = v then 0 else max 0 (min 1 (inner ℝ (p - u) (v - u) / ‖v - u‖ ^ 2))

/-- Definitional unfolding of `segProjParam`. -/
lemma segProjParam_def (u v p : E) :
    segProjParam u v p = by
      classical
      exact if u = v then 0 else max 0 (min 1 (inner ℝ (p - u) (v - u) / ‖v - u‖ ^ 2)) :=
  by rfl

/-- At a degenerate segment `[u, u]`, the projection parameter is `0`. -/
@[simp]
lemma segProjParam_self (u p : E) : segProjParam u u p = 0 := by
  classical
  simp [segProjParam_def]

/-- The projection parameter always lies in `[0, 1]`. -/
lemma segProjParam_mem_Icc (u v p : E) : segProjParam u v p ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [segProjParam_def]
  split_ifs with huv
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The unique nearest point on `[u, v]` to $p$, given by `AffineMap.lineMap u v` at
`segProjParam u v p`. -/
noncomputable def segProj (u v p : E) : E :=
  AffineMap.lineMap u v (segProjParam u v p)

/-- Definitional unfolding of `segProj`. -/
lemma segProj_def (u v p : E) : segProj u v p = AffineMap.lineMap u v (segProjParam u v p) :=
  by rfl

/-- Projection onto a degenerate segment `[u, u]` returns `u`. -/
@[simp]
lemma segProj_self (u p : E) : segProj u u p = u := by
  simp [segProj_def]

/-- The projected point `segProj u v p` lies in `segment ℝ u v`. -/
lemma segProj_mem_segment (u v p : E) : segProj u v p ∈ segment ℝ u v :=
  lineMap_mem_segment ℝ u v (segProjParam_mem_Icc u v p)

private lemma norm_sub_sq_proj_decomp (p q x : E) :
    ‖p - x‖ ^ 2 = ‖p - q‖ ^ 2 - 2 * inner ℝ (p - q) (x - q) + ‖x - q‖ ^ 2 := by
  have hsub : p - x = (p - q) - (x - q) := by abel
  rw [hsub, norm_sub_sq_real]

/-- Variational inequality characterizing `segProj u v p`: for every $x \in [u, v]$,
$\langle p - q, x - q \rangle \le 0$ where $q = \mathrm{segProj}(u, v, p)$. -/
theorem inner_sub_segProj_le_zero (u v p : E) :
    ∀ x ∈ segment ℝ u v, inner ℝ (p - segProj u v p) (x - segProj u v p) ≤ 0 := by
  intro x hx
  rcases (segment_eq_image_lineMap ℝ u v ▸ hx) with ⟨s, hs, rfl⟩
  by_cases huv : u = v
  · subst huv
    simp [AffineMap.lineMap_same]
  · set t : ℝ := segProjParam u v p
    set d : ℝ := ‖v - u‖ ^ 2
    set t₀ : ℝ := inner ℝ (p - u) (v - u) / d
    have hd_pos : 0 < d := by positivity [sub_ne_zero.mpr (Ne.symm huv)]
    have hq_diff : AffineMap.lineMap u v s - segProj u v p = (s - t) • (v - u) := by
      rw [segProj_def, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
      simp [t, sub_smul]
    have hp_diff : p - segProj u v p = (p - u) - t • (v - u) := by
      rw [segProj_def, AffineMap.lineMap_apply_module']
      abel
    have hinner_d : inner ℝ (v - u) (v - u) = d := real_inner_self_eq_norm_sq (v - u)
    have ht₀_mul : inner ℝ (p - u) (v - u) = t₀ * d := by
      simp [t₀, div_mul_cancel₀ _ hd_pos.ne']
    have hinner_eq : inner ℝ (p - segProj u v p) (AffineMap.lineMap u v s - segProj u v p) =
        (s - t) * (t₀ - t) * d := by
      rw [hp_diff, hq_diff, inner_smul_right, inner_sub_left, inner_smul_left, hinner_d, ht₀_mul]
      simp only [conj_trivial]
      ring
    rw [hinner_eq]
    have ht_eq : t = max 0 (min 1 t₀) := by
      classical
      simp [t, t₀, d, segProjParam_def, huv]
    have hst_nonpos : (s - t) * (t₀ - t) ≤ 0 := by
      rw [ht_eq]
      rcases le_total t₀ 0 with ht₀ | ht₀
      · have hmin : min 1 t₀ = t₀ := min_eq_right (ht₀.trans zero_le_one)
        have hmax : max 0 (min 1 t₀) = 0 := by rw [hmin]; exact max_eq_left ht₀
        rw [hmax]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.1]) (by linarith)
      · rcases le_total t₀ 1 with ht₁ | ht₁
        · have hmin : min 1 t₀ = t₀ := min_eq_right ht₁
          have hmax : max 0 (min 1 t₀) = t₀ := by rw [hmin]; exact max_eq_right ht₀
          rw [hmax]
          simp
        · have hmin : min 1 t₀ = 1 := min_eq_left ht₁
          have hmax : max 0 (min 1 t₀) = 1 := by rw [hmin]; exact max_eq_right zero_le_one
          rw [hmax]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg hst_nonpos hd_pos.le

/-- `segProj u v p` minimizes the distance from $p$ over the segment `[u, v]`. -/
theorem dist_segProj_le (u v p : E) :
    ∀ x ∈ segment ℝ u v, dist p (segProj u v p) ≤ dist p x := by
  intro x hx
  have hinner : inner ℝ (p - segProj u v p) (x - segProj u v p) ≤ 0 :=
    inner_sub_segProj_le_zero u v p x hx
  have hdecomp := norm_sub_sq_proj_decomp p (segProj u v p) x
  have hsq : ‖p - segProj u v p‖ ^ 2 ≤ ‖p - x‖ ^ 2 := by
    have hnorm_sq : 0 ≤ ‖x - segProj u v p‖ ^ 2 := sq_nonneg _
    linarith
  rw [dist_eq_norm, dist_eq_norm]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- The point-to-segment distance `segDist u v p` equals the distance from $p$ to `segProj u v p`.
-/
theorem segDist_eq_dist_segProj (u v p : E) :
    segDist u v p = dist p (segProj u v p) := by
  refine le_antisymm ?_ ?_
  · exact segDist_le_dist_of_mem (segProj_mem_segment u v p)
  · rw [segDist_def]
    exact (Metric.le_infDist ⟨u, left_mem_segment ℝ u v⟩).mpr
      (fun x hx ↦ dist_segProj_le u v p x hx)

/-- Uniqueness of the nearest point on `[u, v]` to $p$. -/
theorem eq_segProj_of_dist_eq_segDist {u v p x : E} (hx : x ∈ segment ℝ u v)
    (hdist : dist p x = segDist u v p) : x = segProj u v p := by
  have hinner : inner ℝ (p - segProj u v p) (x - segProj u v p) ≤ 0 :=
    inner_sub_segProj_le_zero u v p x hx
  have hdecomp := norm_sub_sq_proj_decomp p (segProj u v p) x
  have hnorm_eq : ‖p - x‖ = ‖p - segProj u v p‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, hdist, segDist_eq_dist_segProj]
  have hsq_zero : ‖x - segProj u v p‖ ^ 2 ≤ 0 := by
    rw [hnorm_eq] at hdecomp
    linarith
  have hnorm_zero : ‖x - segProj u v p‖ = 0 := by
    nlinarith [norm_nonneg (x - segProj u v p)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

end SegProj

/-! ### 3. Minimal Distance Scoring and Optimal Hull Segment Selection -/

section MDSScore

variable {E : Type*} [NormedAddCommGroup E] [Module ℝ E]

/-- Minimal Distance Score (MDS) of the segment `[u, v]` with respect to the nonempty interior
cloud $P \setminus P_{\mathrm{CH}}$:
$\mathrm{MDS}([u, v]) = \frac{1}{|P \setminus P_{\mathrm{CH}}|} \sum_{p \in P \setminus
P_{\mathrm{CH}}} d([u, v], p)$. -/
noncomputable def mdsScore (P : Finset E) (hInt : (interiorCloud P).Nonempty) (u v : E) : ℝ :=
  ((interiorCloud P).sum (fun p ↦ segDist u v p)) /
    ((⟨(interiorCloud P).card, hInt.card_pos⟩ : {n : ℕ // 0 < n}).val : ℝ)

/-- Definitional unfolding of `mdsScore`. -/
lemma mdsScore_def (P : Finset E) (hInt : (interiorCloud P).Nonempty) (u v : E) :
    mdsScore P hInt u v =
      ((interiorCloud P).sum (fun p ↦ segDist u v p)) / ((interiorCloud P).card : ℝ) :=
  by rfl

/-- Sum-factorization formula for `mdsScore` matching
$|P \setminus P_{\mathrm{CH}}|^{-1} \sum_{p \in P \setminus P_{\mathrm{CH}}} d([u, v], p)$. -/
lemma mdsScore_eq_sum (P : Finset E) (hInt : (interiorCloud P).Nonempty) (u v : E) :
    mdsScore P hInt u v =
      ((interiorCloud P).card : ℝ)⁻¹ * ∑ p ∈ interiorCloud P, segDist u v p := by
  rw [mdsScore_def, div_eq_inv_mul]

/-- The Minimal Distance Score is nonnegative. -/
lemma mdsScore_nonneg (P : Finset E) (hInt : (interiorCloud P).Nonempty) (u v : E) :
    0 ≤ mdsScore P hInt u v := by
  rw [mdsScore_def]
  exact div_nonneg (Finset.sum_nonneg fun p _ ↦ segDist_nonneg u v p) (Nat.cast_nonneg _)

/-- The Minimal Distance Score is symmetric in the segment endpoints `u` and `v`. -/
lemma mdsScore_symm (P : Finset E) (hInt : (interiorCloud P).Nonempty) (u v : E) :
    mdsScore P hInt u v = mdsScore P hInt v u := by
  simp only [mdsScore_def, segDist_symm]

/-- For any point $c \in [u, v]$, `mdsScore P hInt u v` is bounded above by the average distance
from $c$ to the points of the interior cloud. -/
theorem mdsScore_le_avg_dist_of_mem (P : Finset E) (hInt : (interiorCloud P).Nonempty)
    (u v : E) : ∀ c ∈ segment ℝ u v,
      mdsScore P hInt u v ≤
        ((interiorCloud P).sum (fun p ↦ dist p c)) / ((interiorCloud P).card : ℝ) := by
  intro c hc
  rw [mdsScore_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun p _ ↦ segDist_le_dist_of_mem hc) (Nat.cast_nonneg _)

end MDSScore

section MDSScoreZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Minimal Distance Score of `[u, v]` vanishes if and only if every point of the interior
cloud lies on `[u, v]`. -/
theorem mdsScore_eq_zero_iff (P : Finset E) (hInt : (interiorCloud P).Nonempty) (u v : E) :
    mdsScore P hInt u v = 0 ↔ ∀ p ∈ interiorCloud P, p ∈ segment ℝ u v := by
  have hcard_pos : (0 : ℝ) < (interiorCloud P).card := Nat.cast_pos.mpr hInt.card_pos
  rw [mdsScore_def, div_eq_zero_iff]
  simp only [hcard_pos.ne', or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ segDist_nonneg u v p)]
  simp only [segDist_eq_zero_iff]

end MDSScoreZero

section BestHullSegment

variable {E : Type*} [NormedAddCommGroup E] [Module ℝ E]

/-- Predicate asserting that `(u, v)` is an optimal segment $L^{\mathrm{best}}_{ij}$ between
distinct convex hull vertices minimizing `mdsScore`. -/
def IsBestHullSegment (P : Finset E) (hInt : (interiorCloud P).Nonempty) (u v : E) : Prop :=
  u ∈ convexHullVertices P ∧ v ∈ convexHullVertices P ∧ u ≠ v ∧
    ∀ u' ∈ convexHullVertices P, ∀ v' ∈ convexHullVertices P, u' ≠ v' →
      mdsScore P hInt u v ≤ mdsScore P hInt u' v'

/-- Definitional unfolding of `IsBestHullSegment`. -/
lemma isBestHullSegment_def (P : Finset E) (hInt : (interiorCloud P).Nonempty) (u v : E) :
    IsBestHullSegment P hInt u v =
      (u ∈ convexHullVertices P ∧ v ∈ convexHullVertices P ∧ u ≠ v ∧
        ∀ u' ∈ convexHullVertices P, ∀ v' ∈ convexHullVertices P, u' ≠ v' →
          mdsScore P hInt u v ≤ mdsScore P hInt u' v') :=
  by rfl

/-- Equivalence characterization of `IsBestHullSegment`. -/
@[grind =]
lemma isBestHullSegment_iff (P : Finset E) (hInt : (interiorCloud P).Nonempty) (u v : E) :
    IsBestHullSegment P hInt u v ↔
      u ∈ convexHullVertices P ∧ v ∈ convexHullVertices P ∧ u ≠ v ∧
        ∀ u' ∈ convexHullVertices P, ∀ v' ∈ convexHullVertices P, u' ≠ v' →
          mdsScore P hInt u v ≤ mdsScore P hInt u' v' :=
  Iff.rfl

/-- Symmetry of optimal hull segment selection in the endpoints `u` and `v`. -/
theorem IsBestHullSegment.symm {P : Finset E} {hInt : (interiorCloud P).Nonempty} {u v : E}
    (h : IsBestHullSegment P hInt u v) : IsBestHullSegment P hInt v u := by
  rcases (isBestHullSegment_iff P hInt u v).mp h with ⟨hu, hv, huv, hmin⟩
  refine (isBestHullSegment_iff P hInt v u).mpr ⟨hv, hu, huv.symm, fun u' hu' v' hv' huv' ↦ ?_⟩
  rw [mdsScore_symm]
  exact hmin u' hu' v' hv' huv'

/-- Whenever the interior cloud is nonempty and at least two convex hull vertices exist, an
optimal hull segment minimizing `mdsScore` exists. -/
theorem exists_isBestHullSegment (P : Finset E) (hInt : (interiorCloud P).Nonempty)
    (hcard : 2 ≤ (convexHullVertices P).card) :
    ∃ u v, IsBestHullSegment P hInt u v := by
  classical
  let V := convexHullVertices P
  let pairs : Finset (E × E) := (V ×ˢ V).filter (fun e ↦ e.1 ≠ e.2)
  have h1 : 1 < V.card := lt_of_lt_of_le (by decide) hcard
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
  have hpairs_ne : pairs.Nonempty :=
    ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩⟩
  let scores := pairs.image (fun e ↦ mdsScore P hInt e.1 e.2)
  obtain ⟨e, he_mem, he_val⟩ := Finset.mem_image.mp (Finset.min'_mem scores (hpairs_ne.image _))
  obtain ⟨he_prod, hne⟩ := Finset.mem_filter.mp he_mem
  obtain ⟨he1, he2⟩ := Finset.mem_product.mp he_prod
  refine ⟨e.1, e.2, (isBestHullSegment_iff P hInt e.1 e.2).mpr ⟨he1, he2, hne, ?_⟩⟩
  intro u' hu' v' hv' huv'
  have he'_mem : (u', v') ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu', hv'⟩, huv'⟩
  rw [he_val]
  exact Finset.min'_le scores _ (Finset.mem_image_of_mem _ he'_mem)

end BestHullSegment

section BestHullSegmentFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, a nonempty interior cloud forces at least two
distinct convex hull vertices. -/
theorem two_le_card_convexHullVertices_of_interiorCloud_nonempty
    (P : Finset E) (hInt : (interiorCloud P).Nonempty) :
    2 ≤ (convexHullVertices P).card := by
  obtain ⟨p, hp⟩ := hInt
  obtain ⟨hpP, hpNot⟩ := mem_interiorCloud_iff.mp hp
  have hv_ne : (convexHullVertices P).Nonempty := convexHullVertices_nonempty_iff.mpr ⟨p, hpP⟩
  by_contra hlt
  have hle : (convexHullVertices P).card ≤ 1 := by omega
  have hcard1 : (convexHullVertices P).card = 1 := Nat.le_antisymm hle hv_ne.card_pos
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
  have hp_hull : p ∈ convexHull ℝ (convexHullVertices P : Set E) :=
    interiorCloud_subset_convexHullVertices P hp
  rw [hv, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hp_hull
  apply hpNot
  rw [hp_hull, hv]
  exact Finset.mem_singleton_self v

/-- In a finite-dimensional real normed space, nonemptiness of the interior cloud guarantees the
existence of an optimal hull segment minimizing `mdsScore`. -/
theorem exists_isBestHullSegment_of_interiorCloud_nonempty
    (P : Finset E) (hInt : (interiorCloud P).Nonempty) :
    ∃ u v, IsBestHullSegment P hInt u v :=
  exists_isBestHullSegment P hInt
    (two_le_card_convexHullVertices_of_interiorCloud_nonempty P hInt)

end BestHullSegmentFiniteDimensional

end LargestEmptySphere

end Papers.arxiv_2401_07593
