module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_21034.OrthogonalL1

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Geometry.Polygon.Simple
import TauCeti.Topology.FilledHull

/-!
# Local Edge and Vertex Geometry of Simple Orthogonal Polygons

This module establishes the local boundary geometry of simple orthogonal polygons:
two-half-disk edge-side dichotomies, vertex quadrant classification (convex 90-degree vs.
reflex 270-degree corners), and path-connectedness of crosscut half-domains.

## Main results
* `polygon_edge_endpoints_ne`: consecutive vertices of a simple polygon are distinct.
* `orthogonal_vertex_incident_dirs`: each vertex meets one horizontal and one vertical edge.
* `connected_subset_interior_or_disjoint`: connected sets avoiding the boundary lie in the
  interior or outside the polygon.
* `horizontal_edge_side_dichotomy`, `vertical_edge_side_dichotomy`: local half-disk interior vs.
  exterior split along any open edge point.
* `orthogonal_vertex_quadrant_classification`: local quadrant classification at every vertex.
* `isPathConnected_crosscut_side`: each open side of a Jordan crosscut is path-connected.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped ENNReal unitInterval

public section

/-! ### Part 1: Local Edge and Vertex Quadrant Geometry of Simple Orthogonal Polygons -/

/-- Every line segment in `ℂ` is compact. -/
theorem isCompact_segment_complex (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

/-- Every line segment in `ℂ` is closed. -/
theorem isClosed_segment_complex (a b : ℂ) : IsClosed (segment ℝ a b) :=
  (isCompact_segment_complex a b).isClosed

/-- Every edge of a simple polygon has distinct endpoints. -/
theorem polygon_edge_endpoints_ne (P : SimplePolygon ℝ ℂ)
    (i : Fin P.numVertices) :
    P.toPolygon i ≠ P.toPolygon (finRotate P.numVertices i) :=
  P.isSimple.hasNondegenerateEdges i

/-- Every vertex of a simple orthogonal polygon has distinct incident edges: one horizontal and
one vertical. -/
theorem orthogonal_vertex_incident_dirs {P : SimplePolygon ℝ ℂ}
    (hP : IsOrthogonalPolygon P) (k : Fin P.numVertices) :
    let iprev := (finRotate P.numVertices).symm k
    let u := P.toPolygon iprev
    let v := P.toPolygon k
    let w := P.toPolygon (finRotate P.numVertices k)
    ((u.re = v.re ∧ u.im ≠ v.im) ∧ (v.im = w.im ∧ v.re ≠ w.re)) ∨
    ((u.im = v.im ∧ u.re ≠ v.re) ∧ (v.re = w.re ∧ v.im ≠ w.im)) := by
  intro iprev u v w
  have hrot : finRotate P.numVertices iprev = k := (finRotate P.numVertices).apply_symm_apply k
  have hne1 : u ≠ v := by simpa [u, v, hrot] using polygon_edge_endpoints_ne P iprev
  have hne2 : v ≠ w := polygon_edge_endpoints_ne P k
  have hstep := (isOrthogonalPolygon_iff.mp hP).2 iprev
  simp only [hrot] at hstep
  rcases hstep with ⟨hre, him⟩ | ⟨him, hre⟩
  · left
    refine ⟨⟨hre, fun h ↦ hne1 (Complex.ext hre h)⟩, ⟨him, fun h ↦ hne2 (Complex.ext h him)⟩⟩
  · right
    refine ⟨⟨him, fun h ↦ hne1 (Complex.ext h him)⟩, ⟨hre, fun h ↦ hne2 (Complex.ext hre h)⟩⟩

/-- Any connected set disjoint from `polygonBoundary P` is either contained in `polygonInterior P`
or disjoint from `polygonRegion P`. -/
theorem connected_subset_interior_or_disjoint {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    {S : Set ℂ} (hSconn : IsConnected S) (hSdisj : Disjoint S (polygonBoundary P)) :
    S ⊆ polygonInterior P ∨ Disjoint S (polygonRegion P) := by
  have hsub : S ⊆ polygonInterior P ∪ (polygonRegion P)ᶜ := by
    intro z hz
    by_cases hzP : z ∈ polygonRegion P
    · left; rw [polygonInterior_eq_sdiff]
      exact ⟨hzP, fun hbd ↦ Set.disjoint_left.mp hSdisj hz hbd⟩
    · exact Or.inr hzP
  by_contra hnot
  push Not at hnot
  rw [Set.not_subset, Set.not_disjoint_iff] at hnot
  obtain ⟨⟨a, haS, haNotInt⟩, ⟨b, hbS, hbP⟩⟩ := hnot
  have haNotP : a ∈ (polygonRegion P)ᶜ := fun haP ↦ haNotInt (by
    rw [polygonInterior_eq_sdiff]; exact ⟨haP, fun hbd ↦ Set.disjoint_left.mp hSdisj haS hbd⟩)
  have hbInt : b ∈ polygonInterior P := by
    rw [polygonInterior_eq_sdiff]; exact ⟨hbP, fun hbd ↦ Set.disjoint_left.mp hSdisj hbS hbd⟩
  obtain ⟨z, _, hz1, hz2⟩ := hSconn.isPreconnected (polygonInterior P) (polygonRegion P)ᶜ
    (isOpen_polygonInterior P) (isClosed_polygonRegion P).isOpen_compl hsub
    ⟨b, hbS, hbInt⟩ ⟨a, haS, haNotP⟩
  exact hz2 (polygonInterior_subset_polygonRegion P hz1)

/-- Open-ball isolation of an open edge point: for `z ∈ openSegment ℝ (P i) (P (i+1))`, there
exists `r > 0` such that `ball z r` intersects `polygonBoundary P` only inside edge `i`. -/
private lemma exists_ball_inter_boundary_eq_edge {P : SimplePolygon ℝ ℂ}
    (i : Fin P.numVertices) {z : ℂ}
    (hz : z ∈ openSegment ℝ (P.toPolygon i) (P.toPolygon (finRotate P.numVertices i))) :
    ∃ r > 0, ball z r ∩ polygonBoundary P ⊆
      segment ℝ (P.toPolygon i) (P.toPolygon (finRotate P.numVertices i)) := by
  let K : Set ℂ := ⋃ (j : Fin P.numVertices) (_ : j ≠ i),
    segment ℝ (P.toPolygon j) (P.toPolygon (finRotate P.numVertices j))
  have hKclosed : IsClosed K :=
    isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_segment_complex _ _
  have hz_notK : z ∉ K := by
    intro hzK
    simp only [K, mem_iUnion] at hzK
    obtain ⟨j, hji, hzj⟩ := hzK
    have hz_i : z ∈ P.toPolygon.edgeSet ℝ i := by
      rw [Polygon.edgeSet, affineSegment_eq_segment]; exact openSegment_subset_segment ℝ _ _ hz
    have hz_j : z ∈ P.toPolygon.edgeSet ℝ j := by
      rw [Polygon.edgeSet, affineSegment_eq_segment]; exact hzj
    -- If `j` shares an endpoint `v` with `i`, `z = v`, impossible since `z ∈ openSegment` and `u ≠
    -- v`.
    have hne_i := polygon_edge_endpoints_ne P i
    have hz_ne_a : z ≠ P.toPolygon i := by
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      intro heq
      have : b • (P.toPolygon (finRotate P.numVertices i) - P.toPolygon i) = 0 := by
        have h1 : a • P.toPolygon i + b • P.toPolygon (finRotate P.numVertices i) - P.toPolygon i =
          0 :=
          sub_eq_zero.mpr heq
        have h2 : a = 1 - b := by linarith
        rw [h2] at h1
        convert h1 using 1
        simp only [Complex.real_smul]; push_cast; ring
      rcases smul_eq_zero.mp this with h0 | h0
      · exact hb.ne' h0
      · exact hne_i (sub_eq_zero.mp h0).symm
    have hz_ne_b : z ≠ P.toPolygon (finRotate P.numVertices i) := by
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      intro heq
      have : a • (P.toPolygon i - P.toPolygon (finRotate P.numVertices i)) = 0 := by
        have h1 : a • P.toPolygon i + b • P.toPolygon (finRotate P.numVertices i) -
            P.toPolygon (finRotate P.numVertices i) = 0 := sub_eq_zero.mpr heq
        have h2 : b = 1 - a := by linarith
        rw [h2] at h1
        convert h1 using 1
        simp only [Complex.real_smul]; push_cast; ring
      rcases smul_eq_zero.mp this with h0 | h0
      · exact ha.ne' h0
      · exact hne_i (sub_eq_zero.mp h0)
    rcases P.isSimple.eq_vertex_of_mem_edgeSet hji.symm hz_i hz_j with ⟨rfl, hzb⟩ | ⟨_, hza⟩
    · exact hz_ne_b hzb
    · exact hz_ne_a hza
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hKclosed.isOpen_compl.mem_nhds hz_notK)
  refine ⟨r, hr, fun w ⟨hwball, hwbd⟩ ↦ ?_⟩
  obtain ⟨j, hwj⟩ := mem_polygonBoundary_iff_exists_edge.mp hwbd
  by_cases hji : j = i
  · exact hji ▸ hwj
  · exact False.elim (hball hwball (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hji, hwj⟩⟩))

/-- Open-ball isolation of a vertex `P k`: there exists `r > 0` such that `ball (P k) r` only
meets the two incident edges `iprev = finRotate⁻¹ k` and `k`. -/
private lemma exists_ball_inter_boundary_eq_vertex {P : SimplePolygon ℝ ℂ}
    (k : Fin P.numVertices) :
    let iprev := (finRotate P.numVertices).symm k
    ∃ r > 0, ball (P.toPolygon k) r ∩ polygonBoundary P ⊆
      segment ℝ (P.toPolygon iprev) (P.toPolygon k) ∪
      segment ℝ (P.toPolygon k) (P.toPolygon (finRotate P.numVertices k)) := by
  intro iprev
  let K : Set ℂ := ⋃ (j : Fin P.numVertices) (_ : j ≠ iprev ∧ j ≠ k),
    segment ℝ (P.toPolygon j) (P.toPolygon (finRotate P.numVertices j))
  have hKclosed : IsClosed K :=
    isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_segment_complex _ _
  have hk_notK : P.toPolygon k ∉ K := by
    intro hkK
    simp only [K, mem_iUnion] at hkK
    obtain ⟨j, ⟨hj1, hj2⟩, hkj⟩ := hkK
    have hkj' : k ≠ finRotate P.numVertices j := fun h ↦
      hj1 (((finRotate P.numVertices).symm_apply_eq.mpr h).symm)
    exact P.isSimple.apply_notMem_edgeSet hj2.symm hkj' (by
      rwa [Polygon.edgeSet, affineSegment_eq_segment])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hKclosed.isOpen_compl.mem_nhds hk_notK)
  refine ⟨r, hr, fun w ⟨hwball, hwbd⟩ ↦ ?_⟩
  obtain ⟨j, hwj⟩ := mem_polygonBoundary_iff_exists_edge.mp hwbd
  by_cases hj1 : j = iprev
  · left; rw [hj1, (finRotate P.numVertices).apply_symm_apply] at hwj; exact hwj
  · by_cases hj2 : j = k
    · right; exact hj2 ▸ hwj
    · exact False.elim (hball hwball (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨⟨hj1, hj2⟩, hwj⟩⟩))

/-- **Two-Half-Disk Edge Side Lemma**: around any open point `z` of a horizontal edge `i`
(`u.im = v.im`), there exists `r > 0` such that one open half-disk of `ball z r` (`im > u.im` or
`im < u.im`) lies in `polygonInterior P` and the other is disjoint from `polygonRegion P`. -/
theorem horizontal_edge_side_dichotomy {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (i : Fin P.numVertices) (him : (P.toPolygon i).im =
      (P.toPolygon (finRotate P.numVertices i)).im)
    {z : ℂ} (hz : z ∈ openSegment ℝ (P.toPolygon i) (P.toPolygon (finRotate P.numVertices i))) :
    ∃ r > 0,
      (({ w ∈ ball z r | z.im < w.im } ⊆ polygonInterior P ∧
        Disjoint { w ∈ ball z r | w.im < z.im } (polygonRegion P)) ∨
       ({ w ∈ ball z r | w.im < z.im } ⊆ polygonInterior P ∧
        Disjoint { w ∈ ball z r | z.im < w.im } (polygonRegion P))) := by
  have hzim : z.im = (P.toPolygon i).im := by
    rcases hz with ⟨a, b, _, _, hab, rfl⟩
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, ← him]
    linear_combination (P.toPolygon i).im * hab
  obtain ⟨r, hr, hball⟩ := exists_ball_inter_boundary_eq_edge i hz
  have hed_im : ∀ w ∈ segment ℝ (P.toPolygon i) (P.toPolygon (finRotate P.numVertices i)),
      w.im = z.im := by
    rintro w ⟨a, b, _, _, hab, rfl⟩
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, ← him, hzim]
    linear_combination (P.toPolygon i).im * hab
  let Hpos : Set ℂ := { w ∈ ball z r | z.im < w.im }
  let Hneg : Set ℂ := { w ∈ ball z r | w.im < z.im }
  have hHpos_conn : IsConnected Hpos := by
    have heq : Hpos = ball z r ∩ { w : ℂ | z.im < w.im } := rfl
    rw [heq]
    refine Convex.isConnected ((convex_ball z r).inter ?_) ⟨⟨z.re, z.im + r / 2⟩, ?_, ?_⟩
    · intro a ha b hb u v hu hv huv
      simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at ha hb ⊢
      have hv_eq : v = 1 - u := by linarith
      subst hv_eq; rcases eq_or_lt_of_le hu with rfl | hu' <;> nlinarith
    · rw [Metric.mem_ball, dist_eq_norm,
        show (⟨z.re, z.im + r / 2⟩ : ℂ) - z = ((r / 2 : ℝ) : ℂ) * Complex.I by
          apply Complex.ext <;> simp,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · change z.im < z.im + r / 2; linarith
  have hHneg_conn : IsConnected Hneg := by
    have heq : Hneg = ball z r ∩ { w : ℂ | w.im < z.im } := rfl
    rw [heq]
    refine Convex.isConnected ((convex_ball z r).inter ?_) ⟨⟨z.re, z.im - r / 2⟩, ?_, ?_⟩
    · intro a ha b hb u v hu hv huv
      simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at ha hb ⊢
      have hv_eq : v = 1 - u := by linarith
      subst hv_eq; rcases eq_or_lt_of_le hu with rfl | hu' <;> nlinarith
    · rw [Metric.mem_ball, dist_eq_norm,
        show (⟨z.re, z.im - r / 2⟩ : ℂ) - z = ((-(r / 2) : ℝ) : ℂ) * Complex.I by
          apply Complex.ext <;> simp,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · change z.im - r / 2 < z.im; linarith
  have hHpos_disj : Disjoint Hpos (polygonBoundary P) := Set.disjoint_left.mpr fun w hw hbd ↦
    hw.2.ne' (hed_im w (hball ⟨hw.1, hbd⟩))
  have hHneg_disj : Disjoint Hneg (polygonBoundary P) := Set.disjoint_left.mpr fun w hw hbd ↦
    hw.2.ne (hed_im w (hball ⟨hw.1, hbd⟩))
  have hbd_z : z ∈ polygonBoundary P :=
    edge_segment_subset_polygonBoundary P i (openSegment_subset_segment ℝ _ _ hz)
  rcases connected_subset_interior_or_disjoint hHpos_conn hHpos_disj with h1 | h1 <;>
    rcases connected_subset_interior_or_disjoint hHneg_conn hHneg_disj with h2 | h2
  · -- Both open half-disks in `polygonInterior P` would put `z ∈ interior (polygonRegion P)`!
    exfalso
    have hball_sub : ball z r ⊆ polygonRegion P := fun w hw ↦ by
      rcases lt_trichotomy w.im z.im with hlt | heq | hgt
      · exact polygonInterior_subset_polygonRegion P (h2 ⟨hw, hlt⟩)
      · -- `w` lies on the line `im = z.im` inside `ball z r`, limit of `⟨w.re, z.im + 1/n⟩ ∈ Hpos`!
        have hw_cl : w ∈ closure (polygonRegion P) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          have hdist : dist w z < r := Metric.mem_ball.mp hw
          let δ := min (ε / 2) ((r - dist w z) / 2)
          have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
          refine ⟨⟨w.re, z.im +
            δ⟩, polygonInterior_subset_polygonRegion P (h1 ⟨?_, by simp [hδ]⟩), ?_⟩
          · rw [Metric.mem_ball]
            have hstep : dist (⟨w.re, z.im + δ⟩ : ℂ) w = δ := by
              rw [dist_eq_norm, show (⟨w.re, z.im + δ⟩ : ℂ) - w = (δ : ℂ) * Complex.I by
                apply Complex.ext <;> simp [heq], norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
            have hδ2 : δ ≤ (r - dist w z) / 2 := min_le_right _ _
            linarith [dist_triangle (⟨w.re, z.im + δ⟩ : ℂ) w z]
          · rw [dist_comm, dist_eq_norm, show (⟨w.re, z.im + δ⟩ : ℂ) - w = (δ : ℂ) * Complex.I by
              apply Complex.ext <;> simp [heq], norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
            have hδ1 : δ ≤ ε / 2 := min_le_left _ _
            linarith
        rwa [(isClosed_polygonRegion P).closure_eq] at hw_cl
      · exact polygonInterior_subset_polygonRegion P (h1 ⟨hw, hgt⟩)
    have hz_int : z ∈ polygonInterior P := by
      rw [← interior_polygonRegion]
      exact mem_interior.mpr ⟨ball z r, hball_sub, isOpen_ball, Metric.mem_ball_self hr⟩
    exact (polygonInterior_eq_sdiff P ▸ hz_int).2 hbd_z
  · exact ⟨r, hr, Or.inl ⟨h1, h2⟩⟩
  · exact ⟨r, hr, Or.inr ⟨h2, h1⟩⟩
  · -- Neither open half-disk meets `polygonRegion P`, contradicting `z ∈ frontier (polygonInterior
    -- P)`!
    exfalso
    have hfr : z ∈ closure (polygonInterior P) := by
      rw [closure_polygonInterior]; exact polygonBoundary_subset_polygonRegion P hbd_z
    obtain ⟨w, hw_int, hw_ball⟩ := Metric.mem_closure_iff.mp hfr r hr
    rw [dist_comm] at hw_ball
    rcases lt_trichotomy w.im z.im with hlt | heq | hgt
    · exact Set.disjoint_left.mp h2 ⟨Metric.mem_ball.mpr hw_ball, hlt⟩
        (polygonInterior_subset_polygonRegion P hw_int)
    · -- `w ∈ polygonInterior P` is open, so `⟨w.re, w.im + δ⟩ ∈ polygonInterior P ∩ Hpos`!
      obtain ⟨δ, hδ, hwb⟩ := Metric.mem_nhds_iff.mp ((isOpen_polygonInterior P).mem_nhds hw_int)
      let η := min (δ / 2) ((r - dist w z) / 2)
      have hη : 0 < η := lt_min (half_pos hδ) (by linarith)
      have hpt_int : (⟨w.re, w.im + η⟩ : ℂ) ∈ polygonInterior P := by
        apply hwb; rw [Metric.mem_ball, dist_eq_norm,
          show (⟨w.re, w.im + η⟩ : ℂ) - w = (η : ℂ) * Complex.I by apply Complex.ext <;> simp,
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
        linarith [min_le_left (δ / 2) ((r - dist w z) / 2)]
      have hpt_ball : (⟨w.re, w.im + η⟩ : ℂ) ∈ ball z r := by
        rw [Metric.mem_ball]
        have hd : dist (⟨w.re, w.im + η⟩ : ℂ) w = η := by
          rw [dist_eq_norm, show (⟨w.re, w.im + η⟩ : ℂ) - w = (η : ℂ) * Complex.I by
            apply Complex.ext <;> simp, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
        linarith [dist_triangle (⟨w.re, w.im +
          η⟩ : ℂ) w z, min_le_right (δ / 2) ((r - dist w z) / 2)]
      exact Set.disjoint_left.mp h1 ⟨hpt_ball, by change z.im < w.im + η; linarith⟩
        (polygonInterior_subset_polygonRegion P hpt_int)
    · exact Set.disjoint_left.mp h1 ⟨Metric.mem_ball.mpr hw_ball, hgt⟩
        (polygonInterior_subset_polygonRegion P hw_int)

/-- Symmetric two-half-disk lemma for a vertical edge (`u.re = v.re`). -/
theorem vertical_edge_side_dichotomy {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (i : Fin P.numVertices) (hre : (P.toPolygon i).re =
      (P.toPolygon (finRotate P.numVertices i)).re)
    {z : ℂ} (hz : z ∈ openSegment ℝ (P.toPolygon i) (P.toPolygon (finRotate P.numVertices i))) :
    ∃ r > 0,
      (({ w ∈ ball z r | z.re < w.re } ⊆ polygonInterior P ∧
        Disjoint { w ∈ ball z r | w.re < z.re } (polygonRegion P)) ∨
       ({ w ∈ ball z r | w.re < z.re } ⊆ polygonInterior P ∧
        Disjoint { w ∈ ball z r | z.re < w.re } (polygonRegion P))) := by
  have hzre : z.re = (P.toPolygon i).re := by
    rcases hz with ⟨a, b, _, _, hab, rfl⟩
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← hre]
    linear_combination (P.toPolygon i).re * hab
  obtain ⟨r, hr, hball⟩ := exists_ball_inter_boundary_eq_edge i hz
  have hed_re : ∀ w ∈ segment ℝ (P.toPolygon i) (P.toPolygon (finRotate P.numVertices i)),
      w.re = z.re := by
    rintro w ⟨a, b, _, _, hab, rfl⟩
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← hre, hzre]
    linear_combination (P.toPolygon i).re * hab
  let Hpos : Set ℂ := { w ∈ ball z r | z.re < w.re }
  let Hneg : Set ℂ := { w ∈ ball z r | w.re < z.re }
  have hHpos_conn : IsConnected Hpos := by
    have heq : Hpos = ball z r ∩ { w : ℂ | z.re < w.re } := rfl
    rw [heq]
    refine Convex.isConnected ((convex_ball z r).inter ?_) ⟨⟨z.re + r / 2, z.im⟩, ?_, ?_⟩
    · intro a ha b hb u v hu hv huv
      simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ha hb ⊢
      have hv_eq : v = 1 - u := by linarith
      subst hv_eq; rcases eq_or_lt_of_le hu with rfl | hu' <;> nlinarith
    · rw [Metric.mem_ball, dist_eq_norm,
        show (⟨z.re + r / 2, z.im⟩ : ℂ) - z = ((r / 2 : ℝ) : ℂ) by apply Complex.ext <;> simp,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · change z.re < z.re + r / 2; linarith
  have hHneg_conn : IsConnected Hneg := by
    have heq : Hneg = ball z r ∩ { w : ℂ | w.re < z.re } := rfl
    rw [heq]
    refine Convex.isConnected ((convex_ball z r).inter ?_) ⟨⟨z.re - r / 2, z.im⟩, ?_, ?_⟩
    · intro a ha b hb u v hu hv huv
      simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ha hb ⊢
      have hv_eq : v = 1 - u := by linarith
      subst hv_eq; rcases eq_or_lt_of_le hu with rfl | hu' <;> nlinarith
    · rw [Metric.mem_ball, dist_eq_norm,
        show (⟨z.re - r / 2, z.im⟩ : ℂ) - z = ((-(r / 2) : ℝ) : ℂ) by apply Complex.ext <;> simp,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · change z.re - r / 2 < z.re; linarith
  have hHpos_disj : Disjoint Hpos (polygonBoundary P) := Set.disjoint_left.mpr fun w hw hbd ↦
    hw.2.ne' (hed_re w (hball ⟨hw.1, hbd⟩))
  have hHneg_disj : Disjoint Hneg (polygonBoundary P) := Set.disjoint_left.mpr fun w hw hbd ↦
    hw.2.ne (hed_re w (hball ⟨hw.1, hbd⟩))
  have hbd_z : z ∈ polygonBoundary P :=
    edge_segment_subset_polygonBoundary P i (openSegment_subset_segment ℝ _ _ hz)
  rcases connected_subset_interior_or_disjoint hHpos_conn hHpos_disj with h1 | h1 <;>
    rcases connected_subset_interior_or_disjoint hHneg_conn hHneg_disj with h2 | h2
  · exfalso
    have hball_sub : ball z r ⊆ polygonRegion P := fun w hw ↦ by
      rcases lt_trichotomy w.re z.re with hlt | heq | hgt
      · exact polygonInterior_subset_polygonRegion P (h2 ⟨hw, hlt⟩)
      · have hw_cl : w ∈ closure (polygonRegion P) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          have hdist : dist w z < r := Metric.mem_ball.mp hw
          let δ := min (ε / 2) ((r - dist w z) / 2)
          have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
          refine ⟨⟨z.re +
            δ, w.im⟩, polygonInterior_subset_polygonRegion P (h1 ⟨?_, by simp [hδ]⟩), ?_⟩
          · rw [Metric.mem_ball]
            have hstep : dist (⟨z.re + δ, w.im⟩ : ℂ) w = δ := by
              rw [dist_eq_norm, show (⟨z.re + δ, w.im⟩ : ℂ) - w = (δ : ℂ) by
                apply Complex.ext <;> simp [heq], Complex.norm_real, Real.norm_eq_abs,
                  abs_of_pos hδ]
            linarith [dist_triangle (⟨z.re +
              δ, w.im⟩ : ℂ) w z, min_le_right (ε / 2) ((r - dist w z) / 2)]
          · rw [dist_comm, dist_eq_norm, show (⟨z.re + δ, w.im⟩ : ℂ) - w = (δ : ℂ) by
              apply Complex.ext <;> simp [heq], Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
            linarith [min_le_left (ε / 2) ((r - dist w z) / 2)]
        rwa [(isClosed_polygonRegion P).closure_eq] at hw_cl
      · exact polygonInterior_subset_polygonRegion P (h1 ⟨hw, hgt⟩)
    have hz_int : z ∈ polygonInterior P := by
      rw [← interior_polygonRegion]
      exact mem_interior.mpr ⟨ball z r, hball_sub, isOpen_ball, Metric.mem_ball_self hr⟩
    exact (polygonInterior_eq_sdiff P ▸ hz_int).2 hbd_z
  · exact ⟨r, hr, Or.inl ⟨h1, h2⟩⟩
  · exact ⟨r, hr, Or.inr ⟨h2, h1⟩⟩
  · exfalso
    have hfr : z ∈ closure (polygonInterior P) := by
      rw [closure_polygonInterior]; exact polygonBoundary_subset_polygonRegion P hbd_z
    obtain ⟨w, hw_int, hw_ball⟩ := Metric.mem_closure_iff.mp hfr r hr
    rw [dist_comm] at hw_ball
    rcases lt_trichotomy w.re z.re with hlt | heq | hgt
    · exact Set.disjoint_left.mp h2 ⟨Metric.mem_ball.mpr hw_ball, hlt⟩
        (polygonInterior_subset_polygonRegion P hw_int)
    · obtain ⟨δ, hδ, hwb⟩ := Metric.mem_nhds_iff.mp ((isOpen_polygonInterior P).mem_nhds hw_int)
      let η := min (δ / 2) ((r - dist w z) / 2)
      have hη : 0 < η := lt_min (half_pos hδ) (by linarith)
      have hpt_int : (⟨w.re + η, w.im⟩ : ℂ) ∈ polygonInterior P := by
        apply hwb; rw [Metric.mem_ball, dist_eq_norm,
          show (⟨w.re + η, w.im⟩ : ℂ) - w = (η : ℂ) by apply Complex.ext <;> simp,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
        linarith [min_le_left (δ / 2) ((r - dist w z) / 2)]
      have hpt_ball : (⟨w.re + η, w.im⟩ : ℂ) ∈ ball z r := by
        rw [Metric.mem_ball]
        have hd : dist (⟨w.re + η, w.im⟩ : ℂ) w = η := by
          rw [dist_eq_norm, show (⟨w.re + η, w.im⟩ : ℂ) - w = (η : ℂ) by
            apply Complex.ext <;> simp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
        linarith [dist_triangle (⟨w.re +
          η, w.im⟩ : ℂ) w z, min_le_right (δ / 2) ((r - dist w z) / 2)]
      exact Set.disjoint_left.mp h1 ⟨hpt_ball, by change z.re < w.re + η; linarith⟩
        (polygonInterior_subset_polygonRegion P hpt_int)
    · exact Set.disjoint_left.mp h1 ⟨Metric.mem_ball.mpr hw_ball, hgt⟩
        (polygonInterior_subset_polygonRegion P hw_int)

/-- **4-Quadrant Classification at Any Orthogonal Vertex**: around every vertex `v = P k` of a
simple orthogonal polygon, letting `sx, sy ∈ {-1, 1}` be the signs of the two incident edge
directions (`(v + t * sx, v.im)` and `(v.re, v.im + t * sy)`), there exists `r > 0` such that
inside `ball v r`, EITHER:
- (`90°` convex vertex): the single open quadrant `{ sx * (w.re - v.re) > 0 ∧ sy * (w.im - v.im) > 0
  }`
  lies in `polygonInterior P` and the complement `{ sx * (w.re - v.re) < 0 ∨ sy * (w.im - v.im) < 0
  }`
  is disjoint from `polygonRegion P`; OR
- (`270°` reflex vertex): the open quadrant `{ sx * (w.re - v.re) > 0 ∧ sy * (w.im - v.im) > 0 }` is
  disjoint from `polygonRegion P`, and `{ sx * (w.re - v.re) < 0 ∨ sy * (w.im - v.im) < 0 }` lies in
  `polygonInterior P`! -/
theorem orthogonal_vertex_quadrant_classification {P : SimplePolygon ℝ ℂ}
    [NeZero P.numVertices] (hP : IsOrthogonalPolygon P) (k : Fin P.numVertices) :
    let v := P.toPolygon k
    ∃ (sx sy : ℝ), (sx = 1 ∨ sx = -1) ∧ (sy = 1 ∨ sy = -1) ∧
      ∃ r > 0,
        (∀ t ∈ Ioo 0 r, (⟨v.re + t * sx, v.im⟩ : ℂ) ∈ polygonBoundary P ∧
          (⟨v.re, v.im + t * sy⟩ : ℂ) ∈ polygonBoundary P) ∧
        (({ w ∈ ball v r | 0 < sx * (w.re - v.re) ∧ 0 < sy * (w.im - v.im) } ⊆ polygonInterior P ∧
          Disjoint { w ∈ ball v r | sx * (w.re - v.re) < 0 ∨ sy * (w.im - v.im) < 0 }
            (polygonRegion P)) ∨
         (Disjoint { w ∈ ball v r | 0 < sx * (w.re - v.re) ∧ 0 < sy * (w.im - v.im) }
            (polygonRegion P) ∧
          { w ∈ ball v r | sx * (w.re - v.re) < 0 ∨ sy * (w.im - v.im) < 0 } ⊆
            polygonInterior P)) := by
  intro v
  let iprev := (finRotate P.numVertices).symm k
  let u := P.toPolygon iprev
  let w := P.toPolygon (finRotate P.numVertices k)
  obtain ⟨r0, hr0, hball0⟩ := exists_ball_inter_boundary_eq_vertex k
  -- Extract the horizontal neighbor `vh` and vertical neighbor `vv` among `{u, w}`.
  have hinc : ∃ (vh vv : ℂ),
      (segment ℝ u v ∪ segment ℝ v w = segment ℝ v vh ∪ segment ℝ v vv) ∧
      vh.im = v.im ∧ vh.re ≠ v.re ∧ vv.re = v.re ∧ vv.im ≠ v.im := by
    rcases orthogonal_vertex_incident_dirs hP k with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · exact ⟨w, u, by rw [segment_symm ℝ u v, union_comm], h3.symm, h4.symm, h1, h2⟩
    · exact ⟨u, w, by rw [segment_symm ℝ u v], h1, h2, h3.symm, h4.symm⟩
  obtain ⟨vh, vv, hseg_eq, hvh_im, hvh_re, hvv_re, hvv_im⟩ := hinc
  let sx : ℝ := if v.re < vh.re then 1 else -1
  let sy : ℝ := if v.im < vv.im then 1 else -1
  have hsx : sx = 1 ∨ sx = -1 := by dsimp only [sx]; split_ifs <;> simp
  have hsy : sy = 1 ∨ sy = -1 := by dsimp only [sy]; split_ifs <;> simp
  have hsx_pos : 0 < sx * (vh.re - v.re) := by
    dsimp only [sx]; split_ifs with h
    · linarith
    · have : vh.re < v.re := lt_of_le_of_ne (not_lt.mp h) hvh_re; linarith
  have hsy_pos : 0 < sy * (vv.im - v.im) := by
    dsimp only [sy]; split_ifs with h
    · linarith
    · have : vv.im < v.im := lt_of_le_of_ne (not_lt.mp h) hvv_im; linarith
  have hsx_sq : sx * sx = 1 := by rcases hsx with h | h <;> simp [h]
  have hsy_sq : sy * sy = 1 := by rcases hsy with h | h <;> simp [h]
  let r : ℝ := min r0 (min |vh.re - v.re| |vv.im - v.im|)
  have hr : 0 < r := lt_min hr0 (lt_min (abs_pos.mpr (sub_ne_zero.mpr hvh_re))
    (abs_pos.mpr (sub_ne_zero.mpr hvv_im)))
  have hr_le0 : r ≤ r0 := min_le_left _ _
  have hr_h : r ≤ |vh.re - v.re| := (min_le_right _ _).trans (min_le_left _ _)
  have hr_v : r ≤ |vv.im - v.im| := (min_le_right _ _).trans (min_le_right _ _)
  have hrot : finRotate P.numVertices iprev = k := (finRotate P.numVertices).apply_symm_apply k
  have hbd_edges : segment ℝ v vh ∪ segment ℝ v vv ⊆ polygonBoundary P := by
    rw [← hseg_eq]
    refine union_subset ?_ ?_
    · have := edge_segment_subset_polygonBoundary P iprev; rwa [hrot] at this
    · exact edge_segment_subset_polygonBoundary P k
  have hrays_bd : ∀ t ∈ Ioo 0 r,
      (⟨v.re + t * sx, v.im⟩ : ℂ) ∈ polygonBoundary P ∧
      (⟨v.re, v.im + t * sy⟩ : ℂ) ∈ polygonBoundary P := by
    intro t ht
    constructor
    · apply hbd_edges; left
      let α := t / |vh.re - v.re|
      have hα0 : 0 ≤ α := div_nonneg ht.1.le (abs_nonneg _)
      have hα1 : α ≤ 1 :=
        (div_le_one (abs_pos.mpr (sub_ne_zero.mpr hvh_re))).mpr (ht.2.le.trans hr_h)
      refine ⟨1 - α, α, by linarith, hα0, by ring, ?_⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, α]
        have hsign : vh.re - v.re = sx * |vh.re - v.re| := by
          dsimp only [sx]; split_ifs with h
          · rw [abs_of_pos (by linarith)]; ring
          · have : vh.re < v.re := lt_of_le_of_ne (not_lt.mp h) hvh_re
            rw [abs_of_neg (by linarith)]; ring
        have hne0 : |vh.re - v.re| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hvh_re)
        have hstep : (1 - t / |vh.re - v.re|) * v.re + t / |vh.re - v.re| * vh.re =
            v.re + t * (vh.re - v.re) / |vh.re - v.re| := by ring
        rw [hstep]
        have hdiv : t * (vh.re - v.re) / |vh.re - v.re| = t * sx := by
          let d := |vh.re - v.re|
          have hd0 : d ≠ 0 := hne0
          have hs' : vh.re - v.re = sx * d := hsign
          change t * (vh.re - v.re) / d = t * sx
          rw [hs']; field_simp [hd0]
        rw [hdiv]
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, hvh_im]; ring
    · apply hbd_edges; right
      let α := t / |vv.im - v.im|
      have hα0 : 0 ≤ α := div_nonneg ht.1.le (abs_nonneg _)
      have hα1 : α ≤ 1 :=
        (div_le_one (abs_pos.mpr (sub_ne_zero.mpr hvv_im))).mpr (ht.2.le.trans hr_v)
      refine ⟨1 - α, α, by linarith, hα0, by ring, ?_⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hvv_re]; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, α]
        have hsign : vv.im - v.im = sy * |vv.im - v.im| := by
          dsimp only [sy]; split_ifs with h
          · rw [abs_of_pos (by linarith)]; ring
          · have : vv.im < v.im := lt_of_le_of_ne (not_lt.mp h) hvv_im
            rw [abs_of_neg (by linarith)]; ring
        have hne0 : |vv.im - v.im| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hvv_im)
        have hstep : (1 - t / |vv.im - v.im|) * v.im + t / |vv.im - v.im| * vv.im =
            v.im + t * (vv.im - v.im) / |vv.im - v.im| := by ring
        rw [hstep]
        have hdiv : t * (vv.im - v.im) / |vv.im - v.im| = t * sy := by
          let d := |vv.im - v.im|
          have hd0 : d ≠ 0 := hne0
          have hs' : vv.im - v.im = sy * d := hsign
          change t * (vv.im - v.im) / d = t * sy
          rw [hs']; field_simp [hd0]
        rw [hdiv]
  -- Define the two open regions inside `ball v r`: `Q1` (90° corner) and `Q3` (270° L-region).
  let Q1 : Set ℂ := { z ∈ ball v r | 0 < sx * (z.re - v.re) ∧ 0 < sy * (z.im - v.im) }
  let Q3 : Set ℂ := { z ∈ ball v r | sx * (z.re - v.re) < 0 ∨ sy * (z.im - v.im) < 0 }
  have hQ1_disj : Disjoint Q1 (polygonBoundary P) := Set.disjoint_left.mpr fun z hz hbd ↦ by
    have hmem := hseg_eq ▸ hball0 ⟨Metric.ball_subset_ball hr_le0 hz.1, hbd⟩
    rcases hmem with ⟨a, b, _, _, hab, rfl⟩ | ⟨a, b, _, _, hab, rfl⟩
    · have him : (a • v + b • vh).im = v.im := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, hvh_im]; linear_combination v.im * hab
      have := hz.2.2; rw [him, sub_self, mul_zero] at this; exact lt_irrefl 0 this
    · have hre : (a • v + b • vv).re = v.re := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hvv_re]; linear_combination v.re * hab
      have := hz.2.1; rw [hre, sub_self, mul_zero] at this; exact lt_irrefl 0 this
  have hQ3_disj : Disjoint Q3 (polygonBoundary P) := Set.disjoint_left.mpr fun z hz hbd ↦ by
    have hmem := hseg_eq ▸ hball0 ⟨Metric.ball_subset_ball hr_le0 hz.1, hbd⟩
    rcases hmem with ⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩
    · have him : (a • v + b • vh).im = v.im := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, hvh_im]; linear_combination v.im * hab
      have hre : (a • v + b • vh).re - v.re = b * (vh.re - v.re) := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]; linear_combination v.re * hab
      rcases hz.2 with h | h
      · rw [hre, show sx * (b * (vh.re - v.re)) = b * (sx * (vh.re - v.re)) by ring] at h
        nlinarith
      · rw [him, sub_self, mul_zero] at h; exact lt_irrefl 0 h
    · have hre : (a • v + b • vv).re = v.re := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hvv_re]; linear_combination v.re * hab
      have him : (a • v + b • vv).im - v.im = b * (vv.im - v.im) := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]; linear_combination v.im * hab
      rcases hz.2 with h | h
      · rw [hre, sub_self, mul_zero] at h; exact lt_irrefl 0 h
      · rw [him, show sy * (b * (vv.im - v.im)) = b * (sy * (vv.im - v.im)) by ring] at h
        nlinarith
  have hQ1_conn : IsConnected Q1 := by
    have heq : Q1 = ball v r ∩ ({ z : ℂ | 0 < sx * (z.re - v.re) } ∩
        { z : ℂ | 0 < sy * (z.im - v.im) }) := by
      ext z; simp only [Q1, mem_inter_iff]; rfl
    rw [heq]
    refine Convex.isConnected ((convex_ball v r).inter (Convex.inter ?_ ?_))
      ⟨⟨v.re + (r / 4) * sx, v.im + (r / 4) * sy⟩, ?_, ?_, ?_⟩
    · intro a ha b hb t1 t2 ht1 ht2 ht12
      simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ha hb ⊢
      have ht2_eq : t2 = 1 - t1 := by linarith
      subst ht2_eq
      have hrew : sx * (t1 * a.re + (1 - t1) * b.re - v.re) =
          t1 * (sx * (a.re - v.re)) + (1 - t1) * (sx * (b.re - v.re)) := by ring
      rw [hrew]; rcases eq_or_lt_of_le ht1 with rfl | ht1' <;> nlinarith
    · intro a ha b hb t1 t2 ht1 ht2 ht12
      simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at ha hb ⊢
      have ht2_eq : t2 = 1 - t1 := by linarith
      subst ht2_eq
      have hrew : sy * (t1 * a.im + (1 - t1) * b.im - v.im) =
          t1 * (sy * (a.im - v.im)) + (1 - t1) * (sy * (b.im - v.im)) := by ring
      rw [hrew]; rcases eq_or_lt_of_le ht1 with rfl | ht1' <;> nlinarith
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (⟨v.re + r / 4 * sx, v.im + r / 4 * sy⟩ : ℂ) - v =
          ⟨r / 4 * sx, r / 4 * sy⟩ := by apply Complex.ext <;> simp
      rw [hsub]
      have hsq : ‖(⟨r / 4 * sx, r / 4 * sy⟩ : ℂ)‖ ^ 2 = (r / 4) ^ 2 * 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only
        have : r / 4 * sx * (r / 4 * sx) + r / 4 * sy * (r / 4 * sy) =
            (r / 4) ^ 2 * (sx * sx + sy * sy) := by ring
        rw [this, hsx_sq, hsy_sq]; ring
      nlinarith [norm_nonneg (⟨r / 4 * sx, r / 4 * sy⟩ : ℂ)]
    · change 0 < sx * (v.re + r / 4 * sx - v.re)
      rw [show sx * (v.re + r / 4 * sx - v.re) = (r / 4) * (sx * sx) by ring, hsx_sq]; linarith
    · change 0 < sy * (v.im + r / 4 * sy - v.im)
      rw [show sy * (v.im + r / 4 * sy - v.im) = (r / 4) * (sy * sy) by ring, hsy_sq]; linarith
  have hQ3_conn : IsConnected Q3 := by
    let A : Set ℂ := ball v r ∩ { z : ℂ | sx * (z.re - v.re) < 0 }
    let B : Set ℂ := ball v r ∩ { z : ℂ | sy * (z.im - v.im) < 0 }
    have heq : Q3 = A ∪ B := by ext z; simp [Q3, A, B]
    rw [heq]
    have hpt : (⟨v.re - (r / 4) * sx, v.im - (r / 4) * sy⟩ : ℂ) ∈ A ∩ B := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsub : (⟨v.re - r / 4 * sx, v.im - r / 4 * sy⟩ : ℂ) - v =
            ⟨-(r / 4 * sx), -(r / 4 * sy)⟩ := by apply Complex.ext <;> simp
        rw [hsub]
        have hsq : ‖(⟨-(r / 4 * sx), -(r / 4 * sy)⟩ : ℂ)‖ ^ 2 = (r / 4) ^ 2 * 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only
          have : -(r / 4 * sx) * -(r / 4 * sx) + -(r / 4 * sy) * -(r / 4 * sy) =
              (r / 4) ^ 2 * (sx * sx + sy * sy) := by ring
          rw [this, hsx_sq, hsy_sq]; ring
        nlinarith [norm_nonneg (⟨-(r / 4 * sx), -(r / 4 * sy)⟩ : ℂ)]
      · change sx * (v.re - r / 4 * sx - v.re) < 0
        rw [show sx * (v.re - r / 4 * sx - v.re) = -(r / 4) * (sx * sx) by ring, hsx_sq]; linarith
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsub : (⟨v.re - r / 4 * sx, v.im - r / 4 * sy⟩ : ℂ) - v =
            ⟨-(r / 4 * sx), -(r / 4 * sy)⟩ := by apply Complex.ext <;> simp
        rw [hsub]
        have hsq : ‖(⟨-(r / 4 * sx), -(r / 4 * sy)⟩ : ℂ)‖ ^ 2 = (r / 4) ^ 2 * 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only
          have : -(r / 4 * sx) * -(r / 4 * sx) + -(r / 4 * sy) * -(r / 4 * sy) =
              (r / 4) ^ 2 * (sx * sx + sy * sy) := by ring
          rw [this, hsx_sq, hsy_sq]; ring
        nlinarith [norm_nonneg (⟨-(r / 4 * sx), -(r / 4 * sy)⟩ : ℂ)]
      · change sy * (v.im - r / 4 * sy - v.im) < 0
        rw [show sy * (v.im - r / 4 * sy - v.im) = -(r / 4) * (sy * sy) by ring, hsy_sq]; linarith
    have hA_conn : IsConnected A :=
      Convex.isConnected ((convex_ball v r).inter fun a ha b hb t1 t2 ht1 ht2 ht12 ↦ by
      simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ha hb ⊢
      have ht2_eq : t2 = 1 - t1 := by linarith
      subst ht2_eq
      have hrew : sx * (t1 * a.re + (1 - t1) * b.re - v.re) =
          t1 * (sx * (a.re - v.re)) + (1 - t1) * (sx * (b.re - v.re)) := by ring
      rw [hrew]; rcases eq_or_lt_of_le ht1 with rfl | ht1' <;> nlinarith) ⟨_, hpt.1⟩
    have hB_conn : IsConnected B :=
      Convex.isConnected ((convex_ball v r).inter fun a ha b hb t1 t2 ht1 ht2 ht12 ↦ by
      simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at ha hb ⊢
      have ht2_eq : t2 = 1 - t1 := by linarith
      subst ht2_eq
      have hrew : sy * (t1 * a.im + (1 - t1) * b.im - v.im) =
          t1 * (sy * (a.im - v.im)) + (1 - t1) * (sy * (b.im - v.im)) := by ring
      rw [hrew]; rcases eq_or_lt_of_le ht1 with rfl | ht1' <;> nlinarith) ⟨_, hpt.2⟩
    exact ⟨hA_conn.nonempty.mono subset_union_left,
      hA_conn.isPreconnected.union' ⟨_, hpt⟩ hB_conn.isPreconnected⟩
  -- `Q1` and `Q3` lie on opposite sides of the horizontal edge point `z_h = ⟨v.re + (r/2)*sx,
  -- v.im⟩`,
  -- so they cannot both be in `polygonInterior P` or both disjoint from `polygonRegion P`!
  let z_h : ℂ := ⟨v.re + (r / 2) * sx, v.im⟩
  have hzh_dist : dist z_h v = r / 2 := by
    rw [dist_eq_norm,
      show z_h - v = (((r / 2) * sx : ℝ) : ℂ) by apply Complex.ext <;> simp [z_h],
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hr)]
    have habs : |sx| = 1 := by rcases hsx with h | h <;> simp [h]
    rw [habs, mul_one]
  have hzh_bd : z_h ∈ polygonBoundary P := (hrays_bd (r / 2) ⟨half_pos hr, half_lt_self hr⟩).1
  refine ⟨sx, sy, hsx, hsy, r, hr, hrays_bd, ?_⟩
  rcases connected_subset_interior_or_disjoint hQ1_conn hQ1_disj with h1 | h1 <;>
    rcases connected_subset_interior_or_disjoint hQ3_conn hQ3_disj with h3 | h3
  · -- Both `Q1, Q3 ⊆ polygonInterior P` forces `ball z_h (r / 4) ⊆ polygonRegion P`, contradicting
    -- `z_h ∈ ∂P`!
    exfalso
    have hsub_zh : ball z_h (r / 4) ⊆ polygonRegion P := fun z hz ↦ by
      have hz_ball : z ∈ ball v r := by
        rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z z_h v, hzh_dist]
      have hz_sx : 0 < sx * (z.re - v.re) := by
        have hd : |z.re - z_h.re| < r / 4 := by
          have h1' : ‖z - z_h‖ < r / 4 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
          exact (Complex.abs_re_le_norm (z - z_h)).trans_lt h1'
        have hrew : sx * (z.re - v.re) = r / 2 + sx * (z.re - z_h.re) := by
          have : z_h.re = v.re + r / 2 * sx := rfl
          rw [this]; linear_combination (r / 2) * hsx_sq
        have hbd' : |sx * (z.re - z_h.re)| < r / 4 := by
          rw [abs_mul, show |sx| = 1 by rcases hsx with h | h <;> simp [h], one_mul]; exact hd
        linarith [(abs_lt.mp hbd').1]
      rcases lt_trichotomy (sy * (z.im - v.im)) 0 with hlt | heq | hgt
      · exact polygonInterior_subset_polygonRegion P (h3 ⟨hz_ball, Or.inr hlt⟩)
      · have hzim : z.im = v.im := by
          have hsy0 : sy ≠ 0 := by rcases hsy with h | h <;> norm_num [h]
          exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hsy0)
        have hcl : z ∈ closure (polygonRegion P) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          have hd : dist z v < r := Metric.mem_ball.mp hz_ball
          let η := min (ε / 2) ((r - dist z v) / 2)
          have hη : 0 < η := lt_min (half_pos hε) (by linarith)
          refine ⟨⟨z.re, v.im +
            η * sy⟩, polygonInterior_subset_polygonRegion P (h1 ⟨?_, hz_sx, ?_⟩), ?_⟩
          · rw [Metric.mem_ball]
            have hstep : dist (⟨z.re, v.im + η * sy⟩ : ℂ) z = η := by
              rw [dist_eq_norm, show (⟨z.re, v.im + η * sy⟩ : ℂ) - z =
                ((η * sy : ℝ) : ℂ) * Complex.I by
                apply Complex.ext <;> simp [hzim], norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hη,
                show |sy| = 1 by rcases hsy with h | h <;> simp [h], mul_one]
            linarith [dist_triangle (⟨z.re, v.im +
              η * sy⟩ : ℂ) z v, min_le_right (ε / 2) ((r - dist z v) / 2)]
          · change 0 < sy * (v.im + η * sy - v.im)
            rw [show sy * (v.im + η * sy - v.im) = η * (sy * sy) by ring, hsy_sq]; linarith
          · rw [dist_comm, dist_eq_norm, show (⟨z.re, v.im + η * sy⟩ : ℂ) - z =
            ((η * sy : ℝ) : ℂ) * Complex.I by
              apply Complex.ext <;> simp [hzim], norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hη,
              show |sy| = 1 by rcases hsy with h | h <;> simp [h], mul_one]
            linarith [min_le_left (ε / 2) ((r - dist z v) / 2)]
        rwa [(isClosed_polygonRegion P).closure_eq] at hcl
      · exact polygonInterior_subset_polygonRegion P (h1 ⟨hz_ball, hz_sx, hgt⟩)
    have hzh_int : z_h ∈ polygonInterior P := by
      rw [← interior_polygonRegion]
      exact mem_interior.mpr ⟨ball z_h (r / 4), hsub_zh, isOpen_ball,
        Metric.mem_ball_self (by linarith)⟩
    exact (polygonInterior_eq_sdiff P ▸ hzh_int).2 hzh_bd
  · exact Or.inl ⟨h1, h3⟩
  · exact Or.inr ⟨h1, h3⟩
  · -- Neither `Q1` nor `Q3` meets `polygonRegion P`, contradicting `v ∈ closure (polygonInterior
    -- P)`!
    exfalso
    have hfr : v ∈ closure (polygonInterior P) := by
      rw [closure_polygonInterior]
      exact polygonBoundary_subset_polygonRegion P (edge_segment_subset_polygonBoundary P k
        (left_mem_segment ℝ _ _))
    obtain ⟨z, hz_int, hz_ball⟩ := Metric.mem_closure_iff.mp hfr r hr
    rw [dist_comm] at hz_ball
    have hzm := Metric.mem_ball.mpr hz_ball
    by_cases h1' : 0 < sx * (z.re - v.re) ∧ 0 < sy * (z.im - v.im)
    · exact Set.disjoint_left.mp h1 ⟨hzm, h1'⟩ (polygonInterior_subset_polygonRegion P hz_int)
    · by_cases h3' : sx * (z.re - v.re) < 0 ∨ sy * (z.im - v.im) < 0
      · exact Set.disjoint_left.mp h3 ⟨hzm, h3'⟩ (polygonInterior_subset_polygonRegion P hz_int)
      · -- `z` lies on one of the two coordinate axes through `v`; nudge into `Q3` inside open
        -- `polygonInterior P`!
        obtain ⟨δ, hδ, hzb⟩ := Metric.mem_nhds_iff.mp ((isOpen_polygonInterior P).mem_nhds hz_int)
        let η := min (δ / 4) ((r - dist z v) / 4)
        have hη : 0 < η := lt_min (by linarith) (by linarith)
        have hpt_ball : (⟨z.re - η * sx, z.im - η * sy⟩ : ℂ) ∈ ball v r := by
          rw [Metric.mem_ball]
          have hd : dist (⟨z.re - η * sx, z.im - η * sy⟩ : ℂ) z < 2 * η := by
            rw [dist_eq_norm, show (⟨z.re - η * sx, z.im - η * sy⟩ : ℂ) - z =
                ⟨-(η * sx), -(η * sy)⟩ by apply Complex.ext <;> simp]
            have hsq : ‖(⟨-(η * sx), -(η * sy)⟩ : ℂ)‖ ^ 2 = η ^ 2 * 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; simp only
              have : -(η * sx) * -(η * sx) + -(η * sy) * -(η * sy) =
                η ^ 2 * (sx * sx + sy * sy) := by ring
              rw [this, hsx_sq, hsy_sq]; ring
            nlinarith [norm_nonneg (⟨-(η * sx), -(η * sy)⟩ : ℂ)]
          linarith [dist_triangle (⟨z.re - η * sx, z.im - η * sy⟩ : ℂ) z v,
            min_le_right (δ / 4) ((r - dist z v) / 4)]
        have hpt_int : (⟨z.re - η * sx, z.im - η * sy⟩ : ℂ) ∈ polygonInterior P := by
          apply hzb; rw [Metric.mem_ball, dist_eq_norm,
            show (⟨z.re - η * sx, z.im - η * sy⟩ : ℂ) - z = ⟨-(η * sx), -(η * sy)⟩ by
              apply Complex.ext <;> simp]
          have hsq : ‖(⟨-(η * sx), -(η * sy)⟩ : ℂ)‖ ^ 2 = η ^ 2 * 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp only
            have : -(η * sx) * -(η * sx) + -(η * sy) * -(η * sy) = η ^ 2 * (sx * sx + sy * sy) := by
              ring
            rw [this, hsx_sq, hsy_sq]; ring
          have hη1 : η ≤ δ / 4 := min_le_left _ _
          nlinarith [norm_nonneg (⟨-(η * sx), -(η * sy)⟩ : ℂ)]
        push Not at h1' h3'
        have hpt_Q3 : sx * (z.re - η * sx - v.re) < 0 ∨ sy * (z.im - η * sy - v.im) < 0 := by
          by_cases hre0 : sx * (z.re - v.re) ≤ 0
          · left; rw [show sx * (z.re - η * sx - v.re) =
            sx * (z.re - v.re) - η * (sx * sx) by ring, hsx_sq]
            linarith
          · right
            have him0 : sy * (z.im - v.im) ≤ 0 := h1' (not_le.mp hre0)
            rw [show sy * (z.im - η * sy - v.im) =
              sy * (z.im - v.im) - η * (sy * sy) by ring, hsy_sq]
            linarith
        exact Set.disjoint_left.mp h3 ⟨hpt_ball, hpt_Q3⟩
          (polygonInterior_subset_polygonRegion P hpt_int)


/-- For any point `x ∈ polygonRegion P` outside a closed set `K`, there is an interior point
`x' ∈ polygonInterior P` such that `segment ℝ x x' ⊆ polygonRegion P \ K`. -/
theorem exists_interior_point_segment_avoiding {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) (s : ℂ) {x : ℂ} (hx : x ∈ polygonRegion P)
    {K : Set ℂ} (hK : IsClosed K) (hxK : x ∉ K) :
    ∃ x' ∈ polygonInterior P, segment ℝ x x' ⊆ polygonRegion P \ K := by
  obtain ⟨a0, b0, hcell_sub, hx_cell⟩ := exists_closedHananCell_mem hP s hx
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hK.isOpen_compl.mem_nhds hxK)
  let c0 : ℂ := ⟨(hananXEmb P s ⟨a0.val, by omega⟩ + hananXEmb P s ⟨a0.val + 1, by omega⟩) / 2,
    (hananYEmb P s ⟨b0.val, by omega⟩ + hananYEmb P s ⟨b0.val + 1, by omega⟩) / 2⟩
  let ts : ℝ := if dist x c0 = 0 then 1 else min (1 / 2) (δ / (2 * dist x c0))
  have hts_pos : 0 < ts := by
    dsimp only [ts]; split_ifs with h0
    · norm_num
    · have hd : 0 < dist x c0 := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      exact lt_min (by norm_num) (div_pos hδ (by linarith))
  have hts_le : ts ≤ 1 := by
    dsimp only [ts]; split_ifs; · exact le_rfl
    · exact (min_le_left _ _).trans (by norm_num)
  let x' : ℂ := (1 - ts) • x + ts • c0
  have hx'_open : x' ∈ openHananCell P s a0 b0 := by
    rw [mem_openHananCell_iff]; rw [mem_closedHananCell_iff] at hx_cell
    have hxl : hananXEmb P s ⟨a0.val, by omega⟩ < hananXEmb P s ⟨a0.val + 1, by omega⟩ :=
      (hananXEmb P s).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a0.val))
    have hyl : hananYEmb P s ⟨b0.val, by omega⟩ < hananYEmb P s ⟨b0.val + 1, by omega⟩ :=
      (hananYEmb P s).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self b0.val))
    have hre : x'.re = (1 - ts) * x.re + ts * c0.re := by
      simp only [x', Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have him : x'.im = (1 - ts) * x.im + ts * c0.im := by
      simp only [x', Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
    rw [hre, him]; dsimp only [c0]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hx'_cl : x' ∈ closedHananCell P s a0 b0 := by
    rw [mem_openHananCell_iff] at hx'_open; rw [mem_closedHananCell_iff]
    exact ⟨hx'_open.1.le, hx'_open.2.1.le, hx'_open.2.2.1.le, hx'_open.2.2.2.le⟩
  have hx'_int : x' ∈ polygonInterior P := by
    rcases openHananCell_subset_interior_or_disjoint hP s a0 b0 with ⟨hi, _⟩ | hd
    · exact hi hx'_open
    · exact False.elim (Set.disjoint_left.mp hd hx'_open (hcell_sub hx'_cl))
  refine ⟨x', hx'_int, fun z hz ↦ ?_⟩
  have hconv : Convex ℝ (closedHananCell P s a0 b0) := fun p hp q hq u1 u2 hu1 hu2 hu12 ↦ by
    rw [mem_closedHananCell_iff] at hp hq ⊢
    have hu2_eq : u2 = 1 - u1 := by linarith
    subst hu2_eq
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  refine ⟨hcell_sub (hconv.segment_subset hx_cell hx'_cl hz), hball ?_⟩
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : a • x + b • x' - x = (b * ts) • (c0 - x) := by
    have ha_eq : a = 1 - b := by linarith
    subst ha_eq
    dsimp only [x']; simp only [Complex.real_smul]; push_cast; ring
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb hts_pos.le),
    ← dist_eq_norm, dist_comm]
  dsimp only [ts]; split_ifs with h0
  · rw [h0, mul_zero]; exact hδ
  · have hd : 0 < dist x c0 := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
    have hmin : min (1 / 2) (δ / (2 * dist x c0)) ≤ δ / (2 * dist x c0) := min_le_right _ _
    have hmin0 : 0 ≤ min (1 / 2) (δ / (2 * dist x c0)) :=
      le_min (by norm_num) (div_nonneg hδ.le (by linarith))
    have hb1 : b ≤ 1 := by linarith
    have h1 : b * min (1 / 2) (δ / (2 * dist x c0)) ≤ δ / (2 * dist x c0) := by
      calc b * min (1 / 2) (δ / (2 * dist x c0))
          ≤ 1 * (δ / (2 * dist x c0)) := mul_le_mul hb1 hmin hmin0 zero_le_one
        _ = δ / (2 * dist x c0) := one_mul _
    have h2 : b * min (1 / 2) (δ / (2 * dist x c0)) * dist x c0 ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_right h1 hd.le).trans (le_of_eq (by field_simp [hd.ne']))
    linarith

/-- Helper: given a crosscut `W = segment ℝ u v` splitting `polygonRegion P = R₁ ∪ R₂` with
`R₁ ∩ R₂ = W` and `R₁ = filledHull J₁` (`W ⊆ J₁`), `R₁ \ W` is path-connected! -/
theorem isPathConnected_crosscut_side {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) (s : ℂ) {u v : ℂ}
    {R₁ R₂ J₁ : Set ℂ} (hR₁ : IsClosed R₁) (hR₂ : IsClosed R₂)
    (hunion : R₁ ∪ R₂ = polygonRegion P) (hinter : R₁ ∩ R₂ = segment ℝ u v)
    (hJ₁ : IsJordanCurve J₁) (hR₁_eq : R₁ = filledHull J₁) (hW_J₁ : segment ℝ u v ⊆ J₁) :
    IsPathConnected (R₁ \ segment ℝ u v) := by
  have hopen_int : IsOpen (filledHull J₁ \ J₁) := hJ₁.isClosed.isOpen_filledHull_sdiff
  have hconn_int : IsPathConnected (filledHull J₁ \ J₁) :=
    hopen_int.isConnected_iff_isPathConnected.mp hJ₁.isConnected_filledHull_sdiff
  have hint_sub : filledHull J₁ \ J₁ ⊆ R₁ \ segment ℝ u v := fun z ⟨hz1, hz2⟩ ↦
    ⟨hR₁_eq ▸ hz1, fun hw ↦ hz2 (hW_J₁ hw)⟩
  obtain ⟨x0, hx0⟩ := hconn_int.nonempty
  refine ⟨x0, hint_sub hx0, fun z hz ↦ ?_⟩
  have hzP : z ∈ polygonRegion P := hunion ▸ Or.inl hz.1
  -- Connect `z` by a short segment inside its closed Hanan cell (avoiding closed `segment ℝ u v`)
  -- to an interior point `z' ∈ filledHull J₁ \ J₁`!
  obtain ⟨a0, b0, hcell_sub, hz_cell⟩ := exists_closedHananCell_mem hP s hzP
  obtain ⟨δ, hδ, hball_disj⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_segment_complex u v).isOpen_compl.mem_nhds hz.2)
  let c : ℂ := ⟨(hananXEmb P s ⟨a0.val, by omega⟩ + hananXEmb P s ⟨a0.val + 1, by omega⟩) / 2,
    (hananYEmb P s ⟨b0.val, by omega⟩ + hananYEmb P s ⟨b0.val + 1, by omega⟩) / 2⟩
  have hc_open : c ∈ openHananCell P s a0 b0 := by
    rw [mem_openHananCell_iff]
    have hx : hananXEmb P s ⟨a0.val, by omega⟩ < hananXEmb P s ⟨a0.val + 1, by omega⟩ :=
      (hananXEmb P s).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a0.val))
    have hy : hananYEmb P s ⟨b0.val, by omega⟩ < hananYEmb P s ⟨b0.val + 1, by omega⟩ :=
      (hananYEmb P s).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self b0.val))
    exact ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith,
      by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩
  let t : ℝ := if dist z c = 0 then 1 else min (1 / 2) (δ / (2 * dist z c))
  have ht_pos : 0 < t := by
    dsimp only [t]; split_ifs with h0
    · norm_num
    · have hd : 0 < dist z c := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      exact lt_min (by norm_num) (div_pos hδ (by linarith))
  have ht_le : t ≤ 1 := by
    dsimp only [t]; split_ifs; · exact le_rfl
    · exact (min_le_left _ _).trans (by norm_num)
  let z' : ℂ := (1 - t) • z + t • c
  have hz'_open : z' ∈ openHananCell P s a0 b0 := by
    rw [mem_openHananCell_iff] at hc_open ⊢
    rw [mem_closedHananCell_iff] at hz_cell
    have hre : z'.re = (1 - t) * z.re + t * c.re := by
      simp only [z', Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have him : z'.im = (1 - t) * z.im + t * c.im := by
      simp only [z', Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
    rw [hre, him]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hseg_ball : segment ℝ z z' ⊆ ball z δ := by
    rintro w ⟨α, β, hα, hβ, hαβ, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : α • z + β • z' - z = (β * t) • (c - z) := by
      have hα_eq : α = 1 - β := by linarith
      subst hα_eq; dsimp only [z']; simp only [Complex.real_smul]; push_cast; ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hβ ht_pos.le),
      ← dist_eq_norm, dist_comm]
    dsimp only [t]
    split_ifs with h0
    · rw [h0, mul_zero]; exact hδ
    · have hd : 0 < dist z c := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      have hmin : min (1 / 2) (δ / (2 * dist z c)) ≤ δ / (2 * dist z c) := min_le_right _ _
      have hmin0 : 0 ≤ min (1 / 2) (δ / (2 * dist z c)) :=
        le_min (by norm_num) (div_nonneg hδ.le (by linarith))
      have hβ1 : β ≤ 1 := by linarith
      have h1 : β * min (1 / 2) (δ / (2 * dist z c)) ≤ δ / (2 * dist z c) := by
        calc β * min (1 / 2) (δ / (2 * dist z c))
            ≤ 1 * (δ / (2 * dist z c)) := mul_le_mul hβ1 hmin hmin0 zero_le_one
          _ = δ / (2 * dist z c) := one_mul _
      have h2 : β * min (1 / 2) (δ / (2 * dist z c)) * dist z c ≤ δ / 2 := by
        calc β * min (1 / 2) (δ / (2 * dist z c)) * dist z c
            ≤ (δ / (2 * dist z c)) * dist z c := mul_le_mul_of_nonneg_right h1 hd.le
          _ = δ / 2 := by field_simp [hd.ne']
      linarith
  have hseg_P : segment ℝ z z' ⊆ polygonRegion P := by
    have hconv : Convex ℝ (closedHananCell P s a0 b0) := by
      intro p hp q hq u1 u2 hu1 hu2 hu12
      rw [mem_closedHananCell_iff] at hp hq ⊢
      have hu2_eq : u2 = 1 - u1 := by linarith
      subst hu2_eq
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    have hz'_cl : z' ∈ closedHananCell P s a0 b0 := by
      rw [mem_openHananCell_iff] at hz'_open
      rw [mem_closedHananCell_iff]
      exact ⟨hz'_open.1.le, hz'_open.2.1.le, hz'_open.2.2.1.le, hz'_open.2.2.2.le⟩
    exact (hconv.segment_subset hz_cell hz'_cl).trans hcell_sub
  have hseg_disj : Disjoint (segment ℝ z z') (R₁ ∩ R₂) := Set.disjoint_left.mpr fun w hw hI ↦
    hball_disj (hseg_ball hw) (hinter ▸ hI)
  have hseg_R1 : segment ℝ z z' ⊆ R₁ \ segment ℝ u v := by
    have hconn_seg : IsConnected (segment ℝ z z') :=
      (convex_segment z z').isConnected ⟨z, left_mem_segment ℝ z z'⟩
    have hsub_or := connected_subset_left_or_right_of_disjoint_inter hR₁ hR₂ hconn_seg
      (hunion.symm ▸ hseg_P) hseg_disj
    have hR1_sub : segment ℝ z z' ⊆ R₁ := hsub_or.resolve_right fun hR2_sub ↦
      hz.2 (hinter ▸ ⟨hz.1, hR2_sub (left_mem_segment ℝ z z')⟩)
    exact fun w hw ↦ ⟨hR1_sub hw, fun hwW ↦ hball_disj (hseg_ball hw) hwW⟩
  have hz'_intP : z' ∈ polygonInterior P := by
    rcases openHananCell_subset_interior_or_disjoint hP s a0 b0 with ⟨hsubI, _⟩ | hdisjI
    · exact hsubI hz'_open
    · exact False.elim (Set.disjoint_left.mp hdisjI hz'_open (hseg_P (right_mem_segment ℝ z z')))
  -- Prove `z' ∈ filledHull J₁ \ J₁`! Since `z' ∈ R₁ \ W` and `z' ∈ polygonInterior P`, if `z' ∈ J₁`
  -- then `z' ∈ frontier R₁`, so `ball z' ε` meets `R₁ᶜ`, hence meets `R₂ \ R₁` inside
  -- `polygonInterior P`,
  -- contradicting `z' ∉ W = R₁ ∩ R₂` (since `R₂` is closed!).
  have hz'_in_int : z' ∈ filledHull J₁ \ J₁ := by
    refine ⟨hR₁_eq ▸ (hseg_R1 (right_mem_segment ℝ z z')).1, fun hz'J ↦ ?_⟩
    have hz'fr : z' ∈ frontier R₁ := by rwa [hR₁_eq, hJ₁.frontier_filledHull]
    have hz'notR2 : z' ∉ R₂ := fun h2 ↦ (hseg_R1 (right_mem_segment ℝ z z')).2
      (hinter ▸ ⟨(hseg_R1 (right_mem_segment ℝ z z')).1, h2⟩)
    obtain ⟨δ1, hδ1, hb1⟩ := Metric.mem_nhds_iff.mp
      (((isOpen_polygonInterior P).inter hR₂.isOpen_compl).mem_nhds ⟨hz'_intP, hz'notR2⟩)
    have hb_sub_R1 : ball z' δ1 ⊆ R₁ := fun w hw ↦ by
      have hwP := polygonInterior_subset_polygonRegion P (hb1 hw).1
      exact (hunion.symm ▸ hwP).resolve_right (hb1 hw).2
    exact hz'fr.2 (mem_interior.mpr ⟨ball z' δ1, hb_sub_R1, isOpen_ball, Metric.mem_ball_self hδ1⟩)
  have hj1 : JoinedIn (R₁ \ segment ℝ u v) x0 z' :=
    (hconn_int.joinedIn x0 hx0 z' hz'_in_int).mono hint_sub
  have hj2 : JoinedIn (R₁ \ segment ℝ u v) z' z := by
    refine ⟨{ toFun := fun τ ↦ (1 - (τ : ℝ)) • z' + (τ : ℝ) • z
              continuous_toFun := by fun_prop
              source' := by simp
              target' := by simp }, fun τ ↦ hseg_R1 ⟨(τ : ℝ), 1 -
                (τ : ℝ), τ.2.1, sub_nonneg.mpr τ.2.2, by ring, by
                change (τ : ℝ) • z + (1 - (τ : ℝ)) • z' = (1 - (τ : ℝ)) • z' + (τ : ℝ) • z; abel⟩⟩
  exact hj1.trans hj2


end

end Papers.arxiv_2405_21034
