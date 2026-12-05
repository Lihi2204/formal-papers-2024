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

public import Papers.arxiv_2405_21034.OrthogonalLocal

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Geometry.Polygon.Simple
import TauCeti.Topology.FilledHull

/-!
# Visibility Cuts, Pockets, and Essential Cut Foundations (Section 3)

This module defines maximal edge extensions, visibility-cut pockets, and essential cuts of a
simple orthogonal polygon (`arXiv:2405.21034`, `main.tex:56-71, 127`), establishes Hanan-grid
integrality of cut endpoints, proves the sharp `(essentialCuts P s).card + 1 ≤ P.numVertices`
cardinality bound, and proves the forward direction of Lemma 1.

## Main definitions
* `cutStart`, `cutPrev`, `cutMid`, `cutDir`, `cutMaxParam`, `cutEnd`, `cutSegment`,
  `cutFirstParam`, `cutFirstEnd`, `cutFirstSegment`: maximal edge extensions and first-hit
  crosscuts from each edge endpoint of an orthogonal simple polygon.
* `cutReachable`, `cutPocket`: the `s`-side component of `polygonRegion P \ c` and the pocket
  separated from `s` by `c`.
* `IsVisibilityCut`, `IsEssentialCut`, `essentialCuts`: visibility cuts and minimal-pocket
  essential cuts with respect to `s`.

## Main results
* `cutStart_mem_hananGridPoints`, `cutSegment_properties`: every visibility cut is axis-aligned,
  starts and ends at Hanan grid points, and begins with an interior crosscut.
* `at_most_one_visibilityCut_per_vertex`: at most one incident edge extension at any vertex is a
  visibility cut.
* `essentialCuts_card_add_one_le`: at most `P.numVertices - 1` essential cuts exist.
* `isClosed_visibilityRegion_of_isCompact`: visibility regions of compact sets are closed.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped ENNReal unitInterval

public section

/-! ### Part 2: Maximal Edge Extensions, First-Hit Crosscuts, and Hanan Integrality -/

/-- The vertex from which edge `i` is extended (`dir = true`: forward from `P (i+1)`;
`dir = false`: backward from `P i`). -/
@[expose] def cutStart (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) (dir : Bool) : ℂ :=
  if dir then P.toPolygon (finRotate P.numVertices i) else P.toPolygon i

/-- Explicit branch formula for `cutStart`. -/
theorem cutStart_eq_ite (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) (dir : Bool) :
    cutStart P i dir = if dir then P.toPolygon (finRotate P.numVertices i) else P.toPolygon i := by
  rfl

/-- The opposite endpoint of edge `i` relative to `cutStart P i dir`. -/
@[expose] def cutPrev (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) (dir : Bool) : ℂ :=
  if dir then P.toPolygon i else P.toPolygon (finRotate P.numVertices i)

/-- Explicit branch formula for `cutPrev`. -/
theorem cutPrev_eq_ite (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) (dir : Bool) :
    cutPrev P i dir = if dir then P.toPolygon i else P.toPolygon (finRotate P.numVertices i) := by
  rfl

/-- The midpoint of edge `i` of `P`. -/
@[expose] noncomputable def cutMid (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) : ℂ :=
  (1 / 2 : ℝ) • P.toPolygon i + (1 / 2 : ℝ) • P.toPolygon (finRotate P.numVertices i)

/-- Explicit midpoint formula for `cutMid`. -/
theorem cutMid_eq_midpoint (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) :
    cutMid P i =
      (1 / 2 : ℝ) • P.toPolygon i + (1 / 2 : ℝ) • P.toPolygon (finRotate P.numVertices i) := by
  rfl

/-- The unit ray direction extending edge `i` beyond `cutStart P i dir`. -/
@[expose] noncomputable def cutDir (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) (dir : Bool)
  : ℂ :=
  (cutStart P i dir - cutPrev P i dir) / (‖cutStart P i dir - cutPrev P i dir‖ : ℂ)

/-- Explicit normalized difference formula for `cutDir`. -/
theorem cutDir_eq_div (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) (dir : Bool) :
    cutDir P i dir =
      (cutStart P i dir - cutPrev P i dir) / (‖cutStart P i dir - cutPrev P i dir‖ : ℂ) := by
  rfl

/-- The maximal parameter `t ≥ 0` such that the entire ray segment `[v, v + t • d]` lies in
`polygonRegion P`. -/
@[expose] noncomputable def cutMaxParam (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) (dir : Bool)
  : ℝ :=
  sSup { t : ℝ | 0 ≤ t ∧ ∀ τ ∈ Icc 0 t, cutStart P i dir + τ • cutDir P i dir ∈ polygonRegion P }

/-- Supremum characterization of `cutMaxParam`. -/
theorem cutMaxParam_eq_sSup (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) (dir : Bool) :
    cutMaxParam P i dir =
      sSup { t : ℝ |
        0 ≤ t ∧ ∀ τ ∈ Icc 0 t, cutStart P i dir + τ • cutDir P i dir ∈ polygonRegion P } := by
  rfl

/-- The far endpoint `v + t_max • d` of the maximal extension of edge `i` in direction `dir`. -/
@[expose] noncomputable def cutEnd (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) (dir : Bool)
  : ℂ :=
  cutStart P i dir + cutMaxParam P i dir • cutDir P i dir

/-- Endpoint formula for `cutEnd`. -/
theorem cutEnd_eq_add (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) (dir : Bool) :
    cutEnd P i dir = cutStart P i dir + cutMaxParam P i dir • cutDir P i dir := by
  rfl

/-- The maximal extension segment `[cutStart, cutEnd]` inside `polygonRegion P`. -/
@[expose] noncomputable def cutSegment (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) (dir : Bool)
  : Set ℂ :=
  segment ℝ (cutStart P i dir) (cutEnd P i dir)

/-- Segment formula for `cutSegment`. -/
theorem cutSegment_eq_segment (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) (dir : Bool) :
    cutSegment P i dir = segment ℝ (cutStart P i dir) (cutEnd P i dir) := by
  rfl

/-- The first positive parameter `t > 0` where the ray `cutStart + t • cutDir` hits
`polygonBoundary P`. -/
noncomputable def cutFirstParam (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) (dir : Bool) : ℝ :=
  sInf { t : ℝ | 0 < t ∧ cutStart P i dir + t • cutDir P i dir ∈ polygonBoundary P }

/-- The first boundary hit `v + t_first • d` along the extension ray. -/
@[expose] noncomputable def cutFirstEnd (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) (dir : Bool)
  : ℂ :=
  cutStart P i dir + cutFirstParam P i dir • cutDir P i dir

/-- Endpoint formula for `cutFirstEnd`. -/
theorem cutFirstEnd_eq_add (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) (dir : Bool) :
    cutFirstEnd P i dir = cutStart P i dir + cutFirstParam P i dir • cutDir P i dir := by
  rfl

/-- The first-hit crosscut chord `[cutStart, cutFirstEnd]`. -/
@[expose] noncomputable def cutFirstSegment (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices)
  (dir : Bool) :
    Set ℂ :=
  segment ℝ (cutStart P i dir) (cutFirstEnd P i dir)

/-- Segment formula for `cutFirstSegment`. -/
theorem cutFirstSegment_eq_segment (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) (dir : Bool) :
    cutFirstSegment P i dir = segment ℝ (cutStart P i dir) (cutFirstEnd P i dir) := by
  rfl

/-- `cutDir P i dir` is a unit axis vector (`±1` or `±I`) in an orthogonal simple polygon. -/
theorem cutDir_axis_unit {P : SimplePolygon ℝ ℂ}
    (hP : IsOrthogonalPolygon P) (i : Fin P.numVertices) (dir : Bool) :
    ((cutDir P i dir).re = 0 ∧ |(cutDir P i dir).im| = 1) ∨
    (|(cutDir P i dir).re| = 1 ∧ (cutDir P i dir).im = 0) := by
  have hne : cutStart P i dir ≠ cutPrev P i dir := by
    cases dir <;> simp only [cutStart, cutPrev, Bool.false_eq_true, ↓reduceIte]
    · exact polygon_edge_endpoints_ne P i
    · exact (polygon_edge_endpoints_ne P i).symm
  have hnorm_pos : 0 < ‖cutStart P i dir - cutPrev P i dir‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hax : (cutStart P i dir).re = (cutPrev P i dir).re ∨
      (cutStart P i dir).im = (cutPrev P i dir).im := by
    cases dir <;> simp only [cutStart, cutPrev, Bool.false_eq_true, ↓reduceIte]
    · exact hP.edge_axisAligned i
    · exact (hP.edge_axisAligned i).imp Eq.symm Eq.symm
  have hdiv_re : (cutDir P i dir).re =
      ((cutStart P i dir).re - (cutPrev P i dir).re) / ‖cutStart P i dir - cutPrev P i dir‖ := by
    unfold cutDir; rw [Complex.div_ofReal_re, Complex.sub_re]
  have hdiv_im : (cutDir P i dir).im =
      ((cutStart P i dir).im - (cutPrev P i dir).im) / ‖cutStart P i dir - cutPrev P i dir‖ := by
    unfold cutDir; rw [Complex.div_ofReal_im, Complex.sub_im]
  rcases hax with hre | him
  · left
    have hnorm : ‖cutStart P i dir - cutPrev P i dir‖ =
        |(cutStart P i dir).im - (cutPrev P i dir).im| := by
      rw [← dist_eq_norm, dist_eq_l1Dist_of_axisAligned (Or.inl hre), l1Dist_eq, hre,
        sub_self, abs_zero, zero_add]
    refine ⟨by rw [hdiv_re, hre, sub_self, zero_div], ?_⟩
    rw [hdiv_im, abs_div, abs_of_pos hnorm_pos, hnorm, div_self (hnorm ▸ hnorm_pos.ne')]
  · right
    have hnorm : ‖cutStart P i dir - cutPrev P i dir‖ =
        |(cutStart P i dir).re - (cutPrev P i dir).re| := by
      rw [← dist_eq_norm, dist_eq_l1Dist_of_axisAligned (Or.inr him), l1Dist_eq, him,
        sub_self, abs_zero, add_zero]
    refine ⟨?_, by rw [hdiv_im, him, sub_self, zero_div]⟩
    rw [hdiv_re, abs_div, abs_of_pos hnorm_pos, hnorm, div_self (hnorm ▸ hnorm_pos.ne')]

/-- Every point on `cutSegment P i dir` is axis-aligned with `cutStart P i dir` and `cutEnd P i
dir`. -/
theorem isAxisAligned_cutStart_cutEnd {P : SimplePolygon ℝ ℂ}
    (hP : IsOrthogonalPolygon P) (i : Fin P.numVertices) (dir : Bool) :
    IsAxisAligned (cutStart P i dir) (cutEnd P i dir) := by
  rw [isAxisAligned_iff]
  unfold cutEnd
  rcases cutDir_axis_unit hP i dir with ⟨hre, _⟩ | ⟨_, him⟩
  · left
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, hre, mul_zero, zero_mul, sub_zero, add_zero]
  · right
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, him, mul_zero, zero_mul, add_zero]

/-- `cutStart P i dir` is a vertex of `P`, hence lies in `polygonBoundary P` and `hananGridPoints P
s`. -/
theorem cutStart_mem_polygonBoundary (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) (dir : Bool) :
    cutStart P i dir ∈ polygonBoundary P := by
  cases dir <;> simp only [cutStart, Bool.false_eq_true, ↓reduceIte]
  · exact edge_segment_subset_polygonBoundary P i (left_mem_segment ℝ _ _)
  · exact edge_segment_subset_polygonBoundary P i (right_mem_segment ℝ _ _)

/-- `cutStart P i dir` lies in `hananGridPoints P s`. -/
theorem cutStart_mem_hananGridPoints (P : SimplePolygon ℝ ℂ) (s : ℂ) (i : Fin P.numVertices)
    (dir : Bool) : cutStart P i dir ∈ hananGridPoints P s := by
  rw [mem_hananGridPoints_iff]
  cases dir <;> simp only [cutStart, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨vertex_re_mem_hananX P s i, vertex_im_mem_hananY P s i⟩
  · exact ⟨vertex_re_mem_hananX P s (finRotate P.numVertices i),
      vertex_im_mem_hananY P s (finRotate P.numVertices i)⟩

/-- Basic properties of a genuine edge-extension ray (entering `polygonInterior P` immediately
after `cutStart P i dir`): positive finite `cutFirstParam ≤ cutMaxParam`, both endpoints on
`polygonBoundary P`, `cutFirstSegment` is a genuine crosscut of `polygonInterior P`, and
`cutEnd P i dir ∈ hananGridPoints P s`. -/
theorem cutSegment_properties {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) (s : ℂ) (i : Fin P.numVertices) (dir : Bool)
    (henter : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (0 : ℝ) ε,
      cutStart P i dir + t • cutDir P i dir ∈ polygonInterior P) :
    0 < cutFirstParam P i dir ∧
    cutFirstParam P i dir ≤ cutMaxParam P i dir ∧
    cutFirstEnd P i dir ∈ polygonBoundary P ∧
    cutEnd P i dir ∈ polygonBoundary P ∧
    openSegment ℝ (cutStart P i dir) (cutFirstEnd P i dir) ⊆ polygonInterior P ∧
    cutFirstSegment P i dir ⊆ cutSegment P i dir ∧
    cutSegment P i dir ⊆ polygonRegion P ∧
    cutEnd P i dir ∈ hananGridPoints P s := by
  let v := cutStart P i dir
  let d := cutDir P i dir
  have hd_norm : ‖d‖ = 1 := by
    rcases cutDir_axis_unit hP i dir with ⟨hre, him⟩ | ⟨hre, him⟩
    · have hsq : ‖d‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre, zero_mul, zero_add, ← sq, ← sq_abs,
          him]; norm_num
      nlinarith [norm_nonneg d]
    · have hsq : ‖d‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply, him, zero_mul, add_zero, ← sq, ← sq_abs,
          hre]; norm_num
      nlinarith [norm_nonneg d]
  have hvP : v ∈ polygonRegion P :=
    polygonBoundary_subset_polygonRegion P (cutStart_mem_polygonBoundary P i dir)
  obtain ⟨ε, hε, hε_int⟩ := henter
  let Smax : Set ℝ := { t : ℝ | 0 ≤ t ∧ ∀ τ ∈ Icc 0 t, v + τ • d ∈ polygonRegion P }
  have hSmax_ne : Smax.Nonempty := ⟨0, le_rfl, fun τ hτ ↦ by
    have : τ = 0 := le_antisymm hτ.2 hτ.1
    rw [this, zero_smul, add_zero]; exact hvP⟩
  have hSmax_bdd : BddAbove Smax := by
    obtain ⟨R, hR⟩ := (isBounded_polygonRegion P).subset_closedBall v
    refine ⟨max R 0, fun t ht ↦ ?_⟩
    have hm := Metric.mem_closedBall.mp (hR (ht.2 t ⟨ht.1, le_rfl⟩))
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
      hd_norm, mul_one] at hm
    exact hm.trans (le_max_left R 0)
  have hε2_Smax : ε / 2 ∈ Smax := by
    refine ⟨by linarith, fun τ hτ ↦ ?_⟩
    rcases eq_or_lt_of_le hτ.1 with rfl | hpos
    · simpa using hvP
    · exact polygonInterior_subset_polygonRegion P (hε_int τ ⟨hpos, by linarith [hτ.2]⟩)
  have htmax_pos : 0 < cutMaxParam P i dir :=
    lt_of_lt_of_le (half_pos hε) (le_csSup hSmax_bdd hε2_Smax)
  have htmax_mem : ∀ τ ∈ Icc 0 (cutMaxParam P i dir), v + τ • d ∈ polygonRegion P := by
    intro τ hτ
    by_cases heq : τ = cutMaxParam P i dir
    · subst heq
      have hcl : v + cutMaxParam P i dir • d ∈ closure (polygonRegion P) := by
        rw [Metric.mem_closure_iff]
        intro δ hδ
        obtain ⟨t, htS, htgt⟩ :=
          exists_lt_of_lt_csSup hSmax_ne (show cutMaxParam P i dir -
            δ < cutMaxParam P i dir by linarith)
        have htle : t ≤ cutMaxParam P i dir := le_csSup hSmax_bdd htS
        refine ⟨v + t • d, htS.2 t ⟨htS.1, le_rfl⟩, ?_⟩
        rw [dist_eq_norm, show v + cutMaxParam P i dir • d - (v + t • d) =
            (cutMaxParam P i dir - t) • d by rw [add_sub_add_left_eq_sub, sub_smul],
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hd_norm, mul_one]
        linarith
      rwa [(isClosed_polygonRegion P).closure_eq] at hcl
    · have hlt : τ < cutMaxParam P i dir := lt_of_le_of_ne hτ.2 heq
      obtain ⟨t, htS, htgt⟩ := exists_lt_of_lt_csSup hSmax_ne hlt
      exact htS.2 τ ⟨hτ.1, htgt.le⟩
  have hseg_sub : cutSegment P i dir ⊆ polygonRegion P := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hzeq : a • v + b • (v + cutMaxParam P i dir • d) = v + (b * cutMaxParam P i dir) • d := by
      have ha_eq : a = 1 - b := by linarith
      subst ha_eq; simp only [Complex.real_smul]; push_cast; ring
    change a • v + b • (v + cutMaxParam P i dir • d) ∈ polygonRegion P
    rw [hzeq]
    exact htmax_mem _ ⟨mul_nonneg hb htmax_pos.le, by nlinarith⟩
  have hend_bd : cutEnd P i dir ∈ polygonBoundary P := by
    by_contra hnot
    have hint : cutEnd P i dir ∈ polygonInterior P := by
      rw [polygonInterior_eq_sdiff]; exact ⟨htmax_mem _ ⟨htmax_pos.le, le_rfl⟩, hnot⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_polygonInterior P).mem_nhds hint)
    have hmem : cutMaxParam P i dir + δ / 2 ∈ Smax := by
      refine ⟨by linarith, fun τ hτ ↦ ?_⟩
      rcases le_total τ (cutMaxParam P i dir) with hle | hge
      · exact htmax_mem τ ⟨hτ.1, hle⟩
      · apply polygonInterior_subset_polygonRegion P; apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        change ‖v + τ • d - (v + cutMaxParam P i dir • d)‖ < δ
        rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), hd_norm, mul_one]
        linarith [hτ.2]
    have hle_max : cutMaxParam P i dir + δ / 2 ≤ cutMaxParam P i dir := le_csSup hSmax_bdd hmem
    linarith
  -- First boundary hit `cutFirstParam P i dir`!
  let Sbd : Set ℝ := { t : ℝ | 0 < t ∧ v + t • d ∈ polygonBoundary P }
  have hSbd_ne : Sbd.Nonempty := ⟨cutMaxParam P i dir, htmax_pos, hend_bd⟩
  have hSbd_bdd : BddBelow Sbd := ⟨0, fun _ ht ↦ ht.1.le⟩
  have hfirst_ge_ε : ε ≤ cutFirstParam P i dir := by
    refine le_csInf hSbd_ne fun t ht ↦ ?_
    by_contra hlt; push Not at hlt
    exact (polygonInterior_eq_sdiff P ▸ hε_int t ⟨ht.1, hlt⟩).2 ht.2
  have hfirst_pos : 0 < cutFirstParam P i dir := lt_of_lt_of_le hε hfirst_ge_ε
  have hfirst_le_max : cutFirstParam P i dir ≤ cutMaxParam P i dir :=
    csInf_le hSbd_bdd ⟨htmax_pos, hend_bd⟩
  have hfirst_bd : cutFirstEnd P i dir ∈ polygonBoundary P := by
    have hcl : cutFirstEnd P i dir ∈ closure (polygonBoundary P) := by
      rw [Metric.mem_closure_iff]
      intro δ hδ
      obtain ⟨t, htS, htlt⟩ :=
        exists_lt_of_csInf_lt hSbd_ne (show cutFirstParam P i dir < cutFirstParam P i dir +
          δ by linarith)
      have htle : cutFirstParam P i dir ≤ t := csInf_le hSbd_bdd htS
      refine ⟨v + t • d, htS.2, ?_⟩
      rw [dist_eq_norm]
      change ‖v + cutFirstParam P i dir • d - (v + t • d)‖ < δ
      rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (by linarith), hd_norm, mul_one]; linarith
    have hbd_cl : IsClosed (polygonBoundary P) := by
      rw [polygonBoundary_eq_boundary]; exact P.isSimple.isJordanCurve_boundary.isClosed
    rwa [hbd_cl.closure_eq] at hcl
  have hopen_first : openSegment ℝ v (cutFirstEnd P i dir) ⊆ polygonInterior P := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hzeq : a • v + b • (v + cutFirstParam P i dir • d) =
      v + (b * cutFirstParam P i dir) • d := by
      have ha_eq : a = 1 - b := by linarith
      subst ha_eq; simp only [Complex.real_smul]; push_cast; ring
    change a • v + b • (v + cutFirstParam P i dir • d) ∈ polygonInterior P
    rw [hzeq, polygonInterior_eq_sdiff]
    have hpos : 0 < b * cutFirstParam P i dir := mul_pos hb hfirst_pos
    have hlt : b * cutFirstParam P i dir < cutFirstParam P i dir := by nlinarith
    refine ⟨htmax_mem _ ⟨hpos.le, hlt.le.trans hfirst_le_max⟩, fun hbd ↦ ?_⟩
    exact not_le.mpr hlt (csInf_le hSbd_bdd ⟨hpos, hbd⟩)
  have hfirst_sub : cutFirstSegment P i dir ⊆ cutSegment P i dir := by
    have hfirst_mem : cutFirstEnd P i dir ∈ cutSegment P i dir := by
      let α := cutFirstParam P i dir / cutMaxParam P i dir
      refine ⟨1 - α, α, sub_nonneg.mpr ((div_le_one htmax_pos).mpr hfirst_le_max),
        div_nonneg hfirst_pos.le htmax_pos.le, by ring, ?_⟩
      change (1 - α) • v + α • (v + cutMaxParam P i dir • d) = v + cutFirstParam P i dir • d
      have hne : cutMaxParam P i dir ≠ 0 := htmax_pos.ne'
      simp only [α, Complex.real_smul]; push_cast; field_simp [hne]; ring
    exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hfirst_mem
  -- Hanan-grid integrality of `cutEnd P i dir` via `strip_invariance_x` / `strip_invariance_y`!
  have hend_hanan : cutEnd P i dir ∈ hananGridPoints P s := by
    rw [mem_hananGridPoints_iff]
    have hvG := mem_hananGridPoints_iff.mp (cutStart_mem_hananGridPoints P s i dir)
    rcases cutDir_axis_unit hP i dir with ⟨hd_re, hd_im⟩ | ⟨hd_re, hd_im⟩
    · -- Vertical ray: `re = v.re ∈ hananX`; prove `im ∈ hananY` by contradiction via
      -- `strip_invariance_y`!
      have hd_re' : d.re = 0 := hd_re
      have hre_eq : (cutEnd P i dir).re = v.re := by
        change (v + cutMaxParam P i dir • d).re = v.re
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, hd_re', mul_zero, zero_mul, sub_zero, add_zero]
      refine ⟨hre_eq.symm ▸ hvG.1, ?_⟩
      by_contra hnotY
      obtain ⟨_, b0, _, hcell⟩ :=
        exists_closedHananCell_mem hP s (htmax_mem _ ⟨htmax_pos.le, le_rfl⟩)
      rw [mem_closedHananCell_iff] at hcell
      have hlo : hananYEmb P s ⟨b0.val, by omega⟩ < (cutEnd P i dir).im :=
        lt_of_le_of_ne hcell.2.2.1 fun h ↦ hnotY (h ▸ hananYEmb_mem P s _)
      have hhi : (cutEnd P i dir).im < hananYEmb P s ⟨b0.val + 1, by omega⟩ :=
        lt_of_le_of_ne hcell.2.2.2 fun h ↦ hnotY (h ▸ hananYEmb_mem P s _)
      let δ := min ((cutEnd P i dir).im - hananYEmb P s ⟨b0.val, by omega⟩)
        (hananYEmb P s ⟨b0.val + 1, by omega⟩ - (cutEnd P i dir).im)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have hmem : cutMaxParam P i dir + δ / 2 ∈ Smax := by
        refine ⟨by linarith, fun τ hτ ↦ ?_⟩
        rcases le_total τ (cutMaxParam P i dir) with hle | hge
        · exact htmax_mem τ ⟨hτ.1, hle⟩
        · have hpt_eq : v + τ • d =
          ⟨(cutEnd P i dir).re, (cutEnd P i dir).im + (τ - cutMaxParam P i dir) * d.im⟩ := by
            apply Complex.ext
            · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, hd_re', mul_zero, zero_mul, sub_zero, add_zero, hre_eq]
            · change (v + τ • d).im =
              (v + cutMaxParam P i dir • d).im + (τ - cutMaxParam P i dir) * d.im
              simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, add_zero]; ring
          rw [hpt_eq]
          have habs : |(τ - cutMaxParam P i dir) * d.im| ≤ δ / 2 := by
            rw [abs_mul, hd_im, mul_one, abs_of_nonneg (by linarith)]; linarith [hτ.2]
          have h1 : hananYEmb P s ⟨b0.val, by omega⟩ ≤
            (cutEnd P i dir).im + (τ - cutMaxParam P i dir) * d.im := by
            linarith [(abs_le.mp habs).1, min_le_left ((cutEnd P i dir).im -
              hananYEmb P s ⟨b0.val, by omega⟩)
              (hananYEmb P s ⟨b0.val + 1, by omega⟩ - (cutEnd P i dir).im)]
          have h2 : (cutEnd P i dir).im + (τ - cutMaxParam P i dir) * d.im ≤
            hananYEmb P s ⟨b0.val + 1, by omega⟩ := by
            linarith [(abs_le.mp habs).2, min_le_right ((cutEnd P i dir).im -
              hananYEmb P s ⟨b0.val, by omega⟩)
              (hananYEmb P s ⟨b0.val + 1, by omega⟩ - (cutEnd P i dir).im)]
          exact strip_invariance_y hP s b0 (htmax_mem _ ⟨htmax_pos.le, le_rfl⟩) hlo hhi _ h1 h2
      have hle_max : cutMaxParam P i dir + δ / 2 ≤ cutMaxParam P i dir := le_csSup hSmax_bdd hmem
      linarith
    · -- Horizontal ray: symmetric via `strip_invariance_x`!
      have hd_im' : d.im = 0 := hd_im
      have him_eq : (cutEnd P i dir).im = v.im := by
        change (v + cutMaxParam P i dir • d).im = v.im
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, hd_im', mul_zero, zero_mul, add_zero]
      refine ⟨?_, him_eq.symm ▸ hvG.2⟩
      by_contra hnotX
      obtain ⟨a0, _, _, hcell⟩ :=
        exists_closedHananCell_mem hP s (htmax_mem _ ⟨htmax_pos.le, le_rfl⟩)
      rw [mem_closedHananCell_iff] at hcell
      have hlo : hananXEmb P s ⟨a0.val, by omega⟩ < (cutEnd P i dir).re :=
        lt_of_le_of_ne hcell.1 fun h ↦ hnotX (h ▸ hananXEmb_mem P s _)
      have hhi : (cutEnd P i dir).re < hananXEmb P s ⟨a0.val + 1, by omega⟩ :=
        lt_of_le_of_ne hcell.2.1 fun h ↦ hnotX (h ▸ hananXEmb_mem P s _)
      let δ := min ((cutEnd P i dir).re - hananXEmb P s ⟨a0.val, by omega⟩)
        (hananXEmb P s ⟨a0.val + 1, by omega⟩ - (cutEnd P i dir).re)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have hmem : cutMaxParam P i dir + δ / 2 ∈ Smax := by
        refine ⟨by linarith, fun τ hτ ↦ ?_⟩
        rcases le_total τ (cutMaxParam P i dir) with hle | hge
        · exact htmax_mem τ ⟨hτ.1, hle⟩
        · have hpt_eq : v + τ • d =
          ⟨(cutEnd P i dir).re + (τ - cutMaxParam P i dir) * d.re, (cutEnd P i dir).im⟩ := by
            apply Complex.ext
            · change (v + τ • d).re =
              (v + cutMaxParam P i dir • d).re + (τ - cutMaxParam P i dir) * d.re
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero]; ring
            · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, hd_im', mul_zero, zero_mul, add_zero, him_eq]
          rw [hpt_eq]
          have habs : |(τ - cutMaxParam P i dir) * d.re| ≤ δ / 2 := by
            rw [abs_mul, hd_re, mul_one, abs_of_nonneg (by linarith)]; linarith [hτ.2]
          have h1 : hananXEmb P s ⟨a0.val, by omega⟩ ≤
            (cutEnd P i dir).re + (τ - cutMaxParam P i dir) * d.re := by
            linarith [(abs_le.mp habs).1, min_le_left ((cutEnd P i dir).re -
              hananXEmb P s ⟨a0.val, by omega⟩)
              (hananXEmb P s ⟨a0.val + 1, by omega⟩ - (cutEnd P i dir).re)]
          have h2 : (cutEnd P i dir).re + (τ - cutMaxParam P i dir) * d.re ≤
            hananXEmb P s ⟨a0.val + 1, by omega⟩ := by
            linarith [(abs_le.mp habs).2, min_le_right ((cutEnd P i dir).re -
              hananXEmb P s ⟨a0.val, by omega⟩)
              (hananXEmb P s ⟨a0.val + 1, by omega⟩ - (cutEnd P i dir).re)]
          exact strip_invariance_x hP s a0 (htmax_mem _ ⟨htmax_pos.le, le_rfl⟩) hlo hhi _ h1 h2
      have hle_max : cutMaxParam P i dir + δ / 2 ≤ cutMaxParam P i dir := le_csSup hSmax_bdd hmem
      linarith
  exact ⟨hfirst_pos, hfirst_le_max, hfirst_bd, hend_bd, hopen_first, hfirst_sub, hseg_sub,
    hend_hanan⟩

/-! ### Part 3: Pockets, Visibility Cuts, Essential Cuts, and Cardinality Bound -/

/-- The `s`-side component of `polygonRegion P \ c`: all points of `polygonRegion P \ c` joined to
`s` by a continuous path inside `polygonRegion P \ c`. -/
@[expose] noncomputable def cutReachable (P : SimplePolygon ℝ ℂ) (s : ℂ) (c : Set ℂ) : Set ℂ :=
  { z ∈ polygonRegion P \ c | JoinedIn (polygonRegion P \ c) s z }

/-- The **pocket** induced by a chord `c` with respect to `s`: all points of `polygonRegion P`
separated from `s` by `c` (including `c` itself). -/
@[expose] noncomputable def cutPocket (P : SimplePolygon ℝ ℂ) (s : ℂ) (c : Set ℂ) : Set ℂ :=
  polygonRegion P \ cutReachable P s c

/-- Any chord `c ⊆ polygonRegion P` is contained in its own pocket `cutPocket P s c`. -/
theorem subset_cutPocket {P : SimplePolygon ℝ ℂ} {s : ℂ} {c : Set ℂ}
    (hc : c ⊆ polygonRegion P) : c ⊆ cutPocket P s c := fun _ hz ↦
  ⟨hc hz, fun hr ↦ hr.1.2 hz⟩

/-- When `s ∈ polygonRegion P \ c`, `s` lies in `cutReachable P s c` and not in `cutPocket P s c`.
-/
theorem notMem_cutPocket_self {P : SimplePolygon ℝ ℂ} {s : ℂ} {c : Set ℂ}
    (hs : s ∈ polygonRegion P) (hnc : s ∉ c) : s ∉ cutPocket P s c := fun hp ↦
  hp.2 ⟨⟨hs, hnc⟩, JoinedIn.refl ⟨hs, hnc⟩⟩

/-- Any path-connected set `X ⊆ polygonRegion P` containing `s` and disjoint from `c` lies inside
`cutReachable P s c`, hence is disjoint from `cutPocket P s c`. -/
theorem disjoint_cutPocket_of_isPathConnected {P : SimplePolygon ℝ ℂ} {s : ℂ} {c X : Set ℂ}
    (hXsub : X ⊆ polygonRegion P) (hXconn : IsPathConnected X) (hsX : s ∈ X)
    (hdisj : Disjoint X c) : Disjoint X (cutPocket P s c) := by
  refine Set.disjoint_left.mpr fun z hzX hzP ↦ hzP.2 ?_
  have hXdiff : X ⊆ polygonRegion P \ c := fun w hw ↦ ⟨hXsub hw, Set.disjoint_left.mp hdisj hw⟩
  exact ⟨hXdiff hzX, (hXconn.joinedIn s hsX z hzX).mono hXdiff⟩

/-- A **visibility cut** with respect to `s` (`main.tex:56`): an edge extension `(i, dir)` that
enters `polygonInterior P` at `cutStart P i dir` (hence `cutStart` is a reflex vertex), avoids `s`,
and places the edge midpoint `cutMid P i` inside `cutPocket P s (cutSegment P i dir)`. -/
@[expose] def IsVisibilityCut (P : SimplePolygon ℝ ℂ) (s : ℂ) (i : Fin P.numVertices) (dir : Bool)
  : Prop :=
  (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (0 : ℝ) ε,
    cutStart P i dir + t • cutDir P i dir ∈ polygonInterior P) ∧
  s ∉ cutSegment P i dir ∧
  cutMid P i ∈ cutPocket P s (cutSegment P i dir)

/-- An **essential cut** (`main.tex:56`): a visibility cut whose pocket does not strictly contain
the pocket of any other visibility cut. -/
@[expose] def IsEssentialCut (P : SimplePolygon ℝ ℂ) (s : ℂ) (i : Fin P.numVertices) (dir : Bool)
  : Prop :=
  IsVisibilityCut P s i dir ∧
  ∀ i' dir', IsVisibilityCut P s i' dir' →
    cutPocket P s (cutSegment P i' dir') ⊆ cutPocket P s (cutSegment P i dir) →
    cutPocket P s (cutSegment P i' dir') = cutPocket P s (cutSegment P i dir)

/-- Every visibility cut contains the pocket of some essential cut (`main.tex:56`). -/
theorem exists_essentialCut_pocket_subset {P : SimplePolygon ℝ ℂ} {s : ℂ}
    {i : Fin P.numVertices} {dir : Bool} (hvis : IsVisibilityCut P s i dir) :
    ∃ i' dir', IsEssentialCut P s i' dir' ∧
      cutPocket P s (cutSegment P i' dir') ⊆ cutPocket P s (cutSegment P i dir) := by
  classical
  -- Count how many visibility-cut pockets are strictly contained in `cutPocket P s (cutSegment P i
  -- dir)`.
  let visSet : Finset (Fin P.numVertices × Bool) :=
    Finset.univ.filter fun c ↦ IsVisibilityCut P s c.1 c.2
  let score (c : Fin P.numVertices × Bool) : ℕ :=
    (visSet.filter fun c' ↦ cutPocket P s (cutSegment P c'.1 c'.2) ⊂
      cutPocket P s (cutSegment P c.1 c.2)).card
  suffices h : ∀ n : ℕ, ∀ c ∈ visSet, score c = n →
      ∃ c' ∈ visSet, IsEssentialCut P s c'.1 c'.2 ∧
        cutPocket P s (cutSegment P c'.1 c'.2) ⊆ cutPocket P s (cutSegment P c.1 c.2) by
    obtain ⟨c', _, hess, hsub⟩ := h (score (i, dir)) (i, dir)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvis⟩) rfl
    exact ⟨c'.1, c'.2, hess, hsub⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hc hsc
    have hc_vis : IsVisibilityCut P s c.1 c.2 := (Finset.mem_filter.mp hc).2
    by_cases hex : ∃ c' ∈ visSet, cutPocket P s (cutSegment P c'.1 c'.2) ⊂
        cutPocket P s (cutSegment P c.1 c.2)
    · obtain ⟨c', hc', hss⟩ := hex
      have hlt : score c' < score c := by
        refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
        · obtain ⟨hx_v, hx_ss⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hx_v, hx_ss.trans hss⟩
        · have hc'_in : c' ∈ visSet.filter fun x ↦ cutPocket P s (cutSegment P x.1 x.2) ⊂
              cutPocket P s (cutSegment P c.1 c.2) := Finset.mem_filter.mpr ⟨hc', hss⟩
          exact (ssubset_irrefl _) (Finset.mem_filter.mp (hsub hc'_in)).2
      obtain ⟨c'', hc''v, hess, hsub''⟩ := ih (score c') (hsc ▸ hlt) c' hc' rfl
      exact ⟨c'', hc''v, hess, hsub''.trans hss.subset⟩
    · refine ⟨c, hc, ⟨hc_vis, fun i' dir' hvis' hsub' ↦ ?_⟩, subset_rfl⟩
      by_contra hne
      exact hex ⟨(i', dir'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvis'⟩,
        ssubset_iff_subset_ne.mpr ⟨hsub', hne⟩⟩

/-- Canonical deduplicated `Finset` of essential cuts (one representative per distinct essential
pocket). -/
noncomputable def essentialCuts (P : SimplePolygon ℝ ℂ) (s : ℂ) :
    Finset (Fin P.numVertices × Bool) := by
  classical
  let allEss : Finset (Fin P.numVertices × Bool) :=
    Finset.univ.filter fun c ↦ IsEssentialCut P s c.1 c.2
  let pockets : Finset (Set ℂ) := allEss.image fun c ↦ cutPocket P s (cutSegment P c.1 c.2)
  exact pockets.attach.image fun p ↦
    Classical.choose (Finset.mem_image.mp p.2)

/-- Every element of `essentialCuts P s` is an essential cut. -/
theorem isEssentialCut_of_mem_essentialCuts {P : SimplePolygon ℝ ℂ} {s : ℂ}
    {c : Fin P.numVertices × Bool} (hc : c ∈ essentialCuts P s) :
    IsEssentialCut P s c.1 c.2 := by
  classical
  unfold essentialCuts at hc
  obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hc
  have hspec := Classical.choose_spec (Finset.mem_image.mp hp)
  exact (Finset.mem_filter.mp hspec.1).2

/-- Every visibility cut's pocket contains the pocket of some member of `essentialCuts P s`. -/
theorem exists_mem_essentialCuts_pocket_subset {P : SimplePolygon ℝ ℂ} {s : ℂ}
    {i : Fin P.numVertices} {dir : Bool} (hvis : IsVisibilityCut P s i dir) :
    ∃ c ∈ essentialCuts P s,
      cutPocket P s (cutSegment P c.1 c.2) ⊆ cutPocket P s (cutSegment P i dir) := by
  classical
  obtain ⟨i', dir', hess', hsub'⟩ := exists_essentialCut_pocket_subset hvis
  let allEss : Finset (Fin P.numVertices × Bool) :=
    Finset.univ.filter fun c ↦ IsEssentialCut P s c.1 c.2
  let pockets : Finset (Set ℂ) := allEss.image fun c ↦ cutPocket P s (cutSegment P c.1 c.2)
  have hp_mem : cutPocket P s (cutSegment P i' dir') ∈ pockets :=
    Finset.mem_image.mpr ⟨(i', dir'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hess'⟩, rfl⟩
  let c := Classical.choose (Finset.mem_image.mp hp_mem)
  have hc_spec := Classical.choose_spec (Finset.mem_image.mp hp_mem)
  have hc_in : c ∈ essentialCuts P s := by
    unfold essentialCuts
    exact Finset.mem_image.mpr ⟨⟨_, hp_mem⟩, Finset.mem_attach _ _, rfl⟩
  exact ⟨c, hc_in, hc_spec.2.symm ▸ hsub'⟩

/-- Distinct elements of `essentialCuts P s` have distinct pockets. -/
theorem essentialCuts_pockets_inj {P : SimplePolygon ℝ ℂ} {s : ℂ}
    {c₁ c₂ : Fin P.numVertices × Bool} (h₁ : c₁ ∈ essentialCuts P s) (h₂ : c₂ ∈ essentialCuts P s)
    (heq : cutPocket P s (cutSegment P c₁.1 c₁.2) = cutPocket P s (cutSegment P c₂.1 c₂.2)) :
    c₁ = c₂ := by
  classical
  unfold essentialCuts at h₁ h₂
  obtain ⟨⟨p₁, hp₁⟩, _, rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨⟨p₂, hp₂⟩, _, rfl⟩ := Finset.mem_image.mp h₂
  have h1 := (Classical.choose_spec (Finset.mem_image.mp hp₁)).2
  have h2 := (Classical.choose_spec (Finset.mem_image.mp hp₂)).2
  have hp : p₁ = p₂ := h1.symm.trans (heq.trans h2)
  subst hp; rfl

end

end Papers.arxiv_2405_21034
