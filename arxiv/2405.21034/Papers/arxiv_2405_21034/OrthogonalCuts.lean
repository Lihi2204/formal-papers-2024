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

public import Papers.arxiv_2405_21034.OrthogonalCutsBase

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Geometry.Polygon.Simple
import TauCeti.Topology.FilledHull

/-!
# Essential-Cut Cardinality Bound and Closed Visibility Regions (Section 3)

This module proves that at most one incident edge extension at any vertex of a simple orthogonal
polygon is a visibility cut, establishes the sharp `(essentialCuts P s).card + 1 ≤ P.numVertices`
cardinality bound (`arXiv:2405.21034`, `main.tex:127`), and proves closedness of visibility regions
of compact subsets.

## Main results
* `at_most_one_visibilityCut_per_vertex`: at most one incident edge extension at any vertex is a
  visibility cut.
* `essentialCuts_card_add_one_le`: at most `P.numVertices - 1` essential cuts exist.
* `isClosed_visibilityRegion_of_isCompact`: visibility regions of compact sets are closed.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped ENNReal unitInterval

public section

private lemma reflex_cuts_cannot_both_be_visibility {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s v : ℂ} (hs : s ∈ polygonRegion P)
      (hv_bd : v ∈ polygonBoundary P)
    {sx sy r : ℝ} (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) (hr : 0 < r)
    (hrays_bd : ∀ t ∈ Ioo 0 r,
      (⟨v.re + t * sx, v.im⟩ : ℂ) ∈ polygonBoundary P ∧
      (⟨v.re, v.im + t * sy⟩ : ℂ) ∈ polygonBoundary P)
    (hreflex :
      Disjoint { w ∈ ball v r | 0 < sx * (w.re - v.re) ∧
        0 < sy * (w.im - v.im) } (polygonRegion P) ∧
      { w ∈ ball v r | sx * (w.re - v.re) < 0 ∨ sy * (w.im - v.im) < 0 } ⊆ polygonInterior P)
    (jH jV : Fin P.numVertices) (bH bV : Bool)
    (hvH : cutStart P jH bH = v) (hvV : cutStart P jV bV = v)
    (hdH : cutDir P jH bH = ⟨-sx, 0⟩) (hdV : cutDir P jV bV = ⟨0, -sy⟩)
    (hvisH : IsVisibilityCut P s jH bH) (hvisV : IsVisibilityCut P s jV bV) : False := by
  have hsx_sq : sx * sx = 1 := by rcases hsx with h | h <;> simp [h]
  have hsy_sq : sy * sy = 1 := by rcases hsy with h | h <;> simp [h]
  obtain ⟨hfH_pos, _, hfH_bd, _, hfH_open, hfH_sub, _, _⟩ :=
    cutSegment_properties hP s jH bH hvisH.1
  obtain ⟨hfV_pos, _, hfV_bd, _, hfV_open, hfV_sub, _, _⟩ :=
    cutSegment_properties hP s jV bV hvisV.1
  let WH := segment ℝ v (cutFirstEnd P jH bH)
  let WV := segment ℝ v (cutFirstEnd P jV bV)
  have hWH_eq : WH = cutFirstSegment P jH bH := by simp [WH, cutFirstSegment_eq_segment, hvH]
  have hWV_eq : WV = cutFirstSegment P jV bV := by simp [WV, cutFirstSegment_eq_segment, hvV]
  let δ' : ℝ := min (r / 4) (min (cutFirstParam P jH bH / 4) (cutFirstParam P jV bV / 4))
  have hδ' : 0 < δ' := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hmV_in_WV : (⟨v.re, v.im - δ' * sy⟩ : ℂ) ∈ openSegment ℝ v (cutFirstEnd P jV bV) := by
    let b := δ' / cutFirstParam P jV bV
    have hδV : δ' ≤ cutFirstParam P jV bV / 4 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨1 - b, b, by dsimp only [b]; rw [sub_pos, div_lt_one hfV_pos]; linarith,
      div_pos hδ' hfV_pos, by ring, ?_⟩
    rw [cutFirstEnd_eq_add]
    rw [hvV, hdV]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]; ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, add_zero, b]
      field_simp [hfV_pos.ne']; ring
  have hmH_in_WH : (⟨v.re - δ' * sx, v.im⟩ : ℂ) ∈ openSegment ℝ v (cutFirstEnd P jH bH) := by
    let b := δ' / cutFirstParam P jH bH
    have hδH : δ' ≤ cutFirstParam P jH bH / 4 := (min_le_right _ _).trans (min_le_left _ _)
    refine ⟨1 - b, b, by dsimp only [b]; rw [sub_pos, div_lt_one hfH_pos]; linarith,
      div_pos hδ' hfH_pos, by ring, ?_⟩
    rw [cutFirstEnd_eq_add]
    rw [hvH, hdH]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, b]
      field_simp [hfH_pos.ne']; ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, add_zero]; ring
  let CH := cutSegment P jH bH
  let CV := cutSegment P jV bV
  have hCH_sub : CH ⊆ polygonRegion P := (cutSegment_properties hP s jH bH hvisH.1).2.2.2.2.2.2.1
  have hCV_sub : CV ⊆ polygonRegion P := (cutSegment_properties hP s jV bV hvisV.1).2.2.2.2.2.2.1
  have hCH_coords : ∀ z ∈ CH, z.im = v.im ∧ sx * (z.re - v.re) ≤ 0 := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have ha_eq : a = 1 - b := by linarith
    subst ha_eq
    rw [cutEnd_eq_add]
    have hmp : 0 < cutMaxParam P jH bH := lt_of_lt_of_le hfH_pos
      (cutSegment_properties hP s jH bH hvisH.1).2.1
    rw [hvH, hdH]
    constructor
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, add_zero]; ring
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hrew : sx * ((1 - b) * v.re + b * (v.re + cutMaxParam P jH bH * -sx) - v.re) =
          -(b * cutMaxParam P jH bH) * (sx * sx) := by ring
      rw [hrew, hsx_sq]; nlinarith
  have hCV_coords : ∀ z ∈ CV, z.re = v.re ∧ sy * (z.im - v.im) ≤ 0 := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have ha_eq : a = 1 - b := by linarith
    subst ha_eq
    rw [cutEnd_eq_add]
    have hmp : 0 < cutMaxParam P jV bV := lt_of_lt_of_le hfV_pos
      (cutSegment_properties hP s jV bV hvisV.1).2.1
    rw [hvV, hdV]
    constructor
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]; ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      have hrew : sy * ((1 - b) * v.im + b * (v.im + cutMaxParam P jV bV * -sy) - v.im) =
          -(b * cutMaxParam P jV bV) * (sy * sy) := by ring
      rw [hrew, hsy_sq]; nlinarith
  have hCH_inter_CV : CH ∩ CV ⊆ {v} := fun z ⟨hzH, hzV⟩ ↦ by
    rw [mem_singleton_iff]; exact Complex.ext (hCV_coords z hzV).1 (hCH_coords z hzH).1
  -- Helper: connect `midH` to `cutMid P jV` in `P \ CV`, and `midV` to `cutMid P jH` in `P \ CH`!
  have hjoin_seg : ∀ (S : Set ℂ) (a b : ℂ), segment ℝ a b ⊆ S → JoinedIn S a b := fun S a b hsub ↦
    ⟨{ toFun := fun τ ↦ (1 - (τ : ℝ)) • a + (τ : ℝ) • b
       continuous_toFun := by fun_prop
       source' := by simp
       target' := by simp },
      fun τ ↦ hsub ⟨1 - (τ : ℝ), (τ : ℝ), sub_nonneg.mpr τ.2.2, τ.2.1, by ring, rfl⟩⟩
  have hmidH_to_mV : JoinedIn (polygonRegion P \ CV) ⟨v.re - δ' * sx, v.im⟩ (cutMid P jV) := by
    -- Path: `⟨v.re - δ'*sx, v.im⟩ → q_y → ⟨v.re, v.im + δ'*sy⟩ → cutMid P jV`!
    -- Wait: check `cutPrev P jV bV` is along `+sy` from `v`, so `cutMid P jV` has `re = v.re` and
    -- `sy*(im - v.im) > 0`!
    have hprevV_eq : cutPrev P jV bV =
      ⟨v.re, v.im + ‖cutStart P jV bV - cutPrev P jV bV‖ * sy⟩ := by
      have hne : cutStart P jV bV ≠ cutPrev P jV bV := by
        cases bV <;> simp only [cutStart_eq_ite, cutPrev_eq_ite, Bool.false_eq_true, ↓reduceIte]
        · exact polygon_edge_endpoints_ne P jV
        · exact (polygon_edge_endpoints_ne P jV).symm
      have hnp : (‖cutStart P jV bV - cutPrev P jV bV‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
      have hmul : cutStart P jV bV - cutPrev P jV bV =
          (‖cutStart P jV bV - cutPrev P jV bV‖ : ℂ) * cutDir P jV bV := by
        rw [cutDir_eq_div]; exact (mul_div_cancel₀ _ hnp).symm
      rw [hdV] at hmul
      rw [hvV]
      apply Complex.ext
      · have := congrArg Complex.re hmul
        rw [hvV] at this
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, zero_mul, sub_zero] at this; linarith
      · have := congrArg Complex.im hmul
        rw [hvV] at this
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, add_zero] at this; linarith
    have hlenV_pos : 0 < ‖cutStart P jV bV - cutPrev P jV bV‖ := by
      refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
      cases bV <;> simp only [cutStart_eq_ite, cutPrev_eq_ite, Bool.false_eq_true, ↓reduceIte]
      · exact polygon_edge_endpoints_ne P jV
      · exact (polygon_edge_endpoints_ne P jV).symm
    let εV : ℝ := min δ' (‖cutStart P jV bV - cutPrev P jV bV‖ / 2)
    have hεV_pos : 0 < εV := lt_min hδ' (half_pos hlenV_pos)
    let p1 : ℂ := ⟨v.re - δ' * sx, v.im⟩
    let p2 : ℂ := ⟨v.re - δ' * sx, v.im + εV * sy⟩
    let p3 : ℂ := ⟨v.re, v.im + εV * sy⟩
    have hp1_ball : p1 ∈ ball v r := by
      rw [Metric.mem_ball, dist_eq_norm, show p1 - v =
        ((-(δ' * sx) : ℝ) : ℂ) by apply Complex.ext <;> simp [p1],
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hδ',
        show |sx| = 1 by rcases hsx with h | h <;> simp [h], mul_one]
      have hδ'r : δ' ≤ r / 4 := min_le_left _ _; linarith
    have hp2_ball : p2 ∈ ball v r := by
      rw [Metric.mem_ball, dist_eq_norm, show p2 - v =
        ⟨-(δ' * sx), εV * sy⟩ by apply Complex.ext <;> simp [p2]]
      have hsq : ‖(⟨-(δ' * sx), εV * sy⟩ : ℂ)‖ ^ 2 = δ' ^ 2 + εV ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp only
        have : -(δ' * sx) * -(δ' * sx) + εV * sy * (εV * sy) =
          δ' ^ 2 * (sx * sx) + εV ^ 2 * (sy * sy) := by ring
        rw [this, hsx_sq, hsy_sq]; ring
      have h1 : δ' ≤ r / 4 := min_le_left _ _
      have h2 : εV ≤ δ' := min_le_left _ _
      nlinarith [norm_nonneg (⟨-(δ' * sx), εV * sy⟩ : ℂ)]
    have hp3_ball : p3 ∈ ball v r := by
      rw [Metric.mem_ball, dist_eq_norm, show p3 - v =
        ((εV * sy : ℝ) : ℂ) * Complex.I by apply Complex.ext <;> simp [p3],
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos hεV_pos, show |sy| = 1 by rcases hsy with h | h <;> simp [h], mul_one]
      have h1 : δ' ≤ r / 4 := min_le_left _ _
      have h2 : εV ≤ δ' := min_le_left _ _; linarith
    have hj12 : JoinedIn (polygonRegion P \ CV) p1 p2 := hjoin_seg _ _ _ fun z hz ↦ by
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have hre : (a • p1 + b • p2).re = v.re - δ' * sx := by
        simp only [p1, p2, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]; linear_combination (v.re - δ' * sx) * hab
      have hneg : sx * ((a • p1 + b • p2).re - v.re) < 0 := by
        rw [hre, show sx * (v.re - δ' * sx - v.re) = -δ' * (sx * sx) by ring, hsx_sq]; linarith
      refine ⟨polygonInterior_subset_polygonRegion P (hreflex.2
        ⟨(convex_ball v r).segment_subset hp1_ball hp2_ball ⟨a, b, ha, hb, hab, rfl⟩, Or.inl hneg⟩),
        fun hCV ↦ by
          have := (hCV_coords _ hCV).1
          rw [this, sub_self, mul_zero] at hneg
          exact lt_irrefl 0 hneg⟩
    have hj23 : JoinedIn (polygonRegion P \ CV) p2 p3 := hjoin_seg _ _ _ fun z hz ↦ by
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have him : (a • p2 + b • p3).im = v.im + εV * sy := by
        simp only [p2, p3, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]; linear_combination (v.im + εV * sy) * hab
      have hpos_im : 0 < sy * ((a • p2 + b • p3).im - v.im) := by
        rw [him, show sy * (v.im + εV * sy - v.im) = εV * (sy * sy) by ring, hsy_sq]; linarith
      refine ⟨?_, fun hCV ↦ by have := (hCV_coords _ hCV).2; linarith⟩
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simp only [zero_smul, one_smul, zero_add]
        exact polygonBoundary_subset_polygonRegion P
          (hrays_bd εV ⟨hεV_pos, by
            have h1 : δ' ≤ r / 4 := min_le_left _ _
            have h2 : εV ≤ δ' := min_le_left _ _
            linarith⟩).2
      · have hre : (a • p2 + b • p3).re - v.re = -(a * δ') * sx := by
          simp only [p2, p3, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]; linear_combination v.re * hab
        have hneg : sx * ((a • p2 + b • p3).re - v.re) < 0 := by
          rw [hre, show sx * (-(a * δ') * sx) = -(a * δ') * (sx * sx) by ring, hsx_sq]; nlinarith
        exact polygonInterior_subset_polygonRegion P (hreflex.2
          ⟨(convex_ball v r).segment_subset hp2_ball hp3_ball ⟨a, b, ha, hb, hab, rfl⟩,
            Or.inl hneg⟩)
    have hj3m : JoinedIn (polygonRegion P \ CV) p3 (cutMid P jV) := hjoin_seg _ _ _ fun z hz ↦ by
      have hmid_eq : cutMid P jV = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • cutPrev P jV bV := by
        rw [← hvV]
        cases bV <;> simp [cutMid_eq_midpoint, cutStart_eq_ite, cutPrev_eq_ite, add_comm]
      have hp3_edge : p3 ∈ segment ℝ v (cutPrev P jV bV) := by
        let α := εV / ‖cutStart P jV bV - cutPrev P jV bV‖
        have hα1 : α ≤ 1 := (div_le_one hlenV_pos).mpr ((min_le_right _ _).trans (by linarith))
        refine ⟨1 - α, α, by linarith, div_nonneg hεV_pos.le hlenV_pos.le, by ring, ?_⟩
        rw [hprevV_eq]; apply Complex.ext
        · simp only [p3, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]; ring
        · simp only [p3, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, α]
          field_simp [hlenV_pos.ne']; ring
      have hmid_edge : cutMid P jV ∈ segment ℝ v (cutPrev P jV bV) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid_eq.symm⟩
      have hedge_sub : segment ℝ v (cutPrev P jV bV) ⊆ polygonRegion P := by
        have hseg_eq' : segment ℝ v (cutPrev P jV bV) =
            segment ℝ (P.toPolygon jV) (P.toPolygon (finRotate P.numVertices jV)) := by
          cases bV
          · simp only [cutPrev_eq_ite, Bool.false_eq_true, ↓reduceIte]; rw [← hvV]; rfl
          · simp only [cutPrev_eq_ite, ↓reduceIte]; rw [← hvV, segment_symm]; rfl
        rw [hseg_eq']
        exact
          (edge_segment_subset_polygonBoundary P jV).trans (polygonBoundary_subset_polygonRegion P)
      refine ⟨((convex_segment _ _).segment_subset hp3_edge hmid_edge).trans hedge_sub hz,
        fun hCV ↦ ?_⟩
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have hmid_im : (cutMid P jV).im - v.im = (‖cutStart P jV bV - cutPrev P jV bV‖ / 2) * sy := by
        conv_lhs => rw [hmid_eq, hprevV_eq]
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]; ring
      have hzim : (a • p3 + b • cutMid P jV).im - v.im =
          (a * εV + b * (‖cutStart P jV bV - cutPrev P jV bV‖ / 2)) * sy := by
        simp only [p3, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        linear_combination b * hmid_im + v.im * hab
      have hpos_im : 0 < sy * ((a • p3 + b • cutMid P jV).im - v.im) := by
        rw [hzim, show sy * ((a * εV + b * (‖cutStart P jV bV - cutPrev P jV bV‖ / 2)) * sy) =
          (a * εV + b * (‖cutStart P jV bV - cutPrev P jV bV‖ / 2)) * (sy * sy) by ring, hsy_sq]
        have hε_le : εV ≤ ‖cutStart P jV bV - cutPrev P jV bV‖ / 2 := min_le_right _ _
        nlinarith
      linarith [(hCV_coords _ hCV).2]
    exact (hj12.trans hj23).trans hj3m
  -- Symmetric helper: connect `midV` to `cutMid P jH` in `P \ CH`!
  have hmidV_to_mH : JoinedIn (polygonRegion P \ CH) ⟨v.re, v.im - δ' * sy⟩ (cutMid P jH) := by
    have hprevH_eq : cutPrev P jH bH =
      ⟨v.re + ‖cutStart P jH bH - cutPrev P jH bH‖ * sx, v.im⟩ := by
      have hne : cutStart P jH bH ≠ cutPrev P jH bH := by
        cases bH <;> simp only [cutStart_eq_ite, cutPrev_eq_ite, Bool.false_eq_true, ↓reduceIte]
        · exact polygon_edge_endpoints_ne P jH
        · exact (polygon_edge_endpoints_ne P jH).symm
      have hnp : (‖cutStart P jH bH - cutPrev P jH bH‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
      have hmul : cutStart P jH bH - cutPrev P jH bH =
          (‖cutStart P jH bH - cutPrev P jH bH‖ : ℂ) * cutDir P jH bH := by
        rw [cutDir_eq_div]; exact (mul_div_cancel₀ _ hnp).symm
      rw [hdH] at hmul
      rw [hvH]
      apply Complex.ext
      · have := congrArg Complex.re hmul
        rw [hvH] at this
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero] at this; linarith
      · have := congrArg Complex.im hmul
        rw [hvH] at this
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, zero_mul, add_zero] at this; linarith
    have hlenH_pos : 0 < ‖cutStart P jH bH - cutPrev P jH bH‖ := by
      refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
      cases bH <;> simp only [cutStart_eq_ite, cutPrev_eq_ite, Bool.false_eq_true, ↓reduceIte]
      · exact polygon_edge_endpoints_ne P jH
      · exact (polygon_edge_endpoints_ne P jH).symm
    let εH : ℝ := min δ' (‖cutStart P jH bH - cutPrev P jH bH‖ / 2)
    have hεH_pos : 0 < εH := lt_min hδ' (half_pos hlenH_pos)
    let p1 : ℂ := ⟨v.re, v.im - δ' * sy⟩
    let p2 : ℂ := ⟨v.re + εH * sx, v.im - δ' * sy⟩
    let p3 : ℂ := ⟨v.re + εH * sx, v.im⟩
    have hp1_ball : p1 ∈ ball v r := by
      rw [Metric.mem_ball, dist_eq_norm,
        show p1 - v = ((-(δ' * sy) : ℝ) : ℂ) * Complex.I by apply Complex.ext <;> simp [p1],
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_mul, abs_of_pos hδ', show |sy| = 1 by rcases hsy with h | h <;> simp [h], mul_one]
      have hδ'r : δ' ≤ r / 4 := min_le_left _ _; linarith
    have hp2_ball : p2 ∈ ball v r := by
      rw [Metric.mem_ball, dist_eq_norm, show p2 - v =
        ⟨εH * sx, -(δ' * sy)⟩ by apply Complex.ext <;> simp [p2]]
      have hsq : ‖(⟨εH * sx, -(δ' * sy)⟩ : ℂ)‖ ^ 2 = εH ^ 2 + δ' ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp only
        have : εH * sx * (εH * sx) + -(δ' * sy) * -(δ' * sy) =
          εH ^ 2 * (sx * sx) + δ' ^ 2 * (sy * sy) := by ring
        rw [this, hsx_sq, hsy_sq]; ring
      have h1 : δ' ≤ r / 4 := min_le_left _ _
      have h2 : εH ≤ δ' := min_le_left _ _
      nlinarith [norm_nonneg (⟨εH * sx, -(δ' * sy)⟩ : ℂ)]
    have hp3_ball : p3 ∈ ball v r := by
      rw [Metric.mem_ball, dist_eq_norm,
        show p3 - v = ((εH * sx : ℝ) : ℂ) by apply Complex.ext <;> simp [p3],
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hεH_pos,
        show |sx| = 1 by rcases hsx with h | h <;> simp [h], mul_one]
      have h1 : δ' ≤ r / 4 := min_le_left _ _
      have h2 : εH ≤ δ' := min_le_left _ _; linarith
    have hj12 : JoinedIn (polygonRegion P \ CH) p1 p2 := hjoin_seg _ _ _ fun z hz ↦ by
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have him : (a • p1 + b • p2).im = v.im - δ' * sy := by
        simp only [p1, p2, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]; linear_combination (v.im - δ' * sy) * hab
      have hneg : sy * ((a • p1 + b • p2).im - v.im) < 0 := by
        rw [him, show sy * (v.im - δ' * sy - v.im) = -δ' * (sy * sy) by ring, hsy_sq]; linarith
      refine ⟨polygonInterior_subset_polygonRegion P (hreflex.2
        ⟨(convex_ball v r).segment_subset hp1_ball hp2_ball ⟨a, b, ha, hb, hab, rfl⟩, Or.inr hneg⟩),
        fun hCH ↦ by
          have := (hCH_coords _ hCH).1
          rw [this, sub_self, mul_zero] at hneg
          exact lt_irrefl 0 hneg⟩
    have hj23 : JoinedIn (polygonRegion P \ CH) p2 p3 := hjoin_seg _ _ _ fun z hz ↦ by
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have hre : (a • p2 + b • p3).re = v.re + εH * sx := by
        simp only [p2, p3, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]; linear_combination (v.re + εH * sx) * hab
      have hpos_re : 0 < sx * ((a • p2 + b • p3).re - v.re) := by
        rw [hre, show sx * (v.re + εH * sx - v.re) = εH * (sx * sx) by ring, hsx_sq]; linarith
      refine ⟨?_, fun hCH ↦ by have := (hCH_coords _ hCH).2; linarith⟩
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simp only [zero_smul, one_smul, zero_add]
        exact polygonBoundary_subset_polygonRegion P
          (hrays_bd εH ⟨hεH_pos, by
            have h1 : δ' ≤ r / 4 := min_le_left _ _
            have h2 : εH ≤ δ' := min_le_left _ _
            linarith⟩).1
      · have him : (a • p2 + b • p3).im - v.im = -(a * δ') * sy := by
          simp only [p2, p3, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]; linear_combination v.im * hab
        have hneg : sy * ((a • p2 + b • p3).im - v.im) < 0 := by
          rw [him, show sy * (-(a * δ') * sy) = -(a * δ') * (sy * sy) by ring, hsy_sq]; nlinarith
        exact polygonInterior_subset_polygonRegion P (hreflex.2
          ⟨(convex_ball v r).segment_subset hp2_ball hp3_ball ⟨a, b, ha, hb, hab, rfl⟩,
            Or.inr hneg⟩)
    have hj3m : JoinedIn (polygonRegion P \ CH) p3 (cutMid P jH) := hjoin_seg _ _ _ fun z hz ↦ by
      have hmid_eq : cutMid P jH = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • cutPrev P jH bH := by
        rw [← hvH]
        cases bH <;> simp [cutMid_eq_midpoint, cutStart_eq_ite, cutPrev_eq_ite, add_comm]
      have hp3_edge : p3 ∈ segment ℝ v (cutPrev P jH bH) := by
        let α := εH / ‖cutStart P jH bH - cutPrev P jH bH‖
        have hα1 : α ≤ 1 := (div_le_one hlenH_pos).mpr ((min_le_right _ _).trans (by linarith))
        refine ⟨1 - α, α, by linarith, div_nonneg hεH_pos.le hlenH_pos.le, by ring, ?_⟩
        rw [hprevH_eq]; apply Complex.ext
        · simp only [p3, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, α]
          field_simp [hlenH_pos.ne']; ring
        · simp only [p3, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]; ring
      have hmid_edge : cutMid P jH ∈ segment ℝ v (cutPrev P jH bH) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid_eq.symm⟩
      have hedge_sub : segment ℝ v (cutPrev P jH bH) ⊆ polygonRegion P := by
        have hseg_eq' : segment ℝ v (cutPrev P jH bH) =
            segment ℝ (P.toPolygon jH) (P.toPolygon (finRotate P.numVertices jH)) := by
          cases bH
          · simp only [cutPrev_eq_ite, Bool.false_eq_true, ↓reduceIte]; rw [← hvH]; rfl
          · simp only [cutPrev_eq_ite, ↓reduceIte]; rw [← hvH, segment_symm]; rfl
        rw [hseg_eq']
        exact
          (edge_segment_subset_polygonBoundary P jH).trans (polygonBoundary_subset_polygonRegion P)
      refine ⟨((convex_segment _ _).segment_subset hp3_edge hmid_edge).trans hedge_sub hz,
        fun hCH ↦ ?_⟩
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have hmid_re : (cutMid P jH).re - v.re = (‖cutStart P jH bH - cutPrev P jH bH‖ / 2) * sx := by
        conv_lhs => rw [hmid_eq, hprevH_eq]
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]; ring
      have hzre : (a • p3 + b • cutMid P jH).re - v.re =
          (a * εH + b * (‖cutStart P jH bH - cutPrev P jH bH‖ / 2)) * sx := by
        simp only [p3, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        linear_combination b * hmid_re + v.re * hab
      have hpos_re : 0 < sx * ((a • p3 + b • cutMid P jH).re - v.re) := by
        rw [hzre, show sx * ((a * εH + b * (‖cutStart P jH bH - cutPrev P jH bH‖ / 2)) * sx) =
          (a * εH + b * (‖cutStart P jH bH - cutPrev P jH bH‖ / 2)) * (sx * sx) by ring, hsx_sq]
        have hε_le : εH ≤ ‖cutStart P jH bH - cutPrev P jH bH‖ / 2 := min_le_right _ _
        nlinarith
      linarith [(hCH_coords _ hCH).2]
    exact (hj12.trans hj23).trans hj3m
  -- Now connect `s` to an interior point `s' ∈ polygonInterior P` inside `P \ (CH ∪ CV)`,
  have hs_notU : s ∉ CH ∪ CV := fun h ↦ h.elim hvisH.2.1 hvisV.2.1
  have hU_closed : IsClosed (CH ∪ CV) :=
    (isClosed_segment_complex _ _).union (isClosed_segment_complex _ _)
  obtain ⟨s', hs'_int, hseg_ss'_sub⟩ :=
    exists_interior_point_segment_avoiding hP s hs hU_closed hs_notU
  have hmidH_int : (⟨v.re - δ' * sx, v.im⟩ : ℂ) ∈ polygonInterior P := (hvH ▸ hfH_open) hmH_in_WH
  obtain ⟨γ, hγ_int⟩ :=
    (isPathConnected_polygonInterior P).joinedIn s' hs'_int ⟨v.re - δ' * sx, v.im⟩ hmidH_int
  let T : Set ℝ := { t : ℝ | ∃ ht : t ∈ Icc (0 : ℝ) 1, γ ⟨t, ht⟩ ∈ CH ∪ CV }
  have h1T : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, by
    rw [show (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : I) = 1 from rfl, γ.target]
    exact Or.inl (hfH_sub (hWH_eq ▸ openSegment_subset_segment ℝ _ _ hmH_in_WH))⟩
  have hT_ne : T.Nonempty := ⟨1, h1T⟩
  have hT_bdd : BddBelow T := ⟨0, fun _ ⟨ht, _⟩ ↦ ht.1⟩
  let t0 : ℝ := sInf T
  have ht0_mem : t0 ∈ Icc (0 : ℝ) 1 := ⟨le_csInf hT_ne fun _ ⟨ht, _⟩ ↦ ht.1, csInf_le hT_bdd h1T⟩
  have ht0_hit : γ ⟨t0, ht0_mem⟩ ∈ CH ∪ CV := by
    have hcl : γ ⟨t0, ht0_mem⟩ ∈ closure (CH ∪ CV) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨η, hη, hη_cont⟩ := Metric.continuous_iff.mp γ.continuous ⟨t0, ht0_mem⟩ ε hε
      obtain ⟨t, ⟨htI, htU⟩, htlt⟩ := exists_lt_of_csInf_lt hT_ne (show t0 < t0 + η by linarith)
      have htle : t0 ≤ t := csInf_le hT_bdd ⟨htI, htU⟩
      refine ⟨γ ⟨t, htI⟩, htU, ?_⟩
      rw [dist_comm]
      exact hη_cont ⟨t, htI⟩ (by
        change dist (⟨t, htI⟩ : I) ⟨t0, ht0_mem⟩ < η
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
    rwa [hU_closed.closure_eq] at hcl
  have ht0_pre : ∀ τ : I, (τ : ℝ) < t0 → γ τ ∉ CH ∪ CV := fun τ hτ hU ↦
    not_le.mpr hτ (csInf_le hT_bdd ⟨τ.2, hU⟩)
  have ht0_ne_v : γ ⟨t0, ht0_mem⟩ ≠ v := fun heq ↦
    (polygonInterior_eq_sdiff P ▸ (heq ▸ hγ_int ⟨t0, ht0_mem⟩)).2 hv_bd
  have hprefix : ∀ (D : Set ℂ), D ⊆ CH ∪ CV → γ ⟨t0, ht0_mem⟩ ∉ D →
      JoinedIn (polygonRegion P \ D) s (γ ⟨t0, ht0_mem⟩) := by
    intro D hD hnotD
    have hj1 : JoinedIn (polygonRegion P \ D) s s' :=
      (hjoin_seg _ _ _ hseg_ss'_sub).mono fun z ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (hD h)⟩
    have hj2 : JoinedIn (polygonRegion P \ D) s' (γ ⟨t0, ht0_mem⟩) := by
      refine ⟨{ toFun := fun u ↦ γ ⟨(u : ℝ) * t0, mul_nonneg u.2.1 ht0_mem.1,
                  by nlinarith [u.2.1, u.2.2, ht0_mem.1, ht0_mem.2]⟩
                continuous_toFun := γ.continuous.comp (Continuous.subtype_mk
                  (continuous_subtype_val.mul continuous_const) _)
                source' := by simp [γ.source]
                target' := by simp }, fun u ↦ ?_⟩
      refine ⟨polygonInterior_subset_polygonRegion P (hγ_int _), fun hmemD ↦ ?_⟩
      rcases eq_or_lt_of_le u.2.2 with hu1 | hu_lt
      · have heq : (⟨(u : ℝ) * t0, mul_nonneg u.2.1 ht0_mem.1,
            by nlinarith [u.2.1, u.2.2, ht0_mem.1, ht0_mem.2]⟩ : I) =
            ⟨t0, ht0_mem⟩ := Subtype.ext (by simp [hu1])
        exact hnotD (heq ▸ hmemD)
      · rcases eq_or_lt_of_le ht0_mem.1 with ht0_0 | ht0_pos
        · have heq : (⟨(u : ℝ) * t0, mul_nonneg u.2.1 ht0_mem.1,
              by nlinarith [u.2.1, u.2.2, ht0_mem.1, ht0_mem.2]⟩ : I) =
              ⟨t0, ht0_mem⟩ := Subtype.ext (by simp [← ht0_0])
          exact hnotD (heq ▸ hmemD)
        · exact ht0_pre _ (show (u : ℝ) * t0 < t0 by nlinarith) (hD hmemD)
    exact hj1.trans hj2
  rcases ht0_hit with hH | hV
  · -- First hit lies in `CH \ {v}` (hence `∉ CV`): connect along `CH \ {v}` to `midH` → `cutMid P
    -- jV` in `P \ CV`!
    have hnotCV : γ ⟨t0, ht0_mem⟩ ∉ CV := fun hCV ↦
      ht0_ne_v (mem_singleton_iff.mp (hCH_inter_CV ⟨hH, hCV⟩))
    have hj_pre := hprefix CV subset_union_right hnotCV
    have hj_along : JoinedIn (polygonRegion P \ CV) (γ ⟨t0, ht0_mem⟩) ⟨v.re - δ' * sx, v.im⟩ := by
      refine hjoin_seg _ _ _ fun z hz ↦ ?_
      have hmH_CH : (⟨v.re - δ' * sx, v.im⟩ : ℂ) ∈ CH :=
        hfH_sub (hWH_eq ▸ openSegment_subset_segment ℝ _ _ hmH_in_WH)
      have hzCH : z ∈ CH := (convex_segment _ _).segment_subset hH hmH_CH hz
      refine ⟨hCH_sub hzCH, fun hzCV ↦ ?_⟩
      have hzv : z = v := mem_singleton_iff.mp (hCH_inter_CV ⟨hzCH, hzCV⟩)
      -- `z = v` is impossible on `segment ℝ (γ t0) midH` since BOTH endpoints have `sx*(re - v.re)
      -- < 0`!
      have h1 : sx * ((γ ⟨t0, ht0_mem⟩).re - v.re) < 0 :=
        lt_of_le_of_ne (hCH_coords _ hH).2 fun heq ↦
          ht0_ne_v (Complex.ext (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left
            (by rcases hsx with h | h <;> norm_num [h]))) (hCH_coords _ hH).1)
      have h2 : sx * ((⟨v.re - δ' * sx, v.im⟩ : ℂ).re - v.re) < 0 := by
        change sx * (v.re - δ' * sx - v.re) < 0
        rw [show sx * (v.re - δ' * sx - v.re) = -δ' * (sx * sx) by ring, hsx_sq]; linarith
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      have hre_z : sx * ((a • γ ⟨t0, ht0_mem⟩ + (1 - a) • (⟨v.re - δ' * sx, v.im⟩ : ℂ)).re - v.re) =
        0 := by
        rw [hzv, sub_self, mul_zero]
      have hrew : sx * ((a • γ ⟨t0, ht0_mem⟩ + (1 - a) • (⟨v.re - δ' * sx, v.im⟩ : ℂ)).re - v.re) =
          a * (sx * ((γ ⟨t0, ht0_mem⟩).re - v.re)) +
            (1 - a) * (sx * ((⟨v.re - δ' * sx, v.im⟩ : ℂ).re - v.re)) := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]; ring
      rw [hrew] at hre_z
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
    have hreach : cutMid P jV ∈ cutReachable P s CV :=
      ⟨(hj_pre.trans (hj_along.trans hmidH_to_mV)).target_mem,
        hj_pre.trans (hj_along.trans hmidH_to_mV)⟩
    exact hvisV.2.2.2 hreach
  · -- Symmetric: first hit lies in `CV \ {v}` (`∉ CH`), connect along `CV \ {v}` to `midV` →
    -- `cutMid P jH` in `P \ CH`!
    have hnotCH : γ ⟨t0, ht0_mem⟩ ∉ CH := fun hCH ↦
      ht0_ne_v (mem_singleton_iff.mp (hCH_inter_CV ⟨hCH, hV⟩))
    have hj_pre := hprefix CH subset_union_left hnotCH
    have hj_along : JoinedIn (polygonRegion P \ CH) (γ ⟨t0, ht0_mem⟩) ⟨v.re, v.im - δ' * sy⟩ := by
      refine hjoin_seg _ _ _ fun z hz ↦ ?_
      have hmV_CV : (⟨v.re, v.im - δ' * sy⟩ : ℂ) ∈ CV :=
        hfV_sub (hWV_eq ▸ openSegment_subset_segment ℝ _ _ hmV_in_WV)
      have hzCV : z ∈ CV := (convex_segment _ _).segment_subset hV hmV_CV hz
      refine ⟨hCV_sub hzCV, fun hzCH ↦ ?_⟩
      have hzv : z = v := mem_singleton_iff.mp (hCH_inter_CV ⟨hzCH, hzCV⟩)
      have h1 : sy * ((γ ⟨t0, ht0_mem⟩).im - v.im) < 0 :=
        lt_of_le_of_ne (hCV_coords _ hV).2 fun heq ↦
          ht0_ne_v (Complex.ext (hCV_coords _ hV).1 (sub_eq_zero.mp
            ((mul_eq_zero.mp heq).resolve_left
            (by rcases hsy with h | h <;> norm_num [h]))))
      have h2 : sy * ((⟨v.re, v.im - δ' * sy⟩ : ℂ).im - v.im) < 0 := by
        change sy * (v.im - δ' * sy - v.im) < 0
        rw [show sy * (v.im - δ' * sy - v.im) = -δ' * (sy * sy) by ring, hsy_sq]; linarith
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      have him_z : sy * ((a • γ ⟨t0, ht0_mem⟩ + (1 - a) • (⟨v.re, v.im - δ' * sy⟩ : ℂ)).im - v.im) =
        0 := by
        rw [hzv, sub_self, mul_zero]
      have hrew : sy * ((a • γ ⟨t0, ht0_mem⟩ + (1 - a) • (⟨v.re, v.im - δ' * sy⟩ : ℂ)).im - v.im) =
          a * (sy * ((γ ⟨t0, ht0_mem⟩).im - v.im)) +
            (1 - a) * (sy * ((⟨v.re, v.im - δ' * sy⟩ : ℂ).im - v.im)) := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]; ring
      rw [hrew] at him_z
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
    have hreach : cutMid P jH ∈ cutReachable P s CH :=
      ⟨(hj_pre.trans (hj_along.trans hmidV_to_mH)).target_mem,
        hj_pre.trans (hj_along.trans hmidV_to_mH)⟩
    exact hvisH.2.2.2 hreach

/-- At any vertex `k` of a simple orthogonal polygon, at most ONE of the two incident edge
extensions (`(k, false)` and `((finRotate⁻¹ k),
  true)`) can be a visibility cut with respect to `s`. -/
theorem at_most_one_visibilityCut_per_vertex {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs : s ∈ polygonRegion P) (k : Fin P.numVertices) :
    ¬ (IsVisibilityCut P s k false ∧
      IsVisibilityCut P s ((finRotate P.numVertices).symm k) true) := by
  rintro ⟨hvis1, hvis2⟩
  let iprev := (finRotate P.numVertices).symm k
  have hrot : finRotate P.numVertices iprev = k := (finRotate P.numVertices).apply_symm_apply k
  have hv1 : cutStart P k false = P.toPolygon k := rfl
  have hv2 : cutStart P iprev true = P.toPolygon k := by simp [cutStart_eq_ite, hrot]
  let v := P.toPolygon k
  have hv_bd : v ∈ polygonBoundary P := cutStart_mem_polygonBoundary P k false
  -- The two directions `d₁ = cutDir P k false` and `d₂ = cutDir P iprev true` are perpendicular!
  obtain ⟨sx, sy, hsx, hsy, r, hr, hrays_bd, hquad⟩ :=
    orthogonal_vertex_quadrant_classification hP k
  -- Because `d₁, d₂` both enter `polygonInterior P`, `v` MUST be a reflex vertex (`hquad` is
  -- `Or.inr`)!
  have hsx_sq : sx * sx = 1 := by rcases hsx with h | h <;> simp [h]
  have hsy_sq : sy * sy = 1 := by rcases hsy with h | h <;> simp [h]
  have hdirs_perp : ((cutDir P k false = ⟨-sx, 0⟩ ∧ cutDir P iprev true = ⟨0, -sy⟩) ∨
      (cutDir P k false = ⟨0, -sy⟩ ∧ cutDir P iprev true = ⟨-sx, 0⟩)) := by
    have hd_sign : ∀ (j : Fin P.numVertices) (b : Bool),
        cutStart P j b = v →
        (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (0 : ℝ) ε,
          cutStart P j b + t • cutDir P j b ∈ polygonInterior P) →
        cutDir P j b = ⟨-sx, 0⟩ ∨ cutDir P j b = ⟨0, -sy⟩ := by
      intro j b hjv henter
      obtain ⟨ε, hε, hεi⟩ := henter
      let t := min (ε / 2) (r / 2)
      have ht : 0 < t := lt_min (half_pos hε) (half_pos hr)
      have hti : v + t • cutDir P j b ∈ polygonInterior P := by
        rw [← hjv]; exact hεi t ⟨ht, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)⟩
      have htr : t < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
      rcases cutDir_axis_unit hP j b with ⟨hre, him⟩ | ⟨hre, him⟩
      · right
        have him_val : (cutDir P j b).im = sy ∨ (cutDir P j b).im = -sy := by
          rcases abs_eq zero_le_one |>.mp him with h1 | h1 <;> rcases hsy with h2 | h2 <;> simp [h1,
            h2]
        rcases him_val with h_eq | h_eq
        · exfalso
          have hpt : v + t • cutDir P j b = ⟨v.re, v.im + t * sy⟩ := by
            apply Complex.ext
            · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, hre, mul_zero, zero_mul, sub_zero, add_zero]
            · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, h_eq, zero_mul, add_zero]
          exact (polygonInterior_eq_sdiff P ▸ (hpt ▸ hti)).2 (hrays_bd t ⟨ht, htr⟩).2
        · exact Complex.ext hre h_eq
      · left
        have hre_val : (cutDir P j b).re = sx ∨ (cutDir P j b).re = -sx := by
          rcases abs_eq zero_le_one |>.mp hre with h1 | h1 <;> rcases hsx with h2 | h2 <;> simp [h1,
            h2]
        rcases hre_val with h_eq | h_eq
        · exfalso
          have hpt : v + t • cutDir P j b = ⟨v.re + t * sx, v.im⟩ := by
            apply Complex.ext
            · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, h_eq, zero_mul, sub_zero]
            · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, him, mul_zero, zero_mul, add_zero]
          exact (polygonInterior_eq_sdiff P ▸ (hpt ▸ hti)).2 (hrays_bd t ⟨ht, htr⟩).1
        · exact Complex.ext h_eq him
    have h1 := hd_sign k false hv1 hvis1.1
    have h2 := hd_sign iprev true hv2 hvis2.1
    have hne_dirs : cutDir P k false ≠ cutDir P iprev true := by
      intro heq
      rcases orthogonal_vertex_incident_dirs hP k with ⟨⟨hre_p, him_p⟩, ⟨him_n, hre_n⟩⟩ |
          ⟨⟨him_p, hre_p⟩, ⟨hre_n, him_n⟩⟩
      · have h1re : (cutDir P k false).im = 0 := by
          rw [cutDir_eq_div]
          simp only [cutStart_eq_ite, cutPrev_eq_ite, Bool.false_eq_true, ↓reduceIte,
            Complex.div_ofReal_im, Complex.sub_im, him_n, sub_self, zero_div]
        have h2re : (cutDir P iprev true).re = 0 := by
          rw [cutDir_eq_div]; simp only [cutStart_eq_ite, cutPrev_eq_ite, hrot, ↓reduceIte,
            Complex.div_ofReal_re, Complex.sub_re]
          rw [hre_p, sub_self, zero_div]
        rw [← heq] at h2re
        rcases cutDir_axis_unit hP k false with ⟨_, him⟩ | ⟨hre, _⟩
        · rw [h1re] at him; simp at him
        · rw [h2re] at hre; simp at hre
      · have h1re : (cutDir P k false).re = 0 := by
          rw [cutDir_eq_div]
          simp only [cutStart_eq_ite, cutPrev_eq_ite, Bool.false_eq_true, ↓reduceIte,
            Complex.div_ofReal_re, Complex.sub_re, hre_n, sub_self, zero_div]
        have h2im : (cutDir P iprev true).im = 0 := by
          rw [cutDir_eq_div]; simp only [cutStart_eq_ite, cutPrev_eq_ite, hrot, ↓reduceIte,
            Complex.div_ofReal_im, Complex.sub_im]
          rw [him_p, sub_self, zero_div]
        rw [← heq] at h2im
        rcases cutDir_axis_unit hP k false with ⟨_, him⟩ | ⟨hre, _⟩
        · rw [h2im] at him; simp at him
        · rw [h1re] at hre; simp at hre
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact False.elim (hne_dirs (h1.trans h2.symm))
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact False.elim (hne_dirs (h1.trans h2.symm))
  have hreflex : Disjoint { w ∈ ball v r | 0 < sx * (w.re - v.re) ∧ 0 < sy * (w.im - v.im) }
      (polygonRegion P) ∧
      { w ∈ ball v r | sx * (w.re - v.re) < 0 ∨ sy * (w.im - v.im) < 0 } ⊆ polygonInterior P := by
    refine hquad.resolve_left ?_
    rintro ⟨_, hdisj3⟩
    obtain ⟨ε, hε, hεi⟩ := hvis1.1
    let t := min (ε / 2) (r / 2)
    have ht : 0 < t := lt_min (half_pos hε) (half_pos hr)
    have htr : t < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
    have hti : v + t • cutDir P k false ∈ polygonInterior P :=
      hεi t ⟨ht, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)⟩
    have hmem3 : v + t • cutDir P k false ∈
        { w ∈ ball v r | sx * (w.re - v.re) < 0 ∨ sy * (w.im - v.im) < 0 } := by
      rcases hdirs_perp with ⟨hd1, _⟩ | ⟨hd1, _⟩
      · refine ⟨?_, Or.inl ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hd1, norm_smul,
            Real.norm_eq_abs, abs_of_pos ht]
          have hn : ‖(⟨-sx, 0⟩ : ℂ)‖ = 1 := by
            have hsq : ‖(⟨-sx, 0⟩ : ℂ)‖ ^ 2 = 1 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; simp only [mul_zero, add_zero]
              have : -sx * -sx = sx * sx := by ring
              rw [this, hsx_sq]
            nlinarith [norm_nonneg (⟨-sx, 0⟩ : ℂ)]
          rw [hn, mul_one]; exact htr
        · rw [hd1]
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]
          rw [show sx * (v.re + t * -sx - v.re) = -t * (sx * sx) by ring, hsx_sq]; linarith
      · refine ⟨?_, Or.inr ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hd1, norm_smul,
            Real.norm_eq_abs, abs_of_pos ht]
          have hn : ‖(⟨0, -sy⟩ : ℂ)‖ = 1 := by
            have hsq : ‖(⟨0, -sy⟩ : ℂ)‖ ^ 2 = 1 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; simp only [mul_zero, zero_add]
              have : -sy * -sy = sy * sy := by ring
              rw [this, hsy_sq]
            nlinarith [norm_nonneg (⟨0, -sy⟩ : ℂ)]
          rw [hn, mul_one]; exact htr
        · rw [hd1]
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, add_zero]
          rw [show sy * (v.im + t * -sy - v.im) = -t * (sy * sy) by ring, hsy_sq]; linarith
    exact Set.disjoint_left.mp hdisj3 hmem3 (polygonInterior_subset_polygonRegion P hti)
  rcases hdirs_perp with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
  · exact reflex_cuts_cannot_both_be_visibility hP hs hv_bd hsx hsy hr hrays_bd hreflex
      k iprev false true hv1 hv2 hd1 hd2 hvis1 hvis2
  · exact reflex_cuts_cannot_both_be_visibility hP hs hv_bd hsx hsy hr hrays_bd hreflex
      iprev k true false hv2 hv1 hd2 hd1 hvis2 hvis1


/-- Every simple orthogonal polygon has at least one convex vertex (any vertex minimizing `re`
cannot have both incident extensions enter `polygonInterior P`), hence has at least one vertex
producing no visibility cuts. -/
private lemma exists_vertex_without_visibilityCut {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) (s : ℂ) :
    ∃ k : Fin P.numVertices,
      ¬ IsVisibilityCut P s k false ∧
      ¬ IsVisibilityCut P s ((finRotate P.numVertices).symm k) true := by
  have hne : (Finset.univ : Finset (Fin P.numVertices)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne P.numVertices)⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk_min⟩ :=
    Finset.exists_min_image Finset.univ (fun i : Fin P.numVertices ↦ (P.toPolygon i).re) hne
  refine ⟨k, ?_, ?_⟩
  · intro hvis
    obtain ⟨sx, sy, hsx, hsy, r, hr, _, hquad⟩ := orthogonal_vertex_quadrant_classification hP k
    have hsx_sq : sx * sx = 1 := by rcases hsx with h | h <;> simp [h]
    have hsy_sq : sy * sy = 1 := by rcases hsy with h | h <;> simp [h]
    -- Every point of `polygonRegion P` has `re ≥ (P k).re` (`polygonRegion_subset_hananBox` with `s
    -- := P k`)!
    have hge_all : ∀ z ∈ polygonRegion P, (P.toPolygon k).re ≤ z.re := fun z hz ↦ by
      let H : Set ℂ := { w : ℂ | (P.toPolygon k).re ≤ w.re }
      have hH_cl : IsClosed H := isClosed_le continuous_const Complex.continuous_re
      have hH_conv : Convex ℝ H := fun w₁ h₁ w₂ h₂ u v hu hv huv ↦ by
        simp only [H, mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h₁ h₂ ⊢
        have hv_eq : v = 1 - u := by linarith
        subst hv_eq; nlinarith
      have hbd_sub : polygonBoundary P ⊆ H := fun w hw ↦ by
        obtain ⟨j, hwj⟩ := mem_polygonBoundary_iff_exists_edge.mp hw
        exact hH_conv.segment_subset (hk_min j (Finset.mem_univ j))
          (hk_min (finRotate P.numVertices j) (Finset.mem_univ _)) hwj
      have hsub : polygonRegion P ⊆ H := by
        rw [polygonRegion_eq_filledHull]
        exact
          (filledHull_mono hbd_sub).trans (filledHull_eq_self_of_isClosed_convex hH_cl hH_conv).le
      exact hsub hz
    -- Therefore NO point in `polygonInterior P` can have `z.re < (P k).re`, so `hquad` CANNOT be
    -- reflex (`Or.inr`)!
    have hconvex : { w ∈ ball (P.toPolygon k) r | 0 < sx * (w.re - (P.toPolygon k).re) ∧
          0 < sy * (w.im - (P.toPolygon k).im) } ⊆ polygonInterior P ∧
        Disjoint { w ∈ ball (P.toPolygon k) r | sx * (w.re - (P.toPolygon k).re) < 0 ∨
          sy * (w.im - (P.toPolygon k).im) < 0 } (polygonRegion P) := by
      refine hquad.resolve_right fun ⟨_, h3⟩ ↦ ?_
      let pt : ℂ := ⟨(P.toPolygon k).re - r / 4, (P.toPolygon k).im - (r / 4) * sy⟩
      have hpt_ball : pt ∈ ball (P.toPolygon k) r := by
        rw [Metric.mem_ball, dist_eq_norm, show pt - P.toPolygon k = ⟨-(r / 4), -(r / 4 * sy)⟩ by
          apply Complex.ext <;> simp [pt]]
        have hsq : ‖(⟨-(r / 4), -(r / 4 * sy)⟩ : ℂ)‖ ^ 2 = (r / 4) ^ 2 * 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp only
          have : -(r / 4) * -(r / 4) + -(r / 4 * sy) * -(r / 4 * sy) =
            (r / 4) ^ 2 * (1 + sy * sy) := by ring
          rw [this, hsy_sq]; ring
        nlinarith [norm_nonneg (⟨-(r / 4), -(r / 4 * sy)⟩ : ℂ)]
      have hpt_in : pt ∈ polygonRegion P := polygonInterior_subset_polygonRegion P (h3 ⟨hpt_ball,
        Or.inr (by change sy * ((P.toPolygon k).im - r / 4 * sy - (P.toPolygon k).im) < 0
                   rw [show sy * ((P.toPolygon k).im - r / 4 * sy - (P.toPolygon k).im) =
                     -(r / 4) * (sy * sy) by ring, hsy_sq]
                   linarith)⟩)
      have := hge_all pt hpt_in
      dsimp only [pt] at this; linarith
    -- At a convex vertex, NO axis-aligned ray from `P k` enters `polygonInterior P`!
    obtain ⟨ε, hε, hεi⟩ := hvis.1
    let t := min (ε / 2) (r / 2)
    have ht : 0 < t := lt_min (half_pos hε) (half_pos hr)
    have htr : t < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
    have hpt_int : P.toPolygon k + t • cutDir P k false ∈ polygonInterior P :=
      hεi t ⟨ht, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)⟩
    -- Since `cutDir` is axis-aligned, either `re = (P k).re` or `im = (P k).im`, so a tiny ball
    -- around
    -- `P k + t • d` meets `{sx*(re - v.re) < 0 ∨ sy*(im - v.im) < 0}`, contradicting `hconvex.2`!
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp ((isOpen_polygonInterior P).mem_nhds hpt_int)
    have hd_norm : ‖cutDir P k false‖ = 1 := by
      rcases cutDir_axis_unit hP k false with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hsq : ‖cutDir P k false‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply, h1, zero_mul, zero_add, ← sq, ← sq_abs,
            h2]; norm_num
        nlinarith [norm_nonneg (cutDir P k false)]
      · have hsq : ‖cutDir P k false‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply, h2, zero_mul, add_zero, ← sq, ← sq_abs,
            h1]; norm_num
        nlinarith [norm_nonneg (cutDir P k false)]
    let η := min (δ / 2) ((r - t) / 2)
    have hη : 0 < η := lt_min (half_pos hδ) (by linarith)
    rcases cutDir_axis_unit hP k false with ⟨hre, _⟩ | ⟨_, him⟩
    · let z : ℂ := P.toPolygon k + t • cutDir P k false - ((η * sx : ℝ) : ℂ)
      have hz_int : z ∈ polygonInterior P := hb (by
        rw [Metric.mem_ball, dist_eq_norm, show z - (P.toPolygon k + t • cutDir P k false) =
          -((η * sx : ℝ) : ℂ) by
          simp [z], norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hη,
          show |sx| = 1 by rcases hsx with h | h <;> simp [h], mul_one]
        linarith [min_le_left (δ / 2) ((r - t) / 2)])
      have hz_ball : z ∈ ball (P.toPolygon k) r := by
        rw [Metric.mem_ball]
        have hd1 : dist z (P.toPolygon k + t • cutDir P k false) = η := by
          rw [dist_eq_norm, show z - (P.toPolygon k + t • cutDir P k false) =
            -((η * sx : ℝ) : ℂ) by simp [z],
            norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hη,
            show |sx| = 1 by rcases hsx with h | h <;> simp [h], mul_one]
        have hd2 : dist (P.toPolygon k + t • cutDir P k false) (P.toPolygon k) = t := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
            hd_norm, mul_one]
        linarith [dist_triangle z (P.toPolygon k + t • cutDir P k false) (P.toPolygon k),
          min_le_right (δ / 2) ((r - t) / 2)]
      have hz_neg : sx * (z.re - (P.toPolygon k).re) < 0 := by
        simp only [z, Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, hre, mul_zero, zero_mul, sub_zero, add_zero]
        rw [show sx * ((P.toPolygon k).re - η * sx - (P.toPolygon k).re) =
          -η * (sx * sx) by ring, hsx_sq]; linarith
      exact Set.disjoint_left.mp hconvex.2 ⟨hz_ball,
        Or.inl hz_neg⟩ (polygonInterior_subset_polygonRegion P hz_int)
    · let z : ℂ := P.toPolygon k + t • cutDir P k false - ((η * sy : ℝ) : ℂ) * Complex.I
      have hz_int : z ∈ polygonInterior P := hb (by
        rw [Metric.mem_ball, dist_eq_norm,
          show z - (P.toPolygon k + t • cutDir P k false) =
            -(((η * sy : ℝ) : ℂ) * Complex.I) by simp [z],
          norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos hη, show |sy| = 1 by rcases hsy with h | h <;> simp [h], mul_one]
        linarith [min_le_left (δ / 2) ((r - t) / 2)])
      have hz_ball : z ∈ ball (P.toPolygon k) r := by
        rw [Metric.mem_ball]
        have hd1 : dist z (P.toPolygon k + t • cutDir P k false) = η := by
          rw [dist_eq_norm,
            show z - (P.toPolygon k + t • cutDir P k false) =
              -(((η * sy : ℝ) : ℂ) * Complex.I) by simp [z],
            norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_mul, abs_of_pos hη, show |sy| = 1 by rcases hsy with h | h <;> simp [h], mul_one]
        have hd2 : dist (P.toPolygon k + t • cutDir P k false) (P.toPolygon k) = t := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
            hd_norm, mul_one]
        linarith [dist_triangle z (P.toPolygon k + t • cutDir P k false) (P.toPolygon k),
          min_le_right (δ / 2) ((r - t) / 2)]
      have hz_neg : sy * (z.im - (P.toPolygon k).im) < 0 := by
        simp only [z, Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, him, mul_zero,
          zero_mul, mul_one, add_zero]
        rw [show sy * ((P.toPolygon k).im - η * sy - (P.toPolygon k).im) =
          -η * (sy * sy) by ring, hsy_sq]; linarith
      exact Set.disjoint_left.mp hconvex.2 ⟨hz_ball,
        Or.inr hz_neg⟩ (polygonInterior_subset_polygonRegion P hz_int)
  · intro hvis
    let iprev := (finRotate P.numVertices).symm k
    have hrot : finRotate P.numVertices iprev = k := (finRotate P.numVertices).apply_symm_apply k
    have hv : cutStart P iprev true = P.toPolygon k := by simp [cutStart_eq_ite, hrot]
    obtain ⟨sx, sy, hsx, hsy, r, hr, _, hquad⟩ := orthogonal_vertex_quadrant_classification hP k
    have hsx_sq : sx * sx = 1 := by rcases hsx with h | h <;> simp [h]
    have hsy_sq : sy * sy = 1 := by rcases hsy with h | h <;> simp [h]
    have hge_all : ∀ z ∈ polygonRegion P, (P.toPolygon k).re ≤ z.re := fun z hz ↦ by
      let H : Set ℂ := { w : ℂ | (P.toPolygon k).re ≤ w.re }
      have hH_cl : IsClosed H := isClosed_le continuous_const Complex.continuous_re
      have hH_conv : Convex ℝ H := fun w₁ h₁ w₂ h₂ u v hu hv huv ↦ by
        simp only [H, mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h₁ h₂ ⊢
        have hv_eq : v = 1 - u := by linarith
        subst hv_eq; nlinarith
      have hbd_sub : polygonBoundary P ⊆ H := fun w hw ↦ by
        obtain ⟨j, hwj⟩ := mem_polygonBoundary_iff_exists_edge.mp hw
        exact hH_conv.segment_subset (hk_min j (Finset.mem_univ j))
          (hk_min (finRotate P.numVertices j) (Finset.mem_univ _)) hwj
      have hsub : polygonRegion P ⊆ H := by
        rw [polygonRegion_eq_filledHull]
        exact
          (filledHull_mono hbd_sub).trans (filledHull_eq_self_of_isClosed_convex hH_cl hH_conv).le
      exact hsub hz
    have hconvex : { w ∈ ball (P.toPolygon k) r | 0 < sx * (w.re - (P.toPolygon k).re) ∧
          0 < sy * (w.im - (P.toPolygon k).im) } ⊆ polygonInterior P ∧
        Disjoint { w ∈ ball (P.toPolygon k) r | sx * (w.re - (P.toPolygon k).re) < 0 ∨
          sy * (w.im - (P.toPolygon k).im) < 0 } (polygonRegion P) := by
      refine hquad.resolve_right fun ⟨_, h3⟩ ↦ ?_
      let pt : ℂ := ⟨(P.toPolygon k).re - r / 4, (P.toPolygon k).im - (r / 4) * sy⟩
      have hpt_ball : pt ∈ ball (P.toPolygon k) r := by
        rw [Metric.mem_ball, dist_eq_norm, show pt - P.toPolygon k = ⟨-(r / 4), -(r / 4 * sy)⟩ by
          apply Complex.ext <;> simp [pt]]
        have hsq : ‖(⟨-(r / 4), -(r / 4 * sy)⟩ : ℂ)‖ ^ 2 = (r / 4) ^ 2 * 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp only
          have : -(r / 4) * -(r / 4) + -(r / 4 * sy) * -(r / 4 * sy) =
            (r / 4) ^ 2 * (1 + sy * sy) := by ring
          rw [this, hsy_sq]; ring
        nlinarith [norm_nonneg (⟨-(r / 4), -(r / 4 * sy)⟩ : ℂ)]
      have hpt_in : pt ∈ polygonRegion P := polygonInterior_subset_polygonRegion P (h3 ⟨hpt_ball,
        Or.inr (by change sy * ((P.toPolygon k).im - r / 4 * sy - (P.toPolygon k).im) < 0
                   rw [show sy * ((P.toPolygon k).im - r / 4 * sy - (P.toPolygon k).im) =
                     -(r / 4) * (sy * sy) by ring, hsy_sq]
                   linarith)⟩)
      have := hge_all pt hpt_in; dsimp only [pt] at this; linarith
    obtain ⟨ε, hε, hεi⟩ := hvis.1
    let t := min (ε / 2) (r / 2)
    have ht : 0 < t := lt_min (half_pos hε) (half_pos hr)
    have htr : t < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
    have hpt_int : P.toPolygon k + t • cutDir P iprev true ∈ polygonInterior P := by
      rw [← hv]; exact hεi t ⟨ht, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)⟩
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp ((isOpen_polygonInterior P).mem_nhds hpt_int)
    have hd_norm : ‖cutDir P iprev true‖ = 1 := by
      rcases cutDir_axis_unit hP iprev true with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hsq : ‖cutDir P iprev true‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply, h1, zero_mul, zero_add, ← sq, ← sq_abs,
            h2]; norm_num
        nlinarith [norm_nonneg (cutDir P iprev true)]
      · have hsq : ‖cutDir P iprev true‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply, h2, zero_mul, add_zero, ← sq, ← sq_abs,
            h1]; norm_num
        nlinarith [norm_nonneg (cutDir P iprev true)]
    let η := min (δ / 2) ((r - t) / 2)
    have hη : 0 < η := lt_min (half_pos hδ) (by linarith)
    rcases cutDir_axis_unit hP iprev true with ⟨hre, _⟩ | ⟨_, him⟩
    · let z : ℂ := P.toPolygon k + t • cutDir P iprev true - ((η * sx : ℝ) : ℂ)
      have hz_int : z ∈ polygonInterior P := hb (by
        rw [Metric.mem_ball, dist_eq_norm, show z - (P.toPolygon k + t • cutDir P iprev true) =
          -((η * sx : ℝ) : ℂ) by
          simp [z], norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hη,
          show |sx| = 1 by rcases hsx with h | h <;> simp [h], mul_one]
        linarith [min_le_left (δ / 2) ((r - t) / 2)])
      have hz_ball : z ∈ ball (P.toPolygon k) r := by
        rw [Metric.mem_ball]
        have hd1 : dist z (P.toPolygon k + t • cutDir P iprev true) = η := by
          rw [dist_eq_norm, show z - (P.toPolygon k + t • cutDir P iprev true) =
            -((η * sx : ℝ) : ℂ) by simp [z],
            norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hη,
            show |sx| = 1 by rcases hsx with h | h <;> simp [h], mul_one]
        have hd2 : dist (P.toPolygon k + t • cutDir P iprev true) (P.toPolygon k) = t := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
            hd_norm, mul_one]
        linarith [dist_triangle z (P.toPolygon k + t • cutDir P iprev true) (P.toPolygon k),
          min_le_right (δ / 2) ((r - t) / 2)]
      have hz_neg : sx * (z.re - (P.toPolygon k).re) < 0 := by
        simp only [z, Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, hre, mul_zero, zero_mul, sub_zero, add_zero]
        rw [show sx * ((P.toPolygon k).re - η * sx - (P.toPolygon k).re) =
          -η * (sx * sx) by ring, hsx_sq]; linarith
      exact Set.disjoint_left.mp hconvex.2 ⟨hz_ball,
        Or.inl hz_neg⟩ (polygonInterior_subset_polygonRegion P hz_int)
    · let z : ℂ := P.toPolygon k + t • cutDir P iprev true - ((η * sy : ℝ) : ℂ) * Complex.I
      have hz_int : z ∈ polygonInterior P := hb (by
        rw [Metric.mem_ball, dist_eq_norm,
          show z - (P.toPolygon k + t • cutDir P iprev true) =
            -(((η * sy : ℝ) : ℂ) * Complex.I) by simp [z],
          norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos hη, show |sy| = 1 by rcases hsy with h | h <;> simp [h], mul_one]
        linarith [min_le_left (δ / 2) ((r - t) / 2)])
      have hz_ball : z ∈ ball (P.toPolygon k) r := by
        rw [Metric.mem_ball]
        have hd1 : dist z (P.toPolygon k + t • cutDir P iprev true) = η := by
          rw [dist_eq_norm,
            show z - (P.toPolygon k + t • cutDir P iprev true) =
              -(((η * sy : ℝ) : ℂ) * Complex.I) by simp [z],
            norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_mul, abs_of_pos hη, show |sy| = 1 by rcases hsy with h | h <;> simp [h], mul_one]
        have hd2 : dist (P.toPolygon k + t • cutDir P iprev true) (P.toPolygon k) = t := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
            hd_norm, mul_one]
        linarith [dist_triangle z (P.toPolygon k + t • cutDir P iprev true) (P.toPolygon k),
          min_le_right (δ / 2) ((r - t) / 2)]
      have hz_neg : sy * (z.im - (P.toPolygon k).im) < 0 := by
        simp only [z, Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, him, mul_zero,
          zero_mul, mul_one, add_zero]
        rw [show sy * ((P.toPolygon k).im - η * sy - (P.toPolygon k).im) =
          -η * (sy * sy) by ring, hsy_sq]; linarith
      exact Set.disjoint_left.mp hconvex.2 ⟨hz_ball,
        Or.inr hz_neg⟩ (polygonInterior_subset_polygonRegion P hz_int)

/-- **Essential-Cut Cardinality Bound (`main.tex:127`)**: a simple orthogonal `n`-gon has at most
`n - 1` essential cuts (so `(essentialCuts P s).card + 1 ≤ P.numVertices`). -/
theorem essentialCuts_card_add_one_le {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs : s ∈ polygonRegion P) :
    (essentialCuts P s).card + 1 ≤ P.numVertices := by
  classical
  -- Map each cut `(i, dir)` to its starting vertex index `if dir then finRotate i else i`.
  let vIdx : Fin P.numVertices × Bool → Fin P.numVertices :=
    fun c ↦ if c.2 then finRotate P.numVertices c.1 else c.1
  obtain ⟨k0, hk0_f, hk0_t⟩ := exists_vertex_without_visibilityCut hP s
  have hinj : Set.InjOn vIdx (essentialCuts P s : Set (Fin P.numVertices × Bool)) := by
    intro c₁ hc₁ c₂ hc₂ heq
    have hv1 := (isEssentialCut_of_mem_essentialCuts hc₁).1
    have hv2 := (isEssentialCut_of_mem_essentialCuts hc₂).1
    rcases c₁ with ⟨i₁, b₁⟩; rcases c₂ with ⟨i₂, b₂⟩
    cases b₁ <;> cases b₂
    · simp only [vIdx, Bool.false_eq_true, ↓reduceIte] at heq; subst heq; rfl
    · simp only [vIdx, Bool.false_eq_true, ↓reduceIte] at heq
      have hi2 : i₂ = (finRotate P.numVertices).symm i₁ :=
        ((finRotate P.numVertices).symm_apply_eq.mpr heq).symm
      exact False.elim (at_most_one_visibilityCut_per_vertex hP hs i₁ ⟨hv1, hi2 ▸ hv2⟩)
    · simp only [vIdx, Bool.false_eq_true, ↓reduceIte] at heq
      have hi1 : i₁ = (finRotate P.numVertices).symm i₂ :=
        ((finRotate P.numVertices).symm_apply_eq.mpr heq.symm).symm
      exact False.elim (at_most_one_visibilityCut_per_vertex hP hs i₂ ⟨hv2, hi1 ▸ hv1⟩)
    · simp only [vIdx, ↓reduceIte] at heq
      have := (finRotate P.numVertices).injective heq; subst this; rfl
  have hsub : (essentialCuts P s).image vIdx ⊆ Finset.univ.erase k0 := by
    intro k hk
    obtain ⟨⟨i, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hvis := (isEssentialCut_of_mem_essentialCuts hmem).1
    cases b
    · simp only [vIdx, Bool.false_eq_true, ↓reduceIte] at heq; exact hk0_f (heq ▸ hvis)
    · simp only [vIdx, ↓reduceIte] at heq
      have hi : i = (finRotate P.numVertices).symm k0 :=
        ((finRotate P.numVertices).symm_apply_eq.mpr heq.symm).symm
      exact hk0_t (hi ▸ hvis)
  have hcard1 : (essentialCuts P s).card = ((essentialCuts P s).image vIdx).card :=
    (Finset.card_image_of_injOn hinj).symm
  have hcard2 : ((essentialCuts P s).image vIdx).card ≤ (Finset.univ.erase k0).card :=
    Finset.card_le_card hsub
  have hcard3 : (Finset.univ.erase k0).card = P.numVertices - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin]
  have hpos : 0 < P.numVertices := Nat.pos_of_ne_zero (NeZero.ne P.numVertices)
  omega

/-! ### Part 4: Lemma 1 — Watchman Routes iff Visit All Essential Cuts (`main.tex:65-71`) -/

/-- The visibility region of any compact subset `K ⊆ polygonRegion P` is closed. -/
theorem isClosed_visibilityRegion_of_isCompact {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    {K : Set ℂ} (hK : IsCompact K) :
    IsClosed (visibilityRegion (polygonRegion P) K) := by
  rw [← isSeqClosed_iff_isClosed]
  intro yseq y hy_mem hy_lim
  have hx_ex : ∀ n, ∃ x ∈ K, Sees (polygonRegion P) x (yseq n) := fun n ↦
    mem_visibilityRegion_iff.mp (hy_mem n)
  choose xseq hx_mem hx_sees using hx_ex
  obtain ⟨x, hxK, φ, hφ_mono, hx_lim⟩ := hK.tendsto_subseq hx_mem
  rw [mem_visibilityRegion_iff]
  refine ⟨x, hxK, sees_iff.mpr ⟨(isClosed_polygonRegion P).mem_of_tendsto hx_lim
      (Filter.Eventually.of_forall fun n ↦ (sees_iff.mp (hx_sees (φ n))).1),
      (isClosed_polygonRegion P).mem_of_tendsto hy_lim
        (Filter.Eventually.of_forall fun n ↦ (sees_iff.mp (hx_sees n)).2.1), ?_⟩⟩
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  have hseq_mem : ∀ n, a • xseq (φ n) + b • yseq (φ n) ∈ polygonRegion P := fun n ↦
    (sees_iff.mp (hx_sees (φ n))).2.2 ⟨a, b, ha, hb, hab, rfl⟩
  have hseq_lim : Tendsto (fun n ↦ a • xseq (φ n) + b • yseq (φ n)) atTop (𝓝 (a • x + b • y)) :=
    (hx_lim.const_smul a).add ((hy_lim.comp hφ_mono.tendsto_atTop).const_smul b)
  exact (isClosed_polygonRegion P).mem_of_tendsto hseq_lim (Filter.Eventually.of_forall hseq_mem)


end

end Papers.arxiv_2405_21034
