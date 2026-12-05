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

public import Papers.arxiv_2405_21034.OrthogonalShadowCut

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Geometry.Polygon.Simple
import TauCeti.Topology.FilledHull

/-!
# Lemma 1: Essential-Cut Characterization of Watchman Routes (Section 3)

This module proves Lemma 1 of `arXiv:2405.21034` (`main.tex:65-71`): a collection of anchored
tours in a simple orthogonal polygon sees the entire polygon if and only if the tours collectively
visit every essential cut.

## Main results
* `mem_cutPocket_of_sees_cutMid`: forward direction of Lemma 1 — any point seeing an edge
  midpoint of a visibility cut lies in its pocket.
* `exists_missed_essentialCut_of_not_see_all`: backward direction of Lemma 1 — any compact
  path-connected set containing `s` that fails to see all of `polygonRegion P` misses some
  essential cut.
* `visibilityRegion_eq_polygonRegion_iff_visit_essentialCuts`: general set-level Lemma 1.
* `isWatchmanRoutes_iff_visit_essentialCuts`: L2 multirobot **Lemma 1** (`main.tex:65-71`).
* `isRectilinearWatchmanRoutes_iff_visit_essentialCuts`: L1 rectilinear multirobot **Lemma 1**.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped ENNReal unitInterval

public section

/-- **Forward Direction of Lemma 1**: for any visibility cut `(i, dir)`, every point `x ∈
polygonRegion P`
that sees `cutMid P i` belongs to `cutPocket P s (cutSegment P i dir)`. -/
theorem mem_cutPocket_of_sees_cutMid {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} {i : Fin P.numVertices} {dir : Bool}
    (hvis : IsVisibilityCut P s i dir) {x : ℂ} (hsee : Sees (polygonRegion P) x (cutMid P i)) :
    x ∈ cutPocket P s (cutSegment P i dir) := by
  let v := cutStart P i dir
  let u := cutPrev P i dir
  let d := cutDir P i dir
  let m := cutMid P i
  let c := cutSegment P i dir
  have hne : v ≠ u := by
    cases dir <;> simp only [v, u, cutStart_eq_ite, cutPrev_eq_ite, Bool.false_eq_true, ↓reduceIte]
    · exact polygon_edge_endpoints_ne P i
    · exact (polygon_edge_endpoints_ne P i).symm
  have hnp : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hv_minus_u : v - u = ‖v - u‖ • d := by
    have h1 : (‖v - u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnp.ne'
    simpa [Complex.real_smul, d, cutDir_eq_div, v, u] using (mul_div_cancel₀ (v - u) h1).symm
  have hm_eq : m = v - (‖v - u‖ / 2) • d := by
    have h1 : m = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • u := by
      cases dir <;> simp [m, v, u, cutMid_eq_midpoint, cutStart_eq_ite, cutPrev_eq_ite, add_comm]
    have hu_eq : u = v - ‖v - u‖ • d := by
      have h := sub_eq_iff_eq_add.mp hv_minus_u
      linear_combination -h
    rw [h1]; conv_lhs => rw [hu_eq]
    simp only [Complex.real_smul]; push_cast; ring
  have hjoin_seg : ∀ a b : ℂ, segment ℝ a b ⊆ polygonRegion P \ c →
    JoinedIn (polygonRegion P \ c) a b :=
    fun a b hsub ↦ ⟨{ toFun := fun τ ↦ (1 - (τ : ℝ)) • a + (τ : ℝ) • b
                      continuous_toFun := by fun_prop
                      source' := by simp
                      target' := by simp },
      fun τ ↦ hsub ⟨1 - (τ : ℝ), (τ : ℝ), sub_nonneg.mpr τ.2.2, τ.2.1, by ring, rfl⟩⟩
  obtain ⟨hxP, _, hseg_xm⟩ := sees_iff.mp hsee
  refine ⟨hxP, fun hreach ↦ ?_⟩
  have hmax_pos : 0 < cutMaxParam P i dir :=
    lt_of_lt_of_le (cutSegment_properties hP s i dir hvis.1).1
      (cutSegment_properties hP s i dir hvis.1).2.1
  rcases cutDir_axis_unit hP i dir with ⟨hd_re, hd_im⟩ | ⟨hd_re, hd_im⟩
  · have hm_re : m.re = v.re := by
      have hd_re' : d.re = 0 := hd_re
      rw [hm_eq]; simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, hd_re', mul_zero, zero_mul, sub_zero]
    have hd_sq : d.im * d.im = 1 := by rw [← sq, ← sq_abs, hd_im]; norm_num
    have hm_im_neg : d.im * (m.im - v.im) < 0 := by
      rw [hm_eq]; simp only [Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rw [show d.im * (v.im - ‖v - u‖ / 2 * d.im - v.im) =
        -(‖v - u‖ / 2) * (d.im * d.im) by ring, hd_sq]
      linarith
    have hc_coords : ∀ z ∈ c, z.re = v.re ∧ 0 ≤ d.im * (z.im - v.im) := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      have ha_eq : a = 1 - b := by linarith
      subst ha_eq
      have hd_re' : d.re = 0 := hd_re
      rw [cutEnd_eq_add]
      constructor
      · change ((1 - b) • v + b • (v + cutMaxParam P i dir • d)).re = v.re
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, hd_re', mul_zero, zero_mul, sub_zero, add_zero]; ring
      · change 0 ≤ d.im * (((1 - b) • v + b • (v + cutMaxParam P i dir • d)).im - v.im)
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        rw [show d.im * ((1 - b) * v.im + b * (v.im + cutMaxParam P i dir * d.im) - v.im) =
            (b * cutMaxParam P i dir) * (d.im * d.im) by ring, hd_sq]; nlinarith
    by_cases hxre : x.re = v.re
    · rcases le_or_gt 0 (d.im * (x.im - v.im)) with hge | hlt
      · have hv_seg : v ∈ segment ℝ x m := by
          let α := (d.im * (x.im - v.im)) / (d.im * (x.im - m.im))
          have hden : 0 < d.im * (x.im - m.im) := by
            rw [show d.im * (x.im - m.im) =
              d.im * (x.im - v.im) - d.im * (m.im - v.im) by ring]; linarith
          refine ⟨1 - α, α, by dsimp only [α]; rw [sub_nonneg, div_le_one hden]; linarith,
            div_nonneg hge hden.le, by ring, ?_⟩
          apply Complex.ext
          · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, hxre, hm_re]; ring
          · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero, α]
            have hdm : x.im - m.im ≠ 0 :=
              fun h ↦ by rw [h, mul_zero] at hden; exact lt_irrefl 0 hden
            have hd0 : d.im ≠ 0 := fun h ↦ by rw [h, zero_mul] at hden; exact lt_irrefl 0 hden
            field_simp [hden.ne', hd0]; ring
        have hseg_vx : segment ℝ v x ⊆ polygonRegion P :=
          ((convex_segment x m).segment_subset hv_seg (left_mem_segment ℝ x m)).trans hseg_xm
        let t := d.im * (x.im - v.im)
        have htx : x = v + t • d := by
          apply Complex.ext
          · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, show d.re =
                0 from hd_re, mul_zero, zero_mul, sub_zero, add_zero, hxre]
          · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero, t]
            linear_combination (v.im - x.im) * hd_sq
        have ht_le : t ≤ cutMaxParam P i dir := by
          rw [cutMaxParam_eq_sSup]; refine le_csSup ?_ ⟨hge, fun τ hτ ↦ ?_⟩
          · obtain ⟨R, hR⟩ := (isBounded_polygonRegion P).subset_closedBall v
            refine ⟨max R 0, fun t' ht' ↦ ?_⟩
            have hm' := Metric.mem_closedBall.mp (hR (ht'.2 t' ⟨ht'.1, le_rfl⟩))
            have hdn : ‖d‖ = 1 := by
              have hsq : ‖d‖ ^ 2 = 1 := by
                rw [Complex.sq_norm, Complex.normSq_apply, hd_re, zero_mul, zero_add, ← sq,
                  ← sq_abs, hd_im]; norm_num
              nlinarith [norm_nonneg d]
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg ht'.1, hdn, mul_one] at hm'
            exact hm'.trans (le_max_left R 0)
          · rcases eq_or_lt_of_le hge with ht0 | htpos
            · have : τ = 0 := le_antisymm (hτ.2.trans (by linarith)) hτ.1
              rw [this, zero_smul, add_zero]; exact hseg_vx (left_mem_segment ℝ v x)
            · apply hseg_vx
              let β := τ / t
              refine ⟨1 - β, β, sub_nonneg.mpr ((div_le_one htpos).mpr hτ.2),
                div_nonneg hτ.1 htpos.le, by ring, ?_⟩
              rw [htx]; change (1 - β) • v + β • (v + t • d) = v + τ • d
              dsimp only [β]; simp only [Complex.real_smul]; push_cast
              have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
              field_simp [ht_ne]; ring
        have hx_in_c : x ∈ c := by
          let β := t / cutMaxParam P i dir
          refine ⟨1 - β, β, sub_nonneg.mpr ((div_le_one hmax_pos).mpr ht_le),
            div_nonneg hge hmax_pos.le, by ring, ?_⟩
          change (1 - β) • v + β • (v + cutMaxParam P i dir • d) = x
          rw [htx]; simp only [β, Complex.real_smul]; push_cast; field_simp [hmax_pos.ne']; ring
        exact hreach.1.2 hx_in_c
      · have hdisj : segment ℝ x m ⊆ polygonRegion P \ c := fun z hz ↦ by
          refine ⟨hseg_xm hz, fun hzc ↦ ?_⟩
          rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
          have hb_eq : b = 1 - a := by linarith
          subst hb_eq
          have hge := (hc_coords _ hzc).2
          have hrew : d.im * ((a • x + (1 - a) • m).im - v.im) =
              a * (d.im * (x.im - v.im)) + (1 - a) * (d.im * (m.im - v.im)) := by
            simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero]; ring
          rw [hrew] at hge
          rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
        exact hvis.2.2.2 ⟨hdisj (right_mem_segment ℝ x m), hreach.2.trans (hjoin_seg x m hdisj)⟩
    · have hdisj : segment ℝ x m ⊆ polygonRegion P \ c := fun z hz ↦ by
        refine ⟨hseg_xm hz, fun hzc ↦ ?_⟩
        rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1
          simp only [zero_smul, one_smul, zero_add] at hzc
          linarith [(hc_coords m hzc).2]
        · have hre := (hc_coords _ hzc).1
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, hm_re] at hre
          have : a * (x.re - v.re) = 0 := by linear_combination hre - v.re * hab
          rcases mul_eq_zero.mp this with h0 | h0
          · exact ha_pos.ne' h0
          · exact hxre (sub_eq_zero.mp h0)
      exact hvis.2.2.2 ⟨hdisj (right_mem_segment ℝ x m), hreach.2.trans (hjoin_seg x m hdisj)⟩
  · have hm_im : m.im = v.im := by
      have hd_im' : d.im = 0 := hd_im
      rw [hm_eq]; simp only [Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, hd_im', mul_zero, zero_mul, add_zero, sub_zero]
    have hd_sq : d.re * d.re = 1 := by rw [← sq, ← sq_abs, hd_re]; norm_num
    have hm_re_neg : d.re * (m.re - v.re) < 0 := by
      rw [hm_eq]; simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rw [show d.re * (v.re - ‖v - u‖ / 2 * d.re - v.re) =
        -(‖v - u‖ / 2) * (d.re * d.re) by ring, hd_sq]
      linarith
    have hc_coords : ∀ z ∈ c, z.im = v.im ∧ 0 ≤ d.re * (z.re - v.re) := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      have ha_eq : a = 1 - b := by linarith
      subst ha_eq
      have hd_im' : d.im = 0 := hd_im
      rw [cutEnd_eq_add]
      constructor
      · change ((1 - b) • v + b • (v + cutMaxParam P i dir • d)).im = v.im
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, hd_im', mul_zero, zero_mul, add_zero]; ring
      · change 0 ≤ d.re * (((1 - b) • v + b • (v + cutMaxParam P i dir • d)).re - v.re)
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        rw [show d.re * ((1 - b) * v.re + b * (v.re + cutMaxParam P i dir * d.re) - v.re) =
            (b * cutMaxParam P i dir) * (d.re * d.re) by ring, hd_sq]; nlinarith
    by_cases hxim : x.im = v.im
    · rcases le_or_gt 0 (d.re * (x.re - v.re)) with hge | hlt
      · have hv_seg : v ∈ segment ℝ x m := by
          let α := (d.re * (x.re - v.re)) / (d.re * (x.re - m.re))
          have hden : 0 < d.re * (x.re - m.re) := by
            rw [show d.re * (x.re - m.re) =
              d.re * (x.re - v.re) - d.re * (m.re - v.re) by ring]; linarith
          refine ⟨1 - α, α, by dsimp only [α]; rw [sub_nonneg, div_le_one hden]; linarith,
            div_nonneg hge hden.le, by ring, ?_⟩
          apply Complex.ext
          · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, α]
            have hdm : x.re - m.re ≠ 0 :=
              fun h ↦ by rw [h, mul_zero] at hden; exact lt_irrefl 0 hden
            have hd0 : d.re ≠ 0 := fun h ↦ by rw [h, zero_mul] at hden; exact lt_irrefl 0 hden
            field_simp [hden.ne', hd0]; ring
          · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero, hxim, hm_im]; ring
        have hseg_vx : segment ℝ v x ⊆ polygonRegion P :=
          ((convex_segment x m).segment_subset hv_seg (left_mem_segment ℝ x m)).trans hseg_xm
        let t := d.re * (x.re - v.re)
        have htx : x = v + t • d := by
          apply Complex.ext
          · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, t]
            linear_combination (v.re - x.re) * hd_sq
          · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, show d.im = 0 from hd_im, mul_zero, zero_mul, add_zero, hxim]
        have ht_le : t ≤ cutMaxParam P i dir := by
          rw [cutMaxParam_eq_sSup]; refine le_csSup ?_ ⟨hge, fun τ hτ ↦ ?_⟩
          · obtain ⟨R, hR⟩ := (isBounded_polygonRegion P).subset_closedBall v
            refine ⟨max R 0, fun t' ht' ↦ ?_⟩
            have hm' := Metric.mem_closedBall.mp (hR (ht'.2 t' ⟨ht'.1, le_rfl⟩))
            have hdn : ‖d‖ = 1 := by
              have hsq : ‖d‖ ^ 2 = 1 := by
                rw [Complex.sq_norm, Complex.normSq_apply, hd_im, zero_mul, add_zero, ← sq,
                  ← sq_abs, hd_re]; norm_num
              nlinarith [norm_nonneg d]
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg ht'.1, hdn, mul_one] at hm'
            exact hm'.trans (le_max_left R 0)
          · rcases eq_or_lt_of_le hge with ht0 | htpos
            · have : τ = 0 := le_antisymm (hτ.2.trans (by linarith)) hτ.1
              rw [this, zero_smul, add_zero]; exact hseg_vx (left_mem_segment ℝ v x)
            · apply hseg_vx
              let β := τ / t
              refine ⟨1 - β, β, sub_nonneg.mpr ((div_le_one htpos).mpr hτ.2),
                div_nonneg hτ.1 htpos.le, by ring, ?_⟩
              rw [htx]; change (1 - β) • v + β • (v + t • d) = v + τ • d
              dsimp only [β]; simp only [Complex.real_smul]; push_cast
              have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
              field_simp [ht_ne]; ring
        have hx_in_c : x ∈ c := by
          let β := t / cutMaxParam P i dir
          refine ⟨1 - β, β, sub_nonneg.mpr ((div_le_one hmax_pos).mpr ht_le),
            div_nonneg hge hmax_pos.le, by ring, ?_⟩
          change (1 - β) • v + β • (v + cutMaxParam P i dir • d) = x
          rw [htx]; simp only [β, Complex.real_smul]; push_cast; field_simp [hmax_pos.ne']; ring
        exact hreach.1.2 hx_in_c
      · have hdisj : segment ℝ x m ⊆ polygonRegion P \ c := fun z hz ↦ by
          refine ⟨hseg_xm hz, fun hzc ↦ ?_⟩
          rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
          have hb_eq : b = 1 - a := by linarith
          subst hb_eq
          have hge := (hc_coords _ hzc).2
          have hrew : d.re * ((a • x + (1 - a) • m).re - v.re) =
              a * (d.re * (x.re - v.re)) + (1 - a) * (d.re * (m.re - v.re)) := by
            simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]; ring
          rw [hrew] at hge
          rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
        exact hvis.2.2.2 ⟨hdisj (right_mem_segment ℝ x m), hreach.2.trans (hjoin_seg x m hdisj)⟩
    · have hdisj : segment ℝ x m ⊆ polygonRegion P \ c := fun z hz ↦ by
        refine ⟨hseg_xm hz, fun hzc ↦ ?_⟩
        rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1
          simp only [zero_smul, one_smul, zero_add] at hzc
          linarith [(hc_coords m hzc).2]
        · have him := (hc_coords _ hzc).1
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, hm_im] at him
          have : a * (x.im - v.im) = 0 := by linear_combination him - v.im * hab
          rcases mul_eq_zero.mp this with h0 | h0
          · exact ha_pos.ne' h0
          · exact hxim (sub_eq_zero.mp h0)
      exact hvis.2.2.2 ⟨hdisj (right_mem_segment ℝ x m), hreach.2.trans (hjoin_seg x m hdisj)⟩

/-- Helper connecting `ptPos = midC + (δc / 4) • perpC` to `z_p` inside `polygonRegion P \ C0`. -/
private lemma shadow_cut_join_pos_to_zp {P : SimplePolygon ℝ ℂ}
    {vstar z_p : ℂ} {sx sy rv δc : ℝ}
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) (_hrv : 0 < rv)
    (hreflex :
      Disjoint { z ∈ ball vstar rv | 0 < sx * (z.re - vstar.re) ∧ 0 < sy * (z.im - vstar.im) }
        (polygonRegion P) ∧
      { z ∈ ball vstar rv | sx * (z.re - vstar.re) < 0 ∨ sy * (z.im - vstar.im) < 0 } ⊆
        polygonInterior P)
    (iC : Fin P.numVertices) (bC c_axis : Bool)
    (hdC : cutDir P iC bC = (if c_axis then ⟨-sx, 0⟩ else ⟨0, -sy⟩))
    (hδc_pos : 0 < δc) (hδc_rv : δc ≤ rv / 4)
    (hC0_line : ∀ z ∈ cutFirstSegment P iC bC,
      if c_axis then z.im = vstar.im ∧ sx * (z.re - vstar.re) ≤ 0
      else z.re = vstar.re ∧ sy * (z.im - vstar.im) ≤ 0)
    (hzp_P : z_p ∈ polygonRegion P) (hzp_ball : z_p ∈ ball vstar (rv / 2))
    (hzp_sign : if c_axis then 0 < sy * (z_p.im - vstar.im) else 0 < sx * (z_p.re - vstar.re)) :
    let midC := vstar + δc • cutDir P iC bC
    let perpC : ℂ := if c_axis then ⟨0, sy⟩ else ⟨sx, 0⟩
    JoinedIn (polygonRegion P \ cutFirstSegment P iC bC) (midC + (δc / 4) • perpC) z_p := by
  have hsx_sq : sx * sx = 1 := by rcases hsx with h | h <;> simp [h]
  have hsy_sq : sy * sy = 1 := by rcases hsy with h | h <;> simp [h]
  let C0 := cutFirstSegment P iC bC
  let midC : ℂ := vstar + δc • cutDir P iC bC
  let perpC : ℂ := if c_axis then ⟨0, sy⟩ else ⟨sx, 0⟩
  let ptPos : ℂ := midC + (δc / 4) • perpC
  have hperp_norm : ‖perpC‖ = 1 := by
    cases c_axis <;> simp only [perpC, Bool.false_eq_true, ↓reduceIte]
    · have hsq : ‖(⟨sx, 0⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp only [mul_zero, add_zero, hsx_sq]
      nlinarith [norm_nonneg (⟨sx, 0⟩ : ℂ)]
    · have hsq : ‖(⟨0, sy⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp only [mul_zero, zero_add, hsy_sq]
      nlinarith [norm_nonneg (⟨0, sy⟩ : ℂ)]
  have hjoin_C0 : ∀ a b : ℂ, segment ℝ a b ⊆ polygonRegion P \ C0 →
      JoinedIn (polygonRegion P \ C0) a b := fun a b hsub ↦
    ⟨{ toFun := fun u ↦ (1 - (u : ℝ)) • a + (u : ℝ) • b
       continuous_toFun := by fun_prop
       source' := by simp
       target' := by simp },
      fun u ↦ hsub ⟨1 - (u : ℝ), (u : ℝ), sub_nonneg.mpr u.2.2, u.2.1, by ring, rfl⟩⟩
  have hzp_rv : z_p ∈ ball vstar rv := Metric.ball_subset_ball (by linarith) hzp_ball
  have hptPos_rv : ptPos ∈ ball vstar rv := by
    have hd : dist ptPos vstar ≤ dist ptPos midC + dist midC vstar := dist_triangle _ _ _
    have hd1 : dist ptPos midC = δc / 4 := by
      rw [dist_eq_norm, show ptPos - midC = (δc / 4) • perpC by simp [ptPos],
        norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hperp_norm, mul_one]
    have hd2 : dist midC vstar = δc := by
      rw [dist_eq_norm, show midC - vstar = δc • cutDir P iC bC by simp [midC],
        norm_smul, Real.norm_eq_abs, abs_of_pos hδc_pos]
      have hdn : ‖cutDir P iC bC‖ = 1 := by
        rw [hdC]; cases c_axis <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have hsq : ‖(⟨0, -sy⟩ : ℂ)‖ ^ 2 = 1 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp only [mul_zero, zero_add]
            have : -sy * -sy = sy * sy := by ring
            rw [this, hsy_sq]
          nlinarith [norm_nonneg (⟨0, -sy⟩ : ℂ)]
        · have hsq : ‖(⟨-sx, 0⟩ : ℂ)‖ ^ 2 = 1 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp only [mul_zero, add_zero]
            have : -sx * -sx = sx * sx := by ring
            rw [this, hsx_sq]
          nlinarith [norm_nonneg (⟨-sx, 0⟩ : ℂ)]
      rw [hdn, mul_one]
    rw [Metric.mem_ball]; linarith
  refine hjoin_C0 ptPos z_p fun z hz ↦ ?_
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  have hball_z : a • ptPos + b • z_p ∈ ball vstar rv :=
    (convex_ball vstar rv).segment_subset hptPos_rv hzp_rv ⟨a, b, ha, hb, hab, rfl⟩
  cases c_axis <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdC hzp_sign
  · have hzp_le : sy * (z_p.im - vstar.im) ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact Set.disjoint_left.mp hreflex.1 ⟨hzp_rv, hzp_sign, hgt⟩ hzp_P
    have hptPos_re : sx * (ptPos.re - vstar.re) = δc / 4 := by
      simp only [ptPos, midC, perpC, hdC, Bool.false_eq_true, ↓reduceIte,
        Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      rw [show sx * (vstar.re + δc / 4 * sx - vstar.re) =
        (δc / 4) * (sx * sx) by ring, hsx_sq, mul_one]
    have hptPos_im : sy * (ptPos.im - vstar.im) = -δc := by
      simp only [ptPos, midC, perpC, hdC, Bool.false_eq_true, ↓reduceIte,
        Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, add_zero]
      rw [show sy * (vstar.im + δc * -sy - vstar.im) = -δc * (sy * sy) by ring, hsy_sq, mul_one]
    have hre_pos : 0 < sx * ((a • ptPos + b • z_p).re - vstar.re) := by
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      have hrew : sx * ((a • ptPos + (1 - a) • z_p).re - vstar.re) =
          a * (sx * (ptPos.re - vstar.re)) + (1 - a) * (sx * (z_p.re - vstar.re)) := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]; ring
      rw [hrew, hptPos_re]; rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
    refine ⟨?_, fun hC0 ↦ by
      have hL := hC0_line _ hC0; simp only [Bool.false_eq_true, ↓reduceIte] at hL
      rw [hL.1, sub_self, mul_zero] at hre_pos; exact lt_irrefl 0 hre_pos⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hzp_P
    · apply polygonInterior_subset_polygonRegion P; apply hreflex.2
      refine ⟨hball_z, Or.inr ?_⟩
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      have hrew : sy * ((a • ptPos + (1 - a) • z_p).im - vstar.im) =
          a * (sy * (ptPos.im - vstar.im)) + (1 - a) * (sy * (z_p.im - vstar.im)) := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]; ring
      rw [hrew, hptPos_im]; nlinarith
  · have hzp_le : sx * (z_p.re - vstar.re) ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact Set.disjoint_left.mp hreflex.1 ⟨hzp_rv, hgt, hzp_sign⟩ hzp_P
    have hptPos_im : sy * (ptPos.im - vstar.im) = δc / 4 := by
      simp only [ptPos, midC, perpC, hdC, ↓reduceIte,
        Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, add_zero]
      rw [show sy * (vstar.im + δc / 4 * sy - vstar.im) =
        (δc / 4) * (sy * sy) by ring, hsy_sq, mul_one]
    have hptPos_re : sx * (ptPos.re - vstar.re) = -δc := by
      simp only [ptPos, midC, perpC, hdC, ↓reduceIte,
        Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      rw [show sx * (vstar.re + δc * -sx - vstar.re) = -δc * (sx * sx) by ring, hsx_sq, mul_one]
    have him_pos : 0 < sy * ((a • ptPos + b • z_p).im - vstar.im) := by
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      have hrew : sy * ((a • ptPos + (1 - a) • z_p).im - vstar.im) =
          a * (sy * (ptPos.im - vstar.im)) + (1 - a) * (sy * (z_p.im - vstar.im)) := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]; ring
      rw [hrew, hptPos_im]; rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
    refine ⟨?_, fun hC0 ↦ by
      have hL := hC0_line _ hC0; simp only [↓reduceIte] at hL
      rw [hL.1, sub_self, mul_zero] at him_pos; exact lt_irrefl 0 him_pos⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hzp_P
    · apply polygonInterior_subset_polygonRegion P; apply hreflex.2
      refine ⟨hball_z, Or.inl ?_⟩
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      have hrew : sx * ((a • ptPos + (1 - a) • z_p).re - vstar.re) =
          a * (sx * (ptPos.re - vstar.re)) + (1 - a) * (sx * (z_p.re - vstar.re)) := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]; ring
      rw [hrew, hptPos_re]; nlinarith

/-- Helper connecting `ptNeg = midC - (δc / 4) • perpC` to `cutMid P iC` inside `polygonRegion P \
C0`. -/
private lemma shadow_cut_join_neg_to_mid {P : SimplePolygon ℝ ℂ}
    {vstar : ℂ} {sx sy rv δc : ℝ}
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1)
    (hrays_bd : ∀ t ∈ Ioo 0 rv,
      (⟨vstar.re + t * sx, vstar.im⟩ : ℂ) ∈ polygonBoundary P ∧
      (⟨vstar.re, vstar.im + t * sy⟩ : ℂ) ∈ polygonBoundary P)
    (hreflex :
      Disjoint { z ∈ ball vstar rv | 0 < sx * (z.re - vstar.re) ∧ 0 < sy * (z.im - vstar.im) }
        (polygonRegion P) ∧
      { z ∈ ball vstar rv | sx * (z.re - vstar.re) < 0 ∨ sy * (z.im - vstar.im) < 0 } ⊆
        polygonInterior P)
    (iC : Fin P.numVertices) (bC c_axis : Bool)
    (hvC : cutStart P iC bC = vstar)
    (hdC : cutDir P iC bC = (if c_axis then ⟨-sx, 0⟩ else ⟨0, -sy⟩))
    (hδc_pos : 0 < δc) (hδc_rv : δc ≤ rv / 4)
    (hC0_line : ∀ z ∈ cutFirstSegment P iC bC,
      if c_axis then z.im = vstar.im ∧ sx * (z.re - vstar.re) ≤ 0
      else z.re = vstar.re ∧ sy * (z.im - vstar.im) ≤ 0) :
    let midC := vstar + δc • cutDir P iC bC
    let perpC : ℂ := if c_axis then ⟨0, sy⟩ else ⟨sx, 0⟩
    JoinedIn (polygonRegion P \ cutFirstSegment P iC bC) (midC -
      (δc / 4) • perpC) (cutMid P iC) := by
  have hsx_sq : sx * sx = 1 := by rcases hsx with h | h <;> simp [h]
  have hsy_sq : sy * sy = 1 := by rcases hsy with h | h <;> simp [h]
  let C0 := cutFirstSegment P iC bC
  let midC : ℂ := vstar + δc • cutDir P iC bC
  let perpC : ℂ := if c_axis then ⟨0, sy⟩ else ⟨sx, 0⟩
  let ptNeg : ℂ := midC - (δc / 4) • perpC
  have hne_edge : cutStart P iC bC ≠ cutPrev P iC bC := by
    cases bC <;> simp only [cutStart_eq_ite, cutPrev_eq_ite, Bool.false_eq_true, ↓reduceIte]
    · exact polygon_edge_endpoints_ne P iC
    · exact (polygon_edge_endpoints_ne P iC).symm
  have hlen_pos : 0 < ‖cutStart P iC bC - cutPrev P iC bC‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne_edge)
  have hjoin_C0 : ∀ a b : ℂ, segment ℝ a b ⊆ polygonRegion P \ C0 →
      JoinedIn (polygonRegion P \ C0) a b := fun a b hsub ↦
    ⟨{ toFun := fun u ↦ (1 - (u : ℝ)) • a + (u : ℝ) • b
       continuous_toFun := by fun_prop
       source' := by simp
       target' := by simp },
      fun u ↦ hsub ⟨1 - (u : ℝ), (u : ℝ), sub_nonneg.mpr u.2.2, u.2.1, by ring, rfl⟩⟩
  let εE : ℝ := min (δc / 4) (‖cutStart P iC bC - cutPrev P iC bC‖ / 2)
  have hεE_pos : 0 < εE := lt_min (by linarith) (half_pos hlen_pos)
  have hmid_eq : cutMid P iC = (1 / 2 : ℝ) • vstar + (1 / 2 : ℝ) • cutPrev P iC bC := by
    rw [← hvC]; cases bC <;> simp [cutMid_eq_midpoint, cutStart_eq_ite, cutPrev_eq_ite, add_comm]
  have hmul : cutStart P iC bC - cutPrev P iC bC =
      (‖cutStart P iC bC - cutPrev P iC bC‖ : ℂ) * cutDir P iC bC := by
    rw [cutDir_eq_div]
    exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hlen_pos.ne')).symm
  have hedge_sub : segment ℝ vstar (cutPrev P iC bC) ⊆ polygonRegion P := by
    have hseg_eq' : segment ℝ vstar (cutPrev P iC bC) =
        segment ℝ (P.toPolygon iC) (P.toPolygon (finRotate P.numVertices iC)) := by
      cases bC
      · simp only [cutPrev_eq_ite, Bool.false_eq_true, ↓reduceIte]; rw [← hvC]; rfl
      · simp only [cutPrev_eq_ite, ↓reduceIte]; rw [← hvC, segment_symm]; rfl
    rw [hseg_eq']
    exact (edge_segment_subset_polygonBoundary P iC).trans (polygonBoundary_subset_polygonRegion P)
  cases c_axis <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdC
  · have hprev_eq : cutPrev P iC bC =
        ⟨vstar.re, vstar.im + ‖cutStart P iC bC - cutPrev P iC bC‖ * sy⟩ := by
      rw [hdC] at hmul; apply Complex.ext
      · have := congrArg Complex.re hmul; conv_lhs at this => rw [hvC]
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, zero_mul, sub_zero] at this; linarith
      · have := congrArg Complex.im hmul; conv_lhs at this => rw [hvC]
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, add_zero] at this; linarith
    let p2 : ℂ := ⟨vstar.re - (δc / 4) * sx, vstar.im + εE * sy⟩
    let p3 : ℂ := ⟨vstar.re, vstar.im + εE * sy⟩
    have hptNeg_eq : ptNeg = ⟨vstar.re - (δc / 4) * sx, vstar.im - δc * sy⟩ := by
      apply Complex.ext
      · simp only [ptNeg, midC, perpC, hdC, Bool.false_eq_true, ↓reduceIte,
          Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      · simp only [ptNeg, midC, perpC, hdC, Bool.false_eq_true, ↓reduceIte,
          Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]; ring
    have hεr : εE ≤ δc / 4 := min_le_left _ _
    have hptNeg_rv : ptNeg ∈ ball vstar rv := by
      rw [Metric.mem_ball, dist_eq_norm, hptNeg_eq,
        show (⟨vstar.re - (δc / 4) * sx, vstar.im - δc * sy⟩ : ℂ) - vstar =
          ⟨-(δc / 4 * sx), -(δc * sy)⟩ by apply Complex.ext <;> simp]
      have hsq : ‖(⟨-(δc / 4 * sx), -(δc * sy)⟩ : ℂ)‖ ^ 2 = (δc / 4) ^ 2 + δc ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp only
        have : -(δc / 4 * sx) * -(δc / 4 * sx) + -(δc * sy) * -(δc * sy) =
          (δc / 4) ^ 2 * (sx * sx) + δc ^ 2 * (sy * sy) := by ring
        rw [this, hsx_sq, hsy_sq]; ring
      nlinarith [norm_nonneg (⟨-(δc / 4 * sx), -(δc * sy)⟩ : ℂ)]
    have hp2_rv : p2 ∈ ball vstar rv := by
      rw [Metric.mem_ball, dist_eq_norm,
        show p2 - vstar = ⟨-(δc / 4 * sx), εE * sy⟩ by apply Complex.ext <;> simp [p2]]
      have hsq : ‖(⟨-(δc / 4 * sx), εE * sy⟩ : ℂ)‖ ^ 2 = (δc / 4) ^ 2 + εE ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp only
        have : -(δc / 4 * sx) * -(δc / 4 * sx) + εE * sy * (εE * sy) =
          (δc / 4) ^ 2 * (sx * sx) + εE ^ 2 * (sy * sy) := by ring
        rw [this, hsx_sq, hsy_sq]; ring
      nlinarith [norm_nonneg (⟨-(δc / 4 * sx), εE * sy⟩ : ℂ)]
    have hp3_rv : p3 ∈ ball vstar rv := by
      rw [Metric.mem_ball, dist_eq_norm,
        show p3 - vstar = ((εE * sy : ℝ) : ℂ) * Complex.I by apply Complex.ext <;> simp [p3],
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos hεE_pos, show |sy| = 1 by rcases hsy with h | h <;> simp [h], mul_one]
      linarith
    have hj12 : JoinedIn (polygonRegion P \ C0) ptNeg p2 := hjoin_C0 _ _ fun z hz ↦ by
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have hre : (a • ptNeg + b • p2).re = vstar.re - (δc / 4) * sx := by
        rw [hptNeg_eq]; simp only [p2, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        linear_combination (vstar.re - δc / 4 * sx) * hab
      have hneg : sx * ((a • ptNeg + b • p2).re - vstar.re) < 0 := by
        rw [hre, show sx * (vstar.re - δc / 4 * sx - vstar.re) =
          -(δc / 4) * (sx * sx) by ring, hsx_sq]
        linarith
      refine ⟨polygonInterior_subset_polygonRegion P (hreflex.2
        ⟨(convex_ball vstar rv).segment_subset hptNeg_rv hp2_rv ⟨a, b, ha, hb, hab, rfl⟩,
          Or.inl hneg⟩),
        fun hC0 ↦ by
          have hL := hC0_line _ hC0; simp only [Bool.false_eq_true, ↓reduceIte] at hL
          rw [hL.1, sub_self, mul_zero] at hneg; exact lt_irrefl 0 hneg⟩
    have hj23 : JoinedIn (polygonRegion P \ C0) p2 p3 := hjoin_C0 _ _ fun z hz ↦ by
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have him : (a • p2 + b • p3).im = vstar.im + εE * sy := by
        simp only [p2, p3, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]; linear_combination (vstar.im + εE * sy) * hab
      have hpos_im : 0 < sy * ((a • p2 + b • p3).im - vstar.im) := by
        rw [him, show sy * (vstar.im + εE * sy - vstar.im) =
          εE * (sy * sy) by ring, hsy_sq]; linarith
      refine ⟨?_, fun hC0 ↦ by
        have hL := hC0_line _ hC0; simp only [Bool.false_eq_true,
          ↓reduceIte] at hL; linarith [hL.2]⟩
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simp only [zero_smul, one_smul, zero_add]
        exact polygonBoundary_subset_polygonRegion P (hrays_bd εE ⟨hεE_pos, by linarith⟩).2
      · have hre : (a • p2 + b • p3).re - vstar.re = -(a * (δc / 4)) * sx := by
          simp only [p2, p3, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]; linear_combination vstar.re * hab
        have hneg : sx * ((a • p2 + b • p3).re - vstar.re) < 0 := by
          rw [hre, show sx * (-(a * (δc / 4)) * sx) = -(a * (δc / 4)) * (sx * sx) by ring, hsx_sq]
          nlinarith
        exact polygonInterior_subset_polygonRegion P (hreflex.2
          ⟨(convex_ball vstar rv).segment_subset hp2_rv hp3_rv ⟨a, b, ha, hb, hab, rfl⟩,
            Or.inl hneg⟩)
    have hj3m : JoinedIn (polygonRegion P \ C0) p3 (cutMid P iC) := hjoin_C0 _ _ fun z hz ↦ by
      have hp3_edge : p3 ∈ segment ℝ vstar (cutPrev P iC bC) := by
        let α := εE / ‖cutStart P iC bC - cutPrev P iC bC‖
        have hα1 : α ≤ 1 := (div_le_one hlen_pos).mpr ((min_le_right _ _).trans (by linarith))
        refine ⟨1 - α, α, by linarith, div_nonneg hεE_pos.le hlen_pos.le, by ring, ?_⟩
        conv_lhs => rw [hprev_eq]
        apply Complex.ext
        · simp only [p3, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]; ring
        · simp only [p3, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, α]; field_simp [hlen_pos.ne']; ring
      have hmid_edge : cutMid P iC ∈ segment ℝ vstar (cutPrev P iC bC) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid_eq.symm⟩
      refine ⟨((convex_segment _ _).segment_subset hp3_edge hmid_edge).trans hedge_sub hz,
        fun hC0 ↦ ?_⟩
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have hmid_im : (cutMid P iC).im - vstar.im =
        (‖cutStart P iC bC - cutPrev P iC bC‖ / 2) * sy := by
        conv_lhs => rw [hmid_eq, hprev_eq]
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
      have hzim : (a • p3 + b • cutMid P iC).im - vstar.im =
          (a * εE + b * (‖cutStart P iC bC - cutPrev P iC bC‖ / 2)) * sy := by
        simp only [p3, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]; linear_combination b * hmid_im + vstar.im * hab
      have hpos_im : 0 < sy * ((a • p3 + b • cutMid P iC).im - vstar.im) := by
        rw [hzim, show sy * ((a * εE + b * (‖cutStart P iC bC - cutPrev P iC bC‖ / 2)) * sy) =
          (a * εE + b * (‖cutStart P iC bC - cutPrev P iC bC‖ / 2)) * (sy * sy) by ring, hsy_sq]
        have hε_le : εE ≤ ‖cutStart P iC bC - cutPrev P iC bC‖ / 2 := min_le_right _ _
        nlinarith
      have hL := hC0_line _ hC0; simp only [Bool.false_eq_true, ↓reduceIte] at hL; linarith [hL.2]
    exact (hj12.trans hj23).trans hj3m
  · have hprev_eq : cutPrev P iC bC =
        ⟨vstar.re + ‖cutStart P iC bC - cutPrev P iC bC‖ * sx, vstar.im⟩ := by
      rw [hdC] at hmul; apply Complex.ext
      · have := congrArg Complex.re hmul; conv_lhs at this => rw [hvC]
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero] at this; linarith
      · have := congrArg Complex.im hmul; conv_lhs at this => rw [hvC]
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, zero_mul, add_zero] at this; linarith
    let p2 : ℂ := ⟨vstar.re + εE * sx, vstar.im - (δc / 4) * sy⟩
    let p3 : ℂ := ⟨vstar.re + εE * sx, vstar.im⟩
    have hptNeg_eq : ptNeg = ⟨vstar.re - δc * sx, vstar.im - (δc / 4) * sy⟩ := by
      apply Complex.ext
      · simp only [ptNeg, midC, perpC, hdC, ↓reduceIte,
          Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]; ring
      · simp only [ptNeg, midC, perpC, hdC, ↓reduceIte,
          Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
    have hεr : εE ≤ δc / 4 := min_le_left _ _
    have hptNeg_rv : ptNeg ∈ ball vstar rv := by
      rw [Metric.mem_ball, dist_eq_norm, hptNeg_eq,
        show (⟨vstar.re - δc * sx, vstar.im - (δc / 4) * sy⟩ : ℂ) - vstar =
          ⟨-(δc * sx), -(δc / 4 * sy)⟩ by apply Complex.ext <;> simp]
      have hsq : ‖(⟨-(δc * sx), -(δc / 4 * sy)⟩ : ℂ)‖ ^ 2 = δc ^ 2 + (δc / 4) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp only
        have : -(δc * sx) * -(δc * sx) + -(δc / 4 * sy) * -(δc / 4 * sy) =
          δc ^ 2 * (sx * sx) + (δc / 4) ^ 2 * (sy * sy) := by ring
        rw [this, hsx_sq, hsy_sq]; ring
      nlinarith [norm_nonneg (⟨-(δc * sx), -(δc / 4 * sy)⟩ : ℂ)]
    have hp2_rv : p2 ∈ ball vstar rv := by
      rw [Metric.mem_ball, dist_eq_norm,
        show p2 - vstar = ⟨εE * sx, -(δc / 4 * sy)⟩ by apply Complex.ext <;> simp [p2]]
      have hsq : ‖(⟨εE * sx, -(δc / 4 * sy)⟩ : ℂ)‖ ^ 2 = εE ^ 2 + (δc / 4) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp only
        have : εE * sx * (εE * sx) + -(δc / 4 * sy) * -(δc / 4 * sy) =
          εE ^ 2 * (sx * sx) + (δc / 4) ^ 2 * (sy * sy) := by ring
        rw [this, hsx_sq, hsy_sq]; ring
      nlinarith [norm_nonneg (⟨εE * sx, -(δc / 4 * sy)⟩ : ℂ)]
    have hp3_rv : p3 ∈ ball vstar rv := by
      rw [Metric.mem_ball, dist_eq_norm,
        show p3 - vstar = ((εE * sx : ℝ) : ℂ) by apply Complex.ext <;> simp [p3],
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hεE_pos,
        show |sx| = 1 by rcases hsx with h | h <;> simp [h], mul_one]
      linarith
    have hj12 : JoinedIn (polygonRegion P \ C0) ptNeg p2 := hjoin_C0 _ _ fun z hz ↦ by
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have him : (a • ptNeg + b • p2).im = vstar.im - (δc / 4) * sy := by
        rw [hptNeg_eq]; simp only [p2, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        linear_combination (vstar.im - δc / 4 * sy) * hab
      have hneg : sy * ((a • ptNeg + b • p2).im - vstar.im) < 0 := by
        rw [him, show sy * (vstar.im - δc / 4 * sy - vstar.im) =
          -(δc / 4) * (sy * sy) by ring, hsy_sq]
        linarith
      refine ⟨polygonInterior_subset_polygonRegion P (hreflex.2
        ⟨(convex_ball vstar rv).segment_subset hptNeg_rv hp2_rv ⟨a, b, ha, hb, hab, rfl⟩,
          Or.inr hneg⟩),
        fun hC0 ↦ by
          have hL := hC0_line _ hC0; simp only [↓reduceIte] at hL
          rw [hL.1, sub_self, mul_zero] at hneg; exact lt_irrefl 0 hneg⟩
    have hj23 : JoinedIn (polygonRegion P \ C0) p2 p3 := hjoin_C0 _ _ fun z hz ↦ by
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have hre : (a • p2 + b • p3).re = vstar.re + εE * sx := by
        simp only [p2, p3, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]; linear_combination (vstar.re + εE * sx) * hab
      have hpos_re : 0 < sx * ((a • p2 + b • p3).re - vstar.re) := by
        rw [hre, show sx * (vstar.re + εE * sx - vstar.re) =
          εE * (sx * sx) by ring, hsx_sq]; linarith
      refine ⟨?_, fun hC0 ↦ by
        have hL := hC0_line _ hC0; simp only [↓reduceIte] at hL; linarith [hL.2]⟩
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simp only [zero_smul, one_smul, zero_add]
        exact polygonBoundary_subset_polygonRegion P (hrays_bd εE ⟨hεE_pos, by linarith⟩).1
      · have him : (a • p2 + b • p3).im - vstar.im = -(a * (δc / 4)) * sy := by
          simp only [p2, p3, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]; linear_combination vstar.im * hab
        have hneg : sy * ((a • p2 + b • p3).im - vstar.im) < 0 := by
          rw [him, show sy * (-(a * (δc / 4)) * sy) = -(a * (δc / 4)) * (sy * sy) by ring, hsy_sq]
          nlinarith
        exact polygonInterior_subset_polygonRegion P (hreflex.2
          ⟨(convex_ball vstar rv).segment_subset hp2_rv hp3_rv ⟨a, b, ha, hb, hab, rfl⟩,
            Or.inr hneg⟩)
    have hj3m : JoinedIn (polygonRegion P \ C0) p3 (cutMid P iC) := hjoin_C0 _ _ fun z hz ↦ by
      have hp3_edge : p3 ∈ segment ℝ vstar (cutPrev P iC bC) := by
        let α := εE / ‖cutStart P iC bC - cutPrev P iC bC‖
        have hα1 : α ≤ 1 := (div_le_one hlen_pos).mpr ((min_le_right _ _).trans (by linarith))
        refine ⟨1 - α, α, by linarith, div_nonneg hεE_pos.le hlen_pos.le, by ring, ?_⟩
        conv_lhs => rw [hprev_eq]
        apply Complex.ext
        · simp only [p3, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, α]; field_simp [hlen_pos.ne']; ring
        · simp only [p3, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]; ring
      have hmid_edge : cutMid P iC ∈ segment ℝ vstar (cutPrev P iC bC) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid_eq.symm⟩
      refine ⟨((convex_segment _ _).segment_subset hp3_edge hmid_edge).trans hedge_sub hz,
        fun hC0 ↦ ?_⟩
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have hmid_re : (cutMid P iC).re - vstar.re =
        (‖cutStart P iC bC - cutPrev P iC bC‖ / 2) * sx := by
        conv_lhs => rw [hmid_eq, hprev_eq]
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
      have hzre : (a • p3 + b • cutMid P iC).re - vstar.re =
          (a * εE + b * (‖cutStart P iC bC - cutPrev P iC bC‖ / 2)) * sx := by
        simp only [p3, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]; linear_combination b * hmid_re + vstar.re * hab
      have hpos_re : 0 < sx * ((a • p3 + b • cutMid P iC).re - vstar.re) := by
        rw [hzre, show sx * ((a * εE + b * (‖cutStart P iC bC - cutPrev P iC bC‖ / 2)) * sx) =
          (a * εE + b * (‖cutStart P iC bC - cutPrev P iC bC‖ / 2)) * (sx * sx) by ring, hsx_sq]
        have hε_le : εE ≤ ‖cutStart P iC bC - cutPrev P iC bC‖ / 2 := min_le_right _ _
        nlinarith
      have hL := hC0_line _ hC0; simp only [↓reduceIte] at hL; linarith [hL.2]
    exact (hj12.trans hj23).trans hj3m

/-- Given a reflex vertex `vstar` with quadrant data and an entering cut `(iC, bC)` whose
first-hit crosscut `C0` separates `s` via a point `z_p ∈ ball vstar (rv / 2)` on the
exterior-quadrant side of `C0`, proves `cutMid P iC ∈ cutPocket P s (cutSegment P iC bC)`. -/
private lemma shadow_cut_mid_in_pocket {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s vstar z_p : ℂ} {sx sy rv : ℝ}
    (hvstar_bd : vstar ∈ polygonBoundary P)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) (hrv : 0 < rv)
    (hrays_bd : ∀ t ∈ Ioo 0 rv,
      (⟨vstar.re + t * sx, vstar.im⟩ : ℂ) ∈ polygonBoundary P ∧
      (⟨vstar.re, vstar.im + t * sy⟩ : ℂ) ∈ polygonBoundary P)
    (hreflex :
      Disjoint { z ∈ ball vstar rv | 0 < sx * (z.re - vstar.re) ∧ 0 < sy * (z.im - vstar.im) }
        (polygonRegion P) ∧
      { z ∈ ball vstar rv | sx * (z.re - vstar.re) < 0 ∨ sy * (z.im - vstar.im) < 0 } ⊆
        polygonInterior P)
    (iC : Fin P.numVertices) (bC : Bool) (c_axis : Bool)
    (hvC : cutStart P iC bC = vstar)
    (hdC : cutDir P iC bC = (if c_axis then ⟨-sx, 0⟩ else ⟨0, -sy⟩))
    (henterC : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (0 : ℝ) ε,
      cutStart P iC bC + t • cutDir P iC bC ∈ polygonInterior P)
    (hzp_ball : z_p ∈ ball vstar (rv / 2))
    (hzp_sign : if c_axis then 0 < sy * (z_p.im - vstar.im) else 0 < sx * (z_p.re - vstar.re))
    (hjoin_s_zp : JoinedIn (polygonRegion P \ cutFirstSegment P iC bC) s z_p) :
    cutMid P iC ∈ cutPocket P s (cutSegment P iC bC) := by
  let C0 := cutFirstSegment P iC bC
  have hsx_sq : sx * sx = 1 := by rcases hsx with h | h <;> simp [h]
  have hsy_sq : sy * sy = 1 := by rcases hsy with h | h <;> simp [h]
  obtain ⟨hfC_pos, _, hfC_bd, _, hfC_open, hfC_sub, _, _⟩ :=
    cutSegment_properties hP s iC bC henterC
  have hm_P : cutMid P iC ∈ polygonRegion P :=
    polygonBoundary_subset_polygonRegion P (edge_segment_subset_polygonBoundary P iC
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩)
  refine ⟨hm_P, fun hreach ↦ ?_⟩
  have hne_C0 : vstar ≠ cutFirstEnd P iC bC := fun h ↦ by
    have h0 : cutFirstParam P iC bC • cutDir P iC bC = 0 := by
      have : vstar + cutFirstParam P iC bC • cutDir P iC bC = vstar := by
        simpa [cutFirstEnd_eq_add, hvC] using h.symm
      simpa using this
    rcases smul_eq_zero.mp h0 with h1 | h1
    · exact hfC_pos.ne' h1
    · rcases cutDir_axis_unit hP iC bC with ⟨_, him⟩ | ⟨hre, _⟩
      · rw [h1] at him; simp at him
      · rw [h1] at hre; simp at hre
  obtain ⟨P₁, P₂, hP₁, hP₂, hunP, hinP, hfrP₁, hfrP₂, _⟩ :=
    crosscut_split_polygonRegion hne_C0 hvstar_bd hfC_bd (hvC ▸ hfC_open)
  have hC0_eq : segment ℝ vstar (cutFirstEnd P iC bC) = C0 := by
    simp [C0, cutFirstSegment_eq_segment, hvC]
  rw [hC0_eq] at hinP hfrP₁ hfrP₂
  have hzp_to_m : JoinedIn (polygonRegion P \ C0) z_p (cutMid P iC) :=
    hjoin_s_zp.symm.trans (hreach.2.mono fun z ⟨h1, h2⟩ ↦ ⟨h1, fun h0 ↦ h2 (hfC_sub h0)⟩)
  let δc : ℝ := min (rv / 4) (cutFirstParam P iC bC / 4)
  have hδc_pos : 0 < δc := lt_min (by linarith) (by linarith)
  have hC0_line : ∀ z ∈ C0, if c_axis then z.im = vstar.im ∧ sx * (z.re - vstar.re) ≤ 0
      else z.re = vstar.re ∧ sy * (z.im - vstar.im) ≤ 0 := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have ha_eq : a = 1 - b := by linarith
    subst ha_eq
    rw [cutFirstEnd_eq_add]; rw [hvC, hdC]
    cases c_axis <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · constructor
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        rw [show sy * ((1 - b) * vstar.im + b * (vstar.im +
          cutFirstParam P iC bC * -sy) - vstar.im) =
          -(b * cutFirstParam P iC bC) * (sy * sy) by ring, hsy_sq]; nlinarith
    · constructor
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_mul, add_zero]; ring
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        rw [show sx * ((1 - b) * vstar.re + b * (vstar.re +
          cutFirstParam P iC bC * -sx) - vstar.re) =
          -(b * cutFirstParam P iC bC) * (sx * sx) by ring, hsx_sq]; nlinarith
  let midC : ℂ := vstar + δc • cutDir P iC bC
  have hmidC_open : midC ∈ openSegment ℝ vstar (cutFirstEnd P iC bC) := by
    let α := δc / cutFirstParam P iC bC
    have hδ_lt : δc < cutFirstParam P iC bC := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨1 - α, α, sub_pos.mpr ((div_lt_one hfC_pos).mpr hδ_lt), div_pos hδc_pos hfC_pos,
      by ring, ?_⟩
    change (1 - α) • vstar + α • (cutStart P iC bC + cutFirstParam P iC bC • cutDir P iC bC) = midC
    rw [hvC]; dsimp only [midC, α]; simp only [Complex.real_smul]; push_cast
    field_simp [hfC_pos.ne']; ring
  have hmidC_ball_int : ball midC (δc / 2) ⊆ polygonInterior P := fun z hz ↦ by
    apply hreflex.2
    have hz_dist : dist z vstar < rv := by
      have hd_mid : dist midC vstar = δc := by
        rw [dist_eq_norm, show midC - vstar = δc • cutDir P iC bC by simp [midC],
          norm_smul, Real.norm_eq_abs, abs_of_pos hδc_pos]
        have hdn : ‖cutDir P iC bC‖ = 1 := by
          rw [hdC]; cases c_axis <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · have hsq : ‖(⟨0, -sy⟩ : ℂ)‖ ^ 2 = 1 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; simp only [mul_zero, zero_add]
              have : -sy * -sy = sy * sy := by ring
              rw [this, hsy_sq]
            nlinarith [norm_nonneg (⟨0, -sy⟩ : ℂ)]
          · have hsq : ‖(⟨-sx, 0⟩ : ℂ)‖ ^ 2 = 1 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; simp only [mul_zero, add_zero]
              have : -sx * -sx = sx * sx := by ring
              rw [this, hsx_sq]
            nlinarith [norm_nonneg (⟨-sx, 0⟩ : ℂ)]
        rw [hdn, mul_one]
      have hδr : δc ≤ rv / 4 := min_le_left _ _
      have hzm : dist z midC < δc / 2 := Metric.mem_ball.mp hz
      linarith [dist_triangle z midC vstar]
    refine ⟨Metric.mem_ball.mpr hz_dist, ?_⟩
    have hzm : ‖z - midC‖ < δc / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    cases c_axis <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdC ⊢
    · right
      have him_mid : midC.im - vstar.im = -δc * sy := by
        simp only [midC, hdC, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
      have him_d : |z.im - midC.im| < δc / 2 := (Complex.abs_im_le_norm (z - midC)).trans_lt hzm
      have habs : |sy * (z.im - midC.im)| < δc / 2 := by
        rw [abs_mul, show |sy| = 1 by rcases hsy with h | h <;> simp [h], one_mul]; exact him_d
      have hrew : sy * (z.im - vstar.im) = sy * (z.im - midC.im) - δc * (sy * sy) := by
        linear_combination sy * him_mid
      rw [hrew, hsy_sq]; linarith [(abs_lt.mp habs).2]
    · left
      have hre_mid : midC.re - vstar.re = -δc * sx := by
        simp only [midC, hdC, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
      have hre_d : |z.re - midC.re| < δc / 2 := (Complex.abs_re_le_norm (z - midC)).trans_lt hzm
      have habs : |sx * (z.re - midC.re)| < δc / 2 := by
        rw [abs_mul, show |sx| = 1 by rcases hsx with h | h <;> simp [h], one_mul]; exact hre_d
      have hrew : sx * (z.re - vstar.re) = sx * (z.re - midC.re) - δc * (sx * sx) := by
        linear_combination sx * hre_mid
      rw [hrew, hsx_sq]; linarith [(abs_lt.mp habs).2]
  let perpC : ℂ := if c_axis then ⟨0, sy⟩ else ⟨sx, 0⟩
  let ptPos : ℂ := midC + (δc / 4) • perpC
  let ptNeg : ℂ := midC - (δc / 4) • perpC
  let BposC : Set ℂ := ball midC (δc / 2) ∩
    { z : ℂ | if c_axis then 0 < sy * (z.im - vstar.im) else 0 < sx * (z.re - vstar.re) }
  let BnegC : Set ℂ := ball midC (δc / 2) ∩
    { z : ℂ | if c_axis then sy * (z.im - vstar.im) < 0 else sx * (z.re - vstar.re) < 0 }
  have hperp_norm : ‖perpC‖ = 1 := by
    cases c_axis <;> simp only [perpC, Bool.false_eq_true, ↓reduceIte]
    · have hsq : ‖(⟨sx, 0⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp only [mul_zero, add_zero, hsx_sq]
      nlinarith [norm_nonneg (⟨sx, 0⟩ : ℂ)]
    · have hsq : ‖(⟨0, sy⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp only [mul_zero, zero_add, hsy_sq]
      nlinarith [norm_nonneg (⟨0, sy⟩ : ℂ)]
  have hptPos_mem : ptPos ∈ BposC := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show ptPos - midC = (δc / 4) • perpC by simp [ptPos],
        norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hperp_norm, mul_one]; linarith
    · cases c_axis <;> simp only [ptPos, midC, perpC, hdC, mem_ofPred_eq, Bool.false_eq_true,
      ↓reduceIte]
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
        rw [show sx * (vstar.re + δc / 4 * sx - vstar.re) =
          (δc / 4) * (sx * sx) by ring, hsx_sq]; linarith
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_mul, add_zero]
        rw [show sy * (vstar.im + δc / 4 * sy - vstar.im) =
          (δc / 4) * (sy * sy) by ring, hsy_sq]; linarith
  have hptNeg_mem : ptNeg ∈ BnegC := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show ptNeg - midC = -((δc / 4) • perpC) by simp [ptNeg],
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hperp_norm,
          mul_one]; linarith
    · cases c_axis <;> simp only [ptNeg, midC, perpC, hdC, mem_ofPred_eq, Bool.false_eq_true,
      ↓reduceIte]
      · simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
        rw [show sx * (vstar.re - δc / 4 * sx - vstar.re) =
          -(δc / 4) * (sx * sx) by ring, hsx_sq]; linarith
      · simp only [Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
        rw [show sy * (vstar.im - δc / 4 * sy - vstar.im) =
          -(δc / 4) * (sy * sy) by ring, hsy_sq]; linarith
  have hBpos_conn : IsConnected BposC := by
    refine Convex.isConnected ((convex_ball midC (δc / 2)).inter ?_) ⟨ptPos, hptPos_mem⟩
    intro a ha b hb u1 u2 hu1 hu2 hu12
    have hu2_eq : u2 = 1 - u1 := by linarith
    subst hu2_eq
    cases c_axis <;> simp only [mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte] at ha hb ⊢
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hrew : sx * (u1 * a.re + (1 - u1) * b.re - vstar.re) =
          u1 * (sx * (a.re - vstar.re)) + (1 - u1) * (sx * (b.re - vstar.re)) := by ring
      rw [hrew]; rcases eq_or_lt_of_le hu1 with rfl | hu1' <;> nlinarith
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      have hrew : sy * (u1 * a.im + (1 - u1) * b.im - vstar.im) =
          u1 * (sy * (a.im - vstar.im)) + (1 - u1) * (sy * (b.im - vstar.im)) := by ring
      rw [hrew]; rcases eq_or_lt_of_le hu1 with rfl | hu1' <;> nlinarith
  have hBneg_conn : IsConnected BnegC := by
    refine Convex.isConnected ((convex_ball midC (δc / 2)).inter ?_) ⟨ptNeg, hptNeg_mem⟩
    intro a ha b hb u1 u2 hu1 hu2 hu12
    have hu2_eq : u2 = 1 - u1 := by linarith
    subst hu2_eq
    cases c_axis <;> simp only [mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte] at ha hb ⊢
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hrew : sx * (u1 * a.re + (1 - u1) * b.re - vstar.re) =
          u1 * (sx * (a.re - vstar.re)) + (1 - u1) * (sx * (b.re - vstar.re)) := by ring
      rw [hrew]; rcases eq_or_lt_of_le hu1 with rfl | hu1' <;> nlinarith
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      have hrew : sy * (u1 * a.im + (1 - u1) * b.im - vstar.im) =
          u1 * (sy * (a.im - vstar.im)) + (1 - u1) * (sy * (b.im - vstar.im)) := by ring
      rw [hrew]; rcases eq_or_lt_of_le hu1 with rfl | hu1' <;> nlinarith
  have hball_C0 : ∀ z ∈ ball midC (δc / 2),
      (if c_axis then z.im = vstar.im else z.re = vstar.re) → z ∈ C0 := by
    intro z hz hcoord
    have hzm : ‖z - midC‖ < δc / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have hδf : δc ≤ cutFirstParam P iC bC / 4 := min_le_right _ _
    cases c_axis <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdC hcoord ⊢
    · let τ := -(sy * (z.im - vstar.im))
      have him_mid : midC.im - vstar.im = -δc * sy := by
        simp only [midC, hdC, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
      have him_d : |z.im - midC.im| < δc / 2 := (Complex.abs_im_le_norm (z - midC)).trans_lt hzm
      have habs : |sy * (z.im - midC.im)| < δc / 2 := by
        rw [abs_mul, show |sy| = 1 by rcases hsy with h | h <;> simp [h], one_mul]; exact him_d
      have hτ_eq : τ = δc - sy * (z.im - midC.im) := by
        dsimp only [τ]; linear_combination -(sy * him_mid) + δc * hsy_sq
      have hτ_pos : 0 < τ := by linarith [(abs_lt.mp habs).2]
      have hτ_le : τ ≤ cutFirstParam P iC bC := by linarith [(abs_lt.mp habs).1]
      let α := τ / cutFirstParam P iC bC
      refine ⟨1 - α, α, sub_nonneg.mpr ((div_le_one hfC_pos).mpr hτ_le),
        div_nonneg hτ_pos.le hfC_pos.le, by ring, ?_⟩
      change (1 - α) • cutStart P iC bC + α • (cutStart P iC bC +
        cutFirstParam P iC bC • cutDir P iC bC) = z
      rw [hvC, hdC]; apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, hcoord]; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, α]
        field_simp [hfC_pos.ne']; dsimp only [τ]
        linear_combination (z.im - vstar.im) * cutFirstParam P iC bC * hsy_sq
    · let τ := -(sx * (z.re - vstar.re))
      have hre_mid : midC.re - vstar.re = -δc * sx := by
        simp only [midC, hdC, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
      have hre_d : |z.re - midC.re| < δc / 2 := (Complex.abs_re_le_norm (z - midC)).trans_lt hzm
      have habs : |sx * (z.re - midC.re)| < δc / 2 := by
        rw [abs_mul, show |sx| = 1 by rcases hsx with h | h <;> simp [h], one_mul]; exact hre_d
      have hτ_eq : τ = δc - sx * (z.re - midC.re) := by
        dsimp only [τ]; linear_combination -(sx * hre_mid) + δc * hsx_sq
      have hτ_pos : 0 < τ := by linarith [(abs_lt.mp habs).2]
      have hτ_le : τ ≤ cutFirstParam P iC bC := by linarith [(abs_lt.mp habs).1]
      let α := τ / cutFirstParam P iC bC
      refine ⟨1 - α, α, sub_nonneg.mpr ((div_le_one hfC_pos).mpr hτ_le),
        div_nonneg hτ_pos.le hfC_pos.le, by ring, ?_⟩
      change (1 - α) • cutStart P iC bC + α • (cutStart P iC bC +
        cutFirstParam P iC bC • cutDir P iC bC) = z
      rw [hvC, hdC]; apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, α]
        field_simp [hfC_pos.ne']; dsimp only [τ]
        linear_combination (z.re - vstar.re) * cutFirstParam P iC bC * hsx_sq
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_mul, add_zero, hcoord]; ring
  have hnot_both_P1 : ¬ (BposC ⊆ P₁ ∧ BnegC ⊆ P₁) := by
    rintro ⟨h1, h2⟩
    have hb : ball midC (δc / 2) ⊆ P₁ := fun z hz ↦ by
      cases c_axis <;> simp only [BposC, BnegC, Bool.false_eq_true, ↓reduceIte] at h1 h2
      · rcases lt_trichotomy (sx * (z.re - vstar.re)) 0 with hlt | heq | hgt
        · exact h2 ⟨hz, hlt⟩
        · have hre0 : z.re = vstar.re := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left
            (by rcases hsx with h | h <;> norm_num [h]))
          exact (hinP ▸ hball_C0 z hz (by simpa using hre0)).1
        · exact h1 ⟨hz, hgt⟩
      · rcases lt_trichotomy (sy * (z.im - vstar.im)) 0 with hlt | heq | hgt
        · exact h2 ⟨hz, hlt⟩
        · have him0 : z.im = vstar.im := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left
            (by rcases hsy with h | h <;> norm_num [h]))
          exact (hinP ▸ hball_C0 z hz (by simpa using him0)).1
        · exact h1 ⟨hz, hgt⟩
    exact (hfrP₁ (hC0_eq ▸ openSegment_subset_segment ℝ _ _ hmidC_open)).2
      (mem_interior.mpr ⟨ball midC (δc / 2), hb, isOpen_ball,
        Metric.mem_ball_self (half_pos hδc_pos)⟩)
  have hnot_both_P2 : ¬ (BposC ⊆ P₂ ∧ BnegC ⊆ P₂) := by
    rintro ⟨h1, h2⟩
    have hb : ball midC (δc / 2) ⊆ P₂ := fun z hz ↦ by
      cases c_axis <;> simp only [BposC, BnegC, Bool.false_eq_true, ↓reduceIte] at h1 h2
      · rcases lt_trichotomy (sx * (z.re - vstar.re)) 0 with hlt | heq | hgt
        · exact h2 ⟨hz, hlt⟩
        · have hre0 : z.re = vstar.re := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left
            (by rcases hsx with h | h <;> norm_num [h]))
          exact (hinP ▸ hball_C0 z hz (by simpa using hre0)).2
        · exact h1 ⟨hz, hgt⟩
      · rcases lt_trichotomy (sy * (z.im - vstar.im)) 0 with hlt | heq | hgt
        · exact h2 ⟨hz, hlt⟩
        · have him0 : z.im = vstar.im := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left
            (by rcases hsy with h | h <;> norm_num [h]))
          exact (hinP ▸ hball_C0 z hz (by simpa using him0)).2
        · exact h1 ⟨hz, hgt⟩
    exact (hfrP₂ (hC0_eq ▸ openSegment_subset_segment ℝ _ _ hmidC_open)).2
      (mem_interior.mpr ⟨ball midC (δc / 2), hb, isOpen_ball,
        Metric.mem_ball_self (half_pos hδc_pos)⟩)
  have hBpos_disj : Disjoint BposC (P₁ ∩ P₂) := Set.disjoint_left.mpr fun z hz hI ↦ by
    have hL := hC0_line z (hinP ▸ hI)
    cases c_axis <;> simp only [BposC, mem_inter_iff, mem_ofPred_eq, Bool.false_eq_true,
      ↓reduceIte] at hz hL
    · have := hz.2; rw [hL.1, sub_self, mul_zero] at this; exact lt_irrefl 0 this
    · have := hz.2; rw [hL.1, sub_self, mul_zero] at this; exact lt_irrefl 0 this
  have hBneg_disj : Disjoint BnegC (P₁ ∩ P₂) := Set.disjoint_left.mpr fun z hz hI ↦ by
    have hL := hC0_line z (hinP ▸ hI)
    cases c_axis <;> simp only [BnegC, mem_inter_iff, mem_ofPred_eq, Bool.false_eq_true,
      ↓reduceIte] at hz hL
    · have := hz.2; rw [hL.1, sub_self, mul_zero] at this; exact lt_irrefl 0 this
    · have := hz.2; rw [hL.1, sub_self, mul_zero] at this; exact lt_irrefl 0 this
  have hBpos_sides := connected_subset_left_or_right_of_disjoint_inter hP₁ hP₂ hBpos_conn
    (fun z hz ↦ hunP.symm ▸ polygonInterior_subset_polygonRegion P (hmidC_ball_int hz.1)) hBpos_disj
  have hBneg_sides := connected_subset_left_or_right_of_disjoint_inter hP₁ hP₂ hBneg_conn
    (fun z hz ↦ hunP.symm ▸ polygonInterior_subset_polygonRegion P (hmidC_ball_int hz.1)) hBneg_disj
  have hjoin_pos_zp : JoinedIn (polygonRegion P \ C0) ptPos z_p :=
    shadow_cut_join_pos_to_zp hsx hsy hrv hreflex iC bC c_axis hdC hδc_pos (min_le_left _ _)
      hC0_line hzp_to_m.source_mem.1 hzp_ball hzp_sign
  have hjoin_neg_m : JoinedIn (polygonRegion P \ C0) ptNeg (cutMid P iC) :=
    shadow_cut_join_neg_to_mid hsx hsy hrays_bd hreflex iC bC c_axis hvC hdC hδc_pos
      (min_le_left _ _) hC0_line
  have hjoin_pn : JoinedIn (polygonRegion P \ C0) ptPos ptNeg :=
    (hjoin_pos_zp.trans hzp_to_m).trans hjoin_neg_m.symm
  obtain ⟨α, hα⟩ := hjoin_pn
  have hα_conn : IsConnected (range α) := isConnected_range α.continuous
  have hα_sub : range α ⊆ P₁ ∪ P₂ := by rintro _ ⟨u, rfl⟩; exact hunP.symm ▸ (hα u).1
  have hα_disj : Disjoint (range α) (P₁ ∩ P₂) := Set.disjoint_left.mpr fun _ ⟨u, hu⟩ hI ↦
    (hα u).2 (hu ▸ hinP ▸ hI)
  have hα_sides := connected_subset_left_or_right_of_disjoint_inter hP₁ hP₂ hα_conn hα_sub hα_disj
  rcases hBpos_sides with hp1 | hp2 <;> rcases hBneg_sides with hn1 | hn2
  · exact hnot_both_P1 ⟨hp1, hn1⟩
  · rcases hα_sides with hsub1 | hsub2
    · have hne_mem : ptNeg ∈ P₁ ∩ P₂ := ⟨hsub1 ⟨1, α.target⟩, hn2 hptNeg_mem⟩
      exact (hα 1).2 (α.target.symm ▸ hinP ▸ hne_mem)
    · have hne_mem : ptPos ∈ P₁ ∩ P₂ := ⟨hp1 hptPos_mem, hsub2 ⟨0, α.source⟩⟩
      exact (hα 0).2 (α.source.symm ▸ hinP ▸ hne_mem)
  · rcases hα_sides with hsub1 | hsub2
    · have hne_mem : ptPos ∈ P₁ ∩ P₂ := ⟨hsub1 ⟨0, α.source⟩, hp2 hptPos_mem⟩
      exact (hα 0).2 (α.source.symm ▸ hinP ▸ hne_mem)
    · have hne_mem : ptNeg ∈ P₁ ∩ P₂ := ⟨hn1 hptNeg_mem, hsub2 ⟨1, α.target⟩⟩
      exact (hα 1).2 (α.target.symm ▸ hinP ▸ hne_mem)
  · exact hnot_both_P2 ⟨hp2, hn2⟩

/-- **Backward Direction of Lemma 1**: if a compact path-connected set `X ⊆ polygonRegion P`
containing `s` fails to see all of `polygonRegion P`, then `X` is disjoint from `cutSegment`
of at least one essential cut `c ∈ essentialCuts P s`. -/
theorem exists_missed_essentialCut_of_not_see_all {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs : s ∈ polygonRegion P)
    {X : Set ℂ} (hXsub : X ⊆ polygonRegion P) (hXcomp : IsCompact X) (hXconn : IsPathConnected X)
    (hsX : s ∈ X) (hne : visibilityRegion (polygonRegion P) X ≠ polygonRegion P) :
    ∃ c ∈ essentialCuts P s, Disjoint X (cutSegment P c.1 c.2) := by
  obtain ⟨R⟩ := exists_reflex_shadow_ray_of_not_see_all hP hs hXcomp hsX hne
  have hsx_sq : R.sx * R.sx = 1 := by rcases R.hsx with h | h <;> simp [h]
  have hsy_sq : R.sy * R.sy = 1 := by rcases R.hsy with h | h <;> simp [h]
  have hprod_sign : R.sideSign * R.sx * R.sy = -1 ∨ R.sideSign * R.sx * R.sy = 1 := by
    rcases R.hsideSign with h1 | h1 <;> rcases R.hsx with h2 | h2 <;> rcases R.hsy with h3 | h3 <;>
      simp [h1, h2, h3]
  have hcase : ∀ (iC : Fin P.numVertices) (bC c_axis : Bool),
      cutStart P iC bC = (1 - R.t_v) • R.w + R.t_v • R.y →
      cutDir P iC bC = (if c_axis then ⟨-R.sx, 0⟩ else ⟨0, -R.sy⟩) →
      (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (0 : ℝ) ε,
        cutStart P iC bC + t • cutDir P iC bC ∈ polygonInterior P) →
      (∀ z ∈ cutSegment P iC bC, R.sideSign * cross2D (R.w - R.y) (z - R.y) ≤ 0) →
      (if c_axis then 0 ≤ R.sy * (R.w - R.y).im ∧ R.sx * (R.w - R.y).re ≤ 0
       else 0 ≤ R.sx * (R.w - R.y).re ∧ R.sy * (R.w - R.y).im ≤ 0) →
      ∃ c ∈ essentialCuts P s, Disjoint X (cutSegment P c.1 c.2) := by
    intro iC bC c_axis hvC hdC henterC hnonpos hsigns
    obtain ⟨hX_disj_C, z_p, hzp_ball, hzp_sign, hjoin_s_zp⟩ :=
      shadow_cut_disjoint_and_join hP hXsub hXconn hsX R iC bC c_axis hvC hdC henterC hnonpos hsigns
    have hm_in_pocket : cutMid P iC ∈ cutPocket P s (cutSegment P iC bC) :=
      shadow_cut_mid_in_pocket hP R.hvstar_bd R.hsx R.hsy R.hrv R.hrays_bd R.hreflex
        iC bC c_axis hvC hdC henterC hzp_ball hzp_sign hjoin_s_zp
    have hvisC : IsVisibilityCut P s iC bC :=
      ⟨henterC, fun hsC ↦ Set.disjoint_left.mp hX_disj_C hsX hsC, hm_in_pocket⟩
    obtain ⟨c, hc_ess, hpocket_sub⟩ := exists_mem_essentialCuts_pocket_subset hvisC
    have hc_sub_P : cutSegment P c.1 c.2 ⊆ polygonRegion P :=
      (cutSegment_properties hP s c.1 c.2
        (isEssentialCut_of_mem_essentialCuts hc_ess).1.1).2.2.2.2.2.2.1
    have hX_disj_pocket : Disjoint X (cutPocket P s (cutSegment P iC bC)) :=
      disjoint_cutPocket_of_isPathConnected hXsub hXconn hsX hX_disj_C
    exact ⟨c, hc_ess, hX_disj_pocket.mono_right ((subset_cutPocket hc_sub_P).trans hpocket_sub)⟩
  rcases hprod_sign with hm | hp
  · have hsigns : 0 ≤ R.sy * (R.w - R.y).im ∧ R.sx * (R.w - R.y).re ≤ 0 := by
      have hcr_x := R.hcr_x; have hcr_y := R.hcr_y
      simp only [cross2D_eq, mul_zero, zero_sub, sub_zero] at hcr_x hcr_y
      have h1 : R.sideSign * -((R.w - R.y).im * R.sx) = R.sy * (R.w - R.y).im := by
        linear_combination -(R.w - R.y).im * R.sy * hm + R.sideSign * R.sx * (R.w - R.y).im * hsy_sq
      have h2 : R.sideSign * ((R.w - R.y).re * R.sy) = -(R.sx * (R.w - R.y).re) := by
        linear_combination (R.w - R.y).re * R.sx * hm - R.sideSign * R.sy * (R.w - R.y).re * hsx_sq
      rw [h1] at hcr_x; rw [h2] at hcr_y
      exact ⟨hcr_x, by linarith⟩
    have hnonpos : ∀ z ∈ cutSegment P R.iH R.bH, R.sideSign * cross2D (R.w - R.y) (z - R.y) ≤
      0 := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      have ha_eq : a = 1 - b := by linarith
      subst ha_eq
      have hmax_pos : 0 < cutMaxParam P R.iH R.bH :=
        lt_of_lt_of_le (cutSegment_properties hP s R.iH R.bH R.henter_H).1
          (cutSegment_properties hP s R.iH R.bH R.henter_H).2.1
      have hzeq : (1 - b) • cutStart P R.iH R.bH + b • cutEnd P R.iH R.bH =
          ((1 - R.t_v) • R.w + R.t_v • R.y) + (b * cutMaxParam P R.iH R.bH) • ⟨-R.sx, 0⟩ := by
        rw [cutEnd_eq_add]; rw [R.hvH, R.hdH]; simp only [Complex.real_smul]; push_cast; ring
      rw [hzeq]
      have hrew : R.sideSign * cross2D (R.w - R.y)
            (((1 - R.t_v) • R.w + R.t_v • R.y) + (b * cutMaxParam P R.iH R.bH) • ⟨-R.sx, 0⟩ - R.y) =
          -(b * cutMaxParam P R.iH R.bH) * (R.sideSign * cross2D (R.w - R.y) ⟨R.sx, 0⟩) := by
        simp only [cross2D_eq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]; ring
      rw [hrew]; nlinarith [R.hcr_x, mul_nonneg hb hmax_pos.le]
    exact hcase R.iH R.bH true R.hvH R.hdH R.henter_H hnonpos hsigns
  · have hsigns : 0 ≤ R.sx * (R.w - R.y).re ∧ R.sy * (R.w - R.y).im ≤ 0 := by
      have hcr_x := R.hcr_x; have hcr_y := R.hcr_y
      simp only [cross2D_eq, mul_zero, zero_sub, sub_zero] at hcr_x hcr_y
      have h1 : R.sideSign * ((R.w - R.y).re * R.sy) = R.sx * (R.w - R.y).re := by
        linear_combination (R.w - R.y).re * R.sx * hp - R.sideSign * R.sy * (R.w - R.y).re * hsx_sq
      have h2 : R.sideSign * -((R.w - R.y).im * R.sx) = -(R.sy * (R.w - R.y).im) := by
        linear_combination -(R.w - R.y).im * R.sy * hp + R.sideSign * R.sx * (R.w - R.y).im * hsy_sq
      rw [h1] at hcr_y; rw [h2] at hcr_x
      exact ⟨hcr_y, by linarith⟩
    have hnonpos : ∀ z ∈ cutSegment P R.iV R.bV, R.sideSign * cross2D (R.w - R.y) (z - R.y) ≤
      0 := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      have ha_eq : a = 1 - b := by linarith
      subst ha_eq
      have hmax_pos : 0 < cutMaxParam P R.iV R.bV :=
        lt_of_lt_of_le (cutSegment_properties hP s R.iV R.bV R.henter_V).1
          (cutSegment_properties hP s R.iV R.bV R.henter_V).2.1
      have hzeq : (1 - b) • cutStart P R.iV R.bV + b • cutEnd P R.iV R.bV =
          ((1 - R.t_v) • R.w + R.t_v • R.y) + (b * cutMaxParam P R.iV R.bV) • ⟨0, -R.sy⟩ := by
        rw [cutEnd_eq_add]; rw [R.hvV, R.hdV]; simp only [Complex.real_smul]; push_cast; ring
      rw [hzeq]
      have hrew : R.sideSign * cross2D (R.w - R.y)
            (((1 - R.t_v) • R.w + R.t_v • R.y) + (b * cutMaxParam P R.iV R.bV) • ⟨0, -R.sy⟩ - R.y) =
          -(b * cutMaxParam P R.iV R.bV) * (R.sideSign * cross2D (R.w - R.y) ⟨0, R.sy⟩) := by
        simp only [cross2D_eq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]; ring
      rw [hrew]; nlinarith [R.hcr_y, mul_nonneg hb hmax_pos.le]
    exact hcase R.iV R.bV false R.hvV R.hdV R.henter_V hnonpos hsigns

/-- **Lemma 1 (Set Form, `main.tex:65-71`)**: a compact path-connected subset `X ⊆ polygonRegion P`
containing `s` sees all of `polygonRegion P` if and only if `X` intersects every essential cut
`c ∈ essentialCuts P s`. -/
theorem visibilityRegion_eq_polygonRegion_iff_visit_essentialCuts {P : SimplePolygon ℝ ℂ}
    [NeZero P.numVertices] (hP : IsOrthogonalPolygon P) {s : ℂ} (hs : s ∈ polygonRegion P)
    {X : Set ℂ} (hXsub : X ⊆ polygonRegion P) (hXcomp : IsCompact X) (hXconn : IsPathConnected X)
    (hsX : s ∈ X) :
    visibilityRegion (polygonRegion P) X = polygonRegion P ↔
      ∀ c ∈ essentialCuts P s, (X ∩ cutSegment P c.1 c.2).Nonempty := by
  constructor
  · intro hsee c hc
    have hvis : IsVisibilityCut P s c.1 c.2 := (isEssentialCut_of_mem_essentialCuts hc).1
    have hmid_P : cutMid P c.1 ∈ polygonRegion P :=
      polygonBoundary_subset_polygonRegion P (edge_segment_subset_polygonBoundary P c.1
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩)
    have hmid_vis : cutMid P c.1 ∈ visibilityRegion (polygonRegion P) X := hsee.symm ▸ hmid_P
    obtain ⟨x, hxX, hsees⟩ := mem_visibilityRegion_iff.mp hmid_vis
    have hxpocket : x ∈ cutPocket P s (cutSegment P c.1 c.2) :=
      mem_cutPocket_of_sees_cutMid hP hvis hsees
    by_contra hnot
    have hdisj : Disjoint X (cutSegment P c.1 c.2) :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnot)
    exact Set.disjoint_left.mp
      (disjoint_cutPocket_of_isPathConnected hXsub hXconn hsX hdisj) hxX hxpocket
  · intro hvisit
    by_contra hne
    obtain ⟨c, hc, hdisj⟩ :=
      exists_missed_essentialCut_of_not_see_all hP hs hXsub hXcomp hXconn hsX hne
    obtain ⟨x, hxX, hxC⟩ := hvisit c hc
    exact Set.disjoint_left.mp hdisj hxX hxC

/-- **Lemma 1 (L2 Multirobot Watchman Routes, `main.tex:65-71`)**: a family of `k > 0` anchored
watchman tours `{γ_i}` in a simple orthogonal polygon sees the entire polygon if and only if
their union visits every essential cut `c ∈ essentialCuts P s`. -/
theorem isWatchmanRoutes_iff_visit_essentialCuts {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs : s ∈ polygonRegion P)
    {k : ℕ} (hk : 0 < k) (γ : Fin k → AnchoredTour P s hs) :
    IsWatchmanRoutes γ ↔
      ∀ c ∈ essentialCuts P s, ∃ i : Fin k,
        (tourImage (γ i) ∩ cutSegment P c.1 c.2).Nonempty := by
  let X : Set ℂ := ⋃ i : Fin k, tourImage (γ i)
  have hXsub : X ⊆ polygonRegion P := by
    rintro z hz; obtain ⟨_, ⟨i, rfl⟩, hzi⟩ := hz
    obtain ⟨t, rfl⟩ := mem_tourImage_iff.mp hzi; exact (γ i t).2
  have htour_eq : ∀ i : Fin k, tourImage (γ i) = range (fun t : I ↦ ((γ i t : ℂ))) := fun i ↦ by
    ext z; rw [mem_tourImage_iff]; rfl
  have hXcomp : IsCompact X := isCompact_iUnion fun i ↦ by
    rw [htour_eq i]; exact isCompact_range (continuous_subtype_val.comp (γ i).continuous)
  have hs_range : ∀ i : Fin k, s ∈ tourImage (γ i) := fun i ↦
    mem_tourImage_iff.mpr ⟨0, by simp⟩
  have hsX : s ∈ X := mem_iUnion.mpr ⟨⟨0, hk⟩, hs_range ⟨0, hk⟩⟩
  have hXconn : IsPathConnected X := by
    refine ⟨s, hsX, fun z hz ↦ ?_⟩
    obtain ⟨i, hzi⟩ := mem_iUnion.mp hz
    obtain ⟨t, rfl⟩ := mem_tourImage_iff.mp hzi
    refine ⟨{ toFun := fun u ↦
                (γ i ⟨(u : ℝ) * (t : ℝ), ⟨mul_nonneg u.2.1 t.2.1,
                  (mul_le_mul u.2.2 t.2.2 t.2.1 zero_le_one).trans (by norm_num)⟩⟩ : ℂ)
              continuous_toFun := by
                have hc : Continuous (fun u : I ↦
                    (⟨(u : ℝ) * (t : ℝ), ⟨mul_nonneg u.2.1 t.2.1,
                      (mul_le_mul u.2.2 t.2.2 t.2.1 zero_le_one).trans (by norm_num)⟩⟩ : I)) :=
                  Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
                exact (continuous_subtype_val.comp (γ i).continuous).comp hc
              source' := by simp
              target' := by simp }, fun u ↦ mem_iUnion.mpr ⟨i, mem_tourImage_iff.mpr ⟨_, rfl⟩⟩⟩
  have hvis_eq : (⋃ i : Fin k, visibilityRegion (polygonRegion P) (tourImage (γ i))) =
      visibilityRegion (polygonRegion P) X := by
    ext y; simp only [mem_iUnion, mem_visibilityRegion_iff, X]
    constructor
    · rintro ⟨i, x, hx, hsee⟩; exact ⟨x, ⟨i, hx⟩, hsee⟩
    · rintro ⟨x, ⟨i, hx⟩, hsee⟩; exact ⟨i, x, hx, hsee⟩
  rw [isWatchmanRoutes_iff, hvis_eq,
    visibilityRegion_eq_polygonRegion_iff_visit_essentialCuts hP hs hXsub hXcomp hXconn hsX]
  constructor
  · intro h c hc
    obtain ⟨x, hxX, hxC⟩ := h c hc
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxX
    exact ⟨i, x, hxi, hxC⟩
  · intro h c hc
    obtain ⟨i, x, hxi, hxC⟩ := h c hc
    exact ⟨x, mem_iUnion.mpr ⟨i, hxi⟩, hxC⟩

/-- **Lemma 1 (Rectilinear / L1 Multirobot Watchman Routes, `main.tex:65-71`)**: a family of
`k > 0` anchored rectilinear tours `{γ_i}` in a simple orthogonal polygon sees the entire polygon
if and only if their union visits every essential cut `c ∈ essentialCuts P s`. -/
theorem isRectilinearWatchmanRoutes_iff_visit_essentialCuts {P : SimplePolygon ℝ ℂ}
    [NeZero P.numVertices] (hP : IsOrthogonalPolygon P) {s : ℂ} (hs : s ∈ polygonRegion P)
    {k : ℕ} (hk : 0 < k) (γ : Fin k → RectilinearTour P s) :
    IsRectilinearWatchmanRoutes γ ↔
      ∀ c ∈ essentialCuts P s, ∃ i : Fin k,
        ((γ i).image ∩ cutSegment P c.1 c.2).Nonempty := by
  have hex : ∀ i : Fin k, ∃ α : AnchoredTour P s hs, tourImage α = (γ i).image := fun i ↦ by
    obtain ⟨α, hr, _⟩ := rectilinearPath_to_path hs hs (γ i)
    refine ⟨α, ?_⟩
    ext z; rw [mem_tourImage_iff]; exact Set.ext_iff.mp hr z
  choose Γ₂ himg using hex
  have hiff := isWatchmanRoutes_iff_visit_essentialCuts hP hs hk Γ₂
  rw [isRectilinearWatchmanRoutes_iff]
  rw [isWatchmanRoutes_iff] at hiff
  simpa only [himg] using hiff

end

end Papers.arxiv_2405_21034
