module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15053.GuardAngleSetup

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shared Geometric Helpers for Ruling Out `guardAngle g = 2π`

This module provides reusable collinearity, perturbation-direction, and opposite-point helpers
supporting both cases (`c < 1` and `1 < c`) of `guardAngle_lt_two_pi_of_maxAngleSpan`.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Filter Topology

/-- If `g` sees a point `x` on edge `e` along a positive multiple of `u` and
`¬ OnEdgeOrExtLine poly g u`, then edge `e` cannot be parallel to `u`. -/
theorem two_pi_not_collinear_edge_from_pt {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {g u x : ℂ}
    (hnv : ∀ i : Fin n, g ≠ poly i) (hnot_line : ¬ OnEdgeOrExtLine poly g u)
    (hsx : Sees poly g x) (hx_ray : ∃ α : ℝ, 0 < α ∧ x - g = α • u)
    (e : Fin n) {s : ℝ} (hsI : s ∈ Icc (0 : ℝ) 1) (hx_eq : x = poly.edgePath ℝ e s) :
    cross u (poly (nextVertex e) - poly e) ≠ 0 := by
  intro h0
  obtain ⟨α, hα_pos, hx_u⟩ := hx_ray
  set de := poly (nextVertex e) - poly e
  have hde_ne : de ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
  have hcr_neg : cross de (g - x) = 0 := by
    have h1 : g - x = (-α) • u := by rw [← neg_sub x g, hx_u]; module
    rw [h1, cross_smul_right, cross_antisymm de u, h0, neg_zero, mul_zero]
  obtain ⟨lam, hlam⟩ := exists_smul_of_cross_eq_zero hde_ne hcr_neg
  have hl_e : ∀ r : ℝ, poly.edgePath ℝ e r = poly e + r • de := fun r => by
    have := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) r
    change poly.edgePath ℝ e r = _ at this; rw [this]; dsimp only [de]; module
  have hx_e : x = poly e + s • de := by rw [hx_eq, hl_e]
  have hg_e : g = poly e + (s + lam) • de := by
    have : g = x + lam • de := by rw [← hlam]; abel
    rw [this, hx_e]; module
  by_cases hg_in : s + lam ∈ Icc (0 : ℝ) 1
  · exact hnot_line (Or.inl ⟨e, by
      rw [Polygon.edgeSet_eq_image_edgePath]
      exact ⟨s + lam, hg_in, (hl_e (s + lam)).trans hg_e.symm⟩, h0⟩)
  · have hsubE : segment ℝ (poly e) (poly (nextVertex e)) ⊆ polyRegion poly := by
      refine Subset.trans ?_ (edgeSet_subset_polyRegion poly e)
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      rw [Polygon.edgeSet_eq_image_edgePath]
      exact ⟨b, ⟨hb, by linarith⟩, by
        rw [hl_e b, show a = 1 - b by linarith]; dsimp only [de]; module⟩
    rcases (show s + lam < 0 ∨ 1 < s + lam by
      by_contra hnot; push Not at hnot; exact hg_in ⟨hnot.1, hnot.2⟩) with hlt0 | hgt1
    · have hlam_neg : lam < 0 := by linarith [hsI.1]
      have hsees_next : Sees poly g (poly (nextVertex e)) := by
        refine sees_iff.mpr fun z hz => ?_
        rw [segment_eq_image'] at hz; obtain ⟨t, ht, rfl⟩ := hz; dsimp only
        have hzeq : g + t • (poly (nextVertex e) - g) =
            poly e + ((1 - t) * (s + lam) + t * 1) • de := by
          rw [hg_e]; dsimp only [de]; module
        rw [hzeq]
        set μ := (1 - t) * (s + lam) + t * 1
        rcases le_or_gt μ s with hle | hgt
        · refine hsx.segment_subset ?_
          rw [segment_eq_image']
          refine ⟨(μ - (s + lam)) / (-lam),
            ⟨div_nonneg (by nlinarith [ht.1, ht.2, hsI.2]) (by linarith),
             (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
          dsimp only; rw [hg_e, hx_e]
          have hcalc : poly e + (s + lam) • de +
              ((μ - (s + lam)) / -lam) • (poly e + s • de - (poly e + (s + lam) • de)) =
              poly e + (s + lam + (μ - (s + lam)) / -lam * (-lam)) • de := by module
          rw [hcalc, div_mul_cancel₀ _ (by linarith : -lam ≠ 0)]; congr 1; congr 1; ring
        · refine hsubE ⟨1 - μ, μ, by nlinarith [ht.1, ht.2, hlt0], by linarith [hsI.1], by ring, ?_⟩
          dsimp only [de]; module
      refine hnot_line (onEdgeOrExtLine_of_collinear_chain_vertex hs hccw hnv (nextVertex e) false
        hsees_next
        (by have : g - poly (nextVertex e) = (s + lam - 1) • de := by
              rw [hg_e]; dsimp only [de]; module
            rw [this, cross_smul_right, h0, mul_zero])
        ⟨1 / (1 - (s + lam)), div_pos one_pos (by linarith), ?_⟩)
      simp only [Bool.false_eq_true, ↓reduceIte, prevVertex_nextVertex]
      have h1 : g - poly (nextVertex e) = (-(1 - (s + lam))) • de := by
        rw [hg_e]; dsimp only [de]; module
      have h2 : poly e - poly (nextVertex e) = -de := by dsimp only [de]; abel
      rw [h1, h2, smul_smul, show 1 / (1 - (s + lam)) * -(1 - (s + lam)) = -1 by
        field_simp [(by linarith : 1 - (s + lam) ≠ 0)], neg_one_smul]
    · have hlam_pos : 0 < lam := by linarith [hsI.2]
      have hsees_e : Sees poly g (poly e) := by
        refine sees_iff.mpr fun z hz => ?_
        rw [segment_eq_image'] at hz; obtain ⟨t, ht, rfl⟩ := hz; dsimp only
        have hzeq : g + t • (poly e - g) = poly e + ((1 - t) * (s + lam)) • de := by
          rw [hg_e]; module
        rw [hzeq]
        set μ := (1 - t) * (s + lam)
        rcases le_or_gt s μ with hge | hlt'
        · refine hsx.segment_subset ?_
          rw [segment_eq_image']
          refine ⟨(s + lam - μ) / lam,
            ⟨div_nonneg (by nlinarith [ht.1, ht.2, hsI.1]) (by linarith),
             (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
          dsimp only; rw [hg_e, hx_e]
          have hcalc : poly e + (s + lam) • de +
              ((s + lam - μ) / lam) • (poly e + s • de - (poly e + (s + lam) • de)) =
              poly e + (s + lam - (s + lam - μ) / lam * lam) • de := by module
          rw [hcalc, div_mul_cancel₀ _ (by linarith : lam ≠ 0)]; congr 1; congr 1; ring
        · refine hsubE ⟨1 - μ, μ, by linarith [hsI.2], by nlinarith [ht.1, ht.2, hgt1], by ring, ?_⟩
          dsimp only [de]; module
      refine hnot_line (onEdgeOrExtLine_of_collinear_chain_vertex hs hccw hnv e true hsees_e
        (by have : g - poly e = (s + lam) • de := by rw [hg_e]; abel
            rw [this, cross_smul_right, h0, mul_zero])
        ⟨1 / (s + lam), div_pos one_pos (by linarith), ?_⟩)
      simp only [↓reduceIte]
      have h1 : g - poly e = (s + lam) • de := by rw [hg_e]; abel
      rw [h1, smul_smul, one_div_mul_cancel (by linarith : s + lam ≠ 0), one_smul]

/-- If `poly r₁` is a reflex vertex visible from non-vertex `g` along a positive multiple of `u`
and `¬ OnEdgeOrExtLine poly g u`, then neither incident edge at `poly r₁` is parallel to `u`. -/
theorem two_pi_not_collinear_reflex_adj {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {g u : ℂ}
    (hnv : ∀ i : Fin n, g ≠ poly i) (hnot_line : ¬ OnEdgeOrExtLine poly g u)
    {r₁ : Fin n} (href₁ : IsReflexVertex poly r₁) (hsees_r1 : Sees poly g (poly r₁))
    (hr₁_ray : ∃ α : ℝ, 0 < α ∧ poly r₁ - g = α • u) (dir : Bool) :
    cross u ((if dir then poly (prevVertex r₁) else poly (nextVertex r₁)) - poly r₁) ≠ 0 := by
  intro h0
  obtain ⟨α, hα_pos, hdiff⟩ := hr₁_ray
  have hgr1 : g - poly r₁ = (-α) • u := by rw [← neg_sub (poly r₁) g, hdiff]; module
  have hcr_gr1 : cross (g - poly r₁)
      ((if dir then poly (prevVertex r₁) else poly (nextVertex r₁)) - poly r₁) = 0 := by
    rw [hgr1, cross_smul_left, h0, mul_zero]
  obtain ⟨s, hs_eq⟩ := exists_smul_of_cross_eq_zero (sub_ne_zero.mpr (hnv r₁)) hcr_gr1
  have hs_ne : s ≠ 0 := by
    intro h; rw [h, zero_smul] at hs_eq
    cases dir with
    | true =>
      simp only [↓reduceIte] at hs_eq
      have hnd := hs.hasNondegenerateEdges (prevVertex r₁)
      change poly (prevVertex r₁) ≠ poly (nextVertex (prevVertex r₁)) at hnd
      rw [nextVertex_prevVertex] at hnd; exact hnd (sub_eq_zero.mp hs_eq)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs_eq
      exact (hs.hasNondegenerateEdges r₁) (sub_eq_zero.mp hs_eq).symm
  rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
  · apply hnot_line; right
    have hg_ext : g ∈ edgeExtensionSeg poly r₁ dir := by
      refine mem_edgeExtensionSeg_of_pos_smul hs r₁ dir hsees_r1.symm
        (t := -1 / s) (div_nonneg_of_nonpos (by norm_num) hs_neg.le) ?_
      have h1' : poly r₁ - (if dir then poly (prevVertex r₁) else poly (nextVertex r₁)) =
          -((if dir then poly (prevVertex r₁) else poly (nextVertex r₁)) - poly r₁) := by abel
      rw [h1', hs_eq, smul_neg, smul_smul, show -1 / s * s = -1 by field_simp [hs_ne],
        neg_one_smul, neg_neg]; abel
    refine ⟨edgeExtensionSeg poly r₁ dir,
      mem_allExtensions_iff.mpr (Or.inl ⟨r₁, dir, href₁, rfl⟩), hg_ext, fun z hz => ?_⟩
    rw [edgeExtensionSeg_eq, rayExtensionSeg_eq, segment_eq_image'] at hg_ext hz
    obtain ⟨tg, _, htg⟩ := hg_ext; obtain ⟨tz, _, htz⟩ := hz; dsimp only at htg htz
    set d' := poly r₁ - if dir then poly (prevVertex r₁) else poly (nextVertex r₁)
    have hzg : z - g = ((tz - tg) * rayExtent poly (poly r₁) d') • d' := by
      rw [← htz, ← htg]; module
    have hd'0 : cross u d' = 0 := by
      have : d' = -((if dir then poly (prevVertex r₁) else poly (nextVertex r₁)) - poly r₁) := by
        dsimp only [d']; abel
      rw [this, cross_neg_right, h0, neg_zero]
    rw [hzg, cross_smul_right, hd'0, mul_zero]
  · exact hnot_line (onEdgeOrExtLine_of_collinear_chain_vertex hs hccw hnv r₁ (!dir) hsees_r1
      (by rw [hgr1, cross_smul_right, cross_self, mul_zero])
      ⟨s, hs_pos, by cases dir <;> simpa using hs_eq⟩)

/-- Under `¬ OnEdgeOrExtLine poly g u`, any boundary point `w ∈ openSegment g x_far` along ray `u`
(with `Sees poly g x_far`) must be a reflex vertex of `poly`. -/
theorem two_pi_open_must_be_reflex {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {g u x_far : ℂ}
    (hnv : ∀ i : Fin n, g ≠ poly i) (hnot_line : ¬ OnEdgeOrExtLine poly g u)
    (hsf : Sees poly g x_far) (hsf_ray : ∃ s : ℝ, 0 < s ∧ x_far - g = s • u)
    (j : Fin n) (w : ℂ) (hwE : w ∈ poly.edgeSet ℝ j) (hwO : w ∈ openSegment ℝ g x_far) :
    ∃ r : Fin n, IsReflexVertex poly r ∧ w = poly r := by
  obtain ⟨sf, hsf_pos, hsf_eq⟩ := hsf_ray
  have hnonref_absurd : ∀ v' : Fin n, ¬ IsReflexVertex poly v' →
      poly v' ∈ openSegment ℝ g x_far → False := by
    intro v' hr hop
    have hcol := nonReflex_notMem_openSegment_sees_unless_collinear hs hccw hsf v' hr hop
    have hsees_v : Sees poly g (poly v') :=
      sees_iff.mpr (((convex_segment g x_far).segment_subset (left_mem_segment ℝ _ _)
        (openSegment_subset_segment ℝ _ _ hop)).trans hsf.segment_subset)
    obtain ⟨α, β, _, hβ, hαβ, hcomb⟩ := hop
    have hrel : poly v' - g = (β * sf) • u := by
      rw [← hcomb]; have : α • g + β • x_far - g = β • (x_far - g) := by
        rw [show α = 1 - β by linarith]; module
      rw [this, hsf_eq]; module
    have hgv_u : g - poly v' = (-(β * sf)) • u := by
      rw [← neg_sub (poly v') g, hrel]; module
    have hcol_adj : ∀ z : ℂ, orient g x_far z = 0 → cross (g - poly v') (z - poly v') = 0 := by
      intro z hz
      simp only [orient_eq_cross] at hz
      have hsub : z - g = (poly v' - g) + (z - poly v') := by abel
      rw [hsub, cross_add_right, hrel, hsf_eq, cross_smul_left, cross_smul_right, cross_self,
        mul_zero, mul_zero, zero_add, cross_smul_left] at hz
      have h2 := (mul_eq_zero.mp hz).resolve_left hsf_pos.ne'
      rw [hgv_u, cross_smul_left, h2, mul_zero]
    obtain ⟨t₁, ht₁⟩ := exists_smul_of_cross_eq_zero (sub_ne_zero.mpr (hnv v'))
      (hcol_adj _ hcol.1)
    obtain ⟨t₂, ht₂⟩ := exists_smul_of_cross_eq_zero (sub_ne_zero.mpr (hnv v'))
      (hcol_adj _ hcol.2)
    have ht₁_ne : t₁ ≠ 0 := by
      intro h0; rw [h0, zero_smul] at ht₁
      have hnd := hs.hasNondegenerateEdges (prevVertex v')
      change poly (prevVertex v') ≠ poly (nextVertex (prevVertex v')) at hnd
      rw [nextVertex_prevVertex] at hnd; exact hnd (sub_eq_zero.mp ht₁)
    have ht₂_ne : t₂ ≠ 0 := fun h0 =>
      (hs.hasNondegenerateEdges v') (sub_eq_zero.mp (by
        change poly (nextVertex v') - poly v' = 0; rw [ht₂, h0, zero_smul])).symm
    have hcrv : cross u (g - poly v') = 0 := by
      rw [hgv_u, cross_smul_right, cross_self, mul_zero]
    rcases lt_or_gt_of_ne ht₁_ne with h1neg | h1pos
    · rcases lt_or_gt_of_ne ht₂_ne with h2neg | h2pos
      · exact adjacent_edges_not_same_ray hs v' (d := -(g - poly v'))
          (by linarith : 0 < -t₁) (by linarith : 0 < -t₂)
          (by rw [ht₁]; module) (by rw [ht₂]; module)
      · exact hnot_line (onEdgeOrExtLine_of_collinear_chain_vertex hs hccw hnv v' true
          hsees_v hcrv ⟨t₂, h2pos, by simpa using ht₂⟩)
    · exact hnot_line (onEdgeOrExtLine_of_collinear_chain_vertex hs hccw hnv v' false
        hsees_v hcrv ⟨t₁, h1pos, by simpa using ht₁⟩)
  by_cases hwv : w = poly j ∨ w = poly (nextVertex j)
  · rcases hwv with rfl | rfl
    · by_cases hr : IsReflexVertex poly j
      · exact ⟨j, hr, rfl⟩
      · exact absurd hwO (hnonref_absurd j hr)
    · by_cases hr : IsReflexVertex poly (nextVertex j)
      · exact ⟨nextVertex j, hr, rfl⟩
      · exact absurd hwO (hnonref_absurd (nextVertex j) hr)
  · exfalso
    push Not at hwv
    rw [Polygon.edgeSet_eq_image_edgePath] at hwE
    obtain ⟨sj, hsjI, rfl⟩ := hwE
    have hsj0 : 0 < sj := lt_of_le_of_ne hsjI.1 fun h0 =>
      hwv.1 (by rw [← h0]; simp [Polygon.edgePath])
    have hsj1 : sj < 1 := lt_of_le_of_ne hsjI.2 fun h1 =>
      hwv.2 (by rw [h1]; simp [Polygon.edgePath, nextVertex_eq_finRotate])
    have hbpj : poly.boundaryParam ((j.val : ℝ) + sj) = poly.edgePath ℝ j sj :=
      poly.boundaryParam_natCast_add j hsjI
    have hgw : Sees poly g (poly.edgePath ℝ j sj) :=
      sees_iff.mpr (((convex_segment g x_far).segment_subset (left_mem_segment ℝ _ _)
        (openSegment_subset_segment ℝ _ _ hwO)).trans hsf.segment_subset)
    have hxw : Sees poly x_far (poly.edgePath ℝ j sj) :=
      sees_iff.mpr (((convex_segment g x_far).segment_subset (right_mem_segment ℝ _ _)
        (openSegment_subset_segment ℝ _ _ hwO)).trans hsf.segment_subset)
    have hcg := sees_edgeInterior_implies_cross_nonneg hs hccw j ⟨by linarith, by linarith⟩
      (hbpj ▸ hgw)
    have hcx := sees_edgeInterior_implies_cross_nonneg hs hccw j ⟨by linarith, by linarith⟩
      (hbpj ▸ hxw)
    obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hwO
    set dj := poly (nextVertex j) - poly j
    have hcw : cross dj (poly.edgePath ℝ j sj - poly j) = 0 := by
      have hl := AffineMap.lineMap_apply_module (poly j) (poly (nextVertex j)) sj
      change poly.edgePath ℝ j sj = _ at hl; rw [hl]
      have : (1 - sj) • poly j + sj • poly (nextVertex j) - poly j = sj • dj := by
        dsimp only [dj]; module
      rw [this, cross_smul_right, cross_self, mul_zero]
    have hlin0 : α * cross dj (g - poly j) + β * cross dj (x_far - poly j) = 0 := by
      have hsub : poly.edgePath ℝ j sj - poly j = α • (g - poly j) + β • (x_far - poly j) := by
        rw [← hcomb]; have : α • g + β • x_far - poly j =
            α • g + β • x_far - (α + β) • poly j := by rw [hαβ, one_smul]
        rw [this]; module
      rw [hsub, cross_add_right, cross_smul_right, cross_smul_right] at hcw; exact hcw
    have hcg0 : cross dj (g - poly j) = 0 := by nlinarith
    have hcx0 : cross dj (x_far - poly j) = 0 := by nlinarith
    have hcr_u : cross u dj = 0 := by
      have h1 : cross dj (x_far - g) = 0 := by
        have : x_far - g = (x_far - poly j) - (g - poly j) := by abel
        rw [this, cross_sub_right, hcx0, hcg0, sub_zero]
      rw [hsf_eq, cross_smul_right] at h1
      have h2 := (mul_eq_zero.mp h1).resolve_left hsf_pos.ne'
      rw [cross_antisymm, h2, neg_zero]
    have hrel_w : poly.edgePath ℝ j sj - g = (β * sf) • u := by
      rw [← hcomb]; have : α • g + β • x_far - g = β • (x_far - g) := by
        rw [show α = 1 - β by linarith]; module
      rw [this, hsf_eq]; module
    exact two_pi_not_collinear_edge_from_pt hs hccw hnv hnot_line hgw
      ⟨β * sf, mul_pos hβ hsf_pos, hrel_w⟩ j hsjI rfl hcr_u

/-- If `guardAngle g = 2π`, then either `g.pos` lies strictly inside `g.arc` or there is an
interior arc parameter `t_opp ∈ Ioo g.startParam g.endParam` with strictly negative dot product
against `g.firstEndpoint - g.pos`. -/
theorem two_pi_exists_opp {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (g : ContiguousGuard poly)
    (hspan : g.endParam - g.startParam < (n : ℝ))
    (hf_ne : g.firstEndpoint ≠ g.pos) (hl_ne : g.lastEndpoint ≠ g.pos)
    (h2pi : guardAngle g = 2 * Real.pi) :
    (∃ t_g ∈ Ioo g.startParam g.endParam, poly.boundaryParam t_g = g.pos) ∨
      ∃ t_opp ∈ Ioo g.startParam g.endParam,
        (poly.boundaryParam t_opp - g.pos).re * (g.firstEndpoint - g.pos).re +
          (poly.boundaryParam t_opp - g.pos).im * (g.firstEndpoint - g.pos).im < 0 := by
  set u := g.firstEndpoint - g.pos
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hf_ne
  by_cases hp_in : ∃ t ∈ Icc g.startParam g.endParam, poly.boundaryParam t = g.pos
  · obtain ⟨t_g, htg_Icc, htg_eq⟩ := hp_in
    left
    exact ⟨t_g,
      ⟨lt_of_le_of_ne htg_Icc.1 fun h =>
        hf_ne (by rw [ContiguousGuard.firstEndpoint_eq, h, htg_eq]),
       lt_of_le_of_ne htg_Icc.2 fun h =>
        hl_ne (by rw [ContiguousGuard.lastEndpoint_eq, ← h, htg_eq])⟩,
      htg_eq⟩
  · push Not at hp_in; right
    have hwind_end : arcWindAngle poly g.pos g.startParam g.endParam = 2 * Real.pi := by
      rw [← guardAngle_eq_arcWindAngle hs hccw g hspan hp_in, h2pi]
    have hwind_start : arcWindAngle poly g.pos g.startParam g.startParam = 0 := by
      have hadd := arcWindAngle_add hs hccw le_rfl g.param_le g.covers hp_in; linarith
    have hcont := continuousOn_arcWindAngle hs hccw g.covers hp_in
    have hpi_mem : Real.pi ∈ Icc (arcWindAngle poly g.pos g.startParam g.startParam)
        (arcWindAngle poly g.pos g.startParam g.endParam) := by
      rw [hwind_start, hwind_end]; exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    obtain ⟨t_opp, htopp_Icc, htopp_eq⟩ := intermediate_value_Icc g.param_le hcont hpi_mem
    dsimp only at htopp_eq
    have htopp_Ioo : t_opp ∈ Ioo g.startParam g.endParam :=
      ⟨lt_of_le_of_ne htopp_Icc.1 fun h => by
        rw [← h, hwind_start] at htopp_eq; linarith [Real.pi_pos],
       lt_of_le_of_ne htopp_Icc.2 fun h => by
        rw [h, hwind_end] at htopp_eq; linarith [Real.pi_pos]⟩
    have hcoe := arcWindAngle_coe_angle hs hccw htopp_Icc.1
      (fun s hs' => g.covers s ⟨hs'.1, le_trans hs'.2 htopp_Icc.2⟩)
      (fun s hs' => hp_in s ⟨hs'.1, le_trans hs'.2 htopp_Icc.2⟩)
    rw [htopp_eq, ← ContiguousGuard.firstEndpoint_eq g] at hcoe
    have harg_pi : ((poly.boundaryParam t_opp - g.pos) / u).arg = Real.pi := by
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe.symm
      have hk0 : k = 0 := by
        have h1 := Complex.neg_pi_lt_arg ((poly.boundaryParam t_opp - g.pos) / u)
        have h2 := Complex.arg_le_pi ((poly.boundaryParam t_opp - g.pos) / u)
        have hlo : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
        have hhi : (k : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
        have hlo' : (-1 : ℤ) < k := by exact_mod_cast hlo
        have hhi' : k < (1 : ℤ) := by exact_mod_cast hhi
        omega
      rw [hk0, Int.cast_zero, mul_zero] at hk; linarith
    have hre_neg : ((poly.boundaryParam t_opp - g.pos) / u).re < 0 :=
      (Complex.arg_eq_pi_iff.mp harg_pi).1
    have hre_eq : ((poly.boundaryParam t_opp - g.pos) / u).re =
        ((poly.boundaryParam t_opp - g.pos).re * u.re +
          (poly.boundaryParam t_opp - g.pos).im * u.im) / Complex.normSq u := by
      rw [Complex.div_re]; ring
    rw [hre_eq] at hre_neg
    have hns : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu_ne
    exact ⟨t_opp, htopp_Ioo,
      (div_neg_iff.mp hre_neg).elim (fun h => absurd hns (not_lt.mpr h.2.le)) (fun h => h.1)⟩

/-- Finds a perturbation direction `d ≠ 0` with `sgn * cross u d < 0` that keeps `g.arc` covered
for small `τ > 0` and stays tangent to any polygon edge containing `g.pos`. -/
theorem two_pi_find_dir {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (g : ContiguousGuard poly)
    (hnotQ : g.pos ∉ candidateSetQ poly) (hnv : ∀ i : Fin n, g.pos ≠ poly i)
    (hf_ne : g.firstEndpoint ≠ g.pos) {c : ℝ} (hc_pos : 0 < c)
    (hv_eq : g.lastEndpoint - g.pos = c • (g.firstEndpoint - g.pos))
    (hnot_line_u : ¬ OnEdgeOrExtLine poly g.pos (g.firstEndpoint - g.pos))
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (hrf : ∀ r : Fin n, IsReflexVertex poly r → poly r ∈ openSegment ℝ g.pos g.firstEndpoint →
      sgn * cross (g.firstEndpoint - g.pos) (poly (prevVertex r) - poly r) ≥ 0 ∧
      sgn * cross (g.firstEndpoint - g.pos) (poly (nextVertex r) - poly r) ≥ 0)
    (hrl : ∀ r : Fin n, IsReflexVertex poly r → poly r ∈ openSegment ℝ g.pos g.lastEndpoint →
      sgn * cross (g.firstEndpoint - g.pos) (poly (prevVertex r) - poly r) ≥ 0 ∧
      sgn * cross (g.firstEndpoint - g.pos) (poly (nextVertex r) - poly r) ≥ 0) :
    ∃ d : ℂ, d ≠ 0 ∧ sgn * cross (g.firstEndpoint - g.pos) d < 0 ∧
      (∃ τ₁ > 0, ∀ τ ∈ Icc (0 : ℝ) τ₁, g.pos + τ • d ∈ coveringRegion poly g.arc) ∧
      (∀ j : Fin n, g.pos ∈ poly.edgeSet ℝ j →
        cross (poly (nextVertex j) - poly j) d = 0 ∧
          0 < cross (poly (nextVertex j) - poly j) (g.firstEndpoint - g.pos)) := by
  set u := g.firstEndpoint - g.pos
  set v := g.lastEndpoint - g.pos
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hf_ne
  have hsq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  have hcov_from_line : ∀ {d : ℂ}, d ≠ 0 → sgn * cross u d < 0 → OnEdgeOrExtLine poly g.pos d →
      ∃ τ₁ > 0, ∀ τ ∈ Icc (0 : ℝ) τ₁, g.pos + τ • d ∈ coveringRegion poly g.arc := by
    intro d hd hsd hline
    obtain ⟨τ₀, hτ₀, hray⟩ :=
      eventually_mem_polyRegion_of_onEdgeOrExtLine hs hd g.pos_mem hnotQ hline
    have hsees_F : ∀ x ∈ (arcParamCheckpoints g.startParam g.endParam).image poly.boundaryParam,
        Sees poly g.pos x := by
      intro x hx; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      exact g.covers t (arcParamCheckpoints_subset_Icc g.param_le t ht)
    obtain ⟨τ₁, hτ₁_pos, hτ₁_le, hτ₁_sees⟩ :=
      eventually_sees_finset_ray_of_no_blocking_reflex hs hccw hnv hτ₀ hray
        ((arcParamCheckpoints g.startParam g.endParam).image poly.boundaryParam) hsees_F
        (fun x hx hgx hcr r href hr => by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
          have htI := arcParamCheckpoints_subset_Icc g.param_le t ht
          rcases eq_or_lt_of_le htI.1 with rfl | hgt_a
          · rw [← ContiguousGuard.firstEndpoint_eq g] at hr ⊢
            obtain ⟨h1, h2⟩ := hrf r href hr
            constructor
            · have : cross u d * cross u (poly (prevVertex r) - poly r) =
                  (sgn * cross u d) * (sgn * cross u (poly (prevVertex r) - poly r)) := by
                linear_combination -(cross u d * cross u (poly (prevVertex r) - poly r)) * hsq
              rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hsd.le h1
            · have : cross u d * cross u (poly (nextVertex r) - poly r) =
                  (sgn * cross u d) * (sgn * cross u (poly (nextVertex r) - poly r)) := by
                linear_combination -(cross u d * cross u (poly (nextVertex r) - poly r)) * hsq
              rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hsd.le h2
          rcases eq_or_lt_of_le htI.2 with rfl | hlt_b
          · rw [← ContiguousGuard.lastEndpoint_eq g] at hr ⊢
            obtain ⟨h1, h2⟩ := hrl r href hr
            change cross v d * cross v (poly (prevVertex r) - poly r) ≤ 0 ∧
              cross v d * cross v (poly (nextVertex r) - poly r) ≤ 0
            rw [hv_eq, cross_smul_left, cross_smul_left, cross_smul_left]
            constructor
            · have : (c * cross u d) * (c * cross u (poly (prevVertex r) - poly r)) =
                  (c * c) * ((sgn * cross u d) *
                    (sgn * cross u (poly (prevVertex r) - poly r))) := by
                linear_combination
                  -(c * c * cross u d * cross u (poly (prevVertex r) - poly r)) * hsq
              rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc_pos.le hc_pos.le)
                (mul_nonpos_of_nonpos_of_nonneg hsd.le h1)
            · have : (c * cross u d) * (c * cross u (poly (nextVertex r) - poly r)) =
                  (c * c) * ((sgn * cross u d) *
                    (sgn * cross u (poly (nextVertex r) - poly r))) := by
                linear_combination
                  -(c * c * cross u d * cross u (poly (nextVertex r) - poly r)) * hsq
              rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc_pos.le hc_pos.le)
                (mul_nonpos_of_nonpos_of_nonneg hsd.le h2)
          · exfalso
            set δ := min (t - g.startParam) (g.endParam - t)
            have hcov_int : ∀ s ∈ Ioo (t - δ) (t + δ), Sees poly g.pos (poly.boundaryParam s) :=
              fun s hs' => g.covers s
                ⟨by linarith [hs'.1, min_le_left (t - g.startParam) (g.endParam - t)],
                 by linarith [hs'.2, min_le_right (t - g.startParam) (g.endParam - t)]⟩
            have hline2 := on_extension_or_edge_of_interior_arc_reflex hs hccw hnv
              (lt_min (by linarith) (by linarith)) hcov_int hgx href hr
            exact hnotQ (mem_candidateSetQ_of_transverse_lines hs hline2 hline hcr))
    refine ⟨τ₁, hτ₁_pos, fun τ hτ => (mem_coveringRegion_arc_iff_arcParamCheckpoints g).mpr
      ⟨hray τ ⟨hτ.1, le_trans hτ.2 hτ₁_le⟩, fun t ht =>
        hτ₁_sees τ hτ (poly.boundaryParam t) (Finset.mem_image_of_mem _ ht)⟩⟩
  by_cases hg_bd : g.pos ∈ poly.boundary ℝ
  · obtain ⟨e, hge⟩ := mem_iUnion.mp hg_bd
    set de := poly (nextVertex e) - poly e
    have hde_ne : de ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
    rw [Polygon.edgeSet_eq_image_edgePath] at hge
    obtain ⟨sg, hsgI, hsg⟩ := hge
    have hsg0 : 0 < sg := lt_of_le_of_ne hsgI.1 fun h0 =>
      hnv e (by rw [← hsg, ← h0]; simp [Polygon.edgePath])
    have hsg1 : sg < 1 := lt_of_le_of_ne hsgI.2 fun h1 =>
      hnv (nextVertex e) (by rw [← hsg, h1]; simp [Polygon.edgePath, nextVertex_eq_finRotate])
    have hcr_nn : 0 ≤ cross de u := by
      have h1 := cross_nonneg_of_sees_from_edgeInterior hs hccw e ⟨hsg0, hsg1⟩
        (hsg ▸ g.covers g.startParam ⟨le_rfl, g.param_le⟩)
      rw [hsg, ← ContiguousGuard.firstEndpoint_eq g] at h1; exact h1
    have hcr_pos : 0 < cross de u := lt_of_le_of_ne hcr_nn fun h0 => hnot_line_u (Or.inl ⟨e,
      by rw [Polygon.edgeSet_eq_image_edgePath]; exact ⟨sg, hsgI, hsg⟩,
      by rw [cross_antisymm, ← h0, neg_zero]⟩)
    set d := sgn • de
    have hd_ne : d ≠ 0 := smul_ne_zero hsgn_ne hde_ne
    have hsd : sgn * cross u d < 0 := by
      dsimp only [d]; rw [cross_smul_right, cross_antisymm u de]
      have hval : sgn * (sgn * -cross de u) = -cross de u := by
        linear_combination -(cross de u) * hsq
      linarith
    have hline_d : OnEdgeOrExtLine poly g.pos d := Or.inl ⟨e,
      by rw [Polygon.edgeSet_eq_image_edgePath]; exact ⟨sg, hsgI, hsg⟩,
      by dsimp only [d]; rw [cross_smul_left, cross_self, mul_zero]⟩
    refine ⟨d, hd_ne, hsd, hcov_from_line hd_ne hsd hline_d, fun j hgj => ?_⟩
    have hje : j = e := by
      by_contra hne
      have hge' : g.pos ∈ poly.edgeSet ℝ e := by
        rw [Polygon.edgeSet_eq_image_edgePath]; exact ⟨sg, hsgI, hsg⟩
      rcases hs.eq_vertex_of_mem_edgeSet hne hgj hge' with ⟨_, h⟩ | ⟨_, h⟩
      · exact hnv e h
      · exact hnv j h
    subst hje
    exact ⟨by dsimp only [d]; rw [cross_smul_right, cross_self, mul_zero], hcr_pos⟩
  · have hg_int : g.pos ∈ polyInterior poly := by
      rw [polyInterior_eq_sdiff hs]; exact ⟨g.pos_mem, hg_bd⟩
    rw [polyInterior_eq] at hg_int
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior g.pos hg_int
    set d₀ := (-sgn) • (Complex.I * u)
    have hd₀_ne : d₀ ≠ 0 :=
      smul_ne_zero (neg_ne_zero.mpr hsgn_ne) (mul_ne_zero Complex.I_ne_zero hu_ne)
    have hcr_d₀ : sgn * cross u d₀ < 0 := by
      dsimp only [d₀]; rw [cross_smul_right]
      have hci : cross u (Complex.I * u) = Complex.normSq u := by
        simp only [cross_eq_re_im]; rw [Complex.normSq_apply]
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
          zero_sub, zero_add]; ring
      rw [hci]; have hns := Complex.normSq_pos.mpr hu_ne; nlinarith
    by_cases hex_int_ref : ∃ t ∈ arcParamCheckpoints g.startParam g.endParam,
        t ∈ Ioo g.startParam g.endParam ∧ g.pos ≠ poly.boundaryParam t ∧
        ∃ r : Fin n, IsReflexVertex poly r ∧ poly r ∈ openSegment ℝ g.pos (poly.boundaryParam t)
    · obtain ⟨t_int, _, ht_Ioo, hgx, r_int, hr_ref, hr_open⟩ := hex_int_ref
      set δ := min (t_int - g.startParam) (g.endParam - t_int)
      have hcov_int : ∀ s ∈ Ioo (t_int - δ) (t_int + δ), Sees poly g.pos (poly.boundaryParam s) :=
        fun s hs' => g.covers s
          ⟨by linarith [hs'.1, min_le_left (t_int - g.startParam) (g.endParam - t_int)],
           by linarith [hs'.2, min_le_right (t_int - g.startParam) (g.endParam - t_int)]⟩
      have hline_int := on_extension_or_edge_of_interior_arc_reflex hs hccw hnv
        (lt_min (by linarith [ht_Ioo.1]) (by linarith [ht_Ioo.2])) hcov_int hgx hr_ref hr_open
      set w_int := poly.boundaryParam t_int - g.pos
      have hw_nc : cross u w_int ≠ 0 := by
        intro h0
        have hw_ne : w_int ≠ 0 := sub_ne_zero.mpr (Ne.symm hgx)
        obtain ⟨lam, hlam⟩ := exists_smul_of_cross_eq_zero hu_ne h0
        have hlam_ne : lam ≠ 0 := fun h => hw_ne (by rw [hlam, h, zero_smul])
        apply hnot_line_u
        rcases hline_int with ⟨k, hgk, hcrk⟩ | ⟨S, hS, hgS, hlS⟩
        · exact Or.inl ⟨k, hgk,
            (mul_eq_zero.mp (by rw [hlam, cross_smul_left] at hcrk; exact hcrk)).resolve_left
              hlam_ne⟩
        · exact Or.inr ⟨S, hS, hgS, fun z hz =>
            (mul_eq_zero.mp
              (by have := hlS z hz; rw [hlam, cross_smul_left] at this; exact this)).resolve_left
              hlam_ne⟩
      set d := if sgn * cross u w_int < 0 then w_int else -w_int
      have hd_ne : d ≠ 0 := by
        dsimp only [d]; split_ifs
        · exact sub_ne_zero.mpr (Ne.symm hgx)
        · exact neg_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hgx))
      have hsd : sgn * cross u d < 0 := by
        dsimp only [d]; split_ifs with h
        · exact h
        · rw [cross_neg_right]
          have hne : sgn * cross u w_int ≠ 0 := mul_ne_zero hsgn_ne hw_nc
          push Not at h; linarith [lt_of_le_of_ne h hne.symm]
      have hline_d : OnEdgeOrExtLine poly g.pos d := by
        dsimp only [d]; split_ifs
        · exact hline_int
        · rcases hline_int with ⟨k, hgk, hcrk⟩ | ⟨S, hS, hgS, hlS⟩
          · exact Or.inl ⟨k, hgk, by rw [cross_neg_left, hcrk, neg_zero]⟩
          · exact Or.inr ⟨S, hS, hgS, fun z hz => by rw [cross_neg_left, hlS z hz, neg_zero]⟩
      exact ⟨d, hd_ne, hsd, hcov_from_line hd_ne hsd hline_d,
        fun j hgj => absurd (mem_iUnion.mpr ⟨j, hgj⟩) hg_bd⟩
    · push Not at hex_int_ref
      set τ₀ := ρ / (2 * ‖d₀‖)
      have hτ₀ : 0 < τ₀ := div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hd₀_ne))
      have hray : ∀ τ ∈ Icc (0 : ℝ) τ₀, g.pos + τ • d₀ ∈ polyRegion poly := fun τ hτ =>
        interior_subset (hball (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg hτ.1]
          have h1 := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg d₀)
          have h2 : τ₀ * ‖d₀‖ = ρ / 2 := by
            dsimp only [τ₀]; field_simp [(norm_pos_iff.mpr hd₀_ne).ne']
          linarith))
      have hsees_F : ∀ x ∈ (arcParamCheckpoints g.startParam g.endParam).image poly.boundaryParam,
          Sees poly g.pos x := by
        intro x hx; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        exact g.covers t (arcParamCheckpoints_subset_Icc g.param_le t ht)
      obtain ⟨τ₁, hτ₁_pos, hτ₁_le, hτ₁_sees⟩ :=
        eventually_sees_finset_ray_of_no_blocking_reflex hs hccw hnv hτ₀ hray
          ((arcParamCheckpoints g.startParam g.endParam).image poly.boundaryParam) hsees_F
          (fun x hx hgx _ r href hr => by
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
            have htI := arcParamCheckpoints_subset_Icc g.param_le t ht
            rcases eq_or_lt_of_le htI.1 with rfl | hgt_a
            · rw [← ContiguousGuard.firstEndpoint_eq g] at hr ⊢
              obtain ⟨h1, h2⟩ := hrf r href hr
              constructor
              · have : cross u d₀ * cross u (poly (prevVertex r) - poly r) =
                    (sgn * cross u d₀) * (sgn * cross u (poly (prevVertex r) - poly r)) := by
                  linear_combination -(cross u d₀ * cross u (poly (prevVertex r) - poly r)) * hsq
                rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hcr_d₀.le h1
              · have : cross u d₀ * cross u (poly (nextVertex r) - poly r) =
                    (sgn * cross u d₀) * (sgn * cross u (poly (nextVertex r) - poly r)) := by
                  linear_combination -(cross u d₀ * cross u (poly (nextVertex r) - poly r)) * hsq
                rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hcr_d₀.le h2
            rcases eq_or_lt_of_le htI.2 with rfl | hlt_b
            · rw [← ContiguousGuard.lastEndpoint_eq g] at hr ⊢
              obtain ⟨h1, h2⟩ := hrl r href hr
              change cross v d₀ * cross v (poly (prevVertex r) - poly r) ≤ 0 ∧
                cross v d₀ * cross v (poly (nextVertex r) - poly r) ≤ 0
              rw [hv_eq, cross_smul_left, cross_smul_left, cross_smul_left]
              constructor
              · have : (c * cross u d₀) * (c * cross u (poly (prevVertex r) - poly r)) =
                    (c * c) * ((sgn * cross u d₀) *
                      (sgn * cross u (poly (prevVertex r) - poly r))) := by
                  linear_combination
                    -(c * c * cross u d₀ * cross u (poly (prevVertex r) - poly r)) * hsq
                rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc_pos.le hc_pos.le)
                  (mul_nonpos_of_nonpos_of_nonneg hcr_d₀.le h1)
              · have : (c * cross u d₀) * (c * cross u (poly (nextVertex r) - poly r)) =
                    (c * c) * ((sgn * cross u d₀) *
                      (sgn * cross u (poly (nextVertex r) - poly r))) := by
                  linear_combination
                    -(c * c * cross u d₀ * cross u (poly (nextVertex r) - poly r)) * hsq
                rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc_pos.le hc_pos.le)
                  (mul_nonpos_of_nonpos_of_nonneg hcr_d₀.le h2)
            · exact absurd hr (hex_int_ref t ht ⟨hgt_a, hlt_b⟩ hgx r href))
      exact ⟨d₀, hd₀_ne, hcr_d₀, ⟨τ₁, hτ₁_pos, fun τ hτ =>
        (mem_coveringRegion_arc_iff_arcParamCheckpoints g).mpr
          ⟨hray τ ⟨hτ.1, le_trans hτ.2 hτ₁_le⟩, fun t ht =>
            hτ₁_sees τ hτ (poly.boundaryParam t) (Finset.mem_image_of_mem _ ht)⟩⟩,
        fun j hgj => absurd (mem_iUnion.mpr ⟨j, hgj⟩) hg_bd⟩

/-- Shrinks `τ₁` so that every perturbed position `g.pos + τ • d` still has an arc point with
non-positive dot product against `u_ref - τ • d` (for any positive multiple `u_ref = α • u`). -/
theorem two_pi_shrink_opp {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (g : ContiguousGuard poly) (hnv : ∀ i : Fin n, g.pos ≠ poly i)
    (hex_opp : (∃ t_g ∈ Ioo g.startParam g.endParam, poly.boundaryParam t_g = g.pos) ∨
      ∃ t_opp ∈ Ioo g.startParam g.endParam,
        (poly.boundaryParam t_opp - g.pos).re * (g.firstEndpoint - g.pos).re +
          (poly.boundaryParam t_opp - g.pos).im * (g.firstEndpoint - g.pos).im < 0)
    (u_ref : ℂ) (hu_ref : ∃ α : ℝ, 0 < α ∧ u_ref = α • (g.firstEndpoint - g.pos))
    {d : ℂ} {τ₁ : ℝ} (hτ₁ : 0 < τ₁)
    (hg_par : ∀ j : Fin n, g.pos ∈ poly.edgeSet ℝ j → cross (poly (nextVertex j) - poly j) d = 0) :
    ∃ τ₂ > 0, τ₂ ≤ τ₁ ∧ ∀ τ ∈ Ioo (0 : ℝ) τ₂,
      ∃ z ∈ g.arc, (z - (g.pos + τ • d)).re * (u_ref - τ • d).re +
        (z - (g.pos + τ • d)).im * (u_ref - τ • d).im ≤ 0 := by
  rcases hex_opp with ⟨t_g, htg_Ioo, htg_eq⟩ | ⟨t_opp, htopp_Ioo, htopp_neg⟩
  · set k : ℤ := ⌊t_g⌋
    set e : Fin n := (ZMod.finEquiv n).symm k
    set sg : ℝ := t_g - (k : ℝ)
    have hsgI : sg ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t_g), by linarith [Int.lt_floor_add_one t_g]⟩
    have hbp_e : poly.edgePath ℝ e sg = g.pos :=
      (poly.boundaryParam_eq_edgePath k
        ⟨Int.floor_le t_g, (Int.lt_floor_add_one t_g).le⟩).symm.trans htg_eq
    have hsg0 : 0 < sg := lt_of_le_of_ne hsgI.1 fun h0 =>
      hnv e (by rw [← hbp_e, ← h0]; simp [Polygon.edgePath])
    have hsg1 : sg < 1 := lt_of_le_of_ne hsgI.2 fun h1 =>
      hnv (nextVertex e) (by rw [← hbp_e, h1]; simp [Polygon.edgePath, nextVertex_eq_finRotate])
    have hge : g.pos ∈ poly.edgeSet ℝ e := by
      rw [Polygon.edgeSet_eq_image_edgePath]; exact ⟨sg, hsgI, hbp_e⟩
    set de := poly (nextVertex e) - poly e
    obtain ⟨lam, hlam⟩ := exists_smul_of_cross_eq_zero
      (sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm) (hg_par e hge)
    set δ := min (min sg (1 - sg)) (min (t_g - g.startParam) (g.endParam - t_g))
    have hδ : 0 < δ := lt_min (lt_min hsg0 (by linarith))
      (lt_min (by linarith [htg_Ioo.1]) (by linarith [htg_Ioo.2]))
    set τ₂ := min τ₁ (δ / (|lam| + 1))
    refine ⟨τ₂, lt_min hτ₁ (div_pos hδ (by positivity)), min_le_left _ _, fun τ hτ => ?_⟩
    have hbd : |τ * lam| < δ := by
      rw [abs_mul, abs_of_pos hτ.1]
      have h1 : τ < δ / (|lam| + 1) := lt_of_lt_of_le hτ.2 (min_le_right _ _)
      have h2 := mul_lt_mul_of_pos_right h1 (show 0 < |lam| + 1 by positivity)
      have h3 : δ / (|lam| + 1) * (|lam| + 1) = δ := by
        field_simp [(show (|lam| + 1 : ℝ) ≠ 0 by positivity)]
      nlinarith [hτ.1]
    have hab := abs_lt.mp hbd
    have ht_in : t_g + τ * lam ∈ Icc g.startParam g.endParam :=
      ⟨by linarith [min_le_right (min sg (1 - sg)) (min (t_g - g.startParam) (g.endParam - t_g)),
          min_le_left (t_g - g.startParam) (g.endParam - t_g)],
       by linarith [min_le_right (min sg (1 - sg)) (min (t_g - g.startParam) (g.endParam - t_g)),
          min_le_right (t_g - g.startParam) (g.endParam - t_g)]⟩
    have ht_k : t_g + τ * lam ∈ Icc (k : ℝ) ((k : ℝ) + 1) := by
      have h1 : δ ≤ sg := le_trans (min_le_left _ _) (min_le_left _ _)
      have h2 : δ ≤ 1 - sg := le_trans (min_le_left _ _) (min_le_right _ _)
      dsimp only [sg] at h1 h2; exact ⟨by linarith, by linarith⟩
    have hbp_eq : poly.boundaryParam (t_g + τ * lam) = g.pos + τ • d := by
      rw [poly.boundaryParam_eq_edgePath k ht_k]
      have hl : ∀ r : ℝ, poly.edgePath ℝ e r = poly e + r • de := fun r => by
        have := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) r
        change poly.edgePath ℝ e r = _ at this; rw [this]; dsimp only [de]; module
      rw [hl, ← hbp_e, hl, hlam]; simp only [sg, de, nextVertex_eq_finRotate]; module
    refine ⟨g.pos + τ • d, ?_, by simp⟩
    rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]; exact ⟨t_g + τ * lam, ht_in, hbp_eq⟩
  · obtain ⟨α, hα_pos, hu_eq⟩ := hu_ref
    have hdot0 : (poly.boundaryParam t_opp - g.pos).re * u_ref.re +
        (poly.boundaryParam t_opp - g.pos).im * u_ref.im < 0 := by
      rw [hu_eq]; simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      nlinarith
    have hc_dot : Continuous (fun τ : ℝ =>
        (poly.boundaryParam t_opp - (g.pos + τ • d)).re * (u_ref - τ • d).re +
          (poly.boundaryParam t_opp - (g.pos + τ • d)).im * (u_ref - τ • d).im) := by fun_prop
    have hev := (hc_dot.tendsto 0).eventually (gt_mem_nhds (by simpa using hdot0))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨min τ₁ δ, lt_min hτ₁ hδ, min_le_left _ _, fun τ hτ =>
      ⟨poly.boundaryParam t_opp, by
        rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]
        exact ⟨t_opp, Ioo_subset_Icc_self htopp_Ioo, rfl⟩,
       (hball (by
         rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]
         exact lt_of_lt_of_le hτ.2 (min_le_right _ _))).le⟩⟩

end Papers.arxiv_2412_15053
