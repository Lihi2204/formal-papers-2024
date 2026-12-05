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

public import Papers.arxiv_2405_21034.PolygonSquareHomeo

import Mathlib.Topology.Compactness.Compact
import TauCeti.Geometry.Polygon.Simple

/-!
# Piecewise-Linear Square Homeomorphism and Four-Point Crossing in Simple Polygons

Using `PolygonSquareHomeo` (Maehara rectangle crossing + radial boundary-homeomorphism extension)
and `PolygonSplit.splitSimplePolygon` (ear-clipping triangulation), this module proves:

1. **`exists_homeo_sqSet_polygonRegion`**: every simple polygon region `polygonRegion P` is
   homeomorphic to the closed square `sqSet = [-1, 1]²`, sending `sqBdy = ∂([-1, 1]²)` onto
   `polygonBoundary P`.
2. **`polygonRegion_four_point_crossing_of_arc`**: any two continuous paths in `polygonRegion P`
   joining alternating boundary quadruples along any simple periodic boundary parameterization
   must intersect.

## Main results
* `exists_homeo_sqSet_polygonRegion`: piecewise-linear square homeomorphism for any simple polygon.
* `polygonRegion_four_point_crossing_of_arc`: four-point alternating-chord crossing theorem.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped unitInterval

public section

/-! ### Part 1: Triangle Base Case (`P.numVertices = 3`) -/

/-- Base case (`P.numVertices = 3`): radial homeomorphism `↥sqSet ≃ₜ ↥(polygonRegion P)` taking
`sqBdy` onto `polygonBoundary P`. -/
private noncomputable def triangleHomeo (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    (h3 : P.numVertices = 3) :
    { e : ↥sqSet ≃ₜ ↥(polygonRegion P) //
      ∀ p : ↥sqSet, (e p : ℂ) ∈ polygonBoundary P ↔ p.1 ∈ sqBdy } := by
  obtain ⟨hnc, hreg⟩ := polygonRegion_eq_convexHull_of_three P h3
  let v₀ := P.toPolygon ⟨0, by omega⟩
  let v₁ := P.toPolygon ⟨1, by omega⟩
  let v₂ := P.toPolygon ⟨2, by omega⟩
  let D : ℝ := cross2D (v₁ - v₀) (v₂ - v₀)
  have hD : D ≠ 0 := hnc
  have hD_eq : D = (v₁.re - v₀.re) * (v₂.im - v₀.im) - (v₁.im - v₀.im) * (v₂.re - v₀.re) :=
    cross2D_eq (v₁ - v₀) (v₂ - v₀)
  let α₁ : ℂ → ℝ := fun w ↦ cross2D (w - v₀) (v₂ - v₀) / D
  let α₂ : ℂ → ℝ := fun w ↦ cross2D (v₁ - v₀) (w - v₀) / D
  let α₀ : ℂ → ℝ := fun w ↦ 1 - α₁ w - α₂ w
  have hbary_sum : ∀ w : ℂ, α₀ w • v₀ + α₁ w • v₁ + α₂ w • v₂ = w := fun w ↦ by
    have hre : (α₀ w • v₀ + α₁ w • v₁ + α₂ w • v₂).re = w.re := by
      simp only [α₀, α₁, α₂, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp [hD]
      rw [hD_eq, cross2D_eq, cross2D_eq]
      simp only [Complex.sub_re, Complex.sub_im]; ring
    have him : (α₀ w • v₀ + α₁ w • v₁ + α₂ w • v₂).im = w.im := by
      simp only [α₀, α₁, α₂, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      field_simp [hD]
      rw [hD_eq, cross2D_eq, cross2D_eq]
      simp only [Complex.sub_re, Complex.sub_im]; ring
    exact Complex.ext hre him
  have hbary_uniq : ∀ (a b c : ℝ), a + b + c = 1 →
      α₀ (a • v₀ + b • v₁ + c • v₂) = a ∧
      α₁ (a • v₀ + b • v₁ + c • v₂) = b ∧
      α₂ (a • v₀ + b • v₁ + c • v₂) = c := fun a b c habc ↦ by
    have ha : a = 1 - b - c := by linarith
    have h1 : α₁ (a • v₀ + b • v₁ + c • v₂) = b := by
      dsimp only [α₁]; rw [div_eq_iff hD, hD_eq, cross2D_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        add_zero, ha]; ring
    have h2 : α₂ (a • v₀ + b • v₁ + c • v₂) = c := by
      dsimp only [α₂]; rw [div_eq_iff hD, hD_eq, cross2D_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        add_zero, ha]; ring
    exact ⟨by dsimp only [α₀]; linarith, h1, h2⟩
  have hmem_reg_iff : ∀ w : ℂ, w ∈ polygonRegion P ↔ 0 ≤ α₀ w ∧ 0 ≤ α₁ w ∧ 0 ≤ α₂ w := fun w ↦ by
    rw [hreg]
    constructor
    · intro hw
      have hsub : convexHull ℝ ({v₀, v₁, v₂} : Set ℂ) ⊆ { x | 0 ≤ α₀ x ∧ 0 ≤ α₁ x ∧ 0 ≤ α₂ x } := by
        apply convexHull_min
        · rintro x (rfl | rfl | rfl)
          · have h := hbary_uniq 1 0 0 (by norm_num)
            simp only [one_smul, zero_smul, add_zero] at h
            exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
          · have h := hbary_uniq 0 1 0 (by norm_num)
            simp only [one_smul, zero_smul, zero_add, add_zero] at h
            exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
          · have h := hbary_uniq 0 0 1 (by norm_num)
            simp only [one_smul, zero_smul, zero_add] at h
            exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
        · intro x hx y hy s t hs ht hst
          have hlin : s • x + t • y =
              (s * α₀ x + t * α₀ y) • v₀ + (s * α₁ x + t * α₁ y) • v₁ +
              (s * α₂ x + t * α₂ y) • v₂ := by
            conv_lhs => rw [← hbary_sum x, ← hbary_sum y]
            simp only [smul_add, smul_smul, add_smul]; abel
          have hsum : (s * α₀ x + t * α₀ y) + (s * α₁ x + t * α₁ y) + (s * α₂ x + t * α₂ y) =
            1 := by
            dsimp only [α₀]; linear_combination hst
          have hu := hbary_uniq _ _ _ hsum
          change 0 ≤ α₀ (s • x + t • y) ∧ 0 ≤ α₁ (s • x + t • y) ∧ 0 ≤ α₂ (s • x + t • y)
          rw [hlin, hu.1, hu.2.1, hu.2.2]
          exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
            by nlinarith [hx.2.2, hy.2.2]⟩
      exact hsub hw
    · rintro ⟨h0, h1, h2⟩
      have hconv := convex_convexHull ℝ ({v₀, v₁, v₂} : Set ℂ)
      have hv0 : v₀ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set ℂ) := subset_convexHull _ _ (by simp)
      have hv1 : v₁ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set ℂ) := subset_convexHull _ _ (by simp)
      have hv2 : v₂ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set ℂ) := subset_convexHull _ _ (by simp)
      rw [← hbary_sum w]
      by_cases h12 : α₁ w + α₂ w = 0
      · have h10 : α₁ w = 0 := by linarith
        have h20 : α₂ w = 0 := by linarith
        have h01 : α₀ w = 1 := by dsimp only [α₀]; linarith
        rw [h01, h10, h20, one_smul, zero_smul, zero_smul, add_zero, add_zero]; exact hv0
      · have hpos : 0 < α₁ w + α₂ w := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have hq : (α₁ w / (α₁ w + α₂ w)) • v₁ + (α₂ w / (α₁ w + α₂ w)) • v₂ ∈
            convexHull ℝ ({v₀, v₁, v₂} : Set ℂ) :=
          hconv hv1 hv2 (div_nonneg h1 hpos.le) (div_nonneg h2 hpos.le) (by field_simp [hpos.ne'])
        have hcomb := hconv hv0 hq h0 hpos.le (by dsimp only [α₀]; linarith)
        have heq : α₀ w • v₀ + (α₁ w + α₂ w) • ((α₁ w / (α₁ w + α₂ w)) • v₁ +
            (α₂ w / (α₁ w + α₂ w)) • v₂) = α₀ w • v₀ + α₁ w • v₁ + α₂ w • v₂ := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
            mul_div_cancel₀ _ hpos.ne', add_assoc]
        rwa [← heq]
  have hmem_bdy_iff : ∀ w : ℂ, w ∈ polygonBoundary P ↔
      w ∈ polygonRegion P ∧ (α₀ w = 0 ∨ α₁ w = 0 ∨ α₂ w = 0) := fun w ↦ by
    have hrot0 : finRotate P.numVertices ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      apply Fin.ext; simp [finRotate_apply, h3]
    have hrot1 : finRotate P.numVertices ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
      apply Fin.ext; simp [finRotate_apply, Fin.val_add, h3]
    have hrot2 : finRotate P.numVertices ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
      apply Fin.ext; simp [finRotate_apply, Fin.val_add, h3]
    constructor
    · intro hw
      refine ⟨polygonBoundary_subset_polygonRegion P hw, ?_⟩
      rw [polygonBoundary_eq_boundary, Polygon.boundary, mem_iUnion] at hw
      obtain ⟨k, hk⟩ := hw
      rw [Polygon.edgeSet_eq_image_edgePath] at hk
      obtain ⟨t, ht, rfl⟩ := hk
      change α₀ (AffineMap.lineMap (P.toPolygon k) (P.toPolygon (finRotate P.numVertices k)) t) =
        0 ∨
        α₁ (AffineMap.lineMap (P.toPolygon k) (P.toPolygon (finRotate P.numVertices k)) t) = 0 ∨
        α₂ (AffineMap.lineMap (P.toPolygon k) (P.toPolygon (finRotate P.numVertices k)) t) = 0
      rw [AffineMap.lineMap_apply_module]
      have hk_cases : k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ ∨ k = ⟨2, by omega⟩ := by
        rcases k with ⟨kv, hkv⟩
        have : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      rcases hk_cases with rfl | rfl | rfl
      · rw [hrot0]; right; right
        have h := (hbary_uniq (1 - t) t 0 (by ring)).2.2
        rw [zero_smul, add_zero] at h; exact h
      · rw [hrot1]; left
        have h := (hbary_uniq 0 (1 - t) t (by ring)).1
        rw [zero_smul, zero_add] at h; exact h
      · rw [hrot2]; right; left
        have h := (hbary_uniq t 0 (1 - t) (by ring)).2.1
        rw [zero_smul, add_zero, add_comm] at h; exact h
    · rintro ⟨hw_reg, hzero⟩
      obtain ⟨h0, h1, h2⟩ := (hmem_reg_iff w).mp hw_reg
      have hsum : α₀ w + α₁ w + α₂ w = 1 := by dsimp only [α₀]; ring
      rw [← hbary_sum w]
      rcases hzero with hz | hz | hz
      · rw [hz, zero_smul, zero_add]
        have hseg : α₁ w • v₁ + α₂ w • v₂ ∈ segment ℝ v₁ v₂ :=
          ⟨α₁ w, α₂ w, h1, h2, by linarith, rfl⟩
        have hsub := edge_segment_subset_polygonBoundary P ⟨1, by omega⟩
        rw [hrot1] at hsub; exact hsub hseg
      · rw [hz, zero_smul, add_zero]
        have hseg : α₀ w • v₀ + α₂ w • v₂ ∈ segment ℝ v₂ v₀ :=
          ⟨α₂ w, α₀ w, h2, h0, by linarith, add_comm _ _⟩
        have hsub := edge_segment_subset_polygonBoundary P ⟨2, by omega⟩
        rw [hrot2] at hsub; exact hsub hseg
      · rw [hz, zero_smul, add_zero]
        have hseg : α₀ w • v₀ + α₁ w • v₁ ∈ segment ℝ v₀ v₁ :=
          ⟨α₀ w, α₁ w, h0, h1, by linarith, rfl⟩
        have hsub := edge_segment_subset_polygonBoundary P ⟨0, by omega⟩
        rw [hrot0] at hsub; exact hsub hseg
  obtain ⟨hφ_cont, hφ_per, hφ_inj, hφ_img, _⟩ := orientedPolyArc_properties P ⟨0, by omega⟩ true
  obtain ⟨θ, _⟩ := sqBdyHomeoOfPeriodic (L := (P.numVertices : ℝ))
    (by exact_mod_cast NeZero.pos P.numVertices)
    hφ_cont hφ_per hφ_inj hφ_img
    (g := fun u ↦ (P.numVertices : ℝ) / 4 * u) (by fun_prop)
    (fun a b hab ↦ mul_lt_mul_of_pos_left hab (by positivity))
    (by ring)
  let m : ℂ := (1 / 3 : ℝ) • v₀ + (1 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂
  have hm_bary : α₀ m = 1 / 3 ∧ α₁ m = 1 / 3 ∧ α₂ m = 1 / 3 := hbary_uniq _ _ _ (by norm_num)
  have hm_reg : m ∈ polygonRegion P := (hmem_reg_iff m).mpr
    ⟨by linarith [hm_bary.1], by linarith [hm_bary.2.1], by linarith [hm_bary.2.2]⟩
  let F : ↥sqSet → ↥(polygonRegion P) := fun p ↦
    if h0 : sqNorm p.1 = 0 then ⟨m, hm_reg⟩
    else
      let r := sqNorm p.1
      have hr : 0 < r := lt_of_le_of_ne (sqNorm_nonneg p.1) (Ne.symm h0)
      have hr1 : r ≤ 1 := (sqNorm_le_one_iff p.1).mpr p.2
      let u : ↥sqBdy := ⟨(p.1.1 / r, p.1.2 / r),
        mem_sqBdy_iff.mpr ⟨(sqNorm_le_one_iff _).mp (sqNorm_div_self h0).le, sqNorm_div_self h0⟩⟩
      ⟨(1 - r) • m + r • (θ u).1, by
        rw [hreg]
        exact (convex_convexHull ℝ _) (hreg ▸ hm_reg)
          (hreg ▸ polygonBoundary_subset_polygonRegion P (θ u).2) (by linarith) hr.le (by ring)⟩
  have hF_zero : ∀ {p : ↥sqSet}, sqNorm p.1 = 0 → (F p).1 = m := fun {p} h0 ↦ by
    dsimp only [F]; split_ifs; rfl
  have hF_nz : ∀ {p : ↥sqSet} (h0 : sqNorm p.1 ≠ 0),
      (F p).1 = (1 - sqNorm p.1) • m + sqNorm p.1 •
        (θ ⟨(p.1.1 / sqNorm p.1, p.1.2 / sqNorm p.1),
          mem_sqBdy_iff.mpr ⟨(sqNorm_le_one_iff _).mp (sqNorm_div_self h0).le,
            sqNorm_div_self h0⟩⟩).1 := fun {p} h0 ↦ by
    dsimp only [F]; split_ifs with h
    · exact absurd h h0
    · rfl
  let μ : ℂ → ℝ := fun w ↦ min (α₀ w) (min (α₁ w) (α₂ w))
  have hμ_le : ∀ w ∈ polygonRegion P, 0 ≤ μ w ∧ μ w ≤ 1 / 3 := fun w hw ↦ by
    obtain ⟨h0, h1, h2⟩ := (hmem_reg_iff w).mp hw
    refine ⟨le_min h0 (le_min h1 h2), ?_⟩
    have hsum : α₀ w + α₁ w + α₂ w = 1 := by dsimp only [α₀]; ring
    have ha : μ w ≤ α₀ w := min_le_left _ _
    have hb : μ w ≤ α₁ w := (min_le_right _ _).trans (min_le_left _ _)
    have hc : μ w ≤ α₂ w := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hμ_zero_iff : ∀ w ∈ polygonRegion P, μ w = 0 ↔ w ∈ polygonBoundary P := fun w hw ↦ by
    rw [hmem_bdy_iff]
    obtain ⟨h0, h1, h2⟩ := (hmem_reg_iff w).mp hw
    constructor
    · intro hμ0
      refine ⟨hw, ?_⟩
      rcases min_choice (α₀ w) (min (α₁ w) (α₂ w)) with h | h
      · left; linarith
      · rcases min_choice (α₁ w) (α₂ w) with h' | h'
        · right; left; linarith
        · right; right; linarith
    · rintro ⟨_, hzero⟩
      have hge := (hμ_le w hw).1
      rcases hzero with h | h | h
      · exact le_antisymm ((min_le_left _ _).trans h.le) hge
      · exact le_antisymm (((min_le_right _ _).trans (min_le_left _ _)).trans h.le) hge
      · exact le_antisymm (((min_le_right _ _).trans (min_le_right _ _)).trans h.le) hge
  have hF_bary : ∀ (r : ℝ) (u : ↥sqBdy),
      let w := (1 - r) • m + r • (θ u).1
      α₀ w = (1 - r) / 3 + r * α₀ (θ u).1 ∧
      α₁ w = (1 - r) / 3 + r * α₁ (θ u).1 ∧
      α₂ w = (1 - r) / 3 + r * α₂ (θ u).1 := by
    intro r u
    have heq : (1 - r) • m + r • (θ u).1 =
        ((1 - r) / 3 + r * α₀ (θ u).1) • v₀ +
        ((1 - r) / 3 + r * α₁ (θ u).1) • v₁ +
        ((1 - r) / 3 + r * α₂ (θ u).1) • v₂ := by
      conv_lhs => rw [← hbary_sum (θ u).1]
      dsimp only [m]; simp only [smul_add, smul_smul, add_smul]
      have h1 : (1 - r) * (1 / 3) = (1 - r) / 3 := by ring
      rw [h1]; abel
    have hsum : ((1 - r) / 3 + r * α₀ (θ u).1) + ((1 - r) / 3 + r * α₁ (θ u).1) +
        ((1 - r) / 3 + r * α₂ (θ u).1) = 1 := by dsimp only [α₀]; ring
    rw [heq]; exact hbary_uniq _ _ _ hsum
  have hμ_F : ∀ p : ↥sqSet, 1 - 3 * μ (F p).1 = sqNorm p.1 := fun p ↦ by
    by_cases h0 : sqNorm p.1 = 0
    · rw [hF_zero h0, h0]; dsimp only [μ]; rw [hm_bary.1, hm_bary.2.1, hm_bary.2.2]; norm_num
    · have hr : 0 < sqNorm p.1 := lt_of_le_of_ne (sqNorm_nonneg p.1) (Ne.symm h0)
      let u : ↥sqBdy := ⟨(p.1.1 / sqNorm p.1, p.1.2 / sqNorm p.1),
        mem_sqBdy_iff.mpr ⟨(sqNorm_le_one_iff _).mp (sqNorm_div_self h0).le, sqNorm_div_self h0⟩⟩
      have hb := hF_bary (sqNorm p.1) u
      have hμu : μ (θ u).1 = 0 :=
        (hμ_zero_iff (θ u).1 (polygonBoundary_subset_polygonRegion P (θ u).2)).mpr (θ u).2
      have hμw : μ ((1 - sqNorm p.1) • m + sqNorm p.1 • (θ u).1) = (1 - sqNorm p.1) / 3 := by
        dsimp only [μ] at hμu ⊢
        rw [hb.1, hb.2.1, hb.2.2, min_add_add_left, min_add_add_left,
          ← mul_min_of_nonneg _ _ hr.le, ← mul_min_of_nonneg _ _ hr.le, hμu, mul_zero, add_zero]
      rw [hF_nz h0, show μ ((1 - sqNorm p.1) • m + sqNorm p.1 • (θ u).1) =
        (1 - sqNorm p.1) / 3 from hμw]
      ring
  have hF_bij : Function.Bijective F := by
    constructor
    · intro p₁ p₂ h
      have hval : (F p₁).1 = (F p₂).1 := congrArg Subtype.val h
      have hr_eq : sqNorm p₁.1 = sqNorm p₂.1 := by rw [← hμ_F p₁, ← hμ_F p₂, hval]
      by_cases h0 : sqNorm p₁.1 = 0
      · exact Subtype.ext (((sqNorm_eq_zero_iff p₁.1).mp h0).trans
          ((sqNorm_eq_zero_iff p₂.1).mp (hr_eq ▸ h0)).symm)
      · have h0' : sqNorm p₂.1 ≠ 0 := hr_eq ▸ h0
        have hr : 0 < sqNorm p₁.1 := lt_of_le_of_ne (sqNorm_nonneg p₁.1) (Ne.symm h0)
        rw [hF_nz h0, hF_nz h0'] at hval
        let u₁ : ↥sqBdy := ⟨(p₁.1.1 / sqNorm p₁.1, p₁.1.2 / sqNorm p₁.1),
          mem_sqBdy_iff.mpr ⟨(sqNorm_le_one_iff _).mp (sqNorm_div_self h0).le, sqNorm_div_self h0⟩⟩
        let u₂ : ↥sqBdy := ⟨(p₂.1.1 / sqNorm p₂.1, p₂.1.2 / sqNorm p₂.1),
          mem_sqBdy_iff.mpr ⟨(sqNorm_le_one_iff _).mp (sqNorm_div_self h0').le,
            sqNorm_div_self h0'⟩⟩
        have hval' : (1 - sqNorm p₁.1) • m + sqNorm p₁.1 • (θ u₁).1 =
            (1 - sqNorm p₁.1) • m + sqNorm p₁.1 • (θ u₂).1 := by
          have hsub : (1 - sqNorm p₂.1) • m + sqNorm p₂.1 • (θ u₂).1 =
              (1 - sqNorm p₁.1) • m + sqNorm p₁.1 • (θ u₂).1 := by rw [hr_eq]
          exact hval.trans hsub
        have hθ_eq : (θ u₁).1 = (θ u₂).1 :=
          smul_right_injective ℂ hr.ne' (add_left_cancel hval')
        have hu_eq := congrArg Subtype.val (θ.injective (Subtype.ext hθ_eq))
        have h1 : p₁.1.1 / sqNorm p₁.1 = p₂.1.1 / sqNorm p₁.1 := by
          have := congrArg Prod.fst hu_eq; dsimp only [u₁, u₂] at this; rwa [← hr_eq] at this
        have h2 : p₁.1.2 / sqNorm p₁.1 = p₂.1.2 / sqNorm p₁.1 := by
          have := congrArg Prod.snd hu_eq; dsimp only [u₁, u₂] at this; rwa [← hr_eq] at this
        exact Subtype.ext (Prod.ext ((div_left_inj₀ hr.ne').mp h1) ((div_left_inj₀ hr.ne').mp h2))
    · intro ⟨w, hw⟩
      let r : ℝ := 1 - 3 * μ w
      have hr_bounds := hμ_le w hw
      have hr0 : 0 ≤ r := by dsimp only [r]; linarith
      have hr1 : r ≤ 1 := by dsimp only [r]; linarith
      by_cases h0 : r = 0
      · have hμ3 : μ w = 1 / 3 := by dsimp only [r] at h0; linarith
        have hsum : α₀ w + α₁ w + α₂ w = 1 := by dsimp only [α₀]; ring
        have h0_ge : 1 / 3 ≤ α₀ w := hμ3 ▸ min_le_left _ _
        have h1_ge : 1 / 3 ≤ α₁ w := hμ3 ▸ (min_le_right _ _).trans (min_le_left _ _)
        have h2_ge : 1 / 3 ≤ α₂ w := hμ3 ▸ (min_le_right _ _).trans (min_le_right _ _)
        have hw_m : w = m := by
          rw [← hbary_sum w]; dsimp only [m]
          rw [show α₀ w = 1 / 3 by linarith, show α₁ w = 1 / 3 by linarith,
            show α₂ w = 1 / 3 by linarith]
        refine ⟨⟨(0, 0), mem_sqSet_iff.mpr ⟨by norm_num, by norm_num⟩⟩, Subtype.ext ?_⟩
        change (F ⟨(0, 0), mem_sqSet_iff.mpr ⟨by norm_num, by norm_num⟩⟩).1 = w
        rw [hF_zero ((sqNorm_eq_zero_iff (0, 0)).mpr rfl), hw_m]
      · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
        let q : ℂ := ((α₀ w - μ w) / r) • v₀ + ((α₁ w - μ w) / r) • v₁ + ((α₂ w - μ w) / r) • v₂
        have hq_sum : (α₀ w - μ w) / r + (α₁ w - μ w) / r + (α₂ w - μ w) / r = 1 := by
          have : α₀ w + α₁ w + α₂ w = 1 := by dsimp only [α₀]; ring
          field_simp [hr_pos.ne']; dsimp only [r]; linarith
        have hq_bary := hbary_uniq _ _ _ hq_sum
        have hq_reg : q ∈ polygonRegion P := (hmem_reg_iff q).mpr ⟨
          by rw [hq_bary.1]; exact div_nonneg (sub_nonneg.mpr (min_le_left _ _)) hr_pos.le,
          by
            rw [hq_bary.2.1]
            exact div_nonneg (sub_nonneg.mpr ((min_le_right _ _).trans (min_le_left _ _)))
              hr_pos.le,
          by
            rw [hq_bary.2.2]
            exact div_nonneg (sub_nonneg.mpr ((min_le_right _ _).trans (min_le_right _ _)))
              hr_pos.le⟩
        have hq_bdy : q ∈ polygonBoundary P := (hmem_bdy_iff q).mpr ⟨hq_reg, by
          rcases min_choice (α₀ w) (min (α₁ w) (α₂ w)) with hm | hm
          · left; rw [hq_bary.1]; dsimp only [μ]; rw [hm, sub_self, zero_div]
          · rcases min_choice (α₁ w) (α₂ w) with hm' | hm'
            · right; left; rw [hq_bary.2.1]; dsimp only [μ]; rw [hm, hm', sub_self, zero_div]
            · right; right; rw [hq_bary.2.2]; dsimp only [μ]; rw [hm, hm', sub_self, zero_div]⟩
        let u : ↥sqBdy := θ.symm ⟨q, hq_bdy⟩
        have hu_norm : sqNorm u.1 = 1 := (mem_sqBdy_iff.mp u.2).2
        let p : ↥sqSet := ⟨(r * u.1.1, r * u.1.2),
          (sqNorm_le_one_iff _).mp (by rw [sqNorm_smul hr_pos.le, hu_norm, mul_one]; exact hr1)⟩
        refine ⟨p, Subtype.ext ?_⟩
        have hp_norm : sqNorm p.1 = r := by rw [sqNorm_smul hr_pos.le, hu_norm, mul_one]
        have hp_ne : sqNorm p.1 ≠ 0 := hp_norm.symm ▸ hr_pos.ne'
        rw [hF_nz hp_ne]
        have hu_eq : (⟨(p.1.1 / sqNorm p.1, p.1.2 / sqNorm p.1),
            mem_sqBdy_iff.mpr ⟨(sqNorm_le_one_iff _).mp (sqNorm_div_self hp_ne).le,
              sqNorm_div_self hp_ne⟩⟩ : ↥sqBdy) = u := by
          apply Subtype.ext
          change (p.1.1 / sqNorm p.1, p.1.2 / sqNorm p.1) = u.1
          rw [hp_norm]
          exact Prod.ext (mul_div_cancel_left₀ _ hr_pos.ne') (mul_div_cancel_left₀ _ hr_pos.ne')
        rw [hu_eq, hp_norm, θ.apply_symm_apply]
        change (1 - r) • m + r • q = w
        conv_rhs => rw [← hbary_sum w]
        dsimp only [m, q]
        simp only [smul_add, smul_smul, mul_div_cancel₀ _ hr_pos.ne']
        have hμr : (1 - r) * (1 / 3) = μ w := by dsimp only [r]; ring
        rw [hμr]
        have h0 : μ w • v₀ + (α₀ w - μ w) • v₀ = α₀ w • v₀ := by rw [← add_smul, add_sub_cancel]
        have h1 : μ w • v₁ + (α₁ w - μ w) • v₁ = α₁ w • v₁ := by rw [← add_smul, add_sub_cancel]
        have h2 : μ w • v₂ + (α₂ w - μ w) • v₂ = α₂ w • v₂ := by rw [← add_smul, add_sub_cancel]
        linear_combination h0 + h1 + h2
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases h0 : sqNorm p.1 = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := (isBounded_polygonRegion P).subset_closedBall m
      let C := max M 1
      have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      refine ⟨ε / C, div_pos hε hC, fun q hq ↦ ?_⟩
      have hp0 : p.1 = (0, 0) := (sqNorm_eq_zero_iff p.1).mp h0
      have hq_norm : sqNorm q.1 < ε / C := by
        have hd : dist q.1 (0, 0) < ε / C := by simpa [Subtype.dist_eq, hp0] using hq
        rw [Prod.dist_eq] at hd
        simpa [sqNorm_eq_max, Real.dist_eq] using hd
      change dist (F q).1 (F p).1 < ε
      rw [hF_zero h0]
      by_cases hq0 : sqNorm q.1 = 0
      · rw [hF_zero hq0, dist_self]; exact hε
      · rw [hF_nz hq0]
        set u : ↥sqBdy := ⟨(q.1.1 / sqNorm q.1, q.1.2 / sqNorm q.1),
          mem_sqBdy_iff.mpr ⟨(sqNorm_le_one_iff _).mp (sqNorm_div_self hq0).le,
            sqNorm_div_self hq0⟩⟩
        have hdist : dist ((1 - sqNorm q.1) • m + sqNorm q.1 • (θ u).1) m =
            sqNorm q.1 * dist (θ u).1 m := by
          rw [dist_eq_norm, dist_eq_norm]
          have hsub : (1 - sqNorm q.1) • m + sqNorm q.1 • (θ u).1 - m =
              sqNorm q.1 • ((θ u).1 - m) := by simp only [Complex.real_smul]; push_cast; ring
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqNorm_nonneg q.1)]
        have hleM : dist (θ u).1 m ≤ C :=
          (Metric.mem_closedBall.mp (hM (polygonBoundary_subset_polygonRegion P (θ u).2))).trans
            (le_max_left M 1)
        rw [hdist]
        calc sqNorm q.1 * dist (θ u).1 m ≤ sqNorm q.1 * C :=
          mul_le_mul_of_nonneg_left hleM (sqNorm_nonneg q.1)
          _ < (ε / C) * C := mul_lt_mul_of_pos_right hq_norm hC
          _ = ε := div_mul_cancel₀ ε hC.ne'
    · let U : Set ↥sqSet := { q | sqNorm q.1 ≠ 0 }
      have hU_open : IsOpen U := isOpen_ne.preimage (continuous_sqNorm.comp continuous_subtype_val)
      have hproj_cont : ContinuousOn (fun q : ↥sqSet ↦ (q.1.1 / sqNorm q.1,
        q.1.2 / sqNorm q.1)) U :=
        ((continuous_fst.comp continuous_subtype_val).continuousOn.div
          (continuous_sqNorm.comp continuous_subtype_val).continuousOn (fun q hq ↦ hq)).prodMk
          ((continuous_snd.comp continuous_subtype_val).continuousOn.div
            (continuous_sqNorm.comp continuous_subtype_val).continuousOn (fun q hq ↦ hq))
      have hmaps : MapsTo (fun q : ↥sqSet ↦ (q.1.1 / sqNorm q.1, q.1.2 / sqNorm q.1)) U sqBdy :=
        fun q hq ↦ mem_sqBdy_iff.mpr ⟨(sqNorm_le_one_iff _).mp (sqNorm_div_self hq).le,
          sqNorm_div_self hq⟩
      have hU_cont : Continuous (fun q : ↥U ↦ (F q.1).1) := by
        let u_fn : ↥U → ↥sqBdy := fun q ↦
          ⟨(q.1.1.1 / sqNorm q.1.1, q.1.1.2 / sqNorm q.1.1), hmaps q.2⟩
        have hu_cont : Continuous u_fn :=
          Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hproj_cont) _
        have hr_cont : Continuous (fun q : ↥U ↦ sqNorm q.1.1) :=
          continuous_sqNorm.comp (continuous_subtype_val.comp continuous_subtype_val)
        have hcomb : Continuous (fun q : ↥U ↦ (1 - sqNorm q.1.1) • m +
          sqNorm q.1.1 • (θ (u_fn q)).1) :=
          ((continuous_const.sub hr_cont).smul continuous_const).add
            (hr_cont.smul (continuous_subtype_val.comp (θ.continuous.comp hu_cont)))
        exact hcomb.congr fun q ↦ (hF_nz q.2).symm
      have hcont_on : ContinuousOn (fun q : ↥sqSet ↦ (F q).1) U :=
        continuousOn_iff_continuous_domRestrict.mpr hU_cont
      exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
        (hcont_on.continuousAt (hU_open.mem_nhds h0))
  have : CompactSpace ↥sqSet := isCompact_iff_compactSpace.mp isCompact_sqSet
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF_bij) hF_cont, fun p ↦ ?_⟩
  change (F p).1 ∈ polygonBoundary P ↔ p.1 ∈ sqBdy
  rw [← hμ_zero_iff (F p).1 (F p).2, mem_sqBdy_iff]
  have h1 := hμ_F p
  exact ⟨fun hμ0 ↦ ⟨p.2, by linarith⟩, fun hbdy ↦ by linarith [hbdy.2]⟩

/-! ### Part 2: Inductive Square Homeomorphism via `splitSimplePolygon` -/

/-- Helper: restrict a boundary-preserving homeomorphism `e : ↥sqSet ≃ₜ ↥(polygonRegion Q)` to
the boundary `↥sqBdy ≃ₜ ↥(polygonBoundary Q)`. -/
private noncomputable def restrictSqHomeoBdy {Q : SimplePolygon ℝ ℂ}
    (e : ↥sqSet ≃ₜ ↥(polygonRegion Q))
    (he : ∀ p : ↥sqSet, (e p : ℂ) ∈ polygonBoundary Q ↔ p.1 ∈ sqBdy) :
    ↥sqBdy ≃ₜ ↥(polygonBoundary Q) where
  toFun p := ⟨(e ⟨p.1, (mem_sqBdy_iff.mp p.2).1⟩).1, (he ⟨p.1, (mem_sqBdy_iff.mp p.2).1⟩).mpr p.2⟩
  invFun z := ⟨(e.symm ⟨z.1, polygonBoundary_subset_polygonRegion Q z.2⟩).1,
    (he _).mp (by simp [z.2])⟩
  left_inv p := Subtype.ext (by
    have := congrArg Subtype.val (e.symm_apply_apply ⟨p.1, (mem_sqBdy_iff.mp p.2).1⟩)
    exact this)
  right_inv z := Subtype.ext (by
    have := congrArg Subtype.val (e.apply_symm_apply ⟨z.1,
      polygonBoundary_subset_polygonRegion Q z.2⟩)
    exact this)
  continuous_toFun := (continuous_subtype_val.comp (e.continuous.comp
    (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp (e.symm.continuous.comp
    (continuous_subtype_val.subtype_mk _))).subtype_mk _

/-- **Simple-Polygon Square Homeomorphism**: every simple polygon region `polygonRegion P` is
homeomorphic to the closed unit square `sqSet = [-1, 1] × [-1, 1]`, sending `sqBdy` onto
`polygonBoundary P`. -/
theorem exists_homeo_sqSet_polygonRegion (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    ∃ e : ↥sqSet ≃ₜ ↥(polygonRegion P),
      ∀ p : ↥sqSet, (e p : ℂ) ∈ polygonBoundary P ↔ p.1 ∈ sqBdy := by
  suffices h : ∀ n : ℕ, ∀ (Q : SimplePolygon ℝ ℂ) [NeZero Q.numVertices],
      Q.numVertices = n →
      ∃ e : ↥sqSet ≃ₜ ↥(polygonRegion Q),
        ∀ p : ↥sqSet, (e p : ℂ) ∈ polygonBoundary Q ↔ p.1 ∈ sqBdy from
    h P.numVertices P rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q hnz hn
    have h3 : 3 ≤ Q.numVertices := Q.isSimple.three_le
    by_cases h3eq : Q.numVertices = 3
    · obtain ⟨e, he⟩ := triangleHomeo Q h3eq; exact ⟨e, he⟩
    · have h4 : 4 ≤ Q.numVertices := by omega
      obtain ⟨i, j, hij, hni, hnj, hdiag⟩ := exists_internal_diagonal Q h4
      obtain ⟨P₁, P₂, hnz1, hnz2, h31, h32, hsum, hun, hin, hbd1, hbd2, _, hseg1, hseg2⟩ :=
        splitSimplePolygon Q h4 hij.symm hni.symm hnj.symm hdiag
      let u := Q.toPolygon i
      let v := Q.toPolygon j
      obtain ⟨e₁, he₁⟩ := ih P₁.numVertices (by omega) P₁ rfl
      obtain ⟨e₂, he₂⟩ := ih P₂.numVertices (by omega) P₂ rfl
      obtain ⟨k₁, hk₁⟩ := hseg1
      have hdir₁ : ∃ (fwd : Bool),
          let φ₁ : ℝ → ℂ := fun t ↦ if fwd then P₁.toPolygon.boundaryParam ((k₁ : ℕ) + t)
            else P₁.toPolygon.boundaryParam ((k₁ : ℕ) + 1 - t)
          Continuous φ₁ ∧ Function.Periodic φ₁ (P₁.numVertices : ℝ) ∧
          InjOn φ₁ (Ico 0 (P₁.numVertices : ℝ)) ∧
          φ₁ '' Ico 0 (P₁.numVertices : ℝ) = polygonBoundary P₁ ∧
          ∀ t ∈ Icc (0 : ℝ) 1, φ₁ t = (1 - t) • u + t • v := by
        rcases segment_eq_segment_endpoints hk₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · obtain ⟨hc, hp, hi, him, hseg⟩ := orientedPolyArc_properties P₁ k₁ true
          refine ⟨true, hc, hp, hi, him, fun t ht ↦ ?_⟩
          have h1 := hseg t ht
          simp only [↓reduceIte] at h1
          exact h1.trans (by rw [← ha, ← hb])
        · obtain ⟨hc, hp, hi, him, hseg⟩ := orientedPolyArc_properties P₁ k₁ false
          refine ⟨false, hc, hp, hi, him, fun t ht ↦ ?_⟩
          have h1 := hseg t ht
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          exact h1.trans (by rw [← ha, ← hb])
      obtain ⟨k₂, hk₂⟩ := hseg2
      have hdir₂ : ∃ (fwd : Bool),
          let φ₂ : ℝ → ℂ := fun t ↦ if fwd then P₂.toPolygon.boundaryParam ((k₂ : ℕ) + t)
            else P₂.toPolygon.boundaryParam ((k₂ : ℕ) + 1 - t)
          Continuous φ₂ ∧ Function.Periodic φ₂ (P₂.numVertices : ℝ) ∧
          InjOn φ₂ (Ico 0 (P₂.numVertices : ℝ)) ∧
          φ₂ '' Ico 0 (P₂.numVertices : ℝ) = polygonBoundary P₂ ∧
          ∀ t ∈ Icc (0 : ℝ) 1, φ₂ t = (1 - t) • v + t • u := by
        rcases segment_eq_segment_endpoints hk₂ with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · obtain ⟨hc, hp, hi, him, hseg⟩ := orientedPolyArc_properties P₂ k₂ false
          refine ⟨false, hc, hp, hi, him, fun t ht ↦ ?_⟩
          have h1 := hseg t ht
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          exact h1.trans (by rw [← ha, ← hb])
        · obtain ⟨hc, hp, hi, him, hseg⟩ := orientedPolyArc_properties P₂ k₂ true
          refine ⟨true, hc, hp, hi, him, fun t ht ↦ ?_⟩
          have h1 := hseg t ht
          simp only [↓reduceIte] at h1
          exact h1.trans (by rw [← ha, ← hb])
      obtain ⟨fwd₁, hφ₁_c, hφ₁_p, hφ₁_i, hφ₁_im, hseg_arc₁⟩ := hdir₁
      obtain ⟨fwd₂, hφ₂_c, hφ₂_p, hφ₂_i, hφ₂_im, hseg_arc₂⟩ := hdir₂
      have hn₁_pos : (0 : ℝ) < P₁.numVertices := by exact_mod_cast NeZero.pos P₁.numVertices
      have hn₂_pos : (0 : ℝ) < P₂.numVertices := by exact_mod_cast NeZero.pos P₂.numVertices
      let g₁ : ℝ → ℝ := fun t ↦ if t ≤ 1 then t else 1 + (t - 1) * ((P₁.numVertices : ℝ) - 1) / 3
      have hg₁_c : Continuous g₁ :=
        Continuous.if_le continuous_id (by fun_prop) continuous_id continuous_const
          (fun t ht ↦ by subst ht; ring)
      have hg₁_m : StrictMono g₁ := by
        intro a b hab
        have hpos : (0 : ℝ) < (P₁.numVertices : ℝ) - 1 := by
          have : (3 : ℝ) ≤ P₁.numVertices := by exact_mod_cast h31
          linarith
        dsimp only [g₁]; split_ifs with ha hb hb <;> nlinarith
      obtain ⟨θ₁, hθ₁⟩ := sqBdyHomeoOfPeriodic hn₁_pos hφ₁_c hφ₁_p hφ₁_i hφ₁_im hg₁_c hg₁_m
        (by dsimp only [g₁]; norm_num)
      let g₂ : ℝ → ℝ := fun t ↦
        if t ≤ 2 then (t - 2) * ((P₂.numVertices : ℝ) - 1) / 3
        else if t ≤ 3 then t - 2
        else 1 + (t - 3) * ((P₂.numVertices : ℝ) - 1) / 3
      have hg₂_c : Continuous g₂ := by
        have htail : Continuous (fun t : ℝ ↦ if t ≤ 3 then t - 2
            else 1 + (t - 3) * ((P₂.numVertices : ℝ) - 1) / 3) :=
          Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
            (fun t ht ↦ by subst ht; ring)
        exact Continuous.if_le (by fun_prop) htail continuous_id continuous_const
          (fun t ht ↦ by subst ht; norm_num)
      have hg₂_m : StrictMono g₂ := by
        intro a b hab
        have hpos : (0 : ℝ) < (P₂.numVertices : ℝ) - 1 := by
          have : (3 : ℝ) ≤ P₂.numVertices := by exact_mod_cast h32
          linarith
        dsimp only [g₂]; split_ifs with a1 a2 b1 b2 c1 c2 <;> nlinarith
      obtain ⟨θ₂, hθ₂⟩ := sqBdyHomeoOfPeriodic hn₂_pos hφ₂_c hφ₂_p hφ₂_i hφ₂_im hg₂_c hg₂_m
        (by dsimp only [g₂]; norm_num; ring)
      let eb₁ := restrictSqHomeoBdy e₁ he₁
      let eb₂ := restrictSqHomeoBdy e₂ he₂
      let e₁' : ↥sqSet ≃ₜ ↥(polygonRegion P₁) := (extendSqHomeo (θ₁.trans eb₁.symm)).trans e₁
      let e₂' : ↥sqSet ≃ₜ ↥(polygonRegion P₂) := (extendSqHomeo (θ₂.trans eb₂.symm)).trans e₂
      have he₁'_bdy : ∀ p : ↥sqSet, (e₁' p : ℂ) ∈ polygonBoundary P₁ ↔ p.1 ∈ sqBdy := fun p ↦ by
        change (e₁ (extendSqHomeo (θ₁.trans eb₁.symm) p) : ℂ) ∈ polygonBoundary P₁ ↔ p.1 ∈ sqBdy
        rw [he₁, extendSqHomeo_mem_bdy_iff]
      have he₂'_bdy : ∀ p : ↥sqSet, (e₂' p : ℂ) ∈ polygonBoundary P₂ ↔ p.1 ∈ sqBdy := fun p ↦ by
        change (e₂ (extendSqHomeo (θ₂.trans eb₂.symm) p) : ℂ) ∈ polygonBoundary P₂ ↔ p.1 ∈ sqBdy
        rw [he₂, extendSqHomeo_mem_bdy_iff]
      have he₁'_right : ∀ (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1),
          (e₁' ⟨(1, y), mem_sqSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, hy⟩⟩ : ℂ) =
            ((1 - y) / 2) • u + ((1 + y) / 2) • v := by
        intro y hy
        let t := (y + 1) / 2
        have ht : t ∈ Icc (0 : ℝ) 1 :=
          ⟨by dsimp only [t]; linarith [hy.1], by dsimp only [t]; linarith [hy.2]⟩
        have ht4 : t ∈ Icc (0 : ℝ) 4 := ⟨ht.1, by linarith [ht.2]⟩
        have hpt : sqArc4 t = (1, y) := sqArc4_right hy
        let pb : ↥sqBdy :=
          ⟨(1, y), mem_sqBdy_iff.mpr ⟨mem_sqSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, hy⟩, by
          rw [sqNorm_eq_max, abs_of_pos zero_lt_one, max_eq_left (abs_le.mpr hy)]⟩⟩
        have hstep1 : (e₁' ⟨pb.1, (mem_sqBdy_iff.mp pb.2).1⟩ : ℂ) = (θ₁ pb : ℂ) := by
          change (e₁ (extendSqHomeo (θ₁.trans eb₁.symm) ⟨pb.1, (mem_sqBdy_iff.mp pb.2).1⟩) : ℂ) = _
          have hex : extendSqHomeo (θ₁.trans eb₁.symm) ⟨pb.1, (mem_sqBdy_iff.mp pb.2).1⟩ =
              ⟨(eb₁.symm (θ₁ pb)).1, (mem_sqBdy_iff.mp (eb₁.symm (θ₁ pb)).2).1⟩ :=
            Subtype.ext (extendSqHomeo_apply_bdy (θ₁.trans eb₁.symm) pb)
          rw [hex]
          exact congrArg Subtype.val (e₁.apply_symm_apply
            ⟨(θ₁ pb).1, polygonBoundary_subset_polygonRegion P₁ (θ₁ pb).2⟩)
        have hpb_eq : pb = ⟨sqArc4 t, sqArc4_mem_sqBdy ht4⟩ := Subtype.ext hpt.symm
        change (e₁' ⟨pb.1, (mem_sqBdy_iff.mp pb.2).1⟩ : ℂ) = _
        rw [hstep1, hpb_eq, hθ₁ t ht4]
        have hg1_val : g₁ t = t := by dsimp only [g₁]; simp only [ht.2, ↓reduceIte]
        rw [hg1_val]
        refine (hseg_arc₁ t ht).trans ?_
        dsimp only [t]; congr 1 <;> [congr 1; congr 1] <;> ring
      have he₂'_left : ∀ (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1),
          (e₂' ⟨(-1, y), mem_sqSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, hy⟩⟩ : ℂ) =
            ((1 - y) / 2) • u + ((1 + y) / 2) • v := by
        intro y hy
        let t := (5 - y) / 2
        have ht : t ∈ Icc (2 : ℝ) 3 :=
          ⟨by dsimp only [t]; linarith [hy.2], by dsimp only [t]; linarith [hy.1]⟩
        have ht4 : t ∈ Icc (0 : ℝ) 4 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hpt : sqArc4 t = (-1, y) := sqArc4_left hy
        let pb : ↥sqBdy :=
          ⟨(-1, y), mem_sqBdy_iff.mpr ⟨mem_sqSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, hy⟩, by
          rw [sqNorm_eq_max, abs_neg, abs_of_pos zero_lt_one, max_eq_left (abs_le.mpr hy)]⟩⟩
        have hstep1 : (e₂' ⟨pb.1, (mem_sqBdy_iff.mp pb.2).1⟩ : ℂ) = (θ₂ pb : ℂ) := by
          change (e₂ (extendSqHomeo (θ₂.trans eb₂.symm) ⟨pb.1, (mem_sqBdy_iff.mp pb.2).1⟩) : ℂ) = _
          have hex : extendSqHomeo (θ₂.trans eb₂.symm) ⟨pb.1, (mem_sqBdy_iff.mp pb.2).1⟩ =
              ⟨(eb₂.symm (θ₂ pb)).1, (mem_sqBdy_iff.mp (eb₂.symm (θ₂ pb)).2).1⟩ :=
            Subtype.ext (extendSqHomeo_apply_bdy (θ₂.trans eb₂.symm) pb)
          rw [hex]
          exact congrArg Subtype.val (e₂.apply_symm_apply
            ⟨(θ₂ pb).1, polygonBoundary_subset_polygonRegion P₂ (θ₂ pb).2⟩)
        have hpb_eq : pb = ⟨sqArc4 t, sqArc4_mem_sqBdy ht4⟩ := Subtype.ext hpt.symm
        change (e₂' ⟨pb.1, (mem_sqBdy_iff.mp pb.2).1⟩ : ℂ) = _
        rw [hstep1, hpb_eq, hθ₂ t ht4]
        have hg2_val : g₂ t = t - 2 := by
          dsimp only [g₂]
          by_cases h2 : t ≤ 2
          · have ht2 : t = 2 := le_antisymm h2 ht.1
            rw [ht2]; norm_num
          · simp only [h2, ht.2, ↓reduceIte]
        rw [hg2_val]
        refine (hseg_arc₂ (t - 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans ?_
        dsimp only [t]; rw [add_comm]
        congr 1 <;> [congr 1; congr 1] <;> ring
      -- Glue `e₁'` on `[-1, 0] × [-1, 1]` and `e₂'` on `[0, 1] × [-1, 1]` along `x = 0`.
      have hsub1 : polygonRegion P₁ ⊆ polygonRegion Q := hun ▸ subset_union_left
      have hsub2 : polygonRegion P₂ ⊆ polygonRegion Q := hun ▸ subset_union_right
      let G : ↥sqSet → ↥(polygonRegion Q) := fun p ↦
        if hle : p.1.1 ≤ 0 then
          let p1 := mem_sqSet_iff.mp p.2
          ⟨(e₁' ⟨(2 * p.1.1 +
            1, p.1.2), mem_sqSet_iff.mpr ⟨⟨by linarith [p1.1.1], by linarith⟩, p1.2⟩⟩).1,
            hsub1 (e₁' _).2⟩
        else
          let p1 := mem_sqSet_iff.mp p.2
          ⟨(e₂' ⟨(2 * p.1.1 -
            1, p.1.2), mem_sqSet_iff.mpr ⟨⟨by linarith, by linarith [p1.1.2]⟩, p1.2⟩⟩).1,
            hsub2 (e₂' _).2⟩
      have hG_le : ∀ {p : ↥sqSet} (hle : p.1.1 ≤ 0),
          (G p).1 = (e₁' ⟨(2 * p.1.1 + 1, p.1.2),
            mem_sqSet_iff.mpr ⟨⟨by linarith [(mem_sqSet_iff.mp p.2).1.1], by linarith⟩,
              (mem_sqSet_iff.mp p.2).2⟩⟩).1 := fun {p} hle ↦ by
        dsimp only [G]; split_ifs; rfl
      have hG_gt : ∀ {p : ↥sqSet} (hgt : ¬ p.1.1 ≤ 0),
          (G p).1 = (e₂' ⟨(2 * p.1.1 - 1, p.1.2),
            mem_sqSet_iff.mpr ⟨⟨by linarith, by linarith [(mem_sqSet_iff.mp p.2).1.2]⟩,
              (mem_sqSet_iff.mp p.2).2⟩⟩).1 := fun {p} hgt ↦ by
        dsimp only [G]; split_ifs; rfl
      have hG_agree : ∀ (p : ↥sqSet) (hp0 : p.1.1 = 0),
          (e₁' ⟨(2 * p.1.1 +
            1, p.1.2), mem_sqSet_iff.mpr ⟨⟨by linarith [(mem_sqSet_iff.mp p.2).1.1],
              by linarith [hp0]⟩, (mem_sqSet_iff.mp p.2).2⟩⟩ : ℂ) =
          (e₂' ⟨(2 * p.1.1 -
            1, p.1.2), mem_sqSet_iff.mpr ⟨⟨by linarith [hp0],
              by linarith [(mem_sqSet_iff.mp p.2).1.2]⟩, (mem_sqSet_iff.mp p.2).2⟩⟩ : ℂ) := by
        intro p hp0
        have hp2 := mem_sqSet_iff.mp p.2
        have h1 : (⟨(2 * p.1.1 +
          1, p.1.2), mem_sqSet_iff.mpr ⟨⟨by linarith [hp2.1.1], by linarith [hp0]⟩,
            hp2.2⟩⟩ : ↥sqSet) =
            ⟨(1, p.1.2), mem_sqSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, hp2.2⟩⟩ :=
          Subtype.ext (Prod.ext (by linarith) rfl)
        have h2 : (⟨(2 * p.1.1 -
          1, p.1.2), mem_sqSet_iff.mpr ⟨⟨by linarith [hp0], by linarith [hp2.1.2]⟩,
            hp2.2⟩⟩ : ↥sqSet) =
            ⟨(-1, p.1.2), mem_sqSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, hp2.2⟩⟩ :=
          Subtype.ext (Prod.ext (by linarith) rfl)
        rw [h1, h2, he₁'_right p.1.2 hp2.2, he₂'_left p.1.2 hp2.2]
      have hG_cont : Continuous G := by
        let G₁ : ↥sqSet → ℂ := fun p ↦
          (e₁' ⟨((projIcc (-1 : ℝ) 1 (by norm_num) (2 * p.1.1 + 1) : ℝ), p.1.2),
            mem_sqSet_iff.mpr ⟨(projIcc (-1 : ℝ) 1 (by norm_num) (2 * p.1.1 + 1)).2,
              (mem_sqSet_iff.mp p.2).2⟩⟩).1
        let G₂ : ↥sqSet → ℂ := fun p ↦
          (e₂' ⟨((projIcc (-1 : ℝ) 1 (by norm_num) (2 * p.1.1 - 1) : ℝ), p.1.2),
            mem_sqSet_iff.mpr ⟨(projIcc (-1 : ℝ) 1 (by norm_num) (2 * p.1.1 - 1)).2,
              (mem_sqSet_iff.mp p.2).2⟩⟩).1
        have hlin1 : Continuous (fun p : ↥sqSet ↦ 2 * p.1.1 + 1) :=
          (continuous_const.mul (continuous_fst.comp continuous_subtype_val)).add continuous_const
        have hlin2 : Continuous (fun p : ↥sqSet ↦ 2 * p.1.1 - 1) :=
          (continuous_const.mul (continuous_fst.comp continuous_subtype_val)).sub continuous_const
        have hG₁_c : Continuous G₁ := continuous_subtype_val.comp (e₁'.continuous.comp
          (Continuous.subtype_mk ((continuous_subtype_val.comp
            (continuous_projIcc.comp hlin1)).prodMk
            (continuous_snd.comp continuous_subtype_val)) _))
        have hG₂_c : Continuous G₂ := continuous_subtype_val.comp (e₂'.continuous.comp
          (Continuous.subtype_mk ((continuous_subtype_val.comp
            (continuous_projIcc.comp hlin2)).prodMk
            (continuous_snd.comp continuous_subtype_val)) _))
        have hG_eq : (fun p : ↥sqSet ↦ (G p).1) = fun p ↦ if p.1.1 ≤ 0 then G₁ p else G₂ p := by
          funext p
          have hp2 := mem_sqSet_iff.mp p.2
          by_cases hle : p.1.1 ≤ 0
          · rw [hG_le hle, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
            dsimp only [G₁]
            congr 2; apply Subtype.ext
            change (2 * p.1.1 + 1, p.1.2) =
              ((projIcc (-1 : ℝ) 1 (by norm_num) (2 * p.1.1 + 1) : ℝ), p.1.2)
            exact Prod.ext (congrArg Subtype.val (projIcc_of_mem (by norm_num)
              ⟨by linarith [hp2.1.1], by linarith⟩)).symm rfl
          · rw [hG_gt hle, ite_eq_right_iff.mpr fun h ↦ absurd h hle]
            dsimp only [G₂]
            congr 2; apply Subtype.ext
            change (2 * p.1.1 - 1, p.1.2) =
              ((projIcc (-1 : ℝ) 1 (by norm_num) (2 * p.1.1 - 1) : ℝ), p.1.2)
            exact Prod.ext (congrArg Subtype.val (projIcc_of_mem (by norm_num)
              ⟨by linarith, by linarith [hp2.1.2]⟩)).symm rfl
        have hval_c : Continuous (fun p : ↥sqSet ↦ (G p).1) := by
          rw [hG_eq]
          exact Continuous.if_le hG₁_c hG₂_c (continuous_fst.comp continuous_subtype_val)
            continuous_const (fun p hp0 ↦ by
              dsimp only [G₁, G₂]
              have hp2 := mem_sqSet_iff.mp p.2
              have h1 : (projIcc (-1 : ℝ) 1 (by norm_num) (2 * p.1.1 + 1) : ℝ) = 2 * p.1.1 + 1 :=
                congrArg Subtype.val (projIcc_of_mem (by norm_num) ⟨by linarith [hp2.1.1],
                  by linarith⟩)
              have h2 : (projIcc (-1 : ℝ) 1 (by norm_num) (2 * p.1.1 - 1) : ℝ) = 2 * p.1.1 - 1 :=
                congrArg Subtype.val (projIcc_of_mem (by norm_num) ⟨by linarith,
                  by linarith [hp2.1.2]⟩)
              have hs1 : (⟨((projIcc (-1 : ℝ) 1 (by norm_num) (2 * p.1.1 + 1) : ℝ), p.1.2),
                  mem_sqSet_iff.mpr ⟨(projIcc (-1 : ℝ) 1 (by norm_num) (2 * p.1.1 +
                    1)).2, hp2.2⟩⟩ : ↥sqSet) =
                  ⟨(2 * p.1.1 + 1, p.1.2), mem_sqSet_iff.mpr ⟨⟨by linarith [hp2.1.1], by linarith⟩,
                    hp2.2⟩⟩ :=
                Subtype.ext (Prod.ext h1 rfl)
              have hs2 : (⟨((projIcc (-1 : ℝ) 1 (by norm_num) (2 * p.1.1 - 1) : ℝ), p.1.2),
                  mem_sqSet_iff.mpr ⟨(projIcc (-1 : ℝ) 1 (by norm_num) (2 * p.1.1 -
                    1)).2, hp2.2⟩⟩ : ↥sqSet) =
                  ⟨(2 * p.1.1 - 1, p.1.2), mem_sqSet_iff.mpr ⟨⟨by linarith, by linarith [hp2.1.2]⟩,
                    hp2.2⟩⟩ :=
                Subtype.ext (Prod.ext h2 rfl)
              rw [hs1, hs2]; exact hG_agree p hp0)
        exact hval_c.subtype_mk _
      have hG_bij : Function.Bijective G := by
        constructor
        · intro p₁ p₂ h
          have hval : (G p₁).1 = (G p₂).1 := congrArg Subtype.val h
          by_cases h1 : p₁.1.1 ≤ 0 <;> by_cases h2 : p₂.1.1 ≤ 0
          · rw [hG_le h1, hG_le h2] at hval
            have heq := congrArg Subtype.val (e₁'.injective (Subtype.ext hval))
            exact Subtype.ext (Prod.ext (by linarith [congrArg Prod.fst heq])
              (by simpa using congrArg Prod.snd heq))
          · rw [hG_le h1, hG_gt h2] at hval
            let q₂ : ↥sqSet := ⟨(2 * p₂.1.1 - 1, p₂.1.2),
              mem_sqSet_iff.mpr ⟨⟨by linarith, by linarith [(mem_sqSet_iff.mp p₂.2).1.2]⟩,
                (mem_sqSet_iff.mp p₂.2).2⟩⟩
            have hmemD : (e₂' q₂ : ℂ) ∈ segment ℝ u v := by
              rw [← hin]; exact ⟨hval ▸ (e₁' _).2, (e₂' q₂).2⟩
            obtain ⟨a, b, ha, hb, hab, hseg_eq⟩ := hmemD
            let y := 2 * b - 1
            have hy : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
            have hy_eq : (e₂' ⟨(-1, y), mem_sqSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, hy⟩⟩ : ℂ) =
                (e₂' q₂ : ℂ) := by
              rw [he₂'_left y hy, ← hseg_eq]; dsimp only [y]
              congr 1 <;> [congr 1; congr 1] <;> linarith
            have heq := congrArg Subtype.val (e₂'.injective (Subtype.ext hy_eq))
            have hfst : (-1 : ℝ) = 2 * p₂.1.1 - 1 := congrArg Prod.fst heq
            linarith
          · rw [hG_gt h1, hG_le h2] at hval
            let q₁ : ↥sqSet := ⟨(2 * p₁.1.1 - 1, p₁.1.2),
              mem_sqSet_iff.mpr ⟨⟨by linarith, by linarith [(mem_sqSet_iff.mp p₁.2).1.2]⟩,
                (mem_sqSet_iff.mp p₁.2).2⟩⟩
            have hmemD : (e₂' q₁ : ℂ) ∈ segment ℝ u v := by
              rw [← hin]; exact ⟨hval.symm ▸ (e₁' _).2, (e₂' q₁).2⟩
            obtain ⟨a, b, ha, hb, hab, hseg_eq⟩ := hmemD
            let y := 2 * b - 1
            have hy : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
            have hy_eq : (e₂' ⟨(-1, y), mem_sqSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, hy⟩⟩ : ℂ) =
                (e₂' q₁ : ℂ) := by
              rw [he₂'_left y hy, ← hseg_eq]; dsimp only [y]
              congr 1 <;> [congr 1; congr 1] <;> linarith
            have heq := congrArg Subtype.val (e₂'.injective (Subtype.ext hy_eq))
            have hfst : (-1 : ℝ) = 2 * p₁.1.1 - 1 := congrArg Prod.fst heq
            linarith
          · rw [hG_gt h1, hG_gt h2] at hval
            have heq := congrArg Subtype.val (e₂'.injective (Subtype.ext hval))
            exact Subtype.ext (Prod.ext (by linarith [congrArg Prod.fst heq])
              (by simpa using congrArg Prod.snd heq))
        · intro ⟨w, hw⟩
          rw [← hun] at hw
          rcases hw with hw1 | hw2
          · let q := e₁'.symm ⟨w, hw1⟩
            have hq2 := mem_sqSet_iff.mp q.2
            let p : ↥sqSet := ⟨((q.1.1 - 1) / 2, q.1.2),
              mem_sqSet_iff.mpr ⟨⟨by linarith [hq2.1.1], by linarith [hq2.1.2]⟩, hq2.2⟩⟩
            refine ⟨p, Subtype.ext ?_⟩
            have hp_le : p.1.1 ≤ 0 := by dsimp only [p]; linarith [hq2.1.2]
            rw [hG_le hp_le]
            have hq : (⟨(2 * p.1.1 + 1, p.1.2),
                mem_sqSet_iff.mpr ⟨⟨by linarith [(mem_sqSet_iff.mp p.2).1.1], by linarith⟩,
                  (mem_sqSet_iff.mp p.2).2⟩⟩ : ↥sqSet) = q :=
              Subtype.ext (Prod.ext (by dsimp only [p]; ring) rfl)
            rw [hq]; exact congrArg Subtype.val (e₁'.apply_symm_apply ⟨w, hw1⟩)
          · by_cases hw1 : w ∈ polygonRegion P₁
            · let q := e₁'.symm ⟨w, hw1⟩
              have hq2 := mem_sqSet_iff.mp q.2
              let p : ↥sqSet := ⟨((q.1.1 - 1) / 2, q.1.2),
                mem_sqSet_iff.mpr ⟨⟨by linarith [hq2.1.1], by linarith [hq2.1.2]⟩, hq2.2⟩⟩
              refine ⟨p, Subtype.ext ?_⟩
              have hp_le : p.1.1 ≤ 0 := by dsimp only [p]; linarith [hq2.1.2]
              rw [hG_le hp_le]
              have hq : (⟨(2 * p.1.1 + 1, p.1.2),
                  mem_sqSet_iff.mpr ⟨⟨by linarith [(mem_sqSet_iff.mp p.2).1.1], by linarith⟩,
                    (mem_sqSet_iff.mp p.2).2⟩⟩ : ↥sqSet) = q :=
                Subtype.ext (Prod.ext (by dsimp only [p]; ring) rfl)
              rw [hq]; exact congrArg Subtype.val (e₁'.apply_symm_apply ⟨w, hw1⟩)
            · let q := e₂'.symm ⟨w, hw2⟩
              have hq2 := mem_sqSet_iff.mp q.2
              have hq_gt : -1 < q.1.1 := lt_of_le_of_ne hq2.1.1 fun hneg ↦ by
                have hmemD : w ∈ segment ℝ u v := by
                  have h1 : q = ⟨(-1, q.1.2), mem_sqSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩,
                    hq2.2⟩⟩ :=
                    Subtype.ext (Prod.ext hneg.symm rfl)
                  have hw_eq : w =
                    (e₂' ⟨(-1, q.1.2), mem_sqSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩,
                      hq2.2⟩⟩ : ℂ) := by
                    have := (congrArg Subtype.val (e₂'.apply_symm_apply ⟨w, hw2⟩)).symm
                    rwa [show e₂'.symm ⟨w, hw2⟩ = q from rfl, h1] at this
                  rw [hw_eq, he₂'_left q.1.2 hq2.2]
                  exact ⟨(1 - q.1.2) / 2, (1 + q.1.2) / 2, by linarith [hq2.2.2],
                    by linarith [hq2.2.1], by ring, rfl⟩
                exact hw1 (hin ▸ hmemD).1
              let p : ↥sqSet := ⟨((q.1.1 + 1) / 2, q.1.2),
                mem_sqSet_iff.mpr ⟨⟨by linarith [hq2.1.1], by linarith [hq2.1.2]⟩, hq2.2⟩⟩
              refine ⟨p, Subtype.ext ?_⟩
              have hp_gt : ¬ p.1.1 ≤ 0 := by dsimp only [p]; linarith
              rw [hG_gt hp_gt]
              have hq : (⟨(2 * p.1.1 - 1, p.1.2),
                  mem_sqSet_iff.mpr ⟨⟨by linarith, by linarith [(mem_sqSet_iff.mp p.2).1.2]⟩,
                    (mem_sqSet_iff.mp p.2).2⟩⟩ : ↥sqSet) = q :=
                Subtype.ext (Prod.ext (by dsimp only [p]; ring) rfl)
              rw [hq]; exact congrArg Subtype.val (e₂'.apply_symm_apply ⟨w, hw2⟩)
      have : CompactSpace ↥sqSet := isCompact_iff_compactSpace.mp isCompact_sqSet
      let e : ↥sqSet ≃ₜ ↥(polygonRegion Q) :=
        Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hG_bij) hG_cont
      have hbdy_split : ∀ z : ℂ, z ∈ polygonBoundary Q ↔
          (z ∈ polygonBoundary P₁ ∧ z ∉ openSegment ℝ u v) ∨
          (z ∈ polygonBoundary P₂ ∧ z ∉ openSegment ℝ u v) := fun z ↦ by
        have hnot_open : ∀ x ∈ polygonBoundary Q, x ∉ openSegment ℝ u v := fun x hx ho ↦
          ((polygonInterior_eq_sdiff Q ▸ hdiag ho).2) hx
        constructor
        · intro hz
          have hz_reg : z ∈ polygonRegion Q := polygonBoundary_subset_polygonRegion Q hz
          have hz_not_int : z ∉ interior (polygonRegion Q) := by
            rw [interior_polygonRegion]
            intro hint
            exact ((polygonInterior_eq_sdiff Q ▸ hint).2) hz
          rw [← hun] at hz_reg
          rcases hz_reg with hz1 | hz2
          · left
            refine ⟨?_, hnot_open z hz⟩
            rw [← frontier_polygonRegion]
            refine ⟨(isClosed_polygonRegion P₁).closure_eq.symm ▸ hz1, fun hint ↦ hz_not_int ?_⟩
            exact interior_mono (hun ▸ subset_union_left) hint
          · right
            refine ⟨?_, hnot_open z hz⟩
            rw [← frontier_polygonRegion]
            refine ⟨(isClosed_polygonRegion P₂).closure_eq.symm ▸ hz2, fun hint ↦ hz_not_int ?_⟩
            exact interior_mono (hun ▸ subset_union_right) hint
        · rintro (⟨hz1, hno⟩ | ⟨hz2, hno⟩)
          · by_cases hseg : z ∈ segment ℝ u v
            · rcases eq_or_ne z u with rfl | hzu
              · exact vertex_mem_polygonBoundary Q i
              · rcases eq_or_ne z v with rfl | hzv
                · exact vertex_mem_polygonBoundary Q j
                · exfalso; apply hno
                  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
                  refine ⟨a, b, lt_of_le_of_ne ha (fun ha0 ↦ hzv ?_),
                    lt_of_le_of_ne hb (fun hb0 ↦ hzu ?_), hab, rfl⟩
                  · rw [← ha0, zero_smul, zero_add, show b = 1 by linarith, one_smul]
                  · rw [← hb0, zero_smul, add_zero, show a = 1 by linarith, one_smul]
            · have hz_not2 : z ∉ polygonRegion P₂ := fun h2 ↦
                hseg (hin ▸ ⟨polygonBoundary_subset_polygonRegion P₁ hz1, h2⟩)
              rw [← frontier_polygonRegion]
              refine ⟨(isClosed_polygonRegion Q).closure_eq.symm ▸
                (hun ▸ Or.inl (polygonBoundary_subset_polygonRegion P₁ hz1)), fun hint ↦ ?_⟩
              have hint1 : z ∈ interior (polygonRegion P₁) := by
                have hopen : IsOpen (interior (polygonRegion Q) ∩ (polygonRegion P₂)ᶜ) :=
                  isOpen_interior.inter (isClosed_polygonRegion P₂).isOpen_compl
                have hsub : interior (polygonRegion Q) ∩ (polygonRegion P₂)ᶜ ⊆ polygonRegion P₁ :=
                  by
                  intro x ⟨hx, hx2⟩
                  rcases (hun ▸ interior_subset hx) with h1 | h2
                  · exact h1
                  · exact absurd h2 hx2
                exact interior_maximal hsub hopen ⟨hint, hz_not2⟩
              exact ((frontier_polygonRegion P₁ ▸ hz1).2) hint1
          · by_cases hseg : z ∈ segment ℝ u v
            · rcases eq_or_ne z u with rfl | hzu
              · exact vertex_mem_polygonBoundary Q i
              · rcases eq_or_ne z v with rfl | hzv
                · exact vertex_mem_polygonBoundary Q j
                · exfalso; apply hno
                  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
                  refine ⟨a, b, lt_of_le_of_ne ha (fun ha0 ↦ hzv ?_),
                    lt_of_le_of_ne hb (fun hb0 ↦ hzu ?_), hab, rfl⟩
                  · rw [← ha0, zero_smul, zero_add, show b = 1 by linarith, one_smul]
                  · rw [← hb0, zero_smul, add_zero, show a = 1 by linarith, one_smul]
            · have hz_not1 : z ∉ polygonRegion P₁ := fun h1 ↦
                hseg (hin ▸ ⟨h1, polygonBoundary_subset_polygonRegion P₂ hz2⟩)
              rw [← frontier_polygonRegion]
              refine ⟨(isClosed_polygonRegion Q).closure_eq.symm ▸
                (hun ▸ Or.inr (polygonBoundary_subset_polygonRegion P₂ hz2)), fun hint ↦ ?_⟩
              have hint2 : z ∈ interior (polygonRegion P₂) := by
                have hopen : IsOpen (interior (polygonRegion Q) ∩ (polygonRegion P₁)ᶜ) :=
                  isOpen_interior.inter (isClosed_polygonRegion P₁).isOpen_compl
                have hsub : interior (polygonRegion Q) ∩ (polygonRegion P₁)ᶜ ⊆ polygonRegion P₂ :=
                  by
                  intro x ⟨hx, hx1⟩
                  rcases (hun ▸ interior_subset hx) with h1 | h2
                  · exact absurd h1 hx1
                  · exact h2
                exact interior_maximal hsub hopen ⟨hint, hz_not1⟩
              exact ((frontier_polygonRegion P₂ ▸ hz2).2) hint2
      refine ⟨e, fun p ↦ ?_⟩
      change (G p).1 ∈ polygonBoundary Q ↔ p.1 ∈ sqBdy
      have hp2 := mem_sqSet_iff.mp p.2
      rw [hbdy_split]
      by_cases hp : p.1.1 ≤ 0
      · rw [hG_le hp]
        let q : ↥sqSet :=
          ⟨(2 * p.1.1 + 1, p.1.2), mem_sqSet_iff.mpr ⟨⟨by linarith [hp2.1.1], by linarith⟩, hp2.2⟩⟩
        have hopen_iff : (e₁' q : ℂ) ∈ openSegment ℝ u v ↔ p.1.1 = 0 ∧ |p.1.2| < 1 := by
          constructor
          · rintro ⟨a, b, ha, hb, hab, heq⟩
            let y := 2 * b - 1
            have hy : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
            have hy_eq : (e₁' ⟨(1, y), mem_sqSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, hy⟩⟩ : ℂ) =
                (e₁' q : ℂ) := by
              rw [he₁'_right y hy, ← heq]; dsimp only [y]
              congr 1 <;> [congr 1; congr 1] <;> linarith
            have hq_eq := congrArg Subtype.val (e₁'.injective (Subtype.ext hy_eq))
            have h1 := congrArg Prod.fst hq_eq
            have h2 := congrArg Prod.snd hq_eq
            exact ⟨by dsimp only [q] at h1; linarith,
              abs_lt.mpr ⟨by dsimp only [q, y] at h2 ⊢; linarith,
                by dsimp only [q, y] at h2 ⊢; linarith⟩⟩
          · rintro ⟨hp0, hy_lt⟩
            have hq_eq : q = ⟨(1, p.1.2), mem_sqSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, hp2.2⟩⟩ :=
              Subtype.ext (Prod.ext (by dsimp only [q]; linarith) rfl)
            rw [hq_eq, he₁'_right p.1.2 hp2.2]
            obtain ⟨hyl, hyu⟩ := abs_lt.mp hy_lt
            exact ⟨(1 - p.1.2) / 2, (1 + p.1.2) / 2, by linarith, by linarith, by ring, rfl⟩
        have h1_not2 : ∀ (h : (e₁' q : ℂ) ∈ polygonBoundary P₂ ∧ (e₁' q : ℂ) ∉ openSegment ℝ u v),
            (e₁' q : ℂ) ∈ polygonBoundary P₁ := fun h ↦
          hbd1 (hin ▸ ⟨(e₁' q).2, polygonBoundary_subset_polygonRegion P₂ h.1⟩)
        constructor
        · rintro (⟨hb1, hno⟩ | h2)
          · have hqnorm : max |2 * p.1.1 + 1| |p.1.2| = 1 :=
              sqNorm_eq_max q.1 ▸ (mem_sqBdy_iff.mp ((he₁'_bdy q).mp hb1)).2
            refine mem_sqBdy_iff.mpr ⟨p.2, ?_⟩; rw [sqNorm_eq_max]
            rcases max_choice |2 * p.1.1 + 1| |p.1.2| with hm | hm <;> rw [hm] at hqnorm
            · rcases abs_eq zero_le_one |>.mp hqnorm with hv | hv
              · have hp0 : p.1.1 = 0 := by linarith
                have hy1 : |p.1.2| = 1 := by
                  by_contra hne
                  exact hno (hopen_iff.mpr ⟨hp0, lt_of_le_of_ne (abs_le.mpr hp2.2) hne⟩)
                rw [hp0, abs_zero, hy1, max_eq_right zero_le_one]
              · have hpneg : p.1.1 = -1 := by linarith
                rw [hpneg, abs_neg, abs_one, max_eq_left (abs_le.mpr hp2.2)]
            · rw [hqnorm, max_eq_right (abs_le.mpr hp2.1)]
          · have hqnorm : max |2 * p.1.1 + 1| |p.1.2| = 1 :=
              sqNorm_eq_max q.1 ▸ (mem_sqBdy_iff.mp ((he₁'_bdy q).mp (h1_not2 h2))).2
            refine mem_sqBdy_iff.mpr ⟨p.2, ?_⟩; rw [sqNorm_eq_max]
            rcases max_choice |2 * p.1.1 + 1| |p.1.2| with hm | hm <;> rw [hm] at hqnorm
            · rcases abs_eq zero_le_one |>.mp hqnorm with hv | hv
              · have hp0 : p.1.1 = 0 := by linarith
                have hy1 : |p.1.2| = 1 := by
                  by_contra hne
                  exact h2.2 (hopen_iff.mpr ⟨hp0, lt_of_le_of_ne (abs_le.mpr hp2.2) hne⟩)
                rw [hp0, abs_zero, hy1, max_eq_right zero_le_one]
              · have hpneg : p.1.1 = -1 := by linarith
                rw [hpneg, abs_neg, abs_one, max_eq_left (abs_le.mpr hp2.2)]
            · rw [hqnorm, max_eq_right (abs_le.mpr hp2.1)]
        · intro hpb
          left
          have hpnorm : max |p.1.1| |p.1.2| = 1 := sqNorm_eq_max p.1 ▸ (mem_sqBdy_iff.mp hpb).2
          refine ⟨(he₁'_bdy q).mpr (mem_sqBdy_iff.mpr ⟨q.2, ?_⟩), fun ho ↦ ?_⟩
          · rw [sqNorm_eq_max]; dsimp only [q]
            rcases max_choice |p.1.1| |p.1.2| with hm | hm <;> rw [hm] at hpnorm
            · have hpneg : p.1.1 = -1 := by
                rcases abs_eq zero_le_one |>.mp hpnorm with hv | hv <;> linarith
              rw [hpneg]; norm_num; exact abs_le.mpr hp2.2
            · rw [hpnorm, max_eq_right (abs_le.mpr ⟨by linarith [hp2.1.1], by linarith⟩)]
          · obtain ⟨hp0, hylt⟩ := hopen_iff.mp ho
            rw [hp0, abs_zero, max_eq_right (abs_nonneg _)] at hpnorm; linarith
      · rw [hG_gt hp]
        let q : ↥sqSet :=
          ⟨(2 * p.1.1 - 1, p.1.2), mem_sqSet_iff.mpr ⟨⟨by linarith, by linarith [hp2.1.2]⟩, hp2.2⟩⟩
        have hnot_open : (e₂' q : ℂ) ∉ openSegment ℝ u v := by
          rintro ⟨a, b, ha, hb, hab, heq⟩
          let y := 2 * b - 1
          have hy : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have hy_eq : (e₂' ⟨(-1, y), mem_sqSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, hy⟩⟩ : ℂ) =
              (e₂' q : ℂ) := by
            rw [he₂'_left y hy, ← heq]; dsimp only [y]
            congr 1 <;> [congr 1; congr 1] <;> linarith
          have hq_eq := congrArg Subtype.val (e₂'.injective (Subtype.ext hy_eq))
          have h1 := congrArg Prod.fst hq_eq
          dsimp only [q] at h1; linarith
        have h2_not1 : ∀ (h : (e₂' q : ℂ) ∈ polygonBoundary P₁ ∧ (e₂' q : ℂ) ∉ openSegment ℝ u v),
            (e₂' q : ℂ) ∈ polygonBoundary P₂ := fun h ↦
          hbd2 (hin ▸ ⟨polygonBoundary_subset_polygonRegion P₁ h.1, (e₂' q).2⟩)
        constructor
        · rintro (h1 | ⟨hb2, _⟩)
          · have hqnorm : max |2 * p.1.1 - 1| |p.1.2| = 1 :=
              sqNorm_eq_max q.1 ▸ (mem_sqBdy_iff.mp ((he₂'_bdy q).mp (h2_not1 h1))).2
            refine mem_sqBdy_iff.mpr ⟨p.2, ?_⟩; rw [sqNorm_eq_max]
            rcases max_choice |2 * p.1.1 - 1| |p.1.2| with hm | hm <;> rw [hm] at hqnorm
            · rcases abs_eq zero_le_one |>.mp hqnorm with hv | hv
              · have hp1 : p.1.1 = 1 := by linarith
                rw [hp1, abs_one, max_eq_left (abs_le.mpr hp2.2)]
              · linarith
            · rw [hqnorm, max_eq_right (abs_le.mpr hp2.1)]
          · have hqnorm : max |2 * p.1.1 - 1| |p.1.2| = 1 :=
              sqNorm_eq_max q.1 ▸ (mem_sqBdy_iff.mp ((he₂'_bdy q).mp hb2)).2
            refine mem_sqBdy_iff.mpr ⟨p.2, ?_⟩; rw [sqNorm_eq_max]
            rcases max_choice |2 * p.1.1 - 1| |p.1.2| with hm | hm <;> rw [hm] at hqnorm
            · rcases abs_eq zero_le_one |>.mp hqnorm with hv | hv
              · have hp1 : p.1.1 = 1 := by linarith
                rw [hp1, abs_one, max_eq_left (abs_le.mpr hp2.2)]
              · linarith
            · rw [hqnorm, max_eq_right (abs_le.mpr hp2.1)]
        · intro hpb
          right
          have hpnorm : max |p.1.1| |p.1.2| = 1 := sqNorm_eq_max p.1 ▸ (mem_sqBdy_iff.mp hpb).2
          refine ⟨(he₂'_bdy q).mpr (mem_sqBdy_iff.mpr ⟨q.2, ?_⟩), hnot_open⟩
          rw [sqNorm_eq_max]; dsimp only [q]
          rcases max_choice |p.1.1| |p.1.2| with hm | hm <;> rw [hm] at hpnorm
          · have hp1 : p.1.1 = 1 := by
              rcases abs_eq zero_le_one |>.mp hpnorm with hv | hv <;> linarith
            rw [hp1]; norm_num; exact abs_le.mpr hp2.2
          · rw [hpnorm, max_eq_right (abs_le.mpr ⟨by linarith, by linarith [hp2.1.2]⟩)]

/-! ### Part 3: Four-Point Alternating-Chord Crossing Theorem for Simple Polygons -/

/-- **Four-Point Crossing Theorem in Simple Polygons**: given any continuous `L`-periodic boundary
parameterization `φ` of `polygonBoundary P` (`InjOn φ (Ico 0 L)`, `φ '' Ico 0 L = polygonBoundary
P`)
and `0 ≤ t₁ < t₂ < t₃ < t₄ < L`, any two continuous paths `α : Path (φ t₁) (φ t₃)` and
`β : Path (φ t₂) (φ t₄)` inside `polygonRegion P` must intersect. -/
theorem polygonRegion_four_point_crossing_of_arc {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    {L : ℝ} (hL : 0 < L) {φ : ℝ → ℂ} (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L)
    (hφ_inj : InjOn φ (Ico 0 L)) (hφ_img : φ '' Ico 0 L = polygonBoundary P)
    {t₁ t₂ t₃ t₄ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h34 : t₃ < t₄)
    (ht₄ : t₄ < L)
    {α : Path (φ t₁) (φ t₃)} {β : Path (φ t₂) (φ t₄)}
    (hα : range α ⊆ polygonRegion P) (hβ : range β ⊆ polygonRegion P) :
    ∃ u v : I, α u = β v := by
  obtain ⟨e, he⟩ := exists_homeo_sqSet_polygonRegion P
  let g : ℝ → ℝ := fun s ↦
    if s ≤ 1 then t₁ + s * (t₂ - t₁)
    else if s ≤ 2 then t₂ + (s - 1) * (t₃ - t₂)
    else if s ≤ 3 then t₃ + (s - 2) * (t₄ - t₃)
    else t₄ + (s - 3) * (t₁ + L - t₄)
  have hg_c : Continuous g := by
    have h3 : Continuous (fun s : ℝ ↦ if s ≤ 3 then t₃ + (s - 2) * (t₄ - t₃)
        else t₄ + (s - 3) * (t₁ + L - t₄)) :=
      Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        (fun s hs ↦ by subst hs; ring)
    have h2 : Continuous (fun s : ℝ ↦ if s ≤ 2 then t₂ + (s - 1) * (t₃ - t₂)
        else if s ≤ 3 then t₃ + (s - 2) * (t₄ - t₃) else t₄ + (s - 3) * (t₁ + L - t₄)) :=
      Continuous.if_le (by fun_prop) h3 continuous_id continuous_const
        (fun s hs ↦ by subst hs; norm_num)
    exact Continuous.if_le (by fun_prop) h2 continuous_id continuous_const
      (fun s hs ↦ by subst hs; norm_num)
  have hg_m : StrictMono g := by
    intro a b hab
    dsimp only [g]; split_ifs with a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 <;> nlinarith
  obtain ⟨θ, hθ⟩ := sqBdyHomeoOfPeriodic hL hφ_cont hφ_per hφ_inj hφ_img hg_c hg_m
    (by dsimp only [g]; norm_num)
  let eb := restrictSqHomeoBdy e he
  let e' : ↥sqSet ≃ₜ ↥(polygonRegion P) := (extendSqHomeo (θ.trans eb.symm)).trans e
  have he'_arc : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 4),
      (e' ⟨sqArc4 s, (mem_sqBdy_iff.mp (sqArc4_mem_sqBdy hs)).1⟩ : ℂ) = φ (g s) := by
    intro s hs
    let pb : ↥sqBdy := ⟨sqArc4 s, sqArc4_mem_sqBdy hs⟩
    change (e (extendSqHomeo (θ.trans eb.symm) ⟨pb.1, (mem_sqBdy_iff.mp pb.2).1⟩) : ℂ) = _
    have hex : extendSqHomeo (θ.trans eb.symm) ⟨pb.1, (mem_sqBdy_iff.mp pb.2).1⟩ =
        ⟨(eb.symm (θ pb)).1, (mem_sqBdy_iff.mp (eb.symm (θ pb)).2).1⟩ :=
      Subtype.ext (extendSqHomeo_apply_bdy (θ.trans eb.symm) pb)
    rw [hex]
    have h1 := congrArg Subtype.val (e.apply_symm_apply
      ⟨(θ pb).1, polygonBoundary_subset_polygonRegion P (θ pb).2⟩)
    exact h1.trans (hθ s hs)
  let γ : I → ℝ × ℝ := fun u ↦ (e'.symm ⟨α.symm u, hα (mem_range_self _)⟩).1
  let δ : I → ℝ × ℝ := fun v ↦ (e'.symm ⟨β.symm v, hβ (mem_range_self _)⟩).1
  have hγ_c : Continuous γ :=
    continuous_subtype_val.comp (e'.symm.continuous.comp (α.symm.continuous.subtype_mk _))
  have hδ_c : Continuous δ :=
    continuous_subtype_val.comp (e'.symm.continuous.comp (β.symm.continuous.subtype_mk _))
  have hγ_mem : ∀ u, γ u ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun u ↦
    mem_sqSet_iff.mp (e'.symm _).2
  have hδ_mem : ∀ v, δ v ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun v ↦
    mem_sqSet_iff.mp (e'.symm _).2
  have hγ₀ : (γ 0).1 = -1 := by
    have hval : (⟨α.symm 0, hα (mem_range_self _)⟩ : ↥(polygonRegion P)) =
        e' ⟨sqArc4 2, (mem_sqBdy_iff.mp (sqArc4_mem_sqBdy (by norm_num))).1⟩ := by
      apply Subtype.ext
      change α.symm 0 = (e' ⟨sqArc4 2, _⟩ : ℂ)
      rw [he'_arc 2 (by norm_num), α.symm.source]; dsimp only [g]; norm_num
    have heq := congrArg Subtype.val (e'.symm_apply_eq.mpr hval)
    change (e'.symm ⟨α.symm 0, _⟩).1.1 = -1
    rw [heq]; change (sqArc4 2).1 = -1; rw [sqArc4_two]
  have hγ₁ : (γ 1).1 = 1 := by
    have hval : (⟨α.symm 1, hα (mem_range_self _)⟩ : ↥(polygonRegion P)) =
        e' ⟨sqArc4 0, (mem_sqBdy_iff.mp (sqArc4_mem_sqBdy (by norm_num))).1⟩ := by
      apply Subtype.ext
      change α.symm 1 = (e' ⟨sqArc4 0, _⟩ : ℂ)
      rw [he'_arc 0 (by norm_num), α.symm.target]; dsimp only [g]; norm_num
    have heq := congrArg Subtype.val (e'.symm_apply_eq.mpr hval)
    change (e'.symm ⟨α.symm 1, _⟩).1.1 = 1
    rw [heq]; change (sqArc4 0).1 = 1; rw [sqArc4_zero]
  have hδ₀ : (δ 0).2 = -1 := by
    have hval : (⟨β.symm 0, hβ (mem_range_self _)⟩ : ↥(polygonRegion P)) =
        e' ⟨sqArc4 3, (mem_sqBdy_iff.mp (sqArc4_mem_sqBdy (by norm_num))).1⟩ := by
      apply Subtype.ext
      change β.symm 0 = (e' ⟨sqArc4 3, _⟩ : ℂ)
      rw [he'_arc 3 (by norm_num), β.symm.source]; dsimp only [g]; norm_num
    have heq := congrArg Subtype.val (e'.symm_apply_eq.mpr hval)
    change (e'.symm ⟨β.symm 0, _⟩).1.2 = -1
    rw [heq]; change (sqArc4 3).2 = -1; rw [sqArc4_three]
  have hδ₁ : (δ 1).2 = 1 := by
    have hval : (⟨β.symm 1, hβ (mem_range_self _)⟩ : ↥(polygonRegion P)) =
        e' ⟨sqArc4 1, (mem_sqBdy_iff.mp (sqArc4_mem_sqBdy (by norm_num))).1⟩ := by
      apply Subtype.ext
      change β.symm 1 = (e' ⟨sqArc4 1, _⟩ : ℂ)
      rw [he'_arc 1 (by norm_num), β.symm.target]; dsimp only [g]; norm_num
    have heq := congrArg Subtype.val (e'.symm_apply_eq.mpr hval)
    change (e'.symm ⟨β.symm 1, _⟩).1.2 = 1
    rw [heq]; change (sqArc4 1).2 = 1; rw [sqArc4_one]
  obtain ⟨u, v, huv⟩ := exists_eq_of_mem_Icc_prod_Icc hγ_c hδ_c hγ_mem hδ_mem hγ₀ hγ₁ hδ₀ hδ₁
  have hsub_eq : (⟨α.symm u, hα (mem_range_self _)⟩ : ↥(polygonRegion P)) =
      ⟨β.symm v, hβ (mem_range_self _)⟩ := e'.symm.injective (Subtype.ext huv)
  exact ⟨unitInterval.symm u, unitInterval.symm v, congrArg Subtype.val hsub_eq⟩

end

end Papers.arxiv_2405_21034
