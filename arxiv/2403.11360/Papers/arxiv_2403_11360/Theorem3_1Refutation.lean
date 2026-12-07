/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Sagmeister, "On the area of ordinary
   hyperbolic reduced polygons", arXiv:2403.11360 (v2), https://arxiv.org/abs/2403.11360v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11360.MinimalWidth
public import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.Triangle
import TauCeti.Analysis.Complex.UpperHalfPlane.Triangle.Convex

/-!
# Counterexample and Refutation of the Theorem 3.1 Upper Diameter Bound

Formalizes a direct disproof of the upper diameter inequality claimed in Section 3, Theorem 3.1
(`\label{thm:diameterbound}`, `main.tex`, lines 144–149) of Ádám Sagmeister, *On the area of
ordinary hyperbolic reduced polygons* (`arXiv:2403.11360v2`):

1. Every `CompactConvexPolygon n` defines a hyperbolic convex body `UpperHalfPlane.IsConvexBody`
   (`compactConvexPolygon_isConvexBody`).
2. Every regular odd hyperbolic triangle `P : CompactConvexPolygon 3` of thickness `w > 0` is a
   hyperbolic reduced convex body (`regular_triangle_isReduced`), with minimal width `w`
   (`IsRegularOddPolygon.minimalWidth_eq`).
3. The side length `d` of a regular hyperbolic triangle of thickness `w` satisfies
   `cosh d = cosh w * cosh (d / 2)` (`regular_triangle_cosh_side_eq`), whence
   `cosh d > cosh w ^ 2 / 2`.
4. At `w = 4`, the regular triangle `P` satisfies `P.IsOrdinaryReduced 4`,
   `UpperHalfPlane.IsReduced P.carrier`, and `UpperHalfPlane.minimalWidth P.carrier = 4`, yet
   `arcosh (cosh 4 * √(1 + √2 / 2 * sinh 4)) < Metric.diam P.carrier`
   (`regular_triangle_counterexample`, `not_theorem_3_1_upper_bound`).

## Main declarations

* `Papers.arxiv_2403_11360.compactConvexPolygon_isConvexBody`
* `Papers.arxiv_2403_11360.regular_triangle_isReduced`
* `Papers.arxiv_2403_11360.regular_triangle_cosh_side_eq`
* `Papers.arxiv_2403_11360.regular_triangle_counterexample`
* `Papers.arxiv_2403_11360.not_theorem_3_1_upper_bound`

## Source correspondence

* `main.tex` (v1), Section 3, Theorem 3.1
  (`\label{thm:diameterbound}`, lines 144–149) and Lassak (`arXiv:2401.07831`).

## Formalization Notes

* `main.tex` (v1), Theorem 3.1 (`\label{thm:diameterbound}`, lines 144–149) asserts
  `d < arcosh (cosh w * √(1 + √2 / 2 * sinh w))` for every ordinary reduced polygon of thickness
  `w`. This upper bound is false for the regular hyperbolic triangle of thickness `w = 4`, as
  disproved unconditionally in `not_theorem_3_1_upper_bound`. (The strict lower bound `w < d`
  remains true and is proved in `diameter_lower_bound`.)
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti (pslS pslS_mul_self)
open TauCeti.UpperHalfPlane TauCeti.UpperHalfPlane.CompactConvexPolygon
open scoped MatrixGroups Real Pointwise

namespace Papers.arxiv_2403_11360

/-! ### Hyperbolic Convex Bodies, Half-Plane Convexity, and Triangles -/

/-- Every `CompactConvexPolygon n` has a carrier that is a hyperbolic convex body. -/
theorem compactConvexPolygon_isConvexBody {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) :
    UpperHalfPlane.IsConvexBody P.carrier := by
  rw [UpperHalfPlane.isConvexBody_iff]
  refine ⟨P.isCompact_carrier, ?_, fun _ hx _ hy ↦ P.geodesicSegment_subset_carrier hx hy⟩
  rw [← P.carrier_toConvexPolygon]
  exact P.toConvexPolygon.nonempty_interior_carrier

private lemma halfPlane_trichotomy (g : PSL(2, ℝ)) (z : ℍ) :
    z ∈ leftHalfPlane g ∨ z ∈ Set.range (geodesicLine g) ∨ z ∈ rightHalfPlane g := by
  rcases lt_trichotomy (g⁻¹ • z).re 0 with hlt | heq | hgt
  · exact Or.inl ((mem_leftHalfPlane_iff g z).2 hlt)
  · exact Or.inr (Or.inl ((mem_range_geodesicLine_iff g z).2 heq))
  · exact Or.inr (Or.inr ((mem_rightHalfPlane_iff g z).2 hgt))

private lemma leftHalfPlane_geodesicallyConvex (g : PSL(2, ℝ)) {x y : ℍ}
    (hx : x ∈ leftHalfPlane g) (hy : y ∈ leftHalfPlane g) :
    geodesicSegment x y ⊆ leftHalfPlane g := by
  intro z hz
  rw [mem_geodesicSegment_iff] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rwa [geodesicLine_geodesicBetween_zero]
  rcases eq_or_lt_of_le hs.2 with htop | hs_lt
  · rwa [htop, geodesicLine_geodesicBetween_dist]
  have hne : Set.range (geodesicLine (geodesicBetween x y)) ≠ Set.range (geodesicLine g) :=
    fun hr ↦ notMem_range_geodesicLine_of_mem_leftHalfPlane hx
      (hr ▸ mem_range_geodesicLine_geodesicBetween_left x y)
  exact geodesicLine_mem_leftHalfPlane_of_mem_closure hs_pos hs_lt
    (by rw [geodesicLine_geodesicBetween_zero]; exact subset_closure hx)
    (by rw [geodesicLine_geodesicBetween_dist]; exact subset_closure hy) hne

private lemma rightHalfPlane_geodesicallyConvex (g : PSL(2, ℝ)) {x y : ℍ}
    (hx : x ∈ rightHalfPlane g) (hy : y ∈ rightHalfPlane g) :
    geodesicSegment x y ⊆ rightHalfPlane g := by
  rw [← leftHalfPlane_mul_pslS] at hx hy ⊢
  exact leftHalfPlane_geodesicallyConvex (g * pslS) hx hy

private lemma triangle_subset_of_geodesicallyConvex_left {A B C : ℍ} (hAB : A ≠ B)
    (hC : C ∈ leftHalfPlane (geodesicBetween A B))
    {K : Set ℍ} (hK : ∀ x ∈ K, ∀ y ∈ K, geodesicSegment x y ⊆ K)
    (hA : A ∈ K) (hB : B ∈ K) (hC_mem : C ∈ K) :
    UpperHalfPlane.triangle A B C ⊆ K := by
  have hC_not_AB : C ∉ Set.range (geodesicLine (geodesicBetween A B)) :=
    notMem_range_geodesicLine_of_mem_leftHalfPlane hC
  have hBC : B ≠ C := fun h ↦ hC_not_AB (h ▸ mem_range_geodesicLine_geodesicBetween_right A B)
  have hCA : C ≠ A := fun h ↦ hC_not_AB (h ▸ mem_range_geodesicLine_geodesicBetween_left A B)
  have hA_left_BC : A ∈ leftHalfPlane (geodesicBetween B C) :=
    mem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane hAB hC
  have hB_left_CA : B ∈ leftHalfPlane (geodesicBetween C A) :=
    mem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane hBC hA_left_BC
  have hA_not_BC : A ∉ Set.range (geodesicLine (geodesicBetween B C)) :=
    notMem_range_geodesicLine_of_mem_leftHalfPlane hA_left_BC
  have hB_not_CA : B ∉ Set.range (geodesicLine (geodesicBetween C A)) :=
    notMem_range_geodesicLine_of_mem_leftHalfPlane hB_left_CA
  intro z hz_tri
  by_cases hz_AB : z ∈ Set.range (geodesicLine (geodesicBetween A B))
  · have hz_seg : z ∈ geodesicSegment A B := by
      rw [← TauCeti.UpperHalfPlane.triangle_inter_range_geodesicLine hAB hC_not_AB]
      exact ⟨hz_tri, hz_AB⟩
    exact hK A hA B hB hz_seg
  by_cases hz_BC : z ∈ Set.range (geodesicLine (geodesicBetween B C))
  · have hz_seg : z ∈ geodesicSegment B C := by
      rw [← TauCeti.UpperHalfPlane.triangle_inter_range_geodesicLine hBC hA_not_BC,
        UpperHalfPlane.triangle_rotate]
      exact ⟨hz_tri, hz_BC⟩
    exact hK B hB C hC_mem hz_seg
  by_cases hz_CA : z ∈ Set.range (geodesicLine (geodesicBetween C A))
  · have hz_seg : z ∈ geodesicSegment C A := by
      rw [← TauCeti.UpperHalfPlane.triangle_inter_range_geodesicLine hCA hB_not_CA,
        UpperHalfPlane.triangle_rotate, UpperHalfPlane.triangle_rotate]
      exact ⟨hz_tri, hz_CA⟩
    exact hK C hC_mem A hA hz_seg
  have hAz : A ≠ z := fun h ↦ hz_AB (h ▸ mem_range_geodesicLine_geodesicBetween_left A B)
  rw [UpperHalfPlane.mem_triangle_iff] at hz_tri
  rcases hz_tri with ⟨hz_cl_AB, hz_cl_BC, hz_cl_CA⟩
  rw [TauCeti.UpperHalfPlane.closedSide_eq_closure_leftHalfPlane_of_mem hC] at hz_cl_AB
  rw [TauCeti.UpperHalfPlane.closedSide_eq_closure_leftHalfPlane_of_mem hA_left_BC] at hz_cl_BC
  rw [TauCeti.UpperHalfPlane.closedSide_eq_closure_leftHalfPlane_of_mem hB_left_CA] at hz_cl_CA
  rw [closure_leftHalfPlane, Set.mem_union] at hz_cl_AB hz_cl_BC hz_cl_CA
  have hz_left_AB : z ∈ leftHalfPlane (geodesicBetween A B) :=
    hz_cl_AB.resolve_right hz_AB
  have hz_left_BC : z ∈ leftHalfPlane (geodesicBetween B C) :=
    hz_cl_BC.resolve_right hz_BC
  have hz_left_CA : z ∈ leftHalfPlane (geodesicBetween C A) :=
    hz_cl_CA.resolve_right hz_CA
  let g := geodesicBetween A z
  have hB_right_Az : B ∈ rightHalfPlane g := by
    have hnotL := notMem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane hz_left_AB
    have hnotR : B ∉ Set.range (geodesicLine g) := by
      intro hr
      have hreq := range_geodesicLine_eq_of_mem hAB
        (mem_range_geodesicLine_geodesicBetween_left A B)
        (mem_range_geodesicLine_geodesicBetween_right A B)
        (mem_range_geodesicLine_geodesicBetween_left A z) hr
      exact hz_AB (hreq ▸ mem_range_geodesicLine_geodesicBetween_right A z)
    rcases halfPlane_trichotomy g B with hl | hrg | hr
    · exact absurd hl hnotL
    · exact absurd hrg hnotR
    · exact hr
  have hC_left_Az : C ∈ leftHalfPlane g :=
    mem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane hCA hz_left_CA
  let f : ℝ → ℝ := fun s ↦ (g⁻¹ • geodesicLine (geodesicBetween B C) s).re
  have hf_cont : Continuous f := UpperHalfPlane.continuous_re.comp
    ((isometry_smul ℍ g⁻¹).continuous.comp (isometry_geodesicLine _).continuous)
  have hf0 : 0 < f 0 := by
    dsimp only [f]
    rw [geodesicLine_geodesicBetween_zero]
    exact (mem_rightHalfPlane_iff g B).1 hB_right_Az
  have hfd : f (dist B C) < 0 := by
    dsimp only [f]
    rw [geodesicLine_geodesicBetween_dist]
    exact (mem_leftHalfPlane_iff g C).1 hC_left_Az
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' (dist_nonneg : 0 ≤ dist B C)
    hf_cont.continuousOn ⟨hfd.le, hf0.le⟩
  set y : ℍ := geodesicLine (geodesicBetween B C) s
  have hy_seg : y ∈ geodesicSegment B C := (mem_geodesicSegment_iff B C y).2 ⟨s, hs, rfl⟩
  have hy_K : y ∈ K := hK B hB C hC_mem hy_seg
  have hy_range : y ∈ Set.range (geodesicLine g) := (mem_range_geodesicLine_iff g y).2 hfs
  obtain ⟨t, ht_eq⟩ := hy_range
  have ht_pos : 0 < t := by
    by_contra! ht_le
    rcases eq_or_lt_of_le ht_le with rfl | ht_neg
    · rw [geodesicLine_geodesicBetween_zero A z] at ht_eq
      exact hA_not_BC (ht_eq ▸ geodesicSegment_subset_range_geodesicLine B C hy_seg)
    · have hy_cl_AB : y ∈ closure (leftHalfPlane (geodesicBetween A B)) := by
        have h0_cl : geodesicLine (geodesicBetween B C) 0 ∈
            closure (leftHalfPlane (geodesicBetween A B)) := by
          rw [geodesicLine_geodesicBetween_zero, closure_leftHalfPlane]
          exact Or.inr (mem_range_geodesicLine_geodesicBetween_right A B)
        have hd_cl : geodesicLine (geodesicBetween B C) (dist B C) ∈
            closure (leftHalfPlane (geodesicBetween A B)) := by
          rw [geodesicLine_geodesicBetween_dist]
          exact subset_closure hC
        have hne_r : Set.range (geodesicLine (geodesicBetween B C)) ≠
            Set.range (geodesicLine (geodesicBetween A B)) := fun hr ↦
          hC_not_AB (hr ▸ mem_range_geodesicLine_geodesicBetween_right B C)
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · exact h0_cl
        rcases eq_or_lt_of_le hs.2 with htop | hs_lt
        · have hy_eq_C : y = C := by
            dsimp only [y]
            rw [htop, geodesicLine_geodesicBetween_dist]
          rw [hy_eq_C]
          exact subset_closure hC
        exact subset_closure
          (geodesicLine_mem_leftHalfPlane_of_mem_closure hs_pos hs_lt h0_cl hd_cl hne_r)
      have hne_r : Set.range (geodesicLine g) ≠
          Set.range (geodesicLine (geodesicBetween A B)) := fun hr ↦
        hz_AB (hr ▸ mem_range_geodesicLine_geodesicBetween_right A z)
      have h0_left := geodesicLine_mem_leftHalfPlane_of_mem_closure ht_neg (dist_pos.2 hAz)
        (ht_eq ▸ hy_cl_AB)
        (by rw [geodesicLine_geodesicBetween_dist]; exact subset_closure hz_left_AB) hne_r
      rw [geodesicLine_geodesicBetween_zero] at h0_left
      exact notMem_range_geodesicLine_of_mem_leftHalfPlane h0_left
        (mem_range_geodesicLine_geodesicBetween_left A B)
  have hdz_lt_t : dist A z < t := by
    by_contra! ht_le
    rcases eq_or_lt_of_le ht_le with rfl | ht_lt
    · rw [geodesicLine_geodesicBetween_dist] at ht_eq
      exact hz_BC (ht_eq ▸ geodesicSegment_subset_range_geodesicLine B C hy_seg)
    · have hne_r : Set.range (geodesicLine g) ≠
          Set.range (geodesicLine (geodesicBetween B C)) := fun hr ↦
        hz_BC (hr ▸ mem_range_geodesicLine_geodesicBetween_right A z)
      have ht_left := geodesicLine_mem_leftHalfPlane_of_mem_closure ht_pos ht_lt
        (by rw [geodesicLine_geodesicBetween_zero]; exact subset_closure hA_left_BC)
        (by rw [geodesicLine_geodesicBetween_dist]; exact subset_closure hz_left_BC) hne_r
      rw [ht_eq] at ht_left
      exact notMem_range_geodesicLine_of_mem_leftHalfPlane ht_left
        (geodesicSegment_subset_range_geodesicLine B C hy_seg)
  have hz_seg_Ay : z ∈ geodesicSegment A y := by
    have hgb_Ay : geodesicBetween A y = g := by
      have h0 : geodesicLine g 0 = A := geodesicLine_geodesicBetween_zero A z
      have hd_Ay : dist A y = t := by
        rw [← h0, ← ht_eq, dist_geodesicLine, zero_sub, abs_neg, abs_of_pos ht_pos]
      have hAy : A ≠ y := fun h ↦
        hA_not_BC (h ▸ geodesicSegment_subset_range_geodesicLine B C hy_seg)
      exact (eq_geodesicBetween_of_geodesicLine_eq hAy h0 (hd_Ay ▸ ht_eq)).symm
    have hd_Ay : dist A y = t := by
      rw [← geodesicLine_geodesicBetween_zero A z, ← ht_eq, dist_geodesicLine, zero_sub, abs_neg,
        abs_of_pos ht_pos]
    rw [mem_geodesicSegment_iff]
    refine ⟨dist A z, ⟨dist_nonneg, by linarith⟩, ?_⟩
    rw [hgb_Ay, geodesicLine_geodesicBetween_dist]
  exact hK A hA y hy_K hz_seg_Ay

private lemma triangle_subset_of_geodesicallyConvex {A B C : ℍ} (hAB : A ≠ B)
    (hC : C ∉ Set.range (geodesicLine (geodesicBetween A B)))
    {K : Set ℍ} (hK : ∀ x ∈ K, ∀ y ∈ K, geodesicSegment x y ⊆ K)
    (hA : A ∈ K) (hB : B ∈ K) (hC_mem : C ∈ K) :
    UpperHalfPlane.triangle A B C ⊆ K := by
  rcases halfPlane_trichotomy (geodesicBetween A B) C with hl | hrg | hr
  · exact triangle_subset_of_geodesicallyConvex_left hAB hl hK hA hB hC_mem
  · exact absurd hrg hC
  · rw [← UpperHalfPlane.triangle_swap_left]
    rw [← TauCeti.UpperHalfPlane.leftHalfPlane_geodesicBetween_swap hAB] at hr
    exact triangle_subset_of_geodesicallyConvex_left hAB.symm hr hK hB hA hC_mem

/-! ### Reducedness of Regular Odd Hyperbolic Triangles -/

private lemma interiorAngle_I_of_geodesicLine_one {v₀' v₂' : ℍ}
    (_ : v₀' ≠ UpperHalfPlane.I)
    (hv₂_eq : ∃ s₂ : ℝ, 0 < s₂ ∧ v₂' = geodesicLine 1 s₂)
    (h90 : UpperHalfPlane.interiorAngle UpperHalfPlane.I v₀' v₂' = Real.pi / 2)
    {s : ℝ} (hs : s ≠ 0) :
    UpperHalfPlane.interiorAngle UpperHalfPlane.I v₀' (geodesicLine 1 s) = Real.pi / 2 := by
  obtain ⟨s₂, hs₂_pos, rfl⟩ := hv₂_eq
  have hgb₂ : geodesicBetween UpperHalfPlane.I (geodesicLine 1 s₂) = 1 :=
    geodesicBetween_I_geodesicLine_one hs₂_pos
  have hangle_one : geodesicAngle (geodesicBetween UpperHalfPlane.I v₀') 1 = Real.pi / 2 := by
    rwa [UpperHalfPlane.interiorAngle_def, hgb₂] at h90
  have hangle_one' : geodesicAngle 1 (geodesicBetween UpperHalfPlane.I v₀') = Real.pi / 2 := by
    rw [← hgb₂, ← UpperHalfPlane.interiorAngle_def, UpperHalfPlane.interiorAngle_comm]
    exact h90
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have hgb_neg : geodesicBetween UpperHalfPlane.I (geodesicLine 1 s) = 1 * pslS := by
      have h0 : geodesicLine (1 * pslS) 0 = UpperHalfPlane.I := by
        rw [geodesicLine_mul_pslS, neg_zero, geodesicLine_zero, one_smul]
      have hlt : (0 : ℝ) < -s := neg_pos.2 hneg
      have hline : geodesicLine (1 * pslS) (-s) = geodesicLine 1 s := by
        rw [geodesicLine_mul_pslS, neg_neg]
      have hres := geodesicBetween_geodesicLine_of_lt (1 * pslS) hlt
      rwa [h0, hline, dilation_zero, QuotientGroup.mk_one, mul_one] at hres
    rw [UpperHalfPlane.interiorAngle_comm, UpperHalfPlane.interiorAngle_def, hgb_neg,
      geodesicAngle_mul_pslS_left, hangle_one']
    ring
  · have hgb_pos : geodesicBetween UpperHalfPlane.I (geodesicLine 1 s) = 1 :=
      geodesicBetween_I_geodesicLine_one hpos
    rw [UpperHalfPlane.interiorAngle_def, hgb_pos]
    exact hangle_one

private lemma neg_re_eq_im_sinh_of_perp_I {v₀' v₂' : ℍ} {w : ℝ} (hw : 0 < w)
    (hv₀_re : v₀'.re ≤ 0) (hdist : dist v₀' UpperHalfPlane.I = w)
    (hv₂_eq : ∃ s₂ : ℝ, 0 < s₂ ∧ v₂' = geodesicLine 1 s₂)
    (h90 : UpperHalfPlane.interiorAngle UpperHalfPlane.I v₀' v₂' = Real.pi / 2) :
    -v₀'.re = v₀'.im * Real.sinh w := by
  have hv₀_ne : v₀' ≠ UpperHalfPlane.I := fun h ↦ by
    rw [h, dist_self] at hdist; exact hw.ne hdist
  have hnv_eq : nearestVertical v₀' = UpperHalfPlane.I := by
    by_contra hne
    have hlog_ne : Real.log (Real.sqrt (v₀'.re ^ 2 + v₀'.im ^ 2)) ≠ 0 := fun h0 ↦
      hne (by rw [nearestVertical_def, h0, geodesicLine_zero, one_smul])
    have hang_nv :
        UpperHalfPlane.interiorAngle UpperHalfPlane.I v₀' (nearestVertical v₀') = Real.pi / 2 := by
      rw [nearestVertical_def]
      exact interiorAngle_I_of_geodesicLine_one hv₀_ne hv₂_eq h90 hlog_ne
    have hpyth := rightTriangle_cosh_hypotenuse hv₀_ne.symm (Ne.symm hne) hang_nv
    have hle_I : dist v₀' (nearestVertical v₀') ≤ dist v₀' UpperHalfPlane.I := by
      have hcosh_le : Real.cosh (dist v₀' (nearestVertical v₀')) ≤
          Real.cosh (dist v₀' UpperHalfPlane.I) := by
        rw [cosh_dist_nearestVertical]
        refine dist_vertical_geodesic_ge v₀' UpperHalfPlane.I ⟨0, ?_⟩
        rw [geodesicLine_zero, one_smul]
      have habs := Real.cosh_le_cosh.1 hcosh_le
      rwa [abs_of_nonneg (dist_nonneg : 0 ≤ dist v₀' (nearestVertical v₀')),
        abs_of_nonneg (dist_nonneg : 0 ≤ dist v₀' UpperHalfPlane.I)] at habs
    have hcosh_le' : Real.cosh (dist v₀' (nearestVertical v₀')) ≤ Real.cosh w := by
      rw [← hdist]
      exact Real.cosh_le_cosh.2 (by
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]; exact hle_I)
    have hcosh_gt : 1 < Real.cosh (dist UpperHalfPlane.I (nearestVertical v₀')) :=
      Real.one_lt_cosh.2 (dist_pos.2 (Ne.symm hne)).ne'
    have hcosh_w : 0 < Real.cosh w := Real.cosh_pos w
    rw [dist_comm UpperHalfPlane.I v₀', hdist] at hpyth
    nlinarith
  have hcosh_eq : Real.sqrt (1 + (v₀'.re / v₀'.im) ^ 2) = Real.cosh w := by
    rw [← cosh_dist_nearestVertical, hnv_eq, hdist]
  have hsq : (-v₀'.re / v₀'.im) ^ 2 = Real.sinh w ^ 2 := by
    have h1 : 1 + (v₀'.re / v₀'.im) ^ 2 = Real.cosh w ^ 2 := by
      have h := congrArg (· ^ 2) hcosh_eq
      rwa [Real.sq_sqrt (by positivity)] at h
    have hid : Real.cosh w ^ 2 - 1 = Real.sinh w ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq w]
    linarith [h1, hid, show (-v₀'.re / v₀'.im) ^ 2 = (v₀'.re / v₀'.im) ^ 2 by ring]
  have hdiv_nn : 0 ≤ -v₀'.re / v₀'.im := div_nonneg (neg_nonneg.2 hv₀_re) v₀'.im_pos.le
  have hs_pos : 0 < Real.sinh w := Real.sinh_pos_iff.2 hw
  have hratio : -v₀'.re / v₀'.im = Real.sinh w := by nlinarith
  rw [mul_comm]
  exact (div_eq_iff v₀'.im_pos.ne').1 hratio

private lemma mem_rightHalfPlane_perpSemicircle_of_cone_vertex {v₀' z : ℍ} {w : ℝ}
    (hw : 0 < w) (hv₀ : -v₀'.re = v₀'.im * Real.sinh w) (hne_re : z.re ≠ v₀'.re)
    (hz_re : z.re < 0) :
    v₀' ∈ rightHalfPlane (perpSemicircle
      ((-z.re * Real.cosh w / Real.sinh w) * Real.cosh w / Real.sinh w)
      ((-z.re * Real.cosh w / Real.sinh w) / Real.sinh w)) := by
  have hs_pos : 0 < Real.sinh w := Real.sinh_pos_iff.2 hw
  have hc_pos : 0 < Real.cosh w := Real.cosh_pos w
  set t_z := -z.re * Real.cosh w / Real.sinh w
  have ht_pos : 0 < t_z := div_pos (mul_pos (neg_pos.2 hz_re) hc_pos) hs_pos
  rw [mem_rightHalfPlane_perpSemicircle_iff _ (div_pos ht_pos hs_pos)]
  have hs0 : Real.sinh w ≠ 0 := hs_pos.ne'
  have hs4 : 0 < Real.sinh w ^ 4 := pow_pos hs_pos 4
  have hv₀_im_sq : v₀'.im ^ 2 * Real.sinh w ^ 2 = v₀'.re ^ 2 := by
    have h1 : (v₀'.im * Real.sinh w) ^ 2 = (-v₀'.re) ^ 2 := congrArg (· ^ 2) hv₀.symm
    linarith
  have hnum_pos : 0 < (v₀'.re - z.re) ^ 2 * Real.sinh w ^ 2 * Real.cosh w ^ 2 :=
    mul_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hne_re.symm)) (sq_pos_of_pos hs_pos))
      (sq_pos_of_pos hc_pos)
  have hdiff_mul : ((v₀'.re + t_z * Real.cosh w / Real.sinh w) ^ 2 + v₀'.im ^ 2 -
      (t_z / Real.sinh w) ^ 2) * Real.sinh w ^ 4 =
      (v₀'.re - z.re) ^ 2 * Real.sinh w ^ 2 * Real.cosh w ^ 2 := by
    have hmul_im : v₀'.im ^ 2 * Real.sinh w ^ 4 = v₀'.re ^ 2 * Real.sinh w ^ 2 := by
      calc v₀'.im ^ 2 * Real.sinh w ^ 4
          = (v₀'.im ^ 2 * Real.sinh w ^ 2) * Real.sinh w ^ 2 := by ring
        _ = v₀'.re ^ 2 * Real.sinh w ^ 2 := by rw [hv₀_im_sq]
    have hid : Real.cosh w ^ 2 = Real.sinh w ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq w]
    calc ((v₀'.re + t_z * Real.cosh w / Real.sinh w) ^ 2 + v₀'.im ^ 2 -
            (t_z / Real.sinh w) ^ 2) * Real.sinh w ^ 4
        = (v₀'.re * Real.sinh w ^ 2 - z.re * Real.cosh w ^ 2) ^ 2 +
            v₀'.im ^ 2 * Real.sinh w ^ 4 - z.re ^ 2 * Real.cosh w ^ 2 := by
          dsimp only [t_z]; field_simp; ring
      _ = (v₀'.re * Real.sinh w ^ 2 - z.re * Real.cosh w ^ 2) ^ 2 +
            v₀'.re ^ 2 * Real.sinh w ^ 2 - z.re ^ 2 * Real.cosh w ^ 2 := by
          rw [hmul_im]
      _ = (v₀'.re - z.re) ^ 2 * Real.sinh w ^ 2 * Real.cosh w ^ 2 := by
          rw [hid]; ring
  have hpos_diff : 0 < (v₀'.re + t_z * Real.cosh w / Real.sinh w) ^ 2 + v₀'.im ^ 2 -
      (t_z / Real.sinh w) ^ 2 := by
    by_contra! hle
    have hle4 : ((v₀'.re + t_z * Real.cosh w / Real.sinh w) ^ 2 + v₀'.im ^ 2 -
        (t_z / Real.sinh w) ^ 2) * Real.sinh w ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hs4.le
    linarith
  linarith

private lemma mem_rightHalfPlane_perpSemicircle_of_re_zero {v : ℍ} {w t_z : ℝ}
    (hw : 0 < w) (ht : 0 < t_z) (hv : v.re = 0) :
    v ∈ rightHalfPlane (perpSemicircle (t_z * Real.cosh w / Real.sinh w) (t_z / Real.sinh w)) := by
  have hs_pos : 0 < Real.sinh w := Real.sinh_pos_iff.2 hw
  rw [mem_rightHalfPlane_perpSemicircle_iff _ (div_pos ht hs_pos)]
  have hs0 : Real.sinh w ≠ 0 := hs_pos.ne'
  have hid : (t_z * Real.cosh w / Real.sinh w) ^ 2 - (t_z / Real.sinh w) ^ 2 = t_z ^ 2 := by
    have hch : Real.cosh w ^ 2 = 1 + Real.sinh w ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq w]
    calc (t_z * Real.cosh w / Real.sinh w) ^ 2 - (t_z / Real.sinh w) ^ 2
        = t_z ^ 2 * (Real.cosh w ^ 2 - 1) / Real.sinh w ^ 2 := by ring
      _ = t_z ^ 2 * Real.sinh w ^ 2 / Real.sinh w ^ 2 := by rw [hch]; ring
      _ = t_z ^ 2 := by field_simp
  rw [hv, zero_add]
  have hy2 : 0 < v.im ^ 2 := sq_pos_of_pos v.im_pos
  linarith [sq_pos_of_pos ht]

/-- Every regular odd hyperbolic triangle (`n = 3`) of thickness `w > 0` is a reduced convex body
in `ℍ`. -/
theorem regular_triangle_isReduced {P : CompactConvexPolygon 3} {w : ℝ}
    (hreg : IsRegularOddPolygon P w) : UpperHalfPlane.IsReduced P.carrier := by
  rw [UpperHalfPlane.isReduced_iff]
  refine ⟨compactConvexPolygon_isConvexBody P, fun K' hK' hss ↦ ?_⟩
  rw [hreg.minimalWidth_eq]
  have hord : P.IsOrdinaryReduced w := ((isRegularOddPolygon_iff P w).1 hreg).1
  have hw : 0 < w := hord.pos_width
  obtain ⟨g_cyc, hg_cyc, _⟩ := exists_cyclicShift_fix_diagInter hreg
  have hnot_all : ∃ i : Fin 3, P.vertex i ∉ K' := by
    by_contra! hall
    have htri : UpperHalfPlane.triangle (P.vertex 0) (P.vertex 1) (P.vertex 2) ⊆ K' := by
      refine triangle_subset_of_geodesicallyConvex (by simpa using P.vertex_ne_vertex_add_one 0)
        ?_ (UpperHalfPlane.isConvexBody_iff.1 hK').2.2 (hall 0) (hall 1) (hall 2)
      simpa using P.vertex_notMem_range_geodesicLine
        (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0 + 1)
    rw [← P.carrier_three] at htri
    exact hss.2 htri
  obtain ⟨i₀, hi₀_notMem⟩ := hnot_all
  let r_shift : ℕ := 3 - i₀.val
  let h_rot : PSL(2, ℝ) := g_cyc ^ r_shift
  have hg_pow : ∀ (r : ℕ) (k : Fin 3),
      (g_cyc ^ r) • P.vertex k = P.vertex (k + ⟨r % 3, Nat.mod_lt r (by decide)⟩) := by
    intro r
    induction r with
    | zero => intro k; simp
    | succ r ih =>
      intro k
      rw [pow_succ', mul_smul, ih, hg_cyc, add_assoc]
      congr 2
      ext
      simp [Fin.val_add, Nat.add_mod]
  have h_rot_v : h_rot • P.vertex i₀ = P.vertex 0 := by
    dsimp only [h_rot]
    rw [hg_pow]
    congr 1
    ext
    simp [Fin.val_add, r_shift, show i₀.val + (3 - i₀.val) = 3 by have := i₀.isLt; omega]
  have hstep_P : g_cyc • P.carrier = P.carrier := by
    rw [← P.carrier_smul g_cyc]
    ext z
    rw [(g_cyc • P).mem_carrier_iff, P.mem_carrier_iff]
    constructor
    · intro hz k
      simpa only [P.vertex_smul, hg_cyc, sub_add_cancel] using hz (k - 1)
    · intro hz k
      simpa only [P.vertex_smul, hg_cyc] using hz (k + 1)
  have h_rot_carrier : h_rot • P.carrier = P.carrier := by
    have hpow : ∀ r : ℕ, (g_cyc ^ r) • P.carrier = P.carrier := by
      intro r; induction r with
      | zero => simp
      | succ r ih => rw [pow_succ', mul_smul, ih, hstep_P]
    exact hpow r_shift
  let K₀ : Set ℍ := h_rot • K'
  have hK₀_body : UpperHalfPlane.IsConvexBody K₀ := (isConvexBody_smul_iff h_rot K').2 hK'
  have hK₀_sub : K₀ ⊆ P.carrier := by
    rw [← h_rot_carrier]
    exact Set.smul_set_mono hss.1
  have hv0_not_K₀ : P.vertex 0 ∉ K₀ := by
    rw [← h_rot_v]
    exact fun h ↦ hi₀_notMem ((Set.smul_mem_smul_set_iff (a := h_rot)).1 h)
  have hw_K₀ : UpperHalfPlane.minimalWidth K₀ = UpperHalfPlane.minimalWidth K' :=
    minimalWidth_smul h_rot K'
  have hopp0 : oppSideIdx 3 0 = 1 := by simp [oppSideIdx_def]
  have hopp01 : oppSideIdx 3 0 + 1 = 2 := by simp [oppSideIdx_def]
  let gSide := geodesicBetween (P.vertex 1) (P.vertex 2)
  let t₀ := oppProj P hord 0
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := exists_param_oppProj P hord 0
  rw [hopp01, hopp0] at hs₀ hs₀_eq
  let q : PSL(2, ℝ) := (gSide * ↑(dilation s₀))⁻¹
  have hqg : q * gSide = ↑(dilation (-s₀)) := by
    dsimp only [q]
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, ← QuotientGroup.mk_inv]
    congr 1
    exact inv_eq_of_mul_eq_one_right (by rw [← dilation_add, add_neg_cancel, dilation_zero])
  have hq_t0 : q • t₀ = UpperHalfPlane.I := by
    conv_lhs =>
      arg 2
      dsimp only [t₀]
      rw [← hs₀_eq, ← add_zero s₀, ← geodesicLine_mul_dilation gSide s₀ 0, geodesicLine_zero]
    exact inv_smul_smul (gSide * ↑(dilation s₀)) UpperHalfPlane.I
  set v₀' : ℍ := q • P.vertex 0
  set v₁' : ℍ := q • P.vertex 1
  set v₂' : ℍ := q • P.vertex 2
  have hv₁_line : v₁' = geodesicLine 1 (-s₀) := by
    dsimp only [v₁', gSide]
    rw [← geodesicLine_geodesicBetween_zero (P.vertex 1) (P.vertex 2), smul_geodesicLine, hqg,
      ← one_mul (↑(dilation (-s₀)) : PSL(2, ℝ)), geodesicLine_mul_dilation, add_zero]
  have hv₂_line : v₂' = geodesicLine 1 (dist (P.vertex 1) (P.vertex 2) - s₀) := by
    dsimp only [v₂', gSide]
    conv_lhs =>
      rw [← geodesicLine_geodesicBetween_dist (P.vertex 1) (P.vertex 2), smul_geodesicLine, hqg,
        ← one_mul (↑(dilation (-s₀)) : PSL(2, ℝ)), geodesicLine_mul_dilation]
    rw [add_comm, ← sub_eq_add_neg]
  have hv₁_re : v₁'.re = 0 := by rw [hv₁_line, geodesicLine_one_apply, UpperHalfPlane.mk_re]
  have hv₂_re : v₂'.re = 0 := by rw [hv₂_line, geodesicLine_one_apply, UpperHalfPlane.mk_re]
  have hqP_re : ∀ z ∈ q • P.carrier, z.re ≤ 0 := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.1 hz
    have hu1 := (P.mem_carrier_iff u).1 hu 1
    rw [show (1 : Fin 3) + 1 = 2 by decide] at hu1
    have hq1 : q • u ∈ closure (leftHalfPlane (1 : PSL(2, ℝ))) := by
      have hsm := Set.smul_mem_smul_set (a := q) hu1
      change q • u ∈ q • closure (leftHalfPlane gSide) at hsm
      rwa [← closure_smul, smul_leftHalfPlane, hqg,
        ← one_mul (↑(dilation (-s₀)) : PSL(2, ℝ)), leftHalfPlane_mul_dilation] at hsm
    rwa [mem_closure_leftHalfPlane_iff, inv_one, one_smul] at hq1
  have hdist_v0 : dist v₀' UpperHalfPlane.I = w := by
    rw [← hq_t0, (isometry_smul ℍ q).dist_eq]
    exact dist_vertex_oppProj P hord 0
  have h90_v2 : UpperHalfPlane.interiorAngle UpperHalfPlane.I v₀' v₂' = Real.pi / 2 := by
    have h90 := interiorAngle_oppProj_right P hord 0
    rw [hopp01] at h90
    rw [← hq_t0]
    dsimp only [v₀', v₂']
    rw [TauCeti.UpperHalfPlane.interiorAngle_smul q (oppProj_ne_vertex P hord 0)
      (by simpa [hopp01] using oppProj_ne_right P hord 0)]
    exact h90
  have hv₀_cone : -v₀'.re = v₀'.im * Real.sinh w :=
    neg_re_eq_im_sinh_of_perp_I hw (hqP_re v₀' (Set.smul_mem_smul_set (P.vertex_mem_carrier 0)))
      hdist_v0 ⟨dist (P.vertex 1) (P.vertex 2) - s₀, sub_pos.2 hs₀.2, hv₂_line⟩ h90_v2
  have hqP_cone : ∀ z ∈ q • P.carrier, -z.re ≤ z.im * Real.sinh w := by
    have hP_perp : ∀ t : ℝ, 0 < t → q • P.carrier ⊆ closure (rightHalfPlane
        (perpSemicircle (t * Real.cosh w / Real.sinh w) (t / Real.sinh w))) := by
      intro t ht
      rw [← P.carrier_smul q, ← leftHalfPlane_mul_pslS]
      refine (q • P).carrier_subset_closure_leftHalfPlane fun k ↦ ?_
      rw [P.vertex_smul, leftHalfPlane_mul_pslS]
      fin_cases k
      · change v₀' ∈ closure (rightHalfPlane _)
        exact mem_closure_rightHalfPlane_perpSemicircle_of_cone hw ht
          (hqP_re v₀' (Set.smul_mem_smul_set (P.vertex_mem_carrier 0))) hv₀_cone.le
      · change v₁' ∈ closure (rightHalfPlane _)
        refine mem_closure_rightHalfPlane_perpSemicircle_of_cone hw ht hv₁_re.le ?_
        rw [hv₁_re, neg_zero]
        exact mul_nonneg v₁'.im_pos.le (Real.sinh_pos_iff.2 hw).le
      · change v₂' ∈ closure (rightHalfPlane _)
        refine mem_closure_rightHalfPlane_perpSemicircle_of_cone hw ht hv₂_re.le ?_
        rw [hv₂_re, neg_zero]
        exact mul_nonneg v₂'.im_pos.le (Real.sinh_pos_iff.2 hw).le
    intro z hz
    exact mem_cone_of_forall_perpSemicircle hw (hqP_re z hz) fun t ht ↦ hP_perp t ht hz
  have hqP_tri : q • P.carrier = UpperHalfPlane.triangle v₀' v₁' v₂' := by
    rw [P.carrier_three]
    exact TauCeti.UpperHalfPlane.smul_triangle q
      (by simpa using P.vertex_ne_vertex_add_one 0)
      (by simpa using P.vertex_ne_vertex_add_one 1)
      (by simpa using P.vertex_ne_vertex_add_one 2)
  have hv01' : v₀' ≠ v₁' := (MulAction.injective q).ne (by simpa using P.vertex_ne_vertex_add_one 0)
  have hv2'_not_01 : v₂' ∉ Set.range (geodesicLine (geodesicBetween v₀' v₁')) := by
    intro hr
    have hnot :
        P.vertex 2 ∉ Set.range (geodesicLine (geodesicBetween (P.vertex 0) (P.vertex 1))) := by
      simpa using P.vertex_notMem_range_geodesicLine
        (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0 + 1)
    apply hnot
    dsimp only [v₀', v₁', v₂'] at hr
    rwa [geodesicBetween_smul q (by simpa using P.vertex_ne_vertex_add_one 0),
      ← smul_range_geodesicLine, Set.smul_mem_smul_set_iff] at hr
  let K₁ : Set ℍ := q • K₀
  have hK₁_body : UpperHalfPlane.IsConvexBody K₁ := (isConvexBody_smul_iff q K₀).2 hK₀_body
  have hK₁_sub : K₁ ⊆ q • P.carrier := Set.smul_set_mono hK₀_sub
  have hv₀_not_K₁ : v₀' ∉ K₁ := fun h ↦
    hv0_not_K₀ ((Set.smul_mem_smul_set_iff (a := q)).1 h)
  have hdist_strict : ∀ z ∈ K₁, dist z (nearestVertical z) < w := by
    intro z hz
    have hzP : z ∈ q • P.carrier := hK₁_sub hz
    have hle : dist z (nearestVertical z) ≤ w :=
      (dist_nearestVertical_le_iff hw.le (hqP_re z hzP)).2 (hqP_cone z hzP)
    refine lt_of_le_of_ne hle fun heq ↦ hv₀_not_K₁ ?_
    have hz_cone : -z.re = z.im * Real.sinh w := by
      have hcosh : Real.sqrt (1 + (z.re / z.im) ^ 2) = Real.cosh w := by
        rw [← cosh_dist_nearestVertical, heq]
      have hsq : (-z.re / z.im) ^ 2 = Real.sinh w ^ 2 := by
        have h1 : 1 + (z.re / z.im) ^ 2 = Real.cosh w ^ 2 := by
          have h := congrArg (· ^ 2) hcosh
          rwa [Real.sq_sqrt (by positivity)] at h
        have hid : Real.cosh w ^ 2 - 1 = Real.sinh w ^ 2 := by
          linarith [Real.cosh_sq_sub_sinh_sq w]
        linarith [h1, hid, show (-z.re / z.im) ^ 2 = (z.re / z.im) ^ 2 by ring]
      have hdiv_nn : 0 ≤ -z.re / z.im := div_nonneg (neg_nonneg.2 (hqP_re z hzP)) z.im_pos.le
      have hs_pos : 0 < Real.sinh w := Real.sinh_pos_iff.2 hw
      rw [mul_comm]
      exact (div_eq_iff z.im_pos.ne').1 (by nlinarith)
    have hz_re_neg : z.re < 0 := by
      have hs_pos : 0 < Real.sinh w := Real.sinh_pos_iff.2 hw
      have hneg : 0 < -z.re := by rw [hz_cone]; exact mul_pos z.im_pos hs_pos
      linarith
    have hz_eq_v₀ : z = v₀' := by
      by_contra hne_v₀
      have hne_re : z.re ≠ v₀'.re := by
        intro hre
        have him : z.im = v₀'.im := by
          have hmul : z.im * Real.sinh w = v₀'.im * Real.sinh w := by linarith
          exact mul_right_cancel₀ (Real.sinh_pos_iff.2 hw).ne' hmul
        exact hne_v₀ (UpperHalfPlane.ext_re_im hre him)
      have hs_pos : 0 < Real.sinh w := Real.sinh_pos_iff.2 hw
      have hc_pos : 0 < Real.cosh w := Real.cosh_pos w
      set t_z := -z.re * Real.cosh w / Real.sinh w
      have ht_pos : 0 < t_z := div_pos (mul_pos (neg_pos.2 hz_re_neg) hc_pos) hs_pos
      set g_z := perpSemicircle (t_z * Real.cosh w / Real.sinh w) (t_z / Real.sinh w)
      have hv₀_R : v₀' ∈ rightHalfPlane g_z :=
        mem_rightHalfPlane_perpSemicircle_of_cone_vertex hw hv₀_cone hne_re hz_re_neg
      have hv₁_R : v₁' ∈ rightHalfPlane g_z :=
        mem_rightHalfPlane_perpSemicircle_of_re_zero hw ht_pos hv₁_re
      have hv₂_R : v₂' ∈ rightHalfPlane g_z :=
        mem_rightHalfPlane_perpSemicircle_of_re_zero hw ht_pos hv₂_re
      have htri_R : UpperHalfPlane.triangle v₀' v₁' v₂' ⊆ rightHalfPlane g_z :=
        triangle_subset_of_geodesicallyConvex hv01' hv2'_not_01
          (fun _ hx _ hy ↦ rightHalfPlane_geodesicallyConvex g_z hx hy) hv₀_R hv₁_R hv₂_R
      have hz_R : z ∈ rightHalfPlane g_z := htri_R (hqP_tri ▸ hzP)
      have hz_on : z ∈ Set.range (geodesicLine g_z) := by
        have hz_on' : z ∈ Set.range (geodesicLine (perpSemicircle
            ((-z.re * Real.cosh w / Real.sinh w) * Real.cosh w / Real.sinh w)
            ((-z.re * Real.cosh w / Real.sinh w) / Real.sinh w))) := by
          rw [mem_range_perpSemicircle_iff _ (div_pos ht_pos hs_pos)]
          have him_sq : z.im ^ 2 = z.re ^ 2 / Real.sinh w ^ 2 := by
            have h1 : (z.im * Real.sinh w) ^ 2 = (-z.re) ^ 2 := congrArg (· ^ 2) hz_cone.symm
            exact eq_div_of_mul_eq (pow_ne_zero 2 hs_pos.ne') (by linarith)
          have hsub : z.re + (-z.re * Real.cosh w / Real.sinh w) * Real.cosh w / Real.sinh w =
              -z.re / Real.sinh w ^ 2 := by
            have hs0 : Real.sinh w ≠ 0 := hs_pos.ne'
            have hch : Real.cosh w ^ 2 = 1 + Real.sinh w ^ 2 := by
              linarith [Real.cosh_sq_sub_sinh_sq w]
            field_simp
            rw [hch]
            ring
          have hs0 : Real.sinh w ≠ 0 := hs_pos.ne'
          have hch : Real.cosh w ^ 2 = 1 + Real.sinh w ^ 2 := by
            linarith [Real.cosh_sq_sub_sinh_sq w]
          rw [hsub, him_sq]
          dsimp only [t_z]
          field_simp
          rw [hch]
        exact hz_on'
      exact Set.disjoint_left.1 (disjoint_rightHalfPlane_range_geodesicLine g_z) hz_R hz_on
    exact hz_eq_v₀ ▸ hz
  have hK₁_ne : K₁.Nonempty := (UpperHalfPlane.isConvexBody_iff.1 hK₁_body).2.1.mono
    interior_subset
  have hK₁_cmp : IsCompact K₁ := (UpperHalfPlane.isConvexBody_iff.1 hK₁_body).1
  obtain ⟨z_M, hz_M_mem, hz_M_max⟩ :=
    hK₁_cmp.exists_isMaxOn hK₁_ne continuous_dist_nearestVertical.continuousOn
  set M := dist z_M (nearestVertical z_M)
  have hM_lt : M < w := hdist_strict z_M hz_M_mem
  set M₀ := max M (w / 2)
  have hM₀_pos : 0 < M₀ := lt_max_of_lt_right (half_pos hw)
  have hM₀_lt : M₀ < w := max_lt hM_lt (half_lt_self hw)
  obtain ⟨z_a, hz_a_mem, hz_a_max⟩ :=
    hK₁_cmp.exists_isMaxOn hK₁_ne UpperHalfPlane.continuous_re.continuousOn
  set a : ℝ := z_a.re
  have ha_nonpos : a ≤ 0 := hqP_re z_a (hK₁_sub hz_a_mem)
  let g_a : PSL(2, ℝ) := upperRightHom a
  have htrans_inv : ∀ x : ℝ, (upperRightHom x)⁻¹ = upperRightHom (-x) := fun x ↦ by
    refine inv_eq_of_mul_eq_one_right ?_
    refine eq_of_smul_eq_smul (α := ℍ) fun u ↦ ?_
    rw [mul_smul, upperRightHom_smul, upperRightHom_smul, vadd_neg_vadd, one_smul]
  have hga_supp : UpperHalfPlane.IsSupportingLine g_a K₁ := by
    rw [UpperHalfPlane.isSupportingLine_iff]
    refine ⟨⟨z_a, hz_a_mem, ?_⟩, Or.inl ?_⟩
    · rw [TauCeti.UpperHalfPlane.mem_range_geodesicLine_iff, htrans_inv, upperRightHom_smul,
        UpperHalfPlane.vadd_re, neg_add_cancel]
    · intro z hz
      rw [mem_closure_leftHalfPlane_iff, htrans_inv, upperRightHom_smul, UpperHalfPlane.vadd_re]
      have hle := isMaxOn_iff.1 hz_a_max z hz
      linarith
  have hw_K₁_ga : UpperHalfPlane.widthAlong K₁ g_a ≤ M₀ := by
    have hshift : UpperHalfPlane.widthAlong K₁ g_a =
        UpperHalfPlane.widthAlong (g_a⁻¹ • K₁) 1 := by
      rw [← widthAlong_smul g_a⁻¹ g_a K₁, inv_mul_cancel]
    have h1_supp : UpperHalfPlane.IsSupportingLine (1 : PSL(2, ℝ)) (g_a⁻¹ • K₁) := by
      have h := hga_supp.smul g_a⁻¹
      rwa [inv_mul_cancel] at h
    have hK₁_shift_cmp : IsCompact (g_a⁻¹ • K₁) := by
      simpa [Set.image_smul] using hK₁_cmp.image (isometry_smul ℍ g_a⁻¹).continuous
    rw [hshift, UpperHalfPlane.widthAlong_def]
    refine csSup_le ⟨UpperHalfPlane.lineDist 1 1, ⟨1, h1_supp, rfl⟩⟩ ?_
    rintro _ ⟨g', hg', rfl⟩
    obtain ⟨z', hz'_mem, hz'_range⟩ := (UpperHalfPlane.isSupportingLine_iff.1 hg').1
    obtain ⟨z, hz_mem, rfl⟩ := Set.mem_smul_set.1 hz'_mem
    have hz'_re : (g_a⁻¹ • z).re ≤ 0 := by
      rw [htrans_inv, upperRightHom_smul, UpperHalfPlane.vadd_re]
      linarith [isMaxOn_iff.1 hz_a_max z hz_mem]
    have hz_cone_M₀ : -z.re ≤ z.im * Real.sinh M₀ :=
      (dist_nearestVertical_le_iff hM₀_pos.le (hqP_re z (hK₁_sub hz_mem))).1
        ((isMaxOn_iff.1 hz_M_max z hz_mem).trans (le_max_left M (w / 2)))
    have hz'_cone : -(g_a⁻¹ • z).re ≤ (g_a⁻¹ • z).im * Real.sinh M₀ := by
      rw [htrans_inv, upperRightHom_smul, UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im]
      linarith
    have hdist_nv : dist (nearestVertical (g_a⁻¹ • z)) (g_a⁻¹ • z) ≤ M₀ := by
      rw [dist_comm]
      exact (dist_nearestVertical_le_iff hM₀_pos.le hz'_re).2 hz'_cone
    exact (lineDist_le_dist_of_mem (nearestVertical_mem_range _) hz'_range).trans hdist_nv
  have hw_le : UpperHalfPlane.minimalWidth K₁ ≤ M₀ :=
    (minimalWidth_le_widthAlong g_a hga_supp).trans hw_K₁_ga
  have hw_eq : UpperHalfPlane.minimalWidth K₁ = UpperHalfPlane.minimalWidth K' := by
    rw [← hw_K₀]
    exact minimalWidth_smul q K₀
  linarith

/-! ### Exact Side Length Relation and Theorem 3.1 Counterexample at `w = 4` -/

/-- For a regular hyperbolic triangle `P : CompactConvexPolygon 3` of thickness `w > 0` and
side length `d = dist (P.vertex 0) (P.vertex 1)`, `cosh d = cosh w * cosh (d / 2)`. -/
theorem regular_triangle_cosh_side_eq {P : CompactConvexPolygon 3} {w : ℝ}
    (hreg : IsRegularOddPolygon P w) :
    Real.cosh (dist (P.vertex 0) (P.vertex 1)) =
      Real.cosh w * Real.cosh (dist (P.vertex 0) (P.vertex 1) / 2) := by
  have hord : P.IsOrdinaryReduced w := ((isRegularOddPolygon_iff P w).1 hreg).1
  have hside := ((isRegularOddPolygon_iff P w).1 hreg).2.1
  let d := dist (P.vertex 0) (P.vertex 1)
  have hd02 : dist (P.vertex 0) (P.vertex 2) = d := by
    calc dist (P.vertex 0) (P.vertex 2)
        = dist (P.vertex 2) (P.vertex (2 + 1)) := by
          rw [show (2 : Fin 3) + 1 = 0 by decide, dist_comm]
      _ = d := hside 2
  have hd12 : dist (P.vertex 1) (P.vertex 2) = d := by
    simpa [show (1 : Fin 3) + 1 = 2 by decide] using hside 1
  let t₀ := oppProj P hord 0
  have hopp0 : oppSideIdx 3 0 = 1 := by simp [oppSideIdx_def]
  have hopp01 : oppSideIdx 3 0 + 1 = 2 := by simp [oppSideIdx_def]
  have ht₀_ne0 : t₀ ≠ P.vertex 0 := oppProj_ne_vertex P hord 0
  have ht₀_ne1 : t₀ ≠ P.vertex 1 := by simpa [hopp0] using oppProj_ne_left P hord 0
  have ht₀_ne2 : t₀ ≠ P.vertex 2 := by simpa [hopp01] using oppProj_ne_right P hord 0
  have h90_1 : UpperHalfPlane.interiorAngle t₀ (P.vertex 0) (P.vertex 1) = Real.pi / 2 := by
    have h := interiorAngle_oppProj_left P hord 0
    rwa [hopp0] at h
  have h90_2 : UpperHalfPlane.interiorAngle t₀ (P.vertex 0) (P.vertex 2) = Real.pi / 2 := by
    have h := interiorAngle_oppProj_right P hord 0
    rwa [hopp01] at h
  have hc1 := rightTriangle_cosh_hypotenuse ht₀_ne0 ht₀_ne1 h90_1
  have hc2 := rightTriangle_cosh_hypotenuse ht₀_ne0 ht₀_ne2 h90_2
  have hdist_eq : dist t₀ (P.vertex 1) = dist t₀ (P.vertex 2) := by
    have hc0 : Real.cosh (dist t₀ (P.vertex 0)) ≠ 0 := (Real.cosh_pos _).ne'
    have hcosh : Real.cosh (dist t₀ (P.vertex 1)) = Real.cosh (dist t₀ (P.vertex 2)) := by
      apply mul_left_cancel₀ hc0
      rw [← hc1, ← hc2, hd02]
    have h1 := Real.cosh_le_cosh.1 hcosh.le
    have h2 := Real.cosh_le_cosh.1 hcosh.ge
    rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h1 h2
    exact le_antisymm h1 h2
  have hseg : t₀ ∈ geodesicSegment (P.vertex 1) (P.vertex 2) := by
    have hs := oppProj_mem_side P hord 0
    rwa [P.side_def, hopp01, hopp0] at hs
  obtain ⟨s, hs, hline⟩ := (mem_geodesicSegment_iff (P.vertex 1) (P.vertex 2) t₀).1 hseg
  have hd_t1 : dist t₀ (P.vertex 1) = s := by
    rw [dist_comm, ← hline]
    conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero (P.vertex 1) (P.vertex 2)]
    rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hs.1]
  have hd_t2 : dist t₀ (P.vertex 2) = dist (P.vertex 1) (P.vertex 2) - s := by
    rw [← hline]
    conv_lhs => arg 2; rw [← geodesicLine_geodesicBetween_dist (P.vertex 1) (P.vertex 2)]
    rw [dist_geodesicLine, abs_of_nonpos (sub_nonpos.2 hs.2), neg_sub]
  have hs_half : s = d / 2 := by linarith
  have hd_t1_half : dist t₀ (P.vertex 1) = d / 2 := by linarith
  have hdt0 : dist t₀ (P.vertex 0) = w := by rw [dist_comm]; exact dist_vertex_oppProj P hord 0
  rw [← hdt0, ← hd_t1_half]
  exact hc1

/-- Explicit counterexample to the claimed hyperbolic reduced-polygon upper diameter bound: the
regular hyperbolic triangle `P : CompactConvexPolygon 3` of thickness `w = 4` is an ordinary reduced
polygon and a hyperbolic reduced convex body of minimal width `4`, yet
`Metric.diam P.carrier > arcosh (cosh 4 * √(1 + √2 / 2 * sinh 4))`. -/
theorem regular_triangle_counterexample :
    ∃ P : CompactConvexPolygon 3,
      P.IsOrdinaryReduced 4 ∧
      UpperHalfPlane.IsConvexBody P.carrier ∧
      UpperHalfPlane.IsReduced P.carrier ∧
      UpperHalfPlane.minimalWidth P.carrier = 4 ∧
      Real.arcosh (Real.cosh 4 * Real.sqrt (1 + Real.sqrt 2 / 2 * Real.sinh 4)) <
        Metric.diam P.carrier := by
  obtain ⟨P, hreg⟩ := exists_isRegularOddPolygon (n := 3) (by decide) (by decide)
    (by norm_num : (0 : ℝ) < 4)
  have hord : P.IsOrdinaryReduced 4 := ((isRegularOddPolygon_iff P 4).1 hreg).1
  refine ⟨P, hord, compactConvexPolygon_isConvexBody P, regular_triangle_isReduced hreg,
    hreg.minimalWidth_eq, ?_⟩
  let d := dist (P.vertex 0) (P.vertex 1)
  have hd_eq := regular_triangle_cosh_side_eq hreg
  have hcosh_d : Real.cosh d = 2 * Real.cosh (d / 2) ^ 2 - 1 := by
    have h2 := Real.cosh_two_mul (d / 2)
    rw [two_mul, add_halves] at h2
    linarith [Real.cosh_sq_sub_sinh_sq (d / 2)]
  have hhalf_gt : Real.cosh (4 : ℝ) / 2 < Real.cosh (d / 2) := by
    have hx_pos : 0 < Real.cosh (d / 2) := Real.cosh_pos _
    have hmul : Real.cosh (d / 2) * (2 * Real.cosh (d / 2) - Real.cosh 4) = 1 := by
      linarith
    have h2x_pos : 0 < 2 * Real.cosh (d / 2) - Real.cosh 4 := by nlinarith
    linarith
  have hcosh_d_gt : Real.cosh (4 : ℝ) ^ 2 / 2 < Real.cosh d := by
    have hc4 : 0 < Real.cosh (4 : ℝ) := Real.cosh_pos 4
    nlinarith [hd_eq, hhalf_gt]
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hexp4 : (16 : ℝ) < Real.exp 4 := by
    have hpow : (2 : ℝ) ^ 4 < Real.exp 1 ^ 4 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    norm_num at hpow
    exact hpow
  have hcosh4_gt : (8 : ℝ) < Real.cosh 4 := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-4 : ℝ)]
  have hsinh_lt_cosh : Real.sinh 4 < Real.cosh 4 := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-4 : ℝ)]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsinh4_pos : 0 < Real.sinh 4 := Real.sinh_pos_iff.2 (by norm_num)
  have hcosh4_pos : 0 < Real.cosh 4 := Real.cosh_pos 4
  have hrad_le : 1 + Real.sqrt 2 / 2 * Real.sinh 4 ≤ Real.cosh 4 ^ 2 / 4 := by
    have h1 : Real.sqrt 2 / 2 * Real.sinh 4 < 1 * Real.cosh 4 := by
      exact mul_lt_mul' (by linarith) hsinh_lt_cosh hsinh4_pos.le (by norm_num)
    have h2 : 1 + Real.cosh 4 ≤ Real.cosh 4 ^ 2 / 4 := by
      nlinarith [sq_nonneg (Real.cosh 4 - 8)]
    linarith
  have hrad_nonneg : 0 ≤ 1 + Real.sqrt 2 / 2 * Real.sinh 4 := by positivity
  have hsqrt_le : Real.sqrt (1 + Real.sqrt 2 / 2 * Real.sinh 4) ≤ Real.cosh 4 / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith
  have hprod_lt :
      Real.cosh 4 * Real.sqrt (1 + Real.sqrt 2 / 2 * Real.sinh 4) < Real.cosh d := by
    have h1 : Real.cosh 4 * Real.sqrt (1 + Real.sqrt 2 / 2 * Real.sinh 4) ≤
        Real.cosh 4 ^ 2 / 2 := by
      nlinarith
    exact lt_of_le_of_lt h1 hcosh_d_gt
  have hprod_gt_one : 1 < Real.cosh 4 * Real.sqrt (1 + Real.sqrt 2 / 2 * Real.sinh 4) := by
    have h1 : 1 ≤ Real.sqrt (1 + Real.sqrt 2 / 2 * Real.sinh 4) :=
      Real.one_le_sqrt.2
        (by linarith [mul_nonneg (by positivity : 0 ≤ Real.sqrt 2 / 2) hsinh4_pos.le])
    nlinarith
  have harcosh_lt_d :
      Real.arcosh (Real.cosh 4 * Real.sqrt (1 + Real.sqrt 2 / 2 * Real.sinh 4)) < d := by
    have hd_nn : 0 ≤ d := dist_nonneg
    rw [← Real.arcosh_cosh hd_nn]
    exact (Real.arcosh_lt_arcosh (by linarith) (Real.cosh_pos d)).2 hprod_lt
  have hd_le_diam : d ≤ Metric.diam P.carrier :=
    Metric.dist_le_diam_of_mem P.isCompact_carrier.isBounded
      (P.vertex_mem_carrier 0) (P.vertex_mem_carrier 1)
  exact lt_of_lt_of_le harcosh_lt_d hd_le_diam

/-- Refutation of the claimed upper diameter bound for ordinary reduced hyperbolic polygons: the
universal inequality `diam(P) < arcosh (cosh w * √(1 + √2 / 2 * sinh w))` fails even for an
ordinary reduced hyperbolic triangle (`n = 3`) that is a reduced convex body of minimal width
`w = 4`. -/
theorem not_theorem_3_1_upper_bound :
    ¬ (∀ (n : ℕ) [NeZero n] (P : CompactConvexPolygon n) (w : ℝ),
      P.IsOrdinaryReduced w → UpperHalfPlane.IsReduced P.carrier →
      UpperHalfPlane.minimalWidth P.carrier = w →
      Metric.diam P.carrier <
        Real.arcosh (Real.cosh w * Real.sqrt (1 + Real.sqrt 2 / 2 * Real.sinh w))) := by
  intro hall
  obtain ⟨P, hord, _, hred, hmw, hgt⟩ := regular_triangle_counterexample
  exact absurd (hall 3 P 4 hord hred hmw) (not_lt.2 hgt.le)

end Papers.arxiv_2403_11360
