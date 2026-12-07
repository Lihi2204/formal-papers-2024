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

public import Papers.arxiv_2403_11360.Defs
import TauCeti.Analysis.Complex.UpperHalfPlane.Triangle
import TauCeti.Analysis.Complex.UpperHalfPlane.Triangle.Convex

/-!
# Lower Diameter Bound and Butterfly Covering of Ordinary Reduced Polygons

Formalizes the unconditional lower bound of Theorem 3.1 and
Lemma 3.2 of Ádám Sagmeister, *On the area of ordinary hyperbolic
reduced polygons* (`arXiv:2403.11360v2`, lines 140–180), proving that `w < diam(P)` and that the
`n` butterflies `B_i` lie inside `P.carrier` and cover `P.carrier`. (The upper diameter bound in
Theorem 3.1 is false for `w ≥ 2` and is refuted in `Theorem3_1Refutation.lean`.)

## Main declarations

* `Papers.arxiv_2403_11360.diameter_lower_bound`: unconditional strict lower bound
  `w < Metric.diam P.carrier` from Theorem 3.1.
* `Papers.arxiv_2403_11360.butterfly_subset_carrier`,
  `Papers.arxiv_2403_11360.carrier_eq_iUnion_butterfly`: Lemma 3.2,
  covering `P.carrier` by the `n` butterflies `B_i`.

## Source correspondence

* `main.tex` (v1), Section 3, Theorem 3.1
  (`\label{thm:diameterbound}`, lines 144–149, lower bound) and Lemma 3.2
  (`\label{lemma:butterflies}`, lines 163–180).

## Formalization Notes

* The upper diameter bound in `main.tex` (v1), Theorem 3.1 (`\label{thm:diameterbound}`, lines
  144–149) fails for equilateral hyperbolic triangles of thickness `w = 4` (refuted in
  `Theorem3_1Refutation.lean`).
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti (pslS pslS_mul_self)
open TauCeti.UpperHalfPlane TauCeti.UpperHalfPlane.CompactConvexPolygon
open scoped MatrixGroups Real Pointwise

namespace Papers.arxiv_2403_11360

/-! ### Theorem 3.1 (Lower Bound): `w < diam(P)` -/

/-- Unconditional strict lower bound `w < diam(P)` on the diameter of an ordinary reduced
hyperbolic polygon of thickness `w` (`main.tex`, Theorem 3.1). -/
theorem diameter_lower_bound {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) : w < Metric.diam P.carrier :=
  h.width_lt_diam

/-! ### Geometric Helper Lemmas for Diagonals and Butterflies -/

private lemma halfPlane_trichotomy (g : PSL(2, ℝ)) (z : ℍ) :
    z ∈ leftHalfPlane g ∨ z ∈ Set.range (geodesicLine g) ∨ z ∈ rightHalfPlane g := by
  rcases lt_trichotomy (g⁻¹ • z).re 0 with hlt | heq | hgt
  · exact Or.inl ((mem_leftHalfPlane_iff g z).2 hlt)
  · exact Or.inr (Or.inl ((mem_range_geodesicLine_iff g z).2 heq))
  · exact Or.inr (Or.inr ((mem_rightHalfPlane_iff g z).2 hgt))

private lemma mod_odd_eq {a N : ℕ} (ha : a < 2 * N) :
    (a % N = a ∧ a < N) ∨ (a % N = a - N ∧ N ≤ a) := by
  rcases lt_or_ge a N with hlt | hge
  · exact Or.inl ⟨Nat.mod_eq_of_lt hlt, hlt⟩
  · have hlt2 : a - N < N := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]; exact Or.inr ⟨rfl, hge⟩

private lemma oppSideIdx_ne_self {n : ℕ} [NeZero n] (h3 : 3 ≤ n) (hn : Odd n) (i : Fin n) :
    oppSideIdx n i ≠ i := by
  obtain ⟨m, rfl⟩ := hn
  have hm : 1 ≤ m := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  intro heq; have hi := i.isLt; have hval := congrArg Fin.val heq
  simp only [oppSideIdx_def, Fin.val_add, hdiv] at hval
  rcases mod_odd_eq (by omega : i.val + m < 2 * (2 * m + 1)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma oppSideIdx_add_one_ne_self {n : ℕ} [NeZero n] (h3 : 3 ≤ n) (hn : Odd n) (i : Fin n) :
    oppSideIdx n i + 1 ≠ i := by
  obtain ⟨m, rfl⟩ := hn
  have hm : 1 ≤ m := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have h1 : (1 : Fin (2 * m + 1)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  intro heq; have hi := i.isLt; have hval := congrArg Fin.val heq
  simp only [oppSideIdx_def, Fin.val_add, hdiv, h1] at hval
  rcases mod_odd_eq (by omega : i.val + m < 2 * (2 * m + 1)) with ⟨ha, _⟩ | ⟨ha, _⟩
  · rw [ha] at hval
    rcases mod_odd_eq (by omega : i.val + m + 1 < 2 * (2 * m + 1)) with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
      omega
  · rw [ha] at hval
    rcases mod_odd_eq (by omega : i.val + m - (2 * m + 1) + 1 < 2 * (2 * m + 1)) with
      ⟨hb, _⟩ | ⟨hb, _⟩ <;> omega

private lemma oppSideIdx_add_one_invol {n : ℕ} [NeZero n] (hn : Odd n) (i : Fin n) :
    oppSideIdx n (oppSideIdx n i + 1) + 1 = i + 1 := by
  rw [oppSideIdx_oppSideIdx_add_one hn i]

private lemma triangle_subset_carrier {n : ℕ} [NeZero n] (P : CompactConvexPolygon n)
    {A B C : ℍ} (hA : A ∈ P.carrier) (hB : B ∈ P.carrier) (hC : C ∈ P.carrier)
    (hAB : A ≠ B) (hnot : C ∉ Set.range (geodesicLine (geodesicBetween A B))) :
    UpperHalfPlane.triangle A B C ⊆ P.carrier := fun _ hz ↦
  (P.mem_carrier_iff _).2 fun k ↦
    TauCeti.UpperHalfPlane.triangle_subset_closure_leftHalfPlane hAB hnot
      ((P.mem_carrier_iff A).1 hA k) ((P.mem_carrier_iff B).1 hB k)
      ((P.mem_carrier_iff C).1 hC k) hz

private lemma geodesicBetween_vertex_diagInter_eq {n : ℕ} [NeZero n]
    (P : CompactConvexPolygon n) {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) :
    geodesicBetween (P.vertex i) (diagInter P h i) =
      geodesicBetween (P.vertex i) (oppProj P h i) := by
  obtain ⟨t, ht, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_leftSeg P h i)
  have hd : dist (P.vertex i) (diagInter P h i) = t := by
    rw [← geodesicLine_geodesicBetween_zero (P.vertex i) (oppProj P h i), ← hline,
      dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg ht.1]
  refine (eq_geodesicBetween_of_geodesicLine_eq (diagInter_ne_endpoints P h i).1.symm
    (geodesicLine_geodesicBetween_zero _ _) ?_).symm
  rw [hd]; exact hline

private lemma geodesicBetween_oppVertex_diagInter_eq {n : ℕ} [NeZero n]
    (P : CompactConvexPolygon n) {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) :
    geodesicBetween (P.vertex (oppSideIdx n i + 1)) (diagInter P h i) =
      geodesicBetween (P.vertex (oppSideIdx n i + 1)) (oppProj P h (oppSideIdx n i + 1)) := by
  let j := oppSideIdx n i + 1
  obtain ⟨t, ht, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_rightSeg P h i)
  have hd : dist (P.vertex j) (diagInter P h i) = t := by
    rw [← geodesicLine_geodesicBetween_zero (P.vertex j) (oppProj P h j), ← hline,
      dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg ht.1]
  refine (eq_geodesicBetween_of_geodesicLine_eq (diagInter_ne_endpoints P h i).2.2.1.symm
    (geodesicLine_geodesicBetween_zero _ _) ?_).symm
  rw [hd]; exact hline

private lemma oppProj_mem_leftHalfPlane_oppNextProjLine {n : ℕ} [NeZero n]
    (P : CompactConvexPolygon n) {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) :
    oppProj P h i ∈
      leftHalfPlane (geodesicBetween (P.vertex (oppSideIdx n i + 1))
        (oppProj P h (oppSideIdx n i + 1))) := by
  let j := oppSideIdx n i + 1
  let g₁ := geodesicBetween (P.vertex i) (oppProj P h i)
  let g₂ := geodesicBetween (P.vertex j) (oppProj P h j)
  obtain ⟨s, hs, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_leftSeg P h i)
  have hs_pos : 0 < s := lt_of_le_of_ne hs.1 fun h0 ↦
    (diagInter_ne_endpoints P h i).1
      ((geodesicLine_geodesicBetween_zero _ _).symm.trans (h0 ▸ hline)).symm
  have hs_lt : s < dist (P.vertex i) (oppProj P h i) := lt_of_le_of_ne hs.2 fun htop ↦
    (diagInter_ne_endpoints P h i).2.1
      ((geodesicLine_geodesicBetween_dist _ _).symm.trans (htop ▸ hline)).symm
  have hp_on_g₁ : diagInter P h i ∈ Set.range (geodesicLine g₁) := ⟨s, hline⟩
  have hp_on_g₂ : diagInter P h i ∈ Set.range (geodesicLine g₂) :=
    geodesicSegment_subset_range_geodesicLine _ _ (diagInter_mem_rightSeg P h i)
  have hvi_right : P.vertex i ∈ rightHalfPlane g₂ := vertex_mem_rightHalfPlane_oppNextProjLine P h i
  have hne_range : Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine g₂) := by
    intro hr
    have h_left_swap : P.vertex i ∈ leftHalfPlane (g₂ * pslS) := by
      rw [leftHalfPlane_mul_pslS]; exact hvi_right
    have h_on_swap : P.vertex i ∈ Set.range (geodesicLine (g₂ * pslS)) := by
      rw [range_geodesicLine_mul_pslS, ← hr]
      exact mem_range_geodesicLine_geodesicBetween_left _ _
    exact notMem_range_geodesicLine_of_mem_leftHalfPlane h_left_swap h_on_swap
  rcases halfPlane_trichotomy g₂ (oppProj P h i) with hl | hrg | hr
  · exact hl
  · exact absurd (range_geodesicLine_eq_of_mem (diagInter_ne_endpoints P h i).2.1
      hp_on_g₁ (mem_range_geodesicLine_geodesicBetween_right _ _) hp_on_g₂ hrg) hne_range
  · have h_right_p : geodesicLine g₁ s ∈ rightHalfPlane g₂ := by
      rw [← leftHalfPlane_mul_pslS]
      refine geodesicLine_mem_leftHalfPlane_of_mem_closure hs_pos hs_lt ?_ ?_ ?_
      · rw [leftHalfPlane_mul_pslS, geodesicLine_geodesicBetween_zero]
        exact subset_closure hvi_right
      · rw [leftHalfPlane_mul_pslS, geodesicLine_geodesicBetween_dist]; exact subset_closure hr
      · rw [range_geodesicLine_mul_pslS]; exact hne_range
    rw [hline] at h_right_p
    have h_left_swap : diagInter P h i ∈ leftHalfPlane (g₂ * pslS) := by
      rw [leftHalfPlane_mul_pslS]; exact h_right_p
    have h_on_swap : diagInter P h i ∈ Set.range (geodesicLine (g₂ * pslS)) := by
      rw [range_geodesicLine_mul_pslS]; exact hp_on_g₂
    exact absurd h_on_swap (notMem_range_geodesicLine_of_mem_leftHalfPlane h_left_swap)

/-! ### Lemma 3.2: Butterfly Decomposition -/

/-- Each butterfly `B_i` is contained in `P.carrier` (`main.tex`, Lemma 3.2, line 172). -/
theorem butterfly_subset_carrier {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) : butterfly P h i ⊆ P.carrier := by
  let j := oppSideIdx n i + 1
  rw [butterfly_def]
  refine Set.union_subset ?_ ?_
  · refine triangle_subset_carrier P (P.vertex_mem_carrier i) (diagInter_mem_carrier P h i)
      (oppProj_mem_carrier P h j) (diagInter_ne_endpoints P h i).1.symm ?_
    rw [geodesicBetween_vertex_diagInter_eq]
    have hleft_swap : oppProj P h j ∈
        leftHalfPlane (geodesicBetween (P.vertex i) (oppProj P h i) * pslS) := by
      rw [leftHalfPlane_mul_pslS]; exact oppProj_next_mem_rightHalfPlane_projLine P h i
    rw [← range_geodesicLine_mul_pslS]
    exact notMem_range_geodesicLine_of_mem_leftHalfPlane hleft_swap
  · refine triangle_subset_carrier P (P.vertex_mem_carrier j) (diagInter_mem_carrier P h i)
      (oppProj_mem_carrier P h i) (diagInter_ne_endpoints P h i).2.2.1.symm ?_
    rw [geodesicBetween_oppVertex_diagInter_eq]
    exact notMem_range_geodesicLine_of_mem_leftHalfPlane
      (oppProj_mem_leftHalfPlane_oppNextProjLine P h i)

private lemma mem_leftSeg_of_mem_carrier_of_mem_range {n : ℕ} [NeZero n]
    (P : CompactConvexPolygon n) {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) {x : ℍ}
    (hxP : x ∈ P.carrier)
    (hx_range : x ∈ Set.range (geodesicLine (geodesicBetween (P.vertex i) (oppProj P h i)))) :
    x ∈ geodesicSegment (P.vertex i) (oppProj P h i) := by
  let g₁ := geodesicBetween (P.vertex i) (oppProj P h i)
  obtain ⟨s₀, hs₀⟩ := hx_range
  rw [mem_geodesicSegment_iff]
  refine ⟨s₀, ⟨?_, ?_⟩, hs₀⟩
  · by_contra! hlt
    have hs₀_ne : s₀ ≠ 0 := by rintro rfl; linarith
    have h_i1 : geodesicLine g₁ s₀ ∈
        rightHalfPlane (geodesicBetween (P.vertex i) (P.vertex (i + 1))) := by
      have hd_left : geodesicLine g₁ (dist (P.vertex i) (oppProj P h i)) ∈
          leftHalfPlane (geodesicBetween (P.vertex i) (P.vertex (i + 1))) := by
        rw [geodesicLine_geodesicBetween_dist]
        exact oppProj_mem_leftHalfPlane_side P h (oppSideIdx_ne_self P.three_le h.odd i).symm
      have h_not_cl : geodesicLine g₁ s₀ ∉
          closure (leftHalfPlane (geodesicBetween (P.vertex i) (P.vertex (i + 1)))) := by
        intro hcl
        have h_range_ne : Set.range (geodesicLine g₁) ≠
            Set.range (geodesicLine (geodesicBetween (P.vertex i) (P.vertex (i + 1)))) := fun hreq ↦
          notMem_range_geodesicLine_of_mem_leftHalfPlane hd_left
            (hreq ▸ ⟨dist (P.vertex i) (oppProj P h i), rfl⟩)
        have h0_left_i1 := geodesicLine_mem_leftHalfPlane_of_mem_closure
          (lt_of_le_of_ne hlt.le hs₀_ne) (dist_pos.2 (oppProj_ne_vertex P h i).symm)
          hcl (subset_closure hd_left) h_range_ne
        exact notMem_range_geodesicLine_of_mem_leftHalfPlane h0_left_i1
          (by rw [geodesicLine_geodesicBetween_zero]
              exact mem_range_geodesicLine_geodesicBetween_left _ _)
      rw [closure_leftHalfPlane, Set.mem_union, not_or] at h_not_cl
      rcases halfPlane_trichotomy
          (geodesicBetween (P.vertex i) (P.vertex (i + 1)))
          (geodesicLine g₁ s₀) with hl | hrg | hr
      · exact absurd hl h_not_cl.1
      · exact absurd hrg h_not_cl.2
      · exact hr
    obtain ⟨z, hzR, hzL⟩ := (mem_closure_iff_nhds.1 ((P.mem_carrier_iff _).1 (hs₀ ▸ hxP) i)) _
      ((isOpen_rightHalfPlane _).mem_nhds h_i1)
    linarith [(mem_leftHalfPlane_iff _ z).1 hzL, (mem_rightHalfPlane_iff _ z).1 hzR]
  · by_contra! hgt
    let gOpp := geodesicBetween (P.vertex (oppSideIdx n i)) (P.vertex (oppSideIdx n i + 1))
    have h_0_left : geodesicLine g₁ 0 ∈ leftHalfPlane gOpp := by
      rw [geodesicLine_geodesicBetween_zero]
      exact P.vertex_mem_leftHalfPlane (oppSideIdx n i) i
        (oppSideIdx_ne_self P.three_le h.odd i).symm
        (oppSideIdx_add_one_ne_self P.three_le h.odd i).symm
    have h_range_ne : Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine gOpp) := fun hreq ↦
      (vertex_notMem_oppSideLine P h i)
        (hreq ▸ mem_range_geodesicLine_geodesicBetween_left _ _)
    have hd_left := geodesicLine_mem_leftHalfPlane_of_mem_closure
      (dist_pos.2 (oppProj_ne_vertex P h i).symm) hgt
      (subset_closure h_0_left) ((P.mem_carrier_iff _).1 (hs₀ ▸ hxP) (oppSideIdx n i)) h_range_ne
    exact notMem_range_geodesicLine_of_mem_leftHalfPlane hd_left
      (by rw [geodesicLine_geodesicBetween_dist]; exact oppProj_mem_range_oppSideGeodesic P h i)

private lemma mem_butterfly_of_same_side {n : ℕ} [NeZero n] (P : CompactConvexPolygon n)
    {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) {x : ℍ} (hxP : x ∈ P.carrier) :
    ((x ∈ rightHalfPlane (geodesicBetween (P.vertex i) (oppProj P h i)) ∧
      x ∈ rightHalfPlane (geodesicBetween (P.vertex (oppSideIdx n i + 1))
        (oppProj P h (oppSideIdx n i + 1)))) ∨
     (x ∈ leftHalfPlane (geodesicBetween (P.vertex i) (oppProj P h i)) ∧
      x ∈ leftHalfPlane (geodesicBetween (P.vertex (oppSideIdx n i + 1))
        (oppProj P h (oppSideIdx n i + 1))))) →
    x ∈ butterfly P h i := by
  classical
  let j := oppSideIdx n i + 1
  let g₁ := geodesicBetween (P.vertex i) (oppProj P h i)
  let g₂ := geodesicBetween (P.vertex j) (oppProj P h j)
  rintro (⟨hxR₁, hxR₂⟩ | ⟨hxL₁, hxL₂⟩)
  · rw [butterfly_def]; left; rw [UpperHalfPlane.mem_triangle_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [UpperHalfPlane.closedSide_def, geodesicBetween_vertex_diagInter_eq,
        ite_eq_left_iff.mpr fun hn ↦ absurd (oppProj_next_mem_rightHalfPlane_projLine P h i) hn]
      exact subset_closure hxR₁
    · obtain ⟨t, ht, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_rightSeg P h i)
      have ht_lt : t < dist (P.vertex j) (oppProj P h j) := lt_of_le_of_ne ht.2 fun htop ↦
        (diagInter_ne_endpoints P h i).2.2.2
          ((geodesicLine_geodesicBetween_dist _ _).symm.trans (htop ▸ hline)).symm
      have hgb : geodesicBetween (diagInter P h i) (oppProj P h j) = g₂ * ↑(dilation t) := by
        calc geodesicBetween (diagInter P h i) (oppProj P h j)
            = geodesicBetween (geodesicLine g₂ t)
                (geodesicLine g₂ (dist (P.vertex j) (oppProj P h j))) := by
              rw [hline, geodesicLine_geodesicBetween_dist]
          _ = g₂ * ↑(dilation t) := geodesicBetween_geodesicLine_of_lt g₂ ht_lt
      rw [UpperHalfPlane.closedSide_def, hgb, rightHalfPlane_mul_dilation,
        ite_eq_left_iff.mpr fun hn ↦ absurd (vertex_mem_rightHalfPlane_oppNextProjLine P h i) hn]
      exact subset_closure hxR₂
    · have hj_opp : oppSideIdx n j = i := oppSideIdx_oppSideIdx_add_one h.odd i
      obtain ⟨s, hs, hline⟩ := exists_param_oppProj P h j
      rw [hj_opp] at hs hline
      let gSide := geodesicBetween (P.vertex i) (P.vertex (i + 1))
      have hgb : geodesicBetween (oppProj P h j) (P.vertex i) =
          gSide * ↑(dilation s) * pslS := by
        calc geodesicBetween (oppProj P h j) (P.vertex i)
            = geodesicBetween (geodesicLine gSide s) (geodesicLine gSide 0) := by
              rw [hline, geodesicLine_geodesicBetween_zero]
          _ = geodesicBetween (geodesicLine gSide 0) (geodesicLine gSide s) *
                ↑(dilation (dist (geodesicLine gSide 0) (geodesicLine gSide s))) * pslS :=
              geodesicBetween_swap ((geodesicLine_injective gSide).ne hs.1.ne)
          _ = gSide * ↑(dilation s) * pslS := by
              rw [geodesicBetween_geodesicLine_of_lt gSide hs.1, dilation_zero,
                dist_geodesicLine, zero_sub, abs_neg, abs_of_pos hs.1]
              simp
      have hp_left : diagInter P h i ∈ leftHalfPlane gSide := by
        obtain ⟨u, hu, hline_u⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_leftSeg P h i)
        have hu_pos : 0 < u := lt_of_le_of_ne hu.1 fun h0 ↦
          (diagInter_ne_endpoints P h i).1
            ((geodesicLine_geodesicBetween_zero _ _).symm.trans (h0 ▸ hline_u)).symm
        have hu_lt : u < dist (P.vertex i) (oppProj P h i) := lt_of_le_of_ne hu.2 fun htop ↦
          (diagInter_ne_endpoints P h i).2.1
            ((geodesicLine_geodesicBetween_dist _ _).symm.trans (htop ▸ hline_u)).symm
        have hd_left : geodesicLine g₁ (dist (P.vertex i) (oppProj P h i)) ∈
            leftHalfPlane gSide := by
          rw [geodesicLine_geodesicBetween_dist]
          exact oppProj_mem_leftHalfPlane_side P h (oppSideIdx_ne_self P.three_le h.odd i).symm
        rw [← hline_u]
        exact geodesicLine_mem_leftHalfPlane_of_mem_closure hu_pos hu_lt
          (by rw [geodesicLine_geodesicBetween_zero]; exact P.vertex_mem_closure_leftHalfPlane i i)
          (subset_closure hd_left) fun hreq ↦ notMem_range_geodesicLine_of_mem_leftHalfPlane
            hd_left (hreq ▸ ⟨dist (P.vertex i) (oppProj P h i), rfl⟩)
      rw [UpperHalfPlane.closedSide_def, hgb, rightHalfPlane_mul_pslS, leftHalfPlane_mul_dilation,
        ite_eq_left_iff.mpr fun hn ↦ absurd hp_left hn]
      exact (P.mem_carrier_iff x).1 hxP i
  · rw [butterfly_def]; right; rw [UpperHalfPlane.mem_triangle_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [UpperHalfPlane.closedSide_def, geodesicBetween_oppVertex_diagInter_eq,
        ite_eq_right_iff.mpr fun hr ↦ absurd ((mem_rightHalfPlane_iff g₂ _).1 hr)
          (not_lt.2 ((mem_leftHalfPlane_iff g₂ _).1
            (oppProj_mem_leftHalfPlane_oppNextProjLine P h i)).le)]
      exact subset_closure hxL₂
    · obtain ⟨t, ht, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_leftSeg P h i)
      have ht_lt : t < dist (P.vertex i) (oppProj P h i) := lt_of_le_of_ne ht.2 fun htop ↦
        (diagInter_ne_endpoints P h i).2.1
          ((geodesicLine_geodesicBetween_dist _ _).symm.trans (htop ▸ hline)).symm
      have hgb : geodesicBetween (diagInter P h i) (oppProj P h i) = g₁ * ↑(dilation t) := by
        calc geodesicBetween (diagInter P h i) (oppProj P h i)
            = geodesicBetween (geodesicLine g₁ t)
                (geodesicLine g₁ (dist (P.vertex i) (oppProj P h i))) := by
              rw [hline, geodesicLine_geodesicBetween_dist]
          _ = g₁ * ↑(dilation t) := geodesicBetween_geodesicLine_of_lt g₁ ht_lt
      rw [UpperHalfPlane.closedSide_def, hgb, rightHalfPlane_mul_dilation,
        leftHalfPlane_mul_dilation,
        ite_eq_right_iff.mpr fun hr ↦ absurd ((mem_rightHalfPlane_iff g₁ _).1 hr)
          (not_lt.2 ((mem_leftHalfPlane_iff g₁ _).1
            (oppVertex_next_mem_leftHalfPlane_projLine P h i)).le)]
      exact subset_closure hxL₁
    · obtain ⟨s, hs, hline⟩ := exists_param_oppProj P h i
      let gSide := geodesicBetween (P.vertex (oppSideIdx n i)) (P.vertex j)
      have hgb : geodesicBetween (oppProj P h i) (P.vertex j) = gSide * ↑(dilation s) := by
        calc geodesicBetween (oppProj P h i) (P.vertex j)
            = geodesicBetween (geodesicLine gSide s)
                (geodesicLine gSide (dist (P.vertex (oppSideIdx n i)) (P.vertex j))) := by
              rw [hline, geodesicLine_geodesicBetween_dist]
          _ = gSide * ↑(dilation s) := geodesicBetween_geodesicLine_of_lt gSide hs.2
      have hp_left : diagInter P h i ∈ leftHalfPlane gSide := by
        obtain ⟨u, hu, hline_u⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_leftSeg P h i)
        have hu_pos : 0 < u := lt_of_le_of_ne hu.1 fun h0 ↦
          (diagInter_ne_endpoints P h i).1
            ((geodesicLine_geodesicBetween_zero _ _).symm.trans (h0 ▸ hline_u)).symm
        have hu_lt : u < dist (P.vertex i) (oppProj P h i) := lt_of_le_of_ne hu.2 fun htop ↦
          (diagInter_ne_endpoints P h i).2.1
            ((geodesicLine_geodesicBetween_dist _ _).symm.trans (htop ▸ hline_u)).symm
        have h0_left : geodesicLine g₁ 0 ∈ leftHalfPlane gSide := by
          rw [geodesicLine_geodesicBetween_zero]
          exact P.vertex_mem_leftHalfPlane (oppSideIdx n i) i
            (oppSideIdx_ne_self P.three_le h.odd i).symm
            (oppSideIdx_add_one_ne_self P.three_le h.odd i).symm
        rw [← hline_u]
        exact geodesicLine_mem_leftHalfPlane_of_mem_closure
          hu_pos hu_lt
          (subset_closure h0_left)
          (by rw [geodesicLine_geodesicBetween_dist]
              exact (P.mem_carrier_iff _).1
                (P.side_subset_carrier (oppSideIdx n i) (oppProj_mem_side P h i))
                (oppSideIdx n i))
          fun hreq ↦ (vertex_notMem_oppSideLine P h i)
            (hreq ▸ mem_range_geodesicLine_geodesicBetween_left _ _)
      rw [UpperHalfPlane.closedSide_def, hgb, rightHalfPlane_mul_dilation,
        leftHalfPlane_mul_dilation,
        ite_eq_right_iff.mpr fun hr ↦ absurd ((mem_rightHalfPlane_iff gSide _).1 hr)
          (not_lt.2 ((mem_leftHalfPlane_iff gSide _).1 hp_left).le)]
      exact (P.mem_carrier_iff x).1 hxP (oppSideIdx n i)

/-- Every ordinary reduced hyperbolic `n`-gon is covered by the union of its `n` butterflies
(`main.tex`, Lemma 3.2). -/
theorem carrier_eq_iUnion_butterfly {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) : P.carrier = ⋃ i : Fin n, butterfly P h i := by
  apply Set.Subset.antisymm _ (Set.iUnion_subset (butterfly_subset_carrier P h))
  intro x hxP
  by_cases hon : ∃ i : Fin n,
      x ∈ Set.range (geodesicLine (geodesicBetween (P.vertex i) (oppProj P h i)))
  · obtain ⟨i, hx_range⟩ := hon
    obtain ⟨s, hs, hline_s⟩ :=
      (mem_geodesicSegment_iff _ _ _).1 (mem_leftSeg_of_mem_carrier_of_mem_range P h i hxP hx_range)
    obtain ⟨s₀, hs₀, hline_s₀⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_leftSeg P h i)
    rw [Set.mem_iUnion]
    refine ⟨i, ?_⟩
    rw [butterfly_def]
    rcases le_or_gt s s₀ with hle | hgt
    · left
      have hx_in : x ∈ geodesicSegment (P.vertex i) (diagInter P h i) := by
        rw [← geodesicLine_geodesicBetween_zero (P.vertex i) (oppProj P h i), ← hline_s₀,
          geodesicSegment_geodesicLine, Set.uIcc_of_le hs₀.1]
        exact ⟨s, ⟨hs.1, hle⟩, hline_s⟩
      exact TauCeti.UpperHalfPlane.geodesicSegment_subset_triangle
        (UpperHalfPlane.left_mem_triangle _ _ _)
        (by rw [UpperHalfPlane.triangle_swap_left]; exact UpperHalfPlane.left_mem_triangle _ _ _)
        hx_in
    · right
      have hx_in : x ∈ geodesicSegment (diagInter P h i) (oppProj P h i) := by
        rw [← geodesicLine_geodesicBetween_dist (P.vertex i) (oppProj P h i), ← hline_s₀,
          geodesicSegment_geodesicLine, Set.uIcc_of_le hs₀.2]
        exact ⟨s, ⟨hgt.le, hs.2⟩, hline_s⟩
      exact TauCeti.UpperHalfPlane.geodesicSegment_subset_triangle
        (by rw [UpperHalfPlane.triangle_swap_left]; exact UpperHalfPlane.left_mem_triangle _ _ _)
        (by rw [UpperHalfPlane.triangle_reverse]; exact UpperHalfPlane.left_mem_triangle _ _ _)
        hx_in
  · have hon' : ∀ i : Fin n,
        x ∉ Set.range (geodesicLine (geodesicBetween (P.vertex i) (oppProj P h i))) :=
      fun i hi ↦ hon ⟨i, hi⟩
    by_contra hnot_mem
    rw [Set.mem_iUnion, not_exists] at hnot_mem
    have hside_not : ∀ k : Fin n,
        x ∈ rightHalfPlane (geodesicBetween (P.vertex k) (oppProj P h k)) ↔
          x ∉ leftHalfPlane (geodesicBetween (P.vertex k) (oppProj P h k)) := by
      intro k
      refine ⟨fun hr hl ↦ ?_, fun hnl ↦ ?_⟩
      · linarith [(mem_leftHalfPlane_iff _ x).1 hl, (mem_rightHalfPlane_iff _ x).1 hr]
      · rcases halfPlane_trichotomy
            (geodesicBetween (P.vertex k) (oppProj P h k)) x with hl | hrg | hr
        · exact absurd hl hnl
        · exact absurd hrg (hon' k)
        · exact hr
    have hopp : ∀ i : Fin n,
        (x ∈ leftHalfPlane (geodesicBetween (P.vertex i) (oppProj P h i))) ↔
          ¬ (x ∈ leftHalfPlane (geodesicBetween (P.vertex (oppSideIdx n i + 1))
            (oppProj P h (oppSideIdx n i + 1)))) := by
      intro i
      refine ⟨fun hli hlj ↦ hnot_mem i (mem_butterfly_of_same_side P h i hxP (Or.inr ⟨hli, hlj⟩)),
        fun hnli ↦ ?_⟩
      by_contra hnlj
      exact hnot_mem i (mem_butterfly_of_same_side P h i hxP
        (Or.inl ⟨(hside_not i).2 hnlj, (hside_not (oppSideIdx n i + 1)).2 hnli⟩))
    have hstep : ∀ i : Fin n,
        (x ∈ leftHalfPlane (geodesicBetween (P.vertex i) (oppProj P h i))) ↔
          (x ∈ leftHalfPlane (geodesicBetween (P.vertex (i + 1)) (oppProj P h (i + 1)))) := by
      intro i
      have h1 := hopp i
      have h2 := hopp (oppSideIdx n i + 1)
      rw [oppSideIdx_add_one_invol h.odd i] at h2
      tauto
    have hall : ∀ k : ℕ,
        (x ∈ leftHalfPlane (geodesicBetween (P.vertex 0) (oppProj P h 0))) ↔
          (x ∈ leftHalfPlane (geodesicBetween (P.vertex (Fin.ofNat n k))
            (oppProj P h (Fin.ofNat n k)))) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [ih, show Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 from Fin.ext (by
          simp [Fin.val_add, Nat.add_mod])]
        exact hstep (Fin.ofNat n k)
    have h0_eq : (x ∈ leftHalfPlane (geodesicBetween (P.vertex 0) (oppProj P h 0))) ↔
        (x ∈ leftHalfPlane (geodesicBetween (P.vertex (oppSideIdx n 0 + 1))
          (oppProj P h (oppSideIdx n 0 + 1)))) := by
      have hfin : Fin.ofNat n (oppSideIdx n 0 + 1).val = oppSideIdx n 0 + 1 :=
        Fin.ext (by simp)
      simpa only [hfin] using hall (oppSideIdx n 0 + 1).val
    have h0_opp := hopp 0
    tauto

end Papers.arxiv_2403_11360
