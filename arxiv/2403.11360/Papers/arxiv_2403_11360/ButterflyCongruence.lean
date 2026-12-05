/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Sagmeister, "On the area of ordinary
   hyperbolic reduced polygons", arXiv:2403.11360 (v1), https://arxiv.org/abs/2403.11360v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11360.ButterflyCover
public import Papers.arxiv_2403_11360.HyperbolicTrig
import PaperLib.Geometry.Hyperbolic.LambertTrigonometry
import TauCeti.Analysis.Complex.UpperHalfPlane.IdealRegion
import TauCeti.Analysis.Complex.UpperHalfPlane.Triangle
import TauCeti.Analysis.Complex.UpperHalfPlane.Triangle.Convex

/-!
# Congruence of Butterfly Triangles and Butterfly Area Bounds

Formalizes Lemma 3.3 (`\label{lemma:congruence}`, `main.tex`, lines 192–224) of Ádám Sagmeister,
*On the area of ordinary hyperbolic reduced polygons* (`arXiv:2403.11360v1`), proving that the two
triangles `[v_i, p_i, t_{i + (n+1)/2}]` and `[v_{i + (n+1)/2}, p_i, t_i]` forming each butterfly
`B_i` are congruent, together with the interior angle sum `∑_j ∠ v_j = 2 ∑_i α_i`, the butterfly
area `area(B_i) = π - 2 φ_i - 2 α_i`, and the angle sum bound `∑_i φ_i ≤ π`.

## Main declarations

* `Papers.arxiv_2403_11360.dist_oppProj_oppVertex_eq`,
  `Papers.arxiv_2403_11360.dist_vertex_diagInter_eq`,
  `Papers.arxiv_2403_11360.dist_diagInter_oppProj_eq`: side-length equalities for the butterfly
  triangles.
* `Papers.arxiv_2403_11360.butterflyAnglePhi_eq_right`,
  `Papers.arxiv_2403_11360.interiorAngle_vertex_diagInter_eq_alpha`: angle equalities in `B_i`.
* `Papers.arxiv_2403_11360.butterfly_triangles_congruent`: Lemma 3.3,
  existence of a hyperbolic isometry mapping `[v_i, p_i, t_{i + (n+1)/2}]` onto
  `[v_{i + (n+1)/2}, p_i, t_i]`.
* `Papers.arxiv_2403_11360.sum_interiorAngle_eq_two_mul_sum_alpha`: interior angle sum identity
  `∑_j P.interiorAngle j = 2 ∑_i α_i`.
* `Papers.arxiv_2403_11360.volume_butterfly`: area `area(B_i) = π - 2 φ_i - 2 α_i`.

## Source correspondence

* `main.tex` (v1), Section 3, Lemma 3.3 (`\label{lemma:congruence}`,
  lines 192–224) and Section 4 (lines 240–245). Note that line 197 in the manuscript proof of
  Lemma 3.3 writes `\angle(p_i, t_i, v_{i+(n+1)/2}) = \alpha_i` where lines 220–223 actually prove
  `\angle(t_i, v_i, t_{i+(n+1)/2}) = \alpha_i` (`interiorAngle_vertex_diagInter_eq_alpha`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti (pslS pslS_mul_self)
open TauCeti.UpperHalfPlane TauCeti.UpperHalfPlane.CompactConvexPolygon
open scoped MatrixGroups Real Pointwise

namespace Papers.arxiv_2403_11360

/-! ### Private Geodesic Ray & Index Helpers -/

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

private lemma oppSideIdx_add_one_ne_add_one {n : ℕ} [NeZero n] (h3 : 3 ≤ n) (hn : Odd n)
    (i : Fin n) : oppSideIdx n i + 1 ≠ i + 1 :=
  fun heq ↦ oppSideIdx_ne_self h3 hn i (add_right_cancel heq)

private lemma oppSideIdx_oppSideIdx_eq_sub_one {n : ℕ} [NeZero n] (hn : Odd n) (i : Fin n) :
    oppSideIdx n (oppSideIdx n i) = i - 1 := by
  refine eq_sub_of_add_eq ?_
  ext
  obtain ⟨k, rfl⟩ := hn
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp only [oppSideIdx_def, Fin.val_add, hdiv, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]
  rw [show i.val + k + k + 1 = i.val + (2 * k + 1) by ring, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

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

/-- The geodesic ray from `oppProj P h i` through `diagInter P h i` equals the geodesic ray from
`oppProj P h i` to `P.vertex i`. -/
lemma geodesicBetween_oppProj_diagInter_eq {n : ℕ} [NeZero n]
    (P : CompactConvexPolygon n) {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) :
    geodesicBetween (oppProj P h i) (diagInter P h i) =
      geodesicBetween (oppProj P h i) (P.vertex i) := by
  obtain ⟨t, ht, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_leftSeg P h i)
  set g := geodesicBetween (P.vertex i) (oppProj P h i)
  set d := dist (P.vertex i) (oppProj P h i)
  have ht_lt : t < d := lt_of_le_of_ne ht.2 fun htop ↦
    (diagInter_ne_endpoints P h i).2.1 ((geodesicLine_geodesicBetween_dist _ _).symm.trans
      (htop ▸ hline)).symm
  have hd_py : dist (diagInter P h i) (oppProj P h i) = d - t := by
    rw [← geodesicLine_geodesicBetween_dist (P.vertex i) (oppProj P h i), ← hline,
      dist_geodesicLine, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht_lt.le)]
  rw [geodesicBetween_swap (diagInter_ne_endpoints P h i).2.1,
    geodesicBetween_swap (oppProj_ne_vertex P h i).symm, hd_py]
  conv_lhs =>
    arg 1; arg 1
    rw [← hline, ← geodesicLine_geodesicBetween_dist (P.vertex i) (oppProj P h i)]
  rw [geodesicBetween_geodesicLine_of_lt g ht_lt, mul_assoc g,
    ← QuotientGroup.mk_mul, ← dilation_add, add_sub_cancel]

/-- The geodesic ray from `oppProj P h (oppSideIdx n i + 1)` through `diagInter P h i` equals
the geodesic ray from `oppProj P h (oppSideIdx n i + 1)` to `P.vertex (oppSideIdx n i + 1)`. -/
lemma geodesicBetween_oppProj_next_diagInter_eq {n : ℕ} [NeZero n]
    (P : CompactConvexPolygon n) {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) :
    geodesicBetween (oppProj P h (oppSideIdx n i + 1)) (diagInter P h i) =
      geodesicBetween (oppProj P h (oppSideIdx n i + 1)) (P.vertex (oppSideIdx n i + 1)) := by
  let j := oppSideIdx n i + 1
  obtain ⟨t, ht, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_rightSeg P h i)
  set g := geodesicBetween (P.vertex j) (oppProj P h j)
  set d := dist (P.vertex j) (oppProj P h j)
  have ht_lt : t < d := lt_of_le_of_ne ht.2 fun htop ↦
    (diagInter_ne_endpoints P h i).2.2.2 ((geodesicLine_geodesicBetween_dist _ _).symm.trans
      (htop ▸ hline)).symm
  have hd_py : dist (diagInter P h i) (oppProj P h j) = d - t := by
    rw [← geodesicLine_geodesicBetween_dist (P.vertex j) (oppProj P h j), ← hline,
      dist_geodesicLine, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht_lt.le)]
  rw [geodesicBetween_swap (diagInter_ne_endpoints P h i).2.2.2,
    geodesicBetween_swap (oppProj_ne_vertex P h j).symm, hd_py]
  conv_lhs =>
    arg 1; arg 1
    rw [← hline, ← geodesicLine_geodesicBetween_dist (P.vertex j) (oppProj P h j)]
  rw [geodesicBetween_geodesicLine_of_lt g ht_lt, mul_assoc g,
    ← QuotientGroup.mk_mul, ← dilation_add, add_sub_cancel]

private lemma geodesicBetween_vertex_oppProj_next_eq {n : ℕ} [NeZero n]
    (P : CompactConvexPolygon n) {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) :
    geodesicBetween (P.vertex i) (oppProj P h (oppSideIdx n i + 1)) =
      geodesicBetween (P.vertex i) (P.vertex (i + 1)) := by
  let j := oppSideIdx n i + 1
  have hj_opp : oppSideIdx n j = i := oppSideIdx_oppSideIdx_add_one h.odd i
  obtain ⟨s, hs, hline⟩ := exists_param_oppProj P h j
  rw [hj_opp] at hs hline
  have hd : dist (P.vertex i) (oppProj P h j) = s := by
    rw [← geodesicLine_geodesicBetween_zero (P.vertex i) (P.vertex (i + 1)), ← hline,
      dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hs.1.le]
  have hne : P.vertex i ≠ oppProj P h j := by
    have h1 := (oppProj_ne_left P h j).symm; rwa [hj_opp] at h1
  refine (eq_geodesicBetween_of_geodesicLine_eq hne (geodesicLine_geodesicBetween_zero _ _) ?_).symm
  rw [hd]; exact hline

private lemma geodesicBetween_vertex_oppProj_opp_eq {n : ℕ} [NeZero n]
    (P : CompactConvexPolygon n) {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) :
    geodesicBetween (P.vertex i) (oppProj P h (oppSideIdx n i)) =
      geodesicBetween (P.vertex i) (P.vertex (i - 1)) := by
  have hk_add : oppSideIdx n (oppSideIdx n i) + 1 = i := by
    rw [oppSideIdx_oppSideIdx_eq_sub_one h.odd i, sub_add_cancel]
  obtain ⟨s, hs, hline⟩ := exists_param_oppProj P h (oppSideIdx n i)
  rw [oppSideIdx_oppSideIdx_eq_sub_one h.odd i, sub_add_cancel] at hs hline
  set g := geodesicBetween (P.vertex (i - 1)) (P.vertex i)
  set d := dist (P.vertex (i - 1)) (P.vertex i)
  have hd_py : dist (oppProj P h (oppSideIdx n i)) (P.vertex i) = d - s := by
    rw [← geodesicLine_geodesicBetween_dist (P.vertex (i - 1)) (P.vertex i),
      ← hline, dist_geodesicLine, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.2.le)]
  have hne : oppProj P h (oppSideIdx n i) ≠ P.vertex i := by
    have h1 := oppProj_ne_right P h (oppSideIdx n i); rwa [hk_add] at h1
  rw [geodesicBetween_swap hne, geodesicBetween_swap (P.vertex_ne_vertex_sub_one i).symm, hd_py]
  conv_lhs =>
    arg 1; arg 1
    rw [← hline, ← geodesicLine_geodesicBetween_dist (P.vertex (i - 1)) (P.vertex i)]
  rw [geodesicBetween_geodesicLine_of_lt g hs.2, mul_assoc g,
    ← QuotientGroup.mk_mul, ← dilation_add, add_sub_cancel]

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

/-! ### Lemma 3.3: Congruence of Butterfly Triangles -/

/-- The distance from `t_i` to `v_{i + (n+1)/2}` equals the distance from `t_{i + (n+1)/2}` to
`v_i` (`main.tex`, Lemma 3.3). -/
theorem dist_oppProj_oppVertex_eq {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    dist (oppProj P h i) (P.vertex (oppSideIdx n i + 1)) =
      dist (oppProj P h (oppSideIdx n i + 1)) (P.vertex i) := by
  let j := oppSideIdx n i + 1
  have hj_opp : oppSideIdx n j = i := oppSideIdx_oppSideIdx_add_one h.odd i
  have hpyth₁ := rightTriangle_cosh_hypotenuse
    (oppProj_ne_vertex P h i) (oppProj_ne_right P h i) (interiorAngle_oppProj_right P h i)
  have h90₂ : UpperHalfPlane.interiorAngle (oppProj P h j) (P.vertex j) (P.vertex i) =
      Real.pi / 2 := by
    have h90' := interiorAngle_oppProj_left P h j; dsimp only [j] at h90' ⊢; rwa [hj_opp] at h90'
  have hne₂ : oppProj P h j ≠ P.vertex i := by
    have hne := oppProj_ne_left P h j; dsimp only [j] at hne ⊢; rwa [hj_opp] at hne
  have hpyth₂ := rightTriangle_cosh_hypotenuse (oppProj_ne_vertex P h j) hne₂ h90₂
  rw [dist_comm (oppProj P h i) (P.vertex i), dist_vertex_oppProj P h i] at hpyth₁
  rw [dist_comm (oppProj P h j) (P.vertex j), dist_vertex_oppProj P h j,
    dist_comm (P.vertex j) (P.vertex i)] at hpyth₂
  have hcosh_eq : Real.cosh (dist (oppProj P h i) (P.vertex j)) =
      Real.cosh (dist (oppProj P h j) (P.vertex i)) :=
    mul_left_cancel₀ (Real.cosh_pos w).ne' (hpyth₁.symm.trans hpyth₂)
  have h1 := Real.cosh_le_cosh.1 hcosh_eq.le
  have h2 := Real.cosh_le_cosh.1 hcosh_eq.ge
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h1 h2
  exact le_antisymm h1 h2

private lemma base_angles_rightTriangles_eq {n : ℕ} [NeZero n] (P : CompactConvexPolygon n)
    {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) :
    UpperHalfPlane.interiorAngle (P.vertex (oppSideIdx n i + 1)) (oppProj P h i) (P.vertex i) =
      UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h (oppSideIdx n i + 1))
        (P.vertex (oppSideIdx n i + 1)) ∧
    UpperHalfPlane.interiorAngle (P.vertex i) (P.vertex (oppSideIdx n i + 1)) (oppProj P h i) =
      UpperHalfPlane.interiorAngle (P.vertex (oppSideIdx n i + 1)) (P.vertex i)
        (oppProj P h (oppSideIdx n i + 1)) := by
  let j := oppSideIdx n i + 1
  have hj_opp : oppSideIdx n j = i := oppSideIdx_oppSideIdx_add_one h.odd i
  have h90₁ : UpperHalfPlane.interiorAngle (oppProj P h i) (P.vertex j) (P.vertex i) =
      Real.pi / 2 := by
    rw [UpperHalfPlane.interiorAngle_comm]; exact interiorAngle_oppProj_right P h i
  have h90₂ : UpperHalfPlane.interiorAngle (oppProj P h j) (P.vertex i) (P.vertex j) =
      Real.pi / 2 := by
    have h90' := interiorAngle_oppProj_left P h j
    dsimp only [j] at h90' ⊢; rw [hj_opp, UpperHalfPlane.interiorAngle_comm] at h90'; exact h90'
  have hne_tj_vi : oppProj P h j ≠ P.vertex i := by
    have hne := oppProj_ne_left P h j; dsimp only [j] at hne ⊢; rwa [hj_opp] at hne
  have hsin₁ := rightTriangle_sin_angle (oppProj_ne_right P h i) (oppProj_ne_vertex P h i) h90₁
  have hsin₂ := rightTriangle_sin_angle hne_tj_vi (oppProj_ne_vertex P h j) h90₂
  rw [dist_comm (oppProj P h i) (P.vertex i), dist_vertex_oppProj P h i] at hsin₁
  rw [dist_comm (oppProj P h j) (P.vertex j), dist_vertex_oppProj P h j,
    dist_comm (P.vertex i) (P.vertex j)] at hsin₂
  have hsin_eq : Real.sin (UpperHalfPlane.interiorAngle (P.vertex j) (oppProj P h i) (P.vertex i)) =
      Real.sin (UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h j) (P.vertex j)) :=
    hsin₁.trans hsin₂.symm
  have hnot_col₁ : P.vertex i ∉
      Set.range (geodesicLine (geodesicBetween (oppProj P h i) (P.vertex j))) := by
    intro hm
    have hreq := range_geodesicLine_eq_of_mem (oppProj_ne_right P h i)
      (mem_range_geodesicLine_geodesicBetween_left _ _)
      (mem_range_geodesicLine_geodesicBetween_right _ _)
      (oppProj_mem_range_oppSideGeodesic P h i) (mem_range_geodesicLine_geodesicBetween_right _ _)
    apply vertex_notMem_oppSideLine P h i; rw [← hreq]; exact hm
  have hnot_col₂ : P.vertex j ∉
      Set.range (geodesicLine (geodesicBetween (oppProj P h j) (P.vertex i))) := by
    intro hm
    have hopp_r := oppProj_mem_range_oppSideGeodesic P h j
    have hnot := vertex_notMem_oppSideLine P h j
    dsimp only [j] at hopp_r hnot ⊢; rw [hj_opp] at hopp_r hnot
    have hreq := range_geodesicLine_eq_of_mem hne_tj_vi
      (mem_range_geodesicLine_geodesicBetween_left _ _)
      (mem_range_geodesicLine_geodesicBetween_right _ _)
      hopp_r (mem_range_geodesicLine_geodesicBetween_left _ _)
    apply hnot; rw [← hreq]; exact hm
  have hsum₁ : UpperHalfPlane.interiorAngle (oppProj P h i) (P.vertex j) (P.vertex i) +
      UpperHalfPlane.interiorAngle (P.vertex j) (P.vertex i) (oppProj P h i) +
      UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h i) (P.vertex j) ≤ Real.pi :=
    TauCeti.UpperHalfPlane.interiorAngle_add_add_le_pi (oppProj_ne_right P h i) hnot_col₁
  have hsum₂ : UpperHalfPlane.interiorAngle (oppProj P h j) (P.vertex i) (P.vertex j) +
      UpperHalfPlane.interiorAngle (P.vertex i) (P.vertex j) (oppProj P h j) +
      UpperHalfPlane.interiorAngle (P.vertex j) (oppProj P h j) (P.vertex i) ≤ Real.pi :=
    TauCeti.UpperHalfPlane.interiorAngle_add_add_le_pi hne_tj_vi hnot_col₂
  have hang₁_eq : UpperHalfPlane.interiorAngle (P.vertex j) (oppProj P h i) (P.vertex i) =
      UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h j) (P.vertex j) :=
    Real.injOn_sin
      ⟨by linarith [UpperHalfPlane.interiorAngle_nonneg (P.vertex j) (oppProj P h i) (P.vertex i),
        Real.pi_pos],
       by rw [UpperHalfPlane.interiorAngle_comm (P.vertex j)] at hsum₁
          linarith [h90₁,
            UpperHalfPlane.interiorAngle_nonneg (P.vertex i) (oppProj P h i) (P.vertex j)]⟩
      ⟨by linarith [UpperHalfPlane.interiorAngle_nonneg (P.vertex i) (oppProj P h j) (P.vertex j),
        Real.pi_pos],
       by rw [UpperHalfPlane.interiorAngle_comm (P.vertex i)] at hsum₂
          linarith [h90₂,
            UpperHalfPlane.interiorAngle_nonneg (P.vertex j) (oppProj P h j) (P.vertex i)]⟩
      hsin_eq
  refine ⟨hang₁_eq, ?_⟩
  have hvi_ne_vj : P.vertex i ≠ P.vertex j := fun heq ↦
    vertex_notMem_oppSideLine P h i (heq ▸ mem_range_geodesicLine_geodesicBetween_right _ _)
  have hlaw₁ := cosh_dist_eq_cosh_mul_cosh_sub (oppProj_ne_vertex P h i).symm hvi_ne_vj
  have hlaw₂ := cosh_dist_eq_cosh_mul_cosh_sub (oppProj_ne_vertex P h j).symm hvi_ne_vj.symm
  dsimp only [j] at hlaw₁ hlaw₂ ⊢
  rw [dist_oppProj_oppVertex_eq P h i,
    dist_vertex_oppProj P h i,
    dist_comm (P.vertex i) (P.vertex (oppSideIdx n i + 1))] at hlaw₁
  rw [dist_vertex_oppProj P h (oppSideIdx n i + 1)] at hlaw₂
  have hcos_eq :
      Real.cos (UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h i)
        (P.vertex (oppSideIdx n i + 1))) =
      Real.cos (UpperHalfPlane.interiorAngle (P.vertex (oppSideIdx n i + 1))
        (oppProj P h (oppSideIdx n i + 1)) (P.vertex i)) := by
    have hmul_eq : Real.sinh w *
        Real.sinh (dist (P.vertex (oppSideIdx n i + 1)) (P.vertex i)) *
        Real.cos (UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h i)
          (P.vertex (oppSideIdx n i + 1))) =
        Real.sinh w *
        Real.sinh (dist (P.vertex (oppSideIdx n i + 1)) (P.vertex i)) *
        Real.cos (UpperHalfPlane.interiorAngle (P.vertex (oppSideIdx n i + 1))
          (oppProj P h (oppSideIdx n i + 1)) (P.vertex i)) := by
      linarith
    exact mul_left_cancel₀ (mul_ne_zero (Real.sinh_pos_iff.2 h.pos_width).ne'
      (Real.sinh_pos_iff.2 (dist_pos.2 hvi_ne_vj.symm)).ne') hmul_eq
  rw [UpperHalfPlane.interiorAngle_comm (P.vertex i),
    UpperHalfPlane.interiorAngle_comm (P.vertex (oppSideIdx n i + 1))]
  exact Real.injOn_cos
    ⟨UpperHalfPlane.interiorAngle_nonneg _ _ _, UpperHalfPlane.interiorAngle_le_pi _ _ _⟩
    ⟨UpperHalfPlane.interiorAngle_nonneg _ _ _, UpperHalfPlane.interiorAngle_le_pi _ _ _⟩
    hcos_eq

/-- The intersection point `p_i` is equidistant from `v_i` and `v_{i + (n+1)/2}`
(`main.tex`, Lemma 3.3). -/
theorem dist_vertex_diagInter_eq {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    dist (P.vertex i) (diagInter P h i) =
      dist (P.vertex (oppSideIdx n i + 1)) (diagInter P h i) := by
  let j := oppSideIdx n i + 1
  have hbase : UpperHalfPlane.interiorAngle (P.vertex i) (diagInter P h i) (P.vertex j) =
      UpperHalfPlane.interiorAngle (P.vertex j) (diagInter P h i) (P.vertex i) := by
    rw [UpperHalfPlane.interiorAngle_def, geodesicBetween_vertex_diagInter_eq,
      ← UpperHalfPlane.interiorAngle_def, UpperHalfPlane.interiorAngle_def (P.vertex j),
      geodesicBetween_oppVertex_diagInter_eq, ← UpperHalfPlane.interiorAngle_def,
      UpperHalfPlane.interiorAngle_comm (P.vertex i),
      UpperHalfPlane.interiorAngle_comm (P.vertex j)]
    exact (base_angles_rightTriangles_eq P h i).2
  have hvi_ne_vj : P.vertex i ≠ P.vertex j := fun heq ↦
    vertex_notMem_oppSideLine P h i (heq ▸ mem_range_geodesicLine_geodesicBetween_right _ _)
  have hsin := hyperbolic_law_of_sines (diagInter_ne_endpoints P h i).1.symm
    (diagInter_ne_endpoints P h i).2.2.1 hvi_ne_vj.symm
  have hsin' := hyperbolic_law_of_sines (diagInter_ne_endpoints P h i).2.2.1 hvi_ne_vj.symm
    (diagInter_ne_endpoints P h i).1.symm
  have hsin_eq := hsin.trans hsin'
  rw [hbase, UpperHalfPlane.interiorAngle_comm (P.vertex j)] at hsin_eq
  have hnot_col' : diagInter P h i ∉
      Set.range (geodesicLine (geodesicBetween (P.vertex j) (P.vertex i))) := fun hm ↦
    notMem_range_geodesicLine_of_mem_leftHalfPlane
      (oppVertex_next_mem_leftHalfPlane_projLine P h i)
      (by rw [← geodesicBetween_vertex_diagInter_eq]
          exact range_geodesicLine_eq_of_mem (diagInter_ne_endpoints P h i).1.symm
            (mem_range_geodesicLine_geodesicBetween_left _ _)
            (mem_range_geodesicLine_geodesicBetween_right _ _)
            (mem_range_geodesicLine_geodesicBetween_right _ _) hm ▸
            mem_range_geodesicLine_geodesicBetween_left _ _)
  have hsin_pos : 0 < Real.sin
      (UpperHalfPlane.interiorAngle (P.vertex j) (P.vertex i) (diagInter P h i)) :=
    Real.sin_pos_of_mem_Ioo ⟨TauCeti.UpperHalfPlane.interiorAngle_pos hnot_col',
      TauCeti.UpperHalfPlane.interiorAngle_lt_pi hnot_col'⟩
  have hmul_eq := (div_eq_div_iff
    (Real.sinh_pos_iff.2 (dist_pos.2 (diagInter_ne_endpoints P h i).2.2.1)).ne'
    (Real.sinh_pos_iff.2 (dist_pos.2 (diagInter_ne_endpoints P h i).1.symm)).ne').1 hsin_eq
  have hsinh_eq := mul_left_cancel₀ hsin_pos.ne' hmul_eq
  rw [dist_comm (diagInter P h i) (P.vertex j)] at hsinh_eq
  exact Real.sinh_injective hsinh_eq

/-- The intersection point `p_i` is equidistant from `t_{i + (n+1)/2}` and `t_i`
(`main.tex`, Lemma 3.3). -/
theorem dist_diagInter_oppProj_eq {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    dist (diagInter P h i) (oppProj P h (oppSideIdx n i + 1)) =
      dist (diagInter P h i) (oppProj P h i) := by
  have h1 := dist_vertex_diagInter_add_diagInter_oppProj P h i
  have h2 := dist_oppVertex_diagInter_add_diagInter_oppProj_next P h i
  have h3 := dist_vertex_diagInter_eq P h i
  linarith

/-- Vertical angles at `p_i` in the butterfly `B_i` are equal:
`φ_i = ∠(v_i, p_i, t_{i + (n+1)/2}) = ∠(t_i, p_i, v_{i + (n+1)/2})` (`main.tex`, line 184). -/
theorem butterflyAnglePhi_eq_right {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    butterflyAnglePhi P h i =
      UpperHalfPlane.interiorAngle (diagInter P h i) (oppProj P h i)
        (P.vertex (oppSideIdx n i + 1)) := by
  let j := oppSideIdx n i + 1
  have hray₁ : geodesicBetween (diagInter P h i) (oppProj P h i) =
      geodesicBetween (diagInter P h i) (P.vertex i) * pslS := by
    have h1 := geodesicBetween_swap (diagInter_ne_endpoints P h i).1.symm
    rw [geodesicBetween_vertex_diagInter_eq] at h1
    obtain ⟨t, ht, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_leftSeg P h i)
    have ht_lt : t < dist (P.vertex i) (oppProj P h i) := lt_of_le_of_ne ht.2 fun htop ↦
      (diagInter_ne_endpoints P h i).2.1
        ((geodesicLine_geodesicBetween_dist _ _).symm.trans (htop ▸ hline)).symm
    have hd : dist (P.vertex i) (diagInter P h i) = t := by
      rw [← geodesicLine_geodesicBetween_zero (P.vertex i) (oppProj P h i), ← hline,
        dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg ht.1]
    have h3 : geodesicBetween (diagInter P h i) (oppProj P h i) =
        geodesicBetween (P.vertex i) (oppProj P h i) *
          ↑(dilation (dist (P.vertex i) (diagInter P h i))) := by
      rw [hd, ← hline]
      conv_lhs => arg 2; rw [← geodesicLine_geodesicBetween_dist (P.vertex i) (oppProj P h i)]
      exact geodesicBetween_geodesicLine_of_lt _ ht_lt
    calc geodesicBetween (diagInter P h i) (oppProj P h i)
        = (geodesicBetween (P.vertex i) (oppProj P h i) *
            ↑(dilation (dist (P.vertex i) (diagInter P h i))) * pslS) * pslS := by
          rw [h3, mul_assoc (_ * _), pslS_mul_self, mul_one]
      _ = geodesicBetween (diagInter P h i) (P.vertex i) * pslS := by rw [← h1]
  have hray₂ : geodesicBetween (diagInter P h i) (P.vertex j) =
      geodesicBetween (diagInter P h i) (oppProj P h j) * pslS := by
    have h1 := geodesicBetween_swap (diagInter_ne_endpoints P h i).2.2.1.symm
    rw [geodesicBetween_oppVertex_diagInter_eq] at h1
    obtain ⟨t, ht, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_rightSeg P h i)
    have ht_lt : t < dist (P.vertex j) (oppProj P h j) := lt_of_le_of_ne ht.2 fun htop ↦
      (diagInter_ne_endpoints P h i).2.2.2
        ((geodesicLine_geodesicBetween_dist _ _).symm.trans (htop ▸ hline)).symm
    have hd : dist (P.vertex j) (diagInter P h i) = t := by
      rw [← geodesicLine_geodesicBetween_zero (P.vertex j) (oppProj P h j), ← hline,
        dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg ht.1]
    have h3 : geodesicBetween (diagInter P h i) (oppProj P h j) =
        geodesicBetween (P.vertex j) (oppProj P h j) *
          ↑(dilation (dist (P.vertex j) (diagInter P h i))) := by
      rw [hd, ← hline]
      conv_lhs => arg 2; rw [← geodesicLine_geodesicBetween_dist (P.vertex j) (oppProj P h j)]
      exact geodesicBetween_geodesicLine_of_lt _ ht_lt
    rw [h1, h3]
  rw [butterflyAnglePhi_def, UpperHalfPlane.interiorAngle_def, UpperHalfPlane.interiorAngle_def,
    hray₁, hray₂]
  dsimp only [j]
  rw [geodesicAngle_comm (geodesicBetween (diagInter P h i) (P.vertex i) * pslS)
      (geodesicBetween (diagInter P h i) (oppProj P h (oppSideIdx n i + 1)) * pslS),
    geodesicAngle_mul_pslS_left,
    geodesicAngle_comm (geodesicBetween (diagInter P h i) (oppProj P h (oppSideIdx n i + 1)))
      (geodesicBetween (diagInter P h i) (P.vertex i) * pslS),
    geodesicAngle_mul_pslS_left,
    geodesicAngle_comm (geodesicBetween (diagInter P h i) (P.vertex i))
      (geodesicBetween (diagInter P h i) (oppProj P h (oppSideIdx n i + 1)))]
  ring

/-- The angle at `v_i` in the upper triangle `[v_i, p_i, t_{i + (n+1)/2}]` equals
`α_i = ∠(t_i, v_{i + (n+1)/2}, p_i)` (`main.tex`, Lemma 3.3, lines 220–223). -/
theorem interiorAngle_vertex_diagInter_eq_alpha {n : ℕ} [NeZero n] (P : CompactConvexPolygon n)
    {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) :
    UpperHalfPlane.interiorAngle (P.vertex i) (diagInter P h i)
      (oppProj P h (oppSideIdx n i + 1)) = butterflyAngleAlpha P h i := by
  let j := oppSideIdx n i + 1
  have hvi_ne_vj : P.vertex i ≠ P.vertex j := fun heq ↦
    vertex_notMem_oppSideLine P h i
      (heq ▸ mem_range_geodesicLine_geodesicBetween_right (P.vertex (oppSideIdx n i)) (P.vertex j))
  have h_add_i : UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h j) (P.vertex j) =
      UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h j) (oppProj P h i) +
        UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h i) (P.vertex j) := by
    refine TauCeti.UpperHalfPlane.interiorAngle_add ?_ ?_ ?_
    · rw [geodesicBetween_vertex_oppProj_next_eq]
      exact oppProj_mem_leftHalfPlane_side P h (oppSideIdx_ne_self P.three_le h.odd i).symm
    · rw [geodesicBetween_vertex_oppProj_next_eq]
      exact P.vertex_mem_leftHalfPlane i j
        (oppSideIdx_add_one_ne_self P.three_le h.odd i)
        (oppSideIdx_add_one_ne_add_one P.three_le h.odd i)
    · exact oppVertex_next_mem_leftHalfPlane_projLine P h i
  have h_add_j : UpperHalfPlane.interiorAngle (P.vertex j) (P.vertex i) (oppProj P h i) =
      UpperHalfPlane.interiorAngle (P.vertex j) (P.vertex i) (oppProj P h j) +
        UpperHalfPlane.interiorAngle (P.vertex j) (oppProj P h j) (oppProj P h i) := by
    refine TauCeti.UpperHalfPlane.interiorAngle_add ?_ ?_ ?_
    · have hj_opp : oppSideIdx n j = i := oppSideIdx_oppSideIdx_add_one h.odd i
      obtain ⟨s, hs, hline⟩ := exists_param_oppProj P h j
      rw [hj_opp] at hs hline
      have hvj_left_i : P.vertex j ∈
          leftHalfPlane (geodesicBetween (P.vertex i) (P.vertex (i + 1))) :=
        P.vertex_mem_leftHalfPlane i j
          (oppSideIdx_add_one_ne_self P.three_le h.odd i)
          (oppSideIdx_add_one_ne_add_one P.three_le h.odd i)
      have h_i1_left_ji : P.vertex (i + 1) ∈
          leftHalfPlane (geodesicBetween (P.vertex j) (P.vertex i)) :=
        mem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane
          (fun heq ↦ (oppSideIdx_add_one_ne_add_one P.three_le h.odd i)
            (P.vertex_injective heq.symm))
          (mem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane
            (P.vertex_ne_vertex_add_one i) hvj_left_i)
      rw [← hline]
      refine geodesicLine_mem_leftHalfPlane_of_mem_closure hs.1 hs.2
        (by rw [geodesicLine_geodesicBetween_zero, closure_leftHalfPlane]
            exact Or.inr (mem_range_geodesicLine_geodesicBetween_right _ _))
        (by rw [geodesicLine_geodesicBetween_dist]; exact subset_closure h_i1_left_ji)
        fun hreq ↦ notMem_range_geodesicLine_of_mem_leftHalfPlane h_i1_left_ji
          (hreq ▸ mem_range_geodesicLine_geodesicBetween_right _ _)
    · have h_opp_l : P.vertex (oppSideIdx n i) ∈
          leftHalfPlane (geodesicBetween (P.vertex j) (P.vertex i)) := by
        have hstep1 : P.vertex j ∈
            leftHalfPlane (geodesicBetween (P.vertex i) (P.vertex (oppSideIdx n i))) :=
          P.vertex_add_one_mem_leftHalfPlane
            (oppSideIdx_ne_self P.three_le h.odd i).symm
            (oppSideIdx_add_one_ne_self P.three_le h.odd i).symm
        have hstep2 : P.vertex i ∈
            leftHalfPlane (geodesicBetween (P.vertex (oppSideIdx n i)) (P.vertex j)) :=
          mem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane
            (fun heq ↦ vertex_notMem_oppSideLine P h i
              (heq ▸ mem_range_geodesicLine_geodesicBetween_left _ _)) hstep1
        exact mem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane
          (P.vertex_ne_vertex_add_one (oppSideIdx n i)) hstep2
      obtain ⟨s, hs, hline⟩ := exists_param_oppProj P h i
      rw [← hline]
      refine geodesicLine_mem_leftHalfPlane_of_mem_closure hs.1 hs.2
        (by rw [geodesicLine_geodesicBetween_zero]; exact subset_closure h_opp_l)
        (by rw [geodesicLine_geodesicBetween_dist, closure_leftHalfPlane]
            exact Or.inr (mem_range_geodesicLine_geodesicBetween_left _ _))
        fun hreq ↦ notMem_range_geodesicLine_of_mem_leftHalfPlane h_opp_l
          (hreq ▸ mem_range_geodesicLine_geodesicBetween_left _ _)
    · exact oppProj_mem_leftHalfPlane_oppNextProjLine P h i
  have hbase_opp : UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h i) (P.vertex j) =
      UpperHalfPlane.interiorAngle (P.vertex j) (oppProj P h j) (P.vertex i) := by
    have hlaw₁ := cosh_dist_eq_cosh_mul_cosh_sub (oppProj_ne_vertex P h i).symm hvi_ne_vj
    have hlaw₂ := cosh_dist_eq_cosh_mul_cosh_sub (oppProj_ne_vertex P h j).symm hvi_ne_vj.symm
    dsimp only [j] at hlaw₁ hlaw₂ ⊢
    rw [dist_oppProj_oppVertex_eq P h i,
      dist_vertex_oppProj P h i,
      dist_comm (P.vertex i) (P.vertex (oppSideIdx n i + 1))] at hlaw₁
    rw [dist_vertex_oppProj P h (oppSideIdx n i + 1)] at hlaw₂
    have hcos_eq :
        Real.cos (UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h i)
          (P.vertex (oppSideIdx n i + 1))) =
        Real.cos (UpperHalfPlane.interiorAngle (P.vertex (oppSideIdx n i + 1))
          (oppProj P h (oppSideIdx n i + 1)) (P.vertex i)) := by
      have hmul_eq : Real.sinh w *
          Real.sinh (dist (P.vertex (oppSideIdx n i + 1)) (P.vertex i)) *
          Real.cos (UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h i)
            (P.vertex (oppSideIdx n i + 1))) =
          Real.sinh w *
          Real.sinh (dist (P.vertex (oppSideIdx n i + 1)) (P.vertex i)) *
          Real.cos (UpperHalfPlane.interiorAngle (P.vertex (oppSideIdx n i + 1))
            (oppProj P h (oppSideIdx n i + 1)) (P.vertex i)) := by
        linarith
      exact mul_left_cancel₀ (mul_ne_zero (Real.sinh_pos_iff.2 h.pos_width).ne'
        (Real.sinh_pos_iff.2 (dist_pos.2 hvi_ne_vj.symm)).ne') hmul_eq
    exact Real.injOn_cos
      ⟨UpperHalfPlane.interiorAngle_nonneg _ _ _, UpperHalfPlane.interiorAngle_le_pi _ _ _⟩
      ⟨UpperHalfPlane.interiorAngle_nonneg _ _ _, UpperHalfPlane.interiorAngle_le_pi _ _ _⟩
      hcos_eq
  obtain ⟨h_eq1, h_eq2⟩ := base_angles_rightTriangles_eq P h i
  dsimp only [j] at h_add_i h_add_j hbase_opp ⊢
  have h_eq2' : UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h i)
      (P.vertex (oppSideIdx n i + 1)) =
      UpperHalfPlane.interiorAngle (P.vertex (oppSideIdx n i + 1)) (P.vertex i)
        (oppProj P h (oppSideIdx n i + 1)) := by
    rw [UpperHalfPlane.interiorAngle_comm (P.vertex i)]
    exact h_eq2
  have hbase_opp' : UpperHalfPlane.interiorAngle (P.vertex i)
      (oppProj P h (oppSideIdx n i + 1)) (P.vertex (oppSideIdx n i + 1)) =
      UpperHalfPlane.interiorAngle (P.vertex (oppSideIdx n i + 1)) (P.vertex i)
        (oppProj P h i) := by
    rw [UpperHalfPlane.interiorAngle_comm (P.vertex (oppSideIdx n i + 1))]
    exact h_eq1.symm
  have h_alpha : butterflyAngleAlpha P h i =
      UpperHalfPlane.interiorAngle (P.vertex (oppSideIdx n i + 1))
        (oppProj P h (oppSideIdx n i + 1)) (oppProj P h i) := by
    rw [butterflyAngleAlpha_def, UpperHalfPlane.interiorAngle_comm,
      UpperHalfPlane.interiorAngle_def, geodesicBetween_oppVertex_diagInter_eq,
      ← UpperHalfPlane.interiorAngle_def]
  have h_lhs : UpperHalfPlane.interiorAngle (P.vertex i) (diagInter P h i)
      (oppProj P h (oppSideIdx n i + 1)) =
      UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h (oppSideIdx n i + 1))
        (oppProj P h i) := by
    rw [UpperHalfPlane.interiorAngle_comm, UpperHalfPlane.interiorAngle_def,
      geodesicBetween_vertex_diagInter_eq, ← UpperHalfPlane.interiorAngle_def]
  rw [h_lhs, h_alpha]
  linarith

private lemma geodesicReflection_one_triangle {A B C : ℍ} (hAB : A ≠ B) (hBC : B ≠ C)
    (hCA : C ≠ A) (hC : C ∉ Set.range (geodesicLine (geodesicBetween A B))) :
    TauCeti.UpperHalfPlane.geodesicReflection 1 '' UpperHalfPlane.triangle A B C =
      UpperHalfPlane.triangle (TauCeti.UpperHalfPlane.geodesicReflection 1 A)
        (TauCeti.UpperHalfPlane.geodesicReflection 1 B)
        (TauCeti.UpperHalfPlane.geodesicReflection 1 C) := by
  let ρ := TauCeti.UpperHalfPlane.geodesicReflection 1
  have hcl_iff : ∀ (S T : Set ℍ), (∀ u : ℍ, ρ u ∈ T ↔ u ∈ S) →
      ∀ u : ℍ, ρ u ∈ closure T ↔ u ∈ closure S := by
    intro S T hST u
    have himg : (ρ.toHomeomorph : ℍ → ℍ) '' S = T := by
      ext w; simp only [IsometryEquiv.coe_toHomeomorph, Set.mem_image]
      refine ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ (hST x).2 hx, fun hw ↦ ⟨ρ w, (hST (ρ w)).1 ?_, ?_⟩⟩
      · simpa only [ρ, geodesicReflection_geodesicReflection] using hw
      · exact geodesicReflection_geodesicReflection 1 w
    have hcl : closure T = (ρ.toHomeomorph : ℍ → ℍ) '' closure S := by
      rw [← himg, ρ.toHomeomorph.image_closure]
    rw [hcl]; simp only [IsometryEquiv.coe_toHomeomorph, Set.mem_image]
    exact ⟨fun ⟨x, hx, hxw⟩ ↦ by cases ρ.injective hxw; exact hx, fun hu ↦ ⟨u, hu, rfl⟩⟩
  have hclosedSide : ∀ {P Q R : ℍ}, P ≠ Q →
      R ∉ Set.range (geodesicLine (geodesicBetween P Q)) →
      ∀ z : ℍ, ρ z ∈ UpperHalfPlane.closedSide P Q R ↔
        z ∈ UpperHalfPlane.closedSide (ρ P) (ρ Q) (ρ R) := by
    intro P Q R hPQ hR z
    have hPQ' : ρ P ≠ ρ Q := ρ.injective.ne hPQ
    have hpq : (.inl P : ℍ ⊕ OnePoint ℝ) ≠ .inl Q := Sum.inl_injective.ne hPQ
    have hl : ∀ u : ℍ, ρ u ∈ leftHalfPlane (geodesicBetween (ρ Q) (ρ P)) ↔
        u ∈ leftHalfPlane (geodesicBetween P Q) := fun u ↦ by
      simpa only [ρ, extGeodesicReflection_inl, inl_mem_extLeftHalfPlane_iff,
        leftHalfPlane_geodesicFromTo_inl_inl hPQ, leftHalfPlane_geodesicFromTo_inl_inl hPQ'.symm]
        using extGeodesicReflection_mem_extLeftHalfPlane_geodesicFromTo_iff 1 hpq (.inl u)
    have hr : ∀ u : ℍ, ρ u ∈ rightHalfPlane (geodesicBetween (ρ Q) (ρ P)) ↔
        u ∈ rightHalfPlane (geodesicBetween P Q) := fun u ↦ by
      rw [rightHalfPlane_geodesicBetween_swap hPQ', ← leftHalfPlane_geodesicBetween_swap hPQ]
      simpa only [ρ, extGeodesicReflection_inl, inl_mem_extLeftHalfPlane_iff,
        leftHalfPlane_geodesicFromTo_inl_inl hPQ.symm, leftHalfPlane_geodesicFromTo_inl_inl hPQ']
        using extGeodesicReflection_mem_extLeftHalfPlane_geodesicFromTo_iff 1 hpq.symm (.inl u)
    have hcl_l := hcl_iff _ _ hl
    have hcl_r := hcl_iff _ _ hr
    have hR' : ρ R ∉ Set.range (geodesicLine (geodesicBetween (ρ P) (ρ Q))) := by
      intro hm
      have hm' : ρ R ∈ Set.range (geodesicLine (geodesicBetween (ρ Q) (ρ P))) := by
        rwa [range_geodesicLine_geodesicBetween_swap] at hm
      have hnot_l : R ∉ leftHalfPlane (geodesicBetween P Q) := fun hL ↦
        notMem_range_geodesicLine_of_mem_leftHalfPlane ((hl R).2 hL) hm'
      have hnot_r : R ∉ rightHalfPlane (geodesicBetween P Q) := by
        intro hRg
        have hRg' : ρ R ∈ rightHalfPlane (geodesicBetween (ρ Q) (ρ P)) := (hr R).2 hRg
        rw [rightHalfPlane_geodesicBetween_swap hPQ'] at hRg'
        exact notMem_range_geodesicLine_of_mem_leftHalfPlane hRg' hm
      rcases halfPlane_trichotomy (geodesicBetween P Q) R with hL | hG | hRg
      · exact hnot_l hL
      · exact hR hG
      · exact hnot_r hRg
    rw [← UpperHalfPlane.closedSide_swap hR', UpperHalfPlane.mem_closedSide_iff,
      UpperHalfPlane.mem_closedSide_iff]
    by_cases hR_mem : R ∈ rightHalfPlane (geodesicBetween P Q)
    · have hR'_mem : ρ R ∈ rightHalfPlane (geodesicBetween (ρ Q) (ρ P)) := (hr R).2 hR_mem
      simp only [hR_mem, hR'_mem, true_and, not_true_eq_false, false_and, or_false]
      have hcl' := hcl_r (ρ z)
      simpa only [ρ, geodesicReflection_geodesicReflection] using hcl'.symm
    · have hR'_mem : ρ R ∉ rightHalfPlane (geodesicBetween (ρ Q) (ρ P)) :=
        fun h' ↦ hR_mem ((hr R).1 h')
      simp only [hR_mem, hR'_mem, false_and, not_false_eq_true, true_and, false_or]
      have hcl' := hcl_l (ρ z)
      simpa only [ρ, geodesicReflection_geodesicReflection] using hcl'.symm
  have hA_not : A ∉ Set.range (geodesicLine (geodesicBetween B C)) := fun hA ↦
    hC (range_geodesicLine_eq_of_mem hAB (mem_range_geodesicLine_geodesicBetween_left A B)
      (mem_range_geodesicLine_geodesicBetween_right A B) hA
      (mem_range_geodesicLine_geodesicBetween_left B C) ▸
      mem_range_geodesicLine_geodesicBetween_right B C)
  have hB_not : B ∉ Set.range (geodesicLine (geodesicBetween C A)) := fun hB ↦
    hC (range_geodesicLine_eq_of_mem hAB (mem_range_geodesicLine_geodesicBetween_left A B)
      (mem_range_geodesicLine_geodesicBetween_right A B)
      (mem_range_geodesicLine_geodesicBetween_right C A) hB ▸
      mem_range_geodesicLine_geodesicBetween_left C A)
  ext z
  simp only [Set.mem_image, UpperHalfPlane.mem_triangle_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, ⟨hw1, hw2, hw3⟩, rfl⟩
    have hw_eq : ρ (ρ w) = w := geodesicReflection_geodesicReflection 1 w
    have hw1' : ρ (ρ w) ∈ UpperHalfPlane.closedSide A B C := by rwa [hw_eq]
    have hw2' : ρ (ρ w) ∈ UpperHalfPlane.closedSide B C A := by rwa [hw_eq]
    have hw3' : ρ (ρ w) ∈ UpperHalfPlane.closedSide C A B := by rwa [hw_eq]
    exact ⟨(hclosedSide hAB hC (ρ w)).1 hw1', (hclosedSide hBC hA_not (ρ w)).1 hw2',
      (hclosedSide hCA hB_not (ρ w)).1 hw3'⟩
  · intro ⟨hz1, hz2, hz3⟩
    exact ⟨ρ z, ⟨(hclosedSide hAB hC z).2 hz1, (hclosedSide hBC hA_not z).2 hz2,
      (hclosedSide hCA hB_not z).2 hz3⟩, geodesicReflection_geodesicReflection 1 z⟩

private lemma eq_of_dist_I_eq_of_interiorAngle_eq_of_re_pos {T₁ T₂ : ℍ} {d : ℝ} (hd : 0 < d)
    (hdist : dist UpperHalfPlane.I T₁ = dist UpperHalfPlane.I T₂)
    (hang : UpperHalfPlane.interiorAngle UpperHalfPlane.I (geodesicLine 1 d) T₁ =
      UpperHalfPlane.interiorAngle UpperHalfPlane.I (geodesicLine 1 d) T₂)
    (hre₁ : 0 < T₁.re) (hre₂ : 0 < T₂.re) : T₁ = T₂ := by
  have hT₁_ne : UpperHalfPlane.I ≠ T₁ := fun h ↦ by
    rw [← h, UpperHalfPlane.I_re] at hre₁; exact lt_irrefl 0 hre₁
  have hT₂_ne : UpperHalfPlane.I ≠ T₂ := fun h ↦ by
    rw [← h, UpperHalfPlane.I_re] at hre₂; exact lt_irrefl 0 hre₂
  obtain ⟨θ₁, hθ₁_le, hθ₁⟩ := exists_rotation_abs_le_pi_div_two_of_smul_I_eq_I
    (by rw [← geodesicLine_zero, geodesicLine_geodesicBetween_zero] :
      (geodesicBetween UpperHalfPlane.I T₁) • UpperHalfPlane.I = UpperHalfPlane.I)
  obtain ⟨θ₂, hθ₂_le, hθ₂⟩ := exists_rotation_abs_le_pi_div_two_of_smul_I_eq_I
    (by rw [← geodesicLine_zero, geodesicLine_geodesicBetween_zero] :
      (geodesicBetween UpperHalfPlane.I T₂) • UpperHalfPlane.I = UpperHalfPlane.I)
  have hgb1 := geodesicBetween_I_geodesicLine_one hd
  have hang₁ : UpperHalfPlane.interiorAngle UpperHalfPlane.I (geodesicLine 1 d) T₁ =
      2 * |θ₁| := by
    rw [UpperHalfPlane.interiorAngle_def, hgb1, hθ₁, geodesicAngle_one_rotation hθ₁_le]
  have hang₂ : UpperHalfPlane.interiorAngle UpperHalfPlane.I (geodesicLine 1 d) T₂ =
      2 * |θ₂| := by
    rw [UpperHalfPlane.interiorAngle_def, hgb1, hθ₂, geodesicAngle_one_rotation hθ₂_le]
  have habs_eq : |θ₁| = |θ₂| := by linarith
  have hre_neg_of_nonneg : ∀ {T : ℍ} {θ : ℝ}, 0 < dist UpperHalfPlane.I T →
      geodesicBetween UpperHalfPlane.I T = ↑(rotation θ) → |θ| ≤ Real.pi / 2 → 0 ≤ θ →
      T.re ≤ 0 := by
    intro T θ hdT hθ hθ_le hθ0
    have hT_eq : T = rotation θ • UpperHalfPlane.mk ⟨0, Real.exp (dist UpperHalfPlane.I T)⟩
        (Real.exp_pos _) := by
      have hc := geodesicLine_geodesicBetween_dist UpperHalfPlane.I T
      rw [hθ, geodesicLine_def, UpperHalfPlane.pslMk_smul] at hc; exact hc.symm
    set y := Real.exp (dist UpperHalfPlane.I T)
    have hy1 : 1 < y := Real.one_lt_exp_iff.2 hdT
    have hy0 : 0 < y := Real.exp_pos _
    have hD : 0 < Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2 := by
      rcases eq_or_ne (Real.sin θ) 0 with hs | hs
      · have hc : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
        rw [hc, hs]; norm_num
      · nlinarith [sq_pos_of_ne_zero hs, sq_pos_of_pos hy0, sq_nonneg (Real.cos θ)]
    have hcoe : (T : ℂ) = ((Real.sin θ : ℂ) + Complex.I * y * Real.cos θ) /
        ((Real.cos θ : ℂ) - Complex.I * y * Real.sin θ) := by
      rw [hT_eq, UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Algebra.algebraMap_self_apply, Complex.ofReal_neg]
      rw [show (⟨0, y⟩ : ℂ) = Complex.I * y by simp [Complex.ext_iff]]; congr 1 <;> ring
    have hden : Complex.normSq ((Real.cos θ : ℂ) - Complex.I * y * Real.sin θ) =
        Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have hre_formula : T.re = Real.sin θ * Real.cos θ * (1 - y ^ 2) /
        (Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2) := by
      rw [← UpperHalfPlane.coe_re, hcoe, Complex.div_re, hden]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hre_formula]
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0
      ((abs_le.1 hθ_le).2.trans (by linarith [Real.pi_pos]))
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [(abs_le.1 hθ_le).1], (abs_le.1 hθ_le).2⟩
    have h1y : 1 - y ^ 2 ≤ 0 := by nlinarith
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsin_nn hcos_nn) h1y) hD.le
  have hθ₁_neg : θ₁ < 0 := by
    by_contra! h0; linarith [hre_neg_of_nonneg (dist_pos.2 hT₁_ne) hθ₁ hθ₁_le h0]
  have hθ₂_neg : θ₂ < 0 := by
    by_contra! h0; linarith [hre_neg_of_nonneg (dist_pos.2 hT₂_ne) hθ₂ hθ₂_le h0]
  rw [abs_of_neg hθ₁_neg, abs_of_neg hθ₂_neg] at habs_eq
  calc T₁ = geodesicLine (geodesicBetween UpperHalfPlane.I T₁) (dist UpperHalfPlane.I T₁) :=
        (geodesicLine_geodesicBetween_dist _ _).symm
    _ = geodesicLine (↑(rotation θ₂)) (dist UpperHalfPlane.I T₂) := by
        rw [hθ₁, show θ₁ = θ₂ by linarith, hdist]
    _ = T₂ := by rw [← hθ₂, geodesicLine_geodesicBetween_dist]

/-- **Lemma 3.3 (`\label{lemma:congruence}`, `main.tex`, lines 192–224)**:
the two triangles `[v_i, p_i, t_{i + (n+1)/2}]` and `[v_{i + (n+1)/2}, p_i, t_i]` defining
the `i`-th butterfly `B_i` are congruent under an orientation-reversing hyperbolic isometry. -/
theorem butterfly_triangles_congruent {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    ∃ f : ℍ ≃ᵢ ℍ,
      f (P.vertex i) = P.vertex (oppSideIdx n i + 1) ∧
      f (diagInter P h i) = diagInter P h i ∧
      f (oppProj P h (oppSideIdx n i + 1)) = oppProj P h i ∧
      f '' UpperHalfPlane.triangle (P.vertex i) (diagInter P h i)
        (oppProj P h (oppSideIdx n i + 1)) =
        UpperHalfPlane.triangle (P.vertex (oppSideIdx n i + 1)) (diagInter P h i)
          (oppProj P h i) := by
  let j := oppSideIdx n i + 1
  let p := diagInter P h i; let v₁ := P.vertex i; let v₂ := P.vertex j
  let t₁ := oppProj P h i; let t₂ := oppProj P h j
  let g₁ := geodesicBetween p v₁; let g₂ := geodesicBetween p v₂
  let h₁ : ℍ ≃ᵢ ℍ := IsometryEquiv.constSMul g₁⁻¹
  let h₂ : ℍ ≃ᵢ ℍ := IsometryEquiv.constSMul g₂⁻¹
  let ρ := TauCeti.UpperHalfPlane.geodesicReflection 1
  let f : ℍ ≃ᵢ ℍ := (h₁.trans ρ).trans h₂.symm
  have hd_eq : dist p v₁ = dist p v₂ := by
    rw [dist_comm p v₁, dist_comm p v₂]; exact dist_vertex_diagInter_eq P h i
  have h₁_p : h₁ p = UpperHalfPlane.I := inv_geodesicBetween_smul_left p v₁
  have h₁_v₁ : h₁ v₁ = geodesicLine 1 (dist p v₁) := inv_geodesicBetween_smul_right p v₁
  have h₂_p : h₂ p = UpperHalfPlane.I := inv_geodesicBetween_smul_left p v₂
  have h₂_v₂ : h₂ v₂ = geodesicLine 1 (dist p v₁) := by
    rw [hd_eq]; exact inv_geodesicBetween_smul_right p v₂
  have hρ_I : ρ UpperHalfPlane.I = UpperHalfPlane.I := by
    have h0 := geodesicReflection_geodesicLine 1 0
    rwa [geodesicLine_zero, one_smul] at h0
  have hρ_d : ρ (geodesicLine 1 (dist p v₁)) = geodesicLine 1 (dist p v₁) :=
    geodesicReflection_geodesicLine 1 (dist p v₁)
  have hf_p : f p = p := h₂.injective (by simp only [f, IsometryEquiv.trans_apply, h₁_p, hρ_I,
    h₂.apply_symm_apply, h₂_p])
  have hf_v₁ : f v₁ = v₂ := h₂.injective (by simp only [f, IsometryEquiv.trans_apply, h₁_v₁, hρ_d,
    h₂.apply_symm_apply, h₂_v₂])
  have ht₂_re : 0 < (ρ (h₁ t₂)).re := by
    have ht₂_l : t₂ ∈ leftHalfPlane g₁ := by
      rw [← rightHalfPlane_geodesicBetween_swap (diagInter_ne_endpoints P h i).1,
        geodesicBetween_vertex_diagInter_eq]
      exact oppProj_next_mem_rightHalfPlane_projLine P h i
    have hlt : (h₁ t₂).re < 0 := (mem_leftHalfPlane_iff g₁ t₂).1 ht₂_l
    change (TauCeti.UpperHalfPlane.geodesicReflection 1 (h₁ t₂)).re > 0
    rw [geodesicReflection_one, imaginaryAxisReflection_re]; linarith
  have ht₁_re : 0 < (h₂ t₁).re := by
    have ht₁_r : t₁ ∈ rightHalfPlane g₂ := by
      rw [← leftHalfPlane_geodesicBetween_swap (diagInter_ne_endpoints P h i).2.2.1,
        geodesicBetween_oppVertex_diagInter_eq]
      exact oppProj_mem_leftHalfPlane_oppNextProjLine P h i
    exact (mem_rightHalfPlane_iff g₂ t₁).1 ht₁_r
  have hdist_T : dist UpperHalfPlane.I (ρ (h₁ t₂)) = dist UpperHalfPlane.I (h₂ t₁) := by
    calc dist UpperHalfPlane.I (ρ (h₁ t₂))
        = dist (ρ UpperHalfPlane.I) (ρ (h₁ t₂)) := by rw [hρ_I]
      _ = dist (h₁ p) (h₁ t₂) := by rw [ρ.isometry.dist_eq, h₁_p]
      _ = dist p t₂ := (isometry_smul ℍ g₁⁻¹).dist_eq p t₂
      _ = dist p t₁ := dist_diagInter_oppProj_eq P h i
      _ = dist (h₂ p) (h₂ t₁) := ((isometry_smul ℍ g₂⁻¹).dist_eq p t₁).symm
      _ = dist UpperHalfPlane.I (h₂ t₁) := by rw [h₂_p]
  have hang_T : UpperHalfPlane.interiorAngle UpperHalfPlane.I
      (geodesicLine 1 (dist p v₁)) (ρ (h₁ t₂)) =
      UpperHalfPlane.interiorAngle UpperHalfPlane.I (geodesicLine 1 (dist p v₁)) (h₂ t₁) := by
    have h1 : UpperHalfPlane.interiorAngle UpperHalfPlane.I
        (geodesicLine 1 (dist p v₁)) (ρ (h₁ t₂)) =
        UpperHalfPlane.interiorAngle UpperHalfPlane.I
          (geodesicLine 1 (dist p v₁)) (h₁ t₂) := by
      have hne1 : (.inl UpperHalfPlane.I : ℍ ⊕ OnePoint ℝ) ≠ .inl (geodesicLine 1 (dist p v₁)) := by
        apply Sum.inl_injective.ne
        rw [← h₁_p, ← h₁_v₁]
        exact h₁.injective.ne (diagInter_ne_endpoints P h i).1
      have hne2 : (.inl UpperHalfPlane.I : ℍ ⊕ OnePoint ℝ) ≠ .inl (h₁ t₂) := by
        apply Sum.inl_injective.ne
        rw [← h₁_p]
        exact h₁.injective.ne (diagInter_ne_endpoints P h i).2.2.2
      have hv := vertexAngle_extGeodesicReflection 1 hne1 hne2
      simp only [extGeodesicReflection_inl, vertexAngle_inl_inl_inl] at hv
      change UpperHalfPlane.interiorAngle (ρ UpperHalfPlane.I)
        (ρ (geodesicLine 1 (dist p v₁))) (ρ (h₁ t₂)) = _ at hv
      rwa [hρ_I, hρ_d] at hv
    rw [h1]
    conv_lhs => rw [← h₁_p, ← h₁_v₁]
    conv_rhs => rw [← h₂_p, ← h₂_v₂]
    simp only [h₁, h₂, IsometryEquiv.constSMul_apply]
    dsimp only [p, v₁, v₂, t₁, t₂]
    rw [TauCeti.UpperHalfPlane.interiorAngle_smul g₁⁻¹
        (diagInter_ne_endpoints P h i).1 (diagInter_ne_endpoints P h i).2.2.2,
      TauCeti.UpperHalfPlane.interiorAngle_smul g₂⁻¹
        (diagInter_ne_endpoints P h i).2.2.1 (diagInter_ne_endpoints P h i).2.1,
      ← butterflyAnglePhi_def, UpperHalfPlane.interiorAngle_comm (diagInter P h i)]
    exact butterflyAnglePhi_eq_right P h i
  have hT_eq : ρ (h₁ t₂) = h₂ t₁ := eq_of_dist_I_eq_of_interiorAngle_eq_of_re_pos
    (dist_pos.2 (diagInter_ne_endpoints P h i).1) hdist_T hang_T ht₂_re ht₁_re
  have hf_t₂ : f t₂ = t₁ := h₂.injective (by simp only [f, IsometryEquiv.trans_apply, hT_eq,
    h₂.apply_symm_apply])
  refine ⟨f, hf_v₁, hf_p, hf_t₂, ?_⟩
  have hnot_col : t₂ ∉ Set.range (geodesicLine (geodesicBetween v₁ p)) := by
    rw [geodesicBetween_vertex_diagInter_eq]
    have hleft_swap : t₂ ∈ leftHalfPlane (geodesicBetween v₁ t₁ * pslS) := by
      rw [leftHalfPlane_mul_pslS]; exact oppProj_next_mem_rightHalfPlane_projLine P h i
    rw [← range_geodesicLine_mul_pslS]
    exact notMem_range_geodesicLine_of_mem_leftHalfPlane hleft_swap
  have hnot_col' : h₁ t₂ ∉ Set.range (geodesicLine (geodesicBetween (h₁ v₁) (h₁ p))) := by
    intro hm
    have hsmul := smul_geodesicLine g₁⁻¹ (geodesicBetween v₁ p)
    rw [← geodesicBetween_smul g₁⁻¹ (diagInter_ne_endpoints P h i).1.symm] at hsmul
    obtain ⟨s, hs⟩ := hm
    simp only [h₁, IsometryEquiv.constSMul_apply] at hs
    rw [← hsmul] at hs
    exact hnot_col ⟨s, (MulAction.injective g₁⁻¹) hs⟩
  have ht₂_ne_v₁ : t₂ ≠ v₁ := fun heq ↦ hnot_col
    (heq ▸ mem_range_geodesicLine_geodesicBetween_left _ _)
  have ht₁_ne_v₂ : t₁ ≠ v₂ := by
    intro heq
    apply notMem_range_geodesicLine_of_mem_leftHalfPlane
      (oppProj_mem_leftHalfPlane_oppNextProjLine P h i)
    change t₁ ∈ Set.range (geodesicLine (geodesicBetween v₂ t₂))
    rw [heq]; exact mem_range_geodesicLine_geodesicBetween_left _ _
  have htri_h₁ : h₁ '' UpperHalfPlane.triangle v₁ p t₂ =
      UpperHalfPlane.triangle (h₁ v₁) (h₁ p) (h₁ t₂) := by
    simp only [h₁, IsometryEquiv.constSMul_apply]
    change (fun z ↦ g₁⁻¹ • z) '' UpperHalfPlane.triangle v₁ p t₂ = _
    rw [← TauCeti.UpperHalfPlane.smul_triangle g₁⁻¹
      (diagInter_ne_endpoints P h i).1.symm (diagInter_ne_endpoints P h i).2.2.2 ht₂_ne_v₁]
    rfl
  have htri_h₂ : h₂ '' UpperHalfPlane.triangle v₂ p t₁ =
      UpperHalfPlane.triangle (ρ (h₁ v₁)) (ρ (h₁ p)) (ρ (h₁ t₂)) := by
    rw [h₁_v₁, h₁_p, hρ_d, hρ_I, hT_eq, ← h₂_v₂, ← h₂_p]
    simp only [h₂, IsometryEquiv.constSMul_apply]
    change (fun z ↦ g₂⁻¹ • z) '' UpperHalfPlane.triangle v₂ p t₁ = _
    rw [← TauCeti.UpperHalfPlane.smul_triangle g₂⁻¹
      (diagInter_ne_endpoints P h i).2.2.1.symm (diagInter_ne_endpoints P h i).2.1 ht₁_ne_v₂]
    rfl
  have hf_img : f '' UpperHalfPlane.triangle v₁ p t₂ =
      h₂.symm '' (ρ '' (h₁ '' UpperHalfPlane.triangle v₁ p t₂)) := by
    ext z; simp only [Set.mem_image]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ ⟨ρ (h₁ w), ⟨h₁ w, ⟨w, hw, rfl⟩, rfl⟩, hwz⟩,
      fun ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hwz⟩ ↦ ⟨w, hw, hwz⟩⟩
  rw [hf_img, htri_h₁, geodesicReflection_one_triangle
    (h₁.injective.ne (diagInter_ne_endpoints P h i).1.symm)
    (h₁.injective.ne (diagInter_ne_endpoints P h i).2.2.2)
    (h₁.injective.ne ht₂_ne_v₁) hnot_col', ← htri_h₂]
  ext z; simp only [Set.mem_image]
  exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hwz⟩ ↦ by
      rw [← hwz, IsometryEquiv.symm_apply_apply]; exact hw,
    fun hz ↦ ⟨h₂ z, ⟨z, hz, rfl⟩, h₂.symm_apply_apply z⟩⟩

/-! ### Angle Sum and Butterfly Area Consequences -/

/-- Each interior angle `P.interiorAngle i` splits into `α_i + α_{oppSideIdx n i}`. -/
lemma interiorAngle_eq_alpha_add_alpha_opp {n : ℕ} [NeZero n]
    (P : CompactConvexPolygon n) {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) :
    P.interiorAngle i = butterflyAngleAlpha P h i + butterflyAngleAlpha P h (oppSideIdx n i) := by
  let j := oppSideIdx n i + 1
  let k := oppSideIdx n i
  have hk_add : oppSideIdx n k + 1 = i := by
    rw [oppSideIdx_oppSideIdx_eq_sub_one h.odd i, sub_add_cancel]
  have h1 : P.interiorAngle i =
      UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h j) (oppProj P h k) := by
    rw [P.interiorAngle_def, UpperHalfPlane.interiorAngle_comm,
      UpperHalfPlane.interiorAngle_def, ← geodesicBetween_vertex_oppProj_next_eq P h i,
      ← geodesicBetween_vertex_oppProj_opp_eq P h i, ← UpperHalfPlane.interiorAngle_def]
  have h_add : UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h j) (oppProj P h k) =
      UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h j) (oppProj P h i) +
        UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h i) (oppProj P h k) := by
    refine TauCeti.UpperHalfPlane.interiorAngle_add ?_ ?_ ?_
    · rw [geodesicBetween_vertex_oppProj_next_eq]
      exact oppProj_mem_leftHalfPlane_side P h (oppSideIdx_ne_self P.three_le h.odd i).symm
    · rw [geodesicBetween_vertex_oppProj_next_eq]
      refine oppProj_mem_leftHalfPlane_side P h ?_
      rw [oppSideIdx_oppSideIdx_eq_sub_one h.odd i]
      exact fun heq ↦ P.vertex_ne_vertex_sub_one i (congrArg P.vertex heq)
    · have h_k_mem := oppProj_mem_leftHalfPlane_oppNextProjLine P h k
      dsimp only [k] at h_k_mem ⊢; rwa [hk_add] at h_k_mem
  have h_left : UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h j) (oppProj P h i) =
      butterflyAngleAlpha P h i := by
    rw [← interiorAngle_vertex_diagInter_eq_alpha P h i,
      UpperHalfPlane.interiorAngle_def (P.vertex i) (oppProj P h j) (oppProj P h i),
      UpperHalfPlane.interiorAngle_def, geodesicBetween_vertex_diagInter_eq, geodesicAngle_comm]
  have h_right : UpperHalfPlane.interiorAngle (P.vertex i) (oppProj P h i) (oppProj P h k) =
      butterflyAngleAlpha P h k := by
    have hgb := geodesicBetween_oppVertex_diagInter_eq P h k
    have h_alpha := butterflyAngleAlpha_def P h k
    dsimp only [k] at hgb h_alpha ⊢; rw [hk_add] at hgb h_alpha
    rw [h_alpha, UpperHalfPlane.interiorAngle_comm, UpperHalfPlane.interiorAngle_def,
      UpperHalfPlane.interiorAngle_def, hgb]
  rw [h1, h_add, h_left, h_right]

/-- The sum of all interior angles of `P` equals `2 ∑_{i=1}^n α_i` (`main.tex`, line 242). -/
theorem sum_interiorAngle_eq_two_mul_sum_alpha {n : ℕ} [NeZero n] (P : CompactConvexPolygon n)
    {w : ℝ} (h : P.IsOrdinaryReduced w) :
    ∑ j : Fin n, P.interiorAngle j = 2 * ∑ i : Fin n, butterflyAngleAlpha P h i := by
  simp_rw [interiorAngle_eq_alpha_add_alpha_opp P h, Finset.sum_add_distrib]
  have hshift : ∑ i : Fin n, butterflyAngleAlpha P h (oppSideIdx n i) =
      ∑ i : Fin n, butterflyAngleAlpha P h i := by
    let e : Fin n ≃ Fin n := Equiv.addRight ⟨n / 2, Nat.div_lt_self (NeZero.pos n) (by decide)⟩
    have he : ∀ i : Fin n, oppSideIdx n i = e i := fun i ↦ oppSideIdx_def n i
    simp_rw [he]; exact Equiv.sum_comp e (fun k ↦ butterflyAngleAlpha P h k)
  rw [hshift, two_mul]

/-- The hyperbolic area of each butterfly `B_i` is `π - 2 φ_i - 2 α_i`
(`main.tex`, line 242). -/
theorem volume_butterfly {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    (MeasureTheory.volume (butterfly P h i)).toReal =
      Real.pi - 2 * butterflyAnglePhi P h i - 2 * butterflyAngleAlpha P h i := by
  let j := oppSideIdx n i + 1
  let T₁ := UpperHalfPlane.triangle (P.vertex i) (diagInter P h i) (oppProj P h j)
  let T₂ := UpperHalfPlane.triangle (P.vertex j) (diagInter P h i) (oppProj P h i)
  let g₁ := geodesicBetween (P.vertex i) (oppProj P h i)
  have hnot_col₁ : oppProj P h j ∉ Set.range (geodesicLine (geodesicBetween (P.vertex i)
      (diagInter P h i))) := by
    rw [geodesicBetween_vertex_diagInter_eq]
    have hleft_swap : oppProj P h j ∈ leftHalfPlane (g₁ * pslS) := by
      rw [leftHalfPlane_mul_pslS]; exact oppProj_next_mem_rightHalfPlane_projLine P h i
    rw [← range_geodesicLine_mul_pslS]
    exact notMem_range_geodesicLine_of_mem_leftHalfPlane hleft_swap
  have hnot_col₂ : oppProj P h i ∉ Set.range (geodesicLine (geodesicBetween (P.vertex j)
      (diagInter P h i))) := by
    rw [geodesicBetween_oppVertex_diagInter_eq]
    exact notMem_range_geodesicLine_of_mem_leftHalfPlane
      (oppProj_mem_leftHalfPlane_oppNextProjLine P h i)
  have hT₁_sub : T₁ ⊆ closure (rightHalfPlane g₁) :=
    TauCeti.UpperHalfPlane.triangle_subset_closure_rightHalfPlane
      (diagInter_ne_endpoints P h i).1.symm hnot_col₁
      (by rw [closure_rightHalfPlane]
          exact Or.inr (mem_range_geodesicLine_geodesicBetween_left _ _))
      (by rw [closure_rightHalfPlane]
          exact Or.inr
            (geodesicSegment_subset_range_geodesicLine _ _ (diagInter_mem_leftSeg P h i)))
      (subset_closure (oppProj_next_mem_rightHalfPlane_projLine P h i))
  have hT₂_sub : T₂ ⊆ closure (leftHalfPlane g₁) :=
    TauCeti.UpperHalfPlane.triangle_subset_closure_leftHalfPlane
      (diagInter_ne_endpoints P h i).2.2.1.symm hnot_col₂
      (subset_closure (oppVertex_next_mem_leftHalfPlane_projLine P h i))
      (by rw [closure_leftHalfPlane]
          exact Or.inr
            (geodesicSegment_subset_range_geodesicLine _ _ (diagInter_mem_leftSeg P h i)))
      (by rw [closure_leftHalfPlane]
          exact Or.inr (mem_range_geodesicLine_geodesicBetween_right _ _))
  have hinter_sub : T₁ ∩ T₂ ⊆ Set.range (geodesicLine g₁) := by
    intro z ⟨hz₁, hz₂⟩
    have hr := hT₁_sub hz₁; have hl := hT₂_sub hz₂
    rw [closure_rightHalfPlane] at hr; rw [closure_leftHalfPlane] at hl
    rcases hr with hr | hg
    · rcases hl with hl | hg
      · linarith [(mem_leftHalfPlane_iff g₁ z).1 hl, (mem_rightHalfPlane_iff g₁ z).1 hr]
      · exact hg
    · exact hg
  have hvol_union : MeasureTheory.volume (T₁ ∪ T₂) =
      MeasureTheory.volume T₁ + MeasureTheory.volume T₂ := by
    have hmu := MeasureTheory.measure_union_add_inter (μ := MeasureTheory.volume) T₁
      (UpperHalfPlane.measurableSet_triangle (P.vertex j) (diagInter P h i) (oppProj P h i))
    rw [MeasureTheory.measure_mono_null hinter_sub
      (TauCeti.UpperHalfPlane.volume_range_geodesicLine g₁), add_zero] at hmu
    exact hmu
  have h90_1 : UpperHalfPlane.interiorAngle (oppProj P h j) (P.vertex i) (diagInter P h i) =
      Real.pi / 2 := by
    have hj_opp : oppSideIdx n j = i := oppSideIdx_oppSideIdx_add_one h.odd i
    have h90 := interiorAngle_oppProj_left P h j
    dsimp only [j] at h90 ⊢
    rw [hj_opp] at h90
    rw [UpperHalfPlane.interiorAngle_comm, UpperHalfPlane.interiorAngle_def,
      geodesicBetween_oppProj_next_diagInter_eq, ← UpperHalfPlane.interiorAngle_def]
    exact h90
  have h90_2 : UpperHalfPlane.interiorAngle (oppProj P h i) (P.vertex j) (diagInter P h i) =
      Real.pi / 2 := by
    have h90 := interiorAngle_oppProj_right P h i
    rw [UpperHalfPlane.interiorAngle_comm, UpperHalfPlane.interiorAngle_def,
      geodesicBetween_oppProj_diagInter_eq, ← UpperHalfPlane.interiorAngle_def]
    exact h90
  have hvol_T₁ : MeasureTheory.volume T₁ =
      ENNReal.ofReal (Real.pi / 2 - butterflyAnglePhi P h i - butterflyAngleAlpha P h i) := by
    dsimp only [T₁, j] at *
    rw [TauCeti.UpperHalfPlane.volume_triangle (diagInter_ne_endpoints P h i).1.symm hnot_col₁,
      UpperHalfPlane.interiorAngle_comm (diagInter P h i) (P.vertex i)
        (oppProj P h (oppSideIdx n i + 1)),
      interiorAngle_vertex_diagInter_eq_alpha P h i, ← butterflyAnglePhi_def, h90_1]
    congr 1; ring
  have hvol_T₂ : MeasureTheory.volume T₂ =
      ENNReal.ofReal (Real.pi / 2 - butterflyAnglePhi P h i - butterflyAngleAlpha P h i) := by
    dsimp only [T₂, j] at *
    rw [TauCeti.UpperHalfPlane.volume_triangle (diagInter_ne_endpoints P h i).2.2.1.symm hnot_col₂,
      UpperHalfPlane.interiorAngle_comm (P.vertex (oppSideIdx n i + 1)) (oppProj P h i)
        (diagInter P h i),
      ← butterflyAngleAlpha_def, ← butterflyAnglePhi_eq_right P h i, h90_2]
    congr 1; ring
  have hnonneg : 0 ≤ Real.pi / 2 - butterflyAnglePhi P h i - butterflyAngleAlpha P h i := by
    dsimp only [j] at *
    have hsum := TauCeti.UpperHalfPlane.interiorAngle_add_add_le_pi
      (diagInter_ne_endpoints P h i).1.symm hnot_col₁
    rw [UpperHalfPlane.interiorAngle_comm (diagInter P h i) (P.vertex i)
        (oppProj P h (oppSideIdx n i + 1)),
      interiorAngle_vertex_diagInter_eq_alpha P h i, ← butterflyAnglePhi_def, h90_1] at hsum
    linarith
  rw [butterfly_def]
  change (MeasureTheory.volume (T₁ ∪ T₂)).toReal = _
  rw [hvol_union, hvol_T₁, hvol_T₂, ← ENNReal.ofReal_add hnonneg hnonneg,
    ENNReal.toReal_ofReal (by linarith)]
  ring

end Papers.arxiv_2403_11360
