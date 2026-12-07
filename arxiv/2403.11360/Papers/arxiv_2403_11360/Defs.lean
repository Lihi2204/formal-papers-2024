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

public import PaperLib.Geometry.Hyperbolic.ReducedPolygon
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation

/-!
# Core Definitions for Ordinary Hyperbolic Reduced Polygons

Formalizes the geometric objects and analytic functions introduced in Sections 2–4 of
Ádám Sagmeister, *On the area of ordinary hyperbolic reduced polygons* (`arXiv:2403.11360v2`):
* opposite-side orthogonal projection points `oppProj`,
* butterfly diagonal intersection points `diagInter`,
* butterflies `butterfly` as unions of two hyperbolic triangles,
* butterfly angles `butterflyAnglePhi` (`φ_i`) and `butterflyAngleAlpha` (`α_i`),
* the area-angle functions `funcR`, `funcG`, `funcF`, and `areaAngleFn` (`F_w = f_w ∘ g_w`).

## Main declarations

* `Papers.arxiv_2403_11360.oppProj`: orthogonal projection `t_i` of `P.vertex i` onto the
  opposite side `P.side (oppSideIdx n i)`.
* `Papers.arxiv_2403_11360.diagInter`: intersection point `p_i` of `[v_i, t_i]` and
  `[v_{i + (n+1)/2}, t_{i + (n+1)/2}]`.
* `Papers.arxiv_2403_11360.butterfly`: the `i`-th butterfly
  `[v_i, p_i, t_{i + (n+1)/2}] ∪ [v_{i + (n+1)/2}, p_i, t_i]`.
* `Papers.arxiv_2403_11360.butterflyAnglePhi`, `Papers.arxiv_2403_11360.butterflyAngleAlpha`:
  the butterfly angles `φ_i` and `α_i`.
* `Papers.arxiv_2403_11360.funcR`, `Papers.arxiv_2403_11360.funcG`,
  `Papers.arxiv_2403_11360.funcF`, `Papers.arxiv_2403_11360.areaAngleFn`: the auxiliary
  functions `r_w`, `g_w`, `f_w`, and `F_w = f_w ∘ g_w`.

## Source correspondence

* `main.tex` (v1), Section 3 (lines 153–190) and Section 4
  (lines 228–231, 304–306).

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti (pslS)
open TauCeti.UpperHalfPlane TauCeti.UpperHalfPlane.CompactConvexPolygon
open scoped MatrixGroups Real Pointwise

namespace Papers.arxiv_2403_11360

/-! ### Index arithmetic for odd-gons -/

private lemma one_le_half_of_three_le_odd {m : ℕ} (h3 : 3 ≤ 2 * m + 1) : 1 ≤ m := by
  omega

private lemma mod_odd_eq {a N : ℕ} (ha : a < 2 * N) :
    (a % N = a ∧ a < N) ∨ (a % N = a - N ∧ N ≤ a) := by
  rcases lt_or_ge a N with hlt | hge
  · exact Or.inl ⟨Nat.mod_eq_of_lt hlt, hlt⟩
  · have hlt2 : a - N < N := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    exact Or.inr ⟨rfl, hge⟩

private lemma val_oppSideIdx (m : ℕ) (i : Fin (2 * m + 1)) :
    (oppSideIdx (2 * m + 1) i).val = (i.val + m) % (2 * m + 1) := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp only [oppSideIdx_def, Fin.val_add, hdiv]

private lemma val_add_one_odd {m : ℕ} (hm : 1 ≤ m) (i : Fin (2 * m + 1)) :
    (i + 1).val = (i.val + 1) % (2 * m + 1) := by
  have hlt : 1 < 2 * m + 1 := by omega
  have h1 : (1 : Fin (2 * m + 1)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt hlt]
  rw [Fin.val_add, h1]

private lemma idx_ne_oppSideIdx {m : ℕ} (hm : 1 ≤ m) (i : Fin (2 * m + 1)) :
    i ≠ oppSideIdx (2 * m + 1) i := by
  intro heq
  have hi := i.isLt
  have hval := congrArg Fin.val heq
  rw [val_oppSideIdx m] at hval
  rcases mod_odd_eq (by omega : i.val + m < 2 * (2 * m + 1)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma idx_ne_oppSideIdx_add_one {m : ℕ} (hm : 1 ≤ m) (i : Fin (2 * m + 1)) :
    i ≠ oppSideIdx (2 * m + 1) i + 1 := by
  intro heq
  have hi := i.isLt
  have hval := congrArg Fin.val heq
  rw [val_add_one_odd hm, val_oppSideIdx m] at hval
  rcases mod_odd_eq (by omega : i.val + m < 2 * (2 * m + 1)) with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1] at hval
    rcases mod_odd_eq (by omega : i.val + m + 1 < 2 * (2 * m + 1)) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      omega
  · rw [h1] at hval
    rcases mod_odd_eq (by omega : i.val + m - (2 * m + 1) + 1 < 2 * (2 * m + 1)) with
      ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega

/-! ### Opposite-side orthogonal projections `t_i` -/

/-- The orthogonal projection `t_i` of `P.vertex i` onto the opposite side
`P.side (oppSideIdx n i)`. -/
def oppProj {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ} (h : P.IsOrdinaryReduced w)
    (i : Fin n) : ℍ :=
  Classical.choose ((isOrdinaryReduced_iff.1 h).2.2 i)

/-- Unfolded definition of `oppProj`. -/
theorem oppProj_def {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    oppProj P h i = Classical.choose ((isOrdinaryReduced_iff.1 h).2.2 i) := by
  rfl

/-- `oppProj P h i` lies on the opposite side `P.side (oppSideIdx n i)`. -/
theorem oppProj_mem_side {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) : oppProj P h i ∈ P.side (oppSideIdx n i) :=
  (Classical.choose_spec ((isOrdinaryReduced_iff.1 h).2.2 i)).1

/-- `oppProj P h i` is distinct from the left endpoint `P.vertex (oppSideIdx n i)`. -/
theorem oppProj_ne_left {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) : oppProj P h i ≠ P.vertex (oppSideIdx n i) :=
  (Classical.choose_spec ((isOrdinaryReduced_iff.1 h).2.2 i)).2.1

/-- `oppProj P h i` is distinct from the right endpoint `P.vertex (oppSideIdx n i + 1)`. -/
theorem oppProj_ne_right {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) : oppProj P h i ≠ P.vertex (oppSideIdx n i + 1) :=
  (Classical.choose_spec ((isOrdinaryReduced_iff.1 h).2.2 i)).2.2.1

/-- The angle at `oppProj P h i` between `P.vertex i` and `P.vertex (oppSideIdx n i)` is `π / 2`. -/
theorem interiorAngle_oppProj_left {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    UpperHalfPlane.interiorAngle (oppProj P h i) (P.vertex i) (P.vertex (oppSideIdx n i)) =
      Real.pi / 2 :=
  (Classical.choose_spec ((isOrdinaryReduced_iff.1 h).2.2 i)).2.2.2.1

/-- The geodesic distance from `P.vertex i` to `oppProj P h i` equals `w`. -/
theorem dist_vertex_oppProj {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) : dist (P.vertex i) (oppProj P h i) = w :=
  (Classical.choose_spec ((isOrdinaryReduced_iff.1 h).2.2 i)).2.2.2.2

/-- `oppProj P h i` is distinct from `P.vertex i`. -/
theorem oppProj_ne_vertex {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) : oppProj P h i ≠ P.vertex i := by
  intro heq
  have hd := dist_vertex_oppProj P h i
  rw [← heq, dist_self] at hd
  exact h.pos_width.ne hd

/-- `oppProj P h i` lies in the carrier of `P`. -/
theorem oppProj_mem_carrier {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) : oppProj P h i ∈ P.carrier :=
  P.side_subset_carrier (oppSideIdx n i) (oppProj_mem_side P h i)

/-- `oppProj P h i` lies on the geodesic line through the opposite edge. -/
theorem oppProj_mem_range_oppSideGeodesic {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    oppProj P h i ∈
      Set.range (geodesicLine (geodesicBetween (P.vertex (oppSideIdx n i))
        (P.vertex (oppSideIdx n i + 1)))) := by
  have hm := oppProj_mem_side P h i
  rw [P.side_def] at hm
  exact geodesicSegment_subset_range_geodesicLine _ _ hm

/-- The parameter `s` of `oppProj P h i` along `geodesicBetween v_{i+m} v_{i+m+1}` satisfies
`0 < s < dist v_{i+m} v_{i+m+1}`. -/
theorem exists_param_oppProj {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    ∃ s ∈ Set.Ioo 0 (dist (P.vertex (oppSideIdx n i)) (P.vertex (oppSideIdx n i + 1))),
      geodesicLine (geodesicBetween (P.vertex (oppSideIdx n i))
        (P.vertex (oppSideIdx n i + 1))) s = oppProj P h i := by
  have hm := oppProj_mem_side P h i
  rw [P.side_def, mem_geodesicSegment_iff] at hm
  obtain ⟨s, hsIcc, hs⟩ := hm
  refine ⟨s, ⟨?_, ?_⟩, hs⟩
  · refine lt_of_le_of_ne hsIcc.1 ?_
    rintro rfl
    rw [geodesicLine_geodesicBetween_zero] at hs
    exact oppProj_ne_left P h i hs.symm
  · refine lt_of_le_of_ne hsIcc.2 ?_
    rintro htop
    rw [htop, geodesicLine_geodesicBetween_dist] at hs
    exact oppProj_ne_right P h i hs.symm

/-- For every edge `k ≠ oppSideIdx n i`, `oppProj P h i` lies strictly in the left half-plane
of `geodesicBetween (P.vertex k) (P.vertex (k + 1))`. -/
theorem oppProj_mem_leftHalfPlane_side {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) {i k : Fin n} (hk : k ≠ oppSideIdx n i) :
    oppProj P h i ∈ leftHalfPlane (geodesicBetween (P.vertex k) (P.vertex (k + 1))) := by
  obtain ⟨s, hs, hline⟩ := exists_param_oppProj P h i
  let gOpp := geodesicBetween (P.vertex (oppSideIdx n i)) (P.vertex (oppSideIdx n i + 1))
  let gSide := geodesicBetween (P.vertex k) (P.vertex (k + 1))
  have h0 : geodesicLine gOpp 0 ∈ closure (leftHalfPlane gSide) := by
    rw [geodesicLine_geodesicBetween_zero]
    exact P.vertex_mem_closure_leftHalfPlane k (oppSideIdx n i)
  have hd : geodesicLine gOpp (dist (P.vertex (oppSideIdx n i))
      (P.vertex (oppSideIdx n i + 1))) ∈ closure (leftHalfPlane gSide) := by
    rw [geodesicLine_geodesicBetween_dist]
    exact P.vertex_mem_closure_leftHalfPlane k (oppSideIdx n i + 1)
  have hne_range : Set.range (geodesicLine gOpp) ≠ Set.range (geodesicLine gSide) := by
    intro hrange
    have hmem : P.vertex (oppSideIdx n i) ∈ Set.range (geodesicLine gSide) := by
      rw [← hrange]
      exact mem_range_geodesicLine_geodesicBetween_left _ _
    have hmem' : P.vertex (oppSideIdx n i + 1) ∈ Set.range (geodesicLine gSide) := by
      rw [← hrange]
      exact mem_range_geodesicLine_geodesicBetween_right _ _
    by_cases h1 : oppSideIdx n i = k
    · exact hk h1.symm
    · by_cases h2 : oppSideIdx n i = k + 1
      · have h3 : oppSideIdx n i + 1 ≠ k := by
          intro heq
          have h3le := P.three_le
          obtain ⟨m, rfl⟩ := h.odd
          have hm := one_le_half_of_three_le_odd h3le
          have hklt := k.isLt
          have h1lt := (oppSideIdx (2 * m + 1) i).isLt
          have hval1 := congrArg Fin.val heq
          have hval2 := congrArg Fin.val h2
          rw [val_add_one_odd hm] at hval1 hval2
          rcases mod_odd_eq (by omega : (oppSideIdx (2 * m + 1) i).val + 1 < 2 * (2 * m + 1))
            with ⟨ha, _⟩ | ⟨ha, _⟩
          · rcases mod_odd_eq (by omega : k.val + 1 < 2 * (2 * m + 1)) with ⟨hb, _⟩ | ⟨hb, _⟩
            · rw [ha] at hval1; rw [hb] at hval2; omega
            · rw [ha] at hval1; rw [hb] at hval2; omega
          · rcases mod_odd_eq (by omega : k.val + 1 < 2 * (2 * m + 1)) with ⟨hb, _⟩ | ⟨hb, _⟩
            · rw [ha] at hval1; rw [hb] at hval2; omega
            · rw [ha] at hval1; rw [hb] at hval2; omega
        have h4 : oppSideIdx n i + 1 ≠ k + 1 := fun heq ↦ hk (add_right_cancel heq).symm
        exact P.vertex_notMem_range_geodesicLine h3 h4 hmem'
      · exact P.vertex_notMem_range_geodesicLine h1 h2 hmem
  rw [← hline]
  exact geodesicLine_mem_leftHalfPlane_of_mem_closure hs.1 hs.2 h0 hd hne_range

/-- The angle at `oppProj P h i` between `P.vertex i` and `P.vertex (oppSideIdx n i + 1)` is also
`π / 2` (supplementary to `interiorAngle_oppProj_left`). -/
theorem interiorAngle_oppProj_right {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    UpperHalfPlane.interiorAngle (oppProj P h i) (P.vertex i) (P.vertex (oppSideIdx n i + 1)) =
      Real.pi / 2 := by
  obtain ⟨s, hs, hline⟩ := exists_param_oppProj P h i
  let gOpp := geodesicBetween (P.vertex (oppSideIdx n i)) (P.vertex (oppSideIdx n i + 1))
  have hleft_line : geodesicBetween (oppProj P h i) (P.vertex (oppSideIdx n i)) =
      gOpp * ↑(dilation s) * pslS := by
    calc geodesicBetween (oppProj P h i) (P.vertex (oppSideIdx n i))
        = geodesicBetween (geodesicLine gOpp s) (geodesicLine gOpp 0) := by
          rw [hline, geodesicLine_geodesicBetween_zero]
      _ = geodesicBetween (geodesicLine gOpp 0) (geodesicLine gOpp s) *
            ↑(dilation (dist (geodesicLine gOpp 0) (geodesicLine gOpp s))) * pslS :=
          geodesicBetween_swap ((geodesicLine_injective gOpp).ne hs.1.ne)
      _ = gOpp * ↑(dilation s) * pslS := by
          rw [geodesicBetween_geodesicLine_of_lt gOpp hs.1, dilation_zero,
            dist_geodesicLine, zero_sub, abs_neg, abs_of_pos hs.1]
          simp
  have hright_line : geodesicBetween (oppProj P h i) (P.vertex (oppSideIdx n i + 1)) =
      gOpp * ↑(dilation s) := by
    calc geodesicBetween (oppProj P h i) (P.vertex (oppSideIdx n i + 1))
        = geodesicBetween (geodesicLine gOpp s)
            (geodesicLine gOpp (dist (P.vertex (oppSideIdx n i))
              (P.vertex (oppSideIdx n i + 1)))) := by
          rw [hline, geodesicLine_geodesicBetween_dist]
      _ = gOpp * ↑(dilation s) := geodesicBetween_geodesicLine_of_lt gOpp hs.2
  have hsupp : UpperHalfPlane.interiorAngle (oppProj P h i) (P.vertex i)
      (P.vertex (oppSideIdx n i)) +
      UpperHalfPlane.interiorAngle (oppProj P h i) (P.vertex i)
        (P.vertex (oppSideIdx n i + 1)) = Real.pi := by
    rw [UpperHalfPlane.interiorAngle_def, UpperHalfPlane.interiorAngle_def, hleft_line,
      hright_line, geodesicAngle_comm (geodesicBetween (oppProj P h i) (P.vertex i))
        (gOpp * ↑(dilation s) * pslS), geodesicAngle_mul_pslS_left,
      geodesicAngle_comm (geodesicBetween (oppProj P h i) (P.vertex i)) (gOpp * ↑(dilation s))]
    ring
  linarith [interiorAngle_oppProj_left P h i]

/-! ### Diagonal intersection points `p_i` and butterflies `B_i` -/

private lemma halfPlane_trichotomy (g : PSL(2, ℝ)) (z : ℍ) :
    z ∈ leftHalfPlane g ∨ z ∈ Set.range (geodesicLine g) ∨ z ∈ rightHalfPlane g := by
  rcases lt_trichotomy (g⁻¹ • z).re 0 with hlt | heq | hgt
  · exact Or.inl ((mem_leftHalfPlane_iff g z).2 hlt)
  · exact Or.inr (Or.inl ((mem_range_geodesicLine_iff g z).2 heq))
  · exact Or.inr (Or.inr ((mem_rightHalfPlane_iff g z).2 hgt))

private lemma notMem_rightHalfPlane_of_mem_leftHalfPlane {g : PSL(2, ℝ)} {z : ℍ}
    (hl : z ∈ leftHalfPlane g) : z ∉ rightHalfPlane g := by
  intro hr
  have h1 := (mem_leftHalfPlane_iff g z).1 hl
  have h2 := (mem_rightHalfPlane_iff g z).1 hr
  linarith

/-- Helper: `P.vertex i` is not on the opposite side's geodesic line. -/
theorem vertex_notMem_oppSideLine {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    P.vertex i ∉
      Set.range (geodesicLine (geodesicBetween (P.vertex (oppSideIdx n i))
        (P.vertex (oppSideIdx n i + 1)))) := by
  have h3 := P.three_le
  obtain ⟨m, rfl⟩ := h.odd
  exact P.vertex_notMem_range_geodesicLine
    (idx_ne_oppSideIdx (one_le_half_of_three_le_odd h3) i)
    (idx_ne_oppSideIdx_add_one (one_le_half_of_three_le_odd h3) i)

/-- Helper: `P.vertex (oppSideIdx n i + 1)` lies strictly in the left half-plane of
`geodesicBetween (P.vertex i) (oppProj P h i)`. -/
theorem oppVertex_next_mem_leftHalfPlane_projLine {n : ℕ} [NeZero n] (P : CompactConvexPolygon n)
    {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) :
    P.vertex (oppSideIdx n i + 1) ∈
      leftHalfPlane (geodesicBetween (P.vertex i) (oppProj P h i)) := by
  obtain ⟨s, hs, hline⟩ := exists_param_oppProj P h i
  let gOpp := geodesicBetween (P.vertex (oppSideIdx n i)) (P.vertex (oppSideIdx n i + 1))
  have hne_iv : P.vertex i ≠ P.vertex (oppSideIdx n i + 1) :=
    fun heq ↦ (vertex_notMem_oppSideLine P h i)
      (heq ▸ mem_range_geodesicLine_geodesicBetween_right _ _)
  have h_not_line : P.vertex (oppSideIdx n i) ∉
      Set.range (geodesicLine (geodesicBetween (P.vertex i)
        (P.vertex (oppSideIdx n i + 1)))) := by
    intro hm
    have hreq := range_geodesicLine_eq_of_mem
      (P.vertex_ne_vertex_add_one (oppSideIdx n i))
      hm (mem_range_geodesicLine_geodesicBetween_right _ _)
      (mem_range_geodesicLine_geodesicBetween_left _ _)
      (mem_range_geodesicLine_geodesicBetween_right _ _)
    exact (vertex_notMem_oppSideLine P h i)
      (hreq ▸ mem_range_geodesicLine_geodesicBetween_left _ _)
  have hleft_opp : P.vertex (oppSideIdx n i + 1) ∈
      leftHalfPlane (geodesicBetween (P.vertex i) (P.vertex (oppSideIdx n i))) := by
    have h3 := P.three_le
    obtain ⟨m, rfl⟩ := h.odd
    exact P.vertex_add_one_mem_leftHalfPlane
      (idx_ne_oppSideIdx (one_le_half_of_three_le_odd h3) i)
      (idx_ne_oppSideIdx_add_one (one_le_half_of_three_le_odd h3) i)
  have hright_opp1 : P.vertex (oppSideIdx n i) ∈
      rightHalfPlane (geodesicBetween (P.vertex i) (P.vertex (oppSideIdx n i + 1))) := by
    have hnotL := notMem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane hleft_opp
    rcases halfPlane_trichotomy
        (geodesicBetween (P.vertex i) (P.vertex (oppSideIdx n i + 1)))
        (P.vertex (oppSideIdx n i)) with hl | hrg | hr
    · exact absurd hl hnotL
    · exact absurd hrg h_not_line
    · exact hr
  have h_between2 : oppProj P h i ∈
      rightHalfPlane (geodesicBetween (P.vertex i) (P.vertex (oppSideIdx n i + 1))) := by
    rw [← leftHalfPlane_geodesicBetween_swap hne_iv]
    rw [← hline]
    have h0' : geodesicLine gOpp 0 ∈
        closure (leftHalfPlane (geodesicBetween (P.vertex (oppSideIdx n i + 1))
          (P.vertex i))) := by
      rw [geodesicLine_geodesicBetween_zero, closure_leftHalfPlane,
        leftHalfPlane_geodesicBetween_swap hne_iv]
      exact Or.inl hright_opp1
    have hd' : geodesicLine gOpp (dist (P.vertex (oppSideIdx n i))
        (P.vertex (oppSideIdx n i + 1))) ∈
        closure (leftHalfPlane (geodesicBetween (P.vertex (oppSideIdx n i + 1))
          (P.vertex i))) := by
      rw [geodesicLine_geodesicBetween_dist, closure_leftHalfPlane]
      exact Or.inr (mem_range_geodesicLine_geodesicBetween_left _ _)
    refine geodesicLine_mem_leftHalfPlane_of_mem_closure hs.1 hs.2 h0' hd' ?_
    intro hr
    exact (vertex_notMem_oppSideLine P h i)
      (hr ▸ mem_range_geodesicLine_geodesicBetween_right _ _)
  rw [← leftHalfPlane_geodesicBetween_swap hne_iv] at h_between2
  exact mem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane hne_iv.symm h_between2

/-- Helper: `oppProj P h (oppSideIdx n i + 1)` lies strictly in the right half-plane of
`geodesicBetween (P.vertex i) (oppProj P h i)`. -/
theorem oppProj_next_mem_rightHalfPlane_projLine {n : ℕ} [NeZero n] (P : CompactConvexPolygon n)
    {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) :
    oppProj P h (oppSideIdx n i + 1) ∈
      rightHalfPlane (geodesicBetween (P.vertex i) (oppProj P h i)) := by
  let j := oppSideIdx n i + 1
  have hj_opp : oppSideIdx n j = i := oppSideIdx_oppSideIdx_add_one h.odd i
  obtain ⟨s, hs, hline⟩ := exists_param_oppProj P h j
  rw [hj_opp] at hs hline
  let gSide := geodesicBetween (P.vertex i) (P.vertex (i + 1))
  let gProj := geodesicBetween (P.vertex i) (oppProj P h i)
  have hne_i_opp : i ≠ oppSideIdx n i := by
    have h3 := P.three_le
    obtain ⟨m, rfl⟩ := h.odd
    exact idx_ne_oppSideIdx (one_le_half_of_three_le_odd h3) i
  have hopp_left : oppProj P h i ∈ leftHalfPlane gSide :=
    oppProj_mem_leftHalfPlane_side P h hne_i_opp
  have hne_range : Set.range (geodesicLine gSide) ≠ Set.range (geodesicLine gProj) := by
    intro hr
    have hmem : oppProj P h i ∈ Set.range (geodesicLine gSide) := by
      rw [hr]
      exact mem_range_geodesicLine_geodesicBetween_right _ _
    exact notMem_range_geodesicLine_of_mem_leftHalfPlane hopp_left hmem
  have h0' : geodesicLine gSide 0 ∈ closure (rightHalfPlane gProj) := by
    rw [geodesicLine_geodesicBetween_zero, closure_rightHalfPlane]
    exact Or.inr (mem_range_geodesicLine_geodesicBetween_left _ _)
  have hd' : geodesicLine gSide (dist (P.vertex i) (P.vertex (i + 1))) ∈
      closure (rightHalfPlane gProj) := by
    rw [geodesicLine_geodesicBetween_dist, closure_rightHalfPlane]
    left
    have hnotL := notMem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane hopp_left
    rcases halfPlane_trichotomy gProj (P.vertex (i + 1)) with hl | hrg | hr
    · exact absurd hl hnotL
    · exact absurd hrg fun hm ↦ hne_range
        (range_geodesicLine_eq_of_mem (P.vertex_ne_vertex_add_one i)
          (mem_range_geodesicLine_geodesicBetween_left _ _)
          (mem_range_geodesicLine_geodesicBetween_right _ _)
          (mem_range_geodesicLine_geodesicBetween_left _ _) hm)
    · exact hr
  have hright : geodesicLine gSide s ∈ rightHalfPlane gProj := by
    rw [← leftHalfPlane_mul_pslS]
    refine geodesicLine_mem_leftHalfPlane_of_mem_closure hs.1 hs.2 ?_ ?_ ?_
    · rw [leftHalfPlane_mul_pslS]; exact h0'
    · rw [leftHalfPlane_mul_pslS]; exact hd'
    · rw [range_geodesicLine_mul_pslS]; exact hne_range
  dsimp only [gSide, gProj] at hright
  rwa [hline] at hright

/-- Helper: `P.vertex i` lies strictly in the right half-plane of
`geodesicBetween (P.vertex (oppSideIdx n i + 1)) (oppProj P h (oppSideIdx n i + 1))`. -/
theorem vertex_mem_rightHalfPlane_oppNextProjLine {n : ℕ} [NeZero n]
    (P : CompactConvexPolygon n) {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) :
    P.vertex i ∈
      rightHalfPlane (geodesicBetween (P.vertex (oppSideIdx n i + 1))
        (oppProj P h (oppSideIdx n i + 1))) := by
  let j := oppSideIdx n i + 1
  have hj_opp : oppSideIdx n j = i := oppSideIdx_oppSideIdx_add_one h.odd i
  let g₂ := geodesicBetween (P.vertex j) (oppProj P h j)
  have h_i1_left : P.vertex (i + 1) ∈ leftHalfPlane g₂ := by
    have h1 := oppVertex_next_mem_leftHalfPlane_projLine P h j
    rw [hj_opp] at h1
    exact h1
  obtain ⟨s, hs, hline⟩ := exists_param_oppProj P h j
  rw [hj_opp] at hs hline
  let gSide := geodesicBetween (P.vertex i) (P.vertex (i + 1))
  have hne_range : Set.range (geodesicLine gSide) ≠ Set.range (geodesicLine g₂) := by
    intro hr
    have hmem : P.vertex (i + 1) ∈ Set.range (geodesicLine g₂) := by
      rw [← hr]
      exact mem_range_geodesicLine_geodesicBetween_right _ _
    exact notMem_range_geodesicLine_of_mem_leftHalfPlane h_i1_left hmem
  rcases halfPlane_trichotomy g₂ (P.vertex i) with hl | hrg | hr
  · have h_tj_left : geodesicLine gSide s ∈ leftHalfPlane g₂ :=
      geodesicLine_mem_leftHalfPlane_of_mem_closure hs.1 hs.2
        (by rw [geodesicLine_geodesicBetween_zero]; exact subset_closure hl)
        (by rw [geodesicLine_geodesicBetween_dist]; exact subset_closure h_i1_left)
        hne_range
    rw [hline] at h_tj_left
    exact absurd (mem_range_geodesicLine_geodesicBetween_right _ _)
      (notMem_range_geodesicLine_of_mem_leftHalfPlane h_tj_left)
  · have h_tj_ne_i : oppProj P h j ≠ P.vertex i := by
      have hne := oppProj_ne_left P h j
      rwa [hj_opp] at hne
    have h_tj_on_gSide : oppProj P h j ∈ Set.range (geodesicLine gSide) := by
      dsimp only [gSide]
      rw [← hline]
      exact ⟨s, rfl⟩
    exact absurd (range_geodesicLine_eq_of_mem h_tj_ne_i h_tj_on_gSide
      (mem_range_geodesicLine_geodesicBetween_left _ _)
      (mem_range_geodesicLine_geodesicBetween_right _ _) hrg) hne_range
  · exact hr

/-- The two opposite-projection segments `[P.vertex i, oppProj P h i]` and
`[P.vertex (oppSideIdx n i + 1), oppProj P h (oppSideIdx n i + 1)]` intersect in a unique point
strictly in the interior of both segments. -/
theorem existsUnique_diagInter {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    ∃! p : ℍ,
      p ∈ geodesicSegment (P.vertex i) (oppProj P h i) ∧
      p ∈ geodesicSegment (P.vertex (oppSideIdx n i + 1)) (oppProj P h (oppSideIdx n i + 1)) := by
  let j := oppSideIdx n i + 1
  let g₁ := geodesicBetween (P.vertex i) (oppProj P h i)
  let g₂ := geodesicBetween (P.vertex j) (oppProj P h j)
  let d₂ := dist (P.vertex j) (oppProj P h j)
  have hd₂_pos : 0 < d₂ := dist_pos.2 (oppProj_ne_vertex P h j).symm
  have h0_left : geodesicLine g₂ 0 ∈ leftHalfPlane g₁ := by
    rw [geodesicLine_geodesicBetween_zero]
    exact oppVertex_next_mem_leftHalfPlane_projLine P h i
  have hd_right : geodesicLine g₂ d₂ ∈ rightHalfPlane g₁ := by
    rw [geodesicLine_geodesicBetween_dist]
    exact oppProj_next_mem_rightHalfPlane_projLine P h i
  let f : ℝ → ℝ := fun t ↦ (g₁⁻¹ • geodesicLine g₂ t).re
  have hf_cont : Continuous f :=
    UpperHalfPlane.continuous_re.comp ((isometry_smul ℍ g₁⁻¹).continuous.comp
      (isometry_geodesicLine g₂).continuous)
  have hf0 : f 0 < 0 := (mem_leftHalfPlane_iff g₁ _).1 h0_left
  have hfd : 0 < f d₂ := (mem_rightHalfPlane_iff g₁ _).1 hd_right
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ :=
    intermediate_value_Icc hd₂_pos.le hf_cont.continuousOn ⟨hf0.le, hfd.le⟩
  have hp_mem_g₁ : geodesicLine g₂ t₀ ∈ Set.range (geodesicLine g₁) :=
    (mem_range_geodesicLine_iff g₁ _).2 ht₀_zero
  have hp_mem_seg₂ : geodesicLine g₂ t₀ ∈ geodesicSegment (P.vertex j) (oppProj P h j) :=
    (mem_geodesicSegment_iff _ _ _).2 ⟨t₀, ht₀_mem, rfl⟩
  have hne_lines : Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine g₂) := by
    intro hr
    have hmem : geodesicLine g₂ 0 ∈ Set.range (geodesicLine g₁) := by
      rw [hr]
      exact ⟨0, rfl⟩
    exact notMem_range_geodesicLine_of_mem_leftHalfPlane h0_left hmem
  have hp_mem_seg₁ : geodesicLine g₂ t₀ ∈ geodesicSegment (P.vertex i) (oppProj P h i) := by
    obtain ⟨s₀, hs₀⟩ := hp_mem_g₁
    rw [mem_geodesicSegment_iff]
    refine ⟨s₀, ⟨?_, ?_⟩, hs₀⟩
    · by_contra! hlt
      have hs₀_ne : s₀ ≠ 0 := by
        rintro rfl
        rw [geodesicLine_geodesicBetween_zero] at hs₀
        have h_opp_side : P.vertex i ∈ rightHalfPlane g₂ :=
          vertex_mem_rightHalfPlane_oppNextProjLine P h i
        have hp_on_g₂ : P.vertex i ∈ Set.range (geodesicLine g₂) :=
          geodesicSegment_subset_range_geodesicLine _ _ (hs₀ ▸ hp_mem_seg₂)
        have h_left_swap : P.vertex i ∈ leftHalfPlane (g₂ * pslS) := by
          rw [leftHalfPlane_mul_pslS]; exact h_opp_side
        have h_on_swap : P.vertex i ∈ Set.range (geodesicLine (g₂ * pslS)) := by
          rw [range_geodesicLine_mul_pslS]; exact hp_on_g₂
        exact notMem_range_geodesicLine_of_mem_leftHalfPlane h_left_swap h_on_swap
      have h_out : geodesicLine g₁ s₀ ∉ P.carrier := by
        intro hmemP
        have h_i1 : geodesicLine g₁ s₀ ∈
            rightHalfPlane (geodesicBetween (P.vertex i) (P.vertex (i + 1))) := by
          have h0_on : geodesicLine g₁ 0 ∈
              Set.range (geodesicLine (geodesicBetween (P.vertex i) (P.vertex (i + 1)))) := by
            rw [geodesicLine_geodesicBetween_zero]
            exact mem_range_geodesicLine_geodesicBetween_left _ _
          have hd_left : geodesicLine g₁ (dist (P.vertex i) (oppProj P h i)) ∈
              leftHalfPlane (geodesicBetween (P.vertex i) (P.vertex (i + 1))) := by
            rw [geodesicLine_geodesicBetween_dist]
            refine oppProj_mem_leftHalfPlane_side P h ?_
            have h3 := P.three_le
            obtain ⟨m, rfl⟩ := h.odd
            exact idx_ne_oppSideIdx (one_le_half_of_three_le_odd h3) i
          have h_not_cl : geodesicLine g₁ s₀ ∉
              closure (leftHalfPlane (geodesicBetween (P.vertex i) (P.vertex (i + 1)))) := by
            intro hcl
            have h_range_ne : Set.range (geodesicLine g₁) ≠
                Set.range (geodesicLine (geodesicBetween (P.vertex i) (P.vertex (i + 1)))) := by
              intro hreq
              exact notMem_range_geodesicLine_of_mem_leftHalfPlane hd_left
                (hreq ▸ ⟨dist (P.vertex i) (oppProj P h i), rfl⟩)
            have h0_left_i1 := geodesicLine_mem_leftHalfPlane_of_mem_closure
              (lt_of_le_of_ne hlt.le hs₀_ne) (dist_pos.2 (oppProj_ne_vertex P h i).symm)
              hcl (subset_closure hd_left) h_range_ne
            exact notMem_range_geodesicLine_of_mem_leftHalfPlane h0_left_i1 h0_on
          rw [closure_leftHalfPlane, Set.mem_union, not_or] at h_not_cl
          rcases halfPlane_trichotomy
              (geodesicBetween (P.vertex i) (P.vertex (i + 1)))
              (geodesicLine g₁ s₀) with hl | hrg | hr
          · exact absurd hl h_not_cl.1
          · exact absurd hrg h_not_cl.2
          · exact hr
        have hmem_cl := (P.mem_carrier_iff _).1 hmemP i
        obtain ⟨z, hzR, hzL⟩ := (mem_closure_iff_nhds.1 hmem_cl) _
          ((isOpen_rightHalfPlane _).mem_nhds h_i1)
        exact notMem_rightHalfPlane_of_mem_leftHalfPlane hzL hzR
      exact h_out (hs₀ ▸ P.geodesicSegment_subset_carrier (P.vertex_mem_carrier j)
        (oppProj_mem_carrier P h j) hp_mem_seg₂)
    · by_contra! hgt
      have h_out : geodesicLine g₁ s₀ ∉ P.carrier := by
        intro hmemP
        let gOpp := geodesicBetween (P.vertex (oppSideIdx n i)) (P.vertex (oppSideIdx n i + 1))
        have h_cl : geodesicLine g₁ s₀ ∈ closure (leftHalfPlane gOpp) :=
          (P.mem_carrier_iff _).1 hmemP (oppSideIdx n i)
        have h_0_left : geodesicLine g₁ 0 ∈ leftHalfPlane gOpp := by
          rw [geodesicLine_geodesicBetween_zero]
          have h3 := P.three_le
          obtain ⟨m, rfl⟩ := h.odd
          exact P.vertex_mem_leftHalfPlane _ _
            (idx_ne_oppSideIdx (one_le_half_of_three_le_odd h3) i)
            (idx_ne_oppSideIdx_add_one (one_le_half_of_three_le_odd h3) i)
        have h_range_ne : Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine gOpp) := by
          intro hreq
          exact (vertex_notMem_oppSideLine P h i)
            (hreq ▸ mem_range_geodesicLine_geodesicBetween_left _ _)
        have hd_left := geodesicLine_mem_leftHalfPlane_of_mem_closure
          (dist_pos.2 (oppProj_ne_vertex P h i).symm) hgt
          (subset_closure h_0_left) h_cl h_range_ne
        have hd_on : geodesicLine g₁ (dist (P.vertex i) (oppProj P h i)) ∈
            Set.range (geodesicLine gOpp) := by
          rw [geodesicLine_geodesicBetween_dist]
          exact oppProj_mem_range_oppSideGeodesic P h i
        exact notMem_range_geodesicLine_of_mem_leftHalfPlane hd_left hd_on
      exact h_out (hs₀ ▸ P.geodesicSegment_subset_carrier (P.vertex_mem_carrier j)
        (oppProj_mem_carrier P h j) hp_mem_seg₂)
  refine ⟨geodesicLine g₂ t₀, ⟨hp_mem_seg₁, hp_mem_seg₂⟩, ?_⟩
  intro q ⟨hq₁, hq₂⟩
  have hq_g₁ : q ∈ Set.range (geodesicLine g₁) :=
    geodesicSegment_subset_range_geodesicLine _ _ hq₁
  have hq_g₂ : q ∈ Set.range (geodesicLine g₂) :=
    geodesicSegment_subset_range_geodesicLine _ _ hq₂
  by_contra hne_q
  exact hne_lines (range_geodesicLine_eq_of_mem hne_q hq_g₁ hp_mem_g₁ hq_g₂ ⟨t₀, rfl⟩)

/-- The intersection point `p_i` of the two opposite-projection segments
`[P.vertex i, oppProj P h i]` and
`[P.vertex (oppSideIdx n i + 1), oppProj P h (oppSideIdx n i + 1)]`. -/
def diagInter {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ} (h : P.IsOrdinaryReduced w)
    (i : Fin n) : ℍ :=
  Classical.choose (existsUnique_diagInter P h i)

/-- Unfolded definition of `diagInter`. -/
theorem diagInter_def {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    diagInter P h i = Classical.choose (existsUnique_diagInter P h i) := by
  rfl

/-- `diagInter P h i` lies on the segment `[P.vertex i, oppProj P h i]`. -/
theorem diagInter_mem_leftSeg {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    diagInter P h i ∈ geodesicSegment (P.vertex i) (oppProj P h i) :=
  (Classical.choose_spec (existsUnique_diagInter P h i)).1.1

/-- `diagInter P h i` lies on
`[P.vertex (oppSideIdx n i + 1), oppProj P h (oppSideIdx n i + 1)]`. -/
theorem diagInter_mem_rightSeg {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    diagInter P h i ∈
      geodesicSegment (P.vertex (oppSideIdx n i + 1)) (oppProj P h (oppSideIdx n i + 1)) :=
  (Classical.choose_spec (existsUnique_diagInter P h i)).1.2

/-- Uniqueness of `diagInter P h i` as the intersection of the two segments. -/
theorem eq_diagInter_of_mem_segs {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) {i : Fin n} {q : ℍ}
    (hq₁ : q ∈ geodesicSegment (P.vertex i) (oppProj P h i))
    (hq₂ : q ∈
      geodesicSegment (P.vertex (oppSideIdx n i + 1)) (oppProj P h (oppSideIdx n i + 1))) :
    q = diagInter P h i :=
  (Classical.choose_spec (existsUnique_diagInter P h i)).2 q ⟨hq₁, hq₂⟩

/-- `diagInter P h i` lies in the carrier of `P`. -/
theorem diagInter_mem_carrier {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) : diagInter P h i ∈ P.carrier :=
  P.geodesicSegment_subset_carrier (P.vertex_mem_carrier i) (oppProj_mem_carrier P h i)
    (diagInter_mem_leftSeg P h i)

/-- `diagInter P h i` is strictly distinct from `P.vertex i`, `oppProj P h i`,
`P.vertex (oppSideIdx n i + 1)`, and `oppProj P h (oppSideIdx n i + 1)`. -/
theorem diagInter_ne_endpoints {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    diagInter P h i ≠ P.vertex i ∧
    diagInter P h i ≠ oppProj P h i ∧
    diagInter P h i ≠ P.vertex (oppSideIdx n i + 1) ∧
    diagInter P h i ≠ oppProj P h (oppSideIdx n i + 1) := by
  let g₁ := geodesicBetween (P.vertex i) (oppProj P h i)
  let g₂ := geodesicBetween (P.vertex (oppSideIdx n i + 1)) (oppProj P h (oppSideIdx n i + 1))
  have hp_g₁ : diagInter P h i ∈ Set.range (geodesicLine g₁) :=
    geodesicSegment_subset_range_geodesicLine _ _ (diagInter_mem_leftSeg P h i)
  have hp_g₂ : diagInter P h i ∈ Set.range (geodesicLine g₂) :=
    geodesicSegment_subset_range_geodesicLine _ _ (diagInter_mem_rightSeg P h i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have hmem : P.vertex i ∈ Set.range (geodesicLine g₂) := heq ▸ hp_g₂
    have h_left_swap : P.vertex i ∈ leftHalfPlane (g₂ * pslS) := by
      rw [leftHalfPlane_mul_pslS]; exact vertex_mem_rightHalfPlane_oppNextProjLine P h i
    have h_on_swap : P.vertex i ∈ Set.range (geodesicLine (g₂ * pslS)) := by
      rw [range_geodesicLine_mul_pslS]; exact hmem
    exact notMem_range_geodesicLine_of_mem_leftHalfPlane h_left_swap h_on_swap
  · intro heq
    have hmem : oppProj P h i ∈ Set.range (geodesicLine g₂) := heq ▸ hp_g₂
    let gOpp := geodesicBetween (P.vertex (oppSideIdx n i)) (P.vertex (oppSideIdx n i + 1))
    have h_line_eq : Set.range (geodesicLine g₂) = Set.range (geodesicLine gOpp) :=
      range_geodesicLine_eq_of_mem (oppProj_ne_right P h i)
        hmem (mem_range_geodesicLine_geodesicBetween_left _ _)
        (oppProj_mem_range_oppSideGeodesic P h i)
        (mem_range_geodesicLine_geodesicBetween_right _ _)
    have h_opp_j : oppSideIdx n i ≠ oppSideIdx n (oppSideIdx n i + 1) := by
      rw [oppSideIdx_oppSideIdx_add_one h.odd i]
      have h3 := P.three_le
      obtain ⟨m, rfl⟩ := h.odd
      exact (idx_ne_oppSideIdx (one_le_half_of_three_le_odd h3) i).symm
    have h_tj_left := oppProj_mem_leftHalfPlane_side P h (i := oppSideIdx n i + 1) h_opp_j
    exact notMem_range_geodesicLine_of_mem_leftHalfPlane h_tj_left
      (h_line_eq ▸ mem_range_geodesicLine_geodesicBetween_right _ _)
  · intro heq
    have hmem : P.vertex (oppSideIdx n i + 1) ∈ Set.range (geodesicLine g₁) := heq ▸ hp_g₁
    exact notMem_range_geodesicLine_of_mem_leftHalfPlane
      (oppVertex_next_mem_leftHalfPlane_projLine P h i) hmem
  · intro heq
    have hmem : oppProj P h (oppSideIdx n i + 1) ∈ Set.range (geodesicLine g₁) := heq ▸ hp_g₁
    have h_left_swap : oppProj P h (oppSideIdx n i + 1) ∈ leftHalfPlane (g₁ * pslS) := by
      rw [leftHalfPlane_mul_pslS]; exact oppProj_next_mem_rightHalfPlane_projLine P h i
    have h_on_swap : oppProj P h (oppSideIdx n i + 1) ∈ Set.range (geodesicLine (g₁ * pslS)) := by
      rw [range_geodesicLine_mul_pslS]; exact hmem
    exact notMem_range_geodesicLine_of_mem_leftHalfPlane h_left_swap h_on_swap

/-- Along `[P.vertex i, oppProj P h i]`, the distances from `diagInter P h i` sum to `w`. -/
theorem dist_vertex_diagInter_add_diagInter_oppProj {n : ℕ} [NeZero n]
    (P : CompactConvexPolygon n) {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) :
    dist (P.vertex i) (diagInter P h i) + dist (diagInter P h i) (oppProj P h i) = w := by
  have hm := diagInter_mem_leftSeg P h i
  rw [mem_geodesicSegment_iff] at hm
  obtain ⟨t, ht, hline⟩ := hm
  have hd1 : dist (P.vertex i) (diagInter P h i) = t := by
    rw [← geodesicLine_geodesicBetween_zero (P.vertex i) (oppProj P h i), ← hline,
      dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg ht.1]
  have hd2 : dist (diagInter P h i) (oppProj P h i) =
      dist (P.vertex i) (oppProj P h i) - t := by
    calc dist (diagInter P h i) (oppProj P h i)
        = dist (geodesicLine (geodesicBetween (P.vertex i) (oppProj P h i)) t)
            (geodesicLine (geodesicBetween (P.vertex i) (oppProj P h i))
              (dist (P.vertex i) (oppProj P h i))) := by
          rw [hline, geodesicLine_geodesicBetween_dist]
      _ = dist (P.vertex i) (oppProj P h i) - t := by
          rw [dist_geodesicLine, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]
  rw [hd1, hd2, add_sub_cancel, dist_vertex_oppProj P h i]

/-- Along `[P.vertex (oppSideIdx n i + 1), oppProj P h (oppSideIdx n i + 1)]`, the distances
from `diagInter P h i` sum to `w`. -/
theorem dist_oppVertex_diagInter_add_diagInter_oppProj_next {n : ℕ} [NeZero n]
    (P : CompactConvexPolygon n) {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) :
    dist (P.vertex (oppSideIdx n i + 1)) (diagInter P h i) +
      dist (diagInter P h i) (oppProj P h (oppSideIdx n i + 1)) = w := by
  let j := oppSideIdx n i + 1
  have hm := diagInter_mem_rightSeg P h i
  rw [mem_geodesicSegment_iff] at hm
  obtain ⟨t, ht, hline⟩ := hm
  have hd1 : dist (P.vertex j) (diagInter P h i) = t := by
    rw [← geodesicLine_geodesicBetween_zero (P.vertex j) (oppProj P h j), ← hline,
      dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg ht.1]
  have hd2 : dist (diagInter P h i) (oppProj P h j) =
      dist (P.vertex j) (oppProj P h j) - t := by
    calc dist (diagInter P h i) (oppProj P h j)
        = dist (geodesicLine (geodesicBetween (P.vertex j) (oppProj P h j)) t)
            (geodesicLine (geodesicBetween (P.vertex j) (oppProj P h j))
              (dist (P.vertex j) (oppProj P h j))) := by
          rw [hline, geodesicLine_geodesicBetween_dist]
      _ = dist (P.vertex j) (oppProj P h j) - t := by
          rw [dist_geodesicLine, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]
  rw [hd1, hd2, add_sub_cancel, dist_vertex_oppProj P h j]

/-- The `i`-th butterfly `B_i = [v_i, p_i, t_{i + (n+1)/2}] ∪ [v_{i + (n+1)/2}, p_i, t_i]`. -/
def butterfly {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) : Set ℍ :=
  UpperHalfPlane.triangle (P.vertex i) (diagInter P h i) (oppProj P h (oppSideIdx n i + 1)) ∪
    UpperHalfPlane.triangle (P.vertex (oppSideIdx n i + 1)) (diagInter P h i) (oppProj P h i)

/-- Unfolded definition of `butterfly`. -/
theorem butterfly_def {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    butterfly P h i =
      UpperHalfPlane.triangle (P.vertex i) (diagInter P h i) (oppProj P h (oppSideIdx n i + 1)) ∪
        UpperHalfPlane.triangle (P.vertex (oppSideIdx n i + 1)) (diagInter P h i)
          (oppProj P h i) := by
  rfl

/-- The butterfly angle `φ_i = ∠(v_i, p_i, t_{i + (n+1)/2})`. -/
def butterflyAnglePhi {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) : ℝ :=
  UpperHalfPlane.interiorAngle (diagInter P h i) (P.vertex i) (oppProj P h (oppSideIdx n i + 1))

/-- Unfolded definition of `butterflyAnglePhi`. -/
theorem butterflyAnglePhi_def {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    butterflyAnglePhi P h i =
      UpperHalfPlane.interiorAngle (diagInter P h i) (P.vertex i)
        (oppProj P h (oppSideIdx n i + 1)) := by
  rfl

/-- The butterfly angle `α_i = ∠(t_i, v_{i + (n+1)/2}, p_i)`. -/
def butterflyAngleAlpha {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) : ℝ :=
  UpperHalfPlane.interiorAngle (P.vertex (oppSideIdx n i + 1)) (oppProj P h i) (diagInter P h i)

/-- Unfolded definition of `butterflyAngleAlpha`. -/
theorem butterflyAngleAlpha_def {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    butterflyAngleAlpha P h i =
      UpperHalfPlane.interiorAngle (P.vertex (oppSideIdx n i + 1)) (oppProj P h i)
        (diagInter P h i) := by
  rfl

/-! ### Auxiliary Area-Angle Functions `r_w`, `g_w`, `f_w`, and `F_w` -/

/-- The radical `r_w(x) = √((1 + cos x)² - 4 tanh² w · cos x)`. -/
def funcR (w x : ℝ) : ℝ :=
  Real.sqrt ((1 + Real.cos x) ^ 2 - 4 * Real.tanh w ^ 2 * Real.cos x)

/-- Unfolded definition of `funcR`. -/
theorem funcR_def (w x : ℝ) :
    funcR w x = Real.sqrt ((1 + Real.cos x) ^ 2 - 4 * Real.tanh w ^ 2 * Real.cos x) := by
  rfl

/-- The hyperbolic-tangent leg function
`g_w(x) = (1 + cos x - r_w(x)) / (2 tanh w)`. -/
def funcG (w x : ℝ) : ℝ :=
  (1 + Real.cos x - funcR w x) / (2 * Real.tanh w)

/-- Unfolded definition of `funcG`. -/
theorem funcG_def (w x : ℝ) :
    funcG w x = (1 + Real.cos x - funcR w x) / (2 * Real.tanh w) := by
  rfl

/-- The angle-defect function `f_w(x) = arcsin(x √(1 - tanh² w) / (tanh w - x))`. -/
def funcF (w x : ℝ) : ℝ :=
  Real.arcsin (x * Real.sqrt (1 - Real.tanh w ^ 2) / (Real.tanh w - x))

/-- Unfolded definition of `funcF`. -/
theorem funcF_def (w x : ℝ) :
    funcF w x = Real.arcsin (x * Real.sqrt (1 - Real.tanh w ^ 2) / (Real.tanh w - x)) := by
  rfl

/-- The composite area-angle function `F_w(x) = f_w(g_w(x))`. -/
def areaAngleFn (w x : ℝ) : ℝ :=
  funcF w (funcG w x)

/-- Unfolded definition of `areaAngleFn`. -/
theorem areaAngleFn_def (w x : ℝ) : areaAngleFn w x = funcF w (funcG w x) := by
  rfl

/-- `0 < Real.tanh w` when `0 < w`. -/
theorem tanh_pos {w : ℝ} (hw : 0 < w) : 0 < Real.tanh w := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hw) (Real.cosh_pos w)

/-- `Real.tanh w < 1` for all `w`. -/
theorem tanh_lt_one (w : ℝ) : Real.tanh w < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos w)]
  have hexp : 0 < Real.exp (-w) := Real.exp_pos (-w)
  have hsub : Real.cosh w - Real.sinh w = Real.exp (-w) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  linarith

/-- Algebraic positivity of the discriminant `(1 + c)² - 4 t² c = (1 - c)² + 4(1 - t²)c`
for `0 < t < 1` and `0 ≤ c`. -/
theorem discriminant_pos {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ Real.cos x) :
    0 < (1 + Real.cos x) ^ 2 - 4 * Real.tanh w ^ 2 * Real.cos x := by
  have ht_pos : 0 < Real.tanh w := tanh_pos hw
  have ht1 : Real.tanh w < 1 := tanh_lt_one w
  have ht2 : Real.tanh w ^ 2 < 1 := by nlinarith
  have hid : (1 + Real.cos x) ^ 2 - 4 * Real.tanh w ^ 2 * Real.cos x =
      (1 - Real.cos x) ^ 2 + 4 * (1 - Real.tanh w ^ 2) * Real.cos x := by ring
  rw [hid]
  by_cases hc : Real.cos x = 0
  · rw [hc]
    norm_num
  · have hc_pos : 0 < Real.cos x := lt_of_le_of_ne hx (Ne.symm hc)
    have hsq : 0 ≤ (1 - Real.cos x) ^ 2 := sq_nonneg _
    have hterm : 0 < 4 * (1 - Real.tanh w ^ 2) * Real.cos x := by positivity
    linarith

/-- `funcR w x` is strictly positive whenever `0 < w` and `0 ≤ cos x`. -/
theorem funcR_pos {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ Real.cos x) : 0 < funcR w x :=
  Real.sqrt_pos.2 (discriminant_pos hw hx)

/-- `funcG w x` lies strictly in `(0, tanh w)` for `0 < w` and `0 < cos x`. -/
theorem funcG_mem_Ioo {w x : ℝ} (hw : 0 < w) (hx : 0 < Real.cos x) :
    funcG w x ∈ Set.Ioo 0 (Real.tanh w) := by
  have ht_pos : 0 < Real.tanh w := tanh_pos hw
  have ht_lt : Real.tanh w < 1 := tanh_lt_one w
  have hdisc := discriminant_pos hw hx.le
  have hr_sq : funcR w x ^ 2 = (1 + Real.cos x) ^ 2 - 4 * Real.tanh w ^ 2 * Real.cos x :=
    Real.sq_sqrt hdisc.le
  have hr_pos : 0 < funcR w x := funcR_pos hw hx.le
  refine ⟨?_, ?_⟩
  · rw [funcG_def, div_pos_iff]
    left
    refine ⟨?_, by positivity⟩
    have hlt_sq : funcR w x ^ 2 < (1 + Real.cos x) ^ 2 := by
      rw [hr_sq]
      nlinarith [sq_pos_of_pos ht_pos]
    have hlt : funcR w x < 1 + Real.cos x := by nlinarith
    linarith
  · rw [funcG_def, div_lt_iff₀ (by positivity)]
    have h_low : 1 + Real.cos x - 2 * Real.tanh w ^ 2 < funcR w x := by
      rcases le_or_gt (1 + Real.cos x - 2 * Real.tanh w ^ 2) 0 with hle | hgt
      · linarith
      · have hsq : (1 + Real.cos x - 2 * Real.tanh w ^ 2) ^ 2 < funcR w x ^ 2 := by
          rw [hr_sq]
          have h1 : 4 * Real.tanh w ^ 2 * (1 - Real.tanh w ^ 2) > 0 := by
            have : Real.tanh w ^ 2 < 1 := by nlinarith
            nlinarith [sq_pos_of_pos ht_pos]
          linarith [show (1 + Real.cos x) ^ 2 - 4 * Real.tanh w ^ 2 * Real.cos x -
              (1 + Real.cos x - 2 * Real.tanh w ^ 2) ^ 2 =
              4 * Real.tanh w ^ 2 * (1 - Real.tanh w ^ 2) by ring]
        nlinarith
    nlinarith

/-- `funcG w x` solves the quadratic equation
`tanh w · g² - (1 + cos x) · g + tanh w · cos x = 0`. -/
theorem funcG_quadratic_eq {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ Real.cos x) :
    Real.tanh w * funcG w x ^ 2 - (1 + Real.cos x) * funcG w x +
      Real.tanh w * Real.cos x = 0 := by
  have ht_ne : Real.tanh w ≠ 0 := (tanh_pos hw).ne'
  have hr_sq : funcR w x ^ 2 = (1 + Real.cos x) ^ 2 - 4 * Real.tanh w ^ 2 * Real.cos x :=
    Real.sq_sqrt (discriminant_pos hw hx).le
  rw [funcG_def]
  field_simp
  ring_nf at hr_sq ⊢
  linarith

end Papers.arxiv_2403_11360
