module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02897.WedgeDouble

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Lemma 3.2: Counterexamples, Sharp Repair, and Unconditional Corollaries

This module completes Section 3 of *Robust Bichromatic Classification using Two Lines*
(`arXiv:2401.02897`) on top of Claim 3.3 (`WedgeSingle`) and Claim 3.4 (`WedgeDouble`).

## Main results

- `lem_redBlueOptimum_counterexample_kR` and `lem_redBlueOptimum_counterexample_total`:
  explicit general-position counterexamples showing that unconditioned Lemma 3.2
  (`main.tex:411-414`) fails for single-wedge `kR` and `kTotal` when every optimum misclassifies
  all red points.
- `lem_redBlueOptimum_single` and `lem_redBlueOptimum_double`: repaired Lemma 3.2 assuming an
  optimum correctly classifies at least one point of each color.
- `lem_redBlueOptimum_single_kB`, `lem_redBlueOptimum_double_kR`,
  `lem_redBlueOptimum_double_kB`, and `lem_redBlueOptimum_double_kTotal`: unconditional
  corollaries of Lemma 3.2 for nonempty `B` and `R`.
-/

public section

namespace Papers.arxiv_2401_02897

/-! ### Section 2: Lemma 3.2 Counterexamples, Sharp Repair, and Unconditional Corollaries -/

/-- Helper: if a closed halfplane `H` contains three non-collinear points `a, b, c` and `p` is a
strict positive convex combination of `a, b, c`, then `p ∈ interior H.region`. -/
private lemma mem_interior_halfPlane_of_triangle (H : HalfPlane) {a b c p : ℝ × ℝ}
    (w₁ w₂ w₃ : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    (hx : w₁ * a.1 + w₂ * b.1 + w₃ * c.1 = (w₁ + w₂ + w₃) * p.1)
    (hy : w₁ * a.2 + w₂ * b.2 + w₃ * c.2 = (w₁ + w₂ + w₃) * p.2)
    (hnc : orient2D a b c ≠ 0)
    (ha : a ∈ H.region) (hb : b ∈ H.region) (hc : c ∈ H.region) :
    p ∈ interior H.region := by
  have hcomb : ∀ (α β γ : ℝ),
      (α ≠ 0 ∨ β ≠ 0) →
      α * a.1 + β * a.2 + γ ≥ 0 →
      α * b.1 + β * b.2 + γ ≥ 0 →
      α * c.1 + β * c.2 + γ ≥ 0 →
      α * p.1 + β * p.2 + γ > 0 := by
    intro α β γ hnz ha' hb' hc'
    have hsum : (w₁ + w₂ + w₃) * (α * p.1 + β * p.2 + γ) =
        w₁ * (α * a.1 + β * a.2 + γ) + w₂ * (α * b.1 + β * b.2 + γ) +
          w₃ * (α * c.1 + β * c.2 + γ) := by
      have hm1 := congrArg (α * ·) hx
      have hm2 := congrArg (β * ·) hy
      linarith
    have hge : 0 ≤ α * p.1 + β * p.2 + γ := by nlinarith
    apply lt_of_le_of_ne hge
    intro hz
    have h0 : w₁ * (α * a.1 + β * a.2 + γ) + w₂ * (α * b.1 + β * b.2 + γ) +
        w₃ * (α * c.1 + β * c.2 + γ) = 0 := by rw [← hsum, ← hz, mul_zero]
    have ha0 : α * a.1 + β * a.2 + γ = 0 := by nlinarith
    have hb0 : α * b.1 + β * b.2 + γ = 0 := by nlinarith
    have hc0 : α * c.1 + β * c.2 + γ = 0 := by nlinarith
    apply hnc; simp only [orient2D_eq_det]
    rcases hnz with hα | hβ
    · have hmul : α * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) = 0 := by
        have h1 : α * (b.1 - a.1) = -β * (b.2 - a.2) := by linarith
        have h2 : α * (c.1 - a.1) = -β * (c.2 - a.2) := by linarith
        calc α * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1))
            = (α * (b.1 - a.1)) * (c.2 - a.2) - (b.2 - a.2) * (α * (c.1 - a.1)) := by ring
          _ = (-β * (b.2 - a.2)) * (c.2 - a.2) - (b.2 - a.2) * (-β * (c.2 - a.2)) := by
              rw [h1, h2]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hmul).resolve_left hα
    · have hmul : β * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) = 0 := by
        have h1 : β * (b.2 - a.2) = -α * (b.1 - a.1) := by linarith
        have h2 : β * (c.2 - a.2) = -α * (c.1 - a.1) := by linarith
        calc β * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1))
            = (b.1 - a.1) * (β * (c.2 - a.2)) - (β * (b.2 - a.2)) * (c.1 - a.1) := by ring
          _ = (b.1 - a.1) * (-α * (c.1 - a.1)) - (-α * (b.1 - a.1)) * (c.1 - a.1) := by
              rw [h1, h2]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hmul).resolve_left hβ
  rw [H.interior_region]
  cases hl : H.line with
  | nonVert m q =>
    cases hs : H.side with
    | upper =>
      simp only [HalfPlane.region_of_upper, hl, hs, Line.upperHalf_nonVert,
        Set.mem_ofPred_eq] at ha hb hc
      simp only [Line.openUpperHalf_nonVert, Set.mem_ofPred_eq]
      have h := hcomb (-m) 1 (-q) (Or.inr one_ne_zero) (by linarith) (by linarith) (by linarith)
      linarith
    | lower =>
      simp only [HalfPlane.region_of_lower, hl, hs, Line.lowerHalf_nonVert,
        Set.mem_ofPred_eq] at ha hb hc
      simp only [Line.openLowerHalf_nonVert, Set.mem_ofPred_eq]
      have h := hcomb m (-1) q (Or.inr (by norm_num)) (by linarith) (by linarith) (by linarith)
      linarith
  | vert c0 =>
    cases hs : H.side with
    | upper =>
      simp only [HalfPlane.region_of_upper, hl, hs, Line.upperHalf_vert,
        Set.mem_ofPred_eq] at ha hb hc
      simp only [Line.openUpperHalf_vert, Set.mem_ofPred_eq]
      have h := hcomb 1 0 (-c0) (Or.inl one_ne_zero) (by linarith) (by linarith) (by linarith)
      linarith
    | lower =>
      simp only [HalfPlane.region_of_lower, hl, hs, Line.lowerHalf_vert,
        Set.mem_ofPred_eq] at ha hb hc
      simp only [Line.openLowerHalf_vert, Set.mem_ofPred_eq]
      have h := hcomb (-1) 0 c0 (Or.inl (by norm_num)) (by linarith) (by linarith) (by linarith)
      linarith

/-- **Counterexample to unconditioned Lemma 3.2 (`main.tex:411-414`) for single-wedge `kR`**:
On `B = {(0, 1), (6, 2), (3, 8)}`, `R = {(4, 5)}` (strict general position), the unique red point
lies strictly inside the blue triangle, so every single wedge containing all blue points (`kB = 0`)
has `kR = 1`, yet no single wedge with both lines through a red and a blue point achieves `kB = 0`
(since any bounding line through `(4, 5)` splits the blue triangle). -/
theorem lem_redBlueOptimum_counterexample_kR :
    let B : Finset (ℝ × ℝ) := {(0, 1), (6, 2), (3, 8)}
    let R : Finset (ℝ × ℝ) := {(4, 5)}
    GeneralPosition B R ∧
    (∃ W : SingleWedge, kB B W.region = 0 ∧ kR R W.region = 1) ∧
    (∀ W : SingleWedge, W.line1.hasRedAndBlue B R → W.line2.hasRedAndBlue B R →
      kB B W.region ≠ 0) := by
  intro B R
  have hgp : GeneralPosition B R := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro p hp hr
      simp only [B, R, Finset.mem_insert, Finset.mem_singleton] at hp hr
      rcases hp with rfl | rfl | rfl <;> norm_num at hr
    · norm_num [B, R]
    · intro p hp q hq hne
      simp only [B, R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with (rfl | rfl | rfl) | rfl <;> rcases hq with (rfl | rfl | rfl) | rfl <;>
        first | contradiction | norm_num
    · intro p hp q hq hne
      simp only [B, R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with (rfl | rfl | rfl) | rfl <;> rcases hq with (rfl | rfl | rfl) | rfl <;>
        first | contradiction | norm_num
    · intro p hp q hq r hr hpq hpr hqr hcol
      rw [collinear_iff_orient2D_eq_zero] at hcol
      simp only [B, R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp hq hr
      rcases hp with (rfl | rfl | rfl) | rfl <;> rcases hq with (rfl | rfl | rfl) | rfl <;>
        rcases hr with (rfl | rfl | rfl) | rfl <;>
        first | contradiction | (simp only [orient2D_eq_det] at hcol; norm_num at hcol)
  refine ⟨hgp, ?_, ?_⟩
  · -- Witness `SingleWedge` containing all of `B`: `North(y = -x - 10, y = x - 10)`.
    let W : SingleWedge :=
      ⟨.nonVert (-1) (-10), .nonVert 1 (-10), WithBot.coe_lt_coe.mpr (by norm_num), .north⟩
    refine ⟨W, ?_, ?_⟩
    · rw [kB_eq_zero_iff_of_isClosed W.isClosed_region]
      intro b hb
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;>
        (rw [SingleWedge.region_of_north rfl]
         simp [W, northRegion_eq_inter, Line.upperHalf_nonVert]; norm_num)
    · have hmem : (4, 5) ∈ interior W.region := by
        rw [W.interior_region]; simp [W, Line.openUpperHalf_nonVert]; norm_num
      have hfilt : redOutliers R W.region = {(4, 5)} := by
        ext p
        simp only [R, mem_redOutliers, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hmem⟩⟩
      rw [kR_eq_card, hfilt, Finset.card_singleton]
  · intro W hrb1 _ hkB0
    rw [kB_eq_zero_iff_of_isClosed W.isClosed_region] at hkB0
    obtain ⟨_, r, hrR, hr_on⟩ := hrb1
    have hr_eq : r = (4, 5) := Finset.mem_singleton.mp hrR
    rw [hr_eq] at hr_on
    -- Exact barycentric identity: `3*(0,1) + 16*(6,2) + 20*(3,8) = 39*(4,5)`.
    let H : HalfPlane := match W.dir with
      | .north => ⟨W.line1, .upper⟩
      | .east => ⟨W.line1, .upper⟩
      | .south => ⟨W.line1, .lower⟩
      | .west => ⟨W.line1, .lower⟩
    have hsub : W.region ⊆ H.region := by
      cases hd : W.dir <;> simp [H, SingleWedge.region_of_north, SingleWedge.region_of_east,
        SingleWedge.region_of_south, SingleWedge.region_of_west, HalfPlane.region_upper,
          HalfPlane.region_lower, hd, northRegion_eq_inter,
        eastRegion_eq_inter, southRegion_eq_inter, westRegion_eq_inter]
    have hint : (4, 5) ∈ interior H.region :=
      mem_interior_halfPlane_of_triangle H 3 16 20 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by simp only [orient2D_eq_det]; norm_num)
        (hsub (hkB0 (0, 1) (by simp [B])))
        (hsub (hkB0 (6, 2) (by simp [B])))
        (hsub (hkB0 (3, 8) (by simp [B])))
    rw [H.interior_region] at hint
    have hline_eq : H.line = W.line1 := by cases hd : W.dir <;> simp [H, hd]
    rw [hline_eq] at hint
    rw [Line.mem_locus_iff_signedVal] at hr_on
    cases hs : H.side <;> simp only [hs] at hint
    · rw [Line.mem_openUpperHalf_iff_signedVal] at hint; linarith
    · rw [Line.mem_openLowerHalf_iff_signedVal] at hint; linarith

/-- **Counterexample to unconditioned Lemma 3.2 (`main.tex:411-414`) for single-wedge `kTotal`**:
On the 5-point perturbed pentagon `B = {(10,1),(3,10),(-9,6),(-8,-6),(4,-10)}` around `R = {(0,0)}`
(strict general position), taking all blue points yields `kTotal = 1`, whereas every single wedge
with a bounding line through `(0, 0)` misses at least 2 blue points (`kTotal ≥ 2`). -/
theorem lem_redBlueOptimum_counterexample_total :
    let B : Finset (ℝ × ℝ) := {(10, 1), (3, 10), (-9, 6), (-8, -6), (4, -10)}
    let R : Finset (ℝ × ℝ) := {(0, 0)}
    GeneralPosition B R ∧
    (∃ W : SingleWedge, kTotal B R W.region = 1) ∧
    (∀ W : SingleWedge, W.line1.hasRedAndBlue B R → W.line2.hasRedAndBlue B R →
      2 ≤ kTotal B R W.region) := by
  intro B R
  have hgp : GeneralPosition B R := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro p hp hr
      simp only [B, R, Finset.mem_insert, Finset.mem_singleton] at hp hr
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num at hr
    · norm_num [B, R]
    · intro p hp q hq hne
      simp only [B, R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with (rfl | rfl | rfl | rfl | rfl) | rfl <;>
        rcases hq with (rfl | rfl | rfl | rfl | rfl) | rfl <;>
        first | contradiction | norm_num
    · intro p hp q hq hne
      simp only [B, R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with (rfl | rfl | rfl | rfl | rfl) | rfl <;>
        rcases hq with (rfl | rfl | rfl | rfl | rfl) | rfl <;>
        first | contradiction | norm_num
    · intro p hp q hq r hr hpq hpr hqr hcol
      rw [collinear_iff_orient2D_eq_zero] at hcol
      simp only [B, R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp hq hr
      rcases hp with (rfl | rfl | rfl | rfl | rfl) | rfl <;>
        rcases hq with (rfl | rfl | rfl | rfl | rfl) | rfl <;>
        rcases hr with (rfl | rfl | rfl | rfl | rfl) | rfl <;>
        first | contradiction | (simp only [orient2D_eq_det] at hcol; norm_num at hcol)
  refine ⟨hgp, ?_, ?_⟩
  · let W : SingleWedge :=
      ⟨.nonVert (-1) (-50), .nonVert 1 (-50), WithBot.coe_lt_coe.mpr (by norm_num), .north⟩
    refine ⟨W, ?_⟩
    rw [kTotal_eq]
    have hkB : kB B W.region = 0 := by
      rw [kB_eq_zero_iff_of_isClosed W.isClosed_region]
      intro b hb
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl <;>
        (rw [SingleWedge.region_of_north rfl]
         simp [W, northRegion_eq_inter, Line.upperHalf_nonVert]; norm_num)
    have hmem : (0, 0) ∈ interior W.region := by
      rw [W.interior_region]; simp [W, Line.openUpperHalf_nonVert]
    have hfilt : redOutliers R W.region = {(0, 0)} := by
      ext p
      simp only [R, mem_redOutliers, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hmem⟩⟩
    rw [hkB, kR_eq_card, hfilt, Finset.card_singleton]
  · intro W hrb1 _
    obtain ⟨_, r, hrR, hr_on⟩ := hrb1
    have hr_eq : r = (0, 0) := Finset.mem_singleton.mp hrR
    rw [hr_eq] at hr_on
    let H : HalfPlane := match W.dir with
      | .north => ⟨W.line1, .upper⟩
      | .east => ⟨W.line1, .upper⟩
      | .south => ⟨W.line1, .lower⟩
      | .west => ⟨W.line1, .lower⟩
    have hsub : W.region ⊆ H.region := by
      cases hd : W.dir <;> simp [H, SingleWedge.region_of_north, SingleWedge.region_of_east,
        SingleWedge.region_of_south, SingleWedge.region_of_west, HalfPlane.region_upper,
          HalfPlane.region_lower, hd, northRegion_eq_inter,
        eastRegion_eq_inter, southRegion_eq_inter, westRegion_eq_inter]
    have h0_not_int : (0, 0) ∉ interior H.region := by
      intro hint
      rw [H.interior_region] at hint
      have hline_eq : H.line = W.line1 := by cases hd : W.dir <;> simp [H, hd]
      rw [hline_eq] at hint
      rw [Line.mem_locus_iff_signedVal] at hr_on
      cases hs : H.side <;> simp only [hs] at hint
      · rw [Line.mem_openUpperHalf_iff_signedVal] at hint; linarith
      · rw [Line.mem_openLowerHalf_iff_signedVal] at hint; linarith
    -- Show `kB B W.region ≥ 2` by proving `|B ∩ W.region| ≤ 3` (since no 4 blue points lie in
    -- `H`!).
    have hno4 : ∀ b_skip ∈ B, ∃ b ∈ B, b ≠ b_skip ∧ b ∉ H.region := by
      intro b_skip hbs
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hbs
      -- Each 4-subset contains a triangle strictly surrounding `(0, 0)`!
      rcases hbs with rfl | rfl | rfl | rfl | rfl
      · -- Skip `(10, 1)`: triangle `(3, 10), (-9, 6), (4, -10)` with weights `66, 70, 108`!
        by_contra hall; push Not at hall
        exact h0_not_int (mem_interior_halfPlane_of_triangle H 66 70 108
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by simp only [orient2D_eq_det]; norm_num)
          (hall (3, 10) (by simp [B]) (by norm_num))
          (hall (-9, 6) (by simp [B]) (by norm_num))
          (hall (4, -10) (by simp [B]) (by norm_num)))
      · -- Skip `(3, 10)`: triangle `(10, 1), (-9, 6), (-8, -6)` with weights `102, 52, 69`!
        by_contra hall; push Not at hall
        exact h0_not_int (mem_interior_halfPlane_of_triangle H 102 52 69
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by simp only [orient2D_eq_det]; norm_num)
          (hall (10, 1) (by simp [B]) (by norm_num))
          (hall (-9, 6) (by simp [B]) (by norm_num))
          (hall (-8, -6) (by simp [B]) (by norm_num)))
      · -- Skip `(-9, 6)`: triangle `(10, 1), (3, 10), (-8, -6)` with weights `62, 52, 97`!
        by_contra hall; push Not at hall
        exact h0_not_int (mem_interior_halfPlane_of_triangle H 62 52 97
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by simp only [orient2D_eq_det]; norm_num)
          (hall (10, 1) (by simp [B]) (by norm_num))
          (hall (3, 10) (by simp [B]) (by norm_num))
          (hall (-8, -6) (by simp [B]) (by norm_num)))
      · -- Skip `(-8, -6)`: triangle `(10, 1), (-9, 6), (4, -10)` with weights `66, 104, 69`!
        by_contra hall; push Not at hall
        exact h0_not_int (mem_interior_halfPlane_of_triangle H 66 104 69
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by simp only [orient2D_eq_det]; norm_num)
          (hall (10, 1) (by simp [B]) (by norm_num))
          (hall (-9, 6) (by simp [B]) (by norm_num))
          (hall (4, -10) (by simp [B]) (by norm_num)))
      · -- Skip `(4, -10)`: triangle `(10, 1), (3, 10), (-8, -6)` with weights `62, 52, 97`!
        by_contra hall; push Not at hall
        exact h0_not_int (mem_interior_halfPlane_of_triangle H 62 52 97
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by simp only [orient2D_eq_det]; norm_num)
          (hall (10, 1) (by simp [B]) (by norm_num))
          (hall (3, 10) (by simp [B]) (by norm_num))
          (hall (-8, -6) (by simp [B]) (by norm_num)))
    obtain ⟨b₁, hb₁, _, hb₁_out⟩ := hno4 (10, 1) (by simp [B])
    obtain ⟨b₂, hb₂, hb21, hb₂_out⟩ := hno4 b₁ hb₁
    have hpair_sub : ({b₁, b₂} : Finset (ℝ × ℝ)) ⊆ blueOutliers B W.region := by
      intro p hp
      rw [mem_blueOutliers_of_isClosed W.isClosed_region]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨hb₁, fun h ↦ hb₁_out (hsub h)⟩
      · exact ⟨hb₂, fun h ↦ hb₂_out (hsub h)⟩
    have hcard2 : 2 ≤ kB B W.region := by
      rw [kB_eq_card]
      calc 2 = ({b₁, b₂} : Finset (ℝ × ℝ)).card := (Finset.card_pair hb21.symm).symm
        _ ≤ (blueOutliers B W.region).card := Finset.card_le_card hpair_sub
    rw [kTotal_eq]; omega

/-- Helper: shrinking `allOutliers` shrinks `kR`, `kB`, and `kTotal` simultaneously on disjoint
`B, R`. -/
private lemma outlier_counts_le_of_allOutliers_subset {B R : Finset (ℝ × ℝ)}
    (hdisj : Disjoint B R) {W₁ W₂ : Set (ℝ × ℝ)}
    (hsub : allOutliers B R W₁ ⊆ allOutliers B R W₂) :
    kR R W₁ ≤ kR R W₂ ∧ kB B W₁ ≤ kB B W₂ ∧ kTotal B R W₁ ≤ kTotal B R W₂ := by
  have hRsub : redOutliers R W₁ ⊆ redOutliers R W₂ := by
    intro r hr
    have hmem := hsub ((mem_allOutliers).mpr (Or.inl hr))
    rw [mem_allOutliers] at hmem
    rcases hmem with hr2 | hb2
    · exact hr2
    · exfalso
      exact Finset.disjoint_left.mp hdisj ((mem_blueOutliers).mp hb2).1 ((mem_redOutliers).mp hr).1
  have hBsub : blueOutliers B W₁ ⊆ blueOutliers B W₂ := by
    intro b hb
    have hmem := hsub ((mem_allOutliers).mpr (Or.inr hb))
    rw [mem_allOutliers] at hmem
    rcases hmem with hr2 | hb2
    · exfalso
      exact Finset.disjoint_left.mp hdisj ((mem_blueOutliers).mp hb).1 ((mem_redOutliers).mp hr2).1
    · exact hb2
  have hkR := kR_le_of_subset hRsub
  have hkB := kB_le_of_subset hBsub
  refine ⟨hkR, hkB, ?_⟩
  rw [kTotal_eq, kTotal_eq]; omega

/-- **Repaired Lemma 3.2 for single wedges** (`main.tex:411-414`): given any single wedge `W` with
at least one correctly classified point of each color, there exists a single wedge `W'` whose two
bounding lines each pass through a red and a blue point with `kR ≤`, `kB ≤`, and `kTotal ≤`. -/
theorem lem_redBlueOptimum_single {B R : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) (W : SingleWedge)
    (hB : ∃ b ∈ B, b ∈ W.region) (hR : ∃ r ∈ R, r ∉ interior W.region) :
    ∃ W' : SingleWedge,
      W'.line1.hasRedAndBlue B R ∧
      W'.line2.hasRedAndBlue B R ∧
      kR R W'.region ≤ kR R W.region ∧
      kB B W'.region ≤ kB B W.region ∧
      kTotal B R W'.region ≤ kTotal B R W.region := by
  obtain ⟨W', h1, h2, hsub⟩ := claim_lines_on_points_single hgp W hB hR
  obtain ⟨hkR, hkB, hkT⟩ := outlier_counts_le_of_allOutliers_subset hgp.disjoint hsub
  exact ⟨W', h1, h2, hkR, hkB, hkT⟩

/-- **Repaired Lemma 3.2 for double wedges** (`main.tex:411-414`): given any double wedge `W` with
at least one correctly classified point of each color, there exists a double wedge `W'` whose two
bounding lines each pass through a red and a blue point with `kR ≤`, `kB ≤`, and `kTotal ≤`. -/
theorem lem_redBlueOptimum_double {B R : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) (W : DoubleWedge)
    (hB : ∃ b ∈ B, b ∈ W.region) (hR : ∃ r ∈ R, r ∉ interior W.region) :
    ∃ W' : DoubleWedge,
      W'.line1.hasRedAndBlue B R ∧
      W'.line2.hasRedAndBlue B R ∧
      kR R W'.region ≤ kR R W.region ∧
      kB B W'.region ≤ kB B W.region ∧
      kTotal B R W'.region ≤ kTotal B R W.region := by
  obtain ⟨W', h1, h2, hsub⟩ := claim_lines_on_points_double hgp W hB hR
  obtain ⟨hkR, hkB, hkT⟩ := outlier_counts_le_of_allOutliers_subset hgp.disjoint hsub
  exact ⟨W', h1, h2, hkR, hkB, hkT⟩

/-- Helper: for any `p₀` disjoint from a finite set `S` with `p₀.1 ≠ q.1` for all `q ∈ S`, there
exist two non-vertical lines through `p₀` with `a₁ < a₂` whose bowtie avoids every `q ∈ S`! -/
private lemma exists_thin_bowtie_avoiding {p₀ : ℝ × ℝ} {S : Finset (ℝ × ℝ)}
    (hx : ∀ q ∈ S, q.1 ≠ p₀.1) :
    ∃ (a₁ a₂ : ℝ) (hlt : a₁ < a₂),
      let W : DoubleWedge :=
        ⟨.nonVert a₁ (p₀.2 - a₁ * p₀.1), .nonVert a₂ (p₀.2 - a₂ * p₀.1),
          WithBot.coe_lt_coe.mpr hlt, .bowtie⟩
      p₀ ∈ W.region ∧ ∀ q ∈ S, q ∉ W.region := by
  let slopes := S.image (fun q ↦ (q.2 - p₀.2) / (q.1 - p₀.1))
  let M : ℝ := if h : slopes.Nonempty then slopes.max' h + 1 else 0
  refine ⟨M, M + 1, by linarith, ?_, ?_⟩
  · rw [DoubleWedge.region_of_bowtie rfl]
    simp [eastRegion_eq_inter, Line.upperHalf_nonVert, Line.lowerHalf_nonVert]
  · intro q hq hmem
    have hq_mem : (q.2 - p₀.2) / (q.1 - p₀.1) ∈ slopes := Finset.mem_image.mpr ⟨q, hq, rfl⟩
    have hltM : (q.2 - p₀.2) / (q.1 - p₀.1) < M := by
      have hne : slopes.Nonempty := ⟨_, hq_mem⟩
      dsimp only [M]; simp only [hne, ↓reduceDIte]
      exact lt_of_le_of_lt (Finset.le_max' slopes _ hq_mem) (by linarith)
    rw [DoubleWedge.region_of_bowtie rfl] at hmem
    simp only [eastRegion_eq_inter, westRegion_eq_inter, Set.mem_union, Set.mem_inter_iff,
      Line.upperHalf_nonVert, Line.lowerHalf_nonVert, Set.mem_ofPred_eq] at hmem
    have hne : q.1 - p₀.1 ≠ 0 := sub_ne_zero.mpr (hx q hq)
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hmul := (div_lt_iff_of_neg hneg).mp hltM
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
    · have hmul := (div_lt_iff₀ hpos).mp hltM
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith

private lemma exists_blue_mem_of_kB_lt {B : Finset (ℝ × ℝ)} {S : Set (ℝ × ℝ)}
    (hclosed : IsClosed S) (hlt : kB B S < B.card) : ∃ b ∈ B, b ∈ S := by
  have hsum := kB_add_mem_eq_card_of_isClosed (B := B) hclosed
  have hpos : 0 < (B.filter (fun b ↦ decProp (b ∈ S))).card := by omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  exact ⟨b, (Finset.mem_filter.mp hb).1, (decProp_eq_true _).mp (Finset.mem_filter.mp hb).2⟩

/-- Unconditional Lemma 3.2 for single-wedge blue outliers (`kR = 0`): for nonempty `B` and `R`,
any optimal `kR = 0` single wedge can be replaced by a red-blue-line single wedge with no more
blue outliers and still `kR = 0`. -/
theorem lem_redBlueOptimum_single_kB {B R : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) (hB_ne : B.Nonempty) (hR_ne : R.Nonempty)
    (W : SingleWedge) (hW_opt : kR R W.region = 0 ∧ ∀ W0 : SingleWedge, kR R W0.region = 0 →
      kB B W.region ≤ kB B W0.region) :
    ∃ W' : SingleWedge,
      W'.line1.hasRedAndBlue B R ∧
      W'.line2.hasRedAndBlue B R ∧
      kR R W'.region = 0 ∧
      kB B W'.region ≤ kB B W.region := by
  obtain ⟨b₀, hb₀⟩ := hB_ne
  obtain ⟨r₀, hr₀⟩ := hR_ne
  -- A thin `East` single wedge through `b₀` avoids all of `R` (`kR = 0`) and contains `b₀` (`kB <
  -- |B|`)!
  obtain ⟨a₁, a₂, hlt, _, havoid⟩ := exists_thin_bowtie_avoiding (p₀ := b₀) (S := R) (fun r hr ↦
    hgp.distinctX r (Finset.mem_union_right B hr) b₀ (Finset.mem_union_left R hb₀)
      (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb₀ (h ▸ hr)))
  let W_thin : SingleWedge :=
    ⟨.nonVert a₁ (b₀.2 - a₁ * b₀.1), .nonVert a₂ (b₀.2 - a₂ * b₀.1),
      WithBot.coe_lt_coe.mpr hlt, .east⟩
  have hthin_R : kR R W_thin.region = 0 := by
    rw [kR_eq_zero_iff]
    intro r hr hmem
    have hmem_c : r ∈ W_thin.region := interior_subset hmem
    exact havoid r hr (Or.inl hmem_c)
  have hthin_b0 : b₀ ∈ W_thin.region := by
    rw [SingleWedge.region_of_east rfl]
    simp [W_thin, eastRegion_eq_inter, Line.upperHalf_nonVert, Line.lowerHalf_nonVert]
  have hthin_lt : kB B W_thin.region < B.card := by
    have hsum := kB_add_mem_eq_card_of_isClosed (B := B) W_thin.isClosed_region
    have hpos : 0 < (B.filter (fun b ↦ decProp (b ∈ W_thin.region))).card :=
      Finset.card_pos.mpr ⟨b₀, by simp [hb₀, hthin_b0]⟩
    omega
  have hW_lt : kB B W.region < B.card := lt_of_le_of_lt (hW_opt.2 W_thin hthin_R) hthin_lt
  have hB_ok : ∃ b ∈ B, b ∈ W.region := exists_blue_mem_of_kB_lt W.isClosed_region hW_lt
  have hR_ok : ∃ r ∈ R, r ∉ interior W.region :=
    ⟨r₀, hr₀, (kR_eq_zero_iff.mp hW_opt.1) r₀ hr₀⟩
  obtain ⟨W', h1, h2, hkR, hkB, _⟩ := lem_redBlueOptimum_single hgp W hB_ok hR_ok
  exact ⟨W', h1, h2, Nat.eq_zero_of_le_zero (hkR.trans (le_of_eq hW_opt.1)), hkB⟩

/-- Unconditional Lemma 3.2 for double-wedge red outliers (`kB = 0`). -/
theorem lem_redBlueOptimum_double_kR {B R : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) (hB_ne : B.Nonempty) (hR_ne : R.Nonempty)
    (W : DoubleWedge) (hW_opt : kB B W.region = 0 ∧ ∀ W0 : DoubleWedge, kB B W0.region = 0 →
      kR R W.region ≤ kR R W0.region) :
    ∃ W' : DoubleWedge,
      W'.line1.hasRedAndBlue B R ∧
      W'.line2.hasRedAndBlue B R ∧
      kB B W'.region = 0 ∧
      kR R W'.region ≤ kR R W.region := by
  obtain ⟨b₀, hb₀⟩ := hB_ne
  obtain ⟨r₀, hr₀⟩ := hR_ne
  -- Take a thin bowtie through `r₀` avoiding `B`, then flip it to an hourglass containing all of
  -- `B`
  -- (`kB = 0`) with `r₀ ∉ int(hourglass)` (`kR < |R|`)!
  obtain ⟨a₁, a₂, hlt, _, havoid⟩ := exists_thin_bowtie_avoiding (p₀ := r₀) (S := B) (fun b hb ↦
    hgp.distinctX b (Finset.mem_union_left R hb) r₀ (Finset.mem_union_right B hr₀)
      (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb (h ▸ hr₀)))
  let W_hg : DoubleWedge :=
    ⟨.nonVert a₁ (r₀.2 - a₁ * r₀.1), .nonVert a₂ (r₀.2 - a₂ * r₀.1),
      WithBot.coe_lt_coe.mpr hlt, .hourglass⟩
  have hhg_B : kB B W_hg.region = 0 := by
    rw [kB_eq_zero_iff_of_isClosed W_hg.isClosed_region]
    intro b hb
    have hnot := havoid b hb
    rw [DoubleWedge.region_of_bowtie rfl] at hnot
    rw [DoubleWedge.region_of_hourglass rfl]
    simp only [W_hg, eastRegion_eq_inter, westRegion_eq_inter, northRegion_eq_inter,
      southRegion_eq_inter, Set.mem_union, Set.mem_inter_iff, Line.upperHalf_nonVert,
      Line.lowerHalf_nonVert, Set.mem_ofPred_eq] at hnot ⊢
    by_contra hbad
    simp only [not_or, not_and, not_le] at hbad
    apply hnot
    by_cases h1 : a₁ * b.1 + (r₀.2 - a₁ * r₀.1) ≤ b.2
    · exact Or.inl ⟨h1, le_of_lt (hbad.1 h1)⟩
    · exact Or.inr ⟨le_of_lt (not_le.mp h1), le_of_lt (hbad.2 (le_of_lt (not_le.mp h1)))⟩
  have hhg_r0 : r₀ ∉ interior W_hg.region := by
    rw [W_hg.interior_region]
    simp [W_hg, Line.openUpperHalf_nonVert, Line.openLowerHalf_nonVert]
  have hhg_lt : kR R W_hg.region < R.card := by
    have hsum := kR_add_correct_eq_card R W_hg.region
    have hpos : 0 < (R.filter (fun r ↦ decProp (r ∉ interior W_hg.region))).card :=
      Finset.card_pos.mpr ⟨r₀, by simp [hr₀, hhg_r0]⟩
    omega
  have hW_lt : kR R W.region < R.card := lt_of_le_of_lt (hW_opt.2 W_hg hhg_B) hhg_lt
  have hB_ok : ∃ b ∈ B, b ∈ W.region :=
    ⟨b₀, hb₀, (kB_eq_zero_iff_of_isClosed W.isClosed_region).mp hW_opt.1 b₀ hb₀⟩
  have hR_ok : ∃ r ∈ R, r ∉ interior W.region := by
    have hsum := kR_add_correct_eq_card R W.region
    have hpos : 0 < (R.filter (fun r ↦ decProp (r ∉ interior W.region))).card := by omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
    exact ⟨r, (Finset.mem_filter.mp hr).1, (decProp_eq_true _).mp (Finset.mem_filter.mp hr).2⟩
  obtain ⟨W', h1, h2, hkR, hkB, _⟩ := lem_redBlueOptimum_double hgp W hB_ok hR_ok
  exact ⟨W', h1, h2, Nat.eq_zero_of_le_zero (hkB.trans (le_of_eq hW_opt.1)), hkR⟩

/-- Unconditional Lemma 3.2 for double-wedge blue outliers (`kR = 0`). -/
theorem lem_redBlueOptimum_double_kB {B R : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) (hB_ne : B.Nonempty) (hR_ne : R.Nonempty)
    (W : DoubleWedge) (hW_opt : kR R W.region = 0 ∧ ∀ W0 : DoubleWedge, kR R W0.region = 0 →
      kB B W.region ≤ kB B W0.region) :
    ∃ W' : DoubleWedge,
      W'.line1.hasRedAndBlue B R ∧
      W'.line2.hasRedAndBlue B R ∧
      kR R W'.region = 0 ∧
      kB B W'.region ≤ kB B W.region := by
  obtain ⟨b₀, hb₀⟩ := hB_ne
  obtain ⟨r₀, hr₀⟩ := hR_ne
  obtain ⟨a₁, a₂, hlt, hb0_in, havoid⟩ := exists_thin_bowtie_avoiding (p₀ := b₀) (S :=
    R) (fun r hr ↦
    hgp.distinctX r (Finset.mem_union_right B hr) b₀ (Finset.mem_union_left R hb₀)
      (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb₀ (h ▸ hr)))
  let W_bt : DoubleWedge :=
    ⟨.nonVert a₁ (b₀.2 - a₁ * b₀.1), .nonVert a₂ (b₀.2 - a₂ * b₀.1),
      WithBot.coe_lt_coe.mpr hlt, .bowtie⟩
  have hbt_R : kR R W_bt.region = 0 := by
    rw [kR_eq_zero_iff]; intro r hr hmem; exact havoid r hr (interior_subset hmem)
  have hbt_lt : kB B W_bt.region < B.card := by
    have hsum := kB_add_mem_eq_card_of_isClosed (B := B) W_bt.isClosed_region
    have hmem : b₀ ∈ W_bt.region := hb0_in
    have hpos : 0 < (B.filter (fun b ↦ decProp (b ∈ W_bt.region))).card :=
      Finset.card_pos.mpr ⟨b₀, by simp [hb₀, hmem]⟩
    omega
  have hW_lt : kB B W.region < B.card := lt_of_le_of_lt (hW_opt.2 W_bt hbt_R) hbt_lt
  have hB_ok : ∃ b ∈ B, b ∈ W.region := exists_blue_mem_of_kB_lt W.isClosed_region hW_lt
  have hR_ok : ∃ r ∈ R, r ∉ interior W.region := ⟨r₀, hr₀, (kR_eq_zero_iff.mp hW_opt.1) r₀ hr₀⟩
  obtain ⟨W', h1, h2, hkR, hkB, _⟩ := lem_redBlueOptimum_double hgp W hB_ok hR_ok
  exact ⟨W', h1, h2, Nat.eq_zero_of_le_zero (hkR.trans (le_of_eq hW_opt.1)), hkB⟩

/-- Unconditional Lemma 3.2 for double-wedge total outliers (`kTotal`). -/
theorem lem_redBlueOptimum_double_kTotal {B R : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) (hB_ne : B.Nonempty) (hR_ne : R.Nonempty)
    (W : DoubleWedge) (hW_opt : ∀ W0 : DoubleWedge, kTotal B R W.region ≤ kTotal B R W0.region) :
    ∃ W' : DoubleWedge,
      W'.line1.hasRedAndBlue B R ∧
      W'.line2.hasRedAndBlue B R ∧
      kTotal B R W'.region ≤ kTotal B R W.region := by
  obtain ⟨b₀, hb₀⟩ := hB_ne
  obtain ⟨r₀, hr₀⟩ := hR_ne
  -- Upper bound 1: thin bowtie through `b₀` avoiding `R` has `kTotal < B.card`.
  obtain ⟨a₁, a₂, hlt1, hb0_in, havoidR⟩ := exists_thin_bowtie_avoiding (p₀ := b₀) (S := R)
    (fun r hr ↦ hgp.distinctX r (Finset.mem_union_right B hr) b₀ (Finset.mem_union_left R hb₀)
      (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb₀ (h ▸ hr)))
  let W_bt : DoubleWedge :=
    ⟨.nonVert a₁ (b₀.2 - a₁ * b₀.1), .nonVert a₂ (b₀.2 - a₂ * b₀.1),
      WithBot.coe_lt_coe.mpr hlt1, .bowtie⟩
  have hbt_T : kTotal B R W_bt.region < B.card := by
    rw [kTotal_eq]
    have hR0 : kR R W_bt.region = 0 := by
      rw [kR_eq_zero_iff]; intro r hr hmem; exact havoidR r hr (interior_subset hmem)
    have hsum := kB_add_mem_eq_card_of_isClosed (B := B) W_bt.isClosed_region
    have hmem : b₀ ∈ W_bt.region := hb0_in
    have hpos : 0 < (B.filter (fun b ↦ decProp (b ∈ W_bt.region))).card :=
      Finset.card_pos.mpr ⟨b₀, by simp [hb₀, hmem]⟩
    omega
  -- Upper bound 2: thin hourglass through `r₀` containing `B` has `kTotal < R.card`.
  obtain ⟨c₁, c₂, hlt2, _, havoidB⟩ := exists_thin_bowtie_avoiding (p₀ := r₀) (S := B)
    (fun b hb ↦ hgp.distinctX b (Finset.mem_union_left R hb) r₀ (Finset.mem_union_right B hr₀)
      (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb (h ▸ hr₀)))
  let W_hg : DoubleWedge :=
    ⟨.nonVert c₁ (r₀.2 - c₁ * r₀.1), .nonVert c₂ (r₀.2 - c₂ * r₀.1),
      WithBot.coe_lt_coe.mpr hlt2, .hourglass⟩
  have hhg_T : kTotal B R W_hg.region < R.card := by
    rw [kTotal_eq]
    have hB0 : kB B W_hg.region = 0 := by
      rw [kB_eq_zero_iff_of_isClosed W_hg.isClosed_region]
      intro b hb
      have hnot := havoidB b hb
      rw [DoubleWedge.region_of_bowtie rfl] at hnot
      rw [DoubleWedge.region_of_hourglass rfl]
      simp only [W_hg, eastRegion_eq_inter, westRegion_eq_inter, northRegion_eq_inter,
        southRegion_eq_inter, Set.mem_union, Set.mem_inter_iff, Line.upperHalf_nonVert,
        Line.lowerHalf_nonVert, Set.mem_ofPred_eq] at hnot ⊢
      by_contra hbad; simp only [not_or, not_and, not_le] at hbad; apply hnot
      by_cases h1 : c₁ * b.1 + (r₀.2 - c₁ * r₀.1) ≤ b.2
      · exact Or.inl ⟨h1, le_of_lt (hbad.1 h1)⟩
      · exact Or.inr ⟨le_of_lt (not_le.mp h1), le_of_lt (hbad.2 (le_of_lt (not_le.mp h1)))⟩
    have hr0_out : r₀ ∉ interior W_hg.region := by
      rw [W_hg.interior_region]; simp [W_hg, Line.openUpperHalf_nonVert, Line.openLowerHalf_nonVert]
    have hsum := kR_add_correct_eq_card R W_hg.region
    have hpos : 0 < (R.filter (fun r ↦ decProp (r ∉ interior W_hg.region))).card :=
      Finset.card_pos.mpr ⟨r₀, by simp [hr₀, hr0_out]⟩
    omega
  have hW_ltB : kB B W.region < B.card := by
    have := lt_of_le_of_lt (hW_opt W_bt) hbt_T; rw [kTotal_eq] at this; omega
  have hW_ltR : kR R W.region < R.card := by
    have := lt_of_le_of_lt (hW_opt W_hg) hhg_T; rw [kTotal_eq] at this; omega
  have hB_ok : ∃ b ∈ B, b ∈ W.region := exists_blue_mem_of_kB_lt W.isClosed_region hW_ltB
  have hR_ok : ∃ r ∈ R, r ∉ interior W.region := by
    have hsum := kR_add_correct_eq_card R W.region
    have hpos : 0 < (R.filter (fun r ↦ decProp (r ∉ interior W.region))).card := by omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
    exact ⟨r, (Finset.mem_filter.mp hr).1, (decProp_eq_true _).mp (Finset.mem_filter.mp hr).2⟩
  obtain ⟨W', h1, h2, _, _, hkT⟩ := lem_redBlueOptimum_double hgp W hB_ok hR_ok
  exact ⟨W', h1, h2, hkT⟩

end Papers.arxiv_2401_02897
