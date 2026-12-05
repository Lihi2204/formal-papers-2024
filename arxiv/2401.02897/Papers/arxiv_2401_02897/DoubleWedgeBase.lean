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

public import Papers.arxiv_2401_02897.Arrangement

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Shared Geometric Foundations for Section 7 (Double-Wedge Classification)

This module provides the shared duality, perturbation, bounding-box clamping, and convex-face
ray-intersection lemmas used by both Section 7.1 (`DoubleWedgeRed.lean`, red outliers) and
Section 7.2 (`DoubleWedgeBlue.lean`, blue outliers) of *Robust Bichromatic Classification using
Two Lines* (`arXiv:2401.02897`).

## Main definitions

- `bowtieOfDualPair`: constructs the non-vertical bowtie double wedge from any two dual points
  `q₁, q₂` with `q₁.1 ≠ q₂.1`.

## Main results

- `exists_nonVert_doubleWedge_same_outliers`: every double wedge (even with a vertical bounding
  line) has a non-vertical double wedge of the same kind with identical `kR` and `kB`.
- `exists_in_openBox_same_cell`: every nonempty open cell of `A(L)` intersects `openBox box`
  whenever `box.Valid L`.
- `perturb_point_off_lines`, `perturb_pair_for_red_outliers`, `perturb_pair_for_blue_outliers`:
  general-position perturbations moving dual endpoints strictly off `B* ∪ R*` and into `openBox`.
- `ray_hit_face_boundary`: every ray starting in the strict interior of an arrangement face hits
  some half-edge of that face's boundary cycle.
-/

public section

namespace Papers.arxiv_2401_02897

/-! ### Section 1: Symmetric Bowtie Construction and Segment Monotonicity -/

/-- The dual line `(p.1, -p.2)` satisfies `lineSign (p.1, -p.2) q = q.2 - dualEval p q.1`. -/
theorem lineSign_dual (p q : ℝ × ℝ) :
    lineSign (p.1, -p.2) q = q.2 - dualEval p q.1 := by
  simp only [lineSign_eq_sub, affEval_eq_mul_add, dualEval_eq_mul_sub]; ring

/-- Constructs the non-vertical bowtie double wedge from any two dual points `q₁, q₂` with
`q₁.1 ≠ q₂.1`, automatically ordering them by `x`-coordinate. -/
noncomputable def bowtieOfDualPair (q₁ q₂ : ℝ × ℝ) (hne : q₁.1 ≠ q₂.1) : DoubleWedge :=
  if h : q₁.1 < q₂.1 then
    ⟨primalLine q₁, primalLine q₂, WithBot.coe_lt_coe.mpr h, .bowtie⟩
  else
    ⟨primalLine q₂, primalLine q₁,
      WithBot.coe_lt_coe.mpr (lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)), .bowtie⟩

/-- `bowtieOfDualPair` always produces a `.bowtie` double wedge. -/
theorem bowtieOfDualPair_kind (q₁ q₂ : ℝ × ℝ) (hne : q₁.1 ≠ q₂.1) :
    (bowtieOfDualPair q₁ q₂ hne).kind = .bowtie := by
  unfold bowtieOfDualPair; split_ifs <;> rfl

/-- Symmetric closed duality for `bowtieOfDualPair`: `p` lies in the bowtie iff the dual segment
`q₁ -- q₂` crosses or touches `p*`. -/
theorem mem_bowtieOfDualPair_iff {q₁ q₂ : ℝ × ℝ} (hne : q₁.1 ≠ q₂.1) (p : ℝ × ℝ) :
    p ∈ (bowtieOfDualPair q₁ q₂ hne).region ↔
      lineSign (p.1, -p.2) q₁ * lineSign (p.1, -p.2) q₂ ≤ 0 := by
  rw [lineSign_dual, lineSign_dual]
  unfold bowtieOfDualPair
  split_ifs with h
  · exact mem_bowtie_iff_dual_crosses h p
  · have h' : q₂.1 < q₁.1 := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
    have hiff := mem_bowtie_iff_dual_crosses h' p
    dsimp only at hiff
    rw [hiff, mul_comm]

/-- Symmetric strict duality for `bowtieOfDualPair`: `p` is a red outlier (`p ∈ interior W`) iff
`q₁` and `q₂` lie strictly on opposite sides of `p*`. -/
theorem mem_interior_bowtieOfDualPair_iff {q₁ q₂ : ℝ × ℝ} (hne : q₁.1 ≠ q₂.1) (p : ℝ × ℝ) :
    p ∈ interior (bowtieOfDualPair q₁ q₂ hne).region ↔
      lineSign (p.1, -p.2) q₁ * lineSign (p.1, -p.2) q₂ < 0 := by
  rw [lineSign_dual, lineSign_dual]
  unfold bowtieOfDualPair
  split_ifs with h
  · exact mem_interior_bowtie_iff_dual_strict h p
  · have h' : q₂.1 < q₁.1 := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
    have hiff := mem_interior_bowtie_iff_dual_strict h' p
    dsimp only at hiff
    rw [hiff, mul_comm]

/-- Affine interpolation identity for `lineSign` along `segLerp`. -/
theorem lineSign_segLerp_eq (ℓ a b : ℝ × ℝ) (t : ℝ) :
    lineSign ℓ (segLerp a b t) = lineSign ℓ a + t * (lineSign ℓ b - lineSign ℓ a) := by
  simp only [lineSign_eq_sub, affEval_eq_mul_add, segLerp_eq_mk]; ring

/-- Any line strictly crossed by a subsegment of `a -- b` is also strictly crossed by `a -- b`. -/
theorem lineSign_strict_of_subseg {ℓ a b : ℝ × ℝ} {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1) (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ ≤ 1)
    (hcross : lineSign ℓ (segLerp a b t₁) * lineSign ℓ (segLerp a b t₂) < 0) :
    lineSign ℓ a * lineSign ℓ b < 0 := by
  rw [lineSign_segLerp_eq, lineSign_segLerp_eq] at hcross
  by_contra hge
  push Not at hge
  rcases le_total 0 (lineSign ℓ a) with ha | ha
  · rcases le_total 0 (lineSign ℓ b) with hb | hb
    · have h1 : 0 ≤ lineSign ℓ a + t₁ * (lineSign ℓ b - lineSign ℓ a) := by nlinarith
      have h2 : 0 ≤ lineSign ℓ a + t₂ * (lineSign ℓ b - lineSign ℓ a) := by nlinarith
      nlinarith
    · have ha0 : lineSign ℓ a = 0 ∨ lineSign ℓ b = 0 := by
        have h0 : lineSign ℓ a * lineSign ℓ b = 0 := le_antisymm (by nlinarith) hge
        exact mul_eq_zero.mp h0
      rcases ha0 with hz | hz
      · rw [hz] at hcross
        have hfac : (0 + t₁ * (lineSign ℓ b - 0)) * (0 + t₂ * (lineSign ℓ b - 0)) =
            t₁ * t₂ * (lineSign ℓ b) ^ 2 := by ring
        rw [hfac] at hcross
        nlinarith [sq_nonneg (lineSign ℓ b), mul_nonneg ht₁0 ht₂0]
      · rw [hz] at hcross
        have hfac : (lineSign ℓ a + t₁ * (0 - lineSign ℓ a)) *
            (lineSign ℓ a + t₂ * (0 - lineSign ℓ a)) =
            (1 - t₁) * (1 - t₂) * (lineSign ℓ a) ^ 2 := by ring
        rw [hfac] at hcross
        nlinarith [sq_nonneg (lineSign ℓ a), mul_nonneg (sub_nonneg.mpr ht₁1) (sub_nonneg.mpr ht₂1)]
  · rcases le_total 0 (lineSign ℓ b) with hb | hb
    · have h0 : lineSign ℓ a * lineSign ℓ b = 0 := le_antisymm (by nlinarith) hge
      rcases mul_eq_zero.mp h0 with hz | hz
      · rw [hz] at hcross
        have hfac : (0 + t₁ * (lineSign ℓ b - 0)) * (0 + t₂ * (lineSign ℓ b - 0)) =
            t₁ * t₂ * (lineSign ℓ b) ^ 2 := by ring
        rw [hfac] at hcross
        nlinarith [sq_nonneg (lineSign ℓ b), mul_nonneg ht₁0 ht₂0]
      · rw [hz] at hcross
        have hfac : (lineSign ℓ a + t₁ * (0 - lineSign ℓ a)) *
            (lineSign ℓ a + t₂ * (0 - lineSign ℓ a)) =
            (1 - t₁) * (1 - t₂) * (lineSign ℓ a) ^ 2 := by ring
        rw [hfac] at hcross
        nlinarith [sq_nonneg (lineSign ℓ a), mul_nonneg (sub_nonneg.mpr ht₁1) (sub_nonneg.mpr ht₂1)]
    · have h1 : lineSign ℓ a + t₁ * (lineSign ℓ b - lineSign ℓ a) ≤ 0 := by nlinarith
      have h2 : lineSign ℓ a + t₂ * (lineSign ℓ b - lineSign ℓ a) ≤ 0 := by nlinarith
      nlinarith

/-! ### Section 2: Eliminating Vertical Bounding Lines on `DoubleWedge` -/

/-- Under `GeneralPosition B R`, every `DoubleWedge` (even with a vertical `line1`) admits a
non-vertical `DoubleWedge` of the same kind with identical `kR` and `kB`. -/
theorem exists_nonVert_doubleWedge_same_outliers {B R : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) (W : DoubleWedge) :
    ∃ W' : DoubleWedge,
      W'.kind = W.kind ∧ W'.line1.IsNonVert ∧ W'.line2.IsNonVert ∧
      kR R W'.region = kR R W.region ∧ kB B W'.region = kB B W.region := by
  classical
  cases hℓ₁ : W.line1 with
  | nonVert a₁ b₁ =>
    cases hℓ₂ : W.line2 with
    | vert c₂ =>
      have hlt := W.slope_lt
      rw [hℓ₁, hℓ₂] at hlt
      simp at hlt
    | nonVert a₂ b₂ =>
      exact ⟨W, rfl, by simp [hℓ₁], by simp [hℓ₂], rfl, rfl⟩
  | vert c =>
    cases hℓ₂ : W.line2 with
    | vert c₂ =>
      have hlt := W.slope_lt
      rw [hℓ₁, hℓ₂] at hlt
      simp at hlt
    | nonVert a₂ b₂ =>
      let y₁ : ℝ := if h : ∃ p₀ ∈ B ∪ R, p₀.1 = c then (Classical.choose h).2 else 0
      let M : ℝ := (B ∪ R).sup' (Finset.card_pos.mp (by have := hgp.three_le_card; omega))
        (fun p ↦ if p.1 = c then 0 else |p.2 - y₁| / |p.1 - c|) + 1
      let a₁ : ℝ := min (a₂ - 1) (-M - 1)
      have ha₁_lt : a₁ < a₂ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have ha₁_neg : M < -a₁ := by
        have h1 : a₁ ≤ -M - 1 := min_le_right _ _
        linarith
      let ℓ₁' : Line := .nonVert a₁ (y₁ - a₁ * c)
      let W' : DoubleWedge := ⟨ℓ₁', .nonVert a₂ b₂, WithBot.coe_lt_coe.mpr ha₁_lt, W.kind⟩
      -- Show `ℓ₁'.signedVal p` has the exact same sign as `(.vert c).signedVal p` on `B ∪ R`.
      have hsign_eq : ∀ p ∈ B ∪ R,
          (0 ≤ ℓ₁'.signedVal p ↔ 0 ≤ (Line.vert c).signedVal p) ∧
          (ℓ₁'.signedVal p ≤ 0 ↔ (Line.vert c).signedVal p ≤ 0) ∧
          (0 < ℓ₁'.signedVal p ↔ 0 < (Line.vert c).signedVal p) ∧
          (ℓ₁'.signedVal p < 0 ↔ (Line.vert c).signedVal p < 0) := by
        intro p hp
        by_cases hpc : p.1 = c
        · have hex : ∃ p₀ ∈ B ∪ R, p₀.1 = c := ⟨p, hp, hpc⟩
          have hp_eq : p = Classical.choose hex := by
            by_contra hne
            exact hgp.distinctX p hp (Classical.choose hex) (Classical.choose_spec hex).1 hne
              (hpc.trans (Classical.choose_spec hex).2.symm)
          have hy₁ : y₁ = p.2 := by
            dsimp only [y₁]
            simp only [hex, ↓reduceDIte, ← hp_eq]
          have hv1 : ℓ₁'.signedVal p = 0 := by
            simp only [ℓ₁', Line.signedVal_nonVert, hpc, hy₁]; ring
          have hv2 : (Line.vert c).signedVal p = 0 := by
            simp only [Line.signedVal_vert, hpc, sub_self]
          rw [hv1, hv2]; exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
        · have hdiff_pos : 0 < |p.1 - c| := abs_pos.mpr (sub_ne_zero.mpr hpc)
          have hle_M : |p.2 - y₁| / |p.1 - c| < M := by
            have hsup : (if p.1 = c then (0 : ℝ) else |p.2 - y₁| / |p.1 - c|) ≤
                (B ∪ R).sup' (Finset.card_pos.mp (by have := hgp.three_le_card; omega))
                  (fun q ↦ if q.1 = c then 0 else |q.2 - y₁| / |q.1 - c|) :=
              Finset.le_sup' (f := fun q ↦ if q.1 = c then (0 : ℝ) else |q.2 - y₁| / |q.1 - c|) hp
            simp only [hpc, ↓reduceIte] at hsup
            dsimp only [M]; linarith
          have hdom : |p.2 - y₁| < (-a₁) * |p.1 - c| := by
            have h1 : |p.2 - y₁| / |p.1 - c| < -a₁ := lt_trans hle_M ha₁_neg
            exact (div_lt_iff₀ hdiff_pos).mp h1
          have hval : ℓ₁'.signedVal p = (-a₁) * (p.1 - c) + (p.2 - y₁) := by
            simp only [ℓ₁', Line.signedVal_nonVert]; ring
          have hv2 : (Line.vert c).signedVal p = p.1 - c := rfl
          rw [hval, hv2]
          rcases lt_or_gt_of_ne (sub_ne_zero.mpr hpc) with hlt | hgt
          · have habs : |p.1 - c| = -(p.1 - c) := abs_of_neg hlt
            rw [habs] at hdom
            have hneg : (-a₁) * (p.1 - c) + (p.2 - y₁) < 0 := by
              have := (abs_lt.mp hdom).2; linarith
            refine ⟨iff_of_false (by linarith) (by linarith),
              iff_of_true (by linarith) (by linarith),
              iff_of_false (by linarith) (by linarith),
              iff_of_true hneg hlt⟩
          · have habs : |p.1 - c| = p.1 - c := abs_of_pos hgt
            rw [habs] at hdom
            have hpos : 0 < (-a₁) * (p.1 - c) + (p.2 - y₁) := by
              have := (abs_lt.mp hdom).1; linarith
            refine ⟨iff_of_true (by linarith) (by linarith),
              iff_of_false (by linarith) (by linarith),
              iff_of_true hpos hgt,
              iff_of_false (by linarith) (by linarith)⟩
      have hreg_iff : ∀ p ∈ B ∪ R, p ∈ W'.region ↔ p ∈ W.region := by
        intro p hp
        obtain ⟨hge, hle, _, _⟩ := hsign_eq p hp
        cases hk : W.kind <;>
          simp only [W', DoubleWedge.region_of_bowtie, DoubleWedge.region_of_hourglass, hk,
            eastRegion_eq_inter, westRegion_eq_inter,
            northRegion_eq_inter, southRegion_eq_inter,
            Set.mem_union, Set.mem_inter_iff, Line.mem_upperHalf_iff_signedVal,
            Line.mem_lowerHalf_iff_signedVal, hℓ₁, hℓ₂, hge, hle]
      have hint_iff : ∀ p ∈ B ∪ R, p ∈ interior W'.region ↔ p ∈ interior W.region := by
        intro p hp
        obtain ⟨_, _, hgt, hlt⟩ := hsign_eq p hp
        rw [W'.interior_region, W.interior_region]
        dsimp only [W']
        cases hk : W.kind <;>
          simp only [Set.mem_union, Set.mem_inter_iff,
            Line.mem_openUpperHalf_iff_signedVal, Line.mem_openLowerHalf_iff_signedVal,
            hℓ₁, hℓ₂, hgt, hlt]
      refine ⟨W', rfl, trivial, trivial, ?_, ?_⟩
      · rw [kR_eq_card, kR_eq_card]
        congr 1
        ext r
        simp only [mem_redOutliers]
        exact and_congr_right fun hr ↦ hint_iff r (Finset.mem_union_right B hr)
      · rw [kB_eq_card, kB_eq_card]
        congr 1
        ext b
        simp only [mem_blueOutliers_of_isClosed W'.isClosed_region,
          mem_blueOutliers_of_isClosed W.isClosed_region]
        exact and_congr_right fun hb ↦ not_congr (hreg_iff b (Finset.mem_union_left R hb))

/-! ### Section 3: Clamping Any Open Cell Into `openBox box` -/

/-- Every nonempty open cell of `A(L)` intersects `openBox box` when `LinesGP L` and
`box.Valid L`. -/
theorem exists_in_openBox_same_cell {L : List (ℝ × ℝ)} {box : BoundingBox}
    (hgp : LinesGP L) (hbox : box.Valid L) {τ : Fin L.length → Bool} {q : ℝ × ℝ}
    (hq : InCell L τ q) :
    ∃ q' : ℝ × ℝ, openBox box q' ∧ InCell L τ q' := by
  classical
  have hM_pos : 0 < box.M := by linarith [hbox.hM]
  have hY_pos : 0 < box.Y := by linarith [hbox.hY]
  -- Helper: given `x' ∈ (-box.M, box.M)` where every `τ i = true` line lies below every
  -- `τ j = false` line at `x'`, pick `y' ∈ (-box.Y, box.Y)` realizing `τ`.
  have hpick_y : ∀ x' : ℝ, -box.M < x' → x' < box.M →
      (∀ i j : Fin L.length, τ i = true → τ j = false → affEval L[i] x' < affEval L[j] x') →
      ∃ y' : ℝ, -box.Y < y' ∧ y' < box.Y ∧ InCell L τ (x', y') := by
    intro x' hxL hxR hsep
    have hlo_all : ∀ i : Fin L.length, -box.Y < affEval L[i] x' ∧ affEval L[i] x' < box.Y := by
      intro i
      have h := hbox.eval_abs_lt (List.getElem_mem i.2)
        (abs_le.mpr ⟨le_of_lt hxL, le_of_lt hxR⟩)
      exact abs_lt.mp h
    let S_lo : Finset ℝ :=
      insert (-box.Y) ((Finset.univ.filter (fun i : Fin L.length ↦ τ i = true)).image
        (fun i ↦ affEval L[i] x'))
    let S_hi : Finset ℝ :=
      insert box.Y ((Finset.univ.filter (fun j : Fin L.length ↦ τ j = false)).image
        (fun j ↦ affEval L[j] x'))
    have hlo_ne : S_lo.Nonempty := Finset.insert_nonempty _ _
    have hhi_ne : S_hi.Nonempty := Finset.insert_nonempty _ _
    let lo : ℝ := S_lo.max' hlo_ne
    let hi : ℝ := S_hi.min' hhi_ne
    have hlo_lt_hi : lo < hi := by
      dsimp only [lo, hi]
      rw [Finset.max'_lt_iff]
      intro a ha
      rw [Finset.lt_min'_iff]
      intro b hb
      rcases Finset.mem_insert.mp ha with rfl | ha_im <;>
        rcases Finset.mem_insert.mp hb with rfl | hb_im
      · linarith
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb_im
        exact (hlo_all j).1
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha_im
        exact (hlo_all i).2
      · obtain ⟨i, hi_f, rfl⟩ := Finset.mem_image.mp ha_im
        obtain ⟨j, hj_f, rfl⟩ := Finset.mem_image.mp hb_im
        exact hsep i j (Finset.mem_filter.mp hi_f).2 (Finset.mem_filter.mp hj_f).2
    refine ⟨(lo + hi) / 2, ?_, ?_, ?_⟩
    · have : -box.Y ≤ lo := Finset.le_max' S_lo _ (Finset.mem_insert_self _ _)
      linarith
    · have : hi ≤ box.Y := Finset.min'_le S_hi _ (Finset.mem_insert_self _ _)
      linarith
    · intro i
      cases hτ : τ i with
      | true =>
        simp only [↓reduceIte]
        have hmem : affEval L[i] x' ∈ S_lo := Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hτ⟩, rfl⟩)
        have : affEval L[i] x' ≤ lo := Finset.le_max' S_lo _ hmem
        linarith
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmem : affEval L[i] x' ∈ S_hi := Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hτ⟩, rfl⟩)
        have : hi ≤ affEval L[i] x' := Finset.min'_le S_hi _ hmem
        linarith
  -- Choose `x' ∈ (-box.M, box.M)` preserving the relative order of all pairs `(i, j)`.
  by_cases hqL : -box.M < q.1
  · by_cases hqR : q.1 < box.M
    · obtain ⟨y', hyL, hyR, hcell⟩ := hpick_y q.1 hqL hqR fun i j hi hj ↦ by
        have h1 := hq i; have h2 := hq j
        simp only [hi, hj, Bool.false_eq_true, ↓reduceIte] at h1 h2
        linarith
      exact ⟨(q.1, y'), ⟨hqL, hqR, hyL, hyR⟩, hcell⟩
    · -- `box.M ≤ q.1`: pick `x' ∈ (-box.M, box.M)` strictly right of all pairwise intersections.
      let inters : Finset ℝ :=
        insert (-box.M) (((Finset.univ : Finset (Fin L.length × Fin L.length)).filter
          (fun p ↦ p.1 ≠ p.2)).image
            (fun p ↦ (L[p.2].2 - L[p.1].2) / (L[p.1].1 - L[p.2].1)))
      have hmax_lt : inters.max' (Finset.insert_nonempty _ _) < box.M := by
        rw [Finset.max'_lt_iff]
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | hmem
        · linarith
        · obtain ⟨⟨i, j⟩, hfilt, rfl⟩ := Finset.mem_image.mp hmem
          have hne : i ≠ j := (Finset.mem_filter.mp hfilt).2
          exact (abs_lt.mp (hbox.hinter i j hne)).2
      let mX : ℝ := inters.max' (Finset.insert_nonempty _ _)
      let x' : ℝ := (mX + box.M) / 2
      have hmX_ge : -box.M ≤ mX := Finset.le_max' inters _ (Finset.mem_insert_self _ _)
      have hx'L : -box.M < x' := by dsimp only [x']; linarith
      have hx'R : x' < box.M := by dsimp only [x']; linarith
      obtain ⟨y', hyL, hyR, hcell⟩ := hpick_y x' hx'L hx'R fun i j hi hj ↦ by
        have h1 := hq i; have h2 := hq j
        simp only [hi, hj, Bool.false_eq_true, ↓reduceIte] at h1 h2
        have hne : i ≠ j := fun heq ↦ by subst heq; rw [hi] at hj; cases hj
        have hslope_ne : L[i].1 ≠ L[j].1 := hgp.distinctSlopes i j hne
        have hdiff_ne : L[i].1 - L[j].1 ≠ 0 := sub_ne_zero.mpr hslope_ne
        let xij : ℝ := (L[j].2 - L[i].2) / (L[i].1 - L[j].1)
        have hxij_lt : xij < x' := by
          have hmem : xij ∈ inters := Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
          have hle : xij ≤ mX := Finset.le_max' inters _ hmem
          dsimp only [x']; linarith
        have hfact : ∀ x : ℝ, affEval L[j] x - affEval L[i] x = (L[j].1 - L[i].1) * (x - xij) := by
          intro x; simp only [affEval_eq_mul_add, xij]; field_simp [hdiff_ne]; ring
        have hpos_q : 0 < (L[j].1 - L[i].1) * (q.1 - xij) := by
          rw [← hfact q.1]; linarith
        have hqx : 0 < q.1 - xij := by linarith [not_lt.mp hqR]
        have hslope_lt : 0 < L[j].1 - L[i].1 := by nlinarith
        have hpos_x' : 0 < (L[j].1 - L[i].1) * (x' - xij) := mul_pos hslope_lt (by linarith)
        rw [← hfact x'] at hpos_x'
        linarith
      exact ⟨(x', y'), ⟨hx'L, hx'R, hyL, hyR⟩, hcell⟩
  · -- `q.1 ≤ -box.M`: pick `x' ∈ (-box.M, box.M)` strictly left of all pairwise intersections.
    let inters : Finset ℝ :=
      insert box.M (((Finset.univ : Finset (Fin L.length × Fin L.length)).filter
        (fun p ↦ p.1 ≠ p.2)).image
          (fun p ↦ (L[p.2].2 - L[p.1].2) / (L[p.1].1 - L[p.2].1)))
    have hmin_gt : -box.M < inters.min' (Finset.insert_nonempty _ _) := by
      rw [Finset.lt_min'_iff]
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | hmem
      · linarith
      · obtain ⟨⟨i, j⟩, hfilt, rfl⟩ := Finset.mem_image.mp hmem
        have hne : i ≠ j := (Finset.mem_filter.mp hfilt).2
        exact (abs_lt.mp (hbox.hinter i j hne)).1
    let mX : ℝ := inters.min' (Finset.insert_nonempty _ _)
    let x' : ℝ := (-box.M + mX) / 2
    have hmX_le : mX ≤ box.M := Finset.min'_le inters _ (Finset.mem_insert_self _ _)
    have hx'L : -box.M < x' := by dsimp only [x']; linarith
    have hx'R : x' < box.M := by dsimp only [x']; linarith
    obtain ⟨y', hyL, hyR, hcell⟩ := hpick_y x' hx'L hx'R fun i j hi hj ↦ by
      have h1 := hq i; have h2 := hq j
      simp only [hi, hj, Bool.false_eq_true, ↓reduceIte] at h1 h2
      have hne : i ≠ j := fun heq ↦ by subst heq; rw [hi] at hj; cases hj
      have hslope_ne : L[i].1 ≠ L[j].1 := hgp.distinctSlopes i j hne
      have hdiff_ne : L[i].1 - L[j].1 ≠ 0 := sub_ne_zero.mpr hslope_ne
      let xij : ℝ := (L[j].2 - L[i].2) / (L[i].1 - L[j].1)
      have hxij_gt : x' < xij := by
        have hmem : xij ∈ inters := Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
        have hle : mX ≤ xij := Finset.min'_le inters _ hmem
        dsimp only [x']; linarith
      have hfact : ∀ x : ℝ, affEval L[j] x - affEval L[i] x = (L[j].1 - L[i].1) * (x - xij) := by
        intro x; simp only [affEval_eq_mul_add, xij]; field_simp [hdiff_ne]; ring
      have hpos_q : 0 < (L[j].1 - L[i].1) * (q.1 - xij) := by
        rw [← hfact q.1]; linarith
      have hqx : q.1 - xij < 0 := by linarith [not_lt.mp hqL]
      have hslope_neg : L[j].1 - L[i].1 < 0 := by nlinarith
      have hpos_x' : 0 < (L[j].1 - L[i].1) * (x' - xij) :=
        mul_pos_of_neg_of_neg hslope_neg (by linarith)
      rw [← hfact x'] at hpos_x'
      linarith
    exact ⟨(x', y'), ⟨hx'L, hx'R, hyL, hyR⟩, hcell⟩

/-! ### Section 4: General-Position Perturbation Off Lines of `A(L)` -/

/-- Under `LinesGP L`, any point `q` can be perturbed slightly into a nearby point `q'` avoiding
all lines of `L`, preserving the strict sign on every non-incident line and taking any prescribed
strict sign `want i` on every line `L[i]` incident to `q` (at most 2 such lines exist). -/
theorem perturb_point_off_lines {L : List (ℝ × ℝ)} (hgp : LinesGP L) (q : ℝ × ℝ)
    (want : Fin L.length → Bool) :
    ∃ q' : ℝ × ℝ,
      (∀ i : Fin L.length, lineSign L[i] q' ≠ 0) ∧
      (∀ i : Fin L.length,
        if lineSign L[i] q = 0 then
          if want i then 0 < lineSign L[i] q' else lineSign L[i] q' < 0
        else
          (0 < lineSign L[i] q' ↔ 0 < lineSign L[i] q) ∧
          (lineSign L[i] q' < 0 ↔ lineSign L[i] q < 0)) := by
  classical
  -- Step 1: pick a positive radius `ε` so every `q' ∈ Metric.ball q ε` preserves non-zero signs.
  let nonZero : Finset (Fin L.length) := Finset.univ.filter (fun i ↦ lineSign L[i] q ≠ 0)
  let epsSet : Finset ℝ :=
    insert (1 : ℝ) (nonZero.image (fun i ↦ |lineSign L[i] q| / (2 * (|L[i].1| + 2))))
  let ε : ℝ := epsSet.min' (Finset.insert_nonempty _ _)
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · norm_num
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
      have hnz : lineSign L[i] q ≠ 0 := (Finset.mem_filter.mp hi).2
      have hnum : 0 < |lineSign L[i] q| := abs_pos.mpr hnz
      have hden : 0 < 2 * (|L[i].1| + 2) := by linarith [abs_nonneg L[i].1]
      exact div_pos hnum hden
  have hball_pres : ∀ q' ∈ Metric.ball q ε, ∀ i : Fin L.length, lineSign L[i] q ≠ 0 →
      (0 < lineSign L[i] q' ↔ 0 < lineSign L[i] q) ∧
      (lineSign L[i] q' < 0 ↔ lineSign L[i] q < 0) := by
    intro q' hq' i hnz
    have hmem : |lineSign L[i] q| / (2 * (|L[i].1| + 2)) ∈ epsSet := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnz⟩, rfl⟩)
    have hε_le : ε ≤ |lineSign L[i] q| / (2 * (|L[i].1| + 2)) := Finset.min'_le epsSet _ hmem
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq'
    have hdx : |q'.1 - q.1| < ε := by simpa [Real.dist_eq] using hq'.1
    have hdy : |q'.2 - q.2| < ε := by simpa [Real.dist_eq] using hq'.2
    have hdiff_eq : lineSign L[i] q' - lineSign L[i] q =
        (q'.2 - q.2) - L[i].1 * (q'.1 - q.1) := by
      simp only [lineSign_eq_sub, affEval_eq_mul_add]; ring
    have hbound : |lineSign L[i] q' - lineSign L[i] q| < |lineSign L[i] q| := by
      calc |lineSign L[i] q' - lineSign L[i] q|
          = |(q'.2 - q.2) - L[i].1 * (q'.1 - q.1)| := by rw [hdiff_eq]
        _ ≤ |q'.2 - q.2| + |L[i].1 * (q'.1 - q.1)| := abs_sub _ _
        _ = |q'.2 - q.2| + |L[i].1| * |q'.1 - q.1| := by rw [abs_mul]
        _ ≤ ε + |L[i].1| * ε := by
            have h1 : |L[i].1| * |q'.1 - q.1| ≤ |L[i].1| * ε :=
              mul_le_mul_of_nonneg_left (le_of_lt hdx) (abs_nonneg _)
            linarith
        _ = (|L[i].1| + 1) * ε := by ring
        _ ≤ (|L[i].1| + 1) * (|lineSign L[i] q| / (2 * (|L[i].1| + 2))) :=
            mul_le_mul_of_nonneg_left hε_le (by linarith [abs_nonneg L[i].1])
        _ < |lineSign L[i] q| := by
            have hden : 0 < 2 * (|L[i].1| + 2) := by linarith [abs_nonneg L[i].1]
            have hnum : 0 < |lineSign L[i] q| := abs_pos.mpr hnz
            rw [mul_div_assoc', div_lt_iff₀ hden]
            nlinarith [abs_nonneg L[i].1]
    have habs_lt := abs_lt.mp hbound
    rcases lt_or_gt_of_ne hnz with hneg | hpos
    · rw [abs_of_neg hneg] at habs_lt
      have hneg' : lineSign L[i] q' < 0 := by linarith
      exact ⟨iff_of_false (by linarith) (by linarith), iff_of_true hneg' hneg⟩
    · rw [abs_of_pos hpos] at habs_lt
      have hpos' : 0 < lineSign L[i] q' := by linarith
      exact ⟨iff_of_true hpos' hpos, iff_of_false (by linarith) (by linarith)⟩
  -- Step 2: collect all lines incident to `q` (at most 2 by `hgp.noThreeConcurrent`).
  let Z : Finset (Fin L.length) := Finset.univ.filter (fun i ↦ lineSign L[i] q = 0)
  have hZ_card : Z.card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have h2 : 2 < Z.card := hgt
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ :
        ∃ i ∈ Z, ∃ j ∈ Z, ∃ k ∈ Z, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      have hne1 : Z.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne1
      have hne2 : (Z.erase i).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hi]; omega)
      obtain ⟨j, hj⟩ := hne2
      have hne3 : ((Z.erase i).erase j).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi]; omega)
      obtain ⟨k, hk⟩ := hne3
      exact ⟨i, hi, j, Finset.mem_of_mem_erase hj,
        k, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk),
        (Finset.ne_of_mem_erase hj).symm,
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm,
        (Finset.ne_of_mem_erase hk).symm⟩
    have hzi : affEval L[i] q.1 = q.2 := by
      have h := (Finset.mem_filter.mp hi).2; simp only [lineSign_eq_sub] at h; linarith
    have hzj : affEval L[j] q.1 = q.2 := by
      have h := (Finset.mem_filter.mp hj).2; simp only [lineSign_eq_sub] at h; linarith
    have hzk : affEval L[k] q.1 = q.2 := by
      have h := (Finset.mem_filter.mp hk).2; simp only [lineSign_eq_sub] at h; linarith
    exact hgp.noThreeConcurrent i j k hij hik hjk q ⟨hzi, hzj, hzk⟩
  -- Helper packaging the final conclusion from a `q' ∈ Metric.ball q ε` matching `want` on `Z`.
  have hfinish : ∀ q' ∈ Metric.ball q ε,
      (∀ i ∈ Z, if want i then 0 < lineSign L[i] q' else lineSign L[i] q' < 0) →
      ∃ q'' : ℝ × ℝ,
        (∀ i : Fin L.length, lineSign L[i] q'' ≠ 0) ∧
        (∀ i : Fin L.length,
          if lineSign L[i] q = 0 then
            if want i then 0 < lineSign L[i] q'' else lineSign L[i] q'' < 0
          else
            (0 < lineSign L[i] q'' ↔ 0 < lineSign L[i] q) ∧
            (lineSign L[i] q'' < 0 ↔ lineSign L[i] q < 0)) := by
    intro q' hball hZ_ok
    refine ⟨q', fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hz : lineSign L[i] q = 0
      · have hiZ : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩
        have h := hZ_ok i hiZ
        cases hwi : want i <;> simp only [hwi, Bool.false_eq_true, ↓reduceIte] at h <;> linarith
      · have h := hball_pres q' hball i hz
        rcases lt_or_gt_of_ne hz with hneg | hpos
        · exact ne_of_lt (h.2.mpr hneg)
        · exact ne_of_gt (h.1.mpr hpos)
    · by_cases hz : lineSign L[i] q = 0
      · simp only [hz, ↓reduceIte]
        exact hZ_ok i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩)
      · simp only [hz, ↓reduceIte]
        exact hball_pres q' hball i hz
  -- Case split on `Z.card ∈ {0, 1, 2}`.
  by_cases hZ0 : Z.card = 0
  · refine hfinish q (Metric.mem_ball_self hε_pos) fun i hi ↦ ?_
    exact absurd (Finset.card_pos.mpr ⟨i, hi⟩) (by omega)
  · by_cases hZ1 : Z.card = 1
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hZ1
      let s₀ : ℝ := if want i₀ then 1 else -1
      let q' : ℝ × ℝ := (q.1, q.2 + s₀ * (ε / 2))
      have hball : q' ∈ Metric.ball q ε := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        have hs₀ : |s₀| = 1 := by dsimp only [s₀]; split_ifs <;> norm_num
        refine ⟨by simpa [q'] using hε_pos, ?_⟩
        simp only [q', Real.dist_eq, add_sub_cancel_left, abs_mul, hs₀, one_mul,
          abs_of_pos (half_pos hε_pos)]
        linarith
      refine hfinish q' hball fun i hi ↦ ?_
      rw [hi₀, Finset.mem_singleton] at hi; subst hi
      have hiZ : i ∈ Z := by rw [hi₀]; exact Finset.mem_singleton_self i
      have hzi : lineSign L[i] q = 0 := (Finset.mem_filter.mp hiZ).2
      have hval : lineSign L[i] q' = s₀ * (ε / 2) := by
        simp only [q', lineSign_eq_sub, affEval_eq_mul_add] at hzi ⊢; linarith
      rw [hval]; dsimp only [s₀]
      cases hwi : want i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
    · have hZ2 : Z.card = 2 := by omega
      obtain ⟨i₁, i₂, hne, hZ_eq⟩ := Finset.card_eq_two.mp hZ2
      have hi₁Z : i₁ ∈ Z := by rw [hZ_eq]; simp
      have hi₂Z : i₂ ∈ Z := by rw [hZ_eq]; simp
      have hz₁ : lineSign L[i₁] q = 0 := (Finset.mem_filter.mp hi₁Z).2
      have hz₂ : lineSign L[i₂] q = 0 := (Finset.mem_filter.mp hi₂Z).2
      have hslope_ne : L[i₂].1 - L[i₁].1 ≠ 0 :=
        sub_ne_zero.mpr (hgp.distinctSlopes i₁ i₂ hne).symm
      let r₁ : ℝ := if want i₁ then 1 else -1
      let r₂ : ℝ := if want i₂ then 1 else -1
      -- Solve `dy - m₁ * dx = r₁ * δ` and `dy - m₂ * dx = r₂ * δ`.
      let vx : ℝ := (r₁ - r₂) / (L[i₂].1 - L[i₁].1)
      let vy : ℝ := (L[i₂].1 * r₁ - L[i₁].1 * r₂) / (L[i₂].1 - L[i₁].1)
      let M : ℝ := |vx| + |vy| + 1
      have hM : 0 < M := by positivity
      let δ : ℝ := ε / (2 * M)
      have hδ : 0 < δ := by positivity
      let q' : ℝ × ℝ := (q.1 + vx * δ, q.2 + vy * δ)
      have hball : q' ∈ Metric.ball q ε := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        constructor
        · simp only [q', Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
          have h1 : |vx| < 2 * M := by dsimp only [M]; linarith [abs_nonneg vx, abs_nonneg vy]
          dsimp only [δ]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
        · simp only [q', Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
          have h1 : |vy| < 2 * M := by dsimp only [M]; linarith [abs_nonneg vx, abs_nonneg vy]
          dsimp only [δ]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
      refine hfinish q' hball fun i hi ↦ ?_
      rw [hZ_eq, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · have hval : lineSign L[i] q' = r₁ * δ := by
          simp only [lineSign_eq_sub, affEval_eq_mul_add] at hz₁ ⊢
          have hq2 : q.2 = L[i].1 * q.1 + L[i].2 := by linarith
          dsimp only [q', vx, vy]
          rw [hq2]
          field_simp [hslope_ne]
          ring
        rw [hval]; dsimp only [r₁]
        cases hwi : want i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> nlinarith
      · have hval : lineSign L[i] q' = r₂ * δ := by
          simp only [lineSign_eq_sub, affEval_eq_mul_add] at hz₂ ⊢
          have hq2 : q.2 = L[i].1 * q.1 + L[i].2 := by linarith
          dsimp only [q', vx, vy]
          rw [hq2]
          field_simp [hslope_ne]
          ring
        rw [hval]; dsimp only [r₂]
        cases hwi : want i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> nlinarith

/-- Unified perturbation + box-clamping helper: given a per-line boolean `wantOpp k` (`true` to
push `L[k]` to strictly opposite signs when `lineSign q₁ * lineSign q₂ ≤ 0`; `false` to push
`L[k]` to strictly same signs when `0 ≤ lineSign q₁ * lineSign q₂`), produces `q₁', q₂' ∈
openBox box` strictly off all lines of `L`. -/
private theorem perturb_pair_general {L : List (ℝ × ℝ)} {box : BoundingBox}
    (hgp : LinesGP L) (hbox : box.Valid L) (q₁ q₂ : ℝ × ℝ)
    (wantOpp : Fin L.length → Bool) :
    ∃ q₁' q₂' : ℝ × ℝ,
      openBox box q₁' ∧ openBox box q₂' ∧
      (∀ k : Fin L.length, lineSign L[k] q₁' ≠ 0 ∧ lineSign L[k] q₂' ≠ 0) ∧
      (∀ k : Fin L.length, wantOpp k = true →
        lineSign L[k] q₁ * lineSign L[k] q₂ ≤ 0 →
        lineSign L[k] q₁' * lineSign L[k] q₂' < 0) ∧
      (∀ k : Fin L.length, wantOpp k = false →
        0 ≤ lineSign L[k] q₁ * lineSign L[k] q₂ →
        0 < lineSign L[k] q₁' * lineSign L[k] q₂') := by
  classical
  let want₁ : Fin L.length → Bool := fun k ↦
    if wantOpp k then (if lineSign L[k] q₂ < 0 then true else false)
    else (if lineSign L[k] q₂ < 0 then false else true)
  let want₂ : Fin L.length → Bool := fun k ↦
    if wantOpp k then
      (if lineSign L[k] q₁ < 0 then true else if 0 < lineSign L[k] q₁ then false else true)
    else (if lineSign L[k] q₁ < 0 then false else true)
  obtain ⟨p₁, hp₁_nz, hp₁_sign⟩ := perturb_point_off_lines hgp q₁ want₁
  obtain ⟨p₂, hp₂_nz, hp₂_sign⟩ := perturb_point_off_lines hgp q₂ want₂
  let τ₁ : Fin L.length → Bool := fun k ↦ decide (0 < lineSign L[k] p₁)
  let τ₂ : Fin L.length → Bool := fun k ↦ decide (0 < lineSign L[k] p₂)
  have hcell : ∀ (p : ℝ × ℝ), (∀ k : Fin L.length, lineSign L[k] p ≠ 0) →
      InCell L (fun k ↦ decide (0 < lineSign L[k] p)) p := fun p hnz k ↦ by
    by_cases hpos : 0 < lineSign L[k] p
    · simp only [hpos, decide_true, ↓reduceIte]; simp only [lineSign_eq_sub] at hpos; linarith
    · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hneg : lineSign L[k] p < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hnz k)
      simp only [lineSign_eq_sub] at hneg; linarith
  obtain ⟨q₁', hbox₁, hq₁'_cell⟩ := exists_in_openBox_same_cell hgp hbox (hcell p₁ hp₁_nz)
  obtain ⟨q₂', hbox₂, hq₂'_cell⟩ := exists_in_openBox_same_cell hgp hbox (hcell p₂ hp₂_nz)
  have hsame : ∀ (p q' : ℝ × ℝ), (∀ k : Fin L.length, lineSign L[k] p ≠ 0) →
      InCell L (fun k ↦ decide (0 < lineSign L[k] p)) q' →
      ∀ k : Fin L.length,
        (0 < lineSign L[k] q' ↔ 0 < lineSign L[k] p) ∧
        (lineSign L[k] q' < 0 ↔ lineSign L[k] p < 0) := fun p q' hnz hcq k ↦ by
    have h := hcq k
    by_cases hp : 0 < lineSign L[k] p
    · simp only [hp, decide_true, ↓reduceIte] at h
      have hq : 0 < lineSign L[k] q' := by simp only [lineSign_eq_sub]; linarith
      exact ⟨iff_of_true hq hp, iff_of_false (by linarith) (by linarith)⟩
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      have hq : lineSign L[k] q' < 0 := by simp only [lineSign_eq_sub]; linarith
      have hneg : lineSign L[k] p < 0 := lt_of_le_of_ne (not_lt.mp hp) (hnz k)
      exact ⟨iff_of_false (by linarith) hp, iff_of_true hq hneg⟩
  have hs₁ := hsame p₁ q₁' hp₁_nz hq₁'_cell
  have hs₂ := hsame p₂ q₂' hp₂_nz hq₂'_cell
  refine ⟨q₁', q₂', hbox₁, hbox₂, fun k ↦ ?_, fun k hwo hprod ↦ ?_, fun k hwo hprod ↦ ?_⟩
  · constructor
    · rcases lt_or_gt_of_ne (hp₁_nz k) with h | h
      · exact ne_of_lt ((hs₁ k).2.mpr h)
      · exact ne_of_gt ((hs₁ k).1.mpr h)
    · rcases lt_or_gt_of_ne (hp₂_nz k) with h | h
      · exact ne_of_lt ((hs₂ k).2.mpr h)
      · exact ne_of_gt ((hs₂ k).1.mpr h)
  · have h1 := hp₁_sign k; have h2 := hp₂_sign k
    rcases lt_trichotomy (lineSign L[k] q₁) 0 with hq1_neg | hq1_z | hq1_pos
    · have hq2_nn : 0 ≤ lineSign L[k] q₂ := by nlinarith
      simp only [ne_of_lt hq1_neg, ↓reduceIte] at h1
      have hp1 : lineSign L[k] q₁' < 0 := (hs₁ k).2.mpr (h1.2.mpr hq1_neg)
      rcases eq_or_lt_of_le hq2_nn with hq2_z | hq2_pos
      · simp only [hq2_z.symm, ↓reduceIte, want₂, hwo, hq1_neg] at h2
        have hp2 : 0 < lineSign L[k] q₂' := (hs₂ k).1.mpr h2
        nlinarith
      · simp only [ne_of_gt hq2_pos, ↓reduceIte] at h2
        have hp2 : 0 < lineSign L[k] q₂' := (hs₂ k).1.mpr (h2.1.mpr hq2_pos)
        nlinarith
    · simp only [hq1_z, ↓reduceIte, want₁, hwo] at h1
      rcases lt_trichotomy (lineSign L[k] q₂) 0 with hq2_neg | hq2_z | hq2_pos
      · simp only [hq2_neg, ↓reduceIte] at h1
        simp only [ne_of_lt hq2_neg, ↓reduceIte] at h2
        have hp1 : 0 < lineSign L[k] q₁' := (hs₁ k).1.mpr h1
        have hp2 : lineSign L[k] q₂' < 0 := (hs₂ k).2.mpr (h2.2.mpr hq2_neg)
        nlinarith
      · simp only [hq2_z, lt_irrefl, Bool.false_eq_true, ↓reduceIte] at h1
        simp only [hq2_z, ↓reduceIte, want₂, hwo, hq1_z, lt_irrefl] at h2
        have hp1 : lineSign L[k] q₁' < 0 := (hs₁ k).2.mpr h1
        have hp2 : 0 < lineSign L[k] q₂' := (hs₂ k).1.mpr h2
        nlinarith
      · simp only [not_lt.mpr (le_of_lt hq2_pos), Bool.false_eq_true, ↓reduceIte] at h1
        simp only [ne_of_gt hq2_pos, ↓reduceIte] at h2
        have hp1 : lineSign L[k] q₁' < 0 := (hs₁ k).2.mpr h1
        have hp2 : 0 < lineSign L[k] q₂' := (hs₂ k).1.mpr (h2.1.mpr hq2_pos)
        nlinarith
    · have hq2_np : lineSign L[k] q₂ ≤ 0 := by nlinarith
      simp only [ne_of_gt hq1_pos, ↓reduceIte] at h1
      have hp1 : 0 < lineSign L[k] q₁' := (hs₁ k).1.mpr (h1.1.mpr hq1_pos)
      rcases eq_or_lt_of_le hq2_np with hq2_z | hq2_neg
      · simp only [hq2_z, ↓reduceIte, want₂, hwo, not_lt.mpr (le_of_lt hq1_pos), hq1_pos,
          Bool.false_eq_true] at h2
        have hp2 : lineSign L[k] q₂' < 0 := (hs₂ k).2.mpr h2
        nlinarith
      · simp only [ne_of_lt hq2_neg, ↓reduceIte] at h2
        have hp2 : lineSign L[k] q₂' < 0 := (hs₂ k).2.mpr (h2.2.mpr hq2_neg)
        nlinarith
  · have h1 := hp₁_sign k; have h2 := hp₂_sign k
    rcases lt_trichotomy (lineSign L[k] q₁) 0 with hq1_neg | hq1_z | hq1_pos
    · have hq2_np : lineSign L[k] q₂ ≤ 0 := by nlinarith
      simp only [ne_of_lt hq1_neg, ↓reduceIte] at h1
      have hp1 : lineSign L[k] q₁' < 0 := (hs₁ k).2.mpr (h1.2.mpr hq1_neg)
      rcases eq_or_lt_of_le hq2_np with hq2_z | hq2_neg
      · simp only [hq2_z, ↓reduceIte, want₂, hwo, Bool.false_eq_true, hq1_neg] at h2
        have hp2 : lineSign L[k] q₂' < 0 := (hs₂ k).2.mpr h2
        nlinarith
      · simp only [ne_of_lt hq2_neg, ↓reduceIte] at h2
        have hp2 : lineSign L[k] q₂' < 0 := (hs₂ k).2.mpr (h2.2.mpr hq2_neg)
        nlinarith
    · simp only [hq1_z, ↓reduceIte, want₁, hwo, Bool.false_eq_true] at h1
      rcases lt_trichotomy (lineSign L[k] q₂) 0 with hq2_neg | hq2_z | hq2_pos
      · simp only [hq2_neg, Bool.false_eq_true, ↓reduceIte] at h1
        simp only [ne_of_lt hq2_neg, ↓reduceIte] at h2
        have hp1 : lineSign L[k] q₁' < 0 := (hs₁ k).2.mpr h1
        have hp2 : lineSign L[k] q₂' < 0 := (hs₂ k).2.mpr (h2.2.mpr hq2_neg)
        nlinarith
      · simp only [hq2_z, lt_irrefl, ↓reduceIte] at h1
        simp only [hq2_z, ↓reduceIte, want₂, hwo, Bool.false_eq_true, hq1_z, lt_irrefl] at h2
        have hp1 : 0 < lineSign L[k] q₁' := (hs₁ k).1.mpr h1
        have hp2 : 0 < lineSign L[k] q₂' := (hs₂ k).1.mpr h2
        nlinarith
      · simp only [not_lt.mpr (le_of_lt hq2_pos), ↓reduceIte] at h1
        simp only [ne_of_gt hq2_pos, ↓reduceIte] at h2
        have hp1 : 0 < lineSign L[k] q₁' := (hs₁ k).1.mpr h1
        have hp2 : 0 < lineSign L[k] q₂' := (hs₂ k).1.mpr (h2.1.mpr hq2_pos)
        nlinarith
    · have hq2_nn : 0 ≤ lineSign L[k] q₂ := by nlinarith
      simp only [ne_of_gt hq1_pos, ↓reduceIte] at h1
      have hp1 : 0 < lineSign L[k] q₁' := (hs₁ k).1.mpr (h1.1.mpr hq1_pos)
      rcases eq_or_lt_of_le hq2_nn with hq2_z | hq2_pos
      · simp only [hq2_z.symm, ↓reduceIte, want₂, hwo, Bool.false_eq_true,
          not_lt.mpr (le_of_lt hq1_pos)] at h2
        have hp2 : 0 < lineSign L[k] q₂' := (hs₂ k).1.mpr h2
        nlinarith
      · simp only [ne_of_gt hq2_pos, ↓reduceIte] at h2
        have hp2 : 0 < lineSign L[k] q₂' := (hs₂ k).1.mpr (h2.1.mpr hq2_pos)
        nlinarith

/-- Section 7.1 perturbation + box clamping: given `q₁, q₂` crossing/touching every line of `L₁`,
there exist `q₁', q₂' ∈ openBox box` strictly off `L₁ ++ L₂` that strictly cross every line of
`L₁` and strictly cross only a subset of the lines of `L₂` strictly crossed by `q₁ -- q₂`. -/
theorem perturb_pair_for_red_outliers {L₁ L₂ : List (ℝ × ℝ)} {box : BoundingBox}
    (hgp : LinesGP (L₁ ++ L₂)) (hbox : box.Valid (L₁ ++ L₂)) {q₁ q₂ : ℝ × ℝ}
    (hL₁ : ∀ i : Fin L₁.length, lineSign L₁[i] q₁ * lineSign L₁[i] q₂ ≤ 0) :
    ∃ q₁' q₂' : ℝ × ℝ,
      openBox box q₁' ∧ openBox box q₂' ∧
      (∀ i : Fin L₁.length, lineSign L₁[i] q₁' * lineSign L₁[i] q₂' < 0) ∧
      (∀ j : Fin L₂.length, lineSign L₂[j] q₁' ≠ 0 ∧ lineSign L₂[j] q₂' ≠ 0 ∧
        (lineSign L₂[j] q₁' * lineSign L₂[j] q₂' < 0 →
          lineSign L₂[j] q₁ * lineSign L₂[j] q₂ < 0)) := by
  obtain ⟨q₁', q₂', hb₁, hb₂, hnz, hopp, hsame⟩ :=
    perturb_pair_general hgp hbox q₁ q₂ (fun k ↦ decide (k.1 < L₁.length))
  refine ⟨q₁', q₂', hb₁, hb₂, fun i ↦ ?_, fun j ↦ ?_⟩
  · let k : Fin (L₁ ++ L₂).length := ⟨i.1, by simp; omega⟩
    have hLk : (L₁ ++ L₂)[k] = L₁[i] := by
      simp only [Fin.getElem_fin, k, List.getElem_append_left i.2]
    have h := hopp k (by simp [k, i.2]) (by rw [hLk]; exact hL₁ i)
    rwa [hLk] at h
  · let k : Fin (L₁ ++ L₂).length := ⟨L₁.length + j.1, by simp⟩
    have hLk : (L₁ ++ L₂)[k] = L₂[j] := by
      simp only [Fin.getElem_fin, k, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
    have hnz_k := hnz k; rw [hLk] at hnz_k
    refine ⟨hnz_k.1, hnz_k.2, fun hcr ↦ ?_⟩
    by_contra hge; push Not at hge
    have h := hsame k (by simp [k]) (by rw [hLk]; exact hge)
    rw [hLk] at h; linarith

/-- Section 7.2 perturbation + box clamping: given `q₁, q₂` with no strict `L₁` crossings, there
exist `q₁', q₂' ∈ openBox box` strictly off `L₁ ++ L₂` lying in the SAME open cell of `A(L₁)` and
strictly crossing every line of `L₂` crossed or touched by `q₁ -- q₂`. -/
theorem perturb_pair_for_blue_outliers {L₁ L₂ : List (ℝ × ℝ)} {box : BoundingBox}
    (hgp : LinesGP (L₁ ++ L₂)) (hbox : box.Valid (L₁ ++ L₂)) {q₁ q₂ : ℝ × ℝ}
    (hL₁ : ∀ i : Fin L₁.length, 0 ≤ lineSign L₁[i] q₁ * lineSign L₁[i] q₂) :
    ∃ q₁' q₂' : ℝ × ℝ,
      openBox box q₁' ∧ openBox box q₂' ∧
      (∀ i : Fin L₁.length, 0 < lineSign L₁[i] q₁' * lineSign L₁[i] q₂') ∧
      (∀ j : Fin L₂.length, lineSign L₂[j] q₁' ≠ 0 ∧ lineSign L₂[j] q₂' ≠ 0 ∧
        (lineSign L₂[j] q₁ * lineSign L₂[j] q₂ ≤ 0 →
          lineSign L₂[j] q₁' * lineSign L₂[j] q₂' < 0)) := by
  obtain ⟨q₁', q₂', hb₁, hb₂, hnz, hopp, hsame⟩ :=
    perturb_pair_general hgp hbox q₁ q₂ (fun k ↦ decide (L₁.length ≤ k.1))
  refine ⟨q₁', q₂', hb₁, hb₂, fun i ↦ ?_, fun j ↦ ?_⟩
  · let k : Fin (L₁ ++ L₂).length := ⟨i.1, by simp; omega⟩
    have hLk : (L₁ ++ L₂)[k] = L₁[i] := by
      simp only [Fin.getElem_fin, k, List.getElem_append_left i.2]
    have h := hsame k (by simp [k]) (by rw [hLk]; exact hL₁ i)
    rwa [hLk] at h
  · let k : Fin (L₁ ++ L₂).length := ⟨L₁.length + j.1, by simp⟩
    have hLk : (L₁ ++ L₂)[k] = L₂[j] := by
      simp only [Fin.getElem_fin, k, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
    have hnz_k := hnz k; rw [hLk] at hnz_k
    refine ⟨hnz_k.1, hnz_k.2, fun hle ↦ ?_⟩
    have h := hopp k (by simp [k]) (by rw [hLk]; exact hle)
    rwa [hLk] at h

/-! ### Section 5: Convex-Face Boundary Ray-Hit Theorem -/

/-- Strict version of `orient2D_nonneg_of_edgeGeom` for points in `openBox box ∧ InCell L σ`. -/
theorem orient2D_pos_of_edgeGeom {L : List (ℝ × ℝ)} {box : BoundingBox}
    {σ : Fin L.length → Bool} {he : ArrHalfEdge}
    (hg : EdgeGeom L box σ he) {p : ℝ × ℝ}
    (hpBox : openBox box p) (hpCell : InCell L σ p) :
    0 < orient2D he.pStart he.pEnd p := by
  simp only [orient2D_eq_det]
  have hd := hg.dir
  cases htag : he.tag with
  | wall w =>
    cases w with
    | bot =>
      rw [edgeDirOK_of_wall_bot htag] at hd; rcases hd with ⟨hlt, hs, he'⟩
      rw [hs, he']; nlinarith [hpBox.2.2.1]
    | right =>
      rw [edgeDirOK_of_wall_right htag] at hd; rcases hd with ⟨hs, he', hlt⟩
      rw [hs, he']; nlinarith [hpBox.2.1]
    | top =>
      rw [edgeDirOK_of_wall_top htag] at hd; rcases hd with ⟨hlt, hs, he'⟩
      rw [hs, he']; nlinarith [hpBox.2.2.2]
    | left =>
      rw [edgeDirOK_of_wall_left htag] at hd; rcases hd with ⟨hs, he', hlt⟩
      rw [hs, he']; nlinarith [hpBox.1]
  | line i =>
    rw [edgeDirOK_of_line htag] at hd
    obtain ⟨hi, hs, he', hdir⟩ := hd
    have hpi := hpCell ⟨i, hi⟩
    have hfactor : (he.pEnd.1 - he.pStart.1) * (p.2 - he.pStart.2) -
        (he.pEnd.2 - he.pStart.2) * (p.1 - he.pStart.1) =
        (he.pEnd.1 - he.pStart.1) * (p.2 - affEval L[i] p.1) := by
      rw [← hs, ← he']; simp only [affEval_eq_mul_add]; ring
    rw [hfactor]
    cases hσ : σ ⟨i, hi⟩ <;>
      simp only [hσ, Bool.false_eq_true, ↓reduceIte, Fin.getElem_fin] at hdir hpi
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hdir) (sub_neg.mpr hpi)
    · exact mul_pos (sub_pos.mpr hdir) (sub_pos.mpr hpi)

/-- Helper: telescoping sum of a difference `f((k+1) % n) - f(k)` around a cyclic list is `0`. -/
private lemma sum_cyclic_diff {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) :
    ((List.range n).map (fun k ↦ f ((k + 1) % n) - f k)).sum = 0 := by
  have hrec : ∀ m (hm : m ≤ n),
      ((List.range m).map (fun k ↦ f (k + 1) - f k)).sum = f m - f 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
      simp
  have hr : List.range n = List.range (n - 1) ++ [n - 1] := by
    have hsn : (n - 1).succ = n := by omega
    rw [← List.range_succ, hsn]
  rw [hr, List.map_append, List.sum_append]
  have hpre : ((List.range (n - 1)).map (fun k ↦ f ((k + 1) % n) - f k)) =
      ((List.range (n - 1)).map (fun k ↦ f (k + 1) - f k)) := by
    apply List.map_congr_left
    intro k hk
    have hklt : k < n - 1 := List.mem_range.mp hk
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [hpre, hrec (n - 1) (by omega)]
  have hlast : (n - 1 + 1) % n = 0 := by rw [Nat.sub_add_cancel hn, Nat.mod_self]
  simp [hlast]

/-- Helper: for any closed cycle `es`, `∑_{e ∈ es} ((e.pEnd.1 - e.pStart.1) * d.2 - (e.pEnd.2 -
e.pStart.2) * d.1) = 0`. -/
private lemma sum_cyclic_cross {arr : Arrangement} {es : List ℕ}
    (hne : es ≠ []) (hcyc : CyclicEdges arr es) (d : ℝ × ℝ) :
    (es.map (fun e ↦ ((getEdge arr e).pEnd.1 - (getEdge arr e).pStart.1) * d.2 -
      ((getEdge arr e).pEnd.2 - (getEdge arr e).pStart.2) * d.1)).sum = 0 := by
  have hpos : 0 < es.length := List.length_pos_of_ne_nil hne
  let g : ℕ → ℝ := fun k ↦
    let p := (getEdge arr (es.getD k 0)).pStart
    p.1 * d.2 - p.2 * d.1
  have hmap : es.map (fun e ↦ ((getEdge arr e).pEnd.1 - (getEdge arr e).pStart.1) * d.2 -
        ((getEdge arr e).pEnd.2 - (getEdge arr e).pStart.2) * d.1) =
      (List.range es.length).map (fun k ↦ g ((k + 1) % es.length) - g k) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      have hk : k < es.length := by simpa using hk1
      have hmod : (k + 1) % es.length < es.length := Nat.mod_lt _ hpos
      simp only [List.getElem_map, List.getElem_range]
      dsimp only [g]
      have hd1 : es.getD k 0 = es[k]'hk := by simp [List.getD_eq_getElem?_getD, hk]
      have hd2 : es.getD ((k + 1) % es.length) 0 = es[(k + 1) % es.length]'hmod := by
        simp [List.getD_eq_getElem?_getD, hmod]
      rw [hd1, hd2, ← hcyc k hk]
      ring
  rw [hmap]
  exact sum_cyclic_diff hpos g

/-- Helper: `EdgeDirOK` guarantees `he.pEnd ≠ he.pStart`. -/
private lemma edgeDirOK_pEnd_ne_pStart {L : List (ℝ × ℝ)} {box : BoundingBox}
    {σ : Fin L.length → Bool} {he : ArrHalfEdge} (hd : EdgeDirOK L box σ he) :
    he.pEnd ≠ he.pStart := by
  intro heq
  cases ht : he.tag with
  | wall w =>
    cases w with
    | bot => rw [edgeDirOK_of_wall_bot ht] at hd; have := hd.1; rw [heq] at this; linarith
    | right => rw [edgeDirOK_of_wall_right ht] at hd; have := hd.2.2; rw [heq] at this; linarith
    | top => rw [edgeDirOK_of_wall_top ht] at hd; have := hd.1; rw [heq] at this; linarith
    | left => rw [edgeDirOK_of_wall_left ht] at hd; have := hd.2.2; rw [heq] at this; linarith
  | line i =>
    rw [edgeDirOK_of_line ht] at hd
    obtain ⟨hi, _, _, hdir⟩ := hd
    cases hσ : σ ⟨i, hi⟩ <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hdir <;>
      (rw [heq] at hdir; linarith)

/-- An interior point `m` of `he₂` cannot lie on the carrier line of a distinct-tag edge `he₁`
(`orient2D he₁.pStart he₁.pEnd m ≠ 0`). -/
theorem orient2D_mid_ne_zero {L : List (ℝ × ℝ)} {box : BoundingBox}
    {σ : Fin L.length → Bool} {he₁ he₂ : ArrHalfEdge}
    (hg₁ : EdgeGeom L box σ he₁) (hg₂ : EdgeGeom L box σ he₂)
    (htag_ne : he₁.tag ≠ he₂.tag) (hM : 1 ≤ box.M) (hY : 1 ≤ box.Y)
    {m : ℝ × ℝ} (hm_open : onOpenSeg he₂.pStart he₂.pEnd m) :
    orient2D he₁.pStart he₁.pEnd m ≠ 0 := by
  intro hm_orient
  have hstrict := hg₂.interior_strict m hm_open
  have hd₁ := hg₁.dir
  cases ht₁ : he₁.tag with
  | wall w₁ =>
    have hm_wall : match w₁ with
        | .bot => m.2 = -box.Y | .right => m.1 = box.M
        | .top => m.2 = box.Y | .left => m.1 = -box.M := by
      cases w₁ with
      | bot =>
        rw [edgeDirOK_of_wall_bot ht₁] at hd₁; rcases hd₁ with ⟨hlt, hs, he⟩
        simp only [orient2D_eq_det] at hm_orient; rw [hs, he] at hm_orient; nlinarith
      | right =>
        rw [edgeDirOK_of_wall_right ht₁] at hd₁; rcases hd₁ with ⟨hs, he, hlt⟩
        simp only [orient2D_eq_det] at hm_orient; rw [hs, he] at hm_orient; nlinarith
      | top =>
        rw [edgeDirOK_of_wall_top ht₁] at hd₁; rcases hd₁ with ⟨hlt, hs, he⟩
        simp only [orient2D_eq_det] at hm_orient; rw [hs, he] at hm_orient; nlinarith
      | left =>
        rw [edgeDirOK_of_wall_left ht₁] at hd₁; rcases hd₁ with ⟨hs, he, hlt⟩
        simp only [orient2D_eq_det] at hm_orient; rw [hs, he] at hm_orient; nlinarith
    cases ht₂ : he₂.tag with
    | line j =>
      rw [ht₂] at hstrict; obtain ⟨_, hopen, _⟩ := hstrict
      cases w₁ <;> dsimp only at hm_wall <;> linarith [hopen.1, hopen.2.1, hopen.2.2.1, hopen.2.2.2]
    | wall w₂ =>
      rw [ht₂] at hstrict
      have hw_ne : w₁ ≠ w₂ := fun h ↦ htag_ne (by rw [ht₁, ht₂, h])
      have hw₂ := hstrict.1
      cases w₁ <;> cases w₂ <;> first
        | exact hw_ne rfl
        | (dsimp only at hm_wall; simp only [onOpenWall_bot, onOpenWall_right, onOpenWall_top,
            onOpenWall_left] at hw₂; linarith)
  | line i =>
    rw [edgeDirOK_of_line ht₁] at hd₁
    obtain ⟨hi, hs, he, hdir⟩ := hd₁
    have hfactor : orient2D he₁.pStart he₁.pEnd m =
        (he₁.pEnd.1 - he₁.pStart.1) * (m.2 - affEval L[i] m.1) := by
      simp only [orient2D_eq_det]; rw [← hs, ← he]; simp only [affEval_eq_mul_add]; ring
    have hdx_ne : he₁.pEnd.1 - he₁.pStart.1 ≠ 0 := by
      cases hσ : σ ⟨i, hi⟩ <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hdir <;> linarith
    have hm_on : m.2 = affEval L[i] m.1 := by
      rw [hfactor] at hm_orient
      rcases mul_eq_zero.mp hm_orient with h | h
      · exact absurd h hdx_ne
      · linarith
    cases ht₂ : he₂.tag with
    | wall w₂ =>
      rw [ht₂] at hstrict
      have hcell := hstrict.2 ⟨i, hi⟩
      cases hσ : σ ⟨i, hi⟩ <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte,
        Fin.getElem_fin] at hcell <;> linarith
    | line j =>
      rw [ht₂] at hstrict
      obtain ⟨hj, _, hother⟩ := hstrict
      have hij : (⟨i, hi⟩ : Fin L.length) ≠ ⟨j, hj⟩ := fun h ↦
        htag_ne (by rw [ht₁, ht₂, Fin.mk.inj h])
      have hcell := hother ⟨i, hi⟩ hij
      cases hσ : σ ⟨i, hi⟩ <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte,
        Fin.getElem_fin] at hcell <;> linarith

/-- Helper: two distinct consecutive edges of a face satisfy `0 < orient2D he₁.pStart he₁.pEnd
he₂.pEnd`. -/
private lemma orient2D_edge_end_pos {L : List (ℝ × ℝ)} {box : BoundingBox}
    {σ : Fin L.length → Bool} {he₁ he₂ : ArrHalfEdge}
    (hg₁ : EdgeGeom L box σ he₁) (hg₂ : EdgeGeom L box σ he₂)
    (htag_ne : he₁.tag ≠ he₂.tag) (hmeet : he₁.pEnd = he₂.pStart) (hM : 1 ≤ box.M)
    (hY : 1 ≤ box.Y) :
    0 < orient2D he₁.pStart he₁.pEnd he₂.pEnd := by
  have hge := orient2D_nonneg_of_edgeGeom hg₁ hg₂.end_box hg₂.end_cell
  refine lt_of_le_of_ne hge fun hzero ↦ ?_
  let m : ℝ × ℝ := segLerp he₂.pStart he₂.pEnd (1 / 2)
  have hm_open : onOpenSeg he₂.pStart he₂.pEnd m :=
    ⟨1 / 2, by norm_num, by norm_num, by simp [m, segLerp_eq_mk]⟩
  refine orient2D_mid_ne_zero hg₁ hg₂ htag_ne hM hY hm_open ?_
  have h0 : orient2D he₁.pStart he₁.pEnd he₂.pStart = 0 := by
    rw [← hmeet]; simp only [orient2D_eq_det]; ring
  have hlin : orient2D he₁.pStart he₁.pEnd m =
      (1 / 2 : ℝ) * orient2D he₁.pStart he₁.pEnd he₂.pStart +
      (1 / 2 : ℝ) * orient2D he₁.pStart he₁.pEnd he₂.pEnd := by
    unfold m; simp only [orient2D_eq_det, segLerp_eq_mk]; ring
  rw [hlin, h0, ← hzero]; ring

/-- Symmetric orientation positivity for the successor edge `he₂` relative to `he₁.pStart`. -/
private lemma orient2D_edge_start_pos {L : List (ℝ × ℝ)} {box : BoundingBox}
    {σ : Fin L.length → Bool} {he₁ he₂ : ArrHalfEdge}
    (hg₁ : EdgeGeom L box σ he₁) (hg₂ : EdgeGeom L box σ he₂)
    (htag_ne : he₁.tag ≠ he₂.tag) (hmeet : he₁.pEnd = he₂.pStart) (hM : 1 ≤ box.M)
    (hY : 1 ≤ box.Y) :
    0 < orient2D he₂.pStart he₂.pEnd he₁.pStart := by
  have hge := orient2D_nonneg_of_edgeGeom hg₂ hg₁.start_box hg₁.start_cell
  refine lt_of_le_of_ne hge fun hzero ↦ ?_
  let m : ℝ × ℝ := segLerp he₁.pStart he₁.pEnd (1 / 2)
  have hm_open : onOpenSeg he₁.pStart he₁.pEnd m :=
    ⟨1 / 2, by norm_num, by norm_num, by simp [m, segLerp_eq_mk]⟩
  refine orient2D_mid_ne_zero hg₂ hg₁ htag_ne.symm hM hY hm_open ?_
  have h0 : orient2D he₂.pStart he₂.pEnd he₁.pEnd = 0 := by
    rw [hmeet]; simp only [orient2D_eq_det]; ring
  have hlin : orient2D he₂.pStart he₂.pEnd m =
      (1 / 2 : ℝ) * orient2D he₂.pStart he₂.pEnd he₁.pStart +
      (1 / 2 : ℝ) * orient2D he₂.pStart he₂.pEnd he₁.pEnd := by
    unfold m; simp only [orient2D_eq_det, segLerp_eq_mk]; ring
  rw [hlin, h0, ← hzero]; ring

/-- **Convex-Face Boundary Ray-Hit Theorem**: every ray `q + t • d` (`t > 0`, `d ≠ (0, 0)`)
starting strictly inside face `f` of `arr` hits some half-edge `e ∈ arr.faces[f].edges` at a
point `p* = segLerp e.pStart e.pEnd s` (`0 ≤ s ≤ 1`) inside `closedBox box ∧ InClosedCell`. -/
theorem ray_hit_face_boundary {L : List (ℝ × ℝ)} {box : BoundingBox} {arr : Arrangement}
    {σ : ℕ → (Fin L.length → Bool)} (hinv : ArrInvWith L box arr σ) (hbox : box.Valid L)
    {f : ℕ} (hf : f < arr.faces.size) {q d : ℝ × ℝ}
    (hqBox : openBox box q) (hqCell : InCell L (σ f) q) (hd : d ≠ (0, 0)) :
    ∃ t : ℝ, 0 < t ∧
      let pStar : ℝ × ℝ := (q.1 + t * d.1, q.2 + t * d.2)
      ∃ e ∈ arr.faces[f].edges, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
        pStar = segLerp (getEdge arr e).pStart (getEdge arr e).pEnd s ∧
        closedBox box pStar ∧ InClosedCell L (σ f) pStar := by
  classical
  set es := arr.faces[f].edges
  have hne : es ≠ [] := hinv.face_edges_ne f hf
  have hcyc : CyclicEdges arr es := hinv.face_cyc f hf
  have hgeom : ∀ e ∈ es, EdgeGeom L box (σ f) (getEdge arr e) := by
    intro e he
    have hlt := hinv.face_edges_lt f hf e he
    have hown := hinv.face_edges_owner f hf e he
    rw [getEdge_eq arr hlt] at hown ⊢
    rw [← hown]
    exact hinv.edge_geom e hlt
  have hor_q : ∀ e ∈ es, 0 < orient2D (getEdge arr e).pStart (getEdge arr e).pEnd q :=
    fun e he ↦ orient2D_pos_of_edgeGeom (hgeom e he) hqBox hqCell
  -- Linear rate of change of `orient2D e.pStart e.pEnd (q + t • d)` along ray `d`:
  let rate : ℕ → ℝ := fun e ↦
    ((getEdge arr e).pEnd.1 - (getEdge arr e).pStart.1) * d.2 -
    ((getEdge arr e).pEnd.2 - (getEdge arr e).pStart.2) * d.1
  have hlin : ∀ e (t : ℝ),
      orient2D (getEdge arr e).pStart (getEdge arr e).pEnd (q.1 + t * d.1, q.2 + t * d.2) =
        orient2D (getEdge arr e).pStart (getEdge arr e).pEnd q + t * rate e := by
    intro e t; simp only [orient2D_eq_det]; dsimp only [rate]; ring
  -- Step 1: Some edge `e ∈ es` MUST have `rate e < 0`.
  have hex_neg : ∃ e ∈ es, rate e < 0 := by
    have hsum0 : (es.map rate).sum = 0 := sum_cyclic_cross hne hcyc d
    by_contra hall
    push Not at hall
    have hall0 : ∀ e ∈ es, rate e = 0 := by
      intro e he
      by_contra hne0
      have hpos_e : 0 < rate e := lt_of_le_of_ne (hall e he) (Ne.symm hne0)
      have hsum_pos : 0 < (es.map rate).sum := by
        have hmem_r : rate e ∈ es.map rate := List.mem_map_of_mem he
        have hnonneg : ∀ x ∈ es.map rate, 0 ≤ x := by
          intro x hx; obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx; exact hall e' he'
        -- Sum of nonneg reals with one positive element is positive.
        have : ∀ l : List ℝ, (∀ x ∈ l, 0 ≤ x) → (∃ x ∈ l, 0 < x) → 0 < l.sum := by
          intro l
          induction l with
          | nil => rintro _ ⟨_, h, _⟩; cases h
          | cons a rest ih =>
            rintro hnn ⟨x, hx, hxp⟩
            simp only [List.sum_cons]
            rcases List.mem_cons.mp hx with rfl | hmr
            · have : 0 ≤ rest.sum := List.sum_nonneg (fun y hy ↦ hnn y (List.mem_cons_of_mem _ hy))
              linarith
            · have : 0 < rest.sum := ih (fun y hy ↦ hnn y (List.mem_cons_of_mem _ hy))
                ⟨x, hmr, hxp⟩
              have : 0 ≤ a := hnn a (List.mem_cons_self ..)
              linarith
        exact this (es.map rate) hnonneg ⟨rate e, hmem_r, hpos_e⟩
      linarith
    -- Every edge has `rate e = 0`, contradicting `es.length ≥ 2` and non-collinear consecutive
    -- edges!
    have hpos : 0 < es.length := List.length_pos_of_ne_nil hne
    have hge2 : 2 ≤ es.length := by
      by_contra hlt2
      have h1 : es.length = 1 := by omega
      have hcyc0 := hcyc 0 (by omega)
      simp only [h1, Nat.mod_one] at hcyc0
      exact edgeDirOK_pEnd_ne_pStart (hgeom (es[0]'(by omega)) (List.getElem_mem (by omega))).dir
        hcyc0
    let e0 := es[0]'(by omega)
    let e1 := es[1]'(by omega)
    have hr0 : rate e0 = 0 := hall0 e0 (List.getElem_mem (by omega))
    have hr1 : rate e1 = 0 := hall0 e1 (List.getElem_mem (by omega))
    have hmeet : (getEdge arr e0).pEnd = (getEdge arr e1).pStart := by
      simpa [e0, e1, Nat.mod_eq_of_lt (by omega : 0 + 1 < es.length)] using hcyc 0 (by omega)
    have htag_ne : (getEdge arr e0).tag ≠ (getEdge arr e1).tag := by
      have hnd := hinv.face_tags_nodup f hf
      intro heq
      have hget : (es.map (fun e ↦ (getEdge arr e).tag))[0]'(by simp; omega) =
          (es.map (fun e ↦ (getEdge arr e).tag))[1]'(by simp; omega) := by
        simpa [e0, e1] using heq
      have h01 := (List.Nodup.getElem_inj_iff hnd).mp hget
      omega
    have hpos_or := orient2D_edge_end_pos (hgeom e0 (List.getElem_mem (by omega)))
      (hgeom e1 (List.getElem_mem (by omega))) htag_ne hmeet hbox.hM hbox.hY
    -- Since both `e0` and `e1` are parallel to `d ≠ (0, 0)`, `orient2D e0.pStart e0.pEnd e1.pEnd =
    -- 0`!
    dsimp only [rate] at hr0 hr1
    simp only [orient2D_eq_det] at hpos_or
    rw [hmeet] at hr0 hpos_or
    have hd_or : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hd (Prod.ext hboth.1 hboth.2)
    rcases hd_or with hd1 | hd2
    · have hmul : d.1 * (((getEdge arr e1).pStart.1 - (getEdge arr e0).pStart.1) *
          ((getEdge arr e1).pEnd.2 - (getEdge arr e0).pStart.2) -
          ((getEdge arr e1).pStart.2 - (getEdge arr e0).pStart.2) *
          ((getEdge arr e1).pEnd.1 - (getEdge arr e0).pStart.1)) =
          ((getEdge arr e1).pEnd.1 - (getEdge arr e1).pStart.1) *
            (((getEdge arr e1).pStart.1 - (getEdge arr e0).pStart.1) * d.2 -
             ((getEdge arr e1).pStart.2 - (getEdge arr e0).pStart.2) * d.1) -
          ((getEdge arr e1).pStart.1 - (getEdge arr e0).pStart.1) *
            (((getEdge arr e1).pEnd.1 - (getEdge arr e1).pStart.1) * d.2 -
             ((getEdge arr e1).pEnd.2 - (getEdge arr e1).pStart.2) * d.1) := by ring
      rw [hr0, hr1] at hmul
      have hzero : d.1 * (((getEdge arr e1).pStart.1 - (getEdge arr e0).pStart.1) *
          ((getEdge arr e1).pEnd.2 - (getEdge arr e0).pStart.2) -
          ((getEdge arr e1).pStart.2 - (getEdge arr e0).pStart.2) *
          ((getEdge arr e1).pEnd.1 - (getEdge arr e0).pStart.1)) = 0 := by linarith
      rcases mul_eq_zero.mp hzero with h | h
      · exact hd1 h
      · linarith
    · have hmul : d.2 * (((getEdge arr e1).pStart.1 - (getEdge arr e0).pStart.1) *
          ((getEdge arr e1).pEnd.2 - (getEdge arr e0).pStart.2) -
          ((getEdge arr e1).pStart.2 - (getEdge arr e0).pStart.2) *
          ((getEdge arr e1).pEnd.1 - (getEdge arr e0).pStart.1)) =
          ((getEdge arr e1).pEnd.2 - (getEdge arr e1).pStart.2) *
            (((getEdge arr e1).pStart.1 - (getEdge arr e0).pStart.1) * d.2 -
             ((getEdge arr e1).pStart.2 - (getEdge arr e0).pStart.2) * d.1) -
          ((getEdge arr e1).pStart.2 - (getEdge arr e0).pStart.2) *
            (((getEdge arr e1).pEnd.1 - (getEdge arr e1).pStart.1) * d.2 -
             ((getEdge arr e1).pEnd.2 - (getEdge arr e1).pStart.2) * d.1) := by ring
      rw [hr0, hr1] at hmul
      have hzero : d.2 * (((getEdge arr e1).pStart.1 - (getEdge arr e0).pStart.1) *
          ((getEdge arr e1).pEnd.2 - (getEdge arr e0).pStart.2) -
          ((getEdge arr e1).pStart.2 - (getEdge arr e0).pStart.2) *
          ((getEdge arr e1).pEnd.1 - (getEdge arr e0).pStart.1)) = 0 := by linarith
      rcases mul_eq_zero.mp hzero with h | h
      · exact hd2 h
      · linarith
  -- Step 2: Take the minimum positive hit parameter `t*` across all edges with `rate e < 0`.
  let negSet : Finset ℕ := es.toFinset.filter (fun e ↦ rate e < 0)
  have hneg_ne : negSet.Nonempty := by
    obtain ⟨e, he, hr⟩ := hex_neg
    exact ⟨e, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he, hr⟩⟩
  let hitT : ℕ → ℝ := fun e ↦
    -orient2D (getEdge arr e).pStart (getEdge arr e).pEnd q / rate e
  obtain ⟨eStar, heStar_mem, heStar_min⟩ := Finset.exists_min_image negSet hitT hneg_ne
  have heStar_es : eStar ∈ es := List.mem_toFinset.mp (Finset.mem_filter.mp heStar_mem).1
  have hrStar_neg : rate eStar < 0 := (Finset.mem_filter.mp heStar_mem).2
  let tStar : ℝ := hitT eStar
  have htStar_pos : 0 < tStar := by
    dsimp only [tStar, hitT]
    exact div_pos_of_neg_of_neg (neg_neg_of_pos (hor_q eStar heStar_es)) hrStar_neg
  let pStar : ℝ × ℝ := (q.1 + tStar * d.1, q.2 + tStar * d.2)
  have hpStar_zero : orient2D (getEdge arr eStar).pStart (getEdge arr eStar).pEnd pStar = 0 := by
    rw [hlin eStar tStar]
    dsimp only [tStar, hitT]
    have hne0 : rate eStar ≠ 0 := ne_of_lt hrStar_neg
    field_simp [hne0]; ring
  have hpStar_nonneg : ∀ e ∈ es, 0 ≤
    orient2D (getEdge arr e).pStart (getEdge arr e).pEnd pStar := by
    intro e he
    rw [hlin e tStar]
    by_cases hr : rate e < 0
    · have hmem : e ∈ negSet := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he, hr⟩
      have hle : tStar ≤ hitT e := heStar_min e hmem
      dsimp only [hitT] at hle
      have h1 : tStar * (-rate e) ≤ orient2D (getEdge arr e).pStart (getEdge arr e).pEnd q := by
        have hpos_r : 0 < -rate e := by linarith
        have hdiv : -orient2D (getEdge arr e).pStart (getEdge arr e).pEnd q / rate e =
            orient2D (getEdge arr e).pStart (getEdge arr e).pEnd q / (-rate e) := by
          rw [neg_div, div_neg]
        rw [hdiv] at hle
        exact (le_div_iff₀ hpos_r).mp hle
      linarith
    · push Not at hr
      have h1 : 0 ≤ tStar * rate e := mul_nonneg (le_of_lt htStar_pos) hr
      linarith [hor_q e he]
  -- Step 3: Express `pStar = segLerp eStar.pStart eStar.pEnd s` and show `0 ≤ s ≤ 1` via
  -- predecessor and successor edges in `es`.
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem heStar_es
  have hge2 : 2 ≤ es.length := by
    by_contra hlt2
    have h1 : es.length = 1 := by have := List.length_pos_of_ne_nil hne; omega
    have hcyc0 := hcyc 0 (by omega)
    simp only [h1, Nat.mod_one] at hcyc0
    exact edgeDirOK_pEnd_ne_pStart (hgeom (es[0]'(by omega)) (List.getElem_mem (by omega))).dir
      hcyc0
  have hve_ne : (getEdge arr eStar).pEnd ≠ (getEdge arr eStar).pStart :=
    edgeDirOK_pEnd_ne_pStart (hgeom eStar heStar_es).dir
  obtain ⟨s, hs_eq⟩ : ∃ s : ℝ, pStar =
      segLerp (getEdge arr eStar).pStart (getEdge arr eStar).pEnd s := by
    set a := (getEdge arr eStar).pStart
    set b := (getEdge arr eStar).pEnd
    by_cases hdx : b.1 - a.1 ≠ 0
    · refine ⟨(pStar.1 - a.1) / (b.1 - a.1), ?_⟩
      ext
      · simp only [segLerp_eq_mk]; field_simp [hdx]; ring
      · simp only [segLerp_eq_mk]; simp only [orient2D_eq_det] at hpStar_zero
        field_simp [hdx]; linarith
    · push Not at hdx
      have hdy : b.2 - a.2 ≠ 0 := fun h ↦ hve_ne (Prod.ext (by linarith) (by linarith))
      have hpx : pStar.1 = a.1 := by
        simp only [orient2D_eq_det] at hpStar_zero
        rw [hdx, zero_mul, zero_sub, neg_eq_zero] at hpStar_zero
        rcases mul_eq_zero.mp hpStar_zero with h | h
        · exact absurd h hdy
        · linarith
      refine ⟨(pStar.2 - a.2) / (b.2 - a.2), ?_⟩
      ext
      · simp only [segLerp_eq_mk, hdx, mul_zero, add_zero, hpx]
      · simp only [segLerp_eq_mk]; field_simp [hdy]; ring
  -- Predecessor and successor edges force `0 ≤ s` and `s ≤ 1`.
  let kPrev := (k + es.length - 1) % es.length
  let kNext := (k + 1) % es.length
  have hkPrev_lt : kPrev < es.length := Nat.mod_lt _ (by omega)
  have hkNext_lt : kNext < es.length := Nat.mod_lt _ (by omega)
  have hkPrev_ne : kPrev ≠ k := by
    dsimp only [kPrev]
    by_cases hk0 : k = 0
    · subst hk0; simp [Nat.mod_eq_of_lt (by omega : es.length - 1 < es.length)]; omega
    · have : (k + es.length - 1) % es.length = k - 1 := by
        have h1 : k + es.length - 1 = (k - 1) + es.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this]; omega
  have hkNext_ne : kNext ≠ k := by
    dsimp only [kNext]
    by_cases hkl : k + 1 = es.length
    · rw [hkl, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hmeet_prev : (getEdge arr (es[kPrev]'hkPrev_lt)).pEnd = (getEdge arr eStar).pStart := by
    have h := hcyc kPrev hkPrev_lt
    have hidx : (kPrev + 1) % es.length = k := by
      dsimp only [kPrev]
      by_cases hk0 : k = 0
      · subst hk0
        rw [zero_add, Nat.mod_eq_of_lt (by omega : es.length - 1 < es.length)]
        have : es.length - 1 + 1 = es.length := by omega
        rw [this, Nat.mod_self]
      · have h1 : (k + es.length - 1) % es.length = k - 1 := by
          have h2 : k + es.length - 1 = (k - 1) + es.length := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have : k - 1 + 1 = k := by omega
        rw [this, Nat.mod_eq_of_lt hk]
    simpa only [hidx, hkeq] using h
  have hmeet_next : (getEdge arr eStar).pEnd = (getEdge arr (es[kNext]'hkNext_lt)).pStart := by
    simpa only [hkeq] using hcyc k hk
  have htag_prev : (getEdge arr (es[kPrev]'hkPrev_lt)).tag ≠ (getEdge arr eStar).tag := by
    intro heq
    have hget : (es.map (fun e ↦ (getEdge arr e).tag))[kPrev]'(by simp [hkPrev_lt]) =
        (es.map (fun e ↦ (getEdge arr e).tag))[k]'(by simp [hk]) := by
      simpa [hkeq] using heq
    exact hkPrev_ne ((List.Nodup.getElem_inj_iff (hinv.face_tags_nodup f hf)).mp hget)
  have htag_next : (getEdge arr eStar).tag ≠ (getEdge arr (es[kNext]'hkNext_lt)).tag := by
    intro heq
    have hget : (es.map (fun e ↦ (getEdge arr e).tag))[k]'(by simp [hk]) =
        (es.map (fun e ↦ (getEdge arr e).tag))[kNext]'(by simp [hkNext_lt]) := by
      simpa [hkeq] using heq
    exact hkNext_ne ((List.Nodup.getElem_inj_iff (hinv.face_tags_nodup f hf)).mp hget).symm
  have hs0 : 0 ≤ s := by
    have hpos := orient2D_edge_end_pos (hgeom _ (List.getElem_mem hkPrev_lt))
      (hgeom eStar heStar_es) htag_prev hmeet_prev hbox.hM hbox.hY
    have hnn := hpStar_nonneg _ (List.getElem_mem hkPrev_lt)
    rw [hs_eq] at hnn
    have hscale : orient2D (getEdge arr (es[kPrev]'hkPrev_lt)).pStart
          (getEdge arr (es[kPrev]'hkPrev_lt)).pEnd
          (segLerp (getEdge arr eStar).pStart (getEdge arr eStar).pEnd s) =
        s * orient2D (getEdge arr (es[kPrev]'hkPrev_lt)).pStart
          (getEdge arr (es[kPrev]'hkPrev_lt)).pEnd (getEdge arr eStar).pEnd := by
      simp only [orient2D_eq_det, segLerp_eq_mk]; rw [← hmeet_prev]; ring
    rw [hscale] at hnn
    nlinarith
  have hs1 : s ≤ 1 := by
    have hpos := orient2D_edge_start_pos (hgeom eStar heStar_es)
      (hgeom _ (List.getElem_mem hkNext_lt)) htag_next hmeet_next hbox.hM hbox.hY
    have hnn := hpStar_nonneg _ (List.getElem_mem hkNext_lt)
    rw [hs_eq] at hnn
    have hscale : orient2D (getEdge arr (es[kNext]'hkNext_lt)).pStart
          (getEdge arr (es[kNext]'hkNext_lt)).pEnd
          (segLerp (getEdge arr eStar).pStart (getEdge arr eStar).pEnd s) =
        (1 - s) * orient2D (getEdge arr (es[kNext]'hkNext_lt)).pStart
          (getEdge arr (es[kNext]'hkNext_lt)).pEnd (getEdge arr eStar).pStart := by
      simp only [orient2D_eq_det, segLerp_eq_mk]; rw [← hmeet_next]; ring
    rw [hscale] at hnn
    nlinarith
  have hgStar := hgeom eStar heStar_es
  have hpStar_box : closedBox box pStar := by
    rw [hs_eq]; simp only [segLerp_eq_mk, closedBox_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [hgStar.start_box.1, hgStar.start_box.2.1,
      hgStar.start_box.2.2.1, hgStar.start_box.2.2.2, hgStar.end_box.1, hgStar.end_box.2.1,
      hgStar.end_box.2.2.1, hgStar.end_box.2.2.2]
  have hpStar_cell : InClosedCell L (σ f) pStar := by
    rw [hs_eq]; intro i
    have h1 := hgStar.start_cell i; have h2 := hgStar.end_cell i
    cases hσ : σ f i <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte, segLerp_eq_mk,
      affEval_eq_mul_add]
      at h1 h2 ⊢ <;> nlinarith
  exact ⟨tStar, htStar_pos, eStar, heStar_es, s, hs0, hs1, hs_eq, hpStar_box, hpStar_cell⟩

end Papers.arxiv_2401_02897
