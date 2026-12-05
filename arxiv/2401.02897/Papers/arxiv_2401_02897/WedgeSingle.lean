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

public import Papers.arxiv_2401_02897.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Single-Wedge Red-Blue Line Adjustment (Claim 3.3) and Duality Helpers

This module provides shared red-blue line predicates, hourglass duality characterizations,
vertical-line tilting, and the proof of Claim 3.3 (`main.tex:418-425`) of *Robust Bichromatic
Classification using Two Lines* (`arXiv:2401.02897`).

## Main definitions

- `Line.hasRedAndBlue`: predicate asserting that a line contains at least one blue and one red
  point.
- `dualProd`: signed dual product `(q₁.2 - dualEval p q₁.1) * (q₂.2 - dualEval p q₂.1)`.

## Main results

- `mem_hourglass_iff_dual_same_side`, `mem_interior_hourglass_iff_dual_strict`: hourglass
  duality characterizations.
- `exists_nonVert_doubleWedge_eq`: eliminates vertical lines in double wedges without changing
  classifications on a general-position point set.
- `claim_lines_on_points_single` (Claim 3.3, `main.tex:418-425`): adjusts any single wedge with
  at least one correctly classified point of each color so both bounding lines pass through a
  red and a blue point without increasing the outlier set.
-/

public section

namespace Papers.arxiv_2401_02897

/-! ### Section 1: Red-Blue Lines, Hourglass Duality, and Vertical-Line Tilting -/

/-- A line `ℓ` passes through at least one blue point of `B` and at least one red point of `R`. -/
@[expose]
def Line.hasRedAndBlue (B R : Finset (ℝ × ℝ)) (ℓ : Line) : Prop :=
  (∃ b ∈ B, b ∈ ℓ.locus) ∧ (∃ r ∈ R, r ∈ ℓ.locus)

/-- Dual signed product `(q₁.2 - dualEval p q₁.1) * (q₂.2 - dualEval p q₂.1)`. -/
@[expose]
def dualProd (q₁ q₂ p : ℝ × ℝ) : ℝ :=
  (q₁.2 - dualEval p q₁.1) * (q₂.2 - dualEval p q₂.1)

/-- Product formula for `dualProd`. -/
theorem dualProd_eq_mul (q₁ q₂ p : ℝ × ℝ) :
    dualProd q₁ q₂ p = (q₁.2 - dualEval p q₁.1) * (q₂.2 - dualEval p q₂.1) := rfl

/-- Symmetry of `dualProd` in the two dual endpoints. -/
theorem dualProd_comm (q₁ q₂ p : ℝ × ℝ) : dualProd q₁ q₂ p = dualProd q₂ q₁ p := by
  simp only [dualProd, mul_comm]

/-- Duality for a non-vertical hourglass double wedge: `p` belongs to the hourglass region iff
`q₁` and `q₂` do not lie strictly on opposite sides of `p*`. -/
theorem mem_hourglass_iff_dual_same_side {q₁ q₂ : ℝ × ℝ} (hlt : q₁.1 < q₂.1) (p : ℝ × ℝ) :
    let W : DoubleWedge := ⟨primalLine q₁, primalLine q₂, WithBot.coe_lt_coe.mpr hlt, .hourglass⟩
    p ∈ W.region ↔ 0 ≤ dualProd q₁ q₂ p := by
  intro W
  rw [DoubleWedge.region_of_hourglass rfl]
  simp only [W, northRegion_eq_inter, southRegion_eq_inter, Set.mem_union, Set.mem_inter_iff,
    mem_primal_upperHalf_iff_dual, mem_primal_lowerHalf_iff_dual, dualProd]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> nlinarith
  · intro hprod
    rcases le_total (dualEval p q₁.1) q₁.2 with h1 | h1
    · rcases le_total (dualEval p q₂.1) q₂.2 with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · have hz : (q₁.2 - dualEval p q₁.1) * (q₂.2 - dualEval p q₂.1) = 0 :=
          le_antisymm (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr h2))
            hprod
        rcases mul_eq_zero.mp hz with h | h
        · exact Or.inr ⟨le_of_eq (sub_eq_zero.mp h), h2⟩
        · exact Or.inl ⟨h1, le_of_eq (sub_eq_zero.mp h).symm⟩
    · rcases le_total q₂.2 (dualEval p q₂.1) with h2 | h2
      · exact Or.inr ⟨h1, h2⟩
      · have hz : (q₁.2 - dualEval p q₁.1) * (q₂.2 - dualEval p q₂.1) = 0 :=
          le_antisymm (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (sub_nonneg.mpr h2))
            hprod
        rcases mul_eq_zero.mp hz with h | h
        · exact Or.inl ⟨le_of_eq (sub_eq_zero.mp h).symm, h2⟩
        · exact Or.inr ⟨h1, le_of_eq (sub_eq_zero.mp h)⟩

/-- Strict duality for a non-vertical hourglass double wedge: `p ∈ int(W)` iff `q₁` and `q₂` lie
strictly on the same side of `p*`. -/
theorem mem_interior_hourglass_iff_dual_strict {q₁ q₂ : ℝ × ℝ} (hlt : q₁.1 < q₂.1) (p : ℝ × ℝ) :
    let W : DoubleWedge := ⟨primalLine q₁, primalLine q₂, WithBot.coe_lt_coe.mpr hlt, .hourglass⟩
    p ∈ interior W.region ↔ 0 < dualProd q₁ q₂ p := by
  intro W
  rw [W.interior_region]
  simp only [W, Set.mem_union, Set.mem_inter_iff, mem_primal_openUpperHalf_iff_dual,
    mem_primal_openLowerHalf_iff_dual, dualProd]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> nlinarith
  · intro hprod
    rcases lt_trichotomy (dualEval p q₁.1) q₁.2 with h1 | h1 | h1
    · exact Or.inl ⟨h1, by nlinarith⟩
    · exfalso; rw [h1, sub_self, zero_mul] at hprod; exact lt_irrefl 0 hprod
    · exact Or.inr ⟨h1, by nlinarith⟩

/-- Tilts a vertical line `x = c` into a steep non-vertical line `y = (-M) * x + (M * c + y₀)`
with slope strictly below `a_hi` that preserves the exact sign of `signedVal` on every point of
a general-position set `B ∪ R`. -/
theorem tilt_vert_line {B R : Finset (ℝ × ℝ)} (hgp : GeneralPosition B R)
    (c a_hi : ℝ) :
    ∃ a b : ℝ, a < a_hi ∧
      ∀ p ∈ B ∪ R,
        (0 ≤ (Line.nonVert a b).signedVal p ↔ 0 ≤ (Line.vert c).signedVal p) ∧
        ((Line.nonVert a b).signedVal p ≤ 0 ↔ (Line.vert c).signedVal p ≤ 0) ∧
        (0 < (Line.nonVert a b).signedVal p ↔ 0 < (Line.vert c).signedVal p) ∧
        ((Line.nonVert a b).signedVal p < 0 ↔ (Line.vert c).signedVal p < 0) := by
  let S := B ∪ R
  let y₀ : ℝ :=
    if h : ∃ p ∈ S, p.1 = c then (Classical.choose h).2 else 0
  have hy₀ : ∀ p ∈ S, p.1 = c → p.2 = y₀ := by
    intro p hp hpx
    have hex : ∃ q ∈ S, q.1 = c := ⟨p, hp, hpx⟩
    simp only [y₀, hex, ↓reduceDIte]
    have hq := Classical.choose_spec hex
    by_contra hne
    have hpq : p ≠ Classical.choose hex := fun h ↦ hne (congrArg Prod.snd h)
    exact hgp.distinctX p hp (Classical.choose hex) hq.1 hpq (hpx.trans hq.2.symm)
  let M₀ : ℝ := (S.image (fun p ↦ if p.1 = c then 0 else |p.2 - y₀| / |p.1 - c|)).sup'
    (by
      have hne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) hgp.three_le_card)
      exact hne.image _) id
  let M : ℝ := max (|a_hi| + 1) (M₀ + 1)
  have hM_pos : 0 < M := by
    have : 0 < |a_hi| + 1 := by positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hM_gt : M₀ < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have ha_lt : -M < a_hi := by
    have h1 : |a_hi| + 1 ≤ M := le_max_left _ _
    have h2 : -a_hi ≤ |a_hi| := neg_le_abs a_hi
    linarith
  refine ⟨-M, M * c + y₀, ha_lt, fun p hp ↦ ?_⟩
  have hval : (Line.nonVert (-M) (M * c + y₀)).signedVal p = M * (p.1 - c) + (p.2 - y₀) := by
    simp only [Line.signedVal_nonVert]; ring
  have hv2 : (Line.vert c).signedVal p = p.1 - c := rfl
  rw [hval, hv2]
  by_cases hpx : p.1 = c
  · have hpy := hy₀ p hp hpx
    simp [hpx, hpy]
  · have hne : p.1 - c ≠ 0 := sub_ne_zero.mpr hpx
    have habs : 0 < |p.1 - c| := abs_pos.mpr hne
    have hleM₀ : |p.2 - y₀| / |p.1 - c| ≤ M₀ := by
      have hmem : (if p.1 = c then (0 : ℝ) else |p.2 - y₀| / |p.1 - c|) ∈
          S.image (fun q ↦ if q.1 = c then 0 else |q.2 - y₀| / |q.1 - c|) :=
        Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hle := Finset.le_sup' id hmem
      simpa [hpx] using hle
    have hltM : |p.2 - y₀| < M * |p.1 - c| := by
      have h1 : |p.2 - y₀| / |p.1 - c| < M := lt_of_le_of_lt hleM₀ hM_gt
      exact (div_lt_iff₀ habs).mp h1
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have habs_eq : |p.1 - c| = -(p.1 - c) := abs_of_neg hneg
      rw [habs_eq] at hltM
      have hupper : p.2 - y₀ ≤ |p.2 - y₀| := le_abs_self _
      have hstrict : M * (p.1 - c) + (p.2 - y₀) < 0 := by linarith
      refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith
    · have habs_eq : |p.1 - c| = p.1 - c := abs_of_pos hpos
      rw [habs_eq] at hltM
      have hlower : -(p.2 - y₀) ≤ |p.2 - y₀| := neg_le_abs _
      have hstrict : 0 < M * (p.1 - c) + (p.2 - y₀) := by linarith
      refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith

/-- Every `DoubleWedge` can be replaced by a non-vertical `DoubleWedge` of the same kind with
identical classifications on a general-position input `B, R`. -/
theorem exists_nonVert_doubleWedge_eq {B R : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) (W : DoubleWedge) :
    ∃ q₁ q₂ : ℝ × ℝ, ∃ hlt : q₁.1 < q₂.1,
      let W' : DoubleWedge := ⟨primalLine q₁, primalLine q₂, WithBot.coe_lt_coe.mpr hlt, W.kind⟩
      (∀ b ∈ B, b ∈ W'.region ↔ b ∈ W.region) ∧
      (∀ r ∈ R, r ∈ interior W'.region ↔ r ∈ interior W.region) := by
  cases h1 : W.line1 with
  | nonVert a₁ b₁ =>
    cases h2 : W.line2 with
    | vert c₂ =>
      have hlt := W.slope_lt
      rw [h1, h2] at hlt
      simp at hlt
    | nonVert a₂ b₂ =>
      have hlt : a₁ < a₂ := by
        have h := W.slope_lt
        rw [h1, h2] at h
        exact WithBot.coe_lt_coe.mp h
      refine ⟨dualPoint a₁ b₁, dualPoint a₂ b₂, hlt, ?_, ?_⟩
      · intro b _
        have heq : (⟨primalLine (dualPoint a₁ b₁), primalLine (dualPoint a₂ b₂),
            WithBot.coe_lt_coe.mpr hlt, W.kind⟩ : DoubleWedge) = W := by
          ext <;> simp [h1, h2]
        rw [heq]
      · intro r _
        have heq : (⟨primalLine (dualPoint a₁ b₁), primalLine (dualPoint a₂ b₂),
            WithBot.coe_lt_coe.mpr hlt, W.kind⟩ : DoubleWedge) = W := by
          ext <;> simp [h1, h2]
        rw [heq]
  | vert c₁ =>
    cases h2 : W.line2 with
    | vert c₂ =>
      have hlt := W.slope_lt
      rw [h1, h2] at hlt
      simp at hlt
    | nonVert a₂ b₂ =>
      obtain ⟨a₁, b₁, ha_lt, hsign⟩ := tilt_vert_line hgp c₁ a₂
      refine ⟨dualPoint a₁ b₁, dualPoint a₂ b₂, ha_lt, ?_, ?_⟩
      · intro b hb
        have hs := hsign b (Finset.mem_union_left R hb)
        cases hk : W.kind <;>
          simp only [DoubleWedge.region_of_bowtie, DoubleWedge.region_of_hourglass, hk,
            eastRegion_eq_inter, westRegion_eq_inter,
            northRegion_eq_inter, southRegion_eq_inter,
            primalLine_dualPoint, h1, h2, Set.mem_union, Set.mem_inter_iff,
            Line.mem_upperHalf_iff_signedVal, Line.mem_lowerHalf_iff_signedVal, hs.1, hs.2.1]
      · intro r hr
        have hs := hsign r (Finset.mem_union_right B hr)
        rw [DoubleWedge.interior_region, DoubleWedge.interior_region]
        cases hk : W.kind <;>
          simp only [primalLine_dualPoint, h1, h2, Set.mem_union, Set.mem_inter_iff,
            Line.mem_openUpperHalf_iff_signedVal, Line.mem_openLowerHalf_iff_signedVal,
            hs.2.2.1, hs.2.2.2]

/-! ### Section 2: Normal-Vector Representation and Claim 3.3 -/

private def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2
private def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1
private def perp2 (u : ℝ × ℝ) : ℝ × ℝ := (-u.2, u.1)

private noncomputable def lineOfNormal (n : ℝ × ℝ) (d : ℝ) : Line :=
  if decProp (n.2 = 0) then .vert (d / n.1) else .nonVert (-n.1 / n.2) (d / n.2)

private noncomputable def halfPlaneOfNormal (n : ℝ × ℝ) (d : ℝ) : HalfPlane :=
  if decProp (n.2 = 0) then
    if decProp (0 < n.1) then ⟨.vert (d / n.1), .upper⟩ else ⟨.vert (d / n.1), .lower⟩
  else
    if decProp (0 < n.2) then
      ⟨.nonVert (-n.1 / n.2) (d / n.2), .upper⟩
    else
      ⟨.nonVert (-n.1 / n.2) (d / n.2), .lower⟩

private lemma halfPlaneOfNormal_line (n : ℝ × ℝ) (d : ℝ) :
    (halfPlaneOfNormal n d).line = lineOfNormal n d := by
  unfold halfPlaneOfNormal lineOfNormal
  split_ifs <;> rfl

private lemma mem_halfPlaneOfNormal_iff {n : ℝ × ℝ} (hn : n ≠ 0) (d : ℝ) (p : ℝ × ℝ) :
    p ∈ (halfPlaneOfNormal n d).region ↔ d ≤ dot2 n p := by
  unfold halfPlaneOfNormal dot2
  by_cases h2 : n.2 = 0
  · have h1 : n.1 ≠ 0 := by intro h; apply hn; ext <;> assumption
    by_cases h1p : 0 < n.1
    · simp only [h2, h1p, decProp_eq_true, ↓reduceIte, HalfPlane.region_upper,
        Line.upperHalf_vert, Set.mem_ofPred_eq, zero_mul, add_zero]
      rw [div_le_iff₀ h1p, mul_comm]
    · have h1n : n.1 < 0 := lt_of_le_of_ne (not_lt.mp h1p) h1
      have h1p' : decProp (0 < n.1) = false := (decProp_eq_false _).mpr h1p
      simp only [h2, decProp_eq_true, h1p', Bool.false_eq_true, ↓reduceIte, HalfPlane.region_lower,
        Line.lowerHalf_vert, Set.mem_ofPred_eq, zero_mul, add_zero]
      rw [le_div_iff_of_neg h1n, mul_comm]
  · have h2' : decProp (n.2 = 0) = false := (decProp_eq_false _).mpr h2
    simp only [h2', Bool.false_eq_true, ↓reduceIte]
    by_cases h2p : 0 < n.2
    · simp only [h2p, decProp_eq_true, ↓reduceIte, HalfPlane.region_upper, Line.upperHalf_nonVert,
        Set.mem_ofPred_eq]
      have hne : n.2 ≠ 0 := ne_of_gt h2p
      rw [show -n.1 / n.2 * p.1 + d / n.2 = (d - n.1 * p.1) / n.2 by field_simp [hne]; ring,
        div_le_iff₀ h2p]
      constructor <;> intro h <;> linarith
    · have h2n : n.2 < 0 := lt_of_le_of_ne (not_lt.mp h2p) h2
      have h2p' : decProp (0 < n.2) = false := (decProp_eq_false _).mpr h2p
      simp only [h2p', Bool.false_eq_true, ↓reduceIte, HalfPlane.region_lower,
        Line.lowerHalf_nonVert,
        Set.mem_ofPred_eq]
      have hne : n.2 ≠ 0 := ne_of_lt h2n
      rw [show -n.1 / n.2 * p.1 + d / n.2 = (d - n.1 * p.1) / n.2 by field_simp [hne]; ring,
        le_div_iff_of_neg h2n]
      constructor <;> intro h <;> linarith

private lemma mem_interior_halfPlaneOfNormal_iff {n : ℝ × ℝ} (hn : n ≠ 0) (d : ℝ) (p : ℝ × ℝ) :
    p ∈ interior (halfPlaneOfNormal n d).region ↔ d < dot2 n p := by
  rw [HalfPlane.interior_region]
  unfold halfPlaneOfNormal dot2
  by_cases h2 : n.2 = 0
  · have h1 : n.1 ≠ 0 := by intro h; apply hn; ext <;> assumption
    by_cases h1p : 0 < n.1
    · simp only [h2, h1p, decProp_eq_true, ↓reduceIte, Line.openUpperHalf_vert,
        Set.mem_ofPred_eq, zero_mul, add_zero]
      rw [div_lt_iff₀ h1p, mul_comm]
    · have h1n : n.1 < 0 := lt_of_le_of_ne (not_lt.mp h1p) h1
      have h1p' : decProp (0 < n.1) = false := (decProp_eq_false _).mpr h1p
      simp only [h2, decProp_eq_true, h1p', Bool.false_eq_true, ↓reduceIte,
        Line.openLowerHalf_vert, Set.mem_ofPred_eq, zero_mul, add_zero]
      rw [lt_div_iff_of_neg h1n, mul_comm]
  · have h2' : decProp (n.2 = 0) = false := (decProp_eq_false _).mpr h2
    simp only [h2', Bool.false_eq_true, ↓reduceIte]
    by_cases h2p : 0 < n.2
    · simp only [h2p, decProp_eq_true, ↓reduceIte, Line.openUpperHalf_nonVert, Set.mem_ofPred_eq]
      have hne : n.2 ≠ 0 := ne_of_gt h2p
      rw [show -n.1 / n.2 * p.1 + d / n.2 = (d - n.1 * p.1) / n.2 by field_simp [hne]; ring,
        div_lt_iff₀ h2p]
      constructor <;> intro h <;> linarith
    · have h2n : n.2 < 0 := lt_of_le_of_ne (not_lt.mp h2p) h2
      have h2p' : decProp (0 < n.2) = false := (decProp_eq_false _).mpr h2p
      simp only [h2p', Bool.false_eq_true, ↓reduceIte, Line.openLowerHalf_nonVert,
        Set.mem_ofPred_eq]
      have hne : n.2 ≠ 0 := ne_of_lt h2n
      rw [show -n.1 / n.2 * p.1 + d / n.2 = (d - n.1 * p.1) / n.2 by field_simp [hne]; ring,
        lt_div_iff_of_neg h2n]
      constructor <;> intro h <;> linarith

private lemma mem_lineOfNormal_iff {n : ℝ × ℝ} (hn : n ≠ 0) (d : ℝ) (p : ℝ × ℝ) :
    p ∈ (lineOfNormal n d).locus ↔ dot2 n p = d := by
  unfold lineOfNormal dot2
  by_cases h2 : n.2 = 0
  · have h1 : n.1 ≠ 0 := by intro h; apply hn; ext <;> assumption
    simp only [h2, decProp_eq_true, ↓reduceIte, Line.locus_vert, Set.mem_ofPred_eq, zero_mul,
      add_zero]
    rw [eq_div_iff h1, mul_comm]
  · have h2' : decProp (n.2 = 0) = false := (decProp_eq_false _).mpr h2
    simp only [h2', Bool.false_eq_true, ↓reduceIte, Line.locus_nonVert, Set.mem_ofPred_eq]
    rw [show -n.1 / n.2 * p.1 + d / n.2 = (d - n.1 * p.1) / n.2 by field_simp [h2]; ring,
      eq_div_iff h2]
    constructor <;> intro h <;> linarith

private lemma lineOfNormal_slopeVal_ne_iff {n₁ n₂ : ℝ × ℝ} (h1 : n₁ ≠ 0) (h2 : n₂ ≠ 0)
    (d₁ d₂ : ℝ) :
    (lineOfNormal n₁ d₁).slopeVal ≠ (lineOfNormal n₂ d₂).slopeVal ↔ det2 n₁ n₂ ≠ 0 := by
  unfold lineOfNormal det2
  by_cases ha : n₁.2 = 0 <;> by_cases hb : n₂.2 = 0
  · simp [ha, hb]
  · have h1x : n₁.1 ≠ 0 := by intro h; apply h1; ext <;> assumption
    have hb' : decProp (n₂.2 = 0) = false := (decProp_eq_false _).mpr hb
    simp [ha, hb', mul_ne_zero h1x hb]
  · have h2x : n₂.1 ≠ 0 := by intro h; apply h2; ext <;> assumption
    have ha' : decProp (n₁.2 = 0) = false := (decProp_eq_false _).mpr ha
    simp [ha', hb, mul_ne_zero ha h2x]
  · have ha' : decProp (n₁.2 = 0) = false := (decProp_eq_false _).mpr ha
    have hb' : decProp (n₂.2 = 0) = false := (decProp_eq_false _).mpr hb
    simp only [ha', hb', Bool.false_eq_true, ↓reduceIte, Line.slopeVal_nonVert, ne_eq,
      WithBot.coe_inj]
    constructor <;> intro h heq
    · apply h; field_simp [ha, hb]; linarith
    · apply h
      have h' : (-n₁.1 / n₁.2) * (n₁.2 * n₂.2) = (-n₂.1 / n₂.2) * (n₁.2 * n₂.2) := by rw [heq]
      have hl : (-n₁.1 / n₁.2) * (n₁.2 * n₂.2) = -n₁.1 * n₂.2 := by field_simp [ha]
      have hr : (-n₂.1 / n₂.2) * (n₁.2 * n₂.2) = -n₂.1 * n₁.2 := by field_simp [hb]
      rw [hl, hr] at h'; linarith

private def HalfPlane.normal (H : HalfPlane) : ℝ × ℝ :=
  match H.line, H.side with
  | .nonVert a _, .upper => (-a, 1)
  | .nonVert a _, .lower => (a, -1)
  | .vert _, .upper => (1, 0)
  | .vert _, .lower => (-1, 0)

private def HalfPlane.offset (H : HalfPlane) : ℝ :=
  match H.line, H.side with
  | .nonVert _ b, .upper => b
  | .nonVert _ b, .lower => -b
  | .vert c, .upper => c
  | .vert c, .lower => -c

private lemma HalfPlane.normal_ne_zero (H : HalfPlane) : H.normal ≠ 0 := by
  cases hl : H.line <;> cases hs : H.side <;>
    simp [HalfPlane.normal, hl, hs, Prod.ext_iff]

private lemma HalfPlane.mem_region_iff_dot2 (H : HalfPlane) (p : ℝ × ℝ) :
    p ∈ H.region ↔ H.offset ≤ dot2 H.normal p := by
  cases hl : H.line <;> cases hs : H.side <;>
    simp only [HalfPlane.region_of_upper, HalfPlane.region_of_lower, HalfPlane.normal,
      HalfPlane.offset, hl, hs, Line.upperHalf_nonVert, Line.upperHalf_vert,
      Line.lowerHalf_nonVert, Line.lowerHalf_vert, dot2, Set.mem_ofPred_eq] <;>
    constructor <;> intro h <;> linarith

private lemma HalfPlane.mem_interior_iff_dot2 (H : HalfPlane) (p : ℝ × ℝ) :
    p ∈ interior H.region ↔ H.offset < dot2 H.normal p := by
  rw [H.interior_region]
  cases hl : H.line <;> cases hs : H.side <;>
    simp only [HalfPlane.normal, HalfPlane.offset, hl, hs, Line.openUpperHalf_nonVert,
      Line.openUpperHalf_vert, Line.openLowerHalf_nonVert, Line.openLowerHalf_vert,
      dot2, Set.mem_ofPred_eq] <;>
    constructor <;> intro h <;> linarith

private lemma HalfPlane.det2_ne_zero_iff (H₁ H₂ : HalfPlane) :
    det2 H₁.normal H₂.normal ≠ 0 ↔ H₁.line.slopeVal ≠ H₂.line.slopeVal := by
  cases hl1 : H₁.line <;> cases hs1 : H₁.side <;> cases hl2 : H₂.line <;> cases hs2 : H₂.side <;>
    simp only [HalfPlane.normal, hl1, hs1, hl2, hs2, det2, Line.slopeVal_nonVert, ne_eq,
      WithBot.coe_inj] <;>
    constructor <;> intro h heq <;> apply h <;> first | linarith | cases heq | norm_num

private noncomputable def singleWedgeOfHalfPlanes (H₁ H₂ : HalfPlane)
    (hne : H₁.line.slopeVal ≠ H₂.line.slopeVal) : SingleWedge :=
  if hlt : H₁.line.slopeVal < H₂.line.slopeVal then
    let dir : WedgeDir := match H₁.side, H₂.side with
      | .upper, .upper => .north
      | .upper, .lower => .east
      | .lower, .lower => .south
      | .lower, .upper => .west
    ⟨H₁.line, H₂.line, hlt, dir⟩
  else
    let hgt : H₂.line.slopeVal < H₁.line.slopeVal := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    let dir : WedgeDir := match H₂.side, H₁.side with
      | .upper, .upper => .north
      | .upper, .lower => .east
      | .lower, .lower => .south
      | .lower, .upper => .west
    ⟨H₂.line, H₁.line, hgt, dir⟩

private lemma singleWedgeOfHalfPlanes_region (H₁ H₂ : HalfPlane)
    (hne : H₁.line.slopeVal ≠ H₂.line.slopeVal) :
    (singleWedgeOfHalfPlanes H₁ H₂ hne).region = H₁.region ∩ H₂.region := by
  unfold singleWedgeOfHalfPlanes
  split_ifs with hlt
  · cases hs1 : H₁.side <;> cases hs2 : H₂.side <;>
      simp [SingleWedge.region_north, SingleWedge.region_east, SingleWedge.region_south,
        SingleWedge.region_west, HalfPlane.region_of_upper, HalfPlane.region_of_lower, hs1, hs2,
          northRegion_eq_inter,
        eastRegion_eq_inter,
        southRegion_eq_inter, westRegion_eq_inter]
  · cases hs1 : H₁.side <;> cases hs2 : H₂.side <;>
      simp [SingleWedge.region_north, SingleWedge.region_east, SingleWedge.region_south,
        SingleWedge.region_west, HalfPlane.region_of_upper, HalfPlane.region_of_lower, hs1, hs2,
          northRegion_eq_inter,
        eastRegion_eq_inter,
        southRegion_eq_inter, westRegion_eq_inter, Set.inter_comm]

private lemma singleWedgeOfHalfPlanes_lines (H₁ H₂ : HalfPlane)
    (hne : H₁.line.slopeVal ≠ H₂.line.slopeVal) :
    ((singleWedgeOfHalfPlanes H₁ H₂ hne).line1 = H₁.line ∧
      (singleWedgeOfHalfPlanes H₁ H₂ hne).line2 = H₂.line) ∨
    ((singleWedgeOfHalfPlanes H₁ H₂ hne).line1 = H₂.line ∧
      (singleWedgeOfHalfPlanes H₁ H₂ hne).line2 = H₁.line) := by
  unfold singleWedgeOfHalfPlanes
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private def SingleWedge.hp1 (W : SingleWedge) : HalfPlane :=
  match W.dir with
  | .north => ⟨W.line1, .upper⟩
  | .east => ⟨W.line1, .upper⟩
  | .south => ⟨W.line1, .lower⟩
  | .west => ⟨W.line1, .lower⟩

private def SingleWedge.hp2 (W : SingleWedge) : HalfPlane :=
  match W.dir with
  | .north => ⟨W.line2, .upper⟩
  | .east => ⟨W.line2, .lower⟩
  | .south => ⟨W.line2, .lower⟩
  | .west => ⟨W.line2, .upper⟩

private lemma SingleWedge.region_eq_inter_hp (W : SingleWedge) :
    W.region = W.hp1.region ∩ W.hp2.region := by
  cases hd : W.dir <;>
    simp [SingleWedge.region_of_north, SingleWedge.region_of_east, SingleWedge.region_of_south,
      SingleWedge.region_of_west, SingleWedge.hp1, SingleWedge.hp2, HalfPlane.region_upper,
        HalfPlane.region_lower, hd,
      northRegion_eq_inter, eastRegion_eq_inter, southRegion_eq_inter, westRegion_eq_inter]

private lemma SingleWedge.hp1_line (W : SingleWedge) : W.hp1.line = W.line1 := by
  cases hd : W.dir <;> simp [SingleWedge.hp1, hd]

private lemma SingleWedge.hp2_line (W : SingleWedge) : W.hp2.line = W.line2 := by
  cases hd : W.dir <;> simp [SingleWedge.hp2, hd]

/-- Two-quarter-turn extreme separating normal lemma: given nonempty disjoint `P, Q`,
initial separating normal `n₀ ≠ 0`, and orthogonal direction `v ≠ 0` (`dot2 n₀ v = 0`),
there exists an extreme separating normal `n = s • n₀ + t • v ≠ 0` (`t ≥ 0`) hitting some
pair `(p*, q*) ∈ P × Q`, with an exact characterization of when `t = 0`. -/
private lemma exists_extreme_sep_normal_half {P Q : Finset (ℝ × ℝ)}
    (hP : P.Nonempty) (hQ : Q.Nonempty)
    {n₀ : ℝ × ℝ} (hn₀ : n₀ ≠ 0) (v : ℝ × ℝ) (hv : v ≠ 0) (hperp : dot2 n₀ v = 0)
    (hsep : ∀ p ∈ P, ∀ q ∈ Q, 0 ≤ dot2 n₀ (p - q)) :
    ∃ n : ℝ × ℝ, n ≠ 0 ∧
      (∃ s t : ℝ, 0 ≤ t ∧ n = (s * n₀.1 + t * v.1, s * n₀.2 + t * v.2) ∧
        (t = 0 → 0 < s ∧
          ((∃ p ∈ P, ∃ q ∈ Q, dot2 n₀ (p - q) = 0 ∧ dot2 v (p - q) < 0) ∨
           (∀ p ∈ P, ∀ q ∈ Q, dot2 n₀ (p - q) = 0)))) ∧
      (∀ p ∈ P, ∀ q ∈ Q, 0 ≤ dot2 n (p - q)) ∧
      (∃ p ∈ P, ∃ q ∈ Q, dot2 n (p - q) = 0) := by
  let pairs := P ×ˢ Q
  let negV := pairs.filter (fun pq ↦ decProp (dot2 v (pq.1 - pq.2) < 0))
  by_cases hneg : negV.Nonempty
  · let ratios := negV.image (fun pq ↦ dot2 n₀ (pq.1 - pq.2) / (-dot2 v (pq.1 - pq.2)))
    have hr_ne : ratios.Nonempty := hneg.image _
    let t := ratios.min' hr_ne
    obtain ⟨pq₀, hpq₀_mem, hpq₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ratios hr_ne)
    have hpq₀_filt := Finset.mem_filter.mp hpq₀_mem
    have hp₀ : pq₀.1 ∈ P := (Finset.mem_product.mp hpq₀_filt.1).1
    have hq₀ : pq₀.2 ∈ Q := (Finset.mem_product.mp hpq₀_filt.1).2
    have hv₀_neg : dot2 v (pq₀.1 - pq₀.2) < 0 := (decProp_eq_true _).mp hpq₀_filt.2
    have ht_eq : t = dot2 n₀ (pq₀.1 - pq₀.2) / (-dot2 v (pq₀.1 - pq₀.2)) := hpq₀_eq.symm
    have ht_nonneg : 0 ≤ t := by
      rw [ht_eq]
      exact div_nonneg (hsep _ hp₀ _ hq₀) (by linarith)
    let n : ℝ × ℝ := (1 * n₀.1 + t * v.1, 1 * n₀.2 + t * v.2)
    have hn_ne : n ≠ 0 := by
      intro hz
      have h1 : n₀.1 + t * v.1 = 0 := by simpa [n] using congrArg Prod.fst hz
      have h2 : n₀.2 + t * v.2 = 0 := by simpa [n] using congrArg Prod.snd hz
      unfold dot2 at hperp
      have hsq : n₀.1 ^ 2 + n₀.2 ^ 2 = 0 := by
        have hm1 : n₀.1 * (n₀.1 + t * v.1) = 0 := by rw [h1, mul_zero]
        have hm2 : n₀.2 * (n₀.2 + t * v.2) = 0 := by rw [h2, mul_zero]
        have hm3 : t * (n₀.1 * v.1 + n₀.2 * v.2) = 0 := by rw [hperp, mul_zero]
        linarith
      apply hn₀; ext
      · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg n₀.1, sq_nonneg n₀.2])
      · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg n₀.1, sq_nonneg n₀.2])
    refine ⟨n, hn_ne, ⟨1, t, ht_nonneg, rfl, fun ht0 ↦ ⟨by norm_num, Or.inl ?_⟩⟩, ?_, ?_⟩
    · have hdiv0 : dot2 n₀ (pq₀.1 - pq₀.2) / (-dot2 v (pq₀.1 - pq₀.2)) = 0 := by
        rw [← ht_eq]; exact ht0
      have hnum0 : dot2 n₀ (pq₀.1 - pq₀.2) = 0 :=
        (div_eq_zero_iff.mp hdiv0).resolve_right (by linarith)
      exact ⟨pq₀.1, hp₀, pq₀.2, hq₀, hnum0, hv₀_neg⟩
    · intro p hp q hq
      have hlin : dot2 n (p - q) = dot2 n₀ (p - q) + t * dot2 v (p - q) := by
        simp only [n, dot2, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hlin]
      by_cases hvn : dot2 v (p - q) < 0
      · have hmem : (p, q) ∈ negV := by
          simp only [negV, pairs, Finset.mem_filter, Finset.mem_product, decProp_eq_true]
          exact ⟨⟨hp, hq⟩, hvn⟩
        have htle : t ≤ dot2 n₀ (p - q) / (-dot2 v (p - q)) :=
          Finset.min'_le ratios _ (Finset.mem_image.mpr ⟨(p, q), hmem, rfl⟩)
        have hmul := (le_div_iff₀ (show 0 < -dot2 v (p - q) by linarith)).mp htle
        linarith
      · have hvp : 0 ≤ dot2 v (p - q) := not_lt.mp hvn
        nlinarith [hsep p hp q hq, ht_nonneg]
    · refine ⟨pq₀.1, hp₀, pq₀.2, hq₀, ?_⟩
      have hlin : dot2 n (pq₀.1 - pq₀.2) =
          dot2 n₀ (pq₀.1 - pq₀.2) + t * dot2 v (pq₀.1 - pq₀.2) := by
        simp only [n, dot2, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hlin, ht_eq]
      have hne0 : dot2 v (pq₀.1 - pq₀.2) ≠ 0 := by linarith
      field_simp [hne0]; ring
  · have hv_sep : ∀ p ∈ P, ∀ q ∈ Q, 0 ≤ dot2 v (p - q) := by
      intro p hp q hq
      by_contra hlt
      push Not at hlt
      apply hneg
      exact ⟨(p, q), by
        simp only [negV, pairs, Finset.mem_filter, Finset.mem_product, decProp_eq_true]
        exact ⟨⟨hp, hq⟩, hlt⟩⟩
    let posN := pairs.filter (fun pq ↦ decProp (0 < dot2 n₀ (pq.1 - pq.2)))
    by_cases hpos : posN.Nonempty
    · let ratios := posN.image (fun pq ↦ dot2 v (pq.1 - pq.2) / dot2 n₀ (pq.1 - pq.2))
      have hr_ne : ratios.Nonempty := hpos.image _
      let u := ratios.min' hr_ne
      obtain ⟨pq₀, hpq₀_mem, hpq₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ratios hr_ne)
      have hpq₀_filt := Finset.mem_filter.mp hpq₀_mem
      have hp₀ : pq₀.1 ∈ P := (Finset.mem_product.mp hpq₀_filt.1).1
      have hq₀ : pq₀.2 ∈ Q := (Finset.mem_product.mp hpq₀_filt.1).2
      have hn₀_pos : 0 < dot2 n₀ (pq₀.1 - pq₀.2) := (decProp_eq_true _).mp hpq₀_filt.2
      have hu_eq : u = dot2 v (pq₀.1 - pq₀.2) / dot2 n₀ (pq₀.1 - pq₀.2) := hpq₀_eq.symm
      let n : ℝ × ℝ := ((-u) * n₀.1 + 1 * v.1, (-u) * n₀.2 + 1 * v.2)
      have hn_ne : n ≠ 0 := by
        intro hz
        have h1 : (-u) * n₀.1 + v.1 = 0 := by simpa [n] using congrArg Prod.fst hz
        have h2 : (-u) * n₀.2 + v.2 = 0 := by simpa [n] using congrArg Prod.snd hz
        unfold dot2 at hperp
        have hsq : v.1 ^ 2 + v.2 ^ 2 = 0 := by
          have hm1 : v.1 * ((-u) * n₀.1 + v.1) = 0 := by rw [h1, mul_zero]
          have hm2 : v.2 * ((-u) * n₀.2 + v.2) = 0 := by rw [h2, mul_zero]
          have hm3 : u * (n₀.1 * v.1 + n₀.2 * v.2) = 0 := by rw [hperp, mul_zero]
          linarith
        apply hv; ext
        · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.1, sq_nonneg v.2])
        · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.1, sq_nonneg v.2])
      refine ⟨n, hn_ne, ⟨-u, 1, by norm_num, rfl, fun h ↦ by norm_num at h⟩, ?_, ?_⟩
      · intro p hp q hq
        have hlin : dot2 n (p - q) = dot2 v (p - q) - u * dot2 n₀ (p - q) := by
          simp only [n, dot2, Prod.fst_sub, Prod.snd_sub]; ring
        rw [hlin]
        by_cases hnp : 0 < dot2 n₀ (p - q)
        · have hmem : (p, q) ∈ posN := by
            simp only [posN, pairs, Finset.mem_filter, Finset.mem_product, decProp_eq_true]
            exact ⟨⟨hp, hq⟩, hnp⟩
          have hule : u ≤ dot2 v (p - q) / dot2 n₀ (p - q) :=
            Finset.min'_le ratios _ (Finset.mem_image.mpr ⟨(p, q), hmem, rfl⟩)
          have hmul := (le_div_iff₀ hnp).mp hule
          linarith
        · have hnz : dot2 n₀ (p - q) = 0 := le_antisymm (not_lt.mp hnp) (hsep p hp q hq)
          rw [hnz, mul_zero, sub_zero]
          exact hv_sep p hp q hq
      · refine ⟨pq₀.1, hp₀, pq₀.2, hq₀, ?_⟩
        have hlin : dot2 n (pq₀.1 - pq₀.2) =
            dot2 v (pq₀.1 - pq₀.2) - u * dot2 n₀ (pq₀.1 - pq₀.2) := by
          simp only [n, dot2, Prod.fst_sub, Prod.snd_sub]; ring
        rw [hlin, hu_eq]
        have hne0 : dot2 n₀ (pq₀.1 - pq₀.2) ≠ 0 := ne_of_gt hn₀_pos
        field_simp [hne0]; ring
    · have hall0 : ∀ p ∈ P, ∀ q ∈ Q, dot2 n₀ (p - q) = 0 := by
        intro p hp q hq
        apply le_antisymm _ (hsep p hp q hq)
        by_contra hlt
        push Not at hlt
        apply hpos
        exact ⟨(p, q), by
          simp only [posN, pairs, Finset.mem_filter, Finset.mem_product, decProp_eq_true]
          exact ⟨⟨hp, hq⟩, hlt⟩⟩
      obtain ⟨p₀, hp₀⟩ := hP
      obtain ⟨q₀, hq₀⟩ := hQ
      exact ⟨n₀, hn₀, ⟨1, 0, le_rfl, by simp, fun _ ↦ ⟨by norm_num, Or.inr hall0⟩⟩,
        hsep, ⟨p₀, hp₀, q₀, hq₀, hall0 p₀ hp₀ q₀ hq₀⟩⟩

/-- Replaces one bounding halfplane `H₁` of `H₁ ∩ H₂` (keeping `H₂` fixed) by a halfplane `H₁'`
whose line is non-parallel to `H₂.line`, passes through a blue and a red point, and preserves
all correctly classified blue and red points. -/
private lemma replace_halfplane_single {B R : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) (H₁ H₂ : HalfPlane)
    (hne : H₁.line.slopeVal ≠ H₂.line.slopeVal)
    (hB : ∃ b ∈ B, b ∈ H₁.region ∩ H₂.region)
    (hR : ∃ r ∈ R, r ∉ interior (H₁.region ∩ H₂.region)) :
    ∃ H₁' : HalfPlane,
      H₁'.line.slopeVal ≠ H₂.line.slopeVal ∧
      H₁'.line.hasRedAndBlue B R ∧
      (∀ b ∈ B, b ∈ H₁.region ∩ H₂.region → b ∈ H₁'.region ∩ H₂.region) ∧
      (∀ r ∈ R, r ∉ interior (H₁.region ∩ H₂.region) → r ∉ interior (H₁'.region ∩ H₂.region)) := by
  let B' := B.filter (fun b ↦ decProp (b ∈ H₁.region ∩ H₂.region))
  have hB'_ne : B'.Nonempty := by
    obtain ⟨b, hb, hbm⟩ := hB
    exact ⟨b, by simp [B', hb, hbm]⟩
  let R'' := R.filter (fun r ↦ decProp (r ∉ interior H₁.region ∧ r ∈ interior H₂.region))
  have hdet12 : det2 H₁.normal H₂.normal ≠ 0 := (H₁.det2_ne_zero_iff H₂).mpr hne
  have finish : ∀ (n : ℝ × ℝ) (d : ℝ), n ≠ 0 → det2 n H₂.normal ≠ 0 →
      (∃ b ∈ B, dot2 n b = d) → (∃ r ∈ R, dot2 n r = d) →
      (∀ b ∈ B', d ≤ dot2 n b) → (∀ r ∈ R'', dot2 n r ≤ d) →
      ∃ H₁' : HalfPlane,
        H₁'.line.slopeVal ≠ H₂.line.slopeVal ∧
        H₁'.line.hasRedAndBlue B R ∧
        (∀ b ∈ B, b ∈ H₁.region ∩ H₂.region → b ∈ H₁'.region ∩ H₂.region) ∧
        (∀ r ∈ R, r ∉ interior (H₁.region ∩ H₂.region) →
          r ∉ interior (H₁'.region ∩ H₂.region)) := by
    intro n d hn hdet ⟨bStar, hbStar, hb_eq⟩ ⟨rStar, hrStar, hr_eq⟩ hB_ge hR_le
    refine ⟨halfPlaneOfNormal n d, ?_, ?_, ?_, ?_⟩
    · rw [halfPlaneOfNormal_line]
      have hH2_eq : H₂.line.slopeVal = (lineOfNormal H₂.normal H₂.offset).slopeVal := by
        cases hl : H₂.line <;> cases hs : H₂.side <;>
          simp [HalfPlane.normal, HalfPlane.offset, hl, hs, lineOfNormal]
      rw [hH2_eq]
      exact (lineOfNormal_slopeVal_ne_iff hn H₂.normal_ne_zero d H₂.offset).mpr hdet
    · rw [halfPlaneOfNormal_line]
      exact ⟨⟨bStar, hbStar, (mem_lineOfNormal_iff hn d bStar).mpr hb_eq⟩,
             ⟨rStar, hrStar, (mem_lineOfNormal_iff hn d rStar).mpr hr_eq⟩⟩
    · intro b hb hbm
      have hb' : b ∈ B' := by simp [B', hb, hbm]
      exact ⟨(mem_halfPlaneOfNormal_iff hn d b).mpr (hB_ge b hb'), hbm.2⟩
    · intro r hr hrm hmem'
      rw [interior_inter] at hrm hmem'
      have hr'' : r ∈ R'' := by
        simp only [R'', Finset.mem_filter, decProp_eq_true]
        refine ⟨hr, fun h1 ↦ hrm ⟨h1, hmem'.2⟩, hmem'.2⟩
      have hlt := (mem_interior_halfPlaneOfNormal_iff hn d r).mp hmem'.1
      linarith [hR_le r hr'']
  have third_point_fallback : ∀ b₀ ∈ B, ∀ r₀ ∈ R,
      (∀ b ∈ B', b = b₀) → (∀ r ∈ R'', r = r₀) →
      ∃ H₁' : HalfPlane,
        H₁'.line.slopeVal ≠ H₂.line.slopeVal ∧
        H₁'.line.hasRedAndBlue B R ∧
        (∀ b ∈ B, b ∈ H₁.region ∩ H₂.region → b ∈ H₁'.region ∩ H₂.region) ∧
        (∀ r ∈ R, r ∉ interior (H₁.region ∩ H₂.region) →
          r ∉ interior (H₁'.region ∩ H₂.region)) := by
    intro b₀ hb₀ r₀ hr₀ hB_only hR_only
    have hbr_ne : b₀ ≠ r₀ := fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb₀ (h ▸ hr₀)
    let n₀ : ℝ × ℝ := (-(r₀.2 - b₀.2), r₀.1 - b₀.1)
    have hn₀ : n₀ ≠ 0 := by
      intro hz; apply hbr_ne; ext
      · have := congrArg Prod.snd hz; simp [n₀] at this; linarith
      · have := congrArg Prod.fst hz; simp [n₀] at this; linarith
    by_cases hpar : det2 n₀ H₂.normal ≠ 0
    · apply finish n₀ (dot2 n₀ b₀) hn₀ hpar ⟨b₀, hb₀, rfl⟩
      · refine ⟨r₀, hr₀, ?_⟩; simp only [n₀, dot2]; ring
      · intro b hb; rw [hB_only b hb]
      · intro r hr; rw [hR_only r hr]; simp only [n₀, dot2]; linarith
    · push Not at hpar
      have hcard : 2 < (B ∪ R).card := by have := hgp.three_le_card; omega
      have hsub : ({b₀, r₀} : Finset (ℝ × ℝ)).card ≤ 2 := Finset.card_le_two
      have hex : ∃ q ∈ B ∪ R, q ∉ ({b₀, r₀} : Finset (ℝ × ℝ)) := by
        by_contra hall; push Not at hall
        have hle := Finset.card_le_card (show B ∪ R ⊆ {b₀, r₀} from hall)
        omega
      obtain ⟨q, hq_mem, hq_not⟩ := hex
      have hqb : q ≠ b₀ := fun h ↦ hq_not (by simp [h])
      have hqr : q ≠ r₀ := fun h ↦ hq_not (by simp [h])
      have horient : orient2D b₀ r₀ q ≠ 0 := by
        intro h0
        exact hgp.noThreeCollinear b₀ (Finset.mem_union_left R hb₀)
          r₀ (Finset.mem_union_right B hr₀) q hq_mem hbr_ne hqb.symm hqr.symm
          ((collinear_iff_orient2D_eq_zero b₀ r₀ q).mpr h0)
      have det_ne_of_det_n0 : ∀ raw : ℝ × ℝ, det2 raw n₀ ≠ 0 → det2 raw H₂.normal ≠ 0 := by
        intro raw hne0 hd0
        apply hne0
        have hH2 := H₂.normal_ne_zero
        unfold det2 at hpar hd0 ⊢
        by_cases h2x : H₂.normal.1 = 0
        · have h2y : H₂.normal.2 ≠ 0 := fun h ↦ hH2 (by ext <;> assumption)
          rw [h2x, mul_zero, sub_zero] at hpar hd0
          have h1 : n₀.1 = 0 := (mul_eq_zero.mp hpar).resolve_right h2y
          have h2 : raw.1 = 0 := (mul_eq_zero.mp hd0).resolve_right h2y
          rw [h1, h2]; ring
        · have h1 : n₀.2 * H₂.normal.1 = n₀.1 * H₂.normal.2 := by linarith
          have h2 : raw.2 * H₂.normal.1 = raw.1 * H₂.normal.2 := by linarith
          have hmul : (raw.1 * n₀.2 - raw.2 * n₀.1) * H₂.normal.1 = 0 := by
            calc (raw.1 * n₀.2 - raw.2 * n₀.1) * H₂.normal.1
                = raw.1 * (n₀.2 * H₂.normal.1) - (raw.2 * H₂.normal.1) * n₀.1 := by ring
              _ = raw.1 * (n₀.1 * H₂.normal.2) - (raw.1 * H₂.normal.2) * n₀.1 := by rw [h1, h2]
              _ = 0 := by ring
          exact (mul_eq_zero.mp hmul).resolve_right h2x
      rcases Finset.mem_union.mp hq_mem with hqB | hqR
      · let raw : ℝ × ℝ := (-(r₀.2 - q.2), r₀.1 - q.1)
        let s : ℝ := if dot2 raw b₀ < dot2 raw q then -1 else 1
        let n : ℝ × ℝ := (s * raw.1, s * raw.2)
        have hs_ne : s ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
        have hraw_ne : raw ≠ 0 := by
          intro hz; apply hqr; ext
          · have := congrArg Prod.snd hz; simp [raw] at this; linarith
          · have := congrArg Prod.fst hz; simp [raw] at this; linarith
        have hn_ne : n ≠ 0 := by
          intro hz; apply hraw_ne; ext
          · exact (mul_eq_zero.mp (congrArg Prod.fst hz)).resolve_left hs_ne
          · exact (mul_eq_zero.mp (congrArg Prod.snd hz)).resolve_left hs_ne
        have hdet_n : det2 n H₂.normal ≠ 0 := by
          have : det2 n H₂.normal = s * det2 raw H₂.normal := by simp only [det2, n]; ring
          rw [this]
          refine mul_ne_zero hs_ne (det_ne_of_det_n0 raw ?_)
          have : det2 raw n₀ = orient2D b₀ r₀ q := by
            simp only [det2, raw, n₀, orient2D_eq_det]; ring
          rw [this]; exact horient
        apply finish n (dot2 n q) hn_ne hdet_n ⟨q, hqB, rfl⟩
        · refine ⟨r₀, hr₀, ?_⟩; simp only [n, raw, dot2]; ring
        · intro b hb; rw [hB_only b hb]
          have hlin : dot2 n b₀ - dot2 n q = s * (dot2 raw b₀ - dot2 raw q) := by
            simp only [n, dot2]; ring
          have hge : 0 ≤ dot2 n b₀ - dot2 n q := by
            rw [hlin]; dsimp only [s]; split_ifs with hlt <;> nlinarith
          linarith
        · intro r hr; rw [hR_only r hr]; simp only [n, raw, dot2]; linarith
      · let raw : ℝ × ℝ := (-(q.2 - b₀.2), q.1 - b₀.1)
        let s : ℝ := if dot2 raw b₀ < dot2 raw r₀ then -1 else 1
        let n : ℝ × ℝ := (s * raw.1, s * raw.2)
        have hs_ne : s ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
        have hraw_ne : raw ≠ 0 := by
          intro hz; apply hqb; ext
          · have := congrArg Prod.snd hz; simp [raw] at this; linarith
          · have := congrArg Prod.fst hz; simp [raw] at this; linarith
        have hn_ne : n ≠ 0 := by
          intro hz; apply hraw_ne; ext
          · exact (mul_eq_zero.mp (congrArg Prod.fst hz)).resolve_left hs_ne
          · exact (mul_eq_zero.mp (congrArg Prod.snd hz)).resolve_left hs_ne
        have hdet_n : det2 n H₂.normal ≠ 0 := by
          have : det2 n H₂.normal = s * det2 raw H₂.normal := by simp only [det2, n]; ring
          rw [this]
          refine mul_ne_zero hs_ne (det_ne_of_det_n0 raw ?_)
          have : det2 raw n₀ = -orient2D b₀ r₀ q := by
            simp only [det2, raw, n₀, orient2D_eq_det]; ring
          rw [this]; exact neg_ne_zero.mpr horient
        apply finish n (dot2 n b₀) hn_ne hdet_n ⟨b₀, hb₀, rfl⟩
        · refine ⟨q, hqR, ?_⟩; simp only [n, raw, dot2]; ring
        · intro b hb; rw [hB_only b hb]
        · intro r hr; rw [hR_only r hr]
          have hlin : dot2 n b₀ - dot2 n r₀ = s * (dot2 raw b₀ - dot2 raw r₀) := by
            simp only [n, dot2]; ring
          have hge : 0 ≤ dot2 n b₀ - dot2 n r₀ := by
            rw [hlin]; dsimp only [s]; split_ifs with hlt <;> nlinarith
          linarith
  by_cases hR'' : R''.Nonempty
  · have hsep1 : ∀ b ∈ B', ∀ r ∈ R'', 0 ≤ dot2 H₁.normal (b - r) := by
      intro b hb r hr
      have hb' := (decProp_eq_true _).mp (Finset.mem_filter.mp hb).2
      have hr' := (decProp_eq_true _).mp (Finset.mem_filter.mp hr).2
      have h1 := (H₁.mem_region_iff_dot2 b).mp hb'.1
      have h2 : dot2 H₁.normal r ≤ H₁.offset :=
        not_lt.mp (fun hlt ↦ hr'.1 ((H₁.mem_interior_iff_dot2 r).mpr hlt))
      unfold dot2 at h1 h2 ⊢; simp only [Prod.fst_sub, Prod.snd_sub]; linarith
    let v₁ := perp2 H₁.normal
    have hv₁_ne : v₁ ≠ 0 := by
      intro hz; apply H₁.normal_ne_zero; ext
      · exact congrArg Prod.snd hz
      · have h := congrArg Prod.fst hz; simp only [v₁, perp2, Prod.fst_zero, neg_eq_zero] at h
        exact h
    have hv₁_perp : dot2 H₁.normal v₁ = 0 := by simp only [v₁, perp2, dot2]; ring
    have hv₁_neg_ne : (-v₁.1, -v₁.2) ≠ 0 := by
      intro hz; apply hv₁_ne; ext
      · have h := congrArg Prod.fst hz; simp only [Prod.fst_zero, neg_eq_zero] at h; exact h
      · have h := congrArg Prod.snd hz; simp only [Prod.snd_zero, neg_eq_zero] at h; exact h
    have hv₁_neg_perp : dot2 H₁.normal (-v₁.1, -v₁.2) = 0 := by
      simp only [v₁, perp2, dot2]; ring
    obtain ⟨nA, hnA, ⟨sA, tA, htA, hnA_eq, hsA⟩, hsepA, bA, hbA, rA, hrA, hhitA⟩ :=
      exists_extreme_sep_normal_half hB'_ne hR'' H₁.normal_ne_zero v₁ hv₁_ne hv₁_perp hsep1
    by_cases hdetA : det2 nA H₂.normal ≠ 0
    · apply finish nA (dot2 nA bA) hnA hdetA
        ⟨bA, (Finset.mem_filter.mp hbA).1, rfl⟩
        ⟨rA, (Finset.mem_filter.mp hrA).1, by
          have : dot2 nA (bA - rA) = dot2 nA bA - dot2 nA rA := by
            simp only [dot2, Prod.fst_sub, Prod.snd_sub]; ring
          linarith⟩
      · intro b hb
        have h := hsepA b hb rA hrA
        have h1 : dot2 nA (b - rA) = dot2 nA b - dot2 nA rA := by
          simp only [dot2, Prod.fst_sub, Prod.snd_sub]; ring
        have h2 : dot2 nA (bA - rA) = dot2 nA bA - dot2 nA rA := by
          simp only [dot2, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
      · intro r hr
        have h := hsepA bA hbA r hr
        have h1 : dot2 nA (bA - r) = dot2 nA bA - dot2 nA r := by
          simp only [dot2, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
    · push Not at hdetA
      obtain ⟨nB, hnB, ⟨sB, tB, htB, hnB_eq, hsB⟩, hsepB, bB, hbB, rB, hrB, hhitB⟩ :=
        exists_extreme_sep_normal_half hB'_ne hR'' H₁.normal_ne_zero
          (-v₁.1, -v₁.2) hv₁_neg_ne hv₁_neg_perp hsep1
      by_cases hdetB : det2 nB H₂.normal ≠ 0
      · apply finish nB (dot2 nB bB) hnB hdetB
          ⟨bB, (Finset.mem_filter.mp hbB).1, rfl⟩
          ⟨rB, (Finset.mem_filter.mp hrB).1, by
            have : dot2 nB (bB - rB) = dot2 nB bB - dot2 nB rB := by
              simp only [dot2, Prod.fst_sub, Prod.snd_sub]; ring
            linarith⟩
        · intro b hb
          have h := hsepB b hb rB hrB
          have h1 : dot2 nB (b - rB) = dot2 nB b - dot2 nB rB := by
            simp only [dot2, Prod.fst_sub, Prod.snd_sub]; ring
          have h2 : dot2 nB (bB - rB) = dot2 nB bB - dot2 nB rB := by
            simp only [dot2, Prod.fst_sub, Prod.snd_sub]; ring
          linarith
        · intro r hr
          have h := hsepB bB hbB r hr
          have h1 : dot2 nB (bB - r) = dot2 nB bB - dot2 nB r := by
            simp only [dot2, Prod.fst_sub, Prod.snd_sub]; ring
          linarith
      · push Not at hdetB
        have htA_pos : 0 < tA := by
          rcases eq_or_lt_of_le htA with rfl | hpos
          · exfalso
            have hs_pos := (hsA rfl).1
            have hdn : det2 nA H₂.normal = sA * det2 H₁.normal H₂.normal := by
              rw [hnA_eq]; simp only [det2]; ring
            rw [hdn] at hdetA
            exact hdet12 ((mul_eq_zero.mp hdetA).resolve_left (ne_of_gt hs_pos))
          · exact hpos
        have htB_pos : 0 < tB := by
          rcases eq_or_lt_of_le htB with rfl | hpos
          · exfalso
            have hs_pos := (hsB rfl).1
            have hdn : det2 nB H₂.normal = sB * det2 H₁.normal H₂.normal := by
              rw [hnB_eq]; simp only [det2]; ring
            rw [hdn] at hdetB
            exact hdet12 ((mul_eq_zero.mp hdetB).resolve_left (ne_of_gt hs_pos))
          · exact hpos
        have hnorm1 : 0 < H₁.normal.1 * H₁.normal.1 + H₁.normal.2 * H₁.normal.2 := by
          have h := H₁.normal_ne_zero
          by_cases hx : H₁.normal.1 = 0
          · have hy : H₁.normal.2 ≠ 0 := fun hy ↦ h (by ext <;> assumption)
            nlinarith [sq_pos_of_ne_zero hy]
          · nlinarith [sq_pos_of_ne_zero hx]
        have hdet1A : 0 < det2 H₁.normal nA := by
          rw [hnA_eq]
          have : det2 H₁.normal (sA * H₁.normal.1 + tA * v₁.1, sA * H₁.normal.2 + tA * v₁.2) =
              tA * (H₁.normal.1 * H₁.normal.1 + H₁.normal.2 * H₁.normal.2) := by
            simp only [det2, v₁, perp2]; ring
          rw [this]; exact mul_pos htA_pos hnorm1
        have hdet1B : det2 H₁.normal nB < 0 := by
          rw [hnB_eq]
          have : det2 H₁.normal (sB * H₁.normal.1 + tB * (-v₁.1),
              sB * H₁.normal.2 + tB * (-v₁.2)) =
              -(tB * (H₁.normal.1 * H₁.normal.1 + H₁.normal.2 * H₁.normal.2)) := by
            simp only [det2, v₁, perp2]; ring
          rw [this]; linarith [mul_pos htB_pos hnorm1]
        have hcol_vec : ∀ u : ℝ × ℝ, det2 u H₂.normal = 0 →
            let c := det2 H₁.normal u / det2 H₁.normal H₂.normal
            u = (c * H₂.normal.1, c * H₂.normal.2) := by
          intro u hdu c
          have h1 : det2 H₁.normal H₂.normal * u.1 = det2 H₁.normal u * H₂.normal.1 := by
            unfold det2 at hdu ⊢
            have := congrArg (H₁.normal.1 * ·) hdu
            linarith
          have h2 : det2 H₁.normal H₂.normal * u.2 = det2 H₁.normal u * H₂.normal.2 := by
            unfold det2 at hdu ⊢
            have := congrArg (H₁.normal.2 * ·) hdu
            linarith
          ext
          · dsimp only [c]; field_simp [hdet12]; linarith
          · dsimp only [c]; field_simp [hdet12]; linarith
        set cA := det2 H₁.normal nA / det2 H₁.normal H₂.normal
        set cB := det2 H₁.normal nB / det2 H₁.normal H₂.normal
        have hA_eq : nA = (cA * H₂.normal.1, cA * H₂.normal.2) := hcol_vec nA hdetA
        have hB_eq : nB = (cB * H₂.normal.1, cB * H₂.normal.2) := hcol_vec nB hdetB
        have hprod_neg : cA * cB < 0 := by
          dsimp only [cA, cB]
          rw [div_mul_div_comm]
          exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hdet1A hdet1B)
            (mul_self_pos.mpr hdet12)
        have hall_zero : ∀ b ∈ B', ∀ r ∈ R'', dot2 H₂.normal (b - r) = 0 := by
          intro b hb r hr
          have hA0 := hsepA b hb r hr
          have hB0 := hsepB b hb r hr
          have hA' : dot2 nA (b - r) = cA * dot2 H₂.normal (b - r) := by
            rw [hA_eq]; simp only [dot2]; ring
          have hB' : dot2 nB (b - r) = cB * dot2 H₂.normal (b - r) := by
            rw [hB_eq]; simp only [dot2]; ring
          rw [hA'] at hA0; rw [hB'] at hB0
          rcases lt_or_gt_of_ne (show cA ≠ 0 by intro h; rw [h, zero_mul] at hprod_neg; linarith)
            with hAn | hAp
          · have hBp : 0 < cB := by nlinarith
            linarith [show dot2 H₂.normal (b - r) ≤ 0 by nlinarith,
              show 0 ≤ dot2 H₂.normal (b - r) by nlinarith]
          · have hBn : cB < 0 := by nlinarith
            linarith [show 0 ≤ dot2 H₂.normal (b - r) by nlinarith,
              show dot2 H₂.normal (b - r) ≤ 0 by nlinarith]
        obtain ⟨b₀, hb₀⟩ := hB'_ne
        obtain ⟨r₀, hr₀⟩ := hR''
        have hB_only : ∀ b ∈ B', b = b₀ := by
          intro b hb
          by_contra hne_b
          have hb_B : b ∈ B := (Finset.mem_filter.mp hb).1
          have hb0_B : b₀ ∈ B := (Finset.mem_filter.mp hb₀).1
          have hr0_R : r₀ ∈ R := (Finset.mem_filter.mp hr₀).1
          let ℓ := lineOfNormal H₂.normal (dot2 H₂.normal r₀)
          exact hgp.not_three_on_line ℓ (Finset.mem_union_left R hb_B)
            (Finset.mem_union_left R hb0_B) (Finset.mem_union_right B hr0_R)
            hne_b (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb_B (h ▸ hr0_R))
            (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb0_B (h ▸ hr0_R))
            ⟨(mem_lineOfNormal_iff H₂.normal_ne_zero _ b).mpr (by
              have := hall_zero b hb r₀ hr₀
              simp only [dot2, Prod.fst_sub, Prod.snd_sub] at this ⊢; linarith),
             (mem_lineOfNormal_iff H₂.normal_ne_zero _ b₀).mpr (by
              have := hall_zero b₀ hb₀ r₀ hr₀
              simp only [dot2, Prod.fst_sub, Prod.snd_sub] at this ⊢; linarith),
             (mem_lineOfNormal_iff H₂.normal_ne_zero _ r₀).mpr rfl⟩
        have hR_only : ∀ r ∈ R'', r = r₀ := by
          intro r hr
          by_contra hne_r
          have hb0_B : b₀ ∈ B := (Finset.mem_filter.mp hb₀).1
          have hr0_R : r₀ ∈ R := (Finset.mem_filter.mp hr₀).1
          have hr_R : r ∈ R := (Finset.mem_filter.mp hr).1
          let ℓ := lineOfNormal H₂.normal (dot2 H₂.normal b₀)
          exact hgp.not_three_on_line ℓ (Finset.mem_union_left R hb0_B)
            (Finset.mem_union_right B hr_R) (Finset.mem_union_right B hr0_R)
            (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb0_B (h ▸ hr_R))
            (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb0_B (h ▸ hr0_R)) hne_r
            ⟨(mem_lineOfNormal_iff H₂.normal_ne_zero _ b₀).mpr rfl,
             (mem_lineOfNormal_iff H₂.normal_ne_zero _ r).mpr (by
              have := hall_zero b₀ hb₀ r hr
              simp only [dot2, Prod.fst_sub, Prod.snd_sub] at this ⊢; linarith),
             (mem_lineOfNormal_iff H₂.normal_ne_zero _ r₀).mpr (by
              have := hall_zero b₀ hb₀ r₀ hr₀
              simp only [dot2, Prod.fst_sub, Prod.snd_sub] at this ⊢; linarith)⟩
        exact third_point_fallback b₀ (Finset.mem_filter.mp hb₀).1
          r₀ (Finset.mem_filter.mp hr₀).1 hB_only hR_only
  · have hR''_empty : ∀ r ∈ R'', False := fun r hr ↦ hR'' ⟨r, hr⟩
    obtain ⟨r₀, hr₀_R, hr₀_out⟩ := hR
    have hr₀_not_H2 : r₀ ∉ interior H₂.region := by
      intro h2
      apply hR''
      refine ⟨r₀, ?_⟩
      simp only [R'', Finset.mem_filter, decProp_eq_true]
      rw [interior_inter] at hr₀_out
      exact ⟨hr₀_R, fun h1 ↦ hr₀_out ⟨h1, h2⟩, h2⟩
    have hsep2 : ∀ b ∈ B', ∀ r ∈ ({r₀} : Finset (ℝ × ℝ)), 0 ≤ dot2 H₂.normal (b - r) := by
      intro b hb r hr
      rw [Finset.mem_singleton.mp hr]
      have hb' := (decProp_eq_true _).mp (Finset.mem_filter.mp hb).2
      have h1 := (H₂.mem_region_iff_dot2 b).mp hb'.2
      have h2 : dot2 H₂.normal r₀ ≤ H₂.offset :=
        not_lt.mp (fun hlt ↦ hr₀_not_H2 ((H₂.mem_interior_iff_dot2 r₀).mpr hlt))
      unfold dot2 at h1 h2 ⊢; simp only [Prod.fst_sub, Prod.snd_sub]; linarith
    have hdisj2 : ∀ b ∈ B', b ≠ r₀ := fun b hb h ↦
      Finset.disjoint_left.mp hgp.disjoint (Finset.mem_filter.mp hb).1 (h ▸ hr₀_R)
    obtain ⟨b₀, hb₀⟩ := hB'_ne
    by_cases hB1 : ∀ b ∈ B', b = b₀
    · exact third_point_fallback b₀ (Finset.mem_filter.mp hb₀).1 r₀ hr₀_R hB1
        (fun r hr ↦ False.elim (hR''_empty r hr))
    · push Not at hB1
      obtain ⟨b₁, hb₁, hb10⟩ := hB1
      let v₂ := perp2 H₂.normal
      have hv₂_ne : v₂ ≠ 0 := by
        intro hz; apply H₂.normal_ne_zero; ext
        · exact congrArg Prod.snd hz
        · have h := congrArg Prod.fst hz; simp only [v₂, perp2, Prod.fst_zero, neg_eq_zero] at h
          exact h
      have hex_pos : ∃ b ∈ B', 0 < dot2 H₂.normal (b - r₀) := by
        by_contra hall; push Not at hall
        have hz0 : dot2 H₂.normal (b₀ - r₀) = 0 :=
          le_antisymm (hall b₀ hb₀) (hsep2 b₀ hb₀ r₀ (by simp))
        have hz1 : dot2 H₂.normal (b₁ - r₀) = 0 :=
          le_antisymm (hall b₁ hb₁) (hsep2 b₁ hb₁ r₀ (by simp))
        let ℓ := lineOfNormal H₂.normal (dot2 H₂.normal r₀)
        exact hgp.not_three_on_line ℓ
          (Finset.mem_union_left R (Finset.mem_filter.mp hb₀).1)
          (Finset.mem_union_left R (Finset.mem_filter.mp hb₁).1)
          (Finset.mem_union_right B hr₀_R)
          hb10.symm (hdisj2 b₀ hb₀) (hdisj2 b₁ hb₁)
          ⟨(mem_lineOfNormal_iff H₂.normal_ne_zero _ b₀).mpr (by
            simp only [dot2, Prod.fst_sub, Prod.snd_sub] at hz0 ⊢; linarith),
           (mem_lineOfNormal_iff H₂.normal_ne_zero _ b₁).mpr (by
            simp only [dot2, Prod.fst_sub, Prod.snd_sub] at hz1 ⊢; linarith),
           (mem_lineOfNormal_iff H₂.normal_ne_zero _ r₀).mpr rfl⟩
      let tightB := B'.filter (fun b ↦ decProp (dot2 H₂.normal (b - r₀) = 0))
      let v : ℝ × ℝ :=
        if h : ∃ b ∈ tightB, dot2 v₂ (b - r₀) < 0 then (-v₂.1, -v₂.2) else v₂
      have hv_ne : v ≠ 0 := by
        dsimp only [v]; split_ifs
        · intro hz; apply hv₂_ne; ext
          · have h := congrArg Prod.fst hz; simp only [Prod.fst_zero, neg_eq_zero] at h; exact h
          · have h := congrArg Prod.snd hz; simp only [Prod.snd_zero, neg_eq_zero] at h; exact h
        · exact hv₂_ne
      have hv_perp : dot2 H₂.normal v = 0 := by
        dsimp only [v]; split_ifs <;> (simp only [v₂, perp2, dot2]; ring)
      have hv_tight : ∀ b ∈ tightB, 0 < dot2 v (b - r₀) := by
        intro b hb
        have hb_B' : b ∈ B' := (Finset.mem_filter.mp hb).1
        have hzb : dot2 H₂.normal (b - r₀) = 0 := (decProp_eq_true _).mp (Finset.mem_filter.mp hb).2
        have hne_v2 : dot2 v₂ (b - r₀) ≠ 0 := by
          intro hvz
          apply hdisj2 b hb_B'
          have hnorm : H₂.normal.1 ^ 2 + H₂.normal.2 ^ 2 ≠ 0 := by
            intro hn; apply H₂.normal_ne_zero; ext
            · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg H₂.normal.1, sq_nonneg H₂.normal.2])
            · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg H₂.normal.1, sq_nonneg H₂.normal.2])
          unfold dot2 at hzb hvz; simp only [v₂, perp2, Prod.fst_sub, Prod.snd_sub] at hzb hvz
          ext
          · have hmul : (H₂.normal.1 ^ 2 + H₂.normal.2 ^ 2) * (b.1 - r₀.1) = 0 := by
              have hm1 := congrArg (H₂.normal.1 * ·) hzb
              have hm2 := congrArg (H₂.normal.2 * ·) hvz
              linarith
            linarith [(mul_eq_zero.mp hmul).resolve_left hnorm]
          · have hmul : (H₂.normal.1 ^ 2 + H₂.normal.2 ^ 2) * (b.2 - r₀.2) = 0 := by
              have hm1 := congrArg (H₂.normal.2 * ·) hzb
              have hm2 := congrArg (H₂.normal.1 * ·) hvz
              linarith
            linarith [(mul_eq_zero.mp hmul).resolve_left hnorm]
        have huniq : ∀ b' ∈ tightB, b' = b := by
          intro b' hb'
          by_contra hne'
          have hzb' := (decProp_eq_true _).mp (Finset.mem_filter.mp hb').2
          let ℓ := lineOfNormal H₂.normal (dot2 H₂.normal r₀)
          exact hgp.not_three_on_line ℓ
            (Finset.mem_union_left R (Finset.mem_filter.mp (Finset.mem_filter.mp hb').1).1)
            (Finset.mem_union_left R (Finset.mem_filter.mp hb_B').1)
            (Finset.mem_union_right B hr₀_R) hne'
            (hdisj2 b' (Finset.mem_filter.mp hb').1) (hdisj2 b hb_B')
            ⟨(mem_lineOfNormal_iff H₂.normal_ne_zero _ b').mpr (by
              simp only [dot2, Prod.fst_sub, Prod.snd_sub] at hzb' ⊢; linarith),
             (mem_lineOfNormal_iff H₂.normal_ne_zero _ b).mpr (by
              simp only [dot2, Prod.fst_sub, Prod.snd_sub] at hzb ⊢; linarith),
             (mem_lineOfNormal_iff H₂.normal_ne_zero _ r₀).mpr rfl⟩
        dsimp only [v]
        split_ifs with hlt
        · obtain ⟨b', hb', hlt'⟩ := hlt
          rw [huniq b' hb'] at hlt'
          simp only [dot2, Prod.fst_sub, Prod.snd_sub] at hlt' ⊢; linarith
        · push Not at hlt
          exact lt_of_le_of_ne (hlt b hb) hne_v2.symm
      obtain ⟨n, hn, ⟨s, t, ht, hn_eq, hs⟩, hsep_n, bStar, hbStar, rStar, hrStar, hhit⟩ :=
        exists_extreme_sep_normal_half ⟨b₀, hb₀⟩ (Finset.singleton_nonempty r₀)
          H₂.normal_ne_zero v hv_ne hv_perp hsep2
      rw [Finset.mem_singleton.mp hrStar] at hhit
      have ht_pos : 0 < t := by
        rcases eq_or_lt_of_le ht with rfl | hpos
        · exfalso
          rcases (hs rfl).2 with ⟨b_bad, hb_bad, r_bad, hr_bad, hzb, hvneg⟩ | hall0
          · rw [Finset.mem_singleton.mp hr_bad] at hzb hvneg
            have hmem : b_bad ∈ tightB := by simp [tightB, hb_bad, hzb]
            linarith [hv_tight b_bad hmem]
          · obtain ⟨b_pos, hb_pos, hpos_b⟩ := hex_pos
            linarith [hall0 b_pos hb_pos r₀ (by simp)]
        · exact hpos
      have hdet_n : det2 n H₂.normal ≠ 0 := by
        rw [hn_eq]
        have hnorm2 : 0 < H₂.normal.1 * H₂.normal.1 + H₂.normal.2 * H₂.normal.2 := by
          have h := H₂.normal_ne_zero
          by_cases hx : H₂.normal.1 = 0
          · have hy : H₂.normal.2 ≠ 0 := fun hy ↦ h (by ext <;> assumption)
            nlinarith [sq_pos_of_ne_zero hy]
          · nlinarith [sq_pos_of_ne_zero hx]
        have hdv : det2 v H₂.normal ≠ 0 := by
          dsimp only [v]; split_ifs
          · have : det2 (-v₂.1, -v₂.2) H₂.normal =
                H₂.normal.1 * H₂.normal.1 + H₂.normal.2 * H₂.normal.2 := by
              simp only [det2, v₂, perp2]; ring
            rw [this]; linarith
          · have : det2 v₂ H₂.normal =
                -(H₂.normal.1 * H₂.normal.1 + H₂.normal.2 * H₂.normal.2) := by
              simp only [det2, v₂, perp2]; ring
            rw [this]; linarith
        have : det2 (s * H₂.normal.1 + t * v.1, s * H₂.normal.2 + t * v.2) H₂.normal =
            t * det2 v H₂.normal := by simp only [det2]; ring
        rw [this]; exact mul_ne_zero (ne_of_gt ht_pos) hdv
      apply finish n (dot2 n r₀) hn hdet_n
        ⟨bStar, (Finset.mem_filter.mp hbStar).1, by
          have : dot2 n (bStar - r₀) = dot2 n bStar - dot2 n r₀ := by
            simp only [dot2, Prod.fst_sub, Prod.snd_sub]; ring
          linarith⟩
        ⟨r₀, hr₀_R, rfl⟩
      · intro b hb
        have h := hsep_n b hb r₀ (by simp)
        have : dot2 n (b - r₀) = dot2 n b - dot2 n r₀ := by
          simp only [dot2, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
      · intro r hr; exact False.elim (hR''_empty r hr)

/-- **Claim 3.3** (`main.tex:418-425`): Every single wedge `W` with at least one correctly
classified blue point and at least one correctly classified red point can be adjusted into a
single wedge `W'` whose two bounding lines each pass through a red and a blue point, with
`allOutliers B R W'.region ⊆ allOutliers B R W.region`. -/
theorem claim_lines_on_points_single {B R : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) (W : SingleWedge)
    (hB : ∃ b ∈ B, b ∈ W.region) (hR : ∃ r ∈ R, r ∉ interior W.region) :
    ∃ W' : SingleWedge,
      W'.line1.hasRedAndBlue B R ∧
      W'.line2.hasRedAndBlue B R ∧
      allOutliers B R W'.region ⊆ allOutliers B R W.region := by
  have hne12 : W.hp1.line.slopeVal ≠ W.hp2.line.slopeVal := by
    rw [W.hp1_line, W.hp2_line]; exact ne_of_lt W.slope_lt
  have hB0 : ∃ b ∈ B, b ∈ W.hp1.region ∩ W.hp2.region := by
    rwa [← W.region_eq_inter_hp]
  have hR0 : ∃ r ∈ R, r ∉ interior (W.hp1.region ∩ W.hp2.region) := by
    rwa [← W.region_eq_inter_hp]
  obtain ⟨H₁', hne1', hrb1', hB1, hR1⟩ := replace_halfplane_single hgp W.hp1 W.hp2 hne12 hB0 hR0
  have hB_swap : ∃ b ∈ B, b ∈ W.hp2.region ∩ H₁'.region := by
    obtain ⟨b, hb, hbm⟩ := hB0
    have h := hB1 b hb hbm
    exact ⟨b, hb, h.2, h.1⟩
  have hR_swap : ∃ r ∈ R, r ∉ interior (W.hp2.region ∩ H₁'.region) := by
    obtain ⟨r, hr, hrm⟩ := hR0
    have h := hR1 r hr hrm
    rw [Set.inter_comm]
    exact ⟨r, hr, h⟩
  obtain ⟨H₂', hne2', hrb2', hB2, hR2⟩ :=
    replace_halfplane_single hgp W.hp2 H₁' hne1'.symm hB_swap hR_swap
  let W' := singleWedgeOfHalfPlanes H₁' H₂' hne2'.symm
  refine ⟨W', ?_, ?_, ?_⟩
  · rcases singleWedgeOfHalfPlanes_lines H₁' H₂' hne2'.symm with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      simp [W', h1, hrb1', hrb2']
  · rcases singleWedgeOfHalfPlanes_lines H₁' H₂' hne2'.symm with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      simp [W', h2, hrb1', hrb2']
  · intro p hp
    rw [mem_allOutliers] at hp ⊢
    rcases hp with hr | hb
    · left
      rw [mem_redOutliers] at hr ⊢
      refine ⟨hr.1, ?_⟩
      by_contra hnot
      rw [W.region_eq_inter_hp] at hnot
      have h1 := hR1 p hr.1 hnot
      rw [Set.inter_comm] at h1
      have h2 := hR2 p hr.1 h1
      rw [Set.inter_comm, ← singleWedgeOfHalfPlanes_region H₁' H₂' hne2'.symm] at h2
      exact h2 hr.2
    · right
      rw [mem_blueOutliers_of_isClosed W'.isClosed_region] at hb
      rw [mem_blueOutliers_of_isClosed W.isClosed_region]
      refine ⟨hb.1, fun hmem ↦ hb.2 ?_⟩
      rw [W.region_eq_inter_hp] at hmem
      have h1 := hB1 p hb.1 hmem
      have h2 := hB2 p hb.1 ⟨h1.2, h1.1⟩
      rw [singleWedgeOfHalfPlanes_region H₁' H₂' hne2'.symm]
      exact ⟨h2.2, h2.1⟩

end Papers.arxiv_2401_02897
