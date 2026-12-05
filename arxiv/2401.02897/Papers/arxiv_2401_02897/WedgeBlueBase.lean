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
public import Papers.arxiv_2401_02897.IntervalPly

import Mathlib.Tactic.Linarith

/-!
# Tangent Line Optimality and Interval Intersection (Section 6.2, Lemma 6.4)

This module formalizes **Lemma 6.4 (`lem:properties_ell1p`, `main.tex:823-826`)** and the `O(1)`
1D interval intersection primitive used in Section 6.2 of *Robust Bichromatic Classification using
Two Lines* (`arXiv:2401.02897`).

## Main definitions

- `intersectInterval`: exact intersection of two 1D intervals `I₁ ∩ I₂`.

## Main results

- `lem_properties_ell1p`: **Lemma 6.4 (`lem:properties_ell1p`, `main.tex:823-826`)**.
- `exists_east_tangent_line`: existence of the minimal-slope `kR = 0` tangent line through
  `p ∈ ℓ₂`.
- `mem_intersectInterval_iff`: exact membership specification for `intersectInterval`.
-/

public section

namespace Papers.arxiv_2401_02897

/-! ### Section 1: Lemma 6.4 (Optimality of the Tangent Line `ℓ₁(p)`) -/

/-- **Lemma 6.4 (`lem:properties_ell1p`, `main.tex:823-826`)**: Given a non-vertical line `ℓ₂` and
a point `p ∈ ℓ₂`, if `ℓ₁` is the minimal-slope line through `p` (with `slope(ℓ₁) < slope(ℓ₂)`)
whose `East` wedge `W(ℓ₁, ℓ₂)` has `kR = 0`, then no `kR = 0` line `m` through `p` (with
`slope(m) < slope(ℓ₂)`) achieves fewer blue outliers `kB` or fewer total outliers `kTotal`. -/
theorem lem_properties_ell1p {B R : Finset (ℝ × ℝ)}
    {a₂ c₂ : ℝ} {p : ℝ × ℝ} (hp : p ∈ (Line.nonVert a₂ c₂).locus)
    {ℓ₁ : Line} (hℓ₁_nv : ℓ₁.IsNonVert) (hℓ₁_p : p ∈ ℓ₁.locus)
    (hℓ₁_lt : ℓ₁.slopeVal < (Line.nonVert a₂ c₂).slopeVal)
    (hℓ₁_kR : kR R (⟨ℓ₁, .nonVert a₂ c₂, hℓ₁_lt, .east⟩ : SingleWedge).region = 0)
    (hℓ₁_min : ∀ (m : Line) (hm_lt : m.slopeVal < (Line.nonVert a₂ c₂).slopeVal),
      m.IsNonVert → p ∈ m.locus →
      kR R (⟨m, .nonVert a₂ c₂, hm_lt, .east⟩ : SingleWedge).region = 0 →
      ℓ₁.slopeVal ≤ m.slopeVal) :
    ∀ (m : Line) (hm_lt : m.slopeVal < (Line.nonVert a₂ c₂).slopeVal),
      m.IsNonVert → p ∈ m.locus →
      kR R (⟨m, .nonVert a₂ c₂, hm_lt, .east⟩ : SingleWedge).region = 0 →
      let W₁ : SingleWedge := ⟨ℓ₁, .nonVert a₂ c₂, hℓ₁_lt, .east⟩
      let Wm : SingleWedge := ⟨m, .nonVert a₂ c₂, hm_lt, .east⟩
      kB B W₁.region ≤ kB B Wm.region ∧ kTotal B R W₁.region ≤ kTotal B R Wm.region := by
  intro m hm_lt hm_nv hm_p hm_kR
  have hle_slope := hℓ₁_min m hm_lt hm_nv hm_p hm_kR
  cases ℓ₁ with
  | vert _ => simp at hℓ₁_nv
  | nonVert a₁ c₁ =>
    cases m with
    | vert _ => simp at hm_nv
    | nonVert am cm =>
      simp only [Line.slopeVal_nonVert, WithBot.coe_le_coe,
        WithBot.coe_lt_coe] at hle_slope hℓ₁_lt hm_lt
      simp only [Line.locus_nonVert, Set.mem_ofPred_eq] at hp hℓ₁_p hm_p
      have hsub : (⟨.nonVert am cm, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hm_lt, .east⟩ :
          SingleWedge).region ⊆
          (⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hℓ₁_lt, .east⟩ :
            SingleWedge).region := by
        intro q hq
        rw [SingleWedge.region_of_east rfl] at hq
        rw [SingleWedge.region_of_east rfl]
        simp only [eastRegion_eq_inter, Set.mem_inter_iff, Line.upperHalf_nonVert,
          Line.lowerHalf_nonVert, Set.mem_ofPred_eq] at hq ⊢
        have hx_ge : p.1 ≤ q.1 := by nlinarith
        exact ⟨by nlinarith, hq.2⟩
      have hkB : kB B (⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hℓ₁_lt, .east⟩ :
          SingleWedge).region ≤
          kB B (⟨.nonVert am cm, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hm_lt, .east⟩ :
            SingleWedge).region := by
        apply kB_le_of_subset
        intro b hb
        rw [mem_blueOutliers_of_isClosed (SingleWedge.isClosed_region _)] at hb ⊢
        exact ⟨hb.1, fun hmem ↦ hb.2 (hsub hmem)⟩
      refine ⟨hkB, ?_⟩
      rw [kTotal_eq, kTotal_eq]
      omega

/-- Existence of the minimal-slope `kR = 0` tangent line `ℓ₁(p)` through `p ∈ ℓ₂` whenever `R`
contains a point strictly below `ℓ₂` to the right of `p`. -/
theorem exists_east_tangent_line {R : Finset (ℝ × ℝ)}
    {a₂ c₂ : ℝ} {p : ℝ × ℝ} (hp : p ∈ (Line.nonVert a₂ c₂).locus)
    (hR_right : ∃ r ∈ R, r ∈ (Line.nonVert a₂ c₂).openLowerHalf ∧ p.1 < r.1) :
    ∃ (ℓ₁ : Line) (hℓ₁_lt : ℓ₁.slopeVal < (Line.nonVert a₂ c₂).slopeVal),
      ℓ₁.IsNonVert ∧ p ∈ ℓ₁.locus ∧
      kR R (⟨ℓ₁, .nonVert a₂ c₂, hℓ₁_lt, .east⟩ : SingleWedge).region = 0 ∧
      ∀ (m : Line) (hm_lt : m.slopeVal < (Line.nonVert a₂ c₂).slopeVal),
        m.IsNonVert → p ∈ m.locus →
        kR R (⟨m, .nonVert a₂ c₂, hm_lt, .east⟩ : SingleWedge).region = 0 →
        ℓ₁.slopeVal ≤ m.slopeVal := by
  let Rr := R.filter (fun r ↦ decProp (r.2 < a₂ * r.1 + c₂ ∧ p.1 < r.1))
  have hRr_ne : Rr.Nonempty := by
    obtain ⟨r, hr, hlo, hgt⟩ := hR_right
    simp only [Line.openLowerHalf_nonVert, Set.mem_ofPred_eq] at hlo
    exact ⟨r, by simp [Rr, hr, hlo, hgt]⟩
  let slopes := Rr.image (fun r ↦ (r.2 - p.2) / (r.1 - p.1))
  set aOpt := slopes.max' (hRr_ne.image _)
  obtain ⟨rOpt, hrOpt_mem, hrOpt_eq⟩ :=
    Finset.mem_image.mp (Finset.max'_mem slopes (hRr_ne.image _))
  have hrOpt_R : rOpt ∈ R := (Finset.mem_filter.mp hrOpt_mem).1
  have hrOpt_p : rOpt.2 < a₂ * rOpt.1 + c₂ ∧ p.1 < rOpt.1 :=
    (decProp_eq_true _).mp (Finset.mem_filter.mp hrOpt_mem).2
  simp only [Line.locus_nonVert, Set.mem_ofPred_eq] at hp
  have haOpt_lt : aOpt < a₂ := by
    dsimp only [aOpt]; rw [← hrOpt_eq, div_lt_iff₀ (sub_pos.mpr hrOpt_p.2)]; linarith
  have hle_of_feas : ∀ (m : Line) (hm_lt : m.slopeVal < (Line.nonVert a₂ c₂).slopeVal),
      m.IsNonVert → p ∈ m.locus →
      kR R (⟨m, .nonVert a₂ c₂, hm_lt, .east⟩ : SingleWedge).region = 0 →
      (aOpt : WithBot ℝ) ≤ m.slopeVal := by
    intro m hm_lt hm_nv hm_p hm_kR
    cases hm : m with
    | vert _ => simp [hm] at hm_nv
    | nonVert am cm =>
      simp only [Line.slopeVal_nonVert, WithBot.coe_le_coe]
      simp only [hm, Line.locus_nonVert, Set.mem_ofPred_eq] at hm_p
      rw [kR_eq_zero_iff] at hm_kR
      have hnot := hm_kR rOpt hrOpt_R
      rw [SingleWedge.interior_region] at hnot
      simp only [hm, Set.mem_inter_iff, Line.openUpperHalf_nonVert, Line.openLowerHalf_nonVert,
        Set.mem_ofPred_eq, not_and_or, not_lt] at hnot
      have hle : rOpt.2 ≤ am * rOpt.1 + cm := hnot.resolve_right (not_le.mpr hrOpt_p.1)
      dsimp only [aOpt]; rw [← hrOpt_eq, div_le_iff₀ (sub_pos.mpr hrOpt_p.2)]; linarith
  let ℓ₁ : Line := .nonVert aOpt (p.2 - aOpt * p.1)
  have hℓ₁_lt : ℓ₁.slopeVal < (Line.nonVert a₂ c₂).slopeVal := WithBot.coe_lt_coe.mpr haOpt_lt
  refine ⟨ℓ₁, hℓ₁_lt, trivial, by simp [ℓ₁, Line.locus_nonVert], ?_, hle_of_feas⟩
  rw [kR_eq_zero_iff]
  intro r hr hmem
  rw [SingleWedge.interior_region] at hmem
  simp only [ℓ₁, Set.mem_inter_iff, Line.openUpperHalf_nonVert, Line.openLowerHalf_nonVert,
    Set.mem_ofPred_eq] at hmem
  have hr_gt : p.1 < r.1 := by nlinarith
  have hr_Rr : r ∈ Rr := by simp [Rr, hr, hmem.2, hr_gt]
  have hle_max : (r.2 - p.2) / (r.1 - p.1) ≤ aOpt :=
    Finset.le_max' slopes _ (Finset.mem_image.mpr ⟨r, hr_Rr, rfl⟩)
  have hmul := (div_le_iff₀ (sub_pos.mpr hr_gt)).mp hle_max
  linarith

/-! ### Section 2: Exact 1D Interval Intersection -/

/-- Exact intersection of two 1D intervals `I₁ ∩ I₂` in `O(1)` operations. -/
noncomputable def intersectInterval (I₁ I₂ : Interval1D) : Interval1D where
  lo := match I₁.lo, I₂.lo with
    | .negInf, l => l
    | l, .negInf => l
    | .openGt a, .openGt b => .openGt (max a b)
    | .openGt a, .closedGe b => if a < b then .closedGe b else .openGt a
    | .closedGe a, .openGt b => if b < a then .closedGe a else .openGt b
    | .closedGe a, .closedGe b => .closedGe (max a b)
  hi := match I₁.hi, I₂.hi with
    | .posInf, u => u
    | u, .posInf => u
    | .openLt a, .openLt b => .openLt (min a b)
    | .openLt a, .closedLe b => if b < a then .closedLe b else .openLt a
    | .closedLe a, .openLt b => if a < b then .closedLe a else .openLt b
    | .closedLe a, .closedLe b => .closedLe (min a b)

/-- Membership specification of `intersectInterval`. -/
theorem mem_intersectInterval_iff (I₁ I₂ : Interval1D) (x : ℝ) :
    (intersectInterval I₁ I₂).mem x ↔ I₁.mem x ∧ I₂.mem x := by
  have hlo : (intersectInterval I₁ I₂).lo.sat x ↔ I₁.lo.sat x ∧ I₂.lo.sat x := by
    cases h1 : I₁.lo <;> cases h2 : I₂.lo <;>
      simp only [intersectInterval, h1, h2, LowerBound1D.sat_negInf, LowerBound1D.sat_openGt,
        LowerBound1D.sat_closedGe, true_and, and_true, max_lt_iff, max_le_iff]
    · split_ifs with hlt <;> constructor <;> intro h
      · exact ⟨lt_of_lt_of_le hlt h, h⟩
      · exact h.2
      · exact ⟨h, le_trans (not_lt.mp hlt) (le_of_lt h)⟩
      · exact h.1
    · split_ifs with hlt <;> constructor <;> intro h
      · exact ⟨h, lt_of_lt_of_le hlt h⟩
      · exact h.1
      · exact ⟨le_trans (not_lt.mp hlt) (le_of_lt h), h⟩
      · exact h.2
  have hhi : (intersectInterval I₁ I₂).hi.sat x ↔ I₁.hi.sat x ∧ I₂.hi.sat x := by
    cases h1 : I₁.hi <;> cases h2 : I₂.hi <;>
      simp only [intersectInterval, h1, h2, UpperBound1D.sat_posInf, UpperBound1D.sat_openLt,
        UpperBound1D.sat_closedLe, true_and, and_true, lt_min_iff, le_min_iff]
    · split_ifs with hlt <;> constructor <;> intro h
      · exact ⟨lt_of_le_of_lt h hlt, h⟩
      · exact h.2
      · exact ⟨h, le_trans (le_of_lt h) (not_lt.mp hlt)⟩
      · exact h.1
    · split_ifs with hlt <;> constructor <;> intro h
      · exact ⟨h, lt_of_le_of_lt h hlt⟩
      · exact h.1
      · exact ⟨le_trans (le_of_lt h) (not_lt.mp hlt), h⟩
      · exact h.2
  simp only [Interval1D.mem_iff, hlo, hhi]; tauto

end Papers.arxiv_2401_02897
