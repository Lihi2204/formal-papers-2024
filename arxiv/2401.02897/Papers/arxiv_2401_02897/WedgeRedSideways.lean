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

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2401_02897.Defs
public import Papers.arxiv_2401_02897.SingleLine
public import Papers.arxiv_2401_02897.OrthogonalPly

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Sideways Single-Wedge Classification with Red Outliers (Section 6.1, Theorem 6.2)

This module formalizes Section 6.1 of *Robust Bichromatic Classification using Two Lines*
(`arXiv:2401.02897`): computing an optimal `East`/`West` single wedge (Theorem 6.2,
`thm:single_sideways_wedge`, `main.tex:759-762`) and an optimal `North`/`South` single wedge
(Theorem 6.3, `main.tex:798-800`) containing all points of `B` (`kB = 0`) and minimizing red
outliers `kR` in `O(n log n)` time via dual envelopes and the 2D orthogonal-ply sweep of Lemma 6.1.

## Main definitions

- `intervalCompl`, `orthoComplProd`, `buildOrthoRegionsM`: exact orthogonal-region complement
  products of 1D dual-envelope intervals (unifying all red-line types `a`–`e` and `a`–`d`).
- `singleSidewaysWedgeRedM`: `O(n log n)` algorithm for Theorem 6.2 (`East`/`West` wedge).

## Main results

- `exists_nonVert_singleWedge_same_dir`: tilts any vertical bounding line while preserving `dir`
  and never increasing `kB` or `kR`.
- `thm_single_sideways_wedge`: **Theorem 6.2 (`thm:single_sideways_wedge`, `main.tex:759-762`)**.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Section 1: Non-Vertical Single-Wedge Reduction -/

/-- Any `SingleWedge` can be replaced by a non-vertical `SingleWedge` with the exact same `dir`
and no more blue or red outliers, whenever all `x`-coordinates in `B ∪ R` are distinct. -/
theorem exists_nonVert_singleWedge_same_dir {B R : Finset (ℝ × ℝ)}
    (hdx : ∀ p ∈ B ∪ R, ∀ q ∈ B ∪ R, p ≠ q → p.1 ≠ q.1) (W : SingleWedge) :
    ∃ W' : SingleWedge, W'.line1.IsNonVert ∧ W'.line2.IsNonVert ∧ W'.dir = W.dir ∧
      kB B W'.region ≤ kB B W.region ∧ kR R W'.region ≤ kR R W.region := by
  cases hl2 : W.line2 with
  | vert c2 =>
    have hsl := W.slope_lt
    rw [hl2, Line.slopeVal_vert] at hsl
    exact False.elim (not_lt_bot hsl)
  | nonVert a₂ b₂ =>
    cases hl1 : W.line1 with
    | nonVert a₁ b₁ =>
      exact ⟨W, by simp [hl1], by simp [hl2], rfl, le_rfl, le_rfl⟩
    | vert c =>
      let y₀ : ℝ :=
        if h : ∃ p ∈ B ∪ R, p.1 = c then (Classical.choose h).2 else 0
      let S := (B ∪ R).filter (fun p ↦ decProp (p.1 ≠ c))
      let M : ℝ := 1 + |a₂| + S.sum (fun p ↦ |p.2 - y₀| / |p.1 - c|)
      have hM_ge : ∀ p ∈ S, |p.2 - y₀| / |p.1 - c| < M := by
        intro p hp
        have hle : |p.2 - y₀| / |p.1 - c| ≤ S.sum (fun q ↦ |q.2 - y₀| / |q.1 - c|) :=
          Finset.single_le_sum (f := fun q ↦ |q.2 - y₀| / |q.1 - c|)
            (fun q _ ↦ by positivity) hp
        linarith [abs_nonneg a₂]
      have hM_gt_a2 : -M < a₂ := by
        have hsum_nn : 0 ≤ S.sum (fun q ↦ |q.2 - y₀| / |q.1 - c|) :=
          Finset.sum_nonneg (fun q _ ↦ by positivity)
        linarith [neg_abs_le a₂]
      let ℓ₁' : Line := .nonVert (-M) (M * c + y₀)
      let W' : SingleWedge := ⟨ℓ₁', .nonVert a₂ b₂, WithBot.coe_lt_coe.mpr hM_gt_a2, W.dir⟩
      have hsign : ∀ p ∈ B ∪ R,
          (p.1 = c → ℓ₁'.signedVal p = 0) ∧
          (c < p.1 → 0 < ℓ₁'.signedVal p) ∧
          (p.1 < c → ℓ₁'.signedVal p < 0) := by
        intro p hp
        refine ⟨?_, ?_, ?_⟩
        · intro hpc
          have hex : ∃ q ∈ B ∪ R, q.1 = c := ⟨p, hp, hpc⟩
          have hch := Classical.choose_spec hex
          have hpeq : p = Classical.choose hex := by
            by_contra hne
            exact hdx p hp (Classical.choose hex) hch.1 hne (hpc.trans hch.2.symm)
          have hy : y₀ = p.2 := by
            dsimp only [y₀]
            simp only [hex, ↓reduceDIte]
            exact congrArg Prod.snd hpeq.symm
          simp only [ℓ₁', Line.signedVal_nonVert, hpc, hy]; ring
        · intro hgt
          have hpS : p ∈ S := by simp [S, hp, ne_of_gt hgt]
          have hpos : 0 < p.1 - c := sub_pos.mpr hgt
          have hlt := hM_ge p hpS
          rw [abs_of_pos hpos, div_lt_iff₀ hpos] at hlt
          have habs : -(p.2 - y₀) ≤ |p.2 - y₀| := neg_le_abs _
          simp only [ℓ₁', Line.signedVal_nonVert]; nlinarith
        · intro hlt_c
          have hpS : p ∈ S := by simp [S, hp, ne_of_lt hlt_c]
          have hneg : p.1 - c < 0 := sub_neg.mpr hlt_c
          have hpos : 0 < -(p.1 - c) := neg_pos.mpr hneg
          have hlt := hM_ge p hpS
          rw [abs_of_neg hneg, div_lt_iff₀ hpos] at hlt
          have habs : p.2 - y₀ ≤ |p.2 - y₀| := le_abs_self _
          simp only [ℓ₁', Line.signedVal_nonVert]; nlinarith
      have hsame_up : ∀ p ∈ B ∪ R, p ∈ ℓ₁'.upperHalf ↔ p ∈ W.line1.upperHalf := fun p hp ↦ by
        rw [Line.mem_upperHalf_iff_signedVal, Line.mem_upperHalf_iff_signedVal, hl1]
        have hvc : (Line.vert c).signedVal p = p.1 - c := rfl
        rw [hvc]; have hs := hsign p hp
        rcases lt_trichotomy p.1 c with h | h | h
        · constructor <;> intro hm <;> linarith [hs.2.2 h]
        · constructor <;> intro hm <;> linarith [hs.1 h]
        · constructor <;> intro hm <;> linarith [hs.2.1 h]
      have hsame_lo : ∀ p ∈ B ∪ R, p ∈ ℓ₁'.lowerHalf ↔ p ∈ W.line1.lowerHalf := fun p hp ↦ by
        rw [Line.mem_lowerHalf_iff_signedVal, Line.mem_lowerHalf_iff_signedVal, hl1]
        have hvc : (Line.vert c).signedVal p = p.1 - c := rfl
        rw [hvc]; have hs := hsign p hp
        rcases lt_trichotomy p.1 c with h | h | h
        · constructor <;> intro hm <;> linarith [hs.2.2 h]
        · constructor <;> intro hm <;> linarith [hs.1 h]
        · constructor <;> intro hm <;> linarith [hs.2.1 h]
      have hsame_oup : ∀ p ∈ B ∪ R,
          p ∈ ℓ₁'.openUpperHalf ↔ p ∈ W.line1.openUpperHalf := fun p hp ↦ by
        rw [Line.mem_openUpperHalf_iff_signedVal, Line.mem_openUpperHalf_iff_signedVal, hl1]
        have hvc : (Line.vert c).signedVal p = p.1 - c := rfl
        rw [hvc]; have hs := hsign p hp
        rcases lt_trichotomy p.1 c with h | h | h
        · constructor <;> intro hm <;> linarith [hs.2.2 h]
        · constructor <;> intro hm <;> linarith [hs.1 h]
        · constructor <;> intro hm <;> linarith [hs.2.1 h]
      have hsame_olo : ∀ p ∈ B ∪ R,
          p ∈ ℓ₁'.openLowerHalf ↔ p ∈ W.line1.openLowerHalf := fun p hp ↦ by
        rw [Line.mem_openLowerHalf_iff_signedVal, Line.mem_openLowerHalf_iff_signedVal, hl1]
        have hvc : (Line.vert c).signedVal p = p.1 - c := rfl
        rw [hvc]; have hs := hsign p hp
        rcases lt_trichotomy p.1 c with h | h | h
        · constructor <;> intro hm <;> linarith [hs.2.2 h]
        · constructor <;> intro hm <;> linarith [hs.1 h]
        · constructor <;> intro hm <;> linarith [hs.2.1 h]
      refine ⟨W', trivial, trivial, rfl, ?_, ?_⟩
      · apply kB_le_of_subset
        intro b hb
        rw [mem_blueOutliers_of_isClosed W'.isClosed_region] at hb
        rw [mem_blueOutliers_of_isClosed W.isClosed_region]
        refine ⟨hb.1, fun hmem ↦ hb.2 ?_⟩
        have hbU := Finset.mem_union_left R hb.1
        cases hd : W.dir <;>
          simp only [W', SingleWedge.region_of_north, SingleWedge.region_of_east,
            SingleWedge.region_of_south, SingleWedge.region_of_west, hd, northRegion_eq_inter,
              eastRegion_eq_inter,
            southRegion_eq_inter, westRegion_eq_inter,
            Set.mem_inter_iff] at hmem ⊢
        · exact ⟨(hsame_up b hbU).mpr hmem.1, hl2 ▸ hmem.2⟩
        · exact ⟨(hsame_up b hbU).mpr hmem.1, hl2 ▸ hmem.2⟩
        · exact ⟨(hsame_lo b hbU).mpr hmem.1, hl2 ▸ hmem.2⟩
        · exact ⟨(hsame_lo b hbU).mpr hmem.1, hl2 ▸ hmem.2⟩
      · apply kR_le_of_subset
        intro r hr
        rw [mem_redOutliers, W'.interior_region] at hr
        rw [mem_redOutliers, W.interior_region]
        refine ⟨hr.1, ?_⟩
        have hrU := Finset.mem_union_right B hr.1
        cases hd : W.dir <;>
          simp only [W', hd, Set.mem_inter_iff] at hr ⊢
        · exact ⟨(hsame_oup r hrU).mp hr.2.1, hl2 ▸ hr.2.2⟩
        · exact ⟨(hsame_oup r hrU).mp hr.2.1, hl2 ▸ hr.2.2⟩
        · exact ⟨(hsame_olo r hrU).mp hr.2.1, hl2 ▸ hr.2.2⟩
        · exact ⟨(hsame_olo r hrU).mp hr.2.1, hl2 ▸ hr.2.2⟩

/-! ### Section 2: 1D Interval Complements and 2D Orthogonal Complement Products -/

/-- Decides whether an `Interval1D` is empty in `O(1)` operations. -/
noncomputable def Interval1D.isEmptyBool (I : Interval1D) : Bool :=
  match I.lo, I.hi with
  | .negInf, _ => false
  | _, .posInf => false
  | .openGt a, .openLt b => decProp (b ≤ a)
  | .openGt a, .closedLe b => decProp (b ≤ a)
  | .closedGe a, .openLt b => decProp (b ≤ a)
  | .closedGe a, .closedLe b => decProp (b < a)

/-- Specification of `Interval1D.isEmptyBool`. -/
theorem Interval1D.isEmptyBool_eq_true_iff (I : Interval1D) :
    I.isEmptyBool = true ↔ ∀ x : ℝ, ¬ I.mem x := by
  cases hlo : I.lo <;> cases hhi : I.hi <;>
    simp only [Interval1D.isEmptyBool, Interval1D.mem_iff, hlo, hhi, LowerBound1D.sat_negInf,
      LowerBound1D.sat_openGt, LowerBound1D.sat_closedGe, UpperBound1D.sat_posInf,
      UpperBound1D.sat_openLt, UpperBound1D.sat_closedLe, decProp_eq_true, Bool.false_eq_true,
      false_iff, not_forall, not_not]
  · exact ⟨0, trivial, trivial⟩
  · rename_i b; exact ⟨b - 1, trivial, by linarith⟩
  · rename_i b; exact ⟨b, trivial, le_rfl⟩
  · rename_i a; exact ⟨a + 1, by linarith, trivial⟩
  · rename_i a b
    constructor
    · intro h x ⟨h1, h2⟩; linarith
    · intro hall; by_contra hlt; push Not at hlt
      exact hall ((a + b) / 2) ⟨by linarith, by linarith⟩
  · rename_i a b
    constructor
    · intro h x ⟨h1, h2⟩; linarith
    · intro hall; by_contra hlt; push Not at hlt
      exact hall b ⟨hlt, le_rfl⟩
  · rename_i a; exact ⟨a, le_rfl, trivial⟩
  · rename_i a b
    constructor
    · intro h x ⟨h1, h2⟩; linarith
    · intro hall; by_contra hlt; push Not at hlt
      exact hall a ⟨le_rfl, hlt⟩
  · rename_i a b
    constructor
    · intro h x ⟨h1, h2⟩; linarith
    · intro hall; by_contra hle; push Not at hle
      exact hall a ⟨le_rfl, hle⟩

/-- Complement of a 1D interval as a pairwise-disjoint list of at most 2 `Interval1D`s. -/
noncomputable def intervalCompl (I : Interval1D) : List Interval1D :=
  if I.isEmptyBool then
    [Interval1D.univ]
  else
    let loPart : List Interval1D := match I.lo with
      | .negInf => []
      | .openGt a => [⟨.negInf, .closedLe a⟩]
      | .closedGe a => [⟨.negInf, .openLt a⟩]
    let hiPart : List Interval1D := match I.hi with
      | .posInf => []
      | .openLt b => [⟨.closedGe b, .posInf⟩]
      | .closedLe b => [⟨.openGt b, .posInf⟩]
    loPart ++ hiPart

/-- `intervalCompl I` has at most 2 intervals. -/
theorem intervalCompl_length_le (I : Interval1D) : (intervalCompl I).length ≤ 2 := by
  unfold intervalCompl
  split_ifs
  · simp
  · cases I.lo <;> cases I.hi <;> simp

/-- Exact membership characterization of `intervalCompl I`. -/
theorem mem_intervalCompl_iff (I : Interval1D) (x : ℝ) :
    (∃ J ∈ intervalCompl I, J.mem x) ↔ ¬ I.mem x := by
  unfold intervalCompl
  by_cases hemp : I.isEmptyBool = true
  · simp only [hemp, ↓reduceIte, List.mem_singleton, exists_eq_left, Interval1D.mem_univ, true_iff]
    exact (Interval1D.isEmptyBool_eq_true_iff I).mp hemp x
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.mem_append, or_and_right, exists_or]
    have hlo : (∃ J ∈ match I.lo with
        | .negInf => ([] : List Interval1D)
        | .openGt a => [⟨.negInf, .closedLe a⟩]
        | .closedGe a => [⟨.negInf, .openLt a⟩], J.mem x) ↔ ¬ I.lo.sat x := by
      cases I.lo <;> simp [Interval1D.mem_iff]
    have hhi : (∃ J ∈ match I.hi with
        | .posInf => ([] : List Interval1D)
        | .openLt b => [⟨.closedGe b, .posInf⟩]
        | .closedLe b => [⟨.openGt b, .posInf⟩], J.mem x) ↔ ¬ I.hi.sat x := by
      cases I.hi <;> simp [Interval1D.mem_iff]
    rw [hlo, hhi, Interval1D.mem_iff, not_and_or]

/-- The constituent intervals of `intervalCompl I` are pairwise disjoint. -/
theorem intervalCompl_pairwiseDisjoint (I : Interval1D) :
    (intervalCompl I).Pairwise (fun J₁ J₂ ↦ ∀ x : ℝ, ¬ (J₁.mem x ∧ J₂.mem x)) := by
  unfold intervalCompl
  by_cases hemp : I.isEmptyBool = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hne : ∃ x₀ : ℝ, I.mem x₀ := by
      by_contra hall; push Not at hall
      exact hemp ((Interval1D.isEmptyBool_eq_true_iff I).mpr hall)
    obtain ⟨x₀, hlo0, hhi0⟩ := hne
    cases hlo : I.lo <;> cases hhi : I.hi <;>
      simp only [hlo, hhi] at hlo0 hhi0 <;>
      first
      | exact List.Pairwise.nil
      | exact List.pairwise_singleton _ _
      | (apply List.pairwise_cons.mpr
         refine ⟨fun J hJ x ⟨h1, h2⟩ ↦ ?_, List.pairwise_singleton _ _⟩
         rw [List.mem_singleton.mp hJ] at h2
         simp only [Interval1D.mem_iff, LowerBound1D.sat_negInf, LowerBound1D.sat_openGt,
           LowerBound1D.sat_closedGe, UpperBound1D.sat_posInf, UpperBound1D.sat_openLt,
           UpperBound1D.sat_closedLe] at hlo0 hhi0 h1 h2
         linarith)

/-- Cartesian product `I₁ᶜ × I₂ᶜ` as a single `OrthoRegion` of at most 4 disjoint rectangles. -/
noncomputable def orthoComplProd (I₁ I₂ : Interval1D) : OrthoRegion where
  rects := (intervalCompl I₁).flatMap (fun J₁ ↦ (intervalCompl I₂).map (fun J₂ ↦ ⟨J₁, J₂⟩))
  pairwiseDisjoint := by
    have h1 := intervalCompl_pairwiseDisjoint I₁
    have h2 := intervalCompl_pairwiseDisjoint I₂
    generalize intervalCompl I₁ = L₁ at h1 ⊢
    induction h1 with
    | nil => simp
    | @cons J₁ rest hJ1 _ ih =>
      simp only [List.flatMap_cons]
      rw [List.pairwise_append]
      refine ⟨?_, ih, ?_⟩
      · rw [List.pairwise_map]
        exact h2.imp (fun {A B} hAB p ⟨hpA, hpB⟩ ↦ hAB p.2 ⟨hpA.2, hpB.2⟩)
      · intro R₁ hR₁ R₂ hR₂ p ⟨hp1, hp2⟩
        rcases List.mem_map.mp hR₁ with ⟨A, _, rfl⟩
        rcases List.mem_flatMap.mp hR₂ with ⟨J₁', hJ₁', hmem⟩
        rcases List.mem_map.mp hmem with ⟨B, _, rfl⟩
        exact hJ1 J₁' hJ₁' p.1 ⟨hp1.1, hp2.1⟩

/-- `orthoComplProd I₁ I₂` has at most 4 constituent rectangles. -/
theorem orthoComplProd_rects_length_le (I₁ I₂ : Interval1D) :
    (orthoComplProd I₁ I₂).rects.length ≤ 4 := by
  simp only [orthoComplProd, List.length_flatMap]
  have h1 := intervalCompl_length_le I₁
  have h2 := intervalCompl_length_le I₂
  have hsum : ∀ L₁ : List Interval1D,
      (L₁.map (fun J₁ ↦ ((intervalCompl I₂).map (fun J₂ ↦ (⟨J₁, J₂⟩ : AxisRect))).length)).sum ≤
      L₁.length * 2 := by
    intro L₁; induction L₁ with
    | nil => simp
    | cons J rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h2' : ((intervalCompl I₂).map (fun J₂ ↦ (⟨J, J₂⟩ : AxisRect))).length ≤ 2 := by
        rw [List.length_map]; exact h2
      have hadd := Nat.add_le_add h2' ih
      omega
  have := hsum (intervalCompl I₁)
  nlinarith

/-- Membership in `orthoComplProd I₁ I₂` holds iff `p.1 ∉ I₁` and `p.2 ∉ I₂`. -/
theorem mem_orthoComplProd_iff (I₁ I₂ : Interval1D) (p : ℝ × ℝ) :
    (orthoComplProd I₁ I₂).mem p ↔ ¬ I₁.mem p.1 ∧ ¬ I₂.mem p.2 := by
  simp only [OrthoRegion.mem_iff, orthoComplProd, List.mem_flatMap, List.mem_map, AxisRect.mem_iff]
  constructor
  · rintro ⟨_, ⟨J₁, hJ₁, J₂, hJ₂, rfl⟩, hp1, hp2⟩
    exact ⟨(mem_intervalCompl_iff I₁ p.1).mp ⟨J₁, hJ₁, hp1⟩,
      (mem_intervalCompl_iff I₂ p.2).mp ⟨J₂, hJ₂, hp2⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨J₁, hJ₁, hp1⟩ := (mem_intervalCompl_iff I₁ p.1).mpr h1
    obtain ⟨J₂, hJ₂, hp2⟩ := (mem_intervalCompl_iff I₂ p.2).mpr h2
    exact ⟨⟨J₁, J₂⟩, ⟨J₁, hJ₁, J₂, hJ₂, rfl⟩, hp1, hp2⟩

/-- Zips two lists of 1D intervals into their orthogonal complement products in `O(m)` ticks. -/
noncomputable def buildOrthoRegionsM :
    List Interval1D → List Interval1D → TimeM ℕ (List OrthoRegion)
  | I₁ :: rest₁, I₂ :: rest₂ => do
    tick1
    let tail ← buildOrthoRegionsM rest₁ rest₂
    pure (orthoComplProd I₁ I₂ :: tail)
  | _, _ => pure []

private lemma ret_buildOrthoRegionsM (l₁ l₂ : List Interval1D) :
    (buildOrthoRegionsM l₁ l₂).ret = List.zipWith orthoComplProd l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [buildOrthoRegionsM]
  | cons a rest ih =>
    cases l₂ with
    | nil => simp [buildOrthoRegionsM]
    | cons b rest₂ => simp [buildOrthoRegionsM, ih]

/-- Every element of `List.zipWith orthoComplProd l₁ l₂` has at most 4 constituent rectangles. -/
theorem orthoComplProd_zipWith_rects_le (l₁ l₂ : List Interval1D) :
    ∀ O ∈ List.zipWith orthoComplProd l₁ l₂, O.rects.length ≤ 4 := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a rest ih =>
    cases l₂ with
    | nil => simp
    | cons b rest₂ =>
      intro O hO
      simp only [List.zipWith_cons_cons, List.mem_cons] at hO
      rcases hO with rfl | hmem
      · exact orthoComplProd_rects_length_le a b
      · exact ih rest₂ O hmem

/-- `ret_buildOrthoRegionsM` exposed for sibling modules. -/
theorem ret_buildOrthoRegionsM_eq (l₁ l₂ : List Interval1D) :
    (buildOrthoRegionsM l₁ l₂).ret = List.zipWith orthoComplProd l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [buildOrthoRegionsM]
  | cons a rest ih =>
    cases l₂ with
    | nil => simp [buildOrthoRegionsM]
    | cons b rest₂ => simp [buildOrthoRegionsM, ih]

/-- Time bound of `buildOrthoRegionsM`. -/
theorem time_buildOrthoRegionsM_le' (l₁ l₂ : List Interval1D) :
    (buildOrthoRegionsM l₁ l₂).time ≤ l₁.length := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [buildOrthoRegionsM]
  | cons a rest ih =>
    cases l₂ with
    | nil => simp [buildOrthoRegionsM]
    | cons b rest₂ =>
      simp only [buildOrthoRegionsM, TimeM.time_bind, time_tick1, TimeM.time_pure,
        add_zero, List.length_cons]
      have := ih rest₂; omega

private lemma time_buildOrthoRegionsM_le (l₁ l₂ : List Interval1D) :
    (buildOrthoRegionsM l₁ l₂).time ≤ l₁.length := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [buildOrthoRegionsM]
  | cons a rest ih =>
    cases l₂ with
    | nil => simp [buildOrthoRegionsM]
    | cons b rest₂ =>
      simp only [buildOrthoRegionsM, TimeM.time_bind, time_tick1, TimeM.time_pure,
        add_zero, List.length_cons]
      have := ih rest₂; omega

/-- Evaluates `orthoPly regions p` in `O(|regions|)` ticks (assuming each region has `≤ 4`
rectangles). -/
noncomputable def orthoPlyEvalM : List OrthoRegion → ℝ × ℝ → TimeM ℕ ℕ
  | [], _ => pure 0
  | O :: rest, p => do
    tick1
    let c ← orthoPlyEvalM rest p
    pure ((if decProp (O.mem p) then 1 else 0) + c)

theorem ret_orthoPlyEvalM (regions : List OrthoRegion) (p : ℝ × ℝ) :
    (orthoPlyEvalM regions p).ret = orthoPly regions p := by
  induction regions with
  | nil => simp [orthoPlyEvalM]
  | cons O rest ih => simp [orthoPlyEvalM, ih]

theorem time_orthoPlyEvalM (regions : List OrthoRegion) (p : ℝ × ℝ) :
    (orthoPlyEvalM regions p).time = regions.length := by
  induction regions with
  | nil => simp [orthoPlyEvalM]
  | cons O rest ih => simp [orthoPlyEvalM, ih]; omega

/-- Computes `min cur (min_{e ∈ es, e ≠ p₀} |e - p₀|)` in `|es|` ticks. -/
noncomputable def minPosDistM (p₀ : ℝ) : List ℝ → ℝ → TimeM ℕ ℝ
  | [], cur => pure cur
  | e :: rest, cur => do
    tick1
    let cur' := if e = p₀ then cur else min cur |e - p₀|
    minPosDistM p₀ rest cur'

private lemma time_minPosDistM (p₀ : ℝ) (es : List ℝ) (cur : ℝ) :
    (minPosDistM p₀ es cur).time = es.length := by
  induction es generalizing cur with
  | nil => simp [minPosDistM]
  | cons e rest ih => simp [minPosDistM, ih]; omega

private lemma spec_minPosDistM (p₀ : ℝ) (es : List ℝ) (cur : ℝ) (hcur : 0 < cur) :
    0 < (minPosDistM p₀ es cur).ret ∧
    (minPosDistM p₀ es cur).ret ≤ cur ∧
    ∀ e ∈ es, e ≠ p₀ → (minPosDistM p₀ es cur).ret ≤ |e - p₀| := by
  induction es generalizing cur with
  | nil => simp [minPosDistM, hcur]
  | cons e rest ih =>
    simp only [minPosDistM, TimeM.ret_bind]
    let cur' := if e = p₀ then cur else min cur |e - p₀|
    have hcur' : 0 < cur' := by
      dsimp only [cur']; split_ifs with he
      · exact hcur
      · exact lt_min hcur (abs_pos.mpr (sub_ne_zero.mpr he))
    have hcur'_le : cur' ≤ cur := by
      dsimp only [cur']; split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    obtain ⟨hpos, hle, hall⟩ := ih cur' hcur'
    refine ⟨hpos, le_trans hle hcur'_le, fun e' he' hne ↦ ?_⟩
    rcases List.mem_cons.mp he' with rfl | hmem
    · have hle' : cur' ≤ |e' - p₀| := by
        dsimp only [cur']; simp only [hne, ↓reduceIte]; exact min_le_right _ _
      exact le_trans hle hle'
    · exact hall e' hmem hne

/-- Computes `max_{p ∈ ps} p.1 + 1` in `|ps|` ticks (for the empty-`B` sideways base case). -/
private noncomputable def maxXPlusOneM : List (ℝ × ℝ) → ℝ → TimeM ℕ ℝ
  | [], cur => pure cur
  | p :: rest, cur => do
    tick1
    maxXPlusOneM rest (max cur (p.1 + 1))

private lemma time_maxXPlusOneM (ps : List (ℝ × ℝ)) (cur : ℝ) :
    (maxXPlusOneM ps cur).time = ps.length := by
  induction ps generalizing cur with
  | nil => simp [maxXPlusOneM]
  | cons p rest ih => simp [maxXPlusOneM, ih]; omega

private lemma lt_ret_maxXPlusOneM (ps : List (ℝ × ℝ)) (cur : ℝ) :
    cur ≤ (maxXPlusOneM ps cur).ret ∧ ∀ p ∈ ps, p.1 < (maxXPlusOneM ps cur).ret := by
  induction ps generalizing cur with
  | nil => simp [maxXPlusOneM]
  | cons p rest ih =>
    simp only [maxXPlusOneM, TimeM.ret_bind]
    have ⟨hge, hall⟩ := ih (max cur (p.1 + 1))
    refine ⟨le_trans (le_max_left _ _) hge, fun q hq ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hmem
    · linarith [le_max_right cur (q.1 + 1)]
    · exact hall q hmem

/-! ### Section 3: Off-Diagonal Perturbation Lemma for Sideways Wedges -/

private lemma interval_mem_of_right_germ {I : Interval1D} {p₀ δ : ℝ} (hδ : 0 < δ)
    (hlo : match I.lo with
      | .negInf => True | .openGt a => a = p₀ ∨ δ < |a - p₀|
      | .closedGe a => a = p₀ ∨ δ < |a - p₀|)
    (hhi : match I.hi with
      | .posInf => True | .openLt b => b = p₀ ∨ δ < |b - p₀|
      | .closedLe b => b = p₀ ∨ δ < |b - p₀|)
    (hgerm : ∃ η > 0, ∀ t, 0 < t → t < η → I.mem (p₀ + t)) :
    I.mem (p₀ + δ) := by
  obtain ⟨η, hη, ht⟩ := hgerm
  set t := min (η / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hη) (half_pos hδ)
  have ht_lt_η : t < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨h1, h2⟩ := ht t ht_pos ht_lt_η
  have _ := hlo
  rcases I with ⟨lo, hi⟩
  dsimp only at hlo hhi
  simp only [Interval1D.mem_iff] at h1 h2 ⊢
  constructor
  · cases lo <;> simp only [LowerBound1D.sat_negInf, LowerBound1D.sat_openGt,
      LowerBound1D.sat_closedGe] at h1 ⊢ <;> linarith
  · cases hi with
    | posInf => trivial
    | openLt b =>
      dsimp only at hhi; simp only [UpperBound1D.sat_openLt] at h2 ⊢
      rcases hhi with rfl | hlt
      · linarith
      · rw [abs_of_pos (by linarith : 0 < b - p₀)] at hlt; linarith
    | closedLe b =>
      dsimp only at hhi; simp only [UpperBound1D.sat_closedLe] at h2 ⊢
      rcases hhi with rfl | hlt
      · linarith
      · rw [abs_of_pos (by linarith : 0 < b - p₀)] at hlt; linarith

private lemma interval_mem_of_left_germ {I : Interval1D} {p₀ δ : ℝ} (hδ : 0 < δ)
    (hlo : match I.lo with
      | .negInf => True | .openGt a => a = p₀ ∨ δ < |a - p₀|
      | .closedGe a => a = p₀ ∨ δ < |a - p₀|)
    (hhi : match I.hi with
      | .posInf => True | .openLt b => b = p₀ ∨ δ < |b - p₀|
      | .closedLe b => b = p₀ ∨ δ < |b - p₀|)
    (hgerm : ∃ η > 0, ∀ t, 0 < t → t < η → I.mem (p₀ - t)) :
    I.mem (p₀ - δ) := by
  obtain ⟨η, hη, ht⟩ := hgerm
  set t := min (η / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hη) (half_pos hδ)
  have ht_lt_η : t < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨h1, h2⟩ := ht t ht_pos ht_lt_η
  have _ := hhi
  rcases I with ⟨lo, hi⟩
  dsimp only at hlo hhi
  simp only [Interval1D.mem_iff] at h1 h2 ⊢
  constructor
  · cases lo with
    | negInf => trivial
    | openGt a =>
      dsimp only at hlo; simp only [LowerBound1D.sat_openGt] at h1 ⊢
      rcases hlo with rfl | hlt
      · linarith
      · rw [abs_of_neg (by linarith : a - p₀ < 0)] at hlt; linarith
    | closedGe a =>
      dsimp only at hlo; simp only [LowerBound1D.sat_closedGe] at h1 ⊢
      rcases hlo with rfl | hlt
      · linarith
      · rw [abs_of_neg (by linarith : a - p₀ < 0)] at hlt; linarith
  · cases hi <;> simp only [UpperBound1D.sat_posInf, UpperBound1D.sat_openLt,
      UpperBound1D.sat_closedLe] at h2 ⊢ <;> linarith

private def endpointsFarFrom (I : Interval1D) (p₀ δ : ℝ) : Prop :=
  (match I.lo with
    | .negInf => True
    | .openGt a => a = p₀ ∨ δ < |a - p₀|
    | .closedGe a => a = p₀ ∨ δ < |a - p₀|) ∧
  (match I.hi with
    | .posInf => True
    | .openLt b => b = p₀ ∨ δ < |b - p₀|
    | .closedLe b => b = p₀ ∨ δ < |b - p₀|)

/-- Under `GeneralPosition`, at any `p₀ : ℝ`, moving slightly right (`+δ`) or slightly left (`-δ`)
preserves `U(B*)(p₀) ≤ r*(p₀)` for every `r ∈ R`. -/
private lemma exists_sideways_perturbation {B R : List (ℝ × ℝ)}
    (hB_ne : B ≠ []) (hgp : GeneralPosition B.toFinset R.toFinset)
    {envU : UpperEnv} (hvU : envU.Valid)
    (hmaxU : ∀ x, listMaxAff envU.lines.toList x = listMaxAff (B.map (fun p ↦ (p.1, -p.2))) x)
    (p₀ δ : ℝ) (hδ : 0 < δ)
    (hδ_lt : ∀ r ∈ R, endpointsFarFrom (lineAboveUpperEnvM envU (r.1, -r.2)).ret p₀ δ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ r ∈ R, (lineAboveUpperEnvM envU (r.1, -r.2)).ret.mem p₀ →
        (lineAboveUpperEnvM envU (r.1, -r.2)).ret.mem (p₀ + s * δ) := by
  let bDual := B.map (fun p ↦ (p.1, -p.2))
  have hbDual_ne : bDual ≠ [] := by simp [bDual, hB_ne]
  -- Pick `b₀ ∈ B` attaining `listMaxAff bDual p₀`.
  obtain ⟨l₀, hl₀_mem, hl₀_eq⟩ := exists_mem_listMaxAff hbDual_ne p₀
  obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hl₀_mem
  have hb₀_val : dualEval b₀ p₀ = listMaxAff bDual p₀ := by
    simp only [affEval_eq_mul_add, dualEval_eq_mul_sub] at hl₀_eq ⊢; linarith
  have hstrict_germ : ∀ r ∈ R, listMaxAff bDual p₀ < dualEval r p₀ →
      ∀ s : ℝ, (s = 1 ∨ s = -1) →
        ∃ η > 0, ∀ t, 0 < t → t < η →
          (lineAboveUpperEnvM envU (r.1, -r.2)).ret.mem (p₀ + s * t) := by
    intro r _ hlt s hs
    let gap := dualEval r p₀ - listMaxAff bDual p₀
    have hgap : 0 < gap := sub_pos.mpr hlt
    let slopeSum : ℝ := 1 + B.toFinset.sum (fun b ↦ |b.1 - r.1|)
    have hsl_pos : 0 < slopeSum := by
      have : 0 ≤ B.toFinset.sum (fun b ↦ |b.1 - r.1|) := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
      linarith
    refine ⟨gap / slopeSum, div_pos hgap hsl_pos, fun t ht_pos ht_lt ↦ ?_⟩
    rw [lineAboveUpperEnvM_spec hvU, hmaxU]
    rw [listMaxAff_le_iff hbDual_ne]
    intro l hl
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
    have hb_le : dualEval b p₀ ≤ listMaxAff bDual p₀ := by
      have := le_listMaxAff (ls := bDual) (List.mem_map.mpr ⟨b, hb, rfl⟩) p₀
      simp only [affEval_eq_mul_add, dualEval_eq_mul_sub] at this ⊢; linarith
    have hsl_le : |b.1 - r.1| ≤ slopeSum := by
      have h1 : |b.1 - r.1| ≤ B.toFinset.sum (fun q ↦ |q.1 - r.1|) :=
        Finset.single_le_sum (f := fun q ↦ |q.1 - r.1|) (fun _ _ ↦ abs_nonneg _)
          (List.mem_toFinset.mpr hb)
      linarith
    have hmul : t * slopeSum < gap := (lt_div_iff₀ hsl_pos).mp ht_lt
    have habs_s : s * (b.1 - r.1) ≤ |b.1 - r.1| := by
      rcases hs with rfl | rfl
      · simpa using le_abs_self (b.1 - r.1)
      · simpa using neg_le_abs (b.1 - r.1)
    have hdiff : affEval (b.1, -b.2) (p₀ + s * t) - affEval (r.1, -r.2) (p₀ + s * t) =
        (dualEval b p₀ - dualEval r p₀) + t * (s * (b.1 - r.1)) := by
      simp only [affEval_eq_mul_add, dualEval_eq_mul_sub]; ring
    nlinarith
  by_cases hhit : ∃ r ∈ R, dualEval r p₀ = listMaxAff bDual p₀
  · obtain ⟨r₀, hr₀, hr₀_eq⟩ := hhit
    have hbr_ne : b₀ ≠ r₀ := fun h ↦
      Finset.disjoint_left.mp hgp.disjoint (List.mem_toFinset.mpr hb₀)
        (h ▸ List.mem_toFinset.mpr hr₀)
    have hbr_x : b₀.1 ≠ r₀.1 :=
      hgp.distinctX b₀ (Finset.mem_union_left _ (List.mem_toFinset.mpr hb₀))
        r₀ (Finset.mem_union_right _ (List.mem_toFinset.mpr hr₀)) hbr_ne
    let s : ℝ := if b₀.1 < r₀.1 then 1 else -1
    have hs : s = 1 ∨ s = -1 := by dsimp only [s]; split_ifs <;> simp
    have hs_pos : 0 < s * (r₀.1 - b₀.1) := by
      dsimp only [s]; split_ifs with hlt
      · linarith
      · have : r₀.1 < b₀.1 := lt_of_le_of_ne (not_lt.mp hlt) hbr_x.symm; linarith
    refine ⟨s, hs, fun r hr hmem ↦ ?_⟩
    rw [lineAboveUpperEnvM_spec hvU, hmaxU] at hmem
    have hr_ge : listMaxAff bDual p₀ ≤ dualEval r p₀ := by
      simp only [affEval_eq_mul_add, dualEval_eq_mul_sub] at hmem ⊢; linarith
    by_cases hreq : r = r₀
    · subst hreq
      -- For every `b ∈ B`, `b ≠ b₀ → dualEval b p₀ < listMaxAff bDual p₀`!
      let B_other := B.toFinset.filter (fun b ↦ decProp (b ≠ b₀))
      have hb_strict : ∀ b ∈ B_other, dualEval b p₀ < dualEval r p₀ := fun b hb ↦ by
        have hbB := (Finset.mem_filter.mp hb).1
        have hne : b ≠ b₀ := (decProp_eq_true _).mp (Finset.mem_filter.mp hb).2
        have hle : dualEval b p₀ ≤ dualEval r p₀ := by
          rw [hr₀_eq]
          have := le_listMaxAff (ls := bDual)
            (List.mem_map.mpr ⟨b, List.mem_toFinset.mp hbB, rfl⟩) p₀
          simp only [affEval_eq_mul_add, dualEval_eq_mul_sub] at this ⊢; linarith
        apply lt_of_le_of_ne hle
        intro heq
        exact hgp.not_three_dual_concurrent
          (Finset.mem_union_left _ (List.mem_toFinset.mpr hb₀))
          (Finset.mem_union_right _ (List.mem_toFinset.mpr hr₀))
          (Finset.mem_union_left _ hbB)
          hbr_ne hne.symm
          (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hbB (h ▸ List.mem_toFinset.mpr hr₀))
          (p₀, listMaxAff bDual p₀) ⟨hb₀_val, hr₀_eq, heq.trans hr₀_eq⟩
      let gapMin : ℝ :=
        if hne : B_other.Nonempty then
          (B_other.image (fun b ↦ dualEval r p₀ - dualEval b p₀)).min' (hne.image _)
        else 1
      have hgapMin_pos : 0 < gapMin := by
        dsimp only [gapMin]; split_ifs with hne
        · obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp
            (Finset.min'_mem (B_other.image (fun b ↦ dualEval r p₀ - dualEval b p₀)) (hne.image _))
          rw [← hbeq]; linarith [hb_strict b hb]
        · norm_num
      let slopeSum : ℝ := 1 + B.toFinset.sum (fun b ↦ |b.1 - r.1|)
      have hsl_pos : 0 < slopeSum := by
        have : 0 ≤ B.toFinset.sum (fun b ↦ |b.1 - r.1|) :=
          Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
        linarith
      have hgerm : ∃ η > 0, ∀ t, 0 < t → t < η →
          (lineAboveUpperEnvM envU (r.1, -r.2)).ret.mem (p₀ + s * t) := by
        refine ⟨gapMin / slopeSum, div_pos hgapMin_pos hsl_pos, fun t ht_pos ht_lt ↦ ?_⟩
        rw [lineAboveUpperEnvM_spec hvU, hmaxU, listMaxAff_le_iff hbDual_ne]
        intro l hl
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
        have hdiff : affEval (b.1, -b.2) (p₀ + s * t) - affEval (r.1, -r.2) (p₀ + s * t) =
            (dualEval b p₀ - dualEval r p₀) + t * (s * (b.1 - r.1)) := by
          simp only [affEval_eq_mul_add, dualEval_eq_mul_sub]; ring
        by_cases hbeq : b = b₀
        · subst hbeq
          have h0 : dualEval b p₀ - dualEval r p₀ = 0 := by linarith
          have hneg : s * (b.1 - r.1) < 0 := by linarith
          nlinarith
        · have hbm : b ∈ B_other := by simp [B_other, List.mem_toFinset.mpr hb, hbeq]
          have hne : B_other.Nonempty := ⟨b, hbm⟩
          have hgap_le : gapMin ≤ dualEval r p₀ - dualEval b p₀ := by
            dsimp only [gapMin]; simp only [hne, ↓reduceDIte]
            exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨b, hbm, rfl⟩)
          have hsl_le : |b.1 - r.1| ≤ slopeSum := by
            have h1 : |b.1 - r.1| ≤ B.toFinset.sum (fun q ↦ |q.1 - r.1|) :=
              Finset.single_le_sum (f := fun q ↦ |q.1 - r.1|) (fun _ _ ↦ abs_nonneg _)
                (List.mem_toFinset.mpr hb)
            linarith
          have hmul : t * slopeSum < gapMin := (lt_div_iff₀ hsl_pos).mp ht_lt
          have habs_s : s * (b.1 - r.1) ≤ |b.1 - r.1| := by
            rcases hs with h1 | h1
            · rw [h1, one_mul]; exact le_abs_self _
            · rw [h1]; simpa using neg_le_abs (b.1 - r.1)
          nlinarith
      rcases hs with hs1 | hs1
      · rw [hs1, one_mul]
        exact interval_mem_of_right_germ hδ (hδ_lt r hr).1 (hδ_lt r hr).2
          (by simpa [hs1] using hgerm)
      · rw [hs1, neg_one_mul, ← sub_eq_add_neg]
        exact interval_mem_of_left_germ hδ (hδ_lt r hr).1 (hδ_lt r hr).2
          (by simpa [hs1, sub_eq_add_neg] using hgerm)
    · have hlt : listMaxAff bDual p₀ < dualEval r p₀ := by
        apply lt_of_le_of_ne hr_ge
        intro heq
        exact hgp.not_three_dual_concurrent
          (Finset.mem_union_left _ (List.mem_toFinset.mpr hb₀))
          (Finset.mem_union_right _ (List.mem_toFinset.mpr hr₀))
          (Finset.mem_union_right _ (List.mem_toFinset.mpr hr))
          hbr_ne
          (fun h ↦ Finset.disjoint_left.mp hgp.disjoint (List.mem_toFinset.mpr hb₀)
            (h ▸ List.mem_toFinset.mpr hr))
          (Ne.symm hreq)
          (p₀, listMaxAff bDual p₀) ⟨hb₀_val, hr₀_eq, heq.symm⟩
      have hgerm := hstrict_germ r hr hlt s hs
      rcases hs with hs1 | hs1
      · rw [hs1, one_mul]
        exact interval_mem_of_right_germ hδ (hδ_lt r hr).1 (hδ_lt r hr).2
          (by simpa [hs1] using hgerm)
      · rw [hs1, neg_one_mul, ← sub_eq_add_neg]
        exact interval_mem_of_left_germ hδ (hδ_lt r hr).1 (hδ_lt r hr).2
          (by simpa [hs1, sub_eq_add_neg] using hgerm)
  · push Not at hhit
    refine ⟨1, Or.inl rfl, fun r hr hmem ↦ ?_⟩
    rw [lineAboveUpperEnvM_spec hvU, hmaxU] at hmem
    have hr_ge : listMaxAff bDual p₀ ≤ dualEval r p₀ := by
      simp only [affEval_eq_mul_add, dualEval_eq_mul_sub] at hmem ⊢; linarith
    have hlt : listMaxAff bDual p₀ < dualEval r p₀ := lt_of_le_of_ne hr_ge (Ne.symm (hhit r hr))
    have hgerm := hstrict_germ r hr hlt 1 (Or.inl rfl)
    rw [one_mul]
    exact interval_mem_of_right_germ hδ (hδ_lt r hr).1 (hδ_lt r hr).2 (by simpa using hgerm)

/-! ### Section 4: Theorem 6.2 (`East` / `West` Single Wedge with Red Outliers) -/

private noncomputable def mkSidewaysWedge (p q yU yLNeg : ℝ) : SingleWedge :=
  if hlt : p < q then
    ⟨primalLine (p, yU), primalLine (q, -yLNeg), WithBot.coe_lt_coe.mpr hlt, .east⟩
  else if hgt : q < p then
    ⟨primalLine (q, -yLNeg), primalLine (p, yU), WithBot.coe_lt_coe.mpr hgt, .west⟩
  else
    ⟨primalLine (p, yU), primalLine (p + 1, -yLNeg), WithBot.coe_lt_coe.mpr (by linarith), .east⟩

private lemma mkSidewaysWedge_spec {p q yU yLNeg : ℝ} (hpq : p ≠ q) :
    let W := mkSidewaysWedge p q yU yLNeg
    (W.dir = .east ∨ W.dir = .west) ∧
    W.region = (primalLine (p, yU)).upperHalf ∩ (primalLine (q, -yLNeg)).lowerHalf ∧
    interior W.region =
      (primalLine (p, yU)).openUpperHalf ∩ (primalLine (q, -yLNeg)).openLowerHalf := by
  unfold mkSidewaysWedge
  dsimp only
  split_ifs with hlt hgt
  · refine ⟨Or.inl rfl, rfl, ?_⟩
    rw [SingleWedge.interior_region]
  · refine ⟨Or.inr rfl, ?_, ?_⟩
    · rw [SingleWedge.region_of_west rfl]; simp [westRegion_eq_inter, Set.inter_comm]
    · rw [SingleWedge.interior_region]; simp [Set.inter_comm]
  · exact absurd (le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)) hpq

private noncomputable def choosePFinalM (intsU : List Interval1D) (regions : List OrthoRegion)
    (p₀ q₀ : ℝ) : TimeM ℕ ℝ :=
  if p₀ ≠ q₀ then
    pure p₀
  else do
    let eps ← extractEndpoints1DM intsU
    let dMin ← minPosDistM p₀ eps 2
    let δ := dMin / 2
    let cPlus ← orthoPlyEvalM regions (p₀ + δ, q₀)
    let cMinus ← orthoPlyEvalM regions (p₀ - δ, q₀)
    tick1
    if cPlus ≤ cMinus then pure (p₀ + δ) else pure (p₀ - δ)

/-- Algorithm for **Theorem 6.2** (`thm:single_sideways_wedge`, `main.tex:759-762`): constructs an
`East` or `West` single wedge containing all points of `B` and minimizing red outliers `k_R` in
`O(n log n)` time. -/
noncomputable def singleSidewaysWedgeRedM (B R : List (ℝ × ℝ)) : TimeM ℕ SingleWedge :=
  match B with
  | [] => do
    let xTop ← maxXPlusOneM R 0
    pure ⟨.nonVert (-1) xTop, .nonVert 1 (-xTop), WithBot.coe_lt_coe.mpr (by norm_num), .east⟩
  | _ :: _ => do
    let bDual ← dualLinesM B
    let envU ← buildUpperEnvM bDual
    let rDual ← dualLinesM R
    let intsU ← queryLinesAboveEnvM envU rDual
    let bRefl ← reflectedDualLinesM B
    let envL ← buildUpperEnvM bRefl
    let rRefl ← reflectedDualLinesM R
    let intsL ← queryLinesAboveEnvM envL rRefl
    let regions ← buildOrthoRegionsM intsU intsL
    let res ← orthoPly2DSweepM regions
    let p₀ := res.minPoint.1
    let q₀ := res.minPoint.2
    let pFinal ← choosePFinalM intsU regions p₀ q₀
    let yU ← envU.evalM pFinal
    let yLNeg ← envL.evalM q₀
    tick1
    pure (mkSidewaysWedge pFinal q₀ yU yLNeg)

theorem orthoPly_zip_eq_card_filter {R : List (ℝ × ℝ)} (hnd : R.Nodup)
    (f g : ℝ × ℝ → Interval1D) (p : ℝ × ℝ) :
    orthoPly (List.zipWith orthoComplProd (R.map f) (R.map g)) p =
      (R.toFinset.filter (fun r ↦ decProp (¬ (f r).mem p.1 ∧ ¬ (g r).mem p.2))).card := by
  induction R with
  | nil => simp
  | cons r rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.zipWith_cons_cons, orthoPly_cons, mem_orthoComplProd_iff,
      List.toFinset_cons, Finset.filter_insert]
    have hnot : r ∉ rest.toFinset.filter
        (fun q ↦ decProp (¬ (f q).mem p.1 ∧ ¬ (g q).mem p.2)) := by
      simp [hnd.1]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem hnot, ih hnd.2]; omega
    · rw [ih hnd.2]; omega

/-- **Theorem 6.2 (`thm:single_sideways_wedge`, `main.tex:759-762`)**: Given `B, R ⊂ ℝ²` in
general position with `|B|, |R| ≤ n`, `singleSidewaysWedgeRedM B R` computes an `East` or `West`
single wedge containing all points of `B` (`kB = 0`) and minimizing red outliers `kR` in
`O(n log n)` time. -/
theorem thm_single_sideways_wedge :
    ∃ C : ℕ, ∀ (n : ℕ) (B R : List (ℝ × ℝ)),
      B.Nodup → R.Nodup → B.length ≤ n → R.length ≤ n →
      GeneralPosition B.toFinset R.toFinset →
      let res := singleSidewaysWedgeRedM B R
      (res.ret.dir = .east ∨ res.ret.dir = .west) ∧
      kB B.toFinset res.ret.region = 0 ∧
      (∀ W : SingleWedge, (W.dir = .east ∨ W.dir = .west) →
        kB B.toFinset W.region = 0 →
        kR R.toFinset res.ret.region ≤ kR R.toFinset W.region) ∧
      res.time ≤ C * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by
  obtain ⟨Cply, hCply⟩ := lem_minimum_ply 4
  refine ⟨Cply + 120, fun n B R _ hRnd hBn hRn hgp ↦ ?_⟩
  cases B with
  | nil =>
    simp only [singleSidewaysWedgeRedM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_pure, add_zero]
    set xTop := (maxXPlusOneM R 0).ret
    have hlt_x := (lt_ret_maxXPlusOneM R 0).2
    let W0 : SingleWedge :=
      ⟨.nonVert (-1) xTop, .nonVert 1 (-xTop), WithBot.coe_lt_coe.mpr (by norm_num), .east⟩
    have hkR0 : kR R.toFinset W0.region = 0 := by
      rw [kR_eq_zero_iff]
      intro r hr hmem
      rw [W0.interior_region] at hmem
      simp only [W0, Set.mem_inter_iff, Line.openUpperHalf_nonVert, Line.openLowerHalf_nonVert,
        Set.mem_ofPred_eq] at hmem
      have hr_lt := hlt_x r (List.mem_toFinset.mp hr)
      linarith
    have hkB0 : kB ([] : List (ℝ × ℝ)).toFinset W0.region = 0 := by
      rw [kB_eq_zero_iff_of_isClosed W0.isClosed_region]; intro b hb; simp at hb
    refine ⟨Or.inl trivial, hkB0, fun W _ _ ↦ by rw [hkR0]; exact Nat.zero_le _, ?_⟩
    rw [time_maxXPlusOneM]
    have hpos : 1 ≤ Nat.clog 2 (2 * n + 1) + 1 := Nat.succ_pos _
    calc R.length ≤ n := hRn
      _ ≤ (Cply + 120) * (n + 1) * 1 := by nlinarith
      _ ≤ (Cply + 120) * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := Nat.mul_le_mul_left _ hpos
  | cons b₀ bRest =>
    set B' : List (ℝ × ℝ) := b₀ :: bRest
    have hB'_ne : B' ≠ [] := List.cons_ne_nil _ _
    set bDual := (dualLinesM B').ret
    have hbDual_eq : bDual = B'.map (fun p ↦ (p.1, -p.2)) := ret_dualLinesM B'
    have hbDual_ne : bDual ≠ [] := by rw [hbDual_eq]; simp [B']
    set envU := (buildUpperEnvM bDual).ret
    have hvU : envU.Valid := (buildUpperEnvM_spec hbDual_ne).1
    have hmaxU : ∀ x, listMaxAff envU.lines.toList x = listMaxAff bDual x :=
      (buildUpperEnvM_spec hbDual_ne).2
    set rDual := (dualLinesM R).ret
    have hrDual_eq : rDual = R.map (fun p ↦ (p.1, -p.2)) := ret_dualLinesM R
    set intsU := (queryLinesAboveEnvM envU rDual).ret
    have hintsU_eq : intsU = R.map (fun r ↦ (lineAboveUpperEnvM envU (r.1, -r.2)).ret) := by
      dsimp only [intsU]; rw [ret_queryLinesAboveEnvM, hrDual_eq, List.map_map]; rfl
    set bRefl := (reflectedDualLinesM B').ret
    have hbRefl_eq : bRefl = B'.map (fun p ↦ (-p.1, p.2)) := ret_reflectedDualLinesM B'
    have hbRefl_ne : bRefl ≠ [] := by rw [hbRefl_eq]; simp [B']
    set envL := (buildUpperEnvM bRefl).ret
    have hvL : envL.Valid := (buildUpperEnvM_spec hbRefl_ne).1
    have hmaxL : ∀ x, listMaxAff envL.lines.toList x = listMaxAff bRefl x :=
      (buildUpperEnvM_spec hbRefl_ne).2
    set rRefl := (reflectedDualLinesM R).ret
    have hrRefl_eq : rRefl = R.map (fun p ↦ (-p.1, p.2)) := ret_reflectedDualLinesM R
    set intsL := (queryLinesAboveEnvM envL rRefl).ret
    have hintsL_eq : intsL = R.map (fun r ↦ (lineAboveUpperEnvM envL (-r.1, r.2)).ret) := by
      dsimp only [intsL]; rw [ret_queryLinesAboveEnvM, hrRefl_eq, List.map_map]; rfl
    set regions := (buildOrthoRegionsM intsU intsL).ret
    have hreg_eq : regions = List.zipWith orthoComplProd intsU intsL :=
      ret_buildOrthoRegionsM intsU intsL
    have hreg_len : regions.length ≤ n := by
      rw [hreg_eq, List.length_zipWith, hintsU_eq, hintsL_eq, List.length_map, List.length_map,
        min_self]; exact hRn
    have hreg_K : ∀ O ∈ regions, O.rects.length ≤ 4 := fun O hO ↦
      orthoComplProd_zipWith_rects_le _ _ O (hreg_eq ▸ hO)
    set res := (orthoPly2DSweepM regions).ret
    have hply_spec := hCply n regions hreg_len hreg_K
    set p₀ := res.minPoint.1
    set q₀ := res.minPoint.2
    let pFinalM : TimeM ℕ ℝ := choosePFinalM intsU regions p₀ q₀
    set pFinal := pFinalM.ret
    have hpFinal_props : pFinal ≠ q₀ ∧
      orthoPly regions (pFinal, q₀) ≤ orthoPly regions (p₀, q₀) := by
      dsimp only [pFinal, pFinalM, choosePFinalM]
      by_cases hne : p₀ ≠ q₀
      · simp [hne]
      · push Not at hne
        simp only [hne, ne_eq, not_true_eq_false, ↓reduceIte, TimeM.ret_bind]
        set eps := (extractEndpoints1DM intsU).ret
        set dMin := (minPosDistM q₀ eps 2).ret
        set δ := dMin / 2
        have hd_spec := spec_minPosDistM q₀ eps 2 (by norm_num)
        have hδ_pos : 0 < δ := half_pos hd_spec.1
        have hδ_lt : ∀ r ∈ R, endpointsFarFrom (lineAboveUpperEnvM envU (r.1, -r.2)).ret q₀ δ := by
          intro r hr
          have hImem : (lineAboveUpperEnvM envU (r.1, -r.2)).ret ∈ intsU := by
            rw [hintsU_eq]; exact List.mem_map.mpr ⟨r, hr, rfl⟩
          constructor
          · cases hlo : (lineAboveUpperEnvM envU (r.1, -r.2)).ret.lo
            · trivial
            · rename_i a
              have h1 := mem_extractEndpoints1DM_of_lo hImem (Or.inl hlo)
              by_cases heq : a = q₀
              · exact Or.inl heq
              · exact Or.inr (by dsimp only [δ]; linarith [hd_spec.2.2 a h1 heq, hd_spec.1])
            · rename_i a
              have h1 := mem_extractEndpoints1DM_of_lo hImem (Or.inr hlo)
              by_cases heq : a = q₀
              · exact Or.inl heq
              · exact Or.inr (by dsimp only [δ]; linarith [hd_spec.2.2 a h1 heq, hd_spec.1])
          · cases hhi : (lineAboveUpperEnvM envU (r.1, -r.2)).ret.hi
            · trivial
            · rename_i b
              have h2 := mem_extractEndpoints1DM_of_hi hImem (Or.inl hhi)
              by_cases heq : b = q₀
              · exact Or.inl heq
              · exact Or.inr (by dsimp only [δ]; linarith [hd_spec.2.2 b h2 heq, hd_spec.1])
            · rename_i b
              have h2 := mem_extractEndpoints1DM_of_hi hImem (Or.inr hhi)
              by_cases heq : b = q₀
              · exact Or.inl heq
              · exact Or.inr (by dsimp only [δ]; linarith [hd_spec.2.2 b h2 heq, hd_spec.1])
        obtain ⟨s, hs, hpres⟩ :=
          exists_sideways_perturbation hB'_ne hgp hvU
            (fun x ↦ by rw [hmaxU, hbDual_eq]) q₀ δ hδ_pos hδ_lt
        have hply_s : orthoPly regions (q₀ + s * δ, q₀) ≤ orthoPly regions (q₀, q₀) := by
          rw [hreg_eq, hintsU_eq, hintsL_eq,
            orthoPly_zip_eq_card_filter hRnd, orthoPly_zip_eq_card_filter hRnd]
          apply Finset.card_le_card
          intro r hr
          simp only [Finset.mem_filter, decProp_eq_true] at hr ⊢
          exact ⟨hr.1, fun h ↦ hr.2.1 (hpres r (List.mem_toFinset.mp hr.1) h), hr.2.2⟩
        simp only [ret_orthoPlyEvalM]
        split_ifs with hle
        · simp only [TimeM.ret_pure]
          refine ⟨by linarith, ?_⟩
          rcases hs with rfl | rfl
          · simpa using hply_s
          · have : orthoPly regions (q₀ - δ, q₀) ≤ orthoPly regions (q₀, q₀) := by
              simpa [sub_eq_add_neg] using hply_s
            omega
        · simp only [TimeM.ret_pure]
          refine ⟨by linarith, ?_⟩
          rcases hs with rfl | rfl
          · have : orthoPly regions (q₀ + δ, q₀) ≤ orthoPly regions (q₀, q₀) := by
              simpa using hply_s
            omega
          · simpa [sub_eq_add_neg] using hply_s
    set yU := (envU.evalM pFinal).ret
    have hyU_eq : yU = listMaxAff bDual pFinal := by dsimp only [yU]; rw [envU.evalM_ret hvU, hmaxU]
    set yLNeg := (envL.evalM q₀).ret
    have hyL_eq : yLNeg = listMaxAff bRefl q₀ := by
      dsimp only [yLNeg]; rw [envL.evalM_ret hvL, hmaxL]
    -- Check `Wopt` is either `East` or `West` with exact region `(pFinal, yU)⁺ ∩ (q₀, -yLNeg)⁻`!
    set Wopt := (singleSidewaysWedgeRedM B' R).ret
    have hWopt_eq : Wopt = mkSidewaysWedge pFinal q₀ yU yLNeg := by
      dsimp only [Wopt]
      change (singleSidewaysWedgeRedM (b₀ :: bRest) R).ret = _
      unfold singleSidewaysWedgeRedM
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      rfl
    have hWopt_dir_reg : (Wopt.dir = .east ∨ Wopt.dir = .west) ∧
        Wopt.region = (primalLine (pFinal, yU)).upperHalf ∩ (primalLine (q₀, -yLNeg)).lowerHalf ∧
        interior Wopt.region =
          (primalLine (pFinal, yU)).openUpperHalf ∩ (primalLine (q₀, -yLNeg)).openLowerHalf := by
      rw [hWopt_eq]; exact mkSidewaysWedge_spec hpFinal_props.1
    have hWopt_kB : kB B'.toFinset Wopt.region = 0 := by
      rw [kB_eq_zero_iff_of_isClosed Wopt.isClosed_region]
      intro b hb
      rw [hWopt_dir_reg.2.1, Set.mem_inter_iff, mem_primal_upperHalf_iff_dual,
        mem_primal_lowerHalf_iff_dual, hyU_eq, hyL_eq]
      have hbL := List.mem_toFinset.mp hb
      have h1 := le_listMaxAff (ls := bDual) (hbDual_eq ▸ List.mem_map.mpr ⟨b, hbL, rfl⟩) pFinal
      have h2 := le_listMaxAff (ls := bRefl) (hbRefl_eq ▸ List.mem_map.mpr ⟨b, hbL, rfl⟩) q₀
      simp only [affEval_eq_mul_add, dualEval_eq_mul_sub] at h1 h2 ⊢
      exact ⟨by linarith, by linarith⟩
    have hply_eq_kR : ∀ (p q : ℝ),
        orthoPly regions (p, q) =
          (R.toFinset.filter (fun r ↦ decProp (dualEval r p < listMaxAff bDual p ∧
            -listMaxAff bRefl q < dualEval r q))).card := by
      intro p q
      rw [hreg_eq, hintsU_eq, hintsL_eq, orthoPly_zip_eq_card_filter hRnd]
      congr 1; apply Finset.filter_congr; intro r _
      have heq : (¬ (lineAboveUpperEnvM envU (r.1, -r.2)).ret.mem p ∧
          ¬ (lineAboveUpperEnvM envL (-r.1, r.2)).ret.mem q) ↔
          (dualEval r p < listMaxAff bDual p ∧ -listMaxAff bRefl q < dualEval r q) := by
        rw [lineAboveUpperEnvM_spec hvU, lineAboveUpperEnvM_spec hvL, hmaxU, hmaxL]
        simp only [affEval_eq_mul_add, dualEval_eq_mul_sub, not_le, neg_mul]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases h : dualEval r p < listMaxAff bDual p ∧ -listMaxAff bRefl q < dualEval r q
      · simp [h, heq.mpr h]
      · simp [h, mt heq.mp h]
    have hWopt_kR : kR R.toFinset Wopt.region = orthoPly regions (pFinal, q₀) := by
      rw [hply_eq_kR, kR_eq_card]
      congr 1; ext r
      simp only [mem_redOutliers, Finset.mem_filter, decProp_eq_true, hWopt_dir_reg.2.2,
        Set.mem_inter_iff, mem_primal_openUpperHalf_iff_dual, mem_primal_openLowerHalf_iff_dual,
        hyU_eq, hyL_eq]
    refine ⟨hWopt_dir_reg.1, hWopt_kB, ?_, ?_⟩
    · intro W hWdir hWkB
      obtain ⟨Wnv, hnv1, hnv2, hdir_nv, hkB_nv, hkR_nv⟩ :=
        exists_nonVert_singleWedge_same_dir hgp.distinctX W
      have hBnv : kB B'.toFinset Wnv.region = 0 := by omega
      cases hl1 : Wnv.line1 with
      | vert _ => simp [hl1] at hnv1
      | nonVert a₁ c₁ =>
        cases hl2 : Wnv.line2 with
        | vert _ => simp [hl2] at hnv2
        | nonVert a₂ c₂ =>
          rw [kB_eq_zero_iff_of_isClosed Wnv.isClosed_region] at hBnv
          -- In BOTH `.east` (`ℓ₁⁺ ∩ ℓ₂⁻`) and `.west` (`ℓ₁⁻ ∩ ℓ₂⁺`), assign `(p, y₁)` to upper
          -- and `(q, y₂)` to lower!
          have hpair : ∃ p q y₁ y₂ : ℝ,
              listMaxAff bDual p ≤ y₁ ∧ listMaxAff bRefl q ≤ -y₂ ∧
              ∀ r ∈ R.toFinset, (dualEval r p < y₁ ∧ y₂ < dualEval r q) →
                r ∈ interior Wnv.region := by
            rcases hdir_nv ▸ hWdir with heast | hwest
            · refine ⟨a₁, a₂, -c₁, -c₂, ?_, ?_, ?_⟩
              · rw [listMaxAff_le_iff hbDual_ne]; intro l hl
                rw [hbDual_eq] at hl
                obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
                have hm := hBnv b (List.mem_toFinset.mpr hb)
                simp only [SingleWedge.region_of_east, heast, eastRegion_eq_inter, hl1,
                  Set.mem_inter_iff,
                  Line.upperHalf_nonVert, Set.mem_ofPred_eq, affEval_eq_mul_add] at hm ⊢; linarith
              · rw [listMaxAff_le_iff hbRefl_ne]; intro l hl
                rw [hbRefl_eq] at hl
                obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
                have hm := hBnv b (List.mem_toFinset.mpr hb)
                simp only [SingleWedge.region_of_east, heast, eastRegion_eq_inter, hl2,
                  Set.mem_inter_iff,
                  Line.lowerHalf_nonVert, Set.mem_ofPred_eq, affEval_eq_mul_add] at hm ⊢; linarith
              · intro r _ ⟨h1, h2⟩
                rw [Wnv.interior_region]
                simp only [heast, hl1, hl2, Set.mem_inter_iff, Line.openUpperHalf_nonVert,
                  Line.openLowerHalf_nonVert, Set.mem_ofPred_eq, dualEval_eq_mul_sub] at h1 h2 ⊢
                exact ⟨by linarith, by linarith⟩
            · refine ⟨a₂, a₁, -c₂, -c₁, ?_, ?_, ?_⟩
              · rw [listMaxAff_le_iff hbDual_ne]; intro l hl
                rw [hbDual_eq] at hl
                obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
                have hm := hBnv b (List.mem_toFinset.mpr hb)
                simp only [SingleWedge.region_of_west, hwest, westRegion_eq_inter, hl2,
                  Set.mem_inter_iff,
                  Line.upperHalf_nonVert, Set.mem_ofPred_eq, affEval_eq_mul_add] at hm ⊢; linarith
              · rw [listMaxAff_le_iff hbRefl_ne]; intro l hl
                rw [hbRefl_eq] at hl
                obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
                have hm := hBnv b (List.mem_toFinset.mpr hb)
                simp only [SingleWedge.region_of_west, hwest, westRegion_eq_inter, hl1,
                  Set.mem_inter_iff,
                  Line.lowerHalf_nonVert, Set.mem_ofPred_eq, affEval_eq_mul_add] at hm ⊢; linarith
              · intro r _ ⟨h1, h2⟩
                rw [Wnv.interior_region]
                simp only [hwest, hl1, hl2, Set.mem_inter_iff, Line.openUpperHalf_nonVert,
                  Line.openLowerHalf_nonVert, Set.mem_ofPred_eq, dualEval_eq_mul_sub] at h1 h2 ⊢
                exact ⟨by linarith, by linarith⟩
          obtain ⟨p, q, y₁, y₂, hUle, hLle, hsub_int⟩ := hpair
          have hcard_le : orthoPly regions (p, q) ≤ kR R.toFinset Wnv.region := by
            rw [hply_eq_kR, kR_eq_card]
            apply Finset.card_le_card
            intro r hr
            simp only [Finset.mem_filter, decProp_eq_true] at hr
            rw [mem_redOutliers]
            exact ⟨hr.1, hsub_int r hr.1 ⟨by linarith, by linarith⟩⟩
          have hmin_le : orthoPly regions (p₀, q₀) ≤ orthoPly regions (p, q) :=
            hply_spec.2.1 (p, q)
          rw [hWopt_kR]
          omega
    · -- Time bound: `≤ (Cply + 120) * (n + 1) * (L + 1)`
      have htime_eq : (singleSidewaysWedgeRedM B' R).time =
          (dualLinesM B').time + (buildUpperEnvM bDual).time + (dualLinesM R).time +
          (queryLinesAboveEnvM envU rDual).time + (reflectedDualLinesM B').time +
          (buildUpperEnvM bRefl).time + (reflectedDualLinesM R).time +
          (queryLinesAboveEnvM envL rRefl).time + (buildOrthoRegionsM intsU intsL).time +
          (orthoPly2DSweepM regions).time + pFinalM.time + (envU.evalM pFinal).time +
          (envL.evalM q₀).time + 1 := by
        change (singleSidewaysWedgeRedM (b₀ :: bRest) R).time = _
        unfold singleSidewaysWedgeRedM
        simp only [TimeM.time_bind, time_tick1, TimeM.time_pure, add_zero]
        ring
      rw [htime_eq]
      have ht_bD := time_dualLinesM B'
      have ht_rD := time_dualLinesM R
      have ht_bR := time_reflectedDualLinesM B'
      have ht_rR := time_reflectedDualLinesM R
      have ht_envU := buildUpperEnvM_time_le bDual
      have ht_envL := buildUpperEnvM_time_le bRefl
      have ht_qU := time_queryLinesAboveEnvM_le hvU rDual
      have ht_qL := time_queryLinesAboveEnvM_le hvL rRefl
      have ht_reg := time_buildOrthoRegionsM_le intsU intsL
      have ht_sw := hply_spec.2.2
      have ht_eU := envU.evalM_time_le pFinal
      have ht_eL := envL.evalM_time_le q₀
      have hbD_len : bDual.length ≤ n := by rw [hbDual_eq, List.length_map]; exact hBn
      have hbR_len : bRefl.length ≤ n := by rw [hbRefl_eq, List.length_map]; exact hBn
      have hrD_len : rDual.length ≤ n := by rw [hrDual_eq, List.length_map]; exact hRn
      have hrR_len : rRefl.length ≤ n := by rw [hrRefl_eq, List.length_map]; exact hRn
      have hiU_len : intsU.length ≤ n := by rw [hintsU_eq, List.length_map]; exact hRn
      have ht_pf : pFinalM.time ≤ 5 * n + 1 := by
        dsimp only [pFinalM, choosePFinalM]
        split_ifs
        · simp
        · simp only [TimeM.time_bind, time_extractEndpoints1DM, time_minPosDistM,
            time_orthoPlyEvalM, time_tick1]
          have hlen_ep : (extractEndpoints1DM intsU).ret.length ≤ 2 * intsU.length :=
            length_extractEndpoints1DM_le intsU
          split_ifs <;> simp only [TimeM.time_pure, add_zero] <;> omega
      have henvU_sz : envU.lines.size ≤ 2 * n :=
        le_trans (buildUpperEnvM_lines_size_le bDual) (by omega)
      have henvL_sz : envL.lines.size ≤ 2 * n :=
        le_trans (buildUpperEnvM_lines_size_le bRefl) (by omega)
      set L := Nat.clog 2 (2 * n + 1)
      have hlog_bD : Nat.clog 2 bDual.length ≤ L := Nat.clog_mono_right 2 (by omega)
      have hlog_bR : Nat.clog 2 bRefl.length ≤ L := Nat.clog_mono_right 2 (by omega)
      have hlog_eU : Nat.log 2 envU.lines.size ≤ L :=
        le_trans (Nat.log_le_clog 2 _) (Nat.clog_mono_right 2 (by omega))
      have hlog_eL : Nat.log 2 envL.lines.size ≤ L :=
        le_trans (Nat.log_le_clog 2 _) (Nat.clog_mono_right 2 (by omega))
      have hlog_brU : Nat.log 2 envU.breaks.size ≤ L :=
        le_trans (Nat.log_mono_right (by have := hvU.breaks_size; omega)) hlog_eU
      have hlog_brL : Nat.log 2 envL.breaks.size ≤ L :=
        le_trans (Nat.log_mono_right (by have := hvL.breaks_size; omega)) hlog_eL
      have hm_bD : bDual.length * Nat.clog 2 bDual.length ≤ n * L := Nat.mul_le_mul hbD_len hlog_bD
      have hm_bR : bRefl.length * Nat.clog 2 bRefl.length ≤ n * L := Nat.mul_le_mul hbR_len hlog_bR
      have hm_qU : rDual.length * (3 * Nat.log 2 envU.lines.size + 10) ≤ 3 * (n * L) + 10 * n := by
        calc rDual.length * (3 * Nat.log 2 envU.lines.size + 10)
            ≤ n * (3 * L + 10) := Nat.mul_le_mul hrD_len (by omega)
          _ = 3 * (n * L) + 10 * n := by ring
      have hm_qL : rRefl.length * (3 * Nat.log 2 envL.lines.size + 10) ≤ 3 * (n * L) + 10 * n := by
        calc rRefl.length * (3 * Nat.log 2 envL.lines.size + 10)
            ≤ n * (3 * L + 10) := Nat.mul_le_mul hrR_len (by omega)
          _ = 3 * (n * L) + 10 * n := by ring
      have hexp : (Cply + 120) * (n + 1) * (L + 1) =
          Cply * (n + 1) * (L + 1) + 120 * (n * L) + 120 * n + 120 * L + 120 := by ring
      rw [hexp]
      omega

end Papers.arxiv_2401_02897
