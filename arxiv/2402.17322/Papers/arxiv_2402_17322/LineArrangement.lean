module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17322.LineArrangementFaces

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Subsegments and Side Faces of Straight-Line Arrangements

This module subdivides a finite family `L : Finset ClosedSegment` of non-degenerate closed line
segments in `ℂ` at all endpoints and pairwise intersections into canonically oriented elementary
subsegments with pairwise disjoint open interiors, and associates to each elementary subsegment
its two adjacent faces `leftFace` and `rightFace`, unconditionally under standard Lean axioms.

## Main definitions and results
- `segArrVerts` and `elemSegments`: arrangement vertices and canonically oriented elementary
  subsegments.
- `unionObjects_elemSegments`, `elemSegment_open_disjoint_verts`,
  `elemSegment_open_disjoint_other`, and `card_elemSegments_on_subset_le`.
- `leftNormal`, `leftFace`, `rightFace`, `exists_elemSegment_local_ball`, and
  `local_halfBall_subset_sideFaces`.
-/

public section

namespace Papers.arxiv_2402_17322

open Complex Metric Set

section ElementarySegments

private theorem mem_toSet_left (s : ClosedSegment) : s.p ∈ s.toSet :=
  s.toSet_eq ▸ left_mem_segment ℝ s.p s.q

private theorem mem_toSet_right (s : ClosedSegment) : s.q ∈ s.toSet :=
  s.toSet_eq ▸ right_mem_segment ℝ s.p s.q

private theorem openSegment_subset_toSet (s : ClosedSegment) :
    openSegment ℝ s.p s.q ⊆ s.toSet :=
  s.toSet_eq ▸ openSegment_subset_segment ℝ s.p s.q

private def lexLt (u v : ℂ) : Prop :=
  u.re < v.re ∨ (u.re = v.re ∧ u.im < v.im)

private theorem lexLt_trichotomy {u v : ℂ} (hne : u ≠ v) : lexLt u v ∨ lexLt v u := by
  rcases lt_trichotomy u.re v.re with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy u.im v.im with hilt | hieq | higt
    · exact Or.inl (Or.inr ⟨heq, hilt⟩)
    · exact absurd (Complex.ext heq hieq) hne
    · exact Or.inr (Or.inr ⟨heq.symm, higt⟩)
  · exact Or.inr (Or.inl hgt)

private noncomputable def canonSeg (u v : ℂ) (hne : u ≠ v) : ClosedSegment := by
  classical
  exact if lexLt u v then ⟨u, v, hne⟩ else ⟨v, u, hne.symm⟩

private theorem canonSeg_toSet {u v : ℂ} (hne : u ≠ v) :
    (canonSeg u v hne).toSet = segment ℝ u v := by
  classical
  unfold canonSeg
  split_ifs
  · exact ClosedSegment.toSet_eq _
  · rw [ClosedSegment.toSet_eq]; exact segment_symm ℝ v u

private theorem canonSeg_lexLt {u v : ℂ} (hne : u ≠ v) :
    lexLt (canonSeg u v hne).p (canonSeg u v hne).q := by
  classical
  unfold canonSeg
  split_ifs with h
  · exact h
  · exact (lexLt_trichotomy hne).resolve_left h

private theorem canonSeg_eq_iff {u₁ v₁ u₂ v₂ : ℂ} (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂) :
    canonSeg u₁ v₁ h1 = canonSeg u₂ v₂ h2 ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  constructor
  · intro heq
    have hp := congrArg ClosedSegment.p heq
    have hq := congrArg ClosedSegment.q heq
    classical
    unfold canonSeg at hp hq
    split_ifs at hp hq
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr ⟨hp, hq⟩
    · exact Or.inr ⟨hq, hp⟩
    · exact Or.inl ⟨hq, hp⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · classical
      unfold canonSeg
      by_cases h12 : lexLt u₁ v₁ <;> by_cases h21 : lexLt v₁ u₁
      · exfalso
        rcases h12 with h1' | ⟨heq1, h1'⟩ <;> rcases h21 with h2' | ⟨heq2, h2'⟩ <;> linarith
      · simp [h12, h21]
      · simp [h12, h21]
      · exfalso
        rcases lexLt_trichotomy h1 with hlt | hgt
        · exact h12 hlt
        · exact h21 hgt

private noncomputable def interParam (s₁ s₂ : ClosedSegment) : ℝ :=
  -(segDet s₂ s₁.p) / cross2 (s₂.q - s₂.p) (s₁.q - s₁.p)

private theorem eq_interParam_of_mem_inter {s₁ s₂ : ClosedSegment}
    (hnonpar : cross2 (s₂.q - s₂.p) (s₁.q - s₁.p) ≠ 0) {t : ℝ}
    (hz : s₁.toCurve t ∈ s₂.toSet) : t = interParam s₁ s₂ := by
  rw [← s₂.image_toCurve_Icc] at hz
  obtain ⟨u, -, hu⟩ := hz
  have h0 : segDet s₂ (s₁.toCurve t) = 0 := by rw [← hu]; exact segDet_toCurve s₂ u
  have h := segDet_add_smul s₂ s₁.p (s₁.q - s₁.p) t
  rw [← ClosedSegment.toCurve_apply, h0] at h
  simp only [interParam]
  field_simp [hnonpar]
  linarith

/-- All arrangement vertices of a finite family of segments `L`: all endpoints together with all
pairwise proper intersection points of non-parallel segments in `L`. -/
noncomputable def segArrVerts (L : Finset ClosedSegment) : Finset ℂ := by
  classical
  exact L.biUnion (fun s ↦ {s.p, s.q}) ∪
    (L ×ˢ L).biUnion fun p ↦
      if cross2 (p.2.q - p.2.p) (p.1.q - p.1.p) ≠ 0 ∧
          p.1.toCurve (interParam p.1 p.2) ∈ p.1.toSet ∩ p.2.toSet then
        {p.1.toCurve (interParam p.1 p.2)}
      else ∅

theorem endpoints_mem_segArrVerts {L : Finset ClosedSegment} {s : ClosedSegment} (hs : s ∈ L) :
    s.p ∈ segArrVerts L ∧ s.q ∈ segArrVerts L := by
  classical
  constructor
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, hs, by simp⟩)
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, hs, by simp⟩)

theorem inter_mem_segArrVerts {L : Finset ClosedSegment} {s₁ s₂ : ClosedSegment}
    (h1 : s₁ ∈ L) (h2 : s₂ ∈ L) (hnonpar : cross2 (s₂.q - s₂.p) (s₁.q - s₁.p) ≠ 0)
    {z : ℂ} (hz₁ : z ∈ s₁.toSet) (hz₂ : z ∈ s₂.toSet) :
    z ∈ segArrVerts L := by
  classical
  rw [← s₁.image_toCurve_Icc] at hz₁
  obtain ⟨t, ht, rfl⟩ := hz₁
  have ht_eq : t = interParam s₁ s₂ := eq_interParam_of_mem_inter hnonpar hz₂
  subst ht_eq
  refine Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨(s₁, s₂), Finset.mem_product.mpr ⟨h1, h2⟩, ?_⟩)
  have hmem : s₁.toCurve (interParam s₁ s₂) ∈ s₁.toSet ∩ s₂.toSet :=
    ⟨s₁.image_toCurve_Icc ▸ ⟨_, ht, rfl⟩, hz₂⟩
  simp [hnonpar, hmem]

private noncomputable def projParam (s : ClosedSegment) (z : ℂ) : ℝ :=
  ((z - s.p).re * (s.q - s.p).re + (z - s.p).im * (s.q - s.p).im) /
    Complex.normSq (s.q - s.p)

private theorem projParam_toCurve (s : ClosedSegment) (t : ℝ) :
    projParam s (s.toCurve t) = t := by
  have hnsq : (s.q - s.p).re ^ 2 + (s.q - s.p).im ^ 2 ≠ 0 := by
    have h := (Complex.normSq_pos.mpr (sub_ne_zero.mpr s.ne.symm)).ne'
    rw [Complex.normSq_apply, ← sq, ← sq] at h
    exact h
  simp only [projParam, ClosedSegment.toCurve_apply, add_sub_cancel_left, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero, Complex.normSq_apply, ← sq]
  field_simp [hnsq]

private theorem sort_getElem_le {S : Finset ℝ} {i j : ℕ} (hi : i < (S.sort (· ≤ ·)).length)
    (hj : j < (S.sort (· ≤ ·)).length) (hij : i ≤ j) :
    (S.sort (· ≤ ·))[i]'hi ≤ (S.sort (· ≤ ·))[j]'hj := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · exact List.pairwise_iff_getElem.mp (Finset.pairwise_sort S (· ≤ ·)) i j hi hj hlt

private theorem sort_getElem_lt {S : Finset ℝ} {i j : ℕ} (hi : i < (S.sort (· ≤ ·)).length)
    (hj : j < (S.sort (· ≤ ·)).length) (hij : i < j) :
    (S.sort (· ≤ ·))[i]'hi < (S.sort (· ≤ ·))[j]'hj := by
  have hle := sort_getElem_le hi hj hij.le
  have hne : (S.sort (· ≤ ·))[i]'hi ≠ (S.sort (· ≤ ·))[j]'hj := fun heq ↦
    hij.ne ((List.Nodup.getElem_inj_iff (Finset.sort_nodup S (· ≤ ·))).mp heq)
  exact lt_of_le_of_ne hle hne

private noncomputable def segParams (L : Finset ClosedSegment) (s : ClosedSegment) : Finset ℝ := by
  classical
  exact ((segArrVerts L).filter fun v ↦ v ∈ s.toSet).image (projParam s)

private theorem zero_one_mem_segParams {L : Finset ClosedSegment} {s : ClosedSegment}
    (hs : s ∈ L) : (0 : ℝ) ∈ segParams L s ∧ (1 : ℝ) ∈ segParams L s := by
  classical
  have ⟨hp, hq⟩ := endpoints_mem_segArrVerts hs
  constructor
  · refine Finset.mem_image.mpr ⟨s.p, Finset.mem_filter.mpr ⟨hp, mem_toSet_left s⟩, ?_⟩
    have h0 : s.toCurve 0 = s.p := by simp [ClosedSegment.toCurve_apply]
    rw [← h0, projParam_toCurve]
  · refine Finset.mem_image.mpr ⟨s.q, Finset.mem_filter.mpr ⟨hq, mem_toSet_right s⟩, ?_⟩
    have h1 : s.toCurve 1 = s.q := by simp [ClosedSegment.toCurve_apply]
    rw [← h1, projParam_toCurve]

private theorem mem_segParams_iff {L : Finset ClosedSegment} {s : ClosedSegment} {t : ℝ} :
    t ∈ segParams L s ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ s.toCurve t ∈ segArrVerts L := by
  classical
  simp only [segParams, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨v, ⟨hv, hvs⟩, rfl⟩
    rw [← s.image_toCurve_Icc] at hvs
    obtain ⟨u, hu, rfl⟩ := hvs
    rw [projParam_toCurve]
    exact ⟨hu, hv⟩
  · rintro ⟨ht, hv⟩
    exact ⟨s.toCurve t, ⟨hv, s.image_toCurve_Icc ▸ ⟨t, ht, rfl⟩⟩, projParam_toCurve s t⟩

private noncomputable def subSegsOfList (s : ClosedSegment) : List ℝ → Finset ClosedSegment
  | [] => ∅
  | [_] => ∅
  | t₁ :: t₂ :: rest => by
    classical
    exact (if h : t₁ ≠ t₂ then {canonSeg (s.toCurve t₁) (s.toCurve t₂) (s.injective_toCurve.ne h)}
      else ∅) ∪ subSegsOfList s (t₂ :: rest)

private theorem mem_subSegsOfList_iff (s : ClosedSegment) :
    ∀ (l : List ℝ) (e : ClosedSegment),
      e ∈ subSegsOfList s l ↔
        ∃ (i : ℕ) (hi : i + 1 < l.length) (hne : l[i]'(by omega) ≠ l[i + 1]'hi),
          e = canonSeg (s.toCurve (l[i]'(by omega))) (s.toCurve (l[i + 1]'hi))
            (s.injective_toCurve.ne hne)
  | [], _ => by simp [subSegsOfList]
  | [_], _ => by simp [subSegsOfList]
  | t₁ :: t₂ :: rest, e => by
    classical
    simp only [subSegsOfList, Finset.mem_union]
    rw [mem_subSegsOfList_iff s (t₂ :: rest) e]
    constructor
    · rintro (hhead | ⟨i, hi, hne, rfl⟩)
      · split_ifs at hhead with hne
        · rw [Finset.mem_singleton] at hhead
          exact ⟨0, by simp, hne, hhead⟩
        · simp at hhead
      · exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi, hne, rfl⟩
    · rintro ⟨i, hi, hne, rfl⟩
      cases i with
      | zero =>
        left
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hne ⊢
        simp [hne]
      | succ k =>
        right
        exact ⟨k, by simpa using Nat.lt_of_succ_lt_succ hi, hne, rfl⟩

private theorem card_subSegsOfList_le (s : ClosedSegment) :
    ∀ l : List ℝ, (subSegsOfList s l).card ≤ l.length - 1
  | [] => by simp [subSegsOfList]
  | [_] => by simp [subSegsOfList]
  | t₁ :: t₂ :: rest => by
    classical
    simp only [subSegsOfList]
    have h1 := Finset.card_union_le
      (if h : t₁ ≠ t₂ then {canonSeg (s.toCurve t₁) (s.toCurve t₂) (s.injective_toCurve.ne h)}
       else ∅) (subSegsOfList s (t₂ :: rest))
    have h2 : (if h : t₁ ≠ t₂ then
        ({canonSeg (s.toCurve t₁) (s.toCurve t₂) (s.injective_toCurve.ne h)} : Finset ClosedSegment)
        else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have ih := card_subSegsOfList_le s (t₂ :: rest)
    simp only [List.length_cons] at ih ⊢
    omega

/-- Canonically oriented elementary subsegments obtained by subdividing every `s ∈ L` at all
arrangement vertices `segArrVerts L`. -/
noncomputable def elemSegments (L : Finset ClosedSegment) : Finset ClosedSegment := by
  classical
  exact L.biUnion fun s ↦ subSegsOfList s ((segParams L s).sort (· ≤ ·))

/-- Every elementary subsegment of `L` is a subsegment of some parent segment `s ∈ L`. -/
theorem exists_parent_of_mem_elemSegments {L : Finset ClosedSegment} {e : ClosedSegment}
    (he : e ∈ elemSegments L) : ∃ s ∈ L, e.toSet ⊆ s.toSet := by
  classical
  obtain ⟨s, hs, hes⟩ := Finset.mem_biUnion.mp he
  obtain ⟨i, hi, hne, rfl⟩ := (mem_subSegsOfList_iff s _ e).mp hes
  refine ⟨s, hs, ?_⟩
  rw [canonSeg_toSet]
  have hm1 : ((segParams L s).sort (· ≤ ·))[i]'(by omega) ∈ segParams L s :=
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hm2 : ((segParams L s).sort (· ≤ ·))[i + 1]'hi ∈ segParams L s :=
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hp1 : s.toCurve (((segParams L s).sort (· ≤ ·))[i]'(by omega)) ∈ s.toSet :=
    s.image_toCurve_Icc ▸ ⟨_, (mem_segParams_iff.mp hm1).1, rfl⟩
  have hp2 : s.toCurve (((segParams L s).sort (· ≤ ·))[i + 1]'hi) ∈ s.toSet :=
    s.image_toCurve_Icc ▸ ⟨_, (mem_segParams_iff.mp hm2).1, rfl⟩
  exact s.convex_toSet.segment_subset hp1 hp2

/-- Both endpoints of an elementary subsegment belong to `segArrVerts L`. -/
theorem elemSegment_endpoints_mem_verts {L : Finset ClosedSegment} {e : ClosedSegment}
    (he : e ∈ elemSegments L) : e.p ∈ segArrVerts L ∧ e.q ∈ segArrVerts L := by
  classical
  obtain ⟨s, -, hes⟩ := Finset.mem_biUnion.mp he
  obtain ⟨i, hi, hne, rfl⟩ := (mem_subSegsOfList_iff s _ e).mp hes
  have hm1 : ((segParams L s).sort (· ≤ ·))[i]'(by omega) ∈ segParams L s :=
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hm2 : ((segParams L s).sort (· ≤ ·))[i + 1]'hi ∈ segParams L s :=
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hv1 := (mem_segParams_iff.mp hm1).2
  have hv2 := (mem_segParams_iff.mp hm2).2
  unfold canonSeg
  split_ifs
  · exact ⟨hv1, hv2⟩
  · exact ⟨hv2, hv1⟩

/-- The union of `elemSegments L` equals the union of `L`. -/
theorem unionObjects_elemSegments (L : Finset ClosedSegment) :
    unionObjects ClosedSegment.toSet (elemSegments L) =
      unionObjects ClosedSegment.toSet L := by
  classical
  ext z
  simp only [mem_unionObjects_iff]
  constructor
  · rintro ⟨e, he, hze⟩
    obtain ⟨s, hs, hsub⟩ := exists_parent_of_mem_elemSegments he
    exact ⟨s, hs, hsub hze⟩
  · rintro ⟨s, hs, hzs⟩
    rw [← s.image_toCurve_Icc] at hzs
    obtain ⟨t, ht, rfl⟩ := hzs
    set l := (segParams L s).sort (· ≤ ·)
    have h0_mem : (0 : ℝ) ∈ l := (Finset.mem_sort (· ≤ ·)).mpr (zero_one_mem_segParams hs).1
    have h1_mem : (1 : ℝ) ∈ l := (Finset.mem_sort (· ≤ ·)).mpr (zero_one_mem_segParams hs).2
    have hlen_ge2 : 2 ≤ l.length := by
      have hcard : 2 ≤ (segParams L s).card := by
        have hsub : ({(0 : ℝ), 1} : Finset ℝ) ⊆ segParams L s := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact (zero_one_mem_segParams hs).1
          · rw [Finset.mem_singleton.mp hx1]; exact (zero_one_mem_segParams hs).2
        have h2 : ({(0 : ℝ), 1} : Finset ℝ).card = 2 := by norm_num
        exact h2 ▸ Finset.card_le_card hsub
      simpa [l] using hcard
    have hl_eq : l.length = ((segParams L s).sort (· ≤ ·)).length := rfl
    have hhead_le : l[0]'(by omega) ≤ 0 := by
      obtain ⟨j, hj, hj0⟩ := List.getElem_of_mem h0_mem
      rw [← hj0]
      exact sort_getElem_le (by omega) (hl_eq ▸ hj) (Nat.zero_le j)
    have hlast_ge : 1 ≤ l[l.length - 1]'(by omega) := by
      obtain ⟨j, hj, hj1⟩ := List.getElem_of_mem h1_mem
      rw [← hj1]
      exact sort_getElem_le (hl_eq ▸ hj) (by omega) (by omega)
    have hex_i : ∃ (i : ℕ) (hi : i + 1 < l.length), l[i]'(by omega) ≤ t ∧ t ≤ l[i + 1]'hi := by
      have hrec : ∀ k : ℕ, (hk : k < l.length) → t ≤ l[k]'hk →
          ∃ (i : ℕ) (hi : i + 1 < l.length), l[i]'(by omega) ≤ t ∧ t ≤ l[i + 1]'hi := by
        intro k
        induction k with
        | zero =>
          intro hk ht0
          refine ⟨0, by omega, by linarith [ht.1], ?_⟩
          have h01 : l[0]'(by omega) ≤ l[1]'(by omega) :=
            sort_getElem_le (by omega) (by omega) (by omega)
          linarith
        | succ m ih =>
          intro hk htm1
          by_cases hle : l[m]'(by omega) ≤ t
          · exact ⟨m, hk, hle, htm1⟩
          · exact ih (by omega) (le_of_not_ge hle)
      exact hrec (l.length - 1) (by omega) (le_trans ht.2 hlast_ge)
    obtain ⟨i, hi, hlo, hhi⟩ := hex_i
    have hstrict : l[i]'(by omega) < l[i + 1]'hi :=
      sort_getElem_lt (by omega) (hl_eq ▸ hi) (by omega)
    let e := canonSeg (s.toCurve (l[i]'(by omega))) (s.toCurve (l[i + 1]'hi))
      (s.injective_toCurve.ne hstrict.ne)
    refine ⟨e, Finset.mem_biUnion.mpr ⟨s, hs, (mem_subSegsOfList_iff s l e).mpr
      ⟨i, hi, hstrict.ne, rfl⟩⟩, ?_⟩
    rw [canonSeg_toSet, segment_eq_image]
    set a := l[i]'(by omega)
    set b := l[i + 1]'hi
    have hba : 0 < b - a := sub_pos.mpr hstrict
    refine ⟨(t - a) / (b - a),
      ⟨div_nonneg (by linarith) hba.le, (div_le_one hba).mpr (by linarith)⟩, ?_⟩
    dsimp only
    simp only [ClosedSegment.toCurve_apply, Complex.real_smul]
    push_cast
    have hbac : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hba.ne'
    push_cast at hbac
    field_simp [hbac]
    ring

/-- The open interior of an elementary subsegment contains no arrangement vertex. -/
theorem elemSegment_open_disjoint_verts {L : Finset ClosedSegment} {e : ClosedSegment}
    (he : e ∈ elemSegments L) {z : ℂ} (hz : z ∈ openSegment ℝ e.p e.q) :
    z ∉ segArrVerts L := by
  classical
  obtain ⟨s, -, hes⟩ := Finset.mem_biUnion.mp he
  obtain ⟨i, hi, hne, rfl⟩ := (mem_subSegsOfList_iff s _ e).mp hes
  set l := (segParams L s).sort (· ≤ ·)
  have hstrict : l[i]'(by omega) < l[i + 1]'hi := sort_getElem_lt (by omega) hi (by omega)
  have hopen_eq : openSegment ℝ
      (canonSeg (s.toCurve (l[i]'(by omega))) (s.toCurve (l[i + 1]'hi))
        (s.injective_toCurve.ne hne)).p
      (canonSeg (s.toCurve (l[i]'(by omega))) (s.toCurve (l[i + 1]'hi))
        (s.injective_toCurve.ne hne)).q =
      openSegment ℝ (s.toCurve (l[i]'(by omega))) (s.toCurve (l[i + 1]'hi)) := by
    unfold canonSeg
    split_ifs
    · rfl
    · exact openSegment_symm ℝ _ _
  rw [hopen_eq] at hz
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hz
  set a₀ : ℝ := l[i]'(by omega)
  set b₀ : ℝ := l[i + 1]'hi
  set t : ℝ := a * a₀ + b * b₀
  have hz_eq : z = s.toCurve t := by
    rw [← hcomb]
    simp only [ClosedSegment.toCurve_apply, t, a₀, b₀, Complex.real_smul]
    push_cast
    linear_combination s.p * (by exact_mod_cast hab : (a : ℂ) + (b : ℂ) = 1)
  have ht_gt : a₀ < t := by
    have : t - a₀ = b * (b₀ - a₀) := by simp only [t]; linear_combination a₀ * hab
    nlinarith
  have ht_lt : t < b₀ := by
    have : b₀ - t = a * (b₀ - a₀) := by simp only [t]; linear_combination -b₀ * hab
    nlinarith
  have hm1 := mem_segParams_iff.mp
    ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (l := l) (n := i) (by omega)))
  have hm2 := mem_segParams_iff.mp
    ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (l := l) (n := i + 1) hi))
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hm1.1.1], by linarith [hm2.1.2]⟩
  intro hv
  rw [hz_eq] at hv
  have ht_mem : t ∈ l := (Finset.mem_sort (· ≤ ·)).mpr (mem_segParams_iff.mpr ⟨ht_Icc, hv⟩)
  obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem ht_mem
  rcases lt_or_ge j (i + 1) with hlt | hge
  · have hle : l[j]'hj ≤ a₀ := sort_getElem_le hj (by omega) (Nat.le_of_lt_succ hlt)
    linarith
  · have hge' : b₀ ≤ l[j]'hj := sort_getElem_le hi hj hge
    linarith

/-- The open interior of any elementary subsegment is disjoint from every other elementary
subsegment in `elemSegments L`. -/
theorem elemSegment_open_disjoint_other {L : Finset ClosedSegment} {e₁ e₂ : ClosedSegment}
    (h1 : e₁ ∈ elemSegments L) (h2 : e₂ ∈ elemSegments L) (hne : e₁ ≠ e₂) :
    Disjoint (openSegment ℝ e₁.p e₁.q) e₂.toSet := by
  classical
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have hz_notV : z ∉ segArrVerts L := elemSegment_open_disjoint_verts h1 hz₁
  have h2_verts := elemSegment_endpoints_mem_verts h2
  have hz_ne2p : z ≠ e₂.p := fun h ↦ hz_notV (h ▸ h2_verts.1)
  have hz_ne2q : z ≠ e₂.q := fun h ↦ hz_notV (h ▸ h2_verts.2)
  have hz₂_open : z ∈ openSegment ℝ e₂.p e₂.q := by
    rw [ClosedSegment.toSet_eq, segment_eq_image'] at hz₂
    obtain ⟨t, ht, hzt⟩ := hz₂
    dsimp only at hzt
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h ↦ hz_ne2p (by subst h; simpa using hzt.symm))
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 (fun h ↦ hz_ne2q (by subst h; simpa using hzt.symm))
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    rw [← hzt, sub_smul, one_smul, smul_sub]; abel
  obtain ⟨s₁, hs₁, hsub₁⟩ := exists_parent_of_mem_elemSegments h1
  obtain ⟨s₂, hs₂, hsub₂⟩ := exists_parent_of_mem_elemSegments h2
  by_cases hpar : cross2 (s₂.q - s₂.p) (s₁.q - s₁.p) = 0
  · have hcol_e : ∀ w ∈ e₂.toSet, segDet e₁ w = 0 := by
      have hs1_e1 : ∃ c₁ : ℝ, c₁ ≠ 0 ∧ e₁.q - e₁.p = c₁ • (s₁.q - s₁.p) := by
        have hp := hsub₁ (mem_toSet_left e₁)
        have hq := hsub₁ (mem_toSet_right e₁)
        rw [← s₁.image_toCurve_Icc] at hp hq
        obtain ⟨u, -, hu⟩ := hp
        obtain ⟨v, -, hv⟩ := hq
        refine ⟨v - u, fun h0 ↦ e₁.ne (by rw [← hu, ← hv, sub_eq_zero.mp h0]), ?_⟩
        rw [← hu, ← hv]
        simp only [ClosedSegment.toCurve_apply, Complex.real_smul]; push_cast; ring
      have hs2_e2 : ∃ c₂ : ℝ, c₂ ≠ 0 ∧ e₂.q - e₂.p = c₂ • (s₂.q - s₂.p) := by
        have hp := hsub₂ (mem_toSet_left e₂)
        have hq := hsub₂ (mem_toSet_right e₂)
        rw [← s₂.image_toCurve_Icc] at hp hq
        obtain ⟨u, -, hu⟩ := hp
        obtain ⟨v, -, hv⟩ := hq
        refine ⟨v - u, fun h0 ↦ e₂.ne (by rw [← hu, ← hv, sub_eq_zero.mp h0]), ?_⟩
        rw [← hu, ← hv]
        simp only [ClosedSegment.toCurve_apply, Complex.real_smul]; push_cast; ring
      obtain ⟨c₁, -, he1_vec⟩ := hs1_e1
      obtain ⟨c₂, -, he2_vec⟩ := hs2_e2
      have hpar_e : cross2 (e₁.q - e₁.p) (e₂.q - e₂.p) = 0 := by
        rw [he1_vec, he2_vec]
        simp only [cross2_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hpar ⊢
        linear_combination -(c₁ * c₂) * hpar
      have hz_det : segDet e₁ z = 0 := by
        have hzm := openSegment_subset_toSet e₁ hz₁
        rw [← e₁.image_toCurve_Icc] at hzm
        obtain ⟨t, -, rfl⟩ := hzm
        exact segDet_toCurve e₁ t
      intro w hw
      have hzw : ∃ r : ℝ, w - z = r • (e₂.q - e₂.p) := by
        rw [← e₂.image_toCurve_Icc] at hw hz₂
        obtain ⟨tw, -, rfl⟩ := hw
        obtain ⟨tz, -, rfl⟩ := hz₂
        refine ⟨tw - tz, ?_⟩
        simp only [ClosedSegment.toCurve_apply, Complex.real_smul]; push_cast; ring
      obtain ⟨r, hr⟩ := hzw
      have hw_eq : w = z + r • (e₂.q - e₂.p) := by linear_combination hr
      rw [hw_eq, segDet_add_smul, hz_det, hpar_e, mul_zero, add_zero]
    obtain ⟨tp, htp⟩ := (segDet_eq_zero_iff e₁ e₂.p).mp (hcol_e e₂.p (mem_toSet_left e₂))
    obtain ⟨tq, htq⟩ := (segDet_eq_zero_iff e₁ e₂.q).mp (hcol_e e₂.q (mem_toSet_right e₂))
    have htp_not : ¬ (0 < tp ∧ tp < 1) := by
      rintro ⟨h0, h1'⟩
      have hmem : e₂.p ∈ openSegment ℝ e₁.p e₁.q := by
        refine ⟨1 - tp, tp, by linarith, h0, by ring, ?_⟩
        rw [htp]; simp only [ClosedSegment.toCurve_apply, Complex.real_smul]; push_cast; ring
      exact elemSegment_open_disjoint_verts h1 hmem h2_verts.1
    have htq_not : ¬ (0 < tq ∧ tq < 1) := by
      rintro ⟨h0, h1'⟩
      have hmem : e₂.q ∈ openSegment ℝ e₁.p e₁.q := by
        refine ⟨1 - tq, tq, by linarith, h0, by ring, ?_⟩
        rw [htq]; simp only [ClosedSegment.toCurve_apply, Complex.real_smul]; push_cast; ring
      exact elemSegment_open_disjoint_verts h1 hmem h2_verts.2
    have h1_verts := elemSegment_endpoints_mem_verts h1
    have h0_not : ¬ ((tp < 0 ∧ 0 < tq) ∨ (tq < 0 ∧ 0 < tp)) := by
      rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
      · have hmem : e₁.p ∈ openSegment ℝ e₂.p e₂.q := by
          refine ⟨tq / (tq - tp), -tp / (tq - tp), div_pos h2' (by linarith),
            div_pos (by linarith) (by linarith), ?_, ?_⟩
          · field_simp [show tq - tp ≠ 0 by linarith]; ring
          · rw [htp, htq]; simp only [ClosedSegment.toCurve_apply, Complex.real_smul]
            have hne' : ((tq : ℂ) - (tp : ℂ)) ≠ 0 := by
              exact_mod_cast (show tq - tp ≠ 0 by linarith)
            push_cast; field_simp [hne']; ring
        exact elemSegment_open_disjoint_verts h2 hmem h1_verts.1
      · have hmem : e₁.p ∈ openSegment ℝ e₂.p e₂.q := by
          refine ⟨-tq / (tp - tq), tp / (tp - tq), div_pos (by linarith) (by linarith),
            div_pos h2' (by linarith), ?_, ?_⟩
          · field_simp [show tp - tq ≠ 0 by linarith]; ring
          · rw [htp, htq]; simp only [ClosedSegment.toCurve_apply, Complex.real_smul]
            have hne' : ((tp : ℂ) - (tq : ℂ)) ≠ 0 := by
              exact_mod_cast (show tp - tq ≠ 0 by linarith)
            push_cast; field_simp [hne']; ring
        exact elemSegment_open_disjoint_verts h2 hmem h1_verts.1
    have h1_not : ¬ ((tp < 1 ∧ 1 < tq) ∨ (tq < 1 ∧ 1 < tp)) := by
      rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
      · have hmem : e₁.q ∈ openSegment ℝ e₂.p e₂.q := by
          refine ⟨(tq - 1) / (tq - tp), (1 - tp) / (tq - tp), div_pos (by linarith) (by linarith),
            div_pos (by linarith) (by linarith), ?_, ?_⟩
          · field_simp [show tq - tp ≠ 0 by linarith]; ring
          · rw [htp, htq]; simp only [ClosedSegment.toCurve_apply, Complex.real_smul]
            have hne' : ((tq : ℂ) - (tp : ℂ)) ≠ 0 := by
              exact_mod_cast (show tq - tp ≠ 0 by linarith)
            push_cast; field_simp [hne']; ring
        exact elemSegment_open_disjoint_verts h2 hmem h1_verts.2
      · have hmem : e₁.q ∈ openSegment ℝ e₂.p e₂.q := by
          refine ⟨(1 - tq) / (tp - tq), (tp - 1) / (tp - tq), div_pos (by linarith) (by linarith),
            div_pos (by linarith) (by linarith), ?_, ?_⟩
          · field_simp [show tp - tq ≠ 0 by linarith]; ring
          · rw [htp, htq]; simp only [ClosedSegment.toCurve_apply, Complex.real_smul]
            have hne' : ((tp : ℂ) - (tq : ℂ)) ≠ 0 := by
              exact_mod_cast (show tp - tq ≠ 0 by linarith)
            push_cast; field_simp [hne']; ring
        exact elemSegment_open_disjoint_verts h2 hmem h1_verts.2
    obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hcomb₁⟩ := hz₁
    obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, hcomb₂⟩ := hz₂_open
    have htz_eq : b₁ = a₂ * tp + b₂ * tq := by
      have hz1 : z = e₁.toCurve b₁ := by
        rw [← hcomb₁]; simp only [ClosedSegment.toCurve_apply, Complex.real_smul]
        linear_combination e₁.p * (by exact_mod_cast hab₁ : (a₁ : ℂ) + (b₁ : ℂ) = 1)
      have hz2 : z = e₁.toCurve (a₂ * tp + b₂ * tq) := by
        rw [← hcomb₂, htp, htq]; simp only [ClosedSegment.toCurve_apply, Complex.real_smul]
        push_cast
        linear_combination e₁.p * (by exact_mod_cast hab₂ : (a₂ : ℂ) + (b₂ : ℂ) = 1)
      exact e₁.injective_toCurve (hz1.symm.trans hz2)
    have hcases : (tp = 0 ∧ tq = 1) ∨ (tp = 1 ∧ tq = 0) := by
      by_cases htp0 : tp ≤ 0
      · have htq1 : 1 ≤ tq := by
          by_contra hlt; push Not at hlt
          have htq0 : tq ≤ 0 := by
            by_contra hgt; push Not at hgt; exact htq_not ⟨hgt, hlt⟩
          nlinarith
        have htp_eq : tp = 0 := le_antisymm htp0 (by
          by_contra hlt; push Not at hlt; exact h0_not (Or.inl ⟨hlt, by linarith⟩))
        have htq_eq : tq = 1 := le_antisymm (by
          by_contra hgt; push Not at hgt; exact h1_not (Or.inl ⟨by linarith, hgt⟩)) htq1
        exact Or.inl ⟨htp_eq, htq_eq⟩
      · push Not at htp0
        have htp1 : 1 ≤ tp := by
          by_contra hlt; push Not at hlt; exact htp_not ⟨htp0, hlt⟩
        have htq0 : tq ≤ 0 := by
          by_contra hgt; push Not at hgt
          have htq1 : 1 ≤ tq := by
            by_contra hlt; push Not at hlt; exact htq_not ⟨hgt, hlt⟩
          nlinarith
        have htp_eq : tp = 1 := le_antisymm (by
          by_contra hgt; push Not at hgt; exact h1_not (Or.inr ⟨by linarith, hgt⟩)) htp1
        have htq_eq : tq = 0 := le_antisymm htq0 (by
          by_contra hlt; push Not at hlt; exact h0_not (Or.inr ⟨hlt, by linarith⟩))
        exact Or.inr ⟨htp_eq, htq_eq⟩
    have hlex1 : lexLt e₁.p e₁.q := by
      obtain ⟨s, -, hes⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨_, _, _, rfl⟩ := (mem_subSegsOfList_iff s _ e₁).mp hes
      exact canonSeg_lexLt _
    have hlex2 : lexLt e₂.p e₂.q := by
      obtain ⟨s, -, hes⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨_, _, _, rfl⟩ := (mem_subSegsOfList_iff s _ e₂).mp hes
      exact canonSeg_lexLt _
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [ClosedSegment.toCurve_apply, zero_smul, add_zero, one_smul,
        add_sub_cancel] at htp htq
      exact hne (ClosedSegment.ext htp.symm htq.symm)
    · simp only [ClosedSegment.toCurve_apply, zero_smul, add_zero, one_smul,
        add_sub_cancel] at htp htq
      rw [htp, htq] at hlex2
      rcases hlex1 with ha | ⟨hea, ha⟩ <;> rcases hlex2 with hb | ⟨heb, hb⟩ <;> linarith
  · exact hz_notV (inter_mem_segArrVerts hs₁ hs₂ hpar (hsub₁ (openSegment_subset_toSet e₁ hz₁))
      (hsub₂ hz₂))

/-- Sparse-degree elementary-segment bound: if every segment in `L' ⊆ L` intersects at most `d`
other segments of `L`, then the elementary subsegments of `L` contained in segments of `L'` number
at most `L'.card * (2 * d + 1)`. -/
theorem card_elemSegments_on_subset_le {L L' : Finset ClosedSegment} (d : ℕ)
    (hdeg : ∀ s ∈ L',
      (@Finset.filter _ (fun s' ↦ s' ≠ s ∧ (s.toSet ∩ s'.toSet).Nonempty)
        (Classical.decPred _) L).card ≤ d) :
    (@Finset.filter _ (fun e ↦ ∃ s ∈ L', e.toSet ⊆ s.toSet)
      (Classical.decPred _) (elemSegments L)).card ≤ L'.card * (2 * d + 1) := by
  classical
  have hsub_union : ((elemSegments L).filter fun e ↦ ∃ s ∈ L', e.toSet ⊆ s.toSet) ⊆
      L'.biUnion fun s ↦ subSegsOfList s ((segParams L s).sort (· ≤ ·)) := by
    intro e he
    obtain ⟨he_elem, s, hsL', hsub_s⟩ := Finset.mem_filter.mp he
    refine Finset.mem_biUnion.mpr ⟨s, hsL', ?_⟩
    set l := (segParams L s).sort (· ≤ ·)
    have hverts := elemSegment_endpoints_mem_verts he_elem
    have hp_s := hsub_s (mem_toSet_left e)
    have hq_s := hsub_s (mem_toSet_right e)
    rw [← s.image_toCurve_Icc] at hp_s hq_s
    obtain ⟨tp, htp, hpeq⟩ := hp_s
    obtain ⟨tq, htq, hqeq⟩ := hq_s
    have htp_l : tp ∈ l :=
      (Finset.mem_sort (· ≤ ·)).mpr (mem_segParams_iff.mpr ⟨htp, hpeq ▸ hverts.1⟩)
    have htq_l : tq ∈ l :=
      (Finset.mem_sort (· ≤ ·)).mpr (mem_segParams_iff.mpr ⟨htq, hqeq ▸ hverts.2⟩)
    obtain ⟨ip, hip, hipeq⟩ := List.getElem_of_mem htp_l
    obtain ⟨iq, hiq, hiqeq⟩ := List.getElem_of_mem htq_l
    have hne_pq : tp ≠ tq := fun h ↦ e.ne (by rw [← hpeq, ← hqeq, h])
    have hno_between : ∀ k (hk : k < l.length),
        ¬ (min tp tq < l[k]'hk ∧ l[k]'hk < max tp tq) := by
      rintro k hk ⟨hlo, hhi⟩
      have hk_mem := mem_segParams_iff.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk))
      set u := l[k]'hk
      have hu_open : s.toCurve u ∈ openSegment ℝ e.p e.q := by
        rcases lt_or_gt_of_ne hne_pq with hlt | hgt
        · rw [min_eq_left hlt.le] at hlo; rw [max_eq_right hlt.le] at hhi
          refine ⟨(tq - u) / (tq - tp), (u - tp) / (tq - tp),
            div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith),
            by field_simp [show tq - tp ≠ 0 by linarith]; ring, ?_⟩
          rw [← hpeq, ← hqeq]; simp only [ClosedSegment.toCurve_apply, Complex.real_smul]
          have hne' : ((tq : ℂ) - (tp : ℂ)) ≠ 0 := by
            exact_mod_cast (show tq - tp ≠ 0 by linarith)
          push_cast; field_simp [hne']; ring
        · rw [min_eq_right hgt.le] at hlo; rw [max_eq_left hgt.le] at hhi
          refine ⟨(u - tq) / (tp - tq), (tp - u) / (tp - tq),
            div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith),
            by field_simp [show tp - tq ≠ 0 by linarith]; ring, ?_⟩
          rw [← hpeq, ← hqeq]; simp only [ClosedSegment.toCurve_apply, Complex.real_smul]
          have hne' : ((tp : ℂ) - (tq : ℂ)) ≠ 0 := by
            exact_mod_cast (show tp - tq ≠ 0 by linarith)
          push_cast; field_simp [hne']; ring
      exact elemSegment_open_disjoint_verts he_elem hu_open hk_mem.2
    have hlex : lexLt e.p e.q := by
      obtain ⟨s₀, -, hes₀⟩ := Finset.mem_biUnion.mp he_elem
      obtain ⟨_, _, _, rfl⟩ := (mem_subSegsOfList_iff s₀ _ e).mp hes₀
      exact canonSeg_lexLt _
    rcases lt_or_gt_of_ne hne_pq with hlt | hgt
    · have hip_lt : ip < iq := by
        by_contra hge; push Not at hge
        have := sort_getElem_le hiq hip hge
        linarith
      have hadj : iq = ip + 1 := by
        by_contra hne1
        have hlt2 : ip + 1 < iq := by omega
        have h1 := sort_getElem_lt hip (by omega : ip + 1 < l.length) (by omega)
        have h2 := sort_getElem_lt (by omega : ip + 1 < l.length) hiq hlt2
        exact hno_between (ip + 1) (by omega)
          ⟨by rw [min_eq_left hlt.le]; linarith, by rw [max_eq_right hlt.le]; linarith⟩
      have hnext_eq : l[ip + 1]'(by omega) = tq := by simp [← hadj, hiqeq]
      have hne_step : l[ip]'(by omega) ≠ l[ip + 1]'(by omega) := by
        rw [hipeq, hnext_eq]; exact hlt.ne
      rw [mem_subSegsOfList_iff]
      refine ⟨ip, by omega, hne_step, ?_⟩
      have hcanon : canonSeg (s.toCurve (l[ip]'hip)) (s.toCurve (l[ip + 1]'(by omega)))
          (s.injective_toCurve.ne hne_step) = canonSeg e.p e.q e.ne := by
        rw [canonSeg_eq_iff]; left
        exact ⟨by rw [hipeq, hpeq], by rw [hnext_eq, hqeq]⟩
      rw [hcanon]; unfold canonSeg; simp [hlex]
    · have hiq_lt : iq < ip := by
        by_contra hge; push Not at hge
        have := sort_getElem_le hip hiq hge
        linarith
      have hadj : ip = iq + 1 := by
        by_contra hne1
        have hlt2 : iq + 1 < ip := by omega
        have h1 := sort_getElem_lt hiq (by omega : iq + 1 < l.length) (by omega)
        have h2 := sort_getElem_lt (by omega : iq + 1 < l.length) hip hlt2
        exact hno_between (iq + 1) (by omega)
          ⟨by rw [min_eq_right hgt.le]; linarith, by rw [max_eq_left hgt.le]; linarith⟩
      have hnext_eq : l[iq + 1]'(by omega) = tp := by simp [← hadj, hipeq]
      have hne_step : l[iq]'(by omega) ≠ l[iq + 1]'(by omega) := by
        rw [hiqeq, hnext_eq]; exact hgt.ne
      rw [mem_subSegsOfList_iff]
      refine ⟨iq, by omega, hne_step, ?_⟩
      have hcanon : canonSeg (s.toCurve (l[iq]'hiq)) (s.toCurve (l[iq + 1]'(by omega)))
          (s.injective_toCurve.ne hne_step) = canonSeg e.p e.q e.ne := by
        rw [canonSeg_eq_iff]; right
        exact ⟨by rw [hiqeq, hqeq], by rw [hnext_eq, hpeq]⟩
      rw [hcanon]; unfold canonSeg; simp [hlex]
  rw [Finset.filter_congr_decidable]
  refine (Finset.card_le_card hsub_union).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  have hper_s : ∀ s ∈ L',
      (subSegsOfList s ((segParams L s).sort (· ≤ ·))).card ≤ 2 * d + 1 := by
    intro s hsL'
    have hcard_l := card_subSegsOfList_le s ((segParams L s).sort (· ≤ ·))
    rw [Finset.length_sort] at hcard_l
    let nbrs := L.filter fun s' ↦ s' ≠ s ∧ (s.toSet ∩ s'.toSet).Nonempty
    have hnbrs_card : nbrs.card ≤ d := by
      convert hdeg s hsL' using 2
      ext x; simp [nbrs]
    let vertBound : Finset ℂ := {s.p, s.q} ∪ nbrs.biUnion fun s' ↦
      if cross2 (s'.q - s'.p) (s.q - s.p) ≠ 0 then {s.toCurve (interParam s s')}
      else {s'.p, s'.q}
    have hvb_sub : (segArrVerts L).filter (fun v ↦ v ∈ s.toSet) ⊆ vertBound := by
      intro v hv
      obtain ⟨hvV, hvs⟩ := Finset.mem_filter.mp hv
      by_cases hvs_end : v = s.p ∨ v = s.q
      · refine Finset.mem_union_left _ ?_
        rcases hvs_end with rfl | rfl <;> simp
      · push Not at hvs_end
        refine Finset.mem_union_right _ ?_
        rcases Finset.mem_union.mp hvV with hEp | hInt
        · obtain ⟨s', hs'L, hvs'⟩ := Finset.mem_biUnion.mp hEp
          have hs'_ne : s' ≠ s := by
            rintro rfl
            rcases Finset.mem_insert.mp hvs' with rfl | hq'
            · exact hvs_end.1 rfl
            · exact hvs_end.2 (Finset.mem_singleton.mp hq')
          have hvs'_mem : v ∈ s'.toSet := by
            rcases Finset.mem_insert.mp hvs' with rfl | hq'
            · exact mem_toSet_left s'
            · rw [Finset.mem_singleton.mp hq']; exact mem_toSet_right s'
          have hs'_nbr : s' ∈ nbrs := Finset.mem_filter.mpr ⟨hs'L, hs'_ne, ⟨v, hvs, hvs'_mem⟩⟩
          refine Finset.mem_biUnion.mpr ⟨s', hs'_nbr, ?_⟩
          split_ifs with hnp
          · rw [← s.image_toCurve_Icc] at hvs
            obtain ⟨t, -, rfl⟩ := hvs
            rw [eq_interParam_of_mem_inter hnp hvs'_mem]
            exact Finset.mem_singleton_self _
          · exact hvs'
        · obtain ⟨⟨s₁, s₂⟩, h12, hif⟩ := Finset.mem_biUnion.mp hInt
          split_ifs at hif with hcond
          · rw [Finset.mem_singleton] at hif
            obtain ⟨hs₁L, hs₂L⟩ := Finset.mem_product.mp h12
            have hnp_or : cross2 (s₁.q - s₁.p) (s.q - s.p) ≠ 0 ∨
                cross2 (s₂.q - s₂.p) (s.q - s.p) ≠ 0 := by
              by_contra hboth
              push Not at hboth
              apply hcond.1
              have hs_ne : s.q - s.p ≠ 0 := sub_ne_zero.mpr s.ne.symm
              have hre_or : (s.q - s.p).re ≠ 0 ∨ (s.q - s.p).im ≠ 0 := by
                by_contra h0; push Not at h0; exact hs_ne (Complex.ext h0.1 h0.2)
              simp only [cross2_apply] at hboth ⊢
              rcases hre_or with hre | him
              · have h1 : (s₁.q - s₁.p).im =
                    (s₁.q - s₁.p).re * (s.q - s.p).im / (s.q - s.p).re := by
                  field_simp [hre]; linarith [hboth.1]
                have h2 : (s₂.q - s₂.p).im =
                    (s₂.q - s₂.p).re * (s.q - s.p).im / (s.q - s.p).re := by
                  field_simp [hre]; linarith [hboth.2]
                rw [h1, h2]; ring
              · have h1 : (s₁.q - s₁.p).re =
                    (s₁.q - s₁.p).im * (s.q - s.p).re / (s.q - s.p).im := by
                  field_simp [him]; linarith [hboth.1]
                have h2 : (s₂.q - s₂.p).re =
                    (s₂.q - s₂.p).im * (s.q - s.p).re / (s.q - s.p).im := by
                  field_simp [him]; linarith [hboth.2]
                rw [h1, h2]; ring
            have haux : ∀ s' ∈ L, cross2 (s'.q - s'.p) (s.q - s.p) ≠ 0 → v ∈ s'.toSet →
                v ∈ nbrs.biUnion fun s' ↦
                  if cross2 (s'.q - s'.p) (s.q - s.p) ≠ 0 then {s.toCurve (interParam s s')}
                  else {s'.p, s'.q} := by
              intro s' hs'L hnp hvs'
              have hne_s : s' ≠ s := by
                rintro rfl
                apply hnp
                simp [cross2_apply]; ring
              refine Finset.mem_biUnion.mpr ⟨s',
                Finset.mem_filter.mpr ⟨hs'L, hne_s, ⟨v, hvs, hvs'⟩⟩, ?_⟩
              rw [ite_eq_left hnp, Finset.mem_singleton]
              rw [← s.image_toCurve_Icc] at hvs
              obtain ⟨t, -, rfl⟩ := hvs
              rw [eq_interParam_of_mem_inter hnp hvs']
            rcases hnp_or with hnp1 | hnp2
            · exact haux s₁ hs₁L hnp1 (hif ▸ hcond.2.1)
            · exact haux s₂ hs₂L hnp2 (hif ▸ hcond.2.2)
          · simp at hif
    have hvb_card : vertBound.card ≤ 2 + 2 * d := by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 : ({s.p, s.q} : Finset ℂ).card ≤ 2 := Finset.card_le_two
      have h2 : (nbrs.biUnion fun s' ↦
          if cross2 (s'.q - s'.p) (s.q - s.p) ≠ 0 then {s.toCurve (interParam s s')}
          else {s'.p, s'.q}).card ≤ 2 * d := by
        refine Finset.card_biUnion_le.trans ?_
        calc ∑ s' ∈ nbrs, (if cross2 (s'.q - s'.p) (s.q - s.p) ≠ 0 then
              ({s.toCurve (interParam s s')} : Finset ℂ) else {s'.p, s'.q}).card
            ≤ ∑ _s' ∈ nbrs, 2 := Finset.sum_le_sum fun _ _ ↦ by
              split_ifs
              · simp
              · exact Finset.card_le_two
          _ = nbrs.card * 2 := by simp
          _ ≤ 2 * d := by omega
      omega
    have hsp_card : (segParams L s).card ≤ 2 * d + 2 := by
      refine Finset.card_image_le.trans ?_
      exact (Finset.card_le_card hvb_sub).trans (by omega)
    omega
  calc ∑ s ∈ L', (subSegsOfList s ((segParams L s).sort (· ≤ ·))).card
      ≤ ∑ _s ∈ L', (2 * d + 1) := Finset.sum_le_sum hper_s
    _ = L'.card * (2 * d + 1) := by simp

/-! ### Left and right side faces of an elementary subsegment -/

/-- Positive clearance radius around a point `p ∈ openSegment ℝ e.p e.q` avoiding all other
elementary subsegments of `L` and both endpoints `e.p, e.q`. -/
theorem exists_elemSegment_local_ball {L : Finset ClosedSegment} {e : ClosedSegment}
    (he : e ∈ elemSegments L) {p : ℂ} (hp : p ∈ openSegment ℝ e.p e.q) :
    ∃ ε > 0, Metric.ball p ε ∩ unionObjects ClosedSegment.toSet L =
      Metric.ball p ε ∩ e.toSet ∧
      ∀ w ∈ Metric.ball p ε, w ∈ e.toSet ↔ segDet e w = 0 := by
  classical
  let Kother : Set ℂ := ⋃ e' ∈ (elemSegments L).erase e, e'.toSet
  have hKother_closed : IsClosed Kother :=
    (Finset.isCompact_biUnion _ fun e' _ ↦ e'.isCompact_toSet).isClosed
  have hp_not_other : p ∉ Kother := by
    intro hmem
    simp only [Kother, Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨e', he', hpe'⟩ := hmem
    obtain ⟨hne, he'm⟩ := Finset.mem_erase.mp he'
    exact Set.disjoint_left.mp (elemSegment_open_disjoint_other he he'm hne.symm) hp hpe'
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hKother_closed.isOpen_compl p hp_not_other
  have hp_ne_p : p ≠ e.p := by
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hp
    intro h
    have h0 : b • (e.q - e.p) = 0 := by
      have : a • e.p + b • e.q - e.p = b • (e.q - e.p) := by
        have ha' : a = 1 - b := by linarith
        rw [ha', sub_smul, one_smul, smul_sub]; abel
      rw [← this, hcomb, h, sub_self]
    exact (smul_eq_zero.mp h0).elim (fun hb0 ↦ hb.ne' hb0)
      (fun hqp ↦ e.ne (sub_eq_zero.mp hqp).symm)
  have hp_ne_q : p ≠ e.q := by
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hp
    intro h
    have h0 : a • (e.p - e.q) = 0 := by
      have : a • e.p + b • e.q - e.q = a • (e.p - e.q) := by
        have hb' : b = 1 - a := by linarith
        rw [hb', sub_smul, one_smul, smul_sub]; abel
      rw [← this, hcomb, h, sub_self]
    exact (smul_eq_zero.mp h0).elim (fun ha0 ↦ ha.ne' ha0) (fun hpq ↦ e.ne (sub_eq_zero.mp hpq))
  set d_end : ℝ := min (dist p e.p) (dist p e.q)
  have hd_pos : 0 < d_end := lt_min (dist_pos.mpr hp_ne_p) (dist_pos.mpr hp_ne_q)
  set ε : ℝ := min ε₁ d_end
  have hε : 0 < ε := lt_min hε₁ hd_pos
  refine ⟨ε, hε, ?_, ?_⟩
  · ext w
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨hw, hwK⟩
      refine ⟨hw, ?_⟩
      rw [← unionObjects_elemSegments L, mem_unionObjects_iff] at hwK
      obtain ⟨e', he', hwe'⟩ := hwK
      by_cases heq : e' = e
      · exact heq ▸ hwe'
      · exfalso
        have hw1 : w ∈ Metric.ball p ε₁ := Metric.ball_subset_ball (min_le_left _ _) hw
        exact hball₁ hw1 (Set.mem_biUnion (Finset.mem_erase.mpr ⟨heq, he'⟩) hwe')
    · rintro ⟨hw, hwe⟩
      refine ⟨hw, ?_⟩
      rw [← unionObjects_elemSegments L]
      exact mem_unionObjects_iff.mpr ⟨e, he, hwe⟩
  · intro w hw
    constructor
    · intro hwe
      rw [← e.image_toCurve_Icc] at hwe
      obtain ⟨t, -, rfl⟩ := hwe
      exact segDet_toCurve e t
    · intro h0
      obtain ⟨t, rfl⟩ := (segDet_eq_zero_iff e w).mp h0
      rw [← e.image_toCurve_Icc]
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hp
      have hp_eq : p = e.toCurve b := by
        rw [← hcomb]; simp only [ClosedSegment.toCurve_apply, Complex.real_smul]
        linear_combination e.p * (by exact_mod_cast hab : (a : ℂ) + (b : ℂ) = 1)
      have hlt_dist : dist p (e.toCurve t) < d_end :=
        lt_of_lt_of_le (by rw [dist_comm]; exact Metric.mem_ball.mp hw) (min_le_right _ _)
      have hnorm_pos : 0 < ‖e.q - e.p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e.ne.symm)
      refine ⟨t, ⟨?_, ?_⟩, rfl⟩
      · by_contra hlt; push Not at hlt
        have hdpw : dist p (e.toCurve t) = (b - t) * ‖e.q - e.p‖ := by
          rw [hp_eq, dist_eq_norm]
          have hsub : e.toCurve b - e.toCurve t = (b - t) • (e.q - e.p) := by
            simp only [ClosedSegment.toCurve_apply, Complex.real_smul]; push_cast; ring
          rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
        have hdpe : dist p e.p = b * ‖e.q - e.p‖ := by
          rw [hp_eq, dist_eq_norm]
          have hsub : e.toCurve b - e.p = b • (e.q - e.p) := by
            simp only [ClosedSegment.toCurve_apply]; abel
          rw [hsub, norm_smul, Real.norm_of_nonneg hb.le]
        have hle_ep : d_end ≤ dist p e.p := min_le_left _ _
        nlinarith
      · by_contra hgt; push Not at hgt
        have hdpw : dist p (e.toCurve t) = (t - b) * ‖e.q - e.p‖ := by
          rw [hp_eq, dist_eq_norm]
          have hsub : e.toCurve b - e.toCurve t = -(t - b) • (e.q - e.p) := by
            simp only [ClosedSegment.toCurve_apply, Complex.real_smul]; push_cast; ring
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
        have hdpe : dist p e.q = (1 - b) * ‖e.q - e.p‖ := by
          rw [hp_eq, dist_eq_norm]
          have hsub : e.toCurve b - e.q = -(1 - b) • (e.q - e.p) := by
            simp only [ClosedSegment.toCurve_apply, Complex.real_smul]; push_cast; ring
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
        have hle_eq : d_end ≤ dist p e.q := min_le_right _ _
        nlinarith

/-- Left unit normal `I * (e.q - e.p) / ‖e.q - e.p‖` of a closed segment `e`. -/
noncomputable def leftNormal (e : ClosedSegment) : ℂ :=
  ((‖e.q - e.p‖⁻¹ : ℝ) : ℂ) * (Complex.I * (e.q - e.p))

theorem norm_leftNormal (e : ClosedSegment) : ‖leftNormal e‖ = 1 := by
  have hpos : 0 < ‖e.q - e.p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e.ne.symm)
  simp only [leftNormal, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    Complex.norm_I, one_mul, inv_mul_cancel₀ hpos.ne']

theorem segDet_add_leftNormal (e : ClosedSegment) {p : ℂ} (hp : segDet e p = 0) (δ : ℝ) :
    segDet e (p + δ • leftNormal e) = δ * ‖e.q - e.p‖ := by
  have hpos : 0 < ‖e.q - e.p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e.ne.symm)
  rw [segDet_add_smul, hp, zero_add]
  have hcross : cross2 (e.q - e.p) (leftNormal e) = ‖e.q - e.p‖ := by
    simp only [leftNormal, cross2_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, add_zero,
      zero_sub]
    have hsq : (e.q - e.p).re * (e.q - e.p).re + (e.q - e.p).im * (e.q - e.p).im =
        ‖e.q - e.p‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    field_simp [hpos.ne']
    linear_combination hsq
  rw [hcross]

private theorem exists_mid_local_ball {L : Finset ClosedSegment} {e : ClosedSegment}
    (he : e ∈ elemSegments L) :
    ∃ ε > 0, Metric.ball (e.toCurve (1 / 2)) ε ∩ unionObjects ClosedSegment.toSet L =
      Metric.ball (e.toCurve (1 / 2)) ε ∩ e.toSet ∧
      ∀ w ∈ Metric.ball (e.toCurve (1 / 2)) ε, w ∈ e.toSet ↔ segDet e w = 0 := by
  apply exists_elemSegment_local_ball he
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [ClosedSegment.toCurve_apply, Complex.real_smul]; push_cast; ring

/-- The connected component (face) immediately to the **left** (`segDet e > 0`) of an elementary
subsegment `e ∈ elemSegments L` (defaults to `outerFace` when `e ∉ elemSegments L`). -/
noncomputable def leftFace (L : Finset ClosedSegment) (e : ClosedSegment) :
    ConnectedComponents ↥(unionObjects ClosedSegment.toSet L)ᶜ := by
  classical
  exact if he : e ∈ elemSegments L then
    let hball := exists_mid_local_ball he
    let ε := hball.choose
    let hε := hball.choose_spec.1
    let z := e.toCurve (1 / 2) + (ε / 2) • leftNormal e
    have hz_ball : z ∈ Metric.ball (e.toCurve (1 / 2)) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [z, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ ε / 2), norm_leftNormal, mul_one]
      linarith
    have hz_compl : z ∈ (unionObjects ClosedSegment.toSet L)ᶜ := by
      intro hzK
      have hze : z ∈ e.toSet := (Set.ext_iff.mp hball.choose_spec.2.1 z).mp ⟨hz_ball, hzK⟩ |>.2
      have h0 : segDet e z = 0 := (hball.choose_spec.2.2 z hz_ball).mp hze
      rw [segDet_add_leftNormal e (segDet_toCurve e (1 / 2))] at h0
      have hpos : 0 < (ε / 2) * ‖e.q - e.p‖ :=
        mul_pos (by positivity) (norm_pos_iff.mpr (sub_ne_zero.mpr e.ne.symm))
      linarith
    ConnectedComponents.mk ⟨z, hz_compl⟩
  else
    outerFace (unionObjects ClosedSegment.toSet L)
      (isCompact_unionObjects fun s _ ↦ s.isCompact_toSet)

/-- The connected component (face) immediately to the **right** (`segDet e < 0`) of an elementary
subsegment `e ∈ elemSegments L` (defaults to `outerFace` when `e ∉ elemSegments L`). -/
noncomputable def rightFace (L : Finset ClosedSegment) (e : ClosedSegment) :
    ConnectedComponents ↥(unionObjects ClosedSegment.toSet L)ᶜ := by
  classical
  exact if he : e ∈ elemSegments L then
    let hball := exists_mid_local_ball he
    let ε := hball.choose
    let hε := hball.choose_spec.1
    let z := e.toCurve (1 / 2) + (-(ε / 2)) • leftNormal e
    have hz_ball : z ∈ Metric.ball (e.toCurve (1 / 2)) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ ε / 2), norm_leftNormal, mul_one]
      linarith
    have hz_compl : z ∈ (unionObjects ClosedSegment.toSet L)ᶜ := by
      intro hzK
      have hze : z ∈ e.toSet := (Set.ext_iff.mp hball.choose_spec.2.1 z).mp ⟨hz_ball, hzK⟩ |>.2
      have h0 : segDet e z = 0 := (hball.choose_spec.2.2 z hz_ball).mp hze
      rw [segDet_add_leftNormal e (segDet_toCurve e (1 / 2))] at h0
      have hneg : -(ε / 2) * ‖e.q - e.p‖ < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (norm_pos_iff.mpr (sub_ne_zero.mpr e.ne.symm))
      linarith
    ConnectedComponents.mk ⟨z, hz_compl⟩
  else
    outerFace (unionObjects ClosedSegment.toSet L)
      (isCompact_unionObjects fun s _ ↦ s.isCompact_toSet)

/-- Along the entire open interior of `e ∈ elemSegments L`, every local half-ball on the left
(`segDet e > 0`) lies inside `faceSet (leftFace L e)` and every local half-ball on the right
(`segDet e < 0`) lies inside `faceSet (rightFace L e)`. -/
theorem local_halfBall_subset_sideFaces {L : Finset ClosedSegment} {e : ClosedSegment}
    (he : e ∈ elemSegments L) {p : ℂ} (hp : p ∈ openSegment ℝ e.p e.q) {ε : ℝ} (hε : 0 < ε)
    (hinter : Metric.ball p ε ∩ unionObjects ClosedSegment.toSet L = Metric.ball p ε ∩ e.toSet)
    (hdet : ∀ w ∈ Metric.ball p ε, w ∈ e.toSet ↔ segDet e w = 0) :
    (∀ w ∈ Metric.ball p ε, 0 < segDet e w → w ∈ faceSet (leftFace L e)) ∧
    (∀ w ∈ Metric.ball p ε, segDet e w < 0 → w ∈ faceSet (rightFace L e)) := by
  classical
  let K := unionObjects ClosedSegment.toSet L
  have hhalf_convex : ∀ (q : ℂ) (ρ : ℝ) (sgn : ℝ),
      Metric.ball q ρ ∩ K = Metric.ball q ρ ∩ e.toSet →
      (∀ w ∈ Metric.ball q ρ, w ∈ e.toSet ↔ segDet e w = 0) →
      Convex ℝ {w : ℂ | w ∈ Metric.ball q ρ ∧ 0 < sgn * segDet e w} ∧
      {w : ℂ | w ∈ Metric.ball q ρ ∧ 0 < sgn * segDet e w} ⊆ Kᶜ := by
    intro q ρ sgn hint hdt
    refine ⟨?_, ?_⟩
    · rintro w₁ ⟨hb1, hp1⟩ w₂ ⟨hb2, hp2⟩ a b ha hb hab
      refine ⟨convex_ball q ρ hb1 hb2 ha hb hab, ?_⟩
      rw [segDet_affine e a b w₁ w₂ hab]
      have : sgn * (a * segDet e w₁ + b * segDet e w₂) =
          a * (sgn * segDet e w₁) + b * (sgn * segDet e w₂) := by ring
      rw [this]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1' : b = 1 := by linarith
        subst hb1'; linarith
      · nlinarith
    · rintro w ⟨hbw, hpos⟩ hwK
      have hwe : w ∈ e.toSet := (Set.ext_iff.mp hint w).mp ⟨hbw, hwK⟩ |>.2
      have h0 := (hdt w hbw).mp hwe
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
  set mid : ℂ := e.toCurve (1 / 2)
  have hmid_open : mid ∈ openSegment ℝ e.p e.q := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [mid, ClosedSegment.toCurve_apply, Complex.real_smul]; push_cast; ring
  have hstrip : ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball ((1 - t) • p + t • mid) δ ∩ K =
        Metric.ball ((1 - t) • p + t • mid) δ ∩ e.toSet ∧
      ∀ w ∈ Metric.ball ((1 - t) • p + t • mid) δ, w ∈ e.toSet ↔ segDet e w = 0 := by
    let Kother : Set ℂ := ⋃ e' ∈ (elemSegments L).erase e, e'.toSet
    let Kbad : Set ℂ := {e.p, e.q} ∪ Kother
    have hKbad_closed : IsClosed Kbad :=
      (isClosed_singleton.union isClosed_singleton).union
        (Finset.isCompact_biUnion _ fun e' _ ↦ e'.isCompact_toSet).isClosed
    have hseg_comp : IsCompact (segment ℝ p mid) := by
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) • p + t • mid)
    have hseg_sub_open : segment ℝ p mid ⊆ openSegment ℝ e.p e.q :=
      (convex_openSegment e.p e.q).segment_subset hp hmid_open
    have hdisj_bad : Disjoint (segment ℝ p mid) Kbad := by
      rw [Set.disjoint_left]
      intro q hq hqbad
      have hq_open := hseg_sub_open hq
      rcases hqbad with (rfl | rfl) | hko
      · exact elemSegment_open_disjoint_verts he hq_open (elemSegment_endpoints_mem_verts he).1
      · exact elemSegment_open_disjoint_verts he hq_open (elemSegment_endpoints_mem_verts he).2
      · simp only [Kother, Set.mem_iUnion, exists_prop] at hko
        obtain ⟨e', he', hqe'⟩ := hko
        obtain ⟨hne, he'm⟩ := Finset.mem_erase.mp he'
        exact Set.disjoint_left.mp (elemSegment_open_disjoint_other he he'm hne.symm) hq_open hqe'
    obtain ⟨δ, hδ, hthick⟩ := hseg_comp.exists_thickening_subset_open hKbad_closed.isOpen_compl
      (fun q hq ↦ Set.disjoint_left.mp hdisj_bad hq)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    set q := (1 - t) • p + t • mid
    have hq_seg : q ∈ segment ℝ p mid := segment_eq_image ℝ p mid ▸ ⟨t, ht, rfl⟩
    have hq_open : q ∈ openSegment ℝ e.p e.q := hseg_sub_open hq_seg
    have hball_bad : Metric.ball q δ ⊆ Kbadᶜ := fun w hw ↦
      hthick (Metric.mem_thickening_iff.mpr ⟨q, hq_seg, Metric.mem_ball.mp hw⟩)
    refine ⟨?_, ?_⟩
    · ext w
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨hw, hwK⟩
        refine ⟨hw, ?_⟩
        dsimp only [K] at hwK
        rw [← unionObjects_elemSegments L, mem_unionObjects_iff] at hwK
        obtain ⟨e', he', hwe'⟩ := hwK
        by_cases heq : e' = e
        · exact heq ▸ hwe'
        · exfalso
          exact hball_bad hw (Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨heq, he'⟩) hwe'))
      · rintro ⟨hw, hwe⟩
        refine ⟨hw, ?_⟩
        dsimp only [K]
        rw [← unionObjects_elemSegments L]
        exact mem_unionObjects_iff.mpr ⟨e, he, hwe⟩
    · intro w hw
      constructor
      · intro hwe
        rw [← e.image_toCurve_Icc] at hwe
        obtain ⟨u, -, rfl⟩ := hwe
        exact segDet_toCurve e u
      · intro h0
        obtain ⟨u, rfl⟩ := (segDet_eq_zero_iff e w).mp h0
        rw [← e.image_toCurve_Icc]
        obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hq_open
        have hq_eq : q = e.toCurve b := by
          rw [← hcomb]; simp only [ClosedSegment.toCurve_apply, Complex.real_smul]
          linear_combination e.p * (by exact_mod_cast hab : (a : ℂ) + (b : ℂ) = 1)
        have hdp_ge : δ ≤ dist q e.p := by
          by_contra hlt; push Not at hlt
          exact hball_bad (Metric.mem_ball.mpr (by rw [dist_comm]; exact hlt)) (Or.inl (Or.inl rfl))
        have hdq_ge : δ ≤ dist q e.q := by
          by_contra hlt; push Not at hlt
          exact hball_bad (Metric.mem_ball.mpr (by rw [dist_comm]; exact hlt)) (Or.inl (Or.inr rfl))
        have hnorm_pos : 0 < ‖e.q - e.p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e.ne.symm)
        have h3 : dist q (e.toCurve u) < δ := by rw [dist_comm]; exact Metric.mem_ball.mp hw
        refine ⟨u, ⟨?_, ?_⟩, rfl⟩
        · by_contra hlt; push Not at hlt
          have h1 : dist q (e.toCurve u) = (b - u) * ‖e.q - e.p‖ := by
            rw [hq_eq, dist_eq_norm]
            have : e.toCurve b - e.toCurve u = (b - u) • (e.q - e.p) := by
              simp only [ClosedSegment.toCurve_apply, Complex.real_smul]; push_cast; ring
            rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
          have h2 : dist q e.p = b * ‖e.q - e.p‖ := by
            rw [hq_eq, dist_eq_norm]
            have : e.toCurve b - e.p = b • (e.q - e.p) := by
              simp only [ClosedSegment.toCurve_apply]; abel
            rw [this, norm_smul, Real.norm_of_nonneg hb.le]
          nlinarith
        · by_contra hgt; push Not at hgt
          have h1 : dist q (e.toCurve u) = (u - b) * ‖e.q - e.p‖ := by
            rw [hq_eq, dist_eq_norm]
            have : e.toCurve b - e.toCurve u = -(u - b) • (e.q - e.p) := by
              simp only [ClosedSegment.toCurve_apply, Complex.real_smul]; push_cast; ring
            rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
          have h2 : dist q e.q = (1 - b) * ‖e.q - e.p‖ := by
            rw [hq_eq, dist_eq_norm]
            have : e.toCurve b - e.q = -(1 - b) • (e.q - e.p) := by
              simp only [ClosedSegment.toCurve_apply, Complex.real_smul]; push_cast; ring
            rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
          nlinarith
  obtain ⟨δ, hδ, hstrip_spec⟩ := hstrip
  set hmid_ball := exists_mid_local_ball he
  set ε₀ := hmid_ball.choose
  have hε₀ : 0 < ε₀ := hmid_ball.choose_spec.1
  set r : ℝ := min (min ε ε₀) δ / 2
  have hr : 0 < r := by positivity
  have hr_lt_ε : r < ε := by
    have : r < min (min ε ε₀) δ := by simp only [r]; linarith [lt_min (lt_min hε hε₀) hδ]
    exact lt_of_lt_of_le this ((min_le_left _ _).trans (min_le_left _ _))
  have hr_lt_ε₀ : r < ε₀ := by
    have : r < min (min ε ε₀) δ := by simp only [r]; linarith [lt_min (lt_min hε hε₀) hδ]
    exact lt_of_lt_of_le this ((min_le_left _ _).trans (min_le_right _ _))
  have hr_lt_δ : r < δ := by
    have : r < min (min ε ε₀) δ := by simp only [r]; linarith [lt_min (lt_min hε hε₀) hδ]
    exact lt_of_lt_of_le this (min_le_right _ _)
  have hp_det0 : segDet e p = 0 := (hdet p (Metric.mem_ball_self hε)).mp
    (openSegment_subset_toSet e hp)
  have hnorm_pos : 0 < ‖e.q - e.p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e.ne.symm)
  have hside_gen : ∀ (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1),
      ∀ (w : ℂ), w ∈ Metric.ball p ε → 0 < sgn * segDet e w →
        w ∈ faceSet (ConnectedComponents.mk
          ⟨mid + (sgn * (ε₀ / 2)) • leftNormal e, by
            intro hzK
            have hzb : mid + (sgn * (ε₀ / 2)) • leftNormal e ∈ Metric.ball mid ε₀ := by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_leftNormal,
                mul_one, Real.norm_eq_abs, abs_mul]
              rcases hsgn with rfl | rfl <;>
                simp [abs_of_pos (by positivity : 0 < ε₀ / 2)] <;> linarith
            have hze := (Set.ext_iff.mp hmid_ball.choose_spec.2.1 _).mp ⟨hzb, hzK⟩ |>.2
            have h0 := (hmid_ball.choose_spec.2.2 _ hzb).mp hze
            rw [segDet_add_leftNormal e (segDet_toCurve e (1 / 2))] at h0
            rcases hsgn with rfl | rfl <;> nlinarith⟩) := by
    intro sgn hsgn w hw hpos
    have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsq_sgn : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    obtain ⟨hc_p, hsub_p⟩ := hhalf_convex p ε sgn hinter hdet
    have hpr_mem : p + (sgn * r) • leftNormal e ∈
        {u : ℂ | u ∈ Metric.ball p ε ∧ 0 < sgn * segDet e u} := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_mul, habs_sgn, one_mul, abs_of_pos hr, norm_leftNormal, mul_one]
        exact hr_lt_ε
      · rw [segDet_add_leftNormal e hp_det0]
        have : sgn * (sgn * r * ‖e.q - e.p‖) = (sgn * sgn) * (r * ‖e.q - e.p‖) := by ring
        rw [this, hsq_sgn, one_mul]; exact mul_pos hr hnorm_pos
    have hstrip_path : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) • p + t • mid + (sgn * r) • leftNormal e ∈ Kᶜ := by
      intro t ht hzK
      set q := (1 - t) • p + t • mid
      have hqb : q + (sgn * r) • leftNormal e ∈ Metric.ball q δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_mul, habs_sgn, one_mul, abs_of_pos hr, norm_leftNormal, mul_one]
        exact hr_lt_δ
      have hqe : q + (sgn * r) • leftNormal e ∈ e.toSet :=
        (Set.ext_iff.mp (hstrip_spec t ht).1 _).mp ⟨hqb, hzK⟩ |>.2
      have h0 := ((hstrip_spec t ht).2 _ hqb).mp hqe
      have hq_det : segDet e q = 0 := by
        rw [segDet_affine e (1 - t) t p mid (by ring), hp_det0, segDet_toCurve e (1 / 2)]
        ring
      rw [segDet_add_leftNormal e hq_det] at h0
      rcases hsgn with rfl | rfl <;> nlinarith
    obtain ⟨hc_m, hsub_m⟩ := hhalf_convex mid ε₀ sgn hmid_ball.choose_spec.2.1
      hmid_ball.choose_spec.2.2
    have hmr_mem : mid + (sgn * r) • leftNormal e ∈
        {u : ℂ | u ∈ Metric.ball mid ε₀ ∧ 0 < sgn * segDet e u} := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_mul, habs_sgn, one_mul, abs_of_pos hr, norm_leftNormal, mul_one]
        exact hr_lt_ε₀
      · rw [segDet_add_leftNormal e (segDet_toCurve e (1 / 2))]
        have : sgn * (sgn * r * ‖e.q - e.p‖) = (sgn * sgn) * (r * ‖e.q - e.p‖) := by ring
        rw [this, hsq_sgn, one_mul]; exact mul_pos hr hnorm_pos
    have hm0_mem : mid + (sgn * (ε₀ / 2)) • leftNormal e ∈
        {u : ℂ | u ∈ Metric.ball mid ε₀ ∧ 0 < sgn * segDet e u} := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_mul, habs_sgn, one_mul, abs_of_pos (by positivity : 0 < ε₀ / 2), norm_leftNormal,
          mul_one]
        linarith
      · rw [segDet_add_leftNormal e (segDet_toCurve e (1 / 2))]
        have : sgn * (sgn * (ε₀ / 2) * ‖e.q - e.p‖) = (sgn * sgn) * ((ε₀ / 2) * ‖e.q - e.p‖) := by
          ring
        rw [this, hsq_sgn, one_mul]; exact mul_pos (by positivity) hnorm_pos
    rw [faceSet_mk_eq_connectedComponentIn]
    have hcc3 : mid + (sgn * r) • leftNormal e ∈
        connectedComponentIn Kᶜ (mid + (sgn * (ε₀ / 2)) • leftNormal e) :=
      hc_m.isPreconnected.subset_connectedComponentIn hm0_mem hsub_m hmr_mem
    let γ : ℝ → ℂ := fun t ↦ (1 - t) • p + t • mid + (sgn * r) • leftNormal e
    have hγ_conn : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).isPreconnected.image γ
        (by unfold γ; fun_prop : Continuous γ).continuousOn
    have hγ_sub : γ '' Set.Icc (0 : ℝ) 1 ⊆ Kᶜ := by
      rintro _ ⟨t, ht, rfl⟩; exact hstrip_path t ht
    have hcc2 : p + (sgn * r) • leftNormal e ∈
        connectedComponentIn Kᶜ (mid + (sgn * r) • leftNormal e) := by
      have h1 : γ 1 = mid + (sgn * r) • leftNormal e := by simp [γ]
      have h0 : γ 0 = p + (sgn * r) • leftNormal e := by simp [γ]
      rw [← h0, ← h1]
      exact hγ_conn.subset_connectedComponentIn ⟨1, by norm_num, rfl⟩ hγ_sub ⟨0, by norm_num, rfl⟩
    have hcc1 : w ∈ connectedComponentIn Kᶜ (p + (sgn * r) • leftNormal e) :=
      hc_p.isPreconnected.subset_connectedComponentIn hpr_mem hsub_p ⟨hw, hpos⟩
    rw [connectedComponentIn_eq hcc3, connectedComponentIn_eq hcc2]
    exact hcc1
  constructor
  · intro w hw hpos
    have h := hside_gen 1 (Or.inl rfl) w hw (by linarith)
    simpa only [leftFace, he, ↓reduceDIte, one_mul] using h
  · intro w hw hneg
    have h := hside_gen (-1) (Or.inr rfl) w hw (by linarith)
    simpa only [rightFace, he, ↓reduceDIte, neg_one_mul] using h

end ElementarySegments

end Papers.arxiv_2402_17322
