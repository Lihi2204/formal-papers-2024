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

public import Papers.arxiv_2402_17322.OuterFaceGapDS

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Concat

/-!
# Guibas–Sharir–Sifrony Outer-Face Circulation Complexity Bound

This module completes the `O(λ_{s+2}(n))` outer-face circulation bound for any finite family of
`s`-intersecting `PlanarCurve`s (`1 ≤ s`, `main.tex:254-263`, `main.tex:544`):

## Main results

- `exists_outerFace_chord_circulation`: constructs a finite set `chords : Finset (CurveSubarc ι)`
  of directed curve subarcs on `S` with endpoints in `curveArrVerts S curve hpw`, cardinality at
  most `2 * dsMax (s + 2) (4 * S.card)`, pairwise disjoint open parameter intervals on each
  oriented curve, exact vertex flow conservation, and exact winding number `1` (both complex
  `windingNumber` and integer `arcIntWind`) on every point enclosed by `S`.
-/

public section

namespace Papers.arxiv_2402_17322

open Complex Metric Set Topology
open TauCeti TauCeti.Contour

section OuterFaceTheorem

private theorem windingNumber_Icc_sum_pts (c : PlanarCurve) (pts : List ℝ)
    (hmem : ∀ k (hk : k < pts.length), pts[k]'hk ∈ Set.Icc (0 : ℝ) 1)
    (hstrict : ∀ a b (ha : a < pts.length) (hb : b < pts.length), a < b → pts[a]'ha < pts[b]'hb)
    {q : ℂ} (hq : q ∉ c.toSet) :
    ∀ (a b : ℕ) (hab : a ≤ b) (hb : b + 1 < pts.length),
      windingNumber c.gamma (pts[a]'(by omega)) (pts[b + 1]'hb) q =
        ∑ k ∈ Finset.Icc a b,
          if hk : k + 1 < pts.length then
            windingNumber c.gamma (pts[k]'(by omega)) (pts[k + 1]'hk) q
          else 0 := by
  intro a b
  induction b with
  | zero =>
    intro hab hb
    have ha0 : a = 0 := by omega
    subst ha0; simp [dite_eq_left hb]
  | succ b ih =>
    intro hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [dite_eq_left hb]
    · have hab' : a ≤ b := by omega
      have hsub1 : uIcc (pts[a]'(by omega)) (pts[b + 1]'(by omega)) ⊆ uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le (hstrict a (b + 1) (by omega) (by omega) (by omega)).le,
          Set.uIcc_of_le (zero_le_one' ℝ)]
        exact Set.Icc_subset_Icc (hmem a (by omega)).1 (hmem (b + 1) (by omega)).2
      have hsub2 : uIcc (pts[b + 1]'(by omega)) (pts[b + 2]'hb) ⊆ uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le (hstrict (b + 1) (b + 2) (by omega) hb (by omega)).le,
          Set.uIcc_of_le (zero_le_one' ℝ)]
        exact Set.Icc_subset_Icc (hmem (b + 1) (by omega)).1 (hmem (b + 2) hb).2
      have hq_uIcc : q ∉ c.gamma '' uIcc (0 : ℝ) 1 := by
        rwa [Set.uIcc_of_le (zero_le_one' ℝ), ← PlanarCurve.toSet_eq]
      have hcat := (c.ac.mono hsub1).windingNumber_concat (c.ac.mono hsub2)
        (fun h ↦ hq_uIcc (Set.image_mono hsub1 h)) (fun h ↦ hq_uIcc (Set.image_mono hsub2 h))
      rw [hcat, ih hab' (by omega), Finset.sum_Icc_succ_top (by omega : a ≤ b + 1),
        dite_eq_left hb]

private theorem sum_div_Icc_pts (c : PlanarCurve) (pts : List ℝ) (v : ℂ) :
    ∀ (a b : ℕ) (hab : a ≤ b) (hb : b + 1 < pts.length),
      ∑ k ∈ Finset.Icc a b,
        (if hk : k + 1 < pts.length then
          ((if c.gamma (pts[k]'(by omega)) = v then (1 : ℤ) else 0) -
           (if c.gamma (pts[k + 1]'hk) = v then 1 else 0))
        else 0) =
        (if c.gamma (pts[a]'(by omega)) = v then (1 : ℤ) else 0) -
        (if c.gamma (pts[b + 1]'hb) = v then 1 else 0) := by
  intro a b
  induction b with
  | zero =>
    intro hab hb
    have ha0 : a = 0 := by omega
    subst ha0; simp [dite_eq_left hb]
  | succ b ih =>
    intro hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [dite_eq_left hb]
    · rw [Finset.sum_Icc_succ_top (by omega : a ≤ b + 1), ih (by omega) (by omega),
        dite_eq_left hb]
      ring

private theorem sep_by_nonOuter {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {curve : ι → PlanarCurve} {s : ℕ}
    {hpw : PairwiseInterBound s S curve} (F : OuterFaceFeelerSystem S curve hpw)
    (α : ι × Bool) (h : Bool) (ks : Finset ℕ)
    (hks_mem : ∀ k ∈ ks, ∃ j : Fin F.N, F.fOf j = (α, k) ∧ F.halfOf j = h)
    (hks_sep : ∀ k₁ ∈ ks, ∀ k₂ ∈ ks, k₁ < k₂ → ∃ m, k₁ < m ∧ m < k₂ ∧ F.dirRightF α m ≠ F.F_out) :
    ks.card ≤ (dedupAdj F.W4).count (α, h) := by
  classical
  have hW4_len : F.W4.length = F.N := F.W4_length
  have hW4_get : ∀ r : Fin F.W4.length, F.W4[r.1]'r.2 = F.letter4 ⟨r.1, hW4_len ▸ r.2⟩ := fun r ↦
    F.W4_getElem r.1 r.2
  let kList : List ℕ := ks.sort (· ≤ ·)
  have hkList_len : kList.length = ks.card := Finset.length_sort _
  have hkList_strict : ∀ p q (hp : p < kList.length) (hq : q < kList.length), p < q →
      kList[p]'hp < kList[q]'hq := fun p q hp hq hpq ↦
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp (Finset.pairwise_sort ks (· ≤ ·)) p q hp hq hpq)
      (fun heq ↦ hpq.ne ((List.Nodup.getElem_inj_iff (Finset.sort_nodup ks (· ≤ ·))).mp heq))
  let posOf (k : ℕ) (hk : k ∈ ks) : Fin F.W4.length :=
    let j := Classical.choose (hks_mem k hk)
    let r := F.eOrd.symm j
    ⟨r.1, hW4_len.symm ▸ r.2⟩
  have hpos_spec : ∀ k (hk : k ∈ ks),
      F.fOf (F.eOrd ⟨(posOf k hk).1, hW4_len ▸ (posOf k hk).2⟩) = (α, k) ∧
      F.W4[(posOf k hk).1]'(posOf k hk).2 = (α, h) := by
    intro k hk
    have hs := Classical.choose_spec (hks_mem k hk)
    have heq : F.eOrd ⟨(posOf k hk).1, hW4_len ▸ (posOf k hk).2⟩ =
        Classical.choose (hks_mem k hk) := Equiv.apply_symm_apply F.eOrd _
    refine ⟨heq ▸ hs.1, ?_⟩
    rw [hW4_get, F.letter4_eq, heq, hs.1, hs.2]
  have hpos_lt : ∀ {k1 k2 : ℕ} (hk1 : k1 ∈ ks) (hk2 : k2 ∈ ks), k1 < k2 →
      (posOf k1 hk1).1 < (posOf k2 hk2).1 := by
    intro k1 k2 hk1 hk2 hlt12
    let r1 : Fin F.N := ⟨(posOf k1 hk1).1, hW4_len ▸ (posOf k1 hk1).2⟩
    let r2 : Fin F.N := ⟨(posOf k2 hk2).1, hW4_len ▸ (posOf k2 hk2).2⟩
    have hf1 : F.fOf (F.eOrd r1) = (α, k1) := (hpos_spec k1 hk1).1
    have hf2 : F.fOf (F.eOrd r2) = (α, k2) := (hpos_spec k2 hk2).1
    by_contra hge
    rcases eq_or_lt_of_le (le_of_not_gt hge) with heq | hgt
    · have hr_eq : r2 = r1 := Fin.ext heq
      have hpair : (α, k2) = (α, k1) := by rw [← hf2, hr_eq, hf1]
      have := congrArg Prod.snd hpair; omega
    · have hlet_eq : F.letter4 r2 = F.letter4 r1 := by
        have h1 := (hpos_spec k2 hk2).2; rw [hW4_get] at h1
        have h2 := (hpos_spec k1 hk1).2; rw [hW4_get] at h2
        exact h1.trans h2.symm
      have hα_eq : (F.fOf (F.eOrd r2)).1 = (F.fOf (F.eOrd r1)).1 := by
        simpa [OuterFaceFeelerSystem.letter4_fst] using congrArg Prod.fst hlet_eq
      have hk_lt := (F.k_lt_iff_t_lt hα_eq).mpr (F.t_strictMono_same hgt hlet_eq)
      rw [hf2, hf1] at hk_lt; omega
  let idxs : List (Fin F.W4.length) :=
    kList.attach.map fun ⟨k, hk⟩ ↦ posOf k ((Finset.mem_sort (r := (· ≤ ·))).mp hk)
  have hidxs_len : idxs.length = ks.card := by simp [idxs, hkList_len]
  rw [← hidxs_len]
  refine card_separated_le_count_dedupAdj F.W4 (α, h) idxs ?_ ?_ ?_
  · rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq
    have hp' : p < kList.length := by simpa [idxs] using hp
    have hq' : q < kList.length := by simpa [idxs] using hq
    simp only [idxs, List.getElem_map, List.getElem_attach]
    exact hpos_lt ((Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hp'))
      ((Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hq'))
      (hkList_strict p q hp' hq' hpq)
  · intro j hj
    obtain ⟨⟨k, hk⟩, -, rfl⟩ := List.mem_map.mp hj
    exact (hpos_spec k ((Finset.mem_sort (r := (· ≤ ·))).mp hk)).2
  · intro p hp
    have hp' : p + 1 < kList.length := by simpa [idxs] using hp
    have hp0 : p < kList.length := Nat.lt_of_succ_lt hp'
    let k1 := kList[p]'hp0; let k2 := kList[p + 1]'hp'
    have hk1 : k1 ∈ ks := (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hp0)
    have hk2 : k2 ∈ ks := (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hp')
    obtain ⟨m, hm1, hm2, hm_not⟩ :=
      hks_sep k1 hk1 k2 hk2 (hkList_strict p (p + 1) hp0 hp' (Nat.lt_succ_self p))
    let r1 : Fin F.N := ⟨(posOf k1 hk1).1, hW4_len ▸ (posOf k1 hk1).2⟩
    let r2 : Fin F.N := ⟨(posOf k2 hk2).1, hW4_len ▸ (posOf k2 hk2).2⟩
    have hr12 : r1.1 < r2.1 :=
      hpos_lt hk1 hk2 (hkList_strict p (p + 1) hp0 hp' (Nat.lt_succ_self p))
    have hr2_ltN : r2.1 < F.N := r2.2
    by_contra hno
    push Not at hno
    have hall_same : ∀ w : Fin F.N, r1.1 ≤ w.1 → w.1 ≤ r2.1 → F.letter4 w = (α, h) := by
      intro w hw1 hw2
      rcases eq_or_lt_of_le hw1 with heq | hgt1
      · have : w = r1 := Fin.ext heq.symm; subst this
        have := (hpos_spec k1 hk1).2; rwa [hW4_get] at this
      · rcases eq_or_lt_of_le hw2 with heq | hlt2
        · have : w = r2 := Fin.ext heq; subst this
          have := (hpos_spec k2 hk2).2; rwa [hW4_get] at this
        · have hno' := hno ⟨w.1, hW4_len.symm ▸ w.2⟩
            (by simpa [idxs, r1, k1] using hgt1) (by simpa [idxs, r2, k2] using hlt2)
          rwa [hW4_get] at hno'
    let Jw : Finset ℕ := (Finset.Icc r1.1 r2.1).filter fun w ↦
      if hw : w < F.N then (F.fOf (F.eOrd ⟨w, hw⟩)).2 ≤ m else False
    have hJw_ne : Jw.Nonempty := ⟨r1.1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, hr12.le⟩, by
        rw [dite_eq_left r1.2, (hpos_spec k1 hk1).1]; exact hm1.le⟩⟩
    let w0 := Jw.max' hJw_ne
    have hw0_m := Finset.mem_filter.mp (Finset.max'_mem Jw hJw_ne)
    have hw0_icc := Finset.mem_Icc.mp hw0_m.1
    have hw0_ltN : w0 < F.N := lt_of_le_of_lt hw0_icc.2 hr2_ltN
    have hw0_le : (F.fOf (F.eOrd ⟨w0, hw0_ltN⟩)).2 ≤ m := by
      have h2 := hw0_m.2; rw [dite_eq_left hw0_ltN] at h2; exact h2
    have hw0_lt_r2 : w0 < r2.1 := by
      rcases eq_or_lt_of_le hw0_icc.2 with heq | hlt
      · have h1 : (⟨w0, hw0_ltN⟩ : Fin F.N) = r2 := Fin.ext heq
        rw [h1, (hpos_spec k2 hk2).1] at hw0_le; omega
      · exact hlt
    have hw0_1_ltN : w0 + 1 < F.N := by omega
    have hw0_α : (F.fOf (F.eOrd ⟨w0, hw0_ltN⟩)).1 = α := by
      simpa [OuterFaceFeelerSystem.letter4_fst] using
        congrArg Prod.fst (hall_same ⟨w0, hw0_ltN⟩ hw0_icc.1 hw0_icc.2)
    rcases eq_or_lt_of_le hw0_le with heqm | hltm
    · have := (F.hfOf_mem (F.eOrd ⟨w0, hw0_ltN⟩)).2.2
      change F.dirRightF (F.fOf (F.eOrd ⟨w0, hw0_ltN⟩)).1 (F.fOf (F.eOrd ⟨w0, hw0_ltN⟩)).2 = F.F_out
        at this
      rw [hw0_α, heqm] at this; exact hm_not this
    · have hr1_le : r1.1 ≤ w0 := hw0_icc.1
      have hw1_gt : m < (F.fOf (F.eOrd ⟨w0 + 1, hw0_1_ltN⟩)).2 := by
        by_contra hle; push Not at hle
        have := Finset.le_max' Jw (w0 + 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
            rw [dite_eq_left hw0_1_ltN]; exact hle⟩)
        omega
      have hlet_adj : F.letter4 ⟨w0, hw0_ltN⟩ = F.letter4 ⟨w0 + 1, hw0_1_ltN⟩ :=
        (hall_same ⟨w0, hw0_ltN⟩ hr1_le hw0_icc.2).trans
          (hall_same ⟨w0 + 1, hw0_1_ltN⟩ (by dsimp only; omega) (by dsimp only; omega)).symm
      have := F.gap_adj (a := ⟨w0, hw0_ltN⟩) hw0_1_ltN hlet_adj hltm hw1_gt
      rw [hw0_α] at this; exact hm_not this

private noncomputable def activeRuns {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} {hpw : PairwiseInterBound s S curve} (F : OuterFaceFeelerSystem S curve hpw)
    (α : ι × Bool) : List (ℕ × ℕ) :=
  Classical.choose
    (exists_maximal_runs
      (fun k : Fin ((elemPts S curve hpw α.1).length - 1) ↦ F.isActiveB α k.1))

private theorem activeRuns_spec {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} {hpw : PairwiseInterBound s S curve} (F : OuterFaceFeelerSystem S curve hpw)
    (α : ι × Bool) :
    (∀ r ∈ activeRuns F α,
      r.1 ≤ r.2 ∧ r.2 < (elemPts S curve hpw α.1).length - 1 ∧
      ∀ k (_ : k < (elemPts S curve hpw α.1).length - 1),
        r.1 ≤ k → k ≤ r.2 → F.isActiveB α k = true) ∧
    (∀ i (hi : i + 1 < (activeRuns F α).length),
      ((activeRuns F α)[i]'(Nat.lt_of_succ_lt hi)).2 + 1 < ((activeRuns F α)[i + 1]'hi).1 ∧
      ∀ _ : ((activeRuns F α)[i]'(Nat.lt_of_succ_lt hi)).2 + 1 <
          (elemPts S curve hpw α.1).length - 1,
        F.isActiveB α (((activeRuns F α)[i]'(Nat.lt_of_succ_lt hi)).2 + 1) = false) ∧
    (∀ k : Fin ((elemPts S curve hpw α.1).length - 1),
      F.isActiveB α k.1 = true ↔ ∃ r ∈ activeRuns F α, r.1 ≤ k.1 ∧ k.1 ≤ r.2) :=
  Classical.choose_spec
    (exists_maximal_runs
      (fun k : Fin ((elemPts S curve hpw α.1).length - 1) ↦ F.isActiveB α k.1))

private theorem activeRuns_mono {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} {hpw : PairwiseInterBound s S curve} (F : OuterFaceFeelerSystem S curve hpw)
    (α : ι × Bool) :
    ∀ a b (ha : a < (activeRuns F α).length) (hb : b < (activeRuns F α).length), a < b →
      ((activeRuns F α)[a]'ha).2 + 1 < ((activeRuns F α)[b]'hb).1 := by
  intro a b ha hb hab
  induction b with
  | zero => omega
  | succ b ihb =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
    · exact ((activeRuns_spec F α).2.1 a hb).1
    · have h1 := ihb (by omega) hlt
      have hb_lt : b < (activeRuns F α).length := by omega
      have h2 := ((activeRuns_spec F α).1 ((activeRuns F α)[b]'hb_lt)
        (List.getElem_mem hb_lt)).1
      have h3 := ((activeRuns_spec F α).2.1 b hb).1
      omega

private theorem activeRuns_nodup {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} {hpw : PairwiseInterBound s S curve} (F : OuterFaceFeelerSystem S curve hpw)
    (α : ι × Bool) : (activeRuns F α).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro a b hab; dsimp only at hab; by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hsep := activeRuns_mono F α a.1 b.1 a.2 b.2 hlt
    have h1 := ((activeRuns_spec F α).1 _ (List.getElem_mem a.2)).1
    rw [hab] at hsep h1; omega
  · have hsep := activeRuns_mono F α b.1 a.1 b.2 a.2 hgt
    have h1 := ((activeRuns_spec F α).1 _ (List.getElem_mem b.2)).1
    have hab' : (activeRuns F α)[a.1]'a.2 = (activeRuns F α)[b.1]'b.2 := hab
    rw [hab'] at hsep; omega

private noncomputable def mkRunChord {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} {hpw : PairwiseInterBound s S curve} (F : OuterFaceFeelerSystem S curve hpw)
    (α : ι × Bool) (r : ℕ × ℕ) (hi : α.1 ∈ S) (hr : r ∈ activeRuns F α) : CurveSubarc ι :=
  have hm := (activeRuns_spec F α).1 r hr
  have hm1 : r.1 ≤ r.2 := hm.1
  have hm2 : r.2 < (elemPts S curve hpw α.1).length - 1 := hm.2.1
  have hlen2 : 2 ≤ (elemPts S curve hpw α.1).length := elemPts_length_ge_two hpw hi
  if α.2 then
    ⟨α.1, true,
      (elemPts S curve hpw α.1)[r.1]'(by omega),
      (elemPts S curve hpw α.1)[r.2 + 1]'(by omega),
      (elemPts_mem_Icc hpw α.1 (by omega)).1.1,
      elemPts_strict hpw α.1 (by omega) (by omega) (by omega),
      (elemPts_mem_Icc hpw α.1 (by omega)).1.2⟩
  else
    ⟨α.1, false,
      (elemPts S curve hpw α.1)[(elemPts S curve hpw α.1).length - 1 - 1 - r.2]'(by omega),
      (elemPts S curve hpw α.1)[(elemPts S curve hpw α.1).length - 1 - r.1]'(by omega),
      (elemPts_mem_Icc hpw α.1 (by omega)).1.1,
      elemPts_strict hpw α.1 (by omega) (by omega) (by omega),
      (elemPts_mem_Icc hpw α.1 (by omega)).1.2⟩

private theorem mkRunChord_idx {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} {hpw : PairwiseInterBound s S curve} (F : OuterFaceFeelerSystem S curve hpw)
    (α : ι × Bool) (r : ℕ × ℕ) (hi : α.1 ∈ S) (hr : r ∈ activeRuns F α) :
    (mkRunChord F α r hi hr).idx = α.1 := by
  unfold mkRunChord; cases α.2 <;> rfl

private theorem mkRunChord_dir {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} {hpw : PairwiseInterBound s S curve} (F : OuterFaceFeelerSystem S curve hpw)
    (α : ι × Bool) (r : ℕ × ℕ) (hi : α.1 ∈ S) (hr : r ∈ activeRuns F α) :
    (mkRunChord F α r hi hr).dir = α.2 := by
  unfold mkRunChord; cases α.2 <;> rfl

private theorem activeRuns_card_le {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {curve : ι → PlanarCurve} {s : ℕ} {hpw : PairwiseInterBound s S curve}
    (F : OuterFaceFeelerSystem S curve hpw) (α : ι × Bool) (hi : α.1 ∈ S) :
    (activeRuns F α).length ≤
      ((dedupAdj F.W4).count (α, false) + (dedupAdj F.W4).count (α, true)) +
      ((dedupAdj F.W4).count ((α.1, !α.2), false) +
        (dedupAdj F.W4).count ((α.1, !α.2), true)) := by
  classical
  have hlen2 : 2 ≤ (elemPts S curve hpw α.1).length := elemPts_length_ge_two hpw hi
  have hmonoR := activeRuns_mono F α
  let isG1 (p : Fin (activeRuns F α).length) : Prop :=
    p.1 = 0 ∨ ∃ hq : p.1 - 1 + 1 < (activeRuns F α).length,
      ∃ m, ((activeRuns F α)[p.1 - 1]'(by omega)).2 < m ∧ m < ((activeRuns F α)[p.1]'p.2).1 ∧
        F.dirRightF α m ≠ F.F_out
  let G1 : Finset (Fin (activeRuns F α).length) := Finset.univ.filter isG1
  let G2 : Finset (Fin (activeRuns F α).length) := Finset.univ.filter fun p ↦ ¬ isG1 p
  have hpart : (activeRuns F α).length = G1.card + G2.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (activeRuns F α).length))) (p := isG1)
    simpa [G1, G2] using this.symm
  have hG1_le : G1.card ≤ (dedupAdj F.W4).count (α, false) + (dedupAdj F.W4).count (α, true) := by
    have hG1_ex : ∀ p ∈ G1, ∃ j : Fin F.N, F.fOf j = (α, ((activeRuns F α)[p.1]'p.2).1) :=
      fun p _ ↦ by
        have hm := (activeRuns_spec F α).1 ((activeRuns F α)[p.1]'p.2) (List.getElem_mem p.2)
        have hm1 := hm.1; have hm2 := hm.2.1
        have hact := (F.isActiveB_eq_true_iff _ _).mp
          (hm.2.2 ((activeRuns F α)[p.1]'p.2).1 (by omega) le_rfl hm1)
        exact F.hfOf_surj α ((activeRuns F α)[p.1]'p.2).1 hi (by omega) hact.1
    let j1 (p : Fin (activeRuns F α).length) (hp : p ∈ G1) : Fin F.N :=
      Classical.choose (hG1_ex p hp)
    have hj1_spec (p : Fin (activeRuns F α).length) (hp : p ∈ G1) :
        F.fOf (j1 p hp) = (α, ((activeRuns F α)[p.1]'p.2).1) :=
      Classical.choose_spec (hG1_ex p hp)
    let G1h (h : Bool) : Finset ℕ :=
      (G1.attach.filter fun ⟨p, hp⟩ ↦ F.halfOf (j1 p hp) = h).image fun ⟨p, _⟩ ↦
        ((activeRuns F α)[p.1]'p.2).1
    have hinj1 : ∀ h : Bool, (G1h h).card =
        (G1.attach.filter fun ⟨p, hp⟩ ↦ F.halfOf (j1 p hp) = h).card := fun h ↦
      Finset.card_image_of_injOn fun ⟨p₁, _⟩ _ ⟨p₂, _⟩ _ heq ↦ Subtype.ext (Fin.ext (by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsep := hmonoR p₁.1 p₂.1 p₁.2 p₂.2 hlt
          have h1 := ((activeRuns_spec F α).1 _ (List.getElem_mem p₁.2)).1
          dsimp only at heq; omega
        · have hsep := hmonoR p₂.1 p₁.1 p₂.2 p₁.2 hgt
          have h1 := ((activeRuns_spec F α).1 _ (List.getElem_mem p₂.2)).1
          dsimp only at heq; omega))
    have hG1_split : G1.card = (G1h false).card + (G1h true).card := by
      rw [hinj1 false, hinj1 true]
      have := Finset.card_filter_add_card_filter_not (s := G1.attach)
        (p := fun x : ↥G1 ↦ F.halfOf (j1 x.1 x.2) = false)
      have hconv : (G1.attach.filter fun x ↦ ¬ F.halfOf (j1 x.1 x.2) = false) =
          (G1.attach.filter fun x ↦ F.halfOf (j1 x.1 x.2) = true) := by
        ext x; simp only [Finset.mem_filter]; cases F.halfOf (j1 x.1 x.2) <;> simp
      rw [hconv, Finset.card_attach] at this; exact this.symm
    rw [hG1_split]
    refine Nat.add_le_add ?_ ?_
    all_goals
      refine sep_by_nonOuter F α _ _ ?_ ?_
      · intro k hk
        obtain ⟨⟨p, hp⟩, hpf, rfl⟩ := Finset.mem_image.mp hk
        exact ⟨j1 p hp, hj1_spec p hp, (Finset.mem_filter.mp hpf).2⟩
      · intro k₁ hk₁ k₂ hk₂ hk12
        obtain ⟨⟨p₁, hp₁⟩, -, rfl⟩ := Finset.mem_image.mp hk₁
        obtain ⟨⟨p₂, hp₂⟩, -, rfl⟩ := Finset.mem_image.mp hk₂
        dsimp only at hk12 ⊢
        have hp12 : p₁.1 < p₂.1 := by
          by_contra hge
          rcases eq_or_lt_of_le (le_of_not_gt hge) with heq | hgt
          · have : p₁ = p₂ := Fin.ext heq.symm; subst this; omega
          · have hsep := hmonoR p₂.1 p₁.1 p₂.2 p₁.2 hgt
            have h1 := ((activeRuns_spec F α).1 _ (List.getElem_mem p₂.2)).1; omega
        rcases (Finset.mem_filter.mp hp₂).2 with hp20 | ⟨_, m, hm1, hm2, hm_not⟩
        · omega
        · have hp2m1 : p₂.1 - 1 < (activeRuns F α).length := by omega
          have hle_p1 : ((activeRuns F α)[p₁.1]'p₁.2).1 ≤ ((activeRuns F α)[p₂.1 - 1]'hp2m1).2 := by
            rcases eq_or_lt_of_le (show p₁.1 ≤ p₂.1 - 1 by omega) with heq | hlt'
            · have h1 := ((activeRuns_spec F α).1 _ (List.getElem_mem p₁.2)).1
              simpa [heq] using h1
            · have h1 := ((activeRuns_spec F α).1 _ (List.getElem_mem p₁.2)).1
              have h2 := hmonoR p₁.1 (p₂.1 - 1) p₁.2 hp2m1 hlt'
              have h3 := ((activeRuns_spec F α).1 _ (List.getElem_mem hp2m1)).1
              omega
          exact ⟨m, by omega, hm2, hm_not⟩
  have hG2_le : G2.card ≤ (dedupAdj F.W4).count ((α.1, !α.2), false) +
      (dedupAdj F.W4).count ((α.1, !α.2), true) := by
    let α_f : ι × Bool := (α.1, !α.2)
    have hflip_right : ∀ k, k < (elemPts S curve hpw α.1).length - 1 →
        F.dirRightF α_f ((elemPts S curve hpw α.1).length - 1 - 1 - k) = F.dirLeftF α k :=
      fun k hk ↦ by
        have hidx : (elemPts S curve hpw α.1).length - 2 -
            ((elemPts S curve hpw α.1).length - 1 - 1 - k) = k := by omega
        have hidx2 : (elemPts S curve hpw α.1).length - 1 - 1 - k =
            (elemPts S curve hpw α.1).length - 2 - k := by omega
        cases hb : α.2
        · simp only [α_f, OuterFaceFeelerSystem.dirRightF_eq, OuterFaceFeelerSystem.dirLeftF_eq,
            dirElemIdx_eq, hb, Bool.not_false, ↓reduceIte, Bool.false_eq_true, hidx2]
          rfl
        · simp only [α_f, OuterFaceFeelerSystem.dirRightF_eq, OuterFaceFeelerSystem.dirLeftF_eq,
            dirElemIdx_eq, hb, Bool.not_true, ↓reduceIte, Bool.false_eq_true, hidx]
          rfl
    have hG2_pos : ∀ p ∈ G2, 0 < p.1 := fun p hp ↦ by
      have hnot := (Finset.mem_filter.mp hp).2
      by_contra h0; exact hnot (Or.inl (by omega))
    let dOf (p : Fin (activeRuns F α).length) (hp : p ∈ G2) : ℕ :=
      (elemPts S curve hpw α.1).length - 1 - 1 -
        (((activeRuns F α)[p.1 - 1]'(by have := hG2_pos p hp; omega)).2 + 1)
    have hG2_lt : ∀ p (hp : p ∈ G2),
        ((activeRuns F α)[p.1 - 1]'(by have := hG2_pos p hp; omega)).2 + 1 <
          (elemPts S curve hpw α.1).length - 1 := by
      intro p hp
      have hpos := hG2_pos p hp
      have hr2 := ((activeRuns_spec F α).1 _ (List.getElem_mem p.2)).2.1
      have hr1 := ((activeRuns_spec F α).1 _ (List.getElem_mem p.2)).1
      have hsep := ((activeRuns_spec F α).2.1 (p.1 - 1) (by omega)).1
      have he : p.1 - 1 + 1 = p.1 := by omega
      simp only [he] at hsep; omega
    have hG2_ex : ∀ p (hp : p ∈ G2), ∃ j : Fin F.N, F.fOf j = (α_f, dOf p hp) := by
      intro p hp
      have hpos := hG2_pos p hp
      have hnot := (Finset.mem_filter.mp hp).2
      have hsep_p := (activeRuns_spec F α).2.1 (p.1 - 1) (by omega)
      have hmp_lt := hG2_lt p hp
      have hright_out : F.dirRightF α (((activeRuns F α)[p.1 - 1]'(by omega)).2 + 1) = F.F_out := by
        by_contra hne
        exact hnot (Or.inr ⟨by omega, ((activeRuns F α)[p.1 - 1]'(by omega)).2 + 1,
          Nat.lt_succ_self _,
          by have h1 := hsep_p.1; have heq : p.1 - 1 + 1 = p.1 := by omega
             simpa [heq] using h1, hne⟩)
      have hact_f := hsep_p.2 hmp_lt
      have hleft_out : F.dirLeftF α (((activeRuns F α)[p.1 - 1]'(by omega)).2 + 1) = F.F_out :=
        (F.isActiveB_eq_false_iff _ _).mp hact_f hright_out
      exact F.hfOf_surj α_f (dOf p hp) hi (by dsimp only [dOf, α_f]; omega) (by
        change F.dirRightF α_f (dOf p hp) = F.F_out
        rw [hflip_right _ hmp_lt]; exact hleft_out)
    let j2 (p : Fin (activeRuns F α).length) (hp : p ∈ G2) : Fin F.N :=
      Classical.choose (hG2_ex p hp)
    have hj2_spec (p : Fin (activeRuns F α).length) (hp : p ∈ G2) :
        F.fOf (j2 p hp) = (α_f, dOf p hp) :=
      Classical.choose_spec (hG2_ex p hp)
    let G2h (h : Bool) : Finset ℕ :=
      (G2.attach.filter fun ⟨p, hp⟩ ↦ F.halfOf (j2 p hp) = h).image fun ⟨p, hp⟩ ↦ dOf p hp
    have hinj2 : ∀ h : Bool, (G2h h).card =
        (G2.attach.filter fun ⟨p, hp⟩ ↦ F.halfOf (j2 p hp) = h).card := fun h ↦
      Finset.card_image_of_injOn fun ⟨p₁, hp₁⟩ _ ⟨p₂, hp₂⟩ _ heq ↦ Subtype.ext (Fin.ext (by
        dsimp only
        have h1 := hG2_pos p₁ hp₁; have h2 := hG2_pos p₂ hp₂
        have hlt1 := hG2_lt p₁ hp₁; have hlt2 := hG2_lt p₂ hp₂
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hp1' : p₁.1 - 1 < (activeRuns F α).length := by omega
          have hp2' : p₂.1 - 1 < (activeRuns F α).length := by omega
          have hsep := hmonoR (p₁.1 - 1) (p₂.1 - 1) hp1' hp2' (by omega)
          have hr2 := ((activeRuns_spec F α).1 _ (List.getElem_mem hp2')).1
          have heq' : dOf p₁ hp₁ = dOf p₂ hp₂ := heq
          dsimp only [dOf] at heq'; omega
        · have hp1' : p₁.1 - 1 < (activeRuns F α).length := by omega
          have hp2' : p₂.1 - 1 < (activeRuns F α).length := by omega
          have hsep := hmonoR (p₂.1 - 1) (p₁.1 - 1) hp2' hp1' (by omega)
          have hr1 := ((activeRuns_spec F α).1 _ (List.getElem_mem hp1')).1
          have heq' : dOf p₁ hp₁ = dOf p₂ hp₂ := heq
          dsimp only [dOf] at heq'; omega))
    have hG2_split : G2.card = (G2h false).card + (G2h true).card := by
      rw [hinj2 false, hinj2 true]
      have := Finset.card_filter_add_card_filter_not (s := G2.attach)
        (p := fun x : ↥G2 ↦ F.halfOf (j2 x.1 x.2) = false)
      have hconv : (G2.attach.filter fun x ↦ ¬ F.halfOf (j2 x.1 x.2) = false) =
          (G2.attach.filter fun x ↦ F.halfOf (j2 x.1 x.2) = true) := by
        ext x; simp only [Finset.mem_filter]; cases F.halfOf (j2 x.1 x.2) <;> simp
      rw [hconv, Finset.card_attach] at this; exact this.symm
    rw [hG2_split]
    refine Nat.add_le_add ?_ ?_
    all_goals
      refine sep_by_nonOuter F α_f _ _ ?_ ?_
      · intro k hk
        obtain ⟨⟨p, hp⟩, hpf, rfl⟩ := Finset.mem_image.mp hk
        exact ⟨j2 p hp, hj2_spec p hp, (Finset.mem_filter.mp hpf).2⟩
      · intro k₁ hk₁ k₂ hk₂ hk12
        obtain ⟨⟨p₁, hp₁⟩, -, rfl⟩ := Finset.mem_image.mp hk₁
        obtain ⟨⟨p₂, hp₂⟩, -, rfl⟩ := Finset.mem_image.mp hk₂
        have h1 := hG2_pos p₁ hp₁; have h2 := hG2_pos p₂ hp₂
        have hlt1 := hG2_lt p₁ hp₁; have hlt2 := hG2_lt p₂ hp₂
        have hp21 : p₂.1 < p₁.1 := by
          by_contra hge
          rcases eq_or_lt_of_le (le_of_not_gt hge) with heq | hlt
          · have : p₁ = p₂ := Fin.ext heq; subst this; omega
          · have hp2' : p₂.1 - 1 < (activeRuns F α).length := by omega
            have hsep := hmonoR (p₁.1 - 1) (p₂.1 - 1) (by omega) hp2' (by omega)
            have hr2 := ((activeRuns_spec F α).1 _ (List.getElem_mem hp2')).1
            dsimp only [dOf] at hk12; omega
        have hp1' : p₁.1 - 1 < (activeRuns F α).length := by omega
        let kstar := ((activeRuns F α)[p₁.1 - 1]'hp1').2
        have hkst_spec := (activeRuns_spec F α).1
          ((activeRuns F α)[p₁.1 - 1]'hp1') (List.getElem_mem hp1')
        have hkst_act := (F.isActiveB_eq_true_iff _ _).mp
          (hkst_spec.2.2 kstar hkst_spec.2.1 hkst_spec.1 le_rfl)
        have hsep21 := hmonoR (p₂.1 - 1) (p₁.1 - 1) (by omega) hp1' (by omega)
        have hkst_le := hkst_spec.1
        refine ⟨(elemPts S curve hpw α.1).length - 1 - 1 - kstar, ?_, ?_, ?_⟩
        · dsimp only [dOf, kstar]; omega
        · dsimp only [dOf, kstar]; omega
        · rw [hflip_right kstar hkst_spec.2.1]; exact hkst_act.2
  omega

private theorem sum_run_div_eq {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} {hpw : PairwiseInterBound s S curve} (F : OuterFaceFeelerSystem S curve hpw)
    (α : ι × Bool) (hi : α.1 ∈ S) (v : ℂ) :
    ((activeRuns F α).attach.map fun ⟨r, hr⟩ ↦
      (if (mkRunChord F α r hi hr).src curve = v then (1 : ℤ) else 0) -
      (if (mkRunChord F α r hi hr).dst curve = v then 1 else 0)).sum =
    ∑ k : Fin ((elemPts S curve hpw α.1).length - 1), if F.isActiveB α k.1 = true then
      (if α.2 then
        (if (elemArc S curve hpw (dirElemIdx S curve hpw α k.1)).gamma 0 = v
          then (1 : ℤ) else 0) -
        (if (elemArc S curve hpw (dirElemIdx S curve hpw α k.1)).gamma 1 = v
          then 1 else 0)
       else
        (if (elemArc S curve hpw (dirElemIdx S curve hpw α k.1)).gamma 1 = v
          then (1 : ℤ) else 0) -
        (if (elemArc S curve hpw (dirElemIdx S curve hpw α k.1)).gamma 0 = v
          then 1 else 0))
    else 0 := by
  classical
  have hlen2 := elemPts_length_ge_two hpw hi
  rw [sum_active_eq_sum_runs
    (fun k : Fin ((elemPts S curve hpw α.1).length - 1) ↦ F.isActiveB α k.1)
    (activeRuns F α)
    (fun r hr ↦ ⟨((activeRuns_spec F α).1 r hr).1, ((activeRuns_spec F α).1 r hr).2.1⟩)
    (fun i hi' ↦ ((activeRuns_spec F α).2.1 i hi').1) (activeRuns_spec F α).2.2]
  rw [← List.attach_map_val (l := activeRuns F α)]
  congr 1; refine List.map_congr_left fun ⟨r, hr⟩ _ ↦ ?_
  have hm := (activeRuns_spec F α).1 r hr
  have hm1 := hm.1; have hm2 := hm.2.1
  have hfin_icc : ∀ (f : ℕ → ℤ),
      (∑ k : Fin ((elemPts S curve hpw α.1).length - 1) with r.1 ≤ k.1 ∧ k.1 ≤ r.2, f k.1) =
        ∑ k ∈ Finset.Icc r.1 r.2, f k := fun f ↦
    Finset.sum_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hk).2)
      (fun a _ b _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by have := Finset.mem_Icc.mp hk; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hk⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  dsimp only
  rw [hfin_icc (fun k ↦
    if α.2 then
      (if (elemArc S curve hpw (dirElemIdx S curve hpw α k)).gamma 0 = v then (1 : ℤ) else 0) -
      (if (elemArc S curve hpw (dirElemIdx S curve hpw α k)).gamma 1 = v then 1 else 0)
    else
      (if (elemArc S curve hpw (dirElemIdx S curve hpw α k)).gamma 1 = v then (1 : ℤ) else 0) -
      (if (elemArc S curve hpw (dirElemIdx S curve hpw α k)).gamma 0 = v then 1 else 0))]
  cases hb : α.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hbij_rev : (∑ k ∈ Finset.Icc r.1 r.2,
        ((if (elemArc S curve hpw (dirElemIdx S curve hpw α k)).gamma 1 = v then (1 : ℤ) else 0) -
         (if (elemArc S curve hpw (dirElemIdx S curve hpw α k)).gamma 0 = v then 1 else 0))) =
        -(∑ j ∈ Finset.Icc ((elemPts S curve hpw α.1).length - 2 - r.2)
            ((elemPts S curve hpw α.1).length - 2 - r.1),
          if hj : j + 1 < (elemPts S curve hpw α.1).length then
            ((if (curve α.1).gamma ((elemPts S curve hpw α.1)[j]'(by omega)) = v
                then (1 : ℤ) else 0) -
             (if (curve α.1).gamma ((elemPts S curve hpw α.1)[j + 1]'hj) = v
                then 1 else 0))
          else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun k _ ↦ (elemPts S curve hpw α.1).length - 2 - k)
        (fun k hk ↦ by
          have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun a ha b hb' h ↦ by
          have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb'; omega)
        (fun j hj ↦ ⟨(elemPts S curve hpw α.1).length - 2 - j, Finset.mem_Icc.mpr ⟨by
            have := Finset.mem_Icc.mp hj; omega, by have := Finset.mem_Icc.mp hj; omega⟩,
          by have := Finset.mem_Icc.mp hj; omega⟩)
        (fun k hk ↦ by
          have hkm := Finset.mem_Icc.mp hk
          have hlt_j : (elemPts S curve hpw α.1).length - 2 - k + 1 <
              (elemPts S curve hpw α.1).length := by omega
          rw [dite_eq_left hlt_j]
          have he : dirElemIdx S curve hpw α k ∈ elemG S curve hpw :=
            (mem_elemG_iff hpw).mpr
              ⟨by simp [dirElemIdx_eq, hb, hi], by simp [dirElemIdx_eq, hb]; omega⟩
          have h0 : (elemArc S curve hpw (dirElemIdx S curve hpw α k)).gamma 0 =
              (curve α.1).gamma ((elemPts S curve hpw α.1)[
                (elemPts S curve hpw α.1).length - 2 - k]'(by omega)) := by
            rw [elemArc_gamma hpw he]
            simp [dirElemIdx_eq, hb, elemA_pair_of_lt hpw hlt_j]
          have h1 : (elemArc S curve hpw (dirElemIdx S curve hpw α k)).gamma 1 =
              (curve α.1).gamma ((elemPts S curve hpw α.1)[
                (elemPts S curve hpw α.1).length - 2 - k + 1]'hlt_j) := by
            rw [elemArc_gamma hpw he]
            simp [dirElemIdx_eq, hb, elemB_pair_of_lt hpw hlt_j]
          rw [h0, h1]; ring)
    simp only [mkRunChord, hb, Bool.false_eq_true, ↓reduceIte, CurveSubarc.src_eq,
      CurveSubarc.dst_eq]
    rw [hbij_rev, sum_div_Icc_pts (curve α.1) (elemPts S curve hpw α.1) v _ _ (by omega) (by omega)]
    have hbot : (elemPts S curve hpw α.1).length - 2 - r.2 =
        (elemPts S curve hpw α.1).length - 1 - 1 - r.2 := by omega
    have htop : (elemPts S curve hpw α.1).length - 2 - r.1 + 1 =
        (elemPts S curve hpw α.1).length - 1 - r.1 := by omega
    simp only [hbot, htop]; ring
  · simp only [mkRunChord, hb, ↓reduceIte, CurveSubarc.src_eq, CurveSubarc.dst_eq]
    have hcong : (∑ k ∈ Finset.Icc r.1 r.2,
        ((if (elemArc S curve hpw (dirElemIdx S curve hpw α k)).gamma 0 = v then (1 : ℤ) else 0) -
         (if (elemArc S curve hpw (dirElemIdx S curve hpw α k)).gamma 1 = v then 1 else 0))) =
        ∑ k ∈ Finset.Icc r.1 r.2,
          if hk : k + 1 < (elemPts S curve hpw α.1).length then
            ((if (curve α.1).gamma ((elemPts S curve hpw α.1)[k]'(by omega)) = v
                then (1 : ℤ) else 0) -
             (if (curve α.1).gamma ((elemPts S curve hpw α.1)[k + 1]'hk) = v
                then 1 else 0))
          else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm := Finset.mem_Icc.mp hk
      have hlt_k : k + 1 < (elemPts S curve hpw α.1).length := by omega
      rw [dite_eq_left hlt_k]
      have he : dirElemIdx S curve hpw α k ∈ elemG S curve hpw :=
        (mem_elemG_iff hpw).mpr
          ⟨by simp [dirElemIdx_eq, hb, hi], by simp [dirElemIdx_eq, hb]; omega⟩
      rw [elemArc_gamma hpw he, elemArc_gamma hpw he]
      simp [dirElemIdx_eq, hb, elemA_pair_of_lt hpw hlt_k, elemB_pair_of_lt hpw hlt_k]
    rw [hcong, sum_div_Icc_pts (curve α.1) (elemPts S curve hpw α.1) v r.1 r.2 hm1 (by omega)]

private theorem sum_run_wind_eq {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve}
    {s : ℕ} {hpw : PairwiseInterBound s S curve} (F : OuterFaceFeelerSystem S curve hpw)
    (α : ι × Bool) (hi : α.1 ∈ S) {q : ℂ} (hq_not_c : q ∉ (curve α.1).toSet) :
    ((activeRuns F α).attach.map fun ⟨r, hr⟩ ↦
      windingNumber ((mkRunChord F α r hi hr).toPlanarCurve curve).gamma 0 1 q).sum =
    ∑ k : Fin ((elemPts S curve hpw α.1).length - 1), if F.isActiveB α k.1 = true then
      (if α.2 then windingNumber (elemArc S curve hpw (dirElemIdx S curve hpw α k.1)).gamma 0 1 q
       else -windingNumber (elemArc S curve hpw (dirElemIdx S curve hpw α k.1)).gamma 0 1 q)
    else 0 := by
  classical
  have hlen2 := elemPts_length_ge_two hpw hi
  rw [sum_active_eq_sum_runs
    (fun k : Fin ((elemPts S curve hpw α.1).length - 1) ↦ F.isActiveB α k.1)
    (activeRuns F α)
    (fun r hr ↦ ⟨((activeRuns_spec F α).1 r hr).1, ((activeRuns_spec F α).1 r hr).2.1⟩)
    (fun i hi' ↦ ((activeRuns_spec F α).2.1 i hi').1) (activeRuns_spec F α).2.2]
  rw [← List.attach_map_val (l := activeRuns F α)]
  congr 1; refine List.map_congr_left fun ⟨r, hr⟩ _ ↦ ?_
  have hm := (activeRuns_spec F α).1 r hr
  have hm1 := hm.1; have hm2 := hm.2.1
  have hfin_icc : ∀ (f : ℕ → ℂ),
      (∑ k : Fin ((elemPts S curve hpw α.1).length - 1) with r.1 ≤ k.1 ∧ k.1 ≤ r.2, f k.1) =
        ∑ k ∈ Finset.Icc r.1 r.2, f k := fun f ↦
    Finset.sum_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hk).2)
      (fun a _ b _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by have := Finset.mem_Icc.mp hk; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hk⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  dsimp only
  rw [hfin_icc (fun k ↦
    if α.2 then windingNumber (elemArc S curve hpw (dirElemIdx S curve hpw α k)).gamma 0 1 q
    else -windingNumber (elemArc S curve hpw (dirElemIdx S curve hpw α k)).gamma 0 1 q)]
  have hq_not_Icc : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → q ∉ (curve α.1).gamma '' Set.Icc a b :=
    fun ha hb ⟨t, ht, hEq⟩ ↦
      hq_not_c (PlanarCurve.toSet_eq _ ▸ ⟨t, ⟨ha.trans ht.1, ht.2.trans hb⟩, hEq⟩)
  cases hb : α.2
  · simp only [mkRunChord, hb, Bool.false_eq_true, ↓reduceIte, CurveSubarc.toPlanarCurve_eq]
    rw [PlanarCurve.windingNumber_reverse _ (by
          rw [PlanarCurve.subarc_toSet]
          exact hq_not_Icc (elemPts_mem_Icc hpw α.1 _).1.1 (elemPts_mem_Icc hpw α.1 _).1.2),
      PlanarCurve.windingNumber_subarc _ _ _ _
        (hq_not_Icc (elemPts_mem_Icc hpw α.1 _).1.1 (elemPts_mem_Icc hpw α.1 _).1.2)]
    have hbot : (elemPts S curve hpw α.1).length - 1 - 1 - r.2 =
        (elemPts S curve hpw α.1).length - 2 - r.2 := by omega
    have htop : (elemPts S curve hpw α.1).length - 1 - r.1 =
        (elemPts S curve hpw α.1).length - 2 - r.1 + 1 := by omega
    have hsum_pts := windingNumber_Icc_sum_pts (curve α.1) (elemPts S curve hpw α.1)
      (fun k hk ↦ (elemPts_mem_Icc hpw α.1 hk).1)
      (fun a b ha hb' hab ↦ elemPts_strict hpw α.1 ha hb' hab) hq_not_c
      ((elemPts S curve hpw α.1).length - 2 - r.2) ((elemPts S curve hpw α.1).length - 2 - r.1)
      (by omega) (by omega)
    simp only [hbot, htop, hsum_pts, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ (elemPts S curve hpw α.1).length - 2 - j)
      (fun j hj ↦ by
        have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun a ha b hb' h ↦ by
        have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb'; omega)
      (fun k hk ↦ ⟨(elemPts S curve hpw α.1).length - 2 - k, Finset.mem_Icc.mpr ⟨by
          have := Finset.mem_Icc.mp hk; omega, by have := Finset.mem_Icc.mp hk; omega⟩,
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun j hj ↦ by
        have hjm := Finset.mem_Icc.mp hj
        have hlt_j : j + 1 < (elemPts S curve hpw α.1).length := by omega
        rw [dite_eq_left hlt_j]
        have hidx : (elemPts S curve hpw α.1).length - 2 -
            ((elemPts S curve hpw α.1).length - 2 - j) = j := by omega
        have he : (α.1, j) ∈ elemG S curve hpw := (mem_elemG_iff hpw).mpr ⟨hi, hlt_j⟩
        have heq_e : dirElemIdx S curve hpw α ((elemPts S curve hpw α.1).length - 2 - j) =
            (α.1, j) := by simp [dirElemIdx_eq, hb, hidx]
        rw [heq_e, elemArc_of_mem hpw he,
          PlanarCurve.windingNumber_subarc _ _ _ _
            (hq_not_Icc (elem_valid hpw he).1 (elem_valid hpw he).2.2),
          elemA_pair_of_lt hpw hlt_j, elemB_pair_of_lt hpw hlt_j])
  · simp only [mkRunChord, hb, ↓reduceIte, CurveSubarc.toPlanarCurve_eq]
    rw [PlanarCurve.windingNumber_subarc _ _ _ _
        (hq_not_Icc (elemPts_mem_Icc hpw α.1 _).1.1 (elemPts_mem_Icc hpw α.1 _).1.2),
      windingNumber_Icc_sum_pts (curve α.1) (elemPts S curve hpw α.1)
        (fun k hk ↦ (elemPts_mem_Icc hpw α.1 hk).1)
        (fun a b ha hb' hab ↦ elemPts_strict hpw α.1 ha hb' hab) hq_not_c r.1 r.2 hm1 (by omega)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm := Finset.mem_Icc.mp hk
    have hlt_k : k + 1 < (elemPts S curve hpw α.1).length := by omega
    rw [dite_eq_left hlt_k]
    have he : (α.1, k) ∈ elemG S curve hpw := (mem_elemG_iff hpw).mpr ⟨hi, hlt_k⟩
    have heq_e : dirElemIdx S curve hpw α k = (α.1, k) := by simp [dirElemIdx_eq, hb]
    rw [heq_e, elemArc_of_mem hpw he,
      PlanarCurve.windingNumber_subarc _ _ _ _
        (hq_not_Icc (elem_valid hpw he).1 (elem_valid hpw he).2.2),
      elemA_pair_of_lt hpw hlt_k, elemB_pair_of_lt hpw hlt_k]

/-- **Guibas–Sharir–Sifrony outer-face circulation bound**:
For any finite family `S` of `PlanarCurve`s with `PairwiseInterBound s S curve` (`1 ≤ s`), there
exists a finite set `chords : Finset (CurveSubarc ι)` of directed curve subarcs on `S` with
endpoints in `curveArrVerts S curve hpw`, cardinality at most `2 * dsMax (s + 2) (4 * S.card)`,
pairwise disjoint open parameter intervals on each oriented curve, exact vertex flow conservation,
and exact winding number `1` (both `windingNumber` and `arcIntWind`) on every point enclosed by
`S`. -/
theorem exists_outerFace_chord_circulation {ι : Type*} (S : Finset ι)
    (curve : ι → PlanarCurve) {s : ℕ} (hs : 1 ≤ s) (hpw : PairwiseInterBound s S curve) :
    ∃ chords : Finset (CurveSubarc ι),
      (∀ ch ∈ chords, ch.idx ∈ S ∧
        ch.src curve ∈ curveArrVerts S curve hpw ∧
        ch.dst curve ∈ curveArrVerts S curve hpw) ∧
      chords.card ≤ 2 * dsMax (s + 2) (4 * S.card) ∧
      (∀ ch₁ ∈ chords, ∀ ch₂ ∈ chords, ch₁ ≠ ch₂ →
        ch₁.idx = ch₂.idx → ch₁.dir = ch₂.dir →
        Disjoint (Set.Ioo ch₁.a ch₁.b) (Set.Ioo ch₂.a ch₂.b)) ∧
      (∀ v : ℂ, ∑ ch ∈ chords,
        ((if ch.src curve = v then (1 : ℤ) else 0) -
         (if ch.dst curve = v then 1 else 0)) = 0) ∧
      (∀ q : ℂ, IsEnclosed (unionObjects (fun i ↦ (curve i).toSet) S) q →
        (∑ ch ∈ chords, windingNumber (ch.toPlanarCurve curve).gamma 0 1 q = 1) ∧
        (∑ ch ∈ chords, arcIntWind (ch.toPlanarCurve curve).gamma 0 1 q = 1)) := by
  classical
  obtain ⟨F⟩ := exists_outerFaceFeelerSystem S curve hpw
  let S_orient : Finset (ι × Bool) := S ×ˢ (Finset.univ : Finset Bool)
  let A_4 : Finset ((ι × Bool) × Bool) := S_orient ×ˢ (Finset.univ : Finset Bool)
  let runPairs : Finset ((ι × Bool) × (ℕ × ℕ)) :=
    S_orient.biUnion fun α ↦ (activeRuns F α).toFinset.image (α, ·)
  have hextract : ∀ {α r}, (α, r) ∈ runPairs → α.1 ∈ S ∧ r ∈ activeRuns F α := by
    intro α r hpr
    obtain ⟨α', hα', hr'⟩ := Finset.mem_biUnion.mp hpr
    obtain ⟨r', hr'm, hr''⟩ := Finset.mem_image.mp hr'
    rcases Prod.mk.inj hr'' with ⟨rfl, rfl⟩
    exact ⟨(Finset.mem_product.mp hα').1, List.mem_toFinset.mp hr'm⟩
  let chords : Finset (CurveSubarc ι) :=
    runPairs.attach.image fun ⟨⟨α, r⟩, hpr⟩ ↦
      mkRunChord F α r (hextract hpr).1 (hextract hpr).2
  have hpts_nodup : ∀ i, (elemPts S curve hpw i).Nodup := fun i ↦ by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (elemPts_strict hpw i a.2 b.2 hlt).ne hab
    · exact (elemPts_strict hpw i b.2 a.2 hgt).ne' hab
  have hmkChord_inj : ∀ α₁ r₁ hi₁ hr₁ α₂ r₂ hi₂ hr₂,
      mkRunChord F α₁ r₁ hi₁ hr₁ = mkRunChord F α₂ r₂ hi₂ hr₂ → (α₁, r₁) = (α₂, r₂) := by
    intro α₁ r₁ hi₁ hr₁ α₂ r₂ hi₂ hr₂ heq
    have hi_eq : α₁.1 = α₂.1 :=
      (mkRunChord_idx F _ _ _ _).symm.trans ((congrArg CurveSubarc.idx heq).trans
        (mkRunChord_idx F _ _ _ _))
    have hb_eq : α₁.2 = α₂.2 :=
      (mkRunChord_dir F _ _ _ _).symm.trans ((congrArg CurveSubarc.dir heq).trans
        (mkRunChord_dir F _ _ _ _))
    have hα_eq : α₁ = α₂ := Prod.ext hi_eq hb_eq
    subst hα_eq
    have hm1 := (activeRuns_spec F α₁).1 r₁ hr₁; have hm2 := (activeRuns_spec F α₁).1 r₂ hr₂
    have hm11 := hm1.1; have hm12 := hm1.2.1; have hm21 := hm2.1; have hm22 := hm2.2.1
    have hlen1 := elemPts_length_ge_two hpw hi₁
    have ha_eq := congrArg CurveSubarc.a heq; have hb'_eq := congrArg CurveSubarc.b heq
    have hnd := hpts_nodup α₁.1
    cases hb : α₁.2
    · simp only [mkRunChord, hb, Bool.false_eq_true, ↓reduceIte] at ha_eq hb'_eq
      have h1 : (elemPts S curve hpw α₁.1).length - 1 - 1 - r₁.2 =
          (elemPts S curve hpw α₁.1).length - 1 - 1 - r₂.2 :=
        (List.Nodup.getElem_inj_iff hnd).mp ha_eq
      have h2 : (elemPts S curve hpw α₁.1).length - 1 - r₁.1 =
          (elemPts S curve hpw α₁.1).length - 1 - r₂.1 :=
        (List.Nodup.getElem_inj_iff hnd).mp hb'_eq
      exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · simp only [mkRunChord, hb, ↓reduceIte] at ha_eq hb'_eq
      have h1 : r₁.1 = r₂.1 := (List.Nodup.getElem_inj_iff hnd).mp ha_eq
      have h2 : r₁.2 + 1 = r₂.2 + 1 := (List.Nodup.getElem_inj_iff hnd).mp hb'_eq
      exact Prod.ext rfl (Prod.ext h1 (by dsimp only; omega))
  have hsum_chords : ∀ {M : Type} [AddCommMonoid M] (g : CurveSubarc ι → M),
      ∑ ch ∈ chords, g ch =
        ∑ α ∈ S_orient.attach, ((activeRuns F α.1).attach.map fun ⟨r, hr⟩ ↦
          g (mkRunChord F α.1 r (Finset.mem_product.mp α.2).1 hr)).sum := by
    intro M _ g
    rw [Finset.sum_image (by
      rintro ⟨⟨α₁, r₁⟩, h1⟩ _ ⟨⟨α₂, r₂⟩, h2⟩ _ heq
      exact Subtype.ext (hmkChord_inj _ _ _ _ _ _ _ _ heq))]
    have hbij : ∑ x ∈ runPairs.attach,
          g (mkRunChord F x.1.1 x.1.2 (hextract x.2).1 (hextract x.2).2) =
        ∑ α ∈ S_orient.attach, ∑ r ∈ (activeRuns F α.1).toFinset.attach,
          g (mkRunChord F α.1 r.1 (Finset.mem_product.mp α.2).1 (List.mem_toFinset.mp r.2)) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ ↦
        ⟨⟨x.1.1, Finset.mem_product.mpr ⟨(hextract x.2).1, Finset.mem_univ _⟩⟩,
         ⟨x.1.2, List.mem_toFinset.mpr (hextract x.2).2⟩⟩)
        (fun _ _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩)
        (fun x₁ _ x₂ _ h ↦ by
          cases x₁; cases x₂
          exact Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.1) h) (congrArg (fun z ↦ z.2.1) h)))
        (fun y _ ↦ ⟨⟨(y.1.1, y.2.1), Finset.mem_biUnion.mpr
          ⟨y.1.1, y.1.2, Finset.mem_image_of_mem _ y.2.2⟩⟩, Finset.mem_attach _ _, by
          cases y with | mk a b => cases a; cases b; rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    refine Finset.sum_congr rfl fun ⟨α, hα⟩ _ ↦ ?_
    rw [← List.sum_toFinset _ (activeRuns_nodup F α).attach]
    refine Finset.sum_bij (fun x _ ↦ ⟨x.1, List.mem_toFinset.mp x.2⟩)
      (fun x _ ↦ List.mem_toFinset.mpr (List.mem_attach _ _))
      (fun a _ b _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun ⟨r, hr⟩ _ ↦ ⟨⟨r, List.mem_toFinset.mpr hr⟩, Finset.mem_attach _ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hdiv_chords : ∀ v : ℂ, ∑ ch ∈ chords,
      ((if ch.src curve = v then (1 : ℤ) else 0) -
       (if ch.dst curve = v then 1 else 0)) = 0 := by
    intro v
    rw [hsum_chords]
    have h1 := Finset.sum_congr rfl fun (x : ↥S_orient) (_ : x ∈ S_orient.attach) ↦
      sum_run_div_eq F x.1 (Finset.mem_product.mp x.2).1 v
    rw [h1]
    let gdiv (α : ι × Bool) : ℤ :=
      ∑ k : Fin ((elemPts S curve hpw α.1).length - 1), if F.isActiveB α k.1 = true then
        (if α.2 then
          (if (elemArc S curve hpw (dirElemIdx S curve hpw α k.1)).gamma 0 = v
            then (1 : ℤ) else 0) -
          (if (elemArc S curve hpw (dirElemIdx S curve hpw α k.1)).gamma 1 = v
            then 1 else 0)
         else
          (if (elemArc S curve hpw (dirElemIdx S curve hpw α k.1)).gamma 1 = v
            then (1 : ℤ) else 0) -
          (if (elemArc S curve hpw (dirElemIdx S curve hpw α k.1)).gamma 0 = v
            then 1 else 0))
      else 0
    change ∑ x ∈ S_orient.attach, gdiv x.1 = 0
    rw [Finset.sum_attach S_orient gdiv]
    dsimp only [gdiv]
    have hcomb : (∑ α ∈ S_orient, ∑ k : Fin ((elemPts S curve hpw α.1).length - 1),
        if F.isActiveB α k.1 = true then
          (if α.2 then
            (if (elemArc S curve hpw (dirElemIdx S curve hpw α k.1)).gamma 0 = v
              then (1 : ℤ) else 0) -
            (if (elemArc S curve hpw (dirElemIdx S curve hpw α k.1)).gamma 1 = v
              then 1 else 0)
           else
            (if (elemArc S curve hpw (dirElemIdx S curve hpw α k.1)).gamma 1 = v
              then (1 : ℤ) else 0) -
            (if (elemArc S curve hpw (dirElemIdx S curve hpw α k.1)).gamma 0 = v
              then 1 else 0))
        else 0) =
        ∑ e ∈ elemG S curve hpw,
          ((if (elemArc S curve hpw e).gamma 0 = v then F.c_elem e else 0) -
           (if (elemArc S curve hpw e).gamma 1 = v then F.c_elem e else 0)) := by
      rw [show S_orient = S ×ˢ (Finset.univ : Finset Bool) from rfl, Finset.sum_product,
        sum_elemG hpw]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlen2 := elemPts_length_ge_two hpw hi
      rw [Fintype.sum_bool,
        ← Fin.sum_univ_eq_sum_range (fun k ↦
          (if (elemArc S curve hpw (i, k)).gamma 0 = v then F.c_elem (i, k) else 0) -
          (if (elemArc S curve hpw (i, k)).gamma 1 = v then F.c_elem (i, k) else 0))]
      let L := (elemPts S curve hpw i).length - 1
      have hrev_false : (∑ k : Fin L, if F.isActiveB (i, false) k.1 = true then
            ((if (elemArc S curve hpw (dirElemIdx S curve hpw (i, false) k.1)).gamma 1 = v
                then (1 : ℤ) else 0) -
             (if (elemArc S curve hpw (dirElemIdx S curve hpw (i, false) k.1)).gamma 0 = v
                then 1 else 0)) else 0) =
          ∑ k : Fin L, if F.isActiveB (i, false) ((elemPts S curve hpw i).length - 2 - k.1) = true
            then ((if (elemArc S curve hpw (i, k.1)).gamma 1 = v then (1 : ℤ) else 0) -
                  (if (elemArc S curve hpw (i, k.1)).gamma 0 = v then 1 else 0)) else 0 := by
        refine Fintype.sum_equiv
          ⟨fun k : Fin L ↦ ⟨(elemPts S curve hpw i).length - 2 - k.1, by dsimp [L] at k ⊢; omega⟩,
           fun k : Fin L ↦ ⟨(elemPts S curve hpw i).length - 2 - k.1, by dsimp [L] at k ⊢; omega⟩,
           fun k ↦ Fin.ext (by dsimp [L] at k ⊢; omega),
           fun k ↦ Fin.ext (by dsimp [L] at k ⊢; omega)⟩ _ _ fun k ↦ ?_
        have hidx : (elemPts S curve hpw i).length - 2 -
            ((elemPts S curve hpw i).length - 2 - k.1) = k.1 := by dsimp [L] at k; omega
        simp [dirElemIdx_eq, hidx]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [hrev_false, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_lt : k.1 < (elemPts S curve hpw i).length - 1 := k.2
      have he : (i, k.1) ∈ elemG S curve hpw := (mem_elemG_iff hpw).mpr ⟨hi, by dsimp only; omega⟩
      rw [F.hc_elem_eq he]
      simp only [dirElemIdx_eq, ↓reduceIte]
      split_ifs <;> ring
    rw [hcomb]; exact F.hdiv_elem v
  have hdisj_chords : ∀ ch₁ ∈ chords, ∀ ch₂ ∈ chords, ch₁ ≠ ch₂ →
      ch₁.idx = ch₂.idx → ch₁.dir = ch₂.dir →
      Disjoint (Set.Ioo ch₁.a ch₁.b) (Set.Ioo ch₂.a ch₂.b) := by
    intro ch₁ hch₁ ch₂ hch₂ hne hidx hdir
    obtain ⟨⟨⟨α₁, r₁⟩, hpr₁⟩, -, rfl⟩ := Finset.mem_image.mp hch₁
    obtain ⟨⟨⟨α₂, r₂⟩, hpr₂⟩, -, rfl⟩ := Finset.mem_image.mp hch₂
    have ⟨hi₁, hr₁⟩ := hextract hpr₁; have ⟨hi₂, hr₂⟩ := hextract hpr₂
    have hi_eq : α₁.1 = α₂.1 :=
      (mkRunChord_idx F _ _ _ _).symm.trans (hidx.trans (mkRunChord_idx F _ _ _ _))
    have hb_eq : α₁.2 = α₂.2 :=
      (mkRunChord_dir F _ _ _ _).symm.trans (hdir.trans (mkRunChord_dir F _ _ _ _))
    have hα_eq : α₁ = α₂ := Prod.ext hi_eq hb_eq
    subst hα_eq
    have hr_ne : r₁ ≠ r₂ := fun h ↦ hne (by cases h; rfl)
    obtain ⟨p₁, hp₁, hr₁_eq⟩ := List.getElem_of_mem hr₁
    obtain ⟨p₂, hp₂, hr₂_eq⟩ := List.getElem_of_mem hr₂
    have hp_ne : p₁ ≠ p₂ := fun h ↦ by subst h; exact hr_ne (hr₁_eq.symm.trans hr₂_eq)
    have hm1 := (activeRuns_spec F α₁).1 r₁ hr₁; have hm2 := (activeRuns_spec F α₁).1 r₂ hr₂
    have hm11 := hm1.1; have hm12 := hm1.2.1; have hm21 := hm2.1; have hm22 := hm2.2.1
    have hlen2 := elemPts_length_ge_two hpw hi₁
    rw [Set.disjoint_left]; intro t ht1 ht2
    rcases lt_or_gt_of_ne hp_ne with hlt | hgt
    · have hsep := activeRuns_mono F α₁ p₁ p₂ hp₁ hp₂ hlt
      rw [hr₁_eq, hr₂_eq] at hsep
      cases hb : α₁.2
      · simp only [mkRunChord, hb, Bool.false_eq_true, ↓reduceIte] at ht1 ht2
        have hlt_pt := elemPts_strict hpw α₁.1
          (by omega : (elemPts S curve hpw α₁.1).length - 1 - r₂.1 <
            (elemPts S curve hpw α₁.1).length)
          (by omega : (elemPts S curve hpw α₁.1).length - 1 - 1 - r₁.2 <
            (elemPts S curve hpw α₁.1).length) (by omega)
        linarith [ht1.1, ht2.2]
      · simp only [mkRunChord, hb, ↓reduceIte] at ht1 ht2
        have hlt_pt := elemPts_strict hpw α₁.1
          (by omega : r₁.2 + 1 < (elemPts S curve hpw α₁.1).length)
          (by omega : r₂.1 < (elemPts S curve hpw α₁.1).length) (by omega)
        linarith [ht1.2, ht2.1]
    · have hsep := activeRuns_mono F α₁ p₂ p₁ hp₂ hp₁ hgt
      rw [hr₁_eq, hr₂_eq] at hsep
      cases hb : α₁.2
      · simp only [mkRunChord, hb, Bool.false_eq_true, ↓reduceIte] at ht1 ht2
        have hlt_pt := elemPts_strict hpw α₁.1
          (by omega : (elemPts S curve hpw α₁.1).length - 1 - r₁.1 <
            (elemPts S curve hpw α₁.1).length)
          (by omega : (elemPts S curve hpw α₁.1).length - 1 - 1 - r₂.2 <
            (elemPts S curve hpw α₁.1).length) (by omega)
        linarith [ht2.1, ht1.2]
      · simp only [mkRunChord, hb, ↓reduceIte] at ht1 ht2
        have hlt_pt := elemPts_strict hpw α₁.1
          (by omega : r₂.2 + 1 < (elemPts S curve hpw α₁.1).length)
          (by omega : r₁.1 < (elemPts S curve hpw α₁.1).length) (by omega)
        linarith [ht2.2, ht1.1]
  refine ⟨chords, ?_, ?_, hdisj_chords, hdiv_chords, ?_⟩
  · intro ch hch
    obtain ⟨⟨⟨α, r⟩, hpr⟩, -, rfl⟩ := Finset.mem_image.mp hch
    have ⟨hi, hr⟩ := hextract hpr
    have hm := (activeRuns_spec F α).1 r hr
    have hm1 := hm.1; have hm2 := hm.2.1
    have hlen2 := elemPts_length_ge_two hpw hi
    cases hb : α.2
    · simp only [mkRunChord, hb, Bool.false_eq_true, ↓reduceIte, CurveSubarc.src_eq,
        CurveSubarc.dst_eq]
      exact ⟨hi, (elemPts_mem_Icc hpw α.1 (by omega)).2, (elemPts_mem_Icc hpw α.1 (by omega)).2⟩
    · simp only [mkRunChord, hb, ↓reduceIte, CurveSubarc.src_eq, CurveSubarc.dst_eq]
      exact ⟨hi, (elemPts_mem_Icc hpw α.1 (by omega)).2, (elemPts_mem_Icc hpw α.1 (by omega)).2⟩
  · have hcard_eq : chords.card = ∑ α ∈ S_orient, (activeRuns F α).length := by
      have h1 := hsum_chords (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, List.map_const', List.sum_replicate,
        List.length_attach] at h1
      rw [Finset.sum_attach S_orient (f := fun α ↦ (activeRuns F α).length)] at h1
      exact h1
    have hflip_sum : ∑ α ∈ S_orient,
        ((dedupAdj F.W4).count ((α.1, !α.2), false) +
          (dedupAdj F.W4).count ((α.1, !α.2), true)) =
        ∑ α ∈ S_orient,
          ((dedupAdj F.W4).count (α, false) + (dedupAdj F.W4).count (α, true)) := by
      refine Finset.sum_bij (fun α _ ↦ (α.1, !α.2))
        (fun α hα ↦ Finset.mem_product.mpr ⟨(Finset.mem_product.mp hα).1, Finset.mem_univ _⟩)
        (fun a _ b _ h ↦ by
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext h1 (by simpa using h2))
        (fun α hα ↦ ⟨(α.1, !α.2),
          Finset.mem_product.mpr ⟨(Finset.mem_product.mp hα).1, Finset.mem_univ _⟩,
          Prod.ext rfl (Bool.not_not α.2)⟩)
        (fun _ _ ↦ rfl)
    have hsum_A4 : ∑ α ∈ S_orient,
        ((dedupAdj F.W4).count (α, false) + (dedupAdj F.W4).count (α, true)) =
        (dedupAdj F.W4).length := by
      have h1 := sum_count_eq_length (dedupAdj F.W4) A_4 fun x hx ↦
        F.mem_W4_mem_A4 ((dedupAdj_sublist F.W4).subset hx)
      rw [← h1]; simp only [A_4, Finset.sum_product, Fintype.sum_bool, add_comm]
    calc chords.card
        = ∑ α ∈ S_orient, (activeRuns F α).length := hcard_eq
      _ ≤ ∑ α ∈ S_orient,
            (((dedupAdj F.W4).count (α, false) + (dedupAdj F.W4).count (α, true)) +
             ((dedupAdj F.W4).count ((α.1, !α.2), false) +
              (dedupAdj F.W4).count ((α.1, !α.2), true))) :=
          Finset.sum_le_sum fun α hα ↦ activeRuns_card_le F α (Finset.mem_product.mp hα).1
      _ = 2 * (dedupAdj F.W4).length := by
            rw [Finset.sum_add_distrib, hflip_sum, hsum_A4]; ring
      _ ≤ 2 * dsMax (s + 2) (4 * S.card) := Nat.mul_le_mul_left 2 (F.dedup_W4_length_le_dsMax hs)
  · intro q hq
    have hq_not_K : q ∉ F.K := hq.notMem
    have hq_not_Ke : q ∈ F.K_elemᶜ := by rwa [F.K_elem_eq_K]
    have hwind_eq_one : ∑ ch ∈ chords, windingNumber (ch.toPlanarCurve curve).gamma 0 1 q = 1 := by
      rw [hsum_chords]
      have h1 := Finset.sum_congr rfl fun (x : ↥S_orient) (_ : x ∈ S_orient.attach) ↦
        sum_run_wind_eq F x.1 (Finset.mem_product.mp x.2).1 (fun h ↦
          hq_not_K (mem_unionObjects_iff.mpr ⟨x.1.1, (Finset.mem_product.mp x.2).1, h⟩))
      rw [h1]
      let gwind (α : ι × Bool) : ℂ :=
        ∑ k : Fin ((elemPts S curve hpw α.1).length - 1), if F.isActiveB α k.1 = true then
          (if α.2 then windingNumber (elemArc S curve hpw (dirElemIdx S curve hpw α k.1)).gamma
              0 1 q
           else -windingNumber (elemArc S curve hpw (dirElemIdx S curve hpw α k.1)).gamma 0 1 q)
        else 0
      change ∑ x ∈ S_orient.attach, gwind x.1 = 1
      rw [Finset.sum_attach S_orient gwind]
      dsimp only [gwind]
      have hcomb_w : (∑ α ∈ S_orient, ∑ k : Fin ((elemPts S curve hpw α.1).length - 1),
          if F.isActiveB α k.1 = true then
            (if α.2 then windingNumber (elemArc S curve hpw (dirElemIdx S curve hpw α k.1)).gamma
                0 1 q
             else -windingNumber (elemArc S curve hpw (dirElemIdx S curve hpw α k.1)).gamma 0 1 q)
          else 0) =
          ∑ e ∈ elemG S curve hpw,
            (F.c_elem e : ℂ) * windingNumber (elemArc S curve hpw e).gamma 0 1 q := by
        rw [show S_orient = S ×ˢ (Finset.univ : Finset Bool) from rfl, Finset.sum_product,
          sum_elemG hpw]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlen2 := elemPts_length_ge_two hpw hi
        rw [Fintype.sum_bool,
          ← Fin.sum_univ_eq_sum_range (fun k ↦
            (F.c_elem (i, k) : ℂ) * windingNumber (elemArc S curve hpw (i, k)).gamma 0 1 q)]
        let L := (elemPts S curve hpw i).length - 1
        have hrev_false : (∑ k : Fin L, if F.isActiveB (i, false) k.1 = true then
              -windingNumber (elemArc S curve hpw (dirElemIdx S curve hpw (i, false) k.1)).gamma
                0 1 q
              else 0) =
            ∑ k : Fin L, if F.isActiveB (i, false) ((elemPts S curve hpw i).length - 2 - k.1) = true
              then -windingNumber (elemArc S curve hpw (i, k.1)).gamma 0 1 q else 0 := by
          refine Fintype.sum_equiv
            ⟨fun k : Fin L ↦ ⟨(elemPts S curve hpw i).length - 2 - k.1, by dsimp [L] at k ⊢; omega⟩,
             fun k : Fin L ↦ ⟨(elemPts S curve hpw i).length - 2 - k.1, by dsimp [L] at k ⊢; omega⟩,
             fun k ↦ Fin.ext (by dsimp [L] at k ⊢; omega),
             fun k ↦ Fin.ext (by dsimp [L] at k ⊢; omega)⟩ _ _ fun k ↦ ?_
          have hidx : (elemPts S curve hpw i).length - 2 -
              ((elemPts S curve hpw i).length - 2 - k.1) = k.1 := by dsimp [L] at k; omega
          simp [dirElemIdx_eq, hidx]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [hrev_false, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk_lt : k.1 < (elemPts S curve hpw i).length - 1 := k.2
        have he : (i, k.1) ∈ elemG S curve hpw := (mem_elemG_iff hpw).mpr ⟨hi, by dsimp only; omega⟩
        rw [F.hc_elem_eq he]
        simp only [dirElemIdx_eq, ↓reduceIte]
        split_ifs <;> push_cast <;> ring
      rw [hcomb_w]
      have hw := F.hwind_elem q hq_not_Ke
      change ∑ e ∈ elemG S curve hpw,
        (F.c_elem e : ℂ) * windingNumber (elemArc S curve hpw e).gamma 0 1 q =
          (F.χ (ConnectedComponents.mk ⟨q, hq_not_Ke⟩) : ℂ) at hw
      rw [hw]
      have hnot_out : ConnectedComponents.mk (⟨q, hq_not_Ke⟩ : ↥F.K_elemᶜ) ≠ F.F_out := fun heq ↦ by
        have hmem := mem_faceSet_iff.mpr ⟨hq_not_Ke, heq⟩
        rw [F.F_out_eq, faceSet_outerFace F.K_elem (isCompact_elemUnion S curve hpw),
          F.K_elem_eq_K] at hmem
        exact hmem hq.mem_filledHull
      rw [F.χ_of_ne_outerFace hnot_out]; norm_cast
    refine ⟨hwind_eq_one, ?_⟩
    have hdiv_ch : ∀ v : ℂ, ∑ ch ∈ chords,
        ((if (ch.toPlanarCurve curve).gamma 0 = v then (1 : ℤ) else 0) -
         (if (ch.toPlanarCurve curve).gamma 1 = v then 1 else 0)) = 0 := fun v ↦ by
      simpa only [CurveSubarc.gamma_zero_eq_src, CurveSubarc.gamma_one_eq_dst] using hdiv_chords v
    have hq_not_ch : ∀ ch ∈ chords, q ∉ (ch.toPlanarCurve curve).toSet := by
      intro ch hch hmem
      obtain ⟨⟨⟨α, r⟩, hpr⟩, -, rfl⟩ := Finset.mem_image.mp hch
      have hidx : (mkRunChord F α r (hextract hpr).1 (hextract hpr).2).idx = α.1 :=
        mkRunChord_idx F _ _ _ _
      exact hq_not_K (mem_unionObjects_iff.mpr
        ⟨α.1, (hextract hpr).1, hidx ▸ CurveSubarc.toSet_subset curve _ hmem⟩)
    have hre := sum_arcIntWind_eq_re_windingNumber_of_div_zero chords
      (fun ch ↦ ch.toPlanarCurve curve) (fun _ ↦ 1) hdiv_ch hq_not_ch
    simp only [one_mul, Int.cast_one] at hre
    rw [hwind_eq_one, Complex.one_re] at hre
    exact Int.cast_injective (α := ℝ) (by simpa using hre)

end OuterFaceTheorem

end Papers.arxiv_2402_17322
