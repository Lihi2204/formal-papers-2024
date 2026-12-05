module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Online busy time scheduling with flexible jobs", arXiv:2405.08595,
   https://arxiv.org/abs/2405.08595. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08595.Defs
public import Papers.arxiv_2405_08595.OnlineGreedyTrackingCore

import Mathlib.Tactic.Linarith

/-!
# Section 3.2 Invariants — `OnlineGreedyTracking` No-Drop & Pointwise Multiplicity

Proof of the track-validity, No-Drop, and pointwise coverage multiplicity invariants for
Algorithm 4 (`alg:online_greedy_tracking`, `main.tex:505-555`) of
"Online Busy Time Scheduling with Flexible Jobs" by Susanne Albers and
G. Wessel van der Heijden (`arXiv:2405.08595`).

## Main results

- `ogtRunList_covers_le`: Running `OnlineGreedyTracking` over any prefix of `releaseTimes J` up to
  cutoff `t` assigns every job releasing at or before `t` into pairwise-disjoint pairs.
- `ogtPairs_spec`: Complete specification of `ogtPairs J p_max`: every pair consists of two
  disjoint valid tracks (`IsTrack`), pairs are pairwise disjoint and cover all jobs, and every
  point `x ∈ [r_j, d_j)` for a job in pair `s` is covered by at least `s + 1` jobs in `J`.
-/

public section

namespace Papers.arxiv_2405_08595

open MeasureTheory Set

/-! ### Pair Validity and Global Invariant -/

private structure PairValid {n : ℕ} (J : JobInstance n) (t : ℝ) (p : PairState n) : Prop where
  track1_ok : IsTrack J p.track1
  track2_ok : IsTrack J p.track2
  tracks_disj : Disjoint p.track1 p.track2
  t1_empty_of_none : p.prevEnd = none → p.track1 = ∅
  t1_le_some : ∀ a, p.prevEnd = some a → ∀ u ∈ p.track1, (J u).deadline ≤ a
  t2_le_last : ∀ u ∈ p.track2, (J u).deadline ≤ p.lastEnd
  lastJob_mem : p.lastJob ∈ p.track2
  lastJob_deadline : (J p.lastJob).deadline = p.lastEnd
  lastJob_rel_le : (J p.lastJob).release ≤ t
  prev_lt_last : optLt p.prevEnd p.lastEnd
  all_rel_le : ∀ u ∈ p.jobs, (J u).release ≤ t

private lemma pairValid_push {n : ℕ} {J : JobInstance n} (hRig : IsRigidInstance J)
    {t : ℝ} {p : PairState n} (hp : PairValid J t p)
    {j : Fin n} (hj_not : j ∉ p.jobs) (hj_rel_t : (J j).release ≤ t)
    (hj_ge_prev : optLe p.prevEnd (J j).release) (hj_gt_last : p.lastEnd < (J j).deadline)
    (res : Option (Fin n)) :
    PairValid J t
      { track1 := p.track2
        track2 := insert j p.track1
        prevEnd := some p.lastEnd
        lastEnd := (J j).deadline
        lastJob := j
        reserved := res } := by
  have ht2_ok : IsTrack J (insert j p.track1) := by
    rw [isTrack_iff]
    refine ⟨fun u hu ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hu with rfl | hu1
      · exact hRig.isRigid u
      · exact (isTrack_iff.mp hp.track1_ok).1 u hu1
    · intro u hu v hv huv
      rw [Finset.mem_coe] at hu hv
      rcases Finset.mem_insert.mp hu with rfl | hu1 <;>
        rcases Finset.mem_insert.mp hv with rfl | hv1
      · exact absurd rfl huv
      · cases hpe : p.prevEnd with
        | none => rw [hp.t1_empty_of_none hpe] at hv1; simp at hv1
        | some a =>
          have hdv : (J v).deadline ≤ a := hp.t1_le_some a hpe v hv1
          have har : a ≤ (J u).release := optLe_some.mp (hpe ▸ hj_ge_prev)
          exact Set.disjoint_left.mpr fun x hxj hxv ↦ by linarith [hxj.1, hxv.2]
      · cases hpe : p.prevEnd with
        | none => rw [hp.t1_empty_of_none hpe] at hu1; simp at hu1
        | some a =>
          have hdu : (J u).deadline ≤ a := hp.t1_le_some a hpe u hu1
          have har : a ≤ (J v).release := optLe_some.mp (hpe ▸ hj_ge_prev)
          exact Set.disjoint_left.mpr fun x hxu hxj ↦ by linarith [hxu.2, hxj.1]
      · exact (isTrack_iff.mp hp.track1_ok).2 hu1 hv1 huv
  have hdisj : Disjoint p.track2 (insert j p.track1) := by
    rw [Finset.disjoint_insert_right]
    exact ⟨fun hm ↦ hj_not (by rw [PairState.jobs_eq]; exact Finset.mem_union_right _ hm),
      hp.tracks_disj.symm⟩
  refine ⟨hp.track2_ok, ht2_ok, hdisj,
    fun h ↦ by simp at h,
    fun a ha u hu ↦ by simp only [Option.some.injEq] at ha; subst ha; exact hp.t2_le_last u hu,
    fun u hu ↦ ?_,
    Finset.mem_insert_self j p.track1, rfl, hj_rel_t, optLt_some.mpr hj_gt_last, fun u hu ↦ ?_⟩
  · rcases Finset.mem_insert.mp hu with rfl | hu1
    · exact le_rfl
    · cases hpe : p.prevEnd with
      | none => rw [hp.t1_empty_of_none hpe] at hu1; simp at hu1
      | some a =>
        have h1 : (J u).deadline ≤ a := hp.t1_le_some a hpe u hu1
        have h2 : a < p.lastEnd := optLt_some.mp (hpe ▸ hp.prev_lt_last)
        linarith
  · rw [PairState.jobs_eq] at hu
    simp only [Finset.mem_union, Finset.mem_insert] at hu
    rcases hu with hu2 | rfl | hu1
    · exact hp.all_rel_le u (by rw [PairState.jobs_eq]; exact Finset.mem_union_right _ hu2)
    · exact hj_rel_t
    · exact hp.all_rel_le u (by rw [PairState.jobs_eq]; exact Finset.mem_union_left _ hu1)

private lemma jobs_with_reserved {n : ℕ} (p : PairState n) (r : Option (Fin n)) :
    ({ p with reserved := r }).jobs = p.jobs := by
  rw [PairState.jobs_eq, PairState.jobs_eq]

private lemma pairValid_mono_t {n : ℕ} {J : JobInstance n} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {p : PairState n} (hp : PairValid J t₀ p) (res : Option (Fin n)) :
    PairValid J t₁ { p with reserved := res } :=
  ⟨hp.track1_ok, hp.track2_ok, hp.tracks_disj, hp.t1_empty_of_none,
    hp.t1_le_some, hp.t2_le_last, hp.lastJob_mem, hp.lastJob_deadline,
    le_trans hp.lastJob_rel_le ht, hp.prev_lt_last,
    fun u hu ↦ le_trans (hp.all_rel_le u (by rwa [jobs_with_reserved] at hu)) ht⟩

private lemma pairValid_new {n : ℕ} {J : JobInstance n} (hRig : IsRigidInstance J)
    {t : ℝ} {j : Fin n} (hj_rel : (J j).release = t) (res : Option (Fin n)) :
    PairValid J t
      { track1 := ∅
        track2 := {j}
        prevEnd := none
        lastEnd := (J j).deadline
        lastJob := j
        reserved := res } := by
  refine ⟨isTrack_iff.mpr ⟨by simp, by simp⟩,
    isTrack_iff.mpr ⟨fun u hu ↦ by
        simp only [Finset.mem_singleton] at hu; subst hu; exact hRig.isRigid u,
      by simp⟩,
    Finset.disjoint_empty_left _, fun _ ↦ rfl, fun _ h ↦ by simp at h,
    fun u hu ↦ by simp only [Finset.mem_singleton] at hu; subst hu; exact le_rfl,
    Finset.mem_singleton_self j, rfl, le_of_eq hj_rel, optLt_none _,
    fun u hu ↦ by
      rw [PairState.jobs_eq] at hu
      simp only [Finset.empty_union, Finset.mem_singleton] at hu
      subst hu; exact le_of_eq hj_rel⟩

private structure OGTInv {n : ℕ} (J : JobInstance n) (curT : Option ℝ)
    (ps : List (PairState n)) (assigned : Finset (Fin n)) : Prop where
  assigned_iff_none : curT = none → assigned = ∅
  assigned_iff_some : ∀ t₀, curT = some t₀ → ∀ j : Fin n, j ∈ assigned ↔ (J j).release ≤ t₀
  pairs_valid : ∀ t₀, curT = some t₀ → ∀ p ∈ ps, PairValid J t₀ p
  ps_empty_of_none : curT = none → ps = []
  pairs_disj : ps.Pairwise fun p₁ p₂ ↦ Disjoint p₁.jobs p₂.jobs
  pairs_cover : ∀ j : Fin n, j ∈ assigned ↔ ∃ p ∈ ps, j ∈ p.jobs
  res_valid : ∀ (h : ℕ) (hh : h < ps.length) (u : Fin n), ps[h].reserved = some u →
    u ∉ assigned ∧
    optLe ps[h].prevEnd (J u).release ∧
    (J u).release ≤ ps[h].lastEnd ∧
    ps[h].lastEnd < (J u).deadline
  res_distinct : ps.Pairwise fun p₁ p₂ ↦ ∀ u, p₁.reserved = some u → p₂.reserved ≠ some u
  res_max : ∀ (h : ℕ) (hh : h < ps.length) (w : Fin n),
    w ∉ assigned →
    optLe ps[h].prevEnd (J w).release →
    (J w).release ≤ ps[h].lastEnd →
    ps[h].lastEnd < (J w).deadline →
    (∀ u, ps[h].reserved = some u → w ≠ u ∧ jobBetter J w u) →
    ∃ h' < h, ∃ hh' : h' < ps.length, ps[h'].reserved = some w
  cover_inv : ∀ (h : ℕ) (hh : h < ps.length) (pe : ℝ) (w : Fin n),
    ps[h].prevEnd = some pe →
    w ∉ assigned →
    (J w).release ≤ pe →
    ps[h].lastEnd < (J w).deadline →
    ∃ h' < h, ∃ hh' : h' < ps.length, ps[h'].reserved = some w
  mult_ok : ∀ (s : ℕ) (hs : s < ps.length) (j : Fin n),
    j ∈ ps[s].jobs → ∀ x : ℝ, (J j).release ≤ x → x < (J j).deadline →
    s + 1 ≤ coverCount J x

private lemma prefix_coverCount_ge {n : ℕ} (J : JobInstance n) (t x : ℝ)
    (pref : List (PairState n)) (j : Fin n)
    (hj_cov : (J j).release ≤ x ∧ x < (J j).deadline)
    (hj_rel : (J j).release = t)
    (hj_not_pref : ∀ p ∈ pref, j ∉ p.jobs)
    (hpref_disj : pref.Pairwise fun p₁ p₂ ↦ Disjoint p₁.jobs p₂.jobs)
    (hpref_rel : ∀ p ∈ pref, ∀ w ∈ p.jobs, (J w).release ≤ t)
    (hres_gt : ∀ p ∈ pref, ∀ u, p.reserved = some u → t < (J u).release)
    (hres_disj : pref.Pairwise fun p₁ p₂ ↦ ∀ u, p₁.reserved = some u → p₂.reserved ≠ some u)
    (heach : ∀ (h : ℕ) (hh : h < pref.length),
      (∃ w ∈ pref[h].jobs, (J w).release ≤ x ∧ x < (J w).deadline) ∨
      (∃ u : Fin n, pref[h].reserved = some u ∧ (J u).release ≤ x ∧ x < (J u).deadline)) :
    pref.length + 1 ≤ coverCount J x := by
  classical
  have hex : ∀ k : Fin (pref.length + 1),
      ∃ w : Fin n, (J w).release ≤ x ∧ x < (J w).deadline ∧
        ((∃ hk : k.val < pref.length, w ∈ pref[k.val].jobs) ∨
         (∃ hk : k.val < pref.length, pref[k.val].reserved = some w) ∨
         (k.val = pref.length ∧ w = j)) := by
    intro k
    by_cases hk : k.val < pref.length
    · rcases heach k.val hk with ⟨w, hw, hwx⟩ | ⟨u, hu, hux⟩
      · exact ⟨w, hwx.1, hwx.2, Or.inl ⟨hk, hw⟩⟩
      · exact ⟨u, hux.1, hux.2, Or.inr (Or.inl ⟨hk, hu⟩)⟩
    · have hkeq : k.val = pref.length := by have := k.isLt; omega
      exact ⟨j, hj_cov.1, hj_cov.2, Or.inr (Or.inr ⟨hkeq, rfl⟩)⟩
  choose f hf1 hf2 hf3 using hex
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hval_ne : a.val ≠ b.val := Fin.val_ne_of_ne hne
    rcases hf3 a with ⟨ha, hwa⟩ | ⟨ha, hra⟩ | ⟨ha, hja⟩ <;>
      rcases hf3 b with ⟨hb, hwb⟩ | ⟨hb, hrb⟩ | ⟨hb, hjb⟩
    · rw [hab] at hwa
      rcases lt_or_gt_of_ne hval_ne with hlt | hlt
      · exact Finset.disjoint_left.mp
          (List.pairwise_iff_getElem.mp hpref_disj a.val b.val ha hb hlt) hwa hwb
      · exact Finset.disjoint_left.mp
          (List.pairwise_iff_getElem.mp hpref_disj b.val a.val hb ha hlt) hwb hwa
    · have hle := hpref_rel pref[a.val] (List.getElem_mem ha) (f a) hwa
      have hgt := hres_gt pref[b.val] (List.getElem_mem hb) (f b) hrb
      rw [hab] at hle; linarith
    · rw [hab, hjb] at hwa
      exact hj_not_pref pref[a.val] (List.getElem_mem ha) hwa
    · have hgt := hres_gt pref[a.val] (List.getElem_mem ha) (f a) hra
      have hle := hpref_rel pref[b.val] (List.getElem_mem hb) (f b) hwb
      rw [hab] at hgt; linarith
    · rw [hab] at hra
      rcases lt_or_gt_of_ne hval_ne with hlt | hlt
      · exact (List.pairwise_iff_getElem.mp hres_disj a.val b.val ha hb hlt) (f b) hra hrb
      · exact (List.pairwise_iff_getElem.mp hres_disj b.val a.val hb ha hlt) (f b) hrb hra
    · have hgt := hres_gt pref[a.val] (List.getElem_mem ha) (f a) hra
      rw [hab, hjb, hj_rel] at hgt; linarith
    · rw [← hab, hja] at hwb
      exact hj_not_pref pref[b.val] (List.getElem_mem hb) hwb
    · have hgt := hres_gt pref[b.val] (List.getElem_mem hb) (f b) hrb
      rw [← hab, hja, hj_rel] at hgt; linarith
    · omega
  have hsub : (Finset.univ : Finset (Fin (pref.length + 1))).image f ⊆
      Finset.univ.filter fun i : Fin n ↦ (J i).release ≤ x ∧ x < (J i).deadline := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1 k, hf2 k⟩
  calc pref.length + 1
      = (Finset.univ : Finset (Fin (pref.length + 1))).card := by simp
    _ = ((Finset.univ : Finset (Fin (pref.length + 1))).image f).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ coverCount J x := by
        rw [coverCount_eq]
        exact Finset.card_le_card hsub

private lemma pairwise_append_singleton {α : Type*} {R : α → α → Prop} {xs : List α} {y : α}
    (hxs : xs.Pairwise R) (hy : ∀ x ∈ xs, R x y) : (xs ++ [y]).Pairwise R := by
  rw [List.pairwise_append]
  exact ⟨hxs, List.pairwise_singleton R y, fun x hx z hz ↦ by
    simp only [List.mem_singleton] at hz; subst hz; exact hy x hx⟩

private lemma getElem_append_singleton_cases {α : Type*} (xs : List α) (y : α)
    {h : ℕ} (hh : h < (xs ++ [y]).length) :
    (∃ hlt : h < xs.length, (xs ++ [y])[h] = xs[h]) ∨
    (h = xs.length ∧ (xs ++ [y])[h] = y) := by
  by_cases hlt : h < xs.length
  · exact Or.inl ⟨hlt, List.getElem_append_left hlt⟩
  · have heq : h = xs.length := by simp at hh; omega
    subst heq
    exact Or.inr ⟨rfl, by simp⟩

private lemma pickOverlap_pair_props {n : ℕ} {J : JobInstance n} {p_max t : ℝ}
    {prevEnd : Option ℝ} {lastEnd : ℝ} {pref : List (PairState n)}
    {assigned' resNow : Finset (Fin n)}
    (hresNow : resNow = reservedSet pref)
    (hlast_vis : lastEnd ≤ t + p_max)
    (hass_sub : ∀ j ∈ assigned', (J j).release ≤ t) :
    let res := pickOverlap J p_max t prevEnd lastEnd assigned' resNow
    (∀ u, res = some u →
      u ∉ assigned' ∧ optLe prevEnd (J u).release ∧
      (J u).release ≤ lastEnd ∧ lastEnd < (J u).deadline ∧
      ∀ q ∈ pref, q.reserved ≠ some u) ∧
    (∀ w : Fin n, t < (J w).release → optLe prevEnd (J w).release →
      (J w).release ≤ lastEnd → lastEnd < (J w).deadline →
      (∀ u, res = some u → w ≠ u ∧ jobBetter J w u) →
      ∃ h' : ℕ, ∃ hh' : h' < pref.length, pref[h'].reserved = some w) := by
  intro res
  refine ⟨fun u hu ↦ ?_, fun w hwt hwp hwl hwd hbetter ↦ ?_⟩
  · have hmem := (pickOverlap_some_spec hu).1
    rcases mem_overlapCands.mp hmem with ⟨hna, hnr, _, hpe, hle, hlt⟩
    refine ⟨hna, hpe, hle, hlt, fun q hq hqu ↦ hnr ?_⟩
    rw [hresNow, mem_reservedSet]
    rcases List.getElem_of_mem hq with ⟨h, hh, rfl⟩
    exact ⟨h, hh, hqu⟩
  · have hwna : w ∉ assigned' := fun h ↦ not_lt_of_ge (hass_sub w h) hwt
    by_cases hwr : w ∈ resNow
    · rw [hresNow, mem_reservedSet] at hwr
      rcases hwr with ⟨h', hh', heq⟩
      exact ⟨h', hh', heq⟩
    · have hw_cand : w ∈ overlapCands J p_max t prevEnd lastEnd assigned' resNow :=
        mem_overlapCands.mpr ⟨hwna, hwr, le_trans hwl hlast_vis, hwp, hwl, hwd⟩
      cases hres : res with
      | none => exact absurd hw_cand (pickOverlap_none_spec hres w)
      | some u =>
        have hb1 := (pickOverlap_some_spec hres).2 w hw_cand
        have hb2 := hbetter u hres
        exact absurd (jobBetter_antisymm J hb1 hb2.2) hb2.1.symm

/-! ### Pass 1 Invariant and Single-Pair Preservation -/

private structure Pass1Inv {n : ℕ} (J : JobInstance n) (t : ℝ)
    (oldPref : List (PairState n)) (rem : List (PairState n))
    (pref : List (PairState n)) (assigned resNow : Finset (Fin n)) : Prop where
  len_eq : pref.length = oldPref.length
  resNow_eq : resNow = reservedSet pref
  pref_valid : ∀ p ∈ pref, PairValid J t p
  pref_disj : pref.Pairwise fun p₁ p₂ ↦ Disjoint p₁.jobs p₂.jobs
  pref_rem_disj : ∀ p ∈ pref, ∀ q ∈ rem, Disjoint p.jobs q.jobs
  assigned_sub : ∀ j ∈ assigned, (J j).release ≤ t
  assigned_lt : ∀ j : Fin n, (J j).release < t → j ∈ assigned
  assigned_cover : ∀ j : Fin n, j ∈ assigned ↔
    (∃ p ∈ pref, j ∈ p.jobs) ∨ (∃ q ∈ rem, j ∈ q.jobs)
  res_gt : ∀ p ∈ pref, ∀ u, p.reserved = some u → t < (J u).release
  res_valid : ∀ (h : ℕ) (hh : h < pref.length) (u : Fin n), pref[h].reserved = some u →
    u ∉ assigned ∧
    optLe pref[h].prevEnd (J u).release ∧
    (J u).release ≤ pref[h].lastEnd ∧
    pref[h].lastEnd < (J u).deadline
  res_distinct : pref.Pairwise fun p₁ p₂ ↦ ∀ u, p₁.reserved = some u → p₂.reserved ≠ some u
  res_max : ∀ (h : ℕ) (hh : h < pref.length) (w : Fin n),
    t < (J w).release →
    optLe pref[h].prevEnd (J w).release →
    (J w).release ≤ pref[h].lastEnd →
    pref[h].lastEnd < (J w).deadline →
    (∀ u, pref[h].reserved = some u → w ≠ u ∧ jobBetter J w u) →
    ∃ h' < h, ∃ hh' : h' < pref.length, pref[h'].reserved = some w
  cover_inv : ∀ (h : ℕ) (hh : h < pref.length) (pe : ℝ) (w : Fin n),
    pref[h].prevEnd = some pe →
    t < (J w).release →
    (J w).release ≤ pe →
    pref[h].lastEnd < (J w).deadline →
    ∃ h' < h, ∃ hh' : h' < pref.length, pref[h'].reserved = some w
  no_drop : ∀ (h : ℕ) (hh : h < oldPref.length) (u : Fin n),
    oldPref[h].reserved = some u →
    (∃ h' ≤ h, ∃ hh' : h' < pref.length, u ∈ pref[h'].jobs) ∨
    (∃ h' ≤ h, ∃ hh' : h' < pref.length, pref[h'].reserved = some u)
  pref_covers_rem_job : ∀ (j : Fin n) (x : ℝ),
    (J j).release = t → j ∉ assigned →
    (J j).release ≤ x → x < (J j).deadline →
    ∀ (h : ℕ) (hh : h < pref.length),
      (∃ w ∈ pref[h].jobs, (J w).release ≤ x ∧ x < (J w).deadline) ∨
      (∃ u : Fin n, pref[h].reserved = some u ∧ (J u).release ≤ x ∧ x < (J u).deadline)
  mult_ok : ∀ (s : ℕ) (hs : s < pref.length) (j : Fin n),
    j ∈ pref[s].jobs → ∀ x : ℝ, (J j).release ≤ x → x < (J j).deadline →
    s + 1 ≤ coverCount J x

/-- Shared step constructor for `Pass1Inv`: lifts the prefix properties from `pref` to
`pref ++ [p']`, requiring only the new-pair obligations on `p'`. -/
private lemma pass1Inv_snoc {n : ℕ} {J : JobInstance n} {t : ℝ}
    {oldPref rest pref : List (PairState n)} {p p' : PairState n}
    {assigned assigned' resNow resNow' : Finset (Fin n)}
    (hp1 : Pass1Inv J t oldPref (p :: rest) pref assigned resNow)
    (hresNow' : resNow' = reservedSet (pref ++ [p']))
    (hp'_valid : PairValid J t p')
    (hp'_disj_pref : ∀ q ∈ pref, Disjoint q.jobs p'.jobs)
    (hp'_disj_rest : ∀ q ∈ rest, Disjoint p'.jobs q.jobs)
    (hass_mono : assigned ⊆ assigned')
    (hass'_sub : ∀ w ∈ assigned', (J w).release ≤ t)
    (hass'_cov : ∀ w : Fin n, w ∈ assigned' ↔
      (∃ q ∈ pref ++ [p'], w ∈ q.jobs) ∨ (∃ q ∈ rest, w ∈ q.jobs))
    (hres_gt_new : ∀ u, p'.reserved = some u → t < (J u).release)
    (hres_valid_new : ∀ u, p'.reserved = some u →
      u ∉ assigned' ∧ optLe p'.prevEnd (J u).release ∧
      (J u).release ≤ p'.lastEnd ∧ p'.lastEnd < (J u).deadline)
    (hres_disj_new : ∀ q ∈ pref, ∀ u, q.reserved = some u → p'.reserved ≠ some u)
    (hres_max_new : ∀ w : Fin n, t < (J w).release →
      optLe p'.prevEnd (J w).release → (J w).release ≤ p'.lastEnd →
      p'.lastEnd < (J w).deadline →
      (∀ u, p'.reserved = some u → w ≠ u ∧ jobBetter J w u) →
      ∃ h' : ℕ, ∃ hh' : h' < pref.length, pref[h'].reserved = some w)
    (hcover_new : ∀ pe w, p'.prevEnd = some pe → t < (J w).release →
      (J w).release ≤ pe → p'.lastEnd < (J w).deadline →
      ∃ h' : ℕ, ∃ hh' : h' < pref.length, pref[h'].reserved = some w)
    (hnodrop_new : ∀ u, p.reserved = some u →
      (∃ h' ≤ oldPref.length, ∃ hh' : h' < (pref ++ [p']).length, u ∈ (pref ++ [p'])[h'].jobs) ∨
      (∃ h' ≤ oldPref.length, ∃ hh' : h' < (pref ++ [p']).length,
        (pref ++ [p'])[h'].reserved = some u))
    (hcov_rem_new : ∀ j' x, (J j').release = t → j' ∉ assigned' →
      (J j').release ≤ x → x < (J j').deadline →
      (∃ w ∈ p'.jobs, (J w).release ≤ x ∧ x < (J w).deadline) ∨
      (∃ u, p'.reserved = some u ∧ (J u).release ≤ x ∧ x < (J u).deadline))
    (hmult_new : ∀ w ∈ p'.jobs, ∀ x : ℝ, (J w).release ≤ x → x < (J w).deadline →
      pref.length + 1 ≤ coverCount J x) :
    Pass1Inv J t (oldPref ++ [p]) rest (pref ++ [p']) assigned' resNow' :=
  { len_eq := by simp [hp1.len_eq]
    resNow_eq := hresNow'
    pref_valid := fun q hq ↦ by
      rcases List.mem_append.mp hq with hq' | hq'
      · exact hp1.pref_valid q hq'
      · simp only [List.mem_singleton] at hq'; subst hq'; exact hp'_valid
    pref_disj := pairwise_append_singleton hp1.pref_disj hp'_disj_pref
    pref_rem_disj := fun q hq r hr ↦ by
      rcases List.mem_append.mp hq with hq' | hq'
      · exact hp1.pref_rem_disj q hq' r (List.mem_cons_of_mem _ hr)
      · simp only [List.mem_singleton] at hq'; subst hq'; exact hp'_disj_rest r hr
    assigned_sub := hass'_sub
    assigned_lt := fun w hw ↦ hass_mono (hp1.assigned_lt w hw)
    assigned_cover := hass'_cov
    res_gt := fun q hq u hu ↦ by
      rcases List.mem_append.mp hq with hq' | hq'
      · exact hp1.res_gt q hq' u hu
      · simp only [List.mem_singleton] at hq'; subst hq'; exact hres_gt_new u hu
    res_valid := fun h hh u hu ↦ by
      rcases getElem_append_singleton_cases pref p' hh with ⟨hlt, heq⟩ | ⟨rfl, heq⟩
      · rw [heq] at hu ⊢
        rcases hp1.res_valid h hlt u hu with ⟨_, h2, h3, h4⟩
        have hgt := hp1.res_gt pref[h] (List.getElem_mem hlt) u hu
        exact ⟨fun hm ↦ not_lt_of_ge (hass'_sub u hm) hgt, h2, h3, h4⟩
      · rw [heq] at hu ⊢; exact hres_valid_new u hu
    res_distinct := pairwise_append_singleton hp1.res_distinct hres_disj_new
    res_max := fun h hh w hwt hwp hwl hwd hbet ↦ by
      rcases getElem_append_singleton_cases pref p' hh with ⟨hlt, heq⟩ | ⟨rfl, heq⟩
      · rw [heq] at hwp hwl hwd hbet
        rcases hp1.res_max h hlt w hwt hwp hwl hwd hbet with ⟨h', hh', hh'l, hres⟩
        exact ⟨h', hh', by simp; omega, by rw [List.getElem_append_left hh'l]; exact hres⟩
      · rw [heq] at hwp hwl hwd hbet
        rcases hres_max_new w hwt hwp hwl hwd hbet with ⟨h', hh', hres⟩
        exact ⟨h', hh', by simp; omega, by rw [List.getElem_append_left hh']; exact hres⟩
    cover_inv := fun h hh pe w hpe hwt hwpe hwd ↦ by
      rcases getElem_append_singleton_cases pref p' hh with ⟨hlt, heq⟩ | ⟨rfl, heq⟩
      · rw [heq] at hpe hwd
        rcases hp1.cover_inv h hlt pe w hpe hwt hwpe hwd with ⟨h', hh', hh'l, hres⟩
        exact ⟨h', hh', by simp; omega, by rw [List.getElem_append_left hh'l]; exact hres⟩
      · rw [heq] at hpe hwd
        rcases hcover_new pe w hpe hwt hwpe hwd with ⟨h', hh', hres⟩
        exact ⟨h', hh', by simp; omega, by rw [List.getElem_append_left hh']; exact hres⟩
    no_drop := fun h hh u hu ↦ by
      rcases getElem_append_singleton_cases oldPref p hh with ⟨hlt, heq⟩ | ⟨rfl, heq⟩
      · rw [heq] at hu
        rcases hp1.no_drop h hlt u hu with ⟨h', hh', hh'l, hmem⟩ | ⟨h', hh', hh'l, hres⟩
        · exact Or.inl ⟨h', hh', by simp; omega,
            by rw [List.getElem_append_left hh'l]; exact hmem⟩
        · exact Or.inr ⟨h', hh', by simp; omega,
            by rw [List.getElem_append_left hh'l]; exact hres⟩
      · rw [heq] at hu; exact hnodrop_new u hu
    pref_covers_rem_job := fun j' x hj't hj'na hx1 hx2 h hh ↦ by
      rcases getElem_append_singleton_cases pref p' hh with ⟨hlt, heq⟩ | ⟨rfl, heq⟩
      · rw [heq]
        exact hp1.pref_covers_rem_job j' x hj't (fun hm ↦ hj'na (hass_mono hm)) hx1 hx2 h hlt
      · rw [heq]; exact hcov_rem_new j' x hj't hj'na hx1 hx2
    mult_ok := fun s hs w hw x hx1 hx2 ↦ by
      rcases getElem_append_singleton_cases pref p' hs with ⟨hlt, heq⟩ | ⟨rfl, heq⟩
      · rw [heq] at hw; exact hp1.mult_ok s hlt w hw x hx1 hx2
      · rw [heq] at hw; exact hmult_new w hw x hx1 hx2 }

private lemma updatePair_idle_pass1 {n : ℕ} {J : JobInstance n}
    (hRig : IsRigidInstance J) {p_max : ℝ} (hP : MaxProcLe p_max J)
    {t₀ t : ℝ} (ht_lt : t₀ < t)
    (hno_mid : ∀ j : Fin n, (J j).release < t → (J j).release ≤ t₀)
    {oldPref rest : List (PairState n)} {p : PairState n} {assigned₀ : Finset (Fin n)}
    (hinv0 : OGTInv J (some t₀) (oldPref ++ p :: rest) assigned₀)
    {pref : List (PairState n)} {assigned resNow : Finset (Fin n)}
    (hp1 : Pass1Inv J t oldPref (p :: rest) pref assigned resNow)
    (hidle : p.lastEnd ≤ t) :
    let r := updatePair J p_max t assigned resNow p
    Pass1Inv J t (oldPref ++ [p]) rest (pref ++ [r.1]) r.2.1 r.2.2 := by
  have hlen_eq : pref.length = oldPref.length := hp1.len_eq
  have hlen0 : oldPref.length < (oldPref ++ p :: rest).length := by simp
  have hp_idx : (oldPref ++ p :: rest)[oldPref.length] = p := by simp
  have hp_valid0 : PairValid J t₀ p := hinv0.pairs_valid t₀ rfl p (by simp)
  have hp_disj_rest : ∀ q ∈ rest, Disjoint p.jobs q.jobs := by
    intro q hq
    rcases List.getElem_of_mem hq with ⟨i, hi, rfl⟩
    have hpw := List.pairwise_iff_getElem.mp hinv0.pairs_disj oldPref.length
      (oldPref.length + 1 + i) hlen0 (by simp; omega) (by omega)
    have hsub : oldPref.length + 1 + i - oldPref.length = i + 1 := by omega
    simpa [List.getElem_append_right (by omega : oldPref.length ≤ oldPref.length + 1 + i),
      hsub] using hpw
  have hge_t_of_na0 : ∀ w : Fin n, w ∉ assigned₀ → t ≤ (J w).release := fun w hw ↦ by
    by_contra hlt
    exact hw ((hinv0.assigned_iff_some t₀ rfl w).mpr (hno_mid w (lt_of_not_ge hlt)))
  have hna0_of_na : ∀ w : Fin n, w ∉ assigned → w ∉ assigned₀ := fun w hw h0 ↦
    hw (hp1.assigned_lt w (lt_of_le_of_lt ((hinv0.assigned_iff_some t₀ rfl w).mp h0) ht_lt))
  have hnot_res_at_t : ∀ w : Fin n, (J w).release = t → w ∉ resNow := fun w hwt hwr ↦ by
    rw [hp1.resNow_eq, mem_reservedSet] at hwr
    rcases hwr with ⟨h, hh, heq⟩
    linarith [hp1.res_gt pref[h] (List.getElem_mem hh) w heq]
  have hnodrop_prev : ∀ (h' : ℕ) (hh' : h' < oldPref.length) (w : Fin n),
      ((oldPref ++ p :: rest)[h']'(by simp; omega)).reserved = some w →
      w ∈ assigned ∨ w ∈ resNow := by
    intro h' hh' w hw
    have h1 : oldPref[h'].reserved = some w := by simpa [List.getElem_append_left hh'] using hw
    rcases hp1.no_drop h' hh' w h1 with ⟨k, _, hk, hwk⟩ | ⟨k, _, hk, hwk⟩
    · exact Or.inl ((hp1.assigned_cover w).mpr (Or.inl ⟨pref[k], List.getElem_mem hk, hwk⟩))
    · exact Or.inr (by rw [hp1.resNow_eq, mem_reservedSet]; exact ⟨k, hk, hwk⟩)
  have hp_mult_old : ∀ w ∈ p.jobs, ∀ x : ℝ, (J w).release ≤ x → x < (J w).deadline →
      pref.length + 1 ≤ coverCount J x := fun w hwp x h1 h2 ↦ by
    rw [hlen_eq]
    exact hinv0.mult_ok oldPref.length hlen0 w (by simpa [hp_idx] using hwp) x h1 h2
  have hnew_job_mult : ∀ j : Fin n, (J j).release = t → j ∉ assigned →
      ∀ x : ℝ, (J j).release ≤ x → x < (J j).deadline →
      pref.length + 1 ≤ coverCount J x := fun j hjt hjna x h1 h2 ↦
    prefix_coverCount_ge J t x pref j ⟨h1, h2⟩ hjt
      (fun q hq hjq ↦ hjna ((hp1.assigned_cover j).mpr (Or.inl ⟨q, hq, hjq⟩)))
      hp1.pref_disj (fun q hq w hw ↦ (hp1.pref_valid q hq).all_rel_le w hw)
      hp1.res_gt hp1.res_distinct (hp1.pref_covers_rem_job j x hjt hjna h1 h2)
  have hres_already : ∀ (p' : PairState n) (u : Fin n),
      u ∉ assigned₀ → (u ∈ assigned ∨ u ∈ resNow) →
      (∃ h' ≤ oldPref.length, ∃ hh' : h' < (pref ++ [p']).length, u ∈ (pref ++ [p'])[h'].jobs) ∨
      (∃ h' ≤ oldPref.length, ∃ hh' : h' < (pref ++ [p']).length,
        (pref ++ [p'])[h'].reserved = some u) := fun p' u huna0 hor ↦ by
    rcases hor with hua | hur
    · rcases (hp1.assigned_cover u).mp hua with ⟨q, hq, huq⟩ | ⟨q, hq, huq⟩
      · rcases List.getElem_of_mem hq with ⟨h', hh', rfl⟩
        exact Or.inl ⟨h', by omega, by simp; omega,
          by rw [List.getElem_append_left hh']; exact huq⟩
      · exact absurd ((hinv0.pairs_cover u).mpr ⟨q, List.mem_append_right _ hq, huq⟩) huna0
    · rw [hp1.resNow_eq, mem_reservedSet] at hur
      rcases hur with ⟨h', hh', hres⟩
      exact Or.inr ⟨h', by omega, by simp; omega,
        by rw [List.getElem_append_left hh']; exact hres⟩
  dsimp only
  rw [updatePair_eq]
  simp only [hidle, ↓reduceIte]
  let S := releaseAtCands J t assigned resNow
  by_cases hS : S.Nonempty
  · have hS' : (releaseAtCands J t assigned resNow).Nonempty := hS
    simp only [hS', ↓reduceDIte]
    let j := pickMaxD J S hS
    have hj_S : j ∈ S := pickMaxD_mem J S hS
    rcases mem_releaseAtCands.mp hj_S with ⟨hj_na, hj_nr, hj_rel⟩
    have hj_not_p : j ∉ p.jobs := fun h ↦
      hj_na ((hp1.assigned_cover j).mpr (Or.inr ⟨p, List.mem_cons_self .., h⟩))
    have hj_not_rest : ∀ q ∈ rest, j ∉ q.jobs := fun q hq h ↦
      hj_na ((hp1.assigned_cover j).mpr (Or.inr ⟨q, List.mem_cons_of_mem _ hq, h⟩))
    have hj_gt_last : p.lastEnd < (J j).deadline := by linarith [(J j).release_lt_deadline]
    have hj_ge_prev : optLe p.prevEnd (J j).release :=
      optLe_trans (optLe_of_optLt hp_valid0.prev_lt_last) (by linarith)
    have hj_end_vis : (J j).deadline ≤ t + p_max := by
      have := (Job.isRigid_iff _).mp (hRig.isRigid j); have := hP.proc_le j; linarith
    let assigned' := insert j assigned
    let res := pickOverlap J p_max t (some p.lastEnd) (J j).deadline assigned' resNow
    let resNow' := match res with | none => resNow | some u => insert u resNow
    let p' : PairState n :=
      { track1 := p.track2, track2 := insert j p.track1, prevEnd := some p.lastEnd,
        lastEnd := (J j).deadline, lastJob := j, reserved := res }
    change Pass1Inv J t (oldPref ++ [p]) rest (pref ++ [p']) assigned' resNow'
    have hp'_jobs : p'.jobs = insert j p.jobs := by
      ext x; simp [p', PairState.jobs_eq]; tauto
    have hass'_sub : ∀ w ∈ assigned', (J w).release ≤ t := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hwa
      · exact le_of_eq hj_rel
      · exact hp1.assigned_sub w hwa
    have hres_props := pickOverlap_pair_props (prevEnd := some p.lastEnd) hp1.resNow_eq
      hj_end_vis hass'_sub
    exact pass1Inv_snoc hp1
      (by dsimp only [resNow']
          rw [reservedSet_append, hp1.resNow_eq, reservedSet_cons, reservedSet_nil]
          dsimp only [p']; cases res <;> simp [Finset.union_comm])
      (pairValid_push hRig (pairValid_mono_t (le_of_lt ht_lt) hp_valid0 p.reserved)
        hj_not_p (le_of_eq hj_rel) hj_ge_prev hj_gt_last res)
      (fun q hq ↦ by
        rw [hp'_jobs, Finset.disjoint_insert_right]
        exact ⟨fun h ↦ hj_na ((hp1.assigned_cover j).mpr (Or.inl ⟨q, hq, h⟩)),
          hp1.pref_rem_disj q hq p (List.mem_cons_self ..)⟩)
      (fun q hq ↦ by
        rw [hp'_jobs, Finset.disjoint_insert_left]
        exact ⟨hj_not_rest q hq, hp_disj_rest q hq⟩)
      (Finset.subset_insert j assigned) hass'_sub
      (fun w ↦ by
        simp only [assigned', Finset.mem_insert, hp1.assigned_cover, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_and_right, exists_or, exists_eq_left,
          false_or, hp'_jobs, or_assoc, or_left_comm, or_comm])
      (fun u hu ↦ by
        rcases mem_overlapCands.mp (pickOverlap_some_spec hu).1 with ⟨huna, hunr, _, _, _, hud⟩
        have hu_na0 : u ∉ assigned := fun h ↦ huna (Finset.mem_insert_of_mem h)
        have hu_ge_t : t ≤ (J u).release := by
          by_contra hlt; exact hu_na0 (hp1.assigned_lt u (lt_of_not_ge hlt))
        rcases lt_or_eq_of_le hu_ge_t with hlt | heq
        · exact hlt
        · have huS : u ∈ S := mem_releaseAtCands.mpr ⟨hu_na0, hunr, heq.symm⟩
          linarith [jobBetter_deadline_ge (pickMaxD_better J S hS huS)])
      (fun u hu ↦ by rcases hres_props.1 u hu with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩)
      (fun q hq u hqu hpu ↦ (hres_props.1 u hpu).2.2.2.2 q hq hqu)
      hres_props.2
      (fun pe w hpe hwt hwpe _ ↦ by
        simp only [p', Option.some.injEq] at hpe; subst hpe; linarith)
      (fun u hu ↦ by
        have hu0 : (oldPref ++ p :: rest)[oldPref.length].reserved = some u := by
          simpa [hp_idx] using hu
        rcases hinv0.res_valid oldPref.length hlen0 u hu0 with ⟨huna0, _, hule, hult⟩
        rw [hp_idx] at hule hult
        have hu_rel : (J u).release = t := le_antisymm (le_trans hule hidle) (hge_t_of_na0 u huna0)
        by_cases hua : u ∈ assigned
        · exact hres_already p' u huna0 (Or.inl hua)
        · have huS : u ∈ S := mem_releaseAtCands.mpr ⟨hua, hnot_res_at_t u hu_rel, hu_rel⟩
          by_cases hju : j = u
          · subst hju
            exact Or.inl ⟨pref.length, by omega, by simp, by simp [hp'_jobs]⟩
          · have hbet : jobBetter J j u := pickMaxD_better J S hS huS
            have hmax0 := hinv0.res_max oldPref.length hlen0 j (hna0_of_na j hj_na)
              (by rw [hp_idx]; exact hj_ge_prev)
              (by rw [hp_idx]; linarith [hj_rel, hule])
              (by rw [hp_idx]; linarith [jobBetter_deadline_ge hbet, hult])
              (fun v hv ↦ by rw [hu0, Option.some.injEq] at hv; subst hv; exact ⟨hju, hbet⟩)
            rcases hmax0 with ⟨h', hh', _, hres'⟩
            rcases hnodrop_prev h' hh' j hres' with h1 | h2
            · exact absurd h1 hj_na
            · exact absurd h2 hj_nr)
      (fun j' x hj't hj'na hx1 hx2 ↦ by
        have hj'na0 : j' ∉ assigned := fun hm ↦ hj'na (Finset.mem_insert_of_mem hm)
        have hj'S : j' ∈ S := mem_releaseAtCands.mpr ⟨hj'na0, hnot_res_at_t j' hj't, hj't⟩
        have hbet := pickMaxD_better J S hS hj'S
        exact Or.inl ⟨j, by simp [hp'_jobs], by linarith,
          lt_of_lt_of_le hx2 (jobBetter_deadline_ge hbet)⟩)
      (fun w hw x hx1 hx2 ↦ by
        rw [hp'_jobs] at hw
        rcases Finset.mem_insert.mp hw with rfl | hwp
        · exact hnew_job_mult j hj_rel hj_na x hx1 hx2
        · exact hp_mult_old w hwp x hx1 hx2)
  · have hS' : ¬ (releaseAtCands J t assigned resNow).Nonempty := hS
    simp only [hS', ↓reduceDIte]
    have hall_t : ∀ w : Fin n, (J w).release = t → w ∈ assigned := fun w hwt ↦ by
      by_contra hna
      exact hS ⟨w, mem_releaseAtCands.mpr ⟨hna, hnot_res_at_t w hwt, hwt⟩⟩
    let p' : PairState n := { p with reserved := none }
    change Pass1Inv J t (oldPref ++ [p]) rest (pref ++ [p']) assigned resNow
    have hp'_jobs : p'.jobs = p.jobs := jobs_with_reserved p none
    exact pass1Inv_snoc hp1
      (by rw [reservedSet_append, hp1.resNow_eq, reservedSet_cons, reservedSet_nil]; simp [p'])
      (pairValid_mono_t (le_of_lt ht_lt) hp_valid0 none)
      (fun q hq ↦ by rw [hp'_jobs]; exact hp1.pref_rem_disj q hq p (List.mem_cons_self ..))
      (fun q hq ↦ by rw [hp'_jobs]; exact hp_disj_rest q hq)
      (Finset.Subset.refl _) hp1.assigned_sub
      (fun w ↦ by
        simp only [hp1.assigned_cover, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_and_right, exists_or, exists_eq_left, hp'_jobs, or_assoc])
      (fun _ h ↦ by simp [p'] at h) (fun _ h ↦ by simp [p'] at h)
      (fun _ _ _ _ h ↦ by simp [p'] at h)
      (fun _ hwt _ hwl _ _ ↦ by dsimp [p'] at hwl; linarith)
      (fun pe _ hpe hwt hwpe _ ↦ by
        have hlt : pe < p.lastEnd := optLt_some.mp (hpe ▸ hp_valid0.prev_lt_last)
        linarith)
      (fun u hu ↦ by
        have hu0 : (oldPref ++ p :: rest)[oldPref.length].reserved = some u := by
          simpa [hp_idx] using hu
        rcases hinv0.res_valid oldPref.length hlen0 u hu0 with ⟨huna0, _, hule, _⟩
        rw [hp_idx] at hule
        have hu_rel : (J u).release = t := le_antisymm (le_trans hule hidle) (hge_t_of_na0 u huna0)
        exact hres_already p' u huna0 (Or.inl (hall_t u hu_rel)))
      (fun j' _ hj't hj'na _ _ ↦ absurd (hall_t j' hj't) hj'na)
      (fun w hw ↦ hp_mult_old w (by rwa [hp'_jobs] at hw))

private lemma updatePair_active_pass1 {n : ℕ} {J : JobInstance n}
    (hRig : IsRigidInstance J) {p_max : ℝ} (hP : MaxProcLe p_max J)
    {t₀ t : ℝ} (ht_lt : t₀ < t)
    {oldPref rest : List (PairState n)} {p : PairState n} {assigned₀ : Finset (Fin n)}
    (hinv0 : OGTInv J (some t₀) (oldPref ++ p :: rest) assigned₀)
    {pref : List (PairState n)} {assigned resNow : Finset (Fin n)}
    (hp1 : Pass1Inv J t oldPref (p :: rest) pref assigned resNow)
    (hidle : ¬ p.lastEnd ≤ t) :
    let r := updatePair J p_max t assigned resNow p
    Pass1Inv J t (oldPref ++ [p]) rest (pref ++ [r.1]) r.2.1 r.2.2 := by
  have hlen_eq : pref.length = oldPref.length := hp1.len_eq
  have hact : t < p.lastEnd := lt_of_not_ge hidle
  have hlen0 : oldPref.length < (oldPref ++ p :: rest).length := by simp
  have hp_idx : (oldPref ++ p :: rest)[oldPref.length] = p := by simp
  have hp_valid0 : PairValid J t₀ p := hinv0.pairs_valid t₀ rfl p (by simp)
  have hp_disj_rest : ∀ q ∈ rest, Disjoint p.jobs q.jobs := by
    intro q hq
    rcases List.getElem_of_mem hq with ⟨i, hi, rfl⟩
    have hpw := List.pairwise_iff_getElem.mp hinv0.pairs_disj oldPref.length
      (oldPref.length + 1 + i) hlen0 (by simp; omega) (by omega)
    have hsub : oldPref.length + 1 + i - oldPref.length = i + 1 := by omega
    simpa [List.getElem_append_right (by omega : oldPref.length ≤ oldPref.length + 1 + i),
      hsub] using hpw
  have hp_last_vis_t : p.lastEnd ≤ t + p_max := by
    have h1 := hp_valid0.lastJob_rel_le
    have h2 := hP.proc_le p.lastJob
    have h3 := (Job.isRigid_iff _).mp (hRig.isRigid p.lastJob)
    have h4 := hp_valid0.lastJob_deadline
    linarith
  have hna0_of_na : ∀ w : Fin n, w ∉ assigned → w ∉ assigned₀ := fun w hw h0 ↦
    hw (hp1.assigned_lt w (lt_of_le_of_lt ((hinv0.assigned_iff_some t₀ rfl w).mp h0) ht_lt))
  have hnot_res_at_t : ∀ w : Fin n, (J w).release = t → w ∉ resNow := fun w hwt hwr ↦ by
    rw [hp1.resNow_eq, mem_reservedSet] at hwr
    rcases hwr with ⟨h, hh, heq⟩
    linarith [hp1.res_gt pref[h] (List.getElem_mem hh) w heq]
  have hnodrop_prev : ∀ (h' : ℕ) (hh' : h' < oldPref.length) (w : Fin n),
      ((oldPref ++ p :: rest)[h']'(by simp; omega)).reserved = some w →
      w ∈ assigned ∨ w ∈ resNow := by
    intro h' hh' w hw
    have h1 : oldPref[h'].reserved = some w := by simpa [List.getElem_append_left hh'] using hw
    rcases hp1.no_drop h' hh' w h1 with ⟨k, _, hk, hwk⟩ | ⟨k, _, hk, hwk⟩
    · exact Or.inl ((hp1.assigned_cover w).mpr (Or.inl ⟨pref[k], List.getElem_mem hk, hwk⟩))
    · exact Or.inr (by rw [hp1.resNow_eq, mem_reservedSet]; exact ⟨k, hk, hwk⟩)
  have hp_mult_old : ∀ w ∈ p.jobs, ∀ x : ℝ, (J w).release ≤ x → x < (J w).deadline →
      pref.length + 1 ≤ coverCount J x := fun w hwp x h1 h2 ↦ by
    rw [hlen_eq]
    exact hinv0.mult_ok oldPref.length hlen0 w (by simpa [hp_idx] using hwp) x h1 h2
  have hnew_job_mult : ∀ j : Fin n, (J j).release = t → j ∉ assigned →
      ∀ x : ℝ, (J j).release ≤ x → x < (J j).deadline →
      pref.length + 1 ≤ coverCount J x := fun j hjt hjna x h1 h2 ↦
    prefix_coverCount_ge J t x pref j ⟨h1, h2⟩ hjt
      (fun q hq hjq ↦ hjna ((hp1.assigned_cover j).mpr (Or.inl ⟨q, hq, hjq⟩)))
      hp1.pref_disj (fun q hq w hw ↦ (hp1.pref_valid q hq).all_rel_le w hw)
      hp1.res_gt hp1.res_distinct (hp1.pref_covers_rem_job j x hjt hjna h1 h2)
  have hres_already : ∀ (p' : PairState n) (u : Fin n),
      u ∉ assigned₀ → (u ∈ assigned ∨ u ∈ resNow) →
      (∃ h' ≤ oldPref.length, ∃ hh' : h' < (pref ++ [p']).length, u ∈ (pref ++ [p'])[h'].jobs) ∨
      (∃ h' ≤ oldPref.length, ∃ hh' : h' < (pref ++ [p']).length,
        (pref ++ [p'])[h'].reserved = some u) := fun p' u huna0 hor ↦ by
    rcases hor with hua | hur
    · rcases (hp1.assigned_cover u).mp hua with ⟨q, hq, huq⟩ | ⟨q, hq, huq⟩
      · rcases List.getElem_of_mem hq with ⟨h', hh', rfl⟩
        exact Or.inl ⟨h', by omega, by simp; omega,
          by rw [List.getElem_append_left hh']; exact huq⟩
      · exact absurd ((hinv0.pairs_cover u).mpr ⟨q, List.mem_append_right _ hq, huq⟩) huna0
    · rw [hp1.resNow_eq, mem_reservedSet] at hur
      rcases hur with ⟨h', hh', hres⟩
      exact Or.inr ⟨h', by omega, by simp; omega,
        by rw [List.getElem_append_left hh']; exact hres⟩
  have hact_nodrop_aux : ∀ u₀ : Fin n, p.reserved = some u₀ →
      u₀ ∉ assigned → u₀ ∉ resNow →
      u₀ ∈ overlapCands J p_max t p.prevEnd p.lastEnd assigned resNow := fun u₀ hu₀ hna hnr ↦ by
    have hu0 : (oldPref ++ p :: rest)[oldPref.length].reserved = some u₀ := by
      simpa [hp_idx] using hu₀
    rcases hinv0.res_valid oldPref.length hlen0 u₀ hu0 with ⟨_, hpe, hle, hlt⟩
    rw [hp_idx] at hpe hle hlt
    exact mem_overlapCands.mpr ⟨hna, hnr, le_trans hle hp_last_vis_t, hpe, hle, hlt⟩
  have hact_no_strict_better : ∀ u u₀ : Fin n, p.reserved = some u₀ →
      u ∈ overlapCands J p_max t p.prevEnd p.lastEnd assigned resNow →
      jobBetter J u u₀ → u = u₀ := fun u u₀ hu₀ huc hbet ↦ by
    by_contra hne
    rcases mem_overlapCands.mp huc with ⟨huna, hunr, _, hupe, hule, hult⟩
    have hu0 : (oldPref ++ p :: rest)[oldPref.length].reserved = some u₀ := by
      simpa [hp_idx] using hu₀
    have hmax0 := hinv0.res_max oldPref.length hlen0 u (hna0_of_na u huna)
      (by rw [hp_idx]; exact hupe) (by rw [hp_idx]; exact hule) (by rw [hp_idx]; exact hult)
      (fun v hv ↦ by rw [hu0, Option.some.injEq] at hv; subst hv; exact ⟨hne, hbet⟩)
    rcases hmax0 with ⟨h', hh', _, hres'⟩
    rcases hnodrop_prev h' hh' u hres' with h1 | h2
    · exact huna h1
    · exact hunr h2
  have hact_prev_le_t : ∀ j' : Fin n, (J j').release = t → j' ∉ assigned →
      p.lastEnd < (J j').deadline → optLe p.prevEnd t := fun j' hj't hj'na hj'd ↦ by
    cases hpe : p.prevEnd with
    | none => exact optLe_none t
    | some pe =>
      rw [optLe_some]
      by_contra hgt
      have hcov := hinv0.cover_inv oldPref.length hlen0 pe j'
        (by rw [hp_idx]; exact hpe) (hna0_of_na j' hj'na)
        (by linarith [lt_of_not_ge hgt]) (by rw [hp_idx]; exact hj'd)
      rcases hcov with ⟨h', hh', _, hres'⟩
      rcases hnodrop_prev h' hh' j' hres' with h1 | h2
      · exact hj'na h1
      · exact hnot_res_at_t j' hj't h2
  have hcover_carry : ∀ pe w, p.prevEnd = some pe → t < (J w).release →
      (J w).release ≤ pe → p.lastEnd < (J w).deadline →
      ∃ h' : ℕ, ∃ hh' : h' < pref.length, pref[h'].reserved = some w :=
    fun pe w hpe hwt hwpe hwd ↦ by
    have hwna : w ∉ assigned := fun h ↦ not_lt_of_ge (hp1.assigned_sub w h) hwt
    have hcov := hinv0.cover_inv oldPref.length hlen0 pe w
      (by rw [hp_idx]; exact hpe) (hna0_of_na w hwna) hwpe (by rw [hp_idx]; exact hwd)
    rcases hcov with ⟨h', hh', _, hres'⟩
    rcases hnodrop_prev h' hh' w hres' with h1 | h2
    · exact absurd h1 hwna
    · rw [hp1.resNow_eq, mem_reservedSet] at h2
      rcases h2 with ⟨k, hk, hresk⟩
      exact ⟨k, hk, hresk⟩
  dsimp only
  rw [updatePair_eq]
  simp only [hidle, ↓reduceIte]
  cases hpick : pickOverlap J p_max t p.prevEnd p.lastEnd assigned resNow with
  | none =>
    let p' : PairState n := { p with reserved := none }
    change Pass1Inv J t (oldPref ++ [p]) rest (pref ++ [p']) assigned resNow
    have hp'_jobs : p'.jobs = p.jobs := jobs_with_reserved p none
    have hres_props := pickOverlap_pair_props (prevEnd := p.prevEnd) hp1.resNow_eq
      hp_last_vis_t hp1.assigned_sub
    exact pass1Inv_snoc hp1
      (by rw [reservedSet_append, hp1.resNow_eq, reservedSet_cons, reservedSet_nil]; simp [p'])
      (pairValid_mono_t (le_of_lt ht_lt) hp_valid0 none)
      (fun q hq ↦ by rw [hp'_jobs]; exact hp1.pref_rem_disj q hq p (List.mem_cons_self ..))
      (fun q hq ↦ by rw [hp'_jobs]; exact hp_disj_rest q hq)
      (Finset.Subset.refl _) hp1.assigned_sub
      (fun w ↦ by
        simp only [hp1.assigned_cover, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_and_right, exists_or, exists_eq_left, hp'_jobs, or_assoc])
      (fun _ h ↦ by simp [p'] at h) (fun _ h ↦ by simp [p'] at h)
      (fun _ _ _ _ h ↦ by simp [p'] at h)
      (fun w hwt hwp hwl hwd _ ↦
        hres_props.2 w hwt hwp hwl hwd (fun u hu ↦ by rw [hpick] at hu; simp at hu))
      hcover_carry
      (fun u hu ↦ by
        have hu0 : (oldPref ++ p :: rest)[oldPref.length].reserved = some u := by
          simpa [hp_idx] using hu
        have huna0 := (hinv0.res_valid oldPref.length hlen0 u hu0).1
        by_cases hua : u ∈ assigned
        · exact hres_already p' u huna0 (Or.inl hua)
        · by_cases hur : u ∈ resNow
          · exact hres_already p' u huna0 (Or.inr hur)
          · exact absurd (hact_nodrop_aux u hu hua hur) (pickOverlap_none_spec hpick u))
      (fun j' x hj't hj'na hx1 hx2 ↦ by
        by_cases hxl : x < p.lastEnd
        · exact Or.inl ⟨p.lastJob,
            by rw [hp'_jobs, PairState.jobs_eq]
               exact Finset.mem_union_right _ hp_valid0.lastJob_mem,
            le_trans hp_valid0.lastJob_rel_le (by linarith),
            by rw [hp_valid0.lastJob_deadline]; exact hxl⟩
        · have hle_pe := hact_prev_le_t j' hj't hj'na (by linarith)
          have hj'_cand : j' ∈ overlapCands J p_max t p.prevEnd p.lastEnd assigned resNow :=
            mem_overlapCands.mpr ⟨hj'na, hnot_res_at_t j' hj't, by linarith [hp_last_vis_t],
              by rw [hj't]; exact hle_pe, by linarith, by linarith⟩
          exact absurd hj'_cand (pickOverlap_none_spec hpick j'))
      (fun w hw ↦ hp_mult_old w (by rwa [hp'_jobs] at hw))
  | some u =>
    have hu_spec := pickOverlap_some_spec hpick
    rcases mem_overlapCands.mp hu_spec.1 with ⟨hu_na, hu_nr, _, hu_pe, hu_le, hu_gt⟩
    by_cases hu_t : (J u).release = t
    · simp only [hu_t, ↓reduceIte]
      have hu_not_p : u ∉ p.jobs := fun h ↦
        hu_na ((hp1.assigned_cover u).mpr (Or.inr ⟨p, List.mem_cons_self .., h⟩))
      have hu_not_rest : ∀ q ∈ rest, u ∉ q.jobs := fun q hq h ↦
        hu_na ((hp1.assigned_cover u).mpr (Or.inr ⟨q, List.mem_cons_of_mem _ hq, h⟩))
      have hu_end_vis : (J u).deadline ≤ t + p_max := by
        have := (Job.isRigid_iff _).mp (hRig.isRigid u); have := hP.proc_le u; linarith
      let assigned' := insert u assigned
      let res := pickOverlap J p_max t (some p.lastEnd) (J u).deadline assigned' resNow
      let resNow' := match res with | none => resNow | some v => insert v resNow
      let p' : PairState n :=
        { track1 := p.track2, track2 := insert u p.track1, prevEnd := some p.lastEnd,
          lastEnd := (J u).deadline, lastJob := u, reserved := res }
      change Pass1Inv J t (oldPref ++ [p]) rest (pref ++ [p']) assigned' resNow'
      have hp'_jobs : p'.jobs = insert u p.jobs := by
        ext x; simp [p', PairState.jobs_eq]; tauto
      have hass'_sub : ∀ w ∈ assigned', (J w).release ≤ t := fun w hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hwa
        · exact le_of_eq hu_t
        · exact hp1.assigned_sub w hwa
      have hres_props := pickOverlap_pair_props (prevEnd := some p.lastEnd) hp1.resNow_eq
        hu_end_vis hass'_sub
      exact pass1Inv_snoc hp1
        (by dsimp only [resNow']
            rw [reservedSet_append, hp1.resNow_eq, reservedSet_cons, reservedSet_nil]
            dsimp only [p']; cases res <;> simp [Finset.union_comm])
        (pairValid_push hRig (pairValid_mono_t (le_of_lt ht_lt) hp_valid0 p.reserved)
          hu_not_p (le_of_eq hu_t) hu_pe hu_gt res)
        (fun q hq ↦ by
          rw [hp'_jobs, Finset.disjoint_insert_right]
          exact ⟨fun h ↦ hu_na ((hp1.assigned_cover u).mpr (Or.inl ⟨q, hq, h⟩)),
            hp1.pref_rem_disj q hq p (List.mem_cons_self ..)⟩)
        (fun q hq ↦ by
          rw [hp'_jobs, Finset.disjoint_insert_left]
          exact ⟨hu_not_rest q hq, hp_disj_rest q hq⟩)
        (Finset.subset_insert u assigned) hass'_sub
        (fun w ↦ by
          simp only [assigned', Finset.mem_insert, hp1.assigned_cover, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_and_right, exists_or, exists_eq_left,
            false_or, hp'_jobs, or_assoc, or_left_comm, or_comm])
        (fun v hv ↦ lt_of_lt_of_le hact
          (optLe_some.mp (mem_overlapCands.mp (pickOverlap_some_spec hv).1).2.2.2.1))
        (fun v hv ↦ by rcases hres_props.1 v hv with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩)
        (fun q hq v hqv hpv ↦ (hres_props.1 v hpv).2.2.2.2 q hq hqv)
        hres_props.2
        (fun pe w hpe hwt hwpe hwd ↦ by
          simp only [p', Option.some.injEq] at hpe hwd; subst hpe
          have hwna : w ∉ assigned := fun h ↦ not_lt_of_ge (hp1.assigned_sub w h) hwt
          by_cases hwr : w ∈ resNow
          · rw [hp1.resNow_eq, mem_reservedSet] at hwr
            rcases hwr with ⟨k, hk, hresk⟩; exact ⟨k, hk, hresk⟩
          · have hw_cand : w ∈ overlapCands J p_max t p.prevEnd p.lastEnd assigned resNow :=
              mem_overlapCands.mpr ⟨hwna, hwr, le_trans hwpe hp_last_vis_t,
                optLe_trans hu_pe (by linarith), hwpe, lt_trans hu_gt hwd⟩
            linarith [jobBetter_deadline_ge (hu_spec.2 w hw_cand)])
        (fun u₀ hu₀ ↦ by
          have hu0 : (oldPref ++ p :: rest)[oldPref.length].reserved = some u₀ := by
            simpa [hp_idx] using hu₀
          have huna0 := (hinv0.res_valid oldPref.length hlen0 u₀ hu0).1
          by_cases hua : u₀ ∈ assigned
          · exact hres_already p' u₀ huna0 (Or.inl hua)
          · by_cases hur : u₀ ∈ resNow
            · exact hres_already p' u₀ huna0 (Or.inr hur)
            · have heq_u := hact_no_strict_better u u₀ hu₀ hu_spec.1
                (hu_spec.2 u₀ (hact_nodrop_aux u₀ hu₀ hua hur))
              subst heq_u
              exact Or.inl ⟨pref.length, by omega, by simp, by simp [hp'_jobs]⟩)
        (fun j' x hj't hj'na hx1 hx2 ↦ by
          have hj'na0 : j' ∉ assigned := fun hm ↦ hj'na (Finset.mem_insert_of_mem hm)
          by_cases hxl : x < p.lastEnd
          · exact Or.inl ⟨p.lastJob,
              by rw [hp'_jobs, PairState.jobs_eq]
                 exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hp_valid0.lastJob_mem),
              le_trans hp_valid0.lastJob_rel_le (by linarith),
              by rw [hp_valid0.lastJob_deadline]; exact hxl⟩
          · have hj'_cand : j' ∈ overlapCands J p_max t p.prevEnd p.lastEnd assigned resNow :=
              mem_overlapCands.mpr ⟨hj'na0, hnot_res_at_t j' hj't, by linarith [hp_last_vis_t],
                by rw [hj't, ← hu_t]; exact hu_pe, by linarith, by linarith⟩
            have hbu := hu_spec.2 j' hj'_cand
            exact Or.inl ⟨u, by simp [hp'_jobs], by linarith,
              lt_of_lt_of_le hx2 (jobBetter_deadline_ge hbu)⟩)
        (fun w hw x hx1 hx2 ↦ by
          rw [hp'_jobs] at hw
          rcases Finset.mem_insert.mp hw with rfl | hwp
          · exact hnew_job_mult w hu_t hu_na x hx1 hx2
          · exact hp_mult_old w hwp x hx1 hx2)
    · simp only [hu_t, ↓reduceIte]
      have hu_gt_t : t < (J u).release := by
        have hge : t ≤ (J u).release := by
          by_contra hlt; exact hu_na (hp1.assigned_lt u (lt_of_not_ge hlt))
        exact lt_of_le_of_ne hge (Ne.symm hu_t)
      let p' : PairState n := { p with reserved := some u }
      change Pass1Inv J t (oldPref ++ [p]) rest (pref ++ [p']) assigned (insert u resNow)
      have hp'_jobs : p'.jobs = p.jobs := jobs_with_reserved p (some u)
      have hres_props := pickOverlap_pair_props (prevEnd := p.prevEnd) hp1.resNow_eq
        hp_last_vis_t hp1.assigned_sub
      exact pass1Inv_snoc hp1
        (by rw [reservedSet_append, hp1.resNow_eq, reservedSet_cons, reservedSet_nil]
            simp [p', Finset.union_comm])
        (pairValid_mono_t (le_of_lt ht_lt) hp_valid0 (some u))
        (fun q hq ↦ by rw [hp'_jobs]; exact hp1.pref_rem_disj q hq p (List.mem_cons_self ..))
        (fun q hq ↦ by rw [hp'_jobs]; exact hp_disj_rest q hq)
        (Finset.Subset.refl _) hp1.assigned_sub
        (fun w ↦ by
          simp only [hp1.assigned_cover, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_and_right, exists_or, exists_eq_left, hp'_jobs, or_assoc])
        (fun v hv ↦ by simp only [p', Option.some.injEq] at hv; subst hv; exact hu_gt_t)
        (fun v hv ↦ by
          simp only [p', Option.some.injEq] at hv; subst hv; exact ⟨hu_na, hu_pe, hu_le, hu_gt⟩)
        (fun q hq v hqv hpv ↦ by
          simp only [p', Option.some.injEq] at hpv; subst hpv
          exact (hres_props.1 u hpick).2.2.2.2 q hq hqv)
        (fun w hwt hwp hwl hwd hbet ↦
          hres_props.2 w hwt hwp hwl hwd (fun v hv ↦ hbet v (by rw [hpick] at hv; exact hv)))
        hcover_carry
        (fun u₀ hu₀ ↦ by
          have hu0 : (oldPref ++ p :: rest)[oldPref.length].reserved = some u₀ := by
            simpa [hp_idx] using hu₀
          have huna0 := (hinv0.res_valid oldPref.length hlen0 u₀ hu0).1
          by_cases hua : u₀ ∈ assigned
          · exact hres_already p' u₀ huna0 (Or.inl hua)
          · by_cases hur : u₀ ∈ resNow
            · exact hres_already p' u₀ huna0 (Or.inr hur)
            · have heq_u := hact_no_strict_better u u₀ hu₀ hu_spec.1
                (hu_spec.2 u₀ (hact_nodrop_aux u₀ hu₀ hua hur))
              subst heq_u
              exact Or.inr ⟨pref.length, by omega, by simp, by simp [p']⟩)
        (fun j' x hj't hj'na hx1 hx2 ↦ by
          by_cases hxl : x < p.lastEnd
          · exact Or.inl ⟨p.lastJob,
              by rw [hp'_jobs, PairState.jobs_eq]
                 exact Finset.mem_union_right _ hp_valid0.lastJob_mem,
              le_trans hp_valid0.lastJob_rel_le (by linarith),
              by rw [hp_valid0.lastJob_deadline]; exact hxl⟩
          · have hle_pe := hact_prev_le_t j' hj't hj'na (by linarith)
            have hj'_cand : j' ∈ overlapCands J p_max t p.prevEnd p.lastEnd assigned resNow :=
              mem_overlapCands.mpr ⟨hj'na, hnot_res_at_t j' hj't, by linarith [hp_last_vis_t],
                by rw [hj't]; exact hle_pe, by linarith, by linarith⟩
            have hbu := hu_spec.2 j' hj'_cand
            exact Or.inr ⟨u, rfl, le_trans hu_le (le_of_not_gt hxl),
              lt_of_lt_of_le hx2 (jobBetter_deadline_ge hbu)⟩)
        (fun w hw ↦ hp_mult_old w (by rwa [hp'_jobs] at hw))

private lemma updatePair_preserves_pass1 {n : ℕ} {J : JobInstance n}
    (hRig : IsRigidInstance J) {p_max : ℝ} (hP : MaxProcLe p_max J)
    {t₀ t : ℝ} (ht_lt : t₀ < t)
    (hno_mid : ∀ j : Fin n, (J j).release < t → (J j).release ≤ t₀)
    {oldPref rest : List (PairState n)} {p : PairState n} {assigned₀ : Finset (Fin n)}
    (hinv0 : OGTInv J (some t₀) (oldPref ++ p :: rest) assigned₀)
    {pref : List (PairState n)} {assigned resNow : Finset (Fin n)}
    (hp1 : Pass1Inv J t oldPref (p :: rest) pref assigned resNow) :
    let r := updatePair J p_max t assigned resNow p
    Pass1Inv J t (oldPref ++ [p]) rest (pref ++ [r.1]) r.2.1 r.2.2 := by
  by_cases hidle : p.lastEnd ≤ t
  · exact updatePair_idle_pass1 hRig hP ht_lt hno_mid hinv0 hp1 hidle
  · exact updatePair_active_pass1 hRig hP ht_lt hinv0 hp1 hidle

private lemma updatePairs_preserves_pass1 {n : ℕ} {J : JobInstance n}
    (hRig : IsRigidInstance J) {p_max : ℝ} (hP : MaxProcLe p_max J)
    {t₀ t : ℝ} (ht_lt : t₀ < t)
    (hno_mid : ∀ j : Fin n, (J j).release < t → (J j).release ≤ t₀)
    {assigned₀ : Finset (Fin n)} :
    ∀ (rem oldPref pref : List (PairState n)) (assigned resNow : Finset (Fin n)),
      OGTInv J (some t₀) (oldPref ++ rem) assigned₀ →
      Pass1Inv J t oldPref rem pref assigned resNow →
      let res := updatePairs J p_max t rem assigned resNow
      Pass1Inv J t (oldPref ++ rem) [] (pref ++ res.1) res.2.1 res.2.2
  | [], oldPref, pref, assigned, resNow, _, hp1 => by
      simpa [updatePairs_nil] using hp1
  | p :: rest, oldPref, pref, assigned, resNow, hinv0, hp1 => by
      have hstep := updatePair_preserves_pass1 hRig hP ht_lt hno_mid hinv0 hp1
      rw [updatePairs_cons]
      have hinv0' : OGTInv J (some t₀) ((oldPref ++ [p]) ++ rest) assigned₀ := by
        simpa [List.append_assoc] using hinv0
      have hrec := updatePairs_preserves_pass1 hRig hP ht_lt hno_mid
        rest (oldPref ++ [p]) (pref ++ [(updatePair J p_max t assigned resNow p).1])
        (updatePair J p_max t assigned resNow p).2.1
        (updatePair J p_max t assigned resNow p).2.2 hinv0' hstep
      simpa [List.append_assoc] using hrec

/-! ### Pass 2 Invariant and Full Run Specification -/

private structure Pass2Inv {n : ℕ} (J : JobInstance n) (t : ℝ)
    (pref : List (PairState n)) (assigned resNow : Finset (Fin n)) : Prop where
  resNow_eq : resNow = reservedSet pref
  pref_valid : ∀ p ∈ pref, PairValid J t p
  pref_disj : pref.Pairwise fun p₁ p₂ ↦ Disjoint p₁.jobs p₂.jobs
  assigned_sub : ∀ j ∈ assigned, (J j).release ≤ t
  assigned_lt : ∀ j : Fin n, (J j).release < t → j ∈ assigned
  assigned_cover : ∀ j : Fin n, j ∈ assigned ↔ ∃ p ∈ pref, j ∈ p.jobs
  res_gt : ∀ p ∈ pref, ∀ u, p.reserved = some u → t < (J u).release
  res_valid : ∀ (h : ℕ) (hh : h < pref.length) (u : Fin n), pref[h].reserved = some u →
    u ∉ assigned ∧
    optLe pref[h].prevEnd (J u).release ∧
    (J u).release ≤ pref[h].lastEnd ∧
    pref[h].lastEnd < (J u).deadline
  res_distinct : pref.Pairwise fun p₁ p₂ ↦ ∀ u, p₁.reserved = some u → p₂.reserved ≠ some u
  res_max : ∀ (h : ℕ) (hh : h < pref.length) (w : Fin n),
    t < (J w).release →
    optLe pref[h].prevEnd (J w).release →
    (J w).release ≤ pref[h].lastEnd →
    pref[h].lastEnd < (J w).deadline →
    (∀ u, pref[h].reserved = some u → w ≠ u ∧ jobBetter J w u) →
    ∃ h' < h, ∃ hh' : h' < pref.length, pref[h'].reserved = some w
  cover_inv : ∀ (h : ℕ) (hh : h < pref.length) (pe : ℝ) (w : Fin n),
    pref[h].prevEnd = some pe →
    t < (J w).release →
    (J w).release ≤ pe →
    pref[h].lastEnd < (J w).deadline →
    ∃ h' < h, ∃ hh' : h' < pref.length, pref[h'].reserved = some w
  pref_covers_rem_job : ∀ (j : Fin n) (x : ℝ),
    (J j).release = t → j ∉ assigned →
    (J j).release ≤ x → x < (J j).deadline →
    ∀ (h : ℕ) (hh : h < pref.length),
      (∃ w ∈ pref[h].jobs, (J w).release ≤ x ∧ x < (J w).deadline) ∨
      (∃ u : Fin n, pref[h].reserved = some u ∧ (J u).release ≤ x ∧ x < (J u).deadline)
  mult_ok : ∀ (s : ℕ) (hs : s < pref.length) (j : Fin n),
    j ∈ pref[s].jobs → ∀ x : ℝ, (J j).release ≤ x → x < (J j).deadline →
    s + 1 ≤ coverCount J x

private lemma openNewPairs_preserves_inv {n : ℕ} {J : JobInstance n}
    (hRig : IsRigidInstance J) {p_max : ℝ} (hP : MaxProcLe p_max J) {t : ℝ} :
    ∀ (k : ℕ) (pref : List (PairState n)) (assigned resNow : Finset (Fin n)),
      (Finset.univ \ assigned).card = k →
      Pass2Inv J t pref assigned resNow →
      let res := openNewPairs J p_max t assigned resNow
      OGTInv J (some t) (pref ++ res.1) res.2.1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro pref assigned resNow hk hp2
    let S := releaseAtCands J t assigned ∅
    by_cases hS : S.Nonempty
    · let j := pickMaxD J S hS
      have hj_S : j ∈ S := pickMaxD_mem J S hS
      rcases mem_releaseAtCands.mp hj_S with ⟨hj_na, _, hj_rel⟩
      have hnot_res_at_t : ∀ w : Fin n, (J w).release = t → w ∉ resNow := fun w hwt hwr ↦ by
        rw [hp2.resNow_eq, mem_reservedSet] at hwr
        rcases hwr with ⟨h, hh, heq⟩
        linarith [hp2.res_gt pref[h] (List.getElem_mem hh) w heq]
      have hj_end_vis : (J j).deadline ≤ t + p_max := by
        have := (Job.isRigid_iff _).mp (hRig.isRigid j); have := hP.proc_le j; linarith
      let assigned' := insert j assigned
      let res := pickOverlap J p_max t none (J j).deadline assigned' resNow
      let resNow' := match res with | none => resNow | some u => insert u resNow
      let p : PairState n :=
        { track1 := ∅, track2 := {j}, prevEnd := none,
          lastEnd := (J j).deadline, lastJob := j, reserved := res }
      have hp_jobs : p.jobs = {j} := by rw [PairState.jobs_eq]; simp [p]
      have hass'_sub : ∀ w ∈ assigned', (J w).release ≤ t := fun w hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hwa
        · exact le_of_eq hj_rel
        · exact hp2.assigned_sub w hwa
      have hres_gt_j : ∀ u, res = some u → t < (J u).release := fun u hu ↦ by
        rcases mem_overlapCands.mp (pickOverlap_some_spec hu).1 with ⟨huna, _, _, _, _, hud⟩
        have hu_na0 : u ∉ assigned := fun h ↦ huna (Finset.mem_insert_of_mem h)
        have hu_ge_t : t ≤ (J u).release := by
          by_contra hlt; exact hu_na0 (hp2.assigned_lt u (lt_of_not_ge hlt))
        rcases lt_or_eq_of_le hu_ge_t with hlt | heq
        · exact hlt
        · have huS : u ∈ S := mem_releaseAtCands.mpr ⟨hu_na0, by simp, heq.symm⟩
          linarith [jobBetter_deadline_ge (pickMaxD_better J S hS huS)]
      have hres_props := pickOverlap_pair_props (prevEnd := none) hp2.resNow_eq
        hj_end_vis hass'_sub
      have hp2' : Pass2Inv J t (pref ++ [p]) assigned' resNow' :=
        { resNow_eq := by
            dsimp only [resNow']
            rw [reservedSet_append, hp2.resNow_eq, reservedSet_cons, reservedSet_nil]
            dsimp only [p]; cases res <;> simp [Finset.union_comm]
          pref_valid := fun q hq ↦ by
            rcases List.mem_append.mp hq with hq' | hq'
            · exact hp2.pref_valid q hq'
            · simp only [List.mem_singleton] at hq'; subst hq'; exact pairValid_new hRig hj_rel res
          pref_disj := pairwise_append_singleton hp2.pref_disj fun q hq ↦ by
            rw [hp_jobs, Finset.disjoint_singleton_right]
            exact fun h ↦ hj_na ((hp2.assigned_cover j).mpr ⟨q, hq, h⟩)
          assigned_sub := hass'_sub
          assigned_lt := fun w hw ↦ Finset.mem_insert_of_mem (hp2.assigned_lt w hw)
          assigned_cover := fun w ↦ by
            simp only [assigned', Finset.mem_insert, hp2.assigned_cover, List.mem_append,
              List.mem_singleton, or_and_right, exists_or, exists_eq_left, hp_jobs,
              Finset.mem_singleton, or_comm]
          res_gt := fun q hq u hu ↦ by
            rcases List.mem_append.mp hq with hq' | hq'
            · exact hp2.res_gt q hq' u hu
            · simp only [List.mem_singleton] at hq'; subst hq'; exact hres_gt_j u hu
          res_valid := fun h hh u hu ↦ by
            rcases getElem_append_singleton_cases pref p hh with ⟨hlt, heq⟩ | ⟨rfl, heq⟩
            · rw [heq] at hu ⊢
              rcases hp2.res_valid h hlt u hu with ⟨_, h2, h3, h4⟩
              have hgt := hp2.res_gt pref[h] (List.getElem_mem hlt) u hu
              exact ⟨fun hm ↦ not_lt_of_ge (hass'_sub u hm) hgt, h2, h3, h4⟩
            · rw [heq] at hu ⊢
              rcases hres_props.1 u hu with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩
          res_distinct := pairwise_append_singleton hp2.res_distinct fun q hq u hqu hpu ↦
            (hres_props.1 u hpu).2.2.2.2 q hq hqu
          res_max := fun h hh w hwt hwp hwl hwd hbet ↦ by
            rcases getElem_append_singleton_cases pref p hh with ⟨hlt, heq⟩ | ⟨rfl, heq⟩
            · rw [heq] at hwp hwl hwd hbet
              rcases hp2.res_max h hlt w hwt hwp hwl hwd hbet with ⟨h', hh', hh'l, hres⟩
              exact ⟨h', hh', by simp; omega, by rw [List.getElem_append_left hh'l]; exact hres⟩
            · rw [heq] at hwp hwl hwd hbet
              rcases hres_props.2 w hwt hwp hwl hwd hbet with ⟨h', hh', hres⟩
              exact ⟨h', hh', by simp; omega, by rw [List.getElem_append_left hh']; exact hres⟩
          cover_inv := fun h hh pe w hpe hwt hwpe hwd ↦ by
            rcases getElem_append_singleton_cases pref p hh with ⟨hlt, heq⟩ | ⟨rfl, heq⟩
            · rw [heq] at hpe hwd
              rcases hp2.cover_inv h hlt pe w hpe hwt hwpe hwd with ⟨h', hh', hh'l, hres⟩
              exact ⟨h', hh', by simp; omega, by rw [List.getElem_append_left hh'l]; exact hres⟩
            · rw [heq] at hpe; simp [p] at hpe
          pref_covers_rem_job := fun j' x hj't hj'na hx1 hx2 h hh ↦ by
            have hj'na0 : j' ∉ assigned := fun hm ↦ hj'na (Finset.mem_insert_of_mem hm)
            rcases getElem_append_singleton_cases pref p hh with ⟨hlt, heq⟩ | ⟨rfl, heq⟩
            · rw [heq]; exact hp2.pref_covers_rem_job j' x hj't hj'na0 hx1 hx2 h hlt
            · rw [heq]
              have hj'S : j' ∈ S := mem_releaseAtCands.mpr ⟨hj'na0, by simp, hj't⟩
              have hbet := pickMaxD_better J S hS hj'S
              exact Or.inl ⟨j, by simp [hp_jobs], by linarith,
                lt_of_lt_of_le hx2 (jobBetter_deadline_ge hbet)⟩
          mult_ok := fun s hs w hw x hx1 hx2 ↦ by
            rcases getElem_append_singleton_cases pref p hs with ⟨hlt, heq⟩ | ⟨rfl, heq⟩
            · rw [heq] at hw; exact hp2.mult_ok s hlt w hw x hx1 hx2
            · rw [heq, hp_jobs, Finset.mem_singleton] at hw; subst hw
              exact prefix_coverCount_ge J t x pref j ⟨hx1, hx2⟩ hj_rel
                (fun q hq h ↦ hj_na ((hp2.assigned_cover j).mpr ⟨q, hq, h⟩))
                hp2.pref_disj (fun q hq v hv ↦ (hp2.pref_valid q hq).all_rel_le v hv)
                hp2.res_gt hp2.res_distinct (hp2.pref_covers_rem_job j x hj_rel hj_na hx1 hx2) }
      have hcard_lt : (Finset.univ \ assigned').card < k := by
        rw [← hk]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
        · intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hu, hni⟩
          exact Finset.mem_sdiff.mpr ⟨hu, fun ha ↦ hni (Finset.mem_insert_of_mem ha)⟩
        · exact ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj_na⟩,
            fun hm ↦ (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_self _ _)⟩
      have hrec := ih _ hcard_lt (pref ++ [p]) assigned' resNow' rfl hp2'
      have hunf1 : (openNewPairs J p_max t assigned resNow).1 =
          p :: (openNewPairs J p_max t assigned' resNow').1 := by
        rw [openNewPairs_eq]
        simp only [show (releaseAtCands J t assigned ∅).Nonempty from hS, ↓reduceDIte]; rfl
      have hunf2 : (openNewPairs J p_max t assigned resNow).2.1 =
          (openNewPairs J p_max t assigned' resNow').2.1 := by
        rw [openNewPairs_eq]
        simp only [show (releaseAtCands J t assigned ∅).Nonempty from hS, ↓reduceDIte]; rfl
      dsimp only
      rw [hunf1, hunf2]
      simpa [List.append_assoc] using hrec
    · have hunf1 : (openNewPairs J p_max t assigned resNow).1 = [] := by
        rw [openNewPairs_eq]
        simp only [show ¬ (releaseAtCands J t assigned ∅).Nonempty from hS, ↓reduceDIte]
      have hunf2 : (openNewPairs J p_max t assigned resNow).2.1 = assigned := by
        rw [openNewPairs_eq]
        simp only [show ¬ (releaseAtCands J t assigned ∅).Nonempty from hS, ↓reduceDIte]
      have hass_iff : ∀ w : Fin n, w ∈ assigned ↔ (J w).release ≤ t := fun w ↦ by
        refine ⟨hp2.assigned_sub w, fun hle ↦ ?_⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hp2.assigned_lt w hlt
        · by_contra hna
          exact hS ⟨w, mem_releaseAtCands.mpr ⟨hna, by simp, heq⟩⟩
      dsimp only
      rw [hunf1, hunf2, List.append_nil]
      exact
        { assigned_iff_none := fun h ↦ by simp at h
          assigned_iff_some := fun t' ht' ↦ by
            simp only [Option.some.injEq] at ht'; subst ht'; exact hass_iff
          pairs_valid := fun t' ht' ↦ by
            simp only [Option.some.injEq] at ht'; subst ht'; exact hp2.pref_valid
          ps_empty_of_none := fun h ↦ by simp at h
          pairs_disj := hp2.pref_disj
          pairs_cover := hp2.assigned_cover
          res_valid := hp2.res_valid
          res_distinct := hp2.res_distinct
          res_max := fun h hh w hwna ↦
            hp2.res_max h hh w (lt_of_not_ge fun hle ↦ hwna ((hass_iff w).mpr hle))
          cover_inv := fun h hh pe w hpe hwna ↦
            hp2.cover_inv h hh pe w hpe (lt_of_not_ge fun hle ↦ hwna ((hass_iff w).mpr hle))
          mult_ok := hp2.mult_ok }

private def optLeCur (curT : Option ℝ) (x : ℝ) : Prop :=
  match curT with
  | none => False
  | some t₀ => x ≤ t₀

private lemma ogtStep_preserves_inv {n : ℕ} {J : JobInstance n}
    (hRig : IsRigidInstance J) {p_max : ℝ} (hP : MaxProcLe p_max J)
    {curT : Option ℝ} {t : ℝ} (ht_gt : optLt curT t)
    (hno_mid : ∀ j : Fin n, (J j).release < t → optLeCur curT (J j).release)
    {ps : List (PairState n)} {assigned : Finset (Fin n)}
    (hinv : OGTInv J curT ps assigned) :
    let st' := ogtStep J p_max t (ps, assigned)
    OGTInv J (some t) st'.1 st'.2 := by
  cases curT with
  | none =>
    have hps : ps = [] := hinv.ps_empty_of_none rfl
    have hass : assigned = ∅ := hinv.assigned_iff_none rfl
    subst hps; subst hass
    have hp2 : Pass2Inv J t [] ∅ ∅ :=
      { resNow_eq := reservedSet_nil.symm, pref_valid := by simp, pref_disj := List.Pairwise.nil,
        assigned_sub := by simp, assigned_lt := fun j hj ↦ absurd hj (hno_mid j),
        assigned_cover := by simp, res_gt := by simp, res_valid := by simp,
        res_distinct := List.Pairwise.nil, res_max := by simp, cover_inv := by simp,
        pref_covers_rem_job := by simp, mult_ok := by simp }
    have hres := openNewPairs_preserves_inv hRig hP _ [] ∅ ∅ rfl hp2
    simpa [ogtStep_eq, updatePairs_nil] using hres
  | some t₀ =>
    have ht_lt : t₀ < t := optLt_some.mp ht_gt
    have hp1_init : Pass1Inv J t [] ps [] assigned ∅ :=
      { len_eq := rfl, resNow_eq := reservedSet_nil.symm, pref_valid := by simp,
        pref_disj := List.Pairwise.nil, pref_rem_disj := by simp,
        assigned_sub := fun j hj ↦
          le_trans ((hinv.assigned_iff_some t₀ rfl j).mp hj) (le_of_lt ht_lt),
        assigned_lt := fun j hj ↦ (hinv.assigned_iff_some t₀ rfl j).mpr (hno_mid j hj),
        assigned_cover := fun j ↦ by simp [hinv.pairs_cover],
        res_gt := by simp, res_valid := by simp, res_distinct := List.Pairwise.nil,
        res_max := by simp, cover_inv := by simp, no_drop := by simp,
        pref_covers_rem_job := by simp, mult_ok := by simp }
    have hp1_end := updatePairs_preserves_pass1 hRig hP ht_lt hno_mid ps [] [] assigned ∅
      (by simpa using hinv) hp1_init
    simp only [List.nil_append] at hp1_end
    have hp2_init : Pass2Inv J t (updatePairs J p_max t ps assigned ∅).1
        (updatePairs J p_max t ps assigned ∅).2.1
        (updatePairs J p_max t ps assigned ∅).2.2 :=
      { resNow_eq := hp1_end.resNow_eq
        pref_valid := hp1_end.pref_valid
        pref_disj := hp1_end.pref_disj
        assigned_sub := hp1_end.assigned_sub
        assigned_lt := hp1_end.assigned_lt
        assigned_cover := fun j ↦ by simpa using hp1_end.assigned_cover j
        res_gt := hp1_end.res_gt
        res_valid := hp1_end.res_valid
        res_distinct := hp1_end.res_distinct
        res_max := hp1_end.res_max
        cover_inv := hp1_end.cover_inv
        pref_covers_rem_job := hp1_end.pref_covers_rem_job
        mult_ok := hp1_end.mult_ok }
    have hres := openNewPairs_preserves_inv hRig hP _ _ _ _ rfl hp2_init
    simpa [ogtStep_eq] using hres

private lemma ogtRunList_preserves_inv {n : ℕ} {J : JobInstance n}
    (hRig : IsRigidInstance J) {p_max : ℝ} (hP : MaxProcLe p_max J) :
    ∀ (ts : List ℝ) (curT : Option ℝ) (ps : List (PairState n)) (assigned : Finset (Fin n)),
      ts.Pairwise (· < ·) →
      (∀ t ∈ ts, optLt curT t) →
      (∀ j : Fin n, (∃ t ∈ ts, (J j).release < t) →
        (J j).release ∈ ts ∨ optLeCur curT (J j).release) →
      OGTInv J curT ps assigned →
      let st' := ogtRunList J p_max ts (ps, assigned)
      OGTInv J (ts.getLast?.or curT) st'.1 st'.2
  | [], curT, ps, assigned, _, _, _, hinv => by simpa [ogtRunList_nil] using hinv
  | t :: rest, curT, ps, assigned, hpw, hgt, hcov, hinv => by
      have hno_mid : ∀ j : Fin n, (J j).release < t → optLeCur curT (J j).release := by
        intro j hj
        rcases hcov j ⟨t, List.mem_cons_self .., hj⟩ with hmem | hcur
        · rcases List.mem_cons.mp hmem with heq | hrest
          · linarith
          · have hlt := (List.pairwise_cons.mp hpw).1 (J j).release hrest
            linarith
        · exact hcur
      have hstep := ogtStep_preserves_inv hRig hP (hgt t (List.mem_cons_self ..)) hno_mid hinv
      have hrec := ogtRunList_preserves_inv hRig hP rest (some t)
        (ogtStep J p_max t (ps, assigned)).1 (ogtStep J p_max t (ps, assigned)).2
        (List.pairwise_cons.mp hpw).2
        (fun t' ht' ↦ optLt_some.mpr ((List.pairwise_cons.mp hpw).1 t' ht'))
        (fun j ⟨t', ht', hjlt⟩ ↦ by
          by_cases hle : (J j).release ≤ t
          · exact Or.inr hle
          · rcases hcov j ⟨t', List.mem_cons_of_mem _ ht', hjlt⟩ with hmem | hcur
            · rcases List.mem_cons.mp hmem with heq | hrest
              · linarith
              · exact Or.inl hrest
            · cases curT with
              | none => exact False.elim hcur
              | some t₀ =>
                have ht0 : t₀ < t := optLt_some.mp (hgt t (List.mem_cons_self ..))
                exact Or.inr (le_trans hcur (le_of_lt ht0)))
        hstep
      have hlast : (rest.getLast?.or (some t)) = ((t :: rest).getLast?.or curT) := by
        cases rest with
        | nil => rfl
        | cons b tl =>
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil b tl),
            List.getLast?_eq_some_getLast (List.cons_ne_nil t (b :: tl))]
          simp [List.getLast_cons (List.cons_ne_nil b tl)]
      dsimp only
      rw [← hlast, ogtRunList_cons]
      exact hrec

/-- Running `ogtRunList` over all release times at or before `t` places every job `i` with
`(J i).release ≤ t` into some pair. -/
public lemma ogtRunList_prefix_covers {n : ℕ} {J : JobInstance n}
    (hRig : IsRigidInstance J) {p_max : ℝ} (hP : MaxProcLe p_max J)
    (t : ℝ) (i : Fin n) (hi : (J i).release ≤ t) :
    let ts := (releaseTimes J).filter (fun x ↦ decide (x ≤ t))
    ∃ p ∈ (ogtRunList J p_max ts ([], ∅)).1, i ∈ p.jobs := by
  let ts := (releaseTimes J).filter (fun x ↦ decide (x ≤ t))
  have hinv0 : OGTInv J none ([] : List (PairState n)) ∅ :=
    { assigned_iff_none := fun _ ↦ rfl, assigned_iff_some := fun _ h ↦ by simp at h,
      pairs_valid := fun _ h ↦ by simp at h, ps_empty_of_none := fun _ ↦ rfl,
      pairs_disj := List.Pairwise.nil, pairs_cover := by simp,
      res_valid := by simp, res_distinct := List.Pairwise.nil,
      res_max := by simp, cover_inv := by simp, mult_ok := by simp }
  have hinv1 := ogtRunList_preserves_inv hRig hP ts none [] ∅
    ((releaseTimes_pairwise_lt J).filter _) (fun _ _ ↦ optLt_none _)
    (fun k ⟨x, hx, hklt⟩ ↦ Or.inl (List.mem_filter.mpr
      ⟨mem_releaseTimes.mpr ⟨k, rfl⟩,
        decide_eq_true
          (le_trans (le_of_lt hklt) (of_decide_eq_true (List.mem_filter.mp hx).2))⟩))
    hinv0
  have hi_ts : (J i).release ∈ ts :=
    List.mem_filter.mpr ⟨mem_releaseTimes.mpr ⟨i, rfl⟩, decide_eq_true hi⟩
  have hne : ts ≠ [] := List.ne_nil_of_mem hi_ts
  let tmax := ts.getLast hne
  have hlast : (ts.getLast?.or none) = some tmax := by
    rw [List.getLast?_eq_some_getLast hne]; rfl
  rw [hlast] at hinv1
  have hi_le_max : (J i).release ≤ tmax := by
    rcases List.getElem_of_mem hi_ts with ⟨idx, hidx, heq⟩
    have hlen : ts.length - 1 < ts.length := by
      have : 0 < ts.length := List.length_pos_of_ne_nil hne; omega
    have hgl : ts[ts.length - 1] = tmax := (List.getLast_eq_getElem hne).symm
    by_cases hlt : idx < ts.length - 1
    · have := List.pairwise_iff_getElem.mp ((releaseTimes_pairwise_lt J).filter _)
        idx (ts.length - 1) hidx hlen hlt
      rw [heq, hgl] at this; exact le_of_lt this
    · have : idx = ts.length - 1 := by omega
      subst this; rw [← heq, hgl]
  exact (hinv1.pairs_cover i).mp ((hinv1.assigned_iff_some tmax rfl i).mpr hi_le_max)

/-- Main structural specification of `ogtPairs J p_max` on any rigid instance with
`MaxProcLe p_max`: track validity, pairwise disjointness, full job coverage, and pointwise
multiplicity `s + 1 ≤ coverCount J x`. -/
public theorem ogtPairs_spec {n : ℕ} {J : JobInstance n} (hRig : IsRigidInstance J)
    {p_max : ℝ} (hP : MaxProcLe p_max J) :
    let ps := ogtPairs J p_max
    (∀ p ∈ ps, IsTrack J p.track1 ∧ IsTrack J p.track2 ∧ Disjoint p.track1 p.track2) ∧
    (ps.Pairwise fun p₁ p₂ ↦ Disjoint p₁.jobs p₂.jobs) ∧
    (∀ j : Fin n, ∃ p ∈ ps, j ∈ p.jobs) ∧
    (∀ (s : ℕ) (hs : s < ps.length) (j : Fin n),
      j ∈ ps[s].jobs → ∀ x : ℝ, (J j).release ≤ x → x < (J j).deadline →
      s + 1 ≤ coverCount J x) := by
  have hinv0 : OGTInv J none ([] : List (PairState n)) ∅ :=
    { assigned_iff_none := fun _ ↦ rfl, assigned_iff_some := fun _ h ↦ by simp at h,
      pairs_valid := fun _ h ↦ by simp at h, ps_empty_of_none := fun _ ↦ rfl,
      pairs_disj := List.Pairwise.nil, pairs_cover := by simp,
      res_valid := by simp, res_distinct := List.Pairwise.nil,
      res_max := by simp, cover_inv := by simp, mult_ok := by simp }
  have hrun := ogtRunList_preserves_inv hRig hP (releaseTimes J) none [] ∅
    (releaseTimes_pairwise_lt J) (fun _ _ ↦ optLt_none _)
    (fun j _ ↦ Or.inl (mem_releaseTimes.mpr ⟨j, rfl⟩)) hinv0
  cases hts : releaseTimes J with
  | nil =>
    have hnone : ((releaseTimes J).getLast?.or none) = none := by rw [hts]; rfl
    rw [hnone] at hrun
    have hps : ogtPairs J p_max = [] := by rw [ogtPairs_eq]; exact hrun.ps_empty_of_none rfl
    refine ⟨by rw [hps]; simp, by rw [hps]; exact List.Pairwise.nil, fun j ↦ ?_, by rw [hps]; simp⟩
    have hm : (J j).release ∈ releaseTimes J := mem_releaseTimes.mpr ⟨j, rfl⟩
    rw [hts] at hm; simp at hm
  | cons t₀ rest =>
    have hne : releaseTimes J ≠ [] := by rw [hts]; exact List.cons_ne_nil t₀ rest
    let tmax := (releaseTimes J).getLast hne
    have hlast : ((releaseTimes J).getLast?.or none) = some tmax := by
      rw [List.getLast?_eq_some_getLast hne]; rfl
    rw [hlast] at hrun
    have hle_max : ∀ j : Fin n, (J j).release ≤ tmax := by
      intro j
      have hm : (J j).release ∈ releaseTimes J := mem_releaseTimes.mpr ⟨j, rfl⟩
      rcases List.getElem_of_mem hm with ⟨i, hi, heq⟩
      have hlen : (releaseTimes J).length - 1 < (releaseTimes J).length := by
        have : 0 < (releaseTimes J).length := List.length_pos_of_ne_nil hne; omega
      have hget_last : (releaseTimes J)[(releaseTimes J).length - 1] = tmax :=
        (List.getLast_eq_getElem hne).symm
      by_cases hlt : i < (releaseTimes J).length - 1
      · have := List.pairwise_iff_getElem.mp (releaseTimes_pairwise_lt J) i
          ((releaseTimes J).length - 1) hi hlen hlt
        rw [heq, hget_last] at this; exact le_of_lt this
      · have hi_eq : i = (releaseTimes J).length - 1 := by omega
        subst hi_eq; rw [← heq, hget_last]
    dsimp only
    rw [ogtPairs_eq]
    refine ⟨fun p hp ↦ ?_, hrun.pairs_disj, fun j ↦ ?_, hrun.mult_ok⟩
    · have hv := hrun.pairs_valid tmax rfl p hp
      exact ⟨hv.track1_ok, hv.track2_ok, hv.tracks_disj⟩
    · exact (hrun.pairs_cover j).mp ((hrun.assigned_iff_some tmax rfl j).mpr (hle_max j))

end Papers.arxiv_2405_08595
