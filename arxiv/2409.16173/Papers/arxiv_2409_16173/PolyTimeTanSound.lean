module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Extending Stable and
   Popular Matching Algorithms from Bipartite to Arbitrary Instances", arXiv:2409.16173,
   https://arxiv.org/abs/2409.16173. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16173.Defs
public import Papers.arxiv_2409_16173.TanAlgorithm
public import Papers.arxiv_2409_16173.PolyTimeTan

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Semantic Soundness of Executable Tan's Algorithm (`tanList_sound`)

Proves that for every valid encoded strict roommates instance `inst : StrictEnc`, the
polynomial-time executable algorithm `tanList inst` (from `PolyTimeTan.lean`) decodes to a weakly
stable half-matching of `inst.toInstance hv`:

- `tanList_sound`: `IsHalfMatching (inst.toInstance hv).graph (decodeHalfMatching _ (tanList inst))`
  and `(inst.toInstance hv).toRoommatesInstance.IsWeaklyStable (decodeHalfMatching _
  (tanList inst))`.
-/

public section

namespace Papers.arxiv_2409_16173

open Combinatorics

section Soundness

private lemma getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Surviving edge finset represented by bitmask `mask`. -/
private def maskSet (m : ℕ) (mask : List Bool) : Finset (Fin m) :=
  Finset.univ.filter fun i => mask.getD i.val false = true

private lemma mem_maskSet {m : ℕ} {mask : List Bool} {i : Fin m} :
    i ∈ maskSet m mask ↔ mask.getD i.val false = true := by
  simp [maskSet]

private lemma edgeOther_eq_otherEnd (inst : StrictEnc) (hv : inst.Valid)
    {i : Fin inst.2.length} {w : Fin inst.1} (hinc : edgeInc inst.2[i] w.val = true) :
    ∃ hlt : edgeOther inst.2[i] w.val < inst.1,
      (inst.toInstance hv).graph.IsLink i w ⟨edgeOther inst.2[i] w.val, hlt⟩ := by
  have hlink := inst.toInstance_isLink hv i
  have ⟨h1, h2⟩ := hv.endpoints_lt i
  simp only [edgeInc_eq, Bool.or_eq_true, beq_iff_eq] at hinc
  rw [edgeOther_eq]
  rcases hinc with heq | heq
  · have hbeq : ((inst.2[i]).1.1 == w.val) = true := beq_iff_eq.mpr heq
    have hw : (⟨(inst.2[i]).1.1, h1⟩ : Fin inst.1) = w := Fin.ext heq
    refine ⟨by simp only [hbeq, ↓reduceIte]; exact h2, ?_⟩
    have hfin : (⟨if ((inst.2[i]).1.1 == w.val) = true then (inst.2[i]).1.2 else (inst.2[i]).1.1,
        by simp only [hbeq, ↓reduceIte]; exact h2⟩ : Fin inst.1) = ⟨(inst.2[i]).1.2, h2⟩ := by
      apply Fin.ext
      change (if ((inst.2[i]).1.1 == w.val) = true then (inst.2[i]).1.2 else (inst.2[i]).1.1) = _
      simp only [hbeq, ↓reduceIte]
    rw [hfin, ← hw]; exact hlink
  · have hne : (inst.2[i]).1.1 ≠ w.val := fun h => hv.loopless i (h.trans heq.symm)
    have hbeq : ((inst.2[i]).1.1 == w.val) = false := beq_eq_false_iff_ne.mpr hne
    have hw : (⟨(inst.2[i]).1.2, h2⟩ : Fin inst.1) = w := Fin.ext heq
    refine ⟨by simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; exact h1, ?_⟩
    have hfin : (⟨if ((inst.2[i]).1.1 == w.val) = true then (inst.2[i]).1.2 else (inst.2[i]).1.1,
        by simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; exact h1⟩ : Fin inst.1) =
        ⟨(inst.2[i]).1.1, h1⟩ := by
      apply Fin.ext
      change (if ((inst.2[i]).1.1 == w.val) = true then (inst.2[i]).1.2 else (inst.2[i]).1.1) = _
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [hfin, ← hw]; exact hlink.symm

private lemma mem_survIdxs_iff (inst : StrictEnc) (mask : List Bool) (w i : ℕ) :
    i ∈ survIdxs inst mask w ↔
      i < inst.2.length ∧ mask.getD i false = true ∧
        edgeInc (inst.2.getD i defaultEncEdge) w = true := by
  simp [survIdxs_eq]

private lemma survIdxs_nodup (inst : StrictEnc) (mask : List Bool) (w : ℕ) :
    (survIdxs inst mask w).Nodup :=
  List.Nodup.filter _ List.nodup_range

private lemma survIdxs_length_eq_card (inst : StrictEnc) (hv : inst.Valid)
    (mask : List Bool) (w : Fin inst.1) :
    (survIdxs inst mask w.val).length =
      (survInc (inst.toInstance hv) (maskSet inst.2.length mask) w).card := by
  have hnodup := survIdxs_nodup inst mask w.val
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun i hi => ⟨i, (mem_survIdxs_iff .. |>.mp (List.mem_toFinset.mp hi)).1⟩)
    (fun i hi => ?_) (fun _ _ _ _ h => congrArg Fin.val h) (fun i hi => ?_)
  · obtain ⟨hlt, hmask, hinc⟩ := (mem_survIdxs_iff ..).mp (List.mem_toFinset.mp hi)
    rw [getD_of_lt _ _ hlt] at hinc
    exact mem_survInc.mpr ⟨mem_maskSet.mpr hmask, (inst.toInstance_inc_iff hv ⟨i, hlt⟩ w).mpr hinc⟩
  · obtain ⟨hmask, hinc⟩ := mem_survInc.mp hi
    have hi_mem : i.val ∈ survIdxs inst mask w.val := (mem_survIdxs_iff ..).mpr
      ⟨i.isLt, mem_maskSet.mp hmask, by
        rw [getD_of_lt _ _ i.isLt]
        exact (inst.toInstance_inc_iff hv i w).mp hinc⟩
    exact ⟨i.val, List.mem_toFinset.mpr hi_mem, Fin.ext rfl⟩

private lemma bestIdx_true_spec (inst : StrictEnc) (w : ℕ) (idxs : List ℕ) :
    (idxs = [] → bestIdx true inst w idxs = none) ∧
    (idxs ≠ [] → ∃ i ∈ idxs, bestIdx true inst w idxs = some i ∧
      ∀ j ∈ idxs,
        edgePref (inst.2.getD j defaultEncEdge) w ≤ edgePref (inst.2.getD i defaultEncEdge) w) := by
  let f (i : ℕ) : ℤ := edgePref (inst.2.getD i defaultEncEdge) w
  have hfold : ∀ (l : List ℕ) (k : ℕ),
      ∃ i, (i = k ∨ i ∈ l) ∧
        l.foldl (bestIdxStep true inst w) (some k) = some i ∧
        f k ≤ f i ∧ ∀ j ∈ l, f j ≤ f i := by
    intro l
    induction l with
    | nil => intro k; exact ⟨k, Or.inl rfl, rfl, le_refl _, fun _ h => nomatch h⟩
    | cons a l ih =>
      intro k
      simp only [List.foldl_cons, bestIdxStep_eq, Option.elim_some, ↓reduceIte]
      by_cases hlt : f k < f a
      · have hdec : decide (f k < f a) = true := decide_eq_true hlt
        change ∃ i, (i = k ∨ i ∈ a :: l) ∧
          l.foldl (bestIdxStep true inst w) (if decide (f k < f a) = true then some a else some k) =
            some i ∧ f k ≤ f i ∧ ∀ j ∈ a :: l, f j ≤ f i
        simp only [hdec, ↓reduceIte]
        obtain ⟨i, hi_mem, hi_eq, hi_a, hi_l⟩ := ih a
        refine ⟨i, hi_mem.elim (fun h => Or.inr (h ▸ List.mem_cons_self ..))
          (fun h => Or.inr (List.mem_cons_of_mem _ h)), hi_eq, le_trans (le_of_lt hlt) hi_a,
          fun j hj => (List.mem_cons.mp hj).elim (fun h => h ▸ hi_a) (hi_l j)⟩
      · have hdec : decide (f k < f a) = false := decide_eq_false hlt
        change ∃ i, (i = k ∨ i ∈ a :: l) ∧
          l.foldl (bestIdxStep true inst w) (if decide (f k < f a) = true then some a else some k) =
            some i ∧ f k ≤ f i ∧ ∀ j ∈ a :: l, f j ≤ f i
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨i, hi_mem, hi_eq, hi_k, hi_l⟩ := ih k
        refine ⟨i, hi_mem.elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h)), hi_eq, hi_k,
          fun j hj => (List.mem_cons.mp hj).elim (fun h => h ▸ le_trans (not_lt.mp hlt) hi_k)
            (hi_l j)⟩
  cases idxs with
  | nil => exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | cons a l =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    rw [bestIdx_eq]
    simp only [List.foldl_cons, bestIdxStep_eq, Option.elim_none]
    obtain ⟨i, hi_mem, hi_eq, hi_a, hi_l⟩ := hfold l a
    exact ⟨i, hi_mem.elim (fun h => h ▸ List.mem_cons_self ..) (List.mem_cons_of_mem _), hi_eq,
      fun j hj => (List.mem_cons.mp hj).elim (fun h => h ▸ hi_a) (hi_l j)⟩

private lemma bestIdx_false_spec (inst : StrictEnc) (w : ℕ) (idxs : List ℕ) :
    (idxs = [] → bestIdx false inst w idxs = none) ∧
    (idxs ≠ [] → ∃ i ∈ idxs, bestIdx false inst w idxs = some i ∧
      ∀ j ∈ idxs,
        edgePref (inst.2.getD i defaultEncEdge) w ≤ edgePref (inst.2.getD j defaultEncEdge) w) := by
  let f (i : ℕ) : ℤ := edgePref (inst.2.getD i defaultEncEdge) w
  have hfold : ∀ (l : List ℕ) (k : ℕ),
      ∃ i, (i = k ∨ i ∈ l) ∧
        l.foldl (bestIdxStep false inst w) (some k) = some i ∧
        f i ≤ f k ∧ ∀ j ∈ l, f i ≤ f j := by
    intro l
    induction l with
    | nil => intro k; exact ⟨k, Or.inl rfl, rfl, le_refl _, fun _ h => nomatch h⟩
    | cons a l ih =>
      intro k
      simp only [List.foldl_cons, bestIdxStep_eq, Option.elim_some, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : f a < f k
      · have hdec : decide (f a < f k) = true := decide_eq_true hlt
        change ∃ i, (i = k ∨ i ∈ a :: l) ∧
          l.foldl (bestIdxStep false inst w)
            (if decide (f a < f k) = true then some a else some k) =
            some i ∧ f i ≤ f k ∧ ∀ j ∈ a :: l, f i ≤ f j
        simp only [hdec, ↓reduceIte]
        obtain ⟨i, hi_mem, hi_eq, hi_a, hi_l⟩ := ih a
        refine ⟨i, hi_mem.elim (fun h => Or.inr (h ▸ List.mem_cons_self ..))
          (fun h => Or.inr (List.mem_cons_of_mem _ h)), hi_eq, le_trans hi_a (le_of_lt hlt),
          fun j hj => (List.mem_cons.mp hj).elim (fun h => h ▸ hi_a) (hi_l j)⟩
      · have hdec : decide (f a < f k) = false := decide_eq_false hlt
        change ∃ i, (i = k ∨ i ∈ a :: l) ∧
          l.foldl (bestIdxStep false inst w)
            (if decide (f a < f k) = true then some a else some k) =
            some i ∧ f i ≤ f k ∧ ∀ j ∈ a :: l, f i ≤ f j
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨i, hi_mem, hi_eq, hi_k, hi_l⟩ := ih k
        refine ⟨i, hi_mem.elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h)), hi_eq, hi_k,
          fun j hj => (List.mem_cons.mp hj).elim (fun h => h ▸ le_trans hi_k (not_lt.mp hlt))
            (hi_l j)⟩
  cases idxs with
  | nil => exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | cons a l =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    rw [bestIdx_eq]
    simp only [List.foldl_cons, bestIdxStep_eq, Option.elim_none]
    obtain ⟨i, hi_mem, hi_eq, hi_a, hi_l⟩ := hfold l a
    exact ⟨i, hi_mem.elim (fun h => h ▸ List.mem_cons_self ..) (List.mem_cons_of_mem _), hi_eq,
      fun j hj => (List.mem_cons.mp hj).elim (fun h => h ▸ hi_a) (hi_l j)⟩

private lemma firstIdx_eq_some_iff (inst : StrictEnc) (hv : inst.Valid) (mask : List Bool)
    (w : Fin inst.1) (i : Fin inst.2.length) :
    firstIdx inst mask w.val = some i.val ↔
      IsFirst (inst.toInstance hv) (maskSet inst.2.length mask) w i := by
  obtain ⟨hnil, hcons⟩ := bestIdx_true_spec inst w.val (survIdxs inst mask w.val)
  constructor
  · intro hsome
    have hne : survIdxs inst mask w.val ≠ [] := fun h => by
      have := hnil h; rw [firstIdx_eq, this] at hsome; cases hsome
    obtain ⟨k, hk_mem, hk_eq, hk_max⟩ := hcons hne
    rw [firstIdx_eq, hk_eq] at hsome; injection hsome with hki; subst hki
    obtain ⟨hlt, hmask, hinc⟩ := (mem_survIdxs_iff ..).mp hk_mem
    rw [getD_of_lt _ _ hlt] at hinc
    refine ⟨mem_maskSet.mpr hmask, (inst.toInstance_inc_iff hv i w).mpr hinc, fun g hgS hgw => ?_⟩
    have hg_inc := (inst.toInstance_inc_iff hv g w).mp hgw
    have hg_mem : g.val ∈ survIdxs inst mask w.val := (mem_survIdxs_iff ..).mpr
      ⟨g.isLt, mem_maskSet.mp hgS, by rw [getD_of_lt _ _ g.isLt]; exact hg_inc⟩
    have hle := hk_max g.val hg_mem
    rw [getD_of_lt _ _ g.isLt, getD_of_lt _ _ i.isLt] at hle
    rw [inst.toInstance_pref_of_inc hv hg_inc, inst.toInstance_pref_of_inc hv hinc]
    exact_mod_cast hle
  · intro hfirst
    have hi_inc := (inst.toInstance_inc_iff hv i w).mp hfirst.2.1
    have hi_mem : i.val ∈ survIdxs inst mask w.val := (mem_survIdxs_iff ..).mpr
      ⟨i.isLt, mem_maskSet.mp hfirst.1, by rw [getD_of_lt _ _ i.isLt]; exact hi_inc⟩
    have hne : survIdxs inst mask w.val ≠ [] := List.ne_nil_of_mem hi_mem
    obtain ⟨k, hk_mem, hk_eq, hk_max⟩ := hcons hne
    obtain ⟨hlt, hmask, hinc⟩ := (mem_survIdxs_iff ..).mp hk_mem
    rw [getD_of_lt _ _ hlt] at hinc
    have hk_first : IsFirst (inst.toInstance hv) (maskSet inst.2.length mask) w ⟨k, hlt⟩ := by
      refine ⟨mem_maskSet.mpr hmask, (inst.toInstance_inc_iff hv ⟨k, hlt⟩ w).mpr hinc,
        fun g hgS hgw => ?_⟩
      have hg_inc := (inst.toInstance_inc_iff hv g w).mp hgw
      have hg_mem : g.val ∈ survIdxs inst mask w.val := (mem_survIdxs_iff ..).mpr
        ⟨g.isLt, mem_maskSet.mp hgS, by rw [getD_of_lt _ _ g.isLt]; exact hg_inc⟩
      have hle := hk_max g.val hg_mem
      rw [getD_of_lt _ _ g.isLt, getD_of_lt _ _ hlt] at hle
      rw [inst.toInstance_pref_of_inc hv hg_inc, inst.toInstance_pref_of_inc hv hinc]
      exact_mod_cast hle
    have hval : k = i.val := congrArg Fin.val (isFirst_unique hk_first hfirst)
    rw [firstIdx_eq, hk_eq, hval]

private lemma lastIdx_eq_some_iff (inst : StrictEnc) (hv : inst.Valid) (mask : List Bool)
    (w : Fin inst.1) (i : Fin inst.2.length) :
    lastIdx inst mask w.val = some i.val ↔
      IsLast (inst.toInstance hv) (maskSet inst.2.length mask) w i := by
  obtain ⟨hnil, hcons⟩ := bestIdx_false_spec inst w.val (survIdxs inst mask w.val)
  constructor
  · intro hsome
    have hne : survIdxs inst mask w.val ≠ [] := fun h => by
      have := hnil h; rw [lastIdx_eq, this] at hsome; cases hsome
    obtain ⟨k, hk_mem, hk_eq, hk_min⟩ := hcons hne
    rw [lastIdx_eq, hk_eq] at hsome; injection hsome with hki; subst hki
    obtain ⟨hlt, hmask, hinc⟩ := (mem_survIdxs_iff ..).mp hk_mem
    rw [getD_of_lt _ _ hlt] at hinc
    refine ⟨mem_maskSet.mpr hmask, (inst.toInstance_inc_iff hv i w).mpr hinc, fun g hgS hgw => ?_⟩
    have hg_inc := (inst.toInstance_inc_iff hv g w).mp hgw
    have hg_mem : g.val ∈ survIdxs inst mask w.val := (mem_survIdxs_iff ..).mpr
      ⟨g.isLt, mem_maskSet.mp hgS, by rw [getD_of_lt _ _ g.isLt]; exact hg_inc⟩
    have hle := hk_min g.val hg_mem
    rw [getD_of_lt _ _ g.isLt, getD_of_lt _ _ i.isLt] at hle
    rw [inst.toInstance_pref_of_inc hv hg_inc, inst.toInstance_pref_of_inc hv hinc]
    exact_mod_cast hle
  · intro hlast
    have hi_inc := (inst.toInstance_inc_iff hv i w).mp hlast.2.1
    have hi_mem : i.val ∈ survIdxs inst mask w.val := (mem_survIdxs_iff ..).mpr
      ⟨i.isLt, mem_maskSet.mp hlast.1, by rw [getD_of_lt _ _ i.isLt]; exact hi_inc⟩
    have hne : survIdxs inst mask w.val ≠ [] := List.ne_nil_of_mem hi_mem
    obtain ⟨k, hk_mem, hk_eq, hk_min⟩ := hcons hne
    obtain ⟨hlt, hmask, hinc⟩ := (mem_survIdxs_iff ..).mp hk_mem
    rw [getD_of_lt _ _ hlt] at hinc
    have hk_last : IsLast (inst.toInstance hv) (maskSet inst.2.length mask) w ⟨k, hlt⟩ := by
      refine ⟨mem_maskSet.mpr hmask, (inst.toInstance_inc_iff hv ⟨k, hlt⟩ w).mpr hinc,
        fun g hgS hgw => ?_⟩
      have hg_inc := (inst.toInstance_inc_iff hv g w).mp hgw
      have hg_mem : g.val ∈ survIdxs inst mask w.val := (mem_survIdxs_iff ..).mpr
        ⟨g.isLt, mem_maskSet.mp hgS, by rw [getD_of_lt _ _ g.isLt]; exact hg_inc⟩
      have hle := hk_min g.val hg_mem
      rw [getD_of_lt _ _ g.isLt, getD_of_lt _ _ hlt] at hle
      rw [inst.toInstance_pref_of_inc hv hg_inc, inst.toInstance_pref_of_inc hv hinc]
      exact_mod_cast hle
    have hval : k = i.val := congrArg Fin.val (isLast_unique hk_last hlast)
    rw [lastIdx_eq, hk_eq, hval]

private lemma secondIdx_eq_some_iff (inst : StrictEnc) (hv : inst.Valid) (mask : List Bool)
    (w : Fin inst.1) (i : Fin inst.2.length) :
    secondIdx inst mask w.val = some i.val ↔
      IsSecond (inst.toInstance hv) (maskSet inst.2.length mask) w i := by
  constructor
  · intro hsome
    rw [secondIdx_eq] at hsome
    cases hf : firstIdx inst mask w.val with
    | none => simp [hf] at hsome
    | some f =>
      simp only [hf, Option.elim_some] at hsome
      have hf_lt : f < inst.2.length := by
        obtain ⟨hnil, hcons⟩ := bestIdx_true_spec inst w.val (survIdxs inst mask w.val)
        have hne : survIdxs inst mask w.val ≠ [] := fun h => by
          rw [firstIdx_eq, hnil h] at hf; cases hf
        obtain ⟨k, hk_mem, hk_eq, _⟩ := hcons hne
        rw [firstIdx_eq, hk_eq] at hf; injection hf with hkf; subst hkf
        exact ((mem_survIdxs_iff ..).mp hk_mem).1
      have hf_first : IsFirst (inst.toInstance hv) (maskSet inst.2.length mask) w ⟨f, hf_lt⟩ :=
        (firstIdx_eq_some_iff inst hv mask w ⟨f, hf_lt⟩).mp hf
      obtain ⟨hnil, hcons⟩ :=
        bestIdx_true_spec inst w.val ((survIdxs inst mask w.val).filter (· != f))
      have hne : (survIdxs inst mask w.val).filter (· != f) ≠ [] := fun h => by
        rw [hnil h] at hsome; cases hsome
      obtain ⟨k, hk_mem, hk_eq, hk_max⟩ := hcons hne
      rw [hk_eq] at hsome; injection hsome with hki; subst hki
      obtain ⟨hk_surv, hk_nef⟩ := List.mem_filter.mp hk_mem
      obtain ⟨hlt, hmask, hinc⟩ := (mem_survIdxs_iff ..).mp hk_surv
      rw [getD_of_lt _ _ hlt] at hinc
      have hne_fi : (⟨f, hf_lt⟩ : Fin inst.2.length) ≠ i := fun h => by
        have : i.val = f := (congrArg Fin.val h).symm
        simp [this] at hk_nef
      refine ⟨mem_maskSet.mpr hmask, (inst.toInstance_inc_iff hv i w).mpr hinc,
        ⟨⟨f, hf_lt⟩, hf_first, hne_fi⟩, fun g hgS hgw hng => ?_⟩
      have hg_inc := (inst.toInstance_inc_iff hv g w).mp hgw
      have hne_gf : g.val ≠ f := fun h => hng ((Fin.ext (a := g) (b := ⟨f, hf_lt⟩) h) ▸ hf_first)
      have hg_mem : g.val ∈ (survIdxs inst mask w.val).filter (· != f) :=
        List.mem_filter.mpr ⟨(mem_survIdxs_iff ..).mpr
          ⟨g.isLt, mem_maskSet.mp hgS, by rw [getD_of_lt _ _ g.isLt]; exact hg_inc⟩,
          by simp [hne_gf]⟩
      have hle := hk_max g.val hg_mem
      rw [getD_of_lt _ _ g.isLt, getD_of_lt _ _ i.isLt] at hle
      rw [inst.toInstance_pref_of_inc hv hg_inc, inst.toInstance_pref_of_inc hv hinc]
      exact_mod_cast hle
  · intro hsec
    obtain ⟨f, hf_first, hne_fi⟩ := hsec.2.2.1
    have hf_eq := (firstIdx_eq_some_iff inst hv mask w f).mpr hf_first
    rw [secondIdx_eq, hf_eq, Option.elim_some]
    obtain ⟨_, hcons⟩ :=
      bestIdx_true_spec inst w.val ((survIdxs inst mask w.val).filter (· != f.val))
    have hi_inc := (inst.toInstance_inc_iff hv i w).mp hsec.2.1
    have hne_if_val : i.val ≠ f.val := fun h => hne_fi (Fin.ext h.symm)
    have hi_mem : i.val ∈ (survIdxs inst mask w.val).filter (· != f.val) :=
      List.mem_filter.mpr ⟨(mem_survIdxs_iff ..).mpr
        ⟨i.isLt, mem_maskSet.mp hsec.1, by rw [getD_of_lt _ _ i.isLt]; exact hi_inc⟩,
        by simp [hne_if_val]⟩
    obtain ⟨k, hk_mem, hk_eq, hk_max⟩ := hcons (List.ne_nil_of_mem hi_mem)
    obtain ⟨hk_surv, hk_nef⟩ := List.mem_filter.mp hk_mem
    obtain ⟨hlt, hmask, hinc⟩ := (mem_survIdxs_iff ..).mp hk_surv
    rw [getD_of_lt _ _ hlt] at hinc
    have hk_sec : IsSecond (inst.toInstance hv) (maskSet inst.2.length mask) w ⟨k, hlt⟩ := by
      refine ⟨mem_maskSet.mpr hmask, (inst.toInstance_inc_iff hv ⟨k, hlt⟩ w).mpr hinc,
        ⟨f, hf_first, fun h => by
          have : k = f.val := (congrArg Fin.val h).symm
          simp [this] at hk_nef⟩, fun g hgS hgw hng => ?_⟩
      have hg_inc := (inst.toInstance_inc_iff hv g w).mp hgw
      have hne_gf : g.val ≠ f.val := fun h => hng ((Fin.ext h) ▸ hf_first)
      have hg_mem : g.val ∈ (survIdxs inst mask w.val).filter (· != f.val) :=
        List.mem_filter.mpr ⟨(mem_survIdxs_iff ..).mpr
          ⟨g.isLt, mem_maskSet.mp hgS, by rw [getD_of_lt _ _ g.isLt]; exact hg_inc⟩,
          by simp [hne_gf]⟩
      have hle := hk_max g.val hg_mem
      rw [getD_of_lt _ _ g.isLt, getD_of_lt _ _ hlt] at hle
      rw [inst.toInstance_pref_of_inc hv hg_inc, inst.toInstance_pref_of_inc hv hinc]
      exact_mod_cast hle
    have hval : k = i.val := congrArg Fin.val (isSecond_unique hk_sec hsec)
    rw [hk_eq, hval]

private lemma isDominatedByFirst_iff (inst : StrictEnc) (hv : inst.Valid) (mask : List Bool)
    (i : Fin inst.2.length) :
    isDominatedByFirst inst mask i.val = true ↔
      i ∈ maskSet inst.2.length mask ∧
      ∃ (x w : Fin inst.1) (f : Fin inst.2.length),
        (inst.toInstance hv).graph.IsLink f x w ∧
        IsFirst (inst.toInstance hv) (maskSet inst.2.length mask) x f ∧
        (inst.toInstance hv).graph.Inc i w ∧
        (inst.toInstance hv).pref w i < (inst.toInstance hv).pref w f := by
  let I := inst.toInstance hv
  let S := maskSet inst.2.length mask
  constructor
  · intro h
    rw [isDominatedByFirst_eq] at h
    simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range] at h
    obtain ⟨hmask, x, hx_lt, hfx⟩ := h
    refine ⟨mem_maskSet.mpr hmask, ?_⟩
    cases hf : firstIdx inst mask x with
    | none => simp [hf] at hfx
    | some f =>
      simp only [hf, Option.elim_some, Bool.and_eq_true, decide_eq_true_eq] at hfx
      have hf_lt : f < inst.2.length := by
        obtain ⟨hnil, hcons⟩ := bestIdx_true_spec inst x (survIdxs inst mask x)
        have hne : survIdxs inst mask x ≠ [] := fun h0 => by
          rw [firstIdx_eq, hnil h0] at hf; cases hf
        obtain ⟨k, hk_mem, hk_eq, _⟩ := hcons hne
        rw [firstIdx_eq, hk_eq] at hf; injection hf with hkf; subst hkf
        exact ((mem_survIdxs_iff ..).mp hk_mem).1
      have hf_first : IsFirst I S ⟨x, hx_lt⟩ ⟨f, hf_lt⟩ :=
        (firstIdx_eq_some_iff inst hv mask ⟨x, hx_lt⟩ ⟨f, hf_lt⟩).mp hf
      have hf_incX := (inst.toInstance_inc_iff hv ⟨f, hf_lt⟩ ⟨x, hx_lt⟩).mp hf_first.2.1
      obtain ⟨hw_lt, hlink_f⟩ := edgeOther_eq_otherEnd inst hv hf_incX
      rw [getD_of_lt _ _ hf_lt, getD_of_lt _ _ i.isLt] at hfx
      have hi_incW : I.graph.Inc i ⟨edgeOther inst.2[f] x, hw_lt⟩ :=
        (inst.toInstance_inc_iff hv i ⟨edgeOther inst.2[f] x, hw_lt⟩).mpr hfx.1
      have hf_incW : edgeInc inst.2[f] (edgeOther inst.2[f] x) = true :=
        (inst.toInstance_inc_iff hv ⟨f, hf_lt⟩ ⟨edgeOther inst.2[f] x, hw_lt⟩).mp
          (inc_right_of_isLink hlink_f)
      refine ⟨⟨x, hx_lt⟩, ⟨edgeOther inst.2[f] x, hw_lt⟩, ⟨f, hf_lt⟩, hlink_f, hf_first, hi_incW,
        ?_⟩
      rw [inst.toInstance_pref_of_inc hv hfx.1, inst.toInstance_pref_of_inc hv hf_incW]
      exact_mod_cast hfx.2
  · rintro ⟨hiS, x, w, f, hlink_f, hf_first, hi_incW, hlt⟩
    rw [isDominatedByFirst_eq]
    simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range]
    refine ⟨mem_maskSet.mp hiS, x.val, x.isLt, ?_⟩
    rw [(firstIdx_eq_some_iff inst hv mask x f).mpr hf_first]
    simp only [Option.elim_some, Bool.and_eq_true, decide_eq_true_eq,
      getD_of_lt _ _ f.isLt, getD_of_lt _ _ i.isLt]
    have hf_incX := (inst.toInstance_inc_iff hv f x).mp hf_first.2.1
    obtain ⟨hw_lt, hlink_oth⟩ := edgeOther_eq_otherEnd inst hv hf_incX
    have hw_eq : (⟨edgeOther inst.2[f] x.val, hw_lt⟩ : Fin inst.1) = w := by
      have h12 := hlink_oth.ends_eq.symm.trans hlink_f.ends_eq
      rcases Sym2.eq_iff.mp h12 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (I.loopless.ne_of_isLink hlink_f)
    have hval : edgeOther inst.2[f] x.val = w.val := congrArg Fin.val hw_eq
    have hi_inc' : edgeInc inst.2[i] (edgeOther inst.2[f] x.val) = true := by
      rw [hval]; exact (inst.toInstance_inc_iff hv i w).mp hi_incW
    have hf_incW : edgeInc inst.2[f] w.val = true :=
      (inst.toInstance_inc_iff hv f w).mp (inc_right_of_isLink hlink_f)
    rw [inst.toInstance_pref_of_inc hv ((inst.toInstance_inc_iff hv i w).mp hi_incW),
      inst.toInstance_pref_of_inc hv hf_incW] at hlt
    have hltZ : edgePref inst.2[i] w.val < edgePref inst.2[f] w.val := by exact_mod_cast hlt
    refine ⟨hi_inc', ?_⟩
    change edgePref inst.2[i] (edgeOther inst.2[f] x.val) <
      edgePref inst.2[f] (edgeOther inst.2[f] x.val)
    rwa [hval]

private lemma tanPhase1_sound (inst : StrictEnc) (hv : inst.Valid) :
    FirstLast (inst.toInstance hv) (maskSet inst.2.length (tanPhase1 inst)) ∧
    DomDeleted (inst.toInstance hv) (maskSet inst.2.length (tanPhase1 inst)) := by
  let I := inst.toInstance hv
  let m := inst.2.length
  let maskAt (k : ℕ) : List Bool := (phase1Step inst)^[k] (List.replicate m true)
  have hinv : ∀ k : ℕ,
      DomByFirst I (maskSet m (maskAt k)) ∧
      (FirstLast I (maskSet m (maskAt k)) ∨ (maskSet m (maskAt k)).card + k ≤ m) := by
    intro k
    induction k with
    | zero =>
      have hS0 : maskSet m (maskAt 0) = Finset.univ := by
        ext i; simp [maskSet, maskAt]
      refine ⟨fun _ _ _ _ hnot => absurd (by rw [hS0]; exact Finset.mem_univ _) hnot,
        Or.inr (by rw [hS0]; simp)⟩
    | succ k ih =>
      obtain ⟨hdom, hfl_or⟩ := ih
      have hstep_eq : maskAt (k + 1) = phase1Step inst (maskAt k) :=
        Function.iterate_succ_apply' (phase1Step inst) k _
      rw [hstep_eq, phase1Step_eq]
      cases hfind : (List.range m).find? (isDominatedByFirst inst (maskAt k)) with
      | none =>
        simp only [Option.elim_none]
        have hfl : FirstLast I (maskSet m (maskAt k)) := by
          intro e x w hlink hx_first
          refine ⟨hx_first.1, inc_right_of_isLink hlink, fun g hgS hgw => ?_⟩
          by_contra hlt
          have hdom_g : isDominatedByFirst inst (maskAt k) g.val = true :=
            (isDominatedByFirst_iff inst hv (maskAt k) g).mpr
              ⟨hgS, x, w, e, hlink, hx_first, hgw, not_le.mp hlt⟩
          have hnone := List.find?_eq_none.mp hfind g.val (List.mem_range.mpr g.isLt)
          simp [hdom_g] at hnone
        exact ⟨hdom, Or.inl hfl⟩
      | some i₀ =>
        simp only [Option.elim_some]
        have hi₀_dom : isDominatedByFirst inst (maskAt k) i₀ = true :=
          List.find?_some (p := isDominatedByFirst inst (maskAt k)) hfind
        have hi₀_lt : i₀ < m := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        obtain ⟨hi₀S, x₀, w₀, e₀, hlink0, hx0_first, hi₀_w0, hi₀_lt_pref⟩ :=
          (isDominatedByFirst_iff inst hv (maskAt k) ⟨i₀, hi₀_lt⟩).mp hi₀_dom
        have hS' : maskSet m ((List.range m).map fun i => (maskAt k).getD i false && (i != i₀)) =
            (maskSet m (maskAt k)).erase ⟨i₀, hi₀_lt⟩ := by
          ext i
          simp only [mem_maskSet, Finset.mem_erase, ne_eq, Fin.ext_iff]
          rw [getD_of_lt _ _ (by simp [i.isLt])]
          simp only [List.getElem_map, List.getElem_range, Bool.and_eq_true, bne_iff_ne]
          exact and_comm
        rw [hS']
        obtain ⟨hcard_lt, hdom'⟩ :=
          tanPhase1_erase_step hdom hlink0 hx0_first hi₀S hi₀_w0 hi₀_lt_pref
        refine ⟨hdom', ?_⟩
        rcases hfl_or with hfl | hcard_le
        · exfalso
          have hlast := hfl e₀ x₀ w₀ hlink0 hx0_first
          linarith [hlast.2.2 ⟨i₀, hi₀_lt⟩ hi₀S hi₀_w0]
        · exact Or.inr (by omega)
  obtain ⟨hdom_m, hfl_or_m⟩ := hinv m
  have hfl_m : FirstLast I (maskSet m (tanPhase1 inst)) := by
    rcases hfl_or_m with hfl | hcard0
    · exact hfl
    · have hS0 : maskSet m (tanPhase1 inst) = ∅ := Finset.card_eq_zero.mp (by
        have hEq : maskAt m = tanPhase1 inst := rfl
        rw [hEq] at hcard0; omega)
      intro e u w _ hf; exact absurd hf.1 (by simp [hS0])
  exact ⟨hfl_m, domDeleted_of_firstLast_domByFirst hfl_m hdom_m⟩

private lemma phase2Step_sound (inst : StrictEnc) (hv : inst.Valid) (mask : List Bool)
    (hfl : FirstLast (inst.toInstance hv) (maskSet inst.2.length mask))
    (hdom : DomDeleted (inst.toInstance hv) (maskSet inst.2.length mask)) :
    FirstLast (inst.toInstance hv) (maskSet inst.2.length (phase2Step inst mask)) ∧
    DomDeleted (inst.toInstance hv) (maskSet inst.2.length (phase2Step inst mask)) ∧
    ((∀ u : Fin inst.1, (survInc (inst.toInstance hv) (maskSet inst.2.length mask) u).card ≤ 2) ∨
      (maskSet inst.2.length (phase2Step inst mask)).card < (maskSet inst.2.length mask).card) := by
  let I := inst.toInstance hv
  let m := inst.2.length
  let S := maskSet m mask
  rw [phase2Step_eq]
  cases hfind : (List.range inst.1).find? (fun u => decide (3 ≤ (survIdxs inst mask u).length)) with
  | none =>
    simp only [Option.elim_none]
    refine ⟨hfl, hdom, Or.inl fun u => ?_⟩
    have hnone := List.find?_eq_none.mp hfind u.val (List.mem_range.mpr u.isLt)
    have hlt3 : (survIdxs inst mask u.val).length < 3 := by simpa using hnone
    rw [survIdxs_length_eq_card inst hv mask u] at hlt3
    omega
  | some u₀ =>
    simp only [Option.elim_some]
    have hu₀_lt : u₀ < inst.1 := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hu₀_deg3 : 3 ≤ (survInc I S ⟨u₀, hu₀_lt⟩).card := by
      have h3 : decide (3 ≤ (survIdxs inst mask u₀).length) = true :=
        List.find?_some (p := fun u => decide (3 ≤ (survIdxs inst mask u).length)) hfind
      rw [decide_eq_true_eq, survIdxs_length_eq_card inst hv mask ⟨u₀, hu₀_lt⟩] at h3
      exact h3
    have hrot_step : ∀ x : Fin inst.1, 2 ≤ (survInc I S x).card →
        ∃ (b : Fin m) (y : Fin inst.1) (a : Fin m) (x' : Fin inst.1),
          secondIdx inst mask x.val = some b.val ∧
          IsSecond I S x b ∧
          I.graph.IsLink b x y ∧
          y.val = edgeOther inst.2[b] x.val ∧
          lastIdx inst mask y.val = some a.val ∧
          IsLast I S y a ∧
          IsFirst I S x' a ∧
          I.graph.IsLink a x' y ∧
          rotNextV inst mask x.val = x'.val ∧
          2 ≤ (survInc I S x').card := by
      intro x hx2
      have hne_x : (survInc I S x).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨f, hf_mem, hf_max⟩ := Finset.exists_max_image (survInc I S x) (I.pref x) hne_x
      have hf_first : IsFirst I S x f :=
        ⟨(mem_survInc.mp hf_mem).1, (mem_survInc.mp hf_mem).2,
          fun g hgS hgx => hf_max g (mem_survInc.mpr ⟨hgS, hgx⟩)⟩
      have her_ne : ((survInc I S x).erase f).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hf_mem]; omega
      obtain ⟨b, hb_mem, hb_max⟩ :=
        Finset.exists_max_image ((survInc I S x).erase f) (I.pref x) her_ne
      obtain ⟨hne_bf, hb_surv⟩ := Finset.mem_erase.mp hb_mem
      have hb_sec : IsSecond I S x b :=
        ⟨(mem_survInc.mp hb_surv).1, (mem_survInc.mp hb_surv).2, ⟨f, hf_first, hne_bf.symm⟩,
          fun g hgS hgx hng =>
            hb_max g (Finset.mem_erase.mpr ⟨fun h => hng (h ▸ hf_first),
              mem_survInc.mpr ⟨hgS, hgx⟩⟩)⟩
      have hb_idx := (secondIdx_eq_some_iff inst hv mask x b).mpr hb_sec
      have hb_inc := (inst.toInstance_inc_iff hv b x).mp hb_sec.2.1
      obtain ⟨hy_lt, hb_link⟩ := edgeOther_eq_otherEnd inst hv hb_inc
      let y : Fin inst.1 := ⟨edgeOther inst.2[b] x.val, hy_lt⟩
      have hy_ne : (survInc I S y).Nonempty :=
        ⟨b, mem_survInc.mpr ⟨hb_sec.1, inc_right_of_isLink hb_link⟩⟩
      obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image (survInc I S y) (I.pref y) hy_ne
      have ha_last : IsLast I S y a :=
        ⟨(mem_survInc.mp ha_mem).1, (mem_survInc.mp ha_mem).2,
          fun g hgS hgy => ha_min g (mem_survInc.mpr ⟨hgS, hgy⟩)⟩
      have ha_idx := (lastIdx_eq_some_iff inst hv mask y a).mpr ha_last
      have ha_inc := (inst.toInstance_inc_iff hv a y).mp ha_last.2.1
      obtain ⟨hx'_lt, ha_link_yx⟩ := edgeOther_eq_otherEnd inst hv ha_inc
      let x' : Fin inst.1 := ⟨edgeOther inst.2[a] y.val, hx'_lt⟩
      have ha_link : I.graph.IsLink a x' y := ha_link_yx.symm
      have ha_first : IsFirst I S x' a := isFirst_of_isLast hfl ha_link ha_last
      have hx'_deg2 : 2 ≤ (survInc I S x').card := by
        have hpos : 1 ≤ (survInc I S x').card :=
          Finset.card_pos.mpr ⟨a, mem_survInc.mpr ⟨ha_first.1, ha_first.2.1⟩⟩
        by_contra hlt2
        have hx'1 : (survInc I S x').card = 1 := by omega
        have hy1 := card_eq_one_partner hfl ha_link ha_first.1 hx'1
        have hx1 : (survInc I S x).card = 1 := card_eq_one_partner hfl hb_link.symm hb_sec.1 hy1
        omega
      have hnext_eq : rotNextV inst mask x.val = x'.val := by
        rw [rotNextV_eq, hb_idx, Option.elim_some, getD_of_lt _ _ b.isLt]
        change (lastIdx inst mask y.val).elim x.val _ = _
        rw [ha_idx, Option.elim_some, getD_of_lt _ _ a.isLt]
        rfl
      exact ⟨b, y, a, x', hb_idx, hb_sec, hb_link, rfl, ha_idx, ha_last, ha_first, ha_link,
        hnext_eq, hx'_deg2⟩
    let seq := rotWalk inst mask u₀
    have hrev_hd : ∀ k, ((rotWalkStep inst mask)^[k] [u₀]).headD 0 =
        (rotNextV inst mask)^[k] u₀ := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change (rotNextV inst mask (((rotWalkStep inst mask)^[k] [u₀]).headD 0) ::
          (rotWalkStep inst mask)^[k] [u₀]).headD 0 = _
        rw [List.headD_cons, ih]
    have hrev_eq : ∀ k, ((rotWalkStep inst mask)^[k] [u₀]).reverse =
        (List.range (k + 1)).map fun i => (rotNextV inst mask)^[i] u₀ := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply' (rotWalkStep inst mask), rotWalkStep_eq, List.reverse_cons,
          ih, hrev_hd k, List.range_succ (n := k + 1), List.map_append, List.map_singleton,
          Function.iterate_succ_apply']
    have hseq_eq : seq = (List.range (inst.1 + 1)).map fun i => (rotNextV inst mask)^[i] u₀ :=
      hrev_eq inst.1
    have hseq_len : seq.length = inst.1 + 1 := by rw [hseq_eq]; simp
    have hseq_get : ∀ i ≤ inst.1, seq.getD i 0 = (rotNextV inst mask)^[i] u₀ := by
      intro i hi
      rw [hseq_eq, getD_of_lt _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    have hiter_deg : ∀ k : ℕ, ∃ hlt : (rotNextV inst mask)^[k] u₀ < inst.1,
        2 ≤ (survInc I S ⟨(rotNextV inst mask)^[k] u₀, hlt⟩).card := by
      intro k; induction k with
      | zero => exact ⟨hu₀_lt, by simpa using Nat.le_of_succ_le hu₀_deg3⟩
      | succ k ih =>
        obtain ⟨hlt, hdeg2⟩ := ih
        obtain ⟨_, _, _, x', _, _, _, _, _, _, _, _, hnx, hx'2⟩ :=
          hrot_step ⟨(rotNextV inst mask)^[k] u₀, hlt⟩ hdeg2
        rw [Function.iterate_succ_apply', hnx]
        exact ⟨x'.isLt, hx'2⟩
    have hrep_exists : ∃ q < seq.length,
        (List.range q).any (fun p => seq.getD p 0 == seq.getD q 0) = true := by
      let f : Fin (inst.1 + 1) → Fin inst.1 := fun k =>
        ⟨(rotNextV inst mask)^[k.val] u₀, (hiter_deg k.val).1⟩
      have hnotinj : ¬ Function.Injective f := fun hinj => by
        have := Fintype.card_le_of_injective f hinj
        simp at this
      unfold Function.Injective at hnotinj
      push Not at hnotinj
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
      have hval : (rotNextV inst mask)^[i.val] u₀ = (rotNextV inst mask)^[j.val] u₀ :=
        congrArg Fin.val hij_eq
      rcases lt_or_gt_of_ne (fun h => hij_ne (Fin.ext h)) with hlt | hgt
      · refine ⟨j.val, by omega, List.any_eq_true.mpr ⟨i.val, List.mem_range.mpr hlt, ?_⟩⟩
        rw [hseq_get i.val (by omega), hseq_get j.val (by omega)]; simp [hval]
      · refine ⟨i.val, by omega, List.any_eq_true.mpr ⟨j.val, List.mem_range.mpr hgt, ?_⟩⟩
        rw [hseq_get j.val (by omega), hseq_get i.val (by omega)]; simp [hval]
    have hcycle_spec : ∃ (p₀ q₀ : ℕ), p₀ < q₀ ∧ q₀ ≤ inst.1 ∧
        seq.getD p₀ 0 = seq.getD q₀ 0 ∧
        (∀ a b, a < b → b < q₀ → seq.getD a 0 ≠ seq.getD b 0) ∧
        extractCycle seq = (seq.drop p₀).take (q₀ - p₀) := by
      rw [extractCycle_eq]
      let predQ (q : ℕ) : Bool := (List.range q).any fun p => seq.getD p 0 == seq.getD q 0
      cases hq : (List.range seq.length).find? predQ with
      | none =>
        exfalso
        obtain ⟨q, hq_lt, hq_any⟩ := hrep_exists
        have hnone := List.find?_eq_none.mp hq q (List.mem_range.mpr hq_lt)
        exact absurd hq_any hnone
      | some q₀ =>
        have hq₀_lt : q₀ < seq.length := List.mem_range.mp (List.mem_of_find?_eq_some hq)
        have hq₀_any : predQ q₀ = true := List.find?_some (p := predQ) hq
        have hq₀_min : ∀ b < q₀, predQ b = false := by
          intro b hb
          by_contra hne
          have hb_true : predQ b = true := by cases h : predQ b <;> simp_all
          obtain ⟨_, xs, ys, hsplit, hnone_xs⟩ := List.find?_eq_some_iff_append.mp hq
          have hlen_xs_lt : xs.length < seq.length := by
            have := congrArg List.length hsplit; simp at this; omega
          have hlen_xs : xs.length = q₀ := by
            have h1 := congrArg (fun l => l.getD xs.length 0) hsplit
            have hL : (List.range seq.length).getD xs.length 0 = xs.length := by
              rw [getD_of_lt _ _ (by simp [hlen_xs_lt]), List.getElem_range]
            have hR : (xs ++ q₀ :: ys).getD xs.length 0 = q₀ := by
              rw [getD_of_lt _ _ (by simp), List.getElem_append_right (le_refl _)]
              simp
            rw [hL, hR] at h1; exact h1
          have hb_in_xs : b ∈ xs := by
            have h1 := congrArg (fun l => l.getD b 0) hsplit
            have hL : (List.range seq.length).getD b 0 = b := by
              rw [getD_of_lt _ _ (by simp; omega), List.getElem_range]
            have hR : (xs ++ q₀ :: ys).getD b 0 = xs[b]'(by omega) := by
              rw [getD_of_lt _ _ (by simp; omega), List.getElem_append_left (by omega)]
            rw [hL, hR] at h1
            rw [h1]; exact List.getElem_mem (by omega)
          exact absurd hb_true (by simpa using hnone_xs b hb_in_xs)
        let predP (p : ℕ) : Bool := seq.getD p 0 == seq.getD q₀ 0
        cases hp : (List.range q₀).find? predP with
        | none =>
          exfalso
          obtain ⟨p, hp_lt, hp_eq⟩ := List.any_eq_true.mp hq₀_any
          exact absurd hp_eq (List.find?_eq_none.mp hp p hp_lt)
        | some p₀ =>
          have hp₀_lt : p₀ < q₀ := List.mem_range.mp (List.mem_of_find?_eq_some hp)
          have hp₀_eq : seq.getD p₀ 0 = seq.getD q₀ 0 :=
            beq_iff_eq.mp (List.find?_some (p := predP) hp)
          refine ⟨p₀, q₀, hp₀_lt, by omega, hp₀_eq, fun a b hab hbq heq => ?_, ?_⟩
          · have hfalse := hq₀_min b hbq
            have htrue : predQ b = true :=
              List.any_eq_true.mpr ⟨a, List.mem_range.mpr hab, beq_iff_eq.mpr heq⟩
            simp [htrue] at hfalse
          · dsimp only [Option.elim_some]
            change ((List.range q₀).find? predP).elim [] _ = _
            rw [hp, Option.elim_some]
    obtain ⟨p₀, q₀, hpq, hq₀_le, hrep_eq, hmin_q, hcyc_eq⟩ := hcycle_spec
    let r := q₀ - p₀
    have hr_pos : 0 < r := by omega
    have : NeZero r := ⟨Nat.ne_of_gt hr_pos⟩
    let vSeq (k : ℕ) : Fin inst.1 := ⟨(rotNextV inst mask)^[k] u₀, (hiter_deg k).1⟩
    have hvSeq_deg : ∀ k, 2 ≤ (survInc I S (vSeq k)).card := fun k => (hiter_deg k).2
    have hstep_v : ∀ k, ∃ b y a,
        secondIdx inst mask (vSeq k).val = some b.val ∧ IsSecond I S (vSeq k) b ∧
        I.graph.IsLink b (vSeq k) y ∧ y.val = edgeOther inst.2[b] (vSeq k).val ∧
        lastIdx inst mask y.val = some a.val ∧ IsLast I S y a ∧
        IsFirst I S (vSeq (k + 1)) a ∧ I.graph.IsLink a (vSeq (k + 1)) y := by
      intro k
      obtain ⟨b, y, a, x', h1, h2, h3, h4, h5, h6, h7, h8, hnx, _⟩ :=
        hrot_step (vSeq k) (hvSeq_deg k)
      have hx'_eq : x' = vSeq (k + 1) := by
        apply Fin.ext
        change x'.val = (rotNextV inst mask)^[k + 1] u₀
        rw [Function.iterate_succ_apply', ← hnx]
      exact ⟨b, y, a, h1, h2, h3, h4, h5, h6, hx'_eq ▸ h7, hx'_eq ▸ h8⟩
    have hvSeq_rep : vSeq p₀ = vSeq q₀ := by
      apply Fin.ext
      have := hrep_eq
      rw [hseq_get p₀ (by omega), hseq_get q₀ hq₀_le] at this
      exact this
    have hvSeq_period : ∀ t : ZMod r,
        vSeq (p₀ + (t + 1).val) = vSeq (p₀ + t.val + 1) := by
      intro t
      have ht_lt : t.val < r := ZMod.val_lt t
      by_cases hlast : t.val + 1 = r
      · have h0 : (t + 1).val = 0 := by
          have : t + 1 = 0 := by
            rw [← ZMod.natCast_zmod_val t, ← Nat.cast_one, ← Nat.cast_add, hlast,
              ZMod.natCast_self]
          simp [this]
        rw [h0, add_zero]
        have hq_eq : p₀ + t.val + 1 = q₀ := by omega
        rw [hq_eq]; exact hvSeq_rep
      · have hsucc : (t + 1).val = t.val + 1 := by
          have heq : t + 1 = ((t.val + 1 : ℕ) : ZMod r) := by
            rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
          rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [hsucc, add_assoc]
    let xV : ZMod r → Fin inst.1 := fun t => vSeq (p₀ + t.val)
    let bE : ZMod r → Fin m := fun t => (hstep_v (p₀ + t.val)).choose
    let ySucc : ZMod r → Fin inst.1 := fun t => (hstep_v (p₀ + t.val)).choose_spec.choose
    let aSucc : ZMod r → Fin m := fun t => (hstep_v (p₀ + t.val)).choose_spec.choose_spec.choose
    let yV : ZMod r → Fin inst.1 := fun t => ySucc (t - 1)
    let aE : ZMod r → Fin m := fun t => aSucc (t - 1)
    have hspec_v : ∀ t : ZMod r,
        secondIdx inst mask (xV t).val = some (bE t).val ∧ IsSecond I S (xV t) (bE t) ∧
        I.graph.IsLink (bE t) (xV t) (ySucc t) ∧
        (ySucc t).val = edgeOther inst.2[bE t] (xV t).val ∧
        lastIdx inst mask (ySucc t).val = some (aSucc t).val ∧
        IsLast I S (ySucc t) (aSucc t) ∧
        IsFirst I S (xV (t + 1)) (aSucc t) ∧
        I.graph.IsLink (aSucc t) (xV (t + 1)) (ySucc t) := fun t => by
      have hs := (hstep_v (p₀ + t.val)).choose_spec.choose_spec.choose_spec
      have hp := hvSeq_period t
      refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, ?_, ?_⟩
      · change IsFirst I S (vSeq (p₀ + (t + 1).val)) (aSucc t)
        rw [hp]; exact hs.2.2.2.2.2.2.1
      · change I.graph.IsLink (aSucc t) (vSeq (p₀ + (t + 1).val)) (ySucc t)
        rw [hp]; exact hs.2.2.2.2.2.2.2
    have hx_inj : Function.Injective xV := by
      intro s t hst
      have hs_lt : p₀ + s.val < q₀ := by have := ZMod.val_lt s; omega
      have ht_lt : p₀ + t.val < q₀ := by have := ZMod.val_lt t; omega
      have hseq_eq' : seq.getD (p₀ + s.val) 0 = seq.getD (p₀ + t.val) 0 := by
        rw [hseq_get _ (by omega), hseq_get _ (by omega)]; exact congrArg Fin.val hst
      have hval : s.val = t.val := by
        rcases lt_trichotomy s.val t.val with h | h | h
        · exact absurd hseq_eq' (hmin_q _ _ (by omega) ht_lt)
        · exact h
        · exact absurd hseq_eq'.symm (hmin_q _ _ (by omega) hs_lt)
      exact ZMod.val_injective r hval
    have ha_link : ∀ t, I.graph.IsLink (aE t) (xV t) (yV t) := fun t => by
      have hs := (hspec_v (t - 1)).2.2.2.2.2.2.2; simpa [aE, yV] using hs
    have ha_first : ∀ t, IsFirst I S (xV t) (aE t) := fun t => by
      have hs := (hspec_v (t - 1)).2.2.2.2.2.2.1; simpa [aE] using hs
    have ha_last : ∀ t, IsLast I S (yV t) (aE t) := fun t =>
      (hspec_v (t - 1)).2.2.2.2.2.1
    have hy_inj : Function.Injective yV := by
      intro s t hst
      have ha_eq : aE s = aE t := isLast_unique (ha_last s) (hst ▸ ha_last t)
      have hl1 := ha_link s
      have hl2 := hst ▸ (ha_eq ▸ ha_link t)
      rcases Sym2.eq_iff.mp (hl1.ends_eq.symm.trans hl2.ends_eq) with ⟨hx, _⟩ | ⟨hxy, _⟩
      · exact hx_inj hx
      · exact absurd hxy (I.loopless.ne_of_isLink hl1)
    have hb_link : ∀ t, I.graph.IsLink (bE t) (xV t) (yV (t + 1)) := fun t => by
      have hs := (hspec_v t).2.2.1; simpa [yV] using hs
    let ρ : TanRotation I S :=
      ⟨r, hr_pos, xV, yV, aE, bE, hx_inj, hy_inj, ha_link, hb_link, ha_first, ha_last,
       fun t => (hspec_v t).2.1⟩
    have hnonsing : ∀ s t, ρ.a s ≠ ρ.b t := by
      intro s t hsing
      obtain ⟨hsurv_all, hy_all, hclosed⟩ := singular_rotation_closed ρ hsing
      have hback : ∀ k ≤ p₀, ∃ i : ZMod r, vSeq (p₀ - k) = ρ.x i := by
        intro k; induction k with
        | zero => intro _; exact ⟨0, by simp [ρ, xV]⟩
        | succ k ih =>
          intro hle
          obtain ⟨i, hi⟩ := ih (by omega)
          have hsucc_k : p₀ - (k + 1) + 1 = p₀ - k := by omega
          obtain ⟨b, y, a, _, hb_sec, hb_l, _, _, _, ha_f, ha_link'⟩ := hstep_v (p₀ - (k + 1))
          rw [hsucc_k, hi] at ha_f ha_link'
          have ha_eq : a = ρ.a i := isFirst_unique ha_f (ρ.a_first i)
          rw [ha_eq] at ha_link'
          have hy_eq : y = ρ.y i := by
            rcases Sym2.eq_iff.mp (ha_link'.ends_eq.symm.trans (ρ.a_link i).ends_eq) with
              ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · exact absurd h.symm (I.loopless.ne_of_isLink ha_link')
          obtain ⟨j, hj⟩ := hy_all i
          rw [hy_eq, hj] at hb_l
          exact hclosed j b hb_sec.1 (vSeq (p₀ - (k + 1))) hb_l.symm
      obtain ⟨i₀, hi₀⟩ := hback p₀ (le_refl p₀)
      have hu0_eq : (⟨u₀, hu₀_lt⟩ : Fin inst.1) = ρ.x i₀ := by simpa [vSeq] using hi₀
      have hle2 : (survInc I S ⟨u₀, hu₀_lt⟩).card ≤ 2 := by
        rw [hu0_eq, hsurv_all i₀]; exact Finset.card_le_two
      omega
    have hcyc_mem : ∀ x : ℕ, x ∈ extractCycle seq ↔ ∃ t : ZMod r, x = (xV t).val := by
      intro x
      rw [hcyc_eq]
      constructor
      · intro hx
        obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hx
        have hk_r : k < r := by
          have := List.length_take_le (q₀ - p₀) (seq.drop p₀); omega
        refine ⟨(k : ZMod r), ?_⟩
        have hval_k : ((k : ZMod r)).val = k := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_r]
        have hget : ((seq.drop p₀).take (q₀ - p₀))[k]'hk_lt = seq[p₀ + k]'(by omega) := by
          simp
        rw [hget] at hk_eq
        have hgetD : seq.getD (p₀ + k) 0 = seq[p₀ + k]'(by omega) :=
          getD_of_lt _ _ (by omega)
        rw [← hk_eq, ← hgetD, hseq_get (p₀ + k) (by omega)]
        simp [xV, vSeq, hval_k]
      · rintro ⟨t, rfl⟩
        have ht_lt : t.val < r := ZMod.val_lt t
        have hlen_c : ((seq.drop p₀).take (q₀ - p₀)).length = r := by
          rw [List.length_take, List.length_drop, hseq_len]; omega
        refine List.mem_iff_getElem.mpr ⟨t.val, by omega, ?_⟩
        simp only [List.getElem_take, List.getElem_drop]
        have hgetD : seq.getD (p₀ + t.val) 0 = seq[p₀ + t.val]'(by omega) :=
          getD_of_lt _ _ (by omega)
        rw [← hgetD, hseq_get (p₀ + t.val) (by omega)]
    have hmask_eq : maskSet m (elimCycle inst mask (extractCycle seq)) =
        S \ tanRotationElimSet ρ := by
      ext i
      rw [mem_maskSet, Finset.mem_sdiff, mem_tanRotationElimSet, elimCycle_eq]
      have hilt : i.val < inst.2.length := i.isLt
      rw [getD_of_lt _ _ (by simp [hilt])]
      simp only [List.getElem_map, List.getElem_range, Bool.and_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, List.any_eq_true, not_and]
      have hpred_iff :
          (∃ x ∈ extractCycle seq,
            (secondIdx inst mask x).elim false (fun b =>
              let eb := inst.2.getD b defaultEncEdge
              let y := edgeOther eb x
              let ei := inst.2.getD i.val defaultEncEdge
              edgeInc ei y && decide (edgePref ei y < edgePref eb y)) = true) ↔
          (∃ t : ZMod ρ.r, I.graph.Inc i (ρ.y t) ∧
            I.pref (ρ.y t) i < I.pref (ρ.y t) (ρ.b (t - 1))) := by
        constructor
        · rintro ⟨x, hx, hcond⟩
          obtain ⟨s, rfl⟩ := (hcyc_mem x).mp hx
          have hs := hspec_v s
          rw [hs.1, Option.elim_some, getD_of_lt _ _ (bE s).isLt,
            getD_of_lt _ _ i.isLt] at hcond
          change (edgeInc inst.2[i] (edgeOther inst.2[bE s] (xV s).val) &&
            decide (edgePref inst.2[i] (edgeOther inst.2[bE s] (xV s).val) <
              edgePref inst.2[bE s] (edgeOther inst.2[bE s] (xV s).val))) = true at hcond
          rw [← hs.2.2.2.1] at hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          refine ⟨s + 1, ?_, ?_⟩
          · have hy_eq : ρ.y (s + 1) = ySucc s := by simp [ρ, yV]
            rw [hy_eq]
            exact (inst.toInstance_inc_iff hv i (ySucc s)).mpr hcond.1
          · have hy_eq : ρ.y (s + 1) = ySucc s := by simp [ρ, yV]
            have hb_eq : ρ.b (s + 1 - 1) = bE s := by simp [ρ]
            rw [hy_eq, hb_eq]
            have hb_incY : edgeInc inst.2[bE s] (ySucc s).val = true :=
              (inst.toInstance_inc_iff hv (bE s) (ySucc s)).mp (inc_right_of_isLink hs.2.2.1)
            rw [inst.toInstance_pref_of_inc hv hcond.1, inst.toInstance_pref_of_inc hv hb_incY]
            exact_mod_cast hcond.2
        · rintro ⟨t, hi_inc, hlt⟩
          let s := t - 1
          have hs := hspec_v s
          have hy_eq : ρ.y t = ySucc s := rfl
          have hb_eq : ρ.b (t - 1) = bE s := rfl
          rw [hy_eq] at hi_inc hlt
          rw [hb_eq] at hlt
          have hi_inc' := (inst.toInstance_inc_iff hv i (ySucc s)).mp hi_inc
          have hb_incY : edgeInc inst.2[bE s] (ySucc s).val = true :=
            (inst.toInstance_inc_iff hv (bE s) (ySucc s)).mp (inc_right_of_isLink hs.2.2.1)
          rw [inst.toInstance_pref_of_inc hv hi_inc', inst.toInstance_pref_of_inc hv hb_incY] at hlt
          have hltZ : edgePref inst.2[i] (ySucc s).val < edgePref inst.2[bE s] (ySucc s).val := by
            exact_mod_cast hlt
          refine ⟨(xV s).val, (hcyc_mem _).mpr ⟨s, rfl⟩, ?_⟩
          rw [hs.1, Option.elim_some, getD_of_lt _ _ (bE s).isLt, getD_of_lt _ _ i.isLt]
          change (edgeInc inst.2[i] (edgeOther inst.2[bE s] (xV s).val) &&
            decide (edgePref inst.2[i] (edgeOther inst.2[bE s] (xV s).val) <
              edgePref inst.2[bE s] (edgeOther inst.2[bE s] (xV s).val))) = true
          rw [← hs.2.2.2.1]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hi_inc', hltZ⟩
      constructor
      · rintro ⟨hm, hnot⟩
        exact ⟨mem_maskSet.mpr hm, fun _ hd => hnot (hpred_iff.mpr hd)⟩
      · rintro ⟨hm, hnot⟩
        exact ⟨mem_maskSet.mp hm, fun hex => hnot hm (hpred_iff.mp hex)⟩
    rw [hmask_eq]
    obtain ⟨hcard_lt, hfl', hdom'⟩ := eliminate_nonsingular_rotation_sdiff hfl hdom ρ hnonsing
    exact ⟨hfl', hdom', Or.inr hcard_lt⟩

private lemma tanPhase2_sound (inst : StrictEnc) (hv : inst.Valid) :
    let S := maskSet inst.2.length (tanPhase2 inst (tanPhase1 inst))
    FirstLast (inst.toInstance hv) S ∧
    DomDeleted (inst.toInstance hv) S ∧
    ∀ u : Fin inst.1, (survInc (inst.toInstance hv) S u).card ≤ 2 := by
  let I := inst.toInstance hv
  let m := inst.2.length
  obtain ⟨hfl0, hdom0⟩ := tanPhase1_sound inst hv
  let maskAt (k : ℕ) : List Bool := (phase2Step inst)^[k] (tanPhase1 inst)
  have hinv : ∀ k : ℕ,
      FirstLast I (maskSet m (maskAt k)) ∧
      DomDeleted I (maskSet m (maskAt k)) ∧
      ((∀ u : Fin inst.1, (survInc I (maskSet m (maskAt k)) u).card ≤ 2) ∨
        (maskSet m (maskAt k)).card + k ≤ m) := by
    intro k
    induction k with
    | zero =>
      exact ⟨hfl0, hdom0, Or.inr (by
        have hle : (maskSet m (maskAt 0)).card ≤ (Finset.univ : Finset (Fin m)).card :=
          Finset.card_le_univ _
        simpa using hle)⟩
    | succ k ih =>
      obtain ⟨hfl, hdom, hdeg_or⟩ := ih
      have hstep_eq : maskAt (k + 1) = phase2Step inst (maskAt k) :=
        Function.iterate_succ_apply' (phase2Step inst) k _
      rw [hstep_eq]
      obtain ⟨hfl', hdom', hstep_or⟩ := phase2Step_sound inst hv (maskAt k) hfl hdom
      refine ⟨hfl', hdom', ?_⟩
      rcases hstep_or with hdeg | hlt
      · have hfix : phase2Step inst (maskAt k) = maskAt k := by
          rw [phase2Step_eq]
          have hnone : (List.range inst.1).find?
              (fun u => decide (3 ≤ (survIdxs inst (maskAt k) u).length)) = none := by
            refine List.find?_eq_none.mpr fun u hu => ?_
            have hu_lt : u < inst.1 := List.mem_range.mp hu
            have hle2 := hdeg ⟨u, hu_lt⟩
            rw [← survIdxs_length_eq_card inst hv (maskAt k) ⟨u, hu_lt⟩] at hle2
            change (survIdxs inst (maskAt k) u).length ≤ 2 at hle2
            simp; omega
          simp [hnone]
        rw [hfix]; exact Or.inl hdeg
      · rcases hdeg_or with hdeg | hcard_le
        · have hfix : phase2Step inst (maskAt k) = maskAt k := by
            rw [phase2Step_eq]
            have hnone : (List.range inst.1).find?
                (fun u => decide (3 ≤ (survIdxs inst (maskAt k) u).length)) = none := by
              refine List.find?_eq_none.mpr fun u hu => ?_
              have hu_lt : u < inst.1 := List.mem_range.mp hu
              have hle2 := hdeg ⟨u, hu_lt⟩
              rw [← survIdxs_length_eq_card inst hv (maskAt k) ⟨u, hu_lt⟩] at hle2
              change (survIdxs inst (maskAt k) u).length ≤ 2 at hle2
              simp; omega
            simp [hnone]
          rw [hfix] at hlt; omega
        · have hlt' : (maskSet m (phase2Step inst (maskAt k))).card <
              (maskSet m (maskAt k)).card := hlt
          exact Or.inr (by omega)
  obtain ⟨hfl_m, hdom_m, hdeg_or_m⟩ := hinv m
  refine ⟨hfl_m, hdom_m, ?_⟩
  rcases hdeg_or_m with hdeg | hcard0
  · exact hdeg
  · have hS0 : maskSet m (maskAt m) = ∅ := Finset.card_eq_zero.mp (by omega)
    intro u
    have hE : survInc I (maskSet m (maskAt m)) u = ∅ := by ext e; simp [mem_survInc, hS0]
    change (survInc I (maskSet m (maskAt m)) u).card ≤ 2
    simp [hE]

/-- **Semantic soundness of `tanList`**: for every valid encoded strict roommates instance `inst`,
decoding `tanList inst` produces a weakly stable half-matching of `inst.toInstance hv`. -/
theorem tanList_sound (inst : StrictEnc) (hv : inst.Valid) :
    IsHalfMatching (inst.toInstance hv).graph (decodeHalfMatching inst.2.length (tanList inst)) ∧
    (inst.toInstance hv).toRoommatesInstance.IsWeaklyStable
      (decodeHalfMatching inst.2.length (tanList inst)) := by
  let I := inst.toInstance hv
  let m := inst.2.length
  let finalMask := tanPhase2 inst (tanPhase1 inst)
  let S := maskSet m finalMask
  obtain ⟨hfl, hdom, hdeg⟩ := tanPhase2_sound inst hv
  have hval : ∀ i : Fin m,
      decodeHalfMatching m (tanList inst) i =
        if !finalMask.getD i.val false then 0
        else if (survInc I S ⟨(inst.2[i]).1.1, (hv.endpoints_lt i).1⟩).card = 1 then 1
        else 1 / 2 := by
    intro i
    rw [decodeHalfMatching_eq, tanList_eq, extractHalfMatching_eq]
    have hilt : i.val < inst.2.length := i.isLt
    rw [getD_of_lt _ _ (by simp [hilt])]
    simp only [List.getElem_map, List.getElem_range, getD_of_lt _ _ hilt]
    have hcard := survIdxs_length_eq_card inst hv finalMask
      ⟨(inst.2[i]).1.1, (hv.endpoints_lt i).1⟩
    change (survIdxs inst finalMask (inst.2[i.val]'hilt).1.1).length =
      (survInc I S ⟨(inst.2[i]).1.1, (hv.endpoints_lt i).1⟩).card at hcard
    change (((if (!finalMask.getD i.val false) = true then 0
        else if ((survIdxs inst finalMask (inst.2[i.val]'hilt).1.1).length == 1) = true then 2
        else 1 : ℕ) : ℝ)) / 2 = _
    rw [hcard]
    simp only [beq_iff_eq, Bool.not_eq_true']
    split_ifs <;> norm_num
  refine tanExtract_isHalfMatching_and_weaklyStable hfl hdom hdeg ?_ ?_ ?_
  · intro i hi
    rw [hval i]
    have hmF : finalMask.getD i.val false = false := Bool.eq_false_iff.mpr (by
      intro h; exact hi (mem_maskSet.mpr h))
    simp only [hmF, Bool.not_false, ↓reduceIte]
  · intro i u hiS hiu hcard1
    rw [hval i]
    have hmT : finalMask.getD i.val false = true := mem_maskSet.mp hiS
    have hlink := inst.toInstance_isLink hv i
    have hmem : u ∈ I.graph.ends i := (Multigraph.inc_iff _).mp hiu
    rw [hlink.ends_eq, Sym2.mem_iff] at hmem
    have hL1 : (survInc I S ⟨(inst.2[i]).1.1, (hv.endpoints_lt i).1⟩).card = 1 := by
      rcases hmem with rfl | rfl
      · exact hcard1
      · exact card_eq_one_partner hfl hlink.symm hiS hcard1
    simp only [hmT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hL1]
  · intro i u hiS hiu hcard2
    rw [hval i]
    have hmT : finalMask.getD i.val false = true := mem_maskSet.mp hiS
    have hlink := inst.toInstance_isLink hv i
    have hmem : u ∈ I.graph.ends i := (Multigraph.inc_iff _).mp hiu
    rw [hlink.ends_eq, Sym2.mem_iff] at hmem
    have hLne1 : (survInc I S ⟨(inst.2[i]).1.1, (hv.endpoints_lt i).1⟩).card ≠ 1 := by
      rcases hmem with rfl | rfl
      · change (survInc I S _).card = 2 at hcard2; omega
      · intro hL1
        have hR1 : (survInc I S ⟨(inst.2[i]).1.2, (hv.endpoints_lt i).2⟩).card = 1 :=
          card_eq_one_partner hfl hlink hiS hL1
        change (survInc I S _).card = 2 at hcard2; omega
    simp only [hmT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLne1]

end Soundness

end Papers.arxiv_2409_16173
