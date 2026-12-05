module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Xin Huang, Erel Segal-Halevi,
   "Improved Maximin Share Approximations for Chores by Bin Packing", arXiv:2411.04391,
   https://arxiv.org/abs/2411.04391. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04391.Algorithms

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bin Packing `11/9` Bound: Base Infrastructure (`arXiv:2411.04391`, §3)

This module provides the foundational machinery for our unconditional proof under standard Lean
axioms of the `11/9` First Fit Decreasing bin-packing bound of Dósa, Li, Han, and Tuza (2013)
needed in Section 3 (`main.tex:279, 297`): if `0 < d`, `11 * d ≤ 9 * n`, and `mms d hd v ≤ 1`,
then `FFD(M, v, 1)` packs all chores into `n` bins.

## Main definitions

* `Papers.arxiv_2411_04391.MinBinPackingCE`: a `(d, m)`-minimal counterexample to
  `11 * d ≤ 9 * n → mms d hd v ≤ 1 → (ffdAlloc n _ _).IsComplete`, truncated at the smallest
  chore `x` opening the `(n + 1)`-th bin.

## Main results

* `Papers.arxiv_2411_04391.exists_minBinPackingCE`: existence of a minimal counterexample from
  any failing instance.
* `Papers.arxiv_2411_04391.MinBinPackingCE.swap_dominance`: no 2-item FFD bin `{a, y}` can
  dominate the non-`a` items of the OPT bin containing `a`.
* `Papers.arxiv_2411_04391.MinBinPackingCE.two_elevenths_lt_vx` and
  `Papers.arxiv_2411_04391.MinBinPackingCE.vx_le_quarter`: elimination of `v x ≤ 2/11` and
  `1/4 < v x` (`1/2 < v x`, `1/3 < v x ≤ 1/2`, and `1/4 < v x ≤ 1/3` via `6 * n ≤ 7 * d + 1`).
-/

public section

namespace Papers.arxiv_2411_04391

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Helper lemmas for item-by-item and bin-by-bin FFD on subinstances -/

private theorem ffdInsert_length_ge {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) (c : Fin m) :
    ∀ bs : List (Finset (Fin m)), bs.length ≤ (ffdInsert v τ c bs).length
  | [] => by simp [ffdInsert_nil]
  | b :: bs => by
      rw [ffdInsert_cons]
      split_ifs
      · simp
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (ffdInsert_length_ge v τ c bs)

private theorem foldl_ffdInsert_length_ge {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) :
    ∀ (l : List (Fin m)) (bs : List (Finset (Fin m))),
      bs.length ≤ (l.foldl (fun bins c ↦ ffdInsert v τ c bins) bs).length
  | [], bs => le_rfl
  | a :: cs, bs => by
      simp only [List.foldl_cons]
      exact (ffdInsert_length_ge v τ a bs).trans (foldl_ffdInsert_length_ge v τ cs _)

private theorem ffdInsert_length_le_succ {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) (c : Fin m) :
    ∀ bs : List (Finset (Fin m)), (ffdInsert v τ c bs).length ≤ bs.length + 1
  | [] => by simp [ffdInsert_nil]
  | b :: bs => by
      rw [ffdInsert_cons]
      split_ifs
      · simp
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (ffdInsert_length_le_succ v τ c bs)

private theorem ffdInsert_append_singleton_of_length_gt {m : ℕ} (v : Fin m → ℝ) (τ : ℝ)
    (c : Fin m) :
    ∀ bs : List (Finset (Fin m)),
      bs.length < (ffdInsert v τ c bs).length →
      ffdInsert v τ c bs = bs ++ [{c}] ∧ ∀ b ∈ bs, τ < bundleCost v b + v c
  | [], _ => ⟨by simp [ffdInsert_nil], by simp⟩
  | b :: bs, hlt => by
      rw [ffdInsert_cons] at hlt ⊢
      split_ifs at hlt ⊢ with hfit
      · simp at hlt
      · simp only [List.length_cons] at hlt
        obtain ⟨heq, hall⟩ :=
          ffdInsert_append_singleton_of_length_gt v τ c bs (Nat.lt_of_succ_lt_succ hlt)
        refine ⟨by rw [heq]; rfl, fun b' hb' ↦ ?_⟩
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact lt_of_not_ge hfit
        · exact hall b' hb'

private theorem ffdScanList_filter_accepted {m : ℕ} (v : Fin m → ℝ) (τ : ℝ)
    (p : Fin m → Bool) :
    ∀ (l : List (Fin m)) (acc : Finset (Fin m)),
      (∀ c ∈ l, c ∈ ffdScanList v τ l acc → p c = true) →
      ffdScanList v τ (l.filter p) acc = ffdScanList v τ l acc
  | [], acc, _ => rfl
  | a :: cs, acc, hacc => by
      have hmono : ∀ (l' : List (Fin m)) (s : Finset (Fin m)),
          s ⊆ ffdScanList v τ l' s := by
        intro l'
        induction l' with
        | nil => intro s; rw [ffdScanList_nil]
        | cons x xs ihx =>
            intro s
            rw [ffdScanList_cons]
            split_ifs
            · exact (Finset.subset_insert x s).trans (ihx _)
            · exact ihx _
      rw [ffdScanList_cons]
      split_ifs with hfit
      · have hpa : p a = true := by
          apply hacc a List.mem_cons_self
          simp only [ffdScanList_cons, hfit, ↓reduceIte]
          exact hmono cs (insert a acc) (Finset.mem_insert_self a acc)
        simp only [List.filter_cons, hpa, ↓reduceIte, ffdScanList_cons, hfit]
        exact ffdScanList_filter_accepted v τ p cs (insert a acc) fun c hc hmem ↦
          hacc c (List.mem_cons_of_mem a hc)
            (by simp only [ffdScanList_cons, hfit, ↓reduceIte]; exact hmem)
      · rw [List.filter_cons]
        cases hpa : p a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ffdScanList_filter_accepted v τ p cs acc fun c hc hmem ↦
            hacc c (List.mem_cons_of_mem a hc)
              (by simp only [ffdScanList_cons, hfit, ↓reduceIte]; exact hmem)
        · simp only [↓reduceIte, ffdScanList_cons, hfit]
          exact ffdScanList_filter_accepted v τ p cs acc fun c hc hmem ↦
            hacc c (List.mem_cons_of_mem a hc)
              (by simp only [ffdScanList_cons, hfit, ↓reduceIte]; exact hmem)

private theorem bundleCost_map_emb {m m' : ℕ} (v : Fin m → ℝ) (e : Fin m' ↪ Fin m)
    (S : Finset (Fin m')) :
    bundleCost (v ∘ e) S = bundleCost v (S.map e) := by
  simp [bundleCost_eq_sum, Finset.sum_map]

private theorem ffdInsert_map_emb {m m' : ℕ} (v : Fin m → ℝ) (τ : ℝ) (e : Fin m' ↪ Fin m)
    (c : Fin m') :
    ∀ bs : List (Finset (Fin m')),
      (ffdInsert (v ∘ e) τ c bs).map (Finset.map e) =
        ffdInsert v τ (e c) (bs.map (Finset.map e))
  | [] => by simp [ffdInsert_nil]
  | b :: bs => by
      simp only [ffdInsert_cons, List.map_cons, bundleCost_map_emb, Function.comp_apply]
      split_ifs
      · simp [Finset.map_insert]
      · simp [ffdInsert_map_emb v τ e c bs]

private theorem foldl_ffdInsert_map_emb {m m' : ℕ} (v : Fin m → ℝ) (τ : ℝ)
    (e : Fin m' ↪ Fin m) :
    ∀ (l : List (Fin m')) (bs : List (Finset (Fin m'))),
      (l.foldl (fun bins c ↦ ffdInsert (v ∘ e) τ c bins) bs).map (Finset.map e) =
        (l.map e).foldl (fun bins c ↦ ffdInsert v τ c bins) (bs.map (Finset.map e))
  | [], bs => rfl
  | a :: cs, bs => by
      simp only [List.foldl_cons, List.map_cons]
      rw [foldl_ffdInsert_map_emb v τ e cs, ffdInsert_map_emb]

private theorem ffdScanList_map_emb {m m' : ℕ} (v : Fin m → ℝ) (τ : ℝ) (e : Fin m' ↪ Fin m) :
    ∀ (l : List (Fin m')) (acc : Finset (Fin m')),
      (ffdScanList (v ∘ e) τ l acc).map e =
        ffdScanList v τ (l.map e) (acc.map e)
  | [], acc => by simp [ffdScanList_nil]
  | a :: cs, acc => by
      simp only [ffdScanList_cons, List.map_cons, bundleCost_map_emb, Function.comp_apply]
      split_ifs
      · rw [← Finset.map_insert]
        exact ffdScanList_map_emb v τ e cs (insert a acc)
      · exact ffdScanList_map_emb v τ e cs acc

private theorem orderEmbOfFin_sortedBundle {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m)) :
    let e : Fin S.card ↪ Fin m := (S.orderEmbOfFin rfl).toEmbedding
    (sortedBundle (v ∘ e) Finset.univ).map e = sortedBundle v S := by
  classical
  intro e
  have hnd_lhs : ((sortedBundle (v ∘ e) Finset.univ).map e).Nodup :=
    (nodup_sortedBundle (v ∘ e) Finset.univ).map e.injective
  have hpw_lhs : ((sortedBundle (v ∘ e) Finset.univ).map e).Pairwise (choreOrd v) := by
    rw [List.pairwise_map]
    refine (pairwise_sortedBundle (v ∘ e) Finset.univ).imp fun {a b} hab ↦ ?_
    rw [choreOrd_iff] at hab ⊢
    rcases hab with hlt | ⟨heq, hle⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, (S.orderEmbOfFin rfl).monotone hle⟩
  have hperm : ((sortedBundle (v ∘ e) Finset.univ).map e).Perm (sortedBundle v S) := by
    refine (List.perm_ext_iff_of_nodup hnd_lhs (nodup_sortedBundle v S)).mpr fun c ↦ ?_
    rw [List.mem_map, mem_sortedBundle]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem S rfl i
    · intro hc
      have hrange : c ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hc
      obtain ⟨i, hi⟩ := hrange
      exact ⟨i, (mem_sortedBundle _ _ _).mpr (Finset.mem_univ i), hi⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ ↦ choreOrd_antisymm v) hpw_lhs (pairwise_sortedBundle v S)

private theorem ffdBundle_map_emb {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) (S : Finset (Fin m))
    (T : Finset (Fin S.card)) :
    let e : Fin S.card ↪ Fin m := (S.orderEmbOfFin rfl).toEmbedding
    (ffdBundle (v ∘ e) τ T).map e = ffdBundle v τ (T.map e) := by
  intro e
  rw [ffdBundle_eq_ffdScanList, ffdBundle_eq_ffdScanList, ffdScanList_map_emb, Finset.map_empty]
  congr 1
  have hnd_l : ((sortedBundle (v ∘ e) T).map e).Nodup :=
    (nodup_sortedBundle (v ∘ e) T).map e.injective
  have hpw_l : ((sortedBundle (v ∘ e) T).map e).Pairwise (choreOrd v) := by
    rw [List.pairwise_map]
    refine (pairwise_sortedBundle (v ∘ e) T).imp fun {a b} hab ↦ ?_
    rw [choreOrd_iff] at hab ⊢
    rcases hab with hlt | ⟨heq, hle⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, (S.orderEmbOfFin rfl).monotone hle⟩
  have hperm : ((sortedBundle (v ∘ e) T).map e).Perm (sortedBundle v (T.map e)) :=
    (List.perm_ext_iff_of_nodup hnd_l (nodup_sortedBundle v _)).mpr fun c ↦ by
      simp [List.mem_map, mem_sortedBundle, Finset.mem_map]
  exact hperm.eq_of_pairwise (fun _ _ _ _ ↦ choreOrd_antisymm v) hpw_l (pairwise_sortedBundle v _)

private theorem sortedBundle_filter {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m))
    (p : Fin m → Bool) :
    sortedBundle v (S.filter fun c ↦ p c = true) = (sortedBundle v S).filter p := by
  have hnd_r : ((sortedBundle v S).filter p).Nodup := (nodup_sortedBundle v S).filter p
  have hpw_r : ((sortedBundle v S).filter p).Pairwise (choreOrd v) :=
    (pairwise_sortedBundle v S).filter p
  have hperm : (sortedBundle v (S.filter fun c ↦ p c = true)).Perm ((sortedBundle v S).filter p) :=
    (List.perm_ext_iff_of_nodup (nodup_sortedBundle v _) hnd_r).mpr fun c ↦ by
      simp [mem_sortedBundle, List.mem_filter, Finset.mem_filter]
  exact hperm.eq_of_pairwise (fun _ _ _ _ ↦ choreOrd_antisymm v) (pairwise_sortedBundle v _) hpw_r

private theorem ffdBundle_sdiff_disjoint {m : ℕ} {v : Fin m → ℝ} (τ : ℝ)
    {rem D : Finset (Fin m)} (hdisj : Disjoint (ffdBundle v τ rem) D) :
    ffdBundle v τ (rem \ D) = ffdBundle v τ rem := by
  classical
  have hfilt : rem \ D = rem.filter (fun c ↦ decide (c ∉ D) = true) := by
    ext c; simp [Finset.mem_sdiff, Finset.mem_filter]
  rw [hfilt, ffdBundle_eq_ffdScanList, sortedBundle_filter, ffdBundle_eq_ffdScanList]
  refine ffdScanList_filter_accepted v τ (fun c ↦ decide (c ∉ D)) (sortedBundle v rem) ∅ ?_
  intro c _ hc
  simp only [decide_eq_true_eq]
  rw [← ffdBundle_eq_ffdScanList] at hc
  exact Finset.disjoint_left.mp hdisj hc

private theorem restrict_mms_le {d m : ℕ} (hd : 0 < d) {v : Fin m → ℝ}
    (hv : ∀ c, 0 ≤ v c) (S : Finset (Fin m)) {μ : ℝ} (hOPT : mms d hd v ≤ μ) :
    let e : Fin S.card ↪ Fin m := (S.orderEmbOfFin rfl).toEmbedding
    mms d hd (v ∘ e) ≤ μ := by
  classical
  intro e
  obtain ⟨O, hO_comp, hO_cost⟩ := (mms_le_iff hd v μ).mp hOPT
  let O' : BundleAllocation d S.card :=
    { bundle := fun k ↦ Finset.univ.filter fun i ↦ e i ∈ O.bundle k
      pairwiseDisjoint := fun i j hij ↦ by
        refine Finset.disjoint_left.mpr fun a ha1 ha2 ↦ ?_
        exact Finset.disjoint_left.mp (O.pairwiseDisjoint hij)
          (Finset.mem_filter.mp ha1).2 (Finset.mem_filter.mp ha2).2 }
  rw [mms_le_iff]
  refine ⟨O', ?_, ?_⟩
  · intro i
    obtain ⟨k, hk⟩ := hO_comp (e i)
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hk⟩⟩
  · intro k
    have hsub : (O'.bundle k).map e ⊆ O.bundle k := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hc
      exact (Finset.mem_filter.mp hi).2
    rw [bundleCost_map_emb]
    exact (bundleCost_mono hv hsub).trans (hO_cost k)

private theorem restrict_mms_drop_bin {d m : ℕ} (hd : 2 ≤ d) {v : Fin m → ℝ}
    (hv : ∀ c, 0 ≤ v c) (O : BundleAllocation d m) (hO_comp : O.IsComplete)
    (hO_cost : ∀ k : Fin d, bundleCost v (O.bundle k) ≤ 1)
    (p : Fin d) (S : Finset (Fin m)) (hdisj : Disjoint S (O.bundle p)) :
    let e : Fin S.card ↪ Fin m := (S.orderEmbOfFin rfl).toEmbedding
    mms (d - 1) (by omega) (v ∘ e) ≤ 1 := by
  classical
  cases d with
  | zero => omega
  | succ d' =>
    intro e
    simp only [Nat.add_sub_cancel]
    let idx : Fin d' ↪ Fin (d' + 1) := p.succAboveOrderEmb.toEmbedding
    let O' : BundleAllocation d' S.card :=
      { bundle := fun k ↦ Finset.univ.filter fun i ↦ e i ∈ O.bundle (idx k)
        pairwiseDisjoint := fun a b hab ↦ by
          refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
          exact Finset.disjoint_left.mp (O.pairwiseDisjoint (idx.injective.ne hab))
            (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2 }
    rw [mms_le_iff]
    refine ⟨O', ?_, ?_⟩
    · intro i
      obtain ⟨q, hq⟩ := hO_comp (e i)
      have hqp : q ≠ p := by
        intro heq
        subst heq
        exact Finset.disjoint_left.mp hdisj (Finset.orderEmbOfFin_mem S rfl i) hq
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hqp
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hq⟩⟩
    · intro k
      have hsub : (O'.bundle k).map e ⊆ O.bundle (idx k) := by
        intro c hc
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hc
        exact (Finset.mem_filter.mp hi).2
      rw [bundleCost_map_emb]
      exact (bundleCost_mono hv hsub).trans (hO_cost (idx k))

private theorem delete_ffdBin_bins {m : ℕ} {v : Fin m → ℝ} (hv : ∀ c, 0 ≤ v c)
    (r : ℕ) :
    let S := (Finset.univ : Finset (Fin m)) \ ffdBinAt v 1 r
    let e : Fin S.card ↪ Fin m := (S.orderEmbOfFin rfl).toEmbedding
    (∀ k < r, (ffdBinAt (v ∘ e) 1 k).map e = ffdBinAt v 1 k) ∧
    (∀ k ≥ r, (ffdBinAt (v ∘ e) 1 k).map e = ffdBinAt v 1 (k + 1)) := by
  classical
  intro S e
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hS_map : (Finset.univ : Finset (Fin S.card)).map e = S := by
    ext c
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S rfl i
    · intro hc
      have hr : c ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hc
      obtain ⟨i, hi⟩ := hr
      exact ⟨i, hi⟩
  have hrem_lt : ∀ k ≤ r, (ffdRem (v ∘ e) 1 k).map e = ffdRem v 1 k \ ffdBinAt v 1 r := by
    intro k
    induction k with
    | zero => intro _; simpa [ffdRem_zero, S] using hS_map
    | succ k ih =>
        intro hk
        have hkr : k < r := hk
        have ihk := ih (Nat.le_of_succ_le hk)
        have hbin : (ffdBinAt (v ∘ e) 1 k).map e = ffdBinAt v 1 k := by
          rw [ffdBinAt_eq_ffdBundle, ffdBundle_map_emb, ihk, ffdBinAt_eq_ffdBundle (k := k)]
          have hd : Disjoint (ffdBundle v 1 (ffdRem v 1 k)) (ffdBinAt v 1 r) := by
            rw [← ffdBinAt_eq_ffdBundle]
            exact ffdBinAt_disjoint hv h01 (ne_of_lt hkr)
          exact ffdBundle_sdiff_disjoint 1 hd
        rw [ffdRem_succ, Finset.map_sdiff, ihk, ← ffdBinAt_eq_ffdBundle, hbin, ffdRem_succ]
        ext c
        simp only [Finset.mem_sdiff, ffdBinAt_eq_ffdBundle]
        tauto
  have hrem_ge : ∀ k ≥ r, (ffdRem (v ∘ e) 1 k).map e = ffdRem v 1 (k + 1) := by
    intro k hk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction t with
    | zero =>
        simpa [ffdRem_succ, ffdBinAt_eq_ffdBundle] using hrem_lt r le_rfl
    | succ t iht =>
        have hrem_t := iht (Nat.le_add_right r t)
        have hbin_t : (ffdBinAt (v ∘ e) 1 (r + t)).map e = ffdBinAt v 1 (r + t + 1) := by
          rw [ffdBinAt_eq_ffdBundle, ffdBundle_map_emb, hrem_t, ffdBinAt_eq_ffdBundle]
        rw [show r + (t + 1) = (r + t) + 1 by omega, ffdRem_succ, Finset.map_sdiff, hrem_t,
          ← ffdBinAt_eq_ffdBundle, hbin_t, ffdRem_succ (k := r + t + 1), ffdBinAt_eq_ffdBundle]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [ffdBinAt_eq_ffdBundle, ffdBundle_map_emb, hrem_lt k (le_of_lt hk),
      ffdBinAt_eq_ffdBundle (k := k)]
    have hd : Disjoint (ffdBundle v 1 (ffdRem v 1 k)) (ffdBinAt v 1 r) := by
      rw [← ffdBinAt_eq_ffdBundle]
      exact ffdBinAt_disjoint hv h01 (ne_of_lt hk)
    exact ffdBundle_sdiff_disjoint 1 hd
  · rw [ffdBinAt_eq_ffdBundle, ffdBundle_map_emb, hrem_ge k hk, ffdBinAt_eq_ffdBundle]

/-! ### Minimal counterexample structure and reduction properties -/

/-- A `(d, m)`-minimal counterexample to `11 * d ≤ 9 * n → mms d hd v ≤ 1 → FFD` completeness,
truncated at the smallest item `x` opening bin `n`. -/
structure MinBinPackingCE where
  /-- Number of FFD bins allowed. -/
  n : ℕ
  /-- Number of OPT bins. -/
  d : ℕ
  /-- Number of chores. -/
  m : ℕ
  /-- `0 < d`. -/
  hd : 0 < d
  /-- `11 * d ≤ 9 * n`. -/
  h11 : 11 * d ≤ 9 * n
  /-- Cost function. -/
  v : Fin m → ℝ
  /-- Strict positivity of costs. -/
  hv : IsPositiveCost v
  /-- Optimal partition into `d` bins. -/
  O : BundleAllocation d m
  /-- `O` allocates every chore. -/
  hO_comp : O.IsComplete
  /-- Every OPT bin has cost `≤ 1`. -/
  hO_cost : ∀ k : Fin d, bundleCost v (O.bundle k) ≤ 1
  /-- The unique chore in bin `n` (smallest chore overall). -/
  x : Fin m
  /-- `x` has minimum cost among all chores. -/
  hx_min : ∀ c : Fin m, v x ≤ v c
  /-- Bin `n` of FFD is `{x}`. -/
  hBn : ffdBinAt v 1 n = {x}
  /-- Every chore `c ≠ x` lies in one of the first `n` FFD bins. -/
  hcov : ∀ c : Fin m, c ≠ x → ∃ j : Fin n, c ∈ ffdBinAt v 1 j.val
  /-- Every FFD bin `j < n` strictly exceeds `1 - v x`. -/
  hB_gt : ∀ j : Fin n, 1 - v x < bundleCost v (ffdBinAt v 1 j.val)
  /-- Minimality: no smaller-`d` instance can violate the `11/9` FFD bound. -/
  hd_min : ∀ {d' n' m' : ℕ} (hd' : 0 < d'), d' < d → 11 * d' ≤ 9 * n' →
    ∀ {v' : Fin m' → ℝ} (hv' : IsPositiveCost v'), mms d' hd' v' ≤ 1 →
      (ffdAlloc n' hv'.nonneg (by norm_num : (0 : ℝ) ≤ 1)).IsComplete

/-- Extract a `MinBinPackingCE` from any counterexample to `ffd_le_of_opt_le_nine_elevenths`. -/
theorem exists_minBinPackingCE {n₀ d₀ m₀ : ℕ} (hd₀ : 0 < d₀) (h11₀ : 11 * d₀ ≤ 9 * n₀)
    {v₀ : Fin m₀ → ℝ} (hv₀ : IsPositiveCost v₀) (hOPT₀ : mms d₀ hd₀ v₀ ≤ 1)
    (hfail₀ : ¬ (ffdAlloc n₀ hv₀.nonneg (by norm_num : (0 : ℝ) ≤ 1)).IsComplete) :
    Nonempty MinBinPackingCE := by
  classical
  let P_d : ℕ → Prop := fun d ↦
    ∃ (hd : 0 < d) (n m : ℕ) (_ : 11 * d ≤ 9 * n) (v : Fin m → ℝ) (hv : IsPositiveCost v),
      mms d hd v ≤ 1 ∧ ¬ (ffdAlloc n hv.nonneg (by norm_num : (0 : ℝ) ≤ 1)).IsComplete
  have hex_d : ∃ d, P_d d := ⟨d₀, hd₀, n₀, m₀, h11₀, v₀, hv₀, hOPT₀, hfail₀⟩
  let d := Nat.find hex_d
  have hd_spec : P_d d := Nat.find_spec hex_d
  have hd_min_raw : ∀ d' < d, ¬ P_d d' := fun d' hlt ↦ Nat.find_min hex_d hlt
  have hd_pos : 0 < d := hd_spec.1
  let P_m : ℕ → Prop := fun m ↦
    ∃ (n : ℕ) (_ : 11 * d ≤ 9 * n) (v : Fin m → ℝ) (hv : IsPositiveCost v),
      mms d hd_pos v ≤ 1 ∧ ¬ (ffdAlloc n hv.nonneg (by norm_num : (0 : ℝ) ≤ 1)).IsComplete
  have hex_m : ∃ m, P_m m := by
    obtain ⟨_, n, m, h11, v, hv, hOPT, hfail⟩ := hd_spec
    exact ⟨m, n, h11, v, hv, hOPT, hfail⟩
  let m := Nat.find hex_m
  obtain ⟨n, h11, v, hv, hOPT, hfail⟩ := Nat.find_spec hex_m
  have hm_min : ∀ m' < m, ¬ P_m m' := fun m' hlt ↦ Nat.find_min hex_m hlt
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hle1 : ∀ c : Fin m, v c ≤ 1 := fun c ↦ (cost_le_mms hd_pos hv.nonneg c).trans hOPT
  have hlen_gt : n < (ffdBins v 1).length := by
    by_contra hle
    exact hfail ((ffdAlloc_isComplete_iff_ffdBins_length_le hv.nonneg h01 hle1).mpr
      (le_of_not_gt hle))
  let l := sortedBundle v Finset.univ
  have hl_len : l.length = m := by
    change (sortedBundle v Finset.univ).length = m
    rw [length_sortedBundle, Finset.card_univ, Fintype.card_fin]
  let P_t : ℕ → Prop := fun t ↦
    n < ((l.take t).foldl (fun bins c ↦ ffdInsert v 1 c bins) []).length
  have hm_pt : P_t m := by
    have htake : l.take m = l := by rw [← hl_len, List.take_length]
    simpa [P_t, htake, ffdBins_eq_foldl, l] using hlen_gt
  have hex_t : ∃ t, P_t t := ⟨m, hm_pt⟩
  let t := Nat.find hex_t
  have ht_gt : P_t t := Nat.find_spec hex_t
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    simp [P_t, ht0] at ht_gt
  have ht_le_m : t ≤ m := Nat.find_min' hex_t hm_pt
  have ht_eq_m : t = m := by
    by_contra hne
    have ht_lt : t < m := lt_of_le_of_ne ht_le_m hne
    let S : Finset (Fin m) := (l.take t).toFinset
    have hnd_take : (l.take t).Nodup := (nodup_sortedBundle v Finset.univ).take
    have hS_card : S.card = t := by
      rw [List.toFinset_card_of_nodup hnd_take, List.length_take, hl_len,
        min_eq_left (le_of_lt ht_lt)]
    let e : Fin S.card ↪ Fin m := (S.orderEmbOfFin rfl).toEmbedding
    have hv' : IsPositiveCost (v ∘ e) := isPositiveCost_iff.mpr fun i ↦ hv.pos (e i)
    have hOPT' : mms d hd_pos (v ∘ e) ≤ 1 := restrict_mms_le hd_pos hv.nonneg S hOPT
    have hsort_S : sortedBundle v S = l.take t := by
      have hpw_t : (l.take t).Pairwise (choreOrd v) :=
        (pairwise_sortedBundle v Finset.univ).take
      have hperm : (sortedBundle v S).Perm (l.take t) :=
        (List.perm_ext_iff_of_nodup (nodup_sortedBundle v S) hnd_take).mpr fun c ↦ by
          simp [mem_sortedBundle, S]
      exact hperm.eq_of_pairwise (fun _ _ _ _ ↦ choreOrd_antisymm v)
        (pairwise_sortedBundle v S) hpw_t
    have hbins_map : (ffdBins (v ∘ e) 1).map (Finset.map e) =
        (l.take t).foldl (fun bins c ↦ ffdInsert v 1 c bins) [] := by
      rw [ffdBins_eq_foldl, foldl_ffdInsert_map_emb, orderEmbOfFin_sortedBundle, hsort_S]
      rfl
    have hlen' : n < (ffdBins (v ∘ e) 1).length := by
      have := congrArg List.length hbins_map
      simp only [List.length_map] at this
      rw [this]
      exact ht_gt
    have hle1' : ∀ i : Fin S.card, (v ∘ e) i ≤ 1 := fun i ↦ hle1 (e i)
    have hfail' : ¬ (ffdAlloc n hv'.nonneg h01).IsComplete := by
      rw [ffdAlloc_isComplete_iff_ffdBins_length_le hv'.nonneg h01 hle1']
      omega
    exact hm_min S.card (hS_card ▸ ht_lt) ⟨n, h11, v ∘ e, hv', hOPT', hfail'⟩
  have hprev_le : ((l.take (m - 1)).foldl (fun bins c ↦ ffdInsert v 1 c bins) []).length ≤ n :=
    le_of_not_gt (Nat.find_min hex_t (by omega : m - 1 < t))
  have hm_pos : 0 < m := by omega
  let x : Fin m := l[m - 1]'(by rw [hl_len]; omega)
  have hl_split : l = l.take (m - 1) ++ [x] := by
    have h1 : l.take ((m - 1) + 1) = l.take (m - 1) ++ [x] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hl_len]; omega)]
      rfl
    rw [show (m - 1) + 1 = m by omega] at h1
    rw [← h1]
    exact (List.take_of_length_le (le_of_eq hl_len)).symm
  let bsPrev := (l.take (m - 1)).foldl (fun bins c ↦ ffdInsert v 1 c bins) []
  have hbins_eq : ffdBins v 1 = ffdInsert v 1 x bsPrev := by
    rw [ffdBins_eq_foldl]
    change l.foldl (fun bins c ↦ ffdInsert v 1 c bins) [] = _
    rw [hl_split, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hprev_lt : bsPrev.length < (ffdInsert v 1 x bsPrev).length := by
    rw [← hbins_eq]
    exact lt_of_le_of_lt hprev_le hlen_gt
  obtain ⟨hbins_app, hgt_prev⟩ := ffdInsert_append_singleton_of_length_gt v 1 x bsPrev hprev_lt
  have hprev_len_eq : bsPrev.length = n := by
    have hle_s := ffdInsert_length_le_succ v 1 x bsPrev
    rw [← hbins_eq] at hle_s
    have hprev_le' : bsPrev.length ≤ n := hprev_le
    omega
  have hBn : ffdBinAt v 1 n = {x} := by
    rw [← ffdBins_getD_eq_ffdBinAt v 1 hle1 n, hbins_eq, hbins_app]
    simp [List.getD_eq_getElem?_getD, hprev_len_eq]
  have hB_gt : ∀ j : Fin n, 1 - v x < bundleCost v (ffdBinAt v 1 j.val) := by
    intro j
    have hj_lt : j.val < bsPrev.length := by omega
    have hget : ffdBinAt v 1 j.val = bsPrev[j.val] := by
      rw [← ffdBins_getD_eq_ffdBinAt v 1 hle1 j.val, hbins_eq, hbins_app,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
        Option.getD_some, List.getElem_append_left hj_lt]
    rw [hget]
    linarith [hgt_prev bsPrev[j.val] (List.getElem_mem hj_lt)]
  have hx_min : ∀ c : Fin m, v x ≤ v c := by
    intro c
    have hc_mem : c ∈ l := (mem_sortedBundle v Finset.univ c).mpr (Finset.mem_univ c)
    obtain ⟨k, hk, hlk⟩ := List.getElem_of_mem hc_mem
    rcases eq_or_lt_of_le (show k ≤ m - 1 by rw [hl_len] at hk; omega) with rfl | hlt
    · have : c = x := hlk.symm; subst this; exact le_rfl
    · have hord := List.pairwise_iff_getElem.mp (pairwise_sortedBundle v Finset.univ)
        k (m - 1) hk (by rw [hl_len]; omega) hlt
      rw [hlk, choreOrd_iff] at hord
      rcases hord with hgt | ⟨heq, _⟩
      · exact le_of_lt hgt
      · exact le_of_eq heq.symm
  have hcov : ∀ c : Fin m, c ≠ x → ∃ j : Fin n, c ∈ ffdBinAt v 1 j.val := by
    intro c hcx
    have hcomp_succ : (ffdAlloc (n + 1) hv.nonneg h01).IsComplete := by
      rw [ffdAlloc_isComplete_iff_ffdBins_length_le hv.nonneg h01 hle1, hbins_eq, hbins_app]
      simp [hprev_len_eq]
    obtain ⟨j, hj⟩ := hcomp_succ c
    rw [ffdAlloc_bundle] at hj
    by_cases hjn : j.val < n
    · exact ⟨⟨j.val, hjn⟩, hj⟩
    · have hjeq : j.val = n := by omega
      rw [hjeq, hBn, Finset.mem_singleton] at hj
      exact (hcx hj).elim
  obtain ⟨O, hO_comp, hO_cost⟩ := (mms_le_iff hd_pos v 1).mp hOPT
  refine ⟨⟨n, d, m, hd_pos, h11, v, hv, O, hO_comp, hO_cost, x, hx_min, hBn, hcov, hB_gt, ?_⟩⟩
  intro d' n' m' hd' hlt h11' v' hv' hOPT'
  by_contra hfail'
  exact hd_min_raw d' hlt ⟨hd', n', m', h11', v', hv', hOPT', hfail'⟩

namespace MinBinPackingCE

/-- Convenience name for the `j`-th FFD bin (`j : Fin n`). -/
noncomputable def B (ce : MinBinPackingCE) (j : Fin ce.n) : Finset (Fin ce.m) :=
  ffdBinAt ce.v 1 j.val

theorem B_eq (ce : MinBinPackingCE) (j : Fin ce.n) : ce.B j = ffdBinAt ce.v 1 j.val := by rfl

theorem B_cost_le (ce : MinBinPackingCE) (j : Fin ce.n) :
    bundleCost ce.v (ce.B j) ≤ 1 := by
  rw [B, ffdBinAt_eq_ffdBundle]
  exact ffdBundle_cost_le ce.hv.nonneg (by norm_num) _

theorem B_cost_gt (ce : MinBinPackingCE) (j : Fin ce.n) :
    1 - ce.v ce.x < bundleCost ce.v (ce.B j) :=
  ce.hB_gt j

theorem B_disjoint (ce : MinBinPackingCE) {i j : Fin ce.n} (hij : i ≠ j) :
    Disjoint (ce.B i) (ce.B j) :=
  ffdBinAt_disjoint ce.hv.nonneg (by norm_num) (Fin.val_ne_of_ne hij)

theorem x_notMem_B (ce : MinBinPackingCE) (j : Fin ce.n) : ce.x ∉ ce.B j := by
  intro hx
  have hdisj := ffdBinAt_disjoint ce.hv.nonneg (by norm_num : (0 : ℝ) ≤ 1) (ne_of_lt j.isLt)
  exact Finset.disjoint_left.mp hdisj hx (ce.hBn ▸ Finset.mem_singleton_self ce.x)

theorem n_ge_two (ce : MinBinPackingCE) : 2 ≤ ce.n := by
  have := ce.hd; have := ce.h11; omega

theorem d_lt_n (ce : MinBinPackingCE) : ce.d < ce.n := by
  have := ce.hd; have := ce.h11; omega

theorem cost_le_one (ce : MinBinPackingCE) (c : Fin ce.m) : ce.v c ≤ 1 := by
  obtain ⟨k, hk⟩ := ce.hO_comp c
  calc ce.v c = bundleCost ce.v {c} := (bundleCost_singleton ce.v c).symm
    _ ≤ bundleCost ce.v (ce.O.bundle k) :=
        bundleCost_mono ce.hv.nonneg (Finset.singleton_subset_iff.mpr hk)
    _ ≤ 1 := ce.hO_cost k

/-- Sum of any function `f` over all chores equals `f x` plus the sum over the first `n` FFD bins.
-/
theorem sum_univ_eq_sum_B (ce : MinBinPackingCE) {α : Type*} [AddCommMonoid α]
    (f : Fin ce.m → α) :
    ∑ c : Fin ce.m, f c = f ce.x + ∑ j : Fin ce.n, ∑ c ∈ ce.B j, f c := by
  classical
  have huniv : (Finset.univ : Finset (Fin ce.m)) =
      insert ce.x (Finset.univ.biUnion ce.B) := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_biUnion, true_and, true_iff]
    by_cases hcx : c = ce.x
    · exact Or.inl hcx
    · exact Or.inr (ce.hcov c hcx)
  have hx_not : ce.x ∉ (Finset.univ : Finset (Fin ce.n)).biUnion ce.B := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    exact ce.x_notMem_B
  rw [huniv, Finset.sum_insert hx_not, Finset.sum_biUnion (fun i _ j _ hij ↦ ce.B_disjoint hij)]

/-- Sum of any function `f` over all chores equals the sum over the `d` OPT bins. -/
theorem sum_univ_eq_sum_O (ce : MinBinPackingCE) {α : Type*} [AddCommMonoid α]
    (f : Fin ce.m → α) :
    ∑ c : Fin ce.m, f c = ∑ k : Fin ce.d, ∑ c ∈ ce.O.bundle k, f c := by
  have huniv : (Finset.univ : Finset (Fin ce.m)) = Finset.univ.biUnion ce.O.bundle := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    exact ce.hO_comp c
  rw [huniv, Finset.sum_biUnion (fun i _ j _ hij ↦ ce.O.pairwiseDisjoint hij)]

/-- **No OPT bin is contained in a single FFD bin `B j`** (for ANY optimal `d`-packing `O'`). -/
theorem not_opt_subset_B (ce : MinBinPackingCE) (O' : BundleAllocation ce.d ce.m)
    (hO'_comp : O'.IsComplete) (hO'_cost : ∀ k : Fin ce.d, bundleCost ce.v (O'.bundle k) ≤ 1)
    (p : Fin ce.d) (j : Fin ce.n) (hsub : O'.bundle p ⊆ ce.B j) : False := by
  classical
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  by_cases hd1 : ce.d = 1
  · have hx_in : ce.x ∈ O'.bundle p := by
      obtain ⟨q, hq⟩ := hO'_comp ce.x
      have : q = p := Fin.ext (by omega)
      rwa [← this]
    exact ce.x_notMem_B j (hsub hx_in)
  · have hd2 : 2 ≤ ce.d := by have := ce.hd; omega
    let S := (Finset.univ : Finset (Fin ce.m)) \ ce.B j
    let e : Fin S.card ↪ Fin ce.m := (S.orderEmbOfFin rfl).toEmbedding
    have hv' : IsPositiveCost (ce.v ∘ e) := isPositiveCost_iff.mpr fun i ↦ ce.hv.pos (e i)
    have hdisj : Disjoint S (O'.bundle p) :=
      Finset.disjoint_left.mpr fun c hcS hcp ↦ (Finset.mem_sdiff.mp hcS).2 (hsub hcp)
    have hOPT' : mms (ce.d - 1) (by omega) (ce.v ∘ e) ≤ 1 :=
      restrict_mms_drop_bin hd2 ce.hv.nonneg O' hO'_comp hO'_cost p S hdisj
    have h11' : 11 * (ce.d - 1) ≤ 9 * (ce.n - 1) := by
      have := ce.h11; have := ce.n_ge_two; omega
    have hcomp' := ce.hd_min (by omega : 0 < ce.d - 1) (by omega : ce.d - 1 < ce.d) h11' hv' hOPT'
    have hdel := delete_ffdBin_bins ce.hv.nonneg j.val
    have hn_ge : j.val ≤ ce.n - 1 := by omega
    have hmap_last : (ffdBinAt (ce.v ∘ e) 1 (ce.n - 1)).map e = {ce.x} := by
      have h1 := hdel.2 (ce.n - 1) hn_ge
      rw [show ce.n - 1 + 1 = ce.n by have := ce.n_ge_two; omega, ce.hBn] at h1
      exact h1
    have hx_mem_S : ce.x ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ce.x_notMem_B j⟩
    have hx_range : ce.x ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx_mem_S
    obtain ⟨ix, hix⟩ := hx_range
    have hix_in : ix ∈ ffdBinAt (ce.v ∘ e) 1 (ce.n - 1) := by
      have : e ix ∈ (ffdBinAt (ce.v ∘ e) 1 (ce.n - 1)).map e := by
        rw [hmap_last, Finset.mem_singleton]; exact hix
      obtain ⟨iy, hiy, hEq⟩ := Finset.mem_map.mp this
      exact e.injective hEq ▸ hiy
    obtain ⟨k, hk⟩ := hcomp' ix
    rw [ffdAlloc_bundle] at hk
    exact Finset.disjoint_left.mp (ffdBinAt_disjoint hv'.nonneg h01 (ne_of_lt k.isLt)) hk hix_in

/-- No OPT bin has cardinality `≤ 1` (every OPT bin has at least 2 items). -/
theorem two_le_card_O (ce : MinBinPackingCE) (p : Fin ce.d) : 2 ≤ (ce.O.bundle p).card := by
  classical
  have : Nonempty (Fin ce.m) := ⟨ce.x⟩
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  by_contra hlt
  have hle1 : (ce.O.bundle p).card ≤ 1 := by omega
  rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨c, hc⟩
  by_cases hcx : c = ce.x
  · subst hcx
    by_cases hd1 : ce.d = 1
    · have h0_nonempty : (ce.B ⟨0, by have := ce.n_ge_two; omega⟩).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hgt := ce.B_cost_gt ⟨0, by have := ce.n_ge_two; omega⟩
        rw [hemp, bundleCost_empty] at hgt
        linarith [ce.cost_le_one ce.x]
      obtain ⟨a, ha⟩ := h0_nonempty
      obtain ⟨q, hq⟩ := ce.hO_comp a
      have hqp : q = p := Fin.ext (by omega)
      have ha_eq : a = ce.x := Finset.mem_singleton.mp (hc (hqp ▸ hq))
      exact ce.x_notMem_B ⟨0, by have := ce.n_ge_two; omega⟩ (ha_eq ▸ ha)
    · have hd2 : 2 ≤ ce.d := by have := ce.hd; omega
      let S := (Finset.univ : Finset (Fin ce.m)) \ ffdBinAt ce.v 1 ce.n
      let e : Fin S.card ↪ Fin ce.m := (S.orderEmbOfFin rfl).toEmbedding
      have hv' : IsPositiveCost (ce.v ∘ e) := isPositiveCost_iff.mpr fun i ↦ ce.hv.pos (e i)
      have hdisj : Disjoint S (ce.O.bundle p) :=
        Finset.disjoint_left.mpr fun a haS hap ↦
          (Finset.mem_sdiff.mp haS).2 (ce.hBn.symm ▸ hc hap)
      have hOPT' : mms (ce.d - 1) (by omega) (ce.v ∘ e) ≤ 1 :=
        restrict_mms_drop_bin hd2 ce.hv.nonneg ce.O ce.hO_comp ce.hO_cost p S hdisj
      have h11' : 11 * (ce.d - 1) ≤ 9 * (ce.n - 1) := by
        have := ce.h11; have := ce.n_ge_two; omega
      have hcomp' := ce.hd_min (by omega : 0 < ce.d - 1) (by omega : ce.d - 1 < ce.d) h11' hv' hOPT'
      have hdel := delete_ffdBin_bins ce.hv.nonneg ce.n
      have hlast_map : (ffdBinAt (ce.v ∘ e) 1 (ce.n - 1)).map e = ce.B ⟨ce.n - 1, by
          have := ce.n_ge_two; omega⟩ := by
        exact hdel.1 (ce.n - 1) (by have := ce.n_ge_two; omega)
      have hne_last : (ce.B ⟨ce.n - 1, by have := ce.n_ge_two; omega⟩).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hgt := ce.B_cost_gt ⟨ce.n - 1, by have := ce.n_ge_two; omega⟩
        rw [hemp, bundleCost_empty] at hgt
        linarith [ce.cost_le_one ce.x]
      obtain ⟨a, ha⟩ := hne_last
      rw [← hlast_map, Finset.mem_map] at ha
      obtain ⟨ia, hia, _⟩ := ha
      obtain ⟨k, hk⟩ := hcomp' ia
      rw [ffdAlloc_bundle] at hk
      exact Finset.disjoint_left.mp (ffdBinAt_disjoint hv'.nonneg h01 (ne_of_lt k.isLt)) hk hia
  · obtain ⟨j, hj⟩ := ce.hcov c hcx
    exact ce.not_opt_subset_B ce.O ce.hO_comp ce.hO_cost p j
      (hc.trans (Finset.singleton_subset_iff.mpr hj))

/-- No FFD bin `B j` (`j < n`) has cardinality `≤ 1` (every FFD bin `< n` has at least 2 items).
-/
theorem two_le_card_B (ce : MinBinPackingCE) (j : Fin ce.n) : 2 ≤ (ce.B j).card := by
  have : Nonempty (Fin ce.m) := ⟨ce.x⟩
  by_contra hlt
  have hle1 : (ce.B j).card ≤ 1 := by omega
  rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨a, ha⟩
  have ha_mem : a ∈ ce.B j := by
    by_contra hnot
    have hemp : ce.B j = ∅ := by
      ext c; simp only [Finset.notMem_empty, iff_false]
      intro hc; exact hnot (Finset.mem_singleton.mp (ha hc) ▸ hc)
    have hgt := ce.B_cost_gt j
    rw [hemp, bundleCost_empty] at hgt
    linarith [ce.cost_le_one ce.x]
  have hB_eq : ce.B j = {a} := Finset.Subset.antisymm ha (Finset.singleton_subset_iff.mpr ha_mem)
  have hva : 1 - ce.v ce.x < ce.v a := by
    have hgt := ce.B_cost_gt j
    rwa [hB_eq, bundleCost_singleton] at hgt
  obtain ⟨p, hp⟩ := ce.hO_comp a
  have hOp_sub : ce.O.bundle p ⊆ ce.B j := by
    intro c hc
    by_cases hca : c = a
    · exact hca ▸ ha_mem
    · have hpair : ({a, c} : Finset (Fin ce.m)) ⊆ ce.O.bundle p := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hp
        · exact Finset.mem_singleton.mp hu ▸ hc
      have hcost := (bundleCost_mono ce.hv.nonneg hpair).trans (ce.hO_cost p)
      rw [bundleCost_insert _ (by simp [Ne.symm hca]), bundleCost_singleton] at hcost
      linarith [ce.hx_min c]
  exact ce.not_opt_subset_B ce.O ce.hO_comp ce.hO_cost p j hOp_sub

/-- **Swap Dominance Lemma**: if `B j = {a, y}` (`a ≠ y`) and `O.bundle p = insert a S` (`a ∉ S`),
then `v y < bundleCost v S`. -/
theorem swap_dominance (ce : MinBinPackingCE) (j : Fin ce.n) (p : Fin ce.d)
    {a y : Fin ce.m} (hay : a ≠ y) (hBj : ce.B j = {a, y})
    {S : Finset (Fin ce.m)} (haS : a ∉ S) (hOp : ce.O.bundle p = insert a S) :
    ce.v y < bundleCost ce.v S := by
  classical
  by_contra hle
  have hS_le : bundleCost ce.v S ≤ ce.v y := le_of_not_gt hle
  obtain ⟨q, hq⟩ := ce.hO_comp y
  by_cases hpq : p = q
  · subst hpq
    have hyS : y ∈ S := by
      rw [hOp] at hq
      rcases Finset.mem_insert.mp hq with rfl | hyS
      · exact (hay rfl).elim
      · exact hyS
    have hS_eq : S = {y} := by
      ext c
      simp only [Finset.mem_singleton]
      constructor
      · intro hc
        by_contra hcy
        have hsub : ({y, c} : Finset (Fin ce.m)) ⊆ S := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hyS
          · exact Finset.mem_singleton.mp hu ▸ hc
        have := (bundleCost_mono ce.hv.nonneg hsub).trans hS_le
        rw [bundleCost_insert _ (by simp [Ne.symm hcy]), bundleCost_singleton] at this
        linarith [ce.hv.pos c]
      · rintro rfl; exact hyS
    have hsub : ce.O.bundle p ⊆ ce.B j := by rw [hOp, hS_eq, hBj]
    exact ce.not_opt_subset_B ce.O ce.hO_comp ce.hO_cost p j hsub
  · have hS_sub : S ⊆ ce.O.bundle p := by rw [hOp]; exact Finset.subset_insert a S
    have hy_sub : {y} ⊆ ce.O.bundle q := Finset.singleton_subset_iff.mpr hq
    let O' := swap ce.O hpq S {y} hS_sub hy_sub
    have hO'_comp : O'.IsComplete := swap_isComplete hpq S {y} hS_sub hy_sub ce.hO_comp
    have hO'_p : O'.bundle p = ce.B j := by
      rw [swap_bundle_left, hOp, hBj]
      ext c
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨rfl | hcS, hcnot⟩ | rfl)
        · exact Or.inl rfl
        · exact (hcnot hcS).elim
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl ⟨Or.inl rfl, haS⟩
        · exact Or.inr rfl
    have hO'_cost : ∀ k : Fin ce.d, bundleCost ce.v (O'.bundle k) ≤ 1 := by
      intro k
      by_cases hkp : k = p
      · subst hkp; rw [hO'_p]; exact ce.B_cost_le j
      · by_cases hkq : k = q
        · subst hkq
          rw [bundleCost_swap_right ce.O hpq S {y} hS_sub hy_sub, bundleCost_singleton]
          linarith [ce.hO_cost k]
        · rw [swap_bundle_other ce.O hpq S {y} hS_sub hy_sub hkp hkq]
          exact ce.hO_cost k
    exact ce.not_opt_subset_B O' hO'_comp hO'_cost p j (by rw [hO'_p])

/-- **Lower bound `2 / 11 < v x`**: otherwise the total volume of `x` plus the `n` FFD bins
exceeds `d`. -/
theorem two_elevenths_lt_vx (ce : MinBinPackingCE) : (2 / 11 : ℝ) < ce.v ce.x := by
  by_contra hle
  have hx_le : ce.v ce.x ≤ 2 / 11 := le_of_not_gt hle
  have hsum_O : ∑ c : Fin ce.m, ce.v c ≤ (ce.d : ℝ) := by
    rw [ce.sum_univ_eq_sum_O]
    calc ∑ k : Fin ce.d, ∑ c ∈ ce.O.bundle k, ce.v c
        = ∑ k : Fin ce.d, bundleCost ce.v (ce.O.bundle k) := by
          simp [bundleCost_eq_sum]
      _ ≤ ∑ _k : Fin ce.d, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ ce.hO_cost k
      _ = (ce.d : ℝ) := by simp
  have hsum_B : ce.v ce.x + (ce.n : ℝ) * (1 - ce.v ce.x) < ∑ c : Fin ce.m, ce.v c := by
    rw [ce.sum_univ_eq_sum_B]
    have hlt_sum : ∑ _j : Fin ce.n, (1 - ce.v ce.x) <
        ∑ j : Fin ce.n, bundleCost ce.v (ce.B j) := by
      refine Finset.sum_lt_sum_of_nonempty ?_ fun j _ ↦ ce.B_cost_gt j
      exact ⟨⟨0, by have := ce.n_ge_two; omega⟩, Finset.mem_univ _⟩
    have heq_const : ∑ _j : Fin ce.n, (1 - ce.v ce.x) = (ce.n : ℝ) * (1 - ce.v ce.x) := by
      simp; ring
    have heq_B : ∑ j : Fin ce.n, ∑ c ∈ ce.B j, ce.v c =
        ∑ j : Fin ce.n, bundleCost ce.v (ce.B j) := by
      simp [bundleCost_eq_sum]
    linarith
  have h11_r : 11 * (ce.d : ℝ) ≤ 9 * (ce.n : ℝ) := by exact_mod_cast ce.h11
  have hn_pos : (0 : ℝ) < (ce.n : ℝ) := by exact_mod_cast (by have := ce.n_ge_two; omega : 0 < ce.n)
  nlinarith [ce.hv.pos ce.x]

/-- `v x ≤ 1 / 2`: otherwise no OPT bin can hold 2 items. -/
theorem vx_le_half (ce : MinBinPackingCE) : ce.v ce.x ≤ 1 / 2 := by
  by_contra hgt
  have hx : (1 / 2 : ℝ) < ce.v ce.x := lt_of_not_ge hgt
  have hcard := ce.two_le_card_O ⟨0, ce.hd⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (ce.O.bundle ⟨0, ce.hd⟩).card)
  have hsub : ({a, b} : Finset (Fin ce.m)) ⊆ ce.O.bundle ⟨0, ce.hd⟩ := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ha
    · exact Finset.mem_singleton.mp hu ▸ hb
  have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.hO_cost ⟨0, ce.hd⟩)
  rw [bundleCost_insert _ (by simp [hab]), bundleCost_singleton] at hle
  linarith [ce.hx_min a, ce.hx_min b]

/-- `v x ≤ 1 / 3`: if `1 / 3 < v x`, every OPT bin has `≤ 2` items while every FFD bin `< n` has
`≥ 2` items, giving `2 n + 1 ≤ m ≤ 2 d < 2 n`. -/
theorem vx_le_third (ce : MinBinPackingCE) : ce.v ce.x ≤ 1 / 3 := by
  by_contra hgt
  have hx : (1 / 3 : ℝ) < ce.v ce.x := lt_of_not_ge hgt
  have hO_le2 : ∀ k : Fin ce.d, (ce.O.bundle k).card ≤ 2 := by
    intro k
    by_contra h3
    have hge : (3 : ℝ) ≤ ((ce.O.bundle k).card : ℝ) := by exact_mod_cast (by omega : 3 ≤ _)
    have hlow : ((ce.O.bundle k).card : ℝ) * ce.v ce.x ≤ bundleCost ce.v (ce.O.bundle k) := by
      rw [bundleCost_eq_sum]
      calc ((ce.O.bundle k).card : ℝ) * ce.v ce.x
          = ∑ _c ∈ ce.O.bundle k, ce.v ce.x := by simp
        _ ≤ ∑ c ∈ ce.O.bundle k, ce.v c := Finset.sum_le_sum fun c _ ↦ ce.hx_min c
    nlinarith [ce.hO_cost k]
  have hm_le : ce.m ≤ 2 * ce.d := by
    have h1 := ce.sum_univ_eq_sum_O (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    calc ce.m = ∑ k : Fin ce.d, (ce.O.bundle k).card := h1
      _ ≤ ∑ _k : Fin ce.d, 2 := Finset.sum_le_sum fun k _ ↦ hO_le2 k
      _ = 2 * ce.d := by simp [mul_comm]
  have hm_ge : 2 * ce.n + 1 ≤ ce.m := by
    have h1 := ce.sum_univ_eq_sum_B (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    have h2 : 2 * ce.n ≤ ∑ j : Fin ce.n, (ce.B j).card := by
      calc 2 * ce.n = ∑ _j : Fin ce.n, 2 := by simp [mul_comm]
        _ ≤ ∑ j : Fin ce.n, (ce.B j).card := Finset.sum_le_sum fun j _ ↦ ce.two_le_card_B j
    omega
  have := ce.d_lt_n
  omega

/-- Rejection property of FFD bins: if chore `c` lies in a later bin `B k` (`j < k`) or `c = x`,
then `1 < bundleCost v ((B j).filter (fun d ↦ v c ≤ v d)) + v c`. -/
theorem ffd_reject_of_later (ce : MinBinPackingCE) {j : Fin ce.n} {c : Fin ce.m}
    (hc_rem : ∀ i : Fin ce.n, i ≤ j → c ∉ ce.B i) :
    1 < bundleCost ce.v ((ce.B j).filter fun d ↦ ce.v c ≤ ce.v d) + ce.v c := by
  have hrem : c ∈ ffdRem ce.v 1 j.val := by
    rw [ffdRem_eq_sdiff_biUnion]
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, ?_⟩
    simp only [Finset.mem_biUnion, Finset.mem_range, not_exists, not_and]
    intro i hij
    exact hc_rem ⟨i, hij.trans j.isLt⟩ (le_of_lt hij)
  have hnot : c ∉ ffdBundle ce.v 1 (ffdRem ce.v 1 j.val) := by
    simpa only [B, ffdBinAt_eq_ffdBundle] using hc_rem j le_rfl
  simpa only [B, ffdBinAt_eq_ffdBundle] using
    ffdBundle_reject_gt ce.hv.nonneg (by norm_num : (0 : ℝ) ≤ 1) hrem hnot

/-- If chore `c` is in `B j` and `c' ∈ B k` with `j < k` (or `c' = x`), then `c'` was rejected by
`B j`. -/
theorem ffd_reject_gt_sum (ce : MinBinPackingCE) {j : Fin ce.n} {c : Fin ce.m}
    (hc_rem : ∀ i : Fin ce.n, i ≤ j → c ∉ ce.B i) {S : Finset (Fin ce.m)}
    (hS_ge : ∀ d ∈ ce.B j, ce.v c ≤ ce.v d → d ∈ S) :
    1 < bundleCost ce.v S + ce.v c := by
  have h1 := ce.ffd_reject_of_later hc_rem
  have hfilt_sub : (ce.B j).filter (fun d ↦ ce.v c ≤ ce.v d) ⊆ S := by
    intro d hd
    exact hS_ge d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2
  have hle := bundleCost_mono ce.hv.nonneg hfilt_sub
  linarith

/-- If `c ∈ B j`, `c' ∈ B k` with `j < k`, and `v c < v c'`, then `c'` did not fit with the items
of `B j` larger than or equal to `c'`. In particular, the largest items of FFD bins form a
non-increasing sequence. -/
theorem first_item_antitone (ce : MinBinPackingCE) {i j : Fin ce.n} (hij : i < j)
    {c : Fin ce.m} (hcj : c ∈ ce.B j) :
    ∃ a ∈ ce.B i, ce.v c ≤ ce.v a := by
  by_contra hno
  push Not at hno
  have hnot_le : ∀ r : Fin ce.n, r ≤ i → c ∉ ce.B r := by
    intro r hri hcr
    exact Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hri hij))) hcr hcj
  have hrej := ce.ffd_reject_of_later hnot_le
  have hemp : (ce.B i).filter (fun d ↦ ce.v c ≤ ce.v d) = ∅ := by
    ext d
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
    exact hno d
  rw [hemp, bundleCost_empty, zero_add] at hrej
  linarith [ce.cost_le_one c]

/-- **Elimination of `1/4 < v x ≤ 1/3`**: proves `6 * n ≤ 7 * d + 1`, contradicting
`11 * d ≤ 9 * n`. -/
theorem vx_le_quarter (ce : MinBinPackingCE) : ce.v ce.x ≤ 1 / 4 := by
  classical
  by_contra hgt
  have hx : (1 / 4 : ℝ) < ce.v ce.x := lt_of_not_ge hgt
  have hx3 : ce.v ce.x ≤ 1 / 3 := ce.vx_le_third
  -- Every OPT bin has ≤ 3 items, and ≤ 2 if it contains an A-item (> 1/2).
  have hO_le3 : ∀ k : Fin ce.d, (ce.O.bundle k).card ≤ 3 := by
    intro k
    by_contra h4
    have hge : (4 : ℝ) ≤ ((ce.O.bundle k).card : ℝ) := by exact_mod_cast (by omega : 4 ≤ _)
    have hlow : ((ce.O.bundle k).card : ℝ) * ce.v ce.x ≤ bundleCost ce.v (ce.O.bundle k) := by
      rw [bundleCost_eq_sum]
      calc ((ce.O.bundle k).card : ℝ) * ce.v ce.x
          = ∑ _c ∈ ce.O.bundle k, ce.v ce.x := by simp
        _ ≤ ∑ c ∈ ce.O.bundle k, ce.v c := Finset.sum_le_sum fun c _ ↦ ce.hx_min c
    nlinarith [ce.hO_cost k]
  have hA_bin_card2 : ∀ S : Finset (Fin ce.m), bundleCost ce.v S ≤ 1 →
      (∃ a ∈ S, (1 / 2 : ℝ) < ce.v a) → S.card ≤ 2 := by
    intro S hSc ⟨a, haS, hva⟩
    by_contra h3
    have h2 : 2 ≤ (S.erase a).card := by
      have := Finset.card_erase_add_one haS; omega
    have hlow : 2 * ce.v ce.x ≤ bundleCost ce.v (S.erase a) := by
      have hge2 : (2 : ℝ) ≤ ((S.erase a).card : ℝ) := by exact_mod_cast h2
      have h1 : ((S.erase a).card : ℝ) * ce.v ce.x ≤ bundleCost ce.v (S.erase a) := by
        rw [bundleCost_eq_sum]
        calc ((S.erase a).card : ℝ) * ce.v ce.x
            = ∑ _c ∈ S.erase a, ce.v ce.x := by simp
          _ ≤ ∑ c ∈ S.erase a, ce.v c := Finset.sum_le_sum fun c _ ↦ ce.hx_min c
      nlinarith [ce.hv.pos ce.x]
    have hsplit : bundleCost ce.v S = ce.v a + bundleCost ce.v (S.erase a) := by
      conv_lhs => rw [← Finset.insert_erase haS]
      rw [bundleCost_insert _ (Finset.notMem_erase a S)]
    linarith
  have hA_card1 : ∀ S : Finset (Fin ce.m), bundleCost ce.v S ≤ 1 →
      (S.filter fun c ↦ (1 / 2 : ℝ) < ce.v c).card ≤ 1 := by
    intro S hSc
    by_contra h2
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (S.filter fun c ↦ (1 / 2 : ℝ) < ce.v c).card)
    have hsub : ({a, b} : Finset (Fin ce.m)) ⊆ S := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact (Finset.mem_filter.mp ha).1
      · exact Finset.mem_singleton.mp hu ▸ (Finset.mem_filter.mp hb).1
    have hle := (bundleCost_mono ce.hv.nonneg hsub).trans hSc
    rw [bundleCost_insert _ (by simp [hab]), bundleCost_singleton] at hle
    linarith [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
  -- Classify FFD bins: A-bins, 2-item (B,B) bins, 2-item (B,C) bins, ≥3-item bins.
  let hasA : Finset (Fin ce.m) → Prop := fun S ↦ ∃ a ∈ S, (1 / 2 : ℝ) < ce.v a
  let isBB : Fin ce.n → Prop := fun j ↦
    ¬ hasA (ce.B j) ∧ (ce.B j).card = 2 ∧ ∀ c ∈ ce.B j, (1 / 3 : ℝ) < ce.v c
  let isBC : Fin ce.n → Prop := fun j ↦
    ¬ hasA (ce.B j) ∧ (ce.B j).card = 2 ∧ ∃ c ∈ ce.B j, ce.v c ≤ 1 / 3
  -- Notice: no 2-item non-A bin can have both items ≤ 1/3 (sum ≤ 2/3 ≤ 1 - x since x ≤ 1/3).
  have hBC_hasB : ∀ j : Fin ce.n, isBC j → ∃ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b := by
    intro j ⟨_, hcard, _⟩
    by_contra hall
    push Not at hall
    have hsum : bundleCost ce.v (ce.B j) ≤ 2 / 3 := by
      rw [bundleCost_eq_sum]
      calc ∑ c ∈ ce.B j, ce.v c ≤ ∑ _c ∈ ce.B j, (1 / 3 : ℝ) :=
        Finset.sum_le_sum fun c hc ↦ hall c hc
        _ = 2 / 3 := by simp [hcard]; ring
    linarith [ce.B_cost_gt j]
  -- At most 1 bin is isBC: if j₁ < j₂ are both isBC, b₂ ∈ B j₂ (> 1/3, ≤ 1/2) fits with b₁ ∈ B j₁
  -- (≤ 1/2)!
  have hBC_le1 : (Finset.univ.filter isBC).card ≤ 1 := by
    by_contra h2
    obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter isBC).card)
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this j₂ hj₂ j₁ hj₁ hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2' := (Finset.mem_filter.mp hj₂).2
    obtain ⟨b₂, hb₂_mem, hb₂_gt⟩ := hBC_hasB j₂ h2'
    have hb₂_le : ce.v b₂ ≤ 1 / 2 := by
      by_contra hbig; exact h2'.1 ⟨b₂, hb₂_mem, lt_of_not_ge hbig⟩
    have hb₂_not : ∀ r : Fin ce.n, r ≤ j₁ → b₂ ∉ ce.B r := fun r hri hcr ↦
      Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hri hlt))) hcr hb₂_mem
    have hrej := ce.ffd_reject_of_later hb₂_not
    -- In B j₁, one item is c₁ ≤ 1/3 < v b₂, so filter (v b₂ ≤ v ·) has ≤ 1 item (≤ 1/2)!
    obtain ⟨c₁, hc₁_mem, hc₁_le⟩ := h1.2.2
    have hfilt_sub : (ce.B j₁).filter (fun d ↦ ce.v b₂ ≤ ce.v d) ⊆ (ce.B j₁).erase c₁ := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_erase.mpr ⟨fun heq ↦ by subst heq; linarith, hd1⟩
    have hcard_e : ((ce.B j₁).erase c₁).card = 1 := by
      have := Finset.card_erase_add_one hc₁_mem; have := h1.2.1; omega
    obtain ⟨b₁, hb₁_eq⟩ := Finset.card_eq_one.mp hcard_e
    have hb₁_mem : b₁ ∈ ce.B j₁ := Finset.mem_of_mem_erase (hb₁_eq ▸ Finset.mem_singleton_self b₁)
    have hb₁_le : ce.v b₁ ≤ 1 / 2 := by
      by_contra hbig; exact h1.1 ⟨b₁, hb₁_mem, lt_of_not_ge hbig⟩
    have hcost_f : bundleCost ce.v ((ce.B j₁).filter fun d ↦ ce.v b₂ ≤ ce.v d) ≤ 1 / 2 := by
      calc bundleCost ce.v ((ce.B j₁).filter fun d ↦ ce.v b₂ ≤ ce.v d)
          ≤ bundleCost ce.v ((ce.B j₁).erase c₁) := bundleCost_mono ce.hv.nonneg hfilt_sub
        _ = ce.v b₁ := by rw [hb₁_eq, bundleCost_singleton]
        _ ≤ 1 / 2 := hb₁_le
    linarith
  -- Count A-items = A-bins in FFD = A-bins in OPT.
  let kA_F := (Finset.univ.filter fun j : Fin ce.n ↦ hasA (ce.B j)).card
  let kA_O := (Finset.univ.filter fun k : Fin ce.d ↦ hasA (ce.O.bundle k)).card
  have hkA_eq : kA_F = kA_O := by
    have hA_tot_F : ∑ c : Fin ce.m, (if (1 / 2 : ℝ) < ce.v c then (1 : ℕ) else 0) = kA_F := by
      rw [ce.sum_univ_eq_sum_B]
      have hx_notA : ¬ ((1 / 2 : ℝ) < ce.v ce.x) := by linarith
      simp only [hx_notA, ↓reduceIte, zero_add, kA_F]
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hle := hA_card1 (ce.B j) (ce.B_cost_le j)
      rw [Finset.sum_boole, Nat.cast_id]
      split_ifs with h
      · obtain ⟨a, ha, hva⟩ := h
        have hpos : 0 < ((ce.B j).filter fun c ↦ (1 / 2 : ℝ) < ce.v c).card :=
          Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hva⟩⟩
        omega
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc hvc; exact h ⟨c, hc, hvc⟩
    have hA_tot_O : ∑ c : Fin ce.m, (if (1 / 2 : ℝ) < ce.v c then (1 : ℕ) else 0) = kA_O := by
      rw [ce.sum_univ_eq_sum_O]
      simp only [kA_O, Finset.card_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hle := hA_card1 (ce.O.bundle k) (ce.hO_cost k)
      rw [Finset.sum_boole, Nat.cast_id]
      split_ifs with h
      · obtain ⟨a, ha, hva⟩ := h
        have hpos : 0 < ((ce.O.bundle k).filter fun c ↦ (1 / 2 : ℝ) < ce.v c).card :=
          Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hva⟩⟩
        omega
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc hvc; exact h ⟨c, hc, hvc⟩
    omega
  let kBB := (Finset.univ.filter isBB).card
  let kBC := (Finset.univ.filter isBC).card
  let d2 := (Finset.univ.filter fun k : Fin ce.d ↦ ¬ hasA (ce.O.bundle k) ∧
    (ce.O.bundle k).card = 2).card
  -- Lower bound on m from FFD: m ≥ 3*n + 1 - kA_F - kBB - kBC.
  have hm_ge : 3 * ce.n + 1 ≤ ce.m + kA_F + kBB + kBC := by
    have h1 := ce.sum_univ_eq_sum_B (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    have hper : ∀ j : Fin ce.n,
        3 ≤ (ce.B j).card + (if hasA (ce.B j) then 1 else 0) +
          (if isBB j then 1 else 0) + (if isBC j then 1 else 0) := by
      intro j
      have h2 := ce.two_le_card_B j
      by_cases hA : hasA (ce.B j)
      · simp [hA]; omega
      · by_cases h3 : 3 ≤ (ce.B j).card
        · omega
        · have hc2 : (ce.B j).card = 2 := by omega
          by_cases hall : ∀ c ∈ ce.B j, (1 / 3 : ℝ) < ce.v c
          · have : isBB j := ⟨hA, hc2, hall⟩
            simp [hA, this]; omega
          · push Not at hall
            have : isBC j := ⟨hA, hc2, hall⟩
            simp [hA, this]; omega
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hper j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_boole, Nat.cast_id] at hsum
    change _ ≤ _ + kA_F + kBB + kBC at hsum
    omega
  -- Upper bound on m from OPT: m + kA_O + d2 ≤ 3 * d.
  have hm_le : ce.m + kA_O + d2 ≤ 3 * ce.d := by
    have h1 := ce.sum_univ_eq_sum_O (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    have hper : ∀ k : Fin ce.d,
        (ce.O.bundle k).card + (if hasA (ce.O.bundle k) then 1 else 0) +
          (if ¬ hasA (ce.O.bundle k) ∧ (ce.O.bundle k).card = 2 then 1 else 0) ≤ 3 := by
      intro k
      have h3 := hO_le3 k
      by_cases hA : hasA (ce.O.bundle k)
      · have h2 := hA_bin_card2 (ce.O.bundle k) (ce.hO_cost k) hA
        simp [hA]; omega
      · by_cases hc2 : (ce.O.bundle k).card = 2
        · simp [hA, hc2]
        · simp [hA, hc2]; omega
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hper k
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_boole, Nat.cast_id] at hsum
    omega
  -- If kBB = 0, then 3*n + 1 ≤ 3*d + kBC ≤ 3*d + 1, contradicting d < n!
  by_cases hBB0 : kBB = 0
  · have := ce.d_lt_n; omega
  · -- kBB ≥ 1: take last BB bin j* = {p, q} (v p ≥ v q, v p > (1 - v x)/2).
    have hBB_ne : (Finset.univ.filter isBB).Nonempty := Finset.card_pos.mp (by omega)
    let jstar : Fin ce.n := (Finset.univ.filter isBB).max' hBB_ne
    have hjstar_BB : isBB jstar := (Finset.mem_filter.mp (Finset.max'_mem _ hBB_ne)).2
    have hjstar_max : ∀ j : Fin ce.n, isBB j → j ≤ jstar := fun j hj ↦
      Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    obtain ⟨p₁, p₂, hpne, hBstar⟩ := Finset.card_eq_two.mp hjstar_BB.2.1
    have hp_exists : ∃ p ∈ ce.B jstar, (1 - ce.v ce.x) / 2 < ce.v p ∧
        ∀ u ∈ ce.B jstar, ce.v u ≤ ce.v p := by
      have hsum : ce.v p₁ + ce.v p₂ = bundleCost ce.v (ce.B jstar) := by
        rw [hBstar, bundleCost_insert _ (by simp [hpne]), bundleCost_singleton]
      have hgt_s := ce.B_cost_gt jstar
      rcases le_total (ce.v p₁) (ce.v p₂) with hle | hle
      · refine ⟨p₂, hBstar ▸ by simp, by linarith, fun u hu ↦ ?_⟩
        rw [hBstar] at hu; rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hle
        · exact le_of_eq (congrArg ce.v (Finset.mem_singleton.mp hu))
      · refine ⟨p₁, hBstar ▸ by simp, by linarith, fun u hu ↦ ?_⟩
        rw [hBstar] at hu; rcases Finset.mem_insert.mp hu with rfl | hu
        · exact le_rfl
        · exact (Finset.mem_singleton.mp hu) ▸ hle
    obtain ⟨p, hp_mem, hp_gt, _⟩ := hp_exists
    -- Define "big non-A" items: v p ≤ v c ≤ 1/2.
    let isBig : Fin ce.m → Prop := fun c ↦ ce.v p ≤ ce.v c ∧ ce.v c ≤ 1 / 2
    -- Every BB bin j < jstar has BOTH items ≥ v p!
    have hBB_earlier_big : ∀ j : Fin ce.n, isBB j → j < jstar →
        ∀ c ∈ ce.B j, isBig c := by
      intro j hj hlt c hc
      have hc_le : ce.v c ≤ 1 / 2 := by
        by_contra hbig; exact hj.1 ⟨c, hc, lt_of_not_ge hbig⟩
      refine ⟨?_, hc_le⟩
      by_contra hclt
      have hlt_p : ce.v c < ce.v p := lt_of_not_ge hclt
      -- When p was processed, B j only had items ≥ v p (at most 1 item, since c ∈ B j has v c < v
      -- p)!
      have hp_not : ∀ r : Fin ce.n, r ≤ j → p ∉ ce.B r := fun r hrj hpr ↦
        Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hrj hlt))) hpr hp_mem
      have hrej := ce.ffd_reject_of_later hp_not
      have hfilt_sub : (ce.B j).filter (fun d ↦ ce.v p ≤ ce.v d) ⊆ (ce.B j).erase c := by
        intro d hd
        obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_erase.mpr ⟨fun heq ↦ by subst heq; linarith, hd1⟩
      have hcard_e : ((ce.B j).erase c).card = 1 := by
        have := Finset.card_erase_add_one hc; have := hj.2.1; omega
      obtain ⟨b₁, hb₁_eq⟩ := Finset.card_eq_one.mp hcard_e
      have hb₁_mem : b₁ ∈ ce.B j := Finset.mem_of_mem_erase (hb₁_eq ▸ Finset.mem_singleton_self b₁)
      have hb₁_le : ce.v b₁ ≤ 1 / 2 := by
        by_contra hbig; exact hj.1 ⟨b₁, hb₁_mem, lt_of_not_ge hbig⟩
      have hp_le : ce.v p ≤ 1 / 2 := by
        by_contra hbig; exact hjstar_BB.1 ⟨p, hp_mem, lt_of_not_ge hbig⟩
      have hcost_f : bundleCost ce.v ((ce.B j).filter fun d ↦ ce.v p ≤ ce.v d) ≤ 1 / 2 := by
        calc bundleCost ce.v ((ce.B j).filter fun d ↦ ce.v p ≤ ce.v d)
            ≤ bundleCost ce.v ((ce.B j).erase c) := bundleCost_mono ce.hv.nonneg hfilt_sub
          _ = ce.v b₁ := by rw [hb₁_eq, bundleCost_singleton]
          _ ≤ 1 / 2 := hb₁_le
      linarith
    -- Every A-bin B j has j < jstar (since B j has an item > 1/2 ≥ v p).
    have hA_lt_jstar : ∀ j : Fin ce.n, hasA (ce.B j) → j < jstar := by
      intro j ⟨a, ha, hva⟩
      by_contra hge
      have hle : jstar ≤ j := le_of_not_gt hge
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hjstar_BB.1 ⟨a, ha, hva⟩
      · obtain ⟨b, hb, hba⟩ := ce.first_item_antitone hlt ha
        exact hjstar_BB.1 ⟨b, hb, by linarith⟩
    -- Let mAB = # of A-bins in FFD containing an isBig item.
    let mAB := (Finset.univ.filter fun j : Fin ce.n ↦
      hasA (ce.B j) ∧ ∃ c ∈ ce.B j, isBig c).card
    -- If an A-bin B j has NO isBig item, then its A-item a satisfies v a + v p > 1!
    have hA_noBig_gt : ∀ j : Fin ce.n, hasA (ce.B j) → (∀ c ∈ ce.B j, ¬ isBig c) →
        ∀ a ∈ ce.B j, (1 / 2 : ℝ) < ce.v a → 1 < ce.v a + ce.v p := by
      intro j hAj hno a ha hva
      have hlt := hA_lt_jstar j hAj
      have hp_not : ∀ r : Fin ce.n, r ≤ j → p ∉ ce.B r := fun r hrj hpr ↦
        Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hrj hlt))) hpr hp_mem
      have hrej := ce.ffd_reject_of_later hp_not
      have hfilt_sub : (ce.B j).filter (fun d ↦ ce.v p ≤ ce.v d) ⊆ {a} := by
        intro d hd
        obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
        rw [Finset.mem_singleton]
        by_contra hda
        have hdle : ce.v d ≤ 1 / 2 := by
          by_contra hdbig
          have hsub : ({a, d} : Finset (Fin ce.m)) ⊆ ce.B j := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu
            · exact ha
            · exact Finset.mem_singleton.mp hu ▸ hd1
          have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.B_cost_le j)
          rw [bundleCost_insert _ (by simp [Ne.symm hda]), bundleCost_singleton] at hle
          linarith
        exact hno d hd1 ⟨hd2, hdle⟩
      have hle := bundleCost_mono ce.hv.nonneg hfilt_sub
      rw [bundleCost_singleton] at hle
      linarith
    -- Lower bound on total isBig items from FFD: ≥ mAB + 2*kBB - 1.
    have hBig_ge : mAB + 2 * kBB - 1 ≤ (Finset.univ.filter isBig).card := by
      have h1 := ce.sum_univ_eq_sum_B (fun c ↦ if isBig c then (1 : ℕ) else 0)
      rw [Finset.sum_boole, Nat.cast_id] at h1
      have hper : ∀ j : Fin ce.n,
          (if hasA (ce.B j) ∧ ∃ c ∈ ce.B j, isBig c then 1 else 0) +
          (if isBB j ∧ j ≠ jstar then 2 else 0) +
          (if j = jstar then 1 else 0) ≤
          ∑ c ∈ ce.B j, (if isBig c then (1 : ℕ) else 0) := by
        intro j
        rw [Finset.sum_boole, Nat.cast_id]
        by_cases hA : hasA (ce.B j)
        · have hne_star : j ≠ jstar := ne_of_lt (hA_lt_jstar j hA)
          have hnotBB : ¬ isBB j := fun h ↦ h.1 hA
          simp only [hA, true_and, hnotBB, false_and, ↓reduceIte, hne_star, add_zero]
          split_ifs with h
          · obtain ⟨c, hc1, hc2⟩ := h
            exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc1, hc2⟩⟩
          · omega
        · by_cases hjeq : j = jstar
          · subst hjeq
            have hp_big : isBig p := ⟨le_rfl, by
              by_contra hbig; exact hjstar_BB.1 ⟨p, hp_mem, lt_of_not_ge hbig⟩⟩
            simp only [hA, false_and, ↓reduceIte, ne_eq, not_true_eq_false, and_false, zero_add]
            exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp_mem, hp_big⟩⟩
          · by_cases hBBj : isBB j
            · have hlt : j < jstar := lt_of_le_of_ne (hjstar_max j hBBj) hjeq
              have hall : (ce.B j).filter isBig = ce.B j :=
                Finset.filter_true_of_mem fun c hc ↦ hBB_earlier_big j hBBj hlt c hc
              simp only [hA, false_and, ↓reduceIte, hBBj, ne_eq, hjeq, not_false_eq_true,
                and_self, zero_add, add_zero, hall, hBBj.2.1, le_refl]
            · simp [hA, hBBj, hjeq]
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hper j
      simp only [Finset.sum_add_distrib] at hsum
      have hcard_er : (Finset.univ.filter fun j : Fin ce.n ↦ isBB j ∧
        j ≠ jstar).card = kBB - 1 := by
        have heq : (Finset.univ.filter fun j : Fin ce.n ↦ isBB j ∧ j ≠ jstar) =
            (Finset.univ.filter isBB).erase jstar := by
          ext j; simp [Finset.mem_erase, and_comm]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjstar_BB⟩)]
      have hstar_sum : ∑ j : Fin ce.n, (if j = jstar then (1 : ℕ) else 0) = 1 := by simp
      have h2_sum : ∑ j : Fin ce.n, (if isBB j ∧
        j ≠ jstar then (2 : ℕ) else 0) = 2 * (kBB - 1) := by
        rw [← Finset.sum_filter]
        simp [hcard_er, mul_comm]
      rw [h2_sum, hstar_sum] at hsum
      have hcard_mAB : ∑ j : Fin ce.n,
          (if hasA (ce.B j) ∧ ∃ c ∈ ce.B j, isBig c then (1 : ℕ) else 0) = mAB := by
        simp [mAB]
      rw [hcard_mAB] at hsum
      change (Finset.univ.filter isBig).card = _ at h1
      omega
    -- Upper bound on total isBig items from OPT:
    --   - At most mAB A-bins in OPT can hold an isBig item (since kA_F - mAB A-items satisfy v a +
    -- v p > 1!)
    --   - Every 3-item non-A OPT bin holds ≤ 1 isBig item (since 2*v p + v x > (1 - v x) + v x =
    -- 1!)
    --   - Every 2-item non-A OPT bin holds ≤ 2 isBig items.
    have hO_A_big_le : (Finset.univ.filter fun k : Fin ce.d ↦
        hasA (ce.O.bundle k) ∧ ∃ c ∈ ce.O.bundle k, isBig c).card ≤ mAB := by
      -- Count A-items `a` with `v a + v p ≤ 1`: in FFD each lies in an A-bin with an isBig item!
      let goodA : Fin ce.m → Prop := fun a ↦ (1 / 2 : ℝ) < ce.v a ∧ ce.v a + ce.v p ≤ 1
      have hF_ge : (Finset.univ.filter goodA).card ≤ mAB := by
        have h1 := ce.sum_univ_eq_sum_B (fun c ↦ if goodA c then (1 : ℕ) else 0)
        rw [Finset.sum_boole, Nat.cast_id] at h1
        have hx_ng : ¬ goodA ce.x := fun h ↦ by linarith [h.1]
        simp only [hx_ng, ↓reduceIte, zero_add] at h1
        rw [h1, show mAB = ∑ j : Fin ce.n,
            (if hasA (ce.B j) ∧ ∃ c ∈ ce.B j, isBig c then 1 else 0) by simp [mAB]]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Finset.sum_boole, Nat.cast_id]
        by_cases hg : ((ce.B j).filter goodA).Nonempty
        · obtain ⟨a, ha⟩ := hg
          obtain ⟨haB, hva, hle⟩ := Finset.mem_filter.mp ha
          have hA : hasA (ce.B j) := ⟨a, haB, hva⟩
          have hhasBig : ∃ c ∈ ce.B j, isBig c := by
            by_contra hno
            push Not at hno
            linarith [hA_noBig_gt j hA hno a haB hva]
          simp only [hA, hhasBig, and_self, ↓reduceIte]
          have hsub : (ce.B j).filter goodA ⊆ (ce.B j).filter fun c ↦ (1 / 2 : ℝ) < ce.v c :=
            fun _ hc ↦ Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2.1⟩
          exact (Finset.card_le_card hsub).trans (hA_card1 (ce.B j) (ce.B_cost_le j))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hg, Finset.card_empty]
          exact Nat.zero_le _
      have hO_le : (Finset.univ.filter fun k : Fin ce.d ↦
          hasA (ce.O.bundle k) ∧ ∃ c ∈ ce.O.bundle k, isBig c).card ≤
          (Finset.univ.filter goodA).card := by
        have h1 := ce.sum_univ_eq_sum_O (fun c ↦ if goodA c then (1 : ℕ) else 0)
        rw [Finset.sum_boole, Nat.cast_id] at h1
        rw [h1, Finset.card_filter]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Finset.sum_boole, Nat.cast_id]
        split_ifs with h
        · obtain ⟨⟨a, haO, hva⟩, ⟨c, hcO, hcp, hcle⟩⟩ := h
          have hac : a ≠ c := fun heq ↦ by subst heq; linarith
          have hsub : ({a, c} : Finset (Fin ce.m)) ⊆ ce.O.bundle k := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu
            · exact haO
            · exact Finset.mem_singleton.mp hu ▸ hcO
          have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.hO_cost k)
          rw [bundleCost_insert _ (by simp [hac]), bundleCost_singleton] at hle
          exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haO, hva, by linarith⟩⟩
        · exact Nat.zero_le _
      exact hO_le.trans hF_ge
    have hBig_le : (Finset.univ.filter isBig).card ≤ mAB + (ce.d - kA_O) + d2 := by
      have h1 := ce.sum_univ_eq_sum_O (fun c ↦ if isBig c then (1 : ℕ) else 0)
      rw [Finset.sum_boole, Nat.cast_id] at h1
      have hper : ∀ k : Fin ce.d,
          ∑ c ∈ ce.O.bundle k, (if isBig c then (1 : ℕ) else 0) ≤
          (if hasA (ce.O.bundle k) ∧ ∃ c ∈ ce.O.bundle k, isBig c then 1 else 0) +
          (if ¬ hasA (ce.O.bundle k) then 1 else 0) +
          (if ¬ hasA (ce.O.bundle k) ∧ (ce.O.bundle k).card = 2 then 1 else 0) := by
        intro k
        rw [Finset.sum_boole, Nat.cast_id]
        by_cases hA : hasA (ce.O.bundle k)
        · simp only [hA, true_and, not_true_eq_false, false_and, ↓reduceIte, add_zero]
          split_ifs with h
          · obtain ⟨a, haO, hva⟩ := hA
            have hc2 := hA_bin_card2 (ce.O.bundle k) (ce.hO_cost k) ⟨a, haO, hva⟩
            have hsub : ((ce.O.bundle k).filter fun x ↦ isBig x) ⊆ (ce.O.bundle k).erase a := by
              intro c hc
              obtain ⟨hcO, _, hcle⟩ := Finset.mem_filter.mp hc
              exact Finset.mem_erase.mpr ⟨fun heq ↦ by subst heq; linarith, hcO⟩
            have := Finset.card_erase_add_one haO
            have := Finset.card_le_card hsub
            omega
          · exact Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
              fun c hc hcb ↦ h ⟨c, hc, hcb⟩))
        · by_cases hc2 : (ce.O.bundle k).card = 2
          · simp only [hA, false_and, ↓reduceIte, not_false_eq_true, hc2, and_self, zero_add]
            exact (Finset.card_filter_le _ _).trans (by omega)
          · simp only [hA, false_and, ↓reduceIte, not_false_eq_true, hc2, and_false, zero_add,
              add_zero]
            have hc3 : (ce.O.bundle k).card = 3 := by
              have := ce.two_le_card_O k; have := hO_le3 k; omega
            by_contra h2
            obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ :=
              Finset.one_lt_card.mp (by omega : 1 < ((ce.O.bundle k).filter fun x ↦ isBig x).card)
            obtain ⟨hb₁O, hb₁p, _⟩ := Finset.mem_filter.mp hb₁
            obtain ⟨hb₂O, hb₂p, _⟩ := Finset.mem_filter.mp hb₂
            have hrem_ne : ((ce.O.bundle k).erase b₁ |>.erase b₂).Nonempty := by
              apply Finset.card_pos.mp
              have h1e := Finset.card_erase_add_one hb₁O
              have hb₂' : b₂ ∈ (ce.O.bundle k).erase b₁ := Finset.mem_erase.mpr ⟨hne.symm, hb₂O⟩
              have h2e := Finset.card_erase_add_one hb₂'
              omega
            obtain ⟨c₃, hc₃⟩ := hrem_ne
            have hc₃O : c₃ ∈ ce.O.bundle k := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc₃)
            have hc₃1 : c₃ ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc₃)).1
            have hc₃2 : c₃ ≠ b₂ := (Finset.mem_erase.mp hc₃).1
            have hsub : ({b₁, b₂, c₃} : Finset (Fin ce.m)) ⊆ ce.O.bundle k := by
              intro u hu
              rcases Finset.mem_insert.mp hu with rfl | hu
              · exact hb₁O
              · rcases Finset.mem_insert.mp hu with rfl | hu
                · exact hb₂O
                · exact Finset.mem_singleton.mp hu ▸ hc₃O
            have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.hO_cost k)
            rw [bundleCost_insert _ (by simp [hne, Ne.symm hc₃1]),
              bundleCost_insert _ (by simp [Ne.symm hc₃2]), bundleCost_singleton] at hle
            linarith [ce.hx_min c₃]
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hper k
      rw [← h1] at hsum
      simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
      change (Finset.univ.filter isBig).card ≤ _ at hsum
      have hcompl : (Finset.univ.filter fun k : Fin ce.d ↦ ¬ hasA (ce.O.bundle k)).card =
          ce.d - kA_O := by
        have := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin ce.d))) (p := fun k ↦ hasA (ce.O.bundle k))
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega
      omega
    -- Combine: 3*n + 1 ≤ m + kA + kBB + kBC, m + kA + d2 ≤ 3*d, kBC ≤ 1, 2*kBB - 1 ≤ d + d2
    -- => 6*n ≤ 7*d + 1, contradicting 11*d ≤ 9*n (with d ≥ 1)!
    have h67 : 6 * ce.n ≤ 7 * ce.d + 1 := by omega
    have hd_pos := ce.hd
    have h11 := ce.h11
    have hd_le3 : ce.d ≤ 3 := by omega
    rcases (show ce.d = 1 ∨ ce.d = 2 ∨ ce.d = 3 by omega) with h | h | h <;> omega

end MinBinPackingCE

end Papers.arxiv_2411_04391
