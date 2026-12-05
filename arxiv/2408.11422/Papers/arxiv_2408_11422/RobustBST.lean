module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyros Angelopoulos, Christoph Dürr, Alex
   Elenter, Georgii Melidi, "Scenario-Based Robust Optimization of Tree Structures",
   arXiv:2408.11422, https://arxiv.org/abs/2408.11422. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.OptimalBST
public import Papers.arxiv_2408_11422.BSTDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Binary Search Trees: Algorithm `R-bst`, Runtime Analysis, and Lower Bound

This module formalizes Algorithms 1 and 2,
Theorem 3, Theorem 4, and
Theorem 5 of Angelopoulos, Dürr, Elenter, and Melidi,
*"Scenario-Based Robust Optimization of Tree Structures"* (`arXiv:2408.11422`, Section 2.2).

## Main definitions

* `Papers.arxiv_2408_11422.minLevelTable`: `M(r) = min_s L^s_r` across `k` scenarios.
* `procedureA`, `rbstTree`, `rbstOfScenarios`: Algorithms 1 & 2, recursively splitting on the
  median minimum-level
  key in each interval `(i, j]`.
* `Papers.arxiv_2408_11422.SegNode`, `SegTree`, `SegTree.build`, `SegTree.query`,
  `rbstFastTree`, `rbstFastOps`: the `O(k n²)` implementation using Knuth's quadratic-time
  optimal BST dynamic program, position lists `P`, rank array `Q`, and a segment tree
  (`main.tex:295-299`).
* `Papers.arxiv_2408_11422.bstLowerBoundScenarios`: the `k` standard-basis adversarial
  scenarios on `k` keys (`main.tex:308-314`).

## Main results

* `rbstTree_isBST`: `R-bst` outputs a genuine binary search tree (`IsBST 0 n`).
* `rbst_level_le`, `rbst_competitive_ratio` (Theorem 3):
  `R-bst` achieves level `L_a ≤ ⌈log₂(k+1)⌉ * L^s_a` for every key and scenario, hence
  competitive ratio at most `⌈log₂(k+1)⌉`.
* `rbstFastTree_eq_rbstOfScenarios`, `rbstFastOps_le`, `knuthBST_scenarios_wordRAM_time`
  (Theorem 4): exact equivalence of the segment-tree
  implementation with `R-bst`, `O(k n²)` operational complexity bound (combining Knuth's
  `sum_knuth_window_le` and `O(log n)` segment-tree queries), and Word-RAM `O(k n²)` bound
  for the `k` Knuth optimal-BST computations.
* `rbst_lower_bound`, `rbst_lower_bound_tree` (Theorem 5): for every
  `k ≥ 1`, no BST achieves competitive ratio strictly less than `⌈log₂(k+1)⌉` on
  `bstLowerBoundScenarios k`.
-/

public section

namespace Papers.arxiv_2408_11422

open Finset
open Cslib.Algorithms.Lean.OptimalBST
open Cslib.DataStructure.SearchTree

/-! ## Algorithms 1 and 2 -/

/-- Minimum level `M(r) = min_{s ∈ Fin k} Ls s (r - 1)` for key `r ∈ {1, …, n}` (and `0`
outside `{1, …, n}`). -/
@[expose] def minLevelTable {k n : ℕ} (hk : 0 < k) (Ls : Fin k → Fin n → ℕ) (r : ℕ) : ℕ :=
  if h : 1 ≤ r ∧ r ≤ n then
    univ.inf' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hk))
      (fun s => Ls s ⟨r - 1, by omega⟩)
  else 0

/-- Minimum value of `M` on the nonempty interval `(i, j]` (and `0` when `j ≤ i`). -/
@[expose] def intervalMinVal (M : ℕ → ℕ) (i j : ℕ) : ℕ :=
  if h : i < j then (Ioc i j).inf' (nonempty_Ioc.2 h) M else 0

/-- Sorted ascending list of keys `r ∈ (i, j]` attaining `M r = intervalMinVal M i j`. -/
@[expose] def intervalMinList (M : ℕ → ℕ) (i j : ℕ) : List ℕ :=
  (List.range' (i + 1) (j - i)).filter fun r => M r == intervalMinVal M i j

/-- Median (or lower-median) key `m ∈ S` selected at line 7 of Algorithm 2: index `(|S| - 1) /
2` in the sorted list `S = intervalMinList M i j`. -/
@[expose] def medianMinKey (M : ℕ → ℕ) (i j : ℕ) : ℕ :=
  let S := intervalMinList M i j
  S.getD ((S.length - 1) / 2) (i + 1)

/-- Recursive procedure `A` (`\label{algorithm_A}`, `main.tex:252-271`) with explicit fuel `f`,
constructing a genuine `BinaryTree ℕ` on keys `(i, j]`. -/
@[expose] def procedureA (M : ℕ → ℕ) : ℕ → ℕ → ℕ → BinaryTree ℕ
  | 0, _, _ => .nil
  | f + 1, i, j =>
    if i < j then
      let m := medianMinKey M i j
      .node m (procedureA M f i (m - 1)) (procedureA M f m j)
    else .nil

/-- Output BST of Algorithm `R-bst` given per-scenario level vectors `Ls`. -/
@[expose] def rbstTree {k n : ℕ} (hk : 0 < k) (Ls : Fin k → Fin n → ℕ) : BinaryTree ℕ :=
  procedureA (minLevelTable hk Ls) n 0 n

/-- Output BST of Algorithm `R-bst` from `k` real frequency scenarios `F`,
using Knuth's optimal BST `optBSTTree (F s)` for each scenario `s`. -/
noncomputable def rbstOfScenarios {k n : ℕ} (hk : 0 < k) (F : Fin k → Fin n → ℝ) :
    BinaryTree ℕ :=
  rbstTree hk (fun s => bstLevelVec n (optBSTTree (F s)))

/-! ## Properties of `intervalMinList` and `medianMinKey` -/

private theorem range'_split (s a b : ℕ) :
    List.range' s (a + b) = List.range' s a ++ List.range' (s + a) b := by
  simp

private theorem range'_split_at {s n j : ℕ} (h1 : s ≤ j) (h2 : j < s + n) :
    List.range' s n =
      List.range' s (j - s) ++ j :: List.range' (j + 1) (s + n - (j + 1)) := by
  have hn : n = (j - s) + (1 + (s + n - (j + 1))) := by omega
  conv_lhs => rw [hn]
  rw [range'_split, range'_split]
  have hs1 : s + (j - s) = j := by omega
  rw [hs1]
  simp [List.range'_succ]

private theorem mem_intervalMinList {M : ℕ → ℕ} {i j r : ℕ} :
    r ∈ intervalMinList M i j ↔ i < r ∧ r ≤ j ∧ M r = intervalMinVal M i j := by
  simp only [intervalMinList, List.mem_filter, List.mem_range'_1, beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩

private theorem pairwise_lt_intervalMinList (M : ℕ → ℕ) (i j : ℕ) :
    (intervalMinList M i j).Pairwise (· < ·) := by
  unfold intervalMinList
  exact (List.pairwise_lt_range' (s := i + 1) (n := j - i)).filter _

private theorem intervalMinList_nonempty {M : ℕ → ℕ} {i j : ℕ} (h : i < j) :
    0 < (intervalMinList M i j).length := by
  obtain ⟨r, hr_mem, hr_eq⟩ := exists_mem_eq_inf' (nonempty_Ioc.2 h) M
  rw [mem_Ioc] at hr_mem
  have hmem : r ∈ intervalMinList M i j := by
    rw [mem_intervalMinList, intervalMinVal, dite_eq_left h]
    exact ⟨hr_mem.1, hr_mem.2, hr_eq.symm⟩
  exact List.length_pos_of_mem hmem

/-- `medianMinKey M i j` lies in `(i, j]` and attains `intervalMinVal M i j`, and splitting at
`m` leaves at most `|S| / 2` (equivalently `⌈(|S| - 1) / 2⌉`) elements of `S` strictly on each
side. -/
theorem medianMinKey_spec {M : ℕ → ℕ} {i j : ℕ} (h : i < j) :
    let m := medianMinKey M i j
    let S := intervalMinList M i j
    i < m ∧ m ≤ j ∧ M m = intervalMinVal M i j ∧
      (S.filter (· < m)).length ≤ S.length / 2 ∧
      (S.filter (m < ·)).length ≤ S.length / 2 := by
  dsimp only
  set S := intervalMinList M i j
  have hpos : 0 < S.length := intervalMinList_nonempty h
  set idx := (S.length - 1) / 2
  have hidx : idx < S.length := by omega
  have hm_eq : medianMinKey M i j = S[idx]'hidx := by
    simp only [medianMinKey, S, idx, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hidx, Option.getD_some]
  have hm_mem : S[idx]'hidx ∈ S := List.getElem_mem hidx
  have ⟨h1, h2, h3⟩ := mem_intervalMinList.1 hm_mem
  have hpw : S.Pairwise (· < ·) := pairwise_lt_intervalMinList M i j
  have hlt_iff : ∀ p : Fin S.length, S[p.1] < S[idx] ↔ p.1 < idx := fun p => by
    constructor
    · intro hlt
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
      · simp [heq] at hlt
      · exact absurd (List.pairwise_iff_getElem.1 hpw idx p.1 hidx p.2 hgt) (not_lt.2 hlt.le)
    · intro hlt
      exact List.pairwise_iff_getElem.1 hpw p.1 idx p.2 hidx hlt
  have hgt_iff : ∀ p : Fin S.length, S[idx] < S[p.1] ↔ idx < p.1 := fun p => by
    constructor
    · intro hgt
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with heq | hlt
      · simp [heq] at hgt
      · exact absurd (List.pairwise_iff_getElem.1 hpw p.1 idx p.2 hidx hlt) (not_lt.2 hgt.le)
    · intro hgt
      exact List.pairwise_iff_getElem.1 hpw idx p.1 hidx p.2 hgt
  have hlen_filter : ∀ (P : ℕ → Bool),
      (S.filter P).length = (univ.filter fun p : Fin S.length => P S[p.1] = true).card := by
    intro P
    have hmap : S = (List.finRange S.length).map (fun p : Fin S.length => S[p.1]) := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2; simp
    conv_lhs => rw [hmap]
    rw [List.filter_map, List.length_map]
    have hnd : (List.finRange S.length).Nodup := List.nodup_finRange S.length
    have hnd' := hnd.filter (P ∘ fun p : Fin S.length => S[p.1])
    rw [← List.toFinset_card_of_nodup hnd']
    congr 1
    ext p
    simp [Function.comp]
  have hleft : (S.filter (· < S[idx]'hidx)).length ≤ S.length / 2 := by
    rw [hlen_filter]
    have hsub : (univ.filter fun p : Fin S.length => decide (S[p.1] < S[idx]) = true) ⊆
        univ.filter fun p : Fin S.length => p.1 < idx := by
      intro p hp
      simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at hp ⊢
      exact (hlt_iff p).1 hp
    have hcard : (univ.filter fun p : Fin S.length => p.1 < idx).card ≤ idx := by
      calc (univ.filter fun p : Fin S.length => p.1 < idx).card
          ≤ (Finset.range idx).card :=
            Finset.card_le_card_of_injOn Fin.val
              (fun p hp => by simp only [mem_coe, mem_filter, mem_range] at hp ⊢; exact hp.2)
              (fun p _ q _ hpq => Fin.ext hpq)
        _ = idx := Finset.card_range idx
    exact (card_le_card hsub).trans (hcard.trans (by omega))
  have hright : (S.filter (S[idx]'hidx < ·)).length ≤ S.length / 2 := by
    rw [hlen_filter]
    have hsub : (univ.filter fun p : Fin S.length => decide (S[idx] < S[p.1]) = true) ⊆
        univ.filter fun p : Fin S.length => idx < p.1 := by
      intro p hp
      simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at hp ⊢
      exact (hgt_iff p).1 hp
    have hcard : (univ.filter fun p : Fin S.length => idx < p.1).card ≤ S.length - 1 - idx := by
      calc (univ.filter fun p : Fin S.length => idx < p.1).card
          ≤ (Finset.range (S.length - 1 - idx)).card :=
            Finset.card_le_card_of_injOn (fun p : Fin S.length => p.1 - (idx + 1))
              (fun p hp => by
                simp only [mem_coe, mem_filter, mem_range] at hp ⊢; omega)
              (fun p hp q hq hpq => by
                simp only [mem_coe, mem_filter] at hp hq
                dsimp only at hpq
                exact Fin.ext (by omega))
        _ = S.length - 1 - idx := Finset.card_range _
    exact (card_le_card hsub).trans (hcard.trans (by omega))
  rw [hm_eq]
  exact ⟨h1, h2, h3, hleft, hright⟩

/-- `procedureA` with sufficient fuel `j - i ≤ f` builds a valid `IsBST i j`. -/
theorem procedureA_isBST (M : ℕ → ℕ) :
    ∀ f i j, j - i ≤ f → i ≤ j → IsBST i j (procedureA M f i j) := by
  intro f
  induction f with
  | zero =>
    intro i j hf hij
    have heq : i = j := by omega
    subst heq
    exact .nil i
  | succ f ih =>
    intro i j hf hij
    simp only [procedureA]
    split_ifs with h
    · have ⟨h1, h2, _, _, _⟩ := medianMinKey_spec (M := M) h
      exact .node h1 h2 (ih i (medianMinKey M i j - 1) (by omega) (by omega))
        (ih (medianMinKey M i j) j (by omega) h2)
    · have heq : i = j := by omega
      subst heq
      exact .nil i

/-- `procedureA` is independent of fuel once `j - i ≤ f`. -/
theorem procedureA_fuel_congr (M : ℕ → ℕ) :
    ∀ f g i j, j - i ≤ f → j - i ≤ g → procedureA M f i j = procedureA M g i j := by
  intro f
  induction f with
  | zero =>
    intro g i j hf hg
    cases g with
    | zero => rfl
    | succ g => simp only [procedureA, ite_eq_right (by omega : ¬ i < j)]
  | succ f ih =>
    intro g i j hf hg
    cases g with
    | zero => simp only [procedureA, ite_eq_right (by omega : ¬ i < j)]
    | succ g =>
      simp only [procedureA]
      split_ifs with h
      · have ⟨h1, h2, _, _, _⟩ := medianMinKey_spec (M := M) h
        rw [ih g i (medianMinKey M i j - 1) (by omega) (by omega),
          ih g (medianMinKey M i j) j (by omega) (by omega)]
      · rfl

/-- Algorithm `R-bst` always outputs a genuine binary search tree on `1, …, n`. -/
theorem rbstTree_isBST {k n : ℕ} (hk : 0 < k) (Ls : Fin k → Fin n → ℕ) :
    IsBST 0 n (rbstTree hk Ls) :=
  procedureA_isBST _ n 0 n (by omega) (Nat.zero_le n)

/-! ## Theorem 3: Competitive Ratio `⌈log₂(k+1)⌉` -/

private theorem minLevelTable_le {k n : ℕ} (hk : 0 < k) (Ls : Fin k → Fin n → ℕ)
    (s : Fin k) (u : Fin n) :
    minLevelTable hk Ls (u.1 + 1) ≤ Ls s u := by
  have hb : 1 ≤ u.1 + 1 ∧ u.1 + 1 ≤ n := ⟨Nat.succ_pos _, u.2⟩
  rw [minLevelTable, dite_eq_left hb]
  have h := Finset.inf'_le (f := fun s' : Fin k => Ls s' ⟨u.1 + 1 - 1, by omega⟩) (mem_univ s)
  have heq : (⟨u.1 + 1 - 1, by omega⟩ : Fin n) = u := Fin.ext (Nat.add_sub_cancel u.1 1)
  rwa [heq] at h

/-- For each scenario `s`, a valid BST level vector `Ls s` can attain the minimum level `v` on
`(i, j]` at most once; hence `|intervalMinList M i j| ≤ k`. -/
private theorem length_intervalMinList_le {k n : ℕ} (hk : 0 < k) {Ls : Fin k → Fin n → ℕ}
    (hLs : ∀ s, IsBSTLevelVector (Ls s)) {i j : ℕ} (hj : j ≤ n) :
    (intervalMinList (minLevelTable hk Ls) i j).length ≤ k := by
  set M := minLevelTable hk Ls
  set S := intervalMinList M i j
  by_cases hlt : i < j
  · have hnd : S.Nodup := (pairwise_lt_intervalMinList M i j).nodup
    have hcard : S.length = S.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    rw [hcard]
    have hex_s : ∀ r ∈ S.toFinset, ∃ s : Fin k, ∃ h : 1 ≤ r ∧ r ≤ n,
        Ls s ⟨r - 1, by omega⟩ = intervalMinVal M i j := by
      intro r hr
      have hr' := mem_intervalMinList.1 (List.mem_toFinset.1 hr)
      have hr1 : 1 ≤ r := by omega
      have hr2 : r ≤ n := hr'.2.1.trans hj
      have hMr : M r = intervalMinVal M i j := hr'.2.2
      have hMr' : univ.inf' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hk))
          (fun s => Ls s ⟨r - 1, by omega⟩) = intervalMinVal M i j := by
        rw [show M r = minLevelTable hk Ls r from rfl, minLevelTable,
          dite_eq_left ⟨hr1, hr2⟩] at hMr
        exact hMr
      obtain ⟨s, _, hs_eq⟩ := exists_mem_eq_inf'
        (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hk))
        (fun s => Ls s ⟨r - 1, by omega⟩)
      exact ⟨s, ⟨hr1, hr2⟩, hs_eq.symm.trans hMr'⟩
    classical
    choose f hf using hex_s
    have hinj : Set.InjOn (fun r => if hr : r ∈ S.toFinset then f r hr else ⟨0, hk⟩)
        (S.toFinset : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      rw [mem_coe] at hr₁ hr₂
      simp only [dite_eq_left hr₁, dite_eq_left hr₂] at heq
      by_contra hne
      obtain ⟨⟨hr1a, hr1b⟩, h1⟩ := hf r₁ hr₁
      obtain ⟨⟨hr2a, hr2b⟩, h2⟩ := hf r₂ hr₂
      rw [heq] at h1
      have hr1_mem := mem_intervalMinList.1 (List.mem_toFinset.1 hr₁)
      have hr2_mem := mem_intervalMinList.1 (List.mem_toFinset.1 hr₂)
      have hmin_le : ∀ x, i < x → x ≤ j → intervalMinVal M i j ≤ M x := fun x hx1 hx2 => by
        rw [intervalMinVal, dite_eq_left hlt]
        exact Finset.inf'_le M (mem_Ioc.2 ⟨hx1, hx2⟩)
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · obtain ⟨u, hu1, hu2, hult⟩ := (hLs (f r₂ hr₂)).sep
          (i := ⟨r₁ - 1, by omega⟩) (j := ⟨r₂ - 1, by omega⟩)
          (by simp [Fin.lt_def]; omega) (h1.trans h2.symm)
        have hMu : M (u.1 + 1) ≤ Ls (f r₂ hr₂) u := minLevelTable_le hk Ls (f r₂ hr₂) u
        have hge := hmin_le (u.1 + 1) (by simp [Fin.lt_def] at hu1; omega)
          (by simp [Fin.lt_def] at hu2; omega)
        omega
      · obtain ⟨u, hu1, hu2, hult⟩ := (hLs (f r₂ hr₂)).sep
          (i := ⟨r₂ - 1, by omega⟩) (j := ⟨r₁ - 1, by omega⟩)
          (by simp [Fin.lt_def]; omega) (h2.trans h1.symm)
        have hMu : M (u.1 + 1) ≤ Ls (f r₂ hr₂) u := minLevelTable_le hk Ls (f r₂ hr₂) u
        have hge := hmin_le (u.1 + 1) (by simp [Fin.lt_def] at hu1; omega)
          (by simp [Fin.lt_def] at hu2; omega)
        omega
    calc S.toFinset.card
        ≤ (univ : Finset (Fin k)).card :=
          Finset.card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj
      _ = k := Fintype.card_fin k
  · have : j - i = 0 := by omega
    simp [S, intervalMinList, this]

/-- Core inductive invariant of Theorem 3 (`main.tex:278-285`): at every call `procedureA M f i j`
at depth offset `d` (so root is placed at level `ℓ = d + 1`), if `d + 1 ≤ R * v` and
`|S| < 2 ^ (R * v - d)`, then every key `x ∈ (i, j]` gets level `d + searchVisits x t ≤ R * M x`. -/
private theorem procedureA_level_bound {k n : ℕ} (hk : 0 < k) {Ls : Fin k → Fin n → ℕ}
    (hLs : ∀ s, IsBSTLevelVector (Ls s)) :
    let M := minLevelTable hk Ls
    let R := Nat.clog 2 (k + 1)
    ∀ f i j d, j - i ≤ f → i ≤ j → j ≤ n →
      (i < j →
        d + 1 ≤ R * intervalMinVal M i j ∧
        (intervalMinList M i j).length < 2 ^ (R * intervalMinVal M i j - d)) →
      ∀ x, i < x → x ≤ j → d + searchVisits x (procedureA M f i j) ≤ R * M x := by
  dsimp only
  set M := minLevelTable hk Ls
  set R := Nat.clog 2 (k + 1)
  have hR_pos : 1 ≤ R := Nat.clog_pos (by omega) (by omega)
  have hpowR : k + 1 ≤ 2 ^ R := Nat.le_pow_clog (by omega) (k + 1)
  intro f
  induction f with
  | zero =>
    intro i j d hf hij hjn _ x hx1 hx2; omega
  | succ f ih =>
    intro i j d hf hij hjn hinv x hx1 hx2
    have hlt : i < j := by omega
    obtain ⟨hlev, hcard⟩ := hinv hlt
    have ⟨hm1, hm2, hm_val, hleft_sz, hright_sz⟩ := medianMinKey_spec (M := M) hlt
    set m := medianMinKey M i j
    set v := intervalMinVal M i j
    have hchild_inv : ∀ i' j', i ≤ i' → i' < j' → j' ≤ j →
        (∀ r, r ∈ intervalMinList M i' j' → intervalMinVal M i' j' = v →
          r ∈ (intervalMinList M i j).filter (fun u => i' < u ∧ u ≤ j')) →
        ((intervalMinList M i j).filter (fun u => i' < u ∧ u ≤ j')).length ≤
          (intervalMinList M i j).length / 2 →
        d + 1 + 1 ≤ R * intervalMinVal M i' j' ∧
          (intervalMinList M i' j').length < 2 ^ (R * intervalMinVal M i' j' - (d + 1)) := by
      intro i' j' hi' hlt' hj' hsub_eq hhalf
      have hv_le : v ≤ intervalMinVal M i' j' := by
        rw [intervalMinVal, dite_eq_left hlt']
        obtain ⟨r, hr_mem, hr_eq⟩ := exists_mem_eq_inf' (nonempty_Ioc.2 hlt') M
        rw [hr_eq]
        rw [mem_Ioc] at hr_mem
        rw [show v = intervalMinVal M i j from rfl, intervalMinVal, dite_eq_left hlt]
        exact Finset.inf'_le M (mem_Ioc.2 ⟨by omega, by omega⟩)
      by_cases hv_eq : intervalMinVal M i' j' = v
      · have hS'_le : (intervalMinList M i' j').length ≤ (intervalMinList M i j).length / 2 := by
          have hnd1 := (pairwise_lt_intervalMinList M i' j').nodup
          have hnd2 := ((pairwise_lt_intervalMinList M i j).filter
            (fun u => decide (i' < u ∧ u ≤ j'))).nodup
          rw [← List.toFinset_card_of_nodup hnd1]
          calc (intervalMinList M i' j').toFinset.card
              ≤ ((intervalMinList M i j).filter fun u => i' < u ∧ u ≤ j').toFinset.card :=
                Finset.card_le_card (fun u hu => by
                  rw [List.mem_toFinset] at hu ⊢; exact hsub_eq u hu hv_eq)
            _ = ((intervalMinList M i j).filter fun u => i' < u ∧ u ≤ j').length :=
                List.toFinset_card_of_nodup hnd2
            _ ≤ (intervalMinList M i j).length / 2 := hhalf
        have hS'_pos : 0 < (intervalMinList M i' j').length := intervalMinList_nonempty hlt'
        have hS_ge2 : 2 ≤ (intervalMinList M i j).length := by omega
        have hdiff_ge2 : 2 ≤ R * v - d := by
          by_contra hlt2
          have hle1 : R * v - d ≤ 1 := by omega
          have hpow_le : 2 ^ (R * v - d) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle1
          omega
        rw [hv_eq]
        refine ⟨by omega, ?_⟩
        have hexp : R * v - d = (R * v - (d + 1)) + 1 := by omega
        rw [hexp, Nat.pow_succ] at hcard
        omega
      · have hv_gt : v + 1 ≤ intervalMinVal M i' j' := by omega
        have hRmul : R * v + R ≤ R * intervalMinVal M i' j' := by
          calc R * v + R = R * (v + 1) := by ring
            _ ≤ R * intervalMinVal M i' j' := Nat.mul_le_mul_left R hv_gt
        have hS'_le_k : (intervalMinList M i' j').length ≤ k :=
          length_intervalMinList_le hk hLs (by omega)
        have hpow_ge : 2 ^ R ≤ 2 ^ (R * intervalMinVal M i' j' - (d + 1)) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact ⟨by omega, by omega⟩
    simp only [procedureA, ite_eq_left hlt, searchVisits]
    change d + (1 + if x < m then searchVisits x (procedureA M f i (m - 1))
      else if m < x then searchVisits x (procedureA M f m j) else 0) ≤ R * M x
    by_cases hxm : x < m
    · rw [ite_eq_left hxm]
      have hleft_inv := hchild_inv i (m - 1) le_rfl (by omega) (by omega)
        (fun r hr hv' => by
          rw [mem_intervalMinList] at hr
          rw [List.mem_filter, mem_intervalMinList]
          exact ⟨⟨hr.1, by omega, hr.2.2.trans hv'⟩, by simp; omega⟩)
        (by
          have hfeq : (intervalMinList M i j).filter (fun u => decide (i < u ∧ u ≤ m - 1)) =
              (intervalMinList M i j).filter (fun u => decide (u < m)) := by
            apply List.filter_congr
            intro u hu
            have hu' := mem_intervalMinList.1 hu
            simp only [decide_eq_decide]; omega
          simpa only [hfeq] using hleft_sz)
      have hrec := ih i (m - 1) (d + 1) (by omega) (by omega) (by omega)
        (fun _ => hleft_inv) x hx1 (by omega)
      omega
    · rw [ite_eq_right hxm]
      by_cases hmx : m < x
      · rw [ite_eq_left hmx]
        have hright_inv := hchild_inv m j (by omega) (by omega) le_rfl
          (fun r hr hv' => by
            rw [mem_intervalMinList] at hr
            rw [List.mem_filter, mem_intervalMinList]
            exact ⟨⟨by omega, hr.2.1, hr.2.2.trans hv'⟩, by simp; omega⟩)
          (by
            have hfeq : (intervalMinList M i j).filter (fun u => decide (m < u ∧ u ≤ j)) =
                (intervalMinList M i j).filter (fun u => decide (m < u)) := by
              apply List.filter_congr
              intro u hu
              have hu' := mem_intervalMinList.1 hu
              simp only [decide_eq_decide]; omega
            simpa only [hfeq] using hright_sz)
        have hrec := ih m j (d + 1) (by omega) (by omega) hjn
          (fun _ => hright_inv) x hmx hx2
        omega
      · rw [ite_eq_right hmx]
        have hxeq : x = m := by omega
        subst hxeq
        rw [hm_val]; omega

/-- **Theorem 3 (pointwise level bound)** (`\label{th:alg.bst.ratio}`, `main.tex:275-285`):
for every key `a` and every scenario `s`, the level assigned by `R-bst` satisfies
`L_a ≤ ⌈log₂(k + 1)⌉ * L^s_a`. -/
theorem rbst_level_le {k n : ℕ} (hk : 0 < k) {Ls : Fin k → Fin n → ℕ}
    (hLs : ∀ s, IsBSTLevelVector (Ls s)) (a : Fin n) (s : Fin k) :
    bstLevelVec n (rbstTree hk Ls) a ≤ Nat.clog 2 (k + 1) * Ls s a := by
  set M := minLevelTable hk Ls
  set R := Nat.clog 2 (k + 1)
  have hR_pos : 1 ≤ R := Nat.clog_pos (by omega) (by omega)
  have hpowR : k + 1 ≤ 2 ^ R := Nat.le_pow_clog (by omega) (k + 1)
  have hbound := procedureA_level_bound hk hLs n 0 n 0 (by omega) (Nat.zero_le n) le_rfl
    (fun hlt => by
      have hv_pos : 1 ≤ intervalMinVal M 0 n := by
        rw [intervalMinVal, dite_eq_left hlt]
        obtain ⟨r, hr_mem, hr_eq⟩ := exists_mem_eq_inf' (nonempty_Ioc.2 hlt) M
        rw [hr_eq]
        rw [mem_Ioc] at hr_mem
        have hb : 1 ≤ r ∧ r ≤ n := ⟨by omega, hr_mem.2⟩
        rw [show M r = univ.inf' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hk))
            (fun s => Ls s ⟨r - 1, by omega⟩) from by simp [M, minLevelTable, dite_eq_left hb]]
        obtain ⟨s0, _, hs0⟩ := exists_mem_eq_inf'
          (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hk))
          (fun s => Ls s ⟨r - 1, by omega⟩)
        rw [hs0]
        exact ((hLs s0).bounds _).1
      have hRv : R ≤ R * intervalMinVal M 0 n := Nat.le_mul_of_pos_right R hv_pos
      have hcard : (intervalMinList M 0 n).length ≤ k := length_intervalMinList_le hk hLs le_rfl
      have hpow : 2 ^ R ≤ 2 ^ (R * intervalMinVal M 0 n - 0) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact ⟨by change 0 + 1 ≤ R * intervalMinVal M 0 n; omega,
        by change (intervalMinList M 0 n).length < 2 ^ (R * intervalMinVal M 0 n - 0); omega⟩)
    (a.1 + 1) (by omega) a.2
  have hMa : M (a.1 + 1) ≤ Ls s a := minLevelTable_le hk Ls s a
  have hstep : bstLevelVec n (rbstTree hk Ls) a ≤ R * M (a.1 + 1) := by
    simpa [bstLevelVec_eq_searchVisits, rbstTree, zero_add] using hbound
  exact hstep.trans (Nat.mul_le_mul_left R hMa)

/-- **Theorem 3** (`\label{th:alg.bst.ratio}`, `main.tex:275-277`): for every scenario `s`,
Algorithm `R-bst` constructs a BST of cost at most `⌈log₂(k + 1)⌉` times the optimal BST
cost for scenario `s`. -/
theorem rbst_competitive_ratio {k n : ℕ} (hk : 0 < k) {F : Fin k → Fin n → ℝ}
    (hF : ∀ s i, 0 ≤ F s i) (s : Fin k) :
    bstCost (bstLevelVec n (rbstOfScenarios hk F)) (F s) ≤
      (Nat.clog 2 (k + 1) : ℝ) * optBSTCost (F s) := by
  have hLs : ∀ t, IsBSTLevelVector (bstLevelVec n (optBSTTree (F t))) :=
    fun t => bstLevelVec_isBSTLevelVector (isBST_optBSTTree (F t))
  rw [← bstCost_optBSTTree (F s), bstCost_eq_sum, bstCost_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hlev : (bstLevelVec n (rbstOfScenarios hk F) a : ℝ) ≤
      (Nat.clog 2 (k + 1) : ℝ) * (bstLevelVec n (optBSTTree (F s)) a : ℝ) := by
    exact_mod_cast rbst_level_le hk hLs a s
  have := mul_le_mul_of_nonneg_right hlev (hF s a)
  linarith

/-- Competitive-ratio metric formulation of Theorem 3: when every
scenario has positive optimal cost, `bstCompetitiveRatio` of `R-bst` is at most
`⌈log₂(k + 1)⌉`. -/
theorem rbst_competitive_ratio_metric {k n : ℕ} (hk : 0 < k) {F : Fin k → Fin n → ℝ}
    (hF : ∀ s i, 0 ≤ F s i) (hopt : ∀ s, 0 < optBSTCost (F s)) :
    bstCompetitiveRatio hk (bstLevelVec n (rbstOfScenarios hk F)) F ≤
      (Nat.clog 2 (k + 1) : ℝ) := by
  rw [bstCompetitiveRatio_le_iff]
  intro s
  rw [div_le_iff₀ (hopt s)]
  exact rbst_competitive_ratio hk hF s

/-! ## Theorem 4: `O(k n²)` Implementation via Segment Tree -/

/-- Node payload of the segment tree in the proof of Theorem 4 (`main.tex:296-298`): stores
the minimum value `minVal` in the range along with the first and last ranks (`firstRank`,
`lastRank`) of occurrences of `minVal` in table `P[minVal]`. -/
@[ext] structure SegNode where
  /-- Minimum value of `M` over the covered interval. -/
  minVal : ℕ
  /-- Rank `Q[j]` of the first occurrence of `minVal` in the covered interval. -/
  firstRank : ℕ
  /-- Rank `Q[j]` of the last occurrence of `minVal` in the covered interval. -/
  lastRank : ℕ
  deriving DecidableEq, Repr

/-- Associative merge of two adjacent `SegNode`s (left interval followed by right interval). -/
@[expose] def SegNode.merge (a b : SegNode) : SegNode :=
  if a.minVal < b.minVal then a
  else if b.minVal < a.minVal then b
  else ⟨a.minVal, a.firstRank, b.lastRank⟩

/-- Binary segment tree over half-open intervals `(lo, hi]`. -/
inductive SegTree where
  /-- Leaf covering the single key `pos` (interval `(pos - 1, pos]`). -/
  | leaf (pos : ℕ) (val : SegNode) : SegTree
  /-- Internal node covering `(lo, hi]` split at `mid`. -/
  | branch (lo mid hi : ℕ) (val : SegNode) (left right : SegTree) : SegTree
  deriving Repr

/-- Root payload of a `SegTree`. -/
@[expose] def SegTree.payload : SegTree → SegNode
  | .leaf _ v => v
  | .branch _ _ _ v _ _ => v

/-- Number of nodes in a `SegTree` (exact build work). -/
@[expose] def SegTree.nodeCount : SegTree → ℕ
  | .leaf _ _ => 1
  | .branch _ _ _ _ l r => 1 + l.nodeCount + r.nodeCount

/-- Height of a `SegTree`. -/
@[expose] def SegTree.height : SegTree → ℕ
  | .leaf _ _ => 1
  | .branch _ _ _ _ l r => 1 + max l.height r.height

/-- Position list `P[v]` (`main.tex:296`): sorted ascending list of keys `j ∈ (0, n]` with
`M j = v`. -/
@[expose] def posTable (M : ℕ → ℕ) (n v : ℕ) : List ℕ :=
  (List.range' 1 n).filter fun j => M j == v

/-- Rank table `Q[j]` (`main.tex:296`): 0-indexed rank of `j` in `P[M j]`, i.e., number of keys
`x ∈ (0, j)` strictly before `j` with `M x = M j`. -/
@[expose] def rankTable (M : ℕ → ℕ) (j : ℕ) : ℕ :=
  ((List.range' 1 (j - 1)).filter fun x => M x == M j).length

/-- Build a balanced segment tree on `(lo, hi]` with explicit fuel `f`. -/
@[expose] def SegTree.buildAux (M Q : ℕ → ℕ) : ℕ → ℕ → ℕ → SegTree
  | 0, _, hi => .leaf hi ⟨M hi, Q hi, Q hi⟩
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then
      .leaf hi ⟨M hi, Q hi, Q hi⟩
    else
      let mid := (lo + hi) / 2
      let lt := SegTree.buildAux M Q f lo mid
      let rt := SegTree.buildAux M Q f mid hi
      .branch lo mid hi (SegNode.merge lt.payload rt.payload) lt rt

/-- Build the segment tree on `(0, n]`. -/
@[expose] def SegTree.build (M Q : ℕ → ℕ) (n : ℕ) : SegTree :=
  SegTree.buildAux M Q n 0 n

/-- Range query on `(ql, qr]` against a `SegTree` covering `(lo, hi]`. -/
@[expose] def SegTree.query : SegTree → ℕ → ℕ → Option SegNode
  | .leaf pos v, ql, qr => if ql < pos ∧ pos ≤ qr then some v else none
  | .branch lo _ hi v l r, ql, qr =>
    if qr ≤ ql ∨ qr ≤ lo ∨ hi ≤ ql then none
    else if ql ≤ lo ∧ hi ≤ qr then some v
    else
      match l.query ql qr, r.query ql qr with
      | none, b => b
      | a, none => a
      | some a, some b => some (SegNode.merge a b)

/-- Exact number of segment-tree nodes visited during `st.query ql qr`. -/
@[expose] def SegTree.queryVisits : SegTree → ℕ → ℕ → ℕ
  | .leaf _ _, _, _ => 1
  | .branch lo _ hi _ l r, ql, qr =>
    if qr ≤ ql ∨ qr ≤ lo ∨ hi ≤ ql then 1
    else if ql ≤ lo ∧ hi ≤ qr then 1
    else 1 + l.queryVisits ql qr + r.queryVisits ql qr

/-- On any nonempty `(i, j] ⊆ (0, n]`, `intervalMinList M i j` is a contiguous slice of
`posTable M n v` whose minimum and maximum `rankTable` values match its endpoints. -/
private theorem intervalMinList_eq_slice_posTable {M : ℕ → ℕ} {n i j : ℕ}
    (hlt : i < j) (hjn : j ≤ n) :
    let v := intervalMinVal M i j
    let S := intervalMinList M i j
    ∃ s e, s ≤ e ∧ e < (posTable M n v).length ∧
      S = ((posTable M n v).drop s).take (e - s + 1) ∧
      (∀ r ∈ S, s ≤ rankTable M r ∧ rankTable M r ≤ e) ∧
      (∃ r ∈ S, rankTable M r = s) ∧ (∃ r ∈ S, rankTable M r = e) := by
  dsimp only
  set v := intervalMinVal M i j
  set S := intervalMinList M i j
  have hsp : List.range' 1 n =
      List.range' 1 i ++ List.range' (i + 1) (j - i) ++ List.range' (j + 1) (n - j) := by
    have h1 : n = (i + (j - i)) + (n - j) := by omega
    conv_lhs => rw [h1]
    rw [range'_split, range'_split]
    have ha : 1 + i = i + 1 := by omega
    have hb : 1 + (i + (j - i)) = j + 1 := by omega
    rw [ha, hb]
  set P1 := (List.range' 1 i).filter fun x => M x == v
  set P3 := (List.range' (j + 1) (n - j)).filter fun x => M x == v
  have hS_def : S = (List.range' (i + 1) (j - i)).filter fun x => M x == v := rfl
  have hP_eq : posTable M n v = P1 ++ S ++ P3 := by
    simp only [posTable, hsp, List.filter_append, P1, hS_def, P3]
  have hS_pos : 0 < S.length := intervalMinList_nonempty hlt
  have hsplit_before : ∀ r, i < r →
      List.range' 1 (r - 1) = List.range' 1 i ++ List.range' (i + 1) (r - 1 - i) := by
    intro r hr
    have h1 : r - 1 = i + (r - 1 - i) := by omega
    conv_lhs => rw [h1]
    rw [range'_split]
    have h2 : 1 + i = i + 1 := by omega
    rw [h2]
  have hsub_at : ∀ r, i < r → r ≤ j →
      List.range' (i + 1) (j - i) =
        List.range' (i + 1) (r - 1 - i) ++ r :: List.range' (r + 1) (j - r) := by
    intro r hr1 hr2
    have h := range'_split_at (s := i + 1) (n := j - i) (j := r) (by omega) (by omega)
    have hlen1 : r - (i + 1) = r - 1 - i := by omega
    have hlen2 : i + 1 + (j - i) - (r + 1) = j - r := by omega
    rwa [hlen1, hlen2] at h
  refine ⟨P1.length, P1.length + S.length - 1, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP_eq, List.length_append, List.length_append]; omega
  · rw [hP_eq, List.append_assoc, List.drop_left,
      show P1.length + S.length - 1 - P1.length + 1 = S.length by omega, List.take_left]
  · intro r hr
    have hr' := mem_intervalMinList.1 hr
    have hMrv : M r = v := hr'.2.2
    have hrank_eq : rankTable M r =
        P1.length + ((List.range' (i + 1) (r - 1 - i)).filter fun x => M x == v).length := by
      simp only [rankTable, hMrv, hsplit_before r hr'.1, List.filter_append, List.length_append, P1]
    have hS_len : S.length =
        ((List.range' (i + 1) (r - 1 - i)).filter fun x => M x == v).length + 1 +
          ((List.range' (r + 1) (j - r)).filter fun x => M x == v).length := by
      rw [hS_def, hsub_at r hr'.1 hr'.2.1]
      simp only [List.filter_append, List.filter_cons, hMrv, beq_self_eq_true, ↓reduceIte,
        List.length_append, List.length_cons]
      omega
    omega
  · set r0 := S[0]'hS_pos
    refine ⟨r0, List.getElem_mem hS_pos, ?_⟩
    have h0 := mem_intervalMinList.1 (List.getElem_mem hS_pos)
    have hM0v : M r0 = v := h0.2.2
    have hemp : ((List.range' (i + 1) (r0 - 1 - i)).filter fun x => M x == v) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_range'_1] at hx
      simp only [beq_iff_eq]
      intro hMx
      have hxS : x ∈ S := mem_intervalMinList.2 ⟨by omega, by omega, hMx⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxS
      have hpw : S.Pairwise (· < ·) := pairwise_lt_intervalMinList M i j
      rcases eq_or_lt_of_le (Nat.zero_le idx) with h0' | hpos'
      · subst h0'; have : S[0]'hS_pos = r0 := rfl; omega
      · have hlt_pw : r0 < S[idx]'hidx := List.pairwise_iff_getElem.1 hpw 0 idx hS_pos hidx hpos'
        omega
    rw [rankTable, hM0v, hsplit_before r0 h0.1, List.filter_append, hemp, List.append_nil]
  · have hlast_idx : S.length - 1 < S.length := by omega
    set rlast := S[S.length - 1]'hlast_idx
    refine ⟨rlast, List.getElem_mem hlast_idx, ?_⟩
    have hL := mem_intervalMinList.1 (List.getElem_mem hlast_idx)
    have hMLv : M rlast = v := hL.2.2
    have hemp : ((List.range' (rlast + 1) (j - rlast)).filter fun x => M x == v) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_range'_1] at hx
      simp only [beq_iff_eq]
      intro hMx
      have hxS : x ∈ S := mem_intervalMinList.2 ⟨by omega, by omega, hMx⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxS
      have hpw : S.Pairwise (· < ·) := pairwise_lt_intervalMinList M i j
      rcases eq_or_lt_of_le (show idx ≤ S.length - 1 by omega) with heq | hlt'
      · have hval : S[idx]'hidx = rlast := by simp only [rlast]; congr 1
        omega
      · have hlt_pw : S[idx]'hidx < rlast :=
          List.pairwise_iff_getElem.1 hpw idx (S.length - 1) hidx hlast_idx hlt'
        omega
    have hS_len : S.length =
        ((List.range' (i + 1) (rlast - 1 - i)).filter fun x => M x == v).length + 1 := by
      have hfilt : S = ((List.range' (i + 1) (rlast - 1 - i)).filter fun x => M x == v) ++
          rlast :: ((List.range' (rlast + 1) (j - rlast)).filter fun x => M x == v) := by
        rw [hS_def, hsub_at rlast hL.1 hL.2.1]
        simp only [List.filter_append, List.filter_cons, hMLv, beq_self_eq_true, ↓reduceIte]
      rw [hfilt, hemp, List.length_append, List.length_cons, List.length_nil]
    have hrankL : rankTable M rlast =
        P1.length + ((List.range' (i + 1) (rlast - 1 - i)).filter fun x => M x == v).length := by
      simp only [rankTable, hMLv, hsplit_before rlast hL.1, List.filter_append,
        List.length_append, P1]
    omega

/-- Invariant for a well-formed segment tree covering `(lo, hi]`. -/
private def SegTree.WF (M : ℕ → ℕ) : ℕ → ℕ → SegTree → Prop
  | lo, hi, .leaf pos v =>
    hi = lo + 1 ∧ pos = hi ∧ v = ⟨M hi, rankTable M hi, rankTable M hi⟩
  | lo, hi, .branch lo' mid hi' v l r =>
    lo' = lo ∧ hi' = hi ∧ lo < mid ∧ mid < hi ∧
    v = SegNode.merge l.payload r.payload ∧
    l.WF M lo mid ∧ r.WF M mid hi

private theorem SegTree.buildAux_wf (M : ℕ → ℕ) :
    ∀ f lo hi, hi - lo ≤ f → lo < hi →
      (SegTree.buildAux M (rankTable M) f lo hi).WF M lo hi := by
  intro f
  induction f with
  | zero => intro lo hi hf hlt; omega
  | succ f ih =>
    intro lo hi hf hlt
    simp only [SegTree.buildAux]
    split_ifs with hbase
    · exact ⟨by omega, rfl, rfl⟩
    · set mid := (lo + hi) / 2
      exact ⟨rfl, rfl, by omega, by omega, rfl,
        ih lo mid (by omega) (by omega), ih mid hi (by omega) (by omega)⟩

private theorem SegTree.buildAux_nodeCount_le (M Q : ℕ → ℕ) :
    ∀ f lo hi, hi - lo ≤ f → lo < hi →
      (SegTree.buildAux M Q f lo hi).nodeCount ≤ 2 * (hi - lo) - 1 := by
  intro f
  induction f with
  | zero => intro lo hi hf hlt; omega
  | succ f ih =>
    intro lo hi hf hlt
    simp only [SegTree.buildAux]
    split_ifs with hbase
    · simp only [SegTree.nodeCount]; omega
    · simp only [SegTree.nodeCount]
      have hl := ih lo ((lo + hi) / 2) (by omega) (by omega)
      have hr := ih ((lo + hi) / 2) hi (by omega) (by omega)
      omega

private theorem SegTree.buildAux_height_le (M Q : ℕ → ℕ) :
    ∀ f lo hi, hi - lo ≤ f → lo < hi →
      (SegTree.buildAux M Q f lo hi).height ≤ Nat.clog 2 (hi - lo) + 1 := by
  intro f
  induction f with
  | zero => intro lo hi hf hlt; omega
  | succ f ih =>
    intro lo hi hf hlt
    simp only [SegTree.buildAux]
    split_ifs with hbase
    · simp only [SegTree.height]; omega
    · simp only [SegTree.height]
      set mid := (lo + hi) / 2
      have hclog : Nat.clog 2 (hi - lo) = Nat.clog 2 ((hi - lo + 1) / 2) + 1 :=
        Nat.clog_of_one_lt (by omega) (by omega)
      have hl := ih lo mid (by omega) (by omega)
      have hr := ih mid hi (by omega) (by omega)
      have hml : Nat.clog 2 (mid - lo) ≤ Nat.clog 2 ((hi - lo + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hmr : Nat.clog 2 (hi - mid) ≤ Nat.clog 2 ((hi - lo + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      omega

/-- Exact specification of a `SegNode` over a nonempty interval `(a, b]`. -/
private def SegNode.MatchesInterval (M : ℕ → ℕ) (a b : ℕ) (v : SegNode) : Prop :=
  v.minVal = intervalMinVal M a b ∧
  (∀ r, a < r → r ≤ b → M r = v.minVal → v.firstRank ≤ rankTable M r ∧ rankTable M r ≤ v.lastRank) ∧
  (∃ r, a < r ∧ r ≤ b ∧ M r = v.minVal ∧ rankTable M r = v.firstRank) ∧
  (∃ r, a < r ∧ r ≤ b ∧ M r = v.minVal ∧ rankTable M r = v.lastRank)

private theorem rankTable_mono_of_eq {M : ℕ → ℕ} {x y : ℕ} (h1 : 1 ≤ x) (hxy : x < y)
    (heq : M x = M y) : rankTable M x < rankTable M y := by
  have hsp : List.range' 1 (y - 1) =
      List.range' 1 (x - 1) ++ x :: List.range' (x + 1) (y - 1 - x) := by
    have h := range'_split_at (s := 1) (n := y - 1) (j := x) h1 (by omega)
    have hlen : 1 + (y - 1) - (x + 1) = y - 1 - x := by omega
    rwa [hlen] at h
  simp only [rankTable, ← heq, hsp, List.filter_append, List.filter_cons,
    beq_self_eq_true, ↓reduceIte, List.length_append, List.length_cons]
  omega

private theorem SegNode.matchesInterval_merge {M : ℕ → ℕ} {a m b : ℕ}
    (ham : a < m) (hmb : m < b) {va vb : SegNode}
    (ha : va.MatchesInterval M a m) (hb : vb.MatchesInterval M m b) :
    (SegNode.merge va vb).MatchesInterval M a b := by
  have hmin_eq : intervalMinVal M a b = min (intervalMinVal M a m) (intervalMinVal M m b) := by
    simp only [intervalMinVal, dite_eq_left (by omega : a < b), dite_eq_left ham, dite_eq_left hmb]
    apply le_antisymm
    · refine le_min (Finset.le_inf' _ _ fun x hx => Finset.inf'_le M ?_)
        (Finset.le_inf' _ _ fun x hx => Finset.inf'_le M ?_)
      · rw [mem_Ioc] at hx ⊢; exact ⟨hx.1, by omega⟩
      · rw [mem_Ioc] at hx ⊢; exact ⟨by omega, hx.2⟩
    · refine Finset.le_inf' _ _ fun x hx => ?_
      rw [mem_Ioc] at hx
      by_cases hxm : x ≤ m
      · exact (min_le_left _ _).trans (Finset.inf'_le M (mem_Ioc.2 ⟨hx.1, hxm⟩))
      · exact (min_le_right _ _).trans (Finset.inf'_le M (mem_Ioc.2 ⟨by omega, hx.2⟩))
  simp only [SegNode.merge]
  split_ifs with hlt hgt
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmin_eq, ← ha.1, ← hb.1, min_eq_left hlt.le]
    · intro r hr1 hr2 hMr
      by_cases hrm : r ≤ m
      · exact ha.2.1 r hr1 hrm hMr
      · exfalso
        have hge : intervalMinVal M m b ≤ M r := by
          rw [intervalMinVal, dite_eq_left hmb]; exact Finset.inf'_le M (mem_Ioc.2 ⟨by omega, hr2⟩)
        rw [← hb.1] at hge; omega
    · obtain ⟨r, h1, h2, h3, h4⟩ := ha.2.2.1; exact ⟨r, h1, by omega, h3, h4⟩
    · obtain ⟨r, h1, h2, h3, h4⟩ := ha.2.2.2; exact ⟨r, h1, by omega, h3, h4⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmin_eq, ← ha.1, ← hb.1, min_eq_right hgt.le]
    · intro r hr1 hr2 hMr
      by_cases hrm : m < r
      · exact hb.2.1 r hrm hr2 hMr
      · exfalso
        have hge : intervalMinVal M a m ≤ M r := by
          rw [intervalMinVal, dite_eq_left ham]; exact Finset.inf'_le M (mem_Ioc.2 ⟨hr1, by omega⟩)
        rw [← ha.1] at hge; omega
    · obtain ⟨r, h1, h2, h3, h4⟩ := hb.2.2.1; exact ⟨r, by omega, h2, h3, h4⟩
    · obtain ⟨r, h1, h2, h3, h4⟩ := hb.2.2.2; exact ⟨r, by omega, h2, h3, h4⟩
  · have heqv : va.minVal = vb.minVal := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hmin_eq, ← ha.1, ← hb.1, heqv, min_self]
    · intro r hr1 hr2 hMr
      change M r = va.minVal at hMr
      change va.firstRank ≤ rankTable M r ∧ rankTable M r ≤ vb.lastRank
      obtain ⟨rL, hrL1, hrL2, hrLM, hrLR⟩ := ha.2.2.1
      obtain ⟨rR, hrR1, hrR2, hrRM, hrRR⟩ := hb.2.2.2
      by_cases hrm : r ≤ m
      · have ⟨hl1, _⟩ := ha.2.1 r hr1 hrm hMr
        have hlt_r : rankTable M r < rankTable M rR :=
          rankTable_mono_of_eq (by omega) (by omega) (by omega)
        exact ⟨hl1, by omega⟩
      · have ⟨_, hr2'⟩ := hb.2.1 r (by omega) hr2 (hMr.trans heqv)
        have hlt_l : rankTable M rL < rankTable M r :=
          rankTable_mono_of_eq (by omega) (by omega) (hrLM.trans hMr.symm)
        exact ⟨by omega, hr2'⟩
    · obtain ⟨r, h1, h2, h3, h4⟩ := ha.2.2.1; exact ⟨r, h1, by omega, h3, h4⟩
    · obtain ⟨r, h1, h2, h3, h4⟩ := hb.2.2.2; exact ⟨r, by omega, h2, h3.trans heqv.symm, h4⟩

private theorem SegTree.payload_matches {M : ℕ → ℕ} {st : SegTree} {lo hi : ℕ}
    (hwf : st.WF M lo hi) : st.payload.MatchesInterval M lo hi := by
  induction st generalizing lo hi with
  | leaf pos v =>
    rcases hwf with ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [SegTree.payload, intervalMinVal, dite_eq_left (Nat.lt_succ_self lo)]
      apply le_antisymm
      · exact Finset.le_inf' _ _ fun x hx => by
          rw [mem_Ioc] at hx; rw [show x = lo + 1 by omega]
      · exact Finset.inf'_le M (mem_Ioc.2 ⟨Nat.lt_succ_self lo, le_rfl⟩)
    · intro r hr1 hr2 _
      have : r = lo + 1 := by omega
      subst this; exact ⟨le_rfl, le_rfl⟩
    · exact ⟨lo + 1, by omega, le_rfl, rfl, rfl⟩
    · exact ⟨lo + 1, by omega, le_rfl, rfl, rfl⟩
  | branch lo' mid hi' v l r ihl ihr =>
    rcases hwf with ⟨hlo, hhi, hlm, hmh, rfl, hwfl, hwfr⟩
    subst hlo; subst hhi
    exact SegNode.matchesInterval_merge hlm hmh (ihl hwfl) (ihr hwfr)

private theorem SegTree.query_spec {M : ℕ → ℕ} {st : SegTree} {lo hi ql qr : ℕ}
    (hwf : st.WF M lo hi) :
    if max lo ql < min hi qr then
      ∃ v, st.query ql qr = some v ∧ v.MatchesInterval M (max lo ql) (min hi qr)
    else st.query ql qr = none := by
  induction st generalizing lo hi with
  | leaf pos v =>
    rcases hwf with ⟨rfl, rfl, rfl⟩
    simp only [SegTree.query]
    by_cases h : max lo ql < min (lo + 1) qr
    · rw [ite_eq_left h, ite_eq_left (show ql < lo + 1 ∧ lo + 1 ≤ qr by omega)]
      refine ⟨_, rfl, ?_⟩
      have ha : max lo ql = lo := by omega
      have hb : min (lo + 1) qr = lo + 1 := by omega
      rw [ha, hb]
      exact SegTree.payload_matches (st := .leaf (lo + 1) _) ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_right h, ite_eq_right (show ¬ (ql < lo + 1 ∧ lo + 1 ≤ qr) by omega)]
  | branch lo' mid hi' v l r ihl ihr =>
    rcases hwf with ⟨hlo, hhi, hlm, hmh, rfl, hwfl, hwfr⟩
    subst hlo; subst hhi
    simp only [SegTree.query]
    by_cases hdisj : qr ≤ ql ∨ qr ≤ lo' ∨ hi' ≤ ql
    · rw [ite_eq_left hdisj, ite_eq_right (by omega : ¬ max lo' ql < min hi' qr)]
    · rw [ite_eq_right hdisj]
      have hne : max lo' ql < min hi' qr := by omega
      rw [ite_eq_left hne]
      by_cases hcov : ql ≤ lo' ∧ hi' ≤ qr
      · rw [ite_eq_left hcov]
        refine ⟨_, rfl, ?_⟩
        have ha : max lo' ql = lo' := by omega
        have hb : min hi' qr = hi' := by omega
        rw [ha, hb]
        exact SegTree.payload_matches (st := .branch lo' mid hi' _ l r)
          ⟨rfl, rfl, hlm, hmh, rfl, hwfl, hwfr⟩
      · rw [ite_eq_right hcov]
        have hl := ihl hwfl
        have hr := ihr hwfr
        by_cases hL : max lo' ql < min mid qr <;> by_cases hR : max mid ql < min hi' qr
        · rw [ite_eq_left hL] at hl; rw [ite_eq_left hR] at hr
          obtain ⟨vl, hvl, hml⟩ := hl
          obtain ⟨vr, hvr, hmr⟩ := hr
          rw [hvl, hvr]
          refine ⟨_, rfl, ?_⟩
          have h1' : min mid qr = mid := by omega
          have h2' : max mid ql = mid := by omega
          have h3' : max lo' ql < mid := by omega
          have h4' : mid < min hi' qr := by omega
          rw [h1'] at hml; rw [h2'] at hmr
          exact SegNode.matchesInterval_merge h3' h4' hml hmr
        · rw [ite_eq_left hL] at hl; rw [ite_eq_right hR] at hr
          obtain ⟨vl, hvl, hml⟩ := hl
          rw [hvl, hr]
          refine ⟨vl, rfl, ?_⟩
          have : min mid qr = min hi' qr := by omega
          rwa [← this]
        · rw [ite_eq_right hL] at hl; rw [ite_eq_left hR] at hr
          obtain ⟨vr, hvr, hmr⟩ := hr
          rw [hl, hvr]
          refine ⟨vr, rfl, ?_⟩
          have : max mid ql = max lo' ql := by omega
          rwa [← this]
        · omega

private theorem SegTree.queryVisits_eq_one_of_disjoint {M : ℕ → ℕ} {st : SegTree}
    {lo hi : ℕ} (ql qr : ℕ) (hwf : st.WF M lo hi) (hdisj : qr ≤ ql ∨ qr ≤ lo ∨ hi ≤ ql) :
    st.queryVisits ql qr = 1 := by
  cases st with
  | leaf _ _ => rfl
  | branch lo' mid' hi' _ l' r' =>
    rcases hwf with ⟨hlo, hhi, _, _, _, _, _⟩
    subst hlo; subst hhi
    simp [SegTree.queryVisits, hdisj]

private theorem SegTree.queryVisits_eq_one_of_covered {M : ℕ → ℕ} {st : SegTree}
    {lo hi : ℕ} (ql qr : ℕ) (hwf : st.WF M lo hi) (hcov : ql ≤ lo ∧ hi ≤ qr) :
    st.queryVisits ql qr = 1 := by
  cases st with
  | leaf _ _ => rfl
  | branch lo' mid' hi' _ l' r' =>
    rcases hwf with ⟨hlo, hhi, hlm, hmh, _, _, _⟩
    subst hlo; subst hhi
    simp [SegTree.queryVisits, show ¬ (qr ≤ ql ∨ qr ≤ lo' ∨ hi' ≤ ql) by omega, hcov]

/-- One-sided clamped query visits bound: when `ql ≤ lo` (or `hi ≤ qr`), `queryVisits` is at
most `2 * st.height`. -/
private theorem SegTree.queryVisits_le_one_sided {M : ℕ → ℕ} {st : SegTree} {lo hi : ℕ}
    (ql qr : ℕ) (hwf : st.WF M lo hi) (hside : ql ≤ lo ∨ hi ≤ qr) :
    st.queryVisits ql qr ≤ 2 * st.height := by
  induction st generalizing lo hi with
  | leaf pos v => simp [SegTree.queryVisits, SegTree.height]
  | branch lo' mid hi' v l r ihl ihr =>
    rcases hwf with ⟨hlo, hhi, hlm, hmh, _, hwfl, hwfr⟩
    subst hlo; subst hhi
    simp only [SegTree.queryVisits, SegTree.height]
    split_ifs with h1 h2
    · omega
    · omega
    · rcases hside with hql | hqr
      · by_cases hmid : qr ≤ mid
        · have hr1 := SegTree.queryVisits_eq_one_of_disjoint ql qr hwfr (Or.inr (Or.inl hmid))
          have hl := ihl hwfl (Or.inl hql)
          omega
        · have hl1 := SegTree.queryVisits_eq_one_of_covered ql qr hwfl ⟨hql, by omega⟩
          have hr := ihr hwfr (Or.inl (by omega))
          omega
      · by_cases hmid : mid ≤ ql
        · have hl1 := SegTree.queryVisits_eq_one_of_disjoint ql qr hwfl (Or.inr (Or.inr hmid))
          have hr := ihr hwfr (Or.inr hqr)
          omega
        · have hr1 := SegTree.queryVisits_eq_one_of_covered ql qr hwfr ⟨by omega, hqr⟩
          have hl := ihl hwfl (Or.inr (by omega))
          omega

/-- Textbook `O(log n)` segment-tree query bound: `st.queryVisits ql qr ≤ 4 * st.height`. -/
private theorem SegTree.queryVisits_le {M : ℕ → ℕ} {st : SegTree} {lo hi ql qr : ℕ}
    (hwf : st.WF M lo hi) :
    st.queryVisits ql qr ≤ 4 * st.height := by
  induction st generalizing lo hi with
  | leaf pos v => simp [SegTree.queryVisits, SegTree.height]
  | branch lo' mid hi' v l r ihl ihr =>
    rcases hwf with ⟨hlo, hhi, hlm, hmh, _, hwfl, hwfr⟩
    subst hlo; subst hhi
    simp only [SegTree.queryVisits, SegTree.height]
    split_ifs with h1 h2
    · omega
    · omega
    · by_cases hL : qr ≤ mid
      · have hr1 := SegTree.queryVisits_eq_one_of_disjoint ql qr hwfr (Or.inr (Or.inl hL))
        have hl := ihl hwfl
        omega
      · by_cases hR : mid ≤ ql
        · have hl1 := SegTree.queryVisits_eq_one_of_disjoint ql qr hwfl (Or.inr (Or.inr hR))
          have hr := ihr hwfr
          omega
        · have hl := SegTree.queryVisits_le_one_sided ql qr hwfl (Or.inr (by omega))
          have hr := SegTree.queryVisits_le_one_sided ql qr hwfr (Or.inl (by omega))
          omega

/-- Fast median selection via a single segment-tree query and `O(1)` lookup into `P[v]`
(`main.tex:298`). -/
@[expose] def fastMedianKey (P : ℕ → List ℕ) (st : SegTree) (i j : ℕ) : ℕ :=
  match st.query i j with
  | none => i + 1
  | some node => (P node.minVal).getD ((node.firstRank + node.lastRank) / 2) (i + 1)

/-- Segment-tree-accelerated recursive procedure `A` (`main.tex:296-298`), returning both the
constructed BST and the exact cumulative count of segment-tree query node visits. -/
@[expose] def procedureAFast (P : ℕ → List ℕ) (st : SegTree) :
    ℕ → ℕ → ℕ → BinaryTree ℕ × ℕ
  | 0, _, _ => (.nil, 0)
  | f + 1, i, j =>
    if i < j then
      let m := fastMedianKey P st i j
      let qv := st.queryVisits i j
      let (tl, vl) := procedureAFast P st f i (m - 1)
      let (tr, vr) := procedureAFast P st f m j
      (.node m tl tr, qv + vl + vr)
    else (.nil, 0)

/-- Exact equivalence between `fastMedianKey` and `medianMinKey` on every nonempty subinterval
`(i, j] ⊆ (0, n]`. -/
theorem fastMedianKey_eq_medianMinKey {M : ℕ → ℕ} {n i j : ℕ} (hlt : i < j) (hjn : j ≤ n) :
    fastMedianKey (posTable M n) (SegTree.build M (rankTable M) n) i j = medianMinKey M i j := by
  have hwf : (SegTree.build M (rankTable M) n).WF M 0 n :=
    SegTree.buildAux_wf M n 0 n (by omega) (by omega)
  have hq := SegTree.query_spec (ql := i) (qr := j) hwf
  have hmx : max 0 i = i := Nat.max_eq_right (Nat.zero_le i)
  have hmn : min n j = j := Nat.min_eq_right hjn
  rw [hmx, hmn, ite_eq_left hlt] at hq
  obtain ⟨node, hnode, hmatch⟩ := hq
  obtain ⟨s, e, hse, he_lt, hS_eq, hbounds, ⟨r1, hr1, hsr1⟩, ⟨r2, hr2, her2⟩⟩ :=
    intervalMinList_eq_slice_posTable (M := M) hlt hjn
  have hv : node.minVal = intervalMinVal M i j := hmatch.1
  have hs_eq : node.firstRank = s := by
    apply le_antisymm
    · have hr1' := mem_intervalMinList.1 hr1
      exact hsr1 ▸ (hmatch.2.1 r1 hr1'.1 hr1'.2.1 (hr1'.2.2.trans hv.symm)).1
    · obtain ⟨r, h1, h2, h3, h4⟩ := hmatch.2.2.1
      have hrS : r ∈ intervalMinList M i j := mem_intervalMinList.2 ⟨h1, h2, h3.trans hv⟩
      exact h4 ▸ (hbounds r hrS).1
  have he_eq : node.lastRank = e := by
    apply le_antisymm
    · obtain ⟨r, h1, h2, h3, h4⟩ := hmatch.2.2.2
      have hrS : r ∈ intervalMinList M i j := mem_intervalMinList.2 ⟨h1, h2, h3.trans hv⟩
      exact h4 ▸ (hbounds r hrS).2
    · have hr2' := mem_intervalMinList.1 hr2
      exact her2 ▸ (hmatch.2.1 r2 hr2'.1 hr2'.2.1 (hr2'.2.2.trans hv.symm)).2
  simp only [fastMedianKey, hnode, hv, hs_eq, he_eq, medianMinKey, hS_eq]
  set P := posTable M n (intervalMinVal M i j)
  have hlen_slice : ((P.drop s).take (e - s + 1)).length = e - s + 1 := by
    rw [List.length_take, List.length_drop]; omega
  have hidx1 : (s + e) / 2 < P.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx1, Option.getD_some,
    List.getD_eq_getElem?_getD, hlen_slice, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getElem_take, List.getElem_drop]
  congr 1; omega

/-- Exact functional equivalence and visit-count bound for `procedureAFast`. -/
theorem procedureAFast_spec {M : ℕ → ℕ} {n : ℕ} (hn : 0 < n) :
    let st := SegTree.build M (rankTable M) n
    ∀ f i j, j - i ≤ f → i ≤ j → j ≤ n →
      (procedureAFast (posTable M n) st f i j).1 = procedureA M f i j ∧
      (procedureAFast (posTable M n) st f i j).2 ≤ (j - i) * (4 * (Nat.clog 2 n + 1)) := by
  dsimp only
  set st := SegTree.build M (rankTable M) n
  have hwf : st.WF M 0 n := SegTree.buildAux_wf M n 0 n (by omega) hn
  have hht : st.height ≤ Nat.clog 2 n + 1 := by
    have h := SegTree.buildAux_height_le M (rankTable M) n 0 n (by omega) hn
    simpa [st, SegTree.build] using h
  intro f
  induction f with
  | zero =>
    intro i j hf hij _
    simp [procedureAFast, procedureA]
  | succ f ih =>
    intro i j hf hij hjn
    simp only [procedureAFast, procedureA]
    split_ifs with h
    · have hm_eq := fastMedianKey_eq_medianMinKey (M := M) (n := n) h hjn
      have ⟨hm1, hm2, _, _, _⟩ := medianMinKey_spec (M := M) h
      have hqv : st.queryVisits i j ≤ 4 * (Nat.clog 2 n + 1) :=
        (SegTree.queryVisits_le hwf).trans (Nat.mul_le_mul_left 4 hht)
      have ⟨hl_eq, hl_v⟩ := ih i (medianMinKey M i j - 1) (by omega) (by omega) (by omega)
      have ⟨hr_eq, hr_v⟩ := ih (medianMinKey M i j) j (by omega) hm2 hjn
      rw [hm_eq]
      refine ⟨by rw [hl_eq, hr_eq], ?_⟩
      have hsum : 1 + (medianMinKey M i j - 1 - i) + (j - medianMinKey M i j) = j - i := by omega
      nlinarith
    · exact ⟨rfl, Nat.zero_le _⟩

/-- Number of candidate-root evaluations performed by Knuth's `O(n²)` optimal-BST DP
(`Cslib.Algorithms.Lean.OptimalBST.knuthBST`) for one scenario on `n` keys. -/
noncomputable def knuthScanOps {n : ℕ} (F : Fin n → ℝ) : ℕ :=
  let w := bstIntervalWeight F
  ∑ d ∈ range n,
    ∑ i ∈ range (n + 1 - (d + 1)),
      ((Window.knuth : Window ℝ).hi (table w Window.knuth n d) i (i + (d + 1)) -
        (Window.knuth : Window ℝ).lo (table w Window.knuth n d) i (i + (d + 1)) + 1)

/-- `bstIntervalWeight F` satisfies `QuadrangleIneq` and `MonotoneOnIntervals` whenever `F ≥ 0`. -/
theorem bstIntervalWeight_knuth_valid {n : ℕ} {F : Fin n → ℝ} (hF : ∀ i, 0 ≤ F i) :
    QuadrangleIneq (bstIntervalWeight F) ∧ MonotoneOnIntervals (bstIntervalWeight F) := by
  have hp : ∀ k, 0 ≤ padFreq F k := padFreq_nonneg hF
  exact ⟨quadrangleIneq_knuthWeight (padFreq F) (fun _ => (0 : ℝ)),
    monotoneOnIntervals_knuthWeight hp (fun _ => le_rfl)⟩

/-- Knuth's DP performs at most `2 n²` candidate-root evaluations per scenario. -/
theorem knuthScanOps_le {n : ℕ} {F : Fin n → ℝ} (hF : ∀ i, 0 ≤ F i) :
    knuthScanOps F ≤ 2 * n ^ 2 := by
  obtain ⟨hqi, hmono⟩ := bstIntervalWeight_knuth_valid hF
  have hval := Window.valid_knuth hqi hmono n
  unfold knuthScanOps
  calc ∑ d ∈ range n, ∑ i ∈ range (n + 1 - (d + 1)), _
      ≤ ∑ _d ∈ range n, (2 * n) :=
        Finset.sum_le_sum fun d _ => sum_knuth_window_le hqi hmono (agrees_table hval d)
    _ = 2 * n ^ 2 := by simp [sq]; ring

/-- Full fast `R-bst` tree computed using `knuthBST` + segment tree (`main.tex:295-299`). -/
noncomputable def rbstFastTree {k n : ℕ} (hk : 0 < k) (F : Fin k → Fin n → ℝ) : BinaryTree ℕ :=
  let Ls := fun s => bstLevelVec n (knuthBST (bstIntervalWeight (F s)) n).tree
  let M := minLevelTable hk Ls
  let st := SegTree.build M (rankTable M) n
  (procedureAFast (posTable M n) st n 0 n).1

/-- Total operational work of fast `R-bst` (`main.tex:295-299`): Knuth's DP scans across `k`
scenarios + `k * n` tree-level extractions + `k * n` table-`M` comparisons + `n` table-`P/Q`
passes + segment-tree build nodes + total segment-tree query node visits. -/
noncomputable def rbstFastOps {k n : ℕ} (hk : 0 < k) (F : Fin k → Fin n → ℝ) : ℕ :=
  let Ls := fun s => bstLevelVec n (knuthBST (bstIntervalWeight (F s)) n).tree
  let M := minLevelTable hk Ls
  let st := SegTree.build M (rankTable M) n
  (∑ s : Fin k, knuthScanOps (F s)) + k * n + k * n + n + st.nodeCount +
    (procedureAFast (posTable M n) st n 0 n).2

/-- **Theorem 4 (functional equivalence)** (`\label{prop:runtime.rbst}`, `main.tex:290-299`):
the segment-tree + Knuth-DP implementation `rbstFastTree` outputs the exact same BST as
`rbstOfScenarios`. -/
theorem rbstFastTree_eq_rbstOfScenarios {k n : ℕ} (hk : 0 < k) {F : Fin k → Fin n → ℝ}
    (hF : ∀ s i, 0 ≤ F s i) :
    rbstFastTree hk F = rbstOfScenarios hk F := by
  have htrees : (fun s => bstLevelVec n (knuthBST (bstIntervalWeight (F s)) n).tree) =
      (fun s => bstLevelVec n (optBSTTree (F s))) := by
    funext s
    obtain ⟨hqi, hmono⟩ := bstIntervalWeight_knuth_valid (hF s)
    rw [knuthBST_eq hqi hmono, optBSTTree_eq_optTree]
  unfold rbstFastTree rbstOfScenarios rbstTree
  rw [htrees]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · exact (procedureAFast_spec hn n 0 n (by omega) (Nat.zero_le n) le_rfl).1

/-- **Theorem 4 (`O(k n²)` runtime bound)** (`\label{prop:runtime.rbst}`, `main.tex:290-299`):
the total operational cost `rbstFastOps` (Knuth DP scans, `M`/`P`/`Q` construction, segment
tree build, and all `n` segment-tree queries) is at most `12 * k * (n + 1) ^ 2`. -/
theorem rbstFastOps_le {k n : ℕ} (hk : 0 < k) {F : Fin k → Fin n → ℝ}
    (hF : ∀ s i, 0 ≤ F s i) :
    rbstFastOps hk F ≤ 12 * k * (n + 1) ^ 2 := by
  unfold rbstFastOps
  have hknuth : ∑ s : Fin k, knuthScanOps (F s) ≤ 2 * k * n ^ 2 := by
    calc ∑ s : Fin k, knuthScanOps (F s)
        ≤ ∑ _s : Fin k, (2 * n ^ 2) := Finset.sum_le_sum fun s _ => knuthScanOps_le (hF s)
      _ = 2 * k * n ^ 2 := by simp; ring
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [SegTree.build, SegTree.buildAux, SegTree.nodeCount, procedureAFast]
    nlinarith
  · set Ls := fun s => bstLevelVec n (knuthBST (bstIntervalWeight (F s)) n).tree
    set M := minLevelTable hk Ls
    have hbuild : (SegTree.build M (rankTable M) n).nodeCount ≤ 2 * n := by
      have h := SegTree.buildAux_nodeCount_le M (rankTable M) n 0 n (by omega) hn
      rw [SegTree.build]; omega
    have hq : (procedureAFast (posTable M n) (SegTree.build M (rankTable M) n) n 0 n).2 ≤
        n * (4 * (Nat.clog 2 n + 1)) := by
      simpa using (procedureAFast_spec (M := M) hn n 0 n (by omega) (Nat.zero_le n) le_rfl).2
    have hclog_le : Nat.clog 2 n ≤ n := by
      rw [Nat.clog_le_iff_le_pow (by omega)]
      exact Nat.lt_two_pow_self.le
    have hn_le_kn : n ≤ k * n := Nat.le_mul_of_pos_left n hk
    have hsq_le : n ^ 2 ≤ k * n ^ 2 := Nat.le_mul_of_pos_left (n ^ 2) hk
    nlinarith

/-- Word-RAM `O(k n²)` companion for the `k` Knuth optimal-BST subproblems in Theorem 4,
directly invoking
`Cslib.Algorithms.WordRAM.OptimalBST.executes_knuthBST`. -/
theorem knuthBST_scenarios_wordRAM_time {k w : ℕ}
    (Is : Fin k → Cslib.Algorithms.WordRAM.OptimalBST.OptimalBSTInstance)
    (hvalid : ∀ s, (Is s).IsKnuthValid)
    (hfit : ∀ s, (Is s).FitsWidth w)
    {n : ℕ} (hn : ∀ s, (Is s).numKeys = n) :
    ∃ steps : Fin k → ℕ,
      (∀ s, Cslib.WordRAM.Executes w Cslib.Algorithms.WordRAM.OptimalBST.knuthBSTProgram
        (.init (Is s).encode) (knuthBST (Is s).weightFn n).cost (steps s)) ∧
      (∑ s : Fin k, steps s) ≤ 58 * k * (n + 1) ^ 2 := by
  have hex : ∀ s : Fin k, ∃ t,
      Cslib.WordRAM.Executes w Cslib.Algorithms.WordRAM.OptimalBST.knuthBSTProgram
        (.init (Is s).encode) (knuthBST (Is s).weightFn n).cost t ∧
      t ≤ 58 * (n + 1) ^ 2 := fun s => by
    obtain ⟨t, ht1, ht2⟩ :=
      Cslib.Algorithms.WordRAM.OptimalBST.executes_knuthBST (hvalid s).1 (hvalid s).2 (hfit s)
    rw [hn s] at ht1 ht2
    exact ⟨t, ht1, ht2⟩
  classical
  choose steps hsteps using hex
  refine ⟨steps, fun s => (hsteps s).1, ?_⟩
  calc ∑ s : Fin k, steps s
      ≤ ∑ _s : Fin k, (58 * (n + 1) ^ 2) := Finset.sum_le_sum fun s _ => (hsteps s).2
    _ = 58 * k * (n + 1) ^ 2 := by simp; ring

/-! ## Theorem 5: Optimal Competitive-Ratio Lower Bound `⌈log₂(k+1)⌉` -/

/-- The `k` adversarial standard-basis scenarios on `n = k` keys (`main.tex:308-314`):
`F^s_i = 1` if `i = s`, and `0` otherwise. -/
@[expose] noncomputable def bstLowerBoundScenarios (k : ℕ) (s i : Fin k) : ℝ :=
  if i = s then 1 else 0

/-- For every standard-basis scenario `F^s`, the optimal BST cost is exactly `1`. -/
theorem optBSTCost_bstLowerBoundScenarios {k : ℕ} (s : Fin k) :
    optBSTCost (bstLowerBoundScenarios k s) = 1 := by
  have hF_nonneg : ∀ i, 0 ≤ bstLowerBoundScenarios k s i := fun i => by
    unfold bstLowerBoundScenarios; split_ifs <;> norm_num
  apply le_antisymm
  · let buildRightSpine : ∀ a b, a ≤ b → { t : BinaryTree ℕ // IsBST a b t } := fun a b hab => by
      induction h : b - a generalizing a b with
      | zero => exact ⟨.nil, (show a = b by omega) ▸ .nil a⟩
      | succ d ih =>
        obtain ⟨tr, htr⟩ := ih (a + 1) b (by omega) (by omega)
        exact ⟨.node (a + 1) .nil tr, .node (by omega) (by omega) (.nil a) htr⟩
    obtain ⟨tl, htl⟩ := buildRightSpine 0 s.1 (Nat.zero_le _)
    obtain ⟨tr, htr⟩ := buildRightSpine (s.1 + 1) k (by omega)
    have ht : IsBST 0 k (.node (s.1 + 1) tl tr) := .node (by omega) s.2 htl htr
    have hcost : bstCost (bstLevelVec k (.node (s.1 + 1) tl tr))
        (bstLowerBoundScenarios k s) = 1 := by
      rw [bstCost_eq_sum, Finset.sum_eq_single s]
      · simp [bstLowerBoundScenarios, bstLevelVec_eq_searchVisits, searchVisits]
      · intro i _ hne; simp [bstLowerBoundScenarios, hne]
      · intro h; exact absurd (mem_univ s) h
    rw [← hcost]
    exact optBSTCost_le_bstCost _ ht
  · have hsum := sum_le_optBSTCost hF_nonneg
    have h1 : ∑ i : Fin k, bstLowerBoundScenarios k s i = 1 := by
      rw [Finset.sum_eq_single s]
      · simp [bstLowerBoundScenarios]
      · intro i _ hne; simp [bstLowerBoundScenarios, hne]
      · intro h; exact absurd (mem_univ s) h
    linarith

/-- **Theorem 5** (`\label{prop.bst.lb}`, `main.tex:303-318`): for every `k ≥ 1`, on the `k`
scenarios `bstLowerBoundScenarios k` over `k` keys, every valid BST level vector `L` incurs
cost at least `⌈log₂(k + 1)⌉ * OPT(F^s)` in at least one scenario `s`. -/
theorem rbst_lower_bound {k : ℕ} (hk : 0 < k) :
    ∀ L : Fin k → ℕ, IsBSTLevelVector L →
      ∃ s : Fin k,
        (Nat.clog 2 (k + 1) : ℝ) * optBSTCost (bstLowerBoundScenarios k s) ≤
          bstCost L (bstLowerBoundScenarios k s) := by
  intro L hL
  set R := Nat.clog 2 (k + 1)
  have hR_pos : 1 ≤ R := Nat.clog_pos (by omega) (by omega)
  have hpow_lt : 2 ^ (R - 1) < k + 1 := Nat.pow_pred_clog_lt_self (b := 2) (x := k + 1) (by omega)
  have hcap := card_level_le_two_pow_sub_one hL (R - 1)
  have hne : ∃ s : Fin k, R ≤ L s := by
    by_contra hall
    push Not at hall
    have hfull : (univ.filter fun i : Fin k => L i ≤ R - 1) = univ := by
      ext i; simp only [mem_filter, mem_univ, true_and, iff_true]
      have := hall i; omega
    rw [hfull, card_univ, Fintype.card_fin] at hcap
    omega
  obtain ⟨s, hs⟩ := hne
  refine ⟨s, ?_⟩
  rw [optBSTCost_bstLowerBoundScenarios s, mul_one]
  have hcost : bstCost L (bstLowerBoundScenarios k s) = (L s : ℝ) := by
    rw [bstCost_eq_sum, Finset.sum_eq_single s]
    · simp [bstLowerBoundScenarios]
    · intro i _ hne'; simp [bstLowerBoundScenarios, hne']
    · intro h; exact absurd (mem_univ s) h
  rw [hcost]
  exact_mod_cast hs

/-- Genuine-tree corollary of Theorem 5: every genuine BST `IsBST 0 k t`
has competitive ratio at least `⌈log₂(k + 1)⌉` on `bstLowerBoundScenarios k`. -/
theorem rbst_lower_bound_tree {k : ℕ} (hk : 0 < k) {t : BinaryTree ℕ} (ht : IsBST 0 k t) :
    (Nat.clog 2 (k + 1) : ℝ) ≤
      bstCompetitiveRatio hk (bstLevelVec k t) (bstLowerBoundScenarios k) := by
  obtain ⟨s, hs⟩ := rbst_lower_bound hk (bstLevelVec k t) (bstLevelVec_isBSTLevelVector ht)
  rw [optBSTCost_bstLowerBoundScenarios s, mul_one] at hs
  calc (Nat.clog 2 (k + 1) : ℝ)
      ≤ bstCost (bstLevelVec k t) (bstLowerBoundScenarios k s) /
          optBSTCost (bstLowerBoundScenarios k s) := by
        rw [optBSTCost_bstLowerBoundScenarios s, div_one]; exact hs
    _ ≤ bstCompetitiveRatio hk (bstLevelVec k t) (bstLowerBoundScenarios k) :=
        le_bstCompetitiveRatio hk (bstLevelVec k t) (bstLowerBoundScenarios k) s

end Papers.arxiv_2408_11422
