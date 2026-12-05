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

public import Papers.arxiv_2408_11422.BSTDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dedicated Worst-Case Instances for Robust BSTs (Proposition 10)

This module formalizes Proposition 10 (`\label{prop:wlog}`, `main.tex:544-573`) of
Angelopoulos, Dürr, Elenter, and Melidi, *"Scenario-Based Robust Optimization of Tree
Structures"* (`arXiv:2408.11422`): without loss of generality, a worst-case instance for the
robust binary search tree problem (under worst-case cost, competitive ratio, or regret, and for
arbitrary `k ≥ 1` scenarios) satisfies that every key is *dedicated* to at most one scenario
(has positive frequency in at most one scenario).

Following the proof of Proposition 10 (`main.tex:549-573`), we implement two exact structural
tree operations on `BinaryTree ℕ` (`IsBST`):
1. `insertLeafBST k t` (inserting a zero-weight key `k` while shifting keys `≥ k` up by `1`,
   preserving `searchVisits` of every existing key identically), and
2. `contractLeftNil k t` / `contractRightNil k t` (removing the deeper of two adjacent split
   keys `i', i''` when its adjacent-facing child is `.nil`, shifting keys `> k` down by `1`
   without increasing any remaining key's `searchVisits`).

## Main definitions

* `IsDedicatedInstance`: predicate asserting every key has positive frequency in at most one
  scenario (`main.tex:545`).
* `bstSplitFreq`: splitting key `i` into adjacent keys `i', i''` isolating scenario `s0`
  (`main.tex:552-560`).

## Main results

* `bstSplit_optBSTCost_eq`: splitting preserves `optBSTCost` for every scenario (`main.tex:562`).
* `bstSplit_tree_dominates`: every BST on the split instance `I'` contracts to a BST on `I` with
  at most the same cost in every scenario (`main.tex:564-572`).
* `exists_dedicated_bst_instance` (Proposition 10): every `k`-scenario
  nonnegative BST instance admits a dedicated instance with identical per-scenario optimal costs
  and dominated robust cost, competitive ratio, and regret.
-/

public section

namespace Papers.arxiv_2408_11422

open Finset
open Cslib.Algorithms.Lean.OptimalBST
open Cslib.DataStructure.SearchTree

/-! ## Structural BST operations: key shifting, leaf insertion, and adjacent contraction -/

/-- Shift all keys `≥ k` in a `BinaryTree ℕ` upward by `1`. -/
private def shiftUpKeys (k : ℕ) : BinaryTree ℕ → BinaryTree ℕ
  | .nil => .nil
  | .node v l r => .node (if k ≤ v then v + 1 else v) (shiftUpKeys k l) (shiftUpKeys k r)

/-- Shift all keys `> k` in a `BinaryTree ℕ` downward by `1`. -/
private def shiftDownKeys (k : ℕ) : BinaryTree ℕ → BinaryTree ℕ
  | .nil => .nil
  | .node v l r => .node (if k < v then v - 1 else v) (shiftDownKeys k l) (shiftDownKeys k r)

/-- Insert a new leaf with key `k` into a BST while shifting all existing keys `≥ k` up by `1`. -/
private def insertLeafBST (k : ℕ) : BinaryTree ℕ → BinaryTree ℕ
  | .nil => .node k .nil .nil
  | .node v l r =>
    if v < k then
      .node v l (insertLeafBST k r)
    else
      .node (v + 1) (insertLeafBST k l) (shiftUpKeys k r)

/-- Remove key `k` (whose left child is `.nil`) by replacing it with its right subtree, shifting
all keys `> k` down by `1`. -/
private def contractLeftNil (k : ℕ) : BinaryTree ℕ → BinaryTree ℕ
  | .nil => .nil
  | .node v l r =>
    if v = k then shiftDownKeys k r
    else if v < k then .node v l (contractLeftNil k r)
    else .node (v - 1) (contractLeftNil k l) (shiftDownKeys k r)

/-- Remove key `k` (whose right child is `.nil`) by replacing it with its left subtree, shifting
all keys `> k` down by `1`. -/
private def contractRightNil (k : ℕ) : BinaryTree ℕ → BinaryTree ℕ
  | .nil => .nil
  | .node v l r =>
    if v = k then l
    else if v < k then .node v l (contractRightNil k r)
    else .node (v - 1) (contractRightNil k l) (shiftDownKeys k r)

private theorem shiftUpKeys_isBST {k lo hi : ℕ} {t : BinaryTree ℕ}
    (ht : IsBST lo hi t) (hk : k ≤ lo + 1) :
    IsBST (lo + 1) (hi + 1) (shiftUpKeys k t) := by
  induction ht with
  | nil a => exact .nil (a + 1)
  | @node lo_i hi_i r lTree rTree hlo hhi _ _ ihl ihr =>
    simp only [shiftUpKeys, ite_eq_left (by omega : k ≤ r)]
    have hl' : IsBST (lo_i + 1) (r + 1 - 1) (shiftUpKeys k lTree) := by
      simpa [show r - 1 + 1 = r + 1 - 1 by omega] using ihl (by omega)
    exact .node (by omega) (by omega) hl' (ihr (by omega))

private theorem shiftUpKeys_visits {k lo hi x : ℕ} {t : BinaryTree ℕ}
    (ht : IsBST lo hi t) (hk : k ≤ lo + 1) :
    searchVisits (x + 1) (shiftUpKeys k t) = searchVisits x t := by
  induction ht with
  | nil a => rfl
  | @node lo_i hi_i r lTree rTree hlo hhi _ _ ihl ihr =>
    simp only [shiftUpKeys, ite_eq_left (by omega : k ≤ r), searchVisits]
    by_cases h1 : x < r
    · simp only [ite_eq_left h1, ite_eq_left (by omega : x + 1 < r + 1)]
      rw [ihl (by omega)]
    · by_cases h2 : r < x
      · simp only [ite_eq_right h1, ite_eq_left h2,
          ite_eq_right (by omega : ¬ x + 1 < r + 1), ite_eq_left (by omega : r + 1 < x + 1)]
        rw [ihr (by omega)]
      · simp only [ite_eq_right h1, ite_eq_right h2,
          ite_eq_right (by omega : ¬ x + 1 < r + 1), ite_eq_right (by omega : ¬ r + 1 < x + 1)]

private theorem insertLeafBST_isBST {k lo hi : ℕ} {t : BinaryTree ℕ}
    (ht : IsBST lo hi t) (hk1 : lo < k) (hk2 : k ≤ hi + 1) :
    IsBST lo (hi + 1) (insertLeafBST k t) := by
  induction ht with
  | nil a =>
    have hka : k = a + 1 := by omega
    subst hka
    exact .node (by omega) (by omega) (.nil a) (.nil (a + 1))
  | @node lo_i hi_i r lTree rTree hlo hhi hl hr ihl ihr =>
    simp only [insertLeafBST]
    split_ifs with hlt
    · exact .node (by omega) (by omega) hl (ihr (by omega) (by omega))
    · have hl' : IsBST lo_i (r + 1 - 1) (insertLeafBST k lTree) := by
        simpa [show r - 1 + 1 = r + 1 - 1 by omega] using ihl (by omega) (by omega)
      exact .node (by omega) (by omega) hl' (shiftUpKeys_isBST hr (by omega))

private theorem insertLeafBST_visits {k lo hi x : ℕ} {t : BinaryTree ℕ}
    (ht : IsBST lo hi t) (hk1 : lo < k) (hk2 : k ≤ hi + 1) (hx1 : lo < x) (hx2 : x ≤ hi) :
    searchVisits (if x < k then x else x + 1) (insertLeafBST k t) = searchVisits x t := by
  induction ht with
  | nil a => omega
  | @node lo_i hi_i r lTree rTree hlo hhi hl hr ihl ihr =>
    simp only [insertLeafBST]
    by_cases hrk : r < k
    · rw [ite_eq_left hrk]
      -- `r < k`: root unchanged, insertion in right subtree
      by_cases hxr : x < r
      · have hxk : x < k := by omega
        simp only [ite_eq_left hxk, searchVisits, ite_eq_left hxr]
      · by_cases hrx : r < x
        · simp only [searchVisits, ite_eq_right hxr, ite_eq_left hrx]
          have htarget : ¬ (if x < k then x else x + 1) < r ∧
              r < (if x < k then x else x + 1) := by split_ifs <;> omega
          simp only [ite_eq_right htarget.1, ite_eq_left htarget.2]
          rw [ihr (by omega) (by omega) (by omega) (by omega)]
        · have hxr_eq : x = r := by omega
          rw [hxr_eq]
          simp only [ite_eq_left hrk, searchVisits, lt_irrefl, ↓reduceIte]
    · rw [ite_eq_right hrk]
      -- `k ≤ r`: root shifted to `r + 1`, insertion in left subtree, right shifted up
      by_cases hxr : x < r
      · simp only [searchVisits, ite_eq_left hxr]
        have htarget : (if x < k then x else x + 1) < r + 1 := by split_ifs <;> omega
        simp only [ite_eq_left htarget]
        rw [ihl (by omega) (by omega) (by omega) (by omega)]
      · by_cases hrx : r < x
        · have hxk : ¬ x < k := by omega
          simp only [ite_eq_right hxk, searchVisits, ite_eq_right hxr, ite_eq_left hrx,
            ite_eq_right (by omega : ¬ x + 1 < r + 1), ite_eq_left (by omega : r + 1 < x + 1)]
          rw [shiftUpKeys_visits hr (by omega)]
        · have hxr_eq : x = r := by omega
          rw [hxr_eq]
          simp only [ite_eq_right hrk, searchVisits, lt_irrefl, ↓reduceIte]

private theorem shiftDownKeys_isBST {k lo hi : ℕ} {t : BinaryTree ℕ}
    (ht : IsBST lo hi t) (hk : 0 < k ∧ k ≤ lo) :
    IsBST (lo - 1) (hi - 1) (shiftDownKeys k t) := by
  induction ht with
  | nil a => exact .nil (a - 1)
  | @node lo_i hi_i r lTree rTree hlo hhi _ _ ihl ihr =>
    simp only [shiftDownKeys, ite_eq_left (by omega : k < r)]
    exact .node (by omega) (by omega) (ihl (by omega)) (ihr (by omega))

private theorem shiftDownKeys_visits {k lo hi x : ℕ} {t : BinaryTree ℕ}
    (ht : IsBST lo hi t) (hk : k ≤ lo) (hx : k < x) :
    searchVisits (x - 1) (shiftDownKeys k t) = searchVisits x t := by
  induction ht with
  | nil a => rfl
  | @node lo_i hi_i r lTree rTree hlo hhi _ _ ihl ihr =>
    simp only [shiftDownKeys, ite_eq_left (by omega : k < r), searchVisits]
    by_cases h1 : x < r
    · simp only [ite_eq_left h1, ite_eq_left (by omega : x - 1 < r - 1)]
      rw [ihl (by omega)]
    · by_cases h2 : r < x
      · simp only [ite_eq_right h1, ite_eq_left h2,
          ite_eq_right (by omega : ¬ x - 1 < r - 1), ite_eq_left (by omega : r - 1 < x - 1)]
        rw [ihr (by omega)]
      · simp only [ite_eq_right h1, ite_eq_right h2,
          ite_eq_right (by omega : ¬ x - 1 < r - 1), ite_eq_right (by omega : ¬ r - 1 < x - 1)]

/-- Every `IsBST lo hi t` with `lo < x ≤ hi` has `1 ≤ searchVisits x t`. -/
private theorem one_le_searchVisits_of_isBST {lo hi x : ℕ} {t : BinaryTree ℕ}
    (ht : IsBST lo hi t) (hx1 : lo < x) (hx2 : x ≤ hi) :
    1 ≤ searchVisits x t := by
  induction ht with
  | nil _ => omega
  | node _ _ _ _ _ _ => simp only [searchVisits]; split_ifs <;> omega

/-- If `IsBST lo hi t` with `lo < k - 1`, `k ≤ hi`, and `searchVisits (k - 1) t ≤ searchVisits k t`,
then `contractLeftNil k t` is a valid `IsBST lo (hi - 1)` and never increases `searchVisits` of
any key `x ≠ k` (mapping `x > k` to `x - 1`). -/
private theorem contractLeftNil_spec {k lo hi : ℕ} {t : BinaryTree ℕ}
    (ht : IsBST lo hi t) (hk1 : lo + 1 < k) (hk2 : k ≤ hi)
    (hlev : searchVisits (k - 1) t ≤ searchVisits k t) :
    IsBST lo (hi - 1) (contractLeftNil k t) ∧
    ∀ x : ℕ, lo < x → x ≤ hi → x ≠ k →
      searchVisits (if x < k then x else x - 1) (contractLeftNil k t) ≤ searchVisits x t := by
  induction ht with
  | nil _ => omega
  | @node lo_i hi_i r lTree rTree hlo hhi hl hr ihl ihr =>
    simp only [contractLeftNil]
    by_cases hrk : r = k
    · exfalso
      have hvis_k : searchVisits k (.node r lTree rTree) = 1 := by
        simp [searchVisits, hrk]
      have hvis_km1 : searchVisits (k - 1) (.node r lTree rTree) =
          1 + searchVisits (k - 1) lTree := by
        simp only [searchVisits, ite_eq_left (by omega : k - 1 < r)]
      have hpos : 1 ≤ searchVisits (k - 1) lTree :=
        one_le_searchVisits_of_isBST hl (by omega) (by omega)
      omega
    · by_cases hlt : r < k
      · simp only [ite_eq_right hrk, ite_eq_left hlt]
        by_cases hr_adj : r = k - 1
        · -- `r = k - 1`: `k` is in `rTree` whose lower bound is `k - 1`!
          -- In `rTree`, `k` has NO left child because `lo(rTree) = k - 1`!
          have hrec_no_left : ∀ {lo' hi' : ℕ} {u : BinaryTree ℕ}, IsBST lo' hi' u →
              lo' = k - 1 → k ≤ hi' →
              IsBST (k - 1) (hi' - 1) (contractLeftNil k u) ∧
              ∀ x : ℕ, k - 1 < x → x ≤ hi' → x ≠ k →
                searchVisits (x - 1) (contractLeftNil k u) ≤ searchVisits x u := by
            intro lo' hi' u hu hlo_eq hkhi
            induction hu with
            | nil _ => omega
            | @node lo'' hi'' r' l' r'' hlo' hhi' hl' hr' ihl' _ =>
              simp only [contractLeftNil]
              by_cases hr'k : r' = k
              · simp only [ite_eq_left hr'k]
                refine ⟨?_, fun x hx1 hx2 hxk => ?_⟩
                · have hsh := shiftDownKeys_isBST (k := k) hr' (by omega)
                  simpa [hr'k] using hsh
                · have hgt : k < x := by omega
                  simp only [searchVisits, ite_eq_right (by omega : ¬ x < r'),
                    ite_eq_left (by omega : r' < x)]
                  rw [shiftDownKeys_visits hr' (by omega : k ≤ r') hgt]; omega
              · have hgt : k < r' := by omega
                simp only [ite_eq_right hr'k, ite_eq_right (by omega : ¬ r' < k)]
                obtain ⟨hbl, hvl⟩ := ihl' hlo_eq (by omega)
                refine ⟨.node (by omega) (by omega) hbl (shiftDownKeys_isBST hr' (by omega)),
                  fun x hx1 hx2 hxk => ?_⟩
                simp only [searchVisits]
                by_cases hxr' : x < r'
                · simp only [ite_eq_left hxr', ite_eq_left (by omega : x - 1 < r' - 1)]
                  have := hvl x hx1 (by omega) hxk; omega
                · by_cases hr'x : r' < x
                  · simp only [ite_eq_right hxr', ite_eq_left hr'x,
                      ite_eq_right (by omega : ¬ x - 1 < r' - 1),
                      ite_eq_left (by omega : r' - 1 < x - 1)]
                    rw [shiftDownKeys_visits hr' (by omega) (by omega)]
                  · simp only [ite_eq_right hxr', ite_eq_right hr'x,
                      ite_eq_right (by omega : ¬ x - 1 < r' - 1),
                      ite_eq_right (by omega : ¬ r' - 1 < x - 1), le_refl]
          obtain ⟨hbr, hvr⟩ := hrec_no_left hr hr_adj hk2
          refine ⟨.node (by omega) (by omega) hl (by rwa [hr_adj]), fun x hx1 hx2 hxk => ?_⟩
          simp only [searchVisits]
          by_cases hxr : x < r
          · simp only [ite_eq_left (by omega : x < k), ite_eq_left hxr, le_refl]
          · by_cases hrx : r < x
            · have hxk' : ¬ x < k := by omega
              simp only [ite_eq_right hxk', ite_eq_right hxr, ite_eq_left hrx,
                ite_eq_right (by omega : ¬ x - 1 < r), ite_eq_left (by omega : r < x - 1)]
              have := hvr x (by omega) hx2 hxk; omega
            · have hxeq : x = r := by omega
              rw [hxeq]
              simp only [ite_eq_left hlt, lt_irrefl, ↓reduceIte, le_refl]
        · -- `r < k - 1`: both `k - 1` and `k` lie strictly in `rTree`.
          have hlev' : searchVisits (k - 1) rTree ≤ searchVisits k rTree := by
            simp only [searchVisits,
              ite_eq_right (by omega : ¬ k - 1 < r), ite_eq_left (by omega : r < k - 1),
              ite_eq_right (by omega : ¬ k < r), ite_eq_left hlt] at hlev
            omega
          obtain ⟨hbr, hvr⟩ := ihr (by omega) hk2 hlev'
          refine ⟨.node (by omega) (by omega) hl hbr, fun x hx1 hx2 hxk => ?_⟩
          simp only [searchVisits]
          by_cases hxr : x < r
          · simp only [ite_eq_left (by omega : x < k), ite_eq_left hxr, le_refl]
          · by_cases hrx : r < x
            · have ht1 : ¬ (if x < k then x else x - 1) < r ∧
                  r < (if x < k then x else x - 1) := by split_ifs <;> omega
              simp only [ite_eq_right hxr, ite_eq_left hrx, ite_eq_right ht1.1, ite_eq_left ht1.2]
              have := hvr x hrx hx2 hxk; omega
            · have hxeq : x = r := by omega
              rw [hxeq]
              simp only [ite_eq_left hlt, lt_irrefl, ↓reduceIte, le_refl]
      · -- `k < r`: both `k - 1` and `k` lie strictly in `lTree`.
        simp only [ite_eq_right hrk, ite_eq_right hlt]
        have hlev' : searchVisits (k - 1) lTree ≤ searchVisits k lTree := by
          simp only [searchVisits,
            ite_eq_left (by omega : k - 1 < r), ite_eq_left (by omega : k < r)] at hlev
          omega
        obtain ⟨hbl, hvl⟩ := ihl hk1 (by omega) hlev'
        refine ⟨.node (by omega) (by omega) hbl (shiftDownKeys_isBST hr (by omega)),
          fun x hx1 hx2 hxk => ?_⟩
        simp only [searchVisits]
        by_cases hxr : x < r
        · have ht1 : (if x < k then x else x - 1) < r - 1 := by split_ifs <;> omega
          simp only [ite_eq_left hxr, ite_eq_left ht1]
          have := hvl x hx1 (by omega) hxk; omega
        · by_cases hrx : r < x
          · have hxk' : ¬ x < k := by omega
            simp only [ite_eq_right hxk', ite_eq_right hxr, ite_eq_left hrx,
              ite_eq_right (by omega : ¬ x - 1 < r - 1), ite_eq_left (by omega : r - 1 < x - 1)]
            rw [shiftDownKeys_visits hr (by omega) (by omega)]
          · have hxeq : x = r := by omega
            rw [hxeq]
            simp only [ite_eq_right hlt, lt_irrefl, ↓reduceIte, le_refl]

/-- Symmetric contraction: if `IsBST lo hi t` with `lo < k`, `k + 1 ≤ hi`, and
`searchVisits (k + 1) t < searchVisits k t`, then `contractRightNil k t` is a valid
`IsBST lo (hi - 1)` and never increases `searchVisits` of any key `x ≠ k` (mapping `x > k` to
`x - 1`). -/
private theorem contractRightNil_spec {k lo hi : ℕ} {t : BinaryTree ℕ}
    (ht : IsBST lo hi t) (hk1 : lo < k) (hk2 : k + 1 ≤ hi)
    (hlev : searchVisits (k + 1) t < searchVisits k t) :
    IsBST lo (hi - 1) (contractRightNil k t) ∧
    ∀ x : ℕ, lo < x → x ≤ hi → x ≠ k →
      searchVisits (if x < k then x else x - 1) (contractRightNil k t) ≤ searchVisits x t := by
  induction ht with
  | nil _ => omega
  | @node lo_i hi_i r lTree rTree hlo hhi hl hr ihl ihr =>
    simp only [contractRightNil]
    by_cases hrk : r = k
    · exfalso
      have hvis_k : searchVisits k (.node r lTree rTree) = 1 := by
        simp [searchVisits, hrk]
      have hvis_kp1 : searchVisits (k + 1) (.node r lTree rTree) =
          1 + searchVisits (k + 1) rTree := by
        simp only [searchVisits, ite_eq_right (by omega : ¬ k + 1 < r),
          ite_eq_left (by omega : r < k + 1)]
      have hpos : 1 ≤ searchVisits (k + 1) rTree :=
        one_le_searchVisits_of_isBST hr (by omega) (by omega)
      omega
    · by_cases hlt : r < k
      · simp only [ite_eq_right hrk, ite_eq_left hlt]
        have hlev' : searchVisits (k + 1) rTree < searchVisits k rTree := by
          simp only [searchVisits, ite_eq_right (by omega : ¬ k + 1 < r),
            ite_eq_left (by omega : r < k + 1), ite_eq_right (by omega : ¬ k < r),
            ite_eq_left hlt] at hlev
          omega
        obtain ⟨hbr, hvr⟩ := ihr (by omega) hk2 hlev'
        refine ⟨.node (by omega) (by omega) hl hbr, fun x hx1 hx2 hxk => ?_⟩
        simp only [searchVisits]
        by_cases hxr : x < r
        · simp only [ite_eq_left (by omega : x < k), ite_eq_left hxr, le_refl]
        · by_cases hrx : r < x
          · have ht1 : ¬ (if x < k then x else x - 1) < r ∧
                r < (if x < k then x else x - 1) := by split_ifs <;> omega
            simp only [ite_eq_right hxr, ite_eq_left hrx, ite_eq_right ht1.1, ite_eq_left ht1.2]
            have := hvr x hrx hx2 hxk; omega
          · have hxeq : x = r := by omega
            rw [hxeq]
            simp only [ite_eq_left hlt, lt_irrefl, ↓reduceIte, le_refl]
      · simp only [ite_eq_right hrk, ite_eq_right hlt]
        by_cases hr_adj : r = k + 1
        · -- `r = k + 1`: `k` is in `lTree` whose upper bound is `k`, so `k` has no right child!
          have hrec_no_right : ∀ {lo' hi' : ℕ} {u : BinaryTree ℕ}, IsBST lo' hi' u →
              hi' = k → lo' < k →
              IsBST lo' (k - 1) (contractRightNil k u) ∧
              ∀ x : ℕ, lo' < x → x ≤ k → x ≠ k →
                searchVisits x (contractRightNil k u) ≤ searchVisits x u := by
            intro lo' hi' u hu hhi_eq hlo_k
            induction hu with
            | nil _ => omega
            | @node lo'' hi'' r' l' r'' hlo' hhi' hl' hr' _ ihr' =>
              simp only [contractRightNil]
              by_cases hr'k : r' = k
              · simp only [ite_eq_left hr'k]
                refine ⟨by simpa [hr'k] using hl', fun x hx1 hx2 hxk => ?_⟩
                have hlt' : x < r' := by omega
                simp only [searchVisits, ite_eq_left hlt']; omega
              · have hlt' : r' < k := by omega
                simp only [ite_eq_right hr'k, ite_eq_left hlt']
                obtain ⟨hbr', hvr'⟩ := ihr' hhi_eq hlt'
                refine ⟨.node (by omega) (by omega) hl' hbr', fun x hx1 hx2 hxk => ?_⟩
                simp only [searchVisits]
                by_cases hxr' : x < r'
                · simp only [ite_eq_left hxr', le_refl]
                · by_cases hr'x : r' < x
                  · simp only [ite_eq_right hxr', ite_eq_left hr'x]
                    have := hvr' x hr'x hx2 hxk; omega
                  · simp only [ite_eq_right hxr', ite_eq_right hr'x, le_refl]
          obtain ⟨hbl, hvl⟩ := hrec_no_right hl (by omega) hk1
          refine ⟨.node (by omega) (by omega) (by simpa [hr_adj] using hbl)
              (shiftDownKeys_isBST hr (by omega)), fun x hx1 hx2 hxk => ?_⟩
          simp only [searchVisits]
          by_cases hxr : x < r
          · have hlt' : x < k := by omega
            simp only [ite_eq_left hlt', ite_eq_left hxr, ite_eq_left (by omega : x < r - 1)]
            have := hvl x hx1 (by omega) hxk; omega
          · by_cases hrx : r < x
            · have hxk' : ¬ x < k := by omega
              simp only [ite_eq_right hxk', ite_eq_right hxr, ite_eq_left hrx,
                ite_eq_right (by omega : ¬ x - 1 < r - 1), ite_eq_left (by omega : r - 1 < x - 1)]
              rw [shiftDownKeys_visits hr (by omega) (by omega)]
            · have hxeq : x = r := by omega
              rw [hxeq]
              simp only [ite_eq_right (by omega : ¬ r < k), lt_irrefl, ↓reduceIte, le_refl]
        · -- `k + 1 < r`: both `k` and `k + 1` lie strictly in `lTree`.
          have hlev' : searchVisits (k + 1) lTree < searchVisits k lTree := by
            simp only [searchVisits,
              ite_eq_left (by omega : k + 1 < r), ite_eq_left (by omega : k < r)] at hlev
            omega
          obtain ⟨hbl, hvl⟩ := ihl hk1 (by omega) hlev'
          refine ⟨.node (by omega) (by omega) hbl (shiftDownKeys_isBST hr (by omega)),
            fun x hx1 hx2 hxk => ?_⟩
          simp only [searchVisits]
          by_cases hxr : x < r
          · have ht1 : (if x < k then x else x - 1) < r - 1 := by split_ifs <;> omega
            simp only [ite_eq_left hxr, ite_eq_left ht1]
            have := hvl x hx1 (by omega) hxk; omega
          · by_cases hrx : r < x
            · have hxk' : ¬ x < k := by omega
              simp only [ite_eq_right hxk', ite_eq_right hxr, ite_eq_left hrx,
                ite_eq_right (by omega : ¬ x - 1 < r - 1), ite_eq_left (by omega : r - 1 < x - 1)]
              rw [shiftDownKeys_visits hr (by omega) (by omega)]
            · have hxeq : x = r := by omega
              rw [hxeq]
              simp only [ite_eq_right (by omega : ¬ r < k), lt_irrefl, ↓reduceIte, le_refl]

/-! ## Proposition 10: Single-key split and full dedication -/

/-- A `k`-scenario BST instance `F : Fin k → Fin n → ℝ` is *dedicated* (`main.tex:545`) if every
key `i` has positive frequency in at most one scenario. -/
def IsDedicatedInstance {k n : ℕ} (F : Fin k → Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ∀ s₁ s₂ : Fin k, 0 < F s₁ i → 0 < F s₂ i → s₁ = s₂

/-- Single-key split transformation `I ↦ I'` (`main.tex:552-560`): replaces key `i₀` by adjacent
keys `i'` (position `i₀`, holding only scenario `s₀`'s weight) and `i''` (position `i₀ + 1`,
holding all other scenarios' weights). -/
@[expose] def bstSplitFreq {k n : ℕ} (F : Fin k → Fin n → ℝ) (i₀ : Fin n) (s₀ : Fin k)
    (s : Fin k) (j : Fin (n + 1)) : ℝ :=
  if h1 : j.1 < i₀.1 then F s ⟨j.1, by omega⟩
  else if j.1 = i₀.1 then if s = s₀ then F s i₀ else 0
  else if j.1 = i₀.1 + 1 then if s = s₀ then 0 else F s i₀
  else F s ⟨j.1 - 1, by omega⟩

/-- Sum identity on `Fin (n + 1)` isolating positions `i₀` and `i₀ + 1`. -/
private theorem sum_fin_split {n : ℕ} (i₀ : Fin n) (g : Fin (n + 1) → ℝ) :
    (∑ j : Fin (n + 1), g j) =
      g ⟨i₀.1, by omega⟩ + g ⟨i₀.1 + 1, by omega⟩ +
      ∑ x ∈ univ.erase i₀, g ⟨if x.1 < i₀.1 then x.1 else x.1 + 1, by split_ifs <;> omega⟩ := by
  let p₁ : Fin (n + 1) := ⟨i₀.1, by omega⟩
  let p₂ : Fin (n + 1) := ⟨i₀.1 + 1, by omega⟩
  have hpne : p₁ ≠ p₂ := fun h => by have := congrArg Fin.val h; dsimp [p₁, p₂] at this; omega
  have hp2_mem : p₂ ∈ univ.erase p₁ := mem_erase.2 ⟨hpne.symm, mem_univ _⟩
  rw [← Finset.add_sum_erase univ g (mem_univ p₁), ← Finset.add_sum_erase (univ.erase p₁) g hp2_mem,
    ← add_assoc]
  congr 1
  symm
  refine Finset.sum_bij
    (fun x _ => ⟨if x.1 < i₀.1 then x.1 else x.1 + 1, by split_ifs <;> omega⟩)
    (fun x hx => by
      have hne : x.1 ≠ i₀.1 := fun h => (mem_erase.1 hx).1 (Fin.ext h)
      refine mem_erase.2 ⟨fun h => ?_, mem_erase.2 ⟨fun h => ?_, mem_univ _⟩⟩
      · have := congrArg Fin.val h; dsimp [p₂] at this; split_ifs at this <;> omega
      · have := congrArg Fin.val h; dsimp [p₁] at this; split_ifs at this <;> omega)
    (fun a ha b hb heq => by
      have hval := congrArg Fin.val heq; dsimp at hval
      split_ifs at hval <;> exact Fin.ext (by omega))
    (fun j hj => by
      have hj2 : j.1 ≠ i₀.1 + 1 := fun h => (mem_erase.1 hj).1 (Fin.ext h)
      have hj1 : j.1 ≠ i₀.1 := fun h => (mem_erase.1 (mem_erase.1 hj).2).1 (Fin.ext h)
      refine ⟨⟨if j.1 < i₀.1 then j.1 else j.1 - 1, by split_ifs <;> omega⟩,
        mem_erase.2 ⟨fun h => by
          have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega, mem_univ _⟩,
        Fin.ext (by dsimp; split_ifs <;> omega)⟩)
    (fun _ _ => rfl)

/-- Every BST `t'` on the split instance `I'` contracts to a BST `t` on `I` whose cost is at most
that of `t'` in every scenario (`main.tex:564-572`). -/
theorem bstSplit_tree_dominates {k n : ℕ} {F : Fin k → Fin n → ℝ} (hF : ∀ s i, 0 ≤ F s i)
    (i₀ : Fin n) (s₀ : Fin k) {t' : BinaryTree ℕ} (ht' : IsBST 0 (n + 1) t') :
    ∃ t : BinaryTree ℕ, IsBST 0 n t ∧
      ∀ s : Fin k, bstCost (bstLevelVec n t) (F s) ≤
        bstCost (bstLevelVec (n + 1) t') (bstSplitFreq F i₀ s₀ s) := by
  by_cases hlev : searchVisits (i₀.1 + 1) t' ≤ searchVisits (i₀.1 + 2) t'
  · -- Level of `i'` ≤ level of `i''`: contract `i'' = i₀.1 + 2`.
    obtain ⟨ht, hvis⟩ := contractLeftNil_spec (k := i₀.1 + 2) ht' (by omega) (by omega) hlev
    refine ⟨contractLeftNil (i₀.1 + 2) t', ht, fun s => ?_⟩
    rw [bstCost_eq_sum, bstCost_eq_sum, ← Finset.add_sum_erase univ _ (mem_univ i₀),
      sum_fin_split i₀]
    have hsplit_pair :
        (bstLevelVec n (contractLeftNil (i₀.1 + 2) t') i₀ : ℝ) * F s i₀ ≤
        (bstLevelVec (n + 1) t' ⟨i₀.1, by omega⟩ : ℝ) *
          bstSplitFreq F i₀ s₀ s ⟨i₀.1, by omega⟩ +
        (bstLevelVec (n + 1) t' ⟨i₀.1 + 1, by omega⟩ : ℝ) *
          bstSplitFreq F i₀ s₀ s ⟨i₀.1 + 1, by omega⟩ := by
      have hv0 := hvis (i₀.1 + 1) (by omega) (by omega) (by omega)
      simp only [ite_eq_left (by omega : i₀.1 + 1 < i₀.1 + 2)] at hv0
      have hv_real : (bstLevelVec n (contractLeftNil (i₀.1 + 2) t') i₀ : ℝ) ≤
          (bstLevelVec (n + 1) t' ⟨i₀.1, by omega⟩ : ℝ) := by
        exact_mod_cast hv0
      have hlev_real : (bstLevelVec (n + 1) t' ⟨i₀.1, by omega⟩ : ℝ) ≤
          (bstLevelVec (n + 1) t' ⟨i₀.1 + 1, by omega⟩ : ℝ) := by
        exact_mod_cast hlev
      by_cases hs : s = s₀
      · subst hs
        simp only [bstSplitFreq, show ¬ i₀.1 < i₀.1 by omega, ↓reduceDIte, ↓reduceIte,
          show ¬ i₀.1 + 1 < i₀.1 by omega, show i₀.1 + 1 ≠ i₀.1 by omega, mul_zero, add_zero]
        nlinarith [hF s i₀]
      · simp only [bstSplitFreq, show ¬ i₀.1 < i₀.1 by omega, ↓reduceDIte, ↓reduceIte,
          show ¬ i₀.1 + 1 < i₀.1 by omega, show i₀.1 + 1 ≠ i₀.1 by omega, hs, mul_zero, zero_add]
        nlinarith [hF s i₀]
    have hrest :
        (∑ x ∈ univ.erase i₀, (bstLevelVec n (contractLeftNil (i₀.1 + 2) t') x : ℝ) * F s x) ≤
        ∑ x ∈ univ.erase i₀,
          (bstLevelVec (n + 1) t' ⟨if x.1 < i₀.1 then x.1 else x.1 + 1,
            by split_ifs <;> omega⟩ : ℝ) *
          bstSplitFreq F i₀ s₀ s ⟨if x.1 < i₀.1 then x.1 else x.1 + 1,
            by split_ifs <;> omega⟩ := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hne : x.1 ≠ i₀.1 := fun h => (mem_erase.1 hx).1 (Fin.ext h)
      by_cases hlt : x.1 < i₀.1
      · have hvx := hvis (x.1 + 1) (by omega) (by omega) (by omega)
        simp only [ite_eq_left (by omega : x.1 + 1 < i₀.1 + 2)] at hvx
        have hvxR : (bstLevelVec n (contractLeftNil (i₀.1 + 2) t') x : ℝ) ≤
            (bstLevelVec (n + 1) t' ⟨x.1, by omega⟩ : ℝ) := by exact_mod_cast hvx
        simp only [ite_eq_left hlt, bstSplitFreq, dite_eq_left hlt]
        nlinarith [hF s x]
      · have hgt : i₀.1 < x.1 := by omega
        have hvx := hvis (x.1 + 2) (by omega) (by omega) (by omega)
        simp only [ite_eq_right (by omega : ¬ x.1 + 2 < i₀.1 + 2),
          show x.1 + 2 - 1 = x.1 + 1 by omega] at hvx
        have hvxR : (bstLevelVec n (contractLeftNil (i₀.1 + 2) t') x : ℝ) ≤
            (bstLevelVec (n + 1) t' ⟨x.1 + 1, by omega⟩ : ℝ) := by exact_mod_cast hvx
        simp only [ite_eq_right hlt, bstSplitFreq,
          dite_eq_right (by omega : ¬ x.1 + 1 < i₀.1),
          ite_eq_right (by omega : x.1 + 1 ≠ i₀.1),
          ite_eq_right (by omega : x.1 + 1 ≠ i₀.1 + 1),
          show (⟨x.1 + 1 - 1, _⟩ : Fin n) = x from Fin.ext rfl]
        nlinarith [hF s x]
    linarith
  · -- Level of `i''` < level of `i'`: contract `i' = i₀.1 + 1`.
    have hlt' : searchVisits (i₀.1 + 2) t' < searchVisits (i₀.1 + 1) t' := by omega
    obtain ⟨ht, hvis⟩ := contractRightNil_spec (k := i₀.1 + 1) ht' (by omega) (by omega) hlt'
    refine ⟨contractRightNil (i₀.1 + 1) t', ht, fun s => ?_⟩
    rw [bstCost_eq_sum, bstCost_eq_sum, ← Finset.add_sum_erase univ _ (mem_univ i₀),
      sum_fin_split i₀]
    have hsplit_pair :
        (bstLevelVec n (contractRightNil (i₀.1 + 1) t') i₀ : ℝ) * F s i₀ ≤
        (bstLevelVec (n + 1) t' ⟨i₀.1, by omega⟩ : ℝ) *
          bstSplitFreq F i₀ s₀ s ⟨i₀.1, by omega⟩ +
        (bstLevelVec (n + 1) t' ⟨i₀.1 + 1, by omega⟩ : ℝ) *
          bstSplitFreq F i₀ s₀ s ⟨i₀.1 + 1, by omega⟩ := by
      have hv0 := hvis (i₀.1 + 2) (by omega) (by omega) (by omega)
      simp only [ite_eq_right (by omega : ¬ i₀.1 + 2 < i₀.1 + 1),
        show i₀.1 + 2 - 1 = i₀.1 + 1 by omega] at hv0
      have hv_real : (bstLevelVec n (contractRightNil (i₀.1 + 1) t') i₀ : ℝ) ≤
          (bstLevelVec (n + 1) t' ⟨i₀.1 + 1, by omega⟩ : ℝ) := by
        exact_mod_cast hv0
      have hlev_real : (bstLevelVec (n + 1) t' ⟨i₀.1 + 1, by omega⟩ : ℝ) ≤
          (bstLevelVec (n + 1) t' ⟨i₀.1, by omega⟩ : ℝ) := by
        exact_mod_cast hlt'.le
      by_cases hs : s = s₀
      · subst hs
        simp only [bstSplitFreq, show ¬ i₀.1 < i₀.1 by omega, ↓reduceDIte, ↓reduceIte,
          show ¬ i₀.1 + 1 < i₀.1 by omega, show i₀.1 + 1 ≠ i₀.1 by omega, mul_zero, add_zero]
        nlinarith [hF s i₀]
      · simp only [bstSplitFreq, show ¬ i₀.1 < i₀.1 by omega, ↓reduceDIte, ↓reduceIte,
          show ¬ i₀.1 + 1 < i₀.1 by omega, show i₀.1 + 1 ≠ i₀.1 by omega, hs, mul_zero, zero_add]
        nlinarith [hF s i₀]
    have hrest :
        (∑ x ∈ univ.erase i₀, (bstLevelVec n (contractRightNil (i₀.1 + 1) t') x : ℝ) * F s x) ≤
        ∑ x ∈ univ.erase i₀,
          (bstLevelVec (n + 1) t' ⟨if x.1 < i₀.1 then x.1 else x.1 + 1,
            by split_ifs <;> omega⟩ : ℝ) *
          bstSplitFreq F i₀ s₀ s ⟨if x.1 < i₀.1 then x.1 else x.1 + 1,
            by split_ifs <;> omega⟩ := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hne : x.1 ≠ i₀.1 := fun h => (mem_erase.1 hx).1 (Fin.ext h)
      by_cases hlt : x.1 < i₀.1
      · have hvx := hvis (x.1 + 1) (by omega) (by omega) (by omega)
        simp only [ite_eq_left (by omega : x.1 + 1 < i₀.1 + 1)] at hvx
        have hvxR : (bstLevelVec n (contractRightNil (i₀.1 + 1) t') x : ℝ) ≤
            (bstLevelVec (n + 1) t' ⟨x.1, by omega⟩ : ℝ) := by exact_mod_cast hvx
        simp only [ite_eq_left hlt, bstSplitFreq, dite_eq_left hlt]
        nlinarith [hF s x]
      · have hgt : i₀.1 < x.1 := by omega
        have hvx := hvis (x.1 + 2) (by omega) (by omega) (by omega)
        simp only [ite_eq_right (by omega : ¬ x.1 + 2 < i₀.1 + 1),
          show x.1 + 2 - 1 = x.1 + 1 by omega] at hvx
        have hvxR : (bstLevelVec n (contractRightNil (i₀.1 + 1) t') x : ℝ) ≤
            (bstLevelVec (n + 1) t' ⟨x.1 + 1, by omega⟩ : ℝ) := by exact_mod_cast hvx
        simp only [ite_eq_right hlt, bstSplitFreq,
          dite_eq_right (by omega : ¬ x.1 + 1 < i₀.1),
          ite_eq_right (by omega : x.1 + 1 ≠ i₀.1),
          ite_eq_right (by omega : x.1 + 1 ≠ i₀.1 + 1),
          show (⟨x.1 + 1 - 1, _⟩ : Fin n) = x from Fin.ext rfl]
        nlinarith [hF s x]
    linarith

/-- Splitting preserves `optBSTCost` for every scenario `s` (`main.tex:562`). -/
theorem bstSplit_optBSTCost_eq {k n : ℕ} {F : Fin k → Fin n → ℝ} (hF : ∀ s i, 0 ≤ F s i)
    (i₀ : Fin n) (s₀ : Fin k) (s : Fin k) :
    optBSTCost (bstSplitFreq F i₀ s₀ s) = optBSTCost (F s) := by
  apply le_antisymm
  · -- Insert the zero-weight copy into the optimal tree of `F s`.
    let t := optBSTTree (F s)
    have ht : IsBST 0 n t := isBST_optBSTTree (F s)
    let k_ins : ℕ := if s = s₀ then i₀.1 + 2 else i₀.1 + 1
    let t' := insertLeafBST k_ins t
    have ht' : IsBST 0 (n + 1) t' := insertLeafBST_isBST ht (by dsimp [k_ins]; split_ifs <;> omega)
      (by dsimp [k_ins]; split_ifs <;> omega)
    have hcost_eq : bstCost (bstLevelVec (n + 1) t') (bstSplitFreq F i₀ s₀ s) =
        bstCost (bstLevelVec n t) (F s) := by
      rw [bstCost_eq_sum, bstCost_eq_sum, ← Finset.add_sum_erase univ _ (mem_univ i₀),
      sum_fin_split i₀]
      have hpair :
          (bstLevelVec (n + 1) t' ⟨i₀.1, by omega⟩ : ℝ) *
            bstSplitFreq F i₀ s₀ s ⟨i₀.1, by omega⟩ +
          (bstLevelVec (n + 1) t' ⟨i₀.1 + 1, by omega⟩ : ℝ) *
            bstSplitFreq F i₀ s₀ s ⟨i₀.1 + 1, by omega⟩ =
          (bstLevelVec n t i₀ : ℝ) * F s i₀ := by
        have hv := insertLeafBST_visits (k := k_ins) ht
          (by dsimp [k_ins]; split_ifs <;> omega) (by dsimp [k_ins]; split_ifs <;> omega)
          (by omega : 0 < i₀.1 + 1) (by omega : i₀.1 + 1 ≤ n)
        by_cases hs : s = s₀
        · have hlt : i₀.1 + 1 < k_ins := by dsimp [k_ins]; rw [ite_eq_left hs]; omega
          simp only [ite_eq_left hlt] at hv
          simp only [bstSplitFreq, show ¬ i₀.1 < i₀.1 by omega, ↓reduceDIte, ↓reduceIte,
            show ¬ i₀.1 + 1 < i₀.1 by omega, show i₀.1 + 1 ≠ i₀.1 by omega, hs, mul_zero,
            add_zero, bstLevelVec_eq_searchVisits, t', hv]
        · have hge : ¬ i₀.1 + 1 < k_ins := by dsimp [k_ins]; rw [ite_eq_right hs]; omega
          simp only [ite_eq_right hge] at hv
          simp only [bstSplitFreq, show ¬ i₀.1 < i₀.1 by omega, ↓reduceDIte, ↓reduceIte,
            show ¬ i₀.1 + 1 < i₀.1 by omega, show i₀.1 + 1 ≠ i₀.1 by omega, hs, mul_zero,
            zero_add, bstLevelVec_eq_searchVisits, t', hv]
      have hrest :
          (∑ x ∈ univ.erase i₀,
            (bstLevelVec (n + 1) t' ⟨if x.1 < i₀.1 then x.1 else x.1 + 1,
              by split_ifs <;> omega⟩ : ℝ) *
            bstSplitFreq F i₀ s₀ s ⟨if x.1 < i₀.1 then x.1 else x.1 + 1,
              by split_ifs <;> omega⟩) =
          ∑ x ∈ univ.erase i₀, (bstLevelVec n t x : ℝ) * F s x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x.1 ≠ i₀.1 := fun h => (mem_erase.1 hx).1 (Fin.ext h)
        have hv := insertLeafBST_visits (k := k_ins) ht
          (by dsimp [k_ins]; split_ifs <;> omega) (by dsimp [k_ins]; split_ifs <;> omega)
          (by omega : 0 < x.1 + 1) (by omega : x.1 + 1 ≤ n)
        by_cases hlt : x.1 < i₀.1
        · have hxk : x.1 + 1 < k_ins := by dsimp [k_ins]; split_ifs <;> omega
          simp only [ite_eq_left hxk] at hv
          simp only [ite_eq_left hlt, bstSplitFreq, dite_eq_left hlt,
            bstLevelVec_eq_searchVisits, t', hv]
        · have hxk : ¬ x.1 + 1 < k_ins := by dsimp [k_ins]; split_ifs <;> omega
          simp only [ite_eq_right hxk] at hv
          simp only [ite_eq_right hlt, bstSplitFreq,
            dite_eq_right (by omega : ¬ x.1 + 1 < i₀.1),
            ite_eq_right (by omega : x.1 + 1 ≠ i₀.1),
            ite_eq_right (by omega : x.1 + 1 ≠ i₀.1 + 1),
            show (⟨x.1 + 1 - 1, _⟩ : Fin n) = x from Fin.ext rfl,
            bstLevelVec_eq_searchVisits, t', hv]
      rw [hpair, hrest]
    rw [← bstCost_optBSTTree (F s), ← hcost_eq]
    exact optBSTCost_le_bstCost (bstSplitFreq F i₀ s₀ s) ht'
  · -- Contract the optimal tree of `bstSplitFreq F i₀ s₀ s`.
    obtain ⟨t, ht, hdom⟩ := bstSplit_tree_dominates hF i₀ s₀
      (isBST_optBSTTree (bstSplitFreq F i₀ s₀ s))
    rw [← bstCost_optBSTTree (bstSplitFreq F i₀ s₀ s)]
    exact (optBSTCost_le_bstCost (F s) ht).trans (hdom s)

/-- Nonnegativity is preserved by `bstSplitFreq`. -/
private theorem bstSplitFreq_nonneg {k n : ℕ} {F : Fin k → Fin n → ℝ} (hF : ∀ s i, 0 ≤ F s i)
    (i₀ : Fin n) (s₀ : Fin k) (s : Fin k) (j : Fin (n + 1)) :
    0 ≤ bstSplitFreq F i₀ s₀ s j := by
  unfold bstSplitFreq
  split_ifs <;> first | exact le_rfl | exact hF _ _

/-- Excess multi-scenario key count: number of pairs `(i, s)` with `0 < F s i` minus the number
of keys with at least one positive scenario. Equals `0` iff `IsDedicatedInstance F`. -/
private noncomputable def sharedExcess {k n : ℕ} (F : Fin k → Fin n → ℝ) : ℕ :=
  let _inst := Classical.decPred fun p : Fin n × Fin k => 0 < F p.2 p.1
  ∑ i : Fin n, ((univ.filter fun s : Fin k => 0 < F s i).card - 1)

/-- **Proposition 10** (`\label{prop:wlog}`, `main.tex:544-573`):
every `k`-scenario nonnegative BST instance `F : Fin k → Fin n → ℝ` can be transformed into a
dedicated instance `F' : Fin k → Fin m → ℝ` (`IsDedicatedInstance F'`) with the exact same
single-scenario optimal costs `optBSTCost (F' s) = optBSTCost (F s)` such that every BST `t'` on
`F'` is dominated across all scenarios by a BST `t` on `F`. Consequently, the minimum achievable
worst-case cost, competitive ratio, and regret of `F'` are at least those of `F`. -/
theorem exists_dedicated_bst_instance {k n : ℕ} {F : Fin k → Fin n → ℝ}
    (hF : ∀ s i, 0 ≤ F s i) :
    ∃ (m : ℕ) (F' : Fin k → Fin m → ℝ),
      (∀ s j, 0 ≤ F' s j) ∧
      IsDedicatedInstance F' ∧
      (∀ s : Fin k, optBSTCost (F' s) = optBSTCost (F s)) ∧
      (∀ t' : BinaryTree ℕ, IsBST 0 m t' →
        ∃ t : BinaryTree ℕ, IsBST 0 n t ∧
          ∀ s : Fin k, bstCost (bstLevelVec n t) (F s) ≤ bstCost (bstLevelVec m t') (F' s)) := by
  classical
  -- Strong induction on `sharedExcess F`.
  suffices h : ∀ E : ℕ, ∀ (n : ℕ) (F : Fin k → Fin n → ℝ),
      (∀ s i, 0 ≤ F s i) → sharedExcess F ≤ E →
      ∃ (m : ℕ) (F' : Fin k → Fin m → ℝ),
        (∀ s j, 0 ≤ F' s j) ∧
        IsDedicatedInstance F' ∧
        (∀ s : Fin k, optBSTCost (F' s) = optBSTCost (F s)) ∧
        (∀ t' : BinaryTree ℕ, IsBST 0 m t' →
          ∃ t : BinaryTree ℕ, IsBST 0 n t ∧
            ∀ s : Fin k, bstCost (bstLevelVec n t) (F s) ≤ bstCost (bstLevelVec m t') (F' s)) by
    exact h (sharedExcess F) n F hF le_rfl
  intro E
  induction E with
  | zero =>
    intro n F hF hE
    refine ⟨n, F, hF, ?_, fun _ => rfl, fun t ht => ⟨t, ht, fun _ => le_rfl⟩⟩
    intro i s₁ s₂ h1 h2
    have h0 : (univ.filter fun s : Fin k => 0 < F s i).card - 1 = 0 := by
      have hle := Finset.single_le_sum
        (f := fun j : Fin n => (univ.filter fun s : Fin k => 0 < F s j).card - 1)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      change ∑ j : Fin n, ((univ.filter fun s : Fin k => 0 < F s j).card - 1) ≤ 0 at hE
      omega
    by_contra hne
    have hsub : ({s₁, s₂} : Finset (Fin k)) ⊆ univ.filter fun s : Fin k => 0 < F s i := by
      intro s hs
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, ‹_›⟩
    have hcard := card_le_card hsub
    rw [card_pair hne] at hcard
    omega
  | succ E ih =>
    intro n F hF hE
    by_cases hded : IsDedicatedInstance F
    · exact ⟨n, F, hF, hded, fun _ => rfl, fun t ht => ⟨t, ht, fun _ => le_rfl⟩⟩
    · -- Find a key `i₀` shared by two distinct scenarios `s₀ ≠ s₁`, and split `i₀` along `s₀`.
      unfold IsDedicatedInstance at hded
      push Not at hded
      obtain ⟨i₀, s₀, s₁, hs₀, hs₁, hne⟩ := hded
      let F₁ := bstSplitFreq F i₀ s₀
      have hF₁_nonneg : ∀ s j, 0 ≤ F₁ s j := bstSplitFreq_nonneg hF i₀ s₀
      have hex_dec : sharedExcess F₁ < sharedExcess F := by
        let cnt : ∀ {m : ℕ}, (Fin k → Fin m → ℝ) → Fin m → ℕ := fun G j =>
          (univ.filter fun s : Fin k => 0 < G s j).card
        have hsum_F1 : sharedExcess F₁ =
            (cnt F₁ ⟨i₀.1, by omega⟩ - 1) + (cnt F₁ ⟨i₀.1 + 1, by omega⟩ - 1) +
            ∑ x ∈ univ.erase i₀, (cnt F x - 1) := by
          change ∑ j : Fin (n + 1), (cnt F₁ j - 1) = _
          let p₁ : Fin (n + 1) := ⟨i₀.1, by omega⟩
          let p₂ : Fin (n + 1) := ⟨i₀.1 + 1, by omega⟩
          have hpne : p₁ ≠ p₂ := fun h => by
            have := congrArg Fin.val h; dsimp [p₁, p₂] at this; omega
          have hp2_mem : p₂ ∈ univ.erase p₁ := mem_erase.2 ⟨hpne.symm, mem_univ _⟩
          rw [← Finset.add_sum_erase univ _ (mem_univ p₁),
            ← Finset.add_sum_erase (univ.erase p₁) _ hp2_mem, ← add_assoc]
          congr 1
          symm
          refine Finset.sum_bij
            (fun x _ => ⟨if x.1 < i₀.1 then x.1 else x.1 + 1, by split_ifs <;> omega⟩)
            (fun x hx => by
              have hne' : x.1 ≠ i₀.1 := fun h => (mem_erase.1 hx).1 (Fin.ext h)
              refine mem_erase.2 ⟨fun h => ?_, mem_erase.2 ⟨fun h => ?_, mem_univ _⟩⟩
              · have := congrArg Fin.val h; dsimp [p₂] at this; split_ifs at this <;> omega
              · have := congrArg Fin.val h; dsimp [p₁] at this; split_ifs at this <;> omega)
            (fun a _ b _ heq => by
              have hval := congrArg Fin.val heq; dsimp at hval
              split_ifs at hval <;> exact Fin.ext (by omega))
            (fun j hj => by
              have hj2 : j.1 ≠ i₀.1 + 1 := fun h => (mem_erase.1 hj).1 (Fin.ext h)
              have hj1 : j.1 ≠ i₀.1 := fun h => (mem_erase.1 (mem_erase.1 hj).2).1 (Fin.ext h)
              refine ⟨⟨if j.1 < i₀.1 then j.1 else j.1 - 1, by split_ifs <;> omega⟩,
                mem_erase.2 ⟨fun h => by
                  have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega,
                  mem_univ _⟩, Fin.ext (by dsimp; split_ifs <;> omega)⟩)
            (fun x hx => by
              have hne' : x.1 ≠ i₀.1 := fun h => (mem_erase.1 hx).1 (Fin.ext h)
              congr 1; simp only [cnt]; congr 1; ext s
              simp only [mem_filter, mem_univ, true_and, F₁, bstSplitFreq]
              by_cases hlt : x.1 < i₀.1
              · simp [hlt]
              · simp only [ite_eq_right hlt, dite_eq_right (by omega : ¬ x.1 + 1 < i₀.1),
                  ite_eq_right (by omega : x.1 + 1 ≠ i₀.1),
                  ite_eq_right (by omega : x.1 + 1 ≠ i₀.1 + 1),
                  show (⟨x.1 + 1 - 1, _⟩ : Fin n) = x from Fin.ext rfl])
        have hsum_F : sharedExcess F = (cnt F i₀ - 1) + ∑ x ∈ univ.erase i₀, (cnt F x - 1) := by
          change ∑ j : Fin n, (cnt F j - 1) = _
          rw [← Finset.add_sum_erase univ _ (mem_univ i₀)]
        have hc1 : cnt F₁ ⟨i₀.1, by omega⟩ = 1 := by
          have heq : (univ.filter fun s : Fin k => 0 < F₁ s ⟨i₀.1, by omega⟩) = {s₀} := by
            ext s
            simp only [mem_filter, mem_univ, true_and, mem_singleton, F₁, bstSplitFreq,
              show ¬ i₀.1 < i₀.1 by omega, ↓reduceDIte, ↓reduceIte]
            by_cases hs : s = s₀
            · subst hs; simp [hs₀]
            · simp [hs]
          simp [cnt, heq]
        have hc2 : cnt F₁ ⟨i₀.1 + 1, by omega⟩ = cnt F i₀ - 1 := by
          have heq : (univ.filter fun s : Fin k => 0 < F₁ s ⟨i₀.1 + 1, by omega⟩) =
              (univ.filter fun s : Fin k => 0 < F s i₀).erase s₀ := by
            ext s
            simp only [mem_filter, mem_univ, true_and, mem_erase, F₁, bstSplitFreq,
              show ¬ i₀.1 + 1 < i₀.1 by omega, ↓reduceDIte,
              show i₀.1 + 1 ≠ i₀.1 by omega, ↓reduceIte]
            by_cases hs : s = s₀
            · subst hs; simp
            · simp [hs]
          have hmem : s₀ ∈ univ.filter fun s : Fin k => 0 < F s i₀ :=
            mem_filter.2 ⟨mem_univ _, hs₀⟩
          simp [cnt, heq, card_erase_of_mem hmem]
        have hc0_ge2 : 2 ≤ cnt F i₀ := by
          have hsub : ({s₀, s₁} : Finset (Fin k)) ⊆ univ.filter fun s : Fin k => 0 < F s i₀ := by
            intro s hs; simp only [mem_insert, mem_singleton] at hs
            rcases hs with rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, ‹_›⟩
          have := card_le_card hsub; rw [card_pair hne] at this; exact this
        rw [hsum_F1, hsum_F, hc1, hc2]; omega
      obtain ⟨m, F', hF'_nn, hF'_ded, hF'_opt, hF'_dom⟩ := ih (n + 1) F₁ hF₁_nonneg (by omega)
      refine ⟨m, F', hF'_nn, hF'_ded,
        fun s => (hF'_opt s).trans (bstSplit_optBSTCost_eq hF i₀ s₀ s), fun t' ht' => ?_⟩
      obtain ⟨t₁, ht₁, hdom₁⟩ := hF'_dom t' ht'
      obtain ⟨t, ht, hdom₀⟩ := bstSplit_tree_dominates hF i₀ s₀ ht₁
      exact ⟨t, ht, fun s => (hdom₀ s).trans (hdom₁ s)⟩

/-- Metric corollary of Proposition 10 (`main.tex:572`): on the dedicated instance `F'` produced
by `exists_dedicated_bst_instance`, every BST `t'` has worst-case cost, competitive ratio, and
regret at least those of some BST `t` on the original instance `F`. -/
theorem dedicated_instance_metrics_ge {k n m : ℕ} {F : Fin k → Fin n → ℝ}
    {F' : Fin k → Fin m → ℝ}
    (hopt : ∀ s : Fin k, optBSTCost (F' s) = optBSTCost (F s))
    {t : BinaryTree ℕ} {t' : BinaryTree ℕ}
    (hdom : ∀ s : Fin k, bstCost (bstLevelVec n t) (F s) ≤ bstCost (bstLevelVec m t') (F' s))
    (hk : 0 < k) (hopt_pos : ∀ s : Fin k, 0 < optBSTCost (F s)) :
    bstWorstCost hk (bstLevelVec n t) F ≤ bstWorstCost hk (bstLevelVec m t') F' ∧
    bstCompetitiveRatio hk (bstLevelVec n t) F ≤ bstCompetitiveRatio hk (bstLevelVec m t') F' ∧
    bstRegret hk (bstLevelVec n t) F ≤ bstRegret hk (bstLevelVec m t') F' := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bstWorstCost_le_iff hk]
    exact fun s => (hdom s).trans (le_bstWorstCost hk _ _ s)
  · rw [bstCompetitiveRatio_le_iff hk]
    intro s
    have hdiv : bstCost (bstLevelVec n t) (F s) / optBSTCost (F s) ≤
        bstCost (bstLevelVec m t') (F' s) / optBSTCost (F' s) := by
      rw [hopt s]
      exact div_le_div_of_nonneg_right (hdom s) (hopt_pos s).le
    exact hdiv.trans (le_bstCompetitiveRatio hk _ _ s)
  · rw [bstRegret_le_iff hk]
    intro s
    have hsub : bstCost (bstLevelVec n t) (F s) - optBSTCost (F s) ≤
        bstCost (bstLevelVec m t') (F' s) - optBSTCost (F' s) := by
      rw [hopt s]; linarith [hdom s]
    exact hsub.trans (le_bstRegret hk _ _ s)

end Papers.arxiv_2408_11422
