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

public import CslibFrontier.Algorithms.Lean.OptimalBST.Basic
public import CslibFrontier.Algorithms.Lean.OptimalBST.Knuth
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Binary Search Trees: Level Vectors, Cost Metrics, Example 1, and MILP

This module establishes the foundational definitions for Section 2 and
Section 5.1 of Angelopoulos, Dürr, Elenter, and Melidi, *"Scenario-Based Robust Optimization
of Tree Structures"* (`arXiv:2408.11422`), connecting them directly to upstream
`Cslib.Algorithms.Lean.OptimalBST` binary search trees.

## Main definitions

* `Papers.arxiv_2408_11422.IsBSTLevelVector`: Definition 1 —
  level vectors `L : Fin n → ℕ` in `{1, …, n}` where equal-level keys are separated by a key
  at a strictly smaller level.
* `Papers.arxiv_2408_11422.bstLevelVec`: 1-indexed depth vector `searchVisits (i + 1) t`
  of a genuine binary search tree `t` (`Cslib.Algorithms.Lean.OptimalBST.IsBST 0 n t`).
* `Papers.arxiv_2408_11422.bstCost`, `bstCostNat`: inner-product search cost
  `∑ i, L i * F i`.
* `Papers.arxiv_2408_11422.optBSTCost`, `optBSTCostNat`: minimum search cost over all BSTs
  on `n` keys, tied directly to `Cslib.Algorithms.Lean.OptimalBST.optCost`.
* `Papers.arxiv_2408_11422.bstWorstCost`, `bstCompetitiveRatio`, `bstRegret`: worst-case
  cost, competitive ratio, and regret metrics across `k` scenarios.
* `Papers.arxiv_2408_11422.BST_MILP_Feasible`: mixed-integer linear program constraints.

## Main results

* `bstLevelVec_isBSTLevelVector`: every genuine BST (`IsBST 0 n t`) produces an
  `IsBSTLevelVector`.
* `exists_isBST_le_of_isBSTLevelVector`: every `IsBSTLevelVector` is dominated componentwise
  by a genuine BST `t` (`IsBST 0 n t`), so minimizing any nonnegative scenario cost over
  `IsBSTLevelVector` equals minimizing over genuine BSTs.
* `card_bstLevelVec_eq_le`, `card_level_le_two_pow_sub_one`: binary-tree level-capacity bounds.
* `levelVec_not_exact_bst`: explicit witness (`![3, 1, 2]`) satisfying Definition 1 while
  not equaling `bstLevelVec 3 t` for any 3-node BST.
* `example1_costs`, `example1_distinct_optima`: exact evaluation of all five BSTs in Example 1
  (`main.tex:136-189`), confirming distinct unique optima across all three metrics.
* `bst_milp_feasible_iff`: exact equivalence between the BST MILP and Definition 1 level
  vectors of bounded worst-case cost.
-/

public section

namespace Papers.arxiv_2408_11422

open Finset
open Cslib.Algorithms.Lean.OptimalBST
open Cslib.DataStructure.SearchTree

/-! ## Level vectors and bridge to `Cslib.Algorithms.Lean.OptimalBST` -/

/-- Definition 1 (`\label{level_definition}`, `main.tex:98-100`): a vector `L : Fin n → ℕ`
with entries in `{1, …, n}` such that any two keys `i < j` with `L i = L j` are separated
by a key `r` (`i < r < j`) with `L r < L i`. -/
def IsBSTLevelVector {n : ℕ} (L : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, 1 ≤ L i ∧ L i ≤ n) ∧
    ∀ i j : Fin n, i < j → L i = L j → ∃ r : Fin n, i < r ∧ r < j ∧ L r < L i

/-- Constructor for `IsBSTLevelVector`. -/
theorem IsBSTLevelVector.mk {n : ℕ} {L : Fin n → ℕ}
    (hb : ∀ i : Fin n, 1 ≤ L i ∧ L i ≤ n)
    (hs : ∀ i j : Fin n, i < j → L i = L j → ∃ r : Fin n, i < r ∧ r < j ∧ L r < L i) :
    IsBSTLevelVector L :=
  ⟨hb, hs⟩

/-- Level range projection `1 ≤ L i ∧ L i ≤ n` for an `IsBSTLevelVector`. -/
theorem IsBSTLevelVector.bounds {n : ℕ} {L : Fin n → ℕ} (h : IsBSTLevelVector L) (i : Fin n) :
    1 ≤ L i ∧ L i ≤ n :=
  h.1 i

/-- Separation projection for an `IsBSTLevelVector`. -/
theorem IsBSTLevelVector.sep {n : ℕ} {L : Fin n → ℕ} (h : IsBSTLevelVector L)
    {i j : Fin n} (hij : i < j) (heq : L i = L j) :
    ∃ r : Fin n, i < r ∧ r < j ∧ L r < L i :=
  h.2 i j hij heq

/-- The 1-indexed level vector of a `BinaryTree ℕ` on keys `1, …, n`: key `i : Fin n`
corresponds to integer key `i.1 + 1`, and its level is `searchVisits (i.1 + 1) t`
(with root at level `1`). -/
@[expose] def bstLevelVec (n : ℕ) (t : BinaryTree ℕ) (i : Fin n) : ℕ :=
  searchVisits (i.1 + 1) t

/-- Entrywise evaluation of `bstLevelVec n t` in terms of `searchVisits`. -/
theorem bstLevelVec_eq_searchVisits (n : ℕ) (t : BinaryTree ℕ) (i : Fin n) :
    bstLevelVec n t i = searchVisits (i.1 + 1) t :=
  rfl

/-- Access weight function on `ℕ` obtained by zero-extending `F : Fin n → β` from keys
`1, …, n`. -/
@[expose] def padFreq {β : Type*} [Zero β] {n : ℕ} (F : Fin n → β) (k : ℕ) : β :=
  if h : 1 ≤ k ∧ k ≤ n then F ⟨k - 1, by omega⟩ else 0

/-- Zero-extension `padFreq F` preserves nonnegativity. -/
theorem padFreq_nonneg {n : ℕ} {F : Fin n → ℝ} (hF : ∀ i, 0 ≤ F i) (k : ℕ) :
    0 ≤ padFreq F k := by
  unfold padFreq
  split_ifs
  · exact hF _
  · exact le_rfl

/-- Interval weight `knuthWeight (padFreq F) 0` for successful searches only (`q = 0`). -/
@[expose] def bstIntervalWeight {β : Type*} [AddCommMonoid β] {n : ℕ} (F : Fin n → β) :
    ℕ → ℕ → β :=
  knuthWeight (padFreq F) (fun _ => 0)

/-- Real-valued average BST cost `∑ i, L i * F i`. -/
@[expose] def bstCost {n : ℕ} (L : Fin n → ℕ) (F : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (L i : ℝ) * F i

/-- Sum representation of real-valued BST cost `bstCost L F`. -/
theorem bstCost_eq_sum {n : ℕ} (L : Fin n → ℕ) (F : Fin n → ℝ) :
    bstCost L F = ∑ i : Fin n, (L i : ℝ) * F i :=
  rfl

/-- Natural-number weighted BST cost `∑ i, L i * F i`. -/
@[expose] def bstCostNat {n : ℕ} (L : Fin n → ℕ) (F : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, L i * F i

/-- Sum representation of natural-number BST cost `bstCostNat L F`. -/
theorem bstCostNat_eq_sum {n : ℕ} (L : Fin n → ℕ) (F : Fin n → ℕ) :
    bstCostNat L F = ∑ i : Fin n, L i * F i :=
  rfl

/-- Sum representation of natural-number BST cost for a genuine tree `t`. -/
theorem bstCostNat_bstLevelVec_eq_sum {n : ℕ} (t : BinaryTree ℕ) (F : Fin n → ℕ) :
    bstCostNat (bstLevelVec n t) F = ∑ i : Fin n, searchVisits (i.1 + 1) t * F i :=
  rfl

/-- Optimal real-valued BST cost for frequency vector `F : Fin n → ℝ`, via Knuth's
interval recurrence `Cslib.Algorithms.Lean.OptimalBST.optCost`. -/
noncomputable def optBSTCost {n : ℕ} (F : Fin n → ℝ) : ℝ :=
  optCost (bstIntervalWeight F) 0 n

/-- Optimal natural-number weighted BST cost for frequency vector `F : Fin n → ℕ`. -/
@[expose] def optBSTCostNat {n : ℕ} (F : Fin n → ℕ) : ℕ :=
  optCost (bstIntervalWeight F) 0 n

/-- Optimal BST for real frequency vector `F : Fin n → ℝ`. -/
noncomputable def optBSTTree {n : ℕ} (F : Fin n → ℝ) : BinaryTree ℕ :=
  optTree (bstIntervalWeight F) 0 n

/-- Optimal BST for natural-number frequency vector `F : Fin n → ℕ`. -/
@[expose] def optBSTTreeNat {n : ℕ} (F : Fin n → ℕ) : BinaryTree ℕ :=
  optTree (bstIntervalWeight F) 0 n

/-- Exact search-visit depth of a key inside a subtree `IsBST a b t`: `1 ≤ searchVisits x t`
and `searchVisits x t ≤ b - a`. -/
theorem searchVisits_bounds_of_isBST {a b x : ℕ} {t : BinaryTree ℕ}
    (h : IsBST a b t) (hx1 : a < x) (hx2 : x ≤ b) :
    1 ≤ searchVisits x t ∧ searchVisits x t ≤ b - a := by
  induction h with
  | nil i => omega
  | @node i j k l r hik hkj hl hr ihl ihr =>
    simp only [searchVisits]
    by_cases hlt : x < k
    · rw [ite_eq_left hlt]
      have ⟨h1, h2⟩ := ihl hx1 (by omega)
      omega
    · rw [ite_eq_right hlt]
      by_cases hgt : k < x
      · rw [ite_eq_left hgt]
        have ⟨h1, h2⟩ := ihr hgt hx2
        omega
      · rw [ite_eq_right hgt]
        omega

/-- In a BST `IsBST a b t`, any two keys `x < y` in `(a, b]` with equal `searchVisits`
are separated by a key `z` (`x < z < y`) with strictly smaller `searchVisits`. -/
theorem exists_lt_searchVisits_between_of_isBST {a b : ℕ} {t : BinaryTree ℕ}
    (h : IsBST a b t) :
    ∀ x y, a < x → x < y → y ≤ b → searchVisits x t = searchVisits y t →
      ∃ z, x < z ∧ z < y ∧ searchVisits z t < searchVisits x t := by
  induction h with
  | nil i => intro x y hx hxy hy; omega
  | @node i j k l r hik hkj hl hr ihl ihr =>
    intro x y hx hxy hy heq
    by_cases hxk : x < k
    · by_cases hyk : y < k
      · simp only [searchVisits, ite_eq_left hxk, ite_eq_left hyk] at heq
        obtain ⟨z, hxz, hzy, hzlt⟩ := ihl x y hx hxy (by omega) (by omega)
        refine ⟨z, hxz, hzy, ?_⟩
        simp only [searchVisits, ite_eq_left (by omega : z < k), ite_eq_left hxk]
        omega
      · by_cases hyk' : k < y
        · refine ⟨k, hxk, hyk', ?_⟩
          have ⟨h1, _⟩ := searchVisits_bounds_of_isBST hl hx (by omega)
          simp only [searchVisits, lt_irrefl, ↓reduceIte, ite_eq_left hxk]
          omega
        · have hyek : y = k := by omega
          subst hyek
          have ⟨h1, _⟩ := searchVisits_bounds_of_isBST hl hx (by omega)
          simp only [searchVisits, ite_eq_left hxk, lt_irrefl, ↓reduceIte] at heq
          omega
    · by_cases hkx : k < x
      · simp only [searchVisits, ite_eq_right hxk, ite_eq_left hkx,
          ite_eq_right (by omega : ¬ y < k), ite_eq_left (by omega : k < y)] at heq
        obtain ⟨z, hxz, hzy, hzlt⟩ := ihr x y hkx hxy hy (by omega)
        refine ⟨z, hxz, hzy, ?_⟩
        simp only [searchVisits, ite_eq_right (by omega : ¬ z < k),
          ite_eq_left (by omega : k < z), ite_eq_right hxk, ite_eq_left hkx]
        omega
      · have hxek : x = k := by omega
        subst hxek
        have ⟨h1, _⟩ := searchVisits_bounds_of_isBST hr hxy hy
        simp only [searchVisits, lt_irrefl, ↓reduceIte, ite_eq_right (by omega : ¬ y < x),
          ite_eq_left hxy] at heq
        omega

/-- Every genuine binary search tree `IsBST 0 n t` produces a level vector satisfying
Definition 1 (`IsBSTLevelVector`). -/
theorem bstLevelVec_isBSTLevelVector {n : ℕ} {t : BinaryTree ℕ} (h : IsBST 0 n t) :
    IsBSTLevelVector (bstLevelVec n t) := by
  refine ⟨fun i => ?_, fun i j hij heq => ?_⟩
  · have hb := searchVisits_bounds_of_isBST h (x := i.1 + 1) (by omega) (by omega)
    simpa [bstLevelVec] using hb
  · obtain ⟨z, hxz, hzy, hzlt⟩ := exists_lt_searchVisits_between_of_isBST h
      (i.1 + 1) (j.1 + 1) (by omega) (by omega) (by omega) heq
    refine ⟨⟨z - 1, by omega⟩, by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega, ?_⟩
    have hz : z - 1 + 1 = z := by omega
    simpa [bstLevelVec, hz] using hzlt

/-- Any vector on `(i, j]` satisfying the separation property has a unique minimizer on every
nonempty subinterval, yielding a genuine `IsBST i j t` whose `searchVisits` is bounded by it. -/
private theorem exists_isBST_le_of_sep {f : ℕ → ℕ} {d : ℕ} :
    ∀ k i j, j - i = k → i ≤ j →
      (∀ x, i < x → x ≤ j → d < f x) →
      (∀ x y, i < x → x < y → y ≤ j → f x = f y → ∃ z, x < z ∧ z < y ∧ f z < f x) →
      ∃ t : BinaryTree ℕ, IsBST i j t ∧
        ∀ x, i < x → x ≤ j → d + searchVisits x t ≤ f x := by
  intro k
  induction k using Nat.strong_induction_on generalizing d with
  | ind k ih =>
    intro i j hk hij hlow hsep
    by_cases hlt : i < j
    · have hne : (Ioc i j).Nonempty := nonempty_Ioc.2 hlt
      obtain ⟨r, hr_mem, hr_min⟩ := exists_min_image (Ioc i j) f hne
      rw [mem_Ioc] at hr_mem
      have hr_uniq : ∀ x, i < x → x ≤ j → x ≠ r → f r < f x := by
        intro x hx1 hx2 hne'
        have hle : f r ≤ f x := hr_min x (mem_Ioc.2 ⟨hx1, hx2⟩)
        by_contra hnot
        have heq : f r = f x := by omega
        rcases lt_or_gt_of_ne hne' with hxr | hrx
        · obtain ⟨z, h1, h2, h3⟩ := hsep x r hx1 hxr hr_mem.2 heq.symm
          have := hr_min z (mem_Ioc.2 ⟨by omega, by omega⟩)
          omega
        · obtain ⟨z, h1, h2, h3⟩ := hsep r x hr_mem.1 hrx hx2 heq
          have := hr_min z (mem_Ioc.2 ⟨by omega, by omega⟩)
          omega
      have hfr : d + 1 ≤ f r := by have := hlow r hr_mem.1 hr_mem.2; omega
      obtain ⟨tl, htl_bst, htl_le⟩ := ih (r - 1 - i) (by omega) (d := d + 1)
        i (r - 1) rfl (by omega)
        (fun x hx1 hx2 => by
          have := hr_uniq x hx1 (by omega) (by omega); omega)
        (fun x y h1 h2 h3 => hsep x y h1 h2 (by omega))
      obtain ⟨tr, htr_bst, htr_le⟩ := ih (j - r) (by omega) (d := d + 1)
        r j rfl hr_mem.2
        (fun x hx1 hx2 => by
          have := hr_uniq x (by omega) hx2 (by omega); omega)
        (fun x y h1 h2 h3 => hsep x y (by omega) h2 h3)
      refine ⟨.node r tl tr, .node hr_mem.1 hr_mem.2 htl_bst htr_bst, fun x hx1 hx2 => ?_⟩
      simp only [searchVisits]
      by_cases hxr : x < r
      · rw [ite_eq_left hxr]
        have := htl_le x hx1 (by omega)
        omega
      · rw [ite_eq_right hxr]
        by_cases hrx : r < x
        · rw [ite_eq_left hrx]
          have := htr_le x hrx hx2
          omega
        · rw [ite_eq_right hrx]
          have hxeq : x = r := by omega
          subst hxeq; omega
    · have hij_eq : i = j := by omega
      subst hij_eq
      exact ⟨.nil, .nil i, fun x hx1 hx2 => by omega⟩

/-- Every `IsBSTLevelVector L` is dominated componentwise by a genuine BST `t` (`IsBST 0 n t`),
i.e., `∀ i, bstLevelVec n t i ≤ L i`. -/
theorem exists_isBST_le_of_isBSTLevelVector {n : ℕ} {L : Fin n → ℕ}
    (hL : IsBSTLevelVector L) :
    ∃ t : BinaryTree ℕ, IsBST 0 n t ∧ ∀ i : Fin n, bstLevelVec n t i ≤ L i := by
  let f : ℕ → ℕ := fun x => if h : 1 ≤ x ∧ x ≤ n then L ⟨x - 1, by omega⟩ else 0
  have hf : ∀ x (h1 : 1 ≤ x) (h2 : x ≤ n), f x = L ⟨x - 1, by omega⟩ := fun x h1 h2 =>
    dite_eq_left ⟨h1, h2⟩
  obtain ⟨t, ht, hle⟩ := exists_isBST_le_of_sep (f := f) (d := 0) n 0 n (by omega) (Nat.zero_le n)
    (fun x hx1 hx2 => by
      rw [hf x (by omega) hx2]
      have := (hL.1 ⟨x - 1, by omega⟩).1
      omega)
    (fun x y hx hxy hy heq => by
      rw [hf x (by omega) (by omega), hf y (by omega) hy] at heq
      obtain ⟨r, hr1, hr2, hrlt⟩ := hL.2 ⟨x - 1, by omega⟩ ⟨y - 1, by omega⟩
        (by simp [Fin.lt_def]; omega) heq
      refine ⟨r.1 + 1, by simp [Fin.lt_def] at hr1; omega, by simp [Fin.lt_def] at hr2; omega, ?_⟩
      rw [hf (r.1 + 1) (by omega) r.2, hf x (by omega) (by omega)]
      simpa using hrlt)
  refine ⟨t, ht, fun i => ?_⟩
  have h1 := hle (i.1 + 1) (by omega) (by omega)
  rw [hf (i.1 + 1) (by omega) i.2, zero_add] at h1
  simpa [bstLevelVec] using h1

/-- Exact agreement between `bstCost (bstLevelVec n t) F` and `OptimalBST.treeCost` with
`bstIntervalWeight F` on `ℝ`. -/
theorem bstCost_bstLevelVec_eq_treeCost {n : ℕ} (F : Fin n → ℝ) {t : BinaryTree ℕ}
    (ht : IsBST 0 n t) :
    bstCost (bstLevelVec n t) F = treeCost (bstIntervalWeight F) 0 n t := by
  rw [bstIntervalWeight, treeCost_knuthWeight (padFreq F) (fun _ => (0 : ℝ)) ht]
  simp only [smul_zero, sum_const_zero, add_zero, bstCost, nsmul_eq_mul, bstLevelVec]
  refine Finset.sum_nbij (fun i : Fin n => i.1 + 1) ?_ ?_ ?_ ?_
  · intro i _; rw [mem_Ioc]; exact ⟨Nat.succ_pos _, i.2⟩
  · intro i _ j _ hij; exact Fin.ext (Nat.succ.inj hij)
  · intro k hk
    rw [mem_coe, mem_Ioc] at hk
    refine ⟨⟨k - 1, by omega⟩, mem_coe.2 (mem_univ _), ?_⟩
    dsimp only; omega
  · intro i _
    have hp : padFreq F (i.1 + 1) = F i := by
      rw [padFreq, dite_eq_left ⟨by omega, i.2⟩]
      congr 1
    rw [hp]

/-- Exact agreement between `bstCostNat (bstLevelVec n t) F` and `OptimalBST.treeCost` with
`bstIntervalWeight F` on `ℕ`. -/
theorem bstCostNat_bstLevelVec_eq_treeCost {n : ℕ} (F : Fin n → ℕ) {t : BinaryTree ℕ}
    (ht : IsBST 0 n t) :
    bstCostNat (bstLevelVec n t) F = treeCost (bstIntervalWeight F) 0 n t := by
  rw [bstIntervalWeight, treeCost_knuthWeight (padFreq F) (fun _ => (0 : ℕ)) ht]
  simp only [smul_eq_mul, mul_zero, sum_const_zero, add_zero, bstCostNat, bstLevelVec]
  refine Finset.sum_nbij (fun i : Fin n => i.1 + 1) ?_ ?_ ?_ ?_
  · intro i _; rw [mem_Ioc]; exact ⟨Nat.succ_pos _, i.2⟩
  · intro i _ j _ hij; exact Fin.ext (Nat.succ.inj hij)
  · intro k hk
    rw [mem_coe, mem_Ioc] at hk
    refine ⟨⟨k - 1, by omega⟩, mem_coe.2 (mem_univ _), ?_⟩
    dsimp only; omega
  · intro i _
    have hp : padFreq F (i.1 + 1) = F i := by
      rw [padFreq, dite_eq_left ⟨by omega, i.2⟩]
      congr 1
    rw [hp]

/-- `optBSTTree F` equals `OptimalBST.optTree (bstIntervalWeight F) 0 n`. -/
theorem optBSTTree_eq_optTree {n : ℕ} (F : Fin n → ℝ) :
    optBSTTree F = optTree (bstIntervalWeight F) 0 n := by
  rfl

/-- `optBSTCost F` equals `OptimalBST.optCost (bstIntervalWeight F) 0 n`. -/
theorem optBSTCost_eq_optCost {n : ℕ} (F : Fin n → ℝ) :
    optBSTCost F = optCost (bstIntervalWeight F) 0 n := by
  rfl

/-- `optBSTTree F` is a valid BST on `1, …, n`. -/
theorem isBST_optBSTTree {n : ℕ} (F : Fin n → ℝ) : IsBST 0 n (optBSTTree F) :=
  isBST_optTree (bstIntervalWeight F) (Nat.zero_le n)

/-- `optBSTTree F` achieves `optBSTCost F`. -/
theorem bstCost_optBSTTree {n : ℕ} (F : Fin n → ℝ) :
    bstCost (bstLevelVec n (optBSTTree F)) F = optBSTCost F := by
  rw [bstCost_bstLevelVec_eq_treeCost F (isBST_optBSTTree F), optBSTTree,
    treeCost_optTree (bstIntervalWeight F) (Nat.zero_le n), optBSTCost]

/-- Every genuine BST has cost at least `optBSTCost F`. -/
theorem optBSTCost_le_bstCost {n : ℕ} (F : Fin n → ℝ) {t : BinaryTree ℕ} (ht : IsBST 0 n t) :
    optBSTCost F ≤ bstCost (bstLevelVec n t) F := by
  rw [bstCost_bstLevelVec_eq_treeCost F ht, optBSTCost]
  exact optCost_le_treeCost (bstIntervalWeight F) ht

/-- Monotonicity of `bstCost` in the level vector for nonnegative frequencies. -/
theorem bstCost_mono {n : ℕ} {L₁ L₂ : Fin n → ℕ} {F : Fin n → ℝ}
    (hF : ∀ i, 0 ≤ F i) (hL : ∀ i, L₁ i ≤ L₂ i) :
    bstCost L₁ F ≤ bstCost L₂ F := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hL i)) (hF i)

/-- Every Definition 1 `IsBSTLevelVector L` has cost at least `optBSTCost F` for any
nonnegative frequency vector `F`. -/
theorem optBSTCost_le_of_isBSTLevelVector {n : ℕ} {F : Fin n → ℝ} (hF : ∀ i, 0 ≤ F i)
    {L : Fin n → ℕ} (hL : IsBSTLevelVector L) :
    optBSTCost F ≤ bstCost L F := by
  obtain ⟨t, ht, hle⟩ := exists_isBST_le_of_isBSTLevelVector hL
  exact (optBSTCost_le_bstCost F ht).trans (bstCost_mono hF hle)

/-- `optBSTTreeNat F` is a valid BST on `1, …, n`. -/
theorem isBST_optBSTTreeNat {n : ℕ} (F : Fin n → ℕ) : IsBST 0 n (optBSTTreeNat F) :=
  isBST_optTree (bstIntervalWeight F) (Nat.zero_le n)

/-- `optBSTTreeNat F` achieves `optBSTCostNat F`. -/
theorem bstCostNat_optBSTTreeNat {n : ℕ} (F : Fin n → ℕ) :
    bstCostNat (bstLevelVec n (optBSTTreeNat F)) F = optBSTCostNat F := by
  rw [bstCostNat_bstLevelVec_eq_treeCost F (isBST_optBSTTreeNat F), optBSTTreeNat,
    treeCost_optTree (bstIntervalWeight F) (Nat.zero_le n), optBSTCostNat]

/-- Every genuine BST has natural-number cost at least `optBSTCostNat F`. -/
theorem optBSTCostNat_le_bstCostNat {n : ℕ} (F : Fin n → ℕ) {t : BinaryTree ℕ}
    (ht : IsBST 0 n t) :
    optBSTCostNat F ≤ bstCostNat (bstLevelVec n t) F := by
  rw [bstCostNat_bstLevelVec_eq_treeCost F ht, optBSTCostNat]
  exact optCost_le_treeCost (bstIntervalWeight F) ht

/-- Every Definition 1 `IsBSTLevelVector L` has natural-number cost at least `optBSTCostNat F`. -/
theorem optBSTCostNat_le_of_isBSTLevelVector {n : ℕ} (F : Fin n → ℕ)
    {L : Fin n → ℕ} (hL : IsBSTLevelVector L) :
    optBSTCostNat F ≤ bstCostNat L F := by
  obtain ⟨t, ht, hle⟩ := exists_isBST_le_of_isBSTLevelVector hL
  refine (optBSTCostNat_le_bstCostNat F ht).trans ?_
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hle i)

/-- Under nonnegative frequencies, `optBSTCost F` is at least `∑ i, F i`. -/
theorem sum_le_optBSTCost {n : ℕ} {F : Fin n → ℝ} (hF : ∀ i, 0 ≤ F i) :
    ∑ i : Fin n, F i ≤ optBSTCost F := by
  rw [← bstCost_optBSTTree F]
  have hlv := bstLevelVec_isBSTLevelVector (isBST_optBSTTree F)
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (1 : ℝ) ≤ (bstLevelVec n (optBSTTree F) i : ℝ) := by
    exact_mod_cast (hlv.1 i).1
  nlinarith [hF i]

/-! ## Multi-scenario robust BST performance metrics (`main.tex:110-132`) -/

/-- Worst-case cost of BST level vector `L` across `k` scenarios `F : Fin k → Fin n → ℝ`. -/
noncomputable def bstWorstCost {k n : ℕ} (hk : 0 < k) (L : Fin n → ℕ)
    (F : Fin k → Fin n → ℝ) : ℝ :=
  univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hk)) (fun s => bstCost L (F s))

/-- Competitive ratio of BST level vector `L` across `k` scenarios `F : Fin k → Fin n → ℝ`. -/
noncomputable def bstCompetitiveRatio {k n : ℕ} (hk : 0 < k) (L : Fin n → ℕ)
    (F : Fin k → Fin n → ℝ) : ℝ :=
  univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hk))
    (fun s => bstCost L (F s) / optBSTCost (F s))

/-- Regret of BST level vector `L` across `k` scenarios `F : Fin k → Fin n → ℝ`. -/
noncomputable def bstRegret {k n : ℕ} (hk : 0 < k) (L : Fin n → ℕ)
    (F : Fin k → Fin n → ℝ) : ℝ :=
  univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hk))
    (fun s => bstCost L (F s) - optBSTCost (F s))

/-- Upper bound characterization for `bstWorstCost`. -/
theorem bstWorstCost_le_iff {k n : ℕ} (hk : 0 < k) (L : Fin n → ℕ)
    (F : Fin k → Fin n → ℝ) (c : ℝ) :
    bstWorstCost hk L F ≤ c ↔ ∀ s : Fin k, bstCost L (F s) ≤ c := by
  simp [bstWorstCost]

/-- Single-scenario lower bound on `bstWorstCost`. -/
theorem le_bstWorstCost {k n : ℕ} (hk : 0 < k) (L : Fin n → ℕ)
    (F : Fin k → Fin n → ℝ) (s : Fin k) :
    bstCost L (F s) ≤ bstWorstCost hk L F :=
  Finset.le_sup' (f := fun s' => bstCost L (F s')) (mem_univ s)

/-- Upper bound characterization for `bstCompetitiveRatio`. -/
theorem bstCompetitiveRatio_le_iff {k n : ℕ} (hk : 0 < k) (L : Fin n → ℕ)
    (F : Fin k → Fin n → ℝ) (c : ℝ) :
    bstCompetitiveRatio hk L F ≤ c ↔ ∀ s : Fin k, bstCost L (F s) / optBSTCost (F s) ≤ c := by
  simp [bstCompetitiveRatio]

/-- Single-scenario lower bound on `bstCompetitiveRatio`. -/
theorem le_bstCompetitiveRatio {k n : ℕ} (hk : 0 < k) (L : Fin n → ℕ)
    (F : Fin k → Fin n → ℝ) (s : Fin k) :
    bstCost L (F s) / optBSTCost (F s) ≤ bstCompetitiveRatio hk L F :=
  Finset.le_sup' (f := fun s' => bstCost L (F s') / optBSTCost (F s')) (mem_univ s)

/-- Upper bound characterization for `bstRegret`. -/
theorem bstRegret_le_iff {k n : ℕ} (hk : 0 < k) (L : Fin n → ℕ)
    (F : Fin k → Fin n → ℝ) (c : ℝ) :
    bstRegret hk L F ≤ c ↔ ∀ s : Fin k, bstCost L (F s) - optBSTCost (F s) ≤ c := by
  simp [bstRegret]

/-- Single-scenario lower bound on `bstRegret`. -/
theorem le_bstRegret {k n : ℕ} (hk : 0 < k) (L : Fin n → ℕ)
    (F : Fin k → Fin n → ℝ) (s : Fin k) :
    bstCost L (F s) - optBSTCost (F s) ≤ bstRegret hk L F :=
  Finset.le_sup' (f := fun s' => bstCost L (F s') - optBSTCost (F s')) (mem_univ s)

/-! ## Level capacity bounds for binary search trees -/

/-- In any `IsBST a b t`, the number of keys at exact `searchVisits` depth `d` is at most
`2 ^ (d - 1)` for `d ≥ 1` (and `0` for `d = 0`). -/
theorem card_searchVisits_eq_le {a b : ℕ} {t : BinaryTree ℕ} (h : IsBST a b t) :
    ∀ d : ℕ, ((Ioc a b).filter fun x => searchVisits x t = d).card ≤
      if d = 0 then 0 else 2 ^ (d - 1) := by
  induction h with
  | nil i =>
    intro d
    simp only [Ioc_self, filter_empty, card_empty, Nat.zero_le]
  | @node i j k l r hik hkj hl hr ihl ihr =>
    intro d
    cases d with
    | zero =>
      simp only [↓reduceIte, Nat.le_zero, card_eq_zero, filter_eq_empty_iff, mem_Ioc]
      intro x hx
      have := (searchVisits_bounds_of_isBST (.node hik hkj hl hr) hx.1 hx.2).1
      omega
    | succ d' =>
      cases d' with
      | zero =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.sub_self, pow_zero]
        have hsub : ((Ioc i j).filter fun x => searchVisits x (.node k l r) = 1) ⊆ {k} := by
          intro x hx
          simp only [mem_filter, mem_Ioc, mem_singleton] at hx ⊢
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp only [searchVisits, ite_eq_left hlt] at hx
            have := (searchVisits_bounds_of_isBST hl hx.1.1 (by omega)).1
            omega
          · simp only [searchVisits, ite_eq_right (by omega : ¬ x < k), ite_eq_left hgt] at hx
            have := (searchVisits_bounds_of_isBST hr hgt hx.1.2).1
            omega
        exact (card_le_card hsub).trans (by simp)
      | succ d'' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at ihl ihr ⊢
        have hsub : ((Ioc i j).filter fun x => searchVisits x (.node k l r) = d'' + 1 + 1) ⊆
            ((Ioc i (k - 1)).filter fun x => searchVisits x l = d'' + 1) ∪
            ((Ioc k j).filter fun x => searchVisits x r = d'' + 1) := by
          intro x hx
          simp only [mem_filter, mem_Ioc, mem_union] at hx ⊢
          by_cases hlt : x < k
          · left
            simp only [searchVisits, ite_eq_left hlt] at hx
            exact ⟨⟨hx.1.1, by omega⟩, by omega⟩
          · right
            by_cases hgt : k < x
            · simp only [searchVisits, ite_eq_right hlt, ite_eq_left hgt] at hx
              exact ⟨⟨hgt, hx.1.2⟩, by omega⟩
            · simp only [searchVisits, ite_eq_right hlt, ite_eq_right hgt] at hx
              omega
        have hle := (card_le_card hsub).trans (card_union_le _ _)
        have hl' := ihl (d'' + 1)
        have hr' := ihr (d'' + 1)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at hl' hr'
        have hpow : 2 ^ (d'' + 1) = 2 ^ d'' + 2 ^ d'' := by ring
        omega

/-- In any genuine BST `IsBST 0 n t`, at most `2 ^ (d - 1)` keys lie at level `d ≥ 1`. -/
theorem card_bstLevelVec_eq_le {n : ℕ} {t : BinaryTree ℕ} (ht : IsBST 0 n t) {d : ℕ}
    (hd : 1 ≤ d) :
    (univ.filter fun i : Fin n => bstLevelVec n t i = d).card ≤ 2 ^ (d - 1) := by
  have h1 := card_searchVisits_eq_le ht d
  rw [ite_eq_right (by omega)] at h1
  refine le_trans ?_ h1
  refine Finset.card_le_card_of_injOn (fun i : Fin n => i.1 + 1) ?_ ?_
  · intro i hi
    simp only [mem_coe, mem_filter, mem_univ, true_and, mem_Ioc] at hi ⊢
    exact ⟨⟨Nat.succ_pos _, i.2⟩, hi⟩
  · intro i _ j _ hij; exact Fin.ext (Nat.succ.inj hij)

/-- In any genuine BST `IsBST 0 n t`, at most `2 ^ h - 1` keys lie at level `≤ h`. -/
theorem card_bstLevelVec_le_two_pow_sub_one {n : ℕ} {t : BinaryTree ℕ} (ht : IsBST 0 n t)
    (h : ℕ) :
    (univ.filter fun i : Fin n => bstLevelVec n t i ≤ h).card ≤ 2 ^ h - 1 := by
  induction h with
  | zero =>
    have hempty : (univ.filter fun i : Fin n => bstLevelVec n t i ≤ 0) = ∅ := by
      rw [filter_eq_empty_iff]
      intro i _
      have := (bstLevelVec_isBSTLevelVector ht).1 i
      omega
    rw [hempty, card_empty]; omega
  | succ h ih =>
    have hsplit : (univ.filter fun i : Fin n => bstLevelVec n t i ≤ h + 1) =
        (univ.filter fun i : Fin n => bstLevelVec n t i ≤ h) ∪
        (univ.filter fun i : Fin n => bstLevelVec n t i = h + 1) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
    rw [hsplit]
    have hle := card_union_le
      (univ.filter fun i : Fin n => bstLevelVec n t i ≤ h)
      (univ.filter fun i : Fin n => bstLevelVec n t i = h + 1)
    have heq := card_bstLevelVec_eq_le ht (d := h + 1) (by omega)
    simp only [Nat.add_sub_cancel] at heq
    have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
    have hpos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    omega

/-- In any `IsBSTLevelVector L`, at most `2 ^ h - 1` keys lie at level `≤ h`. -/
theorem card_level_le_two_pow_sub_one {n : ℕ} {L : Fin n → ℕ} (hL : IsBSTLevelVector L)
    (h : ℕ) :
    (univ.filter fun i : Fin n => L i ≤ h).card ≤ 2 ^ h - 1 := by
  obtain ⟨t, ht, hle⟩ := exists_isBST_le_of_isBSTLevelVector hL
  have hsub : (univ.filter fun i : Fin n => L i ≤ h) ⊆
      (univ.filter fun i : Fin n => bstLevelVec n t i ≤ h) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact (hle i).trans hi
  exact (card_le_card hsub).trans (card_bstLevelVec_le_two_pow_sub_one ht h)

/-- Clarification of Definition 1 (`main.tex:96-100`): the vector `![3, 1, 2]` satisfies
Definition 1 (`IsBSTLevelVector`), yet is not equal to `bstLevelVec 3 t` for any genuine
3-node BST `IsBST 0 3 t` (because key 1 skips level 2; it dominates the BST `![2, 1, 2]`). -/
theorem levelVec_not_exact_bst :
    IsBSTLevelVector (![3, 1, 2] : Fin 3 → ℕ) ∧
      ∀ t : BinaryTree ℕ, IsBST 0 3 t → bstLevelVec 3 t ≠ ![3, 1, 2] := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i j hij heq; fin_cases i <;> fin_cases j <;> simp_all
  · intro t ht hEq
    cases ht with
    | @node _ _ k l r hik hkj hl hr =>
      have hk_eq : k = 2 := by
        have h2 := congrFun hEq 1
        change 1 + (if 2 < k then searchVisits 2 l else if k < 2 then searchVisits 2 r else 0) =
          1 at h2
        by_cases hlt : 2 < k
        · rw [ite_eq_left hlt] at h2
          have := (searchVisits_bounds_of_isBST hl (x := 2) (by omega) (by omega)).1
          omega
        · rw [ite_eq_right hlt] at h2
          by_cases hgt : k < 2
          · rw [ite_eq_left hgt] at h2
            have := (searchVisits_bounds_of_isBST hr (x := 2) hgt (by omega)).1
            omega
          · omega
      subst hk_eq
      have h1 := congrFun hEq 0
      change 1 + (if 1 < 2 then searchVisits 1 l else if 2 < 1 then searchVisits 1 r else 0) =
        3 at h1
      rw [ite_eq_left (by omega : 1 < 2)] at h1
      have hb := (searchVisits_bounds_of_isBST hl (x := 1) (by omega) (by omega)).2
      omega

/-! ## Example 1 (`main.tex:136-189`): Incomparability of the three BST metrics -/

/-- Scenario 1 in Example 1: `F¹ = (0, 1/4, 3/4)`. -/
@[expose] noncomputable def ex1F1 : Fin 3 → ℝ := ![0, 1 / 4, 3 / 4]

/-- Scenario 2 in Example 1: `F² = (4/9, 2/9, 1/3)`. -/
@[expose] noncomputable def ex1F2 : Fin 3 → ℝ := ![4 / 9, 2 / 9, 1 / 3]

/-- Combined 2-scenario family for Example 1. -/
@[expose] noncomputable def ex1Scenarios : Fin 2 → Fin 3 → ℝ := ![ex1F1, ex1F2]

/-- Tree 1 of Example 1: right spine `a -- b -- c` with levels `(1, 2, 3)`. -/
@[expose] def ex1Tree1 : BinaryTree ℕ := .node 1 .nil (.node 2 .nil (.node 3 .nil .nil))

/-- Tree 2 of Example 1: `a -- c -- b` with levels `(1, 3, 2)`. -/
@[expose] def ex1Tree2 : BinaryTree ℕ := .node 1 .nil (.node 3 (.node 2 .nil .nil) .nil)

/-- Tree 3 of Example 1: `c -- a -- b` with levels `(2, 3, 1)`. -/
@[expose] def ex1Tree3 : BinaryTree ℕ := .node 3 (.node 1 .nil (.node 2 .nil .nil)) .nil

/-- Tree 4 of Example 1: balanced tree with root `b` and levels `(2, 1, 2)`. -/
@[expose] def ex1Tree4 : BinaryTree ℕ := .node 2 (.node 1 .nil .nil) (.node 3 .nil .nil)

/-- Tree 5 of Example 1: left spine `c -- b -- a` with levels `(3, 2, 1)`. -/
@[expose] def ex1Tree5 : BinaryTree ℕ := .node 3 (.node 2 (.node 1 .nil .nil) .nil) .nil

/-- Exhaustive classification: every genuine 3-node BST `IsBST 0 3 t` is one of the 5 trees
`ex1Tree1, …, ex1Tree5`. -/
theorem isBST_three_eq {t : BinaryTree ℕ} (ht : IsBST 0 3 t) :
    t = ex1Tree1 ∨ t = ex1Tree2 ∨ t = ex1Tree3 ∨ t = ex1Tree4 ∨ t = ex1Tree5 := by
  cases ht with
  | @node _ _ k l r hik hkj hl hr =>
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl
    · cases hl with
      | nil =>
        cases hr with
        | @node _ _ k2 l2 r2 h1 h2 hl2 hr2 =>
          have hk2 : k2 = 2 ∨ k2 = 3 := by omega
          rcases hk2 with rfl | rfl
          · cases hl2 with
            | nil =>
              cases hr2 with
              | @node _ _ k3 l3 r3 h3 h4 hl3 hr3 =>
                have hk3 : k3 = 3 := by omega
                subst hk3
                cases hl3 with
                | nil =>
                  cases hr3 with
                  | nil => exact Or.inl rfl
                  | node _ _ _ _ => omega
                | node _ _ _ _ => omega
            | node _ _ _ _ => omega
          · cases hr2 with
            | nil =>
              cases hl2 with
              | @node _ _ k3 l3 r3 h3 h4 hl3 hr3 =>
                have hk3 : k3 = 2 := by omega
                subst hk3
                cases hl3 with
                | nil =>
                  cases hr3 with
                  | nil => exact Or.inr (Or.inl rfl)
                  | node _ _ _ _ => omega
                | node _ _ _ _ => omega
            | node _ _ _ _ => omega
      | node _ _ _ _ => omega
    · cases hl with
      | @node _ _ k1 l1 r1 h1 h2 hl1 hr1 =>
        have hk1 : k1 = 1 := by omega
        subst hk1
        cases hl1 with
        | nil =>
          cases hr1 with
          | nil =>
            cases hr with
            | @node _ _ k2 l2 r2 h3 h4 hl2 hr2 =>
              have hk2 : k2 = 3 := by omega
              subst hk2
              cases hl2 with
              | nil =>
                cases hr2 with
                | nil => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                | node _ _ _ _ => omega
              | node _ _ _ _ => omega
          | node _ _ _ _ => omega
        | node _ _ _ _ => omega
    · cases hr with
      | nil =>
        cases hl with
        | @node _ _ k1 l1 r1 h1 h2 hl1 hr1 =>
          have hk1 : k1 = 1 ∨ k1 = 2 := by omega
          rcases hk1 with rfl | rfl
          · cases hl1 with
            | nil =>
              cases hr1 with
              | @node _ _ k2 l2 r2 h3 h4 hl2 hr2 =>
                have hk2 : k2 = 2 := by omega
                subst hk2
                cases hl2 with
                | nil =>
                  cases hr2 with
                  | nil => exact Or.inr (Or.inr (Or.inl rfl))
                  | node _ _ _ _ => omega
                | node _ _ _ _ => omega
            | node _ _ _ _ => omega
          · cases hr1 with
            | nil =>
              cases hl1 with
              | @node _ _ k2 l2 r2 h3 h4 hl2 hr2 =>
                have hk2 : k2 = 1 := by omega
                subst hk2
                cases hl2 with
                | nil =>
                  cases hr2 with
                  | nil => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
                  | node _ _ _ _ => omega
                | node _ _ _ _ => omega
            | node _ _ _ _ => omega
      | node _ _ _ _ => omega

/-- Exact costs of all five BSTs in Example 1 (`main.tex:136-189`) under `F¹ = (0, 1/4, 3/4)`
and `F² = (4/9, 2/9, 1/3)`. Note that `ex1Tree3` (`c -- a -- b`, levels `(2, 3, 1)`) has
costs `(3/2, 17/9)` while `ex1Tree4` (`a -- b -- c` balanced, levels `(2, 1, 2)`) has costs
`(7/4, 16/9)` (the TikZ diagrams for columns 3 and 4 in `main.tex:156-169` are transposed
relative to the numerical table below them). -/
theorem example1_costs :
    bstCost (bstLevelVec 3 ex1Tree1) ex1F1 = 11 / 4 ∧
    bstCost (bstLevelVec 3 ex1Tree1) ex1F2 = 17 / 9 ∧
    bstCost (bstLevelVec 3 ex1Tree2) ex1F1 = 9 / 4 ∧
    bstCost (bstLevelVec 3 ex1Tree2) ex1F2 = 16 / 9 ∧
    bstCost (bstLevelVec 3 ex1Tree3) ex1F1 = 3 / 2 ∧
    bstCost (bstLevelVec 3 ex1Tree3) ex1F2 = 17 / 9 ∧
    bstCost (bstLevelVec 3 ex1Tree4) ex1F1 = 7 / 4 ∧
    bstCost (bstLevelVec 3 ex1Tree4) ex1F2 = 16 / 9 ∧
    bstCost (bstLevelVec 3 ex1Tree5) ex1F1 = 5 / 4 ∧
    bstCost (bstLevelVec 3 ex1Tree5) ex1F2 = 19 / 9 := by
  simp only [bstCost, Fin.sum_univ_three, bstLevelVec, ex1F1, ex1F2,
    ex1Tree1, ex1Tree2, ex1Tree3, ex1Tree4, ex1Tree5, searchVisits]
  norm_num

/-- Optimal single-scenario BST costs in Example 1: `OPT(F¹) = 5/4` and `OPT(F²) = 16/9`. -/
theorem example1_optCosts :
    optBSTCost ex1F1 = 5 / 4 ∧ optBSTCost ex1F2 = 16 / 9 := by
  have hc := example1_costs
  have hIs2 : IsBST 0 3 ex1Tree2 :=
    .node (by omega) (by omega) (.nil 0)
      (.node (by omega) (by omega) (.node (by omega) (by omega) (.nil 1) (.nil 2)) (.nil 3))
  have hIs5 : IsBST 0 3 ex1Tree5 :=
    .node (by omega) (by omega)
      (.node (by omega) (by omega) (.node (by omega) (by omega) (.nil 0) (.nil 1)) (.nil 2))
      (.nil 3)
  constructor
  · apply le_antisymm
    · rw [← hc.2.2.2.2.2.2.2.2.1]; exact optBSTCost_le_bstCost ex1F1 hIs5
    · rw [← bstCost_optBSTTree ex1F1]
      rcases isBST_three_eq (isBST_optBSTTree ex1F1) with h | h | h | h | h <;>
        rw [h] <;> linarith
  · apply le_antisymm
    · rw [← hc.2.2.2.1]; exact optBSTCost_le_bstCost ex1F2 hIs2
    · rw [← bstCost_optBSTTree ex1F2]
      rcases isBST_three_eq (isBST_optBSTTree ex1F2) with h | h | h | h | h <;>
        rw [h] <;> linarith

/-- Main conclusion of Example 1 (`main.tex:134-189`): on `ex1Scenarios`, the three metrics
have strictly distinct unique optimal BSTs — `ex1Tree4` uniquely minimizes worst-case cost
(`16/9`), `ex1Tree5` uniquely minimizes competitive ratio (`19/16`), and `ex1Tree3` uniquely
minimizes regret (`1/4`). -/
theorem example1_distinct_optima :
    (∀ t, IsBST 0 3 t → t ≠ ex1Tree4 →
      bstWorstCost (by omega) (bstLevelVec 3 ex1Tree4) ex1Scenarios <
        bstWorstCost (by omega) (bstLevelVec 3 t) ex1Scenarios) ∧
    (∀ t, IsBST 0 3 t → t ≠ ex1Tree5 →
      bstCompetitiveRatio (by omega) (bstLevelVec 3 ex1Tree5) ex1Scenarios <
        bstCompetitiveRatio (by omega) (bstLevelVec 3 t) ex1Scenarios) ∧
    (∀ t, IsBST 0 3 t → t ≠ ex1Tree3 →
      bstRegret (by omega) (bstLevelVec 3 ex1Tree3) ex1Scenarios <
        bstRegret (by omega) (bstLevelVec 3 t) ex1Scenarios) := by
  have hc := example1_costs
  have ho := example1_optCosts
  have hsup : ∀ f : Fin 2 → ℝ,
      univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (by omega))) f =
        max (f 0) (f 1) := by
    intro f
    apply le_antisymm
    · apply Finset.sup'_le; intro s _; fin_cases s
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (Finset.le_sup' f (mem_univ 0)) (Finset.le_sup' f (mem_univ 1))
  refine ⟨fun t ht hne => ?_, fun t ht hne => ?_, fun t ht hne => ?_⟩
  · simp only [bstWorstCost, hsup, ex1Scenarios, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases isBST_three_eq ht with rfl | rfl | rfl | rfl | rfl
    · rw [hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.1, hc.2.1]; norm_num
    · rw [hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.1, hc.2.2.2.1]; norm_num
    · rw [hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1]; norm_num
    · exact absurd rfl hne
    · rw [hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.2.2]; norm_num
  · simp only [bstCompetitiveRatio, hsup, ex1Scenarios, Matrix.cons_val_zero, Matrix.cons_val_one,
      ho.1, ho.2]
    rcases isBST_three_eq ht with rfl | rfl | rfl | rfl | rfl
    · rw [hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2, hc.1, hc.2.1]; norm_num
    · rw [hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2, hc.2.2.1, hc.2.2.2.1]; norm_num
    · rw [hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2, hc.2.2.2.2.1, hc.2.2.2.2.2.1]; norm_num
    · rw [hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2, hc.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.1]; norm_num
    · exact absurd rfl hne
  · simp only [bstRegret, hsup, ex1Scenarios, Matrix.cons_val_zero, Matrix.cons_val_one,
      ho.1, ho.2]
    rcases isBST_three_eq ht with rfl | rfl | rfl | rfl | rfl
    · rw [hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.1, hc.2.1]; norm_num
    · rw [hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.1, hc.2.2.2.1]; norm_num
    · exact absurd rfl hne
    · rw [hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1]; norm_num
    · rw [hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2]; norm_num

/-! ## Mixed-Integer Linear Program for Robust BSTs (`main.tex:746-757`) -/

/-- Feasibility of a binary assignment `x : Fin n → Fin n → ℕ` (where `x ℓ i = 1` iff key `i`
is assigned to level `ℓ.1 + 1`) and cost bound `C : ℝ` for the Robust BST MILP
(`\label{LP:select}`, `main.tex:746-757`). -/
def BST_MILP_Feasible {k n : ℕ} (F : Fin k → Fin n → ℝ) (x : Fin n → Fin n → ℕ) (C : ℝ) : Prop :=
  (∀ ℓ i : Fin n, x ℓ i = 0 ∨ x ℓ i = 1) ∧
  (∀ i : Fin n, ∑ ℓ : Fin n, x ℓ i = 1) ∧
  (∀ i j ℓ : Fin n, i < j →
    (x ℓ i + x ℓ j : ℤ) - 1 ≤
      ∑ r ∈ univ.filter (fun r : Fin n => i < r ∧ r < j),
        ∑ u ∈ univ.filter (fun u : Fin n => u < ℓ), (x u r : ℤ)) ∧
  (∀ s : Fin k, ∑ ℓ : Fin n, ∑ i : Fin n, F s i * ((ℓ.1 + 1 : ℕ) : ℝ) * (x ℓ i : ℝ) ≤ C)

/-- Exact equivalence between the Robust BST MILP (`main.tex:746-757`) and Definition 1 level
vectors of worst-case cost at most `C`. -/
theorem bst_milp_feasible_iff {k n : ℕ} (F : Fin k → Fin n → ℝ) (C : ℝ) :
    (∃ x : Fin n → Fin n → ℕ, BST_MILP_Feasible F x C) ↔
      ∃ L : Fin n → ℕ, IsBSTLevelVector L ∧ ∀ s : Fin k, bstCost L (F s) ≤ C := by
  classical
  constructor
  · rintro ⟨x, hbin, hsel, hbst, hub⟩
    have huniq : ∀ i : Fin n, ∃! ℓ : Fin n, x ℓ i = 1 := by
      intro i
      have hne : (univ.filter fun ℓ : Fin n => x ℓ i = 1).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        have hzero : ∀ ℓ : Fin n, x ℓ i = 0 := fun ℓ => by
          rcases hbin ℓ i with h0 | h1
          · exact h0
          · exfalso; have : ℓ ∈ (∅ : Finset (Fin n)) := hemp ▸ mem_filter.2 ⟨mem_univ _, h1⟩
            simp at this
        have := hsel i
        simp [hzero] at this
      obtain ⟨ℓ, hℓ⟩ := hne
      rw [mem_filter] at hℓ
      refine ⟨ℓ, hℓ.2, fun ℓ' hℓ' => ?_⟩
      by_contra hne'
      have hsum := hsel i
      have hge : x ℓ i + x ℓ' i ≤ ∑ u : Fin n, x u i := by
        have hsub : ({ℓ, ℓ'} : Finset (Fin n)) ⊆ univ := subset_univ _
        have := Finset.sum_le_sum_of_subset (f := fun u => x u i) hsub
        rwa [Finset.sum_pair (Ne.symm hne')] at this
      omega
    let ℓfn : Fin n → Fin n := fun i => (huniq i).choose
    have hℓ_one : ∀ i, x (ℓfn i) i = 1 := fun i => (huniq i).choose_spec.1
    have hℓ_eq : ∀ i ℓ, x ℓ i = 1 ↔ ℓ = ℓfn i := fun i ℓ =>
      ⟨fun h => (huniq i).choose_spec.2 ℓ h, fun h => h ▸ hℓ_one i⟩
    have hℓ_zero : ∀ i ℓ, ℓ ≠ ℓfn i → x ℓ i = 0 := fun i ℓ hne =>
      (hbin ℓ i).resolve_right (fun h => hne ((hℓ_eq i ℓ).1 h))
    refine ⟨fun i => (ℓfn i).1 + 1, ⟨fun i => ⟨Nat.succ_pos _, (ℓfn i).2⟩, ?_⟩, ?_⟩
    · intro i j hij heq
      dsimp only at heq
      have hℓeq : ℓfn i = ℓfn j := Fin.ext (by omega)
      have hcon := hbst i j (ℓfn i) hij
      rw [hℓ_one i, hℓeq, hℓ_one j] at hcon
      have hpos : (1 : ℤ) ≤ ∑ r ∈ univ.filter (fun r : Fin n => i < r ∧ r < j),
          ∑ u ∈ univ.filter (fun u : Fin n => u < ℓfn j), (x u r : ℤ) := by
        norm_num at hcon; exact hcon
      have hex : ∃ r ∈ univ.filter (fun r : Fin n => i < r ∧ r < j),
          ∃ u ∈ univ.filter (fun u : Fin n => u < ℓfn j), (0 : ℤ) < (x u r : ℤ) := by
        by_contra hall
        push Not at hall
        have hsum0 : ∑ r ∈ univ.filter (fun r : Fin n => i < r ∧ r < j),
            ∑ u ∈ univ.filter (fun u : Fin n => u < ℓfn j), (x u r : ℤ) ≤ 0 := by
          refine Finset.sum_nonpos fun r hr => Finset.sum_nonpos fun u hu => hall r hr u hu
        omega
      obtain ⟨r, hr, u, hu, hpos'⟩ := hex
      rw [mem_filter] at hr hu
      have hx1 : x u r = 1 := by
        rcases hbin u r with h0 | h1
        · simp [h0] at hpos'
        · exact h1
      have hru : u = ℓfn r := (hℓ_eq r u).1 hx1
      refine ⟨r, hr.2.1, hr.2.2, ?_⟩
      dsimp only
      have hlt : (ℓfn r).1 < (ℓfn i).1 := by rw [← hru, hℓeq]; exact hu.2
      omega
    · intro s
      have hcost : bstCost (fun i => (ℓfn i).1 + 1) (F s) =
          ∑ ℓ : Fin n, ∑ i : Fin n, F s i * ((ℓ.1 + 1 : ℕ) : ℝ) * (x ℓ i : ℝ) := by
        rw [Finset.sum_comm]
        simp only [bstCost]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (ℓfn i)]
        · rw [hℓ_one i]; push_cast; ring
        · intro ℓ _ hne; rw [hℓ_zero i ℓ hne]; simp
        · intro h; exact absurd (mem_univ _) h
      rw [hcost]
      exact hub s
  · rintro ⟨L, hL, hcost⟩
    let x : Fin n → Fin n → ℕ := fun ℓ i => if L i = ℓ.1 + 1 then 1 else 0
    refine ⟨x, ?_, ?_, ?_, ?_⟩
    · intro ℓ i; dsimp only [x]; split_ifs <;> simp
    · intro i
      have hbi := hL.1 i
      let ℓi : Fin n := ⟨L i - 1, by omega⟩
      rw [Finset.sum_eq_single ℓi]
      · simp [x, ℓi]; omega
      · intro ℓ _ hne
        simp only [x, ite_eq_right_iff, one_ne_zero, imp_false]
        intro heq
        exact hne (Fin.ext (by simp [ℓi]; omega))
      · intro h; exact absurd (mem_univ _) h
    · intro i j ℓ hij
      by_cases hboth : L i = ℓ.1 + 1 ∧ L j = ℓ.1 + 1
      · obtain ⟨r, hr1, hr2, hrlt⟩ := hL.2 i j hij (by omega)
        have hbr := hL.1 r
        let ur : Fin n := ⟨L r - 1, by omega⟩
        have hterm : (1 : ℤ) ≤ ∑ u ∈ univ.filter (fun u : Fin n => u < ℓ), (x u r : ℤ) := by
          have hur_mem : ur ∈ univ.filter (fun u : Fin n => u < ℓ) := by
            rw [mem_filter]; exact ⟨mem_univ _, by simp [Fin.lt_def, ur]; omega⟩
          have hle := Finset.single_le_sum
            (f := fun u : Fin n => (x u r : ℤ))
            (fun u _ => by positivity) hur_mem
          have hxur : x ur r = 1 := by simp [x, ur]; omega
          rw [hxur] at hle
          exact_mod_cast hle
        have hrmem : r ∈ univ.filter (fun r : Fin n => i < r ∧ r < j) :=
          mem_filter.2 ⟨mem_univ _, hr1, hr2⟩
        have houter := Finset.single_le_sum
          (f := fun r' : Fin n =>
            ∑ u ∈ univ.filter (fun u : Fin n => u < ℓ), (x u r' : ℤ))
          (fun r' _ => Finset.sum_nonneg fun u _ => by positivity) hrmem
        have hxi : x ℓ i = 1 := by simp [x, hboth.1]
        have hxj : x ℓ j = 1 := by simp [x, hboth.2]
        rw [hxi, hxj]; omega
      · have hnonneg : (0 : ℤ) ≤ ∑ r ∈ univ.filter (fun r : Fin n => i < r ∧ r < j),
            ∑ u ∈ univ.filter (fun u : Fin n => u < ℓ), (x u r : ℤ) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
        have hle1 : (x ℓ i + x ℓ j : ℤ) ≤ 1 := by
          dsimp only [x]
          split_ifs with h1 h2
          · exact absurd ⟨h1, h2⟩ hboth
          · norm_num
          · norm_num
          · norm_num
        omega
    · intro s
      have heq : ∑ ℓ : Fin n, ∑ i : Fin n, F s i * ((ℓ.1 + 1 : ℕ) : ℝ) * (x ℓ i : ℝ) =
          bstCost L (F s) := by
        rw [Finset.sum_comm]
        simp only [bstCost]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hbi := hL.1 i
        let ℓi : Fin n := ⟨L i - 1, by omega⟩
        rw [Finset.sum_eq_single ℓi]
        · have hx1 : x ℓi i = 1 := by simp [x, ℓi]; omega
          have hℓval : ℓi.1 + 1 = L i := by simp [ℓi]; omega
          rw [hx1, hℓval]; push_cast; ring
        · intro ℓ _ hne
          have hx0 : x ℓ i = 0 := by
            simp only [x, ite_eq_right_iff, one_ne_zero, imp_false]
            intro h; exact hne (Fin.ext (by simp [ℓi]; omega))
          rw [hx0]; simp
        · intro h; exact absurd (mem_univ _) h
      rw [heq]
      exact hcost s

end Papers.arxiv_2408_11422
