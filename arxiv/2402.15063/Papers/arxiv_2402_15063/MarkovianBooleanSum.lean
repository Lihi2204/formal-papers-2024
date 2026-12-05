module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Shalosh B. Ekhad and Doron Zeilberger, "Efficient Evaluations of Weighted Sums over the Boolean
   Lattice inspired by conjectures of Berti, Corsi, Maspero, and Ventura", arXiv:2402.15063v2,
   https://arxiv.org/abs/2402.15063v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Markovian Weighted Sums over the Boolean Lattice

This module formalizes the general dynamic-programming framework for Markovian multiplicative and
additive weights over nonempty subsets of $\{1, \dots, p - 1\}$ (equivalently, strictly increasing
tuples $0 < j_1 < \dots < j_q < p$), together with the subset-to-tuple reindexing identities and
degree-$1$ through degree-$5$ Faulhaber power sums used in concrete rational evaluations.

## Main declarations

* `Papers.arxiv_2402_15063.markovMulList`, `Papers.arxiv_2402_15063.markovAddList`: Markovian
  multiplicative and additive weights on lists, together with
  `Papers.arxiv_2402_15063.markovMulList_ofFn` and `Papers.arxiv_2402_15063.markovAddList_ofFn`.
* `Papers.arxiv_2402_15063.markovMulSet`, `Papers.arxiv_2402_15063.markovAddSet`: Markovian
  multiplicative and additive weights on finite sets ordered by `≤`, together with
  `Papers.arxiv_2402_15063.sort_insert_gt`, `Papers.arxiv_2402_15063.getLast_sort`,
  `Papers.arxiv_2402_15063.markovMulSet_insert_gt`, and
  `Papers.arxiv_2402_15063.markovAddSet_insert_gt`.
* `Papers.arxiv_2402_15063.nonemptySubsetsIoo`, `Papers.arxiv_2402_15063.subsetsWithMax`,
  `Papers.arxiv_2402_15063.strictTuplesIoo`, `Papers.arxiv_2402_15063.strictTuplesMaxEq`:
  Boolean-lattice subset families and strictly increasing tuple families, related by
  `Papers.arxiv_2402_15063.sum_nonemptySubsetsIoo_eq_sum_strictTuplesIoo` and
  `Papers.arxiv_2402_15063.sum_subsetsWithMax_eq_sum_strictTuplesMaxEq`.
* `Papers.arxiv_2402_15063.generalSumB`, `Papers.arxiv_2402_15063.generalSumA`,
  `Papers.arxiv_2402_15063.generalSumD`, `Papers.arxiv_2402_15063.generalSumC`: general Markovian
  Boolean-lattice sums and their quadratic-time dynamic-programming recurrences
  `Papers.arxiv_2402_15063.generalSumA_eq_sum_generalSumB`,
  `Papers.arxiv_2402_15063.generalSumC_eq_sum_generalSumD`,
  `Papers.arxiv_2402_15063.generalSumB_rec`, and `Papers.arxiv_2402_15063.generalSumD_rec`.
* `Papers.arxiv_2402_15063.sum_Icc_pow_one`, `Papers.arxiv_2402_15063.sum_Icc_pow_two`,
  `Papers.arxiv_2402_15063.sum_Icc_pow_three`, `Papers.arxiv_2402_15063.sum_Icc_pow_four`,
  `Papers.arxiv_2402_15063.sum_Icc_pow_five`: closed-form Faulhaber sums $\sum_{k=1}^{p-1} k^m$ for
  $1 \le m \le 5$ over any characteristic-zero field.

## Source correspondence

* Section "The general framework" (`main.tex`, lines 170–186), unnumbered definitions of
  $W(f_1, f_2; [j_1, \dots, j_q])$ and $V(g_1, g_2; [j_1, \dots, j_q])$:
  `Papers.arxiv_2402_15063.markovMulList`, `Papers.arxiv_2402_15063.markovAddList`,
  `Papers.arxiv_2402_15063.markovMulSet`, `Papers.arxiv_2402_15063.markovAddSet`.
* Subset-vs-increasing-tuple indexing (`main.tex`, lines 60–158 and 206–221):
  `Papers.arxiv_2402_15063.sum_nonemptySubsetsIoo_eq_sum_strictTuplesIoo`,
  `Papers.arxiv_2402_15063.sum_subsetsWithMax_eq_sum_strictTuplesMaxEq`.
* Section "The general framework" (`main.tex`, lines 206–249), definitions and recurrences for
  $b_p, a_p, d_p, c_p$: `Papers.arxiv_2402_15063.generalSumB`,
  `Papers.arxiv_2402_15063.generalSumA`, `Papers.arxiv_2402_15063.generalSumD`,
  `Papers.arxiv_2402_15063.generalSumC`, `Papers.arxiv_2402_15063.generalSumA_eq_sum_generalSumB`,
  `Papers.arxiv_2402_15063.generalSumC_eq_sum_generalSumD`,
  `Papers.arxiv_2402_15063.generalSumB_rec`, `Papers.arxiv_2402_15063.generalSumD_rec`.
-/

public section

namespace Papers.arxiv_2402_15063

/-! ### Markovian multiplicative and additive weights on lists -/

private lemma foldl_step_snd {α β : Type*} (op : β → α → α → β) (b : β) (a : α) :
    ∀ xs : List α,
      (xs.foldl (fun p x ↦ (op p.1 p.2 x, x)) (b, a)).2 =
        (a :: xs).getLast (List.cons_ne_nil a xs)
  | [] => rfl
  | x :: xs => by
    simpa only [List.foldl_cons, List.getLast_cons (List.cons_ne_nil x xs)] using
      foldl_step_snd op (op b a x) x xs

section MulList

variable {α R : Type*} [One R] [Mul R]

/-- Markovian multiplicative weight of a list: the empty list has weight `1`, a singleton `[a]` has
weight `f₁ a`, and appending `b` multiplies on the right by `f₂` applied to the previous last
element and `b`. -/
def markovMulList (f₁ : α → R) (f₂ : α → α → R) : List α → R
  | [] => 1
  | a :: xs => (xs.foldl (fun p x ↦ (p.1 * f₂ p.2 x, x)) (f₁ a, a)).1

/-- Unfolding equation for `markovMulList` via left-fold accumulation over tail transitions. -/
theorem markovMulList_def (f₁ : α → R) (f₂ : α → α → R) (l : List α) :
    markovMulList f₁ f₂ l =
      match l with
      | [] => 1
      | a :: xs => (xs.foldl (fun p x ↦ (p.1 * f₂ p.2 x, x)) (f₁ a, a)).1 := by
  rfl

/-- The Markovian multiplicative weight of the empty list is `1`. -/
@[simp, grind =]
theorem markovMulList_nil (f₁ : α → R) (f₂ : α → α → R) : markovMulList f₁ f₂ [] = 1 := by
  rfl

/-- The Markovian multiplicative weight of a singleton list `[a]` is `f₁ a`. -/
@[simp, grind =]
theorem markovMulList_singleton (f₁ : α → R) (f₂ : α → α → R) (a : α) :
    markovMulList f₁ f₂ [a] = f₁ a := by
  rfl

/-- Appending `b` to a nonempty list `l` multiplies `markovMulList f₁ f₂ l` on the right by
`f₂ (l.getLast hl) b`. -/
@[simp]
theorem markovMulList_concat (f₁ : α → R) (f₂ : α → α → R) {l : List α} (hl : l ≠ []) (b : α) :
    markovMulList f₁ f₂ (l ++ [b]) = markovMulList f₁ f₂ l * f₂ (l.getLast hl) b := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons a xs =>
    simp only [List.cons_append, markovMulList_def, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rw [foldl_step_snd (fun r prev x ↦ r * f₂ prev x) (f₁ a) a xs]

end MulList

section MulListOfFn

variable {α R : Type*} [CommMonoid R]

/-- Over a commutative monoid, the Markovian multiplicative weight of a nonempty tuple list
`List.ofFn j` factors into the initial weight `f₁ (j 0)` times the product of consecutive
transition weights `f₂ (j i) (j (i + 1))`. -/
theorem markovMulList_ofFn (f₁ : α → R) (f₂ : α → α → R) {q : ℕ} (hq : 0 < q) (j : Fin q → α) :
    markovMulList f₁ f₂ (List.ofFn j) =
      f₁ (j ⟨0, hq⟩) * ∏ i : Fin (q - 1), f₂ (j ⟨i.1, by omega⟩) (j ⟨i.1 + 1, by omega⟩) := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  induction n with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, markovMulList_singleton, Fin.prod_univ_zero, mul_one]
    rfl
  | succ n ih =>
    have hne : (List.ofFn fun i : Fin (n + 1) ↦ j i.castSucc) ≠ [] := by
      simp only [ne_eq, List.ofFn_eq_nil_iff, Nat.add_one_ne_zero, not_false_eq_true]
    rw [List.ofFn_succ', List.concat_eq_append, markovMulList_concat f₁ f₂ hne,
      List.getLast_ofFn, ih (Nat.succ_pos n) (fun i ↦ j i.castSucc)]
    have hprod :
        (∏ i : Fin (n + 1 + 1 - 1), f₂ (j ⟨i.1, by omega⟩) (j ⟨i.1 + 1, by omega⟩)) =
          (∏ i : Fin (n + 1 - 1), f₂ (j ⟨i.1, by omega⟩) (j ⟨i.1 + 1, by omega⟩)) *
            f₂ (j ⟨n, by omega⟩) (j (Fin.last (n + 1))) :=
      Fin.prod_univ_castSucc
        (fun i : Fin (n + 1) ↦ f₂ (j ⟨i.1, by omega⟩) (j ⟨i.1 + 1, by omega⟩))
    rw [hprod, ← mul_assoc]
    rfl

end MulListOfFn

section AddList

variable {α R : Type*} [AddZeroClass R]

/-- Markovian additive weight of a list: the empty list has weight `0`, a singleton `[a]` has
weight `g₁ a`, and appending `b` adds `g₂` applied to the previous last element and `b`. -/
def markovAddList (g₁ : α → R) (g₂ : α → α → R) : List α → R
  | [] => 0
  | a :: xs => (xs.foldl (fun p x ↦ (p.1 + g₂ p.2 x, x)) (g₁ a, a)).1

/-- Unfolding equation for `markovAddList` via left-fold accumulation over tail transitions. -/
theorem markovAddList_def (g₁ : α → R) (g₂ : α → α → R) (l : List α) :
    markovAddList g₁ g₂ l =
      match l with
      | [] => 0
      | a :: xs => (xs.foldl (fun p x ↦ (p.1 + g₂ p.2 x, x)) (g₁ a, a)).1 := by
  rfl

/-- The Markovian additive weight of the empty list is `0`. -/
@[simp, grind =]
theorem markovAddList_nil (g₁ : α → R) (g₂ : α → α → R) : markovAddList g₁ g₂ [] = 0 := by
  rfl

/-- The Markovian additive weight of a singleton list `[a]` is `g₁ a`. -/
@[simp, grind =]
theorem markovAddList_singleton (g₁ : α → R) (g₂ : α → α → R) (a : α) :
    markovAddList g₁ g₂ [a] = g₁ a := by
  rfl

/-- Appending `b` to a nonempty list `l` adds `g₂ (l.getLast hl) b` to `markovAddList g₁ g₂ l`. -/
@[simp]
theorem markovAddList_concat (g₁ : α → R) (g₂ : α → α → R) {l : List α} (hl : l ≠ []) (b : α) :
    markovAddList g₁ g₂ (l ++ [b]) = markovAddList g₁ g₂ l + g₂ (l.getLast hl) b := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons a xs =>
    simp only [List.cons_append, markovAddList_def, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rw [foldl_step_snd (fun r prev x ↦ r + g₂ prev x) (g₁ a) a xs]

end AddList

section AddListOfFn

variable {α R : Type*} [AddCommMonoid R]

/-- Over a commutative additive monoid, the Markovian additive weight of a nonempty tuple list
`List.ofFn j` splits into the initial weight `g₁ (j 0)` plus the sum of consecutive transition
weights `g₂ (j i) (j (i + 1))`. -/
theorem markovAddList_ofFn (g₁ : α → R) (g₂ : α → α → R) {q : ℕ} (hq : 0 < q) (j : Fin q → α) :
    markovAddList g₁ g₂ (List.ofFn j) =
      g₁ (j ⟨0, hq⟩) + ∑ i : Fin (q - 1), g₂ (j ⟨i.1, by omega⟩) (j ⟨i.1 + 1, by omega⟩) := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  induction n with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, markovAddList_singleton, Fin.sum_univ_zero, add_zero]
    rfl
  | succ n ih =>
    have hne : (List.ofFn fun i : Fin (n + 1) ↦ j i.castSucc) ≠ [] := by
      simp only [ne_eq, List.ofFn_eq_nil_iff, Nat.add_one_ne_zero, not_false_eq_true]
    rw [List.ofFn_succ', List.concat_eq_append, markovAddList_concat g₁ g₂ hne,
      List.getLast_ofFn, ih (Nat.succ_pos n) (fun i ↦ j i.castSucc)]
    have hsum :
        (∑ i : Fin (n + 1 + 1 - 1), g₂ (j ⟨i.1, by omega⟩) (j ⟨i.1 + 1, by omega⟩)) =
          (∑ i : Fin (n + 1 - 1), g₂ (j ⟨i.1, by omega⟩) (j ⟨i.1 + 1, by omega⟩)) +
            g₂ (j ⟨n, by omega⟩) (j (Fin.last (n + 1))) :=
      Fin.sum_univ_castSucc
        (fun i : Fin (n + 1) ↦ g₂ (j ⟨i.1, by omega⟩) (j ⟨i.1 + 1, by omega⟩))
    rw [hsum, ← add_assoc]
    rfl

end AddListOfFn

/-! ### Markovian weights on finite sets in a linear order -/

section SetWeights

variable {α : Type*} [LinearOrder α]

/-- Markovian multiplicative weight of a finite set `S`, evaluated along its increasing sort
`S.sort (· ≤ ·)`. -/
def markovMulSet {R : Type*} [One R] [Mul R] (f₁ : α → R) (f₂ : α → α → R) (S : Finset α) : R :=
  markovMulList f₁ f₂ (S.sort (· ≤ ·))

/-- Markovian additive weight of a finite set `S`, evaluated along its increasing sort
`S.sort (· ≤ ·)`. -/
def markovAddSet {R : Type*} [AddZeroClass R] (g₁ : α → R) (g₂ : α → α → R) (S : Finset α) : R :=
  markovAddList g₁ g₂ (S.sort (· ≤ ·))

/-- Unfolding equation for `markovMulSet`. -/
theorem markovMulSet_def {R : Type*} [One R] [Mul R] (f₁ : α → R) (f₂ : α → α → R)
    (S : Finset α) : markovMulSet f₁ f₂ S = markovMulList f₁ f₂ (S.sort (· ≤ ·)) := by
  rfl

/-- Unfolding equation for `markovAddSet`. -/
theorem markovAddSet_def {R : Type*} [AddZeroClass R] (g₁ : α → R) (g₂ : α → α → R)
    (S : Finset α) : markovAddSet g₁ g₂ S = markovAddList g₁ g₂ (S.sort (· ≤ ·)) := by
  rfl

/-- The Markovian multiplicative weight of the empty set is `1`. -/
@[simp, grind =]
theorem markovMulSet_empty {R : Type*} [One R] [Mul R] (f₁ : α → R) (f₂ : α → α → R) :
    markovMulSet f₁ f₂ ∅ = 1 := by
  simp only [markovMulSet_def, Finset.sort_empty, markovMulList_nil]

/-- The Markovian additive weight of the empty set is `0`. -/
@[simp, grind =]
theorem markovAddSet_empty {R : Type*} [AddZeroClass R] (g₁ : α → R) (g₂ : α → α → R) :
    markovAddSet g₁ g₂ ∅ = 0 := by
  simp only [markovAddSet_def, Finset.sort_empty, markovAddList_nil]

/-- The Markovian multiplicative weight of a singleton `{a}` is `f₁ a`. -/
@[simp, grind =]
theorem markovMulSet_singleton {R : Type*} [One R] [Mul R] (f₁ : α → R) (f₂ : α → α → R)
    (a : α) : markovMulSet f₁ f₂ {a} = f₁ a := by
  simp only [markovMulSet_def, Finset.sort_singleton, markovMulList_singleton]

/-- The Markovian additive weight of a singleton `{a}` is `g₁ a`. -/
@[simp, grind =]
theorem markovAddSet_singleton {R : Type*} [AddZeroClass R] (g₁ : α → R) (g₂ : α → α → R)
    (a : α) : markovAddSet g₁ g₂ {a} = g₁ a := by
  simp only [markovAddSet_def, Finset.sort_singleton, markovAddList_singleton]

/-- Inserting an element `p` strictly greater than all members of `S` appends `p` to the end of
`S.sort (· ≤ ·)`. -/
theorem sort_insert_gt {S : Finset α} {p : α} (hp : ∀ x ∈ S, x < p) :
    (insert p S).sort (· ≤ ·) = S.sort (· ≤ ·) ++ [p] := by
  refine (insert p S).sortedLT_sort.eq_of_mem_iff ?_ fun x ↦ ?_
  · rw [List.sortedLT_iff_pairwise, List.pairwise_append]
    refine ⟨S.sortedLT_sort.pairwise, List.pairwise_singleton (· < ·) p, fun a ha b hb ↦ ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact hp a ((S.mem_sort (· ≤ ·)).mp ha)
  · simp only [Finset.mem_sort, Finset.mem_insert, List.mem_append, List.mem_singleton, or_comm]

/-- The last element of `S.sort (· ≤ ·)` for a nonempty finite set `S` is `S.max' hS`. -/
theorem getLast_sort {S : Finset α} (hS : S.Nonempty) (hne : S.sort (· ≤ ·) ≠ []) :
    (S.sort (· ≤ ·)).getLast hne = S.max' hS := by
  rw [List.getLast_eq_getElem, S.max'_eq_sorted_last]

/-- Inserting `p` strictly above a nonempty finite set `S` multiplies `markovMulSet f₁ f₂ S` on
the right by `f₂ (S.max' hS) p`. -/
theorem markovMulSet_insert_gt {R : Type*} [One R] [Mul R] (f₁ : α → R) (f₂ : α → α → R)
    {S : Finset α} (hS : S.Nonempty) {p : α} (hp : ∀ x ∈ S, x < p) :
    markovMulSet f₁ f₂ (insert p S) = markovMulSet f₁ f₂ S * f₂ (S.max' hS) p := by
  have hne : S.sort (· ≤ ·) ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, Finset.length_sort]
    exact hS.card_pos
  rw [markovMulSet_def, sort_insert_gt hp, markovMulList_concat f₁ f₂ hne, getLast_sort hS hne,
    ← markovMulSet_def]

/-- Inserting `p` strictly above a nonempty finite set `S` adds `g₂ (S.max' hS) p` to
`markovAddSet g₁ g₂ S`. -/
theorem markovAddSet_insert_gt {R : Type*} [AddZeroClass R] (g₁ : α → R) (g₂ : α → α → R)
    {S : Finset α} (hS : S.Nonempty) {p : α} (hp : ∀ x ∈ S, x < p) :
    markovAddSet g₁ g₂ (insert p S) = markovAddSet g₁ g₂ S + g₂ (S.max' hS) p := by
  have hne : S.sort (· ≤ ·) ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, Finset.length_sort]
    exact hS.card_pos
  rw [markovAddSet_def, sort_insert_gt hp, markovAddList_concat g₁ g₂ hne, getLast_sort hS hne,
    ← markovAddSet_def]

end SetWeights

/-! ### Boolean-lattice subset families and strictly increasing tuple bijections -/

/-- The family of all nonempty subsets of $\{1, \dots, p - 1\}$. -/
def nonemptySubsetsIoo (p : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 (p - 1)).powerset.filter Finset.Nonempty

/-- Unfolding equation for `nonemptySubsetsIoo`. -/
theorem nonemptySubsetsIoo_def (p : ℕ) :
    nonemptySubsetsIoo p = (Finset.Icc 1 (p - 1)).powerset.filter Finset.Nonempty := by
  rfl

/-- The family of all subsets of $\{1, \dots, p\}$ whose maximum element is `p` (equivalently,
subsets of $\{1, \dots, p\}$ containing `p`). -/
def subsetsWithMax (p : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 p).powerset.filter (p ∈ ·)

/-- Unfolding equation for `subsetsWithMax`. -/
theorem subsetsWithMax_def (p : ℕ) :
    subsetsWithMax p = (Finset.Icc 1 p).powerset.filter (p ∈ ·) := by
  rfl

/-- Membership characterization for `nonemptySubsetsIoo p`. -/
@[simp, grind =]
theorem mem_nonemptySubsetsIoo {p : ℕ} {S : Finset ℕ} :
    S ∈ nonemptySubsetsIoo p ↔ S ⊆ Finset.Icc 1 (p - 1) ∧ S.Nonempty := by
  simp only [nonemptySubsetsIoo_def, Finset.mem_filter, Finset.mem_powerset]

/-- Membership characterization for `subsetsWithMax p`. -/
@[simp, grind =]
theorem mem_subsetsWithMax {p : ℕ} {S : Finset ℕ} :
    S ∈ subsetsWithMax p ↔ S ⊆ Finset.Icc 1 p ∧ p ∈ S := by
  simp only [subsetsWithMax_def, Finset.mem_filter, Finset.mem_powerset]

/-- There are no subsets of $\{1, \dots, 0\}$ containing `0`. -/
@[simp, grind =]
theorem subsetsWithMax_zero : subsetsWithMax 0 = ∅ := by
  ext S
  simp only [mem_subsetsWithMax, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.subset_empty,
    Finset.notMem_empty, iff_false]
  rintro ⟨rfl, h0⟩
  exact Finset.notMem_empty 0 h0

/-- The unique subset of $\{1\}$ containing `1` is `{1}`. -/
@[simp, grind =]
theorem subsetsWithMax_one : subsetsWithMax 1 = {{1}} := by
  ext S
  simp only [mem_subsetsWithMax, Finset.Icc_self, Finset.mem_singleton]
  exact ⟨fun ⟨hsub, hmem⟩ ↦ Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hmem, fun x hx ↦ Finset.mem_singleton.mp (hsub hx)⟩, fun h ↦ by subst h; simp⟩

/-- At `p = 0`, `nonemptySubsetsIoo 0` is empty. -/
@[simp, grind =]
theorem nonemptySubsetsIoo_zero : nonemptySubsetsIoo 0 = ∅ := by
  ext S
  simp only [mem_nonemptySubsetsIoo, Nat.zero_sub, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
    Finset.subset_empty, Finset.notMem_empty, iff_false, not_and]
  rintro rfl hne
  exact Finset.not_nonempty_empty hne

/-- At `p = 1`, `nonemptySubsetsIoo 1` is empty. -/
@[simp, grind =]
theorem nonemptySubsetsIoo_one : nonemptySubsetsIoo 1 = ∅ := by
  ext S
  simp only [mem_nonemptySubsetsIoo, Nat.sub_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
    Finset.subset_empty, Finset.notMem_empty, iff_false, not_and]
  rintro rfl hne
  exact Finset.not_nonempty_empty hne

/-- The finite set of strictly increasing `q`-tuples `j : Fin q → ℕ` with entries in the open
interval `0 < j i < p`. -/
def strictTuplesIoo (p q : ℕ) : Finset (Fin q → ℕ) :=
  (Fintype.piFinset fun _ : Fin q ↦ Finset.Ioo 0 p).filter StrictMono

/-- Unfolding equation for `strictTuplesIoo`. -/
theorem strictTuplesIoo_def (p q : ℕ) :
    strictTuplesIoo p q = (Fintype.piFinset fun _ : Fin q ↦ Finset.Ioo 0 p).filter StrictMono := by
  rfl

/-- The finite set of strictly increasing `q`-tuples `j : Fin q → ℕ` with entries in `0 < j i ≤ p`
whose last entry (whenever `0 < q`) equals `p`. -/
def strictTuplesMaxEq (p q : ℕ) : Finset (Fin q → ℕ) :=
  (Fintype.piFinset fun _ : Fin q ↦ Finset.Ioc 0 p).filter fun j ↦
    StrictMono j ∧ ∀ hq : 0 < q, j ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ = p

/-- Unfolding equation for `strictTuplesMaxEq`. -/
theorem strictTuplesMaxEq_def (p q : ℕ) :
    strictTuplesMaxEq p q =
      (Fintype.piFinset fun _ : Fin q ↦ Finset.Ioc 0 p).filter fun j ↦
        StrictMono j ∧ ∀ hq : 0 < q, j ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ = p := by
  rfl

/-- Membership characterization for `strictTuplesIoo p q`. -/
@[simp, grind =]
theorem mem_strictTuplesIoo {p q : ℕ} {j : Fin q → ℕ} :
    j ∈ strictTuplesIoo p q ↔ StrictMono j ∧ ∀ i, 0 < j i ∧ j i < p := by
  simp only [strictTuplesIoo_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ioo,
    and_comm]

/-- Membership characterization for `strictTuplesMaxEq p q`. -/
@[simp, grind =]
theorem mem_strictTuplesMaxEq {p q : ℕ} {j : Fin q → ℕ} :
    j ∈ strictTuplesMaxEq p q ↔
      StrictMono j ∧ (∀ i, 0 < j i ∧ j i ≤ p) ∧
        ∀ hq : 0 < q, j ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ = p := by
  simp only [strictTuplesMaxEq_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ioc]
  tauto

section TupleBijection

variable {R : Type*} [AddCommMonoid R]

/-- Reindexing any list functional `F` from nonempty subsets `S ⊆ {1, ..., p - 1}` (sorted in
increasing order) to strictly increasing `q`-tuples `0 < j₁ < ... < j_q < p` grouped by
cardinality `q ∈ {1, ..., p - 1}`. -/
theorem sum_nonemptySubsetsIoo_eq_sum_strictTuplesIoo (p : ℕ) (F : List ℕ → R) :
    ∑ S ∈ nonemptySubsetsIoo p, F (S.sort (· ≤ ·)) =
      ∑ q ∈ Finset.Icc 1 (p - 1), ∑ j ∈ strictTuplesIoo p q, F (List.ofFn j) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_Icc] at hq
    refine Finset.sum_bij (fun S hS ↦ ⇑(S.orderEmbOfFin (Finset.mem_filter.mp hS).2))
      (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_) (fun j hj ↦ ?_) (fun S hS ↦ ?_)
    · obtain ⟨hSm, hcard⟩ := Finset.mem_filter.mp hS
      obtain ⟨hsub, _⟩ := mem_nonemptySubsetsIoo.mp hSm
      rw [mem_strictTuplesIoo]
      refine ⟨(S.orderEmbOfFin hcard).strictMono, fun i ↦ ?_⟩
      have himem := Finset.mem_Icc.mp (hsub (S.orderEmbOfFin_mem hcard i))
      omega
    · obtain ⟨_, hcard₁⟩ := Finset.mem_filter.mp hS₁
      obtain ⟨_, hcard₂⟩ := Finset.mem_filter.mp hS₂
      rw [← S₁.image_orderEmbOfFin_univ hcard₁, ← S₂.image_orderEmbOfFin_univ hcard₂, heq]
    · obtain ⟨hj_mono, hj_mem⟩ := mem_strictTuplesIoo.mp hj
      let S := Finset.image j Finset.univ
      have hcard : S.card = q := by
        rw [Finset.card_image_of_injective _ hj_mono.injective, Finset.card_univ, Fintype.card_fin]
      have hSm : S ∈ nonemptySubsetsIoo p := by
        rw [mem_nonemptySubsetsIoo]
        refine ⟨fun x hx ↦ ?_, Finset.card_pos.mp (by omega)⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        have hi := hj_mem i
        rw [Finset.mem_Icc]
        omega
      refine ⟨S, Finset.mem_filter.mpr ⟨hSm, hcard⟩, ?_⟩
      exact (S.orderEmbOfFin_unique hcard
        (fun i ↦ Finset.mem_image_of_mem j (Finset.mem_univ i)) hj_mono).symm
    · obtain ⟨_, hcard⟩ := Finset.mem_filter.mp hS
      rw [List.ofFn_eq_map, S.listMap_orderEmbOfFin_finRange hcard]
  · intro S hS
    obtain ⟨hsub, hne⟩ := mem_nonemptySubsetsIoo.mp hS
    rw [Finset.mem_Icc]
    have hle : S.card ≤ (Finset.Icc 1 (p - 1)).card := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    exact ⟨hne.card_pos, by omega⟩

/-- Reindexing any list functional `F` from subsets `S ⊆ {1, ..., p}` containing `p` (sorted in
increasing order) to strictly increasing `q`-tuples `0 < j₁ < ... < j_q = p` grouped by
cardinality `q ∈ {1, ..., p}`. -/
theorem sum_subsetsWithMax_eq_sum_strictTuplesMaxEq (p : ℕ) (F : List ℕ → R) :
    ∑ S ∈ subsetsWithMax p, F (S.sort (· ≤ ·)) =
      ∑ q ∈ Finset.Icc 1 p, ∑ j ∈ strictTuplesMaxEq p q, F (List.ofFn j) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_Icc] at hq
    refine Finset.sum_bij (fun S hS ↦ ⇑(S.orderEmbOfFin (Finset.mem_filter.mp hS).2))
      (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_) (fun j hj ↦ ?_) (fun S hS ↦ ?_)
    · obtain ⟨hSm, hcard⟩ := Finset.mem_filter.mp hS
      obtain ⟨hsub, hpS⟩ := mem_subsetsWithMax.mp hSm
      rw [mem_strictTuplesMaxEq]
      refine ⟨(S.orderEmbOfFin hcard).strictMono, fun i ↦ ?_, fun hq_pos ↦ ?_⟩
      · have himem := Finset.mem_Icc.mp (hsub (S.orderEmbOfFin_mem hcard i))
        omega
      · rw [S.orderEmbOfFin_last hcard hq_pos]
        have hne : S.Nonempty := ⟨p, hpS⟩
        exact le_antisymm (Finset.max'_le S _ _ fun x hx ↦ (Finset.mem_Icc.mp (hsub hx)).2)
          (S.le_max' p hpS)
    · obtain ⟨_, hcard₁⟩ := Finset.mem_filter.mp hS₁
      obtain ⟨_, hcard₂⟩ := Finset.mem_filter.mp hS₂
      rw [← S₁.image_orderEmbOfFin_univ hcard₁, ← S₂.image_orderEmbOfFin_univ hcard₂, heq]
    · obtain ⟨hj_mono, hj_mem, hj_last⟩ := mem_strictTuplesMaxEq.mp hj
      let S := Finset.image j Finset.univ
      have hcard : S.card = q := by
        rw [Finset.card_image_of_injective _ hj_mono.injective, Finset.card_univ, Fintype.card_fin]
      have hSm : S ∈ subsetsWithMax p := by
        rw [mem_subsetsWithMax]
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          have hi := hj_mem i
          rw [Finset.mem_Icc]
          omega
        · have hq_pos : 0 < q := by omega
          rw [← hj_last hq_pos]
          exact Finset.mem_image_of_mem j (Finset.mem_univ _)
      refine ⟨S, Finset.mem_filter.mpr ⟨hSm, hcard⟩, ?_⟩
      exact (S.orderEmbOfFin_unique hcard
        (fun i ↦ Finset.mem_image_of_mem j (Finset.mem_univ i)) hj_mono).symm
    · obtain ⟨_, hcard⟩ := Finset.mem_filter.mp hS
      rw [List.ofFn_eq_map, S.listMap_orderEmbOfFin_finRange hcard]
  · intro S hS
    obtain ⟨hsub, hpS⟩ := mem_subsetsWithMax.mp hS
    rw [Finset.mem_Icc]
    have hle : S.card ≤ (Finset.Icc 1 p).card := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨p, hpS⟩
    omega

end TupleBijection

/-! ### General dynamic-programming sequences $b_p, a_p, d_p, c_p$ -/

private lemma sum_nonemptySubsetsIoo_eq_sum_subsetsWithMax {M : Type*} [AddCommMonoid M]
    (p : ℕ) (h : Finset ℕ → M) :
    ∑ S ∈ nonemptySubsetsIoo p, h S =
      ∑ p' ∈ Finset.Icc 1 (p - 1), ∑ S ∈ subsetsWithMax p', h S := by
  let maxVal : Finset ℕ → ℕ := fun S ↦ if hS : S.Nonempty then S.max' hS else 0
  rw [← Finset.sum_fiberwise_of_maps_to (g := maxVal)]
  · refine Finset.sum_congr rfl fun p' hp' ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    rw [Finset.mem_Icc] at hp'
    ext S
    simp only [Finset.mem_filter, mem_nonemptySubsetsIoo, mem_subsetsWithMax, maxVal]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hsub, hne⟩, hmax⟩
      simp only [hne, ↓reduceDIte] at hmax
      subst hmax
      refine ⟨fun x hx ↦ ?_, S.max'_mem hne⟩
      rw [Finset.mem_Icc]
      exact ⟨(Finset.mem_Icc.mp (hsub hx)).1, S.le_max' x hx⟩
    · rintro ⟨hsub, hp'S⟩
      have hne : S.Nonempty := ⟨p', hp'S⟩
      refine ⟨⟨fun x hx ↦ ?_, hne⟩, ?_⟩
      · have hx' := Finset.mem_Icc.mp (hsub hx)
        rw [Finset.mem_Icc]
        omega
      · simp only [hne, ↓reduceDIte]
        exact le_antisymm (Finset.max'_le S _ _ fun x hx ↦ (Finset.mem_Icc.mp (hsub hx)).2)
          (S.le_max' p' hp'S)
  · intro S hS
    obtain ⟨hsub, hne⟩ := mem_nonemptySubsetsIoo.mp hS
    simp only [maxVal, hne, ↓reduceDIte]
    exact hsub (S.max'_mem hne)

private lemma sum_subsetsWithMax_insert {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : 1 ≤ p)
    (h : Finset ℕ → M) :
    ∑ S ∈ subsetsWithMax p, h S =
      h {p} + ∑ p' ∈ Finset.Icc 1 (p - 1), ∑ T ∈ subsetsWithMax p', h (insert p T) := by
  have hbij : ∑ S ∈ subsetsWithMax p, h S =
      ∑ T ∈ (Finset.Icc 1 (p - 1)).powerset, h (insert p T) := by
    refine (Finset.sum_nbij' (insert p) (fun S ↦ S.erase p) (fun T hT ↦ ?_) (fun S hS ↦ ?_)
      (fun T hT ↦ ?_) (fun S hS ↦ ?_) (fun _ _ ↦ rfl)).symm
    · rw [Finset.mem_powerset] at hT
      rw [mem_subsetsWithMax]
      refine ⟨fun x hx ↦ ?_, Finset.mem_insert_self p T⟩
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact Finset.mem_Icc.mpr ⟨hp, le_rfl⟩
      · have hx' := Finset.mem_Icc.mp (hT hxT)
        exact Finset.mem_Icc.mpr ⟨hx'.1, by omega⟩
    · obtain ⟨hsub, _⟩ := mem_subsetsWithMax.mp hS
      rw [Finset.mem_powerset]
      intro x hx
      obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
      have hx' := Finset.mem_Icc.mp (hsub hxS)
      exact Finset.mem_Icc.mpr ⟨hx'.1, by omega⟩
    · rw [Finset.mem_powerset] at hT
      refine Finset.erase_insert fun hpT ↦ ?_
      have hp' := Finset.mem_Icc.mp (hT hpT)
      omega
    · exact Finset.insert_erase (mem_subsetsWithMax.mp hS).2
  rw [hbij, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
  have herase : (Finset.Icc 1 (p - 1)).powerset.erase ∅ = nonemptySubsetsIoo p := by
    ext T
    simp only [Finset.mem_erase, mem_nonemptySubsetsIoo, Finset.mem_powerset,
      Finset.nonempty_iff_ne_empty, and_comm]
  rw [Finset.insert_empty, herase,
    sum_nonemptySubsetsIoo_eq_sum_subsetsWithMax p (fun T ↦ h (insert p T))]

section GeneralSums

variable {R : Type*} [CommSemiring R]

/-- General Markovian multiplicative sum $b_p$ over all subsets of $\{1, \dots, p\}$ with maximum
element $p$. -/
def generalSumB (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) (p : ℕ) : R :=
  ∑ S ∈ subsetsWithMax p, markovMulSet f₁ f₂ S

/-- General Markovian multiplicative sum $a_p$ over all nonempty subsets of
$\{1, \dots, p - 1\}$. -/
def generalSumA (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) (p : ℕ) : R :=
  ∑ S ∈ nonemptySubsetsIoo p, markovMulSet f₁ f₂ S

/-- General Markovian product-sum $d_p$ weighting each subset $S \subseteq \{1, \dots, p\}$ with
maximum element $p$ by the product of its multiplicative and additive Markovian weights. -/
def generalSumD (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) (g₁ : ℕ → R) (g₂ : ℕ → ℕ → R) (p : ℕ) : R :=
  ∑ S ∈ subsetsWithMax p, markovMulSet f₁ f₂ S * markovAddSet g₁ g₂ S

/-- General Markovian product-sum $c_p$ weighting each nonempty subset
$S \subseteq \{1, \dots, p - 1\}$ by the product of its multiplicative and additive Markovian
weights. -/
def generalSumC (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) (g₁ : ℕ → R) (g₂ : ℕ → ℕ → R) (p : ℕ) : R :=
  ∑ S ∈ nonemptySubsetsIoo p, markovMulSet f₁ f₂ S * markovAddSet g₁ g₂ S

/-- Unfolding equation for `generalSumB`. -/
theorem generalSumB_def (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) (p : ℕ) :
    generalSumB f₁ f₂ p = ∑ S ∈ subsetsWithMax p, markovMulSet f₁ f₂ S := by
  rfl

/-- Unfolding equation for `generalSumA`. -/
theorem generalSumA_def (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) (p : ℕ) :
    generalSumA f₁ f₂ p = ∑ S ∈ nonemptySubsetsIoo p, markovMulSet f₁ f₂ S := by
  rfl

/-- Unfolding equation for `generalSumD`. -/
theorem generalSumD_def (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) (g₁ : ℕ → R) (g₂ : ℕ → ℕ → R) (p : ℕ) :
    generalSumD f₁ f₂ g₁ g₂ p =
      ∑ S ∈ subsetsWithMax p, markovMulSet f₁ f₂ S * markovAddSet g₁ g₂ S := by
  rfl

/-- Unfolding equation for `generalSumC`. -/
theorem generalSumC_def (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) (g₁ : ℕ → R) (g₂ : ℕ → ℕ → R) (p : ℕ) :
    generalSumC f₁ f₂ g₁ g₂ p =
      ∑ S ∈ nonemptySubsetsIoo p, markovMulSet f₁ f₂ S * markovAddSet g₁ g₂ S := by
  rfl

/-- At `p = 0`, `generalSumB` vanishes. -/
@[simp, grind =]
theorem generalSumB_zero (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) : generalSumB f₁ f₂ 0 = 0 := by
  simp only [generalSumB_def, subsetsWithMax_zero, Finset.sum_empty]

/-- At `p = 1`, `generalSumB` evaluates to the initial weight `f₁ 1`. -/
@[simp, grind =]
theorem generalSumB_one (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) : generalSumB f₁ f₂ 1 = f₁ 1 := by
  simp only [generalSumB_def, subsetsWithMax_one, Finset.sum_singleton, markovMulSet_singleton]

/-- At `p = 0`, `generalSumA` vanishes. -/
@[simp, grind =]
theorem generalSumA_zero (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) : generalSumA f₁ f₂ 0 = 0 := by
  simp only [generalSumA_def, nonemptySubsetsIoo_zero, Finset.sum_empty]

/-- At `p = 1`, `generalSumA` vanishes. -/
@[simp, grind =]
theorem generalSumA_one (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) : generalSumA f₁ f₂ 1 = 0 := by
  simp only [generalSumA_def, nonemptySubsetsIoo_one, Finset.sum_empty]

/-- At `p = 0`, `generalSumD` vanishes. -/
@[simp, grind =]
theorem generalSumD_zero (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) (g₁ : ℕ → R) (g₂ : ℕ → ℕ → R) :
    generalSumD f₁ f₂ g₁ g₂ 0 = 0 := by
  simp only [generalSumD_def, subsetsWithMax_zero, Finset.sum_empty]

/-- At `p = 1`, `generalSumD` evaluates to `f₁ 1 * g₁ 1`. -/
@[simp, grind =]
theorem generalSumD_one (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) (g₁ : ℕ → R) (g₂ : ℕ → ℕ → R) :
    generalSumD f₁ f₂ g₁ g₂ 1 = f₁ 1 * g₁ 1 := by
  simp only [generalSumD_def, subsetsWithMax_one, Finset.sum_singleton, markovMulSet_singleton,
    markovAddSet_singleton]

/-- At `p = 0`, `generalSumC` vanishes. -/
@[simp, grind =]
theorem generalSumC_zero (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) (g₁ : ℕ → R) (g₂ : ℕ → ℕ → R) :
    generalSumC f₁ f₂ g₁ g₂ 0 = 0 := by
  simp only [generalSumC_def, nonemptySubsetsIoo_zero, Finset.sum_empty]

/-- At `p = 1`, `generalSumC` vanishes. -/
@[simp, grind =]
theorem generalSumC_one (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) (g₁ : ℕ → R) (g₂ : ℕ → ℕ → R) :
    generalSumC f₁ f₂ g₁ g₂ 1 = 0 := by
  simp only [generalSumC_def, nonemptySubsetsIoo_one, Finset.sum_empty]

/-- Decomposition of $a_p$ by maximum subset element: $a_p = \sum_{p'=1}^{p-1} b_{p'}$. -/
theorem generalSumA_eq_sum_generalSumB (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) (p : ℕ) :
    generalSumA f₁ f₂ p = ∑ p' ∈ Finset.Icc 1 (p - 1), generalSumB f₁ f₂ p' :=
  sum_nonemptySubsetsIoo_eq_sum_subsetsWithMax p (markovMulSet f₁ f₂)

/-- Decomposition of $c_p$ by maximum subset element: $c_p = \sum_{p'=1}^{p-1} d_{p'}$. -/
theorem generalSumC_eq_sum_generalSumD (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R)
    (g₁ : ℕ → R) (g₂ : ℕ → ℕ → R) (p : ℕ) :
    generalSumC f₁ f₂ g₁ g₂ p = ∑ p' ∈ Finset.Icc 1 (p - 1), generalSumD f₁ f₂ g₁ g₂ p' :=
  sum_nonemptySubsetsIoo_eq_sum_subsetsWithMax p
    (fun S ↦ markovMulSet f₁ f₂ S * markovAddSet g₁ g₂ S)

private lemma subsetsWithMax_max_and_lt {p p' : ℕ} (hp : 1 ≤ p) (hp' : p' ∈ Finset.Icc 1 (p - 1))
    {T : Finset ℕ} (hT : T ∈ subsetsWithMax p') :
    ∃ hne : T.Nonempty, T.max' hne = p' ∧ ∀ x ∈ T, x < p := by
  obtain ⟨hsub, hp'T⟩ := mem_subsetsWithMax.mp hT
  have hp'Icc := Finset.mem_Icc.mp hp'
  refine ⟨⟨p', hp'T⟩, le_antisymm
    (Finset.max'_le T _ _ fun x hx ↦ (Finset.mem_Icc.mp (hsub hx)).2) (T.le_max' p' hp'T),
    fun x hx ↦ ?_⟩
  have hx' := Finset.mem_Icc.mp (hsub hx)
  omega

/-- Dynamic-programming recurrence for $b_p$ ($p \ge 1$):
$b_p = f_1(p) + \sum_{p'=1}^{p-1} f_2(p', p) \, b_{p'}$. -/
theorem generalSumB_rec (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) {p : ℕ} (hp : 1 ≤ p) :
    generalSumB f₁ f₂ p = f₁ p + ∑ p' ∈ Finset.Icc 1 (p - 1), f₂ p' p * generalSumB f₁ f₂ p' := by
  rw [generalSumB_def, sum_subsetsWithMax_insert hp, markovMulSet_singleton]
  congr 1
  refine Finset.sum_congr rfl fun p' hp' ↦ ?_
  rw [generalSumB_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  obtain ⟨hne, hmax, hlt⟩ := subsetsWithMax_max_and_lt hp hp' hT
  rw [markovMulSet_insert_gt f₁ f₂ hne hlt, hmax, mul_comm]

/-- Dynamic-programming recurrence for $d_p$ ($p \ge 1$):
$d_p = f_1(p) g_1(p) + \sum_{p'=1}^{p-1} f_2(p', p) \, (d_{p'} + b_{p'} \, g_2(p', p))$. -/
theorem generalSumD_rec (f₁ : ℕ → R) (f₂ : ℕ → ℕ → R) (g₁ : ℕ → R) (g₂ : ℕ → ℕ → R)
    {p : ℕ} (hp : 1 ≤ p) :
    generalSumD f₁ f₂ g₁ g₂ p = f₁ p * g₁ p +
      ∑ p' ∈ Finset.Icc 1 (p - 1),
        f₂ p' p * (generalSumD f₁ f₂ g₁ g₂ p' + generalSumB f₁ f₂ p' * g₂ p' p) := by
  rw [generalSumD_def, sum_subsetsWithMax_insert hp, markovMulSet_singleton,
    markovAddSet_singleton]
  congr 1
  refine Finset.sum_congr rfl fun p' hp' ↦ ?_
  rw [generalSumD_def, generalSumB_def, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  obtain ⟨hne, hmax, hlt⟩ := subsetsWithMax_max_and_lt hp hp' hT
  rw [markovMulSet_insert_gt f₁ f₂ hne hlt, markovAddSet_insert_gt g₁ g₂ hne hlt, hmax]
  ring

end GeneralSums

/-! ### Faulhaber power sums over characteristic-zero fields -/

private lemma sum_Icc_eq_of_step {K : Type*} [CommRing K] (f F : ℕ → K) (h0 : F 0 = 0)
    (hstep : ∀ n : ℕ, F (n + 1) - F n = f (n + 1)) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = F n := by
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, h0]
  | succ n ih =>
    have hle : 1 ≤ n + 1 := by omega
    rw [Finset.sum_Icc_succ_top hle, ih, ← hstep n]
    ring

/-- Sum of first powers $\sum_{k=1}^{p-1} k = p(p-1)/2$ over any characteristic-zero field. -/
theorem sum_Icc_pow_one {K : Type*} [Field K] [CharZero K] {p : ℕ} (hp : 1 ≤ p) :
    ∑ k ∈ Finset.Icc 1 (p - 1), (k : K) = (p : K) * ((p : K) - 1) / 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
    sum_Icc_eq_of_step (fun k : ℕ ↦ (k : K)) (fun m : ℕ ↦ ((m : K) + 1) * (((m : K) + 1) - 1) / 2)
      (by push_cast; ring) (fun m ↦ by push_cast; ring) n

/-- Sum of squares $\sum_{k=1}^{p-1} k^2 = p(p-1)(2p-1)/6$ over any characteristic-zero field. -/
theorem sum_Icc_pow_two {K : Type*} [Field K] [CharZero K] {p : ℕ} (hp : 1 ≤ p) :
    ∑ k ∈ Finset.Icc 1 (p - 1), (k : K) ^ 2 =
      (p : K) * ((p : K) - 1) * (2 * (p : K) - 1) / 6 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
    sum_Icc_eq_of_step (fun k : ℕ ↦ (k : K) ^ 2)
      (fun m : ℕ ↦ ((m : K) + 1) * (((m : K) + 1) - 1) * (2 * ((m : K) + 1) - 1) / 6)
      (by push_cast; ring) (fun m ↦ by push_cast; ring) n

/-- Sum of cubes $\sum_{k=1}^{p-1} k^3 = p^2(p-1)^2/4$ over any characteristic-zero field. -/
theorem sum_Icc_pow_three {K : Type*} [Field K] [CharZero K] {p : ℕ} (hp : 1 ≤ p) :
    ∑ k ∈ Finset.Icc 1 (p - 1), (k : K) ^ 3 = (p : K) ^ 2 * ((p : K) - 1) ^ 2 / 4 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
    sum_Icc_eq_of_step (fun k : ℕ ↦ (k : K) ^ 3)
      (fun m : ℕ ↦ ((m : K) + 1) ^ 2 * (((m : K) + 1) - 1) ^ 2 / 4)
      (by push_cast; ring) (fun m ↦ by push_cast; ring) n

/-- Sum of fourth powers $\sum_{k=1}^{p-1} k^4 = p(p-1)(2p-1)(3p^2-3p-1)/30$ over any
characteristic-zero field. -/
theorem sum_Icc_pow_four {K : Type*} [Field K] [CharZero K] {p : ℕ} (hp : 1 ≤ p) :
    ∑ k ∈ Finset.Icc 1 (p - 1), (k : K) ^ 4 =
      (p : K) * ((p : K) - 1) * (2 * (p : K) - 1) * (3 * (p : K) ^ 2 - 3 * (p : K) - 1) / 30 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
    sum_Icc_eq_of_step (fun k : ℕ ↦ (k : K) ^ 4)
      (fun m : ℕ ↦ ((m : K) + 1) * (((m : K) + 1) - 1) * (2 * ((m : K) + 1) - 1) *
        (3 * ((m : K) + 1) ^ 2 - 3 * ((m : K) + 1) - 1) / 30)
      (by push_cast; ring) (fun m ↦ by push_cast; ring) n

/-- Sum of fifth powers $\sum_{k=1}^{p-1} k^5 = p^2(p-1)^2(2p^2-2p-1)/12$ over any
characteristic-zero field. -/
theorem sum_Icc_pow_five {K : Type*} [Field K] [CharZero K] {p : ℕ} (hp : 1 ≤ p) :
    ∑ k ∈ Finset.Icc 1 (p - 1), (k : K) ^ 5 =
      (p : K) ^ 2 * ((p : K) - 1) ^ 2 * (2 * (p : K) ^ 2 - 2 * (p : K) - 1) / 12 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
    sum_Icc_eq_of_step (fun k : ℕ ↦ (k : K) ^ 5)
      (fun m : ℕ ↦ ((m : K) + 1) ^ 2 * (((m : K) + 1) - 1) ^ 2 *
        (2 * ((m : K) + 1) ^ 2 - 2 * ((m : K) + 1) - 1) / 12)
      (by push_cast; ring) (fun m ↦ by push_cast; ring) n

end Papers.arxiv_2402_15063
