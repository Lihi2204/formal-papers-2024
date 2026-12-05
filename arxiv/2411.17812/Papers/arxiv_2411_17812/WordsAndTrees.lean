module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan F. Pulido, José L. Ramírez, Andrés R.
   Vindas-Meléndez, "Generating Trees and Fibonacci Polyominoes", arXiv:2411.17812,
   https://arxiv.org/abs/2411.17812v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.FactorAvoidance
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Generating Trees, $p$-Fibonacci Numbers, and $p$-Fibonacci Words

This module formalizes the combinatorial foundations of *Generating Trees and Fibonacci
Polyominoes* (Pulido, Ramírez, and Vindas-Meléndez, `arXiv:2411.17812v1`), covering the
$p$-generalized Fibonacci numbers, the generating tree production system $\Omega_p$, and
$p$-Fibonacci words $\mathcal{W}_n^{(p)}$ together with their last-column decompositions and
exact enumeration.

## Main declarations

- `genFib`, `genFibNat`, `genFibNat_eq_two_pow`, `genFibNat_two_eq_fib`, `genFibNat_one_left`,
  `genFibNat_pos`:
  the $p$-generalized Fibonacci sequence $F_{p,n}$ and its basic identities.
- `GeneratingTreeRule`, `generatingTreeLevels`, `generatingTreeSeq`, `omegaProdSystem`,
  `generatingTreeSeq_omegaProdSystem`, `omegaProdSystem_three_bench`:
  generating tree production systems, the $p$-generalized system $\Omega_p$, and the proof that
  level $n$ has size $F_{p,n+2}$.
- `IsFibStep`, `IsFibWord`, `fibWordsOfLen`, `fibWordsLastCol`, `fibWordsLastColCase1Equiv`,
  `fibWordsLastColCase2Equiv`, `card_fibWordsOfLen_eq_genFibNat`,
  `generatingTreeLevels_length_eq_card_fibWordsOfLen`:
  $p$-Fibonacci words $\mathcal{W}_n^{(p)}$, their last-column partition and suffix decompositions,
  tree-level count correspondence, and exact enumeration $|\mathcal{W}_n^{(p)}| = F_{p,n+1}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.17812v1`):
- Section 1: `genFib`, `genFibNat`, `genFibNat_eq_two_pow`,
  `genFibNat_two_eq_fib`.
- Section 1: `GeneratingTreeRule`, `generatingTreeLevels`,
  `generatingTreeSeq`, `omegaProdSystem`, `generatingTreeSeq_omegaProdSystem`,
  `omegaProdSystem_three_bench`.
- Section 1 and Subsection 2.1: `IsFibStep`, `IsFibWord`,
  `fibWordsOfLen`, `fibWordsLastCol`, `fibWordsLastColCase1Equiv`, `fibWordsLastColCase2Equiv`,
  `card_fibWordsOfLen_eq_genFibNat`, `fibWordsOfLen_three_four_eq`,
  `fibWordsOfLen_three_four_card`.

## Formalization Notes

- Subsection 2.1, Cases 1 and 2: the prose states that a polyomino in $\mathcal{B}_n^{(p,i)}$
  "starts with a column of $p$ cells, followed by a polyomino $P'$ in $\mathcal{B}_{n-1}^{(p,i+1)}$"
  (or $\mathcal{B}_{n-1}^{(p,j)}$ in Case 2); prepending $p$ on the left leaves the last column
  equal to that of $P'$ (so $i + 1$ rather than $i$ in Case 1) and alters Case 1's area shift
  (`prepend_col_not_mem_fibWordsLastCol`). Appending column $i$ (Case 1) or $p$ (Case 2) on the
  right (`fibWordsLastColCase1Equiv` and `fibWordsLastColCase2Equiv`) gives the valid bijection.
  (As a minor typesetting note in Section 1, the displayed set for $\mathcal{W}_4^{(3)}$ repeats
  `3323` twice inside set braces while having $7 = F_{3,5}$ distinct elements; see
  `fibWordsOfLen_three_four_eq` and `fibWordsOfLen_three_four_card`.)
-/

@[expose] public section

namespace Papers.arxiv_2411_17812

section GeneralizedFibonacci

/-- The `p`-generalized Fibonacci sequence `genFib p n` indexed by `ℤ`, satisfying
`genFib p n = 0` for `n ≤ 0`, `genFib p 1 = 1`, and
`genFib p n = ∑ i ∈ Finset.Icc 1 p, genFib p (n - i)` for `1 < n`. -/
def genFib (p : ℕ) (n : ℤ) : ℕ :=
  if n ≤ 0 then 0
  else if n = 1 then 1
  else ∑ i ∈ (Finset.Icc 1 p).attach, genFib p (n - i.1)
termination_by n.toNat
decreasing_by
  have hi1 : 1 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
  omega

/-- Definitional unfolding of `genFib p n`. -/
lemma genFib_def (p : ℕ) (n : ℤ) :
    genFib p n = if n ≤ 0 then 0 else if n = 1 then 1
      else ∑ i ∈ Finset.Icc 1 p, genFib p (n - i) := by
  conv_lhs => rw [genFib]
  by_cases h0 : n ≤ 0
  · simp [h0]
  · by_cases h1 : n = 1
    · simp [h1]
    · simp only [h0, h1, ↓reduceIte]
      exact Finset.sum_attach (Finset.Icc 1 p) fun i ↦ genFib p (n - i)

/-- For every nonpositive integer `n ≤ 0`, `genFib p n = 0`. -/
lemma genFib_of_nonpos (p : ℕ) {n : ℤ} (hn : n ≤ 0) : genFib p n = 0 := by
  rw [genFib_def, ite_eq_left_iff.mpr (fun h ↦ (h hn).elim)]

@[simp]
lemma genFib_zero (p : ℕ) : genFib p 0 = 0 :=
  genFib_of_nonpos p le_rfl

@[simp]
lemma genFib_one (p : ℕ) : genFib p 1 = 1 := by
  rw [genFib_def, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]

/-- Recurrence relation for `genFib p n` when `1 < n`. -/
lemma genFib_of_one_lt (p : ℕ) {n : ℤ} (hn : 1 < n) :
    genFib p n = ∑ i ∈ Finset.Icc 1 p, genFib p (n - i) := by
  rw [genFib_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

/-- The `p`-generalized Fibonacci sequence restricted to natural-number indices `n : ℕ`. -/
def genFibNat (p n : ℕ) : ℕ :=
  genFib p n

/-- Definitional unfolding of `genFibNat p n`. -/
lemma genFibNat_def (p n : ℕ) : genFibNat p n = genFib p n :=
  rfl

@[simp]
lemma genFibNat_zero (p : ℕ) : genFibNat p 0 = 0 :=
  genFib_zero p

@[simp]
lemma genFibNat_one (p : ℕ) : genFibNat p 1 = 1 :=
  genFib_one p

/-- Recurrence relation for `genFibNat p n` when `1 < n`, guarding `i ≤ n` on the truncated
natural-number subtraction `n - i`. -/
lemma genFibNat_of_one_lt (p : ℕ) {n : ℕ} (hn : 1 < n) :
    genFibNat p n = ∑ i ∈ Finset.Icc 1 p, if i ≤ n then genFibNat p (n - i) else 0 := by
  rw [genFibNat_def, genFib_of_one_lt p (by omega)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hin
  · have hcast : ((n : ℤ) - (i : ℤ)) = ((n - i : ℕ) : ℤ) := by omega
    rw [hcast, genFibNat_def]
  · exact genFib_of_nonpos p (by omega)

/-- Simplified recurrence relation for `genFibNat p n` when `1 < n` and `p ≤ n`. -/
lemma genFibNat_add_rec (p : ℕ) {n : ℕ} (hn : 1 < n) (hpn : p ≤ n) :
    genFibNat p n = ∑ i ∈ Finset.Icc 1 p, genFibNat p (n - i) := by
  rw [genFibNat_of_one_lt p hn]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hip : i ≤ p := (Finset.mem_Icc.mp hi).2
  exact ite_eq_left_iff.mpr (fun h ↦ (h (hip.trans hpn)).elim)

/-- For `1 < n ≤ p`, the `p`-generalized Fibonacci number satisfies `F_{p,n} = 2^(n - 2)`. -/
theorem genFibNat_eq_two_pow {p n : ℕ} (hn1 : 1 < n) (hnp : n ≤ p) :
    genFibNat p n = 2 ^ (n - 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [genFibNat_of_one_lt p hn1]
    have hsplit : (∑ i ∈ Finset.Icc 1 p, if i ≤ n then genFibNat p (n - i) else 0) =
        ∑ i ∈ Finset.Icc 1 n, genFibNat p (n - i) := by
      have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 p := Finset.Icc_subset_Icc_right hnp
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_Icc.mp hi).2).elim)
      · intro i hi hi_not
        simp only [Finset.mem_Icc, not_and, not_le] at hi_not
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        exact ite_eq_right_iff.mpr (by omega)
    rw [hsplit]
    have hsum_range : (∑ i ∈ Finset.Icc 1 n, genFibNat p (n - i)) =
        ∑ j ∈ Finset.range n, genFibNat p j := by
      refine Finset.sum_nbij' (fun i ↦ n - i) (fun j ↦ n - j)
        (fun i hi ↦ by simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega)
        (fun j hj ↦ by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega)
        (fun i hi ↦ by simp only [Finset.mem_Icc] at hi; omega)
        (fun j hj ↦ by simp only [Finset.mem_range] at hj; omega)
        (fun _ _ ↦ rfl)
    rw [hsum_range]
    rcases Nat.lt_trichotomy n 2 with hn2 | rfl | hn2
    · omega
    · simp [Finset.sum_range_succ]
    · have hrec : (∑ j ∈ Finset.range n, genFibNat p j) =
          (∑ j ∈ Finset.range 2, genFibNat p j) +
            ∑ j ∈ Finset.Ico 2 n, genFibNat p j := by
        have hun : Finset.range 2 ∪ Finset.Ico 2 n = Finset.range n := by
          ext x
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
          omega
        have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 n) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_range] at hx1
          simp only [Finset.mem_Ico] at hx2
          omega
        rw [← hun, Finset.sum_union hdisj]
      rw [hrec, Finset.sum_range_succ, Finset.sum_range_one, genFibNat_zero, genFibNat_one,
        zero_add]
      have hico : ∑ j ∈ Finset.Ico 2 n, genFibNat p j = ∑ j ∈ Finset.Ico 2 n, 2 ^ (j - 2) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Ico] at hj
        exact ih j hj.2 hj.1 (by omega)
      rw [hico]
      have hshift : ∑ j ∈ Finset.Ico 2 n, 2 ^ (j - 2) = ∑ k ∈ Finset.range (n - 2), 2 ^ k := by
        refine Finset.sum_nbij' (fun j ↦ j - 2) (fun k ↦ k + 2)
          (fun j hj ↦ by simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega)
          (fun k hk ↦ by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega)
          (fun j hj ↦ by simp only [Finset.mem_Ico] at hj; omega)
          (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
      rw [hshift]
      clear hsplit hsum_range hrec hico hshift
      induction (n - 2) with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ← add_assoc, ihm, pow_succ, mul_two]

/-- For `p = 2`, the `2`-generalized Fibonacci sequence coincides with `Nat.fib`. -/
theorem genFibNat_two_eq_fib (n : ℕ) : genFibNat 2 n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [genFibNat_add_rec 2 (by omega) (by omega)]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    have h1 : n + 2 - 1 = n + 1 := by omega
    have h2 : n + 2 - 2 = n := by omega
    rw [hIcc, Finset.sum_pair (by decide), h1, h2, ih1, ih0, Nat.fib_add_two, add_comm]

/-- For `p = 1` and `n ≥ 1`, `genFibNat 1 n = 1`. -/
theorem genFibNat_one_left {n : ℕ} (hn : 1 ≤ n) : genFibNat 1 n = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h1 | hgt
    · have : n = 0 := by omega
      subst this; simp
    · rw [genFibNat_add_rec 1 hgt (by omega), Finset.Icc_self, Finset.sum_singleton,
        Nat.add_sub_cancel]
      exact ih (by omega)

/-- For `p ≥ 1` and `n ≥ 1`, `genFibNat p n > 0`. -/
theorem genFibNat_pos {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) : 0 < genFibNat p n := by
  rcases eq_or_lt_of_le hn with rfl | hn1
  · simp
  · rw [genFibNat_of_one_lt p hn1]
    have h1_mem : 1 ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨le_rfl, hp⟩
    have hterm : 0 < if 1 ≤ n then genFibNat p (n - 1) else 0 := by
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim)]
      exact genFibNat_pos hp (by omega)
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun i ↦ if i ≤ n then genFibNat p (n - i) else 0)
        (fun i _ ↦ Nat.zero_le _) h1_mem)

end GeneralizedFibonacci

section GeneratingTrees

/-- A labelled generating tree production system with label type `L`, specified by a root label
`root` and a child-list production rule `children`. -/
@[ext]
structure GeneratingTreeRule (L : Type*) where
  /-- The label of the root node at level `0`. -/
  root : L
  /-- The ordered list of child labels produced by a node of a given label. -/
  children : L → List L

/-- The list of node labels at level `n` in the generating tree induced by `Ω`. -/
def generatingTreeLevels {L : Type*} (Ω : GeneratingTreeRule L) : ℕ → List L
  | 0 => [Ω.root]
  | n + 1 => (generatingTreeLevels Ω n).flatMap Ω.children

/-- Definitional unfolding of `generatingTreeLevels` at level `0`. -/
@[simp]
lemma generatingTreeLevels_zero {L : Type*} (Ω : GeneratingTreeRule L) :
    generatingTreeLevels Ω 0 = [Ω.root] := rfl

/-- Definitional unfolding of `generatingTreeLevels` at level `n + 1`. -/
@[simp]
lemma generatingTreeLevels_succ {L : Type*} (Ω : GeneratingTreeRule L) (n : ℕ) :
    generatingTreeLevels Ω (n + 1) = (generatingTreeLevels Ω n).flatMap Ω.children := rfl

/-- The number of nodes `a_n` at level `n` in the generating tree induced by `Ω`. -/
def generatingTreeSeq {L : Type*} (Ω : GeneratingTreeRule L) (n : ℕ) : ℕ :=
  (generatingTreeLevels Ω n).length

/-- Definitional unfolding of `generatingTreeSeq`. -/
lemma generatingTreeSeq_def {L : Type*} (Ω : GeneratingTreeRule L) (n : ℕ) :
    generatingTreeSeq Ω n = (generatingTreeLevels Ω n).length := rfl

/-- The `p`-generalized production system `Ω_p` on `Fin p`, where `0` encodes the label `(1)` and
`j` (`1 ≤ j ≤ p - 1`) encodes `(2_j)`. -/
def omegaProdSystem (p : ℕ) (hp : 1 ≤ p) : GeneratingTreeRule (Fin p) where
  root := ⟨p - 1, by omega⟩
  children := fun ⟨k, _⟩ ↦
    if k = 0 then [⟨p - 1, by omega⟩]
    else [⟨p - 1, by omega⟩, ⟨k - 1, by omega⟩]

@[simp]
lemma omegaProdSystem_root {p : ℕ} (hp : 1 ≤ p) :
    (omegaProdSystem p hp).root = ⟨p - 1, by omega⟩ := rfl

@[simp]
lemma omegaProdSystem_children_zero {p : ℕ} (hp : 1 ≤ p) :
    (omegaProdSystem p hp).children ⟨0, by omega⟩ = [⟨p - 1, by omega⟩] := by
  simp [omegaProdSystem]

@[simp]
lemma omegaProdSystem_children_succ {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : k + 1 < p) :
    (omegaProdSystem p hp).children ⟨k + 1, hk⟩ =
      [⟨p - 1, by omega⟩, ⟨k, by omega⟩] := by
  simp [omegaProdSystem]

private def omegaStep (p : ℕ) (hp : 1 ≤ p) : ℕ → Fin p → List (Fin p)
  | 0, k => [k]
  | n + 1, k => (omegaStep p hp n k).flatMap (omegaProdSystem p hp).children

private lemma omegaStep_succ_children (p : ℕ) (hp : 1 ≤ p) (n : ℕ) (k : Fin p) :
    omegaStep p hp (n + 1) k =
      ((omegaProdSystem p hp).children k).flatMap (fun x ↦ omegaStep p hp n x) := by
  induction n generalizing k with
  | zero => simp [omegaStep]
  | succ n ih =>
    calc omegaStep p hp (n + 2) k
        = (omegaStep p hp (n + 1) k).flatMap (omegaProdSystem p hp).children := rfl
      _ = (((omegaProdSystem p hp).children k).flatMap
            (fun x ↦ omegaStep p hp n x)).flatMap (omegaProdSystem p hp).children := by
          rw [ih k]
      _ = ((omegaProdSystem p hp).children k).flatMap
            (fun x ↦ (omegaStep p hp n x).flatMap (omegaProdSystem p hp).children) := by
          rw [List.flatMap_assoc]
      _ = ((omegaProdSystem p hp).children k).flatMap (fun x ↦ omegaStep p hp (n + 1) x) := rfl

private lemma generatingTreeLevels_omegaProdSystem (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    generatingTreeLevels (omegaProdSystem p hp) n = omegaStep p hp n ⟨p - 1, by omega⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [generatingTreeLevels_succ, ih]
    rfl

private lemma omegaStep_length_eq_sum {p : ℕ} (hp : 1 ≤ p) :
    ∀ n (k : Fin p),
      (omegaStep p hp n k).length =
        if n ≤ k.1 then 2 ^ n
        else ∑ i ∈ Finset.Icc 1 (k.1 + 1),
          (omegaStep p hp (n - i) ⟨p - 1, by omega⟩).length := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ⟨k, hk⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [omegaStep]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      rcases eq_or_ne k 0 with rfl | hk0
      · have hnot : ¬ m + 1 ≤ 0 := by omega
        have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
          omegaStep_succ_children p hp m ⟨0, hk⟩, omegaProdSystem_children_zero hp,
          List.flatMap_singleton, zero_add, Finset.Icc_self, Finset.sum_singleton, hsub]
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [omegaStep_succ_children p hp m ⟨k' + 1, hk⟩, omegaProdSystem_children_succ hp hk,
          List.flatMap_cons, List.flatMap_singleton, List.length_append]
        have ih_p := ih m (by omega) ⟨p - 1, by omega⟩
        have ih_k := ih m (by omega) ⟨k', by omega⟩
        by_cases hmk : m + 1 ≤ k' + 1
        · have hm_le_k : m ≤ k' := by omega
          have hmp : m ≤ p - 1 := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hmk).elim), ih_p, ih_k,
            ite_eq_left_iff.mpr (fun h ↦ (h hmp).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hm_le_k).elim), pow_succ, mul_two]
        · have hnot_mk : ¬ m ≤ k' := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ (hmk h).elim), ih_k,
            ite_eq_right_iff.mpr (fun h ↦ (hnot_mk h).elim)]
          have hIcc_split : Finset.Icc 1 (k' + 1 + 1) =
              insert 1 ((Finset.Icc 1 (k' + 1)).image (· + 1)) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro ⟨hx1, hx2⟩
              rcases eq_or_lt_of_le hx1 with rfl | hx1'
              · exact Or.inl rfl
              · right
                refine ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
            · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
          have h1_not_mem : 1 ∉ (Finset.Icc 1 (k' + 1)).image (· + 1) := by
            simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
            intro y hy _
            omega
          have hsub0 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          rw [hIcc_split, Finset.sum_insert h1_not_mem, Finset.sum_image]
          · rw [hsub0]
            refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
            have hsub : m + 1 - (j + 1) = m - j := by omega
            rw [hsub]
          · intro a _ b _ hab
            exact Nat.succ.inj hab

private lemma omegaStep_root_length {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (omegaStep p hp n ⟨p - 1, by omega⟩).length = genFibNat p (n + 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hlen := omegaStep_length_eq_sum hp n ⟨p - 1, by omega⟩
    rw [hlen]
    change (if n ≤ p - 1 then 2 ^ n
      else ∑ i ∈ Finset.Icc 1 (p - 1 + 1),
        (omegaStep p hp (n - i) ⟨p - 1, by omega⟩).length) = genFibNat p (n + 2)
    by_cases hnp : n ≤ p - 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hnp).elim)]
      rcases eq_or_lt_of_le hnp with rfl | hlt
      · -- n = p - 1, so n + 2 = p + 1! Use genFibNat_add_rec or direct proof!
        have hp1 : p - 1 + 1 = p := by omega
        have hpn : p ≤ p - 1 + 2 := by omega
        rw [genFibNat_add_rec p (by omega) hpn]
        have hsum_range : (∑ i ∈ Finset.Icc 1 p, genFibNat p (p - 1 + 2 - i)) =
            ∑ j ∈ Finset.range (p + 1), genFibNat p j := by
          have hp12 : p - 1 + 2 = p + 1 := by omega
          rw [hp12]
          have hshift : (∑ i ∈ Finset.Icc 1 p, genFibNat p (p + 1 - i)) =
              ∑ j ∈ Finset.Ico 1 (p + 1), genFibNat p j := by
            refine Finset.sum_nbij' (fun i ↦ p + 1 - i) (fun j ↦ p + 1 - j)
              (fun i hi ↦ by simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_Ico]; omega)
              (fun j hj ↦ by simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_Icc]; omega)
              (fun i hi ↦ by simp only [Finset.mem_Icc] at hi; omega)
              (fun j hj ↦ by simp only [Finset.mem_Ico] at hj; omega)
              (fun _ _ ↦ rfl)
          rw [hshift]
          have hun0 : {0} ∪ Finset.Ico 1 (p + 1) = Finset.range (p + 1) := by
            ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico,
              Finset.mem_range]; omega
          have hdisj0 : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 (p + 1)) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [Finset.mem_singleton] at hx1; simp only [Finset.mem_Ico] at hx2; omega
          rw [← hun0, Finset.sum_union hdisj0, Finset.sum_singleton, genFibNat_zero, zero_add]
        rw [hsum_range]
        rcases eq_or_lt_of_le hp with rfl | hp2
        · simp [Finset.sum_range_succ]
        · have hun : Finset.range 2 ∪ Finset.Ico 2 (p + 1) = Finset.range (p + 1) := by
            ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 (p + 1)) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [Finset.mem_range] at hx1; simp only [Finset.mem_Ico] at hx2; omega
          rw [← hun, Finset.sum_union hdisj, Finset.sum_range_succ, Finset.sum_range_one,
            genFibNat_zero, genFibNat_one, zero_add]
          have hico : ∑ j ∈ Finset.Ico 2 (p + 1), genFibNat p j =
              ∑ j ∈ Finset.Ico 2 (p + 1), 2 ^ (j - 2) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [Finset.mem_Ico] at hj
            exact genFibNat_eq_two_pow hj.1 (by omega)
          rw [hico]
          have hshift : ∑ j ∈ Finset.Ico 2 (p + 1), 2 ^ (j - 2) =
              ∑ k ∈ Finset.range (p - 1), 2 ^ k := by
            refine Finset.sum_nbij' (fun j ↦ j - 2) (fun k ↦ k + 2)
              (fun j hj ↦ by simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega)
              (fun k hk ↦ by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega)
              (fun j hj ↦ by simp only [Finset.mem_Ico] at hj; omega)
              (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
          rw [hshift]
          clear hlen hnp hp1 hpn hsum_range hun hdisj hico hshift
          induction (p - 1) with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, ← add_assoc, ← ihm, pow_succ, mul_two]
      · have hnp2 : n + 2 ≤ p := by omega
        have hfib := genFibNat_eq_two_pow (p := p) (n := n + 2) (by omega) hnp2
        simpa only [Nat.add_sub_cancel] using hfib.symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hnp h).elim)]
      have hp1 : p - 1 + 1 = p := by omega
      have hpn : p ≤ n + 2 := by omega
      rw [hp1, genFibNat_add_rec p (by omega) hpn]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_icc := Finset.mem_Icc.mp hi
      have hi1 : 1 ≤ i := hi_icc.1
      have hip : i ≤ p := hi_icc.2
      have hin : i ≤ n := by omega
      have hlt : n - i < n := by omega
      have ih_i := ih (n - i) hlt
      have hsub : n + 2 - i = n - i + 2 := by omega
      rw [ih_i, hsub]

/-- The level-`n` count `generatingTreeSeq (omegaProdSystem p hp) n` of the generating tree
`Ω_p` equals the `p`-generalized Fibonacci number `F_{p,n+2}`. -/
theorem generatingTreeSeq_omegaProdSystem {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    generatingTreeSeq (omegaProdSystem p hp) n = genFibNat p (n + 2) := by
  rw [generatingTreeSeq_def, generatingTreeLevels_omegaProdSystem]
  exact omegaStep_root_length hp n

/-- Benchmark check for `Ω_3`: the first five level counts are `1, 2, 4, 7, 13`. -/
theorem omegaProdSystem_three_bench :
    [0, 1, 2, 3, 4].map (generatingTreeSeq (omegaProdSystem 3 (by omega))) = [1, 2, 4, 7, 13] := by
  decide

end GeneratingTrees

section FibonacciWords

/-- Transition step relation between adjacent digits in a `p`-Fibonacci word: from `a`, the next
digit `b` must be `p` if `a = 1`, or either `a - 1` or `p` if `2 ≤ a ≤ p`. -/
def IsFibStep (p a b : ℕ) : Prop :=
  (a = 1 ∧ b = p) ∨ (2 ≤ a ∧ a ≤ p ∧ (b = a - 1 ∨ b = p))

/-- Definitional unfolding of `IsFibStep p a b`. -/
lemma isFibStep_iff (p a b : ℕ) :
    IsFibStep p a b ↔ (a = 1 ∧ b = p) ∨ (2 ≤ a ∧ a ≤ p ∧ (b = a - 1 ∨ b = p)) :=
  Iff.rfl

instance instDecidableRelIsFibStep (p : ℕ) : DecidableRel (IsFibStep p) :=
  fun a b ↦ inferInstanceAs (Decidable ((a = 1 ∧ b = p) ∨ (2 ≤ a ∧ a ≤ p ∧ (b = a - 1 ∨ b = p))))

/-- A list `u : List ℕ` is a `p`-Fibonacci word if it is empty or starts with `p` and all adjacent
pairs satisfy `IsFibStep p`. -/
def IsFibWord (p : ℕ) (u : List ℕ) : Prop :=
  u = [] ∨ ∃ rest, u = p :: rest ∧ u.IsChain (IsFibStep p)

/-- Definitional unfolding of `IsFibWord p u`. -/
lemma isFibWord_iff (p : ℕ) (u : List ℕ) :
    IsFibWord p u ↔ u = [] ∨ ∃ rest, u = p :: rest ∧ u.IsChain (IsFibStep p) :=
  Iff.rfl

instance instDecidablePredIsFibWord (p : ℕ) : DecidablePred (IsFibWord p) := by
  intro u
  rcases u with _ | ⟨a, rest⟩
  · exact isTrue (Or.inl rfl)
  · refine decidable_of_iff (a = p ∧ (a :: rest).IsChain (IsFibStep p)) ?_
    simp [IsFibWord]

@[simp]
lemma isFibWord_nil (p : ℕ) : IsFibWord p [] :=
  Or.inl rfl

@[simp]
lemma isFibWord_singleton (p : ℕ) : IsFibWord p [p] :=
  Or.inr ⟨[], rfl, List.isChain_singleton p⟩

lemma isFibWord_cons_iff {p a : ℕ} {rest : List ℕ} :
    IsFibWord p (a :: rest) ↔ a = p ∧ (a :: rest).IsChain (IsFibStep p) := by
  constructor
  · rintro (h | ⟨r, hr, hch⟩)
    · simp at h
    · cases hr; exact ⟨rfl, hch⟩
  · rintro ⟨rfl, hch⟩
    exact Or.inr ⟨rest, rfl, hch⟩

lemma IsFibStep.mem_bounds {p a b : ℕ} (hp : 1 ≤ p) (hab : IsFibStep p a b) :
    (1 ≤ a ∧ a ≤ p) ∧ (1 ≤ b ∧ b ≤ p) := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨ha2, hap, rfl | rfl⟩ <;> omega

lemma IsFibWord.mem_Icc {p : ℕ} (hp : 1 ≤ p) {u : List ℕ} (hu : IsFibWord p u)
    {c : ℕ} (hc : c ∈ u) : 1 ≤ c ∧ c ≤ p := by
  rcases hu with rfl | ⟨rest, rfl, hch⟩
  · simp at hc
  · rcases List.mem_cons.mp hc with rfl | hc_rest
    · omega
    · refine hch.cons_induction (fun x ↦ 1 ≤ x ∧ x ≤ p) rest ?_ ⟨hp, le_rfl⟩ c hc_rest
      intro x y hxy _
      exact (hxy.mem_bounds hp).2

lemma IsFibWord.pos_of_mem {p : ℕ} (hp : 1 ≤ p) {u : List ℕ} (hu : IsFibWord p u)
    {c : ℕ} (hc : c ∈ u) : 0 < c :=
  (hu.mem_Icc hp hc).1

lemma IsFibWord.head_eq {p : ℕ} {u : List ℕ} (hu : IsFibWord p u) (hne : u ≠ []) :
    u.head hne = p := by
  rcases hu with rfl | ⟨rest, rfl, _⟩
  · exact (hne rfl).elim
  · rfl

lemma IsFibWord.dropLast {p : ℕ} {u : List ℕ} (hu : IsFibWord p u) : IsFibWord p u.dropLast := by
  rcases u with _ | ⟨a, rest⟩
  · simp
  · rcases isFibWord_cons_iff.mp hu with ⟨rfl, hch⟩
    rcases rest with _ | ⟨b, rest'⟩
    · simp
    · rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
      exact isFibWord_cons_iff.mpr ⟨rfl, hch.dropLast⟩

lemma IsFibWord.append_singleton_iff {p b : ℕ} (hp : 1 ≤ p) {v : List ℕ} (hv_ne : v ≠ []) :
    IsFibWord p (v ++ [b]) ↔ IsFibWord p v ∧ IsFibStep p (v.getLast hv_ne) b := by
  rcases v with _ | ⟨a, rest⟩
  · exact (hv_ne rfl).elim
  · rw [List.cons_append, isFibWord_cons_iff, isFibWord_cons_iff]
    constructor
    · rintro ⟨rfl, hch⟩
      have hleft : (a :: rest).IsChain (IsFibStep a) := by
        rw [← List.cons_append] at hch
        exact hch.left_of_append
      have hrel := hch.rel_getLast_head_of_append (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      exact ⟨⟨rfl, hleft⟩, hrel⟩
    · rintro ⟨⟨rfl, hch⟩, hrel⟩
      refine ⟨rfl, ?_⟩
      rw [← List.cons_append]
      refine hch.append (List.isChain_singleton b) fun x hx y hy ↦ ?_
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff] at hx
      rw [List.head?_cons, Option.mem_some_iff] at hy
      subst hx hy
      exact hrel

/-- Admissible successor digits following `a` in a `p`-Fibonacci word. -/
def fibWordSteps (p a : ℕ) : List ℕ :=
  if a = 1 then [p]
  else if 2 ≤ a ∧ a ≤ p then [a - 1, p]
  else []

private lemma mem_fibWordSteps_iff {p a b : ℕ} (hp : 1 ≤ p) :
    b ∈ fibWordSteps p a ↔ IsFibStep p a b := by
  simp only [fibWordSteps, IsFibStep]
  split_ifs with ha1 ha2
  · subst ha1
    simp only [List.mem_singleton, true_and]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · simp only [List.not_mem_nil, false_iff, not_or, not_and]
    omega

/-- Auxiliary inductive enumeration of `p`-Fibonacci words by length. -/
def fibWordsAux (p : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | 1 => {[p]}
  | n + 2 => (fibWordsAux p (n + 1)).biUnion fun v ↦
      if hv : v = [] then ∅
      else ((fibWordSteps p (v.getLast hv)).toFinset).image fun b ↦ v ++ [b]

private lemma mem_fibWordsAux {p : ℕ} (hp : 1 ≤ p) :
    ∀ (n : ℕ) {u : List ℕ}, u ∈ fibWordsAux p n ↔ IsFibWord p u ∧ u.length = n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro u
    simp only [fibWordsAux, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h ▸ isFibWord_nil p, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | one =>
    intro u
    simp only [fibWordsAux, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨isFibWord_singleton p, rfl⟩
    · rintro ⟨hu, hlen⟩
      rcases u with _ | ⟨a, rest⟩
      · simp at hlen
      · simp only [List.length_cons] at hlen
        have hr0 : rest.length = 0 := by omega
        obtain rfl := List.length_eq_zero_iff.mp hr0
        rw [(isFibWord_cons_iff.mp hu).1]
  | more n _ ih1 =>
    intro u
    change u ∈ (fibWordsAux p (n + 1)).biUnion _ ↔ _
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨v, hv_mem, hu_mem⟩
      rw [ih1] at hv_mem
      have hv_ne : v ≠ [] := by intro h; rw [h] at hv_mem; simp at hv_mem
      have hu_mem' : u ∈ Finset.image (fun b ↦ v ++ [b])
          (fibWordSteps p (v.getLast hv_ne)).toFinset := by
        simpa [hv_ne] using hu_mem
      rw [Finset.mem_image] at hu_mem'
      rcases hu_mem' with ⟨b, hb_step, rfl⟩
      rw [List.mem_toFinset, mem_fibWordSteps_iff hp] at hb_step
      refine ⟨(IsFibWord.append_singleton_iff hp hv_ne).mpr ⟨hv_mem.1, hb_step⟩, ?_⟩
      simp [hv_mem.2]
    · rintro ⟨hu, hlen⟩
      have hu_ne : u ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      have hv_ne : u.dropLast ≠ [] := by
        intro h
        have hlen_dl := congrArg List.length h
        simp only [List.length_dropLast, List.length_nil] at hlen_dl
        omega
      refine ⟨u.dropLast, ?_, ?_⟩
      · rw [ih1]
        exact ⟨hu.dropLast, by simp [hlen]⟩
      · simp only [hv_ne, ↓reduceDIte, Finset.mem_image]
        refine ⟨u.getLast hu_ne, ?_, List.dropLast_append_getLast hu_ne⟩
        rw [List.mem_toFinset, mem_fibWordSteps_iff hp]
        have hu_split : u = u.dropLast ++ [u.getLast hu_ne] :=
          (List.dropLast_append_getLast hu_ne).symm
        rw [hu_split] at hu
        exact ((IsFibWord.append_singleton_iff hp hv_ne).mp hu).2

private lemma isFibStep_zero_false (b : ℕ) : ¬ IsFibStep 0 0 b := by
  intro h
  rcases (isFibStep_iff 0 0 b).mp h with ⟨h01, _⟩ | ⟨ha2, _, _⟩
  · omega
  · omega

private lemma isFibWord_zero_iff (u : List ℕ) : IsFibWord 0 u ↔ u = [] ∨ u = [0] := by
  constructor
  · rintro (rfl | ⟨rest, rfl, hch⟩)
    · exact Or.inl rfl
    · rcases rest with _ | ⟨b, _⟩
      · exact Or.inr rfl
      · exact (isFibStep_zero_false b (List.isChain_cons_cons.mp hch).1).elim
  · rintro (rfl | rfl)
    · exact isFibWord_nil 0
    · exact isFibWord_singleton 0

/-- The finite set `W_n^{(p)}` of `p`-Fibonacci words of length `n`. -/
def fibWordsOfLen (p n : ℕ) : Finset (List ℕ) :=
  if p = 0 then (if n = 0 then {[]} else if n = 1 then {[0]} else ∅)
  else fibWordsAux p n

/-- Membership characterization for `fibWordsOfLen p n`. -/
@[simp, grind =]
lemma mem_fibWordsOfLen {p n : ℕ} {u : List ℕ} :
    u ∈ fibWordsOfLen p n ↔ IsFibWord p u ∧ u.length = n := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [fibWordsOfLen, ↓reduceIte]
    split_ifs with hn0 hn1
    · subst hn0
      simp only [Finset.mem_singleton, List.length_eq_zero_iff]
      exact ⟨fun h ↦ ⟨h ▸ isFibWord_nil 0, h⟩, fun ⟨_, h⟩ ↦ h⟩
    · subst hn1
      simp only [Finset.mem_singleton, isFibWord_zero_iff]
      constructor
      · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
      · rintro ⟨rfl | rfl, hlen⟩ <;> simp_all
    · simp only [Finset.notMem_empty, false_iff, not_and]
      intro hu hlen
      rcases (isFibWord_zero_iff u).mp hu with rfl | rfl
      · simp at hlen; exact hn0 hlen.symm
      · simp at hlen; exact hn1 hlen.symm
  · simp only [fibWordsOfLen, hp0, ↓reduceIte]
    exact mem_fibWordsAux (Nat.pos_of_ne_zero hp0) n

@[simp]
lemma fibWordsOfLen_zero (p : ℕ) : fibWordsOfLen p 0 = {[]} := by
  ext u
  simp only [mem_fibWordsOfLen, List.length_eq_zero_iff, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ isFibWord_nil p, h⟩⟩

@[simp]
lemma fibWordsOfLen_one (p : ℕ) : fibWordsOfLen p 1 = {[p]} := by
  ext u
  simp only [mem_fibWordsOfLen, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, hlen⟩
    rcases u with _ | ⟨a, rest⟩
    · simp at hlen
    · simp only [List.length_cons] at hlen
      have hr0 : rest.length = 0 := by omega
      obtain rfl := List.length_eq_zero_iff.mp hr0
      rw [(isFibWord_cons_iff.mp hu).1]
  · rintro rfl
    exact ⟨isFibWord_singleton p, rfl⟩

/-- The finite set `B_n^{(p,i)}` (word model) of `p`-Fibonacci words of length `n` whose last
digit is `i`. -/
def fibWordsLastCol (p n i : ℕ) : Finset (List ℕ) :=
  (fibWordsOfLen p n).filter fun u ↦ u.getLast? = some i

/-- Membership characterization for `fibWordsLastCol p n i`. -/
@[simp, grind =]
lemma mem_fibWordsLastCol {p n i : ℕ} {u : List ℕ} :
    u ∈ fibWordsLastCol p n i ↔ IsFibWord p u ∧ u.length = n ∧ u.getLast? = some i := by
  simp only [fibWordsLastCol, Finset.mem_filter, mem_fibWordsOfLen, and_assoc]

@[simp]
lemma fibWordsLastCol_one_self (p : ℕ) : fibWordsLastCol p 1 p = {[p]} := by
  ext u
  simp only [fibWordsLastCol, fibWordsOfLen_one, Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by simp [h]⟩⟩

@[simp]
lemma fibWordsLastCol_one_of_ne {p i : ℕ} (hi : i ≠ p) : fibWordsLastCol p 1 i = ∅ := by
  ext u
  simp only [fibWordsLastCol, fibWordsOfLen_one, Finset.mem_filter, Finset.mem_singleton,
    Finset.notMem_empty, iff_false, not_and]
  rintro rfl
  simp [hi.symm]

/-- The sets `fibWordsLastCol p n i` are pairwise disjoint as `i` ranges over `ℕ`. -/
lemma pairwiseDisjoint_fibWordsLastCol (p n : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (fibWordsLastCol p n) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro u hui huj
  rw [mem_fibWordsLastCol] at hui huj
  exact hij (Option.some.inj (hui.2.2.symm.trans huj.2.2))

/-- For `p ≥ 1` and `n ≥ 1`, `fibWordsOfLen p n` partitions as the disjoint union of
`fibWordsLastCol p n i` over `i ∈ Finset.Icc 1 p`. -/
theorem fibWordsOfLen_eq_biUnion_lastCol {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    fibWordsOfLen p n = (Finset.Icc 1 p).biUnion (fibWordsLastCol p n) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_fibWordsLastCol, mem_fibWordsOfLen]
  constructor
  · rintro ⟨hu, hlen⟩
    have hu_ne : u ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
    have hmem : u.getLast hu_ne ∈ u := List.getLast_mem hu_ne
    refine ⟨u.getLast hu_ne, hu.mem_Icc hp hmem, hu, hlen, ?_⟩
    exact List.getLast?_eq_some_getLast hu_ne
  · rintro ⟨i, _, hu, hlen, _⟩
    exact ⟨hu, hlen⟩

lemma card_fibWordsOfLen_eq_sum_lastCol {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    (fibWordsOfLen p n).card = ∑ i ∈ Finset.Icc 1 p, (fibWordsLastCol p n i).card := by
  rw [fibWordsOfLen_eq_biUnion_lastCol hp hn]
  refine Finset.card_biUnion fun i _ j _ hij ↦ ?_
  exact pairwiseDisjoint_fibWordsLastCol p n (Set.mem_univ i) (Set.mem_univ j) hij

/-- Case 1 suffix decomposition (`1 ≤ i ≤ p - 1`, `n ≥ 1`): dropping the last column of a word
in `fibWordsLastCol p (n + 1) i` yields a bijection onto `fibWordsLastCol p n (i + 1)`. -/
def fibWordsLastColCase1Equiv {p n i : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (hip : i ≤ p - 1) :
    fibWordsLastCol p (n + 1) i ≃ fibWordsLastCol p n (i + 1) where
  toFun u := ⟨u.1.dropLast, by
    have hu := mem_fibWordsLastCol.mp u.2
    have hu_ne : u.1 ≠ [] := by intro h; rw [h] at hu; simp at hu
    have hdl_ne : u.1.dropLast ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_dropLast, List.length_nil, hu.2.1] at this
      omega
    have hu_last : u.1.getLast hu_ne = i := by
      have h? := hu.2.2
      rw [List.getLast?_eq_some_getLast hu_ne, Option.some.injEq] at h?
      exact h?
    have hsplit : u.1.dropLast ++ [i] = u.1 := by
      calc u.1.dropLast ++ [i] = u.1.dropLast ++ [u.1.getLast hu_ne] := by rw [hu_last]
        _ = u.1 := List.dropLast_append_getLast hu_ne
    have hchain_app : IsFibWord p (u.1.dropLast ++ [i]) := by
      rw [hsplit]
      exact hu.1
    have hstep := ((IsFibWord.append_singleton_iff hp hdl_ne).mp hchain_app).2
    have hprev_eq : u.1.dropLast.getLast hdl_ne = i + 1 := by
      rcases hstep with ⟨ha1, hbp⟩ | ⟨ha2, hap, hopt⟩
      · omega
      · rcases hopt with heq | heq <;> omega
    refine mem_fibWordsLastCol.mpr ⟨hu.1.dropLast, by simp [hu.2.1], ?_⟩
    rw [List.getLast?_eq_some_getLast hdl_ne, hprev_eq]⟩
  invFun v := ⟨v.1 ++ [i], by
    have hv := mem_fibWordsLastCol.mp v.2
    have hv_ne : v.1 ≠ [] := by intro h; rw [h] at hv; simp at hv
    have hv_last : v.1.getLast hv_ne = i + 1 := by
      have h? := hv.2.2
      rw [List.getLast?_eq_some_getLast hv_ne, Option.some.injEq] at h?
      exact h?
    have hstep : IsFibStep p (v.1.getLast hv_ne) i := by
      rw [hv_last]
      right
      refine ⟨by omega, by omega, Or.inl (by omega)⟩
    refine mem_fibWordsLastCol.mpr ⟨(IsFibWord.append_singleton_iff hp hv_ne).mpr ⟨hv.1, hstep⟩,
      by simp [hv.2.1], by simp⟩⟩
  left_inv u := by
    ext1
    have hu := mem_fibWordsLastCol.mp u.2
    have hu_ne : u.1 ≠ [] := by intro h; rw [h] at hu; simp at hu
    have hu_last : u.1.getLast hu_ne = i := by
      have h? := hu.2.2
      rw [List.getLast?_eq_some_getLast hu_ne, Option.some.injEq] at h?
      exact h?
    calc u.1.dropLast ++ [i] = u.1.dropLast ++ [u.1.getLast hu_ne] := by rw [hu_last]
      _ = u.1 := List.dropLast_append_getLast hu_ne
  right_inv v := by
    ext1
    simp

@[simp]
lemma fibWordsLastColCase1Equiv_apply_val {p n i : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (hip : i ≤ p - 1) (u : fibWordsLastCol p (n + 1) i) :
    ((fibWordsLastColCase1Equiv hp hn hi1 hip u).1 : List ℕ) = u.1.dropLast :=
  rfl

@[simp]
lemma fibWordsLastColCase1Equiv_symm_apply_val {p n i : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (hip : i ≤ p - 1) (v : fibWordsLastCol p n (i + 1)) :
    (((fibWordsLastColCase1Equiv hp hn hi1 hip).symm v).1 : List ℕ) = v.1 ++ [i] :=
  rfl

/-- Case 2 suffix decomposition (`i = p`, `n ≥ 1`): words in `fibWordsLastCol p (n + 1) p` are in
bijection with pairs `⟨j, v⟩` where `j ∈ Finset.Icc 1 p` and `v ∈ fibWordsLastCol p n j`. -/
def fibWordsLastColCase2Equiv {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    fibWordsLastCol p (n + 1) p ≃ (j : Finset.Icc 1 p) × fibWordsLastCol p n j.1 where
  toFun u :=
    let hu := mem_fibWordsLastCol.mp u.2
    have hu_ne : u.1 ≠ [] := by intro h; rw [h] at hu; simp at hu
    have hdl_ne : u.1.dropLast ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_dropLast, List.length_nil, hu.2.1] at this
      omega
    have hdl_word : IsFibWord p u.1.dropLast := hu.1.dropLast
    have hdl_mem : u.1.dropLast.getLast hdl_ne ∈ u.1.dropLast := List.getLast_mem hdl_ne
    have hj_icc : u.1.dropLast.getLast hdl_ne ∈ Finset.Icc 1 p :=
      Finset.mem_Icc.mpr (hdl_word.mem_Icc hp hdl_mem)
    ⟨⟨u.1.dropLast.getLast hdl_ne, hj_icc⟩, ⟨u.1.dropLast, mem_fibWordsLastCol.mpr
      ⟨hdl_word, by simp [hu.2.1], List.getLast?_eq_some_getLast hdl_ne⟩⟩⟩
  invFun jv := ⟨jv.2.1 ++ [p], by
    have hv := mem_fibWordsLastCol.mp jv.2.2
    have hv_ne : jv.2.1 ≠ [] := by intro h; rw [h] at hv; simp at hv
    have hv_last : jv.2.1.getLast hv_ne = jv.1.1 := by
      have h? := hv.2.2
      rw [List.getLast?_eq_some_getLast hv_ne, Option.some.injEq] at h?
      exact h?
    have hj_icc := Finset.mem_Icc.mp jv.1.2
    have hstep : IsFibStep p (jv.2.1.getLast hv_ne) p := by
      rw [hv_last]
      rcases eq_or_lt_of_le hj_icc.1 with h1 | h2
      · exact Or.inl ⟨h1.symm, rfl⟩
      · exact Or.inr ⟨h2, hj_icc.2, Or.inr rfl⟩
    exact mem_fibWordsLastCol.mpr ⟨(IsFibWord.append_singleton_iff hp hv_ne).mpr ⟨hv.1, hstep⟩,
      by simp [hv.2.1], by simp⟩⟩
  left_inv u := by
    ext1
    dsimp
    have hu := mem_fibWordsLastCol.mp u.2
    have hu_ne : u.1 ≠ [] := by intro h; rw [h] at hu; simp at hu
    have hu_last : u.1.getLast hu_ne = p := by
      have h? := hu.2.2
      rw [List.getLast?_eq_some_getLast hu_ne, Option.some.injEq] at h?
      exact h?
    calc u.1.dropLast ++ [p] = u.1.dropLast ++ [u.1.getLast hu_ne] := by rw [hu_last]
      _ = u.1 := List.dropLast_append_getLast hu_ne
  right_inv jv := by
    rcases jv with ⟨⟨j, hj⟩, ⟨v, hv⟩⟩
    have hv' := mem_fibWordsLastCol.mp hv
    have hv_ne : v ≠ [] := by intro h; rw [h] at hv'; simp at hv'
    have hdl_eq : (v ++ [p]).dropLast = v := List.dropLast_concat
    have hv_last : v.getLast hv_ne = j := by
      have h? := hv'.2.2
      rw [List.getLast?_eq_some_getLast hv_ne, Option.some.injEq] at h?
      exact h?
    ext1
    · dsimp
      simp only [hdl_eq, hv_last]
    · simp only [hdl_eq]

@[simp]
lemma fibWordsLastColCase2Equiv_symm_apply_val {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (jv : (j : Finset.Icc 1 p) × fibWordsLastCol p n j.1) :
    (((fibWordsLastColCase2Equiv hp hn).symm jv).1 : List ℕ) = jv.2.1 ++ [p] :=
  rfl

/-- Counterexample showing that literal left-prepending of `p` to a word in
`fibWordsLastCol p n (i + 1)` leaves its last column equal to `i + 1` rather than `i`;
specifically at `p = 3, n = 1, i = 2`, prepending `3` to `[3]` gives
`[3, 3] ∉ fibWordsLastCol 3 2 2`. -/
theorem prepend_col_not_mem_fibWordsLastCol :
    ∀ u ∈ fibWordsLastCol 3 1 3, (3 :: u) ∉ fibWordsLastCol 3 2 2 := by
  intro u hu hmem
  rw [fibWordsLastCol_one_self, Finset.mem_singleton] at hu
  subst hu
  rw [mem_fibWordsLastCol] at hmem
  simp at hmem

lemma card_fibWordsLastCol_case1 {p n i : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (hip : i ≤ p - 1) :
    (fibWordsLastCol p (n + 1) i).card = (fibWordsLastCol p n (i + 1)).card := by
  have heq := Fintype.card_congr (fibWordsLastColCase1Equiv hp hn hi1 hip)
  simpa only [Fintype.card_coe] using heq

lemma card_fibWordsLastCol_case2 {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    (fibWordsLastCol p (n + 1) p).card =
      ∑ j ∈ Finset.Icc 1 p, (fibWordsLastCol p n j).card := by
  have heq := Fintype.card_congr (fibWordsLastColCase2Equiv hp hn)
  rw [Fintype.card_coe] at heq
  rw [heq, Fintype.card_sigma]
  simp only [Fintype.card_coe, Finset.univ_eq_attach]
  exact Finset.sum_attach (Finset.Icc 1 p) fun j ↦ (fibWordsLastCol p n j).card

lemma card_fibWordsLastCol_eq_of_le {p n i : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (hip : i ≤ p) :
    (fibWordsLastCol p (n + (p - i)) i).card = (fibWordsLastCol p n p).card := by
  have hk : ∀ d, i + d ≤ p →
      (fibWordsLastCol p (n + d) (p - d)).card = (fibWordsLastCol p n p).card := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : 1 ≤ p - (d + 1) := by omega
      have h2 : p - (d + 1) ≤ p - 1 := by omega
      have hstep := card_fibWordsLastCol_case1 hp (by omega : 1 ≤ n + d) h1 h2
      have hsub : p - (d + 1) + 1 = p - d := by omega
      rw [hsub] at hstep
      rw [← Nat.add_assoc, hstep]
      exact ih (by omega)
  have hpi : i + (p - i) ≤ p := by omega
  have hres := hk (p - i) hpi
  have hsub : p - (p - i) = i := by omega
  rwa [hsub] at hres

lemma fibWordsLastCol_eq_empty_of_lt {p n i : ℕ} (hp : 1 ≤ p) (h : n + i ≤ p) :
    fibWordsLastCol p n i = ∅ := by
  ext u
  simp only [mem_fibWordsLastCol, Finset.notMem_empty, iff_false, not_and]
  intro hu hlen hlast
  induction n generalizing u i with
  | zero =>
    have : u = [] := List.length_eq_zero_iff.mp hlen
    subst this
    simp at hlast
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [List.length_eq_one_iff] at hlen
      rcases hlen with ⟨a, rfl⟩
      have ha : a = p := (isFibWord_cons_iff.mp hu).1
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      omega
    · have hu_ne : u ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen
      have hdl_ne : u.dropLast ≠ [] := by
        intro h0
        have := congrArg List.length h0
        simp only [List.length_dropLast, List.length_nil, hlen] at this
        omega
      have hu_last : u.getLast hu_ne = i := by
        rw [List.getLast?_eq_some_getLast hu_ne, Option.some.injEq] at hlast
        exact hlast
      have hsplit : u = u.dropLast ++ [i] := by
        rw [← hu_last]
        exact (List.dropLast_append_getLast hu_ne).symm
      have hu_app : IsFibWord p (u.dropLast ++ [i]) := hsplit ▸ hu
      have hstep := ((IsFibWord.append_singleton_iff hp hdl_ne).mp hu_app).2
      have hprev_le : u.dropLast.getLast hdl_ne ≤ i + 1 := by
        rcases hstep with ⟨ha1, hbp⟩ | ⟨ha2, hap, hopt⟩
        · omega
        · rcases hopt with rfl | rfl <;> omega
      have hlen_dl : u.dropLast.length = n := by simp [hlen]
      exact ih (u := u.dropLast) (i := u.dropLast.getLast hdl_ne)
        (by omega) hu.dropLast hlen_dl (List.getLast?_eq_some_getLast hdl_ne)

/-- Exact enumeration of `p`-Fibonacci words of length `n`: `(fibWordsOfLen p n).card = F_{p,n+1}`
for all `p ≥ 1` and `n : ℕ`. -/
theorem card_fibWordsOfLen_eq_genFibNat {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (fibWordsOfLen p n).card = genFibNat p (n + 1) := by
  have h_all : ∀ m : ℕ,
      (fibWordsOfLen p m).card = genFibNat p (m + 1) ∧
      (1 ≤ m → (fibWordsLastCol p m p).card = genFibNat p m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hk_last : (fibWordsLastCol p (k + 1) p).card = genFibNat p (k + 1) := by
          rcases eq_or_ne k 0 with rfl | hk0
          · simp
          · rw [card_fibWordsLastCol_case2 hp (by omega : 1 ≤ k),
              ← card_fibWordsOfLen_eq_sum_lastCol hp (by omega : 1 ≤ k)]
            exact (ih k (by omega)).1
        refine ⟨?_, fun _ ↦ hk_last⟩
        rw [card_fibWordsOfLen_eq_sum_lastCol hp (by omega : 1 ≤ k + 1)]
        have hrefl : (∑ i ∈ Finset.Icc 1 p, (fibWordsLastCol p (k + 1) i).card) =
            ∑ d ∈ Finset.Icc 1 p, (fibWordsLastCol p (k + 1) (p + 1 - d)).card := by
          refine Finset.sum_nbij' (fun i ↦ p + 1 - i) (fun d ↦ p + 1 - d)
            (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
            (fun d hd ↦ by simp only [Finset.mem_Icc] at hd ⊢; omega)
            (fun i hi ↦ by simp only [Finset.mem_Icc] at hi; omega)
            (fun d hd ↦ by simp only [Finset.mem_Icc] at hd; omega)
            (fun i hi ↦ by
              simp only [Finset.mem_Icc] at hi
              have hsub : p + 1 - (p + 1 - i) = i := by omega
              rw [hsub])
        rw [hrefl, genFibNat_of_one_lt p (by omega : 1 < k + 2)]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_icc := Finset.mem_Icc.mp hd
        by_cases hdk : d ≤ k + 1
        · have hle2 : d ≤ k + 2 := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hle2).elim)]
          have hpos : 1 ≤ k + 2 - d := by omega
          have hhi : 1 ≤ p + 1 - d ∧ p + 1 - d ≤ p := ⟨by omega, by omega⟩
          have hadd : k + 2 - d + (p - (p + 1 - d)) = k + 1 := by omega
          have hcol := card_fibWordsLastCol_eq_of_le (p := p) (n := k + 2 - d)
            (i := p + 1 - d) hp hpos hhi.1 hhi.2
          rw [hadd] at hcol
          rw [hcol]
          have hsub_le : k + 2 - d ≤ k + 1 := by omega
          rcases eq_or_lt_of_le hsub_le with heq | hlt
          · rw [heq, hk_last]
          · exact (ih (k + 2 - d) (by omega)).2 hpos
        · have hlt_p : k + 1 + (p + 1 - d) ≤ p := by
            have hd1 : 1 ≤ d := hd_icc.1
            have hdp : d ≤ p := hd_icc.2
            omega
          rw [fibWordsLastCol_eq_empty_of_lt hp hlt_p, Finset.card_empty]
          split_ifs with hle2
          · have hzero : k + 2 - d = 0 := by omega
            rw [hzero, genFibNat_zero]
          · rfl
  exact (h_all n).1

/-- Tree-level encoding equivalence: the number of nodes at level `n` of `Ω_p` equals the number
of `p`-Fibonacci words of length `n + 1`. -/
theorem generatingTreeLevels_length_eq_card_fibWordsOfLen {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (generatingTreeLevels (omegaProdSystem p hp) n).length = (fibWordsOfLen p (n + 1)).card := by
  rw [← generatingTreeSeq_def, generatingTreeSeq_omegaProdSystem hp n,
    card_fibWordsOfLen_eq_genFibNat hp (n + 1)]

/-- Benchmark check for `W_4^{(3)}`: the seven `3`-Fibonacci words of length `4`. -/
theorem fibWordsOfLen_three_four_eq :
    fibWordsOfLen 3 4 =
      {[3, 2, 1, 3], [3, 2, 3, 2], [3, 2, 3, 3],
       [3, 3, 2, 1], [3, 3, 2, 3], [3, 3, 3, 2], [3, 3, 3, 3]} := by
  ext u
  simp only [mem_fibWordsOfLen, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, hlen⟩
    rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · have hrest : rest = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst hrest
      have ha : a = 3 := (isFibWord_cons_iff.mp hu).1
      subst ha
      have hch := (isFibWord_cons_iff.mp hu).2
      have h1 := (List.isChain_cons_cons.mp hch).1
      have h2 := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
      have h3 := (List.isChain_cons_cons.mp
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2).1
      rcases h1 with ⟨h1a, _⟩ | ⟨_, _, rfl | rfl⟩
      · omega
      · rcases h2 with ⟨h2a, _⟩ | ⟨_, _, rfl | rfl⟩
        · omega
        · rcases h3 with ⟨_, rfl⟩ | ⟨_, _, rfl | rfl⟩ <;> simp_all
        · rcases h3 with ⟨h3a, _⟩ | ⟨_, _, rfl | rfl⟩ <;> simp_all
      · rcases h2 with ⟨h2a, _⟩ | ⟨_, _, rfl | rfl⟩
        · omega
        · rcases h3 with ⟨h3a, _⟩ | ⟨_, _, rfl | rfl⟩ <;> simp_all
        · rcases h3 with ⟨h3a, _⟩ | ⟨_, _, rfl | rfl⟩ <;> simp_all
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Benchmark cardinality check `|W_4^{(3)}| = 7`. -/
theorem fibWordsOfLen_three_four_card : (fibWordsOfLen 3 4).card = 7 := by
  rw [fibWordsOfLen_three_four_eq]
  decide

end FibonacciWords

end Papers.arxiv_2411_17812

