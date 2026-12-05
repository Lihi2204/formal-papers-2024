module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Martens, Anton Wijs, "An Evaluation of
   Massively Parallel Algorithms for DFA Minimization", arXiv:2410.22764,
   https://arxiv.org/abs/2410.22764, DOI: https://doi.org/10.4204/EPTCS.409.13. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22764.Defs
public import Papers.arxiv_2410_22764.NaivePR

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Card

/-!
# Sorting-Based Parallel Partition Refinement (`arXiv:2410.22764`, Section 3.3, Algorithm 4)

This module formalizes Algorithm 4 (`\label{alg:sort}`, `sortPR`, `main.tex:518-632`) of Martens
and Wijs, *An Evaluation of Massively Parallel Algorithms for DFA Minimization*
(`arXiv:2410.22764`).

## Main definitions

* `Papers.arxiv_2410_22764.stateSig` and `Papers.arxiv_2410_22764.extSig`: state transition
  signatures (`main.tex:534-535, 589`).
* `Papers.arxiv_2410_22764.compareStates` (`COMPARE`, `main.tex:601-617`) and
  `Papers.arxiv_2410_22764.areNeqStates` (`ARE_NEQ`, `main.tex:619-629`).
* `Papers.arxiv_2410_22764.IsSortedBy`, `Papers.arxiv_2410_22764.adjacentDiff`,
  `Papers.arxiv_2410_22764.inclusiveScan`, and `Papers.arxiv_2410_22764.sortPRStep`:
  one parallel sort-diff-scan-relabel iteration (`main.tex:586-599`).
* `Papers.arxiv_2410_22764.initSortBlock` and `Papers.arxiv_2410_22764.SortPRRun`:
  initialization (`main.tex:582-585`) and multi-step executions of Algorithm 4.

## Main results

* `Papers.arxiv_2410_22764.compareStates_irrefl`, `compareStates_asymm`,
  `compareStates_trans`, `compareStates_trichotomy`: `COMPARE` is a strict weak ordering whose
  incomparability relation is `¬ ARE_NEQ`.
* `Papers.arxiv_2410_22764.exists_sortedPerm`: every finite state space admits a sorting
  permutation with respect to `COMPARE`.
* `Papers.arxiv_2410_22764.sortPRStep_eq_iff`: one iteration of `sortPR` computes exact Moore
  partition refinement (`b' q₁ = b' q₂ ↔ b q₁ = b q₂ ∧ ∀ a, b (δ(q₁, a)) = b (δ(q₂, a))`).
* `Papers.arxiv_2410_22764.sortPRStep_numBlocks_eq`: `new_block[n - 1] + 1` equals the exact
  number of distinct blocks (`main.tex:569-570, 599`).
* `Papers.arxiv_2410_22764.sortPRRun_iff_kStepEquiv`: after `t` iterations of `sortPR`, two
  states share a block iff they are `t`-step equivalent.
* `Papers.arxiv_2410_22764.sortPR_correct_of_numBlocks_eq`: soundness and completeness when the
  block count stops increasing (`new_block[n - 1] + 1 = num_blocks`).
* `Papers.arxiv_2410_22764.sortPR_refines_naivePR`: at every iteration `t`, `sortPR` produces a
  partition at least as fine as `naivePR`.
* `Papers.arxiv_2410_22764.sortPR_quotient_isMinimal`: minimality of the quotient DFA output by
  `sortPR` under `AllReachable`.
-/

public section

namespace Papers.arxiv_2410_22764

open Cslib Cslib.Automata

section CompareAndSignatures

universe u

variable {Q : Type u} {k : ℕ}

/-- Transition signature `signature[q][a] := block[δ(q, a)]` (`main.tex:534-535, 589`). -/
def stateSig (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ) (q : Q) (a : Fin k) : ℕ :=
  b (A.tr q a)

/-- Extended signature `(block[q], signature[q][0], ..., signature[q][k - 1])` compared
lexicographically by `COMPARE` (`main.tex:601-617`). -/
def extSig (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ) (q : Q) : List ℕ :=
  b q :: List.ofFn (stateSig A b q)

/-- Strict lexicographic comparison on equal-length lists of natural numbers implementing the loop
structure of `COMPARE` (`main.tex:601-617`). -/
def compareList : List ℕ → List ℕ → Bool
  | [], _ => false
  | _, [] => false
  | x :: xs, y :: ys =>
      if x > y then false
      else if x < y then true
      else compareList xs ys

/-- `COMPARE(q₁, q₂)` from Algorithm 4 (`main.tex:601-617`). -/
def compareStates (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ) (q₁ q₂ : Q) : Bool :=
  compareList (extSig A b q₁) (extSig A b q₂)

/-- `ARE_NEQ(q₁, q₂)` from Algorithm 4 (`main.tex:619-629`). -/
def areNeqStates (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ) (q₁ q₂ : Q) : Bool :=
  decide (extSig A b q₁ ≠ extSig A b q₂)

/-- Equality of extended signatures is equivalent to equality of current block and all transition
signatures (`main.tex:619-629`). -/
theorem extSig_eq_iff (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ) (q₁ q₂ : Q) :
    extSig A b q₁ = extSig A b q₂ ↔
      b q₁ = b q₂ ∧ ∀ a : Fin k, b (A.tr q₁ a) = b (A.tr q₂ a) := by
  simp only [extSig, List.cons.injEq, List.ofFn_inj, stateSig, funext_iff]

/-- `ARE_NEQ(q₁, q₂) = false` iff `q₁` and `q₂` share their block and every transition signature.
-/
theorem areNeqStates_eq_false_iff (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ) (q₁ q₂ : Q) :
    areNeqStates A b q₁ q₂ = false ↔
      b q₁ = b q₂ ∧ ∀ a : Fin k, b (A.tr q₁ a) = b (A.tr q₂ a) := by
  simp only [areNeqStates, decide_eq_false_iff_not, not_not, extSig_eq_iff]

/-- `ARE_NEQ(q₁, q₂) = true` iff `extSig A b q₁ ≠ extSig A b q₂`. -/
theorem areNeqStates_eq_true_iff (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ) (q₁ q₂ : Q) :
    areNeqStates A b q₁ q₂ = true ↔ extSig A b q₁ ≠ extSig A b q₂ := by
  simp only [areNeqStates, decide_eq_true_eq]

/-- `compareList` is irreflexive. -/
theorem compareList_irrefl (l : List ℕ) : compareList l l = false := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [compareList, gt_iff_lt, lt_irrefl, ↓reduceIte, ih]

/-- `compareList` is asymmetric. -/
theorem compareList_asymm {l₁ l₂ : List ℕ} (h : compareList l₁ l₂ = true) :
    compareList l₂ l₁ = false := by
  induction l₁ generalizing l₂ with
  | nil => simp [compareList] at h
  | cons x xs ih =>
    cases l₂ with
    | nil => simp [compareList] at h
    | cons y ys =>
      simp only [compareList, gt_iff_lt] at h ⊢
      by_cases hxy : y < x
      · simp only [hxy, ↓reduceIte] at h; cases h
      · by_cases hyx : x < y
        · simp only [hyx, ↓reduceIte]
        · have heq : x = y := by omega
          subst heq
          simp only [lt_irrefl, ↓reduceIte] at h ⊢
          exact ih h

/-- `compareList` is transitive. -/
theorem compareList_trans {l₁ l₂ l₃ : List ℕ}
    (h₁₂ : compareList l₁ l₂ = true) (h₂₃ : compareList l₂ l₃ = true) :
    compareList l₁ l₃ = true := by
  induction l₁ generalizing l₂ l₃ with
  | nil => simp [compareList] at h₁₂
  | cons x xs ih =>
    cases l₂ with
    | nil => simp [compareList] at h₁₂
    | cons y ys =>
      cases l₃ with
      | nil => simp [compareList] at h₂₃
      | cons z zs =>
        simp only [compareList, gt_iff_lt] at h₁₂ h₂₃ ⊢
        by_cases hyx : y < x
        · simp only [hyx, ↓reduceIte] at h₁₂; cases h₁₂
        · by_cases hzy : z < y
          · simp only [hzy, ↓reduceIte] at h₂₃; cases h₂₃
          · by_cases hxy : x < y
            · have hxz : x < z := by omega
              have hnot : ¬ z < x := by omega
              simp only [hnot, hxz, ↓reduceIte]
            · have heq : x = y := by omega
              subst heq
              simp only [lt_irrefl, ↓reduceIte] at h₁₂
              by_cases hyz : x < z
              · have hnot : ¬ z < x := by omega
                simp only [hnot, hyz, ↓reduceIte]
              · have heq2 : x = z := by omega
                subst heq2
                simp only [lt_irrefl, ↓reduceIte] at h₂₃ ⊢
                exact ih h₁₂ h₂₃

/-- Trichotomy for `compareList` on equal-length lists. -/
theorem compareList_trichotomy {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length) :
    compareList l₁ l₂ = true ∨ l₁ = l₂ ∨ compareList l₂ l₁ = true := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [compareList, gt_iff_lt]
      by_cases hxy : x < y
      · left
        have hnot : ¬ y < x := by omega
        simp only [hnot, hxy, ↓reduceIte]
      · by_cases hyx : y < x
        · right; right
          have hnot : ¬ x < y := by omega
          simp only [hnot, hyx, ↓reduceIte]
        · have heq : x = y := by omega
          subst heq
          simp only [lt_irrefl, ↓reduceIte]
          rcases ih hlen with h1 | rfl | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h2)

/-- `compareList` matches `List.Lex (· < ·)` on equal-length lists. -/
private theorem compareList_eq_true_iff_lex {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length) :
    compareList l₁ l₂ = true ↔ List.Lex (· < ·) l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp [compareList]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [compareList, gt_iff_lt]
      constructor
      · intro h
        by_cases hyx : y < x
        · simp only [hyx, ↓reduceIte] at h; cases h
        · by_cases hxy : x < y
          · exact List.Lex.rel hxy
          · have heq : x = y := by omega
            subst heq
            simp only [lt_irrefl, ↓reduceIte] at h
            exact List.Lex.cons ((ih hlen).mp h)
      · intro h
        cases h with
        | rel hxy =>
          have hnot : ¬ y < x := by omega
          simp only [hnot, hxy, ↓reduceIte]
        | cons hrest =>
          simp only [lt_irrefl, ↓reduceIte]
          exact (ih hlen).mpr hrest

/-- `COMPARE` is irreflexive (`main.tex:601-617`). -/
theorem compareStates_irrefl (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ) (q : Q) :
    compareStates A b q q = false :=
  compareList_irrefl (extSig A b q)

/-- `COMPARE` is asymmetric (`main.tex:601-617`). -/
theorem compareStates_asymm (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ) {q₁ q₂ : Q}
    (h : compareStates A b q₁ q₂ = true) : compareStates A b q₂ q₁ = false :=
  compareList_asymm h

/-- `COMPARE` is transitive (`main.tex:601-617`). -/
theorem compareStates_trans (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ) {q₁ q₂ q₃ : Q}
    (h₁₂ : compareStates A b q₁ q₂ = true) (h₂₃ : compareStates A b q₂ q₃ = true) :
    compareStates A b q₁ q₃ = true :=
  compareList_trans h₁₂ h₂₃

/-- Trichotomy for `COMPARE`: two states either compare strictly or have identical extended
signatures (`ARE_NEQ = false`). -/
theorem compareStates_trichotomy (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ) (q₁ q₂ : Q) :
    compareStates A b q₁ q₂ = true ∨
      extSig A b q₁ = extSig A b q₂ ∨
      compareStates A b q₂ q₁ = true := by
  apply compareList_trichotomy
  simp only [extSig, List.length_cons, List.length_ofFn]

/-- Negative transitivity (weak order property) of `COMPARE`. -/
theorem compareStates_not_trans (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ) {q₁ q₂ q₃ : Q}
    (h₁₂ : compareStates A b q₂ q₁ = false) (h₂₃ : compareStates A b q₃ q₂ = false) :
    compareStates A b q₃ q₁ = false := by
  rcases compareStates_trichotomy A b q₁ q₂ with hlt₁ | heq₁ | hgt₁
  · rcases compareStates_trichotomy A b q₂ q₃ with hlt₂ | heq₂ | hgt₂
    · exact compareStates_asymm A b (compareStates_trans A b hlt₁ hlt₂)
    · rw [compareStates, ← heq₂]; exact compareStates_asymm A b hlt₁
    · rw [hgt₂] at h₂₃; cases h₂₃
  · rw [compareStates, heq₁]; exact h₂₃
  · rw [hgt₁] at h₁₂; cases h₁₂

end CompareAndSignatures

section SortPRStep

universe u

variable {Q : Type u} {k n : ℕ}

/-- A bijection `state : Fin n ≃ Q` is sorted with respect to `COMPARE` if no later index is
strictly smaller than an earlier index (`main.tex:592`). -/
def IsSortedBy (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ) (state : Fin n ≃ Q) : Prop :=
  ∀ i j : Fin n, i < j → compareStates A b (state j) (state i) = false

/-- Every finite state space admits a sorting permutation with respect to `COMPARE`. -/
theorem exists_sortedPerm [Fintype Q] (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ) :
    ∃ state : Fin (Fintype.card Q) ≃ Q, IsSortedBy A b state := by
  let e : Fin (Fintype.card Q) ≃ Q := (Fintype.equivFin Q).symm
  let key : Fin (Fintype.card Q) → List ℕ := fun i ↦ extSig A b (e i)
  let σ : Equiv.Perm (Fin (Fintype.card Q)) := Tuple.sort key
  refine ⟨σ.trans e, ?_⟩
  intro i j hij
  have hle : key (σ i) ≤ key (σ j) := Tuple.monotone_sort key (le_of_lt hij)
  have hnotlt : ¬ key (σ j) < key (σ i) := not_lt_of_ge hle
  by_contra htrue
  have htrue' : compareStates A b ((σ.trans e) j) ((σ.trans e) i) = true :=
    Bool.eq_true_of_not_eq_false htrue
  apply hnotlt
  change List.Lex (· < ·) (extSig A b ((σ.trans e) j)) (extSig A b ((σ.trans e) i))
  exact (compareList_eq_true_iff_lex
    (by simp only [extSig, List.length_cons, List.length_ofFn])).mp htrue'

/-- Parallel adjacent difference followed by `new_block[0] := 0` (`main.tex:593-594`). -/
def adjacentDiff (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ) (state : Fin n ≃ Q) (i : Fin n) : ℕ :=
  if h : i.val = 0 then 0
  else if areNeqStates A b (state i) (state ⟨i.val - 1, by omega⟩) then 1 else 0

/-- Parallel inclusive prefix sum `inclusive_scan` (`main.tex:562-565, 595`). -/
def inclusiveScan (f : Fin n → ℕ) (i : Fin n) : ℕ :=
  ∑ j : Fin n with j.val ≤ i.val, f j

/-- One full iteration of Algorithm 4 (`sortPR`, `main.tex:588-598`): compute signatures, sort
states via `state`, take adjacent differences and inclusive scan, and update `block`. -/
def sortPRStep (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ) (state : Fin n ≃ Q) (q : Q) : ℕ :=
  inclusiveScan (adjacentDiff A b state) (state.symm q)

private theorem inclusiveScan_zero (f : Fin n → ℕ) (h0 : 0 < n) :
    inclusiveScan f ⟨0, h0⟩ = f ⟨0, h0⟩ := by
  have hset : (Finset.univ.filter fun j : Fin n ↦ j.val ≤ 0) = {⟨0, h0⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  simp only [inclusiveScan, hset, Finset.sum_singleton]

private theorem inclusiveScan_succ (f : Fin n → ℕ) {i : ℕ} (hi : i + 1 < n) :
    inclusiveScan f ⟨i + 1, hi⟩ =
      inclusiveScan f ⟨i, by omega⟩ + f ⟨i + 1, hi⟩ := by
  have hnot : ⟨i + 1, hi⟩ ∉ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hset : (Finset.univ.filter fun j : Fin n ↦ j.val ≤ i + 1) =
      insert ⟨i + 1, hi⟩ (Finset.univ.filter fun j : Fin n ↦ j.val ≤ i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  simp only [inclusiveScan, hset, Finset.sum_insert hnot, Nat.add_comm]

private theorem inclusiveScan_mono (f : Fin n → ℕ) {i j : Fin n} (hij : i ≤ j) :
    inclusiveScan f i ≤ inclusiveScan f j := by
  apply Finset.sum_le_sum_of_subset
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact Nat.le_trans ht hij

private theorem inclusiveScan_eq_iff (f : Fin n → ℕ) {i j : Fin n} (hij : i ≤ j) :
    inclusiveScan f i = inclusiveScan f j ↔
      ∀ t : Fin n, i.val < t.val → t.val ≤ j.val → f t = 0 := by
  have hsub : (Finset.univ.filter fun t : Fin n ↦ t.val ≤ i.val) ⊆
      (Finset.univ.filter fun t : Fin n ↦ t.val ≤ j.val) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact Nat.le_trans ht hij
  have hsum := Finset.sum_sdiff hsub (f := f)
  have hsdiff : ∀ t : Fin n,
      t ∈ (Finset.univ.filter fun t : Fin n ↦ t.val ≤ j.val) \
        (Finset.univ.filter fun t : Fin n ↦ t.val ≤ i.val) ↔
      i.val < t.val ∧ t.val ≤ j.val := by
    intro t
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  constructor
  · intro heq t hlt hle
    have hzero : ∑ u ∈ (Finset.univ.filter fun u : Fin n ↦ u.val ≤ j.val) \
        (Finset.univ.filter fun u : Fin n ↦ u.val ≤ i.val), f u = 0 := by
      simp only [inclusiveScan] at heq
      omega
    exact (Finset.sum_eq_zero_iff.mp hzero) t ((hsdiff t).mpr ⟨hlt, hle⟩)
  · intro hall
    have hzero : ∑ u ∈ (Finset.univ.filter fun u : Fin n ↦ u.val ≤ j.val) \
        (Finset.univ.filter fun u : Fin n ↦ u.val ≤ i.val), f u = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      obtain ⟨hlt, hle⟩ := (hsdiff u).mp hu
      exact hall u hlt hle
    simp only [inclusiveScan]
    omega

/-- In a sorted array `state`, equal signatures at `i ≤ j` force every intermediate position
`t ∈ [i, j]` to have the exact same signature. -/
private theorem extSig_eq_between_of_sorted (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ)
    {state : Fin n ≃ Q} (hsorted : IsSortedBy A b state) {i j t : Fin n}
    (hit : i ≤ t) (htj : t ≤ j) (heq : extSig A b (state i) = extSig A b (state j)) :
    extSig A b (state t) = extSig A b (state i) := by
  have h1 : compareStates A b (state t) (state i) = false := by
    rcases eq_or_lt_of_le hit with rfl | hlt
    · exact compareStates_irrefl A b _
    · exact hsorted i t hlt
  have h2 : compareStates A b (state i) (state t) = false := by
    rcases eq_or_lt_of_le htj with rfl | hlt
    · simp only [compareStates, heq]; exact compareList_irrefl _
    · have h3 := hsorted t j hlt
      simp only [compareStates, ← heq] at h3
      exact h3
  rcases compareStates_trichotomy A b (state t) (state i) with hlt | heqt | hgt
  · rw [hlt] at h1; cases h1
  · exact heqt
  · rw [hgt] at h2; cases h2

/-- Core characterization of `inclusiveScan (adjacentDiff ...)`: two indices receive the same new
block ID iff their states have identical extended signatures. -/
theorem inclusiveScan_adjacentDiff_eq_iff (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ)
    {state : Fin n ≃ Q} (hsorted : IsSortedBy A b state) (i j : Fin n) :
    inclusiveScan (adjacentDiff A b state) i = inclusiveScan (adjacentDiff A b state) j ↔
      extSig A b (state i) = extSig A b (state j) := by
  wlog hij : i ≤ j generalizing i j
  · have hji : j ≤ i := le_of_not_ge hij
    simpa only [eq_comm] using this j i hji
  rw [inclusiveScan_eq_iff (adjacentDiff A b state) hij]
  constructor
  · intro hall
    have hstep : ∀ d, i.val + d ≤ j.val →
        ∀ hlt : i.val + d < n, extSig A b (state i) = extSig A b (state ⟨i.val + d, hlt⟩) := by
      intro d
      induction d with
      | zero =>
        intro _ hlt
        rfl
      | succ d ih =>
        intro hle hlt
        have hprev := ih (by omega) (by omega)
        have hd0 := hall ⟨i.val + d + 1, hlt⟩ (by dsimp; omega) (by dsimp; omega)
        simp only [adjacentDiff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte] at hd0
        have hneq_false : areNeqStates A b (state ⟨i.val + d + 1, hlt⟩)
            (state ⟨i.val + d + 1 - 1, by omega⟩) = false := by
          by_contra hne
          have htr : areNeqStates A b (state ⟨i.val + d + 1, hlt⟩)
              (state ⟨i.val + d + 1 - 1, by omega⟩) = true :=
            Bool.eq_true_of_not_eq_false hne
          simp only [htr, ↓reduceIte] at hd0
          exact one_ne_zero hd0
        have heq_step : extSig A b (state ⟨i.val + d + 1, hlt⟩) =
            extSig A b (state ⟨i.val + d, by omega⟩) := by
          have := (areNeqStates_eq_false_iff A b _ _).mp hneq_false
          exact (extSig_eq_iff A b _ _).mpr this
        exact hprev.trans heq_step.symm
    have hres := hstep (j.val - i.val) (by omega) (by omega)
    have hfin : (⟨i.val + (j.val - i.val), by omega⟩ : Fin n) = j := by
      ext; simp only; omega
    simpa only [hfin] using hres
  · intro heq t hlt hle
    have ht_ne : t.val ≠ 0 := by omega
    have h1 := extSig_eq_between_of_sorted A b hsorted (le_of_lt hlt) hle heq
    have hprev_ge : i ≤ ⟨t.val - 1, by omega⟩ := by
      change i.val ≤ t.val - 1; omega
    have hprev_le : (⟨t.val - 1, by omega⟩ : Fin n) ≤ j := by
      change t.val - 1 ≤ j.val; omega
    have h2 := extSig_eq_between_of_sorted A b hsorted hprev_ge hprev_le heq
    have hsame : extSig A b (state t) = extSig A b (state ⟨t.val - 1, by omega⟩) :=
      h1.trans h2.symm
    have hfalse : areNeqStates A b (state t) (state ⟨t.val - 1, by omega⟩) = false := by
      rw [areNeqStates_eq_false_iff]
      exact (extSig_eq_iff A b _ _).mp hsame
    simp only [adjacentDiff, ht_ne, ↓reduceDIte, hfalse, Bool.false_eq_true, ↓reduceIte]

/-- Exact one-step specification of Algorithm 4 (`sortPR`, `main.tex:546-570, 588-598`):
regardless of the sorted permutation `state`, `sortPRStep` computes exact Moore refinement. -/
theorem sortPRStep_eq_iff (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ)
    {state : Fin n ≃ Q} (hsorted : IsSortedBy A b state) (q₁ q₂ : Q) :
    sortPRStep A b state q₁ = sortPRStep A b state q₂ ↔
      b q₁ = b q₂ ∧ ∀ a : Fin k, b (A.tr q₁ a) = b (A.tr q₂ a) := by
  simp only [sortPRStep]
  rw [inclusiveScan_adjacentDiff_eq_iff A b hsorted, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, extSig_eq_iff]

/-- Every adjacent step of `inclusiveScan (adjacentDiff ...)` increases by `0` or `1`, so its
values cover the exact contiguous range `{0, 1, ..., new_block[n - 1]}`. -/
private theorem adjacentDiff_le_one (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ)
    (state : Fin n ≃ Q) (i : Fin n) :
    adjacentDiff A b state i ≤ 1 := by
  unfold adjacentDiff
  split_ifs <;> omega

private theorem inclusiveScan_surj_le (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ)
    (state : Fin n ≃ Q) {i : ℕ} (hi : i < n) :
    ∀ m ≤ inclusiveScan (adjacentDiff A b state) ⟨i, hi⟩,
      ∃ j : Fin n, j.val ≤ i ∧ inclusiveScan (adjacentDiff A b state) j = m := by
  induction i with
  | zero =>
    intro m hm
    have h0 : inclusiveScan (adjacentDiff A b state) ⟨0, hi⟩ = 0 := by
      rw [inclusiveScan_zero]
      simp [adjacentDiff]
    have hm0 : m = 0 := by omega
    exact ⟨⟨0, hi⟩, Nat.le_refl 0, h0.trans hm0.symm⟩
  | succ i ih =>
    intro m hm
    rw [inclusiveScan_succ _ hi] at hm
    have hd := adjacentDiff_le_one A b state ⟨i + 1, hi⟩
    by_cases hle : m ≤ inclusiveScan (adjacentDiff A b state) ⟨i, by omega⟩
    · obtain ⟨j, hj, hjeq⟩ := ih (by omega) m hle
      exact ⟨j, by omega, hjeq⟩
    · have hmeq : m = inclusiveScan (adjacentDiff A b state) ⟨i + 1, hi⟩ := by
        rw [inclusiveScan_succ _ hi]; omega
      exact ⟨⟨i + 1, hi⟩, Nat.le_refl _, hmeq.symm⟩

/-- Exact block-count identity for Algorithm 4 (`main.tex:569-570, 599`):
`new_block[n - 1] + 1` equals the exact number of distinct blocks `Nat.card (Set.range b')`. -/
theorem sortPRStep_numBlocks_eq (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ)
    {state : Fin n ≃ Q} (hn : 0 < n) :
    Nat.card (Set.range (sortPRStep A b state)) =
      inclusiveScan (adjacentDiff A b state) ⟨n - 1, by omega⟩ + 1 := by
  let last := inclusiveScan (adjacentDiff A b state) ⟨n - 1, by omega⟩
  have hrange : Set.range (sortPRStep A b state) = Set.Iio (last + 1) := by
    ext m
    simp only [Set.mem_range, Set.mem_Iio]
    constructor
    · rintro ⟨q, rfl⟩
      have hle : state.symm q ≤ ⟨n - 1, by omega⟩ := by
        change (state.symm q).val ≤ n - 1
        have := (state.symm q).isLt
        omega
      have hmono := inclusiveScan_mono (adjacentDiff A b state) hle
      change inclusiveScan (adjacentDiff A b state) (state.symm q) < last + 1
      omega
    · intro hm
      obtain ⟨j, _, hj⟩ := inclusiveScan_surj_le A b state (i := n - 1) (by omega) m (by omega)
      refine ⟨state j, ?_⟩
      simp only [sortPRStep, Equiv.symm_apply_apply, hj]
  rw [hrange]
  have heq : (Set.Iio (last + 1) : Set ℕ) ≃ Fin (last + 1) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun i ↦ ⟨i.1, i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_fin]

end SortPRStep

section SortPRRun

universe u

variable {Q : Type u} {k : ℕ}

/-- Initial block array of Algorithm 4: `block[q] := (q ∈ F ? 0 : 1)` (`main.tex:583`). -/
noncomputable def initSortBlock (A : DA.FinAcc Q (Fin k)) (q : Q) : ℕ := by
  classical exact if q ∈ A.accept then 0 else 1

/-- Two states share the same initial `sortPR` block iff they are `0`-step equivalent. -/
theorem initSortBlock_eq_iff (A : DA.FinAcc Q (Fin k)) (q₁ q₂ : Q) :
    initSortBlock A q₁ = initSortBlock A q₂ ↔ KStepEquiv A 0 q₁ q₂ := by
  classical
  rw [kStepEquiv_zero_iff]
  simp only [initSortBlock]
  by_cases h1 : q₁ ∈ A.accept <;> by_cases h2 : q₂ ∈ A.accept <;> simp [h1, h2]

/-- Multi-step execution relation for Algorithm 4 (`sortPR`), choosing any valid sorted permutation
at each iteration. -/
inductive SortPRRun [Fintype Q] (A : DA.FinAcc Q (Fin k)) : ℕ → (Q → ℕ) → (Q → ℕ) → Prop where
  /-- Zero iterations. -/
  | refl (b : Q → ℕ) : SortPRRun A 0 b b
  /-- One additional sort-diff-scan-relabel iteration. -/
  | step {t : ℕ} {b₀ b₁ : Q → ℕ} {state : Fin (Fintype.card Q) ≃ Q} :
      SortPRRun A t b₀ b₁ →
      IsSortedBy A b₁ state →
      SortPRRun A (t + 1) b₀ (sortPRStep A b₁ state)

/-- Existence of a `t`-step execution of Algorithm 4 for every `t : ℕ`. -/
theorem exists_sortPRRun [Fintype Q] (A : DA.FinAcc Q (Fin k)) (b₀ : Q → ℕ) (t : ℕ) :
    ∃ b, SortPRRun A t b₀ b := by
  induction t with
  | zero => exact ⟨b₀, .refl b₀⟩
  | succ t ih =>
    obtain ⟨b₁, hrun⟩ := ih
    obtain ⟨state, hsorted⟩ := exists_sortedPerm A b₁
    exact ⟨sortPRStep A b₁ state, .step hrun hsorted⟩

private theorem sortPRRun_iff_kStepEquiv_of_init [Fintype Q] {A : DA.FinAcc Q (Fin k)}
    {t : ℕ} {b₀ b : Q → ℕ}
    (hrun : SortPRRun A t b₀ b) (hinit : ∀ x y, b₀ x = b₀ y ↔ KStepEquiv A 0 x y) :
    ∀ x y, b x = b y ↔ KStepEquiv A t x y := by
  induction hrun with
  | refl _ => exact hinit
  | step _ hsorted ih =>
    intro x y
    rw [sortPRStep_eq_iff A _ hsorted, kStepEquiv_succ_iff]
    constructor
    · rintro ⟨hxy, htr⟩
      exact ⟨(ih hinit x y).mp hxy, fun a ↦ (ih hinit _ _).mp (htr a)⟩
    · rintro ⟨hxy, htr⟩
      exact ⟨(ih hinit x y).mpr hxy, fun a ↦ (ih hinit _ _).mpr (htr a)⟩

/-- Exact `t`-step characterization of Algorithm 4 (`sortPR`): after `t` iterations from
`initSortBlock`, two states have the same block ID iff they are `t`-step equivalent. -/
theorem sortPRRun_iff_kStepEquiv [Fintype Q] {A : DA.FinAcc Q (Fin k)} {t : ℕ} {b : Q → ℕ}
    (hrun : SortPRRun A t (initSortBlock A) b) (q₁ q₂ : Q) :
    b q₁ = b q₂ ↔ KStepEquiv A t q₁ q₂ :=
  sortPRRun_iff_kStepEquiv_of_init hrun (initSortBlock_eq_iff A) q₁ q₂

/-- If `sortPRStep` does not increase the number of distinct blocks
(`new_block[n - 1] + 1 = num_blocks`, `main.tex:599`), then the partition has already stabilized.
-/
theorem sortPRStep_stable_of_numBlocks_eq [Fintype Q] (A : DA.FinAcc Q (Fin k)) (b : Q → ℕ)
    {state : Fin (Fintype.card Q) ≃ Q} (hsorted : IsSortedBy A b state)
    (hcard : Nat.card (Set.range (sortPRStep A b state)) = Nat.card (Set.range b)) :
    ∀ q₁ q₂, b q₁ = b q₂ → ∀ a : Fin k, b (A.tr q₁ a) = b (A.tr q₂ a) := by
  classical
  have href : ∀ q₁ q₂, sortPRStep A b state q₁ = sortPRStep A b state q₂ → b q₁ = b q₂ :=
    fun q₁ q₂ h ↦ ((sortPRStep_eq_iff A b hsorted q₁ q₂).mp h).1
  -- Natural projection from range(b') onto range(b) induced by refinement.
  let proj : Set.range (sortPRStep A b state) → Set.range b :=
    fun y ↦ ⟨b (Classical.choose y.2), ⟨Classical.choose y.2, rfl⟩⟩
  have hproj_eq : ∀ q : Q,
      proj ⟨sortPRStep A b state q, ⟨q, rfl⟩⟩ = ⟨b q, ⟨q, rfl⟩⟩ := by
    intro q
    ext
    have hmem : sortPRStep A b state q ∈ Set.range (sortPRStep A b state) := ⟨q, rfl⟩
    exact href _ _ (Classical.choose_spec hmem)
  have hsurj : Function.Surjective proj := by
    rintro ⟨m, q, rfl⟩
    exact ⟨⟨sortPRStep A b state q, ⟨q, rfl⟩⟩, hproj_eq q⟩
  have : Finite (Set.range (sortPRStep A b state)) := Set.finite_range _ |>.to_subtype
  have : Finite (Set.range b) := Set.finite_range _ |>.to_subtype
  have : Fintype (Set.range (sortPRStep A b state)) := Fintype.ofFinite _
  have : Fintype (Set.range b) := Fintype.ofFinite _
  have hcard' : Fintype.card (Set.range (sortPRStep A b state)) = Fintype.card (Set.range b) := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  have hinj : Function.Injective proj :=
    (Fintype.bijective_iff_surjective_and_card proj).mpr ⟨hsurj, hcard'⟩ |>.1
  intro q₁ q₂ hq a
  have hp : proj ⟨sortPRStep A b state q₁, ⟨q₁, rfl⟩⟩ =
      proj ⟨sortPRStep A b state q₂, ⟨q₂, rfl⟩⟩ := by
    rw [hproj_eq q₁, hproj_eq q₂]
    ext; exact hq
  have hstep : sortPRStep A b state q₁ = sortPRStep A b state q₂ :=
    congrArg Subtype.val (hinj hp)
  exact ((sortPRStep_eq_iff A b hsorted q₁ q₂).mp hstep).2 a

/-- Soundness and completeness of Algorithm 4 (`sortPR`, `main.tex:544-546, 599`): when the number
of blocks does not increase in iteration `t + 1`, the resulting block array computes exact state
equivalence. -/
theorem sortPR_correct_of_numBlocks_eq [Fintype Q] {A : DA.FinAcc Q (Fin k)} {t : ℕ} {b : Q → ℕ}
    (hrun : SortPRRun A t (initSortBlock A) b)
    {state : Fin (Fintype.card Q) ≃ Q} (hsorted : IsSortedBy A b state)
    (hcard : Nat.card (Set.range (sortPRStep A b state)) = Nat.card (Set.range b))
    (q₁ q₂ : Q) :
    b q₁ = b q₂ ↔ StateEquiv A q₁ q₂ := by
  have hst := sortPRStep_stable_of_numBlocks_eq A b hsorted hcard
  have hstable : ∀ x y, KStepEquiv A t x y → KStepEquiv A (t + 1) x y := by
    intro x y hxy
    rw [kStepEquiv_succ_iff]
    refine ⟨hxy, fun a ↦ ?_⟩
    exact (sortPRRun_iff_kStepEquiv hrun _ _).mp
      (hst x y ((sortPRRun_iff_kStepEquiv hrun x y).mpr hxy) a)
  rw [sortPRRun_iff_kStepEquiv hrun q₁ q₂]
  exact kStepEquiv_eq_stateEquiv_of_stable A t hstable q₁ q₂

/-- Worst-case linear bound for Algorithm 4: after `n - 2` iterations on any `n`-state DFA,
`sortPR` has already computed exact state equivalence. -/
theorem sortPRRun_card_sub_two_iff_stateEquiv [Fintype Q] {A : DA.FinAcc Q (Fin k)} {b : Q → ℕ}
    (hrun : SortPRRun A (Fintype.card Q - 2) (initSortBlock A) b) (q₁ q₂ : Q) :
    b q₁ = b q₂ ↔ StateEquiv A q₁ q₂ := by
  rw [sortPRRun_iff_kStepEquiv hrun q₁ q₂]
  exact kStepEquiv_card_sub_two_iff_stateEquiv A q₁ q₂

/-- Refinement comparison between `sortPR` and `naivePR` (`main.tex:523-524, 1159-1161`): at every
iteration `t`, `sortPR` produces a partition at least as fine as any execution of `naivePR`. -/
theorem sortPR_refines_naivePR [Fintype Q] {A : DA.FinAcc Q (Fin k)} {qf qn : Q} {t : ℕ}
    {bSort : Q → ℕ} {bNaive : Q → Q}
    (hsort : SortPRRun A t (initSortBlock A) bSort)
    (hnaive : NaivePRRun A t (initLeaderBlock A qf qn) bNaive)
    {q₁ q₂ : Q} (heq : bSort q₁ = bSort q₂) :
    bNaive q₁ = bNaive q₂ :=
  naivePRRun_coarser_kStepEquiv hnaive q₁ q₂ ((sortPRRun_iff_kStepEquiv hsort q₁ q₂).mp heq)

end SortPRRun

section SortPRMinimality

variable {Q : Type} {k : ℕ}

/-- Minimality of the quotient DFA output by Algorithm 4 (`sortPR`, `main.tex:575`) upon
termination, under `AllReachable A`. -/
theorem sortPR_quotient_isMinimal [Fintype Q] (A : DA.FinAcc Q (Fin k))
    (hreach : AllReachable A) {t : ℕ} {b : Q → ℕ}
    (hrun : SortPRRun A t (initSortBlock A) b)
    {state : Fin (Fintype.card Q) ≃ Q} (hsorted : IsSortedBy A b state)
    (hcard : Nat.card (Set.range (sortPRStep A b state)) = Nat.card (Set.range b)) :
    (quotientBy A (fun q₁ q₂ ↦ b q₁ = b q₂)
      (isCongruence_of_block_iff_stateEquiv A b
        (sortPR_correct_of_numBlocks_eq hrun hsorted hcard))).IsMinimalAutomaton
      (Acceptor.language A) :=
  block_quotient_isMinimal A hreach b (sortPR_correct_of_numBlocks_eq hrun hsorted hcard)

end SortPRMinimality

end Papers.arxiv_2410_22764
