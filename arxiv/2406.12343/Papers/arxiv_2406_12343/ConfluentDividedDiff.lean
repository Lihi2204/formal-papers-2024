module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Rakshit, Shashank K. Shukla, Akshay
   S. Rane, "A note on improvement by iteration for the approximate solutions of second kind
   Fredholm integral equations with Green's kernels", arXiv:2406.12343v1,
   https://arxiv.org/abs/2406.12343, DOI: https://doi.org/10.1007/s41478-025-00882-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.DividedDifference
public import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic

import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
import PaperLib.Analysis.Calculus.HermiteGenocchi.Regularity
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Confluent Divided Differences on Real Intervals

This module develops canonical confluent (Hermite) divided differences `confluentDivDiff`
for finite lists of real nodes relative to a domain `I : Set ℝ`, defined by sorting the node list in
nondecreasing order and evaluating `sortedDivDiff`. Because repeated-node derivatives are
taken only up to the multiplicity of each individual coalescent cluster rather than the total number
of nodes, `confluentDivDiff (Set.Icc a b) f ((List.ofFn τ) ++ [s])` requires at most first-order
differentiability of `f` when `τ` is injective, and
`confluentDivDiff (Set.Icc a b) f ((List.ofFn τ) ++ [s, s])` requires at most second-order
differentiability, even when `τ` has arbitrarily many collocation nodes.

## Main declarations

* `sortedDivDiff`, `confluentDivDiff`, `confluentDivDiff_perm`,
  `confluentDivDiff_pair`, `confluentDivDiff_triple_self`: sorted-list and
  permutation-invariant confluent divided differences, together with explicit two-node and
  coalescent three-node formulas and linearity (`confluentDivDiff_smul`, `confluentDivDiff_add`,
  `confluentDivDiff_sub`).
* `sub_mul_confluentDivDiff_cons_cons`, `confluentDivDiff_ofFn_append`,
  `confluentDivDiff_ofFn_eq_dividedDiff`,
  `confluentDivDiff_ofFn_append_singleton`,
  `confluentDivDiff_ofFn_append_pair_self`,
  `confluentDivDiff_ofFn_append_tail_init`: universal two-node step recurrence across
  arbitrary node multisets, exact partial-fraction decompositions over an injective prefix `τ`, and
  agreement with `Lagrange.dividedDiff` on pairwise distinct tuples.
* `exists_contDiff_extension_Icc`,
  `confluentDivDiff_ofFn_eq_hermiteGenocchi_of_contDiff_eqOn`,
  `continuousOn_confluentDivDiff_pair`, `abs_confluentDivDiff_pair_le`,
  `continuousOn_confluentDivDiff_triple`, `abs_confluentDivDiff_triple_self_le`:
  finite-order $C^n(\mathbb{R})$ Taylor jet extension from `[a, b]`, identification of
  `confluentDivDiff` with `Lagrange.hermiteGenocchi`, and continuity and derivative-supremum bounds
  for two-node and three-node confluent kernels.
* `hasDerivWithinAt_confluentDivDiff_pair`,
  `hasDerivWithinAt_confluentDivDiff_ofFn_append_singleton`,
  `eval_sub_interpolate_eq_prod_mul_confluentDivDiff`,
  `exists_iteratedDerivWithin_eq_factorial_mul_confluentDivDiff`,
  `abs_confluentDivDiff_le_of_contDiffOn`: differentiation with respect to a moving node,
  exact Newton interpolation remainder identity, Cauchy--Rolle mean-value theorem, and factorial
  derivative bounds on `[a, b]`.

## Source correspondence

* `GR-AR-SS_F.tex` (`arXiv:2406.12343v1`):
  - Subsection 2.1 (`\label{Eq: 4}`, lines 261--278): divided-difference
    recurrence, `eval_sub_interpolate_eq_prod_mul_confluentDivDiff`, and interpolation
    remainder bounds.
  - Subsection 2.2 (`\label{le1}`, `\label{Eq: 6}`--`\label{Eq: 17}`,
    lines 288--545): coalescent two-node and three-node divided differences `[τ_j^k, s] g` and
    `[τ_j^k, s, s] g`, partial-fraction and tail-init step recurrences across `[τ_j^0, …, τ_j^{2r}]`
    with trailing `[s]` or `[s, s]`, and triangle-inequality bounds.
  - Section 3 (`\label{p1}`, lines 572--758):
    node differentiation `d/dt [τ_j^0, …, τ_j^{2r}, t] g = [τ_j^0, …, τ_j^{2r}, t, t] g` for $C^2$
    functions and factorial derivative bounds for $C^{2r+1}$ and $C^{2r+2}$ functions on `[a, b]`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Polynomial Set
open scoped ContDiff Topology

namespace Papers.arxiv_2406_12343

open Lagrange

private lemma perm_swap (x y : ℝ) (l : List ℝ) : (x :: y :: l).Perm (y :: x :: l) :=
  List.Perm.swap y x l

private lemma sublist_pairwise {l₁ l₂ : List ℝ} (h : l₁.Sublist l₂)
    (hp : l₂.Pairwise (· ≤ ·)) : l₁.Pairwise (· ≤ ·) := by
  induction h with
  | slnil => exact List.Pairwise.nil
  | cons a _ ih => exact ih (List.pairwise_cons.mp hp).2
  | cons_cons a hsub ih =>
    exact List.pairwise_cons.mpr
      ⟨fun b hb ↦ (List.pairwise_cons.mp hp).1 b (hsub.subset hb),
        ih (List.pairwise_cons.mp hp).2⟩

private lemma sublist_count_le {l₁ l₂ : List ℝ} (h : l₁.Sublist l₂) (y : ℝ) :
    l₁.count y ≤ l₂.count y := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => exact ih.trans (by simp [List.count_cons])
  | cons_cons a _ ih =>
    simp only [List.count_cons]
    omega

private lemma head_le_and_le_getLast_of_sortedLE {ys : List ℝ} (hne : ys ≠ [])
    (hys : ys.SortedLE) {z : ℝ} (hz : z ∈ ys) :
    ys.head hne ≤ z ∧ z ≤ ys.getLast hne := by
  have hp := hys.pairwise
  refine ⟨?_, ?_⟩
  · rcases ys with _ | ⟨y₀, tl⟩
    · exact (hne rfl).elim
    · rcases List.mem_cons.mp hz with rfl | hztl
      · exact le_rfl
      · exact (List.pairwise_cons.mp hp).1 z hztl
  · have hsplit := ys.dropLast_append_getLast hne
    have hz' : z ∈ ys.dropLast ++ [ys.getLast hne] := by rwa [hsplit]
    rw [← hsplit, List.pairwise_append] at hp
    rcases List.mem_append.mp hz' with hdl | hgl
    · exact hp.2.2 z hdl _ (List.mem_singleton.mpr rfl)
    · exact (List.mem_singleton.mp hgl).le

section Basic

/-- Divided difference of `f : ℝ → ℝ` on a list of nodes assumed sorted in nondecreasing order,
using `iteratedDerivWithin` on `I` when the first and last nodes coincide. -/
noncomputable def sortedDivDiff (I : Set ℝ) (f : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | [x₀] => f x₀
  | y₀ :: y₁ :: rest =>
    let yLast := (y₁ :: rest).getLast (List.cons_ne_nil y₁ rest)
    if yLast = y₀ then
      iteratedDerivWithin (rest.length + 1) f I y₀ / ((rest.length + 1).factorial : ℝ)
    else
      (sortedDivDiff I f (y₁ :: rest) - sortedDivDiff I f (y₀ :: y₁ :: rest).dropLast) /
        (yLast - y₀)
termination_by ys => ys.length

@[simp, grind =]
theorem sortedDivDiff_nil (I : Set ℝ) (f : ℝ → ℝ) : sortedDivDiff I f [] = 0 := by
  simp [sortedDivDiff]

@[simp, grind =]
theorem sortedDivDiff_singleton (I : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) :
    sortedDivDiff I f [x₀] = f x₀ := by
  simp [sortedDivDiff]

/-- Explicit unfolding of `sortedDivDiff` on a list of length at least `2`. -/
theorem sortedDivDiff_cons_cons (I : Set ℝ) (f : ℝ → ℝ) (y₀ y₁ : ℝ) (rest : List ℝ) :
    sortedDivDiff I f (y₀ :: y₁ :: rest) =
      let yLast := (y₁ :: rest).getLast (List.cons_ne_nil y₁ rest)
      if yLast = y₀ then
        iteratedDerivWithin (rest.length + 1) f I y₀ / ((rest.length + 1).factorial : ℝ)
      else
        (sortedDivDiff I f (y₁ :: rest) - sortedDivDiff I f (y₀ :: y₁ :: rest).dropLast) /
          (yLast - y₀) := by
  rw [sortedDivDiff]

/-- Unfolding of `sortedDivDiff` in terms of `head`, `getLast`, `tail`, and `dropLast`
whenever `2 ≤ ys.length`. -/
theorem sortedDivDiff_of_two_le_length (I : Set ℝ) (f : ℝ → ℝ) {ys : List ℝ}
    (h : 2 ≤ ys.length) :
    sortedDivDiff I f ys =
      if ys.getLast (List.ne_nil_of_length_pos (by omega)) =
          ys.head (List.ne_nil_of_length_pos (by omega)) then
        iteratedDerivWithin (ys.length - 1) f I
          (ys.head (List.ne_nil_of_length_pos (by omega))) /
          ((ys.length - 1).factorial : ℝ)
      else
        (sortedDivDiff I f ys.tail - sortedDivDiff I f ys.dropLast) /
          (ys.getLast (List.ne_nil_of_length_pos (by omega)) -
            ys.head (List.ne_nil_of_length_pos (by omega))) := by
  rcases ys with _ | ⟨y₀, _ | ⟨y₁, rest⟩⟩
  · simp at h
  · simp at h
  · simp [sortedDivDiff_cons_cons]

/-- Canonical permutation-invariant confluent (Hermite) divided difference of `f : ℝ → ℝ` on `I`
at the node list `xs`, defined by sorting `xs` in nondecreasing order and applying
`sortedDivDiff`. -/
noncomputable def confluentDivDiff (I : Set ℝ) (f : ℝ → ℝ) (xs : List ℝ) : ℝ :=
  sortedDivDiff I f (xs.mergeSort (· ≤ ·))

/-- Unapplied definitional unfolding of `confluentDivDiff`. -/
theorem confluentDivDiff_def :
    confluentDivDiff = fun I f xs ↦ sortedDivDiff I f (xs.mergeSort (· ≤ ·)) := rfl

@[grind =]
theorem confluentDivDiff_apply (I : Set ℝ) (f : ℝ → ℝ) (xs : List ℝ) :
    confluentDivDiff I f xs = sortedDivDiff I f (xs.mergeSort (· ≤ ·)) := rfl

private lemma mergeSort_eq_of_perm {xs xs' : List ℝ} (h : xs.Perm xs') :
    xs.mergeSort (· ≤ ·) = xs'.mergeSort (· ≤ ·) :=
  ((List.mergeSort_perm xs _).trans (h.trans (List.mergeSort_perm xs' _).symm)).eq_of_sortedLE
    List.sortedLE_mergeSort List.sortedLE_mergeSort

private lemma mergeSort_eq_self_of_sortedLE {ys : List ℝ} (hys : ys.SortedLE) :
    ys.mergeSort (· ≤ ·) = ys :=
  (List.mergeSort_perm ys _).eq_of_sortedLE List.sortedLE_mergeSort hys

@[simp, grind =]
theorem confluentDivDiff_nil (I : Set ℝ) (f : ℝ → ℝ) : confluentDivDiff I f [] = 0 := by
  simp [confluentDivDiff_apply]

@[simp, grind =]
theorem confluentDivDiff_singleton (I : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) :
    confluentDivDiff I f [x₀] = f x₀ := by
  simp [confluentDivDiff_apply]

/-- On a list already sorted in nondecreasing order, `confluentDivDiff` coincides with
`sortedDivDiff`. -/
theorem confluentDivDiff_eq_sortedDivDiff_of_pairwise {I : Set ℝ} {f : ℝ → ℝ} {ys : List ℝ}
    (hys : ys.Pairwise (· ≤ ·)) :
    confluentDivDiff I f ys = sortedDivDiff I f ys := by
  rw [confluentDivDiff_apply, mergeSort_eq_self_of_sortedLE hys.sortedLE]

/-- Permutation invariance of `confluentDivDiff`. -/
theorem confluentDivDiff_perm {I : Set ℝ} {f : ℝ → ℝ} {xs xs' : List ℝ} (h : xs.Perm xs') :
    confluentDivDiff I f xs = confluentDivDiff I f xs' := by
  rw [confluentDivDiff_apply, confluentDivDiff_apply, mergeSort_eq_of_perm h]

/-- Symmetry of two-node `confluentDivDiff`. -/
theorem confluentDivDiff_comm (I : Set ℝ) (f : ℝ → ℝ) (u s : ℝ) :
    confluentDivDiff I f [u, s] = confluentDivDiff I f [s, u] :=
  confluentDivDiff_perm (perm_swap u s [])

/-- Explicit two-node formula for `confluentDivDiff`: the difference quotient for distinct
nodes and `derivWithin f I u` on the diagonal `u = s`. -/
theorem confluentDivDiff_pair (I : Set ℝ) (f : ℝ → ℝ) (u s : ℝ) :
    confluentDivDiff I f [u, s] =
      if u = s then derivWithin f I u else (f s - f u) / (s - u) := by
  rcases lt_trichotomy u s with hus | rfl | hsu
  · have hsort : ([u, s] : List ℝ).Pairwise (· ≤ ·) := by simp [hus.le]
    rw [confluentDivDiff_eq_sortedDivDiff_of_pairwise hsort, ite_eq_right hus.ne,
      sortedDivDiff_cons_cons]
    dsimp only
    simp [hus.ne']
  · have hsort : ([u, u] : List ℝ).Pairwise (· ≤ ·) := by simp
    rw [confluentDivDiff_eq_sortedDivDiff_of_pairwise hsort, ite_eq_left rfl,
      sortedDivDiff_cons_cons]
    dsimp only
    simp [iteratedDerivWithin_one]
  · have hsort : ([s, u] : List ℝ).Pairwise (· ≤ ·) := by simp [hsu.le]
    rw [confluentDivDiff_comm, confluentDivDiff_eq_sortedDivDiff_of_pairwise hsort,
      ite_eq_right hsu.ne', sortedDivDiff_cons_cons]
    dsimp only
    rw [List.getLast_singleton, ite_eq_right hsu.ne',
      List.dropLast_cons_of_ne_nil (List.cons_ne_nil u []), List.dropLast_singleton,
      sortedDivDiff_singleton, sortedDivDiff_singleton]
    have h1 : u - s ≠ 0 := sub_ne_zero.mpr hsu.ne'
    have h2 : s - u ≠ 0 := sub_ne_zero.mpr hsu.ne
    field_simp [h1, h2]
    ring

@[simp, grind =]
theorem confluentDivDiff_pair_self (I : Set ℝ) (f : ℝ → ℝ) (s : ℝ) :
    confluentDivDiff I f [s, s] = derivWithin f I s := by
  rw [confluentDivDiff_pair, ite_eq_left rfl]

/-- Off-diagonal evaluation of two-node `confluentDivDiff`. -/
theorem confluentDivDiff_pair_of_ne (I : Set ℝ) (f : ℝ → ℝ) {u s : ℝ} (h : u ≠ s) :
    confluentDivDiff I f [u, s] = (f s - f u) / (s - u) := by
  rw [confluentDivDiff_pair, ite_eq_right h]

/-- Explicit three-node formula for `confluentDivDiff` at `[u, s, s]`: one half of the
second derivative on `u = s`, and `(derivWithin f I s - (f s - f u) / (s - u)) / (s - u)` for
`u ≠ s`. -/
theorem confluentDivDiff_triple_self (I : Set ℝ) (f : ℝ → ℝ) (u s : ℝ) :
    confluentDivDiff I f [u, s, s] =
      if u = s then iteratedDerivWithin 2 f I s / 2
      else (derivWithin f I s - (f s - f u) / (s - u)) / (s - u) := by
  rcases lt_trichotomy u s with hus | rfl | hsu
  · have hsort : ([u, s, s] : List ℝ).Pairwise (· ≤ ·) := by simp [hus.le]
    have hss : ([s, s] : List ℝ).Pairwise (· ≤ ·) := by simp
    have hus_pair : ([u, s] : List ℝ).Pairwise (· ≤ ·) := by simp [hus.le]
    rw [confluentDivDiff_eq_sortedDivDiff_of_pairwise hsort, ite_eq_right hus.ne,
      sortedDivDiff_cons_cons]
    dsimp only
    rw [List.getLast_cons_cons, List.getLast_singleton, ite_eq_right hus.ne']
    have hdl : ([u, s, s] : List ℝ).dropLast = [u, s] := rfl
    rw [hdl, ← confluentDivDiff_eq_sortedDivDiff_of_pairwise hss,
      ← confluentDivDiff_eq_sortedDivDiff_of_pairwise hus_pair,
      confluentDivDiff_pair_self, confluentDivDiff_pair_of_ne I f hus.ne]
  · have hsort : ([u, u, u] : List ℝ).Pairwise (· ≤ ·) := by simp
    rw [confluentDivDiff_eq_sortedDivDiff_of_pairwise hsort, ite_eq_left rfl,
      sortedDivDiff_cons_cons]
    dsimp only
    simp [Nat.factorial]
  · have hperm : ([u, s, s] : List ℝ).Perm [s, s, u] :=
      (perm_swap u s [s]).trans ((perm_swap u s []).cons s)
    have hsort : ([s, s, u] : List ℝ).Pairwise (· ≤ ·) := by simp [hsu.le]
    have hsu_pair : ([s, u] : List ℝ).Pairwise (· ≤ ·) := by simp [hsu.le]
    have hss : ([s, s] : List ℝ).Pairwise (· ≤ ·) := by simp
    rw [confluentDivDiff_perm hperm, confluentDivDiff_eq_sortedDivDiff_of_pairwise hsort,
      ite_eq_right hsu.ne', sortedDivDiff_cons_cons]
    dsimp only
    rw [List.getLast_cons_cons, List.getLast_singleton, ite_eq_right hsu.ne']
    have hdl : ([s, s, u] : List ℝ).dropLast = [s, s] := rfl
    rw [hdl, ← confluentDivDiff_eq_sortedDivDiff_of_pairwise hsu_pair,
      ← confluentDivDiff_eq_sortedDivDiff_of_pairwise hss,
      confluentDivDiff_pair_of_ne I f hsu.ne, confluentDivDiff_pair_self]
    have h1 : u - s ≠ 0 := sub_ne_zero.mpr hsu.ne'
    have h2 : s - u ≠ 0 := sub_ne_zero.mpr hsu.ne
    field_simp [h1, h2]
    ring

@[simp, grind =]
theorem confluentDivDiff_triple_eq (I : Set ℝ) (f : ℝ → ℝ) (s : ℝ) :
    confluentDivDiff I f [s, s, s] = iteratedDerivWithin 2 f I s / 2 := by
  rw [confluentDivDiff_triple_self, ite_eq_left rfl]

/-- Off-diagonal evaluation of `confluentDivDiff I f [u, s, s]` when `u ≠ s`. -/
theorem confluentDivDiff_triple_self_of_ne (I : Set ℝ) (f : ℝ → ℝ) {u s : ℝ} (h : u ≠ s) :
    confluentDivDiff I f [u, s, s] =
      (derivWithin f I s - (f s - f u) / (s - u)) / (s - u) := by
  rw [confluentDivDiff_triple_self, ite_eq_right h]

/-- Evaluation of `confluentDivDiff` on a single node repeated `m + 1` times. -/
theorem confluentDivDiff_replicate (I : Set ℝ) (f : ℝ → ℝ) (m : ℕ) (x₀ : ℝ) :
    confluentDivDiff I f (List.replicate (m + 1) x₀) =
      iteratedDerivWithin m f I x₀ / (m.factorial : ℝ) := by
  have hsort : (List.replicate (m + 1) x₀).Pairwise (· ≤ ·) :=
    List.pairwise_replicate.mpr (Or.inr le_rfl)
  rw [confluentDivDiff_eq_sortedDivDiff_of_pairwise hsort]
  rcases m with _ | m
  · simp
  · rw [List.replicate_succ, List.replicate_succ, sortedDivDiff_cons_cons]
    dsimp only
    have hlast : (x₀ :: List.replicate m x₀).getLast (List.cons_ne_nil _ _) = x₀ := by
      have hmem := List.getLast_mem (List.cons_ne_nil x₀ (List.replicate m x₀))
      rcases List.mem_cons.mp hmem with h | h
      · exact h
      · exact List.eq_of_mem_replicate h
    simp [hlast]

/-- Scalar multiplication linearity of `confluentDivDiff`. -/
theorem confluentDivDiff_smul (I : Set ℝ) (c : ℝ) (f : ℝ → ℝ) (xs : List ℝ) :
    confluentDivDiff I (c • f) xs = c • confluentDivDiff I f xs := by
  suffices ∀ ys : List ℝ, sortedDivDiff I (c • f) ys = c • sortedDivDiff I f ys from
    this (xs.mergeSort (· ≤ ·))
  intro ys
  induction hlen : ys.length using Nat.strong_induction_on generalizing ys with
  | ind n ih =>
    rcases ys with _ | ⟨y₀, _ | ⟨y₁, rest⟩⟩
    · simp
    · simp
    · rw [sortedDivDiff_cons_cons, sortedDivDiff_cons_cons]
      dsimp only
      split_ifs with heq
      · rw [iteratedDerivWithin_const_smul_field, smul_eq_mul, smul_eq_mul, mul_div_assoc]
      · have h1 := ih (y₁ :: rest).length (by subst hlen; simp) (y₁ :: rest) rfl
        have h2 := ih (y₀ :: y₁ :: rest).dropLast.length (by subst hlen; simp)
          (y₀ :: y₁ :: rest).dropLast rfl
        rw [h1, h2]
        simp only [smul_eq_mul]
        ring

/-- Constant-factor linearity of `confluentDivDiff` in multiplicative form. -/
theorem confluentDivDiff_const_mul (I : Set ℝ) (c : ℝ) (f : ℝ → ℝ) (xs : List ℝ) :
    confluentDivDiff I (fun t ↦ c * f t) xs = c * confluentDivDiff I f xs :=
  confluentDivDiff_smul I c f xs

/-- Negation linearity of `confluentDivDiff`. -/
theorem confluentDivDiff_neg (I : Set ℝ) (f : ℝ → ℝ) (xs : List ℝ) :
    confluentDivDiff I (-f) xs = -confluentDivDiff I f xs := by
  simpa using confluentDivDiff_smul I (-1 : ℝ) f xs

private lemma sortedDivDiff_add_of_sortedLE {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {k : ℕ}
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ k f I) (hg : ContDiffOn ℝ k g I) {ys : List ℝ}
    (hys_sort : ys.SortedLE) (hys_mem : ∀ y ∈ ys, y ∈ I)
    (hmult : ∀ y ∈ ys, ys.count y ≤ k + 1) :
    sortedDivDiff I (f + g) ys = sortedDivDiff I f ys + sortedDivDiff I g ys := by
  induction hlen : ys.length using Nat.strong_induction_on generalizing ys with
  | ind n ih =>
    rcases ys with _ | ⟨y₀, _ | ⟨y₁, rest⟩⟩
    · simp
    · simp
    · rw [sortedDivDiff_cons_cons, sortedDivDiff_cons_cons, sortedDivDiff_cons_cons]
      dsimp only
      split_ifs with heq
      · have hall_eq : ∀ z ∈ (y₀ :: y₁ :: rest), y₀ = z := by
          intro z hz
          have hne_ys : y₀ :: y₁ :: rest ≠ [] := List.cons_ne_nil _ _
          have hbounds := head_le_and_le_getLast_of_sortedLE hne_ys hys_sort hz
          have hlast_eq : (y₀ :: y₁ :: rest).getLast hne_ys = y₀ := by
            simpa using heq
          exact le_antisymm hbounds.1 (hbounds.2.trans hlast_eq.le)
        have hcount_eq : (y₀ :: y₁ :: rest).count y₀ = rest.length + 2 := by
          rw [List.count_eq_length.mpr hall_eq]; simp
        have hr_le : rest.length + 1 ≤ k := by
          have hc := hmult y₀ (List.mem_cons_self ..)
          omega
        have hy₀I : y₀ ∈ I := hys_mem y₀ (List.mem_cons_self ..)
        have hf_at : ContDiffWithinAt ℝ (rest.length + 1) f I y₀ :=
          (hf.of_le (by exact_mod_cast hr_le)) y₀ hy₀I
        have hg_at : ContDiffWithinAt ℝ (rest.length + 1) g I y₀ :=
          (hg.of_le (by exact_mod_cast hr_le)) y₀ hy₀I
        rw [iteratedDerivWithin_add hy₀I hI hf_at hg_at, add_div]
      · have hp : (y₀ :: y₁ :: rest).Pairwise (· ≤ ·) := hys_sort.pairwise
        have hsub1 : (y₁ :: rest).Sublist (y₀ :: y₁ :: rest) := List.sublist_cons_self _ _
        have hsub2 : (y₀ :: y₁ :: rest).dropLast.Sublist (y₀ :: y₁ :: rest) :=
          List.dropLast_sublist _
        have h1 := ih (y₁ :: rest).length (by subst hlen; simp)
          (sublist_pairwise hsub1 hp).sortedLE (fun y hy ↦ hys_mem y (hsub1.subset hy))
          (fun y hy ↦ (sublist_count_le hsub1 y).trans (hmult y (hsub1.subset hy))) rfl
        have h2 := ih (y₀ :: y₁ :: rest).dropLast.length (by subst hlen; simp)
          (sublist_pairwise hsub2 hp).sortedLE (fun y hy ↦ hys_mem y (hsub2.subset hy))
          (fun y hy ↦ (sublist_count_le hsub2 y).trans (hmult y (hsub2.subset hy))) rfl
        rw [h1, h2]
        ring

/-- Addition linearity of `confluentDivDiff` on `I` when `UniqueDiffOn ℝ I`, all nodes
lie in `I`, and `f, g ∈ C^k(I)` with `k + 1` bounding the multiplicity of every node in `xs`. -/
theorem confluentDivDiff_add {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {k : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f I) (hg : ContDiffOn ℝ k g I) {xs : List ℝ}
    (hxs : ∀ x ∈ xs, x ∈ I) (hmult : ∀ x ∈ xs, xs.count x ≤ k + 1) :
    confluentDivDiff I (f + g) xs = confluentDivDiff I f xs + confluentDivDiff I g xs := by
  have hperm := List.mergeSort_perm xs (· ≤ ·)
  exact sortedDivDiff_add_of_sortedLE hI hf hg List.sortedLE_mergeSort
    (fun y hy ↦ hxs y (hperm.subset hy))
    (fun y hy ↦ by rw [hperm.count_eq]; exact hmult y (hperm.subset hy))

/-- Subtraction linearity of `confluentDivDiff` on `I` when `UniqueDiffOn ℝ I`, all nodes
lie in `I`, and `f, g ∈ C^k(I)` with `k + 1` bounding the multiplicity of every node in `xs`. -/
theorem confluentDivDiff_sub {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {k : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f I) (hg : ContDiffOn ℝ k g I) {xs : List ℝ}
    (hxs : ∀ x ∈ xs, x ∈ I) (hmult : ∀ x ∈ xs, xs.count x ≤ k + 1) :
    confluentDivDiff I (f - g) xs = confluentDivDiff I f xs - confluentDivDiff I g xs := by
  have hg_neg : ContDiffOn ℝ k (-g) I := hg.neg
  rw [sub_eq_add_neg, confluentDivDiff_add hI hf hg_neg hxs hmult, confluentDivDiff_neg,
    sub_eq_add_neg]

end Basic

section StepRecurrenceAndPartialFractions

private lemma head_eq_of_sortedLE_of_min {ys : List ℝ} (hne : ys ≠ []) (hys : ys.SortedLE)
    {a : ℝ} (ha_mem : a ∈ ys) (ha_le : ∀ z ∈ ys, a ≤ z) :
    ys.head hne = a :=
  le_antisymm (head_le_and_le_getLast_of_sortedLE hne hys ha_mem).1 (ha_le _ (List.head_mem hne))

private lemma getLast_eq_of_sortedLE_of_max {ys : List ℝ} (hne : ys ≠ []) (hys : ys.SortedLE)
    {b : ℝ} (hb_mem : b ∈ ys) (hle_b : ∀ z ∈ ys, z ≤ b) :
    ys.getLast hne = b :=
  le_antisymm (hle_b _ (List.getLast_mem hne))
    (head_le_and_le_getLast_of_sortedLE hne hys hb_mem).2

private lemma sub_mul_confluentDivDiff_of_min_max (I : Set ℝ) (f : ℝ → ℝ) {a b : ℝ}
    (hab : a < b) (mid : List ℝ) (hmid : ∀ z ∈ mid, a ≤ z ∧ z ≤ b) :
    (b - a) * confluentDivDiff I f (a :: b :: mid) =
      confluentDivDiff I f (b :: mid) - confluentDivDiff I f (a :: mid) := by
  let ys := (a :: b :: mid).mergeSort (· ≤ ·)
  have hperm : ys.Perm (a :: b :: mid) := List.mergeSort_perm _ _
  have hsort : ys.SortedLE := List.sortedLE_mergeSort
  have hlen : 2 ≤ ys.length := by rw [hperm.length_eq]; simp
  have hne : ys ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hall_le : ∀ z ∈ ys, a ≤ z ∧ z ≤ b := by
    intro z hz
    rcases List.mem_cons.mp (hperm.subset hz) with rfl | hzb
    · exact ⟨le_rfl, hab.le⟩
    · rcases List.mem_cons.mp hzb with rfl | hzm
      · exact ⟨hab.le, le_rfl⟩
      · exact hmid z hzm
  have hhead : ys.head hne = a :=
    head_eq_of_sortedLE_of_min hne hsort (hperm.symm.subset (List.mem_cons_self ..))
      fun z hz ↦ (hall_le z hz).1
  have hlast : ys.getLast hne = b :=
    getLast_eq_of_sortedLE_of_max hne hsort
      (hperm.symm.subset (List.mem_cons_of_mem a (List.mem_cons_self ..)))
      fun z hz ↦ (hall_le z hz).2
  have htail_perm : ys.tail.Perm (b :: mid) := by
    have hht : a :: ys.tail = ys := by
      have h := List.cons_head_tail hne
      rwa [hhead] at h
    exact (hht.symm ▸ hperm).cons_inv
  have hdrop_perm : ys.dropLast.Perm (a :: mid) := by
    have hdl : ys.dropLast ++ [b] = ys := by
      have h := ys.dropLast_append_getLast hne
      rwa [hlast] at h
    have hcons : (b :: ys.dropLast).Perm (b :: a :: mid) :=
      (List.perm_append_singleton b ys.dropLast).symm.trans
        ((hdl.symm ▸ hperm).trans (perm_swap a b mid))
    exact hcons.cons_inv
  have htail_sort : ys.tail.Pairwise (· ≤ ·) :=
    sublist_pairwise (List.tail_sublist ys) hsort.pairwise
  have hdrop_sort : ys.dropLast.Pairwise (· ≤ ·) :=
    sublist_pairwise (List.dropLast_sublist ys) hsort.pairwise
  rw [confluentDivDiff_apply, sortedDivDiff_of_two_le_length I f hlen, hhead, hlast,
    ite_eq_right hab.ne', ← confluentDivDiff_eq_sortedDivDiff_of_pairwise htail_sort,
    ← confluentDivDiff_eq_sortedDivDiff_of_pairwise hdrop_sort,
    confluentDivDiff_perm htail_perm, confluentDivDiff_perm hdrop_perm,
    mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne')]

private lemma sub_mul_confluentDivDiff_of_min_lt (I : Set ℝ) (f : ℝ → ℝ) {n : ℕ}
    (ih : ∀ m < n, ∀ ws : List ℝ, ws.length = m → ∀ {u v : ℝ}, u < v →
      (v - u) * confluentDivDiff I f (u :: v :: ws) =
        confluentDivDiff I f (v :: ws) - confluentDivDiff I f (u :: ws))
    {ws : List ℝ} (hlen : ws.length = n) {a b u v : ℝ} (hau_lt : a < u) (huv_lt : u < v)
    (hvb : v ≤ b) (ha_mem : a ∈ u :: v :: ws) (hb_mem : b ∈ u :: v :: ws)
    (hall : ∀ z ∈ u :: v :: ws, a ≤ z ∧ z ≤ b) :
    (v - u) * confluentDivDiff I f (u :: v :: ws) =
      confluentDivDiff I f (v :: ws) - confluentDivDiff I f (u :: ws) := by
  have ha_ws : a ∈ ws := by
    rcases List.mem_cons.mp ha_mem with hau' | hav
    · linarith
    · rcases List.mem_cons.mp hav with hav' | haw
      · linarith
      · exact haw
  obtain ⟨l₁, l₂, hws_eq⟩ := List.mem_iff_append.mp ha_ws
  rcases hvb.eq_or_lt with hvb_eq | hvb_lt
  · let ws' := l₁ ++ l₂
    have hp_ws : ws.Perm (a :: ws') := hws_eq ▸ List.perm_middle
    have hlen' : ws'.length < n := by
      have := hp_ws.length_eq; simp at this; omega
    have hmid' : ∀ z ∈ ws', a ≤ z ∧ z ≤ v := fun z hz ↦ by
      have hz_ab := hall z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hp_ws.symm.subset (List.mem_cons_of_mem _ hz))))
      exact ⟨hz_ab.1, hvb_eq.symm ▸ hz_ab.2⟩
    have hav_lt : a < v := hau_lt.trans huv_lt
    have eq1 := sub_mul_confluentDivDiff_of_min_max I f hav_lt (u :: ws') fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hzw
      · exact ⟨hau_lt.le, huv_lt.le⟩
      · exact hmid' z hzw
    have eq2 := sub_mul_confluentDivDiff_of_min_max I f hav_lt ws' hmid'
    have ih1 := ih ws'.length hlen' ws' rfl huv_lt
    have ih2 := ih ws'.length hlen' ws' rfl hau_lt
    have hp_uva : (u :: v :: ws).Perm (a :: v :: u :: ws') :=
      ((hp_ws.cons v).cons u).trans
        (((perm_swap v a ws').cons u).trans
          ((perm_swap u a (v :: ws')).trans ((perm_swap u v ws').cons a)))
    have hp_va : (v :: ws).Perm (a :: v :: ws') := (hp_ws.cons v).trans (perm_swap v a ws')
    have hp_ua : (u :: ws).Perm (a :: u :: ws') := (hp_ws.cons u).trans (perm_swap u a ws')
    rw [confluentDivDiff_perm hp_uva, confluentDivDiff_perm hp_va, confluentDivDiff_perm hp_ua]
    rw [confluentDivDiff_perm (perm_swap u v ws')] at ih1
    refine mul_left_cancel₀ (sub_ne_zero.mpr hav_lt.ne') ?_
    linear_combination (v - u) * eq1 - eq2 + ih1 + ih2
  · have hp_a : ws.Perm (a :: (l₁ ++ l₂)) := hws_eq ▸ List.perm_middle
    have hab_lt : a < b := (hau_lt.trans huv_lt).trans hvb_lt
    have hb_ws1 : b ∈ l₁ ++ l₂ := by
      have hb_in : b ∈ a :: (l₁ ++ l₂) := hp_a.subset (by
        rcases List.mem_cons.mp hb_mem with hbu | hbv
        · linarith
        · rcases List.mem_cons.mp hbv with hbv' | hbw
          · linarith
          · exact hbw)
      rcases List.mem_cons.mp hb_in with hba | hbw1
      · exact (hab_lt.ne hba.symm).elim
      · exact hbw1
    obtain ⟨m₁, m₂, hm⟩ := List.mem_iff_append.mp hb_ws1
    let ws'' := m₁ ++ m₂
    have hp_b : (l₁ ++ l₂).Perm (b :: ws'') := hm ▸ List.perm_middle
    have hp_ab : ws.Perm (a :: b :: ws'') := hp_a.trans (hp_b.cons a)
    have hlen_b : (b :: ws'').length < n := by
      have := hp_ab.length_eq; simp at this ⊢; omega
    have hlen_a : (a :: ws'').length < n := by
      have := hp_ab.length_eq; simp at this ⊢; omega
    have hmid'' : ∀ z ∈ ws'', a ≤ z ∧ z ≤ b := fun z hz ↦
      hall z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hp_ab.symm.subset
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))))
    have eq1 := sub_mul_confluentDivDiff_of_min_max I f hab_lt (u :: v :: ws'') fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hzv
      · exact ⟨hau_lt.le, (huv_lt.trans hvb_lt).le⟩
      · rcases List.mem_cons.mp hzv with rfl | hzw
        · exact ⟨(hau_lt.trans huv_lt).le, hvb_lt.le⟩
        · exact hmid'' z hzw
    have eq2 := sub_mul_confluentDivDiff_of_min_max I f hab_lt (v :: ws'') fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hzw
      · exact ⟨(hau_lt.trans huv_lt).le, hvb_lt.le⟩
      · exact hmid'' z hzw
    have eq3 := sub_mul_confluentDivDiff_of_min_max I f hab_lt (u :: ws'') fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hzw
      · exact ⟨hau_lt.le, (huv_lt.trans hvb_lt).le⟩
      · exact hmid'' z hzw
    have ih1 := ih (b :: ws'').length hlen_b (b :: ws'') rfl huv_lt
    have ih2 := ih (a :: ws'').length hlen_a (a :: ws'') rfl huv_lt
    have hp_uvab : (u :: v :: ws).Perm (a :: b :: u :: v :: ws'') := by
      have h1 : (u :: v :: ws).Perm (u :: v :: a :: b :: ws'') := (hp_ab.cons v).cons u
      have h3 : ([u, v, a, b] : List ℝ).Perm [a, b, u, v] :=
        ((perm_swap v a [b]).cons u).trans
          ((perm_swap u a [v, b]).trans
            ((((perm_swap v b []).cons u).trans (perm_swap u b [v])).cons a))
      exact h1.trans (h3.append_right ws'')
    have hp_vab : (v :: ws).Perm (a :: b :: v :: ws'') :=
      (hp_ab.cons v).trans ((perm_swap v a (b :: ws'')).trans ((perm_swap v b ws'').cons a))
    have hp_uab : (u :: ws).Perm (a :: b :: u :: ws'') :=
      (hp_ab.cons u).trans ((perm_swap u a (b :: ws'')).trans ((perm_swap u b ws'').cons a))
    have hp_uvb : (u :: v :: b :: ws'').Perm (b :: u :: v :: ws'') :=
      ((perm_swap v b ws'').cons u).trans (perm_swap u b (v :: ws''))
    have hp_uva : (u :: v :: a :: ws'').Perm (a :: u :: v :: ws'') :=
      ((perm_swap v a ws'').cons u).trans (perm_swap u a (v :: ws''))
    rw [confluentDivDiff_perm hp_uvab, confluentDivDiff_perm hp_vab,
      confluentDivDiff_perm hp_uab]
    rw [confluentDivDiff_perm hp_uvb, confluentDivDiff_perm (perm_swap v b ws''),
      confluentDivDiff_perm (perm_swap u b ws'')] at ih1
    rw [confluentDivDiff_perm hp_uva, confluentDivDiff_perm (perm_swap v a ws''),
      confluentDivDiff_perm (perm_swap u a ws'')] at ih2
    refine mul_left_cancel₀ (sub_ne_zero.mpr hab_lt.ne') ?_
    linear_combination (v - u) * eq1 - eq2 + eq3 + ih1 - ih2

/-- **Master Confluent Step Recurrence:** for any two distinct nodes `u ≠ v` and any trailing list
`ws : List ℝ` (possibly containing further copies of `u`, `v`, or other coalescent nodes),
`(v - u) * confluentDivDiff I f (u :: v :: ws)` equals
`confluentDivDiff I f (v :: ws) - confluentDivDiff I f (u :: ws)` without any smoothness
assumptions on `f`. -/
theorem sub_mul_confluentDivDiff_cons_cons (I : Set ℝ) (f : ℝ → ℝ) {u v : ℝ} (huv : u ≠ v)
    (ws : List ℝ) :
    (v - u) * confluentDivDiff I f (u :: v :: ws) =
      confluentDivDiff I f (v :: ws) - confluentDivDiff I f (u :: ws) := by
  suffices ∀ (n : ℕ) (ws : List ℝ), ws.length = n → ∀ {u v : ℝ}, u < v →
      (v - u) * confluentDivDiff I f (u :: v :: ws) =
        confluentDivDiff I f (v :: ws) - confluentDivDiff I f (u :: ws) by
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact this ws.length ws rfl hlt
    · have hswap := this ws.length ws rfl hgt
      rw [confluentDivDiff_perm (perm_swap v u ws)] at hswap
      linear_combination -hswap
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ws hlen u v huv_lt
    let ys := (u :: v :: ws).mergeSort (· ≤ ·)
    have hperm : ys.Perm (u :: v :: ws) := List.mergeSort_perm _ _
    have hsort : ys.SortedLE := List.sortedLE_mergeSort
    have hne : ys ≠ [] := by intro h; have := hperm.length_eq; simp [h] at this
    let a := ys.head hne
    let b := ys.getLast hne
    have hall : ∀ z ∈ u :: v :: ws, a ≤ z ∧ z ≤ b := fun z hz ↦
      head_le_and_le_getLast_of_sortedLE hne hsort (hperm.symm.subset hz)
    have hau : a ≤ u := (hall u (List.mem_cons_self ..)).1
    have hvb : v ≤ b := (hall v (List.mem_cons_of_mem u (List.mem_cons_self ..))).2
    have ha_mem : a ∈ u :: v :: ws := hperm.subset (List.head_mem hne)
    have hb_mem : b ∈ u :: v :: ws := hperm.subset (List.getLast_mem hne)
    rcases hau.eq_or_lt with hau_eq | hau_lt
    · rcases hvb.eq_or_lt with hvb_eq | hvb_lt
      · exact sub_mul_confluentDivDiff_of_min_max I f huv_lt ws fun z hz ↦ by
          have hz_ab := hall z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
          exact ⟨hau_eq ▸ hz_ab.1, hvb_eq.symm ▸ hz_ab.2⟩
      · have hb_ws : b ∈ ws := by
          rcases List.mem_cons.mp hb_mem with hbu | hbv
          · linarith
          · rcases List.mem_cons.mp hbv with hbv' | hbw
            · linarith
            · exact hbw
        obtain ⟨l₁, l₂, hws_eq⟩ := List.mem_iff_append.mp hb_ws
        let ws' := l₁ ++ l₂
        have hp_ws : ws.Perm (b :: ws') := hws_eq ▸ List.perm_middle
        have hlen' : ws'.length < n := by
          have := hp_ws.length_eq; simp at this; omega
        have hmid' : ∀ z ∈ ws', u ≤ z ∧ z ≤ b := fun z hz ↦ by
          have hz_ab := hall z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (hp_ws.symm.subset (List.mem_cons_of_mem _ hz))))
          exact ⟨hau_eq ▸ hz_ab.1, hz_ab.2⟩
        have hub : u < b := huv_lt.trans hvb_lt
        have eq1 := sub_mul_confluentDivDiff_of_min_max I f hub (v :: ws') fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hzw
          · exact ⟨huv_lt.le, hvb_lt.le⟩
          · exact hmid' z hzw
        have eq2 := sub_mul_confluentDivDiff_of_min_max I f hub ws' hmid'
        have ih1 := ih ws'.length hlen' ws' rfl huv_lt
        have ih2 := ih ws'.length hlen' ws' rfl hvb_lt
        have hp_uvb : (u :: v :: ws).Perm (u :: b :: v :: ws') :=
          ((hp_ws.cons v).cons u).trans ((perm_swap v b ws').cons u)
        have hp_vb : (v :: ws).Perm (b :: v :: ws') :=
          (hp_ws.cons v).trans (perm_swap v b ws')
        have hp_ub : (u :: ws).Perm (u :: b :: ws') := hp_ws.cons u
        rw [confluentDivDiff_perm hp_uvb, confluentDivDiff_perm hp_vb,
          confluentDivDiff_perm hp_ub]
        rw [confluentDivDiff_perm (perm_swap v b ws')] at ih2
        refine mul_left_cancel₀ (sub_ne_zero.mpr hub.ne') ?_
        linear_combination (v - u) * eq1 + eq2 - ih1 - ih2
    · exact sub_mul_confluentDivDiff_of_min_lt I f ih hlen hau_lt huv_lt hvb ha_mem hb_mem hall

/-- Divided-quotient form of `sub_mul_confluentDivDiff_cons_cons` when `u ≠ v`. -/
theorem confluentDivDiff_cons_cons_of_ne (I : Set ℝ) (f : ℝ → ℝ) {u v : ℝ} (huv : u ≠ v)
    (ws : List ℝ) :
    confluentDivDiff I f (u :: v :: ws) =
      (confluentDivDiff I f (v :: ws) - confluentDivDiff I f (u :: ws)) / (v - u) := by
  rw [eq_div_iff (sub_ne_zero.mpr huv.symm), mul_comm, sub_mul_confluentDivDiff_cons_cons I f huv]

private lemma ofFn_perm_first_last_mid {m : ℕ} (τ : Fin (m + 2) → ℝ) :
    let mid := List.ofFn (fun i : Fin m ↦ τ i.succ.castSucc)
    (List.ofFn τ).Perm (τ 0 :: τ (Fin.last (m + 1)) :: mid) ∧
      (List.ofFn (Fin.tail τ)).Perm (τ (Fin.last (m + 1)) :: mid) ∧
      List.ofFn (Fin.init τ) = τ 0 :: mid := by
  intro mid
  have hinit : List.ofFn (Fin.init τ) = τ 0 :: mid := by
    rw [List.ofFn_succ]
    rfl
  have htail_eq : List.ofFn (Fin.tail τ) = mid ++ [τ (Fin.last (m + 1))] := by
    apply List.ext_getElem
    · simp [mid]
    · intro k hk1 hk2
      simp only [List.getElem_ofFn, Fin.tail]
      by_cases hk : k < m
      · rw [List.getElem_append_left (by simpa [mid] using hk)]
        simp [mid]
      · have hkm : k = m := by simp [mid] at hk2; omega
        subst hkm
        rw [List.getElem_append_right (by simp [mid])]
        simp [mid, Fin.last]
  have htail_perm : (List.ofFn (Fin.tail τ)).Perm (τ (Fin.last (m + 1)) :: mid) := by
    rw [htail_eq]
    exact List.perm_append_singleton (τ (Fin.last (m + 1))) mid
  have hfull_eq : List.ofFn τ = τ 0 :: List.ofFn (Fin.tail τ) := List.ofFn_succ
  refine ⟨?_, htail_perm, hinit⟩
  rw [hfull_eq]
  exact htail_perm.cons (τ 0)

/-- Step recurrence along the first and last collocation nodes of a prefix `τ : Fin (m + 2) → ℝ`
with `τ 0 ≠ τ (Fin.last (m + 1))` and an arbitrary trailing node list `ws`. -/
theorem confluentDivDiff_ofFn_append_tail_init (I : Set ℝ) (f : ℝ → ℝ) {m : ℕ}
    {τ : Fin (m + 2) → ℝ} (hτ : τ 0 ≠ τ (Fin.last (m + 1))) (ws : List ℝ) :
    confluentDivDiff I f (List.ofFn τ ++ ws) =
      (confluentDivDiff I f (List.ofFn (Fin.tail τ) ++ ws) -
        confluentDivDiff I f (List.ofFn (Fin.init τ) ++ ws)) /
        (τ (Fin.last (m + 1)) - τ 0) := by
  obtain ⟨hp_full, hp_tail, hinit⟩ := ofFn_perm_first_last_mid τ
  let mid := List.ofFn (fun i : Fin m ↦ τ i.succ.castSucc)
  have hp1 : (List.ofFn τ ++ ws).Perm (τ 0 :: τ (Fin.last (m + 1)) :: (mid ++ ws)) := by
    rw [← List.cons_append, ← List.cons_append]
    exact hp_full.append_right ws
  have hp2 : (List.ofFn (Fin.tail τ) ++ ws).Perm (τ (Fin.last (m + 1)) :: (mid ++ ws)) := by
    rw [← List.cons_append]
    exact hp_tail.append_right ws
  have hp3 : List.ofFn (Fin.init τ) ++ ws = τ 0 :: (mid ++ ws) := by
    rw [hinit]; rfl
  rw [confluentDivDiff_perm hp1, confluentDivDiff_perm hp2, hp3]
  exact confluentDivDiff_cons_cons_of_ne I f hτ (mid ++ ws)

/-- **General Partial-Fraction Decomposition:** for any injective prefix `τ : Fin (m + 1) → ℝ`
and any trailing node list `ws : List ℝ`, `confluentDivDiff I f (List.ofFn τ ++ ws)` expands as the
Lagrange divided difference over `τ` of `z ↦ confluentDivDiff I f (z :: ws)`. -/
theorem confluentDivDiff_ofFn_append (I : Set ℝ) (f : ℝ → ℝ) {m : ℕ} {τ : Fin (m + 1) → ℝ}
    (hτ : Function.Injective τ) (ws : List ℝ) :
    confluentDivDiff I f (List.ofFn τ ++ ws) =
      ∑ k : Fin (m + 1),
        confluentDivDiff I f (τ k :: ws) / ∏ l ∈ Finset.univ.erase k, (τ k - τ l) := by
  suffices confluentDivDiff I f (List.ofFn τ ++ ws) =
      dividedDiff τ (fun z ↦ confluentDivDiff I f (z :: ws)) by
    rw [this, dividedDiff_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_eq_mul_inv, Finset.prod_inv_distrib]
  induction m with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, List.singleton_append, ← dividedDiffVec_eq_dividedDiff,
      dividedDiffVec_fin_one]
  | succ m ih =>
    have hne : τ (Fin.last (m + 1)) - τ 0 ≠ 0 := sub_ne_zero.mpr (hτ.ne Fin.last_pos.ne')
    have htail_inj : Function.Injective (Fin.tail τ) := fun i j hij ↦ Fin.succ_inj.mp (hτ hij)
    have hinit_inj : Function.Injective (Fin.init τ) := fun i j hij ↦ Fin.castSucc_inj.mp (hτ hij)
    rw [confluentDivDiff_ofFn_append_tail_init I f (hτ.ne Fin.last_pos.ne) ws,
      ih htail_inj, ih hinit_inj,
      ← sub_mul_dividedDiff_tail_init hτ (fun z ↦ confluentDivDiff I f (z :: ws)),
      mul_div_cancel_left₀ _ hne]

/-- On any pairwise distinct node tuple `x : Fin m → ℝ`, `confluentDivDiff` coincides
with `Lagrange.dividedDiff` for arbitrary `I` and `f`. -/
theorem confluentDivDiff_ofFn_eq_dividedDiff (I : Set ℝ) (f : ℝ → ℝ) {m : ℕ} {x : Fin m → ℝ}
    (hx : Function.Injective x) :
    confluentDivDiff I f (List.ofFn x) = dividedDiff x f := by
  rcases m with _ | m
  · simp [dividedDiff_apply]
  · have h := confluentDivDiff_ofFn_append I f hx []
    simp only [List.append_nil, confluentDivDiff_singleton] at h
    rw [h, dividedDiff_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_eq_mul_inv, Finset.prod_inv_distrib]

/-- Explicit partial-fraction sum formula for `confluentDivDiff` on pairwise distinct
nodes `x : Fin m → ℝ`. -/
theorem confluentDivDiff_ofFn_eq_sum (I : Set ℝ) (f : ℝ → ℝ) {m : ℕ} {x : Fin m → ℝ}
    (hx : Function.Injective x) :
    confluentDivDiff I f (List.ofFn x) =
      ∑ k : Fin m, f (x k) / ∏ l ∈ Finset.univ.erase k, (x k - x l) := by
  rw [confluentDivDiff_ofFn_eq_dividedDiff I f hx, dividedDiff_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [div_eq_mul_inv, Finset.prod_inv_distrib]

/-- **Single-coalescence partial-fraction expansion:** for injective `τ : Fin (m + 1) → ℝ` and any
`s : ℝ`, `confluentDivDiff I f (List.ofFn τ ++ [s])` decomposes into two-node confluent divided
differences `[τ k, s]`. -/
theorem confluentDivDiff_ofFn_append_singleton (I : Set ℝ) (f : ℝ → ℝ) {m : ℕ}
    {τ : Fin (m + 1) → ℝ} (hτ : Function.Injective τ) (s : ℝ) :
    confluentDivDiff I f (List.ofFn τ ++ [s]) =
      ∑ k : Fin (m + 1),
        confluentDivDiff I f [τ k, s] / ∏ l ∈ Finset.univ.erase k, (τ k - τ l) :=
  confluentDivDiff_ofFn_append I f hτ [s]

/-- **Double-coalescence partial-fraction expansion:** for injective `τ : Fin (m + 1) → ℝ` and any
`s : ℝ`, `confluentDivDiff I f (List.ofFn τ ++ [s, s])` decomposes into three-node confluent
divided differences `[τ k, s, s]`. -/
theorem confluentDivDiff_ofFn_append_pair_self (I : Set ℝ) (f : ℝ → ℝ) {m : ℕ}
    {τ : Fin (m + 1) → ℝ} (hτ : Function.Injective τ) (s : ℝ) :
    confluentDivDiff I f (List.ofFn τ ++ [s, s]) =
      ∑ k : Fin (m + 1),
        confluentDivDiff I f [τ k, s, s] / ∏ l ∈ Finset.univ.erase k, (τ k - τ l) :=
  confluentDivDiff_ofFn_append I f hτ [s, s]

/-- Triangle-inequality bound on `confluentDivDiff I f (List.ofFn τ ++ ws)` from a uniform bound
`M` on the low-order kernels `confluentDivDiff I f (τ k :: ws)`. -/
theorem abs_confluentDivDiff_ofFn_append_le (I : Set ℝ) (f : ℝ → ℝ) {m : ℕ}
    {τ : Fin (m + 1) → ℝ} (hτ : Function.Injective τ) (ws : List ℝ) {M : ℝ}
    (hM : ∀ k : Fin (m + 1), |confluentDivDiff I f (τ k :: ws)| ≤ M) :
    |confluentDivDiff I f (List.ofFn τ ++ ws)| ≤
      ∑ k : Fin (m + 1), M / ∏ l ∈ Finset.univ.erase k, |τ k - τ l| := by
  rw [confluentDivDiff_ofFn_append I f hτ ws]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_div, Finset.abs_prod]
  have hpos : 0 < ∏ l ∈ Finset.univ.erase k, |τ k - τ l| :=
    Finset.prod_pos fun l hl ↦ abs_pos.mpr (sub_ne_zero.mpr (hτ.ne (Finset.mem_erase.mp hl).1.symm))
  exact div_le_div_of_nonneg_right (hM k) hpos.le

end StepRecurrenceAndPartialFractions

section TaylorExtensionAndHermiteGenocchi

private noncomputable def endpointTaylorJet (I : Set ℝ) (f : ℝ → ℝ) (n : ℕ) (x₀ : ℝ)
    (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1 - k),
    iteratedDerivWithin (k + j) f I x₀ * (x - x₀) ^ j / (j.factorial : ℝ)

private lemma endpointTaylorJet_self (I : Set ℝ) (f : ℝ → ℝ) {n k : ℕ} (hk : k ≤ n) (x₀ : ℝ) :
    endpointTaylorJet I f n x₀ k x₀ = iteratedDerivWithin k f I x₀ := by
  unfold endpointTaylorJet
  have hsub : n + 1 - k = (n - k) + 1 := by omega
  rw [hsub, Finset.sum_range_succ']
  simp

private lemma hasDerivAt_endpointTaylorJet (I : Set ℝ) (f : ℝ → ℝ) {n k : ℕ} (hk : k < n)
    (x₀ x : ℝ) :
    HasDerivAt (endpointTaylorJet I f n x₀ k) (endpointTaylorJet I f n x₀ (k + 1) x) x := by
  unfold endpointTaylorJet
  have hsub : n + 1 - k = (n + 1 - (k + 1)) + 1 := by omega
  simp_rw [hsub, Finset.sum_range_succ']
  simp only [Nat.add_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  suffices HasDerivAt
      (fun y : ℝ ↦ ∑ i ∈ Finset.range (n + 1 - (k + 1)),
        iteratedDerivWithin (k + (i + 1)) f I x₀ * (y - x₀) ^ (i + 1) / ((i + 1).factorial : ℝ))
      (∑ j ∈ Finset.range (n + 1 - (k + 1)),
        iteratedDerivWithin (k + 1 + j) f I x₀ * (x - x₀) ^ j / (j.factorial : ℝ)) x by
    simpa using this.add_const (iteratedDerivWithin k f I x₀)
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  have hpow : HasDerivAt (fun y : ℝ ↦ (y - x₀) ^ (j + 1))
      (((j + 1 : ℕ) : ℝ) * (x - x₀) ^ j) x :=
    ((hid.sub_const x₀).fun_pow (j + 1)).congr_deriv (by rw [Nat.add_sub_cancel, mul_one])
  have hterm := (hpow.const_mul (iteratedDerivWithin (k + (j + 1)) f I x₀)).div_const
    ((j + 1).factorial : ℝ)
  refine hterm.congr_deriv ?_
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  rw [show k + (j + 1) = k + 1 + j by omega, hfac]
  field_simp [hj1]

/-- **Finite-order $C^n$ Taylor jet extension from `[a, b]` to `ℝ`:** every `f ∈ C^n([a, b])`
(`a < b`) admits an extension `g ∈ C^n(ℝ)` agreeing with `f` and all of its within-interval
derivatives up to order `n` on `Set.Icc a b`. -/
theorem exists_contDiff_extension_Icc {a b : ℝ} (hab : a < b) {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Set.Icc a b)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ n g ∧ Set.EqOn g f (Set.Icc a b) ∧
      ∀ k ≤ n, Set.EqOn (iteratedDeriv k g) (iteratedDerivWithin k f (Set.Icc a b))
        (Set.Icc a b) := by
  let l := endpointTaylorJet (Set.Icc a b) f n a
  let r := endpointTaylorJet (Set.Icc a b) f n b
  let F : ℕ → ℝ → ℝ := fun k x ↦
    if x ≤ a then l k x else if x ≤ b then iteratedDerivWithin k f (Set.Icc a b) x else r k x
  have hL_eq : ∀ k, EqOn (F k) (l k) (Iic a) := fun k x hx ↦ ite_eq_left hx
  have hC_eq : ∀ k ≤ n, EqOn (F k) (iteratedDerivWithin k f (Set.Icc a b)) (Icc a b) := by
    intro k hk x hx
    by_cases hxa : x ≤ a
    · have hxa' : x = a := le_antisymm hxa hx.1
      subst hxa'
      simp [F, l, endpointTaylorJet_self _ _ hk]
    · simp [F, hxa, hx.2]
  have hR_eq : ∀ k ≤ n, EqOn (F k) (r k) (Ici b) := by
    intro k hk x hx
    have hxa : ¬ x ≤ a := not_le.mpr (hab.trans_le hx)
    by_cases hxb : x ≤ b
    · have hxb' : x = b := le_antisymm hxb hx
      subst hxb'
      simp [F, hxa, r, endpointTaylorJet_self _ _ hk]
    · simp [F, hxa, hxb]
  have hF_deriv : ∀ k < n, ∀ x : ℝ, HasDerivAt (F k) (F (k + 1) x) x := by
    intro k hk x
    have hk_le : k ≤ n := hk.le
    have hk1_le : k + 1 ≤ n := hk
    have hf_within : ∀ y ∈ Icc a b,
        HasDerivWithinAt (iteratedDerivWithin k f (Icc a b))
          (iteratedDerivWithin (k + 1) f (Icc a b) y) (Icc a b) y := by
      intro y hy
      rw [iteratedDerivWithin_succ]
      exact ((hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk)
        (uniqueDiffOn_Icc hab)) y hy).hasDerivWithinAt
    rcases lt_trichotomy x a with hxa | hxa_eq | hax
    · rw [hL_eq (k + 1) hxa.le]
      exact (hasDerivAt_endpointTaylorJet _ _ hk a x).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Iic_mem_nhds hxa) (hL_eq k))
    · subst x
      have hleft : HasDerivWithinAt (F k) (iteratedDerivWithin (k + 1) f (Icc a b) a)
          (Iic a) a := by
        rw [← endpointTaylorJet_self (Icc a b) f hk1_le a]
        exact (hasDerivAt_endpointTaylorJet _ _ hk a a).hasDerivWithinAt.congr_of_mem
          (hL_eq k) self_mem_Iic
      have hcenter : HasDerivWithinAt (F k) (iteratedDerivWithin (k + 1) f (Icc a b) a)
          (Icc a b) a :=
        (hf_within a ⟨le_rfl, hab.le⟩).congr_of_mem (hC_eq k hk_le) ⟨le_rfl, hab.le⟩
      rw [hC_eq (k + 1) hk1_le ⟨le_rfl, hab.le⟩]
      apply (hleft.union hcenter).hasDerivAt
      rw [Iic_union_Icc_eq_Iic hab.le]
      exact Iic_mem_nhds hab
    · rcases lt_trichotomy x b with hxb | hxb_eq | hbx
      · rw [hC_eq (k + 1) hk1_le ⟨hax.le, hxb.le⟩]
        exact ((hf_within x ⟨hax.le, hxb.le⟩).congr_of_mem
          (hC_eq k hk_le) ⟨hax.le, hxb.le⟩).hasDerivAt (Icc_mem_nhds hax hxb)
      · subst x
        have hcenter : HasDerivWithinAt (F k) (iteratedDerivWithin (k + 1) f (Icc a b) b)
            (Icc a b) b :=
          (hf_within b ⟨hab.le, le_rfl⟩).congr_of_mem (hC_eq k hk_le) ⟨hab.le, le_rfl⟩
        have hright : HasDerivWithinAt (F k) (iteratedDerivWithin (k + 1) f (Icc a b) b)
            (Ici b) b := by
          rw [← endpointTaylorJet_self (Icc a b) f hk1_le b]
          exact (hasDerivAt_endpointTaylorJet _ _ hk b b).hasDerivWithinAt.congr_of_mem
            (hR_eq k hk_le) self_mem_Ici
        rw [hC_eq (k + 1) hk1_le ⟨hab.le, le_rfl⟩]
        apply (hcenter.union hright).hasDerivAt
        rw [Icc_union_Ici_eq_Ici hab.le]
        exact Ici_mem_nhds hab
      · rw [hR_eq (k + 1) hk1_le hbx.le]
        exact (hasDerivAt_endpointTaylorJet _ _ hk b x).congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ici_mem_nhds hbx) (hR_eq k hk_le))
  have hiter_eq : ∀ k ≤ n, iteratedDeriv k (F 0) = F k := by
    intro k hk
    induction k with
    | zero => exact iteratedDeriv_zero
    | succ k ih =>
      rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hk)]
      ext x
      exact (hF_deriv k (Nat.lt_of_succ_le hk) x).deriv
  have hFn_eq : F n = fun x ↦ iteratedDerivWithin n f (Icc a b) (max a (min b x)) := by
    ext x
    by_cases hxa : x ≤ a
    · have hmin : min b x = x := min_eq_right (hxa.trans hab.le)
      simp [F, hxa, l, endpointTaylorJet, hmin]
    · push Not at hxa
      by_cases hxb : x ≤ b
      · simp [F, not_le.mpr hxa, hxb, max_eq_right hxa.le]
      · push Not at hxb
        simp [F, not_le.mpr hxa, not_le.mpr hxb, r, endpointTaylorJet, min_eq_left hxb.le,
          max_eq_right hab.le]
  have hFn_cont : Continuous (F n) := by
    rw [hFn_eq]
    have hclamp_cont : Continuous (fun x : ℝ ↦ max a (min b x)) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ x : ℝ, max a (min b x) ∈ Icc a b := fun x ↦
      ⟨le_max_left a _, max_le hab.le (min_le_left b x)⟩
    exact (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)).comp_continuous
      hclamp_cont hclamp_mem
  have hcd : ContDiff ℝ n (F 0) := by
    refine contDiff_nat_iff_iteratedDeriv.mpr ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hiter_eq k hk]
      rcases hk.eq_or_lt with rfl | hlt
      · exact hFn_cont
      · exact continuous_iff_continuousAt.mpr fun x ↦
          (hF_deriv k hlt x).differentiableAt.continuousAt
    · rw [hiter_eq k hk.le]
      exact fun x ↦ (hF_deriv k hk x).differentiableAt
  refine ⟨F 0, hcd, ?_, fun k hk x hx ↦ ?_⟩
  · intro x hx
    simpa [iteratedDerivWithin_zero] using hC_eq 0 (Nat.zero_le n) hx
  · rw [hiter_eq k hk]
    exact hC_eq k hk hx

private lemma sortedDivDiff_ofFn_eq_hermiteGenocchi_of_monotone {a b : ℝ} (hab : a < b)
    {k : ℕ} {f g : ℝ → ℝ} (hg : ContDiff ℝ k g) (hfg : Set.EqOn g f (Set.Icc a b))
    {w : Fin (k + 1) → ℝ} (hw_mono : Monotone w) (hw_mem : ∀ i, w i ∈ Set.Icc a b) :
    sortedDivDiff (Set.Icc a b) f (List.ofFn w) = hermiteGenocchi k g w := by
  induction k with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, sortedDivDiff_singleton, hermiteGenocchi_zero,
      hfg (hw_mem 0)]
  | succ k ih =>
    have hlen : 2 ≤ (List.ofFn w).length := by simp
    have hne : List.ofFn w ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hhead : (List.ofFn w).head hne = w 0 := by simp [List.ofFn_succ]
    have hlast : (List.ofFn w).getLast hne = w (Fin.last (k + 1)) := by
      rw [List.getLast_eq_getElem]
      simp only [List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]
      rfl
    have htail : (List.ofFn w).tail = List.ofFn (Fin.tail w) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [Fin.tail]
    have hdrop : (List.ofFn w).dropLast = List.ofFn (Fin.init w) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rw [List.getElem_dropLast, List.getElem_ofFn, List.getElem_ofFn]
        rfl
    rw [sortedDivDiff_of_two_le_length _ _ hlen, hhead, hlast]
    split_ifs with hdiag
    · have hw_const : w = fun _ ↦ w 0 := by
        ext i
        exact le_antisymm ((hw_mono (Fin.le_last i)).trans hdiag.le) (hw_mono (Fin.zero_le i))
      have hw0 : w 0 ∈ Set.Icc a b := hw_mem 0
      have hderiv_eq : iteratedDerivWithin (k + 1) f (Set.Icc a b) (w 0) =
          iteratedDeriv (k + 1) g (w 0) := by
        rw [← iteratedDerivWithin_congr hfg hw0]
        exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hg.contDiffAt hw0
      conv_rhs => rw [hw_const]
      rw [hermiteGenocchi_const_nodes]
      simp [hderiv_eq, div_eq_inv_mul]
    · have hg_le : ContDiff ℝ k g := hg.of_le (by exact_mod_cast Nat.le_succ k)
      have hmono_tail : Monotone (Fin.tail w) := fun i j hij ↦
        hw_mono (Fin.succ_le_succ_iff.mpr hij)
      have hmono_init : Monotone (Fin.init w) := fun i j hij ↦
        hw_mono (Fin.castSucc_le_castSucc_iff.mpr hij)
      have h1 := ih hg_le hmono_tail (fun i ↦ hw_mem i.succ)
      have h2 := ih hg_le hmono_init (fun i ↦ hw_mem i.castSucc)
      have hstep := sub_smul_simplexAverage_deriv_tail_init (U := Set.univ) convex_univ
        (x := w) (fun _ ↦ Set.mem_univ _) (h := iteratedDeriv k g)
        (h' := iteratedDeriv (k + 1) g)
        (fun t _ ↦ by
          rw [iteratedDeriv_succ]
          exact ((hg.differentiable_iteratedDeriv' k) t).hasDerivAt.hasDerivWithinAt)
        (hg.continuous_iteratedDeriv' (k + 1)).continuousOn
      rw [htail, hdrop, h1, h2, hermiteGenocchi_apply, hermiteGenocchi_apply, ← hstep,
        smul_eq_mul, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hdiag), ← hermiteGenocchi_apply]

/-- **Hermite--Genocchi Bridge on `[a, b]`:** if `g ∈ C^m(ℝ)` agrees with `f` on `Set.Icc a b`
(`a < b`), then for every node tuple `x : Fin (m + 1) → ℝ` in `Set.Icc a b` (including arbitrary
coalescences), `confluentDivDiff (Set.Icc a b) f (List.ofFn x) = hermiteGenocchi m g x`. -/
theorem confluentDivDiff_ofFn_eq_hermiteGenocchi_of_contDiff_eqOn {a b : ℝ} (hab : a < b)
    {m : ℕ} {f g : ℝ → ℝ} (hg : ContDiff ℝ m g) (hfg : Set.EqOn g f (Set.Icc a b))
    {x : Fin (m + 1) → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b) :
    confluentDivDiff (Set.Icc a b) f (List.ofFn x) = hermiteGenocchi m g x := by
  let σ : Equiv.Perm (Fin (m + 1)) := Tuple.sort x
  have hw_mono : Monotone (x ∘ σ) := Tuple.monotone_sort x
  have hperm : (List.ofFn (x ∘ σ)).Perm (List.ofFn x) := σ.ofFn_comp_perm x
  have hpair : (List.ofFn (x ∘ σ)).Pairwise (· ≤ ·) := hw_mono.sortedLE_ofFn.pairwise
  rw [← confluentDivDiff_perm hperm, confluentDivDiff_eq_sortedDivDiff_of_pairwise hpair,
    sortedDivDiff_ofFn_eq_hermiteGenocchi_of_monotone hab hg hfg hw_mono (fun i ↦ hx (σ i)),
    hermiteGenocchi_comp_perm]

private lemma bddAbove_abs_iteratedDerivWithin_Icc {a b : ℝ} (hab : a < b) {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Set.Icc a b)) :
    BddAbove ((fun t ↦ |iteratedDerivWithin k f (Set.Icc a b) t|) '' Set.Icc a b) :=
  (isCompact_Icc.image_of_continuousOn
    (continuous_abs.comp_continuousOn
      (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)))).bddAbove

/-- **Joint continuity of the two-node confluent kernel on `[a, b] × [a, b]`** for
`f ∈ C^1([a, b])` (`a < b`). -/
theorem continuousOn_confluentDivDiff_pair_prod {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ confluentDivDiff (Set.Icc a b) f [p.1, p.2])
      (Set.Icc a b ×ˢ Set.Icc a b) := by
  obtain ⟨g, hg, hgf, _⟩ := exists_contDiff_extension_Icc hab hf
  have hg' : ContDiff ℝ ((1 + (0 : ℕ∞) : ℕ∞)) g := by simpa using hg
  have hmap_cont : Continuous (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) :=
    continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
  have hcont : Continuous (fun p : ℝ × ℝ ↦ hermiteGenocchi 1 g ![p.1, p.2]) :=
    (contDiff_hermiteGenocchi (m := 1) (k := 0) hg').continuous.comp hmap_cont
  refine hcont.continuousOn.congr fun p hp ↦ ?_
  have hlist : ([p.1, p.2] : List ℝ) = List.ofFn ![p.1, p.2] := by simp
  rw [hlist]
  refine confluentDivDiff_ofFn_eq_hermiteGenocchi_of_contDiff_eqOn hab hg hgf fun i ↦ ?_
  fin_cases i
  · exact hp.1
  · exact hp.2

/-- **Continuity of `s ↦ confluentDivDiff (Set.Icc a b) f [u, s]` on `[a, b]`** for
`f ∈ C^1([a, b])` (`a < b`) and `u ∈ Set.Icc a b`. -/
theorem continuousOn_confluentDivDiff_pair {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) {u : ℝ} (hu : u ∈ Set.Icc a b) :
    ContinuousOn (fun s ↦ confluentDivDiff (Set.Icc a b) f [u, s]) (Set.Icc a b) :=
  (continuousOn_confluentDivDiff_pair_prod hab hf).comp
    (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨hu, hs⟩

/-- **Continuity of `s ↦ confluentDivDiff (Set.Icc a b) f (List.ofFn τ ++ [s])` on `[a, b]`**
for `f ∈ C^1([a, b])` (`a < b`) and injective `τ` in `Set.Icc a b`. -/
theorem continuousOn_confluentDivDiff_ofFn_append_singleton {a b : ℝ} (hab : a < b) {m : ℕ}
    {τ : Fin (m + 1) → ℝ} (hτ_inj : Function.Injective τ) (hτ_mem : ∀ k, τ k ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) :
    ContinuousOn (fun s ↦ confluentDivDiff (Set.Icc a b) f (List.ofFn τ ++ [s]))
      (Set.Icc a b) := by
  simp_rw [confluentDivDiff_ofFn_append_singleton (Set.Icc a b) f hτ_inj]
  exact continuousOn_finsetSum Finset.univ fun k _ ↦
    (continuousOn_confluentDivDiff_pair hab hf (hτ_mem k)).div_const _

/-- **Derivative-supremum bound on the two-node confluent kernel:** for `f ∈ C^1([a, b])` (`a < b`)
and `u, s ∈ Set.Icc a b`,
`|confluentDivDiff (Set.Icc a b) f [u, s]| ≤ sup_{t ∈ [a, b]} |derivWithin f (Set.Icc a b) t|`. -/
theorem abs_confluentDivDiff_pair_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) {u s : ℝ} (hu : u ∈ Set.Icc a b)
    (hs : s ∈ Set.Icc a b) :
    |confluentDivDiff (Set.Icc a b) f [u, s]| ≤
      sSup ((fun t ↦ |derivWithin f (Set.Icc a b) t|) '' Set.Icc a b) := by
  obtain ⟨g, hg, hgf, hderiv⟩ := exists_contDiff_extension_Icc hab hf
  have hlist : ([u, s] : List ℝ) = List.ofFn ![u, s] := by simp
  have hmem : ∀ i : Fin 2, (![u, s] : Fin 2 → ℝ) i ∈ Set.Icc a b := fun i ↦ by
    fin_cases i <;> assumption
  rw [hlist, confluentDivDiff_ofFn_eq_hermiteGenocchi_of_contDiff_eqOn hab hg hgf hmem]
  have hb := norm_hermiteGenocchi_le (m := 1) (f := g) (x := ![u, s])
    (M := sSup ((fun t ↦ |derivWithin f (Set.Icc a b) t|) '' Set.Icc a b)) fun t ht ↦ by
      have htI : t ∈ Set.Icc a b :=
        (convex_Icc a b).convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hmem) ht
      rw [Real.norm_eq_abs, hderiv 1 le_rfl htI, iteratedDerivWithin_one]
      exact le_csSup (by simpa [iteratedDerivWithin_one] using
        bddAbove_abs_iteratedDerivWithin_Icc hab hf) (Set.mem_image_of_mem _ htI)
  simpa using hb

/-- **Joint continuity of `(s₁, s₂) ↦ confluentDivDiff (Set.Icc a b) f [u, s₁, s₂]`** on
`Set.Icc a b ×ˢ Set.Icc a b` for `f ∈ C^2([a, b])` (`a < b`) and `u ∈ Set.Icc a b`. -/
theorem continuousOn_confluentDivDiff_triple {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) {u : ℝ} (hu : u ∈ Set.Icc a b) :
    ContinuousOn (fun p : ℝ × ℝ ↦ confluentDivDiff (Set.Icc a b) f [u, p.1, p.2])
      (Set.Icc a b ×ˢ Set.Icc a b) := by
  obtain ⟨g, hg, hgf, _⟩ := exists_contDiff_extension_Icc hab hf
  have hg' : ContDiff ℝ ((2 + (0 : ℕ∞) : ℕ∞)) g := by simpa using hg
  have hmap_cont : Continuous (fun p : ℝ × ℝ ↦ (![u, p.1, p.2] : Fin 3 → ℝ)) :=
    continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const
      · exact continuous_fst
      · exact continuous_snd
  have hcont : Continuous (fun p : ℝ × ℝ ↦ hermiteGenocchi 2 g ![u, p.1, p.2]) :=
    (contDiff_hermiteGenocchi (m := 2) (k := 0) hg').continuous.comp hmap_cont
  refine hcont.continuousOn.congr fun p hp ↦ ?_
  have hlist : ([u, p.1, p.2] : List ℝ) = List.ofFn ![u, p.1, p.2] := by simp
  rw [hlist]
  refine confluentDivDiff_ofFn_eq_hermiteGenocchi_of_contDiff_eqOn hab hg hgf fun i ↦ ?_
  fin_cases i
  · exact hu
  · exact hp.1
  · exact hp.2

/-- **Continuity of `s ↦ confluentDivDiff (Set.Icc a b) f (List.ofFn τ ++ [s, s])` on `[a, b]`**
for `f ∈ C^2([a, b])` (`a < b`) and injective `τ` in `Set.Icc a b`. -/
theorem continuousOn_confluentDivDiff_ofFn_append_pair_self {a b : ℝ} (hab : a < b) {m : ℕ}
    {τ : Fin (m + 1) → ℝ} (hτ_inj : Function.Injective τ) (hτ_mem : ∀ k, τ k ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) :
    ContinuousOn (fun s ↦ confluentDivDiff (Set.Icc a b) f (List.ofFn τ ++ [s, s]))
      (Set.Icc a b) := by
  simp_rw [confluentDivDiff_ofFn_append_pair_self (Set.Icc a b) f hτ_inj]
  refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
  have hdiag : ContinuousOn (fun s ↦ confluentDivDiff (Set.Icc a b) f [τ k, s, s])
      (Set.Icc a b) :=
    (continuousOn_confluentDivDiff_triple hab hf (hτ_mem k)).comp
      (continuous_id.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨hs, hs⟩
  exact hdiag.div_const _

/-- **Second-derivative supremum bound on `[u, s, s]`:** for `f ∈ C^2([a, b])` (`a < b`) and
`u, s ∈ Set.Icc a b`,
`|confluentDivDiff (Set.Icc a b) f [u, s, s]| ≤ (1 / 2) * sup_{t ∈ [a, b]} |f''(t)|`. -/
theorem abs_confluentDivDiff_triple_self_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) {u s : ℝ} (hu : u ∈ Set.Icc a b)
    (hs : s ∈ Set.Icc a b) :
    |confluentDivDiff (Set.Icc a b) f [u, s, s]| ≤
      (1 / 2 : ℝ) * sSup ((fun t ↦ |iteratedDerivWithin 2 f (Set.Icc a b) t|) '' Set.Icc a b) := by
  obtain ⟨g, hg, hgf, hderiv⟩ := exists_contDiff_extension_Icc hab hf
  have hlist : ([u, s, s] : List ℝ) = List.ofFn ![u, s, s] := by simp
  have hmem : ∀ i : Fin 3, (![u, s, s] : Fin 3 → ℝ) i ∈ Set.Icc a b := fun i ↦ by
    fin_cases i <;> assumption
  rw [hlist, confluentDivDiff_ofFn_eq_hermiteGenocchi_of_contDiff_eqOn hab hg hgf hmem]
  have hb := norm_hermiteGenocchi_le (m := 2) (f := g) (x := ![u, s, s])
    (M := sSup ((fun t ↦ |iteratedDerivWithin 2 f (Set.Icc a b) t|) '' Set.Icc a b)) fun t ht ↦ by
      have htI : t ∈ Set.Icc a b :=
        (convex_Icc a b).convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hmem) ht
      rw [Real.norm_eq_abs, hderiv 2 le_rfl htI]
      exact le_csSup (bddAbove_abs_iteratedDerivWithin_Icc hab hf) (Set.mem_image_of_mem _ htI)
  rw [Real.norm_eq_abs] at hb
  refine hb.trans_eq ?_
  norm_num [Nat.factorial]
  ring

end TaylorExtensionAndHermiteGenocchi

section NodeDerivativeNewtonAndSmoothBounds

/-- **Node differentiation of the two-node confluent kernel on `[a, b]`:** for `f ∈ C^2([a, b])`
(`a < b`) and `u, t ∈ Set.Icc a b`, `s ↦ confluentDivDiff (Set.Icc a b) f [u, s]` has
within-interval derivative `confluentDivDiff (Set.Icc a b) f [u, t, t]` at `t`. -/
theorem hasDerivWithinAt_confluentDivDiff_pair {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) {u t : ℝ} (hu : u ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (fun s ↦ confluentDivDiff (Set.Icc a b) f [u, s])
      (confluentDivDiff (Set.Icc a b) f [u, t, t]) (Set.Icc a b) t := by
  obtain ⟨g, hg, hgf, _⟩ := exists_contDiff_extension_Icc hab hf
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hline : HasDerivAt
      (fun h : ℝ ↦ hermiteGenocchi 1 g (![u, t] + h • Pi.single 1 1))
      (hermiteGenocchi 2 g (Fin.snoc ![u, t] (![u, t] 1))) 0 :=
    hasLineDerivAt_hermiteGenocchi_of_contDiff (m := 1) hg ![u, t] 1
  have hshift : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hline' : HasDerivAt
      (fun h : ℝ ↦ hermiteGenocchi 1 g (![u, t] + h • Pi.single 1 1))
      (hermiteGenocchi 2 g (Fin.snoc ![u, t] (![u, t] 1))) (t - t) := by
    rwa [sub_self]
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ hermiteGenocchi 1 g (![u, t] + (s - t) • Pi.single 1 1))
      (hermiteGenocchi 2 g (Fin.snoc ![u, t] (![u, t] 1))) t :=
    (HasDerivAt.comp (h := fun s : ℝ ↦ s - t) t hline' hshift).congr_deriv (mul_one _)
  have hpath : ∀ s : ℝ, (![u, t] + (s - t) • Pi.single (1 : Fin 2) (1 : ℝ)) = ![u, s] := by
    intro s; ext i; fin_cases i <;> simp
  have hsnoc : Fin.snoc (![u, t] : Fin 2 → ℝ) ((![u, t] : Fin 2 → ℝ) 1) = ![u, t, t] := by
    ext i; fin_cases i <;> simp [Fin.snoc]
  simp_rw [hpath, hsnoc] at hcomp
  have hval : confluentDivDiff (Set.Icc a b) f [u, t, t] = hermiteGenocchi 2 g ![u, t, t] := by
    have hlist : ([u, t, t] : List ℝ) = List.ofFn ![u, t, t] := by simp
    rw [hlist]
    exact confluentDivDiff_ofFn_eq_hermiteGenocchi_of_contDiff_eqOn hab hg hgf fun i ↦ by
      fin_cases i <;> assumption
  rw [hval]
  refine hcomp.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
  · have hlist : ([u, s] : List ℝ) = List.ofFn ![u, s] := by simp
    rw [hlist]
    exact confluentDivDiff_ofFn_eq_hermiteGenocchi_of_contDiff_eqOn hab hg1 hgf fun i ↦ by
      fin_cases i <;> assumption
  · have hlist : ([u, t] : List ℝ) = List.ofFn ![u, t] := by simp
    rw [hlist]
    exact confluentDivDiff_ofFn_eq_hermiteGenocchi_of_contDiff_eqOn hab hg1 hgf fun i ↦ by
      fin_cases i <;> assumption

/-- **Node differentiation (`d/ds [τ₀, …, τ_m, s] f = [τ₀, …, τ_m, t, t] f`) on `[a, b]`:** for
`a < b`, injective `τ : Fin (m + 1) → ℝ` in `Set.Icc a b`, `f ∈ C^2([a, b])` (with no higher
smoothness required even when `m ≥ 1`), and `t ∈ Set.Icc a b`, the moving-node divided difference
has within-interval derivative `confluentDivDiff (Set.Icc a b) f (List.ofFn τ ++ [t, t])` at `t`. -/
theorem hasDerivWithinAt_confluentDivDiff_ofFn_append_singleton {a b : ℝ} (hab : a < b)
    {m : ℕ} {τ : Fin (m + 1) → ℝ} (hτ_inj : Function.Injective τ)
    (hτ_mem : ∀ k, τ k ∈ Set.Icc a b) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (fun s ↦ confluentDivDiff (Set.Icc a b) f (List.ofFn τ ++ [s]))
      (confluentDivDiff (Set.Icc a b) f (List.ofFn τ ++ [t, t])) (Set.Icc a b) t := by
  simp_rw [confluentDivDiff_ofFn_append_singleton (Set.Icc a b) f hτ_inj,
    confluentDivDiff_ofFn_append_pair_self (Set.Icc a b) f hτ_inj]
  exact HasDerivWithinAt.fun_sum fun k _ ↦
    (hasDerivWithinAt_confluentDivDiff_pair hab hf (hτ_mem k) ht).div_const _

/-- Interior ordinary derivative specialization of
`hasDerivWithinAt_confluentDivDiff_ofFn_append_singleton` for `t ∈ Set.Ioo a b`. -/
theorem hasDerivAt_confluentDivDiff_ofFn_append_singleton {a b : ℝ} {m : ℕ}
    {τ : Fin (m + 1) → ℝ} (hτ_inj : Function.Injective τ)
    (hτ_mem : ∀ k, τ k ∈ Set.Icc a b) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun s ↦ confluentDivDiff (Set.Icc a b) f (List.ofFn τ ++ [s]))
      (confluentDivDiff (Set.Icc a b) f (List.ofFn τ ++ [t, t])) t :=
  (hasDerivWithinAt_confluentDivDiff_ofFn_append_singleton (ht.1.trans ht.2) hτ_inj hτ_mem hf
    (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- **Exact Newton Interpolation Remainder Identity:** for any domain `I : Set ℝ`, any injective
node tuple `τ : Fin m → ℝ`, any function `f : ℝ → ℝ` (with zero smoothness assumptions), and any
point `t : ℝ`,
`f t - (Lagrange.interpolate Finset.univ τ (f ∘ τ)).eval t` equals
`(∏ k, (t - τ k)) * confluentDivDiff I f (List.ofFn τ ++ [t])`. -/
theorem eval_sub_interpolate_eq_prod_mul_confluentDivDiff (I : Set ℝ) {m : ℕ}
    {τ : Fin m → ℝ} (hτ : Function.Injective τ) (f : ℝ → ℝ) (t : ℝ) :
    f t - (interpolate Finset.univ τ (f ∘ τ)).eval t =
      (∏ k : Fin m, (t - τ k)) * confluentDivDiff I f (List.ofFn τ ++ [t]) := by
  rcases m with _ | m
  · have huniv : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
    rw [huniv, interpolate_empty]
    simp
  · by_cases ht_mem : ∃ k : Fin (m + 1), t = τ k
    · obtain ⟨k, rfl⟩ := ht_mem
      rw [eval_interpolate_at_node (f ∘ τ) hτ.injOn (Finset.mem_univ k), Function.comp_apply,
        sub_self, Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _), zero_mul]
    · push Not at ht_mem
      have ht_not : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))), t ≠ τ k := fun k _ ↦ ht_mem k
      have h1 : (1 : ℝ) = (nodal Finset.univ τ).eval t *
          ∑ k : Fin (m + 1), nodalWeight Finset.univ τ k * (t - τ k)⁻¹ * 1 := by
        simpa [interpolate_one hτ.injOn Finset.univ_nonempty] using
          eval_interpolate_not_at_node (1 : Fin (m + 1) → ℝ) ht_not
      have hf_eval := eval_interpolate_not_at_node (f ∘ τ) ht_not
      have hsub : f t - (interpolate Finset.univ τ (f ∘ τ)).eval t =
          (nodal Finset.univ τ).eval t *
            ∑ k : Fin (m + 1), nodalWeight Finset.univ τ k * (t - τ k)⁻¹ * (f t - f (τ k)) := by
        calc f t - (interpolate Finset.univ τ (f ∘ τ)).eval t
          _ = f t * 1 - (interpolate Finset.univ τ (f ∘ τ)).eval t := by ring
          _ = f t * ((nodal Finset.univ τ).eval t *
                ∑ k : Fin (m + 1), nodalWeight Finset.univ τ k * (t - τ k)⁻¹ * 1) -
              (nodal Finset.univ τ).eval t *
                ∑ k : Fin (m + 1), nodalWeight Finset.univ τ k * (t - τ k)⁻¹ * f (τ k) := by
            rw [← h1, hf_eval]; rfl
          _ = (nodal Finset.univ τ).eval t *
                ∑ k : Fin (m + 1),
                  nodalWeight Finset.univ τ k * (t - τ k)⁻¹ * (f t - f (τ k)) := by
            rw [← mul_assoc, mul_comm (f t) ((nodal Finset.univ τ).eval t), mul_assoc,
              ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
            congr 1
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsub, eval_nodal, confluentDivDiff_ofFn_append_singleton I f hτ t]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [confluentDivDiff_pair_of_ne I f (ht_mem k).symm, nodalWeight, Finset.prod_inv_distrib]
      ring

/-- **Cauchy--Rolle Mean-Value Theorem for `confluentDivDiff` on `[a, b]`:** for `a < b`,
`f ∈ C^k([a, b])`, and any list `xs` of length `k + 1` in `Set.Icc a b` (including arbitrary
coalescent nodes), there exists `ξ ∈ Set.Icc a b` with
`confluentDivDiff (Set.Icc a b) f xs = iteratedDerivWithin k f (Set.Icc a b) ξ / k!`. -/
theorem exists_iteratedDerivWithin_eq_factorial_mul_confluentDivDiff {a b : ℝ} (hab : a < b)
    {k : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Set.Icc a b)) {xs : List ℝ}
    (hxs : ∀ x ∈ xs, x ∈ Set.Icc a b) (hlen : xs.length = k + 1) :
    ∃ ξ ∈ Set.Icc a b,
      confluentDivDiff (Set.Icc a b) f xs =
        iteratedDerivWithin k f (Set.Icc a b) ξ / (k.factorial : ℝ) := by
  obtain ⟨g, hg, hgf, hderiv⟩ := exists_contDiff_extension_Icc hab hf
  let v : Fin (k + 1) → ℝ := fun i ↦ xs[i.1]'(by omega)
  have hv_eq : List.ofFn v = xs := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
  have hv_mem : ∀ i : Fin (k + 1), v i ∈ Set.Icc a b := fun i ↦ hxs _ (List.getElem_mem _)
  rw [← hv_eq, confluentDivDiff_ofFn_eq_hermiteGenocchi_of_contDiff_eqOn hab hg hgf hv_mem]
  obtain ⟨ξ, hξ_conv, hξ_eq⟩ := exists_iteratedDeriv_eq_factorial_mul_hermiteGenocchi isOpen_univ
    convex_univ hg.contDiffOn (x := v) (fun _ ↦ Set.mem_univ _)
  have hξI : ξ ∈ Set.Icc a b :=
    (convex_Icc a b).convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hv_mem) hξ_conv
  exact ⟨ξ, hξI, by rw [hξ_eq, hderiv k le_rfl hξI]⟩

/-- **Smooth Factorial Derivative Bound on `[a, b]`:** if `a < b`, `f ∈ C^{m+1}([a, b])`, and
`xs : List ℝ` has length `m + 2` with all nodes in `Set.Icc a b`, then
`|confluentDivDiff (Set.Icc a b) f xs| ≤ ((m + 1)!)⁻¹ * sup_{u ∈ [a, b]} |f^{(m+1)}(u)|`. -/
theorem abs_confluentDivDiff_le_of_contDiffOn {a b : ℝ} (hab : a < b) {m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f (Set.Icc a b)) {xs : List ℝ}
    (hxs : ∀ x ∈ xs, x ∈ Set.Icc a b) (hlen : xs.length = m + 2) :
    |confluentDivDiff (Set.Icc a b) f xs| ≤
      ((m + 1).factorial : ℝ)⁻¹ *
        sSup ((fun u ↦ |iteratedDerivWithin (m + 1) f (Set.Icc a b) u|) '' Set.Icc a b) := by
  obtain ⟨ξ, hξI, hξ_eq⟩ :=
    exists_iteratedDerivWithin_eq_factorial_mul_confluentDivDiff hab hf hxs hlen
  have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))
  rw [hξ_eq, abs_div, abs_of_pos hfac_pos, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_abs_iteratedDerivWithin_Icc hab hf) (Set.mem_image_of_mem _ hξI))
    (inv_nonneg.mpr hfac_pos.le)

/-- Smooth $C^{m+1}$ bound specialized directly to `List.ofFn τ ++ [t]` on `Set.Icc a b`. -/
theorem abs_confluentDivDiff_ofFn_append_singleton_le_of_contDiffOn {a b : ℝ} (hab : a < b)
    {m : ℕ} {τ : Fin (m + 1) → ℝ} (hτ : ∀ k, τ k ∈ Set.Icc a b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |confluentDivDiff (Set.Icc a b) f (List.ofFn τ ++ [t])| ≤
      ((m + 1).factorial : ℝ)⁻¹ *
        sSup ((fun u ↦ |iteratedDerivWithin (m + 1) f (Set.Icc a b) u|) '' Set.Icc a b) := by
  refine abs_confluentDivDiff_le_of_contDiffOn hab hf (fun x hx ↦ ?_) (by simp)
  rcases List.mem_append.mp hx with hxτ | hxt
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hxτ
    exact hτ k
  · rwa [List.mem_singleton.mp hxt]

/-- Smooth $C^{m+2}$ bound specialized directly to `List.ofFn τ ++ [t, t]` on `Set.Icc a b`. -/
theorem abs_confluentDivDiff_ofFn_append_pair_self_le_of_contDiffOn {a b : ℝ} (hab : a < b)
    {m : ℕ} {τ : Fin (m + 1) → ℝ} (hτ : ∀ k, τ k ∈ Set.Icc a b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 2 : ℕ) f (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |confluentDivDiff (Set.Icc a b) f (List.ofFn τ ++ [t, t])| ≤
      ((m + 2).factorial : ℝ)⁻¹ *
        sSup ((fun u ↦ |iteratedDerivWithin (m + 2) f (Set.Icc a b) u|) '' Set.Icc a b) := by
  refine abs_confluentDivDiff_le_of_contDiffOn (m := m + 1) hab hf (fun x hx ↦ ?_) (by simp)
  rcases List.mem_append.mp hx with hxτ | hxt
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hxτ
    exact hτ k
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxt
    rcases hxt with rfl | rfl <;> exact ht

end NodeDerivativeNewtonAndSmoothBounds

end Papers.arxiv_2406_12343
