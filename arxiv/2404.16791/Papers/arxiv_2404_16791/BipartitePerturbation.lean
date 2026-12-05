module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Patrice Koehl,
"Extreme points of general transportation polytopes", arXiv:2404.16791 (v1),
https://arxiv.org/abs/2404.16791v1. Original paper copyright (c) 2024 Patrice Koehl,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.DoublyStochasticArray

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Alternating-Walk Perturbations for Transportation Polytopes

This module develops the bipartite alternating-walk perturbation machinery used to characterize
extreme points of bounded-marginal and fixed-sum transportation polytopes (`arXiv:2404.16791v1`):

1. **Bipartite line sums and integrality slack (`Matrix.bipartiteLineSum`)**:
   unified row/column sum functional on `μ ⊕ ν`, linearity lemmas, non-integrality of row or
   column sums containing a unique fractional entry in `(0, 1)` when all entries lie in `[0, 1]`,
   strict interior slack from integer bounds, and existence of a second non-integral column (or
   row) sum when the total entry sum is an integer.
2. **Alternating walk perturbations (`Matrix.bipartiteEdgeMatrix`, `Matrix.walkPerturbation`)**:
   alternating `±s` matrix perturbations along walks in `SimpleGraph.bipartiteOfRel r`, support
   and component-disjointness bounds, telescoping line-sum identities, parity of walk lengths on
   `SimpleGraph.bipartiteOfRel r`, total entry sum `0` (even length) or `s` (odd length), and
   `{-1, 0, 1}` entry bounds and nonvanishing on non-empty trails.
3. **Unit-box segment perturbations, fractional cycles, and maximal forest paths**:
   symmetric `A ± ε • N` perturbations inside `[0, 1]^{μ × ν}` witnessing `A ∈ openSegment ℝ`,
   marginal- and total-sum-preserving perturbations from cycles in the fractional bipartite graph,
   and existence of paths between distinct degree-one leaves in non-trivial connected components
   of finite acyclic simple graphs.

## Main declarations

- `Matrix.bipartiteLineSum`, `Matrix.bipartiteLineSum_inl`, `Matrix.bipartiteLineSum_inr`
- `Matrix.not_exists_int_cast_row_sum_of_unique_fractional`,
  `Matrix.not_exists_int_cast_col_sum_of_unique_fractional`,
  `Matrix.strict_int_bounds_of_not_int_cast`,
  `Matrix.exists_other_col_not_int_cast_of_entry_sum_int`,
  `Matrix.exists_other_row_not_int_cast_of_entry_sum_int`
- `Matrix.existsUnique_adj_bipartiteOfRel_inl_iff`,
  `Matrix.existsUnique_adj_bipartiteOfRel_inr_iff`
- `Matrix.bipartiteEdgeMatrix`, `Matrix.walkPerturbation`,
  `Matrix.walkPerturbation_nil`, `Matrix.walkPerturbation_cons`,
  `Matrix.walkPerturbation_append`, `Matrix.walkPerturbation_neg`
- `Matrix.walkPerturbation_apply_eq_zero_of_notMem_edges`,
  `Matrix.walkPerturbation_apply_eq_zero_of_not_rel`,
  `Matrix.walkPerturbation_apply_eq_zero_of_inl_notMem_support`,
  `Matrix.walkPerturbation_apply_eq_zero_of_inr_notMem_support`
- `Matrix.bipartiteOfRel_walk_even_iff`, `Matrix.bipartiteOfRel_walk_odd_iff`
- `Matrix.bipartiteLineSum_walkPerturbation`,
  `Matrix.bipartiteLineSum_walkPerturbation_of_ne`,
  `Matrix.bipartiteLineSum_walkPerturbation_start`,
  `Matrix.bipartiteLineSum_walkPerturbation_end`,
  `Matrix.bipartiteLineSum_walkPerturbation_closed_even`,
  `Matrix.bipartiteLineSum_walkPerturbation_closed`
- `Matrix.sum_walkPerturbation`, `Matrix.sum_walkPerturbation_of_even`,
  `Matrix.sum_walkPerturbation_of_odd`
- `Matrix.walkPerturbation_mem_sign_of_isTrail`,
  `Matrix.walkPerturbation_ne_zero_of_isTrail`
- `Matrix.exists_eps_unitBox_openSegment`,
  `Matrix.exists_cycle_perturbation_of_not_isAcyclic`,
  `Matrix.exists_leaf_path_of_isAcyclic_adj`

## Source correspondence

Corresponds to `arXiv:2404.16791v1` (`polytopes.tex`):
* `\label{claim:claim1}`, `\label{claim:claim2}`: contrapositive unique-fractional-entry
  non-integrality via `Matrix.not_exists_int_cast_row_sum_of_unique_fractional` and
  `Matrix.not_exists_int_cast_col_sum_of_unique_fractional`.
* `\label{eqn:N}` (Sections 2, 4, and 5): `Matrix.walkPerturbation`,
  `Matrix.bipartiteLineSum_walkPerturbation`, `Matrix.sum_walkPerturbation`,
  `Matrix.walkPerturbation_mem_sign_of_isTrail`, `Matrix.exists_eps_unitBox_openSegment`.
* `\label{lem:lem4}` (Case 1 and Case 2): `Matrix.exists_cycle_perturbation_of_not_isAcyclic`,
  `Matrix.exists_leaf_path_of_isAcyclic_adj`, `Matrix.strict_int_bounds_of_not_int_cast`.
* `\label{claim:claim4}` and `\label{lem:lem7}` (Case 1 and Case 2):
  `Matrix.exists_other_col_not_int_cast_of_entry_sum_int`,
  `Matrix.walkPerturbation_apply_eq_zero_of_inl_notMem_support`,
  `Matrix.walkPerturbation_apply_eq_zero_of_inr_notMem_support`.

* Terminology note: in Section 4 Case 2 and Section 5 Case 2 of `arXiv:2404.16791v1`, the
  preprint refers informally to open alternating paths between degree-one fractional lines as
  "incomplete loops, i.e. cycles", which are modeled here on genuine `SimpleGraph.Walk` trails and
  paths in `SimpleGraph.bipartiteOfRel`.
-/

@[expose] public section

namespace Papers.arxiv_2404_16791

open Matrix

/-! ### Bipartite line sums and integrality slack -/

section LineSum

variable {μ ν : Type*} [Fintype μ] [Fintype ν]

/-- The row or column sum of a real matrix `A : Matrix μ ν ℝ` at a vertex of the disjoint union
`μ ⊕ ν`: the `i`-th row sum `∑ j, A i j` at `Sum.inl i`, and the `j`-th column sum `∑ i, A i j`
at `Sum.inr j`. -/
def bipartiteLineSum (A : Matrix μ ν ℝ) : μ ⊕ ν → ℝ
  | .inl i => ∑ j, A i j
  | .inr j => ∑ i, A i j

lemma bipartiteLineSum_def (A : Matrix μ ν ℝ) (z : μ ⊕ ν) :
    bipartiteLineSum A z =
      match z with
      | .inl i => ∑ j, A i j
      | .inr j => ∑ i, A i j := by
  cases z <;> rfl

@[simp, grind =]
theorem bipartiteLineSum_inl (A : Matrix μ ν ℝ) (i : μ) :
    bipartiteLineSum A (.inl i) = ∑ j, A i j := rfl

@[simp, grind =]
theorem bipartiteLineSum_inr (A : Matrix μ ν ℝ) (j : ν) :
    bipartiteLineSum A (.inr j) = ∑ i, A i j := rfl

@[simp]
theorem bipartiteLineSum_zero (z : μ ⊕ ν) :
    bipartiteLineSum (0 : Matrix μ ν ℝ) z = 0 := by
  cases z <;> simp

@[simp]
theorem bipartiteLineSum_add (A B : Matrix μ ν ℝ) (z : μ ⊕ ν) :
    bipartiteLineSum (A + B) z = bipartiteLineSum A z + bipartiteLineSum B z := by
  cases z <;> simp [Finset.sum_add_distrib]

@[simp]
theorem bipartiteLineSum_sub (A B : Matrix μ ν ℝ) (z : μ ⊕ ν) :
    bipartiteLineSum (A - B) z = bipartiteLineSum A z - bipartiteLineSum B z := by
  cases z <;> simp [Finset.sum_sub_distrib]

@[simp]
theorem bipartiteLineSum_neg (A : Matrix μ ν ℝ) (z : μ ⊕ ν) :
    bipartiteLineSum (-A) z = -bipartiteLineSum A z := by
  cases z <;> simp [Finset.sum_neg_distrib]

@[simp]
theorem bipartiteLineSum_smul (c : ℝ) (A : Matrix μ ν ℝ) (z : μ ⊕ ν) :
    bipartiteLineSum (c • A) z = c * bipartiteLineSum A z := by
  cases z <;> simp [Finset.mul_sum]

end LineSum

section IntegralitySlack

/-- If all entries of `A : Matrix μ ν ℝ` lie in `[0, 1]` and row `i` has a unique strictly
fractional entry `0 < A i j ∧ A i j < 1`, then the `i`-th row sum `∑ j, A i j` is not an
integer. -/
theorem not_exists_int_cast_row_sum_of_unique_fractional {μ ν : Type*} [Fintype ν]
    {A : Matrix μ ν ℝ} (h01 : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) {i : μ}
    (huniq : ∃! j : ν, 0 < A i j ∧ A i j < 1) :
    ¬ ∃ z : ℤ, (∑ j, A i j) = (z : ℝ) := by
  classical
  obtain ⟨j₀, ⟨hgt, hlt⟩, hj₀⟩ := huniq
  rintro ⟨z, hz⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hz
  let S : ℤ := ∑ j ∈ Finset.univ.erase j₀, if A i j = 0 then 0 else 1
  have hrest : ∑ j ∈ Finset.univ.erase j₀, A i j = (S : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases hzero : A i j = 0
    · simp [hzero]
    · have hpos : 0 < A i j := lt_of_le_of_ne (h01 i j).1 (Ne.symm hzero)
      have hone : A i j = 1 := by
        by_contra hne1
        have hlt1 : A i j < 1 := lt_of_le_of_ne (h01 i j).2 hne1
        exact Finset.ne_of_mem_erase hj (hj₀ j ⟨hpos, hlt1⟩)
      simp [hone]
  rw [hrest] at hz
  have hcast : ((z - S : ℤ) : ℝ) = A i j₀ := by
    push_cast
    linarith
  have h0lt : ((0 : ℤ) : ℝ) < ((z - S : ℤ) : ℝ) := by simpa [hcast] using hgt
  have hlt1 : ((z - S : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by simpa [hcast] using hlt
  have hz0 : 0 < z - S := Int.cast_lt.mp h0lt
  have hz1 : z - S < 1 := Int.cast_lt.mp hlt1
  omega

/-- If all entries of `A : Matrix μ ν ℝ` lie in `[0, 1]` and column `j` has a unique strictly
fractional entry `0 < A i j ∧ A i j < 1`, then the `j`-th column sum `∑ i, A i j` is not an
integer. -/
theorem not_exists_int_cast_col_sum_of_unique_fractional {μ ν : Type*} [Fintype μ]
    {A : Matrix μ ν ℝ} (h01 : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) {j : ν}
    (huniq : ∃! i : μ, 0 < A i j ∧ A i j < 1) :
    ¬ ∃ z : ℤ, (∑ i, A i j) = (z : ℝ) :=
  not_exists_int_cast_row_sum_of_unique_fractional (A := Aᵀ) (fun j' i' ↦ h01 i' j') huniq

/-- Any non-integral real number `x` bounded between two integers `z₁ ≤ x ≤ z₂` lies strictly
inside the open interval `(z₁, z₂)`. -/
theorem strict_int_bounds_of_not_int_cast {z₁ z₂ : ℤ} {x : ℝ}
    (h1 : (z₁ : ℝ) ≤ x) (h2 : x ≤ (z₂ : ℝ)) (hnot : ¬ ∃ z : ℤ, x = (z : ℝ)) :
    (z₁ : ℝ) < x ∧ x < (z₂ : ℝ) :=
  ⟨lt_of_le_of_ne h1 fun heq ↦ hnot ⟨z₁, heq.symm⟩,
    lt_of_le_of_ne h2 fun heq ↦ hnot ⟨z₂, heq⟩⟩

/-- If the total entry sum `∑ i, ∑ j, A i j` is an integer `k` and column `l` has non-integral
column sum, then there exists another column `j ≠ l` whose column sum is also non-integral. -/
theorem exists_other_col_not_int_cast_of_entry_sum_int {μ ν : Type*} [Fintype μ] [Fintype ν]
    {A : Matrix μ ν ℝ} {k : ℤ} (hsum : ∑ i, ∑ j, A i j = (k : ℝ)) {l : ν}
    (hl : ¬ ∃ z : ℤ, (∑ i, A i l) = (z : ℝ)) :
    ∃ j : ν, j ≠ l ∧ ¬ ∃ z : ℤ, (∑ i, A i j) = (z : ℝ) := by
  classical
  by_contra hall
  push Not at hall
  rw [Finset.sum_comm (f := fun i j ↦ A i j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hsum
  choose f hf using fun j : {j : ν // j ∈ Finset.univ.erase l} ↦
    hall j.1 (Finset.ne_of_mem_erase j.2)
  let S : ℤ := ∑ j : {j : ν // j ∈ Finset.univ.erase l}, f j
  have hrest : ∑ j ∈ Finset.univ.erase l, ∑ i, A i j = (S : ℝ) := by
    rw [← Finset.sum_attach (Finset.univ.erase l) (fun j ↦ ∑ i, A i j), Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hf j
  rw [hrest] at hsum
  refine hl ⟨k - S, ?_⟩
  push_cast
  linarith

/-- If the total entry sum `∑ i, ∑ j, A i j` is an integer `k` and row `i₀` has non-integral
row sum, then there exists another row `i ≠ i₀` whose row sum is also non-integral. -/
theorem exists_other_row_not_int_cast_of_entry_sum_int {μ ν : Type*} [Fintype μ] [Fintype ν]
    {A : Matrix μ ν ℝ} {k : ℤ} (hsum : ∑ i, ∑ j, A i j = (k : ℝ)) {i₀ : μ}
    (hi₀ : ¬ ∃ z : ℤ, (∑ j, A i₀ j) = (z : ℝ)) :
    ∃ i : μ, i ≠ i₀ ∧ ¬ ∃ z : ℤ, (∑ j, A i j) = (z : ℝ) := by
  have hsumT : ∑ j, ∑ i, Aᵀ j i = (k : ℝ) := by
    simp only [Matrix.transpose_apply]
    rw [Finset.sum_comm (f := fun j i ↦ A i j)]
    exact hsum
  exact exists_other_col_not_int_cast_of_entry_sum_int (A := Aᵀ) hsumT hi₀

/-- A row vertex `Sum.inl i` has a unique neighbor in `SimpleGraph.bipartiteOfRel r` if and only
if there is a unique column `j` satisfying `r i j`. -/
theorem existsUnique_adj_bipartiteOfRel_inl_iff {μ ν : Type*} {r : μ → ν → Prop} (i : μ) :
    (∃! w : μ ⊕ ν, (SimpleGraph.bipartiteOfRel r).Adj (.inl i) w) ↔ ∃! j : ν, r i j := by
  constructor
  · rintro ⟨w, hadj, hw⟩
    cases w with
    | inl i' => exact False.elim ((SimpleGraph.bipartiteOfRel_adj_inl_inl r i i').mp hadj)
    | inr j =>
      refine ⟨j, (SimpleGraph.bipartiteOfRel_adj_inl_inr r i j).mp hadj, fun j' hj' ↦ ?_⟩
      exact Sum.inr.inj (hw (.inr j') ((SimpleGraph.bipartiteOfRel_adj_inl_inr r i j').mpr hj'))
  · rintro ⟨j, hij, hj⟩
    refine ⟨.inr j, (SimpleGraph.bipartiteOfRel_adj_inl_inr r i j).mpr hij, fun w hadj ↦ ?_⟩
    cases w with
    | inl i' => exact False.elim ((SimpleGraph.bipartiteOfRel_adj_inl_inl r i i').mp hadj)
    | inr j' =>
      exact congrArg Sum.inr (hj j' ((SimpleGraph.bipartiteOfRel_adj_inl_inr r i j').mp hadj))

/-- A column vertex `Sum.inr j` has a unique neighbor in `SimpleGraph.bipartiteOfRel r` if and
only if there is a unique row `i` satisfying `r i j`. -/
theorem existsUnique_adj_bipartiteOfRel_inr_iff {μ ν : Type*} {r : μ → ν → Prop} (j : ν) :
    (∃! w : μ ⊕ ν, (SimpleGraph.bipartiteOfRel r).Adj (.inr j) w) ↔ ∃! i : μ, r i j := by
  constructor
  · rintro ⟨w, hadj, hw⟩
    cases w with
    | inr j' => exact False.elim ((SimpleGraph.bipartiteOfRel_adj_inr_inr r j j').mp hadj)
    | inl i =>
      refine ⟨i, (SimpleGraph.bipartiteOfRel_adj_inr_inl r j i).mp hadj, fun i' hi' ↦ ?_⟩
      exact Sum.inl.inj (hw (.inl i') ((SimpleGraph.bipartiteOfRel_adj_inr_inl r j i').mpr hi'))
  · rintro ⟨i, hij, hi⟩
    refine ⟨.inl i, (SimpleGraph.bipartiteOfRel_adj_inr_inl r j i).mpr hij, fun w hadj ↦ ?_⟩
    cases w with
    | inr j' => exact False.elim ((SimpleGraph.bipartiteOfRel_adj_inr_inr r j j').mp hadj)
    | inl i' =>
      exact congrArg Sum.inl (hi i' ((SimpleGraph.bipartiteOfRel_adj_inr_inl r j i').mp hadj))

end IntegralitySlack

/-! ### Alternating walk perturbation matrices -/

section WalkPerturbation

/-- Elementary `μ × ν` indicator matrix of an unordered pair of bipartite vertices `u, w : μ ⊕ ν`,
equal to `1` at `(i, j)` when `s(Sum.inl i, Sum.inr j) = s(u, w)` and `0` everywhere else. -/
noncomputable def bipartiteEdgeMatrix {μ ν : Type*} (u w : μ ⊕ ν) : Matrix μ ν ℝ :=
  Matrix.of fun i j ↦
    @ite _ (s(Sum.inl i, Sum.inr j) = s(u, w)) (Classical.propDecidable _) 1 0

lemma bipartiteEdgeMatrix_def {μ ν : Type*} (u w : μ ⊕ ν) :
    bipartiteEdgeMatrix u w =
      Matrix.of fun i j ↦
        @ite _ (s(Sum.inl i, Sum.inr j) = s(u, w)) (Classical.propDecidable _) 1 0 := rfl

/-- `Matrix.bipartiteEdgeMatrix` is symmetric in its two vertex arguments. -/
theorem bipartiteEdgeMatrix_symm {μ ν : Type*} (u w : μ ⊕ ν) :
    bipartiteEdgeMatrix u w = bipartiteEdgeMatrix w u := by
  ext i j
  simp only [bipartiteEdgeMatrix_def, of_apply]
  congr 1
  exact propext ⟨fun h ↦ h.trans Sym2.eq_swap, fun h ↦ h.trans Sym2.eq_swap⟩

@[simp, grind =]
theorem bipartiteEdgeMatrix_inl_inl {μ ν : Type*} (i i' : μ) :
    bipartiteEdgeMatrix (.inl i) (.inl i' : μ ⊕ ν) = 0 := by
  ext a b
  simp [bipartiteEdgeMatrix_def]

@[simp, grind =]
theorem bipartiteEdgeMatrix_inr_inr {μ ν : Type*} (j j' : ν) :
    bipartiteEdgeMatrix (.inr j : μ ⊕ ν) (.inr j') = 0 := by
  ext a b
  simp [bipartiteEdgeMatrix_def]

private lemma bipartiteEdgeMatrix_apply_eq_one_of_sym2_eq {μ ν : Type*} {u w : μ ⊕ ν}
    {i : μ} {j : ν} (he : s(Sum.inl i, Sum.inr j) = s(u, w)) :
    bipartiteEdgeMatrix u w i j = 1 := by
  simp [bipartiteEdgeMatrix_def, he]

private lemma bipartiteEdgeMatrix_apply_eq_zero_of_sym2_ne {μ ν : Type*} {u w : μ ⊕ ν}
    {i : μ} {j : ν} (hne : s(Sum.inl i, Sum.inr j) ≠ s(u, w)) :
    bipartiteEdgeMatrix u w i j = 0 := by
  simp [bipartiteEdgeMatrix_def, hne]

@[simp]
theorem bipartiteEdgeMatrix_inl_inr_self {μ ν : Type*} (i : μ) (j : ν) :
    bipartiteEdgeMatrix (.inl i) (.inr j) i j = 1 :=
  bipartiteEdgeMatrix_apply_eq_one_of_sym2_eq rfl

@[simp]
theorem bipartiteEdgeMatrix_inr_inl_self {μ ν : Type*} (j : ν) (i : μ) :
    bipartiteEdgeMatrix (.inr j) (.inl i) i j = 1 :=
  bipartiteEdgeMatrix_apply_eq_one_of_sym2_eq Sym2.eq_swap

private lemma bipartiteEdgeMatrix_inl_inr_apply {μ ν : Type*} (i₀ i : μ) (j₀ j : ν) :
    bipartiteEdgeMatrix (.inl i₀) (.inr j₀) i j =
      @ite _ (i = i₀ ∧ j = j₀) (Classical.propDecidable _) 1 0 := by
  have hiff : s(Sum.inl i, Sum.inr j) = s(Sum.inl i₀, Sum.inr j₀) ↔ i = i₀ ∧ j = j₀ := by
    simp
  by_cases h : i = i₀ ∧ j = j₀
  · rw [bipartiteEdgeMatrix_apply_eq_one_of_sym2_eq (hiff.mpr h)]
    simp [h]
  · rw [bipartiteEdgeMatrix_apply_eq_zero_of_sym2_ne (mt hiff.mp h)]
    simp [h]

private lemma bipartiteLineSum_bipartiteEdgeMatrix_of_adj {μ ν : Type*} [Fintype μ] [Fintype ν]
    {r : μ → ν → Prop} {u w : μ ⊕ ν} (hadj : (SimpleGraph.bipartiteOfRel r).Adj u w)
    (z : μ ⊕ ν) :
    bipartiteLineSum (bipartiteEdgeMatrix u w) z =
      (@ite _ (z = u) (Classical.propDecidable _) 1 0) +
        (@ite _ (z = w) (Classical.propDecidable _) 1 0) := by
  classical
  rcases (SimpleGraph.bipartiteOfRel_adj r u w).mp hadj with
    ⟨i₀, j₀, rfl, rfl, _⟩ | ⟨i₀, j₀, rfl, rfl, _⟩
  · cases z with
    | inl i =>
      simp only [bipartiteLineSum_inl, bipartiteEdgeMatrix_inl_inr_apply, Sum.inl.injEq,
        reduceCtorEq, ite_false, add_zero]
      by_cases hi : i = i₀ <;> simp [hi]
    | inr j =>
      simp only [bipartiteLineSum_inr, bipartiteEdgeMatrix_inl_inr_apply, reduceCtorEq,
        ite_false, zero_add, Sum.inr.injEq]
      by_cases hj : j = j₀ <;> simp [hj]
  · rw [bipartiteEdgeMatrix_symm]
    cases z with
    | inl i =>
      simp only [bipartiteLineSum_inl, bipartiteEdgeMatrix_inl_inr_apply, reduceCtorEq,
        ite_false, zero_add, Sum.inl.injEq]
      by_cases hi : i = i₀ <;> simp [hi]
    | inr j =>
      simp only [bipartiteLineSum_inr, bipartiteEdgeMatrix_inl_inr_apply, Sum.inr.injEq,
        reduceCtorEq, ite_false, add_zero]
      by_cases hj : j = j₀ <;> simp [hj]

private lemma sum_bipartiteEdgeMatrix_of_adj {μ ν : Type*} [Fintype μ] [Fintype ν]
    {r : μ → ν → Prop} {u w : μ ⊕ ν} (hadj : (SimpleGraph.bipartiteOfRel r).Adj u w) :
    ∑ i, ∑ j, bipartiteEdgeMatrix u w i j = 1 := by
  classical
  have hsum :
      ∑ i, ∑ j, bipartiteEdgeMatrix u w i j =
        ∑ i, bipartiteLineSum (bipartiteEdgeMatrix u w) (.inl i) := rfl
  rw [hsum]
  rcases (SimpleGraph.bipartiteOfRel_adj r u w).mp hadj with
    ⟨i₀, j₀, rfl, rfl, _⟩ | ⟨i₀, j₀, rfl, rfl, _⟩
  · simp_rw [bipartiteLineSum_bipartiteEdgeMatrix_of_adj hadj]
    simp
  · simp_rw [bipartiteLineSum_bipartiteEdgeMatrix_of_adj hadj]
    simp

/-- Alternating `±s` perturbation matrix along a walk `p` in `SimpleGraph.bipartiteOfRel r`,
adding `+s, -s, +s, …` on successive edges of `p` (`0` on the empty walk). -/
noncomputable def walkPerturbation {μ ν : Type*} {r : μ → ν → Prop} :
    {u v : μ ⊕ ν} → (SimpleGraph.bipartiteOfRel r).Walk u v → ℝ → Matrix μ ν ℝ
  | _, _, .nil, _ => 0
  | u, _, @SimpleGraph.Walk.cons _ _ _ w _ _ q, s =>
    s • bipartiteEdgeMatrix u w + walkPerturbation q (-s)

@[simp, grind =]
theorem walkPerturbation_nil {μ ν : Type*} {r : μ → ν → Prop} (u : μ ⊕ ν) (s : ℝ) :
    walkPerturbation (.nil : (SimpleGraph.bipartiteOfRel r).Walk u u) s = 0 := rfl

@[simp, grind =]
theorem walkPerturbation_cons {μ ν : Type*} {r : μ → ν → Prop} {u w v : μ ⊕ ν}
    (hadj : (SimpleGraph.bipartiteOfRel r).Adj u w)
    (q : (SimpleGraph.bipartiteOfRel r).Walk w v) (s : ℝ) :
    walkPerturbation (.cons hadj q) s =
      s • bipartiteEdgeMatrix u w + walkPerturbation q (-s) := rfl

@[simp]
theorem walkPerturbation_copy {μ ν : Type*} {r : μ → ν → Prop} {u v u' v' : μ ⊕ ν}
    (p : (SimpleGraph.bipartiteOfRel r).Walk u v) (hu : u = u') (hv : v = v') (s : ℝ) :
    walkPerturbation (p.copy hu hv) s = walkPerturbation p s := by
  subst hu hv; rfl

/-- Scaling the initial weight of `Matrix.walkPerturbation` scales the resulting matrix. -/
theorem walkPerturbation_mul_left {μ ν : Type*} {r : μ → ν → Prop} {u v : μ ⊕ ν}
    (p : (SimpleGraph.bipartiteOfRel r).Walk u v) (c s : ℝ) :
    walkPerturbation p (c * s) = c • walkPerturbation p s := by
  induction p generalizing s with
  | nil => simp
  | @cons u w v hadj q ih =>
    rw [walkPerturbation_cons, walkPerturbation_cons, mul_smul, ← mul_neg, ih (-s), smul_add]

/-- Negating the weight of `Matrix.walkPerturbation` negates the resulting matrix. -/
theorem walkPerturbation_neg {μ ν : Type*} {r : μ → ν → Prop} {u v : μ ⊕ ν}
    (p : (SimpleGraph.bipartiteOfRel r).Walk u v) (s : ℝ) :
    walkPerturbation p (-s) = -walkPerturbation p s := by
  simpa using walkPerturbation_mul_left p (-1) s

@[simp]
theorem walkPerturbation_zero_right {μ ν : Type*} {r : μ → ν → Prop} {u v : μ ⊕ ν}
    (p : (SimpleGraph.bipartiteOfRel r).Walk u v) :
    walkPerturbation p 0 = 0 := by
  simpa using walkPerturbation_mul_left p 0 1

/-- `Matrix.walkPerturbation` on an appended walk splits with sign `(-1) ^ p.length` on the
suffix walk. -/
theorem walkPerturbation_append {μ ν : Type*} {r : μ → ν → Prop} {u v w : μ ⊕ ν}
    (p : (SimpleGraph.bipartiteOfRel r).Walk u v)
    (q : (SimpleGraph.bipartiteOfRel r).Walk v w) (s : ℝ) :
    walkPerturbation (p.append q) s =
      walkPerturbation p s + walkPerturbation q (s * (-1 : ℝ) ^ p.length) := by
  induction p generalizing s with
  | nil => simp
  | @cons u u' v hadj p' ih =>
    have hsign : (-s) * (-1 : ℝ) ^ p'.length = s * ((-1 : ℝ) ^ p'.length * -1) := by ring
    rw [SimpleGraph.Walk.cons_append, walkPerturbation_cons, walkPerturbation_cons, ih q (-s),
      SimpleGraph.Walk.length_cons, pow_succ, hsign, add_assoc]

/-- Entry `(i, j)` of `Matrix.walkPerturbation p s` vanishes whenever the edge
`s(Sum.inl i, Sum.inr j)` does not appear in `p.edges`. -/
theorem walkPerturbation_apply_eq_zero_of_notMem_edges {μ ν : Type*} {r : μ → ν → Prop}
    {u v : μ ⊕ ν} (p : (SimpleGraph.bipartiteOfRel r).Walk u v) (s : ℝ) {i : μ} {j : ν}
    (hmem : s(Sum.inl i, Sum.inr j) ∉ p.edges) :
    walkPerturbation p s i j = 0 := by
  induction p generalizing s with
  | nil => simp
  | @cons u w v hadj q ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hmem
    rw [walkPerturbation_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      bipartiteEdgeMatrix_apply_eq_zero_of_sym2_ne hmem.1, mul_zero, zero_add, ih (-s) hmem.2]

/-- Entry `(i, j)` of `Matrix.walkPerturbation p s` vanishes outside the relation `r`. -/
theorem walkPerturbation_apply_eq_zero_of_not_rel {μ ν : Type*} {r : μ → ν → Prop}
    {u v : μ ⊕ ν} (p : (SimpleGraph.bipartiteOfRel r).Walk u v) (s : ℝ) {i : μ} {j : ν}
    (hnr : ¬ r i j) :
    walkPerturbation p s i j = 0 := by
  refine walkPerturbation_apply_eq_zero_of_notMem_edges p s fun hmem ↦ hnr ?_
  exact (SimpleGraph.bipartiteOfRel_adj_inl_inr r i j).mp (p.adj_of_mem_edges hmem)

/-- Entry `(i, j)` of `Matrix.walkPerturbation p s` vanishes whenever `Sum.inl i` does not lie
in `p.support`. -/
theorem walkPerturbation_apply_eq_zero_of_inl_notMem_support {μ ν : Type*} {r : μ → ν → Prop}
    {u v : μ ⊕ ν} (p : (SimpleGraph.bipartiteOfRel r).Walk u v) (s : ℝ) {i : μ}
    (hi : Sum.inl i ∉ p.support) (j : ν) :
    walkPerturbation p s i j = 0 :=
  walkPerturbation_apply_eq_zero_of_notMem_edges p s fun hmem ↦
    hi (p.fst_mem_support_of_mem_edges hmem)

/-- Entry `(i, j)` of `Matrix.walkPerturbation p s` vanishes whenever `Sum.inr j` does not lie
in `p.support`. -/
theorem walkPerturbation_apply_eq_zero_of_inr_notMem_support {μ ν : Type*} {r : μ → ν → Prop}
    {u v : μ ⊕ ν} (p : (SimpleGraph.bipartiteOfRel r).Walk u v) (s : ℝ) (i : μ) {j : ν}
    (hj : Sum.inr j ∉ p.support) :
    walkPerturbation p s i j = 0 :=
  walkPerturbation_apply_eq_zero_of_notMem_edges p s fun hmem ↦
    hj (p.snd_mem_support_of_mem_edges hmem)

/-- A walk in `SimpleGraph.bipartiteOfRel r` has even length if and only if its endpoints lie on
the same side of `μ ⊕ ν`. -/
theorem bipartiteOfRel_walk_even_iff {μ ν : Type*} {r : μ → ν → Prop} {u v : μ ⊕ ν}
    (p : (SimpleGraph.bipartiteOfRel r).Walk u v) :
    Even p.length ↔ u.isLeft = v.isLeft := by
  induction p with
  | nil => simp
  | @cons u w v hadj q ih =>
    have hflip : w.isLeft = !u.isLeft := by
      rcases (SimpleGraph.bipartiteOfRel_adj r u w).mp hadj with
        ⟨_, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl, _⟩ <;> rfl
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ih, hflip]
    cases u.isLeft <;> cases v.isLeft <;> simp

/-- A walk in `SimpleGraph.bipartiteOfRel r` has odd length if and only if its endpoints lie on
opposite sides of `μ ⊕ ν`. -/
theorem bipartiteOfRel_walk_odd_iff {μ ν : Type*} {r : μ → ν → Prop} {u v : μ ⊕ ν}
    (p : (SimpleGraph.bipartiteOfRel r).Walk u v) :
    Odd p.length ↔ u.isLeft ≠ v.isLeft := by
  rw [← Nat.not_even_iff_odd, bipartiteOfRel_walk_even_iff, ne_eq]

/-- Telescoping formula for every row or column sum of `Matrix.walkPerturbation p s`: internal
steps cancel in pairs, leaving only endpoint contributions at `u` and `v`. -/
theorem bipartiteLineSum_walkPerturbation {μ ν : Type*} [Fintype μ] [Fintype ν]
    {r : μ → ν → Prop} {u v : μ ⊕ ν} (p : (SimpleGraph.bipartiteOfRel r).Walk u v)
    (s : ℝ) (z : μ ⊕ ν) :
    bipartiteLineSum (walkPerturbation p s) z =
      (@ite _ (z = u) (Classical.propDecidable _) s 0) -
        (@ite _ (z = v) (Classical.propDecidable _) (s * (-1 : ℝ) ^ p.length) 0) := by
  classical
  induction p generalizing s with
  | nil =>
    rw [walkPerturbation_nil, bipartiteLineSum_zero, SimpleGraph.Walk.length_nil,
      pow_zero, mul_one, sub_self]
  | @cons u w v hadj q ih =>
    rw [walkPerturbation_cons, bipartiteLineSum_add, bipartiteLineSum_smul,
      bipartiteLineSum_bipartiteEdgeMatrix_of_adj hadj z, ih (-s),
      SimpleGraph.Walk.length_cons, pow_succ]
    split_ifs <;> ring

/-- At any vertex `z` distinct from both endpoints `u` and `v`, the line sum of
`Matrix.walkPerturbation p s` is zero. -/
theorem bipartiteLineSum_walkPerturbation_of_ne {μ ν : Type*} [Fintype μ] [Fintype ν]
    {r : μ → ν → Prop} {u v : μ ⊕ ν} (p : (SimpleGraph.bipartiteOfRel r).Walk u v)
    (s : ℝ) {z : μ ⊕ ν} (hzu : z ≠ u) (hzv : z ≠ v) :
    bipartiteLineSum (walkPerturbation p s) z = 0 := by
  simp [bipartiteLineSum_walkPerturbation, hzu, hzv]

/-- For an open walk (`u ≠ v`), the line sum of `Matrix.walkPerturbation p s` at its starting
vertex `u` equals `s`. -/
theorem bipartiteLineSum_walkPerturbation_start {μ ν : Type*} [Fintype μ] [Fintype ν]
    {r : μ → ν → Prop} {u v : μ ⊕ ν} (p : (SimpleGraph.bipartiteOfRel r).Walk u v)
    (s : ℝ) (huv : u ≠ v) :
    bipartiteLineSum (walkPerturbation p s) u = s := by
  simp [bipartiteLineSum_walkPerturbation, huv]

/-- For an open walk (`u ≠ v`), the line sum of `Matrix.walkPerturbation p s` at its ending
vertex `v` equals `-(s * (-1) ^ p.length)` (`-s` for even length, `s` for odd length). -/
theorem bipartiteLineSum_walkPerturbation_end {μ ν : Type*} [Fintype μ] [Fintype ν]
    {r : μ → ν → Prop} {u v : μ ⊕ ν} (p : (SimpleGraph.bipartiteOfRel r).Walk u v)
    (s : ℝ) (huv : u ≠ v) :
    bipartiteLineSum (walkPerturbation p s) v = -(s * (-1 : ℝ) ^ p.length) := by
  simp [bipartiteLineSum_walkPerturbation, huv.symm]

/-- On an even-length walk with `u = v`, every row and column sum of
`Matrix.walkPerturbation p s` vanishes. -/
theorem bipartiteLineSum_walkPerturbation_closed_even {μ ν : Type*} [Fintype μ] [Fintype ν]
    {r : μ → ν → Prop} {u v : μ ⊕ ν} (p : (SimpleGraph.bipartiteOfRel r).Walk u v)
    (s : ℝ) (huv : u = v) (heven : Even p.length) (z : μ ⊕ ν) :
    bipartiteLineSum (walkPerturbation p s) z = 0 := by
  subst huv
  rw [bipartiteLineSum_walkPerturbation, heven.neg_one_pow, mul_one, sub_self]

/-- Every closed walk in `SimpleGraph.bipartiteOfRel r` has even length, so all row and column
sums of `Matrix.walkPerturbation p s` vanish. -/
@[simp]
theorem bipartiteLineSum_walkPerturbation_closed {μ ν : Type*} [Fintype μ] [Fintype ν]
    {r : μ → ν → Prop} {u : μ ⊕ ν} (p : (SimpleGraph.bipartiteOfRel r).Walk u u)
    (s : ℝ) (z : μ ⊕ ν) :
    bipartiteLineSum (walkPerturbation p s) z = 0 :=
  bipartiteLineSum_walkPerturbation_closed_even p s rfl
    ((bipartiteOfRel_walk_even_iff p).mpr rfl) z

/-- The total sum of entries of `Matrix.walkPerturbation p s` is `0` when `p.length` is even and
`s` when `p.length` is odd. -/
theorem sum_walkPerturbation {μ ν : Type*} [Fintype μ] [Fintype ν] {r : μ → ν → Prop}
    {u v : μ ⊕ ν} (p : (SimpleGraph.bipartiteOfRel r).Walk u v) (s : ℝ) :
    ∑ i, ∑ j, walkPerturbation p s i j = if Even p.length then 0 else s := by
  induction p generalizing s with
  | nil => simp
  | @cons u w v hadj q ih =>
    have hstep :
        (∑ i, ∑ j, walkPerturbation (.cons hadj q) s i j) =
          s * (∑ i, ∑ j, bipartiteEdgeMatrix u w i j) +
            ∑ i, ∑ j, walkPerturbation q (-s) i j := by
      simp only [walkPerturbation_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hstep, sum_bipartiteEdgeMatrix_of_adj hadj, mul_one, ih (-s),
      SimpleGraph.Walk.length_cons]
    by_cases hq : Even q.length <;> simp [Nat.even_add_one, hq]

/-- On an even-length walk, the total entry sum of `Matrix.walkPerturbation p s` is zero. -/
theorem sum_walkPerturbation_of_even {μ ν : Type*} [Fintype μ] [Fintype ν]
    {r : μ → ν → Prop} {u v : μ ⊕ ν} {p : (SimpleGraph.bipartiteOfRel r).Walk u v}
    (heven : Even p.length) (s : ℝ) :
    ∑ i, ∑ j, walkPerturbation p s i j = 0 := by
  simp [sum_walkPerturbation, heven]

/-- On an odd-length walk, the total entry sum of `Matrix.walkPerturbation p s` equals `s`. -/
theorem sum_walkPerturbation_of_odd {μ ν : Type*} [Fintype μ] [Fintype ν]
    {r : μ → ν → Prop} {u v : μ ⊕ ν} {p : (SimpleGraph.bipartiteOfRel r).Walk u v}
    (hodd : Odd p.length) (s : ℝ) :
    ∑ i, ∑ j, walkPerturbation p s i j = s := by
  simp [sum_walkPerturbation, Nat.not_even_iff_odd.mpr hodd]

/-- Along any trail `p` (a walk without repeated edges) with unit-sign weight `s ∈ {1, -1}`,
every entry of `Matrix.walkPerturbation p s` belongs to `{-1, 0, 1}`. -/
theorem walkPerturbation_mem_sign_of_isTrail {μ ν : Type*} {r : μ → ν → Prop} {u v : μ ⊕ ν}
    {p : (SimpleGraph.bipartiteOfRel r).Walk u v} (htrail : p.IsTrail) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (i : μ) (j : ν) :
    walkPerturbation p s i j = -1 ∨ walkPerturbation p s i j = 0 ∨
      walkPerturbation p s i j = 1 := by
  classical
  induction p generalizing s with
  | nil => exact Or.inr (Or.inl (by simp))
  | @cons u w v hadj q ih =>
    rw [SimpleGraph.Walk.isTrail_cons] at htrail
    have hs_neg : -s = 1 ∨ -s = -1 := by
      rcases hs with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (by ring)
    by_cases he : s(Sum.inl i, Sum.inr j) = s(u, w)
    · have hq0 : walkPerturbation q (-s) i j = 0 :=
        walkPerturbation_apply_eq_zero_of_notMem_edges q (-s) (he ▸ htrail.2)
      rw [walkPerturbation_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        bipartiteEdgeMatrix_apply_eq_one_of_sym2_eq he, mul_one, hq0, add_zero]
      rcases hs with rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
    · rw [walkPerturbation_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        bipartiteEdgeMatrix_apply_eq_zero_of_sym2_ne he, mul_zero, zero_add]
      exact ih htrail.1 hs_neg

/-- On any non-empty trail `p` with nonzero weight `s ≠ 0`, the perturbation matrix
`Matrix.walkPerturbation p s` is nonzero. -/
theorem walkPerturbation_ne_zero_of_isTrail {μ ν : Type*} {r : μ → ν → Prop} {u v : μ ⊕ ν}
    {p : (SimpleGraph.bipartiteOfRel r).Walk u v} (htrail : p.IsTrail) (hnil : ¬ p.Nil)
    {s : ℝ} (hs : s ≠ 0) :
    walkPerturbation p s ≠ 0 := by
  cases p with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hnil
  | @cons u w v hadj q =>
    rw [SimpleGraph.Walk.isTrail_cons] at htrail
    rcases (SimpleGraph.bipartiteOfRel_adj r u w).mp hadj with
      ⟨i, j, rfl, rfl, _⟩ | ⟨i, j, rfl, rfl, _⟩
    · intro hzero
      have hentry := congrFun (congrFun hzero i) j
      rw [walkPerturbation_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        bipartiteEdgeMatrix_inl_inr_self, mul_one,
        walkPerturbation_apply_eq_zero_of_notMem_edges q (-s) htrail.2, add_zero,
        Matrix.zero_apply] at hentry
      exact hs hentry
    · intro hzero
      have hentry := congrFun (congrFun hzero i) j
      have hnotMem : s(Sum.inl i, Sum.inr j) ∉ q.edges := Sym2.eq_swap ▸ htrail.2
      rw [walkPerturbation_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        bipartiteEdgeMatrix_inr_inl_self, mul_one,
        walkPerturbation_apply_eq_zero_of_notMem_edges q (-s) hnotMem, add_zero,
        Matrix.zero_apply] at hentry
      exact hs hentry

end WalkPerturbation

/-! ### Unit-box open-segment perturbations, cycles, and leaf-to-leaf paths -/

section PerturbationAndForest

/-- If a finite matrix `A` has entries in `[0, 1]` and a nonzero matrix `N` vanishes on all
integral (`0` or `1`) entries of `A`, then for every `δ > 0` there exists `0 < ε < δ` such that
`A + ε • N` and `A - ε • N` are distinct `[0, 1]`-valued matrices whose open segment contains
`A`. -/
theorem exists_eps_unitBox_openSegment {μ ν : Type*} [Finite μ] [Finite ν]
    {A N : Matrix μ ν ℝ} (h01 : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) (hN0 : N ≠ 0)
    (hsupp : ∀ i j, ¬ (0 < A i j ∧ A i j < 1) → N i j = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
      (∀ i j, 0 ≤ (A + ε • N) i j ∧ (A + ε • N) i j ≤ 1) ∧
      (∀ i j, 0 ≤ (A - ε • N) i j ∧ (A - ε • N) i j ≤ 1) ∧
      A + ε • N ≠ A - ε • N ∧
      A ∈ openSegment ℝ (A + ε • N) (A - ε • N) := by
  classical
  have hfinμ : Fintype μ := Fintype.ofFinite μ
  have hfinν : Fintype ν := Fintype.ofFinite ν
  obtain ⟨i₀, j₀, hNij₀⟩ : ∃ i j, N i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hN0 (Matrix.ext hall)
  have hne_univ : (Finset.univ : Finset (μ × ν)).Nonempty := ⟨(i₀, j₀), Finset.mem_univ _⟩
  let b : μ × ν → ℝ := fun p ↦
    if N p.1 p.2 = 0 then δ else min (A p.1 p.2) (1 - A p.1 p.2) / |N p.1 p.2|
  have hb_pos : ∀ p : μ × ν, 0 < b p := fun p ↦ by
    dsimp only [b]
    split_ifs with hp0
    · exact hδ
    · have hfrac : 0 < A p.1 p.2 ∧ A p.1 p.2 < 1 := by
        by_contra hnot
        exact hp0 (hsupp p.1 p.2 hnot)
      exact div_pos (lt_min hfrac.1 (sub_pos.mpr hfrac.2)) (abs_pos.mpr hp0)
  let m : ℝ := min δ (Finset.univ.inf' hne_univ b)
  have hm_pos : 0 < m :=
    lt_min hδ ((Finset.lt_inf'_iff hne_univ).mpr fun p _ ↦ hb_pos p)
  let ε : ℝ := m / 2
  have hε_pos : 0 < ε := half_pos hm_pos
  have hε_lt_m : ε < m := half_lt_self hm_pos
  have hε_lt_δ : ε < δ := hε_lt_m.trans_le (min_le_left _ _)
  have hbound : ∀ i j, ε * |N i j| ≤ A i j ∧ ε * |N i j| ≤ 1 - A i j := fun i j ↦ by
    by_cases hzero : N i j = 0
    · simp only [hzero, abs_zero, mul_zero]
      exact ⟨(h01 i j).1, sub_nonneg.mpr (h01 i j).2⟩
    · have hle_b : ε ≤ b (i, j) :=
        hε_lt_m.le.trans ((min_le_right _ _).trans (Finset.inf'_le b (Finset.mem_univ (i, j))))
      have hb_eq : b (i, j) = min (A i j) (1 - A i j) / |N i j| := by simp [b, hzero]
      rw [hb_eq, le_div_iff₀ (abs_pos.mpr hzero), le_min_iff] at hle_b
      exact hle_b
  have habs : ∀ i j, -(ε * |N i j|) ≤ ε * N i j ∧ ε * N i j ≤ ε * |N i j| := fun i j ↦ by
    rw [← abs_le, abs_mul, abs_of_pos hε_pos]
  refine ⟨ε, hε_pos, hε_lt_δ, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hb1 := hbound i j
    have ha1 := habs i j
    exact ⟨by linarith, by linarith⟩
  · intro i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hb1 := hbound i j
    have ha1 := habs i j
    exact ⟨by linarith, by linarith⟩
  · intro heq
    have hentry := congrFun (congrFun heq i₀) j₀
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hentry
    have hmul : ε * N i₀ j₀ = 0 := by linarith
    exact (mul_ne_zero hε_pos.ne' hNij₀) hmul
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- If `A` has entries in `[0, 1]` and its bipartite graph of strictly fractional entries
`0 < A i j ∧ A i j < 1` is not acyclic, then `A` lies in the open segment between two distinct
`[0, 1]`-valued matrices `E₁` and `E₂` with identical row sums, column sums, and total entry
sum. -/
theorem exists_cycle_perturbation_of_not_isAcyclic {μ ν : Type*} [Fintype μ] [Fintype ν]
    {A : Matrix μ ν ℝ} (h01 : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    (hnot : ¬ (SimpleGraph.bipartiteOfRel (fun i j ↦ 0 < A i j ∧ A i j < 1)).IsAcyclic) :
    ∃ E₁ E₂ : Matrix μ ν ℝ,
      E₁ ≠ E₂ ∧
      A ∈ openSegment ℝ E₁ E₂ ∧
      (∀ i j, 0 ≤ E₁ i j ∧ E₁ i j ≤ 1) ∧
      (∀ i j, 0 ≤ E₂ i j ∧ E₂ i j ≤ 1) ∧
      (∀ i, ∑ j, E₁ i j = ∑ j, A i j) ∧
      (∀ i, ∑ j, E₂ i j = ∑ j, A i j) ∧
      (∀ j, ∑ i, E₁ i j = ∑ i, A i j) ∧
      (∀ j, ∑ i, E₂ i j = ∑ i, A i j) ∧
      ∑ i, ∑ j, E₁ i j = ∑ i, ∑ j, A i j ∧
      ∑ i, ∑ j, E₂ i j = ∑ i, ∑ j, A i j := by
  obtain ⟨u, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnot
  let N : Matrix μ ν ℝ := walkPerturbation c 1
  have hN0 : N ≠ 0 := walkPerturbation_ne_zero_of_isTrail hc.isTrail hc.not_nil one_ne_zero
  have hsupp : ∀ i j, ¬ (0 < A i j ∧ A i j < 1) → N i j = 0 := fun i j hnr ↦
    walkPerturbation_apply_eq_zero_of_not_rel c 1 hnr
  obtain ⟨ε, _, _, hE₁, hE₂, hne, hseg⟩ :=
    exists_eps_unitBox_openSegment h01 hN0 hsupp zero_lt_one
  have hline₁ : ∀ z, bipartiteLineSum (A + ε • N) z = bipartiteLineSum A z := fun z ↦ by
    rw [bipartiteLineSum_add, bipartiteLineSum_smul,
      bipartiteLineSum_walkPerturbation_closed, mul_zero, add_zero]
  have hline₂ : ∀ z, bipartiteLineSum (A - ε • N) z = bipartiteLineSum A z := fun z ↦ by
    rw [bipartiteLineSum_sub, bipartiteLineSum_smul,
      bipartiteLineSum_walkPerturbation_closed, mul_zero, sub_zero]
  refine ⟨A + ε • N, A - ε • N, hne, hseg, hE₁, hE₂,
    fun i ↦ hline₁ (.inl i), fun i ↦ hline₂ (.inl i),
    fun j ↦ hline₁ (.inr j), fun j ↦ hline₂ (.inr j), ?_, ?_⟩
  · exact Finset.sum_congr rfl fun i _ ↦ hline₁ (.inl i)
  · exact Finset.sum_congr rfl fun i _ ↦ hline₂ (.inl i)

private lemma isPath_length_lt_card {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) :
    p.length < Fintype.card V := by
  classical
  have hcard : p.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support] at hcard
  omega

/-- Every edge `hadj : G.Adj u₀ v₀` in a finite acyclic graph `G` belongs to a connected
component containing a simple path `p : G.Walk u v` between two distinct degree-one leaves `u`
and `v` reachable from `u₀`. -/
theorem exists_leaf_path_of_isAcyclic_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {u₀ v₀ : V} (hadj : G.Adj u₀ v₀) :
    ∃ (u v : V) (p : G.Walk u v),
      u ≠ v ∧
      p.IsPath ∧
      G.Reachable u₀ u ∧
      G.Reachable u₀ v ∧
      (∃! w, G.Adj u w) ∧
      (∃! w, G.Adj v w) := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  let P : ℕ → Prop := fun n ↦
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ G.Reachable u₀ u ∧ p.length = n
  let S : Finset ℕ := (Finset.range (Fintype.card V)).filter P
  have hP1 : P 1 := ⟨u₀, v₀, hadj.toWalk, hadj.isPath_toWalk, .refl u₀, by simp⟩
  have h1_lt : 1 < Fintype.card V := by
    simpa using isPath_length_lt_card hadj.isPath_toWalk
  have h1_mem : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1_lt, hP1⟩
  have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
  let n₀ : ℕ := S.max' hS_ne
  have h1_le : 1 ≤ n₀ := Finset.le_max' S 1 h1_mem
  obtain ⟨u, v, p, hp, hreach_u, hlen⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  change p.length = n₀ at hlen
  have hnil : ¬ p.Nil := by
    rintro ⟨⟩
    rw [SimpleGraph.Walk.length_nil] at hlen
    omega
  have huv : u ≠ v := hp.nil_iff_eq.not.mp hnil
  refine ⟨u, v, p, huv, hp, hreach_u, hreach_u.trans p.reachable, ?_, ?_⟩
  · refine ⟨p.snd, p.adj_snd hnil, fun w hadj_uw ↦ ?_⟩
    refine hacyc.eq_snd_of_adj_start hp hadj_uw ?_
    by_contra hw_not
    have hq_path : (SimpleGraph.Walk.cons hadj_uw.symm p).IsPath := hp.cons hw_not
    have hq_lt : (SimpleGraph.Walk.cons hadj_uw.symm p).length < Fintype.card V :=
      isPath_length_lt_card hq_path
    have hq_P : P (n₀ + 1) :=
      ⟨w, v, .cons hadj_uw.symm p, hq_path, hreach_u.trans hadj_uw.reachable,
        by simp [hlen]⟩
    have hq_mem : n₀ + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa [hlen] using hq_lt), hq_P⟩
    have hle : n₀ + 1 ≤ n₀ := Finset.le_max' S (n₀ + 1) hq_mem
    omega
  · refine ⟨p.penultimate, (p.adj_penultimate hnil).symm, fun w hadj_vw ↦ ?_⟩
    refine hacyc.eq_penultimate_of_adj_end hp hadj_vw ?_
    by_contra hw_not
    have hq_path : (p.concat hadj_vw).IsPath := hp.concat hw_not hadj_vw
    have hq_lt : (p.concat hadj_vw).length < Fintype.card V :=
      isPath_length_lt_card hq_path
    have hq_P : P (n₀ + 1) :=
      ⟨u, w, p.concat hadj_vw, hq_path, hreach_u, by simp [hlen]⟩
    have hq_mem : n₀ + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa [hlen] using hq_lt), hq_P⟩
    have hle : n₀ + 1 ≤ n₀ := Finset.le_max' S (n₀ + 1) hq_mem
    omega

end PerturbationAndForest

end Papers.arxiv_2404_16791
