module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Patrice Koehl,
"Extreme points of general transportation polytopes", arXiv:2404.16791 (v1),
https://arxiv.org/abs/2404.16791v1. Original paper copyright (c) 2024 Patrice Koehl,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2404_16791.Defs
public import Papers.arxiv_2404_16791.GeneralPolytope

import Mathlib.Tactic.FinCases

/-!
# Fixed-Sum Transportation Polytopes: Extreme Points, Convex Hull, and Specializations

Extreme-point and convex-hull characterizations for fixed-total-sum transportation polytopes
$\mathcal{U}^k(R_{\min}^{\max}, C_{\min}^{\max})$ over arbitrary finite index types, together with
their specializations to square doubly stochastic and permutation matrices, rectangular doubly
substochastic matrices with fixed entry sum and rank-$k$ partial permutation matrices, formalizing
Section 5 and Section 1 Remarks i and iii of Patrice Koehl,
*"Extreme points of general transportation polytopes"* (`arXiv:2404.16791v1`).

## Main declarations

* Mutable-column discrepancy counterexamples and repaired non-integral column/row mutability:
  `Matrix.counterexample_unique_isMutableCol_fixedSum`,
  `Matrix.counterexample_unique_isMutableCol_case_two`,
  `Matrix.exists_other_isMutableCol_of_not_exists_int_cast`,
  `Matrix.exists_other_isMutableCol_of_existsUnique_isFractionalEntry`,
  `Matrix.exists_other_isMutableRow_of_not_exists_int_cast`,
  `Matrix.exists_other_isMutableRow_of_existsUnique_isFractionalEntry`.
* Extreme points and convex hull of $\mathcal{U}^k(R_{\min}^{\max}, C_{\min}^{\max})$:
  `Matrix.mem_binaryTransportationMatricesFixedSum_of_mem_extremePoints`,
  `Matrix.extremePoints_transportationPolytopeFixedSum`,
  `Matrix.transportationPolytopeFixedSum_eq_convexHull`,
  `Matrix.transportationPolytopes_eq_convexHull_binary`.
* Doubly stochastic, permutation, and rank-$k$ subpermutation specializations:
  `Matrix.transportationPolytopeFixedSum_one_eq_doublyStochastic`,
  `Matrix.binaryTransportationMatricesFixedSum_one_eq_permMatrix`,
  `Matrix.transportationPolytopeFixedSum_zero_one_eq_doublySubstochastic_entrySum`,
  `Matrix.rank_pequiv_toMatrix`,
  `Matrix.binaryTransportationMatricesFixedSum_zero_one_eq_pequiv_rank`,
  `Matrix.doublySubstochastic_entrySum_eq_convexHull_pequiv_rank`.
* Non-degenerate unbalanced rectangular fixed-sum witness:
  `Matrix.exists_unbalanced_rectangular_transportation_witness`.

## Source correspondence

Corresponds to `arXiv:2404.16791v1` (`polytopes.tex`):
* Section 5 (`\label{claim:claim4}`):
  `Matrix.counterexample_unique_isMutableCol_fixedSum`,
  `Matrix.counterexample_unique_isMutableCol_case_two`,
  `Matrix.exists_other_isMutableCol_of_not_exists_int_cast`,
  `Matrix.exists_other_isMutableCol_of_existsUnique_isFractionalEntry`,
  `Matrix.exists_other_isMutableRow_of_not_exists_int_cast`,
  `Matrix.exists_other_isMutableRow_of_existsUnique_isFractionalEntry`.
* Section 5 (`\label{lem:lem7}`) and Section 1 (`\label{th:th2}`):
  `Matrix.mem_binaryTransportationMatricesFixedSum_of_mem_extremePoints`,
  `Matrix.extremePoints_transportationPolytopeFixedSum`,
  `Matrix.transportationPolytopeFixedSum_eq_convexHull`,
  `Matrix.transportationPolytopes_eq_convexHull_binary`.
* Section 1, Remark i ($R_{\min} = R_{\max} = 1_n$, $C_{\min} = C_{\max} = 1_n$, $k = n$):
  `Matrix.transportationPolytopeFixedSum_one_eq_doublyStochastic`,
  `Matrix.binaryTransportationMatricesFixedSum_one_eq_permMatrix`.
* Section 1, Remark iii ($R_{\min} = 0$, $R_{\max} = 1$, $C_{\min} = 0$, $C_{\max} = 1$, fixed $k$):
  `Matrix.transportationPolytopeFixedSum_zero_one_eq_doublySubstochastic_entrySum`,
  `Matrix.rank_pequiv_toMatrix`,
  `Matrix.binaryTransportationMatricesFixedSum_zero_one_eq_pequiv_rank`,
  `Matrix.doublySubstochastic_entrySum_eq_convexHull_pequiv_rank`.

* Note on Section 5 (`\label{claim:claim4}`, `polytopes.tex`, lines 563–570): the standalone claim
  asserts that if $A \in \mathcal{U}^k(R_{\min}^{\max}, C_{\min}^{\max})$ has one mutable column
  ($c_l < CA(l) < C_l$), then it has at least two mutable columns, arguing that $CA(l)$ would
  otherwise make $\sigma(A)$ fractional. When $C_l - c_l \ge 2$, a mutable column can have an
  *integer* sum $CA(l) \in (c_l, C_l)$, so a unique mutable column can occur both with strictly
  positive bounds (`counterexample_unique_isMutableCol_fixedSum`) and in the
  single-fractional-entry regime of `\label{lem:lem7}` Case 2
  (`counterexample_unique_isMutableCol_case_two`). Replacing mere mutability of column $l$ by
  non-integrality of $CA(l)$ — which holds automatically when column $l$ contains a unique
  fractional entry, as at $j_1$ in `\label{lem:lem7}` Case 2 — restores the argument verbatim
  (`exists_other_isMutableCol_of_not_exists_int_cast` and
  `exists_other_isMutableCol_of_existsUnique_isFractionalEntry`), so `\label{lem:lem7}` and
  `\label{th:th2}` hold in full generality without modification.
* Note on Section 1, Remark iii (`polytopes.tex`, line 249): the text writes
  $\mathcal{P}(R_{\min}^{\max}, C_{\min}^{\max})$ (omitting the superscript $k$) for the set of
  subpermutation matrices of rank $k$; this corresponds to $\mathcal{P}^k(0_n^1, 0_m^1)$
  (`binaryTransportationMatricesFixedSum_zero_one_eq_pequiv_rank`).
-/

@[expose] public section

namespace Papers.arxiv_2404_16791

open Matrix

/-! ### 1. Mutable-column statement discrepancy and repaired non-integral line mutability -/

section MutableDiscrepancyAndRepair

/-- Counterexample on `Fin 3 × Fin 2` with strictly positive integer bounds (`rMin = rMax = 1`,
`cMin = ![1, 1]`, `cMax = ![3, 1]`, `k = 3`): there exists a non-binary matrix `A` in
`transportationPolytopeFixedSum k rMin rMax cMin cMax` possessing a unique mutable column (`j = 0`,
with integer column sum `2 ∈ (1, 3)`). -/
theorem counterexample_unique_isMutableCol_fixedSum :
    ∃ (k : ℤ) (rMin rMax : Fin 3 → ℤ) (cMin cMax : Fin 2 → ℤ)
      (A : Matrix (Fin 3) (Fin 2) ℝ),
      (∀ i, 1 ≤ rMin i ∧ rMin i ≤ rMax i) ∧
      (∀ j, 1 ≤ cMin j ∧ cMin j ≤ cMax j) ∧
      0 < k ∧
      A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax ∧
      A ∉ binaryTransportationMatricesFixedSum k rMin rMax cMin cMax ∧
      (∃! j : Fin 2, IsMutableCol cMin cMax A j) := by
  let rMin : Fin 3 → ℤ := ![1, 1, 1]
  let rMax : Fin 3 → ℤ := ![1, 1, 1]
  let cMin : Fin 2 → ℤ := ![1, 1]
  let cMax : Fin 2 → ℤ := ![3, 1]
  let k : ℤ := 3
  let A : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2], ![1, 0]]
  refine ⟨k, rMin, rMax, cMin, cMax, A, ?_, ?_, by norm_num [k], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [rMin, rMax]
  · intro j
    fin_cases j <;> simp [cMin, cMax]
  · rw [mem_transportationPolytopeFixedSum_iff, mem_transportationPolytope_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [A]
    · intro i
      fin_cases i <;> norm_num [A, rMin, rMax, rowSumVec_apply, Fin.sum_univ_two]
    · intro j
      fin_cases j <;> norm_num [A, cMin, cMax, colSumVec_apply, Fin.sum_univ_three]
    · norm_num [A, k, entrySum_def, Fin.sum_univ_three, Fin.sum_univ_two]
  · rw [mem_binaryTransportationMatricesFixedSum_iff, not_and_or]
    right
    rw [isZeroOneValued_iff]
    push Not
    exact ⟨0, 0, by norm_num [A], by norm_num [A]⟩
  · refine ⟨0, ?_, ?_⟩
    · dsimp only
      rw [isMutableCol_iff]
      norm_num [A, cMin, cMax, colSumVec_apply, Fin.sum_univ_three]
    · intro j hj
      fin_cases j
      · rfl
      · rw [isMutableCol_iff] at hj
        norm_num [A, cMin, cMax, colSumVec_apply, Fin.sum_univ_three] at hj

/-- Counterexample on `Fin 3 × Fin 2` (`rMin = ![0, 1, 0]`, `rMax = ![1, 1, 1]`,
`cMin = ![0, 1]`, `cMax = ![2, 1]`, `k = 2`): even when `A` has a line containing a unique
fractional entry (row `0`), `A` can still possess a unique mutable column (`j = 0`). -/
theorem counterexample_unique_isMutableCol_case_two :
    ∃ (k : ℤ) (rMin rMax : Fin 3 → ℤ) (cMin cMax : Fin 2 → ℤ)
      (A : Matrix (Fin 3) (Fin 2) ℝ),
      (∀ i, 0 ≤ rMin i ∧ rMin i ≤ rMax i) ∧
      (∀ j, 0 ≤ cMin j ∧ cMin j ≤ cMax j) ∧
      0 < k ∧
      A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax ∧
      A ∉ binaryTransportationMatricesFixedSum k rMin rMax cMin cMax ∧
      (∃! j : Fin 2, IsFractionalEntry A 0 j) ∧
      (∃! j : Fin 2, IsMutableCol cMin cMax A j) := by
  let rMin : Fin 3 → ℤ := ![0, 1, 0]
  let rMax : Fin 3 → ℤ := ![1, 1, 1]
  let cMin : Fin 2 → ℤ := ![0, 1]
  let cMax : Fin 2 → ℤ := ![2, 1]
  let k : ℤ := 2
  let A : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of ![![1 / 2, 0], ![1 / 2, 1 / 2], ![0, 1 / 2]]
  refine ⟨k, rMin, rMax, cMin, cMax, A, ?_, ?_, by norm_num [k], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [rMin, rMax]
  · intro j
    fin_cases j <;> simp [cMin, cMax]
  · rw [mem_transportationPolytopeFixedSum_iff, mem_transportationPolytope_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [A]
    · intro i
      fin_cases i <;> norm_num [A, rMin, rMax, rowSumVec_apply, Fin.sum_univ_two]
    · intro j
      fin_cases j <;> norm_num [A, cMin, cMax, colSumVec_apply, Fin.sum_univ_three]
    · norm_num [A, k, entrySum_def, Fin.sum_univ_three, Fin.sum_univ_two]
  · rw [mem_binaryTransportationMatricesFixedSum_iff, not_and_or]
    right
    rw [isZeroOneValued_iff]
    push Not
    exact ⟨0, 0, by norm_num [A], by norm_num [A]⟩
  · refine ⟨0, ?_, ?_⟩
    · dsimp only
      rw [isFractionalEntry_iff]
      norm_num [A]
    · intro j hj
      fin_cases j
      · rfl
      · rw [isFractionalEntry_iff] at hj
        norm_num [A] at hj
  · refine ⟨0, ?_, ?_⟩
    · dsimp only
      rw [isMutableCol_iff]
      norm_num [A, cMin, cMax, colSumVec_apply, Fin.sum_univ_three]
    · intro j hj
      fin_cases j
      · rfl
      · rw [isMutableCol_iff] at hj
        norm_num [A, cMin, cMax, colSumVec_apply, Fin.sum_univ_three] at hj

private lemma exists_isFractionalEntry_col_of_not_exists_int_cast {μ ν : Type*} [Fintype μ]
    {A : Matrix μ ν ℝ} (h01 : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) {j : ν}
    (hnot : ¬∃ z : ℤ, colSumVec A j = (z : ℝ)) :
    ∃ i : μ, IsFractionalEntry A i j := by
  classical
  by_contra hno
  push Not at hno
  let S : ℤ := ∑ i : μ, if A i j = 0 then 0 else 1
  refine hnot ⟨S, ?_⟩
  rw [colSumVec_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h0 : A i j = 0
  · simp [h0]
  · have h1 : A i j = 1 := by
      by_contra hne1
      exact hno i ((isFractionalEntry_iff_ne_zero_and_ne_one (h01 i j)).mpr ⟨h0, hne1⟩)
    simp [h1]

section ArbitraryFinite
variable {μ ν : Type*} [Fintype μ] [Fintype ν]

/-- If `A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax` and column `l` has non-integral
column sum `colSumVec A l`, then column `l` is mutable and there exists another column `j ≠ l` whose
column sum is also non-integral and which is therefore also mutable. -/
theorem exists_other_isMutableCol_of_not_exists_int_cast
    {k : ℤ} {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ} {A : Matrix μ ν ℝ}
    (hA : A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax)
    {l : ν} (hl : ¬∃ z : ℤ, colSumVec A l = (z : ℝ)) :
    IsMutableCol cMin cMax A l ∧
      ∃ j : ν, j ≠ l ∧ (¬∃ z : ℤ, colSumVec A j = (z : ℝ)) ∧ IsMutableCol cMin cMax A j := by
  obtain ⟨hAU, hsum⟩ := mem_transportationPolytopeFixedSum_iff.mp hA
  rw [entrySum_def] at hsum
  have hl' : ¬∃ z : ℤ, (∑ i, A i l) = (z : ℝ) := by
    rwa [← colSumVec_apply]
  obtain ⟨j, hjl, hj_not⟩ := exists_other_col_not_int_cast_of_entry_sum_int hsum hl'
  have hj_not' : ¬∃ z : ℤ, colSumVec A j = (z : ℝ) := by
    rwa [colSumVec_apply]
  exact ⟨isMutableCol_of_not_exists_int_cast hAU hl,
    j, hjl, hj_not', isMutableCol_of_not_exists_int_cast hAU hj_not'⟩

/-- If `A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax` and column `l` contains a unique
fractional entry, then column `l` is mutable and there exists a distinct mutable column `j ≠ l`
with non-integral column sum containing at least one fractional entry. -/
theorem exists_other_isMutableCol_of_existsUnique_isFractionalEntry
    {k : ℤ} {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ} {A : Matrix μ ν ℝ}
    (hA : A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax)
    {l : ν} (huniq : ∃! i : μ, IsFractionalEntry A i l) :
    IsMutableCol cMin cMax A l ∧
      ∃ j : ν, j ≠ l ∧ (¬∃ z : ℤ, colSumVec A j = (z : ℝ)) ∧
        IsMutableCol cMin cMax A j ∧ (∃ i : μ, IsFractionalEntry A i j) := by
  have h01 := (mem_transportationPolytope_iff.mp (mem_transportationPolytopeFixedSum_iff.mp hA).1).1
  have huniq' : ∃! i : μ, 0 < A i l ∧ A i l < 1 := by
    simpa only [isFractionalEntry_iff] using huniq
  have hl : ¬∃ z : ℤ, colSumVec A l = (z : ℝ) := by
    rw [colSumVec_apply]
    exact not_exists_int_cast_col_sum_of_unique_fractional h01 huniq'
  obtain ⟨hl_mut, j, hjl, hj_not, hj_mut⟩ := exists_other_isMutableCol_of_not_exists_int_cast hA hl
  exact ⟨hl_mut, j, hjl, hj_not, hj_mut,
    exists_isFractionalEntry_col_of_not_exists_int_cast h01 hj_not⟩

/-- If `A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax` and row `i₀` has non-integral
row sum `rowSumVec A i₀`, then row `i₀` is mutable and there exists another row `i ≠ i₀` whose row
sum is also non-integral and which is therefore also mutable. -/
theorem exists_other_isMutableRow_of_not_exists_int_cast
    {k : ℤ} {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ} {A : Matrix μ ν ℝ}
    (hA : A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax)
    {i₀ : μ} (hi₀ : ¬∃ z : ℤ, rowSumVec A i₀ = (z : ℝ)) :
    IsMutableRow rMin rMax A i₀ ∧
      ∃ i : μ, i ≠ i₀ ∧ (¬∃ z : ℤ, rowSumVec A i = (z : ℝ)) ∧ IsMutableRow rMin rMax A i := by
  have hAT : Aᵀ ∈ transportationPolytopeFixedSum k cMin cMax rMin rMax :=
    transpose_mem_transportationPolytopeFixedSum_iff.mpr hA
  obtain ⟨hi₀_mut, i, hii₀, hi_not, hi_mut⟩ :=
    exists_other_isMutableCol_of_not_exists_int_cast hAT (by simpa only [colSumVec_transpose])
  rw [isMutableCol_iff, colSumVec_transpose, ← isMutableRow_iff] at hi₀_mut hi_mut
  rw [colSumVec_transpose] at hi_not
  exact ⟨hi₀_mut, i, hii₀, hi_not, hi_mut⟩

/-- If `A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax` and row `i₀` contains a unique
fractional entry, then row `i₀` is mutable and there exists a distinct mutable row `i ≠ i₀` with
non-integral row sum containing at least one fractional entry. -/
theorem exists_other_isMutableRow_of_existsUnique_isFractionalEntry
    {k : ℤ} {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ} {A : Matrix μ ν ℝ}
    (hA : A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax)
    {i₀ : μ} (huniq : ∃! j : ν, IsFractionalEntry A i₀ j) :
    IsMutableRow rMin rMax A i₀ ∧
      ∃ i : μ, i ≠ i₀ ∧ (¬∃ z : ℤ, rowSumVec A i = (z : ℝ)) ∧
        IsMutableRow rMin rMax A i ∧ (∃ j : ν, IsFractionalEntry A i j) := by
  have hAT : Aᵀ ∈ transportationPolytopeFixedSum k cMin cMax rMin rMax :=
    transpose_mem_transportationPolytopeFixedSum_iff.mpr hA
  have huniqT : ∃! j : ν, IsFractionalEntry Aᵀ j i₀ := by
    simpa only [isFractionalEntry_iff, transpose_apply] using huniq
  obtain ⟨hi₀_mut, i, hii₀, hi_not, hi_mut, j, hfrac⟩ :=
    exists_other_isMutableCol_of_existsUnique_isFractionalEntry hAT huniqT
  rw [isMutableCol_iff, colSumVec_transpose, ← isMutableRow_iff] at hi₀_mut hi_mut
  rw [colSumVec_transpose] at hi_not
  rw [isFractionalEntry_iff, transpose_apply, ← isFractionalEntry_iff] at hfrac
  exact ⟨hi₀_mut, i, hii₀, hi_not, hi_mut, j, hfrac⟩

end ArbitraryFinite

end MutableDiscrepancyAndRepair

/-! ### 2. Extreme points and convex hull of $\mathcal{U}^k(R_{\min}^{\max}, C_{\min}^{\max})$ -/

private lemma exists_inr_endpoint_of_ne_isLeft {μ ν : Type*} {G : SimpleGraph (μ ⊕ ν)}
    {u v : μ ⊕ ν} (hside : u.isLeft ≠ v.isLeft) (hreach : G.Reachable u v)
    (hu_uniq : ∃! w, G.Adj u w) (hv_uniq : ∃! w, G.Adj v w) :
    ∃ j : ν, G.Reachable u (.inr j) ∧ (∃! w, G.Adj (.inr j) w) := by
  cases u with
  | inl _ =>
    cases v with
    | inl _ => exact absurd rfl hside
    | inr j => exact ⟨j, hreach, hv_uniq⟩
  | inr j =>
    exact ⟨j, .refl _, hu_uniq⟩

section ExtremePointsAndHull
variable {μ ν : Type*} [Fintype μ] [Fintype ν]

private lemma not_mem_extremePoints_fixedSum_of_zero_sum_perturbation
    {k : ℤ} {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ} {A N : Matrix μ ν ℝ}
    (hA : A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax)
    (hExtr : ∀ x₁ ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax,
      ∀ x₂ ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax,
        A ∈ openSegment ℝ x₁ x₂ → x₁ = A ∧ x₂ = A)
    (hN0 : N ≠ 0)
    (hsupp : ∀ i j, ¬IsFractionalEntry A i j → N i j = 0)
    (hline : ∀ z : μ ⊕ ν,
      bipartiteLineSum N z = -1 ∨ bipartiteLineSum N z = 0 ∨ bipartiteLineSum N z = 1)
    (hmut : ∀ z : μ ⊕ ν, bipartiteLineSum N z ≠ 0 → IsMutableVertex rMin rMax cMin cMax A z)
    (hsumN : entrySum N = 0) :
    False := by
  obtain ⟨hAU, hsumA⟩ := mem_transportationPolytopeFixedSum_iff.mp hA
  obtain ⟨ε, _, hE₁_U, hE₂_U, hne, hseg⟩ :=
    exists_openSegment_mem_transportationPolytope_of_perturbation hAU hN0 hsupp hline hmut
  have hE₁ : A + ε • N ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax := by
    rw [mem_transportationPolytopeFixedSum_iff, entrySum_add, entrySum_smul, hsumA, hsumN,
      mul_zero, add_zero]
    exact ⟨hE₁_U, rfl⟩
  have hE₂ : A - ε • N ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax := by
    rw [mem_transportationPolytopeFixedSum_iff, entrySum_sub, entrySum_smul, hsumA, hsumN,
      mul_zero, sub_zero]
    exact ⟨hE₂_U, rfl⟩
  obtain ⟨h1, h2⟩ := hExtr (A + ε • N) hE₁ (A - ε • N) hE₂ hseg
  exact hne (h1.trans h2.symm)

private lemma bipartiteLineSum_walkPerturbation_of_odd {r : μ → ν → Prop} {u v : μ ⊕ ν}
    (p : (SimpleGraph.bipartiteOfRel r).Walk u v) (huv : u ≠ v) (hodd : Odd p.length)
    (s : ℝ) (z : μ ⊕ ν) :
    bipartiteLineSum (walkPerturbation p s) z =
      @ite _ (z = u ∨ z = v) (Classical.propDecidable _) s 0 := by
  classical
  by_cases hzu : z = u
  · subst hzu
    simp [bipartiteLineSum_walkPerturbation_start p s huv]
  · by_cases hzv : z = v
    · subst hzv
      rw [bipartiteLineSum_walkPerturbation_end p s huv, hodd.neg_one_pow]
      simp
    · simp [bipartiteLineSum_walkPerturbation_of_ne p s hzu hzv, hzu, hzv]

/-- Every extreme point of `transportationPolytopeFixedSum k rMin rMax cMin cMax` is `{0, 1}`-valued
and hence belongs to `binaryTransportationMatricesFixedSum k rMin rMax cMin cMax`. -/
theorem mem_binaryTransportationMatricesFixedSum_of_mem_extremePoints
    {k : ℤ} {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ} {A : Matrix μ ν ℝ}
    (hExt : A ∈ (transportationPolytopeFixedSum k rMin rMax cMin cMax).extremePoints ℝ) :
    A ∈ binaryTransportationMatricesFixedSum k rMin rMax cMin cMax := by
  classical
  rw [mem_extremePoints] at hExt
  obtain ⟨hA, hExtr⟩ := hExt
  rw [mem_binaryTransportationMatricesFixedSum_iff]
  refine ⟨hA, ?_⟩
  by_contra hnot01
  obtain ⟨hAU, hsumA⟩ := mem_transportationPolytopeFixedSum_iff.mp hA
  obtain ⟨h01, hR, hC⟩ := mem_transportationPolytope_iff.mp hAU
  obtain ⟨i₀, j₀, hfrac₀⟩ := (not_isZeroOneValued_iff_exists_isFractionalEntry h01).mp hnot01
  let G := SimpleGraph.bipartiteOfRel (IsFractionalEntry A)
  by_cases hacyc : G.IsAcyclic
  · by_cases hsame :
        ∃ u v : μ ⊕ ν, u ≠ v ∧ u.isLeft = v.isLeft ∧
          IsMutableVertex rMin rMax cMin cMax A u ∧
          IsMutableVertex rMin rMax cMin cMax A v ∧
          G.Reachable u v
    · obtain ⟨u, v, huv, hside, hu_mut, hv_mut, hreach⟩ := hsame
      obtain ⟨p, hp⟩ := hreach.exists_isPath
      let N : Matrix μ ν ℝ := walkPerturbation p (-1)
      have hnil : ¬p.Nil := by
        rintro ⟨⟩
        exact huv rfl
      have hN0 : N ≠ 0 := walkPerturbation_ne_zero_of_isTrail hp.isTrail hnil (by norm_num)
      have hsupp : ∀ i j, ¬IsFractionalEntry A i j → N i j = 0 :=
        fun i j hnr ↦ walkPerturbation_apply_eq_zero_of_not_rel p (-1) hnr
      have heven : Even p.length := (bipartiteOfRel_walk_even_iff p).mpr hside
      have hsumN : entrySum N = 0 := by
        rw [entrySum_def]
        exact sum_walkPerturbation_of_even heven (-1)
      have hline : ∀ z : μ ⊕ ν,
          bipartiteLineSum N z = -1 ∨ bipartiteLineSum N z = 0 ∨ bipartiteLineSum N z = 1 := by
        intro z
        by_cases hzu : z = u
        · subst hzu
          exact Or.inl (bipartiteLineSum_walkPerturbation_start p (-1) huv)
        · by_cases hzv : z = v
          · subst hzv
            rw [bipartiteLineSum_walkPerturbation_end p (-1) huv, heven.neg_one_pow]
            exact Or.inr (Or.inr (by ring))
          · exact Or.inr (Or.inl (bipartiteLineSum_walkPerturbation_of_ne p (-1) hzu hzv))
      have hmut :
          ∀ z : μ ⊕ ν, bipartiteLineSum N z ≠ 0 → IsMutableVertex rMin rMax cMin cMax A z := by
        intro z hz0
        by_cases hzu : z = u
        · exact hzu ▸ hu_mut
        · by_cases hzv : z = v
          · exact hzv ▸ hv_mut
          · exact absurd (bipartiteLineSum_walkPerturbation_of_ne p (-1) hzu hzv) hz0
      exact not_mem_extremePoints_fixedSum_of_zero_sum_perturbation
        hA hExtr hN0 hsupp hline hmut hsumN
    · have hadj₀ : G.Adj (.inl i₀) (.inr j₀) :=
        (SimpleGraph.bipartiteOfRel_adj_inl_inr _ _ _).mpr hfrac₀
      obtain ⟨u₁, v₁, p₁, hu₁v₁, hp₁, _, _, hu₁_uniq, hv₁_uniq⟩ :=
        exists_leaf_path_of_isAcyclic_adj hacyc hadj₀
      have hu₁_mut : IsMutableVertex rMin rMax cMin cMax A u₁ :=
        isMutableVertex_of_existsUnique_adj hAU hu₁_uniq
      have hv₁_mut : IsMutableVertex rMin rMax cMin cMax A v₁ :=
        isMutableVertex_of_existsUnique_adj hAU hv₁_uniq
      have hside₁ : u₁.isLeft ≠ v₁.isLeft := fun h ↦
        hsame ⟨u₁, v₁, hu₁v₁, h, hu₁_mut, hv₁_mut, p₁.reachable⟩
      have hodd₁ : Odd p₁.length := (bipartiteOfRel_walk_odd_iff p₁).mpr hside₁
      obtain ⟨j₁, hj₁_reach, hj₁_uniq_adj⟩ :=
        exists_inr_endpoint_of_ne_isLeft hside₁ p₁.reachable hu₁_uniq hv₁_uniq
      have hj₁_uniq_frac : ∃! i : μ, IsFractionalEntry A i j₁ :=
        (existsUnique_adj_bipartiteOfRel_inr_iff j₁).mp hj₁_uniq_adj
      obtain ⟨hj₁_mut, j₂, hj₂_ne, _, hj₂_mut, i₂, hfrac₂⟩ :=
        exists_other_isMutableCol_of_existsUnique_isFractionalEntry hA hj₁_uniq_frac
      have hnot_reach : ¬G.Reachable u₁ (.inr j₂) := fun hr ↦
        hsame ⟨.inr j₁, .inr j₂, fun heq ↦ hj₂_ne (Sum.inr.inj heq).symm, rfl,
          (isMutableVertex_inr rMin rMax cMin cMax A j₁).mpr hj₁_mut,
          (isMutableVertex_inr rMin rMax cMin cMax A j₂).mpr hj₂_mut,
          hj₁_reach.symm.trans hr⟩
      have hadj₂ : G.Adj (.inr j₂) (.inl i₂) :=
        (SimpleGraph.bipartiteOfRel_adj_inr_inl _ _ _).mpr hfrac₂
      obtain ⟨u₂, v₂, p₂, hu₂v₂, hp₂, hreach₂_u₂, _, hu₂_uniq, hv₂_uniq⟩ :=
        exists_leaf_path_of_isAcyclic_adj hacyc hadj₂
      have hu₂_mut : IsMutableVertex rMin rMax cMin cMax A u₂ :=
        isMutableVertex_of_existsUnique_adj hAU hu₂_uniq
      have hv₂_mut : IsMutableVertex rMin rMax cMin cMax A v₂ :=
        isMutableVertex_of_existsUnique_adj hAU hv₂_uniq
      have hside₂ : u₂.isLeft ≠ v₂.isLeft := fun h ↦
        hsame ⟨u₂, v₂, hu₂v₂, h, hu₂_mut, hv₂_mut, p₂.reachable⟩
      have hodd₂ : Odd p₂.length := (bipartiteOfRel_walk_odd_iff p₂).mpr hside₂
      have hdisj : ∀ z : μ ⊕ ν, z ∈ p₁.support → z ∉ p₂.support := by
        intro z hz₁ hz₂
        exact hnot_reach
          ((p₁.takeUntil z hz₁).reachable.trans
            (hreach₂_u₂.trans (p₂.takeUntil z hz₂).reachable).symm)
      set N : Matrix μ ν ℝ := walkPerturbation p₁ (-1) + walkPerturbation p₂ 1 with hN_def
      have hnil₁ : ¬p₁.Nil := by
        rintro ⟨⟩
        exact hu₁v₁ rfl
      have hp₁_ne : walkPerturbation p₁ (-1) ≠ 0 :=
        walkPerturbation_ne_zero_of_isTrail hp₁.isTrail hnil₁ (by norm_num)
      have hN0 : N ≠ 0 := by
        intro hNzero
        refine hp₁_ne (Matrix.ext fun i j ↦ ?_)
        by_cases hi : Sum.inl i ∈ p₁.support
        · have hp₂_zero : walkPerturbation p₂ 1 i j = 0 :=
            walkPerturbation_apply_eq_zero_of_inl_notMem_support p₂ 1 (hdisj (.inl i) hi) j
          have hentry := congrArg (fun M : Matrix μ ν ℝ ↦ M i j) hNzero
          rw [hN_def, Matrix.add_apply, hp₂_zero, add_zero, Matrix.zero_apply] at hentry
          exact hentry
        · exact walkPerturbation_apply_eq_zero_of_inl_notMem_support p₁ (-1) hi j
      have hsupp : ∀ i j, ¬IsFractionalEntry A i j → N i j = 0 := fun i j hnr ↦ by
        rw [hN_def, Matrix.add_apply, walkPerturbation_apply_eq_zero_of_not_rel p₁ (-1) hnr,
          walkPerturbation_apply_eq_zero_of_not_rel p₂ 1 hnr, add_zero]
      have hsumN : entrySum N = 0 := by
        rw [entrySum_add, entrySum_def, sum_walkPerturbation_of_odd hodd₁ (-1),
          entrySum_def, sum_walkPerturbation_of_odd hodd₂ 1]
        ring
      have hp₁_mem : ∀ z : μ ⊕ ν, z = u₁ ∨ z = v₁ → z ∈ p₁.support := by
        rintro z (rfl | rfl)
        · exact p₁.start_mem_support
        · exact p₁.end_mem_support
      have hp₂_mem : ∀ z : μ ⊕ ν, z = u₂ ∨ z = v₂ → z ∈ p₂.support := by
        rintro z (rfl | rfl)
        · exact p₂.start_mem_support
        · exact p₂.end_mem_support
      have hline : ∀ z : μ ⊕ ν,
          bipartiteLineSum N z = -1 ∨ bipartiteLineSum N z = 0 ∨ bipartiteLineSum N z = 1 := by
        intro z
        rw [bipartiteLineSum_add, bipartiteLineSum_walkPerturbation_of_odd p₁ hu₁v₁ hodd₁ (-1) z,
          bipartiteLineSum_walkPerturbation_of_odd p₂ hu₂v₂ hodd₂ 1 z]
        by_cases hz₁ : z = u₁ ∨ z = v₁
        · have hz₂ : ¬(z = u₂ ∨ z = v₂) := fun h₂ ↦ hdisj z (hp₁_mem z hz₁) (hp₂_mem z h₂)
          simp [hz₁, hz₂]
        · by_cases hz₂ : z = u₂ ∨ z = v₂ <;> simp [hz₁, hz₂]
      have hmut :
          ∀ z : μ ⊕ ν, bipartiteLineSum N z ≠ 0 → IsMutableVertex rMin rMax cMin cMax A z := by
        intro z hz0
        rw [bipartiteLineSum_add, bipartiteLineSum_walkPerturbation_of_odd p₁ hu₁v₁ hodd₁ (-1) z,
          bipartiteLineSum_walkPerturbation_of_odd p₂ hu₂v₂ hodd₂ 1 z] at hz0
        by_cases hz₁ : z = u₁ ∨ z = v₁
        · rcases hz₁ with rfl | rfl
          · exact hu₁_mut
          · exact hv₁_mut
        · by_cases hz₂ : z = u₂ ∨ z = v₂
          · rcases hz₂ with rfl | rfl
            · exact hu₂_mut
            · exact hv₂_mut
          · simp [hz₁, hz₂] at hz0
      exact not_mem_extremePoints_fixedSum_of_zero_sum_perturbation
        hA hExtr hN0 hsupp hline hmut hsumN
  · have hrel : IsFractionalEntry A = fun i j ↦ 0 < A i j ∧ A i j < 1 := by
      ext i j
      exact isFractionalEntry_iff
    obtain ⟨E₁, E₂, hne, hseg, hE₁_01, hE₂_01, hE₁_row, hE₂_row, hE₁_col, hE₂_col,
      hE₁_sum, hE₂_sum⟩ := exists_cycle_perturbation_of_not_isAcyclic h01 (hrel ▸ hacyc)
    have hE₁_mem : E₁ ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax := by
      rw [mem_transportationPolytopeFixedSum_iff, mem_transportationPolytope_iff]
      refine ⟨⟨hE₁_01, fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
      · rw [rowSumVec_apply, hE₁_row i, ← rowSumVec_apply]
        exact hR i
      · rw [colSumVec_apply, hE₁_col j, ← colSumVec_apply]
        exact hC j
      · rw [entrySum_def, hE₁_sum, ← entrySum_def, hsumA]
    have hE₂_mem : E₂ ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax := by
      rw [mem_transportationPolytopeFixedSum_iff, mem_transportationPolytope_iff]
      refine ⟨⟨hE₂_01, fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
      · rw [rowSumVec_apply, hE₂_row i, ← rowSumVec_apply]
        exact hR i
      · rw [colSumVec_apply, hE₂_col j, ← colSumVec_apply]
        exact hC j
      · rw [entrySum_def, hE₂_sum, ← entrySum_def, hsumA]
    obtain ⟨h1, h2⟩ := hExtr E₁ hE₁_mem E₂ hE₂_mem hseg
    exact hne (h1.trans h2.symm)

/-- The extreme points of `transportationPolytopeFixedSum k rMin rMax cMin cMax` are precisely the
`{0, 1}` matrices in `binaryTransportationMatricesFixedSum k rMin rMax cMin cMax`. -/
theorem extremePoints_transportationPolytopeFixedSum
    (k : ℤ) (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    (transportationPolytopeFixedSum k rMin rMax cMin cMax).extremePoints ℝ =
      binaryTransportationMatricesFixedSum k rMin rMax cMin cMax :=
  Set.Subset.antisymm
    (fun _ ↦ mem_binaryTransportationMatricesFixedSum_of_mem_extremePoints)
    (fun _ ↦ mem_extremePoints_transportationPolytopeFixedSum_of_mem_binary)

/-- The fixed-sum transportation polytope `transportationPolytopeFixedSum k rMin rMax cMin cMax`
equals the convex hull of `binaryTransportationMatricesFixedSum k rMin rMax cMin cMax`. -/
theorem transportationPolytopeFixedSum_eq_convexHull
    (k : ℤ) (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    transportationPolytopeFixedSum k rMin rMax cMin cMax =
      convexHull ℝ (binaryTransportationMatricesFixedSum k rMin rMax cMin cMax) :=
  eq_convexHull_of_isCompact_convex_extremePoints_eq
    (isCompact_transportationPolytopeFixedSum k rMin rMax cMin cMax)
    (convex_transportationPolytopeFixedSum k rMin rMax cMin cMax)
    (finite_binaryTransportationMatricesFixedSum k rMin rMax cMin cMax)
    (extremePoints_transportationPolytopeFixedSum k rMin rMax cMin cMax)

/-- Both the general bounded-marginal polytope `transportationPolytope rMin rMax cMin cMax` and its
fixed-sum slice `transportationPolytopeFixedSum k rMin rMax cMin cMax` equal the convex hulls of
their respective `{0, 1}` subsets `binaryTransportationMatrices rMin rMax cMin cMax` and
`binaryTransportationMatricesFixedSum k rMin rMax cMin cMax`. -/
theorem transportationPolytopes_eq_convexHull_binary
    (k : ℤ) (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    transportationPolytope rMin rMax cMin cMax =
        convexHull ℝ (binaryTransportationMatrices rMin rMax cMin cMax) ∧
      transportationPolytopeFixedSum k rMin rMax cMin cMax =
        convexHull ℝ (binaryTransportationMatricesFixedSum k rMin rMax cMin cMax) :=
  ⟨transportationPolytope_eq_convexHull rMin rMax cMin cMax,
    transportationPolytopeFixedSum_eq_convexHull k rMin rMax cMin cMax⟩

end ExtremePointsAndHull

/-! ### 3. Doubly stochastic, permutation, and rank-$k$ subpermutation specializations -/

section Specializations

section SquareDoublyStochastic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On a square finite index type `ι` with unit bounds `1` and fixed total sum `Fintype.card ι`,
`transportationPolytopeFixedSum (Fintype.card ι : ℤ) 1 1 1 1` coincides with the set of doubly
stochastic matrices `(doublyStochastic ℝ ι : Set (Matrix ι ι ℝ))`. -/
theorem transportationPolytopeFixedSum_one_eq_doublyStochastic :
    transportationPolytopeFixedSum (Fintype.card ι : ℤ) 1 1 1 1 =
      (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) := by
  ext A
  rw [mem_transportationPolytopeFixedSum_iff, ← exactTransportationPolytope_def,
    mem_exactTransportationPolytope_iff, SetLike.mem_coe, mem_doublyStochastic_iff_sum]
  constructor
  · rintro ⟨⟨h01, hR, hC⟩, _⟩
    refine ⟨fun i j ↦ (h01 i j).1, fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa only [rowSumVec_apply, Pi.one_apply, Int.cast_one] using hR i
    · simpa only [colSumVec_apply, Pi.one_apply, Int.cast_one] using hC j
  · rintro ⟨hnn, hR, hC⟩
    refine ⟨⟨fun i j ↦ ⟨hnn i j, ?_⟩, fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · exact (Finset.single_le_sum (fun b _ ↦ hnn i b) (Finset.mem_univ j)).trans (hR i).le
    · simp [rowSumVec_apply, hR i]
    · simp [colSumVec_apply, hC j]
    · rw [← sum_rowSumVec_eq_entrySum]
      simp [rowSumVec_apply, hR]

/-- On a square finite index type `ι` with unit bounds `1` and fixed total sum `Fintype.card ι`,
`binaryTransportationMatricesFixedSum (Fintype.card ι : ℤ) 1 1 1 1` coincides with the set of
permutation matrices `{σ.permMatrix ℝ | σ : Equiv.Perm ι}`. -/
theorem binaryTransportationMatricesFixedSum_one_eq_permMatrix :
    binaryTransportationMatricesFixedSum (Fintype.card ι : ℤ) 1 1 1 1 =
      {σ.permMatrix ℝ | σ : Equiv.Perm ι} := by
  ext A
  rw [mem_binaryTransportationMatricesFixedSum_iff,
    transportationPolytopeFixedSum_one_eq_doublyStochastic,
    ← isBalancedAssignmentMatrix_iff_mem_permMatrix, isBalancedAssignmentMatrix_iff,
    SetLike.mem_coe, mem_doublyStochastic_iff_sum]
  constructor
  · rintro ⟨⟨_, hR, hC⟩, h01⟩
    exact ⟨h01, hR, hC⟩
  · rintro ⟨h01, hR, hC⟩
    refine ⟨⟨fun i j ↦ ?_, hR, hC⟩, h01⟩
    rcases isZeroOneValued_iff.mp h01 i j with h0 | h1 <;> linarith

end SquareDoublyStochastic

section RectangularFixedSumSubstochastic

/-- With row and column bounds `[0, 1]` and natural total sum `k`,
`transportationPolytopeFixedSum (k : ℤ) 0 1 0 1` coincides with the set of rectangular doubly
substochastic matrices whose grand entry sum equals `k`. -/
theorem transportationPolytopeFixedSum_zero_one_eq_doublySubstochastic_entrySum
    {μ ν : Type*} [Fintype μ] [Fintype ν] (k : ℕ) :
    transportationPolytopeFixedSum (k : ℤ) 0 1 0 1 =
      {A : Matrix μ ν ℝ | A.IsDoublySubstochastic ∧ entrySum A = (k : ℝ)} := by
  ext A
  rw [mem_transportationPolytopeFixedSum_iff,
    transportationPolytope_zero_one_eq_doublySubstochastic,
    Set.mem_ofPred_eq, Set.mem_ofPred_eq, Int.cast_natCast]

section WithDecidableEq
variable {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]

/-- The matrix rank over `ℝ` of a partial permutation matrix `f.toMatrix` equals the cardinality of
its domain `{i : μ | (f i).isSome}`. -/
theorem rank_pequiv_toMatrix (f : μ ≃. ν) :
    (f.toMatrix : Matrix μ ν ℝ).rank = (Finset.univ.filter fun i : μ ↦ (f i).isSome).card := by
  classical
  let w : μ → ℝ := fun i ↦ if (f i).isSome then 1 else 0
  have hmul : (f.toMatrix : Matrix μ ν ℝ) * (f.toMatrix : Matrix μ ν ℝ)ᵀ = diagonal w := by
    ext i₁ i₂
    rw [Matrix.mul_apply]
    simp only [transpose_apply, PEquiv.toMatrix_apply, diagonal_apply, w]
    by_cases h12 : i₁ = i₂
    · subst h12
      rcases hf : f i₁ with - | j₀
      · simp
      · simp [Option.mem_def]
    · rw [ite_eq_right h12]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj1 : j ∈ f i₁
      · have hi1 : f.symm j = some i₁ := Option.mem_def.mp ((PEquiv.mem_iff_mem f).mpr hj1)
        have hj2 : j ∉ f i₂ := fun hj2 ↦ h12 <| Option.some.inj <|
          hi1.symm.trans (Option.mem_def.mp ((PEquiv.mem_iff_mem f).mpr hj2))
        simp [hj1, hj2]
      · simp [hj1]
  rw [← rank_self_mul_transpose (f.toMatrix : Matrix μ ν ℝ), hmul, rank_diagonal]
  exact Fintype.card_of_subtype
    (Finset.univ.filter fun i : μ ↦ (f i).isSome) fun i ↦ by simp [w, Option.isSome_iff_ne_none]

private lemma entrySum_pequiv_toMatrix (f : μ ≃. ν) :
    entrySum (f.toMatrix : Matrix μ ν ℝ) = ((f.toMatrix : Matrix μ ν ℝ).rank : ℝ) := by
  rw [rank_pequiv_toMatrix, entrySum_def]
  have hrow : ∀ i : μ,
      (∑ j : ν, (f.toMatrix : Matrix μ ν ℝ) i j) = if (f i).isSome then 1 else 0 := fun i ↦ by
    simp_rw [PEquiv.toMatrix_apply]
    rcases hf : f i with - | j₀
    · simp
    · simp [Option.mem_def]
  simp_rw [hrow, Finset.sum_boole]

/-- With row and column bounds `[0, 1]` and natural total sum `k`,
`binaryTransportationMatricesFixedSum (k : ℤ) 0 1 0 1` coincides with the set of partial permutation
matrices `(f.toMatrix : Matrix μ ν ℝ)` of matrix rank `k`. -/
theorem binaryTransportationMatricesFixedSum_zero_one_eq_pequiv_rank (k : ℕ) :
    binaryTransportationMatricesFixedSum (k : ℤ) 0 1 0 1 =
      {(f.toMatrix : Matrix μ ν ℝ) |
        (f : μ ≃. ν) (_ : (f.toMatrix : Matrix μ ν ℝ).rank = k)} := by
  ext A
  rw [mem_binaryTransportationMatricesFixedSum_iff, mem_transportationPolytopeFixedSum_iff]
  have hiff :
      ((A ∈ transportationPolytope 0 1 0 1 ∧ entrySum A = ((k : ℤ) : ℝ)) ∧ A.IsZeroOneValued) ↔
        A ∈ binaryTransportationMatrices 0 1 0 1 ∧ entrySum A = (k : ℝ) := by
    rw [mem_binaryTransportationMatrices_iff, Int.cast_natCast]
    tauto
  rw [hiff, binaryTransportationMatrices_zero_one_eq_range_pequiv, Set.mem_ofPred_eq,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨f, rfl⟩, hsum⟩
    rw [entrySum_pequiv_toMatrix, Nat.cast_inj] at hsum
    exact ⟨f, hsum, rfl⟩
  · rintro ⟨f, hrank, rfl⟩
    refine ⟨⟨f, rfl⟩, ?_⟩
    rw [entrySum_pequiv_toMatrix, hrank]

/-- The set of rectangular doubly substochastic matrices with total entry sum `k` equals the convex
hull of the partial permutation matrices of rank `k` (Mendelsohn–Dulmage 1958, Brualdi–Lee
1978). -/
theorem doublySubstochastic_entrySum_eq_convexHull_pequiv_rank (k : ℕ) :
    {A : Matrix μ ν ℝ | A.IsDoublySubstochastic ∧ entrySum A = (k : ℝ)} =
      convexHull ℝ
        {(f.toMatrix : Matrix μ ν ℝ) |
          (f : μ ≃. ν) (_ : (f.toMatrix : Matrix μ ν ℝ).rank = k)} := by
  rw [← transportationPolytopeFixedSum_zero_one_eq_doublySubstochastic_entrySum,
    ← binaryTransportationMatricesFixedSum_zero_one_eq_pequiv_rank,
    transportationPolytopeFixedSum_eq_convexHull]

end WithDecidableEq

end RectangularFixedSumSubstochastic

end Specializations

/-! ### 4. Non-degenerate unbalanced rectangular fixed-sum witness -/

section UnbalancedRectangularWitness

/-- Non-degenerate unbalanced rectangular witness on `Fin 3 × Fin 4`: with strictly positive
strictly separated bounds `rMin = ![1, 1, 1]`, `rMax = ![2, 2, 2]`, `cMin = ![1, 1, 1, 1]`,
`cMax = ![2, 2, 2, 2]`, and fixed sum `k = 5`, there exist distinct extreme points `P₁ ≠ P₂` of
`transportationPolytopeFixedSum k rMin rMax cMin cMax` whose midpoint
`A = (1 / 2) • P₁ + (1 / 2) • P₂` lies in the polytope but is not an extreme point. -/
theorem exists_unbalanced_rectangular_transportation_witness :
    Fintype.card (Fin 3) ≠ Fintype.card (Fin 4) ∧
    ∃ (k : ℤ) (rMin rMax : Fin 3 → ℤ) (cMin cMax : Fin 4 → ℤ)
      (P₁ P₂ A : Matrix (Fin 3) (Fin 4) ℝ),
      (∀ i, 1 ≤ rMin i ∧ rMin i < rMax i) ∧
      (∀ j, 1 ≤ cMin j ∧ cMin j < cMax j) ∧
      0 < k ∧
      P₁ ≠ P₂ ∧
      P₁ ∈ (transportationPolytopeFixedSum k rMin rMax cMin cMax).extremePoints ℝ ∧
      P₂ ∈ (transportationPolytopeFixedSum k rMin rMax cMin cMax).extremePoints ℝ ∧
      A = (1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂ ∧
      A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax ∧
      A ∉ (transportationPolytopeFixedSum k rMin rMax cMin cMax).extremePoints ℝ := by
  refine ⟨by decide, ?_⟩
  let rMin : Fin 3 → ℤ := ![1, 1, 1]
  let rMax : Fin 3 → ℤ := ![2, 2, 2]
  let cMin : Fin 4 → ℤ := ![1, 1, 1, 1]
  let cMax : Fin 4 → ℤ := ![2, 2, 2, 2]
  let k : ℤ := 5
  let P₁ : Matrix (Fin 3) (Fin 4) ℝ :=
    Matrix.of ![![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 0, 1]]
  let P₂ : Matrix (Fin 3) (Fin 4) ℝ :=
    Matrix.of ![![0, 1, 1, 0], ![1, 1, 0, 0], ![0, 0, 0, 1]]
  let A : Matrix (Fin 3) (Fin 4) ℝ := (1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂
  have hP₁_bin : P₁ ∈ binaryTransportationMatricesFixedSum k rMin rMax cMin cMax := by
    rw [mem_binaryTransportationMatricesFixedSum_iff, mem_transportationPolytopeFixedSum_iff,
      mem_transportationPolytope_iff, isZeroOneValued_iff]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [P₁]
    · intro i
      fin_cases i <;> norm_num [P₁, rMin, rMax, rowSumVec_apply, Fin.sum_univ_four]
    · intro j
      fin_cases j <;> norm_num [P₁, cMin, cMax, colSumVec_apply, Fin.sum_univ_three]
    · norm_num [P₁, k, entrySum_def, Fin.sum_univ_three, Fin.sum_univ_four]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [P₁]
  have hP₂_bin : P₂ ∈ binaryTransportationMatricesFixedSum k rMin rMax cMin cMax := by
    rw [mem_binaryTransportationMatricesFixedSum_iff, mem_transportationPolytopeFixedSum_iff,
      mem_transportationPolytope_iff, isZeroOneValued_iff]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [P₂]
    · intro i
      fin_cases i <;> norm_num [P₂, rMin, rMax, rowSumVec_apply, Fin.sum_univ_four]
    · intro j
      fin_cases j <;> norm_num [P₂, cMin, cMax, colSumVec_apply, Fin.sum_univ_three]
    · norm_num [P₂, k, entrySum_def, Fin.sum_univ_three, Fin.sum_univ_four]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [P₂]
  have hP₁_ext : P₁ ∈ (transportationPolytopeFixedSum k rMin rMax cMin cMax).extremePoints ℝ :=
    mem_extremePoints_transportationPolytopeFixedSum_of_mem_binary hP₁_bin
  have hP₂_ext : P₂ ∈ (transportationPolytopeFixedSum k rMin rMax cMin cMax).extremePoints ℝ :=
    mem_extremePoints_transportationPolytopeFixedSum_of_mem_binary hP₂_bin
  have hne : P₁ ≠ P₂ := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    norm_num [P₁, P₂] at h00
  have hA_mem : A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax :=
    convex_transportationPolytopeFixedSum k rMin rMax cMin cMax
      hP₁_bin.1 hP₂_bin.1 (by norm_num) (by norm_num) (by norm_num)
  have hA_not_ext :
      A ∉ (transportationPolytopeFixedSum k rMin rMax cMin cMax).extremePoints ℝ := by
    rw [extremePoints_transportationPolytopeFixedSum, mem_binaryTransportationMatricesFixedSum_iff,
      not_and_or]
    right
    rw [isZeroOneValued_iff]
    push Not
    exact ⟨0, 0, by norm_num [A, P₁, P₂], by norm_num [A, P₁, P₂]⟩
  refine ⟨k, rMin, rMax, cMin, cMax, P₁, P₂, A, ?_, ?_, by norm_num [k], hne, hP₁_ext, hP₂_ext,
    rfl, hA_mem, hA_not_ext⟩
  · intro i
    fin_cases i <;> simp [rMin, rMax]
  · intro j
    fin_cases j <;> simp [cMin, cMax]

end UnbalancedRectangularWitness

end Papers.arxiv_2404_16791
