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
public import Papers.arxiv_2404_16791.Defs

import PaperLib.Combinatorics.GaleRyser.BipartiteFlow
import Mathlib.Analysis.Convex.Combination
import Papers.arxiv_2404_16791.BipartitePerturbation

/-!
# Birkhoff–von Neumann Cycle Elimination and Exact-Marginal Transportation Polytopes

Formalization of Sections 1, 2, and 3 of Patrice Koehl, *"Extreme points of general transportation
polytopes"* (`arXiv:2404.16791v1`), covering:

1. **Section 1 & 2 (Birkhoff–von Neumann via fractional cycle elimination)**:
   existence of a second fractional entry in any fractional row or column of a doubly stochastic
   matrix, non-acyclicity of the fractional bipartite graph, non-extremality of doubly stochastic
   matrices possessing a fractional entry via alternating cycle perturbations, and the finite
   permutation-matrix convex-combination characterization of doubly stochastic matrices.
2. **Section 3 (Exact-marginal polytopes $\mathcal{U}(R, C)$ and $\mathcal{U}^k(R, C)$)**:
   existence of a second fractional entry in any fractional row or column of a matrix in
   `Matrix.exactTransportationPolytope R C`, exact `{0, 1}` extreme-point and convex-hull
   characterizations for `Matrix.exactTransportationPolytope R C` and
   `Matrix.exactTransportationPolytopeFixedSum k R C`.
3. **Section 3 nonemptiness analysis and repaired characterizations**:
   an explicit `3 × 3` counterexample `R = C = ![3, 3, 1]`, `k = 7` to the unlabelled first lemma
   of Section 3, together with sharp necessary marginal conditions, a rank-one sufficient condition
   under `R i * C j ≤ ∑ i', R i'`, equivalence with `{0, 1}` realizability, the exact Gale–Ryser
   cut criterion on `Fin n × Fin m`, and exact fixed-sum slice characterizations.

## Main declarations

* Birkhoff–von Neumann & fractional cycle elimination:
  `Matrix.exists_other_isFractionalEntry_row_of_mem_doublyStochastic`,
  `Matrix.exists_other_isFractionalEntry_col_of_mem_doublyStochastic`,
  `Matrix.not_isAcyclic_fractional_of_mem_doublyStochastic`,
  `Matrix.not_mem_extremePoints_doublyStochastic_of_isFractionalEntry`,
  `Matrix.mem_doublyStochastic_iff_exists_convex_comb_permMatrix`.
* Exact-marginal extreme points and convex hulls:
  `Matrix.exists_other_isFractionalEntry_row_of_mem_exactTransportationPolytope`,
  `Matrix.exists_other_isFractionalEntry_col_of_mem_exactTransportationPolytope`,
  `Matrix.extremePoints_exactTransportationPolytope`,
  `Matrix.exactTransportationPolytope_eq_convexHull`,
  `Matrix.extremePoints_exactTransportationPolytopeFixedSum`,
  `Matrix.exactTransportationPolytopeFixedSum_eq_convexHull`,
  `Matrix.exactTransportationPolytope_convexHull_and_fixedSum`.
* Nonemptiness counterexample and sharp characterizations:
  `Matrix.counterexample_exactTransportationPolytope_sum_eq_empty`,
  `Matrix.sum_eq_of_exactTransportationPolytope_nonempty`,
  `Matrix.bounds_of_exactTransportationPolytope_nonempty`,
  `Matrix.exactTransportationPolytope_nonempty_of_mul_le_sum`,
  `Matrix.exactTransportationPolytope_nonempty_iff_binary_nonempty`,
  `Matrix.exactTransportationPolytope_nonempty_iff_forall_cut`,
  `Matrix.exactTransportationPolytopeFixedSum_eq_of_eq_sum`,
  `Matrix.exactTransportationPolytopeFixedSum_nonempty_iff`.

## Source correspondence

Corresponds to `arXiv:2404.16791v1` (`polytopes.tex`):
* Section 1, `\label{th:th1}` — `Matrix.mem_doublyStochastic_iff_exists_convex_comb_permMatrix`.
* Section 2, `\label{claim:claim1}` and cycle-perturbation proof —
  `Matrix.exists_other_isFractionalEntry_row_of_mem_doublyStochastic`,
  `Matrix.exists_other_isFractionalEntry_col_of_mem_doublyStochastic`,
  `Matrix.not_isAcyclic_fractional_of_mem_doublyStochastic`,
  `Matrix.not_mem_extremePoints_doublyStochastic_of_isFractionalEntry`.
* Section 3, unlabelled first lemma (nonemptiness of $\mathcal{U}(R, C)$ and
  $\mathcal{U}^k(R, C)$) —
  `Matrix.counterexample_exactTransportationPolytope_sum_eq_empty`,
  `Matrix.sum_eq_of_exactTransportationPolytope_nonempty`,
  `Matrix.bounds_of_exactTransportationPolytope_nonempty`,
  `Matrix.exactTransportationPolytope_nonempty_of_mul_le_sum`,
  `Matrix.exactTransportationPolytope_nonempty_iff_binary_nonempty`,
  `Matrix.exactTransportationPolytope_nonempty_iff_forall_cut`,
  `Matrix.exactTransportationPolytopeFixedSum_eq_of_eq_sum`,
  `Matrix.exactTransportationPolytopeFixedSum_nonempty_iff`.
* Section 3, `\label{lem:lem1}` and `\label{claim:claim2}` —
  `Matrix.exists_other_isFractionalEntry_row_of_mem_exactTransportationPolytope`,
  `Matrix.exists_other_isFractionalEntry_col_of_mem_exactTransportationPolytope`,
  `Matrix.extremePoints_exactTransportationPolytope`,
  `Matrix.exactTransportationPolytope_eq_convexHull`,
  `Matrix.extremePoints_exactTransportationPolytopeFixedSum`,
  `Matrix.exactTransportationPolytopeFixedSum_eq_convexHull`,
  `Matrix.exactTransportationPolytope_convexHull_and_fixedSum`.

* Note on Section 1 (`\label{th:th1}`): the statement introduces an $n \times n$ matrix $G$ and
  writes $A = \alpha_1 P_1 + \dots + \alpha_N P_N$ at the end; this typographical slip is
  formalized with $G$ throughout in `mem_doublyStochastic_iff_exists_convex_comb_permMatrix`.
* Note on Section 3, unlabelled first lemma: the source states that $\mathcal{U}(R, C)$ is
  nonempty if and only if $\sum_{i=1}^n R(i) = \sum_{j=1}^m C(j)$ (proposing $A = \frac{1}{S} R C^T$
  for the converse) and that $\mathcal{U}^k(R, C)$ is nonempty if and only if
  $k = \sum_{i=1}^n R(i)$. Because $\frac{1}{S} R(i) C(j)$ need not satisfy the upper entry bound
  $A(i, j) \le 1$ imposed on $\mathcal{U}(R, C)$ (see
  `counterexample_exactTransportationPolytope_sum_eq_empty`
  with $R = C = (3, 3, 1)$ and $k = 7$), we formalize the necessary conditions
  (`sum_eq_of_exactTransportationPolytope_nonempty`,
  `bounds_of_exactTransportationPolytope_nonempty`),
  the rank-one sufficient condition under $R(i) C(j) \le \sum_{i'} R(i')$
  (`exactTransportationPolytope_nonempty_of_mul_le_sum`), the exact Gale–Ryser cut
  characterization (`exactTransportationPolytope_nonempty_iff_forall_cut`), and the exact
  fixed-sum slice characterizations (`exactTransportationPolytopeFixedSum_eq_of_eq_sum`,
  `exactTransportationPolytopeFixedSum_nonempty_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2404_16791

open Matrix

/-! ### Shared private helpers for fractional bipartite graphs -/

section Helpers

private lemma isFractionalEntry_eq_and {μ ν : Type*} (A : Matrix μ ν ℝ) :
    IsFractionalEntry A = fun i j ↦ 0 < A i j ∧ A i j < 1 := by
  ext i j
  exact isFractionalEntry_iff

private lemma not_isAcyclic_bipartiteOfRel_of_exists_other
    {μ ν : Type*} [Finite μ] [Finite ν] {r : μ → ν → Prop}
    (hrow : ∀ {i j}, r i j → ∃ j₂, j₂ ≠ j ∧ r i j₂)
    (hcol : ∀ {i j}, r i j → ∃ i₂, i₂ ≠ i ∧ r i₂ j)
    {i : μ} {j : ν} (hij : r i j) :
    ¬ (SimpleGraph.bipartiteOfRel r).IsAcyclic := by
  intro hacyc
  have hadj : (SimpleGraph.bipartiteOfRel r).Adj (.inl i) (.inr j) :=
    (SimpleGraph.bipartiteOfRel_adj_inl_inr r i j).mpr hij
  obtain ⟨u, _, _, _, _, _, _, hu_uniq, _⟩ := exists_leaf_path_of_isAcyclic_adj hacyc hadj
  cases u with
  | inl i₁ =>
    obtain ⟨j₁, hj₁, hj₁_uniq⟩ := (existsUnique_adj_bipartiteOfRel_inl_iff i₁).mp hu_uniq
    obtain ⟨j₂, hne, hj₂⟩ := hrow hj₁
    exact hne (hj₁_uniq j₂ hj₂)
  | inr j₁ =>
    obtain ⟨i₁, hi₁, hi₁_uniq⟩ := (existsUnique_adj_bipartiteOfRel_inr_iff j₁).mp hu_uniq
    obtain ⟨i₂, hne, hi₂⟩ := hcol hi₁
    exact hne (hi₁_uniq i₂ hi₂)

end Helpers

/-! ### 1. Section 1 & 2: Birkhoff–von Neumann via fractional cycle elimination -/

section BirkhoffVonNeumann
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In any doubly stochastic matrix `A`, if row `i` contains a fractional entry at column `j`,
then row `i` contains a fractional entry at some other column `j₂ ≠ j`. -/
theorem exists_other_isFractionalEntry_row_of_mem_doublyStochastic
    {A : Matrix ι ι ℝ} (hA : A ∈ doublyStochastic ℝ ι) {i j : ι}
    (hij : IsFractionalEntry A i j) :
    ∃ j₂ : ι, j₂ ≠ j ∧ IsFractionalEntry A i j₂ := by
  by_contra hno
  push Not at hno
  have h01 : ∀ i' j', 0 ≤ A i' j' ∧ A i' j' ≤ 1 := fun i' j' ↦
    ⟨nonneg_of_mem_doublyStochastic hA, le_one_of_mem_doublyStochastic hA⟩
  have huniq : ∃! j' : ι, 0 < A i j' ∧ A i j' < 1 := by
    refine ⟨j, isFractionalEntry_iff.mp hij, fun j' hj' ↦ ?_⟩
    by_contra hne
    exact hno j' hne (isFractionalEntry_iff.mpr hj')
  refine not_exists_int_cast_row_sum_of_unique_fractional h01 huniq ⟨1, ?_⟩
  simpa using sum_row_of_mem_doublyStochastic hA i

/-- In any doubly stochastic matrix `A`, if column `j` contains a fractional entry at row `i`,
then column `j` contains a fractional entry at some other row `i₂ ≠ i`. -/
theorem exists_other_isFractionalEntry_col_of_mem_doublyStochastic
    {A : Matrix ι ι ℝ} (hA : A ∈ doublyStochastic ℝ ι) {i j : ι}
    (hij : IsFractionalEntry A i j) :
    ∃ i₂ : ι, i₂ ≠ i ∧ IsFractionalEntry A i₂ j := by
  have hijT : IsFractionalEntry Aᵀ j i := by
    simpa only [isFractionalEntry_iff, transpose_apply] using hij
  obtain ⟨i₂, hne, hi₂⟩ := exists_other_isFractionalEntry_row_of_mem_doublyStochastic
    (transpose_mem_doublyStochastic_iff.mpr hA) hijT
  exact ⟨i₂, hne, by simpa only [isFractionalEntry_iff, transpose_apply] using hi₂⟩

/-- If a doubly stochastic matrix `A` possesses at least one fractional entry, then its bipartite
graph of fractional entries is not acyclic. -/
theorem not_isAcyclic_fractional_of_mem_doublyStochastic
    {A : Matrix ι ι ℝ} (hA : A ∈ doublyStochastic ℝ ι) {i j : ι}
    (hij : IsFractionalEntry A i j) :
    ¬ (SimpleGraph.bipartiteOfRel (IsFractionalEntry A)).IsAcyclic :=
  not_isAcyclic_bipartiteOfRel_of_exists_other
    (exists_other_isFractionalEntry_row_of_mem_doublyStochastic hA)
    (exists_other_isFractionalEntry_col_of_mem_doublyStochastic hA) hij

/-- Any doubly stochastic matrix `A` possessing a fractional entry fails to be an extreme point of
`doublyStochastic ℝ ι`. -/
theorem not_mem_extremePoints_doublyStochastic_of_isFractionalEntry
    {A : Matrix ι ι ℝ} (hA : A ∈ doublyStochastic ℝ ι) {i j : ι}
    (hij : IsFractionalEntry A i j) :
    A ∉ (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)).extremePoints ℝ := by
  have h01 : ∀ i' j', 0 ≤ A i' j' ∧ A i' j' ≤ 1 := fun i' j' ↦
    ⟨nonneg_of_mem_doublyStochastic hA, le_one_of_mem_doublyStochastic hA⟩
  have hnot : ¬ (SimpleGraph.bipartiteOfRel (fun i' j' ↦ 0 < A i' j' ∧ A i' j' < 1)).IsAcyclic := by
    rw [← isFractionalEntry_eq_and A]
    exact not_isAcyclic_fractional_of_mem_doublyStochastic hA hij
  obtain ⟨E₁, E₂, hne, hseg, hE₁_01, hE₂_01, hE₁_row, hE₂_row, hE₁_col, hE₂_col, _, _⟩ :=
    exists_cycle_perturbation_of_not_isAcyclic h01 hnot
  have hE₁ : E₁ ∈ (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) := by
    rw [SetLike.mem_coe, mem_doublyStochastic_iff_sum]
    exact ⟨fun i' j' ↦ (hE₁_01 i' j').1,
      fun i' ↦ (hE₁_row i').trans (sum_row_of_mem_doublyStochastic hA i'),
      fun j' ↦ (hE₁_col j').trans (sum_col_of_mem_doublyStochastic hA j')⟩
  have hE₂ : E₂ ∈ (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) := by
    rw [SetLike.mem_coe, mem_doublyStochastic_iff_sum]
    exact ⟨fun i' j' ↦ (hE₂_01 i' j').1,
      fun i' ↦ (hE₂_row i').trans (sum_row_of_mem_doublyStochastic hA i'),
      fun j' ↦ (hE₂_col j').trans (sum_col_of_mem_doublyStochastic hA j')⟩
  intro hExt
  obtain ⟨h1, h2⟩ := (mem_extremePoints.mp hExt).2 E₁ hE₁ E₂ hE₂ hseg
  exact hne (h1.trans h2.symm)

private lemma coe_doublyStochastic_eq_transportationPolytope_one :
    (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) = transportationPolytope 1 1 1 1 := by
  ext A
  rw [SetLike.mem_coe, ← exactTransportationPolytope_def, mem_exactTransportationPolytope_iff]
  refine ⟨fun hA ↦ ?_, fun ⟨h01, hR, hC⟩ ↦ ?_⟩
  · exact ⟨fun i j ↦ ⟨nonneg_of_mem_doublyStochastic hA, le_one_of_mem_doublyStochastic hA⟩,
      fun i ↦ by simpa [rowSumVec_apply] using sum_row_of_mem_doublyStochastic hA i,
      fun j ↦ by simpa [colSumVec_apply] using sum_col_of_mem_doublyStochastic hA j⟩
  · rw [mem_doublyStochastic_iff_sum]
    exact ⟨fun i j ↦ (h01 i j).1,
      fun i ↦ by simpa [rowSumVec_apply] using hR i,
      fun j ↦ by simpa [colSumVec_apply] using hC j⟩

private lemma extremePoints_doublyStochastic_eq_permMatrix :
    (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)).extremePoints ℝ =
      {σ.permMatrix ℝ | σ : Equiv.Perm ι} := by
  refine Set.Subset.antisymm (fun A hExt ↦ ?_) (fun A hPerm ↦ ?_)
  · have hA : A ∈ doublyStochastic ℝ ι := extremePoints_subset hExt
    have h01 : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1 := fun i j ↦
      ⟨nonneg_of_mem_doublyStochastic hA, le_one_of_mem_doublyStochastic hA⟩
    have hbin : A.IsZeroOneValued := by
      by_contra hnot
      obtain ⟨i, j, hij⟩ := (not_isZeroOneValued_iff_exists_isFractionalEntry h01).mp hnot
      exact not_mem_extremePoints_doublyStochastic_of_isFractionalEntry hA hij hExt
    exact isBalancedAssignmentMatrix_iff_mem_permMatrix.mp
      (isBalancedAssignmentMatrix_iff.mpr
        ⟨hbin, sum_row_of_mem_doublyStochastic hA, sum_col_of_mem_doublyStochastic hA⟩)
  · have hbal := isBalancedAssignmentMatrix_iff.mp
      (isBalancedAssignmentMatrix_iff_mem_permMatrix.mpr hPerm)
    have hmem : A ∈ binaryTransportationMatrices (1 : ι → ℤ) 1 1 1 := by
      rw [mem_binaryTransportationMatrices_iff,
        ← coe_doublyStochastic_eq_transportationPolytope_one, SetLike.mem_coe,
        mem_doublyStochastic_iff_sum]
      refine ⟨⟨fun i j ↦ ?_, hbal.2.1, hbal.2.2⟩, hbal.1⟩
      rcases isZeroOneValued_iff.mp hbal.1 i j with h0 | h1 <;> linarith
    rw [coe_doublyStochastic_eq_transportationPolytope_one]
    exact mem_extremePoints_transportationPolytope_of_mem_binary hmem

/-- **Birkhoff–von Neumann theorem**: a square real matrix `G` is doubly stochastic if and only if
it is a finite convex combination `∑ r : Fin N, α r • P r` of permutation matrices `P r` with
nonnegative weights `α r` summing to `1`. -/
theorem mem_doublyStochastic_iff_exists_convex_comb_permMatrix {G : Matrix ι ι ℝ} :
    G ∈ doublyStochastic ℝ ι ↔
      ∃ (N : ℕ) (P : Fin N → Matrix ι ι ℝ) (α : Fin N → ℝ),
        (∀ r, P r ∈ {σ.permMatrix ℝ | σ : Equiv.Perm ι}) ∧
        (∀ r, 0 ≤ α r) ∧
        ∑ r, α r = 1 ∧
        G = ∑ r, α r • P r := by
  refine ⟨fun hG ↦ ?_, ?_⟩
  · have hComp : IsCompact (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) := by
      rw [coe_doublyStochastic_eq_transportationPolytope_one]
      exact isCompact_transportationPolytope 1 1 1 1
    have hFin : {σ.permMatrix ℝ | σ : Equiv.Perm ι}.Finite :=
      Set.finite_range (fun σ : Equiv.Perm ι ↦ σ.permMatrix ℝ)
    have hHull : (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) =
        convexHull ℝ {σ.permMatrix ℝ | σ : Equiv.Perm ι} :=
      eq_convexHull_of_isCompact_convex_extremePoints_eq hComp convex_doublyStochastic hFin
        extremePoints_doublyStochastic_eq_permMatrix
    have hG_hull : G ∈ convexHull ℝ {σ.permMatrix ℝ | σ : Equiv.Perm ι} := hHull ▸ hG
    obtain ⟨κ, hfin, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hG_hull
    let e : κ ≃ Fin (@Fintype.card κ hfin) := @Fintype.equivFin κ hfin
    refine ⟨@Fintype.card κ hfin, z ∘ e.symm, w ∘ e.symm,
      fun r ↦ hz (e.symm r), fun r ↦ hw0 (e.symm r),
      (Equiv.sum_comp e.symm w).trans hw1, ?_⟩
    exact ((Equiv.sum_comp e.symm fun k ↦ w k • z k).trans hsum).symm
  · rintro ⟨N, P, α, hP, hα0, hα1, rfl⟩
    refine convex_doublyStochastic.sum_mem (fun r _ ↦ hα0 r) hα1 fun r _ ↦ ?_
    obtain ⟨σ, hσ⟩ := hP r
    rw [← hσ]
    exact permMatrix_mem_doublyStochastic

end BirkhoffVonNeumann

/-! ### 2. Section 3: Exact-marginal extreme points and convex hulls -/

section ExactPolytopeHull
variable {μ ν : Type*} [Fintype μ] [Fintype ν]

/-- In any matrix `A ∈ exactTransportationPolytope R C`, if row `i` contains a fractional entry at
column `j`, then row `i` contains a fractional entry at some other column `j₂ ≠ j`. -/
theorem exists_other_isFractionalEntry_row_of_mem_exactTransportationPolytope
    {R : μ → ℤ} {C : ν → ℤ} {A : Matrix μ ν ℝ}
    (hA : A ∈ exactTransportationPolytope R C) {i : μ} {j : ν}
    (hij : IsFractionalEntry A i j) :
    ∃ j₂ : ν, j₂ ≠ j ∧ IsFractionalEntry A i j₂ := by
  by_contra hno
  push Not at hno
  obtain ⟨h01, hR, _⟩ := mem_exactTransportationPolytope_iff.mp hA
  have huniq : ∃! j' : ν, 0 < A i j' ∧ A i j' < 1 := by
    refine ⟨j, isFractionalEntry_iff.mp hij, fun j' hj' ↦ ?_⟩
    by_contra hne
    exact hno j' hne (isFractionalEntry_iff.mpr hj')
  refine not_exists_int_cast_row_sum_of_unique_fractional h01 huniq ⟨R i, ?_⟩
  simpa only [rowSumVec_apply] using hR i

/-- In any matrix `A ∈ exactTransportationPolytope R C`, if column `j` contains a fractional entry
at row `i`, then column `j` contains a fractional entry at some other row `i₂ ≠ i`. -/
theorem exists_other_isFractionalEntry_col_of_mem_exactTransportationPolytope
    {R : μ → ℤ} {C : ν → ℤ} {A : Matrix μ ν ℝ}
    (hA : A ∈ exactTransportationPolytope R C) {i : μ} {j : ν}
    (hij : IsFractionalEntry A i j) :
    ∃ i₂ : μ, i₂ ≠ i ∧ IsFractionalEntry A i₂ j := by
  have hijT : IsFractionalEntry Aᵀ j i := by
    simpa only [isFractionalEntry_iff, transpose_apply] using hij
  obtain ⟨i₂, hne, hi₂⟩ := exists_other_isFractionalEntry_row_of_mem_exactTransportationPolytope
    (transpose_mem_exactTransportationPolytope_iff.mpr hA) hijT
  exact ⟨i₂, hne, by simpa only [isFractionalEntry_iff, transpose_apply] using hi₂⟩

private lemma exists_distinct_openSegment_exact_of_isFractionalEntry
    {R : μ → ℤ} {C : ν → ℤ} {A : Matrix μ ν ℝ}
    (hA : A ∈ exactTransportationPolytope R C) {i : μ} {j : ν}
    (hij : IsFractionalEntry A i j) :
    ∃ E₁ E₂ : Matrix μ ν ℝ,
      E₁ ≠ E₂ ∧
      A ∈ openSegment ℝ E₁ E₂ ∧
      E₁ ∈ exactTransportationPolytope R C ∧
      E₂ ∈ exactTransportationPolytope R C ∧
      entrySum E₁ = entrySum A ∧
      entrySum E₂ = entrySum A := by
  obtain ⟨h01, hR, hC⟩ := mem_exactTransportationPolytope_iff.mp hA
  have hnot : ¬ (SimpleGraph.bipartiteOfRel (fun i' j' ↦ 0 < A i' j' ∧ A i' j' < 1)).IsAcyclic := by
    rw [← isFractionalEntry_eq_and A]
    exact not_isAcyclic_bipartiteOfRel_of_exists_other
      (exists_other_isFractionalEntry_row_of_mem_exactTransportationPolytope hA)
      (exists_other_isFractionalEntry_col_of_mem_exactTransportationPolytope hA) hij
  obtain ⟨E₁, E₂, hne, hseg, hE₁_01, hE₂_01, hE₁_row, hE₂_row, hE₁_col, hE₂_col, hE₁_sum,
      hE₂_sum⟩ := exists_cycle_perturbation_of_not_isAcyclic h01 hnot
  refine ⟨E₁, E₂, hne, hseg, ?_, ?_, ?_, ?_⟩
  · rw [mem_exactTransportationPolytope_iff]
    exact ⟨hE₁_01, fun i' ↦ by rw [rowSumVec_apply, hE₁_row i', ← rowSumVec_apply, hR i'],
      fun j' ↦ by rw [colSumVec_apply, hE₁_col j', ← colSumVec_apply, hC j']⟩
  · rw [mem_exactTransportationPolytope_iff]
    exact ⟨hE₂_01, fun i' ↦ by rw [rowSumVec_apply, hE₂_row i', ← rowSumVec_apply, hR i'],
      fun j' ↦ by rw [colSumVec_apply, hE₂_col j', ← colSumVec_apply, hC j']⟩
  · rw [entrySum_def, entrySum_def, hE₁_sum]
  · rw [entrySum_def, entrySum_def, hE₂_sum]

/-- The extreme points of `exactTransportationPolytope R C` are precisely the `{0, 1}`-valued
matrices in `binaryExactTransportationMatrices R C`. -/
theorem extremePoints_exactTransportationPolytope (R : μ → ℤ) (C : ν → ℤ) :
    (exactTransportationPolytope R C).extremePoints ℝ = binaryExactTransportationMatrices R C := by
  refine Set.Subset.antisymm (fun A hExt ↦ ?_) (fun A hBin ↦ ?_)
  · have hA : A ∈ exactTransportationPolytope R C := extremePoints_subset hExt
    rw [mem_binaryExactTransportationMatrices_iff]
    refine ⟨hA, ?_⟩
    by_contra hnot
    have h01 := (mem_exactTransportationPolytope_iff.mp hA).1
    obtain ⟨i, j, hij⟩ := (not_isZeroOneValued_iff_exists_isFractionalEntry h01).mp hnot
    obtain ⟨E₁, E₂, hne, hseg, hE₁, hE₂, _, _⟩ :=
      exists_distinct_openSegment_exact_of_isFractionalEntry hA hij
    obtain ⟨h1, h2⟩ := (mem_extremePoints.mp hExt).2 E₁ hE₁ E₂ hE₂ hseg
    exact hne (h1.trans h2.symm)
  · rw [exactTransportationPolytope_def]
    rw [binaryExactTransportationMatrices_def] at hBin
    exact mem_extremePoints_transportationPolytope_of_mem_binary hBin

/-- Every exact-marginal `[0, 1]`-bounded transportation polytope `exactTransportationPolytope R C`
equals the convex hull of `binaryExactTransportationMatrices R C`. -/
theorem exactTransportationPolytope_eq_convexHull (R : μ → ℤ) (C : ν → ℤ) :
    exactTransportationPolytope R C = convexHull ℝ (binaryExactTransportationMatrices R C) := by
  refine eq_convexHull_of_isCompact_convex_extremePoints_eq ?_ ?_ ?_
    (extremePoints_exactTransportationPolytope R C)
  · rw [exactTransportationPolytope_def]
    exact isCompact_transportationPolytope R R C C
  · rw [exactTransportationPolytope_def]
    exact convex_transportationPolytope R R C C
  · rw [binaryExactTransportationMatrices_def]
    exact finite_binaryTransportationMatrices R R C C

/-- The extreme points of `exactTransportationPolytopeFixedSum k R C` are precisely the `{0, 1}`
matrices in `binaryExactTransportationMatricesFixedSum k R C`. -/
theorem extremePoints_exactTransportationPolytopeFixedSum (k : ℤ) (R : μ → ℤ) (C : ν → ℤ) :
    (exactTransportationPolytopeFixedSum k R C).extremePoints ℝ =
      binaryExactTransportationMatricesFixedSum k R C := by
  refine Set.Subset.antisymm (fun A hExt ↦ ?_) (fun A hBin ↦ ?_)
  · have hA : A ∈ exactTransportationPolytopeFixedSum k R C := extremePoints_subset hExt
    rw [mem_binaryExactTransportationMatricesFixedSum_iff]
    refine ⟨hA, ?_⟩
    by_contra hnot
    obtain ⟨hA_exact, hA_sum⟩ := mem_exactTransportationPolytopeFixedSum_iff.mp hA
    have h01 := (mem_exactTransportationPolytope_iff.mp hA_exact).1
    obtain ⟨i, j, hij⟩ := (not_isZeroOneValued_iff_exists_isFractionalEntry h01).mp hnot
    obtain ⟨E₁, E₂, hne, hseg, hE₁, hE₂, hE₁_sum, hE₂_sum⟩ :=
      exists_distinct_openSegment_exact_of_isFractionalEntry hA_exact hij
    have hE₁_fix : E₁ ∈ exactTransportationPolytopeFixedSum k R C :=
      mem_exactTransportationPolytopeFixedSum_iff.mpr ⟨hE₁, hE₁_sum.trans hA_sum⟩
    have hE₂_fix : E₂ ∈ exactTransportationPolytopeFixedSum k R C :=
      mem_exactTransportationPolytopeFixedSum_iff.mpr ⟨hE₂, hE₂_sum.trans hA_sum⟩
    obtain ⟨h1, h2⟩ := (mem_extremePoints.mp hExt).2 E₁ hE₁_fix E₂ hE₂_fix hseg
    exact hne (h1.trans h2.symm)
  · rw [exactTransportationPolytopeFixedSum_def]
    rw [binaryExactTransportationMatricesFixedSum_def] at hBin
    exact mem_extremePoints_transportationPolytopeFixedSum_of_mem_binary hBin

/-- Every fixed-sum exact-marginal transportation polytope
`exactTransportationPolytopeFixedSum k R C` equals the convex hull of
`binaryExactTransportationMatricesFixedSum k R C`. -/
theorem exactTransportationPolytopeFixedSum_eq_convexHull (k : ℤ) (R : μ → ℤ) (C : ν → ℤ) :
    exactTransportationPolytopeFixedSum k R C =
      convexHull ℝ (binaryExactTransportationMatricesFixedSum k R C) := by
  refine eq_convexHull_of_isCompact_convex_extremePoints_eq ?_ ?_ ?_
    (extremePoints_exactTransportationPolytopeFixedSum k R C)
  · rw [exactTransportationPolytopeFixedSum_def]
    exact isCompact_transportationPolytopeFixedSum k R R C C
  · rw [exactTransportationPolytopeFixedSum_def]
    exact convex_transportationPolytopeFixedSum k R R C C
  · rw [binaryExactTransportationMatricesFixedSum_def]
    exact finite_binaryTransportationMatricesFixedSum k R R C C

/-- Combined convex-hull characterization for both `exactTransportationPolytope R C` and
`exactTransportationPolytopeFixedSum k R C`. -/
theorem exactTransportationPolytope_convexHull_and_fixedSum (k : ℤ) (R : μ → ℤ) (C : ν → ℤ) :
    exactTransportationPolytope R C = convexHull ℝ (binaryExactTransportationMatrices R C) ∧
      exactTransportationPolytopeFixedSum k R C =
        convexHull ℝ (binaryExactTransportationMatricesFixedSum k R C) :=
  ⟨exactTransportationPolytope_eq_convexHull R C,
    exactTransportationPolytopeFixedSum_eq_convexHull k R C⟩

end ExactPolytopeHull

/-! ### 3. Section 3 nonemptiness counterexample and sharp characterizations -/

section ExactNonemptiness

/-- Explicit `3 × 3` counterexample `R = ![3, 3, 1]`, `C = ![3, 3, 1]`, `k = 7`: all coordinates lie
in `[1, 3]` and `∑ i, R i = ∑ j, C j = 7 = k`, yet both `exactTransportationPolytope R C` and
`exactTransportationPolytopeFixedSum k R C` are empty. -/
theorem counterexample_exactTransportationPolytope_sum_eq_empty :
    let R : Fin 3 → ℤ := ![3, 3, 1]
    let C : Fin 3 → ℤ := ![3, 3, 1]
    let k : ℤ := 7
    (∀ i, 1 ≤ R i ∧ R i ≤ 3) ∧
      (∀ j, 1 ≤ C j ∧ C j ≤ 3) ∧
      ∑ i, R i = ∑ j, C j ∧
      k = ∑ i, R i ∧
      exactTransportationPolytope R C = ∅ ∧
      exactTransportationPolytopeFixedSum k R C = ∅ := by
  dsimp only
  have hbounds : ∀ i : Fin 3, 1 ≤ (![3, 3, 1] : Fin 3 → ℤ) i ∧ (![3, 3, 1] : Fin 3 → ℤ) i ≤ 3 := by
    intro i
    fin_cases i <;> decide
  have hempty : exactTransportationPolytope (![3, 3, 1] : Fin 3 → ℤ) ![3, 3, 1] = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro A hA
    obtain ⟨h01, hR, hC⟩ := mem_exactTransportationPolytope_iff.mp hA
    have hr0 : A 0 0 + A 0 1 + A 0 2 = 3 := by
      simpa [rowSumVec_apply, Fin.sum_univ_three] using hR 0
    have hr1 : A 1 0 + A 1 1 + A 1 2 = 3 := by
      simpa [rowSumVec_apply, Fin.sum_univ_three] using hR 1
    have hc2 : A 0 2 + A 1 2 + A 2 2 = 1 := by
      simpa [colSumVec_apply, Fin.sum_univ_three] using hC 2
    have h00 : A 0 0 ≤ 1 := (h01 0 0).2
    have h01' : A 0 1 ≤ 1 := (h01 0 1).2
    have h10 : A 1 0 ≤ 1 := (h01 1 0).2
    have h11 : A 1 1 ≤ 1 := (h01 1 1).2
    have h22 : 0 ≤ A 2 2 := (h01 2 2).1
    linarith
  refine ⟨hbounds, hbounds, rfl, by decide, hempty, ?_⟩
  exact Set.eq_empty_of_subset
    (exactTransportationPolytopeFixedSum_subset_exactTransportationPolytope 7 _ _) hempty

section GeneralTypes
variable {μ ν : Type*} [Fintype μ] [Fintype ν]

/-- If `exactTransportationPolytope R C` is nonempty, then the total row sum `∑ i, R i` equals the
total column sum `∑ j, C j`. -/
theorem sum_eq_of_exactTransportationPolytope_nonempty {R : μ → ℤ} {C : ν → ℤ}
    (hne : (exactTransportationPolytope R C).Nonempty) :
    ∑ i, R i = ∑ j, C j := by
  obtain ⟨A, hA⟩ := hne
  obtain ⟨_, hR, hC⟩ := mem_exactTransportationPolytope_iff.mp hA
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sum, Int.cast_sum, ← Finset.sum_congr rfl fun i _ ↦ hR i,
    ← Finset.sum_congr rfl fun j _ ↦ hC j, sum_rowSumVec_eq_entrySum, sum_colSumVec_eq_entrySum]

private lemma row_bounds_of_mem_exactTransportationPolytope {R : μ → ℤ} {C : ν → ℤ}
    {A : Matrix μ ν ℝ} (hA : A ∈ exactTransportationPolytope R C) (i : μ) :
    0 ≤ R i ∧ R i ≤ Fintype.card ν := by
  obtain ⟨h01, hR, _⟩ := mem_exactTransportationPolytope_iff.mp hA
  have hlo : (0 : ℝ) ≤ (R i : ℝ) := by
    rw [← hR i, rowSumVec_apply]
    exact Finset.sum_nonneg fun j _ ↦ (h01 i j).1
  have hhi : (R i : ℝ) ≤ ((Fintype.card ν : ℤ) : ℝ) := by
    rw [← hR i, rowSumVec_apply, Int.cast_natCast]
    calc
      ∑ j : ν, A i j ≤ ∑ _j : ν, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (h01 i j).2
      _ = (Fintype.card ν : ℝ) := by simp
  exact ⟨Int.cast_nonneg_iff.mp hlo, Int.cast_le.mp hhi⟩

/-- If `exactTransportationPolytope R C` is nonempty, then every row sum `R i` lies in
`[0, Fintype.card ν]` and every column sum `C j` lies in `[0, Fintype.card μ]`. -/
theorem bounds_of_exactTransportationPolytope_nonempty {R : μ → ℤ} {C : ν → ℤ}
    (hne : (exactTransportationPolytope R C).Nonempty) :
    (∀ i, 0 ≤ R i ∧ R i ≤ Fintype.card ν) ∧
      (∀ j, 0 ≤ C j ∧ C j ≤ Fintype.card μ) := by
  obtain ⟨A, hA⟩ := hne
  exact ⟨row_bounds_of_mem_exactTransportationPolytope hA,
    row_bounds_of_mem_exactTransportationPolytope
      (transpose_mem_exactTransportationPolytope_iff.mpr hA)⟩

/-- Sufficient condition validating the rank-one construction: if `R` and `C` are nonnegative with
`∑ i, R i = ∑ j, C j` and `R i * C j ≤ ∑ i', R i'` for all `i, j`, then
`exactTransportationPolytope R C` is nonempty. -/
theorem exactTransportationPolytope_nonempty_of_mul_le_sum {R : μ → ℤ} {C : ν → ℤ}
    (hR : ∀ i, 0 ≤ R i) (hC : ∀ j, 0 ≤ C j) (hsum : ∑ i, R i = ∑ j, C j)
    (hmul : ∀ i j, R i * C j ≤ ∑ i', R i') :
    (exactTransportationPolytope R C).Nonempty := by
  let S : ℤ := ∑ i', R i'
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hR i
  rcases hS_nonneg.eq_or_lt with hS0 | hS_pos
  · refine ⟨0, mem_exactTransportationPolytope_iff.mpr ⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩⟩
    · intro i
      have hRi0 : R i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hR i').mp hS0.symm i (Finset.mem_univ i)
      simp [hRi0]
    · intro j
      have hCsum0 : ∑ j', C j' = 0 := hsum.symm.trans hS0.symm
      have hCj0 : C j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hC j').mp hCsum0 j (Finset.mem_univ j)
      simp [hCj0]
  · have hS_real_pos : (0 : ℝ) < (S : ℝ) := Int.cast_pos.mpr hS_pos
    let A : Matrix μ ν ℝ := Matrix.of fun i j ↦ (R i : ℝ) * (C j : ℝ) / (S : ℝ)
    refine ⟨A, mem_exactTransportationPolytope_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · simp only [A, of_apply]
      have hnum_nonneg : 0 ≤ (R i : ℝ) * (C j : ℝ) :=
        mul_nonneg (Int.cast_nonneg_iff.mpr (hR i)) (Int.cast_nonneg_iff.mpr (hC j))
      have hnum_le : (R i : ℝ) * (C j : ℝ) ≤ (S : ℝ) := by
        exact_mod_cast hmul i j
      exact ⟨div_nonneg hnum_nonneg hS_real_pos.le, (div_le_one hS_real_pos).mpr hnum_le⟩
    · simp only [A, rowSumVec_apply, of_apply, ← Finset.sum_div, ← Finset.mul_sum]
      have hsumC : ∑ j, (C j : ℝ) = (S : ℝ) := by
        rw [← Int.cast_sum, ← hsum]
      rw [hsumC, mul_div_cancel_right₀ _ hS_real_pos.ne']
    · simp only [A, colSumVec_apply, of_apply, ← Finset.sum_div, ← Finset.sum_mul]
      have hsumR : ∑ i, (R i : ℝ) = (S : ℝ) := (Int.cast_sum _ _).symm
      rw [hsumR, mul_div_cancel_left₀ _ hS_real_pos.ne']

/-- The polytope `exactTransportationPolytope R C` is nonempty if and only if its `{0, 1}` subset
`binaryExactTransportationMatrices R C` is nonempty. -/
theorem exactTransportationPolytope_nonempty_iff_binary_nonempty {R : μ → ℤ} {C : ν → ℤ} :
    (exactTransportationPolytope R C).Nonempty ↔
      (binaryExactTransportationMatrices R C).Nonempty := by
  rw [exactTransportationPolytope_eq_convexHull R C, convexHull_nonempty_iff]

/-- Whenever `k = ∑ i, R i`, the fixed-sum slice `exactTransportationPolytopeFixedSum k R C`
coincides with `exactTransportationPolytope R C`. -/
theorem exactTransportationPolytopeFixedSum_eq_of_eq_sum {k : ℤ} {R : μ → ℤ} {C : ν → ℤ}
    (hk : k = ∑ i, R i) :
    exactTransportationPolytopeFixedSum k R C = exactTransportationPolytope R C := by
  ext A
  rw [mem_exactTransportationPolytopeFixedSum_iff, and_iff_left_iff_imp]
  intro hA
  have hR := (mem_exactTransportationPolytope_iff.mp hA).2.1
  rw [← sum_rowSumVec_eq_entrySum, Finset.sum_congr rfl fun i _ ↦ hR i, hk, Int.cast_sum]

/-- The fixed-sum exact transportation polytope `exactTransportationPolytopeFixedSum k R C` is
nonempty if and only if `exactTransportationPolytope R C` is nonempty and `k = ∑ i, R i`. -/
theorem exactTransportationPolytopeFixedSum_nonempty_iff (k : ℤ) (R : μ → ℤ) (C : ν → ℤ) :
    (exactTransportationPolytopeFixedSum k R C).Nonempty ↔
      (exactTransportationPolytope R C).Nonempty ∧ k = ∑ i, R i := by
  refine ⟨fun ⟨A, hA⟩ ↦ ?_, fun ⟨hne, hk⟩ ↦ ?_⟩
  · obtain ⟨hA_exact, hA_sum⟩ := mem_exactTransportationPolytopeFixedSum_iff.mp hA
    refine ⟨⟨A, hA_exact⟩, ?_⟩
    have hR := (mem_exactTransportationPolytope_iff.mp hA_exact).2.1
    apply Int.cast_injective (α := ℝ)
    rw [← hA_sum, ← sum_rowSumVec_eq_entrySum, Finset.sum_congr rfl fun i _ ↦ hR i, Int.cast_sum]
  · rwa [exactTransportationPolytopeFixedSum_eq_of_eq_sum hk]

end GeneralTypes

/-- **Gale–Ryser cut characterization of nonemptiness**: for natural-number marginals
`R : Fin n → ℕ` and `C : Fin m → ℕ`, the exact transportation polytope
`exactTransportationPolytope (fun i ↦ (R i : ℤ)) (fun j ↦ (C j : ℤ))` is nonempty if and only if
`∑ i, R i = ∑ j, C j` and `∑ i ∈ I, R i ≤ I.card * J.card + ∑ j ∈ Jᶜ, C j` for all subsets
`I ⊆ Fin n` and `J ⊆ Fin m`. -/
theorem exactTransportationPolytope_nonempty_iff_forall_cut {n m : ℕ}
    (R : Fin n → ℕ) (C : Fin m → ℕ) :
    (exactTransportationPolytope (fun i ↦ (R i : ℤ)) (fun j ↦ (C j : ℤ))).Nonempty ↔
      ∑ i, R i = ∑ j, C j ∧
        ∀ (I : Finset (Fin n)) (J : Finset (Fin m)),
          ∑ i ∈ I, R i ≤ I.card * J.card + ∑ j ∈ Jᶜ, C j := by
  classical
  refine ⟨fun hne ↦ ?_, fun ⟨hsum, hcut⟩ ↦ ?_⟩
  · have hsumZ := sum_eq_of_exactTransportationPolytope_nonempty hne
    have hsum : ∑ i, R i = ∑ j, C j := by
      apply Nat.cast_injective (R := ℤ)
      simpa only [Nat.cast_sum] using hsumZ
    obtain ⟨A, hA_bin⟩ := exactTransportationPolytope_nonempty_iff_binary_nonempty.mp hne
    obtain ⟨hA_exact, hA_01⟩ := mem_binaryExactTransportationMatrices_iff.mp hA_bin
    obtain ⟨_, hR_sum, hC_sum⟩ := mem_exactTransportationPolytope_iff.mp hA_exact
    let B : Matrix (Fin n) (Fin m) ℕ := Matrix.of fun i j ↦ if A i j = 1 then 1 else 0
    have hBA : ∀ i j, (B i j : ℝ) = A i j := fun i j ↦ by
      simp only [B, of_apply]
      rcases isZeroOneValued_iff.mp hA_01 i j with h0 | h1
      · simp [h0]
      · simp [h1]
    have hB_01 : B.IsZeroOneValued := isZeroOneValued_iff.mpr fun i j ↦ by
      simp only [B, of_apply]
      split_ifs <;> simp
    have hB_row : ∀ i, ∑ j, B i j = R i := fun i ↦ by
      apply Nat.cast_injective (R := ℝ)
      rw [Nat.cast_sum, Finset.sum_congr rfl fun j _ ↦ hBA i j, ← rowSumVec_apply, hR_sum i,
        Int.cast_natCast]
    have hB_col : ∀ j, ∑ i, B i j = C j := fun j ↦ by
      apply Nat.cast_injective (R := ℝ)
      rw [Nat.cast_sum, Finset.sum_congr rfl fun i _ ↦ hBA i j, ← colSumVec_apply, hC_sum j,
        Int.cast_natCast]
    exact ⟨hsum, (exists_isZeroOneValued_iff_forall_cut hsum).mp ⟨B, hB_01, hB_row, hB_col⟩⟩
  · obtain ⟨B, hB_01, hB_row, hB_col⟩ := (exists_isZeroOneValued_iff_forall_cut hsum).mpr hcut
    let A : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ (B i j : ℝ)
    refine exactTransportationPolytope_nonempty_iff_binary_nonempty.mpr ⟨A, ?_⟩
    rw [mem_binaryExactTransportationMatrices_iff, mem_exactTransportationPolytope_iff]
    refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩, isZeroOneValued_iff.mpr fun i j ↦ ?_⟩
    · simp only [A, of_apply]
      rcases isZeroOneValued_iff.mp hB_01 i j with h0 | h1
      · simp [h0]
      · simp [h1]
    · simp only [A, rowSumVec_apply, of_apply, ← Nat.cast_sum, hB_row i, Int.cast_natCast]
    · simp only [A, colSumVec_apply, of_apply, ← Nat.cast_sum, hB_col j, Int.cast_natCast]
    · simp only [A, of_apply]
      rcases isZeroOneValued_iff.mp hB_01 i j with h0 | h1
      · simp [h0]
      · simp [h1]

end ExactNonemptiness

end Papers.arxiv_2404_16791
