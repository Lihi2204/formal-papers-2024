module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Bruno, Ugo Vaccaro, "A Note on
   Equivalent Conditions for Majorization", arXiv:2405.07787 (v1),
   https://arxiv.org/abs/2405.07787v1, DOI: https://doi.org/10.3934/math.2024419. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07787.Preliminaries
public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Majorization by Lower Triangular Row-Stochastic Matrices and $A$-Transforms

This module formalizes Section 3 of Roberto Bruno and Ugo Vaccaro,
*A Note on Equivalent Conditions for Majorization*, `arXiv:2405.07787v1`:

1. **Majorization by lower triangular row-stochastic matrices (`Section 3`)**: elementary lower
   triangular $A$-transforms (`aAuxMatrix`, `aTransformMatrix`, `IsATransformMatrix`), their
   coordinatewise row-vector action and lower triangular row-stochastic properties, closure of
   lower triangular row-stochastic matrices (`IsLowerTriangularRowStochastic`) and column-stochastic
   matrices under matrix multiplication (`lemma_matrix_mul`, `colStochastic_mul_mem`), the
   constructive greedy $A$-transform algorithm with its off-diagonal sparsity invariant, and the
   main equivalence and sparsity theorems (`theorem_l_transforms`, `corollary_n_minus_1`,
   `theorem_lower_triangular`, `corollary_lower_triangular_sparse`, `theorem_equivalence_A`).
2. **Worked four-dimensional example (`Example 3.7`)**: explicit verification of the two-step
   $A$-transform factorization `exampleL = exampleA1 * exampleA2` mapping
   `exampleX = ![3/10, 3/10, 3/10, 1/10]` to `exampleY = ![3/5, 1/5, 1/10, 1/10]`, together with
   explicit matrix forms (`exampleA1_eq`, `exampleA2_eq`, `exampleL_eq`), its explicit inverse
   `exampleLInv`, and proof that `exampleLInv` is not doubly stochastic.

## Main declarations

* `Papers.arxiv_2405_07787.aAuxMatrix`, `Papers.arxiv_2405_07787.aTransformMatrix`,
  `Papers.arxiv_2405_07787.IsATransformMatrix`,
  `Papers.arxiv_2405_07787.IsLowerTriangularRowStochastic`,
  `Papers.arxiv_2405_07787.DerivedByATransforms`,
  `Papers.arxiv_2405_07787.DerivedByATransformsBound`
* `Papers.arxiv_2405_07787.theorem_l_transforms`,
  `Papers.arxiv_2405_07787.corollary_n_minus_1`,
  `Papers.arxiv_2405_07787.lemma_matrix_mul`,
  `Papers.arxiv_2405_07787.theorem_lower_triangular`,
  `Papers.arxiv_2405_07787.corollary_lower_triangular_sparse`,
  `Papers.arxiv_2405_07787.theorem_equivalence_A`
* `Papers.arxiv_2405_07787.exampleX`, `Papers.arxiv_2405_07787.exampleY`,
  `Papers.arxiv_2405_07787.exampleA1`, `Papers.arxiv_2405_07787.exampleA2`,
  `Papers.arxiv_2405_07787.exampleL`, `Papers.arxiv_2405_07787.exampleLInv`

## Source correspondence

Read against `main.tex` (Section 3, lines 195–601):

* Section 3 $A$-transforms:
  `aAuxMatrix`, `aTransformMatrix`, `IsATransformMatrix`,
  `vecMul_aTransformMatrix_apply_left`, `vecMul_aTransformMatrix_apply_right`,
  `vecMul_aTransformMatrix_apply_of_ne`, `aTransformMatrix_nonneg`,
  `aTransformMatrix_isLowerTriangular`, `aTransformMatrix_mem_rowStochastic`.
* Theorem 3.1:
  `DerivedByATransforms`, `theorem_l_transforms`, `theorem_l_transforms_majorizedBy`.
* Corollary 3.2:
  `DerivedByATransformsBound`, `corollary_n_minus_1`, `corollary_n_minus_1_majorizedBy`.
* Lemma 3.3 and column-stochastic remark:
  `IsLowerTriangularRowStochastic`, `lemma_matrix_mul`, `colStochastic_mul_mem`.
* Theorem 3.4:
  `theorem_lower_triangular`, `theorem_lower_triangular_majorizedBy`.
* Corollary 3.5:
  `corollary_lower_triangular_sparse`, `corollary_lower_triangular_sparse_majorizedBy`.
* Theorem 3.6:
  `theorem_equivalence_A`, `theorem_equivalence_A_majorizedBy`.
* Example 3.7:
  `exampleX`, `exampleY`, `exampleA1`, `exampleA2`, `exampleL`, `exampleLInv`,
  `exampleX_prefixMajorizedBy_exampleY`, `exampleA1_eq`, `exampleA2_eq`,
  `exampleX_vecMul_exampleL`, `exampleL_eq`,
  `exampleL_mul_exampleLInv`, `exampleLInv_not_mem_doublyStochastic`.

## Formalization Notes

None.
-/

public section

open Finset Function Matrix

namespace Papers.arxiv_2405_07787

/-! ### 1. Section 3: $A$-transforms and lower triangular row-stochastic matrices -/

section LowerTriangularMajorization

variable {n : ℕ}

/-- The auxiliary two-entry matrix `X` of an $A$-transform for indices `(i, j)` and scalar `t`,
with entry `t` at `(j, i)`, `-t` at `(j, j)`, and `0` elsewhere. -/
noncomputable def aAuxMatrix (i j : Fin n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.single j i t - Matrix.single j j t

/-- Definitional expansion of `aAuxMatrix`. -/
theorem aAuxMatrix_def (i j : Fin n) (t : ℝ) :
    aAuxMatrix i j t = Matrix.single j i t - Matrix.single j j t := by
  rfl

/-- Explicit entry formula for `aAuxMatrix i j t`. -/
theorem aAuxMatrix_apply (i j : Fin n) (t : ℝ) (l m : Fin n) :
    aAuxMatrix i j t l m =
      (if j = l ∧ i = m then t else 0) - if j = l ∧ j = m then t else 0 := by
  rfl

/-- The $A$-transform matrix `A = 1 + aAuxMatrix i j t`. -/
noncomputable def aTransformMatrix (i j : Fin n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + aAuxMatrix i j t

/-- Definitional expansion of `aTransformMatrix`. -/
theorem aTransformMatrix_def (i j : Fin n) (t : ℝ) :
    aTransformMatrix i j t = 1 + aAuxMatrix i j t := by
  rfl

/-- Explicit entry formula for `aTransformMatrix i j t`. -/
theorem aTransformMatrix_apply (i j : Fin n) (t : ℝ) (l m : Fin n) :
    aTransformMatrix i j t l m =
      (if l = m then 1 else 0) +
        ((if j = l ∧ i = m then t else 0) - if j = l ∧ j = m then t else 0) := by
  rfl

/-- A matrix `A` is an $A$-transform matrix if `A = aTransformMatrix i j t` for some indices
`i < j` and parameter `t ∈ [0, 1]`. -/
def IsATransformMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (i j : Fin n) (t : ℝ), i < j ∧ 0 ≤ t ∧ t ≤ 1 ∧ A = aTransformMatrix i j t

/-- Definitional expansion of `IsATransformMatrix`. -/
theorem isATransformMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) :
    IsATransformMatrix A ↔
      ∃ (i j : Fin n) (t : ℝ), i < j ∧ 0 ≤ t ∧ t ≤ 1 ∧ A = aTransformMatrix i j t := by
  rfl

@[simp, grind =]
theorem isATransformMatrix_iff {A : Matrix (Fin n) (Fin n) ℝ} :
    IsATransformMatrix A ↔
      ∃ (i j : Fin n) (t : ℝ), i < j ∧ 0 ≤ t ∧ t ≤ 1 ∧ A = aTransformMatrix i j t := by
  rfl

private lemma vecMul_single (x : Fin n → ℝ) (j i : Fin n) (t : ℝ) :
    x ᵥ* Matrix.single j i t = Pi.single i (t * x j) := by
  ext m
  simp only [vecMul, dotProduct, Matrix.single_apply]
  by_cases him : i = m
  · subst him
    rw [Pi.single_eq_same, Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro l _ hlj
      simp [hlj.symm]
    · intro hj
      exact False.elim (hj (mem_univ j))
  · rw [Pi.single_eq_of_ne' him]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [him]

/-- Row-vector multiplication by `aTransformMatrix i j t` adds `t * x j` to coordinate `i` and
subtracts `t * x j` from coordinate `j`. -/
theorem vecMul_aTransformMatrix (x : Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    x ᵥ* aTransformMatrix i j t =
      x + Pi.single i (t * x j) - Pi.single j (t * x j) := by
  rw [aTransformMatrix_def, aAuxMatrix_def, vecMul_add, vecMul_sub, vecMul_one,
    vecMul_single, vecMul_single, add_sub_assoc]

/-- Evaluation of `x ᵥ* aTransformMatrix i j t` at index `i` when `i ≠ j`. -/
@[simp, grind =]
theorem vecMul_aTransformMatrix_apply_left (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    (x ᵥ* aTransformMatrix i j t) i = x i + t * x j := by
  rw [vecMul_aTransformMatrix]
  simp [hij]

/-- Evaluation of `x ᵥ* aTransformMatrix i j t` at index `j` when `i ≠ j`. -/
@[simp, grind =]
theorem vecMul_aTransformMatrix_apply_right (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    (x ᵥ* aTransformMatrix i j t) j = x j - t * x j := by
  rw [vecMul_aTransformMatrix]
  simp [hij.symm]

/-- Evaluation of `x ᵥ* aTransformMatrix i j t` at any index `m ∉ {i, j}`. -/
@[simp, grind =]
theorem vecMul_aTransformMatrix_apply_of_ne (x : Fin n → ℝ) {i j m : Fin n} (t : ℝ)
    (hmi : m ≠ i) (hmj : m ≠ j) :
    (x ᵥ* aTransformMatrix i j t) m = x m := by
  rw [vecMul_aTransformMatrix]
  simp [hmi, hmj]

/-- Row-vector multiplication by `aTransformMatrix i j t` equals
`TauCeti.robinHood x j i (t * x j)`. -/
theorem vecMul_aTransformMatrix_eq_robinHood (x : Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    x ᵥ* aTransformMatrix i j t = TauCeti.robinHood x j i (t * x j) := by
  ext m
  rcases eq_or_ne i j with rfl | hij
  · simp [vecMul_aTransformMatrix]
  · by_cases hmi : m = i
    · subst hmi
      rw [vecMul_aTransformMatrix_apply_left x hij, TauCeti.robinHood_apply_right x hij.symm]
    · by_cases hmj : m = j
      · subst hmj
        rw [vecMul_aTransformMatrix_apply_right x hij, TauCeti.robinHood_apply_left x hij.symm]
      · rw [vecMul_aTransformMatrix_apply_of_ne x t hmi hmj,
          TauCeti.robinHood_apply_of_ne x hmj hmi]

/-- For `t ∈ [0, 1]`, all entries of `aTransformMatrix i j t` are nonnegative. -/
theorem aTransformMatrix_nonneg (i j : Fin n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (l m : Fin n) :
    0 ≤ aTransformMatrix i j t l m := by
  rw [aTransformMatrix_apply]
  by_cases hjl : j = l
  · subst hjl
    by_cases hjm : j = m
    · subst hjm
      by_cases hij : i = j <;> simp [hij, ht1]
    · by_cases him : i = m <;> simp [hjm, him, ht0]
  · by_cases hlm : l = m
    · subst hlm; simp [hjl]
    · simp [hjl, hlm]

/-- For `i < j`, `aTransformMatrix i j t` is lower triangular. -/
theorem aTransformMatrix_isLowerTriangular {i j : Fin n} (hij : i < j) (t : ℝ) :
    (aTransformMatrix i j t).IsLowerTriangular := by
  intro l m hlm
  have hlt : l < m := hlm
  rw [aTransformMatrix_apply]
  have hne : l ≠ m := hlt.ne
  have h1 : ¬(j = l ∧ i = m) := by
    rintro ⟨rfl, rfl⟩
    exact lt_asymm hij hlt
  have h2 : ¬(j = l ∧ j = m) := by
    rintro ⟨rfl, rfl⟩
    exact lt_irrefl _ hlt
  simp [hne, h1, h2]

/-- For `t ∈ [0, 1]`, `aTransformMatrix i j t` is row-stochastic. -/
theorem aTransformMatrix_mem_rowStochastic (i j : Fin n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    aTransformMatrix i j t ∈ rowStochastic ℝ (Fin n) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨aTransformMatrix_nonneg i j ht0 ht1, fun l ↦ ?_⟩
  simp only [aTransformMatrix_apply, sum_add_distrib, sum_sub_distrib]
  have h1 : ∑ m : Fin n, (if l = m then (1 : ℝ) else 0) = 1 := by simp
  have h2 : ∑ m : Fin n, (if j = l ∧ i = m then t else 0) = if j = l then t else 0 := by
    by_cases hjl : j = l <;> simp [hjl]
  have h3 : ∑ m : Fin n, (if j = l ∧ j = m then t else 0) = if j = l then t else 0 := by
    by_cases hjl : j = l <;> simp [hjl]
  rw [h1, h2, h3, sub_self, add_zero]

/-- A square matrix `L : Matrix (Fin n) (Fin n) ℝ` is lower triangular and row-stochastic. -/
def IsLowerTriangularRowStochastic (L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  L.IsLowerTriangular ∧ L ∈ rowStochastic ℝ (Fin n)

/-- Definitional expansion of `IsLowerTriangularRowStochastic`. -/
theorem isLowerTriangularRowStochastic_def (L : Matrix (Fin n) (Fin n) ℝ) :
    IsLowerTriangularRowStochastic L ↔ L.IsLowerTriangular ∧ L ∈ rowStochastic ℝ (Fin n) := by
  rfl

@[simp, grind =]
theorem isLowerTriangularRowStochastic_iff {L : Matrix (Fin n) (Fin n) ℝ} :
    IsLowerTriangularRowStochastic L ↔ L.IsLowerTriangular ∧ L ∈ rowStochastic ℝ (Fin n) := by
  rfl

/-- The identity matrix is lower triangular and row-stochastic. -/
theorem isLowerTriangularRowStochastic_one :
    IsLowerTriangularRowStochastic (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨blockTriangular_one, Submonoid.one_mem _⟩

/-- For `i < j` and `t ∈ [0, 1]`, `aTransformMatrix i j t` is lower triangular and
row-stochastic. -/
theorem aTransformMatrix_isLowerTriangularRowStochastic {i j : Fin n} (hij : i < j)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsLowerTriangularRowStochastic (aTransformMatrix i j t) :=
  ⟨aTransformMatrix_isLowerTriangular hij t, aTransformMatrix_mem_rowStochastic i j ht0 ht1⟩

/-- Every $A$-transform matrix is lower triangular and row-stochastic. -/
theorem IsATransformMatrix.isLowerTriangularRowStochastic {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsATransformMatrix A) :
    IsLowerTriangularRowStochastic A := by
  rcases hA with ⟨i, j, t, hij, ht0, ht1, rfl⟩
  exact aTransformMatrix_isLowerTriangularRowStochastic hij ht0 ht1

/-- **Closure of lower triangular row-stochastic matrices under multiplication**: if `C` and `D`
are lower triangular row-stochastic matrices, then `C * D` is lower triangular and
row-stochastic. -/
theorem lemma_matrix_mul {C D : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsLowerTriangularRowStochastic C) (hD : IsLowerTriangularRowStochastic D) :
    IsLowerTriangularRowStochastic (C * D) :=
  ⟨hC.1.mul hD.1, Submonoid.mul_mem _ hC.2 hD.2⟩

/-- The product of any list of lower triangular row-stochastic matrices is lower triangular and
row-stochastic. -/
theorem isLowerTriangularRowStochastic_list_prod
    {L : List (Matrix (Fin n) (Fin n) ℝ)}
    (hL : ∀ M ∈ L, IsLowerTriangularRowStochastic M) :
    IsLowerTriangularRowStochastic L.prod := by
  induction L with
  | nil => simpa using isLowerTriangularRowStochastic_one
  | cons M L ih =>
    rw [List.prod_cons]
    exact lemma_matrix_mul (hL M List.mem_cons_self)
      (ih fun N hN ↦ hL N (List.mem_cons_of_mem M hN))

/-- The product of two column-stochastic matrices is column-stochastic, proved via transposition
and row-stochasticity. -/
theorem colStochastic_mul_mem {C D : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ colStochastic ℝ (Fin n)) (hD : D ∈ colStochastic ℝ (Fin n)) :
    C * D ∈ colStochastic ℝ (Fin n) := by
  rw [← transpose_mem_rowStochastic_iff_mem_colStochastic, transpose_mul]
  exact Submonoid.mul_mem _
    (transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hD)
    (transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hC)

/-- A vector `y` can be derived from `x` by successive applications of a finite number of
$A$-transforms. -/
def DerivedByATransforms (x y : Fin n → ℝ) : Prop :=
  ∃ L : List (Matrix (Fin n) (Fin n) ℝ),
    (∀ A ∈ L, IsATransformMatrix A) ∧ y = x ᵥ* L.prod

/-- Definitional expansion of `DerivedByATransforms`. -/
theorem derivedByATransforms_def (x y : Fin n → ℝ) :
    DerivedByATransforms x y ↔
      ∃ L : List (Matrix (Fin n) (Fin n) ℝ),
        (∀ A ∈ L, IsATransformMatrix A) ∧ y = x ᵥ* L.prod := by
  rfl

@[simp, grind =]
theorem derivedByATransforms_iff {x y : Fin n → ℝ} :
    DerivedByATransforms x y ↔
      ∃ L : List (Matrix (Fin n) (Fin n) ℝ),
        (∀ A ∈ L, IsATransformMatrix A) ∧ y = x ᵥ* L.prod := by
  rfl

/-- A vector `y` can be derived from `x` by successive applications of at most `bound`
$A$-transforms. -/
def DerivedByATransformsBound (x y : Fin n → ℝ) (bound : ℕ) : Prop :=
  ∃ L : List (Matrix (Fin n) (Fin n) ℝ),
    L.length ≤ bound ∧ (∀ A ∈ L, IsATransformMatrix A) ∧ y = x ᵥ* L.prod

/-- Definitional expansion of `DerivedByATransformsBound`. -/
theorem derivedByATransformsBound_def (x y : Fin n → ℝ) (bound : ℕ) :
    DerivedByATransformsBound x y bound ↔
      ∃ L : List (Matrix (Fin n) (Fin n) ℝ),
        L.length ≤ bound ∧ (∀ A ∈ L, IsATransformMatrix A) ∧ y = x ᵥ* L.prod := by
  rfl

@[simp, grind =]
theorem derivedByATransformsBound_iff {x y : Fin n → ℝ} {bound : ℕ} :
    DerivedByATransformsBound x y bound ↔
      ∃ L : List (Matrix (Fin n) (Fin n) ℝ),
        L.length ≤ bound ∧ (∀ A ∈ L, IsATransformMatrix A) ∧ y = x ᵥ* L.prod := by
  rfl

/-- Bounded $A$-transform derivability implies finite $A$-transform derivability. -/
theorem DerivedByATransformsBound.derivedByATransforms {x y : Fin n → ℝ} {bound : ℕ}
    (h : DerivedByATransformsBound x y bound) :
    DerivedByATransforms x y := by
  rcases h with ⟨L, _, hA, hy⟩
  exact ⟨L, hA, hy⟩

/-- Every vector derived from `x` by a finite sequence of $A$-transforms is of the form `x ᵥ* L`
for a lower triangular row-stochastic matrix `L`. -/
theorem DerivedByATransforms.exists_lowerTriangularRowStochastic {x y : Fin n → ℝ}
    (h : DerivedByATransforms x y) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ, IsLowerTriangularRowStochastic L ∧ y = x ᵥ* L := by
  rcases h with ⟨L, hA, rfl⟩
  exact ⟨L.prod,
    isLowerTriangularRowStochastic_list_prod fun A hAL ↦ (hA A hAL).isLowerTriangularRowStochastic,
    rfl⟩

/-- If `x` has nonnegative components and `y = x ᵥ* L` for a lower triangular row-stochastic
matrix `L`, then `PrefixMajorizedBy x y`. -/
theorem prefixMajorizedBy_of_vecMul_isLowerTriangularRowStochastic {x y : Fin n → ℝ}
    (hx : IsNonnegVec x) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsLowerTriangularRowStochastic L) (hy : y = x ᵥ* L) :
    PrefixMajorizedBy x y := by
  subst hy
  rcases hL with ⟨hLtri, hLstoch⟩
  rw [mem_rowStochastic_iff_sum] at hLstoch
  rcases hLstoch with ⟨hLnonneg, hLrow⟩
  have hprefix_row : ∀ (j k : Fin n), j ≤ k → ∑ i ≤ k, L j i = 1 := by
    intro j k hjk
    rw [← hLrow j]
    refine Finset.sum_subset (subset_univ (Iic k)) fun i _ hik ↦ ?_
    rw [mem_Iic, not_le] at hik
    have hji : j < i := lt_of_le_of_lt hjk hik
    exact hLtri hji
  rw [isNonnegVec_iff] at hx
  rw [prefixMajorizedBy_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · calc ∑ i ≤ k, x i
        = ∑ j ≤ k, x j * ∑ i ≤ k, L j i := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hprefix_row j k (mem_Iic.mp hj), mul_one]
      _ ≤ ∑ j : Fin n, x j * ∑ i ≤ k, L j i := by
          refine Finset.sum_le_univ_sum_of_nonneg fun j ↦ ?_
          exact mul_nonneg (hx j) (Finset.sum_nonneg fun i _ ↦ hLnonneg j i)
      _ = ∑ i ≤ k, (x ᵥ* L) i := by
          simp only [vecMul, dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
  · calc ∑ j : Fin n, x j
        = ∑ j : Fin n, x j * ∑ i : Fin n, L j i := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hLrow j, mul_one]
      _ = ∑ i : Fin n, (x ᵥ* L) i := by
          simp only [vecMul, dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]

/-! #### Constructive greedy $A$-transform step and off-diagonal sparsity invariant -/

private lemma card_ne_ge_two_of_sum_eq {x y : Fin n → ℝ}
    (hsum : ∑ i, x i = ∑ i, y i) (hne : x ≠ y) :
    2 ≤ #{i : Fin n | x i ≠ y i} := by
  set D : Finset (Fin n) := univ.filter fun i : Fin n ↦ x i ≠ y i
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hpos : 0 < D.card := card_pos.mpr ⟨i₀, by simp [D, hi₀]⟩
  by_contra hlt
  obtain ⟨j, hj⟩ := card_eq_one.mp (by omega : D.card = 1)
  have hsum_eq : ∑ i ∈ univ.erase j, x i = ∑ i ∈ univ.erase j, y i :=
    sum_congr rfl fun i hi ↦ by
      by_contra hne'
      exact (mem_erase.mp hi).1 (mem_singleton.mp (hj ▸ show i ∈ D by simp [D, hne']))
  have hx_split := add_sum_erase univ x (mem_univ j)
  have hy_split := add_sum_erase univ y (mem_univ j)
  exact (mem_filter.mp (hj ▸ mem_singleton_self j : j ∈ D)).2 (by linarith)

private lemma mul_single_apply (C : Matrix (Fin n) (Fin n) ℝ) (k j : Fin n) (t : ℝ)
    (r c : Fin n) :
    (C * Matrix.single k j t) r c = if j = c then C r k * t else 0 := by
  simp only [Matrix.mul_apply, Matrix.single_apply]
  by_cases hjc : j = c
  · subst hjc
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk
      simp [hlk.symm]
    · intro hk
      exact False.elim (hk (mem_univ k))
  · simp [hjc]

private lemma mul_aTransformMatrix_apply (C : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) (t : ℝ)
    (r c : Fin n) :
    (C * aTransformMatrix j k t) r c =
      C r c + (if j = c then C r k * t else 0) - if k = c then C r k * t else 0 := by
  rw [aTransformMatrix_def, aAuxMatrix_def, mul_add, mul_sub, mul_one,
    Matrix.add_apply, Matrix.sub_apply, mul_single_apply, mul_single_apply, add_sub_assoc]

private lemma mul_aTransformMatrix_sparse_step {x₀ y : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {j k : Fin n} (t : ℝ)
    (hj : x₀ j < y j) (hk : y k < x₀ k)
    (hsupp : ∀ r c : Fin n, r ≠ c → C r c ≠ 0 → y r < x₀ r ∧ x₀ c < y c) :
    (∀ r c : Fin n, r ≠ c → (C * aTransformMatrix j k t) r c ≠ 0 → y r < x₀ r ∧ x₀ c < y c) ∧
      #{p : Fin n × Fin n | (C * aTransformMatrix j k t) p.1 p.2 ≠ 0} ≤
        #{p : Fin n × Fin n | C p.1 p.2 ≠ 0} + 1 := by
  have hCrk : ∀ r : Fin n, r ≠ k → C r k = 0 := by
    intro r hrk
    by_contra hne
    have h := (hsupp r k hrk hne).2
    exact lt_asymm hk h
  have hentry : ∀ r c : Fin n, ¬(r = k ∧ c = j) → ¬(r = k ∧ c = k) →
      (C * aTransformMatrix j k t) r c = C r c := by
    intro r c hne_kj hne_kk
    rw [mul_aTransformMatrix_apply]
    by_cases hrk : r = k
    · subst hrk
      have hcj : j ≠ c := fun h ↦ hne_kj ⟨rfl, h.symm⟩
      have hck : r ≠ c := fun h ↦ hne_kk ⟨rfl, h.symm⟩
      simp [hcj, hck]
    · simp [hCrk r hrk]
  refine ⟨fun r c hrc hne ↦ ?_, ?_⟩
  · by_cases hkj : r = k ∧ c = j
    · rcases hkj with ⟨rfl, rfl⟩
      exact ⟨hk, hj⟩
    · have hkk : ¬(r = k ∧ c = k) := fun ⟨hr, hc⟩ ↦ hrc (hr.trans hc.symm)
      rw [hentry r c hkj hkk] at hne
      exact hsupp r c hrc hne
  · have hsub :
        (univ.filter fun p : Fin n × Fin n ↦ (C * aTransformMatrix j k t) p.1 p.2 ≠ 0) ⊆
          insert (k, j) (univ.filter fun p : Fin n × Fin n ↦ C p.1 p.2 ≠ 0) := by
      intro ⟨r, c⟩ hp
      simp only [mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq] at hp ⊢
      by_cases hkj : r = k ∧ c = j
      · exact Or.inl hkj
      · refine Or.inr ?_
        by_cases hkk : r = k ∧ c = k
        · rcases hkk with ⟨rfl, rfl⟩
          rw [mul_aTransformMatrix_apply] at hp
          intro hC0
          apply hp
          simp [hC0]
        · rwa [← hentry r c hkj hkk]
    exact (card_le_card hsub).trans (card_insert_le _ _)

private lemma exists_greedy_aTransform_step {x y : Fin n → ℝ}
    (hx : IsNonnegVec x) (hy : IsNonnegVec y)
    (hxy : PrefixMajorizedBy x y) (hne : x ≠ y) :
    ∃ (j k : Fin n) (t : ℝ),
      j < k ∧ 0 ≤ t ∧ t ≤ 1 ∧ x j < y j ∧ y k < x k ∧
      IsNonnegVec (x ᵥ* aTransformMatrix j k t) ∧
      PrefixMajorizedBy (x ᵥ* aTransformMatrix j k t) y ∧
      #{i : Fin n | (x ᵥ* aTransformMatrix j k t) i ≠ y i} < #{i : Fin n | x i ≠ y i} ∧
      (∀ i, (x ᵥ* aTransformMatrix j k t) i < y i → x i < y i) ∧
      (∀ i, y i < (x ᵥ* aTransformMatrix j k t) i → y i < x i) := by
  let D : Finset (Fin n) := univ.filter fun i : Fin n ↦ x i ≠ y i
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hD : D.Nonempty := ⟨i₀, by simp [D, hi₀]⟩
  let j := D.min' hD
  have hj_ne : x j ≠ y j := (mem_filter.mp (D.min'_mem hD)).2
  have hbefore_j : ∀ i : Fin n, i < j → x i = y i := fun i hij ↦ by
    by_contra hne'
    exact not_le.mpr hij (D.min'_le i (by simp [D, hne']))
  have hj_lt : x j < y j := by
    have hle_j := (prefixMajorizedBy_iff.mp hxy).1 j
    have hsplit_x : ∑ i ≤ j, x i = (∑ i < j, x i) + x j := by
      rw [← insert_Iio, sum_insert (by simp), add_comm]
    have hsplit_y : ∑ i ≤ j, y i = (∑ i < j, y i) + y j := by
      rw [← insert_Iio, sum_insert (by simp), add_comm]
    have heq_lt : ∑ i < j, x i = ∑ i < j, y i :=
      sum_congr rfl fun i hi ↦ hbefore_j i (mem_Iio.mp hi)
    exact lt_of_le_of_ne (by linarith) hj_ne
  let K : Finset (Fin n) := univ.filter fun i : Fin n ↦ j < i ∧ y i < x i
  have hK : K.Nonempty := by
    by_contra hKe
    have hle_all : ∀ i : Fin n, x i ≤ y i := fun i ↦ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (hbefore_j i hij).le
      · exact hj_lt.le
      · by_contra hgt
        exact hKe ⟨i, by simp [K, hji, not_le.mp hgt]⟩
    have hsum_lt := sum_lt_sum (fun i _ ↦ hle_all i) ⟨j, mem_univ j, hj_lt⟩
    linarith [(prefixMajorizedBy_iff.mp hxy).2]
  let k := K.min' hK
  have hk_mem : j < k ∧ y k < x k := (mem_filter.mp (K.min'_mem hK)).2
  have hjk : j < k := hk_mem.1
  have hk_lt : y k < x k := hk_mem.2
  have hbefore_k : ∀ i : Fin n, i < k → x i ≤ y i := fun i hik ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hbefore_j i hij).le
    · exact hj_lt.le
    · by_contra hgt
      exact not_le.mpr hik (K.min'_le i (by simp [K, hji, not_le.mp hgt]))
  have hxk_pos : 0 < x k := lt_of_le_of_lt (isNonnegVec_iff.mp hy k) hk_lt
  let δ : ℝ := min (y j - x j) (x k - y k)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hj_lt) (sub_pos.mpr hk_lt)
  have hδ_le_j : δ ≤ y j - x j := min_le_left _ _
  have hδ_le_k : δ ≤ x k - y k := min_le_right _ _
  have hδ_le_xk : δ ≤ x k := hδ_le_k.trans (sub_le_self (x k) (isNonnegVec_iff.mp hy k))
  let t : ℝ := δ / x k
  have ht0 : 0 ≤ t := div_nonneg hδ_pos.le hxk_pos.le
  have ht1 : t ≤ 1 := div_le_one_of_le₀ hδ_le_xk hxk_pos.le
  have htxk : t * x k = δ := div_mul_cancel₀ δ hxk_pos.ne'
  have hx'j : (x ᵥ* aTransformMatrix j k t) j = x j + δ := by
    rw [vecMul_aTransformMatrix_apply_left x hjk.ne t, htxk]
  have hx'k : (x ᵥ* aTransformMatrix j k t) k = x k - δ := by
    rw [vecMul_aTransformMatrix_apply_right x hjk.ne t, htxk]
  have hx'ne : ∀ m : Fin n, m ≠ j → m ≠ k → (x ᵥ* aTransformMatrix j k t) m = x m :=
    fun m hmj hmk ↦ vecMul_aTransformMatrix_apply_of_ne x t hmj hmk
  refine ⟨j, k, t, hjk, ht0, ht1, hj_lt, hk_lt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isNonnegVec_iff]
    intro m
    by_cases hmj : m = j
    · rw [hmj, hx'j]; linarith [isNonnegVec_iff.mp hx j]
    · by_cases hmk : m = k
      · rw [hmk, hx'k]; linarith [isNonnegVec_iff.mp hy k]
      · rw [hx'ne m hmj hmk]; exact isNonnegVec_iff.mp hx m
  · rw [prefixMajorizedBy_iff]
    refine ⟨fun l ↦ ?_, ?_⟩
    · rcases lt_or_ge l k with hlk | hkl
      · refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmk : m < k := lt_of_le_of_lt (mem_Iic.mp hm) hlk
        by_cases hmj : m = j
        · rw [hmj, hx'j]; linarith
        · rw [hx'ne m hmj hmk.ne]; exact hbefore_k m hmk
      · have hjl : j ≤ l := hjk.le.trans hkl
        have hsum_eq : ∑ m ≤ l, (x ᵥ* aTransformMatrix j k t) m = ∑ m ≤ l, x m := by
          simp only [vecMul_aTransformMatrix, htxk, Pi.add_apply, Pi.sub_apply,
            sum_add_distrib, sum_sub_distrib, sum_pi_single', mem_Iic, hjl, hkl, ↓reduceIte]
          ring
        rw [hsum_eq]
        exact (prefixMajorizedBy_iff.mp hxy).1 l
    · rw [vecMul_aTransformMatrix_eq_robinHood, TauCeti.sum_robinHood,
        (prefixMajorizedBy_iff.mp hxy).2]
  · refine card_lt_card ((ssubset_iff_of_subset fun m hm ↦ ?_).mpr ?_)
    · simp only [mem_filter, mem_univ, true_and] at hm ⊢
      by_cases hmj : m = j
      · exact hmj ▸ hj_lt.ne
      · by_cases hmk : m = k
        · exact hmk ▸ hk_lt.ne'
        · rwa [hx'ne m hmj hmk] at hm
    · rcases min_choice (y j - x j) (x k - y k) with hmin | hmin
      · refine ⟨j, by simp [hj_lt.ne], ?_⟩
        simp only [mem_filter, mem_univ, true_and, not_not]
        rw [hx'j]
        dsimp only [δ]
        linarith
      · refine ⟨k, by simp [hk_lt.ne'], ?_⟩
        simp only [mem_filter, mem_univ, true_and, not_not]
        rw [hx'k]
        dsimp only [δ]
        linarith
  · intro m hm
    by_cases hmj : m = j
    · exact hmj ▸ hj_lt
    · by_cases hmk : m = k
      · rw [hmk, hx'k] at hm; linarith
      · rwa [hx'ne m hmj hmk] at hm
  · intro m hm
    by_cases hmj : m = j
    · rw [hmj, hx'j] at hm; linarith
    · by_cases hmk : m = k
      · exact hmk ▸ hk_lt
      · rwa [hx'ne m hmj hmk] at hm

private lemma card_one_nonzero_le :
    #{p : Fin n × Fin n | (1 : Matrix (Fin n) (Fin n) ℝ) p.1 p.2 ≠ 0} ≤ n := by
  have hsub :
      (univ.filter fun p : Fin n × Fin n ↦ (1 : Matrix (Fin n) (Fin n) ℝ) p.1 p.2 ≠ 0) ⊆
        univ.image fun i : Fin n ↦ (i, i) := by
    intro ⟨r, c⟩ hp
    simp only [mem_filter, mem_univ, true_and, mem_image] at hp ⊢
    by_cases hrc : r = c
    · exact ⟨r, hrc ▸ rfl⟩
    · exact False.elim (hp (one_apply_ne hrc))
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

private lemma exists_aTransform_list_aux {x₀ y : Fin n → ℝ} (hy : IsNonnegVec y) :
    ∀ c : ℕ, ∀ {x : Fin n → ℝ} {L : List (Matrix (Fin n) (Fin n) ℝ)},
      #{i : Fin n | x i ≠ y i} = c →
      IsNonnegVec x →
      PrefixMajorizedBy x y →
      (∀ i, x i < y i → x₀ i < y i) →
      (∀ i, y i < x i → y i < x₀ i) →
      x = x₀ ᵥ* L.prod →
      (∀ A ∈ L, IsATransformMatrix A) →
      (∀ r m : Fin n, r ≠ m → L.prod r m ≠ 0 → y r < x₀ r ∧ x₀ m < y m) →
      #{p : Fin n × Fin n | L.prod p.1 p.2 ≠ 0} ≤ n + L.length →
      ∃ L' : List (Matrix (Fin n) (Fin n) ℝ),
        (c = 0 → L'.length = L.length) ∧
        (0 < c → L'.length ≤ L.length + (c - 1)) ∧
        (∀ A ∈ L', IsATransformMatrix A) ∧
        y = x₀ ᵥ* L'.prod ∧
        #{p : Fin n × Fin n | L'.prod p.1 p.2 ≠ 0} ≤ n + L'.length := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro x L hc hx hxy hlt_neg hlt_pos hxL hLA hsupp hcard
    rcases eq_or_ne x y with rfl | hne
    · refine ⟨L, fun _ ↦ rfl, fun hpos ↦ ?_, hLA, hxL, hcard⟩
      simp [← hc] at hpos
    · have hc2 : 2 ≤ c := hc ▸ card_ne_ge_two_of_sum_eq (prefixMajorizedBy_iff.mp hxy).2 hne
      obtain ⟨j, k, t, hjk, ht0, ht1, hj_lt, hk_lt, hx', hxy', hcard_lt, hneg', hpos'⟩ :=
        exists_greedy_aTransform_step hx hy hxy hne
      set A := aTransformMatrix j k t
      have hA : IsATransformMatrix A := ⟨j, k, t, hjk, ht0, ht1, rfl⟩
      obtain ⟨hsupp', hsparse'⟩ :=
        mul_aTransformMatrix_sparse_step t (hlt_neg j hj_lt) (hlt_pos k hk_lt) hsupp
      set L₁ := L ++ [A]
      have hL₁_prod : L₁.prod = L.prod * A := by simp [L₁]
      have hL₁_len : L₁.length = L.length + 1 := by simp [L₁]
      set c' := #{i : Fin n | (x ᵥ* A) i ≠ y i}
      obtain ⟨L', hL'0, hL'pos, hL'A, hyL', hL'sparse⟩ :=
        ih c' (hc ▸ hcard_lt) rfl hx' hxy'
          (fun i hi ↦ hlt_neg i (hneg' i hi))
          (fun i hi ↦ hlt_pos i (hpos' i hi))
          (by rw [hL₁_prod, ← vecMul_vecMul, ← hxL])
          (fun M hM ↦ by
            rcases List.mem_append.mp hM with hML | hMA
            · exact hLA M hML
            · simp only [List.mem_singleton] at hMA
              exact hMA ▸ hA)
          (by rwa [hL₁_prod])
          (by
            rw [hL₁_prod, hL₁_len]
            exact hsparse'.trans (by omega))
      refine ⟨L', fun h0 ↦ by omega, fun _ ↦ ?_, hL'A, hyL', hL'sparse⟩
      rcases Nat.eq_zero_or_pos c' with hc'0 | hc'pos
      · have := hL'0 hc'0
        omega
      · have := hL'pos hc'pos
        omega

/-- **Master constructive greedy $A$-transform theorem**: if `x, y : Fin n → ℝ` have nonnegative
components and `PrefixMajorizedBy x y`, there exists a list `L` of at most `n - 1`
$A$-transforms such that `y = x ᵥ* L.prod`, `L.prod` is lower triangular row-stochastic, and
`L.prod` has at most `2 * n - 1` nonzero entries. -/
theorem exists_aTransform_list_of_prefixMajorizedBy {x y : Fin n → ℝ}
    (hx : IsNonnegVec x) (hy : IsNonnegVec y) (hxy : PrefixMajorizedBy x y) :
    ∃ L : List (Matrix (Fin n) (Fin n) ℝ),
      L.length ≤ n - 1 ∧
      (∀ A ∈ L, IsATransformMatrix A) ∧
      y = x ᵥ* L.prod ∧
      IsLowerTriangularRowStochastic L.prod ∧
      #{p : Fin n × Fin n | L.prod p.1 p.2 ≠ 0} ≤ 2 * n - 1 := by
  let c := #{i : Fin n | x i ≠ y i}
  have hc_le : c ≤ n := by
    simpa [c] using card_le_univ (univ.filter fun i : Fin n ↦ x i ≠ y i)
  obtain ⟨L, hL0, hLpos, hLA, hyL, hLsparse⟩ :=
    exists_aTransform_list_aux (x₀ := x) hy c (L := []) rfl hx hxy
      (fun _ h ↦ h) (fun _ h ↦ h) (by simp)
      (fun _ h ↦ False.elim (List.not_mem_nil h))
      (fun r m hrm hne ↦ False.elim (hne (by simpa using one_apply_ne hrm)))
      (by rw [List.prod_nil, List.length_nil, add_zero]; exact card_one_nonzero_le)
  have hlen : L.length ≤ n - 1 := by
    rcases Nat.eq_zero_or_pos c with hc0 | hcpos
    · have h0 := hL0 hc0
      rw [List.length_nil] at h0
      omega
    · have hpos := hLpos hcpos
      rw [List.length_nil, zero_add] at hpos
      omega
  refine ⟨L, hlen, hLA, hyL,
    isLowerTriangularRowStochastic_list_prod fun A hA ↦ (hLA A hA).isLowerTriangularRowStochastic,
    ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · have hempty : #{p : Fin 0 × Fin 0 | L.prod p.1 p.2 ≠ 0} = 0 := by simp
    omega
  · omega

/-- **Characterization of majorization by finite sequences of $A$-transforms**
(for nonnegative vectors `x, y : Fin n → ℝ` with `PrefixMajorizedBy`):
`PrefixMajorizedBy x y ↔ DerivedByATransforms x y`. -/
theorem theorem_l_transforms {x y : Fin n → ℝ} (hx : IsNonnegVec x) (hy : IsNonnegVec y) :
    PrefixMajorizedBy x y ↔ DerivedByATransforms x y := by
  refine ⟨fun hxy ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨L, _, hLA, hyL, _, _⟩ := exists_aTransform_list_of_prefixMajorizedBy hx hy hxy
    exact ⟨L, hLA, hyL⟩
  · obtain ⟨L, hL, hyL⟩ := h.exists_lowerTriangularRowStochastic
    exact prefixMajorizedBy_of_vecMul_isLowerTriangularRowStochastic hx hL hyL

/-- **Characterization of majorization by finite sequences of $A$-transforms**
(for ordered nonnegative vectors `x, y : Fin n → ℝ` with `TauCeti.MajorizedBy`). -/
theorem theorem_l_transforms_majorizedBy {x y : Fin n → ℝ}
    (hx : IsOrderedNonnegVec x) (hy : IsOrderedNonnegVec y) :
    TauCeti.MajorizedBy x y ↔ DerivedByATransforms x y := by
  rw [← prefixMajorizedBy_iff_majorizedBy_of_isOrderedNonnegVec hx hy,
    theorem_l_transforms hx.isNonnegVec hy.isNonnegVec]

/-- **Derivation by at most $n - 1$ $A$-transforms**
(for nonnegative vectors `x, y : Fin n → ℝ` with `PrefixMajorizedBy`):
if `PrefixMajorizedBy x y`, then `y` can be derived from `x` by at most `n - 1`
$A$-transforms. -/
theorem corollary_n_minus_1 {x y : Fin n → ℝ}
    (hx : IsNonnegVec x) (hy : IsNonnegVec y) (hxy : PrefixMajorizedBy x y) :
    DerivedByATransformsBound x y (n - 1) := by
  obtain ⟨L, hlen, hLA, hyL, _, _⟩ := exists_aTransform_list_of_prefixMajorizedBy hx hy hxy
  exact ⟨L, hlen, hLA, hyL⟩

/-- **Derivation by at most $n - 1$ $A$-transforms**
(for ordered nonnegative vectors `x, y : Fin n → ℝ` with `TauCeti.MajorizedBy`). -/
theorem corollary_n_minus_1_majorizedBy {x y : Fin n → ℝ}
    (hx : IsOrderedNonnegVec x) (hy : IsOrderedNonnegVec y) (hxy : TauCeti.MajorizedBy x y) :
    DerivedByATransformsBound x y (n - 1) :=
  corollary_n_minus_1 hx.isNonnegVec hy.isNonnegVec
    ((prefixMajorizedBy_iff_majorizedBy_of_isOrderedNonnegVec hx hy).mpr hxy)

/-- **Characterization of majorization by lower triangular row-stochastic matrices**
(for nonnegative vectors `x, y : Fin n → ℝ` with `PrefixMajorizedBy`):
`PrefixMajorizedBy x y` holds iff `y = x ᵥ* L` for some lower triangular row-stochastic matrix
`L`. -/
theorem theorem_lower_triangular {x y : Fin n → ℝ} (hx : IsNonnegVec x) (hy : IsNonnegVec y) :
    PrefixMajorizedBy x y ↔
      ∃ L : Matrix (Fin n) (Fin n) ℝ, IsLowerTriangularRowStochastic L ∧ y = x ᵥ* L := by
  refine ⟨fun hxy ↦ ((theorem_l_transforms hx hy).mp hxy).exists_lowerTriangularRowStochastic,
    fun ⟨L, hL, hyL⟩ ↦ prefixMajorizedBy_of_vecMul_isLowerTriangularRowStochastic hx hL hyL⟩

/-- **Characterization of majorization by lower triangular row-stochastic matrices**
(for ordered nonnegative vectors `x, y : Fin n → ℝ` with `TauCeti.MajorizedBy`). -/
theorem theorem_lower_triangular_majorizedBy {x y : Fin n → ℝ}
    (hx : IsOrderedNonnegVec x) (hy : IsOrderedNonnegVec y) :
    TauCeti.MajorizedBy x y ↔
      ∃ L : Matrix (Fin n) (Fin n) ℝ, IsLowerTriangularRowStochastic L ∧ y = x ᵥ* L := by
  rw [← prefixMajorizedBy_iff_majorizedBy_of_isOrderedNonnegVec hx hy,
    theorem_lower_triangular hx.isNonnegVec hy.isNonnegVec]

/-- **Sparsity of the lower triangular row-stochastic matrix**:
if `x, y : Fin n → ℝ` have nonnegative components and `PrefixMajorizedBy x y`, there exists a
lower triangular row-stochastic matrix `L` with at most `2 * n - 1` nonzero entries such that
`y = x ᵥ* L`. -/
theorem corollary_lower_triangular_sparse {x y : Fin n → ℝ}
    (hx : IsNonnegVec x) (hy : IsNonnegVec y) (hxy : PrefixMajorizedBy x y) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ,
      IsLowerTriangularRowStochastic L ∧
      #{p : Fin n × Fin n | L p.1 p.2 ≠ 0} ≤ 2 * n - 1 ∧
      y = x ᵥ* L := by
  obtain ⟨L, _, _, hyL, hL, hsparse⟩ := exists_aTransform_list_of_prefixMajorizedBy hx hy hxy
  exact ⟨L.prod, hL, hsparse, hyL⟩

/-- **Sparsity of the lower triangular row-stochastic matrix**
(for ordered nonnegative vectors `x, y : Fin n → ℝ` with `TauCeti.MajorizedBy`). -/
theorem corollary_lower_triangular_sparse_majorizedBy {x y : Fin n → ℝ}
    (hx : IsOrderedNonnegVec x) (hy : IsOrderedNonnegVec y) (hxy : TauCeti.MajorizedBy x y) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ,
      IsLowerTriangularRowStochastic L ∧
      #{p : Fin n × Fin n | L p.1 p.2 ≠ 0} ≤ 2 * n - 1 ∧
      y = x ᵥ* L :=
  corollary_lower_triangular_sparse hx.isNonnegVec hy.isNonnegVec
    ((prefixMajorizedBy_iff_majorizedBy_of_isOrderedNonnegVec hx hy).mpr hxy)

/-- **Combined equivalence for lower triangular row-stochastic matrices and $A$-transforms**
(for nonnegative vectors `x, y : Fin n → ℝ` with `PrefixMajorizedBy`):
`(1) PrefixMajorizedBy x y`,
`(2) ∃ L, IsLowerTriangularRowStochastic L ∧ y = x ᵥ* L`, and
`(3) DerivedByATransformsBound x y (n - 1)` are mutually equivalent. -/
theorem theorem_equivalence_A {x y : Fin n → ℝ} (hx : IsNonnegVec x) (hy : IsNonnegVec y) :
    (PrefixMajorizedBy x y ↔
      ∃ L : Matrix (Fin n) (Fin n) ℝ, IsLowerTriangularRowStochastic L ∧ y = x ᵥ* L) ∧
    ((∃ L : Matrix (Fin n) (Fin n) ℝ, IsLowerTriangularRowStochastic L ∧ y = x ᵥ* L) ↔
      DerivedByATransformsBound x y (n - 1)) ∧
    (PrefixMajorizedBy x y ↔ DerivedByATransformsBound x y (n - 1)) := by
  have h12 := theorem_lower_triangular hx hy
  have h13 : PrefixMajorizedBy x y ↔ DerivedByATransformsBound x y (n - 1) :=
    ⟨corollary_n_minus_1 hx hy, fun h ↦ (theorem_l_transforms hx hy).mpr h.derivedByATransforms⟩
  exact ⟨h12, h12.symm.trans h13, h13⟩

/-- **Combined equivalence for lower triangular row-stochastic matrices and $A$-transforms**
(for ordered nonnegative vectors `x, y : Fin n → ℝ` with `TauCeti.MajorizedBy`). -/
theorem theorem_equivalence_A_majorizedBy {x y : Fin n → ℝ}
    (hx : IsOrderedNonnegVec x) (hy : IsOrderedNonnegVec y) :
    (TauCeti.MajorizedBy x y ↔
      ∃ L : Matrix (Fin n) (Fin n) ℝ, IsLowerTriangularRowStochastic L ∧ y = x ᵥ* L) ∧
    ((∃ L : Matrix (Fin n) (Fin n) ℝ, IsLowerTriangularRowStochastic L ∧ y = x ᵥ* L) ↔
      DerivedByATransformsBound x y (n - 1)) ∧
    (TauCeti.MajorizedBy x y ↔ DerivedByATransformsBound x y (n - 1)) := by
  simpa only [← prefixMajorizedBy_iff_majorizedBy_of_isOrderedNonnegVec hx hy] using
    theorem_equivalence_A hx.isNonnegVec hy.isNonnegVec

end LowerTriangularMajorization

/-! ### 3. Section 3 worked four-dimensional example (`Example 3.7`) -/

section WorkedExample

/-- The target vector `y = [0.6, 0.2, 0.1, 0.1]` in the four-dimensional lower triangular
example. -/
noncomputable def exampleY : Fin 4 → ℝ :=
  ![3 / 5, 1 / 5, 1 / 10, 1 / 10]

/-- Definitional expansion of `exampleY`. -/
theorem exampleY_def : exampleY = ![3 / 5, 1 / 5, 1 / 10, 1 / 10] := by
  rfl

/-- The initial vector `x = [0.3, 0.3, 0.3, 0.1]` majorized by `exampleY`. -/
noncomputable def exampleX : Fin 4 → ℝ :=
  ![3 / 10, 3 / 10, 3 / 10, 1 / 10]

/-- Definitional expansion of `exampleX`. -/
theorem exampleX_def : exampleX = ![3 / 10, 3 / 10, 3 / 10, 1 / 10] := by
  rfl

/-- The first $A$-transform matrix `A₁ = aTransformMatrix 0 1 (1/3)` in the four-dimensional
example. -/
noncomputable def exampleA1 : Matrix (Fin 4) (Fin 4) ℝ :=
  aTransformMatrix 0 1 (1 / 3)

/-- Explicit matrix entries of `exampleA1`. -/
theorem exampleA1_eq :
    exampleA1 =
      !![1, 0, 0, 0;
        1 / 3, 2 / 3, 0, 0;
        0, 0, 1, 0;
        0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleA1, aTransformMatrix, aAuxMatrix, Matrix.single]

/-- The second $A$-transform matrix `A₂ = aTransformMatrix 0 2 (2/3)` in the four-dimensional
example. -/
noncomputable def exampleA2 : Matrix (Fin 4) (Fin 4) ℝ :=
  aTransformMatrix 0 2 (2 / 3)

/-- Explicit matrix entries of `exampleA2`. -/
theorem exampleA2_eq :
    exampleA2 =
      !![1, 0, 0, 0;
        0, 1, 0, 0;
        2 / 3, 0, 1 / 3, 0;
        0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleA2, aTransformMatrix, aAuxMatrix, Matrix.single]

/-- The lower triangular row-stochastic matrix `L = A₁ * A₂` mapping `exampleX` to `exampleY`. -/
noncomputable def exampleL : Matrix (Fin 4) (Fin 4) ℝ :=
  exampleA1 * exampleA2

/-- The explicit inverse matrix `L⁻¹` of `exampleL`. -/
noncomputable def exampleLInv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
    -1 / 2, 3 / 2, 0, 0;
    -2, 0, 3, 0;
    0, 0, 0, 1]

/-- `exampleX` is an ordered nonnegative vector. -/
theorem exampleX_isOrderedNonnegVec : IsOrderedNonnegVec exampleX := by
  rw [isOrderedNonnegVec_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | norm_num [exampleX]
  · fin_cases i <;> norm_num [exampleX]

/-- `exampleY` is an ordered nonnegative vector. -/
theorem exampleY_isOrderedNonnegVec : IsOrderedNonnegVec exampleY := by
  rw [isOrderedNonnegVec_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | norm_num [exampleY]
  · fin_cases i <;> norm_num [exampleY]

/-- `exampleX` is prefix-majorized by `exampleY`. -/
theorem exampleX_prefixMajorizedBy_exampleY : PrefixMajorizedBy exampleX exampleY := by
  rw [prefixMajorizedBy_iff_prefixSum]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rcases k with _ | _ | _ | _ | k
    · simp
    · norm_num [TauCeti.prefixSum_succ, exampleX, exampleY]
    · norm_num [TauCeti.prefixSum_succ, exampleX, exampleY]
    · norm_num [TauCeti.prefixSum_succ, exampleX, exampleY]
    · rw [TauCeti.prefixSum_of_le (by omega : 4 ≤ k + 4),
        TauCeti.prefixSum_of_le (by omega : 4 ≤ k + 4)]
      norm_num [Fin.sum_univ_four, exampleX, exampleY]
  · norm_num [Fin.sum_univ_four, exampleX, exampleY]

/-- `exampleX` is majorized by `exampleY`. -/
theorem exampleX_majorizedBy_exampleY : TauCeti.MajorizedBy exampleX exampleY :=
  (prefixMajorizedBy_iff_majorizedBy_of_isOrderedNonnegVec
    exampleX_isOrderedNonnegVec exampleY_isOrderedNonnegVec).mp
    exampleX_prefixMajorizedBy_exampleY

/-- Applying the first $A$-transform `exampleA1` to `exampleX` yields `[0.4, 0.2, 0.3, 0.1]`. -/
theorem exampleX_vecMul_exampleA1 :
    exampleX ᵥ* exampleA1 = ![2 / 5, 1 / 5, 3 / 10, 1 / 10] := by
  ext i
  fin_cases i <;>
    norm_num [exampleX, exampleA1, aTransformMatrix, aAuxMatrix, vecMul, dotProduct,
      Fin.sum_univ_four, Matrix.single]

/-- Applying the second $A$-transform `exampleA2` to `exampleX ᵥ* exampleA1` yields `exampleY`. -/
theorem exampleX_vecMul_exampleA1_vecMul_exampleA2 :
    (exampleX ᵥ* exampleA1) ᵥ* exampleA2 = exampleY := by
  rw [exampleX_vecMul_exampleA1]
  ext i
  fin_cases i <;>
    norm_num [exampleY, exampleA2, aTransformMatrix, aAuxMatrix, vecMul, dotProduct,
      Fin.sum_univ_four, Matrix.single]

/-- Multiplying `exampleX` on the right by `exampleL = exampleA1 * exampleA2` yields `exampleY`. -/
theorem exampleX_vecMul_exampleL : exampleX ᵥ* exampleL = exampleY := by
  rw [exampleL, ← vecMul_vecMul, exampleX_vecMul_exampleA1_vecMul_exampleA2]

/-- Explicit matrix entries of `exampleL = exampleA1 * exampleA2`. -/
theorem exampleL_eq :
    exampleL =
      !![1, 0, 0, 0;
        1 / 3, 2 / 3, 0, 0;
        2 / 3, 0, 1 / 3, 0;
        0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleL, exampleA1, exampleA2, aTransformMatrix, aAuxMatrix,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.single]

/-- `exampleL` is lower triangular and row-stochastic. -/
theorem exampleL_isLowerTriangularRowStochastic :
    IsLowerTriangularRowStochastic exampleL :=
  lemma_matrix_mul
    (aTransformMatrix_isLowerTriangularRowStochastic (by decide) (by norm_num) (by norm_num))
    (aTransformMatrix_isLowerTriangularRowStochastic (by decide) (by norm_num) (by norm_num))

/-- `exampleLInv` is a right inverse of `exampleL`. -/
theorem exampleL_mul_exampleLInv : exampleL * exampleLInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleL, exampleA1, exampleA2, exampleLInv, aTransformMatrix, aAuxMatrix,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.single]

/-- `exampleLInv` is a left inverse of `exampleL`. -/
theorem exampleLInv_mul_exampleL : exampleLInv * exampleL = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleL, exampleA1, exampleA2, exampleLInv, aTransformMatrix, aAuxMatrix,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.single]

/-- The inverse matrix `exampleLInv` is not doubly stochastic because its `(1, 0)` entry is
negative (`-1/2 < 0`). -/
theorem exampleLInv_not_mem_doublyStochastic :
    exampleLInv ∉ doublyStochastic ℝ (Fin 4) := by
  intro h
  have h10 : 0 ≤ exampleLInv 1 0 := nonneg_of_mem_doublyStochastic h
  norm_num [exampleLInv] at h10

end WorkedExample

end Papers.arxiv_2405_07787
