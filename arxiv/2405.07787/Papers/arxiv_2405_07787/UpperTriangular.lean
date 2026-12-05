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

public import Papers.arxiv_2405_07787.LowerTriangular

/-!
# Majorization by Upper Triangular Row-Stochastic Matrices and $B$-Transforms

This module formalizes the characterization of majorization via upper triangular row-stochastic
matrices and elementary upper triangular $B$-transforms from Roberto Bruno and Ugo Vaccaro,
*A Note on Equivalent Conditions for Majorization*, arXiv:2405.07787v1 (`Section 4`):

1. **Elementary $B$-transforms**: the auxiliary two-entry matrix `bAuxMatrix`, the $B$-transform
   matrix `bTransformMatrix`, the predicate `IsBTransformMatrix`, their coordinatewise right
   action on row vectors and relation to `TauCeti.robinHood`, and their entrywise nonnegativity,
   upper triangularity, and row-stochasticity.
2. **Closure of upper triangular row-stochastic matrices**: the predicate
   `IsUpperTriangularRowStochastic` and its closure under matrix multiplication
   (`lemma_matrix_mul_2`) and list products (`isUpperTriangularRowStochastic_list_prod`).
3. **Constructive greedy $B$-transform algorithm and prefix-product invariants**: the explicit
   greedy sequence `greedyBTransforms` and product matrix `greedyUpperMatrix`, the strict step
   and prefix-product invariants (`IsStrictBStepOn`, `IsStrictBProductOn`) with entrywise and
   column-sum update formulas for right multiplication by a $B$-transform, and the off-diagonal
   sparsity bound (`greedyUpperMatrix_card_ne_zero_le`).
4. **Main equivalence and sparsity theorems**: characterization of majorization by finite sequences
   of $B$-transforms (`DerivedByBTransforms`, `theorem_u_transforms`), the $n - 1$ step bound
   (`DerivedByBTransformsBound`, `corollary_u_transforms`), characterization by upper triangular
   row-stochastic matrices (`theorem_upper_triangular`), the $2n - 1$ nonzero entry bound
   (`corollary_upper_triangular_sparse`), and the combined equivalence (`theorem_equivalence_B`).
5. **Worked four-dimensional example**: explicit verification of the two-step $B$-transform
   factorization `exampleU = exampleB1 * exampleB2` mapping `exampleY` to `exampleX` and proof
   that `exampleU ≠ exampleLInv`.

## Main declarations

* `Papers.arxiv_2405_07787.bAuxMatrix`, `Papers.arxiv_2405_07787.bTransformMatrix`,
  `Papers.arxiv_2405_07787.IsBTransformMatrix`,
  `Papers.arxiv_2405_07787.IsUpperTriangularRowStochastic`
* `Papers.arxiv_2405_07787.DerivedByBTransforms`,
  `Papers.arxiv_2405_07787.DerivedByBTransformsBound`,
  `Papers.arxiv_2405_07787.greedyBTransforms`,
  `Papers.arxiv_2405_07787.greedyUpperMatrix`,
  `Papers.arxiv_2405_07787.IsStrictBStepOn`,
  `Papers.arxiv_2405_07787.IsStrictBProductOn`
* `Papers.arxiv_2405_07787.theorem_u_transforms`,
  `Papers.arxiv_2405_07787.corollary_u_transforms`,
  `Papers.arxiv_2405_07787.lemma_matrix_mul_2`,
  `Papers.arxiv_2405_07787.theorem_upper_triangular`,
  `Papers.arxiv_2405_07787.corollary_upper_triangular_sparse`,
  `Papers.arxiv_2405_07787.theorem_equivalence_B`
* `Papers.arxiv_2405_07787.exampleB1`, `Papers.arxiv_2405_07787.exampleB2`,
  `Papers.arxiv_2405_07787.exampleU`

## Source correspondence

Read against `main.tex` (Section 4, lines 604–866, and
the prefix-product update formula in Section 5, lines 996–1035):

* Section 4 $B$-transforms:
  `bAuxMatrix`, `bTransformMatrix`, `IsBTransformMatrix`,
  `vecMul_bTransformMatrix_apply_left`, `vecMul_bTransformMatrix_apply_right`,
  `vecMul_bTransformMatrix_apply_of_ne`, `vecMul_bTransformMatrix_eq_robinHood`,
  `bTransformMatrix_nonneg`, `bTransformMatrix_isUpperTriangular`,
  `bTransformMatrix_mem_rowStochastic`.
* Theorem 4.1:
  `DerivedByBTransforms`, `greedyBTransforms`, `greedyUpperMatrix`,
  `theorem_u_transforms`, `theorem_u_transforms_majorizedBy`.
* Corollary 4.2:
  `DerivedByBTransformsBound`, `greedyBTransforms_length_le`,
  `corollary_u_transforms`, `corollary_u_transforms_majorizedBy`.
* Lemma 4.3:
  `IsUpperTriangularRowStochastic`, `lemma_matrix_mul_2`,
  `isUpperTriangularRowStochastic_list_prod`.
* Theorem 4.4:
  `theorem_upper_triangular`, `theorem_upper_triangular_majorizedBy`.
* Corollary 4.5 and Section 5 prefix-product structure:
  `IsStrictBStepOn`, `IsStrictBProductOn`, `greedyUpperMatrix_card_ne_zero_le`,
  `corollary_upper_triangular_sparse`, `corollary_upper_triangular_sparse_majorizedBy`.
* Theorem 4.6:
  `theorem_equivalence_B`, `theorem_equivalence_B_majorizedBy`.
* Example 4.7:
  `exampleB1`, `exampleB2`, `exampleU`, `exampleB1_eq`, `exampleB2_eq`,
  `vecMul_exampleB1`, `vecMul_exampleU`, `exampleU_eq`, `exampleU_ne_exampleLInv`.

## Formalization Notes

None.
-/

public section

open Finset Function Matrix

namespace Papers.arxiv_2405_07787

/-! ### 1. Section 4: $B$-transforms and upper triangular row-stochastic matrices -/

section UpperTriangularMajorization

variable {n : ℕ}

/-- The auxiliary two-entry matrix `Y` of a $B$-transform for indices `(i, j)` and scalar `t`,
with entry `t` at `(i, j)`, `-t` at `(i, i)`, and `0` elsewhere. -/
noncomputable def bAuxMatrix (i j : Fin n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.single i j t - Matrix.single i i t

/-- Definitional expansion of `bAuxMatrix`. -/
theorem bAuxMatrix_def (i j : Fin n) (t : ℝ) :
    bAuxMatrix i j t = Matrix.single i j t - Matrix.single i i t := by
  rfl

/-- Explicit entry formula for `bAuxMatrix i j t`. -/
theorem bAuxMatrix_apply (i j : Fin n) (t : ℝ) (l m : Fin n) :
    bAuxMatrix i j t l m =
      (if i = l ∧ j = m then t else 0) - if i = l ∧ i = m then t else 0 := by
  rfl

/-- The $B$-transform matrix `B = 1 + bAuxMatrix i j t`. -/
noncomputable def bTransformMatrix (i j : Fin n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + bAuxMatrix i j t

/-- Definitional expansion of `bTransformMatrix`. -/
theorem bTransformMatrix_def (i j : Fin n) (t : ℝ) :
    bTransformMatrix i j t = 1 + bAuxMatrix i j t := by
  rfl

/-- Explicit entry formula for `bTransformMatrix i j t`. -/
theorem bTransformMatrix_apply (i j : Fin n) (t : ℝ) (l m : Fin n) :
    bTransformMatrix i j t l m =
      (if l = m then 1 else 0) +
        ((if i = l ∧ j = m then t else 0) - if i = l ∧ i = m then t else 0) := by
  rfl

/-- A matrix `B` is a $B$-transform matrix if `B = bTransformMatrix i j t` for some indices
`i < j` and parameter `t ∈ [0, 1]`. -/
def IsBTransformMatrix (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (i j : Fin n) (t : ℝ), i < j ∧ 0 ≤ t ∧ t ≤ 1 ∧ B = bTransformMatrix i j t

/-- Definitional expansion of `IsBTransformMatrix`. -/
theorem isBTransformMatrix_def (B : Matrix (Fin n) (Fin n) ℝ) :
    IsBTransformMatrix B ↔
      ∃ (i j : Fin n) (t : ℝ), i < j ∧ 0 ≤ t ∧ t ≤ 1 ∧ B = bTransformMatrix i j t := by
  rfl

@[simp, grind =]
theorem isBTransformMatrix_iff {B : Matrix (Fin n) (Fin n) ℝ} :
    IsBTransformMatrix B ↔
      ∃ (i j : Fin n) (t : ℝ), i < j ∧ 0 ≤ t ∧ t ≤ 1 ∧ B = bTransformMatrix i j t := by
  rfl

private lemma vecMul_single_right (y : Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    y ᵥ* Matrix.single i j t = Pi.single j (t * y i) := by
  ext m
  simp only [vecMul, dotProduct, Matrix.single_apply]
  by_cases hjm : j = m
  · subst hjm
    rw [Pi.single_eq_same, Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro l _ hli
      simp [hli.symm]
    · intro hi
      exact False.elim (hi (mem_univ i))
  · rw [Pi.single_eq_of_ne' hjm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [hjm]

/-- Row-vector multiplication by `bTransformMatrix i j t` adds `t * y i` to coordinate `j` and
subtracts `t * y i` from coordinate `i`. -/
theorem vecMul_bTransformMatrix (y : Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    y ᵥ* bTransformMatrix i j t =
      y + Pi.single j (t * y i) - Pi.single i (t * y i) := by
  rw [bTransformMatrix_def, bAuxMatrix_def, vecMul_add, vecMul_sub, vecMul_one,
    vecMul_single_right, vecMul_single_right, add_sub_assoc]

/-- Evaluation of `y ᵥ* bTransformMatrix i j t` at index `i` when `i ≠ j`. -/
@[simp, grind =]
theorem vecMul_bTransformMatrix_apply_left (y : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    (y ᵥ* bTransformMatrix i j t) i = y i - t * y i := by
  rw [vecMul_bTransformMatrix]
  simp [hij]

/-- Evaluation of `y ᵥ* bTransformMatrix i j t` at index `j` when `i ≠ j`. -/
@[simp, grind =]
theorem vecMul_bTransformMatrix_apply_right (y : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    (y ᵥ* bTransformMatrix i j t) j = y j + t * y i := by
  rw [vecMul_bTransformMatrix]
  simp [hij.symm]

/-- Evaluation of `y ᵥ* bTransformMatrix i j t` at any index `m ∉ {i, j}`. -/
@[simp, grind =]
theorem vecMul_bTransformMatrix_apply_of_ne (y : Fin n → ℝ) {i j m : Fin n} (t : ℝ)
    (hmi : m ≠ i) (hmj : m ≠ j) :
    (y ᵥ* bTransformMatrix i j t) m = y m := by
  rw [vecMul_bTransformMatrix]
  simp [hmi, hmj]

/-- Row-vector multiplication by `bTransformMatrix i j t` equals
`TauCeti.robinHood y i j (t * y i)`. -/
theorem vecMul_bTransformMatrix_eq_robinHood (y : Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    y ᵥ* bTransformMatrix i j t = TauCeti.robinHood y i j (t * y i) := by
  ext m
  rcases eq_or_ne i j with rfl | hij
  · simp [vecMul_bTransformMatrix]
  · by_cases hmi : m = i
    · subst hmi
      rw [vecMul_bTransformMatrix_apply_left y hij, TauCeti.robinHood_apply_left y hij]
    · by_cases hmj : m = j
      · subst hmj
        rw [vecMul_bTransformMatrix_apply_right y hij, TauCeti.robinHood_apply_right y hij]
      · rw [vecMul_bTransformMatrix_apply_of_ne y t hmi hmj,
          TauCeti.robinHood_apply_of_ne y hmi hmj]

/-- For `t ∈ [0, 1]`, all entries of `bTransformMatrix i j t` are nonnegative. -/
theorem bTransformMatrix_nonneg (i j : Fin n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (l m : Fin n) :
    0 ≤ bTransformMatrix i j t l m := by
  rw [bTransformMatrix_apply]
  by_cases hil : i = l
  · subst hil
    by_cases him : i = m
    · subst him
      by_cases hij : j = i <;> simp [hij, ht1]
    · by_cases hjm : j = m <;> simp [him, hjm, ht0]
  · by_cases hlm : l = m
    · subst hlm; simp [hil]
    · simp [hil, hlm]

/-- For `i < j`, `bTransformMatrix i j t` is upper triangular. -/
theorem bTransformMatrix_isUpperTriangular {i j : Fin n} (hij : i < j) (t : ℝ) :
    (bTransformMatrix i j t).IsUpperTriangular := by
  intro l m hml
  have hlt : m < l := hml
  rw [bTransformMatrix_apply]
  have hne : l ≠ m := hlt.ne'
  have h1 : ¬(i = l ∧ j = m) := by
    rintro ⟨rfl, rfl⟩
    exact lt_asymm hij hlt
  have h2 : ¬(i = l ∧ i = m) := by
    rintro ⟨rfl, rfl⟩
    exact lt_irrefl _ hlt
  simp [hne, h1, h2]

/-- For `t ∈ [0, 1]`, `bTransformMatrix i j t` is row-stochastic. -/
theorem bTransformMatrix_mem_rowStochastic (i j : Fin n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    bTransformMatrix i j t ∈ rowStochastic ℝ (Fin n) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨bTransformMatrix_nonneg i j ht0 ht1, fun l ↦ ?_⟩
  simp only [bTransformMatrix_apply, sum_add_distrib, sum_sub_distrib]
  have h1 : ∑ m : Fin n, (if l = m then (1 : ℝ) else 0) = 1 := by simp
  have h2 : ∑ m : Fin n, (if i = l ∧ j = m then t else 0) = if i = l then t else 0 := by
    by_cases hil : i = l <;> simp [hil]
  have h3 : ∑ m : Fin n, (if i = l ∧ i = m then t else 0) = if i = l then t else 0 := by
    by_cases hil : i = l <;> simp [hil]
  rw [h1, h2, h3, sub_self, add_zero]

/-- A square matrix `U : Matrix (Fin n) (Fin n) ℝ` is upper triangular and row-stochastic. -/
def IsUpperTriangularRowStochastic (U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  U.IsUpperTriangular ∧ U ∈ rowStochastic ℝ (Fin n)

/-- Definitional expansion of `IsUpperTriangularRowStochastic`. -/
theorem isUpperTriangularRowStochastic_def (U : Matrix (Fin n) (Fin n) ℝ) :
    IsUpperTriangularRowStochastic U ↔ U.IsUpperTriangular ∧ U ∈ rowStochastic ℝ (Fin n) := by
  rfl

@[simp, grind =]
theorem isUpperTriangularRowStochastic_iff {U : Matrix (Fin n) (Fin n) ℝ} :
    IsUpperTriangularRowStochastic U ↔ U.IsUpperTriangular ∧ U ∈ rowStochastic ℝ (Fin n) := by
  rfl

/-- The identity matrix is upper triangular and row-stochastic. -/
theorem isUpperTriangularRowStochastic_one :
    IsUpperTriangularRowStochastic (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨blockTriangular_one, Submonoid.one_mem _⟩

/-- For `i < j` and `t ∈ [0, 1]`, `bTransformMatrix i j t` is upper triangular and
row-stochastic. -/
theorem bTransformMatrix_isUpperTriangularRowStochastic {i j : Fin n} (hij : i < j)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsUpperTriangularRowStochastic (bTransformMatrix i j t) :=
  ⟨bTransformMatrix_isUpperTriangular hij t, bTransformMatrix_mem_rowStochastic i j ht0 ht1⟩

/-- Every $B$-transform matrix is upper triangular and row-stochastic. -/
theorem IsBTransformMatrix.isUpperTriangularRowStochastic {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsBTransformMatrix B) :
    IsUpperTriangularRowStochastic B := by
  rcases hB with ⟨i, j, t, hij, ht0, ht1, rfl⟩
  exact bTransformMatrix_isUpperTriangularRowStochastic hij ht0 ht1

/-- **Closure of upper triangular row-stochastic matrices under multiplication**: if `C` and `D`
are upper triangular row-stochastic matrices, then `C * D` is upper triangular and
row-stochastic. -/
theorem lemma_matrix_mul_2 {C D : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsUpperTriangularRowStochastic C) (hD : IsUpperTriangularRowStochastic D) :
    IsUpperTriangularRowStochastic (C * D) :=
  ⟨hC.1.mul hD.1, Submonoid.mul_mem _ hC.2 hD.2⟩

/-- The product of any list of upper triangular row-stochastic matrices is upper triangular and
row-stochastic. -/
theorem isUpperTriangularRowStochastic_list_prod
    {L : List (Matrix (Fin n) (Fin n) ℝ)}
    (hL : ∀ M ∈ L, IsUpperTriangularRowStochastic M) :
    IsUpperTriangularRowStochastic L.prod := by
  induction L with
  | nil => simpa using isUpperTriangularRowStochastic_one
  | cons M L ih =>
    rw [List.prod_cons]
    exact lemma_matrix_mul_2 (hL M List.mem_cons_self)
      (ih fun N hN ↦ hL N (List.mem_cons_of_mem M hN))

/-- A vector `x` can be derived from `y` by successive applications of a finite number of
$B$-transforms. -/
def DerivedByBTransforms (y x : Fin n → ℝ) : Prop :=
  ∃ L : List (Matrix (Fin n) (Fin n) ℝ),
    (∀ B ∈ L, IsBTransformMatrix B) ∧ x = y ᵥ* L.prod

/-- Definitional expansion of `DerivedByBTransforms`. -/
theorem derivedByBTransforms_def (y x : Fin n → ℝ) :
    DerivedByBTransforms y x ↔
      ∃ L : List (Matrix (Fin n) (Fin n) ℝ),
        (∀ B ∈ L, IsBTransformMatrix B) ∧ x = y ᵥ* L.prod := by
  rfl

@[simp, grind =]
theorem derivedByBTransforms_iff {y x : Fin n → ℝ} :
    DerivedByBTransforms y x ↔
      ∃ L : List (Matrix (Fin n) (Fin n) ℝ),
        (∀ B ∈ L, IsBTransformMatrix B) ∧ x = y ᵥ* L.prod := by
  rfl

/-- A vector `x` can be derived from `y` by successive applications of at most `bound`
$B$-transforms. -/
def DerivedByBTransformsBound (y x : Fin n → ℝ) (bound : ℕ) : Prop :=
  ∃ L : List (Matrix (Fin n) (Fin n) ℝ),
    L.length ≤ bound ∧ (∀ B ∈ L, IsBTransformMatrix B) ∧ x = y ᵥ* L.prod

/-- Definitional expansion of `DerivedByBTransformsBound`. -/
theorem derivedByBTransformsBound_def (y x : Fin n → ℝ) (bound : ℕ) :
    DerivedByBTransformsBound y x bound ↔
      ∃ L : List (Matrix (Fin n) (Fin n) ℝ),
        L.length ≤ bound ∧ (∀ B ∈ L, IsBTransformMatrix B) ∧ x = y ᵥ* L.prod := by
  rfl

@[simp, grind =]
theorem derivedByBTransformsBound_iff {y x : Fin n → ℝ} {bound : ℕ} :
    DerivedByBTransformsBound y x bound ↔
      ∃ L : List (Matrix (Fin n) (Fin n) ℝ),
        L.length ≤ bound ∧ (∀ B ∈ L, IsBTransformMatrix B) ∧ x = y ᵥ* L.prod := by
  rfl

/-- Bounded $B$-transform derivability implies finite $B$-transform derivability. -/
theorem DerivedByBTransformsBound.derivedByBTransforms {y x : Fin n → ℝ} {bound : ℕ}
    (h : DerivedByBTransformsBound y x bound) :
    DerivedByBTransforms y x := by
  rcases h with ⟨L, _, hB, hx⟩
  exact ⟨L, hB, hx⟩

/-- Every vector derived from `y` by a finite sequence of $B$-transforms is of the form `y ᵥ* U`
for an upper triangular row-stochastic matrix `U`. -/
theorem DerivedByBTransforms.exists_upperTriangularRowStochastic {y x : Fin n → ℝ}
    (h : DerivedByBTransforms y x) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, IsUpperTriangularRowStochastic U ∧ x = y ᵥ* U := by
  rcases h with ⟨L, hB, rfl⟩
  exact ⟨L.prod,
    isUpperTriangularRowStochastic_list_prod fun B hBL ↦ (hB B hBL).isUpperTriangularRowStochastic,
    rfl⟩

/-- If `y` has nonnegative components and `x = y ᵥ* U` for an upper triangular row-stochastic
matrix `U`, then `PrefixMajorizedBy x y`. -/
theorem prefixMajorizedBy_of_vecMul_isUpperTriangularRowStochastic {x y : Fin n → ℝ}
    (hy : IsNonnegVec y) {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsUpperTriangularRowStochastic U) (hx : x = y ᵥ* U) :
    PrefixMajorizedBy x y := by
  subst hx
  rcases hU with ⟨hUtri, hUstoch⟩
  rw [mem_rowStochastic_iff_sum] at hUstoch
  rcases hUstoch with ⟨hUnonneg, hUrow⟩
  have hprefix_zero : ∀ (i k : Fin n), k < i → ∑ j ≤ k, U i j = 0 := by
    intro i k hki
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    exact hUtri (lt_of_le_of_lt (mem_Iic.mp hj) hki)
  have hprefix_le_one : ∀ (i k : Fin n), ∑ j ≤ k, U i j ≤ 1 := by
    intro i k
    rw [← hUrow i]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ hUnonneg i j
  rw [prefixMajorizedBy_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · calc ∑ j ≤ k, (y ᵥ* U) j
        = ∑ i : Fin n, y i * ∑ j ≤ k, U i j := by
          simp only [vecMul, dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = ∑ i ≤ k, y i * ∑ j ≤ k, U i j := by
          refine (Finset.sum_subset (subset_univ (Iic k)) fun i _ hik ↦ ?_).symm
          rw [mem_Iic, not_le] at hik
          rw [hprefix_zero i k hik, mul_zero]
      _ ≤ ∑ i ≤ k, y i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simpa using mul_le_mul_of_nonneg_left (hprefix_le_one i k) (isNonnegVec_iff.mp hy i)
  · calc ∑ j : Fin n, (y ᵥ* U) j
        = ∑ i : Fin n, y i * ∑ j : Fin n, U i j := by
          simp only [vecMul, dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = ∑ i : Fin n, y i := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hUrow i, mul_one]

/-! ### 2. Prefix-product invariants for $B$-transforms -/

private lemma mul_single_apply_right (C : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) (t : ℝ)
    (r c : Fin n) :
    (C * Matrix.single j k t) r c = if k = c then C r j * t else 0 := by
  simp only [Matrix.mul_apply, Matrix.single_apply]
  by_cases hkc : k = c
  · subst hkc
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      simp [hlj.symm]
    · intro hj
      exact False.elim (hj (mem_univ j))
  · simp [hkc]

/-- Explicit entry formula for `C * bTransformMatrix j k t`. -/
theorem mul_bTransformMatrix_apply (C : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) (t : ℝ)
    (r c : Fin n) :
    (C * bTransformMatrix j k t) r c =
      C r c + (if k = c then C r j * t else 0) - if j = c then C r j * t else 0 := by
  rw [bTransformMatrix_def, bAuxMatrix_def, mul_add, mul_sub, mul_one,
    Matrix.add_apply, Matrix.sub_apply, mul_single_apply_right, mul_single_apply_right,
    add_sub_assoc]

/-- A single strict $B$-transform step `B = bTransformMatrix j k t` with `j < k` and `0 < t < 1`,
from a source row `j ∈ Spos` to a target column `k ∈ Sneg`. -/
def IsStrictBStepOn (Spos Sneg : Finset (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (j k : Fin n) (t : ℝ),
    j ∈ Spos ∧ k ∈ Sneg ∧ j < k ∧ 0 < t ∧ t < 1 ∧ B = bTransformMatrix j k t

/-- Definitional expansion of `IsStrictBStepOn`. -/
theorem isStrictBStepOn_def (Spos Sneg : Finset (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ) :
    IsStrictBStepOn Spos Sneg B ↔
      ∃ (j k : Fin n) (t : ℝ),
        j ∈ Spos ∧ k ∈ Sneg ∧ j < k ∧ 0 < t ∧ t < 1 ∧ B = bTransformMatrix j k t := by
  rfl

@[simp, grind =]
theorem isStrictBStepOn_iff {Spos Sneg : Finset (Fin n)} {B : Matrix (Fin n) (Fin n) ℝ} :
    IsStrictBStepOn Spos Sneg B ↔
      ∃ (j k : Fin n) (t : ℝ),
        j ∈ Spos ∧ k ∈ Sneg ∧ j < k ∧ 0 < t ∧ t < 1 ∧ B = bTransformMatrix j k t := by
  rfl

/-- Every strict $B$-transform step is a $B$-transform matrix. -/
theorem IsStrictBStepOn.isBTransformMatrix {Spos Sneg : Finset (Fin n)}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsStrictBStepOn Spos Sneg B) :
    IsBTransformMatrix B := by
  rcases hB with ⟨j, k, t, _, _, hjk, ht0, ht1, rfl⟩
  exact ⟨j, k, t, hjk, ht0.le, ht1.le, rfl⟩

/-- Structural invariant satisfied by any product `C` of strict $B$-transform steps from `Spos`
to `Sneg`: `C` is upper triangular and row-stochastic, has positive diagonal entries in `(0, 1]`,
has diagonal entry `1` outside `Spos`, and has all nonzero off-diagonal entries in
`Spos × Sneg`. -/
def IsStrictBProductOn (Spos Sneg : Finset (Fin n)) (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsUpperTriangularRowStochastic C ∧
    (∀ i : Fin n, 0 < C i i ∧ C i i ≤ 1) ∧
    (∀ i : Fin n, i ∉ Spos → C i i = 1) ∧
    (∀ r c : Fin n, r ≠ c → C r c ≠ 0 → r ∈ Spos ∧ c ∈ Sneg)

/-- Definitional expansion of `IsStrictBProductOn`. -/
theorem isStrictBProductOn_def (Spos Sneg : Finset (Fin n)) (C : Matrix (Fin n) (Fin n) ℝ) :
    IsStrictBProductOn Spos Sneg C ↔
      IsUpperTriangularRowStochastic C ∧
        (∀ i : Fin n, 0 < C i i ∧ C i i ≤ 1) ∧
        (∀ i : Fin n, i ∉ Spos → C i i = 1) ∧
        (∀ r c : Fin n, r ≠ c → C r c ≠ 0 → r ∈ Spos ∧ c ∈ Sneg) := by
  rfl

/-- The identity matrix satisfies `IsStrictBProductOn Spos Sneg`. -/
theorem isStrictBProductOn_one (Spos Sneg : Finset (Fin n)) :
    IsStrictBProductOn Spos Sneg (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine ⟨isUpperTriangularRowStochastic_one, fun i ↦ by simp, fun i _ ↦ by simp, ?_⟩
  intro r c hrc hne
  exact False.elim (hne (one_apply_ne hrc))

/-- A matrix satisfying `IsStrictBProductOn` is upper triangular and row-stochastic. -/
theorem IsStrictBProductOn.isUpperTriangularRowStochastic {Spos Sneg : Finset (Fin n)}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsStrictBProductOn Spos Sneg C) :
    IsUpperTriangularRowStochastic C :=
  hC.1

/-- Every entry of a matrix satisfying `IsStrictBProductOn` is nonnegative. -/
theorem IsStrictBProductOn.nonneg {Spos Sneg : Finset (Fin n)}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsStrictBProductOn Spos Sneg C) (r c : Fin n) :
    0 ≤ C r c :=
  (mem_rowStochastic_iff_sum.mp hC.1.2).1 r c

/-- Every diagonal entry of a matrix satisfying `IsStrictBProductOn` is positive. -/
theorem IsStrictBProductOn.diag_pos {Spos Sneg : Finset (Fin n)}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsStrictBProductOn Spos Sneg C) (i : Fin n) :
    0 < C i i :=
  (hC.2.1 i).1

/-- Every diagonal entry of a matrix satisfying `IsStrictBProductOn` is at most `1`. -/
theorem IsStrictBProductOn.diag_le_one {Spos Sneg : Finset (Fin n)}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsStrictBProductOn Spos Sneg C) (i : Fin n) :
    C i i ≤ 1 :=
  (hC.2.1 i).2

/-- If `Disjoint Spos Sneg` and `j ∈ Spos`, every off-diagonal entry in column `j` vanishes. -/
theorem IsStrictBProductOn.apply_eq_zero_of_mem_spos {Spos Sneg : Finset (Fin n)}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsStrictBProductOn Spos Sneg C)
    (hdisj : Disjoint Spos Sneg) {j r : Fin n} (hj : j ∈ Spos) (hrj : r ≠ j) :
    C r j = 0 := by
  by_contra hne
  exact Finset.disjoint_left.mp hdisj hj (hC.2.2.2 r j hrj hne).2

/-- If `Disjoint Spos Sneg` and `j ∈ Spos`, the `j`-th column sum of `C` equals `C j j`. -/
theorem IsStrictBProductOn.colSum_eq_diag_of_mem_spos {Spos Sneg : Finset (Fin n)}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsStrictBProductOn Spos Sneg C)
    (hdisj : Disjoint Spos Sneg) {j : Fin n} (hj : j ∈ Spos) :
    ∑ r : Fin n, C r j = C j j := by
  refine Finset.sum_eq_single j (fun r _ hrj ↦ hC.apply_eq_zero_of_mem_spos hdisj hj hrj) ?_
  intro hj_univ
  exact False.elim (hj_univ (mem_univ j))

/-- If `Disjoint Spos Sneg` and `k ∈ Sneg`, the `k`-th diagonal entry of `C` equals `1`. -/
theorem IsStrictBProductOn.diag_eq_one_of_mem_sneg {Spos Sneg : Finset (Fin n)}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsStrictBProductOn Spos Sneg C)
    (hdisj : Disjoint Spos Sneg) {k : Fin n} (hk : k ∈ Sneg) :
    C k k = 1 :=
  hC.2.2.1 k (Finset.disjoint_right.mp hdisj hk)

/-- If `Disjoint Spos Sneg` and `k ∈ Sneg`, the `k`-th column sum of `C` is at least `1`. -/
theorem IsStrictBProductOn.one_le_colSum_of_mem_sneg {Spos Sneg : Finset (Fin n)}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsStrictBProductOn Spos Sneg C)
    (hdisj : Disjoint Spos Sneg) {k : Fin n} (hk : k ∈ Sneg) :
    1 ≤ ∑ r : Fin n, C r k := by
  rw [← hC.diag_eq_one_of_mem_sneg hdisj hk]
  exact Finset.single_le_sum (fun r _ ↦ hC.nonneg r k) (mem_univ k)

/-- Every column sum of a matrix satisfying `IsStrictBProductOn` is positive. -/
theorem IsStrictBProductOn.colSum_pos {Spos Sneg : Finset (Fin n)}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsStrictBProductOn Spos Sneg C) (i : Fin n) :
    0 < ∑ r : Fin n, C r i :=
  lt_of_lt_of_le (hC.diag_pos i)
    (Finset.single_le_sum (fun r _ ↦ hC.nonneg r i) (mem_univ i))

/-- Entry update formula at `(j, j)` for `C * bTransformMatrix j k t` when `j ≠ k`. -/
theorem mul_bTransformMatrix_apply_diag (C : Matrix (Fin n) (Fin n) ℝ)
    {j k : Fin n} (hjk : j ≠ k) (t : ℝ) :
    (C * bTransformMatrix j k t) j j = C j j - t * C j j := by
  rw [mul_bTransformMatrix_apply]
  simp [hjk.symm]
  ring

/-- Entry update formula at `(j, k)` for `C * bTransformMatrix j k t` when `j ≠ k`. -/
theorem mul_bTransformMatrix_apply_target (C : Matrix (Fin n) (Fin n) ℝ)
    {j k : Fin n} (hjk : j ≠ k) (t : ℝ) :
    (C * bTransformMatrix j k t) j k = C j k + t * C j j := by
  rw [mul_bTransformMatrix_apply]
  simp [hjk]
  ring

/-- Entry invariance outside `{(j, j), (j, k)}` for `C * bTransformMatrix j k t` when
`Disjoint Spos Sneg` and `j ∈ Spos`. -/
theorem IsStrictBProductOn.mul_bTransformMatrix_apply_of_ne {Spos Sneg : Finset (Fin n)}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsStrictBProductOn Spos Sneg C)
    (hdisj : Disjoint Spos Sneg) {j k r c : Fin n} (hj : j ∈ Spos) (t : ℝ)
    (hjj : ¬(r = j ∧ c = j)) (hjk : ¬(r = j ∧ c = k)) :
    (C * bTransformMatrix j k t) r c = C r c := by
  rw [mul_bTransformMatrix_apply]
  by_cases hrj : r = j
  · subst hrj
    have hcj : r ≠ c := fun h ↦ hjj ⟨rfl, h.symm⟩
    have hck : k ≠ c := fun h ↦ hjk ⟨rfl, h.symm⟩
    simp [hcj, hck]
  · simp [hC.apply_eq_zero_of_mem_spos hdisj hj hrj]

/-- Source column-sum update formula for `C * bTransformMatrix j k t` when `Disjoint Spos Sneg`,
`j ∈ Spos`, and `j ≠ k`. -/
theorem IsStrictBProductOn.colSum_mul_bTransformMatrix_source {Spos Sneg : Finset (Fin n)}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsStrictBProductOn Spos Sneg C)
    (hdisj : Disjoint Spos Sneg) {j k : Fin n} (hj : j ∈ Spos) (hjk : j ≠ k) (t : ℝ) :
    ∑ r : Fin n, (C * bTransformMatrix j k t) r j = (1 - t) * C j j := by
  rw [Finset.sum_eq_single j]
  · rw [mul_bTransformMatrix_apply_diag C hjk t]
    ring
  · intro r _ hrj
    rw [hC.mul_bTransformMatrix_apply_of_ne hdisj hj t (fun h ↦ hrj h.1) (fun h ↦ hrj h.1),
      hC.apply_eq_zero_of_mem_spos hdisj hj hrj]
  · intro hj_univ
    exact False.elim (hj_univ (mem_univ j))

/-- Target column-sum update formula for `C * bTransformMatrix j k t` when `Disjoint Spos Sneg`,
`j ∈ Spos`, and `j ≠ k`. -/
theorem IsStrictBProductOn.colSum_mul_bTransformMatrix_target {Spos Sneg : Finset (Fin n)}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsStrictBProductOn Spos Sneg C)
    (hdisj : Disjoint Spos Sneg) {j k : Fin n} (hj : j ∈ Spos) (hjk : j ≠ k) (t : ℝ) :
    ∑ r : Fin n, (C * bTransformMatrix j k t) r k = (∑ r : Fin n, C r k) + t * C j j := by
  rw [← Finset.sum_erase_add _ _ (mem_univ j),
    ← Finset.sum_erase_add _ (fun r ↦ C r k) (mem_univ j),
    mul_bTransformMatrix_apply_target C hjk t]
  have hcongr :
      ∑ r ∈ univ.erase j, (C * bTransformMatrix j k t) r k = ∑ r ∈ univ.erase j, C r k := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrj : r ≠ j := (mem_erase.mp hr).1
    exact hC.mul_bTransformMatrix_apply_of_ne hdisj hj t (fun h ↦ hrj h.1) (fun h ↦ hrj h.1)
  rw [hcongr, add_assoc]

/-- Column-sum invariance outside `{j, k}` for `C * bTransformMatrix j k t` when
`Disjoint Spos Sneg` and `j ∈ Spos`. -/
theorem IsStrictBProductOn.colSum_mul_bTransformMatrix_of_ne {Spos Sneg : Finset (Fin n)}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsStrictBProductOn Spos Sneg C)
    (hdisj : Disjoint Spos Sneg) {j k c : Fin n} (hj : j ∈ Spos) (t : ℝ)
    (hcj : c ≠ j) (hck : c ≠ k) :
    ∑ r : Fin n, (C * bTransformMatrix j k t) r c = ∑ r : Fin n, C r c := by
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact hC.mul_bTransformMatrix_apply_of_ne hdisj hj t (fun h ↦ hcj h.2) (fun h ↦ hck h.2)

/-- Right multiplication by a strict $B$-transform step preserves `IsStrictBProductOn` when
`Disjoint Spos Sneg`. -/
theorem IsStrictBProductOn.mul {Spos Sneg : Finset (Fin n)}
    {C B : Matrix (Fin n) (Fin n) ℝ} (hC : IsStrictBProductOn Spos Sneg C)
    (hB : IsStrictBStepOn Spos Sneg B) (hdisj : Disjoint Spos Sneg) :
    IsStrictBProductOn Spos Sneg (C * B) := by
  rcases hB with ⟨j, k, t, hj, hk, hjk, ht0, ht1, rfl⟩
  refine ⟨lemma_matrix_mul_2 hC.1
    (bTransformMatrix_isUpperTriangularRowStochastic hjk ht0.le ht1.le),
    fun i ↦ ?_, fun i hi ↦ ?_, fun r c hrc hne ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [mul_bTransformMatrix_apply_diag C hjk.ne t]
      have hfactor : C i i - t * C i i = (1 - t) * C i i := by ring
      rw [hfactor]
      refine ⟨mul_pos (sub_pos.mpr ht1) (hC.diag_pos i), ?_⟩
      calc (1 - t) * C i i ≤ 1 * C i i :=
            mul_le_mul_of_nonneg_right (by linarith) (hC.diag_pos i).le
        _ ≤ 1 := by simpa using hC.diag_le_one i
    · rw [hC.mul_bTransformMatrix_apply_of_ne hdisj hj t
        (fun h ↦ hij h.1) (fun h ↦ hij h.1)]
      exact hC.2.1 i
  · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    rw [hC.mul_bTransformMatrix_apply_of_ne hdisj hj t
      (fun h ↦ hij h.1) (fun h ↦ hij h.1)]
    exact hC.2.2.1 i hi
  · by_cases h_jk : r = j ∧ c = k
    · rcases h_jk with ⟨rfl, rfl⟩
      exact ⟨hj, hk⟩
    · have h_jj : ¬(r = j ∧ c = j) := fun ⟨hr, hc⟩ ↦ hrc (hr.trans hc.symm)
      rw [hC.mul_bTransformMatrix_apply_of_ne hdisj hj t h_jj h_jk] at hne
      exact hC.2.2.2 r c hrc hne

/-- The product of any list of strict $B$-transform steps satisfies `IsStrictBProductOn` when
`Disjoint Spos Sneg`. -/
theorem isStrictBProductOn_list_prod {Spos Sneg : Finset (Fin n)}
    (hdisj : Disjoint Spos Sneg) {L : List (Matrix (Fin n) (Fin n) ℝ)}
    (hL : ∀ B ∈ L, IsStrictBStepOn Spos Sneg B) :
    IsStrictBProductOn Spos Sneg L.prod := by
  induction L using List.reverseRecOn with
  | nil => simpa using isStrictBProductOn_one Spos Sneg
  | append_singleton L B ih =>
    rw [List.prod_append, List.prod_singleton]
    exact (ih fun M hM ↦ hL M (List.mem_append_left [B] hM)).mul
      (hL B (List.mem_append_right L (List.mem_singleton_self B))) hdisj

private lemma mul_bTransformMatrix_sparse_step {x y₀ : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {j k : Fin n} (t : ℝ)
    (hj : x j < y₀ j) (hk : y₀ k < x k)
    (hsupp : ∀ r c : Fin n, r ≠ c → C r c ≠ 0 → x r < y₀ r ∧ y₀ c < x c) :
    (∀ r c : Fin n, r ≠ c → (C * bTransformMatrix j k t) r c ≠ 0 → x r < y₀ r ∧ y₀ c < x c) ∧
      #{p : Fin n × Fin n | (C * bTransformMatrix j k t) p.1 p.2 ≠ 0} ≤
        #{p : Fin n × Fin n | C p.1 p.2 ≠ 0} + 1 := by
  have hCrj : ∀ r : Fin n, r ≠ j → C r j = 0 := by
    intro r hrj
    by_contra hne
    have h := (hsupp r j hrj hne).2
    exact lt_asymm hj h
  have hentry : ∀ r c : Fin n, ¬(r = j ∧ c = j) → ¬(r = j ∧ c = k) →
      (C * bTransformMatrix j k t) r c = C r c := by
    intro r c hne_jj hne_jk
    rw [mul_bTransformMatrix_apply]
    by_cases hrj : r = j
    · subst hrj
      have hcj : r ≠ c := fun h ↦ hne_jj ⟨rfl, h.symm⟩
      have hck : k ≠ c := fun h ↦ hne_jk ⟨rfl, h.symm⟩
      simp [hcj, hck]
    · simp [hCrj r hrj]
  refine ⟨fun r c hrc hne ↦ ?_, ?_⟩
  · by_cases hjk : r = j ∧ c = k
    · rcases hjk with ⟨rfl, rfl⟩
      exact ⟨hj, hk⟩
    · have hjj : ¬(r = j ∧ c = j) := fun ⟨hr, hc⟩ ↦ hrc (hr.trans hc.symm)
      rw [hentry r c hjj hjk] at hne
      exact hsupp r c hrc hne
  · have hsub :
        (univ.filter fun p : Fin n × Fin n ↦ (C * bTransformMatrix j k t) p.1 p.2 ≠ 0) ⊆
          insert (j, k) (univ.filter fun p : Fin n × Fin n ↦ C p.1 p.2 ≠ 0) := by
      intro ⟨r, c⟩ hp
      simp only [mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq] at hp ⊢
      by_cases hjk : r = j ∧ c = k
      · exact Or.inl hjk
      · refine Or.inr ?_
        by_cases hjj : r = j ∧ c = j
        · rcases hjj with ⟨rfl, rfl⟩
          rw [mul_bTransformMatrix_apply] at hp
          intro hC0
          apply hp
          simp [hC0]
        · rwa [← hentry r c hjj hjk]
    exact (card_le_card hsub).trans (card_insert_le _ _)

/-! ### 3. Constructive greedy $B$-transform sequence and main Section 4 theorems -/

private lemma card_ne_ge_two_of_sum_eq' {x y : Fin n → ℝ}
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
      have hiD : i ∈ D := by simp [D, hne']
      exact (mem_erase.mp hi).1 (mem_singleton.mp (hj ▸ hiD))
  have hx_split := add_sum_erase univ x (mem_univ j)
  have hy_split := add_sum_erase univ y (mem_univ j)
  exact (mem_filter.mp (hj ▸ mem_singleton_self j : j ∈ D)).2 (by linarith)

private lemma PrefixMajorizedBy.sum_Iio_le {x y : Fin n → ℝ}
    (hxy : PrefixMajorizedBy x y) (j : Fin n) :
    ∑ i < j, x i ≤ ∑ i < j, y i := by
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · have hIio : (Iio j : Finset (Fin n)) = ∅ := by
      ext i
      simp only [mem_Iio, notMem_empty, iff_false, Fin.lt_def]
      omega
    simp [hIio]
  · let j' : Fin n := ⟨j.val - 1, by omega⟩
    have hIio : (Iio j : Finset (Fin n)) = Iic j' := by
      ext i
      simp only [mem_Iio, mem_Iic, Fin.lt_def, Fin.le_def, j']
      omega
    rw [hIio]
    exact hxy.sum_Iic_le j'

private lemma filter_lt_nonempty_of_prefixMajorizedBy_of_ne {x y : Fin n → ℝ}
    (hxy : PrefixMajorizedBy x y) (hne : x ≠ y) :
    (univ.filter fun i : Fin n ↦ x i < y i).Nonempty := by
  by_contra hempty
  have hle : ∀ i : Fin n, y i ≤ x i := fun i ↦ by
    by_contra hlt
    exact hempty ⟨i, by simp [not_le.mp hlt]⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hlt₀ : y i₀ < x i₀ := lt_of_le_of_ne (hle i₀) hi₀.symm
  have hsum_lt := sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, mem_univ i₀, hlt₀⟩
  linarith [hxy.sum_eq]

private lemma filter_gt_nonempty_of_prefixMajorizedBy {x y : Fin n → ℝ}
    (hxy : PrefixMajorizedBy x y)
    (hJ : (univ.filter fun i : Fin n ↦ x i < y i).Nonempty) :
    (univ.filter fun i : Fin n ↦
      (univ.filter fun m : Fin n ↦ x m < y m).max' hJ < i ∧ y i < x i).Nonempty := by
  set J := univ.filter fun m : Fin n ↦ x m < y m
  set j := J.max' hJ
  have hj_lt : x j < y j := (mem_filter.mp (J.max'_mem hJ)).2
  have hafter_j : ∀ i : Fin n, j < i → y i ≤ x i := fun i hji ↦ by
    by_contra hgt
    have hiJ : i ∈ J := by simp [J, not_le.mp hgt]
    exact not_le.mpr hji (Finset.le_max' J i hiJ)
  by_contra hKe
  have heq_after : ∀ i : Fin n, j < i → x i = y i := fun i hji ↦ by
    refine le_antisymm ?_ (hafter_j i hji)
    by_contra hgt
    exact hKe ⟨i, by simp [hji, not_le.mp hgt]⟩
  have hsum_Iic_lt : ∑ i ≤ j, x i < ∑ i ≤ j, y i := by
    have hsplit_x : ∑ i ≤ j, x i = (∑ i < j, x i) + x j := by
      rw [← insert_Iio, sum_insert (by simp), add_comm]
    have hsplit_y : ∑ i ≤ j, y i = (∑ i < j, y i) + y j := by
      rw [← insert_Iio, sum_insert (by simp), add_comm]
    have hIio := hxy.sum_Iio_le j
    linarith
  have hsum_after :
      ∑ i ∈ univ.filter (fun i : Fin n ↦ ¬(i ≤ j)), x i =
        ∑ i ∈ univ.filter (fun i : Fin n ↦ ¬(i ≤ j)), y i := by
    refine sum_congr rfl fun i hi ↦ ?_
    simp only [mem_filter, mem_univ, true_and, not_le] at hi
    exact heq_after i hi
  have hfilter_Iic : univ.filter (fun i : Fin n ↦ i ≤ j) = Iic j := by
    ext i; simp
  have hx_total := sum_filter_add_sum_filter_not univ (fun i : Fin n ↦ i ≤ j) x
  have hy_total := sum_filter_add_sum_filter_not univ (fun i : Fin n ↦ i ≤ j) y
  rw [hfilter_Iic] at hx_total hy_total
  linarith [hxy.sum_eq]

private noncomputable def greedyBSource (x y : Fin n → ℝ)
    (hxy : PrefixMajorizedBy x y) (hne : x ≠ y) : Fin n :=
  (univ.filter fun i : Fin n ↦ x i < y i).max'
    (filter_lt_nonempty_of_prefixMajorizedBy_of_ne hxy hne)

private noncomputable def greedyBTarget (x y : Fin n → ℝ)
    (hxy : PrefixMajorizedBy x y) (hne : x ≠ y) : Fin n :=
  (univ.filter fun i : Fin n ↦ greedyBSource x y hxy hne < i ∧ y i < x i).min'
    (filter_gt_nonempty_of_prefixMajorizedBy hxy
      (filter_lt_nonempty_of_prefixMajorizedBy_of_ne hxy hne))

private noncomputable def greedyBParam (x y : Fin n → ℝ)
    (hxy : PrefixMajorizedBy x y) (hne : x ≠ y) : ℝ :=
  let j := greedyBSource x y hxy hne
  let k := greedyBTarget x y hxy hne
  min (y j - x j) (x k - y k) / y j

private noncomputable def greedyBStepMatrix (x y : Fin n → ℝ)
    (hxy : PrefixMajorizedBy x y) (hne : x ≠ y) : Matrix (Fin n) (Fin n) ℝ :=
  bTransformMatrix (greedyBSource x y hxy hne) (greedyBTarget x y hxy hne)
    (greedyBParam x y hxy hne)

private lemma greedyBStepMatrix_spec {x y : Fin n → ℝ}
    (hx : IsNonnegVec x) (hy : IsNonnegVec y)
    (hxy : PrefixMajorizedBy x y) (hne : x ≠ y) :
    let j := greedyBSource x y hxy hne
    let k := greedyBTarget x y hxy hne
    let t := greedyBParam x y hxy hne
    let B := greedyBStepMatrix x y hxy hne
    j < k ∧ 0 < t ∧ t ≤ 1 ∧ (0 < x j → t < 1) ∧ x j < y j ∧ y k < x k ∧
      IsBTransformMatrix B ∧
      IsNonnegVec (y ᵥ* B) ∧
      PrefixMajorizedBy x (y ᵥ* B) ∧
      #{i : Fin n | x i ≠ (y ᵥ* B) i} < #{i : Fin n | x i ≠ y i} ∧
      (∀ i, x i < (y ᵥ* B) i → x i < y i) ∧
      (∀ i, (y ᵥ* B) i < x i → y i < x i) := by
  have hJ := filter_lt_nonempty_of_prefixMajorizedBy_of_ne hxy hne
  have hK := filter_gt_nonempty_of_prefixMajorizedBy hxy hJ
  set j := greedyBSource x y hxy hne
  set k := greedyBTarget x y hxy hne
  set δ : ℝ := min (y j - x j) (x k - y k)
  set t : ℝ := greedyBParam x y hxy hne
  set B := greedyBStepMatrix x y hxy hne
  have hj_lt : x j < y j :=
    (mem_filter.mp ((univ.filter fun i : Fin n ↦ x i < y i).max'_mem hJ)).2
  have hafter_j : ∀ i : Fin n, j < i → y i ≤ x i := fun i hji ↦ by
    by_contra hgt
    have hiJ : i ∈ univ.filter fun m : Fin n ↦ x m < y m := by simp [not_le.mp hgt]
    exact not_le.mpr hji
      (Finset.le_max' (univ.filter fun m : Fin n ↦ x m < y m) i hiJ)
  have hk_mem : j < k ∧ y k < x k :=
    (mem_filter.mp ((univ.filter fun i : Fin n ↦ j < i ∧ y i < x i).min'_mem hK)).2
  have hjk : j < k := hk_mem.1
  have hk_lt : y k < x k := hk_mem.2
  have hbetween : ∀ i : Fin n, j < i → i < k → y i = x i := fun i hji hik ↦ by
    refine le_antisymm (hafter_j i hji) ?_
    by_contra hgt
    have hiK : i ∈ univ.filter fun m : Fin n ↦ j < m ∧ y m < x m := by
      simp [hji, not_le.mp hgt]
    exact not_le.mpr hik
      (Finset.min'_le (univ.filter fun m : Fin n ↦ j < m ∧ y m < x m) i hiK)
  have hxj_nonneg : 0 ≤ x j := isNonnegVec_iff.mp hx j
  have hyj_pos : 0 < y j := lt_of_le_of_lt hxj_nonneg hj_lt
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hj_lt) (sub_pos.mpr hk_lt)
  have hδ_le_j : δ ≤ y j - x j := min_le_left _ _
  have hδ_le_k : δ ≤ x k - y k := min_le_right _ _
  have hδ_le_yj : δ ≤ y j := hδ_le_j.trans (sub_le_self (y j) hxj_nonneg)
  have ht_pos : 0 < t := div_pos hδ_pos hyj_pos
  have ht1 : t ≤ 1 := div_le_one_of_le₀ hδ_le_yj hyj_pos.le
  have ht_lt_one : 0 < x j → t < 1 := fun hxj_pos ↦ by
    change δ / y j < 1
    rw [div_lt_one hyj_pos]
    exact lt_of_le_of_lt hδ_le_j (sub_lt_self (y j) hxj_pos)
  have htyj : t * y j = δ := div_mul_cancel₀ δ hyj_pos.ne'
  have hy'j : (y ᵥ* B) j = y j - δ := by
    change (y ᵥ* bTransformMatrix j k t) j = y j - δ
    rw [vecMul_bTransformMatrix_apply_left y hjk.ne t, htyj]
  have hy'k : (y ᵥ* B) k = y k + δ := by
    change (y ᵥ* bTransformMatrix j k t) k = y k + δ
    rw [vecMul_bTransformMatrix_apply_right y hjk.ne t, htyj]
  have hy'ne : ∀ m : Fin n, m ≠ j → m ≠ k → (y ᵥ* B) m = y m :=
    fun m hmj hmk ↦ vecMul_bTransformMatrix_apply_of_ne y t hmj hmk
  refine ⟨hjk, ht_pos, ht1, ht_lt_one, hj_lt, hk_lt, ⟨j, k, t, hjk, ht_pos.le, ht1, rfl⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [isNonnegVec_iff]
    intro m
    by_cases hmj : m = j
    · rw [hmj, hy'j]; linarith [hxj_nonneg]
    · by_cases hmk : m = k
      · rw [hmk, hy'k]; linarith [isNonnegVec_iff.mp hy k]
      · rw [hy'ne m hmj hmk]; exact isNonnegVec_iff.mp hy m
  · rw [prefixMajorizedBy_iff]
    refine ⟨fun l ↦ ?_, ?_⟩
    · rcases lt_or_ge l j with hlj | hjl
      · have hsum_eq : ∑ i ≤ l, (y ᵥ* B) i = ∑ i ≤ l, y i := by
          refine sum_congr rfl fun i hi ↦ ?_
          have hij : i < j := lt_of_le_of_lt (mem_Iic.mp hi) hlj
          exact hy'ne i hij.ne (hij.trans hjk).ne
        rw [hsum_eq]
        exact hxy.sum_Iic_le l
      · rcases lt_or_ge l k with hlk | hkl
        · have hfilter_lt : (Iic l).filter (fun i : Fin n ↦ i < j) = Iio j := by
            ext i
            simp only [mem_filter, mem_Iic, mem_Iio, Fin.le_def, Fin.lt_def] at hjl ⊢
            omega
          have hx_split := sum_filter_add_sum_filter_not (Iic l) (fun i : Fin n ↦ i < j) x
          have hy'_split :=
            sum_filter_add_sum_filter_not (Iic l) (fun i : Fin n ↦ i < j) (y ᵥ* B)
          rw [hfilter_lt] at hx_split hy'_split
          have hIio_eq : ∑ i < j, (y ᵥ* B) i = ∑ i < j, y i := by
            refine sum_congr rfl fun i hi ↦ ?_
            have hij : i < j := mem_Iio.mp hi
            exact hy'ne i hij.ne (hij.trans hjk).ne
          have hIio_le : ∑ i < j, x i ≤ ∑ i < j, (y ᵥ* B) i := by
            rw [hIio_eq]
            exact hxy.sum_Iio_le j
          have hrest_le :
              ∑ i ∈ (Iic l).filter (fun i : Fin n ↦ ¬(i < j)), x i ≤
                ∑ i ∈ (Iic l).filter (fun i : Fin n ↦ ¬(i < j)), (y ᵥ* B) i := by
            refine sum_le_sum fun i hi ↦ ?_
            simp only [mem_filter, mem_Iic, not_lt] at hi
            rcases eq_or_lt_of_le hi.2 with rfl | hji
            · rw [hy'j]; linarith
            · have hik : i < k := lt_of_le_of_lt hi.1 hlk
              rw [hy'ne i hji.ne' hik.ne, hbetween i hji hik]
          linarith
        · have hjl' : j ≤ l := hjk.le.trans hkl
          have hsum_eq : ∑ m ≤ l, (y ᵥ* B) m = ∑ m ≤ l, y m := by
            change ∑ m ≤ l, (y ᵥ* bTransformMatrix j k t) m = ∑ m ≤ l, y m
            simp only [vecMul_bTransformMatrix, htyj, Pi.add_apply, Pi.sub_apply,
              sum_add_distrib, sum_sub_distrib, sum_pi_single', mem_Iic, hjl', hkl, ↓reduceIte]
            ring
          rw [hsum_eq]
          exact hxy.sum_Iic_le l
    · change ∑ i : Fin n, x i = ∑ i : Fin n, (y ᵥ* bTransformMatrix j k t) i
      rw [vecMul_bTransformMatrix_eq_robinHood, TauCeti.sum_robinHood, hxy.sum_eq]
  · refine card_lt_card ((ssubset_iff_of_subset fun m hm ↦ ?_).mpr ?_)
    · simp only [mem_filter, mem_univ, true_and] at hm ⊢
      by_cases hmj : m = j
      · exact hmj ▸ hj_lt.ne
      · by_cases hmk : m = k
        · exact hmk ▸ hk_lt.ne'
        · rwa [hy'ne m hmj hmk] at hm
    · rcases min_choice (y j - x j) (x k - y k) with hmin | hmin
      · refine ⟨j, by simp [hj_lt.ne], ?_⟩
        simp only [mem_filter, mem_univ, true_and, not_not]
        rw [hy'j]
        dsimp only [δ]
        linarith
      · refine ⟨k, by simp [hk_lt.ne'], ?_⟩
        simp only [mem_filter, mem_univ, true_and, not_not]
        rw [hy'k]
        dsimp only [δ]
        linarith
  · intro m hm
    by_cases hmj : m = j
    · exact hmj ▸ hj_lt
    · by_cases hmk : m = k
      · rw [hmk, hy'k] at hm; linarith
      · rwa [hy'ne m hmj hmk] at hm
  · intro m hm
    by_cases hmj : m = j
    · rw [hmj, hy'j] at hm; linarith
    · by_cases hmk : m = k
      · exact hmk ▸ hk_lt
      · rwa [hy'ne m hmj hmk] at hm

/-- The explicit greedy sequence of $B$-transform matrices deriving `x` from `y` when `x` and `y`
have nonnegative components and `PrefixMajorizedBy x y`. -/
noncomputable def greedyBTransforms (x y : Fin n → ℝ) :
    List (Matrix (Fin n) (Fin n) ℝ) := by
  classical
  exact if h : IsNonnegVec x ∧ IsNonnegVec y ∧ PrefixMajorizedBy x y ∧ x ≠ y then
    let B := greedyBStepMatrix x y h.2.2.1 h.2.2.2
    B :: greedyBTransforms x (y ᵥ* B)
  else
    []
termination_by #{i : Fin n | x i ≠ y i}
decreasing_by
  exact (greedyBStepMatrix_spec h.1 h.2.1 h.2.2.1 h.2.2.2).2.2.2.2.2.2.2.2.2.1

/-- The upper triangular row-stochastic matrix obtained as the product of
`greedyBTransforms x y`. -/
noncomputable def greedyUpperMatrix (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (greedyBTransforms x y).prod

/-- Definitional expansion of `greedyUpperMatrix`. -/
theorem greedyUpperMatrix_def (x y : Fin n → ℝ) :
    greedyUpperMatrix x y = (greedyBTransforms x y).prod := by
  rfl

private lemma greedyBTransforms_of_not
    {x y : Fin n → ℝ}
    (h : ¬(IsNonnegVec x ∧ IsNonnegVec y ∧ PrefixMajorizedBy x y ∧ x ≠ y)) :
    greedyBTransforms x y = [] := by
  classical
  rw [greedyBTransforms]
  exact dite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

private lemma greedyBTransforms_of_eq {x y : Fin n → ℝ} (h : x = y) :
    greedyBTransforms x y = [] :=
  greedyBTransforms_of_not fun h' ↦ h'.2.2.2 h

private lemma greedyBTransforms_of_ne {x y : Fin n → ℝ}
    (hx : IsNonnegVec x) (hy : IsNonnegVec y)
    (hxy : PrefixMajorizedBy x y) (hne : x ≠ y) :
    greedyBTransforms x y =
      greedyBStepMatrix x y hxy hne ::
        greedyBTransforms x (y ᵥ* greedyBStepMatrix x y hxy hne) := by
  classical
  rw [greedyBTransforms]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hx, hy, hxy, hne⟩)

private lemma card_one_nonzero_le' :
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

private lemma greedyBTransforms_aux {x y₀ : Fin n → ℝ} (hx : IsNonnegVec x) :
    ∀ c : ℕ, ∀ {y : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ},
      #{i : Fin n | x i ≠ y i} = c →
      IsNonnegVec y →
      PrefixMajorizedBy x y →
      (∀ i, x i < y i → x i < y₀ i) →
      (∀ i, y i < x i → y₀ i < x i) →
      (∀ r m : Fin n, r ≠ m → C r m ≠ 0 → x r < y₀ r ∧ y₀ m < x m) →
      ((c = 0 → (greedyBTransforms x y).length = 0) ∧
        (0 < c → (greedyBTransforms x y).length ≤ c - 1) ∧
        (∀ B ∈ greedyBTransforms x y, IsBTransformMatrix B) ∧
        ((∀ i, 0 < x i) →
          ∀ B ∈ greedyBTransforms x y,
            IsStrictBStepOn
              (univ.filter fun i : Fin n ↦ x i < y₀ i)
              (univ.filter fun i : Fin n ↦ y₀ i < x i) B) ∧
        y ᵥ* (greedyBTransforms x y).prod = x ∧
        #{p : Fin n × Fin n | (C * (greedyBTransforms x y).prod) p.1 p.2 ≠ 0} ≤
          #{p : Fin n × Fin n | C p.1 p.2 ≠ 0} + (greedyBTransforms x y).length) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro y C hc hy hxy hlt_pos hlt_neg hsupp
    rcases eq_or_ne x y with rfl | hne
    · rw [greedyBTransforms_of_eq rfl]
      refine ⟨fun _ ↦ rfl, fun hpos ↦ ?_,
        fun _ h ↦ False.elim (List.not_mem_nil h),
        fun _ _ h ↦ False.elim (List.not_mem_nil h),
        by simp, by simp⟩
      simp [← hc] at hpos
    · have hc2 : 2 ≤ c := hc ▸ card_ne_ge_two_of_sum_eq' hxy.sum_eq hne
      have hspec := greedyBStepMatrix_spec hx hy hxy hne
      rcases hspec with
        ⟨hjk, ht_pos, ht1, ht_lt_one, hj_lt, hk_lt, hB, hy', hxy', hcard_lt, hpos', hneg'⟩
      have hstep_eq := greedyBTransforms_of_ne hx hy hxy hne
      set B := greedyBStepMatrix x y hxy hne
      obtain ⟨hsupp', hsparse'⟩ :=
        mul_bTransformMatrix_sparse_step (greedyBParam x y hxy hne)
          (hlt_pos _ hj_lt) (hlt_neg _ hk_lt) hsupp
      have hsparseB :
          #{p : Fin n × Fin n | (C * B) p.1 p.2 ≠ 0} ≤
            #{p : Fin n × Fin n | C p.1 p.2 ≠ 0} + 1 := hsparse'
      set c' := #{i : Fin n | x i ≠ (y ᵥ* B) i}
      have hcard_lt' : c' < c := hc ▸ hcard_lt
      obtain ⟨h0', hpos_len', hB', hstrict', hprod', hcard'⟩ :=
        ih c' hcard_lt' (C := C * B) rfl hy' hxy'
          (fun i hi ↦ hlt_pos i (hpos' i hi))
          (fun i hi ↦ hlt_neg i (hneg' i hi))
          hsupp'
      rw [hstep_eq]
      refine ⟨fun h0 ↦ by omega, fun _ ↦ ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_cons]
        rcases Nat.eq_zero_or_pos c' with hc'0 | hc'pos
        · have hlen0 := h0' hc'0
          omega
        · have hlenpos := hpos_len' hc'pos
          omega
      · intro M hM
        rcases List.mem_cons.mp hM with rfl | hML
        · exact hB
        · exact hB' M hML
      · intro hxpos M hM
        rcases List.mem_cons.mp hM with rfl | hML
        · refine ⟨greedyBSource x y hxy hne, greedyBTarget x y hxy hne,
            greedyBParam x y hxy hne, ?_, ?_, hjk, ht_pos, ht_lt_one (hxpos _), rfl⟩
          · simp [hlt_pos _ hj_lt]
          · simp [hlt_neg _ hk_lt]
        · exact hstrict' hxpos M hML
      · rw [List.prod_cons, ← vecMul_vecMul, hprod']
      · rw [List.prod_cons, ← mul_assoc, List.length_cons]
        exact hcard'.trans (by omega)

/-- For nonnegative vectors `x, y : Fin n → ℝ` with `PrefixMajorizedBy x y`, the greedy
$B$-transform sequence `greedyBTransforms x y` has length at most `n - 1`. -/
theorem greedyBTransforms_length_le {x y : Fin n → ℝ}
    (hx : IsNonnegVec x) (hy : IsNonnegVec y) (hxy : PrefixMajorizedBy x y) :
    (greedyBTransforms x y).length ≤ n - 1 := by
  let c := #{i : Fin n | x i ≠ y i}
  have hc_le : c ≤ n := by
    simpa [c] using card_le_univ (univ.filter fun i : Fin n ↦ x i ≠ y i)
  have haux := greedyBTransforms_aux (y₀ := y) hx c (C := 1) rfl hy hxy
    (fun _ h ↦ h) (fun _ h ↦ h)
    (fun r m hrm hne ↦ False.elim (hne (by simpa using one_apply_ne hrm)))
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · have := haux.1 hc0
    omega
  · have := haux.2.1 hcpos
    omega

/-- Every matrix in `greedyBTransforms x y` is a $B$-transform matrix. -/
theorem greedyBTransforms_forall_isBTransformMatrix {x y : Fin n → ℝ}
    (hx : IsNonnegVec x) (hy : IsNonnegVec y) (hxy : PrefixMajorizedBy x y) :
    ∀ B ∈ greedyBTransforms x y, IsBTransformMatrix B :=
  (greedyBTransforms_aux (y₀ := y) hx #{i : Fin n | x i ≠ y i} (C := 1) rfl hy hxy
    (fun _ h ↦ h) (fun _ h ↦ h)
    (fun r m hrm hne ↦ False.elim (hne (by simpa using one_apply_ne hrm)))).2.2.1

/-- For `x ≠ y` with `IsNonnegVec x`, `IsNonnegVec y`, and `PrefixMajorizedBy x y`, the greedy
$B$-transform sequence `greedyBTransforms x y` is nonempty. -/
theorem greedyBTransforms_ne_nil_of_ne {x y : Fin n → ℝ}
    (hx : IsNonnegVec x) (hy : IsNonnegVec y) (hxy : PrefixMajorizedBy x y) (hne : x ≠ y) :
    greedyBTransforms x y ≠ [] := by
  rw [greedyBTransforms_of_ne hx hy hxy hne]
  exact List.cons_ne_nil _ _

/-- Right-multiplying `y` by `greedyUpperMatrix x y` yields `x` whenever `IsNonnegVec x`,
`IsNonnegVec y`, and `PrefixMajorizedBy x y`. -/
theorem vecMul_greedyUpperMatrix {x y : Fin n → ℝ}
    (hx : IsNonnegVec x) (hy : IsNonnegVec y) (hxy : PrefixMajorizedBy x y) :
    y ᵥ* greedyUpperMatrix x y = x :=
  (greedyBTransforms_aux (y₀ := y) hx #{i : Fin n | x i ≠ y i} (C := 1) rfl hy hxy
    (fun _ h ↦ h) (fun _ h ↦ h)
    (fun r m hrm hne ↦ False.elim (hne (by simpa using one_apply_ne hrm)))).2.2.2.2.1

/-- `greedyUpperMatrix x y` is upper triangular and row-stochastic whenever `IsNonnegVec x`,
`IsNonnegVec y`, and `PrefixMajorizedBy x y`. -/
theorem greedyUpperMatrix_isUpperTriangularRowStochastic {x y : Fin n → ℝ}
    (hx : IsNonnegVec x) (hy : IsNonnegVec y) (hxy : PrefixMajorizedBy x y) :
    IsUpperTriangularRowStochastic (greedyUpperMatrix x y) :=
  isUpperTriangularRowStochastic_list_prod fun B hB ↦
    (greedyBTransforms_forall_isBTransformMatrix hx hy hxy B hB).isUpperTriangularRowStochastic

/-- `greedyUpperMatrix x y` has at most `2 * n - 1` nonzero entries whenever `IsNonnegVec x`,
`IsNonnegVec y`, and `PrefixMajorizedBy x y`. -/
theorem greedyUpperMatrix_card_ne_zero_le {x y : Fin n → ℝ}
    (hx : IsNonnegVec x) (hy : IsNonnegVec y) (hxy : PrefixMajorizedBy x y) :
    #{p : Fin n × Fin n | greedyUpperMatrix x y p.1 p.2 ≠ 0} ≤ 2 * n - 1 := by
  have hcard := (greedyBTransforms_aux (y₀ := y) hx #{i : Fin n | x i ≠ y i} (C := 1) rfl hy hxy
    (fun _ h ↦ h) (fun _ h ↦ h)
    (fun r m hrm hne ↦ False.elim (hne (by simpa using one_apply_ne hrm)))).2.2.2.2.2
  rw [one_mul, ← greedyUpperMatrix_def] at hcard
  have h1 := card_one_nonzero_le' (n := n)
  have hlen := greedyBTransforms_length_le hx hy hxy
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · have hempty : #{p : Fin 0 × Fin 0 | greedyUpperMatrix x y p.1 p.2 ≠ 0} = 0 := by simp
    omega
  · omega

/-- If `x` has strictly positive components, `y` has nonnegative components, and
`PrefixMajorizedBy x y`, then the sets `{i | x i < y i}` and `{i | y i < x i}` are disjoint and
every matrix in `greedyBTransforms x y` is a strict $B$-transform step between them. -/
theorem greedyBTransforms_forall_isStrictBStepOn_of_pos {x y : Fin n → ℝ}
    (hxpos : ∀ i, 0 < x i) (hy : IsNonnegVec y) (hxy : PrefixMajorizedBy x y) :
    let Spos := univ.filter fun i : Fin n ↦ x i < y i
    let Sneg := univ.filter fun i : Fin n ↦ y i < x i
    Disjoint Spos Sneg ∧ ∀ B ∈ greedyBTransforms x y, IsStrictBStepOn Spos Sneg B := by
  have hx : IsNonnegVec x := isNonnegVec_iff.mpr fun i ↦ (hxpos i).le
  refine ⟨Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_,
    (greedyBTransforms_aux (y₀ := y) hx #{i : Fin n | x i ≠ y i} (C := 1) rfl hy hxy
      (fun _ h ↦ h) (fun _ h ↦ h)
      (fun r m hrm hne ↦ False.elim (hne (by simpa using one_apply_ne hrm)))).2.2.2.1 hxpos⟩
  simp only [mem_filter, mem_univ, true_and] at hi1 hi2
  exact lt_asymm hi1 hi2

/-- **Characterization of majorization by finite sequences of $B$-transforms**
(for nonnegative vectors `x, y : Fin n → ℝ` with `PrefixMajorizedBy`):
`PrefixMajorizedBy x y ↔ DerivedByBTransforms y x`. -/
theorem theorem_u_transforms {x y : Fin n → ℝ} (hx : IsNonnegVec x) (hy : IsNonnegVec y) :
    PrefixMajorizedBy x y ↔ DerivedByBTransforms y x := by
  refine ⟨fun hxy ↦ ?_, fun h ↦ ?_⟩
  · exact ⟨greedyBTransforms x y,
      greedyBTransforms_forall_isBTransformMatrix hx hy hxy,
      (vecMul_greedyUpperMatrix hx hy hxy).symm⟩
  · obtain ⟨U, hU, hxU⟩ := h.exists_upperTriangularRowStochastic
    exact prefixMajorizedBy_of_vecMul_isUpperTriangularRowStochastic hy hU hxU

/-- **Characterization of majorization by finite sequences of $B$-transforms**
(for ordered nonnegative vectors `x, y : Fin n → ℝ` with `TauCeti.MajorizedBy`). -/
theorem theorem_u_transforms_majorizedBy {x y : Fin n → ℝ}
    (hx : IsOrderedNonnegVec x) (hy : IsOrderedNonnegVec y) :
    TauCeti.MajorizedBy x y ↔ DerivedByBTransforms y x := by
  rw [← prefixMajorizedBy_iff_majorizedBy_of_isOrderedNonnegVec hx hy,
    theorem_u_transforms hx.isNonnegVec hy.isNonnegVec]

/-- **Derivation by at most $n - 1$ $B$-transforms**
(for nonnegative vectors `x, y : Fin n → ℝ` with `PrefixMajorizedBy`):
if `PrefixMajorizedBy x y`, then `x` can be derived from `y` by at most `n - 1`
$B$-transforms. -/
theorem corollary_u_transforms {x y : Fin n → ℝ}
    (hx : IsNonnegVec x) (hy : IsNonnegVec y) (hxy : PrefixMajorizedBy x y) :
    DerivedByBTransformsBound y x (n - 1) :=
  ⟨greedyBTransforms x y,
    greedyBTransforms_length_le hx hy hxy,
    greedyBTransforms_forall_isBTransformMatrix hx hy hxy,
    (vecMul_greedyUpperMatrix hx hy hxy).symm⟩

/-- **Derivation by at most $n - 1$ $B$-transforms**
(for ordered nonnegative vectors `x, y : Fin n → ℝ` with `TauCeti.MajorizedBy`). -/
theorem corollary_u_transforms_majorizedBy {x y : Fin n → ℝ}
    (hx : IsOrderedNonnegVec x) (hy : IsOrderedNonnegVec y) (hxy : TauCeti.MajorizedBy x y) :
    DerivedByBTransformsBound y x (n - 1) :=
  corollary_u_transforms hx.isNonnegVec hy.isNonnegVec
    ((prefixMajorizedBy_iff_majorizedBy_of_isOrderedNonnegVec hx hy).mpr hxy)

/-- **Characterization of majorization by upper triangular row-stochastic matrices**
(for nonnegative vectors `x, y : Fin n → ℝ` with `PrefixMajorizedBy`):
`PrefixMajorizedBy x y` holds iff `x = y ᵥ* U` for some upper triangular row-stochastic matrix
`U`. -/
theorem theorem_upper_triangular {x y : Fin n → ℝ} (hx : IsNonnegVec x) (hy : IsNonnegVec y) :
    PrefixMajorizedBy x y ↔
      ∃ U : Matrix (Fin n) (Fin n) ℝ, IsUpperTriangularRowStochastic U ∧ x = y ᵥ* U := by
  refine ⟨fun hxy ↦ ((theorem_u_transforms hx hy).mp hxy).exists_upperTriangularRowStochastic,
    fun ⟨U, hU, hxU⟩ ↦ prefixMajorizedBy_of_vecMul_isUpperTriangularRowStochastic hy hU hxU⟩

/-- **Characterization of majorization by upper triangular row-stochastic matrices**
(for ordered nonnegative vectors `x, y : Fin n → ℝ` with `TauCeti.MajorizedBy`). -/
theorem theorem_upper_triangular_majorizedBy {x y : Fin n → ℝ}
    (hx : IsOrderedNonnegVec x) (hy : IsOrderedNonnegVec y) :
    TauCeti.MajorizedBy x y ↔
      ∃ U : Matrix (Fin n) (Fin n) ℝ, IsUpperTriangularRowStochastic U ∧ x = y ᵥ* U := by
  rw [← prefixMajorizedBy_iff_majorizedBy_of_isOrderedNonnegVec hx hy,
    theorem_upper_triangular hx.isNonnegVec hy.isNonnegVec]

/-- **Sparsity of the upper triangular row-stochastic matrix**:
if `x, y : Fin n → ℝ` have nonnegative components and `PrefixMajorizedBy x y`, there exists an
upper triangular row-stochastic matrix `U` with at most `2 * n - 1` nonzero entries such that
`x = y ᵥ* U`. -/
theorem corollary_upper_triangular_sparse {x y : Fin n → ℝ}
    (hx : IsNonnegVec x) (hy : IsNonnegVec y) (hxy : PrefixMajorizedBy x y) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ,
      IsUpperTriangularRowStochastic U ∧
      #{p : Fin n × Fin n | U p.1 p.2 ≠ 0} ≤ 2 * n - 1 ∧
      x = y ᵥ* U :=
  ⟨greedyUpperMatrix x y,
    greedyUpperMatrix_isUpperTriangularRowStochastic hx hy hxy,
    greedyUpperMatrix_card_ne_zero_le hx hy hxy,
    (vecMul_greedyUpperMatrix hx hy hxy).symm⟩

/-- **Sparsity of the upper triangular row-stochastic matrix**
(for ordered nonnegative vectors `x, y : Fin n → ℝ` with `TauCeti.MajorizedBy`). -/
theorem corollary_upper_triangular_sparse_majorizedBy {x y : Fin n → ℝ}
    (hx : IsOrderedNonnegVec x) (hy : IsOrderedNonnegVec y) (hxy : TauCeti.MajorizedBy x y) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ,
      IsUpperTriangularRowStochastic U ∧
      #{p : Fin n × Fin n | U p.1 p.2 ≠ 0} ≤ 2 * n - 1 ∧
      x = y ᵥ* U :=
  corollary_upper_triangular_sparse hx.isNonnegVec hy.isNonnegVec
    ((prefixMajorizedBy_iff_majorizedBy_of_isOrderedNonnegVec hx hy).mpr hxy)

/-- **Combined equivalence for upper triangular row-stochastic matrices and $B$-transforms**
(for nonnegative vectors `x, y : Fin n → ℝ` with `PrefixMajorizedBy`):
`(1) PrefixMajorizedBy x y`,
`(2) ∃ U, IsUpperTriangularRowStochastic U ∧ x = y ᵥ* U`, and
`(3) DerivedByBTransformsBound y x (n - 1)` are mutually equivalent. -/
theorem theorem_equivalence_B {x y : Fin n → ℝ} (hx : IsNonnegVec x) (hy : IsNonnegVec y) :
    (PrefixMajorizedBy x y ↔
      ∃ U : Matrix (Fin n) (Fin n) ℝ, IsUpperTriangularRowStochastic U ∧ x = y ᵥ* U) ∧
    ((∃ U : Matrix (Fin n) (Fin n) ℝ, IsUpperTriangularRowStochastic U ∧ x = y ᵥ* U) ↔
      DerivedByBTransformsBound y x (n - 1)) ∧
    (PrefixMajorizedBy x y ↔ DerivedByBTransformsBound y x (n - 1)) := by
  have h12 := theorem_upper_triangular hx hy
  have h13 : PrefixMajorizedBy x y ↔ DerivedByBTransformsBound y x (n - 1) :=
    ⟨corollary_u_transforms hx hy, fun h ↦ (theorem_u_transforms hx hy).mpr h.derivedByBTransforms⟩
  exact ⟨h12, h12.symm.trans h13, h13⟩

/-- **Combined equivalence for upper triangular row-stochastic matrices and $B$-transforms**
(for ordered nonnegative vectors `x, y : Fin n → ℝ` with `TauCeti.MajorizedBy`). -/
theorem theorem_equivalence_B_majorizedBy {x y : Fin n → ℝ}
    (hx : IsOrderedNonnegVec x) (hy : IsOrderedNonnegVec y) :
    (TauCeti.MajorizedBy x y ↔
      ∃ U : Matrix (Fin n) (Fin n) ℝ, IsUpperTriangularRowStochastic U ∧ x = y ᵥ* U) ∧
    ((∃ U : Matrix (Fin n) (Fin n) ℝ, IsUpperTriangularRowStochastic U ∧ x = y ᵥ* U) ↔
      DerivedByBTransformsBound y x (n - 1)) ∧
    (TauCeti.MajorizedBy x y ↔ DerivedByBTransformsBound y x (n - 1)) := by
  simpa only [← prefixMajorizedBy_iff_majorizedBy_of_isOrderedNonnegVec hx hy] using
    theorem_equivalence_B hx.isNonnegVec hy.isNonnegVec

end UpperTriangularMajorization

/-! ### 4. Section 4 worked four-dimensional example (`Example 4.7`) -/

section WorkedExampleUpper

/-- The first $B$-transform matrix `B₁ = bTransformMatrix 0 1 (1/6)` in the four-dimensional
upper triangular example. -/
noncomputable def exampleB1 : Matrix (Fin 4) (Fin 4) ℝ :=
  bTransformMatrix 0 1 (1 / 6)

/-- Definitional expansion of `exampleB1`. -/
theorem exampleB1_def : exampleB1 = bTransformMatrix 0 1 (1 / 6) := by
  rfl

/-- Explicit matrix entries of `exampleB1`. -/
theorem exampleB1_eq :
    exampleB1 =
      !![5 / 6, 1 / 6, 0, 0;
        0, 1, 0, 0;
        0, 0, 1, 0;
        0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleB1, bTransformMatrix, bAuxMatrix, Matrix.single]

/-- The second $B$-transform matrix `B₂ = bTransformMatrix 0 2 (2/5)` in the four-dimensional
upper triangular example. -/
noncomputable def exampleB2 : Matrix (Fin 4) (Fin 4) ℝ :=
  bTransformMatrix 0 2 (2 / 5)

/-- Definitional expansion of `exampleB2`. -/
theorem exampleB2_def : exampleB2 = bTransformMatrix 0 2 (2 / 5) := by
  rfl

/-- Explicit matrix entries of `exampleB2`. -/
theorem exampleB2_eq :
    exampleB2 =
      !![3 / 5, 0, 2 / 5, 0;
        0, 1, 0, 0;
        0, 0, 1, 0;
        0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleB2, bTransformMatrix, bAuxMatrix, Matrix.single]

/-- The upper triangular row-stochastic matrix `U = B₁ * B₂` mapping `[0.6, 0.2, 0.1, 0.1]` to
`[0.3, 0.3, 0.3, 0.1]`. -/
noncomputable def exampleU : Matrix (Fin 4) (Fin 4) ℝ :=
  exampleB1 * exampleB2

/-- Definitional expansion of `exampleU`. -/
theorem exampleU_def : exampleU = exampleB1 * exampleB2 := by
  rfl

/-- Applying the first $B$-transform `exampleB1` to `[0.6, 0.2, 0.1, 0.1]` yields
`[0.5, 0.3, 0.1, 0.1]`. -/
theorem vecMul_exampleB1 :
    ![(3 / 5 : ℝ), 1 / 5, 1 / 10, 1 / 10] ᵥ* exampleB1 = ![1 / 2, 3 / 10, 1 / 10, 1 / 10] := by
  ext i
  fin_cases i <;>
    norm_num [exampleB1, bTransformMatrix, bAuxMatrix, vecMul, dotProduct,
      Fin.sum_univ_four, Matrix.single]

/-- Applying the second $B$-transform `exampleB2` to `[0.5, 0.3, 0.1, 0.1]` yields
`[0.3, 0.3, 0.3, 0.1]`. -/
theorem vecMul_exampleB1_vecMul_exampleB2 :
    (![(3 / 5 : ℝ), 1 / 5, 1 / 10, 1 / 10] ᵥ* exampleB1) ᵥ* exampleB2 =
      ![3 / 10, 3 / 10, 3 / 10, 1 / 10] := by
  rw [vecMul_exampleB1]
  ext i
  fin_cases i <;>
    norm_num [exampleB2, bTransformMatrix, bAuxMatrix, vecMul, dotProduct,
      Fin.sum_univ_four, Matrix.single]

/-- Multiplying `[0.6, 0.2, 0.1, 0.1]` on the right by `exampleU = exampleB1 * exampleB2` yields
`[0.3, 0.3, 0.3, 0.1]`. -/
theorem vecMul_exampleU :
    ![(3 / 5 : ℝ), 1 / 5, 1 / 10, 1 / 10] ᵥ* exampleU = ![3 / 10, 3 / 10, 3 / 10, 1 / 10] := by
  rw [exampleU, ← vecMul_vecMul, vecMul_exampleB1_vecMul_exampleB2]

/-- Multiplying `exampleY` on the right by `greedyUpperMatrix exampleX exampleY` yields
`exampleX`. -/
theorem exampleY_vecMul_greedyUpperMatrix :
    exampleY ᵥ* greedyUpperMatrix exampleX exampleY = exampleX :=
  vecMul_greedyUpperMatrix
    exampleX_isOrderedNonnegVec.isNonnegVec
    exampleY_isOrderedNonnegVec.isNonnegVec
    exampleX_prefixMajorizedBy_exampleY

/-- Explicit matrix entries of `exampleU = exampleB1 * exampleB2`. -/
theorem exampleU_eq :
    exampleU =
      !![1 / 2, 1 / 6, 1 / 3, 0;
        0, 1, 0, 0;
        0, 0, 1, 0;
        0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleU, exampleB1, exampleB2, bTransformMatrix, bAuxMatrix,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.single]

/-- `exampleU` is upper triangular and row-stochastic. -/
theorem exampleU_isUpperTriangularRowStochastic :
    IsUpperTriangularRowStochastic exampleU :=
  lemma_matrix_mul_2
    (bTransformMatrix_isUpperTriangularRowStochastic (by decide) (by norm_num) (by norm_num))
    (bTransformMatrix_isUpperTriangularRowStochastic (by decide) (by norm_num) (by norm_num))

/-- The `(0, 1)` entry of `exampleLInv` is `0`, since `exampleL` is lower triangular
row-stochastic and `exampleL * exampleLInv = 1`. -/
theorem exampleLInv_zero_one : exampleLInv 0 1 = 0 := by
  have hL := isLowerTriangularRowStochastic_iff.mp exampleL_isLowerTriangularRowStochastic
  have htri : exampleL.IsLowerTriangular := hL.1
  have hrow : ∑ j : Fin 4, exampleL 0 j = 1 :=
    (mem_rowStochastic_iff_sum.mp hL.2).2 0
  have h01 : exampleL 0 1 = 0 := htri (by decide : (0 : Fin 4) < 1)
  have h02 : exampleL 0 2 = 0 := htri (by decide : (0 : Fin 4) < 2)
  have h03 : exampleL 0 3 = 0 := htri (by decide : (0 : Fin 4) < 3)
  rw [Fin.sum_univ_four, h01, h02, h03] at hrow
  have h00 : exampleL 0 0 = 1 := by linarith
  have hmul : (exampleL * exampleLInv) 0 1 = (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 1 := by
    rw [exampleL_mul_exampleLInv]
  rw [Matrix.mul_apply, Fin.sum_univ_four, h00, h01, h02, h03] at hmul
  have hone : (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 1 = 0 := one_apply_ne (by decide)
  rw [hone] at hmul
  linarith

/-- The upper triangular matrix `exampleU` is not equal to the inverse `exampleLInv` of the lower
triangular matrix `exampleL`. -/
theorem exampleU_ne_exampleLInv : exampleU ≠ exampleLInv := by
  intro h
  have h01 : exampleU 0 1 = exampleLInv 0 1 := congr_fun (congr_fun h 0) 1
  rw [exampleU_eq, exampleLInv_zero_one] at h01
  norm_num at h01

end WorkedExampleUpper

end Papers.arxiv_2405_07787
