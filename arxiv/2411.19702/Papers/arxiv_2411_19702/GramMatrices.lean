module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre O. Falcao, "Fast Mutual Information
   Computation for Large Binary Datasets", arXiv:2411.19702 (v1),
   https://arxiv.org/abs/2411.19702v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Binary Data Matrices and Co-Occurrence Gram Matrix Identities (`arXiv:2411.19702v1`)

Formalizes Sections 2 (Steps 1–2) and 3 of Andre O. Falcao,
*"Fast Mutual Information Computation for Large Binary Datasets"*, `arXiv:2411.19702v1` (2024).

## Main declarations

- `IsBinaryMatrix`: predicate asserting every entry of a matrix is `0` or `1`.
- `complementMatrix`: the entrywise complement `1 - D` of a matrix `D`.
- `gram11`, `gram00`, `gram01`, `gram10`: the four co-occurrence Gram matrices
  `Dᵀ * D`, `(1 - D)ᵀ * (1 - D)`, `(1 - D)ᵀ * D`, and `Dᵀ * (1 - D)`.
- `gram11_apply_eq_card_filter`, `gram00_apply_eq_card_filter`, `gram01_apply_eq_card_filter`,
  `gram10_apply_eq_card_filter`: exact co-occurrence count characterizations for binary matrices.
- `gram11_add_gram10_add_gram01_add_gram00`: conservation of total sample count across all four
  joint binary states.
- `sampleCountMatrix`, `colSumVec`, `colSumMatrix`: low-dimensional summary objects for single-Gram
  optimization.
- `gram00_eq_optimized`, `gram01_eq_optimized`, `gram10_eq_optimized`: exact algebraic reductions
  computing `G₀₀`, `G₀₁`, and `G₁₀` from `G₁₁ = Dᵀ * D`, column sums, and sample counts without
  forming `1 - D` or performing additional matrix multiplications.
- `optimizedGramMultOps_add_savings`: arithmetic multiplication-count comparison from Section 3.2.

## Source correspondence

- Section 2, Step 1 ("1. Data Setup and Complementary Matrix"): `IsBinaryMatrix`,
  `complementMatrix`.
- Section 2, Step 2 ("2. Joint Probability Matrices", Gram definitions): `gram11`, `gram00`,
  `gram01`, `gram10` and their co-occurrence count theorems.
- Section 3.1 ("Simplified computation of \neg D Gram matrices", Equations (4)–(6)):
  `sampleCountMatrix`, `colSumVec`, `colSumMatrix`, `gram00_eq_optimized`,
  `gram01_eq_optimized`, `gram10_eq_optimized`.
- Section 3.2 ("Algorithm complexity"): `standardGramMultOps`, `optimizedGramMultOps`,
  `optimizedGramMultOps_add_savings`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_19702

open scoped Matrix

section BinaryComplement

variable {ι κ R : Type*}

/-- A matrix `D` is binary if every entry equals `0` or `1`. -/
def IsBinaryMatrix [Zero R] [One R] (D : Matrix ι κ R) : Prop :=
  ∀ i j, D i j = 0 ∨ D i j = 1

lemma isBinaryMatrix_iff [Zero R] [One R] (D : Matrix ι κ R) :
    IsBinaryMatrix D ↔ ∀ i j, D i j = 0 ∨ D i j = 1 := by
  rw [IsBinaryMatrix]

/-- Every entry of a binary matrix is idempotent (`D i j * D i j = D i j`). -/
theorem IsBinaryMatrix.mul_self_entry [MulZeroOneClass R] {D : Matrix ι κ R}
    (hD : IsBinaryMatrix D) (i : ι) (j : κ) : D i j * D i j = D i j := by
  rcases hD i j with hj | hj <;> simp [hj]

/-- Every entry of a binary matrix satisfies `D i j * (1 - D i j) = 0`. -/
theorem IsBinaryMatrix.entry_mul_one_sub [NonAssocRing R] {D : Matrix ι κ R}
    (hD : IsBinaryMatrix D) (i : ι) (j : κ) : D i j * (1 - D i j) = 0 := by
  rcases hD i j with hj | hj <;> simp [hj]

/-- Every entry of a binary matrix satisfies `(1 - D i j) * D i j = 0`. -/
theorem IsBinaryMatrix.one_sub_mul_entry [NonAssocRing R] {D : Matrix ι κ R}
    (hD : IsBinaryMatrix D) (i : ι) (j : κ) : (1 - D i j) * D i j = 0 := by
  rcases hD i j with hj | hj <;> simp [hj]

/-- Complementary matrix `¬D = 1 - D` obtained by subtracting `D` from the all-ones matrix. -/
def complementMatrix [One R] [Sub R] (D : Matrix ι κ R) : Matrix ι κ R :=
  Matrix.of (fun _ _ ↦ (1 : R)) - D

lemma complementMatrix_def [One R] [Sub R] (D : Matrix ι κ R) :
    complementMatrix D = Matrix.of (fun _ _ ↦ (1 : R)) - D := by
  rw [complementMatrix]

@[simp]
lemma complementMatrix_apply [One R] [Sub R] (D : Matrix ι κ R) (i : ι) (j : κ) :
    complementMatrix D i j = 1 - D i j := by
  rw [complementMatrix, Matrix.sub_apply, Matrix.of_apply]

/-- Taking the complementary matrix twice recovers the original matrix `D`. -/
theorem complementMatrix_complementMatrix [AddCommGroupWithOne R] (D : Matrix ι κ R) :
    complementMatrix (complementMatrix D) = D := by
  ext i j
  simp only [complementMatrix_apply]
  abel

/-- The complementary matrix of a binary matrix is binary. -/
theorem IsBinaryMatrix.complementMatrix [AddGroupWithOne R] {D : Matrix ι κ R}
    (hD : IsBinaryMatrix D) : IsBinaryMatrix (complementMatrix D) := by
  intro i j
  rcases hD i j with hj | hj
  · right; simp [hj]
  · left; simp [hj]

end BinaryComplement

section GramDefinitions

variable {ι κ R : Type*} [Fintype ι]

/-- Gram matrix `G₁₁ = Dᵀ * D` counting joint occurrences of `(1, 1)` across variable pairs. -/
def gram11 [Mul R] [AddCommMonoid R] (D : Matrix ι κ R) : Matrix κ κ R :=
  Dᵀ * D

/-- Gram matrix `G₀₀ = (¬D)ᵀ * (¬D)` counting joint occurrences of `(0, 0)` across pairs. -/
def gram00 [One R] [Sub R] [Mul R] [AddCommMonoid R] (D : Matrix ι κ R) : Matrix κ κ R :=
  (complementMatrix D)ᵀ * complementMatrix D

/-- Gram matrix `G₀₁ = (¬D)ᵀ * D` counting joint occurrences of `(0, 1)` across pairs. -/
def gram01 [One R] [Sub R] [Mul R] [AddCommMonoid R] (D : Matrix ι κ R) : Matrix κ κ R :=
  (complementMatrix D)ᵀ * D

/-- Gram matrix `G₁₀ = Dᵀ * (¬D)` counting joint occurrences of `(1, 0)` across pairs. -/
def gram10 [One R] [Sub R] [Mul R] [AddCommMonoid R] (D : Matrix ι κ R) : Matrix κ κ R :=
  Dᵀ * complementMatrix D

@[simp]
lemma gram11_apply [Mul R] [AddCommMonoid R] (D : Matrix ι κ R) (j k : κ) :
    gram11 D j k = ∑ i : ι, D i j * D i k := by
  rw [gram11, Matrix.mul_apply]
  rfl

@[simp]
lemma gram00_apply [One R] [Sub R] [Mul R] [AddCommMonoid R] (D : Matrix ι κ R) (j k : κ) :
    gram00 D j k = ∑ i : ι, (1 - D i j) * (1 - D i k) := by
  rw [gram00, Matrix.mul_apply]
  simp

@[simp]
lemma gram01_apply [One R] [Sub R] [Mul R] [AddCommMonoid R] (D : Matrix ι κ R) (j k : κ) :
    gram01 D j k = ∑ i : ι, (1 - D i j) * D i k := by
  rw [gram01, Matrix.mul_apply]
  simp

@[simp]
lemma gram10_apply [One R] [Sub R] [Mul R] [AddCommMonoid R] (D : Matrix ι κ R) (j k : κ) :
    gram10 D j k = ∑ i : ι, D i j * (1 - D i k) := by
  rw [gram10, Matrix.mul_apply]
  simp

/-- Symmetry of `G₁₁` over a commutative semiring. -/
theorem gram11_transpose [CommSemiring R] (D : Matrix ι κ R) :
    (gram11 D)ᵀ = gram11 D := by
  ext j k
  simp [mul_comm]

/-- Symmetry of `G₀₀` over a commutative ring. -/
theorem gram00_transpose [CommRing R] (D : Matrix ι κ R) :
    (gram00 D)ᵀ = gram00 D := by
  ext j k
  simp [mul_comm]

/-- Transpose relation `G₁₀ = G₀₁ᵀ` over a commutative ring. -/
theorem gram10_eq_gram01_transpose [CommRing R] (D : Matrix ι κ R) :
    gram10 D = (gram01 D)ᵀ := by
  ext j k
  simp [mul_comm]

/-- Transpose relation `G₀₁ = G₁₀ᵀ` over a commutative ring. -/
theorem gram01_eq_gram10_transpose [CommRing R] (D : Matrix ι κ R) :
    gram01 D = (gram10 D)ᵀ := by
  ext j k
  simp [mul_comm]

end GramDefinitions

section CooccurrenceCounts

variable {ι κ R : Type*} [Fintype ι] [DecidableEq R]

/-- For a binary matrix `D`, `(G₁₁)_{j,k}` equals the number of rows `i` with
`D i j = 1` and `D i k = 1`. -/
theorem gram11_apply_eq_card_filter [NonAssocSemiring R] [Nontrivial R] {D : Matrix ι κ R}
    (hD : IsBinaryMatrix D) (j k : κ) :
    gram11 D j k =
      (((Finset.univ.filter fun i : ι ↦ D i j = 1 ∧ D i k = 1).card : ℕ) : R) := by
  rw [gram11_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hD i j with hj | hj <;> rcases hD i k with hk | hk <;> simp [hj, hk]

/-- For a binary matrix `D`, `(G₀₀)_{j,k}` equals the number of rows `i` with
`D i j = 0` and `D i k = 0`. -/
theorem gram00_apply_eq_card_filter [NonAssocRing R] [Nontrivial R] {D : Matrix ι κ R}
    (hD : IsBinaryMatrix D) (j k : κ) :
    gram00 D j k =
      (((Finset.univ.filter fun i : ι ↦ D i j = 0 ∧ D i k = 0).card : ℕ) : R) := by
  rw [gram00_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hD i j with hj | hj <;> rcases hD i k with hk | hk <;> simp [hj, hk]

/-- For a binary matrix `D`, `(G₀₁)_{j,k}` equals the number of rows `i` with
`D i j = 0` and `D i k = 1`. -/
theorem gram01_apply_eq_card_filter [NonAssocRing R] [Nontrivial R] {D : Matrix ι κ R}
    (hD : IsBinaryMatrix D) (j k : κ) :
    gram01 D j k =
      (((Finset.univ.filter fun i : ι ↦ D i j = 0 ∧ D i k = 1).card : ℕ) : R) := by
  rw [gram01_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hD i j with hj | hj <;> rcases hD i k with hk | hk <;> simp [hj, hk]

/-- For a binary matrix `D`, `(G₁₀)_{j,k}` equals the number of rows `i` with
`D i j = 1` and `D i k = 0`. -/
theorem gram10_apply_eq_card_filter [NonAssocRing R] [Nontrivial R] {D : Matrix ι κ R}
    (hD : IsBinaryMatrix D) (j k : κ) :
    gram10 D j k =
      (((Finset.univ.filter fun i : ι ↦ D i j = 1 ∧ D i k = 0).card : ℕ) : R) := by
  rw [gram10_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hD i j with hj | hj <;> rcases hD i k with hk | hk <;> simp [hj, hk]

end CooccurrenceCounts

section OptimizedGram

/-- The `m × m` constant matrix `N` whose entries all equal the sample count `n = |ι|`. -/
def sampleCountMatrix (ι κ : Type*) [Fintype ι] (R : Type*) [NatCast R] : Matrix κ κ R :=
  Matrix.of (fun _ _ ↦ (Fintype.card ι : R))

@[simp]
lemma sampleCountMatrix_apply (ι κ : Type*) [Fintype ι] (R : Type*) [NatCast R] (j k : κ) :
    sampleCountMatrix ι κ R j k = (Fintype.card ι : R) := by
  rw [sampleCountMatrix, Matrix.of_apply]

variable {ι κ R : Type*} [Fintype ι]

/-- Column-sum vector `v = Dᵀ · 1ₙ` whose `k`-th coordinate is `∑ i, D i k`. -/
def colSumVec [AddCommMonoid R] (D : Matrix ι κ R) : κ → R :=
  fun k ↦ ∑ i : ι, D i k

@[simp]
lemma colSumVec_apply [AddCommMonoid R] (D : Matrix ι κ R) (k : κ) :
    colSumVec D k = ∑ i : ι, D i k := by
  rw [colSumVec]

/-- Replicated column-sum matrix `C = 1ₘ ⊗ vᵀ` whose `(j, k)`-entry is `colSumVec D k`. -/
def colSumMatrix [One R] [Mul R] [AddCommMonoid R] (D : Matrix ι κ R) : Matrix κ κ R :=
  Matrix.vecMulVec (fun _ ↦ (1 : R)) (colSumVec D)

@[simp]
lemma colSumMatrix_apply [MulOneClass R] [AddCommMonoid R] (D : Matrix ι κ R) (j k : κ) :
    colSumMatrix D j k = colSumVec D k := by
  rw [colSumMatrix, Matrix.vecMulVec_apply, one_mul]

/-- Conservation of sample count: for every pair `(j, k)`, the four joint occurrence counts sum
to the total number of samples `n`. -/
theorem gram11_add_gram10_add_gram01_add_gram00 [NonAssocRing R] (D : Matrix ι κ R) :
    gram11 D + gram10 D + gram01 D + gram00 D = sampleCountMatrix ι κ R := by
  ext j k
  simp only [Matrix.add_apply, gram11_apply, gram10_apply, gram01_apply, gram00_apply,
    sampleCountMatrix_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ i : ι,
      D i j * D i k + D i j * (1 - D i k) + (1 - D i j) * D i k +
        (1 - D i j) * (1 - D i k) = 1 := by
    intro i
    rw [mul_sub, mul_one, sub_mul, one_mul, sub_mul, one_mul, mul_sub, mul_one]
    abel
  simp [hterm]

/-- Optimized Gram identity (Equation (5)): `G₀₀ = N - C - Cᵀ + G₁₁`, computing `G₀₀` from `G₁₁`,
column sums, and sample counts without constructing `1 - D`. -/
theorem gram00_eq_optimized [NonAssocRing R] (D : Matrix ι κ R) :
    gram00 D = sampleCountMatrix ι κ R - colSumMatrix D - (colSumMatrix D)ᵀ + gram11 D := by
  ext j k
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply, gram00_apply,
    sampleCountMatrix_apply, colSumMatrix_apply, colSumVec_apply, gram11_apply]
  have hsum :
      (∑ i : ι, (1 - D i j) * (1 - D i k)) =
        ∑ i : ι, (1 - D i k - D i j + D i j * D i k) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_mul, one_mul, mul_sub, mul_one]
    abel
  rw [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Optimized Gram identity (Equation (6a)): `G₀₁ = C - G₁₁`. -/
theorem gram01_eq_optimized [NonAssocRing R] (D : Matrix ι κ R) :
    gram01 D = colSumMatrix D - gram11 D := by
  ext j k
  simp only [Matrix.sub_apply, gram01_apply, colSumMatrix_apply, colSumVec_apply, gram11_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sub_mul, one_mul]

/-- Optimized Gram identity (Equation (6b)): `G₁₀ = Cᵀ - G₁₁`. -/
theorem gram10_eq_optimized [NonAssocRing R] (D : Matrix ι κ R) :
    gram10 D = (colSumMatrix D)ᵀ - gram11 D := by
  ext j k
  simp only [Matrix.sub_apply, Matrix.transpose_apply, gram10_apply, colSumMatrix_apply,
    colSumVec_apply, gram11_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_sub, mul_one]

end OptimizedGram

section Complexity

/-- Number of scalar multiplications used by the naive four-Gram-matrix algorithm on an
`n × m` dataset (`4 m² n`). -/
def standardGramMultOps (n m : ℕ) : ℕ :=
  4 * (m ^ 2 * n)

/-- Number of scalar multiplications used by the single-Gram-matrix optimization on an
`n × m` dataset (`m² n`, from `G₁₁ = Dᵀ * D` alone). -/
def optimizedGramMultOps (n m : ℕ) : ℕ :=
  m ^ 2 * n

/-- The optimized Gram formulation reduces matrix-multiplication scalar products by `3 m² n`. -/
theorem optimizedGramMultOps_add_savings (n m : ℕ) :
    optimizedGramMultOps n m + 3 * (m ^ 2 * n) = standardGramMultOps n m := by
  rw [optimizedGramMultOps, standardGramMultOps]
  ring

end Complexity

end Papers.arxiv_2411_19702
