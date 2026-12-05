module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Lu, "Low-Rank Approximation,
   Adaptation, and Other Tales", arXiv:2408.05883 (v1), https://arxiv.org/abs/2408.05883.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockKhatriRao
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalRank
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Special Matrix Products, Algebraic Identities, and Rank Bounds

This module formalizes Section 3 of Jun Lu, *"Low-Rank Approximation,
Adaptation, and Other Tales"* (`arXiv:2408.05883v1`), covering the Kronecker product of vectors
(`Matrix.kroneckerVec`) and matrices, the Khatri–Rao (`Matrix.khatriRao`) and partition-wise
Khatri–Rao (`Matrix.blockKhatriRao`) products, their algebraic and structural preservation
identities, and rank and Kruskal-rank bounds for Hadamard, Kronecker, and Khatri–Rao products
under standard Lean axioms.

## Main declarations

* `vecKronecker`, `vecKronecker_def`, `vecKronecker_apply`, `vecKronecker_dotProduct_vecKronecker`,
  `vecKronecker_self_dotProduct`, `norm_toLp_vecKronecker`, `norm_toLp_vecKronecker_eq_one`,
  `vecKronecker_ne_zero`: vector Kronecker product (via `Matrix.kroneckerVec`), inner-product
  multiplicativity, and `L²`-norm multiplicativity.
* `submatrix_block_kronecker`, `col_kronecker`, `submatrix_diag_kronecker`: block-matrix,
  column-wise, and principal diagonal-submatrix (Hadamard) characterizations of the matrix
  Kronecker product.
* `kronecker_mem_orthogonalGroup`, `transpose_mul_self_kronecker_eq_one`,
  `isUpperTriangular_reindex_toLex_kronecker`, `isLowerTriangular_reindex_toLex_kronecker`,
  `isUpperTriangular_kronecker`, `isLowerTriangular_kronecker`,
  `isUpperTriangular_kroneckerReindex`, `isLowerTriangular_kroneckerReindex`,
  `isUpperTriangular_reindex_finProdFinEquiv_kronecker`,
  `isLowerTriangular_reindex_finProdFinEquiv_kronecker`, `isDiag_kronecker`,
  `posSemidef_kronecker`, `posDef_kronecker`, `isUnit_kronecker`, `kronecker_assoc_reindex`,
  `add_kronecker_eq`, `kronecker_add_eq`, `transpose_kronecker_eq`, `inv_kronecker`: preservation
  of orthogonality, semi-orthogonality, upper and lower triangularity (under lexicographic,
  product, and `finProdFinEquiv` orders), diagonality, positive semidefiniteness, positive
  definiteness, and invertibility under the Kronecker product, plus associativity, distributivity,
  transpose, and inverse identities.
* `transpose_kronecker_mul_kronecker`, `kronecker_mul_kronecker`, `kronecker_mulVec_vecKronecker`,
  `kronecker_mulVec_vecKronecker_of_eigenvector`, `hasEigenvector_kronecker`,
  `hasEigenvalue_kronecker`: mixed-product and eigenpair identities for Kronecker products.
* `partitionKhatriRao`, `card_cols_partitionKhatriRao`, `khatriRao_col`,
  `submatrix_kronecker_col_diag`, `khatriRao_submatrix_unique_eq_kronecker`, `khatriRao_assoc`,
  `transpose_khatriRao_mul_self`, `transpose_khatriRao_mul_self_eq_one`,
  `transpose_khatriRao_mul_khatriRao`, `kronecker_mul_khatriRao`,
  `isMoorePenroseInverse_kronecker`, `pinv_kronecker`: partition-wise Khatri–Rao product (via
  `Matrix.blockKhatriRao`) and identities on canonical `Matrix.khatriRao` and `Matrix.pinv`.
* `vecMulVec_hadamard_vecMulVec`, `mul_transpose_eq_sum_vecMulVec`,
  `hadamard_mul_transpose_eq_sum_vecMulVec`, `rank_hadamard_le`, `rank_hadamard_le_of_rank_eq`,
  `rank_kronecker_eq`, `trace_kronecker_eq`, `isSymm_and_trace_kronecker_of_isSymm`: rank
  submultiplicativity of the Hadamard product and rank/trace multiplicativity of the Kronecker
  product.
* `matrixKruskalRank`, `matrixKruskalRank_extend_le_of_lt`,
  `matrixKruskalRank_extend_le_of_rank_lt`,
  `exists_full_col_rank_extend_kruskalRank_increase_and_decrease`, `rank_mul_of_isUnit_left`,
  `matrixKruskalRank_mul_of_isUnit_left`, `rank_and_matrixKruskalRank_mul_of_isUnit_left`: matrix
  Kruskal rank (`k`-rank) API, column-extension behavior, and invariance under left multiplication
  by a nonsingular matrix.
* `rank_le_rank_khatriRao_of_row_ne_zero`, `exists_vecMul_ne_zero_of_col_ne_zero`,
  `exists_isUnit_mul_row_ne_zero_of_col_ne_zero`, `rank_le_rank_khatriRao_left`,
  `rank_le_rank_khatriRao_right`, `max_rank_le_rank_khatriRao`,
  `exists_rank_khatriRao_lt_max_rank`, `khatriRao_mulVec_eq_zero_iff`,
  `min_add_sub_one_le_matrixKruskalRank_khatriRao`,
  `min_add_sub_one_le_matrixKruskalRank_khatriRao_of_one_le`,
  `exists_matrixKruskalRank_khatriRao_lt_min`: rank and Kruskal-rank lower bounds for Khatri–Rao
  products under the no-zero-column condition, together with counterexamples showing the necessity
  of nonvanishing columns.

## Source correspondence

Corresponds to Section 3 (`\label{sec:special}`, lines 625–1002) of
`low_adaptation_approx.tex`:
* Subsection 3.1 (lines 635–747):
  * Vector Kronecker product and Equation `\label{equation:kronecker-vector-find2}` (lines 636–647,
    677–697): `vecKronecker`, `vecKronecker_dotProduct_vecKronecker`,
    `vecKronecker_self_dotProduct`, `norm_toLp_vecKronecker`, `norm_toLp_vecKronecker_eq_one`.
  * Definition 1 (`\label{definition:kronecker-product}`, lines 648–670):
    `submatrix_block_kronecker`, `col_kronecker`, `submatrix_diag_kronecker`.
  * Lemma 3 (`\label{lemma:krokecker_keep_special}`, lines 673–675):
    `kronecker_mem_orthogonalGroup`, `transpose_mul_self_kronecker_eq_one`,
    `isUpperTriangular_reindex_toLex_kronecker`, `isLowerTriangular_reindex_toLex_kronecker`,
    `isUpperTriangular_kronecker`, `isLowerTriangular_kronecker`,
    `isUpperTriangular_kroneckerReindex`, `isLowerTriangular_kroneckerReindex`,
    `isUpperTriangular_reindex_finProdFinEquiv_kronecker`,
    `isLowerTriangular_reindex_finProdFinEquiv_kronecker`, `isDiag_kronecker`,
    `posSemidef_kronecker`, `posDef_kronecker`, `isUnit_kronecker`.
  * Equations `\label{equation:kron_pro1_trans}`,
    `\label{equation:kronecker_eq3}` (lines 699–713), Lemma 4 (lines 717–720), Remark 3
    (`\label{equation:kro_trans_pro}`, lines 724–745): `transpose_kronecker_mul_kronecker`,
    `kronecker_mul_kronecker`, `kronecker_mulVec_vecKronecker`,
    `kronecker_mulVec_vecKronecker_of_eigenvector`, `hasEigenvector_kronecker`,
    `hasEigenvalue_kronecker`, `vecKronecker_ne_zero`, `kronecker_assoc_reindex`,
    `add_kronecker_eq`, `kronecker_add_eq`, `transpose_kronecker_eq`, `inv_kronecker`.
* Subsections 3.2 & 3.3 (lines 751–887):
  * Definition 2 (`\label{definition:khatri-rao-product}`, lines 753–763, via canonical
    `Matrix.khatriRao`) and Definition 3 (`\label{definition:partition_khatri_prod}`, lines
    766–779, via canonical `Matrix.blockKhatriRao`): `khatriRao_col`,
    `submatrix_kronecker_col_diag`, `partitionKhatriRao`, `partitionKhatriRao_def`,
    `partitionKhatriRao_apply`, `partitionKhatriRao_submatrix_block`,
    `card_cols_partitionKhatriRao`.
  * Equations `\label{equation:two-khatri-rao-pro-equi}`, `\label{equ:atimesb_codotb}` (lines
    781–869):
    `khatriRao_submatrix_unique_eq_kronecker`, `khatriRao_assoc`, `transpose_khatriRao_mul_self`,
    `transpose_khatriRao_mul_self_eq_one`, `transpose_khatriRao_mul_khatriRao`,
    `kronecker_mul_khatriRao`, `isMoorePenroseInverse_kronecker`, `pinv_kronecker`.
* Rank & Kruskal-Rank Theorems (lines 889–1001):
  * Theorem 1 (`\label{theorem:rank_hada_prod}`, lines 890–909, Figure 1 `\label{fig:hada_rank}`)
    and Theorem 2 (`\label{theorem:rank_kronec_prod}`, lines 918–947):
    `vecMulVec_hadamard_vecMulVec`, `mul_transpose_eq_sum_vecMulVec`,
    `hadamard_mul_transpose_eq_sum_vecMulVec`, `rank_hadamard_le`, `rank_hadamard_le_of_rank_eq`,
    `rank_kronecker_eq`, `trace_kronecker_eq`, `isSymm_and_trace_kronecker_of_isSymm`.
  * Theorem 3 (`\label{theorem:rank_khatri_prod}`, lines 949–961):
    `submatrix_khatriRao_row_eq_mul_diagonal`, `rank_le_rank_khatriRao_of_row_ne_zero`,
    `exists_vecMul_ne_zero_of_col_ne_zero`, `exists_isUnit_mul_row_ne_zero_of_col_ne_zero`,
    `rank_le_rank_khatriRao_left`, `rank_le_rank_khatriRao_right`,
    `max_rank_le_rank_khatriRao`, `exists_rank_khatriRao_lt_max_rank`.
  * Definition 4 (`k`-Rank / Kruskal Rank, lines 965–975), Lemma 5 (`\label{lemma:left_mul_krank}`,
    lines 977–980), and Theorem 4 (`\label{theorem:kkrank_khatri_prod}`, lines 983–1001):
    `matrixKruskalRank`, `matrixKruskalRank_extend_le_of_lt`,
    `matrixKruskalRank_extend_le_of_rank_lt`,
    `exists_full_col_rank_extend_kruskalRank_increase_and_decrease`, `rank_mul_of_isUnit_left`,
    `matrixKruskalRank_mul_of_isUnit_left`, `khatriRao_mulVec_apply`,
    `khatriRao_mulVec_eq_zero_iff`, `min_add_sub_one_le_matrixKruskalRank_khatriRao`,
    `min_add_sub_one_le_matrixKruskalRank_khatriRao_of_one_le`,
    `exists_matrixKruskalRank_khatriRao_lt_min`.

## Formalization notes

* In `arXiv:2408.05883v1`, Theorem 3 (`\label{theorem:rank_khatri_prod}`, page 17, line 950) states
  $\mathrm{rank}(A \odot B) \ge \max\{\mathrm{rank}(A), \mathrm{rank}(B)\}$ for arbitrary
  $A \in \mathbb{R}^{I \times K}$ and $B \in \mathbb{R}^{J \times K}$, and the first sentence of its
  proof (line 956) claims that for any matrix $C$ there exists a nonsingular matrix $S$ such that
  $SC$ has a row with all nonzero entries. If $B$ has a zero column (for instance,
  $A = I_2$ of rank $2$ and $B = \mathrm{diag}(1, 0)$ of rank $1$), then the corresponding column of
  $SB$ and of $A \odot B$ is identically zero for every $S$, yielding
  $\mathrm{rank}(A \odot B) = 1 < 2 = \max\{\mathrm{rank}(A), \mathrm{rank}(B)\}$
  (`exists_rank_khatriRao_lt_max_rank`). Under the condition that $A$ and $B$ have no zero columns
  (`∀ k, A.col k ≠ 0` and `∀ k, B.col k ≠ 0`), the rank bound (`max_rank_le_rank_khatriRao`,
  `rank_le_rank_khatriRao_left`, `rank_le_rank_khatriRao_right`) holds over any field, and over any
  infinite field (including $\mathbb{R}$) the paper's row-avoidance lemma also holds
  (`exists_vecMul_ne_zero_of_col_ne_zero`, `exists_isUnit_mul_row_ne_zero_of_col_ne_zero`).
* In `arXiv:2408.05883v1`, Theorem 4 (`\label{theorem:kkrank_khatri_prod}`, page 18, line 984,
  citing Ten Berge 2000) states
  $\mathrm{rank}_k(A \odot B) \ge \min\{\mathrm{rank}_k(A) + \mathrm{rank}_k(B) - 1, K\}$ without
  stating Ten Berge's standing hypothesis that $A$ and $B$ contain no zero columns (equivalently,
  $\mathrm{rank}_k(A) \ge 1$ and $\mathrm{rank}_k(B) \ge 1$). When $A = I_2$
  ($\mathrm{rank}_k(A) = 2$) and $B = \mathrm{diag}(1, 0)$ ($\mathrm{rank}(B) = 1$,
  $\mathrm{rank}_k(B) = 0$), column $2$ of $A \odot B$ is zero, so
  $\mathrm{rank}_k(A \odot B) = 0 < 1 = \min\{2 + 0 - 1, 2\}$
  (`exists_matrixKruskalRank_khatriRao_lt_min`). With the nonvanishing-column condition
  (`∀ k, A.col k ≠ 0` and `∀ k, B.col k ≠ 0`), the inequality holds over any field
  (`min_add_sub_one_le_matrixKruskalRank_khatriRao`).
-/

public section

namespace Papers.arxiv_2408_05883

open Matrix
open scoped Kronecker

/-! ### 1. Vector and Matrix Kronecker Products (Section 3.1) -/

section
open PaperLib

/-- The Kronecker product `a ⊗ b : ι × κ → R` of two vectors `a : ι → R` and `b : κ → R`,
defined via canonical `Matrix.kroneckerVec` entrywise by `(i, k) ↦ a i * b k`. -/
abbrev vecKronecker {ι κ R : Type*} [Mul R] (a : ι → R) (b : κ → R) : ι × κ → R :=
  Matrix.kroneckerVec a b

/-- Definitional expansion of `vecKronecker`. -/
theorem vecKronecker_def {ι κ R : Type*} [Mul R] (a : ι → R) (b : κ → R) :
    vecKronecker a b = fun ik ↦ a ik.1 * b ik.2 :=
  Matrix.kroneckerVec_def a b

/-- Evaluation of `vecKronecker a b` at `(i, k) : ι × κ` is `a i * b k`. -/
theorem vecKronecker_apply {ι κ R : Type*} [Mul R] (a : ι → R) (b : κ → R) (ik : ι × κ) :
    vecKronecker a b ik = a ik.1 * b ik.2 :=
  Matrix.kroneckerVec_apply a b ik.1 ik.2

/-- Left zero absorption for `vecKronecker`. -/
@[simp, grind =]
theorem vecKronecker_zero_left {ι κ R : Type*} [MulZeroClass R] (b : κ → R) :
    vecKronecker (0 : ι → R) b = 0 := by ext ik; simp [vecKronecker_apply]

/-- Right zero absorption for `vecKronecker`. -/
@[simp, grind =]
theorem vecKronecker_zero_right {ι κ R : Type*} [MulZeroClass R] (a : ι → R) :
    vecKronecker a (0 : κ → R) = 0 := by ext ik; simp [vecKronecker_apply]

end

/-- Left scalar multiplication homogeneity for `vecKronecker`. -/
theorem vecKronecker_smul_left {ι κ R S : Type*} [Mul R] [SMul S R] [IsScalarTower S R R]
    (c : S) (a : ι → R) (b : κ → R) :
    vecKronecker (c • a) b = c • vecKronecker a b := by
  ext ik; simp [vecKronecker_apply, smul_mul_assoc]

/-- Right scalar multiplication homogeneity for `vecKronecker`. -/
theorem vecKronecker_smul_right {ι κ R S : Type*} [Mul R] [SMul S R] [SMulCommClass S R R]
    (c : S) (a : ι → R) (b : κ → R) :
    vecKronecker a (c • b) = c • vecKronecker a b := by
  ext ik; simp [vecKronecker_apply, mul_smul_comm]

/-- Over a type with no zero divisors, the vector Kronecker product of two nonzero vectors is
nonzero. -/
theorem vecKronecker_ne_zero {ι κ R : Type*} [Zero R] [Mul R] [NoZeroDivisors R]
    {a : ι → R} {b : κ → R} (ha : a ≠ 0) (hb : b ≠ 0) : vecKronecker a b ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hb
  exact fun h ↦ mul_ne_zero hi hk (by simpa [vecKronecker_apply] using congr_fun h (i, k))

/-- Dot product of two vector Kronecker products factors as the product of the individual dot
products: `(a ⊗ b) ⬝ᵥ (c ⊗ d) = (a ⬝ᵥ c) * (b ⬝ᵥ d)`. -/
theorem vecKronecker_dotProduct_vecKronecker {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [CommSemiring R] (a c : ι → R) (b d : κ → R) :
    vecKronecker a b ⬝ᵥ vecKronecker c d = (a ⬝ᵥ c) * (b ⬝ᵥ d) := by
  simp only [dotProduct, vecKronecker_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
    mul_mul_mul_comm (a i) (b k) (c i) (d k)

/-- Self dot product of a real vector Kronecker product equals the product of the squared
Euclidean `L²` norms of the two factors. -/
theorem vecKronecker_self_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) :
    vecKronecker a b ⬝ᵥ vecKronecker a b =
      ‖WithLp.toLp 2 a‖ ^ 2 * ‖WithLp.toLp 2 b‖ ^ 2 := by
  rw [vecKronecker_dotProduct_vecKronecker, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- The Euclidean `L²` norm of `vecKronecker a b` equals the product of the Euclidean `L²` norms
of `a` and `b`. -/
theorem norm_toLp_vecKronecker {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) :
    ‖WithLp.toLp 2 (vecKronecker a b)‖ = ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  have hsq : ‖WithLp.toLp 2 (vecKronecker a b)‖ ^ 2 =
      (‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, ← vecKronecker_self_dotProduct]
    simp [dotProduct, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- If `a` and `b` have unit Euclidean `L²` norm, then `vecKronecker a b` has unit Euclidean
`L²` norm. -/
theorem norm_toLp_vecKronecker_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ‖WithLp.toLp 2 a‖ = 1) (hb : ‖WithLp.toLp 2 b‖ = 1) :
    ‖WithLp.toLp 2 (vecKronecker a b)‖ = 1 := by
  rw [norm_toLp_vecKronecker, ha, hb, mul_one]

/-- Block extraction identity for the matrix Kronecker product: the `(i, j)` block of `A ⊗ₖ B`
is `A i j • B`. -/
theorem submatrix_block_kronecker {ι κ μ ν R : Type*} [Mul R]
    (A : Matrix ι κ R) (B : Matrix μ ν R) (i : ι) (j : κ) :
    (A ⊗ₖ B).submatrix (Prod.mk i) (Prod.mk j) = A i j • B := by ext k l; rfl

/-- Column identity for the matrix Kronecker product: column `(j, l)` of `A ⊗ₖ B` is the vector
Kronecker product of column `j` of `A` and column `l` of `B`. -/
theorem col_kronecker {ι κ μ ν R : Type*} [Mul R]
    (A : Matrix ι κ R) (B : Matrix μ ν R) (jl : κ × ν) :
    (A ⊗ₖ B).col jl = vecKronecker (A.col jl.1) (B.col jl.2) := by
  ext ⟨i, k⟩; simp [vecKronecker_apply]

/-- For two matrices `A, B : Matrix m n R` of the same shape, their Hadamard product `A ⊙ B` is the
principal submatrix of `A ⊗ₖ B` extracted along the diagonal embeddings `i ↦ (i, i)` and
`j ↦ (j, j)`. -/
theorem submatrix_diag_kronecker {m n R : Type*} [Mul R] (A B : Matrix m n R) :
    (A ⊗ₖ B).submatrix (fun i ↦ (i, i)) (fun j ↦ (j, j)) = A ⊙ B := by rfl

/-! ### 2. Structural Preservation and Mixed-Product Identities (Lemmas 3 & 4, Remark 3) -/

/-- Mixed-product identity `(A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D)` for Kronecker products. -/
theorem kronecker_mul_kronecker {ι κ μ ν ρ σ R : Type*} [CommSemiring R] [Fintype κ] [Fintype ν]
    (A : Matrix ι κ R) (B : Matrix μ ν R) (C : Matrix κ ρ R) (D : Matrix ν σ R) :
    (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D) :=
  (Matrix.mul_kronecker_mul A C B D).symm

/-- Transposed mixed-product identity `(A ⊗ₖ B)ᵀ * (C ⊗ₖ D) = (Aᵀ * C) ⊗ₖ (Bᵀ * D)`. -/
theorem transpose_kronecker_mul_kronecker {ι κ μ ν ρ σ R : Type*} [CommSemiring R]
    [Fintype ι] [Fintype μ]
    (A : Matrix ι κ R) (B : Matrix μ ν R) (C : Matrix ι ρ R) (D : Matrix μ σ R) :
    (A ⊗ₖ B)ᵀ * (C ⊗ₖ D) = (Aᵀ * C) ⊗ₖ (Bᵀ * D) := by
  rw [Matrix.transpose_kronecker, kronecker_mul_kronecker]

/-- Matrix-vector product of `A ⊗ₖ B` with a vector Kronecker product `vecKronecker c d` factors
as `vecKronecker (A *ᵥ c) (B *ᵥ d)`. -/
theorem kronecker_mulVec_vecKronecker {ι κ μ ν R : Type*} [CommSemiring R] [Fintype κ] [Fintype ν]
    (A : Matrix ι κ R) (B : Matrix μ ν R) (c : κ → R) (d : ν → R) :
    (A ⊗ₖ B) *ᵥ vecKronecker c d = vecKronecker (A *ᵥ c) (B *ᵥ d) :=
  PaperLib.Matrix.kronecker_mulVec_kroneckerVec A B c d

/-- Eigenpair property of the Kronecker product: if `A *ᵥ x = lam • x` and `B *ᵥ y = mu • y`, then
`(A ⊗ₖ B) *ᵥ vecKronecker x y = (lam * mu) • vecKronecker x y`. -/
theorem kronecker_mulVec_vecKronecker_of_eigenvector {m n R : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] {A : Matrix m m R} {B : Matrix n n R} {x : m → R} {y : n → R}
    {lam mu : R} (hA : A *ᵥ x = lam • x) (hB : B *ᵥ y = mu • y) :
    (A ⊗ₖ B) *ᵥ vecKronecker x y = (lam * mu) • vecKronecker x y := by
  rw [kronecker_mulVec_vecKronecker, hA, hB, vecKronecker_smul_left, vecKronecker_smul_right,
    smul_smul, mul_comm]

/-- Canonical `Module.End.HasEigenvector` formulation of the Kronecker eigenpair property over an
integral domain: if `(lam, x)` is an eigenpair of `A` and `(mu, y)` is an eigenpair of `B`, then
`(lam * mu, vecKronecker x y)` is an eigenpair of `A ⊗ₖ B`. -/
theorem hasEigenvector_kronecker {m n R : Type*} [CommRing R] [NoZeroDivisors R]
    [Fintype m] [Fintype n] {A : Matrix m m R} {B : Matrix n n R} {x : m → R} {y : n → R}
    {lam mu : R} (hA : Module.End.HasEigenvector A.mulVecLin lam x)
    (hB : Module.End.HasEigenvector B.mulVecLin mu y) :
    Module.End.HasEigenvector (A ⊗ₖ B).mulVecLin (lam * mu) (vecKronecker x y) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, vecKronecker_ne_zero hA.2 hB.2⟩
  simpa only [Matrix.mulVecLin_apply] using
    kronecker_mulVec_vecKronecker_of_eigenvector
      (by simpa only [Matrix.mulVecLin_apply] using Module.End.mem_eigenspace_iff.mp hA.1)
      (by simpa only [Matrix.mulVecLin_apply] using Module.End.mem_eigenspace_iff.mp hB.1)

/-- Canonical `Module.End.HasEigenvalue` formulation of the Kronecker eigenvalue product lemma
over an integral domain: if `lam` is an eigenvalue of `A` and `mu` is an eigenvalue of `B`, then
`lam * mu` is an eigenvalue of `A ⊗ₖ B`. -/
theorem hasEigenvalue_kronecker {m n R : Type*} [CommRing R] [NoZeroDivisors R]
    [Fintype m] [Fintype n] {A : Matrix m m R} {B : Matrix n n R} {lam mu : R}
    (hA : Module.End.HasEigenvalue A.mulVecLin lam)
    (hB : Module.End.HasEigenvalue B.mulVecLin mu) :
    Module.End.HasEigenvalue (A ⊗ₖ B).mulVecLin (lam * mu) := by
  obtain ⟨x, hx⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hA
  obtain ⟨y, hy⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hB
  exact Module.End.hasEigenvalue_of_hasEigenvector (hasEigenvector_kronecker hx hy)

/-- The Kronecker product of two orthogonal matrices is orthogonal. -/
theorem kronecker_mem_orthogonalGroup {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix m m R} {B : Matrix n n R}
    (hA : A ∈ Matrix.orthogonalGroup m R) (hB : B ∈ Matrix.orthogonalGroup n R) :
    A ⊗ₖ B ∈ Matrix.orthogonalGroup (m × n) R := by
  rw [Matrix.mem_orthogonalGroup_iff] at hA hB ⊢
  rw [Matrix.transpose_kronecker, kronecker_mul_kronecker, hA, hB, Matrix.one_kronecker_one]

/-- The Kronecker product of two semi-orthogonal matrices (`Aᵀ * A = 1` and `Bᵀ * B = 1`) is
semi-orthogonal (`(A ⊗ₖ B)ᵀ * (A ⊗ₖ B) = 1`). -/
theorem transpose_mul_self_kronecker_eq_one {ι κ μ ν R : Type*}
    [Fintype ι] [DecidableEq κ] [Fintype μ] [DecidableEq ν] [CommSemiring R]
    {A : Matrix ι κ R} {B : Matrix μ ν R} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) :
    (A ⊗ₖ B)ᵀ * (A ⊗ₖ B) = 1 := by
  rw [transpose_kronecker_mul_kronecker, hA, hB, Matrix.one_kronecker_one]

/-- The Kronecker product of two upper-triangular matrices is upper-triangular with respect to the
lexicographic order on `m ×ₗ n`. -/
theorem isUpperTriangular_reindex_toLex_kronecker {m n R : Type*} [LT m] [LT n] [MulZeroClass R]
    {A : Matrix m m R} {B : Matrix n n R}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    ((A ⊗ₖ B).reindex toLex toLex).IsUpperTriangular := by
  intro i j (hlt : j < i)
  change A (ofLex i).1 (ofLex j).1 * B (ofLex i).2 (ofLex j).2 = 0
  rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨_, h2⟩
  · rw [hA h1, zero_mul]
  · rw [hB h2, mul_zero]

/-- The Kronecker product of two lower-triangular matrices is lower-triangular with respect to the
lexicographic order on `m ×ₗ n`. -/
theorem isLowerTriangular_reindex_toLex_kronecker {m n R : Type*} [LT m] [LT n] [MulZeroClass R]
    {A : Matrix m m R} {B : Matrix n n R}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) :
    ((A ⊗ₖ B).reindex toLex toLex).IsLowerTriangular := by
  intro i j hlt
  change A (ofLex i).1 (ofLex j).1 * B (ofLex i).2 (ofLex j).2 = 0
  rcases Prod.Lex.lt_iff.mp (OrderDual.toDual_lt_toDual.mp hlt) with h1 | ⟨_, h2⟩
  · rw [hA (OrderDual.toDual_lt_toDual.mpr h1), zero_mul]
  · rw [hB (OrderDual.toDual_lt_toDual.mpr h2), mul_zero]

/-- The Kronecker product of two upper-triangular matrices is upper-triangular with respect to the
componentwise product preorder on `m × n`. -/
theorem isUpperTriangular_kronecker {m n R : Type*} [Preorder m] [Preorder n] [MulZeroClass R]
    {A : Matrix m m R} {B : Matrix n n R}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (A ⊗ₖ B).IsUpperTriangular := by
  intro i j (hlt : j < i)
  change A i.1 j.1 * B i.2 j.2 = 0
  rcases Prod.lt_iff.mp hlt with ⟨h1, _⟩ | ⟨_, h2⟩
  · rw [hA h1, zero_mul]
  · rw [hB h2, mul_zero]

/-- The Kronecker product of two lower-triangular matrices is lower-triangular with respect to the
componentwise product preorder on `m × n`. -/
theorem isLowerTriangular_kronecker {m n R : Type*} [Preorder m] [Preorder n] [MulZeroClass R]
    {A : Matrix m m R} {B : Matrix n n R}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) :
    (A ⊗ₖ B).IsLowerTriangular := by
  intro i j hlt
  change A i.1 j.1 * B i.2 j.2 = 0
  rcases Prod.lt_iff.mp (OrderDual.toDual_lt_toDual.mp hlt) with ⟨h1, _⟩ | ⟨_, h2⟩
  · rw [hA (OrderDual.toDual_lt_toDual.mpr h1), zero_mul]
  · rw [hB (OrderDual.toDual_lt_toDual.mpr h2), mul_zero]

private theorem finProd_lt_iff_divNat_modNat {m n : ℕ} {i j : Fin (m * n)} (hlt : j < i) :
    j.divNat < i.divNat ∨ (j.divNat = i.divNat ∧ j.modNat < i.modNat) := by
  rcases lt_or_eq_of_le (Nat.div_le_div_right hlt.le) with hdiv | hdiv
  · exact Or.inl hdiv
  · refine Or.inr ⟨Fin.ext (by simpa [Fin.coe_divNat] using hdiv), ?_⟩
    have hi : n * ((i : ℕ) / n) + (i : ℕ) % n = (i : ℕ) := Nat.div_add_mod i n
    have hj : n * ((j : ℕ) / n) + (j : ℕ) % n = (j : ℕ) := Nat.div_add_mod j n
    rw [hdiv] at hj
    have hlt' : (j : ℕ) < (i : ℕ) := hlt
    change (j.modNat : ℕ) < i.modNat
    rw [Fin.coe_modNat, Fin.coe_modNat]
    omega

section
open PaperLib

/-- The flattened Kronecker product
`Matrix.kroneckerReindex A B : Matrix (Fin (m * n)) (Fin (m * n)) R`
of two upper-triangular matrices is upper-triangular on `Fin (m * n)`. -/
theorem isUpperTriangular_kroneckerReindex {m n : ℕ} {R : Type*} [MulZeroClass R]
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (Matrix.kroneckerReindex A B).IsUpperTriangular := by
  intro i j (hlt : j < i)
  rw [Matrix.kroneckerReindex_apply]
  rcases finProd_lt_iff_divNat_modNat hlt with h1 | ⟨_, h2⟩
  · exact mul_eq_zero_of_left (hA h1) _
  · exact mul_eq_zero_of_right _ (hB h2)

/-- The flattened Kronecker product
`Matrix.kroneckerReindex A B : Matrix (Fin (m * n)) (Fin (m * n)) R`
of two lower-triangular matrices is lower-triangular on `Fin (m * n)`. -/
theorem isLowerTriangular_kroneckerReindex {m n : ℕ} {R : Type*} [MulZeroClass R]
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) :
    (Matrix.kroneckerReindex A B).IsLowerTriangular := by
  intro i j hlt
  rw [Matrix.kroneckerReindex_apply]
  rcases finProd_lt_iff_divNat_modNat (OrderDual.toDual_lt_toDual.mp hlt) with h1 | ⟨_, h2⟩
  · exact mul_eq_zero_of_left (hA (OrderDual.toDual_lt_toDual.mpr h1)) _
  · exact mul_eq_zero_of_right _ (hB (OrderDual.toDual_lt_toDual.mpr h2))

/-- The Kronecker product of two upper-triangular `Fin`-indexed matrices reindexed along
`finProdFinEquiv` is upper-triangular on `Fin (m * n)`. -/
theorem isUpperTriangular_reindex_finProdFinEquiv_kronecker {m n : ℕ} {R : Type*} [MulZeroClass R]
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)).IsUpperTriangular := by
  rw [← Matrix.kroneckerReindex_def]
  exact isUpperTriangular_kroneckerReindex hA hB

/-- The Kronecker product of two lower-triangular `Fin`-indexed matrices reindexed along
`finProdFinEquiv` is lower-triangular on `Fin (m * n)`. -/
theorem isLowerTriangular_reindex_finProdFinEquiv_kronecker {m n : ℕ} {R : Type*} [MulZeroClass R]
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) :
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)).IsLowerTriangular := by
  rw [← Matrix.kroneckerReindex_def]
  exact isLowerTriangular_kroneckerReindex hA hB

end

/-- The Kronecker product of two diagonal matrices is diagonal. -/
theorem isDiag_kronecker {m n R : Type*} [MulZeroClass R] {A : Matrix m m R} {B : Matrix n n R}
    (hA : A.IsDiag) (hB : B.IsDiag) : (A ⊗ₖ B).IsDiag :=
  hA.kronecker hB

/-- The Kronecker product of two real positive-semidefinite matrices is positive semidefinite. -/
theorem posSemidef_kronecker {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  exact hA.kronecker hB

/-- The Kronecker product of two nonsingular square matrices over a commutative ring is
nonsingular. -/
theorem isUnit_kronecker {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix m m R} {B : Matrix n n R} (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (A ⊗ₖ B) :=
  hA.kronecker hB

/-- The Kronecker product of two real positive-definite matrices is positive definite. -/
theorem posDef_kronecker {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (A ⊗ₖ B).PosDef := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  exact hA.kronecker hB

/-- Associativity of the Kronecker product up to canonical product reindexing:
`((A ⊗ₖ B) ⊗ₖ C)` reindexed by `Equiv.prodAssoc` equals `A ⊗ₖ (B ⊗ₖ C)`. -/
theorem kronecker_assoc_reindex {l m n p q r R : Type*} [Semigroup R]
    (A : Matrix l m R) (B : Matrix n p R) (C : Matrix q r R) :
    Matrix.reindex (Equiv.prodAssoc l n q) (Equiv.prodAssoc m p r) ((A ⊗ₖ B) ⊗ₖ C) =
      A ⊗ₖ (B ⊗ₖ C) :=
  Matrix.kronecker_assoc A B C

/-- Right distributivity of the Kronecker product: `(A + B) ⊗ₖ C = A ⊗ₖ C + B ⊗ₖ C`. -/
theorem add_kronecker_eq {l m n p R : Type*} [Distrib R]
    (A B : Matrix l m R) (C : Matrix n p R) :
    (A + B) ⊗ₖ C = A ⊗ₖ C + B ⊗ₖ C :=
  Matrix.add_kronecker A B C

/-- Left distributivity of the Kronecker product: `A ⊗ₖ (B + C) = A ⊗ₖ B + A ⊗ₖ C`. -/
theorem kronecker_add_eq {l m n p R : Type*} [Distrib R]
    (A : Matrix l m R) (B C : Matrix n p R) :
    A ⊗ₖ (B + C) = A ⊗ₖ B + A ⊗ₖ C :=
  Matrix.kronecker_add A B C

/-- Transpose commutes with the Kronecker product: `(A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ`. -/
theorem transpose_kronecker_eq {l m n p R : Type*} [Mul R]
    (A : Matrix l m R) (B : Matrix n p R) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ :=
  Matrix.transpose_kronecker A B

/-- Nonsingular inverse of a Kronecker product: for invertible matrices `A` and `B`,
`(A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹`. -/
theorem inv_kronecker {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix m m R) (B : Matrix n n R) (hA : IsUnit A) (hB : IsUnit B) :
    (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  refine Matrix.inv_eq_right_inv ?_
  rw [kronecker_mul_kronecker, Matrix.mul_nonsing_inv A hAdet, Matrix.mul_nonsing_inv B hBdet,
    Matrix.one_kronecker_one]

/-! ### 3. Khatri–Rao and Partition-wise Khatri–Rao Products (Sections 3.2 & 3.3) -/

/-- Column `k` of `Matrix.khatriRao A B` is the vector Kronecker product of column `k` of `A` and
column `k` of `B`. -/
theorem khatriRao_col {ι μ κ R : Type*} [Mul R]
    (A : Matrix ι κ R) (B : Matrix μ κ R) (k : κ) :
    (A.khatriRao B).col k = vecKronecker (A.col k) (B.col k) := by
  ext ⟨i, m⟩; simp [vecKronecker_apply]

/-- Restricting the column index of `A ⊗ₖ B` to the diagonal `k ↦ (k, k)` recovers
`A.khatriRao B`. -/
theorem submatrix_kronecker_col_diag {ι μ κ R : Type*} [Mul R]
    (A : Matrix ι κ R) (B : Matrix μ κ R) :
    (A ⊗ₖ B).submatrix id (fun k : κ ↦ (k, k)) = A.khatriRao B := by rfl

/-- The partition-wise Khatri–Rao product `A ⊙_b B : Matrix (ι × μ) (Σ r : ρ, M r × N r) R` of two
column-partitioned matrix families `A : ∀ r, Matrix ι (M r) R` and `B : ∀ r, Matrix μ (N r) R`,
defined via canonical `Matrix.blockKhatriRao` so its `r`-th column block is `A r ⊗ₖ B r`. -/
abbrev partitionKhatriRao {ρ ι μ R : Type*} [Mul R] {M N : ρ → Type*}
    (A : ∀ r, Matrix ι (M r) R) (B : ∀ r, Matrix μ (N r) R) :
    Matrix (ι × μ) (Σ r : ρ, M r × N r) R :=
  Matrix.blockKhatriRao A B

/-- Definitional expansion of `partitionKhatriRao`. -/
theorem partitionKhatriRao_def {ρ ι μ R : Type*} [Mul R] {M N : ρ → Type*}
    (A : ∀ r, Matrix ι (M r) R) (B : ∀ r, Matrix μ (N r) R) :
    partitionKhatriRao A B = Matrix.of fun im rmn ↦ (A rmn.1 ⊗ₖ B rmn.1) im rmn.2 :=
  Matrix.blockKhatriRao_def A B

/-- Entrywise evaluation of `partitionKhatriRao A B`. -/
@[simp, grind =]
theorem partitionKhatriRao_apply {ρ ι μ R : Type*} [Mul R] {M N : ρ → Type*}
    (A : ∀ r, Matrix ι (M r) R) (B : ∀ r, Matrix μ (N r) R)
    (im : ι × μ) (rmn : Σ r : ρ, M r × N r) :
    partitionKhatriRao A B im rmn = A rmn.1 im.1 rmn.2.1 * B rmn.1 im.2 rmn.2.2 :=
  Matrix.blockKhatriRao_apply A B im rmn

/-- Extracting the `r`-th column block of `partitionKhatriRao A B` via `Sigma.mk r` yields
`A r ⊗ₖ B r`. -/
theorem partitionKhatriRao_submatrix_block {ρ ι μ R : Type*} [Mul R] {M N : ρ → Type*}
    (A : ∀ r, Matrix ι (M r) R) (B : ∀ r, Matrix μ (N r) R) (r : ρ) :
    (partitionKhatriRao A B).submatrix id (Sigma.mk r) = A r ⊗ₖ B r :=
  Matrix.blockKhatriRao_submatrix_block A B r

/-- Column count of the partition-wise Khatri–Rao product `partitionKhatriRao A B`:
`Fintype.card (Σ r : ρ, M r × N r) = ∑ r : ρ, Fintype.card (M r) * Fintype.card (N r)`. -/
theorem card_cols_partitionKhatriRao {ρ : Type*} [Fintype ρ] {M N : ρ → Type*}
    [∀ r, Fintype (M r)] [∀ r, Fintype (N r)] :
    Fintype.card (Σ r : ρ, M r × N r) = ∑ r : ρ, Fintype.card (M r) * Fintype.card (N r) := by
  simp only [Fintype.card_sigma, Fintype.card_prod]

/-- For single-column matrices (column vectors indexed by a `Unique` column type `κ`), the
Khatri–Rao product coincides with the Kronecker product under the canonical column projection
`k : κ × κ ↦ k.1`. -/
theorem khatriRao_submatrix_unique_eq_kronecker {ι μ κ R : Type*} [Mul R] [Unique κ]
    (A : Matrix ι κ R) (B : Matrix μ κ R) :
    (A.khatriRao B).submatrix id (fun k : κ × κ ↦ k.1) = A ⊗ₖ B := by
  ext ⟨i, m⟩ ⟨k₁, k₂⟩; simp [Subsingleton.elim k₁ k₂]

/-- Associativity of `Matrix.khatriRao` up to `Equiv.prodAssoc` on the row indices:
`(A ⊙ B) ⊙ C` reindexed by `Equiv.prodAssoc` equals `A ⊙ (B ⊙ C)`. -/
theorem khatriRao_assoc {ι μ ν κ R : Type*} [Semigroup R]
    (A : Matrix ι κ R) (B : Matrix μ κ R) (C : Matrix ν κ R) :
    Matrix.reindex (Equiv.prodAssoc ι μ ν) (Equiv.refl κ) ((A.khatriRao B).khatriRao C) =
      A.khatriRao (B.khatriRao C) := by
  ext ⟨i, m, n⟩ k; simp [mul_assoc]

/-- Cross-Gram matrix of two Khatri–Rao products equals the Hadamard product of the individual
cross-Gram matrices: `(A.khatriRao B)ᵀ * C.khatriRao D = (Aᵀ * C) ⊙ (Bᵀ * D)`. -/
theorem transpose_khatriRao_mul_khatriRao {ι μ κ ν R : Type*} [CommSemiring R]
    [Fintype ι] [Fintype μ]
    (A : Matrix ι κ R) (B : Matrix μ κ R) (C : Matrix ι ν R) (D : Matrix μ ν R) :
    (A.khatriRao B)ᵀ * C.khatriRao D = (Aᵀ * C) ⊙ (Bᵀ * D) := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.khatriRao_apply,
    Matrix.hadamard_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦
    mul_mul_mul_comm (A i k) (B m k) (C i l) (D m l)

/-- Gram matrix of a Khatri–Rao product equals the Hadamard product of the individual Gram
matrices: `(A.khatriRao B)ᵀ * A.khatriRao B = (Aᵀ * A) ⊙ (Bᵀ * B)`. -/
theorem transpose_khatriRao_mul_self {ι μ κ R : Type*} [CommSemiring R] [Fintype ι] [Fintype μ]
    (A : Matrix ι κ R) (B : Matrix μ κ R) :
    (A.khatriRao B)ᵀ * A.khatriRao B = (Aᵀ * A) ⊙ (Bᵀ * B) :=
  transpose_khatriRao_mul_khatriRao A B A B

/-- If `A` and `B` are semi-orthogonal (`Aᵀ * A = 1` and `Bᵀ * B = 1`), then their Khatri–Rao
product `A.khatriRao B` is also semi-orthogonal (`(A.khatriRao B)ᵀ * A.khatriRao B = 1`). -/
theorem transpose_khatriRao_mul_self_eq_one {ι μ κ R : Type*} [CommSemiring R]
    [Fintype ι] [Fintype μ] [DecidableEq κ] {A : Matrix ι κ R} {B : Matrix μ κ R}
    (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) :
    (A.khatriRao B)ᵀ * A.khatriRao B = 1 := by
  rw [transpose_khatriRao_mul_self, hA, hB]
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Mixed Kronecker–Khatri–Rao product identity:
`(A ⊗ₖ B) * C.khatriRao D = (A * C).khatriRao (B * D)`. -/
theorem kronecker_mul_khatriRao {ι κ μ ν ρ R : Type*} [CommSemiring R] [Fintype κ] [Fintype ν]
    (A : Matrix ι κ R) (B : Matrix μ ν R) (C : Matrix κ ρ R) (D : Matrix ν ρ R) :
    (A ⊗ₖ B) * C.khatriRao D = (A * C).khatriRao (B * D) :=
  Matrix.kronecker_mul_khatriRao A B C D

/-- The Kronecker product preserves Moore–Penrose `{1,2,3,4}`-inverses over any commutative
star-ring. -/
theorem isMoorePenroseInverse_kronecker {ι κ μ ν R : Type*}
    [CommSemiring R] [StarRing R] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    {A : Matrix ι κ R} {G₁ : Matrix κ ι R} {B : Matrix μ ν R} {G₂ : Matrix ν μ R}
    (hA : A.IsMoorePenroseInverse G₁) (hB : B.IsMoorePenroseInverse G₂) :
    (A ⊗ₖ B).IsMoorePenroseInverse (G₁ ⊗ₖ G₂) := by
  rw [Matrix.isMoorePenroseInverse_iff] at hA hB ⊢
  rcases hA with ⟨hA1, hA2, hA3, hA4⟩
  rcases hB with ⟨hB1, hB2, hB3, hB4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hA1, hB1]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hA2, hB2]
  · rw [← Matrix.mul_kronecker_mul]; exact hA3.kronecker hB3
  · rw [← Matrix.mul_kronecker_mul]; exact hA4.kronecker hB4

/-- Moore–Penrose pseudoinverse of a Kronecker product over any star-ordered field:
`(A ⊗ₖ B).pinv = A.pinv ⊗ₖ B.pinv`. -/
theorem pinv_kronecker {ι κ μ ν R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (A : Matrix ι κ R) (B : Matrix μ ν R) :
    (A ⊗ₖ B).pinv = A.pinv ⊗ₖ B.pinv :=
  Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_kronecker (Matrix.isMoorePenroseInverse_pinv A)
      (Matrix.isMoorePenroseInverse_pinv B))

/-! ### 4. Rank of Hadamard and Kronecker Products (Theorems 1 & 2) -/

/-- Hadamard product of two rank-1 outer products `vecMulVec u₁ v₁` and `vecMulVec u₂ v₂` is the
outer product `vecMulVec (u₁ * u₂) (v₁ * v₂)`. -/
theorem vecMulVec_hadamard_vecMulVec {m n R : Type*} [CommSemiring R]
    (u₁ u₂ : m → R) (v₁ v₂ : n → R) :
    vecMulVec u₁ v₁ ⊙ vecMulVec u₂ v₂ = vecMulVec (u₁ * u₂) (v₁ * v₂) := by
  ext i j; simp [vecMulVec_apply, mul_mul_mul_comm]

/-- Outer-product sum decomposition of `C * Dᵀ` into the sum of `vecMulVec (C.col i) (D.col i)`. -/
theorem mul_transpose_eq_sum_vecMulVec {m n r R : Type*} [Fintype r] [CommSemiring R]
    (C : Matrix m r R) (D : Matrix n r R) :
    C * Dᵀ = ∑ i : r, vecMulVec (C.col i) (D.col i) := by
  ext a b; simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

/-- Outer-product expansion of the Hadamard product `(C₁ * D₁ᵀ) ⊙ (C₂ * D₂ᵀ)` into a double sum of
Hadamard products of rank-1 outer products. -/
theorem hadamard_mul_transpose_eq_sum_vecMulVec {m n r₁ r₂ R : Type*}
    [Fintype r₁] [Fintype r₂] [CommSemiring R]
    (C₁ : Matrix m r₁ R) (D₁ : Matrix n r₁ R) (C₂ : Matrix m r₂ R) (D₂ : Matrix n r₂ R) :
    (C₁ * D₁ᵀ) ⊙ (C₂ * D₂ᵀ) =
      ∑ i : r₁, ∑ j : r₂, vecMulVec (C₁.col i) (D₁.col i) ⊙ vecMulVec (C₂.col j) (D₂.col j) := by
  ext a b; simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply, Finset.sum_mul_sum]

/-- Submultiplicativity of matrix rank under the Hadamard product over any field:
`(A₁ ⊙ A₂).rank ≤ A₁.rank * A₂.rank`. -/
theorem rank_hadamard_le {m n K : Type*} [Field K] [Fintype n] (A₁ A₂ : Matrix m n K) :
    (A₁ ⊙ A₂).rank ≤ A₁.rank * A₂.rank := by
  rw [← submatrix_diag_kronecker A₁ A₂, ← Matrix.rank_kronecker A₁ A₂]
  exact Matrix.rank_submatrix_le (A₁ ⊗ₖ A₂) (fun i ↦ (i, i)) (fun j ↦ (j, j))

/-- Rank bound for the Hadamard product of a rank-`r₁` matrix `A₁` and a rank-`r₂` matrix `A₂`:
`(A₁ ⊙ A₂).rank ≤ r₁ * r₂`. -/
theorem rank_hadamard_le_of_rank_eq {m n K : Type*} [Field K] [Fintype n]
    {A₁ A₂ : Matrix m n K} {r₁ r₂ : ℕ} (h₁ : A₁.rank = r₁) (h₂ : A₂.rank = r₂) :
    (A₁ ⊙ A₂).rank ≤ r₁ * r₂ :=
  h₁ ▸ h₂ ▸ rank_hadamard_le A₁ A₂

/-- Rank multiplicativity of the Kronecker product over any field:
`(A ⊗ₖ B).rank = A.rank * B.rank`. -/
theorem rank_kronecker_eq {ι κ μ ν K : Type*} [Field K] [Fintype κ] [Fintype ν]
    (A : Matrix ι κ K) (B : Matrix μ ν K) : (A ⊗ₖ B).rank = A.rank * B.rank :=
  Matrix.rank_kronecker A B

/-- Trace multiplicativity of the Kronecker product of square matrices:
`(A ⊗ₖ B).trace = A.trace * B.trace`. -/
theorem trace_kronecker_eq {m n R : Type*} [Fintype m] [Fintype n] [Semiring R]
    (A : Matrix m m R) (B : Matrix n n R) : (A ⊗ₖ B).trace = A.trace * B.trace :=
  Matrix.trace_kronecker A B

/-- For symmetric square matrices `A` and `B`, their Kronecker product `A ⊗ₖ B` is symmetric and
its trace factors as `A.trace * B.trace`. -/
theorem isSymm_and_trace_kronecker_of_isSymm {m n R : Type*} [Fintype m] [Fintype n] [Semiring R]
    {A : Matrix m m R} {B : Matrix n n R} (hA : A.IsSymm) (hB : B.IsSymm) :
    (A ⊗ₖ B).IsSymm ∧ (A ⊗ₖ B).trace = A.trace * B.trace :=
  ⟨hA.kronecker hB, Matrix.trace_kronecker A B⟩

/-! ### 5. Kruskal Rank (`k`-Rank) of Matrices and Left Multiplication (Definition 4 & Lemma 5) -/

/-- The Kruskal rank (`k`-rank) of a matrix `A : Matrix m n K` over a division ring `K` with finite
column index type `n`, defined as the Kruskal rank `Module.kruskalRank K A.col` of its column
family. -/
noncomputable def matrixKruskalRank {m n K : Type*} [DivisionRing K] [Fintype n]
    (A : Matrix m n K) : ℕ :=
  Module.kruskalRank K A.col

/-- Definitional expansion of `matrixKruskalRank`. -/
theorem matrixKruskalRank_def {m n K : Type*} [DivisionRing K] [Fintype n] (A : Matrix m n K) :
    matrixKruskalRank A = Module.kruskalRank K A.col := by rfl

/-- Characterization of `k ≤ matrixKruskalRank A`: `k ≤ Fintype.card n` and every `k`-element
subset of columns of `A` is linearly independent. -/
theorem le_matrixKruskalRank_iff {m n K : Type*} [DivisionRing K] [Fintype n]
    {A : Matrix m n K} {k : ℕ} :
    k ≤ matrixKruskalRank A ↔
      k ≤ Fintype.card n ∧ ∀ S : Finset n, S.card = k → LinearIndepOn K A.col (S : Set n) :=
  Module.le_kruskalRank_iff

/-- The Kruskal rank of `A : Matrix m n K` is at most the number of columns `Fintype.card n`. -/
theorem matrixKruskalRank_le_card {m n K : Type*} [DivisionRing K] [Fintype n] (A : Matrix m n K) :
    matrixKruskalRank A ≤ Fintype.card n :=
  Module.kruskalRank_le_card A.col

/-- Over a field `K`, the Kruskal rank of `A` is bounded above by the matrix rank `A.rank`. -/
theorem matrixKruskalRank_le_rank {m n K : Type*} [Field K] [Fintype n] (A : Matrix m n K) :
    matrixKruskalRank A ≤ A.rank := by
  rw [matrixKruskalRank_def, Matrix.rank_eq_finrank_span_cols]
  exact Module.kruskalRank_le_finrank_span A.col

/-- `matrixKruskalRank A = Fintype.card n` holds if and only if the columns of `A` are linearly
independent. -/
theorem matrixKruskalRank_eq_card_iff_linearIndependent {m n K : Type*} [DivisionRing K]
    [Fintype n] {A : Matrix m n K} :
    matrixKruskalRank A = Fintype.card n ↔ LinearIndependent K A.col :=
  Module.kruskalRank_eq_card_iff_linearIndependent

/-- Over a nonempty column index type `n`, `1 ≤ matrixKruskalRank A` holds if and only if every
column of `A` is nonzero. -/
theorem one_le_matrixKruskalRank_iff {m n K : Type*} [DivisionRing K] [Fintype n] [Nonempty n]
    {A : Matrix m n K} : 1 ≤ matrixKruskalRank A ↔ ∀ j : n, A.col j ≠ 0 :=
  Module.one_le_kruskalRank_iff

/-- When `matrixKruskalRank A < m`, extending `A : Matrix d (Fin m) K` by `q` additional columns to
`A' : Matrix d (Fin (m + q)) K` cannot increase its Kruskal rank. -/
theorem matrixKruskalRank_extend_le_of_lt {d K : Type*} [Field K] {m q : ℕ}
    {A : Matrix d (Fin m) K} {A' : Matrix d (Fin (m + q)) K}
    (hext : ∀ j : Fin m, A'.col (Fin.castAdd q j) = A.col j) (hlt : matrixKruskalRank A < m) :
    matrixKruskalRank A' ≤ matrixKruskalRank A :=
  Module.kruskalRank_le_of_extend_lt hext hlt

/-- When `A : Matrix d (Fin m) K` does not have full column rank (`A.rank < m`), extending `A` by
`q` additional columns to `A' : Matrix d (Fin (m + q)) K` can never increase its Kruskal rank. -/
theorem matrixKruskalRank_extend_le_of_rank_lt {d K : Type*} [Field K] {m q : ℕ}
    {A : Matrix d (Fin m) K} {A' : Matrix d (Fin (m + q)) K}
    (hext : ∀ j : Fin m, A'.col (Fin.castAdd q j) = A.col j) (hrank : A.rank < m) :
    matrixKruskalRank A' ≤ matrixKruskalRank A :=
  matrixKruskalRank_extend_le_of_lt hext ((matrixKruskalRank_le_rank A).trans_lt hrank)

/-- Concrete witness over `ℝ` showing that for a full-column-rank matrix
`A : Matrix (Fin 3) (Fin 2) ℝ` (`A.rank = 2`, `matrixKruskalRank A = 2`), adding one column can
either increase the Kruskal rank to `3` (`A₁ = 1`) or decrease the Kruskal rank to `1` while keeping
`A₂.rank = 2` when duplicating a column. -/
theorem exists_full_col_rank_extend_kruskalRank_increase_and_decrease :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ),
      A.rank = 2 ∧ matrixKruskalRank A = 2 ∧
      (∀ j : Fin 2, A₁.col (Fin.castAdd 1 j) = A.col j) ∧
      matrixKruskalRank A < matrixKruskalRank A₁ ∧
      (∀ j : Fin 2, A₂.col (Fin.castAdd 1 j) = A.col j) ∧
      A₂.rank = 2 ∧ matrixKruskalRank A₂ = 1 ∧ A₂.col 0 = A₂.col 2 := by
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
  let A : Matrix (Fin 3) (Fin 2) ℝ := A₁.submatrix id (Fin.castAdd 1)
  let A₂ : Matrix (Fin 3) (Fin 3) ℝ := A₁.submatrix id ![0, 1, 0]
  have hA₁_li : LinearIndependent ℝ A₁.col :=
    Matrix.linearIndependent_col_iff_isUnit.mpr isUnit_one
  have hA₁_kr : matrixKruskalRank A₁ = 3 := by
    simpa using matrixKruskalRank_eq_card_iff_linearIndependent.mpr hA₁_li
  have hA_li : LinearIndependent ℝ A.col :=
    hA₁_li.comp (Fin.castAdd 1) (Fin.castAdd_injective 2 1)
  have hA_kr : matrixKruskalRank A = 2 := by
    simpa using matrixKruskalRank_eq_card_iff_linearIndependent.mpr hA_li
  have hA_rank : A.rank = 2 :=
    le_antisymm (by simpa using A.rank_le_card_width)
      (hA_kr.symm.trans_le (matrixKruskalRank_le_rank A))
  have hA₂_ext : ∀ j : Fin 2, A₂.col (Fin.castAdd 1 j) = A.col j := fun j ↦ by
    fin_cases j <;> rfl
  have hA₂_col02 : A₂.col 0 = A₂.col 2 := rfl
  have hA₂_rank : A₂.rank = 2 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.rank_eq_finrank_span_cols]
      have hspan : Set.range A₂.col = Set.range A.col := by
        ext v; simp only [Set.mem_range]
        refine ⟨?_, fun ⟨j, hj⟩ ↦ ⟨Fin.castAdd 1 j, by rwa [hA₂_ext]⟩⟩
        rintro ⟨i, rfl⟩; fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]
      rw [hspan, ← Matrix.rank_eq_finrank_span_cols, hA_rank]
    · calc 2 = A.rank := hA_rank.symm
        _ = (A₂.submatrix id (Fin.castAdd 1)).rank := by
            congr 1; ext i j; exact (congr_fun (hA₂_ext j) i).symm
        _ ≤ A₂.rank := Matrix.rank_submatrix_le A₂ id (Fin.castAdd 1)
  have hA₂_kr1 : 1 ≤ matrixKruskalRank A₂ := by
    rw [one_le_matrixKruskalRank_iff]
    intro j hzero; fin_cases j
    · exact one_ne_zero (congr_fun hzero 0)
    · exact one_ne_zero (congr_fun hzero 1)
    · exact one_ne_zero (congr_fun hzero 0)
  have hA₂_not2 : ¬ 2 ≤ matrixKruskalRank A₂ := by
    rw [matrixKruskalRank_def,
      Module.two_le_kruskalRank_iff (by decide : 2 ≤ Fintype.card (Fin 3))]
    rintro ⟨_, hncol⟩
    exact hncol 0 2 (by decide) (hA₂_col02 ▸ Submodule.mem_span_singleton_self (A₂.col 2))
  refine ⟨A, A₁, A₂, hA_rank, hA_kr, fun _ ↦ rfl, by omega, hA₂_ext, hA₂_rank, by omega,
    hA₂_col02⟩

/-- Left multiplication by a nonsingular matrix preserves matrix rank. -/
theorem rank_mul_of_isUnit_left {m n R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    [Fintype n] {P : Matrix m m R} (hP : IsUnit P) (A : Matrix m n R) :
    (P * A).rank = A.rank :=
  Matrix.rank_mul_eq_right_of_isUnit_det P A ((Matrix.isUnit_iff_isUnit_det P).mp hP)

/-- Left multiplication by a nonsingular matrix preserves the matrix Kruskal rank (`k`-rank). -/
theorem matrixKruskalRank_mul_of_isUnit_left {m n K : Type*} [Field K]
    [Fintype m] [DecidableEq m] [Fintype n] {P : Matrix m m K} (hP : IsUnit P) (A : Matrix m n K) :
    matrixKruskalRank (P * A) = matrixKruskalRank A := by
  have hcol : (P * A).col = P.mulVecLin ∘ A.col := by
    ext j i; simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [matrixKruskalRank_def, matrixKruskalRank_def, hcol]
  exact Module.kruskalRank_comp_of_injective (Matrix.mulVec_injective_of_isUnit hP) A.col

/-- Left multiplication by a nonsingular matrix simultaneously preserves both the rank and the
Kruskal rank (`k`-rank) of a matrix. -/
theorem rank_and_matrixKruskalRank_mul_of_isUnit_left {m n K : Type*} [Field K]
    [Fintype m] [DecidableEq m] [Fintype n] {P : Matrix m m K} (hP : IsUnit P) (A : Matrix m n K) :
    (P * A).rank = A.rank ∧ matrixKruskalRank (P * A) = matrixKruskalRank A :=
  ⟨rank_mul_of_isUnit_left hP A, matrixKruskalRank_mul_of_isUnit_left hP A⟩

/-! ### 6. Rank and Kruskal Rank of Khatri–Rao Products (Theorems 3 & 4) -/

/-- Extracting the rows `i ↦ (i, i₀)` from `khatriRao A B` rescales the columns of `A` by row `i₀`
of `B`: `(khatriRao A B).submatrix (fun i ↦ (i, i₀)) id = A * diagonal (B i₀)`. -/
theorem submatrix_khatriRao_row_eq_mul_diagonal {ι μ κ R : Type*} [CommSemiring R]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ R) (B : Matrix μ κ R) (i₀ : μ) :
    (khatriRao A B).submatrix (fun i ↦ (i, i₀)) id = A * diagonal (B i₀) := by
  ext i k; simp [Matrix.mul_diagonal]

/-- Extracting the rows `j ↦ (i₀, j)` from `khatriRao A B` rescales the columns of `B` by row `i₀`
of `A`: `(khatriRao A B).submatrix (fun j ↦ (i₀, j)) id = B * diagonal (A i₀)`. -/
theorem submatrix_khatriRao_row_left_eq_mul_diagonal {ι μ κ R : Type*} [CommSemiring R]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ R) (B : Matrix μ κ R) (i₀ : ι) :
    (khatriRao A B).submatrix (fun j ↦ (i₀, j)) id = B * diagonal (A i₀) := by
  ext j k; simp [Matrix.mul_diagonal, mul_comm]

/-- If `B` has a row `i₀` with all nonzero entries, then `A.rank ≤ (khatriRao A B).rank`. -/
theorem rank_le_rank_khatriRao_of_row_ne_zero {ι μ κ K : Type*} [Field K] [Fintype κ]
    (A : Matrix ι κ K) (B : Matrix μ κ K) (i₀ : μ) (hi₀ : ∀ k : κ, B i₀ k ≠ 0) :
    A.rank ≤ (khatriRao A B).rank := by
  classical
  have hdet : IsUnit (diagonal (B i₀)).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun k _ ↦ hi₀ k
  calc A.rank
      = (A * diagonal (B i₀)).rank :=
          (Matrix.rank_mul_eq_left_of_isUnit_det (diagonal (B i₀)) A hdet).symm
    _ = ((khatriRao A B).submatrix (fun i ↦ (i, i₀)) id).rank := by
          rw [submatrix_khatriRao_row_eq_mul_diagonal]
    _ ≤ (khatriRao A B).rank :=
          Matrix.rank_submatrix_le (khatriRao A B) (fun i ↦ (i, i₀)) id

/-- Over an infinite field `K`, if every column of `A : Matrix m n K` is nonzero, there exists a
row combination `v : m → K` such that every entry of `v ᵥ* A` is nonzero. -/
theorem exists_vecMul_ne_zero_of_col_ne_zero {m n K : Type*} [Field K] [Infinite K]
    [Fintype m] [Finite n] {A : Matrix m n K} (hA : ∀ j : n, A.col j ≠ 0) :
    ∃ v : m → K, ∀ j : n, (v ᵥ* A) j ≠ 0 := by
  classical
  let f : n → (m → K) →ₗ[K] K := fun j ↦
    { toFun := fun v : m → K ↦ (v ᵥ* A) j
      map_add' := fun u v ↦ by simp [add_vecMul]
      map_smul' := fun c v ↦ by simp [smul_vecMul, smul_eq_mul] }
  let H : n → Submodule K (m → K) := fun j ↦ LinearMap.ker (f j)
  have hH : ∀ j : n, H j ≠ ⊤ := fun j htop ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hA j)
    have hmem : Pi.single i (1 : K) ∈ H j := htop.symm ▸ Submodule.mem_top
    have hval : (Pi.single i (1 : K) ᵥ* A) j = 0 := LinearMap.mem_ker.mp hmem
    simp only [vecMul, single_dotProduct, one_mul] at hval
    exact hi hval
  exact Submodule.exists_forall_notMem_of_forall_ne_top H hH

/-- Over an infinite field `K`, if every column of `A : Matrix m n K` is nonzero
(with `[Nonempty n]`), there exist a nonsingular matrix `P : Matrix m m K` (`IsUnit P`) and a row
index `i₀ : m` such that row `i₀` of `P * A` has all nonzero entries (`∀ j, (P * A) i₀ j ≠ 0`). -/
theorem exists_isUnit_mul_row_ne_zero_of_col_ne_zero {m n K : Type*} [Field K] [Infinite K]
    [Fintype m] [DecidableEq m] [Finite n] [Nonempty n] {A : Matrix m n K}
    (hA : ∀ j : n, A.col j ≠ 0) :
    ∃ (P : Matrix m m K) (i₀ : m), IsUnit P ∧ ∀ j : n, (P * A) i₀ j ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_vecMul_ne_zero_of_col_ne_zero hA
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h1 := hv (Classical.arbitrary n); simp [h0] at h1
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  let P : Matrix m m K := Matrix.of fun i j ↦
    if i = i₀ then v j else if i = j then 1 else 0
  let Q : Matrix m m K := Matrix.of fun i j ↦
    if i = i₀ then (if j = i₀ then (v i₀)⁻¹ else -(v i₀)⁻¹ * v j) else if i = j then 1 else 0
  have hQP : Q * P = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, P, Q, Matrix.of_apply]
    by_cases hi : i = i₀
    · subst hi
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      by_cases hj : j = i
      · subst hj
        have hsum0 : ∑ x ∈ Finset.univ.erase j,
            (if x = j then (v j)⁻¹ else -(v j)⁻¹ * v x) *
              (if x = j then v j else if x = j then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          simp [Finset.ne_of_mem_erase hk]
        rw [hsum0, inv_mul_cancel₀ hi₀, add_zero]; simp only [↓reduceIte]
      · have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        rw [Finset.sum_eq_single j]
        · simp [hj, Ne.symm hj]
        · intro k hk hkj; simp [Finset.ne_of_mem_erase hk, hkj]
        · intro hnot; exact False.elim (hnot hj_mem)
    · rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro k _ hki; simp [hi, Ne.symm hki]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  have hP_unit : IsUnit P := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact IsUnit.of_mul_eq_one Q.det (by rw [mul_comm, ← Matrix.det_mul, hQP, Matrix.det_one])
  refine ⟨P, i₀, hP_unit, fun j ↦ ?_⟩
  have hrow : (P * A) i₀ j = (v ᵥ* A) j := by
    simp [Matrix.mul_apply, vecMul, dotProduct, P]
  rw [hrow]; exact hv j

/-- Over any field `K`, if `B : Matrix μ κ K` has no zero columns, then
`A.rank ≤ (khatriRao A B).rank`. -/
theorem rank_le_rank_khatriRao_left {ι μ κ K : Type*} [Field K] [Fintype κ]
    (A : Matrix ι κ K) {B : Matrix μ κ K} (hB : ∀ k : κ, B.col k ≠ 0) :
    A.rank ≤ (khatriRao A B).rank := by
  classical
  obtain ⟨b, hb_sub, _, hrange_span, hb_li⟩ :=
    exists_linearIndepOn_id_extension (linearIndepOn_empty K id)
      (Set.empty_subset (Set.range A.col))
  have hb_fin : b.Finite := (Set.finite_range A.col).subset hb_sub
  let : Fintype b := hb_fin.fintype
  let idx : b → κ := fun v ↦ Classical.choose (hb_sub v.2)
  have hidx : ∀ v : b, A.col (idx v) = v.1 := fun v ↦ Classical.choose_spec (hb_sub v.2)
  have hspan_eq : Submodule.span K (Set.range A.col) = Submodule.span K b :=
    le_antisymm (Submodule.span_le.mpr hrange_span) (Submodule.span_mono hb_sub)
  have hcard_eq : A.rank = Fintype.card b := by
    rw [Matrix.rank_eq_finrank_span_cols, hspan_eq, finrank_span_set_eq_card hb_li,
      Set.toFinset_card]
  have hkr_li : LinearIndependent K (fun v : b ↦ (khatriRao A B).col (idx v)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg v
    have hv : ∀ j : μ, ∑ u : b, (g u * B j (idx u)) • u.1 = 0 := fun j ↦ by
      ext i
      have hij := congr_fun hg (i, j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.col_apply, Matrix.khatriRao_apply] at hij ⊢
      refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans hij
      rw [← hidx u, Matrix.col_apply]
      ring
    have hcoeff : ∀ j : μ, ∀ u : b, g u * B j (idx u) = 0 := fun j ↦
      Fintype.linearIndependent_iff.mp hb_li.linearIndependent (fun u ↦ g u * B j (idx u)) (hv j)
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (hB (idx v))
    exact eq_zero_of_ne_zero_of_mul_right_eq_zero hj₀ (hcoeff j₀ v)
  have hfin_kr : Module.Finite K (Submodule.span K (Set.range (khatriRao A B).col)) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  have hsub_kr : Submodule.span K (Set.range fun v : b ↦ (khatriRao A B).col (idx v)) ≤
      Submodule.span K (Set.range (khatriRao A B).col) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨idx v, rfl⟩
  calc A.rank = Fintype.card b := hcard_eq
    _ = Module.finrank K (Submodule.span K (Set.range fun v : b ↦ (khatriRao A B).col (idx v))) :=
          (finrank_span_eq_card hkr_li).symm
    _ ≤ Module.finrank K (Submodule.span K (Set.range (khatriRao A B).col)) :=
          Submodule.finrank_mono hsub_kr
    _ = (khatriRao A B).rank := (Matrix.rank_eq_finrank_span_cols _).symm

/-- Over any field `K`, if `A : Matrix ι κ K` has no zero columns, then
`B.rank ≤ (khatriRao A B).rank`. -/
theorem rank_le_rank_khatriRao_right {ι μ κ K : Type*} [Field K] [Fintype κ]
    {A : Matrix ι κ K} (B : Matrix μ κ K) (hA : ∀ k : κ, A.col k ≠ 0) :
    B.rank ≤ (khatriRao A B).rank := by
  have hswap : khatriRao B A = (khatriRao A B).submatrix Prod.swap id := by
    ext ⟨j, i⟩ k; simp [Matrix.khatriRao_apply, mul_comm]
  exact (rank_le_rank_khatriRao_left B hA).trans (by
    rw [hswap]; exact Matrix.rank_submatrix_le _ _ _)

/-- **Rank lower bound for the Khatri–Rao product**: over any field `K`, if neither `A` nor `B` has
a zero column, then `max A.rank B.rank ≤ (khatriRao A B).rank`. -/
theorem max_rank_le_rank_khatriRao {ι μ κ K : Type*} [Field K] [Fintype κ]
    {A : Matrix ι κ K} {B : Matrix μ κ K}
    (hA : ∀ k : κ, A.col k ≠ 0) (hB : ∀ k : κ, B.col k ≠ 0) :
    max A.rank B.rank ≤ (khatriRao A B).rank :=
  max_le (rank_le_rank_khatriRao_left A hB) (rank_le_rank_khatriRao_right B hA)

/-- Concrete `2 × 2` real counterexample showing that the no-zero-column condition in the
Khatri–Rao rank lower bound cannot be omitted: for `A = 1` (`A.rank = 2`) and
`B = Matrix.of ![![1, 0], ![0, 0]]` (`B.rank = 1`), `(khatriRao A B).rank = 1 < max A.rank B.rank`.
-/
theorem exists_rank_khatriRao_lt_max_rank :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.rank = 2 ∧ B.rank = 1 ∧ (khatriRao A B).rank = 1 ∧
      (khatriRao A B).rank < max A.rank B.rank := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
  have hA : A.rank = 2 := by simp [A]
  have hB_le : B.rank ≤ 1 := by
    rw [Matrix.rank_le_iff_exists_eq_mul]
    refine ⟨Matrix.of ![![(1 : ℝ)], ![0]], Matrix.of ![![(1 : ℝ), 0]], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  have hB_ge : 1 ≤ B.rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩, ?_⟩
    rw [Matrix.det_fin_one]; change (1 : ℝ) ≠ 0; exact one_ne_zero
  have hB : B.rank = 1 := le_antisymm hB_le hB_ge
  have hKR_le : (khatriRao A B).rank ≤ 1 := by
    rw [Matrix.rank_le_iff_exists_eq_mul]
    refine ⟨Matrix.of fun im : Fin 2 × Fin 2 ↦ ![(if im = (0, 0) then (1 : ℝ) else 0)],
      Matrix.of ![![(1 : ℝ), 0]], ?_⟩
    ext ⟨i, m⟩ j
    fin_cases i <;> fin_cases m <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply]
  have hKR_ge : 1 ≤ (khatriRao A B).rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨⟨fun _ ↦ (0, 0), fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩, ?_⟩
    rw [Matrix.det_fin_one]; change (1 : ℝ) * 1 ≠ 0; simp
  have hKR : (khatriRao A B).rank = 1 := le_antisymm hKR_le hKR_ge
  exact ⟨A, B, hA, hB, hKR, by omega⟩

/-- Entrywise identity `(khatriRao A B *ᵥ c) (i, j) = (A * diagonal c * Bᵀ) i j`. -/
theorem khatriRao_mulVec_apply {ι μ κ R : Type*} [CommSemiring R] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ R) (B : Matrix μ κ R) (c : κ → R) (i : ι) (j : μ) :
    (khatriRao A B *ᵥ c) (i, j) = (A * diagonal c * Bᵀ) i j := by
  simp only [mulVec, dotProduct, khatriRao_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun k _ ↦ mul_right_comm (A i k) (B j k) (c k)

/-- A vector `c : κ → R` lies in the right kernel of `khatriRao A B` if and only if
`A * diagonal c * Bᵀ = 0`. -/
theorem khatriRao_mulVec_eq_zero_iff {ι μ κ R : Type*} [CommSemiring R] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ R) (B : Matrix μ κ R) (c : κ → R) :
    khatriRao A B *ᵥ c = 0 ↔ A * diagonal c * Bᵀ = 0 := by
  simp [funext_iff, Prod.forall, ← Matrix.ext_iff, khatriRao_mulVec_apply]

/-- If `khatriRao A B *ᵥ c = 0` for a vector `c : κ → K` with all nonzero entries (`∀ k, c k ≠ 0`),
then `A.rank + B.rank ≤ Fintype.card κ` by Sylvester's/Frobenius's rank inequality. -/
theorem rank_add_rank_le_card_of_khatriRao_mulVec_eq_zero {ι μ κ K : Type*} [Field K]
    [Finite μ] [Fintype κ] {A : Matrix ι κ K} {B : Matrix μ κ K} {c : κ → K}
    (hc : ∀ k : κ, c k ≠ 0) (hzero : khatriRao A B *ᵥ c = 0) :
    A.rank + B.rank ≤ Fintype.card κ := by
  classical
  have := Fintype.ofFinite μ
  have hmat : A * diagonal c * Bᵀ = 0 := (khatriRao_mulVec_eq_zero_iff A B c).mp hzero
  have hdet : IsUnit (diagonal c).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun k _ ↦ hc k
  have hArank : (A * diagonal c).rank = A.rank :=
    Matrix.rank_mul_eq_left_of_isUnit_det (diagonal c) A hdet
  have hSyl := Matrix.rank_add_rank_le_card_add_rank_mul (A * diagonal c) Bᵀ
  rw [hArank, Matrix.rank_transpose, hmat, Matrix.rank_zero, add_zero] at hSyl
  exact hSyl

/-- **Ten Berge's Kruskal-rank lower bound for the Khatri–Rao product**: over any field `K`, for
matrices `A : Matrix ι κ K` and `B : Matrix μ κ K` with no zero columns (`∀ k, A.col k ≠ 0` and
`∀ k, B.col k ≠ 0`),
`min (matrixKruskalRank A + matrixKruskalRank B - 1) (Fintype.card κ) ≤
  matrixKruskalRank (khatriRao A B)`. -/
theorem min_add_sub_one_le_matrixKruskalRank_khatriRao {ι μ κ K : Type*} [Field K]
    [Finite μ] [Fintype κ] {A : Matrix ι κ K} {B : Matrix μ κ K}
    (hA : ∀ k : κ, A.col k ≠ 0) (hB : ∀ k : κ, B.col k ≠ 0) :
    min (matrixKruskalRank A + matrixKruskalRank B - 1) (Fintype.card κ) ≤
      matrixKruskalRank (khatriRao A B) := by
  classical
  rw [le_matrixKruskalRank_iff]
  refine ⟨min_le_right _ _, fun S₀ hS₀ ↦ ?_⟩
  by_contra hdep
  rw [LinearIndepOn, Fintype.not_linearIndependent_iff] at hdep
  rcases hdep with ⟨g, hg_sum, s₀, hs₀⟩
  have : Nonempty κ := ⟨s₀.1⟩
  have hkA : 1 ≤ matrixKruskalRank A := one_le_matrixKruskalRank_iff.mpr hA
  have hkB : 1 ≤ matrixKruskalRank B := one_le_matrixKruskalRank_iff.mpr hB
  let c₀ : κ → K := fun k ↦ if h : k ∈ S₀ then g ⟨k, h⟩ else 0
  let S : Finset κ := S₀.filter fun k ↦ c₀ k ≠ 0
  have hS_sub : S ⊆ S₀ := Finset.filter_subset _ S₀
  have hS_le : S.card ≤ S₀.card := Finset.card_le_card hS_sub
  have hs₀_mem : s₀.1 ∈ S := by simp [S, c₀, hs₀]
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨s₀.1, hs₀_mem⟩
  let AS : Matrix ι S K := A.submatrix id Subtype.val
  let BS : Matrix μ S K := B.submatrix id Subtype.val
  let c : S → K := fun s ↦ c₀ s.1
  have hc_ne : ∀ s : S, c s ≠ 0 := fun s ↦ (Finset.mem_filter.mp s.2).2
  have hKR_zero : khatriRao AS BS *ᵥ c = 0 := by
    ext ij
    have hg_ij := congr_fun hg_sum ij
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, khatriRao_col,
      vecKronecker_apply, col_apply, ← khatriRao_apply] at hg_ij
    change ∑ s : S, khatriRao A B ij s.1 * c₀ s.1 = 0
    rw [Finset.sum_coe_sort S (fun k ↦ khatriRao A B ij k * c₀ k),
      Finset.sum_subset hS_sub (fun k hkS₀ hkS ↦ by
        have hc0 : c₀ k = 0 := by
          simpa only [S, Finset.mem_filter, hkS₀, true_and, not_not] using hkS
        rw [hc0, mul_zero]),
      ← Finset.sum_coe_sort S₀ (fun k ↦ khatriRao A B ij k * c₀ k), ← hg_ij]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hcs : c₀ s.1 = g s := by simp only [c₀, s.2, ↓reduceDIte]; rfl
    rw [hcs, mul_comm]
  have hrank_le : AS.rank + BS.rank ≤ S.card := by
    simpa only [Fintype.card_coe] using
      rank_add_rank_le_card_of_khatriRao_mulVec_eq_zero hc_ne hKR_zero
  have hAS_ge : min (matrixKruskalRank A) S.card ≤ AS.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hrange : Set.range AS.col = A.col '' (S : Set κ) := by
      ext v; simp only [Set.mem_range, Subtype.exists, Set.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
    rw [hrange]
    exact Module.min_kruskalRank_card_le_finrank_span A.col S
  have hBS_ge : min (matrixKruskalRank B) S.card ≤ BS.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hrange : Set.range BS.col = B.col '' (S : Set κ) := by
      ext v; simp only [Set.mem_range, Subtype.exists, Set.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
    rw [hrange]
    exact Module.min_kruskalRank_card_le_finrank_span B.col S
  omega

/-- Variant of Ten Berge's Kruskal-rank lower bound stated in terms of `1 ≤ matrixKruskalRank A`
and `1 ≤ matrixKruskalRank B`. -/
theorem min_add_sub_one_le_matrixKruskalRank_khatriRao_of_one_le {ι μ κ K : Type*} [Field K]
    [Finite μ] [Fintype κ] {A : Matrix ι κ K} {B : Matrix μ κ K}
    (hA : 1 ≤ matrixKruskalRank A) (hB : 1 ≤ matrixKruskalRank B) :
    min (matrixKruskalRank A + matrixKruskalRank B - 1) (Fintype.card κ) ≤
      matrixKruskalRank (khatriRao A B) := by
  have hcard : 1 ≤ Fintype.card κ := hA.trans (matrixKruskalRank_le_card A)
  have : Nonempty κ := Fintype.card_pos_iff.mp hcard
  exact min_add_sub_one_le_matrixKruskalRank_khatriRao
    (one_le_matrixKruskalRank_iff.mp hA) (one_le_matrixKruskalRank_iff.mp hB)

/-- Concrete `2 × 2` real counterexample showing that the no-zero-column condition in Ten Berge's
Khatri–Rao Kruskal-rank bound cannot be omitted: for `A = 1` (`matrixKruskalRank A = 2`) and
`B = Matrix.of ![![1, 0], ![0, 0]]` (`B.rank = 1`, `matrixKruskalRank B = 0`),
`matrixKruskalRank (khatriRao A B) = 0 < 1 =
  min (matrixKruskalRank A + matrixKruskalRank B - 1) 2`. -/
theorem exists_matrixKruskalRank_khatriRao_lt_min :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      matrixKruskalRank A = 2 ∧ B.rank = 1 ∧ matrixKruskalRank B = 0 ∧
      matrixKruskalRank (khatriRao A B) = 0 ∧
      matrixKruskalRank (khatriRao A B) <
        min (matrixKruskalRank A + matrixKruskalRank B - 1) (Fintype.card (Fin 2)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
  have hA_li : LinearIndependent ℝ A.col :=
    Matrix.linearIndependent_col_iff_isUnit.mpr isUnit_one
  have hA_kr : matrixKruskalRank A = 2 := by
    simpa using matrixKruskalRank_eq_card_iff_linearIndependent.mpr hA_li
  have hB_le : B.rank ≤ 1 := by
    rw [Matrix.rank_le_iff_exists_eq_mul]
    refine ⟨Matrix.of ![![(1 : ℝ)], ![0]], Matrix.of ![![(1 : ℝ), 0]], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  have hB_ge : 1 ≤ B.rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩, ?_⟩
    rw [Matrix.det_fin_one]; change (1 : ℝ) ≠ 0; exact one_ne_zero
  have hB_rank : B.rank = 1 := le_antisymm hB_le hB_ge
  have hB_col1 : B.col 1 = 0 := by ext i; fin_cases i <;> rfl
  have hB_kr : matrixKruskalRank B = 0 := by
    by_contra hpos
    have h1 : 1 ≤ matrixKruskalRank B := Nat.pos_iff_ne_zero.mpr hpos
    exact one_le_matrixKruskalRank_iff.mp h1 1 hB_col1
  have hKR_col1 : (khatriRao A B).col 1 = 0 := by
    ext ⟨i, m⟩; change A i 1 * B m 1 = 0
    rw [show B m 1 = 0 from congr_fun hB_col1 m, mul_zero]
  have hKR_kr : matrixKruskalRank (khatriRao A B) = 0 := by
    by_contra hpos
    have h1 : 1 ≤ matrixKruskalRank (khatriRao A B) := Nat.pos_iff_ne_zero.mpr hpos
    exact one_le_matrixKruskalRank_iff.mp h1 1 hKR_col1
  exact ⟨A, B, hA_kr, hB_rank, hB_kr, hKR_kr, by simp [hA_kr, hB_kr, hKR_kr]⟩

end Papers.arxiv_2408_05883
