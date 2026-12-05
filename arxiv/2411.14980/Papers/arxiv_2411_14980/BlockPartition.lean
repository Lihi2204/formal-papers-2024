module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús Gómez-Vilardebó, Burak Hasırcıoğlu,
   Deniz Gündüz, "Generalized Multivariate Polynomial Codes for Distributed Matrix-Matrix
   Multiplication", arXiv:2411.14980 (v1), https://arxiv.org/abs/2411.14980v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Matrix Partitioning and Coded Computing Overheads

This module formalizes the block-partitioned distributed matrix-matrix multiplication model,
single-server versus coded computation and communication costs, and relative complexity,
download, and upload overheads from `arXiv:2411.14980v1` under standard Lean axioms.

Given partition counts `p₀, p₁, p₂` and block dimensions `m₀, m₁, m₂`, we index block coordinates
via `finProdFinEquiv : Fin p × Fin m ≃ Fin (p * m)`, prove the block matrix multiplication
decomposition into `K = p₀ * p₁ * p₂` block products, and derive the exact algebraic identities
relating relative computation complexity, download, and upload communication overheads.

## Main declarations

- `Papers.arxiv_2411_14980.blockOfMatrix₀`, `Papers.arxiv_2411_14980.matrixOfBlocks₀`:
  extraction and inverse assembly of the `p₀ × p₁` blocks of `M₀`.
- `Papers.arxiv_2411_14980.blockOfMatrix₁`, `Papers.arxiv_2411_14980.matrixOfBlocks₁`:
  extraction and inverse assembly of the `p₁ × p₂` blocks of `M₁`.
- `Papers.arxiv_2411_14980.blockOfProdMatrix`, `Papers.arxiv_2411_14980.matrixOfProdBlocks`:
  extraction and inverse assembly of the `p₀ × p₂` blocks of `M = M₀ * M₁`.
- `Papers.arxiv_2411_14980.blockOfProdMatrix_mul`,
  `Papers.arxiv_2411_14980.mul_eq_matrixOfProdBlocks`: block decomposition of `M₀ * M₁`.
- `Papers.arxiv_2411_14980.partitionLevel`: total block-product count `K = p₀ * p₁ * p₂`.
- `Papers.arxiv_2411_14980.singleServerMulCost`, `Papers.arxiv_2411_14980.codedMulCost`,
  `Papers.arxiv_2411_14980.complexityOverhead`,
  `Papers.arxiv_2411_14980.complexityOverhead_eq`: multiplication costs and overhead `δ`.
- `Papers.arxiv_2411_14980.singleServerDownloadCost`,
  `Papers.arxiv_2411_14980.codedDownloadCost`, `Papers.arxiv_2411_14980.downloadOverhead`,
  `Papers.arxiv_2411_14980.downloadOverhead_eq`: download costs and `δ_d = (p₁ - 1) + p₁ * δ`.
- `Papers.arxiv_2411_14980.singleServerUploadCost₀`,
  `Papers.arxiv_2411_14980.codedUploadCost₀`, `Papers.arxiv_2411_14980.uploadOverhead₀`,
  `Papers.arxiv_2411_14980.uploadOverhead₀_eq`: upload costs and `δ_{u,0}` for `M₀`.
- `Papers.arxiv_2411_14980.singleServerUploadCost₁`,
  `Papers.arxiv_2411_14980.codedUploadCost₁`, `Papers.arxiv_2411_14980.uploadOverhead₁`,
  `Papers.arxiv_2411_14980.uploadOverhead₁_eq`: upload costs and `δ_{u,1}` for `M₁`.
- `Papers.arxiv_2411_14980.erratum_eq1_missing_subscript`,
  `Papers.arxiv_2411_14980.erratum_eq2_repeated_denominator`,
  `Papers.arxiv_2411_14980.erratum_eq5_R0_instead_of_R1`: compiling counterexamples for the
  three Section II typographical discrepancies.

## Source correspondence

- Block matrix partitioning and Eq. (1) (`eq:matrix result`, Section II, lines 190–228):
  `blockOfMatrix₀`, `blockOfMatrix₀_def`, `blockOfMatrix₁`, `blockOfMatrix₁_def`,
  `blockOfProdMatrix`, `blockOfProdMatrix_def`, `matrixOfBlocks₀`, `matrixOfBlocks₀_def`,
  `matrixOfBlocks₁`, `matrixOfBlocks₁_def`, `matrixOfProdBlocks`, `matrixOfProdBlocks_def`,
  `blockOfProdMatrix_mul`, `mul_eq_matrixOfProdBlocks`, `partitionLevel`, `partitionLevel_def`.
- Single-server and coded multiplication complexity and Eq. (2) (`eq:overhead_complexity`,
  Section II, lines 338–355): `singleServerMulCost`, `singleServerMulCost_def`, `codedMulCost`,
  `codedMulCost_def`, `complexityOverhead`, `complexityOverhead_def`, `codedMulCost_eq`,
  `complexityOverhead_eq`.
- Download communication costs and Eq. (3) (`eq:downcost2`, Section II, lines 365–380):
  `singleServerDownloadCost`, `singleServerDownloadCost_def`, `codedDownloadCost`,
  `codedDownloadCost_def`, `downloadOverhead`, `downloadOverhead_def`, `codedDownloadCost_eq`,
  `downloadOverhead_eq_cost_ratio`, `downloadOverhead_eq`.
- Upload communication costs and Eqs. (4)–(5) (`eq:up0oh2`, `eq:up1oh2`, Section II,
  lines 389–433): `singleServerUploadCost₀`, `singleServerUploadCost₀_def`, `codedUploadCost₀`,
  `codedUploadCost₀_def`, `uploadOverhead₀`, `uploadOverhead₀_def`, `codedUploadCost₀_eq`,
  `uploadOverhead₀_eq_cost_ratio`, `uploadOverhead₀_eq`, `singleServerUploadCost₁`,
  `singleServerUploadCost₁_def`, `codedUploadCost₁`, `codedUploadCost₁_def`, `uploadOverhead₁`,
  `uploadOverhead₁_def`, `codedUploadCost₁_eq`, `uploadOverhead₁_eq_cost_ratio`,
  `uploadOverhead₁_eq`.

## Formalization Notes

- Section II, line 220 (following Eq. (1)): the summand omits the `0` subscript on the left
  factor, writing `M^{n₀,n₁} M₁^{n₁,n₂}` instead of `M₀^{n₀,n₁} M₁^{n₁,n₂}` (cf. lines 225, 472);
  `blockOfProdMatrix_mul` uses `blockOfMatrix₀ M₀ n₀ n₁`, and `erratum_eq1_missing_subscript`
  refutes the unsubscripted formula on concrete `4 × 4` rational matrices.
- Section II, lines 349 and 351 (preceding Eq. (2)): the per-subtask multiplication count writes
  `(r₀ / p₀)(r₁ / p₁)(r₂ / p₁)` with denominator `p₁` repeated instead of
  `(r₀ / p₀)(r₁ / p₁)(r₂ / p₂)` (needed for `C^CC / C^SS - 1 = R_th / K - 1` with `K = p₀ p₁ p₂`);
  `codedMulCost` uses `Rth * m₀ * m₁ * m₂` where `r₂ = p₂ * m₂`, and
  `erratum_eq2_repeated_denominator` refutes the repeated-`p₁` formula at `(2, 2, 3)`.
- Section II, Eq. (5) (`eq:up1oh2`, line 430): the right-hand side writes `R₀` in the numerator
  (`p₀ (R₀ / R_th)(δ + 1) - 1`) instead of `R₁` (`p₀ (R₁ / R_th)(δ + 1) - 1`), a copy typo from
  Eq. (4) (cf. lines 487, 564, 573, 637, 645); `uploadOverhead₁_eq` proves the identity with `R₁`,
  and `erratum_eq5_R0_instead_of_R1` refutes the `R₀` formula at `(2, 2, 2)` with `R₀ = 10, R₁ = 5`.
-/

public section

namespace Papers.arxiv_2411_14980

/-! ### Block Partitioning of Input and Product Matrices -/

section BlockPartition

variable {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ} {R : Type*}

/-- Extract the `(b₀, b₁)`-block of size `m₀ × m₁` from a `(p₀ * m₀) × (p₁ * m₁)` matrix `M₀`. -/
def blockOfMatrix₀ (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (b₀ : Fin p₀) (b₁ : Fin p₁) : Matrix (Fin m₀) (Fin m₁) R :=
  Matrix.of fun i j ↦ M₀ (finProdFinEquiv (b₀, i)) (finProdFinEquiv (b₁, j))

theorem blockOfMatrix₀_def (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (b₀ : Fin p₀) (b₁ : Fin p₁) : blockOfMatrix₀ M₀ b₀ b₁ =
      Matrix.of fun i j ↦ M₀ (finProdFinEquiv (b₀, i)) (finProdFinEquiv (b₁, j)) := by rfl

@[simp] theorem blockOfMatrix₀_apply (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (b₀ : Fin p₀) (b₁ : Fin p₁) (i : Fin m₀) (j : Fin m₁) :
    blockOfMatrix₀ M₀ b₀ b₁ i j = M₀ (finProdFinEquiv (b₀, i)) (finProdFinEquiv (b₁, j)) := by rfl

/-- Extract the `(b₁, b₂)`-block of size `m₁ × m₂` from a `(p₁ * m₁) × (p₂ * m₂)` matrix `M₁`. -/
def blockOfMatrix₁ (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R)
    (b₁ : Fin p₁) (b₂ : Fin p₂) : Matrix (Fin m₁) (Fin m₂) R :=
  Matrix.of fun i j ↦ M₁ (finProdFinEquiv (b₁, i)) (finProdFinEquiv (b₂, j))

theorem blockOfMatrix₁_def (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R)
    (b₁ : Fin p₁) (b₂ : Fin p₂) : blockOfMatrix₁ M₁ b₁ b₂ =
      Matrix.of fun i j ↦ M₁ (finProdFinEquiv (b₁, i)) (finProdFinEquiv (b₂, j)) := by rfl

@[simp] theorem blockOfMatrix₁_apply (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R)
    (b₁ : Fin p₁) (b₂ : Fin p₂) (i : Fin m₁) (j : Fin m₂) :
    blockOfMatrix₁ M₁ b₁ b₂ i j = M₁ (finProdFinEquiv (b₁, i)) (finProdFinEquiv (b₂, j)) := by rfl

/-- Extract the `(n₀, n₂)`-block of size `m₀ × m₂` from a `(p₀ * m₀) × (p₂ * m₂)` matrix `M`. -/
def blockOfProdMatrix (M : Matrix (Fin (p₀ * m₀)) (Fin (p₂ * m₂)) R)
    (n₀ : Fin p₀) (n₂ : Fin p₂) : Matrix (Fin m₀) (Fin m₂) R :=
  Matrix.of fun i j ↦ M (finProdFinEquiv (n₀, i)) (finProdFinEquiv (n₂, j))

theorem blockOfProdMatrix_def (M : Matrix (Fin (p₀ * m₀)) (Fin (p₂ * m₂)) R)
    (n₀ : Fin p₀) (n₂ : Fin p₂) : blockOfProdMatrix M n₀ n₂ =
      Matrix.of fun i j ↦ M (finProdFinEquiv (n₀, i)) (finProdFinEquiv (n₂, j)) := by rfl

@[simp] theorem blockOfProdMatrix_apply (M : Matrix (Fin (p₀ * m₀)) (Fin (p₂ * m₂)) R)
    (n₀ : Fin p₀) (n₂ : Fin p₂) (i : Fin m₀) (j : Fin m₂) :
    blockOfProdMatrix M n₀ n₂ i j =
      M (finProdFinEquiv (n₀, i)) (finProdFinEquiv (n₂, j)) := by rfl

/-- Assemble a `(p₀ * m₀) × (p₁ * m₁)` matrix from a `p₀ × p₁` grid of `m₀ × m₁` blocks. -/
def matrixOfBlocks₀ (B : Fin p₀ → Fin p₁ → Matrix (Fin m₀) (Fin m₁) R) :
    Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R :=
  Matrix.of fun r c ↦ B (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1
    (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2

theorem matrixOfBlocks₀_def (B : Fin p₀ → Fin p₁ → Matrix (Fin m₀) (Fin m₁) R) :
    matrixOfBlocks₀ B = Matrix.of fun r c ↦ B (finProdFinEquiv.symm r).1
      (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2 := by rfl

@[simp] theorem matrixOfBlocks₀_apply (B : Fin p₀ → Fin p₁ → Matrix (Fin m₀) (Fin m₁) R)
    (r : Fin (p₀ * m₀)) (c : Fin (p₁ * m₁)) : matrixOfBlocks₀ B r c =
      B (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1
        (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2 := by rfl

/-- Assemble a `(p₁ * m₁) × (p₂ * m₂)` matrix from a `p₁ × p₂` grid of `m₁ × m₂` blocks. -/
def matrixOfBlocks₁ (B : Fin p₁ → Fin p₂ → Matrix (Fin m₁) (Fin m₂) R) :
    Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R :=
  Matrix.of fun r c ↦ B (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1
    (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2

theorem matrixOfBlocks₁_def (B : Fin p₁ → Fin p₂ → Matrix (Fin m₁) (Fin m₂) R) :
    matrixOfBlocks₁ B = Matrix.of fun r c ↦ B (finProdFinEquiv.symm r).1
      (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2 := by rfl

@[simp] theorem matrixOfBlocks₁_apply (B : Fin p₁ → Fin p₂ → Matrix (Fin m₁) (Fin m₂) R)
    (r : Fin (p₁ * m₁)) (c : Fin (p₂ * m₂)) : matrixOfBlocks₁ B r c =
      B (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1
        (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2 := by rfl

/-- Assemble a `(p₀ * m₀) × (p₂ * m₂)` matrix from a `p₀ × p₂` grid of `m₀ × m₂` blocks. -/
def matrixOfProdBlocks (B : Fin p₀ → Fin p₂ → Matrix (Fin m₀) (Fin m₂) R) :
    Matrix (Fin (p₀ * m₀)) (Fin (p₂ * m₂)) R :=
  Matrix.of fun r c ↦ B (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1
    (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2

theorem matrixOfProdBlocks_def (B : Fin p₀ → Fin p₂ → Matrix (Fin m₀) (Fin m₂) R) :
    matrixOfProdBlocks B = Matrix.of fun r c ↦ B (finProdFinEquiv.symm r).1
      (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2 := by rfl

@[simp] theorem matrixOfProdBlocks_apply (B : Fin p₀ → Fin p₂ → Matrix (Fin m₀) (Fin m₂) R)
    (r : Fin (p₀ * m₀)) (c : Fin (p₂ * m₂)) : matrixOfProdBlocks B r c =
      B (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1
        (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2 := by rfl

@[simp]
theorem blockOfMatrix₀_matrixOfBlocks₀ (B : Fin p₀ → Fin p₁ → Matrix (Fin m₀) (Fin m₁) R)
    (b₀ : Fin p₀) (b₁ : Fin p₁) : blockOfMatrix₀ (matrixOfBlocks₀ B) b₀ b₁ = B b₀ b₁ := by
  ext i j; simp

@[simp]
theorem matrixOfBlocks₀_blockOfMatrix₀ (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) :
    matrixOfBlocks₀ (blockOfMatrix₀ M₀) = M₀ := by
  ext r c
  rw [matrixOfBlocks₀_apply, blockOfMatrix₀_apply, Prod.mk.eta, Prod.mk.eta,
    finProdFinEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply]

@[simp]
theorem blockOfMatrix₁_matrixOfBlocks₁ (B : Fin p₁ → Fin p₂ → Matrix (Fin m₁) (Fin m₂) R)
    (b₁ : Fin p₁) (b₂ : Fin p₂) : blockOfMatrix₁ (matrixOfBlocks₁ B) b₁ b₂ = B b₁ b₂ := by
  ext i j; simp

@[simp]
theorem matrixOfBlocks₁_blockOfMatrix₁ (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    matrixOfBlocks₁ (blockOfMatrix₁ M₁) = M₁ := by
  ext r c
  rw [matrixOfBlocks₁_apply, blockOfMatrix₁_apply, Prod.mk.eta, Prod.mk.eta,
    finProdFinEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply]

@[simp]
theorem blockOfProdMatrix_matrixOfProdBlocks (B : Fin p₀ → Fin p₂ → Matrix (Fin m₀) (Fin m₂) R)
    (n₀ : Fin p₀) (n₂ : Fin p₂) : blockOfProdMatrix (matrixOfProdBlocks B) n₀ n₂ = B n₀ n₂ := by
  ext i j; simp

@[simp]
theorem matrixOfProdBlocks_blockOfProdMatrix (M : Matrix (Fin (p₀ * m₀)) (Fin (p₂ * m₂)) R) :
    matrixOfProdBlocks (blockOfProdMatrix M) = M := by
  ext r c
  rw [matrixOfProdBlocks_apply, blockOfProdMatrix_apply, Prod.mk.eta, Prod.mk.eta,
    finProdFinEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply]

/-- Two `(p₀ * m₀) × (p₁ * m₁)` matrices agree whenever all of their `p₀ × p₁` blocks agree. -/
theorem ext_blocks₀ {M₀ N₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R}
    (h : ∀ b₀ b₁, blockOfMatrix₀ M₀ b₀ b₁ = blockOfMatrix₀ N₀ b₀ b₁) : M₀ = N₀ := by
  rw [← matrixOfBlocks₀_blockOfMatrix₀ M₀, ← matrixOfBlocks₀_blockOfMatrix₀ N₀]
  congr 1; funext b₀ b₁; exact h b₀ b₁

/-- Two `(p₁ * m₁) × (p₂ * m₂)` matrices agree whenever all of their `p₁ × p₂` blocks agree. -/
theorem ext_blocks₁ {M₁ N₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R}
    (h : ∀ b₁ b₂, blockOfMatrix₁ M₁ b₁ b₂ = blockOfMatrix₁ N₁ b₁ b₂) : M₁ = N₁ := by
  rw [← matrixOfBlocks₁_blockOfMatrix₁ M₁, ← matrixOfBlocks₁_blockOfMatrix₁ N₁]
  congr 1; funext b₁ b₂; exact h b₁ b₂

/-- Two `(p₀ * m₀) × (p₂ * m₂)` matrices agree whenever all of their `p₀ × p₂` blocks agree. -/
theorem ext_prodBlocks {M N : Matrix (Fin (p₀ * m₀)) (Fin (p₂ * m₂)) R}
    (h : ∀ n₀ n₂, blockOfProdMatrix M n₀ n₂ = blockOfProdMatrix N n₀ n₂) : M = N := by
  rw [← matrixOfProdBlocks_blockOfProdMatrix M, ← matrixOfProdBlocks_blockOfProdMatrix N]
  congr 1; funext n₀ n₂; exact h n₀ n₂

/-! ### Block Matrix Multiplication Identity -/

/-- Each `(n₀, n₂)`-block of the matrix product `M₀ * M₁` equals the sum over `n₁ : Fin p₁` of the
products of corresponding blocks `blockOfMatrix₀ M₀ n₀ n₁ * blockOfMatrix₁ M₁ n₁ n₂`. -/
theorem blockOfProdMatrix_mul [Semiring R]
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R)
    (n₀ : Fin p₀) (n₂ : Fin p₂) :
    blockOfProdMatrix (M₀ * M₁) n₀ n₂ =
      ∑ n₁ : Fin p₁, blockOfMatrix₀ M₀ n₀ n₁ * blockOfMatrix₁ M₁ n₁ n₂ := by
  ext i j
  rw [blockOfProdMatrix_apply, Matrix.mul_apply, Matrix.sum_apply,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [Matrix.mul_apply]

/-- Assembling the sums of `p₁` block matrix products recovers the full product `M₀ * M₁`. -/
theorem mul_eq_matrixOfProdBlocks [Semiring R]
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    M₀ * M₁ =
      matrixOfProdBlocks (fun n₀ n₂ ↦
        ∑ n₁ : Fin p₁, blockOfMatrix₀ M₀ n₀ n₁ * blockOfMatrix₁ M₁ n₁ n₂) := by
  apply ext_prodBlocks; intro n₀ n₂
  rw [blockOfProdMatrix_matrixOfProdBlocks, blockOfProdMatrix_mul]

end BlockPartition

/-! ### Partition Level and Coded Computing Overheads -/

/-- The partition level `K = p₀ * p₁ * p₂`, counting the total number of uncoded block matrix
multiplications required to compute `M₀ * M₁`. -/
def partitionLevel (p₀ p₁ p₂ : ℕ) : ℕ := p₀ * p₁ * p₂

theorem partitionLevel_def (p₀ p₁ p₂ : ℕ) : partitionLevel p₀ p₁ p₂ = p₀ * p₁ * p₂ := by rfl

@[simp] theorem partitionLevel_apply (p₀ p₁ p₂ : ℕ) :
    partitionLevel p₀ p₁ p₂ = p₀ * p₁ * p₂ := by rfl

/-- Element-wise multiplication count `C^SS = r₀ * r₁ * r₂` on a single server. -/
def singleServerMulCost (p₀ p₁ p₂ m₀ m₁ m₂ : ℕ) : ℕ := (p₀ * m₀) * (p₁ * m₁) * (p₂ * m₂)

theorem singleServerMulCost_def (p₀ p₁ p₂ m₀ m₁ m₂ : ℕ) :
    singleServerMulCost p₀ p₁ p₂ m₀ m₁ m₂ = (p₀ * m₀) * (p₁ * m₁) * (p₂ * m₂) := by rfl

@[simp] theorem singleServerMulCost_apply (p₀ p₁ p₂ m₀ m₁ m₂ : ℕ) :
    singleServerMulCost p₀ p₁ p₂ m₀ m₁ m₂ = (p₀ * m₀) * (p₁ * m₁) * (p₂ * m₂) := by rfl

/-- Element-wise multiplication count `C^CC = R_th * m₀ * m₁ * m₂` across `Rth` coded subtasks. -/
def codedMulCost (m₀ m₁ m₂ Rth : ℕ) : ℕ := Rth * m₀ * m₁ * m₂

theorem codedMulCost_def (m₀ m₁ m₂ Rth : ℕ) :
    codedMulCost m₀ m₁ m₂ Rth = Rth * m₀ * m₁ * m₂ := by rfl

@[simp] theorem codedMulCost_apply (m₀ m₁ m₂ Rth : ℕ) :
    codedMulCost m₀ m₁ m₂ Rth = Rth * m₀ * m₁ * m₂ := by rfl

/-- Relative computation complexity overhead `δ = R_th / K - 1`. -/
def complexityOverhead (p₀ p₁ p₂ Rth : ℕ) : ℚ :=
  (Rth : ℚ) / (partitionLevel p₀ p₁ p₂ : ℚ) - 1

theorem complexityOverhead_def (p₀ p₁ p₂ Rth : ℕ) :
    complexityOverhead p₀ p₁ p₂ Rth = (Rth : ℚ) / (partitionLevel p₀ p₁ p₂ : ℚ) - 1 := by rfl

@[simp] theorem complexityOverhead_apply (p₀ p₁ p₂ Rth : ℕ) :
    complexityOverhead p₀ p₁ p₂ Rth = (Rth : ℚ) / ((p₀ * p₁ * p₂ : ℕ) : ℚ) - 1 := by rfl

/-- Single-server download communication cost `C_d^SS = r₀ * r₂` measured in matrix entries. -/
def singleServerDownloadCost (p₀ p₂ m₀ m₂ : ℕ) : ℕ := (p₀ * m₀) * (p₂ * m₂)

theorem singleServerDownloadCost_def (p₀ p₂ m₀ m₂ : ℕ) :
    singleServerDownloadCost p₀ p₂ m₀ m₂ = (p₀ * m₀) * (p₂ * m₂) := by rfl

@[simp] theorem singleServerDownloadCost_apply (p₀ p₂ m₀ m₂ : ℕ) :
    singleServerDownloadCost p₀ p₂ m₀ m₂ = (p₀ * m₀) * (p₂ * m₂) := by rfl

/-- Coded download communication cost `C_d^CC = R_th * m₀ * m₂` for `Rth` coded block products. -/
def codedDownloadCost (m₀ m₂ Rth : ℕ) : ℕ := Rth * m₀ * m₂

theorem codedDownloadCost_def (m₀ m₂ Rth : ℕ) :
    codedDownloadCost m₀ m₂ Rth = Rth * m₀ * m₂ := by rfl

@[simp] theorem codedDownloadCost_apply (m₀ m₂ Rth : ℕ) :
    codedDownloadCost m₀ m₂ Rth = Rth * m₀ * m₂ := by rfl

/-- Relative download communication overhead `δ_d = R_th / (p₀ * p₂) - 1`. -/
def downloadOverhead (p₀ _p₁ p₂ Rth : ℕ) : ℚ := (Rth : ℚ) / ((p₀ * p₂ : ℕ) : ℚ) - 1

theorem downloadOverhead_def (p₀ p₁ p₂ Rth : ℕ) :
    downloadOverhead p₀ p₁ p₂ Rth = (Rth : ℚ) / ((p₀ * p₂ : ℕ) : ℚ) - 1 := by rfl

@[simp] theorem downloadOverhead_apply (p₀ p₁ p₂ Rth : ℕ) :
    downloadOverhead p₀ p₁ p₂ Rth = (Rth : ℚ) / ((p₀ * p₂ : ℕ) : ℚ) - 1 := by rfl

/-- Single-server upload communication cost `C_{U,0}^SS = r₀ * r₁` for matrix `M₀`. -/
def singleServerUploadCost₀ (p₀ p₁ m₀ m₁ : ℕ) : ℕ := (p₀ * m₀) * (p₁ * m₁)

theorem singleServerUploadCost₀_def (p₀ p₁ m₀ m₁ : ℕ) :
    singleServerUploadCost₀ p₀ p₁ m₀ m₁ = (p₀ * m₀) * (p₁ * m₁) := by rfl

@[simp] theorem singleServerUploadCost₀_apply (p₀ p₁ m₀ m₁ : ℕ) :
    singleServerUploadCost₀ p₀ p₁ m₀ m₁ = (p₀ * m₀) * (p₁ * m₁) := by rfl

/-- Coded upload communication cost `C_{u,0}^CC = R₀ * m₀ * m₁` for `R₀` coded blocks of `M₀`. -/
def codedUploadCost₀ (m₀ m₁ R₀ : ℕ) : ℕ := R₀ * m₀ * m₁

theorem codedUploadCost₀_def (m₀ m₁ R₀ : ℕ) :
    codedUploadCost₀ m₀ m₁ R₀ = R₀ * m₀ * m₁ := by rfl

@[simp] theorem codedUploadCost₀_apply (m₀ m₁ R₀ : ℕ) :
    codedUploadCost₀ m₀ m₁ R₀ = R₀ * m₀ * m₁ := by rfl

/-- Relative upload communication overhead `δ_{u,0} = R₀ / (p₀ * p₁) - 1` for matrix `M₀`. -/
def uploadOverhead₀ (p₀ p₁ _p₂ R₀ : ℕ) : ℚ := (R₀ : ℚ) / ((p₀ * p₁ : ℕ) : ℚ) - 1

theorem uploadOverhead₀_def (p₀ p₁ p₂ R₀ : ℕ) :
    uploadOverhead₀ p₀ p₁ p₂ R₀ = (R₀ : ℚ) / ((p₀ * p₁ : ℕ) : ℚ) - 1 := by rfl

@[simp] theorem uploadOverhead₀_apply (p₀ p₁ p₂ R₀ : ℕ) :
    uploadOverhead₀ p₀ p₁ p₂ R₀ = (R₀ : ℚ) / ((p₀ * p₁ : ℕ) : ℚ) - 1 := by rfl

/-- Single-server upload communication cost `C_{U,1}^SS = r₁ * r₂` for matrix `M₁`. -/
def singleServerUploadCost₁ (p₁ p₂ m₁ m₂ : ℕ) : ℕ := (p₁ * m₁) * (p₂ * m₂)

theorem singleServerUploadCost₁_def (p₁ p₂ m₁ m₂ : ℕ) :
    singleServerUploadCost₁ p₁ p₂ m₁ m₂ = (p₁ * m₁) * (p₂ * m₂) := by rfl

@[simp] theorem singleServerUploadCost₁_apply (p₁ p₂ m₁ m₂ : ℕ) :
    singleServerUploadCost₁ p₁ p₂ m₁ m₂ = (p₁ * m₁) * (p₂ * m₂) := by rfl

/-- Coded upload communication cost `C_{u,1}^CC = R₁ * m₁ * m₂` for `R₁` coded blocks of `M₁`. -/
def codedUploadCost₁ (m₁ m₂ R₁ : ℕ) : ℕ := R₁ * m₁ * m₂

theorem codedUploadCost₁_def (m₁ m₂ R₁ : ℕ) :
    codedUploadCost₁ m₁ m₂ R₁ = R₁ * m₁ * m₂ := by rfl

@[simp] theorem codedUploadCost₁_apply (m₁ m₂ R₁ : ℕ) :
    codedUploadCost₁ m₁ m₂ R₁ = R₁ * m₁ * m₂ := by rfl

/-- Relative upload communication overhead `δ_{u,1} = R₁ / (p₁ * p₂) - 1` for matrix `M₁`. -/
def uploadOverhead₁ (_p₀ p₁ p₂ R₁ : ℕ) : ℚ := (R₁ : ℚ) / ((p₁ * p₂ : ℕ) : ℚ) - 1

theorem uploadOverhead₁_def (p₀ p₁ p₂ R₁ : ℕ) :
    uploadOverhead₁ p₀ p₁ p₂ R₁ = (R₁ : ℚ) / ((p₁ * p₂ : ℕ) : ℚ) - 1 := by rfl

@[simp] theorem uploadOverhead₁_apply (p₀ p₁ p₂ R₁ : ℕ) :
    uploadOverhead₁ p₀ p₁ p₂ R₁ = (R₁ : ℚ) / ((p₁ * p₂ : ℕ) : ℚ) - 1 := by rfl

/-! ### Exact Overhead Identities -/

/-- Coded multiplication cost satisfies `C^CC = C^SS * (1 + δ)`. -/
theorem codedMulCost_eq {p₀ p₁ p₂ m₀ m₁ m₂ Rth : ℕ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    (codedMulCost m₀ m₁ m₂ Rth : ℚ) =
      (singleServerMulCost p₀ p₁ p₂ m₀ m₁ m₂ : ℚ) * (1 + complexityOverhead p₀ p₁ p₂ Rth) := by
  simp only [codedMulCost_apply, singleServerMulCost_apply, complexityOverhead_apply]
  push_cast; field_simp; ring

/-- For positive partition counts and block dimensions, the computation complexity overhead
`δ = R_th / K - 1` equals the relative multiplication cost increment `C^CC / C^SS - 1`. -/
theorem complexityOverhead_eq {p₀ p₁ p₂ m₀ m₁ m₂ Rth : ℕ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    complexityOverhead p₀ p₁ p₂ Rth =
      (codedMulCost m₀ m₁ m₂ Rth : ℚ) / (singleServerMulCost p₀ p₁ p₂ m₀ m₁ m₂ : ℚ) - 1 := by
  simp only [codedMulCost_apply, singleServerMulCost_apply, complexityOverhead_apply]
  push_cast; field_simp

/-- Coded download cost satisfies `C_d^CC = C_d^SS * (1 + δ_d)`. -/
theorem codedDownloadCost_eq {p₀ p₁ p₂ m₀ m₂ Rth : ℕ} (hp₀ : 0 < p₀) (hp₂ : 0 < p₂) :
    (codedDownloadCost m₀ m₂ Rth : ℚ) =
      (singleServerDownloadCost p₀ p₂ m₀ m₂ : ℚ) * (1 + downloadOverhead p₀ p₁ p₂ Rth) := by
  simp only [codedDownloadCost_apply, singleServerDownloadCost_apply, downloadOverhead_apply]
  push_cast; field_simp; ring

/-- For positive partition counts and block dimensions, `δ_d` equals `C_d^CC / C_d^SS - 1`. -/
theorem downloadOverhead_eq_cost_ratio {p₀ p₁ p₂ m₀ m₂ Rth : ℕ}
    (hp₀ : 0 < p₀) (hp₂ : 0 < p₂) (hm₀ : 0 < m₀) (hm₂ : 0 < m₂) :
    downloadOverhead p₀ p₁ p₂ Rth =
      (codedDownloadCost m₀ m₂ Rth : ℚ) / (singleServerDownloadCost p₀ p₂ m₀ m₂ : ℚ) - 1 := by
  simp only [codedDownloadCost_apply, singleServerDownloadCost_apply, downloadOverhead_apply]
  push_cast; field_simp

/-- The download communication overhead decomposes into `(p₁ - 1) + p₁ * δ`, separating the
inner-dimension partition penalty from the computation complexity overhead `δ`. -/
theorem downloadOverhead_eq {p₀ p₁ p₂ Rth : ℕ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    downloadOverhead p₀ p₁ p₂ Rth =
      ((p₁ : ℚ) - 1) + (p₁ : ℚ) * complexityOverhead p₀ p₁ p₂ Rth := by
  simp only [downloadOverhead_apply, complexityOverhead_apply]; push_cast; field_simp; ring

/-- Coded upload cost for `M₀` satisfies `C_{u,0}^CC = C_{U,0}^SS * (1 + δ_{u,0})`. -/
theorem codedUploadCost₀_eq {p₀ p₁ p₂ m₀ m₁ R₀ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) :
    (codedUploadCost₀ m₀ m₁ R₀ : ℚ) =
      (singleServerUploadCost₀ p₀ p₁ m₀ m₁ : ℚ) * (1 + uploadOverhead₀ p₀ p₁ p₂ R₀) := by
  simp only [codedUploadCost₀_apply, singleServerUploadCost₀_apply, uploadOverhead₀_apply]
  push_cast; field_simp; ring

/-- For positive partition counts and block dimensions, `δ_{u,0}` equals
`C_{u,0}^CC / C_{U,0}^SS - 1`. -/
theorem uploadOverhead₀_eq_cost_ratio {p₀ p₁ p₂ m₀ m₁ R₀ : ℕ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) :
    uploadOverhead₀ p₀ p₁ p₂ R₀ =
      (codedUploadCost₀ m₀ m₁ R₀ : ℚ) / (singleServerUploadCost₀ p₀ p₁ m₀ m₁ : ℚ) - 1 := by
  simp only [codedUploadCost₀_apply, singleServerUploadCost₀_apply, uploadOverhead₀_apply]
  push_cast; field_simp

/-- Expressing the upload communication overhead `δ_{u,0}` for `M₀` in terms of `p₂`, the upload
ratio `R₀ / R_th`, and the computation complexity overhead `δ`. -/
theorem uploadOverhead₀_eq {p₀ p₁ p₂ R₀ Rth : ℕ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hRth : 0 < Rth) :
    uploadOverhead₀ p₀ p₁ p₂ R₀ =
      (p₂ : ℚ) * ((R₀ : ℚ) / (Rth : ℚ)) * (complexityOverhead p₀ p₁ p₂ Rth + 1) - 1 := by
  simp only [uploadOverhead₀_apply, complexityOverhead_apply]; push_cast; field_simp; ring

/-- Coded upload cost for `M₁` satisfies `C_{u,1}^CC = C_{U,1}^SS * (1 + δ_{u,1})`. -/
theorem codedUploadCost₁_eq {p₀ p₁ p₂ m₁ m₂ R₁ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    (codedUploadCost₁ m₁ m₂ R₁ : ℚ) =
      (singleServerUploadCost₁ p₁ p₂ m₁ m₂ : ℚ) * (1 + uploadOverhead₁ p₀ p₁ p₂ R₁) := by
  simp only [codedUploadCost₁_apply, singleServerUploadCost₁_apply, uploadOverhead₁_apply]
  push_cast; field_simp; ring

/-- For positive partition counts and block dimensions, `δ_{u,1}` equals
`C_{u,1}^CC / C_{U,1}^SS - 1`. -/
theorem uploadOverhead₁_eq_cost_ratio {p₀ p₁ p₂ m₁ m₂ R₁ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    uploadOverhead₁ p₀ p₁ p₂ R₁ =
      (codedUploadCost₁ m₁ m₂ R₁ : ℚ) / (singleServerUploadCost₁ p₁ p₂ m₁ m₂ : ℚ) - 1 := by
  simp only [codedUploadCost₁_apply, singleServerUploadCost₁_apply, uploadOverhead₁_apply]
  push_cast; field_simp

/-- Expressing the upload communication overhead `δ_{u,1}` for `M₁` in terms of `p₀`, the upload
ratio `R₁ / R_th`, and the computation complexity overhead `δ`. -/
theorem uploadOverhead₁_eq {p₀ p₁ p₂ R₁ Rth : ℕ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hRth : 0 < Rth) :
    uploadOverhead₁ p₀ p₁ p₂ R₁ =
      (p₀ : ℚ) * ((R₁ : ℚ) / (Rth : ℚ)) * (complexityOverhead p₀ p₁ p₂ Rth + 1) - 1 := by
  simp only [uploadOverhead₁_apply, complexityOverhead_apply]; push_cast; field_simp; ring

/-! ### Source Discrepancy Counterexamples -/

/-- Counterexample refuting the unsubscripted left block factor `M^{n₀, n₁} M₁^{n₁, n₂}` on
concrete `4 × 4` rational matrices (`(p₀, p₁, p₂) = (2, 2, 2)`, `(m₀, m₁, m₂) = (2, 2, 2)`). -/
theorem erratum_eq1_missing_subscript :
    let M₀ : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℚ :=
      Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 2 then 1 else 0
    let M₁ : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℚ :=
      Matrix.of fun i j ↦ if i.1 = 2 ∧ j.1 = 0 then 1 else 0
    blockOfProdMatrix (M₀ * M₁) 0 0 ≠
      ∑ n₁ : Fin 2, blockOfProdMatrix (M₀ * M₁) 0 n₁ * blockOfMatrix₁ M₁ n₁ 0 := by
  intro M₀ M₁ h
  have h00 := congrFun (congrFun h 0) 0
  have h0 : (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))).1 = 0 := rfl
  have h1 : (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))).1 = 1 := rfl
  have h2 : (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))).1 = 2 := rfl
  have h3 : (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2))).1 = 3 := rfl
  simp only [blockOfProdMatrix_apply, blockOfMatrix₁_apply, Matrix.mul_apply, Matrix.sum_apply,
    Fin.sum_univ_two, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] at h00
  dsimp [M₀, M₁] at h00
  rw [h0, h1, h2, h3] at h00
  simp only [OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, and_self, and_false,
    false_and, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at h00
  linarith

/-- Counterexample refuting the repeated-denominator multiplication count
`R_th * (r₀ / p₀) * (r₁ / p₁) * (r₂ / p₁)` against `R_th / K - 1` at `(p₀, p₁, p₂) = (2, 2, 3)`,
`(r₀, r₁, r₂) = (4, 4, 6)`, and `R_th = 13` (`5/8 ≠ 1/12`). -/
theorem erratum_eq2_repeated_denominator :
    ((13 * (4 / 2) * (4 / 2) * (6 / 2) : ℕ) : ℚ) / ((4 * 4 * 6 : ℕ) : ℚ) - 1 ≠
      complexityOverhead 2 2 3 13 := by
  simp only [complexityOverhead_apply]
  intro h
  linarith

/-- Counterexample refuting `δ_{u,1} = p₀ * (R₀ / R_th) * (δ + 1) - 1` (with `R₀` instead of `R₁`)
at `(p₀, p₁, p₂) = (2, 2, 2)`, `R_th = 10`, `R₀ = 10`, and `R₁ = 5` (`1/4 ≠ 3/2`). -/
theorem erratum_eq5_R0_instead_of_R1 :
    uploadOverhead₁ 2 2 2 5 ≠
      (2 : ℚ) * ((10 : ℚ) / (10 : ℚ)) * (complexityOverhead 2 2 2 10 + 1) - 1 := by
  simp only [uploadOverhead₁_apply, complexityOverhead_apply]
  intro h
  linarith

end Papers.arxiv_2411_14980
