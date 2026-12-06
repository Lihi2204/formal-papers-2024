module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Meixia Tao, Yaping
   Sun, Xiaodong Xu, Wenjun Zhang, Ping Zhang, "MambaJSCC: Adaptive Deep Joint Source-Channel
   Coding with Generalized State Space Model", arXiv:2409.16592 (v1),
   https://arxiv.org/abs/2409.16592v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16592.ContinuousAndDiscreteSSM
public import PaperLib.LinearAlgebra.Matrix.ElementaryOps
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Generalized State Space Model, Scan Reordering, and Global Capture

This module formalizes the generalized state space model (GSSM), scan expanding and recovery
operators, bidirectional two-GSSM global capture analysis, and zero-state / initial-state matrix
representations from Wu et al., *MambaJSCC: Adaptive Deep Joint Source-Channel Coding with
Generalized State Space Model* (`arXiv:2409.16592v1`), under standard Lean axioms:

1. **2D vectorization, scan expanding, and permutation orthogonality**: row-major vectorization
   `rowMajorVec`, permutation-based scan expanding `scanExpand`, elementary row-swap matrix
   `swapRowMatrix`, factorization of every permutation matrix into row swaps
   (`permMatrix_eq_list_prod_swapRowMatrix`), orthogonality and unit invertibility
   (`permMatrix_mul_transpose`, `transpose_mul_permMatrix`, `isUnit_permMatrix`,
   `permMatrix_inv_eq_transpose`), and the four concrete 2D scan permutations.
2. **Generalized scan exchanging, scan recovery, and GSSM similarity**: linear-algebraic operators
   `scanExchange` and `scanRecover`, mutual invertibility under `IsUnit Rκ`, GSSM sequence operator
   `gssmOp` and conjugated kernel `gssmMatrix`, zero-initial-state matrix representation
   (`gssmOp_zero_eq_gssmMatrix_mulVec`), and determinant/trace similarity invariance.
3. **Bidirectional two-GSSM design and global capture**: identity and reversal scan matrices
   `idScanMatrix` and `revScanMatrix` (via `Fin.revPerm`), bidirectional operators `biGssmOp` and
   `biGssmMatrix`, entrywise formulas and opposing triangular vanishing
   (`gssmMatrix_idScanMatrix_eq_zero_of_lt`, `gssmMatrix_revScanMatrix_eq_zero_of_lt`),
   bidirectional sum decomposition (`biGssmOp_zero_apply_eq_sum`), existence of Mamba-exponential
   realizations with strictly positive entries everywhere (`exists_biGssm_all_entries_pos`), and
   coordinate-sensitivity across all `(t, s)` pairs (`biGssmOp_zero_coord_sensitive`).
4. **Initial-state matrix representation and erratum counterexamples**: the $T \times N$
   initial-state response matrix `ssmInitMatrix` and `gssmInitMatrix`, the repaired affine GSSM
   formula (`gssmOp_eq_gssmMatrix_add_gssmInitMatrix`), equivalence with the paper's block-diagonal
   matrix on $T$-fold replicated initial states (`gssmInitMatrix_mulVec_eq_blockDiag`), and
   counterexamples (`prop5_blockDiag_colCard_ne`, `prop5_no_square_diag_represents_init`),
   together with a non-vacuity witness for $T = 3, N = 2$.

## Main declarations

- `Papers.arxiv_2409_16592.rowMajorVec`, `Papers.arxiv_2409_16592.scanExpand`,
  `Papers.arxiv_2409_16592.swapRowMatrix`,
  `Papers.arxiv_2409_16592.scanExpand_eq_permMatrix_mulVec`,
  `Papers.arxiv_2409_16592.permMatrix_eq_list_prod_swapRowMatrix`,
  `Papers.arxiv_2409_16592.permMatrix_mul_transpose`,
  `Papers.arxiv_2409_16592.permMatrix_inv_eq_transpose`.
- `Papers.arxiv_2409_16592.scanExchange`, `Papers.arxiv_2409_16592.scanRecover`,
  `Papers.arxiv_2409_16592.gssmOp`, `Papers.arxiv_2409_16592.gssmMatrix`,
  `Papers.arxiv_2409_16592.gssmOp_zero_eq_gssmMatrix_mulVec`,
  `Papers.arxiv_2409_16592.det_gssmMatrix`, `Papers.arxiv_2409_16592.trace_gssmMatrix`.
- `Papers.arxiv_2409_16592.idScanMatrix`, `Papers.arxiv_2409_16592.revScanMatrix`,
  `Papers.arxiv_2409_16592.biGssmOp`, `Papers.arxiv_2409_16592.biGssmMatrix`,
  `Papers.arxiv_2409_16592.biGssmOp_zero_apply_eq_sum`,
  `Papers.arxiv_2409_16592.exists_biGssm_all_entries_pos`,
  `Papers.arxiv_2409_16592.biGssmOp_zero_coord_sensitive`.
- `Papers.arxiv_2409_16592.ssmInitMatrix`, `Papers.arxiv_2409_16592.gssmInitMatrix`,
  `Papers.arxiv_2409_16592.ssmBlockDiagInitMatrix`,
  `Papers.arxiv_2409_16592.gssmOp_eq_gssmMatrix_add_gssmInitMatrix`,
  `Papers.arxiv_2409_16592.gssmInitMatrix_mulVec_eq_blockDiag`,
  `Papers.arxiv_2409_16592.prop5_blockDiag_colCard_ne`,
  `Papers.arxiv_2409_16592.prop5_no_square_diag_represents_init`,
  `Papers.arxiv_2409_16592.exists_nontrivial_biGssm_witness`.

## Source correspondence

From `MambaJSCC-v7.tex` (`arXiv:2409.16592v1`):
- Section III.A (Proposition 1, Remark 1):
  `rowMajorVec`, `scanExpand`, `swapRowMatrix`, `scanExpand_eq_permMatrix_mulVec`,
  `permMatrix_eq_list_prod_swapRowMatrix`, `permMatrix_mul_transpose`,
  `transpose_mul_permMatrix`, `isUnit_permMatrix`, `permMatrix_inv_eq_transpose`.
- Section III.A (Definitions 3–5, Proposition 2):
  `scanExchange`, `scanRecover`, `scanRecover_scanExchange`, `scanExchange_scanRecover`,
  `gssmOp`, `gssmMatrix`, `gssmOp_zero_eq_gssmMatrix_mulVec`, `det_gssmMatrix`,
  `trace_gssmMatrix`.
- Section III.A (two-GSSM design, Proposition 3):
  `idScanMatrix`, `revScanMatrix`, `biGssmOp`, `biGssmMatrix`,
  `gssmMatrix_idScanMatrix_apply`, `gssmMatrix_revScanMatrix_apply`,
  `gssmMatrix_idScanMatrix_eq_zero_of_lt`, `gssmMatrix_revScanMatrix_eq_zero_of_lt`,
  `biGssmOp_zero_apply_eq_sum`, `exists_biGssm_all_entries_pos`,
  `biGssmOp_zero_coord_sensitive`.
- Section III.B (Proposition 4):
  `ssmInitMatrix`, `gssmInitMatrix`, `ssmBlockDiagInitMatrix`,
  `gssmOp_eq_gssmMatrix_add_gssmInitMatrix`, `gssmInitMatrix_mulVec_eq_blockDiag`,
  `prop5_blockDiag_colCard_ne`, `prop5_no_square_diag_represents_init`.

## Formalization Notes

In Section III.B (`arXiv:2409.16592v1`, Proposition 4),
$\mathbf{V}^\kappa$ is written as
$\mathbf{R}_\kappa^{-1}\mathrm{diag}(\mathbf{C}_1\mathbf{A}^\times_{1:0},
\mathbf{C}_2\mathbf{A}^\times_{2:0},\dots,\mathbf{C}_T\mathbf{A}^\times_{T:0})$.
Because each $\mathbf{C}_t \mathbf{A}^\times_{t:0}$ is a $1 \times N$ row vector rather than a
scalar, the block-diagonal matrix has shape $T \times (TN)$, so for $T \ge 2, N \ge 1$ it does
not match $\mathbf{h}_0 \in \mathbb{R}^N$ (`prop5_blockDiag_colCard_ne`) unless $\mathbf{h}_0$ is
replicated $T$ times (`gssmInitMatrix_mulVec_eq_blockDiag`); moreover, even in square dimensions
$T = N = 2$, no diagonal matrix represents the initial-state map in general
(`prop5_no_square_diag_represents_init`). The true $T \times N$ matrix stacks the rows
$\mathbf{C}_t \mathbf{A}^\times_{t:0}$ into `ssmInitMatrix`
(`gssmOp_eq_gssmMatrix_add_gssmInitMatrix`).
-/

namespace Papers.arxiv_2409_16592

public section

open Matrix Equiv

/-! ### 2D vectorization, scan expanding, and permutation orthogonality -/

section ScanExpanding

variable {R : Type*}

/-- Row-major vectorization of a 2D feature matrix $\mathbf{Z} \in R^{H \times W}$ into a
sequence in $R^{H W}$, ordering $(i, j)$ by `finProdFinEquiv`. -/
def rowMajorVec {H W : ℕ} (Z : Matrix (Fin H) (Fin W) R) : Fin (H * W) → R :=
  fun k ↦ Z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Defining formula for `rowMajorVec`. -/
theorem rowMajorVec_def {H W : ℕ} (Z : Matrix (Fin H) (Fin W) R) :
    rowMajorVec Z = fun k ↦ Z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

/-- Pointwise evaluation of `rowMajorVec`. -/
@[simp, grind =]
lemma rowMajorVec_apply {H W : ℕ} (Z : Matrix (Fin H) (Fin W) R) (k : Fin (H * W)) :
    rowMajorVec Z k = Z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

/-- Evaluation of `rowMajorVec` at row-major linear index `finProdFinEquiv (i, j)`. -/
lemma rowMajorVec_finProdFinEquiv {H W : ℕ} (Z : Matrix (Fin H) (Fin W) R)
    (i : Fin H) (j : Fin W) : rowMajorVec Z (finProdFinEquiv (i, j)) = Z i j := by
  simp [rowMajorVec]

/-- Connection with Mathlib's column-major `Matrix.vec`: row-major vectorization of $\mathbf{Z}$
equals `Matrix.vec Zᵀ ∘ finProdFinEquiv.symm`. -/
theorem rowMajorVec_eq_vec_transpose {H W : ℕ} (Z : Matrix (Fin H) (Fin W) R) :
    rowMajorVec Z = Matrix.vec Zᵀ ∘ finProdFinEquiv.symm := by rfl

/-- Reshaping a 1D sequence in $R^{H W}$ back into an $H \times W$ 2D feature matrix. -/
@[expose] def reshapeRowMajor {H W : ℕ} (v : Fin (H * W) → R) : Matrix (Fin H) (Fin W) R :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))

/-- Reshaping `rowMajorVec Z` recovers `Z`. -/
@[simp, grind =]
lemma reshapeRowMajor_rowMajorVec {H W : ℕ} (Z : Matrix (Fin H) (Fin W) R) :
    reshapeRowMajor (rowMajorVec Z) = Z := by
  ext i j; simp [reshapeRowMajor]

/-- Row-major vectorizing `reshapeRowMajor v` recovers `v`. -/
@[simp, grind =]
lemma rowMajorVec_reshapeRowMajor {H W : ℕ} (v : Fin (H * W) → R) :
    rowMajorVec (reshapeRowMajor v) = v := by
  ext k; change v (finProdFinEquiv (finProdFinEquiv.symm k)) = v k; rw [Equiv.apply_symm_apply]

/-- Scan expanding of a 2D feature matrix $\mathbf{Z} \in R^{H \times W}$ along a permutation
$\sigma$ of `Fin (H * W)`. -/
def scanExpand {H W : ℕ} (σ : Equiv.Perm (Fin (H * W))) (Z : Matrix (Fin H) (Fin W) R) :
    Fin (H * W) → R :=
  rowMajorVec Z ∘ σ

/-- Defining formula for `scanExpand`. -/
theorem scanExpand_def {H W : ℕ} (σ : Equiv.Perm (Fin (H * W))) (Z : Matrix (Fin H) (Fin W) R) :
    scanExpand σ Z = rowMajorVec Z ∘ σ := by rfl

/-- Pointwise evaluation of `scanExpand`. -/
@[simp, grind =]
lemma scanExpand_apply {H W : ℕ} (σ : Equiv.Perm (Fin (H * W))) (Z : Matrix (Fin H) (Fin W) R)
    (k : Fin (H * W)) : scanExpand σ Z k = rowMajorVec Z (σ k) := by rfl

variable [CommRing R]

/-- Elementary row-swap matrix obtained by swapping rows `i` and `j` of the $T \times T$ identity
matrix. -/
def swapRowMatrix {T : ℕ} (i j : Fin T) : Matrix (Fin T) (Fin T) R :=
  Matrix.swapRows (1 : Matrix (Fin T) (Fin T) R) i j

/-- Defining expression for `swapRowMatrix`. -/
theorem swapRowMatrix_def {T : ℕ} (i j : Fin T) :
    (swapRowMatrix i j : Matrix (Fin T) (Fin T) R) =
      Matrix.swapRows (1 : Matrix (Fin T) (Fin T) R) i j := by rfl

/-- Pointwise evaluation of `swapRowMatrix`. -/
@[simp, grind =]
lemma swapRowMatrix_apply {T : ℕ} (i j a b : Fin T) :
    (swapRowMatrix i j : Matrix (Fin T) (Fin T) R) a b =
      (1 : Matrix (Fin T) (Fin T) R) (Equiv.swap i j a) b := by
  rw [swapRowMatrix_def, Matrix.swapRows_apply]

/-- Every elementary row-swap matrix equals the permutation matrix of `Equiv.swap i j`. -/
theorem swapRowMatrix_eq_permMatrix {T : ℕ} (i j : Fin T) :
    (swapRowMatrix i j : Matrix (Fin T) (Fin T) R) = (Equiv.swap i j).permMatrix R := by
  rw [swapRowMatrix_def, Matrix.swapRows_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_eq]

/-- Scan expanding of a 2D feature matrix along permutation $\sigma$ equals multiplication of its
row-major vectorization by the permutation matrix $\sigma.\mathrm{permMatrix}\ R$. -/
theorem scanExpand_eq_permMatrix_mulVec {H W : ℕ} (σ : Equiv.Perm (Fin (H * W)))
    (Z : Matrix (Fin H) (Fin W) R) : scanExpand σ Z = σ.permMatrix R *ᵥ rowMajorVec Z := by
  rw [scanExpand_def, Matrix.permMatrix_mulVec]

/-- Every permutation matrix on `Fin T` factors as a finite product of elementary row-swap
matrices `swapRowMatrix`. -/
theorem permMatrix_eq_list_prod_swapRowMatrix {T : ℕ} (σ : Equiv.Perm (Fin T)) :
    ∃ L : List (Fin T × Fin T),
      σ.permMatrix R = (L.map fun p ↦ swapRowMatrix p.1 p.2).prod := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨[], by simp⟩
  | swap_mul π x y _ ih =>
    rcases ih with ⟨L, hL⟩
    refine ⟨L ++ [(x, y)], ?_⟩
    rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, ← hL,
      Matrix.permMatrix_mul, swapRowMatrix_eq_permMatrix]

/-- Every permutation matrix is right-orthogonal: $\mathbf{R}_\zeta \mathbf{R}_\zeta^T =
\mathbf{I}$. -/
theorem permMatrix_mul_transpose {T : ℕ} (σ : Equiv.Perm (Fin T)) :
    σ.permMatrix R * (σ.permMatrix R)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- Every permutation matrix is left-orthogonal: $\mathbf{R}_\zeta^T \mathbf{R}_\zeta =
\mathbf{I}$. -/
theorem transpose_mul_permMatrix {T : ℕ} (σ : Equiv.Perm (Fin T)) :
    (σ.permMatrix R)ᵀ * σ.permMatrix R = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- Every permutation matrix is invertible (`IsUnit`). -/
theorem isUnit_permMatrix {T : ℕ} (σ : Equiv.Perm (Fin T)) : IsUnit (σ.permMatrix R) :=
  isUnit_iff_exists.2 ⟨(σ.permMatrix R)ᵀ, permMatrix_mul_transpose σ, transpose_mul_permMatrix σ⟩

/-- The inverse of a permutation matrix equals its transpose: $\mathbf{R}_\zeta^{-1} =
\mathbf{R}_\zeta^T$. -/
@[simp, grind =]
theorem permMatrix_inv_eq_transpose {T : ℕ} (σ : Equiv.Perm (Fin T)) :
    (σ.permMatrix R)⁻¹ = (σ.permMatrix R)ᵀ :=
  Matrix.inv_eq_left_inv (transpose_mul_permMatrix σ)

end ScanExpanding

section ConcreteScanPerms

/-- Row-major forward 2D scan permutation on `Fin (H * W)` (the identity permutation). -/
@[expose] def rowMajorForwardPerm (H W : ℕ) : Equiv.Perm (Fin (H * W)) := 1

/-- Row-major reverse 2D scan permutation on `Fin (H * W)` via `Fin.revPerm`. -/
@[expose] def rowMajorReversePerm (H W : ℕ) : Equiv.Perm (Fin (H * W)) := Fin.revPerm

/-- Column-major forward 2D scan permutation on `Fin (H * W)`, obtained via `Equiv.prodComm`. -/
@[expose] def colMajorForwardPerm (H W : ℕ) : Equiv.Perm (Fin (H * W)) :=
  (finCongr (Nat.mul_comm H W)).trans
    ((finProdFinEquiv (m := W) (n := H)).symm.trans
      ((Equiv.prodComm (Fin W) (Fin H)).trans (finProdFinEquiv (m := H) (n := W))))

/-- Column-major reverse 2D scan permutation on `Fin (H * W)`. -/
@[expose] def colMajorReversePerm (H W : ℕ) : Equiv.Perm (Fin (H * W)) :=
  (Fin.revPerm (n := H * W)).trans (colMajorForwardPerm H W)

/-- Row-major forward `scanExpand` equals `rowMajorVec`. -/
@[simp, grind =]
lemma scanExpand_rowMajorForwardPerm {R : Type*} {H W : ℕ} (Z : Matrix (Fin H) (Fin W) R) :
    scanExpand (rowMajorForwardPerm H W) Z = rowMajorVec Z := by ext k; simp [rowMajorForwardPerm]

/-- Row-major reverse `scanExpand` reverses `rowMajorVec`. -/
lemma scanExpand_rowMajorReversePerm {R : Type*} {H W : ℕ} (Z : Matrix (Fin H) (Fin W) R)
    (k : Fin (H * W)) : scanExpand (rowMajorReversePerm H W) Z k = rowMajorVec Z (Fin.rev k) := by
  simp [rowMajorReversePerm]

/-- Column-major forward `scanExpand` equals row-major vectorization of the transpose `Zᵀ`. -/
theorem scanExpand_colMajorForwardPerm {R : Type*} {H W : ℕ} (Z : Matrix (Fin H) (Fin W) R) :
    scanExpand (colMajorForwardPerm H W) Z = rowMajorVec Zᵀ ∘ finCongr (Nat.mul_comm H W) := by
  ext k; simp [scanExpand, colMajorForwardPerm, rowMajorVec]

/-- Column-major reverse `scanExpand` reverses the column-major forward scan. -/
theorem scanExpand_colMajorReversePerm {R : Type*} {H W : ℕ} (Z : Matrix (Fin H) (Fin W) R)
    (k : Fin (H * W)) :
    scanExpand (colMajorReversePerm H W) Z k =
      scanExpand (colMajorForwardPerm H W) Z (Fin.rev k) := by
  simp [colMajorReversePerm]

end ConcreteScanPerms

/-! ### Generalized scan exchanging, scan recovery, and GSSM similarity -/

section GeneralizedSSM

variable {R : Type*} [CommRing R]

/-- Generalized scan exchanging operator $\mathbf{x}^\kappa = \mathbf{R}_\kappa \mathbf{z}$ on
sequences in $R^T$. -/
def scanExchange {T : ℕ} (Rκ : Matrix (Fin T) (Fin T) R) (z : Fin T → R) : Fin T → R := Rκ *ᵥ z

/-- Defining expression for `scanExchange`. -/
theorem scanExchange_def {T : ℕ} (Rκ : Matrix (Fin T) (Fin T) R) (z : Fin T → R) :
    scanExchange Rκ z = Rκ *ᵥ z := by rfl

/-- Pointwise evaluation of `scanExchange`. -/
@[simp, grind =]
lemma scanExchange_apply {T : ℕ} (Rκ : Matrix (Fin T) (Fin T) R) (z : Fin T → R) (t : Fin T) :
    scanExchange Rκ z t = (Rκ *ᵥ z) t := by rfl

/-- Generalized scan recovery operator $\mathbf{y}^\kappa = \mathbf{R}_\kappa^{-1} \mathbf{y}$
on sequences in $R^T$. -/
noncomputable def scanRecover {T : ℕ} (Rκ : Matrix (Fin T) (Fin T) R) (y : Fin T → R) :
    Fin T → R := Rκ⁻¹ *ᵥ y

/-- Defining expression for `scanRecover`. -/
theorem scanRecover_def {T : ℕ} (Rκ : Matrix (Fin T) (Fin T) R) (y : Fin T → R) :
    scanRecover Rκ y = Rκ⁻¹ *ᵥ y := by rfl

/-- Pointwise evaluation of `scanRecover`. -/
@[simp, grind =]
lemma scanRecover_apply {T : ℕ} (Rκ : Matrix (Fin T) (Fin T) R) (y : Fin T → R) (t : Fin T) :
    scanRecover Rκ y t = (Rκ⁻¹ *ᵥ y) t := by rfl

/-- When $\mathbf{R}_\kappa$ is invertible, `scanRecover` is a left inverse to
`scanExchange`. -/
@[simp]
theorem scanRecover_scanExchange {T : ℕ} {Rκ : Matrix (Fin T) (Fin T) R} (hR : IsUnit Rκ)
    (z : Fin T → R) : scanRecover Rκ (scanExchange Rκ z) = z := by
  rw [scanRecover_def, scanExchange_def, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hR), Matrix.one_mulVec]

/-- When $\mathbf{R}_\kappa$ is invertible, `scanRecover` is a right inverse to
`scanExchange`. -/
@[simp]
theorem scanExchange_scanRecover {T : ℕ} {Rκ : Matrix (Fin T) (Fin T) R} (hR : IsUnit Rκ)
    (y : Fin T → R) : scanExchange Rκ (scanRecover Rκ y) = y := by
  rw [scanExchange_def, scanRecover_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR), Matrix.one_mulVec]

/-- For a permutation matrix $\mathbf{R}_\zeta$, generalized scan recovery reduces to
multiplication by the transpose $\mathbf{R}_\zeta^T$. -/
theorem scanRecover_permMatrix {T : ℕ} (σ : Equiv.Perm (Fin T)) (y : Fin T → R) :
    scanRecover (σ.permMatrix R) y = (σ.permMatrix R)ᵀ *ᵥ y := by
  rw [scanRecover_def, permMatrix_inv_eq_transpose]

/-- Generalized state space model (GSSM) operator:
$\mathrm{GSSM}(\mathbf{A}, \mathbf{B}, \mathbf{C}, \kappa)(\mathbf{z}, \mathbf{h}_0) =
\mathbf{R}_\kappa^{-1} \mathrm{SSM}(\mathbf{A}, \mathbf{B}, \mathbf{C})(\mathbf{h}_0,
\mathbf{R}_\kappa \mathbf{z})$. -/
noncomputable def gssmOp {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (Rκ : Matrix (Fin T) (Fin T) R)
    (h₀ : Fin N → R) (z : Fin T → R) : Fin T → R :=
  scanRecover Rκ (ssmOp P h₀ (scanExchange Rκ z))

/-- Defining expression for `gssmOp`. -/
theorem gssmOp_def {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (Rκ : Matrix (Fin T) (Fin T) R)
    (h₀ : Fin N → R) (z : Fin T → R) :
    gssmOp P Rκ h₀ z = scanRecover Rκ (ssmOp P h₀ (scanExchange Rκ z)) := by rfl

/-- Pointwise evaluation of `gssmOp`. -/
@[simp, grind =]
lemma gssmOp_apply {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (Rκ : Matrix (Fin T) (Fin T) R)
    (h₀ : Fin N → R) (z : Fin T → R) (t : Fin T) :
    gssmOp P Rκ h₀ z t = scanRecover Rκ (ssmOp P h₀ (scanExchange Rκ z)) t := by rfl

/-- Joint additivity of `gssmOp` in the initial state and input sequence. -/
theorem gssmOp_add {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (Rκ : Matrix (Fin T) (Fin T) R)
    (h₀ h₁ : Fin N → R) (z w : Fin T → R) :
    gssmOp P Rκ (h₀ + h₁) (z + w) = gssmOp P Rκ h₀ z + gssmOp P Rκ h₁ w := by
  rw [gssmOp_def P, gssmOp_def P, gssmOp_def P, scanExchange_def, Matrix.mulVec_add,
    ← scanExchange_def, ← scanExchange_def, ssmOp_add P, scanRecover_def, Matrix.mulVec_add]
  rfl

/-- Joint scalar homogeneity of `gssmOp` in the initial state and input sequence. -/
theorem gssmOp_smul {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (Rκ : Matrix (Fin T) (Fin T) R)
    (c : R) (h₀ : Fin N → R) (z : Fin T → R) :
    gssmOp P Rκ (c • h₀) (c • z) = c • gssmOp P Rκ h₀ z := by
  rw [gssmOp_def P, gssmOp_def P, scanExchange_def, Matrix.mulVec_smul, ← scanExchange_def,
    ssmOp_smul P, scanRecover_def, Matrix.mulVec_smul]
  rfl

/-- Zero-initial-state GSSM operator bundled as an $R$-linear map. -/
noncomputable def gssmZeroStateLin {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    (Rκ : Matrix (Fin T) (Fin T) R) :
    (Fin T → R) →ₗ[R] (Fin T → R) where
  toFun := gssmOp P Rκ 0
  map_add' z w := by simpa using gssmOp_add P Rκ 0 0 z w
  map_smul' c z := by simpa using gssmOp_smul P Rκ c 0 z

/-- Underlying function characterization of `gssmZeroStateLin`. -/
theorem gssmZeroStateLin_def {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    (Rκ : Matrix (Fin T) (Fin T) R) :
    (gssmZeroStateLin P Rκ : (Fin T → R) → (Fin T → R)) = gssmOp P Rκ 0 := by rfl

/-- Pointwise evaluation of `gssmZeroStateLin`. -/
@[simp, grind =]
lemma gssmZeroStateLin_apply {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    (Rκ : Matrix (Fin T) (Fin T) R) (z : Fin T → R) :
    gssmZeroStateLin P Rκ z = gssmOp P Rκ 0 z := by rfl

/-- Conjugated zero-state GSSM kernel matrix $\mathbf{U}^\kappa = \mathbf{R}_\kappa^{-1}
\mathbf{M} \mathbf{R}_\kappa$. -/
noncomputable def gssmMatrix {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    (Rκ : Matrix (Fin T) (Fin T) R) : Matrix (Fin T) (Fin T) R := Rκ⁻¹ * ssmMatrix P * Rκ

/-- Defining formula for `gssmMatrix`. -/
theorem gssmMatrix_def {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (Rκ : Matrix (Fin T) (Fin T) R) :
    gssmMatrix P Rκ = Rκ⁻¹ * ssmMatrix P * Rκ := by rfl

/-- Zero-initial-state GSSM equals matrix multiplication by `gssmMatrix P Rκ`. -/
theorem gssmOp_zero_eq_gssmMatrix_mulVec {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    (Rκ : Matrix (Fin T) (Fin T) R) (z : Fin T → R) :
    gssmOp P Rκ 0 z = gssmMatrix P Rκ *ᵥ z := by
  rw [gssmOp_def P, scanRecover_def, scanExchange_def, ssmOp_zero_eq_ssmMatrix_mulVec P,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, gssmMatrix_def P, Matrix.mul_assoc]

/-- Zero-initial-state GSSM is a matrix transformation represented by `gssmMatrix P Rκ`. -/
theorem isMatrixTransform_gssmMatrix {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    (Rκ : Matrix (Fin T) (Fin T) R) : IsMatrixTransform (gssmMatrix P Rκ) (gssmOp P Rκ 0) :=
  gssmOp_zero_eq_gssmMatrix_mulVec P Rκ

/-- Similarity invariance of determinant: for invertible $\mathbf{R}_\kappa$,
$\det(\mathbf{U}^\kappa) = \det(\mathbf{M})$. -/
theorem det_gssmMatrix {T N : ℕ} (P : DiscreteSsmCoeffs R T N) {Rκ : Matrix (Fin T) (Fin T) R}
    (hR : IsUnit Rκ) : Matrix.det (gssmMatrix P Rκ) = Matrix.det (ssmMatrix P) := by
  obtain ⟨u, rfl⟩ := hR
  rw [gssmMatrix_def, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    ← Matrix.coe_units_inv, Units.inv_mul, Matrix.det_one, one_mul]

/-- Similarity invariance of trace: for invertible $\mathbf{R}_\kappa$,
$\mathrm{tr}(\mathbf{U}^\kappa) = \mathrm{tr}(\mathbf{M})$. -/
theorem trace_gssmMatrix {T N : ℕ} (P : DiscreteSsmCoeffs R T N) {Rκ : Matrix (Fin T) (Fin T) R}
    (hR : IsUnit Rκ) : Matrix.trace (gssmMatrix P Rκ) = Matrix.trace (ssmMatrix P) := by
  obtain ⟨u, rfl⟩ := hR
  rw [gssmMatrix_def, ← Matrix.coe_units_inv]
  exact Matrix.trace_units_conj' u (ssmMatrix P)

/-- Similarity invariance of characteristic polynomial: for invertible $\mathbf{R}_\kappa$,
$\chi_{\mathbf{U}^\kappa} = \chi_{\mathbf{M}}$. -/
theorem charpoly_gssmMatrix {T N : ℕ} (P : DiscreteSsmCoeffs R T N) {Rκ : Matrix (Fin T) (Fin T) R}
    (hR : IsUnit Rκ) : Matrix.charpoly (gssmMatrix P Rκ) = Matrix.charpoly (ssmMatrix P) := by
  obtain ⟨u, rfl⟩ := hR
  rw [gssmMatrix_def]; exact Matrix.charpoly_units_conj' u (ssmMatrix P)

end GeneralizedSSM

/-! ### Bidirectional two-GSSM design and global capture -/

section BidirectionalGSSM

variable {R : Type*} [CommRing R]

/-- Forward identity scan matrix $\mathbf{R}_{\kappa_1} = \mathbf{I}$. -/
def idScanMatrix {T : ℕ} : Matrix (Fin T) (Fin T) R := 1

/-- Defining expression for `idScanMatrix`. -/
theorem idScanMatrix_def {T : ℕ} : (idScanMatrix : Matrix (Fin T) (Fin T) R) = 1 := by rfl

/-- `idScanMatrix` is invertible. -/
theorem isUnit_idScanMatrix {T : ℕ} : IsUnit (idScanMatrix : Matrix (Fin T) (Fin T) R) := isUnit_one

/-- Inverse of `idScanMatrix` is `idScanMatrix`. -/
@[simp, grind =]
lemma idScanMatrix_inv {T : ℕ} : (idScanMatrix : Matrix (Fin T) (Fin T) R)⁻¹ = idScanMatrix :=
  inv_one

/-- Reverse-order anti-diagonal scan matrix $\mathbf{R}_{\kappa_2}$ associated with
`Fin.revPerm`. -/
def revScanMatrix {T : ℕ} : Matrix (Fin T) (Fin T) R :=
  (Fin.revPerm : Equiv.Perm (Fin T)).permMatrix R

/-- Defining expression for `revScanMatrix`. -/
theorem revScanMatrix_def {T : ℕ} :
    (revScanMatrix : Matrix (Fin T) (Fin T) R) =
      (Fin.revPerm : Equiv.Perm (Fin T)).permMatrix R := by rfl

/-- Entrywise formula for `revScanMatrix`: `(i, j)`-entry is `1` iff $i + j + 1 = T$ ($0$-based),
matching $1$-based $i + j = T + 1$. -/
@[simp, grind =]
theorem revScanMatrix_apply {T : ℕ} (i j : Fin T) :
    (revScanMatrix : Matrix (Fin T) (Fin T) R) i j = if i.1 + j.1 + 1 = T then 1 else 0 := by
  rw [revScanMatrix_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  have hmem : (j ∈ (Fin.revPerm : Equiv.Perm (Fin T)).toPEquiv i) ↔ i.1 + j.1 + 1 = T := by
    simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Fin.revPerm_apply,
      Fin.ext_iff, Fin.val_rev]; omega
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (hmem.mp h₁) h₂
  · exact absurd (hmem.mpr h₂) h₁
  · rfl

/-- `revScanMatrix` is an involution: $\mathbf{R}_{\kappa_2}^2 = \mathbf{I}$. -/
@[simp, grind =]
theorem revScanMatrix_mul_self {T : ℕ} :
    (revScanMatrix : Matrix (Fin T) (Fin T) R) * revScanMatrix = 1 := by
  have hmul : (Fin.revPerm : Equiv.Perm (Fin T)) * Fin.revPerm = 1 := by ext i; simp
  rw [revScanMatrix_def, ← Matrix.permMatrix_mul, hmul, Matrix.permMatrix_one]

/-- `revScanMatrix` is symmetric: $\mathbf{R}_{\kappa_2}^T = \mathbf{R}_{\kappa_2}$. -/
@[simp, grind =]
theorem revScanMatrix_transpose {T : ℕ} :
    (revScanMatrix : Matrix (Fin T) (Fin T) R)ᵀ = revScanMatrix := by
  rw [revScanMatrix_def, Matrix.transpose_permMatrix]; rfl

/-- `revScanMatrix` is invertible (`IsUnit`). -/
theorem isUnit_revScanMatrix {T : ℕ} : IsUnit (revScanMatrix : Matrix (Fin T) (Fin T) R) :=
  isUnit_permMatrix Fin.revPerm

/-- Inverse of `revScanMatrix` equals `revScanMatrix`. -/
@[simp, grind =]
theorem revScanMatrix_inv {T : ℕ} :
    (revScanMatrix : Matrix (Fin T) (Fin T) R)⁻¹ = revScanMatrix := by
  rw [revScanMatrix_def, permMatrix_inv_eq_transpose, Matrix.transpose_permMatrix]; rfl

/-- Bidirectional two-GSSM sequence operator combining forward scan $\mathbf{R}_{\kappa_1} =
\mathbf{I}$ and reverse scan $\mathbf{R}_{\kappa_2}$. -/
noncomputable def biGssmOp {T N : ℕ} (P₁ P₂ : DiscreteSsmCoeffs R T N) (h₀₁ h₀₂ : Fin N → R)
    (z : Fin T → R) : Fin T → R :=
  gssmOp P₁ idScanMatrix h₀₁ z + gssmOp P₂ revScanMatrix h₀₂ z

/-- Defining expression for `biGssmOp`. -/
theorem biGssmOp_def {T N : ℕ} (P₁ P₂ : DiscreteSsmCoeffs R T N) (h₀₁ h₀₂ : Fin N → R)
    (z : Fin T → R) :
    biGssmOp P₁ P₂ h₀₁ h₀₂ z =
      gssmOp P₁ idScanMatrix h₀₁ z + gssmOp P₂ revScanMatrix h₀₂ z := by rfl

/-- Pointwise evaluation of `biGssmOp`. -/
@[simp, grind =]
lemma biGssmOp_apply {T N : ℕ} (P₁ P₂ : DiscreteSsmCoeffs R T N) (h₀₁ h₀₂ : Fin N → R)
    (z : Fin T → R) (t : Fin T) :
    biGssmOp P₁ P₂ h₀₁ h₀₂ z t =
      gssmOp P₁ idScanMatrix h₀₁ z t + gssmOp P₂ revScanMatrix h₀₂ z t := by rfl

/-- Combined zero-state matrix kernel $\mathbf{U}^{\kappa_1} + \mathbf{U}^{\kappa_2}$ of the
bidirectional two-GSSM module. -/
noncomputable def biGssmMatrix {T N : ℕ} (P₁ P₂ : DiscreteSsmCoeffs R T N) :
    Matrix (Fin T) (Fin T) R :=
  gssmMatrix P₁ idScanMatrix + gssmMatrix P₂ revScanMatrix

/-- Defining expression for `biGssmMatrix`. -/
theorem biGssmMatrix_def {T N : ℕ} (P₁ P₂ : DiscreteSsmCoeffs R T N) :
    biGssmMatrix P₁ P₂ = gssmMatrix P₁ idScanMatrix + gssmMatrix P₂ revScanMatrix := by rfl

/-- Forward GSSM kernel with `idScanMatrix` equals `ssmMatrix`. -/
@[simp, grind =]
theorem gssmMatrix_idScanMatrix {T N : ℕ} (P : DiscreteSsmCoeffs R T N) :
    gssmMatrix P idScanMatrix = ssmMatrix P := by
  rw [gssmMatrix_def P, idScanMatrix_inv, idScanMatrix_def, Matrix.one_mul, Matrix.mul_one]

/-- Entrywise formula for the forward GSSM kernel $\mathbf{U}^{\kappa_1}$. -/
@[simp, grind =]
theorem gssmMatrix_idScanMatrix_apply {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (i j : Fin T) :
    gssmMatrix P idScanMatrix i j =
      P.C i ⬝ᵥ (ssmTransitionProd P (i.1 + 1) (j.1 + 1) *ᵥ P.B j) := by
  rw [gssmMatrix_idScanMatrix P, ssmMatrix_apply P]

/-- Reverse GSSM kernel with `revScanMatrix` reverses both row and column indices of
`ssmMatrix`. -/
theorem gssmMatrix_revScanMatrix {T N : ℕ} (P : DiscreteSsmCoeffs R T N) :
    gssmMatrix P revScanMatrix = (ssmMatrix P).submatrix Fin.rev Fin.rev := by
  rw [gssmMatrix_def P, revScanMatrix_inv, revScanMatrix_def, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j; simp

/-- Entrywise formula for the reverse GSSM kernel $\mathbf{U}^{\kappa_2}$, matching
$\mathbf{C}^2_{T+1-i}\mathbf{A}^{2\times}_{(T+1-i):(T+1-j)}\mathbf{B}^2_{T+1-j}$. -/
@[simp, grind =]
theorem gssmMatrix_revScanMatrix_apply {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (i j : Fin T) :
    gssmMatrix P revScanMatrix i j =
      P.C (Fin.rev i) ⬝ᵥ
        (ssmTransitionProd P ((Fin.rev i).1 + 1) ((Fin.rev j).1 + 1) *ᵥ P.B (Fin.rev j)) := by
  rw [gssmMatrix_revScanMatrix P, Matrix.submatrix_apply, ssmMatrix_apply P]

/-- Forward GSSM kernel is lower triangular: strictly upper entries $i < j$ vanish. -/
theorem gssmMatrix_idScanMatrix_eq_zero_of_lt {T N : ℕ} (P₁ : DiscreteSsmCoeffs R T N)
    {i j : Fin T} (hij : i < j) : gssmMatrix P₁ idScanMatrix i j = 0 := by
  rw [gssmMatrix_idScanMatrix]; exact ssmMatrix_eq_zero_of_lt P₁ hij

/-- Reverse GSSM kernel is upper triangular: strictly lower entries $j < i$ vanish. -/
theorem gssmMatrix_revScanMatrix_eq_zero_of_lt {T N : ℕ} (P₂ : DiscreteSsmCoeffs R T N)
    {i j : Fin T} (hji : j < i) : gssmMatrix P₂ revScanMatrix i j = 0 := by
  rw [gssmMatrix_revScanMatrix, Matrix.submatrix_apply]
  exact ssmMatrix_eq_zero_of_lt P₂ (by rw [Fin.lt_def, Fin.val_rev, Fin.val_rev]; omega)

/-- Zero-initial-state bidirectional two-GSSM equals multiplication by `biGssmMatrix P₁ P₂`. -/
theorem biGssmOp_zero_eq_biGssmMatrix_mulVec {T N : ℕ} (P₁ P₂ : DiscreteSsmCoeffs R T N)
    (z : Fin T → R) :
    biGssmOp P₁ P₂ 0 0 z = biGssmMatrix P₁ P₂ *ᵥ z := by
  rw [biGssmOp_def, biGssmMatrix_def, Matrix.add_mulVec, gssmOp_zero_eq_gssmMatrix_mulVec,
    gssmOp_zero_eq_gssmMatrix_mulVec]

/-- Zero-initial-state bidirectional two-GSSM is a matrix transformation represented by
`biGssmMatrix P₁ P₂`. -/
theorem isMatrixTransform_biGssmMatrix {T N : ℕ} (P₁ P₂ : DiscreteSsmCoeffs R T N) :
    IsMatrixTransform (biGssmMatrix P₁ P₂) (biGssmOp P₁ P₂ 0 0) :=
  biGssmOp_zero_eq_biGssmMatrix_mulVec P₁ P₂

/-- Entrywise global-capture decomposition for the bidirectional two-GSSM output $u_t$, splitting
into the forward sum over $s \le t$ and the reverse sum over $t \le s$. -/
theorem biGssmOp_zero_apply_eq_sum {T N : ℕ} (P₁ P₂ : DiscreteSsmCoeffs R T N) (z : Fin T → R)
    (t : Fin T) :
    biGssmOp P₁ P₂ 0 0 z t =
      (∑ s ∈ Finset.Iic t,
        (P₁.C t ⬝ᵥ (ssmTransitionProd P₁ (t.1 + 1) (s.1 + 1) *ᵥ P₁.B s)) * z s) +
        ∑ s ∈ Finset.Ici t,
          (P₂.C (Fin.rev t) ⬝ᵥ
            (ssmTransitionProd P₂ ((Fin.rev t).1 + 1) ((Fin.rev s).1 + 1) *ᵥ P₂.B (Fin.rev s))) *
            z s := by
  rw [biGssmOp_apply, gssmOp_zero_eq_gssmMatrix_mulVec, gssmOp_zero_eq_gssmMatrix_mulVec]
  congr 1
  · change (∑ s : Fin T, gssmMatrix P₁ idScanMatrix t s * z s) = _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin T ↦ s ≤ t)]
    have hz₁ : ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ ¬ s ≤ t),
        gssmMatrix P₁ idScanMatrix t s * z s = 0 := Finset.sum_eq_zero fun s hs ↦ by
      rw [gssmMatrix_idScanMatrix_eq_zero_of_lt P₁ (not_le.mp (Finset.mem_filter.mp hs).2),
        zero_mul]
    rw [hz₁, add_zero]
    exact Finset.sum_congr (by ext s; simp) fun s _ ↦ by rw [gssmMatrix_idScanMatrix_apply]
  · change (∑ s : Fin T, gssmMatrix P₂ revScanMatrix t s * z s) = _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin T ↦ t ≤ s)]
    have hz₂ : ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ ¬ t ≤ s),
        gssmMatrix P₂ revScanMatrix t s * z s = 0 := Finset.sum_eq_zero fun s hs ↦ by
      rw [gssmMatrix_revScanMatrix_eq_zero_of_lt P₂ (not_le.mp (Finset.mem_filter.mp hs).2),
        zero_mul]
    rw [hz₂, add_zero]
    exact Finset.sum_congr (by ext s; simp) fun s _ ↦ by rw [gssmMatrix_revScanMatrix_apply]

private lemma exp_diagonal_real {N : ℕ} (v : Fin N → ℝ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun i ↦ Real.exp (v i)) := by
  rw [Matrix.exp_diagonal]
  congr 1; ext i
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]

private lemma ssmForwardProd_diagonal_pos {T N : ℕ} (P : DiscreteSsmCoeffs ℝ T N)
    (hA : ∀ k : Fin T, ∃ w : Fin N → ℝ, (∀ i, 0 < w i) ∧ P.A k = Matrix.diagonal w)
    (j d : ℕ) :
    ∃ v : Fin N → ℝ, (∀ i, 0 < v i) ∧ ssmForwardProd P j d = Matrix.diagonal v := by
  induction d with
  | zero =>
    exact ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by rw [ssmForwardProd_zero, Matrix.diagonal_one]⟩
  | succ d ih =>
    rcases ih with ⟨v, hv, hfd⟩
    rw [ssmForwardProd_succ, hfd]
    split_ifs with hlt
    · rcases hA ⟨j + d, hlt⟩ with ⟨w, hw, hAw⟩
      rw [hAw, Matrix.diagonal_mul_diagonal]
      exact ⟨fun i ↦ w i * v i, fun i ↦ mul_pos (hw i) (hv i), rfl⟩
    · rw [Matrix.one_mul]
      exact ⟨v, hv, rfl⟩

/-- Global-capture existence theorem: over $\mathbb{R}$, for every sequence length $T$ and
positive latent dimension $N > 0$, there exist Mamba exponential parameters
$\mathbf{A}_k = \exp(\Delta_k \tilde{\mathbf{A}})$ with $\Delta_k > 0$ such that every entry
$(t, s)$ of `biGssmMatrix P₁ P₂` is strictly positive (hence nonzero). -/
theorem exists_biGssm_all_entries_pos (T N : ℕ) (hN : 0 < N) :
    ∃ (P₁ P₂ : DiscreteSsmCoeffs ℝ T N)
      (Atilde₁ Atilde₂ : Matrix (Fin N) (Fin N) ℝ)
      (Δ₁ Δ₂ : Fin T → ℝ),
      (∀ k, P₁.A k = NormedSpace.exp (Δ₁ k • Atilde₁)) ∧
      (∀ k, P₂.A k = NormedSpace.exp (Δ₂ k • Atilde₂)) ∧
      (∀ k, 0 < Δ₁ k) ∧ (∀ k, 0 < Δ₂ k) ∧
      (∀ t s : Fin T, 0 < biGssmMatrix P₁ P₂ t s) := by
  let Atilde : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun i : Fin N ↦ -((i.1 : ℝ) + 1)
  let Δ : Fin T → ℝ := fun k ↦ (k.1 : ℝ) + 1
  let P : DiscreteSsmCoeffs ℝ T N :=
    { A := fun k ↦ NormedSpace.exp (Δ k • Atilde)
      B := fun _ _ ↦ 1
      C := fun _ _ ↦ 1 }
  have hA : ∀ k : Fin T, ∃ w : Fin N → ℝ, (∀ i, 0 < w i) ∧ P.A k = Matrix.diagonal w := by
    intro k
    refine ⟨fun i ↦ Real.exp (Δ k * -((i.1 : ℝ) + 1)), fun i ↦ Real.exp_pos _, ?_⟩
    have hsm : Δ k • Atilde = Matrix.diagonal fun i : Fin N ↦ Δ k * -((i.1 : ℝ) + 1) := by
      ext i j; by_cases hij : i = j <;> simp [Atilde, hij]
    change NormedSpace.exp (Δ k • Atilde) = _
    rw [hsm]; exact exp_diagonal_real _
  have hsle : ∀ a b : Fin T, b ≤ a → 0 < ssmMatrix P a b := by
    intro a b hba
    have hle : b.1 + 1 ≤ a.1 + 1 := Nat.succ_le_succ hba
    rw [ssmMatrix_apply, ssmTransitionProd_def]
    split_ifs
    obtain ⟨v, hv, hfd⟩ := ssmForwardProd_diagonal_pos P hA (b.1 + 1) (a.1 + 1 - (b.1 + 1))
    rw [hfd]
    have hsum : P.C a ⬝ᵥ (Matrix.diagonal v *ᵥ P.B b) = ∑ i : Fin N, v i := by
      simp [P, dotProduct, Matrix.mulVec_diagonal]
    rw [hsum]
    exact Finset.sum_pos (fun i _ ↦ hv i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  refine ⟨P, P, Atilde, Atilde, Δ, Δ, fun _ ↦ rfl, fun _ ↦ rfl,
    fun k ↦ by dsimp [Δ]; positivity, fun k ↦ by dsimp [Δ]; positivity, fun t s ↦ ?_⟩
  rw [biGssmMatrix_def, Matrix.add_apply]
  rcases le_or_gt s t with hst | hts
  · have h₁ : 0 < gssmMatrix P idScanMatrix t s := by
      rw [gssmMatrix_idScanMatrix]; exact hsle t s hst
    have h₂ : 0 ≤ gssmMatrix P revScanMatrix t s := by
      rcases le_or_gt t s with hts' | hst'
      · rw [gssmMatrix_revScanMatrix, Matrix.submatrix_apply]
        have hrev : Fin.rev s ≤ Fin.rev t := by
          rw [Fin.le_def, Fin.val_rev, Fin.val_rev]; omega
        exact (hsle (Fin.rev t) (Fin.rev s) hrev).le
      · rw [gssmMatrix_revScanMatrix_eq_zero_of_lt P hst']
    exact add_pos_of_pos_of_nonneg h₁ h₂
  · rw [gssmMatrix_idScanMatrix_eq_zero_of_lt P hts, zero_add, gssmMatrix_revScanMatrix,
      Matrix.submatrix_apply]
    exact hsle (Fin.rev t) (Fin.rev s) (by rw [Fin.le_def, Fin.val_rev, Fin.val_rev]; omega)

end BidirectionalGSSM

section CoordinateSensitivity

/-- Exact single-coordinate sensitivity formula: perturbing input coordinate `s` by `δ` shifts
output coordinate `t` of `biGssmOp P₁ P₂ 0 0` by `biGssmMatrix P₁ P₂ t s * δ`. -/
theorem biGssmOp_zero_update_sub {R : Type*} [CommRing R] {T N : ℕ}
    (P₁ P₂ : DiscreteSsmCoeffs R T N) (z : Fin T → R) (t s : Fin T) (δ : R) :
    biGssmOp P₁ P₂ 0 0 (Function.update z s (z s + δ)) t - biGssmOp P₁ P₂ 0 0 z t =
      biGssmMatrix P₁ P₂ t s * δ := by
  have hupd : Function.update z s (z s + δ) = z + Pi.single s δ := by
    ext i
    by_cases hi : i = s
    · subst hi; simp
    · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
  rw [hupd, biGssmOp_zero_eq_biGssmMatrix_mulVec, biGssmOp_zero_eq_biGssmMatrix_mulVec,
    Matrix.mulVec_add, Pi.add_apply, add_sub_cancel_left, Matrix.mulVec_single]
  simp [mul_comm]

/-- **Global coordinate sensitivity (Proposition 3)**: whenever every entry of
`biGssmMatrix P₁ P₂` is nonzero in a commutative ring without zero divisors, changing any single
input coordinate `s` by a nonzero perturbation `δ ≠ 0` strictly alters every output coordinate
`t`. -/
theorem biGssmOp_zero_coord_sensitive {R : Type*} [CommRing R] [NoZeroDivisors R] {T N : ℕ}
    {P₁ P₂ : DiscreteSsmCoeffs R T N} (hmat : ∀ t s : Fin T, biGssmMatrix P₁ P₂ t s ≠ 0)
    (t s : Fin T) (z : Fin T → R) {δ : R} (hδ : δ ≠ 0) :
    biGssmOp P₁ P₂ 0 0 (Function.update z s (z s + δ)) t ≠ biGssmOp P₁ P₂ 0 0 z t := by
  intro heq
  have hsub := biGssmOp_zero_update_sub P₁ P₂ z t s δ
  rw [heq, sub_self] at hsub
  exact mul_ne_zero (hmat t s) hδ hsub.symm

end CoordinateSensitivity

/-! ### Initial-state matrix representation and erratum counterexamples -/

section InitialStateRepresentation

variable {R : Type*} [CommRing R]

/-- Initial-state response matrix $\mathbf{S} \in R^{T \times N}$ of the discrete SSM, whose
$t$-th row is the $1 \times N$ row vector $\mathbf{C}_{t+1} \mathbf{A}^\times_{(t+1):0}$. -/
def ssmInitMatrix {T N : ℕ} (P : DiscreteSsmCoeffs R T N) : Matrix (Fin T) (Fin N) R :=
  Matrix.of fun t k ↦ (P.C t ᵥ* ssmTransitionProd P (t.1 + 1) 0) k

/-- Defining expression for `ssmInitMatrix`. -/
theorem ssmInitMatrix_def {T N : ℕ} (P : DiscreteSsmCoeffs R T N) :
    ssmInitMatrix P = Matrix.of fun t k ↦ (P.C t ᵥ* ssmTransitionProd P (t.1 + 1) 0) k := by rfl

/-- Entrywise formula for `ssmInitMatrix`. -/
@[simp, grind =]
lemma ssmInitMatrix_apply {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (t : Fin T) (k : Fin N) :
    ssmInitMatrix P t k = (P.C t ᵥ* ssmTransitionProd P (t.1 + 1) 0) k := by rfl

/-- Initial-state response matrix $\mathbf{V}^\kappa_{\mathrm{rep}} = \mathbf{R}_\kappa^{-1}
\mathbf{S} \in R^{T \times N}$ for the GSSM module. -/
noncomputable def gssmInitMatrix {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    (Rκ : Matrix (Fin T) (Fin T) R) : Matrix (Fin T) (Fin N) R :=
  Rκ⁻¹ * ssmInitMatrix P

/-- Defining expression for `gssmInitMatrix`. -/
theorem gssmInitMatrix_def {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    (Rκ : Matrix (Fin T) (Fin T) R) :
    gssmInitMatrix P Rκ = Rκ⁻¹ * ssmInitMatrix P := by rfl

/-- Matrix-vector representation of `ssmOp` with general initial state $\mathbf{h}_0$. -/
theorem ssmOp_eq_ssmMatrix_mulVec_add_ssmInitMatrix {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    (h₀ : Fin N → R) (x : Fin T → R) :
    ssmOp P h₀ x = ssmMatrix P *ᵥ x + ssmInitMatrix P *ᵥ h₀ := by
  ext t
  rw [ssmOp_eq_ssmMatrix_mulVec_add_init P, Pi.add_apply, Matrix.dotProduct_mulVec]
  congr 1

/-- Repaired affine matrix representation of the GSSM module with general initial state
$\mathbf{h}_0$: $\mathrm{GSSM}(\mathbf{A}, \mathbf{B}, \mathbf{C}, \kappa)(\mathbf{z},
\mathbf{h}_0) = \mathbf{U}^\kappa \mathbf{z} + (\mathbf{R}_\kappa^{-1} \mathbf{S})
\mathbf{h}_0$. -/
theorem gssmOp_eq_gssmMatrix_add_gssmInitMatrix {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    (Rκ : Matrix (Fin T) (Fin T) R) (h₀ : Fin N → R) (z : Fin T → R) :
    gssmOp P Rκ h₀ z = gssmMatrix P Rκ *ᵥ z + gssmInitMatrix P Rκ *ᵥ h₀ := by
  rw [gssmOp_def P, scanRecover_def, scanExchange_def,
    ssmOp_eq_ssmMatrix_mulVec_add_ssmInitMatrix P, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, gssmMatrix_def P, gssmInitMatrix_def P,
    Matrix.mul_assoc]

/-- The $T \times (T N)$ block-diagonal matrix $\mathrm{diag}(\mathbf{C}_1
\mathbf{A}^\times_{1:0}, \dots, \mathbf{C}_T \mathbf{A}^\times_{T:0})$ formed from the
$1 \times N$ row blocks. -/
def ssmBlockDiagInitMatrix {T N : ℕ} (P : DiscreteSsmCoeffs R T N) :
    Matrix (Fin T) (Fin T × Fin N) R :=
  Matrix.of fun t p ↦ if t = p.1 then (P.C t ᵥ* ssmTransitionProd P (t.1 + 1) 0) p.2 else 0

/-- Defining expression for `ssmBlockDiagInitMatrix`. -/
theorem ssmBlockDiagInitMatrix_def {T N : ℕ} (P : DiscreteSsmCoeffs R T N) :
    ssmBlockDiagInitMatrix P =
      Matrix.of fun t p ↦
        if t = p.1 then (P.C t ᵥ* ssmTransitionProd P (t.1 + 1) 0) p.2 else 0 := by rfl

/-- Entrywise formula for `ssmBlockDiagInitMatrix`. -/
@[simp, grind =]
lemma ssmBlockDiagInitMatrix_apply {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (t : Fin T)
    (p : Fin T × Fin N) :
    ssmBlockDiagInitMatrix P t p =
      if t = p.1 then (P.C t ᵥ* ssmTransitionProd P (t.1 + 1) 0) p.2 else 0 := by rfl

/-- On the $T$-fold replicated initial-state vector $p \mapsto h_0(p_2)$ in $R^{T \times N}$, the
block-diagonal matrix product recovers `gssmInitMatrix P Rκ *ᵥ h₀`. -/
theorem gssmInitMatrix_mulVec_eq_blockDiag {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    (Rκ : Matrix (Fin T) (Fin T) R) (h₀ : Fin N → R) :
    (Rκ⁻¹ * ssmBlockDiagInitMatrix P) *ᵥ (fun p : Fin T × Fin N ↦ h₀ p.2) =
      gssmInitMatrix P Rκ *ᵥ h₀ := by
  have hblk :
      ssmBlockDiagInitMatrix P *ᵥ (fun p : Fin T × Fin N ↦ h₀ p.2) = ssmInitMatrix P *ᵥ h₀ := by
    ext t
    simp only [Matrix.mulVec, dotProduct, ssmBlockDiagInitMatrix_apply, ssmInitMatrix_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hst
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hts
      · exact absurd hts.symm hst
      · exact zero_mul _
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  rw [← Matrix.mulVec_mulVec, hblk, Matrix.mulVec_mulVec, gssmInitMatrix_def]

end InitialStateRepresentation

section ErratumCounterexamples

/-- For $T \ge 2$ and $N \ge 1$, the column cardinality $T N$ of the block-diagonal matrix
`ssmBlockDiagInitMatrix P` differs from the dimension $N$ of $\mathbf{h}_0 \in R^N$. -/
theorem prop5_blockDiag_colCard_ne {T N : ℕ} (hT : 2 ≤ T) (hN : 1 ≤ N) :
    Fintype.card (Fin T × Fin N) ≠ Fintype.card (Fin N) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

/-- Even in the square case $T = N = 2$ with strictly contractive diagonal forgetting matrices
$\mathbf{A}_k = \mathrm{diag}(1/2, 1/4)$ having entries in $(0, 1)$, no $2 \times 2$ diagonal
matrix represents the initial-state map $\mathbf{h}_0 \mapsto
\mathrm{GSSM}(\mathbf{A}, \mathbf{B}, \mathbf{C}, \mathbf{I})(0, \mathbf{h}_0)$ in general. -/
theorem prop5_no_square_diag_represents_init :
    ∃ P : DiscreteSsmCoeffs ℝ 2 2,
      P.B ≠ 0 ∧ (∀ k, P.A k = Matrix.diagonal ![1 / 2, 1 / 4]) ∧
      (∀ k i, 0 < P.A k i i ∧ P.A k i i < 1) ∧ (∀ t, P.C t = ![1, 1]) ∧
      ¬ ∃ D : Matrix (Fin 2) (Fin 2) ℝ,
        D.IsDiag ∧ ∀ h₀ : Fin 2 → ℝ, gssmOp P 1 h₀ 0 = D *ᵥ h₀ := by
  let P : DiscreteSsmCoeffs ℝ 2 2 :=
    { A := fun _ ↦ Matrix.diagonal ![1 / 2, 1 / 4]
      B := fun _ ↦ ![1, 1]
      C := fun _ ↦ ![1, 1] }
  refine ⟨P, ?_, fun _ ↦ rfl, fun _ i ↦ by fin_cases i <;> norm_num [P], fun _ ↦ rfl, ?_⟩
  · intro hB
    have h0 := congrFun (congrFun hB 0) 0
    simp [P] at h0
  · rintro ⟨D, hD, heq⟩
    have hval := congrFun (heq ![0, 1]) 0
    rw [gssmOp_eq_gssmMatrix_add_gssmInitMatrix, Matrix.mulVec_zero, zero_add] at hval
    have hlhs : (gssmInitMatrix P 1 *ᵥ ![0, 1]) 0 = 1 / 4 := by
      rw [gssmInitMatrix_def, inv_one, Matrix.one_mul]
      have hrow : ssmInitMatrix P 0 = P.C 0 ᵥ* ssmTransitionProd P 1 0 :=
        funext fun k ↦ ssmInitMatrix_apply P 0 k
      change ssmInitMatrix P 0 ⬝ᵥ ![0, 1] = 1 / 4
      rw [hrow, ← Matrix.dotProduct_mulVec]
      have htr : ssmTransitionProd P 1 0 = Matrix.diagonal ![1 / 2, 1 / 4] := by
        rw [ssmTransitionProd_succ_left P (Nat.zero_le 0) (by decide), ssmTransitionProd_self,
          Matrix.mul_one]
      rw [htr]
      simp only [Matrix.mulVec_diagonal, P, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    have hrhs : (D *ᵥ ![0, 1]) 0 = 0 := by
      have h01 : D 0 1 = 0 := hD (by decide)
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01]
    rw [hlhs, hrhs] at hval
    norm_num at hval

end ErratumCounterexamples

/-! ### Non-vacuity witness -/

section NonVacuity

private def biGssmWitness₁ : DiscreteSsmCoeffs ℝ 3 2 where
  A := ![!![1, 1; 0, 1], !![2, 0; 1, 1], !![1, 2; 1, 3]]
  B := ![![1, 0], ![0, 1], ![1, 1]]
  C := ![![1, 1], ![1, 2], ![2, 1]]

private def biGssmWitness₂ : DiscreteSsmCoeffs ℝ 3 2 where
  A := ![!![1, 0; 1, 1], !![1, 1; 0, 2], !![2, 1; 1, 1]]
  B := ![![1, 1], ![1, 0], ![0, 1]]
  C := ![![1, 1], ![2, 1], ![1, 2]]

private lemma ssmMatrix_biGssmWitness₁_eq :
    ssmMatrix biGssmWitness₁ = !![1, 0, 0; 4, 2, 0; 13, 7, 3] := by
  have h21 : ssmTransitionProd biGssmWitness₁ 2 1 = !![2, 0; 1, 1] := by
    rw [ssmTransitionProd_succ_left _ (le_refl 1) (by decide), ssmTransitionProd_self,
      Matrix.mul_one]; rfl
  have h31 : ssmTransitionProd biGssmWitness₁ 3 1 = !![4, 2; 5, 3] := by
    rw [ssmTransitionProd_succ_left _ (by decide : 1 ≤ 2) (by decide), h21]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [biGssmWitness₁, Matrix.mul_apply, Fin.sum_univ_two]
  have h32 : ssmTransitionProd biGssmWitness₁ 3 2 = !![1, 2; 1, 3] := by
    rw [ssmTransitionProd_succ_left _ (le_refl 2) (by decide), ssmTransitionProd_self,
      Matrix.mul_one]; rfl
  ext i j
  fin_cases i <;> fin_cases j <;> try exact ssmMatrix_eq_zero_of_lt _ (by decide)
  · simp [ssmMatrix_apply, biGssmWitness₁, dotProduct, Fin.sum_univ_two]
  · rw [ssmMatrix_apply]
    change biGssmWitness₁.C 1 ⬝ᵥ (ssmTransitionProd biGssmWitness₁ 2 1 *ᵥ biGssmWitness₁.B 0) = 4
    rw [h21]; norm_num [biGssmWitness₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [ssmMatrix_apply, biGssmWitness₁, dotProduct, Fin.sum_univ_two]
  · rw [ssmMatrix_apply]
    change biGssmWitness₁.C 2 ⬝ᵥ (ssmTransitionProd biGssmWitness₁ 3 1 *ᵥ biGssmWitness₁.B 0) = 13
    rw [h31]; norm_num [biGssmWitness₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [ssmMatrix_apply]
    change biGssmWitness₁.C 2 ⬝ᵥ (ssmTransitionProd biGssmWitness₁ 3 2 *ᵥ biGssmWitness₁.B 1) = 7
    rw [h32]; norm_num [biGssmWitness₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [ssmMatrix_apply]
    change biGssmWitness₁.C 2 ⬝ᵥ (ssmTransitionProd biGssmWitness₁ 3 3 *ᵥ biGssmWitness₁.B 2) = 3
    rw [ssmTransitionProd_self, Matrix.one_mulVec]
    norm_num [biGssmWitness₁, dotProduct, Fin.sum_univ_two]

private lemma ssmMatrix_biGssmWitness₂_eq :
    ssmMatrix biGssmWitness₂ = !![2, 0, 0; 6, 2, 0; 14, 4, 2] := by
  have h21 : ssmTransitionProd biGssmWitness₂ 2 1 = !![1, 1; 0, 2] := by
    rw [ssmTransitionProd_succ_left _ (le_refl 1) (by decide), ssmTransitionProd_self,
      Matrix.mul_one]; rfl
  have h31 : ssmTransitionProd biGssmWitness₂ 3 1 = !![2, 4; 1, 3] := by
    rw [ssmTransitionProd_succ_left _ (by decide : 1 ≤ 2) (by decide), h21]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [biGssmWitness₂, Matrix.mul_apply, Fin.sum_univ_two]
  have h32 : ssmTransitionProd biGssmWitness₂ 3 2 = !![2, 1; 1, 1] := by
    rw [ssmTransitionProd_succ_left _ (le_refl 2) (by decide), ssmTransitionProd_self,
      Matrix.mul_one]; rfl
  ext i j
  fin_cases i <;> fin_cases j <;> try exact ssmMatrix_eq_zero_of_lt _ (by decide)
  · rw [ssmMatrix_apply]
    change biGssmWitness₂.C 0 ⬝ᵥ (ssmTransitionProd biGssmWitness₂ 1 1 *ᵥ biGssmWitness₂.B 0) = 2
    rw [ssmTransitionProd_self, Matrix.one_mulVec]
    norm_num [biGssmWitness₂, dotProduct, Fin.sum_univ_two]
  · rw [ssmMatrix_apply]
    change biGssmWitness₂.C 1 ⬝ᵥ (ssmTransitionProd biGssmWitness₂ 2 1 *ᵥ biGssmWitness₂.B 0) = 6
    rw [h21]; norm_num [biGssmWitness₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [ssmMatrix_apply, biGssmWitness₂, dotProduct, Fin.sum_univ_two]
  · rw [ssmMatrix_apply]
    change biGssmWitness₂.C 2 ⬝ᵥ (ssmTransitionProd biGssmWitness₂ 3 1 *ᵥ biGssmWitness₂.B 0) = 14
    rw [h31]; norm_num [biGssmWitness₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [ssmMatrix_apply]
    change biGssmWitness₂.C 2 ⬝ᵥ (ssmTransitionProd biGssmWitness₂ 3 2 *ᵥ biGssmWitness₂.B 1) = 4
    rw [h32]; norm_num [biGssmWitness₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [ssmMatrix_apply]
    change biGssmWitness₂.C 2 ⬝ᵥ (ssmTransitionProd biGssmWitness₂ 3 3 *ᵥ biGssmWitness₂.B 2) = 2
    rw [ssmTransitionProd_self, Matrix.one_mulVec]
    norm_num [biGssmWitness₂, dotProduct, Fin.sum_univ_two]

private lemma biGssmMatrix_witness_eq :
    biGssmMatrix biGssmWitness₁ biGssmWitness₂ = !![3, 4, 14; 4, 4, 6; 13, 7, 5] := by
  rw [biGssmMatrix_def, gssmMatrix_idScanMatrix, gssmMatrix_revScanMatrix,
    ssmMatrix_biGssmWitness₁_eq, ssmMatrix_biGssmWitness₂_eq]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Fin.rev]

/-- Non-vacuity witness for the bidirectional two-GSSM module over $\mathbb{R}$ ($T = 3,
N = 2$): exhibits distinct non-diagonal time-varying coefficients `P₁ ≠ P₂`, nonzero initial
states and input, strictly positive entries everywhere in `biGssmMatrix P₁ P₂`, exact zero-state
kernel agreement, and affine initial-state decomposition. -/
theorem exists_nontrivial_biGssm_witness :
    ∃ (P₁ P₂ : DiscreteSsmCoeffs ℝ 3 2) (h₀₁ h₀₂ : Fin 2 → ℝ) (z : Fin 3 → ℝ),
      P₁ ≠ P₂ ∧ P₁.A 0 ≠ P₁.A 1 ∧ P₂.A 0 ≠ P₂.A 1 ∧
      h₀₁ ≠ 0 ∧ h₀₂ ≠ 0 ∧ z ≠ 0 ∧
      biGssmMatrix P₁ P₂ = !![3, 4, 14; 4, 4, 6; 13, 7, 5] ∧
      (∀ t s : Fin 3, 0 < biGssmMatrix P₁ P₂ t s) ∧
      biGssmOp P₁ P₂ 0 0 z = ![53, 30, 42] ∧
      biGssmOp P₁ P₂ h₀₁ h₀₂ z =
        biGssmMatrix P₁ P₂ *ᵥ z +
          gssmInitMatrix P₁ idScanMatrix *ᵥ h₀₁ +
          gssmInitMatrix P₂ revScanMatrix *ᵥ h₀₂ := by
  refine ⟨biGssmWitness₁, biGssmWitness₂, ![1, 1], ![1, 2], ![1, 2, 3],
    ?_, ?_, ?_, ?_, ?_, ?_, biGssmMatrix_witness_eq, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun P ↦ P.A 0 0 1) h
    norm_num [biGssmWitness₁, biGssmWitness₂] at h0
  · intro h; have h0 := congrFun (congrFun h 0) 0; norm_num [biGssmWitness₁] at h0
  · intro h; have h0 := congrFun (congrFun h 0) 1; norm_num [biGssmWitness₂] at h0
  · intro h; have h0 := congrFun h 0; norm_num at h0
  · intro h; have h0 := congrFun h 0; norm_num at h0
  · intro h; have h0 := congrFun h 0; norm_num at h0
  · intro t s; rw [biGssmMatrix_witness_eq]; fin_cases t <;> fin_cases s <;> norm_num
  · rw [biGssmOp_zero_eq_biGssmMatrix_mulVec, biGssmMatrix_witness_eq]
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [biGssmOp_def, gssmOp_eq_gssmMatrix_add_gssmInitMatrix,
      gssmOp_eq_gssmMatrix_add_gssmInitMatrix, biGssmMatrix_def, Matrix.add_mulVec]; abel

end NonVacuity

end

end Papers.arxiv_2409_16592
