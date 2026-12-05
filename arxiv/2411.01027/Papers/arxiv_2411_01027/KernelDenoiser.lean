module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Sinha, Kunal N Chaudhury, "On the
   Strong Convexity of PnP Regularization Using Linear Denoisers", arXiv:2411.01027 (v1),
   https://arxiv.org/abs/2411.01027v1, DOI: https://doi.org/10.1109/LSP.2024.3475913. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.Optimization.FirstOrder.VariableMetricProx
public import Papers.arxiv_2411_01027.SymmetricStrongConvexity

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Strong Convexity of PnP Regularization Using Kernel Denoisers

This module formalizes Section 2 (`\eqref{ip}`, `\eqref{gradD}`) and Section 3.2 of Arghya Sinha
and Kunal N. Chaudhury, *"On the Strong Convexity of PnP Regularization Using Linear Denoisers"*
(`arXiv:2411.01027v1`) using canonical `PaperLib` carriers (`TauCeti.IsStronglyConvexWrt`,
`Matrix.weightedNorm`, `TauCeti.IsStrongConvexEReal`, `TauCeti.variableMetricProx`, and
`Optimization.leastSquaresObj`).

## Main declarations

- `Papers.arxiv_2411_01027.IsKernelMatrix`: positive-semidefinite entrywise nonnegative real
  matrices with strictly positive diagonal entries.
- `Papers.arxiv_2411_01027.kernelRowSum`, `Papers.arxiv_2411_01027.kernelNormDiag`,
  `Papers.arxiv_2411_01027.kernelNormDiagSqrt`,
  `Papers.arxiv_2411_01027.kernelNormDiagInvSqrt`,
  `Papers.arxiv_2411_01027.kernelDenoiser`, `Papers.arxiv_2411_01027.symmKernelMatrix`:
  the normalizing diagonal matrix `D = diag(K e)`, its square root `D^{1/2}`, its inverse square
  root `D^{-1/2}`, the nonsymmetric kernel denoiser `W = D⁻¹ K`, and the symmetric similarity
  conjugate `W_s = D^{-1/2} K D^{-1/2}` (`\eqref{def:Ws}`).
- `Papers.arxiv_2411_01027.kernelInner` and `Papers.arxiv_2411_01027.kernelGrad`:
  the `D`-weighted inner product `⟨x, y⟩_D = xᵀ D y` (`\eqref{ip}`) and `D`-weighted gradient
  `∇_D f = D⁻¹ ∇f` (`\eqref{gradD}`).
- `Papers.arxiv_2411_01027.kernelDenoiserReg`,
  `Papers.arxiv_2411_01027.kernelDenoiser_mulVec_mem_variableMetricProxSet`, and
  `Papers.arxiv_2411_01027.variableMetricProx_kernelDenoiserReg`: Proposition 3.1, showing
  `W = prox_{φ_W, ‖·‖_D}` on `(ℝⁿ, ⟨·, ·⟩_D)`.
- `Papers.arxiv_2411_01027.isStronglyConvexWrt_weightedNorm_iff_isStrongConvexEReal_comp_inv`,
  `Papers.arxiv_2411_01027.exists_isStronglyConvexWrt_kernelNormDiag_iff`,
  `Papers.arxiv_2411_01027.existsUnique_isMinOn_of_isStronglyConvexWrt`,
  `Papers.arxiv_2411_01027.kernelPnPObj`, and
  `Papers.arxiv_2411_01027.exists_isStronglyConvexWrt_kernelPnPObj_iff`:
  `TauCeti.IsStronglyConvexWrt` bridges, `M`-weighted Theorem 3.1, and Theorem 3.3, proving
  `ℓ_A + λ φ_W` is strongly convex on `(ℝⁿ, ⟨·, ·⟩_D)` iff
  `N(A) ∩ fix(W) = {0}`.
- `Papers.arxiv_2411_01027.exists_isStronglyConvexWrt_kernelPnPObj_inpainting`,
  `Papers.arxiv_2411_01027.exists_isStronglyConvexWrt_kernelPnPObj_deblurring`,
  `Papers.arxiv_2411_01027.exists_isStronglyConvexWrt_kernelPnPObj_of_nonneg_nonzero`, and
  `Papers.arxiv_2411_01027.exists_isStronglyConvexWrt_kernelPnPObj_superresolution`:
  repaired Corollary 3.2 including `K.IsIrreducible`.
- `Papers.arxiv_2411_01027.kernel_cor_missing_irreducible_counterexample` and
  `Papers.arxiv_2411_01027.kernelDenoiser_fin_two_nonsym_witness`: counterexample to the
  unrepaired statement of Corollary 3.2 (`K = I₂`, `A = [1, 0]`) and a nonsymmetric `2 × 2`
  kernel witness (`K = [[3, 1], [1, 2]]`).

## Source correspondence

- `mansucript.tex`, `\eqref{ip}` and `\eqref{gradD}`: `kernelInner`, `kernelGrad`,
  `IsKernelMatrix.kernelInner_kernelGrad_leastSquaresObj`.
- `mansucript.tex`, `\eqref{def:Ws}`: `kernelNormDiag`, `kernelDenoiser`, `symmKernelMatrix`,
  `IsKernelMatrix.kernelDenoiser_eq_conj`,
  `IsKernelMatrix.isSymmContractionMatrix_symmKernelMatrix`.
- `mansucript.tex`, Proposition 3.1 (`\label{prop:proxkernelW}`, `\eqref{def:proxWker}`):
  `kernelDenoiserReg`, `kernelDenoiser_mulVec_mem_variableMetricProxSet`,
  `variableMetricProx_kernelDenoiserReg`.
- `mansucript.tex`, Theorem 3.3 (`\label{thm:SCnonsym}`, `\eqref{def:f}`): `kernelPnPObj`,
  `exists_isStronglyConvexWrt_kernelPnPObj_iff`.
- `mansucript.tex`, Corollary 3.2: repaired with `K.IsIrreducible` in
  `exists_isStronglyConvexWrt_kernelPnPObj_of_isIrreducible_of_allOnes_ne_zero` and
  the inpainting/deblurring/superresolution specializations.

## Formalization Notes

- `mansucript.tex`, Corollary 3.2 (lines 420–423): the source omits the irreducibility hypothesis
  on `K` (or `W`), which is required so that `fix(W) = span {e}`. For `K = I₂` and `A = [1, 0]`
  (`kernel_cor_missing_irreducible_counterexample`), `K` is positive definite, entrywise
  nonnegative with positive diagonal, and `A` is a valid inpainting matrix, yet `fix(W) = ℝ²`
  intersects `N(A)` nontrivially along `(0, 1)ᵀ`, so `ℓ_A + λ φ_W` is not strongly convex.
-/

public section

open Filter Set Topology PaperLib
open scoped Matrix NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2411_01027

/-! ### Kernel Matrices, Normalizing Diagonal `D`, and Symmetric Similarity `W_s` -/

section KernelMatrices

variable {n : ℕ}

/-- A square real matrix `K : Matrix (Fin n) (Fin n) ℝ` is a *kernel matrix* if it is positive
semidefinite, entrywise nonnegative, and has strictly positive diagonal entries. -/
def IsKernelMatrix (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  K.PosSemidef ∧ (∀ i j, 0 ≤ K i j) ∧ ∀ i, 0 < K i i

/-- Definitional unfolding of `IsKernelMatrix`. -/
theorem isKernelMatrix_def (K : Matrix (Fin n) (Fin n) ℝ) :
    IsKernelMatrix K = (K.PosSemidef ∧ (∀ i j, 0 ≤ K i j) ∧ ∀ i, 0 < K i i) := by
  rfl

/-- Logical equivalence characterizing `IsKernelMatrix`. -/
@[simp, grind =]
theorem isKernelMatrix_iff {K : Matrix (Fin n) (Fin n) ℝ} :
    IsKernelMatrix K ↔ K.PosSemidef ∧ (∀ i j, 0 ≤ K i j) ∧ ∀ i, 0 < K i i := by
  rfl

/-- A kernel matrix is positive semidefinite. -/
theorem IsKernelMatrix.posSemidef {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K) :
    K.PosSemidef :=
  hK.1

/-- A kernel matrix is Hermitian (symmetric). -/
theorem IsKernelMatrix.isHermitian {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K) :
    K.IsHermitian :=
  hK.1.isHermitian

/-- Every entry of a kernel matrix is nonnegative. -/
theorem IsKernelMatrix.nonneg {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (i j : Fin n) : 0 ≤ K i j :=
  hK.2.1 i j

/-- Every diagonal entry of a kernel matrix is strictly positive. -/
theorem IsKernelMatrix.diag_pos {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (i : Fin n) : 0 < K i i :=
  hK.2.2 i

/-- Row sum vector `(K e)_i = ∑ j, K i j` for normalizing a kernel matrix. -/
noncomputable def kernelRowSum (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, K i j

/-- Definitional unfolding of `kernelRowSum`. -/
theorem kernelRowSum_def (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    kernelRowSum K i = ∑ j : Fin n, K i j := by
  rfl

/-- Each row sum of a kernel matrix is strictly positive. -/
theorem IsKernelMatrix.kernelRowSum_pos {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (i : Fin n) : 0 < kernelRowSum K i := by
  have hle : K i i ≤ kernelRowSum K i :=
    Finset.single_le_sum (fun j _ ↦ hK.nonneg i j) (Finset.mem_univ i)
  exact lt_of_lt_of_le (hK.diag_pos i) hle

/-- Each row sum of a kernel matrix is nonzero. -/
theorem IsKernelMatrix.kernelRowSum_ne_zero {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (i : Fin n) : kernelRowSum K i ≠ 0 :=
  (hK.kernelRowSum_pos i).ne'

/-- The normalizing diagonal matrix `D = diag(K e)`. -/
noncomputable def kernelNormDiag (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (kernelRowSum K)

/-- Definitional unfolding of `kernelNormDiag`. -/
theorem kernelNormDiag_def (K : Matrix (Fin n) (Fin n) ℝ) :
    kernelNormDiag K = Matrix.diagonal (kernelRowSum K) := by
  rfl

/-- Entry formula for `kernelNormDiag K`. -/
@[simp]
theorem kernelNormDiag_apply (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    kernelNormDiag K i j = if i = j then kernelRowSum K i else 0 := by
  rw [kernelNormDiag_def, Matrix.diagonal_apply]

/-- For a kernel matrix `K`, `kernelNormDiag K` is positive definite. -/
theorem IsKernelMatrix.posDef_kernelNormDiag {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) : (kernelNormDiag K).PosDef :=
  Matrix.PosDef.diagonal hK.kernelRowSum_pos

/-- For a kernel matrix `K`, `kernelNormDiag K` is invertible. -/
theorem IsKernelMatrix.isUnit_kernelNormDiag {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) : IsUnit (kernelNormDiag K) :=
  Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr
    (hK.kernelRowSum_ne_zero i))

/-- Entrywise formula for `(kernelNormDiag K)⁻¹` when `K` is a kernel matrix. -/
theorem IsKernelMatrix.kernelNormDiag_inv_eq {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) :
    (kernelNormDiag K)⁻¹ = Matrix.diagonal (fun i ↦ (kernelRowSum K i)⁻¹) :=
  Matrix.inv_eq_right_inv (by
    rw [kernelNormDiag_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    exact mul_inv_cancel₀ (hK.kernelRowSum_ne_zero i))

/-- The diagonal square root `D^{1/2} = diag(i ↦ √(kernelRowSum K i))`. -/
noncomputable def kernelNormDiagSqrt (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (kernelRowSum K i))

/-- Definitional unfolding of `kernelNormDiagSqrt`. -/
theorem kernelNormDiagSqrt_def (K : Matrix (Fin n) (Fin n) ℝ) :
    kernelNormDiagSqrt K = Matrix.diagonal (fun i ↦ Real.sqrt (kernelRowSum K i)) := by
  rfl

/-- Entry formula for `kernelNormDiagSqrt K`. -/
@[simp]
theorem kernelNormDiagSqrt_apply (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    kernelNormDiagSqrt K i j = if i = j then Real.sqrt (kernelRowSum K i) else 0 := by
  rw [kernelNormDiagSqrt_def, Matrix.diagonal_apply]

/-- For a kernel matrix `K`, `kernelNormDiagSqrt K` is symmetric (`(D^{1/2})ᵀ = D^{1/2}`). -/
@[simp]
theorem kernelNormDiagSqrt_transpose (K : Matrix (Fin n) (Fin n) ℝ) :
    (kernelNormDiagSqrt K)ᵀ = kernelNormDiagSqrt K := by
  rw [kernelNormDiagSqrt_def, Matrix.diagonal_transpose]

/-- For a kernel matrix `K`, `kernelNormDiagSqrt K` is positive definite. -/
theorem IsKernelMatrix.posDef_kernelNormDiagSqrt {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) : (kernelNormDiagSqrt K).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ Real.sqrt_pos.mpr (hK.kernelRowSum_pos i)

/-- For a kernel matrix `K`, `kernelNormDiagSqrt K` is invertible. -/
theorem IsKernelMatrix.isUnit_kernelNormDiagSqrt {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) : IsUnit (kernelNormDiagSqrt K) :=
  Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr
    (Real.sqrt_pos.mpr (hK.kernelRowSum_pos i)).ne')

/-- For a kernel matrix `K`, `D^{1/2} * D^{1/2} = D`. -/
theorem IsKernelMatrix.kernelNormDiagSqrt_mul_self {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) : kernelNormDiagSqrt K * kernelNormDiagSqrt K = kernelNormDiag K := by
  rw [kernelNormDiagSqrt_def, Matrix.diagonal_mul_diagonal, kernelNormDiag_def]
  congr 1
  ext i
  exact Real.mul_self_sqrt (hK.kernelRowSum_pos i).le

/-- Gram factorization `(D^{1/2})ᵀ * D^{1/2} = D` for a kernel matrix `K`. -/
theorem IsKernelMatrix.transpose_kernelNormDiagSqrt_mul_self {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) :
    (kernelNormDiagSqrt K)ᵀ * kernelNormDiagSqrt K = kernelNormDiag K := by
  rw [kernelNormDiagSqrt_transpose, hK.kernelNormDiagSqrt_mul_self]

/-- The diagonal inverse square root `D^{-1/2} = diag(i ↦ (√(kernelRowSum K i))⁻¹)`. -/
noncomputable def kernelNormDiagInvSqrt (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (kernelRowSum K i))⁻¹)

/-- Definitional unfolding of `kernelNormDiagInvSqrt`. -/
theorem kernelNormDiagInvSqrt_def (K : Matrix (Fin n) (Fin n) ℝ) :
    kernelNormDiagInvSqrt K = Matrix.diagonal (fun i ↦ (Real.sqrt (kernelRowSum K i))⁻¹) := by
  rfl

/-- Entry formula for `kernelNormDiagInvSqrt K`. -/
@[simp]
theorem kernelNormDiagInvSqrt_apply (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    kernelNormDiagInvSqrt K i j = if i = j then (Real.sqrt (kernelRowSum K i))⁻¹ else 0 := by
  rw [kernelNormDiagInvSqrt_def, Matrix.diagonal_apply]

/-- For any `K`, `(D^{-1/2})ᵀ = D^{-1/2}`. -/
@[simp]
theorem kernelNormDiagInvSqrt_transpose (K : Matrix (Fin n) (Fin n) ℝ) :
    (kernelNormDiagInvSqrt K)ᵀ = kernelNormDiagInvSqrt K := by
  rw [kernelNormDiagInvSqrt_def, Matrix.diagonal_transpose]

/-- For a kernel matrix `K`, `kernelNormDiagInvSqrt K` is positive definite. -/
theorem IsKernelMatrix.posDef_kernelNormDiagInvSqrt {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) : (kernelNormDiagInvSqrt K).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hK.kernelRowSum_pos i))

/-- For a kernel matrix `K`, `kernelNormDiagInvSqrt K` is invertible. -/
theorem IsKernelMatrix.isUnit_kernelNormDiagInvSqrt {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) : IsUnit (kernelNormDiagInvSqrt K) :=
  Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr
    (inv_pos.mpr (Real.sqrt_pos.mpr (hK.kernelRowSum_pos i))).ne')

/-- For a kernel matrix `K`, `(kernelNormDiagSqrt K)⁻¹ = kernelNormDiagInvSqrt K`. -/
theorem IsKernelMatrix.kernelNormDiagSqrt_inv {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) : (kernelNormDiagSqrt K)⁻¹ = kernelNormDiagInvSqrt K :=
  Matrix.inv_eq_right_inv (by
    rw [kernelNormDiagSqrt_def, kernelNormDiagInvSqrt_def, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    ext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hK.kernelRowSum_pos i)).ne')

/-- For a kernel matrix `K`, `(kernelNormDiagInvSqrt K)⁻¹ = kernelNormDiagSqrt K`. -/
theorem IsKernelMatrix.kernelNormDiagInvSqrt_inv {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) : (kernelNormDiagInvSqrt K)⁻¹ = kernelNormDiagSqrt K :=
  Matrix.inv_eq_right_inv (by
    rw [kernelNormDiagInvSqrt_def, kernelNormDiagSqrt_def, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    ext i
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hK.kernelRowSum_pos i)).ne')

/-- For a kernel matrix `K`, `D^{-1/2} * D^{-1/2} = D⁻¹`. -/
theorem IsKernelMatrix.kernelNormDiagInvSqrt_mul_self {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) :
    kernelNormDiagInvSqrt K * kernelNormDiagInvSqrt K = (kernelNormDiag K)⁻¹ := by
  rw [kernelNormDiagInvSqrt_def, Matrix.diagonal_mul_diagonal, hK.kernelNormDiag_inv_eq]
  congr 1
  ext i
  rw [← mul_inv, Real.mul_self_sqrt (hK.kernelRowSum_pos i).le]

/-- Product identity `D^{1/2} * D^{-1/2} = 1` for a kernel matrix `K`. -/
theorem IsKernelMatrix.kernelNormDiagSqrt_mul_invSqrt {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) :
    kernelNormDiagSqrt K * kernelNormDiagInvSqrt K = 1 := by
  rw [kernelNormDiagSqrt_def, kernelNormDiagInvSqrt_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  ext i
  exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hK.kernelRowSum_pos i)).ne'

/-- Product identity `D^{-1/2} * D^{1/2} = 1` for a kernel matrix `K`. -/
theorem IsKernelMatrix.kernelNormDiagInvSqrt_mul_sqrt {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) :
    kernelNormDiagInvSqrt K * kernelNormDiagSqrt K = 1 := by
  rw [kernelNormDiagInvSqrt_def, kernelNormDiagSqrt_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  ext i
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hK.kernelRowSum_pos i)).ne'

/-- Product identity `D^{1/2} * D⁻¹ = D^{-1/2}` for a kernel matrix `K`. -/
theorem IsKernelMatrix.kernelNormDiagSqrt_mul_inv {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) :
    kernelNormDiagSqrt K * (kernelNormDiag K)⁻¹ = kernelNormDiagInvSqrt K := by
  rw [← hK.kernelNormDiagInvSqrt_mul_self, ← Matrix.mul_assoc,
    hK.kernelNormDiagSqrt_mul_invSqrt, Matrix.one_mul]

/-- The row-normalized *kernel denoiser* `W = D⁻¹ K`. -/
noncomputable def kernelDenoiser (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (kernelNormDiag K)⁻¹ * K

/-- Definitional unfolding of `kernelDenoiser`. -/
theorem kernelDenoiser_def (K : Matrix (Fin n) (Fin n) ℝ) :
    kernelDenoiser K = (kernelNormDiag K)⁻¹ * K := by
  rfl

/-- Entrywise formula `W_{ij} = K_{ij} / (K e)_i` for a kernel denoiser. -/
theorem IsKernelMatrix.kernelDenoiser_apply {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (i j : Fin n) :
    kernelDenoiser K i j = (kernelRowSum K i)⁻¹ * K i j := by
  rw [kernelDenoiser_def, hK.kernelNormDiag_inv_eq, Matrix.diagonal_mul]

/-- Every entry of a kernel denoiser is nonnegative. -/
theorem IsKernelMatrix.kernelDenoiser_nonneg {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) (i j : Fin n) : 0 ≤ kernelDenoiser K i j := by
  rw [hK.kernelDenoiser_apply]
  exact mul_nonneg (inv_nonneg.mpr (hK.kernelRowSum_pos i).le) (hK.nonneg i j)

/-- A kernel denoiser is row-stochastic (`W e = e`). -/
theorem IsKernelMatrix.kernelDenoiser_mulVec_one {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) :
    kernelDenoiser K *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one, hK.kernelDenoiser_apply]
  rw [← Finset.mul_sum, ← kernelRowSum_def, inv_mul_cancel₀ (hK.kernelRowSum_ne_zero i)]

/-- The symmetric similarity conjugate `W_s := D^{-1/2} K D^{-1/2}` (`\eqref{def:Ws}`). -/
noncomputable def symmKernelMatrix (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  kernelNormDiagInvSqrt K * K * kernelNormDiagInvSqrt K

/-- Definitional unfolding of `symmKernelMatrix`. -/
theorem symmKernelMatrix_def (K : Matrix (Fin n) (Fin n) ℝ) :
    symmKernelMatrix K = kernelNormDiagInvSqrt K * K * kernelNormDiagInvSqrt K := by
  rfl

/-- Similarity identity `W = D^{-1/2} W_s D^{1/2}` (`\eqref{def:Ws}`). -/
theorem IsKernelMatrix.kernelDenoiser_eq_conj {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) :
    kernelDenoiser K = kernelNormDiagInvSqrt K * symmKernelMatrix K * kernelNormDiagSqrt K := by
  calc kernelDenoiser K
      = (kernelNormDiagInvSqrt K * kernelNormDiagInvSqrt K) * K := by
        rw [kernelDenoiser_def, hK.kernelNormDiagInvSqrt_mul_self]
    _ = kernelNormDiagInvSqrt K * (kernelNormDiagInvSqrt K * K) *
          (kernelNormDiagInvSqrt K * kernelNormDiagSqrt K) := by
        rw [hK.kernelNormDiagInvSqrt_mul_sqrt, Matrix.mul_one, Matrix.mul_assoc]
    _ = kernelNormDiagInvSqrt K * symmKernelMatrix K * kernelNormDiagSqrt K := by
        rw [symmKernelMatrix_def]
        simp only [Matrix.mul_assoc]

/-- Inverse similarity identity `W_s = D^{1/2} W D^{-1/2}`. -/
theorem IsKernelMatrix.symmKernelMatrix_eq_conj {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) :
    symmKernelMatrix K = kernelNormDiagSqrt K * kernelDenoiser K * kernelNormDiagInvSqrt K := by
  calc symmKernelMatrix K
      = kernelNormDiagInvSqrt K * K * kernelNormDiagInvSqrt K := symmKernelMatrix_def K
    _ = (kernelNormDiagSqrt K * (kernelNormDiag K)⁻¹) * K * kernelNormDiagInvSqrt K := by
        rw [hK.kernelNormDiagSqrt_mul_inv]
    _ = kernelNormDiagSqrt K * kernelDenoiser K * kernelNormDiagInvSqrt K := by
        rw [kernelDenoiser_def]
        simp only [Matrix.mul_assoc]

/-- Intertwining identity `D^{1/2} W = W_s D^{1/2}`. -/
theorem IsKernelMatrix.kernelNormDiagSqrt_mul_kernelDenoiser {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) :
    kernelNormDiagSqrt K * kernelDenoiser K = symmKernelMatrix K * kernelNormDiagSqrt K := by
  calc kernelNormDiagSqrt K * kernelDenoiser K
      = kernelNormDiagSqrt K * (kernelNormDiagInvSqrt K * symmKernelMatrix K *
          kernelNormDiagSqrt K) := by rw [hK.kernelDenoiser_eq_conj]
    _ = (kernelNormDiagSqrt K * kernelNormDiagInvSqrt K) * symmKernelMatrix K *
          kernelNormDiagSqrt K := by simp only [Matrix.mul_assoc]
    _ = symmKernelMatrix K * kernelNormDiagSqrt K := by
        rw [hK.kernelNormDiagSqrt_mul_invSqrt, Matrix.one_mul]

/-- The symmetric conjugate `W_s = D^{-1/2} K D^{-1/2}` is positive semidefinite. -/
theorem IsKernelMatrix.posSemidef_symmKernelMatrix {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) : (symmKernelMatrix K).PosSemidef := by
  rw [symmKernelMatrix_def]
  have hconj : (kernelNormDiagInvSqrt K)ᴴ = kernelNormDiagInvSqrt K := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, kernelNormDiagInvSqrt_transpose]
  simpa only [hconj, Matrix.mul_assoc] using
    hK.posSemidef.conjTranspose_mul_mul_same (kernelNormDiagInvSqrt K)

/-- For a kernel matrix `K`, `W_s = D^{-1/2} K D^{-1/2}` is a symmetric contraction matrix
(`W_s ∈ 𝕊ⁿ`, `σ(W_s) ⊂ [0, 1]`). -/
theorem IsKernelMatrix.isSymmContractionMatrix_symmKernelMatrix {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) : IsSymmContractionMatrix (symmKernelMatrix K) := by
  have hPSD := hK.posSemidef_symmKernelMatrix
  have hWs := hPSD.isHermitian
  refine ⟨hWs, fun i ↦ ⟨hPSD.eigenvalues_nonneg i, ?_⟩⟩
  set v : EuclideanSpace ℝ (Fin n) := hWs.eigenvectorBasis i
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := hWs.eigenvectorBasis.orthonormal.1 i
    rw [show hWs.eigenvectorBasis i = v from rfl, h0, norm_zero] at h1
    exact zero_ne_one h1
  have hv_eig : symmKernelMatrix K *ᵥ v.ofLp = hWs.eigenvalues i • v.ofLp :=
    hWs.mulVec_eigenvectorBasis i
  set u : Fin n → ℝ := kernelNormDiagInvSqrt K *ᵥ v.ofLp
  have hu_ne : u ≠ 0 := by
    intro h0
    have hv0 : v.ofLp = 0 := by
      calc v.ofLp = (kernelNormDiagSqrt K * kernelNormDiagInvSqrt K) *ᵥ v.ofLp := by
            rw [hK.kernelNormDiagSqrt_mul_invSqrt, Matrix.one_mulVec]
        _ = kernelNormDiagSqrt K *ᵥ u := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    exact hv_ne (WithLp.ofLp_injective 2 hv0)
  have hu_eig : kernelDenoiser K *ᵥ u = hWs.eigenvalues i • u := by
    calc kernelDenoiser K *ᵥ u
        = (kernelNormDiagInvSqrt K * symmKernelMatrix K * kernelNormDiagSqrt K) *ᵥ
            (kernelNormDiagInvSqrt K *ᵥ v.ofLp) := by
          rw [hK.kernelDenoiser_eq_conj]
      _ = kernelNormDiagInvSqrt K *ᵥ (symmKernelMatrix K *ᵥ
            ((kernelNormDiagSqrt K * kernelNormDiagInvSqrt K) *ᵥ v.ofLp)) := by
          simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = kernelNormDiagInvSqrt K *ᵥ (symmKernelMatrix K *ᵥ v.ofLp) := by
          rw [hK.kernelNormDiagSqrt_mul_invSqrt, Matrix.one_mulVec]
      _ = hWs.eigenvalues i • u := by rw [hv_eig, Matrix.mulVec_smul]
  have : Nonempty (Fin n) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hu_ne (Subsingleton.elim u 0)
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin n ↦ |u j|) Finset.univ_nonempty
  have huj₀_pos : 0 < |u j₀| := by
    by_contra hle
    push Not at hle
    apply hu_ne
    ext j
    exact abs_nonpos_iff.mp ((hj₀_max j (Finset.mem_univ j)).trans hle)
  have hrow_j₀ : ∑ k : Fin n, kernelDenoiser K j₀ k = 1 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hK.kernelDenoiser_mulVec_one j₀
  have hbound : |hWs.eigenvalues i| * |u j₀| ≤ 1 * |u j₀| := by
    calc |hWs.eigenvalues i| * |u j₀|
        = |(hWs.eigenvalues i • u) j₀| := by rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      _ = |(kernelDenoiser K *ᵥ u) j₀| := by rw [hu_eig]
      _ = |∑ k : Fin n, kernelDenoiser K j₀ k * u k| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ k : Fin n, |kernelDenoiser K j₀ k * u k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin n, kernelDenoiser K j₀ k * |u k| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hK.kernelDenoiser_nonneg j₀ k)]
      _ ≤ ∑ k : Fin n, kernelDenoiser K j₀ k * |u j₀| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hj₀_max k (Finset.mem_univ k))
            (hK.kernelDenoiser_nonneg j₀ k)
      _ = (∑ k : Fin n, kernelDenoiser K j₀ k) * |u j₀| := (Finset.sum_mul _ _ _).symm
      _ = 1 * |u j₀| := by rw [hrow_j₀]
  exact (le_abs_self _).trans (le_of_mul_le_mul_right hbound huj₀_pos)

private lemma exists_quiverPath_kernelDenoiser {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) {a b : Fin n}
    (p : @Quiver.Path (Fin n) (Matrix.toQuiver K) a b)
    (hp : 0 < @Quiver.Path.length (Fin n) (Matrix.toQuiver K) a b p) :
    ∃ q : @Quiver.Path (Fin n) (Matrix.toQuiver (kernelDenoiser K)) a b,
      0 < @Quiver.Path.length (Fin n) (Matrix.toQuiver (kernelDenoiser K)) a b q := by
  induction p with
  | nil => exact absurd hp (Nat.not_lt_zero _)
  | @cons b' c' q e ih =>
      have he : 0 < kernelDenoiser K b' c' := by
        rw [hK.kernelDenoiser_apply]
        exact mul_pos (inv_pos.mpr (hK.kernelRowSum_pos _)) e.down
      let : Quiver (Fin n) := Matrix.toQuiver (kernelDenoiser K)
      cases q with
      | nil => exact ⟨Quiver.Path.nil.cons (PLift.up he), Nat.succ_pos _⟩
      | @cons _ _ q₁ e₁ =>
          obtain ⟨q', _⟩ := ih (Nat.succ_pos _)
          exact ⟨q'.cons (PLift.up he), Nat.succ_pos _⟩

/-- If a kernel matrix `K` is irreducible, then so is the normalized kernel denoiser
`kernelDenoiser K = D⁻¹ K`. -/
theorem IsKernelMatrix.isIrreducible_kernelDenoiser {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) (hIrr : K.IsIrreducible) :
    (kernelDenoiser K).IsIrreducible := by
  refine ⟨hK.kernelDenoiser_nonneg, fun i j ↦ ?_⟩
  obtain ⟨p, hp⟩ := hIrr.connected i j
  exact exists_quiverPath_kernelDenoiser hK p hp

end KernelMatrices

/-! ### `D`-Weighted Inner Product (`\eqref{ip}`) and `D`-Gradient (`\eqref{gradD}`) -/

section WeightedInnerAndGradient

variable {n : ℕ}

/-- The `D`-weighted inner product `⟨x, y⟩_D := xᵀ D y` (`\eqref{ip}`). -/
noncomputable def kernelInner (K : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x, (kernelNormDiag K).toEuclideanLin y⟫_ℝ

/-- Definitional unfolding of `kernelInner`. -/
theorem kernelInner_def (K : Matrix (Fin n) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    kernelInner K x y = ⟪x, (kernelNormDiag K).toEuclideanLin y⟫_ℝ := by
  rfl

/-- Coordinate dot-product formula `kernelInner K x y = ∑ i, kernelRowSum K i * x i * y i`. -/
theorem kernelInner_eq_sum (K : Matrix (Fin n) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    kernelInner K x y = ∑ i : Fin n, kernelRowSum K i * x i * y i := by
  rw [kernelInner_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hD : ((kernelNormDiag K).toEuclideanLin y) i = kernelRowSum K i * y i := by
    change (kernelNormDiag K *ᵥ y.ofLp) i = kernelRowSum K i * y i
    simp [kernelNormDiag_def, Matrix.mulVec_diagonal]
  rw [hD, RCLike.inner_apply, conj_trivial]
  ring

/-- Symmetry of `kernelInner`. -/
theorem kernelInner_comm (K : Matrix (Fin n) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    kernelInner K x y = kernelInner K y x := by
  rw [kernelInner_eq_sum, kernelInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Isometry representation `⟨x, y⟩_D = ⟨D^{1/2} x, D^{1/2} y⟩₂`. -/
theorem IsKernelMatrix.kernelInner_eq_inner_sqrt {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) (x y : EuclideanSpace ℝ (Fin n)) :
    kernelInner K x y =
      ⟪(kernelNormDiagSqrt K).toEuclideanLin x, (kernelNormDiagSqrt K).toEuclideanLin y⟫_ℝ := by
  rw [kernelInner_def, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hD : ((kernelNormDiag K).toEuclideanLin y) i = kernelRowSum K i * y i := by
    change (kernelNormDiag K *ᵥ y.ofLp) i = kernelRowSum K i * y i
    simp [kernelNormDiag_def, Matrix.mulVec_diagonal]
  have hSx : ((kernelNormDiagSqrt K).toEuclideanLin x) i = Real.sqrt (kernelRowSum K i) * x i := by
    change (kernelNormDiagSqrt K *ᵥ x.ofLp) i = Real.sqrt (kernelRowSum K i) * x i
    simp [kernelNormDiagSqrt_def, Matrix.mulVec_diagonal]
  have hSy : ((kernelNormDiagSqrt K).toEuclideanLin y) i = Real.sqrt (kernelRowSum K i) * y i := by
    change (kernelNormDiagSqrt K *ᵥ y.ofLp) i = Real.sqrt (kernelRowSum K i) * y i
    simp [kernelNormDiagSqrt_def, Matrix.mulVec_diagonal]
  rw [hD, hSx, hSy, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
  have hsq : Real.sqrt (kernelRowSum K i) * Real.sqrt (kernelRowSum K i) = kernelRowSum K i :=
    Real.mul_self_sqrt (hK.kernelRowSum_pos i).le
  calc (kernelRowSum K i * y i) * x i
      = (Real.sqrt (kernelRowSum K i) * Real.sqrt (kernelRowSum K i)) * y i * x i := by rw [hsq]
    _ = (Real.sqrt (kernelRowSum K i) * y i) * (Real.sqrt (kernelRowSum K i) * x i) := by ring

/-- `⟨x, x⟩_D` equals `Matrix.weightedNorm (kernelNormDiag K) x ^ 2`. -/
theorem IsKernelMatrix.kernelInner_self_eq_weightedNorm_sq {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) (x : EuclideanSpace ℝ (Fin n)) :
    kernelInner K x x = Matrix.weightedNorm (kernelNormDiag K) x ^ 2 := by
  rw [kernelInner_def, Matrix.weightedNorm_sq_of_posSemidef hK.posDef_kernelNormDiag.posSemidef]

/-- The `D`-weighted gradient operator `∇_D f(x) := D⁻¹ ∇f(x)` (`\eqref{gradD}`). -/
noncomputable def kernelGrad (K : Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (kernelNormDiag K)⁻¹.toEuclideanLin (g x)

/-- Definitional unfolding of `kernelGrad`. -/
theorem kernelGrad_def (K : Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    kernelGrad K g x = (kernelNormDiag K)⁻¹.toEuclideanLin (g x) := by
  rfl

/-- `D`-gradient Riesz identity (`\eqref{gradD}`): `⟨∇_D f(x), v⟩_D = ⟨∇f(x), v⟩₂`. -/
theorem IsKernelMatrix.kernelInner_kernelGrad_eq_inner {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin n)) :
    kernelInner K (kernelGrad K g x) v = ⟪g x, v⟫_ℝ := by
  rw [kernelInner_comm, kernelInner_def, kernelGrad_def]
  have hmul : ((kernelNormDiag K * (kernelNormDiag K)⁻¹) : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Matrix.mul_nonsing_inv (kernelNormDiag K)
      ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit_kernelNormDiag)
  have hid : (kernelNormDiag K).toEuclideanLin ((kernelNormDiag K)⁻¹.toEuclideanLin (g x)) =
      g x := by
    apply WithLp.ofLp_injective 2
    change (kernelNormDiag K) *ᵥ ((kernelNormDiag K)⁻¹ *ᵥ (g x).ofLp) = (g x).ofLp
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  rw [hid, real_inner_comm]

/-- For the least-squares loss `ℓ_A`, the directional derivative equals the `D`-inner product
with `∇_D ℓ_A(x) = D⁻¹ Aᵀ (A x - b)`. -/
theorem IsKernelMatrix.kernelInner_kernelGrad_leastSquaresObj {m : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b) x v =
      kernelInner K
        (kernelGrad K (fun z ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) x) v := by
  rw [(hasGradientAt_leastSquaresObj_matrix A b x).hasFDerivAt.fderiv,
    InnerProductSpace.toDual_apply_apply, hK.kernelInner_kernelGrad_eq_inner]

end WeightedInnerAndGradient

/-! ### Kernel Regularizer `φ_W` and Proposition 3.1 -/

section KernelRegularizer

variable {n : ℕ}

/-- The extended-real regularizer associated with a kernel denoiser `W = D⁻¹ K`
(`\eqref{def:proxWker}`): `φ_W(x) = φ_{W_s}(D^{1/2} x)`. -/
noncomputable def kernelDenoiserReg (K : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  symmDenoiserReg (symmKernelMatrix K) ((kernelNormDiagSqrt K).toEuclideanLin x)

/-- Definitional unfolding of `kernelDenoiserReg`. -/
theorem kernelDenoiserReg_def (K : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    kernelDenoiserReg K x =
      symmDenoiserReg (symmKernelMatrix K) ((kernelNormDiagSqrt K).toEuclideanLin x) := by
  rfl

/-- Pullback identity `φ_W(D^{-1/2} y) = φ_{W_s}(y)`. -/
theorem IsKernelMatrix.kernelDenoiserReg_mulVec_invSqrt {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) (y : EuclideanSpace ℝ (Fin n)) :
    kernelDenoiserReg K ((kernelNormDiagInvSqrt K).toEuclideanLin y) =
      symmDenoiserReg (symmKernelMatrix K) y := by
  rw [kernelDenoiserReg_def]
  have hid : (kernelNormDiagSqrt K).toEuclideanLin ((kernelNormDiagInvSqrt K).toEuclideanLin y) =
      y := by
    apply WithLp.ofLp_injective 2
    change (kernelNormDiagSqrt K) *ᵥ ((kernelNormDiagInvSqrt K) *ᵥ y.ofLp) = y.ofLp
    rw [Matrix.mulVec_mulVec, hK.kernelNormDiagSqrt_mul_invSqrt, Matrix.one_mulVec]
  rw [hid]

/-- `kernelDenoiserReg K` never takes `⊥`. -/
theorem kernelDenoiserReg_ne_bot (K : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : kernelDenoiserReg K x ≠ ⊥ :=
  symmDenoiserReg_ne_bot (symmKernelMatrix K) _

/-- `kernelDenoiserReg K 0 = 0`. -/
@[simp]
theorem kernelDenoiserReg_zero (K : Matrix (Fin n) (Fin n) ℝ) :
    kernelDenoiserReg K 0 = 0 := by
  rw [kernelDenoiserReg_def, map_zero, symmDenoiserReg_zero]

/-- `kernelDenoiserReg K` is a proper potential (`VariationalAnalysis.IsProperPotential`). -/
theorem isProperPotential_kernelDenoiserReg (K : Matrix (Fin n) (Fin n) ℝ) :
    VariationalAnalysis.IsProperPotential (kernelDenoiserReg K) :=
  ⟨kernelDenoiserReg_ne_bot K, 0, by simp⟩

/-- `kernelDenoiserReg K` satisfies `TauCeti.IsProper`. -/
theorem isProper_kernelDenoiserReg (K : Matrix (Fin n) (Fin n) ℝ) :
    TauCeti.IsProper (kernelDenoiserReg K) :=
  TauCeti.isProper_iff.mpr ⟨kernelDenoiserReg_ne_bot K, 0, by simp⟩

/-- `kernelDenoiserReg K` is lower semicontinuous. -/
theorem lowerSemicontinuous_kernelDenoiserReg (K : Matrix (Fin n) (Fin n) ℝ) :
    LowerSemicontinuous (kernelDenoiserReg K) :=
  (lowerSemicontinuous_symmDenoiserReg (symmKernelMatrix K)).comp
    (kernelNormDiagSqrt K).toEuclideanLin.toContinuousLinearMap.continuous

/-- For a kernel matrix `K`, `kernelDenoiserReg K` has convex real epigraph. -/
theorem IsKernelMatrix.convex_epigraph_kernelDenoiserReg {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | kernelDenoiserReg K p.1 ≤ (p.2 : EReal)} := by
  let L : EuclideanSpace ℝ (Fin n) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
    (kernelNormDiagSqrt K).toEuclideanLin.prodMap LinearMap.id
  convert (convex_epigraph_symmDenoiserReg
    hK.isSymmContractionMatrix_symmKernelMatrix).linear_preimage L using 1
  ext ⟨x, r⟩
  simp [L, kernelDenoiserReg_def]

/-- **Proposition 3.1 (`\label{prop:proxkernelW}`, resolvent-set form)**: for any kernel matrix
`K`, `(kernelDenoiser K).toEuclideanLin x` minimizes the `D`-metric proximal objective
`TauCeti.variableMetricProxObj (kernelNormDiag K) (kernelDenoiserReg K) x`. -/
theorem kernelDenoiser_mulVec_mem_variableMetricProxSet {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) (x : EuclideanSpace ℝ (Fin n)) :
    (kernelDenoiser K).toEuclideanLin x ∈
      TauCeti.variableMetricProxSet (kernelNormDiag K) (kernelDenoiserReg K) x := by
  rw [TauCeti.mem_variableMetricProxSet_iff]
  have hobj (w : EuclideanSpace ℝ (Fin n)) :
      TauCeti.variableMetricProxObj (kernelNormDiag K) (kernelDenoiserReg K) x w =
        TauCeti.variableMetricProxObj (1 : Matrix (Fin n) (Fin n) ℝ)
          (symmDenoiserReg (symmKernelMatrix K))
          ((kernelNormDiagSqrt K).toEuclideanLin x)
          ((kernelNormDiagSqrt K).toEuclideanLin w) := by
    rw [TauCeti.variableMetricProxObj_def, TauCeti.variableMetricProxObj_one, kernelDenoiserReg_def,
      Matrix.weightedNorm_eq_norm_toEuclideanLin hK.transpose_kernelNormDiagSqrt_mul_self, map_sub]
  have hres : (kernelNormDiagSqrt K).toEuclideanLin ((kernelDenoiser K).toEuclideanLin x) ∈
      TauCeti.variableMetricProxSet (1 : Matrix (Fin n) (Fin n) ℝ)
        (symmDenoiserReg (symmKernelMatrix K)) ((kernelNormDiagSqrt K).toEuclideanLin x) := by
    rw [TauCeti.variableMetricProxSet_one_eq_moreauYosidaResolvent]
    have heq : (kernelNormDiagSqrt K).toEuclideanLin ((kernelDenoiser K).toEuclideanLin x) =
        (symmKernelMatrix K).toEuclideanLin ((kernelNormDiagSqrt K).toEuclideanLin x) := by
      apply WithLp.ofLp_injective 2
      change kernelNormDiagSqrt K *ᵥ (kernelDenoiser K *ᵥ x.ofLp) =
        symmKernelMatrix K *ᵥ (kernelNormDiagSqrt K *ᵥ x.ofLp)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hK.kernelNormDiagSqrt_mul_kernelDenoiser]
    rw [heq]
    exact mulVec_mem_moreauYosidaResolvent_symmDenoiserReg
      hK.isSymmContractionMatrix_symmKernelMatrix _
  intro z
  rw [hobj ((kernelDenoiser K).toEuclideanLin x), hobj z]
  exact TauCeti.mem_variableMetricProxSet_iff.mp hres ((kernelNormDiagSqrt K).toEuclideanLin z)

/-- **Proposition 3.1 (`\label{prop:proxkernelW}`, operator form)**: for every kernel matrix `K`,
`TauCeti.variableMetricProx (kernelNormDiag K) (kernelDenoiserReg K) x =
  (kernelDenoiser K).toEuclideanLin x`. -/
theorem variableMetricProx_kernelDenoiserReg {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsKernelMatrix K) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.variableMetricProx (kernelNormDiag K) (kernelDenoiserReg K) x =
      (kernelDenoiser K).toEuclideanLin x :=
  (TauCeti.eq_variableMetricProx_of_mem_variableMetricProxSet hK.posDef_kernelNormDiag
    (isProper_kernelDenoiserReg K) hK.convex_epigraph_kernelDenoiserReg
    (lowerSemicontinuous_kernelDenoiserReg K)
    (kernelDenoiser_mulVec_mem_variableMetricProxSet hK x)).symm

end KernelRegularizer

/-! ### `D`-Weighted Strong Convexity, Theorem 3.3, and Repaired Corollary 3.2 -/

section WeightedStrongConvexity

variable {m n : ℕ}

/-- For the identity metric `M = 1` and `f` never taking `⊥`, `TauCeti.IsStronglyConvexWrt`
with respect to `Matrix.weightedNorm 1` coincides with `TauCeti.IsStrongConvexEReal`. -/
theorem isStronglyConvexWrt_weightedNorm_one_iff {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    TauCeti.IsStronglyConvexWrt {x | f x ≠ ⊤}
        (Matrix.weightedNorm (1 : Matrix (Fin n) (Fin n) ℝ)) μ (fun x ↦ (f x).toReal) ↔
      TauCeti.IsStrongConvexEReal μ f := by
  have hnorm : Matrix.weightedNorm (1 : Matrix (Fin n) (Fin n) ℝ) = norm := by
    funext v
    simp
  rw [hnorm, TauCeti.isStronglyConvexWrt_norm_iff, TauCeti.isStrongConvexEReal_iff]
  exact ⟨fun h ↦ ⟨hbot, h⟩, fun h ↦ h.2⟩

/-- Change-of-variables equivalence under `Aᵀ * A = M` with invertible `A`: for `f` never taking
`⊥`, `f` satisfies `TauCeti.IsStronglyConvexWrt` in `Matrix.weightedNorm M` with modulus `μ` iff
`y ↦ f (A⁻¹ y)` satisfies `TauCeti.IsStrongConvexEReal μ`. -/
theorem isStronglyConvexWrt_weightedNorm_iff_isStrongConvexEReal_comp_inv
    {A M : Matrix (Fin n) (Fin n) ℝ} (hAT : Aᵀ * A = M) (hA : IsUnit A) {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    TauCeti.IsStronglyConvexWrt {x | f x ≠ ⊤} (Matrix.weightedNorm M) μ
        (fun x ↦ (f x).toReal) ↔
      TauCeti.IsStrongConvexEReal μ (fun y ↦ f (A⁻¹.toEuclideanLin y)) := by
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  let e := A.toEuclideanCLE hdet
  have he_symm (y : EuclideanSpace ℝ (Fin n)) : e.symm y = A⁻¹.toEuclideanLin y :=
    Matrix.toEuclideanCLE_symm_apply A hdet y
  have he_norm (v : EuclideanSpace ℝ (Fin n)) :
      Matrix.weightedNorm M (A⁻¹.toEuclideanLin v) = ‖v‖ := by
    rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hAT, ← he_symm v,
      ← Matrix.toEuclideanCLE_apply A hdet, e.apply_symm_apply]
  have hnorm_M : (fun v ↦ ‖A.toEuclideanLin v‖) = Matrix.weightedNorm M := by
    funext v
    exact (Matrix.weightedNorm_eq_norm_toEuclideanLin hAT v).symm
  have hinv_comp (x : EuclideanSpace ℝ (Fin n)) :
      A⁻¹.toEuclideanLin (A.toEuclideanLin x) = x := by
    rw [← he_symm, ← Matrix.toEuclideanCLE_apply A hdet, e.symm_apply_apply]
  rw [TauCeti.isStrongConvexEReal_iff, ← TauCeti.isStronglyConvexWrt_norm_iff]
  constructor
  · intro hf
    refine ⟨fun y ↦ hbot _, ?_⟩
    have hcomp := hf.comp_linearMap A⁻¹.toEuclideanLin
    have hpre : A⁻¹.toEuclideanLin ⁻¹' {x | f x ≠ ⊤} = {y | f (A⁻¹.toEuclideanLin y) ≠ ⊤} :=
      rfl
    have hp : (fun v ↦ Matrix.weightedNorm M (A⁻¹.toEuclideanLin v)) = norm := funext he_norm
    rwa [hpre, hp] at hcomp
  · rintro ⟨_, hg⟩
    have hcomp := hg.comp_linearMap A.toEuclideanLin
    have hpre : A.toEuclideanLin ⁻¹' {y | f (A⁻¹.toEuclideanLin y) ≠ ⊤} = {x | f x ≠ ⊤} := by
      ext x
      simp [hinv_comp x]
    have hfn : (fun x ↦ (f (A⁻¹.toEuclideanLin (A.toEuclideanLin x))).toReal) =
        fun x ↦ (f x).toReal := by
      funext x
      rw [hinv_comp x]
    rwa [hpre, hnorm_M, hfn] at hcomp

/-- Equivalence between `kernelNormDiag K`-weighted strong convexity (for some `μ > 0`) and
Euclidean strong convexity in finite dimensions (`[NeZero n]`, `IsKernelMatrix K`). -/
theorem exists_isStronglyConvexWrt_kernelNormDiag_iff [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    (∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStronglyConvexWrt {x | f x ≠ ⊤}
        (Matrix.weightedNorm (kernelNormDiag K)) μ (fun x ↦ (f x).toReal)) ↔
      ∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStrongConvexEReal μ f := by
  set dmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (kernelRowSum K)
  set dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (kernelRowSum K)
  have hdmin_pos : 0 < dmin := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (kernelRowSum K)
    dsimp only [dmin]
    rw [hi₀]
    exact hK.kernelRowSum_pos i₀
  have hdmax_pos : 0 < dmax :=
    lt_of_lt_of_le (hK.kernelRowSum_pos 0) (Finset.le_sup' (kernelRowSum K) (Finset.mem_univ 0))
  have hwn_nn (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ Matrix.weightedNorm (kernelNormDiag K) v := by
    rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hK.transpose_kernelNormDiagSqrt_mul_self]
    exact norm_nonneg _
  have hlower_sq (v : EuclideanSpace ℝ (Fin n)) :
      dmin * ‖v‖ ^ 2 ≤ Matrix.weightedNorm (kernelNormDiag K) v ^ 2 := by
    rw [← hK.kernelInner_self_eq_weightedNorm_sq, kernelInner_eq_sum, EuclideanSpace.norm_sq_eq,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : dmin ≤ kernelRowSum K i := Finset.inf'_le (kernelRowSum K) (Finset.mem_univ i)
    have hsq : ‖v i‖ ^ 2 = v i * v i := by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [hsq]
    have hv2 : 0 ≤ v i * v i := mul_self_nonneg (v i)
    calc dmin * (v i * v i) ≤ kernelRowSum K i * (v i * v i) := mul_le_mul_of_nonneg_right hi hv2
      _ = kernelRowSum K i * v i * v i := by ring
  have hupper_sq (v : EuclideanSpace ℝ (Fin n)) :
      Matrix.weightedNorm (kernelNormDiag K) v ^ 2 ≤ dmax * ‖v‖ ^ 2 := by
    rw [← hK.kernelInner_self_eq_weightedNorm_sq, kernelInner_eq_sum, EuclideanSpace.norm_sq_eq,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : kernelRowSum K i ≤ dmax := Finset.le_sup' (kernelRowSum K) (Finset.mem_univ i)
    have hsq : ‖v i‖ ^ 2 = v i * v i := by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [hsq]
    have hv2 : 0 ≤ v i * v i := mul_self_nonneg (v i)
    calc kernelRowSum K i * v i * v i = kernelRowSum K i * (v i * v i) := by ring
      _ ≤ dmax * (v i * v i) := mul_le_mul_of_nonneg_right hi hv2
  have hlower (v : EuclideanSpace ℝ (Fin n)) :
      Real.sqrt dmin * ‖v‖ ≤ Matrix.weightedNorm (kernelNormDiag K) v := by
    have hsq : Real.sqrt (dmin * ‖v‖ ^ 2) ≤
        Real.sqrt (Matrix.weightedNorm (kernelNormDiag K) v ^ 2) :=
      Real.sqrt_le_sqrt (hlower_sq v)
    rwa [Real.sqrt_mul hdmin_pos.le, Real.sqrt_sq (norm_nonneg v),
      Real.sqrt_sq (hwn_nn v)] at hsq
  have hupper (v : EuclideanSpace ℝ (Fin n)) :
      Matrix.weightedNorm (kernelNormDiag K) v ≤ Real.sqrt dmax * ‖v‖ := by
    have hsq : Real.sqrt (Matrix.weightedNorm (kernelNormDiag K) v ^ 2) ≤
        Real.sqrt (dmax * ‖v‖ ^ 2) :=
      Real.sqrt_le_sqrt (hupper_sq v)
    rwa [Real.sqrt_mul hdmax_pos.le, Real.sqrt_sq (norm_nonneg v),
      Real.sqrt_sq (hwn_nn v)] at hsq
  constructor
  · rintro ⟨μ, hμ, hsc⟩
    refine ⟨μ * dmin, mul_pos hμ hdmin_pos, hbot, ?_⟩
    rw [← TauCeti.isStronglyConvexWrt_norm_iff]
    have hm := hsc.mono_norm hμ.le
      (fun v ↦ ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), hlower v⟩)
    rw [TauCeti.isStronglyConvexWrt_iff] at hm ⊢
    refine ⟨hm.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hineq := hm.2 hx hy ha hb hab
    have hsq : (μ / 2 * (Real.sqrt dmin * ‖x - y‖) ^ 2) = (μ * dmin) / 2 * ‖x - y‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hdmin_pos.le]
      ring
    rwa [hsq] at hineq
  · rintro ⟨μ, hμ, hsc⟩
    refine ⟨μ / dmax, div_pos hμ hdmax_pos, ?_⟩
    have hsc' : TauCeti.IsStronglyConvexWrt {x | f x ≠ ⊤} norm μ (fun x ↦ (f x).toReal) :=
      TauCeti.isStronglyConvexWrt_norm_iff.mpr hsc.2
    have hscaled : TauCeti.IsStronglyConvexWrt {x | f x ≠ ⊤}
        (fun v ↦ Real.sqrt dmax * ‖v‖) (μ / dmax) (fun x ↦ (f x).toReal) := by
      rw [TauCeti.isStronglyConvexWrt_iff] at hsc' ⊢
      refine ⟨hsc'.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hineq := hsc'.2 hx hy ha hb hab
      have hsq : ((μ / dmax) / 2 * (Real.sqrt dmax * ‖x - y‖) ^ 2) = μ / 2 * ‖x - y‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hdmax_pos.le]
        have hne : dmax ≠ 0 := hdmax_pos.ne'
        field_simp
      rwa [hsq]
    exact hscaled.mono_norm (div_pos hμ hdmax_pos).le (fun v ↦ ⟨hwn_nn v, hupper v⟩)

/-- **Theorem 3.1 (`\label{thm:existenceunique}`, `M`-weighted)**: for any positive-definite
metric matrix `M` and proper lower semicontinuous functional `f` satisfying `μ`-strong convexity
(`μ > 0`) in `Matrix.weightedNorm M`, `f` admits a unique global minimizer on `ℝⁿ`. -/
theorem existsUnique_isMinOn_of_isStronglyConvexWrt
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) {μ : ℝ} (hμ : 0 < μ)
    (hsc : TauCeti.IsStronglyConvexWrt {x | f x ≠ ⊤} (Matrix.weightedNorm M) μ
      (fun x ↦ (f x).toReal)) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), IsMinOn f Set.univ xStar := by
  let A : Matrix (Fin n) (Fin n) ℝ := hM.posSemidef.choleskyLower
  have hAT : Aᵀ * A = M := hM.posSemidef.transpose_choleskyLower_mul_self
  have hunit : IsUnit A := Matrix.isUnit_choleskyLower_of_posDef hM
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hunit).ne_zero
  let e := A.toEuclideanCLE hdet
  let g : EuclideanSpace ℝ (Fin n) → EReal := fun y ↦ f (A⁻¹.toEuclideanLin y)
  have hg_eq : g = f ∘ e.symm := funext fun y ↦ by
    simp only [g, Function.comp_apply, e, Matrix.toEuclideanCLE_symm_apply]
  have hg_prop : VariationalAnalysis.IsProperPotential g := by
    refine ⟨fun y ↦ hprop.ne_bot _, ?_⟩
    obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top
    exact ⟨e x₀, by
      simpa only [hg_eq, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using hx₀⟩
  have hg_lsc : LowerSemicontinuous g := by
    rw [hg_eq]
    exact fun y ↦ (hlsc (e.symm y)).comp e.symm.continuousAt
  have hg_sc : TauCeti.IsStrongConvexEReal μ g :=
    (isStronglyConvexWrt_weightedNorm_iff_isStrongConvexEReal_comp_inv hAT hunit
      hprop.ne_bot).mp hsc
  obtain ⟨yStar, hyStar_min, hyStar_uniq⟩ :=
    existsUnique_isMinOn_of_isStrongConvexEReal hg_prop hg_lsc hμ hg_sc
  refine ⟨e.symm yStar, ?_, fun x hx ↦ ?_⟩
  · intro z _
    have h := hyStar_min (mem_univ (e z))
    change g yStar ≤ g (e z) at h
    rwa [hg_eq, Function.comp_apply, Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply] at h
  · have hxe : IsMinOn g Set.univ (e x) := by
      intro w _
      change g (e x) ≤ g w
      rw [hg_eq, Function.comp_apply, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
      exact hx (mem_univ (e.symm w))
    have heq := hyStar_uniq (e x) hxe
    rw [← heq, ContinuousLinearEquiv.symm_apply_apply]

/-- The PnP objective `f(x) = ℓ_A(x) + λ φ_W(x)` (`\eqref{def:f}`) for a kernel denoiser
`W = D⁻¹ K`, built on `Optimization.leastSquaresObj`. -/
noncomputable def kernelPnPObj (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b x : ℝ) : EReal) +
    ((lam : ℝ) : EReal) * kernelDenoiserReg K x

/-- Definitional unfolding of `kernelPnPObj`. -/
theorem kernelPnPObj_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    kernelPnPObj A b K lam x =
      ((Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b x : ℝ) : EReal) +
        ((lam : ℝ) : EReal) * kernelDenoiserReg K x := by
  rfl

/-- Pullback identity `kernelPnPObj A b K lam (D^{-1/2} y) = symmPnPObj (A * D^{-1/2}) b W_s lam y`
(`Theorem 3.3`). -/
theorem IsKernelMatrix.kernelPnPObj_mulVec_invSqrt (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (lam : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    kernelPnPObj A b K lam ((kernelNormDiagInvSqrt K).toEuclideanLin y) =
      symmPnPObj (A * kernelNormDiagInvSqrt K) b (symmKernelMatrix K) lam y := by
  rw [kernelPnPObj_def, symmPnPObj_def, hK.kernelDenoiserReg_mulVec_invSqrt y]
  congr 2
  rw [Optimization.leastSquaresObj_apply, Optimization.leastSquaresObj_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_toContinuousLinearMap']
  have hmul : A.toEuclideanLin ((kernelNormDiagInvSqrt K).toEuclideanLin y) =
      (A * kernelNormDiagInvSqrt K).toEuclideanLin y := by
    apply WithLp.ofLp_injective 2
    change A *ᵥ (kernelNormDiagInvSqrt K *ᵥ y.ofLp) = (A * kernelNormDiagInvSqrt K) *ᵥ y.ofLp
    rw [Matrix.mulVec_mulVec]
  rw [hmul]

/-- `kernelPnPObj A b K lam` is a proper potential for `0 < lam`. -/
theorem isProperPotential_kernelPnPObj (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin n) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    VariationalAnalysis.IsProperPotential (kernelPnPObj A b K lam) := by
  refine ⟨fun x ↦ ?_, 0, ?_⟩
  · rw [kernelPnPObj_def]
    by_cases hx : kernelDenoiserReg K x = ⊤
    · rw [hx, EReal.coe_mul_top_of_pos hlam, EReal.coe_add_top]
      exact top_ne_bot
    · rw [← EReal.coe_toReal hx (kernelDenoiserReg_ne_bot K x), ← EReal.coe_mul,
        ← EReal.coe_add]
      exact EReal.coe_ne_bot _
  · rw [kernelPnPObj_def, kernelDenoiserReg_zero, mul_zero, add_zero]
    exact EReal.coe_ne_top _

/-- `kernelPnPObj A b K lam` is lower semicontinuous for `0 < lam`. -/
theorem IsKernelMatrix.lowerSemicontinuous_kernelPnPObj (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    {lam : ℝ} (hlam : 0 < lam) :
    LowerSemicontinuous (kernelPnPObj A b K lam) := by
  have heq : kernelPnPObj A b K lam = fun x ↦
      symmPnPObj (A * kernelNormDiagInvSqrt K) b (symmKernelMatrix K) lam
        ((kernelNormDiagSqrt K).toEuclideanLin x) := by
    ext x
    have hinv : (kernelNormDiagInvSqrt K).toEuclideanLin
        ((kernelNormDiagSqrt K).toEuclideanLin x) = x := by
      apply WithLp.ofLp_injective 2
      change kernelNormDiagInvSqrt K *ᵥ (kernelNormDiagSqrt K *ᵥ x.ofLp) = x.ofLp
      rw [Matrix.mulVec_mulVec, hK.kernelNormDiagInvSqrt_mul_sqrt, Matrix.one_mulVec]
    conv_lhs => rw [← hinv]
    exact hK.kernelPnPObj_mulVec_invSqrt A b lam _
  rw [heq]
  exact (lowerSemicontinuous_symmPnPObj (A * kernelNormDiagInvSqrt K) b (symmKernelMatrix K)
    hlam).comp (kernelNormDiagSqrt K).toEuclideanLin.toContinuousLinearMap.continuous

/-- Null-space intersection equivalence under `D^{1/2}`:
`N(A D^{-1/2}) ∩ fix(W_s) = {0}` iff `N(A) ∩ fix(W) = {0}`. -/
theorem IsKernelMatrix.ker_conj_inf_ker_symmKernelMatrix_eq_bot_iff
    (A : Matrix (Fin m) (Fin n) ℝ) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K) :
    LinearMap.ker (A * kernelNormDiagInvSqrt K).toEuclideanLin ⊓
        LinearMap.ker (1 - symmKernelMatrix K).toEuclideanLin = ⊥ ↔
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (1 - kernelDenoiser K).toEuclideanLin = ⊥ := by
  have hS (u : EuclideanSpace ℝ (Fin n)) :
      (kernelNormDiagSqrt K).toEuclideanLin ((kernelNormDiagInvSqrt K).toEuclideanLin u) = u := by
    apply WithLp.ofLp_injective 2
    change kernelNormDiagSqrt K *ᵥ (kernelNormDiagInvSqrt K *ᵥ u.ofLp) = u.ofLp
    rw [Matrix.mulVec_mulVec, hK.kernelNormDiagSqrt_mul_invSqrt, Matrix.one_mulVec]
  have hIS (u : EuclideanSpace ℝ (Fin n)) :
      (kernelNormDiagInvSqrt K).toEuclideanLin ((kernelNormDiagSqrt K).toEuclideanLin u) = u := by
    apply WithLp.ofLp_injective 2
    change kernelNormDiagInvSqrt K *ᵥ (kernelNormDiagSqrt K *ᵥ u.ofLp) = u.ofLp
    rw [Matrix.mulVec_mulVec, hK.kernelNormDiagInvSqrt_mul_sqrt, Matrix.one_mulVec]
  have hA_eq (u : EuclideanSpace ℝ (Fin n)) :
      (A * kernelNormDiagInvSqrt K).toEuclideanLin u =
        A.toEuclideanLin ((kernelNormDiagInvSqrt K).toEuclideanLin u) := by
    apply WithLp.ofLp_injective 2
    change (A * kernelNormDiagInvSqrt K) *ᵥ u.ofLp = A *ᵥ (kernelNormDiagInvSqrt K *ᵥ u.ofLp)
    rw [Matrix.mulVec_mulVec]
  have hW_eq (u : EuclideanSpace ℝ (Fin n)) :
      (1 - symmKernelMatrix K).toEuclideanLin u =
        (kernelNormDiagSqrt K).toEuclideanLin
          ((1 - kernelDenoiser K).toEuclideanLin ((kernelNormDiagInvSqrt K).toEuclideanLin u)) := by
    apply WithLp.ofLp_injective 2
    have hmat : 1 - symmKernelMatrix K =
        kernelNormDiagSqrt K * (1 - kernelDenoiser K) * kernelNormDiagInvSqrt K := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc,
        hK.kernelNormDiagSqrt_mul_invSqrt, hK.symmKernelMatrix_eq_conj]
      simp only [Matrix.mul_assoc]
    change (1 - symmKernelMatrix K) *ᵥ u.ofLp =
      kernelNormDiagSqrt K *ᵥ ((1 - kernelDenoiser K) *ᵥ (kernelNormDiagInvSqrt K *ᵥ u.ofLp))
    rw [hmat, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hS_inj : Function.Injective (kernelNormDiagSqrt K).toEuclideanLin :=
    fun x y hxy ↦ by rw [← hIS x, ← hIS y, hxy]
  have hIS_inj : Function.Injective (kernelNormDiagInvSqrt K).toEuclideanLin :=
    fun x y hxy ↦ by rw [← hS x, ← hS y, hxy]
  rw [Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  simp only [Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · intro h v ⟨hAv, hWv⟩
    have hv' : (kernelNormDiagSqrt K).toEuclideanLin v = 0 :=
      h ((kernelNormDiagSqrt K).toEuclideanLin v) ⟨by rw [hA_eq, hIS, hAv],
        by rw [hW_eq, hIS, hWv, map_zero]⟩
    exact hS_inj (hv'.trans (map_zero _).symm)
  · intro h u ⟨hAu, hWu⟩
    have hu' : (kernelNormDiagInvSqrt K).toEuclideanLin u = 0 :=
      h ((kernelNormDiagInvSqrt K).toEuclideanLin u)
        ⟨by rwa [hA_eq] at hAu, hS_inj (by rw [← hW_eq, hWu, map_zero])⟩
    exact hIS_inj (hu'.trans (map_zero _).symm)

/-- **Theorem 3.3 (`\label{thm:SCnonsym}`, strong convexity criterion for kernel denoisers)**:
for `A ∈ ℝ^{m × n}`, a kernel matrix `K`, and `λ > 0`, `f(x) = ℓ_A(x) + λ φ_W(x)` is strongly
convex on `(ℝⁿ, ⟨·, ·⟩_D)` (via `TauCeti.IsStronglyConvexWrt` in `Matrix.weightedNorm D`) if
and only if `N(A) ∩ fix(W) = {0}`. -/
theorem exists_isStronglyConvexWrt_kernelPnPObj_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    {lam : ℝ} (hlam : 0 < lam) :
    (∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStronglyConvexWrt {x | kernelPnPObj A b K lam x ≠ ⊤}
        (Matrix.weightedNorm (kernelNormDiag K)) μ (fun x ↦ (kernelPnPObj A b K lam x).toReal)) ↔
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (1 - kernelDenoiser K).toEuclideanLin = ⊥ := by
  have heq : (fun y ↦ kernelPnPObj A b K lam ((kernelNormDiagSqrt K)⁻¹.toEuclideanLin y)) =
      symmPnPObj (A * kernelNormDiagInvSqrt K) b (symmKernelMatrix K) lam := by
    ext y
    rw [hK.kernelNormDiagSqrt_inv, hK.kernelPnPObj_mulVec_invSqrt]
  have hbridge : ∀ μ : ℝ,
      TauCeti.IsStronglyConvexWrt {x | kernelPnPObj A b K lam x ≠ ⊤}
          (Matrix.weightedNorm (kernelNormDiag K)) μ
          (fun x ↦ (kernelPnPObj A b K lam x).toReal) ↔
        TauCeti.IsStrongConvexEReal μ
          (symmPnPObj (A * kernelNormDiagInvSqrt K) b (symmKernelMatrix K) lam) := fun μ ↦ by
    rw [← heq]
    exact isStronglyConvexWrt_weightedNorm_iff_isStrongConvexEReal_comp_inv
      hK.transpose_kernelNormDiagSqrt_mul_self hK.isUnit_kernelNormDiagSqrt
      (isProperPotential_kernelPnPObj A b K hlam).ne_bot
  simp only [hbridge]
  rw [exists_isStrongConvexEReal_symmPnPObj_iff _ b
    hK.isSymmContractionMatrix_symmKernelMatrix hlam]
  exact hK.ker_conj_inf_ker_symmKernelMatrix_eq_bot_iff A

/-- General forward-operator criterion for repaired Corollary 3.2: if `K` is an irreducible
kernel matrix and `A e ≠ 0`, then `kernelPnPObj A b K lam` is strongly convex on `(ℝⁿ, ⟨·, ·⟩_D)`
for all `λ > 0`. -/
theorem exists_isStronglyConvexWrt_kernelPnPObj_of_isIrreducible_of_allOnes_ne_zero
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hAe : A.toEuclideanLin (EuclideanSpace.allOnes (Fin n)) ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (hIrr : K.IsIrreducible) {lam : ℝ} (hlam : 0 < lam) :
    ∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStronglyConvexWrt {x | kernelPnPObj A b K lam x ≠ ⊤}
        (Matrix.weightedNorm (kernelNormDiag K)) μ (fun x ↦ (kernelPnPObj A b K lam x).toReal) := by
  rw [exists_isStronglyConvexWrt_kernelPnPObj_iff A b hK hlam,
    ker_one_sub_eq_span_allOnes_of_isIrreducible (hK.isIrreducible_kernelDenoiser hIrr)
      hK.kernelDenoiser_mulVec_one,
    eq_bot_iff]
  intro v hv
  rw [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_span_singleton] at hv
  rw [Submodule.mem_bot]
  obtain ⟨c, rfl⟩ := hv.2
  rw [map_smul, smul_eq_zero] at hv
  rcases hv.1 with rfl | h0
  · exact zero_smul ℝ _
  · exact absurd h0 hAe

/-- **Repaired Corollary 3.2 (`\label{cor:kernel}`, inpainting case)**: for an irreducible kernel
matrix `K` and an inpainting operator `A`, `ℓ_A + λ φ_W` is strongly convex on `(ℝⁿ, ⟨·, ·⟩_D)` for
all `λ > 0`. -/
theorem exists_isStronglyConvexWrt_kernelPnPObj_inpainting
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsInpaintingMatrix A)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (hIrr : K.IsIrreducible) {lam : ℝ} (hlam : 0 < lam) :
    ∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStronglyConvexWrt {x | kernelPnPObj A b K lam x ≠ ⊤}
        (Matrix.weightedNorm (kernelNormDiag K)) μ (fun x ↦ (kernelPnPObj A b K lam x).toReal) :=
  exists_isStronglyConvexWrt_kernelPnPObj_of_isIrreducible_of_allOnes_ne_zero
    hA.toEuclideanLin_allOnes_ne_zero b hK hIrr hlam

/-- **Repaired Corollary 3.2 (`\label{cor:kernel}`, deblurring case)**: for `[NeZero n]`,
irreducible kernel matrix `K`, and a deblurring operator `A`, `ℓ_A + λ φ_W` is strongly convex on
`(ℝⁿ, ⟨·, ·⟩_D)` for all `λ > 0`. -/
theorem exists_isStronglyConvexWrt_kernelPnPObj_deblurring [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDeblurringMatrix A)
    (b : EuclideanSpace ℝ (Fin n)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (hIrr : K.IsIrreducible) {lam : ℝ} (hlam : 0 < lam) :
    ∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStronglyConvexWrt {x | kernelPnPObj A b K lam x ≠ ⊤}
        (Matrix.weightedNorm (kernelNormDiag K)) μ (fun x ↦ (kernelPnPObj A b K lam x).toReal) :=
  exists_isStronglyConvexWrt_kernelPnPObj_of_isIrreducible_of_allOnes_ne_zero
    hA.toEuclideanLin_allOnes_ne_zero b hK hIrr hlam

/-- **Repaired Corollary 3.2 (`\label{cor:kernel}`, general nonnegative nonzero operator case)**:
for an irreducible kernel matrix `K` and any entrywise nonnegative forward operator `A` with at
least one positive entry, `ℓ_A + λ φ_W` is strongly convex on `(ℝⁿ, ⟨·, ·⟩_D)` for all `λ > 0`. -/
theorem exists_isStronglyConvexWrt_kernelPnPObj_of_nonneg_nonzero
    {A : Matrix (Fin m) (Fin n) ℝ} (hnn : ∀ i j, 0 ≤ A i j) (hpos : ∃ i j, 0 < A i j)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (hIrr : K.IsIrreducible) {lam : ℝ} (hlam : 0 < lam) :
    ∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStronglyConvexWrt {x | kernelPnPObj A b K lam x ≠ ⊤}
        (Matrix.weightedNorm (kernelNormDiag K)) μ (fun x ↦ (kernelPnPObj A b K lam x).toReal) :=
  exists_isStronglyConvexWrt_kernelPnPObj_of_isIrreducible_of_allOnes_ne_zero
    (toEuclideanLin_allOnes_ne_zero_of_nonneg_of_pos_entry hnn hpos) b hK hIrr hlam

/-- **Repaired Corollary 3.2 (`\label{cor:kernel}`, superresolution case)**: for an irreducible
kernel matrix `K` and a superresolution operator `A`, `ℓ_A + λ φ_W` is strongly convex on
`(ℝⁿ, ⟨·, ·⟩_D)` for all `λ > 0`. -/
theorem exists_isStronglyConvexWrt_kernelPnPObj_superresolution
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsSuperresolutionMatrix A)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (hIrr : K.IsIrreducible) {lam : ℝ} (hlam : 0 < lam) :
    ∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStronglyConvexWrt {x | kernelPnPObj A b K lam x ≠ ⊤}
        (Matrix.weightedNorm (kernelNormDiag K)) μ (fun x ↦ (kernelPnPObj A b K lam x).toReal) :=
  exists_isStronglyConvexWrt_kernelPnPObj_of_isIrreducible_of_allOnes_ne_zero
    hA.toEuclideanLin_allOnes_ne_zero b hK hIrr hlam

end WeightedStrongConvexity

/-! ### Counterexample to Unrepaired Corollary 3.2 and Nonsymmetric Kernel Witness -/

section WitnessesAndCounterexamples

/-- Counterexample demonstrating that irreducibility of `K` cannot be omitted in Corollary 3.2:
for `K = I₂` (which satisfies `IsKernelMatrix K`) and the valid inpainting matrix `A = [1, 0]`
(`IsInpaintingMatrix A`), `fix(W) = ℝ²` meets `N(A)` along `(0, 1)ᵀ`, so `kernelPnPObj A b K 1`
fails to be `D`-strongly convex. -/
theorem kernel_cor_missing_irreducible_counterexample (b : EuclideanSpace ℝ (Fin 1)) :
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    Nontrivial (Fin 2) ∧
      IsKernelMatrix K ∧ IsInpaintingMatrix A ∧
      ¬ ∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStronglyConvexWrt
        {x | kernelPnPObj A b K 1 x ≠ ⊤} (Matrix.weightedNorm (kernelNormDiag K)) μ
        (fun x ↦ (kernelPnPObj A b K 1 x).toReal) := by
  dsimp only
  let K : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  have hK : IsKernelMatrix K := by
    refine ⟨Matrix.PosSemidef.one, fun i j ↦ ?_, fun i ↦ ?_⟩
    · by_cases hij : i = j <;> simp [K, hij]
    · simp [K]
  have hA : IsInpaintingMatrix A := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ⟨0, 0, ?_⟩⟩
    · fin_cases i; fin_cases j <;> simp [A]
    · fin_cases i; simp [A]
    · simp [A]
  refine ⟨inferInstance, hK, hA, ?_⟩
  rw [exists_isStronglyConvexWrt_kernelPnPObj_iff A b hK zero_lt_one]
  intro hbot
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hAv : A.toEuclideanLin v = 0 := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i
    simp [A, v, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hKrow : ∀ i : Fin 2, kernelRowSum K i = 1 := fun i ↦ by
    fin_cases i <;> simp [K, kernelRowSum_def]
  have hWv : (1 - kernelDenoiser K).toEuclideanLin v = 0 := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [K, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        hK.kernelDenoiser_apply, hKrow]
  have hv_mem : v ∈ LinearMap.ker A.toEuclideanLin ⊓
      LinearMap.ker (1 - kernelDenoiser K).toEuclideanLin := ⟨hAv, hWv⟩
  rw [hbot, Submodule.mem_bot] at hv_mem
  have hv1 : v 1 = 0 := by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hv_mem
  simp [v] at hv1

/-- Active `Fin 2` non-vacuity and genuine nonsymmetric kernel denoiser witness:
`K = [[3, 1], [1, 2]]` is an irreducible kernel matrix whose normalized denoiser `W = D⁻¹ K` is
nonsymmetric (`W 0 1 = 1/4 ≠ 1/3 = W 1 0`), yet for inpainting `A = [1, 0]` the objective
`kernelPnPObj A b K 1` is `D`-strongly convex and `W` is the `D`-metric proximal operator of
`kernelDenoiserReg K`. -/
theorem kernelDenoiser_fin_two_nonsym_witness (b : EuclideanSpace ℝ (Fin 1)) :
    let K : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 3
        | 0, 1 => 1
        | 1, 0 => 1
        | 1, 1 => 2
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    Nontrivial (Fin 2) ∧
      IsKernelMatrix K ∧ K.IsIrreducible ∧ IsInpaintingMatrix A ∧
      ¬ (kernelDenoiser K).IsHermitian ∧
      (∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStronglyConvexWrt
        {x | kernelPnPObj A b K 1 x ≠ ⊤} (Matrix.weightedNorm (kernelNormDiag K)) μ
        (fun x ↦ (kernelPnPObj A b K 1 x).toReal)) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        TauCeti.variableMetricProx (kernelNormDiag K) (kernelDenoiserReg K) x =
          (kernelDenoiser K).toEuclideanLin x := by
  dsimp only
  let K : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 3
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => 2
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  have hKherm : K.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K]
  have hKpsd : K.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hKherm, fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, K, Matrix.of_apply]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  have hKnn : ∀ i j : Fin 2, 0 ≤ K i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [K]
  have hK : IsKernelMatrix K := ⟨hKpsd, hKnn, fun i ↦ by fin_cases i <;> simp [K]⟩
  have hKirr : K.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hKnn]
    intro i j
    refine ⟨1, zero_lt_one, ?_⟩
    rw [pow_one]
    fin_cases i <;> fin_cases j <;> simp [K]
  have hA : IsInpaintingMatrix A := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ⟨0, 0, ?_⟩⟩
    · fin_cases i; fin_cases j <;> simp [A]
    · fin_cases i; simp [A]
    · simp [A]
  have hnonsym : ¬ (kernelDenoiser K).IsHermitian := by
    intro hh
    have h01 := congrFun (congrFun hh 0) 1
    simp only [Matrix.conjTranspose_apply, star_trivial, hK.kernelDenoiser_apply, kernelRowSum_def,
      Fin.sum_univ_two, K, Matrix.of_apply] at h01
    norm_num at h01
  exact ⟨inferInstance, hK, hKirr, hA, hnonsym,
    exists_isStronglyConvexWrt_kernelPnPObj_inpainting hA b hK hKirr zero_lt_one,
    fun x ↦ variableMetricProx_kernelDenoiserReg hK x⟩

end WitnessesAndCounterexamples

end Papers.arxiv_2411_01027
