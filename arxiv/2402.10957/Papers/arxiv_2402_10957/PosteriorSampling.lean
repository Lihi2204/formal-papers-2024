/-
Copyright (c) 2026 Joseph Hart, Bart van Bloemen Waanders, and the Formal Papers contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   "Hyper-differential sensitivity analysis with respect to model discrepancy: Posterior Optimal
   Solution Sampling", arXiv:2402.10957, https://arxiv.org/abs/2402.10957. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10957.PosteriorMean
public import Papers.arxiv_2402_10957.HessianProjectionAndLaplacian

import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Posterior Covariance Factorization, Theorem 4.2, and Projected Sampling Law (`arXiv:2402.10957`)

Full eigendecomposition `C = Q Υ Qᵀ` of `C`, factorization `Σ = T Tᵀ`, block-rotation orthogonality
and mode-block action of `I_{n+1} ⊗ (M_u^{1/2} X)`, Theorem 4.2 for
`θ̄ + θ̂ + θ̆`, and the pushforward Gaussian law of Algorithm 1 (`arXiv:2402.10957`, §§4.3, 5.1, B).

## Main declarations

- `fullModeEquiv`: equivalence `((Fin N × Fin m) ⊕ (Fin (n - N + 1) × Fin m)) ≃ ThetaIdx m n`.
- `complementEigVec`, `complementEigMat`, `posteriorEigMatQ`, `posteriorEigDiagUpsilon`,
  `posteriorCovFactorT`, `priorBlockRot`: complement eigenvectors (`\eqref{eqn:X_evec_ortho}`),
  `Q`, `Υ`, `T = √α_d L⁻ᵀ Q Υ^{-1/2}` (`\eqref{eqn:T}`), and `I_{n+1} ⊗ (M_u^{1/2} X)`.
- `posteriorEigMatQ_transpose_mul_self`, `posteriorEigMatQ_mul_transpose_self`,
  `posteriorMatC_eq_eigendecomp`, `posteriorMatC_inv_eq_eigendecomp`,
  `posteriorCov_eq_mul_transpose_factorT`: `Qᵀ Q = 1`, `Q Qᵀ = 1`, `C = Q Υ Qᵀ`, `C⁻¹ = Q Υ⁻¹ Qᵀ`,
  and `Σ = T Tᵀ` (`\eqref{eqn:Sigma_factor}`).
- `priorBlockRot_transpose_mul_self`, `priorBlockRot_mul_transpose_self`,
  `posteriorCovFactorT_mulVec`, `posteriorCovFactorT_mul_priorBlockRot_transpose_mulVec`:
  block-rotation orthogonality and mode-block action (`posteriorHatVec + posteriorBreveVec`).
- `hasLaw_posteriorSample`, `hasLaw_projectedPosteriorSample`: Theorem 4.2 and Algorithm 1 law.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.10957`):
- Section 4.3: Assumption 2, Theorem 4.2.
- Section 5.1: Algorithm 1 (line 634).
- Appendix B, "Proof of Theorem 4.2" (lines 987–1043).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2402_10957

/-! ### 1. Full Eigenbasis `Q` of `C`, Covariance Factor `T`, and Block Rotation -/

section CovarianceFactorization

variable {m n N : ℕ}

/-- Fiber-preserving equivalence `((Fin N × Fin m) ⊕ (Fin (n - N + 1) × Fin m)) ≃ ThetaIdx m n`. -/
def fullModeEquiv (hz : N ≤ n) :
    ((Fin N × Fin m) ⊕ (Fin (n - N + 1) × Fin m)) ≃ ThetaIdx m n :=
  ((Equiv.sumProdDistrib (Fin N) (Fin (n - N + 1)) (Fin m)).symm.trans
    (Equiv.prodCongr (finSumFinEquiv.trans (finCongr (by omega))) (Equiv.refl (Fin m)))).trans
    { toFun := fun sj ↦ Fin.cases (Sum.inl sj.2) (fun r ↦ Sum.inr (sj.2, r)) sj.1
      invFun := fun idx ↦ match idx with | Sum.inl j => (0, j) | Sum.inr (j, r) => (r.succ, j)
      left_inv := fun ⟨s, j⟩ ↦ by refine Fin.cases ?_ ?_ s <;> simp
      right_inv := fun idx ↦ by rcases idx with j | ⟨j, r⟩ <;> simp }

/-- Complement eigenvector `[0; e_j ⊗ z̆_k]` of `posteriorMatC` (`\eqref{eqn:X_evec_ortho}`). -/
def complementEigVec (z_breve : Fin (n - N + 1) → Fin n → ℝ)
    (kj : Fin (n - N + 1) × Fin m) : ThetaIdx m n → ℝ :=
  vec2 0 (kronVec (Pi.single kj.2 1) (z_breve kj.1))

theorem complementEigVec_def (z_breve : Fin (n - N + 1) → Fin n → ℝ)
    (kj : Fin (n - N + 1) × Fin m) : complementEigVec (m := m) z_breve kj =
      vec2 0 (kronVec (Pi.single kj.2 1) (z_breve kj.1)) := by rfl

/-- Matrix whose columns are the `m (n - N + 1)` complement eigenvectors `complementEigVec`. -/
def complementEigMat (z_breve : Fin (n - N + 1) → Fin n → ℝ) :
    Matrix (ThetaIdx m n) (Fin (n - N + 1) × Fin m) ℝ :=
  Matrix.of fun idx kj ↦ complementEigVec z_breve kj idx

theorem complementEigMat_def (z_breve : Fin (n - N + 1) → Fin n → ℝ) :
    complementEigMat (m := m) z_breve =
      Matrix.of fun idx kj ↦ complementEigVec z_breve kj idx := by rfl

@[simp] theorem complementEigMat_apply (z_breve : Fin (n - N + 1) → Fin n → ℝ)
    (idx : ThetaIdx m n) (kj : Fin (n - N + 1) × Fin m) :
    complementEigMat z_breve idx kj = complementEigVec z_breve kj idx := by rfl

/-- Full `p × p` eigenvector matrix `Q` of `posteriorMatC` from `Lᵀ Ψ` and `complementEigMat`. -/
def posteriorEigMatQ (M_u X : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (z_breve : Fin (n - N + 1) → Fin n → ℝ)
    (hz : N ≤ n) : Matrix (ThetaIdx m n) (ThetaIdx m n) ℝ :=
  (Matrix.fromCols ((priorFactorL M_u X lam W_z M_z ztilde)ᵀ *
    obsRightSingMat X lam W_z M_z z ztilde Γ μ) (complementEigMat z_breve)).submatrix
    id (fullModeEquiv hz).symm

theorem posteriorEigMatQ_def (M_u X : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (z_breve : Fin (n - N + 1) → Fin n → ℝ)
    (hz : N ≤ n) : posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz =
      (Matrix.fromCols ((priorFactorL M_u X lam W_z M_z ztilde)ᵀ *
        obsRightSingMat X lam W_z M_z z ztilde Γ μ) (complementEigMat z_breve)).submatrix
        id (fullModeEquiv hz).symm := by rfl

/-- Eigenvalue vector `Υ` of `posteriorMatC`: `α_d + Φ_{i, j}²` on data modes, `α_d` elsewhere. -/
def posteriorEigDiagUpsilon (α_d : ℝ) (μ : Fin N → ℝ) (lam : Fin m → ℝ)
    (hz : N ≤ n) (idx : ThetaIdx m n) : ℝ :=
  Sum.elim (fun ij : Fin N × Fin m ↦ α_d + obsSingDiag μ lam ij ^ 2)
    (fun _ : Fin (n - N + 1) × Fin m ↦ α_d) ((fullModeEquiv hz).symm idx)

theorem posteriorEigDiagUpsilon_def (α_d : ℝ) (μ : Fin N → ℝ) (lam : Fin m → ℝ)
    (hz : N ≤ n) (idx : ThetaIdx m n) : posteriorEigDiagUpsilon α_d μ lam hz idx =
      Sum.elim (fun ij : Fin N × Fin m ↦ α_d + obsSingDiag μ lam ij ^ 2)
        (fun _ : Fin (n - N + 1) × Fin m ↦ α_d) ((fullModeEquiv hz).symm idx) := by rfl

/-- Square-root factor `T = √α_d • (L⁻ᵀ * Q * diagonal (Υ^{-1/2}))` (`\eqref{eqn:T}`). -/
def posteriorCovFactorT (α_d : ℝ) (M_u X : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (z_breve : Fin (n - N + 1) → Fin n → ℝ)
    (hz : N ≤ n) : Matrix (ThetaIdx m n) (ThetaIdx m n) ℝ :=
  Real.sqrt α_d • (((priorFactorL M_u X lam W_z M_z ztilde)⁻¹)ᵀ *
    posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz *
    diagonal (fun idx ↦ (Real.sqrt (posteriorEigDiagUpsilon α_d μ lam hz idx))⁻¹))

theorem posteriorCovFactorT_def (α_d : ℝ) (M_u X : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (z_breve : Fin (n - N + 1) → Fin n → ℝ)
    (hz : N ≤ n) : posteriorCovFactorT α_d M_u X lam W_z M_z z ztilde Γ μ z_breve hz =
      Real.sqrt α_d • (((priorFactorL M_u X lam W_z M_z ztilde)⁻¹)ᵀ *
        posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz *
        diagonal (fun idx ↦ (Real.sqrt (posteriorEigDiagUpsilon α_d μ lam hz idx))⁻¹)) := by rfl

/-- Block-diagonal orthogonal matrix `I_{n+1} ⊗ (M_u^{1/2} X)` on `ThetaIdx m n`. -/
def priorBlockRot (M_u X : Matrix (Fin m) (Fin m) ℝ) (n : ℕ) :
    Matrix (ThetaIdx m n) (ThetaIdx m n) ℝ :=
  Matrix.fromBlocks (CFC.sqrt M_u * X) 0 0 ((CFC.sqrt M_u * X) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))

theorem priorBlockRot_def (M_u X : Matrix (Fin m) (Fin m) ℝ) (n : ℕ) : priorBlockRot M_u X n =
    Matrix.fromBlocks (CFC.sqrt M_u * X) 0 0
      ((CFC.sqrt M_u * X) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) := by rfl

/-- Cross-orthogonality `(Lᵀ *ᵥ ψ_{i, j}) ⬝ᵥ complementEigVec z_breve kj = 0`. -/
theorem priorFactorL_transpose_obsRightSingVec_dotProduct_complementEigVec
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef) (hMz : M_z.IsSymm)
    (hMz_unit : IsUnit M_z) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde)
    (hb : IsComplementBasis W_z z ztilde z_breve) (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ)
    (ij : Fin N × Fin m) (kj : Fin (n - N + 1) × Fin m) :
    ((priorFactorL M_u X lam W_z M_z ztilde)ᵀ *ᵥ
        obsRightSingVec X lam W_z M_z z ztilde Γ μ ij) ⬝ᵥ complementEigVec z_breve kj = 0 := by
  rcases ij with ⟨i, j⟩; rcases kj with ⟨k, j'⟩
  rw [priorFactorL_transpose_mulVec_obsRightSingVec hX hWz hMz hMz_unit z ztilde Γ μ i j,
    complementEigVec_def, smul_dotProduct, dotProduct_vec2, dotProduct_zero, zero_add,
    dotProduct_kronVec, gramVecY_eq_sum, mulVec_sum]
  have hy0 : (∑ ℓ : Fin N, (CFC.sqrt W_z)⁻¹ *ᵥ (Γ ℓ i • (z ℓ - ztilde))) ⬝ᵥ z_breve k = 0 := by
    rw [sum_dotProduct]; refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    rw [mulVec_smul, smul_dotProduct, dotProduct_comm,
      hb.dotProduct_inv_sqrt_sub_eq_zero hN hz0 k ℓ, smul_zero]
  rw [hy0, mul_zero, smul_zero]

/-- Euclidean orthonormality of the complement eigenvectors `complementEigVec`. -/
theorem complementEigVec_dotProduct {W_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ}
    {ztilde : Fin n → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hb : IsComplementBasis W_z z ztilde z_breve) (kj₁ kj₂ : Fin (n - N + 1) × Fin m) :
    complementEigVec (m := m) z_breve kj₁ ⬝ᵥ complementEigVec (m := m) z_breve kj₂ =
      if kj₁ = kj₂ then 1 else 0 := by
  obtain ⟨hb_orth, -⟩ := (isComplementBasis_iff W_z z ztilde z_breve).mp hb
  rcases kj₁ with ⟨k₁, j₁⟩; rcases kj₂ with ⟨k₂, j₂⟩
  rw [complementEigVec_def, complementEigVec_def, dotProduct_vec2, dotProduct_zero, zero_add,
    dotProduct_kronVec, hb_orth k₁ k₂]
  by_cases hk : k₁ = k₂ <;> by_cases hj : j₁ = j₂ <;> simp [Prod.ext_iff, hk, hj, dotProduct_single]

/-- **Left orthogonality `Qᵀ * Q = 1` of `posteriorEigMatQ`** (Appendix B, line 1022). -/
theorem posteriorEigMatQ_transpose_mul_self
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ} {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ}
    {z_breve : Fin (n - N + 1) → Fin n → ℝ} (hX : IsWeightedEigenbasis W_u M_u X lam)
    (hWz : W_z.PosDef) (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z) (hN : 0 < N)
    (hz0 : z ⟨0, hN⟩ = ztilde) (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ)
    (hb : IsComplementBasis W_z z ztilde z_breve) (hz : N ≤ n) :
    (posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz)ᵀ *
      posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz = 1 := by
  let L := priorFactorL M_u X lam W_z M_z ztilde
  let Ψ := obsRightSingMat X lam W_z M_z z ztilde Γ μ
  let U := Lᵀ * Ψ; let V := complementEigMat (m := m) z_breve
  have hUtU : Uᵀ * U = 1 :=
    transpose_priorFactorL_mul_obsRightSingMat_orthonormal hX hWz hMz hMz_unit hΓ
  have hUtV : Uᵀ * V = 0 := by
    ext ij kj
    have hcol : (fun idx ↦ U idx ij) = Lᵀ *ᵥ obsRightSingVec X lam W_z M_z z ztilde Γ μ ij := by
      ext idx; simp [U, Ψ, Matrix.mul_apply, mulVec, dotProduct]
    change (fun idx ↦ U idx ij) ⬝ᵥ complementEigVec z_breve kj = 0; rw [hcol]
    exact priorFactorL_transpose_obsRightSingVec_dotProduct_complementEigVec hX hWz hMz hMz_unit
      hN hz0 hb Γ μ ij kj
  have hVtU : Vᵀ * U = 0 := by
    rw [← transpose_transpose (Vᵀ * U), Matrix.transpose_mul, transpose_transpose, hUtV,
      transpose_zero]
  have hVtV : Vᵀ * V = 1 := by
    ext kj₁ kj₂; change complementEigVec z_breve kj₁ ⬝ᵥ complementEigVec z_breve kj₂ = _
    rw [complementEigVec_dotProduct hb, Matrix.one_apply]
  have hraw : (Matrix.fromCols U V)ᵀ * Matrix.fromCols U V = 1 := by
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, hUtU, hUtV, hVtU, hVtV,
      Matrix.fromBlocks_one]
  ext r s
  simpa [posteriorEigMatQ_def, L, Ψ, U, V, Matrix.mul_apply, Matrix.one_apply] using
    congr_fun (congr_fun hraw ((fullModeEquiv hz).symm r)) ((fullModeEquiv hz).symm s)

/-- **Right orthogonality `Q * Qᵀ = 1` of `posteriorEigMatQ`**. -/
theorem posteriorEigMatQ_mul_transpose_self
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ} {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ}
    {z_breve : Fin (n - N + 1) → Fin n → ℝ} (hX : IsWeightedEigenbasis W_u M_u X lam)
    (hWz : W_z.PosDef) (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z) (hN : 0 < N)
    (hz0 : z ⟨0, hN⟩ = ztilde) (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ)
    (hb : IsComplementBasis W_z z ztilde z_breve) (hz : N ≤ n) :
    posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz *
      (posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz)ᵀ = 1 :=
  mul_eq_one_comm.mpr (posteriorEigMatQ_transpose_mul_self hX hWz hMz hMz_unit hN hz0 hΓ hb hz)

/-- Strict positivity of every eigenvalue in `posteriorEigDiagUpsilon` for `α_d > 0`. -/
theorem posteriorEigDiagUpsilon_pos {α_d : ℝ} {μ : Fin N → ℝ} {lam : Fin m → ℝ}
    (hα : 0 < α_d) (hz : N ≤ n) (idx : ThetaIdx m n) :
    0 < posteriorEigDiagUpsilon α_d μ lam hz idx := by
  rw [posteriorEigDiagUpsilon_def]; rcases (fullModeEquiv hz).symm idx with ij | kj
  · dsimp only [Sum.elim_inl]; linarith [sq_nonneg (obsSingDiag μ lam ij)]
  · exact hα

/-- **Full spectral decomposition `C = Q * diagonal Υ * Qᵀ`** (Appendix B, line 1024). -/
theorem posteriorMatC_eq_eigendecomp
    {α_d : ℝ} {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef) (hMz : M_z.IsSymm)
    (hMz_unit : IsUnit M_z) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde)
    (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ)
    (hb : IsComplementBasis W_z z ztilde z_breve) (hz : N ≤ n) :
    posteriorMatC α_d M_u X lam W_z M_z z ztilde Γ μ =
      posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz *
        diagonal (posteriorEigDiagUpsilon α_d μ lam hz) *
        (posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz)ᵀ := by
  let L := priorFactorL M_u X lam W_z M_z ztilde
  let Ψ := obsRightSingMat X lam W_z M_z z ztilde Γ μ
  let U := Lᵀ * Ψ; let Q := posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz
  let d₀ : (Fin N × Fin m) ⊕ (Fin (n - N + 1) × Fin m) → ℝ :=
    Sum.elim (fun ij ↦ obsSingDiag μ lam ij ^ 2) 0
  have hQQt : Q * Qᵀ = 1 := posteriorEigMatQ_mul_transpose_self hX hWz hMz hMz_unit hN hz0 hΓ hb hz
  have hΥ_split : diagonal (posteriorEigDiagUpsilon α_d μ lam hz) =
      α_d • 1 + diagonal (fun idx ↦ d₀ ((fullModeEquiv hz).symm idx)) := by
    ext a b; by_cases hab : a = b
    · subst hab; simp only [posteriorEigDiagUpsilon_def, diagonal_apply_eq, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, d₀]
      rcases (fullModeEquiv hz).symm a with ij | kj <;> simp
    · simp [hab]
  have hd₀_mul : Q * diagonal (fun idx ↦ d₀ ((fullModeEquiv hz).symm idx)) * Qᵀ =
      U * diagonal (fun ij ↦ obsSingDiag μ lam ij ^ 2) * Uᵀ := by
    ext a b; simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, transpose_apply]
    rw [← (fullModeEquiv hz).sum_comp, Fintype.sum_sum_type]
    have hq : ∀ ij c, Q c (fullModeEquiv hz (Sum.inl ij)) = U c ij := fun ij c ↦ by
      simp [Q, posteriorEigMatQ_def, L, Ψ, U]
    simp [d₀, hq]
  rw [hΥ_split, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    hQQt, hd₀_mul, posteriorMatC_def]
  dsimp only [L, Ψ, U]; simp only [Matrix.transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Spectral inverse `C⁻¹ = Q * diagonal Υ⁻¹ * Qᵀ` via `posteriorEigMatQ`. -/
theorem posteriorMatC_inv_eq_eigendecomp
    {α_d : ℝ} {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hα : 0 < α_d) (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef)
    (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde)
    (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ)
    (hb : IsComplementBasis W_z z ztilde z_breve) (hz : N ≤ n) :
    (posteriorMatC α_d M_u X lam W_z M_z z ztilde Γ μ)⁻¹ =
      posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz *
        diagonal (posteriorEigDiagUpsilon α_d μ lam hz)⁻¹ *
        (posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz)ᵀ := by
  let Q := posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz
  let Υ := posteriorEigDiagUpsilon α_d μ lam hz
  have hQtQ : Qᵀ * Q = 1 := posteriorEigMatQ_transpose_mul_self hX hWz hMz hMz_unit hN hz0 hΓ hb hz
  have hQQt : Q * Qᵀ = 1 := posteriorEigMatQ_mul_transpose_self hX hWz hMz hMz_unit hN hz0 hΓ hb hz
  have hdiag : diagonal Υ * diagonal Υ⁻¹ = 1 := by
    rw [diagonal_mul_diagonal]; ext a b; by_cases hab : a = b
    · subst hab; simpa only [diagonal_apply_eq, Matrix.one_apply_eq, Pi.inv_apply] using
        mul_inv_cancel₀ (posteriorEigDiagUpsilon_pos hα hz a).ne'
    · simp [hab]
  refine Matrix.inv_eq_right_inv ?_
  rw [posteriorMatC_eq_eigendecomp hX hWz hMz hMz_unit hN hz0 hΓ hb hz]
  calc (Q * diagonal Υ * Qᵀ) * (Q * diagonal Υ⁻¹ * Qᵀ)
      = Q * diagonal Υ * (Qᵀ * Q) * diagonal Υ⁻¹ * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (diagonal Υ * diagonal Υ⁻¹) * Qᵀ := by
          rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hdiag, Matrix.mul_one, hQQt]

/-- **Square-root covariance factorization `Σ = T * Tᵀ`** (`\eqref{eqn:Sigma_factor}`). -/
theorem posteriorCov_eq_mul_transpose_factorT
    {α_d : ℝ} {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hα : 0 < α_d) (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef)
    (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde)
    (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ)
    (hb : IsComplementBasis W_z z ztilde z_breve) (hz : N ≤ n) :
    posteriorCov α_d W_u M_u W_z M_z z ztilde =
      posteriorCovFactorT α_d M_u X lam W_z M_z z ztilde Γ μ z_breve hz *
        (posteriorCovFactorT α_d M_u X lam W_z M_z z ztilde Γ μ z_breve hz)ᵀ := by
  let Υ := posteriorEigDiagUpsilon α_d μ lam hz
  have hdiag_sq : diagonal (fun idx ↦ (Real.sqrt (Υ idx))⁻¹) *
      diagonal (fun idx ↦ (Real.sqrt (Υ idx))⁻¹) = diagonal Υ⁻¹ := by
    rw [diagonal_mul_diagonal]; congr 1; ext idx
    rw [← mul_inv, Real.mul_self_sqrt (posteriorEigDiagUpsilon_pos hα hz idx).le, Pi.inv_apply]
  rw [posteriorCov_eq_factor hα hX hWz hMz hMz_unit hΓ,
    posteriorMatC_inv_eq_eigendecomp hα hX hWz hMz hMz_unit hN hz0 hΓ hb hz,
    posteriorCovFactorT_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt hα.le]
  congr 1
  simp only [Matrix.transpose_mul, diagonal_transpose, transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal _) (diagonal _), hdiag_sq]

/-- Left orthogonality `(I_{n+1} ⊗ M_u^{1/2} X)ᵀ (I_{n+1} ⊗ M_u^{1/2} X) = 1`. -/
theorem priorBlockRot_transpose_mul_self {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (hX : IsWeightedEigenbasis W_u M_u X lam) (n : ℕ) :
    (priorBlockRot M_u X n)ᵀ * priorBlockRot M_u X n = 1 := by
  obtain ⟨hXM, -, -⟩ := isWeightedEigenbasis_iff.mp hX
  let S : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt M_u * X
  have hS_symm : (CFC.sqrt M_u)ᵀ = CFC.sqrt M_u := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M_u)).isHermitian.eq]
  have hStS : Sᵀ * S = 1 := by
    calc Sᵀ * S = Xᵀ * (CFC.sqrt M_u * CFC.sqrt M_u) * X := by
            simp only [S, Matrix.transpose_mul, hS_symm, Matrix.mul_assoc]
      _ = 1 := by rw [CFC.sqrt_mul_sqrt_self M_u hX.posDef_right.posSemidef.nonneg, hXM]
  rw [priorBlockRot_def]
  change (Matrix.fromBlocks S 0 0 (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)))ᵀ *
      Matrix.fromBlocks S 0 0 (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) = 1
  rw [Matrix.fromBlocks_transpose, ← Matrix.kroneckerMap_transpose, transpose_one,
    Matrix.fromBlocks_multiply]
  simp only [transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    ← Matrix.mul_kronecker_mul, hStS, Matrix.mul_one, Matrix.one_kronecker_one,
    Matrix.fromBlocks_one]

/-- Right orthogonality `(I_{n+1} ⊗ M_u^{1/2} X) (I_{n+1} ⊗ M_u^{1/2} X)ᵀ = 1`. -/
theorem priorBlockRot_mul_transpose_self {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (hX : IsWeightedEigenbasis W_u M_u X lam) (n : ℕ) :
    priorBlockRot M_u X n * (priorBlockRot M_u X n)ᵀ = 1 :=
  mul_eq_one_comm.mpr (priorBlockRot_transpose_mul_self hX n)

end CovarianceFactorization

/-! ### 2. Mode-Block Action of `T`, Theorem 4.2, and Projected Posterior Law -/

section PosteriorSamplingLaw

variable {m n N : ℕ}

private def hatModeMat (m : ℕ) (α_d : ℝ) (W_z M_z : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) (Γ : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (i : Fin N) : Matrix (ThetaIdx m n) (Fin m) ℝ :=
  let g_i : Fin N → ℝ := fun s ↦ Γ s i
  Matrix.of fun idx r ↦ (Real.sqrt α_d • (Real.sqrt (μ i))⁻¹ •
    vec2 (gramScalarS W_z z ztilde g_i • Pi.single r 1)
      (kronVec (Pi.single r 1) (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ gramVecY z ztilde g_i)))) idx

private lemma hatModeMat_mulVec (α_d : ℝ) (W_z M_z : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) (Γ : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (i : Fin N) (u : Fin m → ℝ) :
    hatModeMat m α_d W_z M_z z ztilde Γ μ i *ᵥ u =
      Real.sqrt α_d • (Real.sqrt (μ i))⁻¹ • (let g_i : Fin N → ℝ := fun s ↦ Γ s i
        vec2 (gramScalarS W_z z ztilde g_i • u)
          (kronVec u (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ gramVecY z ztilde g_i)))) := by
  ext (r₀ | ⟨r₀, k₀⟩) <;>
    simp [hatModeMat, mulVec, dotProduct, Pi.single_apply, mul_left_comm, mul_comm]

private def breveModeMat (m : ℕ) (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (ztilde : Fin n → ℝ)
    (z_breve : Fin (n - N + 1) → Fin n → ℝ) (k : Fin (n - N + 1)) :
    Matrix (ThetaIdx m n) (Fin m) ℝ :=
  Matrix.of fun idx r ↦ vec2 (breveScalarS W_z ztilde (z_breve k) • Pi.single r 1)
    (kronVec (Pi.single r 1) (breveVecY W_z M_z (z_breve k))) idx

private lemma breveModeMat_mulVec (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (ztilde : Fin n → ℝ)
    (z_breve : Fin (n - N + 1) → Fin n → ℝ) (k : Fin (n - N + 1)) (u : Fin m → ℝ) :
    breveModeMat m W_z M_z ztilde z_breve k *ᵥ u = vec2 (breveScalarS W_z ztilde (z_breve k) • u)
      (kronVec u (breveVecY W_z M_z (z_breve k))) := by
  ext (r₀ | ⟨r₀, k₀⟩) <;> simp [breveModeMat, mulVec, dotProduct, Pi.single_apply, mul_comm]

private lemma mul_X_diagonal_apply (M : Matrix (ThetaIdx m n) (Fin m) ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) (idx : ThetaIdx m n) (j : Fin m) :
    (M * X * diagonal c) idx j = c j * (M *ᵥ fun r ↦ X r j) idx := by
  rw [Matrix.mul_diagonal, Matrix.mul_apply, mulVec, dotProduct, mul_comm]

private lemma mul_X_diagonal_mul_transpose (M : Matrix (ThetaIdx m n) (Fin m) ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) :
    (M * X * diagonal (fun j ↦ (Real.sqrt (d j))⁻¹)) *
      (M * X * diagonal (fun j ↦ (Real.sqrt (d j))⁻¹))ᵀ = M * (X * diagonal d⁻¹ * Xᵀ) * Mᵀ := by
  have hsq : diagonal (fun j ↦ (Real.sqrt (d j))⁻¹) *
      diagonal (fun j ↦ (Real.sqrt (d j))⁻¹) = diagonal d⁻¹ := by
    rw [diagonal_mul_diagonal]; congr 1; ext j
    rw [← mul_inv, Real.mul_self_sqrt (hd j), Pi.inv_apply]
  simp only [Matrix.transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal _) (diagonal _), hsq]

/-- Action of `(priorFactorLInv X lam W_z M_z ztilde)ᵀ` on `complementEigVec z_breve (k, j)`. -/
theorem priorFactorLInv_transpose_mulVec_complementEigVec
    {X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hWz : W_z.PosDef) (hMz : M_z.IsSymm) (ztilde : Fin n → ℝ)
    (z_breve : Fin (n - N + 1) → Fin n → ℝ) (k : Fin (n - N + 1)) (j : Fin m) :
    (priorFactorLInv X lam W_z M_z ztilde)ᵀ *ᵥ complementEigVec z_breve (k, j) =
      (Real.sqrt (lam j))⁻¹ • vec2 (breveScalarS W_z ztilde (z_breve k) • fun r ↦ X r j)
        (kronVec (fun r ↦ X r j) (breveVecY W_z M_z (z_breve k))) := by
  let Uinv : Matrix (Fin m) (Fin m) ℝ := diagonal (fun r ↦ (Real.sqrt (lam r))⁻¹) * Xᵀ
  have hUinvT : Uinvᵀ = X * diagonal (fun r ↦ (Real.sqrt (lam r))⁻¹) := by
    simp [Uinv, Matrix.transpose_mul]
  have hX_single : (X * diagonal (fun r ↦ (Real.sqrt (lam r))⁻¹)) *ᵥ Pi.single j 1 =
      (Real.sqrt (lam j))⁻¹ • fun r ↦ X r j := by
    ext r; simp [mulVec, dotProduct, Matrix.mul_diagonal, Pi.single_apply, mul_comm]
  have hSinv_symm : ((CFC.sqrt W_z)⁻¹).IsSymm := by
    rw [← hWz.invSqrt_def]; exact hWz.isSymm_invSqrt
  have hR_trans : ((CFC.sqrt W_z)⁻¹ * M_z⁻¹)ᵀ = M_z⁻¹ * (CFC.sqrt W_z)⁻¹ := by
    rw [Matrix.transpose_mul, hMz.inv.eq, hSinv_symm.eq]
  have hdot : (-((CFC.sqrt W_z)⁻¹ *ᵥ ztilde)) ⬝ᵥ z_breve k =
      breveScalarS W_z ztilde (z_breve k) := by
    rw [neg_dotProduct, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hSinv_symm.eq,
      breveScalarS_def, dotProduct_comm]
  rw [priorFactorLInv_def, complementEigVec_def]
  change (Matrix.fromBlocks Uinv 0 (kronColVec Uinv (-((CFC.sqrt W_z)⁻¹ *ᵥ ztilde)))
      (Uinv ⊗ₖ ((CFC.sqrt W_z)⁻¹ * M_z⁻¹)))ᵀ *ᵥ vec2 0 (kronVec (Pi.single j 1) (z_breve k)) = _
  rw [Matrix.fromBlocks_transpose, transpose_zero, transpose_kronColVec,
    ← Matrix.kroneckerMap_transpose, hUinvT, hR_trans, fromBlocks_mulVec_vec2, mulVec_zero,
    zero_add, zero_mulVec, zero_add, kronRowVec_mulVec_kronVec, kronecker_mulVec_kronVec,
    hX_single, hdot]
  ext (r | ⟨r, s⟩)
  · simp only [Pi.smul_apply, vec2_inl, smul_eq_mul]; ring
  · simp only [Pi.smul_apply, vec2_inr, kronVec_apply, smul_eq_mul, mulVec_mulVec, breveVecY_def]
    ring

private lemma posteriorCovFactorT_col_inl
    {α_d : ℝ} {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef) (hMz_unit : IsUnit M_z)
    (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ)
    (hα : 0 < α_d) (hz : N ≤ n) (i : Fin N) (j : Fin m) (idx : ThetaIdx m n) :
    posteriorCovFactorT α_d M_u X lam W_z M_z z ztilde Γ μ z_breve hz idx
        (fullModeEquiv hz (Sum.inl (i, j))) = (hatModeMat m α_d W_z M_z z ztilde Γ μ i * X *
          diagonal (fun r ↦ (Real.sqrt (α_d * lam r + μ i))⁻¹)) idx j := by
  obtain ⟨-, -, hlam_pos⟩ := isWeightedEigenbasis_iff.mp hX
  let L := priorFactorL M_u X lam W_z M_z ztilde
  let Ψ := obsRightSingMat X lam W_z M_z z ztilde Γ μ
  have hLinvT_LT : (L⁻¹)ᵀ * Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, priorFactorL_inv_eq hX hWz hMz_unit ztilde,
      priorFactorL_mul_priorFactorLInv hX hWz hMz_unit ztilde, transpose_one]
  have hmul : ((L⁻¹)ᵀ * posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz) idx
      (fullModeEquiv hz (Sum.inl (i, j))) =
      obsRightSingVec X lam W_z M_z z ztilde Γ μ (i, j) idx := by
    have h1 : (fun r ↦ posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz r
        (fullModeEquiv hz (Sum.inl (i, j)))) = Lᵀ *ᵥ fun r ↦ Ψ r (i, j) := by
      ext r; simp [posteriorEigMatQ_def, L, Ψ, Matrix.mul_apply, mulVec, dotProduct]
    calc ((L⁻¹)ᵀ * posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz) idx
            (fullModeEquiv hz (Sum.inl (i, j)))
        = (((L⁻¹)ᵀ * Lᵀ) *ᵥ fun r ↦ Ψ r (i, j)) idx := by
            rw [← mulVec_mulVec, ← h1]; simp [Matrix.mul_apply, mulVec, dotProduct]
      _ = obsRightSingVec X lam W_z M_z z ztilde Γ μ (i, j) idx := by
            rw [hLinvT_LT, one_mulVec]; simp [Ψ]
  have hμ : 0 < μ i := hΓ.pos i; have hlam : 0 < lam j := hlam_pos j
  have hΥ : posteriorEigDiagUpsilon α_d μ lam hz (fullModeEquiv hz (Sum.inl (i, j))) =
      (α_d * lam j + μ i) / lam j := by
    rw [posteriorEigDiagUpsilon_def, Equiv.symm_apply_apply, Sum.elim_inl, obsSingDiag_def,
      Real.sq_sqrt (div_nonneg hμ.le hlam.le)]; field_simp [hlam.ne']
  have hsc : Real.sqrt α_d * (Real.sqrt ((α_d * lam j + μ i) / lam j))⁻¹ *
      (Real.sqrt (μ i * lam j))⁻¹ =
      Real.sqrt α_d * (Real.sqrt (μ i))⁻¹ * (Real.sqrt (α_d * lam j + μ i))⁻¹ := by
    have hnum : 0 < α_d * lam j + μ i := by positivity
    rw [Real.sqrt_div hnum.le, Real.sqrt_mul hμ.le, inv_div, div_eq_mul_inv, mul_inv]
    field_simp [(Real.sqrt_pos.mpr hlam).ne']
  rw [posteriorCovFactorT_def, mul_X_diagonal_apply, hatModeMat_mulVec]
  simp only [Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
  change Real.sqrt α_d * (((L⁻¹)ᵀ * posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz) idx
      (fullModeEquiv hz (Sum.inl (i, j))) * (Real.sqrt
        (posteriorEigDiagUpsilon α_d μ lam hz (fullModeEquiv hz (Sum.inl (i, j)))))⁻¹) = _
  rw [hmul, hΥ, obsRightSingVec_def]; simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination (let g_i : Fin N → ℝ := fun r ↦ Γ r i; let x_j : Fin m → ℝ := fun k ↦ X k j
    vec2 (gramScalarS W_z z ztilde g_i • x_j)
      (kronVec x_j (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ gramVecY z ztilde g_i))) idx) * hsc

private lemma posteriorCovFactorT_col_inr
    {α_d : ℝ} {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef) (hMz : M_z.IsSymm)
    (hMz_unit : IsUnit M_z) (hα : 0 < α_d) (hz : N ≤ n)
    (k : Fin (n - N + 1)) (j : Fin m) (idx : ThetaIdx m n) :
    posteriorCovFactorT α_d M_u X lam W_z M_z z ztilde Γ μ z_breve hz idx
        (fullModeEquiv hz (Sum.inr (k, j))) = (breveModeMat m W_z M_z ztilde z_breve k * X *
          diagonal (fun r ↦ (Real.sqrt (lam r))⁻¹)) idx j := by
  let L := priorFactorL M_u X lam W_z M_z ztilde
  have hmul : ((L⁻¹)ᵀ * posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz) idx
      (fullModeEquiv hz (Sum.inr (k, j))) =
      ((priorFactorLInv X lam W_z M_z ztilde)ᵀ *ᵥ complementEigVec z_breve (k, j)) idx := by
    rw [priorFactorL_inv_eq hX hWz hMz_unit ztilde]
    simp [posteriorEigMatQ_def, Matrix.mul_apply, mulVec, dotProduct]
  have hΥ : posteriorEigDiagUpsilon α_d μ lam hz (fullModeEquiv hz (Sum.inr (k, j))) = α_d := by
    rw [posteriorEigDiagUpsilon_def, Equiv.symm_apply_apply, Sum.elim_inr]
  rw [posteriorCovFactorT_def, mul_X_diagonal_apply, breveModeMat_mulVec]
  simp only [Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
  change Real.sqrt α_d * (((L⁻¹)ᵀ * posteriorEigMatQ M_u X lam W_z M_z z ztilde Γ μ z_breve hz) idx
      (fullModeEquiv hz (Sum.inr (k, j))) * (Real.sqrt
        (posteriorEigDiagUpsilon α_d μ lam hz (fullModeEquiv hz (Sum.inr (k, j)))))⁻¹) = _
  rw [hmul, hΥ, priorFactorLInv_transpose_mulVec_complementEigVec hWz hMz ztilde z_breve k j]
  simp only [Pi.smul_apply, smul_eq_mul]; field_simp [(Real.sqrt_pos.mpr hα).ne']

/-- **Action of `posteriorCovFactorT` on mode blocks** (Appendix B, lines 1038–1042):
`T *ᵥ ω` decomposes into `posteriorHatVec + posteriorBreveVec` with mode blocks transformed by
`X * diagonal (α_d * lam + μ i)^{-1/2}` and `X * diagonal lam^{-1/2}`. -/
theorem posteriorCovFactorT_mulVec
    {α_d : ℝ} {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hα : 0 < α_d) (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef)
    (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z)
    (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ) (hz : N ≤ n) (ω : ThetaIdx m n → ℝ) :
    posteriorCovFactorT α_d M_u X lam W_z M_z z ztilde Γ μ z_breve hz *ᵥ ω =
      posteriorHatVec α_d W_z M_z z ztilde Γ μ
        (fun i ↦ (X * diagonal (fun j ↦ (Real.sqrt (α_d * lam j + μ i))⁻¹)) *ᵥ
          fun j ↦ ω (fullModeEquiv hz (Sum.inl (i, j)))) +
      posteriorBreveVec W_z M_z ztilde z_breve
        (fun k ↦ (X * diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹)) *ᵥ
          fun j ↦ ω (fullModeEquiv hz (Sum.inr (k, j)))) := by
  have hsum_hat : ∀ u : Fin N → Fin m → ℝ, posteriorHatVec α_d W_z M_z z ztilde Γ μ u =
      ∑ i : Fin N, hatModeMat m α_d W_z M_z z ztilde Γ μ i *ᵥ u i := fun u ↦ by
    rw [posteriorHatVec_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hatModeMat_mulVec _ _ _ _ _ _ _ i (u i)).symm
  have hsum_breve : ∀ u : Fin (n - N + 1) → Fin m → ℝ, posteriorBreveVec W_z M_z ztilde z_breve u =
      ∑ k : Fin (n - N + 1), breveModeMat m W_z M_z ztilde z_breve k *ᵥ u k := fun u ↦ by
    rw [posteriorBreveVec_def]
    exact Finset.sum_congr rfl fun k _ ↦ (breveModeMat_mulVec _ _ _ _ k (u k)).symm
  rw [hsum_hat, hsum_breve]; ext idx
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, mulVec, dotProduct, Pi.add_apply, Finset.sum_apply]
  rw [← (fullModeEquiv hz).sum_comp]; simp only [Fintype.sum_sum_type, Fintype.sum_prod_type,
    posteriorCovFactorT_col_inl hX hWz hMz_unit hΓ hα hz,
    posteriorCovFactorT_col_inr hX hWz hMz hMz_unit hα hz]

private lemma priorBlockRot_transpose_mulVec_fullModeEquiv
    (M_u X : Matrix (Fin m) (Fin m) ℝ) (hz : N ≤ n) (ν : ThetaIdx m n → ℝ)
    (s : Fin N ⊕ Fin (n - N + 1)) (j : Fin m) :
    ((priorBlockRot M_u X n)ᵀ *ᵥ ν)
        (fullModeEquiv hz ((Equiv.sumProdDistrib (Fin N) (Fin (n - N + 1)) (Fin m)) (s, j))) =
      ((CFC.sqrt M_u * X)ᵀ *ᵥ fun r ↦ ν (fullModeEquiv hz
        ((Equiv.sumProdDistrib (Fin N) (Fin (n - N + 1)) (Fin m)) (s, r)))) j := by
  let S : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt M_u * X
  let idx_n1 : Fin (n + 1) := (finSumFinEquiv.trans (finCongr (by omega))) s
  have hmode : ∀ r : Fin m,
      fullModeEquiv hz ((Equiv.sumProdDistrib (Fin N) (Fin (n - N + 1)) (Fin m)) (s, r)) =
        Fin.cases (Sum.inl r) (fun k ↦ Sum.inr (r, k)) idx_n1 := fun r ↦ by
    simp [fullModeEquiv, idx_n1]
  simp_rw [hmode]; rw [priorBlockRot_def]
  change ((Matrix.fromBlocks S 0 0 (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)))ᵀ *ᵥ ν)
      (Fin.cases (Sum.inl j) (fun k ↦ Sum.inr (j, k)) idx_n1) =
    (Sᵀ *ᵥ fun r ↦ ν (Fin.cases (Sum.inl r) (fun k ↦ Sum.inr (r, k)) idx_n1)) j
  rw [Matrix.fromBlocks_transpose, transpose_zero, ← Matrix.kroneckerMap_transpose, transpose_one,
    ← vec2_surjective ν, fromBlocks_mulVec_vec2, zero_mulVec, add_zero]
  simp only [transpose_zero, zero_mulVec, zero_add]
  refine Fin.cases (by simp [vec2_inl]) (fun k ↦ ?_) idx_n1
  simp [Fin.cases_succ, vec2_inr, mulVec, dotProduct, kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply]

/-- **Action of `T * (I_{n+1} ⊗ M_u^{1/2} X)ᵀ` on standard Gaussian mode blocks**
(Appendix B, lines 1040–1042). -/
theorem posteriorCovFactorT_mul_priorBlockRot_transpose_mulVec
    {α_d : ℝ} {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hα : 0 < α_d) (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef)
    (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z)
    (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ) (hz : N ≤ n) (ν : ThetaIdx m n → ℝ) :
    (posteriorCovFactorT α_d M_u X lam W_z M_z z ztilde Γ μ z_breve hz *
        (priorBlockRot M_u X n)ᵀ) *ᵥ ν =
      posteriorHatVec α_d W_z M_z z ztilde Γ μ
        (fun i ↦ (X * diagonal (fun j ↦ (Real.sqrt (α_d * lam j + μ i))⁻¹) *
            (CFC.sqrt M_u * X)ᵀ) *ᵥ fun j ↦ ν (fullModeEquiv hz (Sum.inl (i, j)))) +
      posteriorBreveVec W_z M_z ztilde z_breve
        (fun k ↦ (X * diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) *
            (CFC.sqrt M_u * X)ᵀ) *ᵥ fun j ↦ ν (fullModeEquiv hz (Sum.inr (k, j)))) := by
  rw [← mulVec_mulVec, posteriorCovFactorT_mulVec hα hX hWz hMz hMz_unit hΓ hz]
  congr 1
  · congr 1; ext i r
    have hinl : ∀ j : Fin m, ((priorBlockRot M_u X n)ᵀ *ᵥ ν) (fullModeEquiv hz (Sum.inl (i, j))) =
        ((CFC.sqrt M_u * X)ᵀ *ᵥ fun s ↦ ν (fullModeEquiv hz (Sum.inl (i, s)))) j :=
      fun j ↦ priorBlockRot_transpose_mulVec_fullModeEquiv M_u X hz ν (Sum.inl i) j
    simp_rw [hinl, mulVec_mulVec]
  · congr 1; ext k r
    have hinr : ∀ j : Fin m, ((priorBlockRot M_u X n)ᵀ *ᵥ ν) (fullModeEquiv hz (Sum.inr (k, j))) =
        ((CFC.sqrt M_u * X)ᵀ *ᵥ fun s ↦ ν (fullModeEquiv hz (Sum.inr (k, s)))) j :=
      fun j ↦ priorBlockRot_transpose_mulVec_fullModeEquiv M_u X hz ν (Sum.inr k) j
    simp_rw [hinr, mulVec_mulVec]

private lemma sum_mode_covariances_eq_posteriorCov
    {α_d : ℝ} {W_u M_u : Matrix (Fin m) (Fin m) ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ} {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ}
    {z_breve : Fin (n - N + 1) → Fin n → ℝ} (hα : 0 < α_d) (hWu : W_u.PosDef)
    (hMu : M_u.PosDef) (hWz : W_z.PosDef) (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z)
    (hz : LinearIndependent ℝ z) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde)
    (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ)
    (hb : IsComplementBasis W_z z ztilde z_breve) :
    (∑ s : Fin N ⊕ Fin (n - N + 1), Sum.elim
        (fun i ↦ hatModeMat m α_d W_z M_z z ztilde Γ μ i * (α_d • W_u + μ i • M_u)⁻¹ *
          (hatModeMat m α_d W_z M_z z ztilde Γ μ i)ᵀ)
        (fun k ↦ breveModeMat m W_z M_z ztilde z_breve k * W_u⁻¹ *
          (breveModeMat m W_z M_z ztilde z_breve k)ᵀ) s) =
      posteriorCov α_d W_u M_u W_z M_z z ztilde := by
  obtain ⟨X, lam, hX⟩ := exists_isWeightedEigenbasis hWu hMu
  obtain ⟨-, -, hlam_pos⟩ := isWeightedEigenbasis_iff.mp hX
  have hN_le : N ≤ n := card_le_of_linearIndependent hz
  rw [posteriorCov_eq_mul_transpose_factorT hα hX hWz hMz hMz_unit hN hz0 hΓ hb hN_le]
  let H_hat := fun i ↦ hatModeMat m α_d W_z M_z z ztilde Γ μ i * X *
    diagonal (fun j ↦ (Real.sqrt (α_d * lam j + μ i))⁻¹)
  let H_br := fun k ↦ breveModeMat m W_z M_z ztilde z_breve k * X *
    diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹)
  have hhat_cov : ∀ i : Fin N, hatModeMat m α_d W_z M_z z ztilde Γ μ i * (α_d • W_u + μ i • M_u)⁻¹ *
      (hatModeMat m α_d W_z M_z z ztilde Γ μ i)ᵀ = H_hat i * (H_hat i)ᵀ := fun i ↦ by
    have hshift : (α_d • W_u + μ i • M_u)⁻¹ = X * diagonal (fun j ↦ α_d * lam j + μ i)⁻¹ * Xᵀ := by
      simpa only [Pi.inv_def] using hX.shifted_inv_eq hα (hΓ.pos i).le
    rw [mul_X_diagonal_mul_transpose _ X (fun j ↦ by linarith [mul_pos hα (hlam_pos j), hΓ.pos i]),
      hshift]
  have hbreve_cov : ∀ k : Fin (n - N + 1), breveModeMat m W_z M_z ztilde z_breve k * W_u⁻¹ *
      (breveModeMat m W_z M_z ztilde z_breve k)ᵀ = H_br k * (H_br k)ᵀ := fun k ↦ by
    rw [mul_X_diagonal_mul_transpose _ X (fun j ↦ (hlam_pos j).le), ← hX.inv_eq]
  ext a b
  have hL : (∑ s : Fin N ⊕ Fin (n - N + 1), Sum.elim
      (fun i ↦ hatModeMat m α_d W_z M_z z ztilde Γ μ i * (α_d • W_u + μ i • M_u)⁻¹ *
        (hatModeMat m α_d W_z M_z z ztilde Γ μ i)ᵀ)
      (fun k ↦ breveModeMat m W_z M_z ztilde z_breve k * W_u⁻¹ *
        (breveModeMat m W_z M_z ztilde z_breve k)ᵀ) s) a b =
      ∑ i : Fin N, (H_hat i * (H_hat i)ᵀ) a b +
      ∑ k : Fin (n - N + 1), (H_br k * (H_br k)ᵀ) a b := by
    simp only [Matrix.sum_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hhat_cov,
      hbreve_cov]
  have hR : (posteriorCovFactorT α_d M_u X lam W_z M_z z ztilde Γ μ z_breve hN_le *
      (posteriorCovFactorT α_d M_u X lam W_z M_z z ztilde Γ μ z_breve hN_le)ᵀ) a b =
      ∑ x : ThetaIdx m n,
        posteriorCovFactorT α_d M_u X lam W_z M_z z ztilde Γ μ z_breve hN_le a x *
          posteriorCovFactorT α_d M_u X lam W_z M_z z ztilde Γ μ z_breve hN_le b x := by
    simp only [Matrix.mul_apply, transpose_apply]
  rw [hL, hR, ← (fullModeEquiv hN_le).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [H_hat, H_br, Matrix.mul_apply, transpose_apply,
    posteriorCovFactorT_col_inl hX hWz hMz_unit hΓ hα hN_le,
    posteriorCovFactorT_col_inr hX hWz hMz hMz_unit hα hN_le]

private lemma toEuclideanLin_eq_toLp {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    A.toEuclideanLin x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma hasLaw_affine_multivariateGaussian {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Z : Ω → EuclideanSpace ℝ ι} {m₀ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hZ : HasLaw Z (multivariateGaussian m₀ S) P) (hS : S.PosSemidef) (L : Matrix κ ι ℝ)
    (c : EuclideanSpace ℝ κ) : HasLaw (fun ω ↦ L.toEuclideanLin (Z ω) + c)
      (multivariateGaussian (L.toEuclideanLin m₀ + c) (L * S * Lᵀ)) P := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ L.toEuclideanLin x + c) :=
    L.toEuclideanLin.toContinuousLinearMap.measurable.add_const c
  refine ⟨hmeas.aemeasurable.comp_aemeasurable hZ.aemeasurable, ?_⟩
  change Measure.map ((fun x : EuclideanSpace ℝ ι ↦ L.toEuclideanLin x + c) ∘ Z) P = _
  rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hZ.aemeasurable, hZ.map_eq,
    TauCeti.Probability.map_affine_multivariateGaussian m₀ hS L c]

/-- **Theorem 4.2**: Exact Bayesian posterior Gaussian law `N(θ̄, Σ)`
of `θ̄ + θ̂ + θ̆` formed from mutually independent draws `u_hat i ~ N(0, (α_d W_u + μ_i M_u)⁻¹)` and
`u_breve k ~ N(0, W_u⁻¹)`. -/
theorem hasLaw_posteriorSample
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α_d : ℝ} {W_u M_u : Matrix (Fin m) (Fin m) ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hα : 0 < α_d) (hWu : W_u.PosDef) (hMu : M_u.PosDef) (hWz : W_z.PosDef)
    (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z) (hz : LinearIndependent ℝ z)
    (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde)
    (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ)
    (hb : IsComplementBasis W_z z ztilde z_breve) {u_hat : Fin N → Ω → EuclideanSpace ℝ (Fin m)}
    {u_breve : Fin (n - N + 1) → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun (Sum.elim u_hat u_breve) P)
    (h_hat : ∀ i, HasLaw (u_hat i) (multivariateGaussian 0 (α_d • W_u + μ i • M_u)⁻¹) P)
    (h_breve : ∀ k, HasLaw (u_breve k) (multivariateGaussian 0 W_u⁻¹) P) (d : Fin N × Fin m → ℝ) :
    HasLaw (fun ω ↦ WithLp.toLp 2
        (posteriorMeanFormula α_d W_u M_u W_z M_z z ztilde Γ μ d +
          posteriorHatVec α_d W_z M_z z ztilde Γ μ (fun i ↦ (u_hat i ω).ofLp) +
          posteriorBreveVec W_z M_z ztilde z_breve (fun k ↦ (u_breve k ω).ofLp)))
      (multivariateGaussian (WithLp.toLp 2 (posteriorMeanVec α_d W_u M_u W_z M_z z ztilde d))
        (posteriorCov α_d W_u M_u W_z M_z z ztilde)) P := by
  let L_mode : Fin N ⊕ Fin (n - N + 1) → Matrix (ThetaIdx m n) (Fin m) ℝ :=
    Sum.elim (hatModeMat m α_d W_z M_z z ztilde Γ μ) (breveModeMat m W_z M_z ztilde z_breve)
  let S_in : Fin N ⊕ Fin (n - N + 1) → Matrix (Fin m) (Fin m) ℝ :=
    Sum.elim (fun i ↦ (α_d • W_u + μ i • M_u)⁻¹) (fun _ ↦ W_u⁻¹)
  let Y : Fin N ⊕ Fin (n - N + 1) → Ω → EuclideanSpace ℝ (ThetaIdx m n) :=
    fun s ω ↦ (L_mode s).toEuclideanLin (Sum.elim u_hat u_breve s ω)
  have hS_in_psd : ∀ s, (S_in s).PosSemidef := by
    rintro (i | k)
    · exact ((hWu.smul hα).add_posSemidef (hMu.posSemidef.smul (hΓ.pos i).le)).inv.posSemidef
    · exact hWu.inv.posSemidef
  have hY_indep : iIndepFun Y P := hindep.comp (fun s ↦ (L_mode s).toEuclideanLin)
    (fun s ↦ (L_mode s).toEuclideanLin.toContinuousLinearMap.measurable)
  have hY_law : ∀ s, HasLaw (Y s) (multivariateGaussian 0 (L_mode s * S_in s * (L_mode s)ᵀ)) P :=
    fun s ↦ by
      have h_in : HasLaw (Sum.elim u_hat u_breve s) (multivariateGaussian 0 (S_in s)) P := by
        cases s with | inl i => exact h_hat i | inr k => exact h_breve k
      simpa only [map_zero, add_zero] using
        hasLaw_affine_multivariateGaussian h_in (hS_in_psd s) (L_mode s) 0
  have hS_out_psd : ∀ s, (L_mode s * S_in s * (L_mode s)ᵀ).PosSemidef := fun s ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hS_in_psd s).mul_mul_conjTranspose_same (L_mode s)
  have hsum_law := hY_indep.hasLaw_sum_multivariateGaussian_zero hY_law hS_out_psd
  have hcov_eq : (∑ s, L_mode s * S_in s * (L_mode s)ᵀ) =
      posteriorCov α_d W_u M_u W_z M_z z ztilde := by
    rw [← sum_mode_covariances_eq_posteriorCov hα hWu hMu hWz hMz hMz_unit hz hN hz0 hΓ hb]
    exact Finset.sum_congr rfl fun s _ ↦ by cases s <;> rfl
  rw [hcov_eq] at hsum_law
  have hshift := hasLaw_affine_multivariateGaussian hsum_law
    (posDef_posteriorCov hα hWu hMu.posSemidef hWz hMz hMz_unit z ztilde).posSemidef
    (1 : Matrix (ThetaIdx m n) (ThetaIdx m n) ℝ)
    (WithLp.toLp 2 (posteriorMeanFormula α_d W_u M_u W_z M_z z ztilde Γ μ d))
  simp only [map_zero, zero_add, Matrix.one_mul, transpose_one, Matrix.mul_one] at hshift
  rw [posteriorMeanVec_eq_posteriorMeanFormula hα hWu hMu hWz hMz hMz_unit hΓ d]
  refine hshift.congr (Filter.Eventually.of_forall fun ω ↦ ?_); ext idx
  simp only [toEuclideanLin_eq_toLp, one_mulVec, WithLp.ofLp_add, WithLp.ofLp_sum, Finset.sum_apply,
    Pi.add_apply, Fintype.sum_sum_type, Y, L_mode, Sum.elim_inl, Sum.elim_inr, hatModeMat_mulVec,
    breveModeMat_mulVec, posteriorHatVec_def, posteriorBreveVec_def, Finset.smul_sum]; ring

/-- **Algorithm 1 Projected Posterior Optimal Solution Law**: pushforward of Theorem 4.2 through
`projectedPosteriorSample ztilde P_proj H B` yields
`N(z̃ - P_proj H⁻¹ B θ̄, (P_proj H⁻¹ B) Σ (P_proj H⁻¹ B)ᵀ)`. -/
theorem hasLaw_projectedPosteriorSample
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α_d : ℝ} {W_u M_u : Matrix (Fin m) (Fin m) ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hα : 0 < α_d) (hWu : W_u.PosDef) (hMu : M_u.PosDef) (hWz : W_z.PosDef)
    (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z) (hz : LinearIndependent ℝ z)
    (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde)
    (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ)
    (hb : IsComplementBasis W_z z ztilde z_breve) {u_hat : Fin N → Ω → EuclideanSpace ℝ (Fin m)}
    {u_breve : Fin (n - N + 1) → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun (Sum.elim u_hat u_breve) P)
    (h_hat : ∀ i, HasLaw (u_hat i) (multivariateGaussian 0 (α_d • W_u + μ i • M_u)⁻¹) P)
    (h_breve : ∀ k, HasLaw (u_breve k) (multivariateGaussian 0 W_u⁻¹) P)
    (P_proj H : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (ThetaIdx m n) ℝ)
    (d : Fin N × Fin m → ℝ) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (projectedPosteriorSample ztilde P_proj H B
        (posteriorMeanFormula α_d W_u M_u W_z M_z z ztilde Γ μ d)
        (posteriorHatVec α_d W_z M_z z ztilde Γ μ (fun i ↦ (u_hat i ω).ofLp))
        (posteriorBreveVec W_z M_z ztilde z_breve (fun k ↦ (u_breve k ω).ofLp))))
      (multivariateGaussian (WithLp.toLp 2
          (ztilde - (P_proj * H⁻¹ * B) *ᵥ posteriorMeanVec α_d W_u M_u W_z M_z z ztilde d))
        ((P_proj * H⁻¹ * B) * posteriorCov α_d W_u M_u W_z M_z z ztilde *
          (P_proj * H⁻¹ * B)ᵀ)) P := by
  have hθ := hasLaw_posteriorSample hα hWu hMu hWz hMz hMz_unit hz hN hz0 hΓ hb
    hindep h_hat h_breve d
  have hpush := hasLaw_affine_multivariateGaussian hθ
    (posDef_posteriorCov hα hWu hMu.posSemidef hWz hMz hMz_unit z ztilde).posSemidef
    (-(P_proj * H⁻¹ * B)) (WithLp.toLp 2 ztilde)
  have hmean : (-(P_proj * H⁻¹ * B)).toEuclideanLin
      (WithLp.toLp 2 (posteriorMeanVec α_d W_u M_u W_z M_z z ztilde d)) + WithLp.toLp 2 ztilde =
      WithLp.toLp 2 (ztilde -
        (P_proj * H⁻¹ * B) *ᵥ posteriorMeanVec α_d W_u M_u W_z M_z z ztilde d) := by
    ext k; simp only [toEuclideanLin_eq_toLp, neg_mulVec, WithLp.ofLp_add, Pi.add_apply,
      Pi.neg_apply, Pi.sub_apply]; ring
  have hcov : (-(P_proj * H⁻¹ * B)) * posteriorCov α_d W_u M_u W_z M_z z ztilde *
      (-(P_proj * H⁻¹ * B))ᵀ =
      (P_proj * H⁻¹ * B) * posteriorCov α_d W_u M_u W_z M_z z ztilde * (P_proj * H⁻¹ * B)ᵀ := by
    simp [Matrix.transpose_neg]
  rw [hmean, hcov] at hpush
  refine hpush.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  ext k; simp only [projectedPosteriorSample_def, toEuclideanLin_eq_toLp, neg_mulVec,
    WithLp.ofLp_add, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring

end PosteriorSamplingLaw

end Papers.arxiv_2402_10957
