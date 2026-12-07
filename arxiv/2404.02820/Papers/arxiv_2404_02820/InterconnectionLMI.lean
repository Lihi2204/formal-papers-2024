module

/- Source paper attribution (adapted work):
   Adapted from: Danilo Saccani, Leonardo Massai, Luca Furieri, and Giancarlo Ferrari-Trecate,
   "Optimal distributed control with stability guarantees by training a network of neural
   closed-loop maps", arXiv:2404.02820v2, https://arxiv.org/abs/2404.02820v2.
   Copyright (c) 2024 Danilo Saccani, Leonardo Massai, Luca Furieri, and Giancarlo
   Ferrari-Trecate, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.LinearAlgebra.Matrix.DiagDominant
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Finset.Fold
import Mathlib.Logic.Equiv.Fintype

/-!
# Networked Sub-Operator Interconnection LMI and Free Gain Parametrization

This module formalizes the interconnection matrix algebra, dissipative supply-rate Linear Matrix
Inequality (LMI), input-routing and column-orthogonality structural assumptions, repaired local
$\mathcal{L}_2$-gain map $\eta$, two-step Schur-complement and Gershgorin diagonal-dominance proof,
and counterexample witnesses for networked nonlinear sub-operators in `arXiv:2404.02820v2`.

## Main declarations

- **Interconnection & supply LMI**: `Papers.arxiv_2404_02820.InterconnectionMatrices`,
  `Papers.arxiv_2404_02820.InterconnectionMatrices.barM`,
  `Papers.arxiv_2404_02820.localSupplyMatrix`, `Papers.arxiv_2404_02820.weightedInputDiag`,
  `Papers.arxiv_2404_02820.weightedOutputDiag`, `Papers.arxiv_2404_02820.weightedSupplyMatrix`,
  `Papers.arxiv_2404_02820.perfSupplyMatrix`, `Papers.arxiv_2404_02820.interconnectionLMIMatrix`,
  `Papers.arxiv_2404_02820.SatisfiesInterconnectionLMI`,
  `Papers.arxiv_2404_02820.interconnectionLMIMatrix_eq_fromBlocks`,
  `Papers.arxiv_2404_02820.neg_interconnectionLMIMatrix_eq_fromBlocks`,
  `Papers.arxiv_2404_02820.satisfiesInterconnectionLMI_iff_supply_le`.
- **Assumptions on $M_{vw}$ and $M_{uz}$**: `Papers.arxiv_2404_02820.blockFinEquiv`,
  `Papers.arxiv_2404_02820.SatisfiesInputRouting`,
  `Papers.arxiv_2404_02820.satisfiesInputRouting_iff_exists_embedding`,
  `Papers.arxiv_2404_02820.SatisfiesInputRouting.entry_eq_zero_or_one`,
  `Papers.arxiv_2404_02820.SatisfiesInputRouting.entry_nonneg`,
  `Papers.arxiv_2404_02820.SatisfiesInputRouting.transpose_mul_self`,
  `Papers.arxiv_2404_02820.SatisfiesInputRouting.mulVec_one_eq_one_or_zero`,
  `Papers.arxiv_2404_02820.SatisfiesOutputOrtho`,
  `Papers.arxiv_2404_02820.SatisfiesOutputOrtho.diag_eq_sum_sq`,
  `Papers.arxiv_2404_02820.SatisfiesOutputOrtho.diag_nonneg`,
  `Papers.arxiv_2404_02820.satisfiesOutputOrtho_one`.
- **Index sets, weights $\alpha^{[i]}$, and gain map $\eta(b^{[i]})$**:
  `Papers.arxiv_2404_02820.subOpInputIndices`, `Papers.arxiv_2404_02820.subOpOutputIndices`,
  `Papers.arxiv_2404_02820.activeInputIndices`, `Papers.arxiv_2404_02820.inactiveInputIndices`,
  `Papers.arxiv_2404_02820.outConnectedNodes`,
  `Papers.arxiv_2404_02820.activeInputIndices_union_inactiveInputIndices`,
  `Papers.arxiv_2404_02820.disjoint_activeInputIndices_inactiveInputIndices`,
  `Papers.arxiv_2404_02820.maxOutputDiag`, `Papers.arxiv_2404_02820.maxColSumZ`,
  `Papers.arxiv_2404_02820.maxRowSumActive`, `Papers.arxiv_2404_02820.maxRowSumInactive`,
  `Papers.arxiv_2404_02820.alphaWeight`, `Papers.arxiv_2404_02820.etaGain`,
  `Papers.arxiv_2404_02820.etaGain_of_maxRowSumInactive_pos`, `Papers.arxiv_2404_02820.etaGain_pos`,
  `Papers.arxiv_2404_02820.etaGain_eq_massai`.
- **Main LMI proof & counterexamples**:
  `Papers.arxiv_2404_02820.satisfiesInterconnectionLMI_of_strict_bounds`,
  `Papers.arxiv_2404_02820.satisfiesInterconnectionLMI_etaGain`,
  `Papers.arxiv_2404_02820.errata_lmi_fails_u_index_partition`,
  `Papers.arxiv_2404_02820.errata_lmi_fails_unmaximized_h`.

## Source correspondence

- `Main_v1.tex` (`arXiv:2404.02820v2`):
  - Section III.A, `\eqref{eq:supplyREN}`, `\eqref{eq:interconnUE}`, `\eqref{eq:performanceSupply}`,
    Proposition 1 (`\label{propstab}`, `\eqref{eq:conditionL22}`, lines 337–465):
    `Papers.arxiv_2404_02820.InterconnectionMatrices`,
    `Papers.arxiv_2404_02820.localSupplyMatrix`, `Papers.arxiv_2404_02820.weightedSupplyMatrix`,
    `Papers.arxiv_2404_02820.perfSupplyMatrix`, `Papers.arxiv_2404_02820.interconnectionLMIMatrix`,
    `Papers.arxiv_2404_02820.SatisfiesInterconnectionLMI`,
    `Papers.arxiv_2404_02820.satisfiesInterconnectionLMI_iff_supply_le`.
  - Section III.B, Assumption 2 (`\label{ass2}`, `\eqref{eq:h}`, lines 653–672),
    Remark 4 ($M_{uz} = I_r$, lines 674–677), eqs. (22)–(26) (lines 682–695), Theorem 1
    (`\label{thm:param}`, `\eqref{eq:paramthm}` eq. (27), `\eqref{eq:pesithm}` eq. (28)), Remark 5
    (eq. (29), lines 720–726): `Papers.arxiv_2404_02820.SatisfiesInputRouting`,
    `Papers.arxiv_2404_02820.etaGain_eq_massai`,
    `Papers.arxiv_2404_02820.satisfiesInputRouting_iff_exists_embedding`,
    `Papers.arxiv_2404_02820.SatisfiesOutputOrtho`,
    `Papers.arxiv_2404_02820.satisfiesOutputOrtho_one`,
    `Papers.arxiv_2404_02820.outConnectedNodes`, `Papers.arxiv_2404_02820.alphaWeight`,
    `Papers.arxiv_2404_02820.etaGain`, `Papers.arxiv_2404_02820.etaGain_pos`,
    `Papers.arxiv_2404_02820.satisfiesInterconnectionLMI_etaGain`.
  - Appendix A (`\label{appendix}`, `\eqref{eq:schur1}`–`\eqref{eq:paramproof4}`, lines 858–949):
    `Papers.arxiv_2404_02820.neg_interconnectionLMIMatrix_eq_fromBlocks`,
    `Papers.arxiv_2404_02820.satisfiesInterconnectionLMI_of_strict_bounds`,
    `Papers.arxiv_2404_02820.satisfiesInterconnectionLMI_etaGain`.
-/

@[expose] public section

namespace Papers.arxiv_2404_02820

open scoped Matrix

/-! ### Interconnection matrices, supply rates, and LMI formulation -/

section InterconnectionAndSupply

/-- Coupling matrices `(mVz, mVw, mUz)` interconnecting `N` local sub-operators with stacked
input indices `Σ i : Fin N, Fin (qDim i)`, local output indices `Σ i : Fin N, Fin (rDim i)`,
exogenous disturbance indices `Σ i : Fin N, Fin (nDim i)`, and control output indices
`Σ i : Fin N, Fin (mDim i)`. -/
@[ext]
structure InterconnectionMatrices {N : ℕ} (nDim mDim qDim rDim : Fin N → ℕ) where
  /-- Feedback interconnection matrix $M_{vz}$ mapping stacked local outputs $z$ to inputs $v$. -/
  mVz : Matrix (Σ i : Fin N, Fin (qDim i)) (Σ i : Fin N, Fin (rDim i)) ℝ
  /-- Exogenous input routing matrix $M_{vw}$ mapping stacked inputs $\widehat{w}$ to $v$. -/
  mVw : Matrix (Σ i : Fin N, Fin (qDim i)) (Σ i : Fin N, Fin (nDim i)) ℝ
  /-- Output aggregation matrix $M_{uz}$ mapping stacked local outputs $z$ to control $u$. -/
  mUz : Matrix (Σ i : Fin N, Fin (mDim i)) (Σ i : Fin N, Fin (rDim i)) ℝ

variable {N : ℕ} {nDim mDim qDim rDim : Fin N → ℕ}

/-- Full block interconnection matrix
$\bar{M} = \begin{bmatrix} M_{vz} & M_{vw} \\ M_{uz} & 0 \end{bmatrix}$ mapping stacked
$(z, \widehat{w})$ to stacked $(v, u)$. -/
def InterconnectionMatrices.barM (M : InterconnectionMatrices nDim mDim qDim rDim) :
    Matrix ((Σ i : Fin N, Fin (qDim i)) ⊕ (Σ i : Fin N, Fin (mDim i)))
      ((Σ i : Fin N, Fin (rDim i)) ⊕ (Σ i : Fin N, Fin (nDim i))) ℝ :=
  Matrix.fromBlocks M.mVz M.mVw M.mUz 0

/-- Definitional expansion of `InterconnectionMatrices.barM`. -/
theorem InterconnectionMatrices.barM_def (M : InterconnectionMatrices nDim mDim qDim rDim) :
    M.barM = Matrix.fromBlocks M.mVz M.mVw M.mUz 0 := rfl

@[simp, grind =]
theorem InterconnectionMatrices.barM_mulVec_elim (M : InterconnectionMatrices nDim mDim qDim rDim)
    (z : (Σ i : Fin N, Fin (rDim i)) → ℝ) (w_hat : (Σ i : Fin N, Fin (nDim i)) → ℝ) :
    M.barM *ᵥ Sum.elim z w_hat =
      Sum.elim (M.mVz *ᵥ z + M.mVw *ᵥ w_hat) (M.mUz *ᵥ z) := by
  rw [InterconnectionMatrices.barM_def, Matrix.fromBlocks_mulVec]; simp

/-- Local $\mathcal{L}_2$-gain quadratic supply matrix
$X^{[i]} = \begin{bmatrix} \gamma_i^2 I_{q_i} & 0 \\ 0 & -I_{r_i} \end{bmatrix}$ for a sub-operator
with input dimension `q_i`, output dimension `r_i`, and gain bound `γ_i`. -/
def localSupplyMatrix (q_i r_i : ℕ) (γ_i : ℝ) :
    Matrix (Fin q_i ⊕ Fin r_i) (Fin q_i ⊕ Fin r_i) ℝ :=
  Matrix.fromBlocks (γ_i ^ 2 • 1) 0 0 (-1)

/-- Definitional expansion of `localSupplyMatrix`. -/
theorem localSupplyMatrix_def (q_i r_i : ℕ) (γ_i : ℝ) :
    localSupplyMatrix q_i r_i γ_i = Matrix.fromBlocks (γ_i ^ 2 • 1) 0 0 (-1) := rfl

@[simp, grind =]
theorem dotProduct_localSupplyMatrix_mulVec (q_i r_i : ℕ) (γ_i : ℝ)
    (v_i : Fin q_i → ℝ) (z_i : Fin r_i → ℝ) :
    Sum.elim v_i z_i ⬝ᵥ localSupplyMatrix q_i r_i γ_i *ᵥ Sum.elim v_i z_i =
      γ_i ^ 2 * (v_i ⬝ᵥ v_i) - z_i ⬝ᵥ z_i := by
  rw [localSupplyMatrix_def, Matrix.fromBlocks_mulVec]
  simp [Matrix.smul_mulVec, Matrix.neg_mulVec, dotProduct_smul, sub_eq_add_neg]

/-- Stacked input supply weight diagonal matrix
$\Pi_{N,v} = \mathrm{diag}(\alpha^{[i]} (\gamma^{[i]})^2 I_{q_i})$. -/
def weightedInputDiag (qDim : Fin N → ℕ) (α γ : Fin N → ℝ) :
    Matrix (Σ i : Fin N, Fin (qDim i)) (Σ i : Fin N, Fin (qDim i)) ℝ :=
  Matrix.diagonal fun p ↦ α p.1 * (γ p.1) ^ 2

/-- Definitional expansion of `weightedInputDiag`. -/
theorem weightedInputDiag_def (qDim : Fin N → ℕ) (α γ : Fin N → ℝ) :
    weightedInputDiag qDim α γ = Matrix.diagonal fun p ↦ α p.1 * (γ p.1) ^ 2 := rfl

@[simp, grind =]
theorem weightedInputDiag_transpose (qDim : Fin N → ℕ) (α γ : Fin N → ℝ) :
    (weightedInputDiag qDim α γ)ᵀ = weightedInputDiag qDim α γ := by
  simp [weightedInputDiag_def]

/-- Stacked output supply weight diagonal matrix $\Pi_{N,z} = \mathrm{diag}(\alpha^{[i]} I_{r_i})$.
-/
def weightedOutputDiag (rDim : Fin N → ℕ) (α : Fin N → ℝ) :
    Matrix (Σ i : Fin N, Fin (rDim i)) (Σ i : Fin N, Fin (rDim i)) ℝ :=
  Matrix.diagonal fun p ↦ α p.1

/-- Definitional expansion of `weightedOutputDiag`. -/
theorem weightedOutputDiag_def (rDim : Fin N → ℕ) (α : Fin N → ℝ) :
    weightedOutputDiag rDim α = Matrix.diagonal fun p ↦ α p.1 := rfl

@[simp, grind =]
theorem weightedOutputDiag_transpose (rDim : Fin N → ℕ) (α : Fin N → ℝ) :
    (weightedOutputDiag rDim α)ᵀ = weightedOutputDiag rDim α := by
  simp [weightedOutputDiag_def]

/-- Aggregated weighted sub-operator supply matrix
$\mathbf{X}(\alpha^{[i]} X^{[i]}) = \begin{bmatrix} \Pi_{N,v} & 0 \\ 0 & -\Pi_{N,z} \end{bmatrix}$.
-/
def weightedSupplyMatrix (qDim rDim : Fin N → ℕ) (α γ : Fin N → ℝ) :
    Matrix ((Σ i : Fin N, Fin (qDim i)) ⊕ (Σ i : Fin N, Fin (rDim i)))
      ((Σ i : Fin N, Fin (qDim i)) ⊕ (Σ i : Fin N, Fin (rDim i))) ℝ :=
  Matrix.fromBlocks (weightedInputDiag qDim α γ) 0 0 (-weightedOutputDiag rDim α)

/-- Definitional expansion of `weightedSupplyMatrix`. -/
theorem weightedSupplyMatrix_def (qDim rDim : Fin N → ℕ) (α γ : Fin N → ℝ) :
    weightedSupplyMatrix qDim rDim α γ =
      Matrix.fromBlocks (weightedInputDiag qDim α γ) 0 0 (-weightedOutputDiag rDim α) := rfl

/-- Network-level performance supply matrix
$S = \begin{bmatrix} \gamma_R^2 I_n & 0 \\ 0 & -I_m \end{bmatrix}$ for global $\mathcal{L}_2$-gain
bound `γ_R` from $\widehat{w}$ to $u$. -/
def perfSupplyMatrix (nDim mDim : Fin N → ℕ) (γ_R : ℝ) :
    Matrix ((Σ i : Fin N, Fin (nDim i)) ⊕ (Σ i : Fin N, Fin (mDim i)))
      ((Σ i : Fin N, Fin (nDim i)) ⊕ (Σ i : Fin N, Fin (mDim i))) ℝ :=
  Matrix.fromBlocks (γ_R ^ 2 • 1) 0 0 (-1)

/-- Definitional expansion of `perfSupplyMatrix`. -/
theorem perfSupplyMatrix_def (nDim mDim : Fin N → ℕ) (γ_R : ℝ) :
    perfSupplyMatrix nDim mDim γ_R = Matrix.fromBlocks (γ_R ^ 2 • 1) 0 0 (-1) := rfl

/-- Congruence LMI matrix
$\begin{bmatrix} M_{vz} & M_{vw} \\ I & 0 \\ 0 & I \\ M_{uz} & 0 \end{bmatrix}^\top
\begin{bmatrix} \mathbf{X}(\alpha^{[i]} X^{[i]}) & 0 \\ 0 & -S \end{bmatrix}
\begin{bmatrix} M_{vz} & M_{vw} \\ I & 0 \\ 0 & I \\ M_{uz} & 0 \end{bmatrix}$
encoding dissipative supply dominance of the interconnected sub-operators. -/
def interconnectionLMIMatrix (M : InterconnectionMatrices nDim mDim qDim rDim)
    (α γ : Fin N → ℝ) (γ_R : ℝ) :
    Matrix ((Σ i : Fin N, Fin (rDim i)) ⊕ (Σ i : Fin N, Fin (nDim i)))
      ((Σ i : Fin N, Fin (rDim i)) ⊕ (Σ i : Fin N, Fin (nDim i))) ℝ :=
  let L := Matrix.fromRows (Matrix.fromBlocks M.mVz M.mVw 1 0)
    (Matrix.fromBlocks 0 1 M.mUz 0)
  Lᵀ * Matrix.fromBlocks (weightedSupplyMatrix qDim rDim α γ) 0 0
    (-perfSupplyMatrix nDim mDim γ_R) * L

/-- Definitional expansion of `interconnectionLMIMatrix`. -/
theorem interconnectionLMIMatrix_def (M : InterconnectionMatrices nDim mDim qDim rDim)
    (α γ : Fin N → ℝ) (γ_R : ℝ) :
    interconnectionLMIMatrix M α γ γ_R =
      (Matrix.fromRows (Matrix.fromBlocks M.mVz M.mVw 1 0)
        (Matrix.fromBlocks 0 1 M.mUz 0))ᵀ *
      Matrix.fromBlocks (weightedSupplyMatrix qDim rDim α γ) 0 0
        (-perfSupplyMatrix nDim mDim γ_R) *
      Matrix.fromRows (Matrix.fromBlocks M.mVz M.mVw 1 0)
        (Matrix.fromBlocks 0 1 M.mUz 0) := rfl

/-- Dissipative interconnection LMI condition requiring `-interconnectionLMIMatrix M α γ γ_R` to be
positive semidefinite (`interconnectionLMIMatrix M α γ γ_R ≼ 0`). -/
def SatisfiesInterconnectionLMI (M : InterconnectionMatrices nDim mDim qDim rDim)
    (α γ : Fin N → ℝ) (γ_R : ℝ) : Prop :=
  (-interconnectionLMIMatrix M α γ γ_R).PosSemidef

/-- Definitional expansion of `SatisfiesInterconnectionLMI`. -/
theorem satisfiesInterconnectionLMI_def (M : InterconnectionMatrices nDim mDim qDim rDim)
    (α γ : Fin N → ℝ) (γ_R : ℝ) :
    SatisfiesInterconnectionLMI M α γ γ_R ↔
      (-interconnectionLMIMatrix M α γ γ_R).PosSemidef := Iff.rfl

/-- Explicit $2 \times 2$ block expansion of `interconnectionLMIMatrix M α γ γ_R`. -/
theorem interconnectionLMIMatrix_eq_fromBlocks (M : InterconnectionMatrices nDim mDim qDim rDim)
    (α γ : Fin N → ℝ) (γ_R : ℝ) :
    interconnectionLMIMatrix M α γ γ_R =
      Matrix.fromBlocks
        (M.mVzᵀ * weightedInputDiag qDim α γ * M.mVz -
          weightedOutputDiag rDim α + M.mUzᵀ * M.mUz)
        (M.mVzᵀ * weightedInputDiag qDim α γ * M.mVw)
        (M.mVwᵀ * weightedInputDiag qDim α γ * M.mVz)
        (M.mVwᵀ * weightedInputDiag qDim α γ * M.mVw - γ_R ^ 2 • 1) := by
  rw [interconnectionLMIMatrix_def, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]
  simp only [weightedSupplyMatrix_def, perfSupplyMatrix_def, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.transpose_one,
    Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    add_zero, zero_add, neg_neg, neg_zero]
  congr 1

/-- Explicit $2 \times 2$ block expansion of `-interconnectionLMIMatrix M α γ γ_R`. -/
theorem neg_interconnectionLMIMatrix_eq_fromBlocks (M : InterconnectionMatrices nDim mDim qDim rDim)
    (α γ : Fin N → ℝ) (γ_R : ℝ) :
    -interconnectionLMIMatrix M α γ γ_R =
      Matrix.fromBlocks
        (-(M.mVzᵀ * weightedInputDiag qDim α γ * M.mVz) +
          weightedOutputDiag rDim α - M.mUzᵀ * M.mUz)
        (-(M.mVzᵀ * weightedInputDiag qDim α γ * M.mVw))
        (-(M.mVwᵀ * weightedInputDiag qDim α γ * M.mVz))
        (-(M.mVwᵀ * weightedInputDiag qDim α γ * M.mVw) + γ_R ^ 2 • 1) := by
  rw [interconnectionLMIMatrix_eq_fromBlocks, Matrix.fromBlocks_neg]
  congr 1 <;> abel

private lemma isHermitian_neg_interconnectionLMIMatrix
    (M : InterconnectionMatrices nDim mDim qDim rDim) (α γ : Fin N → ℝ) (γ_R : ℝ) :
    (-interconnectionLMIMatrix M α γ γ_R).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    neg_interconnectionLMIMatrix_eq_fromBlocks, Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one,
    weightedInputDiag_transpose, weightedOutputDiag_transpose, ← Matrix.mul_assoc]

private lemma dotProduct_weightedSupplyMatrix_mulVec (qDim rDim : Fin N → ℕ)
    (α γ : Fin N → ℝ) (v : (Σ i : Fin N, Fin (qDim i)) → ℝ)
    (z : (Σ i : Fin N, Fin (rDim i)) → ℝ) :
    Sum.elim v z ⬝ᵥ weightedSupplyMatrix qDim rDim α γ *ᵥ Sum.elim v z =
      ∑ i : Fin N, α i * ((γ i) ^ 2 * (∑ a : Fin (qDim i), (v ⟨i, a⟩) ^ 2) -
        ∑ b : Fin (rDim i), (z ⟨i, b⟩) ^ 2) := by
  rw [weightedSupplyMatrix_def, Matrix.fromBlocks_mulVec]
  simp only [weightedInputDiag_def, weightedOutputDiag_def, Matrix.zero_mulVec, add_zero, zero_add,
    Matrix.neg_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim,
    dotProduct_neg]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sigma]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv : (∑ a : Fin (qDim i), v ⟨i, a⟩ * (α i * (γ i) ^ 2 * v ⟨i, a⟩)) =
      α i * ((γ i) ^ 2 * ∑ a : Fin (qDim i), (v ⟨i, a⟩) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hz : (∑ b : Fin (rDim i), z ⟨i, b⟩ * (α i * z ⟨i, b⟩)) =
      α i * ∑ b : Fin (rDim i), (z ⟨i, b⟩) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hv, hz, mul_sub]

/-- Quadratic supply-rate dominance characterization of `SatisfiesInterconnectionLMI`: the LMI holds
if and only if the weighted sum of local sub-operator supply rates is bounded above by the global
performance supply rate $\gamma_R^2 \|\widehat{w}\|^2 - \|u\|^2$ along all signals
$(z, \widehat{w})$ coupled via $v = M_{vz} z + M_{vw} \widehat{w}$ and $u = M_{uz} z$. -/
theorem satisfiesInterconnectionLMI_iff_supply_le (M : InterconnectionMatrices nDim mDim qDim rDim)
    (α γ : Fin N → ℝ) (γ_R : ℝ) :
    SatisfiesInterconnectionLMI M α γ γ_R ↔
      ∀ (z : (Σ i : Fin N, Fin (rDim i)) → ℝ) (w_hat : (Σ i : Fin N, Fin (nDim i)) → ℝ),
        let v := M.mVz *ᵥ z + M.mVw *ᵥ w_hat
        let u := M.mUz *ᵥ z
        (∑ i : Fin N, α i * ((γ i) ^ 2 * (∑ a : Fin (qDim i), (v ⟨i, a⟩) ^ 2) -
          ∑ b : Fin (rDim i), (z ⟨i, b⟩) ^ 2)) ≤
            γ_R ^ 2 * (w_hat ⬝ᵥ w_hat) - u ⬝ᵥ u := by
  rw [satisfiesInterconnectionLMI_def, Matrix.posSemidef_iff_dotProduct_mulVec]
  simp only [isHermitian_neg_interconnectionLMIMatrix, true_and, star_trivial]
  have squad : ∀ (z : (Σ i : Fin N, Fin (rDim i)) → ℝ) (w_hat : (Σ i : Fin N, Fin (nDim i)) → ℝ),
      Sum.elim z w_hat ⬝ᵥ (-interconnectionLMIMatrix M α γ γ_R) *ᵥ Sum.elim z w_hat =
        (γ_R ^ 2 * (w_hat ⬝ᵥ w_hat) - (M.mUz *ᵥ z) ⬝ᵥ (M.mUz *ᵥ z)) -
          ∑ i : Fin N, α i * ((γ i) ^ 2 *
            (∑ a : Fin (qDim i), ((M.mVz *ᵥ z + M.mVw *ᵥ w_hat) ⟨i, a⟩) ^ 2) -
              ∑ b : Fin (rDim i), (z ⟨i, b⟩) ^ 2) := by
    intro z w_hat
    let L : Matrix (((Σ i : Fin N, Fin (qDim i)) ⊕ (Σ i : Fin N, Fin (rDim i))) ⊕
        ((Σ i : Fin N, Fin (nDim i)) ⊕ (Σ i : Fin N, Fin (mDim i))))
        ((Σ i : Fin N, Fin (rDim i)) ⊕ (Σ i : Fin N, Fin (nDim i))) ℝ :=
      Matrix.fromRows (Matrix.fromBlocks M.mVz M.mVw 1 0) (Matrix.fromBlocks 0 1 M.mUz 0)
    let Q := Matrix.fromBlocks (weightedSupplyMatrix qDim rDim α γ) 0 0
      (-perfSupplyMatrix nDim mDim γ_R)
    have hLx : L *ᵥ Sum.elim z w_hat =
        Sum.elim (Sum.elim (M.mVz *ᵥ z + M.mVw *ᵥ w_hat) z)
          (Sum.elim w_hat (M.mUz *ᵥ z)) := by
      dsimp only [L]
      rw [Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
      simp
    have hquad : Sum.elim z w_hat ⬝ᵥ (Lᵀ * Q * L) *ᵥ Sum.elim z w_hat =
        (L *ᵥ Sum.elim z w_hat) ⬝ᵥ Q *ᵥ (L *ᵥ Sum.elim z w_hat) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    rw [Matrix.neg_mulVec, dotProduct_neg, interconnectionLMIMatrix_def]
    change -(Sum.elim z w_hat ⬝ᵥ (Lᵀ * Q * L) *ᵥ Sum.elim z w_hat) = _
    rw [hquad, hLx]
    dsimp only [Q]
    rw [perfSupplyMatrix_def, Matrix.fromBlocks_neg, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
      Matrix.fromBlocks_mulVec, neg_neg, neg_zero, Matrix.neg_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sumElim_dotProduct_sumElim, dotProduct_weightedSupplyMatrix_mulVec]
    rw [dotProduct_neg, dotProduct_smul, smul_eq_mul]
    ring
  refine ⟨fun h z w_hat ↦ ?_, fun h x ↦ ?_⟩
  · have h0 := h (Sum.elim z w_hat); rw [squad] at h0; linarith
  · rw [← Sum.elim_comp_inl_inr x, squad]; linarith [h (x ∘ Sum.inl) (x ∘ Sum.inr)]

end InterconnectionAndSupply

/-! ### Block-order flattening and structural assumptions on $M_{vw}$ and $M_{uz}$ -/

section Assumptions

/-- Canonical block-order equivalence flattening stacked subsystem indices `Σ i : Fin N, Fin (d i)`
into `Fin (∑ i, d i)`. -/
def blockFinEquiv {N : ℕ} (d : Fin N → ℕ) : (Σ i : Fin N, Fin (d i)) ≃ Fin (∑ i, d i) :=
  finSigmaFinEquiv

/-- Definitional expansion of `blockFinEquiv`. -/
theorem blockFinEquiv_def {N : ℕ} (d : Fin N → ℕ) : blockFinEquiv d = finSigmaFinEquiv := rfl

@[simp, grind =]
theorem val_blockFinEquiv_apply {N : ℕ} (d : Fin N → ℕ) (k : Σ i : Fin N, Fin (d i)) :
    (blockFinEquiv d k : ℕ) = ∑ i : Fin k.1, d (Fin.castLE k.1.2.le i) + k.2 := by
  simp [blockFinEquiv_def]

/-- Structural input-routing condition on $M_{vw}$: total exogenous dimension does not exceed total
sub-operator input dimension, and there exists a permutation matrix $C$ on flattened input
coordinates such that $C M_{vw} = \begin{bmatrix} I_n \\ 0_{(q-n) \times n} \end{bmatrix}$. -/
def SatisfiesInputRouting {N : ℕ} {qDim nDim : Fin N → ℕ}
    (mVw : Matrix (Σ i : Fin N, Fin (qDim i)) (Σ i : Fin N, Fin (nDim i)) ℝ) : Prop :=
  ∑ i, nDim i ≤ ∑ i, qDim i ∧
    ∃ σ : Equiv.Perm (Fin (∑ i, qDim i)),
      σ.permMatrix ℝ * mVw.reindex (blockFinEquiv qDim) (blockFinEquiv nDim) =
        Matrix.of fun a b ↦ if a.1 = b.1 then 1 else 0

/-- Definitional expansion of `SatisfiesInputRouting`. -/
theorem satisfiesInputRouting_def {N : ℕ} {qDim nDim : Fin N → ℕ}
    (mVw : Matrix (Σ i : Fin N, Fin (qDim i)) (Σ i : Fin N, Fin (nDim i)) ℝ) :
    SatisfiesInputRouting mVw ↔
      ∑ i, nDim i ≤ ∑ i, qDim i ∧
        ∃ σ : Equiv.Perm (Fin (∑ i, qDim i)),
          σ.permMatrix ℝ * mVw.reindex (blockFinEquiv qDim) (blockFinEquiv nDim) =
            Matrix.of fun a b ↦ if a.1 = b.1 then 1 else 0 := Iff.rfl

private lemma permMatrix_mul_apply {m n : Type*} [Fintype m] [DecidableEq m]
    (σ : Equiv.Perm m) (A : Matrix m n ℝ) (a : m) (b : n) :
    (σ.permMatrix ℝ * A) a b = A (σ a) b := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_mul_apply, Equiv.toPEquiv_apply]

/-- `SatisfiesInputRouting mVw` holds if and only if each exogenous input coordinate `ℓ` is routed
with unit weight to a distinct sub-operator input coordinate `ι ℓ` via an injective embedding
`ι : (Σ i, Fin (nDim i)) ↪ (Σ i, Fin (qDim i))`. -/
theorem satisfiesInputRouting_iff_exists_embedding {N : ℕ} {qDim nDim : Fin N → ℕ}
    (mVw : Matrix (Σ i : Fin N, Fin (qDim i)) (Σ i : Fin N, Fin (nDim i)) ℝ) :
    SatisfiesInputRouting mVw ↔
      ∃ ι : (Σ i : Fin N, Fin (nDim i)) ↪ (Σ i : Fin N, Fin (qDim i)),
        ∀ j ℓ, mVw j ℓ = if j = ι ℓ then 1 else 0 := by
  constructor
  · rintro ⟨hle, σ, hC⟩
    let ι : (Σ i : Fin N, Fin (nDim i)) ↪ (Σ i : Fin N, Fin (qDim i)) :=
      (blockFinEquiv nDim).toEmbedding.trans ((Fin.castLEEmb hle).trans
        (σ.toEmbedding.trans (blockFinEquiv qDim).symm.toEmbedding))
    refine ⟨ι, fun j ℓ ↦ ?_⟩
    have hentry := congr_fun₂ hC (σ.symm (blockFinEquiv qDim j)) (blockFinEquiv nDim ℓ)
    rw [permMatrix_mul_apply] at hentry
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply, Matrix.of_apply] at hentry
    have hcond : ((σ.symm (blockFinEquiv qDim j)).1 = (blockFinEquiv nDim ℓ).1) ↔ j = ι ℓ := by
      rw [show (σ.symm (blockFinEquiv qDim j)).1 = (blockFinEquiv nDim ℓ).1 ↔
          σ.symm (blockFinEquiv qDim j) = Fin.castLE hle (blockFinEquiv nDim ℓ) by
        rw [Fin.ext_iff, Fin.val_castLE], Equiv.symm_apply_eq]
      exact ⟨fun h ↦ by simpa [ι] using congr_arg (blockFinEquiv qDim).symm h,
        fun h ↦ by simpa [ι] using congr_arg (blockFinEquiv qDim) h⟩
    simp only [hcond] at hentry
    exact hentry
  · rintro ⟨ι, hι⟩
    have hle : ∑ i, nDim i ≤ ∑ i, qDim i := by
      have hcard := Fintype.card_le_of_embedding ι
      rwa [Fintype.card_congr (blockFinEquiv nDim), Fintype.card_congr (blockFinEquiv qDim),
        Fintype.card_fin, Fintype.card_fin] at hcard
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
      (Fin.castLE hle) (fun b ↦ blockFinEquiv qDim (ι ((blockFinEquiv nDim).symm b)))
      (Fin.castLE_injective hle)
      ((blockFinEquiv qDim).injective.comp (ι.injective.comp (blockFinEquiv nDim).symm.injective))
    refine ⟨hle, σ, ?_⟩
    ext a b
    rw [permMatrix_mul_apply]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, hι]
    have hcond : ((blockFinEquiv qDim).symm (σ a) = ι ((blockFinEquiv nDim).symm b)) ↔
        a.1 = b.1 := by
      calc
        (blockFinEquiv qDim).symm (σ a) = ι ((blockFinEquiv nDim).symm b) ↔
            σ a = blockFinEquiv qDim (ι ((blockFinEquiv nDim).symm b)) :=
          Equiv.symm_apply_eq (blockFinEquiv qDim)
        _ ↔ σ a = σ (Fin.castLE hle b) := by rw [hσ b]
        _ ↔ a = Fin.castLE hle b := σ.injective.eq_iff
        _ ↔ a.1 = b.1 := by rw [Fin.ext_iff, Fin.val_castLE]
    simp only [hcond]

/-- Every matrix satisfying `SatisfiesInputRouting` takes entries strictly in `{0, 1}`. -/
theorem SatisfiesInputRouting.entry_eq_zero_or_one {N : ℕ} {qDim nDim : Fin N → ℕ}
    {mVw : Matrix (Σ i : Fin N, Fin (qDim i)) (Σ i : Fin N, Fin (nDim i)) ℝ}
    (h : SatisfiesInputRouting mVw) (j : Σ i : Fin N, Fin (qDim i))
    (ℓ : Σ i : Fin N, Fin (nDim i)) :
    mVw j ℓ = 0 ∨ mVw j ℓ = 1 := by
  obtain ⟨ι, hι⟩ := (satisfiesInputRouting_iff_exists_embedding mVw).mp h
  rw [hι]; split_ifs <;> simp

/-- Every entry of a matrix satisfying `SatisfiesInputRouting` is nonnegative. -/
theorem SatisfiesInputRouting.entry_nonneg {N : ℕ} {qDim nDim : Fin N → ℕ}
    {mVw : Matrix (Σ i : Fin N, Fin (qDim i)) (Σ i : Fin N, Fin (nDim i)) ℝ}
    (h : SatisfiesInputRouting mVw) (j : Σ i : Fin N, Fin (qDim i))
    (ℓ : Σ i : Fin N, Fin (nDim i)) :
    0 ≤ mVw j ℓ := by
  rcases h.entry_eq_zero_or_one j ℓ with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Every matrix satisfying `SatisfiesInputRouting` is semi-orthogonal: $M_{vw}^\top M_{vw} = I$. -/
theorem SatisfiesInputRouting.transpose_mul_self {N : ℕ} {qDim nDim : Fin N → ℕ}
    {mVw : Matrix (Σ i : Fin N, Fin (qDim i)) (Σ i : Fin N, Fin (nDim i)) ℝ}
    (h : SatisfiesInputRouting mVw) :
    mVwᵀ * mVw = 1 := by
  obtain ⟨ι, hι⟩ := (satisfiesInputRouting_iff_exists_embedding mVw).mp h
  ext ℓ₁ ℓ₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hι, Matrix.one_apply]
  rw [Fintype.sum_eq_single (ι ℓ₁)]
  · simp [ι.injective.eq_iff]
  · intro j hj; simp [hj]

/-- Under `SatisfiesInputRouting mVw`, every row sum `(mVw *ᵥ 1) j` equals `1` or `0`. -/
theorem SatisfiesInputRouting.mulVec_one_eq_one_or_zero {N : ℕ} {qDim nDim : Fin N → ℕ}
    {mVw : Matrix (Σ i : Fin N, Fin (qDim i)) (Σ i : Fin N, Fin (nDim i)) ℝ}
    (h : SatisfiesInputRouting mVw) (j : Σ i : Fin N, Fin (qDim i)) :
    (mVw *ᵥ 1) j = 1 ∨ (mVw *ᵥ 1) j = 0 := by
  obtain ⟨ι, hι⟩ := (satisfiesInputRouting_iff_exists_embedding mVw).mp h
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, hι]
  by_cases hex : ∃ ℓ, j = ι ℓ
  · obtain ⟨ℓ₀, rfl⟩ := hex
    left
    rw [Fintype.sum_eq_single ℓ₀]
    · simp
    · intro ℓ hℓ; simp [ι.injective.ne hℓ.symm]
  · right
    push Not at hex
    exact Finset.sum_eq_zero fun ℓ _ ↦ by simp [hex ℓ]

/-- Identity input-routing matrix $M_{vw} = I_q$ when `nDim = qDim` satisfies
`SatisfiesInputRouting`. -/
theorem satisfiesInputRouting_one {N : ℕ} (qDim : Fin N → ℕ) :
    SatisfiesInputRouting
      (1 : Matrix (Σ i : Fin N, Fin (qDim i)) (Σ i : Fin N, Fin (qDim i)) ℝ) := by
  rw [satisfiesInputRouting_iff_exists_embedding]
  exact ⟨Function.Embedding.refl _, fun j ℓ ↦ by simp [Matrix.one_apply]⟩

/-- Column-orthogonality condition on $M_{uz}$: there exists $h \in \mathbb{R}^r$ such that
$M_{uz}^\top M_{uz} = \mathrm{diag}(h)$. -/
def SatisfiesOutputOrtho {N : ℕ} {mDim rDim : Fin N → ℕ}
    (mUz : Matrix (Σ i : Fin N, Fin (mDim i)) (Σ i : Fin N, Fin (rDim i)) ℝ) : Prop :=
  ∃ h : (Σ i : Fin N, Fin (rDim i)) → ℝ, mUzᵀ * mUz = Matrix.diagonal h

/-- Definitional expansion of `SatisfiesOutputOrtho`. -/
theorem satisfiesOutputOrtho_def {N : ℕ} {mDim rDim : Fin N → ℕ}
    (mUz : Matrix (Σ i : Fin N, Fin (mDim i)) (Σ i : Fin N, Fin (rDim i)) ℝ) :
    SatisfiesOutputOrtho mUz ↔
      ∃ h : (Σ i : Fin N, Fin (rDim i)) → ℝ, mUzᵀ * mUz = Matrix.diagonal h := Iff.rfl

/-- If $M_{uz}^\top M_{uz} = \mathrm{diag}(h)$, then each entry $h_j$ equals the squared Euclidean
norm $\sum_\ell (M_{uz})_{\ell j}^2$ of column $j$. -/
theorem SatisfiesOutputOrtho.diag_eq_sum_sq {N : ℕ} {mDim rDim : Fin N → ℕ}
    {mUz : Matrix (Σ i : Fin N, Fin (mDim i)) (Σ i : Fin N, Fin (rDim i)) ℝ}
    {h : (Σ i : Fin N, Fin (rDim i)) → ℝ} (hh : mUzᵀ * mUz = Matrix.diagonal h)
    (j : Σ i : Fin N, Fin (rDim i)) :
    h j = ∑ ℓ, (mUz ℓ j) ^ 2 := by
  simpa [Matrix.mul_apply, sq] using (congr_fun₂ hh j j).symm

/-- If $M_{uz}^\top M_{uz} = \mathrm{diag}(h)$, then every diagonal weight $h_j$ is nonnegative. -/
theorem SatisfiesOutputOrtho.diag_nonneg {N : ℕ} {mDim rDim : Fin N → ℕ}
    {mUz : Matrix (Σ i : Fin N, Fin (mDim i)) (Σ i : Fin N, Fin (rDim i)) ℝ}
    {h : (Σ i : Fin N, Fin (rDim i)) → ℝ} (hh : mUzᵀ * mUz = Matrix.diagonal h)
    (j : Σ i : Fin N, Fin (rDim i)) :
    0 ≤ h j := by
  rw [SatisfiesOutputOrtho.diag_eq_sum_sq hh j]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Identity output matrix $M_{uz} = I_r$ (when `mDim = rDim`) satisfies `SatisfiesOutputOrtho`
with unit diagonal vector $h = 1$. -/
theorem satisfiesOutputOrtho_one {N : ℕ} (rDim : Fin N → ℕ) :
    (1 : Matrix (Σ i : Fin N, Fin (rDim i)) (Σ i : Fin N, Fin (rDim i)) ℝ)ᵀ * 1 =
        Matrix.diagonal 1 ∧
      SatisfiesOutputOrtho
        (1 : Matrix (Σ i : Fin N, Fin (rDim i)) (Σ i : Fin N, Fin (rDim i)) ℝ) :=
  ⟨by simp, ⟨1, by simp⟩⟩

end Assumptions

/-! ### Sub-operator index sets, out-connected nodes, weights, and gain map -/

section GainParametrization

variable {N : ℕ}

/-- Input index set $\mathcal{A}_{v_i}$ of sub-operator `i` inside `Σ k : Fin N, Fin (qDim k)`. -/
def subOpInputIndices (qDim : Fin N → ℕ) (i : Fin N) :
    Finset (Σ k : Fin N, Fin (qDim k)) :=
  Finset.univ.filter fun p ↦ p.1 = i

/-- Definitional expansion of `subOpInputIndices`. -/
theorem subOpInputIndices_def (qDim : Fin N → ℕ) (i : Fin N) :
    subOpInputIndices qDim i = Finset.univ.filter fun p ↦ p.1 = i := rfl

@[simp, grind =] theorem mem_subOpInputIndices {qDim : Fin N → ℕ} {i : Fin N}
    {p : Σ k : Fin N, Fin (qDim k)} :
    p ∈ subOpInputIndices qDim i ↔ p.1 = i := by simp [subOpInputIndices_def]

/-- Output index set $\mathcal{A}_{z_i}$ of sub-operator `i` inside `Σ k : Fin N, Fin (rDim k)`. -/
def subOpOutputIndices (rDim : Fin N → ℕ) (i : Fin N) : Finset (Σ k : Fin N, Fin (rDim k)) :=
  Finset.univ.filter fun p ↦ p.1 = i

/-- Definitional expansion of `subOpOutputIndices`. -/
theorem subOpOutputIndices_def (rDim : Fin N → ℕ) (i : Fin N) :
    subOpOutputIndices rDim i = Finset.univ.filter fun p ↦ p.1 = i := rfl

@[simp, grind =] theorem mem_subOpOutputIndices {rDim : Fin N → ℕ} {i : Fin N}
    {p : Σ k : Fin N, Fin (rDim k)} :
    p ∈ subOpOutputIndices rDim i ↔ p.1 = i := by simp [subOpOutputIndices_def]

/-- Active input index set
$\mathcal{A}_{v_i}^1 = \{k \in \mathcal{A}_{v_i} \mid (M_{vw}\mathbf{1})_k = 1\}$ receiving an
exogenous disturbance component at sub-operator `i`. -/
noncomputable def activeInputIndices {qDim nDim : Fin N → ℕ}
    (mVw : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (nDim k)) ℝ) (i : Fin N) :
    Finset (Σ k : Fin N, Fin (qDim k)) :=
  (subOpInputIndices qDim i).filter fun k ↦ (mVw *ᵥ 1) k = 1

/-- Definitional expansion of `activeInputIndices`. -/
theorem activeInputIndices_def {qDim nDim : Fin N → ℕ}
    (mVw : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (nDim k)) ℝ) (i : Fin N) :
    activeInputIndices mVw i = (subOpInputIndices qDim i).filter fun k ↦ (mVw *ᵥ 1) k = 1 := rfl

@[simp, grind =] theorem mem_activeInputIndices {qDim nDim : Fin N → ℕ}
    {mVw : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (nDim k)) ℝ} {i : Fin N}
    {p : Σ k : Fin N, Fin (qDim k)} :
    p ∈ activeInputIndices mVw i ↔ p.1 = i ∧ (mVw *ᵥ 1) p = 1 := by simp [activeInputIndices_def]

/-- Inactive input index set
$\mathcal{A}_{v_i}^0 = \{k \in \mathcal{A}_{v_i} \mid (M_{vw}\mathbf{1})_k = 0\}$ not directly
driven by exogenous inputs at sub-operator `i`. -/
noncomputable def inactiveInputIndices {qDim nDim : Fin N → ℕ}
    (mVw : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (nDim k)) ℝ) (i : Fin N) :
    Finset (Σ k : Fin N, Fin (qDim k)) :=
  (subOpInputIndices qDim i).filter fun k ↦ (mVw *ᵥ 1) k = 0

/-- Definitional expansion of `inactiveInputIndices`. -/
theorem inactiveInputIndices_def {qDim nDim : Fin N → ℕ}
    (mVw : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (nDim k)) ℝ) (i : Fin N) :
    inactiveInputIndices mVw i =
      (subOpInputIndices qDim i).filter fun k ↦ (mVw *ᵥ 1) k = 0 := rfl

@[simp, grind =] theorem mem_inactiveInputIndices {qDim nDim : Fin N → ℕ}
    {mVw : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (nDim k)) ℝ} {i : Fin N}
    {p : Σ k : Fin N, Fin (qDim k)} :
    p ∈ inactiveInputIndices mVw i ↔ p.1 = i ∧ (mVw *ᵥ 1) p = 0 := by
  simp [inactiveInputIndices_def]

/-- Out-connected subsystem set
$\mathcal{V}^1 = \{i \in \mathcal{V} \mid \mathcal{A}_{v_i}^1 \neq \emptyset\}$ consisting of
subsystems receiving at least one exogenous input component. -/
noncomputable def outConnectedNodes {qDim nDim : Fin N → ℕ}
    (mVw : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (nDim k)) ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ (activeInputIndices mVw i).Nonempty

/-- Definitional expansion of `outConnectedNodes`. -/
theorem outConnectedNodes_def {qDim nDim : Fin N → ℕ}
    (mVw : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (nDim k)) ℝ) :
    outConnectedNodes mVw = Finset.univ.filter fun i ↦ (activeInputIndices mVw i).Nonempty := rfl

@[simp, grind =] theorem mem_outConnectedNodes {qDim nDim : Fin N → ℕ}
    {mVw : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (nDim k)) ℝ} {i : Fin N} :
    i ∈ outConnectedNodes mVw ↔ (activeInputIndices mVw i).Nonempty := by
  simp [outConnectedNodes_def]

/-- Under `SatisfiesInputRouting mVw`, `activeInputIndices mVw i` and
`inactiveInputIndices mVw i` exhaust `subOpInputIndices qDim i`. -/
theorem activeInputIndices_union_inactiveInputIndices {qDim nDim : Fin N → ℕ}
    {mVw : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (nDim k)) ℝ}
    (h : SatisfiesInputRouting mVw) (i : Fin N) :
    activeInputIndices mVw i ∪ inactiveInputIndices mVw i = subOpInputIndices qDim i := by
  ext p
  simp only [Finset.mem_union, mem_activeInputIndices, mem_inactiveInputIndices,
    mem_subOpInputIndices]
  refine ⟨fun hp ↦ hp.elim And.left And.left, fun hp ↦ ?_⟩
  rcases h.mulVec_one_eq_one_or_zero p with h1 | h0
  · exact Or.inl ⟨hp, h1⟩
  · exact Or.inr ⟨hp, h0⟩

/-- `activeInputIndices mVw i` and `inactiveInputIndices mVw i` are always disjoint. -/
theorem disjoint_activeInputIndices_inactiveInputIndices {qDim nDim : Fin N → ℕ}
    (mVw : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (nDim k)) ℝ) (i : Fin N) :
    Disjoint (activeInputIndices mVw i) (inactiveInputIndices mVw i) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp0
  linarith [(mem_activeInputIndices.mp hp1).2, (mem_inactiveInputIndices.mp hp0).2]

/-- Maximum diagonal entry $\max_{j \in \mathcal{A}_{z_i}} (M_{uz}^\top M_{uz})_{jj}$ on block `i`
(defaulting to `0` if `rDim i = 0`). -/
noncomputable def maxOutputDiag {mDim rDim : Fin N → ℕ}
    (mUz : Matrix (Σ k : Fin N, Fin (mDim k)) (Σ k : Fin N, Fin (rDim k)) ℝ) (i : Fin N) : ℝ :=
  (subOpOutputIndices rDim i).fold max 0 fun j ↦ (mUzᵀ * mUz) j j

/-- Definitional expansion of `maxOutputDiag`. -/
theorem maxOutputDiag_def {mDim rDim : Fin N → ℕ}
    (mUz : Matrix (Σ k : Fin N, Fin (mDim k)) (Σ k : Fin N, Fin (rDim k)) ℝ) (i : Fin N) :
    maxOutputDiag mUz i =
      (subOpOutputIndices rDim i).fold max 0 fun j ↦ (mUzᵀ * mUz) j j := rfl

/-- Maximum $\ell_1$ column norm $\max_{j \in \mathcal{A}_{z_i}} \sum_k |(M_{vz})_{kj}|$ over output
columns of sub-operator `i`. -/
noncomputable def maxColSumZ {qDim rDim : Fin N → ℕ}
    (mVz : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (rDim k)) ℝ) (i : Fin N) : ℝ :=
  (subOpOutputIndices rDim i).fold max 0 fun j ↦ ∑ k, |mVz k j|

/-- Definitional expansion of `maxColSumZ`. -/
theorem maxColSumZ_def {qDim rDim : Fin N → ℕ}
    (mVz : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (rDim k)) ℝ) (i : Fin N) :
    maxColSumZ mVz i = (subOpOutputIndices rDim i).fold max 0 fun j ↦ ∑ k, |mVz k j| := rfl

/-- Maximum $\ell_1$ row norm $\max_{j \in \mathcal{A}_{v_i}^1} \sum_k |(M_{vz})_{jk}|$ over active
input rows of sub-operator `i`. -/
noncomputable def maxRowSumActive {qDim nDim rDim : Fin N → ℕ}
    (mVw : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (nDim k)) ℝ)
    (mVz : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (rDim k)) ℝ) (i : Fin N) : ℝ :=
  (activeInputIndices mVw i).fold max 0 fun j ↦ ∑ k, |mVz j k|

/-- Definitional expansion of `maxRowSumActive`. -/
theorem maxRowSumActive_def {qDim nDim rDim : Fin N → ℕ}
    (mVw : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (nDim k)) ℝ)
    (mVz : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (rDim k)) ℝ) (i : Fin N) :
    maxRowSumActive mVw mVz i =
      (activeInputIndices mVw i).fold max 0 fun j ↦ ∑ k, |mVz j k| := rfl

/-- Maximum $\ell_1$ row norm $\max_{j \in \mathcal{A}_{v_i}^0} \sum_k |(M_{vz})_{jk}|$ over
inactive input rows of sub-operator `i`. -/
noncomputable def maxRowSumInactive {qDim nDim rDim : Fin N → ℕ}
    (mVw : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (nDim k)) ℝ)
    (mVz : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (rDim k)) ℝ) (i : Fin N) : ℝ :=
  (inactiveInputIndices mVw i).fold max 0 fun j ↦ ∑ k, |mVz j k|

/-- Definitional expansion of `maxRowSumInactive`. -/
theorem maxRowSumInactive_def {qDim nDim rDim : Fin N → ℕ}
    (mVw : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (nDim k)) ℝ)
    (mVz : Matrix (Σ k : Fin N, Fin (qDim k)) (Σ k : Fin N, Fin (rDim k)) ℝ) (i : Fin N) :
    maxRowSumInactive mVw mVz i =
      (inactiveInputIndices mVw i).fold max 0 fun j ↦ ∑ k, |mVz j k| := rfl

/-- Repaired dissipative storage weight
$\alpha^{[i]} = \max_{j \in \mathcal{A}_{z_i}} (M_{uz}^\top M_{uz})_{jj} +
\max_{j \in \mathcal{A}_{z_i}} \sum_k |(M_{vz})_{kj}| + (b^{[i]})^2$ for free parameter $b^{[i]}$.
-/
noncomputable def alphaWeight {nDim mDim qDim rDim : Fin N → ℕ}
    (M : InterconnectionMatrices nDim mDim qDim rDim) (b : Fin N → ℝ) (i : Fin N) : ℝ :=
  maxOutputDiag M.mUz i + maxColSumZ M.mVz i + (b i) ^ 2

/-- Definitional expansion of `alphaWeight`. -/
theorem alphaWeight_def {nDim mDim qDim rDim : Fin N → ℕ}
    (M : InterconnectionMatrices nDim mDim qDim rDim) (b : Fin N → ℝ) (i : Fin N) :
    alphaWeight M b i = maxOutputDiag M.mUz i + maxColSumZ M.mVz i + (b i) ^ 2 := rfl

/-- Free $\mathcal{L}_2$-gain map $\gamma^{[i]} = \eta(b^{[i]})$ ensuring the networked
interconnection LMI for arbitrary unconstrained parameters `b : Fin N → ℝ`, guarding the
inactive-row cap on `outConnectedNodes` when `maxRowSumInactive M.mVw M.mVz i = 0`. -/
noncomputable def etaGain {nDim mDim qDim rDim : Fin N → ℕ}
    (M : InterconnectionMatrices nDim mDim qDim rDim) (γ_R : ℝ) (b : Fin N → ℝ) (i : Fin N) : ℝ :=
  if i ∈ outConnectedNodes M.mVw then
    let bound1 := γ_R ^ 2 / (maxRowSumActive M.mVw M.mVz i * γ_R ^ 2 + 1)
    if maxRowSumInactive M.mVw M.mVz i = 0 then
      Real.sqrt (bound1 / alphaWeight M b i)
    else
      Real.sqrt (min bound1 (1 / maxRowSumInactive M.mVw M.mVz i) / alphaWeight M b i)
  else
    Real.sqrt (1 / (alphaWeight M b i * maxRowSumInactive M.mVw M.mVz i))

/-- Definitional expansion of `etaGain`. -/
theorem etaGain_def {nDim mDim qDim rDim : Fin N → ℕ}
    (M : InterconnectionMatrices nDim mDim qDim rDim) (γ_R : ℝ) (b : Fin N → ℝ) (i : Fin N) :
    etaGain M γ_R b i =
      if i ∈ outConnectedNodes M.mVw then
        let bound1 := γ_R ^ 2 / (maxRowSumActive M.mVw M.mVz i * γ_R ^ 2 + 1)
        if maxRowSumInactive M.mVw M.mVz i = 0 then
          Real.sqrt (bound1 / alphaWeight M b i)
        else
          Real.sqrt (min bound1 (1 / maxRowSumInactive M.mVw M.mVz i) / alphaWeight M b i)
      else
        Real.sqrt (1 / (alphaWeight M b i * maxRowSumInactive M.mVw M.mVz i)) := rfl

private lemma fold_max_zero_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max 0 f := (Finset.le_fold_max 0).2 (Or.inl le_rfl)

private lemma le_fold_max_zero {α : Type*} {s : Finset α} (f : α → ℝ) {x : α} (hx : x ∈ s) :
    f x ≤ s.fold max 0 f := (Finset.le_fold_max (f x)).2 (Or.inr ⟨x, hx, le_rfl⟩)

/-- Every storage weight `alphaWeight M b i` is nonnegative. -/
theorem alphaWeight_nonneg {nDim mDim qDim rDim : Fin N → ℕ}
    (M : InterconnectionMatrices nDim mDim qDim rDim) (b : Fin N → ℝ) (i : Fin N) :
    0 ≤ alphaWeight M b i :=
  add_nonneg (add_nonneg (fold_max_zero_nonneg _ _) (fold_max_zero_nonneg _ _)) (sq_nonneg (b i))

/-- Whenever `0 < maxRowSumInactive M.mVw M.mVz i`, `etaGain M γ_R b i` coincides literally with
the unguarded two-branch minimum formula. -/
theorem etaGain_of_maxRowSumInactive_pos {nDim mDim qDim rDim : Fin N → ℕ}
    (M : InterconnectionMatrices nDim mDim qDim rDim) (γ_R : ℝ) (b : Fin N → ℝ) {i : Fin N}
    (hpos : 0 < maxRowSumInactive M.mVw M.mVz i) :
    etaGain M γ_R b i =
      if i ∈ outConnectedNodes M.mVw then
        Real.sqrt ((1 / alphaWeight M b i) *
          min (γ_R ^ 2 / (maxRowSumActive M.mVw M.mVz i * γ_R ^ 2 + 1))
            (1 / maxRowSumInactive M.mVw M.mVz i))
      else
        Real.sqrt (1 / (alphaWeight M b i * maxRowSumInactive M.mVw M.mVz i)) := by
  rw [etaGain_def]
  by_cases hout : i ∈ outConnectedNodes M.mVw
  · simp only [hout, hpos.ne', ↓reduceIte]
    congr 1; ring
  · simp only [hout, ↓reduceIte]

/-- Strict positivity of `etaGain M γ_R b i` whenever `0 < γ_R`, `0 < alphaWeight M b i`, and
either `i` is out-connected or `0 < maxRowSumInactive M.mVw M.mVz i`. -/
theorem etaGain_pos {nDim mDim qDim rDim : Fin N → ℕ}
    (M : InterconnectionMatrices nDim mDim qDim rDim) {γ_R : ℝ} {b : Fin N → ℝ} {i : Fin N}
    (hγ_R : 0 < γ_R) (hα : 0 < alphaWeight M b i)
    (hi : i ∈ outConnectedNodes M.mVw ∨ 0 < maxRowSumInactive M.mVw M.mVz i) :
    0 < etaGain M γ_R b i := by
  rw [etaGain_def]
  have hden : 0 < maxRowSumActive M.mVw M.mVz i * γ_R ^ 2 + 1 :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (fold_max_zero_nonneg _ _) (sq_nonneg γ_R)) zero_lt_one
  have hb1 : 0 < γ_R ^ 2 / (maxRowSumActive M.mVw M.mVz i * γ_R ^ 2 + 1) :=
    div_pos (sq_pos_of_pos hγ_R) hden
  by_cases hout : i ∈ outConnectedNodes M.mVw
  · by_cases hzero : maxRowSumInactive M.mVw M.mVz i = 0
    · simp only [hout, hzero, ↓reduceIte]
      exact Real.sqrt_pos.mpr (div_pos hb1 hα)
    · simp only [hout, hzero, ↓reduceIte]
      have hinact : 0 < maxRowSumInactive M.mVw M.mVz i :=
        lt_of_le_of_ne (fold_max_zero_nonneg _ _) (Ne.symm hzero)
      exact Real.sqrt_pos.mpr (div_pos (lt_min hb1 (one_div_pos.mpr hinact)) hα)
  · simp only [hout, ↓reduceIte]
    rcases hi with hmem | hinact
    · exact absurd hmem hout
    · exact Real.sqrt_pos.mpr (one_div_pos.mpr (mul_pos hα hinact))

/-- Reduction of `outConnectedNodes`, `inactiveInputIndices`, `alphaWeight`, and `etaGain` in the
full-input identity-routing and orthonormal-output case (`nDim = qDim`, `M.mVw = 1`,
`M.mUzᵀ * M.mUz = 1`, `0 < qDim i`, and `0 < rDim i`). -/
theorem etaGain_eq_massai {qDim mDim rDim : Fin N → ℕ}
    (M : InterconnectionMatrices qDim mDim qDim rDim) (γ_R : ℝ) (b : Fin N → ℝ) {i : Fin N}
    (h_vw : M.mVw = 1) (h_uz : M.mUzᵀ * M.mUz = 1) (hq : 0 < qDim i) (hr : 0 < rDim i) :
    i ∈ outConnectedNodes M.mVw ∧
      inactiveInputIndices M.mVw i = ∅ ∧
      alphaWeight M b i = 1 + maxColSumZ M.mVz i + (b i) ^ 2 ∧
      etaGain M γ_R b i =
        Real.sqrt ((1 / alphaWeight M b i) *
          (γ_R ^ 2 / (maxRowSumActive M.mVw M.mVz i * γ_R ^ 2 + 1))) := by
  have hact_eq : activeInputIndices M.mVw i = subOpInputIndices qDim i := by ext p; simp [h_vw]
  have hout : i ∈ outConnectedNodes M.mVw := by
    rw [mem_outConnectedNodes, hact_eq]
    exact ⟨⟨i, ⟨0, hq⟩⟩, mem_subOpInputIndices.mpr rfl⟩
  have hinact : inactiveInputIndices M.mVw i = ∅ := by ext p; simp [h_vw]
  have hmaxOut : maxOutputDiag M.mUz i = 1 := by
    rw [maxOutputDiag_def, h_uz]
    exact le_antisymm ((Finset.fold_max_le 1).2 ⟨zero_le_one, fun j _ ↦ by simp⟩)
      ((Finset.le_fold_max 1).2 (Or.inr ⟨⟨i, ⟨0, hr⟩⟩, mem_subOpOutputIndices.mpr rfl, by simp⟩))
  have hα : alphaWeight M b i = 1 + maxColSumZ M.mVz i + (b i) ^ 2 := by
    rw [alphaWeight_def, hmaxOut]
  have hrinact : maxRowSumInactive M.mVw M.mVz i = 0 := by
    rw [maxRowSumInactive_def, hinact, Finset.fold_empty]
  have heta : etaGain M γ_R b i =
      Real.sqrt ((1 / alphaWeight M b i) *
        (γ_R ^ 2 / (maxRowSumActive M.mVw M.mVz i * γ_R ^ 2 + 1))) := by
    simp only [etaGain_def, hout, hrinact, ↓reduceIte]
    congr 1; ring
  exact ⟨hout, hinact, hα, heta⟩

end GainParametrization

/-! ### Two-step Schur complement, Gershgorin dominance, and unconditional LMI satisfaction -/

section MainLMIProof

private lemma transpose_mul_diagonal_mul_of_embedding {α β : Type*} [Fintype α]
    [DecidableEq α] [DecidableEq β] {A : Matrix α β ℝ} (ι : β ↪ α)
    (hA : ∀ j ℓ, A j ℓ = if j = ι ℓ then 1 else 0) (d : α → ℝ) :
    Aᵀ * Matrix.diagonal d * A = Matrix.diagonal (d ∘ ι) := by
  ext ℓ₁ ℓ₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Function.comp_apply,
    hA]
  have hinner : ∀ k : α, (∑ x : α, (if x = ι ℓ₁ then (1 : ℝ) else 0) *
      (if x = k then d x else 0)) = if k = ι ℓ₁ then d (ι ℓ₁) else 0 := fun k ↦ by
    rw [Fintype.sum_eq_single (ι ℓ₁)]
    · by_cases hk : ι ℓ₁ = k
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    · intro x hx; simp [hx]
  simp_rw [hinner]
  rw [Fintype.sum_eq_single (ι ℓ₁)]
  · simp [ι.injective.eq_iff]
  · intro k hk; simp [hk]

private lemma mul_diagonal_comp_mul_transpose_of_embedding {α β : Type*} [Fintype β]
    [DecidableEq α] [DecidableEq β] {A : Matrix α β ℝ} (ι : β ↪ α)
    (hA : ∀ j ℓ, A j ℓ = if j = ι ℓ then 1 else 0) (c : α → ℝ) :
    A * Matrix.diagonal (c ∘ ι) * Aᵀ = Matrix.diagonal fun j ↦ (A *ᵥ 1) j * c j := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Function.comp_apply,
    Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, hA]
  have hinner : ∀ ℓ : β, (∑ x : β, (if j₁ = ι x then (1 : ℝ) else 0) *
      (if x = ℓ then c (ι x) else 0)) = if j₁ = ι ℓ then c j₁ else 0 := fun ℓ ↦ by
    rw [Fintype.sum_eq_single ℓ]
    · by_cases hj : j₁ = ι ℓ <;> simp [hj]
    · intro x hx; simp [hx]
  simp_rw [hinner]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> ring
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) hj
    · ring
    · ring
    · ring

private lemma diagonal_inv_of_pos {α : Type*} [Fintype α] [DecidableEq α] {d : α → ℝ}
    (hd : ∀ k, 0 < d k) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun k ↦ (d k)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [(hd i).ne']
  · simp [hij]

private lemma posSemidef_fromBlocks₂₂_aux (α β : Type*) [Finite α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (D : Matrix β β ℝ) (hD : D.PosDef) [Invertible D] :
    (Matrix.fromBlocks A B Bᴴ D).PosSemidef ↔ (A - B * D⁻¹ * Bᴴ).PosSemidef :=
  Matrix.PosDef.fromBlocks₂₂ A B hD

private lemma posSemidef_fromBlocks₂₂ {α β : Type*} [Finite α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) {D : Matrix β β ℝ} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᴴ D).PosSemidef ↔ (A - B * D⁻¹ * Bᴴ).PosSemidef :=
  @posSemidef_fromBlocks₂₂_aux α β _ _ _ A B D hD hD.isUnit.invertible

private lemma posSemidef_gershgorinBlock {N : ℕ} {nDim mDim qDim rDim : Fin N → ℕ}
    (M : InterconnectionMatrices nDim mDim qDim rDim) {α γ : Fin N → ℝ} {γ_R : ℝ}
    (h_vw : SatisfiesInputRouting M.mVw)
    {h : (Σ i : Fin N, Fin (rDim i)) → ℝ} (hh : M.mUzᵀ * M.mUz = Matrix.diagonal h)
    (hγ_R : 0 < γ_R)
    (hα : ∀ i : Fin N, maxOutputDiag M.mUz i + maxColSumZ M.mVz i ≤ α i)
    (hx_pos : ∀ i : Fin N, 0 < α i * (γ i) ^ 2)
    (hx_lt : ∀ i ∈ outConnectedNodes M.mVw, α i * (γ i) ^ 2 < γ_R ^ 2)
    (hx_act : ∀ i ∈ outConnectedNodes M.mVw,
      α i * (γ i) ^ 2 ≤ γ_R ^ 2 / (maxRowSumActive M.mVw M.mVz i * γ_R ^ 2 + 1))
    (hx_inact : ∀ i : Fin N, maxRowSumInactive M.mVw M.mVz i * (α i * (γ i) ^ 2) ≤ 1)
    {negDDiag : (Σ i : Fin N, Fin (qDim i)) → ℝ}
    (hneg_eq : negDDiag = fun j ↦ (α j.1 * (γ j.1) ^ 2) +
      (α j.1 * (γ j.1) ^ 2) * ((M.mVw *ᵥ 1) j * (γ_R ^ 2 - α j.1 * (γ j.1) ^ 2)⁻¹) *
        (α j.1 * (γ j.1) ^ 2))
    (hnegDDiag_pos : ∀ j, 0 < negDDiag j) :
    (Matrix.fromBlocks (weightedOutputDiag rDim α - M.mUzᵀ * M.mUz) M.mVzᵀ M.mVz
      (Matrix.diagonal fun j ↦ (negDDiag j)⁻¹)).PosSemidef := by
  let d : (Σ i : Fin N, Fin (qDim i)) → ℝ := fun p ↦ α p.1 * (γ p.1) ^ 2
  let invNegD := Matrix.diagonal fun j ↦ (negDDiag j)⁻¹
  let G := Matrix.fromBlocks (weightedOutputDiag rDim α - M.mUzᵀ * M.mUz) M.mVzᵀ M.mVz invNegD
  have hG_herm : G.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose]
    simp [G, invNegD, hh]
  have hG_diag_dom : ∀ idx, 0 ≤ G idx idx ∧ G.offDiagRowSum idx ≤ G idx idx := by
    rintro (j | j)
    · have hj_mem : j ∈ subOpOutputIndices rDim j.1 := mem_subOpOutputIndices.mpr rfl
      have hh_le : (M.mUzᵀ * M.mUz) j j ≤ maxOutputDiag M.mUz j.1 := by
        rw [maxOutputDiag_def]; exact le_fold_max_zero (fun q ↦ (M.mUzᵀ * M.mUz) q q) hj_mem
      have hcol_le : (∑ k, |M.mVz k j|) ≤ maxColSumZ M.mVz j.1 := by
        rw [maxColSumZ_def]; exact le_fold_max_zero (fun q ↦ ∑ k, |M.mVz k q|) hj_mem
      have hGjj : G (Sum.inl j) (Sum.inl j) = α j.1 - (M.mUzᵀ * M.mUz) j j := by
        simp [G, weightedOutputDiag_def]
      have hoff : G.offDiagRowSum (Sum.inl j) = ∑ k, |M.mVz k j| := by
        have htop : weightedOutputDiag rDim α - M.mUzᵀ * M.mUz =
            Matrix.diagonal fun p ↦ α p.1 - h p := by
          rw [weightedOutputDiag_def, hh, ← Matrix.diagonal_sub]
        have hinl := Matrix.offDiagRowSum_fromBlocks_inl
          (Matrix.diagonal fun p ↦ α p.1 - h p) M.mVzᵀ M.mVz invNegD j
        dsimp only [G]; rw [htop, hinl, Matrix.offDiagRowSum_diagonal, zero_add]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs]
      have hdom_j : ∑ k, |M.mVz k j| ≤ G (Sum.inl j) (Sum.inl j) := by rw [hGjj]; linarith [hα j.1]
      exact ⟨(Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hdom_j, by rwa [hoff]⟩
    · have hoff : G.offDiagRowSum (Sum.inr j) = ∑ k, |M.mVz j k| := by
        rw [Matrix.offDiagRowSum_fromBlocks_inr]; simp [invNegD, Real.norm_eq_abs]
      have hGjj : G (Sum.inr j) (Sum.inr j) = (negDDiag j)⁻¹ := by simp [G, invNegD]
      refine ⟨by rw [hGjj]; exact (inv_pos.mpr (hnegDDiag_pos j)).le, ?_⟩
      rw [hoff, hGjj]
      have hdj : 0 < d j := hx_pos j.1
      have hγ2 : 0 < γ_R ^ 2 := sq_pos_of_pos hγ_R
      rcases h_vw.mulVec_one_eq_one_or_zero j with h1 | h0
      · have hj_act : j ∈ activeInputIndices M.mVw j.1 := mem_activeInputIndices.mpr ⟨rfl, h1⟩
        have hj_out : j.1 ∈ outConnectedNodes M.mVw := mem_outConnectedNodes.mpr ⟨j, hj_act⟩
        have hsub : 0 < γ_R ^ 2 - d j := sub_pos.mpr (hx_lt j.1 hj_out)
        have hinv_val : (negDDiag j)⁻¹ = (γ_R ^ 2 - d j) / (d j * γ_R ^ 2) := by
          have hval : negDDiag j = d j * γ_R ^ 2 / (γ_R ^ 2 - d j) := by
            have hnj : negDDiag j = d j + d j * ((M.mVw *ᵥ 1) j * (γ_R ^ 2 - d j)⁻¹) * d j :=
              congr_fun hneg_eq j
            rw [hnj, h1, one_mul]; field_simp [hsub.ne']; ring
          rw [hval, inv_div]
        rw [hinv_val, le_div_iff₀ (mul_pos hdj hγ2)]
        have hrow_le : (∑ k, |M.mVz j k|) ≤ maxRowSumActive M.mVw M.mVz j.1 := by
          rw [maxRowSumActive_def]; exact le_fold_max_zero (fun q ↦ ∑ k, |M.mVz q k|) hj_act
        have hden : 0 < maxRowSumActive M.mVw M.mVz j.1 * γ_R ^ 2 + 1 :=
          add_pos_of_nonneg_of_pos (mul_nonneg (fold_max_zero_nonneg _ _) hγ2.le) zero_lt_one
        have hmul_le := (le_div_iff₀ hden).mp (hx_act j.1 hj_out)
        linarith [mul_le_mul_of_nonneg_right hrow_le (mul_pos hdj hγ2).le]
      · have hj_inact : j ∈ inactiveInputIndices M.mVw j.1 :=
          mem_inactiveInputIndices.mpr ⟨rfl, h0⟩
        have hinv_val : (negDDiag j)⁻¹ = (d j)⁻¹ := by rw [hneg_eq]; simp [d, h0]
        rw [hinv_val, ← one_div, le_div_iff₀ hdj]
        have hrow_le : (∑ k, |M.mVz j k|) ≤ maxRowSumInactive M.mVw M.mVz j.1 := by
          rw [maxRowSumInactive_def]; exact le_fold_max_zero (fun q ↦ ∑ k, |M.mVz q k|) hj_inact
        exact (mul_le_mul_of_nonneg_right hrow_le hdj.le).trans (hx_inact j.1)
  refine hG_herm.posSemidef_of_isRowDiagDominant (fun idx ↦ (hG_diag_dom idx).1) fun idx ↦ ?_
  rw [Real.norm_of_nonneg (hG_diag_dom idx).1]
  exact (hG_diag_dom idx).2

/-- Two-step Schur-complement and Gershgorin row-diagonal-dominance theorem: if `(α, γ)` lies in
the strict positivity/gain interior `0 < α i * (γ i) ^ 2` (and `α i * (γ i) ^ 2 < γ_R ^ 2` on
`outConnectedNodes M.mVw`) while satisfying the output-column and input-row dominance bounds, then
`SatisfiesInterconnectionLMI M α γ γ_R` holds. -/
theorem satisfiesInterconnectionLMI_of_strict_bounds {N : ℕ} {nDim mDim qDim rDim : Fin N → ℕ}
    (M : InterconnectionMatrices nDim mDim qDim rDim) {α γ : Fin N → ℝ} {γ_R : ℝ}
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    (hγ_R : 0 < γ_R)
    (hα : ∀ i : Fin N, maxOutputDiag M.mUz i + maxColSumZ M.mVz i ≤ α i)
    (hx_pos : ∀ i : Fin N, 0 < α i * (γ i) ^ 2)
    (hx_lt : ∀ i ∈ outConnectedNodes M.mVw, α i * (γ i) ^ 2 < γ_R ^ 2)
    (hx_act : ∀ i ∈ outConnectedNodes M.mVw,
      α i * (γ i) ^ 2 ≤ γ_R ^ 2 / (maxRowSumActive M.mVw M.mVz i * γ_R ^ 2 + 1))
    (hx_inact : ∀ i : Fin N, maxRowSumInactive M.mVw M.mVz i * (α i * (γ i) ^ 2) ≤ 1) :
    SatisfiesInterconnectionLMI M α γ γ_R := by
  obtain ⟨ι, hι⟩ := (satisfiesInputRouting_iff_exists_embedding M.mVw).mp h_vw
  obtain ⟨h, hh⟩ := h_uz
  let d : (Σ i : Fin N, Fin (qDim i)) → ℝ := fun p ↦ α p.1 * (γ p.1) ^ 2
  let A₁ := -(M.mVzᵀ * weightedInputDiag qDim α γ * M.mVz) +
    weightedOutputDiag rDim α - M.mUzᵀ * M.mUz
  let B₁ := -(M.mVzᵀ * weightedInputDiag qDim α γ * M.mVw)
  let D₁ := -(M.mVwᵀ * weightedInputDiag qDim α γ * M.mVw) + γ_R ^ 2 • (1 : Matrix _ _ ℝ)
  have hB₁_conj : B₁ᴴ = -(M.mVwᵀ * weightedInputDiag qDim α γ * M.mVz) := by
    simp [B₁, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc]
  rw [satisfiesInterconnectionLMI_def, neg_interconnectionLMIMatrix_eq_fromBlocks]
  change (Matrix.fromBlocks A₁ B₁ (-(M.mVwᵀ * weightedInputDiag qDim α γ * M.mVz)) D₁).PosSemidef
  rw [← hB₁_conj]
  have hι_mem : ∀ ℓ : Σ i : Fin N, Fin (nDim i), (ι ℓ).1 ∈ outConnectedNodes M.mVw := fun ℓ ↦ by
    rw [mem_outConnectedNodes]
    refine ⟨ι ℓ, mem_activeInputIndices.mpr ⟨rfl, ?_⟩⟩
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, hι]
    rw [Fintype.sum_eq_single ℓ]
    · simp
    · intro ℓ' hℓ'; simp [ι.injective.ne hℓ'.symm]
  have hD₁_eq : D₁ = Matrix.diagonal fun ℓ ↦ γ_R ^ 2 - d (ι ℓ) := by
    dsimp only [D₁]
    rw [show weightedInputDiag qDim α γ = Matrix.diagonal d from rfl,
      transpose_mul_diagonal_mul_of_embedding ι hι d]
    ext ℓ₁ ℓ₂; by_cases hℓ : ℓ₁ = ℓ₂ <;> simp [hℓ, sub_eq_neg_add]
  have hD₁_pos : ∀ ℓ, 0 < γ_R ^ 2 - d (ι ℓ) := fun ℓ ↦ sub_pos.mpr (hx_lt (ι ℓ).1 (hι_mem ℓ))
  have hD₁_pd : D₁.PosDef := by rw [hD₁_eq, Matrix.posDef_diagonal_iff]; exact hD₁_pos
  rw [posSemidef_fromBlocks₂₂ A₁ B₁ hD₁_pd]
  let negDDiag : (Σ i : Fin N, Fin (qDim i)) → ℝ :=
    fun j ↦ d j + d j * ((M.mVw *ᵥ 1) j * (γ_R ^ 2 - d j)⁻¹) * d j
  have hD₁_inv : D₁⁻¹ = Matrix.diagonal ((fun j ↦ (γ_R ^ 2 - d j)⁻¹) ∘ ι) := by
    rw [hD₁_eq, diagonal_inv_of_pos hD₁_pos]; rfl
  have hNegD_eq : weightedInputDiag qDim α γ +
      weightedInputDiag qDim α γ * (M.mVw * D₁⁻¹ * M.mVwᵀ) * weightedInputDiag qDim α γ =
      Matrix.diagonal negDDiag := by
    rw [hD₁_inv, mul_diagonal_comp_mul_transpose_of_embedding ι hι]
    simp [weightedInputDiag_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_add, d,
      negDDiag, mul_assoc]
  have hSchur1_eq : A₁ - B₁ * D₁⁻¹ * B₁ᴴ =
      (weightedOutputDiag rDim α - M.mUzᵀ * M.mUz) -
        M.mVzᵀ * Matrix.diagonal negDDiag * M.mVz := by
    have hmul : B₁ * D₁⁻¹ * B₁ᴴ =
        M.mVzᵀ * (weightedInputDiag qDim α γ * (M.mVw * D₁⁻¹ * M.mVwᵀ) *
          weightedInputDiag qDim α γ) * M.mVz := by
      rw [hB₁_conj]; dsimp only [B₁]
      rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      simp only [← Matrix.mul_assoc]
    rw [hmul, ← hNegD_eq]; simp only [A₁, Matrix.mul_add, Matrix.add_mul]; abel
  rw [hSchur1_eq]
  have hnegDDiag_pos : ∀ j : Σ i : Fin N, Fin (qDim i), 0 < negDDiag j := fun j ↦ by
    have hdj : 0 < d j := hx_pos j.1
    rcases h_vw.mulVec_one_eq_one_or_zero j with h1 | h0
    · have hj_out : j.1 ∈ outConnectedNodes M.mVw :=
        mem_outConnectedNodes.mpr ⟨j, mem_activeInputIndices.mpr ⟨rfl, h1⟩⟩
      simp only [negDDiag, h1, one_mul]
      exact add_pos hdj (mul_pos (mul_pos hdj (inv_pos.mpr (sub_pos.mpr (hx_lt j.1 hj_out)))) hdj)
    · simp only [negDDiag, h0, zero_mul, mul_zero, add_zero]; exact hdj
  let invNegD := Matrix.diagonal fun j ↦ (negDDiag j)⁻¹
  have hinv_pos : ∀ j, 0 < (negDDiag j)⁻¹ := fun j ↦ inv_pos.mpr (hnegDDiag_pos j)
  have hinvNegD_pd : invNegD.PosDef := by rw [Matrix.posDef_diagonal_iff]; exact hinv_pos
  have hinv_inv : invNegD⁻¹ = Matrix.diagonal negDDiag := by
    rw [diagonal_inv_of_pos hinv_pos]; ext j₁ j₂; simp [Matrix.diagonal_apply]
  have hMvz_conj : (M.mVzᵀ)ᴴ = M.mVz := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have hSchur2 := posSemidef_fromBlocks₂₂
    (weightedOutputDiag rDim α - M.mUzᵀ * M.mUz) M.mVzᵀ hinvNegD_pd
  rw [hMvz_conj, hinv_inv] at hSchur2
  rw [← hSchur2]
  exact posSemidef_gershgorinBlock M h_vw hh hγ_R hα hx_pos hx_lt hx_act hx_inact rfl
    hnegDDiag_pos

private lemma le_of_forall_pos_lt_one_add_mul {A B K : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → A + ε * K ≤ B) : A ≤ B := by
  by_contra hlt
  push Not at hlt
  have h2 : 0 < |K| + 1 := by positivity
  let ε : ℝ := min (1 / 2) ((A - B) / (2 * (|K| + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by positivity))
  have hε_lt : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_le : ε * (|K| + 1) ≤ (A - B) / 2 := by
    calc
      ε * (|K| + 1) ≤ (A - B) / (2 * (|K| + 1)) * (|K| + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) h2.le
      _ = (A - B) / 2 := by field_simp [h2.ne']
  have hK : -(|K| + 1) ≤ K := by linarith [neg_abs_le K]
  have hεK : -(ε * (|K| + 1)) ≤ ε * K := by nlinarith
  linarith [h ε hε_pos hε_lt]

/-- For every interconnection matrix triple `M` satisfying `SatisfiesInputRouting M.mVw` and
`SatisfiesOutputOrtho M.mUz`, every global gain `0 < γ_R`, and every unconstrained parameter vector
`b : Fin N → ℝ`, the weights `alphaWeight M b` and gains `etaGain M γ_R b` satisfy
`SatisfiesInterconnectionLMI M (alphaWeight M b) (etaGain M γ_R b) γ_R`. -/
theorem satisfiesInterconnectionLMI_etaGain {N : ℕ} {nDim mDim qDim rDim : Fin N → ℕ}
    (M : InterconnectionMatrices nDim mDim qDim rDim) (h_vw : SatisfiesInputRouting M.mVw)
    (h_uz : SatisfiesOutputOrtho M.mUz) {γ_R : ℝ} (hγ_R : 0 < γ_R) (b : Fin N → ℝ) :
    SatisfiesInterconnectionLMI M (alphaWeight M b) (etaGain M γ_R b) γ_R := by
  let α₀ : Fin N → ℝ := alphaWeight M b
  let γ₀ : Fin N → ℝ := etaGain M γ_R b
  let x₀ : Fin N → ℝ := fun i ↦ α₀ i * (γ₀ i) ^ 2
  let bound1 : Fin N → ℝ := fun i ↦ γ_R ^ 2 / (maxRowSumActive M.mVw M.mVz i * γ_R ^ 2 + 1)
  have hact_nn : ∀ i, 0 ≤ maxRowSumActive M.mVw M.mVz i := fun i ↦ fold_max_zero_nonneg _ _
  have hinact_nn : ∀ i, 0 ≤ maxRowSumInactive M.mVw M.mVz i := fun i ↦ fold_max_zero_nonneg _ _
  have hbound1_pos : ∀ i, 0 < bound1 i := fun i ↦
    div_pos (sq_pos_of_pos hγ_R)
      (add_pos_of_nonneg_of_pos (mul_nonneg (hact_nn i) (sq_nonneg γ_R)) zero_lt_one)
  have hbound1_le : ∀ i, bound1 i ≤ γ_R ^ 2 := fun i ↦
    div_le_self (sq_nonneg γ_R) (by linarith [mul_nonneg (hact_nn i) (sq_nonneg γ_R)])
  let cap : Fin N → ℝ := fun i ↦
    if i ∈ outConnectedNodes M.mVw then
      if maxRowSumInactive M.mVw M.mVz i = 0 then bound1 i
      else min (bound1 i) (1 / maxRowSumInactive M.mVw M.mVz i)
    else
      if maxRowSumInactive M.mVw M.mVz i = 0 then 1
      else 1 / maxRowSumInactive M.mVw M.mVz i
  have hcap_pos : ∀ i, 0 < cap i := fun i ↦ by
    by_cases hout : i ∈ outConnectedNodes M.mVw <;>
      by_cases hzero : maxRowSumInactive M.mVw M.mVz i = 0 <;>
      simp only [cap, hout, hzero, ↓reduceIte]
    · exact hbound1_pos i
    · exact lt_min (hbound1_pos i) (one_div_pos.mpr (lt_of_le_of_ne (hinact_nn i) (Ne.symm hzero)))
    · exact zero_lt_one
    · exact one_div_pos.mpr (lt_of_le_of_ne (hinact_nn i) (Ne.symm hzero))
  have hcap_act : ∀ i ∈ outConnectedNodes M.mVw, cap i ≤ bound1 i := fun i hout ↦ by
    by_cases hzero : maxRowSumInactive M.mVw M.mVz i = 0 <;>
      simp only [cap, hout, hzero, ↓reduceIte, le_refl, min_le_left]
  have hcap_inact : ∀ i, maxRowSumInactive M.mVw M.mVz i * cap i ≤ 1 := fun i ↦ by
    by_cases hout : i ∈ outConnectedNodes M.mVw <;>
      by_cases hzero : maxRowSumInactive M.mVw M.mVz i = 0 <;>
      simp only [cap, hout, hzero, ↓reduceIte]
    · norm_num
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (hinact_nn i)).trans_eq
        (mul_one_div_cancel hzero)
    · norm_num
    · exact (mul_one_div_cancel hzero).le
  have hx₀_nonneg : ∀ i, 0 ≤ x₀ i := fun i ↦ mul_nonneg (alphaWeight_nonneg M b i) (sq_nonneg _)
  have hx₀_le_cap : ∀ i, x₀ i ≤ cap i := fun i ↦ by
    rcases eq_or_lt_of_le (alphaWeight_nonneg M b i) with hα0 | hα_pos
    · have hx0 : x₀ i = 0 := by simp [x₀, α₀, ← hα0]
      rw [hx0]; exact (hcap_pos i).le
    · by_cases hout : i ∈ outConnectedNodes M.mVw <;>
        by_cases hzero : maxRowSumInactive M.mVw M.mVz i = 0 <;>
        simp only [x₀, α₀, γ₀, etaGain_def, cap, hout, hzero, ↓reduceIte]
      · rw [Real.sq_sqrt (div_nonneg (hbound1_pos i).le hα_pos.le), mul_div_cancel₀ _ hα_pos.ne']
      · have hinact : 0 < maxRowSumInactive M.mVw M.mVz i :=
          lt_of_le_of_ne (hinact_nn i) (Ne.symm hzero)
        rw [Real.sq_sqrt (div_nonneg (le_min (hbound1_pos i).le (one_div_nonneg.mpr hinact.le))
          hα_pos.le), mul_div_cancel₀ _ hα_pos.ne']
      · simp
      · have hinact : 0 < maxRowSumInactive M.mVw M.mVz i :=
          lt_of_le_of_ne (hinact_nn i) (Ne.symm hzero)
        rw [Real.sq_sqrt (one_div_nonneg.mpr (mul_nonneg hα_pos.le hinact.le))]
        field_simp [hα_pos.ne', hinact.ne']
        exact le_rfl
  rw [satisfiesInterconnectionLMI_iff_supply_le]
  intro z w_hat
  dsimp only
  let v := M.mVz *ᵥ z + M.mVw *ᵥ w_hat
  let Sv : Fin N → ℝ := fun i ↦ ∑ a : Fin (qDim i), (v ⟨i, a⟩) ^ 2
  let Sz : Fin N → ℝ := fun i ↦ ∑ b : Fin (rDim i), (z ⟨i, b⟩) ^ 2
  change (∑ i : Fin N, α₀ i * ((γ₀ i) ^ 2 * Sv i - Sz i)) ≤
    γ_R ^ 2 * (w_hat ⬝ᵥ w_hat) - (M.mUz *ᵥ z) ⬝ᵥ (M.mUz *ᵥ z)
  rw [show (∑ i : Fin N, α₀ i * ((γ₀ i) ^ 2 * Sv i - Sz i)) =
      ∑ i : Fin N, (x₀ i * Sv i - α₀ i * Sz i) from
    Finset.sum_congr rfl fun i _ ↦ by dsimp [x₀]; ring]
  refine le_of_forall_pos_lt_one_add_mul
    (K := ∑ i : Fin N, ((cap i / 2 - x₀ i) * Sv i - Sz i)) fun ε hε0 hε1 ↦ ?_
  let α_ε : Fin N → ℝ := fun i ↦ α₀ i + ε
  let x_ε : Fin N → ℝ := fun i ↦ (1 - ε) * x₀ i + ε * (cap i / 2)
  let γ_ε : Fin N → ℝ := fun i ↦ Real.sqrt (x_ε i / α_ε i)
  have hα_ε_pos : ∀ i, 0 < α_ε i := fun i ↦
    add_pos_of_nonneg_of_pos (alphaWeight_nonneg M b i) hε0
  have hx_ε_pos : ∀ i, 0 < x_ε i := fun i ↦
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hε1.le) (hx₀_nonneg i))
      (mul_pos hε0 (half_pos (hcap_pos i)))
  have hx_ε_lt_cap : ∀ i, x_ε i < cap i := fun i ↦ by
    have h1 := hx₀_le_cap i; have h2 := hcap_pos i; dsimp [x_ε]; nlinarith
  have hx_ε_eq : ∀ i, α_ε i * (γ_ε i) ^ 2 = x_ε i := fun i ↦ by
    dsimp [γ_ε]
    rw [Real.sq_sqrt (div_nonneg (hx_ε_pos i).le (hα_ε_pos i).le),
      mul_div_cancel₀ _ (hα_ε_pos i).ne']
  have hLMI_ε : SatisfiesInterconnectionLMI M α_ε γ_ε γ_R := by
    refine satisfiesInterconnectionLMI_of_strict_bounds M h_vw h_uz hγ_R ?_ ?_ ?_ ?_ ?_
    · intro i; dsimp [α_ε, α₀]; rw [alphaWeight_def]; linarith [sq_nonneg (b i)]
    · intro i; rw [hx_ε_eq]; exact hx_ε_pos i
    · intro i hout; rw [hx_ε_eq]
      exact (hx_ε_lt_cap i).trans_le ((hcap_act i hout).trans (hbound1_le i))
    · intro i hout; rw [hx_ε_eq]; exact (hx_ε_lt_cap i).le.trans (hcap_act i hout)
    · intro i; rw [hx_ε_eq]
      exact (mul_le_mul_of_nonneg_left (hx_ε_lt_cap i).le (hinact_nn i)).trans (hcap_inact i)
  have hsup_ε := (satisfiesInterconnectionLMI_iff_supply_le M α_ε γ_ε γ_R).mp hLMI_ε z w_hat
  dsimp only at hsup_ε
  have hident : (∑ i : Fin N, α_ε i * ((γ_ε i) ^ 2 * Sv i - Sz i)) =
      (∑ i : Fin N, (x₀ i * Sv i - α₀ i * Sz i)) +
        ε * ∑ i : Fin N, ((cap i / 2 - x₀ i) * Sv i - Sz i) := by
    have hterm : ∀ i : Fin N, α_ε i * ((γ_ε i) ^ 2 * Sv i - Sz i) =
        (x₀ i * Sv i - α₀ i * Sz i) + ε * ((cap i / 2 - x₀ i) * Sv i - Sz i) := fun i ↦ by
      calc
        α_ε i * ((γ_ε i) ^ 2 * Sv i - Sz i) =
            (α_ε i * (γ_ε i) ^ 2) * Sv i - α_ε i * Sz i := by ring
        _ = x_ε i * Sv i - α_ε i * Sz i := by rw [hx_ε_eq]
        _ = (x₀ i * Sv i - α₀ i * Sz i) + ε * ((cap i / 2 - x₀ i) * Sv i - Sz i) := by
          dsimp [x_ε, α_ε]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

end MainLMIProof

/-! ### Counterexamples for statement discrepancies in Section III.B and Appendix A -/

section Counterexamples

/-- Concrete `N = 2` counterexample (`nDim = ![1, 1]`, `mDim = ![1, 2]`, `qDim = ![2, 1]`,
`rDim = ![1, 2]`, `nDim ≤ qDim`, `mDim ≤ rDim`, `∑ mDim = ∑ qDim = 3`, `γ_R = 1`, `b = 0`)
satisfying `SatisfiesInputRouting` and `SatisfiesOutputOrtho`, in which partitioning the flat row
indices `{0, 1, 2}` by control-output blocks `mDim` ($\mathcal{A}_{u_i}$) instead of sub-operator
input blocks `qDim` ($\mathcal{A}_{v_i}$) violates `SatisfiesInterconnectionLMI`, whereas `etaGain`
satisfies `SatisfiesInterconnectionLMI`. -/
theorem errata_lmi_fails_u_index_partition :
    let nDim : Fin 2 → ℕ := ![1, 1]
    let mDim : Fin 2 → ℕ := ![1, 2]
    let qDim : Fin 2 → ℕ := ![2, 1]
    let rDim : Fin 2 → ℕ := ![1, 2]
    let M : InterconnectionMatrices nDim mDim qDim rDim :=
      { mVz := Matrix.of fun p q ↦
          if q.1 = 0 ∧ q.2.1 = 0 then
            if p.1 = 0 ∧ p.2.1 = 0 then 1 else if p.1 = 0 ∧ p.2.1 = 1 then 10 else 0
          else 0
        mVw := Matrix.of fun p ℓ ↦
          if ℓ.1 = 0 then
            if p.1 = 0 ∧ p.2.1 = 1 then 1 else 0
          else
            if p.1 = 1 ∧ p.2.1 = 0 then 1 else 0
        mUz := 1 }
    let uSubOpIndices : Fin 2 → Finset (Σ k : Fin 2, Fin (qDim k)) := fun i ↦
      Finset.univ.filter fun p ↦ ((blockFinEquiv mDim).symm (blockFinEquiv qDim p)).1 = i
    let uActive : Fin 2 → Finset (Σ k : Fin 2, Fin (qDim k)) := fun i ↦
      (uSubOpIndices i).filter fun k ↦ (M.mVw *ᵥ 1) k = 1
    let uInactive : Fin 2 → Finset (Σ k : Fin 2, Fin (qDim k)) := fun i ↦
      (uSubOpIndices i).filter fun k ↦ (M.mVw *ᵥ 1) k = 0
    let γ_u : Fin 2 → ℝ := fun i ↦
      if (uActive i).Nonempty then
        let bound1 := (1 : ℝ) ^ 2 /
          (((uActive i).fold max 0 fun j ↦ ∑ k, |M.mVz j k|) * (1 : ℝ) ^ 2 + 1)
        let rinact := (uInactive i).fold max 0 fun j ↦ ∑ k, |M.mVz j k|
        if rinact = 0 then Real.sqrt (bound1 / alphaWeight M 0 i)
        else Real.sqrt (min bound1 (1 / rinact) / alphaWeight M 0 i)
      else
        Real.sqrt (1 / (alphaWeight M 0 i *
          ((uInactive i).fold max 0 fun j ↦ ∑ k, |M.mVz j k|)))
    (∀ i, nDim i ≤ qDim i) ∧
      (∀ i, mDim i ≤ rDim i) ∧
      ∑ i, mDim i = 3 ∧
      ∑ i, qDim i = 3 ∧
      SatisfiesInputRouting M.mVw ∧
      SatisfiesOutputOrtho M.mUz ∧
      ¬ SatisfiesInterconnectionLMI M (alphaWeight M 0) γ_u 1 ∧
      SatisfiesInterconnectionLMI M (alphaWeight M 0) (etaGain M 1 0) 1 := by
  intro nDim mDim qDim rDim M uSubOpIndices uActive uInactive γ_u
  let v00 : Σ k : Fin 2, Fin (qDim k) := ⟨0, ⟨0, by decide⟩⟩
  let v01 : Σ k : Fin 2, Fin (qDim k) := ⟨0, ⟨1, by decide⟩⟩
  let v10 : Σ k : Fin 2, Fin (qDim k) := ⟨1, ⟨0, by decide⟩⟩
  let z00 : Σ k : Fin 2, Fin (rDim k) := ⟨0, ⟨0, by decide⟩⟩
  let z10 : Σ k : Fin 2, Fin (rDim k) := ⟨1, ⟨0, by decide⟩⟩
  let z11 : Σ k : Fin 2, Fin (rDim k) := ⟨1, ⟨1, by decide⟩⟩
  let w0 : Σ k : Fin 2, Fin (nDim k) := ⟨0, ⟨0, by decide⟩⟩
  let w1 : Σ k : Fin 2, Fin (nDim k) := ⟨1, ⟨0, by decide⟩⟩
  have sum_q : ∀ f : (Σ k : Fin 2, Fin (qDim k)) → ℝ, (∑ p, f p) = f v00 + f v01 + f v10 := by
    intro f; rw [Fintype.sum_sigma, Fin.sum_univ_two]
    have h0 : (∑ a : Fin (qDim 0), f ⟨0, a⟩) = f v00 + f v01 := Fin.sum_univ_two fun a ↦ f ⟨0, a⟩
    have h1 : (∑ a : Fin (qDim 1), f ⟨1, a⟩) = f v10 := Fin.sum_univ_one fun a ↦ f ⟨1, a⟩
    rw [h0, h1, add_assoc]
  have sum_r : ∀ f : (Σ k : Fin 2, Fin (rDim k)) → ℝ, (∑ q, f q) = f z00 + f z10 + f z11 := by
    intro f; rw [Fintype.sum_sigma, Fin.sum_univ_two]
    have h0 : (∑ b : Fin (rDim 0), f ⟨0, b⟩) = f z00 := Fin.sum_univ_one fun b ↦ f ⟨0, b⟩
    have h1 : (∑ b : Fin (rDim 1), f ⟨1, b⟩) = f z10 + f z11 := Fin.sum_univ_two fun b ↦ f ⟨1, b⟩
    rw [h0, h1, add_assoc]
  have sum_n : ∀ f : (Σ k : Fin 2, Fin (nDim k)) → ℝ, (∑ ℓ, f ℓ) = f w0 + f w1 := by
    intro f; rw [Fintype.sum_sigma, Fin.sum_univ_two]
    have h0 : (∑ a : Fin (nDim 0), f ⟨0, a⟩) = f w0 := Fin.sum_univ_one fun a ↦ f ⟨0, a⟩
    have h1 : (∑ a : Fin (nDim 1), f ⟨1, a⟩) = f w1 := Fin.sum_univ_one fun a ↦ f ⟨1, a⟩
    rw [h0, h1]
  have h_vw : SatisfiesInputRouting M.mVw := by
    rw [satisfiesInputRouting_iff_exists_embedding]
    let ιFun : (Σ i : Fin 2, Fin (nDim i)) → (Σ i : Fin 2, Fin (qDim i)) := fun ℓ ↦
      if ℓ.1 = 0 then v01 else v10
    have hι_inj : Function.Injective ιFun := by
      rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h
      by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0
      · subst h1 h2
        exact congr_arg (Sigma.mk 0)
          (Fin.ext (by have := a₁.2; have := a₂.2; simp [nDim] at *; omega))
      · exfalso; have := congr_arg Sigma.fst h; simp [ιFun, h1, h2, v01, v10] at this
      · exfalso; have := congr_arg Sigma.fst h; simp [ιFun, h1, h2, v01, v10] at this
      · have hi1 : i₁ = 1 := by omega
        have hi2 : i₂ = 1 := by omega
        subst hi1 hi2
        exact congr_arg (Sigma.mk 1)
          (Fin.ext (by have := a₁.2; have := a₂.2; simp [nDim] at *; omega))
    refine ⟨⟨ιFun, hι_inj⟩, fun p ℓ ↦ ?_⟩
    by_cases hp : p = ιFun ℓ
    · subst hp; by_cases hℓ : ℓ.1 = 0 <;> simp [M, ιFun, hℓ, v01, v10]
    · simp only [Function.Embedding.coeFn_mk, hp, ↓reduceIte, M, Matrix.of_apply]
      by_cases hℓ : ℓ.1 = 0
      · simp only [hℓ, ↓reduceIte]
        split_ifs with hc
        · exfalso; apply hp; rcases p with ⟨ip, ap⟩; rcases hc with ⟨rfl, hap⟩
          simp only [ιFun, hℓ, ↓reduceIte, v01]; exact congr_arg (Sigma.mk 0) (Fin.ext hap)
        · rfl
      · simp only [hℓ, ↓reduceIte]
        split_ifs with hc
        · exfalso; apply hp; rcases p with ⟨ip, ap⟩; rcases hc with ⟨rfl, hap⟩
          simp only [ιFun, hℓ, ↓reduceIte, v10]; exact congr_arg (Sigma.mk 1) (Fin.ext hap)
        · rfl
  have h_uz : SatisfiesOutputOrtho M.mUz := (satisfiesOutputOrtho_one rDim).2
  refine ⟨by decide, by decide, by decide, by decide, h_vw, h_uz, ?_,
    satisfiesInterconnectionLMI_etaGain M h_vw h_uz zero_lt_one 0⟩
  have hMvw1_00 : (M.mVw *ᵥ 1) v00 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, sum_n]; simp [M, v00, w0, w1]
  have huSub0 : uSubOpIndices 0 = {v00} := by
    ext ⟨ip, ap⟩
    simp only [uSubOpIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have hval := congr_arg Fin.val
        (Equiv.apply_symm_apply (blockFinEquiv mDim) (blockFinEquiv qDim ⟨ip, ap⟩))
      rcases u : (blockFinEquiv mDim).symm (blockFinEquiv qDim ⟨ip, ap⟩) with ⟨iu, au⟩
      rw [u] at h hval
      dsimp at h; subst h
      have hau : au.1 = 0 := by have := au.2; simp [mDim] at this; omega
      rw [val_blockFinEquiv_apply, val_blockFinEquiv_apply] at hval
      fin_cases ip <;> fin_cases ap <;> simp [mDim, qDim, hau, v00] at hval ⊢
    · intro hp; rw [hp]
      have h0 : blockFinEquiv qDim v00 = blockFinEquiv mDim ⟨0, ⟨0, by decide⟩⟩ := by
        ext; simp [v00, val_blockFinEquiv_apply]
      rw [h0, Equiv.symm_apply_apply]
  have huAct0 : uActive 0 = ∅ := by
    ext p; simp only [uActive, Finset.mem_filter, huSub0, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro rfl; rw [hMvw1_00]; norm_num
  have huInact0 : uInactive 0 = {v00} := by
    ext p; simp only [uInactive, Finset.mem_filter, huSub0, Finset.mem_singleton,
      and_iff_left_iff_imp]
    rintro rfl; exact hMvw1_00
  have hrow00 : (∑ k : Σ i : Fin 2, Fin (rDim i), |M.mVz v00 k|) = 1 := by
    rw [sum_r]; simp [M, v00, z00, z10, z11]
  have hα0 : alphaWeight M 0 0 = 12 := by
    have hsubz0 : subOpOutputIndices rDim 0 = {z00} := by
      ext ⟨ik, ak⟩; simp only [mem_subOpOutputIndices, Finset.mem_singleton]
      fin_cases ik
      · fin_cases ak; simp [z00]
      · constructor
        · intro h; cases h
        · intro h; cases congr_arg Sigma.fst h
    have hmaxOut : maxOutputDiag M.mUz 0 = 1 := by
      rw [maxOutputDiag_def, hsubz0, Finset.fold_singleton]; simp [M]
    have hcol00 : (∑ k : Σ i : Fin 2, Fin (qDim i), |M.mVz k z00|) = 11 := by
      rw [sum_q]; simp [M, v00, v01, v10, z00]; norm_num
    have hmaxCol : maxColSumZ M.mVz 0 = 11 := by
      rw [maxColSumZ_def, hsubz0, Finset.fold_singleton, hcol00]; norm_num
    rw [alphaWeight_def, hmaxOut, hmaxCol]; norm_num
  have hγu0_sq : (γ_u 0) ^ 2 = 1 / 12 := by
    have hnot : ¬ (uActive 0).Nonempty := by simp [huAct0]
    have hfold : ((uInactive 0).fold max 0 fun j ↦ ∑ k, |M.mVz j k|) = 1 := by
      rw [huInact0, Finset.fold_singleton, hrow00]; norm_num
    simp only [γ_u, hnot, ↓reduceIte, hfold, hα0, mul_one]
    exact Real.sq_sqrt (by positivity)
  intro hLMI
  let zTest : (Σ i : Fin 2, Fin (rDim i)) → ℝ := fun q ↦ if q = z00 then 1 else 0
  have hsup := (satisfiesInterconnectionLMI_iff_supply_le M (alphaWeight M 0) γ_u 1).mp hLMI
    zTest 0
  dsimp only at hsup
  have hz_ne10 : z10 ≠ z00 := by decide
  have hz_ne11 : z11 ≠ z00 := by decide
  let vTest := M.mVz *ᵥ zTest + M.mVw *ᵥ 0
  have hv00 : vTest v00 = 1 := by
    simp only [vTest, Matrix.mulVec_zero, add_zero, Matrix.mulVec, dotProduct, sum_r]
    simp [M, zTest, v00, z00, hz_ne10, hz_ne11]
  have hv01 : vTest v01 = 10 := by
    simp only [vTest, Matrix.mulVec_zero, add_zero, Matrix.mulVec, dotProduct, sum_r]
    simp [M, zTest, v01, z00, hz_ne10, hz_ne11]
  have hv10 : vTest v10 = 0 := by
    simp only [vTest, Matrix.mulVec_zero, add_zero, Matrix.mulVec, dotProduct, sum_r]
    simp [M, zTest, v10, z00, hz_ne10, hz_ne11]
  have hu_dot : (M.mUz *ᵥ zTest) ⬝ᵥ (M.mUz *ᵥ zTest) = 1 := by
    have huz : M.mUz = 1 := rfl
    rw [huz, Matrix.one_mulVec, dotProduct, sum_r]; simp [zTest, hz_ne10, hz_ne11]
  have hSv0 : (∑ a : Fin (qDim 0), (vTest ⟨0, a⟩) ^ 2) = 101 := by
    rw [show (∑ a : Fin (qDim 0), (vTest ⟨0, a⟩) ^ 2) = (vTest v00) ^ 2 + (vTest v01) ^ 2 from
      Fin.sum_univ_two fun a ↦ (vTest ⟨0, a⟩) ^ 2, hv00, hv01]; norm_num
  have hSv1 : (∑ a : Fin (qDim 1), (vTest ⟨1, a⟩) ^ 2) = 0 := by
    rw [show (∑ a : Fin (qDim 1), (vTest ⟨1, a⟩) ^ 2) = (vTest v10) ^ 2 from
      Fin.sum_univ_one fun a ↦ (vTest ⟨1, a⟩) ^ 2, hv10]; norm_num
  have hSz0 : (∑ b : Fin (rDim 0), (zTest ⟨0, b⟩) ^ 2) = 1 := by
    rw [show (∑ b : Fin (rDim 0), (zTest ⟨0, b⟩) ^ 2) = (zTest z00) ^ 2 from
      Fin.sum_univ_one fun b ↦ (zTest ⟨0, b⟩) ^ 2]; simp [zTest]
  have hSz1 : (∑ b : Fin (rDim 1), (zTest ⟨1, b⟩) ^ 2) = 0 := by
    rw [show (∑ b : Fin (rDim 1), (zTest ⟨1, b⟩) ^ 2) = (zTest z10) ^ 2 + (zTest z11) ^ 2 from
      Fin.sum_univ_two fun b ↦ (zTest ⟨1, b⟩) ^ 2]; simp [zTest, hz_ne10, hz_ne11]
  rw [Fin.sum_univ_two, hSv0, hSv1, hSz0, hSz1, hu_dot, zero_dotProduct, hα0, hγu0_sq] at hsup
  norm_num at hsup

/-- Concrete `N = 1` counterexample (`nDim = ![1]`, `mDim = ![1]`, `qDim = ![1]`, `rDim = ![2]`,
`mVz = 0`, `mVw = 1`, and `mUz` having single row `[0, 2]` so $M_{uz}^\top M_{uz} =
\mathrm{diag}(0, 4)$, `γ_R = 1`, `b = 0`) satisfying `SatisfiesInputRouting` and
`SatisfiesOutputOrtho`, in which replacing `maxOutputDiag` in $\alpha^{[0]}$ either by constant `1`
or by entry $h_0 = 0$ violates `SatisfiesInterconnectionLMI` for every gain vector `γ`, whereas
`alphaWeight` and `etaGain` satisfy `SatisfiesInterconnectionLMI`. -/
theorem errata_lmi_fails_unmaximized_h :
    let nDim : Fin 1 → ℕ := ![1]
    let mDim : Fin 1 → ℕ := ![1]
    let qDim : Fin 1 → ℕ := ![1]
    let rDim : Fin 1 → ℕ := ![2]
    let M : InterconnectionMatrices nDim mDim qDim rDim :=
      { mVz := 0
        mVw := 1
        mUz := Matrix.of fun _ q ↦ if q.2.1 = 0 then 0 else 2 }
    let z0 : Σ i : Fin 1, Fin (rDim i) := ⟨0, ⟨0, by decide⟩⟩
    (∀ i, nDim i ≤ qDim i) ∧
      (∀ i, mDim i ≤ rDim i) ∧
      SatisfiesInputRouting M.mVw ∧
      M.mUzᵀ * M.mUz = Matrix.diagonal (fun q ↦ if q.2.1 = 0 then 0 else 4) ∧
      SatisfiesOutputOrtho M.mUz ∧
      (∀ γ : Fin 1 → ℝ,
        ¬ SatisfiesInterconnectionLMI M (fun i ↦ 1 + maxColSumZ M.mVz i + (0 : ℝ) ^ 2) γ 1) ∧
      (∀ γ : Fin 1 → ℝ,
        ¬ SatisfiesInterconnectionLMI M
          (fun i ↦ (M.mUzᵀ * M.mUz) z0 z0 + maxColSumZ M.mVz i + (0 : ℝ) ^ 2) γ 1) ∧
      SatisfiesInterconnectionLMI M (alphaWeight M 0) (etaGain M 1 0) 1 := by
  intro nDim mDim qDim rDim M z0
  let z1 : Σ i : Fin 1, Fin (rDim i) := ⟨0, ⟨1, by decide⟩⟩
  let u0 : Σ i : Fin 1, Fin (mDim i) := ⟨0, ⟨0, by decide⟩⟩
  let v0 : Σ i : Fin 1, Fin (qDim i) := ⟨0, ⟨0, by decide⟩⟩
  have sum_m : ∀ f : (Σ k : Fin 1, Fin (mDim k)) → ℝ, (∑ p, f p) = f u0 := by
    intro f; rw [Fintype.sum_sigma, Fin.sum_univ_one]
    exact Fin.sum_univ_one fun a ↦ f ⟨0, a⟩
  have sum_r : ∀ f : (Σ k : Fin 1, Fin (rDim k)) → ℝ, (∑ q, f q) = f z0 + f z1 := by
    intro f; rw [Fintype.sum_sigma, Fin.sum_univ_one]
    exact Fin.sum_univ_two fun b ↦ f ⟨0, b⟩
  have h_vw : SatisfiesInputRouting M.mVw := satisfiesInputRouting_one qDim
  have hH : M.mUzᵀ * M.mUz = Matrix.diagonal (fun q ↦ if q.2.1 = 0 then 0 else 4) := by
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    rw [Matrix.mul_apply, sum_m, Matrix.diagonal_apply]
    fin_cases i₁; fin_cases i₂
    fin_cases b₁ <;> fin_cases b₂ <;> simp [M, u0, Fin.ext_iff]; norm_num
  have h_uz : SatisfiesOutputOrtho M.mUz := ⟨_, hH⟩
  have hcol0 : maxColSumZ M.mVz 0 = 0 := by
    rw [maxColSumZ_def]
    exact le_antisymm ((Finset.fold_max_le 0).2 ⟨le_rfl, fun j _ ↦ by simp [M]⟩)
      (fold_max_zero_nonneg _ _)
  have hfail_lt4 : ∀ (α : Fin 1 → ℝ), α 0 < 4 → ∀ (γ : Fin 1 → ℝ),
      ¬ SatisfiesInterconnectionLMI M α γ 1 := by
    intro α hα4 γ hLMI
    let z : (Σ i : Fin 1, Fin (rDim i)) → ℝ := fun q ↦ if q.2.1 = 0 then 0 else 1
    have hsup := (satisfiesInterconnectionLMI_iff_supply_le M α γ 1).mp hLMI z 0
    dsimp only at hsup
    have hu : (M.mUz *ᵥ z) u0 = 2 := by
      simp only [Matrix.mulVec, dotProduct, sum_r]; simp [M, z, u0, z0, z1]
    have hu_dot : (M.mUz *ᵥ z) ⬝ᵥ (M.mUz *ᵥ z) = 4 := by
      simp only [dotProduct, sum_m, hu]; norm_num
    have hSz : (∑ b : Fin (rDim 0), (z ⟨0, b⟩) ^ 2) = 1 := by
      rw [show (∑ b : Fin (rDim 0), (z ⟨0, b⟩) ^ 2) = (z z0) ^ 2 + (z z1) ^ 2 from
        Fin.sum_univ_two fun b ↦ (z ⟨0, b⟩) ^ 2]
      simp [z, z0, z1]
    have hSv : (∑ a : Fin (qDim 0), ((M.mVz *ᵥ z + M.mVw *ᵥ 0) ⟨0, a⟩) ^ 2) = 0 := by
      rw [show (∑ a : Fin (qDim 0), ((M.mVz *ᵥ z + M.mVw *ᵥ 0) ⟨0, a⟩) ^ 2) =
          ((M.mVz *ᵥ z + M.mVw *ᵥ 0) v0) ^ 2 from
        Fin.sum_univ_one fun a ↦ ((M.mVz *ᵥ z + M.mVw *ᵥ 0) ⟨0, a⟩) ^ 2]
      simp [M]
    rw [Fin.sum_univ_one, hSv, hSz, hu_dot, zero_dotProduct] at hsup
    linarith
  refine ⟨by decide, by decide, h_vw, hH, h_uz, ?_, ?_,
    satisfiesInterconnectionLMI_etaGain M h_vw h_uz zero_lt_one 0⟩
  · intro γ; apply hfail_lt4; rw [hcol0]; norm_num
  · intro γ; apply hfail_lt4; rw [hH, hcol0]; simp [z0]

end Counterexamples

end Papers.arxiv_2404_02820
