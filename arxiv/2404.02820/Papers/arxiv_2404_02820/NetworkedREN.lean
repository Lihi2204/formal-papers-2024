module

/- Source paper attribution (adapted work):
   Adapted from: Danilo Saccani, Leonardo Massai, Luca Furieri, and Giancarlo Ferrari-Trecate,
   "Optimal distributed control with stability guarantees by training a network of neural
   closed-loop maps", arXiv:2404.02820v1, https://arxiv.org/abs/2404.02820v1.
   Copyright (c) 2024 Danilo Saccani, Leonardo Massai, Luca Furieri, and Giancarlo
   Ferrari-Trecate, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2404_02820.DistributedSystem
public import Papers.arxiv_2404_02820.EquilibriumNetwork
public import Papers.arxiv_2404_02820.InterconnectionLMI
public import Papers.arxiv_2404_02820.NetworkedController

/-!
# Free Parametrization of Networked Recurrent Equilibrium Networks

This module formalizes the unconstrained (free) parametrization of distributed
$\mathcal{L}_2$-stable networked Recurrent Equilibrium Network (REN) operators
$\mathcal{R}[\theta, \gamma_R]$ and their closed-loop Neural System Level Synthesis (Neur-SLS)
stability guarantees from Danilo Saccani, Leonardo Massai, Luca Furieri, and Giancarlo
Ferrari-Trecate, *Optimal distributed control with stability guarantees by training a network of
neural closed-loop maps* (`arXiv:2404.02820v1`), proved under standard Lean axioms.

Specifically, we establish three main components:

1. **Stacked block-diagonal REN matrices and unconditional feedthrough well-posedness**:
   assembling $N$ local free-parametrized RENs with local $\mathcal{L}_2$-gains
   $\gamma^{[i]} = \eta(b^{[i]})$ and weights $\alpha^{[i]}$ over an interconnection $M$, we prove
   that $I - M_{vz} \mathrm{blkdiag}(D_{22}^{[i]})$ is unconditionally invertible for all free
   parameters $(\theta, b)$ (`Papers.arxiv_2404_02820.isUnit_one_sub_mVz_mul_networkedREND22`).
2. **Global coupled neuron equilibrium existence and uniqueness**:
   eliminating the algebraic feedthrough loop reduces the coupled $N$-subsystem implicit step
   system to a single network equilibrium equation whose positive diagonal multiplier matrix
   satisfies strict monotonicity for all $(\theta, b)$, yielding a unique coupled equilibrium triple
   $(\nu_t, v_t, z_t)$ at every step (`Papers.arxiv_2404_02820.existsUnique_networkedREN_step`).
3. **Interconnection realization, composite storage, finite $\mathcal{L}_2$-gain, and closed-loop
   stability**: constructing the causal sequence operator `Papers.arxiv_2404_02820.networkedRENOp`
   from $\xi_{-1}^{[i]} = 0$, we prove that it forms an interconnection realization
   (`Papers.arxiv_2404_02820.IsInterconnectionRealization`) of the local state-space sub-operators
   `Papers.arxiv_2404_02820.renFreeSubOp`
   (`Papers.arxiv_2404_02820.isInterconnectionRealization_networkedRENOp`), identify
   `Papers.arxiv_2404_02820.networkedRENStorage` with
   `Papers.arxiv_2404_02820.compositeStorage`
   (`Papers.arxiv_2404_02820.networkedRENStorage_eq_compositeStorage`), and derive global weighted
   storage dissipation (`Papers.arxiv_2404_02820.networkedRENStorage_step_le`), the unconstrained
   networked $\mathcal{L}_2$-stability guarantee
   (`Papers.arxiv_2404_02820.thm_freeParam_networkedREN`), and end-to-end closed-loop
   $\mathcal{L}_2$-stability under Neur-SLS feedback
   (`Papers.arxiv_2404_02820.thm_closedLoop_l2Stable_networkedREN`).

## Main declarations

- **Stacked block-diagonal REN matrices**: `Papers.arxiv_2404_02820.networkedRENA1`,
  `Papers.arxiv_2404_02820.networkedRENB1`, `Papers.arxiv_2404_02820.networkedRENB2`,
  `Papers.arxiv_2404_02820.networkedRENC1`, `Papers.arxiv_2404_02820.networkedREND11`,
  `Papers.arxiv_2404_02820.networkedREND12`, `Papers.arxiv_2404_02820.networkedRENC2`,
  `Papers.arxiv_2404_02820.networkedREND21`, `Papers.arxiv_2404_02820.networkedREND22`.
- **Unconditional well-posedness of coupled RENs**:
  `Papers.arxiv_2404_02820.networkedRENLoopMatrix`,
  `Papers.arxiv_2404_02820.isUnit_one_sub_mVz_mul_networkedREND22`,
  `Papers.arxiv_2404_02820.networkedRENNeuronMatrix`,
  `Papers.arxiv_2404_02820.networkedRENLambdaVec`,
  `Papers.arxiv_2404_02820.networkedRENNeuronMatrix_wellPosed_posDef`,
  `Papers.arxiv_2404_02820.existsUnique_networkedREN_step`.
- **Networked REN trajectories, interconnection realization, and stability theorems**:
  `Papers.arxiv_2404_02820.networkedRENStateTraj`,
  `Papers.arxiv_2404_02820.networkedRENNeuronTraj`,
  `Papers.arxiv_2404_02820.networkedRENLocalInputTraj`,
  `Papers.arxiv_2404_02820.networkedRENLocalOutputTraj`, `Papers.arxiv_2404_02820.networkedRENOp`,
  `Papers.arxiv_2404_02820.isCausalOp_networkedRENOp`,
  `Papers.arxiv_2404_02820.networkedREN_interconnection_eq`,
  `Papers.arxiv_2404_02820.networkedREN_local_recurrence`,
  `Papers.arxiv_2404_02820.sliceVec_networkedRENLocalOutputTraj_eq_eval`,
  `Papers.arxiv_2404_02820.isInterconnectionRealization_networkedRENOp`,
  `Papers.arxiv_2404_02820.networkedRENStorage`,
  `Papers.arxiv_2404_02820.networkedRENStorage_eq_compositeStorage`,
  `Papers.arxiv_2404_02820.networkedRENStorage_step_le`,
  `Papers.arxiv_2404_02820.thm_freeParam_networkedREN`,
  `Papers.arxiv_2404_02820.l2SeqNorm_networkedRENOp_le`,
  `Papers.arxiv_2404_02820.thm_closedLoop_l2Stable_networkedREN`.

## Source correspondence

- `Main_v1.tex` (`arXiv:2404.02820v1`):
  - Section III.A, interconnection `\eqref{eq:interconnUE}`, global storage dissipation
    `\eqref{eq:dissipativityInterconnection}`, and Proposition 1 (`\label{propstab}`,
    lines 355–465): `Papers.arxiv_2404_02820.networkedREN_interconnection_eq`,
    `Papers.arxiv_2404_02820.isInterconnectionRealization_networkedRENOp`,
    `Papers.arxiv_2404_02820.networkedRENStorage`,
    `Papers.arxiv_2404_02820.networkedRENStorage_eq_compositeStorage`,
    `Papers.arxiv_2404_02820.networkedRENStorage_step_le`,
    `Papers.arxiv_2404_02820.thm_closedLoop_l2Stable_networkedREN`.
  - Section III.B, interconnected local REN dynamics `\eqref{eq:singleREN}` (lines 632–651),
    Assumption 2 (`\label{ass2}`), and Theorem 1 (`\label{thm:param}`, `\eqref{eq:paramthm}`,
    `\eqref{eq:pesithm}`, lines 698–718) together with Appendix A (`\label{appendix}`,
    lines 858–949): `networkedRENA1`–`networkedREND22`,
    `Papers.arxiv_2404_02820.isUnit_one_sub_mVz_mul_networkedREND22`,
    `Papers.arxiv_2404_02820.existsUnique_networkedREN_step`,
    `Papers.arxiv_2404_02820.networkedRENOp`,
    `Papers.arxiv_2404_02820.sliceVec_networkedRENLocalOutputTraj_eq_eval`,
    `Papers.arxiv_2404_02820.thm_freeParam_networkedREN`,
    `Papers.arxiv_2404_02820.l2SeqNorm_networkedRENOp_le`.
-/

@[expose] public section

namespace Papers.arxiv_2404_02820

open scoped BigOperators Matrix

/-! ### 1. Stacked Block-Diagonal REN Weight Matrices -/

section BlockMatrices

variable {N : ℕ} {nDim mDim qDim rDim cDim sDim : Fin N → ℕ}

private lemma blockDiagonal'_mulVec_apply {d₁ d₂ : Fin N → ℕ}
    (B : ∀ i : Fin N, Matrix (Fin (d₁ i)) (Fin (d₂ i)) ℝ)
    (x : (Σ i : Fin N, Fin (d₂ i)) → ℝ) (i : Fin N) (k : Fin (d₁ i)) :
    (Matrix.blockDiagonal' B *ᵥ x) ⟨i, k⟩ = (B i *ᵥ fun l ↦ x ⟨i, l⟩) k := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single i]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · intro j hj
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne B k l hj.symm, zero_mul]

private lemma sliceVec_ofLp {d : Fin N → ℕ}
    (x : EuclideanSpace ℝ (Σ i : Fin N, Fin (d i))) (i : Fin N) :
    (sliceVec x i).ofLp = fun k ↦ x.ofLp ⟨i, k⟩ := by
  rw [sliceVec_def]

private lemma dotProduct_transpose_mulVec_local {S T : Type*} [Fintype S] [Fintype T]
    (A : Matrix T S ℝ) (x : T → ℝ) (y : S → ℝ) : x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

private lemma dotProduct_transpose_self_local {S : Type*} [Fintype S]
    (A : Matrix S S ℝ) (x : S → ℝ) : x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_transpose_mulVec_local, Matrix.transpose_transpose, dotProduct_comm]

private lemma euclidean_norm_sq_eq_dot_local {S : Type*} [Fintype S] (v : EuclideanSpace ℝ S) :
    ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ sq (v.ofLp i)

private lemma etaGain_nonneg (M : InterconnectionMatrices nDim mDim qDim rDim)
    (γ_R : ℝ) (b : Fin N → ℝ) (i : Fin N) : 0 ≤ etaGain M γ_R b i := by
  rw [etaGain_def]
  split_ifs <;> exact Real.sqrt_nonneg _

private lemma alphaWeight_pos_of_etaGain_pos {M : InterconnectionMatrices nDim mDim qDim rDim}
    {γ_R : ℝ} {b : Fin N → ℝ} {i : Fin N} (hγ : 0 < etaGain M γ_R b i) :
    0 < alphaWeight M b i := by
  refine lt_of_le_of_ne (alphaWeight_nonneg M b i) fun h0 ↦ ?_
  have hγ0 : etaGain M γ_R b i = 0 := by
    rw [etaGain_def, ← h0]
    split_ifs <;> simp
  exact hγ.ne' hγ0

section MatrixDefs

variable (M : InterconnectionMatrices nDim mDim qDim rDim) (γ_R : ℝ)
  (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
  (b : Fin N → ℝ)

/-- Stacked block-diagonal state-transition matrix $\mathrm{blkdiag}_{i}(A_1^{[i]})$ of a
free-parametrized networked REN. -/
noncomputable def networkedRENA1 :
    Matrix (Σ i : Fin N, Fin (cDim i)) (Σ i : Fin N, Fin (cDim i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (renFreeWeights (θ i) (etaGain M γ_R b i)).A₁

/-- Stacked block-diagonal neuron-to-state matrix $\mathrm{blkdiag}_{i}(B_1^{[i]})$ of a
free-parametrized networked REN. -/
noncomputable def networkedRENB1 :
    Matrix (Σ i : Fin N, Fin (cDim i)) (Σ i : Fin N, Fin (sDim i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (renFreeWeights (θ i) (etaGain M γ_R b i)).B₁

/-- Stacked block-diagonal input-to-state matrix $\mathrm{blkdiag}_{i}(B_2^{[i]})$ of a
free-parametrized networked REN. -/
noncomputable def networkedRENB2 :
    Matrix (Σ i : Fin N, Fin (cDim i)) (Σ i : Fin N, Fin (qDim i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (renFreeWeights (θ i) (etaGain M γ_R b i)).B₂

/-- Stacked block-diagonal state-to-neuron matrix $\mathrm{blkdiag}_{i}(C_1^{[i]})$ of a
free-parametrized networked REN. -/
noncomputable def networkedRENC1 :
    Matrix (Σ i : Fin N, Fin (sDim i)) (Σ i : Fin N, Fin (cDim i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (renFreeWeights (θ i) (etaGain M γ_R b i)).C₁

/-- Stacked block-diagonal neuron-to-neuron matrix $\mathrm{blkdiag}_{i}(D_{11}^{[i]})$ of a
free-parametrized networked REN. -/
noncomputable def networkedREND11 :
    Matrix (Σ i : Fin N, Fin (sDim i)) (Σ i : Fin N, Fin (sDim i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (renFreeWeights (θ i) (etaGain M γ_R b i)).D₁₁

/-- Stacked block-diagonal input-to-neuron matrix $\mathrm{blkdiag}_{i}(D_{12}^{[i]})$ of a
free-parametrized networked REN. -/
noncomputable def networkedREND12 :
    Matrix (Σ i : Fin N, Fin (sDim i)) (Σ i : Fin N, Fin (qDim i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (renFreeWeights (θ i) (etaGain M γ_R b i)).D₁₂

/-- Stacked block-diagonal state-to-output matrix $\mathrm{blkdiag}_{i}(C_2^{[i]})$ of a
free-parametrized networked REN. -/
noncomputable def networkedRENC2 :
    Matrix (Σ i : Fin N, Fin (rDim i)) (Σ i : Fin N, Fin (cDim i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (renFreeWeights (θ i) (etaGain M γ_R b i)).C₂

/-- Stacked block-diagonal neuron-to-output matrix $\mathrm{blkdiag}_{i}(D_{21}^{[i]})$ of a
free-parametrized networked REN. -/
noncomputable def networkedREND21 :
    Matrix (Σ i : Fin N, Fin (rDim i)) (Σ i : Fin N, Fin (sDim i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (renFreeWeights (θ i) (etaGain M γ_R b i)).D₂₁

/-- Stacked block-diagonal direct feedthrough matrix $\mathrm{blkdiag}_{i}(D_{22}^{[i]})$ of a
free-parametrized networked REN. -/
noncomputable def networkedREND22 :
    Matrix (Σ i : Fin N, Fin (rDim i)) (Σ i : Fin N, Fin (qDim i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (renFreeWeights (θ i) (etaGain M γ_R b i)).D₂₂

theorem networkedRENA1_def : networkedRENA1 M γ_R θ b =
    Matrix.blockDiagonal' fun i ↦ (renFreeWeights (θ i) (etaGain M γ_R b i)).A₁ := rfl

theorem networkedRENB1_def : networkedRENB1 M γ_R θ b =
    Matrix.blockDiagonal' fun i ↦ (renFreeWeights (θ i) (etaGain M γ_R b i)).B₁ := rfl

theorem networkedRENB2_def : networkedRENB2 M γ_R θ b =
    Matrix.blockDiagonal' fun i ↦ (renFreeWeights (θ i) (etaGain M γ_R b i)).B₂ := rfl

theorem networkedRENC1_def : networkedRENC1 M γ_R θ b =
    Matrix.blockDiagonal' fun i ↦ (renFreeWeights (θ i) (etaGain M γ_R b i)).C₁ := rfl

theorem networkedREND11_def : networkedREND11 M γ_R θ b =
    Matrix.blockDiagonal' fun i ↦ (renFreeWeights (θ i) (etaGain M γ_R b i)).D₁₁ := rfl

theorem networkedREND12_def : networkedREND12 M γ_R θ b =
    Matrix.blockDiagonal' fun i ↦ (renFreeWeights (θ i) (etaGain M γ_R b i)).D₁₂ := rfl

theorem networkedRENC2_def : networkedRENC2 M γ_R θ b =
    Matrix.blockDiagonal' fun i ↦ (renFreeWeights (θ i) (etaGain M γ_R b i)).C₂ := rfl

theorem networkedREND21_def : networkedREND21 M γ_R θ b =
    Matrix.blockDiagonal' fun i ↦ (renFreeWeights (θ i) (etaGain M γ_R b i)).D₂₁ := rfl

theorem networkedREND22_def : networkedREND22 M γ_R θ b =
    Matrix.blockDiagonal' fun i ↦ (renFreeWeights (θ i) (etaGain M γ_R b i)).D₂₂ := rfl

@[simp, grind =] theorem networkedRENA1_mulVec_apply
    (x : (Σ i : Fin N, Fin (cDim i)) → ℝ) (i : Fin N) (k : Fin (cDim i)) :
    (networkedRENA1 M γ_R θ b *ᵥ x) ⟨i, k⟩ =
      ((renFreeWeights (θ i) (etaGain M γ_R b i)).A₁ *ᵥ fun l ↦ x ⟨i, l⟩) k :=
  blockDiagonal'_mulVec_apply _ x i k

@[simp, grind =] theorem networkedRENB1_mulVec_apply
    (x : (Σ i : Fin N, Fin (sDim i)) → ℝ) (i : Fin N) (k : Fin (cDim i)) :
    (networkedRENB1 M γ_R θ b *ᵥ x) ⟨i, k⟩ =
      ((renFreeWeights (θ i) (etaGain M γ_R b i)).B₁ *ᵥ fun l ↦ x ⟨i, l⟩) k :=
  blockDiagonal'_mulVec_apply _ x i k

@[simp, grind =] theorem networkedRENB2_mulVec_apply
    (x : (Σ i : Fin N, Fin (qDim i)) → ℝ) (i : Fin N) (k : Fin (cDim i)) :
    (networkedRENB2 M γ_R θ b *ᵥ x) ⟨i, k⟩ =
      ((renFreeWeights (θ i) (etaGain M γ_R b i)).B₂ *ᵥ fun l ↦ x ⟨i, l⟩) k :=
  blockDiagonal'_mulVec_apply _ x i k

@[simp, grind =] theorem networkedRENC1_mulVec_apply
    (x : (Σ i : Fin N, Fin (cDim i)) → ℝ) (i : Fin N) (k : Fin (sDim i)) :
    (networkedRENC1 M γ_R θ b *ᵥ x) ⟨i, k⟩ =
      ((renFreeWeights (θ i) (etaGain M γ_R b i)).C₁ *ᵥ fun l ↦ x ⟨i, l⟩) k :=
  blockDiagonal'_mulVec_apply _ x i k

@[simp, grind =] theorem networkedREND11_mulVec_apply
    (x : (Σ i : Fin N, Fin (sDim i)) → ℝ) (i : Fin N) (k : Fin (sDim i)) :
    (networkedREND11 M γ_R θ b *ᵥ x) ⟨i, k⟩ =
      ((renFreeWeights (θ i) (etaGain M γ_R b i)).D₁₁ *ᵥ fun l ↦ x ⟨i, l⟩) k :=
  blockDiagonal'_mulVec_apply _ x i k

@[simp, grind =] theorem networkedREND12_mulVec_apply
    (x : (Σ i : Fin N, Fin (qDim i)) → ℝ) (i : Fin N) (k : Fin (sDim i)) :
    (networkedREND12 M γ_R θ b *ᵥ x) ⟨i, k⟩ =
      ((renFreeWeights (θ i) (etaGain M γ_R b i)).D₁₂ *ᵥ fun l ↦ x ⟨i, l⟩) k :=
  blockDiagonal'_mulVec_apply _ x i k

@[simp, grind =] theorem networkedRENC2_mulVec_apply
    (x : (Σ i : Fin N, Fin (cDim i)) → ℝ) (i : Fin N) (k : Fin (rDim i)) :
    (networkedRENC2 M γ_R θ b *ᵥ x) ⟨i, k⟩ =
      ((renFreeWeights (θ i) (etaGain M γ_R b i)).C₂ *ᵥ fun l ↦ x ⟨i, l⟩) k :=
  blockDiagonal'_mulVec_apply _ x i k

@[simp, grind =] theorem networkedREND21_mulVec_apply
    (x : (Σ i : Fin N, Fin (sDim i)) → ℝ) (i : Fin N) (k : Fin (rDim i)) :
    (networkedREND21 M γ_R θ b *ᵥ x) ⟨i, k⟩ =
      ((renFreeWeights (θ i) (etaGain M γ_R b i)).D₂₁ *ᵥ fun l ↦ x ⟨i, l⟩) k :=
  blockDiagonal'_mulVec_apply _ x i k

@[simp, grind =] theorem networkedREND22_mulVec_apply
    (x : (Σ i : Fin N, Fin (qDim i)) → ℝ) (i : Fin N) (k : Fin (rDim i)) :
    (networkedREND22 M γ_R θ b *ᵥ x) ⟨i, k⟩ =
      ((renFreeWeights (θ i) (etaGain M γ_R b i)).D₂₂ *ᵥ fun l ↦ x ⟨i, l⟩) k :=
  blockDiagonal'_mulVec_apply _ x i k

/-! ### 2. Unconditional Feedthrough Loop Invertibility and Coupled Equilibrium Well-Posedness -/

/-- Algebraic feedthrough loop matrix $I - M_{vz} \mathrm{blkdiag}_{i}(D_{22}^{[i]})$ governing
local input routing in an interconnected REN network. -/
noncomputable def networkedRENLoopMatrix :
    Matrix (Σ i : Fin N, Fin (qDim i)) (Σ i : Fin N, Fin (qDim i)) ℝ :=
  1 - M.mVz * networkedREND22 M γ_R θ b

theorem networkedRENLoopMatrix_def :
    networkedRENLoopMatrix M γ_R θ b = 1 - M.mVz * networkedREND22 M γ_R θ b := rfl

/-- Global implicit neuron feedback matrix
$D_{\mathrm{net}} = D_{11,\mathrm{blk}} + D_{12,\mathrm{blk}} (I - M_{vz} D_{22,\mathrm{blk}})^{-1}
M_{vz} D_{21,\mathrm{blk}}$ obtained after eliminating the algebraic feedthrough loop. -/
noncomputable def networkedRENNeuronMatrix :
    Matrix (Σ i : Fin N, Fin (sDim i)) (Σ i : Fin N, Fin (sDim i)) ℝ :=
  networkedREND11 M γ_R θ b +
    networkedREND12 M γ_R θ b * (networkedRENLoopMatrix M γ_R θ b)⁻¹ * M.mVz *
      networkedREND21 M γ_R θ b

theorem networkedRENNeuronMatrix_def :
    networkedRENNeuronMatrix M γ_R θ b =
      networkedREND11 M γ_R θ b +
        networkedREND12 M γ_R θ b * (networkedRENLoopMatrix M γ_R θ b)⁻¹ * M.mVz *
          networkedREND21 M γ_R θ b := rfl

/-- Positive diagonal multiplier vector for the coupled $N$-REN equilibrium equation, scaling each
subsystem's positive local multiplier `renFreeLambdaVec (θ i)` by `alphaWeight M b i` when
`0 < etaGain M γ_R b i` and by `1` otherwise. -/
noncomputable def networkedRENLambdaVec (p : Σ i : Fin N, Fin (sDim i)) : ℝ :=
  (if 0 < etaGain M γ_R b p.1 then alphaWeight M b p.1 else 1) * renFreeLambdaVec (θ p.1) p.2

theorem networkedRENLambdaVec_def (p : Σ i : Fin N, Fin (sDim i)) :
    networkedRENLambdaVec M γ_R θ b p =
      (if 0 < etaGain M γ_R b p.1 then alphaWeight M b p.1 else 1) *
        renFreeLambdaVec (θ p.1) p.2 := rfl

/-- Every coordinate of `networkedRENLambdaVec M γ_R θ b` is strictly positive for all `M`, `γ_R`,
`θ`, and `b`. -/
theorem networkedRENLambdaVec_pos (p : Σ i : Fin N, Fin (sDim i)) :
    0 < networkedRENLambdaVec M γ_R θ b p := by
  rw [networkedRENLambdaVec_def]
  refine mul_pos ?_ (renFreeLambdaVec_pos (θ p.1) p.2)
  split_ifs with hγ
  · exact alphaWeight_pos_of_etaGain_pos hγ
  · exact zero_lt_one

end MatrixDefs

private lemma feedthrough_quad_eq {q r : ℕ} (D : Matrix (Fin r) (Fin q) ℝ) (γ : ℝ)
    (v : Fin q → ℝ) :
    v ⬝ᵥ (((γ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ) - Dᵀ * D)) *ᵥ v) =
      γ ^ 2 * (∑ a : Fin q, (v a) ^ 2) - ∑ l : Fin r, ((D *ᵥ v) l) ^ 2 := by
  have hd : v ⬝ᵥ ((Dᵀ * D) *ᵥ v) = (D *ᵥ v) ⬝ᵥ (D *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec_local, Matrix.transpose_transpose]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hd]
  simp only [dotProduct, sq]

/-- **Unconditional feedthrough loop invertibility**: whenever $M_{vw}$ satisfies input routing,
$M_{uz}$ has mutually orthogonal columns, and $0 < \gamma_R$, the algebraic loop matrix
$I - M_{vz} \mathrm{blkdiag}_{i}(D_{22}^{[i]})$ is invertible for all unconstrained local REN
parameters `θ` and gain parameters `b`. -/
theorem isUnit_one_sub_mVz_mul_networkedREND22
    (M : InterconnectionMatrices nDim mDim qDim rDim)
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    {γ_R : ℝ} (hγ_R : 0 < γ_R)
    (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) :
    IsUnit ((1 : Matrix (Σ i : Fin N, Fin (qDim i)) (Σ i : Fin N, Fin (qDim i)) ℝ) -
      M.mVz * networkedREND22 M γ_R θ b) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_
  let Δv : (Σ i : Fin N, Fin (qDim i)) → ℝ := x - y
  let Δz : (Σ i : Fin N, Fin (rDim i)) → ℝ := networkedREND22 M γ_R θ b *ᵥ Δv
  have hΔv_eq : Δv = M.mVz *ᵥ Δz := by
    have h0 : ((1 : Matrix _ _ ℝ) - M.mVz * networkedREND22 M γ_R θ b) *ᵥ Δv = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h0
    exact sub_eq_zero.mp h0
  let α := alphaWeight M b
  let γ := etaGain M γ_R b
  have hLMI := (satisfiesInterconnectionLMI_iff_supply_le M α γ γ_R).mp
    (satisfiesInterconnectionLMI_etaGain M h_vw h_uz hγ_R b) Δz 0
  dsimp only at hLMI
  have hv_lmi : M.mVz *ᵥ Δz + M.mVw *ᵥ 0 = Δv := by rw [Matrix.mulVec_zero, add_zero, hΔv_eq]
  rw [hv_lmi, zero_dotProduct, mul_zero, zero_sub] at hLMI
  have huz_nonneg : 0 ≤ (M.mUz *ᵥ Δz) ⬝ᵥ (M.mUz *ᵥ Δz) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hsum_nonpos : (∑ i : Fin N, α i * ((γ i) ^ 2 * (∑ a : Fin (qDim i), (Δv ⟨i, a⟩) ^ 2) -
      ∑ l : Fin (rDim i), (Δz ⟨i, l⟩) ^ 2)) ≤ 0 := by linarith
  let term : Fin N → ℝ := fun i ↦ α i * ((γ i) ^ 2 * (∑ a : Fin (qDim i), (Δv ⟨i, a⟩) ^ 2) -
    ∑ l : Fin (rDim i), (Δz ⟨i, l⟩) ^ 2)
  have hΔz_slice : ∀ i : Fin N, (fun l ↦ Δz ⟨i, l⟩) =
      (renFreeWeights (θ i) (γ i)).D₂₂ *ᵥ fun a ↦ Δv ⟨i, a⟩ := by
    intro i; ext l; exact networkedREND22_mulVec_apply M γ_R θ b Δv i l
  have hterm_nonneg : ∀ i : Fin N, 0 ≤ term i := fun i ↦ by
    by_cases hγ_i : 0 < γ i
    · have hα_i : 0 < α i := alphaWeight_pos_of_etaGain_pos hγ_i
      have hR := (renFreeWeights_feedthrough_posDef (θ i) hγ_i).posSemidef.dotProduct_mulVec_nonneg
        (fun a ↦ Δv ⟨i, a⟩)
      rw [star_trivial, feedthrough_quad_eq, ← hΔz_slice i] at hR
      exact mul_nonneg hα_i.le hR
    · have hγ0 : γ i = 0 := le_antisymm (not_lt.mp hγ_i) (etaGain_nonneg M γ_R b i)
      have hW0 : renFreeWeights (θ i) (γ i) = 0 := renFreeWeights_of_nonpos (θ i) (not_lt.mp hγ_i)
      have hz0 : ∀ l : Fin (rDim i), Δz ⟨i, l⟩ = 0 := fun l ↦ by
        simpa [hW0] using congr_fun (hΔz_slice i) l
      simp [term, hγ0, hz0]
  have hΔz_zero : Δz = 0 := by
    ext ⟨i, l⟩
    have hti_le : term i ≤ 0 :=
      (Finset.single_le_sum (fun j _ ↦ hterm_nonneg j) (Finset.mem_univ i)).trans hsum_nonpos
    by_cases hγ_i : 0 < γ i
    · have hα_i : 0 < α i := alphaWeight_pos_of_etaGain_pos hγ_i
      have hΔvi_zero : (fun a : Fin (qDim i) ↦ Δv ⟨i, a⟩) = 0 := by
        by_contra hne
        have hpos := (renFreeWeights_feedthrough_posDef (θ i) hγ_i).dotProduct_mulVec_pos hne
        rw [star_trivial, feedthrough_quad_eq, ← hΔz_slice i] at hpos
        linarith [mul_pos hα_i hpos]
      have hl := congr_fun (hΔz_slice i) l
      rw [hΔvi_zero, Matrix.mulVec_zero] at hl
      exact hl
    · have hW0 : renFreeWeights (θ i) (γ i) = 0 := renFreeWeights_of_nonpos (θ i) (not_lt.mp hγ_i)
      simpa [hW0] using congr_fun (hΔz_slice i) l
  have hΔv_zero : Δv = 0 := by rw [hΔv_eq, hΔz_zero, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hΔv_zero

/-- Invertibility of `networkedRENLoopMatrix M γ_R θ b` under `SatisfiesInputRouting M.mVw`,
`SatisfiesOutputOrtho M.mUz`, and `0 < γ_R`. -/
theorem isUnit_networkedRENLoopMatrix (M : InterconnectionMatrices nDim mDim qDim rDim)
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    {γ_R : ℝ} (hγ_R : 0 < γ_R)
    (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) : IsUnit (networkedRENLoopMatrix M γ_R θ b) :=
  isUnit_one_sub_mVz_mul_networkedREND22 M h_vw h_uz hγ_R θ b

private lemma mul_inv_loopMatrix {M : InterconnectionMatrices nDim mDim qDim rDim}
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    {γ_R : ℝ} (hγ_R : 0 < γ_R)
    (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) :
    networkedRENLoopMatrix M γ_R θ b * (networkedRENLoopMatrix M γ_R θ b)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_networkedRENLoopMatrix M h_vw h_uz hγ_R θ b))

private lemma inv_mul_loopMatrix {M : InterconnectionMatrices nDim mDim qDim rDim}
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    {γ_R : ℝ} (hγ_R : 0 < γ_R)
    (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) :
    (networkedRENLoopMatrix M γ_R θ b)⁻¹ * networkedRENLoopMatrix M γ_R θ b = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_networkedRENLoopMatrix M h_vw h_uz hγ_R θ b))

private lemma local_neuron_margin_le {c s q r : ℕ}
    (θ_i : RENFreeParam c s (Fin q) (Fin r)) {α_i γ_i : ℝ}
    (hγ_nn : 0 ≤ γ_i) (hα_pos : 0 < γ_i → 0 < α_i)
    (w_i : Fin s → ℝ) (v_i : Fin q → ℝ) :
    let W := renFreeWeights θ_i γ_i
    let Δν_i := W.C₁ *ᵥ 0 + W.D₁₁ *ᵥ w_i + W.D₁₂ *ᵥ v_i
    let z_i := W.C₂ *ᵥ 0 + W.D₂₁ *ᵥ w_i + W.D₂₂ *ᵥ v_i
    (if 0 < γ_i then α_i * ∑ k : Fin s, (w_i k) ^ 2
      else 2 * ∑ k : Fin s, renFreeLambdaVec θ_i k * (w_i k) ^ 2) -
      α_i * (γ_i ^ 2 * (∑ a : Fin q, (v_i a) ^ 2) - ∑ l : Fin r, (z_i l) ^ 2) ≤
      -2 * (if 0 < γ_i then α_i else 1) *
        (w_i ⬝ᵥ (Matrix.diagonal (renFreeLambdaVec θ_i) *ᵥ (Δν_i - w_i))) := by
  intro W Δν_i z_i
  by_cases hγ_i : 0 < γ_i
  · have hα_i : 0 < α_i := hα_pos hγ_i
    have hstep := renFreeWeights_step_ineq θ_i hγ_i 0 w_i v_i
    dsimp only at hstep
    change _ + 2 * (w_i ⬝ᵥ (Matrix.diagonal (renFreeLambdaVec θ_i) *ᵥ (Δν_i - w_i))) +
      (w_i ⬝ᵥ w_i) + (z_i ⬝ᵥ z_i) ≤ γ_i ^ 2 * (v_i ⬝ᵥ v_i) at hstep
    rw [zero_dotProduct, sub_zero] at hstep
    let ξ_i : Fin c → ℝ := W.A₁ *ᵥ 0 + W.B₁ *ᵥ w_i + W.B₂ *ᵥ v_i
    have hP_nn : 0 ≤ ξ_i ⬝ᵥ (renFreeLyapunovP θ_i γ_i *ᵥ ξ_i) := by
      have hp := (renFreeLyapunovP_posDef θ_i γ_i).posSemidef.dotProduct_mulVec_nonneg ξ_i
      rwa [star_trivial] at hp
    have hineq : (w_i ⬝ᵥ w_i) - (γ_i ^ 2 * (v_i ⬝ᵥ v_i) - (z_i ⬝ᵥ z_i)) ≤
        -2 * (w_i ⬝ᵥ (Matrix.diagonal (renFreeLambdaVec θ_i) *ᵥ (Δν_i - w_i))) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hineq hα_i.le
    simp only [hγ_i, ↓reduceIte]
    have hww : w_i ⬝ᵥ w_i = ∑ k : Fin s, (w_i k) ^ 2 := by simp [dotProduct, sq]
    have hvv : v_i ⬝ᵥ v_i = ∑ a : Fin q, (v_i a) ^ 2 := by simp [dotProduct, sq]
    have hzz : z_i ⬝ᵥ z_i = ∑ l : Fin r, (z_i l) ^ 2 := by simp [dotProduct, sq]
    rw [hww, hvv, hzz] at hmul
    linarith
  · have hγ0 : γ_i = 0 := le_antisymm (not_lt.mp hγ_i) hγ_nn
    have hW0 : W = 0 := renFreeWeights_of_nonpos θ_i (not_lt.mp hγ_i)
    have hν0 : Δν_i = 0 := by simp [Δν_i, hW0]
    have hz0 : z_i = 0 := by simp [z_i, hW0]
    simp only [hγ_i, ↓reduceIte]
    simp only [hγ0, hz0, hν0, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, Finset.sum_const_zero, sub_self, mul_zero,
      sub_zero, zero_sub, dotProduct, Matrix.mulVec_diagonal, Pi.neg_apply, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun k _ ↦ by ring)

/-- Positive definiteness of $2\Lambda_{\mathrm{net}} - (\Lambda_{\mathrm{net}} D_{\mathrm{net}} +
D_{\mathrm{net}}^\top \Lambda_{\mathrm{net}})$ for the coupled networked REN equilibrium matrix
across all unconstrained `θ` and `b`. -/
theorem networkedRENNeuronMatrix_wellPosed_posDef
    (M : InterconnectionMatrices nDim mDim qDim rDim)
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    {γ_R : ℝ} (hγ_R : 0 < γ_R)
    (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) :
    let Λ := Matrix.diagonal (networkedRENLambdaVec M γ_R θ b)
    let D := networkedRENNeuronMatrix M γ_R θ b
    (2 • Λ - (Λ * D + Dᵀ * Λ)).PosDef := by
  intro Λ D
  have hΛ_symm : Λᵀ = Λ := Matrix.diagonal_transpose _
  have hHerm : (2 • Λ - (Λ * D + Dᵀ * Λ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      two_smul, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hΛ_symm, add_comm (Dᵀ * Λ)]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun w_ν hw_ne ↦ ?_
  rw [star_trivial]
  let α := alphaWeight M b
  let γ := etaGain M γ_R b
  let Δv : (Σ i : Fin N, Fin (qDim i)) → ℝ :=
    ((networkedRENLoopMatrix M γ_R θ b)⁻¹ * M.mVz * networkedREND21 M γ_R θ b) *ᵥ w_ν
  let Δz : (Σ i : Fin N, Fin (rDim i)) → ℝ :=
    networkedREND21 M γ_R θ b *ᵥ w_ν + networkedREND22 M γ_R θ b *ᵥ Δv
  let Δν : (Σ i : Fin N, Fin (sDim i)) → ℝ := D *ᵥ w_ν
  have hΔv_eq : Δv = M.mVz *ᵥ Δz := by
    have hloop : networkedRENLoopMatrix M γ_R θ b *ᵥ Δv =
        M.mVz *ᵥ (networkedREND21 M γ_R θ b *ᵥ w_ν) := by
      dsimp only [Δv]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        mul_inv_loopMatrix h_vw h_uz hγ_R θ b, Matrix.one_mul, Matrix.mulVec_mulVec]
    rw [networkedRENLoopMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec] at hloop
    dsimp only [Δz]
    rw [Matrix.mulVec_add]
    exact eq_add_of_sub_eq hloop
  have hΔν_eq : Δν = networkedREND11 M γ_R θ b *ᵥ w_ν + networkedREND12 M γ_R θ b *ᵥ Δv := by
    simp only [Δν, D, Δv, networkedRENNeuronMatrix_def, Matrix.add_mulVec, Matrix.mul_assoc,
      Matrix.mulVec_mulVec]
  have hquad_eq : w_ν ⬝ᵥ ((2 • Λ - (Λ * D + Dᵀ * Λ)) *ᵥ w_ν) =
      ∑ i : Fin N, -2 * (if 0 < γ i then α i else 1) *
        ((fun k ↦ w_ν ⟨i, k⟩) ⬝ᵥ
          (Matrix.diagonal (renFreeLambdaVec (θ i)) *ᵥ
            (fun k ↦ Δν ⟨i, k⟩ - w_ν ⟨i, k⟩))) := by
    have hT : w_ν ⬝ᵥ ((Dᵀ * Λ) *ᵥ w_ν) = w_ν ⬝ᵥ ((Λ * D) *ᵥ w_ν) := by
      have htr : (Λ * D)ᵀ = Dᵀ * Λ := by rw [Matrix.transpose_mul, hΛ_symm]
      rw [← htr, dotProduct_transpose_self_local]
    rw [Matrix.sub_mulVec, two_smul, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_add, hT, ← Matrix.mulVec_mulVec]
    change (w_ν ⬝ᵥ (Λ *ᵥ w_ν) + w_ν ⬝ᵥ (Λ *ᵥ w_ν)) -
      (w_ν ⬝ᵥ (Λ *ᵥ Δν) + w_ν ⬝ᵥ (Λ *ᵥ Δν)) = _
    simp only [Λ, dotProduct, Matrix.mulVec_diagonal, networkedRENLambdaVec_def, Fintype.sum_sigma,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [γ, α]
    ring
  rw [hquad_eq]
  let posTerm : Fin N → ℝ := fun i ↦
    if 0 < γ i then α i * ∑ k : Fin (sDim i), (w_ν ⟨i, k⟩) ^ 2
    else 2 * ∑ k : Fin (sDim i), renFreeLambdaVec (θ i) k * (w_ν ⟨i, k⟩) ^ 2
  let supTerm : Fin N → ℝ := fun i ↦
    α i * ((γ i) ^ 2 * (∑ a : Fin (qDim i), (Δv ⟨i, a⟩) ^ 2) -
      ∑ l : Fin (rDim i), (Δz ⟨i, l⟩) ^ 2)
  have hlocal_bound : ∀ i : Fin N, posTerm i - supTerm i ≤
      -2 * (if 0 < γ i then α i else 1) *
        ((fun k ↦ w_ν ⟨i, k⟩) ⬝ᵥ
          (Matrix.diagonal (renFreeLambdaVec (θ i)) *ᵥ
            (fun k ↦ Δν ⟨i, k⟩ - w_ν ⟨i, k⟩))) := fun i ↦ by
    have hν_i : (fun k ↦ Δν ⟨i, k⟩) =
        (renFreeWeights (θ i) (γ i)).C₁ *ᵥ 0 +
          (renFreeWeights (θ i) (γ i)).D₁₁ *ᵥ (fun k ↦ w_ν ⟨i, k⟩) +
          (renFreeWeights (θ i) (γ i)).D₁₂ *ᵥ fun a ↦ Δv ⟨i, a⟩ := by
      ext k; simp [hΔν_eq, γ]
    have hz_i : (fun l ↦ Δz ⟨i, l⟩) =
        (renFreeWeights (θ i) (γ i)).C₂ *ᵥ 0 +
          (renFreeWeights (θ i) (γ i)).D₂₁ *ᵥ (fun k ↦ w_ν ⟨i, k⟩) +
          (renFreeWeights (θ i) (γ i)).D₂₂ *ᵥ fun a ↦ Δv ⟨i, a⟩ := by
      ext l; simp [Δz, γ]
    have hm := local_neuron_margin_le (θ i) (etaGain_nonneg M γ_R b i)
      (fun hγ_i ↦ alphaWeight_pos_of_etaGain_pos hγ_i) (fun k ↦ w_ν ⟨i, k⟩) (fun a ↦ Δv ⟨i, a⟩)
    dsimp only at hm
    rw [← hν_i, ← hz_i] at hm
    exact hm
  have hLMI := (satisfiesInterconnectionLMI_iff_supply_le M α γ γ_R).mp
    (satisfiesInterconnectionLMI_etaGain M h_vw h_uz hγ_R b) Δz 0
  dsimp only at hLMI
  have hv_lmi : M.mVz *ᵥ Δz + M.mVw *ᵥ 0 = Δv := by rw [Matrix.mulVec_zero, add_zero, hΔv_eq]
  rw [hv_lmi, zero_dotProduct, mul_zero, zero_sub] at hLMI
  have hsup_nonpos : ∑ i : Fin N, supTerm i ≤ 0 :=
    hLMI.trans (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
  have hpos_nonneg : ∀ i : Fin N, 0 ≤ posTerm i := fun i ↦ by
    dsimp only [posTerm]
    split_ifs with hγ_i
    · exact mul_nonneg (alphaWeight_nonneg M b i) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · exact mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (renFreeLambdaVec_pos (θ i) k).le (sq_nonneg _))
  obtain ⟨⟨i₀, k₀⟩, hwk₀⟩ := Function.ne_iff.mp hw_ne
  have hpos_i₀ : 0 < posTerm i₀ := by
    have hsq_pos : 0 < (w_ν ⟨i₀, k₀⟩) ^ 2 := sq_pos_of_ne_zero hwk₀
    dsimp only [posTerm]
    split_ifs with hγ_i₀
    · exact mul_pos (alphaWeight_pos_of_etaGain_pos hγ_i₀)
        (hsq_pos.trans_le (Finset.single_le_sum (fun k _ ↦ sq_nonneg (w_ν ⟨i₀, k⟩))
          (Finset.mem_univ k₀)))
    · refine mul_pos zero_lt_two ?_
      exact (mul_pos (renFreeLambdaVec_pos (θ i₀) k₀) hsq_pos).trans_le
        (Finset.single_le_sum
          (fun k _ ↦ mul_nonneg (renFreeLambdaVec_pos (θ i₀) k).le (sq_nonneg (w_ν ⟨i₀, k⟩)))
          (Finset.mem_univ k₀))
  have hsum_pos : 0 < ∑ i : Fin N, posTerm i :=
    hpos_i₀.trans_le (Finset.single_le_sum (fun i _ ↦ hpos_nonneg i) (Finset.mem_univ i₀))
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hlocal_bound i
  rw [Finset.sum_sub_distrib] at hsum_le
  linarith

private lemma coupled_step_iff_neuron_eq
    (M : InterconnectionMatrices nDim mDim qDim rDim)
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    {γ_R : ℝ} (hγ_R : 0 < γ_R) (σ : ℝ → ℝ)
    (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) (ξPrev : ∀ i : Fin N, Fin (cDim i) → ℝ)
    (wHat : EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)))
    (ν : (Σ i : Fin N, Fin (sDim i)) → ℝ)
    (v : EuclideanSpace ℝ (Σ i : Fin N, Fin (qDim i)))
    (z : EuclideanSpace ℝ (Σ i : Fin N, Fin (rDim i))) :
    ((∀ i : Fin N, (fun k ↦ ν ⟨i, k⟩) =
        (renFreeWeights (θ i) (etaGain M γ_R b i)).C₁ *ᵥ ξPrev i +
          (renFreeWeights (θ i) (etaGain M γ_R b i)).D₁₁ *ᵥ (σ ∘ fun k ↦ ν ⟨i, k⟩) +
          (renFreeWeights (θ i) (etaGain M γ_R b i)).D₁₂ *ᵥ (sliceVec v i).ofLp) ∧
      (∀ i : Fin N, (sliceVec z i).ofLp =
        (renFreeWeights (θ i) (etaGain M γ_R b i)).C₂ *ᵥ ξPrev i +
          (renFreeWeights (θ i) (etaGain M γ_R b i)).D₂₁ *ᵥ (σ ∘ fun k ↦ ν ⟨i, k⟩) +
          (renFreeWeights (θ i) (etaGain M γ_R b i)).D₂₂ *ᵥ (sliceVec v i).ofLp) ∧
      v.ofLp = M.mVz *ᵥ z.ofLp + M.mVw *ᵥ wHat.ofLp) ↔
      (ν = networkedRENNeuronMatrix M γ_R θ b *ᵥ (σ ∘ ν) +
          (networkedRENC1 M γ_R θ b *ᵥ (fun p ↦ ξPrev p.1 p.2) +
            networkedREND12 M γ_R θ b *ᵥ
              ((networkedRENLoopMatrix M γ_R θ b)⁻¹ *ᵥ
                (M.mVz *ᵥ (networkedRENC2 M γ_R θ b *ᵥ fun p ↦ ξPrev p.1 p.2) +
                  M.mVw *ᵥ wHat.ofLp))) ∧
        v = WithLp.toLp 2 ((networkedRENLoopMatrix M γ_R θ b)⁻¹ *ᵥ
          (M.mVz *ᵥ (networkedRENC2 M γ_R θ b *ᵥ (fun p ↦ ξPrev p.1 p.2) +
            networkedREND21 M γ_R θ b *ᵥ (σ ∘ ν)) + M.mVw *ᵥ wHat.ofLp)) ∧
        z = WithLp.toLp 2 (networkedRENC2 M γ_R θ b *ᵥ (fun p ↦ ξPrev p.1 p.2) +
          networkedREND21 M γ_R θ b *ᵥ (σ ∘ ν) +
          networkedREND22 M γ_R θ b *ᵥ v.ofLp)) := by
  let ξStack : (Σ i : Fin N, Fin (cDim i)) → ℝ := fun p ↦ ξPrev p.1 p.2
  have hν_stack : (∀ i : Fin N, (fun k ↦ ν ⟨i, k⟩) =
      (renFreeWeights (θ i) (etaGain M γ_R b i)).C₁ *ᵥ ξPrev i +
        (renFreeWeights (θ i) (etaGain M γ_R b i)).D₁₁ *ᵥ (σ ∘ fun k ↦ ν ⟨i, k⟩) +
        (renFreeWeights (θ i) (etaGain M γ_R b i)).D₁₂ *ᵥ (sliceVec v i).ofLp) ↔
      ν = networkedRENC1 M γ_R θ b *ᵥ ξStack +
        networkedREND11 M γ_R θ b *ᵥ (σ ∘ ν) +
        networkedREND12 M γ_R θ b *ᵥ v.ofLp := by
    constructor
    · intro h; ext ⟨i, k⟩
      simpa only [Pi.add_apply, networkedRENC1_mulVec_apply, networkedREND11_mulVec_apply,
        networkedREND12_mulVec_apply, sliceVec_ofLp, ξStack, Function.comp_def] using
        congr_fun (h i) k
    · intro h i; ext k
      simpa only [Pi.add_apply, networkedRENC1_mulVec_apply, networkedREND11_mulVec_apply,
        networkedREND12_mulVec_apply, sliceVec_ofLp, ξStack, Function.comp_def] using
        congr_fun h ⟨i, k⟩
  have hz_stack : (∀ i : Fin N, (sliceVec z i).ofLp =
      (renFreeWeights (θ i) (etaGain M γ_R b i)).C₂ *ᵥ ξPrev i +
        (renFreeWeights (θ i) (etaGain M γ_R b i)).D₂₁ *ᵥ (σ ∘ fun k ↦ ν ⟨i, k⟩) +
        (renFreeWeights (θ i) (etaGain M γ_R b i)).D₂₂ *ᵥ (sliceVec v i).ofLp) ↔
      z = WithLp.toLp 2 (networkedRENC2 M γ_R θ b *ᵥ ξStack +
        networkedREND21 M γ_R θ b *ᵥ (σ ∘ ν) +
        networkedREND22 M γ_R θ b *ᵥ v.ofLp) := by
    constructor
    · intro h; ext ⟨i, l⟩
      simpa only [sliceVec_ofLp, Pi.add_apply, networkedRENC2_mulVec_apply,
        networkedREND21_mulVec_apply, networkedREND22_mulVec_apply, ξStack,
        Function.comp_def] using congr_fun (h i) l
    · intro h i; ext l
      simpa only [sliceVec_ofLp, Pi.add_apply, networkedRENC2_mulVec_apply,
        networkedREND21_mulVec_apply, networkedREND22_mulVec_apply, ξStack,
        Function.comp_def] using congr_fun (congr_arg WithLp.ofLp h) ⟨i, l⟩
  rw [hν_stack, hz_stack]
  let rhs_v : (Σ i : Fin N, Fin (qDim i)) → ℝ :=
    M.mVz *ᵥ (networkedRENC2 M γ_R θ b *ᵥ ξStack +
      networkedREND21 M γ_R θ b *ᵥ (σ ∘ ν)) + M.mVw *ᵥ wHat.ofLp
  constructor
  · rintro ⟨hν, hz, hv⟩
    have hz_ofLp : z.ofLp = networkedRENC2 M γ_R θ b *ᵥ ξStack +
        networkedREND21 M γ_R θ b *ᵥ (σ ∘ ν) + networkedREND22 M γ_R θ b *ᵥ v.ofLp :=
      congr_arg WithLp.ofLp hz
    have hloop_v : networkedRENLoopMatrix M γ_R θ b *ᵥ v.ofLp = rhs_v := by
      rw [networkedRENLoopMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec]
      rw [hz_ofLp, Matrix.mulVec_add] at hv
      dsimp only [rhs_v]
      ext p
      have hp := congr_fun hv p
      simp only [Pi.sub_apply, Pi.add_apply] at hp ⊢
      linarith
    have hv_sol : v.ofLp = (networkedRENLoopMatrix M γ_R θ b)⁻¹ *ᵥ rhs_v := by
      calc v.ofLp
          = ((networkedRENLoopMatrix M γ_R θ b)⁻¹ * networkedRENLoopMatrix M γ_R θ b) *ᵥ v.ofLp :=
            by rw [inv_mul_loopMatrix h_vw h_uz hγ_R θ b, Matrix.one_mulVec]
        _ = (networkedRENLoopMatrix M γ_R θ b)⁻¹ *ᵥ rhs_v := by
            rw [← Matrix.mulVec_mulVec, hloop_v]
    have hv_lp : v = WithLp.toLp 2 ((networkedRENLoopMatrix M γ_R θ b)⁻¹ *ᵥ rhs_v) := by
      ext p; exact congr_fun hv_sol p
    refine ⟨?_, hv_lp, hz⟩
    calc ν = networkedRENC1 M γ_R θ b *ᵥ ξStack +
            networkedREND11 M γ_R θ b *ᵥ (σ ∘ ν) +
            networkedREND12 M γ_R θ b *ᵥ v.ofLp := hν
      _ = _ := by
          rw [hv_sol, networkedRENNeuronMatrix_def]
          dsimp only [ξStack, rhs_v]
          ext p
          simp only [Pi.add_apply, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mul_assoc,
            Matrix.mulVec_mulVec]
          ring
  · rintro ⟨hν_red, hv_sol, hz_sol⟩
    have hv_ofLp : v.ofLp = (networkedRENLoopMatrix M γ_R θ b)⁻¹ *ᵥ rhs_v :=
      congr_arg WithLp.ofLp hv_sol
    have hz_ofLp : z.ofLp = networkedRENC2 M γ_R θ b *ᵥ ξStack +
        networkedREND21 M γ_R θ b *ᵥ (σ ∘ ν) + networkedREND22 M γ_R θ b *ᵥ v.ofLp :=
      congr_arg WithLp.ofLp hz_sol
    have hloop_v : networkedRENLoopMatrix M γ_R θ b *ᵥ v.ofLp = rhs_v := by
      rw [hv_ofLp, Matrix.mulVec_mulVec, mul_inv_loopMatrix h_vw h_uz hγ_R θ b,
        Matrix.one_mulVec]
    refine ⟨?_, hz_sol, ?_⟩
    · calc ν = networkedRENNeuronMatrix M γ_R θ b *ᵥ (σ ∘ ν) +
              (networkedRENC1 M γ_R θ b *ᵥ ξStack +
                networkedREND12 M γ_R θ b *ᵥ
                  ((networkedRENLoopMatrix M γ_R θ b)⁻¹ *ᵥ
                    (M.mVz *ᵥ (networkedRENC2 M γ_R θ b *ᵥ ξStack) + M.mVw *ᵥ wHat.ofLp))) :=
              hν_red
        _ = _ := by
            rw [hv_ofLp, networkedRENNeuronMatrix_def]
            dsimp only [ξStack, rhs_v]
            ext p
            simp only [Pi.add_apply, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mul_assoc,
              Matrix.mulVec_mulVec]
            ring
    · rw [networkedRENLoopMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec] at hloop_v
      rw [hz_ofLp, Matrix.mulVec_add]
      dsimp only [rhs_v] at hloop_v
      ext p
      have hp := congr_fun hloop_v p
      simp only [Pi.sub_apply, Pi.add_apply] at hp ⊢
      linarith

/-- **Global coupled neuron equilibrium existence and uniqueness**: under
`SatisfiesInputRouting M.mVw`, `SatisfiesOutputOrtho M.mUz`, `0 < γ_R`, and
`IsSlopeRestricted01 σ`, for every unconstrained `(θ, b)`, every subsystem state family `ξPrev`,
and every global disturbance input `wHat`, there exists a unique triple `(ν, v, z)` solving the
coupled $N$-subsystem REN equilibrium and interconnection equations. -/
theorem existsUnique_networkedREN_step
    (M : InterconnectionMatrices nDim mDim qDim rDim)
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    {γ_R : ℝ} (hγ_R : 0 < γ_R) {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ)
    (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) (ξPrev : ∀ i : Fin N, Fin (cDim i) → ℝ)
    (wHat : EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) :
    ∃! νvz : ((Σ i : Fin N, Fin (sDim i)) → ℝ) ×
        EuclideanSpace ℝ (Σ i : Fin N, Fin (qDim i)) ×
        EuclideanSpace ℝ (Σ i : Fin N, Fin (rDim i)),
      (∀ i : Fin N, (fun k ↦ νvz.1 ⟨i, k⟩) =
        (renFreeWeights (θ i) (etaGain M γ_R b i)).C₁ *ᵥ ξPrev i +
          (renFreeWeights (θ i) (etaGain M γ_R b i)).D₁₁ *ᵥ (σ ∘ fun k ↦ νvz.1 ⟨i, k⟩) +
          (renFreeWeights (θ i) (etaGain M γ_R b i)).D₁₂ *ᵥ (sliceVec νvz.2.1 i).ofLp) ∧
      (∀ i : Fin N, (sliceVec νvz.2.2 i).ofLp =
        (renFreeWeights (θ i) (etaGain M γ_R b i)).C₂ *ᵥ ξPrev i +
          (renFreeWeights (θ i) (etaGain M γ_R b i)).D₂₁ *ᵥ (σ ∘ fun k ↦ νvz.1 ⟨i, k⟩) +
          (renFreeWeights (θ i) (etaGain M γ_R b i)).D₂₂ *ᵥ (sliceVec νvz.2.1 i).ofLp) ∧
      νvz.2.1.ofLp = M.mVz *ᵥ νvz.2.2.ofLp + M.mVw *ᵥ wHat.ofLp := by
  let ξStack : (Σ i : Fin N, Fin (cDim i)) → ℝ := fun p ↦ ξPrev p.1 p.2
  let bNet : (Σ i : Fin N, Fin (sDim i)) → ℝ :=
    networkedRENC1 M γ_R θ b *ᵥ ξStack +
      networkedREND12 M γ_R θ b *ᵥ
        ((networkedRENLoopMatrix M γ_R θ b)⁻¹ *ᵥ
          (M.mVz *ᵥ (networkedRENC2 M γ_R θ b *ᵥ ξStack) + M.mVw *ᵥ wHat.ofLp))
  obtain ⟨ν₀, hν₀, hν₀_uniq⟩ := existsUnique_renEquilibrium
    (networkedRENNeuronMatrix M γ_R θ b) (networkedRENLambdaVec M γ_R θ b)
    (networkedRENLambdaVec_pos M γ_R θ b)
    (networkedRENNeuronMatrix_wellPosed_posDef M h_vw h_uz hγ_R θ b) hσ bNet
  let v₀ : EuclideanSpace ℝ (Σ i : Fin N, Fin (qDim i)) :=
    WithLp.toLp 2 ((networkedRENLoopMatrix M γ_R θ b)⁻¹ *ᵥ
      (M.mVz *ᵥ (networkedRENC2 M γ_R θ b *ᵥ ξStack +
        networkedREND21 M γ_R θ b *ᵥ (σ ∘ ν₀)) + M.mVw *ᵥ wHat.ofLp))
  let z₀ : EuclideanSpace ℝ (Σ i : Fin N, Fin (rDim i)) :=
    WithLp.toLp 2 (networkedRENC2 M γ_R θ b *ᵥ ξStack +
      networkedREND21 M γ_R θ b *ᵥ (σ ∘ ν₀) + networkedREND22 M γ_R θ b *ᵥ v₀.ofLp)
  refine ⟨(ν₀, v₀, z₀),
    (coupled_step_iff_neuron_eq M h_vw h_uz hγ_R σ θ b ξPrev wHat ν₀ v₀ z₀).mpr ⟨hν₀, rfl, rfl⟩,
    ?_⟩
  rintro ⟨ν', v', z'⟩ h'
  obtain ⟨hν', hv', hz'⟩ :=
    (coupled_step_iff_neuron_eq M h_vw h_uz hγ_R σ θ b ξPrev wHat ν' v' z').mp h'
  have hν_eq : ν' = ν₀ := hν₀_uniq ν' hν'
  subst hν_eq
  have hv_eq : v' = v₀ := hv'
  subst hv_eq
  exact Prod.ext rfl (Prod.ext rfl hz')

end BlockMatrices

/-! ### 3. Concrete Networked REN Operator, Main Free-Parametrization Theorem, and Closed Loop -/

section NetworkedOperator

variable {N : ℕ} {nDim mDim qDim rDim cDim sDim : Fin N → ℕ}

section TrajectoryDefs

variable (M : InterconnectionMatrices nDim mDim qDim rDim) (γ_R : ℝ) (σ : ℝ → ℝ)
  (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
  (b : Fin N → ℝ)

/-- One-step equilibrium neuron map $(\xi_{t-1}, \widehat{w}_t) \mapsto \nu_t$ of the networked
REN. -/
noncomputable def networkedRENNeuronStep (ξPrev : EuclideanSpace ℝ (Σ i : Fin N, Fin (cDim i)))
    (wHat : EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) :
    (Σ i : Fin N, Fin (sDim i)) → ℝ :=
  renEquilibrium (networkedRENNeuronMatrix M γ_R θ b) (networkedRENLambdaVec M γ_R θ b) σ
    (networkedRENC1 M γ_R θ b *ᵥ ξPrev.ofLp +
      networkedREND12 M γ_R θ b *ᵥ
        ((networkedRENLoopMatrix M γ_R θ b)⁻¹ *ᵥ
          (M.mVz *ᵥ (networkedRENC2 M γ_R θ b *ᵥ ξPrev.ofLp) + M.mVw *ᵥ wHat.ofLp)))

/-- One-step local sub-operator input map $(\xi_{t-1}, \widehat{w}_t) \mapsto v_t$ of the networked
REN. -/
noncomputable def networkedRENInputStep (ξPrev : EuclideanSpace ℝ (Σ i : Fin N, Fin (cDim i)))
    (wHat : EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) :
    EuclideanSpace ℝ (Σ i : Fin N, Fin (qDim i)) :=
  let ν := networkedRENNeuronStep M γ_R σ θ b ξPrev wHat
  WithLp.toLp 2 ((networkedRENLoopMatrix M γ_R θ b)⁻¹ *ᵥ
    (M.mVz *ᵥ (networkedRENC2 M γ_R θ b *ᵥ ξPrev.ofLp +
      networkedREND21 M γ_R θ b *ᵥ (σ ∘ ν)) + M.mVw *ᵥ wHat.ofLp))

/-- One-step local sub-operator output map $(\xi_{t-1}, \widehat{w}_t) \mapsto z_t$ of the
networked REN. -/
noncomputable def networkedRENOutputStep (ξPrev : EuclideanSpace ℝ (Σ i : Fin N, Fin (cDim i)))
    (wHat : EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) :
    EuclideanSpace ℝ (Σ i : Fin N, Fin (rDim i)) :=
  let ν := networkedRENNeuronStep M γ_R σ θ b ξPrev wHat
  let v := networkedRENInputStep M γ_R σ θ b ξPrev wHat
  WithLp.toLp 2 (networkedRENC2 M γ_R θ b *ᵥ ξPrev.ofLp +
    networkedREND21 M γ_R θ b *ᵥ (σ ∘ ν) + networkedREND22 M γ_R θ b *ᵥ v.ofLp)

/-- One-step stacked hidden-state transition map $(\xi_{t-1}, \widehat{w}_t) \mapsto \xi_t$ of the
networked REN. -/
noncomputable def networkedRENStateStep (ξPrev : EuclideanSpace ℝ (Σ i : Fin N, Fin (cDim i)))
    (wHat : EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) :
    EuclideanSpace ℝ (Σ i : Fin N, Fin (cDim i)) :=
  let ν := networkedRENNeuronStep M γ_R σ θ b ξPrev wHat
  let v := networkedRENInputStep M γ_R σ θ b ξPrev wHat
  WithLp.toLp 2 (networkedRENA1 M γ_R θ b *ᵥ ξPrev.ofLp +
    networkedRENB1 M γ_R θ b *ᵥ (σ ∘ ν) + networkedRENB2 M γ_R θ b *ᵥ v.ofLp)

/-- Stacked internal state trajectory of the networked REN initialized at $\xi_{-1}^{[i]} = 0$
(so `networkedRENStateTraj ... wHat 0 = 0` and `networkedRENStateTraj ... wHat (t + 1)` equals
$\xi_t$). -/
noncomputable def networkedRENStateTraj
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) :
    ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (cDim i))
  | 0 => 0
  | t + 1 => networkedRENStateStep M γ_R σ θ b
      (networkedRENStateTraj wHat t) (wHat t)

/-- Stacked equilibrium neuron trajectory $\nu_t$ of the networked REN along `wHat`. -/
noncomputable def networkedRENNeuronTraj
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) :
    (Σ i : Fin N, Fin (sDim i)) → ℝ :=
  networkedRENNeuronStep M γ_R σ θ b (networkedRENStateTraj M γ_R σ θ b wHat t) (wHat t)

/-- Stacked local sub-operator input trajectory $v_t$ of the networked REN along `wHat`. -/
noncomputable def networkedRENLocalInputTraj
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) :
    EuclideanSpace ℝ (Σ i : Fin N, Fin (qDim i)) :=
  networkedRENInputStep M γ_R σ θ b (networkedRENStateTraj M γ_R σ θ b wHat t) (wHat t)

/-- Stacked local sub-operator output trajectory $z_t$ of the networked REN along `wHat`. -/
noncomputable def networkedRENLocalOutputTraj
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) :
    EuclideanSpace ℝ (Σ i : Fin N, Fin (rDim i)) :=
  networkedRENOutputStep M γ_R σ θ b (networkedRENStateTraj M γ_R σ θ b wHat t) (wHat t)

/-- Concrete networked Recurrent Equilibrium Network sequence operator $\mathcal{R}[\theta,
\gamma_R] : \widehat{\mathbf{w}} \mapsto \mathbf{u}$ obtained by interconnecting $N$
free-parametrized local RENs with local gains `etaGain M γ_R b` from zero initial hidden states. -/
noncomputable def networkedRENOp
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) :
    EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i)) :=
  WithLp.toLp 2 (M.mUz *ᵥ (networkedRENLocalOutputTraj M γ_R σ θ b wHat t).ofLp)

@[simp, grind =] theorem networkedRENStateTraj_zero
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) :
    networkedRENStateTraj M γ_R σ θ b wHat 0 = 0 := rfl

@[simp, grind =] theorem networkedRENStateTraj_succ
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) :
    networkedRENStateTraj M γ_R σ θ b wHat (t + 1) =
      networkedRENStateStep M γ_R σ θ b (networkedRENStateTraj M γ_R σ θ b wHat t) (wHat t) := rfl

theorem networkedRENLocalInputTraj_def
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) :
    networkedRENLocalInputTraj M γ_R σ θ b wHat t =
      networkedRENInputStep M γ_R σ θ b (networkedRENStateTraj M γ_R σ θ b wHat t) (wHat t) := rfl

theorem networkedRENLocalOutputTraj_def
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) :
    networkedRENLocalOutputTraj M γ_R σ θ b wHat t =
      networkedRENOutputStep M γ_R σ θ b (networkedRENStateTraj M γ_R σ θ b wHat t) (wHat t) := rfl

theorem networkedRENOp_def
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) :
    networkedRENOp M γ_R σ θ b wHat t =
      WithLp.toLp 2 (M.mUz *ᵥ (networkedRENLocalOutputTraj M γ_R σ θ b wHat t).ofLp) := rfl

/-- Strict causality of `networkedRENStateTraj` in the exogenous input sequence `wHat`. -/
theorem isStrictlyCausalOp_networkedRENStateTraj :
    IsStrictlyCausalOp (networkedRENStateTraj M γ_R σ θ b) := by
  rw [isStrictlyCausalOp_def]
  intro w₁ w₂ t hw
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [networkedRENStateTraj_succ, networkedRENStateTraj_succ,
      ih (fun s hs ↦ hw s (Nat.lt_succ_of_lt hs)), hw t (Nat.lt_succ_self t)]

/-- Causality of `networkedRENLocalInputTraj` in `wHat`. -/
theorem isCausalOp_networkedRENLocalInputTraj :
    IsCausalOp (networkedRENLocalInputTraj M γ_R σ θ b) := by
  rw [isCausalOp_def]
  intro w₁ w₂ t hw
  rw [networkedRENLocalInputTraj_def, networkedRENLocalInputTraj_def,
    isStrictlyCausalOp_networkedRENStateTraj M γ_R σ θ b w₁ w₂ t (fun s hs ↦ hw s hs.le),
    hw t le_rfl]

/-- Causality of `networkedRENLocalOutputTraj` in `wHat`. -/
theorem isCausalOp_networkedRENLocalOutputTraj :
    IsCausalOp (networkedRENLocalOutputTraj M γ_R σ θ b) := by
  rw [isCausalOp_def]
  intro w₁ w₂ t hw
  rw [networkedRENLocalOutputTraj_def, networkedRENLocalOutputTraj_def,
    isStrictlyCausalOp_networkedRENStateTraj M γ_R σ θ b w₁ w₂ t (fun s hs ↦ hw s hs.le),
    hw t le_rfl]

/-- Unconditional causality of the networked REN sequence operator `networkedRENOp M γ_R σ θ b`. -/
theorem isCausalOp_networkedRENOp : IsCausalOp (networkedRENOp M γ_R σ θ b) := by
  rw [isCausalOp_def]
  intro w₁ w₂ t hw
  rw [networkedRENOp_def, networkedRENOp_def,
    isCausalOp_networkedRENLocalOutputTraj M γ_R σ θ b w₁ w₂ t hw]

end TrajectoryDefs

private lemma networkedREN_step_coupled_spec
    (M : InterconnectionMatrices nDim mDim qDim rDim)
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    {γ_R : ℝ} (hγ_R : 0 < γ_R) {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ)
    (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) :
    let ξPrev := fun i : Fin N ↦ (sliceVec (networkedRENStateTraj M γ_R σ θ b wHat t) i).ofLp
    let ν := networkedRENNeuronTraj M γ_R σ θ b wHat t
    let v := networkedRENLocalInputTraj M γ_R σ θ b wHat t
    let z := networkedRENLocalOutputTraj M γ_R σ θ b wHat t
    (∀ i : Fin N, (fun k ↦ ν ⟨i, k⟩) =
      (renFreeWeights (θ i) (etaGain M γ_R b i)).C₁ *ᵥ ξPrev i +
        (renFreeWeights (θ i) (etaGain M γ_R b i)).D₁₁ *ᵥ (σ ∘ fun k ↦ ν ⟨i, k⟩) +
        (renFreeWeights (θ i) (etaGain M γ_R b i)).D₁₂ *ᵥ (sliceVec v i).ofLp) ∧
    (∀ i : Fin N, (sliceVec z i).ofLp =
      (renFreeWeights (θ i) (etaGain M γ_R b i)).C₂ *ᵥ ξPrev i +
        (renFreeWeights (θ i) (etaGain M γ_R b i)).D₂₁ *ᵥ (σ ∘ fun k ↦ ν ⟨i, k⟩) +
        (renFreeWeights (θ i) (etaGain M γ_R b i)).D₂₂ *ᵥ (sliceVec v i).ofLp) ∧
    v.ofLp = M.mVz *ᵥ z.ofLp + M.mVw *ᵥ (wHat t).ofLp := by
  intro ξPrev ν v z
  have hξ_eq : (fun p : Σ i : Fin N, Fin (cDim i) ↦ ξPrev p.1 p.2) =
      (networkedRENStateTraj M γ_R σ θ b wHat t).ofLp := by
    ext ⟨i, k⟩; simp [ξPrev, sliceVec_ofLp]
  refine (coupled_step_iff_neuron_eq M h_vw h_uz hγ_R σ θ b ξPrev (wHat t) ν v z).mpr ?_
  rw [hξ_eq]
  refine ⟨?_, rfl, rfl⟩
  exact renEquilibrium_spec (networkedRENLambdaVec_pos M γ_R θ b)
    (networkedRENNeuronMatrix_wellPosed_posDef M h_vw h_uz hγ_R θ b) hσ _

/-- Exact satisfaction of the interconnection equations $v_t = M_{vz} z_t + M_{vw} \widehat{w}_t$
and $u_t = M_{uz} z_t$ (and equivalently $\bar{M}[z_t; \widehat{w}_t] = [v_t; u_t]$) at every step
`t : ℕ`. -/
theorem networkedREN_interconnection_eq
    (M : InterconnectionMatrices nDim mDim qDim rDim)
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    {γ_R : ℝ} (hγ_R : 0 < γ_R) {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ)
    (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) :
    let v := networkedRENLocalInputTraj M γ_R σ θ b wHat t
    let z := networkedRENLocalOutputTraj M γ_R σ θ b wHat t
    let u := networkedRENOp M γ_R σ θ b wHat t
    v.ofLp = M.mVz *ᵥ z.ofLp + M.mVw *ᵥ (wHat t).ofLp ∧
      u.ofLp = M.mUz *ᵥ z.ofLp ∧
      M.barM *ᵥ Sum.elim z.ofLp (wHat t).ofLp = Sum.elim v.ofLp u.ofLp := by
  intro v z u
  have hv := (networkedREN_step_coupled_spec M h_vw h_uz hγ_R hσ θ b wHat t).2.2
  have hu : u.ofLp = M.mUz *ᵥ z.ofLp := rfl
  refine ⟨hv, hu, ?_⟩
  rw [M.barM_mulVec_elim, hv, hu]

/-- Exact satisfaction of the subsystem REN recurrences for $(\xi_t^{[i]}, \nu_t^{[i]}, z_t^{[i]})$
at every time `t : ℕ` and every subsystem `i : Fin N`. -/
theorem networkedREN_local_recurrence
    (M : InterconnectionMatrices nDim mDim qDim rDim)
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    {γ_R : ℝ} (hγ_R : 0 < γ_R) {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ)
    (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)))
    (i : Fin N) (t : ℕ) :
    let W := renFreeWeights (θ i) (etaGain M γ_R b i)
    let ξPrev := (sliceVec (networkedRENStateTraj M γ_R σ θ b wHat t) i).ofLp
    let ξNext := (sliceVec (networkedRENStateTraj M γ_R σ θ b wHat (t + 1)) i).ofLp
    let νLoc := fun k ↦ networkedRENNeuronTraj M γ_R σ θ b wHat t ⟨i, k⟩
    let vLoc := (sliceVec (networkedRENLocalInputTraj M γ_R σ θ b wHat t) i).ofLp
    let zLoc := (sliceVec (networkedRENLocalOutputTraj M γ_R σ θ b wHat t) i).ofLp
    ξNext = W.A₁ *ᵥ ξPrev + W.B₁ *ᵥ (σ ∘ νLoc) + W.B₂ *ᵥ vLoc ∧
      νLoc = W.C₁ *ᵥ ξPrev + W.D₁₁ *ᵥ (σ ∘ νLoc) + W.D₁₂ *ᵥ vLoc ∧
      zLoc = W.C₂ *ᵥ ξPrev + W.D₂₁ *ᵥ (σ ∘ νLoc) + W.D₂₂ *ᵥ vLoc := by
  intro W ξPrev ξNext νLoc vLoc zLoc
  obtain ⟨hν, hz, _⟩ := networkedREN_step_coupled_spec M h_vw h_uz hγ_R hσ θ b wHat t
  refine ⟨?_, hν i, hz i⟩
  ext k
  simp [ξNext, ξPrev, νLoc, vLoc, W, sliceVec_ofLp, networkedRENStateStep,
    networkedRENNeuronTraj, networkedRENLocalInputTraj, Function.comp_def]

/-- Each subsystem's local state slice and local output slice of the networked REN coincide with
the state trajectory and evaluation of `renFreeSubOp (θ i) (etaGain M γ_R b i) σ` initialized at
`0` and driven by the local input sequence `s ↦ sliceVec (v s) i`. -/
theorem sliceVec_networkedRENLocalOutputTraj_eq_eval
    (M : InterconnectionMatrices nDim mDim qDim rDim)
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    {γ_R : ℝ} (hγ_R : 0 < γ_R) {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ)
    (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)))
    (i : Fin N) (t : ℕ) :
    let vLoc := fun s ↦ sliceVec (networkedRENLocalInputTraj M γ_R σ θ b wHat s) i
    let subOp := renFreeSubOp (θ i) (etaGain M γ_R b i) σ
    (sliceVec (networkedRENStateTraj M γ_R σ θ b wHat t) i).ofLp = subOp.stateTraj 0 vLoc t ∧
      sliceVec (networkedRENLocalOutputTraj M γ_R σ θ b wHat t) i = subOp.eval 0 vLoc t := by
  intro vLoc subOp
  let ξSeq : ℕ → Fin (cDim i) → ℝ :=
    fun s ↦ (sliceVec (networkedRENStateTraj M γ_R σ θ b wHat (s + 1)) i).ofLp
  let νSeq : ℕ → Fin (sDim i) → ℝ :=
    fun s k ↦ networkedRENNeuronTraj M γ_R σ θ b wHat s ⟨i, k⟩
  let zSeq : ℕ → EuclideanSpace ℝ (Fin (rDim i)) :=
    fun s ↦ sliceVec (networkedRENLocalOutputTraj M γ_R σ θ b wHat s) i
  have hrec : ∀ s : ℕ,
      let W := renFreeWeights (θ i) (etaGain M γ_R b i)
      let ξ_prev : Fin (cDim i) → ℝ := match s with | 0 => 0 | r + 1 => ξSeq r
      ξSeq s = W.A₁ *ᵥ ξ_prev + W.B₁ *ᵥ (σ ∘ νSeq s) + W.B₂ *ᵥ (vLoc s).ofLp ∧
      νSeq s = W.C₁ *ᵥ ξ_prev + W.D₁₁ *ᵥ (σ ∘ νSeq s) + W.D₁₂ *ᵥ (vLoc s).ofLp ∧
      (zSeq s).ofLp = W.C₂ *ᵥ ξ_prev + W.D₂₁ *ᵥ (σ ∘ νSeq s) + W.D₂₂ *ᵥ (vLoc s).ofLp := by
    intro s
    have hprev : (match s with | 0 => (0 : Fin (cDim i) → ℝ) | r + 1 => ξSeq r) =
        (sliceVec (networkedRENStateTraj M γ_R σ θ b wHat s) i).ofLp := by
      cases s with
      | zero => ext k; simp
      | succ r => rfl
    obtain ⟨h1, h2, h3⟩ := networkedREN_local_recurrence M h_vw h_uz hγ_R hσ θ b wHat i s
    exact ⟨by dsimp only; rw [hprev]; exact h1,
      by dsimp only; rw [hprev]; exact h2,
      by dsimp only; rw [hprev]; exact h3⟩
  have heval := (renFreeSubOp_recurrence_iff (θ i) (etaGain M γ_R b i) hσ vLoc ξSeq νSeq zSeq).mp
    hrec
  refine ⟨?_, (heval t).2.2⟩
  cases t with
  | zero => ext k; simp [subOp]
  | succ r => exact (heval r).1

/-- Every free-parametrized networked REN operator `networkedRENOp M γ_R σ θ b` is an
interconnection realization (`IsInterconnectionRealization`) of the local state-space
sub-operators `i ↦ renFreeSubOp (θ i) (etaGain M γ_R b i) σ` initialized at `0`. -/
theorem isInterconnectionRealization_networkedRENOp
    (M : InterconnectionMatrices nDim mDim qDim rDim)
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    {γ_R : ℝ} (hγ_R : 0 < γ_R) {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ)
    (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) :
    IsInterconnectionRealization
      (fun i ↦ renFreeSubOp (θ i) (etaGain M γ_R b i) σ) 0 M
      (networkedRENOp M γ_R σ θ b) := by
  rw [isInterconnectionRealization_def]
  refine ⟨isCausalOp_networkedRENOp M γ_R σ θ b, fun wHat ↦
    ⟨networkedRENLocalInputTraj M γ_R σ θ b wHat,
     networkedRENLocalOutputTraj M γ_R σ θ b wHat, fun t ↦ ?_⟩⟩
  have hint := networkedREN_interconnection_eq M h_vw h_uz hγ_R hσ θ b wHat t
  exact ⟨hint.1, hint.2.1, fun i ↦
    (sliceVec_networkedRENLocalOutputTraj_eq_eval M h_vw h_uz hγ_R hσ θ b wHat i t).2⟩

/-- Global weighted quadratic Lyapunov storage function
$V(\xi) = \sum_{i=1}^N \alpha^{[i]} (\xi^{[i]})^\top P^{[i]} \xi^{[i]}$ for the interconnected
network of RENs. -/
noncomputable def networkedRENStorage (M : InterconnectionMatrices nDim mDim qDim rDim)
    (γ_R : ℝ) (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) (ξ : EuclideanSpace ℝ (Σ i : Fin N, Fin (cDim i))) : ℝ :=
  ∑ i : Fin N, alphaWeight M b i *
    ((sliceVec ξ i).ofLp ⬝ᵥ
      (renFreeLyapunovP (θ i) (etaGain M γ_R b i) *ᵥ (sliceVec ξ i).ofLp))

theorem networkedRENStorage_def (M : InterconnectionMatrices nDim mDim qDim rDim)
    (γ_R : ℝ) (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) (ξ : EuclideanSpace ℝ (Σ i : Fin N, Fin (cDim i))) :
    networkedRENStorage M γ_R θ b ξ =
      ∑ i : Fin N, alphaWeight M b i *
        ((sliceVec ξ i).ofLp ⬝ᵥ
          (renFreeLyapunovP (θ i) (etaGain M γ_R b i) *ᵥ (sliceVec ξ i).ofLp)) := rfl

/-- `networkedRENStorage` agrees with `compositeStorage` of the local quadratic Lyapunov functions
`ξ_i ↦ ξ_i ⬝ᵥ (renFreeLyapunovP (θ i) (etaGain M γ_R b i) *ᵥ ξ_i)` weighted by `alphaWeight M b`. -/
theorem networkedRENStorage_eq_compositeStorage
    (M : InterconnectionMatrices nDim mDim qDim rDim)
    (γ_R : ℝ) (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) (ξ : EuclideanSpace ℝ (Σ i : Fin N, Fin (cDim i))) :
    networkedRENStorage M γ_R θ b ξ =
      compositeStorage (alphaWeight M b)
        (fun i ξ_i ↦ ξ_i ⬝ᵥ (renFreeLyapunovP (θ i) (etaGain M γ_R b i) *ᵥ ξ_i))
        (fun i ↦ (sliceVec ξ i).ofLp) := by
  rw [networkedRENStorage_def, compositeStorage_def]

@[simp, grind =] theorem networkedRENStorage_zero (M : InterconnectionMatrices nDim mDim qDim rDim)
    (γ_R : ℝ) (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) :
    networkedRENStorage M γ_R θ b 0 = 0 := by
  simp [networkedRENStorage_def]

/-- Nonnegativity of the global weighted storage function `networkedRENStorage M γ_R θ b ξ`. -/
theorem networkedRENStorage_nonneg (M : InterconnectionMatrices nDim mDim qDim rDim)
    (γ_R : ℝ) (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) (ξ : EuclideanSpace ℝ (Σ i : Fin N, Fin (cDim i))) :
    0 ≤ networkedRENStorage M γ_R θ b ξ := by
  rw [networkedRENStorage_def]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (alphaWeight_nonneg M b i) ?_
  have hp := (renFreeLyapunovP_posDef (θ i) (etaGain M γ_R b i)).posSemidef.dotProduct_mulVec_nonneg
    (sliceVec ξ i).ofLp
  rwa [star_trivial] at hp

/-- One-step global storage dissipation inequality along any trajectory of `networkedRENOp`:
$V(\xi_{t}) - V(\xi_{t-1}) \le \gamma_R^2 \|\widehat{w}_t\|_2^2 - \|u_t\|_2^2$. -/
theorem networkedRENStorage_step_le
    (M : InterconnectionMatrices nDim mDim qDim rDim)
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    {γ_R : ℝ} (hγ_R : 0 < γ_R) {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ)
    (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) :
    networkedRENStorage M γ_R θ b (networkedRENStateTraj M γ_R σ θ b wHat (t + 1)) -
      networkedRENStorage M γ_R θ b (networkedRENStateTraj M γ_R σ θ b wHat t) ≤
      γ_R ^ 2 * ‖wHat t‖ ^ 2 - ‖networkedRENOp M γ_R σ θ b wHat t‖ ^ 2 := by
  let α := alphaWeight M b
  let γ := etaGain M γ_R b
  let v := networkedRENLocalInputTraj M γ_R σ θ b wHat
  let z := networkedRENLocalOutputTraj M γ_R σ θ b wHat
  let u := networkedRENOp M γ_R σ θ b wHat
  have hstep_i : ∀ i : Fin N,
      α i * (((sliceVec (networkedRENStateTraj M γ_R σ θ b wHat (t + 1)) i).ofLp ⬝ᵥ
          (renFreeLyapunovP (θ i) (γ i) *ᵥ
            (sliceVec (networkedRENStateTraj M γ_R σ θ b wHat (t + 1)) i).ofLp)) -
        ((sliceVec (networkedRENStateTraj M γ_R σ θ b wHat t) i).ofLp ⬝ᵥ
          (renFreeLyapunovP (θ i) (γ i) *ᵥ
            (sliceVec (networkedRENStateTraj M γ_R σ θ b wHat t) i).ofLp))) ≤
      α i * ((γ i) ^ 2 * (∑ a : Fin (qDim i), ((v t).ofLp ⟨i, a⟩) ^ 2) -
        ∑ l : Fin (rDim i), ((z t).ofLp ⟨i, l⟩) ^ 2) := fun i ↦ by
    obtain ⟨hst_t, hev_t⟩ := sliceVec_networkedRENLocalOutputTraj_eq_eval
      M h_vw h_uz hγ_R hσ θ b wHat i t
    obtain ⟨hst_succ, _⟩ := sliceVec_networkedRENLocalOutputTraj_eq_eval
      M h_vw h_uz hγ_R hσ θ b wHat i (t + 1)
    have hdiss := (isDissipativeSubOp_renFreeSubOp (θ i) (γ i) hσ).storage_stateTraj_succ_sub_le
      0 (fun s ↦ sliceVec (v s) i) t
    rw [← hst_t, ← hst_succ, ← hev_t] at hdiss
    have hv_sq : ‖sliceVec (v t) i‖ ^ 2 = ∑ a : Fin (qDim i), ((v t).ofLp ⟨i, a⟩) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun a _ ↦ by simp
    have hz_sq : ‖sliceVec (z t) i‖ ^ 2 = ∑ l : Fin (rDim i), ((z t).ofLp ⟨i, l⟩) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun l _ ↦ by simp
    rw [hv_sq, hz_sq] at hdiss
    exact mul_le_mul_of_nonneg_left hdiss (alphaWeight_nonneg M b i)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep_i i
  have hlhs : networkedRENStorage M γ_R θ b (networkedRENStateTraj M γ_R σ θ b wHat (t + 1)) -
      networkedRENStorage M γ_R θ b (networkedRENStateTraj M γ_R σ θ b wHat t) =
      ∑ i : Fin N, α i *
        (((sliceVec (networkedRENStateTraj M γ_R σ θ b wHat (t + 1)) i).ofLp ⬝ᵥ
            (renFreeLyapunovP (θ i) (γ i) *ᵥ
              (sliceVec (networkedRENStateTraj M γ_R σ θ b wHat (t + 1)) i).ofLp)) -
          ((sliceVec (networkedRENStateTraj M γ_R σ θ b wHat t) i).ofLp ⬝ᵥ
            (renFreeLyapunovP (θ i) (γ i) *ᵥ
              (sliceVec (networkedRENStateTraj M γ_R σ θ b wHat t) i).ofLp))) := by
    rw [networkedRENStorage_def, networkedRENStorage_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm
  obtain ⟨hv_eq, hu_eq, _⟩ := networkedREN_interconnection_eq M h_vw h_uz hγ_R hσ θ b wHat t
  have hLMI := (satisfiesInterconnectionLMI_iff_supply_le M α γ γ_R).mp
    (satisfiesInterconnectionLMI_etaGain M h_vw h_uz hγ_R b) (z t).ofLp (wHat t).ofLp
  dsimp only at hLMI
  rw [← hv_eq, ← hu_eq, ← euclidean_norm_sq_eq_dot_local (wHat t),
    ← euclidean_norm_sq_eq_dot_local (u t)] at hLMI
  exact (hlhs ▸ hsum).trans hLMI

/-- **Unconstrained free parametrization of $\mathcal{L}_2$-stable networked RENs**: under
`SatisfiesInputRouting M.mVw`, `SatisfiesOutputOrtho M.mUz`, `0 < γ_R`, and
`IsSlopeRestricted01 σ`, for **all** unconstrained local neural parameters `θ` and gain parameters
`b`:
1. `(alphaWeight M b, etaGain M γ_R b)` satisfies the global interconnection LMI;
2. `networkedRENOp M γ_R σ θ b` has finite $\mathcal{L}_2$-gain at most `γ_R`; and
3. `networkedRENOp M γ_R σ θ b` is $\mathcal{L}_2$-stable. -/
theorem thm_freeParam_networkedREN
    (M : InterconnectionMatrices nDim mDim qDim rDim)
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    {γ_R : ℝ} (hγ_R : 0 < γ_R) {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ)
    (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) :
    SatisfiesInterconnectionLMI M (alphaWeight M b) (etaGain M γ_R b) γ_R ∧
      HasL2GainLE (networkedRENOp M γ_R σ θ b) γ_R ∧
      IsL2StableOp (networkedRENOp M γ_R σ θ b) := by
  have hReal := isInterconnectionRealization_networkedRENOp M h_vw h_uz hγ_R hσ θ b
  have hDiss : ∀ (i : Fin N)
      (θ_i : RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i))) (γ_i : ℝ),
      IsDissipativeSubOp (renFreeSubOp θ_i γ_i σ) γ_i
        (fun ξ_i ↦ ξ_i ⬝ᵥ (renFreeLyapunovP θ_i γ_i *ᵥ ξ_i)) :=
    fun _ θ_i γ_i ↦ isDissipativeSubOp_renFreeSubOp θ_i γ_i hσ
  obtain ⟨hLMI, hStab⟩ := thm_param_dissipative_family hDiss h_vw h_uz hγ_R θ b hReal
  have hGain := thm_param_dissipative_family_hasL2GainLE hDiss h_vw h_uz hγ_R θ b hReal
    (fun i ↦ by simp only [Pi.zero_apply, Matrix.mulVec_zero, dotProduct_zero])
  exact ⟨hLMI, hGain, hStab⟩

/-- Global $\ell_2$ sequence-norm bound $\|\mathcal{R}[\theta, \gamma_R](\widehat{\mathbf{w}})\|_2
\le \gamma_R \|\widehat{\mathbf{w}}\|_2$ for every $\widehat{\mathbf{w}} \in \ell_2$ and all
unconstrained parameters `θ` and `b`. -/
theorem l2SeqNorm_networkedRENOp_le
    (M : InterconnectionMatrices nDim mDim qDim rDim)
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    {γ_R : ℝ} (hγ_R : 0 < γ_R) {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ)
    (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) {wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))}
    (hw : Memℓp wHat 2) :
    l2SeqNorm (networkedRENOp M γ_R σ θ b wHat) ≤ γ_R * l2SeqNorm wHat :=
  (thm_freeParam_networkedREN M h_vw h_uz hγ_R hσ θ b).2.1.l2SeqNorm_le hγ_R.le hw

/-- **End-to-end fail-safe closed-loop stability of networked REN policies**: for any open-loop
$\mathcal{L}_2$-stable plant `F`, any interconnection `M` satisfying `SatisfiesInputRouting M.mVw`
and `SatisfiesOutputOrtho M.mUz`, any `0 < γ_R`, and any `[0, 1]`-slope-restricted activation `σ`,
the Neur-SLS policy `neurSLSPolicy F (networkedRENOp M γ_R σ θ b)` is causal and renders both
closed-loop maps `closedLoopStateMap` and `closedLoopControlMap` $\mathcal{L}_2$-stable with
nonnegative finite-horizon expected cost for **all** unconstrained parameters `θ` and `b`. -/
theorem thm_closedLoop_l2Stable_networkedREN
    {F : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)))}
    (hF : IsOpenLoopL2Plant F)
    (M : InterconnectionMatrices nDim mDim qDim rDim)
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    {γ_R : ℝ} (hγ_R : 0 < γ_R) {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ)
    (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) :
    let K := neurSLSPolicy F (networkedRENOp M γ_R σ θ b)
    IsCausalFeedbackPolicy K ∧
      IsL2StableOp (closedLoopStateMap F K) ∧
      IsL2StableOp (closedLoopControlMap F K) ∧
      ∀ (𝒟 : MeasureTheory.Measure (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))))
        (T : ℕ)
        (ℓ : (Fin (T + 1) → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
          (Fin (T + 1) → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) → ℝ),
        (∀ xT uT, 0 ≤ ℓ xT uT) → 0 ≤ expectedFiniteHorizonLoss F K 𝒟 T ℓ := by
  intro K
  have hReal := isInterconnectionRealization_networkedRENOp M h_vw h_uz hγ_R hσ θ b
  have hDiss : ∀ (i : Fin N)
      (θ_i : RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i))) (γ_i : ℝ),
      IsDissipativeSubOp (renFreeSubOp θ_i γ_i σ) γ_i
        (fun ξ_i ↦ ξ_i ⬝ᵥ (renFreeLyapunovP θ_i γ_i *ᵥ ξ_i)) :=
    fun _ θ_i γ_i ↦ isDissipativeSubOp_renFreeSubOp θ_i γ_i hσ
  obtain ⟨hStabX, hStabU⟩ :=
    thm_param_dissipative_family_closedLoop hF hDiss h_vw h_uz hγ_R θ b hReal
  exact ⟨isCausalFeedbackPolicy_neurSLSPolicy hF.isStrictlyCausalPlant hReal.isCausalOp,
    hStabX, hStabU, fun 𝒟 T ℓ hℓ ↦ expectedFiniteHorizonLoss_nonneg F K 𝒟 T hℓ⟩

end NetworkedOperator

end Papers.arxiv_2404_02820
