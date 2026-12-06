module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongdan Li, Yawen Sun, Huanshui Zhang, "A
   General Method for Optimal Decentralized Control with Current State/Output Feedback
   Strategy", arXiv:2409.04144 (arXiv:2409.04144v1), https://arxiv.org/abs/2409.04144v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decentralized State-Feedback Formulation, Block Dynamics, and Cost Representations

This module formalizes the decentralized linear-quadratic state-feedback problem, block state and
outer-product dynamics, and quadratic and trace cost representations from Section 2 of Hongdan Li,
Yawen Sun, and Huanshui Zhang, *A General Method for Optimal Decentralized Control with Current
State/Output Feedback Strategy* (`arXiv:2409.04144v1`), under standard Lean axioms on canonical
Mathlib and PaperLib matrix carriers over $\mathbb{R}$. Backward Riccati evaluation and coupled
stationarity conditions are developed in `Papers.arxiv_2409_04144.StateFeedbackStationarity`.

Two subsystem controllers act on partitioned state and input spaces $n_1 \oplus n_2$ and
$m_1 \oplus m_2$ via block-diagonal feedback gains
$K(k) = \mathrm{diag}(K_1(k), K_2(k)) \in M_{(m_1 \oplus m_2) \times (n_1 \oplus n_2)}(\mathbb{R})$.

## Main declarations

- **Problem statement and closed-loop dynamics**:
  - `Papers.arxiv_2409_04144.decentralizedGain`,
    `Papers.arxiv_2409_04144.decentralizedTrajectory`,
    `Papers.arxiv_2409_04144.decentralizedControl`,
    `Papers.arxiv_2409_04144.decentralizedTrajectory_eq_controlTrajectory`.
  - `Papers.arxiv_2409_04144.decentralizedCost`,
    `Papers.arxiv_2409_04144.IsOptimalDecentralizedGain`,
    `Papers.arxiv_2409_04144.IsStepOptimalDecentralizedGain`,
    `Papers.arxiv_2409_04144.isOptimalDecentralizedGain_zero_iff_isStepOptimalDecentralizedGain`.
- **Block state evolution, outer-product Lyapunov equations, and cost representations**:
  - `Papers.arxiv_2409_04144.decentralizedTrajectory₁`,
    `Papers.arxiv_2409_04144.decentralizedTrajectory₂`,
    `Papers.arxiv_2409_04144.decentralizedTrajectory₁_succ`,
    `Papers.arxiv_2409_04144.decentralizedTrajectory₂_succ`,
    `Papers.arxiv_2409_04144.decentralizedTrajectory_blocks_succ`.
  - `Papers.arxiv_2409_04144.stateOuterProd`, `Papers.arxiv_2409_04144.stateOuterProd₁₁`,
    `Papers.arxiv_2409_04144.stateOuterProd₁₂`, `Papers.arxiv_2409_04144.stateOuterProd₂₂`,
    `Papers.arxiv_2409_04144.stateOuterProd_succ`,
    `Papers.arxiv_2409_04144.stateOuterProd₁₁_succ`,
    `Papers.arxiv_2409_04144.stateOuterProd₁₂_succ`,
    `Papers.arxiv_2409_04144.stateOuterProd₂₂_succ`.
  - `Papers.arxiv_2409_04144.decentralizedCost_eq_block_sum`,
    `Papers.arxiv_2409_04144.decentralizedCost_eq_trace`,
    `Papers.arxiv_2409_04144.decentralizedCost_eq_block_trace`.

## Source correspondence

Compiled source `arXivdecentralized08.tex` (`arXiv:2409.04144v1`):
- Section 2.1, Eq.– and Problem 1:
  `decentralizedGain`, `decentralizedTrajectory`, `decentralizedControl`,
  `decentralizedTrajectory_eq_controlTrajectory`, `decentralizedCost`, `decentralizedCost_eq_sum`,
  `IsOptimalDecentralizedGain`, `IsStepOptimalDecentralizedGain`.
- Section 2.2, Eq.:
  `decentralizedTrajectory₁`, `decentralizedTrajectory₂`, `decentralizedTrajectory₁_succ`,
  `decentralizedTrajectory₂_succ`, `decentralizedTrajectory_blocks_succ`.
- Section 2.2, Eq.,,:
  `stateOuterProd`, `stateOuterProd₁₁`, `stateOuterProd₁₂`, `stateOuterProd₂₂`,
  `stateOuterProd_succ`, `stateOuterProd₁₁_succ`, `stateOuterProd₁₂_succ`,
  `stateOuterProd₂₂_succ`.
- Section 2.2, Eq.:
  `decentralizedCost_eq_block_sum` (first equality) and `decentralizedCost_eq_block_trace`
  (repaired second equality), with counterexamples `exists_posSemidef_terminal_term_omission_ne`
  and `exists_posSemidef_untransposed_trace_ne`.

## Formalization Notes

1. **Section 2.2, Eq. (`2.5`), second equality** (`arXiv:2409.04144v1`, p. 3): the printed trace
   expression omits the terminal cost term $\mathrm{tr}(P_{N+1} X(N+1))$ and writes
   $[Q_{12} + K_1(k)^\top R_{12} K_2(k)] X_{12}(k)$ rather than
   $[Q_{12} + K_1(k)^\top R_{12} K_2(k)] X_{12}(k)^\top$. When $n_1 \neq n_2$ the untransposed
   product has incompatible dimensions, and even when $n_1 = n_2$ with positive-semidefinite
   weighting matrices it disagrees with $J_N$ (`exists_posSemidef_terminal_term_omission_ne`,
   `exists_posSemidef_untransposed_trace_ne`). Repaired in `decentralizedCost_eq_block_trace`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2409_04144

/-! ### Private matrix, quadratic-form, and trace helpers -/

section PrivateHelpers

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), Matrix.vecMul_transpose]

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma toBlocks₂₁_of_isSymm {n₁ n₂ : Type*} {S : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hS : S.IsSymm) : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
  ext i j
  simpa [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using
    (congr_fun (congr_fun hS.eq (.inr i)) (.inl j)).symm

private lemma dotProduct_mulVec_fromBlocks_symm {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {S : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hS : S.IsSymm) (x : n₁ ⊕ n₂ → ℝ) :
    x ⬝ᵥ (S *ᵥ x) =
      (x ∘ Sum.inl) ⬝ᵥ (S.toBlocks₁₁ *ᵥ (x ∘ Sum.inl)) +
        2 * ((x ∘ Sum.inl) ⬝ᵥ (S.toBlocks₁₂ *ᵥ (x ∘ Sum.inr))) +
        (x ∘ Sum.inr) ⬝ᵥ (S.toBlocks₂₂ *ᵥ (x ∘ Sum.inr)) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks S]
  rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr,
    dotProduct_add, dotProduct_add, toBlocks₂₁_of_isSymm hS,
    Matrix.dotProduct_mulVec (x ∘ Sum.inr) S.toBlocks₁₂ᵀ (x ∘ Sum.inl), Matrix.vecMul_transpose,
    dotProduct_comm (S.toBlocks₁₂ *ᵥ (x ∘ Sum.inr)) (x ∘ Sum.inl)]
  ring

private lemma trace_mul_vecMulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (v : m → ℝ) (w : n → ℝ) :
    (M * Matrix.vecMulVec v w).trace = w ⬝ᵥ (M *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma transpose_vecMulVec {n m : Type*} (v : n → ℝ) (w : m → ℝ) :
    (Matrix.vecMulVec v w)ᵀ = Matrix.vecMulVec w v := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

end PrivateHelpers

/-! ### Decentralized feedback gains, trajectories, and finite-horizon cost -/

section ProblemFormulation

variable {n₁ n₂ m₁ m₂ : Type*}

/-- Block-diagonal **decentralized state-feedback gain matrix**
$\mathrm{diag}(K_1, K_2) = \begin{bmatrix} K_1 & 0 \\ 0 & K_2 \end{bmatrix}$ acting separately on
the two subsystem state components. -/
@[expose] def decentralizedGain (K₁ : Matrix m₁ n₁ ℝ) (K₂ : Matrix m₂ n₂ ℝ) :
    Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ :=
  Matrix.fromBlocks K₁ 0 0 K₂

/-- Definitional block representation of `decentralizedGain`. -/
theorem decentralizedGain_def (K₁ : Matrix m₁ n₁ ℝ) (K₂ : Matrix m₂ n₂ ℝ) :
    decentralizedGain K₁ K₂ = Matrix.fromBlocks K₁ 0 0 K₂ := rfl

@[simp, grind =] lemma decentralizedGain_apply₁₁ (K₁ : Matrix m₁ n₁ ℝ) (K₂ : Matrix m₂ n₂ ℝ)
    (i : m₁) (j : n₁) : decentralizedGain K₁ K₂ (Sum.inl i) (Sum.inl j) = K₁ i j := rfl

@[simp, grind =] lemma decentralizedGain_apply₁₂ (K₁ : Matrix m₁ n₁ ℝ) (K₂ : Matrix m₂ n₂ ℝ)
    (i : m₁) (j : n₂) : decentralizedGain K₁ K₂ (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp, grind =] lemma decentralizedGain_apply₂₁ (K₁ : Matrix m₁ n₁ ℝ) (K₂ : Matrix m₂ n₂ ℝ)
    (i : m₂) (j : n₁) : decentralizedGain K₁ K₂ (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp, grind =] lemma decentralizedGain_apply₂₂ (K₁ : Matrix m₁ n₁ ℝ) (K₂ : Matrix m₂ n₂ ℝ)
    (i : m₂) (j : n₂) : decentralizedGain K₁ K₂ (Sum.inr i) (Sum.inr j) = K₂ i j := rfl

@[simp, grind =] lemma toBlocks₁₁_decentralizedGain (K₁ : Matrix m₁ n₁ ℝ) (K₂ : Matrix m₂ n₂ ℝ) :
    (decentralizedGain K₁ K₂).toBlocks₁₁ = K₁ := rfl

@[simp, grind =] lemma toBlocks₁₂_decentralizedGain (K₁ : Matrix m₁ n₁ ℝ) (K₂ : Matrix m₂ n₂ ℝ) :
    (decentralizedGain K₁ K₂).toBlocks₁₂ = 0 := rfl

@[simp, grind =] lemma toBlocks₂₁_decentralizedGain (K₁ : Matrix m₁ n₁ ℝ) (K₂ : Matrix m₂ n₂ ℝ) :
    (decentralizedGain K₁ K₂).toBlocks₂₁ = 0 := rfl

@[simp, grind =] lemma toBlocks₂₂_decentralizedGain (K₁ : Matrix m₁ n₁ ℝ) (K₂ : Matrix m₂ n₂ ℝ) :
    (decentralizedGain K₁ K₂).toBlocks₂₂ = K₂ := rfl

@[simp, grind =] lemma decentralizedGain_zero :
    decentralizedGain (0 : Matrix m₁ n₁ ℝ) (0 : Matrix m₂ n₂ ℝ) = 0 := by
  simp [decentralizedGain_def]

@[simp, grind =] lemma transpose_decentralizedGain (K₁ : Matrix m₁ n₁ ℝ) (K₂ : Matrix m₂ n₂ ℝ) :
    (decentralizedGain K₁ K₂)ᵀ = decentralizedGain K₁ᵀ K₂ᵀ := by
  simp [decentralizedGain_def, Matrix.fromBlocks_transpose]

/-- Block-diagonal decentralized gains commute with matrix addition. -/
theorem decentralizedGain_add (K₁ G₁ : Matrix m₁ n₁ ℝ) (K₂ G₂ : Matrix m₂ n₂ ℝ) :
    decentralizedGain (K₁ + G₁) (K₂ + G₂) =
      decentralizedGain K₁ K₂ + decentralizedGain G₁ G₂ := by
  simp [decentralizedGain_def, Matrix.fromBlocks_add]

/-- Block-diagonal decentralized gains commute with scalar multiplication. -/
theorem decentralizedGain_smul (c : ℝ) (K₁ : Matrix m₁ n₁ ℝ) (K₂ : Matrix m₂ n₂ ℝ) :
    decentralizedGain (c • K₁) (c • K₂) = c • decentralizedGain K₁ K₂ := by
  simp [decentralizedGain_def, Matrix.fromBlocks_smul]

/-- Action of `decentralizedGain K₁ K₂` on a partitioned state vector `x : n₁ ⊕ n₂ → ℝ`. -/
theorem decentralizedGain_mulVec [Fintype n₁] [Fintype n₂]
    (K₁ : Matrix m₁ n₁ ℝ) (K₂ : Matrix m₂ n₂ ℝ) (x : n₁ ⊕ n₂ → ℝ) :
    decentralizedGain K₁ K₂ *ᵥ x = Sum.elim (K₁ *ᵥ (x ∘ Sum.inl)) (K₂ *ᵥ (x ∘ Sum.inr)) := by
  simp [decentralizedGain_def, Matrix.fromBlocks_mulVec]

/-- **Decentralized feedback control sequence** $u(k) = \mathrm{diag}(K_1(k), K_2(k))\,x(k)$
associated with gain schedules $(K_1, K_2)$ along a state sequence $x$. -/
@[expose] def decentralizedControl [Fintype n₁] [Fintype n₂]
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ)
    (x : ℕ → n₁ ⊕ n₂ → ℝ) : ℕ → m₁ ⊕ m₂ → ℝ :=
  fun k ↦ decentralizedGain (K₁ k) (K₂ k) *ᵥ x k

/-- Definitional formula for `decentralizedControl`. -/
theorem decentralizedControl_def [Fintype n₁] [Fintype n₂]
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x : ℕ → n₁ ⊕ n₂ → ℝ) :
    decentralizedControl K₁ K₂ x = fun k ↦ decentralizedGain (K₁ k) (K₂ k) *ᵥ x k := rfl

@[simp, grind =] lemma decentralizedControl_apply [Fintype n₁] [Fintype n₂]
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x : ℕ → n₁ ⊕ n₂ → ℝ) (k : ℕ) :
    decentralizedControl K₁ K₂ x k = decentralizedGain (K₁ k) (K₂ k) *ᵥ x k := rfl

/-- First subsystem component $u_1(k) = K_1(k) x_1(k)$ of `decentralizedControl`. -/
theorem decentralizedControl_comp_inl [Fintype n₁] [Fintype n₂]
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x : ℕ → n₁ ⊕ n₂ → ℝ) (k : ℕ) :
    decentralizedControl K₁ K₂ x k ∘ Sum.inl = K₁ k *ᵥ (x k ∘ Sum.inl) := by
  rw [decentralizedControl_apply, decentralizedGain_mulVec, Sum.elim_comp_inl]

/-- Second subsystem component $u_2(k) = K_2(k) x_2(k)$ of `decentralizedControl`. -/
theorem decentralizedControl_comp_inr [Fintype n₁] [Fintype n₂]
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x : ℕ → n₁ ⊕ n₂ → ℝ) (k : ℕ) :
    decentralizedControl K₁ K₂ x k ∘ Sum.inr = K₂ k *ᵥ (x k ∘ Sum.inr) := by
  rw [decentralizedControl_apply, decentralizedGain_mulVec, Sum.elim_comp_inr]

section TrajectoryAndCost

variable [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]

/-- Closed-loop **decentralized state trajectory** $x(k)$ starting from $x(0) = x_0$ and evolving
via $x(k+1) = (A + B\,\mathrm{diag}(K_1(k), K_2(k)))\,x(k)$. -/
@[expose] def decentralizedTrajectory (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ)
    (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) : ℕ → n₁ ⊕ n₂ → ℝ
  | 0 => x₀
  | k + 1 => (A + B * decentralizedGain (K₁ k) (K₂ k)) *ᵥ decentralizedTrajectory A B K₁ K₂ x₀ k

/-- Structural recursion characterization of `decentralizedTrajectory`. -/
theorem decentralizedTrajectory_def (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ)
    (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) :
    decentralizedTrajectory A B K₁ K₂ x₀ =
      Nat.rec x₀ (fun k xk ↦ (A + B * decentralizedGain (K₁ k) (K₂ k)) *ᵥ xk) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => simp only [decentralizedTrajectory, ih]

@[simp, grind =] lemma decentralizedTrajectory_zero (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ)
    (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) :
    decentralizedTrajectory A B K₁ K₂ x₀ 0 = x₀ := rfl

@[simp, grind =] lemma decentralizedTrajectory_succ (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ)
    (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) (k : ℕ) :
    decentralizedTrajectory A B K₁ K₂ x₀ (k + 1) =
      (A + B * decentralizedGain (K₁ k) (K₂ k)) *ᵥ decentralizedTrajectory A B K₁ K₂ x₀ k := rfl

/-- Causality of `decentralizedTrajectory`: the state at step `k` depends only on the feedback
gains at strictly earlier steps `j < k`. -/
theorem decentralizedTrajectory_congr (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) {K₁ K₁' : ℕ → Matrix m₁ n₁ ℝ}
    {K₂ K₂' : ℕ → Matrix m₂ n₂ ℝ} (x₀ : n₁ ⊕ n₂ → ℝ) {k : ℕ}
    (h₁ : ∀ j < k, K₁ j = K₁' j) (h₂ : ∀ j < k, K₂ j = K₂' j) :
    decentralizedTrajectory A B K₁ K₂ x₀ k = decentralizedTrajectory A B K₁' K₂' x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [decentralizedTrajectory_succ, decentralizedTrajectory_succ,
      h₁ k (Nat.lt_succ_self k), h₂ k (Nat.lt_succ_self k),
      ih (fun j hj ↦ h₁ j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ h₂ j (Nat.lt_succ_of_lt hj))]

/-- The closed-loop `decentralizedTrajectory` coincides with the open-loop
`Matrix.controlTrajectory` driven by the feedback control sequence `decentralizedControl`. -/
theorem decentralizedTrajectory_eq_controlTrajectory (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ)
    (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) :
    decentralizedTrajectory A B K₁ K₂ x₀ =
      Matrix.controlTrajectory A B x₀
        (decentralizedControl K₁ K₂ (decentralizedTrajectory A B K₁ K₂ x₀)) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih =>
    rw [Matrix.controlTrajectory_succ, ← ih, decentralizedControl_apply,
      decentralizedTrajectory_succ, Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- Finite-horizon **decentralized quadratic cost functional**
$J_N(K_1, K_2; x_0) = \sum_{k=0}^N (x(k)^\top Q x(k) + u(k)^\top R u(k)) +
x(N+1)^\top P_f x(N+1)$, defined via `Matrix.lqrFiniteCost` at horizon `N + 1`. -/
@[expose]
def decentralizedCost (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (N : ℕ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) : ℝ :=
  Matrix.lqrFiniteCost A B Q R Pf (N + 1) x₀
    (decentralizedControl K₁ K₂ (decentralizedTrajectory A B K₁ K₂ x₀))

/-- Definitional formula for `decentralizedCost` in terms of `Matrix.lqrFiniteCost`. -/
theorem decentralizedCost_def (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (N : ℕ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) :
    decentralizedCost A B Q R Pf N K₁ K₂ x₀ =
      Matrix.lqrFiniteCost A B Q R Pf (N + 1) x₀
        (decentralizedControl K₁ K₂ (decentralizedTrajectory A B K₁ K₂ x₀)) := rfl

/-- Explicit sum expansion of `decentralizedCost` over stages `k ∈ Finset.range (N + 1)` plus the
terminal state penalty at `N + 1`. -/
theorem decentralizedCost_eq_sum (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (N : ℕ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) :
    decentralizedCost A B Q R Pf N K₁ K₂ x₀ =
      (∑ k ∈ Finset.range (N + 1),
          (decentralizedTrajectory A B K₁ K₂ x₀ k ⬝ᵥ
              (Q *ᵥ decentralizedTrajectory A B K₁ K₂ x₀ k) +
            decentralizedControl K₁ K₂ (decentralizedTrajectory A B K₁ K₂ x₀) k ⬝ᵥ
              (R *ᵥ decentralizedControl K₁ K₂ (decentralizedTrajectory A B K₁ K₂ x₀) k))) +
        decentralizedTrajectory A B K₁ K₂ x₀ (N + 1) ⬝ᵥ
          (Pf *ᵥ decentralizedTrajectory A B K₁ K₂ x₀ (N + 1)) := by
  rw [decentralizedCost_def, Matrix.lqrFiniteCost_def,
    ← decentralizedTrajectory_eq_controlTrajectory]

/-- Nonnegativity of `decentralizedCost` when $Q, R, P_f \succeq 0$. -/
theorem decentralizedCost_nonneg (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ} {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hPf : Pf.PosSemidef) (N : ℕ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) :
    0 ≤ decentralizedCost A B Q R Pf N K₁ K₂ x₀ := by
  rw [decentralizedCost_eq_sum]
  exact add_nonneg
    (Finset.sum_nonneg fun k _ ↦ add_nonneg (posSemidef_quad_nonneg hQ _)
      (posSemidef_quad_nonneg hR _))
    (posSemidef_quad_nonneg hPf _)

/-- `decentralizedCost` at horizon `N` depends only on the feedback gains `K₁ k, K₂ k` for
`k ≤ N`. -/
theorem decentralizedCost_congr (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (N : ℕ)
    {K₁ K₁' : ℕ → Matrix m₁ n₁ ℝ} {K₂ K₂' : ℕ → Matrix m₂ n₂ ℝ} (x₀ : n₁ ⊕ n₂ → ℝ)
    (h₁ : ∀ k ≤ N, K₁ k = K₁' k) (h₂ : ∀ k ≤ N, K₂ k = K₂' k) :
    decentralizedCost A B Q R Pf N K₁ K₂ x₀ = decentralizedCost A B Q R Pf N K₁' K₂' x₀ := by
  rw [decentralizedCost_eq_sum, decentralizedCost_eq_sum]
  have hxN : decentralizedTrajectory A B K₁ K₂ x₀ (N + 1) =
      decentralizedTrajectory A B K₁' K₂' x₀ (N + 1) :=
    decentralizedTrajectory_congr A B x₀
      (fun j hj ↦ h₁ j (Nat.lt_succ_iff.mp hj)) (fun j hj ↦ h₂ j (Nat.lt_succ_iff.mp hj))
  rw [hxN]
  refine congrArg (· + _) (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hxk : decentralizedTrajectory A B K₁ K₂ x₀ k =
      decentralizedTrajectory A B K₁' K₂' x₀ k :=
    decentralizedTrajectory_congr A B x₀
      (fun j hj ↦ h₁ j (Nat.le_of_lt (Nat.lt_of_lt_of_le hj hkN)))
      (fun j hj ↦ h₂ j (Nat.le_of_lt (Nat.lt_of_lt_of_le hj hkN)))
  simp only [decentralizedControl_apply, hxk, h₁ k hkN, h₂ k hkN]

/-- **Global optimality** of a decentralized feedback gain schedule `(K₁, K₂)` for initial state
`x₀` over horizon `N`: no alternative decentralized gain schedule `(K₁', K₂')` achieves strictly
smaller `decentralizedCost`. -/
@[expose] def IsOptimalDecentralizedGain (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (N : ℕ) (x₀ : n₁ ⊕ n₂ → ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) : Prop :=
  ∀ (K₁' : ℕ → Matrix m₁ n₁ ℝ) (K₂' : ℕ → Matrix m₂ n₂ ℝ),
    decentralizedCost A B Q R Pf N K₁ K₂ x₀ ≤ decentralizedCost A B Q R Pf N K₁' K₂' x₀

/-- Definitional unfolding of `IsOptimalDecentralizedGain`. -/
theorem isOptimalDecentralizedGain_def (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (N : ℕ) (x₀ : n₁ ⊕ n₂ → ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) :
    IsOptimalDecentralizedGain A B Q R Pf N x₀ K₁ K₂ =
      ∀ K₁' K₂', decentralizedCost A B Q R Pf N K₁ K₂ x₀ ≤
        decentralizedCost A B Q R Pf N K₁' K₂' x₀ := rfl

@[simp, grind =] lemma isOptimalDecentralizedGain_iff {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ} {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ} {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {N : ℕ} {x₀ : n₁ ⊕ n₂ → ℝ} {K₁ : ℕ → Matrix m₁ n₁ ℝ} {K₂ : ℕ → Matrix m₂ n₂ ℝ} :
    IsOptimalDecentralizedGain A B Q R Pf N x₀ K₁ K₂ ↔
      ∀ K₁' K₂', decentralizedCost A B Q R Pf N K₁ K₂ x₀ ≤
        decentralizedCost A B Q R Pf N K₁' K₂' x₀ := Iff.rfl

/-- **Single-step optimality** of a decentralized feedback gain schedule `(K₁, K₂)`: at every stage
`k ≤ N`, `(K₁ k, K₂ k)` minimizes `decentralizedCost` over all stage-`k` gain variations
`(G₁, G₂)` when all gains at stages `j ≠ k` are held fixed. -/
@[expose] def IsStepOptimalDecentralizedGain (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (N : ℕ) (x₀ : n₁ ⊕ n₂ → ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) : Prop :=
  ∀ k ≤ N, ∀ (G₁ : Matrix m₁ n₁ ℝ) (G₂ : Matrix m₂ n₂ ℝ),
    decentralizedCost A B Q R Pf N K₁ K₂ x₀ ≤
      decentralizedCost A B Q R Pf N (Function.update K₁ k G₁) (Function.update K₂ k G₂) x₀

/-- Definitional unfolding of `IsStepOptimalDecentralizedGain`. -/
theorem isStepOptimalDecentralizedGain_def (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (N : ℕ) (x₀ : n₁ ⊕ n₂ → ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) :
    IsStepOptimalDecentralizedGain A B Q R Pf N x₀ K₁ K₂ =
      ∀ k ≤ N, ∀ G₁ G₂,
        decentralizedCost A B Q R Pf N K₁ K₂ x₀ ≤
          decentralizedCost A B Q R Pf N
            (Function.update K₁ k G₁) (Function.update K₂ k G₂) x₀ := rfl

@[simp, grind =] lemma isStepOptimalDecentralizedGain_iff {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ} {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ} {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {N : ℕ} {x₀ : n₁ ⊕ n₂ → ℝ} {K₁ : ℕ → Matrix m₁ n₁ ℝ} {K₂ : ℕ → Matrix m₂ n₂ ℝ} :
    IsStepOptimalDecentralizedGain A B Q R Pf N x₀ K₁ K₂ ↔
      ∀ k ≤ N, ∀ G₁ G₂,
        decentralizedCost A B Q R Pf N K₁ K₂ x₀ ≤
          decentralizedCost A B Q R Pf N
            (Function.update K₁ k G₁) (Function.update K₂ k G₂) x₀ := Iff.rfl

/-- Every globally optimal decentralized gain schedule is single-step optimal at every stage
`k ≤ N`. -/
theorem IsOptimalDecentralizedGain.isStepOptimalDecentralizedGain
    {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ}
    {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {N : ℕ} {x₀ : n₁ ⊕ n₂ → ℝ}
    {K₁ : ℕ → Matrix m₁ n₁ ℝ} {K₂ : ℕ → Matrix m₂ n₂ ℝ}
    (hopt : IsOptimalDecentralizedGain A B Q R Pf N x₀ K₁ K₂) :
    IsStepOptimalDecentralizedGain A B Q R Pf N x₀ K₁ K₂ :=
  fun k _ G₁ G₂ ↦ hopt (Function.update K₁ k G₁) (Function.update K₂ k G₂)

/-- At horizon `N = 0`, global optimality `IsOptimalDecentralizedGain` is equivalent to single-step
optimality `IsStepOptimalDecentralizedGain`. -/
theorem isOptimalDecentralizedGain_zero_iff_isStepOptimalDecentralizedGain
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (x₀ : n₁ ⊕ n₂ → ℝ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) :
    IsOptimalDecentralizedGain A B Q R Pf 0 x₀ K₁ K₂ ↔
      IsStepOptimalDecentralizedGain A B Q R Pf 0 x₀ K₁ K₂ := by
  refine ⟨IsOptimalDecentralizedGain.isStepOptimalDecentralizedGain, fun hstep K₁' K₂' ↦ ?_⟩
  have hcongr : decentralizedCost A B Q R Pf 0
      (Function.update K₁ 0 (K₁' 0)) (Function.update K₂ 0 (K₂' 0)) x₀ =
      decentralizedCost A B Q R Pf 0 K₁' K₂' x₀ :=
    decentralizedCost_congr A B Q R Pf 0 x₀
      (fun k hk ↦ by obtain rfl : k = 0 := Nat.le_zero.mp hk; simp)
      (fun k hk ↦ by obtain rfl : k = 0 := Nat.le_zero.mp hk; simp)
  rw [← hcongr]; exact hstep 0 le_rfl (K₁' 0) (K₂' 0)

end TrajectoryAndCost

end ProblemFormulation

/-! ### Partitioned state evolution, outer-product recursions, and cost representations -/

section BlockDynamicsAndOuterProducts

variable {n₁ n₂ m₁ m₂ : Type*}

/-- First subsystem state trajectory $x_1(k) = x(k) \circ \mathrm{inl} \in \mathbb{R}^{n_1}$. -/
@[expose] def decentralizedTrajectory₁ [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) (k : ℕ) : n₁ → ℝ :=
  decentralizedTrajectory A B K₁ K₂ x₀ k ∘ Sum.inl

/-- Definitional formula for `decentralizedTrajectory₁`. -/
theorem decentralizedTrajectory₁_def [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) (k : ℕ) :
    decentralizedTrajectory₁ A B K₁ K₂ x₀ k =
      decentralizedTrajectory A B K₁ K₂ x₀ k ∘ Sum.inl := rfl

@[simp, grind =] lemma decentralizedTrajectory₁_apply [Fintype n₁] [Fintype n₂]
    [Fintype m₁] [Fintype m₂] (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ)
    (x₀ : n₁ ⊕ n₂ → ℝ) (k : ℕ) (i : n₁) :
    decentralizedTrajectory₁ A B K₁ K₂ x₀ k i =
      decentralizedTrajectory A B K₁ K₂ x₀ k (Sum.inl i) := rfl

@[simp, grind =] lemma decentralizedTrajectory₁_zero [Fintype n₁] [Fintype n₂]
    [Fintype m₁] [Fintype m₂] (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ)
    (x₀ : n₁ ⊕ n₂ → ℝ) :
    decentralizedTrajectory₁ A B K₁ K₂ x₀ 0 = x₀ ∘ Sum.inl := rfl

/-- Second subsystem state trajectory $x_2(k) = x(k) \circ \mathrm{inr} \in \mathbb{R}^{n_2}$. -/
@[expose] def decentralizedTrajectory₂ [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) (k : ℕ) : n₂ → ℝ :=
  decentralizedTrajectory A B K₁ K₂ x₀ k ∘ Sum.inr

/-- Definitional formula for `decentralizedTrajectory₂`. -/
theorem decentralizedTrajectory₂_def [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) (k : ℕ) :
    decentralizedTrajectory₂ A B K₁ K₂ x₀ k =
      decentralizedTrajectory A B K₁ K₂ x₀ k ∘ Sum.inr := rfl

@[simp, grind =] lemma decentralizedTrajectory₂_apply [Fintype n₁] [Fintype n₂]
    [Fintype m₁] [Fintype m₂] (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ)
    (x₀ : n₁ ⊕ n₂ → ℝ) (k : ℕ) (j : n₂) :
    decentralizedTrajectory₂ A B K₁ K₂ x₀ k j =
      decentralizedTrajectory A B K₁ K₂ x₀ k (Sum.inr j) := rfl

@[simp, grind =] lemma decentralizedTrajectory₂_zero [Fintype n₁] [Fintype n₂]
    [Fintype m₁] [Fintype m₂] (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ)
    (x₀ : n₁ ⊕ n₂ → ℝ) :
    decentralizedTrajectory₂ A B K₁ K₂ x₀ 0 = x₀ ∘ Sum.inr := rfl

private lemma closedLoop_eq_fromBlocks [Fintype m₁] [Fintype m₂]
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (G₁ : Matrix m₁ n₁ ℝ) (G₂ : Matrix m₂ n₂ ℝ) :
    A + B * decentralizedGain G₁ G₂ =
      Matrix.fromBlocks
        (A.toBlocks₁₁ + B.toBlocks₁₁ * G₁) (A.toBlocks₁₂ + B.toBlocks₁₂ * G₂)
        (A.toBlocks₂₁ + B.toBlocks₂₁ * G₁) (A.toBlocks₂₂ + B.toBlocks₂₂ * G₂) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks A, ← Matrix.fromBlocks_toBlocks B]
  simp [decentralizedGain_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]

private lemma stage_matrix_blocks [Fintype m₁] [Fintype m₂]
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (G₁ : Matrix m₁ n₁ ℝ) (G₂ : Matrix m₂ n₂ ℝ) :
    Q + (decentralizedGain G₁ G₂)ᵀ * R * decentralizedGain G₁ G₂ =
      Matrix.fromBlocks
        (Q.toBlocks₁₁ + G₁ᵀ * R.toBlocks₁₁ * G₁)
        (Q.toBlocks₁₂ + G₁ᵀ * R.toBlocks₁₂ * G₂)
        (Q.toBlocks₂₁ + G₂ᵀ * R.toBlocks₂₁ * G₁)
        (Q.toBlocks₂₂ + G₂ᵀ * R.toBlocks₂₂ * G₂) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks Q, ← Matrix.fromBlocks_toBlocks R]
  simp [decentralizedGain_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add]

/-- Block evolution of the first subsystem state $x_1(k+1) = (A_{11} + B_{11} K_1(k)) x_1(k) +
(A_{12} + B_{12} K_2(k)) x_2(k)$. -/
theorem decentralizedTrajectory₁_succ [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) (k : ℕ) :
    decentralizedTrajectory₁ A B K₁ K₂ x₀ (k + 1) =
      (A.toBlocks₁₁ + B.toBlocks₁₁ * K₁ k) *ᵥ decentralizedTrajectory₁ A B K₁ K₂ x₀ k +
        (A.toBlocks₁₂ + B.toBlocks₁₂ * K₂ k) *ᵥ decentralizedTrajectory₂ A B K₁ K₂ x₀ k := by
  rw [decentralizedTrajectory₁_def, decentralizedTrajectory_succ, closedLoop_eq_fromBlocks,
    Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, ← decentralizedTrajectory₁_def,
    ← decentralizedTrajectory₂_def]

/-- Block evolution of the second subsystem state $x_2(k+1) = (A_{21} + B_{21} K_1(k)) x_1(k) +
(A_{22} + B_{22} K_2(k)) x_2(k)$. -/
theorem decentralizedTrajectory₂_succ [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) (k : ℕ) :
    decentralizedTrajectory₂ A B K₁ K₂ x₀ (k + 1) =
      (A.toBlocks₂₁ + B.toBlocks₂₁ * K₁ k) *ᵥ decentralizedTrajectory₁ A B K₁ K₂ x₀ k +
        (A.toBlocks₂₂ + B.toBlocks₂₂ * K₂ k) *ᵥ decentralizedTrajectory₂ A B K₁ K₂ x₀ k := by
  rw [decentralizedTrajectory₂_def, decentralizedTrajectory_succ, closedLoop_eq_fromBlocks,
    Matrix.fromBlocks_mulVec, Sum.elim_comp_inr, ← decentralizedTrajectory₁_def,
    ← decentralizedTrajectory₂_def]

/-- Coupled two-block closed-loop state evolution system for $(x_1(k+1), x_2(k+1))$. -/
theorem decentralizedTrajectory_blocks_succ [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) (k : ℕ) :
    decentralizedTrajectory₁ A B K₁ K₂ x₀ (k + 1) =
        (A.toBlocks₁₁ + B.toBlocks₁₁ * K₁ k) *ᵥ decentralizedTrajectory₁ A B K₁ K₂ x₀ k +
          (A.toBlocks₁₂ + B.toBlocks₁₂ * K₂ k) *ᵥ decentralizedTrajectory₂ A B K₁ K₂ x₀ k ∧
      decentralizedTrajectory₂ A B K₁ K₂ x₀ (k + 1) =
        (A.toBlocks₂₁ + B.toBlocks₂₁ * K₁ k) *ᵥ decentralizedTrajectory₁ A B K₁ K₂ x₀ k +
          (A.toBlocks₂₂ + B.toBlocks₂₂ * K₂ k) *ᵥ decentralizedTrajectory₂ A B K₁ K₂ x₀ k :=
  ⟨decentralizedTrajectory₁_succ A B K₁ K₂ x₀ k, decentralizedTrajectory₂_succ A B K₁ K₂ x₀ k⟩

/-- **State outer-product matrix** $X = x x^\top \in M_n(\mathbb{R})$ with $(i, j)$-entry
$x_i x_j$. -/
@[expose] def stateOuterProd {n : Type*} (x : n → ℝ) : Matrix n n ℝ := Matrix.vecMulVec x x

/-- Definitional formula for `stateOuterProd`. -/
theorem stateOuterProd_def {n : Type*} (x : n → ℝ) :
    stateOuterProd x = Matrix.vecMulVec x x := rfl

@[simp, grind =] lemma stateOuterProd_apply {n : Type*} (x : n → ℝ) (i j : n) :
    stateOuterProd x i j = x i * x j := rfl

/-- `stateOuterProd x` is always symmetric. -/
theorem isSymm_stateOuterProd {n : Type*} (x : n → ℝ) : (stateOuterProd x).IsSymm := by
  ext i j; simp [mul_comm]

/-- `stateOuterProd x` is always positive semidefinite. -/
theorem posSemidef_stateOuterProd {n : Type*} [Finite n] (x : n → ℝ) :
    (stateOuterProd x).PosSemidef := by
  cases nonempty_fintype n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_stateOuterProd x)) fun v ↦ ?_
  have hsq : v ⬝ᵥ (stateOuterProd x *ᵥ v) = (x ⬝ᵥ v) ^ 2 := by
    simp only [stateOuterProd_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simpa only [star_trivial, hsq] using sq_nonneg (x ⬝ᵥ v)

/-- Upper-left subsystem outer product $X_{11} = x_1 x_1^\top \in M_{n_1}(\mathbb{R})$. -/
@[expose] def stateOuterProd₁₁ (x : n₁ ⊕ n₂ → ℝ) : Matrix n₁ n₁ ℝ :=
  Matrix.vecMulVec (x ∘ Sum.inl) (x ∘ Sum.inl)

/-- Definitional formula for `stateOuterProd₁₁`. -/
theorem stateOuterProd₁₁_def (x : n₁ ⊕ n₂ → ℝ) :
    stateOuterProd₁₁ x = Matrix.vecMulVec (x ∘ Sum.inl) (x ∘ Sum.inl) := rfl

@[simp, grind =] lemma stateOuterProd₁₁_apply (x : n₁ ⊕ n₂ → ℝ) (i j : n₁) :
    stateOuterProd₁₁ x i j = x (Sum.inl i) * x (Sum.inl j) := rfl

/-- Cross-subsystem outer product $X_{12} = x_1 x_2^\top \in M_{n_1 \times n_2}(\mathbb{R})$. -/
@[expose] def stateOuterProd₁₂ (x : n₁ ⊕ n₂ → ℝ) : Matrix n₁ n₂ ℝ :=
  Matrix.vecMulVec (x ∘ Sum.inl) (x ∘ Sum.inr)

/-- Definitional formula for `stateOuterProd₁₂`. -/
theorem stateOuterProd₁₂_def (x : n₁ ⊕ n₂ → ℝ) :
    stateOuterProd₁₂ x = Matrix.vecMulVec (x ∘ Sum.inl) (x ∘ Sum.inr) := rfl

@[simp, grind =] lemma stateOuterProd₁₂_apply (x : n₁ ⊕ n₂ → ℝ) (i : n₁) (j : n₂) :
    stateOuterProd₁₂ x i j = x (Sum.inl i) * x (Sum.inr j) := rfl

/-- Lower-right subsystem outer product $X_{22} = x_2 x_2^\top \in M_{n_2}(\mathbb{R})$. -/
@[expose] def stateOuterProd₂₂ (x : n₁ ⊕ n₂ → ℝ) : Matrix n₂ n₂ ℝ :=
  Matrix.vecMulVec (x ∘ Sum.inr) (x ∘ Sum.inr)

/-- Definitional formula for `stateOuterProd₂₂`. -/
theorem stateOuterProd₂₂_def (x : n₁ ⊕ n₂ → ℝ) :
    stateOuterProd₂₂ x = Matrix.vecMulVec (x ∘ Sum.inr) (x ∘ Sum.inr) := rfl

@[simp, grind =] lemma stateOuterProd₂₂_apply (x : n₁ ⊕ n₂ → ℝ) (i j : n₂) :
    stateOuterProd₂₂ x i j = x (Sum.inr i) * x (Sum.inr j) := rfl

@[simp, grind =] lemma toBlocks₁₁_stateOuterProd (x : n₁ ⊕ n₂ → ℝ) :
    (stateOuterProd x).toBlocks₁₁ = stateOuterProd₁₁ x := rfl

@[simp, grind =] lemma toBlocks₁₂_stateOuterProd (x : n₁ ⊕ n₂ → ℝ) :
    (stateOuterProd x).toBlocks₁₂ = stateOuterProd₁₂ x := rfl

@[simp, grind =] lemma toBlocks₂₁_stateOuterProd (x : n₁ ⊕ n₂ → ℝ) :
    (stateOuterProd x).toBlocks₂₁ = (stateOuterProd₁₂ x)ᵀ := by
  ext i j; simp [Matrix.toBlocks₂₁, mul_comm]

@[simp, grind =] lemma toBlocks₂₂_stateOuterProd (x : n₁ ⊕ n₂ → ℝ) :
    (stateOuterProd x).toBlocks₂₂ = stateOuterProd₂₂ x := rfl

/-- Partitioned block decomposition $X = \begin{bmatrix} X_{11} & X_{12} \\ X_{12}^\top & X_{22}
\end{bmatrix}$ of `stateOuterProd`. -/
theorem stateOuterProd_eq_fromBlocks (x : n₁ ⊕ n₂ → ℝ) :
    stateOuterProd x =
      Matrix.fromBlocks (stateOuterProd₁₁ x) (stateOuterProd₁₂ x)
        (stateOuterProd₁₂ x)ᵀ (stateOuterProd₂₂ x) := by
  ext (i | i) (j | j) <;> simp [mul_comm]

/-- Congruence of `stateOuterProd` under linear transformation: $(F x)(F x)^\top = F (x x^\top)
F^\top$. -/
theorem stateOuterProd_mulVec {n m : Type*} [Fintype n] (F : Matrix m n ℝ) (x : n → ℝ) :
    stateOuterProd (F *ᵥ x) = F * stateOuterProd x * Fᵀ := by
  ext i j
  simp only [stateOuterProd_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

section OuterProductAndCost

variable [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]

/-- Closed-loop Lyapunov evolution of the full state outer product:
$X(k+1) = (A + B K(k))\,X(k)\,(A + B K(k))^\top$. -/
theorem stateOuterProd_succ (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ)
    (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) (k : ℕ) :
    stateOuterProd (decentralizedTrajectory A B K₁ K₂ x₀ (k + 1)) =
      (A + B * decentralizedGain (K₁ k) (K₂ k)) *
        stateOuterProd (decentralizedTrajectory A B K₁ K₂ x₀ k) *
        (A + B * decentralizedGain (K₁ k) (K₂ k))ᵀ := by
  rw [decentralizedTrajectory_succ, stateOuterProd_mulVec]

/-- Four-term block recursion for the upper-left subsystem outer product $X_{11}(k+1)$. -/
theorem stateOuterProd₁₁_succ (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ)
    (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) (k : ℕ) :
    stateOuterProd₁₁ (decentralizedTrajectory A B K₁ K₂ x₀ (k + 1)) =
      let xk := decentralizedTrajectory A B K₁ K₂ x₀ k
      (A.toBlocks₁₁ + B.toBlocks₁₁ * K₁ k) * stateOuterProd₁₁ xk *
          (A.toBlocks₁₁ + B.toBlocks₁₁ * K₁ k)ᵀ +
        (A.toBlocks₁₁ + B.toBlocks₁₁ * K₁ k) * stateOuterProd₁₂ xk *
          (A.toBlocks₁₂ + B.toBlocks₁₂ * K₂ k)ᵀ +
        (A.toBlocks₁₂ + B.toBlocks₁₂ * K₂ k) * (stateOuterProd₁₂ xk)ᵀ *
          (A.toBlocks₁₁ + B.toBlocks₁₁ * K₁ k)ᵀ +
        (A.toBlocks₁₂ + B.toBlocks₁₂ * K₂ k) * stateOuterProd₂₂ xk *
          (A.toBlocks₁₂ + B.toBlocks₁₂ * K₂ k)ᵀ := by
  dsimp only
  rw [← toBlocks₁₁_stateOuterProd, stateOuterProd_succ, closedLoop_eq_fromBlocks,
    stateOuterProd_eq_fromBlocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.add_mul (_ * _) (_ * _), Matrix.add_mul (_ * _) (_ * _)]
  abel

/-- Four-term block recursion for the cross-subsystem outer product $X_{12}(k+1)$. -/
theorem stateOuterProd₁₂_succ (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ)
    (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) (k : ℕ) :
    stateOuterProd₁₂ (decentralizedTrajectory A B K₁ K₂ x₀ (k + 1)) =
      let xk := decentralizedTrajectory A B K₁ K₂ x₀ k
      (A.toBlocks₁₁ + B.toBlocks₁₁ * K₁ k) * stateOuterProd₁₁ xk *
          (A.toBlocks₂₁ + B.toBlocks₂₁ * K₁ k)ᵀ +
        (A.toBlocks₁₁ + B.toBlocks₁₁ * K₁ k) * stateOuterProd₁₂ xk *
          (A.toBlocks₂₂ + B.toBlocks₂₂ * K₂ k)ᵀ +
        (A.toBlocks₁₂ + B.toBlocks₁₂ * K₂ k) * (stateOuterProd₁₂ xk)ᵀ *
          (A.toBlocks₂₁ + B.toBlocks₂₁ * K₁ k)ᵀ +
        (A.toBlocks₁₂ + B.toBlocks₁₂ * K₂ k) * stateOuterProd₂₂ xk *
          (A.toBlocks₂₂ + B.toBlocks₂₂ * K₂ k)ᵀ := by
  dsimp only
  rw [← toBlocks₁₂_stateOuterProd, stateOuterProd_succ, closedLoop_eq_fromBlocks,
    stateOuterProd_eq_fromBlocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.add_mul (_ * _) (_ * _), Matrix.add_mul (_ * _) (_ * _)]
  abel

/-- Four-term block recursion for the lower-right subsystem outer product $X_{22}(k+1)$. -/
theorem stateOuterProd₂₂_succ (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ)
    (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) (k : ℕ) :
    stateOuterProd₂₂ (decentralizedTrajectory A B K₁ K₂ x₀ (k + 1)) =
      let xk := decentralizedTrajectory A B K₁ K₂ x₀ k
      (A.toBlocks₂₁ + B.toBlocks₂₁ * K₁ k) * stateOuterProd₁₁ xk *
          (A.toBlocks₂₁ + B.toBlocks₂₁ * K₁ k)ᵀ +
        (A.toBlocks₂₁ + B.toBlocks₂₁ * K₁ k) * stateOuterProd₁₂ xk *
          (A.toBlocks₂₂ + B.toBlocks₂₂ * K₂ k)ᵀ +
        (A.toBlocks₂₂ + B.toBlocks₂₂ * K₂ k) * (stateOuterProd₁₂ xk)ᵀ *
          (A.toBlocks₂₁ + B.toBlocks₂₁ * K₁ k)ᵀ +
        (A.toBlocks₂₂ + B.toBlocks₂₂ * K₂ k) * stateOuterProd₂₂ xk *
          (A.toBlocks₂₂ + B.toBlocks₂₂ * K₂ k)ᵀ := by
  dsimp only
  rw [← toBlocks₂₂_stateOuterProd, stateOuterProd_succ, closedLoop_eq_fromBlocks,
    stateOuterProd_eq_fromBlocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₂,
    Matrix.add_mul (_ * _) (_ * _), Matrix.add_mul (_ * _) (_ * _)]
  abel

/-- **Block-expanded quadratic sum representation** of `decentralizedCost` for symmetric weighting
matrices $Q$ and $R$. -/
theorem decentralizedCost_eq_block_sum (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (N : ℕ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) :
    decentralizedCost A B Q R Pf N K₁ K₂ x₀ =
      (∑ k ∈ Finset.range (N + 1),
          (decentralizedTrajectory₁ A B K₁ K₂ x₀ k ⬝ᵥ
              ((Q.toBlocks₁₁ + (K₁ k)ᵀ * R.toBlocks₁₁ * K₁ k) *ᵥ
                decentralizedTrajectory₁ A B K₁ K₂ x₀ k) +
            2 * (decentralizedTrajectory₁ A B K₁ K₂ x₀ k ⬝ᵥ
              ((Q.toBlocks₁₂ + (K₁ k)ᵀ * R.toBlocks₁₂ * K₂ k) *ᵥ
                decentralizedTrajectory₂ A B K₁ K₂ x₀ k)) +
            decentralizedTrajectory₂ A B K₁ K₂ x₀ k ⬝ᵥ
              ((Q.toBlocks₂₂ + (K₂ k)ᵀ * R.toBlocks₂₂ * K₂ k) *ᵥ
                decentralizedTrajectory₂ A B K₁ K₂ x₀ k))) +
        decentralizedTrajectory A B K₁ K₂ x₀ (N + 1) ⬝ᵥ
          (Pf *ᵥ decentralizedTrajectory A B K₁ K₂ x₀ (N + 1)) := by
  rw [decentralizedCost_eq_sum]
  refine congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ ?_)
  let Kk := decentralizedGain (K₁ k) (K₂ k)
  let xk := decentralizedTrajectory A B K₁ K₂ x₀ k
  have hstage : xk ⬝ᵥ (Q *ᵥ xk) + (Kk *ᵥ xk) ⬝ᵥ (R *ᵥ (Kk *ᵥ xk)) =
      xk ⬝ᵥ ((Q + Kkᵀ * R * Kk) *ᵥ xk) := by
    rw [Matrix.add_mulVec, dotProduct_add, dotProduct_transpose_mul_mul_mulVec]
  have hSsymm : (Q + Kkᵀ * R * Kk).IsSymm := hQ.add (isSymm_transpose_mul_mul Kk hR)
  change xk ⬝ᵥ (Q *ᵥ xk) + (Kk *ᵥ xk) ⬝ᵥ (R *ᵥ (Kk *ᵥ xk)) = _
  rw [hstage, dotProduct_mulVec_fromBlocks_symm hSsymm xk, stage_matrix_blocks Q R (K₁ k) (K₂ k),
    Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₂,
    ← decentralizedTrajectory₁_def, ← decentralizedTrajectory₂_def]

/-- **Full-state trace representation** of `decentralizedCost`, including the terminal trace term
$\mathrm{tr}(P_f\,X(N+1))$. -/
theorem decentralizedCost_eq_trace (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (N : ℕ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) :
    decentralizedCost A B Q R Pf N K₁ K₂ x₀ =
      (∑ k ∈ Finset.range (N + 1),
          ((Q + (decentralizedGain (K₁ k) (K₂ k))ᵀ * R * decentralizedGain (K₁ k) (K₂ k)) *
            stateOuterProd (decentralizedTrajectory A B K₁ K₂ x₀ k)).trace) +
        (Pf * stateOuterProd (decentralizedTrajectory A B K₁ K₂ x₀ (N + 1))).trace := by
  rw [decentralizedCost_eq_sum]
  simp only [stateOuterProd_def, trace_mul_vecMulVec]
  refine congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [decentralizedControl_apply, Matrix.add_mulVec, dotProduct_add,
    dotProduct_transpose_mul_mul_mulVec]

/-- **Repaired block trace representation** of `decentralizedCost` for symmetric weighting matrices
$Q$ and $R$, pairing the $(1, 2)$ block $Q_{12} + K_1(k)^\top R_{12} K_2(k)$ with
$X_{12}(k)^\top = x_2(k) x_1(k)^\top$ and retaining the terminal penalty
$\mathrm{tr}(P_f\,X(N+1))$. -/
theorem decentralizedCost_eq_block_trace (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (N : ℕ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) :
    decentralizedCost A B Q R Pf N K₁ K₂ x₀ =
      (∑ k ∈ Finset.range (N + 1),
          (((Q.toBlocks₁₁ + (K₁ k)ᵀ * R.toBlocks₁₁ * K₁ k) *
              stateOuterProd₁₁ (decentralizedTrajectory A B K₁ K₂ x₀ k)).trace +
            2 * ((Q.toBlocks₁₂ + (K₁ k)ᵀ * R.toBlocks₁₂ * K₂ k) *
              (stateOuterProd₁₂ (decentralizedTrajectory A B K₁ K₂ x₀ k))ᵀ).trace +
            ((Q.toBlocks₂₂ + (K₂ k)ᵀ * R.toBlocks₂₂ * K₂ k) *
              stateOuterProd₂₂ (decentralizedTrajectory A B K₁ K₂ x₀ k)).trace)) +
        (Pf * stateOuterProd (decentralizedTrajectory A B K₁ K₂ x₀ (N + 1))).trace := by
  rw [decentralizedCost_eq_block_sum A B hQ hR Pf N K₁ K₂ x₀]
  simp only [stateOuterProd₁₁_def, stateOuterProd₁₂_def, stateOuterProd₂₂_def, stateOuterProd_def,
    transpose_vecMulVec, trace_mul_vecMulVec, decentralizedTrajectory₁_def,
    decentralizedTrajectory₂_def]

end OuterProductAndCost

end BlockDynamicsAndOuterProducts

/-! ### Source discrepancy witnesses on positive-semidefinite carriers -/

section DiscrepancyWitnesses

/-- On `Fin 1 ⊕ Fin 1` with positive-semidefinite matrices $Q = 0$, $R = 0$, and $P_f = I$,
omitting the terminal trace term $\mathrm{tr}(P_f\,X(N+1))$ from the trace cost formula yields `0`
while the actual cost `decentralizedCost` equals `2`. -/
theorem exists_posSemidef_terminal_term_omission_ne :
    ∃ (A B Q R Pf : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (K₁ K₂ : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (x₀ : Fin 1 ⊕ Fin 1 → ℝ),
      Q.PosSemidef ∧ R.PosSemidef ∧ Pf.PosSemidef ∧
        decentralizedCost A B Q R Pf 0 K₁ K₂ x₀ ≠
          ∑ k ∈ Finset.range 1,
            (((Q.toBlocks₁₁ + (K₁ k)ᵀ * R.toBlocks₁₁ * K₁ k) *
                stateOuterProd₁₁ (decentralizedTrajectory A B K₁ K₂ x₀ k)).trace +
              2 * ((Q.toBlocks₁₂ + (K₁ k)ᵀ * R.toBlocks₁₂ * K₂ k) *
                (stateOuterProd₁₂ (decentralizedTrajectory A B K₁ K₂ x₀ k))ᵀ).trace +
              ((Q.toBlocks₂₂ + (K₂ k)ᵀ * R.toBlocks₂₂ * K₂ k) *
                stateOuterProd₂₂ (decentralizedTrajectory A B K₁ K₂ x₀ k)).trace) := by
  refine ⟨1, 0, 0, 0, 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1,
    Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, Matrix.PosSemidef.one, ?_⟩
  rw [decentralizedCost_eq_sum]
  have h11 : (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).toBlocks₁₁ = 0 := rfl
  have h12 : (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).toBlocks₁₂ = 0 := rfl
  have h22 : (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).toBlocks₂₂ = 0 := rfl
  simp [h11, h12, h22, Matrix.one_mulVec, dotProduct]

/-- Even when $n_1 = n_2 = \mathrm{Fin}\,2$ (so the untransposed product $Q_{12} X_{12}$ is
well-typed) and $P_f = 0$, there exist positive-semidefinite matrices $Q, R, P_f \succeq 0$ for
which replacing $X_{12}(k)^\top$ by $X_{12}(k)$ in the block trace formula disagrees with
`decentralizedCost`. -/
theorem exists_posSemidef_untransposed_trace_ne :
    ∃ (A B Q R Pf : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
      (K₁ K₂ : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (x₀ : Fin 2 ⊕ Fin 2 → ℝ),
      Q.PosSemidef ∧ R.PosSemidef ∧ Pf.PosSemidef ∧
        decentralizedCost A B Q R Pf 0 K₁ K₂ x₀ ≠
          (∑ k ∈ Finset.range 1,
              (((Q.toBlocks₁₁ + (K₁ k)ᵀ * R.toBlocks₁₁ * K₁ k) *
                  stateOuterProd₁₁ (decentralizedTrajectory A B K₁ K₂ x₀ k)).trace +
                2 * ((Q.toBlocks₁₂ + (K₁ k)ᵀ * R.toBlocks₁₂ * K₂ k) *
                  stateOuterProd₁₂ (decentralizedTrajectory A B K₁ K₂ x₀ k)).trace +
                ((Q.toBlocks₂₂ + (K₂ k)ᵀ * R.toBlocks₂₂ * K₂ k) *
                  stateOuterProd₂₂ (decentralizedTrajectory A B K₁ K₂ x₀ k)).trace)) +
            (Pf * stateOuterProd (decentralizedTrajectory A B K₁ K₂ x₀ 1)).trace := by
  let Q₁₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0
  let Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks ((2 : ℝ) • 1) Q₁₂ Q₁₂ᵀ ((2 : ℝ) • 1)
  let x₀ : Fin 2 ⊕ Fin 2 → ℝ :=
    Sum.elim (fun i ↦ if i = 0 then (1 : ℝ) else 0) (fun j ↦ if j = 1 then (1 : ℝ) else 0)
  have hQsymm : Q.IsSymm := by simp [Q, Matrix.IsSymm, Matrix.fromBlocks_transpose]
  have hQpsd : Q.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hQsymm) fun v ↦ ?_
    simp only [star_trivial]
    rw [dotProduct_mulVec_fromBlocks_symm hQsymm v]
    simp only [Q, Q₁₂, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₂, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two,
      Function.comp_apply]
    norm_num
    nlinarith [sq_nonneg (v (Sum.inl 0) + v (Sum.inr 1)), sq_nonneg (v (Sum.inl 0)),
      sq_nonneg (v (Sum.inl 1)), sq_nonneg (v (Sum.inr 0)), sq_nonneg (v (Sum.inr 1))]
  refine ⟨0, 0, Q, 0, 0, fun _ ↦ 0, fun _ ↦ 0, x₀, hQpsd, Matrix.PosSemidef.zero,
    Matrix.PosSemidef.zero, ?_⟩
  rw [decentralizedCost_eq_block_trace 0 0 hQsymm Matrix.isSymm_zero 0 0 (fun _ ↦ 0) (fun _ ↦ 0)
    x₀]
  simp only [Finset.sum_range_one, decentralizedTrajectory_zero, Matrix.zero_mul, Q, Q₁₂, x₀,
    Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₂,
    stateOuterProd₁₁, stateOuterProd₁₂, stateOuterProd₂₂, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  norm_num
end DiscrepancyWitnesses

end Papers.arxiv_2409_04144
