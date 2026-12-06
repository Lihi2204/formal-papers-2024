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

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Decentralized Output-Feedback Linear Quadratic Control

This module formalizes the output-feedback extension (Section 3.3) of Hongdan Li, Yawen Sun, and
Huanshui Zhang, *A General Method for Optimal Decentralized Control with Current State/Output
Feedback Strategy* (`arXiv:2409.04144v1`), under standard Lean axioms.

Two decentralized controllers receive private measurements $y_i(k) = H_i x_i(k)$ ($i = 1, 2$),
assembled via $H = \mathrm{diag}(H_1, H_2)$, and apply linear output feedback
$u_i(k) = K_i^y(k) y_i(k)$, giving effective block-diagonal state feedback $K(k) = K^y(k) H$.

## Main declarations

- `Papers.arxiv_2409_04144.outputMatrix`, `Papers.arxiv_2409_04144.outputGain`,
  `Papers.arxiv_2409_04144.outputFeedbackGain`,
  `Papers.arxiv_2409_04144.outputFeedbackGain_eq_fromBlocks`.
- `Papers.arxiv_2409_04144.outputSignal`, `Papers.arxiv_2409_04144.outputControl`,
  `Papers.arxiv_2409_04144.outputTrajectory`, `Papers.arxiv_2409_04144.outputCost`,
  `Papers.arxiv_2409_04144.outputTrajectory_eq_controlTrajectory`.
- `Papers.arxiv_2409_04144.IsOptimalOutputGain`,
  `Papers.arxiv_2409_04144.IsStepOptimalOutputGain`.
- `Papers.arxiv_2409_04144.outputOuterProd`, `Papers.arxiv_2409_04144.outputOuterProd_succ`.
- `Papers.arxiv_2409_04144.outputRiccatiStep`,
  `Papers.arxiv_2409_04144.outputBackwardRiccati`,
  `Papers.arxiv_2409_04144.outputCost_eq_outputBackwardRiccati`,
  `Papers.arxiv_2409_04144.outputHamiltonian`,
  `Papers.arxiv_2409_04144.outputUpsilonMat`, `Papers.arxiv_2409_04144.outputMMat`.
- `Papers.arxiv_2409_04144.outputOptExpr₁`, `Papers.arxiv_2409_04144.outputOptExpr₁_def`,
  `Papers.arxiv_2409_04144.outputOptExpr₂`, `Papers.arxiv_2409_04144.outputOptExpr₂_def`,
  `Papers.arxiv_2409_04144.outputOptEq₁`, `Papers.arxiv_2409_04144.outputOptEq₂`,
  `Papers.arxiv_2409_04144.outputOptEqs_of_isStepOptimalOutputGain`,
  `Papers.arxiv_2409_04144.outputOptEqs_of_isOptimalOutputGain`,
  `Papers.arxiv_2409_04144.isStepOptimalOutputGain_iff_outputOptEqs`,
  `Papers.arxiv_2409_04144.isOptimalOutputGain_zero_iff`,
  `Papers.arxiv_2409_04144.outputOptEqs_stateFeedback_specialCase`.
- `Papers.arxiv_2409_04144.outputFeedback_intended_domain_witness`,
  `Papers.arxiv_2409_04144.outputOptEq₂_literal_X₁₁_counterexample`.

## Source correspondence

Section 3.3 of `arXivdecentralized08.tex` (`arXiv:2409.04144v1`):
- Output model (`o1`–`o2`) and block $H$, $K^y(k)$: `outputMatrix`, `outputGain`,
  `outputFeedbackGain`, `outputSignal`, `outputControl`, `outputTrajectory`, `outputCost`.
- Outer-product dynamics (`s1`): `outputOuterProd`, `outputOuterProd_succ`.
- Hamiltonian and backward Riccati recursion (`o3.3`–`o3.5`): `outputHamiltonian`,
  `outputUpsilonMat`, `outputMMat`, `outputRiccatiStep`, `outputBackwardRiccati`.
- Necessary and step-optimal equations: `outputOptExpr₁`, `outputOptExpr₂`, `outputOptEq₁`,
  `outputOptEq₂`, `outputOptEqs_of_isOptimalOutputGain`,
  `isStepOptimalOutputGain_iff_outputOptEqs`.

## Formalization Notes

- In the output-equation statement (`o1`, `arXiv:2409.04144v1`), $y_i(k) = H_i x(k)$ is written
  with $x(k)$, whereas the block matrix $H = \mathrm{diag}(H_1, H_2)$ and optimality equations
  require $H_i$ to act on the $i$-th substate $x_i(k)$.
- In the expanded derivative lines for $K_1^y(k)$ and $K_2^y(k)$ (`arXiv:2409.04144v1`), several
  occurrences of $(P_{12}^y(k+1))'$ omit the transpose on the off-diagonal block $P_{12}^y(k+1)$
  (which equals $P_{21}^y(k+1)$ by symmetry).
- In the second optimality equation (`arXiv:2409.04144v1`), the leading term prints
  $\Upsilon_{12}^{y\prime} K_1^y H_1 X_{11} H_2'$ with $X_{11}$ in place of $X_{12}$; see
  `outputOptEq₂_literal_X₁₁_counterexample` for an explicit counterexample at a globally optimal
  controller.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2409_04144

/-! ### Private algebraic helpers -/

section PrivateHelpers

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) :
    (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), Matrix.vecMul_transpose]

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma quad_add_smul {m : Type*} [Fintype m] {S : Matrix m m ℝ} (hS : S.IsSymm)
    (v δ : m → ℝ) (t : ℝ) :
    (v + t • δ) ⬝ᵥ (S *ᵥ (v + t • δ)) =
      v ⬝ᵥ (S *ᵥ v) + 2 * t * (δ ⬝ᵥ (S *ᵥ v)) + t ^ 2 * (δ ⬝ᵥ (S *ᵥ δ)) := by
  have hcomm : v ⬝ᵥ (S *ᵥ δ) = δ ⬝ᵥ (S *ᵥ v) := hS.dotProduct_mulVec_comm
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hcomm]
  ring

private lemma quad_poly_nonneg_imp_linear_zero {a b : ℝ}
    (h : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * a) : b = 0 := by
  by_contra hb
  let t : ℝ := -b / (|a| + 1)
  have hden : 0 < |a| + 1 := by positivity
  have hle : a ≤ |a| := le_abs_self a
  have h1 : 2 * t * b + t ^ 2 * a =
      (b ^ 2 / (|a| + 1) ^ 2) * (-2 * (|a| + 1) + a) := by
    dsimp only [t]; field_simp [hden.ne']
  have h2 : 0 < b ^ 2 / (|a| + 1) ^ 2 := by positivity
  have h3 : -2 * (|a| + 1) + a < 0 := by linarith
  have hlt : 2 * t * b + t ^ 2 * a < 0 := h1 ▸ mul_neg_of_pos_of_neg h2 h3
  linarith [h t]

private lemma matrix_mul_vecMulVec_mul_transpose {l m n p : Type*} [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (x : m → ℝ) (y : n → ℝ) (B : Matrix p n ℝ) :
    A * Matrix.vecMulVec x y * Bᵀ = Matrix.vecMulVec (A *ᵥ x) (B *ᵥ y) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

private lemma trace_mul_vecMulVec_mul_transpose {l p n₁ n₂ : Type*}
    [Fintype l] [Fintype p] [Fintype n₁] [Fintype n₂]
    (Δ : Matrix l p ℝ) (G : Matrix l n₁ ℝ) (x : n₂ → ℝ) (y : n₁ → ℝ) (H : Matrix p n₂ ℝ) :
    Matrix.trace (Δᵀ * (G * Matrix.vecMulVec y x * Hᵀ)) =
      ((Δ * H) *ᵥ x) ⬝ᵥ (G *ᵥ y) := by
  have h1 : Δᵀ * (G * Matrix.vecMulVec y x * Hᵀ) =
      Δᵀ * Matrix.vecMulVec (G *ᵥ y) (H *ᵥ x) := by
    rw [matrix_mul_vecMulVec_mul_transpose]
  have h2 : Matrix.vecMulVec (G *ᵥ y) (H *ᵥ x) * Δᵀ =
      Matrix.vecMulVec (G *ᵥ y) (Δ *ᵥ (H *ᵥ x)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [h1, Matrix.trace_mul_comm, h2, Matrix.trace_vecMulVec, Matrix.mulVec_mulVec,
    dotProduct_comm]

private lemma block_diag_mulVec_dotProduct {n₁ n₂ m₁ m₂ p₁ p₂ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂] [Fintype p₁] [Fintype p₂]
    (Δ₁ : Matrix m₁ p₁ ℝ) (Δ₂ : Matrix m₂ p₂ ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (G : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ) (x : (n₁ ⊕ n₂) → ℝ) :
    (Matrix.fromBlocks (Δ₁ * H₁) 0 0 (Δ₂ * H₂) *ᵥ x) ⬝ᵥ (G *ᵥ x) =
      Matrix.trace (Δ₁ᵀ *
        (G.toBlocks₁₁ * Matrix.vecMulVec (x ∘ Sum.inl) (x ∘ Sum.inl) * H₁ᵀ +
          G.toBlocks₁₂ * (Matrix.vecMulVec (x ∘ Sum.inl) (x ∘ Sum.inr))ᵀ * H₁ᵀ)) +
      Matrix.trace (Δ₂ᵀ *
        (G.toBlocks₂₁ * Matrix.vecMulVec (x ∘ Sum.inl) (x ∘ Sum.inr) * H₂ᵀ +
          G.toBlocks₂₂ * Matrix.vecMulVec (x ∘ Sum.inr) (x ∘ Sum.inr) * H₂ᵀ)) := by
  let x₁ := x ∘ Sum.inl
  let x₂ := x ∘ Sum.inr
  have h1 : Matrix.fromBlocks (Δ₁ * H₁) 0 0 (Δ₂ * H₂) *ᵥ x =
      Sum.elim ((Δ₁ * H₁) *ᵥ x₁) ((Δ₂ * H₂) *ᵥ x₂) := by
    simp [Matrix.fromBlocks_mulVec, x₁, x₂]
  have h2 : G *ᵥ x =
      Sum.elim (G.toBlocks₁₁ *ᵥ x₁ + G.toBlocks₁₂ *ᵥ x₂)
        (G.toBlocks₂₁ *ᵥ x₁ + G.toBlocks₂₂ *ᵥ x₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks G, Matrix.fromBlocks_mulVec]
  rw [h1, h2, Matrix.dotProduct_block]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  have hT : (Matrix.vecMulVec (fun i ↦ x (Sum.inl i)) (fun j ↦ x (Sum.inr j)))ᵀ =
      Matrix.vecMulVec (x ∘ Sum.inr) (x ∘ Sum.inl) := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    hT, trace_mul_vecMulVec_mul_transpose, trace_mul_vecMulVec_mul_transpose,
    trace_mul_vecMulVec_mul_transpose, trace_mul_vecMulVec_mul_transpose,
    dotProduct_add, dotProduct_add]
  rfl

end PrivateHelpers

/-! ### Output matrix, block feedback gain, trajectories, and cost functional -/

section OutputDefinitions

variable {n₁ n₂ m₁ m₂ p₁ p₂ : Type*}

/-- Block-diagonal measurement matrix $H = \mathrm{diag}(H_1, H_2)$ combining private output
matrices $H_1 \in \mathbb{R}^{p_1 \times n_1}$ and $H_2 \in \mathbb{R}^{p_2 \times n_2}$. -/
@[expose] def outputMatrix (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) :
    Matrix (p₁ ⊕ p₂) (n₁ ⊕ n₂) ℝ :=
  Matrix.fromBlocks H₁ 0 0 H₂

/-- Definitional formula for `outputMatrix`. -/
theorem outputMatrix_def (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) :
    outputMatrix H₁ H₂ = Matrix.fromBlocks H₁ 0 0 H₂ := rfl

/-- Block-diagonal output-feedback gain matrix $K^y = \mathrm{diag}(K_1^y, K_2^y)$. -/
@[expose] def outputGain (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ) :
    Matrix (m₁ ⊕ m₂) (p₁ ⊕ p₂) ℝ :=
  Matrix.fromBlocks K₁y 0 0 K₂y

/-- Definitional formula for `outputGain`. -/
theorem outputGain_def (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ) :
    outputGain K₁y K₂y = Matrix.fromBlocks K₁y 0 0 K₂y := rfl

variable [Fintype p₁] [Fintype p₂]

/-- Effective state-feedback matrix $K^y H = \mathrm{diag}(K_1^y H_1, K_2^y H_2)$ induced by
decentralized output feedback. -/
@[expose] def outputFeedbackGain (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ :=
  outputGain K₁y K₂y * outputMatrix H₁ H₂

/-- Definitional formula for `outputFeedbackGain`. -/
theorem outputFeedbackGain_def (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) :
    outputFeedbackGain K₁y K₂y H₁ H₂ = outputGain K₁y K₂y * outputMatrix H₁ H₂ := rfl

/-- Block-diagonal product formula $K^y H = \mathrm{diag}(K_1^y H_1, K_2^y H_2)$. -/
@[simp, grind =]
theorem outputFeedbackGain_eq_fromBlocks (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) :
    outputFeedbackGain K₁y K₂y H₁ H₂ = Matrix.fromBlocks (K₁y * H₁) 0 0 (K₂y * H₂) := by
  rw [outputFeedbackGain_def, outputGain_def, outputMatrix_def, Matrix.fromBlocks_multiply]
  simp

/-- Top-left block of `outputFeedbackGain` is `K₁y * H₁`. -/
theorem outputFeedbackGain_toBlocks₁₁ (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) :
    (outputFeedbackGain K₁y K₂y H₁ H₂).toBlocks₁₁ = K₁y * H₁ := by
  simp [outputFeedbackGain_eq_fromBlocks]

/-- Top-right block of `outputFeedbackGain` vanishes. -/
theorem outputFeedbackGain_toBlocks₁₂ (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) :
    (outputFeedbackGain K₁y K₂y H₁ H₂).toBlocks₁₂ = 0 := by
  simp [outputFeedbackGain_eq_fromBlocks]

/-- Bottom-left block of `outputFeedbackGain` vanishes. -/
theorem outputFeedbackGain_toBlocks₂₁ (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) :
    (outputFeedbackGain K₁y K₂y H₁ H₂).toBlocks₂₁ = 0 := by
  simp [outputFeedbackGain_eq_fromBlocks]

/-- Bottom-right block of `outputFeedbackGain` is `K₂y * H₂`. -/
theorem outputFeedbackGain_toBlocks₂₂ (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) :
    (outputFeedbackGain K₁y K₂y H₁ H₂).toBlocks₂₂ = K₂y * H₂ := by
  simp [outputFeedbackGain_eq_fromBlocks]

end OutputDefinitions

section SignalAndControl

variable {n₁ n₂ m₁ m₂ p₁ p₂ : Type*} [Fintype n₁] [Fintype n₂]

/-- Stacked measurement vector $y(k) = H x(k) = (H_1 x_1(k), H_2 x_2(k))$ along a state sequence
`x`. -/
@[expose] def outputSignal (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) (x : ℕ → (n₁ ⊕ n₂) → ℝ)
    (k : ℕ) : (p₁ ⊕ p₂) → ℝ :=
  outputMatrix H₁ H₂ *ᵥ x k

/-- Definitional formula for `outputSignal`. -/
theorem outputSignal_def (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) (x : ℕ → (n₁ ⊕ n₂) → ℝ)
    (k : ℕ) : outputSignal H₁ H₂ x k = outputMatrix H₁ H₂ *ᵥ x k := rfl

/-- First controller's local output measurement $y_1(k) = H_1 x_1(k)$. -/
@[simp, grind =]
lemma outputSignal_inl (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) (x : ℕ → (n₁ ⊕ n₂) → ℝ)
    (k : ℕ) : outputSignal H₁ H₂ x k ∘ Sum.inl = H₁ *ᵥ (x k ∘ Sum.inl) := by
  ext i; simp [outputSignal_def, outputMatrix_def, Matrix.fromBlocks_mulVec]

/-- Second controller's local output measurement $y_2(k) = H_2 x_2(k)$. -/
@[simp, grind =]
lemma outputSignal_inr (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) (x : ℕ → (n₁ ⊕ n₂) → ℝ)
    (k : ℕ) : outputSignal H₁ H₂ x k ∘ Sum.inr = H₂ *ᵥ (x k ∘ Sum.inr) := by
  ext i; simp [outputSignal_def, outputMatrix_def, Matrix.fromBlocks_mulVec]

variable [Fintype p₁] [Fintype p₂]

/-- Decentralized output-feedback control vector $u(k) = K^y(k) y(k)$ generated from local
measurements. -/
@[expose] def outputControl (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ)
    (x : ℕ → (n₁ ⊕ n₂) → ℝ) (k : ℕ) : (m₁ ⊕ m₂) → ℝ :=
  outputGain (K₁y k) (K₂y k) *ᵥ outputSignal H₁ H₂ x k

/-- Definitional formula for `outputControl`. -/
theorem outputControl_def (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (x : ℕ → (n₁ ⊕ n₂) → ℝ) (k : ℕ) :
    outputControl H₁ H₂ K₁y K₂y x k = outputGain (K₁y k) (K₂y k) *ᵥ outputSignal H₁ H₂ x k := rfl

/-- Equivalence $K^y(k) y(k) = (K^y(k) H) x(k)$. -/
theorem outputControl_eq_mulVec (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (x : ℕ → (n₁ ⊕ n₂) → ℝ) (k : ℕ) :
    outputControl H₁ H₂ K₁y K₂y x k = outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂ *ᵥ x k := by
  rw [outputControl_def, outputSignal_def, Matrix.mulVec_mulVec, outputFeedbackGain_def]

/-- First controller's local input $u_1(k) = K_1^y(k) y_1(k)$. -/
@[simp, grind =]
lemma outputControl_inl (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (x : ℕ → (n₁ ⊕ n₂) → ℝ) (k : ℕ) :
    outputControl H₁ H₂ K₁y K₂y x k ∘ Sum.inl = K₁y k *ᵥ (outputSignal H₁ H₂ x k ∘ Sum.inl) := by
  ext i; simp [outputControl_def, outputGain_def, Matrix.fromBlocks_mulVec]

/-- Second controller's local input $u_2(k) = K_2^y(k) y_2(k)$. -/
@[simp, grind =]
lemma outputControl_inr (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (x : ℕ → (n₁ ⊕ n₂) → ℝ) (k : ℕ) :
    outputControl H₁ H₂ K₁y K₂y x k ∘ Sum.inr = K₂y k *ᵥ (outputSignal H₁ H₂ x k ∘ Sum.inr) := by
  ext i; simp [outputControl_def, outputGain_def, Matrix.fromBlocks_mulVec]

end SignalAndControl

section TrajectoryAndCost

variable {n₁ n₂ m₁ m₂ p₁ p₂ : Type*}
variable [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂] [Fintype p₁] [Fintype p₂]

/-- Closed-loop state trajectory under output-feedback gains `(K₁y, K₂y)`:
$x(0) = x_0$, $x(k + 1) = (A + B K^y(k) H) x(k)$. -/
@[expose] def outputTrajectory (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ)
    (x₀ : (n₁ ⊕ n₂) → ℝ) : ℕ → (n₁ ⊕ n₂) → ℝ
  | 0 => x₀
  | k + 1 =>
      (A + B * outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂) *ᵥ
        outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k

/-- Structural recursion characterization of `outputTrajectory`. -/
theorem outputTrajectory_def (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (x₀ : (n₁ ⊕ n₂) → ℝ) :
    outputTrajectory A B H₁ H₂ K₁y K₂y x₀ =
      Nat.rec x₀ (fun k xk ↦ (A + B * outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂) *ᵥ xk) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => simp only [outputTrajectory, ih]

/-- Initial state of `outputTrajectory` at $k = 0$. -/
@[simp, grind =]
lemma outputTrajectory_zero (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (x₀ : (n₁ ⊕ n₂) → ℝ) :
    outputTrajectory A B H₁ H₂ K₁y K₂y x₀ 0 = x₀ := rfl

/-- One-step closed-loop state update for `outputTrajectory`. -/
@[simp, grind =]
lemma outputTrajectory_succ (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (x₀ : (n₁ ⊕ n₂) → ℝ) (k : ℕ) :
    outputTrajectory A B H₁ H₂ K₁y K₂y x₀ (k + 1) =
      (A + B * outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂) *ᵥ
        outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k := rfl

/-- Causality of `outputTrajectory`: `x(k)` depends only on `(K₁y j, K₂y j)` for `j < k`. -/
theorem outputTrajectory_congr {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ} {H₁ : Matrix p₁ n₁ ℝ} {H₂ : Matrix p₂ n₂ ℝ}
    {K₁y K₁y' : ℕ → Matrix m₁ p₁ ℝ} {K₂y K₂y' : ℕ → Matrix m₂ p₂ ℝ}
    {x₀ : (n₁ ⊕ n₂) → ℝ} {k : ℕ}
    (hK₁ : ∀ j < k, K₁y j = K₁y' j) (hK₂ : ∀ j < k, K₂y j = K₂y' j) :
    outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k = outputTrajectory A B H₁ H₂ K₁y' K₂y' x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [outputTrajectory_succ, outputTrajectory_succ,
      ih (fun j hj ↦ hK₁ j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hK₂ j (Nat.lt_succ_of_lt hj)),
      hK₁ k (Nat.lt_succ_self k), hK₂ k (Nat.lt_succ_self k)]

/-- `outputTrajectory` agrees at every step with `Matrix.controlTrajectory` driven by
`outputControl`. -/
theorem outputTrajectory_eq_controlTrajectory (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (x₀ : (n₁ ⊕ n₂) → ℝ) (k : ℕ) :
    outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k =
      Matrix.controlTrajectory A B x₀
        (outputControl H₁ H₂ K₁y K₂y (outputTrajectory A B H₁ H₂ K₁y K₂y x₀)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [outputTrajectory_succ, Matrix.controlTrajectory_succ, ← ih, outputControl_eq_mulVec,
      Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- Finite-horizon quadratic cost functional
$J_N = \sum_{k=0}^{N} [x(k)^\top Q x(k) + u(k)^\top R u(k)] + x(N+1)^\top P_{N+1} x(N+1)$
evaluated along the closed-loop output-feedback trajectory. -/
@[expose] def outputCost (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (N : ℕ) (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (x₀ : (n₁ ⊕ n₂) → ℝ) : ℝ :=
  Matrix.lqrFiniteCost A B Q R Pf (N + 1) x₀
    (outputControl H₁ H₂ K₁y K₂y (outputTrajectory A B H₁ H₂ K₁y K₂y x₀))

/-- Definitional formula for `outputCost`. -/
theorem outputCost_def (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (N : ℕ) (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (x₀ : (n₁ ⊕ n₂) → ℝ) :
    outputCost A B Q R Pf H₁ H₂ N K₁y K₂y x₀ =
      Matrix.lqrFiniteCost A B Q R Pf (N + 1) x₀
        (outputControl H₁ H₂ K₁y K₂y (outputTrajectory A B H₁ H₂ K₁y K₂y x₀)) := rfl

/-- Explicit stage-sum formula for `outputCost` directly in terms of `outputTrajectory`. -/
theorem outputCost_eq_sum (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (N : ℕ) (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (x₀ : (n₁ ⊕ n₂) → ℝ) :
    outputCost A B Q R Pf H₁ H₂ N K₁y K₂y x₀ =
      (∑ k ∈ Finset.range (N + 1),
          (outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k ⬝ᵥ
              (Q *ᵥ outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k) +
            (outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂ *ᵥ
                outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k) ⬝ᵥ
              (R *ᵥ (outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂ *ᵥ
                outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k)))) +
        outputTrajectory A B H₁ H₂ K₁y K₂y x₀ (N + 1) ⬝ᵥ
          (Pf *ᵥ outputTrajectory A B H₁ H₂ K₁y K₂y x₀ (N + 1)) := by
  rw [outputCost_def, Matrix.lqrFiniteCost_def]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← outputTrajectory_eq_controlTrajectory, outputControl_eq_mulVec]
  · rw [← outputTrajectory_eq_controlTrajectory]

/-- Global optimality of a sequence of output-feedback gain pairs `(K₁y, K₂y)` for `outputCost`. -/
@[expose]
def IsOptimalOutputGain (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (N : ℕ) (x₀ : (n₁ ⊕ n₂) → ℝ) (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) : Prop :=
  ∀ K₁y' K₂y',
    outputCost A B Q R Pf H₁ H₂ N K₁y K₂y x₀ ≤ outputCost A B Q R Pf H₁ H₂ N K₁y' K₂y' x₀

/-- Definitional unfolding of `IsOptimalOutputGain`. -/
theorem isOptimalOutputGain_def (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) (N : ℕ) (x₀ : (n₁ ⊕ n₂) → ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) :
    IsOptimalOutputGain A B Q R Pf H₁ H₂ N x₀ K₁y K₂y =
      (∀ K₁y' K₂y', outputCost A B Q R Pf H₁ H₂ N K₁y K₂y x₀ ≤
        outputCost A B Q R Pf H₁ H₂ N K₁y' K₂y' x₀) := rfl

/-- Equivalent predicate form of `IsOptimalOutputGain`. -/
@[simp, grind =]
lemma isOptimalOutputGain_iff {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ} {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ} {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {H₁ : Matrix p₁ n₁ ℝ} {H₂ : Matrix p₂ n₂ ℝ} {N : ℕ} {x₀ : (n₁ ⊕ n₂) → ℝ}
    {K₁y : ℕ → Matrix m₁ p₁ ℝ} {K₂y : ℕ → Matrix m₂ p₂ ℝ} :
    IsOptimalOutputGain A B Q R Pf H₁ H₂ N x₀ K₁y K₂y ↔
      ∀ K₁y' K₂y', outputCost A B Q R Pf H₁ H₂ N K₁y K₂y x₀ ≤
        outputCost A B Q R Pf H₁ H₂ N K₁y' K₂y' x₀ := Iff.rfl

/-- Stepwise optimality of `(K₁y, K₂y)` at stage `k` with all other stages held fixed. -/
@[expose]
def IsStepOptimalOutputGain (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (N : ℕ) (x₀ : (n₁ ⊕ n₂) → ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (k : ℕ) : Prop :=
  ∀ L₁ L₂, outputCost A B Q R Pf H₁ H₂ N K₁y K₂y x₀ ≤
    outputCost A B Q R Pf H₁ H₂ N (Function.update K₁y k L₁) (Function.update K₂y k L₂) x₀

/-- Definitional unfolding of `IsStepOptimalOutputGain`. -/
theorem isStepOptimalOutputGain_def (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) (N : ℕ) (x₀ : (n₁ ⊕ n₂) → ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (k : ℕ) :
    IsStepOptimalOutputGain A B Q R Pf H₁ H₂ N x₀ K₁y K₂y k =
      (∀ L₁ L₂, outputCost A B Q R Pf H₁ H₂ N K₁y K₂y x₀ ≤
        outputCost A B Q R Pf H₁ H₂ N
          (Function.update K₁y k L₁) (Function.update K₂y k L₂) x₀) := rfl

/-- Equivalent predicate form of `IsStepOptimalOutputGain`. -/
@[simp, grind =]
lemma isStepOptimalOutputGain_iff {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ} {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ} {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {H₁ : Matrix p₁ n₁ ℝ} {H₂ : Matrix p₂ n₂ ℝ} {N : ℕ} {x₀ : (n₁ ⊕ n₂) → ℝ}
    {K₁y : ℕ → Matrix m₁ p₁ ℝ} {K₂y : ℕ → Matrix m₂ p₂ ℝ} {k : ℕ} :
    IsStepOptimalOutputGain A B Q R Pf H₁ H₂ N x₀ K₁y K₂y k ↔
      ∀ L₁ L₂, outputCost A B Q R Pf H₁ H₂ N K₁y K₂y x₀ ≤
        outputCost A B Q R Pf H₁ H₂ N
          (Function.update K₁y k L₁) (Function.update K₂y k L₂) x₀ := Iff.rfl

/-- Global optimality implies stepwise optimality at every stage `k`. -/
theorem IsOptimalOutputGain.isStepOptimalOutputGain
    {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ}
    {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {H₁ : Matrix p₁ n₁ ℝ} {H₂ : Matrix p₂ n₂ ℝ}
    {N : ℕ} {x₀ : (n₁ ⊕ n₂) → ℝ} {K₁y : ℕ → Matrix m₁ p₁ ℝ} {K₂y : ℕ → Matrix m₂ p₂ ℝ}
    (hopt : IsOptimalOutputGain A B Q R Pf H₁ H₂ N x₀ K₁y K₂y) (k : ℕ) :
    IsStepOptimalOutputGain A B Q R Pf H₁ H₂ N x₀ K₁y K₂y k :=
  fun L₁ L₂ ↦ hopt (Function.update K₁y k L₁) (Function.update K₂y k L₂)

end TrajectoryAndCost

/-! ### Outer-product dynamics and backward output-feedback Riccati recursion -/

section OuterProdBasic

variable {n₁ n₂ : Type*}

/-- State outer-product matrix $X(x) = x x^\top \in \mathbb{R}^{(n_1 \oplus n_2) \times
(n_1 \oplus n_2)}$. -/
@[expose] def outputOuterProd (x : (n₁ ⊕ n₂) → ℝ) : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ :=
  Matrix.vecMulVec x x

/-- Definitional formula for `outputOuterProd`. -/
theorem outputOuterProd_def (x : (n₁ ⊕ n₂) → ℝ) :
    outputOuterProd x = Matrix.vecMulVec x x := rfl

/-- Entrywise formula for `outputOuterProd`. -/
@[simp, grind =]
lemma outputOuterProd_apply (x : (n₁ ⊕ n₂) → ℝ) (i j : n₁ ⊕ n₂) :
    outputOuterProd x i j = x i * x j := rfl

/-- `outputOuterProd x` is always symmetric. -/
theorem outputOuterProd_isSymm (x : (n₁ ⊕ n₂) → ℝ) : (outputOuterProd x).IsSymm := by
  ext i j; simp [mul_comm]

/-- `outputOuterProd x` is always positive semidefinite. -/
theorem outputOuterProd_posSemidef (x : (n₁ ⊕ n₂) → ℝ) :
    (outputOuterProd x).PosSemidef := by
  simpa only [outputOuterProd_def, star_trivial] using Matrix.posSemidef_vecMulVec_self_star x

/-- Bottom-left block $X_{21}$ equals $X_{12}^\top$. -/
theorem outputOuterProd_toBlocks₂₁ (x : (n₁ ⊕ n₂) → ℝ) :
    (outputOuterProd x).toBlocks₂₁ = (outputOuterProd x).toBlocks₁₂ᵀ := by
  ext i j; simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, mul_comm]

/-- Bottom-right block $X_{22}$ is symmetric. -/
theorem outputOuterProd_toBlocks₂₂_isSymm (x : (n₁ ⊕ n₂) → ℝ) :
    (outputOuterProd x).toBlocks₂₂.IsSymm := by
  ext i j; simp [Matrix.toBlocks₂₂, mul_comm]

end OuterProdBasic

section OuterProdAndRiccati

variable {n₁ n₂ m₁ m₂ p₁ p₂ : Type*}
variable [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂] [Fintype p₁] [Fintype p₂]

/-- Outer-product evolution $X(k + 1) = (A + B K^y(k) H) X(k) (A + B K^y(k) H)^\top$. -/
theorem outputOuterProd_succ (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (x₀ : (n₁ ⊕ n₂) → ℝ) (k : ℕ) :
    outputOuterProd (outputTrajectory A B H₁ H₂ K₁y K₂y x₀ (k + 1)) =
      (A + B * outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂) *
        outputOuterProd (outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k) *
        (A + B * outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂)ᵀ := by
  rw [outputOuterProd_def, outputOuterProd_def, outputTrajectory_succ,
    matrix_mul_vecMulVec_mul_transpose]

/-- Single backward step of the output-feedback Riccati recursion:
$\mathcal{R}(P) = Q + H^\top K^{y\top} R K^y H + (A + B K^y H)^\top P (A + B K^y H)$. -/
@[expose]
def outputRiccatiStep (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ :=
  Q + (outputFeedbackGain K₁y K₂y H₁ H₂)ᵀ * R * outputFeedbackGain K₁y K₂y H₁ H₂ +
    (A + B * outputFeedbackGain K₁y K₂y H₁ H₂)ᵀ * Pnext *
      (A + B * outputFeedbackGain K₁y K₂y H₁ H₂)

/-- Definitional formula for `outputRiccatiStep`. -/
theorem outputRiccatiStep_def (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ) (Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    outputRiccatiStep A B Q R H₁ H₂ K₁y K₂y Pnext =
      Q + (outputFeedbackGain K₁y K₂y H₁ H₂)ᵀ * R * outputFeedbackGain K₁y K₂y H₁ H₂ +
        (A + B * outputFeedbackGain K₁y K₂y H₁ H₂)ᵀ * Pnext *
          (A + B * outputFeedbackGain K₁y K₂y H₁ H₂) := rfl

/-- Expanded form with explicit $H^\top (K^y)^\top R K^y H$ and closed-loop $P$-term. -/
theorem outputRiccatiStep_eq_expanded (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ) (Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    outputRiccatiStep A B Q R H₁ H₂ K₁y K₂y Pnext =
      Q + (outputMatrix H₁ H₂)ᵀ * (outputGain K₁y K₂y)ᵀ * R * outputGain K₁y K₂y *
          outputMatrix H₁ H₂ +
        (A + B * outputGain K₁y K₂y * outputMatrix H₁ H₂)ᵀ * Pnext *
          (A + B * outputGain K₁y K₂y * outputMatrix H₁ H₂) := by
  rw [outputRiccatiStep_def, outputFeedbackGain_def, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- `outputRiccatiStep` preserves matrix symmetry. -/
theorem isSymm_outputRiccatiStep (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ} {Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hP : Pnext.IsSymm) :
    (outputRiccatiStep A B Q R H₁ H₂ K₁y K₂y Pnext).IsSymm :=
  (hQ.add (isSymm_transpose_mul_mul _ hR)).add (isSymm_transpose_mul_mul _ hP)

/-- `outputRiccatiStep` preserves positive semidefiniteness. -/
theorem posSemidef_outputRiccatiStep (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ} {Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : Pnext.PosSemidef) :
    (outputRiccatiStep A B Q R H₁ H₂ K₁y K₂y Pnext).PosSemidef :=
  (hQ.add (posSemidef_transpose_mul_mul _ hR)).add (posSemidef_transpose_mul_mul _ hP)

/-- Backward Riccati sequence $P^y(k)$ for $k \le N + 1$, initialized at $P^y(N + 1) = P_f$. -/
@[expose]
def outputBackwardRiccati (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (N : ℕ) (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (k : ℕ) :
    Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ :=
  if k ≤ N then
    outputRiccatiStep A B Q R H₁ H₂ (K₁y k) (K₂y k)
      (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1))
  else Pf
termination_by N + 1 - k

/-- Terminal condition $P^y(N + 1) = P_f$. -/
@[simp, grind =]
theorem outputBackwardRiccati_terminal (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (N : ℕ) (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) :
    outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (N + 1) = Pf := by
  rw [outputBackwardRiccati]; simp

/-- Backward recursion step: for $k \le N$,
$P^y(k) = \mathcal{R}(P^y(k + 1))$ at $(K_1^y(k), K_2^y(k))$. -/
theorem outputBackwardRiccati_step (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (N : ℕ) (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) {k : ℕ} (hk : k ≤ N) :
    outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y k =
      outputRiccatiStep A B Q R H₁ H₂ (K₁y k) (K₂y k)
        (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)) := by
  conv_lhs => rw [outputBackwardRiccati]
  simp [hk]

/-- `outputBackwardRiccati` equals `Pf` whenever `¬ k ≤ N`. -/
theorem outputBackwardRiccati_of_gt (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) (N : ℕ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) {k : ℕ} (hk : ¬ k ≤ N) :
    outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y k = Pf := by
  conv_lhs => rw [outputBackwardRiccati]
  simp [hk]

/-- Dependence of `outputBackwardRiccati` at step `m`: it depends only on `(K₁y j, K₂y j)` for
`m ≤ j ≤ N`. -/
theorem outputBackwardRiccati_congr {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ} {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ} {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {H₁ : Matrix p₁ n₁ ℝ} {H₂ : Matrix p₂ n₂ ℝ} {N : ℕ}
    {K₁y K₁y' : ℕ → Matrix m₁ p₁ ℝ} {K₂y K₂y' : ℕ → Matrix m₂ p₂ ℝ} {m : ℕ}
    (hK₁ : ∀ j, m ≤ j → j ≤ N → K₁y j = K₁y' j)
    (hK₂ : ∀ j, m ≤ j → j ≤ N → K₂y j = K₂y' j) :
    outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y m =
      outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y' K₂y' m := by
  suffices h : ∀ d m, N + 1 - m = d →
      (∀ j, m ≤ j → j ≤ N → K₁y j = K₁y' j) →
      (∀ j, m ≤ j → j ≤ N → K₂y j = K₂y' j) →
      outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y m =
        outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y' K₂y' m from
    h (N + 1 - m) m rfl hK₁ hK₂
  intro d; induction d with
  | zero =>
    intro m hm _ _
    have hgt : ¬ m ≤ N := by omega
    rw [outputBackwardRiccati_of_gt _ _ _ _ _ _ _ _ _ _ hgt,
      outputBackwardRiccati_of_gt _ _ _ _ _ _ _ _ _ _ hgt]
  | succ d ih =>
    intro m hm h1 h2
    have hle : m ≤ N := by omega
    rw [outputBackwardRiccati_step A B Q R Pf H₁ H₂ N K₁y K₂y hle,
      outputBackwardRiccati_step A B Q R Pf H₁ H₂ N K₁y' K₂y' hle,
      h1 m le_rfl hle, h2 m le_rfl hle,
      ih (m + 1) (by omega) (fun j hj hjN ↦ h1 j (by omega) hjN)
        (fun j hj hjN ↦ h2 j (by omega) hjN)]

/-- Symmetry of `outputBackwardRiccati` at every step `k`. -/
theorem isSymm_outputBackwardRiccati (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ} {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) (N : ℕ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ)
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hPf : Pf.IsSymm) (k : ℕ) :
    (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y k).IsSymm := by
  suffices h : ∀ d k, N + 1 - k = d →
      (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y k).IsSymm from h (N + 1 - k) k rfl
  intro d; induction d with
  | zero =>
    intro k hk
    rw [outputBackwardRiccati_of_gt _ _ _ _ _ _ _ _ _ _ (by omega)]; exact hPf
  | succ d ih =>
    intro k hk
    have hle : k ≤ N := by omega
    rw [outputBackwardRiccati_step A B Q R Pf H₁ H₂ N K₁y K₂y hle]
    exact isSymm_outputRiccatiStep A B H₁ H₂ (K₁y k) (K₂y k) hQ hR (ih (k + 1) (by omega))

/-- Positive semidefiniteness of `outputBackwardRiccati` at every step `k`. -/
theorem posSemidef_outputBackwardRiccati (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ} {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) (N : ℕ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hPf : Pf.PosSemidef) (k : ℕ) :
    (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y k).PosSemidef := by
  suffices h : ∀ d k, N + 1 - k = d →
      (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y k).PosSemidef from h (N + 1 - k) k rfl
  intro d; induction d with
  | zero =>
    intro k hk
    rw [outputBackwardRiccati_of_gt _ _ _ _ _ _ _ _ _ _ (by omega)]; exact hPf
  | succ d ih =>
    intro k hk
    have hle : k ≤ N := by omega
    rw [outputBackwardRiccati_step A B Q R Pf H₁ H₂ N K₁y K₂y hle]
    exact posSemidef_outputRiccatiStep A B H₁ H₂ (K₁y k) (K₂y k) hQ hR (ih (k + 1) (by omega))

/-- Value-function identity: for any $m \le N + 1$, the remaining tail cost from step $m$ equals
$x(m) \cdot (P^y(m) x(m))$. -/
theorem outputCost_tail_eq_backwardRiccati (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) (N : ℕ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ)
    (x₀ : (n₁ ⊕ n₂) → ℝ) {m : ℕ} (hm : m ≤ N + 1) :
    outputCost A B Q R Pf H₁ H₂ N K₁y K₂y x₀ =
      (∑ k ∈ Finset.range m,
          (outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k ⬝ᵥ
              (Q *ᵥ outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k) +
            (outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂ *ᵥ
                outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k) ⬝ᵥ
              (R *ᵥ (outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂ *ᵥ
                outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k)))) +
        outputTrajectory A B H₁ H₂ K₁y K₂y x₀ m ⬝ᵥ
          (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y m *ᵥ
            outputTrajectory A B H₁ H₂ K₁y K₂y x₀ m) := by
  let stageCost (j : ℕ) : ℝ :=
    outputTrajectory A B H₁ H₂ K₁y K₂y x₀ j ⬝ᵥ (Q *ᵥ outputTrajectory A B H₁ H₂ K₁y K₂y x₀ j) +
      (outputFeedbackGain (K₁y j) (K₂y j) H₁ H₂ *ᵥ
          outputTrajectory A B H₁ H₂ K₁y K₂y x₀ j) ⬝ᵥ
        (R *ᵥ (outputFeedbackGain (K₁y j) (K₂y j) H₁ H₂ *ᵥ
          outputTrajectory A B H₁ H₂ K₁y K₂y x₀ j))
  change outputCost A B Q R Pf H₁ H₂ N K₁y K₂y x₀ =
    (∑ k ∈ Finset.range m, stageCost k) +
      outputTrajectory A B H₁ H₂ K₁y K₂y x₀ m ⬝ᵥ
        (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y m *ᵥ
          outputTrajectory A B H₁ H₂ K₁y K₂y x₀ m)
  suffices h : ∀ d m, m ≤ N + 1 → N + 1 - m = d →
      outputCost A B Q R Pf H₁ H₂ N K₁y K₂y x₀ =
        (∑ k ∈ Finset.range m, stageCost k) +
          outputTrajectory A B H₁ H₂ K₁y K₂y x₀ m ⬝ᵥ
            (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y m *ᵥ
              outputTrajectory A B H₁ H₂ K₁y K₂y x₀ m) from h (N + 1 - m) m hm rfl
  intro d; induction d with
  | zero =>
    intro m hm h0
    have hm_eq : m = N + 1 := by omega
    subst hm_eq
    rw [outputBackwardRiccati_terminal, outputCost_eq_sum]
  | succ d ih =>
    intro m hm hsucc
    have hm_le : m ≤ N := by omega
    rw [ih (m + 1) (by omega) (by omega), Finset.sum_range_succ, add_assoc]
    congr 1
    let x := outputTrajectory A B H₁ H₂ K₁y K₂y x₀
    let F := outputFeedbackGain (K₁y m) (K₂y m) H₁ H₂
    let Pnext := outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (m + 1)
    have hP : outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y m =
        Q + Fᵀ * R * F + (A + B * F)ᵀ * Pnext * (A + B * F) := by
      rw [outputBackwardRiccati_step A B Q R Pf H₁ H₂ N K₁y K₂y hm_le, outputRiccatiStep_def]
    have hxsucc : x (m + 1) = (A + B * F) *ᵥ x m := outputTrajectory_succ A B H₁ H₂ K₁y K₂y x₀ m
    change x m ⬝ᵥ (Q *ᵥ x m) + (F *ᵥ x m) ⬝ᵥ (R *ᵥ (F *ᵥ x m)) +
        x (m + 1) ⬝ᵥ (Pnext *ᵥ x (m + 1)) =
      x m ⬝ᵥ (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y m *ᵥ x m)
    rw [hP, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
      dotProduct_transpose_mul_mul_mulVec F R (x m),
      dotProduct_transpose_mul_mul_mulVec (A + B * F) Pnext (x m), ← hxsucc]

/-- Total quadratic cost $J_N = x_0 \cdot (P^y(0) x_0)$ under the backward output-feedback Riccati
recursion. -/
theorem outputCost_eq_outputBackwardRiccati (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) (N : ℕ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (x₀ : (n₁ ⊕ n₂) → ℝ) :
    outputCost A B Q R Pf H₁ H₂ N K₁y K₂y x₀ =
      x₀ ⬝ᵥ (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y 0 *ᵥ x₀) := by
  simpa using outputCost_tail_eq_backwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y x₀ (m := 0)
    (Nat.zero_le _)

/-- Output-feedback Hamiltonian functional:
$H_N^y = \mathrm{tr}[(Q + H^\top K^{y\top} R K^y H) X +
(A + B K^y H) X (A + B K^y H)^\top P^y_{\mathrm{next}}]$. -/
@[expose]
def outputHamiltonian (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (x : (n₁ ⊕ n₂) → ℝ) (Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) : ℝ :=
  Matrix.trace
    ((Q + (outputMatrix H₁ H₂)ᵀ * (outputGain K₁y K₂y)ᵀ * R * outputGain K₁y K₂y *
          outputMatrix H₁ H₂) * outputOuterProd x +
      (A + B * outputGain K₁y K₂y * outputMatrix H₁ H₂) * outputOuterProd x *
        (A + B * outputGain K₁y K₂y * outputMatrix H₁ H₂)ᵀ * Pnext)

/-- Definitional formula for `outputHamiltonian`. -/
theorem outputHamiltonian_def (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (x : (n₁ ⊕ n₂) → ℝ) (Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    outputHamiltonian A B Q R H₁ H₂ K₁y K₂y x Pnext =
      Matrix.trace
        ((Q + (outputMatrix H₁ H₂)ᵀ * (outputGain K₁y K₂y)ᵀ * R * outputGain K₁y K₂y *
              outputMatrix H₁ H₂) * outputOuterProd x +
          (A + B * outputGain K₁y K₂y * outputMatrix H₁ H₂) * outputOuterProd x *
            (A + B * outputGain K₁y K₂y * outputMatrix H₁ H₂)ᵀ * Pnext) := rfl

private lemma trace_vecMulVec_mul_right {n : Type*} [Fintype n] (v : n → ℝ) (S : Matrix n n ℝ) :
    Matrix.trace (Matrix.vecMulVec v v * S) = v ⬝ᵥ (S *ᵥ v) := by
  have hm : Matrix.vecMulVec v v * S = Matrix.vecMulVec v (Sᵀ *ᵥ v) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by simp only [Matrix.transpose_apply]; ring
  rw [hm, Matrix.trace_vecMulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    dotProduct_comm]

/-- Exact trace-quadratic equivalence $H_N^y(x, P_{\mathrm{next}}) = x \cdot
(\mathcal{R}(P_{\mathrm{next}}) x)$. -/
theorem outputHamiltonian_eq_quad (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (x : (n₁ ⊕ n₂) → ℝ) (Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    outputHamiltonian A B Q R H₁ H₂ K₁y K₂y x Pnext =
      x ⬝ᵥ (outputRiccatiStep A B Q R H₁ H₂ K₁y K₂y Pnext *ᵥ x) := by
  let F := outputFeedbackGain K₁y K₂y H₁ H₂
  have h1 : Matrix.trace ((Q + (outputMatrix H₁ H₂)ᵀ * (outputGain K₁y K₂y)ᵀ * R *
      outputGain K₁y K₂y * outputMatrix H₁ H₂) * outputOuterProd x) =
      x ⬝ᵥ ((Q + Fᵀ * R * F) *ᵥ x) := by
    have hmat : Q + (outputMatrix H₁ H₂)ᵀ * (outputGain K₁y K₂y)ᵀ * R *
        outputGain K₁y K₂y * outputMatrix H₁ H₂ = Q + Fᵀ * R * F := by
      rw [show F = outputGain K₁y K₂y * outputMatrix H₁ H₂ from rfl, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hmat, outputOuterProd_def, Matrix.trace_mul_comm, trace_vecMulVec_mul_right]
  have h2 : Matrix.trace ((A + B * outputGain K₁y K₂y * outputMatrix H₁ H₂) * outputOuterProd x *
      (A + B * outputGain K₁y K₂y * outputMatrix H₁ H₂)ᵀ * Pnext) =
      x ⬝ᵥ (((A + B * F)ᵀ * Pnext * (A + B * F)) *ᵥ x) := by
    have hABF : A + B * outputGain K₁y K₂y * outputMatrix H₁ H₂ = A + B * F := by
      rw [show F = outputGain K₁y K₂y * outputMatrix H₁ H₂ from rfl, ← Matrix.mul_assoc]
    rw [hABF, outputOuterProd_def, matrix_mul_vecMulVec_mul_transpose,
      trace_vecMulVec_mul_right, ← dotProduct_transpose_mul_mul_mulVec]
  rw [outputHamiltonian_def, Matrix.trace_add]
  change Matrix.trace ((Q + (outputMatrix H₁ H₂)ᵀ * (outputGain K₁y K₂y)ᵀ * R *
      outputGain K₁y K₂y * outputMatrix H₁ H₂) * outputOuterProd x) +
      Matrix.trace ((A + B * outputGain K₁y K₂y * outputMatrix H₁ H₂) * outputOuterProd x *
      (A + B * outputGain K₁y K₂y * outputMatrix H₁ H₂)ᵀ * Pnext) = _
  rw [h1, h2, outputRiccatiStep_def]
  simp only [Matrix.add_mulVec, dotProduct_add]
  abel

end OuterProdAndRiccati

section UpsilonAndM

variable {n₁ n₂ m₁ m₂ : Type*} [Fintype n₁] [Fintype n₂]

/-- Auxiliary symmetric cost-to-go control matrix $\Upsilon^y(k) = R + B^\top P^y(k+1) B$. -/
@[expose] def outputUpsilonMat (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ :=
  R + Bᵀ * Pnext * B

/-- Definitional formula for `outputUpsilonMat`. -/
theorem outputUpsilonMat_def (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    outputUpsilonMat B R Pnext = R + Bᵀ * Pnext * B := rfl

/-- `outputUpsilonMat` is symmetric whenever `R` and `Pnext` are symmetric. -/
theorem isSymm_outputUpsilonMat (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ} {Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hR : R.IsSymm) (hP : Pnext.IsSymm) : (outputUpsilonMat B R Pnext).IsSymm :=
  hR.add (isSymm_transpose_mul_mul B hP)

/-- Bottom-left block $\Upsilon^y_{21}$ equals $(\Upsilon^y_{12})^\top$ under symmetry. -/
theorem outputUpsilonMat_toBlocks₂₁ (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ} {Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hR : R.IsSymm) (hP : Pnext.IsSymm) :
    (outputUpsilonMat B R Pnext).toBlocks₂₁ = (outputUpsilonMat B R Pnext).toBlocks₁₂ᵀ := by
  have hsymm := isSymm_outputUpsilonMat B hR hP
  ext i j
  exact (congr_fun (congr_fun hsymm.eq (Sum.inr i)) (Sum.inl j)).symm

/-- Auxiliary coupling matrix $M^y(k) = B^\top P^y(k+1) A$. -/
@[expose] def outputMMat (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ :=
  Bᵀ * Pnext * A

/-- Definitional formula for `outputMMat`. -/
theorem outputMMat_def (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    outputMMat B A Pnext = Bᵀ * Pnext * A := rfl

end UpsilonAndM

/-! ### Output-feedback optimality equations (Section 3.3) -/

section OptimalityEquations

variable {n₁ n₂ m₁ m₂ p₁ p₂ : Type*}
variable [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂] [Fintype p₁] [Fintype p₂]

/-- Left-hand side of the first output-feedback optimality equation (`∂H^y/∂K₁^y = 0`):
$\Upsilon_{11}^y K_1^y H_1 X_{11} H_1^\top + M_{11}^y X_{11} H_1^\top +
\Upsilon_{12}^y K_2^y H_2 X_{12}^\top H_1^\top + M_{12}^y X_{12}^\top H_1^\top$. -/
@[expose] def outputOptExpr₁ (Υ : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (X : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) : Matrix m₁ p₁ ℝ :=
  Υ.toBlocks₁₁ * K₁y * H₁ * X.toBlocks₁₁ * H₁ᵀ +
    M.toBlocks₁₁ * X.toBlocks₁₁ * H₁ᵀ +
    Υ.toBlocks₁₂ * K₂y * H₂ * X.toBlocks₁₂ᵀ * H₁ᵀ +
    M.toBlocks₁₂ * X.toBlocks₁₂ᵀ * H₁ᵀ

/-- Definitional formula for `outputOptExpr₁`. -/
theorem outputOptExpr₁_def (Υ : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (X : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    outputOptExpr₁ Υ M H₁ H₂ K₁y K₂y X =
      Υ.toBlocks₁₁ * K₁y * H₁ * X.toBlocks₁₁ * H₁ᵀ +
        M.toBlocks₁₁ * X.toBlocks₁₁ * H₁ᵀ +
        Υ.toBlocks₁₂ * K₂y * H₂ * X.toBlocks₁₂ᵀ * H₁ᵀ +
        M.toBlocks₁₂ * X.toBlocks₁₂ᵀ * H₁ᵀ := rfl

/-- Left-hand side of the second output-feedback optimality equation (`∂H^y/∂K₂^y = 0`, with the
off-diagonal block $X_{12}$):
$(\Upsilon_{12}^y)^\top K_1^y H_1 X_{12} H_2^\top + M_{21}^y X_{12} H_2^\top +
\Upsilon_{22}^y K_2^y H_2 X_{22} H_2^\top + M_{22}^y X_{22} H_2^\top$. -/
@[expose] def outputOptExpr₂ (Υ : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (X : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) : Matrix m₂ p₂ ℝ :=
  Υ.toBlocks₁₂ᵀ * K₁y * H₁ * X.toBlocks₁₂ * H₂ᵀ +
    M.toBlocks₂₁ * X.toBlocks₁₂ * H₂ᵀ +
    Υ.toBlocks₂₂ * K₂y * H₂ * X.toBlocks₂₂ * H₂ᵀ +
    M.toBlocks₂₂ * X.toBlocks₂₂ * H₂ᵀ

/-- Definitional formula for `outputOptExpr₂`. -/
theorem outputOptExpr₂_def (Υ : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (X : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    outputOptExpr₂ Υ M H₁ H₂ K₁y K₂y X =
      Υ.toBlocks₁₂ᵀ * K₁y * H₁ * X.toBlocks₁₂ * H₂ᵀ +
        M.toBlocks₂₁ * X.toBlocks₁₂ * H₂ᵀ +
        Υ.toBlocks₂₂ * K₂y * H₂ * X.toBlocks₂₂ * H₂ᵀ +
        M.toBlocks₂₂ * X.toBlocks₂₂ * H₂ᵀ := rfl

/-- First output-feedback optimality condition at stage `k`: `outputOptExpr₁ ... = 0`. -/
@[expose] def outputOptEq₁ (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (N : ℕ) (x₀ : (n₁ ⊕ n₂) → ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (k : ℕ) : Prop :=
  outputOptExpr₁
    (outputUpsilonMat B R (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
    (outputMMat B A (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
    H₁ H₂ (K₁y k) (K₂y k) (outputOuterProd (outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k)) = 0

/-- Second output-feedback optimality condition at stage `k`: `outputOptExpr₂ ... = 0`. -/
@[expose] def outputOptEq₂ (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (N : ℕ) (x₀ : (n₁ ⊕ n₂) → ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (k : ℕ) : Prop :=
  outputOptExpr₂
    (outputUpsilonMat B R (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
    (outputMMat B A (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
    H₁ H₂ (K₁y k) (K₂y k) (outputOuterProd (outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k)) = 0

/-- Definitional unfolding of `outputOptEq₁`. -/
theorem outputOptEq₁_def (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (N : ℕ) (x₀ : (n₁ ⊕ n₂) → ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (k : ℕ) :
    outputOptEq₁ A B Q R Pf H₁ H₂ N x₀ K₁y K₂y k =
      (outputOptExpr₁
        (outputUpsilonMat B R (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
        (outputMMat B A (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
        H₁ H₂ (K₁y k) (K₂y k)
        (outputOuterProd (outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k)) = 0) := rfl

/-- Definitional unfolding of `outputOptEq₂`. -/
theorem outputOptEq₂_def (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (N : ℕ) (x₀ : (n₁ ⊕ n₂) → ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (k : ℕ) :
    outputOptEq₂ A B Q R Pf H₁ H₂ N x₀ K₁y K₂y k =
      (outputOptExpr₂
        (outputUpsilonMat B R (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
        (outputMMat B A (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
        H₁ H₂ (K₁y k) (K₂y k)
        (outputOuterProd (outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k)) = 0) := rfl

private lemma outputOptExpr_eq_G_blocks
    (Υ : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (x : (n₁ ⊕ n₂) → ℝ) (hΥ : Υ.IsSymm) :
    let G := Υ * outputFeedbackGain K₁y K₂y H₁ H₂ + M
    let X := outputOuterProd x
    outputOptExpr₁ Υ M H₁ H₂ K₁y K₂y X =
        G.toBlocks₁₁ * X.toBlocks₁₁ * H₁ᵀ + G.toBlocks₁₂ * X.toBlocks₁₂ᵀ * H₁ᵀ ∧
      outputOptExpr₂ Υ M H₁ H₂ K₁y K₂y X =
        G.toBlocks₂₁ * X.toBlocks₁₂ * H₂ᵀ + G.toBlocks₂₂ * X.toBlocks₂₂ * H₂ᵀ := by
  intro G X
  have hΥ_blocks : Υ = Matrix.fromBlocks Υ.toBlocks₁₁ Υ.toBlocks₁₂ Υ.toBlocks₁₂ᵀ Υ.toBlocks₂₂ := by
    have h21 : Υ.toBlocks₂₁ = Υ.toBlocks₁₂ᵀ := by
      ext i j; exact (congr_fun (congr_fun hΥ.eq (Sum.inr i)) (Sum.inl j)).symm
    rw [← h21]; exact (Matrix.fromBlocks_toBlocks Υ).symm
  have hM_blocks : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks M).symm
  have hG : G = Matrix.fromBlocks
      (Υ.toBlocks₁₁ * (K₁y * H₁) + M.toBlocks₁₁)
      (Υ.toBlocks₁₂ * (K₂y * H₂) + M.toBlocks₁₂)
      (Υ.toBlocks₁₂ᵀ * (K₁y * H₁) + M.toBlocks₂₁)
      (Υ.toBlocks₂₂ * (K₂y * H₂) + M.toBlocks₂₂) := by
    dsimp only [G]
    conv_lhs => rw [hΥ_blocks, hM_blocks, outputFeedbackGain_eq_fromBlocks,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp only [Matrix.mul_zero, add_zero, zero_add]
  have hG11 : G.toBlocks₁₁ = Υ.toBlocks₁₁ * (K₁y * H₁) + M.toBlocks₁₁ := by rw [hG]; simp
  have hG12 : G.toBlocks₁₂ = Υ.toBlocks₁₂ * (K₂y * H₂) + M.toBlocks₁₂ := by rw [hG]; simp
  have hG21 : G.toBlocks₂₁ = Υ.toBlocks₁₂ᵀ * (K₁y * H₁) + M.toBlocks₂₁ := by rw [hG]; simp
  have hG22 : G.toBlocks₂₂ = Υ.toBlocks₂₂ * (K₂y * H₂) + M.toBlocks₂₂ := by rw [hG]; simp
  constructor
  · rw [outputOptExpr₁_def, hG11, hG12, Matrix.add_mul, Matrix.add_mul,
      Matrix.add_mul, Matrix.add_mul]
    simp only [Matrix.mul_assoc]; abel
  · rw [outputOptExpr₂_def, hG21, hG22, Matrix.add_mul, Matrix.add_mul,
      Matrix.add_mul, Matrix.add_mul]
    simp only [Matrix.mul_assoc]; abel

private lemma outputCost_step_perturbation
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (N : ℕ) (x₀ : (n₁ ⊕ n₂) → ℝ) (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ)
    {k : ℕ} (hk : k ≤ N) (hQ : Q.IsSymm) (hR : R.IsSymm) (hPf : Pf.IsSymm)
    (Δ₁ : Matrix m₁ p₁ ℝ) (Δ₂ : Matrix m₂ p₂ ℝ) :
    outputCost A B Q R Pf H₁ H₂ N
        (Function.update K₁y k (K₁y k + Δ₁)) (Function.update K₂y k (K₂y k + Δ₂)) x₀ -
      outputCost A B Q R Pf H₁ H₂ N K₁y K₂y x₀ =
      2 * (Matrix.trace (Δ₁ᵀ * outputOptExpr₁
            (outputUpsilonMat B R (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
            (outputMMat B A (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
            H₁ H₂ (K₁y k) (K₂y k) (outputOuterProd (outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k))) +
          Matrix.trace (Δ₂ᵀ * outputOptExpr₂
            (outputUpsilonMat B R (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
            (outputMMat B A (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
            H₁ H₂ (K₁y k) (K₂y k) (outputOuterProd (outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k)))) +
        ((Matrix.fromBlocks (Δ₁ * H₁) 0 0 (Δ₂ * H₂) *ᵥ
            outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k) ⬝ᵥ
          (R *ᵥ (Matrix.fromBlocks (Δ₁ * H₁) 0 0 (Δ₂ * H₂) *ᵥ
            outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k)) +
          (B *ᵥ (Matrix.fromBlocks (Δ₁ * H₁) 0 0 (Δ₂ * H₂) *ᵥ
            outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k)) ⬝ᵥ
            (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1) *ᵥ
              (B *ᵥ (Matrix.fromBlocks (Δ₁ * H₁) 0 0 (Δ₂ * H₂) *ᵥ
                outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k)))) := by
  let Pnext := outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)
  let Υ := outputUpsilonMat B R Pnext
  let M := outputMMat B A Pnext
  let X := outputOuterProd (outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k)
  let δ := Matrix.fromBlocks (Δ₁ * H₁) 0 0 (Δ₂ * H₂) *ᵥ
    outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k
  let K₁' := Function.update K₁y k (K₁y k + Δ₁)
  let K₂' := Function.update K₂y k (K₂y k + Δ₂)
  let x := outputTrajectory A B H₁ H₂ K₁y K₂y x₀
  let x' := outputTrajectory A B H₁ H₂ K₁' K₂' x₀
  have hprefix_x : ∀ j ≤ k, x' j = x j := fun j hj ↦
    outputTrajectory_congr
      (fun r hr ↦ Function.update_of_ne (Nat.ne_of_lt (lt_of_lt_of_le hr hj)) _ _)
      (fun r hr ↦ Function.update_of_ne (Nat.ne_of_lt (lt_of_lt_of_le hr hj)) _ _)
  have hxk : x' k = x k := hprefix_x k le_rfl
  have hPnext_eq : outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁' K₂' (k + 1) = Pnext :=
    outputBackwardRiccati_congr
      (fun j hj _ ↦ Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_succ_le hj)) _ _)
      (fun j hj _ ↦ Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_succ_le hj)) _ _)
  have hcost := outputCost_tail_eq_backwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y x₀ (m := k + 1)
    (Nat.succ_le_succ hk)
  have hcost' := outputCost_tail_eq_backwardRiccati A B Q R Pf H₁ H₂ N K₁' K₂' x₀ (m := k + 1)
    (Nat.succ_le_succ hk)
  have hsum_eq :
      (∑ j ∈ Finset.range k,
          (x' j ⬝ᵥ (Q *ᵥ x' j) +
            (outputFeedbackGain (K₁' j) (K₂' j) H₁ H₂ *ᵥ x' j) ⬝ᵥ
              (R *ᵥ (outputFeedbackGain (K₁' j) (K₂' j) H₁ H₂ *ᵥ x' j)))) =
      (∑ j ∈ Finset.range k,
          (x j ⬝ᵥ (Q *ᵥ x j) +
            (outputFeedbackGain (K₁y j) (K₂y j) H₁ H₂ *ᵥ x j) ⬝ᵥ
              (R *ᵥ (outputFeedbackGain (K₁y j) (K₂y j) H₁ H₂ *ᵥ x j)))) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [hprefix_x j (Nat.le_of_lt hjk)]
    dsimp only [K₁', K₂']
    rw [Function.update_of_ne (Nat.ne_of_lt hjk), Function.update_of_ne (Nat.ne_of_lt hjk)]
  rw [Finset.sum_range_succ] at hcost hcost'
  have hF' : outputFeedbackGain (K₁' k) (K₂' k) H₁ H₂ =
      outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂ + Matrix.fromBlocks (Δ₁ * H₁) 0 0 (Δ₂ * H₂) := by
    dsimp only [K₁', K₂']
    simp only [Function.update_self, outputFeedbackGain_eq_fromBlocks, Matrix.add_mul,
      Matrix.fromBlocks_add, add_zero]
  have hx'succ : x' (k + 1) = x (k + 1) + B *ᵥ δ := by
    change (A + B * outputFeedbackGain (K₁' k) (K₂' k) H₁ H₂) *ᵥ x' k =
      (A + B * outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂) *ᵥ x k + B *ᵥ δ
    rw [hxk, hF', Matrix.mul_add, ← add_assoc, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  have hu'k : outputFeedbackGain (K₁' k) (K₂' k) H₁ H₂ *ᵥ x' k =
      outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂ *ᵥ x k + δ := by
    rw [hxk, hF', Matrix.add_mulVec]
  have hPnext_symm : Pnext.IsSymm :=
    isSymm_outputBackwardRiccati A B H₁ H₂ N K₁y K₂y hQ hR hPf (k + 1)
  have hqR := quad_add_smul hR (outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂ *ᵥ x k) δ 1
  have hqP := quad_add_smul hPnext_symm (x (k + 1)) (B *ᵥ δ) 1
  simp only [one_smul, one_pow, mul_one, one_mul] at hqR hqP
  have hdiff_quad :
      outputCost A B Q R Pf H₁ H₂ N K₁' K₂' x₀ - outputCost A B Q R Pf H₁ H₂ N K₁y K₂y x₀ =
        2 * (δ ⬝ᵥ (R *ᵥ (outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂ *ᵥ x k)) +
            (B *ᵥ δ) ⬝ᵥ (Pnext *ᵥ x (k + 1))) +
          (δ ⬝ᵥ (R *ᵥ δ) + (B *ᵥ δ) ⬝ᵥ (Pnext *ᵥ (B *ᵥ δ))) := by
    have hcost_diff :
        outputCost A B Q R Pf H₁ H₂ N K₁' K₂' x₀ - outputCost A B Q R Pf H₁ H₂ N K₁y K₂y x₀ =
          (x' k ⬝ᵥ (Q *ᵥ x' k) +
              (outputFeedbackGain (K₁' k) (K₂' k) H₁ H₂ *ᵥ x' k) ⬝ᵥ
                (R *ᵥ (outputFeedbackGain (K₁' k) (K₂' k) H₁ H₂ *ᵥ x' k)) +
              x' (k + 1) ⬝ᵥ (Pnext *ᵥ x' (k + 1))) -
            (x k ⬝ᵥ (Q *ᵥ x k) +
              (outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂ *ᵥ x k) ⬝ᵥ
                (R *ᵥ (outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂ *ᵥ x k)) +
              x (k + 1) ⬝ᵥ (Pnext *ᵥ x (k + 1))) := by
      dsimp only [x, x'] at hcost hcost' hsum_eq
      rw [hcost', hcost, hPnext_eq, hsum_eq]
      ring
    rw [hcost_diff, hu'k, hxk, hx'succ, hqR, hqP]
    ring
  have hlin : δ ⬝ᵥ (R *ᵥ (outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂ *ᵥ x k)) +
      (B *ᵥ δ) ⬝ᵥ (Pnext *ᵥ x (k + 1)) =
      δ ⬝ᵥ ((Υ * outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂ + M) *ᵥ x k) := by
    have hB : (B *ᵥ δ) ⬝ᵥ (Pnext *ᵥ x (k + 1)) = δ ⬝ᵥ (Bᵀ *ᵥ (Pnext *ᵥ x (k + 1))) := by
      symm
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hxsucc_def : x (k + 1) =
        (A + B * outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂) *ᵥ x k :=
      outputTrajectory_succ A B H₁ H₂ K₁y K₂y x₀ k
    rw [hB, hxsucc_def, ← dotProduct_add]
    congr 1
    dsimp only [Υ, M, outputUpsilonMat, outputMMat]
    rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.add_mul, Matrix.add_mulVec,
      Matrix.add_mulVec, ← Matrix.mul_assoc (Bᵀ * Pnext) B]
    abel
  have hblk := block_diag_mulVec_dotProduct Δ₁ Δ₂ H₁ H₂
    (Υ * outputFeedbackGain (K₁y k) (K₂y k) H₁ H₂ + M) (x k)
  have hopt := outputOptExpr_eq_G_blocks Υ M H₁ H₂ (K₁y k) (K₂y k) (x k)
    (isSymm_outputUpsilonMat B hR hPnext_symm)
  have hX11 : X.toBlocks₁₁ = Matrix.vecMulVec (x k ∘ Sum.inl) (x k ∘ Sum.inl) := rfl
  have hX12 : X.toBlocks₁₂ = Matrix.vecMulVec (x k ∘ Sum.inl) (x k ∘ Sum.inr) := rfl
  have hX22 : X.toBlocks₂₂ = Matrix.vecMulVec (x k ∘ Sum.inr) (x k ∘ Sum.inr) := rfl
  change _ = 2 * (Matrix.trace (Δ₁ᵀ * outputOptExpr₁ Υ M H₁ H₂ (K₁y k) (K₂y k) X) +
      Matrix.trace (Δ₂ᵀ * outputOptExpr₂ Υ M H₁ H₂ (K₁y k) (K₂y k) X)) +
      (δ ⬝ᵥ (R *ᵥ δ) + (B *ᵥ δ) ⬝ᵥ (Pnext *ᵥ (B *ᵥ δ)))
  rw [hdiff_quad, hlin]
  dsimp only [δ]
  rw [hblk, ← hX11, ← hX12, ← hX22, ← hopt.1, ← hopt.2]

private lemma zero_of_quad_perturbation {m p : Type*} [Fintype m] [Fintype p]
    {a : ℝ} (E : Matrix m p ℝ)
    (h : ∀ t : ℝ, 0 ≤ 2 * t * Matrix.trace (Eᵀ * E) + t ^ 2 * a) : E = 0 := by
  have htr0 := quad_poly_nonneg_imp_linear_zero h
  rw [← Matrix.vec_dotProduct_vec, dotProduct_self_eq_zero, Matrix.vec_eq_zero_iff] at htr0
  exact htr0

/-- **Stepwise necessity theorem**: if `(K₁y, K₂y)` is step-optimal at stage `k ≤ N` for
symmetric weights `Q, R, Pf`, then both output-feedback optimality equations `outputOptEq₁` and
`outputOptEq₂` hold at stage `k`. -/
theorem outputOptEqs_of_isStepOptimalOutputGain
    {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ}
    {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {H₁ : Matrix p₁ n₁ ℝ} {H₂ : Matrix p₂ n₂ ℝ}
    {N : ℕ} {x₀ : (n₁ ⊕ n₂) → ℝ}
    {K₁y : ℕ → Matrix m₁ p₁ ℝ} {K₂y : ℕ → Matrix m₂ p₂ ℝ} {k : ℕ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hPf : Pf.IsSymm) (hk : k ≤ N)
    (hstep : IsStepOptimalOutputGain A B Q R Pf H₁ H₂ N x₀ K₁y K₂y k) :
    outputOptEq₁ A B Q R Pf H₁ H₂ N x₀ K₁y K₂y k ∧
      outputOptEq₂ A B Q R Pf H₁ H₂ N x₀ K₁y K₂y k := by
  let Pnext := outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)
  let Υ := outputUpsilonMat B R Pnext
  let M := outputMMat B A Pnext
  let X := outputOuterProd (outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k)
  let E₁ := outputOptExpr₁ Υ M H₁ H₂ (K₁y k) (K₂y k) X
  let E₂ := outputOptExpr₂ Υ M H₁ H₂ (K₁y k) (K₂y k) X
  have h1 : E₁ = 0 := by
    let δ₀ := Matrix.fromBlocks (E₁ * H₁) 0 0 ((0 : Matrix m₂ p₂ ℝ) * H₂) *ᵥ
      outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k
    refine zero_of_quad_perturbation E₁
      (a := δ₀ ⬝ᵥ (R *ᵥ δ₀) + (B *ᵥ δ₀) ⬝ᵥ (Pnext *ᵥ (B *ᵥ δ₀))) fun t ↦ ?_
    have hpert := outputCost_step_perturbation A B Q H₁ H₂ N x₀ K₁y K₂y hk hQ hR hPf (t • E₁) 0
    have hsub : 0 ≤ outputCost A B Q R Pf H₁ H₂ N
        (Function.update K₁y k (K₁y k + t • E₁)) (Function.update K₂y k (K₂y k + 0)) x₀ -
        outputCost A B Q R Pf H₁ H₂ N K₁y K₂y x₀ := by
      simpa using sub_nonneg.mpr (hstep (K₁y k + t • E₁) (K₂y k))
    have hδ : Matrix.fromBlocks ((t • E₁) * H₁) 0 0 ((0 : Matrix m₂ p₂ ℝ) * H₂) *ᵥ
        outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k = t • δ₀ := by
      ext i; cases i <;> simp [δ₀, Matrix.fromBlocks_mulVec, Matrix.smul_mul, Matrix.mulVec,
        dotProduct, Finset.mul_sum, mul_assoc]
    rw [hpert, hδ, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero, add_zero, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul] at hsub
    simp only [smul_eq_mul] at hsub; linarith
  have h2 : E₂ = 0 := by
    let δ₀ := Matrix.fromBlocks ((0 : Matrix m₁ p₁ ℝ) * H₁) 0 0 (E₂ * H₂) *ᵥ
      outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k
    refine zero_of_quad_perturbation E₂
      (a := δ₀ ⬝ᵥ (R *ᵥ δ₀) + (B *ᵥ δ₀) ⬝ᵥ (Pnext *ᵥ (B *ᵥ δ₀))) fun t ↦ ?_
    have hpert := outputCost_step_perturbation A B Q H₁ H₂ N x₀ K₁y K₂y hk hQ hR hPf 0 (t • E₂)
    have hsub : 0 ≤ outputCost A B Q R Pf H₁ H₂ N
        (Function.update K₁y k (K₁y k + 0)) (Function.update K₂y k (K₂y k + t • E₂)) x₀ -
        outputCost A B Q R Pf H₁ H₂ N K₁y K₂y x₀ := by
      simpa using sub_nonneg.mpr (hstep (K₁y k) (K₂y k + t • E₂))
    have hδ : Matrix.fromBlocks ((0 : Matrix m₁ p₁ ℝ) * H₁) 0 0 ((t • E₂) * H₂) *ᵥ
        outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k = t • δ₀ := by
      ext i; cases i <;> simp [δ₀, Matrix.fromBlocks_mulVec, Matrix.smul_mul, Matrix.mulVec,
        dotProduct, Finset.mul_sum, mul_assoc]
    rw [hpert, hδ, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero, zero_add,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul] at hsub
    simp only [smul_eq_mul] at hsub; linarith
  exact ⟨h1, h2⟩

/-- **Global-optimality necessity theorem**: if `Q, R, Pf ≥ 0` and `(K₁y, K₂y)` is globally
optimal for `outputCost`, then at every stage `k ≤ N` both output-feedback optimality equations
`outputOptEq₁` and `outputOptEq₂` hold. -/
theorem outputOptEqs_of_isOptimalOutputGain
    {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ}
    {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {H₁ : Matrix p₁ n₁ ℝ} {H₂ : Matrix p₂ n₂ ℝ}
    {N : ℕ} {x₀ : (n₁ ⊕ n₂) → ℝ}
    {K₁y : ℕ → Matrix m₁ p₁ ℝ} {K₂y : ℕ → Matrix m₂ p₂ ℝ} {k : ℕ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hPf : Pf.PosSemidef) (hk : k ≤ N)
    (hopt : IsOptimalOutputGain A B Q R Pf H₁ H₂ N x₀ K₁y K₂y) :
    outputOptEq₁ A B Q R Pf H₁ H₂ N x₀ K₁y K₂y k ∧
      outputOptEq₂ A B Q R Pf H₁ H₂ N x₀ K₁y K₂y k :=
  outputOptEqs_of_isStepOptimalOutputGain
    hQ.isHermitian.isSymm hR.isHermitian.isSymm hPf.isHermitian.isSymm hk
    (hopt.isStepOptimalOutputGain k)

/-- **Necessary and sufficient characterization of step optimality**: for `Q, R, Pf ≥ 0` and
`k ≤ N`, `(K₁y, K₂y)` is step-optimal at stage `k` if and only if `outputOptEq₁` and
`outputOptEq₂` hold at stage `k`. -/
theorem isStepOptimalOutputGain_iff_outputOptEqs
    {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ}
    {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {H₁ : Matrix p₁ n₁ ℝ} {H₂ : Matrix p₂ n₂ ℝ}
    {N : ℕ} {x₀ : (n₁ ⊕ n₂) → ℝ}
    {K₁y : ℕ → Matrix m₁ p₁ ℝ} {K₂y : ℕ → Matrix m₂ p₂ ℝ} {k : ℕ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hPf : Pf.PosSemidef) (hk : k ≤ N) :
    IsStepOptimalOutputGain A B Q R Pf H₁ H₂ N x₀ K₁y K₂y k ↔
      outputOptEq₁ A B Q R Pf H₁ H₂ N x₀ K₁y K₂y k ∧
        outputOptEq₂ A B Q R Pf H₁ H₂ N x₀ K₁y K₂y k := by
  refine ⟨outputOptEqs_of_isStepOptimalOutputGain hQ.isHermitian.isSymm
    hR.isHermitian.isSymm hPf.isHermitian.isSymm hk, fun ⟨h1, h2⟩ L₁ L₂ ↦ ?_⟩
  have hpert := outputCost_step_perturbation A B Q H₁ H₂ N x₀ K₁y K₂y hk
    hQ.isHermitian.isSymm hR.isHermitian.isSymm hPf.isHermitian.isSymm
    (L₁ - K₁y k) (L₂ - K₂y k)
  have hPnext_psd := posSemidef_outputBackwardRiccati A B H₁ H₂ N K₁y K₂y hQ hR hPf (k + 1)
  have hE1 : outputOptExpr₁
      (outputUpsilonMat B R (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
      (outputMMat B A (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
      H₁ H₂ (K₁y k) (K₂y k) (outputOuterProd (outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k)) = 0 := h1
  have hE2 : outputOptExpr₂
      (outputUpsilonMat B R (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
      (outputMMat B A (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
      H₁ H₂ (K₁y k) (K₂y k) (outputOuterProd (outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k)) = 0 := h2
  simp only [hE1, hE2, Matrix.mul_zero, Matrix.trace_zero, add_zero, mul_zero, zero_add] at hpert
  have hnn : 0 ≤
      (Matrix.fromBlocks ((L₁ - K₁y k) * H₁) 0 0 ((L₂ - K₂y k) * H₂) *ᵥ
        outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k) ⬝ᵥ
          (R *ᵥ (Matrix.fromBlocks ((L₁ - K₁y k) * H₁) 0 0 ((L₂ - K₂y k) * H₂) *ᵥ
            outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k)) +
        (B *ᵥ (Matrix.fromBlocks ((L₁ - K₁y k) * H₁) 0 0 ((L₂ - K₂y k) * H₂) *ᵥ
          outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k)) ⬝ᵥ
            (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1) *ᵥ
              (B *ᵥ (Matrix.fromBlocks ((L₁ - K₁y k) * H₁) 0 0 ((L₂ - K₂y k) * H₂) *ᵥ
                outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k))) :=
    add_nonneg (posSemidef_quad_nonneg hR _) (posSemidef_quad_nonneg hPnext_psd _)
  rw [add_sub_cancel, add_sub_cancel] at hpert
  linarith

/-- One-step (`N = 0`) global optimality characterization: `(K₁y, K₂y)` globally minimizes `J₀`
if and only if `outputOptEq₁` and `outputOptEq₂` hold at `k = 0`. -/
theorem isOptimalOutputGain_zero_iff
    {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ}
    {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {H₁ : Matrix p₁ n₁ ℝ} {H₂ : Matrix p₂ n₂ ℝ}
    {x₀ : (n₁ ⊕ n₂) → ℝ} {K₁y : ℕ → Matrix m₁ p₁ ℝ} {K₂y : ℕ → Matrix m₂ p₂ ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hPf : Pf.PosSemidef) :
    IsOptimalOutputGain A B Q R Pf H₁ H₂ 0 x₀ K₁y K₂y ↔
      outputOptEq₁ A B Q R Pf H₁ H₂ 0 x₀ K₁y K₂y 0 ∧
        outputOptEq₂ A B Q R Pf H₁ H₂ 0 x₀ K₁y K₂y 0 := by
  refine ⟨outputOptEqs_of_isOptimalOutputGain hQ hR hPf le_rfl, fun h K₁y' K₂y' ↦ ?_⟩
  have hstep := (isStepOptimalOutputGain_iff_outputOptEqs hQ hR hPf le_rfl).mpr h (K₁y' 0) (K₂y' 0)
  have hcongr :
      outputCost A B Q R Pf H₁ H₂ 0 (Function.update K₁y 0 (K₁y' 0))
          (Function.update K₂y 0 (K₂y' 0)) x₀ =
        outputCost A B Q R Pf H₁ H₂ 0 K₁y' K₂y' x₀ := by
    rw [outputCost_eq_sum, outputCost_eq_sum]
    have htraj1 : outputTrajectory A B H₁ H₂ (Function.update K₁y 0 (K₁y' 0))
        (Function.update K₂y 0 (K₂y' 0)) x₀ 1 =
        outputTrajectory A B H₁ H₂ K₁y' K₂y' x₀ 1 :=
      outputTrajectory_congr
        (fun j hj ↦ by have h0 : j = 0 := by { omega }; rw [h0, Function.update_self])
        (fun j hj ↦ by have h0 : j = 0 := by { omega }; rw [h0, Function.update_self])
    rw [htraj1]; simp
  linarith

/-- Specialization to full state feedback (`H₁ = 1`, `H₂ = 1`): `outputOptExpr₁` and
`outputOptExpr₂` collapse to the coupled state-feedback optimality expressions. -/
theorem outputOptEqs_stateFeedback_specialCase [DecidableEq n₁] [DecidableEq n₂]
    (Υ : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ)
    (K₁ : Matrix m₁ n₁ ℝ) (K₂ : Matrix m₂ n₂ ℝ) (X : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    outputOptExpr₁ Υ M (1 : Matrix n₁ n₁ ℝ) (1 : Matrix n₂ n₂ ℝ) K₁ K₂ X =
        Υ.toBlocks₁₁ * K₁ * X.toBlocks₁₁ + M.toBlocks₁₁ * X.toBlocks₁₁ +
          Υ.toBlocks₁₂ * K₂ * X.toBlocks₁₂ᵀ + M.toBlocks₁₂ * X.toBlocks₁₂ᵀ ∧
      outputOptExpr₂ Υ M (1 : Matrix n₁ n₁ ℝ) (1 : Matrix n₂ n₂ ℝ) K₁ K₂ X =
        Υ.toBlocks₁₂ᵀ * K₁ * X.toBlocks₁₂ + M.toBlocks₂₁ * X.toBlocks₁₂ +
          Υ.toBlocks₂₂ * K₂ * X.toBlocks₂₂ + M.toBlocks₂₂ * X.toBlocks₂₂ := by
  simp [outputOptExpr₁_def, outputOptExpr₂_def]

end OptimalityEquations

/-! ### Non-vacuity witness and counterexample to the literal `X₁₁` typo -/

section ExamplesAndErrata

/-- Explicit non-degenerate output-feedback witness (`p₁ = p₂ = Fin 1`, `n₁ = Fin 2`, `n₂ = Fin 1`,
coupled `A`, `B`, non-square `H₁`, strictly positive-definite `Q, R, Pf`) satisfying all standing
hypotheses and achieving global optimality at horizon `N = 0`. -/
theorem outputFeedback_intended_domain_witness :
    let A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks !![1, 1; 0, 1] !![0; 1] !![0, 0] !![1]
    let B : Matrix (Fin 2 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks !![1; 0] !![0; 1] !![0] !![1]
    let Q : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := 1
    let R : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let Pf : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := 1
    let H₁ : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let H₂ : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let x₀ : (Fin 2 ⊕ Fin 1) → ℝ := Sum.elim ![1, 0] ![0]
    let K₁y : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![(-1 / 2 : ℝ)]
    let K₂y : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    Q.PosSemidef ∧ R.PosDef ∧ Pf.PosSemidef ∧
      IsOptimalOutputGain A B Q R Pf H₁ H₂ 0 x₀ K₁y K₂y ∧
      outputOptEq₁ A B Q R Pf H₁ H₂ 0 x₀ K₁y K₂y 0 ∧
      outputOptEq₂ A B Q R Pf H₁ H₂ 0 x₀ K₁y K₂y 0 := by
  intro A B Q R Pf H₁ H₂ x₀ K₁y K₂y
  have hQ : Q.PosSemidef := Matrix.PosSemidef.one
  have hR : R.PosDef := Matrix.PosDef.one
  have hPf : Pf.PosSemidef := Matrix.PosSemidef.one
  have h1 : outputOptEq₁ A B Q R Pf H₁ H₂ 0 x₀ K₁y K₂y 0 := by
    rw [outputOptEq₁_def, outputOptExpr₁_def, show (0 : ℕ) + 1 = 1 from rfl,
      outputBackwardRiccati_terminal]
    ext i j; fin_cases i; fin_cases j
    simp [A, B, R, Pf, H₁, H₂, x₀, K₁y, K₂y, outputUpsilonMat, outputMMat,
      outputOuterProd, outputTrajectory, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.mul_apply, Matrix.vecMulVec_apply]
    norm_num
  have h2 : outputOptEq₂ A B Q R Pf H₁ H₂ 0 x₀ K₁y K₂y 0 := by
    rw [outputOptEq₂_def, outputOptExpr₂_def, show (0 : ℕ) + 1 = 1 from rfl,
      outputBackwardRiccati_terminal]
    ext i j; fin_cases i; fin_cases j
    simp [A, B, R, Pf, H₁, H₂, x₀, K₁y, K₂y, outputUpsilonMat, outputMMat,
      outputOuterProd, outputTrajectory, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
      Matrix.toBlocks₂₂, Matrix.mul_apply, Matrix.vecMulVec_apply]
  exact ⟨hQ, hR, hPf, (isOptimalOutputGain_zero_iff hQ hR.posSemidef hPf).mpr ⟨h1, h2⟩, h1, h2⟩

/-- Counterexample demonstrating that replacing $X_{12}(k)$ by $X_{11}(k)$ in the leading term of
the second optimality equation fails at a globally optimal controller even when $Q, R, P_f \succ 0$
and $H_1 = H_2 = I_1$. -/
theorem outputOptEq₂_literal_X₁₁_counterexample :
    let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks !![1] !![1] !![0] !![1]
    let Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let R : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let Pf : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let H₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let H₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x₀ : (Fin 1 ⊕ Fin 1) → ℝ := Sum.elim ![1] ![0]
    let K₁y : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![(-1 / 2 : ℝ)]
    let K₂y : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let Pnext := outputBackwardRiccati A B Q R Pf H₁ H₂ 0 K₁y K₂y 1
    let Υ := outputUpsilonMat B R Pnext
    let M := outputMMat B A Pnext
    let X := outputOuterProd (outputTrajectory A B H₁ H₂ K₁y K₂y x₀ 0)
    Q.PosDef ∧ R.PosDef ∧ Pf.PosDef ∧
      IsOptimalOutputGain A B Q R Pf H₁ H₂ 0 x₀ K₁y K₂y ∧
      outputOptEq₁ A B Q R Pf H₁ H₂ 0 x₀ K₁y K₂y 0 ∧
      outputOptEq₂ A B Q R Pf H₁ H₂ 0 x₀ K₁y K₂y 0 ∧
      Υ.toBlocks₁₂ᵀ * K₁y 0 * H₁ * X.toBlocks₁₁ * H₂ᵀ +
        M.toBlocks₂₁ * X.toBlocks₁₂ * H₂ᵀ +
        Υ.toBlocks₂₂ * K₂y 0 * H₂ * X.toBlocks₂₂ * H₂ᵀ +
        M.toBlocks₂₂ * X.toBlocks₂₂ * H₂ᵀ ≠ 0 := by
  intro A B Q R Pf H₁ H₂ x₀ K₁y K₂y Pnext Υ M X
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hR : R.PosDef := Matrix.PosDef.one
  have hPf : Pf.PosDef := Matrix.PosDef.one
  have h1 : outputOptEq₁ A B Q R Pf H₁ H₂ 0 x₀ K₁y K₂y 0 := by
    rw [outputOptEq₁_def, outputOptExpr₁_def, show (0 : ℕ) + 1 = 1 from rfl,
      outputBackwardRiccati_terminal]
    ext i j; fin_cases i; fin_cases j
    simp [A, B, R, Pf, H₁, H₂, x₀, K₁y, K₂y, outputUpsilonMat, outputMMat,
      outputOuterProd, outputTrajectory, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.mul_apply, Matrix.vecMulVec_apply]
    norm_num
  have h2 : outputOptEq₂ A B Q R Pf H₁ H₂ 0 x₀ K₁y K₂y 0 := by
    rw [outputOptEq₂_def, outputOptExpr₂_def, show (0 : ℕ) + 1 = 1 from rfl,
      outputBackwardRiccati_terminal]
    ext i j; fin_cases i; fin_cases j
    simp [A, B, R, Pf, H₁, H₂, x₀, K₁y, K₂y, outputUpsilonMat, outputMMat,
      outputOuterProd, outputTrajectory, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
      Matrix.toBlocks₂₂, Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hopt : IsOptimalOutputGain A B Q R Pf H₁ H₂ 0 x₀ K₁y K₂y :=
    (isOptimalOutputGain_zero_iff hQ.posSemidef hR.posSemidef hPf.posSemidef).mpr ⟨h1, h2⟩
  have hne : Υ.toBlocks₁₂ᵀ * K₁y 0 * H₁ * X.toBlocks₁₁ * H₂ᵀ +
      M.toBlocks₂₁ * X.toBlocks₁₂ * H₂ᵀ +
      Υ.toBlocks₂₂ * K₂y 0 * H₂ * X.toBlocks₂₂ * H₂ᵀ +
      M.toBlocks₂₂ * X.toBlocks₂₂ * H₂ᵀ ≠ 0 := by
    intro hzero
    have h00 := congrArg (fun E : Matrix (Fin 1) (Fin 1) ℝ ↦ E 0 0) hzero
    simp only [Υ, M, X, Pnext, A, B, R, Pf, H₁, H₂, x₀, K₁y, K₂y,
      outputUpsilonMat, outputMMat, outputBackwardRiccati_terminal, outputOuterProd,
      outputTrajectory_zero, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
      Matrix.toBlocks₂₂, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, Matrix.zero_apply] at h00
    norm_num at h00
  exact ⟨hQ, hR, hPf, hopt, h1, h2, hne⟩

end ExamplesAndErrata

end Papers.arxiv_2409_04144

end
