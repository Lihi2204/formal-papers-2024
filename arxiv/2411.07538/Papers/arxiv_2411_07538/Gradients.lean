module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingqing Song, Boran Han, Shuai Zhang, Jie
   Ding, Mingyi Hong, "Unraveling the Gradient Descent Dynamics of Transformers",
   arXiv:2411.07538 (v1), https://arxiv.org/abs/2411.07538. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07538.Defs

/-!
# Exact Gradients, Score Jacobians, Parameter Packings, and GD Trajectories

This module defines the exact analytical gradients and score Jacobians for Softmax and Gaussian
multi-head Transformers, isometric Hilbert-space packings of weight families, discrete gradient
descent trajectories (`W^V`, `(W^Q, W^K, W^V)`, and `W^Q`), and the downstream linear MLP
extension studied in Song et al. (`arXiv:2411.07538v1`).

## Main declarations

- Exact gradients and score Jacobians: `gradWVBlock`, `gradWVDense`, `softmaxScoreGradSample`,
  `softmaxGradWQ`, `softmaxGradWK`, `gaussianScoreGradSample`, `gaussianScoreJacWQSample`,
  `gaussianScoreJacWQ`, `gaussianScoreJacAllWQ`, `gaussianGradWQ`, `gaussianGradWK`.
- Parameter norms and Hilbert-space packings: `headFrobNorm`, `paramFrobNorm`, `packHead`,
  `unpackHead`, `packParam`, `unpackQ`, `unpackK`, `unpackV`.
- Discrete gradient descent trajectories and linear MLP extension: `gdVStep`, `gdVTraj`,
  `gdQKVStep`, `gdQKVTraj`, `gdSoftmaxQStep`, `gdSoftmaxQTraj`, `gdGaussianQStep`,
  `gdGaussianQTraj`, `mlpLayer`, `mlpProdRange`, `mlpLoss`, `mlpGradLayer`, `gdMLPStep`,
  `gdMLPTraj`.

## Source correspondence

- Section 4.1 (Theorem 1, Theorem 2, Eq. (12)): `gdVTraj`, `gdQKVTraj`,
  `mlpProdRange`, `mlpLoss`, `gdMLPTraj`.
- Section 4.2 (Theorem 3): `gdGaussianQTraj`, `gdSoftmaxQTraj`, `gaussianScoreJacAllWQ`.
- Appendix 1.2 & 1.4 (Lemma 1, Lemma 6): `gradWVBlock`,
  `gradWVDense`, `softmaxScoreGradSample`, `softmaxGradWQ`, `softmaxGradWK`,
  `gaussianScoreGradSample`, `gaussianScoreJacWQSample`, `gaussianScoreJacWQ`, `gaussianGradWQ`,
  `gaussianGradWK`.
-/

public section

noncomputable section

open scoped Matrix Kronecker InnerProductSpace

namespace Papers.arxiv_2411_07538

/-! ### 1. Exact Gradients and Score Jacobians -/

section Gradients

/-- Per-head value gradient `(∇_{W^V} f)_h = ∑_i (S_{ih} X_i)ᵀ (MH(M; X_i) - y_i) (W_h^O)ᵀ`
for block-diagonal `W^V = diag(W_1^V, ..., W_H^V)`. -/
def gradWVBlock {N n H D d : ℕ} (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (h : Fin H) : Matrix (Fin D) (Fin d) ℝ :=
  ∑ i : Fin N, (S i h * X i)ᵀ * (mhSample (S i) (X i) W_V W_O - y i) * (headOutput W_O h)ᵀ

/-- Definitional expansion of `gradWVBlock`. -/
theorem gradWVBlock_def {N n H D d : ℕ} (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (h : Fin H) :
    gradWVBlock S X y W_V W_O h =
      ∑ i : Fin N,
        (S i h * X i)ᵀ * (mhSample (S i) (X i) W_V W_O - y i) * (headOutput W_O h)ᵀ := by
  rfl

/-- Dense matrix `Bᵀ (MH(M; X) - y) (W^O)ᵀ ∈ ℝ^{(H × D) × (H × d)}`, which coincides with
the gradient with respect to an unconstrained `HD × Hd` value matrix (and with `blockDiag
(gradWVBlock ...)` when `H = 1`). -/
def gradWVDense {N n H D d : ℕ} (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    Matrix (Fin H × Fin D) (Fin H × Fin d) ℝ :=
  (featureMatrix S X)ᵀ * (mhBatch S X W_V W_O - stackY y) * W_Oᵀ

/-- Definitional expansion of `gradWVDense`. -/
theorem gradWVDense_def {N n H D d : ℕ} (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    gradWVDense S X y W_V W_O =
      (featureMatrix S X)ᵀ * (mhBatch S X W_V W_O - stackY y) * W_Oᵀ := by
  rfl

/-- Diagonal `(h, h)` block of the dense value gradient equals the per-head gradient
`gradWVBlock`. -/
theorem gradWVDense_diag_block_eq {N n H D d : ℕ}
    (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (h : Fin H) (r : Fin D) (s : Fin d) :
    gradWVDense S X y W_V W_O (h, r) (h, s) = gradWVBlock S X y W_V W_O h r s := by
  rw [gradWVDense_def, gradWVBlock_def, Matrix.mul_apply, Matrix.sum_apply (α := ℝ)]
  simp only [Fin.sum_univ_one, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.mul_apply, Finset.sum_mul, headOutput_apply, featureMatrix_apply]

/-- For a single head (`H = 1`), `blockDiag` of `gradWVBlock` equals `gradWVDense`. -/
theorem blockDiag_gradWVBlock_eq_of_one {N n D d : ℕ}
    (S : Fin N → Fin 1 → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_V : Fin 1 → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin 1 × Fin d) (Fin 1) ℝ) :
    blockDiag (gradWVBlock S X y W_V W_O) = gradWVDense S X y W_V W_O := by
  ext ⟨h₁, r⟩ ⟨h₂, s⟩
  fin_cases h₁
  fin_cases h₂
  rw [blockDiag_apply_same, gradWVDense_diag_block_eq]

/-- Score gradient `∂f(M; X_i)/∂C_{ih} ∈ ℝ^{n × n}` for Softmax attention, where
`(∂f_i/∂C_{ih})_{kj} = S_{ih,kj} (R_{ih,kj} - ∑_q S_{ih,kq} R_{ih,kq})` with
`R_{ih} = (MH(M; X_i) - y_i) (W_h^O)ᵀ (X_i W_h^V)ᵀ`. -/
def softmaxScoreGradSample {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (y_i : Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) : Matrix (Fin n) (Fin n) ℝ :=
  let S_ih := softmaxKernel X_i (W_Q h) (W_K h)
  let R_ih := (softmaxMH X_i W_Q W_K W_V W_O - y_i) * (headOutput W_O h)ᵀ * (X_i * W_V h)ᵀ
  Matrix.of fun k j ↦ S_ih k j * (R_ih k j - ∑ q : Fin n, S_ih k q * R_ih k q)

/-- Definitional expansion of `softmaxScoreGradSample`. -/
theorem softmaxScoreGradSample_def {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (y_i : Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    softmaxScoreGradSample X_i y_i W_Q W_K W_V W_O h =
      let S_ih := softmaxKernel X_i (W_Q h) (W_K h)
      let R_ih := (softmaxMH X_i W_Q W_K W_V W_O - y_i) * (headOutput W_O h)ᵀ * (X_i * W_V h)ᵀ
      Matrix.of fun k j ↦ S_ih k j * (R_ih k j - ∑ q : Fin n, S_ih k q * R_ih k q) := by
  rfl

@[simp]
theorem softmaxScoreGradSample_apply {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (y_i : Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) (k j : Fin n) :
    softmaxScoreGradSample X_i y_i W_Q W_K W_V W_O h k j =
      let S_ih := softmaxKernel X_i (W_Q h) (W_K h)
      let R_ih := (softmaxMH X_i W_Q W_K W_V W_O - y_i) * (headOutput W_O h)ᵀ * (X_i * W_V h)ᵀ
      S_ih k j * (R_ih k j - ∑ q : Fin n, S_ih k q * R_ih k q) := by
  rfl

/-- Exact gradient `∂f(M; X)/∂W_h^Q = ∑_i (1 / √d) X_iᵀ (∂f(M; X_i)/∂C_{ih}) X_i W_h^K`
for Softmax attention. -/
def softmaxGradWQ {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) : Matrix (Fin D) (Fin d) ℝ :=
  ∑ i : Fin N,
    (1 / Real.sqrt d) • ((X i)ᵀ * softmaxScoreGradSample (X i) (y i) W_Q W_K W_V W_O h *
      (X i * W_K h))

/-- Definitional expansion of `softmaxGradWQ`. -/
theorem softmaxGradWQ_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    softmaxGradWQ X y W_Q W_K W_V W_O h =
      ∑ i : Fin N,
        (1 / Real.sqrt d) • ((X i)ᵀ * softmaxScoreGradSample (X i) (y i) W_Q W_K W_V W_O h *
          (X i * W_K h)) := by
  rfl

/-- Exact gradient `∂f(M; X)/∂W_h^K = ∑_i (1 / √d) X_iᵀ (∂f(M; X_i)/∂C_{ih})ᵀ X_i W_h^Q`
for Softmax attention. -/
def softmaxGradWK {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) : Matrix (Fin D) (Fin d) ℝ :=
  ∑ i : Fin N,
    (1 / Real.sqrt d) • ((X i)ᵀ * (softmaxScoreGradSample (X i) (y i) W_Q W_K W_V W_O h)ᵀ *
      (X i * W_Q h))

/-- Definitional expansion of `softmaxGradWK`. -/
theorem softmaxGradWK_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    softmaxGradWK X y W_Q W_K W_V W_O h =
      ∑ i : Fin N,
        (1 / Real.sqrt d) • ((X i)ᵀ * (softmaxScoreGradSample (X i) (y i) W_Q W_K W_V W_O h)ᵀ *
          (X i * W_Q h)) := by
  rfl

/-- Score gradient `∂f(M; X_i)/∂C_{ih} = R_{ih} ⊙ S_{ih} ∈ ℝ^{n × n}` for Gaussian attention. -/
def gaussianScoreGradSample {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (y_i : Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) : Matrix (Fin n) (Fin n) ℝ :=
  ((gaussianMH X_i W_Q W_K W_V W_O - y_i) * (headOutput W_O h)ᵀ * (X_i * W_V h)ᵀ) ⊙
    gaussianKernel X_i (W_Q h) (W_K h)

/-- Definitional expansion of `gaussianScoreGradSample`. -/
theorem gaussianScoreGradSample_def {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (y_i : Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    gaussianScoreGradSample X_i y_i W_Q W_K W_V W_O h =
      ((gaussianMH X_i W_Q W_K W_V W_O - y_i) * (headOutput W_O h)ᵀ * (X_i * W_V h)ᵀ) ⊙
        gaussianKernel X_i (W_Q h) (W_K h) := by
  rfl

/-- Sample score Jacobian `∂C_{ih}/∂W_h^Q ∈ ℝ^{(n × n) × (D × d)}` for Gaussian attention,
with entry `-(1 / √d) X_{i,k,r} ((X_i W_h^Q)_{k,s} - (X_i W_h^K)_{j,s})`. -/
def gaussianScoreJacWQSample {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Qh W_Kh : Matrix (Fin D) (Fin d) ℝ) :
    Matrix (Fin n × Fin n) (Fin D × Fin d) ℝ :=
  Matrix.of fun (k, j) (r, s) ↦ -(1 / Real.sqrt d) * X_i k r * ((X_i * W_Qh) k s - (X_i * W_Kh) j s)

/-- Definitional expansion of `gaussianScoreJacWQSample`. -/
theorem gaussianScoreJacWQSample_def {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Qh W_Kh : Matrix (Fin D) (Fin d) ℝ) :
    gaussianScoreJacWQSample X_i W_Qh W_Kh =
      Matrix.of fun (k, j) (r, s) ↦
        -(1 / Real.sqrt d) * X_i k r * ((X_i * W_Qh) k s - (X_i * W_Kh) j s) := by
  rfl

@[simp]
theorem gaussianScoreJacWQSample_apply {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Qh W_Kh : Matrix (Fin D) (Fin d) ℝ) (k j : Fin n) (r : Fin D) (s : Fin d) :
    gaussianScoreJacWQSample X_i W_Qh W_Kh (k, j) (r, s) =
      -(1 / Real.sqrt d) * X_i k r * ((X_i * W_Qh) k s - (X_i * W_Kh) j s) := by
  rfl

/-- Per-head stacked score Jacobian `∂C_h/∂W_h^Q ∈ ℝ^{(N × n × n) × (D × d)}` across all `N`
samples for Gaussian attention. -/
@[expose] def gaussianScoreJacWQ {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) (h : Fin H) :
    Matrix (Fin N × Fin n × Fin n) (Fin D × Fin d) ℝ :=
  Matrix.of fun (i, kj) rs ↦ gaussianScoreJacWQSample (X i) (W_Q h) (W_K h) kj rs

/-- Definitional expansion of `gaussianScoreJacWQ`. -/
theorem gaussianScoreJacWQ_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) (h : Fin H) :
    gaussianScoreJacWQ X W_Q W_K h =
      Matrix.of fun (i, kj) rs ↦ gaussianScoreJacWQSample (X i) (W_Q h) (W_K h) kj rs := by
  rfl

@[simp]
theorem gaussianScoreJacWQ_apply {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) (h : Fin H)
    (i : Fin N) (kj : Fin n × Fin n) (rs : Fin D × Fin d) :
    gaussianScoreJacWQ X W_Q W_K h (i, kj) rs =
      gaussianScoreJacWQSample (X i) (W_Q h) (W_K h) kj rs := by
  rfl

/-- Full score Jacobian `∂C/∂W_h^Q ∈ ℝ^{(N × H × n × n) × (D × d)}` across all `H` heads,
which vanishes on blocks `h' ≠ h`. -/
def gaussianScoreJacAllWQ {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) (h : Fin H) :
    Matrix (Fin N × Fin H × Fin n × Fin n) (Fin D × Fin d) ℝ :=
  Matrix.of fun (i, h', kj) rs ↦
    if h' = h then gaussianScoreJacWQSample (X i) (W_Q h) (W_K h) kj rs else 0

/-- Definitional expansion of `gaussianScoreJacAllWQ`. -/
theorem gaussianScoreJacAllWQ_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) (h : Fin H) :
    gaussianScoreJacAllWQ X W_Q W_K h =
      Matrix.of fun (i, h', kj) rs ↦
        if h' = h then gaussianScoreJacWQSample (X i) (W_Q h) (W_K h) kj rs else 0 := by
  rfl

@[simp]
theorem gaussianScoreJacAllWQ_apply {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) (h : Fin H)
    (i : Fin N) (h' : Fin H) (kj : Fin n × Fin n) (rs : Fin D × Fin d) :
    gaussianScoreJacAllWQ X W_Q W_K h (i, h', kj) rs =
      if h' = h then gaussianScoreJacWQSample (X i) (W_Q h) (W_K h) kj rs else 0 := by
  rfl

/-- Exact gradient `∂f(M; X)/∂W_h^Q ∈ ℝ^{D × d}` for Gaussian attention. -/
@[expose] def gaussianGradWQ {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) : Matrix (Fin D) (Fin d) ℝ :=
  Matrix.of fun r s ↦
    ∑ i : Fin N, ∑ k : Fin n, ∑ j : Fin n,
      gaussianScoreGradSample (X i) (y i) W_Q W_K W_V W_O h k j *
        gaussianScoreJacWQSample (X i) (W_Q h) (W_K h) (k, j) (r, s)

/-- Definitional expansion of `gaussianGradWQ`. -/
theorem gaussianGradWQ_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    gaussianGradWQ X y W_Q W_K W_V W_O h =
      Matrix.of fun r s ↦
        ∑ i : Fin N, ∑ k : Fin n, ∑ j : Fin n,
          gaussianScoreGradSample (X i) (y i) W_Q W_K W_V W_O h k j *
            gaussianScoreJacWQSample (X i) (W_Q h) (W_K h) (k, j) (r, s) := by
  rfl

@[simp]
theorem gaussianGradWQ_apply {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) (r : Fin D) (s : Fin d) :
    gaussianGradWQ X y W_Q W_K W_V W_O h r s =
      ∑ i : Fin N, ∑ k : Fin n, ∑ j : Fin n,
        gaussianScoreGradSample (X i) (y i) W_Q W_K W_V W_O h k j *
          gaussianScoreJacWQSample (X i) (W_Q h) (W_K h) (k, j) (r, s) := by
  rfl

/-- Exact gradient `∂f(M; X)/∂W_h^K ∈ ℝ^{D × d}` for Gaussian attention. -/
def gaussianGradWK {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) : Matrix (Fin D) (Fin d) ℝ :=
  Matrix.of fun r s ↦
    ∑ i : Fin N, ∑ k : Fin n, ∑ j : Fin n,
      gaussianScoreGradSample (X i) (y i) W_Q W_K W_V W_O h k j *
        ((1 / Real.sqrt d) * X i j r * ((X i * W_Q h) k s - (X i * W_K h) j s))

/-- Definitional expansion of `gaussianGradWK`. -/
theorem gaussianGradWK_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    gaussianGradWK X y W_Q W_K W_V W_O h =
      Matrix.of fun r s ↦
        ∑ i : Fin N, ∑ k : Fin n, ∑ j : Fin n,
          gaussianScoreGradSample (X i) (y i) W_Q W_K W_V W_O h k j *
            ((1 / Real.sqrt d) * X i j r * ((X i * W_Q h) k s - (X i * W_K h) j s)) := by
  rfl

@[simp]
theorem gaussianGradWK_apply {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) (r : Fin D) (s : Fin d) :
    gaussianGradWK X y W_Q W_K W_V W_O h r s =
      ∑ i : Fin N, ∑ k : Fin n, ∑ j : Fin n,
        gaussianScoreGradSample (X i) (y i) W_Q W_K W_V W_O h k j *
          ((1 / Real.sqrt d) * X i j r * ((X i * W_Q h) k s - (X i * W_K h) j s)) := by
  rfl

end Gradients

/-! ### 2. Parameter Norms, Hilbert-Space Packing, and Gradient Descent Trajectories -/

section ParametersAndTrajectories

/-- Multi-head Frobenius norm `‖W‖_F = (∑_{h=1}^H ‖W_h‖_F²)^{1/2}`. -/
def headFrobNorm {H D d : ℕ} (W : Fin H → Matrix (Fin D) (Fin d) ℝ) : ℝ :=
  Real.sqrt (∑ h : Fin H, frobNorm (W h) ^ 2)

/-- Definitional expansion of `headFrobNorm`. -/
theorem headFrobNorm_def {H D d : ℕ} (W : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    headFrobNorm W = Real.sqrt (∑ h : Fin H, frobNorm (W h) ^ 2) := by
  rfl

/-- Non-negativity of `headFrobNorm`. -/
theorem headFrobNorm_nonneg {H D d : ℕ} (W : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    0 ≤ headFrobNorm W :=
  Real.sqrt_nonneg _

/-- Squared multi-head Frobenius norm equals the sum of squared per-head Frobenius norms. -/
theorem headFrobNorm_sq {H D d : ℕ} (W : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    headFrobNorm W ^ 2 = ∑ h : Fin H, frobNorm (W h) ^ 2 := by
  rw [headFrobNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Each head's Frobenius norm `frobNorm (W h)` is bounded above by `headFrobNorm W`. -/
theorem frobNorm_le_headFrobNorm {H D d : ℕ} (W : Fin H → Matrix (Fin D) (Fin d) ℝ) (h : Fin H) :
    frobNorm (W h) ≤ headFrobNorm W := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (headFrobNorm_nonneg _)).mp ?_
  rw [headFrobNorm_sq]
  exact Finset.single_le_sum (f := fun j ↦ frobNorm (W j) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ h)

/-- Multi-head Frobenius norm `headFrobNorm W` equals the Frobenius norm of `blockDiag W`. -/
theorem headFrobNorm_blockDiag {H D d : ℕ} (W : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    headFrobNorm W = frobNorm (blockDiag W) := by
  refine (sq_eq_sq₀ (headFrobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [headFrobNorm_sq, frobNorm_blockDiag_sq]

/-- Joint Frobenius norm `‖M‖_F = (‖W^Q‖_F² + ‖W^K‖_F² + ‖W^V‖_F²)^{1/2}`
of `M = (W^Q, W^K, W^V)`. -/
def paramFrobNorm {H D d : ℕ} (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) : ℝ :=
  Real.sqrt (headFrobNorm W_Q ^ 2 + headFrobNorm W_K ^ 2 + headFrobNorm W_V ^ 2)

/-- Definitional expansion of `paramFrobNorm`. -/
theorem paramFrobNorm_def {H D d : ℕ} (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    paramFrobNorm W_Q W_K W_V =
      Real.sqrt (headFrobNorm W_Q ^ 2 + headFrobNorm W_K ^ 2 + headFrobNorm W_V ^ 2) := by
  rfl

/-- Non-negativity of `paramFrobNorm`. -/
theorem paramFrobNorm_nonneg {H D d : ℕ} (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    0 ≤ paramFrobNorm W_Q W_K W_V :=
  Real.sqrt_nonneg _

/-- Squared joint Frobenius norm equals `‖W^Q‖_F² + ‖W^K‖_F² + ‖W^V‖_F²`. -/
theorem paramFrobNorm_sq {H D d : ℕ} (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    paramFrobNorm W_Q W_K W_V ^ 2 =
      headFrobNorm W_Q ^ 2 + headFrobNorm W_K ^ 2 + headFrobNorm W_V ^ 2 := by
  rw [paramFrobNorm_def, Real.sq_sqrt (by positivity)]

/-- Isometric Hilbert-space packing of a single weight family `W : Fin H → Matrix (Fin D) (Fin d) ℝ`
into `EuclideanSpace ℝ (Fin H × Fin D × Fin d)`. -/
@[expose] def packHead {H D d : ℕ} (W : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin H × Fin D × Fin d) :=
  WithLp.toLp 2 (fun (h, r, s) ↦ W h r s)

/-- Definitional expansion of `packHead`. -/
theorem packHead_def {H D d : ℕ} (W : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    packHead W = WithLp.toLp 2 (fun (h, r, s) ↦ W h r s) := by
  rfl

/-- Inverse unpacking of `EuclideanSpace ℝ (Fin H × Fin D × Fin d)` into a weight family. -/
@[expose] def unpackHead {H D d : ℕ} (p : EuclideanSpace ℝ (Fin H × Fin D × Fin d)) :
    Fin H → Matrix (Fin D) (Fin d) ℝ :=
  fun h ↦ Matrix.of fun r s ↦ p.ofLp (h, r, s)

/-- Definitional expansion of `unpackHead`. -/
theorem unpackHead_def {H D d : ℕ} (p : EuclideanSpace ℝ (Fin H × Fin D × Fin d)) :
    unpackHead p = fun h ↦ Matrix.of fun r s ↦ p.ofLp (h, r, s) := by
  rfl

@[simp]
theorem unpackHead_packHead {H D d : ℕ} (W : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    unpackHead (packHead W) = W := by
  ext h r s
  rfl

@[simp]
theorem packHead_unpackHead {H D d : ℕ} (p : EuclideanSpace ℝ (Fin H × Fin D × Fin d)) :
    packHead (unpackHead p) = p := by
  ext ⟨h, r, s⟩
  rfl

/-- Compatibility of `packHead` with subtraction. -/
theorem packHead_sub {H D d : ℕ} (W₁ W₂ : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    packHead (fun h ↦ W₁ h - W₂ h) = packHead W₁ - packHead W₂ := by
  ext ⟨h, r, s⟩
  rfl

/-- Compatibility of `packHead` with scalar multiplication. -/
theorem packHead_smul {H D d : ℕ} (c : ℝ) (W : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    packHead (fun h ↦ c • W h) = c • packHead W := by
  ext ⟨h, r, s⟩
  rfl

/-- Isometric equality between the Euclidean norm of `packHead W` and `headFrobNorm W`. -/
theorem norm_packHead {H D d : ℕ} (W : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    ‖packHead W‖ = headFrobNorm W := by
  refine (sq_eq_sq₀ (norm_nonneg _) (headFrobNorm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, headFrobNorm_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [frobNorm_sq, Fintype.sum_prod_type]
  simp [packHead_def, Real.norm_eq_abs, sq_abs]

/-- Isometric Hilbert-space packing of `(W^Q, W^K, W^V)` into
`EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)`. -/
@[expose] def packParam {H D d : ℕ} (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d) :=
  WithLp.toLp 2 (fun (slot, h, r, s) ↦
    match slot with
    | ⟨0, _⟩ => W_Q h r s
    | ⟨1, _⟩ => W_K h r s
    | ⟨2, _⟩ => W_V h r s)

/-- Definitional expansion of `packParam`. -/
theorem packParam_def {H D d : ℕ} (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    packParam W_Q W_K W_V =
      WithLp.toLp 2 (fun (slot, h, r, s) ↦
        match slot with
        | ⟨0, _⟩ => W_Q h r s
        | ⟨1, _⟩ => W_K h r s
        | ⟨2, _⟩ => W_V h r s) := by
  rfl

/-- Query weight family extracted from `EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)`. -/
@[expose] def unpackQ {H D d : ℕ} (p : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)) :
    Fin H → Matrix (Fin D) (Fin d) ℝ :=
  fun h ↦ Matrix.of fun r s ↦ p.ofLp (0, h, r, s)

/-- Definitional expansion of `unpackQ`. -/
theorem unpackQ_def {H D d : ℕ} (p : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)) :
    unpackQ p = fun h ↦ Matrix.of fun r s ↦ p.ofLp (0, h, r, s) := by
  rfl

/-- Key weight family extracted from `EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)`. -/
@[expose] def unpackK {H D d : ℕ} (p : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)) :
    Fin H → Matrix (Fin D) (Fin d) ℝ :=
  fun h ↦ Matrix.of fun r s ↦ p.ofLp (1, h, r, s)

/-- Definitional expansion of `unpackK`. -/
theorem unpackK_def {H D d : ℕ} (p : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)) :
    unpackK p = fun h ↦ Matrix.of fun r s ↦ p.ofLp (1, h, r, s) := by
  rfl

/-- Value weight family extracted from `EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)`. -/
@[expose] def unpackV {H D d : ℕ} (p : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)) :
    Fin H → Matrix (Fin D) (Fin d) ℝ :=
  fun h ↦ Matrix.of fun r s ↦ p.ofLp (2, h, r, s)

/-- Definitional expansion of `unpackV`. -/
theorem unpackV_def {H D d : ℕ} (p : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)) :
    unpackV p = fun h ↦ Matrix.of fun r s ↦ p.ofLp (2, h, r, s) := by
  rfl

@[simp]
theorem unpackQ_packParam {H D d : ℕ} (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    unpackQ (packParam W_Q W_K W_V) = W_Q := by
  ext h r s
  rfl

@[simp]
theorem unpackK_packParam {H D d : ℕ} (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    unpackK (packParam W_Q W_K W_V) = W_K := by
  ext h r s
  rfl

@[simp]
theorem unpackV_packParam {H D d : ℕ} (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    unpackV (packParam W_Q W_K W_V) = W_V := by
  ext h r s
  rfl

@[simp]
theorem packParam_unpack {H D d : ℕ} (p : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)) :
    packParam (unpackQ p) (unpackK p) (unpackV p) = p := by
  ext ⟨slot, h, r, s⟩
  fin_cases slot <;> rfl

/-- Compatibility of `packParam` with subtraction. -/
theorem packParam_sub {H D d : ℕ}
    (Q₁ K₁ V₁ Q₂ K₂ V₂ : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    packParam (fun h ↦ Q₁ h - Q₂ h) (fun h ↦ K₁ h - K₂ h) (fun h ↦ V₁ h - V₂ h) =
      packParam Q₁ K₁ V₁ - packParam Q₂ K₂ V₂ := by
  ext ⟨slot, h, r, s⟩
  fin_cases slot <;> rfl

/-- Compatibility of `packParam` with scalar multiplication. -/
theorem packParam_smul {H D d : ℕ} (c : ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    packParam (fun h ↦ c • W_Q h) (fun h ↦ c • W_K h) (fun h ↦ c • W_V h) =
      c • packParam W_Q W_K W_V := by
  ext ⟨slot, h, r, s⟩
  fin_cases slot <;> rfl

/-- Isometric equality between the Euclidean norm of `packParam` and `paramFrobNorm`. -/
theorem norm_packParam {H D d : ℕ} (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    ‖packParam W_Q W_K W_V‖ = paramFrobNorm W_Q W_K W_V := by
  refine (sq_eq_sq₀ (norm_nonneg _) (paramFrobNorm_nonneg _ _ _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, paramFrobNorm_sq, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fintype.sum_prod_type, packParam_def, Real.norm_eq_abs, sq_abs]
  rw [headFrobNorm_sq, headFrobNorm_sq, headFrobNorm_sq]
  simp_rw [frobNorm_sq]

/-- One gradient descent step updating only `W^V` under Softmax attention. -/
@[expose] def gdVStep {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) : Fin H → Matrix (Fin D) (Fin d) ℝ :=
  fun h ↦ W_V h - η • gradWVBlock (softmaxAttentionKernels X W_Q W_K) X y W_V W_O h

/-- Definitional expansion of `gdVStep`. -/
theorem gdVStep_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    gdVStep X y W_Q W_K W_O η W_V =
      fun h ↦ W_V h - η • gradWVBlock (softmaxAttentionKernels X W_Q W_K) X y W_V W_O h := by
  rfl

@[simp]
theorem gdVStep_apply {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (h : Fin H) :
    gdVStep X y W_Q W_K W_O η W_V h =
      W_V h - η • gradWVBlock (softmaxAttentionKernels X W_Q W_K) X y W_V W_O h := by
  rfl

/-- Discrete gradient descent trajectory `t ↦ W_t^V` updating only `W^V` under Softmax
attention. -/
@[expose] def gdVTraj {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_V0 : Fin H → Matrix (Fin D) (Fin d) ℝ) : ℕ → Fin H → Matrix (Fin D) (Fin d) ℝ
  | 0 => W_V0
  | t + 1 => gdVStep X y W_Q W_K W_O η (gdVTraj X y W_Q W_K W_O η W_V0 t)

@[simp]
theorem gdVTraj_zero {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_V0 : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    gdVTraj X y W_Q W_K W_O η W_V0 0 = W_V0 := by
  rfl

@[simp]
theorem gdVTraj_succ {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_V0 : Fin H → Matrix (Fin D) (Fin d) ℝ) (t : ℕ) :
    gdVTraj X y W_Q W_K W_O η W_V0 (t + 1) =
      gdVStep X y W_Q W_K W_O η (gdVTraj X y W_Q W_K W_O η W_V0 t) := by
  rfl

/-- One joint gradient descent step updating `(W^Q, W^K, W^V)` under Softmax attention. -/
@[expose] def gdQKVStep {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (η : ℝ) (M : (Fin H → Matrix (Fin D) (Fin d) ℝ) × (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (Fin H → Matrix (Fin D) (Fin d) ℝ)) :
    (Fin H → Matrix (Fin D) (Fin d) ℝ) × (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (Fin H → Matrix (Fin D) (Fin d) ℝ) :=
  (fun h ↦ M.1 h - η • softmaxGradWQ X y M.1 M.2.1 M.2.2 W_O h,
   fun h ↦ M.2.1 h - η • softmaxGradWK X y M.1 M.2.1 M.2.2 W_O h,
   fun h ↦ M.2.2 h - η • gradWVBlock (softmaxAttentionKernels X M.1 M.2.1) X y M.2.2 W_O h)

/-- Definitional expansion of `gdQKVStep`. -/
theorem gdQKVStep_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (η : ℝ) (M : (Fin H → Matrix (Fin D) (Fin d) ℝ) × (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (Fin H → Matrix (Fin D) (Fin d) ℝ)) :
    gdQKVStep X y W_O η M =
      (fun h ↦ M.1 h - η • softmaxGradWQ X y M.1 M.2.1 M.2.2 W_O h,
       fun h ↦ M.2.1 h - η • softmaxGradWK X y M.1 M.2.1 M.2.2 W_O h,
       fun h ↦ M.2.2 h - η • gradWVBlock (softmaxAttentionKernels X M.1 M.2.1) X y M.2.2 W_O h) :=
  by rfl

@[simp]
theorem gdQKVStep_fst {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (η : ℝ) (M : (Fin H → Matrix (Fin D) (Fin d) ℝ) × (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (Fin H → Matrix (Fin D) (Fin d) ℝ)) (h : Fin H) :
    (gdQKVStep X y W_O η M).1 h = M.1 h - η • softmaxGradWQ X y M.1 M.2.1 M.2.2 W_O h := by
  rfl

@[simp]
theorem gdQKVStep_snd_fst {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (η : ℝ) (M : (Fin H → Matrix (Fin D) (Fin d) ℝ) × (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (Fin H → Matrix (Fin D) (Fin d) ℝ)) (h : Fin H) :
    (gdQKVStep X y W_O η M).2.1 h = M.2.1 h - η • softmaxGradWK X y M.1 M.2.1 M.2.2 W_O h := by
  rfl

@[simp]
theorem gdQKVStep_snd_snd {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (η : ℝ) (M : (Fin H → Matrix (Fin D) (Fin d) ℝ) × (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (Fin H → Matrix (Fin D) (Fin d) ℝ)) (h : Fin H) :
    (gdQKVStep X y W_O η M).2.2 h =
      M.2.2 h - η • gradWVBlock (softmaxAttentionKernels X M.1 M.2.1) X y M.2.2 W_O h := by
  rfl

/-- Discrete gradient descent trajectory `t ↦ (W_t^Q, W_t^K, W_t^V)` under Softmax attention. -/
@[expose] def gdQKVTraj {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (η : ℝ) (M0 : (Fin H → Matrix (Fin D) (Fin d) ℝ) × (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (Fin H → Matrix (Fin D) (Fin d) ℝ)) :
    ℕ → (Fin H → Matrix (Fin D) (Fin d) ℝ) × (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (Fin H → Matrix (Fin D) (Fin d) ℝ)
  | 0 => M0
  | t + 1 => gdQKVStep X y W_O η (gdQKVTraj X y W_O η M0 t)

@[simp]
theorem gdQKVTraj_zero {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (η : ℝ) (M0 : (Fin H → Matrix (Fin D) (Fin d) ℝ) × (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (Fin H → Matrix (Fin D) (Fin d) ℝ)) :
    gdQKVTraj X y W_O η M0 0 = M0 := by
  rfl

@[simp]
theorem gdQKVTraj_succ {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (η : ℝ) (M0 : (Fin H → Matrix (Fin D) (Fin d) ℝ) × (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (Fin H → Matrix (Fin D) (Fin d) ℝ)) (t : ℕ) :
    gdQKVTraj X y W_O η M0 (t + 1) = gdQKVStep X y W_O η (gdQKVTraj X y W_O η M0 t) := by
  rfl

/-- One gradient descent step updating only `W^Q` under Softmax attention. -/
@[expose] def gdSoftmaxQStep {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_Q : Fin H → Matrix (Fin D) (Fin d) ℝ) : Fin H → Matrix (Fin D) (Fin d) ℝ :=
  fun h ↦ W_Q h - η • softmaxGradWQ X y W_Q W_K W_V W_O h

/-- Definitional expansion of `gdSoftmaxQStep`. -/
theorem gdSoftmaxQStep_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_Q : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    gdSoftmaxQStep X y W_K W_V W_O η W_Q =
      fun h ↦ W_Q h - η • softmaxGradWQ X y W_Q W_K W_V W_O h := by
  rfl

@[simp]
theorem gdSoftmaxQStep_apply {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_Q : Fin H → Matrix (Fin D) (Fin d) ℝ) (h : Fin H) :
    gdSoftmaxQStep X y W_K W_V W_O η W_Q h =
      W_Q h - η • softmaxGradWQ X y W_Q W_K W_V W_O h := by
  rfl

/-- Discrete gradient descent trajectory `t ↦ W_t^Q` updating only `W^Q` under Softmax
attention. -/
@[expose] def gdSoftmaxQTraj {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_Q0 : Fin H → Matrix (Fin D) (Fin d) ℝ) : ℕ → Fin H → Matrix (Fin D) (Fin d) ℝ
  | 0 => W_Q0
  | t + 1 => gdSoftmaxQStep X y W_K W_V W_O η (gdSoftmaxQTraj X y W_K W_V W_O η W_Q0 t)

@[simp]
theorem gdSoftmaxQTraj_zero {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_Q0 : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    gdSoftmaxQTraj X y W_K W_V W_O η W_Q0 0 = W_Q0 := by
  rfl

@[simp]
theorem gdSoftmaxQTraj_succ {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_Q0 : Fin H → Matrix (Fin D) (Fin d) ℝ) (t : ℕ) :
    gdSoftmaxQTraj X y W_K W_V W_O η W_Q0 (t + 1) =
      gdSoftmaxQStep X y W_K W_V W_O η (gdSoftmaxQTraj X y W_K W_V W_O η W_Q0 t) := by
  rfl

/-- One gradient descent step updating only `W^Q` under Gaussian attention. -/
@[expose] def gdGaussianQStep {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_Q : Fin H → Matrix (Fin D) (Fin d) ℝ) : Fin H → Matrix (Fin D) (Fin d) ℝ :=
  fun h ↦ W_Q h - η • gaussianGradWQ X y W_Q W_K W_V W_O h

/-- Definitional expansion of `gdGaussianQStep`. -/
theorem gdGaussianQStep_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_Q : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    gdGaussianQStep X y W_K W_V W_O η W_Q =
      fun h ↦ W_Q h - η • gaussianGradWQ X y W_Q W_K W_V W_O h := by
  rfl

@[simp]
theorem gdGaussianQStep_apply {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_Q : Fin H → Matrix (Fin D) (Fin d) ℝ) (h : Fin H) :
    gdGaussianQStep X y W_K W_V W_O η W_Q h =
      W_Q h - η • gaussianGradWQ X y W_Q W_K W_V W_O h := by
  rfl

/-- Discrete gradient descent trajectory `t ↦ W_t^Q` updating only `W^Q` under Gaussian
attention. -/
@[expose] def gdGaussianQTraj {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_Q0 : Fin H → Matrix (Fin D) (Fin d) ℝ) : ℕ → Fin H → Matrix (Fin D) (Fin d) ℝ
  | 0 => W_Q0
  | t + 1 => gdGaussianQStep X y W_K W_V W_O η (gdGaussianQTraj X y W_K W_V W_O η W_Q0 t)

@[simp]
theorem gdGaussianQTraj_zero {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_Q0 : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    gdGaussianQTraj X y W_K W_V W_O η W_Q0 0 = W_Q0 := by
  rfl

@[simp]
theorem gdGaussianQTraj_succ {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_Q0 : Fin H → Matrix (Fin D) (Fin d) ℝ) (t : ℕ) :
    gdGaussianQTraj X y W_K W_V W_O η W_Q0 (t + 1) =
      gdGaussianQStep X y W_K W_V W_O η (gdGaussianQTraj X y W_K W_V W_O η W_Q0 t) := by
  rfl

/-- `b`-th linear MLP layer `W^{b+1}` reindexed by natural-number bounds `b + 1 ≤ L`. -/
def mlpLayer {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (b : ℕ) (hb : b + 1 ≤ L) :
    Matrix (Fin (dims ⟨b, by omega⟩)) (Fin (dims ⟨b + 1, Nat.lt_succ_of_le hb⟩)) ℝ :=
  (W ⟨b, by omega⟩).submatrix
    (finCongr (rfl : dims ⟨b, by omega⟩ = dims (⟨b, by omega⟩ : Fin L).castSucc))
    (finCongr (rfl : dims ⟨b + 1, Nat.lt_succ_of_le hb⟩ = dims (⟨b, by omega⟩ : Fin L).succ))

/-- Definitional expansion of `mlpLayer`. -/
theorem mlpLayer_def {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (b : ℕ) (hb : b + 1 ≤ L) :
    mlpLayer dims W b hb =
      (W ⟨b, by omega⟩).submatrix
        (finCongr (rfl : dims ⟨b, by omega⟩ = dims (⟨b, by omega⟩ : Fin L).castSucc))
        (finCongr
          (rfl : dims ⟨b + 1, Nat.lt_succ_of_le hb⟩ = dims (⟨b, by omega⟩ : Fin L).succ)) := by
  rfl

/-- Contiguous product `W^{a+1} ⋯ W^b` of linear MLP layers `W^l ∈ ℝ^{n_{l-1} × n_l}`. -/
def mlpProdRange {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :
    (a b : ℕ) → (hab : a ≤ b) → (hb : b ≤ L) →
      Matrix (Fin (dims ⟨a, by omega⟩)) (Fin (dims ⟨b, by omega⟩)) ℝ
  | a, 0, hab, _ => by
      have ha : a = 0 := by omega
      subst ha
      exact 1
  | a, b + 1, hab, hb =>
      if h : a = b + 1 then by
        subst h
        exact 1
      else
        mlpProdRange dims W a b (by omega) (by omega) * mlpLayer dims W b hb

@[simp]
theorem mlpProdRange_self {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (a : ℕ) (ha : a ≤ L) :
    mlpProdRange dims W a a le_rfl ha = 1 := by
  cases a with
  | zero => rfl
  | succ b => simp [mlpProdRange]

/-- Rightward recursion for `mlpProdRange` on `[a, b + 1]`. -/
theorem mlpProdRange_succ {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (a b : ℕ) (hab : a ≤ b) (hb : b + 1 ≤ L) :
    mlpProdRange dims W a (b + 1) (by omega) hb =
      mlpProdRange dims W a b hab (by omega) * mlpLayer dims W b hb := by
  have hne : a ≠ b + 1 := by omega
  simp [mlpProdRange, hne]

/-- Splitting the full linear MLP product across layer `l` into prefix, layer `l`, and suffix. -/
theorem mlpProdRange_split {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (l : Fin L) :
    mlpProdRange dims W 0 L (Nat.zero_le L) le_rfl =
      mlpProdRange dims W 0 l.1 (Nat.zero_le _) l.isLt.le *
        mlpLayer dims W l.1 l.isLt *
        mlpProdRange dims W (l.1 + 1) L l.isLt le_rfl := by
  suffices h : ∀ (b : ℕ) (hlb : l.1 + 1 ≤ b) (hb : b ≤ L),
      mlpProdRange dims W 0 b (Nat.zero_le b) hb =
        mlpProdRange dims W 0 l.1 (Nat.zero_le _) l.isLt.le *
          mlpLayer dims W l.1 l.isLt *
          mlpProdRange dims W (l.1 + 1) b hlb hb from
    h L l.isLt le_rfl
  intro b
  induction b with
  | zero =>
      intro hlb _
      omega
  | succ k ih =>
      intro hlk hk
      by_cases heq : l.1 = k
      · subst heq
        rw [mlpProdRange_succ _ _ 0 l.1 (Nat.zero_le _) hk, mlpProdRange_self, Matrix.mul_one]
      · have hlk' : l.1 + 1 ≤ k := by omega
        rw [mlpProdRange_succ _ _ 0 k (Nat.zero_le _) hk,
          mlpProdRange_succ _ _ (l.1 + 1) k hlk' hk,
          ih hlk' (by omega), Matrix.mul_assoc]

/-- Empirical `ℓ²` objective `(1/2) ∑_i ‖MH(M; X_i) W^1 ⋯ W^L - y_i‖₂²` for the Transformer
with `L`-layer linear MLP (`dims 0 = 1`, `dims (Fin.last L) = 1`). -/
def mlpLoss {N n H D d L : ℕ} (dims : Fin (L + 1) → ℕ)
    (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (W_mlp : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) : ℝ :=
  let P : Matrix (Fin 1) (Fin 1) ℝ :=
    (mlpProdRange dims W_mlp 0 L (Nat.zero_le L) le_rfl).submatrix
      (finCongr h0.symm) (finCongr hL.symm)
  softmaxLoss X y W_Q W_K W_V (W_O * P)

/-- Definitional expansion of `mlpLoss`. -/
theorem mlpLoss_def {N n H D d L : ℕ} (dims : Fin (L + 1) → ℕ)
    (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (W_mlp : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :
    mlpLoss dims h0 hL X y W_Q W_K W_V W_O W_mlp =
      softmaxLoss X y W_Q W_K W_V
        (W_O * (mlpProdRange dims W_mlp 0 L (Nat.zero_le L) le_rfl).submatrix
          (finCongr h0.symm) (finCongr hL.symm)) := by
  rfl

/-- Exact gradient of `mlpLoss` with respect to MLP layer `W^l`. -/
def mlpGradLayer {N n H D d L : ℕ} (dims : Fin (L + 1) → ℕ)
    (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (W_mlp : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (l : Fin L) : Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ :=
  let P : Matrix (Fin 1) (Fin 1) ℝ :=
    (mlpProdRange dims W_mlp 0 L (Nat.zero_le L) le_rfl).submatrix
      (finCongr h0.symm) (finCongr hL.symm)
  let A_left : Matrix (Fin 1) (Fin (dims l.castSucc)) ℝ :=
    (mlpProdRange dims W_mlp 0 l.1 (Nat.zero_le _) l.isLt.le).submatrix
      (finCongr h0.symm) id
  let A_right : Matrix (Fin (dims l.succ)) (Fin 1) ℝ :=
    (mlpProdRange dims W_mlp (l.1 + 1) L l.isLt le_rfl).submatrix
      id (finCongr hL.symm)
  ∑ i : Fin N,
    (softmaxMH (X i) W_Q W_K W_V W_O * A_left)ᵀ *
      (softmaxMH (X i) W_Q W_K W_V (W_O * P) - y i) * A_rightᵀ

/-- Definitional expansion of `mlpGradLayer`. -/
theorem mlpGradLayer_def {N n H D d L : ℕ} (dims : Fin (L + 1) → ℕ)
    (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (W_mlp : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (l : Fin L) :
    mlpGradLayer dims h0 hL X y W_Q W_K W_V W_O W_mlp l =
      let P : Matrix (Fin 1) (Fin 1) ℝ :=
        (mlpProdRange dims W_mlp 0 L (Nat.zero_le L) le_rfl).submatrix
          (finCongr h0.symm) (finCongr hL.symm)
      let A_left : Matrix (Fin 1) (Fin (dims l.castSucc)) ℝ :=
        (mlpProdRange dims W_mlp 0 l.1 (Nat.zero_le _) l.isLt.le).submatrix
          (finCongr h0.symm) id
      let A_right : Matrix (Fin (dims l.succ)) (Fin 1) ℝ :=
        (mlpProdRange dims W_mlp (l.1 + 1) L l.isLt le_rfl).submatrix
          id (finCongr hL.symm)
      ∑ i : Fin N,
        (softmaxMH (X i) W_Q W_K W_V W_O * A_left)ᵀ *
          (softmaxMH (X i) W_Q W_K W_V (W_O * P) - y i) * A_rightᵀ := by
  rfl

/-- One joint gradient descent step for the Transformer with `L`-layer linear MLP. -/
@[expose] def gdMLPStep {N n H D d L : ℕ} (dims : Fin (L + 1) → ℕ)
    (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (M : (Fin H → Matrix (Fin D) (Fin d) ℝ) × (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)) :
    (Fin H → Matrix (Fin D) (Fin d) ℝ) × (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :=
  let P : Matrix (Fin 1) (Fin 1) ℝ :=
    (mlpProdRange dims M.2.2.2 0 L (Nat.zero_le L) le_rfl).submatrix
      (finCongr h0.symm) (finCongr hL.symm)
  let qkv := gdQKVStep X y (W_O * P) η (M.1, M.2.1, M.2.2.1)
  (qkv.1, qkv.2.1, qkv.2.2,
   fun l ↦ M.2.2.2 l - η • mlpGradLayer dims h0 hL X y M.1 M.2.1 M.2.2.1 W_O M.2.2.2 l)

/-- Definitional expansion of `gdMLPStep`. -/
theorem gdMLPStep_def {N n H D d L : ℕ} (dims : Fin (L + 1) → ℕ)
    (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (M : (Fin H → Matrix (Fin D) (Fin d) ℝ) × (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)) :
    gdMLPStep dims h0 hL X y W_O η M =
      let P : Matrix (Fin 1) (Fin 1) ℝ :=
        (mlpProdRange dims M.2.2.2 0 L (Nat.zero_le L) le_rfl).submatrix
          (finCongr h0.symm) (finCongr hL.symm)
      let qkv := gdQKVStep X y (W_O * P) η (M.1, M.2.1, M.2.2.1)
      (qkv.1, qkv.2.1, qkv.2.2,
       fun l ↦ M.2.2.2 l - η • mlpGradLayer dims h0 hL X y M.1 M.2.1 M.2.2.1 W_O M.2.2.2 l) := by
  rfl

/-- Discrete gradient descent trajectory for the Transformer with `L`-layer linear MLP. -/
@[expose] def gdMLPTraj {N n H D d L : ℕ} (dims : Fin (L + 1) → ℕ)
    (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (M0 : (Fin H → Matrix (Fin D) (Fin d) ℝ) × (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)) :
    ℕ → (Fin H → Matrix (Fin D) (Fin d) ℝ) × (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
  | 0 => M0
  | t + 1 => gdMLPStep dims h0 hL X y W_O η (gdMLPTraj dims h0 hL X y W_O η M0 t)

@[simp]
theorem gdMLPTraj_zero {N n H D d L : ℕ} (dims : Fin (L + 1) → ℕ)
    (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (M0 : (Fin H → Matrix (Fin D) (Fin d) ℝ) × (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)) :
    gdMLPTraj dims h0 hL X y W_O η M0 0 = M0 := by
  rfl

@[simp]
theorem gdMLPTraj_succ {N n H D d L : ℕ} (dims : Fin (L + 1) → ℕ)
    (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (M0 : (Fin H → Matrix (Fin D) (Fin d) ℝ) × (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (Fin H → Matrix (Fin D) (Fin d) ℝ) ×
      (∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)) (t : ℕ) :
    gdMLPTraj dims h0 hL X y W_O η M0 (t + 1) =
      gdMLPStep dims h0 hL X y W_O η (gdMLPTraj dims h0 hL X y W_O η M0 t) := by
  rfl

end ParametersAndTrajectories

end Papers.arxiv_2411_07538
