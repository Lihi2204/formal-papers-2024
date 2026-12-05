module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weilin Chen, Clifford Lam, "Factor Strength
   Estimation in Vector and Matrix Time Series Factor Models", arXiv:2405.07294 (v1),
   https://arxiv.org/abs/2405.07294. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07294.Perturbation

/-!
# Matrix Time Series Factor Models, Identifiability, and Projected Covariance Bounds

This module formalizes Section 3.1 (the matrix factor model
$\mathbf{X}_t = \mathbf{A}_1 \mathbf{F}_t \mathbf{A}_2^\top + \mathbf{E}_t$, mode-1 and mode-2
sample and projected covariance decompositions, transpose duality, the Identifiability Condition
(IC), trace estimators $\hat{g}_1, \hat{g}_2$, diagonal loading estimators, factor strength
estimators $\hat{\alpha}_{1,j}, \hat{\alpha}_{2,j}$, and loading matrix estimators
$\hat{\mathbf{A}}_1, \hat{\mathbf{A}}_2$) and deterministic operator-norm and sharp diagonal
bounds from Section 5 of Weilin Chen and Clifford Lam, *Factor Strength Estimation in Vector and
Matrix Time Series Factor Models* (`arXiv:2405.07294v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.07294».matrixObsAt`, `Papers.«arxiv-2405.07294».matrixSampleCov1`,
  `Papers.«arxiv-2405.07294».matrixSampleCov2`, `Papers.«arxiv-2405.07294».matrixProjectedCov1`,
  `Papers.«arxiv-2405.07294».matrixProjectedCov2`,
  `Papers.«arxiv-2405.07294».matrixObsAt_transpose`: matrix factor model observations, sample
  and projected covariances, and mode-swap transpose duality.
* `Papers.«arxiv-2405.07294».matrixProjectedCov1_eq_add`,
  `Papers.«arxiv-2405.07294».matrixS11_mode1_eq_add`,
  `Papers.«arxiv-2405.07294».trace_matrixProjectedCov1_eq`,
  `Papers.«arxiv-2405.07294».matrixProjectedCov1_diag_eq`,
  `Papers.«arxiv-2405.07294».matrixS11_1_mode1_diag`: exact 4-term and 4-subterm decompositions of
  $\hat{\mathbf{S}}_1$, trace and diagonal decompositions, and diagonal signal formula.
* `Papers.«arxiv-2405.07294».HoldsIdentifiabilityCondition`,
  `Papers.«arxiv-2405.07294».matrixTraceEst1`, `Papers.«arxiv-2405.07294».matrixTraceEst2`,
  `Papers.«arxiv-2405.07294».matrixEstDiagEntry1`,
  `Papers.«arxiv-2405.07294».matrixEstDiagEntry2`,
  `Papers.«arxiv-2405.07294».matrixEstStrength1`,
  `Papers.«arxiv-2405.07294».matrixEstStrength2`,
  `Papers.«arxiv-2405.07294».matrixEstLoading1`,
  `Papers.«arxiv-2405.07294».matrixEstLoading2`: (IC) and mode-1/mode-2 estimators.
* `Papers.«arxiv-2405.07294».matrix_cross_cov_opNorm_le`,
  `Papers.«arxiv-2405.07294».matrixS12_add_matrixS21_mode1_diag_sharp_le`,
  `Papers.«arxiv-2405.07294».trace_matrixS11_align_abs_le`: horizontal-block Cauchy--Schwarz
  cross-covariance bound, sharp diagonal cross-term bound, and quadratic trace alignment bound.

## Source correspondence

* Section 3.1 (`main.tex` lines 485--580): matrix factor model, decompositions, (IC), and
  estimators.
* Section 5 Appendix (`main.tex` lines 1215--1330): 7-subterm trace and diagonal decompositions
  and operator-norm and diagonal perturbation bounds.
-/

public section

open Filter MeasureTheory Finset Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_07294

/-! ### Section 1: Matrix Factor Model, Decompositions, Duality, (IC), and Estimators -/

/-- Observation matrix $\mathbf{X}_t = \mathbf{A}_1 \mathbf{F}_t \mathbf{A}_2^\top + \mathbf{E}_t$
at time $t$ in the matrix factor model. -/
def matrixObsAt {d1 r1 d2 r2 : ℕ}
    (A1 : Matrix (Fin d1) (Fin r1) ℝ) (A2 : Matrix (Fin d2) (Fin r2) ℝ)
    (F_t : Matrix (Fin r1) (Fin r2) ℝ) (E_t : Matrix (Fin d1) (Fin d2) ℝ) :
    Matrix (Fin d1) (Fin d2) ℝ :=
  A1 * F_t * A2ᵀ + E_t

/-- Definitional unfolding of `matrixObsAt`. -/
theorem matrixObsAt_def {d1 r1 d2 r2 : ℕ}
    (A1 : Matrix (Fin d1) (Fin r1) ℝ) (A2 : Matrix (Fin d2) (Fin r2) ℝ)
    (F_t : Matrix (Fin r1) (Fin r2) ℝ) (E_t : Matrix (Fin d1) (Fin d2) ℝ) :
    matrixObsAt A1 A2 F_t E_t = A1 * F_t * A2ᵀ + E_t := by rfl

/-- Orthogonal-diagonal reparametrization
$\mathbf{X}_t = \mathbf{Q}_1 \mathbf{D}_1^{1/2} \mathbf{F}_t \mathbf{D}_2^{1/2} \mathbf{Q}_2^\top +
\mathbf{E}_t$. -/
theorem matrixObsAt_eq_ortho_decomp {d1 r1 d2 r2 : ℕ}
    {A1 Q1 : Matrix (Fin d1) (Fin r1) ℝ} {A2 Q2 : Matrix (Fin d2) (Fin r2) ℝ}
    {d1_diag : Fin r1 → ℝ} {d2_diag : Fin r2 → ℝ}
    (F_t : Matrix (Fin r1) (Fin r2) ℝ) (E_t : Matrix (Fin d1) (Fin d2) ℝ)
    (hA1 : A1 = Q1 * diagSqrt d1_diag) (hA2 : A2 = Q2 * diagSqrt d2_diag) :
    matrixObsAt A1 A2 F_t E_t =
      Q1 * diagSqrt d1_diag * F_t * diagSqrt d2_diag * Q2ᵀ + E_t := by
  rw [matrixObsAt, hA1, hA2, Matrix.transpose_mul, diagSqrt_transpose]
  simp only [Matrix.mul_assoc]

/-- Mode-1 sample covariance matrix $\hat{\boldsymbol{\Sigma}}_{1x} =
\frac{1}{T} \sum_{t=1}^T \mathbf{X}_t \mathbf{X}_t^\top$. -/
noncomputable def matrixSampleCov1 {T d1 d2 : ℕ}
    (X : Fin T → Matrix (Fin d1) (Fin d2) ℝ) : Matrix (Fin d1) (Fin d1) ℝ :=
  (1 / (T : ℝ)) • ∑ t : Fin T, X t * (X t)ᵀ

/-- Definitional unfolding of `matrixSampleCov1`. -/
theorem matrixSampleCov1_def {T d1 d2 : ℕ} (X : Fin T → Matrix (Fin d1) (Fin d2) ℝ) :
    matrixSampleCov1 X = (1 / (T : ℝ)) • ∑ t : Fin T, X t * (X t)ᵀ := by rfl

/-- Mode-2 sample covariance matrix $\hat{\boldsymbol{\Sigma}}_{2x} =
\frac{1}{T} \sum_{t=1}^T \mathbf{X}_t^\top \mathbf{X}_t$. -/
noncomputable def matrixSampleCov2 {T d1 d2 : ℕ}
    (X : Fin T → Matrix (Fin d1) (Fin d2) ℝ) : Matrix (Fin d2) (Fin d2) ℝ :=
  (1 / (T : ℝ)) • ∑ t : Fin T, (X t)ᵀ * X t

/-- Definitional unfolding of `matrixSampleCov2`. -/
theorem matrixSampleCov2_def {T d1 d2 : ℕ} (X : Fin T → Matrix (Fin d1) (Fin d2) ℝ) :
    matrixSampleCov2 X = (1 / (T : ℝ)) • ∑ t : Fin T, (X t)ᵀ * X t := by rfl

/-- Mode-1 projected sample covariance matrix $\hat{\mathbf{S}}_1 =
\hat{\mathbf{Q}}_1^\top \hat{\boldsymbol{\Sigma}}_{1x} \hat{\mathbf{Q}}_1$. -/
noncomputable def matrixProjectedCov1 {T d1 r1 d2 : ℕ}
    (Q1_hat : Matrix (Fin d1) (Fin r1) ℝ)
    (X : Fin T → Matrix (Fin d1) (Fin d2) ℝ) : Matrix (Fin r1) (Fin r1) ℝ :=
  Q1_hatᵀ * matrixSampleCov1 X * Q1_hat

/-- Definitional unfolding of `matrixProjectedCov1`. -/
theorem matrixProjectedCov1_def {T d1 r1 d2 : ℕ}
    (Q1_hat : Matrix (Fin d1) (Fin r1) ℝ) (X : Fin T → Matrix (Fin d1) (Fin d2) ℝ) :
    matrixProjectedCov1 Q1_hat X = Q1_hatᵀ * matrixSampleCov1 X * Q1_hat := by rfl

/-- Mode-2 projected sample covariance matrix $\hat{\mathbf{S}}_2 =
\hat{\mathbf{Q}}_2^\top \hat{\boldsymbol{\Sigma}}_{2x} \hat{\mathbf{Q}}_2$. -/
noncomputable def matrixProjectedCov2 {T d1 d2 r2 : ℕ}
    (Q2_hat : Matrix (Fin d2) (Fin r2) ℝ)
    (X : Fin T → Matrix (Fin d1) (Fin d2) ℝ) : Matrix (Fin r2) (Fin r2) ℝ :=
  Q2_hatᵀ * matrixSampleCov2 X * Q2_hat

/-- Definitional unfolding of `matrixProjectedCov2`. -/
theorem matrixProjectedCov2_def {T d1 d2 r2 : ℕ}
    (Q2_hat : Matrix (Fin d2) (Fin r2) ℝ) (X : Fin T → Matrix (Fin d1) (Fin d2) ℝ) :
    matrixProjectedCov2 Q2_hat X = Q2_hatᵀ * matrixSampleCov2 X * Q2_hat := by rfl

/-- Transpose duality for matrix factor observations:
$(\mathbf{A}_1 \mathbf{F}_t \mathbf{A}_2^\top + \mathbf{E}_t)^\top =
\mathbf{A}_2 \mathbf{F}_t^\top \mathbf{A}_1^\top + \mathbf{E}_t^\top$. -/
@[simp]
theorem matrixObsAt_transpose {d1 r1 d2 r2 : ℕ}
    (A1 : Matrix (Fin d1) (Fin r1) ℝ) (A2 : Matrix (Fin d2) (Fin r2) ℝ)
    (F_t : Matrix (Fin r1) (Fin r2) ℝ) (E_t : Matrix (Fin d1) (Fin d2) ℝ) :
    (matrixObsAt A1 A2 F_t E_t)ᵀ = matrixObsAt A2 A1 (F_t)ᵀ (E_t)ᵀ := by
  simp [matrixObsAt, Matrix.mul_assoc]

/-- Mode-2 sample covariance equals mode-1 sample covariance of the transposed series. -/
@[simp]
theorem matrixSampleCov2_eq_mode1_transpose {T d1 d2 : ℕ}
    (X : Fin T → Matrix (Fin d1) (Fin d2) ℝ) :
    matrixSampleCov2 X = matrixSampleCov1 (fun t ↦ (X t)ᵀ) := by
  simp [matrixSampleCov1, matrixSampleCov2]

/-- Mode-2 projected sample covariance equals mode-1 projected sample covariance of the transposed
series. -/
@[simp]
theorem matrixProjectedCov2_eq_mode1_transpose {T d1 d2 r2 : ℕ}
    (Q2_hat : Matrix (Fin d2) (Fin r2) ℝ) (X : Fin T → Matrix (Fin d1) (Fin d2) ℝ) :
    matrixProjectedCov2 Q2_hat X = matrixProjectedCov1 Q2_hat (fun t ↦ (X t)ᵀ) := by
  simp [matrixProjectedCov1, matrixProjectedCov2]

/-- First term $\mathbf{S}_{11}^{(1)}$ in the 4-term decomposition of $\hat{\mathbf{S}}_1$. -/
noncomputable def matrixS11_mode1 {T d1 r1 r2 : ℕ}
    (Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ) (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) : Matrix (Fin r1) (Fin r1) ℝ :=
  Q1_hatᵀ * Q1 * diagSqrt d1_diag *
    ((1 / (T : ℝ)) • ∑ t : Fin T, F t * Matrix.diagonal d2_diag * (F t)ᵀ) *
    diagSqrt d1_diag * Q1ᵀ * Q1_hat

/-- Definitional unfolding of `matrixS11_mode1`. -/
theorem matrixS11_mode1_def {T d1 r1 r2 : ℕ}
    (Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ) (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) :
    matrixS11_mode1 Q1_hat Q1 d1_diag d2_diag F =
      Q1_hatᵀ * Q1 * diagSqrt d1_diag *
        ((1 / (T : ℝ)) • ∑ t : Fin T, F t * Matrix.diagonal d2_diag * (F t)ᵀ) *
        diagSqrt d1_diag * Q1ᵀ * Q1_hat := by rfl

/-- Second term $\mathbf{S}_{12}^{(1)}$ in the 4-term decomposition of $\hat{\mathbf{S}}_1$. -/
noncomputable def matrixS12_mode1 {T d1 r1 d2 r2 : ℕ}
    (Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ) (Q2 : Matrix (Fin d2) (Fin r2) ℝ)
    (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) (E : Fin T → Matrix (Fin d1) (Fin d2) ℝ) :
    Matrix (Fin r1) (Fin r1) ℝ :=
  Q1_hatᵀ * Q1 * diagSqrt d1_diag *
    ((1 / (T : ℝ)) • ∑ t : Fin T, F t * diagSqrt d2_diag * Q2ᵀ * (E t)ᵀ) * Q1_hat

/-- Definitional unfolding of `matrixS12_mode1`. -/
theorem matrixS12_mode1_def {T d1 r1 d2 r2 : ℕ}
    (Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ) (Q2 : Matrix (Fin d2) (Fin r2) ℝ)
    (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) (E : Fin T → Matrix (Fin d1) (Fin d2) ℝ) :
    matrixS12_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E =
      Q1_hatᵀ * Q1 * diagSqrt d1_diag *
        ((1 / (T : ℝ)) • ∑ t : Fin T, F t * diagSqrt d2_diag * Q2ᵀ * (E t)ᵀ) * Q1_hat := by rfl

/-- Third term $\mathbf{S}_{21}^{(1)}$ in the 4-term decomposition of $\hat{\mathbf{S}}_1$. -/
noncomputable def matrixS21_mode1 {T d1 r1 d2 r2 : ℕ}
    (Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ) (Q2 : Matrix (Fin d2) (Fin r2) ℝ)
    (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) (E : Fin T → Matrix (Fin d1) (Fin d2) ℝ) :
    Matrix (Fin r1) (Fin r1) ℝ :=
  Q1_hatᵀ * ((1 / (T : ℝ)) • ∑ t : Fin T, E t * Q2 * diagSqrt d2_diag * (F t)ᵀ) *
    diagSqrt d1_diag * Q1ᵀ * Q1_hat

/-- Definitional unfolding of `matrixS21_mode1`. -/
theorem matrixS21_mode1_def {T d1 r1 d2 r2 : ℕ}
    (Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ) (Q2 : Matrix (Fin d2) (Fin r2) ℝ)
    (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) (E : Fin T → Matrix (Fin d1) (Fin d2) ℝ) :
    matrixS21_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E =
      Q1_hatᵀ * ((1 / (T : ℝ)) • ∑ t : Fin T, E t * Q2 * diagSqrt d2_diag * (F t)ᵀ) *
        diagSqrt d1_diag * Q1ᵀ * Q1_hat := by rfl

/-- Fourth term $\mathbf{S}_{22}^{(1)}$ in the 4-term decomposition of $\hat{\mathbf{S}}_1$. -/
noncomputable def matrixS22_mode1 {T d1 r1 d2 : ℕ}
    (Q1_hat : Matrix (Fin d1) (Fin r1) ℝ) (E : Fin T → Matrix (Fin d1) (Fin d2) ℝ) :
    Matrix (Fin r1) (Fin r1) ℝ :=
  Q1_hatᵀ * ((1 / (T : ℝ)) • ∑ t : Fin T, E t * (E t)ᵀ) * Q1_hat

/-- Definitional unfolding of `matrixS22_mode1`. -/
theorem matrixS22_mode1_def {T d1 r1 d2 : ℕ}
    (Q1_hat : Matrix (Fin d1) (Fin r1) ℝ) (E : Fin T → Matrix (Fin d1) (Fin d2) ℝ) :
    matrixS22_mode1 Q1_hat E =
      Q1_hatᵀ * ((1 / (T : ℝ)) • ∑ t : Fin T, E t * (E t)ᵀ) * Q1_hat := by rfl

/-- Exact 4-term decomposition
$\hat{\mathbf{S}}_1 = \mathbf{S}_{11}^{(1)} + \mathbf{S}_{12}^{(1)} + \mathbf{S}_{21}^{(1)} +
\mathbf{S}_{22}^{(1)}$. -/
theorem matrixProjectedCov1_eq_add {T d1 r1 d2 r2 : ℕ}
    {A1 Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ} {A2 Q2 : Matrix (Fin d2) (Fin r2) ℝ}
    {d1_diag : Fin r1 → ℝ} {d2_diag : Fin r2 → ℝ}
    {F : Fin T → Matrix (Fin r1) (Fin r2) ℝ} {E X : Fin T → Matrix (Fin d1) (Fin d2) ℝ}
    (hQ2 : Q2ᵀ * Q2 = 1) (hd2 : ∀ i, 0 ≤ d2_diag i)
    (hA1 : A1 = Q1 * diagSqrt d1_diag) (hA2 : A2 = Q2 * diagSqrt d2_diag)
    (hX : ∀ t, X t = matrixObsAt A1 A2 (F t) (E t)) :
    matrixProjectedCov1 Q1_hat X =
      matrixS11_mode1 Q1_hat Q1 d1_diag d2_diag F +
      matrixS12_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E +
      matrixS21_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E +
      matrixS22_mode1 Q1_hat E := by
  have hterm : ∀ t : Fin T, X t * (X t)ᵀ =
      Q1 * diagSqrt d1_diag * (F t * Matrix.diagonal d2_diag * (F t)ᵀ) *
        diagSqrt d1_diag * Q1ᵀ +
      Q1 * diagSqrt d1_diag * (F t * diagSqrt d2_diag * Q2ᵀ * (E t)ᵀ) +
      (E t * Q2 * diagSqrt d2_diag * (F t)ᵀ) * diagSqrt d1_diag * Q1ᵀ +
      E t * (E t)ᵀ := by
    intro t
    rw [hX t, matrixObsAt_eq_ortho_decomp (F t) (E t) hA1 hA2]
    set D1s := diagSqrt d1_diag
    set D2s := diagSqrt d2_diag
    have hD2 : D2s * D2s = Matrix.diagonal d2_diag := diagSqrt_mul_self hd2
    have hS_tr : (Q1 * D1s * F t * D2s * Q2ᵀ)ᵀ = Q2 * D2s * (F t)ᵀ * D1s * Q1ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, diagSqrt_transpose, D1s, D2s,
        Matrix.mul_assoc]
    have hSS : (Q1 * D1s * F t * D2s * Q2ᵀ) * (Q2 * D2s * (F t)ᵀ * D1s * Q1ᵀ) =
        Q1 * D1s * (F t * Matrix.diagonal d2_diag * (F t)ᵀ) * D1s * Q1ᵀ := by
      have hQ_assoc : (Q1 * D1s * F t * D2s * Q2ᵀ) * (Q2 * D2s * (F t)ᵀ * D1s * Q1ᵀ) =
          Q1 * D1s * F t * D2s * (Q2ᵀ * Q2) * D2s * (F t)ᵀ * D1s * Q1ᵀ := by
        simp only [Matrix.mul_assoc]
      rw [hQ_assoc, hQ2, Matrix.mul_one]
      have hD_assoc : Q1 * D1s * F t * D2s * D2s * (F t)ᵀ * D1s * Q1ᵀ =
          Q1 * D1s * F t * (D2s * D2s) * (F t)ᵀ * D1s * Q1ᵀ := by
        simp only [Matrix.mul_assoc]
      rw [hD_assoc, hD2]; simp only [Matrix.mul_assoc]
    rw [Matrix.transpose_add, hS_tr, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hSS]
    simp only [Matrix.mul_assoc, add_assoc]
  rw [matrixProjectedCov1, matrixSampleCov1,
    matrixS11_mode1, matrixS12_mode1, matrixS21_mode1, matrixS22_mode1]
  simp_rw [hterm, Finset.sum_add_distrib, smul_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

/-- First signal subterm $\mathbf{S}_{11,1}^{(1)}$. -/
noncomputable def matrixS11_1_mode1 {T r1 r2 : ℕ}
    (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) : Matrix (Fin r1) (Fin r1) ℝ :=
  diagSqrt d1_diag *
    ((1 / (T : ℝ)) • ∑ t : Fin T, F t * Matrix.diagonal d2_diag * (F t)ᵀ) *
    diagSqrt d1_diag

/-- Definitional unfolding of `matrixS11_1_mode1`. -/
theorem matrixS11_1_mode1_def {T r1 r2 : ℕ}
    (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) :
    matrixS11_1_mode1 d1_diag d2_diag F =
      diagSqrt d1_diag *
        ((1 / (T : ℝ)) • ∑ t : Fin T, F t * Matrix.diagonal d2_diag * (F t)ᵀ) *
        diagSqrt d1_diag := by rfl

/-- Second signal subterm $\mathbf{S}_{11,2}^{(1)}$. -/
noncomputable def matrixS11_2_mode1 {T d1 r1 r2 : ℕ}
    (Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ) (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) : Matrix (Fin r1) (Fin r1) ℝ :=
  (Q1_hatᵀ * Q1) * matrixS11_1_mode1 d1_diag d2_diag F * (Q1_hatᵀ * Q1 - 1)ᵀ

/-- Definitional unfolding of `matrixS11_2_mode1`. -/
theorem matrixS11_2_mode1_def {T d1 r1 r2 : ℕ}
    (Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ) (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) :
    matrixS11_2_mode1 Q1_hat Q1 d1_diag d2_diag F =
      (Q1_hatᵀ * Q1) * matrixS11_1_mode1 d1_diag d2_diag F * (Q1_hatᵀ * Q1 - 1)ᵀ := by rfl

/-- Third signal subterm $\mathbf{S}_{11,3}^{(1)}$. -/
noncomputable def matrixS11_3_mode1 {T d1 r1 r2 : ℕ}
    (Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ) (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) : Matrix (Fin r1) (Fin r1) ℝ :=
  (Q1_hatᵀ * Q1 - 1) * matrixS11_1_mode1 d1_diag d2_diag F * (Q1_hatᵀ * Q1)ᵀ

/-- Definitional unfolding of `matrixS11_3_mode1`. -/
theorem matrixS11_3_mode1_def {T d1 r1 r2 : ℕ}
    (Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ) (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) :
    matrixS11_3_mode1 Q1_hat Q1 d1_diag d2_diag F =
      (Q1_hatᵀ * Q1 - 1) * matrixS11_1_mode1 d1_diag d2_diag F * (Q1_hatᵀ * Q1)ᵀ := by rfl

/-- Fourth signal subterm $\mathbf{S}_{11,4}^{(1)}$. -/
noncomputable def matrixS11_4_mode1 {T d1 r1 r2 : ℕ}
    (Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ) (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) : Matrix (Fin r1) (Fin r1) ℝ :=
  (Q1_hatᵀ * Q1 - 1) * matrixS11_1_mode1 d1_diag d2_diag F * (1 - Q1_hatᵀ * Q1)ᵀ

/-- Definitional unfolding of `matrixS11_4_mode1`. -/
theorem matrixS11_4_mode1_def {T d1 r1 r2 : ℕ}
    (Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ) (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) :
    matrixS11_4_mode1 Q1_hat Q1 d1_diag d2_diag F =
      (Q1_hatᵀ * Q1 - 1) * matrixS11_1_mode1 d1_diag d2_diag F * (1 - Q1_hatᵀ * Q1)ᵀ := by rfl

/-- Exact 4-subterm signal decomposition $\mathbf{S}_{11}^{(1)} =
\mathbf{S}_{11,1}^{(1)} + \mathbf{S}_{11,2}^{(1)} + \mathbf{S}_{11,3}^{(1)} +
\mathbf{S}_{11,4}^{(1)}$. -/
theorem matrixS11_mode1_eq_add {T d1 r1 r2 : ℕ}
    (Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ) (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) :
    matrixS11_mode1 Q1_hat Q1 d1_diag d2_diag F =
      matrixS11_1_mode1 d1_diag d2_diag F +
      matrixS11_2_mode1 Q1_hat Q1 d1_diag d2_diag F +
      matrixS11_3_mode1 Q1_hat Q1 d1_diag d2_diag F +
      matrixS11_4_mode1 Q1_hat Q1 d1_diag d2_diag F := by
  rw [matrixS11_mode1, matrixS11_2_mode1, matrixS11_3_mode1, matrixS11_4_mode1, matrixS11_1_mode1]
  set B := diagSqrt d1_diag *
    ((1 / (T : ℝ)) • ∑ t : Fin T, F t * Matrix.diagonal d2_diag * (F t)ᵀ) * diagSqrt d1_diag
  set M := Q1_hatᵀ * Q1
  have hLHS : Q1_hatᵀ * Q1 * diagSqrt d1_diag *
      ((1 / (T : ℝ)) • ∑ t : Fin T, F t * Matrix.diagonal d2_diag * (F t)ᵀ) *
      diagSqrt d1_diag * Q1ᵀ * Q1_hat = M * B * Mᵀ := by
    simp only [M, B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hLHS, Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_one]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel

/-- Trace decomposition of $\hat{\mathbf{S}}_1$ into 7 subterms. -/
theorem trace_matrixProjectedCov1_eq {T d1 r1 d2 r2 : ℕ}
    {A1 Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ} {A2 Q2 : Matrix (Fin d2) (Fin r2) ℝ}
    {d1_diag : Fin r1 → ℝ} {d2_diag : Fin r2 → ℝ}
    {F : Fin T → Matrix (Fin r1) (Fin r2) ℝ} {E X : Fin T → Matrix (Fin d1) (Fin d2) ℝ}
    (hQ2 : Q2ᵀ * Q2 = 1) (hd2 : ∀ i, 0 ≤ d2_diag i)
    (hA1 : A1 = Q1 * diagSqrt d1_diag) (hA2 : A2 = Q2 * diagSqrt d2_diag)
    (hX : ∀ t, X t = matrixObsAt A1 A2 (F t) (E t)) :
    (matrixProjectedCov1 Q1_hat X).trace =
      (matrixS11_1_mode1 d1_diag d2_diag F).trace +
      (matrixS11_2_mode1 Q1_hat Q1 d1_diag d2_diag F).trace +
      (matrixS11_3_mode1 Q1_hat Q1 d1_diag d2_diag F).trace +
      (matrixS11_4_mode1 Q1_hat Q1 d1_diag d2_diag F).trace +
      (matrixS12_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E).trace +
      (matrixS21_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E).trace +
      (matrixS22_mode1 Q1_hat E).trace := by
  rw [matrixProjectedCov1_eq_add hQ2 hd2 hA1 hA2 hX, matrixS11_mode1_eq_add]
  simp only [Matrix.trace_add]

/-- Diagonal decomposition of $\hat{\mathbf{S}}_1$ at entry $(j, j)$ into 5 grouped terms. -/
theorem matrixProjectedCov1_diag_eq {T d1 r1 d2 r2 : ℕ}
    {A1 Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ} {A2 Q2 : Matrix (Fin d2) (Fin r2) ℝ}
    {d1_diag : Fin r1 → ℝ} {d2_diag : Fin r2 → ℝ}
    {F : Fin T → Matrix (Fin r1) (Fin r2) ℝ} {E X : Fin T → Matrix (Fin d1) (Fin d2) ℝ}
    (hQ2 : Q2ᵀ * Q2 = 1) (hd2 : ∀ i, 0 ≤ d2_diag i)
    (hA1 : A1 = Q1 * diagSqrt d1_diag) (hA2 : A2 = Q2 * diagSqrt d2_diag)
    (hX : ∀ t, X t = matrixObsAt A1 A2 (F t) (E t)) (j : Fin r1) :
    matrixProjectedCov1 Q1_hat X j j =
      matrixS11_1_mode1 d1_diag d2_diag F j j +
      (matrixS11_2_mode1 Q1_hat Q1 d1_diag d2_diag F +
        matrixS11_3_mode1 Q1_hat Q1 d1_diag d2_diag F) j j +
      matrixS11_4_mode1 Q1_hat Q1 d1_diag d2_diag F j j +
      (matrixS12_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E +
        matrixS21_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E) j j +
      matrixS22_mode1 Q1_hat E j j := by
  rw [matrixProjectedCov1_eq_add hQ2 hd2 hA1 hA2 hX, matrixS11_mode1_eq_add]
  simp only [Matrix.add_apply]; ring

/-- Exact formula for the $j$-th diagonal entry of $\mathbf{S}_{11,1}^{(1)}$. -/
theorem matrixS11_1_mode1_diag {T r1 r2 : ℕ}
    (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) (j : Fin r1) (hd1 : 0 ≤ d1_diag j) :
    matrixS11_1_mode1 d1_diag d2_diag F j j =
      d1_diag j * ((1 / (T : ℝ)) * ∑ t : Fin T, ∑ i : Fin r2, d2_diag i * (F t j i) ^ 2) := by
  have hdiag_outer : matrixS11_1_mode1 d1_diag d2_diag F j j =
      Real.sqrt (d1_diag j) *
        (((1 / (T : ℝ)) • ∑ t : Fin T, F t * Matrix.diagonal d2_diag * (F t)ᵀ) j j) *
        Real.sqrt (d1_diag j) := by
    rw [matrixS11_1_mode1, diagSqrt_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hinner : ((1 / (T : ℝ)) • ∑ t : Fin T, F t * Matrix.diagonal d2_diag * (F t)ᵀ) j j =
      (1 / (T : ℝ)) * ∑ t : Fin T, ∑ i : Fin r2, d2_diag i * (F t j i) ^ 2 := by
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  rw [hdiag_outer, hinner, mul_right_comm, Real.mul_self_sqrt hd1]

/-- Factor strength identifiability condition (IC):
$\frac{\mathrm{tr}(\mathbf{D}_1)}{r_1 d_1} = \frac{\mathrm{tr}(\mathbf{D}_2)}{r_2 d_2}$. -/
def HoldsIdentifiabilityCondition (r1 d1 r2 d2 : ℕ)
    (D1 : Matrix (Fin r1) (Fin r1) ℝ) (D2 : Matrix (Fin r2) (Fin r2) ℝ) : Prop :=
  D1.trace / ((r1 : ℝ) * (d1 : ℝ)) = D2.trace / ((r2 : ℝ) * (d2 : ℝ))

/-- Definitional unfolding of `HoldsIdentifiabilityCondition`. -/
theorem holdsIdentifiabilityCondition_def (r1 d1 r2 d2 : ℕ)
    (D1 : Matrix (Fin r1) (Fin r1) ℝ) (D2 : Matrix (Fin r2) (Fin r2) ℝ) :
    HoldsIdentifiabilityCondition r1 d1 r2 d2 D1 D2 =
      (D1.trace / ((r1 : ℝ) * (d1 : ℝ)) = D2.trace / ((r2 : ℝ) * (d2 : ℝ))) := by rfl

@[simp, grind =]
theorem holdsIdentifiabilityCondition_iff (r1 d1 r2 d2 : ℕ)
    (D1 : Matrix (Fin r1) (Fin r1) ℝ) (D2 : Matrix (Fin r2) (Fin r2) ℝ) :
    HoldsIdentifiabilityCondition r1 d1 r2 d2 D1 D2 ↔
      D1.trace / ((r1 : ℝ) * (d1 : ℝ)) = D2.trace / ((r2 : ℝ) * (d2 : ℝ)) := by rfl

/-- Mode-swap symmetry of `HoldsIdentifiabilityCondition`. -/
theorem HoldsIdentifiabilityCondition.symm {r1 d1 r2 d2 : ℕ}
    {D1 : Matrix (Fin r1) (Fin r1) ℝ} {D2 : Matrix (Fin r2) (Fin r2) ℝ}
    (h : HoldsIdentifiabilityCondition r1 d1 r2 d2 D1 D2) :
    HoldsIdentifiabilityCondition r2 d2 r1 d1 D2 D1 :=
  Eq.symm h

/-- Mode-1 trace estimator $\hat{g}_1$. -/
noncomputable def matrixTraceEst1 (r1 d1 r2 d2 : ℕ)
    (S1_hat : Matrix (Fin r1) (Fin r1) ℝ) (S2_hat : Matrix (Fin r2) (Fin r2) ℝ) : ℝ :=
  Real.sqrt (((S1_hat.trace + S2_hat.trace) / 2) *
    (((r1 : ℝ) * (d1 : ℝ)) / ((r2 : ℝ) * (d2 : ℝ))))

/-- Definitional unfolding of `matrixTraceEst1`. -/
theorem matrixTraceEst1_def (r1 d1 r2 d2 : ℕ)
    (S1_hat : Matrix (Fin r1) (Fin r1) ℝ) (S2_hat : Matrix (Fin r2) (Fin r2) ℝ) :
    matrixTraceEst1 r1 d1 r2 d2 S1_hat S2_hat =
      Real.sqrt (((S1_hat.trace + S2_hat.trace) / 2) *
        (((r1 : ℝ) * (d1 : ℝ)) / ((r2 : ℝ) * (d2 : ℝ)))) := by rfl

/-- Mode-2 trace estimator $\hat{g}_2$. -/
noncomputable def matrixTraceEst2 (r1 d1 r2 d2 : ℕ)
    (S1_hat : Matrix (Fin r1) (Fin r1) ℝ) (S2_hat : Matrix (Fin r2) (Fin r2) ℝ) : ℝ :=
  Real.sqrt (((S1_hat.trace + S2_hat.trace) / 2) *
    (((r2 : ℝ) * (d2 : ℝ)) / ((r1 : ℝ) * (d1 : ℝ))))

/-- Definitional unfolding of `matrixTraceEst2`. -/
theorem matrixTraceEst2_def (r1 d1 r2 d2 : ℕ)
    (S1_hat : Matrix (Fin r1) (Fin r1) ℝ) (S2_hat : Matrix (Fin r2) (Fin r2) ℝ) :
    matrixTraceEst2 r1 d1 r2 d2 S1_hat S2_hat =
      Real.sqrt (((S1_hat.trace + S2_hat.trace) / 2) *
        (((r2 : ℝ) * (d2 : ℝ)) / ((r1 : ℝ) * (d1 : ℝ)))) := by rfl

/-- Mode-swap duality between `matrixTraceEst2` and `matrixTraceEst1`. -/
@[simp]
theorem matrixTraceEst2_eq_mode1_swap (r1 d1 r2 d2 : ℕ)
    (S1_hat : Matrix (Fin r1) (Fin r1) ℝ) (S2_hat : Matrix (Fin r2) (Fin r2) ℝ) :
    matrixTraceEst2 r1 d1 r2 d2 S1_hat S2_hat = matrixTraceEst1 r2 d2 r1 d1 S2_hat S1_hat := by
  simp [matrixTraceEst1, matrixTraceEst2, add_comm]

/-- Product identity
$\hat{g}_1 \hat{g}_2 = (\mathrm{tr}(\hat{\mathbf{S}}_1) + \mathrm{tr}(\hat{\mathbf{S}}_2)) / 2$. -/
theorem matrixTraceEst1_mul_matrixTraceEst2 {r1 d1 r2 d2 : ℕ}
    (hr1 : 0 < r1) (hd1 : 0 < d1) (hr2 : 0 < r2) (hd2 : 0 < d2)
    (S1_hat : Matrix (Fin r1) (Fin r1) ℝ) (S2_hat : Matrix (Fin r2) (Fin r2) ℝ)
    (htr : 0 ≤ S1_hat.trace + S2_hat.trace) :
    matrixTraceEst1 r1 d1 r2 d2 S1_hat S2_hat * matrixTraceEst2 r1 d1 r2 d2 S1_hat S2_hat =
      (S1_hat.trace + S2_hat.trace) / 2 := by
  rw [matrixTraceEst1, matrixTraceEst2]
  have ha : 0 < (r1 : ℝ) * (d1 : ℝ) := mul_pos (Nat.cast_pos.2 hr1) (Nat.cast_pos.2 hd1)
  have hb : 0 < (r2 : ℝ) * (d2 : ℝ) := mul_pos (Nat.cast_pos.2 hr2) (Nat.cast_pos.2 hd2)
  have htr2 : 0 ≤ (S1_hat.trace + S2_hat.trace) / 2 := div_nonneg htr zero_le_two
  rw [← Real.sqrt_mul (mul_nonneg htr2 (div_nonneg ha.le hb.le))]
  have hprod : (((S1_hat.trace + S2_hat.trace) / 2) *
      (((r1 : ℝ) * (d1 : ℝ)) / ((r2 : ℝ) * (d2 : ℝ)))) *
      (((S1_hat.trace + S2_hat.trace) / 2) *
      (((r2 : ℝ) * (d2 : ℝ)) / ((r1 : ℝ) * (d1 : ℝ)))) =
      ((S1_hat.trace + S2_hat.trace) / 2) ^ 2 := by field_simp [ha.ne', hb.ne']
  rw [hprod, Real.sqrt_sq htr2]

/-- Under (IC), $(\hat{g}_1 / \mathrm{tr}(\mathbf{D}_1))^2 =
(\mathrm{tr}(\hat{\mathbf{S}}_1) + \mathrm{tr}(\hat{\mathbf{S}}_2)) /
(2 \mathrm{tr}(\mathbf{D}_1) \mathrm{tr}(\mathbf{D}_2))$. -/
theorem matrixTraceEst1_div_sq_of_ic {r1 d1 r2 d2 : ℕ}
    (hr1 : 0 < r1) (hd1 : 0 < d1) (hr2 : 0 < r2) (hd2 : 0 < d2)
    {D1 S1_hat : Matrix (Fin r1) (Fin r1) ℝ} {D2 S2_hat : Matrix (Fin r2) (Fin r2) ℝ}
    (hD1 : 0 < D1.trace) (hD2 : 0 < D2.trace) (htr : 0 ≤ S1_hat.trace + S2_hat.trace)
    (hic : HoldsIdentifiabilityCondition r1 d1 r2 d2 D1 D2) :
    (matrixTraceEst1 r1 d1 r2 d2 S1_hat S2_hat / D1.trace) ^ 2 =
      (S1_hat.trace + S2_hat.trace) / (2 * D1.trace * D2.trace) := by
  rw [matrixTraceEst1, div_pow]
  have ha : 0 < (r1 : ℝ) * (d1 : ℝ) := mul_pos (Nat.cast_pos.2 hr1) (Nat.cast_pos.2 hd1)
  have hb : 0 < (r2 : ℝ) * (d2 : ℝ) := mul_pos (Nat.cast_pos.2 hr2) (Nat.cast_pos.2 hd2)
  have htr2 : 0 ≤ (S1_hat.trace + S2_hat.trace) / 2 := div_nonneg htr zero_le_two
  rw [Real.sq_sqrt (mul_nonneg htr2 (div_nonneg ha.le hb.le))]
  have hcross : D1.trace * ((r2 : ℝ) * (d2 : ℝ)) = D2.trace * ((r1 : ℝ) * (d1 : ℝ)) :=
    (div_eq_div_iff ha.ne' hb.ne').1 hic
  have hratio : ((r1 : ℝ) * (d1 : ℝ)) / ((r2 : ℝ) * (d2 : ℝ)) / D1.trace ^ 2 =
      1 / (D1.trace * D2.trace) := by
    rw [div_div, div_eq_div_iff (mul_ne_zero hb.ne' (pow_ne_zero 2 hD1.ne'))
      (mul_ne_zero hD1.ne' hD2.ne')]
    nlinarith [hcross]
  rw [mul_div_assoc (((S1_hat.trace + S2_hat.trace) / 2)), hratio]
  ring

/-- Mode-1 estimated diagonal loading entry $\hat{d}_{1,jj} = \hat{s}_{1,jj} / \hat{g}_2$. -/
noncomputable def matrixEstDiagEntry1 (r1 d1 r2 d2 : ℕ)
    (S1_hat : Matrix (Fin r1) (Fin r1) ℝ) (S2_hat : Matrix (Fin r2) (Fin r2) ℝ) (j : Fin r1) : ℝ :=
  S1_hat j j / matrixTraceEst2 r1 d1 r2 d2 S1_hat S2_hat

/-- Definitional unfolding of `matrixEstDiagEntry1`. -/
theorem matrixEstDiagEntry1_def (r1 d1 r2 d2 : ℕ)
    (S1_hat : Matrix (Fin r1) (Fin r1) ℝ) (S2_hat : Matrix (Fin r2) (Fin r2) ℝ) (j : Fin r1) :
    matrixEstDiagEntry1 r1 d1 r2 d2 S1_hat S2_hat j =
      S1_hat j j / matrixTraceEst2 r1 d1 r2 d2 S1_hat S2_hat := by rfl

/-- Mode-2 estimated diagonal loading entry $\hat{d}_{2,jj} = \hat{s}_{2,jj} / \hat{g}_1$. -/
noncomputable def matrixEstDiagEntry2 (r1 d1 r2 d2 : ℕ)
    (S1_hat : Matrix (Fin r1) (Fin r1) ℝ) (S2_hat : Matrix (Fin r2) (Fin r2) ℝ) (j : Fin r2) : ℝ :=
  S2_hat j j / matrixTraceEst1 r1 d1 r2 d2 S1_hat S2_hat

/-- Definitional unfolding of `matrixEstDiagEntry2`. -/
theorem matrixEstDiagEntry2_def (r1 d1 r2 d2 : ℕ)
    (S1_hat : Matrix (Fin r1) (Fin r1) ℝ) (S2_hat : Matrix (Fin r2) (Fin r2) ℝ) (j : Fin r2) :
    matrixEstDiagEntry2 r1 d1 r2 d2 S1_hat S2_hat j =
      S2_hat j j / matrixTraceEst1 r1 d1 r2 d2 S1_hat S2_hat := by rfl

/-- Mode-1 factor strength estimator $\hat{\alpha}_{1,j} = \log(\hat{d}_{1,jj}) / \log(d_1)$. -/
noncomputable def matrixEstStrength1 (r1 d1 r2 d2 : ℕ)
    (S1_hat : Matrix (Fin r1) (Fin r1) ℝ) (S2_hat : Matrix (Fin r2) (Fin r2) ℝ) (j : Fin r1) : ℝ :=
  Real.log (matrixEstDiagEntry1 r1 d1 r2 d2 S1_hat S2_hat j) / Real.log (d1 : ℝ)

/-- Definitional unfolding of `matrixEstStrength1`. -/
theorem matrixEstStrength1_def (r1 d1 r2 d2 : ℕ)
    (S1_hat : Matrix (Fin r1) (Fin r1) ℝ) (S2_hat : Matrix (Fin r2) (Fin r2) ℝ) (j : Fin r1) :
    matrixEstStrength1 r1 d1 r2 d2 S1_hat S2_hat j =
      Real.log (matrixEstDiagEntry1 r1 d1 r2 d2 S1_hat S2_hat j) / Real.log (d1 : ℝ) := by rfl

/-- Mode-2 factor strength estimator $\hat{\alpha}_{2,j} = \log(\hat{d}_{2,jj}) / \log(d_2)$. -/
noncomputable def matrixEstStrength2 (r1 d1 r2 d2 : ℕ)
    (S1_hat : Matrix (Fin r1) (Fin r1) ℝ) (S2_hat : Matrix (Fin r2) (Fin r2) ℝ) (j : Fin r2) : ℝ :=
  Real.log (matrixEstDiagEntry2 r1 d1 r2 d2 S1_hat S2_hat j) / Real.log (d2 : ℝ)

/-- Definitional unfolding of `matrixEstStrength2`. -/
theorem matrixEstStrength2_def (r1 d1 r2 d2 : ℕ)
    (S1_hat : Matrix (Fin r1) (Fin r1) ℝ) (S2_hat : Matrix (Fin r2) (Fin r2) ℝ) (j : Fin r2) :
    matrixEstStrength2 r1 d1 r2 d2 S1_hat S2_hat j =
      Real.log (matrixEstDiagEntry2 r1 d1 r2 d2 S1_hat S2_hat j) / Real.log (d2 : ℝ) := by rfl

/-- Mode-1 estimated loading matrix
$\hat{\mathbf{A}}_1 = \hat{\mathbf{Q}}_1 \hat{\mathbf{D}}_1^{1/2}$ (`main.tex` line 576). -/
noncomputable def matrixEstLoading1 {d1 r1 r2 : ℕ} (d2 : ℕ)
    (Q1_hat : Matrix (Fin d1) (Fin r1) ℝ)
    (S1_hat : Matrix (Fin r1) (Fin r1) ℝ) (S2_hat : Matrix (Fin r2) (Fin r2) ℝ) :
    Matrix (Fin d1) (Fin r1) ℝ :=
  Q1_hat * diagSqrt (matrixEstDiagEntry1 r1 d1 r2 d2 S1_hat S2_hat)

/-- Definitional unfolding of `matrixEstLoading1`. -/
theorem matrixEstLoading1_def {d1 r1 r2 : ℕ} (d2 : ℕ)
    (Q1_hat : Matrix (Fin d1) (Fin r1) ℝ)
    (S1_hat : Matrix (Fin r1) (Fin r1) ℝ) (S2_hat : Matrix (Fin r2) (Fin r2) ℝ) :
    matrixEstLoading1 d2 Q1_hat S1_hat S2_hat =
      Q1_hat * diagSqrt (matrixEstDiagEntry1 r1 d1 r2 d2 S1_hat S2_hat) := by rfl

/-- Mode-2 estimated loading matrix
$\hat{\mathbf{A}}_2 = \hat{\mathbf{Q}}_2 \hat{\mathbf{D}}_2^{1/2}$ (`main.tex` line 576). -/
noncomputable def matrixEstLoading2 {d2 r1 r2 : ℕ} (d1 : ℕ)
    (Q2_hat : Matrix (Fin d2) (Fin r2) ℝ)
    (S1_hat : Matrix (Fin r1) (Fin r1) ℝ) (S2_hat : Matrix (Fin r2) (Fin r2) ℝ) :
    Matrix (Fin d2) (Fin r2) ℝ :=
  Q2_hat * diagSqrt (matrixEstDiagEntry2 r1 d1 r2 d2 S1_hat S2_hat)

/-- Definitional unfolding of `matrixEstLoading2`. -/
theorem matrixEstLoading2_def {d2 r1 r2 : ℕ} (d1 : ℕ)
    (Q2_hat : Matrix (Fin d2) (Fin r2) ℝ)
    (S1_hat : Matrix (Fin r1) (Fin r1) ℝ) (S2_hat : Matrix (Fin r2) (Fin r2) ℝ) :
    matrixEstLoading2 d1 Q2_hat S1_hat S2_hat =
      Q2_hat * diagSqrt (matrixEstDiagEntry2 r1 d1 r2 d2 S1_hat S2_hat) := by rfl

/-! ### Section 2: Deterministic Operator-Norm, Cauchy--Schwarz, and Sharp Diagonal Bounds -/

private theorem l2_opNorm_mul3 {m n p q : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) (C : Matrix p q ℝ) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))

/-- Operator-norm bound for $\mathbf{S}_{11,1}^{(1)}$ when $d_{1,jj} \ge 0$. -/
theorem matrixS11_1_mode1_opNorm_le {T r1 r2 : ℕ}
    {d1_diag : Fin r1 → ℝ} (d2_diag : Fin r2 → ℝ) (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ)
    (hd1 : ∀ j, 0 ≤ d1_diag j) :
    ‖matrixS11_1_mode1 d1_diag d2_diag F‖ ≤
      ‖Matrix.diagonal d1_diag‖ *
        ‖(1 / (T : ℝ)) • ∑ t : Fin T, F t * Matrix.diagonal d2_diag * (F t)ᵀ‖ := by
  rw [matrixS11_1_mode1]
  refine (l2_opNorm_mul3 _ _ _).trans_eq ?_
  rw [mul_right_comm, l2_opNorm_diagSqrt_sq hd1]

/-- Operator-norm bound for $\mathbf{S}_{11,2}^{(1)} + \mathbf{S}_{11,3}^{(1)}$. -/
theorem matrixS11_2_add_matrixS11_3_mode1_opNorm_le {T d1 r1 r2 : ℕ}
    (Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ) (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) :
    ‖matrixS11_2_mode1 Q1_hat Q1 d1_diag d2_diag F +
      matrixS11_3_mode1 Q1_hat Q1 d1_diag d2_diag F‖ ≤
      2 * ‖Q1_hatᵀ * Q1‖ * ‖matrixS11_1_mode1 d1_diag d2_diag F‖ * ‖Q1_hatᵀ * Q1 - 1‖ := by
  rw [matrixS11_2_mode1, matrixS11_3_mode1]
  have h2 := l2_opNorm_mul3 (Q1_hatᵀ * Q1) (matrixS11_1_mode1 d1_diag d2_diag F)
    (Q1_hatᵀ * Q1 - 1)ᵀ
  have h3 := l2_opNorm_mul3 (Q1_hatᵀ * Q1 - 1) (matrixS11_1_mode1 d1_diag d2_diag F)
    (Q1_hatᵀ * Q1)ᵀ
  rw [l2_opNorm_transpose] at h2 h3
  linarith [norm_add_le ((Q1_hatᵀ * Q1) * matrixS11_1_mode1 d1_diag d2_diag F * (Q1_hatᵀ * Q1 - 1)ᵀ)
    ((Q1_hatᵀ * Q1 - 1) * matrixS11_1_mode1 d1_diag d2_diag F * (Q1_hatᵀ * Q1)ᵀ)]

/-- Operator-norm bound for $\mathbf{S}_{11,4}^{(1)}$. -/
theorem matrixS11_4_mode1_opNorm_le {T d1 r1 r2 : ℕ}
    (Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ) (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) :
    ‖matrixS11_4_mode1 Q1_hat Q1 d1_diag d2_diag F‖ ≤
      ‖matrixS11_1_mode1 d1_diag d2_diag F‖ * ‖Q1_hatᵀ * Q1 - 1‖ ^ 2 := by
  rw [matrixS11_4_mode1]
  have h4 := l2_opNorm_mul3 (Q1_hatᵀ * Q1 - 1) (matrixS11_1_mode1 d1_diag d2_diag F)
    (1 - Q1_hatᵀ * Q1)ᵀ
  rw [l2_opNorm_transpose, norm_sub_rev 1 (Q1_hatᵀ * Q1)] at h4
  linarith

/-- Operator-norm bound for $\mathbf{S}_{12}^{(1)} + \mathbf{S}_{21}^{(1)}$. -/
theorem matrixS12_add_matrixS21_mode1_opNorm_le {T d1 r1 d2 r2 : ℕ}
    (Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ) (Q2 : Matrix (Fin d2) (Fin r2) ℝ)
    (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) (E : Fin T → Matrix (Fin d1) (Fin d2) ℝ) :
    ‖matrixS12_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E +
      matrixS21_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E‖ ≤
      2 * ‖Q1_hatᵀ * Q1‖ * ‖diagSqrt d1_diag‖ *
        ‖(1 / (T : ℝ)) • ∑ t : Fin T, F t * diagSqrt d2_diag * Q2ᵀ * (E t)ᵀ‖ *
        ‖Q1_hat‖ := by
  have htr : matrixS21_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E =
      (matrixS12_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E)ᵀ := by
    rw [matrixS12_mode1, matrixS21_mode1]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
      Matrix.transpose_sum, diagSqrt_transpose, Matrix.mul_assoc]
  have h12 : ‖matrixS12_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E‖ ≤
      ‖Q1_hatᵀ * Q1‖ * ‖diagSqrt d1_diag‖ *
        ‖(1 / (T : ℝ)) • ∑ t : Fin T, F t * diagSqrt d2_diag * Q2ᵀ * (E t)ᵀ‖ *
        ‖Q1_hat‖ := by
    rw [matrixS12_mode1]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_mul3 _ _ _) (norm_nonneg _))
  have h21 : ‖matrixS21_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E‖ =
      ‖matrixS12_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E‖ := by
    rw [htr, l2_opNorm_transpose]
  linarith [norm_add_le (matrixS12_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E)
    (matrixS21_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E)]

/-- Operator-norm bound for $\mathbf{S}_{22}^{(1)}$. -/
theorem matrixS22_mode1_opNorm_le {T d1 r1 d2 : ℕ}
    (Q1_hat : Matrix (Fin d1) (Fin r1) ℝ) (E : Fin T → Matrix (Fin d1) (Fin d2) ℝ) :
    ‖matrixS22_mode1 Q1_hat E‖ ≤
      ‖Q1_hat‖ ^ 2 * ‖(1 / (T : ℝ)) • ∑ t : Fin T, E t * (E t)ᵀ‖ := by
  rw [matrixS22_mode1]
  have h := l2_opNorm_mul3 Q1_hatᵀ ((1 / (T : ℝ)) • ∑ t : Fin T, E t * (E t)ᵀ) Q1_hat
  rw [l2_opNorm_transpose] at h
  linarith

/-- Trace and diagonal entry bounds from the Euclidean operator norm on $r \times r$ matrices. -/
theorem matrixEntry_and_trace_le_opNorm {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (j : Fin r) :
    |M j j| ≤ ‖M‖ ∧ |M.trace| ≤ (r : ℝ) * ‖M‖ :=
  ⟨by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm M j j,
   by simpa [Real.norm_eq_abs, Fintype.card_fin] using Matrix.norm_trace_le_card_mul_l2_opNorm M⟩

/-- Sum-of-products horizontal-block Cauchy--Schwarz inequality in the Euclidean operator norm:
$\left\|\frac{1}{T} \sum_{t=1}^T \mathbf{F}_t \mathbf{D}_2^{1/2} \mathbf{Q}_2^\top
\mathbf{E}_t^\top\right\| \le
\left\|\frac{1}{T} \sum_{t=1}^T \mathbf{F}_t \mathbf{D}_2 \mathbf{F}_t^\top\right\|^{1/2}
\left\|\frac{1}{T} \sum_{t=1}^T \mathbf{E}_t \mathbf{E}_t^\top\right\|^{1/2}$. -/
theorem matrix_cross_cov_opNorm_le {T d1 r1 d2 r2 : ℕ}
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ)
    {Q2 : Matrix (Fin d2) (Fin r2) ℝ} {d2_diag : Fin r2 → ℝ}
    (E : Fin T → Matrix (Fin d1) (Fin d2) ℝ)
    (hT : 0 < T) (hQ2 : Q2ᵀ * Q2 = 1) (hd2 : ∀ i, 0 ≤ d2_diag i) :
    ‖(1 / (T : ℝ)) • ∑ t : Fin T, F t * diagSqrt d2_diag * Q2ᵀ * (E t)ᵀ‖ ≤
      Real.sqrt ‖(1 / (T : ℝ)) • ∑ t : Fin T, F t * Matrix.diagonal d2_diag * (F t)ᵀ‖ *
      Real.sqrt ‖(1 / (T : ℝ)) • ∑ t : Fin T, E t * (E t)ᵀ‖ := by
  let A : Matrix (Fin r1) (Fin T × Fin d2) ℝ :=
    Matrix.of fun j tk ↦ (F tk.1 * diagSqrt d2_diag * Q2ᵀ) j tk.2
  let B : Matrix (Fin d1) (Fin T × Fin d2) ℝ := Matrix.of fun i tk ↦ E tk.1 i tk.2
  have hAB : A * Bᵀ = ∑ t : Fin T, F t * diagSqrt d2_diag * Q2ᵀ * (E t)ᵀ := by
    ext j i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, A, B, Matrix.of_apply]
    exact Fintype.sum_prod_type _
  have hAA : A * Aᵀ = ∑ t : Fin T, F t * Matrix.diagonal d2_diag * (F t)ᵀ := by
    have hstep (t : Fin T) :
        (F t * diagSqrt d2_diag * Q2ᵀ) * (F t * diagSqrt d2_diag * Q2ᵀ)ᵀ =
          F t * Matrix.diagonal d2_diag * (F t)ᵀ := by
      have hQ_assoc : (F t * diagSqrt d2_diag * Q2ᵀ) * (F t * diagSqrt d2_diag * Q2ᵀ)ᵀ =
          F t * diagSqrt d2_diag * (Q2ᵀ * Q2) * diagSqrt d2_diag * (F t)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, diagSqrt_transpose,
          Matrix.mul_assoc]
      rw [hQ_assoc, hQ2, Matrix.mul_one]
      have hD_assoc : F t * diagSqrt d2_diag * diagSqrt d2_diag * (F t)ᵀ =
          F t * (diagSqrt d2_diag * diagSqrt d2_diag) * (F t)ᵀ := by
        simp only [Matrix.mul_assoc]
      rw [hD_assoc, diagSqrt_mul_self hd2]
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, A, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
      congr_fun (congr_fun (hstep t) j₁) j₂
  have hBB : B * Bᵀ = ∑ t : Fin T, E t * (E t)ᵀ := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, B, Matrix.of_apply]
    exact Fintype.sum_prod_type _
  have hAA_norm : ‖A * Aᵀ‖ = ‖A‖ ^ 2 := by
    rw [show A * Aᵀ = (Aᵀ)ᴴ * Aᵀ by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]]
    rw [Matrix.l2_opNorm_conjTranspose_mul_self, l2_opNorm_transpose, sq]
  have hBB_norm : ‖B * Bᵀ‖ = ‖B‖ ^ 2 := by
    rw [show B * Bᵀ = (Bᵀ)ᴴ * Bᵀ by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]]
    rw [Matrix.l2_opNorm_conjTranspose_mul_self, l2_opNorm_transpose, sq]
  let c : ℝ := 1 / (T : ℝ)
  have hc : 0 ≤ c := by positivity
  rw [← hAB, ← hAA, ← hBB]
  have hsqrtA : Real.sqrt ‖c • (A * Aᵀ)‖ = Real.sqrt c * ‖A‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, hAA_norm, Real.sqrt_mul hc,
      Real.sqrt_sq (norm_nonneg A)]
  have hsqrtB : Real.sqrt ‖c • (B * Bᵀ)‖ = Real.sqrt c * ‖B‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, hBB_norm, Real.sqrt_mul hc,
      Real.sqrt_sq (norm_nonneg B)]
  change ‖c • (A * Bᵀ)‖ ≤ Real.sqrt ‖c • (A * Aᵀ)‖ * Real.sqrt ‖c • (B * Bᵀ)‖
  rw [hsqrtA, hsqrtB, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul A Bᵀ) hc).trans_eq ?_
  rw [l2_opNorm_transpose]; conv_lhs => rw [← Real.mul_self_sqrt hc]
  ring

/-- Sharp $j$-th diagonal entry bound for $\mathbf{S}_{12}^{(1)} + \mathbf{S}_{21}^{(1)}$ obtained
by splitting $\hat{\mathbf{Q}}_1^\top \mathbf{Q}_1 = \mathbf{I}_{r_1} +
(\hat{\mathbf{Q}}_1^\top \mathbf{Q}_1 - \mathbf{I}_{r_1})$ so row $j$ carries factor
$\sqrt{d_{1,jj}}$ rather than $\|\mathbf{D}_1^{1/2}\|$. -/
theorem matrixS12_add_matrixS21_mode1_diag_sharp_le {T d1 r1 d2 r2 : ℕ}
    {Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ} (Q2 : Matrix (Fin d2) (Fin r2) ℝ)
    (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) (E : Fin T → Matrix (Fin d1) (Fin d2) ℝ)
    (hQ1_hat : Q1_hatᵀ * Q1_hat = 1) (j : Fin r1) :
    |(matrixS12_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E +
      matrixS21_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E) j j| ≤
      2 * (Real.sqrt (d1_diag j) + ‖Q1_hatᵀ * Q1 - 1‖ * ‖diagSqrt d1_diag‖) *
        ‖(1 / (T : ℝ)) • ∑ t : Fin T, F t * diagSqrt d2_diag * Q2ᵀ * (E t)ᵀ‖ := by
  let C : Matrix (Fin r1) (Fin d1) ℝ :=
    (1 / (T : ℝ)) • ∑ t : Fin T, F t * diagSqrt d2_diag * Q2ᵀ * (E t)ᵀ
  let M1 : Matrix (Fin r1) (Fin r1) ℝ := Q1_hatᵀ * Q1 - 1
  have htr : matrixS21_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E =
      (matrixS12_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E)ᵀ := by
    rw [matrixS12_mode1, matrixS21_mode1]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
      Matrix.transpose_sum, diagSqrt_transpose, Matrix.mul_assoc]
  have hdiag_eq : (matrixS12_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E +
      matrixS21_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E) j j =
      2 * matrixS12_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E j j := by
    rw [htr, Matrix.add_apply, Matrix.transpose_apply]; ring
  have hsplit : matrixS12_mode1 Q1_hat Q1 Q2 d1_diag d2_diag F E =
      diagSqrt d1_diag * (C * Q1_hat) + M1 * diagSqrt d1_diag * (C * Q1_hat) := by
    rw [matrixS12_mode1]
    change Q1_hatᵀ * Q1 * diagSqrt d1_diag * C * Q1_hat = _
    have hM : Q1_hatᵀ * Q1 = 1 + M1 := by dsimp [M1]; abel
    conv_lhs => rw [hM]
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hCQ : ‖C * Q1_hat‖ ≤ ‖C‖ := by
    have := mul_le_mul_of_nonneg_left (l2_opNorm_of_orthonormalCols hQ1_hat).1 (norm_nonneg C)
    exact (Matrix.l2_opNorm_mul C Q1_hat).trans (by simpa using this)
  have hterm1 : |(diagSqrt d1_diag * (C * Q1_hat)) j j| ≤ Real.sqrt (d1_diag j) * ‖C‖ := by
    rw [diagSqrt_def, Matrix.diagonal_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      ((matrixEntry_and_trace_le_opNorm (C * Q1_hat) j).1.trans hCQ) (Real.sqrt_nonneg _)
  have hterm2 : |(M1 * diagSqrt d1_diag * (C * Q1_hat)) j j| ≤ ‖M1‖ * ‖diagSqrt d1_diag‖ * ‖C‖ :=
    (matrixEntry_and_trace_le_opNorm _ j).1.trans ((l2_opNorm_mul3 _ _ _).trans
      (mul_le_mul_of_nonneg_left hCQ (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
  rw [hdiag_eq, hsplit, Matrix.add_apply, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum := (abs_add_le ((diagSqrt d1_diag * (C * Q1_hat)) j j)
    ((M1 * diagSqrt d1_diag * (C * Q1_hat)) j j)).trans (add_le_add hterm1 hterm2)
  dsimp [C, M1] at hsum; linarith

/-- Exact algebraic trace identity for the subspace alignment sum
$\mathbf{S}_{11,2}^{(1)} + \mathbf{S}_{11,3}^{(1)} + \mathbf{S}_{11,4}^{(1)}$:
$\mathrm{tr}(\mathbf{S}_{11,2}^{(1)} + \mathbf{S}_{11,3}^{(1)} + \mathbf{S}_{11,4}^{(1)}) =
\mathrm{tr}((\mathbf{M}^\top \mathbf{M} - \mathbf{I}_{r_1}) \mathbf{S}_{11,1}^{(1)})$
where $\mathbf{M} = \hat{\mathbf{Q}}_1^\top \mathbf{Q}_1$. -/
theorem trace_matrixS11_align_eq {T d1 r1 r2 : ℕ}
    (Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ) (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ) :
    (matrixS11_2_mode1 Q1_hat Q1 d1_diag d2_diag F +
      matrixS11_3_mode1 Q1_hat Q1 d1_diag d2_diag F +
      matrixS11_4_mode1 Q1_hat Q1 d1_diag d2_diag F).trace =
      (((Q1_hatᵀ * Q1)ᵀ * (Q1_hatᵀ * Q1) - 1) *
        matrixS11_1_mode1 d1_diag d2_diag F).trace := by
  let M : Matrix (Fin r1) (Fin r1) ℝ := Q1_hatᵀ * Q1
  let K : Matrix (Fin r1) (Fin r1) ℝ := matrixS11_1_mode1 d1_diag d2_diag F
  have h2 : (matrixS11_2_mode1 Q1_hat Q1 d1_diag d2_diag F).trace =
      (((M - 1)ᵀ * M) * K).trace := by
    rw [matrixS11_2_mode1, Matrix.trace_mul_comm]
    simp only [M, K, Matrix.mul_assoc]
  have h3 : (matrixS11_3_mode1 Q1_hat Q1 d1_diag d2_diag F).trace =
      ((Mᵀ * (M - 1)) * K).trace := by
    rw [matrixS11_3_mode1, Matrix.trace_mul_comm]
    simp only [M, K, Matrix.mul_assoc]
  have h4 : (matrixS11_4_mode1 Q1_hat Q1 d1_diag d2_diag F).trace =
      (((1 - M)ᵀ * (M - 1)) * K).trace := by
    rw [matrixS11_4_mode1, Matrix.trace_mul_comm]
    simp only [M, K, Matrix.mul_assoc]
  have hM : (M - 1)ᵀ * M + Mᵀ * (M - 1) + (1 - M)ᵀ * (M - 1) = Mᵀ * M - 1 := by
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one]
    abel
  rw [Matrix.trace_add, Matrix.trace_add, h2, h3, h4, ← Matrix.trace_add, ← Matrix.add_mul,
    ← Matrix.trace_add, ← Matrix.add_mul, hM]

/-- Quadratic orthonormal-frame identity for $\mathbf{I}_{r_1} - \mathbf{M}^\top \mathbf{M}$
when $\hat{\mathbf{Q}}_1^\top \hat{\mathbf{Q}}_1 = \mathbf{I}_{r_1}$ and
$\mathbf{Q}_1^\top \mathbf{Q}_1 = \mathbf{I}_{r_1}$:
$\mathbf{I}_{r_1} - (\hat{\mathbf{Q}}_1^\top \mathbf{Q}_1)^\top
(\hat{\mathbf{Q}}_1^\top \mathbf{Q}_1) = (\mathbf{Q}_1 - \hat{\mathbf{Q}}_1)^\top
(\mathbf{I}_{d_1} - \hat{\mathbf{Q}}_1 \hat{\mathbf{Q}}_1^\top)
(\mathbf{Q}_1 - \hat{\mathbf{Q}}_1)$. -/
theorem one_sub_transpose_mul_self_eq {d1 r1 : ℕ}
    {Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ}
    (hQ1_hat : Q1_hatᵀ * Q1_hat = 1) (hQ1 : Q1ᵀ * Q1 = 1) :
    (1 : Matrix (Fin r1) (Fin r1) ℝ) - (Q1_hatᵀ * Q1)ᵀ * (Q1_hatᵀ * Q1) =
      (Q1 - Q1_hat)ᵀ * (1 - Q1_hat * Q1_hatᵀ) * (Q1 - Q1_hat) := by
  let M : Matrix (Fin r1) (Fin r1) ℝ := Q1_hatᵀ * Q1
  have h_right : (1 - Q1_hat * Q1_hatᵀ) * (Q1 - Q1_hat) = Q1 - Q1_hat * M := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
    have ha : Q1_hat * Q1_hatᵀ * Q1 = Q1_hat * M := by simp only [M, Matrix.mul_assoc]
    have hb : Q1_hat * Q1_hatᵀ * Q1_hat = Q1_hat := by
      rw [Matrix.mul_assoc, hQ1_hat, Matrix.mul_one]
    rw [ha, hb]; abel
  have hMtr : Q1ᵀ * Q1_hat = Mᵀ := by
    simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine Eq.symm ?_
  calc (Q1 - Q1_hat)ᵀ * (1 - Q1_hat * Q1_hatᵀ) * (Q1 - Q1_hat)
      = (Q1 - Q1_hat)ᵀ * ((1 - Q1_hat * Q1_hatᵀ) * (Q1 - Q1_hat)) := by
          simp only [Matrix.mul_assoc]
    _ = (Q1ᵀ - Q1_hatᵀ) * (Q1 - Q1_hat * M) := by rw [Matrix.transpose_sub, h_right]
    _ = Q1ᵀ * Q1 - Q1ᵀ * Q1_hat * M - Q1_hatᵀ * Q1 + Q1_hatᵀ * Q1_hat * M := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    _ = 1 - Mᵀ * M - M + 1 * M := by rw [hQ1, hQ1_hat, hMtr]
    _ = 1 - Mᵀ * M := by rw [Matrix.one_mul]; abel

/-- Quadratic trace alignment bound: when $\hat{\mathbf{Q}}_1$ and $\mathbf{Q}_1$ have
orthonormal columns,
$|\mathrm{tr}(\mathbf{S}_{11,2}^{(1)} + \mathbf{S}_{11,3}^{(1)} + \mathbf{S}_{11,4}^{(1)})| \le
2 r_1 \|\mathbf{S}_{11,1}^{(1)}\| \, \|\hat{\mathbf{Q}}_1 - \mathbf{Q}_1\|^2$. -/
theorem trace_matrixS11_align_abs_le {T d1 r1 r2 : ℕ}
    {Q1_hat Q1 : Matrix (Fin d1) (Fin r1) ℝ} (d1_diag : Fin r1 → ℝ) (d2_diag : Fin r2 → ℝ)
    (F : Fin T → Matrix (Fin r1) (Fin r2) ℝ)
    (hQ1_hat : Q1_hatᵀ * Q1_hat = 1) (hQ1 : Q1ᵀ * Q1 = 1) :
    |(matrixS11_2_mode1 Q1_hat Q1 d1_diag d2_diag F +
        matrixS11_3_mode1 Q1_hat Q1 d1_diag d2_diag F +
        matrixS11_4_mode1 Q1_hat Q1 d1_diag d2_diag F).trace| ≤
      2 * (r1 : ℝ) * ‖matrixS11_1_mode1 d1_diag d2_diag F‖ * ‖Q1_hat - Q1‖ ^ 2 := by
  rw [trace_matrixS11_align_eq]
  let M : Matrix (Fin r1) (Fin r1) ℝ := Q1_hatᵀ * Q1
  let K : Matrix (Fin r1) (Fin r1) ℝ := matrixS11_1_mode1 d1_diag d2_diag F
  have htr : |((Mᵀ * M - 1) * K).trace| ≤ (r1 : ℝ) * ‖(Mᵀ * M - 1) * K‖ := by
    have h := Matrix.norm_trace_le_card_mul_l2_opNorm ((Mᵀ * M - 1) * K)
    rwa [Real.norm_eq_abs, Fintype.card_fin] at h
  have hmul : ‖(Mᵀ * M - 1) * K‖ ≤ ‖1 - Mᵀ * M‖ * ‖K‖ :=
    (Matrix.l2_opNorm_mul (Mᵀ * M - 1) K).trans_eq (by rw [norm_sub_rev (Mᵀ * M) 1])
  have hproj : ‖(1 : Matrix (Fin d1) (Fin d1) ℝ) - Q1_hat * Q1_hatᵀ‖ ≤ 2 := by
    have ⟨hQh1, hQh2⟩ := l2_opNorm_of_orthonormalCols hQ1_hat
    have hQQ : ‖Q1_hat * Q1_hatᵀ‖ ≤ 1 :=
      (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hQh1 hQh2 (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1))
    exact (norm_sub_le _ _).trans ((add_le_add Matrix.l2_opNorm_one_le hQQ).trans_eq (by norm_num))
  have hquad : ‖1 - Mᵀ * M‖ ≤ 2 * ‖Q1_hat - Q1‖ ^ 2 := by
    change ‖1 - (Q1_hatᵀ * Q1)ᵀ * (Q1_hatᵀ * Q1)‖ ≤ _
    rw [one_sub_transpose_mul_self_eq hQ1_hat hQ1]
    calc ‖(Q1 - Q1_hat)ᵀ * (1 - Q1_hat * Q1_hatᵀ) * (Q1 - Q1_hat)‖
        ≤ ‖(Q1 - Q1_hat)ᵀ‖ * ‖1 - Q1_hat * Q1_hatᵀ‖ * ‖Q1 - Q1_hat‖ := l2_opNorm_mul3 _ _ _
      _ ≤ ‖Q1 - Q1_hat‖ * 2 * ‖Q1 - Q1_hat‖ := by rw [l2_opNorm_transpose]; gcongr
      _ = 2 * ‖Q1_hat - Q1‖ ^ 2 := by rw [norm_sub_rev]; ring
  calc |((Mᵀ * M - 1) * K).trace|
      ≤ (r1 : ℝ) * ‖(Mᵀ * M - 1) * K‖ := htr
    _ ≤ (r1 : ℝ) * (‖1 - Mᵀ * M‖ * ‖K‖) := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
    _ ≤ (r1 : ℝ) * ((2 * ‖Q1_hat - Q1‖ ^ 2) * ‖K‖) := by gcongr
    _ = 2 * (r1 : ℝ) * ‖K‖ * ‖Q1_hat - Q1‖ ^ 2 := by ring

end Papers.arxiv_2405_07294

end
