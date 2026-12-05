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

public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import Papers.arxiv_2405_07294.Perturbation

/-!
# Vector Factor Model, Covariance Decompositions, Operator-Norm Bounds, and Assumptions

This module formalizes the vector time series factor model, the sample covariance bridge to
`Matrix.sampleCovariance`, the two-factor QR loading reparametrization, the projected covariance
decompositions, the deterministic Euclidean operator-norm and diagonal bounds, the rate sequence
$c_j(n)$, and assumptions `(V1)`, `(V3)`, `(V4)`, `(V5)`, `(V4')`, and `(V5')` from Weilin Chen
and Clifford Lam, *Factor Strength Estimation in Vector and Matrix Time Series Factor Models*
(`arXiv:2405.07294v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.07294».vectorObsMatrix`, `Papers.«arxiv-2405.07294».vectorSampleCov`,
  `Papers.«arxiv-2405.07294».vectorSampleCov_eq_sampleCovariance`,
  `Papers.«arxiv-2405.07294».vectorProjectedCov_eq_add`,
  `Papers.«arxiv-2405.07294».vectorS11_eq_add`, `Papers.«arxiv-2405.07294».vectorEstStrength`:
  vector model, `Matrix.sampleCovariance` bridge, decompositions, and strength estimator.
* `Papers.«arxiv-2405.07294».vector_l2_opNorm_vectorS11_2_add_vectorS11_3_le`,
  `Papers.«arxiv-2405.07294».vector_l2_opNorm_vectorS11_4_le`,
  `Papers.«arxiv-2405.07294».vector_l2_opNorm_vectorS12_add_vectorS21_le`,
  `Papers.«arxiv-2405.07294».vector_l2_opNorm_vectorS22_le`:
  deterministic Euclidean operator-norm and diagonal bounds for $\hat{\mathbf{S}}$.
* `Papers.«arxiv-2405.07294».vectorRateC`, `Papers.«arxiv-2405.07294».VectorAssumptionV1`,
  `Papers.«arxiv-2405.07294».VectorAssumptionV3`, `Papers.«arxiv-2405.07294».VectorAssumptionV4`,
  `Papers.«arxiv-2405.07294».VectorAssumptionV5`,
  `Papers.«arxiv-2405.07294».VectorAssumptionV4Prime`,
  `Papers.«arxiv-2405.07294».VectorAssumptionV5Prime`:
  auxiliary rate $c_j(n)$ and model assumptions `(V1)`, `(V3)`, `(V4)`, `(V5)`, `(V4')`, `(V5')`.

## Source correspondence

* Section 2 (`main.tex` lines 304--468): `vectorObsMatrix`, `vectorObsAt`, `qrLoading2`,
  `qrFactor2`, `vectorSampleCov`, `vectorSampleCov_eq_sampleCovariance`, `vectorProjectedCov`,
  `vectorProjectedCov_eq_add`, `vectorEstDiag`, `vectorEstStrength`, `vectorEstLoading`,
  `vectorRateC`, `VectorAssumptionV1`, `VectorAssumptionV3`, `VectorAssumptionV4`,
  `VectorAssumptionV5`, `VectorAssumptionV4Prime`, `VectorAssumptionV5Prime`.
* Section 5 Appendix (`main.tex` lines 1054--1125): `vectorS11_eq_add`, `vectorS11_1_diag_apply`,
  `vector_l2_opNorm_vectorS11_1_le`, `vector_l2_opNorm_vectorS11_2_add_vectorS11_3_le`,
  `vector_l2_opNorm_vectorS11_4_le`, `vector_l2_opNorm_cross_cov_le`,
  `vector_l2_opNorm_vectorS12_add_vectorS21_le`, `vector_l2_opNorm_vectorS22_le`,
  `vectorEstStrength_sub_eq`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Finset Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology ENNReal

namespace Papers.arxiv_2405_07294

/-! ### Section 1: Vector Factor Model, Sample Covariance Bridge, and QR Reparametrization -/

/-- Stacked observation matrix $\mathbf{X} = \mathbf{F} \mathbf{A}^\top + \mathbf{E}$. -/
def vectorObsMatrix {T d r : ℕ} (F : Matrix (Fin T) (Fin r) ℝ)
    (A : Matrix (Fin d) (Fin r) ℝ) (E : Matrix (Fin T) (Fin d) ℝ) : Matrix (Fin T) (Fin d) ℝ :=
  F * Aᵀ + E

theorem vectorObsMatrix_def {T d r : ℕ} (F : Matrix (Fin T) (Fin r) ℝ)
    (A : Matrix (Fin d) (Fin r) ℝ) (E : Matrix (Fin T) (Fin d) ℝ) :
    vectorObsMatrix F A E = F * Aᵀ + E := by rfl

/-- Observation vector $\mathbf{x}_t = \mathbf{A} \mathbf{f}_t + \boldsymbol{\epsilon}_t$. -/
def vectorObsAt {T d r : ℕ} (A : Matrix (Fin d) (Fin r) ℝ)
    (f : Fin T → Fin r → ℝ) (ε : Fin T → Fin d → ℝ) (t : Fin T) : Fin d → ℝ :=
  A *ᵥ f t + ε t

theorem vectorObsAt_def {T d r : ℕ} (A : Matrix (Fin d) (Fin r) ℝ)
    (f : Fin T → Fin r → ℝ) (ε : Fin T → Fin d → ℝ) (t : Fin T) :
    vectorObsAt A f ε t = A *ᵥ f t + ε t := by rfl

@[simp, grind =]
theorem vectorObsMatrix_apply {T d r : ℕ} (F : Matrix (Fin T) (Fin r) ℝ)
    (A : Matrix (Fin d) (Fin r) ℝ) (E : Matrix (Fin T) (Fin d) ℝ) (t : Fin T) :
    vectorObsMatrix F A E t = vectorObsAt A F E t := by
  ext i; simp only [vectorObsMatrix, vectorObsAt, Matrix.add_apply, Pi.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Loading Gram identity $(\mathbf{Q} \mathbf{D}^{1/2})^\top (\mathbf{Q} \mathbf{D}^{1/2}) =
\mathbf{D}$ under orthonormal columns. -/
theorem vectorLoading_transpose_mul_self {d r : ℕ} (Q : Matrix (Fin d) (Fin r) ℝ)
    (d_diag : Fin r → ℝ) (hQ : Qᵀ * Q = 1) (hd : ∀ j, 0 ≤ d_diag j) :
    (Q * diagSqrt d_diag)ᵀ * (Q * diagSqrt d_diag) = Matrix.diagonal d_diag := by
  rw [Matrix.transpose_mul, diagSqrt_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ,
    Matrix.one_mul, diagSqrt_mul_self hd]

/-- Upper-triangular matrix $\mathbf{R}$ in the $d \times 2$ QR reparametrization. -/
noncomputable def vectorQrUpperR (a1_norm a2_norm θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i.val, j.val with
    | 0, 0 => a1_norm | 0, 1 => a2_norm * Real.cos θ | 1, 1 => a2_norm | _, _ => 0

/-- Normalized upper-triangular matrix $\tilde{\mathbf{R}}$ in the $d \times 2$ QR example. -/
noncomputable def vectorQrTildeR (a1_norm a2_norm θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => a2_norm * Real.cos θ / a1_norm | 1, 1 => 1 | _, _ => 0

/-- Diagonal squared-norm matrix $\mathbf{D} = \mathrm{diag}(\|\mathbf{a}_1\|^2,
\|\mathbf{a}_2\|^2)$. -/
def vectorQrDiagD (a1_norm a2_norm : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![a1_norm ^ 2, a2_norm ^ 2]

/-- Reparametrized loading matrix $\tilde{\mathbf{A}} = \mathbf{Q} \mathbf{D}^{1/2}$. -/
noncomputable def qrLoading2 {d : ℕ} (Q : Matrix (Fin d) (Fin 2) ℝ) (a1_norm a2_norm : ℝ) :
    Matrix (Fin d) (Fin 2) ℝ := Q * diagSqrt ![a1_norm ^ 2, a2_norm ^ 2]

/-- Reparametrized $2$-vector factor $\tilde{\mathbf{f}}_t = \tilde{\mathbf{R}} \mathbf{f}_t$. -/
noncomputable def qrFactor2 (a1_norm a2_norm θ : ℝ) (f : Fin 2 → ℝ) : Fin 2 → ℝ :=
  vectorQrTildeR a1_norm a2_norm θ *ᵥ f

/-- Factorization $\mathbf{R} = \mathbf{D}^{1/2} \tilde{\mathbf{R}}$ in the QR example. -/
theorem vectorQrUpperR_eq_diagSqrt_mul {a1_norm a2_norm : ℝ} (θ : ℝ)
    (ha1 : 0 < a1_norm) (ha2 : 0 ≤ a2_norm) :
    vectorQrUpperR a1_norm a2_norm θ =
      diagSqrt ![a1_norm ^ 2, a2_norm ^ 2] * vectorQrTildeR a1_norm a2_norm θ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [vectorQrUpperR, vectorQrTildeR, Matrix.mul_apply, Real.sqrt_sq ha1.le,
      Real.sqrt_sq ha2, mul_div_cancel₀ _ ha1.ne']

/-- Identity $\mathbf{A} \mathbf{f}_t = \tilde{\mathbf{A}} \tilde{\mathbf{f}}_t$. -/
theorem qrLoading2_mulVec_qrFactor2 {d : ℕ} (Q : Matrix (Fin d) (Fin 2) ℝ)
    {a1_norm a2_norm : ℝ} (θ : ℝ) (f : Fin 2 → ℝ) (ha1 : 0 < a1_norm) (ha2 : 0 ≤ a2_norm) :
    (Q * vectorQrUpperR a1_norm a2_norm θ) *ᵥ f =
      qrLoading2 Q a1_norm a2_norm *ᵥ qrFactor2 a1_norm a2_norm θ f := by
  dsimp [qrLoading2, qrFactor2]
  rw [vectorQrUpperR_eq_diagSqrt_mul θ ha1 ha2, ← Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- Orthogonal-column identity $\tilde{\mathbf{A}}^\top \tilde{\mathbf{A}} = \mathbf{D}$. -/
theorem qrLoading2_transpose_mul_self {d : ℕ} (Q : Matrix (Fin d) (Fin 2) ℝ)
    (a1_norm a2_norm : ℝ) (hQ : Qᵀ * Q = 1) :
    (qrLoading2 Q a1_norm a2_norm)ᵀ * qrLoading2 Q a1_norm a2_norm =
      vectorQrDiagD a1_norm a2_norm := by
  refine vectorLoading_transpose_mul_self Q ![a1_norm ^ 2, a2_norm ^ 2] hQ fun j ↦ ?_
  fin_cases j <;> exact sq_nonneg _

/-- Off-diagonal bound $|\tilde{\mathbf{R}}_{12}| \le \|\mathbf{a}_2\| / \|\mathbf{a}_1\|$. -/
theorem vectorQrTildeR_offDiag_abs_le {a1_norm a2_norm : ℝ} (θ : ℝ)
    (ha1 : 0 < a1_norm) (ha2 : 0 ≤ a2_norm) :
    |vectorQrTildeR a1_norm a2_norm θ 0 1| ≤ a2_norm / a1_norm := by
  change |a2_norm * Real.cos θ / a1_norm| ≤ a2_norm / a1_norm
  rw [abs_div, abs_mul, abs_of_pos ha1, abs_of_nonneg ha2]
  exact div_le_div_of_nonneg_right
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) ha2) ha1.le

/-! ### Section 2: Sample Covariance, Projected Matrix $\hat{\mathbf{S}}$, and Decompositions -/

/-- Sample covariance $\hat{\boldsymbol{\Sigma}}_x = \frac{1}{T} \mathbf{X}^\top \mathbf{X}$. -/
noncomputable def vectorSampleCov {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := (1 / (T : ℝ)) • (Xᵀ * X)

theorem vectorSampleCov_def {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) :
    vectorSampleCov X = (1 / (T : ℝ)) • (Xᵀ * X) := by rfl

/-- The vector sample covariance matrix $\frac{1}{T} \mathbf{X}^\top \mathbf{X}$ equals
`Matrix.sampleCovariance Xᵀ` from `TauCeti.Analysis.Matrix.SampleSecondMoment`. -/
theorem vectorSampleCov_eq_sampleCovariance {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) :
    vectorSampleCov X = Matrix.sampleCovariance Xᵀ := by
  rw [vectorSampleCov_def, Matrix.sampleCovariance_def, Fintype.card_fin,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]

/-- Projected sample covariance matrix $\hat{\mathbf{S}}$ in $\mathbb{R}^{r \times r}$. -/
noncomputable def vectorProjectedCov {T d r : ℕ} (Q_hat : Matrix (Fin d) (Fin r) ℝ)
    (X : Matrix (Fin T) (Fin d) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Q_hatᵀ * vectorSampleCov X * Q_hat

theorem vectorProjectedCov_def {T d r : ℕ} (Q_hat : Matrix (Fin d) (Fin r) ℝ)
    (X : Matrix (Fin T) (Fin d) ℝ) :
    vectorProjectedCov Q_hat X = Q_hatᵀ * vectorSampleCov X * Q_hat := by rfl

/-- Signal component $\mathbf{S}_{11}$ of $\hat{\mathbf{S}}$. -/
noncomputable def vectorS11 {T d r : ℕ} (Q_hat Q : Matrix (Fin d) (Fin r) ℝ) (d_diag : Fin r → ℝ)
    (F : Matrix (Fin T) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Q_hatᵀ * Q * diagSqrt d_diag * ((1 / (T : ℝ)) • (Fᵀ * F)) * diagSqrt d_diag * Qᵀ * Q_hat

theorem vectorS11_def {T d r : ℕ} (Q_hat Q : Matrix (Fin d) (Fin r) ℝ) (d_diag : Fin r → ℝ)
    (F : Matrix (Fin T) (Fin r) ℝ) :
    vectorS11 Q_hat Q d_diag F = Q_hatᵀ * Q * diagSqrt d_diag *
      ((1 / (T : ℝ)) • (Fᵀ * F)) * diagSqrt d_diag * Qᵀ * Q_hat := by rfl

/-- Factor-noise cross term $\mathbf{S}_{12}$ of $\hat{\mathbf{S}}$. -/
noncomputable def vectorS12 {T d r : ℕ} (Q_hat Q : Matrix (Fin d) (Fin r) ℝ) (d_diag : Fin r → ℝ)
    (F : Matrix (Fin T) (Fin r) ℝ) (E : Matrix (Fin T) (Fin d) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Q_hatᵀ * Q * diagSqrt d_diag * ((1 / (T : ℝ)) • (Fᵀ * E)) * Q_hat

theorem vectorS12_def {T d r : ℕ} (Q_hat Q : Matrix (Fin d) (Fin r) ℝ) (d_diag : Fin r → ℝ)
    (F : Matrix (Fin T) (Fin r) ℝ) (E : Matrix (Fin T) (Fin d) ℝ) :
    vectorS12 Q_hat Q d_diag F E =
      Q_hatᵀ * Q * diagSqrt d_diag * ((1 / (T : ℝ)) • (Fᵀ * E)) * Q_hat := by rfl

/-- Noise-factor cross term $\mathbf{S}_{21}$ of $\hat{\mathbf{S}}$. -/
noncomputable def vectorS21 {T d r : ℕ} (Q_hat Q : Matrix (Fin d) (Fin r) ℝ) (d_diag : Fin r → ℝ)
    (F : Matrix (Fin T) (Fin r) ℝ) (E : Matrix (Fin T) (Fin d) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Q_hatᵀ * ((1 / (T : ℝ)) • (Eᵀ * F)) * diagSqrt d_diag * Qᵀ * Q_hat

theorem vectorS21_def {T d r : ℕ} (Q_hat Q : Matrix (Fin d) (Fin r) ℝ) (d_diag : Fin r → ℝ)
    (F : Matrix (Fin T) (Fin r) ℝ) (E : Matrix (Fin T) (Fin d) ℝ) :
    vectorS21 Q_hat Q d_diag F E =
      Q_hatᵀ * ((1 / (T : ℝ)) • (Eᵀ * F)) * diagSqrt d_diag * Qᵀ * Q_hat := by rfl

/-- Pure noise component $\mathbf{S}_{22}$ of $\hat{\mathbf{S}}$. -/
noncomputable def vectorS22 {T d r : ℕ} (Q_hat : Matrix (Fin d) (Fin r) ℝ)
    (E : Matrix (Fin T) (Fin d) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Q_hatᵀ * ((1 / (T : ℝ)) • (Eᵀ * E)) * Q_hat

theorem vectorS22_def {T d r : ℕ} (Q_hat : Matrix (Fin d) (Fin r) ℝ)
    (E : Matrix (Fin T) (Fin d) ℝ) :
    vectorS22 Q_hat E = Q_hatᵀ * ((1 / (T : ℝ)) • (Eᵀ * E)) * Q_hat := by rfl

/-- Exact four-term decomposition of $\hat{\mathbf{S}}$. -/
theorem vectorProjectedCov_eq_add {T d r : ℕ} (Q_hat Q : Matrix (Fin d) (Fin r) ℝ)
    (d_diag : Fin r → ℝ) (F : Matrix (Fin T) (Fin r) ℝ) (E : Matrix (Fin T) (Fin d) ℝ) :
    vectorProjectedCov Q_hat (vectorObsMatrix F (Q * diagSqrt d_diag) E) =
      vectorS11 Q_hat Q d_diag F + vectorS12 Q_hat Q d_diag F E +
        vectorS21 Q_hat Q d_diag F E + vectorS22 Q_hat E := by
  dsimp [vectorProjectedCov, vectorSampleCov, vectorObsMatrix,
    vectorS11, vectorS12, vectorS21, vectorS22]
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_mul, diagSqrt_transpose]
  simp only [Matrix.add_mul, Matrix.mul_add, smul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc]
  abel_nf

/-- Principal signal subterm $\mathbf{S}_{11,1}$ of $\mathbf{S}_{11}$. -/
noncomputable def vectorS11_1 {T r : ℕ} (d_diag : Fin r → ℝ) (F : Matrix (Fin T) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ := diagSqrt d_diag * ((1 / (T : ℝ)) • (Fᵀ * F)) * diagSqrt d_diag

theorem vectorS11_1_def {T r : ℕ} (d_diag : Fin r → ℝ) (F : Matrix (Fin T) (Fin r) ℝ) :
    vectorS11_1 d_diag F = diagSqrt d_diag * ((1 / (T : ℝ)) • (Fᵀ * F)) * diagSqrt d_diag := by rfl

/-- First alignment-error subterm $\mathbf{S}_{11,2}$. -/
noncomputable def vectorS11_2 {T d r : ℕ} (Q_hat Q : Matrix (Fin d) (Fin r) ℝ) (d_diag : Fin r → ℝ)
    (F : Matrix (Fin T) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (Q_hatᵀ * Q) * vectorS11_1 d_diag F * (Q_hatᵀ * Q - 1)ᵀ

theorem vectorS11_2_def {T d r : ℕ} (Q_hat Q : Matrix (Fin d) (Fin r) ℝ) (d_diag : Fin r → ℝ)
    (F : Matrix (Fin T) (Fin r) ℝ) :
    vectorS11_2 Q_hat Q d_diag F =
      (Q_hatᵀ * Q) * vectorS11_1 d_diag F * (Q_hatᵀ * Q - 1)ᵀ := by rfl

/-- Second alignment-error subterm $\mathbf{S}_{11,3}$. -/
noncomputable def vectorS11_3 {T d r : ℕ} (Q_hat Q : Matrix (Fin d) (Fin r) ℝ) (d_diag : Fin r → ℝ)
    (F : Matrix (Fin T) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (Q_hatᵀ * Q - 1) * vectorS11_1 d_diag F * (Q_hatᵀ * Q)ᵀ

theorem vectorS11_3_def {T d r : ℕ} (Q_hat Q : Matrix (Fin d) (Fin r) ℝ) (d_diag : Fin r → ℝ)
    (F : Matrix (Fin T) (Fin r) ℝ) :
    vectorS11_3 Q_hat Q d_diag F =
      (Q_hatᵀ * Q - 1) * vectorS11_1 d_diag F * (Q_hatᵀ * Q)ᵀ := by rfl

/-- Quadratic alignment-error subterm $\mathbf{S}_{11,4}$. -/
noncomputable def vectorS11_4 {T d r : ℕ} (Q_hat Q : Matrix (Fin d) (Fin r) ℝ) (d_diag : Fin r → ℝ)
    (F : Matrix (Fin T) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (Q_hatᵀ * Q - 1) * vectorS11_1 d_diag F * (1 - Q_hatᵀ * Q)ᵀ

theorem vectorS11_4_def {T d r : ℕ} (Q_hat Q : Matrix (Fin d) (Fin r) ℝ) (d_diag : Fin r → ℝ)
    (F : Matrix (Fin T) (Fin r) ℝ) :
    vectorS11_4 Q_hat Q d_diag F =
      (Q_hatᵀ * Q - 1) * vectorS11_1 d_diag F * (1 - Q_hatᵀ * Q)ᵀ := by rfl

/-- Exact four-subterm decomposition of $\mathbf{S}_{11}$. -/
theorem vectorS11_eq_add {T d r : ℕ} (Q_hat Q : Matrix (Fin d) (Fin r) ℝ) (d_diag : Fin r → ℝ)
    (F : Matrix (Fin T) (Fin r) ℝ) :
    vectorS11 Q_hat Q d_diag F = vectorS11_1 d_diag F + vectorS11_2 Q_hat Q d_diag F +
      vectorS11_3 Q_hat Q d_diag F + vectorS11_4 Q_hat Q d_diag F := by
  have hS11 : vectorS11 Q_hat Q d_diag F =
      (Q_hatᵀ * Q) * vectorS11_1 d_diag F * (Q_hatᵀ * Q)ᵀ := by
    dsimp [vectorS11, vectorS11_1]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [hS11]; dsimp [vectorS11_2, vectorS11_3, vectorS11_4]
  rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_one]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel

@[simp]
theorem vectorS11_1_diag_apply {T r : ℕ} {d_diag : Fin r → ℝ}
    (F : Matrix (Fin T) (Fin r) ℝ) (j : Fin r) (hd : 0 ≤ d_diag j) :
    vectorS11_1 d_diag F j j = d_diag j * ((1 / (T : ℝ)) • (Fᵀ * F)) j j := by
  rw [vectorS11_1_def, diagSqrt_def]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  rw [show Real.sqrt (d_diag j) * (1 / (T : ℝ) * (Fᵀ * F) j j) * Real.sqrt (d_diag j) =
      (Real.sqrt (d_diag j) * Real.sqrt (d_diag j)) * (1 / (T : ℝ) * (Fᵀ * F) j j) by ring,
    Real.mul_self_sqrt hd]

/-- Estimated diagonal loading-scale matrix $\hat{\mathbf{D}} = \mathrm{diag}(\hat{s}_{jj})$. -/
def vectorEstDiag {r : ℕ} (S_hat : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal (fun j ↦ S_hat j j)

theorem vectorEstDiag_def {r : ℕ} (S_hat : Matrix (Fin r) (Fin r) ℝ) :
    vectorEstDiag S_hat = Matrix.diagonal (fun j ↦ S_hat j j) := by rfl

/-- Estimated factor strength $\hat{\alpha}_j = \log(\hat{s}_{jj}) / \log(d)$. -/
noncomputable def vectorEstStrength {r : ℕ} (d : ℕ)
    (S_hat : Matrix (Fin r) (Fin r) ℝ) (j : Fin r) : ℝ :=
  Real.log (S_hat j j) / Real.log (d : ℝ)

theorem vectorEstStrength_def {r : ℕ} (d : ℕ) (S_hat : Matrix (Fin r) (Fin r) ℝ) (j : Fin r) :
    vectorEstStrength d S_hat j = Real.log (S_hat j j) / Real.log (d : ℝ) := by rfl

/-- Estimated factor loading matrix $\hat{\mathbf{A}} = \hat{\mathbf{Q}} \hat{\mathbf{D}}^{1/2}$. -/
noncomputable def vectorEstLoading {d r : ℕ} (Q_hat : Matrix (Fin d) (Fin r) ℝ)
    (S_hat : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  Q_hat * diagSqrt (fun j ↦ S_hat j j)

theorem vectorEstLoading_def {d r : ℕ} (Q_hat : Matrix (Fin d) (Fin r) ℝ)
    (S_hat : Matrix (Fin r) (Fin r) ℝ) :
    vectorEstLoading Q_hat S_hat = Q_hat * diagSqrt (fun j ↦ S_hat j j) := by rfl

/-- Logarithmic rate identity $\hat{\alpha}_j - \alpha_j = \log(\hat{s}_{jj} / d^{\alpha_j}) /
\log(d)$. -/
theorem vectorEstStrength_sub_eq {r : ℕ} {d : ℕ} (S_hat : Matrix (Fin r) (Fin r) ℝ)
    (α : Fin r → ℝ) (j : Fin r) (hd : 1 < d) (hS : 0 < S_hat j j) :
    vectorEstStrength d S_hat j - α j =
      Real.log (S_hat j j / (d : ℝ) ^ (α j)) / Real.log (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlog_ne : Real.log (d : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hd)).ne'
  rw [vectorEstStrength, Real.log_div hS.ne' (Real.rpow_pos_of_pos hd_pos (α j)).ne',
    Real.log_rpow hd_pos, sub_div, mul_div_cancel_right₀ _ hlog_ne]

/-! ### Section 3: Deterministic Operator-Norm and Diagonal Perturbation Bounds -/

private theorem l2_opNorm_mul_three {l m n p : Type*} [Fintype l] [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (C : Matrix n p ℝ) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))

/-- Operator-norm bound $\|\mathbf{S}_{11,1}\| \le \|\mathbf{D}\| \|\mathbf{F}^\top \mathbf{F} /
T\|$. -/
theorem vector_l2_opNorm_vectorS11_1_le {T r : ℕ}
    {d_diag : Fin r → ℝ} (F : Matrix (Fin T) (Fin r) ℝ) (hd : ∀ j, 0 ≤ d_diag j) :
    ‖vectorS11_1 d_diag F‖ ≤ ‖Matrix.diagonal d_diag‖ * ‖(1 / (T : ℝ)) • (Fᵀ * F)‖ := by
  refine (l2_opNorm_mul_three _ _ _).trans_eq ?_
  rw [mul_right_comm, l2_opNorm_diagSqrt_sq hd]

/-- Operator-norm bound for $\mathbf{S}_{11,2} + \mathbf{S}_{11,3}$. -/
theorem vector_l2_opNorm_vectorS11_2_add_vectorS11_3_le {T d r : ℕ}
    (Q_hat Q : Matrix (Fin d) (Fin r) ℝ) {d_diag : Fin r → ℝ}
    (F : Matrix (Fin T) (Fin r) ℝ) (hd : ∀ j, 0 ≤ d_diag j) :
    ‖vectorS11_2 Q_hat Q d_diag F + vectorS11_3 Q_hat Q d_diag F‖ ≤
      2 * ‖Q_hatᵀ * Q‖ * ‖Matrix.diagonal d_diag‖ *
        ‖(1 / (T : ℝ)) • (Fᵀ * F)‖ * ‖Q_hatᵀ * Q - 1‖ := by
  have hS1 := vector_l2_opNorm_vectorS11_1_le F hd
  have h2 : ‖vectorS11_2 Q_hat Q d_diag F‖ ≤ ‖Q_hatᵀ * Q‖ *
      (‖Matrix.diagonal d_diag‖ * ‖(1 / (T : ℝ)) • (Fᵀ * F)‖) * ‖Q_hatᵀ * Q - 1‖ := by
    refine (l2_opNorm_mul_three _ _ _).trans ?_; rw [l2_opNorm_transpose]; gcongr
  have h3 : ‖vectorS11_3 Q_hat Q d_diag F‖ ≤ ‖Q_hatᵀ * Q - 1‖ *
      (‖Matrix.diagonal d_diag‖ * ‖(1 / (T : ℝ)) • (Fᵀ * F)‖) * ‖Q_hatᵀ * Q‖ := by
    refine (l2_opNorm_mul_three _ _ _).trans ?_; rw [l2_opNorm_transpose]; gcongr
  exact (norm_add_le _ _).trans (by linarith)

/-- Operator-norm bound for $\mathbf{S}_{11,4}$. -/
theorem vector_l2_opNorm_vectorS11_4_le {T d r : ℕ}
    (Q_hat Q : Matrix (Fin d) (Fin r) ℝ) {d_diag : Fin r → ℝ}
    (F : Matrix (Fin T) (Fin r) ℝ) (hd : ∀ j, 0 ≤ d_diag j) :
    ‖vectorS11_4 Q_hat Q d_diag F‖ ≤
      ‖Matrix.diagonal d_diag‖ * ‖(1 / (T : ℝ)) • (Fᵀ * F)‖ * ‖Q_hatᵀ * Q - 1‖ ^ 2 := by
  have hS1 := vector_l2_opNorm_vectorS11_1_le F hd
  refine (l2_opNorm_mul_three _ _ _).trans ?_
  rw [l2_opNorm_transpose, norm_sub_rev 1]
  calc ‖Q_hatᵀ * Q - 1‖ * ‖vectorS11_1 d_diag F‖ * ‖Q_hatᵀ * Q - 1‖
      ≤ ‖Q_hatᵀ * Q - 1‖ * (‖Matrix.diagonal d_diag‖ * ‖(1 / (T : ℝ)) • (Fᵀ * F)‖) *
          ‖Q_hatᵀ * Q - 1‖ := by gcongr
    _ = ‖Matrix.diagonal d_diag‖ * ‖(1 / (T : ℝ)) • (Fᵀ * F)‖ * ‖Q_hatᵀ * Q - 1‖ ^ 2 := by ring

/-- Cross-covariance operator-norm Cauchy--Schwarz inequality for $T > 0$. -/
theorem vector_l2_opNorm_cross_cov_le {T d r : ℕ}
    (F : Matrix (Fin T) (Fin r) ℝ) (E : Matrix (Fin T) (Fin d) ℝ) (hT : 0 < T) :
    ‖(1 / (T : ℝ)) • (Fᵀ * E)‖ ≤
      Real.sqrt ‖(1 / (T : ℝ)) • (Fᵀ * F)‖ * Real.sqrt ‖(1 / (T : ℝ)) • (Eᵀ * E)‖ := by
  have hc_pos : (0 : ℝ) < 1 / (T : ℝ) := by positivity
  have hsq {k : ℕ} (M : Matrix (Fin T) (Fin k) ℝ) :
      Real.sqrt ‖(1 / (T : ℝ)) • (Mᵀ * M)‖ = Real.sqrt (1 / (T : ℝ)) * ‖M‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose_mul_self,
      Real.sqrt_mul hc_pos.le, ← sq, Real.sqrt_sq (norm_nonneg M)]
  rw [hsq F, hsq E, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
    show (Real.sqrt (1 / (T : ℝ)) * ‖F‖) * (Real.sqrt (1 / (T : ℝ)) * ‖E‖) =
      (1 / (T : ℝ)) * (‖F‖ * ‖E‖) by
      rw [show (Real.sqrt (1 / (T : ℝ)) * ‖F‖) * (Real.sqrt (1 / (T : ℝ)) * ‖E‖) =
        (Real.sqrt (1 / (T : ℝ)) * Real.sqrt (1 / (T : ℝ))) * (‖F‖ * ‖E‖) by ring,
        Real.mul_self_sqrt hc_pos.le]]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [l2_opNorm_transpose] using Matrix.l2_opNorm_mul Fᵀ E) hc_pos.le

/-- Operator-norm bound for $\mathbf{S}_{12} + \mathbf{S}_{21}$ under orthonormal columns. -/
theorem vector_l2_opNorm_vectorS12_add_vectorS21_le {T d r : ℕ}
    {Q_hat Q : Matrix (Fin d) (Fin r) ℝ} (d_diag : Fin r → ℝ)
    (F : Matrix (Fin T) (Fin r) ℝ) (E : Matrix (Fin T) (Fin d) ℝ)
    (hQ_hat : Q_hatᵀ * Q_hat = 1) (hQ : Qᵀ * Q = 1) (hT : 0 < T) :
    ‖vectorS12 Q_hat Q d_diag F E + vectorS21 Q_hat Q d_diag F E‖ ≤
      2 * ‖diagSqrt d_diag‖ * Real.sqrt ‖(1 / (T : ℝ)) • (Fᵀ * F)‖ *
        Real.sqrt ‖(1 / (T : ℝ)) • (Eᵀ * E)‖ := by
  have ⟨hQh1, hQh2⟩ := l2_opNorm_of_orthonormalCols hQ_hat
  have ⟨hQ1, _⟩ := l2_opNorm_of_orthonormalCols hQ
  have hS21_eq : vectorS21 Q_hat Q d_diag F E = (vectorS12 Q_hat Q d_diag F E)ᵀ := by
    dsimp [vectorS12, vectorS21]
    simp only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_transpose,
      diagSqrt_transpose, Matrix.mul_assoc]
  have hM : ‖Q_hatᵀ * Q‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hQh2 hQ1 (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1))
  have hS12_le : ‖vectorS12 Q_hat Q d_diag F E‖ ≤
      ‖diagSqrt d_diag‖ * ‖(1 / (T : ℝ)) • (Fᵀ * E)‖ := by
    dsimp [vectorS12]; rw [Matrix.mul_assoc (Q_hatᵀ * Q)]
    have hFE := Matrix.l2_opNorm_mul (diagSqrt d_diag) ((1 / (T : ℝ)) • (Fᵀ * E))
    exact (l2_opNorm_mul_three _ _ _).trans ((mul_le_mul
      (mul_le_mul hM hFE (norm_nonneg _) zero_le_one) hQh1 (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  have hcross := vector_l2_opNorm_cross_cov_le F E hT
  refine (norm_add_le _ _).trans ?_
  rw [hS21_eq, l2_opNorm_transpose, ← two_mul]
  exact (mul_le_mul_of_nonneg_left
    (hS12_le.trans (mul_le_mul_of_nonneg_left hcross (norm_nonneg _))) zero_le_two).trans_eq
    (by ring)

/-- Operator-norm bound $\|\mathbf{S}_{22}\| \le \|\mathbf{E}^\top \mathbf{E} / T\|$. -/
theorem vector_l2_opNorm_vectorS22_le {T d r : ℕ}
    {Q_hat : Matrix (Fin d) (Fin r) ℝ} (E : Matrix (Fin T) (Fin d) ℝ)
    (hQ_hat : Q_hatᵀ * Q_hat = 1) :
    ‖vectorS22 Q_hat E‖ ≤ ‖(1 / (T : ℝ)) • (Eᵀ * E)‖ := by
  have ⟨hQh1, hQh2⟩ := l2_opNorm_of_orthonormalCols hQ_hat
  refine (l2_opNorm_mul_three _ _ _).trans ?_
  calc ‖Q_hatᵀ‖ * ‖(1 / (T : ℝ)) • (Eᵀ * E)‖ * ‖Q_hat‖
      ≤ 1 * ‖(1 / (T : ℝ)) • (Eᵀ * E)‖ * 1 := by gcongr
    _ = ‖(1 / (T : ℝ)) • (Eᵀ * E)‖ := by ring

/-- Diagonal bound $|(\mathbf{S}_{11,2} + \mathbf{S}_{11,3})_{jj}| \le
\|\mathbf{S}_{11,2} + \mathbf{S}_{11,3}\|$. -/
theorem vectorS11_2_add_vectorS11_3_diag_abs_le {T d r : ℕ} (Q_hat Q : Matrix (Fin d) (Fin r) ℝ)
    (d_diag : Fin r → ℝ) (F : Matrix (Fin T) (Fin r) ℝ) (j : Fin r) :
    |(vectorS11_2 Q_hat Q d_diag F + vectorS11_3 Q_hat Q d_diag F) j j| ≤
      ‖vectorS11_2 Q_hat Q d_diag F + vectorS11_3 Q_hat Q d_diag F‖ := by
  simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm
    (vectorS11_2 Q_hat Q d_diag F + vectorS11_3 Q_hat Q d_diag F) j j

/-- Diagonal bound $|(\mathbf{S}_{11,4})_{jj}| \le \|\mathbf{S}_{11,4}\|$. -/
theorem vectorS11_4_diag_abs_le {T d r : ℕ} (Q_hat Q : Matrix (Fin d) (Fin r) ℝ)
    (d_diag : Fin r → ℝ) (F : Matrix (Fin T) (Fin r) ℝ) (j : Fin r) :
    |vectorS11_4 Q_hat Q d_diag F j j| ≤ ‖vectorS11_4 Q_hat Q d_diag F‖ := by
  simpa only [Real.norm_eq_abs] using
    Matrix.norm_apply_le_l2_opNorm (vectorS11_4 Q_hat Q d_diag F) j j

/-- Diagonal bound $|(\mathbf{S}_{12} + \mathbf{S}_{21})_{jj}| \le
\|\mathbf{S}_{12} + \mathbf{S}_{21}\|$. -/
theorem vectorS12_add_vectorS21_diag_abs_le {T d r : ℕ} (Q_hat Q : Matrix (Fin d) (Fin r) ℝ)
    (d_diag : Fin r → ℝ) (F : Matrix (Fin T) (Fin r) ℝ) (E : Matrix (Fin T) (Fin d) ℝ)
    (j : Fin r) :
    |(vectorS12 Q_hat Q d_diag F E + vectorS21 Q_hat Q d_diag F E) j j| ≤
      ‖vectorS12 Q_hat Q d_diag F E + vectorS21 Q_hat Q d_diag F E‖ := by
  simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm
    (vectorS12 Q_hat Q d_diag F E + vectorS21 Q_hat Q d_diag F E) j j

/-- Diagonal bound $|(\mathbf{S}_{22})_{jj}| \le \|\mathbf{S}_{22}\|$. -/
theorem vectorS22_diag_abs_le {T d r : ℕ}
    (Q_hat : Matrix (Fin d) (Fin r) ℝ) (E : Matrix (Fin T) (Fin d) ℝ) (j : Fin r) :
    |vectorS22 Q_hat E j j| ≤ ‖vectorS22 Q_hat E‖ := by
  simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm (vectorS22 Q_hat E) j j

/-! ### Section 4: Auxiliary Rate Sequence `vectorRateC` -/

/-- Auxiliary rate sequence $c_j(n) = d_n^{\alpha_1 / 2 - \alpha_j}(1 + d_n^{1/2} T_n^{-1/2}) +
d_n^{-\alpha_j}(1 + d_n T_n^{-1})$. -/
noncomputable def vectorRateC {r : ℕ} (d T : ℕ → ℕ) (α : Fin r → ℝ) (i_max j : Fin r)
    (n : ℕ) : ℝ :=
  (d n : ℝ) ^ (α i_max / 2 - α j) *
      (1 + (d n : ℝ) ^ (1 / 2 : ℝ) * (T n : ℝ) ^ (- (1 / 2 : ℝ))) +
    (d n : ℝ) ^ (- α j) * (1 + (d n : ℝ) * (T n : ℝ) ^ (- (1 : ℝ)))

theorem vectorRateC_def {r : ℕ} (d T : ℕ → ℕ) (α : Fin r → ℝ) (i_max j : Fin r) (n : ℕ) :
    vectorRateC d T α i_max j n =
      (d n : ℝ) ^ (α i_max / 2 - α j) *
          (1 + (d n : ℝ) ^ (1 / 2 : ℝ) * (T n : ℝ) ^ (- (1 / 2 : ℝ))) +
        (d n : ℝ) ^ (- α j) * (1 + (d n : ℝ) * (T n : ℝ) ^ (- (1 : ℝ))) := by rfl

/-- The auxiliary rate sequence $c_j(n)$ is nonnegative. -/
theorem vectorRateC_nonneg {r : ℕ} (d T : ℕ → ℕ) (α : Fin r → ℝ) (i_max j : Fin r) (n : ℕ) :
    0 ≤ vectorRateC d T α i_max j n := by
  dsimp [vectorRateC]; positivity

/-- When $d_n \ge 1$, $T_n > 0$, $\alpha_j \le \alpha_1$, and $\alpha_j \le 1$,
$T_n^{-1/2} \le c_j(n)$. -/
theorem vectorRateC_ge_inv_sqrt_T {r : ℕ} {d T : ℕ → ℕ} {α : Fin r → ℝ} {i_max j : Fin r}
    {n : ℕ} (hd : 1 ≤ d n) (hT : 0 < T n) (hα_max : α j ≤ α i_max) (hα_one : α j ≤ 1) :
    (T n : ℝ) ^ (- (1 / 2 : ℝ)) ≤ vectorRateC d T α i_max j n := by
  have hd1 : (1 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d n : ℝ) := by linarith
  have hT_pos : (0 : ℝ) < (T n : ℝ) := by exact_mod_cast hT
  have hd_pow_ge : 1 ≤ (d n : ℝ) ^ (α i_max / 2 - α j) * (d n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hd_pos]; exact Real.one_le_rpow hd1 (by linarith)
  have h1 := mul_le_mul_of_nonneg_right hd_pow_ge (Real.rpow_nonneg hT_pos.le (-(1 / 2 : ℝ)))
  rw [one_mul, mul_assoc] at h1
  have h2 : 0 ≤ (d n : ℝ) ^ (α i_max / 2 - α j) := Real.rpow_nonneg hd_pos.le _
  have h3 : 0 ≤ (d n : ℝ) ^ (- α j) * (1 + (d n : ℝ) * (T n : ℝ) ^ (- (1 : ℝ))) := by positivity
  dsimp [vectorRateC]; linarith

private theorem vectorRateC_le_two_mul_add_sqrt_add {r : ℕ} {d T : ℕ → ℕ} {α : Fin r → ℝ}
    {i_max i_min j : Fin r} {n : ℕ} (hd : 1 ≤ d n) (hT : 0 < T n)
    (hα_pos : 0 ≤ α i_max) (hα_min : α i_min ≤ α j) (hα_max : α j ≤ α i_max) :
    vectorRateC d T α i_max j n ≤
      2 * (d n : ℝ) ^ (α i_max / 2 - α i_min) +
        Real.sqrt ((d n : ℝ) ^ (1 + α i_max - 2 * α i_min) / (T n : ℝ)) +
        (d n : ℝ) ^ (1 + α i_max - 2 * α i_min) / (T n : ℝ) := by
  have hd1 : (1 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d n : ℝ) := by linarith
  have hT_pos : (0 : ℝ) < (T n : ℝ) := by exact_mod_cast hT
  have h1 : (d n : ℝ) ^ (α i_max / 2 - α j) ≤ (d n : ℝ) ^ (α i_max / 2 - α i_min) :=
    Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  have h2 : (d n : ℝ) ^ (- α j) ≤ (d n : ℝ) ^ (α i_max / 2 - α i_min) :=
    Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  have h3 : (d n : ℝ) ^ (α i_max / 2 - α j) *
        ((d n : ℝ) ^ (1 / 2 : ℝ) * (T n : ℝ) ^ (- (1 / 2 : ℝ))) ≤
      Real.sqrt ((d n : ℝ) ^ (1 + α i_max - 2 * α i_min) / (T n : ℝ)) := by
    have h3a := mul_le_mul_of_nonneg_right h1
      (by positivity : 0 ≤ (d n : ℝ) ^ (1 / 2 : ℝ) * (T n : ℝ) ^ (- (1 / 2 : ℝ)))
    have h3b : ((d n : ℝ) ^ (α i_max / 2 - α i_min) *
          ((d n : ℝ) ^ (1 / 2 : ℝ) * (T n : ℝ) ^ (- (1 / 2 : ℝ)))) ^ 2 =
        (d n : ℝ) ^ (1 + α i_max - 2 * α i_min) / (T n : ℝ) := by
      rw [← mul_assoc, ← Real.rpow_add hd_pos, mul_pow,
        ← Real.rpow_natCast ((d n : ℝ) ^ _) 2, ← Real.rpow_mul hd_pos.le,
        ← Real.rpow_natCast ((T n : ℝ) ^ _) 2, ← Real.rpow_mul hT_pos.le,
        show (α i_max / 2 - α i_min + 1 / 2) * (2 : ℕ) = 1 + α i_max - 2 * α i_min by
          push_cast; ring,
        show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by push_cast; ring, Real.rpow_neg_one, div_eq_mul_inv]
    rwa [← h3b, Real.sqrt_sq (by positivity)]
  have h4a : (d n : ℝ) ^ (- α j) * (d n : ℝ) = (d n : ℝ) ^ (1 - α j) := by
    calc (d n : ℝ) ^ (- α j) * (d n : ℝ)
        = (d n : ℝ) ^ (- α j) * (d n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (d n : ℝ) ^ (1 - α j) := by rw [← Real.rpow_add hd_pos]; ring_nf
  have h4 : (d n : ℝ) ^ (- α j) * ((d n : ℝ) * (T n : ℝ) ^ (- (1 : ℝ))) ≤
      (d n : ℝ) ^ (1 + α i_max - 2 * α i_min) / (T n : ℝ) := by
    rw [← mul_assoc, h4a, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)) hT_pos.le
  dsimp [vectorRateC]; linarith

/-- Uniform upper bound on $c_j(n)$ when $\alpha_1 / 2 \le \alpha_r$ and
$d_n^{1 + \alpha_1 - 2 \alpha_r} / T_n \le B$. -/
theorem vectorRateC_isBounded_of_V5 {r : ℕ} {d T : ℕ → ℕ} {α : Fin r → ℝ}
    {i_max i_min j : Fin r} {B : ℝ} (hd : ∀ n, 1 ≤ d n) (hT : ∀ n, 0 < T n)
    (hα_pos : 0 ≤ α i_max) (hα_min : α i_min ≤ α j) (hα_max : α j ≤ α i_max)
    (hV5_half : α i_max / 2 ≤ α i_min)
    (hV5_rate : ∀ n, (d n : ℝ) ^ (1 + α i_max - 2 * α i_min) / (T n : ℝ) ≤ B) :
    ∀ n, vectorRateC d T α i_max j n ≤ 2 + Real.sqrt B + B := by
  intro n
  have hd1 : (1 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hd n
  have h_rho : (d n : ℝ) ^ (α i_max / 2 - α i_min) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith)
  linarith [hV5_rate n, Real.sqrt_le_sqrt (hV5_rate n),
    vectorRateC_le_two_mul_add_sqrt_add (hd n) (hT n) hα_pos hα_min hα_max]

/-- Convergence $c_j(n) \to 0$ when $\alpha_1 / 2 < \alpha_r$, $d_n \to \infty$, and
$d_n^{1 + \alpha_1 - 2 \alpha_r} / T_n \to 0$. -/
theorem vectorRateC_tendsto_zero_of_V5Prime {r : ℕ} {d T : ℕ → ℕ} {α : Fin r → ℝ}
    {i_max i_min j : Fin r} (hd : ∀ n, 1 ≤ d n) (hT : ∀ n, 0 < T n)
    (hα_pos : 0 ≤ α i_max) (hα_min : α i_min ≤ α j) (hα_max : α j ≤ α i_max)
    (hV5P_half : α i_max / 2 < α i_min)
    (hd_top : Filter.Tendsto (fun n ↦ (d n : ℝ)) Filter.atTop Filter.atTop)
    (hV5P_rate : Filter.Tendsto
      (fun n ↦ (d n : ℝ) ^ (1 + α i_max - 2 * α i_min) / (T n : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ vectorRateC d T α i_max j n) Filter.atTop (nhds 0) := by
  have h_rho : Filter.Tendsto (fun n ↦ (d n : ℝ) ^ (α i_max / 2 - α i_min))
      Filter.atTop (nhds 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < α i_min - α i_max / 2)).comp hd_top).congr
      (fun _ ↦ by dsimp; ring_nf)
  have h_sqrt : Filter.Tendsto
      (fun n ↦ Real.sqrt ((d n : ℝ) ^ (1 + α i_max - 2 * α i_min) / (T n : ℝ)))
      Filter.atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hV5P_rate; rwa [Real.sqrt_zero] at h
  have h1 : Filter.Tendsto (fun n ↦ 2 * (d n : ℝ) ^ (α i_max / 2 - α i_min))
      Filter.atTop (nhds 0) := by simpa using h_rho.const_mul 2
  have h_upper : Filter.Tendsto
      (fun n ↦ 2 * (d n : ℝ) ^ (α i_max / 2 - α i_min) +
        Real.sqrt ((d n : ℝ) ^ (1 + α i_max - 2 * α i_min) / (T n : ℝ)) +
        (d n : ℝ) ^ (1 + α i_max - 2 * α i_min) / (T n : ℝ)) Filter.atTop (nhds 0) := by
    simpa using (h1.add h_sqrt).add hV5P_rate
  exact squeeze_zero (fun n ↦ vectorRateC_nonneg d T α i_max j n)
    (fun n ↦ vectorRateC_le_two_mul_add_sqrt_add (hd n) (hT n) hα_pos hα_min hα_max) h_upper

/-! ### Section 5: Model Assumptions `(V1)`, `(V3)`, `(V4)`, `(V5)`, `(V4')`, and `(V5')` -/

/-- Index $0 \in \mathrm{Fin}\,r$ of the strongest factor ($\alpha_1$) when $r > 0$. -/
def vecStrongIdx {r : ℕ} (hr : 0 < r) : Fin r := ⟨0, hr⟩

theorem vecStrongIdx_def {r : ℕ} (hr : 0 < r) : vecStrongIdx hr = ⟨0, hr⟩ := by rfl

/-- Index $r - 1 \in \mathrm{Fin}\,r$ of the weakest factor ($\alpha_r$) when $r > 0$. -/
def vecWeakIdx {r : ℕ} (hr : 0 < r) : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩

theorem vecWeakIdx_def {r : ℕ} (hr : 0 < r) :
    vecWeakIdx hr = ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ := by rfl

@[simp]
theorem α_vecWeakIdx_le {r : ℕ} (hr : 0 < r) {α : Fin r → ℝ} (hα : Antitone α) (j : Fin r) :
    α (vecWeakIdx hr) ≤ α j :=
  hα (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))

@[simp]
theorem le_α_vecStrongIdx {r : ℕ} (hr : 0 < r) {α : Fin r → ℝ} (hα : Antitone α) (j : Fin r) :
    α j ≤ α (vecStrongIdx hr) :=
  hα (Fin.le_def.mpr (Nat.zero_le j.val))

/-- Vector factor loading assumption `(V1)`: $d_n > 1$, $0 < \alpha_r \le \dots \le \alpha_1 \le 1$
(`Antitone α`), $\mathbf{Q}_n^\top \mathbf{Q}_n = \mathbf{I}_r$, $C_j > 0$, and
$\mathbf{A}_n = \mathbf{Q}_n \mathbf{D}_n^{1/2}$ with $(\mathbf{D}_n)_{jj} = C_j d_n^{\alpha_j}$. -/
structure VectorAssumptionV1 {r : ℕ} (d : ℕ → ℕ) (α C : Fin r → ℝ)
    (A Q : (n : ℕ) → Matrix (Fin (d n)) (Fin r) ℝ) : Prop where
  /-- Cross-sectional dimension satisfies $d_n > 1$ for all $n$. -/
  hd_gt_one : ∀ n, 1 < d n
  /-- All factor strengths are strictly positive: $\alpha_j > 0$. -/
  hα_pos : ∀ j, 0 < α j
  /-- All factor strengths are bounded above by $1$: $\alpha_j \le 1$. -/
  hα_le_one : ∀ j, α j ≤ 1
  /-- Factor strengths are ordered non-increasingly: $\alpha_r \le \dots \le \alpha_1$. -/
  hα_antitone : Antitone α
  /-- Loading scale constants are strictly positive: $C_j > 0$. -/
  hC_pos : ∀ j, 0 < C j
  /-- Direction loading matrix has orthonormal columns. -/
  hQ_ortho : ∀ n, (Q n)ᵀ * Q n = 1
  /-- Orthogonal-diagonal loading factorization $\mathbf{A}_n = \mathbf{Q}_n \mathbf{D}_n^{1/2}$. -/
  hA_eq : ∀ n, A n = Q n * diagSqrt (fun j ↦ C j * (d n : ℝ) ^ (α j))

/-- Under `VectorAssumptionV1`, $\mathbf{A}_n^\top \mathbf{A}_n = \mathbf{D}_n$. -/
theorem VectorAssumptionV1.transpose_mul_self {r : ℕ} {d : ℕ → ℕ} {α C : Fin r → ℝ}
    {A Q : (n : ℕ) → Matrix (Fin (d n)) (Fin r) ℝ}
    (hV1 : VectorAssumptionV1 d α C A Q) (n : ℕ) :
    (A n)ᵀ * A n = Matrix.diagonal (fun j ↦ C j * (d n : ℝ) ^ (α j)) := by
  rw [hV1.hA_eq n]
  refine vectorLoading_transpose_mul_self (Q n) _ (hV1.hQ_ortho n) fun j ↦ ?_
  have hd_pos : (0 : ℝ) < (d n : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans (hV1.hd_gt_one n))
  exact mul_nonneg (hV1.hC_pos j).le (Real.rpow_nonneg hd_pos.le _)

/-- Vector noise covariance operator-norm assumption `(V3)`:
$\|\mathbf{E}_n^\top \mathbf{E}_n / T_n\| = O_{\mathbb{P}}(1 + d_n / T_n)$. -/
def VectorAssumptionV3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d T : ℕ → ℕ) (E : (n : ℕ) → Ω → Matrix (Fin (T n)) (Fin (d n)) ℝ) : Prop :=
  IsBigOInProb μ (fun n ω ↦ ‖(1 / (T n : ℝ)) • ((E n ω)ᵀ * E n ω)‖)
    (fun n ↦ 1 + (d n : ℝ) / (T n : ℝ))

theorem vectorAssumptionV3_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d T : ℕ → ℕ) (E : (n : ℕ) → Ω → Matrix (Fin (T n)) (Fin (d n)) ℝ) :
    VectorAssumptionV3 μ d T E =
      IsBigOInProb μ (fun n ω ↦ ‖(1 / (T n : ℝ)) • ((E n ω)ᵀ * E n ω)‖)
        (fun n ↦ 1 + (d n : ℝ) / (T n : ℝ)) := by rfl

@[simp, grind =]
theorem vectorAssumptionV3_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d T : ℕ → ℕ) (E : (n : ℕ) → Ω → Matrix (Fin (T n)) (Fin (d n)) ℝ) :
    VectorAssumptionV3 μ d T E ↔
      IsBigOInProb μ (fun n ω ↦ ‖(1 / (T n : ℝ)) • ((E n ω)ᵀ * E n ω)‖)
        (fun n ↦ 1 + (d n : ℝ) / (T n : ℝ)) := by rfl

/-- Loading direction accuracy assumption `(V4)`:
$\hat{\mathbf{Q}}_n^\top \hat{\mathbf{Q}}_n = \mathbf{I}_r$ and
$\|\hat{\mathbf{Q}}_n - \mathbf{Q}_n\| = O_{\mathbb{P}}(d_n^{\alpha_r - \alpha_1})$. -/
structure VectorAssumptionV4 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {r : ℕ} (hr : 0 < r) (d : ℕ → ℕ) (α : Fin r → ℝ)
    (Q : (n : ℕ) → Matrix (Fin (d n)) (Fin r) ℝ)
    (Q_hat : (n : ℕ) → Ω → Matrix (Fin (d n)) (Fin r) ℝ) : Prop where
  /-- Estimated loading direction matrix has orthonormal columns. -/
  hQ_hat_ortho : ∀ n ω, (Q_hat n ω)ᵀ * Q_hat n ω = 1
  /-- Subspace estimation error rate $O_{\mathbb{P}}(d_n^{\alpha_r - \alpha_1})$. -/
  hQ_hat_rate : IsBigOInProb μ (fun n ω ↦ ‖Q_hat n ω - Q n‖)
    (fun n ↦ (d n : ℝ) ^ (α (vecWeakIdx hr) - α (vecStrongIdx hr)))

/-- Refined loading direction accuracy assumption `(V4')`:
$\hat{\mathbf{Q}}_n^\top \hat{\mathbf{Q}}_n = \mathbf{I}_r$ and
$\|\hat{\mathbf{Q}}_n - \mathbf{Q}_n\| = o_{\mathbb{P}}(d_n^{\alpha_r - \alpha_1})$. -/
structure VectorAssumptionV4Prime {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {r : ℕ} (hr : 0 < r) (d : ℕ → ℕ) (α : Fin r → ℝ)
    (Q : (n : ℕ) → Matrix (Fin (d n)) (Fin r) ℝ)
    (Q_hat : (n : ℕ) → Ω → Matrix (Fin (d n)) (Fin r) ℝ) : Prop where
  /-- Estimated loading direction matrix has orthonormal columns. -/
  hQ_hat_ortho : ∀ n ω, (Q_hat n ω)ᵀ * Q_hat n ω = 1
  /-- Refined subspace estimation error rate $o_{\mathbb{P}}(d_n^{\alpha_r - \alpha_1})$. -/
  hQ_hat_rate : IsLittleOInProb μ (fun n ω ↦ ‖Q_hat n ω - Q n‖)
    (fun n ↦ (d n : ℝ) ^ (α (vecWeakIdx hr) - α (vecStrongIdx hr)))

/-- Assumption `(V4')` implies Assumption `(V4)`. -/
theorem VectorAssumptionV4Prime.toV4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℕ} {hr : 0 < r} {d : ℕ → ℕ} {α : Fin r → ℝ}
    {Q : (n : ℕ) → Matrix (Fin (d n)) (Fin r) ℝ}
    {Q_hat : (n : ℕ) → Ω → Matrix (Fin (d n)) (Fin r) ℝ}
    (h : VectorAssumptionV4Prime μ hr d α Q Q_hat) :
    VectorAssumptionV4 μ hr d α Q Q_hat :=
  ⟨h.hQ_hat_ortho, h.hQ_hat_rate.isBigOInProb⟩

/-- Dimension and strength rate assumption `(V5)`: $T_n > 0$, $\alpha_r \ge \alpha_1 / 2$, and
$d_n^{1 + \alpha_1 - 2 \alpha_r} / T_n = O(1)$. -/
structure VectorAssumptionV5 {r : ℕ} (hr : 0 < r) (d T : ℕ → ℕ) (α : Fin r → ℝ) : Prop where
  /-- Sample size is strictly positive for all $n$. -/
  hT_pos : ∀ n, 0 < T n
  /-- Weakest factor strength satisfies $\alpha_r \ge \alpha_1 / 2$. -/
  hα_half : α (vecStrongIdx hr) / 2 ≤ α (vecWeakIdx hr)
  /-- Ratio $d_n^{1 + \alpha_1 - 2 \alpha_r} / T_n$ is uniformly bounded. -/
  hrate_bdd : ∃ B : ℝ, 0 ≤ B ∧
    ∀ n, (d n : ℝ) ^ (1 + α (vecStrongIdx hr) - 2 * α (vecWeakIdx hr)) / (T n : ℝ) ≤ B

/-- Refined dimension and strength rate assumption `(V5')`: $T_n > 0$, $\alpha_r > \alpha_1 / 2$,
and $d_n^{1 + \alpha_1 - 2 \alpha_r} / T_n = o(1)$. -/
structure VectorAssumptionV5Prime {r : ℕ} (hr : 0 < r) (d T : ℕ → ℕ) (α : Fin r → ℝ) : Prop where
  /-- Sample size is strictly positive for all $n$. -/
  hT_pos : ∀ n, 0 < T n
  /-- Weakest factor strength strictly exceeds half the strongest: $\alpha_r > \alpha_1 / 2$. -/
  hα_half_lt : α (vecStrongIdx hr) / 2 < α (vecWeakIdx hr)
  /-- Ratio $d_n^{1 + \alpha_1 - 2 \alpha_r} / T_n$ converges to $0$ as $n \to \infty$. -/
  hrate_zero : Filter.Tendsto
    (fun n ↦ (d n : ℝ) ^ (1 + α (vecStrongIdx hr) - 2 * α (vecWeakIdx hr)) / (T n : ℝ))
    Filter.atTop (nhds 0)

/-- Assumption `(V5')` implies Assumption `(V5)`. -/
theorem VectorAssumptionV5Prime.toV5 {r : ℕ} {hr : 0 < r} {d T : ℕ → ℕ} {α : Fin r → ℝ}
    (h : VectorAssumptionV5Prime hr d T α) :
    VectorAssumptionV5 hr d T α := by
  refine ⟨h.hT_pos, h.hα_half_lt.le, ?_⟩
  let f : ℕ → ℝ :=
    fun n ↦ (d n : ℝ) ^ (1 + α (vecStrongIdx hr) - 2 * α (vecWeakIdx hr)) / (T n : ℝ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.hrate_zero.eventually (gt_mem_nhds zero_lt_one))
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, |f k| :=
    Finset.sum_nonneg fun k _ ↦ abs_nonneg (f k)
  refine ⟨1 + ∑ k ∈ Finset.range N, |f k|, by linarith, fun n ↦ ?_⟩
  by_cases hn : n < N
  · linarith [le_abs_self (f n),
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (f k)) (Finset.mem_range.mpr hn)]
  · have hlt : f n < 1 := hN n (Nat.le_of_not_lt hn)
    dsimp [f] at hlt; linarith

end Papers.arxiv_2405_07294

end
