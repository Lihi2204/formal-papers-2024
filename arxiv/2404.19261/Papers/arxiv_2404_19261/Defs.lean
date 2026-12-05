module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atish Agarwala, Jeffrey Pennington, "High
   dimensional analysis reveals conservative sharpening and a stochastic edge of stability",
   arXiv:2404.19261 (v1), https://arxiv.org/abs/2404.19261. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Analysis.Matrix.RealMaxEigenvalue
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Probability.Combinatorics.UniformSubsetMoments

/-!
# Core Definitions for Stochastic Edge of Stability and Conservative Sharpening

Formalizes the core dynamical operators, minibatch sampling predicates, second-moment matrices,
and noise kernel norms of Atish Agarwala and Jeffrey Pennington, *High dimensional analysis
reveals conservative sharpening and a stochastic edge of stability* (`arXiv:2404.19261v1`), proved
under standard Lean axioms. See `Papers/arxiv_2404_19261/DefsAPI.lean` for the quadratic model
definitions and `@[simp]` unfolding API.
-/

public section

namespace Papers.arxiv_2404_19261

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Batch fraction $\beta = B / D$ for minibatch size $B$ and dataset size $D$. -/
@[expose] noncomputable def batchFraction (B D : ℕ) : ℝ :=
  (B : ℝ) / (D : ℝ)

theorem batchFraction_def (B D : ℕ) :
    batchFraction B D = (B : ℝ) / (D : ℝ) := rfl

/-- Pairwise inclusion fraction $\tilde{\beta} = (B - 1) / (D - 1)$ for without-replacement
minibatch sampling of size $B$ from $D$ datapoints. -/
@[expose] noncomputable def pairBatchFraction (B D : ℕ) : ℝ :=
  ((B : ℝ) - 1) / ((D : ℝ) - 1)

theorem pairBatchFraction_def (B D : ℕ) :
    pairBatchFraction B D = ((B : ℝ) - 1) / ((D : ℝ) - 1) := rfl

/-- Diagonal $D \times D$ projection matrix associated with a subset $S \subseteq \mathrm{Fin}\,D$,
delegating to `ProbabilityTheory.diagProjMatrix`. -/
@[expose] def minibatchDiagMatrix {D : ℕ} (S : Finset (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  ProbabilityTheory.diagProjMatrix S

theorem minibatchDiagMatrix_eq_diagProjMatrix {D : ℕ} (S : Finset (Fin D)) :
    minibatchDiagMatrix S = ProbabilityTheory.diagProjMatrix S := rfl

theorem minibatchDiagMatrix_def {D : ℕ} (S : Finset (Fin D)) :
    minibatchDiagMatrix S = Matrix.diagonal fun i ↦ if i ∈ S then 1 else 0 :=
  ProbabilityTheory.diagProjMatrix_def S

/-- Predicate asserting that $P : \mathbb{N} \to \Omega \to \mathrm{Matrix}\,(\mathrm{Fin}\,D)\,
(\mathrm{Fin}\,D)\,\mathbb{R}$ is an i.i.d. sequence of uniform size-$B$ minibatch diagonal
projection matrices on $(\Omega, \mu)$. -/
@[expose] def IsUniformMinibatchSeq {D : ℕ} (B : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∃ S : ℕ → Ω → Finset (Fin D),
    (∀ t ω, P t ω = minibatchDiagMatrix (S t ω)) ∧
    (∀ t ω, (S t ω).card = B) ∧
    (∀ t, Measurable (S t)) ∧
    iIndepFun S μ ∧
    (∀ (t : ℕ) (A : Finset (Fin D)), A.card = B →
      μ.real {ω | S t ω = A} = (Nat.choose D B : ℝ)⁻¹)

theorem isUniformMinibatchSeq_iff {D : ℕ} (B : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) :
    IsUniformMinibatchSeq B μ P ↔
      ∃ S : ℕ → Ω → Finset (Fin D),
        (∀ t ω, P t ω = minibatchDiagMatrix (S t ω)) ∧
        (∀ t ω, (S t ω).card = B) ∧
        (∀ t, Measurable (S t)) ∧
        iIndepFun S μ ∧
        (∀ (t : ℕ) (A : Finset (Fin D)), A.card = B →
          μ.real {ω | S t ω = A} = (Nat.choose D B : ℝ)⁻¹) := by rfl

/-- Full-dataset mean-squared error loss $\mathcal{L}(\boldsymbol{\theta}) =
\frac{1}{2D}\|\mathbf{f}(\boldsymbol{\theta}) - \mathbf{y}_{\mathrm{tr}}\|_2^2$. -/
@[expose] noncomputable def mseLoss {D P : ℕ} (f : (Fin P → ℝ) → (Fin D → ℝ))
    (yTr : Fin D → ℝ) (θ : Fin P → ℝ) : ℝ :=
  (1 / (2 * (D : ℝ))) * ((f θ - yTr) ⬝ᵥ (f θ - yTr))

@[simp]
theorem mseLoss_apply {D P : ℕ} (f : (Fin P → ℝ) → (Fin D → ℝ))
    (yTr : Fin D → ℝ) (θ : Fin P → ℝ) :
    mseLoss f yTr θ = (1 / (2 * (D : ℝ))) * ((f θ - yTr) ⬝ᵥ (f θ - yTr)) := rfl

/-- Minibatch MSE loss $\mathcal{L}_{\mathrm{mb}}(\mathbf{z}) =
\frac{1}{2B}\mathbf{z}^\top \mathbf{P}\mathbf{z}$ for residual vector $\mathbf{z}$. -/
@[expose] noncomputable def minibatchMseLoss {D : ℕ} (B : ℕ)
    (Pmat : Matrix (Fin D) (Fin D) ℝ) (z : Fin D → ℝ) : ℝ :=
  (1 / (2 * (B : ℝ))) * (z ⬝ᵥ (Pmat *ᵥ z))

@[simp]
theorem minibatchMseLoss_apply {D : ℕ} (B : ℕ)
    (Pmat : Matrix (Fin D) (Fin D) ℝ) (z : Fin D → ℝ) :
    minibatchMseLoss B Pmat z = (1 / (2 * (B : ℝ))) * (z ⬝ᵥ (Pmat *ᵥ z)) := rfl

/-- First-order Taylor linearization $\mathbf{f}(\boldsymbol{\theta}_0) +
\mathbf{J}(\boldsymbol{\theta} - \boldsymbol{\theta}_0)$ around $\boldsymbol{\theta}_0$. -/
@[expose] def linearizedModel {D P : ℕ} (f₀ : Fin D → ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    (θ₀ θ : Fin P → ℝ) : Fin D → ℝ :=
  f₀ + J *ᵥ (θ - θ₀)

@[simp]
theorem linearizedModel_apply {D P : ℕ} (f₀ : Fin D → ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    (θ₀ θ : Fin P → ℝ) :
    linearizedModel f₀ J θ₀ θ = f₀ + J *ᵥ (θ - θ₀) := rfl

/-- Empirical neural tangent kernel $\hat{\boldsymbol{\Theta}} =
\frac{1}{D}\mathbf{J}\mathbf{J}^\top$ associated with a $D \times P$ Jacobian matrix. -/
@[expose] noncomputable def empiricalNTK {D P : ℕ} (J : Matrix (Fin D) (Fin P) ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  (1 / (D : ℝ)) • (J * Jᵀ)

theorem empiricalNTK_def {D P : ℕ} (J : Matrix (Fin D) (Fin P) ℝ) :
    empiricalNTK J = (1 / (D : ℝ)) • (J * Jᵀ) := rfl

@[simp]
theorem empiricalNTK_apply {D P : ℕ} (J : Matrix (Fin D) (Fin P) ℝ) (i j : Fin D) :
    empiricalNTK J i j = (1 / (D : ℝ)) * (J * Jᵀ) i j := rfl

/-- Parameter trajectory $\boldsymbol{\theta}_t$ under minibatch SGD on a linearized model. -/
@[expose] noncomputable def linearSgdParamSeq {D P : ℕ} (η : ℝ) (B : ℕ)
    (f₀ yTr : Fin D → ℝ) (J : Matrix (Fin D) (Fin P) ℝ) (θ₀ : Fin P → ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (θInit : Fin P → ℝ) :
    ℕ → Ω → (Fin P → ℝ)
  | 0, _ => θInit
  | t + 1, ω =>
      let θt := linearSgdParamSeq η B f₀ yTr J θ₀ Pseq θInit t ω
      let zt := linearizedModel f₀ J θ₀ θt - yTr
      θt - (η / (B : ℝ)) • (Jᵀ *ᵥ (Pseq t ω *ᵥ zt))

@[simp]
theorem linearSgdParamSeq_zero {D P : ℕ} (η : ℝ) (B : ℕ)
    (f₀ yTr : Fin D → ℝ) (J : Matrix (Fin D) (Fin P) ℝ) (θ₀ : Fin P → ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (θInit : Fin P → ℝ) (ω : Ω) :
    linearSgdParamSeq η B f₀ yTr J θ₀ Pseq θInit 0 ω = θInit := rfl

@[simp]
theorem linearSgdParamSeq_succ {D P : ℕ} (η : ℝ) (B : ℕ)
    (f₀ yTr : Fin D → ℝ) (J : Matrix (Fin D) (Fin P) ℝ) (θ₀ : Fin P → ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (θInit : Fin P → ℝ) (t : ℕ) (ω : Ω) :
    linearSgdParamSeq η B f₀ yTr J θ₀ Pseq θInit (t + 1) ω =
      linearSgdParamSeq η B f₀ yTr J θ₀ Pseq θInit t ω -
        (η / (B : ℝ)) • (Jᵀ *ᵥ (Pseq t ω *ᵥ
          (linearizedModel f₀ J θ₀ (linearSgdParamSeq η B f₀ yTr J θ₀ Pseq θInit t ω) - yTr))) :=
  rfl

/-- Function-space residual trajectory $\mathbf{z}_t$ under linearized minibatch SGD. -/
@[expose] noncomputable def linearSgdResidualSeq {D P : ℕ} (η : ℝ) (B : ℕ)
    (J : Matrix (Fin D) (Fin P) ℝ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ : Fin D → ℝ) :
    ℕ → Ω → (Fin D → ℝ)
  | 0, _ => z₀
  | t + 1, ω =>
      let zt := linearSgdResidualSeq η B J Pseq z₀ t ω
      zt - (η / (B : ℝ)) • ((J * Jᵀ * Pseq t ω) *ᵥ zt)

@[simp]
theorem linearSgdResidualSeq_zero {D P : ℕ} (η : ℝ) (B : ℕ)
    (J : Matrix (Fin D) (Fin P) ℝ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ : Fin D → ℝ) (ω : Ω) :
    linearSgdResidualSeq η B J Pseq z₀ 0 ω = z₀ := rfl

@[simp]
theorem linearSgdResidualSeq_succ {D P : ℕ} (η : ℝ) (B : ℕ)
    (J : Matrix (Fin D) (Fin P) ℝ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ : Fin D → ℝ) (t : ℕ) (ω : Ω) :
    linearSgdResidualSeq η B J Pseq z₀ (t + 1) ω =
      linearSgdResidualSeq η B J Pseq z₀ t ω -
        (η / (B : ℝ)) • ((J * Jᵀ * Pseq t ω) *ᵥ linearSgdResidualSeq η B J Pseq z₀ t ω) := rfl

/-- Diagonal matrix retaining the diagonal entries of $\mathbf{M}$ and zeroing off-diagonals. -/
@[expose] def diagPart {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.diagonal (Matrix.diag M)

theorem diagPart_def {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) :
    diagPart M = Matrix.diagonal (Matrix.diag M) := rfl

/-- Linear operator $\mathbf{T}$ governing the one-step expectation of the residual second-moment
matrix under linearized SGD. -/
@[expose] noncomputable def covDynamicsOp {D : ℕ} (η : ℝ) (B : ℕ)
    (Θ covMat : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  covMat - η • (Θ * covMat + covMat * Θ) +
    (pairBatchFraction B D * (batchFraction B D)⁻¹ * η ^ 2) • (Θ * covMat * Θ) +
    (((batchFraction B D)⁻¹ - pairBatchFraction B D * (batchFraction B D)⁻¹) * η ^ 2) •
      (Θ * diagPart covMat * Θ)

theorem covDynamicsOp_def {D : ℕ} (η : ℝ) (B : ℕ)
    (Θ covMat : Matrix (Fin D) (Fin D) ℝ) :
    covDynamicsOp η B Θ covMat =
      covMat - η • (Θ * covMat + covMat * Θ) +
        (pairBatchFraction B D * (batchFraction B D)⁻¹ * η ^ 2) • (Θ * covMat * Θ) +
        (((batchFraction B D)⁻¹ - pairBatchFraction B D * (batchFraction B D)⁻¹) * η ^ 2) •
          (Θ * diagPart covMat * Θ) := rfl

/-- Noise-induced eigenmode coupling matrix $\mathbf{C}_{\beta\mu} =
\sum_{\alpha} V_{\alpha\beta}^2 V_{\alpha\mu}^2$ associated with $\mathbf{V}$. -/
@[expose] def modeCouplingMatrix {n : Type*} [Fintype n] (V : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun β μ ↦ ∑ α : n, (V α β) ^ 2 * (V α μ) ^ 2

theorem modeCouplingMatrix_def {n : Type*} [Fintype n] (V : Matrix n n ℝ) :
    modeCouplingMatrix V = Matrix.of fun β μ ↦ ∑ α : n, (V α β) ^ 2 * (V α μ) ^ 2 := rfl

@[simp]
theorem modeCouplingMatrix_apply {n : Type*} [Fintype n] (V : Matrix n n ℝ) (β μ : n) :
    modeCouplingMatrix V β μ = ∑ α : n, (V α β) ^ 2 * (V α μ) ^ 2 := rfl

/-- Deterministic diagonal evolution matrix $\mathbf{A}$ under without-replacement sampling. -/
@[expose] noncomputable def detDiagMatrix {D : ℕ} (η : ℝ) (B : ℕ)
    (Λ : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  (1 - η • Λ) ^ 2 + (pairBatchFraction B D * (batchFraction B D)⁻¹ - 1) • (η ^ 2 • Λ ^ 2)

theorem detDiagMatrix_def {D : ℕ} (η : ℝ) (B : ℕ) (Λ : Matrix (Fin D) (Fin D) ℝ) :
    detDiagMatrix η B Λ =
      (1 - η • Λ) ^ 2 +
        (pairBatchFraction B D * (batchFraction B D)⁻¹ - 1) • (η ^ 2 • Λ ^ 2) := rfl

/-- Stochastic diagonal coupling matrix $\mathbf{B}$ under without-replacement sampling. -/
@[expose] noncomputable def stochDiagMatrix {D : ℕ} (η : ℝ) (B : ℕ)
    (Λ C : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  (((batchFraction B D)⁻¹ - pairBatchFraction B D * (batchFraction B D)⁻¹) * η ^ 2) •
    (Λ * C * Λ)

theorem stochDiagMatrix_def {D : ℕ} (η : ℝ) (B : ℕ)
    (Λ C : Matrix (Fin D) (Fin D) ℝ) :
    stochDiagMatrix η B Λ C =
      (((batchFraction B D)⁻¹ - pairBatchFraction B D * (batchFraction B D)⁻¹) * η ^ 2) •
        (Λ * C * Λ) := rfl

/-- Deterministic diagonal evolution matrix $\mathbf{A}_{\mathrm{wr}} =
(\mathbf{I} - \eta\boldsymbol{\Lambda})^2$ in the with-replacement decomposition. -/
@[expose] def detDiagMatrixWR {n : Type*} [Fintype n] [DecidableEq n] (η : ℝ)
    (Λ : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 - η • Λ) ^ 2

theorem detDiagMatrixWR_def {n : Type*} [Fintype n] [DecidableEq n] (η : ℝ)
    (Λ : Matrix n n ℝ) :
    detDiagMatrixWR η Λ = (1 - η • Λ) ^ 2 := rfl

/-- Stochastic diagonal coupling matrix $\mathbf{B}_{\mathrm{wr}}$ in the with-replacement
decomposition. -/
@[expose] noncomputable def stochDiagMatrixWR {D : ℕ} (η : ℝ) (B : ℕ)
    (Λ C : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  (((batchFraction B D)⁻¹ - 1) * η ^ 2) • (Λ * C * Λ)

theorem stochDiagMatrixWR_def {D : ℕ} (η : ℝ) (B : ℕ)
    (Λ C : Matrix (Fin D) (Fin D) ℝ) :
    stochDiagMatrixWR η B Λ C =
      (((batchFraction B D)⁻¹ - 1) * η ^ 2) • (Λ * C * Λ) := rfl

/-- Normalized diagonal vector $\tilde{\mathbf{p}} = \boldsymbol{\Lambda}^+ \mathbf{p}$ via the
Moore-Penrose pseudoinverse. -/
@[expose] noncomputable def normalizedDiagVec {n : Type*} [Fintype n]
    (Λ : Matrix n n ℝ) (p : n → ℝ) : n → ℝ :=
  Λ.pinv *ᵥ p

@[simp]
theorem normalizedDiagVec_apply {n : Type*} [Fintype n]
    (Λ : Matrix n n ℝ) (p : n → ℝ) :
    normalizedDiagVec Λ p = Λ.pinv *ᵥ p := rfl

/-- Maximum real eigenvalue $\max\lambda[\mathbf{M}]$ of a finite-dimensional real square matrix,
delegating to `Matrix.realMaxEigenvalue`. -/
@[expose] noncomputable def maxEigenvalue {n : Type*} [Fintype n] (M : Matrix n n ℝ) : ℝ :=
  Matrix.realMaxEigenvalue M

theorem maxEigenvalue_eq_realMaxEigenvalue {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    maxEigenvalue M = Matrix.realMaxEigenvalue M := rfl

theorem maxEigenvalue_def {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    maxEigenvalue M = sSup {μ : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ M *ᵥ v = μ • v} :=
  Matrix.realMaxEigenvalue_def M

/-- Noise kernel norm $\mathcal{K} = \max\lambda[(\mathbf{I} - \mathbf{A})^{-1}\mathbf{B}]$. -/
@[expose] noncomputable def noiseKernelNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) : ℝ :=
  maxEigenvalue ((1 - A)⁻¹ * B)

theorem noiseKernelNorm_def {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) :
    noiseKernelNorm A B = maxEigenvalue ((1 - A)⁻¹ * B) := rfl

/-- High-dimensional isotropic approximation $\hat{\mathcal{K}}_{\mathrm{HD}}$ of the noise
kernel norm. -/
@[expose] noncomputable def noiseKernelNormHD {n : Type*} [Fintype n] (η : ℝ) (B : ℕ)
    (lam : n → ℝ) : ℝ :=
  (η / (B : ℝ)) * ∑ α : n, lam α / (2 - η * lam α)

@[simp]
theorem noiseKernelNormHD_apply {n : Type*} [Fintype n] (η : ℝ) (B : ℕ) (lam : n → ℝ) :
    noiseKernelNormHD η B lam = (η / (B : ℝ)) * ∑ α : n, lam α / (2 - η * lam α) := rfl

/-- Small-step NTK trace estimator $\hat{\mathcal{K}}_{\mathrm{tr}} =
\frac{\eta}{2B}\mathrm{tr}(\hat{\boldsymbol{\Theta}})$. -/
@[expose] noncomputable def noiseKernelNormTrace {n : Type*} [Fintype n]
    (η : ℝ) (B : ℕ) (Θ : Matrix n n ℝ) : ℝ :=
  (η / (2 * (B : ℝ))) * Θ.trace

@[simp]
theorem noiseKernelNormTrace_apply {n : Type*} [Fintype n]
    (η : ℝ) (B : ℕ) (Θ : Matrix n n ℝ) :
    noiseKernelNormTrace η B Θ = (η / (2 * (B : ℝ))) * Θ.trace := rfl

/-- Momentum-adjusted NTK trace estimator $\hat{\mathcal{K}}_{\mathrm{mom}} =
\frac{\eta}{2\alpha B}\mathrm{tr}(\hat{\boldsymbol{\Theta}})$ with damping $\alpha = 1 - \mu$. -/
@[expose] noncomputable def noiseKernelNormMomentum {n : Type*} [Fintype n]
    (η α : ℝ) (B : ℕ) (Θ : Matrix n n ℝ) : ℝ :=
  (η / (2 * α * (B : ℝ))) * Θ.trace

@[simp]
theorem noiseKernelNormMomentum_apply {n : Type*} [Fintype n]
    (η α : ℝ) (B : ℕ) (Θ : Matrix n n ℝ) :
    noiseKernelNormMomentum η α B Θ = (η / (2 * α * (B : ℝ))) * Θ.trace := rfl

end Papers.arxiv_2404_19261
