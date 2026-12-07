module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atish Agarwala, Jeffrey Pennington, "High
   dimensional analysis reveals conservative sharpening and a stochastic edge of stability",
   arXiv:2404.19261 (v2), https://arxiv.org/abs/2404.19261. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2404_19261.Defs

/-!
# Quadratic Model Definitions and Unfolding API

Complements `Papers.arxiv-2404.19261.Defs` with `@[simp]` lemmas for minibatch fractions and
projections together with the second-order quadratic regression model, exact `(z_t, J_t)` SGD
state updates, spectral estimators, discrete derivatives, and random ensemble predicates from
Section 3 and Appendix B.1 of `arXiv:2404.19261v2`.
-/

public section

namespace Papers.arxiv_2404_19261

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### Helper lemmas for minibatch fractions and diagonal projections -/

@[simp]
theorem batchFraction_self {D : ℕ} (hD : D ≠ 0) :
    batchFraction D D = 1 := by
  rw [batchFraction_def]
  exact div_self (Nat.cast_ne_zero.mpr hD)

@[simp]
theorem pairBatchFraction_one_left (D : ℕ) :
    pairBatchFraction 1 D = 0 := by
  simp [pairBatchFraction_def]

@[simp]
theorem pairBatchFraction_self {D : ℕ} (hD : 2 ≤ D) :
    pairBatchFraction D D = 1 := by
  rw [pairBatchFraction_def]
  have hlt : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hD)
  exact div_self (sub_ne_zero.mpr (ne_of_gt hlt))

@[simp]
theorem minibatchDiagMatrix_apply_same {D : ℕ} (S : Finset (Fin D)) (i : Fin D) :
    minibatchDiagMatrix S i i = if i ∈ S then 1 else 0 := by
  rw [minibatchDiagMatrix_eq_diagProjMatrix, ProbabilityTheory.diagProjMatrix_apply_same]

@[simp]
theorem minibatchDiagMatrix_apply_of_ne {D : ℕ} (S : Finset (Fin D)) {i j : Fin D} (h : i ≠ j) :
    minibatchDiagMatrix S i j = 0 := by
  rw [minibatchDiagMatrix_eq_diagProjMatrix, ProbabilityTheory.diagProjMatrix_apply_of_ne S h]

@[simp]
theorem minibatchDiagMatrix_transpose {D : ℕ} (S : Finset (Fin D)) :
    (minibatchDiagMatrix S)ᵀ = minibatchDiagMatrix S := by
  rw [minibatchDiagMatrix_eq_diagProjMatrix, ProbabilityTheory.diagProjMatrix_transpose]

@[simp]
theorem minibatchDiagMatrix_mul_self {D : ℕ} (S : Finset (Fin D)) :
    minibatchDiagMatrix S * minibatchDiagMatrix S = minibatchDiagMatrix S := by
  rw [minibatchDiagMatrix_eq_diagProjMatrix, ProbabilityTheory.diagProjMatrix_mul_self]

@[simp]
theorem minibatchDiagMatrix_univ (D : ℕ) :
    minibatchDiagMatrix (Finset.univ : Finset (Fin D)) = 1 := by
  rw [minibatchDiagMatrix_eq_diagProjMatrix, ProbabilityTheory.diagProjMatrix_univ]

@[simp]
theorem diagPart_apply_same {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) (i : n) :
    diagPart M i i = M i i := by
  simp [diagPart_def]

@[simp]
theorem diagPart_apply_of_ne {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) {i j : n}
    (h : i ≠ j) : diagPart M i j = 0 := by
  simp [diagPart_def, h]

/-! ### Quadratic regression model and conservative sharpening estimators -/

/-- Bilinear evaluation $\mathbf{Q}[\mathbf{u}, \mathbf{v}] \in \mathbb{R}^D$ of a
$D \times P \times P$ model curvature tensor $\mathbf{Q}$. -/
@[expose] def curvatureBilin {D P : ℕ} (Q : Fin D → Matrix (Fin P) (Fin P) ℝ)
    (u v : Fin P → ℝ) : Fin D → ℝ :=
  fun β ↦ u ⬝ᵥ (Q β *ᵥ v)

@[simp]
theorem curvatureBilin_apply {D P : ℕ} (Q : Fin D → Matrix (Fin P) (Fin P) ℝ)
    (u v : Fin P → ℝ) (β : Fin D) :
    curvatureBilin Q u v β = u ⬝ᵥ (Q β *ᵥ v) := rfl

/-- Partial contraction $\mathbf{Q}(\mathbf{u}, \cdot) \in \mathbb{R}^{D \times P}$ of a model
curvature tensor $\mathbf{Q}$ in its first parameter slot. -/
@[expose] def curvatureLeft {D P : ℕ} (Q : Fin D → Matrix (Fin P) (Fin P) ℝ)
    (u : Fin P → ℝ) : Matrix (Fin D) (Fin P) ℝ :=
  Matrix.of fun β j ↦ (u ᵥ* Q β) j

theorem curvatureLeft_def {D P : ℕ} (Q : Fin D → Matrix (Fin P) (Fin P) ℝ)
    (u : Fin P → ℝ) :
    curvatureLeft Q u = Matrix.of fun β j ↦ (u ᵥ* Q β) j := rfl

@[simp]
theorem curvatureLeft_apply {D P : ℕ} (Q : Fin D → Matrix (Fin P) (Fin P) ℝ)
    (u : Fin P → ℝ) (β : Fin D) (j : Fin P) :
    curvatureLeft Q u β j = (u ᵥ* Q β) j := rfl

/-- Tensor-product curvature decomposition $\mathbf{Q} = \sum_{\gamma} \mathbf{w}_\gamma \otimes
\mathbf{M}_\gamma$. -/
@[expose] def curvatureFromModes {D P r : ℕ} (w : Fin r → Fin D → ℝ)
    (M : Fin r → Matrix (Fin P) (Fin P) ℝ) : Fin D → Matrix (Fin P) (Fin P) ℝ :=
  fun β ↦ ∑ γ : Fin r, (w γ β) • M γ

@[simp]
theorem curvatureFromModes_apply {D P r : ℕ} (w : Fin r → Fin D → ℝ)
    (M : Fin r → Matrix (Fin P) (Fin P) ℝ) (β : Fin D) :
    curvatureFromModes w M β = ∑ γ : Fin r, (w γ β) • M γ := rfl

/-- Second-order quadratic regression model around $\boldsymbol{\theta}_0$. -/
@[expose] noncomputable def quadraticModel {D P : ℕ} (f₀ : Fin D → ℝ)
    (J₀ : Matrix (Fin D) (Fin P) ℝ) (Q : Fin D → Matrix (Fin P) (Fin P) ℝ)
    (θ₀ θ : Fin P → ℝ) : Fin D → ℝ :=
  f₀ + J₀ *ᵥ (θ - θ₀) + (1 / 2 : ℝ) • curvatureBilin Q (θ - θ₀) (θ - θ₀)

@[simp]
theorem quadraticModel_apply {D P : ℕ} (f₀ : Fin D → ℝ)
    (J₀ : Matrix (Fin D) (Fin P) ℝ) (Q : Fin D → Matrix (Fin P) (Fin P) ℝ)
    (θ₀ θ : Fin P → ℝ) :
    quadraticModel f₀ J₀ Q θ₀ θ =
      f₀ + J₀ *ᵥ (θ - θ₀) + (1 / 2 : ℝ) • curvatureBilin Q (θ - θ₀) (θ - θ₀) := rfl

/-- Instantaneous Jacobian $\mathbf{J}(\boldsymbol{\theta}) = \mathbf{J}_0 +
\mathbf{Q}(\boldsymbol{\theta} - \boldsymbol{\theta}_0, \cdot)$ of the quadratic regression model
when each slice $\mathbf{Q}_\beta$ is symmetric. -/
@[expose] def quadraticJacobian {D P : ℕ} (J₀ : Matrix (Fin D) (Fin P) ℝ)
    (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (θ₀ θ : Fin P → ℝ) :
    Matrix (Fin D) (Fin P) ℝ :=
  J₀ + curvatureLeft Q (θ - θ₀)

@[simp]
theorem quadraticJacobian_apply {D P : ℕ} (J₀ : Matrix (Fin D) (Fin P) ℝ)
    (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (θ₀ θ : Fin P → ℝ) :
    quadraticJacobian J₀ Q θ₀ θ = J₀ + curvatureLeft Q (θ - θ₀) := rfl

/-- Parameter trajectory $\boldsymbol{\theta}_t$ under minibatch SGD on the quadratic regression
model with MSE loss. -/
@[expose] noncomputable def quadSgdParamSeq {D P : ℕ} (η : ℝ) (B : ℕ)
    (f₀ yTr : Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ)
    (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (θ₀ : Fin P → ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (θInit : Fin P → ℝ) :
    ℕ → Ω → (Fin P → ℝ)
  | 0, _ => θInit
  | t + 1, ω =>
      let θt := quadSgdParamSeq η B f₀ yTr J₀ Q θ₀ Pseq θInit t ω
      let zt := quadraticModel f₀ J₀ Q θ₀ θt - yTr
      let Jt := quadraticJacobian J₀ Q θ₀ θt
      θt - (η / (B : ℝ)) • (Jtᵀ *ᵥ (Pseq t ω *ᵥ zt))

@[simp]
theorem quadSgdParamSeq_zero {D P : ℕ} (η : ℝ) (B : ℕ)
    (f₀ yTr : Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ)
    (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (θ₀ : Fin P → ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (θInit : Fin P → ℝ) (ω : Ω) :
    quadSgdParamSeq η B f₀ yTr J₀ Q θ₀ Pseq θInit 0 ω = θInit := rfl

@[simp]
theorem quadSgdParamSeq_succ {D P : ℕ} (η : ℝ) (B : ℕ)
    (f₀ yTr : Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ)
    (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (θ₀ : Fin P → ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (θInit : Fin P → ℝ)
    (t : ℕ) (ω : Ω) :
    quadSgdParamSeq η B f₀ yTr J₀ Q θ₀ Pseq θInit (t + 1) ω =
      let θt := quadSgdParamSeq η B f₀ yTr J₀ Q θ₀ Pseq θInit t ω
      θt - (η / (B : ℝ)) •
        ((quadraticJacobian J₀ Q θ₀ θt)ᵀ *ᵥ
          (Pseq t ω *ᵥ (quadraticModel f₀ J₀ Q θ₀ θt - yTr))) := rfl

/-- Closed function-and-Jacobian SGD state trajectory $(\mathbf{z}_t, \mathbf{J}_t)$ in the
quadratic regression model. -/
@[expose] noncomputable def quadSgdState {D P : ℕ} (η : ℝ) (B : ℕ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ)
    (Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ)
    (z₀ : Ω → Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ) :
    ℕ → Ω → (Fin D → ℝ) × Matrix (Fin D) (Fin P) ℝ
  | 0, ω => (z₀ ω, J₀)
  | t + 1, ω =>
      let st := quadSgdState η B Pseq Q z₀ J₀ t ω
      let zt := st.1
      let Jt := st.2
      let gt := Jtᵀ *ᵥ (Pseq t ω *ᵥ zt)
      (zt - (η / (B : ℝ)) • ((Jt * Jtᵀ * Pseq t ω) *ᵥ zt) +
          (η ^ 2 / (2 * (B : ℝ) ^ 2)) • curvatureBilin (Q ω) gt gt,
        Jt - (η / (B : ℝ)) • curvatureLeft (Q ω) gt)

@[simp]
theorem quadSgdState_zero {D P : ℕ} (η : ℝ) (B : ℕ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ)
    (Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ)
    (z₀ : Ω → Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ) (ω : Ω) :
    quadSgdState η B Pseq Q z₀ J₀ 0 ω = (z₀ ω, J₀) := rfl

@[simp]
theorem quadSgdState_succ {D P : ℕ} (η : ℝ) (B : ℕ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ)
    (Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ)
    (z₀ : Ω → Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ) (t : ℕ) (ω : Ω) :
    quadSgdState η B Pseq Q z₀ J₀ (t + 1) ω =
      let st := quadSgdState η B Pseq Q z₀ J₀ t ω
      let zt := st.1
      let Jt := st.2
      let gt := Jtᵀ *ᵥ (Pseq t ω *ᵥ zt)
      (zt - (η / (B : ℝ)) • ((Jt * Jtᵀ * Pseq t ω) *ᵥ zt) +
          (η ^ 2 / (2 * (B : ℝ) ^ 2)) • curvatureBilin (Q ω) gt gt,
        Jt - (η / (B : ℝ)) • curvatureLeft (Q ω) gt) := rfl

/-- Approximate singular value estimator $\hat{\sigma}_{\alpha, t} =
\mathbf{w}_\alpha^\top \mathbf{J}_t \mathbf{v}_\alpha$. -/
@[expose] def approxSingularValue {D P : ℕ} (w : Fin D → ℝ) (v : Fin P → ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) : ℝ :=
  w ⬝ᵥ (J *ᵥ v)

@[simp]
theorem approxSingularValue_apply {D P : ℕ} (w : Fin D → ℝ) (v : Fin P → ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) :
    approxSingularValue w v J = w ⬝ᵥ (J *ᵥ v) := rfl

/-- Approximate unnormalized NTK eigenvalue estimator
$\hat{\lambda}_{\alpha, t} =
\mathbf{w}_\alpha^\top \mathbf{J}_t \mathbf{J}_t^\top \mathbf{w}_\alpha$. -/
@[expose] def approxNtkEigenvalue {D P : ℕ} (w : Fin D → ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) : ℝ :=
  w ⬝ᵥ ((J * Jᵀ) *ᵥ w)

@[simp]
theorem approxNtkEigenvalue_apply {D P : ℕ} (w : Fin D → ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) :
    approxNtkEigenvalue w J = w ⬝ᵥ ((J * Jᵀ) *ᵥ w) := rfl

/-- Discrete first time difference $\Delta_1 x_t = x_{t+1} - x_t$. -/
@[expose] def discreteFirstDeriv (x : ℕ → ℝ) (t : ℕ) : ℝ :=
  x (t + 1) - x t

@[simp]
theorem discreteFirstDeriv_apply (x : ℕ → ℝ) (t : ℕ) :
    discreteFirstDeriv x t = x (t + 1) - x t := rfl

/-- Discrete second time difference $\Delta_2 x_t = x_{t+2} - 2 x_{t+1} + x_t$. -/
@[expose] def discreteSecondDeriv (x : ℕ → ℝ) (t : ℕ) : ℝ :=
  x (t + 2) - 2 * x (t + 1) + x t

@[simp]
theorem discreteSecondDeriv_apply (x : ℕ → ℝ) (t : ℕ) :
    discreteSecondDeriv x t = x (t + 2) - 2 * x (t + 1) + x t := rfl

/-- Orthonormal singular triple family $\{(\mathbf{w}_\gamma, \mathbf{v}_\gamma,
\sigma_\gamma)\}_{\gamma < r}$ of $\mathbf{J}_0 \in \mathbb{R}^{D \times P}$. -/
@[expose] def IsSingularTripleFamily {D P r : ℕ} (J₀ : Matrix (Fin D) (Fin P) ℝ)
    (w : Fin r → Fin D → ℝ) (v : Fin r → Fin P → ℝ) (σ : Fin r → ℝ) : Prop :=
  (∀ γ₁ γ₂ : Fin r, w γ₁ ⬝ᵥ w γ₂ = if γ₁ = γ₂ then 1 else 0) ∧
  (∀ γ₁ γ₂ : Fin r, v γ₁ ⬝ᵥ v γ₂ = if γ₁ = γ₂ then 1 else 0) ∧
  (∀ γ : Fin r, J₀ *ᵥ v γ = σ γ • w γ) ∧
  (∀ γ : Fin r, J₀ᵀ *ᵥ w γ = σ γ • v γ)

theorem isSingularTripleFamily_iff {D P r : ℕ} (J₀ : Matrix (Fin D) (Fin P) ℝ)
    (w : Fin r → Fin D → ℝ) (v : Fin r → Fin P → ℝ) (σ : Fin r → ℝ) :
    IsSingularTripleFamily J₀ w v σ ↔
      (∀ γ₁ γ₂ : Fin r, w γ₁ ⬝ᵥ w γ₂ = if γ₁ = γ₂ then 1 else 0) ∧
      (∀ γ₁ γ₂ : Fin r, v γ₁ ⬝ᵥ v γ₂ = if γ₁ = γ₂ then 1 else 0) ∧
      (∀ γ : Fin r, J₀ *ᵥ v γ = σ γ • w γ) ∧
      (∀ γ : Fin r, J₀ᵀ *ᵥ w γ = σ γ • v γ) := by rfl

/-- Random symmetric curvature matrix ensemble $\mathbf{M}_\gamma \in \mathbb{R}^{P \times P}$. -/
@[expose] def IsSymmetricCurvatureEnsemble {r P : ℕ} (σ : Fin r → ℝ) (V : ℝ → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : Fin r → Ω → Matrix (Fin P) (Fin P) ℝ) : Prop :=
  (∀ γ ω, (M γ ω).IsSymm) ∧
  (∀ γ i j, Measurable fun ω ↦ M γ ω i j) ∧
  (∀ γ i j, MemLp (fun ω ↦ M γ ω i j) 4 μ) ∧
  iIndepFun M μ ∧
  (∀ γ, iIndepFun (fun (p : {q : Fin P × Fin P // q.1 ≤ q.2}) ω ↦ M γ ω p.1.1 p.1.2) μ) ∧
  (∀ γ i j, (∫ ω, M γ ω i j ∂μ) = 0) ∧
  (∀ γ i j, (∫ ω, (M γ ω i j) ^ 2 ∂μ) = V (σ γ))

theorem isSymmetricCurvatureEnsemble_iff {r P : ℕ} (σ : Fin r → ℝ) (V : ℝ → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : Fin r → Ω → Matrix (Fin P) (Fin P) ℝ) :
    IsSymmetricCurvatureEnsemble σ V μ M ↔
      (∀ γ ω, (M γ ω).IsSymm) ∧
      (∀ γ i j, Measurable fun ω ↦ M γ ω i j) ∧
      (∀ γ i j, MemLp (fun ω ↦ M γ ω i j) 4 μ) ∧
      iIndepFun M μ ∧
      (∀ γ, iIndepFun (fun (p : {q : Fin P × Fin P // q.1 ≤ q.2}) ω ↦ M γ ω p.1.1 p.1.2) μ) ∧
      (∀ γ i j, (∫ ω, M γ ω i j ∂μ) = 0) ∧
      (∀ γ i j, (∫ ω, (M γ ω i j) ^ 2 ∂μ) = V (σ γ)) := by rfl

/-- Random initial residual vector $\mathbf{z}_0 \in \mathbb{R}^D$ with mutually independent
coordinates in $L^4(\mu)$, mean $0$, and variance $V_z$. -/
@[expose] def IsMeanZeroVarResidual {D : ℕ} (Vz : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (z₀ : Ω → Fin D → ℝ) : Prop :=
  (∀ β, Measurable fun ω ↦ z₀ ω β) ∧
  (∀ β, MemLp (fun ω ↦ z₀ ω β) 4 μ) ∧
  iIndepFun (fun β ω ↦ z₀ ω β) μ ∧
  (∀ β, (∫ ω, z₀ ω β ∂μ) = 0) ∧
  (∀ β, (∫ ω, (z₀ ω β) ^ 2 ∂μ) = Vz)

theorem isMeanZeroVarResidual_iff {D : ℕ} (Vz : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (z₀ : Ω → Fin D → ℝ) :
    IsMeanZeroVarResidual Vz μ z₀ ↔
      (∀ β, Measurable fun ω ↦ z₀ ω β) ∧
      (∀ β, MemLp (fun ω ↦ z₀ ω β) 4 μ) ∧
      iIndepFun (fun β ω ↦ z₀ ω β) μ ∧
      (∀ β, (∫ ω, z₀ ω β ∂μ) = 0) ∧
      (∀ β, (∫ ω, (z₀ ω β) ^ 2 ∂μ) = Vz) := by rfl

end Papers.arxiv_2404_19261
