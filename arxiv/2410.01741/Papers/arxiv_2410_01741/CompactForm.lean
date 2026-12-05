module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwei Wu, Xun Li, Qingxin Meng,
   "Discrete-Time LQ Stochastic Two-Person Nonzero-Sum Difference Games with Random
   Coefficients: Open-Loop Nash Equilibrium", arXiv:2410.01741,
   https://arxiv.org/abs/2410.01741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_01741/README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2410_01741.Defs

/-!
# Compact Block Representation and Affine-Ansatz Decoupling Identities

This module formalizes Appendix A (`eq:7.1`), Appendix B (`eq:7.2`), and the affine-ansatz
decoupling identities (`eq:4.30`, `eq:4.31`) of Yiwei Wu, Xun Li, and Qingxin Meng,
*Discrete-Time LQ Stochastic Two-Person Non-zero-Sum Difference Games with Random Coefficients:
Open-Loop Nash Equilibrium* (`arXiv:2410.01741`, compiled source
`Manuscript-Modified-Version20250620.tex`):

- **Appendix A (`eq:7.1`)**: compact block matrices and stacked vectors on `Fin n ⊕ Fin n`
  (modeling $\mathbb{R}^{2n}$) and `Fin m ⊕ Fin l` (modeling $\mathbb{R}^{m+l}$), together with
  block-action simplification lemmas and adaptedness / $L^\infty$ / $L^2$ regularity under
  Assumptions 2.1 and 2.2.
- **Appendix B (`eq:7.2`)**: compact Riccati operators `riccatiDelta`, `riccatiScriptL`,
  `riccatiUpsilon`, `riccatiGamma`, `riccatiTheta`, and `riccatiPhi`, the pointwise transpose
  identity `riccatiScriptL_transpose`, and adaptedness / $L^\infty$ / $L^2$ regularity.
- **Affine-ansatz decoupling (`eq:4.30`, `eq:4.31`)**: conditional-expectation pull-out identities
  under the affine relationship $Y_{k+1} = T_{k+1} x_{k+1} + \phi_{k+1}$, reducing the stacked
  adjoint right-hand side and stationarity left-hand side to the Appendix B Riccati operators.

## Main declarations

- `Papers.arxiv_2410_01741.lambda1`, `Papers.arxiv_2410_01741.lambda2`,
  `Papers.arxiv_2410_01741.lambda3`, `Papers.arxiv_2410_01741.lambda4`,
  `Papers.arxiv_2410_01741.lambda5`, `Papers.arxiv_2410_01741.lambda6`,
  `Papers.arxiv_2410_01741.lambda7`, `Papers.arxiv_2410_01741.tildeA`,
  `Papers.arxiv_2410_01741.tildeD`, `Papers.arxiv_2410_01741.vecLambda1`,
  `Papers.arxiv_2410_01741.vecLambda2`, `Papers.arxiv_2410_01741.termWeightMat`,
  `Papers.arxiv_2410_01741.termWeightVec`, `Papers.arxiv_2410_01741.stackId`
- `Papers.arxiv_2410_01741.stateStep_eq_compact`,
  `Papers.arxiv_2410_01741.stronglyMeasurable_sumElim_iff`,
  `Papers.arxiv_2410_01741.memLp_two_sumElim_iff`,
  `Papers.arxiv_2410_01741.condExp_sumElim_ae_eq`
- `Papers.arxiv_2410_01741.riccatiDelta`, `Papers.arxiv_2410_01741.riccatiScriptL`,
  `Papers.arxiv_2410_01741.riccatiScriptL_transpose`,
  `Papers.arxiv_2410_01741.riccatiUpsilon`, `Papers.arxiv_2410_01741.riccatiGamma`,
  `Papers.arxiv_2410_01741.riccatiTheta`, `Papers.arxiv_2410_01741.riccatiPhi`
- `Papers.arxiv_2410_01741.condExp_affine_ansatz_ae`,
  `Papers.arxiv_2410_01741.condExp_noise_smul_affine_ansatz_ae`,
  `Papers.arxiv_2410_01741.adjoint_rhs_affine_ansatz_ae`,
  `Papers.arxiv_2410_01741.stationarity_lhs_affine_ansatz_ae`,
  `Papers.arxiv_2410_01741.condExp_hamiltonian_core_ae`

## Source correspondence

- `Manuscript-Modified-Version20250620.tex`:
  - `\label{eq:7.1}`: `lambda1`–`lambda7`, `tildeA`, `tildeD`, `vecLambda1`, `vecLambda2`,
    `termWeightMat`, `termWeightVec`, `stackId`.
  - `\label{eq:7.2}`: `riccatiDelta`, `riccatiScriptL`, `riccatiUpsilon`, `riccatiGamma`,
    `riccatiTheta`, `riccatiPhi`.
  - `\label{eq:4.30}`: `adjoint_rhs_affine_ansatz_ae`.
  - `\label{eq:4.31}`: `stationarity_lhs_affine_ansatz_ae`.

## Formalization Notes

In Appendix B (`eq:7.2`), the display formula for $\mathscr{L}(T_{k+1})$ omits transposes on the
$2n \times n$ conditional-expectation blocks $\mathbb{E}[T_{k+1} \mid \mathcal{F}_{k-1}]$,
$\mathbb{E}[T_{k+1}\omega_k \mid \mathcal{F}_{k-1}]$, and
$\mathbb{E}[T_{k+1}\omega_k^2 \mid \mathcal{F}_{k-1}]$, which must be $n \times 2n$ to multiply
$\Lambda_k^{2\top}, \Lambda_k^{4\top} \in \mathbb{R}^{(m+l) \times n}$ on the left and
$\tilde{A}_k, \tilde{D}_k \in \mathbb{R}^{2n \times 2n}$ on the right and yield
$\mathscr{L}^\top(T_{k+1})$ in (`eq:4.30`); `riccatiScriptL` incorporates these transposes.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2410_01741

/-! ### Section 1: Appendix A compact block matrices and vectors (`eq:7.1`) -/

section AppendixADefs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m l : ℕ}

/-- Compact block matrix $\Lambda^1_k = \mathrm{diag}(B_k, C_k)$. -/
def lambda1 (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    Matrix (Fin n ⊕ Fin n) (Fin m ⊕ Fin l) ℝ :=
  Matrix.fromBlocks (G.B k ω) 0 0 (G.C k ω)

/-- Definitional unfolding of `lambda1`. -/
theorem lambda1_def (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    lambda1 G k ω = Matrix.fromBlocks (G.B k ω) 0 0 (G.C k ω) := by rfl

/-- Compact block matrix $\Lambda^2_k = (B_k \;\; C_k)$. -/
def lambda2 (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    Matrix (Fin n) (Fin m ⊕ Fin l) ℝ :=
  Matrix.of fun i ↦ Sum.elim (G.B k ω i) (G.C k ω i)

/-- Definitional unfolding of `lambda2`. -/
theorem lambda2_def (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    lambda2 G k ω = Matrix.of fun i ↦ Sum.elim (G.B k ω i) (G.C k ω i) := by rfl

/-- Compact block matrix $\Lambda^3_k = \mathrm{diag}(E_k, F_k)$. -/
def lambda3 (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    Matrix (Fin n ⊕ Fin n) (Fin m ⊕ Fin l) ℝ :=
  Matrix.fromBlocks (G.E k ω) 0 0 (G.F k ω)

/-- Definitional unfolding of `lambda3`. -/
theorem lambda3_def (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    lambda3 G k ω = Matrix.fromBlocks (G.E k ω) 0 0 (G.F k ω) := by rfl

/-- Compact block matrix $\Lambda^4_k = (E_k \;\; F_k)$. -/
def lambda4 (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    Matrix (Fin n) (Fin m ⊕ Fin l) ℝ :=
  Matrix.of fun i ↦ Sum.elim (G.E k ω i) (G.F k ω i)

/-- Definitional unfolding of `lambda4`. -/
theorem lambda4_def (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    lambda4 G k ω = Matrix.of fun i ↦ Sum.elim (G.E k ω i) (G.F k ω i) := by rfl

/-- Compact stacked state weight matrix $\Lambda^5_k = \binom{Q_k}{P_k}$. -/
def lambda5 (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
  Matrix.of (Sum.elim (G.Q k ω) (G.P k ω))

/-- Definitional unfolding of `lambda5`. -/
theorem lambda5_def (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    lambda5 G k ω = Matrix.of (Sum.elim (G.Q k ω) (G.P k ω)) := by rfl

/-- Compact block cross weight matrix $\Lambda^6_k = \mathrm{diag}(L_k, M_k)$. -/
def lambda6 (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    Matrix (Fin m ⊕ Fin l) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (G.L k ω) 0 0 (G.M k ω)

/-- Definitional unfolding of `lambda6`. -/
theorem lambda6_def (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    lambda6 G k ω = Matrix.fromBlocks (G.L k ω) 0 0 (G.M k ω) := by rfl

/-- Compact block control weight matrix $\Lambda^7_k = \mathrm{diag}(R_k, S_k)$. -/
def lambda7 (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    Matrix (Fin m ⊕ Fin l) (Fin m ⊕ Fin l) ℝ :=
  Matrix.fromBlocks (G.R k ω) 0 0 (G.S k ω)

/-- Definitional unfolding of `lambda7`. -/
theorem lambda7_def (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    lambda7 G k ω = Matrix.fromBlocks (G.R k ω) 0 0 (G.S k ω) := by rfl

/-- Compact block drift state matrix $\tilde{A}_k = \mathrm{diag}(A_k, A_k)$. -/
def tildeA (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (G.A k ω) 0 0 (G.A k ω)

/-- Definitional unfolding of `tildeA`. -/
theorem tildeA_def (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    tildeA G k ω = Matrix.fromBlocks (G.A k ω) 0 0 (G.A k ω) := by rfl

/-- Compact block diffusion state matrix $\tilde{D}_k = \mathrm{diag}(D_k, D_k)$. -/
def tildeD (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (G.D k ω) 0 0 (G.D k ω)

/-- Definitional unfolding of `tildeD`. -/
theorem tildeD_def (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    tildeD G k ω = Matrix.fromBlocks (G.D k ω) 0 0 (G.D k ω) := by rfl

/-- Compact stacked linear state weight $\lambda^1_k = \binom{q_k}{p_k}$. -/
def vecLambda1 (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (G.q k ω) (G.p k ω)

/-- Definitional unfolding of `vecLambda1`. -/
theorem vecLambda1_def (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    vecLambda1 G k ω = Sum.elim (G.q k ω) (G.p k ω) := by rfl

/-- Compact stacked linear control weight $\lambda^2_k = \binom{\rho_k}{\theta_k}$. -/
def vecLambda2 (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) : Fin m ⊕ Fin l → ℝ :=
  Sum.elim (G.ρ k ω) (G.θ k ω)

/-- Definitional unfolding of `vecLambda2`. -/
theorem vecLambda2_def (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω) :
    vecLambda2 G k ω = Sum.elim (G.ρ k ω) (G.θ k ω) := by rfl

/-- Compact stacked terminal weight matrix $G = \binom{G_N}{H_N}$. -/
def termWeightMat (G : LinearQuadraticGame Ω mΩ N n m l) (ω : Ω) :
    Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
  Matrix.of (Sum.elim (G.G_N ω) (G.H_N ω))

/-- Definitional unfolding of `termWeightMat`. -/
theorem termWeightMat_def (G : LinearQuadraticGame Ω mΩ N n m l) (ω : Ω) :
    termWeightMat G ω = Matrix.of (Sum.elim (G.G_N ω) (G.H_N ω)) := by rfl

/-- Compact stacked terminal linear weight $g = \binom{g_N}{h_N}$. -/
def termWeightVec (G : LinearQuadraticGame Ω mΩ N n m l) (ω : Ω) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (G.g_N ω) (G.h_N ω)

/-- Definitional unfolding of `termWeightVec`. -/
theorem termWeightVec_def (G : LinearQuadraticGame Ω mΩ N n m l) (ω : Ω) :
    termWeightVec G ω = Sum.elim (G.g_N ω) (G.h_N ω) := by rfl

/-- Stacked identity matrix $\boldsymbol{I}_n = \binom{I_n}{I_n}$. -/
def stackId (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
  Matrix.of (Sum.elim (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Definitional unfolding of `stackId`. -/
theorem stackId_def (n : ℕ) :
    stackId n =
      Matrix.of (Sum.elim (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rfl

/-! #### Block-action simplification lemmas -/

variable (G : LinearQuadraticGame Ω mΩ N n m l)

@[simp]
theorem vecLambda1_inl (k : Fin N) (ω : Ω) (i : Fin n) :
    vecLambda1 G k ω (Sum.inl i) = G.q k ω i := by rfl

@[simp]
theorem vecLambda1_inr (k : Fin N) (ω : Ω) (i : Fin n) :
    vecLambda1 G k ω (Sum.inr i) = G.p k ω i := by rfl

@[simp]
theorem vecLambda2_inl (k : Fin N) (ω : Ω) (i : Fin m) :
    vecLambda2 G k ω (Sum.inl i) = G.ρ k ω i := by rfl

@[simp]
theorem vecLambda2_inr (k : Fin N) (ω : Ω) (i : Fin l) :
    vecLambda2 G k ω (Sum.inr i) = G.θ k ω i := by rfl

@[simp]
theorem termWeightVec_inl (ω : Ω) (i : Fin n) :
    termWeightVec G ω (Sum.inl i) = G.g_N ω i := by rfl

@[simp]
theorem termWeightVec_inr (ω : Ω) (i : Fin n) :
    termWeightVec G ω (Sum.inr i) = G.h_N ω i := by rfl

@[simp]
theorem stackId_mulVec (x : Fin n → ℝ) : stackId n *ᵥ x = Sum.elim x x := by
  ext i
  cases i <;> simp [stackId_def, Matrix.mulVec, dotProduct, Sum.elim, Matrix.one_apply]

@[simp]
theorem lambda1_mulVec_elim (k : Fin N) (ω : Ω) (u : Fin m → ℝ) (v : Fin l → ℝ) :
    lambda1 G k ω *ᵥ Sum.elim u v = Sum.elim (G.B k ω *ᵥ u) (G.C k ω *ᵥ v) := by
  rw [lambda1_def, Matrix.fromBlocks_mulVec]; simp

@[simp]
theorem lambda1_transpose_mulVec_elim (k : Fin N) (ω : Ω) (y₁ y₂ : Fin n → ℝ) :
    (lambda1 G k ω)ᵀ *ᵥ Sum.elim y₁ y₂ = Sum.elim ((G.B k ω)ᵀ *ᵥ y₁) ((G.C k ω)ᵀ *ᵥ y₂) := by
  rw [lambda1_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]; simp

@[simp]
theorem lambda2_mulVec_elim (k : Fin N) (ω : Ω) (u : Fin m → ℝ) (v : Fin l → ℝ) :
    lambda2 G k ω *ᵥ Sum.elim u v = G.B k ω *ᵥ u + G.C k ω *ᵥ v := by
  ext i; simp [lambda2_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

@[simp]
theorem lambda3_mulVec_elim (k : Fin N) (ω : Ω) (u : Fin m → ℝ) (v : Fin l → ℝ) :
    lambda3 G k ω *ᵥ Sum.elim u v = Sum.elim (G.E k ω *ᵥ u) (G.F k ω *ᵥ v) := by
  rw [lambda3_def, Matrix.fromBlocks_mulVec]; simp

@[simp]
theorem lambda3_transpose_mulVec_elim (k : Fin N) (ω : Ω) (y₁ y₂ : Fin n → ℝ) :
    (lambda3 G k ω)ᵀ *ᵥ Sum.elim y₁ y₂ = Sum.elim ((G.E k ω)ᵀ *ᵥ y₁) ((G.F k ω)ᵀ *ᵥ y₂) := by
  rw [lambda3_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]; simp

@[simp]
theorem lambda4_mulVec_elim (k : Fin N) (ω : Ω) (u : Fin m → ℝ) (v : Fin l → ℝ) :
    lambda4 G k ω *ᵥ Sum.elim u v = G.E k ω *ᵥ u + G.F k ω *ᵥ v := by
  ext i; simp [lambda4_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

@[simp]
theorem lambda5_mulVec (k : Fin N) (ω : Ω) (x : Fin n → ℝ) :
    lambda5 G k ω *ᵥ x = Sum.elim (G.Q k ω *ᵥ x) (G.P k ω *ᵥ x) := by
  ext i; cases i <;> simp [lambda5_def, Matrix.mulVec, dotProduct, Sum.elim]

@[simp]
theorem lambda6_mulVec_elim (k : Fin N) (ω : Ω) (x₁ x₂ : Fin n → ℝ) :
    lambda6 G k ω *ᵥ Sum.elim x₁ x₂ = Sum.elim (G.L k ω *ᵥ x₁) (G.M k ω *ᵥ x₂) := by
  rw [lambda6_def, Matrix.fromBlocks_mulVec]; simp

@[simp]
theorem lambda6_transpose_mulVec_elim (k : Fin N) (ω : Ω) (u : Fin m → ℝ) (v : Fin l → ℝ) :
    (lambda6 G k ω)ᵀ *ᵥ Sum.elim u v = Sum.elim ((G.L k ω)ᵀ *ᵥ u) ((G.M k ω)ᵀ *ᵥ v) := by
  rw [lambda6_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]; simp

@[simp]
theorem lambda6_mul_stackId_mulVec (k : Fin N) (ω : Ω) (x : Fin n → ℝ) :
    (lambda6 G k ω * stackId n) *ᵥ x = Sum.elim (G.L k ω *ᵥ x) (G.M k ω *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, stackId_mulVec, lambda6_mulVec_elim]

@[simp]
theorem lambda7_mulVec_elim (k : Fin N) (ω : Ω) (u : Fin m → ℝ) (v : Fin l → ℝ) :
    lambda7 G k ω *ᵥ Sum.elim u v = Sum.elim (G.R k ω *ᵥ u) (G.S k ω *ᵥ v) := by
  rw [lambda7_def, Matrix.fromBlocks_mulVec]; simp

@[simp]
theorem tildeA_mulVec_elim (k : Fin N) (ω : Ω) (y₁ y₂ : Fin n → ℝ) :
    tildeA G k ω *ᵥ Sum.elim y₁ y₂ = Sum.elim (G.A k ω *ᵥ y₁) (G.A k ω *ᵥ y₂) := by
  rw [tildeA_def, Matrix.fromBlocks_mulVec]; simp

@[simp]
theorem tildeA_transpose_mulVec_elim (k : Fin N) (ω : Ω) (y₁ y₂ : Fin n → ℝ) :
    (tildeA G k ω)ᵀ *ᵥ Sum.elim y₁ y₂ = Sum.elim ((G.A k ω)ᵀ *ᵥ y₁) ((G.A k ω)ᵀ *ᵥ y₂) := by
  rw [tildeA_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]; simp

@[simp]
theorem tildeD_mulVec_elim (k : Fin N) (ω : Ω) (y₁ y₂ : Fin n → ℝ) :
    tildeD G k ω *ᵥ Sum.elim y₁ y₂ = Sum.elim (G.D k ω *ᵥ y₁) (G.D k ω *ᵥ y₂) := by
  rw [tildeD_def, Matrix.fromBlocks_mulVec]; simp

@[simp]
theorem tildeD_transpose_mulVec_elim (k : Fin N) (ω : Ω) (y₁ y₂ : Fin n → ℝ) :
    (tildeD G k ω)ᵀ *ᵥ Sum.elim y₁ y₂ = Sum.elim ((G.D k ω)ᵀ *ᵥ y₁) ((G.D k ω)ᵀ *ᵥ y₂) := by
  rw [tildeD_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]; simp

@[simp]
theorem termWeightMat_mulVec (ω : Ω) (x : Fin n → ℝ) :
    termWeightMat G ω *ᵥ x = Sum.elim (G.G_N ω *ᵥ x) (G.H_N ω *ᵥ x) := by
  ext i; cases i <;> simp [termWeightMat_def, Matrix.mulVec, dotProduct, Sum.elim]

/-- Compact block rewriting of the one-step controlled state transition. -/
theorem stateStep_eq_compact (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (k : Fin N) (x : Ω → (Fin n → ℝ)) (ω : Ω) :
    stateStep G u v k x ω =
      G.A k ω *ᵥ x ω + lambda2 G k ω *ᵥ Sum.elim (u k ω) (v k ω) + G.b k ω +
        G.noise k ω •
          (G.D k ω *ᵥ x ω + lambda4 G k ω *ᵥ Sum.elim (u k ω) (v k ω) + G.σ k ω) := by
  rw [stateStep_def, lambda2_mulVec_elim, lambda4_mulVec_elim]
  simp only [add_assoc]

end AppendixADefs

/-! ### Section 2: Stacked-vector calculus and Appendix A regularity -/

section AppendixARegularity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m l : ℕ}
variable {μ : Measure Ω} {G : LinearQuadraticGame Ω mΩ N n m l}

/-- Coordinatewise characterization of strong measurability for stacked vectors `Sum.elim f g`. -/
theorem stronglyMeasurable_sumElim_iff {α β : Type*} [Finite α] [Finite β]
    {m0 : MeasurableSpace Ω} {f : Ω → α → ℝ} {g : Ω → β → ℝ} :
    StronglyMeasurable[m0] (fun ω ↦ Sum.elim (f ω) (g ω)) ↔
      StronglyMeasurable[m0] f ∧ StronglyMeasurable[m0] g := by
  rw [stronglyMeasurable_pi_iff, stronglyMeasurable_pi_iff, stronglyMeasurable_pi_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ h (Sum.inl i), fun j ↦ h (Sum.inr j)⟩,
    fun ⟨hf, hg⟩ k ↦ Sum.casesOn k hf hg⟩

/-- Coordinatewise characterization of `L²(μ)` membership for stacked vectors `Sum.elim f g`. -/
theorem memLp_two_sumElim_iff {α β : Type*} [Fintype α] [Fintype β]
    {f : Ω → α → ℝ} {g : Ω → β → ℝ} :
    MemLp (fun ω ↦ Sum.elim (f ω) (g ω)) 2 μ ↔ MemLp f 2 μ ∧ MemLp g 2 μ := by
  rw [memLp_pi_iff, memLp_pi_iff, memLp_pi_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ h (Sum.inl i), fun j ↦ h (Sum.inr j)⟩,
    fun ⟨hf, hg⟩ k ↦ Sum.casesOn k hf hg⟩

/-- Conditional expectation commutes almost everywhere with vertical vector stacking `Sum.elim`. -/
theorem condExp_sumElim_ae_eq {α β : Type*} [Fintype α] [Fintype β] {m0 : MeasurableSpace Ω}
    {f : Ω → α → ℝ} {g : Ω → β → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    μ[fun ω ↦ Sum.elim (f ω) (g ω) | m0] =ᵐ[μ] fun ω ↦ Sum.elim (μ[f | m0] ω) (μ[g | m0] ω) := by
  have hfg : Integrable (fun ω ↦ Sum.elim (f ω) (g ω)) μ :=
    integrable_pi_iff.mpr fun k ↦ Sum.casesOn k (integrable_pi_iff.mp hf) (integrable_pi_iff.mp hg)
  have hcoord : ∀ k : α ⊕ β,
      (fun ω ↦ (μ[fun ω' ↦ Sum.elim (f ω') (g ω') | m0] ω) k) =ᵐ[μ]
        fun ω ↦ Sum.elim (μ[f | m0] ω) (μ[g | m0] ω) k := by
    rintro (i | j)
    · exact ((ContinuousLinearMap.proj (R := ℝ) (Sum.inl i)).comp_condExp_comm hfg).trans
        ((ContinuousLinearMap.proj (R := ℝ) i).comp_condExp_comm hf).symm
    · exact ((ContinuousLinearMap.proj (R := ℝ) (Sum.inr j)).comp_condExp_comm hfg).trans
        ((ContinuousLinearMap.proj (R := ℝ) j).comp_condExp_comm hg).symm
  filter_upwards [Filter.eventually_all.mpr hcoord] with ω hω
  exact funext hω

private theorem stronglyMeasurable_fromBlocks {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂] {m0 : MeasurableSpace Ω}
    {A : Ω → Matrix ι₁ κ₁ ℝ} {B : Ω → Matrix ι₁ κ₂ ℝ}
    {C : Ω → Matrix ι₂ κ₁ ℝ} {D : Ω → Matrix ι₂ κ₂ ℝ}
    (hA : StronglyMeasurable[m0] A) (hB : StronglyMeasurable[m0] B)
    (hC : StronglyMeasurable[m0] C) (hD : StronglyMeasurable[m0] D) :
    StronglyMeasurable[m0] (fun ω ↦ Matrix.fromBlocks (A ω) (B ω) (C ω) (D ω)) := by
  rw [stronglyMeasurable_matrix_iff]
  rintro (i | i) (j | j)
  · exact (stronglyMeasurable_matrix_iff.mp hA) i j
  · exact (stronglyMeasurable_matrix_iff.mp hB) i j
  · exact (stronglyMeasurable_matrix_iff.mp hC) i j
  · exact (stronglyMeasurable_matrix_iff.mp hD) i j

private theorem memLp_top_fromBlocks {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    {A : Ω → Matrix ι₁ κ₁ ℝ} {B : Ω → Matrix ι₁ κ₂ ℝ}
    {C : Ω → Matrix ι₂ κ₁ ℝ} {D : Ω → Matrix ι₂ κ₂ ℝ}
    (hA : MemLp A ∞ μ) (hB : MemLp B ∞ μ) (hC : MemLp C ∞ μ) (hD : MemLp D ∞ μ) :
    MemLp (fun ω ↦ Matrix.fromBlocks (A ω) (B ω) (C ω) (D ω)) ∞ μ := by
  rw [memLp_matrix_iff]
  rintro (i | i) (j | j)
  · exact (memLp_matrix_iff.mp hA) i j
  · exact (memLp_matrix_iff.mp hB) i j
  · exact (memLp_matrix_iff.mp hC) i j
  · exact (memLp_matrix_iff.mp hD) i j

private theorem stronglyMeasurable_of_sumElim_rows {ι₁ ι₂ κ : Type*}
    [Finite ι₁] [Finite ι₂] [Finite κ] {m0 : MeasurableSpace Ω}
    {A : Ω → Matrix ι₁ κ ℝ} {B : Ω → Matrix ι₂ κ ℝ}
    (hA : StronglyMeasurable[m0] A) (hB : StronglyMeasurable[m0] B) :
    StronglyMeasurable[m0] (fun ω ↦ Matrix.of (Sum.elim (A ω) (B ω))) := by
  rw [stronglyMeasurable_matrix_iff]
  rintro (i | i) j
  · exact (stronglyMeasurable_matrix_iff.mp hA) i j
  · exact (stronglyMeasurable_matrix_iff.mp hB) i j

private theorem memLp_top_of_sumElim_rows {ι₁ ι₂ κ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    {A : Ω → Matrix ι₁ κ ℝ} {B : Ω → Matrix ι₂ κ ℝ}
    (hA : MemLp A ∞ μ) (hB : MemLp B ∞ μ) :
    MemLp (fun ω ↦ Matrix.of (Sum.elim (A ω) (B ω))) ∞ μ := by
  rw [memLp_matrix_iff]
  rintro (i | i) j
  · exact (memLp_matrix_iff.mp hA) i j
  · exact (memLp_matrix_iff.mp hB) i j

private theorem stronglyMeasurable_of_sumElim_cols {ι κ₁ κ₂ : Type*}
    [Finite ι] [Finite κ₁] [Finite κ₂] {m0 : MeasurableSpace Ω}
    {A : Ω → Matrix ι κ₁ ℝ} {B : Ω → Matrix ι κ₂ ℝ}
    (hA : StronglyMeasurable[m0] A) (hB : StronglyMeasurable[m0] B) :
    StronglyMeasurable[m0] (fun ω ↦ Matrix.of fun i ↦ Sum.elim (A ω i) (B ω i)) := by
  rw [stronglyMeasurable_matrix_iff]
  rintro i (j | j)
  · exact (stronglyMeasurable_matrix_iff.mp hA) i j
  · exact (stronglyMeasurable_matrix_iff.mp hB) i j

private theorem memLp_top_of_sumElim_cols {ι κ₁ κ₂ : Type*}
    [Fintype ι] [Fintype κ₁] [Fintype κ₂]
    {A : Ω → Matrix ι κ₁ ℝ} {B : Ω → Matrix ι κ₂ ℝ}
    (hA : MemLp A ∞ μ) (hB : MemLp B ∞ μ) :
    MemLp (fun ω ↦ Matrix.of fun i ↦ Sum.elim (A ω i) (B ω i)) ∞ μ := by
  rw [memLp_matrix_iff]
  rintro i (j | j)
  · exact (memLp_matrix_iff.mp hA) i j
  · exact (memLp_matrix_iff.mp hB) i j

private theorem stronglyMeasurable_transpose {ι κ : Type*} [Finite ι] [Finite κ]
    {m0 : MeasurableSpace Ω} {A : Ω → Matrix ι κ ℝ} (hA : StronglyMeasurable[m0] A) :
    StronglyMeasurable[m0] (fun ω ↦ (A ω)ᵀ) :=
  stronglyMeasurable_matrix_iff.mpr fun j i ↦ (stronglyMeasurable_matrix_iff.mp hA) i j

private theorem stronglyMeasurable_matrixMul {ι κ ρ : Type*} [Finite ι] [Fintype κ] [Finite ρ]
    {m0 : MeasurableSpace Ω} {A : Ω → Matrix ι κ ℝ} {B : Ω → Matrix κ ρ ℝ}
    (hA : StronglyMeasurable[m0] A) (hB : StronglyMeasurable[m0] B) :
    StronglyMeasurable[m0] (fun ω ↦ A ω * B ω) := by
  rw [stronglyMeasurable_matrix_iff]
  intro i r
  have heq : (fun ω ↦ (A ω * B ω) i r) = fun ω ↦ ∑ j : κ, A ω i j * B ω j r := by
    ext ω; simp [Matrix.mul_apply]
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    ((stronglyMeasurable_matrix_iff.mp hA) i j).mul ((stronglyMeasurable_matrix_iff.mp hB) j r)

private theorem stronglyMeasurable_mulVec {ι κ : Type*} [Finite ι] [Fintype κ]
    {m0 : MeasurableSpace Ω} {A : Ω → Matrix ι κ ℝ} {x : Ω → κ → ℝ}
    (hA : StronglyMeasurable[m0] A) (hx : StronglyMeasurable[m0] x) :
    StronglyMeasurable[m0] (fun ω ↦ A ω *ᵥ x ω) := by
  rw [stronglyMeasurable_pi_iff]
  intro i
  have heq : (fun ω ↦ (A ω *ᵥ x ω) i) = fun ω ↦ ∑ j : κ, A ω i j * x ω j := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    ((stronglyMeasurable_matrix_iff.mp hA) i j).mul ((stronglyMeasurable_pi_iff.mp hx) j)

private theorem integrable_mulVec_of_memLp_top_integrable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Ω → Matrix ι κ ℝ} {x : Ω → κ → ℝ} (hA : MemLp A ∞ μ) (hx : Integrable x μ) :
    Integrable (fun ω ↦ A ω *ᵥ x ω) μ := by
  rw [integrable_pi_iff]
  intro i
  have heq : (fun ω ↦ (A ω *ᵥ x ω) i) = fun ω ↦ ∑ j : κ, A ω i j * x ω j := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    memLp_one_iff_integrable.mp
      (((memLp_matrix_iff.mp hA) i j).mul
        (memLp_one_iff_integrable.mpr ((integrable_pi_iff.mp hx) j)))

/-- Strong measurability of `lambda1 G k` with respect to `ℱ_{k-1}`. -/
theorem stronglyMeasurable_lambda1 (h21 : AdmissibleStateCoeffs μ G) (k : Fin N) :
    StronglyMeasurable[G.filtration k.castSucc] (lambda1 G k) := by
  have ⟨_, _, hB, _, hC, _, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  exact stronglyMeasurable_fromBlocks hB.1 stronglyMeasurable_const stronglyMeasurable_const hC.1

/-- `L∞(μ)` regularity of `lambda1 G k` under `AdmissibleStateCoeffs`. -/
theorem memLp_top_lambda1 (h21 : AdmissibleStateCoeffs μ G) (k : Fin N) :
    MemLp (lambda1 G k) ∞ μ := by
  have ⟨_, _, hB, _, hC, _, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  exact memLp_top_fromBlocks hB.2 MemLp.zero MemLp.zero hC.2

/-- Strong measurability of `lambda2 G k` with respect to `ℱ_{k-1}`. -/
theorem stronglyMeasurable_lambda2 (h21 : AdmissibleStateCoeffs μ G) (k : Fin N) :
    StronglyMeasurable[G.filtration k.castSucc] (lambda2 G k) := by
  have ⟨_, _, hB, _, hC, _, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  exact stronglyMeasurable_of_sumElim_cols hB.1 hC.1

/-- `L∞(μ)` regularity of `lambda2 G k` under `AdmissibleStateCoeffs`. -/
theorem memLp_top_lambda2 (h21 : AdmissibleStateCoeffs μ G) (k : Fin N) :
    MemLp (lambda2 G k) ∞ μ := by
  have ⟨_, _, hB, _, hC, _, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  exact memLp_top_of_sumElim_cols hB.2 hC.2

/-- Strong measurability of `lambda3 G k` with respect to `ℱ_{k-1}`. -/
theorem stronglyMeasurable_lambda3 (h21 : AdmissibleStateCoeffs μ G) (k : Fin N) :
    StronglyMeasurable[G.filtration k.castSucc] (lambda3 G k) := by
  have ⟨_, _, _, hE, _, hF, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  exact stronglyMeasurable_fromBlocks hE.1 stronglyMeasurable_const stronglyMeasurable_const hF.1

/-- `L∞(μ)` regularity of `lambda3 G k` under `AdmissibleStateCoeffs`. -/
theorem memLp_top_lambda3 (h21 : AdmissibleStateCoeffs μ G) (k : Fin N) :
    MemLp (lambda3 G k) ∞ μ := by
  have ⟨_, _, _, hE, _, hF, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  exact memLp_top_fromBlocks hE.2 MemLp.zero MemLp.zero hF.2

/-- Strong measurability of `lambda4 G k` with respect to `ℱ_{k-1}`. -/
theorem stronglyMeasurable_lambda4 (h21 : AdmissibleStateCoeffs μ G) (k : Fin N) :
    StronglyMeasurable[G.filtration k.castSucc] (lambda4 G k) := by
  have ⟨_, _, _, hE, _, hF, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  exact stronglyMeasurable_of_sumElim_cols hE.1 hF.1

/-- `L∞(μ)` regularity of `lambda4 G k` under `AdmissibleStateCoeffs`. -/
theorem memLp_top_lambda4 (h21 : AdmissibleStateCoeffs μ G) (k : Fin N) :
    MemLp (lambda4 G k) ∞ μ := by
  have ⟨_, _, _, hE, _, hF, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  exact memLp_top_of_sumElim_cols hE.2 hF.2

/-- Strong measurability of `tildeA G k` with respect to `ℱ_{k-1}`. -/
theorem stronglyMeasurable_tildeA (h21 : AdmissibleStateCoeffs μ G) (k : Fin N) :
    StronglyMeasurable[G.filtration k.castSucc] (tildeA G k) := by
  have ⟨hA, _, _, _, _, _, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  exact stronglyMeasurable_fromBlocks hA.1 stronglyMeasurable_const stronglyMeasurable_const hA.1

/-- `L∞(μ)` regularity of `tildeA G k` under `AdmissibleStateCoeffs`. -/
theorem memLp_top_tildeA (h21 : AdmissibleStateCoeffs μ G) (k : Fin N) :
    MemLp (tildeA G k) ∞ μ := by
  have ⟨hA, _, _, _, _, _, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  exact memLp_top_fromBlocks hA.2 MemLp.zero MemLp.zero hA.2

/-- Strong measurability of `tildeD G k` with respect to `ℱ_{k-1}`. -/
theorem stronglyMeasurable_tildeD (h21 : AdmissibleStateCoeffs μ G) (k : Fin N) :
    StronglyMeasurable[G.filtration k.castSucc] (tildeD G k) := by
  have ⟨_, hD, _, _, _, _, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  exact stronglyMeasurable_fromBlocks hD.1 stronglyMeasurable_const stronglyMeasurable_const hD.1

/-- `L∞(μ)` regularity of `tildeD G k` under `AdmissibleStateCoeffs`. -/
theorem memLp_top_tildeD (h21 : AdmissibleStateCoeffs μ G) (k : Fin N) :
    MemLp (tildeD G k) ∞ μ := by
  have ⟨_, hD, _, _, _, _, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  exact memLp_top_fromBlocks hD.2 MemLp.zero MemLp.zero hD.2

/-- Strong measurability of `lambda5 G k` with respect to `ℱ_{k-1}`. -/
theorem stronglyMeasurable_lambda5 (h22 : AdmissibleCostCoeffs μ G) (k : Fin N) :
    StronglyMeasurable[G.filtration k.castSucc] (lambda5 G k) := by
  have ⟨hQ, hP, _, _, _, _, _, _, _, _⟩ := (admissibleCostCoeffs_iff.mp h22).2.2.2.2 k
  exact stronglyMeasurable_of_sumElim_rows hQ.1 hP.1

/-- `L∞(μ)` regularity of `lambda5 G k` under `AdmissibleCostCoeffs`. -/
theorem memLp_top_lambda5 (h22 : AdmissibleCostCoeffs μ G) (k : Fin N) :
    MemLp (lambda5 G k) ∞ μ := by
  have ⟨hQ, hP, _, _, _, _, _, _, _, _⟩ := (admissibleCostCoeffs_iff.mp h22).2.2.2.2 k
  exact memLp_top_of_sumElim_rows hQ.2.1 hP.2.1

/-- Strong measurability of `lambda6 G k` with respect to `ℱ_{k-1}`. -/
theorem stronglyMeasurable_lambda6 (h22 : AdmissibleCostCoeffs μ G) (k : Fin N) :
    StronglyMeasurable[G.filtration k.castSucc] (lambda6 G k) := by
  have ⟨_, _, hL, hM, _, _, _, _, _, _⟩ := (admissibleCostCoeffs_iff.mp h22).2.2.2.2 k
  exact stronglyMeasurable_fromBlocks hL.1 stronglyMeasurable_const stronglyMeasurable_const hM.1

/-- `L∞(μ)` regularity of `lambda6 G k` under `AdmissibleCostCoeffs`. -/
theorem memLp_top_lambda6 (h22 : AdmissibleCostCoeffs μ G) (k : Fin N) :
    MemLp (lambda6 G k) ∞ μ := by
  have ⟨_, _, hL, hM, _, _, _, _, _, _⟩ := (admissibleCostCoeffs_iff.mp h22).2.2.2.2 k
  exact memLp_top_fromBlocks hL.2 MemLp.zero MemLp.zero hM.2

/-- Strong measurability of `lambda7 G k` with respect to `ℱ_{k-1}`. -/
theorem stronglyMeasurable_lambda7 (h22 : AdmissibleCostCoeffs μ G) (k : Fin N) :
    StronglyMeasurable[G.filtration k.castSucc] (lambda7 G k) := by
  have ⟨_, _, _, _, hR, hS, _, _, _, _⟩ := (admissibleCostCoeffs_iff.mp h22).2.2.2.2 k
  exact stronglyMeasurable_fromBlocks hR.1 stronglyMeasurable_const stronglyMeasurable_const hS.1

/-- `L∞(μ)` regularity of `lambda7 G k` under `AdmissibleCostCoeffs`. -/
theorem memLp_top_lambda7 (h22 : AdmissibleCostCoeffs μ G) (k : Fin N) :
    MemLp (lambda7 G k) ∞ μ := by
  have ⟨_, _, _, _, hR, hS, _, _, _, _⟩ := (admissibleCostCoeffs_iff.mp h22).2.2.2.2 k
  exact memLp_top_fromBlocks hR.2.1 MemLp.zero MemLp.zero hS.2.1

/-- Strong measurability of `vecLambda1 G k` with respect to `ℱ_{k-1}`. -/
theorem stronglyMeasurable_vecLambda1 (h22 : AdmissibleCostCoeffs μ G) (k : Fin N) :
    StronglyMeasurable[G.filtration k.castSucc] (vecLambda1 G k) := by
  have ⟨_, _, _, _, _, _, hq, hp, _, _⟩ := (admissibleCostCoeffs_iff.mp h22).2.2.2.2 k
  exact stronglyMeasurable_sumElim_iff.mpr ⟨hq.1, hp.1⟩

/-- `L²(μ)` regularity of `vecLambda1 G k` under `AdmissibleCostCoeffs`. -/
theorem memLp_two_vecLambda1 (h22 : AdmissibleCostCoeffs μ G) (k : Fin N) :
    MemLp (vecLambda1 G k) 2 μ := by
  have ⟨_, _, _, _, _, _, hq, hp, _, _⟩ := (admissibleCostCoeffs_iff.mp h22).2.2.2.2 k
  exact memLp_two_sumElim_iff.mpr ⟨hq.2, hp.2⟩

/-- Strong measurability of `vecLambda2 G k` with respect to `ℱ_{k-1}`. -/
theorem stronglyMeasurable_vecLambda2 (h22 : AdmissibleCostCoeffs μ G) (k : Fin N) :
    StronglyMeasurable[G.filtration k.castSucc] (vecLambda2 G k) := by
  have ⟨_, _, _, _, _, _, _, _, hρ, hθ⟩ := (admissibleCostCoeffs_iff.mp h22).2.2.2.2 k
  exact stronglyMeasurable_sumElim_iff.mpr ⟨hρ.1, hθ.1⟩

/-- `L²(μ)` regularity of `vecLambda2 G k` under `AdmissibleCostCoeffs`. -/
theorem memLp_two_vecLambda2 (h22 : AdmissibleCostCoeffs μ G) (k : Fin N) :
    MemLp (vecLambda2 G k) 2 μ := by
  have ⟨_, _, _, _, _, _, _, _, hρ, hθ⟩ := (admissibleCostCoeffs_iff.mp h22).2.2.2.2 k
  exact memLp_two_sumElim_iff.mpr ⟨hρ.2, hθ.2⟩

/-- Strong measurability of `termWeightMat G` with respect to `ℱ_{N-1}`. -/
theorem stronglyMeasurable_termWeightMat (h22 : AdmissibleCostCoeffs μ G) :
    StronglyMeasurable[G.filtration (Fin.last N)] (termWeightMat G) := by
  have ⟨hGN, hHN, _, _, _⟩ := admissibleCostCoeffs_iff.mp h22
  exact stronglyMeasurable_of_sumElim_rows hGN.1 hHN.1

/-- `L∞(μ)` regularity of `termWeightMat G` under `AdmissibleCostCoeffs`. -/
theorem memLp_top_termWeightMat (h22 : AdmissibleCostCoeffs μ G) :
    MemLp (termWeightMat G) ∞ μ := by
  have ⟨hGN, hHN, _, _, _⟩ := admissibleCostCoeffs_iff.mp h22
  exact memLp_top_of_sumElim_rows hGN.2.1 hHN.2.1

/-- Strong measurability of `termWeightVec G` with respect to `ℱ_{N-1}`. -/
theorem stronglyMeasurable_termWeightVec (h22 : AdmissibleCostCoeffs μ G) :
    StronglyMeasurable[G.filtration (Fin.last N)] (termWeightVec G) := by
  have ⟨_, _, hgN, hhN, _⟩ := admissibleCostCoeffs_iff.mp h22
  exact stronglyMeasurable_sumElim_iff.mpr ⟨hgN.1, hhN.1⟩

/-- `L²(μ)` regularity of `termWeightVec G` under `AdmissibleCostCoeffs`. -/
theorem memLp_two_termWeightVec (h22 : AdmissibleCostCoeffs μ G) :
    MemLp (termWeightVec G) 2 μ := by
  have ⟨_, _, hgN, hhN, _⟩ := admissibleCostCoeffs_iff.mp h22
  exact memLp_two_sumElim_iff.mpr ⟨hgN.2, hhN.2⟩

/-- Constant stacked identity matrix `stackId n` is strongly measurable for any σ-algebra. -/
theorem stronglyMeasurable_stackId (m0 : MeasurableSpace Ω) (n : ℕ) :
    StronglyMeasurable[m0] (fun _ : Ω ↦ stackId n) :=
  stronglyMeasurable_const

/-- Constant stacked identity matrix `stackId n` belongs to `L∞(μ)`. -/
theorem memLp_top_stackId (μ : Measure Ω) (n : ℕ) :
    MemLp (fun _ : Ω ↦ stackId n) ∞ μ :=
  memLp_top_const (stackId n)

end AppendixARegularity

/-! ### Section 3: Appendix B compact Riccati operators (`eq:7.2`) -/

section AppendixB

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m l : ℕ}

/-- Compact Riccati operator $\Delta(T_{k+1}) \in \mathbb{R}^{2n \times n}$. -/
noncomputable def riccatiDelta (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (k : Fin N) (ω : Ω) :
    Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
  let mk := G.filtration k.castSucc
  lambda5 G k ω +
    (tildeA G k ω)ᵀ * μ[T k.succ | mk] ω * G.A k ω +
    (tildeA G k ω)ᵀ * μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω * G.D k ω +
    (tildeD G k ω)ᵀ * μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω * G.A k ω +
    (tildeD G k ω)ᵀ * μ[fun ω' ↦ (G.noise k ω') ^ 2 • T k.succ ω' | mk] ω * G.D k ω

/-- Definitional unfolding of `riccatiDelta`. -/
theorem riccatiDelta_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (k : Fin N) (ω : Ω) :
    let mk := G.filtration k.castSucc
    riccatiDelta G μ T k ω =
      lambda5 G k ω +
        (tildeA G k ω)ᵀ * μ[T k.succ | mk] ω * G.A k ω +
        (tildeA G k ω)ᵀ * μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω * G.D k ω +
        (tildeD G k ω)ᵀ * μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω * G.A k ω +
        (tildeD G k ω)ᵀ * μ[fun ω' ↦ (G.noise k ω') ^ 2 • T k.succ ω' | mk] ω * G.D k ω := by
  rfl

/-- Compact Riccati operator $\mathscr{L}(T_{k+1}) \in \mathbb{R}^{(m+l) \times 2n}$,
incorporating the dimension-required transposes on the conditional expectations of `T_{k+1}`. -/
noncomputable def riccatiScriptL (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (k : Fin N) (ω : Ω) :
    Matrix (Fin m ⊕ Fin l) (Fin n ⊕ Fin n) ℝ :=
  let mk := G.filtration k.castSucc
  lambda6 G k ω +
    (lambda2 G k ω)ᵀ * (μ[T k.succ | mk] ω)ᵀ * tildeA G k ω +
    (lambda4 G k ω)ᵀ * (μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω)ᵀ * tildeA G k ω +
    (lambda2 G k ω)ᵀ * (μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω)ᵀ * tildeD G k ω +
    (lambda4 G k ω)ᵀ * (μ[fun ω' ↦ (G.noise k ω') ^ 2 • T k.succ ω' | mk] ω)ᵀ * tildeD G k ω

/-- Definitional unfolding of `riccatiScriptL`. -/
theorem riccatiScriptL_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (k : Fin N) (ω : Ω) :
    let mk := G.filtration k.castSucc
    riccatiScriptL G μ T k ω =
      lambda6 G k ω +
        (lambda2 G k ω)ᵀ * (μ[T k.succ | mk] ω)ᵀ * tildeA G k ω +
        (lambda4 G k ω)ᵀ * (μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω)ᵀ * tildeA G k ω +
        (lambda2 G k ω)ᵀ * (μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω)ᵀ * tildeD G k ω +
        (lambda4 G k ω)ᵀ * (μ[fun ω' ↦ (G.noise k ω') ^ 2 • T k.succ ω' | mk] ω)ᵀ *
          tildeD G k ω := by
  rfl

/-- Pointwise transpose identity for $\mathscr{L}^\top(T_{k+1})$. -/
theorem riccatiScriptL_transpose (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (k : Fin N) (ω : Ω) :
    let mk := G.filtration k.castSucc
    (riccatiScriptL G μ T k ω)ᵀ =
      (lambda6 G k ω)ᵀ +
        (tildeA G k ω)ᵀ * μ[T k.succ | mk] ω * lambda2 G k ω +
        (tildeA G k ω)ᵀ * μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω * lambda4 G k ω +
        (tildeD G k ω)ᵀ * μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω * lambda2 G k ω +
        (tildeD G k ω)ᵀ * μ[fun ω' ↦ (G.noise k ω') ^ 2 • T k.succ ω' | mk] ω *
          lambda4 G k ω := by
  simp only [riccatiScriptL_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Compact Riccati operator $\Upsilon(T_{k+1}) \in \mathbb{R}^{(m+l) \times (m+l)}$. -/
noncomputable def riccatiUpsilon (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (k : Fin N) (ω : Ω) :
    Matrix (Fin m ⊕ Fin l) (Fin m ⊕ Fin l) ℝ :=
  let mk := G.filtration k.castSucc
  lambda7 G k ω +
    (lambda1 G k ω)ᵀ * μ[T k.succ | mk] ω * lambda2 G k ω +
    (lambda1 G k ω)ᵀ * μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω * lambda4 G k ω +
    (lambda3 G k ω)ᵀ * μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω * lambda2 G k ω +
    (lambda3 G k ω)ᵀ * μ[fun ω' ↦ (G.noise k ω') ^ 2 • T k.succ ω' | mk] ω * lambda4 G k ω

/-- Definitional unfolding of `riccatiUpsilon`. -/
theorem riccatiUpsilon_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (k : Fin N) (ω : Ω) :
    let mk := G.filtration k.castSucc
    riccatiUpsilon G μ T k ω =
      lambda7 G k ω +
        (lambda1 G k ω)ᵀ * μ[T k.succ | mk] ω * lambda2 G k ω +
        (lambda1 G k ω)ᵀ * μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω * lambda4 G k ω +
        (lambda3 G k ω)ᵀ * μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω * lambda2 G k ω +
        (lambda3 G k ω)ᵀ * μ[fun ω' ↦ (G.noise k ω') ^ 2 • T k.succ ω' | mk] ω *
          lambda4 G k ω := by
  rfl

/-- Compact Riccati operator $\Gamma(T_{k+1}) \in \mathbb{R}^{(m+l) \times n}$. -/
noncomputable def riccatiGamma (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (k : Fin N) (ω : Ω) :
    Matrix (Fin m ⊕ Fin l) (Fin n) ℝ :=
  let mk := G.filtration k.castSucc
  lambda6 G k ω * stackId n +
    (lambda1 G k ω)ᵀ * μ[T k.succ | mk] ω * G.A k ω +
    (lambda3 G k ω)ᵀ * μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω * G.A k ω +
    (lambda1 G k ω)ᵀ * μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω * G.D k ω +
    (lambda3 G k ω)ᵀ * μ[fun ω' ↦ (G.noise k ω') ^ 2 • T k.succ ω' | mk] ω * G.D k ω

/-- Definitional unfolding of `riccatiGamma`. -/
theorem riccatiGamma_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (k : Fin N) (ω : Ω) :
    let mk := G.filtration k.castSucc
    riccatiGamma G μ T k ω =
      lambda6 G k ω * stackId n +
        (lambda1 G k ω)ᵀ * μ[T k.succ | mk] ω * G.A k ω +
        (lambda3 G k ω)ᵀ * μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω * G.A k ω +
        (lambda1 G k ω)ᵀ * μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω * G.D k ω +
        (lambda3 G k ω)ᵀ * μ[fun ω' ↦ (G.noise k ω') ^ 2 • T k.succ ω' | mk] ω * G.D k ω := by
  rfl

/-- Compact Riccati inhomogeneous vector $\Theta(T_{k+1}, \phi_{k+1}) \in \mathbb{R}^{2n}$. -/
noncomputable def riccatiTheta (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (k : Fin N) (ω : Ω) : Fin n ⊕ Fin n → ℝ :=
  let mk := G.filtration k.castSucc
  vecLambda1 G k ω +
    (tildeA G k ω)ᵀ *ᵥ
      (μ[T k.succ | mk] ω *ᵥ G.b k ω +
        μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω *ᵥ G.σ k ω + μ[φ k.succ | mk] ω) +
    (tildeD G k ω)ᵀ *ᵥ
      (μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω *ᵥ G.b k ω +
        μ[fun ω' ↦ (G.noise k ω') ^ 2 • T k.succ ω' | mk] ω *ᵥ G.σ k ω +
        μ[fun ω' ↦ G.noise k ω' • φ k.succ ω' | mk] ω)

/-- Definitional unfolding of `riccatiTheta`. -/
theorem riccatiTheta_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (k : Fin N) (ω : Ω) :
    let mk := G.filtration k.castSucc
    riccatiTheta G μ T φ k ω =
      vecLambda1 G k ω +
        (tildeA G k ω)ᵀ *ᵥ
          (μ[T k.succ | mk] ω *ᵥ G.b k ω +
            μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω *ᵥ G.σ k ω + μ[φ k.succ | mk] ω) +
        (tildeD G k ω)ᵀ *ᵥ
          (μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω *ᵥ G.b k ω +
            μ[fun ω' ↦ (G.noise k ω') ^ 2 • T k.succ ω' | mk] ω *ᵥ G.σ k ω +
            μ[fun ω' ↦ G.noise k ω' • φ k.succ ω' | mk] ω) := by
  rfl

/-- Compact Riccati inhomogeneous vector $\Phi(T_{k+1}, \phi_{k+1}) \in \mathbb{R}^{m+l}$. -/
noncomputable def riccatiPhi (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (k : Fin N) (ω : Ω) : Fin m ⊕ Fin l → ℝ :=
  let mk := G.filtration k.castSucc
  vecLambda2 G k ω +
    (lambda1 G k ω)ᵀ *ᵥ
      (μ[T k.succ | mk] ω *ᵥ G.b k ω +
        μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω *ᵥ G.σ k ω + μ[φ k.succ | mk] ω) +
    (lambda3 G k ω)ᵀ *ᵥ
      (μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω *ᵥ G.b k ω +
        μ[fun ω' ↦ (G.noise k ω') ^ 2 • T k.succ ω' | mk] ω *ᵥ G.σ k ω +
        μ[fun ω' ↦ G.noise k ω' • φ k.succ ω' | mk] ω)

/-- Definitional unfolding of `riccatiPhi`. -/
theorem riccatiPhi_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (k : Fin N) (ω : Ω) :
    let mk := G.filtration k.castSucc
    riccatiPhi G μ T φ k ω =
      vecLambda2 G k ω +
        (lambda1 G k ω)ᵀ *ᵥ
          (μ[T k.succ | mk] ω *ᵥ G.b k ω +
            μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω *ᵥ G.σ k ω + μ[φ k.succ | mk] ω) +
        (lambda3 G k ω)ᵀ *ᵥ
          (μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω *ᵥ G.b k ω +
            μ[fun ω' ↦ (G.noise k ω') ^ 2 • T k.succ ω' | mk] ω *ᵥ G.σ k ω +
            μ[fun ω' ↦ G.noise k ω' • φ k.succ ω' | mk] ω) := by
  rfl

/-! #### Adaptedness and `L∞` / `L²` regularity of Appendix B Riccati operators -/

variable {μ : Measure Ω} {G : LinearQuadraticGame Ω mΩ N n m l}

private theorem stronglyMeasurable_riccatiQuad {α β γ δ : Type*}
    [Finite α] [Fintype β] [Fintype γ] [Finite δ] {m0 : MeasurableSpace Ω}
    {C : Ω → Matrix α δ ℝ} {L₁ L₂ : Ω → Matrix α β ℝ} {M₀ M₁ M₂ : Ω → Matrix β γ ℝ}
    {R₁ R₂ : Ω → Matrix γ δ ℝ}
    (hC : StronglyMeasurable[m0] C) (hL₁ : StronglyMeasurable[m0] L₁)
    (hL₂ : StronglyMeasurable[m0] L₂) (hM₀ : StronglyMeasurable[m0] M₀)
    (hM₁ : StronglyMeasurable[m0] M₁) (hM₂ : StronglyMeasurable[m0] M₂)
    (hR₁ : StronglyMeasurable[m0] R₁) (hR₂ : StronglyMeasurable[m0] R₂) :
    StronglyMeasurable[m0] (fun ω ↦
      C ω + L₁ ω * M₀ ω * R₁ ω + L₁ ω * M₁ ω * R₂ ω + L₂ ω * M₁ ω * R₁ ω +
        L₂ ω * M₂ ω * R₂ ω) :=
  (((hC.add (stronglyMeasurable_matrixMul (stronglyMeasurable_matrixMul hL₁ hM₀) hR₁)).add
    (stronglyMeasurable_matrixMul (stronglyMeasurable_matrixMul hL₁ hM₁) hR₂)).add
    (stronglyMeasurable_matrixMul (stronglyMeasurable_matrixMul hL₂ hM₁) hR₁)).add
    (stronglyMeasurable_matrixMul (stronglyMeasurable_matrixMul hL₂ hM₂) hR₂)

private theorem memLp_top_riccatiQuad {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {C : Ω → Matrix α δ ℝ} {L₁ L₂ : Ω → Matrix α β ℝ} {M₀ M₁ M₂ : Ω → Matrix β γ ℝ}
    {R₁ R₂ : Ω → Matrix γ δ ℝ}
    (hC : MemLp C ∞ μ) (hL₁ : MemLp L₁ ∞ μ) (hL₂ : MemLp L₂ ∞ μ)
    (hM₀ : MemLp M₀ ∞ μ) (hM₁ : MemLp M₁ ∞ μ) (hM₂ : MemLp M₂ ∞ μ)
    (hR₁ : MemLp R₁ ∞ μ) (hR₂ : MemLp R₂ ∞ μ) :
    MemLp (fun ω ↦
      C ω + L₁ ω * M₀ ω * R₁ ω + L₁ ω * M₁ ω * R₂ ω + L₂ ω * M₁ ω * R₁ ω +
        L₂ ω * M₂ ω * R₂ ω) ∞ μ :=
  (((hC.add ((hL₁.matrixMul_of_memLp_top hM₀).matrixMul_of_memLp_top hR₁)).add
    ((hL₁.matrixMul_of_memLp_top hM₁).matrixMul_of_memLp_top hR₂)).add
    ((hL₂.matrixMul_of_memLp_top hM₁).matrixMul_of_memLp_top hR₁)).add
    ((hL₂.matrixMul_of_memLp_top hM₂).matrixMul_of_memLp_top hR₂)

private theorem stronglyMeasurable_riccatiVec {α β γ : Type*}
    [Finite α] [Fintype β] [Fintype γ] {m0 : MeasurableSpace Ω}
    {v : Ω → α → ℝ} {L₁ L₂ : Ω → Matrix α β ℝ} {M₀ M₁ M₂ : Ω → Matrix β γ ℝ}
    {b σ : Ω → γ → ℝ} {φ₀ φ₁ : Ω → β → ℝ}
    (hv : StronglyMeasurable[m0] v) (hL₁ : StronglyMeasurable[m0] L₁)
    (hL₂ : StronglyMeasurable[m0] L₂) (hM₀ : StronglyMeasurable[m0] M₀)
    (hM₁ : StronglyMeasurable[m0] M₁) (hM₂ : StronglyMeasurable[m0] M₂)
    (hb : StronglyMeasurable[m0] b) (hσ : StronglyMeasurable[m0] σ)
    (hφ₀ : StronglyMeasurable[m0] φ₀) (hφ₁ : StronglyMeasurable[m0] φ₁) :
    StronglyMeasurable[m0] (fun ω ↦
      v ω + L₁ ω *ᵥ (M₀ ω *ᵥ b ω + M₁ ω *ᵥ σ ω + φ₀ ω) +
        L₂ ω *ᵥ (M₁ ω *ᵥ b ω + M₂ ω *ᵥ σ ω + φ₁ ω)) :=
  (hv.add (stronglyMeasurable_mulVec hL₁
    (((stronglyMeasurable_mulVec hM₀ hb).add (stronglyMeasurable_mulVec hM₁ hσ)).add hφ₀))).add
    (stronglyMeasurable_mulVec hL₂
      (((stronglyMeasurable_mulVec hM₁ hb).add (stronglyMeasurable_mulVec hM₂ hσ)).add hφ₁))

private theorem memLp_two_riccatiVec {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    {v : Ω → α → ℝ} {L₁ L₂ : Ω → Matrix α β ℝ} {M₀ M₁ M₂ : Ω → Matrix β γ ℝ}
    {b σ : Ω → γ → ℝ} {φ₀ φ₁ : Ω → β → ℝ}
    (hv : MemLp v 2 μ) (hL₁ : MemLp L₁ ∞ μ) (hL₂ : MemLp L₂ ∞ μ)
    (hM₀ : MemLp M₀ ∞ μ) (hM₁ : MemLp M₁ ∞ μ) (hM₂ : MemLp M₂ ∞ μ)
    (hb : MemLp b 2 μ) (hσ : MemLp σ 2 μ) (hφ₀ : MemLp φ₀ 2 μ) (hφ₁ : MemLp φ₁ 2 μ) :
    MemLp (fun ω ↦
      v ω + L₁ ω *ᵥ (M₀ ω *ᵥ b ω + M₁ ω *ᵥ σ ω + φ₀ ω) +
        L₂ ω *ᵥ (M₁ ω *ᵥ b ω + M₂ ω *ᵥ σ ω + φ₁ ω)) 2 μ :=
  (hv.add (hL₁.mulVec_of_memLp_top_memLp_two
    (((hM₀.mulVec_of_memLp_top_memLp_two hb).add
      (hM₁.mulVec_of_memLp_top_memLp_two hσ)).add hφ₀))).add
    (hL₂.mulVec_of_memLp_top_memLp_two
      (((hM₁.mulVec_of_memLp_top_memLp_two hb).add
        (hM₂.mulVec_of_memLp_top_memLp_two hσ)).add hφ₁))

/-- Strong measurability of `riccatiDelta G μ T k` with respect to `ℱ_{k-1}`. -/
theorem stronglyMeasurable_riccatiDelta (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (k : Fin N) :
    StronglyMeasurable[G.filtration k.castSucc] (riccatiDelta G μ T k) := by
  have ⟨hA, hD, _, _, _, _, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  exact stronglyMeasurable_riccatiQuad (stronglyMeasurable_lambda5 h22 k)
    (stronglyMeasurable_transpose (stronglyMeasurable_tildeA h21 k))
    (stronglyMeasurable_transpose (stronglyMeasurable_tildeD h21 k))
    stronglyMeasurable_condExp stronglyMeasurable_condExp stronglyMeasurable_condExp hA.1 hD.1

/-- `L∞(μ)` regularity of `riccatiDelta G μ T k`. -/
theorem memLp_top_riccatiDelta [IsFiniteMeasure μ] (hw : UnitCondVarNoise μ G)
    (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    (hT : IsBoundedStateMatrix G.filtration μ T) (k : Fin N) :
    MemLp (riccatiDelta G μ T k) ∞ μ := by
  have ⟨hA, hD, _, _, _, _, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  have hTk := (isBoundedStateMatrix_iff.mp hT k.succ).2
  exact memLp_top_riccatiQuad (memLp_top_lambda5 h22 k)
    (memLp_top_tildeA h21 k).transpose_matrix (memLp_top_tildeD h21 k).transpose_matrix
    (hTk.condExp le_top)
    ((hw.hasUnitCondVar k).memLp_top_condExp_smul_matrix (G.filtration.le k.castSucc) hTk)
    ((hw.hasUnitCondVar k).memLp_top_condExp_sq_smul_matrix hTk) hA.2 hD.2

/-- Strong measurability of `riccatiScriptL G μ T k` with respect to `ℱ_{k-1}`. -/
theorem stronglyMeasurable_riccatiScriptL (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (k : Fin N) :
    StronglyMeasurable[G.filtration k.castSucc] (riccatiScriptL G μ T k) := by
  have hL2 := stronglyMeasurable_transpose (stronglyMeasurable_lambda2 h21 k)
  have hL4 := stronglyMeasurable_transpose (stronglyMeasurable_lambda4 h21 k)
  have htA := stronglyMeasurable_tildeA h21 k
  have htD := stronglyMeasurable_tildeD h21 k
  have hT0 := stronglyMeasurable_transpose (stronglyMeasurable_condExp (μ := μ)
    (m := G.filtration k.castSucc) (f := T k.succ))
  have hT1 := stronglyMeasurable_transpose (stronglyMeasurable_condExp (μ := μ)
    (m := G.filtration k.castSucc) (f := fun ω' ↦ G.noise k ω' • T k.succ ω'))
  have hT2 := stronglyMeasurable_transpose (stronglyMeasurable_condExp (μ := μ)
    (m := G.filtration k.castSucc) (f := fun ω' ↦ (G.noise k ω') ^ 2 • T k.succ ω'))
  exact ((((stronglyMeasurable_lambda6 h22 k).add
    (stronglyMeasurable_matrixMul (stronglyMeasurable_matrixMul hL2 hT0) htA)).add
    (stronglyMeasurable_matrixMul (stronglyMeasurable_matrixMul hL4 hT1) htA)).add
    (stronglyMeasurable_matrixMul (stronglyMeasurable_matrixMul hL2 hT1) htD)).add
    (stronglyMeasurable_matrixMul (stronglyMeasurable_matrixMul hL4 hT2) htD)

/-- `L∞(μ)` regularity of `riccatiScriptL G μ T k`. -/
theorem memLp_top_riccatiScriptL [IsFiniteMeasure μ] (hw : UnitCondVarNoise μ G)
    (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    (hT : IsBoundedStateMatrix G.filtration μ T) (k : Fin N) :
    MemLp (riccatiScriptL G μ T k) ∞ μ := by
  have hTk := (isBoundedStateMatrix_iff.mp hT k.succ).2
  have hL2 := (memLp_top_lambda2 h21 k).transpose_matrix
  have hL4 := (memLp_top_lambda4 h21 k).transpose_matrix
  have htA := memLp_top_tildeA h21 k
  have htD := memLp_top_tildeD h21 k
  have hT0 := (hTk.condExp (m := G.filtration k.castSucc) le_top).transpose_matrix
  have hT1 := ((hw.hasUnitCondVar k).memLp_top_condExp_smul_matrix
    (G.filtration.le k.castSucc) hTk).transpose_matrix
  have hT2 := ((hw.hasUnitCondVar k).memLp_top_condExp_sq_smul_matrix hTk).transpose_matrix
  exact ((((memLp_top_lambda6 h22 k).add
    ((hL2.matrixMul_of_memLp_top hT0).matrixMul_of_memLp_top htA)).add
    ((hL4.matrixMul_of_memLp_top hT1).matrixMul_of_memLp_top htA)).add
    ((hL2.matrixMul_of_memLp_top hT1).matrixMul_of_memLp_top htD)).add
    ((hL4.matrixMul_of_memLp_top hT2).matrixMul_of_memLp_top htD)

/-- Strong measurability of `riccatiUpsilon G μ T k` with respect to `ℱ_{k-1}`. -/
theorem stronglyMeasurable_riccatiUpsilon (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (k : Fin N) :
    StronglyMeasurable[G.filtration k.castSucc] (riccatiUpsilon G μ T k) :=
  stronglyMeasurable_riccatiQuad (stronglyMeasurable_lambda7 h22 k)
    (stronglyMeasurable_transpose (stronglyMeasurable_lambda1 h21 k))
    (stronglyMeasurable_transpose (stronglyMeasurable_lambda3 h21 k))
    stronglyMeasurable_condExp stronglyMeasurable_condExp stronglyMeasurable_condExp
    (stronglyMeasurable_lambda2 h21 k) (stronglyMeasurable_lambda4 h21 k)

/-- `L∞(μ)` regularity of `riccatiUpsilon G μ T k`. -/
theorem memLp_top_riccatiUpsilon [IsFiniteMeasure μ] (hw : UnitCondVarNoise μ G)
    (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    (hT : IsBoundedStateMatrix G.filtration μ T) (k : Fin N) :
    MemLp (riccatiUpsilon G μ T k) ∞ μ := by
  have hTk := (isBoundedStateMatrix_iff.mp hT k.succ).2
  exact memLp_top_riccatiQuad (memLp_top_lambda7 h22 k)
    (memLp_top_lambda1 h21 k).transpose_matrix (memLp_top_lambda3 h21 k).transpose_matrix
    (hTk.condExp le_top)
    ((hw.hasUnitCondVar k).memLp_top_condExp_smul_matrix (G.filtration.le k.castSucc) hTk)
    ((hw.hasUnitCondVar k).memLp_top_condExp_sq_smul_matrix hTk)
    (memLp_top_lambda2 h21 k) (memLp_top_lambda4 h21 k)

/-- Strong measurability of `riccatiGamma G μ T k` with respect to `ℱ_{k-1}`. -/
theorem stronglyMeasurable_riccatiGamma (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (k : Fin N) :
    StronglyMeasurable[G.filtration k.castSucc] (riccatiGamma G μ T k) := by
  have ⟨hA, hD, _, _, _, _, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  have hL1 := stronglyMeasurable_transpose (stronglyMeasurable_lambda1 h21 k)
  have hL3 := stronglyMeasurable_transpose (stronglyMeasurable_lambda3 h21 k)
  exact ((((stronglyMeasurable_matrixMul (stronglyMeasurable_lambda6 h22 k)
      (stronglyMeasurable_stackId _ n)).add
    (stronglyMeasurable_matrixMul (stronglyMeasurable_matrixMul hL1 stronglyMeasurable_condExp)
      hA.1)).add
    (stronglyMeasurable_matrixMul (stronglyMeasurable_matrixMul hL3 stronglyMeasurable_condExp)
      hA.1)).add
    (stronglyMeasurable_matrixMul (stronglyMeasurable_matrixMul hL1 stronglyMeasurable_condExp)
      hD.1)).add
    (stronglyMeasurable_matrixMul (stronglyMeasurable_matrixMul hL3 stronglyMeasurable_condExp)
      hD.1)

/-- `L∞(μ)` regularity of `riccatiGamma G μ T k`. -/
theorem memLp_top_riccatiGamma [IsFiniteMeasure μ] (hw : UnitCondVarNoise μ G)
    (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    (hT : IsBoundedStateMatrix G.filtration μ T) (k : Fin N) :
    MemLp (riccatiGamma G μ T k) ∞ μ := by
  have ⟨hA, hD, _, _, _, _, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  have hTk := (isBoundedStateMatrix_iff.mp hT k.succ).2
  have hL1 := (memLp_top_lambda1 h21 k).transpose_matrix
  have hL3 := (memLp_top_lambda3 h21 k).transpose_matrix
  have hT0 := hTk.condExp (m := G.filtration k.castSucc) le_top
  have hT1 := (hw.hasUnitCondVar k).memLp_top_condExp_smul_matrix
    (G.filtration.le k.castSucc) hTk
  have hT2 := (hw.hasUnitCondVar k).memLp_top_condExp_sq_smul_matrix hTk
  exact (((((memLp_top_lambda6 h22 k).matrixMul_of_memLp_top (memLp_top_stackId μ n)).add
    ((hL1.matrixMul_of_memLp_top hT0).matrixMul_of_memLp_top hA.2)).add
    ((hL3.matrixMul_of_memLp_top hT1).matrixMul_of_memLp_top hA.2)).add
    ((hL1.matrixMul_of_memLp_top hT1).matrixMul_of_memLp_top hD.2)).add
    ((hL3.matrixMul_of_memLp_top hT2).matrixMul_of_memLp_top hD.2)

/-- Strong measurability of `riccatiTheta G μ T φ k` with respect to `ℱ_{k-1}`. -/
theorem stronglyMeasurable_riccatiTheta (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (k : Fin N) :
    StronglyMeasurable[G.filtration k.castSucc] (riccatiTheta G μ T φ k) := by
  have ⟨_, _, _, _, _, _, hb, hσ⟩ := admissibleStateCoeffs_iff.mp h21 k
  exact stronglyMeasurable_riccatiVec (stronglyMeasurable_vecLambda1 h22 k)
    (stronglyMeasurable_transpose (stronglyMeasurable_tildeA h21 k))
    (stronglyMeasurable_transpose (stronglyMeasurable_tildeD h21 k))
    stronglyMeasurable_condExp stronglyMeasurable_condExp stronglyMeasurable_condExp
    hb.1 hσ.1 stronglyMeasurable_condExp stronglyMeasurable_condExp

/-- `L²(μ)` regularity of `riccatiTheta G μ T φ k`. -/
theorem memLp_two_riccatiTheta [IsFiniteMeasure μ] (hw : UnitCondVarNoise μ G)
    (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    (hT : IsBoundedStateMatrix G.filtration μ T)
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hφ : IsAdmissibleState G.filtration μ φ) (k : Fin N) :
    MemLp (riccatiTheta G μ T φ k) 2 μ := by
  have ⟨_, _, _, _, _, _, hb, hσ⟩ := admissibleStateCoeffs_iff.mp h21 k
  have hTk := (isBoundedStateMatrix_iff.mp hT k.succ).2
  have hφk := (isAdmissibleState_iff.mp hφ k.succ).2
  exact memLp_two_riccatiVec (memLp_two_vecLambda1 h22 k)
    (memLp_top_tildeA h21 k).transpose_matrix (memLp_top_tildeD h21 k).transpose_matrix
    (hTk.condExp le_top)
    ((hw.hasUnitCondVar k).memLp_top_condExp_smul_matrix (G.filtration.le k.castSucc) hTk)
    ((hw.hasUnitCondVar k).memLp_top_condExp_sq_smul_matrix hTk)
    hb.2 hσ.2 (hφk.condExp one_le_two)
    ((hw.hasUnitCondVar k).memLp_two_condExp_smul_pi (G.filtration.le k.castSucc) hφk)

/-- Strong measurability of `riccatiPhi G μ T φ k` with respect to `ℱ_{k-1}`. -/
theorem stronglyMeasurable_riccatiPhi (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (k : Fin N) :
    StronglyMeasurable[G.filtration k.castSucc] (riccatiPhi G μ T φ k) := by
  have ⟨_, _, _, _, _, _, hb, hσ⟩ := admissibleStateCoeffs_iff.mp h21 k
  exact stronglyMeasurable_riccatiVec (stronglyMeasurable_vecLambda2 h22 k)
    (stronglyMeasurable_transpose (stronglyMeasurable_lambda1 h21 k))
    (stronglyMeasurable_transpose (stronglyMeasurable_lambda3 h21 k))
    stronglyMeasurable_condExp stronglyMeasurable_condExp stronglyMeasurable_condExp
    hb.1 hσ.1 stronglyMeasurable_condExp stronglyMeasurable_condExp

/-- `L²(μ)` regularity of `riccatiPhi G μ T φ k`. -/
theorem memLp_two_riccatiPhi [IsFiniteMeasure μ] (hw : UnitCondVarNoise μ G)
    (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    (hT : IsBoundedStateMatrix G.filtration μ T)
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hφ : IsAdmissibleState G.filtration μ φ) (k : Fin N) :
    MemLp (riccatiPhi G μ T φ k) 2 μ := by
  have ⟨_, _, _, _, _, _, hb, hσ⟩ := admissibleStateCoeffs_iff.mp h21 k
  have hTk := (isBoundedStateMatrix_iff.mp hT k.succ).2
  have hφk := (isAdmissibleState_iff.mp hφ k.succ).2
  exact memLp_two_riccatiVec (memLp_two_vecLambda2 h22 k)
    (memLp_top_lambda1 h21 k).transpose_matrix (memLp_top_lambda3 h21 k).transpose_matrix
    (hTk.condExp le_top)
    ((hw.hasUnitCondVar k).memLp_top_condExp_smul_matrix (G.filtration.le k.castSucc) hTk)
    ((hw.hasUnitCondVar k).memLp_top_condExp_sq_smul_matrix hTk)
    hb.2 hσ.2 (hφk.condExp one_le_two)
    ((hw.hasUnitCondVar k).memLp_two_condExp_smul_pi (G.filtration.le k.castSucc) hφk)

end AppendixB

/-! ### Section 4: Affine-ansatz decoupling identities (`eq:4.30` and `eq:4.31`) -/

section DecouplingIdentities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m l : ℕ}
variable {μ : Measure Ω} {G : LinearQuadraticGame Ω mΩ N n m l}

/-- Pull-out identity for $\mathbb{E}[Y_{k+1} \mid \mathcal{F}_{k-1}]$ under the affine ansatz
$Y_{k+1} = T_{k+1} x_{k+1} + \phi_{k+1}$ and one-step compact state dynamics. -/
theorem condExp_affine_ansatz_ae [IsFiniteMeasure μ]
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    (hT : IsBoundedStateMatrix G.filtration μ T)
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hφ : IsAdmissibleState G.filtration μ φ)
    (k : Fin N)
    {xk : Ω → (Fin n → ℝ)}
    (hxk_meas : StronglyMeasurable[G.filtration k.castSucc] xk) (hxk_lp : MemLp xk 2 μ)
    {πk : Ω → (Fin m ⊕ Fin l → ℝ)}
    (hπk_meas : StronglyMeasurable[G.filtration k.castSucc] πk) (hπk_lp : MemLp πk 2 μ) :
    let mk := G.filtration k.castSucc
    let z0 : Ω → (Fin n → ℝ) := fun ω ↦ G.A k ω *ᵥ xk ω + lambda2 G k ω *ᵥ πk ω + G.b k ω
    let z1 : Ω → (Fin n → ℝ) := fun ω ↦ G.D k ω *ᵥ xk ω + lambda4 G k ω *ᵥ πk ω + G.σ k ω
    let Ynext : Ω → (Fin n ⊕ Fin n → ℝ) :=
      fun ω ↦ T k.succ ω *ᵥ (z0 ω + G.noise k ω • z1 ω) + φ k.succ ω
    μ[Ynext | mk] =ᵐ[μ] fun ω ↦
      μ[T k.succ | mk] ω *ᵥ z0 ω +
        μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω *ᵥ z1 ω +
        μ[φ k.succ | mk] ω := by
  intro mk z0 z1 Ynext
  have ⟨hA, hD, _, _, _, _, hb, hσ⟩ := admissibleStateCoeffs_iff.mp h21 k
  have hT_lp : MemLp (T k.succ) ∞ μ := (isBoundedStateMatrix_iff.mp hT k.succ).2
  have hT_int : Integrable (T k.succ) μ :=
    memLp_one_iff_integrable.mp (hT_lp.mono_exponent le_top)
  have hφ_int : Integrable (φ k.succ) μ :=
    memLp_one_iff_integrable.mp ((isAdmissibleState_iff.mp hφ k.succ).2.mono_exponent one_le_two)
  have hz0_meas : StronglyMeasurable[mk] z0 :=
    ((stronglyMeasurable_mulVec hA.1 hxk_meas).add
      (stronglyMeasurable_mulVec (stronglyMeasurable_lambda2 h21 k) hπk_meas)).add hb.1
  have hz1_meas : StronglyMeasurable[mk] z1 :=
    ((stronglyMeasurable_mulVec hD.1 hxk_meas).add
      (stronglyMeasurable_mulVec (stronglyMeasurable_lambda4 h21 k) hπk_meas)).add hσ.1
  have hz0_lp : MemLp z0 2 μ :=
    ((hA.2.mulVec_of_memLp_top_memLp_two hxk_lp).add
      ((memLp_top_lambda2 h21 k).mulVec_of_memLp_top_memLp_two hπk_lp)).add hb.2
  have hz1_lp : MemLp z1 2 μ :=
    ((hD.2.mulVec_of_memLp_top_memLp_two hxk_lp).add
      ((memLp_top_lambda4 h21 k).mulVec_of_memLp_top_memLp_two hπk_lp)).add hσ.2
  have hTz0_int : Integrable (fun ω ↦ T k.succ ω *ᵥ z0 ω) μ :=
    memLp_one_iff_integrable.mp
      ((hT_lp.mulVec_of_memLp_top_memLp_two hz0_lp).mono_exponent one_le_two)
  have hwz1_lp : MemLp (fun ω ↦ G.noise k ω • z1 ω) 2 μ :=
    (hw.hasUnitCondVar k).memLp_two_smul (G.filtration.le k.castSucc) hz1_meas hz1_lp
  have hTwz1_int : Integrable (fun ω ↦ T k.succ ω *ᵥ (G.noise k ω • z1 ω)) μ :=
    memLp_one_iff_integrable.mp
      ((hT_lp.mulVec_of_memLp_top_memLp_two hwz1_lp).mono_exponent one_le_two)
  have hY_eq : Ynext =
      ((fun ω ↦ T k.succ ω *ᵥ z0 ω) + fun ω ↦ T k.succ ω *ᵥ (G.noise k ω • z1 ω)) + φ k.succ := by
    ext ω i; simp [Ynext, Matrix.mulVec_add]
  have h1 := condExp_mulVec_of_stronglyMeasurable_right (m := mk) hz0_meas hTz0_int hT_int
  have h2 := (hw.hasUnitCondVar k).condExp_mulVec_smul_ae_eq
    (G.filtration.le k.castSucc) hT_lp hz1_meas hz1_lp
  rw [hY_eq]
  filter_upwards [condExp_add (hTz0_int.add hTwz1_int) hφ_int mk,
    condExp_add hTz0_int hTwz1_int mk, h1, h2] with ω hadd1 hadd2 h1ω h2ω
  rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply, h1ω, h2ω]

/-- Pull-out identity for $\mathbb{E}[\omega_k Y_{k+1} \mid \mathcal{F}_{k-1}]$ under the affine
ansatz $Y_{k+1} = T_{k+1} x_{k+1} + \phi_{k+1}$ and one-step compact state dynamics. -/
theorem condExp_noise_smul_affine_ansatz_ae [IsFiniteMeasure μ]
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    (hT : IsBoundedStateMatrix G.filtration μ T)
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hφ : IsAdmissibleState G.filtration μ φ)
    (k : Fin N)
    {xk : Ω → (Fin n → ℝ)}
    (hxk_meas : StronglyMeasurable[G.filtration k.castSucc] xk) (hxk_lp : MemLp xk 2 μ)
    {πk : Ω → (Fin m ⊕ Fin l → ℝ)}
    (hπk_meas : StronglyMeasurable[G.filtration k.castSucc] πk) (hπk_lp : MemLp πk 2 μ) :
    let mk := G.filtration k.castSucc
    let z0 : Ω → (Fin n → ℝ) := fun ω ↦ G.A k ω *ᵥ xk ω + lambda2 G k ω *ᵥ πk ω + G.b k ω
    let z1 : Ω → (Fin n → ℝ) := fun ω ↦ G.D k ω *ᵥ xk ω + lambda4 G k ω *ᵥ πk ω + G.σ k ω
    let Ynext : Ω → (Fin n ⊕ Fin n → ℝ) :=
      fun ω ↦ T k.succ ω *ᵥ (z0 ω + G.noise k ω • z1 ω) + φ k.succ ω
    μ[fun ω ↦ G.noise k ω • Ynext ω | mk] =ᵐ[μ] fun ω ↦
      μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω *ᵥ z0 ω +
        μ[fun ω' ↦ (G.noise k ω') ^ 2 • T k.succ ω' | mk] ω *ᵥ z1 ω +
        μ[fun ω' ↦ G.noise k ω' • φ k.succ ω' | mk] ω := by
  intro mk z0 z1 Ynext
  have ⟨hA, hD, _, _, _, _, hb, hσ⟩ := admissibleStateCoeffs_iff.mp h21 k
  have hT_lp : MemLp (T k.succ) ∞ μ := (isBoundedStateMatrix_iff.mp hT k.succ).2
  have hz0_meas : StronglyMeasurable[mk] z0 :=
    ((stronglyMeasurable_mulVec hA.1 hxk_meas).add
      (stronglyMeasurable_mulVec (stronglyMeasurable_lambda2 h21 k) hπk_meas)).add hb.1
  have hz1_meas : StronglyMeasurable[mk] z1 :=
    ((stronglyMeasurable_mulVec hD.1 hxk_meas).add
      (stronglyMeasurable_mulVec (stronglyMeasurable_lambda4 h21 k) hπk_meas)).add hσ.1
  have hz0_lp : MemLp z0 2 μ :=
    ((hA.2.mulVec_of_memLp_top_memLp_two hxk_lp).add
      ((memLp_top_lambda2 h21 k).mulVec_of_memLp_top_memLp_two hπk_lp)).add hb.2
  have hz1_lp : MemLp z1 2 μ :=
    ((hD.2.mulVec_of_memLp_top_memLp_two hxk_lp).add
      ((memLp_top_lambda4 h21 k).mulVec_of_memLp_top_memLp_two hπk_lp)).add hσ.2
  have hwz0_lp : MemLp (fun ω ↦ G.noise k ω • z0 ω) 2 μ :=
    (hw.hasUnitCondVar k).memLp_two_smul (G.filtration.le k.castSucc) hz0_meas hz0_lp
  have hTwz0_int : Integrable (fun ω ↦ T k.succ ω *ᵥ (G.noise k ω • z0 ω)) μ :=
    memLp_one_iff_integrable.mp
      ((hT_lp.mulVec_of_memLp_top_memLp_two hwz0_lp).mono_exponent one_le_two)
  have hz1_int : Integrable z1 μ := memLp_one_iff_integrable.mp (hz1_lp.mono_exponent one_le_two)
  have hw2z1_int : Integrable (fun ω ↦ (G.noise k ω) ^ 2 • z1 ω) μ :=
    (hw.hasUnitCondVar k).integrable_sq_smul (G.filtration.le k.castSucc) hz1_meas hz1_int
  have hTw2z1_int : Integrable (fun ω ↦ T k.succ ω *ᵥ ((G.noise k ω) ^ 2 • z1 ω)) μ :=
    integrable_mulVec_of_memLp_top_integrable hT_lp hw2z1_int
  have hwφ_int : Integrable (fun ω ↦ G.noise k ω • φ k.succ ω) μ :=
    (hw.hasUnitCondVar k).integrable_smul_of_memLp_two (isAdmissibleState_iff.mp hφ k.succ).2
  have hwY_eq : (fun ω ↦ G.noise k ω • Ynext ω) =
      ((fun ω ↦ T k.succ ω *ᵥ (G.noise k ω • z0 ω)) +
        fun ω ↦ T k.succ ω *ᵥ ((G.noise k ω) ^ 2 • z1 ω)) +
      fun ω ↦ G.noise k ω • φ k.succ ω := by
    ext ω i; simp [Ynext, Matrix.mulVec_add, Matrix.mulVec_smul]; ring
  have h1 := (hw.hasUnitCondVar k).condExp_mulVec_smul_ae_eq
    (G.filtration.le k.castSucc) hT_lp hz0_meas hz0_lp
  have h2 := (hw.hasUnitCondVar k).condExp_mulVec_sq_smul_ae_eq
    (G.filtration.le k.castSucc) hT_lp hz1_meas hz1_lp
  rw [hwY_eq]
  filter_upwards [condExp_add (hTwz0_int.add hTw2z1_int) hwφ_int mk,
    condExp_add hTwz0_int hTw2z1_int mk, h1, h2] with ω hadd1 hadd2 h1ω h2ω
  rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply, h1ω, h2ω]

/-- Adjoint-equation decoupling identity: substituting the affine ansatz
$Y_{k+1} = T_{k+1} x_{k+1} + \phi_{k+1}$ and compact state dynamics into the stacked adjoint
right-hand side yields $\Delta(T_{k+1}) x_k + \mathscr{L}^\top(T_{k+1}) \pi_k +
\Theta(T_{k+1}, \phi_{k+1})$ almost surely. -/
theorem adjoint_rhs_affine_ansatz_ae [IsFiniteMeasure μ]
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    (hT : IsBoundedStateMatrix G.filtration μ T)
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hφ : IsAdmissibleState G.filtration μ φ)
    (k : Fin N)
    {xk : Ω → (Fin n → ℝ)}
    (hxk_meas : StronglyMeasurable[G.filtration k.castSucc] xk) (hxk_lp : MemLp xk 2 μ)
    {πk : Ω → (Fin m ⊕ Fin l → ℝ)}
    (hπk_meas : StronglyMeasurable[G.filtration k.castSucc] πk) (hπk_lp : MemLp πk 2 μ) :
    let mk := G.filtration k.castSucc
    let xnext : Ω → (Fin n → ℝ) := fun ω ↦
      G.A k ω *ᵥ xk ω + lambda2 G k ω *ᵥ πk ω + G.b k ω +
        G.noise k ω • (G.D k ω *ᵥ xk ω + lambda4 G k ω *ᵥ πk ω + G.σ k ω)
    let Ynext : Ω → (Fin n ⊕ Fin n → ℝ) := fun ω ↦ T k.succ ω *ᵥ xnext ω + φ k.succ ω
    (fun ω ↦
      (tildeA G k ω)ᵀ *ᵥ μ[Ynext | mk] ω +
        (tildeD G k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • Ynext ω' | mk] ω +
        lambda5 G k ω *ᵥ xk ω + (lambda6 G k ω)ᵀ *ᵥ πk ω + vecLambda1 G k ω) =ᵐ[μ]
      fun ω ↦
        riccatiDelta G μ T k ω *ᵥ xk ω + (riccatiScriptL G μ T k ω)ᵀ *ᵥ πk ω +
          riccatiTheta G μ T φ k ω := by
  intro mk xnext Ynext
  have hce0 := condExp_affine_ansatz_ae hw h21 hT hφ k hxk_meas hxk_lp hπk_meas hπk_lp
  have hce1 := condExp_noise_smul_affine_ansatz_ae hw h21 hT hφ k hxk_meas hxk_lp hπk_meas hπk_lp
  filter_upwards [hce0, hce1] with ω h0 h1
  dsimp only [mk, xnext, Ynext] at h0 h1 ⊢
  rw [h0, h1, riccatiDelta_def, riccatiScriptL_transpose, riccatiTheta_def]
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- Stationarity-condition decoupling identity: substituting the affine ansatz
$Y_{k+1} = T_{k+1} x_{k+1} + \phi_{k+1}$ and compact state dynamics into the stacked stationarity
left-hand side yields $\Gamma(T_{k+1}) x_k + \Upsilon(T_{k+1}) \pi_k +
\Phi(T_{k+1}, \phi_{k+1})$ almost surely. -/
theorem stationarity_lhs_affine_ansatz_ae [IsFiniteMeasure μ]
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    (hT : IsBoundedStateMatrix G.filtration μ T)
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hφ : IsAdmissibleState G.filtration μ φ)
    (k : Fin N)
    {xk : Ω → (Fin n → ℝ)}
    (hxk_meas : StronglyMeasurable[G.filtration k.castSucc] xk) (hxk_lp : MemLp xk 2 μ)
    {πk : Ω → (Fin m ⊕ Fin l → ℝ)}
    (hπk_meas : StronglyMeasurable[G.filtration k.castSucc] πk) (hπk_lp : MemLp πk 2 μ) :
    let mk := G.filtration k.castSucc
    let xnext : Ω → (Fin n → ℝ) := fun ω ↦
      G.A k ω *ᵥ xk ω + lambda2 G k ω *ᵥ πk ω + G.b k ω +
        G.noise k ω • (G.D k ω *ᵥ xk ω + lambda4 G k ω *ᵥ πk ω + G.σ k ω)
    let Ynext : Ω → (Fin n ⊕ Fin n → ℝ) := fun ω ↦ T k.succ ω *ᵥ xnext ω + φ k.succ ω
    (fun ω ↦
      (lambda1 G k ω)ᵀ *ᵥ μ[Ynext | mk] ω +
        (lambda3 G k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • Ynext ω' | mk] ω +
        (lambda6 G k ω * stackId n) *ᵥ xk ω + lambda7 G k ω *ᵥ πk ω + vecLambda2 G k ω) =ᵐ[μ]
      fun ω ↦
        riccatiGamma G μ T k ω *ᵥ xk ω + riccatiUpsilon G μ T k ω *ᵥ πk ω +
          riccatiPhi G μ T φ k ω := by
  intro mk xnext Ynext
  have hce0 := condExp_affine_ansatz_ae hw h21 hT hφ k hxk_meas hxk_lp hπk_meas hπk_lp
  have hce1 := condExp_noise_smul_affine_ansatz_ae hw h21 hT hφ k hxk_meas hxk_lp hπk_meas hπk_lp
  filter_upwards [hce0, hce1] with ω h0 h1
  dsimp only [mk, xnext, Ynext] at h0 h1 ⊢
  rw [h0, h1, riccatiGamma_def, riccatiUpsilon_def, riccatiPhi_def]
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  abel

private theorem condExp_dotProduct_of_stronglyMeasurable_right {m0 : MeasurableSpace Ω}
    {y z : Ω → Fin n → ℝ} (hz_m : StronglyMeasurable[m0] z)
    (hy_int : Integrable y μ) (hyz_int : Integrable (fun ω ↦ y ω ⬝ᵥ z ω) μ) :
    μ[fun ω ↦ y ω ⬝ᵥ z ω | m0] =ᵐ[μ] fun ω ↦ μ[y | m0] ω ⬝ᵥ z ω := by
  let Z : Ω → Matrix (Fin 1) (Fin n) ℝ := fun ω ↦ Matrix.of fun _ j ↦ z ω j
  have hZ_m : StronglyMeasurable[m0] Z :=
    stronglyMeasurable_matrix_iff.mpr fun _ j ↦ (stronglyMeasurable_pi_iff.mp hz_m) j
  have hZy_eq : ∀ (v : Fin n → ℝ) (ω : Ω), (Z ω *ᵥ v) 0 = v ⬝ᵥ z ω := fun v ω ↦ by
    simp [Z, Matrix.mulVec, dotProduct_comm]
  have hZy_int : Integrable (fun ω ↦ Z ω *ᵥ y ω) μ :=
    integrable_pi_iff.mpr fun i ↦ by
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have heq : (fun ω ↦ (Z ω *ᵥ y ω) 0) = fun ω ↦ y ω ⬝ᵥ z ω := funext fun ω ↦ hZy_eq (y ω) ω
      rwa [heq]
  have hvec := condExp_mulVec_of_stronglyMeasurable_left (m := m0) hZ_m hZy_int hy_int
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp_condExp_comm (m := m0) hZy_int
  have h1 : μ[fun ω ↦ y ω ⬝ᵥ z ω | m0] =
      μ[⇑(ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)) ∘ fun ω ↦ Z ω *ᵥ y ω | m0] := by
    congr 1 with ω; exact (hZy_eq (y ω) ω).symm
  rw [h1]
  filter_upwards [hproj.symm, hvec] with ω hp hv
  rw [hp, Function.comp_apply, ContinuousLinearMap.proj_apply, hv, hZy_eq]

/-- Conditional-expectation pull-out for the drift-diffusion inner product appearing in both
players' stochastic Hamiltonians. -/
theorem condExp_hamiltonian_core_ae [IsFiniteMeasure μ]
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (k : Fin N)
    {x y : Fin (N + 1) → Ω → (Fin n → ℝ)} {u : Fin N → Ω → (Fin m → ℝ)}
    {v : Fin N → Ω → (Fin l → ℝ)}
    (hx : IsAdmissibleState G.filtration μ x) (hu : IsAdmissibleU G μ u)
    (hv : IsAdmissibleV G μ v) (hy : IsAdmissibleState G.filtration μ y) :
    let mk := G.filtration k.castSucc
    μ[fun ω' ↦
      y k.succ ω' ⬝ᵥ (G.A k ω' *ᵥ x k.castSucc ω' + G.B k ω' *ᵥ u k ω' + G.C k ω' *ᵥ v k ω') +
      (G.noise k ω' • y k.succ ω') ⬝ᵥ
        (G.D k ω' *ᵥ x k.castSucc ω' + G.E k ω' *ᵥ u k ω' + G.F k ω' *ᵥ v k ω') | mk] =ᵐ[μ]
    fun ω ↦
      μ[y k.succ | mk] ω ⬝ᵥ
        (G.A k ω *ᵥ x k.castSucc ω + G.B k ω *ᵥ u k ω + G.C k ω *ᵥ v k ω) +
      μ[fun ω' ↦ G.noise k ω' • y k.succ ω' | mk] ω ⬝ᵥ
        (G.D k ω *ᵥ x k.castSucc ω + G.E k ω *ᵥ u k ω + G.F k ω *ᵥ v k ω) := by
  intro mk
  have ⟨hA, hD, hB, hE, hC, hF, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  have hxk := isAdmissibleState_iff.mp hx k.castSucc
  have huk := isAdmissibleU_iff.mp hu k
  have hvk := isAdmissibleV_iff.mp hv k
  have hyk := (isAdmissibleState_iff.mp hy k.succ).2
  let zdrift : Ω → Fin n → ℝ :=
    fun ω ↦ G.A k ω *ᵥ x k.castSucc ω + G.B k ω *ᵥ u k ω + G.C k ω *ᵥ v k ω
  let zdiff : Ω → Fin n → ℝ :=
    fun ω ↦ G.D k ω *ᵥ x k.castSucc ω + G.E k ω *ᵥ u k ω + G.F k ω *ᵥ v k ω
  have hz0_m : StronglyMeasurable[mk] zdrift :=
    ((stronglyMeasurable_mulVec hA.1 hxk.1).add (stronglyMeasurable_mulVec hB.1 huk.1)).add
      (stronglyMeasurable_mulVec hC.1 hvk.1)
  have hz1_m : StronglyMeasurable[mk] zdiff :=
    ((stronglyMeasurable_mulVec hD.1 hxk.1).add (stronglyMeasurable_mulVec hE.1 huk.1)).add
      (stronglyMeasurable_mulVec hF.1 hvk.1)
  have hz0_lp : MemLp zdrift 2 μ :=
    ((hA.2.mulVec_of_memLp_top_memLp_two hxk.2).add
      (hB.2.mulVec_of_memLp_top_memLp_two huk.2)).add
      (hC.2.mulVec_of_memLp_top_memLp_two hvk.2)
  have hz1_lp : MemLp zdiff 2 μ :=
    ((hD.2.mulVec_of_memLp_top_memLp_two hxk.2).add
      (hE.2.mulVec_of_memLp_top_memLp_two huk.2)).add
      (hF.2.mulVec_of_memLp_top_memLp_two hvk.2)
  have hi0 : Integrable (fun ω ↦ y k.succ ω ⬝ᵥ zdrift ω) μ :=
    hyk.integrable_dotProduct_of_memLp_two hz0_lp
  have hi1 : Integrable (fun ω ↦ (G.noise k ω • y k.succ ω) ⬝ᵥ zdiff ω) μ := by
    have heq : (fun ω ↦ (G.noise k ω • y k.succ ω) ⬝ᵥ zdiff ω) =
        fun ω ↦ y k.succ ω ⬝ᵥ (G.noise k ω • zdiff ω) := by
      funext ω; simp [smul_dotProduct, dotProduct_smul]
    rw [heq]
    exact hyk.integrable_dotProduct_of_memLp_two
      ((hw.hasUnitCondVar k).memLp_two_smul (G.filtration.le k.castSucc) hz1_m hz1_lp)
  have hc0 := condExp_dotProduct_of_stronglyMeasurable_right hz0_m (hyk.integrable one_le_two) hi0
  have hc1 := condExp_dotProduct_of_stronglyMeasurable_right hz1_m
    ((hw.hasUnitCondVar k).integrable_smul_of_memLp_two hyk) hi1
  filter_upwards [condExp_add hi0 hi1 mk, hc0, hc1] with ω hadd h0 h1
  change (μ[(fun ω' ↦ y k.succ ω' ⬝ᵥ zdrift ω') +
      (fun ω' ↦ (G.noise k ω' • y k.succ ω') ⬝ᵥ zdiff ω') | mk]) ω =
    μ[y k.succ | mk] ω ⬝ᵥ zdrift ω + μ[fun ω' ↦ G.noise k ω' • y k.succ ω' | mk] ω ⬝ᵥ zdiff ω
  rw [hadd, Pi.add_apply, h0, h1]

end DecouplingIdentities

end Papers.arxiv_2410_01741
