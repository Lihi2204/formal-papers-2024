module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nordström, Arnaud. G. Malan, "An Energy
   Stable Nonlinear Incompressible Multi-Phase Flow Formulation", arXiv:2406.19525v2,
   https://arxiv.org/abs/2406.19525, DOI: https://doi.org/10.1016/j.jcp.2024.113685. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.Operator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Semi-Discrete Summation-by-Parts Nonlinear Approximation for Incompressible Multi-Phase VOF Flow

Formalization of Section 4 (`A stable straightforward nonlinear numerical approximation`) of Jan
Nordström and Arnaud G. Malan, *An Energy Stable Nonlinear Incompressible Multi-Phase Flow
Formulation* (`arXiv:2406.19525v2`), constructed on Kronecker-product summation-by-parts (SBP)
matrices over rectangular 2D nodal grids `Fin N × Fin M` and 4-component state vectors
`Fin 4 × (Fin N × Fin M) → ℝ`.

## Main declarations

- **Nodal block injection**: `nodalBlockMatrix`, `nodalBlockMatrix_subblock_eq_diagonal`,
  `isSymm_nodalBlockMatrix`, `nodalBlockMatrix_mul_one_kronecker_diagonal`,
  `nodalBlockMatrix_mul_sbpSystemP`.
- **1D and 2D SBP operators**: `IsOneDimSBPOperator`,
  `isOneDimSBPOperator_of_isFSBPOperator`, `gridIdentity`,
  `discreteTildeI`, `gridP`, `sbpSystemP`, `tildeSystemP`, `gridDiff`, `sbpSystemDiff`,
  `gridBoundary`, `sbpSystemBoundary`, `grid_sbp_ibp`, `sbpSystem_sbp_ibp`,
  `dotProduct_gridBoundary_zero_mulVec`, `dotProduct_gridBoundary_one_mulVec`,
  `dotProduct_sbpSystemBoundary_zero_mulVec`, `dotProduct_sbpSystemBoundary_one_mulVec`.
- **Semi-discrete VOF and energy rate**: `discreteVelocity`, `discretePressure`, `discreteA`,
  `discreteB`, `discreteTotalStress`, `discreteFluxS`, `discreteEnergySq`,
  `discreteEnergySq_eq_sum`, `discreteEnergySq_nonneg`, `IsSemiDiscreteVOFAt`,
  `semiDiscrete_energy_intermediate`, `hasDerivAt_discreteEnergySq_of_isSemiDiscreteVOF`,
  `deriv_discreteEnergySq_add_eq_zero_of_isSemiDiscreteVOF`.
- **Discrete viscous dissipation and 2D trapezoidal witness**: `discreteViscousStress`,
  `discrete_viscous_dissipation_eq`, `discrete_viscous_dissipation_nonneg`,
  `isOneDimSBPOperator_trapezoidal`, `trapezoidalCouetteState`, `trapezoidalCouetteStress`,
  `trapezoidalCouette_velocity_nonconst`, `isSemiDiscreteVOFAt_trapezoidalCouette`,
  `trapezoidalCouette_viscous_dissipation_pos`.

## Source correspondence

- `VOF.v21_clean.tex`, Section 4 (lines 439–495):
  - Eq. (4.2) (lines 451–468): `nodalBlockMatrix`, `nodalBlockMatrix_subblock_eq_diagonal`,
    `isSymm_nodalBlockMatrix`, `nodalBlockMatrix_mul_one_kronecker_diagonal`,
    `nodalBlockMatrix_mul_sbpSystemP`.
  - Eqs. (4.1)–(4.2) (lines 446–479): `IsOneDimSBPOperator`,
    `isOneDimSBPOperator_of_isFSBPOperator`, `gridIdentity`,
    `discreteTildeI`, `gridP`, `sbpSystemP`, `tildeSystemP`, `gridDiff`, `sbpSystemDiff`,
    `gridBoundary`, `sbpSystemBoundary`, `grid_sbp_ibp`, `sbpSystem_sbp_ibp`,
    `dotProduct_gridBoundary_zero_mulVec`, `dotProduct_gridBoundary_one_mulVec`,
    `dotProduct_sbpSystemBoundary_zero_mulVec`, `dotProduct_sbpSystemBoundary_one_mulVec`.
  - Eq. (4.1) (lines 446–450): `discreteVelocity`, `discretePressure`, `discreteA`,
    `discreteB`, `discreteTotalStress`, `discreteFluxS`, `IsSemiDiscreteVOFAt`.
  - Eq. (4.3) (lines 482–486): `discreteA_mul_sbpSystemP`,
    `discreteB_mul_sbpSystemP`, `semiDiscrete_energy_intermediate`.
  - Eq. (4.4) (lines 487–491): `discreteEnergySq`, `discreteEnergySq_nonneg`,
    `hasDerivAt_discreteEnergySq_of_isSemiDiscreteVOF`,
    `deriv_discreteEnergySq_add_eq_zero_of_isSemiDiscreteVOF`, `discreteViscousStress`,
    `discrete_viscous_dissipation_eq`, `discrete_viscous_dissipation_nonneg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_19525

open scoped Matrix Kronecker
open NumericalAnalysis.SummationByParts

/-! ### 1. Diagonal Nodal Block-Matrix Injection -/

section NodalBlockMatrix

variable {n N M : ℕ}

/-- Nodal block-matrix injection mapping $C : (\mathrm{Fin}\;N \times \mathrm{Fin}\;M) \to
\mathbb{R}^{n \times n}$ to the block matrix $\mathbf{C}$ with diagonal nodal blocks. -/
def nodalBlockMatrix (C : (Fin N × Fin M) → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × (Fin N × Fin M)) (Fin n × (Fin N × Fin M)) ℝ :=
  Matrix.of fun (a, q₁) (b, q₂) ↦ if q₁ = q₂ then C q₁ a b else 0
theorem nodalBlockMatrix_def (C : (Fin N × Fin M) → Matrix (Fin n) (Fin n) ℝ) :
    nodalBlockMatrix C = Matrix.of fun (a, q₁) (b, q₂) ↦ if q₁ = q₂ then C q₁ a b else 0 := by rfl
@[simp, grind =] theorem nodalBlockMatrix_apply (C : (Fin N × Fin M) → Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n) (q₁ q₂ : Fin N × Fin M) :
    nodalBlockMatrix C (a, q₁) (b, q₂) = if q₁ = q₂ then C q₁ a b else 0 := by rfl

/-- Extracting the $(a, b)$ block of `nodalBlockMatrix C` recovers $\mathrm{diag}(c_{ab}(q))$. -/
theorem nodalBlockMatrix_subblock_eq_diagonal
    (C : (Fin N × Fin M) → Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    Matrix.of (fun q₁ q₂ ↦ nodalBlockMatrix C (a, q₁) (b, q₂)) =
      Matrix.diagonal (fun q ↦ C q a b) := by ext q₁ q₂; simp [Matrix.diagonal_apply]

private lemma nodalBlockMatrix_diagonal (d : (Fin N × Fin M) → Fin n → ℝ) :
    nodalBlockMatrix (fun q ↦ Matrix.diagonal (d q)) =
      Matrix.diagonal (fun x : Fin n × (Fin N × Fin M) ↦ d x.2 x.1) := by
  ext ⟨a, q₁⟩ ⟨b, q₂⟩; simp only [nodalBlockMatrix_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hq : q₁ = q₂
  · subst hq; by_cases hab : a = b <;> simp [hab]
  · simp [hq]

/-- If $C(q)$ is symmetric at every grid node $q$, then `nodalBlockMatrix C` is symmetric. -/
theorem isSymm_nodalBlockMatrix {C : (Fin N × Fin M) → Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ q, (C q).IsSymm) : (nodalBlockMatrix C).IsSymm := by
  ext ⟨a, q₁⟩ ⟨b, q₂⟩; simp only [Matrix.transpose_apply, nodalBlockMatrix_apply]
  by_cases hq : q₂ = q₁
  · subst hq; simp [(hC q₂).apply a b]
  · simp [hq, Ne.symm hq]

/-- Every nodal block matrix commutes with $I_n \otimes \mathrm{diag}(w)$. -/
theorem nodalBlockMatrix_mul_one_kronecker_diagonal
    (C : (Fin N × Fin M) → Matrix (Fin n) (Fin n) ℝ) (w : (Fin N × Fin M) → ℝ) :
    nodalBlockMatrix C * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal w) =
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal w) * nodalBlockMatrix C := by
  have hdiag : ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal w) =
      Matrix.diagonal (fun x : Fin n × (Fin N × Fin M) ↦ w x.2) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]; simp
  rw [hdiag]; ext ⟨a, q₁⟩ ⟨b, q₂⟩; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [nodalBlockMatrix_apply]
  by_cases hq : q₁ = q₂
  · subst hq; exact mul_comm _ _
  · simp [hq]
end NodalBlockMatrix

/-! ### 2. 1D SBP Operators and 2D Kronecker-Product SBP Operators -/

section OneDimSBP

/-- Predicate asserting that $(p, Q, D)$ is a 1D diagonal-norm SBP operator on $N$ nodes:
$p_i > 0$, $Q + Q^T = \mathrm{diag}(-1, 0, \dots, 0, 1)$, and $D = P^{-1} Q$. -/
def IsOneDimSBPOperator {N : ℕ} (p : Fin N → ℝ) (Q D : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ Q + Qᵀ = sbpBoundaryOp N ∧ D = Matrix.diagonal (fun i ↦ (p i)⁻¹) * Q
theorem isOneDimSBPOperator_def {N : ℕ} (p : Fin N → ℝ) (Q D : Matrix (Fin N) (Fin N) ℝ) :
    IsOneDimSBPOperator p Q D = ((∀ i, 0 < p i) ∧ Q + Qᵀ = sbpBoundaryOp N ∧
      D = Matrix.diagonal (fun i ↦ (p i)⁻¹) * Q) := by rfl
@[grind =] theorem isOneDimSBPOperator_iff {N : ℕ} (p : Fin N → ℝ)
    (Q D : Matrix (Fin N) (Fin N) ℝ) :
    IsOneDimSBPOperator p Q D ↔ (∀ i, 0 < p i) ∧ Q + Qᵀ = sbpBoundaryOp N ∧
      D = Matrix.diagonal (fun i ↦ (p i)⁻¹) * Q := by exact Iff.rfl

namespace IsOneDimSBPOperator
variable {N : ℕ} {p : Fin N → ℝ} {Q D : Matrix (Fin N) (Fin N) ℝ}

/-- Strict positivity of every quadrature weight $p_i > 0$. -/
theorem weight_pos (h : IsOneDimSBPOperator p Q D) (i : Fin N) : 0 < p i := h.1 i
/-- Summation-by-parts stiffness identity $Q + Q^T = B_N$. -/
theorem sbp_eq (h : IsOneDimSBPOperator p Q D) : Q + Qᵀ = sbpBoundaryOp N := h.2.1
/-- Representation $D = P^{-1} Q$ of the differentiation matrix. -/
theorem diff_eq (h : IsOneDimSBPOperator p Q D) :
    D = Matrix.diagonal (fun i ↦ (p i)⁻¹) * Q := h.2.2

private lemma diagonal_mul_eq (h : IsOneDimSBPOperator p Q D) : Matrix.diagonal p * D = Q := by
  rw [h.diff_eq, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal,
    show (fun i ↦ p i * (p i)⁻¹) = fun _ ↦ (1 : ℝ) from
      funext fun i ↦ mul_inv_cancel₀ (h.weight_pos i).ne', Matrix.diagonal_one, Matrix.one_mul]

private lemma sbp_matrix_eq (h : IsOneDimSBPOperator p Q D) :
    Matrix.diagonal p * D + Dᵀ * Matrix.diagonal p = sbpBoundaryOp N := by
  have htr : Dᵀ * Matrix.diagonal p = Qᵀ := by
    rw [← h.diagonal_mul_eq, Matrix.transpose_mul, Matrix.diagonal_transpose]
  rw [h.diagonal_mul_eq, htr, h.sbp_eq]

/-- One-dimensional discrete integration by parts for `IsOneDimSBPOperator`. -/
theorem one_dim_ibp (h : IsOneDimSBPOperator p Q D) (u v : Fin N → ℝ) :
    u ⬝ᵥ (Matrix.diagonal p *ᵥ (D *ᵥ v)) =
      -(D *ᵥ u) ⬝ᵥ (Matrix.diagonal p *ᵥ v) + u ⬝ᵥ (sbpBoundaryOp N *ᵥ v) := by
  have hmat := congr_arg (fun M ↦ u ⬝ᵥ (M *ᵥ v)) h.sbp_matrix_eq
  simp only [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec] at hmat
  have htr : u ⬝ᵥ (Dᵀ *ᵥ (Matrix.diagonal p *ᵥ v)) = (D *ᵥ u) ⬝ᵥ (Matrix.diagonal p *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [neg_dotProduct]; linarith

end IsOneDimSBPOperator

/-- Every diagonal-norm function-space SBP operator `IsFSBPOperator F x p D` induces a 1D
algebraic SBP operator `IsOneDimSBPOperator p (stiffnessMatrix p D) D`. -/
theorem isOneDimSBPOperator_of_isFSBPOperator
    {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (h : IsFSBPOperator F x p D) : IsOneDimSBPOperator p (stiffnessMatrix p D) D :=
  ⟨h.weight_pos, h.sbp_eq, h.eq_inv_diagonal_mul_stiffness⟩
end OneDimSBP

section KroneckerSBP

/-- Scalar 2D grid identity matrix $\mathbb{I} = I_x \otimes I_y$. -/
def gridIdentity (N M : ℕ) : Matrix (Fin N × Fin M) (Fin N × Fin M) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)
theorem gridIdentity_def (N M : ℕ) :
    gridIdentity N M = (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ) := by rfl
@[simp, grind =] theorem gridIdentity_eq_one (N M : ℕ) : gridIdentity N M = 1 :=
  Matrix.one_kronecker_one

/-- Four-component singular mass selector $\mathbf{\tilde I} = \mathrm{diag}(1, 1, 1, 0) \otimes
\mathbb{I}$. -/
def discreteTildeI (N M : ℕ) : Matrix (Fin 4 × (Fin N × Fin M)) (Fin 4 × (Fin N × Fin M)) ℝ :=
  Matrix.diagonal (![1, 1, 1, 0] : Fin 4 → ℝ) ⊗ₖ gridIdentity N M
theorem discreteTildeI_def (N M : ℕ) :
    discreteTildeI N M = Matrix.diagonal (![1, 1, 1, 0] : Fin 4 → ℝ) ⊗ₖ gridIdentity N M := by rfl
private lemma discreteTildeI_eq_diagonal (N M : ℕ) : discreteTildeI N M =
    Matrix.diagonal (fun x : Fin 4 × (Fin N × Fin M) ↦ (![1, 1, 1, 0] : Fin 4 → ℝ) x.1) := by
  rw [discreteTildeI_def, gridIdentity_eq_one, ← Matrix.diagonal_one,
    Matrix.diagonal_kronecker_diagonal]; simp
@[simp, grind =] theorem discreteTildeI_apply (N M : ℕ) (a b : Fin 4) (q₁ q₂ : Fin N × Fin M) :
    discreteTildeI N M (a, q₁) (b, q₂) =
      if a = b ∧ q₁ = q₂ then (![1, 1, 1, 0] : Fin 4 → ℝ) a else 0 := by
  simp [discreteTildeI_eq_diagonal, Matrix.diagonal_apply]

section QuadratureAndBoundary
variable {N M : ℕ} (px : Fin N → ℝ) (py : Fin M → ℝ)

/-- Scalar 2D quadrature matrix $\mathbb{P} = P_x \otimes P_y$. -/
def gridP : Matrix (Fin N × Fin M) (Fin N × Fin M) ℝ := Matrix.diagonal px ⊗ₖ Matrix.diagonal py
theorem gridP_def : gridP px py = Matrix.diagonal px ⊗ₖ Matrix.diagonal py := by rfl
private lemma gridP_eq_diagonal :
    gridP px py = Matrix.diagonal (fun q : Fin N × Fin M ↦ px q.1 * py q.2) :=
  Matrix.diagonal_kronecker_diagonal px py
@[simp, grind =] theorem gridP_apply (q₁ q₂ : Fin N × Fin M) :
    gridP px py q₁ q₂ = if q₁ = q₂ then px q₁.1 * py q₁.2 else 0 := by
  rw [gridP_eq_diagonal, Matrix.diagonal_apply]
private lemma isSymm_gridP : (gridP px py).IsSymm := by
  rw [gridP_eq_diagonal]; exact Matrix.isSymm_diagonal _

/-- System 4-component 2D quadrature matrix $\mathbf{P} = I_4 \otimes \mathbb{P}$. -/
def sbpSystemP : Matrix (Fin 4 × (Fin N × Fin M)) (Fin 4 × (Fin N × Fin M)) ℝ :=
  (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ gridP px py
theorem sbpSystemP_def : sbpSystemP px py = (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ gridP px py := by rfl
private lemma sbpSystemP_eq_diagonal : sbpSystemP px py =
    Matrix.diagonal (fun x : Fin 4 × (Fin N × Fin M) ↦ px x.2.1 * py x.2.2) := by
  rw [sbpSystemP_def, gridP_eq_diagonal, ← Matrix.diagonal_one,
    Matrix.diagonal_kronecker_diagonal]; simp
@[simp, grind =] theorem sbpSystemP_apply (a b : Fin 4) (q₁ q₂ : Fin N × Fin M) :
    sbpSystemP px py (a, q₁) (b, q₂) = if a = b ∧ q₁ = q₂ then px q₁.1 * py q₁.2 else 0 := by
  simp [sbpSystemP_eq_diagonal, Matrix.diagonal_apply]
private lemma isSymm_sbpSystemP : (sbpSystemP px py).IsSymm := by
  rw [sbpSystemP_eq_diagonal]; exact Matrix.isSymm_diagonal _

/-- Modified singular quadrature matrix $\mathbf{\tilde P} = \mathbf{P} \mathbf{\tilde I}$. -/
def tildeSystemP : Matrix (Fin 4 × (Fin N × Fin M)) (Fin 4 × (Fin N × Fin M)) ℝ :=
  sbpSystemP px py * discreteTildeI N M
theorem tildeSystemP_def : tildeSystemP px py = sbpSystemP px py * discreteTildeI N M := by rfl
private lemma tildeSystemP_eq_diagonal : tildeSystemP px py =
    Matrix.diagonal (fun x : Fin 4 × (Fin N × Fin M) ↦
      (px x.2.1 * py x.2.2) * (![1, 1, 1, 0] : Fin 4 → ℝ) x.1) := by
  rw [tildeSystemP_def, sbpSystemP_eq_diagonal, discreteTildeI_eq_diagonal,
    Matrix.diagonal_mul_diagonal]
@[simp, grind =] theorem tildeSystemP_apply (a b : Fin 4) (q₁ q₂ : Fin N × Fin M) :
    tildeSystemP px py (a, q₁) (b, q₂) =
      if a = b ∧ q₁ = q₂ then (px q₁.1 * py q₁.2) * (![1, 1, 1, 0] : Fin 4 → ℝ) a else 0 := by
  simp [tildeSystemP_eq_diagonal, Matrix.diagonal_apply]
private lemma isSymm_tildeSystemP : (tildeSystemP px py).IsSymm := by
  rw [tildeSystemP_eq_diagonal]; exact Matrix.isSymm_diagonal _

/-- Scalar 2D directional SBP boundary quadrature matrices $\mathbb{B}_{x_j}$. -/
def gridBoundary (j : Fin 2) : Matrix (Fin N × Fin M) (Fin N × Fin M) ℝ := match j with
  | 0 => sbpBoundaryOp N ⊗ₖ Matrix.diagonal py | 1 => Matrix.diagonal px ⊗ₖ sbpBoundaryOp M
theorem gridBoundary_def (j : Fin 2) : gridBoundary px py j = match j with
  | 0 => sbpBoundaryOp N ⊗ₖ Matrix.diagonal py | 1 => Matrix.diagonal px ⊗ₖ sbpBoundaryOp M :=
  by rfl
@[simp, grind =] theorem gridBoundary_zero :
    gridBoundary px py 0 = sbpBoundaryOp N ⊗ₖ Matrix.diagonal py := by rfl
@[simp, grind =] theorem gridBoundary_one :
    gridBoundary px py 1 = Matrix.diagonal px ⊗ₖ sbpBoundaryOp M := by rfl

/-- Four-component 2D directional SBP boundary matrices $\mathbf{B}_{x_j} = I_4 \otimes
\mathbb{B}_{x_j}$. -/
def sbpSystemBoundary (j : Fin 2) : Matrix (Fin 4 × (Fin N × Fin M)) (Fin 4 × (Fin N × Fin M)) ℝ :=
  (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ gridBoundary px py j
theorem sbpSystemBoundary_def (j : Fin 2) :
    sbpSystemBoundary px py j = (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ gridBoundary px py j := by rfl
@[simp, grind =] theorem sbpSystemBoundary_apply (j : Fin 2) (a b : Fin 4) (q₁ q₂ : Fin N × Fin M) :
    sbpSystemBoundary px py j (a, q₁) (b, q₂) =
      if a = b then gridBoundary px py j q₁ q₂ else 0 := by
  simp [sbpSystemBoundary_def, Matrix.one_apply]
end QuadratureAndBoundary

/-- Commutation of every 4-component nodal block matrix with $\mathbf{P} = I_4 \otimes
\mathbb{P}$. -/
theorem nodalBlockMatrix_mul_sbpSystemP {N M : ℕ}
    (C : (Fin N × Fin M) → Matrix (Fin 4) (Fin 4) ℝ) (px : Fin N → ℝ) (py : Fin M → ℝ) :
    nodalBlockMatrix C * sbpSystemP px py = sbpSystemP px py * nodalBlockMatrix C := by
  rw [sbpSystemP_def, gridP_eq_diagonal]
  exact nodalBlockMatrix_mul_one_kronecker_diagonal C (fun q ↦ px q.1 * py q.2)

section DiffOperators
variable {N M : ℕ} (Dx : Matrix (Fin N) (Fin N) ℝ) (Dy : Matrix (Fin M) (Fin M) ℝ)

/-- Scalar 2D directional SBP differentiation matrices $\mathbb{D}_{x_j}$. -/
def gridDiff (j : Fin 2) : Matrix (Fin N × Fin M) (Fin N × Fin M) ℝ := match j with
  | 0 => Dx ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ) | 1 => (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ Dy
theorem gridDiff_def (j : Fin 2) : gridDiff Dx Dy j = match j with
  | 0 => Dx ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ) | 1 => (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ Dy := by rfl
@[simp, grind =] theorem gridDiff_zero : gridDiff Dx Dy 0 = Dx ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ) :=
  by rfl
@[simp, grind =] theorem gridDiff_one : gridDiff Dx Dy 1 = (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ Dy :=
  by rfl

/-- Four-component 2D directional SBP differentiation matrices $\mathbf{D}_{x_j} = I_4 \otimes
\mathbb{D}_{x_j}$. -/
def sbpSystemDiff (j : Fin 2) : Matrix (Fin 4 × (Fin N × Fin M)) (Fin 4 × (Fin N × Fin M)) ℝ :=
  (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ gridDiff Dx Dy j
theorem sbpSystemDiff_def (j : Fin 2) :
    sbpSystemDiff Dx Dy j = (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ gridDiff Dx Dy j := by rfl
@[simp, grind =] theorem sbpSystemDiff_apply (j : Fin 2) (a b : Fin 4) (q₁ q₂ : Fin N × Fin M) :
    sbpSystemDiff Dx Dy j (a, q₁) (b, q₂) = if a = b then gridDiff Dx Dy j q₁ q₂ else 0 := by
  simp [sbpSystemDiff_def, Matrix.one_apply]
end DiffOperators

private lemma one_kronecker_mulVec_apply {n N M : ℕ} (G : Matrix (Fin N × Fin M) (Fin N × Fin M) ℝ)
    (V : Fin n × (Fin N × Fin M) → ℝ) (a : Fin n) (q : Fin N × Fin M) :
    (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ G) *ᵥ V) (a, q) = (G *ᵥ fun q' ↦ V (a, q')) q := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [Matrix.mulVec, dotProduct]
  · intro b _ hba; simp [Ne.symm hba]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma ibp_of_sbp_matrix {ι : Type*} [Fintype ι] {P D B : Matrix ι ι ℝ}
    (hmat : P * D + Dᵀ * P = B) (u v : ι → ℝ) :
    u ⬝ᵥ (P *ᵥ (D *ᵥ v)) = -(D *ᵥ u) ⬝ᵥ (P *ᵥ v) + u ⬝ᵥ (B *ᵥ v) := by
  have h := congr_arg (fun M ↦ u ⬝ᵥ (M *ᵥ v)) hmat
  simp only [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec] at h
  have htr : u ⬝ᵥ (Dᵀ *ᵥ (P *ᵥ v)) = (D *ᵥ u) ⬝ᵥ (P *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [neg_dotProduct]; linarith

section TwoDimIBP

variable {N M : ℕ} {px : Fin N → ℝ} {py : Fin M → ℝ}
  {Qx Dx : Matrix (Fin N) (Fin N) ℝ} {Qy Dy : Matrix (Fin M) (Fin M) ℝ}

private lemma gridP_mul_gridDiff_add_transpose
    (hpx : IsOneDimSBPOperator px Qx Dx) (hpy : IsOneDimSBPOperator py Qy Dy) (j : Fin 2) :
    gridP px py * gridDiff Dx Dy j + (gridDiff Dx Dy j)ᵀ * gridP px py = gridBoundary px py j := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · rw [gridP_def, gridDiff_zero, gridBoundary_zero, ← Matrix.kroneckerMap_transpose,
      Matrix.transpose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, ← Matrix.add_kronecker, hpx.sbp_matrix_eq]
  · rw [gridP_def, gridDiff_one, gridBoundary_one, ← Matrix.kroneckerMap_transpose,
      Matrix.transpose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, ← Matrix.kronecker_add, hpy.sbp_matrix_eq]

private lemma sbpSystemP_mul_sbpSystemDiff_add_transpose
    (hpx : IsOneDimSBPOperator px Qx Dx) (hpy : IsOneDimSBPOperator py Qy Dy) (j : Fin 2) :
    sbpSystemP px py * sbpSystemDiff Dx Dy j + (sbpSystemDiff Dx Dy j)ᵀ * sbpSystemP px py =
      sbpSystemBoundary px py j := by
  rw [sbpSystemP_def, sbpSystemDiff_def, sbpSystemBoundary_def, ← Matrix.kroneckerMap_transpose,
    Matrix.transpose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ← Matrix.kronecker_add, gridP_mul_gridDiff_add_transpose hpx hpy j]

/-- Scalar 2D summation-by-parts integration-by-parts identity:
$\vec u^T \mathbb{P} \mathbb{D}_{x_j} \vec v = -(\mathbb{D}_{x_j} \vec u)^T \mathbb{P} \vec v +
\vec u^T \mathbb{B}_{x_j} \vec v$. -/
theorem grid_sbp_ibp (hpx : IsOneDimSBPOperator px Qx Dx) (hpy : IsOneDimSBPOperator py Qy Dy)
    (j : Fin 2) (u v : Fin N × Fin M → ℝ) :
    u ⬝ᵥ (gridP px py *ᵥ (gridDiff Dx Dy j *ᵥ v)) =
      -(gridDiff Dx Dy j *ᵥ u) ⬝ᵥ (gridP px py *ᵥ v) + u ⬝ᵥ (gridBoundary px py j *ᵥ v) :=
  ibp_of_sbp_matrix (gridP_mul_gridDiff_add_transpose hpx hpy j) u v

/-- System 4-component 2D summation-by-parts integration-by-parts identity:
$\vec U^T \mathbf{P} \mathbf{D}_{x_j} \vec V = -(\mathbf{D}_{x_j} \vec U)^T \mathbf{P} \vec V +
\vec U^T \mathbf{B}_{x_j} \vec V$. -/
theorem sbpSystem_sbp_ibp (hpx : IsOneDimSBPOperator px Qx Dx) (hpy : IsOneDimSBPOperator py Qy Dy)
    (j : Fin 2) (U V : Fin 4 × (Fin N × Fin M) → ℝ) :
    U ⬝ᵥ (sbpSystemP px py *ᵥ (sbpSystemDiff Dx Dy j *ᵥ V)) =
      -(sbpSystemDiff Dx Dy j *ᵥ U) ⬝ᵥ (sbpSystemP px py *ᵥ V) +
        U ⬝ᵥ (sbpSystemBoundary px py j *ᵥ V) :=
  ibp_of_sbp_matrix (sbpSystemP_mul_sbpSystemDiff_add_transpose hpx hpy j) U V

end TwoDimIBP

/-- Explicit vertical-edge quadrature formula for $\vec u^T \mathbb{B}_{x_1} \vec v$ when
$N \ge 2$, integrating $u v$ with weights $p_y$ along right ($r = N - 1$) minus left ($r = 0$)
domain boundaries. -/
theorem dotProduct_gridBoundary_zero_mulVec {N M : ℕ} (hN : 2 ≤ N)
    (px : Fin N → ℝ) (py : Fin M → ℝ) (u v : Fin N × Fin M → ℝ) :
    u ⬝ᵥ (gridBoundary px py 0 *ᵥ v) = ∑ k : Fin M, py k *
      (u (⟨N - 1, by omega⟩, k) * v (⟨N - 1, by omega⟩, k) -
        u (⟨0, by omega⟩, k) * v (⟨0, by omega⟩, k)) := by
  have hNpos : 0 < N := by omega
  simp only [gridBoundary_zero, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hslice := (sbpBoundaryOp_dotProduct_mulVec N (fun r ↦ u (r, k)) (fun r ↦ v (r, k))).trans
    (boundary_bilinear_eq hNpos (fun r ↦ u (r, k)) (fun r ↦ v (r, k)))
  simp only [dotProduct, Matrix.mulVec] at hslice
  rw [← hslice, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r' _ ↦ by ring

/-- Explicit horizontal-edge quadrature formula for $\vec u^T \mathbb{B}_{x_2} \vec v$ when
$M \ge 2$, integrating $u v$ with weights $p_x$ along top ($k = M - 1$) minus bottom ($k = 0$)
domain boundaries. -/
theorem dotProduct_gridBoundary_one_mulVec {N M : ℕ} (hM : 2 ≤ M)
    (px : Fin N → ℝ) (py : Fin M → ℝ) (u v : Fin N × Fin M → ℝ) :
    u ⬝ᵥ (gridBoundary px py 1 *ᵥ v) = ∑ r : Fin N, px r *
      (u (r, ⟨M - 1, by omega⟩) * v (r, ⟨M - 1, by omega⟩) -
        u (r, ⟨0, by omega⟩) * v (r, ⟨0, by omega⟩)) := by
  have hMpos : 0 < M := by omega
  simp only [gridBoundary_one, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
    Matrix.kronecker_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hslice := (sbpBoundaryOp_dotProduct_mulVec M (fun k ↦ u (r, k)) (fun k ↦ v (r, k))).trans
    (boundary_bilinear_eq hMpos (fun k ↦ u (r, k)) (fun k ↦ v (r, k)))
  simp only [dotProduct, Matrix.mulVec] at hslice
  rw [← hslice, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : (∑ r' : Fin N, ∑ k' : Fin M,
      (Matrix.diagonal px r r' * sbpBoundaryOp M k k') * v (r', k')) =
      px r * ∑ k' : Fin M, sbpBoundaryOp M k k' * v (r, k') := by
    rw [Finset.sum_eq_single r]
    · simp only [Matrix.diagonal_apply_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k' _ ↦ by ring
    · intro r' _ hr'; simp [Ne.symm hr']
    · intro hr; exact absurd (Finset.mem_univ r) hr
  rw [hinner]; ring

/-- System 4-component vertical-edge quadrature formula for $\vec U^T \mathbf{B}_{x_1} \vec V$
when $N \ge 2$. -/
theorem dotProduct_sbpSystemBoundary_zero_mulVec {N M : ℕ} (hN : 2 ≤ N)
    (px : Fin N → ℝ) (py : Fin M → ℝ) (U V : Fin 4 × (Fin N × Fin M) → ℝ) :
    U ⬝ᵥ (sbpSystemBoundary px py 0 *ᵥ V) = ∑ a : Fin 4, ∑ k : Fin M, py k *
      (U (a, (⟨N - 1, by omega⟩, k)) * V (a, (⟨N - 1, by omega⟩, k)) -
        U (a, (⟨0, by omega⟩, k)) * V (a, (⟨0, by omega⟩, k))) := by
  rw [sbpSystemBoundary_def, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← dotProduct_gridBoundary_zero_mulVec hN px py (fun q ↦ U (a, q)) (fun q ↦ V (a, q)),
    dotProduct]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [one_kronecker_mulVec_apply]

/-- System 4-component horizontal-edge quadrature formula for $\vec U^T \mathbf{B}_{x_2} \vec V$
when $M \ge 2$. -/
theorem dotProduct_sbpSystemBoundary_one_mulVec {N M : ℕ} (hM : 2 ≤ M)
    (px : Fin N → ℝ) (py : Fin M → ℝ) (U V : Fin 4 × (Fin N × Fin M) → ℝ) :
    U ⬝ᵥ (sbpSystemBoundary px py 1 *ᵥ V) = ∑ a : Fin 4, ∑ r : Fin N, px r *
      (U (a, (r, ⟨M - 1, by omega⟩)) * V (a, (r, ⟨M - 1, by omega⟩)) -
        U (a, (r, ⟨0, by omega⟩)) * V (a, (r, ⟨0, by omega⟩))) := by
  rw [sbpSystemBoundary_def, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← dotProduct_gridBoundary_one_mulVec hM px py (fun q ↦ U (a, q)) (fun q ↦ V (a, q)),
    dotProduct]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [one_kronecker_mulVec_apply]

end KroneckerSBP

/-! ### 3. Semi-Discrete VOF System and Semi-Discrete Energy Rate -/

section SemiDiscreteEnergy

variable {N M : ℕ}

/-- Nodal velocity components $u_i(q) = \phi_{i+1}(q) / \phi_0(q)$ ($i \in \mathrm{Fin}\;2$). -/
noncomputable def discreteVelocity (Φ : Fin 4 × (Fin N × Fin M) → ℝ)
    (i : Fin 2) (q : Fin N × Fin M) : ℝ := Φ (⟨i.1 + 1, by omega⟩, q) / Φ (0, q)
theorem discreteVelocity_def (Φ : Fin 4 × (Fin N × Fin M) → ℝ) (i : Fin 2) (q : Fin N × Fin M) :
    discreteVelocity Φ i q = Φ (⟨i.1 + 1, by omega⟩, q) / Φ (0, q) := by rfl
@[simp, grind =] theorem discreteVelocity_zero (Φ : Fin 4 × (Fin N × Fin M) → ℝ)
    (q : Fin N × Fin M) : discreteVelocity Φ 0 q = Φ (1, q) / Φ (0, q) := by rfl
@[simp, grind =] theorem discreteVelocity_one (Φ : Fin 4 × (Fin N × Fin M) → ℝ)
    (q : Fin N × Fin M) : discreteVelocity Φ 1 q = Φ (2, q) / Φ (0, q) := by rfl

/-- Nodal pressure $p(q) = \phi_3(q)$ recovered from the fourth component of $\vec\Phi$. -/
def discretePressure (Φ : Fin 4 × (Fin N × Fin M) → ℝ) (q : Fin N × Fin M) : ℝ := Φ (3, q)
theorem discretePressure_def (Φ : Fin 4 × (Fin N × Fin M) → ℝ) :
    discretePressure Φ = fun q ↦ Φ (3, q) := by rfl
@[simp, grind =] theorem discretePressure_apply (Φ : Fin 4 × (Fin N × Fin M) → ℝ)
    (q : Fin N × Fin M) : discretePressure Φ q = Φ (3, q) := by rfl

/-- Nodal convective block matrix $\mathbf{A}_j$ injecting $\mathrm{diag}(u_j, u_j, u_j, 0)$. -/
def discreteA (u : Fin 2 → (Fin N × Fin M) → ℝ) (j : Fin 2) :
    Matrix (Fin 4 × (Fin N × Fin M)) (Fin 4 × (Fin N × Fin M)) ℝ :=
  nodalBlockMatrix fun q ↦ Matrix.diagonal ![u j q, u j q, u j q, 0]
theorem discreteA_def (u : Fin 2 → (Fin N × Fin M) → ℝ) (j : Fin 2) :
    discreteA u j = nodalBlockMatrix fun q ↦ Matrix.diagonal ![u j q, u j q, u j q, 0] := by rfl
private lemma discreteA_eq_diagonal (u : Fin 2 → (Fin N × Fin M) → ℝ) (j : Fin 2) :
    discreteA u j = Matrix.diagonal (fun x : Fin 4 × (Fin N × Fin M) ↦
      ![u j x.2, u j x.2, u j x.2, 0] x.1) := nodalBlockMatrix_diagonal _
@[simp, grind =] theorem discreteA_apply (u : Fin 2 → (Fin N × Fin M) → ℝ) (j : Fin 2)
    (a b : Fin 4) (q₁ q₂ : Fin N × Fin M) : discreteA u j (a, q₁) (b, q₂) =
      if q₁ = q₂ then Matrix.diagonal ![u j q₁, u j q₁, u j q₁, 0] a b else 0 := by rfl
/-- Symmetry of the nodal convective matrix $\mathbf{A}_j$. -/
theorem isSymm_discreteA (u : Fin 2 → (Fin N × Fin M) → ℝ) (j : Fin 2) : (discreteA u j).IsSymm :=
  isSymm_nodalBlockMatrix fun _ ↦ Matrix.isSymm_diagonal _
/-- Commutation $\mathbf{A}_j \mathbf{P} = \mathbf{P} \mathbf{A}_j$. -/
theorem discreteA_mul_sbpSystemP (u : Fin 2 → (Fin N × Fin M) → ℝ) (j : Fin 2)
    (px : Fin N → ℝ) (py : Fin M → ℝ) :
    discreteA u j * sbpSystemP px py = sbpSystemP px py * discreteA u j :=
  nodalBlockMatrix_mul_sbpSystemP _ px py

/-- Nodal scaling block matrix $\mathbf{B}$ injecting $\mathrm{diag}(0, 1/\phi_0, 1/\phi_0, 1)$. -/
noncomputable def discreteB (φ₀ : (Fin N × Fin M) → ℝ) :
    Matrix (Fin 4 × (Fin N × Fin M)) (Fin 4 × (Fin N × Fin M)) ℝ :=
  nodalBlockMatrix fun q ↦ Matrix.diagonal ![0, 1 / φ₀ q, 1 / φ₀ q, 1]
theorem discreteB_def (φ₀ : (Fin N × Fin M) → ℝ) :
    discreteB φ₀ = nodalBlockMatrix fun q ↦ Matrix.diagonal ![0, 1 / φ₀ q, 1 / φ₀ q, 1] := by rfl
private lemma discreteB_eq_diagonal (φ₀ : (Fin N × Fin M) → ℝ) :
    discreteB φ₀ = Matrix.diagonal (fun x : Fin 4 × (Fin N × Fin M) ↦
      ![0, 1 / φ₀ x.2, 1 / φ₀ x.2, 1] x.1) := nodalBlockMatrix_diagonal _
@[simp, grind =] theorem discreteB_apply (φ₀ : (Fin N × Fin M) → ℝ)
    (a b : Fin 4) (q₁ q₂ : Fin N × Fin M) : discreteB φ₀ (a, q₁) (b, q₂) =
      if q₁ = q₂ then Matrix.diagonal ![0, 1 / φ₀ q₁, 1 / φ₀ q₁, 1] a b else 0 := by rfl
/-- Symmetry of the nodal scaling matrix $\mathbf{B}$. -/
theorem isSymm_discreteB (φ₀ : (Fin N × Fin M) → ℝ) : (discreteB φ₀).IsSymm :=
  isSymm_nodalBlockMatrix fun _ ↦ Matrix.isSymm_diagonal _
/-- Commutation $\mathbf{B} \mathbf{P} = \mathbf{P} \mathbf{B}$. -/
theorem discreteB_mul_sbpSystemP (φ₀ : (Fin N × Fin M) → ℝ)
    (px : Fin N → ℝ) (py : Fin M → ℝ) :
    discreteB φ₀ * sbpSystemP px py = sbpSystemP px py * discreteB φ₀ :=
  nodalBlockMatrix_mul_sbpSystemP _ px py

section Flux
variable (τStar : Fin 2 → Fin 2 → (Fin N × Fin M) → ℝ) (p : (Fin N × Fin M) → ℝ)
/-- Nodal total Cauchy stress $\tau_{ij}(q) = \tau^*_{ij}(q) - \delta_{ij} p(q)$. -/
def discreteTotalStress (i j : Fin 2) (q : Fin N × Fin M) : ℝ :=
  τStar i j q - if i = j then p q else 0
theorem discreteTotalStress_def (i j : Fin 2) (q : Fin N × Fin M) :
    discreteTotalStress τStar p i j q = τStar i j q - if i = j then p q else 0 := by rfl
@[grind =] theorem discreteTotalStress_apply (i j : Fin 2) (q : Fin N × Fin M) :
    discreteTotalStress τStar p i j q = τStar i j q - if i = j then p q else 0 := by rfl
variable (u : Fin 2 → (Fin N × Fin M) → ℝ) (j : Fin 2)
/-- Discrete right-hand-side flux vector $\mathbf{S}_j = (0, \tau_{1j}, \tau_{2j}, -u_j)^T$. -/
def discreteFluxS : Fin 4 × (Fin N × Fin M) → ℝ :=
  fun (a, q) ↦ ![0, discreteTotalStress τStar p 0 j q, discreteTotalStress τStar p 1 j q, -u j q] a
theorem discreteFluxS_def : discreteFluxS τStar p u j = fun (a, q) ↦
  ![0, discreteTotalStress τStar p 0 j q, discreteTotalStress τStar p 1 j q, -u j q] a := by rfl
@[simp, grind =] theorem discreteFluxS_zero (q : Fin N × Fin M) :
    discreteFluxS τStar p u j (0, q) = 0 := by rfl
@[simp, grind =] theorem discreteFluxS_one (q : Fin N × Fin M) :
    discreteFluxS τStar p u j (1, q) = discreteTotalStress τStar p 0 j q := by rfl
@[simp, grind =] theorem discreteFluxS_two (q : Fin N × Fin M) :
    discreteFluxS τStar p u j (2, q) = discreteTotalStress τStar p 1 j q := by rfl
@[simp, grind =] theorem discreteFluxS_three (q : Fin N × Fin M) :
    discreteFluxS τStar p u j (3, q) = -u j q := by rfl
end Flux

/-- Squared discrete energy seminorm $\|\vec\Phi\|_{\mathbf{\tilde P}}^2 = \vec\Phi^T
\mathbf{\tilde P} \vec\Phi$. -/
def discreteEnergySq (px : Fin N → ℝ) (py : Fin M → ℝ) (Φ : Fin 4 × (Fin N × Fin M) → ℝ) : ℝ :=
  Φ ⬝ᵥ (tildeSystemP px py *ᵥ Φ)
theorem discreteEnergySq_def (px : Fin N → ℝ) (py : Fin M → ℝ)
    (Φ : Fin 4 × (Fin N × Fin M) → ℝ) :
    discreteEnergySq px py Φ = Φ ⬝ᵥ (tildeSystemP px py *ᵥ Φ) := by rfl

/-- Nodal quadrature expansion $\|\vec\Phi\|_{\mathbf{\tilde P}}^2 = \sum_q p_x(q_1) p_y(q_2)
(\phi_0(q)^2 + \phi_1(q)^2 + \phi_2(q)^2)$. -/
theorem discreteEnergySq_eq_sum (px : Fin N → ℝ) (py : Fin M → ℝ)
    (Φ : Fin 4 × (Fin N × Fin M) → ℝ) :
    discreteEnergySq px py Φ =
      ∑ q : Fin N × Fin M, px q.1 * py q.2 * (Φ (0, q) ^ 2 + Φ (1, q) ^ 2 + Φ (2, q) ^ 2) := by
  rw [discreteEnergySq_def, tildeSystemP_eq_diagonal, dotProduct, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Matrix.mulVec_diagonal, Fin.sum_univ_four]; dsimp; ring

/-- Non-negativity $0 \le \|\vec\Phi\|_{\mathbf{\tilde P}}^2$ when $p_x, p_y \ge 0$. -/
theorem discreteEnergySq_nonneg {px : Fin N → ℝ} {py : Fin M → ℝ}
    (hpx : ∀ r, 0 ≤ px r) (hpy : ∀ k, 0 ≤ py k) (Φ : Fin 4 × (Fin N × Fin M) → ℝ) :
    0 ≤ discreteEnergySq px py Φ := by
  rw [discreteEnergySq_eq_sum]
  exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (mul_nonneg (hpx q.1) (hpy q.2)) (by positivity)

section SemiDiscretePDE
variable (Dx : Matrix (Fin N) (Fin N) ℝ) (Dy : Matrix (Fin M) (Fin M) ℝ)
  (Φ : ℝ → Fin 4 × (Fin N × Fin M) → ℝ) (τStar : ℝ → Fin 2 → Fin 2 → (Fin N × Fin M) → ℝ) (t : ℝ)

/-- Predicate asserting that $(\vec\Phi, \tau^*)$ solves the semi-discrete skew-symmetric
multi-phase VOF system at time $t$, with differentiability in time and
strictly positive square-root density $\phi_0(t, q) > 0$ at every grid node. -/
def IsSemiDiscreteVOFAt : Prop :=
  DifferentiableAt ℝ Φ t ∧ (∀ q : Fin N × Fin M, 0 < Φ t (0, q)) ∧
    discreteTildeI N M *ᵥ deriv Φ t + (1 / 2 : ℝ) • ∑ j : Fin 2,
      (sbpSystemDiff Dx Dy j *ᵥ (discreteA (discreteVelocity (Φ t)) j *ᵥ Φ t) +
        discreteA (discreteVelocity (Φ t)) j *ᵥ (sbpSystemDiff Dx Dy j *ᵥ Φ t)) =
      discreteB (fun q ↦ Φ t (0, q)) *ᵥ ∑ j : Fin 2, (sbpSystemDiff Dx Dy j *ᵥ
        discreteFluxS (τStar t) (discretePressure (Φ t)) (discreteVelocity (Φ t)) j)
theorem isSemiDiscreteVOFAt_def : IsSemiDiscreteVOFAt Dx Dy Φ τStar t =
    (DifferentiableAt ℝ Φ t ∧ (∀ q : Fin N × Fin M, 0 < Φ t (0, q)) ∧
      discreteTildeI N M *ᵥ deriv Φ t + (1 / 2 : ℝ) • ∑ j : Fin 2,
        (sbpSystemDiff Dx Dy j *ᵥ (discreteA (discreteVelocity (Φ t)) j *ᵥ Φ t) +
          discreteA (discreteVelocity (Φ t)) j *ᵥ (sbpSystemDiff Dx Dy j *ᵥ Φ t)) =
        discreteB (fun q ↦ Φ t (0, q)) *ᵥ ∑ j : Fin 2, (sbpSystemDiff Dx Dy j *ᵥ
          discreteFluxS (τStar t) (discretePressure (Φ t)) (discreteVelocity (Φ t)) j)) := by rfl
@[grind =] theorem isSemiDiscreteVOFAt_iff : IsSemiDiscreteVOFAt Dx Dy Φ τStar t ↔
    DifferentiableAt ℝ Φ t ∧ (∀ q : Fin N × Fin M, 0 < Φ t (0, q)) ∧
      discreteTildeI N M *ᵥ deriv Φ t + (1 / 2 : ℝ) • ∑ j : Fin 2,
        (sbpSystemDiff Dx Dy j *ᵥ (discreteA (discreteVelocity (Φ t)) j *ᵥ Φ t) +
          discreteA (discreteVelocity (Φ t)) j *ᵥ (sbpSystemDiff Dx Dy j *ᵥ Φ t)) =
        discreteB (fun q ↦ Φ t (0, q)) *ᵥ ∑ j : Fin 2, (sbpSystemDiff Dx Dy j *ᵥ
          discreteFluxS (τStar t) (discretePressure (Φ t)) (discreteVelocity (Φ t)) j) :=
  by exact Iff.rfl
end SemiDiscretePDE

namespace IsSemiDiscreteVOFAt
variable {Dx : Matrix (Fin N) (Fin N) ℝ} {Dy : Matrix (Fin M) (Fin M) ℝ}
  {Φ : ℝ → Fin 4 × (Fin N × Fin M) → ℝ} {τStar : ℝ → Fin 2 → Fin 2 → (Fin N × Fin M) → ℝ} {t : ℝ}
/-- Time differentiability of the nodal state trajectory $\vec\Phi$ at $t$. -/
theorem differentiableAt (h : IsSemiDiscreteVOFAt Dx Dy Φ τStar t) : DifferentiableAt ℝ Φ t := h.1
/-- Strict positivity $\phi_0(t, q) > 0$ at every grid node $q$. -/
theorem phi0_pos (h : IsSemiDiscreteVOFAt Dx Dy Φ τStar t) (q : Fin N × Fin M) :
    0 < Φ t (0, q) := h.2.1 q
/-- Semi-discrete skew-symmetric VOF balance equation at time $t$. -/
theorem eq (h : IsSemiDiscreteVOFAt Dx Dy Φ τStar t) :
    discreteTildeI N M *ᵥ deriv Φ t + (1 / 2 : ℝ) • ∑ j : Fin 2,
      (sbpSystemDiff Dx Dy j *ᵥ (discreteA (discreteVelocity (Φ t)) j *ᵥ Φ t) +
        discreteA (discreteVelocity (Φ t)) j *ᵥ (sbpSystemDiff Dx Dy j *ᵥ Φ t)) =
      discreteB (fun q ↦ Φ t (0, q)) *ᵥ ∑ j : Fin 2, (sbpSystemDiff Dx Dy j *ᵥ
        discreteFluxS (τStar t) (discretePressure (Φ t)) (discreteVelocity (Φ t)) j) := h.2.2
end IsSemiDiscreteVOFAt

/-- Intermediate semi-discrete energy equation, obtained by left
multiplication of the semi-discrete VOF equation by $2 \vec\Phi^T \mathbf{P}$ and commuting
$\mathbf{A}_j$ and $\mathbf{B}$ past $\mathbf{P}$. -/
theorem semiDiscrete_energy_intermediate (px : Fin N → ℝ) (py : Fin M → ℝ)
    {Dx : Matrix (Fin N) (Fin N) ℝ} {Dy : Matrix (Fin M) (Fin M) ℝ}
    {Φ : ℝ → Fin 4 × (Fin N × Fin M) → ℝ} {τStar : ℝ → Fin 2 → Fin 2 → (Fin N × Fin M) → ℝ}
    {t : ℝ} (hVOF : IsSemiDiscreteVOFAt Dx Dy Φ τStar t) :
    2 * (Φ t ⬝ᵥ (sbpSystemP px py *ᵥ (discreteTildeI N M *ᵥ deriv Φ t))) +
      ∑ j : Fin 2, Φ t ⬝ᵥ
        ((sbpSystemP px py * sbpSystemDiff Dx Dy j * discreteA (discreteVelocity (Φ t)) j +
            discreteA (discreteVelocity (Φ t)) j * sbpSystemP px py *
              sbpSystemDiff Dx Dy j) *ᵥ Φ t) =
      2 * ∑ j : Fin 2, Φ t ⬝ᵥ
        ((discreteB (fun q ↦ Φ t (0, q)) * sbpSystemP px py * sbpSystemDiff Dx Dy j) *ᵥ
          discreteFluxS (τStar t) (discretePressure (Φ t)) (discreteVelocity (Φ t)) j) := by
  have hpde := congr_arg (fun V ↦ 2 * (Φ t ⬝ᵥ (sbpSystemP px py *ᵥ V))) hVOF.eq
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hpde
  have hconv : (Φ t ⬝ᵥ (sbpSystemP px py *ᵥ ∑ j : Fin 2,
      (sbpSystemDiff Dx Dy j *ᵥ (discreteA (discreteVelocity (Φ t)) j *ᵥ Φ t) +
        discreteA (discreteVelocity (Φ t)) j *ᵥ (sbpSystemDiff Dx Dy j *ᵥ Φ t)))) =
      ∑ j : Fin 2, Φ t ⬝ᵥ ((sbpSystemP px py * sbpSystemDiff Dx Dy j *
          discreteA (discreteVelocity (Φ t)) j + discreteA (discreteVelocity (Φ t)) j *
          sbpSystemP px py * sbpSystemDiff Dx Dy j) *ᵥ Φ t) := by
    rw [Matrix.mulVec_sum, dotProduct_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_add, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← discreteA_mul_sbpSystemP (discreteVelocity (Φ t)) j px py]
  have hrhs : (Φ t ⬝ᵥ (sbpSystemP px py *ᵥ (discreteB (fun q ↦ Φ t (0, q)) *ᵥ ∑ j : Fin 2,
      (sbpSystemDiff Dx Dy j *ᵥ
        discreteFluxS (τStar t) (discretePressure (Φ t)) (discreteVelocity (Φ t)) j)))) =
      ∑ j : Fin 2, Φ t ⬝ᵥ ((discreteB (fun q ↦ Φ t (0, q)) * sbpSystemP px py *
        sbpSystemDiff Dx Dy j) *ᵥ
        discreteFluxS (τStar t) (discretePressure (Φ t)) (discreteVelocity (Φ t)) j) := by
    rw [Matrix.mulVec_mulVec, ← discreteB_mul_sbpSystemP (fun q ↦ Φ t (0, q)) px py,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_sum, Matrix.mulVec_sum, dotProduct_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hconv, hrhs] at hpde; linarith

private lemma dotProduct_mulVec_of_isSymm {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (v w : ι → ℝ) : v ⬝ᵥ (A *ᵥ w) = (A *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]

private lemma hasDerivAt_quadForm_of_isSymm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) {Φ : ℝ → ι → ℝ} {t : ℝ} (hΦ : DifferentiableAt ℝ Φ t) :
    HasDerivAt (fun s ↦ Φ s ⬝ᵥ (M *ᵥ Φ s)) (2 * (Φ t ⬝ᵥ (M *ᵥ deriv Φ t))) t := by
  have hcomp : ∀ i : ι, HasDerivAt (fun s ↦ Φ s i) (deriv Φ t i) t :=
    hasDerivAt_pi.mp hΦ.hasDerivAt
  have hexp : (fun s ↦ Φ s ⬝ᵥ (M *ᵥ Φ s)) = fun s ↦ ∑ i : ι, ∑ j : ι, M i j * (Φ s i * Φ s j) := by
    ext s; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp]
  convert (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      ((hcomp i).mul (hcomp j)).const_mul (M i j)) using 1
  have hsplit : (∑ i : ι, ∑ j : ι, M i j * (deriv Φ t i * Φ t j + Φ t i * deriv Φ t j)) =
      (∑ i : ι, ∑ j : ι, M i j * (deriv Φ t i * Φ t j)) +
        ∑ i : ι, ∑ j : ι, M i j * (Φ t i * deriv Φ t j) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hswap : (∑ i : ι, ∑ j : ι, M i j * (deriv Φ t i * Φ t j)) =
      ∑ i : ι, ∑ j : ι, M i j * (Φ t i * deriv Φ t j) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM.apply i j]; ring
  have hdot : Φ t ⬝ᵥ (M *ᵥ deriv Φ t) = ∑ i : ι, ∑ j : ι, M i j * (Φ t i * deriv Φ t j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, hswap, hdot]; ring

section EnergyRate
variable {px : Fin N → ℝ} {py : Fin M → ℝ}
  {Qx Dx : Matrix (Fin N) (Fin N) ℝ} {Qy Dy : Matrix (Fin M) (Fin M) ℝ}

private lemma convective_split_sbp_eq_boundary
    (hpx : IsOneDimSBPOperator px Qx Dx) (hpy : IsOneDimSBPOperator py Qy Dy)
    (u : Fin 2 → (Fin N × Fin M) → ℝ) (Φ : Fin 4 × (Fin N × Fin M) → ℝ) (j : Fin 2) :
    Φ ⬝ᵥ ((sbpSystemP px py * sbpSystemDiff Dx Dy j * discreteA u j +
        discreteA u j * sbpSystemP px py * sbpSystemDiff Dx Dy j) *ᵥ Φ) =
      Φ ⬝ᵥ ((sbpSystemBoundary px py j * discreteA u j) *ᵥ Φ) := by
  rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hibp := sbpSystem_sbp_ibp hpx hpy j Φ (discreteA u j *ᵥ Φ)
  have hcancel : Φ ⬝ᵥ (discreteA u j *ᵥ (sbpSystemP px py *ᵥ (sbpSystemDiff Dx Dy j *ᵥ Φ))) =
      (sbpSystemDiff Dx Dy j *ᵥ Φ) ⬝ᵥ (sbpSystemP px py *ᵥ (discreteA u j *ᵥ Φ)) := by
    rw [dotProduct_mulVec_of_isSymm (isSymm_discreteA u j),
      dotProduct_mulVec_of_isSymm (isSymm_sbpSystemP px py), dotProduct_comm]
  rw [hibp, hcancel, neg_dotProduct, ← Matrix.mulVec_mulVec]; ring

private lemma rhs_flux_sbp_reduction
    (hpx : IsOneDimSBPOperator px Qx Dx) (hpy : IsOneDimSBPOperator py Qy Dy)
    (Φ : Fin 4 × (Fin N × Fin M) → ℝ) (τStar : Fin 2 → Fin 2 → (Fin N × Fin M) → ℝ) :
    (∑ j : Fin 2, Φ ⬝ᵥ
      ((discreteB (fun q ↦ Φ (0, q)) * sbpSystemP px py * sbpSystemDiff Dx Dy j) *ᵥ
        discreteFluxS τStar (discretePressure Φ) (discreteVelocity Φ) j)) =
      -(∑ i : Fin 2, ∑ j : Fin 2,
          (gridDiff Dx Dy j *ᵥ discreteVelocity Φ i) ⬝ᵥ (gridP px py *ᵥ τStar i j)) +
        ∑ i : Fin 2, ∑ j : Fin 2,
          discreteVelocity Φ i ⬝ᵥ
            (gridBoundary px py j *ᵥ discreteTotalStress τStar (discretePressure Φ) i j) := by
  let u := discreteVelocity Φ
  let p := discretePressure Φ
  let S := discreteFluxS τStar p u
  have hBΦ : (fun a : Fin 4 ↦ fun q : Fin N × Fin M ↦
      (discreteB (fun q' ↦ Φ (0, q')) *ᵥ Φ) (a, q)) = ![0, u 0, u 1, p] := by
    ext a q
    obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
    · simp [discreteB_eq_diagonal, Matrix.mulVec_diagonal]
    · simp [discreteB_eq_diagonal, Matrix.mulVec_diagonal, u, discreteVelocity_zero, inv_mul_eq_div]
    · simp [discreteB_eq_diagonal, Matrix.mulVec_diagonal, u, discreteVelocity_one, inv_mul_eq_div]
    · simp [discreteB_eq_diagonal, Matrix.mulVec_diagonal, p, discretePressure_apply]
  have hterm (j : Fin 2) :
      Φ ⬝ᵥ ((discreteB (fun q ↦ Φ (0, q)) * sbpSystemP px py * sbpSystemDiff Dx Dy j) *ᵥ S j) =
        (∑ i : Fin 2, u i ⬝ᵥ
          (gridP px py *ᵥ (gridDiff Dx Dy j *ᵥ discreteTotalStress τStar p i j))) -
          p ⬝ᵥ (gridP px py *ᵥ (gridDiff Dx Dy j *ᵥ u j)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_of_isSymm (isSymm_discreteB (fun q ↦ Φ (0, q))),
      dotProduct, Fintype.sum_prod_type]
    have hfour : (∑ a : Fin 4, ∑ q : Fin N × Fin M,
        (discreteB (fun q' ↦ Φ (0, q')) *ᵥ Φ) (a, q) *
          (sbpSystemP px py *ᵥ (sbpSystemDiff Dx Dy j *ᵥ S j)) (a, q)) =
        ∑ a : Fin 4, (![0, u 0, u 1, p] a) ⬝ᵥ
          (gridP px py *ᵥ (gridDiff Dx Dy j *ᵥ fun q ↦ S j (a, q))) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← congr_fun hBΦ a, dotProduct]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [sbpSystemP_def, one_kronecker_mulVec_apply]
      congr 2; ext q'; rw [sbpSystemDiff_def, one_kronecker_mulVec_apply]
    rw [hfour, Fin.sum_univ_four]
    have hs1 : (fun q ↦ S j (1, q)) = discreteTotalStress τStar p 0 j := rfl
    have hs2 : (fun q ↦ S j (2, q)) = discreteTotalStress τStar p 1 j := rfl
    have hs3 : (fun q ↦ S j (3, q)) = -u j := rfl
    dsimp
    rw [hs1, hs2, hs3, zero_dotProduct, Matrix.mulVec_neg, Matrix.mulVec_neg, dotProduct_neg,
      Fin.sum_univ_two]; ring
  have hibp_stress (i j : Fin 2) :
      u i ⬝ᵥ (gridP px py *ᵥ (gridDiff Dx Dy j *ᵥ discreteTotalStress τStar p i j)) =
        -((gridDiff Dx Dy j *ᵥ u i) ⬝ᵥ (gridP px py *ᵥ τStar i j)) +
          (if i = j then (gridDiff Dx Dy j *ᵥ u i) ⬝ᵥ (gridP px py *ᵥ p) else 0) +
          u i ⬝ᵥ (gridBoundary px py j *ᵥ discreteTotalStress τStar p i j) := by
    rw [grid_sbp_ibp hpx hpy j (u i) (discreteTotalStress τStar p i j), neg_dotProduct]
    by_cases hij : i = j
    · nth_rw 1 [show discreteTotalStress τStar p i j = τStar i j - p from
        funext fun q ↦ by simp [discreteTotalStress_apply, hij]]
      rw [Matrix.mulVec_sub, dotProduct_sub]; simp [hij]; ring
    · nth_rw 1 [show discreteTotalStress τStar p i j = τStar i j from
        funext fun q ↦ by simp [discreteTotalStress_apply, hij]]; simp [hij]
  have hp_symm (j : Fin 2) : p ⬝ᵥ (gridP px py *ᵥ (gridDiff Dx Dy j *ᵥ u j)) =
      (gridDiff Dx Dy j *ᵥ u j) ⬝ᵥ (gridP px py *ᵥ p) := by
    rw [dotProduct_mulVec_of_isSymm (isSymm_gridP px py), dotProduct_comm]
  change (∑ j : Fin 2, Φ ⬝ᵥ
      ((discreteB (fun q ↦ Φ (0, q)) * sbpSystemP px py * sbpSystemDiff Dx Dy j) *ᵥ S j)) = _
  simp only [Fin.sum_univ_two, Fin.isValue, hterm, hibp_stress, hp_symm, ↓reduceIte,
    one_ne_zero, zero_ne_one]; ring

/-- **Final Semi-Discrete Energy Rate Theorem**: for any solution
$(\vec\Phi, \tau^*)$ of the semi-discrete skew-symmetric VOF system with 1D diagonal-norm SBP
operators $(p_x, Q_x, D_x)$ and $(p_y, Q_y, D_y)$, $\|\vec\Phi(s)\|_{\mathbf{\tilde P}}^2$ has
exact time derivative $-\bigl(2 \sum_{i,j} (\mathbb{D}_{x_j} \vec u_i)^T \mathbb{P} \vec\tau^*_{ij}
+ \sum_j \vec\Phi^T (\mathbf{B}_{x_j} \mathbf{A}_j) \vec\Phi - 2 \sum_{i,j} \vec u_i^T
\mathbb{B}_{x_j} \vec\tau_{ij}\bigr)$. -/
theorem hasDerivAt_discreteEnergySq_of_isSemiDiscreteVOF {Φ : ℝ → Fin 4 × (Fin N × Fin M) → ℝ}
    {τStar : ℝ → Fin 2 → Fin 2 → (Fin N × Fin M) → ℝ} {t : ℝ}
    (hpx : IsOneDimSBPOperator px Qx Dx) (hpy : IsOneDimSBPOperator py Qy Dy)
    (hVOF : IsSemiDiscreteVOFAt Dx Dy Φ τStar t) :
    HasDerivAt (fun s ↦ discreteEnergySq px py (Φ s))
      (-(2 * ∑ i : Fin 2, ∑ j : Fin 2,
          (gridDiff Dx Dy j *ᵥ discreteVelocity (Φ t) i) ⬝ᵥ (gridP px py *ᵥ τStar t i j) +
        (∑ j : Fin 2,
          Φ t ⬝ᵥ ((sbpSystemBoundary px py j * discreteA (discreteVelocity (Φ t)) j) *ᵥ Φ t)) -
        2 * ∑ i : Fin 2, ∑ j : Fin 2, discreteVelocity (Φ t) i ⬝ᵥ (gridBoundary px py j *ᵥ
          discreteTotalStress (τStar t) (discretePressure (Φ t)) i j))) t := by
  have hderiv : HasDerivAt (fun s ↦ discreteEnergySq px py (Φ s))
      (2 * (Φ t ⬝ᵥ (tildeSystemP px py *ᵥ deriv Φ t))) t :=
    hasDerivAt_quadForm_of_isSymm (isSymm_tildeSystemP px py) hVOF.differentiableAt
  convert hderiv using 1
  have hinter := semiDiscrete_energy_intermediate px py hVOF
  have htime : 2 * (Φ t ⬝ᵥ (tildeSystemP px py *ᵥ deriv Φ t)) =
      2 * (Φ t ⬝ᵥ (sbpSystemP px py *ᵥ (discreteTildeI N M *ᵥ deriv Φ t))) := by
    rw [tildeSystemP_def, Matrix.mulVec_mulVec]
  have hconv : (∑ j : Fin 2, Φ t ⬝ᵥ
      ((sbpSystemP px py * sbpSystemDiff Dx Dy j * discreteA (discreteVelocity (Φ t)) j +
          discreteA (discreteVelocity (Φ t)) j * sbpSystemP px py *
            sbpSystemDiff Dx Dy j) *ᵥ Φ t)) =
      ∑ j : Fin 2,
        Φ t ⬝ᵥ ((sbpSystemBoundary px py j * discreteA (discreteVelocity (Φ t)) j) *ᵥ Φ t) :=
    Finset.sum_congr rfl fun j _ ↦
      convective_split_sbp_eq_boundary hpx hpy (discreteVelocity (Φ t)) (Φ t) j
  rw [← htime, hconv, rhs_flux_sbp_reduction hpx hpy (Φ t) (τStar t)] at hinter; linarith

/-- Equation form of the final semi-discrete energy rate. -/
theorem deriv_discreteEnergySq_add_eq_zero_of_isSemiDiscreteVOF
    {Φ : ℝ → Fin 4 × (Fin N × Fin M) → ℝ}
    {τStar : ℝ → Fin 2 → Fin 2 → (Fin N × Fin M) → ℝ} {t : ℝ}
    (hpx : IsOneDimSBPOperator px Qx Dx) (hpy : IsOneDimSBPOperator py Qy Dy)
    (hVOF : IsSemiDiscreteVOFAt Dx Dy Φ τStar t) :
    deriv (fun s ↦ discreteEnergySq px py (Φ s)) t +
      2 * ∑ i : Fin 2, ∑ j : Fin 2,
        (gridDiff Dx Dy j *ᵥ discreteVelocity (Φ t) i) ⬝ᵥ (gridP px py *ᵥ τStar t i j) +
      (∑ j : Fin 2,
        Φ t ⬝ᵥ ((sbpSystemBoundary px py j * discreteA (discreteVelocity (Φ t)) j) *ᵥ Φ t)) -
      2 * ∑ i : Fin 2, ∑ j : Fin 2, discreteVelocity (Φ t) i ⬝ᵥ (gridBoundary px py j *ᵥ
        discreteTotalStress (τStar t) (discretePressure (Φ t)) i j) = 0 := by
  have hd := (hasDerivAt_discreteEnergySq_of_isSemiDiscreteVOF hpx hpy hVOF).deriv; linarith
end EnergyRate
end SemiDiscreteEnergy

/-! ### 4. Discrete Viscous Stress and Non-Degenerate 2D Trapezoidal SBP Witness -/

section ViscousDissipationAndWitness
section ConstitutiveLaw
variable {N M : ℕ} (Dx : Matrix (Fin N) (Fin N) ℝ) (Dy : Matrix (Fin M) (Fin M) ℝ)
  (μ : (Fin N × Fin M) → ℝ) (u : Fin 2 → (Fin N × Fin M) → ℝ)
/-- Discrete Newtonian viscous stress $\tau^*_{ij} = \mu (\mathbb{D}_{x_j} u_i + \mathbb{D}_{x_i}
u_j)$. -/
def discreteViscousStress (i j : Fin 2) (q : Fin N × Fin M) : ℝ :=
  μ q * ((gridDiff Dx Dy j *ᵥ u i) q + (gridDiff Dx Dy i *ᵥ u j) q)
theorem discreteViscousStress_def (i j : Fin 2) (q : Fin N × Fin M) :
    discreteViscousStress Dx Dy μ u i j q =
      μ q * ((gridDiff Dx Dy j *ᵥ u i) q + (gridDiff Dx Dy i *ᵥ u j) q) := by rfl
@[grind =] theorem discreteViscousStress_apply (i j : Fin 2) (q : Fin N × Fin M) :
    discreteViscousStress Dx Dy μ u i j q =
      μ q * ((gridDiff Dx Dy j *ᵥ u i) q + (gridDiff Dx Dy i *ᵥ u j) q) := by rfl
/-- Symmetry $\tau^*_{ij}(q) = \tau^*_{ji}(q)$ of the discrete viscous stress tensor. -/
theorem discreteViscousStress_symm (i j : Fin 2) (q : Fin N × Fin M) :
    discreteViscousStress Dx Dy μ u i j q = discreteViscousStress Dx Dy μ u j i q := by
  simp only [discreteViscousStress_apply]; ring
end ConstitutiveLaw

/-- Nodal sum-of-squares decomposition of the discrete volumetric viscous dissipation. -/
theorem discrete_viscous_dissipation_eq {N M : ℕ} (px : Fin N → ℝ) (py : Fin M → ℝ)
    (Dx : Matrix (Fin N) (Fin N) ℝ) (Dy : Matrix (Fin M) (Fin M) ℝ)
    (μ : (Fin N × Fin M) → ℝ) (u : Fin 2 → (Fin N × Fin M) → ℝ) :
    2 * ∑ i : Fin 2, ∑ j : Fin 2,
        (gridDiff Dx Dy j *ᵥ u i) ⬝ᵥ (gridP px py *ᵥ discreteViscousStress Dx Dy μ u i j) =
      2 * ∑ q : Fin N × Fin M, px q.1 * py q.2 * μ q *
        (2 * (gridDiff Dx Dy 0 *ᵥ u 0) q ^ 2 + 2 * (gridDiff Dx Dy 1 *ᵥ u 1) q ^ 2 +
          ((gridDiff Dx Dy 1 *ᵥ u 0) q + (gridDiff Dx Dy 0 *ᵥ u 1) q) ^ 2) := by
  congr 1; simp only [gridP_eq_diagonal, dotProduct, Matrix.mulVec_diagonal,
    discreteViscousStress_apply, Fin.sum_univ_two, Fin.isValue, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Non-negativity of the discrete viscous dissipation under $p_x, p_y \ge 0$ and $\mu \ge 0$. -/
theorem discrete_viscous_dissipation_nonneg {N M : ℕ} {px : Fin N → ℝ} {py : Fin M → ℝ}
    {Dx : Matrix (Fin N) (Fin N) ℝ} {Dy : Matrix (Fin M) (Fin M) ℝ}
    {μ : (Fin N × Fin M) → ℝ} (hpx : ∀ r, 0 ≤ px r) (hpy : ∀ k, 0 ≤ py k)
    (hμ : ∀ q, 0 ≤ μ q) (u : Fin 2 → (Fin N × Fin M) → ℝ) :
    0 ≤ 2 * ∑ i : Fin 2, ∑ j : Fin 2,
      (gridDiff Dx Dy j *ᵥ u i) ⬝ᵥ (gridP px py *ᵥ discreteViscousStress Dx Dy μ u i j) := by
  rw [discrete_viscous_dissipation_eq]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun q _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (mul_nonneg (hpx q.1) (hpy q.2)) (hμ q)) (by positivity)

/-- Concrete 1D SBP witness obtained directly from `isFSBPOperator_trapezoidal`. -/
theorem isOneDimSBPOperator_trapezoidal :
    IsOneDimSBPOperator trapezoidalWeights
      (stiffnessMatrix trapezoidalWeights trapezoidalDiff) trapezoidalDiff :=
  isOneDimSBPOperator_of_isFSBPOperator isFSBPOperator_trapezoidal

/-- Steady plane Couette shear-flow state $\vec\Phi(t) = (1, y, 0, 0)^T$ on `Fin 2 × Fin 2`. -/
def trapezoidalCouetteState : ℝ → Fin 4 × (Fin 2 × Fin 2) → ℝ :=
  fun _ (a, (_, k)) ↦ ![1, trapezoidalGrid k, 0, 0] a
theorem trapezoidalCouetteState_def :
    trapezoidalCouetteState = fun _ (a, (_, k)) ↦ ![1, trapezoidalGrid k, 0, 0] a := by rfl
@[simp, grind =] theorem trapezoidalCouetteState_apply (s : ℝ) (a : Fin 4) (q : Fin 2 × Fin 2) :
    trapezoidalCouetteState s (a, q) = ![1, trapezoidalGrid q.2, 0, 0] a := by rfl

/-- Discrete Newtonian viscous stress for `trapezoidalCouetteState` at $\mu \equiv 1$. -/
noncomputable def trapezoidalCouetteStress : ℝ → Fin 2 → Fin 2 → (Fin 2 × Fin 2) → ℝ :=
  fun s ↦ discreteViscousStress trapezoidalDiff trapezoidalDiff (fun _ ↦ 1)
    (discreteVelocity (trapezoidalCouetteState s))
theorem trapezoidalCouetteStress_def : trapezoidalCouetteStress =
    fun s ↦ discreteViscousStress trapezoidalDiff trapezoidalDiff (fun _ ↦ 1)
      (discreteVelocity (trapezoidalCouetteState s)) := by rfl
theorem trapezoidalCouetteStress_apply (s : ℝ) (i j : Fin 2) (q : Fin 2 × Fin 2) :
    trapezoidalCouetteStress s i j q =
      discreteViscousStress trapezoidalDiff trapezoidalDiff (fun _ ↦ 1)
        (discreteVelocity (trapezoidalCouetteState s)) i j q := by rfl

/-- The Couette horizontal velocity field on `Fin 2 × Fin 2` is genuinely non-constant across grid
nodes ($u_1(0, 0) = 0 \ne 1 = u_1(0, 1)$). -/
theorem trapezoidalCouette_velocity_nonconst (t : ℝ) :
    discreteVelocity (trapezoidalCouetteState t) 0 (0, 0) ≠
      discreteVelocity (trapezoidalCouetteState t) 0 (0, 1) := by
  simp [discreteVelocity_zero, trapezoidalGrid_def]

private lemma gridDiff_zero_indep_first (g : Fin 2 → ℝ) :
    gridDiff trapezoidalDiff trapezoidalDiff 0 *ᵥ (fun q : Fin 2 × Fin 2 ↦ g q.2) = 0 := by
  ext ⟨r, k⟩; simp [gridDiff_zero, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_two, trapezoidalDiff_def, Matrix.one_apply]
private lemma gridDiff_one_indep_second (g : Fin 2 → ℝ) :
    gridDiff trapezoidalDiff trapezoidalDiff 1 *ᵥ (fun q : Fin 2 × Fin 2 ↦ g q.1) = 0 := by
  ext ⟨r, k⟩; simp [gridDiff_one, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_two, trapezoidalDiff_def, Matrix.one_apply]
private lemma gridDiff_one_trapezoidalGrid :
    gridDiff trapezoidalDiff trapezoidalDiff 1 *ᵥ
      (fun q : Fin 2 × Fin 2 ↦ trapezoidalGrid q.2) = fun _ ↦ 1 := by
  ext ⟨r, k⟩; fin_cases r <;> fin_cases k <;> simp [gridDiff_one, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two, trapezoidalDiff_def, trapezoidalGrid_def,
    Matrix.one_apply]
private lemma sbpSystemDiff_zero_eq_zero_of_indep_first {V : Fin 4 × (Fin 2 × Fin 2) → ℝ}
    (hV : ∀ a : Fin 4, ∃ g : Fin 2 → ℝ, ∀ q : Fin 2 × Fin 2, V (a, q) = g q.2) :
    sbpSystemDiff trapezoidalDiff trapezoidalDiff 0 *ᵥ V = 0 := by
  ext ⟨a, q⟩; obtain ⟨g, hg⟩ := hV a
  rw [sbpSystemDiff_def, one_kronecker_mulVec_apply,
    show (fun q' ↦ V (a, q')) = fun q' ↦ g q'.2 from funext hg]
  exact congr_fun (gridDiff_zero_indep_first g) q
private lemma sbpSystemDiff_one_eq_zero_of_indep_second {V : Fin 4 × (Fin 2 × Fin 2) → ℝ}
    (hV : ∀ a : Fin 4, ∃ g : Fin 2 → ℝ, ∀ q : Fin 2 × Fin 2, V (a, q) = g q.1) :
    sbpSystemDiff trapezoidalDiff trapezoidalDiff 1 *ᵥ V = 0 := by
  ext ⟨a, q⟩; obtain ⟨g, hg⟩ := hV a
  rw [sbpSystemDiff_def, one_kronecker_mulVec_apply,
    show (fun q' ↦ V (a, q')) = fun q' ↦ g q'.1 from funext hg]
  exact congr_fun (gridDiff_one_indep_second g) q
private lemma couette_u0 (t : ℝ) :
    discreteVelocity (trapezoidalCouetteState t) 0 = fun q ↦ trapezoidalGrid q.2 := by
  ext q; simp [discreteVelocity_zero]
private lemma couette_u1 (t : ℝ) : discreteVelocity (trapezoidalCouetteState t) 1 = 0 := by
  ext q; simp [discreteVelocity_one]

/-- Non-vacuity witness: the Couette shear flow on the $2 \times 2$ trapezoidal SBP grid satisfies
the full nonlinear semi-discrete VOF system `IsSemiDiscreteVOFAt` at every time $t \in \mathbb{R}$.
-/
theorem isSemiDiscreteVOFAt_trapezoidalCouette (t : ℝ) :
    IsSemiDiscreteVOFAt trapezoidalDiff trapezoidalDiff
      trapezoidalCouetteState trapezoidalCouetteStress t := by
  refine ⟨differentiableAt_const _, fun _ ↦ by simp, ?_⟩
  have hp : discretePressure (trapezoidalCouetteState t) = 0 := by ext q; simp
  have hA1 : discreteA (discreteVelocity (trapezoidalCouetteState t)) 1 = 0 := by
    rw [discreteA_eq_diagonal, couette_u1]; ext ⟨a, q₁⟩ ⟨b, q₂⟩
    obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
    all_goals simp [Matrix.diagonal_apply]
  have hD0_state :
      sbpSystemDiff trapezoidalDiff trapezoidalDiff 0 *ᵥ trapezoidalCouetteState t = 0 :=
    sbpSystemDiff_zero_eq_zero_of_indep_first fun a ↦
      ⟨fun k ↦ ![1, trapezoidalGrid k, 0, 0] a, fun _ ↦ rfl⟩
  have hD0_A0 : sbpSystemDiff trapezoidalDiff trapezoidalDiff 0 *ᵥ
      (discreteA (discreteVelocity (trapezoidalCouetteState t)) 0 *ᵥ
        trapezoidalCouetteState t) = 0 :=
    sbpSystemDiff_zero_eq_zero_of_indep_first fun a ↦
      ⟨fun k ↦ ![trapezoidalGrid k, trapezoidalGrid k, trapezoidalGrid k, 0] a *
        ![1, trapezoidalGrid k, 0, 0] a, fun _ ↦ by
        rw [discreteA_eq_diagonal, Matrix.mulVec_diagonal, couette_u0]; rfl⟩
  have htau01 (q : Fin 2 × Fin 2) : trapezoidalCouetteStress t 0 1 q = 1 := by
    rw [trapezoidalCouetteStress_apply, discreteViscousStress_apply, couette_u0, couette_u1,
      gridDiff_one_trapezoidalGrid, Matrix.mulVec_zero]; simp
  have hS0 : sbpSystemDiff trapezoidalDiff trapezoidalDiff 0 *ᵥ
      discreteFluxS (trapezoidalCouetteStress t) (discretePressure (trapezoidalCouetteState t))
        (discreteVelocity (trapezoidalCouetteState t)) 0 = 0 := by
    refine sbpSystemDiff_zero_eq_zero_of_indep_first fun a ↦ ?_
    obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
    · exact ⟨fun _ ↦ 0, fun _ ↦ rfl⟩
    · exact ⟨fun _ ↦ 0, fun q ↦ by
        rw [discreteFluxS_one, discreteTotalStress_apply, trapezoidalCouetteStress_apply,
          discreteViscousStress_apply, couette_u0, gridDiff_zero_indep_first, hp]; simp⟩
    · exact ⟨fun _ ↦ 1, fun q ↦ by
        rw [discreteFluxS_two, discreteTotalStress_apply, trapezoidalCouetteStress_apply,
          discreteViscousStress_symm, ← trapezoidalCouetteStress_apply, htau01 q, hp]; simp⟩
    · exact ⟨fun k ↦ -trapezoidalGrid k, fun q ↦ by simp [congr_fun (couette_u0 t) q]⟩
  have hS1 : sbpSystemDiff trapezoidalDiff trapezoidalDiff 1 *ᵥ
      discreteFluxS (trapezoidalCouetteStress t) (discretePressure (trapezoidalCouetteState t))
        (discreteVelocity (trapezoidalCouetteState t)) 1 = 0 := by
    refine sbpSystemDiff_one_eq_zero_of_indep_second fun a ↦ ?_
    obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
    · exact ⟨fun _ ↦ 0, fun _ ↦ rfl⟩
    · exact ⟨fun _ ↦ 1, fun q ↦ by simp [discreteTotalStress_apply, hp, htau01 q]⟩
    · exact ⟨fun _ ↦ 0, fun q ↦ by
        rw [discreteFluxS_two, discreteTotalStress_apply, trapezoidalCouetteStress_apply,
          discreteViscousStress_apply, couette_u1, hp]; simp⟩
    · exact ⟨fun _ ↦ 0, fun q ↦ by simp [congr_fun (couette_u1 t) q]⟩
  have hderiv : deriv trapezoidalCouetteState t = 0 := deriv_const t _
  rw [hderiv, Matrix.mulVec_zero, zero_add, Fin.sum_univ_two,
    Fin.sum_univ_two, hD0_A0, hD0_state, hA1, hS0, hS1]; simp

/-- Strict positivity (`= 2 > 0`) of the discrete viscous dissipation on the $2 \times 2$
trapezoidal SBP Couette shear-flow witness. -/
theorem trapezoidalCouette_viscous_dissipation_pos (t : ℝ) :
    0 < 2 * ∑ i : Fin 2, ∑ j : Fin 2,
      (gridDiff trapezoidalDiff trapezoidalDiff j *ᵥ
        discreteVelocity (trapezoidalCouetteState t) i) ⬝ᵥ
        (gridP trapezoidalWeights trapezoidalWeights *ᵥ trapezoidalCouetteStress t i j) := by
  suffices 2 * ∑ i : Fin 2, ∑ j : Fin 2, (gridDiff trapezoidalDiff trapezoidalDiff j *ᵥ
      discreteVelocity (trapezoidalCouetteState t) i) ⬝ᵥ
      (gridP trapezoidalWeights trapezoidalWeights *ᵥ trapezoidalCouetteStress t i j) = 2 by
    linarith
  rw [trapezoidalCouetteStress_def, discrete_viscous_dissipation_eq, couette_u0, couette_u1,
    gridDiff_zero_indep_first, gridDiff_one_trapezoidalGrid, Matrix.mulVec_zero, Matrix.mulVec_zero]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, trapezoidalWeights_def,
    Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
end ViscousDissipationAndWitness

end Papers.arxiv_2406_19525
