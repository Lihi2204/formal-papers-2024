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

public import PaperLib.Analysis.PDE.Biharmonic

/-!
# Boundary Rotation, Block Congruence Diagonalization, and Weak SAT Boundary Conditions

Continuous boundary analysis for the energy-stable incompressible multi-phase volume-of-fluid
formulation of Nordström and Malan (`arXiv:2406.19525v2`, Section 3): normal-tangential rotation
$N(n)$ and projection $R_1(n)$, $6 \times 6$ block congruence diagonalization into
$(\Lambda_1, W_1)$ and $(\Lambda_2, W_2)$, inflow-outflow eigenvalue signs and weak Simultaneous
Approximation Term (SAT) bounds, and solid-wall trace operators $R_2 = P_e T_r S_c$, $T_1, T_2$
with penalty cancellation and velocity-forcing accuracy.

## Main declarations

- **Geometry & rotated flux**: `rotMatrixN`, `rotMatrixN_transpose_mul_self`,
  `rotMatrixN_mul_transpose_self`, `dotProduct_rotMatrixN_mulVec`, `normalVel`, `tangentialVel`,
  `rotMatrixN_mulVec_eq`, `normalVel_sq_add_tangentialVel_sq`, `projMatrixR1`,
  `projMatrixR1_mul_transpose`, `mulVec_projMatrixR1_transpose_injective`, `rotatedStatePhi1`,
  `viscousTractionVec`, `rotatedTractionVec`, `boundaryStatePhi2`, `boundaryMatrixA`,
  `boundaryMatrixB`, `boundaryTermBT`, `cartesian_boundary_integrand_eq_boundaryTermBT`.
- **Block congruence diagonalization**: `blockBoundaryMatrix`, `boundaryTermBT_eq_blockQuadratic`,
  `upperBlockRot`, `upperBlockRotInv`, `upperBlockRot_mul_inv`, `upperBlockRotInv_mul`,
  `upperBlockRot_congruence_blockBoundaryMatrix`, `blockQuadratic_eq_rot_mul_inv`,
  `blockQuadratic_eq_congruence`, `charLambda1`, `charLambda2`, `charVecW1`, `charVecW2`,
  `blockQuadratic_eq_schurDiag`, `blockQuadratic_eq_charDiag`, `boundaryTermBT_eq_schurDiag`,
  `boundaryTermBT_eq_charDiag`, `charVecW1_eq_explicit`, `charVecW2_eq_explicit`.
- **Inflow-outflow SAT estimates**: `charVecW1_quad_neg_of_inflow`,
  `charVecW2_quad_nonneg_of_inflow`, `charVecW2_zero`, `charVecW2_quad_nonpos_of_outflow`,
  `charVecW2_quad_neg_iff_of_outflow`, `charVecW1_quad_pos_of_outflow`, `incomingW`, `outgoingW`,
  `incomingLambda`, `outgoingLambda`, `sqrtAbsIncomingLambda`, `inflowOutflowBC`,
  `augmentedBoundaryTerm`, `matrix_penalty_term_eq`, `augmentedBoundaryTerm_matrix_penalty_eq`,
  `augmentedBoundaryTerm_eq_sat2`, `augmentedBoundaryTerm_one_eq_sat3`,
  `neg_dotProduct_le_augmentedBoundaryTerm_one`,
  `neg_dotProduct_le_boundaryTermBT_add_sat_penalty`, `printedBTSAT3`.
- **Solid-wall trace & penalties**: `scaleMatrixSc`, `permMatrixPe`, `tractionDiff2x2`,
  `tractionDiff2x2_eq_rotatedTractionVec`, `tractionEntryOp`, `tractionOpTrRep`,
  `tractionOpTrPrinted`, `traceOpR2Rep`, `traceOpR2Printed`, `inflowTraceOpT1`,
  `outflowTraceOpT2`, `traceOpR2Rep_eq_boundaryStatePhi2`, `inflowTraceOpT1_eq_charVecW1`,
  `outflowTraceOpT2_eq_charVecW2`, `solidWall_grouped_eq`, `solidWall_bracket1_transpose_eq`,
  `solidWall_bracket1_scalar_eq`, `solidWall_bracket1_cancel_neg_half`,
  `solidWall_penalty1_eq_smul`, `solidWall_penalty1_eq_zero_iff`,
  `solidWall_bracket2_matrix_transpose_eq`, `solidWall_bracket2_scalar_eq`,
  `solidWall_bracket2_cancel_neg_one`, `solidWall_total_cancel`,
  `solidWall_total_cancel_paired`, `boundaryTermBT_solidWall_cancel_traceOp`,
  `boundaryTermBT_eq_zero_of_solidWall`, `solidWall_penalty2_eq_zero_iff`,
  `boundaryMatrixB_transpose_mulVec_eq`, `boundaryMatrixB_transpose_mulVec_eq_zero_iff`.

## Source correspondence

- `VOF.v21_clean.tex`, Section 3.1 (lines 249–435):
  - Eq. (3.5), Eq. (3.20): `rotMatrixN`, `projMatrixR1`, `boundaryTermBT`,
    `cartesian_boundary_integrand_eq_boundaryTermBT`.
  - Eq. (3.6), Eq. (3.10): `blockBoundaryMatrix`, `upperBlockRot`, `blockQuadratic_eq_congruence`,
    `blockQuadratic_eq_schurDiag`, `blockQuadratic_eq_charDiag`, `charVecW1_eq_explicit`.
  - Section 3.1.1, Eq. (3.12), Eq. (3.17):
    `inflowOutflowBC`, `augmentedBoundaryTerm_eq_sat2`, `augmentedBoundaryTerm_one_eq_sat3`,
    `neg_dotProduct_le_augmentedBoundaryTerm_one`, `printedBTSAT3`.
  - Section 3.1.2, Eq. (3.18), Eq. (3.24):
    `tractionDiff2x2`, `traceOpR2Rep`, `traceOpR2Printed`, `traceOpR2Rep_eq_boundaryStatePhi2`,
    solid-wall bracket cancellation, paired/trace-operator cancellation, and accuracy equivalences.

## Formalization Notes

Two typographical statement discrepancies in Section 3.1 of `arXiv:2406.19525v2`
(`VOF.v21_clean.tex`):
1. Eqs. (3.15), (3.17) (lines 355–370) print
   $(W^+)^T \Lambda^+ W^-$ instead of $(W^+)^T \Lambda^+ W^+$ (`augmentedBoundaryTerm` vs.
   `printedBTSAT3`).
2. Line 415 prints $T_{r_{11}}$ twice in row 1 of the $3 \times 4$ operator $T_r$ instead of
   $T_{r_{11}}, T_{r_{12}}$ (`tractionOpTrRep` / `traceOpR2Rep` vs. `tractionOpTrPrinted` /
   `traceOpR2Printed`).
-/

public section

namespace Papers.arxiv_2406_19525

open Filter PaperLib.Analysis.PDE Topology
open scoped Matrix

private lemma unit_normal_sq_sum {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    n 0 ^ 2 + n 1 ^ 2 = 1 := by
  have hsq : ‖n‖ ^ 2 = ∑ i : Fin 2, ‖n i‖ ^ 2 := EuclideanSpace.norm_sq_eq n
  rw [hn, one_pow, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
  exact hsq.symm
private lemma fin3_dotProduct (u v : Fin 3 → ℝ) : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]
private lemma sum_elim_dotProduct (u₁ u₂ v₁ v₂ : Fin 3 → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]
private lemma dotProduct_transpose_mul_mulVec {m k : Type*} [Fintype m] [Fintype k]
    (T : Matrix k m ℝ) (M : Matrix k k ℝ) (Φ : m → ℝ) (v : k → ℝ) :
    Φ ⬝ᵥ ((Tᵀ * M) *ᵥ v) = (T *ᵥ Φ) ⬝ᵥ (M *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-! ### 1. Normal-Tangential Rotation and Rotated Boundary Integrand -/

/-- Two-dimensional normal-tangential rotation matrix $N(n)$ for $n \in \mathbb{R}^2$. -/
def rotMatrixN (n : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![n 0, n 1], ![-n 1, n 0]]
/-- Normal velocity component $u_n = n_1 u_1 + n_2 u_2$ along $n \in \mathbb{R}^2$. -/
def normalVel (n u : EuclideanSpace ℝ (Fin 2)) : ℝ := n 0 * u 0 + n 1 * u 1
/-- Tangential velocity component $u_t = -n_2 u_1 + n_1 u_2$ orthogonal to $n \in \mathbb{R}^2$. -/
def tangentialVel (n u : EuclideanSpace ℝ (Fin 2)) : ℝ := -n 1 * u 0 + n 0 * u 1
/-- The $3 \times 4$ state rotation-projection matrix $R_1(n)$. -/
def projMatrixR1 (n : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0], ![0, n 0, n 1, 0], ![0, -n 1, n 0, 0]]
/-- Rotated three-component state vector $\Phi_1 = R_1(n) \Phi$. -/
def rotatedStatePhi1 (n : EuclideanSpace ℝ (Fin 2)) (Φ : Fin 4 → ℝ) : Fin 3 → ℝ :=
  projMatrixR1 n *ᵥ Φ
/-- Cartesian viscous traction vector $\boldsymbol{\tau} = [\tau^*_{1j} n_j, \tau^*_{2j} n_j]^T$. -/
def viscousTractionVec (τStar : Matrix (Fin 2) (Fin 2) ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    Fin 2 → ℝ := fun i ↦ ∑ j : Fin 2, τStar i j * n j
/-- Normal-tangential viscous traction vector $[\tau_n, \tau_t]^T = N(n) \boldsymbol{\tau}$. -/
def rotatedTractionVec (τStar : Matrix (Fin 2) (Fin 2) ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    Fin 2 → ℝ := rotMatrixN n *ᵥ viscousTractionVec τStar n
/-- Auxiliary three-component stress-pressure boundary vector $\Phi_2 = [p, \tau_n, \tau_t]^T$. -/
def boundaryStatePhi2 (p : ℝ) (τStar : Matrix (Fin 2) (Fin 2) ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    Fin 3 → ℝ := ![p, rotatedTractionVec τStar n 0, rotatedTractionVec τStar n 1]
/-- Diagonal convective boundary matrix $A(u_n) = \mathrm{diag}(u_n, u_n, u_n)$. -/
def boundaryMatrixA (un : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![un, un, un]
/-- Off-diagonal stress-coupling boundary matrix $B(\phi_0)$. -/
noncomputable def boundaryMatrixB (φ₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / φ₀) • Matrix.of ![![0, 0, 0], ![1, -1, 0], ![0, 0, -1]]
/-- Rotated boundary integrand $\Phi_1^T A(u_n) \Phi_1 - 2 [u_n (\tau_n - p) + u_t \tau_t]$. -/
def boundaryTermBT (un : ℝ) (Φ₁ : Fin 3 → ℝ) (ut p τn τt : ℝ) : ℝ :=
  Φ₁ ⬝ᵥ (boundaryMatrixA un *ᵥ Φ₁) - 2 * (un * (τn - p) + ut * τt)

section RotationAPI
variable (p : ℝ) (τStar : Matrix (Fin 2) (Fin 2) ℝ) (n u : EuclideanSpace ℝ (Fin 2))
  (Φ : Fin 4 → ℝ) (un φ₀ : ℝ) (v : Fin 3 → ℝ)
theorem rotMatrixN_def : rotMatrixN n = Matrix.of ![![n 0, n 1], ![-n 1, n 0]] := by rfl
@[simp, grind =] theorem rotMatrixN_zero_zero : rotMatrixN n 0 0 = n 0 := by rfl
@[simp, grind =] theorem rotMatrixN_zero_one : rotMatrixN n 0 1 = n 1 := by rfl
@[simp, grind =] theorem rotMatrixN_one_zero : rotMatrixN n 1 0 = -n 1 := by rfl
@[simp, grind =] theorem rotMatrixN_one_one : rotMatrixN n 1 1 = n 0 := by rfl
@[grind =] theorem normalVel_def : normalVel n u = n 0 * u 0 + n 1 * u 1 := by rfl
@[simp, grind =] theorem normalVel_zero_right : normalVel n 0 = 0 := by simp [normalVel_def]
@[grind =] theorem tangentialVel_def : tangentialVel n u = -n 1 * u 0 + n 0 * u 1 := by rfl
@[simp, grind =] theorem tangentialVel_zero_right : tangentialVel n 0 = 0 := by
  simp [tangentialVel_def]
theorem projMatrixR1_def :
    projMatrixR1 n = Matrix.of ![![1, 0, 0, 0], ![0, n 0, n 1, 0], ![0, -n 1, n 0, 0]] := by rfl
theorem rotatedStatePhi1_def : rotatedStatePhi1 n Φ = projMatrixR1 n *ᵥ Φ := by rfl
@[simp, grind =] theorem rotatedStatePhi1_zero_apply : rotatedStatePhi1 n Φ 0 = Φ 0 := by
  simp [rotatedStatePhi1_def, projMatrixR1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
@[simp, grind =] theorem rotatedStatePhi1_one_apply :
    rotatedStatePhi1 n Φ 1 = n 0 * Φ 1 + n 1 * Φ 2 := by
  simp [rotatedStatePhi1_def, projMatrixR1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
@[simp, grind =] theorem rotatedStatePhi1_two_apply :
    rotatedStatePhi1 n Φ 2 = -n 1 * Φ 1 + n 0 * Φ 2 := by
  simp [rotatedStatePhi1_def, projMatrixR1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
theorem viscousTractionVec_def : viscousTractionVec τStar n = fun i ↦ ∑ j, τStar i j * n j := by rfl
@[simp, grind =] theorem viscousTractionVec_apply (i : Fin 2) :
    viscousTractionVec τStar n i = τStar i 0 * n 0 + τStar i 1 * n 1 := by
  simp [viscousTractionVec_def, Fin.sum_univ_two]
theorem rotatedTractionVec_def :
    rotatedTractionVec τStar n = rotMatrixN n *ᵥ viscousTractionVec τStar n := by rfl
@[simp, grind =] theorem rotatedTractionVec_zero : rotatedTractionVec τStar n 0 =
    n 0 * (τStar 0 0 * n 0 + τStar 0 1 * n 1) + n 1 * (τStar 1 0 * n 0 + τStar 1 1 * n 1) := by
  simp [rotatedTractionVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] theorem rotatedTractionVec_one : rotatedTractionVec τStar n 1 =
    -n 1 * (τStar 0 0 * n 0 + τStar 0 1 * n 1) + n 0 * (τStar 1 0 * n 0 + τStar 1 1 * n 1) := by
  simp [rotatedTractionVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem boundaryStatePhi2_def : boundaryStatePhi2 p τStar n =
    ![p, rotatedTractionVec τStar n 0, rotatedTractionVec τStar n 1] := by rfl
@[simp, grind =] theorem boundaryStatePhi2_zero : boundaryStatePhi2 p τStar n 0 = p := by rfl
@[simp, grind =] theorem boundaryStatePhi2_one :
    boundaryStatePhi2 p τStar n 1 = rotatedTractionVec τStar n 0 := by rfl
@[simp, grind =] theorem boundaryStatePhi2_two :
    boundaryStatePhi2 p τStar n 2 = rotatedTractionVec τStar n 1 := by rfl
theorem boundaryMatrixA_def : boundaryMatrixA un = Matrix.diagonal ![un, un, un] := by rfl
/-- $A(u_n)$ equals the scalar multiple $u_n I_3$. -/
theorem boundaryMatrixA_eq_smul_one : boundaryMatrixA un = un • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [boundaryMatrixA_def]
@[simp, grind =] theorem boundaryMatrixA_transpose :
    (boundaryMatrixA un)ᵀ = boundaryMatrixA un := by simp [boundaryMatrixA_def]
@[simp, grind =] theorem boundaryMatrixA_mulVec : boundaryMatrixA un *ᵥ v = un • v := by
  rw [boundaryMatrixA_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
@[simp, grind =] theorem boundaryMatrixA_zero : boundaryMatrixA 0 = 0 := by
  simp [boundaryMatrixA_eq_smul_one]
theorem boundaryMatrixB_def :
    boundaryMatrixB φ₀ = (1 / φ₀) • Matrix.of ![![0, 0, 0], ![1, -1, 0], ![0, 0, -1]] := by rfl
@[simp, grind =] theorem boundaryMatrixB_mulVec_zero : (boundaryMatrixB φ₀ *ᵥ v) 0 = 0 := by
  simp [boundaryMatrixB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp, grind =] theorem boundaryMatrixB_mulVec_one :
    (boundaryMatrixB φ₀ *ᵥ v) 1 = (1 / φ₀) * (v 0 - v 1) := by
  simp [boundaryMatrixB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
@[simp, grind =] theorem boundaryMatrixB_mulVec_two :
    (boundaryMatrixB φ₀ *ᵥ v) 2 = -(1 / φ₀) * v 2 := by
  simp [boundaryMatrixB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
end RotationAPI

@[grind =] theorem boundaryTermBT_def (un : ℝ) (Φ₁ : Fin 3 → ℝ) (ut p τn τt : ℝ) :
    boundaryTermBT un Φ₁ ut p τn τt =
      Φ₁ ⬝ᵥ (boundaryMatrixA un *ᵥ Φ₁) - 2 * (un * (τn - p) + ut * τt) := by rfl
/-- When $n \in \mathbb{R}^2$ has unit Euclidean norm, $N(n)^T N(n) = I_2$. -/
theorem rotMatrixN_transpose_mul_self {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    (rotMatrixN n)ᵀ * rotMatrixN n = 1 := by
  have hsq := unit_normal_sq_sum hn; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
/-- When $n \in \mathbb{R}^2$ has unit Euclidean norm, $N(n) N(n)^T = I_2$. -/
theorem rotMatrixN_mul_transpose_self {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    rotMatrixN n * (rotMatrixN n)ᵀ = 1 := by
  have hsq := unit_normal_sq_sum hn; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
/-- Orthogonal invariance of the dot product on $\mathbb{R}^2$ under $N(n)$ when $\|n\| = 1$. -/
theorem dotProduct_rotMatrixN_mulVec {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (v w : Fin 2 → ℝ) : (rotMatrixN n *ᵥ v) ⬝ᵥ (rotMatrixN n *ᵥ w) = v ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, rotMatrixN_transpose_mul_self hn,
    Matrix.vecMul_one]
/-- Rotating a velocity vector $u \in \mathbb{R}^2$ by $N(n)$ produces $[u_n, u_t]^T$. -/
theorem rotMatrixN_mulVec_eq (n u : EuclideanSpace ℝ (Fin 2)) :
    rotMatrixN n *ᵥ (fun i ↦ u i) = ![normalVel n u, tangentialVel n u] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, normalVel_def,
    tangentialVel_def]
/-- Parseval identity $u_n^2 + u_t^2 = u_1^2 + u_2^2$ when $\|n\| = 1$. -/
theorem normalVel_sq_add_tangentialVel_sq {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    normalVel n u ^ 2 + tangentialVel n u ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have hsq := unit_normal_sq_sum hn; rw [normalVel_def, tangentialVel_def]
  calc (n 0 * u 0 + n 1 * u 1) ^ 2 + (-n 1 * u 0 + n 0 * u 1) ^ 2
      = (n 0 ^ 2 + n 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by ring
    _ = u 0 ^ 2 + u 1 ^ 2 := by rw [hsq, one_mul]
/-- Right-orthogonality $R_1(n) R_1(n)^T = I_3$ when $\|n\| = 1$. -/
theorem projMatrixR1_mul_transpose {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    projMatrixR1 n * (projMatrixR1 n)ᵀ = 1 := by
  have hsq := unit_normal_sq_sum hn; ext i j
  fin_cases i <;> fin_cases j <;> simp [projMatrixR1_def, Matrix.mul_apply, Fin.sum_univ_four] <;>
    linarith
/-- Left-inverse action of $R_1(n)$ on $R_1(n)^T v$ when $\|n\| = 1$. -/
theorem projMatrixR1_mulVec_transpose_mulVec {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (v : Fin 3 → ℝ) : projMatrixR1 n *ᵥ ((projMatrixR1 n)ᵀ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, projMatrixR1_mul_transpose hn, Matrix.one_mulVec]
/-- Multiplication by $R_1(n)^T : \mathbb{R}^3 \to \mathbb{R}^4$ is injective when $\|n\| = 1$. -/
theorem mulVec_projMatrixR1_transpose_injective {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    Function.Injective ((projMatrixR1 n)ᵀ *ᵥ ·) :=
  Function.LeftInverse.injective (projMatrixR1_mulVec_transpose_mulVec hn)
/-- Applying `rotatedStatePhi1 n` to $[\phi_0, \phi_0 u_1, \phi_0 u_2, p]^T$ yields
$[\phi_0, \phi_0 u_n, \phi_0 u_t]^T$. -/
theorem rotatedStatePhi1_transformed (n u : EuclideanSpace ℝ (Fin 2)) (φ₀ p : ℝ) :
    rotatedStatePhi1 n ![φ₀, φ₀ * u 0, φ₀ * u 1, p] =
      ![φ₀, φ₀ * normalVel n u, φ₀ * tangentialVel n u] := by
  ext i; fin_cases i <;> simp [normalVel_def, tangentialVel_def] <;> ring

/-- Cartesian-to-normal/tangential boundary integrand identity when $\|n\| = 1$. -/
theorem cartesian_boundary_integrand_eq_boundaryTermBT
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (u : EuclideanSpace ℝ (Fin 2)) (φ₀ p : ℝ)
    (τStar : Matrix (Fin 2) (Fin 2) ℝ) :
    let un := normalVel n u; let ut := tangentialVel n u
    let Φ : Fin 4 → ℝ := ![φ₀, φ₀ * u 0, φ₀ * u 1, p]; let τ := τStar - p • (1 : Matrix _ _ ℝ)
    un * (Φ 0 ^ 2 + Φ 1 ^ 2 + Φ 2 ^ 2) - 2 * ∑ i : Fin 2, ∑ j : Fin 2, u i * τ i j * n j =
      boundaryTermBT un (rotatedStatePhi1 n Φ) ut p
        (rotatedTractionVec τStar n 0) (rotatedTractionVec τStar n 1) := by
  intro un ut Φ τ; have hvel_sq := normalVel_sq_add_tangentialVel_sq hn u
  have hconv : un * (Φ 0 ^ 2 + Φ 1 ^ 2 + Φ 2 ^ 2) =
      rotatedStatePhi1 n Φ ⬝ᵥ (boundaryMatrixA un *ᵥ rotatedStatePhi1 n Φ) := by
    rw [rotatedStatePhi1_transformed n u φ₀ p, boundaryMatrixA_mulVec, fin3_dotProduct]
    simp only [Φ, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    calc un * (φ₀ ^ 2 + (φ₀ * u 0) ^ 2 + (φ₀ * u 1) ^ 2)
        = un * (φ₀ ^ 2 + φ₀ ^ 2 * (u 0 ^ 2 + u 1 ^ 2)) := by ring
      _ = un * (φ₀ ^ 2 + φ₀ ^ 2 * (un ^ 2 + ut ^ 2)) := by rw [← hvel_sq]
      _ = φ₀ * (un * φ₀) + φ₀ * un * (un * (φ₀ * un)) + φ₀ * ut * (un * (φ₀ * ut)) := by ring
  have htrac : (fun i ↦ u i) ⬝ᵥ viscousTractionVec τStar n =
      un * rotatedTractionVec τStar n 0 + ut * rotatedTractionVec τStar n 1 := by
    rw [← dotProduct_rotMatrixN_mulVec hn (fun i ↦ u i) (viscousTractionVec τStar n),
      rotMatrixN_mulVec_eq, ← rotatedTractionVec_def]; simp [dotProduct, Fin.sum_univ_two, un, ut]
  have hstress : ∑ i : Fin 2, ∑ j : Fin 2, u i * τ i j * n j =
      un * (rotatedTractionVec τStar n 0 - p) + ut * rotatedTractionVec τStar n 1 := by
    calc ∑ i : Fin 2, ∑ j : Fin 2, u i * τ i j * n j
        = ((fun i ↦ u i) ⬝ᵥ viscousTractionVec τStar n) - p * un := by
          simp [τ, dotProduct, Fin.sum_univ_two, normalVel_def, un]; ring
      _ = un * (rotatedTractionVec τStar n 0 - p) + ut * rotatedTractionVec τStar n 1 := by
          rw [htrac]; ring
  rw [boundaryTermBT_def, hconv, hstress]

/-! ### 2. Subsection 3.1: Block-Matrix Form and Congruence Diagonalization -/

/-- Symmetric $6 \times 6$ block boundary matrix. -/
noncomputable def blockBoundaryMatrix (un φ₀ : ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (boundaryMatrixA un) (boundaryMatrixB φ₀) (boundaryMatrixB φ₀)ᵀ 0
/-- Upper-triangular $6 \times 6$ block matrix $\begin{pmatrix} I & R \\ 0 & I \end{pmatrix}$. -/
def upperBlockRot (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks 1 R 0 1
/-- Explicit inverse $6 \times 6$ block matrix $\begin{pmatrix} I & -R \\ 0 & I \end{pmatrix}$. -/
def upperBlockRotInv (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks 1 (-R) 0 1
/-- First characteristic eigenvalue matrix $\Lambda_1(u_n) = \frac{1}{u_n} I_3$. -/
noncomputable def charLambda1 (un : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (1 / un) • 1
/-- Second characteristic eigenvalue matrix $\Lambda_2(u_n) = -\Lambda_1(u_n)$. -/
noncomputable def charLambda2 (un : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := -charLambda1 un
/-- First characteristic boundary vector $W_1 = A(u_n) \Phi_1 + B(\phi_0) \Phi_2$. -/
noncomputable def charVecW1 (un φ₀ : ℝ) (Φ₁ Φ₂ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  boundaryMatrixA un *ᵥ Φ₁ + boundaryMatrixB φ₀ *ᵥ Φ₂
/-- Second characteristic boundary vector $W_2 = B(\phi_0) \Phi_2$. -/
noncomputable def charVecW2 (φ₀ : ℝ) (Φ₂ : Fin 3 → ℝ) : Fin 3 → ℝ := boundaryMatrixB φ₀ *ᵥ Φ₂

section CharAPI
variable (un φ₀ : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (Φ₁ Φ₂ v : Fin 3 → ℝ)
theorem blockBoundaryMatrix_def : blockBoundaryMatrix un φ₀ =
    Matrix.fromBlocks (boundaryMatrixA un) (boundaryMatrixB φ₀) (boundaryMatrixB φ₀)ᵀ 0 := by rfl
theorem upperBlockRot_def : upperBlockRot R = Matrix.fromBlocks 1 R 0 1 := by rfl
theorem upperBlockRotInv_def : upperBlockRotInv R = Matrix.fromBlocks 1 (-R) 0 1 := by rfl
/-- Right inverse identity $\mathbb{R}(R) \mathbb{R}(R)^{-1} = I_6$. -/
@[simp, grind =] theorem upperBlockRot_mul_inv : upperBlockRot R * upperBlockRotInv R = 1 := by
  rw [upperBlockRot_def, upperBlockRotInv_def, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]
/-- Left inverse identity $\mathbb{R}(R)^{-1} \mathbb{R}(R) = I_6$. -/
@[simp, grind =] theorem upperBlockRotInv_mul : upperBlockRotInv R * upperBlockRot R = 1 := by
  rw [upperBlockRotInv_def, upperBlockRot_def, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]
theorem charLambda1_def : charLambda1 un = (1 / un) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
@[simp, grind =] theorem charLambda1_mulVec : charLambda1 un *ᵥ v = (1 / un) • v := by
  rw [charLambda1_def, Matrix.smul_mulVec, Matrix.one_mulVec]
theorem charLambda2_def : charLambda2 un = -charLambda1 un := by rfl
@[simp, grind =] theorem charLambda2_mulVec : charLambda2 un *ᵥ v = -(1 / un) • v := by
  rw [charLambda2_def, Matrix.neg_mulVec, charLambda1_mulVec, neg_smul]
theorem charVecW1_def :
    charVecW1 un φ₀ Φ₁ Φ₂ = boundaryMatrixA un *ᵥ Φ₁ + boundaryMatrixB φ₀ *ᵥ Φ₂ := by rfl
@[simp, grind =] theorem charVecW1_zero : charVecW1 un φ₀ Φ₁ Φ₂ 0 = un * Φ₁ 0 := by
  simp [charVecW1_def]
@[simp, grind =] theorem charVecW1_one :
    charVecW1 un φ₀ Φ₁ Φ₂ 1 = un * Φ₁ 1 + (1 / φ₀) * (Φ₂ 0 - Φ₂ 1) := by simp [charVecW1_def]
@[simp, grind =] theorem charVecW1_two :
    charVecW1 un φ₀ Φ₁ Φ₂ 2 = un * Φ₁ 2 - (1 / φ₀) * Φ₂ 2 := by
  simp [charVecW1_def, sub_eq_add_neg]
theorem charVecW2_def : charVecW2 φ₀ Φ₂ = boundaryMatrixB φ₀ *ᵥ Φ₂ := by rfl
/-- The first component of $W_2 = B(\phi_0) \Phi_2$ vanishes identically. -/
@[simp, grind =] theorem charVecW2_zero : charVecW2 φ₀ Φ₂ 0 = 0 := by simp [charVecW2_def]
@[simp, grind =] theorem charVecW2_one : charVecW2 φ₀ Φ₂ 1 = (1 / φ₀) * (Φ₂ 0 - Φ₂ 1) := by
  simp [charVecW2_def]
@[simp, grind =] theorem charVecW2_two : charVecW2 φ₀ Φ₂ 2 = -(1 / φ₀) * Φ₂ 2 := by
  simp [charVecW2_def]
end CharAPI

/-- Expansion of the quadratic form of `blockBoundaryMatrix` on $(\Phi_1, \Phi_2)$. -/
theorem blockBoundaryMatrix_quad_eq (un φ₀ : ℝ) (Φ₁ Φ₂ : Fin 3 → ℝ) :
    Sum.elim Φ₁ Φ₂ ⬝ᵥ (blockBoundaryMatrix un φ₀ *ᵥ Sum.elim Φ₁ Φ₂) =
      Φ₁ ⬝ᵥ (boundaryMatrixA un *ᵥ Φ₁) + 2 * (Φ₁ ⬝ᵥ (boundaryMatrixB φ₀ *ᵥ Φ₂)) := by
  rw [blockBoundaryMatrix_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero,
    sum_elim_dotProduct, dotProduct_add]
  have hsymm : Φ₂ ⬝ᵥ ((boundaryMatrixB φ₀)ᵀ *ᵥ Φ₁) = Φ₁ ⬝ᵥ (boundaryMatrixB φ₀ *ᵥ Φ₂) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  linarith
/-- Block-matrix representation of `boundaryTermBT` when $\phi_0 \neq 0$. -/
theorem boundaryTermBT_eq_blockQuadratic {φ₀ : ℝ} (hφ₀ : φ₀ ≠ 0) (un ut p τn τt : ℝ) :
    let Φ₁ : Fin 3 → ℝ := ![φ₀, φ₀ * un, φ₀ * ut]; let Φ₂ : Fin 3 → ℝ := ![p, τn, τt]
    boundaryTermBT un Φ₁ ut p τn τt =
      Sum.elim Φ₁ Φ₂ ⬝ᵥ (blockBoundaryMatrix un φ₀ *ᵥ Sum.elim Φ₁ Φ₂) := by
  intro Φ₁ Φ₂; rw [blockBoundaryMatrix_quad_eq, boundaryTermBT_def]
  have hB : Φ₁ ⬝ᵥ (boundaryMatrixB φ₀ *ᵥ Φ₂) = -(un * (τn - p) + ut * τt) := by
    rw [fin3_dotProduct]
    simp only [Φ₁, Φ₂, boundaryMatrixB_mulVec_zero, boundaryMatrixB_mulVec_one,
      boundaryMatrixB_mulVec_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hφ₀]; ring
  rw [hB]; ring
/-- Congruence action of `upperBlockRot R` on `blockBoundaryMatrix un φ₀`. -/
theorem upperBlockRot_congruence_blockBoundaryMatrix (un φ₀ : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    (upperBlockRot R)ᵀ * blockBoundaryMatrix un φ₀ * upperBlockRot R =
      Matrix.fromBlocks (boundaryMatrixA un) (boundaryMatrixA un * R + boundaryMatrixB φ₀)
        (Rᵀ * boundaryMatrixA un + (boundaryMatrixB φ₀)ᵀ)
        (Rᵀ * (boundaryMatrixA un * R + boundaryMatrixB φ₀) + (boundaryMatrixB φ₀)ᵀ * R) := by
  rw [upperBlockRot_def, blockBoundaryMatrix_def, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.one_mul, Matrix.zero_mul,
    add_zero, Matrix.mul_zero, Matrix.mul_one, add_mul, mul_add, Matrix.mul_assoc]; congr 1; abel
/-- Insertion of $\mathbb{R}(R) \mathbb{R}(R)^{-1} = I_6$ on both sides of `blockBoundaryMatrix`. -/
theorem blockQuadratic_eq_rot_mul_inv (un φ₀ : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (Φ₁ Φ₂ : Fin 3 → ℝ) : let v := Sum.elim Φ₁ Φ₂
    v ⬝ᵥ (blockBoundaryMatrix un φ₀ *ᵥ v) =
      v ⬝ᵥ ((upperBlockRot R * upperBlockRotInv R * blockBoundaryMatrix un φ₀ *
        upperBlockRot R * upperBlockRotInv R) *ᵥ v) := by
  intro v; rw [upperBlockRot_mul_inv, Matrix.one_mul, Matrix.mul_assoc, upperBlockRot_mul_inv,
    Matrix.mul_one]
/-- Congruence transformation of the block boundary quadratic form under `upperBlockRot R`. -/
theorem blockQuadratic_eq_congruence (un φ₀ : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (Φ₁ Φ₂ : Fin 3 → ℝ) : let v := Sum.elim Φ₁ Φ₂; let w := upperBlockRotInv R *ᵥ v
    v ⬝ᵥ (blockBoundaryMatrix un φ₀ *ᵥ v) =
      w ⬝ᵥ (Matrix.fromBlocks (boundaryMatrixA un) (boundaryMatrixA un * R + boundaryMatrixB φ₀)
        (Rᵀ * boundaryMatrixA un + (boundaryMatrixB φ₀)ᵀ)
        (Rᵀ * (boundaryMatrixA un * R + boundaryMatrixB φ₀) + (boundaryMatrixB φ₀)ᵀ * R) *ᵥ w) := by
  intro v w; have hvw : upperBlockRot R *ᵥ w = v := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, upperBlockRot_mul_inv, Matrix.one_mulVec]
  rw [← upperBlockRot_congruence_blockBoundaryMatrix, Matrix.mul_assoc,
    dotProduct_transpose_mul_mulVec, ← Matrix.mulVec_mulVec, hvw]
/-- When $u_n \neq 0$, the nonsingular inverse $A(u_n)^{-1}$ equals $\Lambda_1(u_n)$. -/
theorem boundaryMatrixA_inv_eq_charLambda1 {un : ℝ} (hun : un ≠ 0) :
    (boundaryMatrixA un)⁻¹ = charLambda1 un := by
  apply Matrix.inv_eq_right_inv; rw [boundaryMatrixA_eq_smul_one, charLambda1_def,
    smul_mul_smul_comm, one_mul, mul_one_div_cancel hun, one_smul]
/-- Schur-complement block diagonalization of `blockBoundaryMatrix` when $u_n \neq 0$. -/
theorem blockQuadratic_eq_schurDiag {un : ℝ} (hun : un ≠ 0) (φ₀ : ℝ) (Φ₁ Φ₂ : Fin 3 → ℝ) :
    let u₁ := (boundaryMatrixA un)⁻¹ *ᵥ (boundaryMatrixA un *ᵥ Φ₁ + boundaryMatrixB φ₀ *ᵥ Φ₂)
    Sum.elim Φ₁ Φ₂ ⬝ᵥ (blockBoundaryMatrix un φ₀ *ᵥ Sum.elim Φ₁ Φ₂) =
      Sum.elim u₁ Φ₂ ⬝ᵥ (Matrix.fromBlocks (boundaryMatrixA un) 0 0
        (-(boundaryMatrixB φ₀)ᵀ * (boundaryMatrixA un)⁻¹ * boundaryMatrixB φ₀) *ᵥ
          Sum.elim u₁ Φ₂) := by
  intro u₁; let R := -(boundaryMatrixA un)⁻¹ * boundaryMatrixB φ₀
  have hinv := boundaryMatrixA_inv_eq_charLambda1 hun
  have hAAinv : boundaryMatrixA un * (boundaryMatrixA un)⁻¹ = 1 := by
    rw [hinv, boundaryMatrixA_eq_smul_one, charLambda1_def, smul_mul_smul_comm, one_mul,
      mul_one_div_cancel hun, one_smul]
  have hAinvA : (boundaryMatrixA un)⁻¹ * boundaryMatrixA un = 1 := by
    rw [hinv, boundaryMatrixA_eq_smul_one, charLambda1_def, smul_mul_smul_comm, one_mul,
      one_div_mul_cancel hun, one_smul]
  have hAR : boundaryMatrixA un * R + boundaryMatrixB φ₀ = 0 := by
    dsimp [R]; rw [neg_mul, mul_neg, ← Matrix.mul_assoc, hAAinv, Matrix.one_mul, neg_add_cancel]
  have hRTA : Rᵀ * boundaryMatrixA un + (boundaryMatrixB φ₀)ᵀ = 0 := by
    simpa only [Matrix.transpose_add, Matrix.transpose_mul, boundaryMatrixA_transpose,
      Matrix.transpose_zero] using congrArg Matrix.transpose hAR
  have hSchur : Rᵀ * (boundaryMatrixA un * R + boundaryMatrixB φ₀) + (boundaryMatrixB φ₀)ᵀ * R =
      -(boundaryMatrixB φ₀)ᵀ * (boundaryMatrixA un)⁻¹ * boundaryMatrixB φ₀ := by
    rw [hAR, Matrix.mul_zero, zero_add]; dsimp [R]; simp [Matrix.mul_assoc]
  have hw : upperBlockRotInv R *ᵥ Sum.elim Φ₁ Φ₂ = Sum.elim u₁ Φ₂ := by
    rw [upperBlockRotInv_def, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, Matrix.zero_mulVec,
      zero_add]; congr 1; dsimp [R, u₁]
    rw [neg_mul, neg_neg, Matrix.mulVec_add, Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec,
      Matrix.mulVec_mulVec]
  have hcong := blockQuadratic_eq_congruence un φ₀ R Φ₁ Φ₂
  dsimp at hcong; rw [hcong, hw, hSchur, hAR, hRTA]
/-- Characteristic diagonalization of `blockBoundaryMatrix` when $u_n \neq 0$. -/
theorem blockQuadratic_eq_charDiag {un : ℝ} (hun : un ≠ 0) (φ₀ : ℝ) (Φ₁ Φ₂ : Fin 3 → ℝ) :
    let W₁ := charVecW1 un φ₀ Φ₁ Φ₂; let W₂ := charVecW2 φ₀ Φ₂
    Sum.elim Φ₁ Φ₂ ⬝ᵥ (blockBoundaryMatrix un φ₀ *ᵥ Sum.elim Φ₁ Φ₂) =
      Sum.elim W₁ W₂ ⬝ᵥ (Matrix.fromBlocks (charLambda1 un) 0 0 (charLambda2 un) *ᵥ
        Sum.elim W₁ W₂) ∧
    Sum.elim W₁ W₂ ⬝ᵥ (Matrix.fromBlocks (charLambda1 un) 0 0 (charLambda2 un) *ᵥ Sum.elim W₁ W₂) =
      W₁ ⬝ᵥ (charLambda1 un *ᵥ W₁) + W₂ ⬝ᵥ (charLambda2 un *ᵥ W₂) := by
  intro W₁ W₂
  have hsecond : Sum.elim W₁ W₂ ⬝ᵥ (Matrix.fromBlocks (charLambda1 un) 0 0 (charLambda2 un) *ᵥ
      Sum.elim W₁ W₂) = W₁ ⬝ᵥ (charLambda1 un *ᵥ W₁) + W₂ ⬝ᵥ (charLambda2 un *ᵥ W₂) := by
    rw [Matrix.fromBlocks_mulVec]; simp
  refine ⟨?_, hsecond⟩
  rw [hsecond, blockQuadratic_eq_schurDiag hun φ₀ Φ₁ Φ₂, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
    sum_elim_dotProduct, boundaryMatrixA_inv_eq_charLambda1 hun, ← charVecW1_def,
    charLambda1_mulVec, charLambda2_mulVec]; dsimp only [W₁, W₂]; congr 1
  · rw [boundaryMatrixA_mulVec, smul_smul, mul_one_div_cancel hun, one_smul, dotProduct_comm]
  · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec, dotProduct_neg,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, charLambda1_mulVec,
      ← charVecW2_def, neg_smul, dotProduct_neg]
/-- Schur-complement diagonal form of `boundaryTermBT` when $\phi_0 \neq 0$ and $u_n \neq 0$. -/
theorem boundaryTermBT_eq_schurDiag {φ₀ un : ℝ} (hφ₀ : φ₀ ≠ 0) (hun : un ≠ 0) (ut p τn τt : ℝ) :
    let Φ₁ : Fin 3 → ℝ := ![φ₀, φ₀ * un, φ₀ * ut]; let Φ₂ : Fin 3 → ℝ := ![p, τn, τt]
    let u₁ := (boundaryMatrixA un)⁻¹ *ᵥ (boundaryMatrixA un *ᵥ Φ₁ + boundaryMatrixB φ₀ *ᵥ Φ₂)
    boundaryTermBT un Φ₁ ut p τn τt = Sum.elim u₁ Φ₂ ⬝ᵥ (Matrix.fromBlocks (boundaryMatrixA un) 0 0
      (-(boundaryMatrixB φ₀)ᵀ * (boundaryMatrixA un)⁻¹ * boundaryMatrixB φ₀) *ᵥ
        Sum.elim u₁ Φ₂) := by
  intro Φ₁ Φ₂ u₁; rw [boundaryTermBT_eq_blockQuadratic hφ₀, blockQuadratic_eq_schurDiag hun]
/-- Characteristic diagonal form of `boundaryTermBT` when $\phi_0 \neq 0$ and $u_n \neq 0$. -/
theorem boundaryTermBT_eq_charDiag {φ₀ un : ℝ} (hφ₀ : φ₀ ≠ 0) (hun : un ≠ 0) (ut p τn τt : ℝ) :
    let Φ₁ : Fin 3 → ℝ := ![φ₀, φ₀ * un, φ₀ * ut]; let Φ₂ : Fin 3 → ℝ := ![p, τn, τt]
    boundaryTermBT un Φ₁ ut p τn τt =
      charVecW1 un φ₀ Φ₁ Φ₂ ⬝ᵥ (charLambda1 un *ᵥ charVecW1 un φ₀ Φ₁ Φ₂) +
        charVecW2 φ₀ Φ₂ ⬝ᵥ (charLambda2 un *ᵥ charVecW2 φ₀ Φ₂) := by
  intro Φ₁ Φ₂; have h := blockQuadratic_eq_charDiag hun φ₀ Φ₁ Φ₂
  rw [boundaryTermBT_eq_blockQuadratic hφ₀, h.1, h.2]
/-- Explicit component formula for $W_1$ when $\phi_0 \neq 0$ and $\phi_n = \phi_0 u_n$. -/
theorem charVecW1_eq_explicit {φ₀ un φn : ℝ} (hφ₀ : φ₀ ≠ 0) (hφn : φn = φ₀ * un)
    (φt φ₃ τn τt : ℝ) : charVecW1 un φ₀ ![φ₀, φn, φt] ![φ₃, τn, τt] =
      (1 / φ₀) • ![φn * φ₀, φn ^ 2 - (τn - φ₃), φn * φt - τt] := by
  subst hφn; ext i; fin_cases i
  · simp [mul_comm, hφ₀]
  · simp; field_simp [hφ₀]; ring
  · simp; field_simp [hφ₀]
/-- Explicit component formula $W_2 = \frac{1}{\phi_0} [0, -(\tau_n - \phi_3), -\tau_t]^T$. -/
theorem charVecW2_eq_explicit (φ₀ φ₃ τn τt : ℝ) :
    charVecW2 φ₀ ![φ₃, τn, τt] = (1 / φ₀) • ![0, -(τn - φ₃), -τt] := by ext i; fin_cases i <;> simp

/-! ### 3. Subsection 3.1.1: Inflow-Outflow Eigenvalue Signs and Weak SAT Estimates -/

private lemma dotProduct_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [fin3_dotProduct]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
private lemma charVecW1_dot_self_pos {un φ₀ : ℝ} (hun : un ≠ 0) (hφ₀ : 0 < φ₀)
    (ut : ℝ) (Φ₂ : Fin 3 → ℝ) : let Φ₁ : Fin 3 → ℝ := ![φ₀, φ₀ * un, φ₀ * ut]
    0 < charVecW1 un φ₀ Φ₁ Φ₂ ⬝ᵥ charVecW1 un φ₀ Φ₁ Φ₂ := by
  intro Φ₁; set W₁ := charVecW1 un φ₀ Φ₁ Φ₂; have h0 : W₁ 0 = un * φ₀ := by simp [W₁, Φ₁]
  have h0_pos : 0 < W₁ 0 ^ 2 := sq_pos_of_ne_zero (h0 ▸ mul_ne_zero hun hφ₀.ne')
  rw [fin3_dotProduct]; nlinarith [sq_nonneg (W₁ 1), sq_nonneg (W₁ 2)]

/-- At inflow ($u_n < 0$) with $\phi_0 > 0$, $W_1^T \Lambda_1 W_1 < 0$. -/
theorem charVecW1_quad_neg_of_inflow {un φ₀ : ℝ} (hun : un < 0) (hφ₀ : 0 < φ₀)
    (ut : ℝ) (Φ₂ : Fin 3 → ℝ) : let Φ₁ : Fin 3 → ℝ := ![φ₀, φ₀ * un, φ₀ * ut]
    charVecW1 un φ₀ Φ₁ Φ₂ ⬝ᵥ (charLambda1 un *ᵥ charVecW1 un φ₀ Φ₁ Φ₂) < 0 := by
  intro Φ₁; rw [charLambda1_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_neg_of_neg_of_pos (one_div_neg.mpr hun) (charVecW1_dot_self_pos hun.ne hφ₀ ut Φ₂)
/-- At inflow ($u_n < 0$), $W_2^T \Lambda_2 W_2 \ge 0$. -/
theorem charVecW2_quad_nonneg_of_inflow {un : ℝ} (hun : un < 0) (φ₀ : ℝ) (Φ₂ : Fin 3 → ℝ) :
    0 ≤ charVecW2 φ₀ Φ₂ ⬝ᵥ (charLambda2 un *ᵥ charVecW2 φ₀ Φ₂) := by
  rw [charLambda2_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (neg_nonneg.mpr (one_div_neg.mpr hun).le) (dotProduct_self_nonneg _)
/-- At outflow ($u_n > 0$), $W_2^T \Lambda_2 W_2 \le 0$. -/
theorem charVecW2_quad_nonpos_of_outflow {un : ℝ} (hun : 0 < un) (φ₀ : ℝ) (Φ₂ : Fin 3 → ℝ) :
    charVecW2 φ₀ Φ₂ ⬝ᵥ (charLambda2 un *ᵥ charVecW2 φ₀ Φ₂) ≤ 0 := by
  rw [charLambda2_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (one_div_pos.mpr hun).le)
    (dotProduct_self_nonneg _)
/-- Exact strict-negativity criterion at outflow ($u_n > 0$). -/
theorem charVecW2_quad_neg_iff_of_outflow {un : ℝ} (hun : 0 < un) (φ₀ : ℝ) (Φ₂ : Fin 3 → ℝ) :
    charVecW2 φ₀ Φ₂ ⬝ᵥ (charLambda2 un *ᵥ charVecW2 φ₀ Φ₂) < 0 ↔
      φ₀ ≠ 0 ∧ (Φ₂ 1 - Φ₂ 0 ≠ 0 ∨ Φ₂ 2 ≠ 0) := by
  rw [charLambda2_mulVec, dotProduct_smul, smul_eq_mul, fin3_dotProduct]
  simp only [charVecW2_zero, charVecW2_one, charVecW2_two, mul_zero, zero_add]
  have hinv_pos : 0 < 1 / un := one_div_pos.mpr hun
  have hrewrite : -(1 / un) * ((1 / φ₀ * (Φ₂ 0 - Φ₂ 1)) * (1 / φ₀ * (Φ₂ 0 - Φ₂ 1)) +
      (-(1 / φ₀) * Φ₂ 2) * (-(1 / φ₀) * Φ₂ 2)) =
      -(1 / un) * ((1 / φ₀) ^ 2 * ((Φ₂ 1 - Φ₂ 0) ^ 2 + Φ₂ 2 ^ 2)) := by ring
  rw [hrewrite]; constructor
  · intro hlt; have hprod_pos : 0 < (1 / φ₀) ^ 2 * ((Φ₂ 1 - Φ₂ 0) ^ 2 + Φ₂ 2 ^ 2) := by nlinarith
    refine ⟨by rintro rfl; simp at hprod_pos, ?_⟩
    by_contra hboth; push Not at hboth; rw [hboth.1, hboth.2] at hprod_pos; norm_num at hprod_pos
  · rintro ⟨hφ₀_ne, h1 | h2⟩
    · have hsum : 0 < (1 / φ₀) ^ 2 * ((Φ₂ 1 - Φ₂ 0) ^ 2 + Φ₂ 2 ^ 2) :=
        mul_pos (sq_pos_of_ne_zero (one_div_ne_zero hφ₀_ne))
          (by linarith [sq_pos_of_ne_zero h1, sq_nonneg (Φ₂ 2)])
      nlinarith
    · have hsum : 0 < (1 / φ₀) ^ 2 * ((Φ₂ 1 - Φ₂ 0) ^ 2 + Φ₂ 2 ^ 2) :=
        mul_pos (sq_pos_of_ne_zero (one_div_ne_zero hφ₀_ne))
          (by linarith [sq_nonneg (Φ₂ 1 - Φ₂ 0), sq_pos_of_ne_zero h2])
      nlinarith
/-- At outflow ($u_n > 0$) with $\phi_0 > 0$, $W_1^T \Lambda_1 W_1 > 0$. -/
theorem charVecW1_quad_pos_of_outflow {un φ₀ : ℝ} (hun : 0 < un) (hφ₀ : 0 < φ₀)
    (ut : ℝ) (Φ₂ : Fin 3 → ℝ) : let Φ₁ : Fin 3 → ℝ := ![φ₀, φ₀ * un, φ₀ * ut]
    0 < charVecW1 un φ₀ Φ₁ Φ₂ ⬝ᵥ (charLambda1 un *ᵥ charVecW1 un φ₀ Φ₁ Φ₂) := by
  intro Φ₁; rw [charLambda1_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos (one_div_pos.mpr hun) (charVecW1_dot_self_pos hun.ne' hφ₀ ut Φ₂)

/-- Incoming characteristic vector $W^-$ ($W_1$ when $u_n < 0$, $W_2$ otherwise). -/
noncomputable def incomingW (un φ₀ : ℝ) (Φ₁ Φ₂ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if un < 0 then charVecW1 un φ₀ Φ₁ Φ₂ else charVecW2 φ₀ Φ₂
/-- Outgoing characteristic vector $W^+$ ($W_2$ when $u_n < 0$, $W_1$ otherwise). -/
noncomputable def outgoingW (un φ₀ : ℝ) (Φ₁ Φ₂ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if un < 0 then charVecW2 φ₀ Φ₂ else charVecW1 un φ₀ Φ₁ Φ₂
/-- Incoming eigenvalue matrix $\Lambda^-$ ($\Lambda_1$ when $u_n < 0$, $\Lambda_2$ otherwise). -/
noncomputable def incomingLambda (un : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if un < 0 then charLambda1 un else charLambda2 un
/-- Outgoing eigenvalue matrix $\Lambda^+$ ($\Lambda_2$ when $u_n < 0$, $\Lambda_1$ otherwise). -/
noncomputable def outgoingLambda (un : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if un < 0 then charLambda2 un else charLambda1 un
/-- Matrix square root $\sqrt{|\Lambda^-(u_n)|} = \sqrt{1 / |u_n|} I_3$. -/
noncomputable def sqrtAbsIncomingLambda (un : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Real.sqrt (1 / |un|) • 1
/-- Characteristic inflow-outflow residual $\sqrt{|\Lambda^-|} W^- - \mathbf{G}$. -/
noncomputable def inflowOutflowBC (un : ℝ) (Wminus G : Fin 3 → ℝ) : Fin 3 → ℝ :=
  sqrtAbsIncomingLambda un *ᵥ Wminus - G
/-- Repaired SAT-augmented inflow-outflow boundary functional. -/
noncomputable def augmentedBoundaryTerm (un σ₀ : ℝ) (Wplus Wminus G : Fin 3 → ℝ) : ℝ :=
  Wplus ⬝ᵥ (outgoingLambda un *ᵥ Wplus) - Wminus ⬝ᵥ ((1 / |un|) • Wminus) +
    2 * (Wminus ⬝ᵥ ((σ₀ • sqrtAbsIncomingLambda un) *ᵥ inflowOutflowBC un Wminus G))
/-- Literal printed expression for the $\sigma_0 = 1$ inflow-outflow formula in the source text. -/
noncomputable def printedBTSAT3 (un : ℝ) (Wplus Wminus G : Fin 3 → ℝ) : ℝ :=
  Wplus ⬝ᵥ (outgoingLambda un *ᵥ Wminus) +
    inflowOutflowBC un Wminus G ⬝ᵥ inflowOutflowBC un Wminus G - G ⬝ᵥ G

section InflowOutflowAPI
variable (un σ₀ φ₀ : ℝ) (Φ₁ Φ₂ Wplus Wminus G v : Fin 3 → ℝ)
theorem incomingW_def :
    incomingW un φ₀ Φ₁ Φ₂ = if un < 0 then charVecW1 un φ₀ Φ₁ Φ₂ else charVecW2 φ₀ Φ₂ := by rfl
@[simp, grind =] theorem incomingW_of_neg {un : ℝ} (hun : un < 0) :
    incomingW un φ₀ Φ₁ Φ₂ = charVecW1 un φ₀ Φ₁ Φ₂ := by simp [incomingW_def, hun]
@[simp, grind =] theorem incomingW_of_nonneg {un : ℝ} (hun : 0 ≤ un) :
    incomingW un φ₀ Φ₁ Φ₂ = charVecW2 φ₀ Φ₂ := by simp [incomingW_def, not_lt.mpr hun]
theorem outgoingW_def :
    outgoingW un φ₀ Φ₁ Φ₂ = if un < 0 then charVecW2 φ₀ Φ₂ else charVecW1 un φ₀ Φ₁ Φ₂ := by rfl
@[simp, grind =] theorem outgoingW_of_neg {un : ℝ} (hun : un < 0) :
    outgoingW un φ₀ Φ₁ Φ₂ = charVecW2 φ₀ Φ₂ := by simp [outgoingW_def, hun]
@[simp, grind =] theorem outgoingW_of_nonneg {un : ℝ} (hun : 0 ≤ un) :
    outgoingW un φ₀ Φ₁ Φ₂ = charVecW1 un φ₀ Φ₁ Φ₂ := by simp [outgoingW_def, not_lt.mpr hun]
theorem incomingLambda_def :
    incomingLambda un = if un < 0 then charLambda1 un else charLambda2 un := by rfl
/-- Uniform expression $\Lambda^-(u_n) = -\frac{1}{|u_n|} I_3$. -/
theorem incomingLambda_eq_neg_inv_abs :
    incomingLambda un = -(1 / |un|) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [incomingLambda_def]; split_ifs with hun
  · rw [abs_of_neg hun, one_div_neg_eq_neg_one_div, neg_neg, charLambda1_def]
  · rw [abs_of_nonneg (not_lt.mp hun), charLambda2_def, charLambda1_def, neg_smul]
@[simp, grind =] theorem incomingLambda_mulVec : incomingLambda un *ᵥ v = -(1 / |un|) • v := by
  rw [incomingLambda_eq_neg_inv_abs, Matrix.smul_mulVec, Matrix.one_mulVec]
theorem outgoingLambda_def :
    outgoingLambda un = if un < 0 then charLambda2 un else charLambda1 un := by rfl
/-- Uniform expression $\Lambda^+(u_n) = \frac{1}{|u_n|} I_3$. -/
theorem outgoingLambda_eq_inv_abs :
    outgoingLambda un = (1 / |un|) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [outgoingLambda_def]; split_ifs with hun
  · rw [abs_of_neg hun, charLambda2_def, charLambda1_def, one_div_neg_eq_neg_one_div, neg_smul]
  · rw [abs_of_nonneg (not_lt.mp hun), charLambda1_def]
@[simp, grind =] theorem outgoingLambda_mulVec : outgoingLambda un *ᵥ v = (1 / |un|) • v := by
  rw [outgoingLambda_eq_inv_abs, Matrix.smul_mulVec, Matrix.one_mulVec]
theorem sqrtAbsIncomingLambda_def :
    sqrtAbsIncomingLambda un = Real.sqrt (1 / |un|) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
@[simp, grind =] theorem sqrtAbsIncomingLambda_mulVec :
    sqrtAbsIncomingLambda un *ᵥ v = Real.sqrt (1 / |un|) • v := by
  rw [sqrtAbsIncomingLambda_def, Matrix.smul_mulVec, Matrix.one_mulVec]
/-- Squaring $\sqrt{|\Lambda^-(u_n)|}$ recovers $\frac{1}{|u_n|} I_3$. -/
@[simp, grind =] theorem sqrtAbsIncomingLambda_mul_self :
    sqrtAbsIncomingLambda un * sqrtAbsIncomingLambda un =
      (1 / |un|) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [sqrtAbsIncomingLambda_def, smul_mul_smul_comm, one_mul, ← sq, Real.sq_sqrt (by positivity)]
theorem inflowOutflowBC_def :
    inflowOutflowBC un Wminus G = sqrtAbsIncomingLambda un *ᵥ Wminus - G := by rfl
@[simp, grind =] theorem inflowOutflowBC_apply (i : Fin 3) :
    inflowOutflowBC un Wminus G i = Real.sqrt (1 / |un|) * Wminus i - G i := by
  simp [inflowOutflowBC_def]
theorem augmentedBoundaryTerm_def : augmentedBoundaryTerm un σ₀ Wplus Wminus G =
    Wplus ⬝ᵥ (outgoingLambda un *ᵥ Wplus) - Wminus ⬝ᵥ ((1 / |un|) • Wminus) +
      2 * (Wminus ⬝ᵥ ((σ₀ • sqrtAbsIncomingLambda un) *ᵥ inflowOutflowBC un Wminus G)) := by rfl
theorem printedBTSAT3_def : printedBTSAT3 un Wplus Wminus G =
    Wplus ⬝ᵥ (outgoingLambda un *ᵥ Wminus) +
      inflowOutflowBC un Wminus G ⬝ᵥ inflowOutflowBC un Wminus G - G ⬝ᵥ G := by rfl
@[grind =] theorem printedBTSAT3_apply : printedBTSAT3 un Wplus Wminus G =
    Wplus ⬝ᵥ (outgoingLambda un *ᵥ Wminus) +
      inflowOutflowBC un Wminus G ⬝ᵥ inflowOutflowBC un Wminus G - G ⬝ᵥ G := by rfl
end InflowOutflowAPI

/-- Positive semi-definiteness $v^T \Lambda^+(u_n) v \ge 0$. -/
theorem outgoingLambda_quad_nonneg (un : ℝ) (v : Fin 3 → ℝ) :
    0 ≤ v ⬝ᵥ (outgoingLambda un *ᵥ v) := by
  rw [outgoingLambda_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (by positivity) (dotProduct_self_nonneg v)
/-- Decomposition into outgoing and incoming quadratic parts. -/
theorem charDiag_eq_outgoing_sub_incoming (un φ₀ : ℝ) (Φ₁ Φ₂ : Fin 3 → ℝ) :
    charVecW1 un φ₀ Φ₁ Φ₂ ⬝ᵥ (charLambda1 un *ᵥ charVecW1 un φ₀ Φ₁ Φ₂) +
        charVecW2 φ₀ Φ₂ ⬝ᵥ (charLambda2 un *ᵥ charVecW2 φ₀ Φ₂) =
      outgoingW un φ₀ Φ₁ Φ₂ ⬝ᵥ (outgoingLambda un *ᵥ outgoingW un φ₀ Φ₁ Φ₂) -
        incomingW un φ₀ Φ₁ Φ₂ ⬝ᵥ ((1 / |un|) • incomingW un φ₀ Φ₁ Φ₂) := by
  have hsum : charVecW1 un φ₀ Φ₁ Φ₂ ⬝ᵥ (charLambda1 un *ᵥ charVecW1 un φ₀ Φ₁ Φ₂) +
      charVecW2 φ₀ Φ₂ ⬝ᵥ (charLambda2 un *ᵥ charVecW2 φ₀ Φ₂) =
      outgoingW un φ₀ Φ₁ Φ₂ ⬝ᵥ (outgoingLambda un *ᵥ outgoingW un φ₀ Φ₁ Φ₂) +
      incomingW un φ₀ Φ₁ Φ₂ ⬝ᵥ (incomingLambda un *ᵥ incomingW un φ₀ Φ₁ Φ₂) := by
    rw [outgoingW_def, incomingW_def, outgoingLambda_def, incomingLambda_def]; split_ifs <;> ring
  rw [hsum, incomingLambda_mulVec, neg_smul, dotProduct_neg, sub_eq_add_neg]
/-- Finite-dimensional matrix-transpose penalty identity for $W^- = T \Phi$. -/
theorem matrix_penalty_term_eq {m : Type*} [Fintype m] (un σ₀ : ℝ)
    (T : Matrix (Fin 3) m ℝ) (Φ : m → ℝ) (G : Fin 3 → ℝ) :
    Φ ⬝ᵥ ((Tᵀ * (σ₀ • sqrtAbsIncomingLambda un)) *ᵥ inflowOutflowBC un (T *ᵥ Φ) G) =
      (T *ᵥ Φ) ⬝ᵥ ((σ₀ • sqrtAbsIncomingLambda un) *ᵥ inflowOutflowBC un (T *ᵥ Φ) G) :=
  dotProduct_transpose_mul_mulVec T (σ₀ • sqrtAbsIncomingLambda un) Φ _
/-- Equivalence between the matrix-transpose penalty form and `augmentedBoundaryTerm`. -/
theorem augmentedBoundaryTerm_matrix_penalty_eq {m : Type*} [Fintype m] (un σ₀ : ℝ)
    (T : Matrix (Fin 3) m ℝ) (Φ : m → ℝ) (Wplus G : Fin 3 → ℝ) :
    Wplus ⬝ᵥ (outgoingLambda un *ᵥ Wplus) - (T *ᵥ Φ) ⬝ᵥ ((1 / |un|) • (T *ᵥ Φ)) +
        2 * (Φ ⬝ᵥ ((Tᵀ * (σ₀ • sqrtAbsIncomingLambda un)) *ᵥ inflowOutflowBC un (T *ᵥ Φ) G)) =
      augmentedBoundaryTerm un σ₀ Wplus (T *ᵥ Φ) G := by
  rw [matrix_penalty_term_eq, augmentedBoundaryTerm_def]
/-- Repaired penalty-parameter expansion of `augmentedBoundaryTerm`. -/
theorem augmentedBoundaryTerm_eq_sat2 (un σ₀ : ℝ) (Wplus Wminus G : Fin 3 → ℝ) :
    augmentedBoundaryTerm un σ₀ Wplus Wminus G = Wplus ⬝ᵥ (outgoingLambda un *ᵥ Wplus) -
      (1 - 2 * σ₀) * (Wminus ⬝ᵥ ((1 / |un|) • Wminus)) -
      2 * σ₀ * (Wminus ⬝ᵥ (sqrtAbsIncomingLambda un *ᵥ G)) := by
  rw [augmentedBoundaryTerm_def, inflowOutflowBC_def, Matrix.smul_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, sqrtAbsIncomingLambda_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_sub]; simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
/-- Repaired completion-of-squares identity at $\sigma_0 = 1$. -/
theorem augmentedBoundaryTerm_one_eq_sat3 (un : ℝ) (Wplus Wminus G : Fin 3 → ℝ) :
    augmentedBoundaryTerm un 1 Wplus Wminus G = Wplus ⬝ᵥ (outgoingLambda un *ᵥ Wplus) +
      inflowOutflowBC un Wminus G ⬝ᵥ inflowOutflowBC un Wminus G - G ⬝ᵥ G := by
  rw [augmentedBoundaryTerm_eq_sat2, inflowOutflowBC_def]
  simp only [sub_dotProduct, dotProduct_sub, sqrtAbsIncomingLambda_mulVec, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  have hsq : Real.sqrt (1 / |un|) * (Real.sqrt (1 / |un|) * (Wminus ⬝ᵥ Wminus)) =
      1 / |un| * (Wminus ⬝ᵥ Wminus) := by rw [← mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
  rw [mul_sub, hsq, dotProduct_comm G Wminus]; ring
/-- Lower bound `augmentedBoundaryTerm un 1 Wplus Wminus G ≥ -(G ⬝ᵥ G)` at $\sigma_0 = 1$. -/
theorem neg_dotProduct_le_augmentedBoundaryTerm_one (un : ℝ) (Wplus Wminus G : Fin 3 → ℝ) :
    -(G ⬝ᵥ G) ≤ augmentedBoundaryTerm un 1 Wplus Wminus G := by
  rw [augmentedBoundaryTerm_one_eq_sat3]
  linarith [outgoingLambda_quad_nonneg un Wplus,
    dotProduct_self_nonneg (inflowOutflowBC un Wminus G)]
/-- Full continuous inflow-outflow boundary estimate for $\phi_0 \neq 0$ and $u_n \neq 0$. -/
theorem neg_dotProduct_le_boundaryTermBT_add_sat_penalty {φ₀ un : ℝ}
    (hφ₀ : φ₀ ≠ 0) (hun : un ≠ 0) (ut p τn τt : ℝ) (G : Fin 3 → ℝ) :
    let Φ₁ : Fin 3 → ℝ := ![φ₀, φ₀ * un, φ₀ * ut]; let Φ₂ : Fin 3 → ℝ := ![p, τn, τt];
    let Wminus := incomingW un φ₀ Φ₁ Φ₂; -(G ⬝ᵥ G) ≤ boundaryTermBT un Φ₁ ut p τn τt +
      2 * (Wminus ⬝ᵥ (sqrtAbsIncomingLambda un *ᵥ inflowOutflowBC un Wminus G)) := by
  intro Φ₁ Φ₂ Wminus; rw [boundaryTermBT_eq_charDiag hφ₀ hun, charDiag_eq_outgoing_sub_incoming]
  have heq : outgoingW un φ₀ Φ₁ Φ₂ ⬝ᵥ (outgoingLambda un *ᵥ outgoingW un φ₀ Φ₁ Φ₂) -
      Wminus ⬝ᵥ ((1 / |un|) • Wminus) +
      2 * (Wminus ⬝ᵥ (sqrtAbsIncomingLambda un *ᵥ inflowOutflowBC un Wminus G)) =
      augmentedBoundaryTerm un 1 (outgoingW un φ₀ Φ₁ Φ₂) Wminus G := by
    rw [augmentedBoundaryTerm_def, one_smul]
  rw [heq]; exact neg_dotProduct_le_augmentedBoundaryTerm_one un _ Wminus G

/-! ### 4. Subsection 3.1.2: Solid-Wall Trace Operators and Penalty Cancellation -/

/-- Diagonal state-rescaling matrix $S_c(\phi_0) = \mathrm{diag}(1, 1/\phi_0, 1/\phi_0, 1)$. -/
noncomputable def scaleMatrixSc (φ₀ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1 / φ₀, 1 / φ₀, 1]
/-- Cyclic $3 \times 3$ permutation matrix $P_e$. -/
def permMatrixPe : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]

section SolidWallTrace
variable (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (n : EuclideanSpace ℝ (Fin 2))
/-- Two-by-two first-order viscous traction differential operator on velocity fields. -/
noncomputable def tractionDiff2x2 (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ := μ x • (rotMatrixN n *ᵥ
  ((Matrix.of ![![2 * n 0, n 1], ![0, n 0]] *ᵥ fun i ↦ partialDeriv 0 (fun y ↦ u y i) x) +
   (Matrix.of ![![n 1, 0], ![n 0, 2 * n 1]] *ᵥ fun i ↦ partialDeriv 1 (fun y ↦ u y i) x)))
/-- Scalar $(a, b)$-entry differential operator $T_{r_{ab}}$ of the $2 \times 2$ operator $T_r$. -/
noncomputable def tractionEntryOp (a b : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  μ x * ((rotMatrixN n * Matrix.of ![![2 * n 0, n 1], ![0, n 0]]) a b * partialDeriv 0 f x +
    (rotMatrixN n * Matrix.of ![![n 1, 0], ![n 0, 2 * n 1]]) a b * partialDeriv 1 f x)
/-- Repaired $3 \times 4$ differential traction-pressure operator $T_r$. -/
noncomputable def tractionOpTrRep (Ψ : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![tractionEntryOp μ n 0 0 (fun y ↦ Ψ y 1) x + tractionEntryOp μ n 0 1 (fun y ↦ Ψ y 2) x,
    tractionEntryOp μ n 1 0 (fun y ↦ Ψ y 1) x + tractionEntryOp μ n 1 1 (fun y ↦ Ψ y 2) x, Ψ x 3]
/-- Literal printed $3 \times 4$ differential operator $T_r$ repeating $T_{r_{11}}$ in row 0. -/
noncomputable def tractionOpTrPrinted (Ψ : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![tractionEntryOp μ n 0 0 (fun y ↦ Ψ y 1) x + tractionEntryOp μ n 0 0 (fun y ↦ Ψ y 2) x,
    tractionEntryOp μ n 1 0 (fun y ↦ Ψ y 1) x + tractionEntryOp μ n 1 1 (fun y ↦ Ψ y 2) x, Ψ x 3]
/-- Repaired composite boundary stress-pressure trace operator $R_2 = P_e T_r S_c$. -/
noncomputable def traceOpR2Rep (Φ : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  permMatrixPe *ᵥ tractionOpTrRep μ n (fun y ↦ scaleMatrixSc (Φ y 0) *ᵥ Φ y) x
/-- Literal printed composite boundary trace operator $P_e T_r^{\mathrm{printed}} S_c$. -/
noncomputable def traceOpR2Printed (Φ : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  permMatrixPe *ᵥ tractionOpTrPrinted μ n (fun y ↦ scaleMatrixSc (Φ y 0) *ᵥ Φ y) x
/-- Inflow characteristic trace operator $T_1 \Phi = A(u_n) (R_1 \Phi) + B(\phi_0) (R_2 \Phi)$. -/
noncomputable def inflowTraceOpT1 (Φ : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  charVecW1 (rotatedStatePhi1 n (Φ x) 1 / Φ x 0) (Φ x 0)
    (rotatedStatePhi1 n (Φ x)) (traceOpR2Rep μ n Φ x)
/-- Outflow characteristic trace operator $T_2 \Phi = B(\phi_0) (R_2 \Phi)$. -/
noncomputable def outflowTraceOpT2 (Φ : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ := charVecW2 (Φ x 0) (traceOpR2Rep μ n Φ x)

section TraceOpAPI
variable (φ₀ : ℝ) (v₄ : Fin 4 → ℝ) (v₃ : Fin 3 → ℝ) (a b : Fin 2)
  (f : EuclideanSpace ℝ (Fin 2) → ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
  (Ψ Φ : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 2))
theorem scaleMatrixSc_def : scaleMatrixSc φ₀ = Matrix.diagonal ![1, 1 / φ₀, 1 / φ₀, 1] := by rfl
@[simp, grind =] theorem scaleMatrixSc_mulVec_zero : (scaleMatrixSc φ₀ *ᵥ v₄) 0 = v₄ 0 := by
  simp [scaleMatrixSc_def, Matrix.mulVec_diagonal]
@[simp, grind =] theorem scaleMatrixSc_mulVec_one :
    (scaleMatrixSc φ₀ *ᵥ v₄) 1 = (1 / φ₀) * v₄ 1 := by
  simp [scaleMatrixSc_def, Matrix.mulVec_diagonal]
@[simp, grind =] theorem scaleMatrixSc_mulVec_two :
    (scaleMatrixSc φ₀ *ᵥ v₄) 2 = (1 / φ₀) * v₄ 2 := by
  simp [scaleMatrixSc_def, Matrix.mulVec_diagonal]
@[simp, grind =] theorem scaleMatrixSc_mulVec_three : (scaleMatrixSc φ₀ *ᵥ v₄) 3 = v₄ 3 := by
  simp [scaleMatrixSc_def, Matrix.mulVec_diagonal]
theorem permMatrixPe_def : permMatrixPe = Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]] := by rfl
@[simp, grind =] theorem permMatrixPe_mulVec : permMatrixPe *ᵥ v₃ = ![v₃ 2, v₃ 0, v₃ 1] := by
  ext i; fin_cases i <;> simp [permMatrixPe_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
theorem tractionDiff2x2_def : tractionDiff2x2 μ n u x = μ x • (rotMatrixN n *ᵥ
    ((Matrix.of ![![2 * n 0, n 1], ![0, n 0]] *ᵥ fun i ↦ partialDeriv 0 (fun y ↦ u y i) x) +
     (Matrix.of ![![n 1, 0], ![n 0, 2 * n 1]] *ᵥ fun i ↦ partialDeriv 1 (fun y ↦ u y i) x))) :=
  by rfl
@[simp, grind =] theorem tractionDiff2x2_zero :
    tractionDiff2x2 μ n u x 0 = μ x * (n 0 * (2 * n 0 * partialDeriv 0 (fun y ↦ u y 0) x +
      n 1 * (partialDeriv 0 (fun y ↦ u y 1) x + partialDeriv 1 (fun y ↦ u y 0) x)) +
      n 1 * (n 0 * (partialDeriv 0 (fun y ↦ u y 1) x + partialDeriv 1 (fun y ↦ u y 0) x) +
      2 * n 1 * partialDeriv 1 (fun y ↦ u y 1) x)) := by
  simp only [tractionDiff2x2_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.isValue, rotMatrixN_zero_zero, rotMatrixN_zero_one, Pi.add_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
@[simp, grind =] theorem tractionDiff2x2_one :
    tractionDiff2x2 μ n u x 1 = μ x * (-n 1 * (2 * n 0 * partialDeriv 0 (fun y ↦ u y 0) x +
      n 1 * (partialDeriv 0 (fun y ↦ u y 1) x + partialDeriv 1 (fun y ↦ u y 0) x)) +
      n 0 * (n 0 * (partialDeriv 0 (fun y ↦ u y 1) x + partialDeriv 1 (fun y ↦ u y 0) x) +
      2 * n 1 * partialDeriv 1 (fun y ↦ u y 1) x)) := by
  simp only [tractionDiff2x2_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.isValue, rotMatrixN_one_zero, rotMatrixN_one_one, Pi.add_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
theorem tractionEntryOp_def : tractionEntryOp μ n a b f x =
    μ x * ((rotMatrixN n * Matrix.of ![![2 * n 0, n 1], ![0, n 0]]) a b * partialDeriv 0 f x +
      (rotMatrixN n * Matrix.of ![![n 1, 0], ![n 0, 2 * n 1]]) a b * partialDeriv 1 f x) := by rfl
@[simp, grind =] theorem tractionEntryOp_zero_zero : tractionEntryOp μ n 0 0 f x =
    μ x * (2 * n 0 ^ 2 * partialDeriv 0 f x + 2 * n 0 * n 1 * partialDeriv 1 f x) := by
  simp only [tractionEntryOp_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    rotMatrixN_zero_zero, rotMatrixN_zero_one, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring
@[simp, grind =] theorem tractionEntryOp_zero_one : tractionEntryOp μ n 0 1 f x =
    μ x * (2 * n 0 * n 1 * partialDeriv 0 f x + 2 * n 1 ^ 2 * partialDeriv 1 f x) := by
  simp only [tractionEntryOp_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    rotMatrixN_zero_zero, rotMatrixN_zero_one, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring
@[simp, grind =] theorem tractionEntryOp_one_zero : tractionEntryOp μ n 1 0 f x =
    μ x * (-2 * n 0 * n 1 * partialDeriv 0 f x + (n 0 ^ 2 - n 1 ^ 2) * partialDeriv 1 f x) := by
  simp only [tractionEntryOp_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    rotMatrixN_one_zero, rotMatrixN_one_one, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring
@[simp, grind =] theorem tractionEntryOp_one_one : tractionEntryOp μ n 1 1 f x =
    μ x * ((n 0 ^ 2 - n 1 ^ 2) * partialDeriv 0 f x + 2 * n 0 * n 1 * partialDeriv 1 f x) := by
  simp only [tractionEntryOp_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    rotMatrixN_one_zero, rotMatrixN_one_one, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring
theorem tractionOpTrRep_def : tractionOpTrRep μ n Ψ x =
    ![tractionEntryOp μ n 0 0 (fun y ↦ Ψ y 1) x + tractionEntryOp μ n 0 1 (fun y ↦ Ψ y 2) x,
      tractionEntryOp μ n 1 0 (fun y ↦ Ψ y 1) x + tractionEntryOp μ n 1 1 (fun y ↦ Ψ y 2) x,
      Ψ x 3] := by rfl
@[simp, grind =] theorem tractionOpTrRep_zero : tractionOpTrRep μ n Ψ x 0 =
    tractionEntryOp μ n 0 0 (fun y ↦ Ψ y 1) x + tractionEntryOp μ n 0 1 (fun y ↦ Ψ y 2) x := by rfl
@[simp, grind =] theorem tractionOpTrRep_one : tractionOpTrRep μ n Ψ x 1 =
    tractionEntryOp μ n 1 0 (fun y ↦ Ψ y 1) x + tractionEntryOp μ n 1 1 (fun y ↦ Ψ y 2) x := by rfl
@[simp, grind =] theorem tractionOpTrRep_two : tractionOpTrRep μ n Ψ x 2 = Ψ x 3 := by rfl
theorem tractionOpTrPrinted_def : tractionOpTrPrinted μ n Ψ x =
    ![tractionEntryOp μ n 0 0 (fun y ↦ Ψ y 1) x + tractionEntryOp μ n 0 0 (fun y ↦ Ψ y 2) x,
      tractionEntryOp μ n 1 0 (fun y ↦ Ψ y 1) x + tractionEntryOp μ n 1 1 (fun y ↦ Ψ y 2) x,
      Ψ x 3] := by rfl
@[simp, grind =] theorem tractionOpTrPrinted_zero : tractionOpTrPrinted μ n Ψ x 0 =
    tractionEntryOp μ n 0 0 (fun y ↦ Ψ y 1) x + tractionEntryOp μ n 0 0 (fun y ↦ Ψ y 2) x := by rfl
@[simp, grind =] theorem tractionOpTrPrinted_one : tractionOpTrPrinted μ n Ψ x 1 =
    tractionEntryOp μ n 1 0 (fun y ↦ Ψ y 1) x + tractionEntryOp μ n 1 1 (fun y ↦ Ψ y 2) x := by rfl
@[simp, grind =] theorem tractionOpTrPrinted_two : tractionOpTrPrinted μ n Ψ x 2 = Ψ x 3 := by rfl
theorem traceOpR2Rep_def : traceOpR2Rep μ n Φ x =
    permMatrixPe *ᵥ tractionOpTrRep μ n (fun y ↦ scaleMatrixSc (Φ y 0) *ᵥ Φ y) x := by rfl
@[simp, grind =] theorem traceOpR2Rep_zero : traceOpR2Rep μ n Φ x 0 = Φ x 3 := by
  simp [traceOpR2Rep_def]
@[simp, grind =] theorem traceOpR2Rep_one : traceOpR2Rep μ n Φ x 1 =
    tractionEntryOp μ n 0 0 (fun y ↦ (1 / Φ y 0) * Φ y 1) x +
      tractionEntryOp μ n 0 1 (fun y ↦ (1 / Φ y 0) * Φ y 2) x := by simp [traceOpR2Rep_def]
@[simp, grind =] theorem traceOpR2Rep_two : traceOpR2Rep μ n Φ x 2 =
    tractionEntryOp μ n 1 0 (fun y ↦ (1 / Φ y 0) * Φ y 1) x +
      tractionEntryOp μ n 1 1 (fun y ↦ (1 / Φ y 0) * Φ y 2) x := by simp [traceOpR2Rep_def]
theorem traceOpR2Printed_def : traceOpR2Printed μ n Φ x =
    permMatrixPe *ᵥ tractionOpTrPrinted μ n (fun y ↦ scaleMatrixSc (Φ y 0) *ᵥ Φ y) x := by rfl
@[simp, grind =] theorem traceOpR2Printed_zero : traceOpR2Printed μ n Φ x 0 = Φ x 3 := by
  simp [traceOpR2Printed_def]
@[simp, grind =] theorem traceOpR2Printed_one : traceOpR2Printed μ n Φ x 1 =
    tractionEntryOp μ n 0 0 (fun y ↦ (1 / Φ y 0) * Φ y 1) x +
      tractionEntryOp μ n 0 0 (fun y ↦ (1 / Φ y 0) * Φ y 2) x := by simp [traceOpR2Printed_def]
@[simp, grind =] theorem traceOpR2Printed_two : traceOpR2Printed μ n Φ x 2 =
    tractionEntryOp μ n 1 0 (fun y ↦ (1 / Φ y 0) * Φ y 1) x +
      tractionEntryOp μ n 1 1 (fun y ↦ (1 / Φ y 0) * Φ y 2) x := by simp [traceOpR2Printed_def]
theorem inflowTraceOpT1_def : inflowTraceOpT1 μ n Φ x =
    charVecW1 (rotatedStatePhi1 n (Φ x) 1 / Φ x 0) (Φ x 0)
      (rotatedStatePhi1 n (Φ x)) (traceOpR2Rep μ n Φ x) := by rfl
theorem outflowTraceOpT2_def :
    outflowTraceOpT2 μ n Φ x = charVecW2 (Φ x 0) (traceOpR2Rep μ n Φ x) := by rfl
end TraceOpAPI

/-- `tractionDiff2x2` equals the rotated viscous traction of the Newtonian viscous stress tensor. -/
theorem tractionDiff2x2_eq_rotatedTractionVec
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    tractionDiff2x2 μ n u x = rotatedTractionVec (Matrix.of fun i j ↦ μ x *
      (partialDeriv j (fun y ↦ u y i) x + partialDeriv i (fun y ↦ u y j) x)) n := by
  ext k; fin_cases k <;> dsimp
  · rw [tractionDiff2x2_zero, rotatedTractionVec_zero]; simp only [Matrix.of_apply]; ring
  · rw [tractionDiff2x2_one, rotatedTractionVec_one]; simp only [Matrix.of_apply]; ring
private lemma tractionEntryOp_congr_nhds (a b : Fin 2)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hfg : f =ᶠ[𝓝 x] g) :
    tractionEntryOp μ n a b f x = tractionEntryOp μ n a b g x := by
  rw [tractionEntryOp_def, tractionEntryOp_def, partialDeriv_congr_nhds 0 hfg,
    partialDeriv_congr_nhds 1 hfg]
/-- When $\phi_0 \neq 0$ near $x$, `traceOpR2Rep` evaluates at $x$ to $[p, \tau_n, \tau_t]^T$. -/
theorem traceOpR2Rep_eq_boundaryStatePhi2 (φ₀ p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hφ₀ : ∀ᶠ y in 𝓝 x, φ₀ y ≠ 0) :
    let Φ : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ :=
      fun y ↦ ![φ₀ y, φ₀ y * u y 0, φ₀ y * u y 1, p y]
    traceOpR2Rep μ n Φ x = boundaryStatePhi2 (p x) (Matrix.of fun i j ↦ μ x *
      (partialDeriv j (fun y ↦ u y i) x + partialDeriv i (fun y ↦ u y j) x)) n := by
  intro Φ; have hu0 : (fun y ↦ (1 / Φ y 0) * Φ y 1) =ᶠ[𝓝 x] (fun y ↦ u y 0) := by
    filter_upwards [hφ₀] with y hy
    simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hy]
  have hu1 : (fun y ↦ (1 / Φ y 0) * Φ y 2) =ᶠ[𝓝 x] (fun y ↦ u y 1) := by
    filter_upwards [hφ₀] with y hy
    simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val]; field_simp [hy]
  have htr := tractionDiff2x2_eq_rotatedTractionVec μ n u x; ext k; fin_cases k <;> dsimp
  · simp [Φ]
  · rw [boundaryStatePhi2_one, ← congrFun htr 0, traceOpR2Rep_one,
      tractionEntryOp_congr_nhds μ n 0 0 hu0, tractionEntryOp_congr_nhds μ n 0 1 hu1,
      tractionEntryOp_zero_zero, tractionEntryOp_zero_one, tractionDiff2x2_zero]; ring
  · rw [boundaryStatePhi2_two, ← congrFun htr 1, traceOpR2Rep_two,
      tractionEntryOp_congr_nhds μ n 1 0 hu0, tractionEntryOp_congr_nhds μ n 1 1 hu1,
      tractionEntryOp_one_zero, tractionEntryOp_one_one, tractionDiff2x2_one]; ring
/-- Pointwise evaluation of `traceOpR2Rep` when $\phi_0$ is continuous at $x$ and nonzero. -/
theorem traceOpR2Rep_eq_boundaryStatePhi2_of_continuousAt (φ₀ p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousAt φ₀ x) (hφ₀ : φ₀ x ≠ 0) :
    let Φ : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ :=
      fun y ↦ ![φ₀ y, φ₀ y * u y 0, φ₀ y * u y 1, p y]
    traceOpR2Rep μ n Φ x = boundaryStatePhi2 (p x) (Matrix.of fun i j ↦ μ x *
      (partialDeriv j (fun y ↦ u y i) x + partialDeriv i (fun y ↦ u y j) x)) n :=
  traceOpR2Rep_eq_boundaryStatePhi2 μ n φ₀ p u (hcont.eventually_ne hφ₀)
/-- When $\phi_0 \neq 0$ near $x$, `inflowTraceOpT1` recovers $W_1(x)$. -/
theorem inflowTraceOpT1_eq_charVecW1 (φ₀ p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hφ₀ : ∀ᶠ y in 𝓝 x, φ₀ y ≠ 0) :
    let Φ : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ :=
      fun y ↦ ![φ₀ y, φ₀ y * u y 0, φ₀ y * u y 1, p y]
    inflowTraceOpT1 μ n Φ x = charVecW1 (normalVel n (u x)) (φ₀ x) (rotatedStatePhi1 n (Φ x))
      (boundaryStatePhi2 (p x) (Matrix.of fun i j ↦ μ x *
        (partialDeriv j (fun y ↦ u y i) x + partialDeriv i (fun y ↦ u y j) x)) n) := by
  intro Φ; have hx : φ₀ x ≠ 0 := hφ₀.self_of_nhds
  rw [inflowTraceOpT1_def, traceOpR2Rep_eq_boundaryStatePhi2 μ n φ₀ p u hφ₀]
  have hrot : rotatedStatePhi1 n (Φ x) 1 = φ₀ x * normalVel n (u x) := by
    simp [Φ, normalVel_def]; ring
  have hdiv : rotatedStatePhi1 n (Φ x) 1 / Φ x 0 = normalVel n (u x) := by
    rw [hrot]; simp [Φ, mul_div_cancel_left₀ _ hx]
  rw [hdiv]; rfl
/-- When $\phi_0 \neq 0$ near $x$, `outflowTraceOpT2` recovers $W_2(x)$. -/
theorem outflowTraceOpT2_eq_charVecW2 (φ₀ p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hφ₀ : ∀ᶠ y in 𝓝 x, φ₀ y ≠ 0) :
    let Φ : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ :=
      fun y ↦ ![φ₀ y, φ₀ y * u y 0, φ₀ y * u y 1, p y]
    outflowTraceOpT2 μ n Φ x = charVecW2 (φ₀ x) (boundaryStatePhi2 (p x) (Matrix.of fun i j ↦ μ x *
      (partialDeriv j (fun y ↦ u y i) x + partialDeriv i (fun y ↦ u y j) x)) n) := by
  intro Φ; rw [outflowTraceOpT2_def, traceOpR2Rep_eq_boundaryStatePhi2 μ n φ₀ p u hφ₀]; rfl
end SolidWallTrace

/-- Solid-wall grouping of the unrestrained block boundary term plus two weak penalty pairings. -/
theorem solidWall_grouped_eq (un φ₀ : ℝ) (Φ₁ Φ₂ : Fin 3 → ℝ) (Φ pen₁ pen₂ : Fin 4 → ℝ) :
    Sum.elim Φ₁ Φ₂ ⬝ᵥ (blockBoundaryMatrix un φ₀ *ᵥ Sum.elim Φ₁ Φ₂) +
      2 * (Φ ⬝ᵥ pen₁) + 2 * (Φ ⬝ᵥ pen₂) = (Φ₁ ⬝ᵥ (boundaryMatrixA un *ᵥ Φ₁) + 2 * (Φ ⬝ᵥ pen₁)) +
        (2 * (Φ₁ ⬝ᵥ (boundaryMatrixB φ₀ *ᵥ Φ₂)) + 2 * (Φ ⬝ᵥ pen₂)) := by
  rw [blockBoundaryMatrix_quad_eq]; ring
/-- Solid-wall convective bracket transpose reduction with $S_1 = R_1(n)^T S_1'$. -/
theorem solidWall_bracket1_transpose_eq (n : EuclideanSpace ℝ (Fin 2)) (un : ℝ)
    (Φ : Fin 4 → ℝ) (S₁' : Matrix (Fin 3) (Fin 3) ℝ) (BC₁ : Fin 3 → ℝ) :
    let Φ₁ := rotatedStatePhi1 n Φ
    Φ₁ ⬝ᵥ (boundaryMatrixA un *ᵥ Φ₁) + 2 * (Φ ⬝ᵥ (((projMatrixR1 n)ᵀ * S₁') *ᵥ BC₁)) =
      Φ₁ ⬝ᵥ (boundaryMatrixA un *ᵥ Φ₁) + 2 * (Φ₁ ⬝ᵥ (S₁' *ᵥ BC₁)) := by
  intro Φ₁; rw [dotProduct_transpose_mul_mulVec, ← rotatedStatePhi1_def]
/-- Solid-wall convective bracket with scalar penalty $S_1' = \sigma_1 I_3$. -/
theorem solidWall_bracket1_scalar_eq (un σ₁ : ℝ) (Φ₁ : Fin 3 → ℝ) :
    Φ₁ ⬝ᵥ (boundaryMatrixA un *ᵥ Φ₁) +
        2 * (Φ₁ ⬝ᵥ ((σ₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ (boundaryMatrixA un *ᵥ Φ₁))) =
      (1 + 2 * σ₁) * (Φ₁ ⬝ᵥ (boundaryMatrixA un *ᵥ Φ₁)) := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]; ring
/-- Exact cancellation of the solid-wall convective bracket at $\sigma_1 = -1 / 2$. -/
theorem solidWall_bracket1_cancel_neg_half (n : EuclideanSpace ℝ (Fin 2)) (un : ℝ)
    (Φ : Fin 4 → ℝ) : let Φ₁ := rotatedStatePhi1 n Φ
    Φ₁ ⬝ᵥ (boundaryMatrixA un *ᵥ Φ₁) +
      2 * (Φ ⬝ᵥ (((projMatrixR1 n)ᵀ * ((-1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) *ᵥ
        (boundaryMatrixA un *ᵥ Φ₁))) = 0 := by
  intro Φ₁; rw [solidWall_bracket1_transpose_eq, solidWall_bracket1_scalar_eq]; ring
/-- Factorization $\sigma_1 R_1(n)^T A(u_n) \Phi_1 = (\sigma_1 u_n) R_1(n)^T \Phi_1$. -/
theorem solidWall_penalty1_eq_smul (n : EuclideanSpace ℝ (Fin 2)) (σ₁ un : ℝ) (Φ₁ : Fin 3 → ℝ) :
    σ₁ • ((projMatrixR1 n)ᵀ *ᵥ (boundaryMatrixA un *ᵥ Φ₁)) =
      (σ₁ * un) • ((projMatrixR1 n)ᵀ *ᵥ Φ₁) := by
  rw [boundaryMatrixA_mulVec, Matrix.mulVec_smul, smul_smul]
/-- Accuracy equivalence for the first solid-wall penalty when $\sigma_1 \neq 0$, $\phi_0 > 0$,
and $\|n\| = 1$. -/
theorem solidWall_penalty1_eq_zero_iff {n : EuclideanSpace ℝ (Fin 2)} {σ₁ φ₀ : ℝ}
    (hσ₁ : σ₁ ≠ 0) (hφ₀ : 0 < φ₀) (hn : ‖n‖ = 1) (un ut : ℝ) :
    let Φ₁ : Fin 3 → ℝ := ![φ₀, φ₀ * un, φ₀ * ut]
    σ₁ • ((projMatrixR1 n)ᵀ *ᵥ (boundaryMatrixA un *ᵥ Φ₁)) = 0 ↔ un = 0 := by
  intro Φ₁; rw [solidWall_penalty1_eq_smul, ← Matrix.mulVec_smul]; constructor
  · intro h0
    have hvec : (σ₁ * un) • Φ₁ = 0 :=
      mulVec_projMatrixR1_transpose_injective hn (by simpa using h0)
    have hcomp0 : (σ₁ * un) * φ₀ = 0 := by simpa [Φ₁] using congrFun hvec 0
    rcases mul_eq_zero.mp hcomp0 with hσun | hφ₀_zero
    · exact (mul_eq_zero.mp hσun).resolve_left hσ₁
    · exact absurd hφ₀_zero hφ₀.ne'
  · rintro rfl; simp
/-- Solid-wall viscous-pressure bracket transpose reduction for a linear $3 \times 4$ matrix $R_2$.
-/
theorem solidWall_bracket2_matrix_transpose_eq (φ₀ : ℝ) (Φ₁ : Fin 3 → ℝ) (Φ : Fin 4 → ℝ)
    (R₂ : Matrix (Fin 3) (Fin 4) ℝ) (S₂' : Matrix (Fin 3) (Fin 3) ℝ) (BC₂ : Fin 3 → ℝ) :
    2 * (Φ₁ ⬝ᵥ (boundaryMatrixB φ₀ *ᵥ (R₂ *ᵥ Φ))) + 2 * (Φ ⬝ᵥ ((R₂ᵀ * S₂') *ᵥ BC₂)) =
      2 * ((boundaryMatrixB φ₀ *ᵥ (R₂ *ᵥ Φ)) ⬝ᵥ Φ₁) + 2 * ((R₂ *ᵥ Φ) ⬝ᵥ (S₂' *ᵥ BC₂)) := by
  rw [dotProduct_transpose_mul_mulVec, dotProduct_comm Φ₁]
/-- Solid-wall viscous-pressure bracket with scalar penalty $S_2' = \sigma_2 I_3$. -/
theorem solidWall_bracket2_scalar_eq (φ₀ σ₂ : ℝ) (Φ₁ Φ₂ : Fin 3 → ℝ) :
    2 * ((boundaryMatrixB φ₀ *ᵥ Φ₂) ⬝ᵥ Φ₁) +
        2 * (Φ₂ ⬝ᵥ ((σ₂ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ((boundaryMatrixB φ₀)ᵀ *ᵥ Φ₁))) =
      2 * (1 + σ₂) * ((boundaryMatrixB φ₀ *ᵥ Φ₂) ⬝ᵥ Φ₁) := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]; ring
/-- Exact cancellation of the solid-wall viscous-pressure bracket at $\sigma_2 = -1$. -/
theorem solidWall_bracket2_cancel_neg_one (φ₀ : ℝ) (Φ₁ Φ₂ : Fin 3 → ℝ) :
    2 * ((boundaryMatrixB φ₀ *ᵥ Φ₂) ⬝ᵥ Φ₁) +
      2 * (Φ₂ ⬝ᵥ (((-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
        ((boundaryMatrixB φ₀)ᵀ *ᵥ Φ₁))) = 0 := by rw [solidWall_bracket2_scalar_eq]; ring
/-- Complete solid-wall boundary cancellation at $\sigma_1 = -1 / 2$ and $\sigma_2 = -1$. -/
theorem solidWall_total_cancel (n : EuclideanSpace ℝ (Fin 2)) (un φ₀ : ℝ)
    (Φ : Fin 4 → ℝ) (Φ₂ : Fin 3 → ℝ) : let Φ₁ := rotatedStatePhi1 n Φ
    Sum.elim Φ₁ Φ₂ ⬝ᵥ (blockBoundaryMatrix un φ₀ *ᵥ Sum.elim Φ₁ Φ₂) +
      2 * (Φ ⬝ᵥ (((projMatrixR1 n)ᵀ * ((-1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) *ᵥ
        (boundaryMatrixA un *ᵥ Φ₁))) + 2 * (Φ₂ ⬝ᵥ (((-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
        ((boundaryMatrixB φ₀)ᵀ *ᵥ Φ₁))) = 0 := by
  intro Φ₁; rw [blockBoundaryMatrix_quad_eq]; have h1 := solidWall_bracket1_cancel_neg_half n un Φ
  have h2 := solidWall_bracket2_cancel_neg_one φ₀ Φ₁ Φ₂
  dsimp at h1; linarith [dotProduct_comm Φ₁ (boundaryMatrixB φ₀ *ᵥ Φ₂)]
/-- Explicit evaluation $B(\phi_0)^T [\phi_0, \phi_0 u_n, \phi_0 u_t]^T = [u_n, -u_n, -u_t]^T$
whenever $\phi_0 \neq 0$. -/
theorem boundaryMatrixB_transpose_mulVec_eq {φ₀ : ℝ} (hφ₀ : φ₀ ≠ 0) (un ut : ℝ) :
    (boundaryMatrixB φ₀)ᵀ *ᵥ ![φ₀, φ₀ * un, φ₀ * ut] = ![un, -un, -ut] := by
  ext i; fin_cases i <;>
    simp [boundaryMatrixB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> field_simp [hφ₀]
/-- No-slip accuracy equivalence for $\phi_0 \neq 0$:
$B(\phi_0)^T [\phi_0, \phi_0 u_n, \phi_0 u_t]^T = 0 \leftrightarrow u_n = 0 \land u_t = 0$. -/
theorem boundaryMatrixB_transpose_mulVec_eq_zero_iff {φ₀ : ℝ} (hφ₀ : φ₀ ≠ 0) (un ut : ℝ) :
    (boundaryMatrixB φ₀)ᵀ *ᵥ ![φ₀, φ₀ * un, φ₀ * ut] = 0 ↔ un = 0 ∧ ut = 0 := by
  rw [boundaryMatrixB_transpose_mulVec_eq hφ₀]; constructor
  · intro h0; exact ⟨by simpa using congrFun h0 0, neg_eq_zero.mp (by simpa using congrFun h0 2)⟩
  · rintro ⟨rfl, rfl⟩; ext i; fin_cases i <;> simp

/-- Consistency accuracy equivalence for the scaled solid-wall penalty
$\sigma_2 B(\phi_0)^T [\phi_0, \phi_0 u_n, \phi_0 u_t]^T = 0 \leftrightarrow u_n = 0 \land u_t = 0$
whenever $\sigma_2 \ne 0$ and $\phi_0 \ne 0$. -/
theorem solidWall_penalty2_eq_zero_iff {σ₂ φ₀ : ℝ} (hσ₂ : σ₂ ≠ 0) (hφ₀ : φ₀ ≠ 0) (un ut : ℝ) :
    (σ₂ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
        ((boundaryMatrixB φ₀)ᵀ *ᵥ ![φ₀, φ₀ * un, φ₀ * ut]) = 0 ↔ un = 0 ∧ ut = 0 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_zero]
  simp only [hσ₂, false_or]
  exact boundaryMatrixB_transpose_mulVec_eq_zero_iff hφ₀ un ut

/-- Direct solid-wall vanishing of the unrestrained boundary term `boundaryTermBT` when
$u_n = 0$ and $u_t = 0$. -/
theorem boundaryTermBT_eq_zero_of_solidWall (Φ₁ : Fin 3 → ℝ) (p τn τt : ℝ) :
    boundaryTermBT 0 Φ₁ 0 p τn τt = 0 := by
  simp [boundaryTermBT_def]

/-- Solid-wall total boundary cancellation in paired penalty form: for any second penalty vector
`pen₂ : Fin 4 → ℝ` realizing the formal trace-operator transpose pairing
`Φ ⬝ᵥ pen₂ = Φ₂ ⬝ᵥ (((-1 : ℝ) • 1) *ᵥ ((boundaryMatrixB φ₀)ᵀ *ᵥ Φ₁))`, adding both weak
penalties `pen₁ + pen₂` cancels the unrestrained boundary quadratic form identically. -/
theorem solidWall_total_cancel_paired (n : EuclideanSpace ℝ (Fin 2)) (un φ₀ : ℝ)
    (Φ pen₂ : Fin 4 → ℝ) (Φ₂ : Fin 3 → ℝ)
    (hpen₂ : Φ ⬝ᵥ pen₂ =
      Φ₂ ⬝ᵥ (((-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
        ((boundaryMatrixB φ₀)ᵀ *ᵥ rotatedStatePhi1 n Φ))) :
    let Φ₁ := rotatedStatePhi1 n Φ
    let pen₁ := ((projMatrixR1 n)ᵀ * ((-1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) *ᵥ
      (boundaryMatrixA un *ᵥ Φ₁)
    Sum.elim Φ₁ Φ₂ ⬝ᵥ (blockBoundaryMatrix un φ₀ *ᵥ Sum.elim Φ₁ Φ₂) +
      2 * (Φ ⬝ᵥ (pen₁ + pen₂)) = 0 := by
  intro Φ₁ pen₁
  rw [dotProduct_add, mul_add, ← add_assoc, hpen₂]
  exact solidWall_total_cancel n un φ₀ Φ Φ₂

/-- Physical solid-wall cancellation of `boundaryTermBT` using the repaired differential boundary
trace operator `R₂ = P_e T_r S_c` (`traceOpR2Rep`, Eq. (3.23)): when `φ₀ ≠ 0` near `x`, setting
`Φ y = ![φ₀ y, φ₀ y * u y 0, φ₀ y * u y 1, p y]` and choosing `pen₂` realizing the formal
`R₂ᵀ` transpose pairing with `Φ₂ = traceOpR2Rep μ n Φ x` cancels `boundaryTermBT` identically. -/
theorem boundaryTermBT_solidWall_cancel_traceOp
    (μ φ₀ p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (n x : EuclideanSpace ℝ (Fin 2)) (hφ₀ : ∀ᶠ y in 𝓝 x, φ₀ y ≠ 0)
    (pen₂ : Fin 4 → ℝ)
    (hpen₂ : let Φ : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ :=
        fun y ↦ ![φ₀ y, φ₀ y * u y 0, φ₀ y * u y 1, p y]
      Φ x ⬝ᵥ pen₂ =
        traceOpR2Rep μ n Φ x ⬝ᵥ (((-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
          ((boundaryMatrixB (φ₀ x))ᵀ *ᵥ rotatedStatePhi1 n (Φ x)))) :
    let Φ : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ :=
      fun y ↦ ![φ₀ y, φ₀ y * u y 0, φ₀ y * u y 1, p y]
    let Φ₁ := rotatedStatePhi1 n (Φ x)
    let τStar := Matrix.of fun i j ↦ μ x *
      (partialDeriv j (fun y ↦ u y i) x + partialDeriv i (fun y ↦ u y j) x)
    let pen₁ := ((projMatrixR1 n)ᵀ * ((-1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) *ᵥ
      (boundaryMatrixA (normalVel n (u x)) *ᵥ Φ₁)
    boundaryTermBT (normalVel n (u x)) Φ₁ (tangentialVel n (u x)) (p x)
        (rotatedTractionVec τStar n 0) (rotatedTractionVec τStar n 1) +
      2 * (Φ x ⬝ᵥ (pen₁ + pen₂)) = 0 := by
  intro Φ Φ₁ τStar pen₁
  have htr := traceOpR2Rep_eq_boundaryStatePhi2 μ n φ₀ p u hφ₀
  dsimp only at htr hpen₂
  have hbt := boundaryTermBT_eq_blockQuadratic hφ₀.self_of_nhds (normalVel n (u x))
    (tangentialVel n (u x)) (p x) (rotatedTractionVec τStar n 0) (rotatedTractionVec τStar n 1)
  have hrot : rotatedStatePhi1 n (Φ x) =
      ![φ₀ x, φ₀ x * normalVel n (u x), φ₀ x * tangentialVel n (u x)] := by
    simpa only [Φ] using rotatedStatePhi1_transformed n (u x) (φ₀ x) (p x)
  have hcancel := solidWall_total_cancel_paired n (normalVel n (u x)) (φ₀ x) (Φ x) pen₂
    (traceOpR2Rep μ n Φ x) hpen₂
  dsimp only at hbt hcancel ⊢
  dsimp only [Φ₁]
  rw [hrot, hbt, ← hrot, ← boundaryStatePhi2_def, ← htr]
  exact hcancel

end Papers.arxiv_2406_19525
