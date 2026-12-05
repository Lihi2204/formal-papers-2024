module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Shubhaditya Burela, and
Philipp Schulze, "Optimal control for a class of linear transport-dominated systems via the
shifted proper orthogonal decomposition", arXiv:2412.18950 (arXiv:2412.18950v1, 2024-12-25),
https://arxiv.org/abs/2412.18950v1. Original paper copyright (c) 2024 Tobias Breiten,
Shubhaditya Burela, and Philipp Schulze, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or licensor is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_18950.SpodTensorCalculus

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# First-Optimize-Then-Reduce (FOTR) Optimality System for the sPOD-Galerkin Method

Formalization of the first-optimize-then-reduce (FOTR) necessary optimality system and terminal
mass-matrix singularity/regularization analysis for the sPOD-Galerkin method in Section 3.2
(lines 493–508) of Breiten, Burela, and Schulze (`arXiv:2412.18950v1`).

## Main declarations

- FOTR operators (lines 503–504): `spodFotrA1`, `spodFotrA2`, `spodFotrA1_eq_transpose`,
  `spodFotrAdjointRhsMatrix`, `spodFotrAdjointRhsMatrix_eq_spodRhsMatrix_transpose`.
- FOTR adjoint ODE & Galerkin projection (lines 493, 498):
  `IsSpodFotrAdjointODEAt`, `spodFotrAdjointResidual`, `isSpodFotrAdjointODEAt_iff_fromBlocks`,
  `isSpodFotrAdjointODEAt_iff_residual_orthogonal`,
  `isSpodFotrAdjointODEAt_iff_jacobian_transpose_mulVec_residual`,
  `isSpodFotrAdjointODEAt_iff_forall_dotProduct_residual`,
  `isSpodFotrAdjointODEAt_iff_deriv_residual_orthogonal`.
- Terminal condition & Remark 3.2 (lines 499, 505–508): `IsSpodFotrAdjointSol`,
  `isSpodFotrAdjointSol_of_hasDerivAt`, `spodFotr_terminal_proj_zero`,
  `spodLift_terminal_zero_of_isSpodFotrAdjointSol`,
  `zero_amp_isSpodFotrAdjointSol_of_exact_tracking`, `spodFotr_terminal_ampBlockDiag_eq_zero`,
  `not_posDef_spodFotr_terminal_massMatrix`, `not_isUnit_spodFotr_terminal_massMatrix`,
  `det_spodFotr_terminal_massMatrix_eq_zero`, `spodRegularizedMassMatrix`,
  `spodRegularizedMassMatrix_isSymm`, `spodRegularizedMassMatrix_posDef`,
  `spodRegularizedMassMatrix_posDef_iff`, `spodRegularizedMassMatrix_isUnit`.
- Control gradient, full FOTR optimality & witnesses (lines 495–497, 500): `spodFotrGrad`,
  `spodFotrGrad_eq_fomReducedGrad_spodLift`, `IsSpodFotrOptimality`,
  `isSpodFotrOptimality_iff_printed_init_of_subsingleton`,
  `spodFotr_two_frame_init_counterexample`, `exists_nontrivial_spodFotrOptimality_witness`.
-/

public section

namespace Papers.arxiv_2412_18950

open MeasureTheory Set
open scoped Matrix BigOperators

/-! ### 1. FOTR Adjoint System Matrices -/

section FotrSystemMatrices
variable {m r_a κ_a : Type*} {ρ_a : κ_a → Type*} [Fintype m]

/-- Reduced FOTR adjoint matrix `A_{1,sa} = V_{sa}ᵀ * Aᵀ * V_{sa}` assembled using `Aᵀ`. -/
def spodFotrA1 (A : Matrix m m ℝ) (V_sa : Matrix m r_a ℝ) : Matrix r_a r_a ℝ := spodA1 Aᵀ V_sa

theorem spodFotrA1_def (A : Matrix m m ℝ) (V_sa : Matrix m r_a ℝ) :
    spodFotrA1 A V_sa = spodA1 Aᵀ V_sa := by rfl

theorem spodFotrA1_apply (A : Matrix m m ℝ) (V_sa : Matrix m r_a ℝ) (i j : r_a) :
    spodFotrA1 A V_sa i j = (V_saᵀ * Aᵀ * V_sa) i j := by rfl

/-- Transpose identity relating `spodFotrA1` to the primal reduced operator `spodA1`. -/
@[simp] theorem spodFotrA1_eq_transpose (A : Matrix m m ℝ) (V_sa : Matrix m r_a ℝ) :
    spodFotrA1 A V_sa = (spodA1 A V_sa)ᵀ := by
  simp only [spodFotrA1_def, spodA1_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- Reduced FOTR adjoint cross matrix `A_{2,sa} = W_{sa}ᵀ * Aᵀ * V_{sa}` assembled using `Aᵀ`. -/
def spodFotrA2 (A : Matrix m m ℝ) (V_sa W_sa : Matrix m r_a ℝ) : Matrix r_a r_a ℝ :=
  spodA2 Aᵀ V_sa W_sa

theorem spodFotrA2_def (A : Matrix m m ℝ) (V_sa W_sa : Matrix m r_a ℝ) :
    spodFotrA2 A V_sa W_sa = spodA2 Aᵀ V_sa W_sa := by rfl

theorem spodFotrA2_apply (A : Matrix m m ℝ) (V_sa W_sa : Matrix m r_a ℝ)
    (i j : r_a) : spodFotrA2 A V_sa W_sa i j = (W_saᵀ * Aᵀ * V_sa) i j := by rfl

section BlockRhs
variable [Fintype κ_a] [DecidableEq κ_a] [∀ k, Fintype (ρ_a k)]
  (A : Matrix m m ℝ) (V_sa W_sa : Matrix m (Sigma ρ_a) ℝ) (a_sa : Sigma ρ_a → ℝ)

/-- Right-hand side `2 × 2` block FOTR adjoint operator `[[A_{1,sa}, 0], [D_{sa}ᵀ A_{2,sa}, 0]]`. -/
def spodFotrAdjointRhsMatrix : Matrix (Sigma ρ_a ⊕ κ_a) (Sigma ρ_a ⊕ κ_a) ℝ :=
  Matrix.fromBlocks (spodFotrA1 A V_sa) 0 ((spodAmpBlockDiag a_sa)ᵀ * spodFotrA2 A V_sa W_sa) 0

theorem spodFotrAdjointRhsMatrix_def : spodFotrAdjointRhsMatrix A V_sa W_sa a_sa =
    Matrix.fromBlocks (spodFotrA1 A V_sa) 0
      ((spodAmpBlockDiag a_sa)ᵀ * spodFotrA2 A V_sa W_sa) 0 := by rfl

/-- `spodFotrAdjointRhsMatrix` coincides with `spodRhsMatrix` applied to `Aᵀ`. -/
theorem spodFotrAdjointRhsMatrix_eq_spodRhsMatrix_transpose :
    spodFotrAdjointRhsMatrix A V_sa W_sa a_sa = spodRhsMatrix Aᵀ V_sa W_sa a_sa := by rfl

@[simp, grind =] theorem spodFotrAdjointRhsMatrix_toBlocks₁₁ :
    (spodFotrAdjointRhsMatrix A V_sa W_sa a_sa).toBlocks₁₁ = (spodA1 A V_sa)ᵀ := by
  simp [spodFotrAdjointRhsMatrix_def]

@[simp, grind =] theorem spodFotrAdjointRhsMatrix_toBlocks₁₂ :
    (spodFotrAdjointRhsMatrix A V_sa W_sa a_sa).toBlocks₁₂ = 0 := by rfl

@[simp, grind =] theorem spodFotrAdjointRhsMatrix_toBlocks₂₁ :
    (spodFotrAdjointRhsMatrix A V_sa W_sa a_sa).toBlocks₂₁ =
      (spodAmpBlockDiag a_sa)ᵀ * spodFotrA2 A V_sa W_sa := by rfl

@[simp, grind =] theorem spodFotrAdjointRhsMatrix_toBlocks₂₂ :
    (spodFotrAdjointRhsMatrix A V_sa W_sa a_sa).toBlocks₂₂ = 0 := by rfl

end BlockRhs
end FotrSystemMatrices

/-! ### 2. FOTR Adjoint ODE and FOM-Adjoint Galerkin Projection Equivalence -/

section FotrAdjointODE
variable {m p κ_a : Type*} {ρ_a : κ_a → Type*}
  [Fintype m] [Fintype p] [Fintype κ_a] [DecidableEq κ_a] [∀ k, Fintype (ρ_a k)]

/-- Pointwise nonlinear FOTR sPOD-Galerkin adjoint ODE at lifted state `q_hat : m → ℝ`, adjoint
amplitudes `(a_sa, da_sa)`, and adjoint shifts `(z_sa, dz_sa)`. -/
def IsSpodFotrAdjointODEAt (T_sa dT_sa : κ_a → ℝ → Matrix m m ℝ) (U_sa : ∀ k, Matrix m (ρ_a k) ℝ)
    (A : Matrix m m ℝ) (C : Matrix p m ℝ) (q_d q_hat : m → ℝ) (a_sa da_sa : Sigma ρ_a → ℝ)
    (z_sa dz_sa : κ_a → ℝ) : Prop :=
  let V_sa := spodBasisMatrix T_sa U_sa z_sa; let W_sa := spodDerivBasisMatrix dT_sa U_sa z_sa
  let D_sa := spodAmpBlockDiag a_sa; let f_track := Cᵀ *ᵥ (C *ᵥ (q_hat - q_d))
  spodM1 V_sa *ᵥ da_sa + (spodN V_sa W_sa * D_sa) *ᵥ dz_sa =
      -(spodFotrA1 A V_sa *ᵥ a_sa) - V_saᵀ *ᵥ f_track ∧
    (D_saᵀ * (spodN V_sa W_sa)ᵀ) *ᵥ da_sa + (D_saᵀ * spodM2 W_sa * D_sa) *ᵥ dz_sa =
      -((D_saᵀ * spodFotrA2 A V_sa W_sa) *ᵥ a_sa) - D_saᵀ *ᵥ (W_saᵀ *ᵥ f_track)

/-- Lifted full-order adjoint ODE residual `(V_{sa} da_{sa} + W_{sa} D_{sa} dz_{sa}) +
Aᵀ V_{sa} a_{sa} + Cᵀ C (q_hat - q_d)`. -/
def spodFotrAdjointResidual (V_sa W_sa : Matrix m (Sigma ρ_a) ℝ) (A : Matrix m m ℝ)
    (C : Matrix p m ℝ) (q_d q_hat : m → ℝ) (a_sa da_sa : Sigma ρ_a → ℝ)
    (dz_sa : κ_a → ℝ) : m → ℝ :=
  (V_sa *ᵥ da_sa + W_sa *ᵥ (spodAmpBlockDiag a_sa *ᵥ dz_sa)) +
    Aᵀ *ᵥ (V_sa *ᵥ a_sa) + Cᵀ *ᵥ (C *ᵥ (q_hat - q_d))

theorem spodFotrAdjointResidual_def (V_sa W_sa : Matrix m (Sigma ρ_a) ℝ) (A : Matrix m m ℝ)
    (C : Matrix p m ℝ) (q_d q_hat : m → ℝ) (a_sa da_sa : Sigma ρ_a → ℝ) (dz_sa : κ_a → ℝ) :
    spodFotrAdjointResidual V_sa W_sa A C q_d q_hat a_sa da_sa dz_sa =
      (V_sa *ᵥ da_sa + W_sa *ᵥ (spodAmpBlockDiag a_sa *ᵥ dz_sa)) +
        Aᵀ *ᵥ (V_sa *ᵥ a_sa) + Cᵀ *ᵥ (C *ᵥ (q_hat - q_d)) := by rfl

theorem spodFotrAdjointResidual_apply (V_sa W_sa : Matrix m (Sigma ρ_a) ℝ)
    (A : Matrix m m ℝ) (C : Matrix p m ℝ) (q_d q_hat : m → ℝ) (a_sa da_sa : Sigma ρ_a → ℝ)
    (dz_sa : κ_a → ℝ) (x : m) :
    spodFotrAdjointResidual V_sa W_sa A C q_d q_hat a_sa da_sa dz_sa x =
      (V_sa *ᵥ da_sa + W_sa *ᵥ (spodAmpBlockDiag a_sa *ᵥ dz_sa)) x +
        (Aᵀ *ᵥ (V_sa *ᵥ a_sa)) x + (Cᵀ *ᵥ (C *ᵥ (q_hat - q_d))) x := by rfl

section PointwiseAPI
variable (T_sa dT_sa : κ_a → ℝ → Matrix m m ℝ) (U_sa : ∀ k, Matrix m (ρ_a k) ℝ)
  (A : Matrix m m ℝ) (C : Matrix p m ℝ) (q_d q_hat : m → ℝ)
  (a_sa da_sa : Sigma ρ_a → ℝ) (z_sa dz_sa : κ_a → ℝ)

theorem isSpodFotrAdjointODEAt_def :
    IsSpodFotrAdjointODEAt T_sa dT_sa U_sa A C q_d q_hat a_sa da_sa z_sa dz_sa =
      (let V_sa := spodBasisMatrix T_sa U_sa z_sa; let W_sa := spodDerivBasisMatrix dT_sa U_sa z_sa
       let D_sa := spodAmpBlockDiag a_sa; let f_track := Cᵀ *ᵥ (C *ᵥ (q_hat - q_d))
       spodM1 V_sa *ᵥ da_sa + (spodN V_sa W_sa * D_sa) *ᵥ dz_sa =
           -(spodFotrA1 A V_sa *ᵥ a_sa) - V_saᵀ *ᵥ f_track ∧
         (D_saᵀ * (spodN V_sa W_sa)ᵀ) *ᵥ da_sa + (D_saᵀ * spodM2 W_sa * D_sa) *ᵥ dz_sa =
           -((D_saᵀ * spodFotrA2 A V_sa W_sa) *ᵥ a_sa) - D_saᵀ *ᵥ (W_saᵀ *ᵥ f_track)) := by rfl

theorem isSpodFotrAdjointODEAt_iff :
    IsSpodFotrAdjointODEAt T_sa dT_sa U_sa A C q_d q_hat a_sa da_sa z_sa dz_sa ↔
      spodM1 (spodBasisMatrix T_sa U_sa z_sa) *ᵥ da_sa +
          (spodN (spodBasisMatrix T_sa U_sa z_sa) (spodDerivBasisMatrix dT_sa U_sa z_sa) *
            spodAmpBlockDiag a_sa) *ᵥ dz_sa =
          -((spodA1 A (spodBasisMatrix T_sa U_sa z_sa))ᵀ *ᵥ a_sa) -
            (spodBasisMatrix T_sa U_sa z_sa)ᵀ *ᵥ (Cᵀ *ᵥ (C *ᵥ (q_hat - q_d))) ∧
        ((spodAmpBlockDiag a_sa)ᵀ *
          (spodN (spodBasisMatrix T_sa U_sa z_sa) (spodDerivBasisMatrix dT_sa U_sa z_sa))ᵀ) *ᵥ
            da_sa +
          ((spodAmpBlockDiag a_sa)ᵀ * spodM2 (spodDerivBasisMatrix dT_sa U_sa z_sa) *
            spodAmpBlockDiag a_sa) *ᵥ dz_sa =
          -(((spodAmpBlockDiag a_sa)ᵀ *
            spodFotrA2 A (spodBasisMatrix T_sa U_sa z_sa)
              (spodDerivBasisMatrix dT_sa U_sa z_sa)) *ᵥ a_sa) -
            (spodAmpBlockDiag a_sa)ᵀ *ᵥ
              ((spodDerivBasisMatrix dT_sa U_sa z_sa)ᵀ *ᵥ (Cᵀ *ᵥ (C *ᵥ (q_hat - q_d)))) := by
  simp only [isSpodFotrAdjointODEAt_def, spodFotrA1_eq_transpose]

/-- Equivalence between `IsSpodFotrAdjointODEAt` and the `2 × 2` block mass-matrix system. -/
theorem isSpodFotrAdjointODEAt_iff_fromBlocks :
    IsSpodFotrAdjointODEAt T_sa dT_sa U_sa A C q_d q_hat a_sa da_sa z_sa dz_sa ↔
      spodMassMatrix (spodBasisMatrix T_sa U_sa z_sa)
          (spodDerivBasisMatrix dT_sa U_sa z_sa) a_sa *ᵥ Sum.elim da_sa dz_sa =
        -(spodFotrAdjointRhsMatrix A (spodBasisMatrix T_sa U_sa z_sa)
            (spodDerivBasisMatrix dT_sa U_sa z_sa) a_sa *ᵥ Sum.elim a_sa z_sa) -
          Sum.elim ((spodBasisMatrix T_sa U_sa z_sa)ᵀ *ᵥ (Cᵀ *ᵥ (C *ᵥ (q_hat - q_d))))
            ((spodAmpBlockDiag a_sa)ᵀ *ᵥ
              ((spodDerivBasisMatrix dT_sa U_sa z_sa)ᵀ *ᵥ (Cᵀ *ᵥ (C *ᵥ (q_hat - q_d))))) := by
  rw [isSpodFotrAdjointODEAt_def, spodMassMatrix_def, spodFotrAdjointRhsMatrix_def,
    Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
  have h1 : (Sum.elim da_sa dz_sa) ∘ Sum.inl = da_sa := rfl
  have h2 : (Sum.elim da_sa dz_sa) ∘ Sum.inr = dz_sa := rfl
  have h3 : (Sum.elim a_sa z_sa) ∘ Sum.inl = a_sa := rfl
  rw [h1, h2, h3]; simp only [Matrix.zero_mulVec, add_zero]
  set V_sa := spodBasisMatrix T_sa U_sa z_sa; set W_sa := spodDerivBasisMatrix dT_sa U_sa z_sa
  set D_sa := spodAmpBlockDiag a_sa; set f_track := Cᵀ *ᵥ (C *ᵥ (q_hat - q_d))
  have hrhs : -(Sum.elim (spodFotrA1 A V_sa *ᵥ a_sa) ((D_saᵀ * spodFotrA2 A V_sa W_sa) *ᵥ a_sa)) -
        Sum.elim (V_saᵀ *ᵥ f_track) (D_saᵀ *ᵥ (W_saᵀ *ᵥ f_track)) =
      Sum.elim (-(spodFotrA1 A V_sa *ᵥ a_sa) - V_saᵀ *ᵥ f_track)
        (-((D_saᵀ * spodFotrA2 A V_sa W_sa) *ᵥ a_sa) - D_saᵀ *ᵥ (W_saᵀ *ᵥ f_track)) := by
    ext (_ | _) <;> rfl
  rw [hrhs]
  exact ⟨fun ⟨ha, hb⟩ ↦ by rw [ha, hb],
    fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun k ↦ congrFun h (Sum.inr k)⟩⟩

/-- **FOTR adjoint Galerkin projection equivalence (componentwise)**. -/
theorem isSpodFotrAdjointODEAt_iff_residual_orthogonal :
    IsSpodFotrAdjointODEAt T_sa dT_sa U_sa A C q_d q_hat a_sa da_sa z_sa dz_sa ↔
      (spodBasisMatrix T_sa U_sa z_sa)ᵀ *ᵥ
          spodFotrAdjointResidual (spodBasisMatrix T_sa U_sa z_sa)
            (spodDerivBasisMatrix dT_sa U_sa z_sa) A C q_d q_hat a_sa da_sa dz_sa = 0 ∧
        (spodDerivBasisMatrix dT_sa U_sa z_sa * spodAmpBlockDiag a_sa)ᵀ *ᵥ
          spodFotrAdjointResidual (spodBasisMatrix T_sa U_sa z_sa)
            (spodDerivBasisMatrix dT_sa U_sa z_sa) A C q_d q_hat a_sa da_sa dz_sa = 0 := by
  rw [isSpodFotrAdjointODEAt_def]; dsimp only
  set V_sa := spodBasisMatrix T_sa U_sa z_sa; set W_sa := spodDerivBasisMatrix dT_sa U_sa z_sa
  have hL : V_saᵀ *ᵥ spodFotrAdjointResidual V_sa W_sa A C q_d q_hat a_sa da_sa dz_sa =
      (spodM1 V_sa *ᵥ da_sa + (spodN V_sa W_sa * spodAmpBlockDiag a_sa) *ᵥ dz_sa) -
        (-(spodFotrA1 A V_sa *ᵥ a_sa) - V_saᵀ *ᵥ (Cᵀ *ᵥ (C *ᵥ (q_hat - q_d)))) := by
    simp only [spodFotrAdjointResidual_def, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      spodM1_def, spodN_def, spodFotrA1_def, spodA1_def, Matrix.mul_assoc]; abel
  have hR : (W_sa * spodAmpBlockDiag a_sa)ᵀ *ᵥ
        spodFotrAdjointResidual V_sa W_sa A C q_d q_hat a_sa da_sa dz_sa =
      (((spodAmpBlockDiag a_sa)ᵀ * (spodN V_sa W_sa)ᵀ) *ᵥ da_sa +
        ((spodAmpBlockDiag a_sa)ᵀ * spodM2 W_sa * spodAmpBlockDiag a_sa) *ᵥ dz_sa) -
        (-(((spodAmpBlockDiag a_sa)ᵀ * spodFotrA2 A V_sa W_sa) *ᵥ a_sa) -
          (spodAmpBlockDiag a_sa)ᵀ *ᵥ (W_saᵀ *ᵥ (Cᵀ *ᵥ (C *ᵥ (q_hat - q_d))))) := by
    simp only [spodFotrAdjointResidual_def, Matrix.transpose_mul, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, spodN_def, spodM2_def, spodFotrA2_def, spodA2_def,
      Matrix.transpose_transpose, Matrix.mul_assoc]; abel
  rw [hL, hR, sub_eq_zero, sub_eq_zero]

/-- **FOTR adjoint Galerkin projection equivalence (Jacobian)**: `J_{sa}ᵀ *ᵥ R_adj = 0`. -/
theorem isSpodFotrAdjointODEAt_iff_jacobian_transpose_mulVec_residual :
    IsSpodFotrAdjointODEAt T_sa dT_sa U_sa A C q_d q_hat a_sa da_sa z_sa dz_sa ↔
      (spodJacobian (spodBasisMatrix T_sa U_sa z_sa)
          (spodDerivBasisMatrix dT_sa U_sa z_sa) a_sa)ᵀ *ᵥ
        spodFotrAdjointResidual (spodBasisMatrix T_sa U_sa z_sa)
          (spodDerivBasisMatrix dT_sa U_sa z_sa) A C q_d q_hat a_sa da_sa dz_sa = 0 := by
  rw [isSpodFotrAdjointODEAt_iff_residual_orthogonal, spodJacobian_def, Matrix.transpose_fromCols,
    Matrix.fromRows_mulVec]
  exact ⟨fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; ext (_ | _) <;> rfl,
    fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun k ↦ congrFun h (Sum.inr k)⟩⟩

/-- **FOTR adjoint Galerkin projection equivalence (tangent-space orthogonality)**. -/
theorem isSpodFotrAdjointODEAt_iff_forall_dotProduct_residual :
    IsSpodFotrAdjointODEAt T_sa dT_sa U_sa A C q_d q_hat a_sa da_sa z_sa dz_sa ↔
      ∀ (h_a : Sigma ρ_a → ℝ) (h_z : κ_a → ℝ),
        dotProduct (spodBasisMatrix T_sa U_sa z_sa *ᵥ h_a +
            (spodDerivBasisMatrix dT_sa U_sa z_sa * spodAmpBlockDiag a_sa) *ᵥ h_z)
          (spodFotrAdjointResidual (spodBasisMatrix T_sa U_sa z_sa)
            (spodDerivBasisMatrix dT_sa U_sa z_sa) A C q_d q_hat a_sa da_sa dz_sa) = 0 := by
  classical
  rw [isSpodFotrAdjointODEAt_iff_jacobian_transpose_mulVec_residual]
  set V_sa := spodBasisMatrix T_sa U_sa z_sa; set W_sa := spodDerivBasisMatrix dT_sa U_sa z_sa
  constructor
  · intro h h_a h_z
    rw [(spodJacobian_mulVec_elim V_sa W_sa a_sa h_a h_z).symm, dotProduct_comm,
      ← Matrix.dotProduct_transpose_mulVec, h, dotProduct_zero]
  · intro h; ext s
    have hs := h (fun i ↦ if Sum.inl i = s then 1 else 0) (fun k ↦ if Sum.inr k = s then 1 else 0)
    have heq : spodJacobian V_sa W_sa a_sa *ᵥ Pi.single s (1 : ℝ) =
        V_sa *ᵥ (fun i ↦ if Sum.inl i = s then 1 else 0) +
          (W_sa * spodAmpBlockDiag a_sa) *ᵥ (fun k ↦ if Sum.inr k = s then 1 else 0) := by
      rw [← spodJacobian_mulVec_elim]; congr 1; ext (i | k) <;> simp [Pi.single_apply, eq_comm]
    rw [← heq, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec] at hs
    simpa [Pi.single_apply] using hs

end PointwiseAPI

/-- **Trajectory FOTR adjoint Galerkin theorem**: along differentiable `(a_sa, z_sa)` and `T_sa`,
`IsSpodFotrAdjointODEAt` holds iff the lifted FOM adjoint residual is orthogonal to
`V_{sa}(z_{sa} t)` and `W_{sa}(z_{sa} t) D_{sa}(a_{sa} t)`. -/
theorem isSpodFotrAdjointODEAt_iff_deriv_residual_orthogonal
    (T_sa dT_sa : κ_a → ℝ → Matrix m m ℝ) (U_sa : ∀ k, Matrix m (ρ_a k) ℝ)
    (A : Matrix m m ℝ) (C : Matrix p m ℝ) (q_d q_hat : m → ℝ)
    {a_sa : ℝ → Sigma ρ_a → ℝ} {z_sa : ℝ → κ_a → ℝ} {t : ℝ}
    (ha : DifferentiableAt ℝ a_sa t) (hz : DifferentiableAt ℝ z_sa t)
    (hT : ∀ (k : κ_a) (x y : m),
      HasDerivAt (fun z ↦ T_sa k z x y) (dT_sa k (z_sa t k) x y) (z_sa t k)) :
    let V_sa := spodBasisMatrix T_sa U_sa (z_sa t)
    let W_sa := spodDerivBasisMatrix dT_sa U_sa (z_sa t)
    let R_adj := deriv (fun s ↦ spodLift (spodBasisMatrix T_sa U_sa (z_sa s)) (a_sa s)) t +
      Aᵀ *ᵥ spodLift V_sa (a_sa t) + Cᵀ *ᵥ (C *ᵥ (q_hat - q_d))
    IsSpodFotrAdjointODEAt T_sa dT_sa U_sa A C q_d q_hat
        (a_sa t) (deriv a_sa t) (z_sa t) (deriv z_sa t) ↔
      V_saᵀ *ᵥ R_adj = 0 ∧ (W_sa * spodAmpBlockDiag (a_sa t))ᵀ *ᵥ R_adj = 0 := by
  intro V_sa W_sa R_adj
  have hderiv := (hasDerivAt_spodLift T_sa dT_sa U_sa ha.hasDerivAt hz.hasDerivAt hT).deriv
  have hR : R_adj = spodFotrAdjointResidual V_sa W_sa A C q_d q_hat
      (a_sa t) (deriv a_sa t) (deriv z_sa t) := by
    dsimp only [R_adj, V_sa, W_sa]; rw [hderiv]
    simp only [spodFotrAdjointResidual_def, spodLift_def]
  rw [hR]
  exact isSpodFotrAdjointODEAt_iff_residual_orthogonal T_sa dT_sa U_sa A C q_d q_hat
    (a_sa t) (deriv a_sa t) (z_sa t) (deriv z_sa t)

end FotrAdjointODE

/-! ### 3. Terminal Condition, Shift Freedom, Singularity, and Regularization -/

section TerminalTrajectory
variable {m p κ κ_a : Type*} {ρ : κ → Type*} {ρ_a : κ_a → Type*}
  [Fintype m] [Fintype p] [Fintype κ] [∀ k, Fintype (ρ k)]
  [Fintype κ_a] [DecidableEq κ_a] [∀ k, Fintype (ρ_a k)]

/-- Trajectory solution predicate for the FOTR sPOD-Galerkin backward adjoint problem on `[0, t_f]`
with terminal amplitude condition `a_sa t_f = 0`. -/
@[expose]
def IsSpodFotrAdjointSol (T_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    (T_sa dT_sa : κ_a → ℝ → Matrix m m ℝ) (U_sa : ∀ k, Matrix m (ρ_a k) ℝ)
    (A : Matrix m m ℝ) (C : Matrix p m ℝ) (q_d : ℝ → m → ℝ) (t_f : ℝ)
    (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ)
    (a_sa : ℝ → Sigma ρ_a → ℝ) (z_sa : ℝ → κ_a → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 t_f, DifferentiableAt ℝ a_sa t ∧ DifferentiableAt ℝ z_sa t ∧
    IsSpodFotrAdjointODEAt T_sa dT_sa U_sa A C (q_d t)
      (spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t))
      (a_sa t) (deriv a_sa t) (z_sa t) (deriv z_sa t)) ∧ a_sa t_f = 0

section SolDef
variable (T_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
  (T_sa dT_sa : κ_a → ℝ → Matrix m m ℝ) (U_sa : ∀ k, Matrix m (ρ_a k) ℝ)
  (A : Matrix m m ℝ) (C : Matrix p m ℝ) (q_d : ℝ → m → ℝ) (t_f : ℝ)
  (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ)
  (a_sa : ℝ → Sigma ρ_a → ℝ) (z_sa : ℝ → κ_a → ℝ)

theorem isSpodFotrAdjointSol_def :
    IsSpodFotrAdjointSol T_bar U T_sa dT_sa U_sa A C q_d t_f a_s z_s a_sa z_sa =
      ((∀ t ∈ Set.Icc 0 t_f, DifferentiableAt ℝ a_sa t ∧ DifferentiableAt ℝ z_sa t ∧
        IsSpodFotrAdjointODEAt T_sa dT_sa U_sa A C (q_d t)
          (spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t))
          (a_sa t) (deriv a_sa t) (z_sa t) (deriv z_sa t)) ∧ a_sa t_f = 0) := by rfl

theorem isSpodFotrAdjointSol_iff :
    IsSpodFotrAdjointSol T_bar U T_sa dT_sa U_sa A C q_d t_f a_s z_s a_sa z_sa ↔
      (∀ t ∈ Set.Icc 0 t_f, DifferentiableAt ℝ a_sa t ∧ DifferentiableAt ℝ z_sa t ∧
        IsSpodFotrAdjointODEAt T_sa dT_sa U_sa A C (q_d t)
          (spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t))
          (a_sa t) (deriv a_sa t) (z_sa t) (deriv z_sa t)) ∧ a_sa t_f = 0 := by exact Iff.rfl
end SolDef

/-- Constructor for `IsSpodFotrAdjointSol` from explicit `HasDerivAt` certificates. -/
theorem isSpodFotrAdjointSol_of_hasDerivAt {T_bar : κ → ℝ → Matrix m m ℝ}
    {U : ∀ k, Matrix m (ρ k) ℝ} {T_sa dT_sa : κ_a → ℝ → Matrix m m ℝ}
    {U_sa : ∀ k, Matrix m (ρ_a k) ℝ} {A : Matrix m m ℝ} {C : Matrix p m ℝ}
    {q_d : ℝ → m → ℝ} {t_f : ℝ} {a_s : ℝ → Sigma ρ → ℝ} {z_s : ℝ → κ → ℝ}
    {a_sa : ℝ → Sigma ρ_a → ℝ} {z_sa : ℝ → κ_a → ℝ}
    (da_sa : ℝ → Sigma ρ_a → ℝ) (dz_sa : ℝ → κ_a → ℝ)
    (ha : ∀ t ∈ Set.Icc 0 t_f, HasDerivAt a_sa (da_sa t) t)
    (hz : ∀ t ∈ Set.Icc 0 t_f, HasDerivAt z_sa (dz_sa t) t)
    (hode : ∀ t ∈ Set.Icc 0 t_f, IsSpodFotrAdjointODEAt T_sa dT_sa U_sa A C (q_d t)
      (spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t)) (a_sa t) (da_sa t) (z_sa t) (dz_sa t))
    (hterm : a_sa t_f = 0) :
    IsSpodFotrAdjointSol T_bar U T_sa dT_sa U_sa A C q_d t_f a_s z_s a_sa z_sa :=
  ⟨fun t ht ↦ ⟨(ha t ht).differentiableAt, (hz t ht).differentiableAt, by
    rw [(ha t ht).deriv, (hz t ht).deriv]; exact hode t ht⟩, hterm⟩

/-- Along any `IsSpodFotrAdjointSol` trajectory, the lifted terminal adjoint state vanishes
independently of the terminal shift `z_sa t_f`. -/
theorem spodLift_terminal_zero_of_isSpodFotrAdjointSol {T_bar : κ → ℝ → Matrix m m ℝ}
    {U : ∀ k, Matrix m (ρ k) ℝ} {T_sa dT_sa : κ_a → ℝ → Matrix m m ℝ}
    {U_sa : ∀ k, Matrix m (ρ_a k) ℝ} {A : Matrix m m ℝ} {C : Matrix p m ℝ}
    {q_d : ℝ → m → ℝ} {t_f : ℝ} {a_s : ℝ → Sigma ρ → ℝ} {z_s : ℝ → κ → ℝ}
    {a_sa : ℝ → Sigma ρ_a → ℝ} {z_sa : ℝ → κ_a → ℝ}
    (hsol : IsSpodFotrAdjointSol T_bar U T_sa dT_sa U_sa A C q_d t_f a_s z_s a_sa z_sa) :
    spodLift (spodBasisMatrix T_sa U_sa (z_sa t_f)) (a_sa t_f) = 0 := by
  rw [hsol.2, spodLift_def, Matrix.mulVec_zero]

/-- **Terminal-shift freedom under exact state tracking**: when `C *ᵥ (V_s(z_s t) a_s t - q_d t)`
vanishes on `[0, t_f]`, `(fun _ ↦ 0, z_sa)` solves `IsSpodFotrAdjointSol` for **every**
differentiable shift trajectory `z_sa : ℝ → κ_a → ℝ` with arbitrary terminal shift `z_sa t_f`. -/
theorem zero_amp_isSpodFotrAdjointSol_of_exact_tracking (T_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (T_sa dT_sa : κ_a → ℝ → Matrix m m ℝ)
    (U_sa : ∀ k, Matrix m (ρ_a k) ℝ) (A : Matrix m m ℝ) (C : Matrix p m ℝ)
    {q_d : ℝ → m → ℝ} {t_f : ℝ} {a_s : ℝ → Sigma ρ → ℝ} {z_s : ℝ → κ → ℝ}
    {z_sa : ℝ → κ_a → ℝ}
    (htrack : ∀ t ∈ Set.Icc 0 t_f,
      C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t) - q_d t) = 0)
    (hz_sa : ∀ t ∈ Set.Icc 0 t_f, DifferentiableAt ℝ z_sa t) :
    IsSpodFotrAdjointSol T_bar U T_sa dT_sa U_sa A C q_d t_f a_s z_s (fun _ ↦ 0) z_sa := by
  refine isSpodFotrAdjointSol_of_hasDerivAt (fun _ ↦ 0) (deriv z_sa)
    (fun t _ ↦ hasDerivAt_const t 0) (fun t ht ↦ (hz_sa t ht).hasDerivAt) (fun t ht ↦ ?_) rfl
  rw [isSpodFotrAdjointODEAt_iff, htrack t ht]; simp

end TerminalTrajectory

section SingularityAndRegularization

/-- **Terminal projection of `p(t_f) = 0`**: when `p_tf = 0`, `(V_{sa} z_tf)ᵀ *ᵥ p_tf = 0` for
every terminal shift `z_tf`, `a_tf = 0` solves the Gram projection for every `z_tf`, and `a_tf = 0`
is unique whenever `(V_{sa} z_tf).mulVec` is injective. -/
theorem spodFotr_terminal_proj_zero {m κ_a : Type*} {ρ_a : κ_a → Type*}
    [Fintype m] [Fintype κ_a] [∀ k, Fintype (ρ_a k)]
    (T_sa : κ_a → ℝ → Matrix m m ℝ) (U_sa : ∀ k, Matrix m (ρ_a k) ℝ)
    {p_tf : m → ℝ} (hp : p_tf = 0) (z_tf : κ_a → ℝ) :
    let V_tf := spodBasisMatrix T_sa U_sa z_tf
    V_tfᵀ *ᵥ p_tf = 0 ∧ spodM1 V_tf *ᵥ (0 : Sigma ρ_a → ℝ) = V_tfᵀ *ᵥ p_tf ∧
      (Function.Injective V_tf.mulVec →
        ∀ a_tf : Sigma ρ_a → ℝ, spodM1 V_tf *ᵥ a_tf = V_tfᵀ *ᵥ p_tf → a_tf = 0) := by
  intro V_tf; subst hp; refine ⟨Matrix.mulVec_zero _, by simp, fun hinj a_tf ha ↦ ?_⟩
  exact ((spodM1_posDef_iff_mulVec_injective V_tf).mpr hinj).mulVec_injective (by simpa using ha)

/-- At the terminal time `t_f`, `a_sa t_f = 0` forces `D_{sa}(a_sa t_f) = 0`. -/
theorem spodFotr_terminal_ampBlockDiag_eq_zero {κ_a : Type*} {ρ_a : κ_a → Type*}
    [DecidableEq κ_a] {a_sa : ℝ → Sigma ρ_a → ℝ} {t_f : ℝ} (ha : a_sa t_f = 0) :
    spodAmpBlockDiag (a_sa t_f) = 0 := by rw [ha, spodAmpBlockDiag_zero]

variable {m κ_a : Type*} {ρ_a : κ_a → Type*}
  [Fintype m] [Fintype κ_a] [DecidableEq κ_a] [∀ k, Fintype (ρ_a k)]

/-- **Terminal mass-matrix singularity (`¬ PosDef`)** when `[Nonempty κ_a]` and `a_sa t_f = 0`. -/
theorem not_posDef_spodFotr_terminal_massMatrix [Nonempty κ_a]
    (V_sa W_sa : Matrix m (Sigma ρ_a) ℝ) {a_sa : ℝ → Sigma ρ_a → ℝ} {t_f : ℝ}
    (ha : a_sa t_f = 0) : ¬ (spodMassMatrix V_sa W_sa (a_sa t_f)).PosDef := by
  rw [ha]; exact not_posDef_spodMassMatrix_zero V_sa W_sa

/-- **Terminal mass-matrix non-invertibility (`¬ IsUnit`)** when `[Nonempty κ_a]` and
`a_sa t_f = 0`. -/
theorem not_isUnit_spodFotr_terminal_massMatrix [Nonempty κ_a] [∀ k, DecidableEq (ρ_a k)]
    (V_sa W_sa : Matrix m (Sigma ρ_a) ℝ) {a_sa : ℝ → Sigma ρ_a → ℝ} {t_f : ℝ}
    (ha : a_sa t_f = 0) : ¬ IsUnit (spodMassMatrix V_sa W_sa (a_sa t_f)) := by
  rw [← (spodMassMatrix_posSemidef V_sa W_sa (a_sa t_f)).posDef_iff_isUnit]
  exact not_posDef_spodFotr_terminal_massMatrix V_sa W_sa ha

/-- **Terminal mass-matrix zero determinant (`det = 0`)** when `[Nonempty κ_a]` and
`a_sa t_f = 0`. -/
theorem det_spodFotr_terminal_massMatrix_eq_zero [Nonempty κ_a] [∀ k, DecidableEq (ρ_a k)]
    (V_sa W_sa : Matrix m (Sigma ρ_a) ℝ) {a_sa : ℝ → Sigma ρ_a → ℝ} {t_f : ℝ}
    (ha : a_sa t_f = 0) : (spodMassMatrix V_sa W_sa (a_sa t_f)).det = 0 := by
  by_contra hdet
  exact not_posDef_spodFotr_terminal_massMatrix V_sa W_sa ha
    ((spodMassMatrix_posSemidef V_sa W_sa (a_sa t_f)).posDef_iff_det_ne_zero.mpr hdet)

/-- Shift-block Tikhonov-regularized sPOD-Galerkin mass matrix
`spodMassMatrix V_sa W_sa a_sa + [[0, 0], [0, ε I]]`. -/
def spodRegularizedMassMatrix (V_sa W_sa : Matrix m (Sigma ρ_a) ℝ) (a_sa : Sigma ρ_a → ℝ)
    (ε : ℝ) : Matrix (Sigma ρ_a ⊕ κ_a) (Sigma ρ_a ⊕ κ_a) ℝ :=
  spodMassMatrix V_sa W_sa a_sa + Matrix.fromBlocks 0 0 0 (ε • 1)

section RegProps
variable (V_sa W_sa : Matrix m (Sigma ρ_a) ℝ) (a_sa : Sigma ρ_a → ℝ) (ε : ℝ)

theorem spodRegularizedMassMatrix_def : spodRegularizedMassMatrix V_sa W_sa a_sa ε =
    spodMassMatrix V_sa W_sa a_sa + Matrix.fromBlocks 0 0 0 (ε • 1) := by rfl

@[simp, grind =] theorem spodRegularizedMassMatrix_toBlocks₁₁ :
    (spodRegularizedMassMatrix V_sa W_sa a_sa ε).toBlocks₁₁ = spodM1 V_sa := by
  ext i j; simp [Matrix.toBlocks₁₁, spodRegularizedMassMatrix_def, spodMassMatrix_def]

@[simp, grind =] theorem spodRegularizedMassMatrix_toBlocks₁₂ :
    (spodRegularizedMassMatrix V_sa W_sa a_sa ε).toBlocks₁₂ =
      spodN V_sa W_sa * spodAmpBlockDiag a_sa := by
  ext i k; simp [Matrix.toBlocks₁₂, spodRegularizedMassMatrix_def, spodMassMatrix_def]

@[simp, grind =] theorem spodRegularizedMassMatrix_toBlocks₂₁ :
    (spodRegularizedMassMatrix V_sa W_sa a_sa ε).toBlocks₂₁ =
      (spodAmpBlockDiag a_sa)ᵀ * (spodN V_sa W_sa)ᵀ := by
  ext k i; simp [Matrix.toBlocks₂₁, spodRegularizedMassMatrix_def, spodMassMatrix_def]

@[simp, grind =] theorem spodRegularizedMassMatrix_toBlocks₂₂ :
    (spodRegularizedMassMatrix V_sa W_sa a_sa ε).toBlocks₂₂ =
      (spodAmpBlockDiag a_sa)ᵀ * spodM2 W_sa * spodAmpBlockDiag a_sa + ε • 1 := by
  ext k₁ k₂; simp [Matrix.toBlocks₂₂, spodRegularizedMassMatrix_def, spodMassMatrix_def]

@[simp] theorem spodRegularizedMassMatrix_zero :
    spodRegularizedMassMatrix V_sa W_sa a_sa 0 = spodMassMatrix V_sa W_sa a_sa := by
  ext (_ | _) (_ | _) <;> simp [spodRegularizedMassMatrix_def]

/-- `spodRegularizedMassMatrix` is symmetric for every amplitude vector `a_sa` and `ε : ℝ`. -/
theorem spodRegularizedMassMatrix_isSymm :
    (spodRegularizedMassMatrix V_sa W_sa a_sa ε).IsSymm := by
  rw [spodRegularizedMassMatrix_def, Matrix.IsSymm, Matrix.transpose_add,
    (spodMassMatrix_isSymm V_sa W_sa a_sa).eq, Matrix.fromBlocks_transpose]; simp

private lemma dotProduct_spodRegularizedMassMatrix_mulVec (x : Sigma ρ_a → ℝ) (y : κ_a → ℝ) :
    dotProduct (Sum.elim x y) (spodRegularizedMassMatrix V_sa W_sa a_sa ε *ᵥ Sum.elim x y) =
      dotProduct (spodJacobian V_sa W_sa a_sa *ᵥ Sum.elim x y)
        (spodJacobian V_sa W_sa a_sa *ᵥ Sum.elim x y) + ε * dotProduct y y := by
  set J := spodJacobian V_sa W_sa a_sa; set v := Sum.elim x y
  have h1 : dotProduct v (spodMassMatrix V_sa W_sa a_sa *ᵥ v) = dotProduct (J *ᵥ v) (J *ᵥ v) := by
    rw [spodMassMatrix_eq_transpose_mul_self, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec]
  have h2 : Matrix.fromBlocks (0 : Matrix (Sigma ρ_a) (Sigma ρ_a) ℝ) 0 0
        (ε • (1 : Matrix κ_a κ_a ℝ)) *ᵥ Sum.elim x y = Sum.elim (0 : Sigma ρ_a → ℝ) (ε • y) := by
    rw [Matrix.fromBlocks_mulVec]
    have hx : Sum.elim x y ∘ Sum.inl = x := rfl; have hy : Sum.elim x y ∘ Sum.inr = y := rfl
    rw [hx, hy, Matrix.smul_mulVec, Matrix.one_mulVec]; simp
  have h3 : dotProduct v (Sum.elim (0 : Sigma ρ_a → ℝ) (ε • y)) = ε * dotProduct y y := by
    simp only [v, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [spodRegularizedMassMatrix_def, Matrix.add_mulVec, dotProduct_add, h1, h2, h3]

end RegProps

/-- **Strict positive definiteness of shift-block regularization**: whenever `V_sa.mulVec` is
injective and `0 < ε`, `spodRegularizedMassMatrix` is strictly positive definite for **every**
amplitude vector `a_sa`, including at the singular terminal point `a_sa = 0`. -/
theorem spodRegularizedMassMatrix_posDef {V_sa : Matrix m (Sigma ρ_a) ℝ}
    (W_sa : Matrix m (Sigma ρ_a) ℝ) (a_sa : Sigma ρ_a → ℝ) {ε : ℝ}
    (hV : Function.Injective V_sa.mulVec) (hε : 0 < ε) :
    (spodRegularizedMassMatrix V_sa W_sa a_sa ε).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (spodRegularizedMassMatrix_isSymm V_sa W_sa a_sa ε),
    fun v hv ↦ ?_⟩
  simp only [star_trivial]
  set x : Sigma ρ_a → ℝ := v ∘ Sum.inl; set y : κ_a → ℝ := v ∘ Sum.inr
  have hv_eq : Sum.elim x y = v := Sum.elim_comp_inl_inr v
  rw [← hv_eq, dotProduct_spodRegularizedMassMatrix_mulVec]
  have hJ_nn : 0 ≤ dotProduct (spodJacobian V_sa W_sa a_sa *ᵥ Sum.elim x y)
      (spodJacobian V_sa W_sa a_sa *ᵥ Sum.elim x y) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  by_cases hy : y = 0
  · have hx : x ≠ 0 := fun hx0 ↦ hv (by rw [← hv_eq, hx0, hy]; ext (_ | _) <;> rfl)
    have hVx_ne : V_sa *ᵥ x ≠ 0 := fun h0 ↦ hx (hV (by rw [h0, Matrix.mulVec_zero]))
    have hJx : spodJacobian V_sa W_sa a_sa *ᵥ Sum.elim x y = V_sa *ᵥ x := by
      rw [hy, spodJacobian_mulVec_elim, Matrix.mulVec_zero, add_zero]
    rw [hJx, hy, dotProduct_zero, mul_zero, add_zero]
    exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      fun heq ↦ hVx_ne (dotProduct_self_eq_zero.mp heq.symm)
  · have hy_pos : 0 < dotProduct y y :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        fun heq ↦ hy (dotProduct_self_eq_zero.mp heq.symm)
    linarith [mul_pos hε hy_pos]

/-- For `0 < ε`, `spodRegularizedMassMatrix` is positive definite iff `(spodM1 V_sa).PosDef`. -/
theorem spodRegularizedMassMatrix_posDef_iff (V_sa W_sa : Matrix m (Sigma ρ_a) ℝ)
    (a_sa : Sigma ρ_a → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (spodRegularizedMassMatrix V_sa W_sa a_sa ε).PosDef ↔ (spodM1 V_sa).PosDef := by
  rw [spodM1_posDef_iff_mulVec_injective]
  refine ⟨fun hPD x₁ x₂ hx ↦ ?_, fun hV ↦ spodRegularizedMassMatrix_posDef W_sa a_sa hV hε⟩
  by_contra hne
  have hv_ne : Sum.elim (x₁ - x₂) (0 : κ_a → ℝ) ≠ 0 := fun h0 ↦
    sub_ne_zero.mpr hne (funext fun i ↦ congrFun h0 (Sum.inl i))
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hPD).2 hv_ne
  simp only [star_trivial, dotProduct_spodRegularizedMassMatrix_mulVec,
    spodJacobian_mulVec_elim, Matrix.mulVec_zero, add_zero, Matrix.mulVec_sub, hx, sub_self,
    dotProduct_zero, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Invertibility (`IsUnit`) of `spodRegularizedMassMatrix` for every `a_sa` when `V_sa.mulVec` is
injective and `0 < ε`. -/
theorem spodRegularizedMassMatrix_isUnit [∀ k, DecidableEq (ρ_a k)]
    {V_sa : Matrix m (Sigma ρ_a) ℝ} (W_sa : Matrix m (Sigma ρ_a) ℝ) (a_sa : Sigma ρ_a → ℝ)
    {ε : ℝ} (hV : Function.Injective V_sa.mulVec) (hε : 0 < ε) :
    IsUnit (spodRegularizedMassMatrix V_sa W_sa a_sa ε) :=
  (spodRegularizedMassMatrix_posDef W_sa a_sa hV hε).isUnit

end SingularityAndRegularization

/-! ### 4. FOTR Control Optimality, `K = 1` vs. `K = 2` Initial Conditions, and Witness -/

section FotrOptimality

section Grad
variable {m n_c κ_a : Type*} {ρ_a : κ_a → Type*}
  [Fintype m] [Fintype κ_a] [∀ k, Fintype (ρ_a k)]
  (B : Matrix m n_c ℝ) (μ : ℝ) (u : ℝ → n_c → ℝ)
  (T_sa : κ_a → ℝ → Matrix m m ℝ) (U_sa : ∀ k, Matrix m (ρ_a k) ℝ)
  (a_sa : ℝ → Sigma ρ_a → ℝ) (z_sa : ℝ → κ_a → ℝ)

/-- Reduced FOTR control gradient `μ • u t + Bᵀ *ᵥ (V_{sa}(z_{sa} t) *ᵥ a_{sa} t)`. -/
def spodFotrGrad (t : ℝ) : n_c → ℝ :=
  μ • u t + Bᵀ *ᵥ (spodBasisMatrix T_sa U_sa (z_sa t) *ᵥ a_sa t)

theorem spodFotrGrad_def : spodFotrGrad B μ u T_sa U_sa a_sa z_sa =
    fun t ↦ μ • u t + Bᵀ *ᵥ (spodBasisMatrix T_sa U_sa (z_sa t) *ᵥ a_sa t) := by rfl

theorem spodFotrGrad_apply (t : ℝ) :
    spodFotrGrad B μ u T_sa U_sa a_sa z_sa t =
      μ • u t + Bᵀ *ᵥ (spodBasisMatrix T_sa U_sa (z_sa t) *ᵥ a_sa t) := by rfl

/-- Exact bridge: `spodFotrGrad` equals `fomReducedGrad` evaluated on the lifted adjoint state. -/
theorem spodFotrGrad_eq_fomReducedGrad_spodLift (t : ℝ) :
    spodFotrGrad B μ u T_sa U_sa a_sa z_sa t =
      fomReducedGrad B μ u
        (fun s ↦ spodLift (spodBasisMatrix T_sa U_sa (z_sa s)) (a_sa s)) t := by
  simp only [spodFotrGrad_apply, fomReducedGrad_apply, spodLift_def]

end Grad

section System
variable {m n_c p κ κ_a : Type*} {ρ : κ → Type*} {ρ_a : κ_a → Type*}
  [Fintype m] [Fintype n_c] [Fintype p] [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ρ k)]
  [Fintype κ_a] [DecidableEq κ_a] [∀ k, Fintype (ρ_a k)]

/-- Complete first-optimize-then-reduce (FOTR) optimality system `OC^{FOTR}_{sPOD-G}`. -/
@[expose]
def IsSpodFotrOptimality (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    (T_sa dT_sa : κ_a → ℝ → Matrix m m ℝ) (U_sa : ∀ k, Matrix m (ρ_a k) ℝ)
    (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) (C : Matrix p m ℝ)
    (q₀ : m → ℝ) (z₀ : κ → ℝ) (q_d : ℝ → m → ℝ) (μ t_f : ℝ)
    (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ)
    (a_sa : ℝ → Sigma ρ_a → ℝ) (z_sa : ℝ → κ_a → ℝ) (u : ℝ → n_c → ℝ) : Prop :=
  IsSpodGalerkinSol T_bar dT_bar U A B q₀ z₀ u t_f a_s z_s ∧
    IsSpodFotrAdjointSol T_bar U T_sa dT_sa U_sa A C q_d t_f a_s z_s a_sa z_sa ∧
    ∀ t ∈ Set.Icc 0 t_f, spodFotrGrad B μ u T_sa U_sa a_sa z_sa t = 0

section OptDef
variable (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
  (T_sa dT_sa : κ_a → ℝ → Matrix m m ℝ) (U_sa : ∀ k, Matrix m (ρ_a k) ℝ)
  (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) (C : Matrix p m ℝ)
  (q₀ : m → ℝ) (z₀ : κ → ℝ) (q_d : ℝ → m → ℝ) (μ t_f : ℝ)
  (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ)
  (a_sa : ℝ → Sigma ρ_a → ℝ) (z_sa : ℝ → κ_a → ℝ) (u : ℝ → n_c → ℝ)

theorem isSpodFotrOptimality_def :
    IsSpodFotrOptimality T_bar dT_bar U T_sa dT_sa U_sa A B C q₀ z₀ q_d μ t_f a_s z_s a_sa z_sa u =
      (IsSpodGalerkinSol T_bar dT_bar U A B q₀ z₀ u t_f a_s z_s ∧
        IsSpodFotrAdjointSol T_bar U T_sa dT_sa U_sa A C q_d t_f a_s z_s a_sa z_sa ∧
        ∀ t ∈ Set.Icc 0 t_f, spodFotrGrad B μ u T_sa U_sa a_sa z_sa t = 0) := by rfl

theorem isSpodFotrOptimality_iff :
    IsSpodFotrOptimality T_bar dT_bar U T_sa dT_sa U_sa A B C q₀ z₀ q_d μ t_f a_s z_s a_sa z_sa u ↔
      IsSpodGalerkinSol T_bar dT_bar U A B q₀ z₀ u t_f a_s z_s ∧
        IsSpodFotrAdjointSol T_bar U T_sa dT_sa U_sa A C q_d t_f a_s z_s a_sa z_sa ∧
        ∀ t ∈ Set.Icc 0 t_f, spodFotrGrad B μ u T_sa U_sa a_sa z_sa t = 0 := by exact Iff.rfl
end OptDef

/-- **Single-frame (`K = 1`) initial-condition equivalence**: under `[Subsingleton κ]`, isometric
`T_bar`, and orthonormal `U`, `IsSpodFotrOptimality` is equivalent to the system with the printed
initial condition `a_s 0 = (V_s (z_s 0))ᵀ *ᵥ q₀ ∧ z_s 0 = z₀`. -/
theorem isSpodFotrOptimality_iff_printed_init_of_subsingleton
    [DecidableEq m] [Subsingleton κ] [∀ k, DecidableEq (ρ k)]
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    (T_sa dT_sa : κ_a → ℝ → Matrix m m ℝ) (U_sa : ∀ k, Matrix m (ρ_a k) ℝ)
    (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) (C : Matrix p m ℝ)
    (q₀ : m → ℝ) (z₀ : κ → ℝ) (q_d : ℝ → m → ℝ) (μ t_f : ℝ)
    (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ)
    (a_sa : ℝ → Sigma ρ_a → ℝ) (z_sa : ℝ → κ_a → ℝ) (u : ℝ → n_c → ℝ)
    (hT : ∀ k, (T_bar k (z₀ k))ᵀ * T_bar k (z₀ k) = 1) (hU : ∀ k, (U k)ᵀ * U k = 1) :
    IsSpodFotrOptimality T_bar dT_bar U T_sa dT_sa U_sa A B C q₀ z₀ q_d μ t_f a_s z_s a_sa z_sa u ↔
      ((∀ t ∈ Set.Icc 0 t_f, DifferentiableAt ℝ a_s t ∧ DifferentiableAt ℝ z_s t ∧
          IsSpodGalerkinODEAt T_bar dT_bar U A B (u t)
            (a_s t) (deriv a_s t) (z_s t) (deriv z_s t)) ∧
        (a_s 0 = (spodBasisMatrix T_bar U (z_s 0))ᵀ *ᵥ q₀ ∧ z_s 0 = z₀)) ∧
      IsSpodFotrAdjointSol T_bar U T_sa dT_sa U_sa A C q_d t_f a_s z_s a_sa z_sa ∧
      ∀ t ∈ Set.Icc 0 t_f, spodFotrGrad B μ u T_sa U_sa a_sa z_sa t = 0 := by
  rw [isSpodFotrOptimality_iff, isSpodGalerkinSol_iff,
    isSpodGalerkinInit_iff_eq_transpose_mulVec_of_subsingleton T_bar U q₀ z₀ (a_s 0) (z_s 0) hT hU]
  refine and_congr (and_congr_right fun _ ↦ ?_) Iff.rfl
  exact ⟨fun ⟨ha, hz⟩ ↦ by rw [hz]; exact ⟨ha, rfl⟩,
    fun ⟨ha, hz⟩ ↦ by rw [hz] at ha; exact ⟨ha, hz⟩⟩

end System

private lemma eq_const_on_Icc_of_deriv_eq_zero {ι : Type*} [Finite ι] {f : ℝ → ι → ℝ} {t_f : ℝ}
    (ha : ∀ t ∈ Icc 0 t_f, DifferentiableAt ℝ f t) (hderiv : ∀ t ∈ Icc 0 t_f, deriv f t = 0) :
    ∀ t ∈ Icc 0 t_f, f t = f 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rfl
  · ext idx
    have hg_deriv : ∀ s ∈ Icc 0 t, HasDerivAt (fun τ ↦ f τ idx) 0 s := fun s hs ↦ by
      have hs' : s ∈ Icc 0 t_f := ⟨hs.1, hs.2.trans ht.2⟩
      have hd := hasDerivAt_pi.mp (ha s hs').hasDerivAt idx
      rwa [hderiv s hs', Pi.zero_apply] at hd
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun τ ↦ f τ idx) ht_pos
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
    rw [(hg_deriv c (Ioo_subset_Icc_self hc)).deriv, sub_zero, eq_comm, div_eq_zero_iff] at hslope
    exact sub_eq_zero.mp (hslope.resolve_right ht_pos.ne')

/-- **Multi-frame (`K = 2`) initial-condition discrepancy counterexample** on
`(spodTwoFrameT, spodTwoFrameU)`: the Gram-projected initial state achieves `spodCost = 0`, solves
`IsSpodFotrOptimality`, and uniquely determines the state amplitude of every constrained solution,
whereas `a_print 0 = V_s(z₀)ᵀ *ᵥ q₀` violates `IsSpodGalerkinInit` and incurs `0 < spodCost`. -/
theorem spodFotr_two_frame_init_counterexample (z₀ : Fin 2 → ℝ) {μ t_f : ℝ}
    (hμ : 0 < μ) (htf : 0 < t_f) :
    let dT₀ : Fin 2 → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
    let B₀ : Matrix (Fin 2) (Fin 1) ℝ := 0
    let V₀ := spodBasisMatrix spodTwoFrameT spodTwoFrameU z₀
    let q₀ : Fin 2 → ℝ := ![1, 0]; let q_d : ℝ → Fin 2 → ℝ := fun _ ↦ q₀
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let a_opt : ℝ → Sigma (fun _ : Fin 2 ↦ Fin 1) → ℝ := fun _ idx ↦ if idx.1 = 0 then 1 else 0
    let z_opt : ℝ → Fin 2 → ℝ := fun _ ↦ z₀
    let a_print : ℝ → Sigma (fun _ : Fin 2 ↦ Fin 1) → ℝ := fun _ ↦ V₀ᵀ *ᵥ q₀
    (∀ (k : Fin 2) (z : ℝ) (x y : Fin 2),
        HasDerivAt (fun s ↦ spodTwoFrameT k s x y) (dT₀ k z x y) z) ∧
      IsSpodFotrOptimality spodTwoFrameT dT₀ spodTwoFrameU spodTwoFrameT dT₀ spodTwoFrameU
        0 B₀ C q₀ z₀ q_d μ t_f a_opt z_opt 0 z_opt 0 ∧
      spodCost C spodTwoFrameT spodTwoFrameU q_d μ t_f a_opt z_opt (0 : ℝ → Fin 1 → ℝ) = 0 ∧
      (∀ (a_s' : ℝ → Sigma (fun _ : Fin 2 ↦ Fin 1) → ℝ) (z_s' : ℝ → Fin 2 → ℝ)
          (u' : ℝ → Fin 1 → ℝ),
        IsSpodGalerkinSol spodTwoFrameT dT₀ spodTwoFrameU 0 B₀ q₀ z₀ u' t_f a_s' z_s' →
        (∀ t ∈ Icc 0 t_f, a_s' t = a_opt t) ∧
          spodCost C spodTwoFrameT spodTwoFrameU q_d μ t_f a_opt z_opt (0 : ℝ → Fin 1 → ℝ) ≤
            spodCost C spodTwoFrameT spodTwoFrameU q_d μ t_f a_s' z_s' u') ∧
      a_print 0 = (spodBasisMatrix spodTwoFrameT spodTwoFrameU (z_opt 0))ᵀ *ᵥ q₀ ∧
      ¬ IsSpodGalerkinInit spodTwoFrameT spodTwoFrameU q₀ z₀ (a_print 0) (z_opt 0) ∧
      ¬ IsSpodFotrOptimality spodTwoFrameT dT₀ spodTwoFrameU spodTwoFrameT dT₀ spodTwoFrameU
          0 B₀ C q₀ z₀ q_d μ t_f a_print z_opt 0 z_opt 0 ∧
      (∀ u' : ℝ → Fin 1 → ℝ, ContinuousOn u' (Icc 0 t_f) →
        0 < spodCost C spodTwoFrameT spodTwoFrameU q_d μ t_f a_print z_opt u') := by
  intro dT₀ B₀ V₀ q₀ q_d C a_opt z_opt a_print
  obtain ⟨_, _, _, hPD, _, hInit, hUniq, hVa, hVt_ne⟩ := two_frame_gram_non_orthonormal_witness z₀
  have hV_const : ∀ z, spodBasisMatrix spodTwoFrameT spodTwoFrameU z = V₀ :=
    fun _ ↦ by ext x idx; simp [V₀, spodBasisMatrix_apply, spodTwoFrameT_apply]
  have hW_zero : ∀ z, spodDerivBasisMatrix dT₀ spodTwoFrameU z = 0 :=
    fun _ ↦ by ext x idx; simp [dT₀, spodDerivBasisMatrix_apply]
  have hsol_opt : IsSpodGalerkinSol spodTwoFrameT dT₀ spodTwoFrameU 0 B₀ q₀ z₀ 0 t_f a_opt z_opt :=
    isSpodGalerkinSol_of_hasDerivAt 0 0 (fun t _ ↦ hasDerivAt_const t _)
      (fun t _ ↦ hasDerivAt_const t _)
      (fun _ _ ↦ by simp [B₀, isSpodGalerkinODEAt_iff, hW_zero, spodN_def, spodM2_def, spodA1_def,
        spodA2_def]) hInit
  have htrack_zero : ∀ t ∈ Icc 0 t_f,
      C *ᵥ (spodLift (spodBasisMatrix spodTwoFrameT spodTwoFrameU (z_opt t)) (a_opt t) -
        q_d t) = 0 := fun t _ ↦ by
    have ha_eq : a_opt t = fun idx ↦ if idx.1 = 0 then 1 else 0 := rfl
    have hqd_eq : q_d t = ![1, 0] := rfl
    rw [hV_const, spodLift_def, ha_eq, hVa, hqd_eq, sub_self, Matrix.mulVec_zero]
  have hadj_opt := zero_amp_isSpodFotrAdjointSol_of_exact_tracking spodTwoFrameT spodTwoFrameU
    spodTwoFrameT dT₀ spodTwoFrameU 0 C htrack_zero (fun _ _ ↦ differentiableAt_const z₀)
  have hcost_zero : spodCost C spodTwoFrameT spodTwoFrameU q_d μ t_f a_opt z_opt
      (0 : ℝ → Fin 1 → ℝ) = 0 := by
    rw [spodCost_apply]
    have hint : ∀ t ∈ uIcc 0 t_f,
        dotProduct (C *ᵥ (spodLift (spodBasisMatrix spodTwoFrameT spodTwoFrameU (z_opt t))
            (a_opt t) - q_d t))
          (C *ᵥ (spodLift (spodBasisMatrix spodTwoFrameT spodTwoFrameU (z_opt t))
            (a_opt t) - q_d t)) +
          μ * dotProduct ((0 : ℝ → Fin 1 → ℝ) t) ((0 : ℝ → Fin 1 → ℝ) t) = 0 := by
      intro t ht; rw [uIcc_of_le htf.le] at ht; rw [htrack_zero t ht]; simp
    rw [intervalIntegral.integral_congr hint, intervalIntegral.integral_zero, mul_zero]
  have hnot_init : ¬ IsSpodGalerkinInit spodTwoFrameT spodTwoFrameU q₀ z₀
      (a_print 0) (z_opt 0) := fun h ↦ hVt_ne (hUniq (a_print 0) h)
  refine ⟨fun _ z _ _ ↦ hasDerivAt_const z _,
    ⟨hsol_opt, hadj_opt, fun _ _ ↦ by rw [spodFotrGrad_apply]; simp⟩,
    hcost_zero, ?_, rfl, hnot_init, fun h ↦ hnot_init h.1.2, ?_⟩
  · intro a_s' z_s' u' hsol'
    have hderiv0 : ∀ t ∈ Icc 0 t_f, deriv a_s' t = 0 := fun t ht ↦ by
      have hrow1 := (isSpodGalerkinODEAt_iff _ _ _ _ _ _ _ _ _ _).mp (hsol'.1 t ht).2.2 |>.1
      simp only [B₀, hV_const, hW_zero, spodN_def, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.zero_mulVec, add_zero, spodA1_def, Matrix.mulVec_zero] at hrow1
      exact hPD.mulVec_injective (by simpa using hrow1)
    have ha_const := eq_const_on_Icc_of_deriv_eq_zero (fun t ht ↦ (hsol'.1 t ht).1) hderiv0
    have ha0 : a_s' 0 = a_opt 0 := by obtain ⟨_, rfl⟩ := hsol'.2; exact hUniq (a_s' 0) hsol'.2
    exact ⟨fun t ht ↦ (ha_const t ht).trans ha0,
      hcost_zero ▸ spodCost_nonneg C spodTwoFrameT spodTwoFrameU q_d htf.le hμ.le _ _ _⟩
  · intro u' hu'
    set err : Fin 2 → ℝ := V₀ *ᵥ (V₀ᵀ *ᵥ q₀) - q₀
    have herr_pos : 0 < dotProduct err err := by
      have h0 : err 0 = 9 / 25 := by
        dsimp only [err, V₀, q₀]
        simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_sigma,
          spodBasisMatrix_apply, spodTwoFrameT_apply]; norm_num
      have h1 : 0 ≤ err 1 * err 1 := mul_self_nonneg _
      simp only [dotProduct, Fin.sum_univ_two, h0]; linarith
    rw [spodCost_apply]
    have hpt : ∀ t, dotProduct (C *ᵥ (spodLift
          (spodBasisMatrix spodTwoFrameT spodTwoFrameU (z_opt t)) (a_print t) - q_d t))
        (C *ᵥ (spodLift (spodBasisMatrix spodTwoFrameT spodTwoFrameU (z_opt t)) (a_print t) -
          q_d t)) = dotProduct err err :=
      fun _ ↦ by simp [C, hV_const, spodLift_def, a_print, q_d, err]
    simp_rw [hpt]
    have hu_cont : ContinuousOn (fun t ↦ μ * dotProduct (u' t) (u' t)) (Icc 0 t_f) := by
      simp only [dotProduct]
      exact continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦
        ((continuousOn_pi.mp hu') j).mul ((continuousOn_pi.mp hu') j))
    have hle := intervalIntegral.integral_mono_on (μ := volume) htf.le
      (intervalIntegrable_const (c := dotProduct err err))
      ((intervalIntegrable_const (c := dotProduct err err)).add
        (hu_cont.intervalIntegrable_of_Icc htf.le)) fun t _ ↦
      le_add_of_nonneg_right (mul_nonneg hμ.le (Finset.sum_nonneg fun j _ ↦
        mul_self_nonneg (u' t j)))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    linarith [mul_pos htf herr_pos]

/-- **Non-degenerate intended-domain FOTR witness**: on the genuine planar-rotation sPOD carrier
(`T_rot`, `dT_rot`, `U = [1, 0]ᵀ`), there exist concrete nonzero system matrices (`A ≠ 0`, `B ≠ 0`,
`C ≠ 0`, `q₀ ≠ 0`, `0 < t_f`, `0 < μ`) and non-trivial trajectories (`u`, `a_s`, `a_sa`, `q_d`,
`z_s`, `z_sa` nonzero on `[0, t_f]` and `deriv z_s 0 ≠ 0`) satisfying `IsSpodFotrOptimality` with
`PosDef` state `spodMassMatrix` everywhere on `[0, t_f]`. -/
theorem exists_nontrivial_spodFotrOptimality_witness :
    let T_rot : Fin 1 → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ z ↦ Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then Real.cos z else if i = 0 ∧ j = 1 then -Real.sin z
      else if i = 1 ∧ j = 0 then Real.sin z else Real.cos z
    let dT_rot : Fin 1 → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ z ↦ Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then -Real.sin z else if i = 0 ∧ j = 1 then -Real.cos z
      else if i = 1 ∧ j = 0 then Real.cos z else -Real.sin z
    let U : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 1) ℝ :=
      fun _ ↦ Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    (∀ (k : Fin 1) (z : ℝ) (x y : Fin 2),
        HasDerivAt (fun s ↦ T_rot k s x y) (dT_rot k z x y) z) ∧
      ∃ (A B C : Matrix (Fin 2) (Fin 2) ℝ) (q₀ : Fin 2 → ℝ) (z₀ : Fin 1 → ℝ)
        (q_d : ℝ → Fin 2 → ℝ) (μ t_f : ℝ)
        (a_s : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ) (z_s : ℝ → Fin 1 → ℝ)
        (a_sa : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ) (z_sa : ℝ → Fin 1 → ℝ)
        (u : ℝ → Fin 2 → ℝ),
        A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ q₀ ≠ 0 ∧ 0 < t_f ∧ 0 < μ ∧
          (∃ t ∈ Icc 0 t_f, u t ≠ 0 ∧ a_s t ≠ 0 ∧ a_sa t ≠ 0 ∧ q_d t ≠ 0) ∧
          (∃ t ∈ Icc 0 t_f, z_s t ≠ 0 ∧ z_sa t ≠ 0) ∧
          deriv z_s 0 ≠ 0 ∧
          IsSpodFotrOptimality T_rot dT_rot U T_rot dT_rot U A B C q₀ z₀ q_d μ t_f
            a_s z_s a_sa z_sa u ∧
          (∀ t ∈ Icc 0 t_f, (spodMassMatrix (spodBasisMatrix T_rot U (z_s t))
            (spodDerivBasisMatrix dT_rot U (z_s t)) (a_s t)).PosDef) := by
  intro T_rot dT_rot U
  have hdT_rot : ∀ (k : Fin 1) (z : ℝ) (x y : Fin 2),
      HasDerivAt (fun s ↦ T_rot k s x y) (dT_rot k z x y) z := by
    intro _ z x y; fin_cases x <;> fin_cases y
    · change HasDerivAt Real.cos (-Real.sin z) z; exact Real.hasDerivAt_cos z
    · change HasDerivAt (fun s ↦ -Real.sin s) (-Real.cos z) z; exact (Real.hasDerivAt_sin z).neg
    · change HasDerivAt Real.sin (Real.cos z) z; exact Real.hasDerivAt_sin z
    · change HasDerivAt Real.cos (-Real.sin z) z; exact Real.hasDerivAt_cos z
  refine ⟨hdT_rot, ?_⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  let α_s : ℝ → ℝ := fun t ↦ 2 - t + t ^ 2 / 2
  let q_d : ℝ → Fin 2 → ℝ := fun t x ↦ (α_s t - 1) * (if x = 0 then Real.cos t else Real.sin t)
  let a_s : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ := fun t _ ↦ α_s t
  let z_s : ℝ → Fin 1 → ℝ := fun t _ ↦ t
  let a_sa : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ := fun t _ ↦ 1 - t
  let u : ℝ → Fin 2 → ℝ := fun t x ↦ -(1 - t) * (if x = 0 then Real.cos t else Real.sin t)
  have hR_state : ∀ t, spodResidual (spodBasisMatrix T_rot U (z_s t))
      (spodDerivBasisMatrix dT_rot U (z_s t)) A 1 (u t) (a_s t)
      (fun _ ↦ t - 1) (fun _ ↦ 1) = 0 := fun t ↦ by
    ext x; fin_cases x <;>
      simp [spodResidual_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_sigma,
        spodBasisMatrix_apply, spodDerivBasisMatrix_apply, spodAmpBlockDiag_apply,
        T_rot, dT_rot, U, A, u, a_s, α_s, z_s] <;> ring
  have hR_adj : ∀ t, spodFotrAdjointResidual (spodBasisMatrix T_rot U (z_s t))
      (spodDerivBasisMatrix dT_rot U (z_s t)) A (1 : Matrix (Fin 2) (Fin 2) ℝ) (q_d t)
      (spodLift (spodBasisMatrix T_rot U (z_s t)) (a_s t))
      (a_sa t) (fun _ ↦ -1) (fun _ ↦ 1) = 0 := fun t ↦ by
    ext x; fin_cases x <;>
      simp [spodFotrAdjointResidual_apply, spodLift_apply, Matrix.mulVec, Matrix.mul_apply,
        dotProduct, Fintype.sum_sigma, spodBasisMatrix_apply, spodDerivBasisMatrix_apply,
        spodAmpBlockDiag_apply, T_rot, dT_rot, U, A, q_d, a_s, α_s, z_s, a_sa] <;> ring
  have ha_s_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt a_s (fun _ ↦ t - 1) t := fun t _ ↦
    hasDerivAt_pi.mpr fun _ ↦
      (((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
  have ha_sa_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt a_sa (fun _ ↦ -1) t := fun t _ ↦
    hasDerivAt_pi.mpr fun _ ↦
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hz_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z_s (fun _ ↦ 1) t := fun t _ ↦
    hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_id t
  have hstate : IsSpodGalerkinSol T_rot dT_rot U A 1 ![2, 0] 0 u 1 a_s z_s := by
    refine isSpodGalerkinSol_of_hasDerivAt (fun t _ ↦ t - 1) (fun _ _ ↦ 1) ha_s_deriv hz_deriv
      (fun t _ ↦ by rw [isSpodGalerkinODEAt_iff_residual_orthogonal]; simp [hR_state t]) ?_
    rw [isSpodGalerkinInit_iff]; refine ⟨?_, by ext _; simp [z_s]⟩
    ext ⟨k, i⟩; fin_cases k; fin_cases i
    simp [spodM1_apply, spodBasisMatrix_apply, Matrix.mulVec, dotProduct,
      T_rot, U, a_s, α_s, z_s]
  have hadj : IsSpodFotrAdjointSol T_rot U T_rot dT_rot U A (1 : Matrix (Fin 2) (Fin 2) ℝ)
      q_d 1 a_s z_s a_sa z_s :=
    isSpodFotrAdjointSol_of_hasDerivAt (fun _ _ ↦ -1) (fun _ _ ↦ 1) ha_sa_deriv hz_deriv
      (fun t _ ↦ by rw [isSpodFotrAdjointODEAt_iff_residual_orthogonal]; simp [hR_adj t])
      (by ext idx; simp [a_sa])
  have hgrad : ∀ t ∈ Icc (0 : ℝ) 1, spodFotrGrad 1 1 u T_rot U a_sa z_s t = 0 := fun t _ ↦ by
    ext x; fin_cases x <;>
      simp [spodFotrGrad_apply, spodBasisMatrix_apply, Matrix.mulVec, dotProduct,
        u, T_rot, U, a_sa, z_s] <;> ring
  have hPD_state : ∀ t ∈ Icc (0 : ℝ) 1, (spodMassMatrix (spodBasisMatrix T_rot U (z_s t))
      (spodDerivBasisMatrix dT_rot U (z_s t)) (a_s t)).PosDef := fun t _ ↦ by
    rw [spodMassMatrix_posDef_iff_mulVec_injective]; intro v₁ v₂ hv
    have hα_pos : 0 < α_s t := by have := sq_nonneg (t - 1); dsimp only [α_s]; nlinarith
    have hv0 : ∀ v : (_ : Fin 1) × Fin 1 ⊕ Fin 1 → ℝ,
        (spodJacobian (spodBasisMatrix T_rot U (z_s t))
          (spodDerivBasisMatrix dT_rot U (z_s t)) (a_s t) *ᵥ v) 0 =
          Real.cos t * v (Sum.inl ⟨0, 0⟩) - Real.sin t * α_s t * v (Sum.inr 0) := fun v ↦ by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sigma, spodBasisMatrix_apply,
        spodDerivBasisMatrix_apply, spodAmpBlockDiag_apply, T_rot, dT_rot, U, a_s, z_s]; ring_nf
    have hv1 : ∀ v : (_ : Fin 1) × Fin 1 ⊕ Fin 1 → ℝ,
        (spodJacobian (spodBasisMatrix T_rot U (z_s t))
          (spodDerivBasisMatrix dT_rot U (z_s t)) (a_s t) *ᵥ v) 1 =
          Real.sin t * v (Sum.inl ⟨0, 0⟩) + Real.cos t * α_s t * v (Sum.inr 0) := fun v ↦ by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sigma, spodBasisMatrix_apply,
        spodDerivBasisMatrix_apply, spodAmpBlockDiag_apply, T_rot, dT_rot, U, a_s, z_s]
    have h0 := congrFun hv 0; rw [hv0, hv0] at h0
    have h1 := congrFun hv 1; rw [hv1, hv1] at h1
    set δa := v₁ (Sum.inl ⟨0, 0⟩) - v₂ (Sum.inl ⟨0, 0⟩)
    set δz := v₁ (Sum.inr 0) - v₂ (Sum.inr 0)
    have heq0 : Real.cos t * δa - Real.sin t * α_s t * δz = 0 := by dsimp [δa, δz]; linarith
    have heq1 : Real.sin t * δa + Real.cos t * α_s t * δz = 0 := by dsimp [δa, δz]; linarith
    have hda : (Real.cos t ^ 2 + Real.sin t ^ 2) * δa =
        Real.cos t * (Real.cos t * δa - Real.sin t * α_s t * δz) +
          Real.sin t * (Real.sin t * δa + Real.cos t * α_s t * δz) := by ring
    rw [heq0, heq1, mul_zero, mul_zero, add_zero, Real.cos_sq_add_sin_sq, one_mul] at hda
    have hdz : (Real.sin t ^ 2 + Real.cos t ^ 2) * (α_s t * δz) =
        Real.cos t * (Real.sin t * δa + Real.cos t * α_s t * δz) -
          Real.sin t * (Real.cos t * δa - Real.sin t * α_s t * δz) := by ring
    rw [heq0, heq1, mul_zero, mul_zero, sub_zero, Real.sin_sq_add_cos_sq, one_mul] at hdz
    ext (⟨k, i⟩ | k)
    · obtain rfl : k = 0 := Subsingleton.elim k 0; obtain rfl : i = 0 := Subsingleton.elim i 0
      exact sub_eq_zero.mp hda
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdz).resolve_left hα_pos.ne')
  refine ⟨A, 1, 1, ![2, 0], 0, q_d, 1, 1, a_s, z_s, a_sa, z_s, u,
    fun h ↦ by have h0 := congrFun (congrFun h 1) 0; simp [A] at h0,
    one_ne_zero, one_ne_zero,
    fun h ↦ by have h0 := congrFun h 0; norm_num at h0,
    one_pos, one_pos, ?_, ?_, ?_, ⟨hstate, hadj, hgrad⟩, hPD_state⟩
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩,
      fun hu ↦ by have h0 := congrFun hu 0; simp [u] at h0,
      fun ha ↦ by have h0 := congrFun ha ⟨0, 0⟩; norm_num [a_s, α_s] at h0,
      fun ha ↦ by have h0 := congrFun ha ⟨0, 0⟩; simp [a_sa] at h0,
      fun hq ↦ by have h0 := congrFun hq 0; norm_num [q_d, α_s] at h0⟩
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩,
      fun hz ↦ by have h0 := congrFun hz 0; simp [z_s] at h0,
      fun hz ↦ by have h0 := congrFun hz 0; simp [z_s] at h0⟩
  · rw [(hz_deriv 0 ⟨le_rfl, zero_le_one⟩).deriv]; intro h; have := congrFun h 0; norm_num at this

end FotrOptimality

end Papers.arxiv_2412_18950
