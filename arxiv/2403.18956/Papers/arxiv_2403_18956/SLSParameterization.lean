module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Conger, Yiheng Lin, Adam Wierman,
   Eric Mazumdar, "Characterizing Controllability and Observability for Systems with Locality,
   Communication, and Actuation Constraints", arXiv:2403.18956,
   https://arxiv.org/abs/2403.18956. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Gramian

import Mathlib.Analysis.Matrix.PosDef

/-!
# Classical Controllability/Observability Determinants and SLS Closed-Loop Parameterization

This module formalizes the classical finite-horizon controllability and observability determinants
and the System Level Synthesis (SLS) closed-loop parameterization for discrete-time linear systems
from Lauren Conger, Yiheng Lin, Adam Wierman, and Eric Mazumdar, *Characterizing Controllability
and Observability for Systems with Locality, Communication, and Actuation Constraints*
(`arXiv:2403.18956v2`):

1. **Classical controllability/observability determinants and horizon controllability**:
   `classicalControllability`, `classicalObservability`, Kalman transpose duality
   `classicalObservability_eq_classicalControllability_transpose`, reversed-time controllability
   matrix `horizonControllabilityMatrix`, Gramian identity
   `horizonControllabilityMatrix_mul_transpose`, and terminal state rollout
   `controlTrajectory_eq_pow_add_horizonControllabilityMatrix`.
2. **SLS closed-loop parameterization and feedback equivalence**: block accessors `slsStateBlock`
   and `slsInputBlock`, quadratic effort identity `dotProduct_sum_slsInputBlock_transpose_mul`,
   closed-loop compatibility `IsSLSClosedLoop`, causal rollout `slsRolloutState`, strict
   block-lower-triangular Toeplitz rollout operator `slsRolloutInputMatrix`, terminal state
   operator `slsTerminalState`, trajectory agreement `controlTrajectory_eq_slsStateBlock`, and
   bijective correspondence with time-varying state-feedback controllers (`slsFeedbackGain`,
   `slsFeedbackState`, `slsFeedbackInput`, `existsUnique_isSLSClosedLoop_of_feedback`).

## Main declarations

- `classicalControllability`, `classicalControllability_def`, `classicalControllability_nonneg`,
  `classicalObservability`, `classicalObservability_def`, `classicalObservability_nonneg`,
  `classicalObservability_eq_classicalControllability_transpose`, `horizonControllabilityMatrix`,
  `horizonControllabilityMatrix_def`, `horizonControllabilityMatrix_apply`,
  `horizonControllabilityMatrix_mul_transpose`,
  `controlTrajectory_eq_pow_add_horizonControllabilityMatrix`.
- `slsStateBlock`, `slsStateBlock_def`, `slsStateBlock_apply`, `slsStateBlock_zero`,
  `slsStateBlock_ext_iff`, `slsInputBlock`, `slsInputBlock_def`, `slsInputBlock_apply`,
  `slsInputBlock_zero`, `slsInputBlock_ext_iff`, `dotProduct_sum_slsInputBlock_transpose_mul`.
- `IsSLSClosedLoop`, `isSLSClosedLoop_def`, `slsRolloutState`, `slsRolloutState_def`,
  `slsRolloutState_apply`, `slsStateBlock_slsRolloutState`, `slsRolloutState_zero`,
  `slsRolloutInputMatrix`, `slsRolloutInputMatrix_def`, `slsRolloutInputMatrix_apply`,
  `slsRolloutState_eq_zero_add_mul`, `isSLSClosedLoop_slsRolloutState`,
  `isSLSClosedLoop_iff_eq_slsRolloutState`, `slsTerminalState`, `slsTerminalState_def`,
  `slsTerminalState_eq_sum`, `slsTerminalState_eq_last_step`, `controlTrajectory_eq_slsStateBlock`,
  `controlTrajectory_horizon_eq_slsTerminalState`, `slsFeedbackGain`, `slsFeedbackGain_def`,
  `slsFeedbackGain_mul_slsStateBlock`, `slsFeedbackGain_mulVec_slsStateBlock`, `slsFeedbackState`,
  `slsFeedbackState_def`, `slsFeedbackInput`, `slsFeedbackInput_def`,
  `existsUnique_isSLSClosedLoop_of_feedback`.

## Source correspondence

Formalizes `output.tex` (`arXiv:2403.18956v2`):
- Section 2.1,
  `\label{eq:observability_classical}`: `classicalControllability`, `classicalObservability`,
  `classicalObservability_eq_classicalControllability_transpose`, `horizonControllabilityMatrix`,
  `horizonControllabilityMatrix_mul_transpose`,
  `controlTrajectory_eq_pow_add_horizonControllabilityMatrix`.
- Section 2.2, `\label{eq:SLS_dynamics}` and finite-horizon closed-loop feedback equivalence:
  `slsStateBlock`, `slsInputBlock`, `IsSLSClosedLoop`, `slsRolloutState`, `slsTerminalState`,
  `isSLSClosedLoop_iff_eq_slsRolloutState`, `slsFeedbackGain`,
  `existsUnique_isSLSClosedLoop_of_feedback`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_18956

open Matrix

/-! ### Classical controllability and observability determinants and horizon controllability -/

section ClassicalDeterminants
variable {N_x N_u N_y : ℕ}

/-- Classical $T$-step controllability determinant $V_c = \det W_c(A, B, T)$. -/
noncomputable def classicalControllability (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) : ℝ :=
  (Matrix.controllabilityGramian A B T).det

/-- Defining formula for `classicalControllability`. -/
theorem classicalControllability_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) :
    classicalControllability A B T = (Matrix.controllabilityGramian A B T).det := rfl

/-- The classical controllability determinant $V_c = \det W_c(A, B, T)$ is nonnegative. -/
theorem classicalControllability_nonneg (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) : 0 ≤ classicalControllability A B T :=
  (posSemidef_controllabilityGramian A B T).det_nonneg

/-- Classical $T$-step observability determinant $V_o = \det W_o(A, C, T)$. -/
noncomputable def classicalObservability (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (C : Matrix (Fin N_y) (Fin N_x) ℝ) (T : ℕ) : ℝ :=
  (Matrix.observabilityGramian A C T).det

/-- Defining formula for `classicalObservability`. -/
theorem classicalObservability_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (C : Matrix (Fin N_y) (Fin N_x) ℝ) (T : ℕ) :
    classicalObservability A C T = (Matrix.observabilityGramian A C T).det := rfl

/-- The classical observability determinant $V_o = \det W_o(A, C, T)$ is nonnegative. -/
theorem classicalObservability_nonneg (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (C : Matrix (Fin N_y) (Fin N_x) ℝ) (T : ℕ) : 0 ≤ classicalObservability A C T :=
  (posSemidef_observabilityGramian A C T).det_nonneg

/-- Kalman transpose duality $V_o(A, C, T) = V_c(A^\top, C^\top, T)$. -/
@[simp, grind =]
theorem classicalObservability_eq_classicalControllability_transpose
    (A : Matrix (Fin N_x) (Fin N_x) ℝ) (C : Matrix (Fin N_y) (Fin N_x) ℝ) (T : ℕ) :
    classicalObservability A C T = classicalControllability Aᵀ Cᵀ T := by
  rw [classicalObservability_def, classicalControllability_def,
    observabilityGramian_eq_controllabilityGramian_transpose]

/-- Reversed-time finite-horizon controllability matrix $D = [A^{T-1} B, \dots, B]$. -/
noncomputable def horizonControllabilityMatrix (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) : Matrix (Fin N_x) (Fin T × Fin N_u) ℝ :=
  Matrix.of fun j tu ↦ (A ^ (T - 1 - tu.1.1) * B) j tu.2

/-- Defining formula for `horizonControllabilityMatrix`. -/
theorem horizonControllabilityMatrix_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) :
    horizonControllabilityMatrix A B T =
      Matrix.of fun j tu ↦ (A ^ (T - 1 - tu.1.1) * B) j tu.2 := rfl

/-- Entrywise evaluation of `horizonControllabilityMatrix`. -/
@[simp, grind =]
theorem horizonControllabilityMatrix_apply (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) (j : Fin N_x) (tu : Fin T × Fin N_u) :
    horizonControllabilityMatrix A B T j tu = (A ^ (T - 1 - tu.1.1) * B) j tu.2 := rfl

/-- The Gram product $D D^\top$ equals the $T$-step controllability Gramian $W_c(A, B, T)$. -/
theorem horizonControllabilityMatrix_mul_transpose (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) :
    horizonControllabilityMatrix A B T * (horizonControllabilityMatrix A B T)ᵀ =
      Matrix.controllabilityGramian A B T := by
  ext j j'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hblk : ∀ t : Fin T,
      (∑ a : Fin N_u, horizonControllabilityMatrix A B T j (t, a) *
        (horizonControllabilityMatrix A B T)ᵀ (t, a) j') =
        ((A ^ (T - 1 - t.1) * B) * (A ^ (T - 1 - t.1) * B)ᵀ) j j' := fun t ↦ by
    rw [Matrix.mul_apply]; rfl
  simp_rw [hblk]
  rw [controllabilityGramian_def, Matrix.sum_apply,
    Fin.sum_univ_eq_sum_range (fun k ↦ ((A ^ (T - 1 - k) * B) * (A ^ (T - 1 - k) * B)ᵀ) j j') T]
  exact Finset.sum_range_reflect (fun k ↦ ((A ^ k * B) * (A ^ k * B)ᵀ) j j') T

/-- Horizon-$T$ state decomposition $x(T) = A^T x_0 + D u_{[0, T-1]}$. -/
theorem controlTrajectory_eq_pow_add_horizonControllabilityMatrix (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (x₀ : Fin N_x → ℝ) (u : ℕ → Fin N_u → ℝ) (T : ℕ) :
    controlTrajectory A B x₀ u T =
      (A ^ T) *ᵥ x₀ + horizonControllabilityMatrix A B T *ᵥ (fun tu ↦ u tu.1.1 tu.2) := by
  rw [controlTrajectory_eq_pow_add_sum]
  congr 1; ext j
  rw [Finset.sum_apply, mulVec, dotProduct, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [mulVec, dotProduct]

end ClassicalDeterminants

/-! ### System Level Synthesis (SLS) closed-loop parameterization -/

section SLSParameterization
variable {N_x N_u T : ℕ}

/-- Time-$t$ state response block $\phi_x(t) \in \mathbb{R}^{N_x \times N_x}$ of $\phi_x$. -/
def slsStateBlock (ϕ_x : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ) (t : Fin T) :
    Matrix (Fin N_x) (Fin N_x) ℝ :=
  Matrix.of fun j i ↦ ϕ_x (t, j) i

/-- Defining formula for `slsStateBlock`. -/
theorem slsStateBlock_def (ϕ_x : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ) (t : Fin T) :
    slsStateBlock ϕ_x t = Matrix.of fun j i ↦ ϕ_x (t, j) i := rfl

@[simp, grind =]
theorem slsStateBlock_apply (ϕ_x : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ)
    (t : Fin T) (j i : Fin N_x) : slsStateBlock ϕ_x t j i = ϕ_x (t, j) i := rfl

@[simp]
theorem slsStateBlock_zero (t : Fin T) :
    slsStateBlock (0 : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ) t = 0 := rfl

/-- Two stacked closed-loop state maps are equal iff all of their time-$t$ blocks agree. -/
theorem slsStateBlock_ext_iff {ϕ_x ϕ_x' : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ} :
    ϕ_x = ϕ_x' ↔ ∀ t : Fin T, slsStateBlock ϕ_x t = slsStateBlock ϕ_x' t :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ Matrix.ext fun ⟨t, j⟩ i ↦ congrFun (congrFun (h t) j) i⟩

/-- Time-$t$ control response block $\phi_u(t) \in \mathbb{R}^{N_u \times N_x}$ of $\phi_u$. -/
def slsInputBlock (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) (t : Fin T) :
    Matrix (Fin N_u) (Fin N_x) ℝ :=
  Matrix.of fun a i ↦ ϕ_u (t, a) i

/-- Defining formula for `slsInputBlock`. -/
theorem slsInputBlock_def (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) (t : Fin T) :
    slsInputBlock ϕ_u t = Matrix.of fun a i ↦ ϕ_u (t, a) i := rfl

@[simp, grind =]
theorem slsInputBlock_apply (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ)
    (t : Fin T) (a : Fin N_u) (i : Fin N_x) : slsInputBlock ϕ_u t a i = ϕ_u (t, a) i := rfl

@[simp]
theorem slsInputBlock_zero (t : Fin T) :
    slsInputBlock (0 : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) t = 0 := rfl

/-- Two stacked closed-loop input maps are equal iff all of their time-$t$ blocks agree. -/
theorem slsInputBlock_ext_iff {ϕ_u ϕ_u' : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ} :
    ϕ_u = ϕ_u' ↔ ∀ t : Fin T, slsInputBlock ϕ_u t = slsInputBlock ϕ_u' t :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ Matrix.ext fun ⟨t, a⟩ i ↦ congrFun (congrFun (h t) a) i⟩

/-- Block-summed quadratic control effort identity
$x_0^\top (\sum_t \phi_u(t)^\top \phi_u(t)) x_0 = (\phi_u x_0) \cdot (\phi_u x_0)$. -/
theorem dotProduct_sum_slsInputBlock_transpose_mul
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) (x₀ : Fin N_x → ℝ) :
    x₀ ⬝ᵥ ((∑ t : Fin T, (slsInputBlock ϕ_u t)ᵀ * slsInputBlock ϕ_u t) *ᵥ x₀) =
      (ϕ_u *ᵥ x₀) ⬝ᵥ (ϕ_u *ᵥ x₀) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  have hterm : ∀ t : Fin T, x₀ ⬝ᵥ (((slsInputBlock ϕ_u t)ᵀ * slsInputBlock ϕ_u t) *ᵥ x₀) =
      ∑ a : Fin N_u, (ϕ_u *ᵥ x₀) (t, a) * (ϕ_u *ᵥ x₀) (t, a) := fun t ↦ by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [mulVec, dotProduct]
  simp_rw [hterm]
  exact (Fintype.sum_prod_type fun ta ↦ (ϕ_u *ᵥ x₀) ta * (ϕ_u *ᵥ x₀) ta).symm

/-- Finite-horizon SLS closed-loop compatibility: $\phi_x(0) = I$ (when $0 < T$) and
$\phi_x(t + 1) = A \phi_x(t) + B \phi_u(t)$ for all $t + 1 < T$. -/
def IsSLSClosedLoop (A : Matrix (Fin N_x) (Fin N_x) ℝ) (B : Matrix (Fin N_x) (Fin N_u) ℝ)
    (T : ℕ) (ϕ_x : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ)
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) : Prop :=
  (∀ h : 0 < T, slsStateBlock ϕ_x ⟨0, h⟩ = 1) ∧
    ∀ (t : Fin T) (ht : t.1 + 1 < T),
      slsStateBlock ϕ_x ⟨t.1 + 1, ht⟩ = A * slsStateBlock ϕ_x t + B * slsInputBlock ϕ_u t

/-- Defining conjunction for `IsSLSClosedLoop`. -/
theorem isSLSClosedLoop_def (A : Matrix (Fin N_x) (Fin N_x) ℝ) (B : Matrix (Fin N_x) (Fin N_u) ℝ)
    (T : ℕ) (ϕ_x : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ)
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) :
    IsSLSClosedLoop A B T ϕ_x ϕ_u ↔
      (∀ h : 0 < T, slsStateBlock ϕ_x ⟨0, h⟩ = 1) ∧
        ∀ (t : Fin T) (ht : t.1 + 1 < T),
          slsStateBlock ϕ_x ⟨t.1 + 1, ht⟩ =
            A * slsStateBlock ϕ_x t + B * slsInputBlock ϕ_u t := Iff.rfl

/-- Explicit causal convolution rollout
$\phi_x(t) = A^t + \sum_{\tau < t} A^{t - 1 - \tau} B \phi_u(\tau)$ induced by $\phi_u$. -/
noncomputable def slsRolloutState (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ :=
  Matrix.of fun tj i ↦
    ((A ^ tj.1.1 : Matrix (Fin N_x) (Fin N_x) ℝ) +
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.1 < tj.1.1),
        A ^ (tj.1.1 - 1 - τ.1) * B * slsInputBlock ϕ_u τ) tj.2 i

/-- Defining formula for `slsRolloutState`. -/
theorem slsRolloutState_def (A : Matrix (Fin N_x) (Fin N_x) ℝ) (B : Matrix (Fin N_x) (Fin N_u) ℝ)
    (T : ℕ) (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) :
    slsRolloutState A B T ϕ_u =
      Matrix.of fun tj i ↦
        ((A ^ tj.1.1 : Matrix (Fin N_x) (Fin N_x) ℝ) +
          ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.1 < tj.1.1),
            A ^ (tj.1.1 - 1 - τ.1) * B * slsInputBlock ϕ_u τ) tj.2 i := rfl

@[simp, grind =]
theorem slsRolloutState_apply (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) (tj : Fin T × Fin N_x) (i : Fin N_x) :
    slsRolloutState A B T ϕ_u tj i =
      ((A ^ tj.1.1 : Matrix (Fin N_x) (Fin N_x) ℝ) +
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.1 < tj.1.1),
          A ^ (tj.1.1 - 1 - τ.1) * B * slsInputBlock ϕ_u τ) tj.2 i := rfl

/-- Time-$t$ block evaluation of `slsRolloutState`. -/
theorem slsStateBlock_slsRolloutState (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) (t : Fin T) :
    slsStateBlock (slsRolloutState A B T ϕ_u) t =
      A ^ t.1 + ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.1 < t.1),
        A ^ (t.1 - 1 - τ.1) * B * slsInputBlock ϕ_u τ :=
  Matrix.ext fun _ _ ↦ rfl

@[simp]
theorem slsRolloutState_zero (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) :
    slsRolloutState A B T (0 : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) =
      Matrix.of fun tj i ↦ (A ^ tj.1.1) tj.2 i := by
  ext ⟨t, j⟩ i; simp [slsRolloutState_apply]

/-- Strict block-lower-triangular Toeplitz input-to-state rollout matrix. -/
noncomputable def slsRolloutInputMatrix (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) : Matrix (Fin T × Fin N_x) (Fin T × Fin N_u) ℝ :=
  Matrix.of fun tj τa ↦ if τa.1.1 < tj.1.1 then (A ^ (tj.1.1 - 1 - τa.1.1) * B) tj.2 τa.2 else 0

/-- Defining formula for `slsRolloutInputMatrix`. -/
theorem slsRolloutInputMatrix_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) :
    slsRolloutInputMatrix A B T =
      Matrix.of fun tj τa ↦
        if τa.1.1 < tj.1.1 then (A ^ (tj.1.1 - 1 - τa.1.1) * B) tj.2 τa.2 else 0 := rfl

@[simp, grind =]
theorem slsRolloutInputMatrix_apply (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (tj : Fin T × Fin N_x) (τa : Fin T × Fin N_u) :
    slsRolloutInputMatrix A B T tj τa =
      if τa.1.1 < tj.1.1 then (A ^ (tj.1.1 - 1 - τa.1.1) * B) tj.2 τa.2 else 0 := rfl

/-- Affine decomposition of `slsRolloutState` into unforced plus forced rollout. -/
theorem slsRolloutState_eq_zero_add_mul (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) :
    slsRolloutState A B T ϕ_u =
      slsRolloutState A B T (0 : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) +
        slsRolloutInputMatrix A B T * ϕ_u := by
  ext ⟨t, j⟩ i
  rw [slsRolloutState_apply, Matrix.add_apply, Matrix.add_apply, slsRolloutState_zero, of_apply,
    Matrix.mul_apply, Fintype.sum_prod_type]
  congr 1
  rw [Matrix.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  by_cases hτ : τ.1 < t.1 <;> simp [hτ, Matrix.mul_apply]

/-- For every $\phi_u$, `slsRolloutState A B T ϕ_u` satisfies `IsSLSClosedLoop`. -/
theorem isSLSClosedLoop_slsRolloutState (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) :
    IsSLSClosedLoop A B T (slsRolloutState A B T ϕ_u) ϕ_u := by
  refine ⟨fun _ ↦ by rw [slsStateBlock_slsRolloutState]; simp, fun t ht ↦ ?_⟩
  rw [slsStateBlock_slsRolloutState, slsStateBlock_slsRolloutState]
  have hfilt : Finset.univ.filter (fun τ : Fin T ↦ τ.1 < t.1 + 1) =
      insert t (Finset.univ.filter (fun τ : Fin T ↦ τ.1 < t.1)) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : t ∉ Finset.univ.filter (fun τ : Fin T ↦ τ.1 < t.1) := by simp
  rw [hfilt, Finset.sum_insert hnotmem, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
    Matrix.one_mul, Matrix.mul_add, pow_succ', Finset.mul_sum]
  have hsum : (∑ x ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.1 < t.1),
        A ^ (t.1 - x.1) * B * slsInputBlock ϕ_u x) =
      ∑ x ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.1 < t.1),
        A * (A ^ (t.1 - 1 - x.1) * B * slsInputBlock ϕ_u x) :=
    Finset.sum_congr rfl fun τ hτ ↦ by
      have hlt : τ.1 < t.1 := (Finset.mem_filter.mp hτ).2
      rw [show t.1 - τ.1 = (t.1 - 1 - τ.1) + 1 by omega, pow_succ',
        Matrix.mul_assoc A (A ^ (t.1 - 1 - τ.1)) B,
        Matrix.mul_assoc A (A ^ (t.1 - 1 - τ.1) * B) (slsInputBlock ϕ_u τ)]
  rw [hsum]
  abel

/-- `IsSLSClosedLoop A B T ϕ_x ϕ_u` holds iff `ϕ_x = slsRolloutState A B T ϕ_u`. -/
theorem isSLSClosedLoop_iff_eq_slsRolloutState (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (ϕ_x : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ)
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) :
    IsSLSClosedLoop A B T ϕ_x ϕ_u ↔ ϕ_x = slsRolloutState A B T ϕ_u := by
  refine ⟨fun h ↦ slsStateBlock_ext_iff.mpr fun ⟨k, hk⟩ ↦ ?_,
    fun h ↦ h ▸ isSLSClosedLoop_slsRolloutState A B T ϕ_u⟩
  have hrec := isSLSClosedLoop_slsRolloutState A B T ϕ_u
  induction k with
  | zero => rw [h.1 hk, hrec.1 hk]
  | succ k ih =>
    have hkT : k < T := Nat.lt_of_succ_lt hk
    rw [h.2 ⟨k, hkT⟩ hk, hrec.2 ⟨k, hkT⟩ hk, ih hkT]

/-- Closed-loop terminal state operator $\phi_x(T) = A^T + D \phi_u$ of size $N_x \times N_x$. -/
noncomputable def slsTerminalState (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) : Matrix (Fin N_x) (Fin N_x) ℝ :=
  A ^ T + horizonControllabilityMatrix A B T * ϕ_u

/-- Defining formula for `slsTerminalState`. -/
theorem slsTerminalState_def (A : Matrix (Fin N_x) (Fin N_x) ℝ) (B : Matrix (Fin N_x) (Fin N_u) ℝ)
    (T : ℕ) (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) :
    slsTerminalState A B T ϕ_u = A ^ T + horizonControllabilityMatrix A B T * ϕ_u := rfl

/-- Convolution-sum expansion of `slsTerminalState` over $\tau \in \mathrm{Fin}\,T$. -/
theorem slsTerminalState_eq_sum (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) :
    slsTerminalState A B T ϕ_u =
      A ^ T + ∑ τ : Fin T, A ^ (T - 1 - τ.1) * B * slsInputBlock ϕ_u τ := by
  rw [slsTerminalState_def]
  congr 1; ext j i
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun τ _ ↦ by simp [Matrix.mul_apply]

/-- For $0 < T$, any closed-loop pair $(\phi_x, \phi_u)$ satisfies
$\mathrm{slsTerminalState}(A, B, T, \phi_u) = A \phi_x(T - 1) + B \phi_u(T - 1)$. -/
theorem slsTerminalState_eq_last_step {A : Matrix (Fin N_x) (Fin N_x) ℝ}
    {B : Matrix (Fin N_x) (Fin N_u) ℝ} {ϕ_x : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ}
    {ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ}
    (hT : 0 < T) (h : IsSLSClosedLoop A B T ϕ_x ϕ_u) :
    slsTerminalState A B T ϕ_u =
      A * slsStateBlock ϕ_x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ +
        B * slsInputBlock ϕ_u ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ := by
  let tLast : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
  have htLast : tLast.1 = T - 1 := rfl
  rw [(isSLSClosedLoop_iff_eq_slsRolloutState A B T ϕ_x ϕ_u).mp h,
    slsStateBlock_slsRolloutState, slsTerminalState_eq_sum]
  have huniv : (Finset.univ : Finset (Fin T)) =
      insert tLast (Finset.univ.filter (fun τ : Fin T ↦ τ.1 < T - 1)) := by
    ext τ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
      htLast]
    exact iff_of_true trivial ((lt_or_eq_of_le (Nat.le_sub_one_of_lt τ.2)).symm)
  have hnotmem : tLast ∉ Finset.univ.filter (fun τ : Fin T ↦ τ.1 < T - 1) := by simp [htLast]
  conv_lhs => rw [huniv, Finset.sum_insert hnotmem]
  have hpowT : A ^ T = A * A ^ (T - 1) := by
    conv_lhs => rw [show T = (T - 1) + 1 by omega]
    exact pow_succ' A (T - 1)
  have hlast : A ^ (T - 1 - tLast.1) * B * slsInputBlock ϕ_u tLast =
      B * slsInputBlock ϕ_u tLast := by simp [htLast]
  have hsum : (∑ x ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.1 < T - 1),
        A ^ (T - 1 - x.1) * B * slsInputBlock ϕ_u x) =
      A * ∑ x ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.1 < T - 1),
        A ^ (T - 1 - 1 - x.1) * B * slsInputBlock ϕ_u x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨k, hk⟩ hτ ↦ ?_
    have hlt : k < T - 1 := (Finset.mem_filter.mp hτ).2
    have hsub : T - 1 - k = (T - 1 - 1 - k) + 1 := by omega
    change A ^ (T - 1 - k) * B * slsInputBlock ϕ_u ⟨k, hk⟩ =
      A * (A ^ (T - 1 - 1 - k) * B * slsInputBlock ϕ_u ⟨k, hk⟩)
    rw [hsub, pow_succ', Matrix.mul_assoc A (A ^ (T - 1 - 1 - k)) B,
      Matrix.mul_assoc A (A ^ (T - 1 - 1 - k) * B) (slsInputBlock ϕ_u ⟨k, hk⟩)]
  change A ^ T + (A ^ (T - 1 - tLast.1) * B * slsInputBlock ϕ_u tLast +
      ∑ x ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.1 < T - 1),
        A ^ (T - 1 - x.1) * B * slsInputBlock ϕ_u x) =
    A * (A ^ (T - 1) + ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.1 < T - 1),
      A ^ (T - 1 - 1 - τ.1) * B * slsInputBlock ϕ_u τ) + B * slsInputBlock ϕ_u tLast
  rw [hlast, hsum, hpowT, Matrix.mul_add]
  abel

/-- Under `IsSLSClosedLoop`, applying $u(k) = \phi_u(k) x_0$ ($k < T$) drives
`Matrix.controlTrajectory` to $x(t) = \phi_x(t) x_0$ at every step $t \in \mathrm{Fin}\,T$. -/
theorem controlTrajectory_eq_slsStateBlock {A : Matrix (Fin N_x) (Fin N_x) ℝ}
    {B : Matrix (Fin N_x) (Fin N_u) ℝ} {ϕ_x : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ}
    {ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ}
    (h : IsSLSClosedLoop A B T ϕ_x ϕ_u) (x₀ : Fin N_x → ℝ) (t : Fin T) :
    controlTrajectory A B x₀
      (fun k ↦ if hk : k < T then slsInputBlock ϕ_u ⟨k, hk⟩ *ᵥ x₀ else 0) t.1 =
      slsStateBlock ϕ_x t *ᵥ x₀ := by
  rcases t with ⟨k, hk⟩
  induction k with
  | zero => simp [h.1 hk]
  | succ k ih =>
    have hkT : k < T := Nat.lt_of_succ_lt hk
    simp only [controlTrajectory_succ, ih hkT, hkT, ↓reduceDIte, h.2 ⟨k, hkT⟩ hk, add_mulVec,
      mulVec_mulVec]

/-- Applying $u(k) = \phi_u(k) x_0$ ($k < T$) drives `Matrix.controlTrajectory` at horizon $T$ to
`slsTerminalState A B T ϕ_u *ᵥ x₀`. -/
theorem controlTrajectory_horizon_eq_slsTerminalState (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ)
    (x₀ : Fin N_x → ℝ) :
    controlTrajectory A B x₀
      (fun k ↦ if hk : k < T then slsInputBlock ϕ_u ⟨k, hk⟩ *ᵥ x₀ else 0) T =
      slsTerminalState A B T ϕ_u *ᵥ x₀ := by
  rw [controlTrajectory_eq_pow_add_horizonControllabilityMatrix, slsTerminalState_def, add_mulVec,
    ← mulVec_mulVec]
  congr 2; ext ⟨t, a⟩; simp [t.2, mulVec, dotProduct]

/-- Time-varying state-feedback gain $K(t) = \phi_u(t) \phi_x(t)^{-1}$. -/
noncomputable def slsFeedbackGain (ϕ_x : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ)
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) (t : Fin T) : Matrix (Fin N_u) (Fin N_x) ℝ :=
  slsInputBlock ϕ_u t * (slsStateBlock ϕ_x t)⁻¹

/-- Defining formula for `slsFeedbackGain`. -/
theorem slsFeedbackGain_def (ϕ_x : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ)
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) (t : Fin T) :
    slsFeedbackGain ϕ_x ϕ_u t = slsInputBlock ϕ_u t * (slsStateBlock ϕ_x t)⁻¹ := rfl

/-- When $\phi_x(t)$ is invertible, `slsFeedbackGain ϕ_x ϕ_u t * slsStateBlock ϕ_x t` recovers
$\phi_u(t)$. -/
theorem slsFeedbackGain_mul_slsStateBlock (ϕ_x : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ)
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) (t : Fin T)
    (hu : IsUnit (slsStateBlock ϕ_x t)) :
    slsFeedbackGain ϕ_x ϕ_u t * slsStateBlock ϕ_x t = slsInputBlock ϕ_u t := by
  rw [slsFeedbackGain_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu), Matrix.mul_one]

/-- When $\phi_x(t)$ is invertible, evaluating `slsFeedbackGain` on $x(t) = \phi_x(t) x_0$
produces $u(t) = \phi_u(t) x_0$. -/
theorem slsFeedbackGain_mulVec_slsStateBlock (ϕ_x : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ)
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) (t : Fin T)
    (hu : IsUnit (slsStateBlock ϕ_x t)) (x₀ : Fin N_x → ℝ) :
    slsFeedbackGain ϕ_x ϕ_u t *ᵥ (slsStateBlock ϕ_x t *ᵥ x₀) = slsInputBlock ϕ_u t *ᵥ x₀ := by
  rw [mulVec_mulVec, slsFeedbackGain_mul_slsStateBlock ϕ_x ϕ_u t hu]

/-- Closed-loop state map $\phi_x$ induced by time-varying linear feedback $K(t)$. -/
noncomputable def slsFeedbackState (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) (K : Fin T → Matrix (Fin N_u) (Fin N_x) ℝ) :
    Matrix (Fin T × Fin N_x) (Fin N_x) ℝ :=
  Matrix.of fun tj i ↦
    (Nat.rec (motive := fun _ ↦ Matrix (Fin N_x) (Fin N_x) ℝ) 1
      (fun k M ↦ if hk : k < T then (A + B * K ⟨k, hk⟩) * M else 0) tj.1.1) tj.2 i

/-- Defining formula for `slsFeedbackState`. -/
theorem slsFeedbackState_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) (K : Fin T → Matrix (Fin N_u) (Fin N_x) ℝ) :
    slsFeedbackState A B T K =
      Matrix.of fun tj i ↦
        (Nat.rec (motive := fun _ ↦ Matrix (Fin N_x) (Fin N_x) ℝ) 1
          (fun k M ↦ if hk : k < T then (A + B * K ⟨k, hk⟩) * M else 0) tj.1.1) tj.2 i := rfl

/-- Closed-loop input map $\phi_u$ induced by time-varying linear feedback $K(t)$. -/
noncomputable def slsFeedbackInput (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) (K : Fin T → Matrix (Fin N_u) (Fin N_x) ℝ) :
    Matrix (Fin T × Fin N_u) (Fin N_x) ℝ :=
  Matrix.of fun ta i ↦ (K ta.1 * slsStateBlock (slsFeedbackState A B T K) ta.1) ta.2 i

/-- Defining formula for `slsFeedbackInput`. -/
theorem slsFeedbackInput_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) (K : Fin T → Matrix (Fin N_u) (Fin N_x) ℝ) :
    slsFeedbackInput A B T K =
      Matrix.of fun ta i ↦
        (K ta.1 * slsStateBlock (slsFeedbackState A B T K) ta.1) ta.2 i := rfl

/-- Every time-varying linear state-feedback controller $K(t)$ induces a unique SLS closed-loop
pair $(\phi_x, \phi_u)$ satisfying `IsSLSClosedLoop` and $\phi_u(t) = K(t) \phi_x(t)$. -/
theorem existsUnique_isSLSClosedLoop_of_feedback (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) (K : Fin T → Matrix (Fin N_u) (Fin N_x) ℝ) :
    ∃! p : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ × Matrix (Fin T × Fin N_u) (Fin N_x) ℝ,
      IsSLSClosedLoop A B T p.1 p.2 ∧
        ∀ t : Fin T, slsInputBlock p.2 t = K t * slsStateBlock p.1 t := by
  have hK : ∀ t : Fin T, slsInputBlock (slsFeedbackInput A B T K) t =
      K t * slsStateBlock (slsFeedbackState A B T K) t := fun _ ↦ Matrix.ext fun _ _ ↦ rfl
  have hCL : IsSLSClosedLoop A B T (slsFeedbackState A B T K) (slsFeedbackInput A B T K) := by
    refine ⟨fun _ ↦ Matrix.ext fun _ _ ↦ rfl, fun t ht ↦ ?_⟩
    rw [hK t, ← Matrix.mul_assoc, ← Matrix.add_mul]
    ext j i
    simp only [slsStateBlock_apply, slsFeedbackState, of_apply, t.2, ↓reduceDIte]
    rfl
  refine ⟨(slsFeedbackState A B T K, slsFeedbackInput A B T K), ⟨hCL, hK⟩, ?_⟩
  rintro ⟨ϕ_x, ϕ_u⟩ ⟨hCL', hK'⟩
  have hx : ϕ_x = slsFeedbackState A B T K := by
    refine slsStateBlock_ext_iff.mpr fun ⟨k, hk⟩ ↦ ?_
    induction k with
    | zero => rw [hCL'.1 hk, hCL.1 hk]
    | succ k ih =>
      have hkT : k < T := Nat.lt_of_succ_lt hk
      rw [hCL'.2 ⟨k, hkT⟩ hk, hCL.2 ⟨k, hkT⟩ hk, hK' ⟨k, hkT⟩, hK ⟨k, hkT⟩, ih hkT]
  subst hx
  exact Prod.ext rfl (slsInputBlock_ext_iff.mpr fun t ↦ by rw [hK' t, hK t])

end SLSParameterization

end Papers.arxiv_2403_18956
