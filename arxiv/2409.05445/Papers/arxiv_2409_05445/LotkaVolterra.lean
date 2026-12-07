module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Naumann, "Differential Inversion of the
   Implicit Euler Method: Symbolic Analysis", arXiv:2409.05445,
   https://arxiv.org/abs/2409.05445v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05445.ImplicitEuler

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Lotka-Volterra Systems and Unconditional 1,000-Step Implicit Euler Convergence

Formalizes both the scalable $n$-species Lotka-Volterra ODE system and the classic 2-species
predator-prey reference ODE from Uwe Naumann's paper, together with an unconditional Lean proof
with standard axioms that the 1,000-step implicit Euler integration to target time $t = 1$ from
$x_0 = (1, 1)^{\mathsf{T}}$ has convergent inner Newton iterates at every step, preserves the
positive orthant, maintains invertible residual Jacobians, and defines a local implicit Euler
realization:

1. **Generalized $n$-species Lotka-Volterra system**: `generalizedLotkaVolterra`,
   `generalizedLotkaVolterraODE`, `generalizedLotkaVolterraJacobian`, analyticity (`ContDiff ℝ ⊤`),
   and exact coordinate and spatial Jacobians (`jacobianMatrix_generalizedLotkaVolterra`,
   `stateJacobian_generalizedLotkaVolterraODE`).
2. **2D predator-prey reference system**: `lotkaVolterra2D`, `lotkaVolterraODE`,
   `lotkaVolterra2DRate`, `lotkaVolterra2DInteraction`, `lotkaVolterra2DJacobian`, exact
   specialization to the $n$-species formulation (`lotkaVolterra2D_eq_generalizedLotkaVolterra`),
   residual Jacobian `eulerResidualJacobian_lotkaVolterraODE`, and weighted prey-predator linear
   cancellation (`lotkaVolterra2D_zero_add_two_mul_one`).
3. **Picard contraction, quadratic inner-Newton convergence, and 1,000-step invariant**:
   single-step Jacobian determinant lower bound $> 9 / 10$ and operator-norm inverse bound
   `‖J⁻¹ *ᵥ v‖ ≤ 2 * ‖v‖` on `‖y‖ ≤ 30`, Picard root existence on `closedBall p 1` for
   `‖p‖ ≤ 28`, quadratic Newton error identity and convergence
   `‖innerNewtonStep ... y - yStar‖ ≤ (1 / 1000) * ‖y - yStar‖ ^ 2`, local `10 / 9`-Lipschitz
   continuity of `implicitEulerStep`, positive-orthant weighted exponential bound
   `x_k 0 + 2 * x_k 1 ≤ 3 * (10000 / 9989) ^ k < 27`, and `IsLocalImplicitEulerRealization`.

## Main declarations
- Generalized $n$-species system: `generalizedLotkaVolterra`, `generalizedLotkaVolterraODE`,
  `generalizedLotkaVolterraJacobian`, `contDiff_generalizedLotkaVolterra`,
  `contDiff_generalizedLotkaVolterraODE`, `jacobianMatrix_generalizedLotkaVolterra`,
  `stateJacobian_generalizedLotkaVolterraODE`.
- Classic 2D reference system: `lotkaVolterra2D`, `lotkaVolterraODE`, `lotkaVolterra2DRate`,
  `lotkaVolterra2DInteraction`, `lotkaVolterra2D_eq_generalizedLotkaVolterra`,
  `lotkaVolterra2DJacobian`, `contDiff_lotkaVolterra2D`, `contDiff_lotkaVolterraODE`,
  `contDiff_one_lotkaVolterraODE`, `jacobianMatrix_lotkaVolterra2D`,
  `stateJacobian_lotkaVolterraODE`, `eulerResidualJacobian_lotkaVolterraODE`,
  `lotkaVolterra2D_zero_add_two_mul_one`.
- Benchmark trajectory, Picard & Newton convergence, and realization:
  `lotkaVolterraSteps`, `lotkaVolterraTargetTime`, `lotkaVolterraInit`, `lotkaVolterraTrajectory`,
  `eulerResidualJacobian_lotkaVolterra_det_gt`,
  `isUnit_eulerResidualJacobian_lotkaVolterra_of_norm_le`,
  `norm_inv_eulerResidualJacobian_mulVec_le`, `exists_eulerResidual_root_of_norm_le`,
  `eulerResidualJacobian_mulVec_sub_eulerResidual_lotkaVolterra`, `norm_innerNewtonStep_sub_le`,
  `tendsto_innerNewtonIter_lotkaVolterra`, `eulerResidual_implicitEulerStep_lotkaVolterra`,
  `continuousAt_implicitEulerStep_lotkaVolterra`, `lotkaVolterraTrajectory_zero`,
  `lotkaVolterraTrajectory_last`, `lotkaVolterraTrajectory_pos`,
  `isImplicitEulerTrajectory_lotkaVolterra`, `isUnit_eulerResidualJacobian_lotkaVolterra`,
  `isLocalImplicitEulerRealization_lotkaVolterra`, `implicitEuler_lotkaVolterra_ne_zero`.

## Source correspondence
Anchored to `paper.tex` (`arXiv:2409.05445v2`):
- `\label{sec:5}` (lines 688–709): `generalizedLotkaVolterra`, `generalizedLotkaVolterraODE`,
  `generalizedLotkaVolterraJacobian`, `contDiff_generalizedLotkaVolterra`,
  `contDiff_generalizedLotkaVolterraODE`, `jacobianMatrix_generalizedLotkaVolterra`,
  `stateJacobian_generalizedLotkaVolterraODE`.
- `\label{sec:4}`, `\label{eqn:lv}` (lines 464–551, 654–668): `lotkaVolterra2D`,
  `lotkaVolterraODE`, `lotkaVolterra2DRate`, `lotkaVolterra2DInteraction`,
  `lotkaVolterra2D_eq_generalizedLotkaVolterra`, `lotkaVolterra2DJacobian`,
  `contDiff_lotkaVolterra2D`, `contDiff_lotkaVolterraODE`, `contDiff_one_lotkaVolterraODE`,
  `jacobianMatrix_lotkaVolterra2D`, `stateJacobian_lotkaVolterraODE`,
  `eulerResidualJacobian_lotkaVolterraODE`, `lotkaVolterraSteps`, `lotkaVolterraTargetTime`,
  `lotkaVolterraInit`, `lotkaVolterraTrajectory`, `tendsto_innerNewtonIter_lotkaVolterra`,
  `isImplicitEulerTrajectory_lotkaVolterra`, `isUnit_eulerResidualJacobian_lotkaVolterra`,
  `isLocalImplicitEulerRealization_lotkaVolterra`, `implicitEuler_lotkaVolterra_ne_zero`.

## Formalization Notes
None.
-/

@[expose] public section

open Filter Metric
open scoped ContDiff Matrix NNReal Topology

namespace Papers.arxiv_2409_05445

/-! ### 1. Generalized $n$-Species Lotka-Volterra System -/

section GeneralizedLotkaVolterra

/-- Generalized $n$-species Lotka-Volterra vector field $G_k(x) = x_k (r_k + (A x)_k)$ for
intrinsic growth rate vector `r : Fin n → ℝ` and interaction matrix
`A : Matrix (Fin n) (Fin n) ℝ`. -/
def generalizedLotkaVolterra {n : ℕ} (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun k ↦ x k * (r k + (A *ᵥ x) k)

theorem generalizedLotkaVolterra_def {n : ℕ} (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    generalizedLotkaVolterra r A x = fun k ↦ x k * (r k + (A *ᵥ x) k) := rfl

@[simp, grind =] theorem generalizedLotkaVolterra_apply {n : ℕ} (r : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (k : Fin n) :
    generalizedLotkaVolterra r A x k = x k * (r k + (A *ᵥ x) k) := rfl

/-- Autonomous ODE right-hand side `(τ, x) ↦ generalizedLotkaVolterra r A x` on
`ℝ × (Fin n → ℝ)`. -/
def generalizedLotkaVolterraODE {n : ℕ} (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ × (Fin n → ℝ)) : Fin n → ℝ :=
  generalizedLotkaVolterra r A p.2

theorem generalizedLotkaVolterraODE_def {n : ℕ} (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ × (Fin n → ℝ)) :
    generalizedLotkaVolterraODE r A p = generalizedLotkaVolterra r A p.2 := rfl

@[simp, grind =] theorem generalizedLotkaVolterraODE_apply {n : ℕ} (r : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ × (Fin n → ℝ)) :
    generalizedLotkaVolterraODE r A p = generalizedLotkaVolterra r A p.2 := rfl

/-- Analytical Jacobian matrix of `generalizedLotkaVolterra r A` at `x`:
$J_{k,l}(x) = \delta_{k,l} (r_k + (A x)_k) + x_k A_{k,l}$. -/
def generalizedLotkaVolterraJacobian {n : ℕ} (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦ (if k = l then r k + (A *ᵥ x) k else 0) + x k * A k l

theorem generalizedLotkaVolterraJacobian_def {n : ℕ} (r : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    generalizedLotkaVolterraJacobian r A x =
      Matrix.of fun k l ↦ (if k = l then r k + (A *ᵥ x) k else 0) + x k * A k l := rfl

@[simp, grind =] theorem generalizedLotkaVolterraJacobian_apply {n : ℕ} (r : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (k l : Fin n) :
    generalizedLotkaVolterraJacobian r A x k l =
      (if k = l then r k + (A *ᵥ x) k else 0) + x k * A k l := rfl

/-- The generalized $n$-species Lotka-Volterra vector field is real analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_generalizedLotkaVolterra {n : ℕ} (r : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (generalizedLotkaVolterra r A) := by
  refine contDiff_pi.2 fun k ↦ ?_
  have hLin : ContDiff ℝ (⊤ : ℕ∞ω) (fun x : Fin n → ℝ ↦ (A *ᵥ x) k) := by
    have hMap : (fun x : Fin n → ℝ ↦ (A *ᵥ x) k) =
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
          (LinearMap.toContinuousLinearMap (Matrix.toLin' A))) := rfl
    rw [hMap]
    exact ContinuousLinearMap.contDiff _
  exact (contDiff_apply ℝ (fun _ ↦ ℝ) k).mul (contDiff_const.add hLin)

/-- The generalized $n$-species Lotka-Volterra vector field is $C^1$. -/
theorem contDiff_one_generalizedLotkaVolterra {n : ℕ} (r : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ 1 (generalizedLotkaVolterra r A) :=
  (contDiff_generalizedLotkaVolterra r A).of_le le_top

/-- The generalized $n$-species Lotka-Volterra vector field is globally Fréchet differentiable. -/
theorem differentiable_generalizedLotkaVolterra {n : ℕ} (r : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    Differentiable ℝ (generalizedLotkaVolterra r A) :=
  (contDiff_one_generalizedLotkaVolterra r A).differentiable one_ne_zero

/-- The autonomous generalized $n$-species Lotka-Volterra ODE right-hand side is real analytic
(`ContDiff ℝ ⊤`). -/
theorem contDiff_generalizedLotkaVolterraODE {n : ℕ} (r : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (generalizedLotkaVolterraODE r A) :=
  (contDiff_generalizedLotkaVolterra r A).comp contDiff_snd

/-- The autonomous generalized $n$-species Lotka-Volterra ODE right-hand side is $C^1$. -/
theorem contDiff_one_generalizedLotkaVolterraODE {n : ℕ} (r : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ 1 (generalizedLotkaVolterraODE r A) :=
  (contDiff_generalizedLotkaVolterraODE r A).of_le le_top

/-- Exact Fréchet derivative of `generalizedLotkaVolterra r A` at `x`. -/
private theorem hasFDerivAt_generalizedLotkaVolterra {n : ℕ} (r : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (generalizedLotkaVolterra r A)
      (ContinuousLinearMap.pi fun k ↦
        x k • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
          (LinearMap.toContinuousLinearMap (Matrix.toLin' A))) +
        (r k + (A *ᵥ x) k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k)
      x := by
  rw [hasFDerivAt_pi]
  intro k
  let pk : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
  let Lk : (Fin n → ℝ) →L[ℝ] ℝ := pk.comp (LinearMap.toContinuousLinearMap (Matrix.toLin' A))
  have h1 : HasFDerivAt (fun y : Fin n → ℝ ↦ y k) pk x := pk.hasFDerivAt
  have h2 : HasFDerivAt (fun y : Fin n → ℝ ↦ r k + (A *ᵥ y) k) Lk x := by
    have hAdd : HasFDerivAt (fun y : Fin n → ℝ ↦ r k + Lk y) (0 + Lk) x :=
      (hasFDerivAt_const (r k) x).add Lk.hasFDerivAt
    rwa [zero_add] at hAdd
  exact h1.mul h2

/-- Coordinate Jacobian matrix of `generalizedLotkaVolterra r A` at `x` equals
`generalizedLotkaVolterraJacobian r A x`. -/
theorem jacobianMatrix_generalizedLotkaVolterra {n : ℕ} (r : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    NumericalAnalysis.jacobianMatrix (generalizedLotkaVolterra r A) x =
      generalizedLotkaVolterraJacobian r A x := by
  ext k l
  rw [NumericalAnalysis.jacobianMatrix_apply, (hasFDerivAt_generalizedLotkaVolterra r A x).fderiv,
    generalizedLotkaVolterraJacobian_apply]
  simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.proj_apply, Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, smul_eq_mul, Matrix.mulVec_single_one, Pi.single_apply]
  by_cases hkl : k = l
  · subst hkl; simp [add_comm]
  · simp [hkl]

/-- Spatial Jacobian `stateJacobian` of `generalizedLotkaVolterraODE r A` equals
`generalizedLotkaVolterraJacobian r A x` at every frozen time `τ`. -/
theorem stateJacobian_generalizedLotkaVolterraODE {n : ℕ} (r : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (x : Fin n → ℝ) :
    stateJacobian (generalizedLotkaVolterraODE r A) τ x =
      generalizedLotkaVolterraJacobian r A x := by
  rw [stateJacobian_def]
  exact jacobianMatrix_generalizedLotkaVolterra r A x

end GeneralizedLotkaVolterra

/-! ### 2. Classic 2D Predator-Prey Lotka-Volterra Reference System -/

section LotkaVolterra2D

/-- Classic 2-species predator-prey Lotka-Volterra vector field
$G(x) = (1.1 x_0 - 0.5 x_0 x_1,\; -0.75 x_1 + 0.25 x_0 x_1)^{\mathsf{T}}$. -/
noncomputable def lotkaVolterra2D (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun k ↦ if k = 0 then (11 / 10 : ℝ) * x 0 - (1 / 2 : ℝ) * x 0 * x 1
    else -(3 / 4 : ℝ) * x 1 + (1 / 4 : ℝ) * x 0 * x 1

theorem lotkaVolterra2D_def (x : Fin 2 → ℝ) :
    lotkaVolterra2D x =
      fun k ↦ if k = 0 then (11 / 10 : ℝ) * x 0 - (1 / 2 : ℝ) * x 0 * x 1
        else -(3 / 4 : ℝ) * x 1 + (1 / 4 : ℝ) * x 0 * x 1 := rfl

@[simp, grind =] theorem lotkaVolterra2D_zero (x : Fin 2 → ℝ) :
    lotkaVolterra2D x 0 = (11 / 10 : ℝ) * x 0 - (1 / 2 : ℝ) * x 0 * x 1 := rfl

@[simp, grind =] theorem lotkaVolterra2D_one (x : Fin 2 → ℝ) :
    lotkaVolterra2D x 1 = -(3 / 4 : ℝ) * x 1 + (1 / 4 : ℝ) * x 0 * x 1 := rfl

/-- Autonomous 2D predator-prey Lotka-Volterra ODE right-hand side `(τ, x) ↦ lotkaVolterra2D x`.
-/
noncomputable def lotkaVolterraODE (p : ℝ × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
  lotkaVolterra2D p.2

theorem lotkaVolterraODE_def (p : ℝ × (Fin 2 → ℝ)) :
    lotkaVolterraODE p = lotkaVolterra2D p.2 := rfl

@[simp, grind =] theorem lotkaVolterraODE_apply (p : ℝ × (Fin 2 → ℝ)) :
    lotkaVolterraODE p = lotkaVolterra2D p.2 := rfl

/-- Intrinsic growth rate vector $r = (1.1, -0.75)^{\mathsf{T}}$ of the 2D reference system. -/
noncomputable def lotkaVolterra2DRate : Fin 2 → ℝ :=
  ![11 / 10, -3 / 4]

theorem lotkaVolterra2DRate_def :
    lotkaVolterra2DRate = ![11 / 10, -3 / 4] := rfl

@[simp, grind =] theorem lotkaVolterra2DRate_zero :
    lotkaVolterra2DRate 0 = 11 / 10 := rfl

@[simp, grind =] theorem lotkaVolterra2DRate_one :
    lotkaVolterra2DRate 1 = -3 / 4 := rfl

/-- Interaction matrix $A = \begin{pmatrix} 0 & -0.5 \\ 0.25 & 0 \end{pmatrix}$ of the 2D
reference system. -/
noncomputable def lotkaVolterra2DInteraction : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 1 => -1 / 2
    | 1, 0 => 1 / 4
    | _, _ => 0

theorem lotkaVolterra2DInteraction_def :
    lotkaVolterra2DInteraction =
      Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 1 => -1 / 2
        | 1, 0 => 1 / 4
        | _, _ => 0 := rfl

@[simp, grind =] theorem lotkaVolterra2DInteraction_zero_zero :
    lotkaVolterra2DInteraction 0 0 = 0 := rfl

@[simp, grind =] theorem lotkaVolterra2DInteraction_zero_one :
    lotkaVolterra2DInteraction 0 1 = -1 / 2 := rfl

@[simp, grind =] theorem lotkaVolterra2DInteraction_one_zero :
    lotkaVolterra2DInteraction 1 0 = 1 / 4 := rfl

@[simp, grind =] theorem lotkaVolterra2DInteraction_one_one :
    lotkaVolterra2DInteraction 1 1 = 0 := rfl

/-- The classic 2D predator-prey system is the $n = 2$ specialization of
`generalizedLotkaVolterra`. -/
theorem lotkaVolterra2D_eq_generalizedLotkaVolterra :
    lotkaVolterra2D =
      generalizedLotkaVolterra lotkaVolterra2DRate lotkaVolterra2DInteraction := by
  ext x k
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Autonomous ODE version of `lotkaVolterra2D_eq_generalizedLotkaVolterra`. -/
theorem lotkaVolterraODE_eq_generalizedLotkaVolterraODE :
    lotkaVolterraODE =
      generalizedLotkaVolterraODE lotkaVolterra2DRate lotkaVolterra2DInteraction := by
  ext p k
  rw [lotkaVolterraODE_apply, generalizedLotkaVolterraODE_apply,
    lotkaVolterra2D_eq_generalizedLotkaVolterra]

/-- Analytical Jacobian matrix `dGdx` of the 2D predator-prey system:
$\begin{pmatrix} 1.1 - 0.5 x_1 & -0.5 x_0 \\ 0.25 x_1 & -0.75 + 0.25 x_0 \end{pmatrix}$. -/
noncomputable def lotkaVolterra2DJacobian (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => (11 / 10 : ℝ) - (1 / 2 : ℝ) * x 1
    | 0, 1 => -(1 / 2 : ℝ) * x 0
    | 1, 0 => (1 / 4 : ℝ) * x 1
    | _, _ => -(3 / 4 : ℝ) + (1 / 4 : ℝ) * x 0

theorem lotkaVolterra2DJacobian_def (x : Fin 2 → ℝ) :
    lotkaVolterra2DJacobian x =
      Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => (11 / 10 : ℝ) - (1 / 2 : ℝ) * x 1
        | 0, 1 => -(1 / 2 : ℝ) * x 0
        | 1, 0 => (1 / 4 : ℝ) * x 1
        | _, _ => -(3 / 4 : ℝ) + (1 / 4 : ℝ) * x 0 := rfl

@[simp, grind =] theorem lotkaVolterra2DJacobian_zero_zero (x : Fin 2 → ℝ) :
    lotkaVolterra2DJacobian x 0 0 = (11 / 10 : ℝ) - (1 / 2 : ℝ) * x 1 := rfl

@[simp, grind =] theorem lotkaVolterra2DJacobian_zero_one (x : Fin 2 → ℝ) :
    lotkaVolterra2DJacobian x 0 1 = -(1 / 2 : ℝ) * x 0 := rfl

@[simp, grind =] theorem lotkaVolterra2DJacobian_one_zero (x : Fin 2 → ℝ) :
    lotkaVolterra2DJacobian x 1 0 = (1 / 4 : ℝ) * x 1 := rfl

@[simp, grind =] theorem lotkaVolterra2DJacobian_one_one (x : Fin 2 → ℝ) :
    lotkaVolterra2DJacobian x 1 1 = -(3 / 4 : ℝ) + (1 / 4 : ℝ) * x 0 := rfl

/-- Identification of `lotkaVolterra2DJacobian x` with the specialized `n`-species Jacobian
`generalizedLotkaVolterraJacobian`. -/
theorem lotkaVolterra2DJacobian_eq_generalizedLotkaVolterraJacobian (x : Fin 2 → ℝ) :
    lotkaVolterra2DJacobian x =
      generalizedLotkaVolterraJacobian lotkaVolterra2DRate lotkaVolterra2DInteraction x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Real analyticity (`ContDiff ℝ ⊤`) of `lotkaVolterra2D`. -/
theorem contDiff_lotkaVolterra2D : ContDiff ℝ (⊤ : ℕ∞ω) lotkaVolterra2D := by
  rw [lotkaVolterra2D_eq_generalizedLotkaVolterra]
  exact contDiff_generalizedLotkaVolterra _ _

/-- Real analyticity (`ContDiff ℝ ⊤`) of `lotkaVolterraODE`. -/
theorem contDiff_lotkaVolterraODE : ContDiff ℝ (⊤ : ℕ∞ω) lotkaVolterraODE := by
  rw [lotkaVolterraODE_eq_generalizedLotkaVolterraODE]
  exact contDiff_generalizedLotkaVolterraODE _ _

/-- $C^1$ regularity of `lotkaVolterraODE`. -/
theorem contDiff_one_lotkaVolterraODE : ContDiff ℝ 1 lotkaVolterraODE :=
  contDiff_lotkaVolterraODE.of_le le_top

/-- Coordinate Jacobian matrix of `lotkaVolterra2D` equals `lotkaVolterra2DJacobian`. -/
theorem jacobianMatrix_lotkaVolterra2D (x : Fin 2 → ℝ) :
    NumericalAnalysis.jacobianMatrix lotkaVolterra2D x = lotkaVolterra2DJacobian x := by
  rw [lotkaVolterra2D_eq_generalizedLotkaVolterra, jacobianMatrix_generalizedLotkaVolterra,
    lotkaVolterra2DJacobian_eq_generalizedLotkaVolterraJacobian]

/-- Spatial Jacobian `stateJacobian` of `lotkaVolterraODE` equals `lotkaVolterra2DJacobian`. -/
theorem stateJacobian_lotkaVolterraODE (τ : ℝ) (x : Fin 2 → ℝ) :
    stateJacobian lotkaVolterraODE τ x = lotkaVolterra2DJacobian x := by
  rw [stateJacobian_def]
  exact jacobianMatrix_lotkaVolterra2D x

/-- Implicit Euler residual Jacobian `eulerResidualJacobian` (`dFdx`) for `lotkaVolterraODE` at
target time `1` and `m` uniform steps. -/
theorem eulerResidualJacobian_lotkaVolterraODE {m : ℕ} (i : Fin m) (x : Fin 2 → ℝ) :
    eulerResidualJacobian lotkaVolterraODE (uniformStepSize 1 m) i x =
      1 - (1 / (m : ℝ)) • lotkaVolterra2DJacobian x := by
  rw [eulerResidualJacobian_def, stateJacobian_lotkaVolterraODE, uniformStepSize_def]

/-- Exact weighted predator-prey cancellation identity eliminating the quadratic interaction term
$x_0 x_1$: $G(x)_0 + 2 G(x)_1 = 1.1 x_0 - 1.5 x_1$. -/
theorem lotkaVolterra2D_zero_add_two_mul_one (x : Fin 2 → ℝ) :
    lotkaVolterra2D x 0 + 2 * lotkaVolterra2D x 1 =
      (11 / 10 : ℝ) * x 0 - (3 / 2 : ℝ) * x 1 := by
  simp only [lotkaVolterra2D_zero, lotkaVolterra2D_one]
  ring

end LotkaVolterra2D

/-! ### 3. Benchmark Setup, Residual Jacobian Bounds, and Picard Root Existence -/

section BenchmarkAndPicard

/-- Reference step count $\check{m} = 1000$. -/
def lotkaVolterraSteps : ℕ := 1000

theorem lotkaVolterraSteps_def : lotkaVolterraSteps = 1000 := rfl

/-- Reference target integration time $\check{t} = 1$. -/
def lotkaVolterraTargetTime : ℝ := 1

theorem lotkaVolterraTargetTime_def : lotkaVolterraTargetTime = 1 := rfl

/-- Reference unit initial population vector $x_0 = (1, 1)^{\mathsf{T}}$. -/
noncomputable def lotkaVolterraInit : Fin 2 → ℝ :=
  ![1, 1]

theorem lotkaVolterraInit_def : lotkaVolterraInit = ![1, 1] := rfl

@[simp, grind =] theorem lotkaVolterraInit_zero : lotkaVolterraInit 0 = 1 := rfl

@[simp, grind =] theorem lotkaVolterraInit_one : lotkaVolterraInit 1 = 1 := rfl

/-- Unparameterized 1,000-step implicit Euler trajectory of the 2D Lotka-Volterra reference
system starting at `lotkaVolterraInit` on $[0, 1]$. -/
noncomputable def lotkaVolterraTrajectory : Fin (lotkaVolterraSteps + 1) → (Fin 2 → ℝ) :=
  compositeState
    (implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime (m := lotkaVolterraSteps))
    lotkaVolterraInit

theorem lotkaVolterraTrajectory_def :
    lotkaVolterraTrajectory =
      compositeState
        (implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime (m := lotkaVolterraSteps))
        lotkaVolterraInit := rfl

private lemma abs_coord_le_of_norm_le {y : Fin 2 → ℝ} {R : ℝ} (hy : ‖y‖ ≤ R) (k : Fin 2) :
    |y k| ≤ R := by
  simpa [Real.norm_eq_abs] using (norm_le_pi_norm y k).trans hy

private lemma uniformStepSize_lotkaVolterra_eq :
    uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps = 1 / 1000 := by
  rw [uniformStepSize_def, lotkaVolterraTargetTime_def, lotkaVolterraSteps_def]
  norm_num

private lemma eulerResidual_lotkaVolterra_apply (i : Fin lotkaVolterraSteps)
    (y p : Fin 2 → ℝ) (k : Fin 2) :
    eulerResidual lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i y p k =
      y k - p k - (1 / 1000 : ℝ) * lotkaVolterra2D y k := by
  rw [eulerResidual_apply, lotkaVolterraODE_apply, uniformStepSize_lotkaVolterra_eq]

private lemma eulerResidualJacobian_lotkaVolterra_eq (i : Fin lotkaVolterraSteps)
    (y : Fin 2 → ℝ) :
    eulerResidualJacobian lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i y =
      1 - (1 / 1000 : ℝ) • lotkaVolterra2DJacobian y := by
  rw [lotkaVolterraTargetTime_def, eulerResidualJacobian_lotkaVolterraODE, lotkaVolterraSteps_def]
  norm_num

private lemma matrix_fin_two_inv_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det ≠ 0) :
    M⁻¹ = (M.det)⁻¹ • Matrix.of fun i j : Fin 2 ↦
      match i.1, j.1 with
      | 0, 0 => M 1 1
      | 0, 1 => -M 0 1
      | 1, 0 => -M 1 0
      | _, _ => M 0 0 := by
  refine Matrix.inv_eq_right_inv ?_
  have hInvMul : M.det * (M.det)⁻¹ = 1 := mul_inv_cancel₀ hdet
  have hDet : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, smul_eq_mul, mul_neg, Fin.reduceEq, ↓reduceIte]
  · trans (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M.det)⁻¹
    · ring
    · rw [← hDet, hInvMul]
  · ring
  · ring
  · trans (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M.det)⁻¹
    · ring
    · rw [← hDet, hInvMul]

private lemma eulerResidualJacobian_lotkaVolterra_entry_bounds (i : Fin lotkaVolterraSteps)
    {y : Fin 2 → ℝ} (hy : ‖y‖ ≤ 30) :
    let J := eulerResidualJacobian lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i y
    |J 0 0| ≤ 11 / 10 ∧ |J 0 1| ≤ 1 / 10 ∧ |J 1 0| ≤ 1 / 10 ∧ |J 1 1| ≤ 11 / 10 := by
  have hy0 : |y 0| ≤ 30 := abs_coord_le_of_norm_le hy 0
  have hy1 : |y 1| ≤ 30 := abs_coord_le_of_norm_le hy 1
  obtain ⟨h0l, h0u⟩ := abs_le.mp hy0
  obtain ⟨h1l, h1u⟩ := abs_le.mp hy1
  rw [eulerResidualJacobian_lotkaVolterra_eq]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    Matrix.smul_apply, smul_eq_mul,
    lotkaVolterra2DJacobian_zero_zero, lotkaVolterra2DJacobian_zero_one,
    lotkaVolterra2DJacobian_one_zero, lotkaVolterra2DJacobian_one_one]
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- On the ball `‖y‖ ≤ 30`, every 1,000-step Lotka-Volterra residual Jacobian has determinant
strictly greater than `9 / 10`. -/
theorem eulerResidualJacobian_lotkaVolterra_det_gt (i : Fin lotkaVolterraSteps)
    {y : Fin 2 → ℝ} (hy : ‖y‖ ≤ 30) :
    (9 / 10 : ℝ) < (eulerResidualJacobian lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i y).det := by
  have hy0 : |y 0| ≤ 30 := abs_coord_le_of_norm_le hy 0
  have hy1 : |y 1| ≤ 30 := abs_coord_le_of_norm_le hy 1
  obtain ⟨h0l, h0u⟩ := abs_le.mp hy0
  obtain ⟨h1l, h1u⟩ := abs_le.mp hy1
  rw [eulerResidualJacobian_lotkaVolterra_eq, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    Matrix.smul_apply, smul_eq_mul,
    lotkaVolterra2DJacobian_zero_zero, lotkaVolterra2DJacobian_zero_one,
    lotkaVolterra2DJacobian_one_zero, lotkaVolterra2DJacobian_one_one]
  nlinarith

/-- On the ball `‖y‖ ≤ 30`, every 1,000-step Lotka-Volterra residual Jacobian is a unit matrix. -/
theorem isUnit_eulerResidualJacobian_lotkaVolterra_of_norm_le (i : Fin lotkaVolterraSteps)
    {y : Fin 2 → ℝ} (hy : ‖y‖ ≤ 30) :
    IsUnit (eulerResidualJacobian lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i y) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  linarith [eulerResidualJacobian_lotkaVolterra_det_gt i hy]

/-- Explicit $\ell_\infty$ inverse operator-norm bound `‖J⁻¹ *ᵥ v‖ ≤ 2 * ‖v‖` for every `y`
with `‖y‖ ≤ 30`. -/
theorem norm_inv_eulerResidualJacobian_mulVec_le (i : Fin lotkaVolterraSteps)
    {y : Fin 2 → ℝ} (hy : ‖y‖ ≤ 30) (v : Fin 2 → ℝ) :
    ‖(eulerResidualJacobian lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i y)⁻¹ *ᵥ v‖ ≤
      2 * ‖v‖ := by
  let J := eulerResidualJacobian lotkaVolterraODE
    (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i y
  have hDetGt : (9 / 10 : ℝ) < J.det := eulerResidualJacobian_lotkaVolterra_det_gt i hy
  have hDetPos : 0 < J.det := by linarith
  have hInv : J⁻¹ = (J.det)⁻¹ • Matrix.of fun a b : Fin 2 ↦
      match a.1, b.1 with
      | 0, 0 => J 1 1
      | 0, 1 => -J 0 1
      | 1, 0 => -J 1 0
      | _, _ => J 0 0 := matrix_fin_two_inv_eq hDetPos.ne'
  obtain ⟨hJ00, hJ01, hJ10, hJ11⟩ := eulerResidualJacobian_lotkaVolterra_entry_bounds i hy
  have hv0 : |v 0| ≤ ‖v‖ := abs_coord_le_of_norm_le le_rfl 0
  have hv1 : |v 1| ≤ ‖v‖ := abs_coord_le_of_norm_le le_rfl 1
  have hvnn : 0 ≤ ‖v‖ := norm_nonneg v
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
  rw [Real.norm_eq_abs, hInv, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hDetPos), inv_mul_le_iff₀ hDetPos]
  fin_cases k
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Fin.val_zero, Fin.val_one]
    have hSum : |J 1 1 * v 0 + -J 0 1 * v 1| ≤ J.det * (2 * ‖v‖) := by
      calc |J 1 1 * v 0 + -J 0 1 * v 1|
          ≤ |J 1 1 * v 0| + |-J 0 1 * v 1| := abs_add_le _ _
        _ = |J 1 1| * |v 0| + |J 0 1| * |v 1| := by rw [abs_mul, abs_mul, abs_neg]
        _ ≤ (11 / 10 : ℝ) * ‖v‖ + (1 / 10 : ℝ) * ‖v‖ := by
            exact add_le_add (mul_le_mul hJ11 hv0 (abs_nonneg _) (by positivity))
              (mul_le_mul hJ01 hv1 (abs_nonneg _) (by positivity))
        _ = (6 / 5 : ℝ) * ‖v‖ := by ring
        _ ≤ J.det * (2 * ‖v‖) := by nlinarith
    exact hSum
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Fin.val_zero, Fin.val_one]
    have hSum : |-J 1 0 * v 0 + J 0 0 * v 1| ≤ J.det * (2 * ‖v‖) := by
      calc |-J 1 0 * v 0 + J 0 0 * v 1|
          ≤ |-J 1 0 * v 0| + |J 0 0 * v 1| := abs_add_le _ _
        _ = |J 1 0| * |v 0| + |J 0 0| * |v 1| := by rw [abs_mul, abs_mul, abs_neg]
        _ ≤ (1 / 10 : ℝ) * ‖v‖ + (11 / 10 : ℝ) * ‖v‖ := by
            exact add_le_add (mul_le_mul hJ10 hv0 (abs_nonneg _) (by positivity))
              (mul_le_mul hJ00 hv1 (abs_nonneg _) (by positivity))
        _ = (6 / 5 : ℝ) * ‖v‖ := by ring
        _ ≤ J.det * (2 * ‖v‖) := by nlinarith
    exact hSum

/-- Sup-norm growth bound `‖lotkaVolterra2D y‖ ≤ 500` on `‖y‖ ≤ 30`. -/
theorem norm_lotkaVolterra2D_le_of_norm_le {y : Fin 2 → ℝ} (hy : ‖y‖ ≤ 30) :
    ‖lotkaVolterra2D y‖ ≤ 500 := by
  have hy0 : |y 0| ≤ 30 := abs_coord_le_of_norm_le hy 0
  have hy1 : |y 1| ≤ 30 := abs_coord_le_of_norm_le hy 1
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
  rw [Real.norm_eq_abs]
  fin_cases k
  · change |lotkaVolterra2D y 0| ≤ 500
    rw [lotkaVolterra2D_zero]
    calc |(11 / 10 : ℝ) * y 0 - (1 / 2 : ℝ) * y 0 * y 1|
        ≤ |(11 / 10 : ℝ) * y 0| + |(1 / 2 : ℝ) * y 0 * y 1| := abs_sub _ _
      _ = (11 / 10 : ℝ) * |y 0| + (1 / 2 : ℝ) * |y 0| * |y 1| := by
          simp only [abs_mul]; norm_num
      _ ≤ (11 / 10 : ℝ) * 30 + (1 / 2 : ℝ) * 30 * 30 := by
          nlinarith [abs_nonneg (y 0), abs_nonneg (y 1)]
      _ ≤ 500 := by norm_num
  · change |lotkaVolterra2D y 1| ≤ 500
    rw [lotkaVolterra2D_one]
    calc |-(3 / 4 : ℝ) * y 1 + (1 / 4 : ℝ) * y 0 * y 1|
        ≤ |-(3 / 4 : ℝ) * y 1| + |(1 / 4 : ℝ) * y 0 * y 1| := abs_add_le _ _
      _ = (3 / 4 : ℝ) * |y 1| + (1 / 4 : ℝ) * |y 0| * |y 1| := by
          simp only [abs_mul, abs_neg]; norm_num
      _ ≤ (3 / 4 : ℝ) * 30 + (1 / 4 : ℝ) * 30 * 30 := by
          nlinarith [abs_nonneg (y 0), abs_nonneg (y 1)]
      _ ≤ 500 := by norm_num

/-- Sup-norm Lipschitz bound `‖lotkaVolterra2D y₁ - lotkaVolterra2D y₂‖ ≤ 100 * ‖y₁ - y₂‖` on
`‖y₁‖ ≤ 30`, `‖y₂‖ ≤ 30`. -/
theorem norm_lotkaVolterra2D_sub_le_of_norm_le {y₁ y₂ : Fin 2 → ℝ} (hy₁ : ‖y₁‖ ≤ 30)
    (hy₂ : ‖y₂‖ ≤ 30) :
    ‖lotkaVolterra2D y₁ - lotkaVolterra2D y₂‖ ≤ 100 * ‖y₁ - y₂‖ := by
  have hy₂0 : |y₂ 0| ≤ 30 := abs_coord_le_of_norm_le hy₂ 0
  have hy₁1 : |y₁ 1| ≤ 30 := abs_coord_le_of_norm_le hy₁ 1
  have hd0 : |y₁ 0 - y₂ 0| ≤ ‖y₁ - y₂‖ := by
    simpa [Pi.sub_apply] using abs_coord_le_of_norm_le (y := y₁ - y₂) le_rfl 0
  have hd1 : |y₁ 1 - y₂ 1| ≤ ‖y₁ - y₂‖ := by
    simpa [Pi.sub_apply] using abs_coord_le_of_norm_le (y := y₁ - y₂) le_rfl 1
  have hprod : |y₁ 0 * y₁ 1 - y₂ 0 * y₂ 1| ≤ 60 * ‖y₁ - y₂‖ := by
    have hsplit : y₁ 0 * y₁ 1 - y₂ 0 * y₂ 1 =
        (y₁ 0 - y₂ 0) * y₁ 1 + y₂ 0 * (y₁ 1 - y₂ 1) := by ring
    rw [hsplit]
    calc |(y₁ 0 - y₂ 0) * y₁ 1 + y₂ 0 * (y₁ 1 - y₂ 1)|
        ≤ |(y₁ 0 - y₂ 0) * y₁ 1| + |y₂ 0 * (y₁ 1 - y₂ 1)| := abs_add_le _ _
      _ = |y₁ 0 - y₂ 0| * |y₁ 1| + |y₂ 0| * |y₁ 1 - y₂ 1| := by rw [abs_mul, abs_mul]
      _ ≤ ‖y₁ - y₂‖ * 30 + 30 * ‖y₁ - y₂‖ := by
          exact add_le_add (mul_le_mul hd0 hy₁1 (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul hy₂0 hd1 (abs_nonneg _) (by positivity))
      _ = 60 * ‖y₁ - y₂‖ := by ring
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
  rw [Real.norm_eq_abs, Pi.sub_apply]
  fin_cases k
  · change |lotkaVolterra2D y₁ 0 - lotkaVolterra2D y₂ 0| ≤ 100 * ‖y₁ - y₂‖
    have hEq : lotkaVolterra2D y₁ 0 - lotkaVolterra2D y₂ 0 =
        (11 / 10 : ℝ) * (y₁ 0 - y₂ 0) - (1 / 2 : ℝ) * (y₁ 0 * y₁ 1 - y₂ 0 * y₂ 1) := by
      simp only [lotkaVolterra2D_zero]; ring
    rw [hEq]
    calc |(11 / 10 : ℝ) * (y₁ 0 - y₂ 0) - (1 / 2 : ℝ) * (y₁ 0 * y₁ 1 - y₂ 0 * y₂ 1)|
        ≤ |(11 / 10 : ℝ) * (y₁ 0 - y₂ 0)| + |(1 / 2 : ℝ) * (y₁ 0 * y₁ 1 - y₂ 0 * y₂ 1)| :=
          abs_sub _ _
      _ = (11 / 10 : ℝ) * |y₁ 0 - y₂ 0| + (1 / 2 : ℝ) * |y₁ 0 * y₁ 1 - y₂ 0 * y₂ 1| := by
          simp only [abs_mul]; norm_num
      _ ≤ (11 / 10 : ℝ) * ‖y₁ - y₂‖ + (1 / 2 : ℝ) * (60 * ‖y₁ - y₂‖) := by
          nlinarith
      _ ≤ 100 * ‖y₁ - y₂‖ := by linarith [norm_nonneg (y₁ - y₂)]
  · change |lotkaVolterra2D y₁ 1 - lotkaVolterra2D y₂ 1| ≤ 100 * ‖y₁ - y₂‖
    have hEq : lotkaVolterra2D y₁ 1 - lotkaVolterra2D y₂ 1 =
        -(3 / 4 : ℝ) * (y₁ 1 - y₂ 1) + (1 / 4 : ℝ) * (y₁ 0 * y₁ 1 - y₂ 0 * y₂ 1) := by
      simp only [lotkaVolterra2D_one]; ring
    rw [hEq]
    calc |-(3 / 4 : ℝ) * (y₁ 1 - y₂ 1) + (1 / 4 : ℝ) * (y₁ 0 * y₁ 1 - y₂ 0 * y₂ 1)|
        ≤ |-(3 / 4 : ℝ) * (y₁ 1 - y₂ 1)| + |(1 / 4 : ℝ) * (y₁ 0 * y₁ 1 - y₂ 0 * y₂ 1)| :=
          abs_add_le _ _
      _ = (3 / 4 : ℝ) * |y₁ 1 - y₂ 1| + (1 / 4 : ℝ) * |y₁ 0 * y₁ 1 - y₂ 0 * y₂ 1| := by
          simp only [abs_mul, abs_neg]; norm_num
      _ ≤ (3 / 4 : ℝ) * ‖y₁ - y₂‖ + (1 / 4 : ℝ) * (60 * ‖y₁ - y₂‖) := by
          nlinarith
      _ ≤ 100 * ‖y₁ - y₂‖ := by linarith [norm_nonneg (y₁ - y₂)]

/-- Reverse triangle inequality lower bound for `eulerForwardMap` on `‖y₁‖ ≤ 30`, `‖y₂‖ ≤ 30`:
`(9 / 10) * ‖y₁ - y₂‖ ≤ ‖eulerForwardMap ... y₁ - eulerForwardMap ... y₂‖`. -/
theorem norm_eulerForwardMap_sub_ge (i : Fin lotkaVolterraSteps) {y₁ y₂ : Fin 2 → ℝ}
    (hy₁ : ‖y₁‖ ≤ 30) (hy₂ : ‖y₂‖ ≤ 30) :
    (9 / 10 : ℝ) * ‖y₁ - y₂‖ ≤
      ‖eulerForwardMap lotkaVolterraODE
        (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i y₁ -
       eulerForwardMap lotkaVolterraODE
        (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i y₂‖ := by
  have hDiff : eulerForwardMap lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i y₁ -
      eulerForwardMap lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i y₂ =
      (y₁ - y₂) - (1 / 1000 : ℝ) • (lotkaVolterra2D y₁ - lotkaVolterra2D y₂) := by
    rw [eulerForwardMap_def, eulerForwardMap_def, lotkaVolterraODE_apply, lotkaVolterraODE_apply,
      uniformStepSize_lotkaVolterra_eq, smul_sub]
    abel
  have hSmul : ‖(1 / 1000 : ℝ) • (lotkaVolterra2D y₁ - lotkaVolterra2D y₂)‖ ≤
      (1 / 10 : ℝ) * ‖y₁ - y₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [norm_lotkaVolterra2D_sub_le_of_norm_le hy₁ hy₂]
  have hTri : ‖y₁ - y₂‖ ≤
      ‖(y₁ - y₂) - (1 / 1000 : ℝ) • (lotkaVolterra2D y₁ - lotkaVolterra2D y₂)‖ +
        ‖(1 / 1000 : ℝ) • (lotkaVolterra2D y₁ - lotkaVolterra2D y₂)‖ :=
    norm_le_norm_sub_add _ _
  rw [hDiff]
  linarith

/-- Unconditional single-step Picard fixed-point existence on `Metric.closedBall p 1` for every
`p` with `‖p‖ ≤ 28`, yielding a root `yStar` of `eulerResidual` with `‖p - yStar‖ ≤ 1 / 2`. -/
theorem exists_eulerResidual_root_of_norm_le (i : Fin lotkaVolterraSteps) {p : Fin 2 → ℝ}
    (hp : ‖p‖ ≤ 28) :
    ∃ yStar ∈ Metric.closedBall p 1,
      eulerResidual lotkaVolterraODE
        (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i yStar p = 0 ∧
      ‖p - yStar‖ ≤ 1 / 2 := by
  let Ψ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ p + (1 / 1000 : ℝ) • lotkaVolterra2D y
  have hBallNorm : ∀ y ∈ Metric.closedBall p 1, ‖y‖ ≤ 30 := fun y hy ↦ by
    have hDist : ‖y - p‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    calc ‖y‖ = ‖p + (y - p)‖ := by abel_nf
      _ ≤ ‖p‖ + ‖y - p‖ := norm_add_le _ _
      _ ≤ 28 + 1 := add_le_add hp hDist
      _ ≤ 30 := by norm_num
  have hMaps : Set.MapsTo Ψ (Metric.closedBall p 1) (Metric.closedBall p 1) := fun y hy ↦ by
    have hyNorm : ‖y‖ ≤ 30 := hBallNorm y hy
    have hStep : ‖Ψ y - p‖ ≤ 1 / 2 := by
      have hSub : Ψ y - p = (1 / 1000 : ℝ) • lotkaVolterra2D y := by simp [Ψ]
      rw [hSub, norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith [norm_lotkaVolterra2D_le_of_norm_le hyNorm]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hStep.trans (by norm_num)
  have hLip : LipschitzWith (1 / 10 : ℝ≥0) (hMaps.restrict Ψ _ _) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    have hy₁ : ‖(y₁ : Fin 2 → ℝ)‖ ≤ 30 := hBallNorm y₁.1 y₁.2
    have hy₂ : ‖(y₂ : Fin 2 → ℝ)‖ ≤ 30 := hBallNorm y₂.1 y₂.2
    have hSub : Ψ y₁ - Ψ y₂ =
        (1 / 1000 : ℝ) • (lotkaVolterra2D y₁ - lotkaVolterra2D y₂) := by
      simp only [Ψ]
      rw [smul_sub]
      abel
    calc dist (hMaps.restrict Ψ _ _ y₁) (hMaps.restrict Ψ _ _ y₂)
        = ‖Ψ y₁ - Ψ y₂‖ := rfl
      _ = (1 / 1000 : ℝ) * ‖lotkaVolterra2D y₁ - lotkaVolterra2D y₂‖ := by
          rw [hSub, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 / 1000 : ℝ) * (100 * ‖(y₁ : Fin 2 → ℝ) - y₂‖) :=
          mul_le_mul_of_nonneg_left (norm_lotkaVolterra2D_sub_le_of_norm_le hy₁ hy₂)
            (by positivity)
      _ = ((1 / 10 : ℝ≥0) : ℝ) * dist y₁ y₂ := by
          rw [Subtype.dist_eq, dist_eq_norm]
          norm_num
          ring
  have hContr : ContractingWith (1 / 10 : ℝ≥0) (hMaps.restrict Ψ _ _) :=
    ⟨by norm_num, hLip⟩
  obtain ⟨yStar, hyMem, hFixed, -, -⟩ := hContr.exists_fixedPoint'
    (Metric.isClosed_closedBall.isComplete) hMaps (Metric.mem_closedBall_self zero_le_one)
    (edist_ne_top p (Ψ p))
  have hFixedEq : p + (1 / 1000 : ℝ) • lotkaVolterra2D yStar = yStar := hFixed
  have hSubStar : yStar - p = (1 / 1000 : ℝ) • lotkaVolterra2D yStar :=
    sub_eq_iff_eq_add'.mpr hFixedEq.symm
  have hRes : eulerResidual lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i yStar p = 0 := by
    rw [eulerResidual_def, lotkaVolterraODE_apply, uniformStepSize_lotkaVolterra_eq,
      hSubStar, sub_self]
  have hHalf : ‖p - yStar‖ ≤ 1 / 2 := by
    have hSub : p - yStar = -((1 / 1000 : ℝ) • lotkaVolterra2D yStar) := by
      rw [← neg_sub, hSubStar]
    rw [hSub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [norm_lotkaVolterra2D_le_of_norm_le (hBallNorm yStar hyMem)]
  exact ⟨yStar, hyMem, hRes, hHalf⟩

end BenchmarkAndPicard

/-! ### 4. Quadratic Inner-Newton Convergence and Continuity of `implicitEulerStep` -/

section InnerNewtonConvergence

/-- Exact algebraic residual identity for the quadratic Lotka-Volterra inner Newton step around any
step root `yStar`. -/
theorem eulerResidualJacobian_mulVec_sub_eulerResidual_lotkaVolterra
    (i : Fin lotkaVolterraSteps) {p yStar : Fin 2 → ℝ}
    (hRoot : eulerResidual lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i yStar p = 0)
    (y : Fin 2 → ℝ) :
    eulerResidualJacobian lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i y *ᵥ (y - yStar) -
      eulerResidual lotkaVolterraODE
        (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i y p =
      (1 / 1000 : ℝ) •
        ![(1 / 2 : ℝ) * (y 0 - yStar 0) * (y 1 - yStar 1),
          -(1 / 4 : ℝ) * (y 0 - yStar 0) * (y 1 - yStar 1)] := by
  have hp0 : p 0 = yStar 0 - (1 / 1000 : ℝ) * lotkaVolterra2D yStar 0 := by
    have h0 := congr_fun hRoot 0
    rw [eulerResidual_lotkaVolterra_apply, Pi.zero_apply] at h0
    linarith
  have hp1 : p 1 = yStar 1 - (1 / 1000 : ℝ) * lotkaVolterra2D yStar 1 := by
    have h1 := congr_fun hRoot 1
    rw [eulerResidual_lotkaVolterra_apply, Pi.zero_apply] at h1
    linarith
  ext k
  rw [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.sub_apply,
    eulerResidual_lotkaVolterra_apply, eulerResidualJacobian_lotkaVolterra_eq]
  fin_cases k
  · simp [hp0]
    ring
  · simp [hp1]
    ring

/-- Single-step quadratic inner-Newton error bound
`‖innerNewtonStep ... p y - yStar‖ ≤ (1 / 1000) * ‖y - yStar‖ ^ 2` for `‖p‖ ≤ 28`,
`yStar ∈ closedBall p 1`, and `y ∈ closedBall yStar 1`. -/
theorem norm_innerNewtonStep_sub_le (i : Fin lotkaVolterraSteps) {p yStar y : Fin 2 → ℝ}
    (hp : ‖p‖ ≤ 28)
    (hRoot : eulerResidual lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i yStar p = 0)
    (hyStar : yStar ∈ Metric.closedBall p 1) (hy : y ∈ Metric.closedBall yStar 1) :
    ‖innerNewtonStep lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i p y - yStar‖ ≤
      (1 / 1000 : ℝ) * ‖y - yStar‖ ^ 2 := by
  have hyStarDist : ‖yStar - p‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hyStar
  have hyDist : ‖y - yStar‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hyNorm : ‖y‖ ≤ 30 := by
    calc ‖y‖ = ‖p + (yStar - p) + (y - yStar)‖ := by abel_nf
      _ ≤ ‖p + (yStar - p)‖ + ‖y - yStar‖ := norm_add_le _ _
      _ ≤ (‖p‖ + ‖yStar - p‖) + ‖y - yStar‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (28 + 1) + 1 := by linarith
      _ = 30 := by norm_num
  have hDet : IsUnit (eulerResidualJacobian lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i y).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_eulerResidualJacobian_lotkaVolterra_of_norm_le i hyNorm)
  let J := eulerResidualJacobian lotkaVolterraODE
    (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i y
  let F := eulerResidual lotkaVolterraODE
    (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i y p
  have hCancel : J⁻¹ *ᵥ (J *ᵥ (y - yStar)) = y - yStar := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDet, Matrix.one_mulVec]
  have hStep : innerNewtonStep lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i p y - yStar =
      J⁻¹ *ᵥ (J *ᵥ (y - yStar) - F) := by
    rw [innerNewtonStep_eq_sub, Matrix.mulVec_sub, hCancel]
    abel
  have hQuad : ‖![(1 / 2 : ℝ) * (y 0 - yStar 0) * (y 1 - yStar 1),
      -(1 / 4 : ℝ) * (y 0 - yStar 0) * (y 1 - yStar 1)]‖ ≤
      (1 / 2 : ℝ) * ‖y - yStar‖ ^ 2 := by
    have hd0 : |y 0 - yStar 0| ≤ ‖y - yStar‖ := by
      simpa [Pi.sub_apply] using abs_coord_le_of_norm_le (y := y - yStar) le_rfl 0
    have hd1 : |y 1 - yStar 1| ≤ ‖y - yStar‖ := by
      simpa [Pi.sub_apply] using abs_coord_le_of_norm_le (y := y - yStar) le_rfl 1
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
    rw [Real.norm_eq_abs]
    fin_cases k
    · change |(1 / 2 : ℝ) * (y 0 - yStar 0) * (y 1 - yStar 1)| ≤ (1 / 2 : ℝ) * ‖y - yStar‖ ^ 2
      rw [abs_mul, abs_mul]
      calc |(1 / 2 : ℝ)| * |y 0 - yStar 0| * |y 1 - yStar 1|
          = (1 / 2 : ℝ) * |y 0 - yStar 0| * |y 1 - yStar 1| := by norm_num
        _ ≤ (1 / 2 : ℝ) * ‖y - yStar‖ * ‖y - yStar‖ := by
            nlinarith [abs_nonneg (y 0 - yStar 0), abs_nonneg (y 1 - yStar 1)]
        _ = (1 / 2 : ℝ) * ‖y - yStar‖ ^ 2 := by ring
    · change |-(1 / 4 : ℝ) * (y 0 - yStar 0) * (y 1 - yStar 1)| ≤ (1 / 2 : ℝ) * ‖y - yStar‖ ^ 2
      rw [abs_mul, abs_mul, abs_neg]
      calc |(1 / 4 : ℝ)| * |y 0 - yStar 0| * |y 1 - yStar 1|
          = (1 / 4 : ℝ) * |y 0 - yStar 0| * |y 1 - yStar 1| := by norm_num
        _ ≤ (1 / 2 : ℝ) * ‖y - yStar‖ * ‖y - yStar‖ := by
            nlinarith [abs_nonneg (y 0 - yStar 0), abs_nonneg (y 1 - yStar 1)]
        _ = (1 / 2 : ℝ) * ‖y - yStar‖ ^ 2 := by ring
  rw [hStep, eulerResidualJacobian_mulVec_sub_eulerResidual_lotkaVolterra i hRoot y]
  calc ‖J⁻¹ *ᵥ ((1 / 1000 : ℝ) • ![(1 / 2 : ℝ) * (y 0 - yStar 0) * (y 1 - yStar 1),
          -(1 / 4 : ℝ) * (y 0 - yStar 0) * (y 1 - yStar 1)])‖
      ≤ 2 * ‖(1 / 1000 : ℝ) • ![(1 / 2 : ℝ) * (y 0 - yStar 0) * (y 1 - yStar 1),
          -(1 / 4 : ℝ) * (y 0 - yStar 0) * (y 1 - yStar 1)]‖ :=
        norm_inv_eulerResidualJacobian_mulVec_le i hyNorm _
    _ = (2 / 1000 : ℝ) * ‖![(1 / 2 : ℝ) * (y 0 - yStar 0) * (y 1 - yStar 1),
          -(1 / 4 : ℝ) * (y 0 - yStar 0) * (y 1 - yStar 1)]‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
    _ ≤ (2 / 1000 : ℝ) * ((1 / 2 : ℝ) * ‖y - yStar‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left hQuad (by positivity)
    _ = (1 / 1000 : ℝ) * ‖y - yStar‖ ^ 2 := by ring

/-- Geometric decay bound `‖innerNewtonIter ... p q - yStar‖ ≤ (1 / 1000) ^ q * (1 / 2)` for
every `q : ℕ` when `‖p‖ ≤ 28`, `yStar ∈ closedBall p 1`, and `‖p - yStar‖ ≤ 1 / 2`. -/
theorem norm_innerNewtonIter_sub_le (i : Fin lotkaVolterraSteps) {p yStar : Fin 2 → ℝ}
    (hp : ‖p‖ ≤ 28)
    (hRoot : eulerResidual lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i yStar p = 0)
    (hyStar : yStar ∈ Metric.closedBall p 1) (hHalf : ‖p - yStar‖ ≤ 1 / 2) (q : ℕ) :
    ‖innerNewtonIter lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i p q - yStar‖ ≤
      (1 / 1000 : ℝ) ^ q * (1 / 2) := by
  induction q with
  | zero => simpa [innerNewtonIter_zero] using hHalf
  | succ q ih =>
    have hPowLeOne : (1 / 1000 : ℝ) ^ q * (1 / 2) ≤ 1 := by
      have hPow : (1 / 1000 : ℝ) ^ q ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith
    have hInBall : innerNewtonIter lotkaVolterraODE
        (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i p q ∈
        Metric.closedBall yStar 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using ih.trans hPowLeOne
    have hStep := norm_innerNewtonStep_sub_le i hp hRoot hyStar hInBall
    have hDistLeOne : ‖innerNewtonIter lotkaVolterraODE
        (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i p q - yStar‖ ≤ 1 :=
      ih.trans hPowLeOne
    have hSq : ‖innerNewtonIter lotkaVolterraODE
        (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i p q - yStar‖ ^ 2 ≤
        ‖innerNewtonIter lotkaVolterraODE
          (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i p q - yStar‖ := by
      nlinarith [norm_nonneg (innerNewtonIter lotkaVolterraODE
        (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i p q - yStar)]
    rw [innerNewtonIter_succ]
    calc ‖innerNewtonStep lotkaVolterraODE
          (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i p
          (innerNewtonIter lotkaVolterraODE
            (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i p q) - yStar‖
        ≤ (1 / 1000 : ℝ) * ‖innerNewtonIter lotkaVolterraODE
            (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i p q - yStar‖ ^ 2 :=
          hStep
      _ ≤ (1 / 1000 : ℝ) * ‖innerNewtonIter lotkaVolterraODE
            (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i p q - yStar‖ :=
          mul_le_mul_of_nonneg_left hSq (by positivity)
      _ ≤ (1 / 1000 : ℝ) * ((1 / 1000 : ℝ) ^ q * (1 / 2)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (1 / 1000 : ℝ) ^ (q + 1) * (1 / 2) := by rw [pow_succ']; ring

/-- Unconditional convergence of the inner Newton iterates `innerNewtonIter` to `yStar` whenever
`‖p‖ ≤ 28`. -/
theorem tendsto_innerNewtonIter_lotkaVolterra (i : Fin lotkaVolterraSteps) {p yStar : Fin 2 → ℝ}
    (hp : ‖p‖ ≤ 28)
    (hRoot : eulerResidual lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i yStar p = 0)
    (hyStar : yStar ∈ Metric.closedBall p 1) (hHalf : ‖p - yStar‖ ≤ 1 / 2) :
    Tendsto (innerNewtonIter lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i p) atTop (𝓝 yStar) := by
  have hLim : Tendsto (fun q : ℕ ↦ (1 / 1000 : ℝ) ^ q * (1 / 2)) atTop (𝓝 (0 * (1 / 2))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).mul_const (1 / 2)
  rw [zero_mul] at hLim
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  exact squeeze_zero (fun q ↦ norm_nonneg _)
    (norm_innerNewtonIter_sub_le i hp hRoot hyStar hHalf) hLim

/-- For every `p` with `‖p‖ ≤ 28`, `implicitEulerStep` solves `eulerResidual ... = 0` and stays
within distance `1 / 2` of `p`. -/
theorem eulerResidual_implicitEulerStep_lotkaVolterra (i : Fin lotkaVolterraSteps)
    {p : Fin 2 → ℝ} (hp : ‖p‖ ≤ 28) :
    eulerResidual lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i
      (implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime
        (m := lotkaVolterraSteps) i p) p = 0 ∧
      ‖implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime
        (m := lotkaVolterraSteps) i p - p‖ ≤ 1 / 2 := by
  obtain ⟨yStar, hyStar, hRoot, hHalf⟩ := exists_eulerResidual_root_of_norm_le i hp
  have hEq : implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime
      (m := lotkaVolterraSteps) i p = yStar :=
    implicitEulerStep_eq_of_tendsto (tendsto_innerNewtonIter_lotkaVolterra i hp hRoot hyStar hHalf)
  rw [hEq, norm_sub_rev]
  exact ⟨hRoot, hHalf⟩

/-- On the ball `‖p‖ ≤ 28`, `implicitEulerStep` has norm at most `29`. -/
theorem norm_implicitEulerStep_lotkaVolterra_le (i : Fin lotkaVolterraSteps)
    {p : Fin 2 → ℝ} (hp : ‖p‖ ≤ 28) :
    ‖implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime
      (m := lotkaVolterraSteps) i p‖ ≤ 29 := by
  have hStep := (eulerResidual_implicitEulerStep_lotkaVolterra i hp).2
  calc ‖implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime
          (m := lotkaVolterraSteps) i p‖
      = ‖p + (implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime
          (m := lotkaVolterraSteps) i p - p)‖ := by abel_nf
    _ ≤ ‖p‖ + ‖implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime
          (m := lotkaVolterraSteps) i p - p‖ := norm_add_le _ _
    _ ≤ 28 + 1 / 2 := add_le_add hp hStep
    _ ≤ 29 := by norm_num

/-- Global `10 / 9`-Lipschitz bound for `implicitEulerStep` on the ball `‖p‖ ≤ 28`. -/
theorem norm_implicitEulerStep_sub_implicitEulerStep_le (i : Fin lotkaVolterraSteps)
    {p₁ p₂ : Fin 2 → ℝ} (hp₁ : ‖p₁‖ ≤ 28) (hp₂ : ‖p₂‖ ≤ 28) :
    ‖implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime
        (m := lotkaVolterraSteps) i p₁ -
      implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime
        (m := lotkaVolterraSteps) i p₂‖ ≤
      (10 / 9 : ℝ) * ‖p₁ - p₂‖ := by
  let y₁ := implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime
    (m := lotkaVolterraSteps) i p₁
  let y₂ := implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime
    (m := lotkaVolterraSteps) i p₂
  have hy₁ : ‖y₁‖ ≤ 30 :=
    (norm_implicitEulerStep_lotkaVolterra_le i hp₁).trans (by norm_num)
  have hy₂ : ‖y₂‖ ≤ 30 :=
    (norm_implicitEulerStep_lotkaVolterra_le i hp₂).trans (by norm_num)
  have hFwd₁ : eulerForwardMap lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i y₁ = p₁ :=
    eulerResidual_eq_zero_iff_eulerForwardMap_eq.mp
      (eulerResidual_implicitEulerStep_lotkaVolterra i hp₁).1
  have hFwd₂ : eulerForwardMap lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i y₂ = p₂ :=
    eulerResidual_eq_zero_iff_eulerForwardMap_eq.mp
      (eulerResidual_implicitEulerStep_lotkaVolterra i hp₂).1
  have hGe := norm_eulerForwardMap_sub_ge i hy₁ hy₂
  rw [hFwd₁, hFwd₂] at hGe
  change ‖y₁ - y₂‖ ≤ (10 / 9 : ℝ) * ‖p₁ - p₂‖
  linarith

/-- Continuity of `implicitEulerStep` at every point `p₀` in the open ball `‖p₀‖ < 28`. -/
theorem continuousAt_implicitEulerStep_lotkaVolterra (i : Fin lotkaVolterraSteps)
    {p₀ : Fin 2 → ℝ} (hp₀ : ‖p₀‖ < 28) :
    ContinuousAt
      (implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime (m := lotkaVolterraSteps) i)
      p₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (28 - ‖p₀‖) ((9 / 10 : ℝ) * ε / 2), lt_min (sub_pos.mpr hp₀) (by positivity), ?_⟩
  intro z hz
  have hzBall : ‖z - p₀‖ < 28 - ‖p₀‖ := lt_of_lt_of_le (by simpa [dist_eq_norm] using hz)
    (min_le_left _ _)
  have hzNorm : ‖z‖ ≤ 28 := by
    calc ‖z‖ = ‖p₀ + (z - p₀)‖ := by abel_nf
      _ ≤ ‖p₀‖ + ‖z - p₀‖ := norm_add_le _ _
      _ ≤ ‖p₀‖ + (28 - ‖p₀‖) := add_le_add le_rfl hzBall.le
      _ = 28 := by ring
  have hzEps : ‖z - p₀‖ < (9 / 10 : ℝ) * ε / 2 :=
    lt_of_lt_of_le (by simpa [dist_eq_norm] using hz) (min_le_right _ _)
  have hLip := norm_implicitEulerStep_sub_implicitEulerStep_le i hzNorm hp₀.le
  rw [dist_eq_norm]
  calc ‖implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime (m := lotkaVolterraSteps) i z -
          implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime
            (m := lotkaVolterraSteps) i p₀‖
      ≤ (10 / 9 : ℝ) * ‖z - p₀‖ := hLip
    _ < (10 / 9 : ℝ) * ((9 / 10 : ℝ) * ε / 2) := by
        exact mul_lt_mul_of_pos_left hzEps (by norm_num)
    _ = ε / 2 := by ring
    _ < ε := half_lt_self hε

/-- On a neighborhood of any `p₀` with `‖p₀‖ < 28`, `implicitEulerStep` solves the exact
implicit Euler residual equation. -/
theorem eventually_eulerResidual_implicitEulerStep_lotkaVolterra (i : Fin lotkaVolterraSteps)
    {p₀ : Fin 2 → ℝ} (hp₀ : ‖p₀‖ < 28) :
    ∀ᶠ z in 𝓝 p₀, eulerResidual lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i
      (implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime
        (m := lotkaVolterraSteps) i z) z = 0 := by
  have hMem : Metric.ball p₀ (28 - ‖p₀‖) ∈ 𝓝 p₀ := Metric.ball_mem_nhds p₀ (sub_pos.mpr hp₀)
  refine Filter.eventually_of_mem hMem fun z hz ↦ ?_
  have hzDist : ‖z - p₀‖ < 28 - ‖p₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hzNorm : ‖z‖ ≤ 28 := by
    calc ‖z‖ = ‖p₀ + (z - p₀)‖ := by abel_nf
      _ ≤ ‖p₀‖ + ‖z - p₀‖ := norm_add_le _ _
      _ ≤ ‖p₀‖ + (28 - ‖p₀‖) := add_le_add le_rfl hzDist.le
      _ = 28 := by ring
  exact (eulerResidual_implicitEulerStep_lotkaVolterra i hzNorm).1

end InnerNewtonConvergence

/-! ### 5. Positive-Orthant Invariant, Exponential Bound, and Realization -/

section PositiveOrthantAndRealization

/-- Single-step preservation of the strict positive orthant and the weighted linear bound
$y_0 + 2 y_1 \le \frac{10000}{9989} (p_0 + 2 p_1)$ for `‖p‖ ≤ 28`. -/
theorem implicitEulerStep_lotkaVolterra_pos_and_weighted_bound (i : Fin lotkaVolterraSteps)
    {p : Fin 2 → ℝ} (hp : ‖p‖ ≤ 28) (hp0 : 0 < p 0) (hp1 : 0 < p 1) :
    let y := implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime
      (m := lotkaVolterraSteps) i p
    0 < y 0 ∧ 0 < y 1 ∧ y 0 + 2 * y 1 ≤ (10000 / 9989 : ℝ) * (p 0 + 2 * p 1) := by
  intro y
  have hRes := (eulerResidual_implicitEulerStep_lotkaVolterra i hp).1
  have hyNorm : ‖y‖ ≤ 29 := norm_implicitEulerStep_lotkaVolterra_le i hp
  have hy0abs : |y 0| ≤ 29 := abs_coord_le_of_norm_le hyNorm 0
  have hy1abs : |y 1| ≤ 29 := abs_coord_le_of_norm_le hyNorm 1
  obtain ⟨hy0l, hy0u⟩ := abs_le.mp hy0abs
  obtain ⟨hy1l, hy1u⟩ := abs_le.mp hy1abs
  have hEq0 : y 0 * (9989 / 10000 + (1 / 2000 : ℝ) * y 1) = p 0 := by
    have h0 := congr_fun hRes 0
    rw [eulerResidual_lotkaVolterra_apply, lotkaVolterra2D_zero, Pi.zero_apply] at h0
    change y 0 - p 0 - (1 / 1000 : ℝ) * ((11 / 10 : ℝ) * y 0 - (1 / 2 : ℝ) * y 0 * y 1) = 0 at h0
    nlinarith
  have hEq1 : y 1 * (4003 / 4000 - (1 / 4000 : ℝ) * y 0) = p 1 := by
    have h1 := congr_fun hRes 1
    rw [eulerResidual_lotkaVolterra_apply, lotkaVolterra2D_one, Pi.zero_apply] at h1
    change y 1 - p 1 - (1 / 1000 : ℝ) * (-(3 / 4 : ℝ) * y 1 + (1 / 4 : ℝ) * y 0 * y 1) = 0 at h1
    nlinarith
  have hc0 : 0 < (9989 / 10000 : ℝ) + (1 / 2000 : ℝ) * y 1 := by linarith
  have hc1 : 0 < (4003 / 4000 : ℝ) - (1 / 4000 : ℝ) * y 0 := by linarith
  have hy0 : 0 < y 0 := pos_of_mul_pos_left (hEq0.symm ▸ hp0) hc0.le
  have hy1 : 0 < y 1 := pos_of_mul_pos_left (hEq1.symm ▸ hp1) hc1.le
  have hRes0 : y 0 - p 0 - (1 / 1000 : ℝ) * lotkaVolterra2D y 0 = 0 := by
    have h0 := congr_fun hRes 0
    rw [eulerResidual_lotkaVolterra_apply, Pi.zero_apply] at h0
    exact h0
  have hRes1 : y 1 - p 1 - (1 / 1000 : ℝ) * lotkaVolterra2D y 1 = 0 := by
    have h1 := congr_fun hRes 1
    rw [eulerResidual_lotkaVolterra_apply, Pi.zero_apply] at h1
    exact h1
  have hSum : (9989 / 10000 : ℝ) * (y 0 + 2 * y 1) ≤ p 0 + 2 * p 1 := by
    have hCancel := lotkaVolterra2D_zero_add_two_mul_one y
    linarith
  have hBound : y 0 + 2 * y 1 ≤ (10000 / 9989 : ℝ) * (p 0 + 2 * p 1) := by linarith
  exact ⟨hy0, hy1, hBound⟩

private lemma ratio_pow_lt_nine {k : ℕ} (hk : k ≤ lotkaVolterraSteps) :
    (10000 / 9989 : ℝ) ^ k < 9 := by
  have hExpStep : (10000 / 9989 : ℝ) ≤ Real.exp (11 / 9989) := by
    have h := Real.add_one_le_exp (11 / 9989 : ℝ)
    linarith
  have hPowExp : (10000 / 9989 : ℝ) ^ k ≤ Real.exp ((k : ℝ) * (11 / 9989)) := by
    calc (10000 / 9989 : ℝ) ^ k ≤ (Real.exp (11 / 9989)) ^ k :=
          pow_le_pow_left₀ (by positivity) hExpStep k
      _ = Real.exp ((k : ℝ) * (11 / 9989)) := (Real.exp_nat_mul (11 / 9989) k).symm
  have hkReal : (k : ℝ) ≤ 1000 := by
    exact_mod_cast hk.trans_eq lotkaVolterraSteps_def
  have hArgLe : (k : ℝ) * (11 / 9989) ≤ 2 := by nlinarith
  have hExp2 : Real.exp ((k : ℝ) * (11 / 9989)) ≤ Real.exp 2 := Real.exp_le_exp.mpr hArgLe
  have hExp2Eq : Real.exp 2 = (Real.exp 1) ^ 2 := by
    simp [← Real.exp_nat_mul]
  have hExp1Lt : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hExp2Lt : Real.exp 2 < 9 := by
    rw [hExp2Eq]
    nlinarith [Real.exp_pos 1]
  exact hPowExp.trans_lt (hExp2.trans_lt hExp2Lt)

/-- Global trajectory invariant along all 1,001 states `k : Fin (lotkaVolterraSteps + 1)`:
both species stay strictly positive and `x_k 0 + 2 * x_k 1 ≤ 3 * (10000 / 9989) ^ k`. -/
theorem lotkaVolterraTrajectory_invariant (k : Fin (lotkaVolterraSteps + 1)) :
    0 < lotkaVolterraTrajectory k 0 ∧ 0 < lotkaVolterraTrajectory k 1 ∧
      lotkaVolterraTrajectory k 0 + 2 * lotkaVolterraTrajectory k 1 ≤
        3 * (10000 / 9989 : ℝ) ^ k.val := by
  induction k using Fin.induction with
  | zero =>
    rw [lotkaVolterraTrajectory_def, compositeState_zero]
    simp only [lotkaVolterraInit_zero, lotkaVolterraInit_one, Fin.val_zero, pow_zero, mul_one]
    norm_num
  | succ i ih =>
    rcases ih with ⟨hx0, hx1, hxBound⟩
    have hiLe : i.castSucc.val ≤ lotkaVolterraSteps := Nat.le_of_lt_succ i.castSucc.isLt
    have hSumLt : lotkaVolterraTrajectory i.castSucc 0 +
        2 * lotkaVolterraTrajectory i.castSucc 1 < 27 := by
      nlinarith [ratio_pow_lt_nine hiLe]
    have hNorm : ‖lotkaVolterraTrajectory i.castSucc‖ ≤ 28 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
      rw [Real.norm_eq_abs]
      fin_cases j
      · change |lotkaVolterraTrajectory i.castSucc 0| ≤ 28
        rw [abs_of_pos hx0]; linarith
      · change |lotkaVolterraTrajectory i.castSucc 1| ≤ 28
        rw [abs_of_pos hx1]; linarith
    have hStep := implicitEulerStep_lotkaVolterra_pos_and_weighted_bound i hNorm hx0 hx1
    have hSucc : lotkaVolterraTrajectory i.succ =
        implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime (m := lotkaVolterraSteps) i
          (lotkaVolterraTrajectory i.castSucc) := by
      rw [lotkaVolterraTrajectory_def, compositeState_succ]
    rw [hSucc]
    refine ⟨hStep.1, hStep.2.1, ?_⟩
    calc implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime (m := lotkaVolterraSteps) i
            (lotkaVolterraTrajectory i.castSucc) 0 +
          2 * implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime
            (m := lotkaVolterraSteps) i (lotkaVolterraTrajectory i.castSucc) 1
        ≤ (10000 / 9989 : ℝ) * (lotkaVolterraTrajectory i.castSucc 0 +
            2 * lotkaVolterraTrajectory i.castSucc 1) := hStep.2.2
      _ ≤ (10000 / 9989 : ℝ) * (3 * (10000 / 9989 : ℝ) ^ i.castSucc.val) :=
          mul_le_mul_of_nonneg_left hxBound (by positivity)
      _ = 3 * (10000 / 9989 : ℝ) ^ i.succ.val := by
          simp only [Fin.val_succ, Fin.val_castSucc, pow_succ']; ring

/-- Every state along `lotkaVolterraTrajectory` lies strictly inside the open ball `‖x_k‖ < 28`.
-/
theorem norm_lotkaVolterraTrajectory_lt (k : Fin (lotkaVolterraSteps + 1)) :
    ‖lotkaVolterraTrajectory k‖ < 28 := by
  obtain ⟨hx0, hx1, hxBound⟩ := lotkaVolterraTrajectory_invariant k
  have hkLe : k.val ≤ lotkaVolterraSteps := Nat.le_of_lt_succ k.isLt
  have hSumLt : lotkaVolterraTrajectory k 0 + 2 * lotkaVolterraTrajectory k 1 < 27 := by
    nlinarith [ratio_pow_lt_nine hkLe]
  have hLe27 : ‖lotkaVolterraTrajectory k‖ ≤ 27 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs]
    fin_cases j
    · change |lotkaVolterraTrajectory k 0| ≤ 27
      rw [abs_of_pos hx0]; linarith
    · change |lotkaVolterraTrajectory k 1| ≤ 27
      rw [abs_of_pos hx1]; linarith
  linarith

/-- Initial state identity `lotkaVolterraTrajectory 0 = lotkaVolterraInit`. -/
theorem lotkaVolterraTrajectory_zero :
    lotkaVolterraTrajectory 0 = lotkaVolterraInit := by
  rw [lotkaVolterraTrajectory_def, compositeState_zero]

/-- Final state identity equating `lotkaVolterraTrajectory (Fin.last lotkaVolterraSteps)` with
`implicitEuler lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraSteps lotkaVolterraInit`. -/
theorem lotkaVolterraTrajectory_last :
    lotkaVolterraTrajectory (Fin.last lotkaVolterraSteps) =
      implicitEuler lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraSteps
        lotkaVolterraInit := by
  rw [lotkaVolterraTrajectory_def, implicitEuler_def, compositeProgram_def]

/-- Strict positivity of both prey and predator populations along all 1,001 states of
`lotkaVolterraTrajectory`. -/
theorem lotkaVolterraTrajectory_pos (k : Fin (lotkaVolterraSteps + 1)) :
    0 < lotkaVolterraTrajectory k 0 ∧ 0 < lotkaVolterraTrajectory k 1 :=
  ⟨(lotkaVolterraTrajectory_invariant k).1, (lotkaVolterraTrajectory_invariant k).2.1⟩

/-- `lotkaVolterraTrajectory` is an exact 1,000-step implicit Euler trajectory of
`lotkaVolterraODE` on `[0, 1]`. -/
theorem isImplicitEulerTrajectory_lotkaVolterra :
    IsImplicitEulerTrajectory lotkaVolterraODE lotkaVolterraTargetTime
      lotkaVolterraTrajectory := by
  rw [isImplicitEulerTrajectory_iff]
  intro i
  have hNorm : ‖lotkaVolterraTrajectory i.castSucc‖ ≤ 28 :=
    (norm_lotkaVolterraTrajectory_lt i.castSucc).le
  have hSucc : lotkaVolterraTrajectory i.succ =
      implicitEulerStep lotkaVolterraODE lotkaVolterraTargetTime (m := lotkaVolterraSteps) i
        (lotkaVolterraTrajectory i.castSucc) := by
    rw [lotkaVolterraTrajectory_def, compositeState_succ]
  rw [hSucc]
  exact (eulerResidual_implicitEulerStep_lotkaVolterra i hNorm).1

/-- Invertibility (`IsUnit`) of the implicit Euler residual Jacobian at every step of
`lotkaVolterraTrajectory`. -/
theorem isUnit_eulerResidualJacobian_lotkaVolterra (i : Fin lotkaVolterraSteps) :
    IsUnit (eulerResidualJacobian lotkaVolterraODE
      (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i
      (lotkaVolterraTrajectory i.succ)) :=
  isUnit_eulerResidualJacobian_lotkaVolterra_of_norm_le i
    ((norm_lotkaVolterraTrajectory_lt i.succ).le.trans (by norm_num))

/-- The unparameterized 1,000-step map `implicitEuler lotkaVolterraODE 1 1000` is a local implicit
Euler realization around `lotkaVolterraTrajectory`. -/
theorem isLocalImplicitEulerRealization_lotkaVolterra :
    IsLocalImplicitEulerRealization lotkaVolterraODE lotkaVolterraTargetTime
      lotkaVolterraTrajectory
      (implicitEuler lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraSteps) := by
  refine isLocalImplicitEulerRealization_implicitEuler fun i ↦ ?_
  have hpLt : ‖lotkaVolterraTrajectory i.castSucc‖ < 28 :=
    norm_lotkaVolterraTrajectory_lt i.castSucc
  refine ⟨?_, continuousAt_implicitEulerStep_lotkaVolterra i hpLt,
    eventually_eulerResidual_implicitEulerStep_lotkaVolterra i hpLt⟩
  rw [lotkaVolterraTrajectory_def, compositeState_succ]

/-- The terminal integrated state at $t = 1$ from $x_0 = (1, 1)^{\mathsf{T}}$ is nonzero. -/
theorem implicitEuler_lotkaVolterra_ne_zero :
    implicitEuler lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraSteps
      lotkaVolterraInit ≠ 0 := by
  rw [← lotkaVolterraTrajectory_last]
  intro hZero
  have hPos := (lotkaVolterraTrajectory_pos (Fin.last lotkaVolterraSteps)).1
  have h0 : lotkaVolterraTrajectory (Fin.last lotkaVolterraSteps) 0 = 0 := congr_fun hZero 0
  linarith

end PositiveOrthantAndRealization

end Papers.arxiv_2409_05445
