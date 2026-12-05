module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Jaulin, "Modeling and control of the
   rodwheel", arXiv:2401.08666 (v1), https://arxiv.org/abs/2401.08666. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08666.KinematicsAndLagrangian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Euler-Lagrange Equations of the Rodwheel

Under standard Lean axioms, this module formalizes the configuration mass matrix, partial
derivatives of the Lagrangian via Fréchet derivatives (`fderiv`), the Euler-Lagrange differential
operator $\mathcal{Q}(\mathbf{q}, \dot{\mathbf{q}}, \ddot{\mathbf{q}})$, its affine dependence on
accelerations $\ddot{\mathbf{q}}$, and the forced nonholonomic Euler-Lagrange equations of the
rodwheel:

1. **Configuration mass matrix**: `configMassMatrix` $\mathbf{M}_{qq}(\mathbf{q}) \in
   \mathbb{R}^{6 \times 6}$, its symmetry (`configMassMatrix_isSymm`), the exact quadratic-form
   kinetic-energy identity `kineticEnergy_eq_half_dotProduct_configMassMatrix`, and positive
   definiteness `configMassMatrix_posDef` under physical parameters away from gimbal lock.
2. **Generalized momenta and position gradients**: `generalizedMomentum`
   $\partial\mathcal{L}/\partial\dot{q}_i$ and `partialPosLagrangian`
   $\partial\mathcal{L}/\partial q_i$ defined via `fderiv ℝ`, together with their closed-form
   evaluations `generalizedMomentum_eq_mulVec` and `partialPosLagrangian_eq`, and cyclic-coordinate
   vanishing `partialPosLagrangian_cyclic_eq_zero` for $(c_1, c_2, \varphi)$.
3. **Euler-Lagrange operator and equations**: `eulerLagrangeOp`
   $\mathcal{Q}(\mathbf{q}, \dot{\mathbf{q}}, \ddot{\mathbf{q}})$, verification along twice-
   differentiable trajectories (`eulerLagrangeOp_eq_deriv_sub`), Remark 1
   proving affine dependence on $\ddot{\mathbf{q}}$ (`eulerLagrangeOp_eq_add_mulVec`), the internal
   motor torque vector `motorForce` $(0, 0, u, 0, 0, -u)^\top$, and the nonholonomic
   Euler-Lagrange equation predicate `SatisfiesEulerLagrange`.

## Main declarations

- **Configuration mass matrix**: `Papers.arxiv_2401_08666.configMassMatrix`,
  `Papers.arxiv_2401_08666.configMassMatrix_isSymm`,
  `Papers.arxiv_2401_08666.kineticEnergy_eq_half_dotProduct_configMassMatrix`,
  `Papers.arxiv_2401_08666.configMassMatrix_posDef`.
- **Lagrangian derivatives**: `Papers.arxiv_2401_08666.generalizedMomentum`,
  `Papers.arxiv_2401_08666.generalizedMomentum_eq_mulVec`,
  `Papers.arxiv_2401_08666.configMassMatrixDeriv`,
  `Papers.arxiv_2401_08666.potentialEnergyDeriv`,
  `Papers.arxiv_2401_08666.partialPosLagrangian`,
  `Papers.arxiv_2401_08666.partialPosLagrangian_eq`,
  `Papers.arxiv_2401_08666.partialPosLagrangian_cyclic_eq_zero`.
- **Euler-Lagrange operator and equations**: `Papers.arxiv_2401_08666.eulerLagrangeOp`,
  `Papers.arxiv_2401_08666.hasDerivAt_generalizedMomentum`,
  `Papers.arxiv_2401_08666.eulerLagrangeOp_eq_deriv_sub`,
  `Papers.arxiv_2401_08666.eulerLagrangeOp_eq_add_mulVec`,
  `Papers.arxiv_2401_08666.motorForce`,
  `Papers.arxiv_2401_08666.SatisfiesEulerLagrange`.

## Source correspondence

From `rodwheel.tex` (`arXiv:2401.08666v1`):
- Section 2.4: Euler-Lagrange operator
  $\mathcal{Q}(\mathbf{q},\dot{\mathbf{q}},\ddot{\mathbf{q}}) =
  \frac{d}{dt}\left(\frac{\partial\mathcal{L}}{\partial\dot{\mathbf{q}}}\right) -
  \frac{\partial\mathcal{L}}{\partial\mathbf{q}}$, affine structure in $\ddot{\mathbf{q}}$
  (Remark 1), ground reaction force $\boldsymbol{\tau}$, and motor torque
  $u \cdot (0, 0, 1, 0, 0, -1)^\top$ (`configMassMatrix`, `generalizedMomentum`,
  `partialPosLagrangian`, `eulerLagrangeOp`, `eulerLagrangeOp_eq_deriv_sub`,
  `eulerLagrangeOp_eq_add_mulVec`, `motorForce`, `SatisfiesEulerLagrange`).
-/

@[expose] public section

namespace Papers.arxiv_2401_08666

open Matrix
open scoped Matrix

/-! ### 1. Symmetric $6 \times 6$ configuration mass matrix -/

section ConfigMassMatrix

/-- Symmetric $6 \times 6$ configuration mass matrix $\mathbf{M}_{qq}(\mathbf{q})$ of the
rodwheel, satisfying $E_K(\mathbf{q}, \dot{\mathbf{q}}) = \frac{1}{2}\dot{\mathbf{q}}^\top
\mathbf{M}_{qq}(\mathbf{q})\dot{\mathbf{q}}$ for all $(\mathbf{q}, \dot{\mathbf{q}})$. -/
noncomputable def configMassMatrix (p : RodwheelParams) (q : Fin 6 → ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => p.mass + p.rodMass
    | 0, 1 => 0
    | 0, 2 => 0
    | 0, 3 => p.rodMass * p.rodLength * Real.cos (q 5) * Real.cos (q 3) * Real.cos (q 4)
    | 0, 4 => p.rodMass * p.rodLength *
        (Real.sin (q 5) * Real.cos (q 4) - Real.sin (q 3) * Real.sin (q 4) * Real.cos (q 5))
    | 0, 5 => p.rodMass * p.rodLength *
        (Real.sin (q 4) * Real.cos (q 5) - Real.sin (q 5) * Real.sin (q 3) * Real.cos (q 4))
    | 1, 0 => 0
    | 1, 1 => p.mass + p.rodMass
    | 1, 2 => 0
    | 1, 3 => p.rodMass * p.rodLength * Real.sin (q 4) * Real.cos (q 5) * Real.cos (q 3)
    | 1, 4 => p.rodMass * p.rodLength *
        (Real.sin (q 5) * Real.sin (q 4) + Real.sin (q 3) * Real.cos (q 5) * Real.cos (q 4))
    | 1, 5 => -p.rodMass * p.rodLength *
        (Real.sin (q 5) * Real.sin (q 3) * Real.sin (q 4) + Real.cos (q 5) * Real.cos (q 4))
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => p.mass * p.radius ^ 2 / 2
    | 2, 3 => 0
    | 2, 4 => -p.mass * p.radius ^ 2 / 2 * Real.sin (q 3)
    | 2, 5 => 0
    | 3, 0 => p.rodMass * p.rodLength * Real.cos (q 5) * Real.cos (q 3) * Real.cos (q 4)
    | 3, 1 => p.rodMass * p.rodLength * Real.sin (q 4) * Real.cos (q 5) * Real.cos (q 3)
    | 3, 2 => 0
    | 3, 3 => p.mass * p.radius ^ 2 * (1 / 4 + Real.sin (q 3) ^ 2) +
        p.rodMass * (p.rodLength ^ 2 * Real.cos (q 5) ^ 2 +
          (2 * p.radius * p.rodLength * Real.cos (q 5) + p.radius ^ 2) * Real.sin (q 3) ^ 2)
    | 3, 4 => p.rodMass * p.rodLength ^ 2 * Real.sin (q 5) * Real.cos (q 5) * Real.cos (q 3)
    | 3, 5 => p.rodMass * p.radius * p.rodLength * Real.sin (q 5) * Real.sin (q 3) * Real.cos (q 3)
    | 4, 0 => p.rodMass * p.rodLength *
        (Real.sin (q 5) * Real.cos (q 4) - Real.sin (q 3) * Real.sin (q 4) * Real.cos (q 5))
    | 4, 1 => p.rodMass * p.rodLength *
        (Real.sin (q 5) * Real.sin (q 4) + Real.sin (q 3) * Real.cos (q 5) * Real.cos (q 4))
    | 4, 2 => -p.mass * p.radius ^ 2 / 2 * Real.sin (q 3)
    | 4, 3 => p.rodMass * p.rodLength ^ 2 * Real.sin (q 5) * Real.cos (q 5) * Real.cos (q 3)
    | 4, 4 => p.mass * p.radius ^ 2 / 4 * Real.cos (q 3) ^ 2 +
        p.mass * p.radius ^ 2 / 2 * Real.sin (q 3) ^ 2 +
        p.rodMass * p.rodLength ^ 2 * (Real.sin (q 5) ^ 2 + Real.sin (q 3) ^ 2 * Real.cos (q 5) ^ 2)
    | 4, 5 => -p.rodMass * p.rodLength ^ 2 * Real.sin (q 3)
    | 5, 0 => p.rodMass * p.rodLength *
        (Real.sin (q 4) * Real.cos (q 5) - Real.sin (q 5) * Real.sin (q 3) * Real.cos (q 4))
    | 5, 1 => -p.rodMass * p.rodLength *
        (Real.sin (q 5) * Real.sin (q 3) * Real.sin (q 4) + Real.cos (q 5) * Real.cos (q 4))
    | 5, 2 => 0
    | 5, 3 => p.rodMass * p.radius * p.rodLength * Real.sin (q 5) * Real.sin (q 3) * Real.cos (q 3)
    | 5, 4 => -p.rodMass * p.rodLength ^ 2 * Real.sin (q 3)
    | 5, 5 => p.rodMass * p.rodLength ^ 2

/-- Definitional expansion of `configMassMatrix`. -/
theorem configMassMatrix_def (p : RodwheelParams) (q : Fin 6 → ℝ) :
    configMassMatrix p q =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => p.mass + p.rodMass
        | 0, 1 => 0
        | 0, 2 => 0
        | 0, 3 => p.rodMass * p.rodLength * Real.cos (q 5) * Real.cos (q 3) * Real.cos (q 4)
        | 0, 4 => p.rodMass * p.rodLength *
            (Real.sin (q 5) * Real.cos (q 4) - Real.sin (q 3) * Real.sin (q 4) * Real.cos (q 5))
        | 0, 5 => p.rodMass * p.rodLength *
            (Real.sin (q 4) * Real.cos (q 5) - Real.sin (q 5) * Real.sin (q 3) * Real.cos (q 4))
        | 1, 0 => 0
        | 1, 1 => p.mass + p.rodMass
        | 1, 2 => 0
        | 1, 3 => p.rodMass * p.rodLength * Real.sin (q 4) * Real.cos (q 5) * Real.cos (q 3)
        | 1, 4 => p.rodMass * p.rodLength *
            (Real.sin (q 5) * Real.sin (q 4) + Real.sin (q 3) * Real.cos (q 5) * Real.cos (q 4))
        | 1, 5 => -p.rodMass * p.rodLength *
            (Real.sin (q 5) * Real.sin (q 3) * Real.sin (q 4) + Real.cos (q 5) * Real.cos (q 4))
        | 2, 0 => 0
        | 2, 1 => 0
        | 2, 2 => p.mass * p.radius ^ 2 / 2
        | 2, 3 => 0
        | 2, 4 => -p.mass * p.radius ^ 2 / 2 * Real.sin (q 3)
        | 2, 5 => 0
        | 3, 0 => p.rodMass * p.rodLength * Real.cos (q 5) * Real.cos (q 3) * Real.cos (q 4)
        | 3, 1 => p.rodMass * p.rodLength * Real.sin (q 4) * Real.cos (q 5) * Real.cos (q 3)
        | 3, 2 => 0
        | 3, 3 => p.mass * p.radius ^ 2 * (1 / 4 + Real.sin (q 3) ^ 2) +
            p.rodMass * (p.rodLength ^ 2 * Real.cos (q 5) ^ 2 +
              (2 * p.radius * p.rodLength * Real.cos (q 5) + p.radius ^ 2) * Real.sin (q 3) ^ 2)
        | 3, 4 => p.rodMass * p.rodLength ^ 2 * Real.sin (q 5) * Real.cos (q 5) * Real.cos (q 3)
        | 3, 5 =>
            p.rodMass * p.radius * p.rodLength * Real.sin (q 5) * Real.sin (q 3) * Real.cos (q 3)
        | 4, 0 => p.rodMass * p.rodLength *
            (Real.sin (q 5) * Real.cos (q 4) - Real.sin (q 3) * Real.sin (q 4) * Real.cos (q 5))
        | 4, 1 => p.rodMass * p.rodLength *
            (Real.sin (q 5) * Real.sin (q 4) + Real.sin (q 3) * Real.cos (q 5) * Real.cos (q 4))
        | 4, 2 => -p.mass * p.radius ^ 2 / 2 * Real.sin (q 3)
        | 4, 3 => p.rodMass * p.rodLength ^ 2 * Real.sin (q 5) * Real.cos (q 5) * Real.cos (q 3)
        | 4, 4 => p.mass * p.radius ^ 2 / 4 * Real.cos (q 3) ^ 2 +
            p.mass * p.radius ^ 2 / 2 * Real.sin (q 3) ^ 2 +
            p.rodMass * p.rodLength ^ 2 *
              (Real.sin (q 5) ^ 2 + Real.sin (q 3) ^ 2 * Real.cos (q 5) ^ 2)
        | 4, 5 => -p.rodMass * p.rodLength ^ 2 * Real.sin (q 3)
        | 5, 0 => p.rodMass * p.rodLength *
            (Real.sin (q 4) * Real.cos (q 5) - Real.sin (q 5) * Real.sin (q 3) * Real.cos (q 4))
        | 5, 1 => -p.rodMass * p.rodLength *
            (Real.sin (q 5) * Real.sin (q 3) * Real.sin (q 4) + Real.cos (q 5) * Real.cos (q 4))
        | 5, 2 => 0
        | 5, 3 =>
            p.rodMass * p.radius * p.rodLength * Real.sin (q 5) * Real.sin (q 3) * Real.cos (q 3)
        | 5, 4 => -p.rodMass * p.rodLength ^ 2 * Real.sin (q 3)
        | 5, 5 => p.rodMass * p.rodLength ^ 2 := rfl

@[simp, grind =]
theorem configMassMatrix_apply (p : RodwheelParams) (q : Fin 6 → ℝ) (i j : Fin 6) :
    configMassMatrix p q i j = match i, j with
      | 0, 0 => p.mass + p.rodMass
      | 0, 1 => 0
      | 0, 2 => 0
      | 0, 3 => p.rodMass * p.rodLength * Real.cos (q 5) * Real.cos (q 3) * Real.cos (q 4)
      | 0, 4 => p.rodMass * p.rodLength *
          (Real.sin (q 5) * Real.cos (q 4) - Real.sin (q 3) * Real.sin (q 4) * Real.cos (q 5))
      | 0, 5 => p.rodMass * p.rodLength *
          (Real.sin (q 4) * Real.cos (q 5) - Real.sin (q 5) * Real.sin (q 3) * Real.cos (q 4))
      | 1, 0 => 0
      | 1, 1 => p.mass + p.rodMass
      | 1, 2 => 0
      | 1, 3 => p.rodMass * p.rodLength * Real.sin (q 4) * Real.cos (q 5) * Real.cos (q 3)
      | 1, 4 => p.rodMass * p.rodLength *
          (Real.sin (q 5) * Real.sin (q 4) + Real.sin (q 3) * Real.cos (q 5) * Real.cos (q 4))
      | 1, 5 => -p.rodMass * p.rodLength *
          (Real.sin (q 5) * Real.sin (q 3) * Real.sin (q 4) + Real.cos (q 5) * Real.cos (q 4))
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => p.mass * p.radius ^ 2 / 2
      | 2, 3 => 0
      | 2, 4 => -p.mass * p.radius ^ 2 / 2 * Real.sin (q 3)
      | 2, 5 => 0
      | 3, 0 => p.rodMass * p.rodLength * Real.cos (q 5) * Real.cos (q 3) * Real.cos (q 4)
      | 3, 1 => p.rodMass * p.rodLength * Real.sin (q 4) * Real.cos (q 5) * Real.cos (q 3)
      | 3, 2 => 0
      | 3, 3 => p.mass * p.radius ^ 2 * (1 / 4 + Real.sin (q 3) ^ 2) +
          p.rodMass * (p.rodLength ^ 2 * Real.cos (q 5) ^ 2 +
            (2 * p.radius * p.rodLength * Real.cos (q 5) + p.radius ^ 2) * Real.sin (q 3) ^ 2)
      | 3, 4 => p.rodMass * p.rodLength ^ 2 * Real.sin (q 5) * Real.cos (q 5) * Real.cos (q 3)
      | 3, 5 =>
          p.rodMass * p.radius * p.rodLength * Real.sin (q 5) * Real.sin (q 3) * Real.cos (q 3)
      | 4, 0 => p.rodMass * p.rodLength *
          (Real.sin (q 5) * Real.cos (q 4) - Real.sin (q 3) * Real.sin (q 4) * Real.cos (q 5))
      | 4, 1 => p.rodMass * p.rodLength *
          (Real.sin (q 5) * Real.sin (q 4) + Real.sin (q 3) * Real.cos (q 5) * Real.cos (q 4))
      | 4, 2 => -p.mass * p.radius ^ 2 / 2 * Real.sin (q 3)
      | 4, 3 => p.rodMass * p.rodLength ^ 2 * Real.sin (q 5) * Real.cos (q 5) * Real.cos (q 3)
      | 4, 4 => p.mass * p.radius ^ 2 / 4 * Real.cos (q 3) ^ 2 +
          p.mass * p.radius ^ 2 / 2 * Real.sin (q 3) ^ 2 +
          p.rodMass * p.rodLength ^ 2 *
            (Real.sin (q 5) ^ 2 + Real.sin (q 3) ^ 2 * Real.cos (q 5) ^ 2)
      | 4, 5 => -p.rodMass * p.rodLength ^ 2 * Real.sin (q 3)
      | 5, 0 => p.rodMass * p.rodLength *
          (Real.sin (q 4) * Real.cos (q 5) - Real.sin (q 5) * Real.sin (q 3) * Real.cos (q 4))
      | 5, 1 => -p.rodMass * p.rodLength *
          (Real.sin (q 5) * Real.sin (q 3) * Real.sin (q 4) + Real.cos (q 5) * Real.cos (q 4))
      | 5, 2 => 0
      | 5, 3 =>
          p.rodMass * p.radius * p.rodLength * Real.sin (q 5) * Real.sin (q 3) * Real.cos (q 3)
      | 5, 4 => -p.rodMass * p.rodLength ^ 2 * Real.sin (q 3)
      | 5, 5 => p.rodMass * p.rodLength ^ 2 := rfl

/-- Symmetry of the $6 \times 6$ configuration mass matrix $\mathbf{M}_{qq}(\mathbf{q})$. -/
theorem configMassMatrix_isSymm (p : RodwheelParams) (q : Fin 6 → ℝ) :
    (configMassMatrix p q).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Exact quadratic-form representation of total kinetic energy:
$E_K(\mathbf{q}, \dot{\mathbf{q}}) = \frac{1}{2}\dot{\mathbf{q}}^\top
\mathbf{M}_{qq}(\mathbf{q})\dot{\mathbf{q}}$. -/
theorem kineticEnergy_eq_half_dotProduct_configMassMatrix (p : RodwheelParams)
    (q dq : Fin 6 → ℝ) :
    kineticEnergy p q dq = (1 / 2 : ℝ) * (dq ⬝ᵥ (configMassMatrix p q *ᵥ dq)) := by
  have hL := lagrangian_eq_simplified p q dq
  rw [lagrangian_def, potentialEnergy_eq] at hL
  have hK : kineticEnergy p q dq =
      p.mass / 8 * p.radius ^ 2 * (dq 3 ^ 2 + dq 4 ^ 2 * Real.cos (q 3) ^ 2) +
        p.mass / 4 * p.radius ^ 2 * (dq 2 - dq 4 * Real.sin (q 3)) ^ 2 +
        p.mass / 2 * (p.radius ^ 2 * dq 3 ^ 2 * Real.sin (q 3) ^ 2 + dq 0 ^ 2 + dq 1 ^ 2) +
        p.rodMass / 2 *
          (p.rodLength * Real.sin (q 4) * Real.cos (q 5) * Real.cos (q 3) * dq 3 +
            p.rodLength * (Real.sin (q 5) * Real.sin (q 4) +
              Real.sin (q 3) * Real.cos (q 5) * Real.cos (q 4)) * dq 4 -
            p.rodLength * (Real.sin (q 5) * Real.sin (q 3) * Real.sin (q 4) +
              Real.cos (q 5) * Real.cos (q 4)) * dq 5 + dq 1) ^ 2 +
        p.rodMass / 2 *
          (p.rodLength * Real.cos (q 5) * Real.cos (q 3) * Real.cos (q 4) * dq 3 +
            p.rodLength * (Real.sin (q 5) * Real.cos (q 4) -
              Real.sin (q 3) * Real.sin (q 4) * Real.cos (q 5)) * dq 4 +
            p.rodLength * (Real.sin (q 4) * Real.cos (q 5) -
              Real.sin (q 5) * Real.sin (q 3) * Real.cos (q 4)) * dq 5 + dq 0) ^ 2 +
        p.rodMass / 2 *
          (p.rodLength * Real.sin (q 5) * Real.cos (q 3) * dq 5 +
            (p.rodLength * Real.sin (q 3) * Real.cos (q 5) + p.radius * Real.sin (q 3)) *
              dq 3) ^ 2 := by linarith
  rw [hK]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six, configMassMatrix_apply, Fin.isValue]
  ring_nf
  simp only [Real.sin_sq]
  ring

/-- Under physical parameters away from Euler gimbal lock (`Real.cos (q 3) ≠ 0`), the $6 \times 6$
configuration mass matrix $\mathbf{M}_{qq}(\mathbf{q})$ is symmetric positive definite. -/
theorem configMassMatrix_posDef {p : RodwheelParams} (hp : p.IsPhysical) {q : Fin 6 → ℝ}
    (hcos : Real.cos (q 3) ≠ 0) :
    (configMassMatrix p q).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨configMassMatrix_isSymm p q, fun v hv ↦ ?_⟩
  have hk := kineticEnergy_pos_of_ne_zero hp hcos hv
  rw [kineticEnergy_eq_half_dotProduct_configMassMatrix] at hk
  simp only [star_trivial] at *
  linarith

end ConfigMassMatrix

/-! ### 2. Generalized momenta and position derivatives via Fréchet differentiation -/

section LagrangianDerivatives

private noncomputable def coordProj (i : Fin 6) : (Fin 6 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private lemma hasFDerivAt_coord_fin6 (i : Fin 6) (x : Fin 6 → ℝ) :
    HasFDerivAt (fun v : Fin 6 → ℝ ↦ v i) (coordProj i) x :=
  hasFDerivAt_apply i x

private lemma hasFDerivAt_half_quadratic_symm (M : Matrix (Fin 6) (Fin 6) ℝ) (dq : Fin 6 → ℝ) :
    HasFDerivAt (fun v : Fin 6 → ℝ ↦ (1 / 2 : ℝ) * (v ⬝ᵥ (M *ᵥ v)))
      (∑ i : Fin 6, ∑ j : Fin 6,
        (1 / 2 : ℝ) • (M i j • (dq j • coordProj i + dq i • coordProj j))) dq := by
  have hterm : ∀ i j : Fin 6,
      HasFDerivAt (fun v : Fin 6 → ℝ ↦ (1 / 2 : ℝ) * (M i j * (v i * v j)))
        ((1 / 2 : ℝ) • (M i j • (dq j • coordProj i + dq i • coordProj j))) dq := by
    intro i j
    have hij := (hasFDerivAt_coord_fin6 i dq).mul (hasFDerivAt_coord_fin6 j dq)
    refine ((hij.const_mul (M i j)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext h
    simp [add_comm]
  have hsum : HasFDerivAt
      (fun v : Fin 6 → ℝ ↦ ∑ i : Fin 6, ∑ j : Fin 6, (1 / 2 : ℝ) * (M i j * (v i * v j)))
      (∑ i : Fin 6, ∑ j : Fin 6,
        (1 / 2 : ℝ) • (M i j • (dq j • coordProj i + dq i • coordProj j))) dq :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j
  have heq : (fun v : Fin 6 → ℝ ↦ ∑ i : Fin 6, ∑ j : Fin 6, (1 / 2 : ℝ) * (M i j * (v i * v j))) =
      fun v : Fin 6 → ℝ ↦ (1 / 2 : ℝ) * (v ⬝ᵥ (M *ᵥ v)) := by
    ext v
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rwa [heq] at hsum

/-- Generalized momentum $\frac{\partial \mathcal{L}}{\partial \dot{q}_i}(\mathbf{q},
\dot{\mathbf{q}})$ defined as the directional Fréchet derivative of $v \mapsto
\mathcal{L}(\mathbf{q}, v)$ at $\dot{\mathbf{q}}$ along the $i$-th standard basis vector. -/
noncomputable def generalizedMomentum (p : RodwheelParams) (q dq : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  fderiv ℝ (fun v ↦ lagrangian p q v) dq (Pi.single i 1)

/-- Definitional expansion of `generalizedMomentum`. -/
theorem generalizedMomentum_def (p : RodwheelParams) (q dq : Fin 6 → ℝ) (i : Fin 6) :
    generalizedMomentum p q dq i = fderiv ℝ (fun v ↦ lagrangian p q v) dq (Pi.single i 1) := rfl

/-- Closed-form evaluation of the generalized momentum vector:
$\frac{\partial \mathcal{L}}{\partial \dot{\mathbf{q}}}(\mathbf{q}, \dot{\mathbf{q}}) =
\mathbf{M}_{qq}(\mathbf{q})\dot{\mathbf{q}}$. -/
theorem generalizedMomentum_eq_mulVec (p : RodwheelParams) (q dq : Fin 6 → ℝ) (i : Fin 6) :
    generalizedMomentum p q dq i = (configMassMatrix p q *ᵥ dq) i := by
  have hL : (fun v ↦ lagrangian p q v) =
      fun v ↦ (1 / 2 : ℝ) * (v ⬝ᵥ (configMassMatrix p q *ᵥ v)) - potentialEnergy p q := by
    ext v
    rw [lagrangian_def, kineticEnergy_eq_half_dotProduct_configMassMatrix]
  have hdf := (hasFDerivAt_half_quadratic_symm (configMassMatrix p q) dq).sub_const
    (potentialEnergy p q)
  rw [generalizedMomentum_def, hL, hdf.fderiv]
  have hsymm := configMassMatrix_isSymm p q
  simp only [coordProj, sum_apply, smul_apply, add_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : configMassMatrix p q j i = configMassMatrix p q i j := congrFun₂ hsymm i j
  rw [hji]
  ring

/-- Partial derivative $\frac{\partial \mathbf{M}_{qq}}{\partial q_k}(\mathbf{q})$ of the
configuration mass matrix with respect to the $k$-th generalized coordinate. It vanishes for the
cyclic coordinates $k \in \{0, 1, 2\} = (c_1, c_2, \varphi)$. -/
noncomputable def configMassMatrixDeriv (p : RodwheelParams) (q : Fin 6 → ℝ) (k : Fin 6) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  match k with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => Matrix.of fun i j ↦ match i, j with
    | 0, 3 => -p.rodMass * p.rodLength * Real.cos (q 5) * Real.sin (q 3) * Real.cos (q 4)
    | 0, 4 => -p.rodMass * p.rodLength * Real.cos (q 3) * Real.sin (q 4) * Real.cos (q 5)
    | 0, 5 => -p.rodMass * p.rodLength * Real.sin (q 5) * Real.cos (q 3) * Real.cos (q 4)
    | 1, 3 => -p.rodMass * p.rodLength * Real.sin (q 4) * Real.cos (q 5) * Real.sin (q 3)
    | 1, 4 => p.rodMass * p.rodLength * Real.cos (q 3) * Real.cos (q 5) * Real.cos (q 4)
    | 1, 5 => -p.rodMass * p.rodLength * Real.sin (q 5) * Real.cos (q 3) * Real.sin (q 4)
    | 2, 4 => -p.mass * p.radius ^ 2 / 2 * Real.cos (q 3)
    | 3, 0 => -p.rodMass * p.rodLength * Real.cos (q 5) * Real.sin (q 3) * Real.cos (q 4)
    | 3, 1 => -p.rodMass * p.rodLength * Real.sin (q 4) * Real.cos (q 5) * Real.sin (q 3)
    | 3, 3 => 2 * Real.sin (q 3) * Real.cos (q 3) *
        (p.mass * p.radius ^ 2 +
          p.rodMass * (2 * p.radius * p.rodLength * Real.cos (q 5) + p.radius ^ 2))
    | 3, 4 => -p.rodMass * p.rodLength ^ 2 * Real.sin (q 5) * Real.cos (q 5) * Real.sin (q 3)
    | 3, 5 => p.rodMass * p.radius * p.rodLength * Real.sin (q 5) *
        (Real.cos (q 3) ^ 2 - Real.sin (q 3) ^ 2)
    | 4, 0 => -p.rodMass * p.rodLength * Real.cos (q 3) * Real.sin (q 4) * Real.cos (q 5)
    | 4, 1 => p.rodMass * p.rodLength * Real.cos (q 3) * Real.cos (q 5) * Real.cos (q 4)
    | 4, 2 => -p.mass * p.radius ^ 2 / 2 * Real.cos (q 3)
    | 4, 3 => -p.rodMass * p.rodLength ^ 2 * Real.sin (q 5) * Real.cos (q 5) * Real.sin (q 3)
    | 4, 4 => 2 * Real.sin (q 3) * Real.cos (q 3) *
        (p.mass * p.radius ^ 2 / 4 + p.rodMass * p.rodLength ^ 2 * Real.cos (q 5) ^ 2)
    | 4, 5 => -p.rodMass * p.rodLength ^ 2 * Real.cos (q 3)
    | 5, 0 => -p.rodMass * p.rodLength * Real.sin (q 5) * Real.cos (q 3) * Real.cos (q 4)
    | 5, 1 => -p.rodMass * p.rodLength * Real.sin (q 5) * Real.cos (q 3) * Real.sin (q 4)
    | 5, 3 => p.rodMass * p.radius * p.rodLength * Real.sin (q 5) *
        (Real.cos (q 3) ^ 2 - Real.sin (q 3) ^ 2)
    | 5, 4 => -p.rodMass * p.rodLength ^ 2 * Real.cos (q 3)
    | _, _ => 0
  | 4 => Matrix.of fun i j ↦ match i, j with
    | 0, 3 => -p.rodMass * p.rodLength * Real.cos (q 5) * Real.cos (q 3) * Real.sin (q 4)
    | 0, 4 => p.rodMass * p.rodLength *
        (-Real.sin (q 5) * Real.sin (q 4) - Real.sin (q 3) * Real.cos (q 4) * Real.cos (q 5))
    | 0, 5 => p.rodMass * p.rodLength *
        (Real.cos (q 4) * Real.cos (q 5) + Real.sin (q 5) * Real.sin (q 3) * Real.sin (q 4))
    | 1, 3 => p.rodMass * p.rodLength * Real.cos (q 4) * Real.cos (q 5) * Real.cos (q 3)
    | 1, 4 => p.rodMass * p.rodLength *
        (Real.sin (q 5) * Real.cos (q 4) - Real.sin (q 3) * Real.cos (q 5) * Real.sin (q 4))
    | 1, 5 => -p.rodMass * p.rodLength *
        (Real.sin (q 5) * Real.sin (q 3) * Real.cos (q 4) - Real.cos (q 5) * Real.sin (q 4))
    | 3, 0 => -p.rodMass * p.rodLength * Real.cos (q 5) * Real.cos (q 3) * Real.sin (q 4)
    | 3, 1 => p.rodMass * p.rodLength * Real.cos (q 4) * Real.cos (q 5) * Real.cos (q 3)
    | 4, 0 => p.rodMass * p.rodLength *
        (-Real.sin (q 5) * Real.sin (q 4) - Real.sin (q 3) * Real.cos (q 4) * Real.cos (q 5))
    | 4, 1 => p.rodMass * p.rodLength *
        (Real.sin (q 5) * Real.cos (q 4) - Real.sin (q 3) * Real.cos (q 5) * Real.sin (q 4))
    | 5, 0 => p.rodMass * p.rodLength *
        (Real.cos (q 4) * Real.cos (q 5) + Real.sin (q 5) * Real.sin (q 3) * Real.sin (q 4))
    | 5, 1 => -p.rodMass * p.rodLength *
        (Real.sin (q 5) * Real.sin (q 3) * Real.cos (q 4) - Real.cos (q 5) * Real.sin (q 4))
    | _, _ => 0
  | 5 => Matrix.of fun i j ↦ match i, j with
    | 0, 3 => -p.rodMass * p.rodLength * Real.sin (q 5) * Real.cos (q 3) * Real.cos (q 4)
    | 0, 4 => p.rodMass * p.rodLength *
        (Real.cos (q 5) * Real.cos (q 4) + Real.sin (q 3) * Real.sin (q 4) * Real.sin (q 5))
    | 0, 5 => p.rodMass * p.rodLength *
        (-Real.sin (q 4) * Real.sin (q 5) - Real.cos (q 5) * Real.sin (q 3) * Real.cos (q 4))
    | 1, 3 => -p.rodMass * p.rodLength * Real.sin (q 4) * Real.sin (q 5) * Real.cos (q 3)
    | 1, 4 => p.rodMass * p.rodLength *
        (Real.cos (q 5) * Real.sin (q 4) - Real.sin (q 3) * Real.sin (q 5) * Real.cos (q 4))
    | 1, 5 => -p.rodMass * p.rodLength *
        (Real.cos (q 5) * Real.sin (q 3) * Real.sin (q 4) - Real.sin (q 5) * Real.cos (q 4))
    | 3, 0 => -p.rodMass * p.rodLength * Real.sin (q 5) * Real.cos (q 3) * Real.cos (q 4)
    | 3, 1 => -p.rodMass * p.rodLength * Real.sin (q 4) * Real.sin (q 5) * Real.cos (q 3)
    | 3, 3 => -2 * p.rodMass * Real.sin (q 5) *
        (p.rodLength ^ 2 * Real.cos (q 5) + p.radius * p.rodLength * Real.sin (q 3) ^ 2)
    | 3, 4 => p.rodMass * p.rodLength ^ 2 *
        (Real.cos (q 5) ^ 2 - Real.sin (q 5) ^ 2) * Real.cos (q 3)
    | 3, 5 => p.rodMass * p.radius * p.rodLength * Real.cos (q 5) * Real.sin (q 3) * Real.cos (q 3)
    | 4, 0 => p.rodMass * p.rodLength *
        (Real.cos (q 5) * Real.cos (q 4) + Real.sin (q 3) * Real.sin (q 4) * Real.sin (q 5))
    | 4, 1 => p.rodMass * p.rodLength *
        (Real.cos (q 5) * Real.sin (q 4) - Real.sin (q 3) * Real.sin (q 5) * Real.cos (q 4))
    | 4, 3 => p.rodMass * p.rodLength ^ 2 *
        (Real.cos (q 5) ^ 2 - Real.sin (q 5) ^ 2) * Real.cos (q 3)
    | 4, 4 => 2 * p.rodMass * p.rodLength ^ 2 * Real.sin (q 5) * Real.cos (q 5) *
        (1 - Real.sin (q 3) ^ 2)
    | 5, 0 => p.rodMass * p.rodLength *
        (-Real.sin (q 4) * Real.sin (q 5) - Real.cos (q 5) * Real.sin (q 3) * Real.cos (q 4))
    | 5, 1 => -p.rodMass * p.rodLength *
        (Real.cos (q 5) * Real.sin (q 3) * Real.sin (q 4) - Real.sin (q 5) * Real.cos (q 4))
    | 5, 3 => p.rodMass * p.radius * p.rodLength * Real.cos (q 5) * Real.sin (q 3) * Real.cos (q 3)
    | _, _ => 0

/-- Partial derivative $\frac{\partial E_p}{\partial q_k}(\mathbf{q})$ of the potential energy
with respect to the $k$-th generalized coordinate. -/
noncomputable def potentialEnergyDeriv (p : RodwheelParams) (q : Fin 6 → ℝ) (k : Fin 6) : ℝ :=
  match k with
  | 3 => -(p.gravity * p.mass * p.radius +
      p.rodMass * (p.rodLength * Real.cos (q 5) + p.radius)) * Real.sin (q 3)
  | 5 => -p.rodMass * p.rodLength * Real.sin (q 5) * Real.cos (q 3)
  | _ => 0

/-- Definitional expansion of `configMassMatrixDeriv`. -/
theorem configMassMatrixDeriv_def (p : RodwheelParams) (q : Fin 6 → ℝ) (k : Fin 6) :
    configMassMatrixDeriv p q k =
      match k with
      | 0 => 0
      | 1 => 0
      | 2 => 0
      | 3 => Matrix.of fun i j ↦ match i, j with
        | 0, 3 => -p.rodMass * p.rodLength * Real.cos (q 5) * Real.sin (q 3) * Real.cos (q 4)
        | 0, 4 => -p.rodMass * p.rodLength * Real.cos (q 3) * Real.sin (q 4) * Real.cos (q 5)
        | 0, 5 => -p.rodMass * p.rodLength * Real.sin (q 5) * Real.cos (q 3) * Real.cos (q 4)
        | 1, 3 => -p.rodMass * p.rodLength * Real.sin (q 4) * Real.cos (q 5) * Real.sin (q 3)
        | 1, 4 => p.rodMass * p.rodLength * Real.cos (q 3) * Real.cos (q 5) * Real.cos (q 4)
        | 1, 5 => -p.rodMass * p.rodLength * Real.sin (q 5) * Real.cos (q 3) * Real.sin (q 4)
        | 2, 4 => -p.mass * p.radius ^ 2 / 2 * Real.cos (q 3)
        | 3, 0 => -p.rodMass * p.rodLength * Real.cos (q 5) * Real.sin (q 3) * Real.cos (q 4)
        | 3, 1 => -p.rodMass * p.rodLength * Real.sin (q 4) * Real.cos (q 5) * Real.sin (q 3)
        | 3, 3 => 2 * Real.sin (q 3) * Real.cos (q 3) *
            (p.mass * p.radius ^ 2 +
              p.rodMass * (2 * p.radius * p.rodLength * Real.cos (q 5) + p.radius ^ 2))
        | 3, 4 => -p.rodMass * p.rodLength ^ 2 * Real.sin (q 5) * Real.cos (q 5) * Real.sin (q 3)
        | 3, 5 => p.rodMass * p.radius * p.rodLength * Real.sin (q 5) *
            (Real.cos (q 3) ^ 2 - Real.sin (q 3) ^ 2)
        | 4, 0 => -p.rodMass * p.rodLength * Real.cos (q 3) * Real.sin (q 4) * Real.cos (q 5)
        | 4, 1 => p.rodMass * p.rodLength * Real.cos (q 3) * Real.cos (q 5) * Real.cos (q 4)
        | 4, 2 => -p.mass * p.radius ^ 2 / 2 * Real.cos (q 3)
        | 4, 3 => -p.rodMass * p.rodLength ^ 2 * Real.sin (q 5) * Real.cos (q 5) * Real.sin (q 3)
        | 4, 4 => 2 * Real.sin (q 3) * Real.cos (q 3) *
            (p.mass * p.radius ^ 2 / 4 + p.rodMass * p.rodLength ^ 2 * Real.cos (q 5) ^ 2)
        | 4, 5 => -p.rodMass * p.rodLength ^ 2 * Real.cos (q 3)
        | 5, 0 => -p.rodMass * p.rodLength * Real.sin (q 5) * Real.cos (q 3) * Real.cos (q 4)
        | 5, 1 => -p.rodMass * p.rodLength * Real.sin (q 5) * Real.cos (q 3) * Real.sin (q 4)
        | 5, 3 => p.rodMass * p.radius * p.rodLength * Real.sin (q 5) *
            (Real.cos (q 3) ^ 2 - Real.sin (q 3) ^ 2)
        | 5, 4 => -p.rodMass * p.rodLength ^ 2 * Real.cos (q 3)
        | _, _ => 0
      | 4 => Matrix.of fun i j ↦ match i, j with
        | 0, 3 => -p.rodMass * p.rodLength * Real.cos (q 5) * Real.cos (q 3) * Real.sin (q 4)
        | 0, 4 => p.rodMass * p.rodLength *
            (-Real.sin (q 5) * Real.sin (q 4) - Real.sin (q 3) * Real.cos (q 4) * Real.cos (q 5))
        | 0, 5 => p.rodMass * p.rodLength *
            (Real.cos (q 4) * Real.cos (q 5) + Real.sin (q 5) * Real.sin (q 3) * Real.sin (q 4))
        | 1, 3 => p.rodMass * p.rodLength * Real.cos (q 4) * Real.cos (q 5) * Real.cos (q 3)
        | 1, 4 => p.rodMass * p.rodLength *
            (Real.sin (q 5) * Real.cos (q 4) - Real.sin (q 3) * Real.cos (q 5) * Real.sin (q 4))
        | 1, 5 => -p.rodMass * p.rodLength *
            (Real.sin (q 5) * Real.sin (q 3) * Real.cos (q 4) - Real.cos (q 5) * Real.sin (q 4))
        | 3, 0 => -p.rodMass * p.rodLength * Real.cos (q 5) * Real.cos (q 3) * Real.sin (q 4)
        | 3, 1 => p.rodMass * p.rodLength * Real.cos (q 4) * Real.cos (q 5) * Real.cos (q 3)
        | 4, 0 => p.rodMass * p.rodLength *
            (-Real.sin (q 5) * Real.sin (q 4) - Real.sin (q 3) * Real.cos (q 4) * Real.cos (q 5))
        | 4, 1 => p.rodMass * p.rodLength *
            (Real.sin (q 5) * Real.cos (q 4) - Real.sin (q 3) * Real.cos (q 5) * Real.sin (q 4))
        | 5, 0 => p.rodMass * p.rodLength *
            (Real.cos (q 4) * Real.cos (q 5) + Real.sin (q 5) * Real.sin (q 3) * Real.sin (q 4))
        | 5, 1 => -p.rodMass * p.rodLength *
            (Real.sin (q 5) * Real.sin (q 3) * Real.cos (q 4) - Real.cos (q 5) * Real.sin (q 4))
        | _, _ => 0
      | 5 => Matrix.of fun i j ↦ match i, j with
        | 0, 3 => -p.rodMass * p.rodLength * Real.sin (q 5) * Real.cos (q 3) * Real.cos (q 4)
        | 0, 4 => p.rodMass * p.rodLength *
            (Real.cos (q 5) * Real.cos (q 4) + Real.sin (q 3) * Real.sin (q 4) * Real.sin (q 5))
        | 0, 5 => p.rodMass * p.rodLength *
            (-Real.sin (q 4) * Real.sin (q 5) - Real.cos (q 5) * Real.sin (q 3) * Real.cos (q 4))
        | 1, 3 => -p.rodMass * p.rodLength * Real.sin (q 4) * Real.sin (q 5) * Real.cos (q 3)
        | 1, 4 => p.rodMass * p.rodLength *
            (Real.cos (q 5) * Real.sin (q 4) - Real.sin (q 3) * Real.sin (q 5) * Real.cos (q 4))
        | 1, 5 => -p.rodMass * p.rodLength *
            (Real.cos (q 5) * Real.sin (q 3) * Real.sin (q 4) - Real.sin (q 5) * Real.cos (q 4))
        | 3, 0 => -p.rodMass * p.rodLength * Real.sin (q 5) * Real.cos (q 3) * Real.cos (q 4)
        | 3, 1 => -p.rodMass * p.rodLength * Real.sin (q 4) * Real.sin (q 5) * Real.cos (q 3)
        | 3, 3 => -2 * p.rodMass * Real.sin (q 5) *
            (p.rodLength ^ 2 * Real.cos (q 5) + p.radius * p.rodLength * Real.sin (q 3) ^ 2)
        | 3, 4 => p.rodMass * p.rodLength ^ 2 *
            (Real.cos (q 5) ^ 2 - Real.sin (q 5) ^ 2) * Real.cos (q 3)
        | 3, 5 => p.rodMass * p.radius * p.rodLength * Real.cos (q 5) * Real.sin (q 3) *
            Real.cos (q 3)
        | 4, 0 => p.rodMass * p.rodLength *
            (Real.cos (q 5) * Real.cos (q 4) + Real.sin (q 3) * Real.sin (q 4) * Real.sin (q 5))
        | 4, 1 => p.rodMass * p.rodLength *
            (Real.cos (q 5) * Real.sin (q 4) - Real.sin (q 3) * Real.sin (q 5) * Real.cos (q 4))
        | 4, 3 => p.rodMass * p.rodLength ^ 2 *
            (Real.cos (q 5) ^ 2 - Real.sin (q 5) ^ 2) * Real.cos (q 3)
        | 4, 4 => 2 * p.rodMass * p.rodLength ^ 2 * Real.sin (q 5) * Real.cos (q 5) *
            (1 - Real.sin (q 3) ^ 2)
        | 5, 0 => p.rodMass * p.rodLength *
            (-Real.sin (q 4) * Real.sin (q 5) - Real.cos (q 5) * Real.sin (q 3) * Real.cos (q 4))
        | 5, 1 => -p.rodMass * p.rodLength *
            (Real.cos (q 5) * Real.sin (q 3) * Real.sin (q 4) - Real.sin (q 5) * Real.cos (q 4))
        | 5, 3 => p.rodMass * p.radius * p.rodLength * Real.cos (q 5) * Real.sin (q 3) *
            Real.cos (q 3)
        | _, _ => 0 := rfl

/-- Definitional expansion of `potentialEnergyDeriv`. -/
theorem potentialEnergyDeriv_def (p : RodwheelParams) (q : Fin 6 → ℝ) (k : Fin 6) :
    potentialEnergyDeriv p q k =
      match k with
      | 3 => -(p.gravity * p.mass * p.radius +
          p.rodMass * (p.rodLength * Real.cos (q 5) + p.radius)) * Real.sin (q 3)
      | 5 => -p.rodMass * p.rodLength * Real.sin (q 5) * Real.cos (q 3)
      | _ => 0 := rfl

private lemma hasFDerivAt_sin_coord (k : Fin 6) (q : Fin 6 → ℝ) :
    HasFDerivAt (fun y : Fin 6 → ℝ ↦ Real.sin (y k))
      (Real.cos (q k) • coordProj k) q :=
  (hasFDerivAt_coord_fin6 k q).sin

private lemma hasFDerivAt_cos_coord (k : Fin 6) (q : Fin 6 → ℝ) :
    HasFDerivAt (fun y : Fin 6 → ℝ ↦ Real.cos (y k))
      ((-Real.sin (q k)) • coordProj k) q :=
  (hasFDerivAt_coord_fin6 k q).cos

private lemma hasFDerivAt_configMassMatrix_aux (p : RodwheelParams) (q : Fin 6 → ℝ) (i j : Fin 6)
    (h : ∀ j' : Fin 6,
      HasFDerivAt (fun y : Fin 6 → ℝ ↦ Real.sin (y 3)) (Real.cos (q 3) • coordProj 3) q →
      HasFDerivAt (fun y : Fin 6 → ℝ ↦ Real.cos (y 3)) ((-Real.sin (q 3)) • coordProj 3) q →
      HasFDerivAt (fun y : Fin 6 → ℝ ↦ Real.sin (y 4)) (Real.cos (q 4) • coordProj 4) q →
      HasFDerivAt (fun y : Fin 6 → ℝ ↦ Real.cos (y 4)) ((-Real.sin (q 4)) • coordProj 4) q →
      HasFDerivAt (fun y : Fin 6 → ℝ ↦ Real.sin (y 5)) (Real.cos (q 5) • coordProj 5) q →
      HasFDerivAt (fun y : Fin 6 → ℝ ↦ Real.cos (y 5)) ((-Real.sin (q 5)) • coordProj 5) q →
      HasFDerivAt (fun y : Fin 6 → ℝ ↦ configMassMatrix p y i j')
        (∑ k : Fin 6, configMassMatrixDeriv p q k i j' • coordProj k) q) :
    HasFDerivAt (fun y : Fin 6 → ℝ ↦ configMassMatrix p y i j)
      (∑ k : Fin 6, configMassMatrixDeriv p q k i j • coordProj k) q :=
  h j (hasFDerivAt_sin_coord 3 q) (hasFDerivAt_cos_coord 3 q)
    (hasFDerivAt_sin_coord 4 q) (hasFDerivAt_cos_coord 4 q)
    (hasFDerivAt_sin_coord 5 q) (hasFDerivAt_cos_coord 5 q)

private lemma hasFDerivAt_configMassMatrix_row0 (p : RodwheelParams) (q : Fin 6 → ℝ)
    (j : Fin 6) :
    HasFDerivAt (fun y : Fin 6 → ℝ ↦ configMassMatrix p y 0 j)
      (∑ k : Fin 6, configMassMatrixDeriv p q k 0 j • coordProj k) q := by
  refine hasFDerivAt_configMassMatrix_aux p q 0 j fun j' h3s h3c h4s h4c h5s h5c ↦ ?_
  fin_cases j' <;> simp only [configMassMatrix_apply, configMassMatrixDeriv, Fin.sum_univ_six,
    Fin.isValue, Matrix.zero_apply, zero_smul, add_zero, zero_add, Matrix.of_apply]
  · exact hasFDerivAt_const (𝕜 := ℝ) (p.mass + p.rodMass) q
  · exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) q
  · exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) q
  · refine ((((h5c.mul h3c).mul h4c).const_mul (p.rodMass * p.rodLength)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (by ext y; simp only [Pi.mul_apply]; ring))).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring
  · refine ((((h5s.mul h4c).sub ((h3s.mul h4s).mul h5c)).const_mul
      (p.rodMass * p.rodLength))).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring
  · refine ((((h4s.mul h5c).sub ((h5s.mul h3s).mul h4c)).const_mul
      (p.rodMass * p.rodLength))).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring

private lemma hasFDerivAt_configMassMatrix_row1 (p : RodwheelParams) (q : Fin 6 → ℝ)
    (j : Fin 6) :
    HasFDerivAt (fun y : Fin 6 → ℝ ↦ configMassMatrix p y 1 j)
      (∑ k : Fin 6, configMassMatrixDeriv p q k 1 j • coordProj k) q := by
  refine hasFDerivAt_configMassMatrix_aux p q 1 j fun j' h3s h3c h4s h4c h5s h5c ↦ ?_
  fin_cases j' <;> simp only [configMassMatrix_apply, configMassMatrixDeriv, Fin.sum_univ_six,
    Fin.isValue, Matrix.zero_apply, zero_smul, add_zero, zero_add, Matrix.of_apply]
  · exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) q
  · exact hasFDerivAt_const (𝕜 := ℝ) (p.mass + p.rodMass) q
  · exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) q
  · refine ((((h4s.mul h5c).mul h3c).const_mul (p.rodMass * p.rodLength)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (by ext y; simp only [Pi.mul_apply]; ring))).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring
  · refine (((((h5s.mul h4s).add ((h3s.mul h4c).mul h5c)).const_mul
      (p.rodMass * p.rodLength))).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq
        (by ext y; simp only [Pi.mul_apply, Pi.add_apply]; ring))).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring
  · refine ((((h5s.mul h3s).mul h4s).add (h5c.mul h4c)).const_mul
      (-p.rodMass * p.rodLength)).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring

private lemma hasFDerivAt_configMassMatrix_row2 (p : RodwheelParams) (q : Fin 6 → ℝ)
    (j : Fin 6) :
    HasFDerivAt (fun y : Fin 6 → ℝ ↦ configMassMatrix p y 2 j)
      (∑ k : Fin 6, configMassMatrixDeriv p q k 2 j • coordProj k) q := by
  have h3s := hasFDerivAt_sin_coord 3 q
  fin_cases j <;>
    simp only [configMassMatrix_apply, configMassMatrixDeriv, Fin.sum_univ_six, Fin.isValue,
      Matrix.zero_apply, zero_smul, add_zero, zero_add, Matrix.of_apply]
  all_goals
    try exact hasFDerivAt_const _ q
  refine (h3s.const_mul (-p.mass * p.radius ^ 2 / 2)).congr_fderiv ?_
  ext h; simp [Fin.isValue]; ring

private lemma hasFDerivAt_configMassMatrix_row3 (p : RodwheelParams) (q : Fin 6 → ℝ)
    (j : Fin 6) :
    HasFDerivAt (fun y : Fin 6 → ℝ ↦ configMassMatrix p y 3 j)
      (∑ k : Fin 6, configMassMatrixDeriv p q k 3 j • coordProj k) q := by
  refine hasFDerivAt_configMassMatrix_aux p q 3 j fun j' h3s h3c h4s h4c h5s h5c ↦ ?_
  fin_cases j' <;> simp only [configMassMatrix_apply, configMassMatrixDeriv, Fin.sum_univ_six,
    Fin.isValue, Matrix.zero_apply, zero_smul, add_zero, zero_add, Matrix.of_apply]
  · refine ((((h5c.mul h3c).mul h4c).const_mul (p.rodMass * p.rodLength)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (by ext y; simp only [Pi.mul_apply]; ring))).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring
  · refine ((((h4s.mul h5c).mul h3c).const_mul (p.rodMass * p.rodLength)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (by ext y; simp only [Pi.mul_apply]; ring))).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring
  · exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) q
  · have h3s2 := h3s.mul h3s
    have h5c2 := h5c.mul h5c
    have hterm1 := ((hasFDerivAt_const (1 / 4 : ℝ) q).add h3s2).const_mul (p.mass * p.radius ^ 2)
    have hterm2 := ((h5c2.const_mul (p.rodLength ^ 2)).add
      (((h5c.const_mul (2 * p.radius * p.rodLength)).add
        (hasFDerivAt_const (p.radius ^ 2) q)).mul h3s2)).const_mul p.rodMass
    refine (((hterm1.add hterm2).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq
        (by ext y; simp only [Pi.mul_apply, Pi.add_apply]; ring))).congr_fderiv ?_)
    ext h; simp [Fin.isValue]; ring
  · refine ((((h5s.mul h5c).mul h3c).const_mul (p.rodMass * p.rodLength ^ 2)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (by ext y; simp only [Pi.mul_apply]; ring))).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring
  · refine (((h5s.const_mul (p.rodMass * p.radius * p.rodLength)).mul h3s).mul h3c).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring

private lemma hasFDerivAt_configMassMatrix_row4 (p : RodwheelParams) (q : Fin 6 → ℝ)
    (j : Fin 6) :
    HasFDerivAt (fun y : Fin 6 → ℝ ↦ configMassMatrix p y 4 j)
      (∑ k : Fin 6, configMassMatrixDeriv p q k 4 j • coordProj k) q := by
  refine hasFDerivAt_configMassMatrix_aux p q 4 j fun j' h3s h3c h4s h4c h5s h5c ↦ ?_
  fin_cases j' <;> simp only [configMassMatrix_apply, configMassMatrixDeriv, Fin.sum_univ_six,
    Fin.isValue, Matrix.zero_apply, zero_smul, add_zero, zero_add, Matrix.of_apply]
  · refine ((((h5s.mul h4c).sub ((h3s.mul h4s).mul h5c)).const_mul
      (p.rodMass * p.rodLength))).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring
  · refine (((((h5s.mul h4s).add ((h3s.mul h4c).mul h5c)).const_mul
      (p.rodMass * p.rodLength))).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq
        (by ext y; simp only [Pi.mul_apply, Pi.add_apply]; ring))).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring
  · refine (h3s.const_mul (-p.mass * p.radius ^ 2 / 2)).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring
  · refine ((((h5s.mul h5c).mul h3c).const_mul (p.rodMass * p.rodLength ^ 2)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (by ext y; simp only [Pi.mul_apply]; ring))).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring
  · have h3c2 := h3c.mul h3c
    have h3s2 := h3s.mul h3s
    have h5s2 := h5s.mul h5s
    have h5c2 := h5c.mul h5c
    have ht1 := h3c2.const_mul (p.mass * p.radius ^ 2 / 4)
    have ht2 := h3s2.const_mul (p.mass * p.radius ^ 2 / 2)
    have ht3 := (h5s2.add (h3s2.mul h5c2)).const_mul (p.rodMass * p.rodLength ^ 2)
    refine (((ht1.add ht2).add ht3).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq
        (by ext y; simp only [Pi.mul_apply, Pi.add_apply]; ring))).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring
  · refine (h3s.const_mul (-p.rodMass * p.rodLength ^ 2)).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring

private lemma hasFDerivAt_configMassMatrix_row5 (p : RodwheelParams) (q : Fin 6 → ℝ)
    (j : Fin 6) :
    HasFDerivAt (fun y : Fin 6 → ℝ ↦ configMassMatrix p y 5 j)
      (∑ k : Fin 6, configMassMatrixDeriv p q k 5 j • coordProj k) q := by
  have h3s := hasFDerivAt_sin_coord 3 q
  have h3c := hasFDerivAt_cos_coord 3 q
  have h4s := hasFDerivAt_sin_coord 4 q
  have h4c := hasFDerivAt_cos_coord 4 q
  have h5s := hasFDerivAt_sin_coord 5 q
  have h5c := hasFDerivAt_cos_coord 5 q
  fin_cases j <;>
    simp only [configMassMatrix_apply, configMassMatrixDeriv, Fin.sum_univ_six, Fin.isValue,
      Matrix.zero_apply, zero_smul, add_zero, zero_add, Matrix.of_apply]
  all_goals
    try exact hasFDerivAt_const _ q
  · refine ((((h4s.mul h5c).sub ((h5s.mul h3s).mul h4c)).const_mul
      (p.rodMass * p.rodLength))).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring
  · refine ((((h5s.mul h3s).mul h4s).add (h5c.mul h4c)).const_mul
      (-p.rodMass * p.rodLength)).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring
  · refine (((h5s.const_mul (p.rodMass * p.radius * p.rodLength)).mul h3s).mul h3c).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring
  · refine (h3s.const_mul (-p.rodMass * p.rodLength ^ 2)).congr_fderiv ?_
    ext h; simp [Fin.isValue]; ring

private lemma hasFDerivAt_configMassMatrix_entry (p : RodwheelParams) (q : Fin 6 → ℝ)
    (i j : Fin 6) :
    HasFDerivAt (fun y : Fin 6 → ℝ ↦ configMassMatrix p y i j)
      (∑ k : Fin 6, configMassMatrixDeriv p q k i j • coordProj k) q := by
  fin_cases i
  · exact hasFDerivAt_configMassMatrix_row0 p q j
  · exact hasFDerivAt_configMassMatrix_row1 p q j
  · exact hasFDerivAt_configMassMatrix_row2 p q j
  · exact hasFDerivAt_configMassMatrix_row3 p q j
  · exact hasFDerivAt_configMassMatrix_row4 p q j
  · exact hasFDerivAt_configMassMatrix_row5 p q j

private lemma hasFDerivAt_potentialEnergy (p : RodwheelParams) (q : Fin 6 → ℝ) :
    HasFDerivAt (fun y : Fin 6 → ℝ ↦ potentialEnergy p y)
      (∑ k : Fin 6, potentialEnergyDeriv p q k • coordProj k) q := by
  have h3c := hasFDerivAt_cos_coord 3 q
  have h5c := hasFDerivAt_cos_coord 5 q
  have hEq : (fun y : Fin 6 → ℝ ↦ potentialEnergy p y) =
      (fun y ↦ p.gravity * p.mass * p.radius * Real.cos (y 3)) +
        fun y ↦ p.rodMass * (p.rodLength * Real.cos (y 5) + p.radius) * Real.cos (y 3) := by
    ext y; rw [Pi.add_apply]; exact potentialEnergy_eq p y
  rw [hEq]
  have ht1 := h3c.const_mul (p.gravity * p.mass * p.radius)
  have ht2 := (((h5c.const_mul p.rodLength).add (hasFDerivAt_const p.radius q)).const_mul
    p.rodMass).mul h3c
  refine (ht1.add ht2).congr_fderiv ?_
  ext h
  simp [potentialEnergyDeriv, Fin.sum_univ_six, Fin.isValue]
  ring

/-- Partial derivative $\frac{\partial \mathcal{L}}{\partial q_i}(\mathbf{q}, \dot{\mathbf{q}})$
defined as the directional Fréchet derivative of $y \mapsto \mathcal{L}(y, \dot{\mathbf{q}})$ at
$\mathbf{q}$ along the $i$-th standard basis vector. -/
noncomputable def partialPosLagrangian (p : RodwheelParams) (q dq : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  fderiv ℝ (fun y ↦ lagrangian p y dq) q (Pi.single i 1)

/-- Definitional expansion of `partialPosLagrangian`. -/
theorem partialPosLagrangian_def (p : RodwheelParams) (q dq : Fin 6 → ℝ) (i : Fin 6) :
    partialPosLagrangian p q dq i = fderiv ℝ (fun y ↦ lagrangian p y dq) q (Pi.single i 1) := rfl

/-- Closed-form evaluation of $\frac{\partial \mathcal{L}}{\partial q_i}(\mathbf{q},
\dot{\mathbf{q}})$ in terms of `configMassMatrixDeriv` and `potentialEnergyDeriv`. -/
theorem partialPosLagrangian_eq (p : RodwheelParams) (q dq : Fin 6 → ℝ) (i : Fin 6) :
    partialPosLagrangian p q dq i =
      (1 / 2 : ℝ) * (dq ⬝ᵥ (configMassMatrixDeriv p q i *ᵥ dq)) - potentialEnergyDeriv p q i := by
  have hL : (fun y ↦ lagrangian p y dq) =
      (fun y ↦ ∑ a : Fin 6, ∑ b : Fin 6,
        (1 / 2 : ℝ) * (configMassMatrix p y a b * (dq a * dq b))) -
        fun y ↦ potentialEnergy p y := by
    ext y
    rw [Pi.sub_apply, lagrangian_def, kineticEnergy_eq_half_dotProduct_configMassMatrix]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hkin : HasFDerivAt
      (fun y : Fin 6 → ℝ ↦ ∑ a : Fin 6, ∑ b : Fin 6,
        (1 / 2 : ℝ) * (configMassMatrix p y a b * (dq a * dq b)))
      (∑ a : Fin 6, ∑ b : Fin 6,
        ((1 / 2 : ℝ) * (dq a * dq b)) •
          ∑ k : Fin 6, configMassMatrixDeriv p q k a b • coordProj k) q :=
    HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦ by
      simpa [smul_smul, mul_comm (dq a * dq b)] using
        ((hasFDerivAt_configMassMatrix_entry p q a b).mul_const (dq a * dq b)).const_mul
          (1 / 2 : ℝ)
  have hdf := hkin.sub (hasFDerivAt_potentialEnergy p q)
  rw [partialPosLagrangian_def, hL, hdf.fderiv]
  simp only [coordProj, sub_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Vanishing of $\frac{\partial \mathcal{L}}{\partial q_i}$ for the three cyclic coordinates
$i \in \{0, 1, 2\} = (c_1, c_2, \varphi)$. -/
theorem partialPosLagrangian_cyclic_eq_zero (p : RodwheelParams) (q dq : Fin 6 → ℝ)
    {i : Fin 6} (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    partialPosLagrangian p q dq i = 0 := by
  rw [partialPosLagrangian_eq]
  rcases hi with rfl | rfl | rfl <;>
    simp [configMassMatrixDeriv, potentialEnergyDeriv, dotProduct, Matrix.mulVec]

end LagrangianDerivatives

/-! ### 3. Euler-Lagrange operator, Remark 1, and forced Euler-Lagrange equations -/

section EulerLagrangeEquations

/-- Euler-Lagrange differential operator
$\mathcal{Q}(\mathbf{q}, \dot{\mathbf{q}}, \ddot{\mathbf{q}}) =
\frac{d}{dt}\left(\frac{\partial\mathcal{L}}{\partial\dot{\mathbf{q}}}\right) -
\frac{\partial\mathcal{L}}{\partial\mathbf{q}} \in \mathbb{R}^6$. -/
noncomputable def eulerLagrangeOp (p : RodwheelParams) (q dq ddq : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i ↦ (configMassMatrix p q *ᵥ ddq) i +
    (∑ k : Fin 6, (configMassMatrixDeriv p q k *ᵥ dq) i * dq k) -
    partialPosLagrangian p q dq i

/-- Definitional expansion of `eulerLagrangeOp`. -/
theorem eulerLagrangeOp_def (p : RodwheelParams) (q dq ddq : Fin 6 → ℝ) (i : Fin 6) :
    eulerLagrangeOp p q dq ddq i =
      (configMassMatrix p q *ᵥ ddq) i +
        (∑ k : Fin 6, (configMassMatrixDeriv p q k *ᵥ dq) i * dq k) -
        partialPosLagrangian p q dq i := rfl

private lemma hasDerivAt_pi_fin6 {q dq : ℝ → Fin 6 → ℝ} {t : ℝ}
    (hq : ∀ j, HasDerivAt (fun s ↦ q s j) (dq t j) t) :
    HasDerivAt q (dq t) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ j : Fin 6, q s j • (Pi.single j 1 : Fin 6 → ℝ))
      (∑ j : Fin 6, dq t j • (Pi.single j 1 : Fin 6 → ℝ)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hq j).smul_const (Pi.single j 1 : Fin 6 → ℝ)
  have h1 : (fun s ↦ ∑ j : Fin 6, q s j • (Pi.single j 1 : Fin 6 → ℝ)) = q := by
    ext s j; simp [Pi.single_apply]
  have h2 : (∑ j : Fin 6, dq t j • (Pi.single j 1 : Fin 6 → ℝ)) = dq t := by
    ext j; simp [Pi.single_apply]
  rwa [h1, h2] at hsum

/-- Time derivative of the generalized momentum $t \mapsto
\frac{\partial\mathcal{L}}{\partial\dot{q}_i}(\mathbf{q}(t), \dot{\mathbf{q}}(t))$ along any
twice-differentiable configuration trajectory. -/
theorem hasDerivAt_generalizedMomentum (p : RodwheelParams) {q dq : ℝ → Fin 6 → ℝ}
    {ddq₀ : Fin 6 → ℝ} {t : ℝ}
    (hq : ∀ j, HasDerivAt (fun s ↦ q s j) (dq t j) t)
    (hdq : ∀ j, HasDerivAt (fun s ↦ dq s j) (ddq₀ j) t) (i : Fin 6) :
    HasDerivAt (fun s ↦ generalizedMomentum p (q s) (dq s) i)
      ((configMassMatrix p (q t) *ᵥ ddq₀) i +
        ∑ k : Fin 6, (configMassMatrixDeriv p (q t) k *ᵥ dq t) i * dq t k) t := by
  have hEq : (fun s ↦ generalizedMomentum p (q s) (dq s) i) =
      fun s ↦ ∑ j : Fin 6, configMassMatrix p (q s) i j * dq s j := by
    ext s
    rw [generalizedMomentum_eq_mulVec, Matrix.mulVec, dotProduct]
  rw [hEq]
  have hq_vec : HasDerivAt q (dq t) t := hasDerivAt_pi_fin6 hq
  have hterm : ∀ j : Fin 6,
      HasDerivAt (fun s ↦ configMassMatrix p (q s) i j * dq s j)
        ((∑ k : Fin 6, configMassMatrixDeriv p (q t) k i j * dq t k) * dq t j +
          configMassMatrix p (q t) i j * ddq₀ j) t := by
    intro j
    have hM : HasDerivAt (fun s ↦ configMassMatrix p (q s) i j)
        (∑ k : Fin 6, configMassMatrixDeriv p (q t) k i j * dq t k) t := by
      simpa [Function.comp_def, coordProj, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul] using
        (hasFDerivAt_configMassMatrix_entry p (q t) i j).comp_hasDerivAt t hq_vec
    exact hM.mul (hdq j)
  refine (HasDerivAt.fun_sum fun j _ ↦ hterm j).congr_deriv ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, Finset.sum_mul]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact calculus characterization of `eulerLagrangeOp`: along any twice-differentiable
trajectory $t \mapsto \mathbf{q}(t)$ with velocity $\dot{\mathbf{q}}(t)$ and acceleration
$\ddot{\mathbf{q}}(t)$,
$\mathcal{Q}_i(\mathbf{q}(t), \dot{\mathbf{q}}(t), \ddot{\mathbf{q}}(t)) =
\frac{d}{dt}\left(\frac{\partial\mathcal{L}}{\partial\dot{q}_i}(\mathbf{q}(t),
\dot{\mathbf{q}}(t))\right) - \frac{\partial\mathcal{L}}{\partial q_i}(\mathbf{q}(t),
\dot{\mathbf{q}}(t))$. -/
theorem eulerLagrangeOp_eq_deriv_sub (p : RodwheelParams) {q dq : ℝ → Fin 6 → ℝ}
    {ddq₀ : Fin 6 → ℝ} {t : ℝ}
    (hq : ∀ j, HasDerivAt (fun s ↦ q s j) (dq t j) t)
    (hdq : ∀ j, HasDerivAt (fun s ↦ dq s j) (ddq₀ j) t) (i : Fin 6) :
    eulerLagrangeOp p (q t) (dq t) ddq₀ i =
      deriv (fun s ↦ generalizedMomentum p (q s) (dq s) i) t -
        partialPosLagrangian p (q t) (dq t) i := by
  rw [(hasDerivAt_generalizedMomentum p hq hdq i).deriv, eulerLagrangeOp_def]

/-- **Remark 1**: $\mathcal{Q}(\mathbf{q}, \dot{\mathbf{q}},
\ddot{\mathbf{q}})$ is affine in the acceleration vector $\ddot{\mathbf{q}}$ with linear part
given by the configuration mass matrix $\mathbf{M}_{qq}(\mathbf{q})$:
$\mathcal{Q}(\mathbf{q}, \dot{\mathbf{q}}, \ddot{\mathbf{q}}) =
\mathbf{M}_{qq}(\mathbf{q})\ddot{\mathbf{q}} + \mathcal{Q}(\mathbf{q}, \dot{\mathbf{q}},
\mathbf{0})$. -/
theorem eulerLagrangeOp_eq_add_mulVec (p : RodwheelParams) (q dq ddq : Fin 6 → ℝ) :
    eulerLagrangeOp p q dq ddq =
      configMassMatrix p q *ᵥ ddq + eulerLagrangeOp p q dq 0 := by
  ext i
  simp [eulerLagrangeOp_def, Matrix.mulVec_zero, Pi.add_apply]
  ring

/-- Generalized internal motor torque vector $(0, 0, u, 0, 0, -u)^\top \in \mathbb{R}^6$ produced
by the motor acting between the wheel spin angle $\varphi = q_2$ and the rod angle $\beta = q_5$. -/
def motorForce (u : ℝ) : Fin 6 → ℝ :=
  ![0, 0, u, 0, 0, -u]

/-- Definitional expansion of `motorForce`. -/
theorem motorForce_def (u : ℝ) : motorForce u = ![0, 0, u, 0, 0, -u] := rfl

@[simp, grind =]
theorem motorForce_apply (u : ℝ) (i : Fin 6) :
    motorForce u i = match i with
      | 0 => 0
      | 1 => 0
      | 2 => u
      | 3 => 0
      | 4 => 0
      | 5 => -u := by
  fin_cases i <;> rfl

/-- Nonholonomic Euler-Lagrange equations of motion:
$\mathcal{Q}(\mathbf{q}, \dot{\mathbf{q}}, \ddot{\mathbf{q}}) = \boldsymbol{\tau} +
u \cdot (0, 0, 1, 0, 0, -1)^\top$. -/
def SatisfiesEulerLagrange (p : RodwheelParams) (q dq ddq tau : Fin 6 → ℝ) (u : ℝ) : Prop :=
  eulerLagrangeOp p q dq ddq = tau + motorForce u

/-- Definitional expansion of `SatisfiesEulerLagrange`. -/
theorem satisfiesEulerLagrange_def (p : RodwheelParams) (q dq ddq tau : Fin 6 → ℝ) (u : ℝ) :
    SatisfiesEulerLagrange p q dq ddq tau u =
      (eulerLagrangeOp p q dq ddq = tau + motorForce u) := rfl

end EulerLagrangeEquations

end Papers.arxiv_2401_08666
