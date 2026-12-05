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

public import Papers.arxiv_2401_08666.RollingConstraints
public import Papers.arxiv_2401_08666.EulerLagrange

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# State-Space Equations of the Rodwheel

Under standard Lean axioms, this module formalizes the acceleration-level nonholonomic
constraints, the $8 \times 8$ augmented mass-constraint system, non-singularity of the $8 \times 8$
augmented mass matrix, and the 10-dimensional state-space vector field $\dot{\mathbf{x}} =
\mathbf{f}(\mathbf{x}, u)$ of the rodwheel:

1. **Differentiated nonholonomic constraints**: `constraintVelPosDrift` and `constraintAccel`
   $\frac{d}{dt}\mathbf{a}(\mathbf{q}, \dot{\mathbf{q}}) = \mathbf{A}(\mathbf{q})\ddot{\mathbf{q}}
   + \dot{\mathbf{A}}(\mathbf{q}, \dot{\mathbf{q}})\dot{\mathbf{q}}$, verified along twice-
   differentiable trajectories (`hasDerivAt_constraintVel`, `constraintAccel_eq_deriv`).
2. **Augmented $8 \times 8$ mass-constraint system**: `combinedSystemOp`
   $\mathcal{S}(\mathbf{q}, \dot{\mathbf{q}}, \ddot{\mathbf{q}}, \boldsymbol{\lambda})$,
   `motorInputVec8` $\mathbf{b}_u = (0, 0, 0, 0, 1, 0, 0, -1)^\top$, the $8 \times 8$ augmented
   mass matrix `massMatrix` $\mathbf{M}(\mathbf{q}) = \begin{pmatrix} 0 & \mathbf{A}(\mathbf{q}) \\
   -\mathbf{A}(\mathbf{q})^\top & \mathbf{M}_{qq}(\mathbf{q}) \end{pmatrix}$, and Coriolis/gravity
   vector `coriolisGravityVec` $\mathbf{b}(\mathbf{q}, \dot{\mathbf{q}}) =
   -\mathcal{S}(\mathbf{q}, \dot{\mathbf{q}}, \mathbf{0}, \mathbf{0})$.
3. **Invertibility and 10-dimensional state-space vector field**: `isUnit_massMatrix` proving
   $\mathbf{M}(\mathbf{q}) \in \mathrm{GL}_8(\mathbb{R})$ under physical parameters away from
   gimbal lock, `accelProjMatrix` $\mathbf{P} \in \mathbb{R}^{4 \times 8}$,
   `rodwheelStateRHS` $\mathbf{f}(\mathbf{x}, u) \in \mathbb{R}^{10}$, and the full equivalence
   `rodwheelStateRHS_iff_constrained_eulerLagrange` between $\dot{\mathbf{x}} =
   \mathbf{f}(\mathbf{x}, u)$ and the constrained Euler-Lagrange system.

## Main declarations

- **Differentiated constraints**: `Papers.arxiv_2401_08666.constraintVelPosDrift`,
  `Papers.arxiv_2401_08666.constraintAccel`,
  `Papers.arxiv_2401_08666.hasDerivAt_constraintVel`,
  `Papers.arxiv_2401_08666.constraintAccel_eq_deriv`.
- **Augmented $8 \times 8$ system**: `Papers.arxiv_2401_08666.combinedSystemOp`,
  `Papers.arxiv_2401_08666.motorInputVec8`,
  `Papers.arxiv_2401_08666.massMatrix`,
  `Papers.arxiv_2401_08666.coriolisGravityVec`,
  `Papers.arxiv_2401_08666.packUnknowns`,
  `Papers.arxiv_2401_08666.combinedSystemOp_eq_massMatrix_mulVec_sub`,
  `Papers.arxiv_2401_08666.massMatrix_mulVec_injective`,
  `Papers.arxiv_2401_08666.isUnit_massMatrix`.
- **10-dimensional state-space dynamics**: `Papers.arxiv_2401_08666.accelProjMatrix`,
  `Papers.arxiv_2401_08666.fullVelOfState`,
  `Papers.arxiv_2401_08666.rodwheelStateRHS`,
  `Papers.arxiv_2401_08666.rodwheelStateRHS_iff_constrained_eulerLagrange`.

## Source correspondence

From `rodwheel.tex` (`arXiv:2401.08666v1`):
- Section 2.7: differentiation of the nonholonomic velocity constraint
  $\mathbf{a}(\mathbf{q}, \dot{\mathbf{q}}) = \mathbf{0}$, assembly of the $8 \times 8$ linear
  system $\mathbf{M}(\mathbf{q})(\boldsymbol{\lambda}, \ddot{\mathbf{q}})^\top =
  \mathbf{b}(\mathbf{q}, \dot{\mathbf{q}}) + \mathbf{b}_u u$, inversion of $\mathbf{M}(\mathbf{q})$
  and projection $\mathbf{P}$ onto $(\ddot{\varphi}, \ddot{\theta}, \ddot{\psi}, \ddot{\beta})$,
  and the 10-dimensional state-space ODE $\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x}, u)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08666

open Matrix
open scoped Matrix

/-! ### 1. Acceleration-level nonholonomic constraints -/

section DifferentiatedConstraints

/-- Configuration-velocity drift term $\frac{\partial \mathbf{a}(\mathbf{q}, \dot{\mathbf{q}})}
{\partial \mathbf{q}}\dot{\mathbf{q}} \in \mathbb{R}^2$ arising when differentiating
$\mathbf{a}(\mathbf{q}, \dot{\mathbf{q}}) = \mathbf{A}(\mathbf{q})\dot{\mathbf{q}}$ with
respect to time. -/
noncomputable def constraintVelPosDrift (p : RodwheelParams) (q dq : Fin 6 → ℝ) : Fin 2 → ℝ :=
  ![-p.radius * Real.cos (q 4) * dq 4 * dq 2 +
      p.radius * (Real.sin (q 4) * Real.cos (q 3) * dq 4 +
        Real.cos (q 4) * Real.sin (q 3) * dq 3) * dq 3 +
      p.radius * (Real.cos (q 4) * Real.sin (q 3) * dq 4 +
        Real.sin (q 4) * Real.cos (q 3) * dq 3) * dq 4,
    -p.radius * Real.sin (q 4) * dq 4 * dq 2 -
      p.radius * (Real.cos (q 4) * Real.cos (q 3) * dq 4 -
        Real.sin (q 4) * Real.sin (q 3) * dq 3) * dq 3 -
      p.radius * (-Real.sin (q 4) * Real.sin (q 3) * dq 4 +
        Real.cos (q 4) * Real.cos (q 3) * dq 3) * dq 4]

/-- Definitional expansion of `constraintVelPosDrift`. -/
theorem constraintVelPosDrift_def (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    constraintVelPosDrift p q dq =
      ![-p.radius * Real.cos (q 4) * dq 4 * dq 2 +
          p.radius * (Real.sin (q 4) * Real.cos (q 3) * dq 4 +
            Real.cos (q 4) * Real.sin (q 3) * dq 3) * dq 3 +
          p.radius * (Real.cos (q 4) * Real.sin (q 3) * dq 4 +
            Real.sin (q 4) * Real.cos (q 3) * dq 3) * dq 4,
        -p.radius * Real.sin (q 4) * dq 4 * dq 2 -
          p.radius * (Real.cos (q 4) * Real.cos (q 3) * dq 4 -
            Real.sin (q 4) * Real.sin (q 3) * dq 3) * dq 3 -
          p.radius * (-Real.sin (q 4) * Real.sin (q 3) * dq 4 +
            Real.cos (q 4) * Real.cos (q 3) * dq 3) * dq 4] := rfl

@[simp, grind =]
theorem constraintVelPosDrift_zero (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    constraintVelPosDrift p q dq 0 =
      -p.radius * Real.cos (q 4) * dq 4 * dq 2 +
        p.radius * (Real.sin (q 4) * Real.cos (q 3) * dq 4 +
          Real.cos (q 4) * Real.sin (q 3) * dq 3) * dq 3 +
        p.radius * (Real.cos (q 4) * Real.sin (q 3) * dq 4 +
          Real.sin (q 4) * Real.cos (q 3) * dq 3) * dq 4 := rfl

@[simp, grind =]
theorem constraintVelPosDrift_one (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    constraintVelPosDrift p q dq 1 =
      -p.radius * Real.sin (q 4) * dq 4 * dq 2 -
        p.radius * (Real.cos (q 4) * Real.cos (q 3) * dq 4 -
          Real.sin (q 4) * Real.sin (q 3) * dq 3) * dq 3 -
        p.radius * (-Real.sin (q 4) * Real.sin (q 3) * dq 4 +
          Real.cos (q 4) * Real.cos (q 3) * dq 3) * dq 4 := rfl

/-- Acceleration-level nonholonomic constraint operator
$\frac{d}{dt}\mathbf{a}(\mathbf{q}, \dot{\mathbf{q}}) = \mathbf{A}(\mathbf{q})\ddot{\mathbf{q}} +
\frac{\partial \mathbf{a}(\mathbf{q}, \dot{\mathbf{q}})}{\partial \mathbf{q}}\dot{\mathbf{q}}
\in \mathbb{R}^2$. -/
noncomputable def constraintAccel (p : RodwheelParams) (q dq ddq : Fin 6 → ℝ) : Fin 2 → ℝ :=
  constraintMatrix p q *ᵥ ddq + constraintVelPosDrift p q dq

/-- Definitional expansion of `constraintAccel`. -/
theorem constraintAccel_def (p : RodwheelParams) (q dq ddq : Fin 6 → ℝ) :
    constraintAccel p q dq ddq =
      constraintMatrix p q *ᵥ ddq + constraintVelPosDrift p q dq := rfl

@[simp, grind =]
theorem constraintAccel_apply (p : RodwheelParams) (q dq ddq : Fin 6 → ℝ) (i : Fin 2) :
    constraintAccel p q dq ddq i =
      (constraintMatrix p q *ᵥ ddq) i + constraintVelPosDrift p q dq i := rfl

/-- Along any twice-differentiable trajectory $t \mapsto \mathbf{q}(t)$ with velocity
$\dot{\mathbf{q}}(t)$ and acceleration $\ddot{\mathbf{q}}(t)$, the time derivative of the
nonholonomic constraint residual $s \mapsto \mathbf{a}(\mathbf{q}(s), \dot{\mathbf{q}}(s))$
equals `constraintAccel p (q t) (dq t) ddq₀`. -/
theorem hasDerivAt_constraintVel (p : RodwheelParams) {q dq : ℝ → Fin 6 → ℝ}
    {ddq₀ : Fin 6 → ℝ} {t : ℝ}
    (hq : ∀ j, HasDerivAt (fun s ↦ q s j) (dq t j) t)
    (hdq : ∀ j, HasDerivAt (fun s ↦ dq s j) (ddq₀ j) t) (i : Fin 2) :
    HasDerivAt (fun s ↦ constraintVel p (q s) (dq s) i)
      (constraintAccel p (q t) (dq t) ddq₀ i) t := by
  have h3s := (Real.hasDerivAt_sin (q t 3)).comp t (hq 3)
  have h3c := (Real.hasDerivAt_cos (q t 3)).comp t (hq 3)
  have h4s := (Real.hasDerivAt_sin (q t 4)).comp t (hq 4)
  have h4c := (Real.hasDerivAt_cos (q t 4)).comp t (hq 4)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    have hEq : (fun s ↦ constraintVel p (q s) (dq s) 0) =
        fun s ↦ dq s 0 - p.radius * Real.sin (q s 4) * dq s 2 -
          p.radius * Real.cos (q s 4) * Real.cos (q s 3) * dq s 3 +
          p.radius * Real.sin (q s 4) * Real.sin (q s 3) * dq s 4 := by
      ext s; exact constraintVel_zero p (q s) (dq s)
    rw [hEq]
    have ht1 := ((h4s.const_mul p.radius).mul (hdq 2))
    have ht2 := (((h4c.const_mul p.radius).mul h3c).mul (hdq 3))
    have ht3 := (((h4s.const_mul p.radius).mul h3s).mul (hdq 4))
    refine (((hdq 0).sub ht1).sub ht2 |>.add ht3).congr_deriv ?_
    simp only [constraintAccel_apply, constraintVelPosDrift_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, constraintMatrix_apply, Pi.mul_apply, Function.comp_apply, Fin.isValue]
    ring
  · simp only [Fin.mk_one, Fin.isValue]
    have hEq : (fun s ↦ constraintVel p (q s) (dq s) 1) =
        fun s ↦ dq s 1 + p.radius * Real.cos (q s 4) * dq s 2 -
          p.radius * Real.sin (q s 4) * Real.cos (q s 3) * dq s 3 -
          p.radius * Real.cos (q s 4) * Real.sin (q s 3) * dq s 4 := by
      ext s; exact constraintVel_one p (q s) (dq s)
    rw [hEq]
    have ht1 := ((h4c.const_mul p.radius).mul (hdq 2))
    have ht2 := (((h4s.const_mul p.radius).mul h3c).mul (hdq 3))
    have ht3 := (((h4c.const_mul p.radius).mul h3s).mul (hdq 4))
    refine (((hdq 1).add ht1).sub ht2 |>.sub ht3).congr_deriv ?_
    simp only [constraintAccel_apply, constraintVelPosDrift_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, constraintMatrix_apply, Pi.mul_apply, Function.comp_apply, Fin.isValue]
    ring

/-- Derivative characterization `constraintAccel = deriv (constraintVel ...)`. -/
theorem constraintAccel_eq_deriv (p : RodwheelParams) {q dq : ℝ → Fin 6 → ℝ}
    {ddq₀ : Fin 6 → ℝ} {t : ℝ}
    (hq : ∀ j, HasDerivAt (fun s ↦ q s j) (dq t j) t)
    (hdq : ∀ j, HasDerivAt (fun s ↦ dq s j) (ddq₀ j) t) (i : Fin 2) :
    constraintAccel p (q t) (dq t) ddq₀ i =
      deriv (fun s ↦ constraintVel p (q s) (dq s) i) t :=
  (hasDerivAt_constraintVel p hq hdq i).deriv.symm

end DifferentiatedConstraints

/-! ### 2. Combined $8 \times 8$ mass-constraint system and invertibility -/

section AugmentedMassSystem

/-- Combined 8-equation residual operator
$\mathcal{S}(\mathbf{q}, \dot{\mathbf{q}}, \ddot{\mathbf{q}}, \boldsymbol{\lambda}) =
\begin{pmatrix} \frac{d}{dt}\mathbf{a}(\mathbf{q}, \dot{\mathbf{q}}) \\
\mathcal{Q}(\mathbf{q}, \dot{\mathbf{q}}, \ddot{\mathbf{q}}) - \mathbf{A}(\mathbf{q})^\top
\boldsymbol{\lambda} \end{pmatrix} \in \mathbb{R}^8$. -/
noncomputable def combinedSystemOp (p : RodwheelParams) (q dq ddq : Fin 6 → ℝ)
    (lam : Fin 2 → ℝ) : Fin 8 → ℝ :=
  ![constraintAccel p q dq ddq 0,
    constraintAccel p q dq ddq 1,
    eulerLagrangeOp p q dq ddq 0 - constraintForceOfMultipliers p q lam 0,
    eulerLagrangeOp p q dq ddq 1 - constraintForceOfMultipliers p q lam 1,
    eulerLagrangeOp p q dq ddq 2 - constraintForceOfMultipliers p q lam 2,
    eulerLagrangeOp p q dq ddq 3 - constraintForceOfMultipliers p q lam 3,
    eulerLagrangeOp p q dq ddq 4 - constraintForceOfMultipliers p q lam 4,
    eulerLagrangeOp p q dq ddq 5 - constraintForceOfMultipliers p q lam 5]

/-- Definitional expansion of `combinedSystemOp`. -/
theorem combinedSystemOp_def (p : RodwheelParams) (q dq ddq : Fin 6 → ℝ) (lam : Fin 2 → ℝ) :
    combinedSystemOp p q dq ddq lam =
      ![constraintAccel p q dq ddq 0,
        constraintAccel p q dq ddq 1,
        eulerLagrangeOp p q dq ddq 0 - constraintForceOfMultipliers p q lam 0,
        eulerLagrangeOp p q dq ddq 1 - constraintForceOfMultipliers p q lam 1,
        eulerLagrangeOp p q dq ddq 2 - constraintForceOfMultipliers p q lam 2,
        eulerLagrangeOp p q dq ddq 3 - constraintForceOfMultipliers p q lam 3,
        eulerLagrangeOp p q dq ddq 4 - constraintForceOfMultipliers p q lam 4,
        eulerLagrangeOp p q dq ddq 5 - constraintForceOfMultipliers p q lam 5] := rfl

/-- Generalized motor input direction vector $\mathbf{b}_u = (0, 0, 0, 0, 1, 0, 0, -1)^\top \in
\mathbb{R}^8$. -/
def motorInputVec8 : Fin 8 → ℝ :=
  ![0, 0, 0, 0, 1, 0, 0, -1]

/-- Definitional expansion of `motorInputVec8`. -/
theorem motorInputVec8_def : motorInputVec8 = ![0, 0, 0, 0, 1, 0, 0, -1] := rfl

/-- The $8 \times 8$ augmented mass-constraint matrix
$\mathbf{M}(\mathbf{q}) = \begin{pmatrix} \mathbf{0}_{2\times 2} & \mathbf{A}(\mathbf{q}) \\
-\mathbf{A}(\mathbf{q})^\top & \mathbf{M}_{qq}(\mathbf{q}) \end{pmatrix}$ of the rodwheel,
which depends only on the configuration $\mathbf{q}$ and is independent of $\dot{\mathbf{q}}$. -/
noncomputable def massMatrix (p : RodwheelParams) (q : Fin 6 → ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < 2 then
      if hj : j.1 < 2 then 0
      else constraintMatrix p q ⟨i.1, hi⟩ ⟨j.1 - 2, by omega⟩
    else
      if hj : j.1 < 2 then
        -constraintMatrix p q ⟨j.1, hj⟩ ⟨i.1 - 2, by omega⟩
      else
        configMassMatrix p q ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩

/-- Definitional expansion of `massMatrix`. -/
theorem massMatrix_def (p : RodwheelParams) (q : Fin 6 → ℝ) :
    massMatrix p q =
      Matrix.of fun i j ↦
        if hi : i.1 < 2 then
          if hj : j.1 < 2 then 0
          else constraintMatrix p q ⟨i.1, hi⟩ ⟨j.1 - 2, by omega⟩
        else
          if hj : j.1 < 2 then
            -constraintMatrix p q ⟨j.1, hj⟩ ⟨i.1 - 2, by omega⟩
          else
            configMassMatrix p q ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩ := rfl

@[simp, grind =]
theorem massMatrix_apply (p : RodwheelParams) (q : Fin 6 → ℝ) (i j : Fin 8) :
    massMatrix p q i j =
      if hi : i.1 < 2 then
        if hj : j.1 < 2 then 0
        else constraintMatrix p q ⟨i.1, hi⟩ ⟨j.1 - 2, by omega⟩
      else
        if hj : j.1 < 2 then
          -constraintMatrix p q ⟨j.1, hj⟩ ⟨i.1 - 2, by omega⟩
        else
          configMassMatrix p q ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩ := rfl

/-- Coriolis, centrifugal, and gravitational right-hand side vector
$\mathbf{b}(\mathbf{q}, \dot{\mathbf{q}}) =
-\mathcal{S}(\mathbf{q}, \dot{\mathbf{q}}, \mathbf{0}, \mathbf{0}) \in \mathbb{R}^8$. -/
noncomputable def coriolisGravityVec (p : RodwheelParams) (q dq : Fin 6 → ℝ) : Fin 8 → ℝ :=
  -combinedSystemOp p q dq 0 0

/-- Definitional expansion of `coriolisGravityVec`. -/
theorem coriolisGravityVec_def (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    coriolisGravityVec p q dq = -combinedSystemOp p q dq 0 0 := rfl

/-- Packs the 2 Lagrange multipliers $\boldsymbol{\lambda} = (\lambda_1, \lambda_2)$ and 6
generalized accelerations $\ddot{\mathbf{q}}$ into the 8-vector $(\boldsymbol{\lambda},
\ddot{\mathbf{q}}) \in \mathbb{R}^8$. -/
def packUnknowns (lam : Fin 2 → ℝ) (ddq : Fin 6 → ℝ) : Fin 8 → ℝ :=
  ![lam 0, lam 1, ddq 0, ddq 1, ddq 2, ddq 3, ddq 4, ddq 5]

/-- Definitional expansion of `packUnknowns`. -/
theorem packUnknowns_def (lam : Fin 2 → ℝ) (ddq : Fin 6 → ℝ) :
    packUnknowns lam ddq = ![lam 0, lam 1, ddq 0, ddq 1, ddq 2, ddq 3, ddq 4, ddq 5] := rfl

/-- Affine decomposition of the 8-equation system:
$\mathcal{S}(\mathbf{q}, \dot{\mathbf{q}}, \ddot{\mathbf{q}}, \boldsymbol{\lambda}) =
\mathbf{M}(\mathbf{q})\begin{pmatrix}\boldsymbol{\lambda} \\ \ddot{\mathbf{q}}\end{pmatrix} -
\mathbf{b}(\mathbf{q}, \dot{\mathbf{q}})$. -/
theorem combinedSystemOp_eq_massMatrix_mulVec_sub (p : RodwheelParams)
    (q dq ddq : Fin 6 → ℝ) (lam : Fin 2 → ℝ) :
    combinedSystemOp p q dq ddq lam =
      massMatrix p q *ᵥ packUnknowns lam ddq - coriolisGravityVec p q dq := by
  have hel := eulerLagrangeOp_eq_add_mulVec p q dq ddq
  ext i
  fin_cases i <;>
    simp [combinedSystemOp_def, coriolisGravityVec_def, packUnknowns_def,
      constraintAccel_apply, hel, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
      Fin.sum_univ_six, massMatrix_apply] <;>
    ring

/-- The $8 \times 8$ linear system $\mathbf{M}(\mathbf{q})(\boldsymbol{\lambda},
\ddot{\mathbf{q}})^\top = \mathbf{b}(\mathbf{q}, \dot{\mathbf{q}}) + \mathbf{b}_u u$ is
equivalent to the coupled acceleration-constraint and nonholonomic Euler-Lagrange equations. -/
theorem massMatrix_mulVec_eq_iff (p : RodwheelParams) (q dq ddq : Fin 6 → ℝ)
    (lam : Fin 2 → ℝ) (u : ℝ) :
    massMatrix p q *ᵥ packUnknowns lam ddq = coriolisGravityVec p q dq + u • motorInputVec8 ↔
      constraintAccel p q dq ddq = 0 ∧
        SatisfiesEulerLagrange p q dq ddq (constraintForceOfMultipliers p q lam) u := by
  have hS := combinedSystemOp_eq_massMatrix_mulVec_sub p q dq ddq lam
  have hiff : massMatrix p q *ᵥ packUnknowns lam ddq =
      coriolisGravityVec p q dq + u • motorInputVec8 ↔
      combinedSystemOp p q dq ddq lam = u • motorInputVec8 := by
    rw [hS, sub_eq_iff_eq_add, add_comm]
  rw [hiff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i
      have hi := congrFun h ⟨i.1, by omega⟩
      fin_cases i <;>
        simpa [combinedSystemOp_def, motorInputVec8_def, Fin.isValue] using hi
    · rw [satisfiesEulerLagrange_def]
      ext i
      have hi := congrFun h ⟨i.1 + 2, by omega⟩
      fin_cases i <;>
        simp [combinedSystemOp_def, motorInputVec8_def, motorForce_def] at hi ⊢ <;>
        linarith
  · rintro ⟨hacc, hel⟩
    rw [satisfiesEulerLagrange_def] at hel
    ext i
    fin_cases i
    · simpa [combinedSystemOp_def, motorInputVec8_def, Fin.isValue] using congrFun hacc 0
    · simpa [combinedSystemOp_def, motorInputVec8_def, Fin.isValue] using congrFun hacc 1
    · have hi := congrFun hel 0
      simp [combinedSystemOp_def, motorInputVec8_def, motorForce_def] at hi ⊢
      linarith
    · have hi := congrFun hel 1
      simp [combinedSystemOp_def, motorInputVec8_def, motorForce_def] at hi ⊢
      linarith
    · have hi := congrFun hel 2
      simp [combinedSystemOp_def, motorInputVec8_def, motorForce_def] at hi ⊢
      linarith
    · have hi := congrFun hel 3
      simp [combinedSystemOp_def, motorInputVec8_def, motorForce_def] at hi ⊢
      linarith
    · have hi := congrFun hel 4
      simp [combinedSystemOp_def, motorInputVec8_def, motorForce_def] at hi ⊢
      linarith
    · have hi := congrFun hel 5
      simp [combinedSystemOp_def, motorInputVec8_def, motorForce_def] at hi ⊢
      linarith

/-- Injectivity of multiplication by the $8 \times 8$ augmented mass matrix $\mathbf{M}(\mathbf{q})$
under physical parameters away from Euler gimbal lock (`Real.cos (q 3) ≠ 0`). -/
theorem massMatrix_mulVec_injective {p : RodwheelParams} (hp : p.IsPhysical) {q : Fin 6 → ℝ}
    (hcos : Real.cos (q 3) ≠ 0) :
    Function.Injective (massMatrix p q).mulVec := by
  intro z₁ z₂ h12
  have hz : massMatrix p q *ᵥ (z₁ - z₂) = 0 := by
    rw [Matrix.mulVec_sub, h12, sub_self]
  let z := z₁ - z₂
  let lam : Fin 2 → ℝ := ![z 0, z 1]
  let ddq : Fin 6 → ℝ := ![z 2, z 3, z 4, z 5, z 6, z 7]
  have hz_pack : z = packUnknowns lam ddq := by
    ext i; fin_cases i <;> rfl
  have hz' : massMatrix p q *ᵥ packUnknowns lam ddq = 0 := by
    rwa [← hz_pack]
  have htop : constraintMatrix p q *ᵥ ddq = 0 := by
    ext i
    have hi := congrFun hz' ⟨i.1, by omega⟩
    fin_cases i <;>
      simpa [packUnknowns_def, massMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
        Fin.sum_univ_six, Matrix.cons_val, Fin.isValue] using hi
  have hbot : configMassMatrix p q *ᵥ ddq = (constraintMatrix p q)ᵀ *ᵥ lam := by
    ext i
    have hi := congrFun hz' ⟨i.1 + 2, by omega⟩
    fin_cases i <;>
      simp [packUnknowns_def, massMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
        Fin.sum_univ_six] at hi ⊢ <;>
      linarith
  have hquad : ddq ⬝ᵥ (configMassMatrix p q *ᵥ ddq) = 0 := by
    rw [hbot, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm, htop,
      dotProduct_zero]
  have hddq_zero : ddq = 0 := by
    by_contra hne
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (configMassMatrix_posDef hp hcos)).2 hne
    simp only [star_trivial] at hpos
    linarith
  have hlam_zero : lam = 0 := by
    apply constraintMatrix_transpose_mulVec_injective p q
    rw [← hbot, hddq_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hz_zero : z = 0 := by
    rw [hz_pack, hlam_zero, hddq_zero]
    ext i; fin_cases i <;> rfl
  exact sub_eq_zero.mp hz_zero

/-- Non-singularity (`IsUnit`) of the $8 \times 8$ augmented mass matrix $\mathbf{M}(\mathbf{q})$
under physical parameters away from Euler gimbal lock (`Real.cos (q 3) ≠ 0`). -/
theorem isUnit_massMatrix {p : RodwheelParams} (hp : p.IsPhysical) {q : Fin 6 → ℝ}
    (hcos : Real.cos (q 3) ≠ 0) :
    IsUnit (massMatrix p q) :=
  Matrix.mulVec_injective_iff_isUnit.mp (massMatrix_mulVec_injective hp hcos)

end AugmentedMassSystem

/-! ### 3. 10-dimensional state-space vector field $\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x}, u)$ -/

section StateEquations

/-- The $4 \times 8$ projection matrix $\mathbf{P}$ selecting the four angular accelerations
$(\ddot{\varphi}, \ddot{\theta}, \ddot{\psi}, \ddot{\beta})$ from the 8-vector
$(\lambda_1, \lambda_2, \ddot{c}_1, \ddot{c}_2, \ddot{\varphi}, \ddot{\theta}, \ddot{\psi},
\ddot{\beta})$. -/
def accelProjMatrix : Matrix (Fin 4) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ if j.1 = i.1 + 4 then 1 else 0

/-- Definitional expansion of `accelProjMatrix`. -/
theorem accelProjMatrix_def :
    accelProjMatrix =
      Matrix.of fun (i : Fin 4) (j : Fin 8) ↦ if j.1 = i.1 + 4 then (1 : ℝ) else 0 := rfl

@[simp, grind =]
theorem accelProjMatrix_mulVec (v : Fin 8 → ℝ) :
    accelProjMatrix *ᵥ v = ![v 4, v 5, v 6, v 7] := by
  ext i
  fin_cases i <;>
    simp [accelProjMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Fin.isValue]

/-- Reconstructs the 6-dimensional generalized velocity vector $\dot{\mathbf{q}} =
(\dot{c}_1, \dot{c}_2, \dot{\varphi}, \dot{\theta}, \dot{\psi}, \dot{\beta})$ from the
10-dimensional state vector $\mathbf{x}$ via the nonholonomic rolling constraints. -/
noncomputable def fullVelOfState (p : RodwheelParams) (x : Fin 10 → ℝ) : Fin 6 → ℝ :=
  ![rollingCenterVel p (x 3) (x 4) (x 6) (x 7) (x 8) 0,
    rollingCenterVel p (x 3) (x 4) (x 6) (x 7) (x 8) 1,
    x 6, x 7, x 8, x 9]

/-- Definitional expansion of `fullVelOfState`. -/
theorem fullVelOfState_def (p : RodwheelParams) (x : Fin 10 → ℝ) :
    fullVelOfState p x =
      ![rollingCenterVel p (x 3) (x 4) (x 6) (x 7) (x 8) 0,
        rollingCenterVel p (x 3) (x 4) (x 6) (x 7) (x 8) 1,
        x 6, x 7, x 8, x 9] := rfl

/-- The reconstructed 6-dimensional generalized velocity `fullVelOfState p x` automatically
satisfies the nonholonomic rolling-without-slipping constraint `IsRollingVelocity`. -/
theorem isRollingVelocity_fullVelOfState (p : RodwheelParams) (x : Fin 10 → ℝ) :
    IsRollingVelocity p (coordOfState x) (fullVelOfState p x) := by
  rw [isRollingVelocity_iff]
  simp only [fullVelOfState_def, coordOfState_three, coordOfState_four, Matrix.cons_val,
    rollingCenterVel_zero, rollingCenterVel_one, Fin.isValue]
  exact ⟨trivial, trivial⟩

/-- State-space vector field $\mathbf{f}(\mathbf{x}, u) \in \mathbb{R}^{10}$ governing the
reduced nonholonomic dynamics $\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x}, u)$ of the rodwheel. -/
noncomputable def rodwheelStateRHS (p : RodwheelParams) (x : Fin 10 → ℝ) (u : ℝ) : Fin 10 → ℝ :=
  let q := coordOfState x
  let dq := fullVelOfState p x
  let v := (massMatrix p q)⁻¹ *ᵥ (coriolisGravityVec p q dq + u • motorInputVec8)
  let ddang := accelProjMatrix *ᵥ v
  ![dq 0, dq 1, x 6, x 7, x 8, x 9, ddang 0, ddang 1, ddang 2, ddang 3]

/-- Definitional expansion of `rodwheelStateRHS`. -/
theorem rodwheelStateRHS_def (p : RodwheelParams) (x : Fin 10 → ℝ) (u : ℝ) :
    rodwheelStateRHS p x u =
      let q := coordOfState x
      let dq := fullVelOfState p x
      let v := (massMatrix p q)⁻¹ *ᵥ (coriolisGravityVec p q dq + u • motorInputVec8)
      let ddang := accelProjMatrix *ᵥ v
      ![dq 0, dq 1, x 6, x 7, x 8, x 9, ddang 0, ddang 1, ddang 2, ddang 3] := rfl

/-- Complete equivalence between the state-space differential equation
$\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x}, u)$ and the coupled nonholonomic velocity constraint,
differentiated acceleration constraint, and D'Alembert-Euler-Lagrange equations under physical
parameters away from gimbal lock (`Real.cos (x 3) ≠ 0`). -/
theorem rodwheelStateRHS_iff_constrained_eulerLagrange {p : RodwheelParams} (hp : p.IsPhysical)
    {x dx : Fin 10 → ℝ} (hcos : Real.cos (x 3) ≠ 0) (u : ℝ) :
    dx = rodwheelStateRHS p x u ↔
      dx 2 = x 6 ∧ dx 3 = x 7 ∧ dx 4 = x 8 ∧ dx 5 = x 9 ∧
        let q := coordOfState x
        let dq : Fin 6 → ℝ := ![dx 0, dx 1, x 6, x 7, x 8, x 9]
        IsRollingVelocity p q dq ∧
          ∃ (ddc₁ ddc₂ : ℝ) (lam : Fin 2 → ℝ),
            let ddq : Fin 6 → ℝ := ![ddc₁, ddc₂, dx 6, dx 7, dx 8, dx 9]
            constraintAccel p q dq ddq = 0 ∧
              SatisfiesEulerLagrange p q dq ddq (constraintForceOfMultipliers p q lam) u := by
  have hdet : IsUnit (massMatrix p (coordOfState x)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_massMatrix hp (by simpa using hcos))
  constructor
  · rintro rfl
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · have hdq : ![rodwheelStateRHS p x u 0, rodwheelStateRHS p x u 1, x 6, x 7, x 8, x 9] =
          fullVelOfState p x := by
        ext i; fin_cases i <;> rfl
      rw [hdq]
      exact isRollingVelocity_fullVelOfState p x
    · let v := (massMatrix p (coordOfState x))⁻¹ *ᵥ
        (coriolisGravityVec p (coordOfState x) (fullVelOfState p x) + u • motorInputVec8)
      refine ⟨v 2, v 3, ![v 0, v 1], ?_⟩
      have hMv : massMatrix p (coordOfState x) *ᵥ v =
          coriolisGravityVec p (coordOfState x) (fullVelOfState p x) + u • motorInputVec8 := by
        dsimp only [v]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      have hpack : packUnknowns ![v 0, v 1]
          ![v 2, v 3, rodwheelStateRHS p x u 6, rodwheelStateRHS p x u 7,
            rodwheelStateRHS p x u 8, rodwheelStateRHS p x u 9] = v := by
        ext i
        fin_cases i <;>
          simp only [packUnknowns_def, rodwheelStateRHS_def, accelProjMatrix_mulVec,
            Matrix.cons_val, Fin.isValue] <;>
          rfl
      have hdq : ![rodwheelStateRHS p x u 0, rodwheelStateRHS p x u 1, x 6, x 7, x 8, x 9] =
          fullVelOfState p x := by
        ext i; fin_cases i <;> rfl
      dsimp only
      rw [hdq, ← massMatrix_mulVec_eq_iff, hpack, hMv]
  · rintro ⟨h2, h3, h4, h5, hroll, ddc₁, ddc₂, lam, hacc, hel⟩
    have hdq : ![dx 0, dx 1, x 6, x 7, x 8, x 9] = fullVelOfState p x := by
      have hroll' := (isRollingVelocity_iff p (coordOfState x)
        ![dx 0, dx 1, x 6, x 7, x 8, x 9]).mp hroll
      simp only [coordOfState_three, coordOfState_four, Matrix.cons_val, Fin.isValue] at hroll'
      ext i
      fin_cases i <;>
        simp [fullVelOfState_def, rollingCenterVel_zero, rollingCenterVel_one, Matrix.cons_val,
          Fin.isValue, hroll'.1, hroll'.2]
    have hM := (massMatrix_mulVec_eq_iff p (coordOfState x)
      ![dx 0, dx 1, x 6, x 7, x 8, x 9] ![ddc₁, ddc₂, dx 6, dx 7, dx 8, dx 9] lam u).mpr
      ⟨hacc, hel⟩
    rw [hdq] at hM
    have hsol : packUnknowns lam ![ddc₁, ddc₂, dx 6, dx 7, dx 8, dx 9] =
        (massMatrix p (coordOfState x))⁻¹ *ᵥ
          (coriolisGravityVec p (coordOfState x) (fullVelOfState p x) + u • motorInputVec8) := by
      rw [← hM, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    ext i
    fin_cases i
    · exact congrFun hdq 0
    · exact congrFun hdq 1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · simp [rodwheelStateRHS_def, accelProjMatrix_mulVec, ← hsol, packUnknowns_def,
        Matrix.cons_val, Fin.isValue]
    · simp [rodwheelStateRHS_def, accelProjMatrix_mulVec, ← hsol, packUnknowns_def,
        Matrix.cons_val, Fin.isValue]
    · simp [rodwheelStateRHS_def, accelProjMatrix_mulVec, ← hsol, packUnknowns_def,
        Matrix.cons_val, Fin.isValue]
    · simp [rodwheelStateRHS_def, accelProjMatrix_mulVec, ← hsol, packUnknowns_def,
        Matrix.cons_val, Fin.isValue]

end StateEquations

end Papers.arxiv_2401_08666
