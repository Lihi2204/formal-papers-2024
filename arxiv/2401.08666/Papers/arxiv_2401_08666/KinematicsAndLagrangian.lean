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

public import PaperLib.Dynamics.RigidBody.EulerAngles
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rigid-Body Kinematics and Lagrangian of the Rodwheel

Under standard Lean axioms, this module formalizes the physical parameters, generalized
coordinates, state-space representation, $Z$–$Y$–$X$ Euler-angle orientation kinematics, body
angular velocity, spatial positions and velocities, disk inertia tensor, kinetic and potential
energies, and full symbolic Lagrangian of the rolling rodwheel.

1. **Physical parameters**: `RodwheelParams`, positivity predicate `RodwheelParams.IsPhysical`,
   and the paper's benchmark parameter tuple `benchmarkParams`
   $(m, g, r, \mu, \ell) = (5, 9.81, 1, 1, 2)$.
2. **Generalized coordinates and reduced state vector**: conversions `coordOfState`,
   `angVelOfState`, and `mkState` between the 6-dimensional configuration vector
   $\mathbf{q} = (c_1, c_2, \varphi, \theta, \psi, \beta)$ and the 10-dimensional nonholonomic
   state vector $\mathbf{x} = (c_1, c_2, \varphi, \theta, \psi, \beta,
   \dot{\varphi}, \dot{\theta}, \dot{\psi}, \dot{\beta})$.
3. **$Z$–$Y$–$X$ orientation matrix and body angular velocity**: `eulerZYX` built from
   `Dynamics.rotMatZ`, `Dynamics.rotMatY`, and `Dynamics.rotMatX`, its $\mathrm{SO}(3)$ properties,
   the body rotation vector `bodyRotVec`, entrywise time differentiation `hasDerivAt_eulerZYX`, and
   the kinematic skew-matrix and axial-vector identities
   `transpose_eulerZYX_mul_deriv_eq_crossProductMatrix` and `bodyAngularVel_eulerZYX`.
4. **Positions, velocities, inertia, energies, and Lagrangian**: `wheelCenter`, `rodEndpoint`,
   rod-length invariance `norm_rodEndpoint_sub_wheelCenter`, `diskInertia` and its positive
   definiteness, exact velocity vectors `wheelCenterVel` and `rodEndpointVel` verified by
   `hasDerivAt_wheelCenter` and `hasDerivAt_rodEndpoint`, `kineticEnergy`, `potentialEnergy`,
   `lagrangian`, the full 9-line symbolic expansion `lagrangian_eq_expanded`, the cyclic-coordinate
   reduction `lagrangian_eq_simplified` and `lagrangian_congr_cyclic`, and sharp kinetic-energy
   positive definiteness away from gimbal lock (`kineticEnergy_eq_zero_iff`) together with a
   explicit gimbal-lock kernel witness (`kineticEnergy_gimbalLock_eq_zero`).

## Main declarations

- **Parameters**: `Papers.arxiv_2401_08666.RodwheelParams`,
  `Papers.arxiv_2401_08666.RodwheelParams.IsPhysical`,
  `Papers.arxiv_2401_08666.benchmarkParams`,
  `Papers.arxiv_2401_08666.benchmarkParams_isPhysical`.
- **Coordinates and state**: `Papers.arxiv_2401_08666.coordOfState`,
  `Papers.arxiv_2401_08666.angVelOfState`, `Papers.arxiv_2401_08666.mkState`,
  `Papers.arxiv_2401_08666.coordOfState_mkState`,
  `Papers.arxiv_2401_08666.angVelOfState_mkState`,
  `Papers.arxiv_2401_08666.mkState_coordOfState_angVelOfState`.
- **Orientation and angular velocity**: `Papers.arxiv_2401_08666.eulerZYX`,
  `Papers.arxiv_2401_08666.eulerZYX_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2401_08666.bodyRotVec`, `Papers.arxiv_2401_08666.hasDerivAt_eulerZYX`,
  `Papers.arxiv_2401_08666.transpose_eulerZYX_mul_deriv_eq_crossProductMatrix`,
  `Papers.arxiv_2401_08666.bodyAngularVel_eulerZYX`,
  `Papers.arxiv_2401_08666.bodyRotVec_norm_yz_sq`.
- **Kinematics and Lagrangian**: `Papers.arxiv_2401_08666.wheelCenter`,
  `Papers.arxiv_2401_08666.rodEndpoint`,
  `Papers.arxiv_2401_08666.norm_rodEndpoint_sub_wheelCenter`,
  `Papers.arxiv_2401_08666.diskInertia`, `Papers.arxiv_2401_08666.diskInertia_posDef`,
  `Papers.arxiv_2401_08666.wheelCenterVel`, `Papers.arxiv_2401_08666.rodEndpointVel`,
  `Papers.arxiv_2401_08666.hasDerivAt_wheelCenter`,
  `Papers.arxiv_2401_08666.hasDerivAt_rodEndpoint`,
  `Papers.arxiv_2401_08666.kineticEnergy`, `Papers.arxiv_2401_08666.potentialEnergy`,
  `Papers.arxiv_2401_08666.lagrangian`, `Papers.arxiv_2401_08666.lagrangian_eq_expanded`,
  `Papers.arxiv_2401_08666.lagrangian_eq_simplified`,
  `Papers.arxiv_2401_08666.lagrangian_congr_cyclic`,
  `Papers.arxiv_2401_08666.kineticEnergy_nonneg`,
  `Papers.arxiv_2401_08666.kineticEnergy_eq_zero_iff`,
  `Papers.arxiv_2401_08666.kineticEnergy_pos_of_ne_zero`,
  `Papers.arxiv_2401_08666.kineticEnergy_gimbalLock_eq_zero`.

## Source correspondence

From `rodwheel.tex` (`arXiv:2401.08666v1`):
- Section 1 & Section 3.1: physical parameters
  $(m, g, r, \mu, \ell) = (5, 9.81, 1, 1, 2)$ (`RodwheelParams`, `benchmarkParams`).
- Section 2.1: state vector $\mathbf{x} \in \mathbb{R}^{10}$ and generalized
  coordinates $\mathbf{q} \in \mathbb{R}^6$ (`coordOfState`, `angVelOfState`, `mkState`).
- Section 2.2: orientation matrix $\mathbf{R}_{\mathrm{euler}}(\varphi,\theta,\psi)$ and body
  rotation vector $\boldsymbol{\omega}_r$ from $\mathbf{R}^\top \dot{\mathbf{R}}$
  (`eulerZYX`, `bodyRotVec`, `hasDerivAt_eulerZYX`,
  `transpose_eulerZYX_mul_deriv_eq_crossProductMatrix`, `bodyAngularVel_eulerZYX`).
- Section 2.3: wheel center $\mathbf{c}$, rod endpoint $\mathbf{s}$, disk inertia $\mathbf{I}$,
  kinetic energy $E_K$, potential energy $E_p$, and expanded Lagrangian
  $\mathcal{L}(\mathbf{q},\dot{\mathbf{q}})$ (`wheelCenter`, `rodEndpoint`, `diskInertia`,
  `wheelCenterVel`, `rodEndpointVel`, `kineticEnergy`, `potentialEnergy`, `lagrangian`,
  `lagrangian_eq_expanded`, `lagrangian_eq_simplified`).

## Formalization Notes

Two minor symbolic-code vs. display discrepancies in Section 2.3 of `arXiv:2401.08666v1` are noted:
1. The prose display $\mathbf{s} = \mathbf{c} + \mathbf{R}_{\mathrm{euler}}(\beta,\theta,\psi)$
   omits the body-frame rod vector $(0, 0, \ell)^\top$ multiplied on the right of
   $\mathbf{R}_{\mathrm{euler}}(\beta,\theta,\psi)$ in the accompanying symbolic definition
   `s = Reuler(β,θ,ψ) * Matrix([[0],[0],[l]]) + c` and in the expanded Lagrangian; `rodEndpoint`
   formalizes $\mathbf{c} + \mathbf{R}_{\mathrm{euler}}(\beta,\theta,\psi)(0, 0, \ell)^\top$.
2. In the symbolic potential-energy expression `Ep = m * g * c3 + μ * s[2]` and the corresponding
   expanded Lagrangian term $-\mu(\ell\cos\beta + r)\cos\theta$, the gravitational factor $g$ is
   omitted on the rod-mass term $\mu s_3$; `potentialEnergy` and `lagrangian` follow the compiled
   symbolic formula verbatim so `lagrangian_eq_expanded` matches the displayed Lagrangian.
-/

@[expose] public section

namespace Papers.arxiv_2401_08666

open Matrix
open scoped Matrix

/-! ### 1. Physical parameters of the rodwheel -/

section Parameters

/-- Physical parameters $(m, g, r, \mu, \ell)$ of a rodwheel consisting of a rolling homogeneous
disk of mass `mass` and radius `radius` in gravitational field `gravity`, carrying a massless rod
of length `rodLength` with tip point-mass `rodMass`. -/
@[ext]
structure RodwheelParams where
  /-- Mass $m$ of the rolling disk. -/
  mass : ℝ
  /-- Gravitational acceleration $g$. -/
  gravity : ℝ
  /-- Radius $r$ of the rolling disk. -/
  radius : ℝ
  /-- Point mass $\mu$ concentrated at the tip of the rod. -/
  rodMass : ℝ
  /-- Distance $\ell$ from the wheel center to the rod tip mass. -/
  rodLength : ℝ

namespace RodwheelParams

/-- Physicality predicate requiring all five rodwheel parameters $(m, g, r, \mu, \ell)$ to be
strictly positive. -/
def IsPhysical (p : RodwheelParams) : Prop :=
  0 < p.mass ∧ 0 < p.gravity ∧ 0 < p.radius ∧ 0 < p.rodMass ∧ 0 < p.rodLength

/-- Definitional expansion of `RodwheelParams.IsPhysical`. -/
theorem isPhysical_def (p : RodwheelParams) :
    p.IsPhysical =
      (0 < p.mass ∧ 0 < p.gravity ∧ 0 < p.radius ∧ 0 < p.rodMass ∧ 0 < p.rodLength) := rfl

@[simp, grind =]
theorem isPhysical_iff (p : RodwheelParams) :
    p.IsPhysical ↔
      0 < p.mass ∧ 0 < p.gravity ∧ 0 < p.radius ∧ 0 < p.rodMass ∧ 0 < p.rodLength := Iff.rfl

namespace IsPhysical

/-- Strict positivity of the disk mass $m$. -/
theorem mass_pos {p : RodwheelParams} (hp : p.IsPhysical) : 0 < p.mass := hp.1

/-- Strict positivity of the gravitational acceleration $g$. -/
theorem gravity_pos {p : RodwheelParams} (hp : p.IsPhysical) : 0 < p.gravity := hp.2.1

/-- Strict positivity of the disk radius $r$. -/
theorem radius_pos {p : RodwheelParams} (hp : p.IsPhysical) : 0 < p.radius := hp.2.2.1

/-- Strict positivity of the rod tip mass $\mu$. -/
theorem rodMass_pos {p : RodwheelParams} (hp : p.IsPhysical) : 0 < p.rodMass := hp.2.2.2.1

/-- Strict positivity of the rod length $\ell$. -/
theorem rodLength_pos {p : RodwheelParams} (hp : p.IsPhysical) : 0 < p.rodLength := hp.2.2.2.2

/-- Nonvanishing of the disk mass $m$ under `IsPhysical`. -/
theorem mass_ne_zero {p : RodwheelParams} (hp : p.IsPhysical) : p.mass ≠ 0 := hp.mass_pos.ne'

/-- Nonvanishing of the gravitational acceleration $g$ under `IsPhysical`. -/
theorem gravity_ne_zero {p : RodwheelParams} (hp : p.IsPhysical) : p.gravity ≠ 0 :=
  hp.gravity_pos.ne'

/-- Nonvanishing of the disk radius $r$ under `IsPhysical`. -/
theorem radius_ne_zero {p : RodwheelParams} (hp : p.IsPhysical) : p.radius ≠ 0 :=
  hp.radius_pos.ne'

/-- Nonvanishing of the rod tip mass $\mu$ under `IsPhysical`. -/
theorem rodMass_ne_zero {p : RodwheelParams} (hp : p.IsPhysical) : p.rodMass ≠ 0 :=
  hp.rodMass_pos.ne'

/-- Nonvanishing of the rod length $\ell$ under `IsPhysical`. -/
theorem rodLength_ne_zero {p : RodwheelParams} (hp : p.IsPhysical) : p.rodLength ≠ 0 :=
  hp.rodLength_pos.ne'

end IsPhysical

/-- Disk mass positivity projection from `RodwheelParams.IsPhysical`. -/
theorem mass_pos {p : RodwheelParams} (hp : p.IsPhysical) : 0 < p.mass := hp.mass_pos

/-- Gravity positivity projection from `RodwheelParams.IsPhysical`. -/
theorem gravity_pos {p : RodwheelParams} (hp : p.IsPhysical) : 0 < p.gravity := hp.gravity_pos

/-- Disk radius positivity projection from `RodwheelParams.IsPhysical`. -/
theorem radius_pos {p : RodwheelParams} (hp : p.IsPhysical) : 0 < p.radius := hp.radius_pos

/-- Rod tip mass positivity projection from `RodwheelParams.IsPhysical`. -/
theorem rodMass_pos {p : RodwheelParams} (hp : p.IsPhysical) : 0 < p.rodMass := hp.rodMass_pos

/-- Rod length positivity projection from `RodwheelParams.IsPhysical`. -/
theorem rodLength_pos {p : RodwheelParams} (hp : p.IsPhysical) : 0 < p.rodLength :=
  hp.rodLength_pos

/-- Disk mass nonvanishing projection from `RodwheelParams.IsPhysical`. -/
theorem mass_ne_zero {p : RodwheelParams} (hp : p.IsPhysical) : p.mass ≠ 0 := hp.mass_ne_zero

/-- Disk radius nonvanishing projection from `RodwheelParams.IsPhysical`. -/
theorem radius_ne_zero {p : RodwheelParams} (hp : p.IsPhysical) : p.radius ≠ 0 :=
  hp.radius_ne_zero

/-- Rod tip mass nonvanishing projection from `RodwheelParams.IsPhysical`. -/
theorem rodMass_ne_zero {p : RodwheelParams} (hp : p.IsPhysical) : p.rodMass ≠ 0 :=
  hp.rodMass_ne_zero

/-- Rod length nonvanishing projection from `RodwheelParams.IsPhysical`. -/
theorem rodLength_ne_zero {p : RodwheelParams} (hp : p.IsPhysical) : p.rodLength ≠ 0 :=
  hp.rodLength_ne_zero

end RodwheelParams

/-- Benchmark numerical rodwheel parameters $(m, g, r, \mu, \ell) = (5, 9.81, 1, 1, 2)$. -/
noncomputable def benchmarkParams : RodwheelParams :=
  ⟨5, 981 / 100, 1, 1, 2⟩

/-- Definitional expansion of `benchmarkParams`. -/
theorem benchmarkParams_def :
    benchmarkParams = RodwheelParams.mk 5 (981 / 100) 1 1 2 := rfl

@[simp, grind =]
theorem benchmarkParams_mass : benchmarkParams.mass = 5 := rfl

@[simp, grind =]
theorem benchmarkParams_gravity : benchmarkParams.gravity = 981 / 100 := rfl

@[simp, grind =]
theorem benchmarkParams_radius : benchmarkParams.radius = 1 := rfl

@[simp, grind =]
theorem benchmarkParams_rodMass : benchmarkParams.rodMass = 1 := rfl

@[simp, grind =]
theorem benchmarkParams_rodLength : benchmarkParams.rodLength = 2 := rfl

/-- The benchmark parameter tuple $(5, 9.81, 1, 1, 2)$ satisfies `RodwheelParams.IsPhysical`. -/
theorem benchmarkParams_isPhysical : benchmarkParams.IsPhysical := by
  simp only [RodwheelParams.isPhysical_iff, benchmarkParams_mass, benchmarkParams_gravity,
    benchmarkParams_radius, benchmarkParams_rodMass, benchmarkParams_rodLength]
  norm_num

end Parameters

/-! ### 2. State vector and generalized coordinates -/

section StateCoordinates

/-- Extracts the 6 generalized coordinates $\mathbf{q} = (c_1, c_2, \varphi, \theta, \psi, \beta)$
from the 10-dimensional state vector
$\mathbf{x} = (c_1, c_2, \varphi, \theta, \psi, \beta,
\dot{\varphi}, \dot{\theta}, \dot{\psi}, \dot{\beta})$. -/
def coordOfState (x : Fin 10 → ℝ) : Fin 6 → ℝ :=
  ![x 0, x 1, x 2, x 3, x 4, x 5]

/-- Definitional expansion of `coordOfState`. -/
theorem coordOfState_def (x : Fin 10 → ℝ) :
    coordOfState x = ![x 0, x 1, x 2, x 3, x 4, x 5] := rfl

@[simp, grind =]
theorem coordOfState_zero (x : Fin 10 → ℝ) : coordOfState x 0 = x 0 := rfl

@[simp, grind =]
theorem coordOfState_one (x : Fin 10 → ℝ) : coordOfState x 1 = x 1 := rfl

@[simp, grind =]
theorem coordOfState_two (x : Fin 10 → ℝ) : coordOfState x 2 = x 2 := rfl

@[simp, grind =]
theorem coordOfState_three (x : Fin 10 → ℝ) : coordOfState x 3 = x 3 := rfl

@[simp, grind =]
theorem coordOfState_four (x : Fin 10 → ℝ) : coordOfState x 4 = x 4 := rfl

@[simp, grind =]
theorem coordOfState_five (x : Fin 10 → ℝ) : coordOfState x 5 = x 5 := rfl

/-- Uniform index formula for `coordOfState`. -/
theorem coordOfState_apply (x : Fin 10 → ℝ) (i : Fin 6) :
    coordOfState x i = x (Fin.castLE (by decide) i) := by
  fin_cases i <;> rfl

/-- Extracts the 4 angular-rate coordinates
$\boldsymbol{\omega} = (\dot{\varphi}, \dot{\theta}, \dot{\psi}, \dot{\beta})$ from the
10-dimensional state vector $\mathbf{x}$. -/
def angVelOfState (x : Fin 10 → ℝ) : Fin 4 → ℝ :=
  ![x 6, x 7, x 8, x 9]

/-- Definitional expansion of `angVelOfState`. -/
theorem angVelOfState_def (x : Fin 10 → ℝ) :
    angVelOfState x = ![x 6, x 7, x 8, x 9] := rfl

@[simp, grind =]
theorem angVelOfState_zero (x : Fin 10 → ℝ) : angVelOfState x 0 = x 6 := rfl

@[simp, grind =]
theorem angVelOfState_one (x : Fin 10 → ℝ) : angVelOfState x 1 = x 7 := rfl

@[simp, grind =]
theorem angVelOfState_two (x : Fin 10 → ℝ) : angVelOfState x 2 = x 8 := rfl

@[simp, grind =]
theorem angVelOfState_three (x : Fin 10 → ℝ) : angVelOfState x 3 = x 9 := rfl

/-- Uniform index formula for `angVelOfState`. -/
theorem angVelOfState_apply (x : Fin 10 → ℝ) (i : Fin 4) :
    angVelOfState x i = x ⟨i.1 + 6, by omega⟩ := by
  fin_cases i <;> rfl

/-- Assembles a 10-dimensional state vector $\mathbf{x}$ from generalized coordinates
$\mathbf{q} = (c_1, c_2, \varphi, \theta, \psi, \beta)$ and angular rates
$\boldsymbol{\omega} = (\dot{\varphi}, \dot{\theta}, \dot{\psi}, \dot{\beta})$. -/
def mkState (q : Fin 6 → ℝ) (ω : Fin 4 → ℝ) : Fin 10 → ℝ :=
  ![q 0, q 1, q 2, q 3, q 4, q 5, ω 0, ω 1, ω 2, ω 3]

/-- Definitional expansion of `mkState`. -/
theorem mkState_def (q : Fin 6 → ℝ) (ω : Fin 4 → ℝ) :
    mkState q ω = ![q 0, q 1, q 2, q 3, q 4, q 5, ω 0, ω 1, ω 2, ω 3] := rfl

@[simp, grind =]
theorem mkState_zero (q : Fin 6 → ℝ) (ω : Fin 4 → ℝ) : mkState q ω 0 = q 0 := rfl

@[simp, grind =]
theorem mkState_one (q : Fin 6 → ℝ) (ω : Fin 4 → ℝ) : mkState q ω 1 = q 1 := rfl

@[simp, grind =]
theorem mkState_two (q : Fin 6 → ℝ) (ω : Fin 4 → ℝ) : mkState q ω 2 = q 2 := rfl

@[simp, grind =]
theorem mkState_three (q : Fin 6 → ℝ) (ω : Fin 4 → ℝ) : mkState q ω 3 = q 3 := rfl

@[simp, grind =]
theorem mkState_four (q : Fin 6 → ℝ) (ω : Fin 4 → ℝ) : mkState q ω 4 = q 4 := rfl

@[simp, grind =]
theorem mkState_five (q : Fin 6 → ℝ) (ω : Fin 4 → ℝ) : mkState q ω 5 = q 5 := rfl

@[simp, grind =]
theorem mkState_six (q : Fin 6 → ℝ) (ω : Fin 4 → ℝ) : mkState q ω 6 = ω 0 := rfl

@[simp, grind =]
theorem mkState_seven (q : Fin 6 → ℝ) (ω : Fin 4 → ℝ) : mkState q ω 7 = ω 1 := rfl

@[simp, grind =]
theorem mkState_eight (q : Fin 6 → ℝ) (ω : Fin 4 → ℝ) : mkState q ω 8 = ω 2 := rfl

@[simp, grind =]
theorem mkState_nine (q : Fin 6 → ℝ) (ω : Fin 4 → ℝ) : mkState q ω 9 = ω 3 := rfl

/-- Extracting generalized coordinates after `mkState` recovers `q`. -/
@[simp, grind =]
theorem coordOfState_mkState (q : Fin 6 → ℝ) (ω : Fin 4 → ℝ) :
    coordOfState (mkState q ω) = q := by
  ext i; fin_cases i <;> rfl

/-- Extracting angular velocities after `mkState` recovers `ω`. -/
@[simp, grind =]
theorem angVelOfState_mkState (q : Fin 6 → ℝ) (ω : Fin 4 → ℝ) :
    angVelOfState (mkState q ω) = ω := by
  ext i; fin_cases i <;> rfl

/-- Reassembling `coordOfState x` and `angVelOfState x` via `mkState` recovers `x`. -/
@[simp, grind =]
theorem mkState_coordOfState_angVelOfState (x : Fin 10 → ℝ) :
    mkState (coordOfState x) (angVelOfState x) = x := by
  ext i; fin_cases i <;> rfl

end StateCoordinates

/-! ### 3. Z-Y-X Euler orientation matrix and body angular velocity -/

section OrientationKinematics

/-- The $Z$–$Y$–$X$ Tait–Bryan orientation matrix
$\mathbf{R}_{\mathrm{euler}}(\varphi, \theta, \psi) =
\mathbf{R}_z(\psi)\,\mathbf{R}_y(\theta)\,\mathbf{R}_x(\varphi)$ of the disk for spin angle
`φ`, stand (tilt) angle `θ`, and heading angle `ψ`. -/
noncomputable def eulerZYX (φ θ ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Dynamics.rotMatZ ψ * Dynamics.rotMatY θ * Dynamics.rotMatX φ

/-- Definitional expansion of `eulerZYX`. -/
theorem eulerZYX_def (φ θ ψ : ℝ) :
    eulerZYX φ θ ψ = Dynamics.rotMatZ ψ * Dynamics.rotMatY θ * Dynamics.rotMatX φ := rfl

/-- Explicit entrywise trigonometric formula for `eulerZYX φ θ ψ`. -/
@[simp, grind =]
theorem eulerZYX_apply (φ θ ψ : ℝ) (i j : Fin 3) :
    eulerZYX φ θ ψ i j = match i, j with
      | 0, 0 => Real.cos ψ * Real.cos θ
      | 0, 1 => -Real.sin ψ * Real.cos φ + Real.cos ψ * Real.sin θ * Real.sin φ
      | 0, 2 => Real.sin ψ * Real.sin φ + Real.cos ψ * Real.sin θ * Real.cos φ
      | 1, 0 => Real.sin ψ * Real.cos θ
      | 1, 1 => Real.cos ψ * Real.cos φ + Real.sin ψ * Real.sin θ * Real.sin φ
      | 1, 2 => -Real.cos ψ * Real.sin φ + Real.sin ψ * Real.sin θ * Real.cos φ
      | 2, 0 => -Real.sin θ
      | 2, 1 => Real.cos θ * Real.sin φ
      | 2, 2 => Real.cos θ * Real.cos φ := by
  rw [eulerZYX_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Dynamics.rotMatZ_apply,
      Dynamics.rotMatY_apply, Dynamics.rotMatX_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue] <;>
    ring

/-- At zero Euler angles, `eulerZYX 0 0 0` is the $3 \times 3$ identity matrix. -/
@[simp]
theorem eulerZYX_zero : eulerZYX 0 0 0 = 1 := by
  rw [eulerZYX_def, Dynamics.rotMatZ_zero, Dynamics.rotMatY_zero, Dynamics.rotMatX_zero,
    Matrix.mul_one, Matrix.mul_one]

/-- Every orientation matrix `eulerZYX φ θ ψ` lies in $\mathrm{SO}(3)$. -/
theorem eulerZYX_mem_specialOrthogonalGroup (φ θ ψ : ℝ) :
    eulerZYX φ θ ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (Dynamics.rotMatZ_mem_specialOrthogonalGroup ψ)
      (Dynamics.rotMatY_mem_specialOrthogonalGroup θ))
    (Dynamics.rotMatX_mem_specialOrthogonalGroup φ)

/-- Right orthogonality of `eulerZYX φ θ ψ`: `R * Rᵀ = 1`. -/
theorem eulerZYX_mul_transpose (φ θ ψ : ℝ) :
    eulerZYX φ θ ψ * (eulerZYX φ θ ψ)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff _ _).mp (eulerZYX_mem_specialOrthogonalGroup φ θ ψ).1

/-- Left orthogonality of `eulerZYX φ θ ψ`: `Rᵀ * R = 1`. -/
theorem transpose_mul_eulerZYX (φ θ ψ : ℝ) :
    (eulerZYX φ θ ψ)ᵀ * eulerZYX φ θ ψ = 1 :=
  (Matrix.mem_orthogonalGroup_iff' _ _).mp (eulerZYX_mem_specialOrthogonalGroup φ θ ψ).1

/-- Every orientation matrix `eulerZYX φ θ ψ` has unit determinant. -/
theorem det_eulerZYX (φ θ ψ : ℝ) : (eulerZYX φ θ ψ).det = 1 :=
  (eulerZYX_mem_specialOrthogonalGroup φ θ ψ).2

/-- Body-frame angular velocity vector $\boldsymbol{\omega}_r$ associated with the $Z$–$Y$–$X$
Euler angles $(\varphi, \theta, \psi)$ and their time derivatives
$(\dot{\varphi}, \dot{\theta}, \dot{\psi})$. -/
noncomputable def bodyRotVec (φ θ dφ dθ dψ : ℝ) : Fin 3 → ℝ :=
  ![dφ - dψ * Real.sin θ,
    dθ * Real.cos φ + dψ * Real.cos θ * Real.sin φ,
    -dθ * Real.sin φ + dψ * Real.cos θ * Real.cos φ]

/-- Definitional expansion of `bodyRotVec`. -/
theorem bodyRotVec_def (φ θ dφ dθ dψ : ℝ) :
    bodyRotVec φ θ dφ dθ dψ =
      ![dφ - dψ * Real.sin θ,
        dθ * Real.cos φ + dψ * Real.cos θ * Real.sin φ,
        -dθ * Real.sin φ + dψ * Real.cos θ * Real.cos φ] := rfl

@[simp, grind =]
theorem bodyRotVec_zero (φ θ dφ dθ dψ : ℝ) :
    bodyRotVec φ θ dφ dθ dψ 0 = dφ - dψ * Real.sin θ := rfl

@[simp, grind =]
theorem bodyRotVec_one (φ θ dφ dθ dψ : ℝ) :
    bodyRotVec φ θ dφ dθ dψ 1 = dθ * Real.cos φ + dψ * Real.cos θ * Real.sin φ := rfl

@[simp, grind =]
theorem bodyRotVec_two (φ θ dφ dθ dψ : ℝ) :
    bodyRotVec φ θ dφ dθ dψ 2 = -dθ * Real.sin φ + dψ * Real.cos θ * Real.cos φ := rfl

@[simp]
theorem bodyRotVec_zero_rates (φ θ : ℝ) : bodyRotVec φ θ 0 0 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Spin-angle invariance of the squared norm in the $(1, 2)$ plane of `bodyRotVec`:
$\omega_{r2}^2 + \omega_{r3}^2 = \dot{\theta}^2 + \dot{\psi}^2 \cos^2 \theta$. -/
theorem bodyRotVec_norm_yz_sq (φ θ dφ dθ dψ : ℝ) :
    (bodyRotVec φ θ dφ dθ dψ 1) ^ 2 + (bodyRotVec φ θ dφ dθ dψ 2) ^ 2 =
      dθ ^ 2 + dψ ^ 2 * Real.cos θ ^ 2 := by
  simp only [bodyRotVec_one, bodyRotVec_two]
  linear_combination (dθ ^ 2 + dψ ^ 2 * Real.cos θ ^ 2) * Real.sin_sq_add_cos_sq φ

private lemma hasDerivAt_mul_entry {m k n : Type*} [Fintype k]
    {A : ℝ → Matrix m k ℝ} {B : ℝ → Matrix k n ℝ} {A' : Matrix m k ℝ} {B' : Matrix k n ℝ}
    {t : ℝ} (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun s ↦ B s i j) (B' i j) t) (i : m) (j : n) :
    HasDerivAt (fun s ↦ (A s * B s) i j) ((A' * B t + A t * B') i j) t := by
  simp only [Matrix.mul_apply]
  refine (HasDerivAt.fun_sum fun r _ ↦ (hA i r).mul (hB r j)).congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

private lemma crossProductMatrix_mul_of_mem_so {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    TauCeti.crossProductMatrix ℝ u * U = U * TauCeti.crossProductMatrix ℝ (Uᵀ *ᵥ u) := by
  rw [← Dynamics.transpose_mul_crossProductMatrix_mul_of_mem_specialOrthogonalGroup hU u,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff _ _).mp hU.1, Matrix.one_mul]

/-- Entrywise time derivative of the $Z$–$Y$–$X$ orientation matrix along differentiable angle
trajectories `φ`, `θ`, `ψ`: $\dot{\mathbf{R}} = \mathbf{R}\,\widehat{\boldsymbol{\omega}_r}$. -/
theorem hasDerivAt_eulerZYX {φ θ ψ : ℝ → ℝ} {dφ dθ dψ t : ℝ}
    (hφ : HasDerivAt φ dφ t) (hθ : HasDerivAt θ dθ t) (hψ : HasDerivAt ψ dψ t)
    (i j : Fin 3) :
    HasDerivAt (fun s ↦ eulerZYX (φ s) (θ s) (ψ s) i j)
      ((eulerZYX (φ t) (θ t) (ψ t) *
        TauCeti.crossProductMatrix ℝ (bodyRotVec (φ t) (θ t) dφ dθ dψ)) i j) t := by
  let D : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ Dynamics.rotMatZ (ψ s)
  let C : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ Dynamics.rotMatY (θ s)
  let B : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ Dynamics.rotMatX (φ s)
  let D' : Matrix (Fin 3) (Fin 3) ℝ :=
    D t * TauCeti.crossProductMatrix ℝ (dψ • ![0, 0, 1])
  let C' : Matrix (Fin 3) (Fin 3) ℝ :=
    C t * TauCeti.crossProductMatrix ℝ (dθ • ![0, 1, 0])
  let B' : Matrix (Fin 3) (Fin 3) ℝ :=
    B t * TauCeti.crossProductMatrix ℝ (dφ • ![1, 0, 0])
  have hD : ∀ a b, HasDerivAt (fun s ↦ D s a b) (D' a b) t := fun a b ↦ by
    refine ((Dynamics.hasDerivAt_rotMatZ (ψ t) a b).comp t hψ).congr_deriv ?_
    simp only [D', D, map_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm dψ]
  have hC : ∀ a b, HasDerivAt (fun s ↦ C s a b) (C' a b) t := fun a b ↦ by
    refine ((Dynamics.hasDerivAt_rotMatY (θ t) a b).comp t hθ).congr_deriv ?_
    simp only [C', C, map_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm dθ]
  have hB : ∀ a b, HasDerivAt (fun s ↦ B s a b) (B' a b) t := fun a b ↦ by
    refine ((Dynamics.hasDerivAt_rotMatX (φ t) a b).comp t hφ).congr_deriv ?_
    simp only [B', B, map_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm dφ]
  have hDCB := hasDerivAt_mul_entry (hasDerivAt_mul_entry hD hC) hB i j
  refine hDCB.congr_deriv ?_
  have hCB_SO : C t * B t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (Dynamics.rotMatY_mem_specialOrthogonalGroup (θ t))
      (Dynamics.rotMatX_mem_specialOrthogonalGroup (φ t))
  have hB_SO : B t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Dynamics.rotMatX_mem_specialOrthogonalGroup (φ t)
  have h1 : D' * C t * B t = D t * C t * B t *
      TauCeti.crossProductMatrix ℝ ((C t * B t)ᵀ *ᵥ (dψ • ![0, 0, 1])) := by
    calc
      D' * C t * B t = D t * (TauCeti.crossProductMatrix ℝ (dψ • ![0, 0, 1]) * (C t * B t)) := by
        simp only [D', Matrix.mul_assoc]
      _ = D t * ((C t * B t) *
          TauCeti.crossProductMatrix ℝ ((C t * B t)ᵀ *ᵥ (dψ • ![0, 0, 1]))) := by
        rw [crossProductMatrix_mul_of_mem_so hCB_SO]
      _ = D t * C t * B t *
          TauCeti.crossProductMatrix ℝ ((C t * B t)ᵀ *ᵥ (dψ • ![0, 0, 1])) := by
        simp only [Matrix.mul_assoc]
  have h2 : D t * C' * B t = D t * C t * B t *
      TauCeti.crossProductMatrix ℝ ((B t)ᵀ *ᵥ (dθ • ![0, 1, 0])) := by
    calc
      D t * C' * B t = D t * C t * (TauCeti.crossProductMatrix ℝ (dθ • ![0, 1, 0]) * B t) := by
        simp only [C', Matrix.mul_assoc]
      _ = D t * C t * (B t * TauCeti.crossProductMatrix ℝ ((B t)ᵀ *ᵥ (dθ • ![0, 1, 0]))) := by
        rw [crossProductMatrix_mul_of_mem_so hB_SO]
      _ = D t * C t * B t *
          TauCeti.crossProductMatrix ℝ ((B t)ᵀ *ᵥ (dθ • ![0, 1, 0])) := by
        simp only [Matrix.mul_assoc]
  have h3 : D t * C t * B' = D t * C t * B t * TauCeti.crossProductMatrix ℝ (dφ • ![1, 0, 0]) := by
    simp only [B', Matrix.mul_assoc]
  have hvec : (C t * B t)ᵀ *ᵥ (dψ • ![0, 0, 1]) + (B t)ᵀ *ᵥ (dθ • ![0, 1, 0]) +
      dφ • ![1, 0, 0] = bodyRotVec (φ t) (θ t) dφ dθ dψ := by
    ext k
    fin_cases k <;>
      simp only [C, B, Matrix.transpose_mul, Dynamics.rotMatY_transpose,
        Dynamics.rotMatX_transpose, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, Dynamics.rotMatY_apply,
        Dynamics.rotMatX_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Real.cos_neg, Real.sin_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, bodyRotVec_zero, bodyRotVec_one, bodyRotVec_two] <;>
      ring
  have hmat : (D' * C t + D t * C') * B t + D t * C t * B' =
      eulerZYX (φ t) (θ t) (ψ t) *
        TauCeti.crossProductMatrix ℝ (bodyRotVec (φ t) (θ t) dφ dθ dψ) := by
    rw [Matrix.add_mul, h1, h2, h3, ← Matrix.mul_add, ← Matrix.mul_add, ← map_add, ← map_add,
      hvec, eulerZYX_def]
  exact congrFun₂ hmat i j

/-- Matrix entrywise derivative formula
$\dot{\mathbf{R}} = \mathbf{R}\,\widehat{\boldsymbol{\omega}_r}$ for `eulerZYX`. -/
theorem matrixEntryDeriv_eulerZYX {φ θ ψ : ℝ → ℝ} {dφ dθ dψ t : ℝ}
    (hφ : HasDerivAt φ dφ t) (hθ : HasDerivAt θ dθ t) (hψ : HasDerivAt ψ dψ t) :
    Dynamics.matrixEntryDeriv (fun s ↦ eulerZYX (φ s) (θ s) (ψ s)) t =
      eulerZYX (φ t) (θ t) (ψ t) *
        TauCeti.crossProductMatrix ℝ (bodyRotVec (φ t) (θ t) dφ dθ dψ) :=
  Dynamics.matrixEntryDeriv_eq (hasDerivAt_eulerZYX hφ hθ hψ)

/-- Kinematic skew-symmetric matrix identity
$\mathbf{R}^\top \dot{\mathbf{R}} = \widehat{\boldsymbol{\omega}_r}$ along differentiable
$Z$–$Y$–$X$ Euler-angle trajectories. -/
theorem transpose_eulerZYX_mul_deriv_eq_crossProductMatrix {φ θ ψ : ℝ → ℝ} {dφ dθ dψ t : ℝ}
    (hφ : HasDerivAt φ dφ t) (hθ : HasDerivAt θ dθ t) (hψ : HasDerivAt ψ dψ t) :
    (eulerZYX (φ t) (θ t) (ψ t))ᵀ *
        Dynamics.matrixEntryDeriv (fun s ↦ eulerZYX (φ s) (θ s) (ψ s)) t =
      TauCeti.crossProductMatrix ℝ (bodyRotVec (φ t) (θ t) dφ dθ dψ) := by
  rw [matrixEntryDeriv_eulerZYX hφ hθ hψ, ← Matrix.mul_assoc, transpose_mul_eulerZYX,
    Matrix.one_mul]

/-- Axial-vector extraction `Dynamics.bodyAngularVel` applied to `eulerZYX` recovers
`bodyRotVec (φ t) (θ t) dφ dθ dψ`. -/
theorem bodyAngularVel_eulerZYX {φ θ ψ : ℝ → ℝ} {dφ dθ dψ t : ℝ}
    (hφ : HasDerivAt φ dφ t) (hθ : HasDerivAt θ dθ t) (hψ : HasDerivAt ψ dψ t) :
    Dynamics.bodyAngularVel (eulerZYX (φ t) (θ t) (ψ t))
        (Dynamics.matrixEntryDeriv (fun s ↦ eulerZYX (φ s) (θ s) (ψ s)) t) =
      bodyRotVec (φ t) (θ t) dφ dθ dψ :=
  Dynamics.bodyAngularVel_of_eq_mul_crossProductMatrix
    (eulerZYX_mem_specialOrthogonalGroup (φ t) (θ t) (ψ t)).1
    (matrixEntryDeriv_eulerZYX hφ hθ hψ)

end OrientationKinematics

/-! ### 4. Spatial positions, velocities, inertia matrix, energies, and Lagrangian -/

section PositionsAndLagrangian

/-- Spatial position $\mathbf{c} = (c_1, c_2, r \cos\theta) \in \mathbb{R}^3$ of the center of the
wheel. -/
noncomputable def wheelCenter (p : RodwheelParams) (q : Fin 6 → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![q 0, q 1, p.radius * Real.cos (q 3)]

/-- Definitional expansion of `wheelCenter`. -/
theorem wheelCenter_def (p : RodwheelParams) (q : Fin 6 → ℝ) :
    wheelCenter p q = WithLp.toLp 2 ![q 0, q 1, p.radius * Real.cos (q 3)] := rfl

@[simp, grind =]
theorem wheelCenter_zero (p : RodwheelParams) (q : Fin 6 → ℝ) :
    wheelCenter p q 0 = q 0 := rfl

@[simp, grind =]
theorem wheelCenter_one (p : RodwheelParams) (q : Fin 6 → ℝ) :
    wheelCenter p q 1 = q 1 := rfl

@[simp, grind =]
theorem wheelCenter_two (p : RodwheelParams) (q : Fin 6 → ℝ) :
    wheelCenter p q 2 = p.radius * Real.cos (q 3) := rfl

/-- Spatial position $\mathbf{s} = \mathbf{c} + \mathbf{R}_{\mathrm{euler}}(\beta,\theta,\psi)
(0, 0, \ell)^\top \in \mathbb{R}^3$ of the rod tip mass. -/
noncomputable def rodEndpoint (p : RodwheelParams) (q : Fin 6 → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  wheelCenter p q + WithLp.toLp 2 (eulerZYX (q 5) (q 3) (q 4) *ᵥ ![0, 0, p.rodLength])

/-- Definitional expansion of `rodEndpoint`. -/
theorem rodEndpoint_def (p : RodwheelParams) (q : Fin 6 → ℝ) :
    rodEndpoint p q =
      wheelCenter p q + WithLp.toLp 2 (eulerZYX (q 5) (q 3) (q 4) *ᵥ ![0, 0, p.rodLength]) := rfl

@[simp, grind =]
theorem rodEndpoint_zero (p : RodwheelParams) (q : Fin 6 → ℝ) :
    rodEndpoint p q 0 =
      q 0 + p.rodLength *
        (Real.sin (q 5) * Real.sin (q 4) + Real.cos (q 5) * Real.sin (q 3) * Real.cos (q 4)) := by
  simp only [rodEndpoint_def, PiLp.add_apply, wheelCenter_zero, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, eulerZYX_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

@[simp, grind =]
theorem rodEndpoint_one (p : RodwheelParams) (q : Fin 6 → ℝ) :
    rodEndpoint p q 1 =
      q 1 + p.rodLength *
        (-Real.sin (q 5) * Real.cos (q 4) + Real.cos (q 5) * Real.sin (q 3) * Real.sin (q 4)) := by
  simp only [rodEndpoint_def, PiLp.add_apply, wheelCenter_one, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, eulerZYX_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

@[simp, grind =]
theorem rodEndpoint_two (p : RodwheelParams) (q : Fin 6 → ℝ) :
    rodEndpoint p q 2 =
      p.radius * Real.cos (q 3) + p.rodLength * Real.cos (q 5) * Real.cos (q 3) := by
  simp only [rodEndpoint_def, PiLp.add_apply, wheelCenter_two, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, eulerZYX_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma norm_sq_toLp_eulerZYX_mulVec (φ θ ψ : ℝ) (v : Fin 3 → ℝ) :
    ‖(WithLp.toLp 2 (eulerZYX φ θ ψ *ᵥ v) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsum : (∑ i : Fin 3, ((WithLp.toLp 2 (eulerZYX φ θ ψ *ᵥ v) : EuclideanSpace ℝ (Fin 3)) i) ^
      2) = (eulerZYX φ θ ψ *ᵥ v) ⬝ᵥ (eulerZYX φ θ ψ *ᵥ v) := by
    simp only [dotProduct, sq]
  rw [hsum, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, transpose_mul_eulerZYX,
    Matrix.vecMul_one]

/-- The Euclidean distance between `rodEndpoint p q` and `wheelCenter p q` equals `|p.rodLength|`
for every configuration `q`. -/
theorem norm_rodEndpoint_sub_wheelCenter (p : RodwheelParams) (q : Fin 6 → ℝ) :
    ‖rodEndpoint p q - wheelCenter p q‖ = |p.rodLength| := by
  rw [rodEndpoint_def, add_sub_cancel_left]
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
  rw [norm_sq_toLp_eulerZYX_mulVec, sq_abs]
  simp [dotProduct, Fin.sum_univ_three, sq]

/-- Under physical parameters, the distance between `rodEndpoint p q` and `wheelCenter p q` equals
`p.rodLength`. -/
theorem norm_rodEndpoint_sub_wheelCenter_of_isPhysical {p : RodwheelParams} (hp : p.IsPhysical)
    (q : Fin 6 → ℝ) :
    ‖rodEndpoint p q - wheelCenter p q‖ = p.rodLength := by
  rw [norm_rodEndpoint_sub_wheelCenter, abs_of_pos hp.rodLength_pos]

/-- Principal-axis inertia matrix $\mathbf{I} = \mathrm{diag}(mr^2/2, mr^2/4, mr^2/4)$ of the
homogeneous rolling disk in its body frame. -/
noncomputable def diskInertia (p : RodwheelParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![p.mass * p.radius ^ 2 / 2, p.mass * p.radius ^ 2 / 4,
    p.mass * p.radius ^ 2 / 4]

/-- Definitional expansion of `diskInertia`. -/
theorem diskInertia_def (p : RodwheelParams) :
    diskInertia p =
      Matrix.diagonal ![p.mass * p.radius ^ 2 / 2, p.mass * p.radius ^ 2 / 4,
        p.mass * p.radius ^ 2 / 4] := rfl

@[simp, grind =]
theorem diskInertia_apply (p : RodwheelParams) (i j : Fin 3) :
    diskInertia p i j = match i, j with
      | 0, 0 => p.mass * p.radius ^ 2 / 2
      | 1, 1 => p.mass * p.radius ^ 2 / 4
      | 2, 2 => p.mass * p.radius ^ 2 / 4
      | _, _ => 0 := by
  rw [diskInertia_def]
  fin_cases i <;> fin_cases j <;> simp

/-- Under `RodwheelParams.IsPhysical`, the disk inertia matrix `diskInertia p` is symmetric
positive definite. -/
theorem diskInertia_posDef {p : RodwheelParams} (hp : p.IsPhysical) :
    (diskInertia p).PosDef := by
  have hm := hp.mass_pos
  have hr := hp.radius_pos
  rw [diskInertia_def, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i
  · change 0 < p.mass * p.radius ^ 2 / 2; positivity
  · change 0 < p.mass * p.radius ^ 2 / 4; positivity
  · change 0 < p.mass * p.radius ^ 2 / 4; positivity

/-- Spatial velocity vector $\dot{\mathbf{c}} = (\dot{c}_1, \dot{c}_2, -r\sin\theta\,\dot{\theta})$
of the wheel center. -/
noncomputable def wheelCenterVel (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![dq 0, dq 1, -p.radius * Real.sin (q 3) * dq 3]

/-- Definitional expansion of `wheelCenterVel`. -/
theorem wheelCenterVel_def (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    wheelCenterVel p q dq =
      WithLp.toLp 2 ![dq 0, dq 1, -p.radius * Real.sin (q 3) * dq 3] := rfl

@[simp, grind =]
theorem wheelCenterVel_zero (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    wheelCenterVel p q dq 0 = dq 0 := rfl

@[simp, grind =]
theorem wheelCenterVel_one (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    wheelCenterVel p q dq 1 = dq 1 := rfl

@[simp, grind =]
theorem wheelCenterVel_two (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    wheelCenterVel p q dq 2 = -p.radius * Real.sin (q 3) * dq 3 := rfl

@[simp]
theorem wheelCenterVel_zero_rates (p : RodwheelParams) (q : Fin 6 → ℝ) :
    wheelCenterVel p q 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Spatial velocity vector $\dot{\mathbf{s}}$ of the rod endpoint along configuration `(q, dq)`. -/
noncomputable def rodEndpointVel (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  wheelCenterVel p q dq +
    WithLp.toLp 2
      (eulerZYX (q 5) (q 3) (q 4) *ᵥ
        (bodyRotVec (q 5) (q 3) (dq 5) (dq 3) (dq 4) ⨯₃ ![0, 0, p.rodLength]))

/-- Definitional expansion of `rodEndpointVel`. -/
theorem rodEndpointVel_def (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    rodEndpointVel p q dq =
      wheelCenterVel p q dq +
        WithLp.toLp 2
          (eulerZYX (q 5) (q 3) (q 4) *ᵥ
            (bodyRotVec (q 5) (q 3) (dq 5) (dq 3) (dq 4) ⨯₃ ![0, 0, p.rodLength])) := rfl

private lemma rodEndpointVel_rel_coord (p : RodwheelParams) (q dq : Fin 6 → ℝ) (i : Fin 3) :
    rodEndpointVel p q dq i =
      wheelCenterVel p q dq i +
        match i with
        | 0 =>
          Real.cos (q 4) * Real.cos (q 3) * dq 3 * Real.cos (q 5) * p.rodLength +
            Real.cos (q 4) * Real.cos (q 3) ^ 2 * dq 4 * Real.sin (q 5) * p.rodLength +
            Real.cos (q 4) * dq 4 * Real.sin (q 5) * p.rodLength * Real.sin (q 3) ^ 2 -
            Real.cos (q 4) * Real.sin (q 5) * p.rodLength * Real.sin (q 3) * dq 5 -
            Real.cos (q 5) * dq 4 * p.rodLength * Real.sin (q 4) * Real.sin (q 3) +
            Real.cos (q 5) * p.rodLength * Real.sin (q 4) * dq 5
        | 1 =>
          Real.sin (q 4) * Real.cos (q 3) * dq 3 * Real.cos (q 5) * p.rodLength +
            Real.sin (q 4) * Real.cos (q 3) ^ 2 * dq 4 * Real.sin (q 5) * p.rodLength +
            Real.sin (q 4) * dq 4 * Real.sin (q 5) * p.rodLength * Real.sin (q 3) ^ 2 -
            Real.sin (q 4) * Real.sin (q 5) * p.rodLength * Real.sin (q 3) * dq 5 +
            Real.cos (q 5) * dq 4 * p.rodLength * Real.cos (q 4) * Real.sin (q 3) -
            Real.cos (q 5) * p.rodLength * Real.cos (q 4) * dq 5
        | 2 =>
          -Real.sin (q 3) * dq 3 * Real.cos (q 5) * p.rodLength -
            Real.cos (q 3) * Real.sin (q 5) * p.rodLength * dq 5 := by
  rw [rodEndpointVel_def, PiLp.add_apply, PiLp.toLp_apply]
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, eulerZYX_apply,
      PaperLib.Dynamics.crossProduct_apply_zero, PaperLib.Dynamics.crossProduct_apply_one,
      PaperLib.Dynamics.crossProduct_apply_two, bodyRotVec_zero, bodyRotVec_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;>
    ring

@[simp, grind =]
theorem rodEndpointVel_zero (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    rodEndpointVel p q dq 0 =
      p.rodLength * Real.cos (q 5) * Real.cos (q 3) * Real.cos (q 4) * dq 3 +
        p.rodLength * (Real.sin (q 5) * Real.cos (q 4) -
          Real.sin (q 3) * Real.sin (q 4) * Real.cos (q 5)) * dq 4 +
        p.rodLength * (Real.sin (q 4) * Real.cos (q 5) -
          Real.sin (q 5) * Real.sin (q 3) * Real.cos (q 4)) * dq 5 + dq 0 := by
  rw [rodEndpointVel_rel_coord, wheelCenterVel_zero]
  linear_combination
    (p.rodLength * Real.sin (q 5) * Real.cos (q 4) * dq 4) * Real.sin_sq_add_cos_sq (q 3)

@[simp, grind =]
theorem rodEndpointVel_one (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    rodEndpointVel p q dq 1 =
      p.rodLength * Real.sin (q 4) * Real.cos (q 5) * Real.cos (q 3) * dq 3 +
        p.rodLength * (Real.sin (q 5) * Real.sin (q 4) +
          Real.sin (q 3) * Real.cos (q 5) * Real.cos (q 4)) * dq 4 -
        p.rodLength * (Real.sin (q 5) * Real.sin (q 3) * Real.sin (q 4) +
          Real.cos (q 5) * Real.cos (q 4)) * dq 5 + dq 1 := by
  rw [rodEndpointVel_rel_coord, wheelCenterVel_one]
  linear_combination
    (p.rodLength * Real.sin (q 5) * Real.sin (q 4) * dq 4) * Real.sin_sq_add_cos_sq (q 3)

@[simp, grind =]
theorem rodEndpointVel_two (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    rodEndpointVel p q dq 2 =
      -(p.rodLength * Real.sin (q 5) * Real.cos (q 3) * dq 5 +
        (p.rodLength * Real.sin (q 3) * Real.cos (q 5) + p.radius * Real.sin (q 3)) * dq 3) := by
  rw [rodEndpointVel_rel_coord, wheelCenterVel_two]
  ring

@[simp]
theorem rodEndpointVel_zero_rates (p : RodwheelParams) (q : Fin 6 → ℝ) :
    rodEndpointVel p q 0 = 0 := by
  ext i; fin_cases i <;> simp

private lemma hasDerivAt_toLp_three {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {t : ℝ}
    (hf : ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 (f s) : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 f') t :=
  (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (f t)).comp_hasDerivAt t (hasDerivAt_pi.mpr hf)

/-- Along any differentiable configuration curve `q` with coordinate derivatives `dq` at `t`, the
wheel-center trajectory `s ↦ wheelCenter p (q s)` has derivative `wheelCenterVel p (q t) dq`. -/
theorem hasDerivAt_wheelCenter (p : RodwheelParams) {q : ℝ → Fin 6 → ℝ} {dq : Fin 6 → ℝ} {t : ℝ}
    (hq : ∀ i, HasDerivAt (fun s ↦ q s i) (dq i) t) :
    HasDerivAt (fun s ↦ wheelCenter p (q s)) (wheelCenterVel p (q t) dq) t := by
  refine hasDerivAt_toLp_three fun i ↦ ?_
  fin_cases i
  · exact hq 0
  · exact hq 1
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine (((Real.hasDerivAt_cos (q t 3)).comp t (hq 3)).const_mul p.radius).congr_deriv ?_
    ring

/-- Along any differentiable configuration curve `q` with coordinate derivatives `dq` at `t`, the
rod-endpoint trajectory `s ↦ rodEndpoint p (q s)` has derivative `rodEndpointVel p (q t) dq`. -/
theorem hasDerivAt_rodEndpoint (p : RodwheelParams) {q : ℝ → Fin 6 → ℝ} {dq : Fin 6 → ℝ} {t : ℝ}
    (hq : ∀ i, HasDerivAt (fun s ↦ q s i) (dq i) t) :
    HasDerivAt (fun s ↦ rodEndpoint p (q s)) (rodEndpointVel p (q t) dq) t := by
  rw [rodEndpointVel_def]
  refine (hasDerivAt_wheelCenter p hq).add ?_
  have hR := hasDerivAt_eulerZYX (hq 5) (hq 3) (hq 4)
  have hvec := Dynamics.hasDerivAt_mulVec_frame hR
    (hasDerivAt_const t (![0, 0, p.rodLength] : Fin 3 → ℝ))
  have hvec' : HasDerivAt (fun s ↦ eulerZYX (q s 5) (q s 3) (q s 4) *ᵥ ![0, 0, p.rodLength])
      (eulerZYX (q t 5) (q t 3) (q t 4) *ᵥ
        (bodyRotVec (q t 5) (q t 3) (dq 5) (dq 3) (dq 4) ⨯₃ ![0, 0, p.rodLength])) t := by
    refine hvec.congr_deriv ?_
    rw [Matrix.mulVec_zero, zero_add, ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]
  exact hasDerivAt_toLp_three (hasDerivAt_pi.mp hvec')

/-- Total kinetic energy
$E_K = \frac{1}{2}\boldsymbol{\omega}_r^\top \mathbf{I}\boldsymbol{\omega}_r +
\frac{1}{2} m \|\dot{\mathbf{c}}\|^2 + \frac{1}{2} \mu \|\dot{\mathbf{s}}\|^2$ of the rodwheel. -/
noncomputable def kineticEnergy (p : RodwheelParams) (q dq : Fin 6 → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
      (bodyRotVec (q 2) (q 3) (dq 2) (dq 3) (dq 4) ⬝ᵥ
        (diskInertia p *ᵥ bodyRotVec (q 2) (q 3) (dq 2) (dq 3) (dq 4))) +
    (1 / 2 : ℝ) * p.mass * ‖wheelCenterVel p q dq‖ ^ 2 +
    (1 / 2 : ℝ) * p.rodMass * ‖rodEndpointVel p q dq‖ ^ 2

/-- Definitional expansion of `kineticEnergy`. -/
theorem kineticEnergy_def (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    kineticEnergy p q dq =
      (1 / 2 : ℝ) *
          (bodyRotVec (q 2) (q 3) (dq 2) (dq 3) (dq 4) ⬝ᵥ
            (diskInertia p *ᵥ bodyRotVec (q 2) (q 3) (dq 2) (dq 3) (dq 4))) +
        (1 / 2 : ℝ) * p.mass * ‖wheelCenterVel p q dq‖ ^ 2 +
        (1 / 2 : ℝ) * p.rodMass * ‖rodEndpointVel p q dq‖ ^ 2 := rfl

@[simp, grind =]
theorem kineticEnergy_zero_rates (p : RodwheelParams) (q : Fin 6 → ℝ) :
    kineticEnergy p q 0 = 0 := by
  simp [kineticEnergy_def]

/-- Rotational kinetic energy of the rolling disk simplified via `bodyRotVec_norm_yz_sq`, showing
independence from the spin angle $\varphi$. -/
theorem bodyRotVec_dotProduct_diskInertia (p : RodwheelParams) (φ θ dφ dθ dψ : ℝ) :
    (1 / 2 : ℝ) *
        (bodyRotVec φ θ dφ dθ dψ ⬝ᵥ (diskInertia p *ᵥ bodyRotVec φ θ dφ dθ dψ)) =
      p.mass * p.radius ^ 2 / 4 * (dφ - dψ * Real.sin θ) ^ 2 +
        p.mass * p.radius ^ 2 / 8 * (dθ ^ 2 + dψ ^ 2 * Real.cos θ ^ 2) := by
  have hyz := bodyRotVec_norm_yz_sq φ θ dφ dθ dψ
  rw [diskInertia_def]
  simp only [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, bodyRotVec_zero]
  linear_combination (p.mass * p.radius ^ 2 / 8) * hyz

/-- Potential energy $E_p = m g c_3 + \mu s_3$ of the rodwheel matching the symbolic specification
in the source paper. -/
noncomputable def potentialEnergy (p : RodwheelParams) (q : Fin 6 → ℝ) : ℝ :=
  p.mass * p.gravity * wheelCenter p q 2 + p.rodMass * rodEndpoint p q 2

/-- Definitional expansion of `potentialEnergy`. -/
theorem potentialEnergy_def (p : RodwheelParams) (q : Fin 6 → ℝ) :
    potentialEnergy p q =
      p.mass * p.gravity * wheelCenter p q 2 + p.rodMass * rodEndpoint p q 2 := rfl

/-- Explicit trigonometric evaluation of `potentialEnergy`. -/
theorem potentialEnergy_eq (p : RodwheelParams) (q : Fin 6 → ℝ) :
    potentialEnergy p q =
      p.gravity * p.mass * p.radius * Real.cos (q 3) +
        p.rodMass * (p.rodLength * Real.cos (q 5) + p.radius) * Real.cos (q 3) := by
  rw [potentialEnergy_def, wheelCenter_two, rodEndpoint_two]
  ring

/-- Lagrangian $\mathcal{L}(\mathbf{q}, \dot{\mathbf{q}}) = E_K - E_p$ of the rodwheel. -/
noncomputable def lagrangian (p : RodwheelParams) (q dq : Fin 6 → ℝ) : ℝ :=
  kineticEnergy p q dq - potentialEnergy p q

/-- Definitional expansion of `lagrangian`. -/
theorem lagrangian_def (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    lagrangian p q dq = kineticEnergy p q dq - potentialEnergy p q := rfl

/-- Full 9-line symbolic expansion of the rodwheel Lagrangian $\mathcal{L}(\mathbf{q},
\dot{\mathbf{q}})$. -/
theorem lagrangian_eq_expanded (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    lagrangian p q dq =
      p.mass / 8 * p.radius ^ 2 *
          (dq 3 * Real.sin (q 2) - dq 4 * Real.cos (q 3) * Real.cos (q 2)) ^ 2 +
        p.mass / 8 * p.radius ^ 2 *
          (dq 3 * Real.cos (q 2) + dq 4 * Real.sin (q 2) * Real.cos (q 3)) ^ 2 +
        p.mass / 4 * p.radius ^ 2 * (dq 2 - dq 4 * Real.sin (q 3)) ^ 2 +
        p.mass / 2 * (p.radius ^ 2 * dq 3 ^ 2 * Real.sin (q 3) ^ 2 + dq 0 ^ 2 + dq 1 ^ 2) -
        p.rodMass * (p.rodLength * Real.cos (q 5) + p.radius) * Real.cos (q 3) +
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
              dq 3) ^ 2 -
        p.gravity * p.mass * p.radius * Real.cos (q 3) := by
  rw [lagrangian_def, kineticEnergy_def, potentialEnergy_eq, diskInertia_def,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, bodyRotVec_zero, bodyRotVec_one, bodyRotVec_two,
    wheelCenterVel_zero, wheelCenterVel_one, wheelCenterVel_two, rodEndpointVel_zero,
    rodEndpointVel_one, rodEndpointVel_two]
  ring

/-- Simplified cyclic-coordinate expansion of `lagrangian p q dq`, eliminating the spin angle
`q 2` ($\varphi$) via $\sin^2\varphi + \cos^2\varphi = 1$ and exhibiting independence from
$(c_1, c_2, \varphi) = (q_0, q_1, q_2)$. -/
theorem lagrangian_eq_simplified (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    lagrangian p q dq =
      p.mass / 8 * p.radius ^ 2 * (dq 3 ^ 2 + dq 4 ^ 2 * Real.cos (q 3) ^ 2) +
        p.mass / 4 * p.radius ^ 2 * (dq 2 - dq 4 * Real.sin (q 3)) ^ 2 +
        p.mass / 2 * (p.radius ^ 2 * dq 3 ^ 2 * Real.sin (q 3) ^ 2 + dq 0 ^ 2 + dq 1 ^ 2) -
        p.rodMass * (p.rodLength * Real.cos (q 5) + p.radius) * Real.cos (q 3) +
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
              dq 3) ^ 2 -
        p.gravity * p.mass * p.radius * Real.cos (q 3) := by
  rw [lagrangian_eq_expanded]
  linear_combination
    (p.mass / 8 * p.radius ^ 2 * (dq 3 ^ 2 + dq 4 ^ 2 * Real.cos (q 3) ^ 2)) *
      Real.sin_sq_add_cos_sq (q 2)

/-- Cyclic-coordinate invariance of `lagrangian`: `lagrangian p q dq` depends on the configuration
`q` only through `(q 3, q 4, q 5) = (θ, ψ, β)`, so `(c₁, c₂, φ) = (q 0, q 1, q 2)` are cyclic
coordinates. -/
theorem lagrangian_congr_cyclic (p : RodwheelParams) {q q' : Fin 6 → ℝ} (dq : Fin 6 → ℝ)
    (h3 : q' 3 = q 3) (h4 : q' 4 = q 4) (h5 : q' 5 = q 5) :
    lagrangian p q' dq = lagrangian p q dq := by
  rw [lagrangian_eq_simplified, lagrangian_eq_simplified, h3, h4, h5]

/-! ### 5. Kinetic energy nonnegativity and sharp positive definiteness -/

/-- Nonnegativity of `kineticEnergy` whenever `0 ≤ p.mass` and `0 ≤ p.rodMass`. -/
theorem kineticEnergy_nonneg {p : RodwheelParams} (hm : 0 ≤ p.mass) (hμ : 0 ≤ p.rodMass)
    (q dq : Fin 6 → ℝ) :
    0 ≤ kineticEnergy p q dq := by
  rw [kineticEnergy_def, bodyRotVec_dotProduct_diskInertia]
  positivity

/-- Nonnegativity of `kineticEnergy` under `RodwheelParams.IsPhysical`. -/
theorem RodwheelParams.IsPhysical.kineticEnergy_nonneg {p : RodwheelParams} (hp : p.IsPhysical)
    (q dq : Fin 6 → ℝ) :
    0 ≤ kineticEnergy p q dq :=
  Papers.arxiv_2401_08666.kineticEnergy_nonneg hp.mass_pos.le hp.rodMass_pos.le q dq

/-- Away from Euler gimbal lock (`Real.cos (q 3) ≠ 0`), the kinetic energy under physical
parameters vanishes if and only if the generalized velocity vector `dq` is zero. -/
theorem kineticEnergy_eq_zero_iff {p : RodwheelParams} (hp : p.IsPhysical) {q dq : Fin 6 → ℝ}
    (hcos : Real.cos (q 3) ≠ 0) :
    kineticEnergy p q dq = 0 ↔ dq = 0 := by
  constructor
  · intro hK
    have hm := hp.mass_pos
    have hr := hp.radius_pos
    have hμ := hp.rodMass_pos
    have hl := hp.rodLength_pos
    rw [kineticEnergy_def, bodyRotVec_dotProduct_diskInertia] at hK
    have hrot1_nonneg :
        0 ≤ p.mass * p.radius ^ 2 / 4 * (dq 2 - dq 4 * Real.sin (q 3)) ^ 2 := by positivity
    have hrot2_nonneg :
        0 ≤ p.mass * p.radius ^ 2 / 8 * (dq 3 ^ 2 + dq 4 ^ 2 * Real.cos (q 3) ^ 2) := by
      positivity
    have hwc_nonneg : 0 ≤ (1 / 2 : ℝ) * p.mass * ‖wheelCenterVel p q dq‖ ^ 2 := by positivity
    have hre_nonneg : 0 ≤ (1 / 2 : ℝ) * p.rodMass * ‖rodEndpointVel p q dq‖ ^ 2 := by positivity
    have hrot1_zero : p.mass * p.radius ^ 2 / 4 * (dq 2 - dq 4 * Real.sin (q 3)) ^ 2 = 0 := by
      linarith
    have hrot2_zero :
        p.mass * p.radius ^ 2 / 8 * (dq 3 ^ 2 + dq 4 ^ 2 * Real.cos (q 3) ^ 2) = 0 := by
      linarith
    have hwc_zero : (1 / 2 : ℝ) * p.mass * ‖wheelCenterVel p q dq‖ ^ 2 = 0 := by linarith
    have hre_zero : (1 / 2 : ℝ) * p.rodMass * ‖rodEndpointVel p q dq‖ ^ 2 = 0 := by linarith
    have hc4_pos : 0 < p.mass * p.radius ^ 2 / 4 := by positivity
    have hc8_pos : 0 < p.mass * p.radius ^ 2 / 8 := by positivity
    have hsum34 : dq 3 ^ 2 + dq 4 ^ 2 * Real.cos (q 3) ^ 2 = 0 :=
      (mul_eq_zero.mp hrot2_zero).resolve_left hc8_pos.ne'
    have hdq3_sq : dq 3 ^ 2 = 0 := by
      nlinarith [sq_nonneg (dq 3), mul_nonneg (sq_nonneg (dq 4)) (sq_nonneg (Real.cos (q 3)))]
    have hdq3 : dq 3 = 0 := sq_eq_zero_iff.mp hdq3_sq
    have hdq4_mul : dq 4 ^ 2 * Real.cos (q 3) ^ 2 = 0 := by linarith
    have hdq4 : dq 4 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hdq4_mul).resolve_right (pow_ne_zero 2 hcos))
    have hsub24 : dq 2 - dq 4 * Real.sin (q 3) = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hrot1_zero).resolve_left hc4_pos.ne')
    have hdq2 : dq 2 = 0 := by rw [hdq4, zero_mul, sub_zero] at hsub24; exact hsub24
    have hwc_vec : wheelCenterVel p q dq = 0 := by
      have hhm : (1 / 2 : ℝ) * p.mass ≠ 0 := by positivity
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hwc_zero).resolve_left hhm))
    have hdq0 : dq 0 = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hwc_vec
    have hdq1 : dq 1 = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hwc_vec
    have hre_vec : rodEndpointVel p q dq = 0 := by
      have hhμ : (1 / 2 : ℝ) * p.rodMass ≠ 0 := by positivity
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hre_zero).resolve_left hhμ))
    rw [rodEndpointVel_def, hwc_vec, zero_add] at hre_vec
    have hmul_zero : eulerZYX (q 5) (q 3) (q 4) *ᵥ
        (bodyRotVec (q 5) (q 3) (dq 5) (dq 3) (dq 4) ⨯₃ ![0, 0, p.rodLength]) = 0 := by
      ext k
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) hre_vec
    have hcross_zero :
        bodyRotVec (q 5) (q 3) (dq 5) (dq 3) (dq 4) ⨯₃ ![0, 0, p.rodLength] = 0 := by
      calc
        bodyRotVec (q 5) (q 3) (dq 5) (dq 3) (dq 4) ⨯₃ ![0, 0, p.rodLength] =
            ((eulerZYX (q 5) (q 3) (q 4))ᵀ * eulerZYX (q 5) (q 3) (q 4)) *ᵥ
              (bodyRotVec (q 5) (q 3) (dq 5) (dq 3) (dq 4) ⨯₃ ![0, 0, p.rodLength]) := by
          rw [transpose_mul_eulerZYX, Matrix.one_mulVec]
        _ = (eulerZYX (q 5) (q 3) (q 4))ᵀ *ᵥ
            (eulerZYX (q 5) (q 3) (q 4) *ᵥ
              (bodyRotVec (q 5) (q 3) (dq 5) (dq 3) (dq 4) ⨯₃ ![0, 0, p.rodLength])) :=
          (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul_zero, Matrix.mulVec_zero]
    have hc1 := congrFun hcross_zero 1
    simp only [PaperLib.Dynamics.crossProduct_apply_one, bodyRotVec_zero, hdq4, zero_mul, sub_zero,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_two, mul_zero, zero_sub,
      Pi.zero_apply, neg_eq_zero] at hc1
    have hdq5 : dq 5 = 0 := (mul_eq_zero.mp hc1).resolve_right hl.ne'
    ext i
    fin_cases i <;> simp [hdq0, hdq1, hdq2, hdq3, hdq4, hdq5]
  · rintro rfl
    exact kineticEnergy_zero_rates p q

/-- Strict positivity of `kineticEnergy` for any nonzero generalized velocity `dq ≠ 0` under
physical parameters away from gimbal lock (`Real.cos (q 3) ≠ 0`). -/
theorem kineticEnergy_pos_of_ne_zero {p : RodwheelParams} (hp : p.IsPhysical)
    {q dq : Fin 6 → ℝ} (hcos : Real.cos (q 3) ≠ 0) (hdq : dq ≠ 0) :
    0 < kineticEnergy p q dq :=
  lt_of_le_of_ne (hp.kineticEnergy_nonneg q dq)
    (Ne.symm ((kineticEnergy_eq_zero_iff hp hcos).not.mpr hdq))

/-- Sharpness of `Real.cos (q 3) ≠ 0` in `kineticEnergy_eq_zero_iff`: at any Euler gimbal lock
configuration (`Real.cos (q 3) = 0`, i.e., $\theta \in \frac{\pi}{2} + \pi \mathbb{Z}$), the
nonzero generalized velocity `![0, 0, 1, 0, Real.sin (q 3), 1]` has zero total kinetic energy
because both `dφ = 1` and `dβ = 1` cancel the heading precession
`dψ * sin(q 3) = sin(q 3)^2 = 1`. -/
theorem kineticEnergy_gimbalLock_eq_zero (p : RodwheelParams) {q : Fin 6 → ℝ}
    (hcos : Real.cos (q 3) = 0) :
    kineticEnergy p q ![0, 0, 1, 0, Real.sin (q 3), 1] = 0 ∧
      (![0, 0, 1, 0, Real.sin (q 3), 1] : Fin 6 → ℝ) ≠ 0 := by
  have hsin_sq : Real.sin (q 3) * Real.sin (q 3) = 1 := by
    have hsc := Real.sin_sq_add_cos_sq (q 3)
    rw [hcos] at hsc
    nlinarith
  have hrot : ∀ α : ℝ, bodyRotVec α (q 3) 1 0 (Real.sin (q 3)) = 0 := fun α ↦ by
    ext k
    fin_cases k <;> simp [bodyRotVec_zero, bodyRotVec_one, bodyRotVec_two, hcos, hsin_sq]
  have hwc : wheelCenterVel p q ![0, 0, 1, 0, Real.sin (q 3), 1] = 0 := by
    ext k
    fin_cases k <;> simp [wheelCenterVel_zero, wheelCenterVel_one, wheelCenterVel_two]
  have hre : rodEndpointVel p q ![0, 0, 1, 0, Real.sin (q 3), 1] = 0 := by
    rw [rodEndpointVel_def, hwc, zero_add]
    ext k
    simp [hrot (q 5)]
  refine ⟨?_, fun hzero ↦ ?_⟩
  · rw [kineticEnergy_def]
    simp [hrot (q 2), hwc, hre]
  · have h2 := congrFun hzero 2
    norm_num at h2

/-- Concrete gimbal-lock witness at `q 3 = Real.pi / 2`: the nonzero generalized velocity
`![0, 0, 1, 0, 1, 1]` has zero kinetic energy. -/
theorem kineticEnergy_pi_div_two_eq_zero (p : RodwheelParams) {q : Fin 6 → ℝ}
    (hq3 : q 3 = Real.pi / 2) :
    kineticEnergy p q ![0, 0, 1, 0, 1, 1] = 0 ∧
      (![0, 0, 1, 0, 1, 1] : Fin 6 → ℝ) ≠ 0 := by
  have hcos : Real.cos (q 3) = 0 := by rw [hq3, Real.cos_pi_div_two]
  have hsin : Real.sin (q 3) = 1 := by rw [hq3, Real.sin_pi_div_two]
  simpa only [hsin] using kineticEnergy_gimbalLock_eq_zero p hcos

end PositionsAndLagrangian

end Papers.arxiv_2401_08666
