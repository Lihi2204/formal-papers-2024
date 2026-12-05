module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Byeong-Un Jo, Koki Ho,
   "Terminal Soft Landing Guidance Law Using Analytic Gravity Turn Trajectory", arXiv:2409.01465
   (v1), https://arxiv.org/abs/2409.01465, DOI: https://doi.org/10.2514/1.G007903. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Data.Fin.VecNotation

/-!
# Shared Definitions for Gravity-Turn Terminal Soft Landing Guidance

Core state predicates, analytic planar gravity-turn trajectory expressions, terminal velocity
vector field equations, 3D guidance frame transformations, feedback-linearization tracking law,
and ground collision-avoidance / thrust-allocation operators for `arXiv:2409.01465v1`.

## Main declarations

- Planar gravity-turn ODE predicates and closed-form solutions:
  `IsPlanarGravityTurnTimeSol`, `IsPlanarGravityTurnAngleSol`, `gtIntegrationConst`,
  `gtVelocity`, `gtFt`, `gtFx`, `gtFz`, `gtTime`, `gtDownrange`, `gtAltitude`,
  `gtFinalDownrange`, `gtFinalAltitude`, `gtFinalTime`.
- Terminal velocity-vector equations: `gtFxRes`, `gtFzRes`, `gtKappa`, `gtAngleFn`,
  `gtAngleDeriv`, `gtSpeedFromAngle`, `gtVerticalSpeed`, `gtTimeToGo`.
- Three-dimensional guidance frame and velocity-tracking control law:
  `landerGravity`, `xGo`, `zGo`, `guidanceBasisX`, `guidanceBasisY`, `guidanceBasisZ`,
  `guidanceDCM`, `frameLToG`, `frameGToL`, `desiredVelG`, `gtJacVel`, `gtJacVelDet`,
  `gtJacVelInv`, `gtJacPos`, `gtJacBeta`, `guidanceAngVelG`, `feedforwardOmega`,
  `timeToGoEst`, `trackingAccelG`, `trackingAccelGDecomp`, `timeVaryingBeta`,
  `timeVaryingBetaDotApprox`.
- Collision avoidance and thrust saturation:
  `glideSlopeQuadCoeff`, `glideSlopeLinCoeff`, `glideSlopeConstCoeff`, `glideSlopePredTime`,
  `glideSlopePredPoint`, `coneTangentNormal`, `planeSafetyDist`, `normalAvoidAccel`,
  `linearSigmoid`, `collisionAvoidAccel`, `collisionAvoidCmd`, `vecSat`, `vecFit`,
  `vecFitSourceLiteral`, `totalThrustAccel`.

## Source correspondence

`main.tex` (`arXiv:2409.01465v1`):
- `\eqref{eom_planar}`–`\eqref{anal_intsol}` (Sec. 2): planar EOM and analytic solutions.
- `\eqref{eqn_13}`–`\eqref{t_go_eq}` (Sec. 3): terminal velocity-vector equations.
- `\eqref{G_basis}`–`\eqref{beta_dot_cmd}` (Secs. 4.1–4.4): guidance frame and tracking law.
- `\eqref{acol_cond}`–`\eqref{total_acc}` (Secs. 4.5–4.6): collision avoidance and saturation.

## Formalization Notes

See `README.md#formalization-notes` for compiled discrepancies in `arXiv:2409.01465v1`
regarding the literal `\eqref{fit_func}` signs/variables (`vecFitSourceLiteral` vs `vecFit`),
the L265 numerator of `\eqref{fpa_los_comp}`, L270 monotonicity of `v*` in `\beta`,
Proposition 3 at `k = 0`, and L456 unboundedness of the feedforward matrix as `v* -> 0`.
-/

public section

namespace Papers.arxiv_2409_01465

open Matrix

/-! ### 1. Planar Gravity-Turn Equations and Analytic Solutions (Section 2) -/

section PlanarGravityTurnDefs

/-- Solution predicate on a time set `S ⊆ ℝ` for the planar gravity-turn equations of motion
with constant thrust-to-weight ratio `β = T / (m g)` and gravity `g`. -/
def IsPlanarGravityTurnTimeSol (β g : ℝ) (S : Set ℝ)
    (v γ x z : ℝ → ℝ) : Prop :=
  ∀ t ∈ S,
    HasDerivWithinAt v (-g * (β + Real.sin (γ t))) S t ∧
    HasDerivWithinAt γ (-(g / v t) * Real.cos (γ t)) S t ∧
    HasDerivWithinAt x (v t * Real.cos (γ t)) S t ∧
    HasDerivWithinAt z (v t * Real.sin (γ t)) S t

/-- Definitional rewrite for `IsPlanarGravityTurnTimeSol`. -/
theorem isPlanarGravityTurnTimeSol_def (β g : ℝ) (S : Set ℝ) (v γ x z : ℝ → ℝ) :
    IsPlanarGravityTurnTimeSol β g S v γ x z =
      (∀ t ∈ S,
        HasDerivWithinAt v (-g * (β + Real.sin (γ t))) S t ∧
        HasDerivWithinAt γ (-(g / v t) * Real.cos (γ t)) S t ∧
        HasDerivWithinAt x (v t * Real.cos (γ t)) S t ∧
        HasDerivWithinAt z (v t * Real.sin (γ t)) S t) := by rfl

@[simp]
theorem isPlanarGravityTurnTimeSol_iff (β g : ℝ) (S : Set ℝ) (v γ x z : ℝ → ℝ) :
    IsPlanarGravityTurnTimeSol β g S v γ x z ↔
      ∀ t ∈ S,
        HasDerivWithinAt v (-g * (β + Real.sin (γ t))) S t ∧
        HasDerivWithinAt γ (-(g / v t) * Real.cos (γ t)) S t ∧
        HasDerivWithinAt x (v t * Real.cos (γ t)) S t ∧
        HasDerivWithinAt z (v t * Real.sin (γ t)) S t := by rfl

/-- Solution predicate on a flight-path angle set `Γ ⊆ (-π / 2, π / 2)` for the transformed
planar gravity-turn differential equations with independent variable `γ`. -/
def IsPlanarGravityTurnAngleSol (β g : ℝ) (Γ : Set ℝ)
    (v t x z : ℝ → ℝ) : Prop :=
  ∀ γ ∈ Γ,
    HasDerivWithinAt v (v γ * Real.tan γ + β * v γ / Real.cos γ) Γ γ ∧
    HasDerivWithinAt t (-(v γ / g) / Real.cos γ) Γ γ ∧
    HasDerivWithinAt x (-(v γ ^ 2 / g)) Γ γ ∧
    HasDerivWithinAt z (-(v γ ^ 2 / g) * Real.tan γ) Γ γ

/-- Definitional rewrite for `IsPlanarGravityTurnAngleSol`. -/
theorem isPlanarGravityTurnAngleSol_def (β g : ℝ) (Γ : Set ℝ) (v t x z : ℝ → ℝ) :
    IsPlanarGravityTurnAngleSol β g Γ v t x z =
      (∀ γ ∈ Γ,
        HasDerivWithinAt v (v γ * Real.tan γ + β * v γ / Real.cos γ) Γ γ ∧
        HasDerivWithinAt t (-(v γ / g) / Real.cos γ) Γ γ ∧
        HasDerivWithinAt x (-(v γ ^ 2 / g)) Γ γ ∧
        HasDerivWithinAt z (-(v γ ^ 2 / g) * Real.tan γ) Γ γ) := by rfl

@[simp]
theorem isPlanarGravityTurnAngleSol_iff (β g : ℝ) (Γ : Set ℝ) (v t x z : ℝ → ℝ) :
    IsPlanarGravityTurnAngleSol β g Γ v t x z ↔
      ∀ γ ∈ Γ,
        HasDerivWithinAt v (v γ * Real.tan γ + β * v γ / Real.cos γ) Γ γ ∧
        HasDerivWithinAt t (-(v γ / g) / Real.cos γ) Γ γ ∧
        HasDerivWithinAt x (-(v γ ^ 2 / g)) Γ γ ∧
        HasDerivWithinAt z (-(v γ ^ 2 / g) * Real.tan γ) Γ γ := by rfl

/-- Integration constant `C = v₀ / (sec γ₀ * (sec γ₀ + tan γ₀) ^ β)` for the analytic
gravity-turn trajectory. -/
noncomputable def gtIntegrationConst (β v₀ γ₀ : ℝ) : ℝ :=
  v₀ / ((1 / Real.cos γ₀) * (1 / Real.cos γ₀ + Real.tan γ₀) ^ β)

theorem gtIntegrationConst_def (β v₀ γ₀ : ℝ) :
    gtIntegrationConst β v₀ γ₀ =
      v₀ / ((1 / Real.cos γ₀) * (1 / Real.cos γ₀ + Real.tan γ₀) ^ β) := by rfl

@[simp]
theorem gtIntegrationConst_apply (β v₀ γ₀ : ℝ) :
    gtIntegrationConst β v₀ γ₀ =
      v₀ / ((1 / Real.cos γ₀) * (1 / Real.cos γ₀ + Real.tan γ₀) ^ β) := by rfl

/-- Analytic speed formula `v(γ) = C * sec γ * (sec γ + tan γ) ^ β`. -/
noncomputable def gtVelocity (β C γ : ℝ) : ℝ :=
  C * (1 / Real.cos γ) * (1 / Real.cos γ + Real.tan γ) ^ β

theorem gtVelocity_def (β C : ℝ) :
    gtVelocity β C = fun γ ↦ C * (1 / Real.cos γ) * (1 / Real.cos γ + Real.tan γ) ^ β := by
  rfl

@[simp]
theorem gtVelocity_apply (β C γ : ℝ) :
    gtVelocity β C γ = C * (1 / Real.cos γ) * (1 / Real.cos γ + Real.tan γ) ^ β := by rfl

/-- Indefinite integral `F_t(γ) = (1 / (β² - 1)) (β sec γ - tan γ) (sec γ + tan γ)^β`. -/
noncomputable def gtFt (β γ : ℝ) : ℝ :=
  (1 / (β ^ 2 - 1)) * (β / Real.cos γ - Real.tan γ) * (1 / Real.cos γ + Real.tan γ) ^ β

theorem gtFt_def (β : ℝ) :
    gtFt β = fun γ ↦
      (1 / (β ^ 2 - 1)) * (β / Real.cos γ - Real.tan γ) *
        (1 / Real.cos γ + Real.tan γ) ^ β := by rfl

@[simp]
theorem gtFt_apply (β γ : ℝ) :
    gtFt β γ =
      (1 / (β ^ 2 - 1)) * (β / Real.cos γ - Real.tan γ) *
        (1 / Real.cos γ + Real.tan γ) ^ β := by rfl

/-- Indefinite integral `F_x(γ) = (1 / (4β² - 1)) (2β sec γ - tan γ) (sec γ + tan γ)^(2β)`. -/
noncomputable def gtFx (β γ : ℝ) : ℝ :=
  (1 / (4 * β ^ 2 - 1)) * (2 * β / Real.cos γ - Real.tan γ) *
    (1 / Real.cos γ + Real.tan γ) ^ (2 * β)

theorem gtFx_def (β : ℝ) :
    gtFx β = fun γ ↦
      (1 / (4 * β ^ 2 - 1)) * (2 * β / Real.cos γ - Real.tan γ) *
        (1 / Real.cos γ + Real.tan γ) ^ (2 * β) := by rfl

@[simp]
theorem gtFx_apply (β γ : ℝ) :
    gtFx β γ =
      (1 / (4 * β ^ 2 - 1)) * (2 * β / Real.cos γ - Real.tan γ) *
        (1 / Real.cos γ + Real.tan γ) ^ (2 * β) := by rfl

/-- Indefinite integral
`F_z(γ) = (1 / (4β² - 4)) (2β sec γ tan γ - 2 tan² γ - 1) (sec γ + tan γ)^(2β)`. -/
noncomputable def gtFz (β γ : ℝ) : ℝ :=
  (1 / (4 * β ^ 2 - 4)) * (2 * β / Real.cos γ * Real.tan γ - 2 * Real.tan γ ^ 2 - 1) *
    (1 / Real.cos γ + Real.tan γ) ^ (2 * β)

theorem gtFz_def (β : ℝ) :
    gtFz β = fun γ ↦
      (1 / (4 * β ^ 2 - 4)) * (2 * β / Real.cos γ * Real.tan γ - 2 * Real.tan γ ^ 2 - 1) *
        (1 / Real.cos γ + Real.tan γ) ^ (2 * β) := by rfl

@[simp]
theorem gtFz_apply (β γ : ℝ) :
    gtFz β γ =
      (1 / (4 * β ^ 2 - 4)) * (2 * β / Real.cos γ * Real.tan γ - 2 * Real.tan γ ^ 2 - 1) *
        (1 / Real.cos γ + Real.tan γ) ^ (2 * β) := by rfl

/-- Analytic elapsed time `t(γ) = t₀ - (C / g) (F_t(γ) - F_t(γ₀))`. -/
noncomputable def gtTime (β g C t₀ γ₀ γ : ℝ) : ℝ :=
  t₀ - (C / g) * (gtFt β γ - gtFt β γ₀)

theorem gtTime_def (β g C t₀ γ₀ : ℝ) :
    gtTime β g C t₀ γ₀ = fun γ ↦ t₀ - (C / g) * (gtFt β γ - gtFt β γ₀) := by rfl

@[simp]
theorem gtTime_apply (β g C t₀ γ₀ γ : ℝ) :
    gtTime β g C t₀ γ₀ γ = t₀ - (C / g) * (gtFt β γ - gtFt β γ₀) := by rfl

/-- Analytic downrange `x(γ) = x₀ - (C² / g) (F_x(γ) - F_x(γ₀))`. -/
noncomputable def gtDownrange (β g C x₀ γ₀ γ : ℝ) : ℝ :=
  x₀ - (C ^ 2 / g) * (gtFx β γ - gtFx β γ₀)

theorem gtDownrange_def (β g C x₀ γ₀ : ℝ) :
    gtDownrange β g C x₀ γ₀ = fun γ ↦ x₀ - (C ^ 2 / g) * (gtFx β γ - gtFx β γ₀) := by rfl

@[simp]
theorem gtDownrange_apply (β g C x₀ γ₀ γ : ℝ) :
    gtDownrange β g C x₀ γ₀ γ = x₀ - (C ^ 2 / g) * (gtFx β γ - gtFx β γ₀) := by rfl

/-- Analytic altitude `z(γ) = z₀ - (C² / g) (F_z(γ) - F_z(γ₀))`. -/
noncomputable def gtAltitude (β g C z₀ γ₀ γ : ℝ) : ℝ :=
  z₀ - (C ^ 2 / g) * (gtFz β γ - gtFz β γ₀)

theorem gtAltitude_def (β g C z₀ γ₀ : ℝ) :
    gtAltitude β g C z₀ γ₀ = fun γ ↦ z₀ - (C ^ 2 / g) * (gtFz β γ - gtFz β γ₀) := by rfl

@[simp]
theorem gtAltitude_apply (β g C z₀ γ₀ γ : ℝ) :
    gtAltitude β g C z₀ γ₀ γ = z₀ - (C ^ 2 / g) * (gtFz β γ - gtFz β γ₀) := by rfl

/-- Terminal downrange `x_f` when `v → 0` and `γ → -π/2` along a gravity turn (`β > 1`). -/
noncomputable def gtFinalDownrange (β g x₀ v₀ γ₀ : ℝ) : ℝ :=
  x₀ + v₀ ^ 2 / ((4 * β ^ 2 - 1) * g) *
    (2 * β * Real.cos γ₀ - Real.sin γ₀ * Real.cos γ₀)

theorem gtFinalDownrange_def (β g x₀ v₀ γ₀ : ℝ) :
    gtFinalDownrange β g x₀ v₀ γ₀ =
      x₀ + v₀ ^ 2 / ((4 * β ^ 2 - 1) * g) *
        (2 * β * Real.cos γ₀ - Real.sin γ₀ * Real.cos γ₀) := by rfl

@[simp]
theorem gtFinalDownrange_apply (β g x₀ v₀ γ₀ : ℝ) :
    gtFinalDownrange β g x₀ v₀ γ₀ =
      x₀ + v₀ ^ 2 / ((4 * β ^ 2 - 1) * g) *
        (2 * β * Real.cos γ₀ - Real.sin γ₀ * Real.cos γ₀) := by rfl

/-- Terminal altitude `z_f` when `v → 0` and `γ → -π/2` along a gravity turn (`β > 1`). -/
noncomputable def gtFinalAltitude (β g z₀ v₀ γ₀ : ℝ) : ℝ :=
  z₀ + v₀ ^ 2 / ((4 * β ^ 2 - 4) * g) *
    (2 * β * Real.sin γ₀ - Real.sin γ₀ ^ 2 - 1)

theorem gtFinalAltitude_def (β g z₀ v₀ γ₀ : ℝ) :
    gtFinalAltitude β g z₀ v₀ γ₀ =
      z₀ + v₀ ^ 2 / ((4 * β ^ 2 - 4) * g) *
        (2 * β * Real.sin γ₀ - Real.sin γ₀ ^ 2 - 1) := by rfl

@[simp]
theorem gtFinalAltitude_apply (β g z₀ v₀ γ₀ : ℝ) :
    gtFinalAltitude β g z₀ v₀ γ₀ =
      z₀ + v₀ ^ 2 / ((4 * β ^ 2 - 4) * g) *
        (2 * β * Real.sin γ₀ - Real.sin γ₀ ^ 2 - 1) := by rfl

/-- Terminal time `t_f` when `v → 0` and `γ → -π/2` along a gravity turn (`β > 1`). -/
noncomputable def gtFinalTime (β g t₀ v₀ γ₀ : ℝ) : ℝ :=
  t₀ + v₀ / ((β ^ 2 - 1) * g) * (β - Real.sin γ₀)

theorem gtFinalTime_def (β g t₀ v₀ γ₀ : ℝ) :
    gtFinalTime β g t₀ v₀ γ₀ = t₀ + v₀ / ((β ^ 2 - 1) * g) * (β - Real.sin γ₀) := by rfl

@[simp]
theorem gtFinalTime_apply (β g t₀ v₀ γ₀ : ℝ) :
    gtFinalTime β g t₀ v₀ γ₀ = t₀ + v₀ / ((β ^ 2 - 1) * g) * (β - Real.sin γ₀) := by rfl

end PlanarGravityTurnDefs

/-! ### 2. Terminal Velocity Vector Field Definitions (Section 3) -/

section VelocityFieldDefs

/-- Downrange residual `f_x(v, γ, x_go)`. -/
noncomputable def gtFxRes (β g v γ xGo : ℝ) : ℝ :=
  v ^ 2 * (2 * β * Real.cos γ - Real.sin γ * Real.cos γ) - (4 * β ^ 2 - 1) * g * xGo

theorem gtFxRes_def (β g v γ xGo : ℝ) :
    gtFxRes β g v γ xGo =
      v ^ 2 * (2 * β * Real.cos γ - Real.sin γ * Real.cos γ) -
        (4 * β ^ 2 - 1) * g * xGo := by rfl

@[simp]
theorem gtFxRes_apply (β g v γ xGo : ℝ) :
    gtFxRes β g v γ xGo =
      v ^ 2 * (2 * β * Real.cos γ - Real.sin γ * Real.cos γ) -
        (4 * β ^ 2 - 1) * g * xGo := by rfl

/-- Altitude residual `f_z(v, γ, z_go)`. -/
noncomputable def gtFzRes (β g v γ zGo : ℝ) : ℝ :=
  v ^ 2 * (2 * β * Real.sin γ - Real.sin γ ^ 2 - 1) - (4 * β ^ 2 - 4) * g * zGo

theorem gtFzRes_def (β g v γ zGo : ℝ) :
    gtFzRes β g v γ zGo =
      v ^ 2 * (2 * β * Real.sin γ - Real.sin γ ^ 2 - 1) -
        (4 * β ^ 2 - 4) * g * zGo := by rfl

@[simp]
theorem gtFzRes_apply (β g v γ zGo : ℝ) :
    gtFzRes β g v γ zGo =
      v ^ 2 * (2 * β * Real.sin γ - Real.sin γ ^ 2 - 1) -
        (4 * β ^ 2 - 4) * g * zGo := by rfl

/-- Dimensionless geometry ratio `κ = (4β² - 4) z_go / ((4β² - 1) x_go)`. -/
noncomputable def gtKappa (β xGo zGo : ℝ) : ℝ :=
  ((4 * β ^ 2 - 4) * zGo) / ((4 * β ^ 2 - 1) * xGo)

theorem gtKappa_def (β xGo zGo : ℝ) :
    gtKappa β xGo zGo = ((4 * β ^ 2 - 4) * zGo) / ((4 * β ^ 2 - 1) * xGo) := by rfl

@[simp]
theorem gtKappa_apply (β xGo zGo : ℝ) :
    gtKappa β xGo zGo = ((4 * β ^ 2 - 4) * zGo) / ((4 * β ^ 2 - 1) * xGo) := by rfl

/-- Single-variable root function `h(γ)` whose zero determines the desired flight-path angle
`γ*` when `x_go > 0`. -/
noncomputable def gtAngleFn (β xGo zGo γ : ℝ) : ℝ :=
  (2 * β * Real.sin γ - Real.sin γ ^ 2 - 1) /
      (2 * β * Real.cos γ - Real.sin γ * Real.cos γ) -
    gtKappa β xGo zGo

theorem gtAngleFn_def (β xGo zGo : ℝ) :
    gtAngleFn β xGo zGo = fun γ ↦
      (2 * β * Real.sin γ - Real.sin γ ^ 2 - 1) /
          (2 * β * Real.cos γ - Real.sin γ * Real.cos γ) -
        gtKappa β xGo zGo := by rfl

@[simp]
theorem gtAngleFn_apply (β xGo zGo γ : ℝ) :
    gtAngleFn β xGo zGo γ =
      (2 * β * Real.sin γ - Real.sin γ ^ 2 - 1) /
          (2 * β * Real.cos γ - Real.sin γ * Real.cos γ) -
        gtKappa β xGo zGo := by rfl

/-- Derivative `dh/dγ = (3 (β - sin γ)² + β² - 1) / (2β cos γ - sin γ cos γ)²`. -/
noncomputable def gtAngleDeriv (β γ : ℝ) : ℝ :=
  (3 * (β - Real.sin γ) ^ 2 + β ^ 2 - 1) /
    (2 * β * Real.cos γ - Real.sin γ * Real.cos γ) ^ 2

theorem gtAngleDeriv_def (β : ℝ) :
    gtAngleDeriv β = fun γ ↦
      (3 * (β - Real.sin γ) ^ 2 + β ^ 2 - 1) /
        (2 * β * Real.cos γ - Real.sin γ * Real.cos γ) ^ 2 := by rfl

@[simp]
theorem gtAngleDeriv_apply (β γ : ℝ) :
    gtAngleDeriv β γ =
      (3 * (β - Real.sin γ) ^ 2 + β ^ 2 - 1) /
        (2 * β * Real.cos γ - Real.sin γ * Real.cos γ) ^ 2 := by rfl

/-- Reference speed `v*` recovered from the flight-path angle `γ*` and `x_go > 0`. -/
noncomputable def gtSpeedFromAngle (β g xGo γ : ℝ) : ℝ :=
  Real.sqrt (((4 * β ^ 2 - 1) * g * xGo) / ((2 * β - Real.sin γ) * Real.cos γ))

theorem gtSpeedFromAngle_def (β g xGo γ : ℝ) :
    gtSpeedFromAngle β g xGo γ =
      Real.sqrt (((4 * β ^ 2 - 1) * g * xGo) / ((2 * β - Real.sin γ) * Real.cos γ)) := by rfl

@[simp]
theorem gtSpeedFromAngle_apply (β g xGo γ : ℝ) :
    gtSpeedFromAngle β g xGo γ =
      Real.sqrt (((4 * β ^ 2 - 1) * g * xGo) / ((2 * β - Real.sin γ) * Real.cos γ)) := by rfl

/-- One-dimensional vertical landing speed `sqrt(2 (β - 1) g |z_go|)` when `x_go = 0`. -/
noncomputable def gtVerticalSpeed (β g zGo : ℝ) : ℝ :=
  Real.sqrt (2 * (β - 1) * g * |zGo|)

theorem gtVerticalSpeed_def (β g zGo : ℝ) :
    gtVerticalSpeed β g zGo = Real.sqrt (2 * (β - 1) * g * |zGo|) := by rfl

@[simp]
theorem gtVerticalSpeed_apply (β g zGo : ℝ) :
    gtVerticalSpeed β g zGo = Real.sqrt (2 * (β - 1) * g * |zGo|) := by rfl

/-- Remaining gravity-turn time-to-go `t_go = v* (β - sin γ*) / ((β² - 1) g)`. -/
noncomputable def gtTimeToGo (β g v γ : ℝ) : ℝ :=
  v / ((β ^ 2 - 1) * g) * (β - Real.sin γ)

theorem gtTimeToGo_def (β g v γ : ℝ) :
    gtTimeToGo β g v γ = v / ((β ^ 2 - 1) * g) * (β - Real.sin γ) := by rfl

@[simp]
theorem gtTimeToGo_apply (β g v γ : ℝ) :
    gtTimeToGo β g v γ = v / ((β ^ 2 - 1) * g) * (β - Real.sin γ) := by rfl

end VelocityFieldDefs

/-! ### 3. 3D Guidance Frame, Jacobians, and Tracking Control Law (Sections 4.1–4.4) -/

section TrackingControlDefs

/-- Gravitational acceleration vector `g^L = [0, 0, -g]^T` in the local zenith frame `L`. -/
noncomputable def landerGravity (g : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, -g]

theorem landerGravity_def (g : ℝ) :
    landerGravity g = WithLp.toLp 2 ![0, 0, -g] := by rfl

@[simp]
theorem landerGravity_apply (g : ℝ) (i : Fin 3) :
    landerGravity g i = ![0, 0, -g] i := by rfl

/-- Horizontal downrange-to-go `x_go = sqrt(r_x^2 + r_y^2)` in frame `L`. -/
noncomputable def xGo (rL : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2)

theorem xGo_def (rL : EuclideanSpace ℝ (Fin 3)) :
    xGo rL = Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2) := by rfl

@[simp]
theorem xGo_apply (rL : EuclideanSpace ℝ (Fin 3)) :
    xGo rL = Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2) := by rfl

/-- Negative altitude `-r_z` in frame `L` (`z_go = z_f - z` with target `z_f = 0`). -/
def zGo (rL : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(rL 2)

theorem zGo_def (rL : EuclideanSpace ℝ (Fin 3)) : zGo rL = -(rL 2) := by rfl

@[simp]
theorem zGo_apply (rL : EuclideanSpace ℝ (Fin 3)) : zGo rL = -(rL 2) := by rfl

/-- First guidance-frame basis vector `x̂_G^L = (1 / x_go) [-r_x, -r_y, 0]^T`. -/
noncomputable def guidanceBasisX (rL : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(rL 0) / xGo rL, -(rL 1) / xGo rL, 0]

theorem guidanceBasisX_def (rL : EuclideanSpace ℝ (Fin 3)) :
    guidanceBasisX rL = WithLp.toLp 2 ![-(rL 0) / xGo rL, -(rL 1) / xGo rL, 0] := by rfl

@[simp]
theorem guidanceBasisX_apply (rL : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    guidanceBasisX rL i = ![-(rL 0) / xGo rL, -(rL 1) / xGo rL, 0] i := by rfl

/-- Third guidance-frame basis vector `ẑ_G^L = [0, 0, 1]^T`. -/
noncomputable def guidanceBasisZ : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 1]

theorem guidanceBasisZ_def : guidanceBasisZ = WithLp.toLp 2 ![0, 0, 1] := by rfl

@[simp]
theorem guidanceBasisZ_apply (i : Fin 3) : guidanceBasisZ i = ![0, 0, 1] i := by rfl

/-- Second guidance-frame basis vector `ŷ_G^L = ẑ_G^L × x̂_G^L = (1 / x_go) [r_y, -r_x, 0]^T`. -/
noncomputable def guidanceBasisY (rL : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![rL 1 / xGo rL, -(rL 0) / xGo rL, 0]

theorem guidanceBasisY_def (rL : EuclideanSpace ℝ (Fin 3)) :
    guidanceBasisY rL = WithLp.toLp 2 ![rL 1 / xGo rL, -(rL 0) / xGo rL, 0] := by rfl

@[simp]
theorem guidanceBasisY_apply (rL : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    guidanceBasisY rL i = ![rL 1 / xGo rL, -(rL 0) / xGo rL, 0] i := by rfl

/-- Direction cosine matrix `T_{G/L}` transforming frame-`L` coordinates to frame `G`. -/
noncomputable def guidanceDCM (rL : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then guidanceBasisX rL j
    else if i = 1 then guidanceBasisY rL j
    else guidanceBasisZ j

theorem guidanceDCM_def (rL : EuclideanSpace ℝ (Fin 3)) :
    guidanceDCM rL = Matrix.of fun i j ↦
      if i = 0 then guidanceBasisX rL j
      else if i = 1 then guidanceBasisY rL j
      else guidanceBasisZ j := by rfl

@[simp]
theorem guidanceDCM_apply (rL : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    guidanceDCM rL i j =
      if i = 0 then guidanceBasisX rL j
      else if i = 1 then guidanceBasisY rL j
      else guidanceBasisZ j := by rfl

/-- Coordinate transformation `w ↦ T_{G/L} w` from frame `L` to frame `G`. -/
noncomputable def frameLToG (rL wL : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (guidanceDCM rL *ᵥ wL.ofLp)

theorem frameLToG_def (rL wL : EuclideanSpace ℝ (Fin 3)) :
    frameLToG rL wL = WithLp.toLp 2 (guidanceDCM rL *ᵥ wL.ofLp) := by rfl

@[simp]
theorem frameLToG_apply (rL wL : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    frameLToG rL wL i = (guidanceDCM rL *ᵥ wL.ofLp) i := by rfl

/-- Inverse coordinate transformation `w ↦ T_{G/L}ᵀ w` from frame `G` to frame `L`. -/
noncomputable def frameGToL (rL wG : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((guidanceDCM rL)ᵀ *ᵥ wG.ofLp)

theorem frameGToL_def (rL wG : EuclideanSpace ℝ (Fin 3)) :
    frameGToL rL wG = WithLp.toLp 2 ((guidanceDCM rL)ᵀ *ᵥ wG.ofLp) := by rfl

@[simp]
theorem frameGToL_apply (rL wG : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    frameGToL rL wG i = ((guidanceDCM rL)ᵀ *ᵥ wG.ofLp) i := by rfl

/-- Desired velocity vector `v_d^G = [v* cos γ*, 0, v* sin γ*]^T` expressed in frame `G`. -/
noncomputable def desiredVelG (vStar γStar : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![vStar * Real.cos γStar, 0, vStar * Real.sin γStar]

theorem desiredVelG_def (vStar γStar : ℝ) :
    desiredVelG vStar γStar =
      WithLp.toLp 2 ![vStar * Real.cos γStar, 0, vStar * Real.sin γStar] := by rfl

@[simp]
theorem desiredVelG_apply (vStar γStar : ℝ) (i : Fin 3) :
    desiredVelG vStar γStar i = ![vStar * Real.cos γStar, 0, vStar * Real.sin γStar] i := by rfl

/-- Velocity Jacobian matrix `F_{v_d}` of `(f_x, 0, f_z)` with respect to `(v_x*, 0, v_z*)`
where `v_d = sqrt(v_x*^2 + v_z*^2)`. -/
noncomputable def gtJacVel (β vx vz : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let v := Real.sqrt (vx ^ 2 + vz ^ 2)
  let dfxVx := (2 * β * vx ^ 2 + 2 * β * v ^ 2 - v * vz) / v
  let dfxVz := (2 * β * vx * vz - v * vx) / v
  let dfzVx := (2 * β * vx * vz - 2 * v * vx) / v
  let dfzVz := (2 * β * vz ^ 2 + 2 * β * v ^ 2 - 4 * v * vz) / v
  !![dfxVx, 0, dfxVz; 0, 0, 0; dfzVx, 0, dfzVz]

theorem gtJacVel_def (β vx vz : ℝ) :
    gtJacVel β vx vz =
      let v := Real.sqrt (vx ^ 2 + vz ^ 2)
      let dfxVx := (2 * β * vx ^ 2 + 2 * β * v ^ 2 - v * vz) / v
      let dfxVz := (2 * β * vx * vz - v * vx) / v
      let dfzVx := (2 * β * vx * vz - 2 * v * vx) / v
      let dfzVz := (2 * β * vz ^ 2 + 2 * β * v ^ 2 - 4 * v * vz) / v
      !![dfxVx, 0, dfxVz; 0, 0, 0; dfzVx, 0, dfzVz] := by rfl

@[simp]
theorem gtJacVel_apply (β vx vz : ℝ) (i j : Fin 3) :
    gtJacVel β vx vz i j =
      let v := Real.sqrt (vx ^ 2 + vz ^ 2)
      let dfxVx := (2 * β * vx ^ 2 + 2 * β * v ^ 2 - v * vz) / v
      let dfxVz := (2 * β * vx * vz - v * vx) / v
      let dfzVx := (2 * β * vx * vz - 2 * v * vx) / v
      let dfzVz := (2 * β * vz ^ 2 + 2 * β * v ^ 2 - 4 * v * vz) / v
      (!![dfxVx, 0, dfxVz; 0, 0, 0; dfzVx, 0, dfzVz] : Matrix (Fin 3) (Fin 3) ℝ) i j := by rfl

/-- Minor determinant `(∂f_x/∂v_x*)(∂f_z/∂v_z*) - (∂f_z/∂v_x*)(∂f_x/∂v_z*)` of `F_{v_d}`. -/
noncomputable def gtJacVelDet (β vx vz : ℝ) : ℝ :=
  gtJacVel β vx vz 0 0 * gtJacVel β vx vz 2 2 -
    gtJacVel β vx vz 2 0 * gtJacVel β vx vz 0 2

theorem gtJacVelDet_def (β vx vz : ℝ) :
    gtJacVelDet β vx vz =
      gtJacVel β vx vz 0 0 * gtJacVel β vx vz 2 2 -
        gtJacVel β vx vz 2 0 * gtJacVel β vx vz 0 2 := by rfl

@[simp]
theorem gtJacVelDet_apply (β vx vz : ℝ) :
    gtJacVelDet β vx vz =
      gtJacVel β vx vz 0 0 * gtJacVel β vx vz 2 2 -
        gtJacVel β vx vz 2 0 * gtJacVel β vx vz 0 2 := by rfl

/-- Extended 2×2 pseudoinverse `F_{v_d}^†` in frame `G`. -/
noncomputable def gtJacVelInv (β vx vz : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (gtJacVelDet β vx vz)⁻¹ •
    !![gtJacVel β vx vz 2 2, 0, -gtJacVel β vx vz 0 2;
       0, 0, 0;
       -gtJacVel β vx vz 2 0, 0, gtJacVel β vx vz 0 0]

theorem gtJacVelInv_def (β vx vz : ℝ) :
    gtJacVelInv β vx vz =
      (gtJacVelDet β vx vz)⁻¹ •
        !![gtJacVel β vx vz 2 2, 0, -gtJacVel β vx vz 0 2;
           0, 0, 0;
           -gtJacVel β vx vz 2 0, 0, gtJacVel β vx vz 0 0] := by rfl

@[simp]
theorem gtJacVelInv_apply (β vx vz : ℝ) (i j : Fin 3) :
    gtJacVelInv β vx vz i j =
      ((gtJacVelDet β vx vz)⁻¹ •
        (!![gtJacVel β vx vz 2 2, 0, -gtJacVel β vx vz 0 2;
            0, 0, 0;
            -gtJacVel β vx vz 2 0, 0, gtJacVel β vx vz 0 0] :
          Matrix (Fin 3) (Fin 3) ℝ)) i j := by rfl

/-- Position-to-go Jacobian `F_{r_go}` in frame `G`. -/
noncomputable def gtJacPos (β g : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(4 * β ^ 2 - 1) * g, 0, 0; 0, 0, 0; 0, 0, -(4 * β ^ 2 - 4) * g]

theorem gtJacPos_def (β g : ℝ) :
    gtJacPos β g =
      !![-(4 * β ^ 2 - 1) * g, 0, 0; 0, 0, 0; 0, 0, -(4 * β ^ 2 - 4) * g] := by rfl

@[simp]
theorem gtJacPos_apply (β g : ℝ) (i j : Fin 3) :
    gtJacPos β g i j =
      (!![-(4 * β ^ 2 - 1) * g, 0, 0; 0, 0, 0; 0, 0, -(4 * β ^ 2 - 4) * g] :
        Matrix (Fin 3) (Fin 3) ℝ) i j := by rfl

/-- Partial-derivative vector `F_β = [∂f_x/∂β, 0, ∂f_z/∂β]^T` in frame `G`. -/
noncomputable def gtJacBeta (β g xGo zGo vx vz : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let v := Real.sqrt (vx ^ 2 + vz ^ 2)
  WithLp.toLp 2 ![2 * v * vx - 8 * β * g * xGo, 0, 2 * v * vz - 8 * β * g * zGo]

theorem gtJacBeta_def (β g xGo zGo vx vz : ℝ) :
    gtJacBeta β g xGo zGo vx vz =
      let v := Real.sqrt (vx ^ 2 + vz ^ 2)
      WithLp.toLp 2 ![2 * v * vx - 8 * β * g * xGo, 0, 2 * v * vz - 8 * β * g * zGo] := by rfl

@[simp]
theorem gtJacBeta_apply (β g xGo zGo vx vz : ℝ) (i : Fin 3) :
    gtJacBeta β g xGo zGo vx vz i =
      let v := Real.sqrt (vx ^ 2 + vz ^ 2)
      ![2 * v * vx - 8 * β * g * xGo, 0, 2 * v * vz - 8 * β * g * zGo] i := by rfl

/-- Angular velocity vector `ω_{G/L}^G = [0, 0, -v_{y_G} / x_go]^T` expressed in frame `G`. -/
noncomputable def guidanceAngVelG (xGo vyG : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, -(vyG / xGo)]

theorem guidanceAngVelG_def (xGo vyG : ℝ) :
    guidanceAngVelG xGo vyG = WithLp.toLp 2 ![0, 0, -(vyG / xGo)] := by rfl

@[simp]
theorem guidanceAngVelG_apply (xGo vyG : ℝ) (i : Fin 3) :
    guidanceAngVelG xGo vyG i = ![0, 0, -(vyG / xGo)] i := by rfl

/-- Feedforward diagonal matrix `Ω = diag(0, v_x* / x_go, 0)` in frame `G`. -/
noncomputable def feedforwardOmega (vx xGo : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, vx / xGo, 0; 0, 0, 0]

theorem feedforwardOmega_def (vx xGo : ℝ) :
    feedforwardOmega vx xGo = !![0, 0, 0; 0, vx / xGo, 0; 0, 0, 0] := by rfl

@[simp]
theorem feedforwardOmega_apply (vx xGo : ℝ) (i j : Fin 3) :
    feedforwardOmega vx xGo i j =
      (!![0, 0, 0; 0, vx / xGo, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) i j := by rfl

/-- Estimated time-to-go `t̂_go = (β v_d - v_z*) / ((β² - 1) g) + ‖e‖ / (β g)`. -/
noncomputable def timeToGoEst (β g vx vz : ℝ) (e : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let v := Real.sqrt (vx ^ 2 + vz ^ 2)
  (β * v - vz) / ((β ^ 2 - 1) * g) + ‖e‖ / (β * g)

theorem timeToGoEst_def (β g vx vz : ℝ) (e : EuclideanSpace ℝ (Fin 3)) :
    timeToGoEst β g vx vz e =
      let v := Real.sqrt (vx ^ 2 + vz ^ 2)
      (β * v - vz) / ((β ^ 2 - 1) * g) + ‖e‖ / (β * g) := by rfl

@[simp]
theorem timeToGoEst_apply (β g vx vz : ℝ) (e : EuclideanSpace ℝ (Fin 3)) :
    timeToGoEst β g vx vz e =
      let v := Real.sqrt (vx ^ 2 + vz ^ 2)
      (β * v - vz) / ((β ^ 2 - 1) * g) + ‖e‖ / (β * g) := by rfl

/-- First form of the velocity-tracking acceleration command `a_trk^G` expressed in frame `G`. -/
noncomputable def trackingAccelG (β βDot g k tHat xGo zGo vx vz : ℝ)
    (vG : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let vdG : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![vx, 0, vz]
  let eG := vdG - vG
  let vDotG :=
    WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacPos β g *ᵥ vG.ofLp)) -
      βDot • WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacBeta β g xGo zGo vx vz).ofLp)
  let coriolis := WithLp.toLp 2 (crossProduct (guidanceAngVelG xGo (vG 1)).ofLp vdG.ofLp)
  vDotG + coriolis - landerGravity g + (k / tHat) • eG

theorem trackingAccelG_def (β βDot g k tHat xGo zGo vx vz : ℝ)
    (vG : EuclideanSpace ℝ (Fin 3)) :
    trackingAccelG β βDot g k tHat xGo zGo vx vz vG =
      let vdG : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![vx, 0, vz]
      let eG := vdG - vG
      let vDotG :=
        WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacPos β g *ᵥ vG.ofLp)) -
          βDot • WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacBeta β g xGo zGo vx vz).ofLp)
      let coriolis := WithLp.toLp 2 (crossProduct (guidanceAngVelG xGo (vG 1)).ofLp vdG.ofLp)
      vDotG + coriolis - landerGravity g + (k / tHat) • eG := by rfl

@[simp]
theorem trackingAccelG_apply (β βDot g k tHat xGo zGo vx vz : ℝ)
    (vG : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    trackingAccelG β βDot g k tHat xGo zGo vx vz vG i =
      (WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacPos β g *ᵥ vG.ofLp)) -
        βDot • WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacBeta β g xGo zGo vx vz).ofLp) +
        WithLp.toLp 2 (crossProduct (guidanceAngVelG xGo (vG 1)).ofLp
          (WithLp.toLp 2 ![vx, 0, vz] : EuclideanSpace ℝ (Fin 3)).ofLp) -
        landerGravity g +
        (k / tHat) • ((WithLp.toLp 2 ![vx, 0, vz] : EuclideanSpace ℝ (Fin 3)) - vG)) i := by
  rfl

/-- Decomposed form of `a_trk^G` separating gravity-turn acceleration, feedback, and
feedforward terms. -/
noncomputable def trackingAccelGDecomp (β βDot g k tHat xGo zGo vx vz : ℝ)
    (vG : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let v := Real.sqrt (vx ^ 2 + vz ^ 2)
  let vdG : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![vx, 0, vz]
  let eG := vdG - vG
  let gtTerm :=
    (-(β * g / v)) • vdG -
      βDot • WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacBeta β g xGo zGo vx vz).ofLp)
  let fbTerm := (k / tHat) • eG
  let ffTerm :=
    -WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacPos β g *ᵥ eG.ofLp)) +
      WithLp.toLp 2 (feedforwardOmega vx xGo *ᵥ eG.ofLp)
  gtTerm + fbTerm + ffTerm

theorem trackingAccelGDecomp_def (β βDot g k tHat xGo zGo vx vz : ℝ)
    (vG : EuclideanSpace ℝ (Fin 3)) :
    trackingAccelGDecomp β βDot g k tHat xGo zGo vx vz vG =
      let v := Real.sqrt (vx ^ 2 + vz ^ 2)
      let vdG : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![vx, 0, vz]
      let eG := vdG - vG
      let gtTerm :=
        (-(β * g / v)) • vdG -
          βDot • WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacBeta β g xGo zGo vx vz).ofLp)
      let fbTerm := (k / tHat) • eG
      let ffTerm :=
        -WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacPos β g *ᵥ eG.ofLp)) +
          WithLp.toLp 2 (feedforwardOmega vx xGo *ᵥ eG.ofLp)
      gtTerm + fbTerm + ffTerm := by rfl

@[simp]
theorem trackingAccelGDecomp_apply (β βDot g k tHat xGo zGo vx vz : ℝ)
    (vG : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    trackingAccelGDecomp β βDot g k tHat xGo zGo vx vz vG i =
      (((-(β * g / Real.sqrt (vx ^ 2 + vz ^ 2))) •
          (WithLp.toLp 2 ![vx, 0, vz] : EuclideanSpace ℝ (Fin 3)) -
        βDot • WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacBeta β g xGo zGo vx vz).ofLp)) +
        (k / tHat) • ((WithLp.toLp 2 ![vx, 0, vz] : EuclideanSpace ℝ (Fin 3)) - vG) +
        (-WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ
          (gtJacPos β g *ᵥ ((WithLp.toLp 2 ![vx, 0, vz] : EuclideanSpace ℝ (Fin 3)) - vG).ofLp)) +
          WithLp.toLp 2 (feedforwardOmega vx xGo *ᵥ
            ((WithLp.toLp 2 ![vx, 0, vz] : EuclideanSpace ℝ (Fin 3)) - vG).ofLp))) i := by rfl

/-- Time-varying thrust-to-weight profile `β(t) = C_β * T_max / (m * g)`. -/
noncomputable def timeVaryingBeta (cBeta tMax m g : ℝ) : ℝ :=
  cBeta * tMax / (m * g)

theorem timeVaryingBeta_def (cBeta tMax m g : ℝ) :
    timeVaryingBeta cBeta tMax m g = cBeta * tMax / (m * g) := by rfl

@[simp]
theorem timeVaryingBeta_apply (cBeta tMax m g : ℝ) :
    timeVaryingBeta cBeta tMax m g = cBeta * tMax / (m * g) := by rfl

/-- Approximate rate `β̇ ≈ β² g / c` along the gravity-turn trajectory. -/
noncomputable def timeVaryingBetaDotApprox (β g c : ℝ) : ℝ :=
  β ^ 2 * g / c

theorem timeVaryingBetaDotApprox_def (β g c : ℝ) :
    timeVaryingBetaDotApprox β g c = β ^ 2 * g / c := by rfl

@[simp]
theorem timeVaryingBetaDotApprox_apply (β g c : ℝ) :
    timeVaryingBetaDotApprox β g c = β ^ 2 * g / c := by rfl

end TrackingControlDefs

/-! ### 4. Ground Collision Avoidance and Thrust Saturation (Sections 4.5–4.6) -/

section CollisionAndSaturationDefs

/-- Quadratic coefficient `a_p = v_z² - (v · v) sin² φ` for ray-cone intersection. -/
noncomputable def glideSlopeQuadCoeff (v : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) : ℝ :=
  v 2 ^ 2 - inner ℝ v v * Real.sin φ ^ 2

theorem glideSlopeQuadCoeff_def (v : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    glideSlopeQuadCoeff v φ = v 2 ^ 2 - inner ℝ v v * Real.sin φ ^ 2 := by rfl

@[simp]
theorem glideSlopeQuadCoeff_apply (v : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    glideSlopeQuadCoeff v φ = v 2 ^ 2 - inner ℝ v v * Real.sin φ ^ 2 := by rfl

/-- Linear coefficient `b_p = r_z v_z - (r · v) sin² φ` for ray-cone intersection. -/
noncomputable def glideSlopeLinCoeff (r v : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) : ℝ :=
  r 2 * v 2 - inner ℝ r v * Real.sin φ ^ 2

theorem glideSlopeLinCoeff_def (r v : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    glideSlopeLinCoeff r v φ = r 2 * v 2 - inner ℝ r v * Real.sin φ ^ 2 := by rfl

@[simp]
theorem glideSlopeLinCoeff_apply (r v : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    glideSlopeLinCoeff r v φ = r 2 * v 2 - inner ℝ r v * Real.sin φ ^ 2 := by rfl

/-- Constant coefficient `c_p = r_z² - (r · r) sin² φ` for ray-cone intersection. -/
noncomputable def glideSlopeConstCoeff (r : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) : ℝ :=
  r 2 ^ 2 - inner ℝ r r * Real.sin φ ^ 2

theorem glideSlopeConstCoeff_def (r : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    glideSlopeConstCoeff r φ = r 2 ^ 2 - inner ℝ r r * Real.sin φ ^ 2 := by rfl

@[simp]
theorem glideSlopeConstCoeff_apply (r : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    glideSlopeConstCoeff r φ = r 2 ^ 2 - inner ℝ r r * Real.sin φ ^ 2 := by rfl

/-- Predicted intersection time `t_p = (-b_p - sqrt(|b_p² - a_p c_p|)) / a_p`. -/
noncomputable def glideSlopePredTime (r v : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) : ℝ :=
  let ap := glideSlopeQuadCoeff v φ
  let bp := glideSlopeLinCoeff r v φ
  let cp := glideSlopeConstCoeff r φ
  (-bp - Real.sqrt |bp ^ 2 - ap * cp|) / ap

theorem glideSlopePredTime_def (r v : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    glideSlopePredTime r v φ =
      let ap := glideSlopeQuadCoeff v φ
      let bp := glideSlopeLinCoeff r v φ
      let cp := glideSlopeConstCoeff r φ
      (-bp - Real.sqrt |bp ^ 2 - ap * cp|) / ap := by rfl

@[simp]
theorem glideSlopePredTime_apply (r v : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    glideSlopePredTime r v φ =
      (-glideSlopeLinCoeff r v φ -
        Real.sqrt |glideSlopeLinCoeff r v φ ^ 2 -
          glideSlopeQuadCoeff v φ * glideSlopeConstCoeff r φ|) /
        glideSlopeQuadCoeff v φ := by rfl

/-- Predicted intersection point `r_p = r + t_p v` on the glide-slope cone. -/
noncomputable def glideSlopePredPoint (r v : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  r + glideSlopePredTime r v φ • v

theorem glideSlopePredPoint_def (r v : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    glideSlopePredPoint r v φ = r + glideSlopePredTime r v φ • v := by rfl

@[simp]
theorem glideSlopePredPoint_apply (r v : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    glideSlopePredPoint r v φ = r + glideSlopePredTime r v φ • v := by rfl

/-- Unit inward tangent-plane normal `n̂_p^L` to the glide-slope cone at `r_p` (with fallback
`[0, 0, 1]^T` when `φ = 0`). -/
noncomputable def coneTangentNormal (rp : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  if φ = 0 then
    WithLp.toLp 2 ![0, 0, 1]
  else
    let denom := Real.sqrt
      ((rp 0 ^ 2 + rp 1 ^ 2) * Real.sin φ ^ 4 + rp 2 ^ 2 * Real.cos φ ^ 4)
    (1 / denom) • WithLp.toLp 2
      ![-(rp 0) * Real.sin φ ^ 2, -(rp 1) * Real.sin φ ^ 2, rp 2 * Real.cos φ ^ 2]

theorem coneTangentNormal_def (rp : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    coneTangentNormal rp φ =
      if φ = 0 then
        WithLp.toLp 2 ![0, 0, 1]
      else
        let denom := Real.sqrt
          ((rp 0 ^ 2 + rp 1 ^ 2) * Real.sin φ ^ 4 + rp 2 ^ 2 * Real.cos φ ^ 4)
        (1 / denom) • WithLp.toLp 2
          ![-(rp 0) * Real.sin φ ^ 2, -(rp 1) * Real.sin φ ^ 2, rp 2 * Real.cos φ ^ 2] := by rfl

@[simp]
theorem coneTangentNormal_zero (rp : EuclideanSpace ℝ (Fin 3)) :
    coneTangentNormal rp 0 = WithLp.toLp 2 ![0, 0, 1] := by
  simp [coneTangentNormal_def]

/-- Safety distance `s = max((r - r_p) · n̂_p - δ, ε)` to the shifted tangent plane. -/
noncomputable def planeSafetyDist (r rp np : EuclideanSpace ℝ (Fin 3)) (δ ε : ℝ) : ℝ :=
  max (inner ℝ (r - rp) np - δ) ε

theorem planeSafetyDist_def (r rp np : EuclideanSpace ℝ (Fin 3)) (δ ε : ℝ) :
    planeSafetyDist r rp np δ ε = max (inner ℝ (r - rp) np - δ) ε := by rfl

@[simp]
theorem planeSafetyDist_apply (r rp np : EuclideanSpace ℝ (Fin 3)) (δ ε : ℝ) :
    planeSafetyDist r rp np δ ε = max (inner ℝ (r - rp) np - δ) ε := by rfl

/-- Normal collision-avoidance deceleration `a_n`. -/
noncomputable def normalAvoidAccel (v np gVec : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  if inner ℝ v np < 0 then
    (-inner ℝ gVec np + (inner ℝ v np) ^ 2 / (2 * s)) • np
  else
    0

theorem normalAvoidAccel_def (v np gVec : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    normalAvoidAccel v np gVec s =
      if inner ℝ v np < 0 then
        (-inner ℝ gVec np + (inner ℝ v np) ^ 2 / (2 * s)) • np
      else
        0 := by rfl

@[simp]
theorem normalAvoidAccel_apply (v np gVec : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    normalAvoidAccel v np gVec s =
      if inner ℝ v np < 0 then
        (-inner ℝ gVec np + (inner ℝ v np) ^ 2 / (2 * s)) • np
      else
        0 := by rfl

/-- Linear sigmoid activation `σ(x, a, b)` clamped to `[0, 1]`. -/
noncomputable def linearSigmoid (x a b : ℝ) : ℝ :=
  if x < a then 0
  else if b < x then 1
  else (x - a) / (b - a)

theorem linearSigmoid_def (x a b : ℝ) :
    linearSigmoid x a b =
      if x < a then 0 else if b < x then 1 else (x - a) / (b - a) := by rfl

@[simp]
theorem linearSigmoid_apply (x a b : ℝ) :
    linearSigmoid x a b =
      if x < a then 0 else if b < x then 1 else (x - a) / (b - a) := by rfl

/-- Smoothly activated tangent-plane collision-avoidance acceleration `a_col^L`. -/
noncomputable def collisionAvoidAccel (an : EuclideanSpace ℝ (Fin 3))
    (cUnder cOver tMax m : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  linearSigmoid ‖an‖ (cUnder * (tMax / m)) (cOver * (tMax / m)) • an

theorem collisionAvoidAccel_def (an : EuclideanSpace ℝ (Fin 3)) (cUnder cOver tMax m : ℝ) :
    collisionAvoidAccel an cUnder cOver tMax m =
      linearSigmoid ‖an‖ (cUnder * (tMax / m)) (cOver * (tMax / m)) • an := by rfl

@[simp]
theorem collisionAvoidAccel_apply (an : EuclideanSpace ℝ (Fin 3)) (cUnder cOver tMax m : ℝ) :
    collisionAvoidAccel an cUnder cOver tMax m =
      linearSigmoid ‖an‖ (cUnder * (tMax / m)) (cOver * (tMax / m)) • an := by rfl

/-- Heuristic switching collision-avoidance acceleration command. -/
noncomputable def collisionAvoidCmd (e aTrk an : EuclideanSpace ℝ (Fin 3))
    (cE cUnder cOver tMax m : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if ‖e‖ < cE ∧ ‖aTrk‖ < tMax / m then 0
  else collisionAvoidAccel an cUnder cOver tMax m

theorem collisionAvoidCmd_def (e aTrk an : EuclideanSpace ℝ (Fin 3))
    (cE cUnder cOver tMax m : ℝ) :
    collisionAvoidCmd e aTrk an cE cUnder cOver tMax m =
      if ‖e‖ < cE ∧ ‖aTrk‖ < tMax / m then 0
      else collisionAvoidAccel an cUnder cOver tMax m := by rfl

@[simp]
theorem collisionAvoidCmd_apply (e aTrk an : EuclideanSpace ℝ (Fin 3))
    (cE cUnder cOver tMax m : ℝ) :
    collisionAvoidCmd e aTrk an cE cUnder cOver tMax m =
      if ‖e‖ < cE ∧ ‖aTrk‖ < tMax / m then 0
      else collisionAvoidAccel an cUnder cOver tMax m := by rfl

/-- Two-sided vector magnitude saturation `sat(x, a, b)` on any real inner product space. -/
noncomputable def vecSat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (a b : ℝ) : E :=
  if ‖x‖ < a then (a / ‖x‖) • x
  else if b < ‖x‖ then (b / ‖x‖) • x
  else x

theorem vecSat_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (a b : ℝ) :
    vecSat x a b =
      if ‖x‖ < a then (a / ‖x‖) • x
      else if b < ‖x‖ then (b / ‖x‖) • x
      else x := by rfl

@[simp]
theorem vecSat_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (a b : ℝ) :
    vecSat x a b =
      if ‖x‖ < a then (a / ‖x‖) • x
      else if b < ‖x‖ then (b / ‖x‖) • x
      else x := by rfl

/-- Repaired ball-constrained vector fitting operator `fit(x, y, c)` preserving the direction
component along `x` while enforcing `‖x + fit(x, y, c)‖ ≤ c` whenever `‖x‖ ≤ c`. -/
noncomputable def vecFit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (c : ℝ) : E :=
  if c < ‖x‖ then 0
  else if inner ℝ x y < 0 then
    let xHat := (1 / ‖x‖) • x
    vecSat (y - inner ℝ y xHat • xHat) 0 (Real.sqrt (c ^ 2 - ‖x‖ ^ 2))
  else
    let yHat := (1 / ‖y‖) • y
    let xyHat := inner ℝ x yHat
    vecSat y 0 (-xyHat + Real.sqrt (xyHat ^ 2 + c ^ 2 - ‖x‖ ^ 2))

theorem vecFit_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (c : ℝ) :
    vecFit x y c =
      if c < ‖x‖ then 0
      else if inner ℝ x y < 0 then
        let xHat := (1 / ‖x‖) • x
        vecSat (y - inner ℝ y xHat • xHat) 0 (Real.sqrt (c ^ 2 - ‖x‖ ^ 2))
      else
        let yHat := (1 / ‖y‖) • y
        let xyHat := inner ℝ x yHat
        vecSat y 0 (-xyHat + Real.sqrt (xyHat ^ 2 + c ^ 2 - ‖x‖ ^ 2)) := by rfl

@[simp]
theorem vecFit_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (c : ℝ) :
    vecFit x y c =
      if c < ‖x‖ then 0
      else if inner ℝ x y < 0 then
        let xHat := (1 / ‖x‖) • x
        vecSat (y - inner ℝ y xHat • xHat) 0 (Real.sqrt (c ^ 2 - ‖x‖ ^ 2))
      else
        let yHat := (1 / ‖y‖) • y
        let xyHat := inner ℝ x yHat
        vecSat y 0 (-xyHat + Real.sqrt (xyHat ^ 2 + c ^ 2 - ‖x‖ ^ 2)) := by rfl

/-- Literal source expression for `fit(x, y, c)` from the third branch of `\eqref{fit_func}`
(which has `+ x · ŷ` instead of `- x · ŷ`), kept only for the errata counterexample. -/
noncomputable def vecFitSourceLiteral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (c r : ℝ) : E :=
  if c < ‖x‖ then 0
  else if inner ℝ x y < 0 then
    let xHat := (1 / ‖x‖) • x
    vecSat (y - inner ℝ y xHat • xHat) 0 (Real.sqrt (r ^ 2 - c ^ 2))
  else
    let yHat := (1 / ‖y‖) • y
    let xyHat := inner ℝ x yHat
    vecSat y 0 (xyHat + Real.sqrt (xyHat ^ 2 + c ^ 2 - ‖x‖ ^ 2))

theorem vecFitSourceLiteral_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (c r : ℝ) :
    vecFitSourceLiteral x y c r =
      if c < ‖x‖ then 0
      else if inner ℝ x y < 0 then
        let xHat := (1 / ‖x‖) • x
        vecSat (y - inner ℝ y xHat • xHat) 0 (Real.sqrt (r ^ 2 - c ^ 2))
      else
        let yHat := (1 / ‖y‖) • y
        let xyHat := inner ℝ x yHat
        vecSat y 0 (xyHat + Real.sqrt (xyHat ^ 2 + c ^ 2 - ‖x‖ ^ 2)) := by rfl

@[simp]
theorem vecFitSourceLiteral_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (c r : ℝ) :
    vecFitSourceLiteral x y c r =
      if c < ‖x‖ then 0
      else if inner ℝ x y < 0 then
        let xHat := (1 / ‖x‖) • x
        vecSat (y - inner ℝ y xHat • xHat) 0 (Real.sqrt (r ^ 2 - c ^ 2))
      else
        let yHat := (1 / ‖y‖) • y
        let xyHat := inner ℝ x yHat
        vecSat y 0 (xyHat + Real.sqrt (xyHat ^ 2 + c ^ 2 - ‖x‖ ^ 2)) := by rfl

/-- Final saturated acceleration command `u = sat(a_col + fit(a_col, a_trk, T_max/m), T_min/m,
T_max/m)`. -/
noncomputable def totalThrustAccel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (aCol aTrk : E) (tMin tMax m : ℝ) : E :=
  vecSat (aCol + vecFit aCol aTrk (tMax / m)) (tMin / m) (tMax / m)

theorem totalThrustAccel_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (aCol aTrk : E) (tMin tMax m : ℝ) :
    totalThrustAccel aCol aTrk tMin tMax m =
      vecSat (aCol + vecFit aCol aTrk (tMax / m)) (tMin / m) (tMax / m) := by rfl

@[simp]
theorem totalThrustAccel_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (aCol aTrk : E) (tMin tMax m : ℝ) :
    totalThrustAccel aCol aTrk tMin tMax m =
      vecSat (aCol + vecFit aCol aTrk (tMax / m)) (tMin / m) (tMax / m) := by rfl

end CollisionAndSaturationDefs

end Papers.arxiv_2409_01465
