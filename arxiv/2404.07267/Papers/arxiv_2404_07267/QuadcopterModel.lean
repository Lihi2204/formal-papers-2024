module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Amiri, Mehdi Hosseinzadeh,
   "Closed-Loop Model Identification and MPC-based Navigation of Quadcopters: A Case Study of
   Parrot Bebop 2", arXiv:2404.07267 (v1), https://arxiv.org/abs/2404.07267v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order.Compact

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed-Loop Quadcopter Position Model and Analytical Step Responses

Formalization of Section 2 ("Closed-Loop Model Identification") of Mohsen Amiri and Mehdi
Hosseinzadeh, *"Closed-Loop Model Identification and MPC-based Navigation of Quadcopters: A Case
Study of Parrot Bebop 2"*, `arXiv:2404.07267v1`, under standard Lean axioms.

## Main declarations

- `QuadcopterParams`, `bebop2Params`: second-order decoupled translational quadcopter model
  parameters $(\alpha_x, \alpha_y, \alpha_z, \beta_x, \beta_y, \beta_z) \in \mathbb{R}^6$ and the
  identified Parrot Bebop 2 parameter values.
- `stateMatrixAc`, `inputMatrixBc`, `outputMatrixCc`: continuous-time 6-state LTI system matrices
  $(A_c, B_c, C_c)$ for state $x = [p_x, \dot{p}_x, p_y, \dot{p}_y, p_z, \dot{p}_z]^\top$,
  input $u = [u_x, u_y, u_z]^\top$, and output $y = [p_x, p_y, p_z]^\top$.
- `IsSecondOrderPositionTrajectory`, `IsStateSpaceTrajectory`,
  `isStateSpaceTrajectory_iff_isSecondOrderPositionTrajectory`,
  `isSecondOrderPositionTrajectory_iff_isStateSpaceTrajectory`: second-order position ODEs and
  equivalence with the continuous-time 6-state LTI state-space representation.
- `PDGains`, `bebop2PDGains`, `pdPositionControl`, `pdYawControl`,
  `closedLoopPD_trackingError_ode`, `closedLoopPD_constantSetpoint_ode`: nominal PD position and
  yaw control laws, Parrot Bebop 2 controller gains, and the resulting closed-loop second-order
  tracking error ODEs.
- `identificationReference`, `identificationReference_periodic`, `quadcopterInputSet`,
  `convex_quadcopterInputSet`, `isCompact_quadcopterInputSet`, `isClosed_quadcopterInputSet`,
  `zero_mem_interior_quadcopterInputSet`: multi-sine identification reference trajectory, its
  $20\text{ s}$ periodicity, and convexity, compactness, closedness, and nonempty interior at
  the origin of the admissible control input set $\mathcal{U}$.
- `freeVelocityPosition`, `hasDerivAt_freeVelocityPosition`, `freeVelocityPosition_ode`,
  `tendsto_freeVelocityPosition_atTop`, `tendsto_deriv_freeVelocityPosition_atTop`: closed-form
  unforced velocity-decay solution, second-order ODE verification, initial conditions, and
  asymptotic limits.
- `stepInputPosition`, `hasDerivAt_stepInputPosition`, `stepInputPosition_ode`,
  `tendsto_deriv_stepInputPosition_atTop`: closed-form constant-input step response (restoring
  the input gain $\beta$), second-order ODE verification, initial conditions, and steady-state
  velocity limit.

## Source correspondence

Corresponds to Section 2 (`sec:Modeling`, Subsections 2.1 and 2.2) of `arXiv:2404.07267v1`:

- Model equations `(1a)`–`(1c)` and `(2a)`–`(2b)`: `QuadcopterParams`, `stateMatrixAc`,
  `inputMatrixBc`, `outputMatrixCc`, `IsSecondOrderPositionTrajectory`, `IsStateSpaceTrajectory`,
  and `isStateSpaceTrajectory_iff_isSecondOrderPositionTrajectory`.
- Nominal PD controller `(3a)`–`(3d)` and Table 1: `PDGains`, `bebop2PDGains`,
  `pdPositionControl`, `pdYawControl`, `closedLoopPD_trackingError_ode`, and
  `closedLoopPD_constantSetpoint_ode`.
- Multi-sine identification reference `(4)` and input saturation bounds:
  `identificationReference`, `identificationReference_periodic`, `quadcopterInputSet`,
  `convex_quadcopterInputSet`, `isCompact_quadcopterInputSet`, `isClosed_quadcopterInputSet`, and
  `zero_mem_interior_quadcopterInputSet`.
- Identified Parrot Bebop 2 parameters (Table 2) and analytical responses: `bebop2Params`,
  `freeVelocityPosition`, and `stepInputPosition`.

## Formalization Notes

In `arXiv:2404.07267v1`, Section 2.2 (step-response formula for $p_x(t)$ under constant input
$u_x(t) = \sigma$ with $p_x(0) = \dot{p}_x(0) = 0$), the closed-form expression omits the input
gain $\beta_x$, writing
$\frac{\sigma}{\alpha_x} t + \frac{\sigma}{\alpha_x^2}(e^{-\alpha_x t} - 1)$
instead of
$\frac{\beta_x \sigma}{\alpha_x} t + \frac{\beta_x \sigma}{\alpha_x^2}(e^{-\alpha_x t} - 1)$.
The unscaled expression satisfies $\ddot{p}_x + \alpha_x \dot{p}_x = \sigma \neq \beta_x \sigma$
whenever $\beta_x \neq 1$ and $\sigma \neq 0$ (in particular, for the identified Parrot Bebop 2
parameter $\beta_x = -5.4779$). `stepInputPosition` restores the exact factor $\beta$, and
`bebop2_unscaled_stepInputPosition_ne` exhibits the discrepancy on `bebop2Params`.
-/

@[expose] public section

namespace Papers.arxiv_2404_07267

open Filter Matrix Topology

/-! ### Decoupled Second-Order Quadcopter Model and State-Space Matrices -/

/-- Parameters $(\alpha_x, \alpha_y, \alpha_z, \beta_x, \beta_y, \beta_z) \in \mathbb{R}^6$ of the
decoupled second-order linear quadcopter position model. -/
@[ext]
structure QuadcopterParams where
  /-- Linear velocity damping coefficient along the global X axis. -/
  αx : ℝ
  /-- Linear velocity damping coefficient along the global Y axis. -/
  αy : ℝ
  /-- Linear velocity damping coefficient along the global Z axis. -/
  αz : ℝ
  /-- Control input gain along the global X axis (pitch channel). -/
  βx : ℝ
  /-- Control input gain along the global Y axis (roll channel). -/
  βy : ℝ
  /-- Control input gain along the global Z axis (vertical velocity channel). -/
  βz : ℝ

/-- Identified physical parameters for the Parrot Bebop 2 quadcopter. -/
def bebop2Params : QuadcopterParams where
  αx := 0.0527
  αy := 0.0187
  αz := 1.7873
  βx := -5.4779
  βy := -7.0608
  βz := -1.7382

/-- All translational velocity damping coefficients of `bebop2Params` are strictly positive. -/
lemma bebop2Params_α_pos :
    0 < bebop2Params.αx ∧ 0 < bebop2Params.αy ∧ 0 < bebop2Params.αz := by
  simp only [bebop2Params]
  norm_num

/-- All translational input gains of `bebop2Params` are strictly negative under the body-axis
sign convention. -/
lemma bebop2Params_β_neg :
    bebop2Params.βx < 0 ∧ bebop2Params.βy < 0 ∧ bebop2Params.βz < 0 := by
  simp only [bebop2Params]
  norm_num

/-- Continuous-time $6 \times 6$ state matrix $A_c$ for the state vector
$x = [p_x, \dot{p}_x, p_y, \dot{p}_y, p_z, \dot{p}_z]^\top$. -/
def stateMatrixAc (p : QuadcopterParams) : Matrix (Fin 6) (Fin 6) ℝ :=
  ![![0, 1, 0, 0, 0, 0],
    ![0, -p.αx, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, -p.αy, 0, 0],
    ![0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, -p.αz]]

/-- Continuous-time $6 \times 3$ input matrix $B_c$ for the control vector
$u = [u_x, u_y, u_z]^\top$. -/
def inputMatrixBc (p : QuadcopterParams) : Matrix (Fin 6) (Fin 3) ℝ :=
  ![![0, 0, 0],
    ![p.βx, 0, 0],
    ![0, 0, 0],
    ![0, p.βy, 0],
    ![0, 0, 0],
    ![0, 0, p.βz]]

/-- Continuous-time $3 \times 6$ output matrix $C_c$ extracting the global position vector
$y = [p_x, p_y, p_z]^\top$. -/
def outputMatrixCc : Matrix (Fin 3) (Fin 6) ℝ :=
  ![![1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0]]

/-- Component-wise evaluation of `stateMatrixAc p *ᵥ x`. -/
@[simp]
lemma stateMatrixAc_mulVec (p : QuadcopterParams) (x : Fin 6 → ℝ) :
    stateMatrixAc p *ᵥ x = ![x 1, -p.αx * x 1, x 3, -p.αy * x 3, x 5, -p.αz * x 5] := by
  ext i
  fin_cases i <;>
    simp [stateMatrixAc, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

/-- Component-wise evaluation of `inputMatrixBc p *ᵥ u`. -/
@[simp]
lemma inputMatrixBc_mulVec (p : QuadcopterParams) (u : Fin 3 → ℝ) :
    inputMatrixBc p *ᵥ u = ![0, p.βx * u 0, 0, p.βy * u 1, 0, p.βz * u 2] := by
  ext i
  fin_cases i <;>
    simp [inputMatrixBc, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Component-wise evaluation of `outputMatrixCc *ᵥ x`. -/
@[simp]
lemma outputMatrixCc_mulVec (x : Fin 6 → ℝ) :
    outputMatrixCc *ᵥ x = ![x 0, x 2, x 4] := by
  ext i
  fin_cases i <;>
    simp [outputMatrixCc, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

/-- Decoupled second-order translational position dynamics:
$\dot{p}_i = v_i$ and $\dot{v}_i = -\alpha_i v_i + \beta_i u_i$ for $i \in \{x, y, z\}$. -/
def IsSecondOrderPositionTrajectory (p : QuadcopterParams)
    (px py pz vx vy vz ux uy uz : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt px (vx t) t ∧
    HasDerivAt vx (-p.αx * vx t + p.βx * ux t) t ∧
    HasDerivAt py (vy t) t ∧
    HasDerivAt vy (-p.αy * vy t + p.βy * uy t) t ∧
    HasDerivAt pz (vz t) t ∧
    HasDerivAt vz (-p.αz * vz t + p.βz * uz t) t

/-- Unfolding lemma for `IsSecondOrderPositionTrajectory`. -/
lemma isSecondOrderPositionTrajectory_def (p : QuadcopterParams)
    (px py pz vx vy vz ux uy uz : ℝ → ℝ) :
    IsSecondOrderPositionTrajectory p px py pz vx vy vz ux uy uz ↔
      ∀ t : ℝ,
        HasDerivAt px (vx t) t ∧
        HasDerivAt vx (-p.αx * vx t + p.βx * ux t) t ∧
        HasDerivAt py (vy t) t ∧
        HasDerivAt vy (-p.αy * vy t + p.βy * uy t) t ∧
        HasDerivAt pz (vz t) t ∧
        HasDerivAt vz (-p.αz * vz t + p.βz * uz t) t :=
  Iff.rfl

/-- Continuous-time 6-state LTI trajectory predicate:
$\dot{x}(t) = A_c x(t) + B_c u(t)$ componentwise and $y(t) = C_c x(t)$ for all
$t \in \mathbb{R}$. -/
def IsStateSpaceTrajectory (p : QuadcopterParams)
    (x : ℝ → Fin 6 → ℝ) (u : ℝ → Fin 3 → ℝ) (y : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ,
    (∀ i : Fin 6, HasDerivAt (fun s ↦ x s i)
      ((stateMatrixAc p *ᵥ x t + inputMatrixBc p *ᵥ u t) i) t) ∧
    y t = outputMatrixCc *ᵥ x t

/-- Unfolding lemma for `IsStateSpaceTrajectory`. -/
lemma isStateSpaceTrajectory_def (p : QuadcopterParams)
    (x : ℝ → Fin 6 → ℝ) (u : ℝ → Fin 3 → ℝ) (y : ℝ → Fin 3 → ℝ) :
    IsStateSpaceTrajectory p x u y ↔
      ∀ t : ℝ,
        (∀ i : Fin 6,
          HasDerivAt (fun s ↦ x s i)
            ((stateMatrixAc p *ᵥ x t + inputMatrixBc p *ᵥ u t) i) t) ∧
        y t = outputMatrixCc *ᵥ x t :=
  Iff.rfl

/-- Equivalence between the 6-state LTI state-space trajectory `(x, u, y)` and the decoupled
second-order position dynamics together with the position output relation `y = [px, py, pz]`. -/
theorem isStateSpaceTrajectory_iff_isSecondOrderPositionTrajectory
    (p : QuadcopterParams) (x : ℝ → Fin 6 → ℝ) (u : ℝ → Fin 3 → ℝ)
    (y : ℝ → Fin 3 → ℝ) :
    IsStateSpaceTrajectory p x u y ↔
      IsSecondOrderPositionTrajectory p
        (fun t ↦ x t 0) (fun t ↦ x t 2) (fun t ↦ x t 4)
        (fun t ↦ x t 1) (fun t ↦ x t 3) (fun t ↦ x t 5)
        (fun t ↦ u t 0) (fun t ↦ u t 1) (fun t ↦ u t 2) ∧
      ∀ t, y t 0 = x t 0 ∧ y t 1 = x t 2 ∧ y t 2 = x t 4 := by
  simp only [IsStateSpaceTrajectory, IsSecondOrderPositionTrajectory,
    stateMatrixAc_mulVec, inputMatrixBc_mulVec, outputMatrixCc_mulVec, Pi.add_apply]
  constructor
  · intro h
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have h0 := (h t).1 0
      have h1 := (h t).1 1
      have h2 := (h t).1 2
      have h3 := (h t).1 3
      have h4 := (h t).1 4
      have h5 := (h t).1 5
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        add_zero] at h0 h1 h2 h3 h4 h5
      exact ⟨h0, h1, h2, h3, h4, h5⟩
    · have hy := (h t).2
      refine ⟨?_, ?_, ?_⟩
      · simpa using congrArg (fun v : Fin 3 → ℝ ↦ v 0) hy
      · simpa using congrArg (fun v : Fin 3 → ℝ ↦ v 1) hy
      · simpa using congrArg (fun v : Fin 3 → ℝ ↦ v 2) hy
  · rintro ⟨htraj, hy⟩ t
    refine ⟨fun i ↦ ?_, ?_⟩
    · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := htraj t
      fin_cases i
      · simpa using h0
      · simpa using h1
      · simpa using h2
      · simpa using h3
      · simpa using h4
      · simpa using h5
    · ext i
      obtain ⟨hy0, hy1, hy2⟩ := hy t
      fin_cases i
      · simpa using hy0
      · simpa using hy1
      · simpa using hy2

/-- Companion equivalence packing scalar second-order position, velocity, and input trajectories
into the 6-state LTI tuple `(x, u, y)`. -/
theorem isSecondOrderPositionTrajectory_iff_isStateSpaceTrajectory
    (p : QuadcopterParams) (px py pz vx vy vz ux uy uz : ℝ → ℝ) :
    IsSecondOrderPositionTrajectory p px py pz vx vy vz ux uy uz ↔
      IsStateSpaceTrajectory p
        (fun t ↦ ![px t, vx t, py t, vy t, pz t, vz t])
        (fun t ↦ ![ux t, uy t, uz t])
        (fun t ↦ ![px t, py t, pz t]) := by
  rw [isStateSpaceTrajectory_iff_isSecondOrderPositionTrajectory]
  simp

/-! ### Nominal PD Controller and Closed-Loop Tracking Error Dynamics -/

/-- Proportional and derivative gains $(k_p^x, k_p^y, k_p^z, k_p^\psi, k_d^x, k_d^y, k_d^z,
k_d^\psi) \in \mathbb{R}^8$ for the nominal quadcopter PD controller. -/
@[ext]
structure PDGains where
  /-- Proportional gain for X position tracking. -/
  kpx : ℝ
  /-- Proportional gain for Y position tracking. -/
  kpy : ℝ
  /-- Proportional gain for Z position tracking. -/
  kpz : ℝ
  /-- Proportional gain for yaw angle regulation. -/
  kpψ : ℝ
  /-- Derivative gain for X velocity tracking. -/
  kdx : ℝ
  /-- Derivative gain for Y velocity tracking. -/
  kdy : ℝ
  /-- Derivative gain for Z velocity tracking. -/
  kdz : ℝ
  /-- Derivative gain for yaw rate regulation. -/
  kdψ : ℝ

/-- Nominal PD controller gains used for closed-loop identification of the Parrot Bebop 2. -/
def bebop2PDGains : PDGains where
  kpx := 0.050
  kpy := 0.050
  kpz := 1.700
  kpψ := 1.000
  kdx := 0.065
  kdy := 0.065
  kdz := 0.200
  kdψ := 0.800

/-- All proportional and derivative gains of `bebop2PDGains` are strictly positive. -/
lemma bebop2PDGains_pos :
    0 < bebop2PDGains.kpx ∧ 0 < bebop2PDGains.kpy ∧
    0 < bebop2PDGains.kpz ∧ 0 < bebop2PDGains.kpψ ∧
    0 < bebop2PDGains.kdx ∧ 0 < bebop2PDGains.kdy ∧
    0 < bebop2PDGains.kdz ∧ 0 < bebop2PDGains.kdψ := by
  simp only [bebop2PDGains]
  norm_num

/-- Nominal PD position control law computing $u = [u_x, u_y, u_z]^\top$ from current position
and velocity and desired position and velocity references. -/
def pdPositionControl (g : PDGains) (pos vel posRef velRef : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-g.kpx * (pos 0 - posRef 0) - g.kdx * (vel 0 - velRef 0),
    -g.kpy * (pos 1 - posRef 1) - g.kdy * (vel 1 - velRef 1),
    -g.kpz * (pos 2 - posRef 2) - g.kdz * (vel 2 - velRef 2)]

/-- Unfolding lemma for `pdPositionControl`. -/
lemma pdPositionControl_def (g : PDGains) (pos vel posRef velRef : Fin 3 → ℝ) :
    pdPositionControl g pos vel posRef velRef =
      ![-g.kpx * (pos 0 - posRef 0) - g.kdx * (vel 0 - velRef 0),
        -g.kpy * (pos 1 - posRef 1) - g.kdy * (vel 1 - velRef 1),
        -g.kpz * (pos 2 - posRef 2) - g.kdz * (vel 2 - velRef 2)] :=
  rfl

/-- X-channel component of `pdPositionControl`. -/
@[simp]
lemma pdPositionControl_zero (g : PDGains) (pos vel posRef velRef : Fin 3 → ℝ) :
    pdPositionControl g pos vel posRef velRef 0 =
      -g.kpx * (pos 0 - posRef 0) - g.kdx * (vel 0 - velRef 0) :=
  rfl

/-- Y-channel component of `pdPositionControl`. -/
@[simp]
lemma pdPositionControl_one (g : PDGains) (pos vel posRef velRef : Fin 3 → ℝ) :
    pdPositionControl g pos vel posRef velRef 1 =
      -g.kpy * (pos 1 - posRef 1) - g.kdy * (vel 1 - velRef 1) :=
  rfl

/-- Z-channel component of `pdPositionControl`. -/
@[simp]
lemma pdPositionControl_two (g : PDGains) (pos vel posRef velRef : Fin 3 → ℝ) :
    pdPositionControl g pos vel posRef velRef 2 =
      -g.kpz * (pos 2 - posRef 2) - g.kdz * (vel 2 - velRef 2) :=
  rfl

/-- Nominal PD yaw control law $u_\psi = -k_p^\psi (\psi - \psi^d) - k_d^\psi (\dot{\psi} -
\dot{\psi}^d)$. -/
def pdYawControl (g : PDGains) (ψ ψdot ψd ψdotd : ℝ) : ℝ :=
  -g.kpψ * (ψ - ψd) - g.kdψ * (ψdot - ψdotd)

/-- Unfolding lemma for `pdYawControl`. -/
lemma pdYawControl_def (g : PDGains) (ψ ψdot ψd ψdotd : ℝ) :
    pdYawControl g ψ ψdot ψd ψdotd = -g.kpψ * (ψ - ψd) - g.kdψ * (ψdot - ψdotd) :=
  rfl

/-- Yaw regulation law when the desired yaw angle and rate are zero ($\psi^d = \dot{\psi}^d = 0$).
-/
@[simp]
lemma pdYawControl_zero_ref (g : PDGains) (ψ ψdot : ℝ) :
    pdYawControl g ψ ψdot 0 0 = -g.kpψ * ψ - g.kdψ * ψdot := by
  simp [pdYawControl]

private lemma closedLoopPD_axis_ode {α β kp kd : ℝ}
    {q v qd vd ad u : ℝ → ℝ} {t : ℝ}
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (-α * v t + β * u t) t)
    (hqd : HasDerivAt qd (vd t) t)
    (hvd : HasDerivAt vd (ad t) t)
    (hu : u t = -kp * (q t - qd t) - kd * (v t - vd t)) :
    HasDerivAt (fun s ↦ q s - qd s) (v t - vd t) t ∧
    HasDerivAt (fun s ↦ v s - vd s)
      (-(α + β * kd) * (v t - vd t) - β * kp * (q t - qd t) - (α * vd t + ad t)) t := by
  refine ⟨hq.sub hqd, ?_⟩
  have hsub : HasDerivAt (fun s ↦ v s - vd s) (-α * v t + β * u t - ad t) t := by
    convert hv.sub hvd using 1
  have halg : -α * v t + β * u t - ad t =
      -(α + β * kd) * (v t - vd t) - β * kp * (q t - qd t) - (α * vd t + ad t) := by
    rw [hu]
    ring
  rw [halg] at hsub
  exact hsub

/-- Closed-loop second-order tracking error ODE along all three translational axes when the
decoupled quadcopter position model is driven by `pdPositionControl` along a twice-differentiable
reference trajectory $(p_x^d, p_y^d, p_z^d)$ with velocities $(v_x^d, v_y^d, v_z^d)$ and
accelerations $(a_x^d, a_y^d, a_z^d)$. -/
theorem closedLoopPD_trackingError_ode (p : QuadcopterParams) (g : PDGains)
    (px py pz vx vy vz ux uy uz pxd pyd pzd vxd vyd vzd axd ayd azd : ℝ → ℝ)
    (htraj : IsSecondOrderPositionTrajectory p px py pz vx vy vz ux uy uz)
    (hctrl : ∀ t, ![ux t, uy t, uz t] =
      pdPositionControl g ![px t, py t, pz t] ![vx t, vy t, vz t]
        ![pxd t, pyd t, pzd t] ![vxd t, vyd t, vzd t])
    (href : ∀ t,
      HasDerivAt pxd (vxd t) t ∧ HasDerivAt vxd (axd t) t ∧
      HasDerivAt pyd (vyd t) t ∧ HasDerivAt vyd (ayd t) t ∧
      HasDerivAt pzd (vzd t) t ∧ HasDerivAt vzd (azd t) t) :
    ∀ t : ℝ,
      HasDerivAt (fun s ↦ px s - pxd s) (vx t - vxd t) t ∧
      HasDerivAt (fun s ↦ vx s - vxd s)
        (-(p.αx + p.βx * g.kdx) * (vx t - vxd t) - p.βx * g.kpx * (px t - pxd t) -
          (p.αx * vxd t + axd t)) t ∧
      HasDerivAt (fun s ↦ py s - pyd s) (vy t - vyd t) t ∧
      HasDerivAt (fun s ↦ vy s - vyd s)
        (-(p.αy + p.βy * g.kdy) * (vy t - vyd t) - p.βy * g.kpy * (py t - pyd t) -
          (p.αy * vyd t + ayd t)) t ∧
      HasDerivAt (fun s ↦ pz s - pzd s) (vz t - vzd t) t ∧
      HasDerivAt (fun s ↦ vz s - vzd s)
        (-(p.αz + p.βz * g.kdz) * (vz t - vzd t) - p.βz * g.kpz * (pz t - pzd t) -
          (p.αz * vzd t + azd t)) t := by
  intro t
  obtain ⟨hpx, hvx, hpy, hvy, hpz, hvz⟩ := htraj t
  obtain ⟨hpxd, hvxd, hpyd, hvyd, hpzd, hvzd⟩ := href t
  have hux : ux t = -g.kpx * (px t - pxd t) - g.kdx * (vx t - vxd t) := by
    simpa using congrArg (fun v : Fin 3 → ℝ ↦ v 0) (hctrl t)
  have huy : uy t = -g.kpy * (py t - pyd t) - g.kdy * (vy t - vyd t) := by
    simpa using congrArg (fun v : Fin 3 → ℝ ↦ v 1) (hctrl t)
  have huz : uz t = -g.kpz * (pz t - pzd t) - g.kdz * (vz t - vzd t) := by
    simpa using congrArg (fun v : Fin 3 → ℝ ↦ v 2) (hctrl t)
  obtain ⟨hex, hevx⟩ := closedLoopPD_axis_ode hpx hvx hpxd hvxd hux
  obtain ⟨hey, hevy⟩ := closedLoopPD_axis_ode hpy hvy hpyd hvyd huy
  obtain ⟨hez, hevz⟩ := closedLoopPD_axis_ode hpz hvz hpzd hvzd huz
  exact ⟨hex, hevx, hey, hevy, hez, hevz⟩

/-- Homogeneous second-order closed-loop tracking error ODE for a constant desired setpoint
$(P_x^d, P_y^d, P_z^d) \in \mathbb{R}^3$:
$\ddot{e}_i + (\alpha_i + \beta_i k_d^i) \dot{e}_i + \beta_i k_p^i e_i = 0$ for $i \in \{x, y, z\}$.
-/
theorem closedLoopPD_constantSetpoint_ode (p : QuadcopterParams) (g : PDGains)
    (px py pz vx vy vz ux uy uz : ℝ → ℝ) (pxd pyd pzd : ℝ)
    (htraj : IsSecondOrderPositionTrajectory p px py pz vx vy vz ux uy uz)
    (hctrl : ∀ t, ![ux t, uy t, uz t] =
      pdPositionControl g ![px t, py t, pz t] ![vx t, vy t, vz t]
        ![pxd, pyd, pzd] ![0, 0, 0]) :
    ∀ t : ℝ,
      deriv (deriv (fun s ↦ px s - pxd)) t +
        (p.αx + p.βx * g.kdx) * deriv (fun s ↦ px s - pxd) t +
        (p.βx * g.kpx) * (px t - pxd) = 0 ∧
      deriv (deriv (fun s ↦ py s - pyd)) t +
        (p.αy + p.βy * g.kdy) * deriv (fun s ↦ py s - pyd) t +
        (p.βy * g.kpy) * (py t - pyd) = 0 ∧
      deriv (deriv (fun s ↦ pz s - pzd)) t +
        (p.αz + p.βz * g.kdz) * deriv (fun s ↦ pz s - pzd) t +
        (p.βz * g.kpz) * (pz t - pzd) = 0 := by
  have hode := closedLoopPD_trackingError_ode p g px py pz vx vy vz ux uy uz
    (fun _ ↦ pxd) (fun _ ↦ pyd) (fun _ ↦ pzd)
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    htraj hctrl (fun _ ↦ ⟨hasDerivAt_const _ pxd, hasDerivAt_const _ 0,
      hasDerivAt_const _ pyd, hasDerivAt_const _ 0,
      hasDerivAt_const _ pzd, hasDerivAt_const _ 0⟩)
  have hdx : deriv (fun s ↦ px s - pxd) = vx := by
    ext s
    simpa using (hode s).1.deriv
  have hdy : deriv (fun s ↦ py s - pyd) = vy := by
    ext s
    simpa using (hode s).2.2.1.deriv
  have hdz : deriv (fun s ↦ pz s - pzd) = vz := by
    ext s
    simpa using (hode s).2.2.2.2.1.deriv
  intro t
  obtain ⟨hex, hevx, hey, hevy, hez, hevz⟩ := hode t
  simp only [sub_zero, mul_zero, add_zero] at hex hevx hey hevy hez hevz
  rw [hdx, hdy, hdz, hevx.deriv, hevy.deriv, hevz.deriv]
  refine ⟨by ring, by ring, by ring⟩

/-! ### Identification Reference Trajectory and Admissible Input Set -/

/-- Multi-sine desired reference trajectory used for closed-loop system identification,
combining sinusoidal components at $0.1$, $0.2$, $0.35$, and $0.5\text{ Hz}$. -/
noncomputable def identificationReference (t : ℝ) : ℝ :=
  (3 * Real.sin (0.2 * Real.pi * t) + 0.6 * Real.sin (0.4 * Real.pi * t) +
    0.1 * Real.sin (0.7 * Real.pi * t) + 0.1 * Real.sin (Real.pi * t)) / 10

/-- Unfolding lemma for `identificationReference`. -/
lemma identificationReference_def (t : ℝ) :
    identificationReference t =
      (3 * Real.sin (0.2 * Real.pi * t) + 0.6 * Real.sin (0.4 * Real.pi * t) +
        0.1 * Real.sin (0.7 * Real.pi * t) + 0.1 * Real.sin (Real.pi * t)) / 10 :=
  rfl

/-- At $t = 0$, `identificationReference 0 = 0`. -/
@[simp]
lemma identificationReference_zero : identificationReference 0 = 0 := by
  simp [identificationReference]

/-- The multi-sine identification reference trajectory is $20$-periodic:
`identificationReference (t + 20) = identificationReference t` for all $t \in \mathbb{R}$. -/
theorem identificationReference_periodic (t : ℝ) :
    identificationReference (t + 20) = identificationReference t := by
  have h1 : 0.2 * Real.pi * (t + 20) = 0.2 * Real.pi * t + ↑(2 : ℕ) * (2 * Real.pi) := by
    ring
  have h2 : 0.4 * Real.pi * (t + 20) = 0.4 * Real.pi * t + ↑(4 : ℕ) * (2 * Real.pi) := by
    ring
  have h3 : 0.7 * Real.pi * (t + 20) = 0.7 * Real.pi * t + ↑(7 : ℕ) * (2 * Real.pi) := by
    ring
  have h4 : Real.pi * (t + 20) = Real.pi * t + ↑(10 : ℕ) * (2 * Real.pi) := by
    ring
  rw [identificationReference_def, h1, h2, h3, h4,
    Real.sin_periodic.nat_mul 2, Real.sin_periodic.nat_mul 4,
    Real.sin_periodic.nat_mul 7, Real.sin_periodic.nat_mul 10]
  rfl

/-- Uniform amplitude bound `|identificationReference t| ≤ 0.38` for all $t \in \mathbb{R}$. -/
lemma abs_identificationReference_le (t : ℝ) : |identificationReference t| ≤ 0.38 := by
  rw [identificationReference, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  have s1 := Real.abs_sin_le_one (0.2 * Real.pi * t)
  have s2 := Real.abs_sin_le_one (0.4 * Real.pi * t)
  have s3 := Real.abs_sin_le_one (0.7 * Real.pi * t)
  have s4 := Real.abs_sin_le_one (Real.pi * t)
  have htri : |3 * Real.sin (0.2 * Real.pi * t) + 0.6 * Real.sin (0.4 * Real.pi * t) +
      0.1 * Real.sin (0.7 * Real.pi * t) + 0.1 * Real.sin (Real.pi * t)| ≤ 3.8 := by
    calc |3 * Real.sin (0.2 * Real.pi * t) + 0.6 * Real.sin (0.4 * Real.pi * t) +
          0.1 * Real.sin (0.7 * Real.pi * t) + 0.1 * Real.sin (Real.pi * t)|
        ≤ |3 * Real.sin (0.2 * Real.pi * t) + 0.6 * Real.sin (0.4 * Real.pi * t) +
            0.1 * Real.sin (0.7 * Real.pi * t)| + |0.1 * Real.sin (Real.pi * t)| :=
          abs_add_le _ _
      _ ≤ (|3 * Real.sin (0.2 * Real.pi * t) + 0.6 * Real.sin (0.4 * Real.pi * t)| +
            |0.1 * Real.sin (0.7 * Real.pi * t)|) + |0.1 * Real.sin (Real.pi * t)| := by
          gcongr
          exact abs_add_le _ _
      _ ≤ ((|3 * Real.sin (0.2 * Real.pi * t)| + |0.6 * Real.sin (0.4 * Real.pi * t)|) +
            |0.1 * Real.sin (0.7 * Real.pi * t)|) + |0.1 * Real.sin (Real.pi * t)| := by
          gcongr
          exact abs_add_le _ _
      _ = 3 * |Real.sin (0.2 * Real.pi * t)| + 0.6 * |Real.sin (0.4 * Real.pi * t)| +
            0.1 * |Real.sin (0.7 * Real.pi * t)| + 0.1 * |Real.sin (Real.pi * t)| := by
          simp only [abs_mul]
          norm_num
      _ ≤ 3 * 1 + 0.6 * 1 + 0.1 * 1 + 0.1 * 1 := by gcongr
      _ = 3.8 := by norm_num
  linarith

/-- Admissible control input set $\mathcal{U} = \{u \in \mathbb{R}^3 \mid |u_x| \le 0.06,\,
|u_y| \le 0.06,\, |u_z| \le 0.6\}$ enforcing linear operating-region saturation bounds on pitch,
roll, and vertical velocity commands. -/
def quadcopterInputSet : Set (Fin 3 → ℝ) :=
  {u | |u 0| ≤ 0.06 ∧ |u 1| ≤ 0.06 ∧ |u 2| ≤ 0.6}

/-- Membership characterization for `quadcopterInputSet`. -/
@[simp]
lemma mem_quadcopterInputSet_iff (u : Fin 3 → ℝ) :
    u ∈ quadcopterInputSet ↔ |u 0| ≤ 0.06 ∧ |u 1| ≤ 0.06 ∧ |u 2| ≤ 0.6 :=
  Iff.rfl

/-- Representation of `quadcopterInputSet` as a product of closed intervals on `Fin 3 → ℝ`. -/
lemma quadcopterInputSet_eq_pi :
    quadcopterInputSet =
      Set.univ.pi ![Set.Icc (-0.06 : ℝ) 0.06, Set.Icc (-0.06 : ℝ) 0.06,
        Set.Icc (-0.6 : ℝ) 0.6] := by
  ext u
  simp [quadcopterInputSet, Fin.forall_fin_succ, abs_le]

/-- The zero control input belongs to `quadcopterInputSet`. -/
theorem zero_mem_quadcopterInputSet : (0 : Fin 3 → ℝ) ∈ quadcopterInputSet := by
  simp only [mem_quadcopterInputSet_iff, Pi.zero_apply, abs_zero]
  norm_num

/-- The admissible control input set `quadcopterInputSet` is convex. -/
theorem convex_quadcopterInputSet : Convex ℝ quadcopterInputSet := by
  intro x hx y hy a b ha hb hab
  simp only [mem_quadcopterInputSet_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  refine ⟨?_, ?_, ?_⟩
  · calc |a * x 0 + b * y 0|
        ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 0.06 + b * 0.06 := by gcongr; exacts [hx.1, hy.1]
      _ = (a + b) * 0.06 := by ring
      _ = 0.06 := by rw [hab, one_mul]
  · calc |a * x 1 + b * y 1|
        ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
      _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 0.06 + b * 0.06 := by gcongr; exacts [hx.2.1, hy.2.1]
      _ = (a + b) * 0.06 := by ring
      _ = 0.06 := by rw [hab, one_mul]
  · calc |a * x 2 + b * y 2|
        ≤ |a * x 2| + |b * y 2| := abs_add_le _ _
      _ = a * |x 2| + b * |y 2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 0.6 + b * 0.6 := by gcongr; exacts [hx.2.2, hy.2.2]
      _ = (a + b) * 0.6 := by ring
      _ = 0.6 := by rw [hab, one_mul]

/-- The admissible control input set `quadcopterInputSet` is compact. -/
theorem isCompact_quadcopterInputSet : IsCompact quadcopterInputSet := by
  rw [quadcopterInputSet_eq_pi]
  refine isCompact_univ_pi fun i ↦ ?_
  fin_cases i <;> exact isCompact_Icc

/-- The admissible control input set `quadcopterInputSet` is closed. -/
theorem isClosed_quadcopterInputSet : IsClosed quadcopterInputSet :=
  isCompact_quadcopterInputSet.isClosed

/-- The origin $(0, 0, 0) \in \mathbb{R}^3$ lies in the topological interior of
`quadcopterInputSet`. -/
theorem zero_mem_interior_quadcopterInputSet :
    (0 : Fin 3 → ℝ) ∈ interior quadcopterInputSet := by
  rw [quadcopterInputSet_eq_pi, interior_pi_set Set.finite_univ]
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Pi.zero_apply, Fin.forall_fin_succ,
    Matrix.cons_val_zero, interior_Icc, Set.mem_Ioo, IsEmpty.forall_iff, and_true]
  norm_num

/-! ### Analytical Solutions for Unforced Velocity Decay and Constant-Input Step Response -/

/-- Closed-form position trajectory $p(t) = \frac{\sigma}{\alpha}(1 - e^{-\alpha t})$ for the
second-order axis dynamics $\ddot{p} + \alpha \dot{p} = 0$ with $p(0) = 0$, $\dot{p}(0) = \sigma$,
and zero control input. -/
noncomputable def freeVelocityPosition (α σ t : ℝ) : ℝ :=
  (σ / α) * (1 - Real.exp (-α * t))

/-- Unfolding lemma for `freeVelocityPosition`. -/
lemma freeVelocityPosition_def (α σ t : ℝ) :
    freeVelocityPosition α σ t = (σ / α) * (1 - Real.exp (-α * t)) :=
  rfl

/-- Initial position `freeVelocityPosition α σ 0 = 0`. -/
@[simp]
lemma freeVelocityPosition_zero (α σ : ℝ) : freeVelocityPosition α σ 0 = 0 := by
  simp [freeVelocityPosition]

/-- First derivative of `freeVelocityPosition α σ` at `t` for `α ≠ 0`:
$\frac{d}{dt}\left[\frac{\sigma}{\alpha}(1 - e^{-\alpha t})\right] = \sigma e^{-\alpha t}$. -/
theorem hasDerivAt_freeVelocityPosition {α : ℝ} (hα : α ≠ 0) (σ t : ℝ) :
    HasDerivAt (freeVelocityPosition α σ) (σ * Real.exp (-α * t)) t := by
  have hlin : HasDerivAt (fun s ↦ -α * s) (-α) t := by
    simpa using (hasDerivAt_id t).const_mul (-α)
  have hexp : HasDerivAt (fun s ↦ Real.exp (-α * s)) (Real.exp (-α * t) * (-α)) t :=
    hlin.exp
  have hsub : HasDerivAt (fun s ↦ 1 - Real.exp (-α * s)) (0 - Real.exp (-α * t) * (-α)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hexp
  have hmul : HasDerivAt (fun s ↦ (σ / α) * (1 - Real.exp (-α * s)))
      ((σ / α) * (0 - Real.exp (-α * t) * (-α))) t :=
    hsub.const_mul (σ / α)
  have halg : (σ / α) * (0 - Real.exp (-α * t) * (-α)) = σ * Real.exp (-α * t) := by
    field_simp
    ring
  rw [halg] at hmul
  exact hmul

/-- Velocity function `deriv (freeVelocityPosition α σ)` for `α ≠ 0`. -/
lemma deriv_freeVelocityPosition {α : ℝ} (hα : α ≠ 0) (σ t : ℝ) :
    deriv (freeVelocityPosition α σ) t = σ * Real.exp (-α * t) :=
  (hasDerivAt_freeVelocityPosition hα σ t).deriv

/-- Initial velocity `deriv (freeVelocityPosition α σ) 0 = σ` for `α ≠ 0`. -/
@[simp]
lemma deriv_freeVelocityPosition_zero {α : ℝ} (hα : α ≠ 0) (σ : ℝ) :
    deriv (freeVelocityPosition α σ) 0 = σ := by
  simp [deriv_freeVelocityPosition hα]

/-- Second derivative of `freeVelocityPosition α σ` at `t` for `α ≠ 0`. -/
theorem hasDerivAt_deriv_freeVelocityPosition {α : ℝ} (hα : α ≠ 0) (σ t : ℝ) :
    HasDerivAt (deriv (freeVelocityPosition α σ)) (-α * σ * Real.exp (-α * t)) t := by
  have hfn : deriv (freeVelocityPosition α σ) = fun s ↦ σ * Real.exp (-α * s) := by
    ext s
    exact deriv_freeVelocityPosition hα σ s
  rw [hfn]
  have hlin : HasDerivAt (fun s ↦ -α * s) (-α) t := by
    simpa using (hasDerivAt_id t).const_mul (-α)
  have hexp : HasDerivAt (fun s ↦ Real.exp (-α * s)) (Real.exp (-α * t) * (-α)) t :=
    hlin.exp
  have hmul := hexp.const_mul σ
  have halg : σ * (Real.exp (-α * t) * (-α)) = -α * σ * Real.exp (-α * t) := by ring
  simpa only [halg] using hmul

/-- `freeVelocityPosition α σ` satisfies the unforced damped second-order ODE
$\ddot{p}(t) + \alpha \dot{p}(t) = 0$ for all $t \in \mathbb{R}$ whenever $\alpha \neq 0$. -/
theorem freeVelocityPosition_ode {α : ℝ} (hα : α ≠ 0) (σ t : ℝ) :
    deriv (deriv (freeVelocityPosition α σ)) t + α * deriv (freeVelocityPosition α σ) t = 0 := by
  rw [(hasDerivAt_deriv_freeVelocityPosition hα σ t).deriv, deriv_freeVelocityPosition hα σ t]
  ring

/-- Embedding `freeVelocityPosition` into `IsSecondOrderPositionTrajectory` along the X axis
with zero control input and stationary Y/Z axes. -/
theorem isSecondOrderPositionTrajectory_freeVelocity (p : QuadcopterParams)
    (hαx : p.αx ≠ 0) (σ : ℝ) :
    IsSecondOrderPositionTrajectory p
      (freeVelocityPosition p.αx σ) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun t ↦ σ * Real.exp (-p.αx * t)) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro t
  refine ⟨hasDerivAt_freeVelocityPosition hαx σ t, ?_,
    hasDerivAt_const t 0, ?_, hasDerivAt_const t 0, ?_⟩
  · have hlin : HasDerivAt (fun s ↦ -p.αx * s) (-p.αx) t := by
      simpa using (hasDerivAt_id t).const_mul (-p.αx)
    have hmul := hlin.exp.const_mul σ
    have halg : σ * (Real.exp (-p.αx * t) * (-p.αx)) =
        -p.αx * (σ * Real.exp (-p.αx * t)) + p.βx * 0 := by ring
    simpa only [halg] using hmul
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)

/-- Asymptotic position limit `Tendsto (freeVelocityPosition α σ) atTop (𝓝 (σ / α))` for
`0 < α`. -/
theorem tendsto_freeVelocityPosition_atTop {α : ℝ} (hα : 0 < α) (σ : ℝ) :
    Tendsto (freeVelocityPosition α σ) atTop (𝓝 (σ / α)) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
  have hlim : Tendsto (fun t : ℝ ↦ (σ / α) * (1 - Real.exp (-α * t)))
      atTop (𝓝 ((σ / α) * (1 - 0))) :=
    (tendsto_const_nhds.sub hexp).const_mul (σ / α)
  rw [sub_zero, mul_one] at hlim
  exact hlim

/-- Asymptotic velocity decay `Tendsto (deriv (freeVelocityPosition α σ)) atTop (𝓝 0)` for
`0 < α`. -/
theorem tendsto_deriv_freeVelocityPosition_atTop {α : ℝ} (hα : 0 < α) (σ : ℝ) :
    Tendsto (deriv (freeVelocityPosition α σ)) atTop (𝓝 0) := by
  have hfn : deriv (freeVelocityPosition α σ) = fun t ↦ σ * Real.exp (-α * t) := by
    ext t
    exact deriv_freeVelocityPosition hα.ne' σ t
  rw [hfn]
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
  simpa using hexp.const_mul σ

/-- Closed-form position trajectory
$p(t) = \frac{\beta \sigma}{\alpha} t + \frac{\beta \sigma}{\alpha^2}(e^{-\alpha t} - 1)$
for the second-order axis dynamics $\ddot{p} + \alpha \dot{p} = \beta \sigma$ under constant
input $u(t) = \sigma$ and zero initial state $p(0) = \dot{p}(0) = 0$. -/
noncomputable def stepInputPosition (α β σ t : ℝ) : ℝ :=
  (β * σ / α) * t + (β * σ / α ^ 2) * (Real.exp (-α * t) - 1)

/-- Unfolding lemma for `stepInputPosition`. -/
lemma stepInputPosition_def (α β σ t : ℝ) :
    stepInputPosition α β σ t =
      (β * σ / α) * t + (β * σ / α ^ 2) * (Real.exp (-α * t) - 1) :=
  rfl

/-- Initial position `stepInputPosition α β σ 0 = 0`. -/
@[simp]
lemma stepInputPosition_zero (α β σ : ℝ) : stepInputPosition α β σ 0 = 0 := by
  simp [stepInputPosition]

/-- First derivative (velocity) of `stepInputPosition α β σ` at `t` for `α ≠ 0`:
$\dot{p}(t) = \frac{\beta \sigma}{\alpha}(1 - e^{-\alpha t})$. -/
theorem hasDerivAt_stepInputPosition {α : ℝ} (hα : α ≠ 0) (β σ t : ℝ) :
    HasDerivAt (stepInputPosition α β σ) ((β * σ / α) * (1 - Real.exp (-α * t))) t := by
  have h1 : HasDerivAt (fun s ↦ (β * σ / α) * s) (β * σ / α) t := by
    simpa using (hasDerivAt_id t).const_mul (β * σ / α)
  have hlin : HasDerivAt (fun s ↦ -α * s) (-α) t := by
    simpa using (hasDerivAt_id t).const_mul (-α)
  have hsub : HasDerivAt (fun s ↦ Real.exp (-α * s) - 1) (Real.exp (-α * t) * (-α)) t := by
    simpa using hlin.exp.sub_const (1 : ℝ)
  have h2 : HasDerivAt (fun s ↦ (β * σ / α ^ 2) * (Real.exp (-α * s) - 1))
      ((β * σ / α ^ 2) * (Real.exp (-α * t) * (-α))) t :=
    hsub.const_mul (β * σ / α ^ 2)
  have hsum : HasDerivAt (stepInputPosition α β σ)
      (β * σ / α + (β * σ / α ^ 2) * (Real.exp (-α * t) * (-α))) t := by
    convert h1.add h2 using 1
    funext s
    rfl
  have halg : β * σ / α + (β * σ / α ^ 2) * (Real.exp (-α * t) * (-α)) =
      (β * σ / α) * (1 - Real.exp (-α * t)) := by
    field_simp
    ring
  rw [halg] at hsum
  exact hsum

/-- Velocity function `deriv (stepInputPosition α β σ)` for `α ≠ 0`. -/
lemma deriv_stepInputPosition {α : ℝ} (hα : α ≠ 0) (β σ t : ℝ) :
    deriv (stepInputPosition α β σ) t = (β * σ / α) * (1 - Real.exp (-α * t)) :=
  (hasDerivAt_stepInputPosition hα β σ t).deriv

/-- Initial velocity `deriv (stepInputPosition α β σ) 0 = 0` for `α ≠ 0`. -/
@[simp]
lemma deriv_stepInputPosition_zero {α : ℝ} (hα : α ≠ 0) (β σ : ℝ) :
    deriv (stepInputPosition α β σ) 0 = 0 := by
  simp [deriv_stepInputPosition hα]

/-- Second derivative (acceleration) of `stepInputPosition α β σ` at `t` for `α ≠ 0`:
$\ddot{p}(t) = \beta \sigma e^{-\alpha t}$. -/
theorem hasDerivAt_deriv_stepInputPosition {α : ℝ} (hα : α ≠ 0) (β σ t : ℝ) :
    HasDerivAt (deriv (stepInputPosition α β σ)) (β * σ * Real.exp (-α * t)) t := by
  have hfn : deriv (stepInputPosition α β σ) =
      fun s ↦ (β * σ / α) * (1 - Real.exp (-α * s)) := by
    ext s
    exact deriv_stepInputPosition hα β σ s
  rw [hfn]
  have hlin : HasDerivAt (fun s ↦ -α * s) (-α) t := by
    simpa using (hasDerivAt_id t).const_mul (-α)
  have hsub : HasDerivAt (fun s ↦ 1 - Real.exp (-α * s)) (0 - Real.exp (-α * t) * (-α)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hlin.exp
  have hmul := hsub.const_mul (β * σ / α)
  have halg : (β * σ / α) * (0 - Real.exp (-α * t) * (-α)) = β * σ * Real.exp (-α * t) := by
    field_simp
    ring
  simpa only [halg] using hmul

/-- `stepInputPosition α β σ` satisfies the constant-input second-order ODE
$\ddot{p}(t) + \alpha \dot{p}(t) = \beta \sigma$ for all $t \in \mathbb{R}$ whenever
$\alpha \neq 0$. -/
theorem stepInputPosition_ode {α : ℝ} (hα : α ≠ 0) (β σ t : ℝ) :
    deriv (deriv (stepInputPosition α β σ)) t + α * deriv (stepInputPosition α β σ) t =
      β * σ := by
  rw [(hasDerivAt_deriv_stepInputPosition hα β σ t).deriv, deriv_stepInputPosition hα β σ t]
  field_simp
  ring

/-- Embedding `stepInputPosition` into `IsSecondOrderPositionTrajectory` along the X axis
with constant input $u_x(t) = \sigma$ and stationary Y/Z axes. -/
theorem isSecondOrderPositionTrajectory_stepInput (p : QuadcopterParams)
    (hαx : p.αx ≠ 0) (σ : ℝ) :
    IsSecondOrderPositionTrajectory p
      (stepInputPosition p.αx p.βx σ) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun t ↦ (p.βx * σ / p.αx) * (1 - Real.exp (-p.αx * t))) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ σ) (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro t
  refine ⟨hasDerivAt_stepInputPosition hαx p.βx σ t, ?_,
    hasDerivAt_const t 0, ?_, hasDerivAt_const t 0, ?_⟩
  · have hlin : HasDerivAt (fun s ↦ -p.αx * s) (-p.αx) t := by
      simpa using (hasDerivAt_id t).const_mul (-p.αx)
    have hsub : HasDerivAt (fun s ↦ 1 - Real.exp (-p.αx * s))
        (0 - Real.exp (-p.αx * t) * (-p.αx)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub hlin.exp
    have hmul := hsub.const_mul (p.βx * σ / p.αx)
    have halg : (p.βx * σ / p.αx) * (0 - Real.exp (-p.αx * t) * (-p.αx)) =
        -p.αx * ((p.βx * σ / p.αx) * (1 - Real.exp (-p.αx * t))) + p.βx * σ := by
      field_simp
      ring
    simpa only [halg] using hmul
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)

/-- Steady-state velocity limit
`Tendsto (deriv (stepInputPosition α β σ)) atTop (𝓝 (β * σ / α))` for `0 < α`. -/
theorem tendsto_deriv_stepInputPosition_atTop {α : ℝ} (hα : 0 < α) (β σ : ℝ) :
    Tendsto (deriv (stepInputPosition α β σ)) atTop (𝓝 (β * σ / α)) := by
  have hfn : deriv (stepInputPosition α β σ) =
      fun t ↦ (β * σ / α) * (1 - Real.exp (-α * t)) := by
    ext t
    exact deriv_stepInputPosition hα.ne' β σ t
  rw [hfn]
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
  have hlim : Tendsto (fun t : ℝ ↦ (β * σ / α) * (1 - Real.exp (-α * t)))
      atTop (𝓝 ((β * σ / α) * (1 - 0))) :=
    (tendsto_const_nhds.sub hexp).const_mul (β * σ / α)
  simpa using hlim

/-- Counterexample witnessing the missing $\beta_x$ factor in the unscaled step-response
expression `stepInputPosition bebop2Params.αx 1 σ` on `bebop2Params`: it satisfies
$\ddot{p}_x + \alpha_x \dot{p}_x = \sigma \neq \beta_x \sigma$ for nonzero constant input
$\sigma = 0.05$. -/
lemma bebop2_unscaled_stepInputPosition_ne :
    deriv (deriv (stepInputPosition bebop2Params.αx 1 0.05)) 0 +
      bebop2Params.αx * deriv (stepInputPosition bebop2Params.αx 1 0.05) 0 ≠
      bebop2Params.βx * 0.05 := by
  have hα : bebop2Params.αx ≠ 0 := bebop2Params_α_pos.1.ne'
  rw [stepInputPosition_ode hα 1 0.05 0]
  simp only [bebop2Params]
  norm_num

end Papers.arxiv_2404_07267
