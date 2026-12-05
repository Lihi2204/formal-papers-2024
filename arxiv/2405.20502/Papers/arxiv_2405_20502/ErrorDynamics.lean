module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Haocheng Chang, Jun Liu,
   "Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees",
   arXiv:2405.20502 (v1), https://arxiv.org/abs/2405.20502. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20502.PositiveDefinite
public import Papers.arxiv_2405_20502.SpecialOrthogonal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Quadrotor Dynamics, Reach-Avoid Goal, and Geometric Error Dynamics

This module formalizes the open-loop quadrotor equations of motion (Section III), the reach-avoid
trajectory goal (Section IV), the geometric tracking errors, control laws, and desired attitude
frame (Section V), and the closed-loop error evolution equations and geometric norm bounds of
Section VI (Proposition 1 and Lemmas 7–10, together with their Appendix proofs) of Mohamed Serry,
Haocheng Chang, and Jun Liu, *"Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal
Safety Guarantees"*, arXiv:2405.20502v1, under standard Lean axioms.

## Main declarations

- **Standard basis and open-loop quadrotor ODE**: `e1Vec`, `e2Vec`, `e3Vec`, `quadrotorODE`.
- **Reach-avoid specification**: `reachAvoidGoal`.
- **Geometric tracking errors, control laws, and desired attitude**: `posError`, `velError`,
  `rotError`, `angVelError`, `configError`, `desiredForce`, `thrustControl`, `torqueControl`,
  `desiredAxis1`, `desiredAxis2`, `desiredAxis3`, `desiredAttitude`, `forceWellDefined`,
  `desiredAttitude_mem_specialOrthogonalGroup`.
- **Closed-loop error evolution**: `attitudeJacobian`, `thrustMismatch`,
  `thrustControl_smul_sub_eq_thrustMismatch`, `hasDerivWithinAt_posError`,
  `hasDerivWithinAt_velError`, `hasDerivWithinAt_configError`, `hasDerivWithinAt_rotError`,
  `hasDerivWithinAt_angVelError`, `errorDynamics_evolution`.
- **Geometric and force bounds**: `euclideanNorm_desiredForce_le`,
  `l2_opNorm_attitudeJacobian_le_one`, `configError_nonneg_and_le_two`,
  `euclideanNorm_rotError_sq_eq_configError`, `half_euclideanNorm_rotError_sq_le_configError`,
  `configError_le_div_two_sub_mul_rotError_sq`, `rotError_sq_and_configError_bounds`,
  `euclideanNorm_proj_bodyAxis3_sub_le`, `euclideanNorm_proj_desiredAxis3_sub_le`,
  `euclideanNorm_thrustMismatch_le`.

## Source correspondence

- Section III (lines 360–375): standard inertial basis and quadrotor ODE `\label{eq:pdot}`–
  `\label{eq:wdot}`.
- Section IV (lines 377–390): reach-avoid trajectory constraints `\label{eq:ReachAVoidProblem}`.
- Section V (lines 408–468): tracking errors `\label{eqn:ep}`–`\label{eq:Psi}`, geometric thrust
  and torque control laws `\label{eqn:f}`–`\label{eqn:M}`, desired attitude frame `\label{eq:Rd}`–
  `\label{eq:bd1bd2bd3}`, and well-definedness condition `\label{eq:Well-DefinednessRequirement}`.
- Section VI (lines 471–539) and Appendix (lines 1384–1546): Proposition 1
  `\label{Prop:ErrorDynamics}` and Lemmas 7–10.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_20502

open Matrix Set
open scoped Matrix Matrix.Norms.L2Operator

public section

/-! ### 1. Standard Basis and Open-Loop Quadrotor ODE (Section III) -/

/-- First standard inertial basis vector $e_1 = (1, 0, 0)^\intercal \in \mathbb{R}^3$. -/
def e1Vec : Fin 3 → ℝ := ![1, 0, 0]
theorem e1Vec_def : e1Vec = ![1, 0, 0] := by rfl
@[simp, grind =] theorem e1Vec_zero : e1Vec 0 = 1 := by rfl
@[simp, grind =] theorem e1Vec_one : e1Vec 1 = 0 := by rfl
@[simp, grind =] theorem e1Vec_two : e1Vec 2 = 0 := by rfl

@[simp] theorem euclideanNorm_e1Vec : euclideanNorm e1Vec = 1 := by
  rw [euclideanNorm_eq_sqrt_dotProduct]; simp [dotProduct, Fin.sum_univ_three]

/-- Second standard inertial basis vector $e_2 = (0, 1, 0)^\intercal \in \mathbb{R}^3$. -/
def e2Vec : Fin 3 → ℝ := ![0, 1, 0]
theorem e2Vec_def : e2Vec = ![0, 1, 0] := by rfl
@[simp, grind =] theorem e2Vec_zero : e2Vec 0 = 0 := by rfl
@[simp, grind =] theorem e2Vec_one : e2Vec 1 = 1 := by rfl
@[simp, grind =] theorem e2Vec_two : e2Vec 2 = 0 := by rfl

@[simp] theorem euclideanNorm_e2Vec : euclideanNorm e2Vec = 1 := by
  rw [euclideanNorm_eq_sqrt_dotProduct]; simp [dotProduct, Fin.sum_univ_three]

/-- Upward inertial basis vector $e_3 = (0, 0, 1)^\intercal \in \mathbb{R}^3$. -/
def e3Vec : Fin 3 → ℝ := ![0, 0, 1]
theorem e3Vec_def : e3Vec = ![0, 0, 1] := by rfl
@[simp, grind =] theorem e3Vec_zero : e3Vec 0 = 0 := by rfl
@[simp, grind =] theorem e3Vec_one : e3Vec 1 = 0 := by rfl
@[simp, grind =] theorem e3Vec_two : e3Vec 2 = 1 := by rfl

@[simp] theorem euclideanNorm_e3Vec : euclideanNorm e3Vec = 1 := by
  rw [euclideanNorm_eq_sqrt_dotProduct]; simp [dotProduct, Fin.sum_univ_three]

/-- Open-loop quadrotor rigid-body equations of motion on a time interval $I \subseteq \mathbb{R}$
with mass $m$, gravitational acceleration $g$, inertia matrix $J$, position $p$, velocity $v$,
attitude $R \in \mathrm{SO}(3)$, body angular velocity $\omega$, total thrust $f$, and torque
$\tau$. -/
def quadrotorODE (m g : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) (I : Set ℝ)
    (p v : ℝ → Fin 3 → ℝ) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ω : ℝ → Fin 3 → ℝ)
    (f : ℝ → ℝ) (τ : ℝ → Fin 3 → ℝ) : Prop :=
  (∀ t ∈ I, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
    (∀ t ∈ I, HasDerivWithinAt p (v t) I t) ∧
    (∀ t ∈ I, HasDerivWithinAt v (-(g • e3Vec) + (m⁻¹ * f t) • (R t *ᵥ e3Vec)) I t) ∧
    (∀ t ∈ I, ∀ i j, HasDerivWithinAt (fun s ↦ R s i j) ((R t * hatMap (ω t)) i j) I t) ∧
    (∀ t ∈ I, HasDerivWithinAt ω (J⁻¹ *ᵥ (-(ω t ⨯₃ (J *ᵥ ω t)) + τ t)) I t)

theorem quadrotorODE_def (m g : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) (I : Set ℝ)
    (p v : ℝ → Fin 3 → ℝ) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ω : ℝ → Fin 3 → ℝ)
    (f : ℝ → ℝ) (τ : ℝ → Fin 3 → ℝ) :
    quadrotorODE m g J I p v R ω f τ =
      ((∀ t ∈ I, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
        (∀ t ∈ I, HasDerivWithinAt p (v t) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt v (-(g • e3Vec) + (m⁻¹ * f t) • (R t *ᵥ e3Vec)) I t) ∧
        (∀ t ∈ I, ∀ i j, HasDerivWithinAt (fun s ↦ R s i j) ((R t * hatMap (ω t)) i j) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt ω (J⁻¹ *ᵥ (-(ω t ⨯₃ (J *ᵥ ω t)) + τ t)) I t)) := by rfl

@[simp, grind =] theorem quadrotorODE_iff {m g : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ} {I : Set ℝ}
    {p v : ℝ → Fin 3 → ℝ} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω : ℝ → Fin 3 → ℝ}
    {f : ℝ → ℝ} {τ : ℝ → Fin 3 → ℝ} :
    quadrotorODE m g J I p v R ω f τ ↔
      (∀ t ∈ I, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
        (∀ t ∈ I, HasDerivWithinAt p (v t) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt v (-(g • e3Vec) + (m⁻¹ * f t) • (R t *ᵥ e3Vec)) I t) ∧
        (∀ t ∈ I, ∀ i j, HasDerivWithinAt (fun s ↦ R s i j) ((R t * hatMap (ω t)) i j) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt ω (J⁻¹ *ᵥ (-(ω t ⨯₃ (J *ᵥ ω t)) + τ t)) I t) := Iff.rfl

/-! ### 2. Reach-Avoid Trajectory Goal (Section IV) -/

/-- Reach-avoid safety, velocity, thrust, and terminal target satisfaction over $[0, T]$:
$p(t) \in \mathcal{X}_{\mathrm{o}} \setminus \mathcal{X}_{\mathrm{u}}$, $|v(t)| \le v_{\max}$,
$|f(t)| \le f_{\max}$ for all $t \in [0, T]$, and $p(T) \in \mathcal{X}_{\mathrm{t}}$. -/
def reachAvoidGoal (Xo Xu Xt : Set (Fin 3 → ℝ)) (vMax : Fin 3 → ℝ) (fMax T : ℝ)
    (p v : ℝ → Fin 3 → ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, p t ∈ Xo \ Xu) ∧
    (∀ t ∈ Set.Icc 0 T, vecAbs (v t) ≤ vMax) ∧
    (∀ t ∈ Set.Icc 0 T, |f t| ≤ fMax) ∧
    p T ∈ Xt

theorem reachAvoidGoal_def (Xo Xu Xt : Set (Fin 3 → ℝ)) (vMax : Fin 3 → ℝ) (fMax T : ℝ)
    (p v : ℝ → Fin 3 → ℝ) (f : ℝ → ℝ) :
    reachAvoidGoal Xo Xu Xt vMax fMax T p v f =
      ((∀ t ∈ Set.Icc 0 T, p t ∈ Xo \ Xu) ∧
        (∀ t ∈ Set.Icc 0 T, vecAbs (v t) ≤ vMax) ∧
        (∀ t ∈ Set.Icc 0 T, |f t| ≤ fMax) ∧
        p T ∈ Xt) := by rfl

@[simp, grind =] theorem reachAvoidGoal_iff {Xo Xu Xt : Set (Fin 3 → ℝ)} {vMax : Fin 3 → ℝ}
    {fMax T : ℝ} {p v : ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} :
    reachAvoidGoal Xo Xu Xt vMax fMax T p v f ↔
      (∀ t ∈ Set.Icc 0 T, p t ∈ Xo \ Xu) ∧
        (∀ t ∈ Set.Icc 0 T, vecAbs (v t) ≤ vMax) ∧
        (∀ t ∈ Set.Icc 0 T, |f t| ≤ fMax) ∧
        p T ∈ Xt := Iff.rfl

/-! ### 3. Geometric Tracking Errors, Control Laws, and Desired Attitude (Section V) -/

/-- Position tracking error $e_p = p - p_d \in \mathbb{R}^3$. -/
def posError (p pd : Fin 3 → ℝ) : Fin 3 → ℝ := p - pd
theorem posError_def (p pd : Fin 3 → ℝ) : posError p pd = p - pd := by rfl
@[simp, grind =] theorem posError_apply (p pd : Fin 3 → ℝ) (i : Fin 3) :
    posError p pd i = p i - pd i := by rfl
@[simp] theorem posError_self (p : Fin 3 → ℝ) : posError p p = 0 := sub_self p

/-- Velocity tracking error $e_v = v - \dot{p}_d \in \mathbb{R}^3$. -/
def velError (v pd1 : Fin 3 → ℝ) : Fin 3 → ℝ := v - pd1
theorem velError_def (v pd1 : Fin 3 → ℝ) : velError v pd1 = v - pd1 := by rfl
@[simp, grind =] theorem velError_apply (v pd1 : Fin 3 → ℝ) (i : Fin 3) :
    velError v pd1 i = v i - pd1 i := by rfl
@[simp] theorem velError_self (v : Fin 3 → ℝ) : velError v v = 0 := sub_self v

/-- Attitude tracking error $e_R = \frac{1}{2}(R_d^\intercal R - R^\intercal R_d)^\vee$. -/
noncomputable def rotError (Rd R : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  (1 / 2 : ℝ) • veeMap (Rdᵀ * R - Rᵀ * Rd)
theorem rotError_def (Rd R : Matrix (Fin 3) (Fin 3) ℝ) :
    rotError Rd R = (1 / 2 : ℝ) • veeMap (Rdᵀ * R - Rᵀ * Rd) := by rfl
@[simp] theorem rotError_self (R : Matrix (Fin 3) (Fin 3) ℝ) : rotError R R = 0 := by
  simp [rotError_def]

/-- Angular velocity tracking error $e_\omega = \omega - R^\intercal R_d \omega_d$. -/
def angVelError (Rd R : Matrix (Fin 3) (Fin 3) ℝ) (ωd ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ω - (Rᵀ * Rd) *ᵥ ωd
theorem angVelError_def (Rd R : Matrix (Fin 3) (Fin 3) ℝ) (ωd ω : Fin 3 → ℝ) :
    angVelError Rd R ωd ω = ω - (Rᵀ * Rd) *ᵥ ωd := by rfl

@[simp] theorem angVelError_self {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ω : Fin 3 → ℝ) :
    angVelError R R ω ω = 0 := by
  rw [angVelError_def, (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1,
    Matrix.one_mulVec, sub_self]

/-- Configuration attitude error $\Psi = \frac{1}{2}\mathrm{tr}(I_3 - R_d^\intercal R)$. -/
noncomputable def configError (Rd R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - Rdᵀ * R).trace
theorem configError_def (Rd R : Matrix (Fin 3) (Fin 3) ℝ) :
    configError Rd R = (1 / 2 : ℝ) * (1 - Rdᵀ * R).trace := by rfl

@[simp] theorem configError_self {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    configError R R = 0 := by
  rw [configError_def, (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1, sub_self,
    Matrix.trace_zero, mul_zero]

/-- Desired force vector $F_d = -k_p e_p - k_v e_v + m g e_3 + m \ddot{p}_d \in \mathbb{R}^3$. -/
def desiredForce (m g kp kv : ℝ) (ep ev pd2 : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(kp • ep) - kv • ev + (m * g) • e3Vec + m • pd2
theorem desiredForce_def (m g kp kv : ℝ) (ep ev pd2 : Fin 3 → ℝ) :
    desiredForce m g kp kv ep ev pd2 =
      -(kp • ep) - kv • ev + (m * g) • e3Vec + m • pd2 := by rfl
@[simp, grind =] theorem desiredForce_apply (m g kp kv : ℝ) (ep ev pd2 : Fin 3 → ℝ) (i : Fin 3) :
    desiredForce m g kp kv ep ev pd2 i =
      -(kp * ep i) - kv * ev i + m * g * e3Vec i + m * pd2 i := by rfl

/-- Total thrust control law $f = F_d \cdot (R e_3)$. -/
def thrustControl (Fd : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Fd ⬝ᵥ (R *ᵥ e3Vec)
theorem thrustControl_def (Fd : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    thrustControl Fd R = Fd ⬝ᵥ (R *ᵥ e3Vec) := by rfl

/-- Geometric torque control law
$\tau = -k_R e_R - k_\omega e_\omega + \omega \times J \omega -
J(\hat{\omega} R^\intercal R_d \omega_d - R^\intercal R_d \dot{\omega}_d)$. -/
noncomputable def torqueControl (J : Matrix (Fin 3) (Fin 3) ℝ) (kR kω : ℝ)
    (Rd R : Matrix (Fin 3) (Fin 3) ℝ) (ω ωd ωd_dot : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(kR • rotError Rd R) - kω • angVelError Rd R ωd ω + (ω ⨯₃ (J *ᵥ ω)) -
    J *ᵥ (hatMap ω *ᵥ ((Rᵀ * Rd) *ᵥ ωd) - (Rᵀ * Rd) *ᵥ ωd_dot)
theorem torqueControl_def (J : Matrix (Fin 3) (Fin 3) ℝ) (kR kω : ℝ)
    (Rd R : Matrix (Fin 3) (Fin 3) ℝ) (ω ωd ωd_dot : Fin 3 → ℝ) :
    torqueControl J kR kω Rd R ω ωd ωd_dot =
      -(kR • rotError Rd R) - kω • angVelError Rd R ωd ω + (ω ⨯₃ (J *ᵥ ω)) -
        J *ᵥ (hatMap ω *ᵥ ((Rᵀ * Rd) *ᵥ ωd) - (Rᵀ * Rd) *ᵥ ωd_dot) := by rfl

/-- First desired body-frame axis $b_{1,d}(F) \in \mathbb{R}^3$ associated to a force vector
$F \in \mathbb{R}^3$. -/
noncomputable def desiredAxis1 (F : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / euclideanNorm F) •
    ![F 2 + (F 1) ^ 2 / (euclideanNorm F + F 2),
      -(F 0 * F 1) / (euclideanNorm F + F 2), -(F 0)]
theorem desiredAxis1_def (F : Fin 3 → ℝ) :
    desiredAxis1 F =
      (1 / euclideanNorm F) •
        ![F 2 + (F 1) ^ 2 / (euclideanNorm F + F 2),
          -(F 0 * F 1) / (euclideanNorm F + F 2), -(F 0)] := by rfl

/-- Second desired body-frame axis $b_{2,d}(F) \in \mathbb{R}^3$ associated to a force vector
$F \in \mathbb{R}^3$. -/
noncomputable def desiredAxis2 (F : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / euclideanNorm F) •
    ![-(F 0 * F 1) / (euclideanNorm F + F 2),
      F 2 + (F 0) ^ 2 / (euclideanNorm F + F 2), -(F 1)]
theorem desiredAxis2_def (F : Fin 3 → ℝ) :
    desiredAxis2 F =
      (1 / euclideanNorm F) •
        ![-(F 0 * F 1) / (euclideanNorm F + F 2),
          F 2 + (F 0) ^ 2 / (euclideanNorm F + F 2), -(F 1)] := by rfl

/-- Third desired body-frame axis $b_{3,d}(F) = F / \|F\| \in \mathbb{R}^3$. -/
noncomputable def desiredAxis3 (F : Fin 3 → ℝ) : Fin 3 → ℝ := (1 / euclideanNorm F) • F
theorem desiredAxis3_def (F : Fin 3 → ℝ) : desiredAxis3 F = (1 / euclideanNorm F) • F := by rfl

/-- Desired attitude matrix $R_d(F) = [b_{1,d}(F), b_{2,d}(F), b_{3,d}(F)]$. -/
noncomputable def desiredAttitude (F : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match j with
    | 0 => desiredAxis1 F i
    | 1 => desiredAxis2 F i
    | 2 => desiredAxis3 F i
theorem desiredAttitude_def (F : Fin 3 → ℝ) :
    desiredAttitude F = Matrix.of fun i j ↦ match j with
      | 0 => desiredAxis1 F i
      | 1 => desiredAxis2 F i
      | 2 => desiredAxis3 F i := by rfl

@[simp] theorem desiredAttitude_apply_zero (F : Fin 3 → ℝ) (i : Fin 3) :
    desiredAttitude F i 0 = desiredAxis1 F i := by rfl
@[simp] theorem desiredAttitude_apply_one (F : Fin 3 → ℝ) (i : Fin 3) :
    desiredAttitude F i 1 = desiredAxis2 F i := by rfl
@[simp] theorem desiredAttitude_apply_two (F : Fin 3 → ℝ) (i : Fin 3) :
    desiredAttitude F i 2 = desiredAxis3 F i := by rfl

@[simp] theorem desiredAttitude_mulVec_e1 (F : Fin 3 → ℝ) :
    desiredAttitude F *ᵥ e1Vec = desiredAxis1 F := by
  ext i; simp [desiredAttitude_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp] theorem desiredAttitude_mulVec_e2 (F : Fin 3 → ℝ) :
    desiredAttitude F *ᵥ e2Vec = desiredAxis2 F := by
  ext i; simp [desiredAttitude_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp] theorem desiredAttitude_mulVec_e3 (F : Fin 3 → ℝ) :
    desiredAttitude F *ᵥ e3Vec = desiredAxis3 F := by
  ext i; simp [desiredAttitude_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp] theorem desiredAttitude_e3Vec : desiredAttitude e3Vec = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [desiredAxis1_def, desiredAxis2_def, desiredAxis3_def]

/-- Positive scalar rescaling of the force vector leaves the desired attitude invariant:
$R_d(c F) = R_d(F)$ for all $c > 0$. -/
theorem desiredAttitude_smul_pos {c : ℝ} (hc : 0 < c) (F : Fin 3 → ℝ) :
    desiredAttitude (c • F) = desiredAttitude F := by
  have hc_ne : c ≠ 0 := hc.ne'
  have hnorm : euclideanNorm (c • F) = c * euclideanNorm F := by
    rw [euclideanNorm_smul, abs_of_pos hc]
  have hsum : c * euclideanNorm F + c * F 2 = c * (euclideanNorm F + F 2) := (mul_add _ _ _).symm
  have hsq (a s : ℝ) : (c * a) ^ 2 / (c * s) = c * (a ^ 2 / s) := by
    rw [show (c * a) ^ 2 = c * (c * a ^ 2) by ring, mul_div_mul_left _ _ hc_ne, mul_div_assoc]
  have hfr (a b s : ℝ) : -(c * a * (c * b)) / (c * s) = c * (-(a * b) / s) := by
    rw [show -(c * a * (c * b)) = c * (c * -(a * b)) by ring, mul_div_mul_left _ _ hc_ne,
      mul_div_assoc]
  have h1 : desiredAxis1 (c • F) = desiredAxis1 F := by
    ext i; fin_cases i <;>
      simp only [desiredAxis1_def, hnorm, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hsum, one_div]
    · rw [hsq, ← mul_add, inv_mul_eq_div, mul_div_mul_left _ _ hc_ne, ← inv_mul_eq_div]
    · rw [hfr, inv_mul_eq_div, mul_div_mul_left _ _ hc_ne, ← inv_mul_eq_div]
    · rw [show -(c * F 0) = c * -F 0 by ring, inv_mul_eq_div,
        mul_div_mul_left _ _ hc_ne, ← inv_mul_eq_div]
  have h2 : desiredAxis2 (c • F) = desiredAxis2 F := by
    ext i; fin_cases i <;>
      simp only [desiredAxis2_def, hnorm, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hsum, one_div]
    · rw [hfr, inv_mul_eq_div, mul_div_mul_left _ _ hc_ne, ← inv_mul_eq_div]
    · rw [hsq, ← mul_add, inv_mul_eq_div, mul_div_mul_left _ _ hc_ne, ← inv_mul_eq_div]
    · rw [show -(c * F 1) = c * -F 1 by ring, inv_mul_eq_div,
        mul_div_mul_left _ _ hc_ne, ← inv_mul_eq_div]
  have h3 : desiredAxis3 (c • F) = desiredAxis3 F := by
    ext i; simp only [desiredAxis3_def, hnorm, Pi.smul_apply, smul_eq_mul, one_div]
    rw [inv_mul_eq_div, mul_div_mul_left _ _ hc_ne, ← inv_mul_eq_div]
  ext i j; fin_cases j <;> simp [h1, h2, h3]

/-- Well-definedness condition on the desired force vector $F \in \mathbb{R}^3$:
$F_3 \neq -\|F\|$ and $\|F\| \neq 0$. -/
def forceWellDefined (F : Fin 3 → ℝ) : Prop :=
  F 2 ≠ -euclideanNorm F ∧ euclideanNorm F ≠ 0
theorem forceWellDefined_def (F : Fin 3 → ℝ) :
    forceWellDefined F = (F 2 ≠ -euclideanNorm F ∧ euclideanNorm F ≠ 0) := by rfl
@[simp, grind =] theorem forceWellDefined_iff {F : Fin 3 → ℝ} :
    forceWellDefined F ↔ F 2 ≠ -euclideanNorm F ∧ euclideanNorm F ≠ 0 := Iff.rfl

/-- Equivalence between `forceWellDefined F` and strict positivity $\|F\| + F_3 > 0$. -/
theorem forceWellDefined_iff_pos (F : Fin 3 → ℝ) :
    forceWellDefined F ↔ 0 < euclideanNorm F + F 2 := by
  have hge : -euclideanNorm F ≤ F 2 := (abs_le.mp (abs_apply_le_euclideanNorm F 2)).1
  constructor
  · rintro ⟨hne_neg, _⟩
    have hnonneg : 0 ≤ euclideanNorm F + F 2 := by linarith
    exact lt_of_le_of_ne hnonneg fun h0 ↦ hne_neg (by linarith)
  · intro hpos
    refine ⟨by linarith, fun hr0 ↦ ?_⟩
    have hF0 : F = 0 := (euclideanNorm_eq_zero_iff F).mp hr0
    rw [hr0, hF0] at hpos
    simp at hpos

/-- Sufficient criterion for `forceWellDefined`: if $F_3 > 0$, then $\|F\| + F_3 > 0$. -/
theorem forceWellDefined_of_pos_third {F : Fin 3 → ℝ} (hF : 0 < F 2) :
    forceWellDefined F :=
  (forceWellDefined_iff_pos F).mpr (by linarith [euclideanNorm_nonneg F])

/-- Whenever `forceWellDefined F` holds, the desired attitude matrix $R_d(F)$ belongs to
$\mathrm{SO}(3)$. -/
theorem desiredAttitude_mem_specialOrthogonalGroup {F : Fin 3 → ℝ} (hF : forceWellDefined F) :
    desiredAttitude F ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hs_ne : euclideanNorm F + F 2 ≠ 0 := ((forceWellDefined_iff_pos F).mp hF).ne'
  have hr_ne : euclideanNorm F ≠ 0 := hF.2
  set r : ℝ := euclideanNorm F; set x : ℝ := F 0; set y : ℝ := F 1; set z : ℝ := F 2
  set s : ℝ := r + z
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
    simpa only [r, x, y, z, dotProduct, Fin.sum_univ_three, sq] using euclideanNorm_sq F
  have hb10 : desiredAxis1 F 0 = 1 - x ^ 2 / (r * s) := by
    simp only [desiredAxis1_def, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
    change (1 / r) * (z + y ^ 2 / s) = 1 - x ^ 2 / (r * s)
    field_simp [hr_ne, hs_ne]; dsimp only [s]; linear_combination -hr_sq
  have hb11 : desiredAxis1 F 1 = -(x * y) / (r * s) := by
    simp only [desiredAxis1_def, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      smul_eq_mul]
    change (1 / r) * (-(x * y) / s) = -(x * y) / (r * s)
    rw [one_div_mul_eq_div, div_div, mul_comm s r]
  have hb12 : desiredAxis1 F 2 = -x / r := by
    simp only [desiredAxis1_def, Pi.smul_apply, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, smul_eq_mul]
    change (1 / r) * (-x) = -x / r; ring
  have hb20 : desiredAxis2 F 0 = -(x * y) / (r * s) := by
    simp only [desiredAxis2_def, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
    change (1 / r) * (-(x * y) / s) = -(x * y) / (r * s)
    rw [one_div_mul_eq_div, div_div, mul_comm s r]
  have hb21 : desiredAxis2 F 1 = 1 - y ^ 2 / (r * s) := by
    simp only [desiredAxis2_def, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      smul_eq_mul]
    change (1 / r) * (z + x ^ 2 / s) = 1 - y ^ 2 / (r * s)
    field_simp [hr_ne, hs_ne]; dsimp only [s]; linear_combination -hr_sq
  have hb22 : desiredAxis2 F 2 = -y / r := by
    simp only [desiredAxis2_def, Pi.smul_apply, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, smul_eq_mul]
    change (1 / r) * (-y) = -y / r; ring
  have hb30 : desiredAxis3 F 0 = x / r := by simp [desiredAxis3_def, x, r, div_eq_inv_mul]
  have hb31 : desiredAxis3 F 1 = y / r := by simp [desiredAxis3_def, y, r, div_eq_inv_mul]
  have hb32 : desiredAxis3 F 2 = z / r := by simp [desiredAxis3_def, z, r, div_eq_inv_mul]
  have h11 : desiredAxis1 F ⬝ᵥ desiredAxis1 F = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, hb10, hb11, hb12]
    field_simp [hr_ne, hs_ne]; dsimp only [s]; linear_combination -x ^ 2 * hr_sq
  have h22 : desiredAxis2 F ⬝ᵥ desiredAxis2 F = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, hb20, hb21, hb22]
    field_simp [hr_ne, hs_ne]; dsimp only [s]; linear_combination -y ^ 2 * hr_sq
  have h33 : desiredAxis3 F ⬝ᵥ desiredAxis3 F = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, hb30, hb31, hb32]
    field_simp [hr_ne]; linear_combination -hr_sq
  have h12 : desiredAxis1 F ⬝ᵥ desiredAxis2 F = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, hb10, hb11, hb12, hb20, hb21, hb22]
    field_simp [hr_ne, hs_ne]; dsimp only [s]; linear_combination -x * y * hr_sq
  have h13 : desiredAxis1 F ⬝ᵥ desiredAxis3 F = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, hb10, hb11, hb12, hb30, hb31, hb32]
    field_simp [hr_ne, hs_ne]; dsimp only [s]; linear_combination x * hr_sq
  have h23 : desiredAxis2 F ⬝ᵥ desiredAxis3 F = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, hb20, hb21, hb22, hb30, hb31, hb32]
    field_simp [hr_ne, hs_ne]; dsimp only [s]; linear_combination y * hr_sq
  have hcross : desiredAxis1 F ⨯₃ desiredAxis2 F = desiredAxis3 F := by
    rw [← hatMap_mulVec_eq_cross]; ext i; fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, hatMap_apply, Matrix.of_apply, Fin.sum_univ_three,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hb10, hb11,
        hb12, hb20, hb21, hb22, hb30, hb31, hb32]
    · field_simp [hr_ne, hs_ne]; ring
    · field_simp [hr_ne, hs_ne]; ring
    · field_simp [hr_ne, hs_ne]; dsimp only [s]; linear_combination r * (r + z) * hr_sq
  refine ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mpr ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      first
      | simpa [Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using h11
      | simpa [Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using h22
      | simpa [Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using h33
      | simpa [Matrix.mul_apply, dotProduct, Fin.sum_univ_three, mul_comm] using h12
      | simpa [Matrix.mul_apply, dotProduct, Fin.sum_univ_three, mul_comm] using h13
      | simpa [Matrix.mul_apply, dotProduct, Fin.sum_univ_three, mul_comm] using h23
  · change (desiredAttitude F).det = 1
    rw [← Matrix.det_transpose]
    calc (desiredAttitude F)ᵀ.det
        = desiredAxis3 F ⬝ᵥ (hatMap (desiredAxis1 F) *ᵥ desiredAxis2 F) := by
          rw [Matrix.det_fin_three]
          simp only [Matrix.transpose_apply, Fin.isValue, desiredAttitude_apply_zero,
            desiredAttitude_apply_one, desiredAttitude_apply_two, dotProduct, Matrix.mulVec,
            hatMap_apply, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          ring
      _ = 1 := by rw [hatMap_mulVec_eq_cross, hcross, h33]

/-! ### 4. Closed-Loop Error Evolution (Section VI, Proposition 1) -/

/-- Attitude kinematic Jacobian matrix
$\mathcal{C}(R_d, R) = \frac{1}{2}(\mathrm{tr}[R^\intercal R_d] I_3 - R^\intercal R_d)$. -/
noncomputable def attitudeJacobian (Rd R : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • ((Rᵀ * Rd).trace • 1 - Rᵀ * Rd)
theorem attitudeJacobian_def (Rd R : Matrix (Fin 3) (Fin 3) ℝ) :
    attitudeJacobian Rd R = (1 / 2 : ℝ) • ((Rᵀ * Rd).trace • 1 - Rᵀ * Rd) := by rfl

/-- Thrust-direction mismatch vector
$\Delta_f = \|F_d\| ((b_{3,d} \cdot b_3) b_3 - b_{3,d})$ where $b_3 = R e_3$ and
$b_{3,d} = F_d / \|F_d\|$. -/
noncomputable def thrustMismatch (Fd : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    Fin 3 → ℝ :=
  euclideanNorm Fd • (((desiredAxis3 Fd ⬝ᵥ (R *ᵥ e3Vec)) • (R *ᵥ e3Vec)) - desiredAxis3 Fd)
theorem thrustMismatch_def (Fd : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    thrustMismatch Fd R =
      euclideanNorm Fd •
        (((desiredAxis3 Fd ⬝ᵥ (R *ᵥ e3Vec)) • (R *ᵥ e3Vec)) - desiredAxis3 Fd) := by rfl

/-- Algebraic thrust decomposition: whenever `forceWellDefined Fd` holds,
$f (R e_3) - F_d = \Delta_f$. -/
theorem thrustControl_smul_sub_eq_thrustMismatch {Fd : Fin 3 → ℝ} (hFd : forceWellDefined Fd)
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    thrustControl Fd R • (R *ᵥ e3Vec) - Fd = thrustMismatch Fd R := by
  have hFd_eq : Fd = euclideanNorm Fd • desiredAxis3 Fd := by
    rw [desiredAxis3_def, smul_smul, mul_one_div_cancel hFd.2, one_smul]
  calc thrustControl Fd R • (R *ᵥ e3Vec) - Fd
      = ((euclideanNorm Fd • desiredAxis3 Fd) ⬝ᵥ (R *ᵥ e3Vec)) • (R *ᵥ e3Vec) -
          euclideanNorm Fd • desiredAxis3 Fd := by
        rw [thrustControl_def]; conv_lhs => rw [hFd_eq]
    _ = thrustMismatch Fd R := by
        rw [thrustMismatch_def, smul_dotProduct, smul_sub, ← mul_smul, smul_eq_mul]

private lemma hasDerivWithinAt_relAttitude {I : Set ℝ} {t : ℝ}
    {Rd R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ωd ω : ℝ → Fin 3 → ℝ}
    (hRd : Rd t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd_deriv : ∀ i j, HasDerivWithinAt (fun s ↦ Rd s i j) ((Rd t * hatMap (ωd t)) i j) I t)
    (hR_deriv : ∀ i j, HasDerivWithinAt (fun s ↦ R s i j) ((R t * hatMap (ω t)) i j) I t) :
    ∀ i j, HasDerivWithinAt (fun s ↦ ((Rd s)ᵀ * R s) i j)
      ((((Rd t)ᵀ * R t) * hatMap (angVelError (Rd t) (R t) (ωd t) (ω t))) i j) I t := by
  intro i j
  have hsum : HasDerivWithinAt (fun s ↦ ∑ k : Fin 3, Rd s k i * R s k j)
      (∑ k : Fin 3, ((Rd t * hatMap (ωd t)) k i * R t k j +
        Rd t k i * (R t * hatMap (ω t)) k j)) I t :=
    HasDerivWithinAt.fun_sum fun k _ ↦ (hRd_deriv k i).mul (hR_deriv k j)
  set G : Matrix (Fin 3) (Fin 3) ℝ := (Rd t)ᵀ * R t
  have hG_SO : G ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (Dynamics.transpose_mem_specialOrthogonalGroup hRd) hR
  have hGt_SO : Gᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Dynamics.transpose_mem_specialOrthogonalGroup hG_SO
  have hGGt : G * Gᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hG_SO.1
  have hGt_eq : Gᵀ = (R t)ᵀ * Rd t := by
    dsimp only [G]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hconj : hatMap (ωd t) * G = G * hatMap (Gᵀ *ᵥ ωd t) := by
    calc hatMap (ωd t) * G = (G * Gᵀ) * hatMap (ωd t) * G := by rw [hGGt, one_mul]
      _ = G * (Gᵀ * hatMap (ωd t) * (Gᵀ)ᵀ) := by
          rw [Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
      _ = G * hatMap (Gᵀ *ᵥ ωd t) := by rw [conj_hatMap_of_mem_specialOrthogonalGroup hGt_SO]
  have hmat : (Rd t * hatMap (ωd t))ᵀ * R t + (Rd t)ᵀ * (R t * hatMap (ω t)) =
      G * hatMap (angVelError (Rd t) (R t) (ωd t) (ω t)) := by
    calc (Rd t * hatMap (ωd t))ᵀ * R t + (Rd t)ᵀ * (R t * hatMap (ω t))
        = (hatMap (ωd t))ᵀ * G + G * hatMap (ω t) := by
          dsimp only [G]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = -(G * hatMap (Gᵀ *ᵥ ωd t)) + G * hatMap (ω t) := by
          rw [hatMap_transpose, Matrix.neg_mul, hconj]
      _ = G * hatMap (angVelError (Rd t) (R t) (ωd t) (ω t)) := by
          rw [hGt_eq, ← sub_eq_neg_add, ← Matrix.mul_sub, angVelError_def, hatMap_sub]
  have hij : (∑ k : Fin 3, ((Rd t * hatMap (ωd t)) k i * R t k j +
        Rd t k i * (R t * hatMap (ω t)) k j)) =
      ((Rd t * hatMap (ωd t))ᵀ * R t + (Rd t)ᵀ * (R t * hatMap (ω t))) i j := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_add_distrib]
  rw [hij, hmat] at hsum
  simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hsum

/-- Time derivative of the position tracking error: $\dot{e}_p(t) = e_v(t)$. -/
theorem hasDerivWithinAt_posError {I : Set ℝ} {t : ℝ} {p v pd pd1 : ℝ → Fin 3 → ℝ}
    (hp : HasDerivWithinAt p (v t) I t) (hpd : HasDerivWithinAt pd (pd1 t) I t) :
    HasDerivWithinAt (fun s ↦ posError (p s) (pd s)) (velError (v t) (pd1 t)) I t := by
  have hfun : (fun s ↦ posError (p s) (pd s)) = fun s ↦ p s - pd s := by
    ext s i; rw [posError_apply, Pi.sub_apply]
  rw [hfun, velError_def]; exact hp.fun_sub hpd

/-- Time derivative of the velocity tracking error:
$\dot{e}_v(t) = -\frac{1}{m}(k_p e_p(t) + k_v e_v(t) - \Delta_f(t))$. -/
theorem hasDerivWithinAt_velError {m g kp kv : ℝ} (hm : 0 < m) {I : Set ℝ} {t : ℝ}
    {p v pd pd1 pd2 Fd : ℝ → Fin 3 → ℝ} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hv : HasDerivWithinAt v
      (-(g • e3Vec) + (m⁻¹ * thrustControl (Fd t) (R t)) • (R t *ᵥ e3Vec)) I t)
    (hpd1 : HasDerivWithinAt pd1 (pd2 t) I t)
    (hFd_def : Fd t = desiredForce m g kp kv (posError (p t) (pd t)) (velError (v t) (pd1 t))
      (pd2 t))
    (hFd_wd : forceWellDefined (Fd t)) :
    HasDerivWithinAt (fun s ↦ velError (v s) (pd1 s))
      (-(1 / m) • (kp • posError (p t) (pd t) + kv • velError (v t) (pd1 t) -
        thrustMismatch (Fd t) (R t))) I t := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hfun : (fun s ↦ velError (v s) (pd1 s)) = fun s ↦ v s - pd1 s := by
    ext s i; rw [velError_apply, Pi.sub_apply]
  rw [hfun]; refine (hv.fun_sub hpd1).congr_deriv ?_
  have hthrust :
      thrustControl (Fd t) (R t) • (R t *ᵥ e3Vec) = Fd t + thrustMismatch (Fd t) (R t) :=
    (sub_eq_iff_eq_add.mp (thrustControl_smul_sub_eq_thrustMismatch hFd_wd (R t))).trans
      (add_comm _ _)
  ext i
  have hth_i := congrFun hthrust i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hth_i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, hth_i, hFd_def, desiredForce_apply]; field_simp [hm_ne]; ring

/-- Time derivative of the configuration attitude error:
$\dot{\Psi}(t) = e_R(t) \cdot e_\omega(t)$. -/
theorem hasDerivWithinAt_configError {I : Set ℝ} {t : ℝ}
    {Rd R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ωd ω : ℝ → Fin 3 → ℝ}
    (hRd : Rd t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd_deriv : ∀ i j, HasDerivWithinAt (fun s ↦ Rd s i j) ((Rd t * hatMap (ωd t)) i j) I t)
    (hR_deriv : ∀ i j, HasDerivWithinAt (fun s ↦ R s i j) ((R t * hatMap (ω t)) i j) I t) :
    HasDerivWithinAt (fun s ↦ configError (Rd s) (R s))
      (rotError (Rd t) (R t) ⬝ᵥ angVelError (Rd t) (R t) (ωd t) (ω t)) I t := by
  have hG := hasDerivWithinAt_relAttitude hRd hR hRd_deriv hR_deriv
  set G : Matrix (Fin 3) (Fin 3) ℝ := (Rd t)ᵀ * R t
  set eω : Fin 3 → ℝ := angVelError (Rd t) (R t) (ωd t) (ω t)
  have htr : HasDerivWithinAt (fun s ↦ (1 - (Rd s)ᵀ * R s).trace)
      (-(G * hatMap eω).trace) I t := by
    have hsum : HasDerivWithinAt
        (fun s ↦ ∑ i : Fin 3, ((1 : Matrix (Fin 3) (Fin 3) ℝ) i i - ((Rd s)ᵀ * R s) i i))
        (∑ i : Fin 3, (0 - (G * hatMap eω) i i)) I t :=
      HasDerivWithinAt.fun_sum fun i _ ↦ (hasDerivWithinAt_const t _ _).sub (hG i i)
    exact hsum.congr_deriv (by simp [Matrix.trace, Finset.sum_neg_distrib])
  have hfun : (fun s ↦ configError (Rd s) (R s)) =
      fun s ↦ (1 / 2 : ℝ) * (1 - (Rd s)ᵀ * R s).trace := funext fun s ↦ configError_def _ _
  rw [hfun]; refine (htr.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  have htr_id : (G * hatMap eω).trace = -(eω ⬝ᵥ veeMap (G - Gᵀ)) :=
    ((trace_mul_hatMap G eω).1).trans (trace_mul_hatMap G eω).2
  have hGt : Gᵀ = (R t)ᵀ * Rd t := by
    dsimp only [G]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [htr_id, neg_neg, hGt, dotProduct_comm eω, ← smul_eq_mul, ← smul_dotProduct, rotError_def]

/-- Time derivative of the attitude tracking error:
$\dot{e}_R(t) = \mathcal{C}(R_d(t), R(t)) e_\omega(t)$. -/
theorem hasDerivWithinAt_rotError {I : Set ℝ} {t : ℝ}
    {Rd R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ωd ω : ℝ → Fin 3 → ℝ}
    (hRd : Rd t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd_deriv : ∀ i j, HasDerivWithinAt (fun s ↦ Rd s i j) ((Rd t * hatMap (ωd t)) i j) I t)
    (hR_deriv : ∀ i j, HasDerivWithinAt (fun s ↦ R s i j) ((R t * hatMap (ω t)) i j) I t) :
    HasDerivWithinAt (fun s ↦ rotError (Rd s) (R s))
      (attitudeJacobian (Rd t) (R t) *ᵥ angVelError (Rd t) (R t) (ωd t) (ω t)) I t := by
  have hG := hasDerivWithinAt_relAttitude hRd hR hRd_deriv hR_deriv
  set G : Matrix (Fin 3) (Fin 3) ℝ := (Rd t)ᵀ * R t
  set eω : Fin 3 → ℝ := angVelError (Rd t) (R t) (ωd t) (ω t)
  set G' : Matrix (Fin 3) (Fin 3) ℝ := G * hatMap eω
  have hskew_deriv : ∀ i j, HasDerivWithinAt
      (fun s ↦ ((Rd s)ᵀ * R s - (R s)ᵀ * Rd s) i j) ((G' - G'ᵀ) i j) I t := by
    intro i j
    have heq : (fun s ↦ ((Rd s)ᵀ * R s - (R s)ᵀ * Rd s) i j) =
        fun s ↦ ((Rd s)ᵀ * R s) i j - ((Rd s)ᵀ * R s) j i := by
      ext s; simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    rw [heq]; exact (hG i j).sub (hG j i)
  have hrot_raw : HasDerivWithinAt (fun s ↦ rotError (Rd s) (R s))
      ((1 / 2 : ℝ) • veeMap (G' - G'ᵀ)) I t := by
    rw [hasDerivWithinAt_pi]; intro k; fin_cases k
    · dsimp only; simp only [Fin.zero_eta, Fin.isValue]
      rw [show (fun x ↦ rotError (Rd x) (R x) 0) =
          fun x ↦ (1 / 2 : ℝ) * -((Rd x)ᵀ * R x - (R x)ᵀ * Rd x) 1 2 by
            ext x; simp [rotError_def],
        show ((1 / 2 : ℝ) • veeMap (G' - G'ᵀ)) 0 = (1 / 2 : ℝ) * -(G' - G'ᵀ) 1 2 by simp]
      exact (hskew_deriv 1 2).fun_neg.const_mul (1 / 2 : ℝ)
    · dsimp only; simp only [Fin.mk_one, Fin.isValue]
      rw [show (fun x ↦ rotError (Rd x) (R x) 1) =
          fun x ↦ (1 / 2 : ℝ) * ((Rd x)ᵀ * R x - (R x)ᵀ * Rd x) 0 2 by
            ext x; simp [rotError_def],
        show ((1 / 2 : ℝ) • veeMap (G' - G'ᵀ)) 1 = (1 / 2 : ℝ) * (G' - G'ᵀ) 0 2 by simp]
      exact (hskew_deriv 0 2).const_mul (1 / 2 : ℝ)
    · dsimp only; simp only [Fin.reduceFinMk, Fin.isValue]
      rw [show (fun x ↦ rotError (Rd x) (R x) 2) =
          fun x ↦ (1 / 2 : ℝ) * -((Rd x)ᵀ * R x - (R x)ᵀ * Rd x) 0 1 by
            ext x; simp [rotError_def],
        show ((1 / 2 : ℝ) • veeMap (G' - G'ᵀ)) 2 = (1 / 2 : ℝ) * -(G' - G'ᵀ) 0 1 by simp]
      exact (hskew_deriv 0 1).fun_neg.const_mul (1 / 2 : ℝ)
  refine hrot_raw.congr_deriv ?_
  have hGt : Gᵀ = (R t)ᵀ * Rd t := by
    dsimp only [G]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hG'_sub : G' - G'ᵀ = hatMap (((Gᵀ).trace • 1 - Gᵀ) *ᵥ eω) := by
    calc G' - G'ᵀ = G * hatMap eω - (hatMap eω)ᵀ * Gᵀ := by
          dsimp only [G']; rw [Matrix.transpose_mul]
      _ = hatMap eω * Gᵀ + (Gᵀ)ᵀ * hatMap eω := by
          rw [hatMap_transpose, Matrix.neg_mul, sub_neg_eq_add, Matrix.transpose_transpose,
            add_comm]
      _ = hatMap (((Gᵀ).trace • 1 - Gᵀ) *ᵥ eω) := hatMap_mul_add_transpose_mul_hatMap Gᵀ eω
  rw [hG'_sub, veeMap_hatMap, hGt, attitudeJacobian_def, Matrix.smul_mulVec]

/-- Time derivative of the angular velocity tracking error:
$\dot{e}_\omega(t) = J^{-1}(-k_R e_R(t) - k_\omega e_\omega(t))$. -/
theorem hasDerivWithinAt_angVelError {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {kR kω : ℝ} {I : Set ℝ} {t : ℝ}
    {Rd R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ωd ωd_dot ω : ℝ → Fin 3 → ℝ}
    (hRd : Rd t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd_deriv : ∀ i j, HasDerivWithinAt (fun s ↦ Rd s i j) ((Rd t * hatMap (ωd t)) i j) I t)
    (hR_deriv : ∀ i j, HasDerivWithinAt (fun s ↦ R s i j) ((R t * hatMap (ω t)) i j) I t)
    (hωd_deriv : HasDerivWithinAt ωd (ωd_dot t) I t)
    (hω_deriv : HasDerivWithinAt ω
      (J⁻¹ *ᵥ (-(ω t ⨯₃ (J *ᵥ ω t)) +
        torqueControl J kR kω (Rd t) (R t) (ω t) (ωd t) (ωd_dot t))) I t) :
    HasDerivWithinAt (fun s ↦ angVelError (Rd s) (R s) (ωd s) (ω s))
      (J⁻¹ *ᵥ (-(kR • rotError (Rd t) (R t)) -
        kω • angVelError (Rd t) (R t) (ωd t) (ω t))) I t := by
  have hG := hasDerivWithinAt_relAttitude hRd hR hRd_deriv hR_deriv
  set G : Matrix (Fin 3) (Fin 3) ℝ := (Rd t)ᵀ * R t
  set Gt : Matrix (Fin 3) (Fin 3) ℝ := (R t)ᵀ * Rd t
  set eω : Fin 3 → ℝ := angVelError (Rd t) (R t) (ωd t) (ω t)
  have hGt_eq : Gᵀ = Gt := by
    dsimp only [G, Gt]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hGt_deriv : ∀ i j, HasDerivWithinAt (fun s ↦ ((R s)ᵀ * Rd s) i j)
      ((-(hatMap eω * Gt)) i j) I t := by
    intro i j
    have heq : (fun s ↦ ((R s)ᵀ * Rd s) i j) = fun s ↦ ((Rd s)ᵀ * R s) j i := by
      ext s; simp [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    have hval : ((G * hatMap eω) j i) = (-(hatMap eω * Gt)) i j := by
      calc (G * hatMap eω) j i = ((hatMap eω)ᵀ * Gᵀ) i j := by
            change ((G * hatMap eω)ᵀ) i j = _; rw [Matrix.transpose_mul]
        _ = (-(hatMap eω * Gt)) i j := by rw [hatMap_transpose, hGt_eq, Matrix.neg_mul]
    rw [heq, ← hval]; exact hG j i
  have hωd_coord : ∀ j, HasDerivWithinAt (fun s ↦ ωd s j) (ωd_dot t j) I t :=
    hasDerivWithinAt_pi.mp hωd_deriv
  have hprod : HasDerivWithinAt (fun s ↦ ((R s)ᵀ * Rd s) *ᵥ ωd s)
      ((-(hatMap eω * Gt)) *ᵥ ωd t + Gt *ᵥ ωd_dot t) I t := by
    rw [hasDerivWithinAt_pi]; intro i
    have hsum : HasDerivWithinAt (fun s ↦ ∑ j : Fin 3, ((R s)ᵀ * Rd s) i j * ωd s j)
        (∑ j : Fin 3, ((-(hatMap eω * Gt)) i j * ωd t j + Gt i j * ωd_dot t j)) I t :=
      HasDerivWithinAt.fun_sum fun j _ ↦ (hGt_deriv i j).mul (hωd_coord j)
    simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using hsum
  have hfun : (fun s ↦ angVelError (Rd s) (R s) (ωd s) (ω s)) =
      fun s ↦ ω s - ((R s)ᵀ * Rd s) *ᵥ ωd s := funext fun _ ↦ angVelError_def _ _ _ _
  rw [hfun]; refine (hω_deriv.fun_sub hprod).congr_deriv ?_
  have hJinv : J⁻¹ * J = 1 :=
    Matrix.nonsing_inv_mul J ((Matrix.isUnit_iff_isUnit_det J).mp hJ.isUnit)
  set y : Fin 3 → ℝ := Gt *ᵥ ωd t
  have htau : -(ω t ⨯₃ (J *ᵥ ω t)) +
      torqueControl J kR kω (Rd t) (R t) (ω t) (ωd t) (ωd_dot t) =
      (-(kR • rotError (Rd t) (R t)) - kω • eω) -
        J *ᵥ (hatMap (ω t) *ᵥ y - Gt *ᵥ ωd_dot t) := by
    rw [torqueControl_def]; dsimp only [eω, y, Gt]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  have hJ_cancel : J⁻¹ *ᵥ (J *ᵥ (hatMap (ω t) *ᵥ y - Gt *ᵥ ωd_dot t)) =
      hatMap (ω t) *ᵥ y - Gt *ᵥ ωd_dot t := by
    rw [Matrix.mulVec_mulVec, hJinv, Matrix.one_mulVec]
  have hself : hatMap y *ᵥ y = 0 := by
    ext i; fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, hatMap_apply, Matrix.of_apply, Fin.sum_univ_three,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Pi.zero_apply] <;>
      ring
  have heω_hat : (-(hatMap eω * Gt)) *ᵥ ωd t = -(hatMap (ω t) *ᵥ y) := by
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
    dsimp only [eω, y, Gt]
    rw [angVelError_def, hatMap_sub, Matrix.sub_mulVec, hself, sub_zero]
  rw [htau, Matrix.mulVec_sub, hJ_cancel, heω_hat]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring

/-- Closed-loop evolution of the geometric tracking errors $e_p$, $e_v$, $\Psi$, $e_R$, and
$e_\omega$ over a time interval $I$. -/
theorem errorDynamics_evolution {m g kp kv kR kω : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hm : 0 < m) (hJ : J.PosDef) {I : Set ℝ}
    {p v pd pd1 pd2 Fd ω ωd ωd_dot : ℝ → Fin 3 → ℝ}
    {R Rd : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hODE : quadrotorODE m g J I p v R ω (fun t ↦ thrustControl (Fd t) (R t))
      (fun t ↦ torqueControl J kR kω (Rd t) (R t) (ω t) (ωd t) (ωd_dot t)))
    (hFd_def : ∀ t ∈ I, Fd t =
      desiredForce m g kp kv (posError (p t) (pd t)) (velError (v t) (pd1 t)) (pd2 t))
    (hFd_wd : ∀ t ∈ I, forceWellDefined (Fd t))
    (hRd_def : ∀ t ∈ I, Rd t = desiredAttitude (Fd t))
    (hpd : ∀ t ∈ I, HasDerivWithinAt pd (pd1 t) I t)
    (hpd1 : ∀ t ∈ I, HasDerivWithinAt pd1 (pd2 t) I t)
    (hRd_deriv : ∀ t ∈ I, ∀ i j,
      HasDerivWithinAt (fun s ↦ Rd s i j) ((Rd t * hatMap (ωd t)) i j) I t)
    (hωd_deriv : ∀ t ∈ I, HasDerivWithinAt ωd (ωd_dot t) I t) :
    ∀ t ∈ I,
      HasDerivWithinAt (fun s ↦ posError (p s) (pd s)) (velError (v t) (pd1 t)) I t ∧
      HasDerivWithinAt (fun s ↦ velError (v s) (pd1 s))
        (-(1 / m) • (kp • posError (p t) (pd t) + kv • velError (v t) (pd1 t) -
          thrustMismatch (Fd t) (R t))) I t ∧
      HasDerivWithinAt (fun s ↦ configError (Rd s) (R s))
        (rotError (Rd t) (R t) ⬝ᵥ angVelError (Rd t) (R t) (ωd t) (ω t)) I t ∧
      HasDerivWithinAt (fun s ↦ rotError (Rd s) (R s))
        (attitudeJacobian (Rd t) (R t) *ᵥ angVelError (Rd t) (R t) (ωd t) (ω t)) I t ∧
      HasDerivWithinAt (fun s ↦ angVelError (Rd s) (R s) (ωd s) (ω s))
        (J⁻¹ *ᵥ (-(kR • rotError (Rd t) (R t)) -
          kω • angVelError (Rd t) (R t) (ωd t) (ω t))) I t := by
  rcases quadrotorODE_iff.mp hODE with ⟨hR_SO, hp_d, hv_d, hR_d, hω_d⟩
  intro t ht
  have hRd_SO : Rd t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [hRd_def t ht]
    exact desiredAttitude_mem_specialOrthogonalGroup (hFd_wd t ht)
  exact ⟨hasDerivWithinAt_posError (hp_d t ht) (hpd t ht),
    hasDerivWithinAt_velError hm (hv_d t ht) (hpd1 t ht) (hFd_def t ht) (hFd_wd t ht),
    hasDerivWithinAt_configError hRd_SO (hR_SO t ht) (hRd_deriv t ht) (hR_d t ht),
    hasDerivWithinAt_rotError hRd_SO (hR_SO t ht) (hRd_deriv t ht) (hR_d t ht),
    hasDerivWithinAt_angVelError hJ hRd_SO (hR_SO t ht) (hRd_deriv t ht) (hR_d t ht)
      (hωd_deriv t ht) (hω_d t ht)⟩

/-! ### 5. Force, Jacobian, and Attitude Error Bounds (Section VI, Lemmas 7–10) -/

/-- Triangle-inequality bound on the desired force magnitude: if $m \ge 0$ and
$|g e_3 + \ddot{p}_d| \le a_{\max}$ componentwise, then
$\|F_d\| \le \|k_p e_p + k_v e_v\| + m \|a_{\max}\|$. -/
theorem euclideanNorm_desiredForce_le {m g kp kv : ℝ} (hm : 0 ≤ m)
    {ep ev pd2 aMax : Fin 3 → ℝ} (ha : vecAbs (g • e3Vec + pd2) ≤ aMax) :
    euclideanNorm (desiredForce m g kp kv ep ev pd2) ≤
      euclideanNorm (kp • ep + kv • ev) + m * euclideanNorm aMax := by
  have hrew : desiredForce m g kp kv ep ev pd2 =
      -(kp • ep + kv • ev) + m • (g • e3Vec + pd2) := by
    ext i; simp only [desiredForce_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hrew]
  calc euclideanNorm (-(kp • ep + kv • ev) + m • (g • e3Vec + pd2))
      ≤ euclideanNorm (-(kp • ep + kv • ev)) + euclideanNorm (m • (g • e3Vec + pd2)) :=
        euclideanNorm_add_le _ _
    _ = euclideanNorm (kp • ep + kv • ev) + m * euclideanNorm (g • e3Vec + pd2) := by
        rw [euclideanNorm_neg, euclideanNorm_smul, abs_of_nonneg hm]
    _ ≤ euclideanNorm (kp • ep + kv • ev) + m * euclideanNorm aMax :=
        add_le_add_right (mul_le_mul_of_nonneg_left (euclideanNorm_le_of_vecAbs_le ha) hm) _

private lemma hatMap_sq_mulVec (u w : Fin 3 → ℝ) :
    (hatMap u ^ 2) *ᵥ w = (u ⬝ᵥ w) • u - (u ⬝ᵥ u) • w := by
  rw [sq, ← Matrix.mulVec_mulVec]
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, hatMap_apply, Matrix.of_apply, Fin.sum_univ_three,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] <;>
    ring

/-- Induced $\ell_2$ operator norm bound on the attitude Jacobian: for all
$R_d, R \in \mathrm{SO}(3)$, $\|\mathcal{C}(R_d, R)\| \le 1$. -/
theorem l2_opNorm_attitudeJacobian_le_one {Rd R : Matrix (Fin 3) (Fin 3) ℝ}
    (hRd : Rd ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ‖attitudeJacobian Rd R‖ ≤ 1 := by
  set A : Matrix (Fin 3) (Fin 3) ℝ := Rᵀ * Rd
  have hA_SO : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (Dynamics.transpose_mem_specialOrthogonalGroup hR) hRd
  obtain ⟨x, hx_exp, hexp_rod⟩ := exists_exp_hatMap_eq_of_mem_specialOrthogonalGroup hA_SO
  have hA_rod : A = rodriguesMatrix x := hx_exp.trans hexp_rod
  refine l2_opNorm_le_of_forall_euclideanNorm_le zero_le_one fun w ↦ ?_
  rw [one_mul, attitudeJacobian_def]
  change euclideanNorm (((1 / 2 : ℝ) • (A.trace • 1 - A)) *ᵥ w) ≤ euclideanNorm w
  by_cases hx : x = 0
  · subst hx
    have hA1 : A = 1 := by rw [hA_rod, rodriguesMatrix_zero]
    have htr3 : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by simp [Matrix.trace]
    have h1 : (1 / 2 : ℝ) • (A.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A) = 1 := by
      rw [hA1, htr3]; ext i j; simp [Matrix.smul_apply, Matrix.sub_apply]; ring
    rw [h1, Matrix.one_mulVec]
  · set r : ℝ := euclideanNorm x with hr_def
    have hr_pos : 0 < r := euclideanNorm_pos_iff.mpr hx
    have hr_ne : r ≠ 0 := hr_pos.ne'
    set u : Fin 3 → ℝ := (1 / r) • x
    have hu_norm : u ⬝ᵥ u = 1 := by
      rw [← euclideanNorm_sq, euclideanNorm_smul, abs_of_pos (one_div_pos.mpr hr_pos),
        one_div_mul_cancel hr_ne, one_pow]
    have hhat_u : hatMap x = r • hatMap u := by
      dsimp only [u]; rw [hatMap_smul, smul_smul, mul_one_div_cancel hr_ne, one_smul]
    have hhat_u2 : hatMap x ^ 2 = (r ^ 2) • (hatMap u ^ 2) := by
      rw [sq, hhat_u, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← sq]
    set c : ℝ := Real.cos r with hc_def
    set s : ℝ := Real.sin r with hs_def
    have hCw : ((1 / 2 : ℝ) • (A.trace • 1 - A)) *ᵥ w =
        (c * (u ⬝ᵥ w)) • u + ((1 + c) / 2) • (w - (u ⬝ᵥ w) • u) -
          (s / 2) • (hatMap u *ᵥ w) := by
      rw [hA_rod, trace_rodriguesMatrix x, rodriguesMatrix_of_ne_zero hx, ← hr_def, ← hc_def,
        ← hs_def, hhat_u2, hhat_u]
      have hsc1 : (s / r) • (r • hatMap u) = s • hatMap u := by
        rw [smul_smul, div_mul_cancel₀ _ hr_ne]
      have hsc2 : ((1 - c) / r ^ 2) • ((r ^ 2) • (hatMap u ^ 2)) =
          (1 - c) • (hatMap u ^ 2) := by
        rw [smul_smul, div_mul_cancel₀ _ (pow_ne_zero 2 hr_ne)]
      rw [hsc1, hsc2]
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        hatMap_sq_mulVec, hu_norm, one_smul]
      ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
    set v₂ : Fin 3 → ℝ := w - (u ⬝ᵥ w) • u
    set v₃ : Fin 3 → ℝ := hatMap u *ᵥ w
    have hv12 : u ⬝ᵥ v₂ = 0 := by
      dsimp only [v₂]
      rw [dotProduct_sub, dotProduct_smul, hu_norm, smul_eq_mul, mul_one, sub_self]
    have hv13 : u ⬝ᵥ v₃ = 0 := by
      dsimp only [v₃]
      simp only [dotProduct, Matrix.mulVec, hatMap_apply, Matrix.of_apply, Fin.sum_univ_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    have hv23 : v₂ ⬝ᵥ v₃ = 0 := by
      dsimp only [v₂, v₃]
      rw [sub_dotProduct, smul_dotProduct, dotProduct_hatMap_mulVec_self, hv13, smul_zero,
        sub_zero]
    have hv22 : v₂ ⬝ᵥ v₂ = w ⬝ᵥ w - (u ⬝ᵥ w) ^ 2 := by
      dsimp only [v₂]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hu_norm,
        dotProduct_comm w u, smul_eq_mul]
      ring
    have hv33 : v₃ ⬝ᵥ v₃ = w ⬝ᵥ w - (u ⬝ᵥ w) ^ 2 := by
      have hlag := euclideanNorm_hatMap_mulVec_sq_add_dotProduct_sq u w
      simp only [euclideanNorm_sq, hu_norm, one_mul] at hlag
      dsimp only [v₃]; linarith
    have hnorm_sq : euclideanNorm (((1 / 2 : ℝ) • (A.trace • 1 - A)) *ᵥ w) ^ 2 =
        c ^ 2 * (u ⬝ᵥ w) ^ 2 + ((1 + c) / 2) * (w ⬝ᵥ w - (u ⬝ᵥ w) ^ 2) := by
      rw [euclideanNorm_sq, hCw]
      simp only [sub_dotProduct, add_dotProduct, dotProduct_sub, dotProduct_add, smul_dotProduct,
        dotProduct_smul, hu_norm, hv12, hv13, hv23, dotProduct_comm v₂ u, dotProduct_comm v₃ u,
        dotProduct_comm v₃ v₂, hv22, hv33, smul_eq_mul, mul_zero, add_zero, sub_zero]
      have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq r
      linear_combination ((w ⬝ᵥ w - (u ⬝ᵥ w) ^ 2) / 4) * hsc
    have hc_sq : c ^ 2 ≤ 1 := by linarith [Real.sin_sq_add_cos_sq r, sq_nonneg s]
    have hc_half : (1 + c) / 2 ≤ 1 := by linarith [Real.cos_le_one r]
    have hperp_nonneg : 0 ≤ w ⬝ᵥ w - (u ⬝ᵥ w) ^ 2 := by
      rw [← hv33, ← euclideanNorm_sq]; exact sq_nonneg _
    have hsq_le : euclideanNorm (((1 / 2 : ℝ) • (A.trace • 1 - A)) *ᵥ w) ^ 2 ≤
        euclideanNorm w ^ 2 := by
      rw [hnorm_sq, euclideanNorm_sq]; nlinarith [sq_nonneg (u ⬝ᵥ w)]
    rwa [← Real.sqrt_sq (euclideanNorm_nonneg _), ← Real.sqrt_sq (euclideanNorm_nonneg w),
      Real.sqrt_le_sqrt_iff (sq_nonneg _)]

private lemma exists_axisAngle_configError_rotError {Rd R : Matrix (Fin 3) (Fin 3) ℝ}
    (hRd : Rd ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ x : Fin 3 → ℝ, Rdᵀ * R = rodriguesMatrix x ∧
      configError Rd R = 1 - Real.cos (euclideanNorm x) ∧
      euclideanNorm (rotError Rd R) ^ 2 = Real.sin (euclideanNorm x) ^ 2 := by
  have hG_SO : Rdᵀ * R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (Dynamics.transpose_mem_specialOrthogonalGroup hRd) hR
  obtain ⟨x, hx_exp, hexp_rod⟩ := exists_exp_hatMap_eq_of_mem_specialOrthogonalGroup hG_SO
  have hG_rod : Rdᵀ * R = rodriguesMatrix x := hx_exp.trans hexp_rod
  refine ⟨x, hG_rod, ?_, ?_⟩
  · rw [configError_def, hG_rod, Matrix.trace_sub, trace_rodriguesMatrix]
    have htr1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by simp [Matrix.trace]
    rw [htr1]; ring
  · have hGt : Rᵀ * Rd = (rodriguesMatrix x)ᵀ := by
      rw [← hG_rod, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [rotError_def, hG_rod, hGt, veeMap_sub_transpose_rodriguesMatrix]
    by_cases hx : x = 0
    · subst hx; simp
    · simp only [hx, ↓reduceIte, euclideanNorm_smul]
      have hr_pos : 0 < euclideanNorm x := euclideanNorm_pos_iff.mpr hx
      rw [mul_pow, sq_abs, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hr_pos.ne')]

/-- Two-sided range of the configuration attitude error on $\mathrm{SO}(3)$:
$0 \le \Psi(R_d, R) \le 2$. -/
theorem configError_nonneg_and_le_two {Rd R : Matrix (Fin 3) (Fin 3) ℝ}
    (hRd : Rd ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    0 ≤ configError Rd R ∧ configError Rd R ≤ 2 := by
  obtain ⟨x, _, hΨ, _⟩ := exists_axisAngle_configError_rotError hRd hR
  rw [hΨ]
  exact ⟨by linarith [Real.cos_le_one (euclideanNorm x)],
    by linarith [Real.neg_one_le_cos (euclideanNorm x)]⟩

/-- Exact algebraic relation between attitude tracking error and configuration error on
$\mathrm{SO}(3)$: $\|e_R\|^2 = \Psi (2 - \Psi)$. -/
theorem euclideanNorm_rotError_sq_eq_configError {Rd R : Matrix (Fin 3) (Fin 3) ℝ}
    (hRd : Rd ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    euclideanNorm (rotError Rd R) ^ 2 = configError Rd R * (2 - configError Rd R) := by
  obtain ⟨x, _, hΨ, heR⟩ := exists_axisAngle_configError_rotError hRd hR
  rw [heR, hΨ]; linear_combination Real.sin_sq_add_cos_sq (euclideanNorm x)

/-- Global lower bound on configuration error via attitude tracking error:
$\frac{1}{2}\|e_R\|^2 \le \Psi$. -/
theorem half_euclideanNorm_rotError_sq_le_configError {Rd R : Matrix (Fin 3) (Fin 3) ℝ}
    (hRd : Rd ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (1 / 2 : ℝ) * euclideanNorm (rotError Rd R) ^ 2 ≤ configError Rd R := by
  rw [euclideanNorm_rotError_sq_eq_configError hRd hR]
  nlinarith [sq_nonneg (configError Rd R)]

/-- Sublevel upper bound on configuration error via attitude tracking error: whenever
$\Psi(R_d, R) \le \psi < 2$, $\Psi(R_d, R) \le \frac{1}{2 - \psi}\|e_R\|^2$. -/
theorem configError_le_div_two_sub_mul_rotError_sq {Rd R : Matrix (Fin 3) (Fin 3) ℝ}
    (hRd : Rd ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {ψ : ℝ} (hψ : ψ < 2) (hle : configError Rd R ≤ ψ) :
    configError Rd R ≤ (1 / (2 - ψ)) * euclideanNorm (rotError Rd R) ^ 2 := by
  have hΨ_nonneg : 0 ≤ configError Rd R := (configError_nonneg_and_le_two hRd hR).1
  rw [euclideanNorm_rotError_sq_eq_configError hRd hR, one_div, le_inv_mul_iff₀ (sub_pos.mpr hψ)]
  nlinarith

/-- Combined statement of the configuration and attitude error bounds on $\mathrm{SO}(3)$:
$\|e_R\|^2 = \Psi(2 - \Psi)$, $\frac{1}{2}\|e_R\|^2 \le \Psi$, and for every $\psi \in (0, 2)$
with $\Psi \le \psi$, $\Psi \le \frac{1}{2 - \psi}\|e_R\|^2$. -/
theorem rotError_sq_and_configError_bounds {Rd R : Matrix (Fin 3) (Fin 3) ℝ}
    (hRd : Rd ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    euclideanNorm (rotError Rd R) ^ 2 = configError Rd R * (2 - configError Rd R) ∧
      (1 / 2 : ℝ) * euclideanNorm (rotError Rd R) ^ 2 ≤ configError Rd R ∧
      ∀ ψ ∈ Set.Ioo (0 : ℝ) 2, configError Rd R ≤ ψ →
        configError Rd R ≤ (1 / (2 - ψ)) * euclideanNorm (rotError Rd R) ^ 2 :=
  ⟨euclideanNorm_rotError_sq_eq_configError hRd hR,
    half_euclideanNorm_rotError_sq_le_configError hRd hR,
    fun _ hψ hle ↦ configError_le_div_two_sub_mul_rotError_sq hRd hR hψ.2 hle⟩

/-- Orthogonal-projection bound between desired and actual body upward axes $b_{3,d} = R_d e_3$
and $b_3 = R e_3$ on $\mathrm{SO}(3)$: whenever $\Psi(R_d, R) \le \psi < 2$,
$\|(b_{3,d} \cdot b_3) b_3 - b_{3,d}\| \le \sqrt{\frac{2}{2 - \psi}} \|e_R\|$. -/
theorem euclideanNorm_proj_bodyAxis3_sub_le {Rd R : Matrix (Fin 3) (Fin 3) ℝ}
    (hRd : Rd ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {ψ : ℝ} (hψ : ψ < 2) (hle : configError Rd R ≤ ψ) :
    euclideanNorm (((Rd *ᵥ e3Vec) ⬝ᵥ (R *ᵥ e3Vec)) • (R *ᵥ e3Vec) - Rd *ᵥ e3Vec) ≤
      Real.sqrt (2 / (2 - ψ)) * euclideanNorm (rotError Rd R) := by
  set b3d : Fin 3 → ℝ := Rd *ᵥ e3Vec
  set b3 : Fin 3 → ℝ := R *ᵥ e3Vec
  set A : Matrix (Fin 3) (Fin 3) ℝ := Rdᵀ * R
  have hb3d_sq : b3d ⬝ᵥ b3d = 1 := by
    rw [← euclideanNorm_sq, euclideanNorm_mulVec_of_mem_specialOrthogonalGroup hRd,
      euclideanNorm_e3Vec, one_pow]
  have hb3_sq : b3 ⬝ᵥ b3 = 1 := by
    rw [← euclideanNorm_sq, euclideanNorm_mulVec_of_mem_specialOrthogonalGroup hR,
      euclideanNorm_e3Vec, one_pow]
  have hdot_A22 : b3d ⬝ᵥ b3 = A 2 2 := by
    dsimp only [b3d, b3, A]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
  have hdiff_sq : euclideanNorm ((b3d ⬝ᵥ b3) • b3 - b3d) ^ 2 = 1 - (A 2 2) ^ 2 := by
    rw [euclideanNorm_sq]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hb3_sq, hb3d_sq,
      dotProduct_comm b3 b3d, hdot_A22, smul_eq_mul]
    ring
  obtain ⟨x, hA_rod, hΨ, _⟩ := exists_axisAngle_configError_rotError hRd hR
  have hA22_eq : 1 - (A 2 2) ^ 2 ≤ 2 * configError Rd R := by
    have hΨ_nonneg : 0 ≤ configError Rd R := (configError_nonneg_and_le_two hRd hR).1
    by_cases hx : x = 0
    · subst hx
      have hA1 : A 2 2 = 1 := by dsimp only [A]; rw [hA_rod, rodriguesMatrix_zero]; rfl
      rw [hA1, one_pow, sub_self]
      linarith
    · set r : ℝ := euclideanNorm x with hr_def
      have hr_pos : 0 < r := euclideanNorm_pos_iff.mpr hx
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      set αx : ℝ := (x 0 ^ 2 + x 1 ^ 2) / r ^ 2
      have hα_nonneg : 0 ≤ αx := div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hr2_pos.le
      have hα_le_one : αx ≤ 1 := by
        dsimp only [αx]
        rw [div_le_one hr2_pos, show r ^ 2 = x ⬝ᵥ x from euclideanNorm_sq x]
        simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, ← sq]
        linarith [sq_nonneg (x 2)]
      have hhat_22 : hatMap x 2 2 = 0 := by simp [hatMap_apply]
      have hhat2_22 : (hatMap x ^ 2) 2 2 = -(x 0 ^ 2 + x 1 ^ 2) := by
        rw [sq]
        simp only [Matrix.mul_apply, hatMap_apply, Matrix.of_apply, Fin.sum_univ_three,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring
      have hA22_val : A 2 2 = 1 - αx * configError Rd R := by
        have hrod : A 2 2 = (rodriguesMatrix x) 2 2 := by rw [← hA_rod]
        rw [hrod, rodriguesMatrix_of_ne_zero hx, ← hr_def, hΨ]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, hhat_22, hhat2_22,
          smul_eq_mul, mul_zero, add_zero]
        dsimp only [αx]
        ring
      rw [hA22_val]
      have hprod_nonneg : 0 ≤ αx * configError Rd R := mul_nonneg hα_nonneg hΨ_nonneg
      have hprod_le : αx * configError Rd R ≤ configError Rd R :=
        mul_le_of_le_one_left hΨ_nonneg hα_le_one
      nlinarith [sq_nonneg (αx * configError Rd R)]
  have hpos : 0 < 2 - ψ := sub_pos.mpr hψ
  have hΨ_bound := configError_le_div_two_sub_mul_rotError_sq hRd hR hψ hle
  have hsq_bound : euclideanNorm ((b3d ⬝ᵥ b3) • b3 - b3d) ^ 2 ≤
      (Real.sqrt (2 / (2 - ψ)) * euclideanNorm (rotError Rd R)) ^ 2 := by
    rw [hdiff_sq, mul_pow, Real.sq_sqrt (div_pos zero_lt_two hpos).le]
    calc 1 - (A 2 2) ^ 2
        ≤ 2 * configError Rd R := hA22_eq
      _ ≤ 2 * ((1 / (2 - ψ)) * euclideanNorm (rotError Rd R) ^ 2) :=
          mul_le_mul_of_nonneg_left hΨ_bound zero_le_two
      _ = (2 / (2 - ψ)) * euclideanNorm (rotError Rd R) ^ 2 := by ring
  have hrhs_nonneg : 0 ≤ Real.sqrt (2 / (2 - ψ)) * euclideanNorm (rotError Rd R) :=
    mul_nonneg (Real.sqrt_nonneg _) (euclideanNorm_nonneg _)
  rwa [← Real.sqrt_sq (euclideanNorm_nonneg _), ← Real.sqrt_sq hrhs_nonneg,
    Real.sqrt_le_sqrt_iff (sq_nonneg _)]

/-- Desired-axis form of the orthogonal-projection bound: whenever `forceWellDefined Fd`,
$R \in \mathrm{SO}(3)$, and $\Psi(R_d(F_d), R) \le \psi < 2$,
$\|(b_{3,d}(F_d) \cdot R e_3) R e_3 - b_{3,d}(F_d)\| \le
\sqrt{\frac{2}{2 - \psi}} \|e_R(R_d(F_d), R)\|$. -/
theorem euclideanNorm_proj_desiredAxis3_sub_le {Fd : Fin 3 → ℝ} (hFd : forceWellDefined Fd)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {ψ : ℝ} (hψ : ψ < 2) (hle : configError (desiredAttitude Fd) R ≤ ψ) :
    euclideanNorm (((desiredAxis3 Fd ⬝ᵥ (R *ᵥ e3Vec)) • (R *ᵥ e3Vec)) - desiredAxis3 Fd) ≤
      Real.sqrt (2 / (2 - ψ)) * euclideanNorm (rotError (desiredAttitude Fd) R) := by
  simpa only [desiredAttitude_mulVec_e3] using
    euclideanNorm_proj_bodyAxis3_sub_le (desiredAttitude_mem_specialOrthogonalGroup hFd) hR hψ hle

/-- Euclidean norm bound on the thrust mismatch vector $\Delta_f$: whenever `forceWellDefined Fd`,
$R \in \mathrm{SO}(3)$, and $\Psi(R_d(F_d), R) \le \psi < 2$,
$\|\Delta_f\| \le \|F_d\| \sqrt{\frac{2}{2 - \psi}} \|e_R(R_d(F_d), R)\|$. -/
theorem euclideanNorm_thrustMismatch_le {Fd : Fin 3 → ℝ} (hFd : forceWellDefined Fd)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {ψ : ℝ} (hψ : ψ < 2) (hle : configError (desiredAttitude Fd) R ≤ ψ) :
    euclideanNorm (thrustMismatch Fd R) ≤
      euclideanNorm Fd *
        (Real.sqrt (2 / (2 - ψ)) * euclideanNorm (rotError (desiredAttitude Fd) R)) := by
  rw [thrustMismatch_def, euclideanNorm_smul, abs_of_nonneg (euclideanNorm_nonneg Fd)]
  exact mul_le_mul_of_nonneg_left (euclideanNorm_proj_desiredAxis3_sub_le hFd hR hψ hle)
    (euclideanNorm_nonneg Fd)

end

end Papers.arxiv_2405_20502
