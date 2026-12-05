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

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Papers.arxiv_2405_20502.ErrorDynamics

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.OrderClosed

/-!
# Closed-Loop Smoothness, Trajectory Jets, and Lemma 14

This module formalizes the smoothness of the desired attitude map $R_d(F)$ on the well-defined
force domain $\{F \in \mathbb{R}^3 \mid F_3 \neq -\|F\|,\ \|F\| \neq 0\}$, the state-feedback
closed-loop quadrotor differential equations and chain-rule error-dynamics bridge (Section V and
Section VI-C), and the nominal initial-condition alignment of Lemma 14 of Mohamed Serry, Haocheng
Chang, and Jun Liu, *"Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety
Guarantees"*, arXiv:2405.20502v1, under standard Lean axioms.

## Main declarations

- **Smoothness and Fréchet derivatives of `desiredAttitude`**: `isOpen_forceWellDefined`,
  `contDiffAt_desiredAttitude_entry`, `contDiffOn_desiredAttitude_entry`, `desiredAttitudeDeriv`,
  `desiredAttitudeDeriv2`, `desiredAngVel`, `desiredAngVelDeriv`,
  `desiredAttitudeDeriv_eq_mul_hatMap`, `hasDerivWithinAt_desiredAttitude`,
  `hasDerivWithinAt_desiredAttitude_kinematic`, `hasDerivWithinAt_desiredAngVel`,
  `continuousOn_desiredAngVel`.
- **Closed-loop state-feedback jets and error-dynamics bridge**: `closedLoopForceAt`,
  `closedLoopForceDerivAt`, `closedLoopForceDeriv2At`, `closedLoopDesiredAttitudeAt`,
  `closedLoopDesiredAngVelAt`, `closedLoopDesiredAngVelDerivAt`, `closedLoopThrustAt`,
  `closedLoopTorqueAt`, `hasFourContDerivsOn`, `hasFourContDerivsOn_of_contDiffOn`,
  `closedLoopQuadrotor`, `closedLoopForceDerivAt_eq_thrustMismatch`,
  `desiredForceDerivPrinted`, `desiredForceDerivPrinted_counterexample`,
  `closedLoopQuadrotor_errorDynamics`.
- **Nominal initial conditions (Lemma 14)**: `nominal_initial_attitude_and_angVel`.

## Source correspondence

- Section V (lines 422–468): closed-loop control laws `\label{eqn:f}`–`\label{eq:bd1bd2bd3}` and
  well-definedness condition `\label{eq:Well-DefinednessRequirement}`.
- Section VI-C (lines 822–859, 924–950): differentiability of $R_d$, $\omega_d$, $\dot{\omega}_d$
  with respect to $F_d$ (used in Theorem 12), and Lemma 14.
- Appendix (lines 1554–1561): proof of Lemma 14 and desired-force derivative equation
  `\label{eq:Fd_dot}`.

## Formalization Notes

- In the Appendix proof of Lemma 14 (line 1557, equation `\label{eq:Fd_dot}` of
  `arXiv:2405.20502v1`), the time derivative of $F_d(t) = -k_p e_p(t) - k_v e_v(t) + m g e_3 +
  m \ddot{p}_d(t)$ is printed as
  $\dot{F}_d(t) = -k_p e_v(t) - \frac{k_v}{m}(-k_p e_p(t) - k_v e_v(t) + \Delta_f(t)) +
  \dddot{p}_d(t)$, omitting the mass factor $m$ multiplying $\dddot{p}_d(t)$. Differentiating
  `\label{eq:Fd}` gives $+ m \dddot{p}_d(t)$ (`closedLoopForceDerivAt_eq_thrustMismatch`). For
  $m = 2$, $g = 10$, $J = I_3$, and $p_d(t) = (0, 0, t^3 / 6)$ along the exact tracking solution
  $(p, v, R, \omega) = (p_d, \dot{p}_d, I_3, 0)$ on $[0, 1]$, the true derivative is
  $\dot{F}_d(t) = (0, 0, 2)$ whereas the printed formula evaluates to $(0, 0, 1)$
  (`desiredForceDerivPrinted_counterexample`).
-/

namespace Papers.arxiv_2405_20502

open Matrix Set Function
open scoped Matrix Topology

public section

/-! ### 1. Smoothness and Fréchet Derivatives of `desiredAttitude` -/

section DesiredAttitudeSmoothness

private lemma euclideanNorm_eq_sqrt_sum3 (F : Fin 3 → ℝ) :
    euclideanNorm F = Real.sqrt (F 0 ^ 2 + F 1 ^ 2 + F 2 ^ 2) := by
  rw [euclideanNorm_eq_sqrt_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, sq]

/-- The Euclidean norm on $\mathbb{R}^3$ is continuous. -/
theorem continuous_euclideanNorm : Continuous (euclideanNorm : (Fin 3 → ℝ) → ℝ) := by
  have hfun : (euclideanNorm : (Fin 3 → ℝ) → ℝ) =
      fun F ↦ Real.sqrt (F 0 ^ 2 + F 1 ^ 2 + F 2 ^ 2) :=
    funext euclideanNorm_eq_sqrt_sum3
  rw [hfun]
  fun_prop

/-- The well-definedness locus $\{F \in \mathbb{R}^3 \mid F_3 \neq -\|F\|,\ \|F\| \neq 0\}$ is
open in $\mathbb{R}^3$. -/
theorem isOpen_forceWellDefined : IsOpen {F : Fin 3 → ℝ | forceWellDefined F} := by
  have heq : {F : Fin 3 → ℝ | forceWellDefined F} =
      (fun F : Fin 3 → ℝ ↦ euclideanNorm F + F 2) ⁻¹' Set.Ioi 0 := by
    ext F; exact forceWellDefined_iff_pos F
  rw [heq]
  exact isOpen_Ioi.preimage (continuous_euclideanNorm.add (continuous_apply 2))

private lemma sum3_sq_pos_of_ne_zero {F : Fin 3 → ℝ} (hF : F ≠ 0) :
    0 < F 0 ^ 2 + F 1 ^ 2 + F 2 ^ 2 := by
  have hpos : 0 < euclideanNorm F ^ 2 := sq_pos_of_pos (euclideanNorm_pos_iff.mpr hF)
  rwa [euclideanNorm_eq_sqrt_sum3, Real.sq_sqrt (by positivity)] at hpos

/-- The Euclidean norm is $C^\infty$ at every nonzero vector $F \in \mathbb{R}^3$. -/
theorem contDiffAt_euclideanNorm {F : Fin 3 → ℝ} (hF : F ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (euclideanNorm : (Fin 3 → ℝ) → ℝ) F := by
  have hfun : (euclideanNorm : (Fin 3 → ℝ) → ℝ) =
      fun G ↦ Real.sqrt (G 0 ^ 2 + G 1 ^ 2 + G 2 ^ 2) :=
    funext euclideanNorm_eq_sqrt_sum3
  rw [hfun]
  have hpoly : ContDiffAt ℝ (⊤ : ℕ∞) (fun G : Fin 3 → ℝ ↦ G 0 ^ 2 + G 1 ^ 2 + G 2 ^ 2) F := by
    fun_prop
  exact hpoly.sqrt (sum3_sq_pos_of_ne_zero hF).ne'

private lemma ne_zero_of_forceWellDefined {F : Fin 3 → ℝ} (hF : forceWellDefined F) :
    F ≠ 0 :=
  euclideanNorm_pos_iff.mp
    (lt_of_le_of_ne (euclideanNorm_nonneg F) ((forceWellDefined_iff.mp hF).2.symm))

/-- Each coordinate of $b_{1,d}(F)$ is $C^\infty$ on `{F | forceWellDefined F}`. -/
theorem contDiffAt_desiredAxis1_entry {F : Fin 3 → ℝ} (hF : forceWellDefined F) (i : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun G ↦ desiredAxis1 G i) F := by
  have hne0 : F ≠ 0 := ne_zero_of_forceWellDefined hF
  have hr_ne : euclideanNorm F ≠ 0 := (forceWellDefined_iff.mp hF).2
  have hs_ne : euclideanNorm F + F 2 ≠ 0 := ((forceWellDefined_iff_pos F).mp hF).ne'
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (euclideanNorm : (Fin 3 → ℝ) → ℝ) F :=
    contDiffAt_euclideanNorm hne0
  have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun G : Fin 3 → ℝ ↦ G 0) F :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).contDiffAt
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun G : Fin 3 → ℝ ↦ G 1) F :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).contDiffAt
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun G : Fin 3 → ℝ ↦ G 2) F :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).contDiffAt
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun G : Fin 3 → ℝ ↦ euclideanNorm G + G 2) F := hr.add h2
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun G : Fin 3 → ℝ ↦ (1 : ℝ) / euclideanNorm G) F :=
    contDiffAt_const.div hr hr_ne
  fin_cases i
  · have hq : ContDiffAt ℝ (⊤ : ℕ∞) (fun G : Fin 3 → ℝ ↦ G 1 ^ 2 / (euclideanNorm G + G 2)) F :=
      (h1.pow 2).div hs hs_ne
    have hfun : (fun G ↦ desiredAxis1 G 0) =
        fun G ↦ (1 / euclideanNorm G) * (G 2 + G 1 ^ 2 / (euclideanNorm G + G 2)) := by
      ext G; simp [desiredAxis1_def]
    simpa only [Fin.zero_eta, Fin.isValue, hfun] using hinv.mul (h2.add hq)
  · have hq : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun G : Fin 3 → ℝ ↦ -(G 0 * G 1) / (euclideanNorm G + G 2)) F :=
      (h0.mul h1).neg.div hs hs_ne
    have hfun : (fun G ↦ desiredAxis1 G 1) =
        fun G ↦ (1 / euclideanNorm G) * (-(G 0 * G 1) / (euclideanNorm G + G 2)) := by
      ext G; simp [desiredAxis1_def]
    simpa only [Fin.mk_one, Fin.isValue, hfun] using hinv.mul hq
  · have hfun : (fun G ↦ desiredAxis1 G 2) =
        fun G ↦ (1 / euclideanNorm G) * (-G 0) := by
      ext G; simp [desiredAxis1_def]
    simpa only [Fin.reduceFinMk, Fin.isValue, hfun] using hinv.mul h0.neg

/-- Each coordinate of $b_{2,d}(F)$ is $C^\infty$ on `{F | forceWellDefined F}`. -/
theorem contDiffAt_desiredAxis2_entry {F : Fin 3 → ℝ} (hF : forceWellDefined F) (i : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun G ↦ desiredAxis2 G i) F := by
  have hne0 : F ≠ 0 := ne_zero_of_forceWellDefined hF
  have hr_ne : euclideanNorm F ≠ 0 := (forceWellDefined_iff.mp hF).2
  have hs_ne : euclideanNorm F + F 2 ≠ 0 := ((forceWellDefined_iff_pos F).mp hF).ne'
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (euclideanNorm : (Fin 3 → ℝ) → ℝ) F :=
    contDiffAt_euclideanNorm hne0
  have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun G : Fin 3 → ℝ ↦ G 0) F :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).contDiffAt
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun G : Fin 3 → ℝ ↦ G 1) F :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).contDiffAt
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun G : Fin 3 → ℝ ↦ G 2) F :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).contDiffAt
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun G : Fin 3 → ℝ ↦ euclideanNorm G + G 2) F := hr.add h2
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun G : Fin 3 → ℝ ↦ (1 : ℝ) / euclideanNorm G) F :=
    contDiffAt_const.div hr hr_ne
  fin_cases i
  · have hq : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun G : Fin 3 → ℝ ↦ -(G 0 * G 1) / (euclideanNorm G + G 2)) F :=
      (h0.mul h1).neg.div hs hs_ne
    have hfun : (fun G ↦ desiredAxis2 G 0) =
        fun G ↦ (1 / euclideanNorm G) * (-(G 0 * G 1) / (euclideanNorm G + G 2)) := by
      ext G; simp [desiredAxis2_def]
    simpa only [Fin.zero_eta, Fin.isValue, hfun] using hinv.mul hq
  · have hq : ContDiffAt ℝ (⊤ : ℕ∞) (fun G : Fin 3 → ℝ ↦ G 0 ^ 2 / (euclideanNorm G + G 2)) F :=
      (h0.pow 2).div hs hs_ne
    have hfun : (fun G ↦ desiredAxis2 G 1) =
        fun G ↦ (1 / euclideanNorm G) * (G 2 + G 0 ^ 2 / (euclideanNorm G + G 2)) := by
      ext G; simp [desiredAxis2_def]
    simpa only [Fin.mk_one, Fin.isValue, hfun] using hinv.mul (h2.add hq)
  · have hfun : (fun G ↦ desiredAxis2 G 2) =
        fun G ↦ (1 / euclideanNorm G) * (-G 1) := by
      ext G; simp [desiredAxis2_def]
    simpa only [Fin.reduceFinMk, Fin.isValue, hfun] using hinv.mul h1.neg

/-- Each coordinate of $b_{3,d}(F)$ is $C^\infty$ at every nonzero $F \in \mathbb{R}^3$. -/
theorem contDiffAt_desiredAxis3_entry {F : Fin 3 → ℝ} (hF : F ≠ 0) (i : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun G ↦ desiredAxis3 G i) F := by
  have hr_ne : euclideanNorm F ≠ 0 := (euclideanNorm_pos_iff.mpr hF).ne'
  have hfun : (fun G ↦ desiredAxis3 G i) = fun G ↦ (1 / euclideanNorm G) * G i := by
    ext G; simp [desiredAxis3_def]
  rw [hfun]
  exact (contDiffAt_const.div (contDiffAt_euclideanNorm hF) hr_ne).mul
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).contDiffAt

/-- Each entry $(i, j)$ of $R_d(F)$ is $C^\infty$ at every $F$ with `forceWellDefined F`. -/
theorem contDiffAt_desiredAttitude_entry {F : Fin 3 → ℝ} (hF : forceWellDefined F) (i j : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun G ↦ desiredAttitude G i j) F := by
  have hne0 : F ≠ 0 := ne_zero_of_forceWellDefined hF
  fin_cases j
  · simpa only [Fin.zero_eta, Fin.isValue, desiredAttitude_apply_zero] using
      contDiffAt_desiredAxis1_entry hF i
  · simpa only [Fin.mk_one, Fin.isValue, desiredAttitude_apply_one] using
      contDiffAt_desiredAxis2_entry hF i
  · simpa only [Fin.reduceFinMk, Fin.isValue, desiredAttitude_apply_two] using
      contDiffAt_desiredAxis3_entry hne0 i

/-- Each entry $(i, j)$ of $R_d(F)$ is $C^\infty$ on `{F | forceWellDefined F}`. -/
theorem contDiffOn_desiredAttitude_entry (i j : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun G ↦ desiredAttitude G i j) {F : Fin 3 → ℝ | forceWellDefined F} :=
  isOpen_forceWellDefined.contDiffOn_iff.mpr fun _ hF ↦ contDiffAt_desiredAttitude_entry hF i j

/-- Entrywise first directional derivative of $R_d(F)$ in direction $F_1 \in \mathbb{R}^3$. -/
noncomputable def desiredAttitudeDeriv (F F1 : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun G ↦ desiredAttitude G i j) F F1

theorem desiredAttitudeDeriv_def (F F1 : Fin 3 → ℝ) :
    desiredAttitudeDeriv F F1 =
      Matrix.of fun i j ↦ fderiv ℝ (fun G ↦ desiredAttitude G i j) F F1 := by rfl

@[simp, grind =] theorem desiredAttitudeDeriv_apply (F F1 : Fin 3 → ℝ) (i j : Fin 3) :
    desiredAttitudeDeriv F F1 i j = fderiv ℝ (fun G ↦ desiredAttitude G i j) F F1 := by rfl

/-- Entrywise second directional derivative of $R_d(F)$ along jet $(F_1, F_2)$, corresponding to
$\ddot{R}_d$ when $\dot{F} = F_1$ and $\ddot{F} = F_2$. -/
noncomputable def desiredAttitudeDeriv2 (F F1 F2 : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun G ↦ fderiv ℝ (fun H ↦ desiredAttitude H i j) G) F F1 F1 +
      fderiv ℝ (fun G ↦ desiredAttitude G i j) F F2

theorem desiredAttitudeDeriv2_def (F F1 F2 : Fin 3 → ℝ) :
    desiredAttitudeDeriv2 F F1 F2 =
      Matrix.of fun i j ↦
        fderiv ℝ (fun G ↦ fderiv ℝ (fun H ↦ desiredAttitude H i j) G) F F1 F1 +
          fderiv ℝ (fun G ↦ desiredAttitude G i j) F F2 := by rfl

@[simp, grind =] theorem desiredAttitudeDeriv2_apply (F F1 F2 : Fin 3 → ℝ) (i j : Fin 3) :
    desiredAttitudeDeriv2 F F1 F2 i j =
      fderiv ℝ (fun G ↦ fderiv ℝ (fun H ↦ desiredAttitude H i j) G) F F1 F1 +
        fderiv ℝ (fun G ↦ desiredAttitude G i j) F F2 := by rfl

/-- Desired body-frame angular velocity $\omega_d = (R_d^\intercal \dot{R}_d)^\vee$ induced by
desired force $F$ and its time derivative $F_1$. -/
noncomputable def desiredAngVel (F F1 : Fin 3 → ℝ) : Fin 3 → ℝ :=
  veeMap ((desiredAttitude F)ᵀ * desiredAttitudeDeriv F F1)

theorem desiredAngVel_def (F F1 : Fin 3 → ℝ) :
    desiredAngVel F F1 = veeMap ((desiredAttitude F)ᵀ * desiredAttitudeDeriv F F1) := by rfl

/-- Time derivative $\dot{\omega}_d$ induced by desired force jet $(F, F_1, F_2)$, obtained by
differentiating $R_d^\intercal \dot{R}_d$ via the product rule inside `veeMap`. -/
noncomputable def desiredAngVelDeriv (F F1 F2 : Fin 3 → ℝ) : Fin 3 → ℝ :=
  veeMap ((desiredAttitudeDeriv F F1)ᵀ * desiredAttitudeDeriv F F1 +
    (desiredAttitude F)ᵀ * desiredAttitudeDeriv2 F F1 F2)

theorem desiredAngVelDeriv_def (F F1 F2 : Fin 3 → ℝ) :
    desiredAngVelDeriv F F1 F2 =
      veeMap ((desiredAttitudeDeriv F F1)ᵀ * desiredAttitudeDeriv F F1 +
        (desiredAttitude F)ᵀ * desiredAttitudeDeriv2 F F1 F2) := by rfl

@[simp] theorem desiredAttitudeDeriv_zero_right (F : Fin 3 → ℝ) :
    desiredAttitudeDeriv F 0 = 0 := by
  ext i j; simp [desiredAttitudeDeriv_apply]

@[simp] theorem desiredAttitudeDeriv2_zero_right (F : Fin 3 → ℝ) :
    desiredAttitudeDeriv2 F 0 0 = 0 := by
  ext i j; simp [desiredAttitudeDeriv2_apply]

@[simp] theorem desiredAngVel_zero_right (F : Fin 3 → ℝ) :
    desiredAngVel F 0 = 0 := by
  simp [desiredAngVel_def]

@[simp] theorem desiredAngVelDeriv_zero_right (F : Fin 3 → ℝ) :
    desiredAngVelDeriv F 0 0 = 0 := by
  simp [desiredAngVelDeriv_def]

/-- Continuity of each entry of $R_d$ on `{F | forceWellDefined F}`. -/
theorem continuousOn_desiredAttitude_entry (i j : Fin 3) :
    ContinuousOn (fun G ↦ desiredAttitude G i j) {F : Fin 3 → ℝ | forceWellDefined F} :=
  (contDiffOn_desiredAttitude_entry i j).continuousOn

/-- Joint continuity of `(F, F1) ↦ desiredAttitudeDeriv F F1 i j` on
`{F | forceWellDefined F} ×ˢ univ`. -/
theorem continuousOn_desiredAttitudeDeriv_entry (i j : Fin 3) :
    ContinuousOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ desiredAttitudeDeriv p.1 p.2 i j)
      ({F : Fin 3 → ℝ | forceWellDefined F} ×ˢ univ) := by
  rintro ⟨F, F1⟩ ⟨hF, _⟩
  have hcd := contDiffAt_desiredAttitude_entry hF i j
  have hdf : ContinuousAt (fderiv ℝ (fun G ↦ desiredAttitude G i j)) F :=
    hcd.continuousAt_fderiv (by decide)
  exact ((hdf.comp continuousAt_fst).clm_apply continuousAt_snd).continuousWithinAt

/-- Joint continuity of `(F, F1) ↦ desiredAngVel F F1` on
`{F | forceWellDefined F} ×ˢ univ`. -/
theorem continuousOn_desiredAngVel :
    ContinuousOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ desiredAngVel p.1 p.2)
      ({F : Fin 3 → ℝ | forceWellDefined F} ×ˢ univ) := by
  have hentry : ∀ i j, ContinuousOn
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        ((desiredAttitude p.1)ᵀ * desiredAttitudeDeriv p.1 p.2) i j)
      ({F : Fin 3 → ℝ | forceWellDefined F} ×ˢ univ) := fun i j ↦ by
    have hterm (k : Fin 3) : ContinuousOn
        (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
          desiredAttitude p.1 k i * desiredAttitudeDeriv p.1 p.2 k j)
        ({F : Fin 3 → ℝ | forceWellDefined F} ×ˢ univ) :=
      ((continuousOn_desiredAttitude_entry k i).comp
        (continuousOn_fst (s := {F : Fin 3 → ℝ | forceWellDefined F} ×ˢ univ))
        (fun _ hp ↦ hp.1)).fun_mul (continuousOn_desiredAttitudeDeriv_entry k j)
    have hsum : ContinuousOn
        (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
          desiredAttitude p.1 0 i * desiredAttitudeDeriv p.1 p.2 0 j +
          desiredAttitude p.1 1 i * desiredAttitudeDeriv p.1 p.2 1 j +
          desiredAttitude p.1 2 i * desiredAttitudeDeriv p.1 p.2 2 j)
        ({F : Fin 3 → ℝ | forceWellDefined F} ×ˢ univ) :=
      ((hterm 0).fun_add (hterm 1)).fun_add (hterm 2)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] using hsum
  rw [continuousOn_pi]
  intro k; fin_cases k
  · simpa only [Fin.zero_eta, Fin.isValue, desiredAngVel_def, veeMap_zero_apply] using
      (hentry 1 2).fun_neg
  · simpa only [Fin.mk_one, Fin.isValue, desiredAngVel_def, veeMap_one_apply] using hentry 0 2
  · simpa only [Fin.reduceFinMk, Fin.isValue, desiredAngVel_def, veeMap_two_apply] using
      (hentry 0 1).fun_neg

/-- Joint continuity of `(F, F1, F2) ↦ desiredAttitudeDeriv2 F F1 F2 i j` on
`{F | forceWellDefined F} ×ˢ univ`. -/
theorem continuousOn_desiredAttitudeDeriv2_entry (i j : Fin 3) :
    ContinuousOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        desiredAttitudeDeriv2 p.1 p.2.1 p.2.2 i j)
      ({F : Fin 3 → ℝ | forceWellDefined F} ×ˢ univ) := by
  rintro ⟨F, F1, F2⟩ ⟨hF, _⟩
  have hcd := contDiffAt_desiredAttitude_entry hF i j
  have hdf1 : ContinuousAt (fderiv ℝ (fun G ↦ desiredAttitude G i j)) F :=
    hcd.continuousAt_fderiv (by decide)
  have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ (fun G ↦ desiredAttitude G i j)) F :=
    hcd.fderiv_right (m := 1) (by decide)
  have hdf2 : ContinuousAt (fderiv ℝ (fun G ↦ fderiv ℝ (fun H ↦ desiredAttitude H i j) G)) F :=
    hcd1.continuousAt_fderiv one_ne_zero
  have hp1 : ContinuousAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.1)
      (F, F1, F2) := continuousAt_fst
  have hp21 : ContinuousAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.2.1)
      (F, F1, F2) := continuousAt_fst.comp continuousAt_snd
  have hp22 : ContinuousAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.2.2)
      (F, F1, F2) := continuousAt_snd.comp continuousAt_snd
  have ht1 : ContinuousAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      fderiv ℝ (fun G ↦ fderiv ℝ (fun H ↦ desiredAttitude H i j) G) p.1 p.2.1 p.2.1)
      (F, F1, F2) :=
    ((hdf2.comp hp1).clm_apply hp21).clm_apply hp21
  have ht2 : ContinuousAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      fderiv ℝ (fun G ↦ desiredAttitude G i j) p.1 p.2.2) (F, F1, F2) :=
    (hdf1.comp hp1).clm_apply hp22
  exact (ht1.add ht2).continuousWithinAt

/-- Joint continuity of `(F, F1, F2) ↦ desiredAngVelDeriv F F1 F2` on
`{F | forceWellDefined F} ×ˢ univ`. -/
theorem continuousOn_desiredAngVelDeriv :
    ContinuousOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        desiredAngVelDeriv p.1 p.2.1 p.2.2)
      ({F : Fin 3 → ℝ | forceWellDefined F} ×ˢ univ) := by
  let S : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    {F : Fin 3 → ℝ | forceWellDefined F} ×ˢ univ
  have hp21 : ContinuousOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ (p.1, p.2.1)) S :=
    continuousOn_fst.prodMk (continuousOn_fst.comp continuousOn_snd (mapsTo_univ _ _))
  have hd1 : ∀ i j, ContinuousOn
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ desiredAttitudeDeriv p.1 p.2.1 i j)
      S := fun i j ↦
    (continuousOn_desiredAttitudeDeriv_entry i j).comp hp21 fun _ hp ↦ ⟨hp.1, mem_univ _⟩
  have hentry : ∀ i j, ContinuousOn
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        ((desiredAttitudeDeriv p.1 p.2.1)ᵀ * desiredAttitudeDeriv p.1 p.2.1 +
          (desiredAttitude p.1)ᵀ * desiredAttitudeDeriv2 p.1 p.2.1 p.2.2) i j) S := fun i j ↦ by
    have ht1 (k : Fin 3) : ContinuousOn
        (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
          desiredAttitudeDeriv p.1 p.2.1 k i * desiredAttitudeDeriv p.1 p.2.1 k j) S :=
      (hd1 k i).fun_mul (hd1 k j)
    have ht2 (k : Fin 3) : ContinuousOn
        (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
          desiredAttitude p.1 k i * desiredAttitudeDeriv2 p.1 p.2.1 p.2.2 k j) S :=
      ((continuousOn_desiredAttitude_entry k i).comp (continuousOn_fst (s := S))
        (fun _ hp ↦ hp.1)).fun_mul (continuousOn_desiredAttitudeDeriv2_entry k j)
    have hsum := (((ht1 0).fun_add (ht1 1)).fun_add (ht1 2)).fun_add
      (((ht2 0).fun_add (ht2 1)).fun_add (ht2 2))
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three] using hsum
  rw [continuousOn_pi]
  intro k; fin_cases k
  · simpa only [Fin.zero_eta, Fin.isValue, desiredAngVelDeriv_def, veeMap_zero_apply] using
      (hentry 1 2).fun_neg
  · simpa only [Fin.mk_one, Fin.isValue, desiredAngVelDeriv_def, veeMap_one_apply] using
      hentry 0 2
  · simpa only [Fin.reduceFinMk, Fin.isValue, desiredAngVelDeriv_def, veeMap_two_apply] using
      (hentry 0 1).fun_neg

/-- Chain rule for `desiredAttitude` along any differentiable force curve `F`. -/
theorem hasDerivWithinAt_desiredAttitude {I : Set ℝ} {t : ℝ} {F F1 : ℝ → Fin 3 → ℝ}
    (hF : forceWellDefined (F t)) (hFd : HasDerivWithinAt F (F1 t) I t) :
    ∀ i j, HasDerivWithinAt (fun s ↦ desiredAttitude (F s) i j)
      (desiredAttitudeDeriv (F t) (F1 t) i j) I t := by
  intro i j
  have hdiff : DifferentiableAt ℝ (fun G ↦ desiredAttitude G i j) (F t) :=
    (contDiffAt_desiredAttitude_entry hF i j).differentiableAt (by decide)
  exact hdiff.hasFDerivAt.comp_hasDerivWithinAt t hFd

/-- Skew-symmetry of $R_d(F)^\intercal D R_d(F)[F_1]$ whenever `forceWellDefined F` holds. -/
theorem transpose_desiredAttitude_mul_deriv_skew {F : Fin 3 → ℝ} (hF : forceWellDefined F)
    (F1 : Fin 3 → ℝ) :
    ((desiredAttitude F)ᵀ * desiredAttitudeDeriv F F1)ᵀ =
      -((desiredAttitude F)ᵀ * desiredAttitudeDeriv F F1) := by
  let γ : ℝ → Fin 3 → ℝ := fun s ↦ F + s • F1
  have hγ0 : γ 0 = F := by simp [γ]
  have hγ_deriv : HasDerivAt γ F1 0 := by
    simpa [γ] using (hasDerivAt_id (0 : ℝ)).smul_const F1 |>.const_add F
  have hγ_cont : Continuous γ := by dsimp only [γ]; fun_prop
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), forceWellDefined (γ s) := by
    have hmem : {G : Fin 3 → ℝ | forceWellDefined G} ∈ 𝓝 (γ 0) :=
      isOpen_forceWellDefined.mem_nhds (by rwa [hγ0])
    exact hγ_cont.continuousAt.preimage_mem_nhds hmem
  ext i j
  have hconst_ev : (fun s ↦ ((desiredAttitude (γ s))ᵀ * desiredAttitude (γ s)) i j) =ᶠ[𝓝 0]
      fun _ ↦ ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
    filter_upwards [hev] with s hs
    have hSO := desiredAttitude_mem_specialOrthogonalGroup hs
    rw [(Matrix.mem_orthogonalGroup_iff' _ _).mp hSO.1]
  have hderiv_zero : HasDerivAt
      (fun s ↦ ((desiredAttitude (γ s))ᵀ * desiredAttitude (γ s)) i j) 0 0 :=
    (hasDerivAt_const 0 ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).congr_of_eventuallyEq hconst_ev
  have hentry_deriv : ∀ a b, HasDerivAt (fun s ↦ desiredAttitude (γ s) a b)
      (desiredAttitudeDeriv F F1 a b) 0 := fun a b ↦ by
    have h := (hasDerivWithinAt_desiredAttitude (I := univ) (t := 0) (F := γ)
      (F1 := fun _ ↦ F1) (by rwa [hγ0]) hγ_deriv.hasDerivWithinAt a b).hasDerivAt Filter.univ_mem
    simpa [hγ0] using h
  have hprod_deriv : HasDerivAt
      (fun s ↦ ((desiredAttitude (γ s))ᵀ * desiredAttitude (γ s)) i j)
      (((desiredAttitudeDeriv F F1)ᵀ * desiredAttitude F +
        (desiredAttitude F)ᵀ * desiredAttitudeDeriv F F1) i j) 0 := by
    have hterm (k : Fin 3) : HasDerivAt
        (fun s ↦ desiredAttitude (γ s) k i * desiredAttitude (γ s) k j)
        (desiredAttitudeDeriv F F1 k i * desiredAttitude F k j +
          desiredAttitude F k i * desiredAttitudeDeriv F F1 k j) 0 := by
      simpa only [hγ0] using (hentry_deriv k i).fun_mul (hentry_deriv k j)
    have hsum : HasDerivAt
        (fun s ↦ ∑ k : Fin 3, desiredAttitude (γ s) k i * desiredAttitude (γ s) k j)
        (∑ k : Fin 3, (desiredAttitudeDeriv F F1 k i * desiredAttitude F k j +
          desiredAttitude F k i * desiredAttitudeDeriv F F1 k j)) 0 :=
      HasDerivAt.fun_sum fun k _ ↦ hterm k
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
      Finset.sum_add_distrib] using hsum
  have hsum_zero := hprod_deriv.unique hderiv_zero
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.add_apply,
    Matrix.neg_apply] at hsum_zero ⊢
  linarith

/-- Kinematic factorization $D R_d(F)[F_1] = R_d(F) \widehat{\omega_d(F, F_1)}$ whenever
`forceWellDefined F` holds. -/
theorem desiredAttitudeDeriv_eq_mul_hatMap {F : Fin 3 → ℝ} (hF : forceWellDefined F)
    (F1 : Fin 3 → ℝ) :
    desiredAttitudeDeriv F F1 = desiredAttitude F * hatMap (desiredAngVel F F1) := by
  have hSO := desiredAttitude_mem_specialOrthogonalGroup hF
  have hRRt : desiredAttitude F * (desiredAttitude F)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp hSO.1
  rw [desiredAngVel_def, hatMap_veeMap (transpose_desiredAttitude_mul_deriv_skew hF F1),
    ← Matrix.mul_assoc, hRRt, one_mul]

/-- Kinematic chain rule for `desiredAttitude` along any differentiable force curve `F`. -/
theorem hasDerivWithinAt_desiredAttitude_kinematic {I : Set ℝ} {t : ℝ} {F F1 : ℝ → Fin 3 → ℝ}
    (hF : forceWellDefined (F t)) (hFd : HasDerivWithinAt F (F1 t) I t) :
    ∀ i j, HasDerivWithinAt (fun s ↦ desiredAttitude (F s) i j)
      ((desiredAttitude (F t) * hatMap (desiredAngVel (F t) (F1 t))) i j) I t := by
  intro i j
  exact (hasDerivWithinAt_desiredAttitude hF hFd i j).congr_deriv
    (congrFun₂ (desiredAttitudeDeriv_eq_mul_hatMap hF (F1 t)) i j)

/-- Second-order chain rule for `desiredAttitudeDeriv` along a twice-differentiable force
curve. -/
theorem hasDerivWithinAt_desiredAttitudeDeriv {I : Set ℝ} {t : ℝ} {F F1 F2 : ℝ → Fin 3 → ℝ}
    (hF : forceWellDefined (F t)) (hFd : HasDerivWithinAt F (F1 t) I t)
    (hFd1 : HasDerivWithinAt F1 (F2 t) I t) :
    ∀ i j, HasDerivWithinAt (fun s ↦ desiredAttitudeDeriv (F s) (F1 s) i j)
      (desiredAttitudeDeriv2 (F t) (F1 t) (F2 t) i j) I t := by
  intro i j
  have hcd := contDiffAt_desiredAttitude_entry hF i j
  have hdiff1 : DifferentiableAt ℝ (fderiv ℝ (fun G ↦ desiredAttitude G i j)) (F t) :=
    (hcd.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hclm : HasDerivWithinAt (fun s ↦ fderiv ℝ (fun G ↦ desiredAttitude G i j) (F s))
      (fderiv ℝ (fderiv ℝ (fun G ↦ desiredAttitude G i j)) (F t) (F1 t)) I t :=
    hdiff1.hasFDerivAt.comp_hasDerivWithinAt t hFd
  exact (hclm.clm_apply hFd1).congr_deriv
    (desiredAttitudeDeriv2_apply (F t) (F1 t) (F2 t) i j).symm

/-- Chain rule for `desiredAngVel` along a twice-differentiable force curve. -/
theorem hasDerivWithinAt_desiredAngVel {I : Set ℝ} {t : ℝ} {F F1 F2 : ℝ → Fin 3 → ℝ}
    (hF : forceWellDefined (F t)) (hFd : HasDerivWithinAt F (F1 t) I t)
    (hFd1 : HasDerivWithinAt F1 (F2 t) I t) :
    HasDerivWithinAt (fun s ↦ desiredAngVel (F s) (F1 s))
      (desiredAngVelDeriv (F t) (F1 t) (F2 t)) I t := by
  have hRd := hasDerivWithinAt_desiredAttitude hF hFd
  have hRd1 := hasDerivWithinAt_desiredAttitudeDeriv hF hFd hFd1
  have hentry : ∀ i j, HasDerivWithinAt
      (fun s ↦ ((desiredAttitude (F s))ᵀ * desiredAttitudeDeriv (F s) (F1 s)) i j)
      (((desiredAttitudeDeriv (F t) (F1 t))ᵀ * desiredAttitudeDeriv (F t) (F1 t) +
        (desiredAttitude (F t))ᵀ * desiredAttitudeDeriv2 (F t) (F1 t) (F2 t)) i j) I t := by
    intro i j
    have hsum : HasDerivWithinAt
        (fun s ↦ ∑ k : Fin 3,
          desiredAttitude (F s) k i * desiredAttitudeDeriv (F s) (F1 s) k j)
        (∑ k : Fin 3,
          (desiredAttitudeDeriv (F t) (F1 t) k i * desiredAttitudeDeriv (F t) (F1 t) k j +
            desiredAttitude (F t) k i * desiredAttitudeDeriv2 (F t) (F1 t) (F2 t) k j)) I t :=
      HasDerivWithinAt.fun_sum fun k _ ↦ (hRd k i).mul (hRd1 k j)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
      Finset.sum_add_distrib] using hsum
  rw [hasDerivWithinAt_pi]
  intro k; fin_cases k
  · simpa only [Fin.zero_eta, Fin.isValue, desiredAngVel_def, desiredAngVelDeriv_def,
      veeMap_zero_apply] using (hentry 1 2).fun_neg
  · simpa only [Fin.mk_one, Fin.isValue, desiredAngVel_def, desiredAngVelDeriv_def,
      veeMap_one_apply] using hentry 0 2
  · simpa only [Fin.reduceFinMk, Fin.isValue, desiredAngVel_def, desiredAngVelDeriv_def,
      veeMap_two_apply] using (hentry 0 1).fun_neg

end DesiredAttitudeSmoothness

/-! ### 2. Closed-Loop Jets, Trajectory Jets, and Error-Dynamics Bridge -/

section ClosedLoopJets

/-- State-feedback desired force vector $F_d$ evaluated at state $(p, v)$ and trajectory jet
$(p_d, \dot{p}_d, \ddot{p}_d)$. -/
def closedLoopForceAt (m g kp kv : ℝ) (pd0 pd1 pd2 p v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  desiredForce m g kp kv (posError p pd0) (velError v pd1) pd2

theorem closedLoopForceAt_def (m g kp kv : ℝ) (pd0 pd1 pd2 p v : Fin 3 → ℝ) :
    closedLoopForceAt m g kp kv pd0 pd1 pd2 p v =
      desiredForce m g kp kv (posError p pd0) (velError v pd1) pd2 := by rfl

@[simp, grind =] theorem closedLoopForceAt_apply (m g kp kv : ℝ) (pd0 pd1 pd2 p v : Fin 3 → ℝ)
    (i : Fin 3) :
    closedLoopForceAt m g kp kv pd0 pd1 pd2 p v i =
      -(kp * (p i - pd0 i)) - kv * (v i - pd1 i) + m * g * e3Vec i + m * pd2 i := by
  simp [closedLoopForceAt_def, desiredForce_apply, posError_apply, velError_apply]

/-- State-feedback first time derivative $\dot{F}_d$ along the closed-loop translational
dynamics. -/
noncomputable def closedLoopForceDerivAt (m g kp kv : ℝ) (pd0 pd1 pd2 pd3 p v : Fin 3 → ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  let Fd := closedLoopForceAt m g kp kv pd0 pd1 pd2 p v;
  -(kp • velError v pd1) -
    kv • (-(g • e3Vec) + (m⁻¹ * thrustControl Fd R) • (R *ᵥ e3Vec) - pd2) + m • pd3

theorem closedLoopForceDerivAt_def (m g kp kv : ℝ) (pd0 pd1 pd2 pd3 p v : Fin 3 → ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    closedLoopForceDerivAt m g kp kv pd0 pd1 pd2 pd3 p v R =
      let Fd := closedLoopForceAt m g kp kv pd0 pd1 pd2 p v;
      -(kp • velError v pd1) -
        kv • (-(g • e3Vec) + (m⁻¹ * thrustControl Fd R) • (R *ᵥ e3Vec) - pd2) + m • pd3 := by
  rfl

/-- State-feedback second time derivative $\ddot{F}_d$ along the closed-loop quadrotor
dynamics. -/
noncomputable def closedLoopForceDeriv2At (m g kp kv : ℝ) (pd0 pd1 pd2 pd3 pd4 p v : Fin 3 → ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let Fd := closedLoopForceAt m g kp kv pd0 pd1 pd2 p v
  let Fd1 := closedLoopForceDerivAt m g kp kv pd0 pd1 pd2 pd3 p v R
  let b3 := R *ᵥ e3Vec
  let b3_1 := (R * hatMap ω) *ᵥ e3Vec
  let v1 := -(g • e3Vec) + (m⁻¹ * thrustControl Fd R) • b3
  let f1 := Fd1 ⬝ᵥ b3 + Fd ⬝ᵥ b3_1
  let v2 := (m⁻¹ * f1) • b3 + (m⁻¹ * thrustControl Fd R) • b3_1;
  -(kp • (v1 - pd2)) - kv • (v2 - pd3) + m • pd4

theorem closedLoopForceDeriv2At_def (m g kp kv : ℝ) (pd0 pd1 pd2 pd3 pd4 p v : Fin 3 → ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ) :
    closedLoopForceDeriv2At m g kp kv pd0 pd1 pd2 pd3 pd4 p v R ω =
      let Fd := closedLoopForceAt m g kp kv pd0 pd1 pd2 p v
      let Fd1 := closedLoopForceDerivAt m g kp kv pd0 pd1 pd2 pd3 p v R
      let b3 := R *ᵥ e3Vec
      let b3_1 := (R * hatMap ω) *ᵥ e3Vec
      let v1 := -(g • e3Vec) + (m⁻¹ * thrustControl Fd R) • b3
      let f1 := Fd1 ⬝ᵥ b3 + Fd ⬝ᵥ b3_1
      let v2 := (m⁻¹ * f1) • b3 + (m⁻¹ * thrustControl Fd R) • b3_1;
      -(kp • (v1 - pd2)) - kv • (v2 - pd3) + m • pd4 := by rfl

/-- State-feedback desired attitude matrix $R_d(F_d)$. -/
noncomputable def closedLoopDesiredAttitudeAt (m g kp kv : ℝ) (pd0 pd1 pd2 p v : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  desiredAttitude (closedLoopForceAt m g kp kv pd0 pd1 pd2 p v)

theorem closedLoopDesiredAttitudeAt_def (m g kp kv : ℝ) (pd0 pd1 pd2 p v : Fin 3 → ℝ) :
    closedLoopDesiredAttitudeAt m g kp kv pd0 pd1 pd2 p v =
      desiredAttitude (closedLoopForceAt m g kp kv pd0 pd1 pd2 p v) := by rfl

/-- State-feedback desired angular velocity $\omega_d(F_d, \dot{F}_d)$. -/
noncomputable def closedLoopDesiredAngVelAt (m g kp kv : ℝ) (pd0 pd1 pd2 pd3 p v : Fin 3 → ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  desiredAngVel (closedLoopForceAt m g kp kv pd0 pd1 pd2 p v)
    (closedLoopForceDerivAt m g kp kv pd0 pd1 pd2 pd3 p v R)

theorem closedLoopDesiredAngVelAt_def (m g kp kv : ℝ) (pd0 pd1 pd2 pd3 p v : Fin 3 → ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    closedLoopDesiredAngVelAt m g kp kv pd0 pd1 pd2 pd3 p v R =
      desiredAngVel (closedLoopForceAt m g kp kv pd0 pd1 pd2 p v)
        (closedLoopForceDerivAt m g kp kv pd0 pd1 pd2 pd3 p v R) := by rfl

/-- State-feedback desired angular acceleration $\dot{\omega}_d(F_d, \dot{F}_d, \ddot{F}_d)$. -/
noncomputable def closedLoopDesiredAngVelDerivAt (m g kp kv : ℝ)
    (pd0 pd1 pd2 pd3 pd4 p v : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  desiredAngVelDeriv (closedLoopForceAt m g kp kv pd0 pd1 pd2 p v)
    (closedLoopForceDerivAt m g kp kv pd0 pd1 pd2 pd3 p v R)
    (closedLoopForceDeriv2At m g kp kv pd0 pd1 pd2 pd3 pd4 p v R ω)

theorem closedLoopDesiredAngVelDerivAt_def (m g kp kv : ℝ)
    (pd0 pd1 pd2 pd3 pd4 p v : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ) :
    closedLoopDesiredAngVelDerivAt m g kp kv pd0 pd1 pd2 pd3 pd4 p v R ω =
      desiredAngVelDeriv (closedLoopForceAt m g kp kv pd0 pd1 pd2 p v)
        (closedLoopForceDerivAt m g kp kv pd0 pd1 pd2 pd3 p v R)
        (closedLoopForceDeriv2At m g kp kv pd0 pd1 pd2 pd3 pd4 p v R ω) := by rfl

/-- State-feedback total thrust $f = F_d \cdot (R e_3)$. -/
def closedLoopThrustAt (m g kp kv : ℝ) (pd0 pd1 pd2 p v : Fin 3 → ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  thrustControl (closedLoopForceAt m g kp kv pd0 pd1 pd2 p v) R

theorem closedLoopThrustAt_def (m g kp kv : ℝ) (pd0 pd1 pd2 p v : Fin 3 → ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    closedLoopThrustAt m g kp kv pd0 pd1 pd2 p v R =
      thrustControl (closedLoopForceAt m g kp kv pd0 pd1 pd2 p v) R := by rfl

/-- State-feedback geometric control torque $\tau$. -/
noncomputable def closedLoopTorqueAt (m g : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kp kv kR kω : ℝ) (pd0 pd1 pd2 pd3 pd4 p v : Fin 3 → ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  torqueControl J kR kω
    (closedLoopDesiredAttitudeAt m g kp kv pd0 pd1 pd2 p v) R ω
    (closedLoopDesiredAngVelAt m g kp kv pd0 pd1 pd2 pd3 p v R)
    (closedLoopDesiredAngVelDerivAt m g kp kv pd0 pd1 pd2 pd3 pd4 p v R ω)

theorem closedLoopTorqueAt_def (m g : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kp kv kR kω : ℝ) (pd0 pd1 pd2 pd3 pd4 p v : Fin 3 → ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ) :
    closedLoopTorqueAt m g J kp kv kR kω pd0 pd1 pd2 pd3 pd4 p v R ω =
      torqueControl J kR kω
        (closedLoopDesiredAttitudeAt m g kp kv pd0 pd1 pd2 p v) R ω
        (closedLoopDesiredAngVelAt m g kp kv pd0 pd1 pd2 pd3 p v R)
        (closedLoopDesiredAngVelDerivAt m g kp kv pd0 pd1 pd2 pd3 pd4 p v R ω) := by rfl

/-- First within-interval derivative $\dot{p}_d$ of a desired position trajectory $p_d$ on $I$. -/
noncomputable def pdDeriv1 (I : Set ℝ) (pd : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  derivWithin pd I t

theorem pdDeriv1_def (I : Set ℝ) (pd : ℝ → Fin 3 → ℝ) (t : ℝ) :
    pdDeriv1 I pd t = derivWithin pd I t := by rfl

/-- Second within-interval derivative $\ddot{p}_d$ of a desired position trajectory $p_d$ on
$I$. -/
noncomputable def pdDeriv2 (I : Set ℝ) (pd : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  derivWithin (pdDeriv1 I pd) I t

theorem pdDeriv2_def (I : Set ℝ) (pd : ℝ → Fin 3 → ℝ) (t : ℝ) :
    pdDeriv2 I pd t = derivWithin (pdDeriv1 I pd) I t := by rfl

/-- Third within-interval derivative $\dddot{p}_d$ of a desired position trajectory $p_d$ on
$I$. -/
noncomputable def pdDeriv3 (I : Set ℝ) (pd : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  derivWithin (pdDeriv2 I pd) I t

theorem pdDeriv3_def (I : Set ℝ) (pd : ℝ → Fin 3 → ℝ) (t : ℝ) :
    pdDeriv3 I pd t = derivWithin (pdDeriv2 I pd) I t := by rfl

/-- Fourth within-interval derivative $\ddddot{p}_d$ of a desired position trajectory $p_d$ on
$I$. -/
noncomputable def pdDeriv4 (I : Set ℝ) (pd : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  derivWithin (pdDeriv3 I pd) I t

theorem pdDeriv4_def (I : Set ℝ) (pd : ℝ → Fin 3 → ℝ) (t : ℝ) :
    pdDeriv4 I pd t = derivWithin (pdDeriv3 I pd) I t := by rfl

/-- Trajectory jet predicate stating that $(p_d, p_{d,1}, p_{d,2}, p_{d,3}, p_{d,4})$ forms a
four-times continuously differentiable chain on $I$. -/
def hasFourContDerivsOn (I : Set ℝ) (pd pd1 pd2 pd3 pd4 : ℝ → Fin 3 → ℝ) : Prop :=
  (∀ t ∈ I, HasDerivWithinAt pd (pd1 t) I t) ∧
    (∀ t ∈ I, HasDerivWithinAt pd1 (pd2 t) I t) ∧
    (∀ t ∈ I, HasDerivWithinAt pd2 (pd3 t) I t) ∧
    (∀ t ∈ I, HasDerivWithinAt pd3 (pd4 t) I t) ∧
    ContinuousOn pd4 I

theorem hasFourContDerivsOn_def (I : Set ℝ) (pd pd1 pd2 pd3 pd4 : ℝ → Fin 3 → ℝ) :
    hasFourContDerivsOn I pd pd1 pd2 pd3 pd4 =
      ((∀ t ∈ I, HasDerivWithinAt pd (pd1 t) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt pd1 (pd2 t) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt pd2 (pd3 t) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt pd3 (pd4 t) I t) ∧
        ContinuousOn pd4 I) := by rfl

@[simp, grind =] theorem hasFourContDerivsOn_iff {I : Set ℝ}
    {pd pd1 pd2 pd3 pd4 : ℝ → Fin 3 → ℝ} :
    hasFourContDerivsOn I pd pd1 pd2 pd3 pd4 ↔
      (∀ t ∈ I, HasDerivWithinAt pd (pd1 t) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt pd1 (pd2 t) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt pd2 (pd3 t) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt pd3 (pd4 t) I t) ∧
        ContinuousOn pd4 I := Iff.rfl

/-- Restriction of a four-times continuously differentiable trajectory jet to a subset
$J \subseteq I$. -/
theorem hasFourContDerivsOn_mono {I J : Set ℝ} {pd pd1 pd2 pd3 pd4 : ℝ → Fin 3 → ℝ}
    (h : hasFourContDerivsOn I pd pd1 pd2 pd3 pd4) (hJI : J ⊆ I) :
    hasFourContDerivsOn J pd pd1 pd2 pd3 pd4 := by
  rcases hasFourContDerivsOn_iff.mp h with ⟨h0, h1, h2, h3, h4⟩
  exact ⟨fun t ht ↦ (h0 t (hJI ht)).mono hJI,
    fun t ht ↦ (h1 t (hJI ht)).mono hJI,
    fun t ht ↦ (h2 t (hJI ht)).mono hJI,
    fun t ht ↦ (h3 t (hJI ht)).mono hJI,
    h4.mono hJI⟩

/-- On any set $I \subseteq \mathbb{R}$ with `UniqueDiffOn ℝ I`, `ContDiffOn ℝ 4 pd I` implies
`hasFourContDerivsOn` with the canonical `derivWithin` jet `(pdDeriv1 .. pdDeriv4)`. -/
theorem hasFourContDerivsOn_of_contDiffOn {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {pd : ℝ → Fin 3 → ℝ} (hpd : ContDiffOn ℝ 4 pd I) :
    hasFourContDerivsOn I pd (pdDeriv1 I pd) (pdDeriv2 I pd) (pdDeriv3 I pd)
      (pdDeriv4 I pd) := by
  have hd0 : ∀ t ∈ I, HasDerivWithinAt pd (pdDeriv1 I pd t) I t := fun t ht ↦
    ((hpd.differentiableOn (by decide)) t ht).hasDerivWithinAt
  have hcd1 : ContDiffOn ℝ 3 (pdDeriv1 I pd) I :=
    hpd.derivWithin hI (m := 3) (by decide)
  have hd1 : ∀ t ∈ I, HasDerivWithinAt (pdDeriv1 I pd) (pdDeriv2 I pd t) I t := fun t ht ↦
    ((hcd1.differentiableOn (by decide)) t ht).hasDerivWithinAt
  have hcd2 : ContDiffOn ℝ 2 (pdDeriv2 I pd) I :=
    hcd1.derivWithin hI (m := 2) (by decide)
  have hd2 : ∀ t ∈ I, HasDerivWithinAt (pdDeriv2 I pd) (pdDeriv3 I pd t) I t := fun t ht ↦
    ((hcd2.differentiableOn (by decide)) t ht).hasDerivWithinAt
  have hcd3 : ContDiffOn ℝ 1 (pdDeriv3 I pd) I :=
    hcd2.derivWithin hI (m := 1) (by decide)
  have hd3 : ∀ t ∈ I, HasDerivWithinAt (pdDeriv3 I pd) (pdDeriv4 I pd t) I t := fun t ht ↦
    ((hcd3.differentiableOn one_ne_zero) t ht).hasDerivWithinAt
  have hcont4 : ContinuousOn (pdDeriv4 I pd) I :=
    hcd3.continuousOn_derivWithin hI le_rfl
  exact ⟨hd0, hd1, hd2, hd3, hcont4⟩

/-- Closed-loop quadrotor ODE predicate on $I$ driven by the state-feedback thrust and torque
laws associated with desired trajectory jet $(p_d, p_{d,1}, p_{d,2}, p_{d,3}, p_{d,4})$. -/
def closedLoopQuadrotor (m g : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) (kp kv kR kω : ℝ)
    (I : Set ℝ) (pd pd1 pd2 pd3 pd4 : ℝ → Fin 3 → ℝ)
    (p v : ℝ → Fin 3 → ℝ) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ω : ℝ → Fin 3 → ℝ) : Prop :=
  quadrotorODE m g J I p v R ω
    (fun t ↦ closedLoopThrustAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) (R t))
    (fun t ↦ closedLoopTorqueAt m g J kp kv kR kω
      (pd t) (pd1 t) (pd2 t) (pd3 t) (pd4 t) (p t) (v t) (R t) (ω t))

theorem closedLoopQuadrotor_def (m g : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) (kp kv kR kω : ℝ)
    (I : Set ℝ) (pd pd1 pd2 pd3 pd4 : ℝ → Fin 3 → ℝ)
    (p v : ℝ → Fin 3 → ℝ) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ω : ℝ → Fin 3 → ℝ) :
    closedLoopQuadrotor m g J kp kv kR kω I pd pd1 pd2 pd3 pd4 p v R ω =
      quadrotorODE m g J I p v R ω
        (fun t ↦ closedLoopThrustAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) (R t))
        (fun t ↦ closedLoopTorqueAt m g J kp kv kR kω
          (pd t) (pd1 t) (pd2 t) (pd3 t) (pd4 t) (p t) (v t) (R t) (ω t)) := by rfl

@[simp, grind =] theorem closedLoopQuadrotor_iff {m g : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {kp kv kR kω : ℝ} {I : Set ℝ} {pd pd1 pd2 pd3 pd4 : ℝ → Fin 3 → ℝ}
    {p v : ℝ → Fin 3 → ℝ} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω : ℝ → Fin 3 → ℝ} :
    closedLoopQuadrotor m g J kp kv kR kω I pd pd1 pd2 pd3 pd4 p v R ω ↔
      quadrotorODE m g J I p v R ω
        (fun t ↦ closedLoopThrustAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) (R t))
        (fun t ↦ closedLoopTorqueAt m g J kp kv kR kω
          (pd t) (pd1 t) (pd2 t) (pd3 t) (pd4 t) (p t) (v t) (R t) (ω t)) := Iff.rfl

/-- Exact thrust-mismatch identity for `closedLoopForceDerivAt` whenever `forceWellDefined`
holds: $\dot{F}_d = -k_p e_v - \frac{k_v}{m}(-k_p e_p - k_v e_v + \Delta_f) + m \dddot{p}_d$. -/
theorem closedLoopForceDerivAt_eq_thrustMismatch {m g kp kv : ℝ} (hm : m ≠ 0)
    {pd0 pd1 pd2 pd3 p v : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hFd : forceWellDefined (closedLoopForceAt m g kp kv pd0 pd1 pd2 p v)) :
    let Fd := closedLoopForceAt m g kp kv pd0 pd1 pd2 p v
    let ep := posError p pd0
    let ev := velError v pd1
    closedLoopForceDerivAt m g kp kv pd0 pd1 pd2 pd3 p v R =
      -(kp • ev) - (kv / m) • (-(kp • ep) - kv • ev + thrustMismatch Fd R) + m • pd3 := by
  intro Fd ep ev
  have hthrust : thrustControl Fd R • (R *ᵥ e3Vec) = Fd + thrustMismatch Fd R :=
    (sub_eq_iff_eq_add.mp (thrustControl_smul_sub_eq_thrustMismatch hFd R)).trans (add_comm _ _)
  have hacc : -(g • e3Vec) + (m⁻¹ * thrustControl Fd R) • (R *ᵥ e3Vec) - pd2 =
      m⁻¹ • (-(kp • ep) - kv • ev + thrustMismatch Fd R) := by
    rw [← smul_smul, hthrust]
    ext i
    simp only [Fd, closedLoopForceAt_apply, ep, ev, posError_apply, velError_apply,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hm]; ring
  rw [closedLoopForceDerivAt_def]
  change -(kp • ev) - kv • (-(g • e3Vec) + (m⁻¹ * thrustControl Fd R) • (R *ᵥ e3Vec) - pd2) +
    m • pd3 = _
  rw [hacc, smul_smul, div_eq_mul_inv]

/-- Formula for $\dot{F}_d(t)$ printed in the Appendix proof of Lemma 14,
which omits the mass factor $m$ multiplying $\dddot{p}_d(t)$. -/
noncomputable def desiredForceDerivPrinted (m kp kv : ℝ) (ep ev pd3 : Fin 3 → ℝ)
    (Δf : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(kp • ev) - (kv / m) • (-(kp • ep) - kv • ev + Δf) + pd3

theorem desiredForceDerivPrinted_def (m kp kv : ℝ) (ep ev pd3 Δf : Fin 3 → ℝ) :
    desiredForceDerivPrinted m kp kv ep ev pd3 Δf =
      -(kp • ev) - (kv / m) • (-(kp • ep) - kv • ev + Δf) + pd3 := by rfl

/-- Time derivative of `closedLoopForceAt` along a `closedLoopQuadrotor` trajectory. -/
theorem hasDerivWithinAt_closedLoopForce {m g : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {kp kv kR kω : ℝ} {I : Set ℝ} {pd pd1 pd2 pd3 pd4 p v : ℝ → Fin 3 → ℝ}
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω : ℝ → Fin 3 → ℝ}
    (hODE : closedLoopQuadrotor m g J kp kv kR kω I pd pd1 pd2 pd3 pd4 p v R ω)
    (hpd : hasFourContDerivsOn I pd pd1 pd2 pd3 pd4) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt
      (fun s ↦ closedLoopForceAt m g kp kv (pd s) (pd1 s) (pd2 s) (p s) (v s))
      (closedLoopForceDerivAt m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t) (p t) (v t) (R t))
      I t := by
  rcases quadrotorODE_iff.mp (closedLoopQuadrotor_iff.mp hODE) with ⟨_, hp_d, hv_d, _, _⟩
  rcases hasFourContDerivsOn_iff.mp hpd with ⟨hpd_d, hpd1_d, hpd2_d, _, _⟩
  have hep : HasDerivWithinAt (fun s ↦ posError (p s) (pd s)) (velError (v t) (pd1 t)) I t :=
    hasDerivWithinAt_posError (hp_d t ht) (hpd_d t ht)
  have hev : HasDerivWithinAt (fun s ↦ velError (v s) (pd1 s))
      (-(g • e3Vec) + (m⁻¹ * closedLoopThrustAt m g kp kv (pd t) (pd1 t) (pd2 t)
        (p t) (v t) (R t)) • (R t *ᵥ e3Vec) - pd2 t) I t := by
    have hfun : (fun s ↦ velError (v s) (pd1 s)) = fun s ↦ v s - pd1 s :=
      funext fun s ↦ velError_def _ _
    rw [hfun]; exact (hv_d t ht).fun_sub (hpd1_d t ht)
  have hfun : (fun s ↦ closedLoopForceAt m g kp kv (pd s) (pd1 s) (pd2 s) (p s) (v s)) =
      fun s ↦ -(kp • posError (p s) (pd s)) - kv • velError (v s) (pd1 s) +
        (m * g) • e3Vec + m • pd2 s := by
    ext s i; simp [closedLoopForceAt_apply, posError_apply, velError_apply]
  rw [hfun, closedLoopForceDerivAt_def]
  have hconst : HasDerivWithinAt (fun _ : ℝ ↦ (m * g) • e3Vec) 0 I t :=
    hasDerivWithinAt_const t I ((m * g) • e3Vec)
  exact ((((hep.const_smul kp).fun_neg.fun_sub (hev.const_smul kv)).fun_add hconst).fun_add
    ((hpd2_d t ht).const_smul m)).congr_deriv (by
      simp [closedLoopForceAt_def, closedLoopThrustAt_def])

/-- Second time derivative of `closedLoopForceAt` along a `closedLoopQuadrotor` trajectory. -/
theorem hasDerivWithinAt_closedLoopForceDeriv {m g : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {kp kv kR kω : ℝ} {I : Set ℝ} {pd pd1 pd2 pd3 pd4 p v : ℝ → Fin 3 → ℝ}
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω : ℝ → Fin 3 → ℝ}
    (hODE : closedLoopQuadrotor m g J kp kv kR kω I pd pd1 pd2 pd3 pd4 p v R ω)
    (hpd : hasFourContDerivsOn I pd pd1 pd2 pd3 pd4) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt
      (fun s ↦ closedLoopForceDerivAt m g kp kv (pd s) (pd1 s) (pd2 s) (pd3 s)
        (p s) (v s) (R s))
      (closedLoopForceDeriv2At m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t) (pd4 t)
        (p t) (v t) (R t) (ω t)) I t := by
  rcases quadrotorODE_iff.mp (closedLoopQuadrotor_iff.mp hODE) with ⟨_, hp_d, hv_d, hR_d, _⟩
  rcases hasFourContDerivsOn_iff.mp hpd with ⟨hpd_d, hpd1_d, hpd2_d, hpd3_d, _⟩
  have hFd := hasDerivWithinAt_closedLoopForce hODE hpd ht
  have hev : HasDerivWithinAt (fun s ↦ velError (v s) (pd1 s))
      (-(g • e3Vec) + (m⁻¹ * closedLoopThrustAt m g kp kv (pd t) (pd1 t) (pd2 t)
        (p t) (v t) (R t)) • (R t *ᵥ e3Vec) - pd2 t) I t := by
    have hfun : (fun s ↦ velError (v s) (pd1 s)) = fun s ↦ v s - pd1 s :=
      funext fun s ↦ velError_def _ _
    rw [hfun]; exact (hv_d t ht).fun_sub (hpd1_d t ht)
  have hb3 : HasDerivWithinAt (fun s ↦ R s *ᵥ e3Vec) ((R t * hatMap (ω t)) *ᵥ e3Vec) I t := by
    rw [hasDerivWithinAt_pi]; intro i
    have hsum : HasDerivWithinAt (fun s ↦ ∑ j : Fin 3, R s i j * e3Vec j)
        (∑ j : Fin 3, (R t * hatMap (ω t)) i j * e3Vec j) I t :=
      HasDerivWithinAt.fun_sum fun j _ ↦ (hR_d t ht i j).mul_const (e3Vec j)
    simpa only [Matrix.mulVec, dotProduct] using hsum
  have hf_dot : HasDerivWithinAt
      (fun s ↦ closedLoopThrustAt m g kp kv (pd s) (pd1 s) (pd2 s) (p s) (v s) (R s))
      (closedLoopForceDerivAt m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t) (p t) (v t) (R t) ⬝ᵥ
          (R t *ᵥ e3Vec) +
        closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) ⬝ᵥ
          ((R t * hatMap (ω t)) *ᵥ e3Vec)) I t := by
    have hFd_coord : ∀ k, HasDerivWithinAt
        (fun s ↦ closedLoopForceAt m g kp kv (pd s) (pd1 s) (pd2 s) (p s) (v s) k)
        (closedLoopForceDerivAt m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t) (p t) (v t) (R t) k)
        I t := hasDerivWithinAt_pi.mp hFd
    have hb3_coord : ∀ k, HasDerivWithinAt (fun s ↦ (R s *ᵥ e3Vec) k)
        (((R t * hatMap (ω t)) *ᵥ e3Vec) k) I t := hasDerivWithinAt_pi.mp hb3
    have hterm (k : Fin 3) : HasDerivWithinAt
        (fun s ↦ closedLoopForceAt m g kp kv (pd s) (pd1 s) (pd2 s) (p s) (v s) k *
          (R s *ᵥ e3Vec) k)
        (closedLoopForceDerivAt m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t) (p t) (v t) (R t) k *
            (R t *ᵥ e3Vec) k +
          closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) k *
            ((R t * hatMap (ω t)) *ᵥ e3Vec) k) I t :=
      (hFd_coord k).mul (hb3_coord k)
    have hsum : HasDerivWithinAt
        (fun s ↦ ∑ k : Fin 3,
          closedLoopForceAt m g kp kv (pd s) (pd1 s) (pd2 s) (p s) (v s) k * (R s *ᵥ e3Vec) k)
        (∑ k : Fin 3,
          (closedLoopForceDerivAt m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t) (p t) (v t) (R t) k *
              (R t *ᵥ e3Vec) k +
            closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) k *
              ((R t * hatMap (ω t)) *ᵥ e3Vec) k)) I t :=
      HasDerivWithinAt.fun_sum fun k _ ↦ hterm k
    have hsum' := hsum.congr_deriv (Finset.sum_add_distrib)
    simpa only [closedLoopThrustAt_def, thrustControl_def, dotProduct] using hsum'
  have hmul_b3 : HasDerivWithinAt
      (fun s ↦ (m⁻¹ * closedLoopThrustAt m g kp kv (pd s) (pd1 s) (pd2 s) (p s) (v s) (R s)) •
        (R s *ᵥ e3Vec))
      ((m⁻¹ * (closedLoopForceDerivAt m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t)
          (p t) (v t) (R t) ⬝ᵥ (R t *ᵥ e3Vec) +
        closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) ⬝ᵥ
          ((R t * hatMap (ω t)) *ᵥ e3Vec))) • (R t *ᵥ e3Vec) +
        (m⁻¹ * closedLoopThrustAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) (R t)) •
          ((R t * hatMap (ω t)) *ᵥ e3Vec)) I t :=
    ((hf_dot.const_mul m⁻¹).smul hb3).congr_deriv (add_comm _ _)
  have hacc : HasDerivWithinAt
      (fun s ↦ -(g • e3Vec) + (m⁻¹ * closedLoopThrustAt m g kp kv (pd s) (pd1 s) (pd2 s)
        (p s) (v s) (R s)) • (R s *ᵥ e3Vec) - pd2 s)
      ((m⁻¹ * (closedLoopForceDerivAt m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t)
          (p t) (v t) (R t) ⬝ᵥ (R t *ᵥ e3Vec) +
        closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) ⬝ᵥ
          ((R t * hatMap (ω t)) *ᵥ e3Vec))) • (R t *ᵥ e3Vec) +
        (m⁻¹ * closedLoopThrustAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) (R t)) •
          ((R t * hatMap (ω t)) *ᵥ e3Vec) - pd3 t) I t :=
    (((hasDerivWithinAt_const t I (-(g • e3Vec))).fun_add hmul_b3).fun_sub
      (hpd2_d t ht)).congr_deriv (by simp)
  have hfun : (fun s ↦ closedLoopForceDerivAt m g kp kv (pd s) (pd1 s) (pd2 s) (pd3 s)
      (p s) (v s) (R s)) =
      fun s ↦ -(kp • velError (v s) (pd1 s)) -
        kv • (-(g • e3Vec) + (m⁻¹ * closedLoopThrustAt m g kp kv (pd s) (pd1 s) (pd2 s)
          (p s) (v s) (R s)) • (R s *ᵥ e3Vec) - pd2 s) + m • pd3 s := by
    ext s i
    simp [closedLoopForceDerivAt_def, closedLoopThrustAt_def]
  rw [hfun, closedLoopForceDeriv2At_def]
  exact ((((hev.const_smul kp).fun_neg.fun_sub (hacc.const_smul kv)).fun_add
    ((hpd3_d t ht).const_smul m))).congr_deriv (by simp [closedLoopThrustAt_def])

/-- Kinematic derivative of `closedLoopDesiredAttitudeAt` along a `closedLoopQuadrotor`
trajectory. -/
theorem hasDerivWithinAt_closedLoopDesiredAttitude {m g : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {kp kv kR kω : ℝ} {I : Set ℝ} {pd pd1 pd2 pd3 pd4 p v : ℝ → Fin 3 → ℝ}
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω : ℝ → Fin 3 → ℝ}
    (hODE : closedLoopQuadrotor m g J kp kv kR kω I pd pd1 pd2 pd3 pd4 p v R ω)
    (hpd : hasFourContDerivsOn I pd pd1 pd2 pd3 pd4) {t : ℝ} (ht : t ∈ I)
    (hFd : forceWellDefined (closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t))) :
    ∀ i j, HasDerivWithinAt
      (fun s ↦ closedLoopDesiredAttitudeAt m g kp kv (pd s) (pd1 s) (pd2 s) (p s) (v s) i j)
      ((closedLoopDesiredAttitudeAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) *
        hatMap (closedLoopDesiredAngVelAt m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t)
          (p t) (v t) (R t))) i j) I t := by
  intro i j
  have h := hasDerivWithinAt_desiredAttitude_kinematic
    (F1 := fun s ↦ closedLoopForceDerivAt m g kp kv (pd s) (pd1 s) (pd2 s) (pd3 s)
      (p s) (v s) (R s)) hFd (hasDerivWithinAt_closedLoopForce hODE hpd ht) i j
  simpa only [closedLoopDesiredAttitudeAt_def, closedLoopDesiredAngVelAt_def] using h

/-- Time derivative of `closedLoopDesiredAngVelAt` along a `closedLoopQuadrotor` trajectory. -/
theorem hasDerivWithinAt_closedLoopDesiredAngVel {m g : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {kp kv kR kω : ℝ} {I : Set ℝ} {pd pd1 pd2 pd3 pd4 p v : ℝ → Fin 3 → ℝ}
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω : ℝ → Fin 3 → ℝ}
    (hODE : closedLoopQuadrotor m g J kp kv kR kω I pd pd1 pd2 pd3 pd4 p v R ω)
    (hpd : hasFourContDerivsOn I pd pd1 pd2 pd3 pd4) {t : ℝ} (ht : t ∈ I)
    (hFd : forceWellDefined (closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t))) :
    HasDerivWithinAt
      (fun s ↦ closedLoopDesiredAngVelAt m g kp kv (pd s) (pd1 s) (pd2 s) (pd3 s)
        (p s) (v s) (R s))
      (closedLoopDesiredAngVelDerivAt m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t) (pd4 t)
        (p t) (v t) (R t) (ω t)) I t := by
  have h := hasDerivWithinAt_desiredAngVel
    (F1 := fun s ↦ closedLoopForceDerivAt m g kp kv (pd s) (pd1 s) (pd2 s) (pd3 s)
      (p s) (v s) (R s))
    (F2 := fun s ↦ closedLoopForceDeriv2At m g kp kv (pd s) (pd1 s) (pd2 s) (pd3 s) (pd4 s)
      (p s) (v s) (R s) (ω s))
    hFd (hasDerivWithinAt_closedLoopForce hODE hpd ht)
    (hasDerivWithinAt_closedLoopForceDeriv hODE hpd ht)
  simpa only [closedLoopDesiredAngVelAt_def, closedLoopDesiredAngVelDerivAt_def] using h

/-- **Closed-loop error-dynamics bridge**: every `closedLoopQuadrotor` solution with `0 < m`,
`J.PosDef`, `hasFourContDerivsOn`, and `forceWellDefined (Fd t)` satisfies the five geometric
error-dynamics differential equations of Proposition 1 (`errorDynamics_evolution`). -/
theorem closedLoopQuadrotor_errorDynamics {m g kp kv kR kω : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hm : 0 < m) (hJ : J.PosDef) {I : Set ℝ}
    {pd pd1 pd2 pd3 pd4 p v : ℝ → Fin 3 → ℝ} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {ω : ℝ → Fin 3 → ℝ}
    (hODE : closedLoopQuadrotor m g J kp kv kR kω I pd pd1 pd2 pd3 pd4 p v R ω)
    (hpd : hasFourContDerivsOn I pd pd1 pd2 pd3 pd4)
    (hFd_wd : ∀ t ∈ I,
      forceWellDefined (closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t))) :
    let Fd := fun t ↦ closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t)
    let Rd := fun t ↦ closedLoopDesiredAttitudeAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t)
    let ωd := fun t ↦
      closedLoopDesiredAngVelAt m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t) (p t) (v t) (R t)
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
  intro Fd Rd ωd
  rcases hasFourContDerivsOn_iff.mp hpd with ⟨hpd_d, hpd1_d, _, _, _⟩
  exact errorDynamics_evolution hm hJ (closedLoopQuadrotor_iff.mp hODE)
    (fun _ _ ↦ rfl) hFd_wd (fun _ _ ↦ rfl) hpd_d hpd1_d
    (fun t ht ↦ hasDerivWithinAt_closedLoopDesiredAttitude hODE hpd ht (hFd_wd t ht))
    (fun t ht ↦ hasDerivWithinAt_closedLoopDesiredAngVel hODE hpd ht (hFd_wd t ht))

private lemma desiredAttitudeDeriv_e3Vec {c : ℝ} (hc : 0 < c) (d : ℝ) :
    desiredAttitudeDeriv (c • e3Vec) (d • e3Vec) = 0 := by
  ext i j
  let γ : ℝ → Fin 3 → ℝ := fun s ↦ (c + s * d) • e3Vec
  have hγ0 : γ 0 = c • e3Vec := by simp [γ]
  have hγ_deriv : HasDerivAt γ (d • e3Vec) 0 := by
    have hs : HasDerivAt (fun s : ℝ ↦ c + s * d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
    exact (hs.smul_const e3Vec).congr_deriv (by simp)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < c + s * d := by
    have hcont : Continuous (fun s : ℝ ↦ c + s * d) := by fun_prop
    exact hcont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by simpa using hc))
  have hconst_ev : (fun s ↦ desiredAttitude (γ s) i j) =ᶠ[𝓝 0]
      fun _ ↦ ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
    filter_upwards [hev] with s hs
    simp only [γ, desiredAttitude_smul_pos hs e3Vec, desiredAttitude_e3Vec]
  have hderiv0 : HasDerivAt (fun s ↦ desiredAttitude (γ s) i j) 0 0 :=
    (hasDerivAt_const 0 ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).congr_of_eventuallyEq hconst_ev
  have hwd : forceWellDefined (γ 0) := by
    rw [hγ0]; exact forceWellDefined_of_pos_third (by simpa using hc)
  have hchain : HasDerivAt (fun s ↦ desiredAttitude (γ s) i j)
      (desiredAttitudeDeriv (c • e3Vec) (d • e3Vec) i j) 0 := by
    have h := (hasDerivWithinAt_desiredAttitude (I := univ) (t := 0) (F := γ)
      (F1 := fun _ ↦ d • e3Vec) hwd hγ_deriv.hasDerivWithinAt i j).hasDerivAt Filter.univ_mem
    simpa only [hγ0] using h
  exact (hchain.unique hderiv0).trans rfl

private lemma desiredAttitudeDeriv2_e3Vec_zero {c : ℝ} (hc : 0 < c) (d1 : ℝ) :
    desiredAttitudeDeriv2 (c • e3Vec) (d1 • e3Vec) 0 = 0 := by
  ext i j
  let F : ℝ → Fin 3 → ℝ := fun s ↦ (c + s * d1) • e3Vec
  let F1 : ℝ → Fin 3 → ℝ := fun _ ↦ d1 • e3Vec
  have hF0 : F 0 = c • e3Vec := by simp [F]
  have hF_deriv : HasDerivAt F (d1 • e3Vec) 0 := by
    have hs : HasDerivAt (fun s : ℝ ↦ c + s * d1) d1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d1).const_add c
    exact (hs.smul_const e3Vec).congr_deriv (by simp)
  have hF1_deriv : HasDerivAt F1 (0 : Fin 3 → ℝ) 0 := hasDerivAt_const 0 (d1 • e3Vec)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < c + s * d1 := by
    have hcont : Continuous (fun s : ℝ ↦ c + s * d1) := by fun_prop
    exact hcont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by simpa using hc))
  have hconst_ev : (fun s ↦ desiredAttitudeDeriv (F s) (F1 s) i j) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hev] with s hs
    simp only [F, F1, desiredAttitudeDeriv_e3Vec hs d1, Matrix.zero_apply]
  have hderiv0 : HasDerivAt (fun s ↦ desiredAttitudeDeriv (F s) (F1 s) i j) 0 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hconst_ev
  have hwd : forceWellDefined (F 0) := by
    rw [hF0]; exact forceWellDefined_of_pos_third (by simpa using hc)
  have hchain : HasDerivAt (fun s ↦ desiredAttitudeDeriv (F s) (F1 s) i j)
      (desiredAttitudeDeriv2 (c • e3Vec) (d1 • e3Vec) 0 i j) 0 := by
    have h := (hasDerivWithinAt_desiredAttitudeDeriv (I := univ) (t := 0) (F := F) (F1 := F1)
      (F2 := fun _ ↦ 0) hwd hF_deriv.hasDerivWithinAt hF1_deriv.hasDerivWithinAt i j).hasDerivAt
      Filter.univ_mem
    simpa only [hF0, F1] using h
  exact hchain.unique hderiv0

/-- **Counterexample to printed `\label{eq:Fd_dot}` (`main.tex:1557`)**: for $m = 2$, $g = 10$,
$J = I_3$, and $p_d(t) = (0, 0, t^3 / 6)$ on $[0, 1]$, the exact tracking trajectory
$(p, v, R, \omega) = (p_d, \dot{p}_d, I_3, 0)$ solves `closedLoopQuadrotor`, yet
`desiredForceDerivPrinted` evaluates to $(0, 0, 1)$ whereas the true derivative of $F_d(t)$ is
$(0, 0, 2)$. -/
theorem desiredForceDerivPrinted_counterexample :
    let m : ℝ := 2
    let g : ℝ := 10
    let J : Matrix (Fin 3) (Fin 3) ℝ := 1
    let I : Set ℝ := Set.Icc 0 1
    let pd : ℝ → Fin 3 → ℝ := fun t ↦ ![0, 0, t ^ 3 / 6]
    let pd1 : ℝ → Fin 3 → ℝ := fun t ↦ ![0, 0, t ^ 2 / 2]
    let pd2 : ℝ → Fin 3 → ℝ := fun t ↦ ![0, 0, t]
    let pd3 : ℝ → Fin 3 → ℝ := fun _ ↦ ![0, 0, 1]
    let pd4 : ℝ → Fin 3 → ℝ := fun _ ↦ 0
    let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    let ω : ℝ → Fin 3 → ℝ := fun _ ↦ 0
    let Fd := fun t ↦ closedLoopForceAt m g 1 1 (pd t) (pd1 t) (pd2 t) (pd t) (pd1 t)
    let Fd1 := fun t ↦
      closedLoopForceDerivAt m g 1 1 (pd t) (pd1 t) (pd2 t) (pd3 t) (pd t) (pd1 t) (R t)
    let Fd1_printed := fun t ↦
      desiredForceDerivPrinted m 1 1 (posError (pd t) (pd t)) (velError (pd1 t) (pd1 t)) (pd3 t)
        (thrustMismatch (Fd t) (R t))
    hasFourContDerivsOn I pd pd1 pd2 pd3 pd4 ∧
      closedLoopQuadrotor m g J 1 1 1 1 I pd pd1 pd2 pd3 pd4 pd pd1 R ω ∧
      (∀ t ∈ I, forceWellDefined (Fd t)) ∧
      (∀ t ∈ I, HasDerivWithinAt Fd (Fd1 t) I t) ∧
      Fd1 0 = ![0, 0, 2] ∧
      Fd1_printed 0 = ![0, 0, 1] ∧
      ¬ HasDerivWithinAt Fd (Fd1_printed 0) I 0 := by
  intro m g J I pd pd1 pd2 pd3 pd4 R ω Fd Fd1 Fd1_printed
  have hpd : hasFourContDerivsOn I pd pd1 pd2 pd3 pd4 := by
    refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_, continuousOn_const⟩
    · rw [hasDerivWithinAt_pi]; intro i; fin_cases i
      · simpa [pd, pd1] using hasDerivWithinAt_const t I (0 : ℝ)
      · simpa [pd, pd1] using hasDerivWithinAt_const t I (0 : ℝ)
      · have h := ((hasDerivAt_pow 3 t).div_const 6).hasDerivWithinAt (s := I)
        refine h.congr_deriv ?_
        simp [pd1]; ring
    · rw [hasDerivWithinAt_pi]; intro i; fin_cases i
      · simpa [pd1, pd2] using hasDerivWithinAt_const t I (0 : ℝ)
      · simpa [pd1, pd2] using hasDerivWithinAt_const t I (0 : ℝ)
      · have h := ((hasDerivAt_pow 2 t).div_const 2).hasDerivWithinAt (s := I)
        refine h.congr_deriv ?_
        simp [pd2]
    · rw [hasDerivWithinAt_pi]; intro i; fin_cases i
      · simpa [pd2, pd3] using hasDerivWithinAt_const t I (0 : ℝ)
      · simpa [pd2, pd3] using hasDerivWithinAt_const t I (0 : ℝ)
      · simpa [pd2, pd3] using (hasDerivAt_id' t).hasDerivWithinAt (s := I)
    · rw [hasDerivWithinAt_pi]; intro i; fin_cases i
      · simpa [pd3, pd4] using hasDerivWithinAt_const t I (0 : ℝ)
      · simpa [pd3, pd4] using hasDerivWithinAt_const t I (0 : ℝ)
      · simpa [pd3, pd4] using hasDerivWithinAt_const t I (1 : ℝ)
  have hFd_eq : ∀ t : ℝ, Fd t = (20 + 2 * t) • e3Vec := fun t ↦ by
    ext i; fin_cases i <;> simp [Fd, m, g, pd, pd1, pd2, e3Vec_def]; ring
  have hFd_pos : ∀ t ∈ I, 0 < 20 + 2 * t := fun t ht ↦ by linarith [ht.1]
  have hFd_wd : ∀ t ∈ I, forceWellDefined (Fd t) := fun t ht ↦ by
    rw [hFd_eq t]; exact forceWellDefined_of_pos_third (by simpa using hFd_pos t ht)
  have hRd_eq : ∀ t ∈ I,
      closedLoopDesiredAttitudeAt m g 1 1 (pd t) (pd1 t) (pd2 t) (pd t) (pd1 t) = 1 := by
    intro t ht
    rw [closedLoopDesiredAttitudeAt_def]
    change desiredAttitude (Fd t) = 1
    rw [hFd_eq t, desiredAttitude_smul_pos (hFd_pos t ht) e3Vec, desiredAttitude_e3Vec]
  have hthrust_eq : ∀ t : ℝ,
      closedLoopThrustAt m g 1 1 (pd t) (pd1 t) (pd2 t) (pd t) (pd1 t) (R t) = 20 + 2 * t := by
    intro t
    rw [closedLoopThrustAt_def, thrustControl_def]
    change Fd t ⬝ᵥ (R t *ᵥ e3Vec) = 20 + 2 * t
    rw [hFd_eq t]
    simp [R, dotProduct, Fin.sum_univ_three, e3Vec_def]
  have hFd1_eq : ∀ t : ℝ, Fd1 t = (2 : ℝ) • e3Vec := fun t ↦ by
    ext i; fin_cases i <;>
      simp [Fd1, closedLoopForceDerivAt_def, ← closedLoopThrustAt_def, hthrust_eq t,
        R, m, g, pd1, pd2, pd3, e3Vec_def]; ring
  have hFd2_eq : ∀ t : ℝ,
      closedLoopForceDeriv2At m g 1 1 (pd t) (pd1 t) (pd2 t) (pd3 t) (pd4 t)
        (pd t) (pd1 t) (R t) (ω t) = 0 := fun t ↦ by
    rw [closedLoopForceDeriv2At_def]
    dsimp only
    rw [← closedLoopThrustAt_def, hthrust_eq t]
    change -((1 : ℝ) • (-(g • e3Vec) + (m⁻¹ * (20 + 2 * t)) • (R t *ᵥ e3Vec) - pd2 t)) -
      (1 : ℝ) • ((m⁻¹ * (Fd1 t ⬝ᵥ (R t *ᵥ e3Vec) +
          Fd t ⬝ᵥ ((R t * hatMap (ω t)) *ᵥ e3Vec))) • (R t *ᵥ e3Vec) +
        (m⁻¹ * (20 + 2 * t)) • ((R t * hatMap (ω t)) *ᵥ e3Vec) - pd3 t) + m • pd4 t = 0
    rw [hFd_eq t, hFd1_eq t]
    ext i; fin_cases i <;>
      simp [R, ω, m, g, pd2, pd3, pd4, e3Vec_def, dotProduct, Fin.sum_univ_three]; ring
  have hωd_eq : ∀ t ∈ I,
      closedLoopDesiredAngVelAt m g 1 1 (pd t) (pd1 t) (pd2 t) (pd3 t) (pd t) (pd1 t) (R t) =
        0 := fun t ht ↦ by
    rw [closedLoopDesiredAngVelAt_def, desiredAngVel_def]
    change veeMap ((desiredAttitude (Fd t))ᵀ * desiredAttitudeDeriv (Fd t) (Fd1 t)) = 0
    rw [hFd_eq t, hFd1_eq t, desiredAttitudeDeriv_e3Vec (hFd_pos t ht) 2, mul_zero, veeMap_zero]
  have hωd_dot_eq : ∀ t ∈ I,
      closedLoopDesiredAngVelDerivAt m g 1 1 (pd t) (pd1 t) (pd2 t) (pd3 t) (pd4 t)
        (pd t) (pd1 t) (R t) (ω t) = 0 := fun t ht ↦ by
    rw [closedLoopDesiredAngVelDerivAt_def, desiredAngVelDeriv_def]
    change veeMap ((desiredAttitudeDeriv (Fd t) (Fd1 t))ᵀ * desiredAttitudeDeriv (Fd t) (Fd1 t) +
      (desiredAttitude (Fd t))ᵀ *
        desiredAttitudeDeriv2 (Fd t) (Fd1 t) (closedLoopForceDeriv2At m g 1 1 (pd t) (pd1 t)
          (pd2 t) (pd3 t) (pd4 t) (pd t) (pd1 t) (R t) (ω t))) = 0
    rw [hFd_eq t, hFd1_eq t, hFd2_eq t, desiredAttitudeDeriv_e3Vec (hFd_pos t ht) 2,
      desiredAttitudeDeriv2_e3Vec_zero (hFd_pos t ht) 2]
    simp
  have hODE : closedLoopQuadrotor m g J 1 1 1 1 I pd pd1 pd2 pd3 pd4 pd pd1 R ω := by
    rw [closedLoopQuadrotor_iff, quadrotorODE_iff]
    refine ⟨fun t _ ↦ Submonoid.one_mem _, hpd.1, fun t ht ↦ ?_, fun t _ i j ↦ ?_, fun t ht ↦ ?_⟩
    · refine (hpd.2.1 t ht).congr_deriv ?_
      ext i; fin_cases i <;>
        simp [hthrust_eq t, R, m, g, pd2, e3Vec_def]; ring
    · simp only [R, ω, hatMap_zero, mul_zero, Matrix.zero_apply]
      exact hasDerivWithinAt_const t I _
    · have hτ : closedLoopTorqueAt m g J 1 1 1 1 (pd t) (pd1 t) (pd2 t) (pd3 t) (pd4 t)
          (pd t) (pd1 t) (R t) (ω t) = 0 := by
        rw [closedLoopTorqueAt_def, hRd_eq t ht, hωd_eq t ht, hωd_dot_eq t ht, torqueControl_def]
        simp [R, ω]
      rw [hτ]
      simp [ω, hasDerivWithinAt_const]
  have hderiv_Fd : ∀ t ∈ I, HasDerivWithinAt Fd (Fd1 t) I t :=
    fun t ht ↦ hasDerivWithinAt_closedLoopForce hODE hpd ht
  have hFd1_0 : Fd1 0 = ![0, 0, 2] := by
    rw [hFd1_eq 0]; ext i; fin_cases i <;> simp [e3Vec_def]
  have hΔf0 : thrustMismatch (Fd 0) (R 0) = 0 := by
    rw [thrustMismatch_def, hFd_eq 0, desiredAxis3_def]
    simp [R, dotProduct, Fin.sum_univ_three, e3Vec_def]
  have hFd1p_0 : Fd1_printed 0 = ![0, 0, 1] := by
    simp only [Fd1_printed, desiredForceDerivPrinted_def, posError_self, velError_self, hΔf0]
    ext i; fin_cases i <;> simp [pd3]
  have hnot : ¬ HasDerivWithinAt Fd (Fd1_printed 0) I 0 := by
    intro hbad
    have huniq : Fd1_printed 0 = Fd1 0 :=
      (uniqueDiffOn_Icc (zero_lt_one' ℝ) 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _
        hbad (hderiv_Fd 0 ⟨le_rfl, zero_le_one⟩)
    have h2 : (Fd1_printed 0) 2 = (Fd1 0) 2 := congrFun huniq 2
    rw [hFd1p_0, hFd1_0] at h2
    norm_num at h2
  exact ⟨hpd, hODE, hFd_wd, hderiv_Fd, hFd1_0, hFd1p_0, hnot⟩

end ClosedLoopJets

/-! ### 3. Nominal Initial Attitude and Angular Velocity (Lemma 14) -/

section NominalInitialConditions

/-- **Lemma 14**: if $m > 0$, $g > 0$,
$p_d(0) = p_0$, $\dot{p}_d(0) = v_0$, $\ddot{p}_d(0) = 0_3$, $\dddot{p}_d(0) = 0_3$, and
$(R_0, \omega_0) = (I_3, 0_3)$, then $F_d(0) = m g e_3$ is well-defined, $R_d(0) = R_0 = I_3$,
$\dot{F}_d(0) = 0_3$, $\omega_d(0) = \omega_0 = 0_3$, and all tracking errors vanish at $t = 0$. -/
theorem nominal_initial_attitude_and_angVel {m g kp kv : ℝ} (hm : 0 < m) (hg : 0 < g)
    {pd0 pd1 pd2 pd3 p0 v0 ω0 : Fin 3 → ℝ} {R0 : Matrix (Fin 3) (Fin 3) ℝ}
    (hp0 : pd0 = p0) (hv0 : pd1 = v0) (ha0 : pd2 = 0) (hj0 : pd3 = 0)
    (hR0 : R0 = 1) (hω0 : ω0 = 0) :
    let Fd0 := closedLoopForceAt m g kp kv pd0 pd1 pd2 p0 v0
    let Rd0 := closedLoopDesiredAttitudeAt m g kp kv pd0 pd1 pd2 p0 v0
    let Fd1_0 := closedLoopForceDerivAt m g kp kv pd0 pd1 pd2 pd3 p0 v0 R0
    let ωd0 := closedLoopDesiredAngVelAt m g kp kv pd0 pd1 pd2 pd3 p0 v0 R0
    Fd0 = (m * g) • e3Vec ∧
      forceWellDefined Fd0 ∧
      Rd0 = R0 ∧
      Fd1_0 = 0 ∧
      ωd0 = ω0 ∧
      posError p0 pd0 = 0 ∧
      velError v0 pd1 = 0 ∧
      configError Rd0 R0 = 0 ∧
      rotError Rd0 R0 = 0 ∧
      angVelError Rd0 R0 ωd0 ω0 = 0 := by
  intro Fd0 Rd0 Fd1_0 ωd0
  subst hp0 hv0 ha0 hj0 hR0 hω0
  have hFd0 : Fd0 = (m * g) • e3Vec := by
    dsimp only [Fd0]
    ext i
    simp [closedLoopForceAt_apply]
  have hFd0_wd : forceWellDefined Fd0 := by
    rw [hFd0]
    apply forceWellDefined_of_pos_third
    simp [mul_pos hm hg]
  have hRd0 : Rd0 = 1 := by
    dsimp only [Rd0]
    rw [closedLoopDesiredAttitudeAt_def]
    change desiredAttitude Fd0 = 1
    rw [hFd0, desiredAttitude_smul_pos (mul_pos hm hg) e3Vec, desiredAttitude_e3Vec]
  have hthrust0 : thrustControl Fd0 1 = m * g := by
    rw [thrustControl_def, hFd0, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul,
      ← euclideanNorm_sq, euclideanNorm_e3Vec]
    ring
  have hFd1_0 : Fd1_0 = 0 := by
    dsimp only [Fd1_0]
    rw [closedLoopForceDerivAt_def]
    change -(kp • velError pd1 pd1) -
      kv • (-(g • e3Vec) +
        (m⁻¹ * thrustControl Fd0 1) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ e3Vec) - 0) +
      m • 0 = 0
    rw [hthrust0, Matrix.one_mulVec, ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
    ext i; simp
  have hωd0 : ωd0 = 0 := by
    dsimp only [ωd0]
    rw [closedLoopDesiredAngVelAt_def]
    change desiredAngVel Fd0 Fd1_0 = 0
    rw [hFd1_0, desiredAngVel_zero_right]
  refine ⟨hFd0, hFd0_wd, hRd0, hFd1_0, hωd0, posError_self pd0, velError_self pd1, ?_, ?_, ?_⟩
  · rw [hRd0]; exact configError_self (Submonoid.one_mem _)
  · rw [hRd0]; exact rotError_self 1
  · rw [hRd0, hωd0]; exact angVelError_self (Submonoid.one_mem _) 0

end NominalInitialConditions

end

end Papers.arxiv_2405_20502
