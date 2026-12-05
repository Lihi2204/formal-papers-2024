module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Zhang, "Model Predictive Control for
   T-S Fuzzy Markovian Jump Systems Using Dynamic Prediction Optimization", arXiv:2408.14759
   (v1), https://arxiv.org/abs/2408.14759. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2408_14759.Stability

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Illustrative Single-Link Robot Arm Example and Non-Degenerate DPO-MPC Witness (Section 5)

This module formalizes Section 5 of the paper under standard Lean axioms:

1. The 4-mode, 2-rule, 2-state, 1-input discretized single-link robot arm T-S fuzzy Markovian jump
   system (`robotArmFMJS`) with its transition probability matrix in `Matrix.rowStochastic`,
   sector-nonlinearity fuzzy membership functions (`robotArmTheta`), exact nonlinear T-S fuzzy
   dynamics equivalence (`robotArmFMJS_stepState_eq_nonlinear`), membership weight validity on
   $|x_1| \le 3$ (`isMembershipWeight_robotArmTheta_of_abs_le`) and at `robotArmX0`
   (`isMembershipWeight_robotArmTheta_x0`), hard input and state constraints (`robotArmUMax`,
   `robotArmXMax`, `robotArmPhi`), initial condition (`robotArmX0`, `robotArmMode0`), stage-cost
   weights (`robotArmS`, `robotArmR`), and offline **OP2** terminal feedback gains (`robotArmK`).
2. A fully verified, non-degenerate 2-mode ($N = 2$), 2-rule ($t = v = 2$), 2-state ($n_x = 2$),
   2-input ($n_u = 2$) DPO-MPC synthesis witness (`benchmarkSynthesis`) with non-uniform Markov
   transition matrix `benchmarkP` and strictly nonzero plant and dynamic controller matrices
   ($A, B, K, \mathcal{C}, \mathcal{A}_\eta \ne 0$). It witnesses joint non-vacuity of **OP2**,
   **OP3**, **OP4**, and `DPOMPCSynthesis`, strict feasible-region expansion
   $\Sigma_{x, \imath} \subsetneq \Sigma_{x\xi, \imath}$ (analogous to Figure 1), and all
   stochastic Theorem 1 guarantees on the canonical path measure `benchmarkFMJS.modeLaw`.

## Main declarations

* `robotArmG`, `robotArmL`, `robotArmViscousR`, `robotArmT`, `robotArmBeta`, `robotArmMass`,
  `robotArmInertia`, `robotArmP`, `robotArmP_mem_rowStochastic`, `robotArmA`, `robotArmB`,
  `robotArmFMJS`, `robotArmTheta1`, `robotArmTheta2`, `robotArmTheta`,
  `robotArmFMJS_stepState_eq_nonlinear`, `isMembershipWeight_robotArmTheta_of_bounds`,
  `isMembershipWeight_robotArmTheta_of_abs_le`, `isMembershipWeight_robotArmTheta_x0`,
  `robotArmUMax`, `robotArmXMax`, `robotArmPhi`, `satisfiesInputConstraint_robotArmUMax_iff`,
  `satisfiesStateConstraint_robotArmPhi_iff`, `robotArmX0`, `robotArmMode0`,
  `robotArmX0_satisfiesStateConstraint`, `robotArmS`, `robotArmR`, `robotArmK`: Section 5
  single-link robot arm system.
* `benchmarkP`, `benchmarkFMJS`, `benchmarkController`, `benchmark_op2_feasible`,
  `benchmark_op3_feasible`, `benchmark_op4_feasible`, `benchmarkSynthesis`,
  `benchmark_pathwise_contractivity`, `benchmark_strict_feasible_region_expansion`,
  `benchmark_theorem1_verification`: Non-degenerate $N = 2, t = 2, v = 2, n_x = 2, n_u = 2$
  joint synthesis witness exercising strict feasible-region expansion and all stochastic Theorem 1
  guarantees.

## Source correspondence

* Section 5.1 (lines 611–649): `robotArmG`, `robotArmL`, `robotArmViscousR`, `robotArmT`,
  `robotArmBeta`, `robotArmMass`, `robotArmInertia`, `robotArmP`, `robotArmA`, `robotArmB`,
  `robotArmFMJS`, `robotArmTheta1`, `robotArmTheta2`, `robotArmTheta`,
  `robotArmFMJS_stepState_eq_nonlinear`, `isMembershipWeight_robotArmTheta_of_abs_le`,
  `isMembershipWeight_robotArmTheta_x0`, `robotArmUMax`, `robotArmXMax`, `robotArmPhi`,
  `robotArmX0`, `robotArmMode0`, `robotArmS`, `robotArmR`.
* Section 5.2 (lines 650–671, Figure 1): `robotArmK`, `benchmarkSynthesis`,
  `benchmark_strict_feasible_region_expansion`.
* Section 5.3 (lines 673–700): `benchmark_theorem1_verification` (empirical MATLAB/YALMIP
  Monte Carlo trajectories and solver timing benchmarks in Table 1 and
  Figures 2–5 are outside symbolic proof scope).
-/

@[expose] public section

namespace Papers.arxiv_2408_14759

open Matrix BigOperators MeasureTheory

/-! ### 1. Section 5: Discretized Single-Link Robot Arm System Example -/

/-- Gravitational acceleration $g = 9.81$ in the single-link robot arm example. -/
def robotArmG : ℝ := 9.81
theorem robotArmG_def : robotArmG = 9.81 := rfl
/-- Arm length $L = 0.5$ in the single-link robot arm example. -/
def robotArmL : ℝ := 0.5
theorem robotArmL_def : robotArmL = 0.5 := rfl
/-- Viscous friction coefficient $R = 2$ in the single-link robot arm example. -/
def robotArmViscousR : ℝ := 2
theorem robotArmViscousR_def : robotArmViscousR = 2 := rfl
/-- Euler discretization sampling period $T = 0.1$ in the single-link robot arm example. -/
def robotArmT : ℝ := 0.1
theorem robotArmT_def : robotArmT = 0.1 := rfl
/-- Sector nonlinearity parameter $\beta = 10^{-2} / \pi$ in the single-link robot arm example. -/
noncomputable def robotArmBeta : ℝ := (1e-2 : ℝ) / Real.pi

theorem robotArmBeta_pos : 0 < robotArmBeta :=
  div_pos (by norm_num) Real.pi_pos

theorem robotArmBeta_lt_one : robotArmBeta < 1 := by
  rw [robotArmBeta, div_lt_one Real.pi_pos]
  linarith [Real.two_le_pi]

/-- Mode-dependent payload masses $M_1 = 1, M_2 = 5, M_3 = 10, M_4 = 15$ across the 4 Markovian
operational modes. -/
def robotArmMass : Fin 4 → ℝ := ![1, 5, 10, 15]
theorem robotArmMass_def : robotArmMass = ![1, 5, 10, 15] := rfl
/-- Mode-dependent moments of inertia $J_1 = 1, J_2 = 5, J_3 = 10, J_4 = 15$ across the 4
Markovian operational modes. -/
def robotArmInertia : Fin 4 → ℝ := ![1, 5, 10, 15]
theorem robotArmInertia_def : robotArmInertia = ![1, 5, 10, 15] := rfl

/-- All 4 mode payload masses of the robot arm system are strictly positive. -/
theorem robotArmMass_pos (i : Fin 4) : 0 < robotArmMass i := by
  fin_cases i <;> norm_num [robotArmMass]

/-- All 4 mode moments of inertia of the robot arm system are strictly positive. -/
theorem robotArmInertia_pos (i : Fin 4) : 0 < robotArmInertia i := by
  fin_cases i <;> norm_num [robotArmInertia]

/-- All 4 mode moments of inertia of the robot arm system are nonzero. -/
theorem robotArmInertia_ne_zero (i : Fin 4) : robotArmInertia i ≠ 0 :=
  ne_of_gt (robotArmInertia_pos i)

/-- The $4 \times 4$ Markov jump transition probability matrix $\mathbb{P}$ of the single-link
robot arm system. -/
def robotArmP : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0.2, 0.25, 0.4, 0.15],
              ![0.1, 0.2, 0.3, 0.4],
              ![0.3, 0.2, 0.4, 0.1],
              ![0.4, 0.2, 0.2, 0.2]]

theorem robotArmP_def :
    robotArmP = Matrix.of ![![0.2, 0.25, 0.4, 0.15],
                           ![0.1, 0.2, 0.3, 0.4],
                           ![0.3, 0.2, 0.4, 0.1],
                           ![0.4, 0.2, 0.2, 0.2]] := rfl

/-- Verification that `robotArmP` belongs to `Matrix.rowStochastic ℝ (Fin 4)` (all 16 entries
are nonnegative and all 4 rows sum to $1$). -/
theorem robotArmP_mem_rowStochastic : robotArmP ∈ Matrix.rowStochastic ℝ (Fin 4) := by
  refine ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [robotArmP]
  · ext i; fin_cases i <;> norm_num [robotArmP, mulVec, dotProduct, Fin.sum_univ_four]

/-- Discretized state transition matrices $A_{\imath, \hbar} \in \mathbb{R}^{2 \times 2}$ of the
single-link robot arm system for Plant Rule 1 ($\hbar = 0$, $x_s(1)$ about $0$ rad) and Plant
Rule 2 ($\hbar = 1$, $x_s(1)$ about $\pm \pi$ rad). -/
noncomputable def robotArmA (i : Fin 4) (ħ : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if ħ = 0 then
    Matrix.of
      ![![1, robotArmT],
        ![-(robotArmT * robotArmMass i * robotArmG * robotArmL / robotArmInertia i),
          1 - robotArmT * robotArmViscousR / robotArmInertia i]]
  else
    Matrix.of
      ![![1, robotArmT],
        ![-(robotArmBeta * robotArmT * robotArmMass i * robotArmG * robotArmL /
            robotArmInertia i),
          1 - robotArmT * robotArmViscousR / robotArmInertia i]]

theorem robotArmA_def (i : Fin 4) (ħ : Fin 2) :
    robotArmA i ħ =
      if ħ = 0 then
        Matrix.of
          ![![1, robotArmT],
            ![-(robotArmT * robotArmMass i * robotArmG * robotArmL / robotArmInertia i),
              1 - robotArmT * robotArmViscousR / robotArmInertia i]]
      else
        Matrix.of
          ![![1, robotArmT],
            ![-(robotArmBeta * robotArmT * robotArmMass i * robotArmG * robotArmL /
                robotArmInertia i),
              1 - robotArmT * robotArmViscousR / robotArmInertia i]] := rfl

@[simp]
theorem robotArmA_rule1 (i : Fin 4) :
    robotArmA i 0 =
      Matrix.of
        ![![1, robotArmT],
          ![-(robotArmT * robotArmMass i * robotArmG * robotArmL / robotArmInertia i),
            1 - robotArmT * robotArmViscousR / robotArmInertia i]] := rfl

@[simp]
theorem robotArmA_rule2 (i : Fin 4) :
    robotArmA i 1 =
      Matrix.of
        ![![1, robotArmT],
          ![-(robotArmBeta * robotArmT * robotArmMass i * robotArmG * robotArmL /
              robotArmInertia i),
            1 - robotArmT * robotArmViscousR / robotArmInertia i]] := rfl

/-- Discretized control input matrices $B_{\imath, \hbar} \in \mathbb{R}^{2 \times 1}$ of the
single-link robot arm system. -/
noncomputable def robotArmB (i : Fin 4) (_ħ : Fin 2) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![robotArmT / robotArmInertia i]]

theorem robotArmB_def (i : Fin 4) (ħ : Fin 2) :
    robotArmB i ħ = Matrix.of ![![0], ![robotArmT / robotArmInertia i]] := rfl

/-- The 4-mode, 2-rule, 2-state, 1-input T-S fuzzy Markovian jump system model of the discretized
single-link robot arm. -/
noncomputable def robotArmFMJS : FMJS 4 2 2 1 where
  A := robotArmA
  B := robotArmB
  P := robotArmP
  isTransition := robotArmP_mem_rowStochastic

/-- First fuzzy membership function $\theta_1(x_s(1))$ of the single-link robot arm system. -/
noncomputable def robotArmTheta1 (x1 : ℝ) : ℝ :=
  if x1 = 0 then 1 else (Real.sin x1 - robotArmBeta * x1) / ((1 - robotArmBeta) * x1)

/-- Second fuzzy membership function $\theta_2(x_s(1)) = 1 - \theta_1(x_s(1))$ of the single-link
robot arm system. -/
noncomputable def robotArmTheta2 (x1 : ℝ) : ℝ := 1 - robotArmTheta1 x1

/-- Fuzzy membership weight vector $\theta(x_s) = [\theta_1(x_s(1)), \theta_2(x_s(1))]^T$ of the
single-link robot arm system. -/
noncomputable def robotArmTheta (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![robotArmTheta1 (x 0), robotArmTheta2 (x 0)]

@[simp] theorem robotArmTheta1_zero : robotArmTheta1 0 = 1 := by simp [robotArmTheta1]
@[simp] theorem robotArmTheta2_zero : robotArmTheta2 0 = 0 := by simp [robotArmTheta2]

theorem robotArmTheta1_add_robotArmTheta2 (x1 : ℝ) :
    robotArmTheta1 x1 + robotArmTheta2 x1 = 1 := by simp [robotArmTheta2]

/-- The two fuzzy membership functions of the robot arm system sum to $1$ at every state
$x \in \mathbb{R}^2$. -/
theorem robotArmTheta_sum_eq_one (x : Fin 2 → ℝ) :
    ∑ ħ : Fin 2, robotArmTheta x ħ = 1 := by
  simp [robotArmTheta, Fin.sum_univ_two, robotArmTheta2]

/-- Whenever $0 \le \theta_1(x_s(1)) \le 1$, `robotArmTheta x` forms a valid fuzzy membership
weight distribution. -/
theorem isMembershipWeight_robotArmTheta_of_bounds {x : Fin 2 → ℝ}
    (h0 : 0 ≤ robotArmTheta1 (x 0)) (h1 : robotArmTheta1 (x 0) ≤ 1) :
    IsMembershipWeight (robotArmTheta x) := by
  refine ⟨fun ħ => ?_, robotArmTheta_sum_eq_one x⟩
  fin_cases ħ
  · exact h0
  · change 0 ≤ 1 - robotArmTheta1 (x 0); linarith

/-- At the equilibrium state $x = 0$, `robotArmTheta 0` is a valid fuzzy membership weight
distribution. -/
theorem isMembershipWeight_robotArmTheta_zero : IsMembershipWeight (robotArmTheta 0) :=
  isMembershipWeight_robotArmTheta_of_bounds (by simp) (by simp)

/-- Control input amplitude bound $\breve{u} = [40]$ ($-40 \le u_s \le 40$) for the robot arm
system. -/
def robotArmUMax : Fin 1 → ℝ := ![40]
theorem robotArmUMax_def : robotArmUMax = ![40] := rfl
/-- State constraint bound vector $\breve{x} = [\pi, \pi]^T$ for the robot arm system. -/
noncomputable def robotArmXMax : Fin 2 → ℝ := ![Real.pi, Real.pi]
theorem robotArmXMax_def : robotArmXMax = ![Real.pi, Real.pi] := rfl
/-- State constraint projection matrix $\Phi = \mathrm{diag}(1, 0)$ enforcing
$-\pi \le x_s(1) \le \pi$. -/
def robotArmPhi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
theorem robotArmPhi_def : robotArmPhi = Matrix.diagonal ![1, 0] := rfl

/-- Characterization of the hard input constraint $-40 \le u_s \le 40$ for the robot arm system. -/
theorem satisfiesInputConstraint_robotArmUMax_iff (u : Fin 1 → ℝ) :
    satisfiesInputConstraint robotArmUMax u ↔ |u 0| ≤ 40 := by
  refine ⟨fun h => by simpa [robotArmUMax] using h 0, fun h e => ?_⟩
  fin_cases e; simpa [robotArmUMax] using h

/-- Characterization of the hard state constraint $-\pi \le x_s(1) \le \pi$ for the robot arm
system. -/
theorem satisfiesStateConstraint_robotArmPhi_iff (x : Fin 2 → ℝ) :
    satisfiesStateConstraint robotArmPhi robotArmXMax x ↔ |x 0| ≤ Real.pi := by
  constructor
  · intro h; simpa [robotArmPhi, robotArmXMax, mulVec, dotProduct, Fin.sum_univ_two] using h 0
  · intro h f
    fin_cases f
    · simpa [robotArmPhi, robotArmXMax, mulVec, dotProduct, Fin.sum_univ_two] using h
    · change |(robotArmPhi *ᵥ x) 1| ≤ robotArmXMax 1
      have h1 : (robotArmPhi *ᵥ x) 1 = 0 := by
        simp [robotArmPhi, mulVec, dotProduct, Fin.sum_univ_two]
      have hmax1 : robotArmXMax 1 = Real.pi := rfl
      rw [h1, hmax1, abs_zero]; exact le_of_lt Real.pi_pos

/-- Initial state $x_0 = [1.5, -1.5]^T$ in the single-link robot arm simulation. -/
def robotArmX0 : Fin 2 → ℝ := ![1.5, -1.5]
theorem robotArmX0_def : robotArmX0 = ![1.5, -1.5] := rfl
/-- Initial Markov mode $\zeta_0 = 1$ (index `0 : Fin 4`) in the single-link robot arm
simulation. -/
def robotArmMode0 : Fin 4 := 0

/-- The initial state $x_0 = [1.5, -1.5]^T$ satisfies the hard state constraint
$|x_0(1)| \le \pi$. -/
theorem robotArmX0_satisfiesStateConstraint :
    satisfiesStateConstraint robotArmPhi robotArmXMax robotArmX0 := by
  rw [satisfiesStateConstraint_robotArmPhi_iff]
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hx0 : |robotArmX0 0| = 1.5 := by simp [robotArmX0]; norm_num
  linarith

/-- State cost weighting matrix $S = I_2$ for the single-link robot arm system. -/
def robotArmS : Matrix (Fin 2) (Fin 2) ℝ := 1
theorem robotArmS_def : robotArmS = 1 := rfl
/-- Control input cost weighting matrix $R = 0.01 I_1$ for the single-link robot arm system. -/
def robotArmR : Matrix (Fin 1) (Fin 1) ℝ := (0.01 : ℝ) • 1
theorem robotArmR_def : robotArmR = (0.01 : ℝ) • 1 := rfl
/-- Positive definiteness of $S = I_2$ in the single-link robot arm system. -/
theorem robotArmS_posDef : robotArmS.PosDef := Matrix.PosDef.one
/-- Positive definiteness of $R = 0.01 I_1$ in the single-link robot arm system. -/
theorem robotArmR_posDef : robotArmR.PosDef :=
  Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 0.01)

/-- Offline mode- and rule-dependent terminal feedback gain matrices
$K_{\imath, \upsilon} \in \mathbb{R}^{1 \times 2}$ ($\imath \in \{1,2,3,4\}$,
$\upsilon \in \{1,2\}$) obtained in Section 5.2 by solving **OP2**. -/
def robotArmK : Fin 4 → Fin 2 → Matrix (Fin 1) (Fin 2) ℝ
  | 0, 0 => Matrix.of ![![-8.1860, -8.7263]]
  | 0, 1 => Matrix.of ![![-8.2532, -9.0878]]
  | 1, 0 => Matrix.of ![![-21.7988, -25.6431]]
  | 1, 1 => Matrix.of ![![-23.8203, -31.5950]]
  | 2, 0 => Matrix.of ![![-20.7920, -17.1278]]
  | 2, 1 => Matrix.of ![![-16.2692, -21.2610]]
  | 3, 0 => Matrix.of ![![-17.1860, -12.2843]]
  | 3, 1 => Matrix.of ![![-10.9302, -13.9034]]

theorem robotArmK_def :
    robotArmK = fun (i : Fin 4) (υ : Fin 2) =>
      match i, υ with
      | 0, 0 => Matrix.of ![![-8.1860, -8.7263]]
      | 0, 1 => Matrix.of ![![-8.2532, -9.0878]]
      | 1, 0 => Matrix.of ![![-21.7988, -25.6431]]
      | 1, 1 => Matrix.of ![![-23.8203, -31.5950]]
      | 2, 0 => Matrix.of ![![-20.7920, -17.1278]]
      | 2, 1 => Matrix.of ![![-16.2692, -21.2610]]
      | 3, 0 => Matrix.of ![![-17.1860, -12.2843]]
      | 3, 1 => Matrix.of ![![-10.9302, -13.9034]] := by
  funext i υ; fin_cases i <;> fin_cases υ <;> rfl

/-! ### 2. Non-Degenerate 2-Mode, 2-Rule, 2-State, 2-Input DPO-MPC Synthesis Witness -/

/-- Non-uniform $2 \times 2$ Markov transition matrix with $p_{00} = p_{11} = 3/4$ and
$p_{01} = p_{10} = 1/4$. -/
noncomputable def benchmarkP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = j then (3 / 4 : ℝ) else (1 / 4 : ℝ)

/-- Verification that `benchmarkP` belongs to `Matrix.rowStochastic ℝ (Fin 2)`. -/
theorem benchmarkP_mem_rowStochastic : benchmarkP ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  refine ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [benchmarkP]
  · ext i; fin_cases i <;> norm_num [benchmarkP, mulVec, dotProduct, Fin.sum_univ_two]

/-- Every transition probability in `benchmarkP` is strictly positive. -/
theorem benchmarkP_pos (i j : Fin 2) : 0 < benchmarkP i j := by
  fin_cases i <;> fin_cases j <;> norm_num [benchmarkP]

/-- Non-degenerate 2-mode ($N = 2$), 2-rule ($t = 2$), 2-state ($n_x = 2$), 2-input ($n_u = 2$)
T-S fuzzy Markovian jump system with nonzero $A_{\imath,\hbar} = \frac{1}{2} I_2$, nonzero
$B_{\imath,\hbar} = \frac{1}{2} I_2$, and non-uniform Markov transition matrix `benchmarkP`. -/
noncomputable def benchmarkFMJS : FMJS 2 2 2 2 where
  A := fun _ _ => (1 / 2 : ℝ) • (1 : SqMat 2)
  B := fun _ _ => (1 / 2 : ℝ) • (1 : SqMat 2)
  P := benchmarkP
  isTransition := benchmarkP_mem_rowStochastic

/-- Mode-dependent fuzzy dynamic predictive controller for `benchmarkFMJS` with strictly nonzero
feedback gain $K = -\frac{1}{2} I_2$, nonzero perturbation gain $\mathcal{C} = \frac{1}{4} I_2$,
and nonzero dynamic controller transition matrix $\mathcal{A}_\eta = \frac{1}{4} I_2$. -/
noncomputable def benchmarkController : DPOController 2 2 2 2 where
  K := fun _ _ => -(1 / 2 : ℝ) • (1 : SqMat 2)
  C := fun _ _ => (1 / 4 : ℝ) • (1 : SqMat 2)
  A_eta := fun _ _ => (1 / 4 : ℝ) • (1 : SqMat 2)

theorem benchmarkController_nonzero :
    benchmarkController.K 0 0 ≠ 0 ∧ benchmarkController.C 0 0 ≠ 0 ∧
      benchmarkController.A_eta 0 0 ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congr_fun (congr_fun h 0) 0; norm_num [benchmarkController] at this
  · have := congr_fun (congr_fun h 0) 0; norm_num [benchmarkController] at this
  · have := congr_fun (congr_fun h 0) 0; norm_num [benchmarkController] at this

theorem benchmarkFMJS_matrixPi (i ħ υ : Fin 2) :
    benchmarkFMJS.matrixPi (fun _ _ => (1 : SqMat 2))
      (fun _ _ => -(1 / 2 : ℝ) • (1 : SqMat 2)) i ħ υ = (1 / 4 : ℝ) • (1 : SqMat 2) := by
  ext r c
  rw [FMJS.matrixPi_def]
  fin_cases r <;> fin_cases c <;> simp [benchmarkFMJS] <;> norm_num

@[simp]
theorem benchmarkFMJS_tildePi (i ħ υ : Fin 2) :
    benchmarkFMJS.tildePi benchmarkController.K i ħ υ = (1 / 4 : ℝ) • (1 : SqMat 2) := by
  ext r c
  rw [FMJS.tildePi_def]
  fin_cases r <;> fin_cases c <;> simp [benchmarkFMJS, benchmarkController] <;> norm_num

theorem benchmarkController_recoveredGain :
    recoveredGain (fun _ _ : Fin 2 => -(1 / 2 : ℝ) • (1 : SqMat 2))
      (fun _ _ : Fin 2 => (1 : SqMat 2)) = benchmarkController.K := by
  ext i υ r c; simp [recoveredGain_def, benchmarkController]

private theorem inv_smul_one_sqMat2 {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : SqMat 2))⁻¹ = c⁻¹ • (1 : SqMat 2) := by
  have h_det : IsUnit (c • (1 : SqMat 2)).det := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hc)
  have h_mul : (c • (1 : SqMat 2)) * (c⁻¹ • (1 : SqMat 2)) = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.mul_one]
  calc (c • (1 : SqMat 2))⁻¹
      = (c • (1 : SqMat 2))⁻¹ * ((c • (1 : SqMat 2)) * (c⁻¹ • (1 : SqMat 2))) := by
        rw [h_mul, Matrix.mul_one]
    _ = ((c • (1 : SqMat 2))⁻¹ * (c • (1 : SqMat 2))) * (c⁻¹ • (1 : SqMat 2)) := by
        rw [Matrix.mul_assoc]
    _ = c⁻¹ • (1 : SqMat 2) := by rw [nonsing_inv_mul _ h_det, Matrix.one_mul]

/-- Feasibility of offline optimization problem **OP2** for `benchmarkFMJS`. -/
theorem benchmark_op2_feasible :
    OP2Feasible (v := 2) benchmarkFMJS
      ((1 / 4 : ℝ) • (1 : SqMat 2)) ((1 / 4 : ℝ) • (1 : SqMat 2)) (1 : SqMat 2)
      (fun _ => (4 : ℝ)) (fun _ => (4 : ℝ)) (1 : ℝ)
      (fun _ _ => (1 : SqMat 2)) (fun _ _ => (1 : SqMat 2))
      (fun _ _ => -(1 / 2 : ℝ) • (1 : SqMat 2)) (1 : SqMat 2) (1 : SqMat 2) := by
  have h14 : (0 : ℝ) < 1 / 4 := by norm_num
  let S : SqMat 2 := (1 / 4 : ℝ) • (1 : SqMat 2)
  let R : SqMat 2 := (1 / 4 : ℝ) • (1 : SqMat 2)
  let K_tilde : Fin 2 → Fin 2 → SqMat 2 := fun _ _ => -(1 / 2 : ℝ) • (1 : SqMat 2)
  refine
    { hS := Matrix.PosDef.one.smul h14, hR := Matrix.PosDef.one.smul h14, hσ := zero_lt_one
      hW := fun _ _ => Matrix.PosDef.one, hG := fun _ _ => by simp
      hU := Matrix.PosDef.one, hX := Matrix.PosDef.one
      hu_nonneg := fun _ => by norm_num, hx_nonneg := fun _ => by norm_num
      h_lemma1_lmi := ?_, h_input_lmi := ?_,
      h_input_diag := fun e => by fin_cases e <;> norm_num,
      h_state_lmi := ?_,
      h_state_diag := fun f => by fin_cases f <;> norm_num }
  · intro i ħ υ lam
    let B_rep := lemma1RepairedBottomLeft benchmarkFMJS (fun _ _ => (1 : SqMat 2)) K_tilde S R i ħ υ
    let D_rep := terminalLMIDiagBlock (fun _ _ : Fin 2 => (1 : SqMat 2)) S R (1 : ℝ) lam
    have hD_herm : D_rep.IsHermitian := by
      change (Matrix.fromBlocks (modeDiagBlock (fun _ _ : Fin 2 => (1 : SqMat 2)) lam) 0 0
        (Matrix.fromBlocks ((1 : ℝ) • S) 0 0 ((1 : ℝ) • R))).IsHermitian
      rw [isHermitian_fromBlocks_iff]
      refine ⟨?_, by simp, by simp, ?_⟩
      · ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
        change (if j₂ = j₁ then (1 : SqMat 2) r₂ r₁ else 0) =
          (if j₁ = j₂ then (1 : SqMat 2) r₁ r₂ else 0)
        by_cases hj : j₁ = j₂
        · subst hj; simp [Matrix.one_apply, eq_comm]
        · have hj' : j₂ ≠ j₁ := Ne.symm hj; simp [hj, hj']
      · rw [isHermitian_fromBlocks_iff]
        exact ⟨by simp [S], by simp, by simp, by simp [R]⟩
    have h_herm : (-lemma1RepairedLMI benchmarkFMJS (fun _ _ => (1 : SqMat 2)) S R (1 : ℝ)
        (fun _ _ => (1 : SqMat 2)) K_tilde i ħ υ lam).IsHermitian := by
      change (-Matrix.fromBlocks (-matrixG (1 : SqMat 2) (1 : SqMat 2)) B_repᵀ B_rep
        (-D_rep)).IsHermitian
      rw [fromBlocks_neg, neg_neg, neg_neg, isHermitian_fromBlocks_iff]
      exact ⟨matrixG_isHermitian _ isHermitian_one, by simp [conjTranspose_eq_transpose_of_trivial],
        by simp [conjTranspose_eq_transpose_of_trivial], hD_herm⟩
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨h_herm, fun z hz => ?_⟩
    let x : Fin 2 → ℝ := z ∘ Sum.inl
    let y1 : Fin 2 × Fin 2 → ℝ := fun p => z (Sum.inr (Sum.inl p))
    let y2 : Fin 2 → ℝ := fun r => z (Sum.inr (Sum.inr (Sum.inl r)))
    let y3 : Fin 2 → ℝ := fun e => z (Sum.inr (Sum.inr (Sum.inr e)))
    have hz_eq : z = Sum.elim x (Sum.elim y1 (Sum.elim y2 y3)) := by
      ext (r | (⟨j, r⟩ | (r | e))) <;> rfl
    rw [star_trivial, hz_eq]
    change 0 < Sum.elim x (Sum.elim y1 (Sum.elim y2 y3)) ⬝ᵥ
      ((-Matrix.fromBlocks (-matrixG (1 : SqMat 2) (1 : SqMat 2)) B_repᵀ B_rep (-D_rep)) *ᵥ
        Sum.elim x (Sum.elim y1 (Sum.elim y2 y3)))
    rw [dotProduct_neg_fromBlocks_mulVec, dotProduct_terminalLMIDiagBlock_mulVec]
    have hxG : x ⬝ᵥ (matrixG (1 : SqMat 2) (1 : SqMat 2) *ᵥ x) = ∑ k : Fin 2, x k ^ 2 := by
      simp [matrixG_def, dotProduct, sq]
    have h_y1 : (∑ j : Fin 2, (fun r => y1 (j, r)) ⬝ᵥ ((1 : SqMat 2) *ᵥ fun r => y1 (j, r))) =
        ∑ k : Fin 2, ∑ j : Fin 2, y1 (j, k) ^ 2 := by
      rw [Finset.sum_comm]; simp [dotProduct, sq]
    have h_y2 : y2 ⬝ᵥ (S *ᵥ y2) = ∑ k : Fin 2, (1 / 4 : ℝ) * y2 k ^ 2 := by
      simp [S, smul_mulVec, dotProduct, sq]; ring
    have h_y3 : y3 ⬝ᵥ (R *ᵥ y3) = ∑ k : Fin 2, (1 / 4 : ℝ) * y3 k ^ 2 := by
      simp [R, smul_mulVec, dotProduct, sq]; ring
    have h_mv : B_rep *ᵥ x =
        Sum.elim
          (fun p : Fin 2 × Fin 2 =>
            ((Real.sqrt (benchmarkFMJS.P i p.1) • ((1 / 4 : ℝ) • (1 : SqMat 2))) *ᵥ x) p.2)
          (Sum.elim (((1 / 4 : ℝ) • (1 : SqMat 2)) *ᵥ x)
            ((-(1 / 8 : ℝ) • (1 : SqMat 2)) *ᵥ x)) := by
      ext idx
      rcases idx with ⟨j, r⟩ | (r | e)
      · change ((Real.sqrt (benchmarkFMJS.P i j) •
            benchmarkFMJS.matrixPi (fun _ _ => (1 : SqMat 2)) K_tilde i ħ υ) *ᵥ x) r = _
        rw [benchmarkFMJS_matrixPi]; rfl
      · change ((S * (1 : SqMat 2)) *ᵥ x) r = _; simp [S]
      · change ((R * K_tilde i υ) *ᵥ x) e = _
        have hRK : R * K_tilde i υ = -(1 / 8 : ℝ) • (1 : SqMat 2) := by
          simp only [R, K_tilde, neg_smul, Matrix.mul_neg, smul_mul_smul_comm, Matrix.mul_one]
          norm_num
        rw [hRK]; rfl
    have h_cross :
        Sum.elim y1 (Sum.elim y2 y3) ⬝ᵥ (B_rep *ᵥ x) =
          ∑ k : Fin 2,
            ((∑ j : Fin 2, Real.sqrt (benchmarkFMJS.P i j) * (1 / 4 : ℝ) * y1 (j, k) * x k) +
              (1 / 4 : ℝ) * y2 k * x k - (1 / 8 : ℝ) * y3 k * x k) := by
      rw [h_mv, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
      have h1 : y1 ⬝ᵥ (fun p : Fin 2 × Fin 2 =>
          ((Real.sqrt (benchmarkFMJS.P i p.1) • ((1 / 4 : ℝ) • (1 : SqMat 2))) *ᵥ x) p.2) =
          ∑ k : Fin 2, ∑ j : Fin 2,
            Real.sqrt (benchmarkFMJS.P i j) * (1 / 4 : ℝ) * y1 (j, k) * x k := by
        simp only [dotProduct, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        simp [smul_mulVec]; ring
      have h2 : y2 ⬝ᵥ (((1 / 4 : ℝ) • (1 : SqMat 2)) *ᵥ x) =
          ∑ k : Fin 2, (1 / 4 : ℝ) * y2 k * x k := by
        simp only [dotProduct, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      have h3 : y3 ⬝ᵥ ((-(1 / 8 : ℝ) • (1 : SqMat 2)) *ᵥ x) =
          ∑ k : Fin 2, -((1 / 8 : ℝ) * y3 k * x k) := by
        simp only [dotProduct, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hxG, h_cross, h_y1, h_y2, h_y3, one_mul, one_mul]
    have hP_sum : ∑ j : Fin 2, benchmarkFMJS.P i j = 1 := by
      have h := congr_fun benchmarkFMJS.isTransition.2 i
      simpa [mulVec, dotProduct] using h
    have hP_sq : ∀ j : Fin 2, (Real.sqrt (benchmarkFMJS.P i j)) ^ 2 = benchmarkFMJS.P i j :=
      fun j => Real.sq_sqrt (benchmarkFMJS.isTransition.1 i j)
    let Q : Fin 2 → ℝ := fun k =>
      (5 / 8 : ℝ) * x k ^ 2 +
        (∑ j : Fin 2, (y1 (j, k) - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * x k) ^ 2) +
        (1 / 4 : ℝ) * (y2 k - x k) ^ 2 + (1 / 4 : ℝ) * (y3 k + (1 / 2 : ℝ) * x k) ^ 2
    have h_eq_sum :
        (∑ k : Fin 2, x k ^ 2) -
          2 * (∑ k : Fin 2,
            ((∑ j : Fin 2, Real.sqrt (benchmarkFMJS.P i j) * (1 / 4 : ℝ) * y1 (j, k) * x k) +
              (1 / 4 : ℝ) * y2 k * x k - (1 / 8 : ℝ) * y3 k * x k)) +
          ((∑ k : Fin 2, ∑ j : Fin 2, y1 (j, k) ^ 2) +
            (∑ k : Fin 2, (1 / 4 : ℝ) * y2 k ^ 2) +
            (∑ k : Fin 2, (1 / 4 : ℝ) * y3 k ^ 2)) = ∑ k : Fin 2, Q k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [Q]
      have h_sq_sum :
          (∑ j : Fin 2, (y1 (j, k) - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * x k) ^ 2) =
            (∑ j : Fin 2, y1 (j, k) ^ 2) -
              2 * (∑ j : Fin 2, Real.sqrt (benchmarkFMJS.P i j) * (1 / 4 : ℝ) * y1 (j, k) * x k) +
              (1 / 16 : ℝ) * x k ^ 2 := by
        have h_term : ∀ j : Fin 2,
            (y1 (j, k) - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * x k) ^ 2 =
              y1 (j, k) ^ 2 -
                2 * (Real.sqrt (benchmarkFMJS.P i j) * (1 / 4 : ℝ) * y1 (j, k) * x k) +
                benchmarkFMJS.P i j * ((1 / 16 : ℝ) * x k ^ 2) := fun j => by
          have hs := hP_sq j
          calc (y1 (j, k) - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * x k) ^ 2
              = y1 (j, k) ^ 2 -
                  2 * (Real.sqrt (benchmarkFMJS.P i j) * (1 / 4 : ℝ) * y1 (j, k) * x k) +
                  (Real.sqrt (benchmarkFMJS.P i j)) ^ 2 * ((1 / 16 : ℝ) * x k ^ 2) := by ring
            _ = _ := by rw [hs]
        simp_rw [h_term]
        have h_last : (∑ j : Fin 2, benchmarkFMJS.P i j * ((1 / 16 : ℝ) * x k ^ 2)) =
            (1 / 16 : ℝ) * x k ^ 2 := by
          rw [← Finset.sum_mul, hP_sum, one_mul]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h_last]
      rw [h_sq_sum]; ring
    rw [h_eq_sum]
    have hQ_nn : ∀ k : Fin 2, 0 ≤ Q k := fun k => by
      dsimp only [Q]
      have h1 : 0 ≤ ∑ j : Fin 2,
          (y1 (j, k) - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * x k) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
    refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => hQ_nn k) (fun heq => hz ?_)
    have hQk0 : ∀ k : Fin 2, Q k = 0 := fun k => by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hQ_nn r)).mp heq.symm
      exact h0 k (Finset.mem_univ k)
    have h_zero : ∀ k : Fin 2, x k = 0 ∧ (∀ j, y1 (j, k) = 0) ∧ y2 k = 0 ∧ y3 k = 0 := fun k => by
      have hq := hQk0 k; dsimp only [Q] at hq
      have h1 : 0 ≤ ∑ j : Fin 2,
          (y1 (j, k) - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * x k) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have t0 : 0 ≤ (5 / 8 : ℝ) * x k ^ 2 := by positivity
      have t2 : 0 ≤ (1 / 4 : ℝ) * (y2 k - x k) ^ 2 := by positivity
      have t3 : 0 ≤ (1 / 4 : ℝ) * (y3 k + (1 / 2 : ℝ) * x k) ^ 2 := by positivity
      have hx : x k = 0 := sq_eq_zero_iff.mp (by linarith : x k ^ 2 = 0)
      have hy2 : y2 k = 0 := by
        have h := sq_eq_zero_iff.mp (by linarith : (y2 k - x k) ^ 2 = 0); linarith
      have hy3 : y3 k = 0 := by
        have h := sq_eq_zero_iff.mp (by linarith : (y3 k + (1 / 2 : ℝ) * x k) ^ 2 = 0); linarith
      have hy1 : ∀ j : Fin 2, y1 (j, k) = 0 := fun j => by
        have hsum0 : (∑ j' : Fin 2,
            (y1 (j', k) - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j') * x k) ^ 2) = 0 := by
          linarith
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 j
          (Finset.mem_univ j)
        have h := sq_eq_zero_iff.mp hj0; rw [hx, mul_zero, sub_zero] at h; exact h
      exact ⟨hx, hy1, hy2, hy3⟩
    ext idx
    rcases idx with r | (⟨j, r⟩ | (r | e))
    · exact (h_zero r).1
    · exact (h_zero r).2.1 j
    · exact (h_zero r).2.2.1
    · exact (h_zero e).2.2.2
  · intro i ħ υ
    have h_eq : -lemma2InputLMI (1 : SqMat 2) (K_tilde i υ) (1 : SqMat 2) (1 : SqMat 2) =
        Matrix.fromBlocks (1 : SqMat 2) ((1 / 2 : ℝ) • (1 : SqMat 2))
          ((1 / 2 : ℝ) • (1 : SqMat 2)) (matrixG (1 : SqMat 2) (1 : SqMat 2)) := by
      change -(Matrix.fromBlocks (-(1 : SqMat 2)) (-(1 / 2 : ℝ) • (1 : SqMat 2))
        (-(1 / 2 : ℝ) • (1 : SqMat 2))ᵀ (-matrixG (1 : SqMat 2) (1 : SqMat 2))) = _
      rw [fromBlocks_neg, neg_neg, neg_neg, transpose_smul, transpose_one, neg_smul, neg_neg]
    have h_herm : (-lemma2InputLMI (1 : SqMat 2) (K_tilde i υ) (1 : SqMat 2)
        (1 : SqMat 2)).IsHermitian := by
      rw [h_eq, isHermitian_fromBlocks_iff]
      exact ⟨isHermitian_one, by simp [conjTranspose_eq_transpose_of_trivial],
        by simp [conjTranspose_eq_transpose_of_trivial], matrixG_isHermitian _ isHermitian_one⟩
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨h_herm, fun z => ?_⟩
    let u : Fin 2 → ℝ := z ∘ Sum.inl
    let x : Fin 2 → ℝ := z ∘ Sum.inr
    have hz_eq : z = Sum.elim u x := by ext (r | r) <;> rfl
    rw [star_trivial, hz_eq, h_eq, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    have h_eval :
        u ⬝ᵥ ((1 : SqMat 2) *ᵥ u + ((1 / 2 : ℝ) • (1 : SqMat 2)) *ᵥ x) +
          x ⬝ᵥ (((1 / 2 : ℝ) • (1 : SqMat 2)) *ᵥ u + matrixG (1 : SqMat 2) (1 : SqMat 2) *ᵥ x) =
          ∑ k : Fin 2, ((u k + (1 / 2 : ℝ) * x k) ^ 2 + (3 / 4 : ℝ) * x k ^ 2) := by
      simp [matrixG_def, dotProduct, smul_mulVec, Fin.sum_univ_two]; ring
    rw [h_eval]; exact Finset.sum_nonneg fun k _ => by positivity
  · intro i ħ
    have h_eq : -lemma2StateLMI (1 : SqMat 2) (1 : SqMat 2) (1 : SqMat 2) =
        Matrix.fromBlocks (1 : SqMat 2) (-(1 : SqMat 2)) (-(1 : SqMat 2)) (1 : SqMat 2) := by
      change -(Matrix.fromBlocks (-(1 : SqMat 2)) ((1 : SqMat 2) * 1) ((1 : SqMat 2) * 1)ᵀ
        (-(1 : SqMat 2))) = _
      simp [fromBlocks_neg]
    have h_herm : (-lemma2StateLMI (1 : SqMat 2) (1 : SqMat 2) (1 : SqMat 2)).IsHermitian := by
      rw [h_eq, isHermitian_fromBlocks_iff]
      exact ⟨isHermitian_one, by simp [conjTranspose_eq_transpose_of_trivial],
        by simp [conjTranspose_eq_transpose_of_trivial], isHermitian_one⟩
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨h_herm, fun z => ?_⟩
    let u : Fin 2 → ℝ := z ∘ Sum.inl
    let x : Fin 2 → ℝ := z ∘ Sum.inr
    have hz_eq : z = Sum.elim u x := by ext (r | r) <;> rfl
    rw [star_trivial, hz_eq, h_eq, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    have h_eval :
        u ⬝ᵥ ((1 : SqMat 2) *ᵥ u + (-(1 : SqMat 2)) *ᵥ x) +
          x ⬝ᵥ ((-(1 : SqMat 2)) *ᵥ u + (1 : SqMat 2) *ᵥ x) = ∑ k : Fin 2, (u k - x k) ^ 2 := by
      simp [neg_mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [h_eval]; exact Finset.sum_nonneg fun k _ => sq_nonneg _

/-- Feasibility of offline optimization problem **OP3** for `benchmarkFMJS` with
$M_{\imath,\upsilon} = I_2$, $L_{\imath,\upsilon} = 9 I_2$,
$X_{\imath,\upsilon} = -\frac{1}{2} I_2$, and $Y_{\imath\jmath,\upsilon\omega} = -2 I_2$
(corresponding to nonzero $\mathcal{C} = \frac{1}{4} I_2$ and
$\mathcal{A}_\eta = \frac{1}{4} I_2$). -/
theorem benchmark_op3_feasible :
    OP3Feasible benchmarkFMJS
      (recoveredGain (fun _ _ : Fin 2 => -(1 / 2 : ℝ) • (1 : SqMat 2))
        (fun _ _ : Fin 2 => (1 : SqMat 2)))
      (fun _ _ => (1 : SqMat 2)) (fun _ _ => (9 : ℝ) • (1 : SqMat 2))
      (fun _ _ => -(1 / 2 : ℝ) • (1 : SqMat 2)) (fun _ _ _ _ => -(2 : ℝ) • (1 : SqMat 2))
      ((16 : ℝ) • (1 : SqMat 2)) (fun _ => (4 : ℝ))
      ((16 : ℝ) • (1 : SqMat 2)) (1 : SqMat 2) (fun _ => (4 : ℝ)) := by
  rw [benchmarkController_recoveredGain]
  let L0 : SqMat 2 := (9 : ℝ) • (1 : SqMat 2)
  let M0 : SqMat 2 := (1 : SqMat 2)
  let X0 : SqMat 2 := -(1 / 2 : ℝ) • (1 : SqMat 2)
  let Y0 : SqMat 2 := -(2 : ℝ) • (1 : SqMat 2)
  have hM : ∀ i υ : Fin 2, M0.PosDef := fun _ _ => Matrix.PosDef.one
  have hL : ∀ i υ : Fin 2, L0.PosDef :=
    fun _ _ => Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 9)
  have h16 : ((16 : ℝ) • (1 : SqMat 2)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 16)
  have hDelta_herm : (matrixDelta L0 M0).IsHermitian := by
    rw [matrixDelta_def, isHermitian_fromBlocks_iff]
    exact ⟨by simp [L0], by simp [M0, conjTranspose_eq_transpose_of_trivial],
      by simp [M0, conjTranspose_eq_transpose_of_trivial], isHermitian_one⟩
  refine ⟨hM, hL, h16, h16, ?_, ?_, fun e => by fin_cases e <;> norm_num,
    ?_, fun f => by fin_cases f <;> norm_num⟩
  · intro i ħ υ ω
    let B_dyn := modeBlockCol (fun j : Fin 2 => Real.sqrt (benchmarkFMJS.P i j) •
      matrixGamma (benchmarkFMJS.tildePi benchmarkController.K i ħ υ)
        (benchmarkFMJS.B i ħ) L0 M0 X0 Y0)
    have h_neg_eq :
        -lemma3DynLMI benchmarkFMJS benchmarkController.K (fun _ _ => L0) (fun _ _ => M0)
          (fun _ _ => X0) (fun _ _ _ _ => Y0) i ħ υ ω =
        -Matrix.fromBlocks (-matrixDelta L0 M0) B_dynᵀ B_dyn
          (-modeBlockDiag (fun _ : Fin 2 => matrixDelta L0 M0)) := by
      change -(Matrix.fromBlocks (-matrixDelta L0 M0) B_dynᵀ B_dyn
        (modeBlockDiag (fun _ : Fin 2 => -matrixDelta L0 M0))) = _
      simp [modeBlockDiag_neg]
    have h_mb_herm : (modeBlockDiag (fun _ : Fin 2 => matrixDelta L0 M0)).IsHermitian := by
      ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
      change (if j₂ = j₁ then matrixDelta L0 M0 r₂ r₁ else 0) =
        (if j₁ = j₂ then matrixDelta L0 M0 r₁ r₂ else 0)
      by_cases hj : j₁ = j₂
      · subst hj
        have h := hDelta_herm.eq; rw [conjTranspose_eq_transpose_of_trivial] at h
        simpa using congr_fun (congr_fun h r₁) r₂
      · have hj' : j₂ ≠ j₁ := Ne.symm hj; simp [hj, hj']
    have h_herm : (-lemma3DynLMI benchmarkFMJS benchmarkController.K (fun _ _ => L0)
        (fun _ _ => M0) (fun _ _ => X0) (fun _ _ _ _ => Y0) i ħ υ ω).IsHermitian := by
      rw [h_neg_eq, fromBlocks_neg, neg_neg, neg_neg, isHermitian_fromBlocks_iff]
      exact ⟨hDelta_herm, by simp [conjTranspose_eq_transpose_of_trivial],
        by simp [conjTranspose_eq_transpose_of_trivial], h_mb_herm⟩
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨h_herm, fun z hz => ?_⟩
    let u1 : Fin 2 → ℝ := fun k => z (Sum.inl (Sum.inl k))
    let u2 : Fin 2 → ℝ := fun k => z (Sum.inl (Sum.inr k))
    let v1 : Fin 2 → Fin 2 → ℝ := fun j k => z (Sum.inr (j, Sum.inl k))
    let v2 : Fin 2 → Fin 2 → ℝ := fun j k => z (Sum.inr (j, Sum.inr k))
    let u : AugVec 2 := augState u1 u2
    let v : ModeAugIdx 2 2 → ℝ := fun p => augState (v1 p.1) (v2 p.1) p.2
    have hz_eq : z = Sum.elim u v := by
      ext ((k | k) | ⟨j, (k | k)⟩) <;> rfl
    rw [star_trivial, hz_eq, h_neg_eq, dotProduct_neg_fromBlocks_mulVec]
    have h_uAu : u ⬝ᵥ (matrixDelta L0 M0 *ᵥ u) =
        ∑ k : Fin 2, (9 * u1 k ^ 2 + 2 * u1 k * u2 k + u2 k ^ 2) := by
      rw [matrixDelta_def, show u = Sum.elim u1 u2 from rfl, fromBlocks_mulVec,
        sumElim_dotProduct_sumElim]
      simp [L0, M0, dotProduct, smul_mulVec, Fin.sum_univ_two]; ring
    have h_vDv : v ⬝ᵥ (modeBlockDiag (fun _ : Fin 2 => matrixDelta L0 M0) *ᵥ v) =
        ∑ k : Fin 2, ∑ j : Fin 2, (9 * v1 j k ^ 2 + 2 * v1 j k * v2 j k + v2 j k ^ 2) := by
      have h_mb := dotProduct_modeBlockDiag_mulVec (fun _ : Fin 2 => matrixDelta L0 M0)
        (fun j => augState (v1 j) (v2 j))
      change (fun q : ModeAugIdx 2 2 => augState (v1 q.1) (v2 q.1) q.2) ⬝ᵥ
        (modeBlockDiag (fun _ : Fin 2 => matrixDelta L0 M0) *ᵥ
          fun q => augState (v1 q.1) (v2 q.1) q.2) = _
      rw [h_mb]
      have h_each : ∀ j : Fin 2, augQuadNormSq (matrixDelta L0 M0) (augState (v1 j) (v2 j)) =
          ∑ k : Fin 2, (9 * v1 j k ^ 2 + 2 * v1 j k * v2 j k + v2 j k ^ 2) := fun j => by
        rw [augQuadNormSq_def, matrixDelta_def, augState_def, fromBlocks_mulVec,
          sumElim_dotProduct_sumElim]
        simp [L0, M0, dotProduct, smul_mulVec, Fin.sum_univ_two]; ring
      simp_rw [h_each]; rw [Finset.sum_comm]
    have h_gamma : matrixGamma (benchmarkFMJS.tildePi benchmarkController.K i ħ υ)
        (benchmarkFMJS.B i ħ) L0 M0 X0 Y0 =
        Matrix.fromBlocks ((2 : ℝ) • (1 : SqMat 2)) ((1 / 4 : ℝ) • (1 : SqMat 2))
          (0 : SqMat 2) ((1 / 4 : ℝ) • (1 : SqMat 2)) := by
      rw [benchmarkFMJS_tildePi, matrixGamma_def]
      have h11 : ((1 / 4 : ℝ) • (1 : SqMat 2)) * L0 + benchmarkFMJS.B i ħ * X0 =
          (2 : ℝ) • (1 : SqMat 2) := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [benchmarkFMJS, L0, X0] <;> norm_num
      have h12 : ((1 / 4 : ℝ) • (1 : SqMat 2)) * M0 = (1 / 4 : ℝ) • (1 : SqMat 2) := by
        simp [M0]
      have h21 : (2 : ℝ) • (1 : SqMat 2) + Y0 = (0 : SqMat 2) := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [Y0]
      rw [h11, h12, h21]
    have h_vBu : v ⬝ᵥ (B_dyn *ᵥ u) =
        ∑ k : Fin 2, ∑ j : Fin 2,
          Real.sqrt (benchmarkFMJS.P i j) *
            (2 * v1 j k * u1 k + (1 / 4 : ℝ) * (v1 j k + v2 j k) * u2 k) := by
      simp only [v, dotProduct, Fintype.sum_prod_type, modeBlockCol_mulVec, B_dyn]
      have h_each : ∀ j : Fin 2,
          (∑ c : Fin 2 ⊕ Fin 2, augState (v1 j) (v2 j) c *
            ((Real.sqrt (benchmarkFMJS.P i j) •
              matrixGamma (benchmarkFMJS.tildePi benchmarkController.K i ħ υ)
                (benchmarkFMJS.B i ħ) L0 M0 X0 Y0) *ᵥ u) c) =
            ∑ k : Fin 2, Real.sqrt (benchmarkFMJS.P i j) *
              (2 * v1 j k * u1 k + (1 / 4 : ℝ) * (v1 j k + v2 j k) * u2 k) := fun j => by
        change augState (v1 j) (v2 j) ⬝ᵥ
          ((Real.sqrt (benchmarkFMJS.P i j) •
            matrixGamma (benchmarkFMJS.tildePi benchmarkController.K i ħ υ)
              (benchmarkFMJS.B i ħ) L0 M0 X0 Y0) *ᵥ u) = _
        rw [h_gamma, smul_mulVec, dotProduct_smul, smul_eq_mul,
          show u = Sum.elim u1 u2 from rfl, augState_def, fromBlocks_mulVec,
          sumElim_dotProduct_sumElim]
        simp [dotProduct, smul_mulVec, Fin.sum_univ_two]; ring
      simp_rw [h_each]; rw [Finset.sum_comm]
    rw [h_uAu, h_vBu, h_vDv]
    have hP_sum : ∑ j : Fin 2, benchmarkFMJS.P i j = 1 := by
      have h := congr_fun benchmarkFMJS.isTransition.2 i
      simpa [mulVec, dotProduct] using h
    have hP_sq : ∀ j : Fin 2, (Real.sqrt (benchmarkFMJS.P i j)) ^ 2 = benchmarkFMJS.P i j :=
      fun j => Real.sq_sqrt (benchmarkFMJS.isTransition.1 i j)
    let Q : Fin 2 → ℝ := fun k =>
      (223 / 30 : ℝ) * u1 k ^ 2 + (15 / 16 : ℝ) * (u2 k + (16 / 15 : ℝ) * u1 k) ^ 2 +
        ∑ j : Fin 2,
          (8 * (v1 j k - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * u1 k) ^ 2 +
            (v1 j k + v2 j k - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * u2 k) ^ 2)
    have h_eq_sum :
        (∑ k : Fin 2, (9 * u1 k ^ 2 + 2 * u1 k * u2 k + u2 k ^ 2)) -
          2 * (∑ k : Fin 2, ∑ j : Fin 2,
            Real.sqrt (benchmarkFMJS.P i j) *
              (2 * v1 j k * u1 k + (1 / 4 : ℝ) * (v1 j k + v2 j k) * u2 k)) +
          (∑ k : Fin 2, ∑ j : Fin 2, (9 * v1 j k ^ 2 + 2 * v1 j k * v2 j k + v2 j k ^ 2)) =
          ∑ k : Fin 2, Q k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [Q]
      have h_inner :
          (∑ j : Fin 2,
            (8 * (v1 j k - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * u1 k) ^ 2 +
              (v1 j k + v2 j k - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * u2 k) ^ 2)) =
            (∑ j : Fin 2, (9 * v1 j k ^ 2 + 2 * v1 j k * v2 j k + v2 j k ^ 2)) -
              2 * (∑ j : Fin 2, Real.sqrt (benchmarkFMJS.P i j) *
                (2 * v1 j k * u1 k + (1 / 4 : ℝ) * (v1 j k + v2 j k) * u2 k)) +
              ((1 / 2 : ℝ) * u1 k ^ 2 + (1 / 16 : ℝ) * u2 k ^ 2) := by
        have h_term : ∀ j : Fin 2,
            8 * (v1 j k - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * u1 k) ^ 2 +
              (v1 j k + v2 j k - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * u2 k) ^ 2 =
            (9 * v1 j k ^ 2 + 2 * v1 j k * v2 j k + v2 j k ^ 2) -
              2 * (Real.sqrt (benchmarkFMJS.P i j) *
                (2 * v1 j k * u1 k + (1 / 4 : ℝ) * (v1 j k + v2 j k) * u2 k)) +
              benchmarkFMJS.P i j * ((1 / 2 : ℝ) * u1 k ^ 2 + (1 / 16 : ℝ) * u2 k ^ 2) :=
          fun j => by
            have hs := hP_sq j
            calc 8 * (v1 j k - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * u1 k) ^ 2 +
                  (v1 j k + v2 j k - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * u2 k) ^ 2
                = (9 * v1 j k ^ 2 + 2 * v1 j k * v2 j k + v2 j k ^ 2) -
                    2 * (Real.sqrt (benchmarkFMJS.P i j) *
                      (2 * v1 j k * u1 k + (1 / 4 : ℝ) * (v1 j k + v2 j k) * u2 k)) +
                    (Real.sqrt (benchmarkFMJS.P i j)) ^ 2 *
                      ((1 / 2 : ℝ) * u1 k ^ 2 + (1 / 16 : ℝ) * u2 k ^ 2) := by ring
              _ = _ := by rw [hs]
        simp_rw [h_term]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, hP_sum, one_mul]
      rw [h_inner]; ring
    rw [h_eq_sum]
    have hQ_nn : ∀ k : Fin 2, 0 ≤ Q k := fun k => by
      dsimp only [Q]
      have h1 : 0 ≤ ∑ j : Fin 2,
          (8 * (v1 j k - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * u1 k) ^ 2 +
            (v1 j k + v2 j k - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * u2 k) ^ 2) :=
        Finset.sum_nonneg fun _ _ => by positivity
      positivity
    refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => hQ_nn k) (fun heq => hz ?_)
    have hQk0 : ∀ k : Fin 2, Q k = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hQ_nn r)).mp heq.symm k (Finset.mem_univ k)
    have h_zero : ∀ k : Fin 2,
        u1 k = 0 ∧ u2 k = 0 ∧ (∀ j, v1 j k = 0) ∧ (∀ j, v2 j k = 0) := fun k => by
      have hq := hQk0 k; dsimp only [Q] at hq
      have h1 : 0 ≤ ∑ j : Fin 2,
          (8 * (v1 j k - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * u1 k) ^ 2 +
            (v1 j k + v2 j k - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * u2 k) ^ 2) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have t0 : 0 ≤ (223 / 30 : ℝ) * u1 k ^ 2 := by positivity
      have t1 : 0 ≤ (15 / 16 : ℝ) * (u2 k + (16 / 15 : ℝ) * u1 k) ^ 2 := by positivity
      have hu1 : u1 k = 0 := sq_eq_zero_iff.mp (by linarith : u1 k ^ 2 = 0)
      have hu2 : u2 k = 0 := by
        have h := sq_eq_zero_iff.mp (by linarith : (u2 k + (16 / 15 : ℝ) * u1 k) ^ 2 = 0)
        linarith
      have hv_sum0 : (∑ j : Fin 2,
          (8 * (v1 j k - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * u1 k) ^ 2 +
            (v1 j k + v2 j k - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * u2 k) ^ 2)) = 0 :=
        by linarith
      have hv_both : ∀ j : Fin 2, v1 j k = 0 ∧ v2 j k = 0 := fun j => by
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hv_sum0 j
          (Finset.mem_univ j)
        have h_a : 0 ≤ 8 * (v1 j k - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * u1 k) ^ 2 :=
          by positivity
        have h_b : 0 ≤ (v1 j k + v2 j k -
            (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * u2 k) ^ 2 := sq_nonneg _
        have hv1 : v1 j k = 0 := by
          have h := sq_eq_zero_iff.mp (by linarith :
            (v1 j k - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * u1 k) ^ 2 = 0)
          rw [hu1, mul_zero, sub_zero] at h; exact h
        have hv2 : v2 j k = 0 := by
          have h := sq_eq_zero_iff.mp (by linarith :
            (v1 j k + v2 j k - (1 / 4 : ℝ) * Real.sqrt (benchmarkFMJS.P i j) * u2 k) ^ 2 = 0)
          rw [hv1, hu2, zero_add, mul_zero, sub_zero] at h; exact h
        exact ⟨hv1, hv2⟩
      exact ⟨hu1, hu2, fun j => (hv_both j).1, fun j => (hv_both j).2⟩
    ext idx
    rcases idx with (k | k) | ⟨j, (k | k)⟩
    · exact (h_zero k).1
    · exact (h_zero k).2.1
    · exact (h_zero k).2.2.1 j
    · exact (h_zero k).2.2.2 j
  · intro i υ
    let R_in := rowBlocks (benchmarkController.K i υ * L0 + X0) (benchmarkController.K i υ * M0)
    have h_eq : -lemma3InputLMI ((16 : ℝ) • (1 : SqMat 2)) (benchmarkController.K i υ) L0 M0 X0 =
        Matrix.fromBlocks ((16 : ℝ) • (1 : SqMat 2)) (-R_in) (-R_inᵀ) (matrixDelta L0 M0) := by
      change -(Matrix.fromBlocks (-((16 : ℝ) • (1 : SqMat 2))) R_in R_inᵀ (-matrixDelta L0 M0)) = _
      rw [fromBlocks_neg, neg_neg, neg_neg]
    have h_herm : (-lemma3InputLMI ((16 : ℝ) • (1 : SqMat 2)) (benchmarkController.K i υ)
        L0 M0 X0).IsHermitian := by
      rw [h_eq, isHermitian_fromBlocks_iff]
      exact ⟨by simp, by simp [conjTranspose_eq_transpose_of_trivial],
        by simp [conjTranspose_eq_transpose_of_trivial], hDelta_herm⟩
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨h_herm, fun z => ?_⟩
    let w : Fin 2 → ℝ := z ∘ Sum.inl
    let u1 : Fin 2 → ℝ := fun k => z (Sum.inr (Sum.inl k))
    let u2 : Fin 2 → ℝ := fun k => z (Sum.inr (Sum.inr k))
    have hz_eq : z = Sum.elim w (augState u1 u2) := by ext (k | (k | k)) <;> rfl
    rw [star_trivial, hz_eq, h_eq, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    have h_R : w ⬝ᵥ (R_in *ᵥ augState u1 u2) =
        ∑ k : Fin 2, (-5 * w k * u1 k - (1 / 2 : ℝ) * w k * u2 k) := by
      have hKLX : benchmarkController.K i υ * L0 + X0 = -(5 : ℝ) • (1 : SqMat 2) := by
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [benchmarkController, L0, X0] <;> norm_num
      have hKM : benchmarkController.K i υ * M0 = -(1 / 2 : ℝ) • (1 : SqMat 2) := by
        simp [benchmarkController, M0]
      dsimp only [R_in]
      rw [rowBlocks_mulVec_augState, hKLX, hKM]
      simp [neg_mulVec, smul_mulVec, dotProduct, Fin.sum_univ_two]; ring
    have h_RT : augState u1 u2 ⬝ᵥ (R_inᵀ *ᵥ w) =
        ∑ k : Fin 2, (-5 * w k * u1 k - (1 / 2 : ℝ) * w k * u2 k) := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, h_R]
    simp only [dotProduct_add, neg_mulVec, dotProduct_neg, h_R, h_RT]
    have h_eval :
        w ⬝ᵥ (((16 : ℝ) • (1 : SqMat 2)) *ᵥ w) +
          -(∑ k : Fin 2, (-5 * w k * u1 k - (1 / 2 : ℝ) * w k * u2 k)) +
          (-(∑ k : Fin 2, (-5 * w k * u1 k - (1 / 2 : ℝ) * w k * u2 k)) +
            augState u1 u2 ⬝ᵥ (matrixDelta L0 M0 *ᵥ augState u1 u2)) =
          ∑ k : Fin 2, (8 * (u1 k + (9 / 16 : ℝ) * w k) ^ 2 +
            (u1 k + u2 k + (1 / 2 : ℝ) * w k) ^ 2 + (423 / 32 : ℝ) * w k ^ 2) := by
      rw [matrixDelta_def, augState_def, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp [L0, M0, dotProduct, smul_mulVec, Fin.sum_univ_two]; ring
    rw [h_eval]; exact Finset.sum_nonneg fun k _ => by positivity
  · intro i υ
    let R_st := rowBlocks ((1 : SqMat 2) * L0) ((1 : SqMat 2) * M0)
    have h_eq : -lemma3StateLMI ((16 : ℝ) • (1 : SqMat 2)) (1 : SqMat 2) L0 M0 =
        Matrix.fromBlocks ((16 : ℝ) • (1 : SqMat 2)) (-R_st) (-R_stᵀ) (matrixDelta L0 M0) := by
      change -(Matrix.fromBlocks (-((16 : ℝ) • (1 : SqMat 2))) R_st R_stᵀ (-matrixDelta L0 M0)) = _
      rw [fromBlocks_neg, neg_neg, neg_neg]
    have h_herm : (-lemma3StateLMI ((16 : ℝ) • (1 : SqMat 2)) (1 : SqMat 2) L0 M0).IsHermitian := by
      rw [h_eq, isHermitian_fromBlocks_iff]
      exact ⟨by simp, by simp [conjTranspose_eq_transpose_of_trivial],
        by simp [conjTranspose_eq_transpose_of_trivial], hDelta_herm⟩
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨h_herm, fun z => ?_⟩
    let w : Fin 2 → ℝ := z ∘ Sum.inl
    let u1 : Fin 2 → ℝ := fun k => z (Sum.inr (Sum.inl k))
    let u2 : Fin 2 → ℝ := fun k => z (Sum.inr (Sum.inr k))
    have hz_eq : z = Sum.elim w (augState u1 u2) := by ext (k | (k | k)) <;> rfl
    rw [star_trivial, hz_eq, h_eq, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    have h_R : w ⬝ᵥ (R_st *ᵥ augState u1 u2) =
        ∑ k : Fin 2, (9 * w k * u1 k + w k * u2 k) := by
      dsimp only [R_st]
      rw [rowBlocks_mulVec_augState]
      simp [L0, M0, dotProduct, smul_mulVec, Fin.sum_univ_two]; ring
    have h_RT : augState u1 u2 ⬝ᵥ (R_stᵀ *ᵥ w) =
        ∑ k : Fin 2, (9 * w k * u1 k + w k * u2 k) := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, h_R]
    simp only [dotProduct_add, neg_mulVec, dotProduct_neg, h_R, h_RT]
    have h_eval :
        w ⬝ᵥ (((16 : ℝ) • (1 : SqMat 2)) *ᵥ w) +
          -(∑ k : Fin 2, (9 * w k * u1 k + w k * u2 k)) +
          (-(∑ k : Fin 2, (9 * w k * u1 k + w k * u2 k)) +
            augState u1 u2 ⬝ᵥ (matrixDelta L0 M0 *ᵥ augState u1 u2)) =
          ∑ k : Fin 2, (8 * (u1 k - w k) ^ 2 + (u1 k + u2 k - w k) ^ 2 + 7 * w k ^ 2) := by
      rw [matrixDelta_def, augState_def, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp [L0, M0, dotProduct, smul_mulVec, Fin.sum_univ_two]; ring
    rw [h_eval]; exact Finset.sum_nonneg fun k _ => by positivity

/-- Feasibility of offline optimization problem **OP4** for `benchmarkFMJS` and
`benchmarkController` with $\Psi_{\imath xx, \upsilon} = I_2$ and
$\Psi_{\imath\eta\eta, \upsilon} = I_2$. -/
theorem benchmark_op4_feasible :
    OP4Feasible benchmarkFMJS benchmarkController
      (fun _ _ => (1 : SqMat 2)) (fun _ _ => (1 : SqMat 2))
      ((1 / 4 : ℝ) • (1 : SqMat 2)) ((1 / 4 : ℝ) • (1 : SqMat 2)) := by
  refine ⟨fun _ _ => Matrix.PosDef.one, fun _ _ => Matrix.PosDef.one, fun i ħ υ ω => ?_⟩
  let S : SqMat 2 := (1 / 4 : ℝ) • (1 : SqMat 2)
  let R : SqMat 2 := (1 / 4 : ℝ) • (1 : SqMat 2)
  have h_xi : augRuleXi benchmarkFMJS benchmarkController i ħ υ =
      Matrix.fromBlocks ((1 / 4 : ℝ) • (1 : SqMat 2)) ((1 / 8 : ℝ) • (1 : SqMat 2))
        (0 : SqMat 2) ((1 / 4 : ℝ) • (1 : SqMat 2)) := by
    rw [augRuleXi_def, benchmarkFMJS_tildePi]
    have hBC : benchmarkFMJS.B i ħ * benchmarkController.C i υ = (1 / 8 : ℝ) • (1 : SqMat 2) := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [benchmarkFMJS, benchmarkController] <;> norm_num
    rw [hBC]; rfl
  have h_psi : ∀ (a b : Fin 2),
      augPsi (fun _ _ : Fin 2 => (1 : SqMat 2)) (fun _ _ : Fin 2 => (1 : SqMat 2)) a b =
        (1 : AugMat 2) := fun _ _ => by
    rw [augPsi_def, fromBlocks_one]
  have hP_sum : ∑ j : Fin 2, benchmarkFMJS.P i j = 1 := by
    have h := congr_fun benchmarkFMJS.isTransition.2 i
    simpa [mulVec, dotProduct] using h
  have h_neg_eq :
      -lemma5Matrix benchmarkFMJS benchmarkController
        (fun _ _ => (1 : SqMat 2)) (fun _ _ => (1 : SqMat 2)) S R i ħ υ ω =
      Matrix.fromBlocks ((5 / 8 : ℝ) • (1 : SqMat 2)) 0 0 ((29 / 32 : ℝ) • (1 : SqMat 2)) := by
    change -((augRuleXi benchmarkFMJS benchmarkController i ħ υ)ᵀ *
      (∑ j : Fin 2, benchmarkFMJS.P i j •
        augPsi (fun _ _ => (1 : SqMat 2)) (fun _ _ => (1 : SqMat 2)) j ω) *
      augRuleXi benchmarkFMJS benchmarkController i ħ υ -
      augPsi (fun _ _ => (1 : SqMat 2)) (fun _ _ => (1 : SqMat 2)) i υ +
      augStateProjᵀ * S * augStateProj +
      (augControlGain benchmarkController i υ)ᵀ * R * augControlGain benchmarkController i υ) = _
    have h_sum_term :
        (∑ j : Fin 2, benchmarkFMJS.P i j •
          augPsi (fun _ _ : Fin 2 => (1 : SqMat 2)) (fun _ _ : Fin 2 => (1 : SqMat 2)) j ω) =
        (1 : AugMat 2) := by
      simp_rw [h_psi, ← Finset.sum_smul, hP_sum, one_smul]
    have h_proj : (augStateProj : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
        Matrix.of fun r c => Sum.elim ((1 : SqMat 2) r) ((0 : SqMat 2) r) c := rfl
    have h_gain : augControlGain benchmarkController i υ =
        Matrix.of fun r c =>
          Sum.elim (benchmarkController.K i υ r) (benchmarkController.C i υ r) c := rfl
    rw [h_sum_term, Matrix.mul_one, h_psi, h_xi, h_proj, h_gain]
    ext (r | r) (c | c) <;>
      fin_cases r <;> fin_cases c <;>
      simp [S, R, benchmarkController, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Function.swap_def] <;>
      norm_num
  rw [h_neg_eq, posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_fromBlocks_iff.mpr ⟨by simp, by simp, by simp, by simp⟩, fun z hz => ?_⟩
  let x : Fin 2 → ℝ := z ∘ Sum.inl
  let η : Fin 2 → ℝ := z ∘ Sum.inr
  have hz_eq : z = Sum.elim x η := by ext (k | k) <;> rfl
  rw [star_trivial, hz_eq, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  have h_eval :
      x ⬝ᵥ (((5 / 8 : ℝ) • (1 : SqMat 2)) *ᵥ x + 0 *ᵥ η) +
        η ⬝ᵥ (0 *ᵥ x + ((29 / 32 : ℝ) • (1 : SqMat 2)) *ᵥ η) =
        (5 / 8 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) + (29 / 32 : ℝ) * (η 0 ^ 2 + η 1 ^ 2) := by
    simp [dotProduct, smul_mulVec, Fin.sum_univ_two]; ring
  rw [h_eval]
  refine lt_of_le_of_ne (by positivity) (fun heq => hz ?_)
  have s0 : 0 ≤ x 0 ^ 2 := sq_nonneg _
  have s1 : 0 ≤ x 1 ^ 2 := sq_nonneg _
  have s2 : 0 ≤ η 0 ^ 2 := sq_nonneg _
  have s3 : 0 ≤ η 1 ^ 2 := sq_nonneg _
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hη0 : η 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hη1 : η 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  ext (k | k) <;> fin_cases k <;> assumption

/-- Complete offline DPO-MPC synthesis bundle (`DPOMPCSynthesis`) for the non-degenerate
$N = 2, t = 2, v = 2, n_x = 2, n_u = 2$ system `benchmarkFMJS` with strictly nonzero
$A, B, K, \mathcal{C}, \mathcal{A}_\eta$. -/
noncomputable def benchmarkSynthesis : DPOMPCSynthesis benchmarkFMJS 2 where
  S := (1 / 4 : ℝ) • (1 : SqMat 2)
  R := (1 / 4 : ℝ) • (1 : SqMat 2)
  Φ := (1 : SqMat 2)
  u_max := fun _ => (4 : ℝ)
  x_max := fun _ => (4 : ℝ)
  σ := (1 : ℝ)
  W := fun _ _ => (1 : SqMat 2)
  G := fun _ _ => (1 : SqMat 2)
  K_tilde := fun _ _ => -(1 / 2 : ℝ) • (1 : SqMat 2)
  U_mat := (1 : SqMat 2)
  X_mat := (1 : SqMat 2)
  h_op2 := benchmark_op2_feasible
  M := fun _ _ => (1 : SqMat 2)
  L := fun _ _ => (9 : ℝ) • (1 : SqMat 2)
  E := fun _ _ => (4 : ℝ) • (1 : SqMat 2)
  F := fun _ _ => -(2 : ℝ) • (1 : SqMat 2)
  X := fun _ _ => -(1 / 2 : ℝ) • (1 : SqMat 2)
  Y := fun _ _ _ _ => -(2 : ℝ) • (1 : SqMat 2)
  U_bold := (16 : ℝ) • (1 : SqMat 2)
  X_bold := (16 : ℝ) • (1 : SqMat 2)
  h_op3 := benchmark_op3_feasible
  hEF := fun _ _ => by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  ctrl := benchmarkController
  hK := benchmarkController_recoveredGain.symm
  hX := fun _ _ => by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [benchmarkController, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  hY := fun _ _ _ _ => by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [benchmarkController, Matrix.mul_apply, Fin.sum_univ_two]
  Psi_xx := fun _ _ => (1 : SqMat 2)
  Psi_eta := fun _ _ => (1 : SqMat 2)
  h_op4 := benchmark_op4_feasible

/-- Rule-level ellipsoid matrix dominance $W_{\imath,\hbar}^{-1} \ge L_{\imath,\upsilon}^{-1}$
for `benchmarkSynthesis`. -/
theorem benchmarkSynthesis_h_dom (i ħ υ : Fin 2) :
    ((benchmarkSynthesis.W i ħ)⁻¹ - (benchmarkSynthesis.L i υ)⁻¹).PosSemidef := by
  have h_inv : ((9 : ℝ) • (1 : SqMat 2))⁻¹ = (1 / 9 : ℝ) • (1 : SqMat 2) := by
    simpa using inv_smul_one_sqMat2 (by norm_num : (9 : ℝ) ≠ 0)
  change ((1 : SqMat 2)⁻¹ - ((9 : ℝ) • (1 : SqMat 2))⁻¹).PosSemidef
  rw [inv_one, h_inv]
  have h_diff : (1 : SqMat 2) - (1 / 9 : ℝ) • (1 : SqMat 2) = (8 / 9 : ℝ) • (1 : SqMat 2) := by
    ext r c; fin_cases r <;> fin_cases c <;> simp <;> norm_num
  rw [h_diff]
  exact (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 8 / 9)).posSemidef

/-- Pathwise contractivity holds on every mode transition of `benchmarkSynthesis` because
$\mathcal{P}_{\imath,\upsilon}$ and $\Xi_{\imath,\hbar\upsilon}$ are mode-independent and the
strict **OP3** dynamic LMI holds. -/
theorem benchmark_pathwise_contractivity (i j ħ υ ω : Fin 2) (_ : 0 < benchmarkFMJS.P i j) :
    (-((augRuleXi benchmarkFMJS benchmarkSynthesis.ctrl i ħ υ)ᵀ *
        benchmarkSynthesis.calP j ω *
        augRuleXi benchmarkFMJS benchmarkSynthesis.ctrl i ħ υ -
      benchmarkSynthesis.calP i υ)).PosSemidef := by
  have h_rule := benchmarkSynthesis.perturbation_design_guarantees.2.1 i ħ υ ω
  change (-((augRuleXi benchmarkFMJS benchmarkSynthesis.ctrl i ħ υ)ᵀ *
      (∑ k : Fin 2, benchmarkFMJS.P i k • benchmarkSynthesis.calP k ω) *
      augRuleXi benchmarkFMJS benchmarkSynthesis.ctrl i ħ υ -
    benchmarkSynthesis.calP i υ)).PosDef at h_rule
  have hP_sum : ∑ k : Fin 2, benchmarkFMJS.P i k = 1 := by
    have h := congr_fun benchmarkFMJS.isTransition.2 i
    simpa [mulVec, dotProduct] using h
  have h_calP_const : ∀ k : Fin 2, benchmarkSynthesis.calP k ω = benchmarkSynthesis.calP j ω :=
    fun _ => rfl
  have h_sum : (∑ k : Fin 2, benchmarkFMJS.P i k • benchmarkSynthesis.calP k ω) =
      benchmarkSynthesis.calP j ω := by
    simp_rw [h_calP_const, ← Finset.sum_smul, hP_sum, one_smul]
  rw [h_sum] at h_rule
  exact h_rule.posSemidef

/-- **Strict Feasible-Region Expansion** (non-degenerate analogue of Figure 1): For
`benchmarkSynthesis`, the terminal constraint set $\Sigma_{x, \imath}$ is strictly contained in
the projected initial feasible region $\Sigma_{x\xi, \imath}$, witnessed by $x_0 = [2, 0]^T$,
which lies outside $\Sigma_{x, \imath}$ yet inside $\Sigma_{x\xi, \imath}$ and admits an
**OP5**-feasible initial controller state $\eta_0$. -/
theorem benchmark_strict_feasible_region_expansion (i : Fin 2)
    {θ ϑ : Fin 2 → ℝ} (hθ : IsMembershipWeight θ) (hϑ : IsMembershipWeight ϑ) :
    terminalConstraintSet benchmarkSynthesis.terminalP benchmarkSynthesis.σ i θ ⊂
      projectedFeasibleRegion benchmarkSynthesis.L i ϑ ∧
    (![(2 : ℝ), 0] ∉ terminalConstraintSet benchmarkSynthesis.terminalP benchmarkSynthesis.σ i θ) ∧
    (![(2 : ℝ), 0] ∈ projectedFeasibleRegion benchmarkSynthesis.L i ϑ) ∧
    (∃ η₀ : Fin 2 → ℝ,
      (-op5LMI (blendedCalP benchmarkSynthesis.calP i ϑ)
        (augState ![(2 : ℝ), 0] η₀)).PosSemidef) := by
  have h_sub :=
    theorem1_terminal_subset_initial_feasible benchmarkSynthesis i hθ hϑ benchmarkSynthesis_h_dom
  have h_blP : blendedP benchmarkSynthesis.terminalP i θ = (1 : SqMat 2) := by
    rw [blendedP_def]
    have h_each : ∀ ħ : Fin 2, benchmarkSynthesis.terminalP i ħ = (1 : SqMat 2) := fun _ => by
      rw [DPOMPCSynthesis.terminalP_def]
      change (1 : ℝ) • (1 : SqMat 2)⁻¹ = (1 : SqMat 2)
      simp
    simp_rw [h_each, ← Finset.sum_smul, hθ.sum_eq_one, one_smul]
  have h_blL : blendedL benchmarkSynthesis.L i ϑ = (9 : ℝ) • (1 : SqMat 2) := by
    rw [blendedL_def]
    have h_each : ∀ υ : Fin 2, benchmarkSynthesis.L i υ = (9 : ℝ) • (1 : SqMat 2) :=
      fun _ => rfl
    simp_rw [h_each, ← Finset.sum_smul, hϑ.sum_eq_one, one_smul]
  have h_not_term :
      ![(2 : ℝ), 0] ∉
        terminalConstraintSet benchmarkSynthesis.terminalP benchmarkSynthesis.σ i θ := by
    rw [mem_terminalConstraintSet_iff, h_blP, quadNormSq_one_eq_dotProduct_self]
    simp [benchmarkSynthesis, dotProduct, Fin.sum_univ_two]; norm_num
  have h_in_proj : ![(2 : ℝ), 0] ∈ projectedFeasibleRegion benchmarkSynthesis.L i ϑ := by
    rw [mem_projectedFeasibleRegion_iff, h_blL,
      inv_smul_one_sqMat2 (by norm_num : (9 : ℝ) ≠ 0), quadNormSq_smul_matrix,
      quadNormSq_one_eq_dotProduct_self]
    simp [dotProduct, Fin.sum_univ_two]; norm_num
  have h_strict :
      terminalConstraintSet benchmarkSynthesis.terminalP benchmarkSynthesis.σ i θ ⊂
        projectedFeasibleRegion benchmarkSynthesis.L i ϑ :=
    Set.ssubset_iff_subset_ne.mpr ⟨h_sub, fun heq => h_not_term (heq.symm ▸ h_in_proj)⟩
  have h_op5 := theorem1_initial_op5_feasibility_of_rule_const benchmarkSynthesis i
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hϑ h_in_proj
  exact ⟨h_strict, h_not_term, h_in_proj, ⟨_, h_op5.2⟩⟩

/-- **Joint Stochastic Theorem 1 Verification** on `benchmarkSynthesis`: exercises initial **OP5**
feasibility for $x_0 = [2, 0]^T \in \Sigma_{x\xi, 0} \setminus \Sigma_{x, 0}$, inductive
mean-square invariance and mean-square hard constraints on `benchmarkFMJS.modeLaw 0`, inductive
pathwise recursive feasibility and pathwise hard constraints along every mode path $\zeta$,
`SatisfiesLyapunovDecrease`, infinite-horizon cost bound, `IsMeanSquareStable`, Tonelli $\ell^2$
integrability, finite-time steering into $\Sigma_{x,\zeta_s}$ in mean square and in probability,
and terminal cost bound + mean-square stability inside $\Sigma_{x, 0}$. -/
theorem benchmark_theorem1_verification
    {θ_fn ϑ_fn : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x)) :
    let x₀ : Fin 2 → ℝ := ![2, 0]
    let x_term : Fin 2 → ℝ := ![1 / 2, 0]
    ∃ η₀ : Fin 2 → ℝ,
      (-op5LMI (blendedCalP benchmarkSynthesis.calP 0 (ϑ_fn x₀)) (augState x₀ η₀)).PosSemidef ∧
      (∀ s : ℕ, dpoExpectedEllipsoid benchmarkSynthesis θ_fn ϑ_fn 0 x₀ η₀ s ≤ 1) ∧
      (∀ (ζ : ℕ → Fin 2), ζ 0 = 0 → ∀ s : ℕ,
        satisfiesInputConstraint benchmarkSynthesis.u_max
          (dpoControlTrajectory benchmarkFMJS benchmarkSynthesis.ctrl θ_fn ϑ_fn x₀ η₀ ζ s) ∧
        satisfiesStateConstraint benchmarkSynthesis.Φ benchmarkSynthesis.x_max
          (dpoStateTrajectory benchmarkFMJS benchmarkSynthesis.ctrl θ_fn ϑ_fn x₀ η₀ ζ s)) ∧
      SatisfiesLyapunovDecrease
        (dpoExpectedLyapunov benchmarkSynthesis θ_fn ϑ_fn 0 x₀ η₀)
        (dpoExpectedStageCost benchmarkSynthesis θ_fn ϑ_fn 0 x₀ η₀) ∧
      IsMeanSquareStable benchmarkFMJS (fun _ => Set.univ)
        (fun x => dpoStateTrajectory benchmarkFMJS benchmarkSynthesis.ctrl θ_fn ϑ_fn x η₀) ∧
      (∃ s₀ : ℕ, ∀ s ≥ s₀,
        ∫ ζ, terminalLyapunov benchmarkSynthesis.terminalP (ζ s)
          (θ_fn (dpoStateTrajectory benchmarkFMJS benchmarkSynthesis.ctrl θ_fn ϑ_fn x₀ η₀ ζ s))
          (dpoStateTrajectory benchmarkFMJS benchmarkSynthesis.ctrl θ_fn ϑ_fn x₀ η₀ ζ s)
          ∂(benchmarkFMJS.modeLaw 0) ≤ benchmarkSynthesis.σ) ∧
      (x_term ∈ terminalConstraintSet benchmarkSynthesis.terminalP benchmarkSynthesis.σ 0
        (θ_fn x_term) ∧
        IsMeanSquareStable benchmarkFMJS (fun _ => Set.univ)
          (terminalTrajectory benchmarkFMJS benchmarkSynthesis.ctrl.K θ_fn ϑ_fn)) := by
  intro x₀ x_term
  obtain ⟨_, _, _, ⟨η₀, h_op5_0⟩⟩ :=
    benchmark_strict_feasible_region_expansion 0 (hθ x₀) (hϑ x₀)
  have h_ms := theorem1_mean_square_invariance_trajectory benchmarkSynthesis hθ hϑ 0 h_op5_0
  have h_dpo_stab := theorem1_dpo_cost_and_mean_square_stability benchmarkSynthesis hθ hϑ 0 x₀ η₀
  have h_steer := theorem1_dpo_steers_into_terminalConstraintSet benchmarkSynthesis hθ hϑ 0 x₀ η₀
  have hx_term : x_term ∈ terminalConstraintSet benchmarkSynthesis.terminalP
      benchmarkSynthesis.σ 0 (θ_fn x_term) := by
    have h_blP : blendedP benchmarkSynthesis.terminalP 0 (θ_fn x_term) = (1 : SqMat 2) := by
      rw [blendedP_def]
      have h_each : ∀ ħ : Fin 2, benchmarkSynthesis.terminalP 0 ħ = (1 : SqMat 2) := fun _ => by
        rw [DPOMPCSynthesis.terminalP_def]
        change (1 : ℝ) • (1 : SqMat 2)⁻¹ = (1 : SqMat 2)
        simp
      simp_rw [h_each, ← Finset.sum_smul, (hθ x_term).sum_eq_one, one_smul]
    rw [mem_terminalConstraintSet_iff, h_blP, quadNormSq_one_eq_dotProduct_self]
    simp [x_term, benchmarkSynthesis, dotProduct, Fin.sum_univ_two]; norm_num
  have h_term_stab := theorem1_terminal_cost_and_mean_square_stability benchmarkSynthesis hθ hϑ 0
    hx_term
  refine ⟨η₀, h_op5_0, h_ms.2.1, fun ζ hζ0 s => ?_, h_dpo_stab.1, h_dpo_stab.2.2.2.1,
    h_steer.2.1, hx_term, h_term_stab.2.2.2.2.1⟩
  have h_op5_ζ : (-op5LMI (blendedCalP benchmarkSynthesis.calP (ζ 0) (ϑ_fn x₀))
      (augState x₀ η₀)).PosSemidef := by rwa [hζ0]
  have h_path := theorem1_pathwise_recursive_feasibility_trajectory benchmarkSynthesis hθ hϑ
    benchmark_pathwise_contractivity (fun k => benchmarkP_pos (ζ k) (ζ (k + 1))) h_op5_ζ s
  exact ⟨h_path.2.2.1, h_path.2.2.2⟩

/-! ### 3. Exact Nonlinear Robot Arm Equivalence and Sector-Nonlinearity Membership Weights -/

private theorem robotArmTheta_sector_eq (t : ℝ) :
    robotArmTheta1 t * t + robotArmBeta * robotArmTheta2 t * t = Real.sin t := by
  by_cases ht : t = 0
  · subst ht; simp
  · have hbeta : 1 - robotArmBeta ≠ 0 := sub_ne_zero.mpr robotArmBeta_lt_one.ne'
    have hden : (1 - robotArmBeta) * t ≠ 0 := mul_ne_zero hbeta ht
    rw [robotArmTheta2, robotArmTheta1, ite_eq_right_iff.mpr (fun h => (ht h).elim)]
    field_simp
    ring

/-- Exact equivalence between the two-rule Takagi–Sugeno fuzzy blended state update of
`robotArmFMJS` under `robotArmTheta x` and the Euler-discretized nonlinear single-link robot arm
dynamics. -/
theorem robotArmFMJS_stepState_eq_nonlinear (i : Fin 4) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    robotArmFMJS.stepState i (robotArmTheta x) x u =
      ![x 0 + robotArmT * x 1,
        x 1 - robotArmT * robotArmMass i * robotArmG * robotArmL / robotArmInertia i *
          Real.sin (x 0) -
          robotArmT * robotArmViscousR / robotArmInertia i * x 1 +
          robotArmT / robotArmInertia i * u 0] := by
  ext k
  fin_cases k
  · simp [FMJS.stepState_def, FMJS.blendedA_def, FMJS.blendedB_def, Fin.sum_univ_two,
      dotProduct, robotArmTheta, robotArmFMJS, robotArmB]
    have hsum := robotArmTheta1_add_robotArmTheta2 (x 0)
    linear_combination (x 0 + robotArmT * x 1) * hsum
  · simp [FMJS.stepState_def, FMJS.blendedA_def, FMJS.blendedB_def, Fin.sum_univ_two,
      dotProduct, robotArmTheta, robotArmFMJS, robotArmB]
    have hsum := robotArmTheta1_add_robotArmTheta2 (x 0)
    have hsec := robotArmTheta_sector_eq (x 0)
    linear_combination
      -(robotArmT * robotArmMass i * robotArmG * robotArmL / robotArmInertia i) * hsec +
      ((1 - robotArmT * robotArmViscousR / robotArmInertia i) * x 1 +
        robotArmT / robotArmInertia i * u 0) * hsum

private theorem robotArmTheta1_neg (t : ℝ) : robotArmTheta1 (-t) = robotArmTheta1 t := by
  by_cases ht : t = 0
  · subst ht; simp
  · have ht' : -t ≠ 0 := neg_ne_zero.mpr ht
    rw [robotArmTheta1, ite_eq_right_iff.mpr (fun h => (ht' h).elim),
      robotArmTheta1, ite_eq_right_iff.mpr (fun h => (ht h).elim), Real.sin_neg]
    rw [show -Real.sin t - robotArmBeta * -t = -(Real.sin t - robotArmBeta * t) by ring,
      show (1 - robotArmBeta) * -t = -((1 - robotArmBeta) * t) by ring, neg_div_neg_eq]

private theorem robotArmTheta1_bounds_of_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ 3) :
    0 ≤ robotArmTheta1 t ∧ robotArmTheta1 t ≤ 1 := by
  rcases ht0.eq_or_lt with rfl | ht
  · simp
  have h_one_sub : 0 < 1 - robotArmBeta := sub_pos.mpr robotArmBeta_lt_one
  have hden : 0 < (1 - robotArmBeta) * t := mul_pos h_one_sub ht
  have h_beta_ub : robotArmBeta < (1 / 300 : ℝ) := by
    have h1 : robotArmBeta < (1e-2 : ℝ) / 3.14 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_d2
    linarith
  have h_sin_lb : robotArmBeta * t ≤ Real.sin t := by
    rcases le_or_gt t 2 with ht2 | ht2
    · have hcube : t - t ^ 3 / 6 < Real.sin t := Real.sin_gt_sub_cube ht
      have hpoly : (1 / 3 : ℝ) * t ≤ t - t ^ 3 / 6 := by
        have h1 : 0 ≤ t * (2 - t) := mul_nonneg ht.le (sub_nonneg.mpr ht2)
        have h2 : 0 ≤ t * (2 - t) * (2 + t) := mul_nonneg h1 (by linarith)
        linarith
      have hbeta : robotArmBeta * t < (1 / 3 : ℝ) * t :=
        mul_lt_mul_of_pos_right (by linarith) ht
      linarith
    · let u : ℝ := Real.pi - t
      have hu_gt : (0.14 : ℝ) < u := by linarith [Real.pi_gt_d2]
      have hu_pos : 0 < u := by linarith
      have hu_lt : u < (1.15 : ℝ) := by linarith [Real.pi_lt_d2]
      have hu_sq : u ^ 2 < (1.15 : ℝ) ^ 2 := by nlinarith
      have h_low : (0.1 : ℝ) < u - u ^ 3 / 6 := by
        calc (0.1 : ℝ)
            < (0.14 : ℝ) * (1 - (1.15 : ℝ) ^ 2 / 6) := by norm_num
          _ < u * (1 - (1.15 : ℝ) ^ 2 / 6) :=
              mul_lt_mul_of_pos_right hu_gt (by norm_num)
          _ < u * (1 - u ^ 2 / 6) :=
              mul_lt_mul_of_pos_left (by linarith) hu_pos
          _ = u - u ^ 3 / 6 := by ring
      have hsin_u : u - u ^ 3 / 6 < Real.sin u := Real.sin_gt_sub_cube hu_pos
      have hsin_eq : Real.sin u = Real.sin t := Real.sin_pi_sub t
      have hbeta : robotArmBeta * t < (0.1 : ℝ) := by
        calc robotArmBeta * t
            ≤ robotArmBeta * 3 := mul_le_mul_of_nonneg_left ht3 robotArmBeta_pos.le
          _ < (1 / 300 : ℝ) * 3 := mul_lt_mul_of_pos_right h_beta_ub (by norm_num)
          _ < (0.1 : ℝ) := by norm_num
      linarith
  have h_sin_ub : Real.sin t ≤ t :=
    (le_abs_self (Real.sin t)).trans (Real.abs_sin_le_abs.trans_eq (abs_of_pos ht))
  rw [robotArmTheta1, ite_eq_right_iff.mpr (fun h => (ht.ne' h).elim)]
  refine ⟨div_nonneg (sub_nonneg.mpr h_sin_lb) hden.le, (div_le_one hden).mpr ?_⟩
  rw [sub_mul, one_mul]
  linarith

/-- For any state $x \in \mathbb{R}^2$ satisfying $|x_1| \le 3$, the sector-nonlinearity fuzzy
membership vector `robotArmTheta x` forms a valid fuzzy membership weight distribution. -/
theorem isMembershipWeight_robotArmTheta_of_abs_le {x : Fin 2 → ℝ} (hx : |x 0| ≤ 3) :
    IsMembershipWeight (robotArmTheta x) := by
  rcases abs_le.mp hx with ⟨h_neg, h_pos⟩
  rcases le_or_gt 0 (x 0) with hx0 | hx0
  · obtain ⟨h0, h1⟩ := robotArmTheta1_bounds_of_nonneg hx0 h_pos
    exact isMembershipWeight_robotArmTheta_of_bounds h0 h1
  · obtain ⟨h0, h1⟩ := robotArmTheta1_bounds_of_nonneg (by linarith : 0 ≤ -x 0) (by linarith)
    rw [robotArmTheta1_neg] at h0 h1
    exact isMembershipWeight_robotArmTheta_of_bounds h0 h1

/-- At the simulation initial state $x_0 = [1.5, -1.5]^T$, `robotArmTheta robotArmX0` forms a
valid fuzzy membership weight distribution. -/
theorem isMembershipWeight_robotArmTheta_x0 :
    IsMembershipWeight (robotArmTheta robotArmX0) :=
  isMembershipWeight_robotArmTheta_of_abs_le (by simp [robotArmX0]; norm_num)

end Papers.arxiv_2408_14759

