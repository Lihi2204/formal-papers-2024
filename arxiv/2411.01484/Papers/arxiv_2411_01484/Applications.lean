module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chuanzhi Lv, Xunmin Yin, Hongdan Li, and Huanshui Zhang, "Optimal control of discrete-time
nonlinear systems", arXiv:2411.01484, https://arxiv.org/abs/2411.01484. Original paper copyright
(c) 2025 Chuanzhi Lv, Xunmin Yin, Hongdan Li, and Huanshui Zhang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Control.Riccati.FiniteHorizon
public import Papers.arxiv_2411_01484.CostateHessian
public import Papers.arxiv_2411_01484.OptimalControlDesign

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# MPC Implementation, LQR Benchmark, and AGV Tracking (`arXiv:2411.01484`, Sections III-D and IV)

This module formalizes Section III-D (*Implementation*, Algorithm 1), Section IV-A (*Analytical
solution verification: LQR*), and Section IV-B (*Application: Trajectory tracking control of AGV*)
of Chuanzhi Lv, Xunmin Yin, Hongdan Li, and Huanshui Zhang, *"Optimal control of discrete-time
nonlinear systems"* (`arXiv:2411.01484`):

1. **FBDE second-order solver and receding-horizon MPC**: `fbdeIterStep`,
   `fbdeIterSeq`, exact solver equivalence `fbdeIterSeq_eq_iterSeq` under $C^2$ regularity, and
   receding-horizon closed-loop MPC feedback `mpcStepControl` and rollout `mpcClosedLoopTrajectory`
   built on `Dynamics.stateRollout`.
2. **Scalar LQR analytical Riccati benchmark and global Q-superlinear convergence (Section IV-A)**:
   `lqrScalarMat`, `lqrTransition`, `lqrStageCost`, `lqrObjective`, bridge
   `lqrObjective_eq_lqrFiniteCost`, unique global optimality of `lqrAnalyticalControl`
   (`lqrObjective_eq_optimal_iff`), exact quadratic expansion (`lqrObjective_eq_quadratic`),
   positive-definite Hessian (`posDef_hessianMatrix_lqrObjective`), global Q-superlinear
   convergence (`tendsto_fbdeIterSeq_lqr`, `isLittleO_fbdeIterSeq_lqr`), and numerical benchmark
   instantiation `lqr_paper_benchmark_convergence`.
3. **AGV nonlinear kinematics, forward-Euler discretization, and circular tracking (Section IV-B)**:
   `agvVectorField`, `IsAGVContinuousSolution`, circular solutions
   `isAGVContinuousSolution_circular`, forward-Euler map `agvDiscreteStep` with
   consistency and $C^\infty$ smoothness, `agvTrackingStageCost` and `agvTrackingCost` with
   unconditional FBDE gradient/Hessian identities, positive-definite
   Hessian and local Q-superlinear convergence along discrete-feasible trajectories, and concrete
   instantiation `agv_paper_circular_tracking_convergence`.

## Main declarations

* `Papers.arxiv_2411_01484.fbdeIterStep`, `Papers.arxiv_2411_01484.fbdeIterSeq`,
  `Papers.arxiv_2411_01484.fbdeIterSeq_eq_iterSeq`, `Papers.arxiv_2411_01484.mpcStepControl`,
  `Papers.arxiv_2411_01484.mpcClosedLoopTrajectory`,
  `Papers.arxiv_2411_01484.mpcClosedLoopTrajectory_eq_stateRollout`,
  `Papers.arxiv_2411_01484.tendsto_mpcStepControl_of_tendsto_fbdeIterSeq`.
* `Papers.arxiv_2411_01484.lqrScalarMat`, `Papers.arxiv_2411_01484.lqrTransition`,
  `Papers.arxiv_2411_01484.lqrStageCost`, `Papers.arxiv_2411_01484.lqrObjective`,
  `Papers.arxiv_2411_01484.lqrAnalyticalControl`,
  `Papers.arxiv_2411_01484.lqrObjective_eq_lqrFiniteCost`,
  `Papers.arxiv_2411_01484.lqrObjective_lqrAnalyticalControl`,
  `Papers.arxiv_2411_01484.lqrObjective_lqrAnalyticalControl_le`,
  `Papers.arxiv_2411_01484.lqrObjective_eq_optimal_iff`,
  `Papers.arxiv_2411_01484.lqrObjective_eq_quadratic`,
  `Papers.arxiv_2411_01484.posDef_hessianMatrix_lqrObjective`,
  `Papers.arxiv_2411_01484.tendsto_fbdeIterSeq_lqr`,
  `Papers.arxiv_2411_01484.isLittleO_fbdeIterSeq_lqr`,
  `Papers.arxiv_2411_01484.lqr_paper_benchmark_convergence`.
* `Papers.arxiv_2411_01484.agvVectorField`, `Papers.arxiv_2411_01484.IsAGVContinuousSolution`,
  `Papers.arxiv_2411_01484.agvCircularTrajectory`, `Papers.arxiv_2411_01484.agvCircularControl`,
  `Papers.arxiv_2411_01484.isAGVContinuousSolution_circular`,
  `Papers.arxiv_2411_01484.agvDiscreteStep`,
  `Papers.arxiv_2411_01484.hasDerivAt_agvDiscreteStep_zero`,
  `Papers.arxiv_2411_01484.contDiff_agvDiscreteStep`,
  `Papers.arxiv_2411_01484.agvTrackingStageCost`,
  `Papers.arxiv_2411_01484.agvTrackingCost`, `Papers.arxiv_2411_01484.gradient_agvTrackingCost`,
  `Papers.arxiv_2411_01484.hessianMatrix_agvTrackingCost`,
  `Papers.arxiv_2411_01484.fbdeIterSeq_agvTrackingCost_eq_iterSeq`,
  `Papers.arxiv_2411_01484.agvTrackingCost_pos_of_ne`,
  `Papers.arxiv_2411_01484.posDef_hessianMatrix_agvTrackingCost`,
  `Papers.arxiv_2411_01484.exists_ball_tendsto_and_isLittleO_fbdeIterSeq_agvTrackingCost`,
  `Papers.arxiv_2411_01484.agv_paper_circular_tracking_convergence`.

## Source correspondence

* `T-arXiv.tex`, Section III-D (lines 362–395):
  `\label{alg:Framwork}` (`fbdeIterStep`, `fbdeIterSeq`, `fbdeIterSeq_eq_iterSeq`, `mpcStepControl`,
  `mpcClosedLoopTrajectory`, `mpcClosedLoopTrajectory_eq_stateRollout`,
  `tendsto_mpcStepControl_of_tendsto_fbdeIterSeq`).
* `T-arXiv.tex`, Section IV-A (lines 406–432): lines 408–416
  (`lqrScalarMat`, `lqrTransition`, `lqrStageCost`, `lqrObjective`, `lqrObjective_eq_lqrFiniteCost`,
  `lqrAnalyticalControl`, `lqrObjective_lqrAnalyticalControl`, `lqrObjective_eq_optimal_iff`,
  `lqrObjective_eq_quadratic`, `posDef_hessianMatrix_lqrObjective`, `tendsto_fbdeIterSeq_lqr`,
  `isLittleO_fbdeIterSeq_lqr`), and line 418 / `\label{fig_LQR}`
  (`lqr_paper_benchmark_convergence`).
* `T-arXiv.tex`, Section IV-B (lines 439–531): `\label{ODE_AGV}`
  (`agvVectorField`, `IsAGVContinuousSolution`, `agvCircularTrajectory`, `agvCircularControl`,
  `isAGVContinuousSolution_circular`), `\label{AGV}` (`agvDiscreteStep`,
  `hasDerivAt_agvDiscreteStep_zero`, `contDiff_agvDiscreteStep`), `\label{AGV_cost}`
  (`agvTrackingStageCost`, `agvTrackingCost`, `gradient_agvTrackingCost`,
  `hessianMatrix_agvTrackingCost`, `fbdeIterSeq_agvTrackingCost_eq_iterSeq`,
  `agvTrackingCost_pos_of_ne`, `posDef_hessianMatrix_agvTrackingCost`,
  `exists_ball_tendsto_and_isLittleO_fbdeIterSeq_agvTrackingCost`), and lines 484–490 /
  `\label{fig_AGV}` (`agv_paper_circular_tracking_convergence`).

## Formalization Notes

None in Sections III-D and IV.
-/

@[expose] public section

namespace Papers.arxiv_2411_01484

open Filter Matrix Set PaperLib
open scoped BigOperators Gradient InnerProductSpace ContDiff Topology Asymptotics

/-! ### 1. FBDE Second-Order Solver and Receding-Horizon MPC -/

section AlgorithmOneAndMPC

section FBDESolverDefs
variable {Np n m : ℕ} (R : Matrix (Fin (Np + 1) × Fin m) (Fin (Np + 1) × Fin m) ℝ)
  (Φ : Fin (Np + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
  (F : Fin (Np + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))

/-- One outer FBDE optimization step updating $z$ via `innerStep` on `stageFBDEHessianMatrix`
and `stageFBDEGradient`. -/
noncomputable def fbdeIterStep (i : ℕ) (z : EuclideanSpace ℝ (Fin (Np + 1) × Fin m)) :
    EuclideanSpace ℝ (Fin (Np + 1) × Fin m) :=
  z - innerStep R (stageFBDEHessianMatrix Φ F x₀ z) (stageFBDEGradient Φ F x₀ z) i
/-- Definitional unfolding of `fbdeIterStep`. -/
theorem fbdeIterStep_def (i : ℕ) (z : EuclideanSpace ℝ (Fin (Np + 1) × Fin m)) :
    fbdeIterStep R Φ F x₀ i z =
      z - innerStep R (stageFBDEHessianMatrix Φ F x₀ z) (stageFBDEGradient Φ F x₀ z) i := rfl
/-- Evaluation formula for `fbdeIterStep`. -/
@[simp, grind =] lemma fbdeIterStep_apply (i : ℕ) (z : EuclideanSpace ℝ (Fin (Np + 1) × Fin m)) :
    fbdeIterStep R Φ F x₀ i z =
      z - innerStep R (stageFBDEHessianMatrix Φ F x₀ z) (stageFBDEGradient Φ F x₀ z) i := rfl

/-- FBDE outer optimization iterate sequence $z_0$, $z_{i+1} = \mathrm{fbdeIterStep}(i, z_i)$. -/
noncomputable def fbdeIterSeq (z₀ : EuclideanSpace ℝ (Fin (Np + 1) × Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin (Np + 1) × Fin m)
  | 0 => z₀
  | i + 1 => fbdeIterStep R Φ F x₀ i (fbdeIterSeq z₀ i)
/-- Definitional recursion characterization of `fbdeIterSeq`. -/
theorem fbdeIterSeq_def (z₀ : EuclideanSpace ℝ (Fin (Np + 1) × Fin m)) (i : ℕ) :
    fbdeIterSeq R Φ F x₀ z₀ i = match i with
      | 0 => z₀ | k + 1 => fbdeIterStep R Φ F x₀ k (fbdeIterSeq R Φ F x₀ z₀ k) := by
  cases i <;> rfl
/-- Initial iterate $z_0$ of `fbdeIterSeq`. -/
@[simp, grind =] lemma fbdeIterSeq_zero (z₀ : EuclideanSpace ℝ (Fin (Np + 1) × Fin m)) :
    fbdeIterSeq R Φ F x₀ z₀ 0 = z₀ := rfl
/-- Successor step of `fbdeIterSeq`. -/
@[simp, grind =] lemma fbdeIterSeq_succ (z₀ : EuclideanSpace ℝ (Fin (Np + 1) × Fin m)) (i : ℕ) :
    fbdeIterSeq R Φ F x₀ z₀ (i + 1) = fbdeIterStep R Φ F x₀ i (fbdeIterSeq R Φ F x₀ z₀ i) := rfl
end FBDESolverDefs

/-- Single-step identity between `fbdeIterStep` and `iterStep` on `stageReducedCost` when all stage
costs and transitions are $C^2$. -/
theorem fbdeIterStep_eq_iterStep {Np n m : ℕ}
    (R : Matrix (Fin (Np + 1) × Fin m) (Fin (Np + 1) × Fin m) ℝ)
    {Φ : Fin (Np + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {F : Fin (Np + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)}
    (hΦ : ∀ k : Fin (Np + 1), ContDiff ℝ 2 (Function.uncurry (Φ k)))
    (hF : ∀ k : Fin (Np + 1), ContDiff ℝ 2 (Function.uncurry (F k)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (i : ℕ) (z : EuclideanSpace ℝ (Fin (Np + 1) × Fin m)) :
    fbdeIterStep R Φ F x₀ i z = iterStep R (stageReducedCost Φ F x₀) i z := by
  rw [fbdeIterStep_def, iterStep_def,
    gradient_stageReducedCost (fun k ↦ (hΦ k).of_le (by norm_num))
      (fun k ↦ (hF k).of_le (by norm_num)) x₀ z,
    hessianMatrix_stageReducedCost_eq hΦ hF x₀ z]

/-- When all stage costs $\Phi_k$ and transitions $F_k$ are $C^2$, the FBDE optimization sequence
`fbdeIterSeq R Φ F x₀ z₀` coincides identically with `iterSeq R (stageReducedCost Φ F x₀) z₀`. -/
theorem fbdeIterSeq_eq_iterSeq {Np n m : ℕ}
    (R : Matrix (Fin (Np + 1) × Fin m) (Fin (Np + 1) × Fin m) ℝ)
    {Φ : Fin (Np + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {F : Fin (Np + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)}
    (hΦ : ∀ k : Fin (Np + 1), ContDiff ℝ 2 (Function.uncurry (Φ k)))
    (hF : ∀ k : Fin (Np + 1), ContDiff ℝ 2 (Function.uncurry (F k)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin (Np + 1) × Fin m)) :
    fbdeIterSeq R Φ F x₀ z₀ = iterSeq R (stageReducedCost Φ F x₀) z₀ := by
  funext i; induction i with
  | zero => rw [fbdeIterSeq_zero, iterSeq_zero]
  | succ i ih => rw [fbdeIterSeq_succ, iterSeq_succ, ih, fbdeIterStep_eq_iterStep R hΦ hF]

section MPCRolloutDefs
variable {Np n m : ℕ} (R : Matrix (Fin (Np + 1) × Fin m) (Fin (Np + 1) × Fin m) ℝ)
  (Φ : ℕ → Fin (Np + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
  (F : ℕ → Fin (Np + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n))
  (FPlant : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (numSteps : ℕ) (z₀ : EuclideanSpace ℝ (Fin (Np + 1) × Fin m))

/-- Receding-horizon MPC feedback law extracting the initial stage control after `numSteps` inner
iterations of `fbdeIterSeq` on $(\Phi_{t_0}, F_{t_0})$. -/
noncomputable def mpcStepControl (t₀ : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) := controlAt (fbdeIterSeq R (Φ t₀) (F t₀) x z₀ numSteps) 0
/-- Definitional unfolding of `mpcStepControl`. -/
theorem mpcStepControl_def (t₀ : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    mpcStepControl R Φ F numSteps z₀ t₀ x =
      controlAt (fbdeIterSeq R (Φ t₀) (F t₀) x z₀ numSteps) 0 := rfl
/-- Evaluation formula for `mpcStepControl`. -/
@[simp, grind =] lemma mpcStepControl_apply (t₀ : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    mpcStepControl R Φ F numSteps z₀ t₀ x =
      controlAt (fbdeIterSeq R (Φ t₀) (F t₀) x z₀ numSteps) 0 := rfl

/-- Receding-horizon closed-loop state trajectory generated via `Dynamics.stateRollout` under plant
`FPlant` and feedback `mpcStepControl`. -/
noncomputable def mpcClosedLoopTrajectory (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  Dynamics.stateRollout
    (fun t₀ x _ ↦ FPlant t₀ x (mpcStepControl R Φ F numSteps z₀ t₀ x)) x₀ (fun _ ↦ ()) t
/-- Definitional unfolding of `mpcClosedLoopTrajectory` via `Dynamics.stateRollout`. -/
theorem mpcClosedLoopTrajectory_def (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    mpcClosedLoopTrajectory R Φ F FPlant numSteps z₀ x₀ t =
      Dynamics.stateRollout
        (fun t₀ x _ ↦ FPlant t₀ x (mpcStepControl R Φ F numSteps z₀ t₀ x)) x₀ (fun _ ↦ ()) t := rfl
/-- Initial state $x_0$ of `mpcClosedLoopTrajectory`. -/
@[simp, grind =] lemma mpcClosedLoopTrajectory_zero (x₀ : EuclideanSpace ℝ (Fin n)) :
    mpcClosedLoopTrajectory R Φ F FPlant numSteps z₀ x₀ 0 = x₀ := rfl
/-- One-step plant transition of `mpcClosedLoopTrajectory` under `mpcStepControl`. -/
@[simp, grind =] lemma mpcClosedLoopTrajectory_succ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℕ) :
    mpcClosedLoopTrajectory R Φ F FPlant numSteps z₀ x₀ (t₀ + 1) =
      FPlant t₀ (mpcClosedLoopTrajectory R Φ F FPlant numSteps z₀ x₀ t₀)
        (mpcStepControl R Φ F numSteps z₀ t₀
          (mpcClosedLoopTrajectory R Φ F FPlant numSteps z₀ x₀ t₀)) := by
  rw [mpcClosedLoopTrajectory_def, Dynamics.stateRollout_succ, ← mpcClosedLoopTrajectory_def]

/-- Characterization of `mpcClosedLoopTrajectory` as `Dynamics.stateRollout FPlant x₀` driven by
the closed-loop feedback control sequence. -/
theorem mpcClosedLoopTrajectory_eq_stateRollout (x₀ : EuclideanSpace ℝ (Fin n)) :
    mpcClosedLoopTrajectory R Φ F FPlant numSteps z₀ x₀ =
      Dynamics.stateRollout FPlant x₀ fun t₀ ↦
        mpcStepControl R Φ F numSteps z₀ t₀
          (mpcClosedLoopTrajectory R Φ F FPlant numSteps z₀ x₀ t₀) :=
  (Dynamics.isStateTrajectory_iff_eq_stateRollout _ _ _ _).mp
    ⟨mpcClosedLoopTrajectory_zero _ _ _ _ _ _ _, mpcClosedLoopTrajectory_succ _ _ _ _ _ _ _⟩
end MPCRolloutDefs

/-- Convergence of `mpcStepControl` to `controlAt zStar 0` when `fbdeIterSeq` converges to
`zStar`. -/
theorem tendsto_mpcStepControl_of_tendsto_fbdeIterSeq {Np n m : ℕ}
    {R : Matrix (Fin (Np + 1) × Fin m) (Fin (Np + 1) × Fin m) ℝ}
    {Φ : ℕ → Fin (Np + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {F : ℕ → Fin (Np + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)}
    {z₀ zStar : EuclideanSpace ℝ (Fin (Np + 1) × Fin m)} {t₀ : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hlim : Tendsto (fbdeIterSeq R (Φ t₀) (F t₀) x z₀) atTop (𝓝 zStar)) :
    Tendsto (fun numSteps ↦ mpcStepControl R Φ F numSteps z₀ t₀ x) atTop
      (𝓝 (controlAt zStar 0)) :=
  ((controlAtCLM Np m 0).continuous.tendsto zStar).comp hlim

end AlgorithmOneAndMPC

/-! ### 2. Scalar LQR Analytical Benchmark and Global Q-Superlinear Convergence -/

section LQRBenchmark

/-- $1 \times 1$ real matrix carrier representing a scalar parameter $c \in \mathbb{R}$. -/
def lqrScalarMat (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
/-- Definitional unfolding of `lqrScalarMat`. -/
theorem lqrScalarMat_def (c : ℝ) : lqrScalarMat c = Matrix.of fun _ _ ↦ c := rfl
/-- Entry evaluation of `lqrScalarMat`. -/
@[simp, grind =] lemma lqrScalarMat_apply (c : ℝ) (i j : Fin 1) : lqrScalarMat c i j = c := rfl

private lemma lqrScalarMat_eq_smul_one (c : ℝ) :
    lqrScalarMat c = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp

private lemma posSemidef_lqrScalarMat {c : ℝ} (hc : 0 ≤ c) : (lqrScalarMat c).PosSemidef :=
  lqrScalarMat_eq_smul_one c ▸ Matrix.PosSemidef.one.smul hc

private lemma posDef_lqrScalarMat {c : ℝ} (hc : 0 < c) : (lqrScalarMat c).PosDef :=
  lqrScalarMat_eq_smul_one c ▸ Matrix.PosDef.one.smul hc

private lemma dotProduct_lqrScalarMat_mulVec (c : ℝ) (v : Fin 1 → ℝ) :
    v ⬝ᵥ (lqrScalarMat c *ᵥ v) = c * (v 0) ^ 2 := by simp [dotProduct, mulVec]; ring

/-- Scalar linear state transition $x_{k+1} = a x_k + b u_k$ on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def lqrTransition (a b : ℝ) (x u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ a * x.ofLp 0 + b * u.ofLp 0
/-- Definitional unfolding of `lqrTransition`. -/
theorem lqrTransition_def (a b : ℝ) (x u : EuclideanSpace ℝ (Fin 1)) :
    lqrTransition a b x u = WithLp.toLp 2 fun _ ↦ a * x.ofLp 0 + b * u.ofLp 0 := rfl
/-- Coordinate evaluation of `lqrTransition`. -/
@[simp, grind =] lemma lqrTransition_ofLp (a b : ℝ) (x u : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    (lqrTransition a b x u).ofLp i = a * x.ofLp 0 + b * u.ofLp 0 := rfl

/-- Stage-indexed scalar LQR cost for horizon $M + 1$, combining running quadratic costs
$q x_k^2 + r u_k^2$ with terminal penalty $p (a x_M + b u_M)^2$ at $k = M$. -/
noncomputable def lqrStageCost (a b q r p : ℝ) {M : ℕ} (k : Fin (M + 1))
    (x u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if k.val < M then q * (x.ofLp 0) ^ 2 + r * (u.ofLp 0) ^ 2
  else q * (x.ofLp 0) ^ 2 + r * (u.ofLp 0) ^ 2 + p * (a * x.ofLp 0 + b * u.ofLp 0) ^ 2
/-- Definitional unfolding of `lqrStageCost`. -/
theorem lqrStageCost_def (a b q r p : ℝ) {M : ℕ} (k : Fin (M + 1))
    (x u : EuclideanSpace ℝ (Fin 1)) :
    lqrStageCost a b q r p k x u = if k.val < M then q * (x.ofLp 0) ^ 2 + r * (u.ofLp 0) ^ 2
      else q * (x.ofLp 0) ^ 2 + r * (u.ofLp 0) ^ 2 + p * (a * x.ofLp 0 + b * u.ofLp 0) ^ 2 := rfl
/-- Running stage cost of `lqrStageCost` for $k < M$. -/
@[simp, grind =] lemma lqrStageCost_of_lt (a b q r p : ℝ) {M : ℕ} {k : Fin (M + 1)} (hk : k.val < M)
    (x u : EuclideanSpace ℝ (Fin 1)) :
    lqrStageCost a b q r p k x u = q * (x.ofLp 0) ^ 2 + r * (u.ofLp 0) ^ 2 := by
  simp [lqrStageCost_def, hk]
/-- Final active stage cost of `lqrStageCost` at `Fin.last M`. -/
@[simp, grind =] lemma lqrStageCost_last (a b q r p : ℝ) {M : ℕ} (x u : EuclideanSpace ℝ (Fin 1)) :
    lqrStageCost a b q r p (Fin.last M) x u =
      q * (x.ofLp 0) ^ 2 + r * (u.ofLp 0) ^ 2 + p * (a * x.ofLp 0 + b * u.ofLp 0) ^ 2 := by
  simp [lqrStageCost_def]

private lemma lqrStageCost_eq_uniform (a b q r p : ℝ) {M : ℕ} (k : Fin (M + 1))
    (x u : EuclideanSpace ℝ (Fin 1)) :
    lqrStageCost a b q r p k x u = q * (x.ofLp 0) ^ 2 + r * (u.ofLp 0) ^ 2 +
      (if k.val < M then 0 else p) * (a * x.ofLp 0 + b * u.ofLp 0) ^ 2 := by
  rw [lqrStageCost_def]; split_ifs <;> ring

/-- Unconstrained reduced objective $J(x_0, z)$ of the horizon-$(M + 1)$ scalar LQR problem. -/
noncomputable def lqrObjective (a b q r p : ℝ) (M : ℕ) (x₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin (M + 1) × Fin 1)) : ℝ :=
  stageReducedCost (lqrStageCost a b q r p) (fun _ ↦ lqrTransition a b)
    (WithLp.toLp 2 fun _ ↦ x₀) z
/-- Definitional unfolding of `lqrObjective`. -/
theorem lqrObjective_def (a b q r p : ℝ) (M : ℕ) (x₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin (M + 1) × Fin 1)) : lqrObjective a b q r p M x₀ z =
      stageReducedCost (lqrStageCost a b q r p) (fun _ ↦ lqrTransition a b)
        (WithLp.toLp 2 fun _ ↦ x₀) z := rfl
/-- Evaluation formula for `lqrObjective`. -/
@[simp, grind =] lemma lqrObjective_apply (a b q r p : ℝ) (M : ℕ) (x₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin (M + 1) × Fin 1)) : lqrObjective a b q r p M x₀ z =
      stageReducedCost (lqrStageCost a b q r p) (fun _ ↦ lqrTransition a b)
        (WithLp.toLp 2 fun _ ↦ x₀) z := rfl

/-- Smoothness (`ContDiff ℝ s`) of `lqrTransition`. -/
theorem contDiff_lqrTransition (a b : ℝ) {s : WithTop ℕ∞} :
    ContDiff ℝ s (Function.uncurry (lqrTransition a b)) := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let incl0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 1) 1)
  rw [show Function.uncurry (lqrTransition a b) = fun w ↦ incl0 (a * proj0 w.1 + b * proj0 w.2) by
    funext ⟨x, u⟩; ext i; fin_cases i; simp [incl0, proj0]]
  exact incl0.contDiff.comp ((contDiff_const.mul (proj0.contDiff.comp contDiff_fst)).add
    (contDiff_const.mul (proj0.contDiff.comp contDiff_snd)))

/-- Smoothness (`ContDiff ℝ s`) of `lqrStageCost` at every stage $k$. -/
theorem contDiff_lqrStageCost (a b q r p : ℝ) {M : ℕ} {s : WithTop ℕ∞} (k : Fin (M + 1)) :
    ContDiff ℝ s (Function.uncurry (lqrStageCost a b q r p k)) := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hx : ContDiff ℝ s (fun w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      proj0 w.1) := proj0.contDiff.comp contDiff_fst
  have hu : ContDiff ℝ s (fun w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      proj0 w.2) := proj0.contDiff.comp contDiff_snd
  rw [show Function.uncurry (lqrStageCost a b q r p k) = fun w ↦ q * (proj0 w.1) ^ 2 +
      r * (proj0 w.2) ^ 2 + (if k.val < M then 0 else p) * (a * proj0 w.1 + b * proj0 w.2) ^ 2 from
    funext fun ⟨x, u⟩ ↦ lqrStageCost_eq_uniform a b q r p k x u]
  exact ((contDiff_const.mul (hx.pow 2)).add (contDiff_const.mul (hu.pow 2))).add
    (contDiff_const.mul (((contDiff_const.mul hx).add (contDiff_const.mul hu)).pow 2))

/-- Smoothness (`ContDiff ℝ s`) of `lqrObjective`. -/
theorem contDiff_lqrObjective (a b q r p : ℝ) (M : ℕ) (x₀ : ℝ) {s : WithTop ℕ∞} :
    ContDiff ℝ s (lqrObjective a b q r p M x₀) :=
  contDiff_stageReducedCost (contDiff_lqrStageCost a b q r p)
    (fun _ ↦ contDiff_lqrTransition a b) _

private lemma stageTrajectory_lqrTransition_eq_controlTrajectory (a b : ℝ) (M : ℕ) (x₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin (M + 1) × Fin 1)) {k : ℕ} (hk : k ≤ M + 1) :
    (stageTrajectory (fun _ ↦ lqrTransition a b) (WithLp.toLp 2 fun _ ↦ x₀) z k).ofLp =
      Matrix.controlTrajectory (lqrScalarMat a) (lqrScalarMat b) (fun _ ↦ x₀)
        (fun t ↦ (controlSeq z t).ofLp) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < M + 1 := Nat.lt_of_succ_le hk
    have h0 := congrFun (ih (Nat.le_of_lt hk')) 0
    rw [stageTrajectory_succ_of_lt _ _ _ hk', Matrix.controlTrajectory_succ, controlSeq_of_lt z hk']
    ext i; fin_cases i; simp [mulVec, dotProduct, h0]

/-- Identity between `lqrObjective` and `Matrix.lqrFiniteCost` on $1 \times 1$ scalar matrices. -/
theorem lqrObjective_eq_lqrFiniteCost (a b q r p : ℝ) (M : ℕ) (x₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin (M + 1) × Fin 1)) :
    lqrObjective a b q r p M x₀ z =
      Matrix.lqrFiniteCost (lqrScalarMat a) (lqrScalarMat b) (lqrScalarMat q) (lqrScalarMat r)
        (lqrScalarMat p) (M + 1) (fun _ ↦ x₀) (fun k ↦ (controlSeq z k).ofLp) := by
  set uSeq : ℕ → Fin 1 → ℝ := fun k ↦ (controlSeq z k).ofLp
  rw [lqrObjective_def, stageReducedCost_def, Fin.sum_univ_castSucc, Matrix.lqrFiniteCost_succ]
  set xTraj := Matrix.controlTrajectory (lqrScalarMat a) (lqrScalarMat b) (fun _ ↦ x₀) uSeq
  have hsum : (∑ k : Fin M, lqrStageCost a b q r p k.castSucc
        (stageTrajectory (fun _ ↦ lqrTransition a b) (WithLp.toLp 2 fun _ ↦ x₀) z k.castSucc.val)
        (controlAt z k.castSucc)) = ∑ k ∈ Finset.range M,
        (xTraj k ⬝ᵥ (lqrScalarMat q *ᵥ xTraj k) + uSeq k ⬝ᵥ (lqrScalarMat r *ᵥ uSeq k)) := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lqrStageCost_of_lt a b q r p (by simp [Fin.val_castSucc, k.isLt]), Fin.val_castSucc,
      stageTrajectory_lqrTransition_eq_controlTrajectory a b M x₀ z (by omega),
      dotProduct_lqrScalarMat_mulVec, dotProduct_lqrScalarMat_mulVec,
      show (controlAt z k.castSucc).ofLp 0 = uSeq k.val 0 by
        simp [uSeq, show k.val < M + 1 by omega]; rfl]
  rw [hsum]; congr 1; simp only [Fin.val_last, lqrStageCost_last]
  have hxM : (stageTrajectory (fun _ ↦ lqrTransition a b) (WithLp.toLp 2 fun _ ↦ x₀) z M).ofLp 0 =
      xTraj M 0 :=
    congrFun (stageTrajectory_lqrTransition_eq_controlTrajectory a b M x₀ z (Nat.le_succ M)) 0
  have huM : uSeq M 0 = (controlAt z (Fin.last M)).ofLp 0 := by simp [uSeq, Nat.lt_succ_self M]; rfl
  have hxM1 : xTraj (M + 1) 0 = a * xTraj M 0 + b * (controlAt z (Fin.last M)).ofLp 0 := by
    change Matrix.controlTrajectory (lqrScalarMat a) (lqrScalarMat b)
      (fun _ ↦ x₀) uSeq (M + 1) 0 = _
    rw [Matrix.controlTrajectory_succ]; simp [xTraj, mulVec, dotProduct, huM]
  rw [hxM, dotProduct_lqrScalarMat_mulVec, dotProduct_lqrScalarMat_mulVec,
    dotProduct_lqrScalarMat_mulVec, hxM1, huM]

/-- Analytical optimal stacked control $z^* \in \mathbb{R}^{(M+1) \times 1}$ given by backward
discrete Riccati recursion `Matrix.lqrOptimalControl`. -/
noncomputable def lqrAnalyticalControl (a b q r p : ℝ) (M : ℕ) (x₀ : ℝ) :
    EuclideanSpace ℝ (Fin (M + 1) × Fin 1) :=
  stackControls fun k ↦ WithLp.toLp 2 (Matrix.lqrOptimalControl (lqrScalarMat a) (lqrScalarMat b)
    (lqrScalarMat q) (lqrScalarMat r) (lqrScalarMat p) (M + 1) (fun _ ↦ x₀) k.val)
/-- Definitional unfolding of `lqrAnalyticalControl`. -/
theorem lqrAnalyticalControl_def (a b q r p : ℝ) (M : ℕ) (x₀ : ℝ) :
    lqrAnalyticalControl a b q r p M x₀ = stackControls fun k ↦ WithLp.toLp 2
      (Matrix.lqrOptimalControl (lqrScalarMat a) (lqrScalarMat b) (lqrScalarMat q)
        (lqrScalarMat r) (lqrScalarMat p) (M + 1) (fun _ ↦ x₀) k.val) := rfl
/-- Stage extraction of `lqrAnalyticalControl`. -/
@[simp, grind =] lemma controlAt_lqrAnalyticalControl (a b q r p : ℝ) (M : ℕ) (x₀ : ℝ)
    (k : Fin (M + 1)) : controlAt (lqrAnalyticalControl a b q r p M x₀) k = WithLp.toLp 2
      (Matrix.lqrOptimalControl (lqrScalarMat a) (lqrScalarMat b) (lqrScalarMat q)
        (lqrScalarMat r) (lqrScalarMat p) (M + 1) (fun _ ↦ x₀) k.val) :=
  controlAt_stackControls _ k

private lemma controlSeq_lqrAnalyticalControl_ofLp (a b q r p : ℝ) (M : ℕ) (x₀ : ℝ) :
    (fun k ↦ (controlSeq (lqrAnalyticalControl a b q r p M x₀) k).ofLp) =
      Matrix.lqrOptimalControl (lqrScalarMat a) (lqrScalarMat b) (lqrScalarMat q)
        (lqrScalarMat r) (lqrScalarMat p) (M + 1) (fun _ ↦ x₀) := by
  funext k; by_cases hk : k < M + 1
  · rw [controlSeq_of_lt _ hk, controlAt_lqrAnalyticalControl]
  · rw [controlSeq_of_le _ (not_lt.mp hk),
      Matrix.lqrOptimalControl_of_le _ _ _ _ _ _ _ (not_lt.mp hk)]; rfl

/-- Exact optimal value $x_0^2 P^{(M+1)}_{0,0}$ of `lqrObjective` at `lqrAnalyticalControl` when
$q \ge 0$, $r > 0$, and $p \ge 0$. -/
theorem lqrObjective_lqrAnalyticalControl (a b : ℝ) {q r p : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hp : 0 ≤ p) (M : ℕ) (x₀ : ℝ) :
    lqrObjective a b q r p M x₀ (lqrAnalyticalControl a b q r p M x₀) =
      x₀ ^ 2 * Matrix.riccatiIter (lqrScalarMat a) (lqrScalarMat b) (lqrScalarMat q)
        (lqrScalarMat r) (lqrScalarMat p) (M + 1) 0 0 := by
  rw [lqrObjective_eq_lqrFiniteCost, controlSeq_lqrAnalyticalControl_ofLp,
    Matrix.lqrFiniteCost_lqrOptimalControl (lqrScalarMat a) (lqrScalarMat b)
      (posSemidef_lqrScalarMat hq) (posDef_lqrScalarMat hr) (posSemidef_lqrScalarMat hp)
      (M + 1) (fun _ ↦ x₀)]
  simp [dotProduct, mulVec]; ring

/-- Global optimality of `lqrAnalyticalControl` for `lqrObjective` under $q \ge 0$, $r > 0$,
and $p \ge 0$. -/
theorem lqrObjective_lqrAnalyticalControl_le (a b : ℝ) {q r p : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hp : 0 ≤ p) (M : ℕ) (x₀ : ℝ) (z : EuclideanSpace ℝ (Fin (M + 1) × Fin 1)) :
    lqrObjective a b q r p M x₀ (lqrAnalyticalControl a b q r p M x₀) ≤
      lqrObjective a b q r p M x₀ z := by
  rw [lqrObjective_eq_lqrFiniteCost, lqrObjective_eq_lqrFiniteCost,
    controlSeq_lqrAnalyticalControl_ofLp]
  exact Matrix.lqrFiniteCost_lqrOptimalControl_le (lqrScalarMat a) (lqrScalarMat b)
    (posSemidef_lqrScalarMat hq) (posDef_lqrScalarMat hr) (posSemidef_lqrScalarMat hp)
    (M + 1) (fun _ ↦ x₀) _

/-- Under $q \ge 0$, $r > 0$, and $p \ge 0$, `lqrAnalyticalControl` is the unique global minimizer
of `lqrObjective`. -/
theorem lqrObjective_eq_optimal_iff (a b : ℝ) {q r p : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hp : 0 ≤ p) (M : ℕ) (x₀ : ℝ) (z : EuclideanSpace ℝ (Fin (M + 1) × Fin 1)) :
    lqrObjective a b q r p M x₀ z =
        lqrObjective a b q r p M x₀ (lqrAnalyticalControl a b q r p M x₀) ↔
      z = lqrAnalyticalControl a b q r p M x₀ := by
  rw [lqrObjective_eq_lqrFiniteCost, lqrObjective_eq_lqrFiniteCost,
    controlSeq_lqrAnalyticalControl_ofLp, Matrix.lqrFiniteCost_eq_optimal_iff (lqrScalarMat a)
      (lqrScalarMat b) (posSemidef_lqrScalarMat hq) (posDef_lqrScalarMat hr)
      (posSemidef_lqrScalarMat hp) (M + 1) (fun _ ↦ x₀)]
  refine ⟨fun h ↦ ?_, fun h k _ ↦ ?_⟩
  · ext ⟨k, i⟩; fin_cases i
    have hk := congrFun (h k.val k.isLt) 0
    rwa [controlSeq_coe, controlAt_ofLp] at hk
  · subst h; exact congrFun (controlSeq_lqrAnalyticalControl_ofLp a b q r p M x₀) k

private def controlCoordLM (M : ℕ) (k : Fin (M + 1)) :
    EuclideanSpace ℝ (Fin (M + 1) × Fin 1) →ₗ[ℝ] ℝ where
  toFun v := v.ofLp (k, 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private lemma controlCoordLM_apply (M : ℕ) (k : Fin (M + 1))
    (v : EuclideanSpace ℝ (Fin (M + 1) × Fin 1)) : controlCoordLM M k v = v.ofLp (k, 0) := rfl

private noncomputable def lqrZeroStateLM (a b : ℝ) (M : ℕ) :
    ℕ → (EuclideanSpace ℝ (Fin (M + 1) × Fin 1) →ₗ[ℝ] ℝ)
  | 0 => 0
  | k + 1 => if hk : k < M + 1 then a • lqrZeroStateLM a b M k + b • controlCoordLM M ⟨k, hk⟩
      else lqrZeroStateLM a b M k

private lemma stageTrajectory_lqrTransition_add (a b : ℝ) (M : ℕ) (x₀ : ℝ)
    (z v : EuclideanSpace ℝ (Fin (M + 1) × Fin 1)) {k : ℕ} (hk : k ≤ M + 1) :
    (stageTrajectory (fun _ ↦ lqrTransition a b) (WithLp.toLp 2 fun _ ↦ x₀) (z + v) k).ofLp 0 =
      (stageTrajectory (fun _ ↦ lqrTransition a b) (WithLp.toLp 2 fun _ ↦ x₀) z k).ofLp 0 +
        lqrZeroStateLM a b M k v := by
  induction k with
  | zero => simp [lqrZeroStateLM]
  | succ k ih =>
    have hk' : k < M + 1 := Nat.lt_of_succ_le hk
    rw [stageTrajectory_succ_of_lt _ _ _ hk', stageTrajectory_succ_of_lt _ _ _ hk',
      lqrTransition_ofLp, lqrTransition_ofLp, ih (Nat.le_of_lt hk')]
    simp only [lqrZeroStateLM, hk', ↓reduceDIte, LinearMap.add_apply, LinearMap.smul_apply,
      controlCoordLM_apply, smul_eq_mul, controlAt_add, PiLp.add_apply, controlAt_ofLp]; ring

private lemma stageTrajectory_lqr_zero_eq (a b : ℝ) (M : ℕ)
    (v : EuclideanSpace ℝ (Fin (M + 1) × Fin 1)) {k : ℕ} (hk : k ≤ M + 1) :
    (stageTrajectory (fun _ ↦ lqrTransition a b) (WithLp.toLp 2 fun _ ↦ (0 : ℝ)) v k).ofLp 0 =
      lqrZeroStateLM a b M k v := by
  let z0 : EuclideanSpace ℝ (Fin (M + 1) × Fin 1) := 0
  have h0 : (stageTrajectory (fun _ ↦ lqrTransition a b)
      (WithLp.toLp 2 fun _ ↦ (0 : ℝ)) z0 k).ofLp 0 = 0 := by
    rw [stageTrajectory_lqrTransition_eq_controlTrajectory a b M 0 z0 hk]
    have hc0 : (fun t ↦ (controlSeq z0 t).ofLp) = 0 := by
      funext t; by_cases ht : t < M + 1
      · rw [controlSeq_of_lt _ ht, controlAt_zero]; rfl
      · rw [controlSeq_of_le _ (not_lt.mp ht)]; rfl
    rw [hc0, show (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 from rfl,
      Matrix.controlTrajectory_zero_init_zero_control]; rfl
  simpa [z0, h0] using stageTrajectory_lqrTransition_add a b M 0 z0 v hk

private noncomputable def rankOneSymmMat {ι : Type*} [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ L (EuclideanSpace.single i 1) * L (EuclideanSpace.single j 1)

@[simp] private lemma rankOneSymmMat_apply {ι : Type*} [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) (i j : ι) :
    rankOneSymmMat L i j = L (EuclideanSpace.single i 1) * L (EuclideanSpace.single j 1) := rfl

private lemma dotProduct_rankOneSymmMat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) (v : EuclideanSpace ℝ ι) :
    v.ofLp ⬝ᵥ (rankOneSymmMat L *ᵥ v.ofLp) = (L v) ^ 2 := by
  have hv : v = ∑ i : ι, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  have hLv : L v = ∑ i : ι, v.ofLp i * L (EuclideanSpace.single i 1) := by
    conv_lhs => rw [hv]
    simp [map_sum, map_smul, smul_eq_mul]
  rw [hLv, sq, Finset.sum_mul]
  simp only [dotProduct, mulVec, rankOneSymmMat_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def lqrQuadMatrix (a b q r p : ℝ) (M : ℕ) :
    Matrix (Fin (M + 1) × Fin 1) (Fin (M + 1) × Fin 1) ℝ :=
  (2 : ℝ) • ∑ k : Fin (M + 1), (q • rankOneSymmMat (lqrZeroStateLM a b M k.val) +
    r • rankOneSymmMat (controlCoordLM M k) + (if k.val < M then 0 else p) •
      rankOneSymmMat (a • lqrZeroStateLM a b M k.val + b • controlCoordLM M k))

private lemma isSymm_lqrQuadMatrix (a b q r p : ℝ) (M : ℕ) :
    (lqrQuadMatrix a b q r p M).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, lqrQuadMatrix, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.add_apply, rankOneSymmMat_apply, smul_eq_mul, mul_comm]

private lemma half_dotProduct_lqrQuadMatrix_eq (a b q r p : ℝ) (M : ℕ)
    (v : EuclideanSpace ℝ (Fin (M + 1) × Fin 1)) :
    (1 / 2 : ℝ) * (v.ofLp ⬝ᵥ (lqrQuadMatrix a b q r p M *ᵥ v.ofLp)) =
      lqrObjective a b q r p M 0 v := by
  simp only [lqrQuadMatrix, smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
    dotProduct_sum, add_mulVec, dotProduct_add, dotProduct_rankOneSymmMat_mulVec,
    LinearMap.add_apply, LinearMap.smul_apply, controlCoordLM_apply, lqrObjective_def,
    stageReducedCost_def]
  rw [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lqrStageCost_eq_uniform, stageTrajectory_lqr_zero_eq a b M v (Nat.le_of_lt k.isLt),
    controlAt_ofLp]

private lemma lqrObjective_shift_decomp (a b q r p : ℝ) (M : ℕ) (x₀ : ℝ)
    (zStar : EuclideanSpace ℝ (Fin (M + 1) × Fin 1)) :
    ∃ L : EuclideanSpace ℝ (Fin (M + 1) × Fin 1) →ₗ[ℝ] ℝ,
      ∀ v : EuclideanSpace ℝ (Fin (M + 1) × Fin 1), lqrObjective a b q r p M x₀ (zStar + v) =
        lqrObjective a b q r p M x₀ zStar + L v +
          (1 / 2 : ℝ) * (v.ofLp ⬝ᵥ (lqrQuadMatrix a b q r p M *ᵥ v.ofLp)) := by
  let xStar : Fin (M + 1) → ℝ := fun k ↦
    (stageTrajectory (fun _ ↦ lqrTransition a b) (WithLp.toLp 2 fun _ ↦ x₀) zStar k.val).ofLp 0
  refine ⟨∑ k : Fin (M + 1), ((2 * q * xStar k) • lqrZeroStateLM a b M k.val +
    (2 * r * zStar.ofLp (k, 0)) • controlCoordLM M k +
    (2 * (if k.val < M then 0 else p) * (a * xStar k + b * zStar.ofLp (k, 0))) •
      (a • lqrZeroStateLM a b M k.val + b • controlCoordLM M k)), fun v ↦ ?_⟩
  rw [half_dotProduct_lqrQuadMatrix_eq]
  simp only [lqrObjective_def, stageReducedCost_def, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lqrStageCost_eq_uniform, lqrStageCost_eq_uniform, lqrStageCost_eq_uniform,
    stageTrajectory_lqrTransition_add a b M x₀ zStar v (Nat.le_of_lt k.isLt),
    stageTrajectory_lqr_zero_eq a b M v (Nat.le_of_lt k.isLt)]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, controlCoordLM_apply,
    controlAt_add, PiLp.add_apply, controlAt_ofLp, xStar]; ring

private lemma hessianMatrix_const_add_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (c₀ : ℝ) (zStar z : EuclideanSpace ℝ ι) :
    Optimization.hessianMatrix (fun w : EuclideanSpace ℝ ι ↦
      c₀ + (1 / 2 : ℝ) * ((w - zStar).ofLp ⬝ᵥ (H *ᵥ (w - zStar).ofLp))) z = H := by
  let B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (H *ᵥ v.ofLp)
      map_add' := fun _ _ ↦ by ext; simp [mulVec_add]
      map_smul' := fun _ _ ↦ by ext; simp [mulVec_smul] }
  let q : EuclideanSpace ℝ ι → ℝ :=
    fun w ↦ c₀ + (1 / 2 : ℝ) * ((w - zStar).ofLp ⬝ᵥ (H *ᵥ (w - zStar).ofLp))
  have hHcomm : ∀ a b : ι → ℝ, a ⬝ᵥ (H *ᵥ b) = b ⬝ᵥ (H *ᵥ a) := fun a b ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH.eq, dotProduct_comm]
  have hBinner : ∀ u v : EuclideanSpace ℝ ι, ⟪B u, v⟫_ℝ = u.ofLp ⬝ᵥ (H *ᵥ v.ofLp) := fun u v ↦ by
    calc ⟪B u, v⟫_ℝ = ∑ k : ι, v.ofLp k * (H *ᵥ u.ofLp) k := by simp [B, PiLp.inner_apply]
      _ = u.ofLp ⬝ᵥ (H *ᵥ v.ofLp) := hHcomm v.ofLp u.ofLp
  have hgrad_at : ∀ y : EuclideanSpace ℝ ι, HasGradientAt q (B (y - zStar)) y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt,
      show q = fun w ↦ c₀ + (1 / 2 : ℝ) * ⟪B (w - zStar), w - zStar⟫_ℝ by
        funext w; simp only [q, hBinner]]
    have hf2 : HasFDerivAt (fun w ↦ w - zStar) (ContinuousLinearMap.id ℝ _) y :=
      (hasFDerivAt_id y).sub_const zStar
    have hf1 : HasFDerivAt (fun w ↦ B (w - zStar)) B y :=
      (B.hasFDerivAt.comp y hf2).congr_fderiv (ContinuousLinearMap.comp_id B)
    refine (((hf1.inner ℝ hf2).const_mul (1 / 2 : ℝ)).const_add c₀).congr_fderiv ?_
    ext dy
    change (1 / 2 : ℝ) * (⟪B (y - zStar), dy⟫_ℝ + ⟪B dy, y - zStar⟫_ℝ) = ⟪B (y - zStar), dy⟫_ℝ
    rw [hBinner, hBinner, hHcomm dy.ofLp (y - zStar).ofLp]; ring
  let toDualCLM : EuclideanSpace ℝ ι →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ ι) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad_fd : HasFDerivAt (∇ q) B z := by
    rw [show ∇ q = fun y ↦ B y - B zStar by funext y; rw [(hgrad_at y).gradient, map_sub]]
    exact B.hasFDerivAt.sub_const (B zStar)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ q) z := by
    rw [show fderiv ℝ q = toDualCLM ∘ ∇ q by
      funext y; rw [(hgrad_at y).hasFDerivAt.fderiv]; change _ = toDualCLM (∇ q y)
      rw [(hgrad_at y).gradient]; rfl]
    exact (toDualCLM.hasFDerivAt.comp z hgrad_fd).differentiableAt
  ext j k; rw [Optimization.hessianMatrix_eq_fderiv_gradient hfderiv_diff j k, hgrad_fd.fderiv]
  change (H *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) k = H j k
  rw [show (H *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) k = H k j by simp [mulVec, dotProduct],
    hH.apply k j]

private lemma lqrObjective_eq_quadMatrix_expansion (a b : ℝ) {q r p : ℝ} (hq : 0 ≤ q)
    (hr : 0 < r) (hp : 0 ≤ p) (M : ℕ) (x₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin (M + 1) × Fin 1)) :
    let zStar := lqrAnalyticalControl a b q r p M x₀
    lqrObjective a b q r p M x₀ z = lqrObjective a b q r p M x₀ zStar +
      (1 / 2 : ℝ) * ((z - zStar).ofLp ⬝ᵥ (lqrQuadMatrix a b q r p M *ᵥ (z - zStar).ofLp)) := by
  intro zStar; obtain ⟨L, hdecomp⟩ := lqrObjective_shift_decomp a b q r p M x₀ zStar
  have hneg : ∀ w : EuclideanSpace ℝ (Fin (M + 1) × Fin 1), ¬ L w < 0 := fun w hLw ↦ by
    let Qw := w.ofLp ⬝ᵥ (lqrQuadMatrix a b q r p M *ᵥ w.ofLp); let t : ℝ := -L w / (|Qw| + 1)
    have ht_pos : 0 < t := div_pos (by linarith) (by positivity)
    have hmin := lqrObjective_lqrAnalyticalControl_le a b hq hr hp M x₀ (zStar + t • w)
    have hexp := hdecomp (t • w)
    have hq_smul : (t • w).ofLp ⬝ᵥ (lqrQuadMatrix a b q r p M *ᵥ (t • w).ofLp) = t ^ 2 * Qw := by
      change (t • w.ofLp) ⬝ᵥ (lqrQuadMatrix a b q r p M *ᵥ (t • w.ofLp)) = _
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [map_smul, smul_eq_mul, hq_smul] at hexp
    have hprod : t * Qw ≤ -L w :=
      (mul_le_mul_of_nonneg_left (by linarith [le_abs_self Qw] : Qw ≤ |Qw| + 1) ht_pos.le).trans_eq
        (div_mul_cancel₀ (-L w) (by positivity))
    have hquad : (1 / 2 : ℝ) * (t ^ 2 * Qw) ≤ -(1 / 2 : ℝ) * (t * L w) := by
      have := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (1 / 2 : ℝ) * t); nlinarith
    dsimp only [zStar] at hexp; nlinarith
  have hL0 : L (z - zStar) = 0 := by
    have h1 := not_lt.mp (hneg (z - zStar)); have h2 := not_lt.mp (hneg (-(z - zStar)))
    rw [map_neg] at h2; linarith
  have hz := hdecomp (z - zStar); rwa [add_sub_cancel, hL0, add_zero] at hz

private lemma hessianMatrix_lqrObjective_eq_lqrQuadMatrix (a b : ℝ) {q r p : ℝ} (hq : 0 ≤ q)
    (hr : 0 < r) (hp : 0 ≤ p) (M : ℕ) (x₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin (M + 1) × Fin 1)) :
    Optimization.hessianMatrix (lqrObjective a b q r p M x₀) z = lqrQuadMatrix a b q r p M := by
  let zStar := lqrAnalyticalControl a b q r p M x₀
  rw [funext (lqrObjective_eq_quadMatrix_expansion a b hq hr hp M x₀)]
  exact hessianMatrix_const_add_quad (isSymm_lqrQuadMatrix a b q r p M) _ zStar z

/-- Exact second-order quadratic expansion of `lqrObjective` around `lqrAnalyticalControl`. -/
theorem lqrObjective_eq_quadratic (a b : ℝ) {q r p : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hp : 0 ≤ p) (M : ℕ) (x₀ : ℝ) (z : EuclideanSpace ℝ (Fin (M + 1) × Fin 1)) :
    let zStar := lqrAnalyticalControl a b q r p M x₀
    let H := Optimization.hessianMatrix (lqrObjective a b q r p M x₀) zStar
    lqrObjective a b q r p M x₀ z = lqrObjective a b q r p M x₀ zStar +
      (1 / 2 : ℝ) * ((z - zStar).ofLp ⬝ᵥ (H *ᵥ (z - zStar).ofLp)) := by
  intro zStar H; dsimp only [H]
  rw [hessianMatrix_lqrObjective_eq_lqrQuadMatrix a b hq hr hp M x₀ zStar]
  exact lqrObjective_eq_quadMatrix_expansion a b hq hr hp M x₀ z

/-- Under $q \ge 0$, $r > 0$, and $p \ge 0$, the Hessian matrix of `lqrObjective` at any $z$ is
strictly positive definite. -/
theorem posDef_hessianMatrix_lqrObjective (a b : ℝ) {q r p : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hp : 0 ≤ p) (M : ℕ) (x₀ : ℝ) (z : EuclideanSpace ℝ (Fin (M + 1) × Fin 1)) :
    (Optimization.hessianMatrix (lqrObjective a b q r p M x₀) z).PosDef := by
  rw [hessianMatrix_lqrObjective_eq_lqrQuadMatrix a b hq hr hp M x₀ z]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_lqrQuadMatrix a b q r p M)) fun v hv ↦ ?_
  let w : EuclideanSpace ℝ (Fin (M + 1) × Fin 1) := WithLp.toLp 2 v
  have hnorm_pos : 0 < ‖w‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hv (congrArg WithLp.ofLp h0))
  have hhalf := half_dotProduct_lqrQuadMatrix_eq a b q r p M w
  have hlow : r * ‖w‖ ^ 2 ≤ lqrObjective a b q r p M 0 w := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, lqrObjective_def, stageReducedCost_def,
      show (∑ idx : Fin (M + 1) × Fin 1, r * ‖w.ofLp idx‖ ^ 2) =
          ∑ k : Fin (M + 1), r * (w.ofLp (k, 0)) ^ 2 by
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [lqrStageCost_def, controlAt_ofLp]; split_ifs
    · nlinarith [sq_nonneg ((stageTrajectory (fun _ ↦ lqrTransition a b)
        (WithLp.toLp 2 fun _ ↦ 0) w k.val).ofLp 0)]
    · nlinarith [sq_nonneg ((stageTrajectory (fun _ ↦ lqrTransition a b)
        (WithLp.toLp 2 fun _ ↦ 0) w k.val).ofLp 0),
        sq_nonneg (a * (stageTrajectory (fun _ ↦ lqrTransition a b)
          (WithLp.toLp 2 fun _ ↦ 0) w k.val).ofLp 0 + b * w.ofLp (k, 0))]
  change 0 < star v ⬝ᵥ (lqrQuadMatrix a b q r p M *ᵥ v); rw [star_trivial]
  change 0 < w.ofLp ⬝ᵥ (lqrQuadMatrix a b q r p M *ᵥ w.ofLp); nlinarith

/-- Under $q \ge 0$, $r > 0$, $p \ge 0$, and $\bar r > 0$, `fbdeIterSeq` with $R = \bar r I$
converges globally to `lqrAnalyticalControl` from every initial control guess $z_0$. -/
theorem tendsto_fbdeIterSeq_lqr (a b : ℝ) {q r p rBar : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hp : 0 ≤ p) (hrBar : 0 < rBar) (M : ℕ) (x₀ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin (M + 1) × Fin 1)) :
    let R := rBar • (1 : Matrix (Fin (M + 1) × Fin 1) (Fin (M + 1) × Fin 1) ℝ)
    Tendsto (fbdeIterSeq R (lqrStageCost a b q r p) (fun _ ↦ lqrTransition a b)
      (WithLp.toLp 2 fun _ ↦ x₀) z₀) atTop (𝓝 (lqrAnalyticalControl a b q r p M x₀)) := by
  intro R; let zStar := lqrAnalyticalControl a b q r p M x₀
  let H := Optimization.hessianMatrix (lqrObjective a b q r p M x₀) zStar
  rw [fbdeIterSeq_eq_iterSeq R (contDiff_lqrStageCost a b q r p)
      (fun _ ↦ contDiff_lqrTransition a b),
    show stageReducedCost (lqrStageCost a b q r p) (fun _ ↦ lqrTransition a b)
        (WithLp.toLp 2 fun _ ↦ x₀) = fun z ↦
          (1 / 2 : ℝ) * ((z - zStar).ofLp ⬝ᵥ (H *ᵥ (z - zStar).ofLp)) +
            lqrObjective a b q r p M x₀ zStar by
      funext z; rw [← lqrObjective_def, lqrObjective_eq_quadratic a b hq hr hp M x₀ z, add_comm]]
  exact tendsto_iterSeq_quadratic (Matrix.PosDef.one.smul hrBar)
    (posDef_hessianMatrix_lqrObjective a b hq hr hp M x₀ zStar) zStar _ z₀

/-- Under $q \ge 0$, $r > 0$, $p \ge 0$, and $\bar r > 0$, `fbdeIterSeq` with $R = \bar r I$
converges globally Q-superlinearly to `lqrAnalyticalControl` from every initial guess $z_0$. -/
theorem isLittleO_fbdeIterSeq_lqr (a b : ℝ) {q r p rBar : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hp : 0 ≤ p) (hrBar : 0 < rBar) (M : ℕ) (x₀ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin (M + 1) × Fin 1)) :
    let R := rBar • (1 : Matrix (Fin (M + 1) × Fin 1) (Fin (M + 1) × Fin 1) ℝ)
    let zStar := lqrAnalyticalControl a b q r p M x₀
    let seq := fbdeIterSeq R (lqrStageCost a b q r p) (fun _ ↦ lqrTransition a b)
      (WithLp.toLp 2 fun _ ↦ x₀) z₀
    (fun i ↦ seq (i + 1) - zStar) =o[atTop] (fun i ↦ seq i - zStar) := by
  intro R zStar seq; let H := Optimization.hessianMatrix (lqrObjective a b q r p M x₀) zStar
  have hseq : seq = iterSeq R (fun z ↦
      (1 / 2 : ℝ) * ((z - zStar).ofLp ⬝ᵥ (H *ᵥ (z - zStar).ofLp)) +
        lqrObjective a b q r p M x₀ zStar) z₀ := by
    dsimp only [seq]
    rw [fbdeIterSeq_eq_iterSeq R (contDiff_lqrStageCost a b q r p)
      (fun _ ↦ contDiff_lqrTransition a b)]
    congr 1; funext z
    rw [← lqrObjective_def, lqrObjective_eq_quadratic a b hq hr hp M x₀ z, add_comm]
  rw [hseq]; exact isLittleO_iterSeq_quadratic (Matrix.PosDef.one.smul hrBar)
    (posDef_hessianMatrix_lqrObjective a b hq hr hp M x₀ zStar) zStar _ z₀

private lemma lqrAnalyticalControl_ne_zero_of_ne_zero {a b q r p x₀ : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : 0 < r) (hp : 0 < p) (hx₀ : x₀ ≠ 0) (M : ℕ) :
    lqrAnalyticalControl a b q r p M x₀ ≠ 0 := by
  intro hz0
  have hu0 : Matrix.lqrOptimalControl (lqrScalarMat a) (lqrScalarMat b) (lqrScalarMat q)
      (lqrScalarMat r) (lqrScalarMat p) (M + 1) (fun _ ↦ x₀) = 0 := by
    rw [← controlSeq_lqrAnalyticalControl_ofLp, hz0]
    funext k; by_cases hk : k < M + 1
    · rw [controlSeq_of_lt _ hk, controlAt_zero]; rfl
    · rw [controlSeq_of_le _ (not_lt.mp hk)]; rfl
  have hfree : ∀ k, Matrix.controlTrajectory (lqrScalarMat a) (lqrScalarMat b)
      (fun _ ↦ x₀) 0 k 0 = a ^ k * x₀ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Matrix.controlTrajectory_succ]
      simp only [Pi.zero_apply, mulVec_zero, add_zero, mulVec, dotProduct, Fin.sum_univ_one,
        lqrScalarMat_apply, ih]; ring
  have hxM : Matrix.lqrOptimalTrajectory (lqrScalarMat a) (lqrScalarMat b) (lqrScalarMat q)
      (lqrScalarMat r) (lqrScalarMat p) (M + 1) (fun _ ↦ x₀) M 0 = a ^ M * x₀ := by
    rw [← Matrix.controlTrajectory_lqrOptimalControl, hu0]; exact hfree M
  have hgain : Matrix.lqrGain (lqrScalarMat a) (lqrScalarMat b) (lqrScalarMat r)
      (lqrScalarMat p) 0 0 ≠ 0 := by
    have hS : Matrix.lqrControlHessian (lqrScalarMat b) (lqrScalarMat r) (lqrScalarMat p) 0 0 =
        r + b ^ 2 * p := by rw [Matrix.lqrControlHessian_apply]; simp [Matrix.mul_apply]; ring
    have hmul := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0)
      (Matrix.lqrControlHessian_mul_lqrGain (lqrScalarMat a) (lqrScalarMat b)
        (Matrix.isUnit_lqrControlHessian (lqrScalarMat b) (posDef_lqrScalarMat hr)
          (posSemidef_lqrScalarMat hp.le)))
    simp only [Matrix.mul_apply, Fin.sum_univ_one, hS, lqrScalarMat_apply, transpose_apply] at hmul
    intro hg0; rw [hg0, mul_zero] at hmul; exact mul_ne_zero (mul_ne_zero hb hp.ne') ha hmul.symm
  have huM := congrFun (Matrix.lqrOptimalControl_of_lt (lqrScalarMat a) (lqrScalarMat b)
    (lqrScalarMat q) (lqrScalarMat r) (lqrScalarMat p) (M + 1) (fun _ ↦ x₀)
    (Nat.lt_succ_self M)) 0
  rw [hu0, Nat.add_sub_cancel_right, Nat.sub_self, Matrix.riccatiIter_zero] at huM
  simp only [Pi.zero_apply, Pi.neg_apply, mulVec, dotProduct, Fin.sum_univ_one, hxM] at huM
  exact mul_ne_zero hgain (mul_ne_zero (pow_ne_zero M ha) hx₀) (neg_eq_zero.mp huM.symm)

/-- For $a = 9/5$, $b = 9/10$, $q = 1$, $r = 3$, $p = 3$, horizon $N = 15$ ($M = 14$),
$R = (1/10) I$, and $x_0 \in \{1, 2, 3\}$, `lqrAnalyticalControl` is nonzero and uniquely minimizes
`lqrObjective`, $\nabla^2 J(z^*) \succ 0$, and `fbdeIterSeq` converges globally Q-superlinearly to
$z^*$ from every initial guess $z_0 \in \mathbb{R}^{15 \times 1}$. -/
theorem lqr_paper_benchmark_convergence {x₀ : ℝ} (hx₀ : x₀ ∈ ({1, 2, 3} : Set ℝ)) :
    let a : ℝ := 9 / 5; let b : ℝ := 9 / 10; let q : ℝ := 1; let r : ℝ := 3; let p : ℝ := 3
    let M : ℕ := 14; let R : Matrix (Fin 15 × Fin 1) (Fin 15 × Fin 1) ℝ := (1 / 10 : ℝ) • 1
    let zStar := lqrAnalyticalControl a b q r p M x₀
    zStar ≠ 0 ∧
    (∀ z, lqrObjective a b q r p M x₀ z = lqrObjective a b q r p M x₀ zStar ↔ z = zStar) ∧
    (Optimization.hessianMatrix (lqrObjective a b q r p M x₀) zStar).PosDef ∧ R.PosDef ∧
    (∀ z₀ : EuclideanSpace ℝ (Fin 15 × Fin 1),
      Tendsto (fbdeIterSeq R (lqrStageCost a b q r p) (fun _ ↦ lqrTransition a b)
          (WithLp.toLp 2 fun _ ↦ x₀) z₀) atTop (𝓝 zStar) ∧
        ((fun i ↦ fbdeIterSeq R (lqrStageCost a b q r p) (fun _ ↦ lqrTransition a b)
            (WithLp.toLp 2 fun _ ↦ x₀) z₀ (i + 1) - zStar) =o[atTop]
          (fun i ↦ fbdeIterSeq R (lqrStageCost a b q r p) (fun _ ↦ lqrTransition a b)
            (WithLp.toLp 2 fun _ ↦ x₀) z₀ i - zStar))) := by
  intro a b q r p M R zStar
  have hx_ne : x₀ ≠ 0 := by rcases hx₀ with rfl | rfl | rfl <;> norm_num
  have hq : 0 ≤ q := by norm_num [q]
  have hr : 0 < r := by norm_num [r]
  have hp : 0 < p := by norm_num [p]
  exact ⟨lqrAnalyticalControl_ne_zero_of_ne_zero (by norm_num [a]) (by norm_num [b]) hr hp hx_ne M,
    lqrObjective_eq_optimal_iff a b hq hr hp.le M x₀,
    posDef_hessianMatrix_lqrObjective a b hq hr hp.le M x₀ zStar,
    Matrix.PosDef.one.smul (by norm_num),
    fun z₀ ↦ ⟨tendsto_fbdeIterSeq_lqr a b hq hr hp.le (by norm_num) M x₀ z₀,
      isLittleO_fbdeIterSeq_lqr a b hq hr hp.le (by norm_num) M x₀ z₀⟩⟩

end LQRBenchmark

/-! ### 3. AGV Kinematics, Forward-Euler Discretization, and Trajectory Tracking -/

section AGVTracking

/-- Continuous-time planar kinematic AGV vector field
$[v \cos\theta,\ v \sin\theta,\ \omega]^\top$. -/
noncomputable def agvVectorField (X : EuclideanSpace ℝ (Fin 3))
    (U : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![U.ofLp 0 * Real.cos (X.ofLp 2), U.ofLp 0 * Real.sin (X.ofLp 2), U.ofLp 1]
/-- Definitional unfolding of `agvVectorField`. -/
theorem agvVectorField_def (X : EuclideanSpace ℝ (Fin 3)) (U : EuclideanSpace ℝ (Fin 2)) :
    agvVectorField X U = WithLp.toLp 2
      ![U.ofLp 0 * Real.cos (X.ofLp 2), U.ofLp 0 * Real.sin (X.ofLp 2), U.ofLp 1] := rfl
/-- First coordinate $v \cos\theta$ of `agvVectorField`. -/
@[simp, grind =] lemma agvVectorField_ofLp_zero (X : EuclideanSpace ℝ (Fin 3))
    (U : EuclideanSpace ℝ (Fin 2)) :
    (agvVectorField X U).ofLp 0 = U.ofLp 0 * Real.cos (X.ofLp 2) := rfl
/-- Second coordinate $v \sin\theta$ of `agvVectorField`. -/
@[simp, grind =] lemma agvVectorField_ofLp_one (X : EuclideanSpace ℝ (Fin 3))
    (U : EuclideanSpace ℝ (Fin 2)) :
    (agvVectorField X U).ofLp 1 = U.ofLp 0 * Real.sin (X.ofLp 2) := rfl
/-- Third coordinate $\omega$ of `agvVectorField`. -/
@[simp, grind =] lemma agvVectorField_ofLp_two (X : EuclideanSpace ℝ (Fin 3))
    (U : EuclideanSpace ℝ (Fin 2)) : (agvVectorField X U).ofLp 2 = U.ofLp 1 := rfl

/-- Solution predicate for the continuous-time kinematic AGV ODE
$\dot X_t = \mathrm{agvVectorField}(X_t, U_t)$ on $[0, t_f]$. -/
def IsAGVContinuousSolution (X : ℝ → EuclideanSpace ℝ (Fin 3))
    (U : ℝ → EuclideanSpace ℝ (Fin 2)) (tf : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 tf, HasDerivAt X (agvVectorField (X t) (U t)) t
/-- Definitional unfolding of `IsAGVContinuousSolution`. -/
theorem isAGVContinuousSolution_def (X : ℝ → EuclideanSpace ℝ (Fin 3))
    (U : ℝ → EuclideanSpace ℝ (Fin 2)) (tf : ℝ) : IsAGVContinuousSolution X U tf =
      (∀ t ∈ Set.Icc 0 tf, HasDerivAt X (agvVectorField (X t) (U t)) t) := rfl
/-- Pointwise derivative characterization of `IsAGVContinuousSolution`. -/
@[simp, grind =] lemma isAGVContinuousSolution_iff (X : ℝ → EuclideanSpace ℝ (Fin 3))
    (U : ℝ → EuclideanSpace ℝ (Fin 2)) (tf : ℝ) : IsAGVContinuousSolution X U tf ↔
      ∀ t ∈ Set.Icc 0 tf, HasDerivAt X (agvVectorField (X t) (U t)) t := Iff.rfl

/-- Circular AGV reference pose trajectory
$X_{\mathrm{circ}}(t) = [\rho \sin(\omega_0 t),\ -\rho \cos(\omega_0 t),\ \omega_0 t]^\top$. -/
noncomputable def agvCircularTrajectory (ρ ω₀ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![ρ * Real.sin (ω₀ * t), -(ρ * Real.cos (ω₀ * t)), ω₀ * t]
/-- Definitional unfolding of `agvCircularTrajectory`. -/
theorem agvCircularTrajectory_def (ρ ω₀ t : ℝ) : agvCircularTrajectory ρ ω₀ t =
    WithLp.toLp 2 ![ρ * Real.sin (ω₀ * t), -(ρ * Real.cos (ω₀ * t)), ω₀ * t] := rfl
/-- First coordinate $\rho \sin(\omega_0 t)$ of `agvCircularTrajectory`. -/
@[simp, grind =] lemma agvCircularTrajectory_ofLp_zero (ρ ω₀ t : ℝ) :
    (agvCircularTrajectory ρ ω₀ t).ofLp 0 = ρ * Real.sin (ω₀ * t) := rfl
/-- Second coordinate $-\rho \cos(\omega_0 t)$ of `agvCircularTrajectory`. -/
@[simp, grind =] lemma agvCircularTrajectory_ofLp_one (ρ ω₀ t : ℝ) :
    (agvCircularTrajectory ρ ω₀ t).ofLp 1 = -(ρ * Real.cos (ω₀ * t)) := rfl
/-- Third coordinate $\omega_0 t$ of `agvCircularTrajectory`. -/
@[simp, grind =] lemma agvCircularTrajectory_ofLp_two (ρ ω₀ t : ℝ) :
    (agvCircularTrajectory ρ ω₀ t).ofLp 2 = ω₀ * t := rfl

/-- Constant circular linear and angular speed profile
$U_{\mathrm{circ}}(t) = [\rho \omega_0,\ \omega_0]^\top$. -/
noncomputable def agvCircularControl (ρ ω₀ _t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ρ * ω₀, ω₀]
/-- Definitional unfolding of `agvCircularControl`. -/
theorem agvCircularControl_def (ρ ω₀ t : ℝ) :
    agvCircularControl ρ ω₀ t = WithLp.toLp 2 ![ρ * ω₀, ω₀] := rfl
/-- Linear speed coordinate $\rho \omega_0$ of `agvCircularControl`. -/
@[simp, grind =] lemma agvCircularControl_ofLp_zero (ρ ω₀ t : ℝ) :
    (agvCircularControl ρ ω₀ t).ofLp 0 = ρ * ω₀ := rfl
/-- Angular speed coordinate $\omega_0$ of `agvCircularControl`. -/
@[simp, grind =] lemma agvCircularControl_ofLp_one (ρ ω₀ t : ℝ) :
    (agvCircularControl ρ ω₀ t).ofLp 1 = ω₀ := rfl

/-- Circular trajectories `agvCircularTrajectory ρ ω₀` with constant speed profile
`agvCircularControl ρ ω₀` satisfy `IsAGVContinuousSolution` on $[0, t_f]$. -/
theorem isAGVContinuousSolution_circular (ρ ω₀ tf : ℝ) :
    IsAGVContinuousSolution (agvCircularTrajectory ρ ω₀) (agvCircularControl ρ ω₀) tf := by
  intro t _
  have hθ : HasDerivAt (fun s : ℝ ↦ ω₀ * s) ω₀ t := by simpa using (hasDerivAt_id t).const_mul ω₀
  have h0 : HasDerivAt (fun s : ℝ ↦ ρ * Real.sin (ω₀ * s)) (ρ * (Real.cos (ω₀ * t) * ω₀)) t :=
    ((Real.hasDerivAt_sin (ω₀ * t)).comp t hθ).const_mul ρ
  have h1 : HasDerivAt (fun s : ℝ ↦ -(ρ * Real.cos (ω₀ * s)))
      (-(ρ * (-Real.sin (ω₀ * t) * ω₀))) t :=
    (((Real.hasDerivAt_cos (ω₀ * t)).comp t hθ).const_mul ρ).neg
  rw [show agvCircularTrajectory ρ ω₀ = fun s ↦
      (ρ * Real.sin (ω₀ * s)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (-(ρ * Real.cos (ω₀ * s))) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (ω₀ * s) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by funext s; ext i; fin_cases i <;> simp]
  refine (((h0.smul_const (EuclideanSpace.single (0 : Fin 3) 1)).add
    (h1.smul_const (EuclideanSpace.single (1 : Fin 3) 1))).add
      (hθ.smul_const (EuclideanSpace.single (2 : Fin 3) 1))).congr_deriv ?_
  ext i; fin_cases i <;> simp <;> ring

/-- Forward-Euler discrete-time AGV transition map
$X_{k+1} = X_k + \Delta \cdot \mathrm{agvVectorField}(X_k, U_k)$. -/
noncomputable def agvDiscreteStep (Δ : ℝ) (X : EuclideanSpace ℝ (Fin 3))
    (U : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) := X + Δ • agvVectorField X U
/-- Definitional unfolding of `agvDiscreteStep`. -/
theorem agvDiscreteStep_def (Δ : ℝ) (X : EuclideanSpace ℝ (Fin 3))
    (U : EuclideanSpace ℝ (Fin 2)) : agvDiscreteStep Δ X U = X + Δ • agvVectorField X U := rfl
/-- First coordinate $x + \Delta v \cos\theta$ of `agvDiscreteStep`. -/
@[simp, grind =] lemma agvDiscreteStep_ofLp_zero (Δ : ℝ) (X : EuclideanSpace ℝ (Fin 3))
    (U : EuclideanSpace ℝ (Fin 2)) :
    (agvDiscreteStep Δ X U).ofLp 0 = X.ofLp 0 + Δ * (U.ofLp 0 * Real.cos (X.ofLp 2)) := rfl
/-- Second coordinate $y + \Delta v \sin\theta$ of `agvDiscreteStep`. -/
@[simp, grind =] lemma agvDiscreteStep_ofLp_one (Δ : ℝ) (X : EuclideanSpace ℝ (Fin 3))
    (U : EuclideanSpace ℝ (Fin 2)) :
    (agvDiscreteStep Δ X U).ofLp 1 = X.ofLp 1 + Δ * (U.ofLp 0 * Real.sin (X.ofLp 2)) := rfl
/-- Third coordinate $\theta + \Delta \omega$ of `agvDiscreteStep`. -/
@[simp, grind =] lemma agvDiscreteStep_ofLp_two (Δ : ℝ) (X : EuclideanSpace ℝ (Fin 3))
    (U : EuclideanSpace ℝ (Fin 2)) :
    (agvDiscreteStep Δ X U).ofLp 2 = X.ofLp 2 + Δ * U.ofLp 1 := rfl

/-- Forward-Euler step-zero consistency: differentiating `Δ ↦ agvDiscreteStep Δ X U` at $\Delta = 0$
recovers `agvVectorField X U`. -/
theorem hasDerivAt_agvDiscreteStep_zero (X : EuclideanSpace ℝ (Fin 3))
    (U : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun Δ : ℝ ↦ agvDiscreteStep Δ X U) (agvVectorField X U) 0 :=
  ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (agvVectorField X U)).hasDerivAt.const_add X).congr_deriv (one_smul ℝ _)

/-- Smoothness (`ContDiff ℝ s`) of `agvVectorField`. -/
theorem contDiff_agvVectorField {s : WithTop ℕ∞} :
    ContDiff ℝ s (Function.uncurry agvVectorField) := by
  let pX2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  let pU0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let pU1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hθ : ContDiff ℝ s (fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦ pX2 w.1) :=
    pX2.contDiff.comp contDiff_fst
  have hv : ContDiff ℝ s (fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦ pU0 w.2) :=
    pU0.contDiff.comp contDiff_snd
  have hω : ContDiff ℝ s (fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦ pU1 w.2) :=
    pU1.contDiff.comp contDiff_snd
  rw [show Function.uncurry agvVectorField =
      fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
        (pU0 w.2 * Real.cos (pX2 w.1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (pU0 w.2 * Real.sin (pX2 w.1)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (pU1 w.2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by
    funext ⟨x, u⟩; ext i; fin_cases i <;> simp [pX2, pU0, pU1]]
  exact (((hv.mul (Real.contDiff_cos.comp hθ)).smul contDiff_const).add
    ((hv.mul (Real.contDiff_sin.comp hθ)).smul contDiff_const)).add (hω.smul contDiff_const)

/-- $C^\infty$ smoothness of the forward-Euler AGV transition map `agvDiscreteStep Δ`. -/
theorem contDiff_agvDiscreteStep (Δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (agvDiscreteStep Δ)) := by
  rw [show Function.uncurry (agvDiscreteStep Δ) =
      fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
        w.1 + Δ • Function.uncurry agvVectorField w by funext ⟨_, _⟩; rfl]
  exact contDiff_fst.add (contDiff_agvVectorField.const_smul Δ)

section AGVTrackingObjectiveDefs
variable (Qw : Matrix (Fin 3) (Fin 3) ℝ) (Rw : Matrix (Fin 2) (Fin 2) ℝ) {M : ℕ}
  (Xr : Fin (M + 1) → EuclideanSpace ℝ (Fin 3)) (Ur : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))

/-- Stage-indexed quadratic AGV trajectory-tracking cost
$(X - X_{r,k})^\top \mathcal{Q} (X - X_{r,k}) + (U - U_{r,k})^\top \mathcal{R} (U - U_{r,k})$. -/
noncomputable def agvTrackingStageCost (k : Fin (M + 1)) (X : EuclideanSpace ℝ (Fin 3))
    (U : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (X - Xr k).ofLp ⬝ᵥ (Qw *ᵥ (X - Xr k).ofLp) + (U - Ur k).ofLp ⬝ᵥ (Rw *ᵥ (U - Ur k).ofLp)
/-- Definitional unfolding of `agvTrackingStageCost`. -/
theorem agvTrackingStageCost_def (k : Fin (M + 1)) (X : EuclideanSpace ℝ (Fin 3))
    (U : EuclideanSpace ℝ (Fin 2)) : agvTrackingStageCost Qw Rw Xr Ur k X U =
      (X - Xr k).ofLp ⬝ᵥ (Qw *ᵥ (X - Xr k).ofLp) +
        (U - Ur k).ofLp ⬝ᵥ (Rw *ᵥ (U - Ur k).ofLp) := rfl
/-- Evaluation formula for `agvTrackingStageCost`. -/
@[simp, grind =] lemma agvTrackingStageCost_apply (k : Fin (M + 1)) (X : EuclideanSpace ℝ (Fin 3))
    (U : EuclideanSpace ℝ (Fin 2)) : agvTrackingStageCost Qw Rw Xr Ur k X U =
      (X - Xr k).ofLp ⬝ᵥ (Qw *ᵥ (X - Xr k).ofLp) +
        (U - Ur k).ofLp ⬝ᵥ (Rw *ᵥ (U - Ur k).ofLp) := rfl
end AGVTrackingObjectiveDefs

/-- Unconstrained reduced AGV trajectory-tracking objective over prediction horizon $M + 1$. -/
noncomputable def agvTrackingCost (Δ : ℝ) (Qw : Matrix (Fin 3) (Fin 3) ℝ)
    (Rw : Matrix (Fin 2) (Fin 2) ℝ) {M : ℕ}
    (Xr : Fin (M + 1) → EuclideanSpace ℝ (Fin 3)) (Ur : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (X₀ : EuclideanSpace ℝ (Fin 3)) (z : EuclideanSpace ℝ (Fin (M + 1) × Fin 2)) : ℝ :=
  stageReducedCost (agvTrackingStageCost Qw Rw Xr Ur) (fun _ ↦ agvDiscreteStep Δ) X₀ z
/-- Definitional unfolding of `agvTrackingCost`. -/
theorem agvTrackingCost_def (Δ : ℝ) (Qw : Matrix (Fin 3) (Fin 3) ℝ)
    (Rw : Matrix (Fin 2) (Fin 2) ℝ) {M : ℕ}
    (Xr : Fin (M + 1) → EuclideanSpace ℝ (Fin 3)) (Ur : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (X₀ : EuclideanSpace ℝ (Fin 3)) (z : EuclideanSpace ℝ (Fin (M + 1) × Fin 2)) :
    agvTrackingCost Δ Qw Rw Xr Ur X₀ z =
      stageReducedCost (agvTrackingStageCost Qw Rw Xr Ur) (fun _ ↦ agvDiscreteStep Δ) X₀ z := rfl
/-- Evaluation formula for `agvTrackingCost`. -/
@[simp, grind =] lemma agvTrackingCost_apply (Δ : ℝ) (Qw : Matrix (Fin 3) (Fin 3) ℝ)
    (Rw : Matrix (Fin 2) (Fin 2) ℝ) {M : ℕ}
    (Xr : Fin (M + 1) → EuclideanSpace ℝ (Fin 3)) (Ur : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (X₀ : EuclideanSpace ℝ (Fin 3)) (z : EuclideanSpace ℝ (Fin (M + 1) × Fin 2)) :
    agvTrackingCost Δ Qw Rw Xr Ur X₀ z =
      stageReducedCost (agvTrackingStageCost Qw Rw Xr Ur) (fun _ ↦ agvDiscreteStep Δ) X₀ z := rfl

private lemma contDiff_quadForm_euclidean {n : ℕ} {s : WithTop ℕ∞} (A : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ s (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) := by
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (A *ᵥ v.ofLp)
      map_add' := fun _ _ ↦ by ext; simp [mulVec_add]
      map_smul' := fun _ _ ↦ by ext; simp [mulVec_smul] }
  rw [show (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) = fun v ↦ ⟪B v, v⟫_ℝ by
    funext v; simp [B, PiLp.inner_apply, dotProduct, mul_comm]]
  exact (B.contDiff (n := s)).inner ℝ contDiff_id

section AGVSmoothnessAndFBDE
variable (Δ : ℝ) (Qw : Matrix (Fin 3) (Fin 3) ℝ) (Rw : Matrix (Fin 2) (Fin 2) ℝ) {M : ℕ}
  (Xr : Fin (M + 1) → EuclideanSpace ℝ (Fin 3)) (Ur : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
  (X₀ : EuclideanSpace ℝ (Fin 3))

/-- $C^\infty$ smoothness of `agvTrackingStageCost` at every stage $k$. -/
theorem contDiff_agvTrackingStageCost (k : Fin (M + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (agvTrackingStageCost Qw Rw Xr Ur k)) := by
  rw [show Function.uncurry (agvTrackingStageCost Qw Rw Xr Ur k) =
      fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
        ((fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp ⬝ᵥ (Qw *ᵥ v.ofLp)) (w.1 - Xr k)) +
          ((fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp ⬝ᵥ (Rw *ᵥ u.ofLp)) (w.2 - Ur k)) by
    funext ⟨_, _⟩; rfl]
  exact ((contDiff_quadForm_euclidean Qw).comp (contDiff_fst.sub contDiff_const)).add
    ((contDiff_quadForm_euclidean Rw).comp (contDiff_snd.sub contDiff_const))

/-- $C^\infty$ smoothness of `agvTrackingCost`. -/
theorem contDiff_agvTrackingCost : ContDiff ℝ (⊤ : ℕ∞) (agvTrackingCost Δ Qw Rw Xr Ur X₀) :=
  contDiff_stageReducedCost (contDiff_agvTrackingStageCost Qw Rw Xr Ur)
    (fun _ ↦ contDiff_agvDiscreteStep Δ) X₀

/-- Unconditional FBDE gradient identity for `agvTrackingCost`. -/
theorem gradient_agvTrackingCost (z : EuclideanSpace ℝ (Fin (M + 1) × Fin 2)) :
    ∇ (agvTrackingCost Δ Qw Rw Xr Ur X₀) z =
      stageFBDEGradient (agvTrackingStageCost Qw Rw Xr Ur) (fun _ ↦ agvDiscreteStep Δ) X₀ z :=
  gradient_stageReducedCost
    (fun k ↦ (contDiff_agvTrackingStageCost Qw Rw Xr Ur k).of_le (by norm_num))
    (fun _ ↦ (contDiff_agvDiscreteStep Δ).of_le (by norm_num)) X₀ z

/-- Unconditional FBDE Hessian matrix identity for `agvTrackingCost`. -/
theorem hessianMatrix_agvTrackingCost (z : EuclideanSpace ℝ (Fin (M + 1) × Fin 2)) :
    Optimization.hessianMatrix (agvTrackingCost Δ Qw Rw Xr Ur X₀) z =
      stageFBDEHessianMatrix (agvTrackingStageCost Qw Rw Xr Ur) (fun _ ↦ agvDiscreteStep Δ) X₀ z :=
  hessianMatrix_stageReducedCost_eq
    (fun k ↦ (contDiff_agvTrackingStageCost Qw Rw Xr Ur k).of_le (by norm_num))
    (fun _ ↦ (contDiff_agvDiscreteStep Δ).of_le (by norm_num)) X₀ z
end AGVSmoothnessAndFBDE

/-- Unconditional solver equivalence between `fbdeIterSeq` and `iterSeq` on `agvTrackingCost`. -/
theorem fbdeIterSeq_agvTrackingCost_eq_iterSeq {M : ℕ}
    (R : Matrix (Fin (M + 1) × Fin 2) (Fin (M + 1) × Fin 2) ℝ)
    (Δ : ℝ) (Qw : Matrix (Fin 3) (Fin 3) ℝ) (Rw : Matrix (Fin 2) (Fin 2) ℝ)
    (Xr : Fin (M + 1) → EuclideanSpace ℝ (Fin 3)) (Ur : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (X₀ : EuclideanSpace ℝ (Fin 3)) (z₀ : EuclideanSpace ℝ (Fin (M + 1) × Fin 2)) :
    fbdeIterSeq R (agvTrackingStageCost Qw Rw Xr Ur) (fun _ ↦ agvDiscreteStep Δ) X₀ z₀ =
      iterSeq R (agvTrackingCost Δ Qw Rw Xr Ur X₀) z₀ :=
  fbdeIterSeq_eq_iterSeq R
    (fun k ↦ (contDiff_agvTrackingStageCost Qw Rw Xr Ur k).of_le (by norm_num))
    (fun _ ↦ (contDiff_agvDiscreteStep Δ).of_le (by norm_num)) X₀ z₀

/-- Along any discrete-feasible reference trajectory $X_{r,k} = x_k(X_0, U_r)$, `agvTrackingCost`
vanishes at $z^* = \mathrm{stackControls}\,U_r$. -/
theorem agvTrackingCost_stackControls_eq_zero (Δ : ℝ) (Qw : Matrix (Fin 3) (Fin 3) ℝ)
    (Rw : Matrix (Fin 2) (Fin 2) ℝ) {M : ℕ}
    {Xr : Fin (M + 1) → EuclideanSpace ℝ (Fin 3)} {Ur : Fin (M + 1) → EuclideanSpace ℝ (Fin 2)}
    {X₀ : EuclideanSpace ℝ (Fin 3)}
    (hfeas : ∀ k : Fin (M + 1),
      Xr k = stageTrajectory (fun _ ↦ agvDiscreteStep Δ) X₀ (stackControls Ur) k.val) :
    agvTrackingCost Δ Qw Rw Xr Ur X₀ (stackControls Ur) = 0 := by
  rw [agvTrackingCost_def, stageReducedCost_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [agvTrackingStageCost_def, ← hfeas k, controlAt_stackControls, sub_self, sub_self]; simp

/-- Control-energy quadratic lower bound on `agvTrackingCost` whenever $\mathcal{Q} \succeq 0$. -/
theorem sum_control_quad_le_agvTrackingCost (Δ : ℝ) {Qw : Matrix (Fin 3) (Fin 3) ℝ}
    (hQw : Qw.PosSemidef) (Rw : Matrix (Fin 2) (Fin 2) ℝ) {M : ℕ}
    (Xr : Fin (M + 1) → EuclideanSpace ℝ (Fin 3)) (Ur : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (X₀ : EuclideanSpace ℝ (Fin 3)) (z : EuclideanSpace ℝ (Fin (M + 1) × Fin 2)) :
    (∑ k : Fin (M + 1), (controlAt z k - Ur k).ofLp ⬝ᵥ (Rw *ᵥ (controlAt z k - Ur k).ofLp)) ≤
      agvTrackingCost Δ Qw Rw Xr Ur X₀ z := by
  rw [agvTrackingCost_def, stageReducedCost_def]; refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [agvTrackingStageCost_def]
  linarith [show 0 ≤ (stageTrajectory (fun _ ↦ agvDiscreteStep Δ) X₀ z k.val - Xr k).ofLp ⬝ᵥ
      (Qw *ᵥ (stageTrajectory (fun _ ↦ agvDiscreteStep Δ) X₀ z k.val - Xr k).ofLp) by
    simpa only [star_trivial] using hQw.dotProduct_mulVec_nonneg _]

/-- Strict positivity of `agvTrackingCost` for every control $z \neq \mathrm{stackControls}\,U_r$
when $\mathcal{Q} \succeq 0$ and $\mathcal{R} \succ 0$. -/
theorem agvTrackingCost_pos_of_ne (Δ : ℝ) {Qw : Matrix (Fin 3) (Fin 3) ℝ}
    {Rw : Matrix (Fin 2) (Fin 2) ℝ} (hQw : Qw.PosSemidef) (hRw : Rw.PosDef) {M : ℕ}
    (Xr : Fin (M + 1) → EuclideanSpace ℝ (Fin 3)) (Ur : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (X₀ : EuclideanSpace ℝ (Fin 3)) {z : EuclideanSpace ℝ (Fin (M + 1) × Fin 2)}
    (hz : z ≠ stackControls Ur) : 0 < agvTrackingCost Δ Qw Rw Xr Ur X₀ z := by
  have hex : ∃ k : Fin (M + 1), controlAt z k ≠ Ur k := by
    by_contra hall; push Not at hall; exact hz (by rw [← stackControls_controlAt z, funext hall])
  obtain ⟨k₀, hk₀⟩ := hex
  have hne : (controlAt z k₀ - Ur k₀).ofLp ≠ 0 :=
    fun h0 ↦ hk₀ (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
  exact (Finset.sum_pos'
    (fun k _ ↦ by simpa only [star_trivial] using hRw.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨k₀, Finset.mem_univ k₀, by simpa only [star_trivial] using hRw.dotProduct_mulVec_pos hne⟩
    ).trans_le (sum_control_quad_le_agvTrackingCost Δ hQw Rw Xr Ur X₀ z)

/-- Unique global minimization characterization `agvTrackingCost ... z = 0 ↔ z = stackControls Ur`
along any discrete-feasible reference trajectory under $\mathcal{Q} \succeq 0$ and
$\mathcal{R} \succ 0$. -/
theorem agvTrackingCost_eq_zero_iff (Δ : ℝ) {Qw : Matrix (Fin 3) (Fin 3) ℝ}
    {Rw : Matrix (Fin 2) (Fin 2) ℝ} (hQw : Qw.PosSemidef) (hRw : Rw.PosDef) {M : ℕ}
    {Xr : Fin (M + 1) → EuclideanSpace ℝ (Fin 3)} {Ur : Fin (M + 1) → EuclideanSpace ℝ (Fin 2)}
    {X₀ : EuclideanSpace ℝ (Fin 3)}
    (hfeas : ∀ k : Fin (M + 1),
      Xr k = stageTrajectory (fun _ ↦ agvDiscreteStep Δ) X₀ (stackControls Ur) k.val)
    (z : EuclideanSpace ℝ (Fin (M + 1) × Fin 2)) :
    agvTrackingCost Δ Qw Rw Xr Ur X₀ z = 0 ↔ z = stackControls Ur :=
  ⟨fun h0 ↦ by by_contra hne; exact (agvTrackingCost_pos_of_ne Δ hQw hRw Xr Ur X₀ hne).ne' h0,
    fun hz ↦ hz ▸ agvTrackingCost_stackControls_eq_zero Δ Qw Rw hfeas⟩

/-- Stationarity $\nabla J(z^*) = 0$ of `agvTrackingCost` at $z^* = \mathrm{stackControls}\,U_r$
along any discrete-feasible reference trajectory under $\mathcal{Q} \succeq 0$ and
$\mathcal{R} \succeq 0$. -/
theorem gradient_agvTrackingCost_stackControls_eq_zero (Δ : ℝ) {Qw : Matrix (Fin 3) (Fin 3) ℝ}
    {Rw : Matrix (Fin 2) (Fin 2) ℝ} (hQw : Qw.PosSemidef) (hRw : Rw.PosSemidef) {M : ℕ}
    {Xr : Fin (M + 1) → EuclideanSpace ℝ (Fin 3)} {Ur : Fin (M + 1) → EuclideanSpace ℝ (Fin 2)}
    {X₀ : EuclideanSpace ℝ (Fin 3)}
    (hfeas : ∀ k : Fin (M + 1),
      Xr k = stageTrajectory (fun _ ↦ agvDiscreteStep Δ) X₀ (stackControls Ur) k.val) :
    ∇ (agvTrackingCost Δ Qw Rw Xr Ur X₀) (stackControls Ur) = 0 := by
  let J := agvTrackingCost Δ Qw Rw Xr Ur X₀
  have hmin : IsLocalMin J (stackControls Ur) := Eventually.of_forall fun z ↦ by
    dsimp only [J]; rw [agvTrackingCost_stackControls_eq_zero Δ Qw Rw hfeas]
    exact (Finset.sum_nonneg fun k _ ↦ by
      simpa only [star_trivial] using hRw.dotProduct_mulVec_nonneg _).trans
        (sum_control_quad_le_agvTrackingCost Δ hQw Rw Xr Ur X₀ z)
  have hdiff : DifferentiableAt ℝ J (stackControls Ur) :=
    ((contDiff_agvTrackingCost Δ Qw Rw Xr Ur X₀).of_le (m := 1) (by norm_num)).differentiable
      one_ne_zero _
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (M + 1) × Fin 2))).map_eq_zero_iff.mp
    (hmin.hasFDerivAt_eq_zero hdiff.hasGradientAt.hasFDerivAt)

/-- Along any discrete-feasible reference trajectory $X_{r,k} = x_k(X_0, U_r)$ with
$\mathcal{Q} \succeq 0$ and $\mathcal{R} \succ 0$, the Hessian matrix of `agvTrackingCost` at
$z^* = \mathrm{stackControls}\,U_r$ is strictly positive definite. -/
theorem posDef_hessianMatrix_agvTrackingCost (Δ : ℝ) {Qw : Matrix (Fin 3) (Fin 3) ℝ}
    {Rw : Matrix (Fin 2) (Fin 2) ℝ} (hQw : Qw.PosSemidef) (hRw : Rw.PosDef) {M : ℕ}
    {Xr : Fin (M + 1) → EuclideanSpace ℝ (Fin 3)} {Ur : Fin (M + 1) → EuclideanSpace ℝ (Fin 2)}
    {X₀ : EuclideanSpace ℝ (Fin 3)}
    (hfeas : ∀ k : Fin (M + 1),
      Xr k = stageTrajectory (fun _ ↦ agvDiscreteStep Δ) X₀ (stackControls Ur) k.val) :
    (Optimization.hessianMatrix (agvTrackingCost Δ Qw Rw Xr Ur X₀) (stackControls Ur)).PosDef := by
  let J := agvTrackingCost Δ Qw Rw Xr Ur X₀; let zStar := stackControls Ur
  have hJ2 : ContDiff ℝ 2 J := (contDiff_agvTrackingCost Δ Qw Rw Xr Ur X₀).of_le (by norm_num)
  have hJdiff : Differentiable ℝ J := hJ2.differentiable (by norm_num)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ J) zStar :=
    (hJ2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero zStar
  have hJz0 : J zStar = 0 := agvTrackingCost_stackControls_eq_zero Δ Qw Rw hfeas
  have hfd0 : fderiv ℝ J zStar = 0 := by
    rw [(hJdiff zStar).hasGradientAt.hasFDerivAt.fderiv,
      gradient_agvTrackingCost_stackControls_eq_zero Δ hQw hRw.posSemidef hfeas, map_zero]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (Optimization.hessianMatrix_isSymm hJ2.contDiffAt)) fun v hv ↦ ?_
  let w : EuclideanSpace ℝ (Fin (M + 1) × Fin 2) := WithLp.toLp 2 v
  have hw_ne : w ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
  have hex : ∃ k : Fin (M + 1), controlAt w k ≠ 0 := by
    by_contra hall; push Not at hall
    exact hw_ne (by ext ⟨k, j⟩; exact congrArg (fun u ↦ u.ofLp j) (hall k))
  obtain ⟨k₀, hk₀⟩ := hex
  have hk₀_lp : (controlAt w k₀).ofLp ≠ 0 := fun h0 ↦ hk₀ (WithLp.ofLp_injective 2 h0)
  let α : ℝ := ∑ k : Fin (M + 1), (controlAt w k).ofLp ⬝ᵥ (Rw *ᵥ (controlAt w k).ofLp)
  have hα : 0 < α := Finset.sum_pos'
    (fun k _ ↦ by simpa only [star_trivial] using hRw.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨k₀, Finset.mem_univ k₀, by simpa only [star_trivial] using hRw.dotProduct_mulVec_pos hk₀_lp⟩
  let lineCLM := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ zStar + s • w) w t := fun t ↦
    ((lineCLM.hasDerivAt (x := t)).const_add zStar).congr_deriv (one_smul ℝ w)
  let φ : ℝ → ℝ := fun t ↦ J (zStar + t • w); let φ' : ℝ → ℝ := fun t ↦ fderiv ℝ J (zStar + t • w) w
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦
    (hJdiff (zStar + t • w)).hasFDerivAt.comp_hasDerivAt t (hline t)
  let D : ℝ := fderiv ℝ (fderiv ℝ J) zStar w w
  have hφ'_deriv : HasDerivAt φ' D 0 := by
    have hfd_at : HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) zStar)
        (zStar + (0 : ℝ) • w) := by simpa using hfd_diff.hasFDerivAt
    exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0
      (hfd_at.comp_hasDerivAt 0 (hline 0))).congr_deriv rfl
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hφ'_deriv) (half_pos hα))
  have ht_pos : 0 < δ / 2 := half_pos hδ_pos
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' ht_pos
    (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hφ_deriv t)
  have hφ_low : (δ / 2) ^ 2 * α ≤ φ (δ / 2) := by
    have hlow := sum_control_quad_le_agvTrackingCost Δ hQw Rw Xr Ur X₀ (zStar + (δ / 2) • w)
    have hsum : (∑ k : Fin (M + 1), (controlAt (zStar + (δ / 2) • w) k - Ur k).ofLp ⬝ᵥ
        (Rw *ᵥ (controlAt (zStar + (δ / 2) • w) k - Ur k).ofLp)) = (δ / 2) ^ 2 * α := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show controlAt (zStar + (δ / 2) • w) k - Ur k = (δ / 2) • controlAt w k by simp [zStar]]
      change ((δ / 2) • (controlAt w k).ofLp) ⬝ᵥ (Rw *ᵥ ((δ / 2) • (controlAt w k).ofLp)) = _
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    rwa [hsum] at hlow
  have hφ'c_gt : c * α < φ' c := by
    rw [hslope, show φ 0 = 0 by simp [φ, hJz0], sub_zero, sub_zero]
    have hdiv : (δ / 2) * α ≤ φ (δ / 2) / (δ / 2) := by rw [le_div_iff₀ ht_pos]; nlinarith
    nlinarith [hc.2]
  have hnear := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2])
  rw [show φ' 0 = 0 by simp [φ', hfd0], sub_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hc.1] at hnear
  have hD_pos : 0 < D := pos_of_mul_pos_right
    (lt_trans (mul_pos hc.1 (half_pos hα)) (by linarith [(abs_le.mp hnear).2])) hc.1.le
  change 0 < star v ⬝ᵥ (Optimization.hessianMatrix J zStar *ᵥ v); rw [star_trivial]
  change 0 < w.ofLp ⬝ᵥ (Optimization.hessianMatrix J zStar *ᵥ w.ofLp)
  rwa [← Optimization.fderiv_fderiv_eq_dotProduct_mulVec J zStar w w]

/-- Along any discrete-feasible reference trajectory $X_{r,k} = x_k(X_0, U_r)$ with
$\mathcal{Q} \succeq 0$, $\mathcal{R} \succ 0$, and $R \succ 0$, there exists $\delta > 0$ on which
`fbdeIterSeq` converges Q-superlinearly to $\mathrm{stackControls}\,U_r$. -/
theorem exists_ball_tendsto_and_isLittleO_fbdeIterSeq_agvTrackingCost
    {M : ℕ} {R : Matrix (Fin (M + 1) × Fin 2) (Fin (M + 1) × Fin 2) ℝ} (hR : R.PosDef)
    (Δ : ℝ) {Qw : Matrix (Fin 3) (Fin 3) ℝ} {Rw : Matrix (Fin 2) (Fin 2) ℝ}
    (hQw : Qw.PosSemidef) (hRw : Rw.PosDef)
    {Xr : Fin (M + 1) → EuclideanSpace ℝ (Fin 3)} {Ur : Fin (M + 1) → EuclideanSpace ℝ (Fin 2)}
    {X₀ : EuclideanSpace ℝ (Fin 3)}
    (hfeas : ∀ k : Fin (M + 1),
      Xr k = stageTrajectory (fun _ ↦ agvDiscreteStep Δ) X₀ (stackControls Ur) k.val) :
    ∃ δ > 0, ∀ z₀ : EuclideanSpace ℝ (Fin (M + 1) × Fin 2), ‖z₀ - stackControls Ur‖ < δ →
      Tendsto (fbdeIterSeq R (agvTrackingStageCost Qw Rw Xr Ur) (fun _ ↦ agvDiscreteStep Δ) X₀ z₀)
          atTop (𝓝 (stackControls Ur)) ∧
        ((fun i ↦ fbdeIterSeq R (agvTrackingStageCost Qw Rw Xr Ur) (fun _ ↦ agvDiscreteStep Δ)
            X₀ z₀ (i + 1) - stackControls Ur) =o[atTop]
          (fun i ↦ fbdeIterSeq R (agvTrackingStageCost Qw Rw Xr Ur) (fun _ ↦ agvDiscreteStep Δ)
            X₀ z₀ i - stackControls Ur)) := by
  obtain ⟨δ, hδ, hconv⟩ := exists_ball_tendsto_and_isLittleO_iterSeq
    ((contDiff_agvTrackingCost Δ Qw Rw Xr Ur X₀).of_le (by norm_num))
    (gradient_agvTrackingCost_stackControls_eq_zero Δ hQw hRw.posSemidef hfeas)
    (posDef_hessianMatrix_agvTrackingCost Δ hQw hRw hfeas) hR
  refine ⟨δ, hδ, fun z₀ hz₀ ↦ ?_⟩; rw [fbdeIterSeq_agvTrackingCost_eq_iterSeq]; exact hconv z₀ hz₀

/-- For $\Delta = 1/20$, prediction horizon $M + 1 = 10$, initial pose $X_0 = [1, 1/2, 1]^\top$,
$\mathcal{Q} = \mathrm{diag}[150, 150, 3]$, $\mathcal{R} = \mathrm{diag}[1/2, 1/2]$,
$R = (1/10) I_{20 \times 20}$, and nonzero circular reference control $U_r \equiv [1, 1]^\top$, all
weight matrices and $\nabla^2 J(z^*)$ at $z^* = \mathrm{stackControls}\,U_r$ are positive definite,
$z^*$ uniquely minimizes `agvTrackingCost`, and `fbdeIterSeq` converges locally Q-superlinearly to
$z^*$. -/
theorem agv_paper_circular_tracking_convergence :
    let Δ : ℝ := 1 / 20
    let X₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 1 / 2, 1]
    let Qw : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(150 : ℝ), 150, 3]
    let Rw : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 2 : ℝ), 1 / 2]
    let R : Matrix (Fin 10 × Fin 2) (Fin 10 × Fin 2) ℝ := (1 / 10 : ℝ) • 1
    let Ur : Fin 10 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 1]
    let Xr : Fin 10 → EuclideanSpace ℝ (Fin 3) :=
      fun k ↦ stageTrajectory (fun _ ↦ agvDiscreteStep Δ) X₀ (stackControls Ur) k.val
    let zStar : EuclideanSpace ℝ (Fin 10 × Fin 2) := stackControls Ur
    Ur 0 ≠ 0 ∧ Xr 1 ≠ X₀ ∧ Qw.PosDef ∧ Rw.PosDef ∧ R.PosDef ∧
    (Optimization.hessianMatrix (agvTrackingCost Δ Qw Rw Xr Ur X₀) zStar).PosDef ∧
    agvTrackingCost Δ Qw Rw Xr Ur X₀ zStar = 0 ∧
    (∀ z ≠ zStar, 0 < agvTrackingCost Δ Qw Rw Xr Ur X₀ z) ∧
    (∃ δ > 0, ∀ z₀ : EuclideanSpace ℝ (Fin 10 × Fin 2), ‖z₀ - zStar‖ < δ →
      Tendsto (fbdeIterSeq R (agvTrackingStageCost Qw Rw Xr Ur) (fun _ ↦ agvDiscreteStep Δ) X₀ z₀)
          atTop (𝓝 zStar) ∧
        ((fun i ↦ fbdeIterSeq R (agvTrackingStageCost Qw Rw Xr Ur) (fun _ ↦ agvDiscreteStep Δ)
            X₀ z₀ (i + 1) - zStar) =o[atTop]
          (fun i ↦ fbdeIterSeq R (agvTrackingStageCost Qw Rw Xr Ur) (fun _ ↦ agvDiscreteStep Δ)
            X₀ z₀ i - zStar))) := by
  intro Δ X₀ Qw Rw R Ur Xr zStar
  have hUr0 : Ur 0 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0; simp [Ur] at h1
  have hXr1 : Xr 1 ≠ X₀ := fun h0 ↦ by
    have h2 : (Xr 1).ofLp 2 = X₀.ofLp 2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) h0
    have hstep : Xr 1 = agvDiscreteStep Δ X₀ (Ur 0) := by dsimp only [Xr]; simp
    rw [hstep, agvDiscreteStep_ofLp_two] at h2; simp [X₀, Ur, Δ] at h2
  have hQw : Qw.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hRw : Rw.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hR : R.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hfeas : ∀ k : Fin 10,
      Xr k = stageTrajectory (fun _ ↦ agvDiscreteStep Δ) X₀ (stackControls Ur) k.val := fun _ ↦ rfl
  exact ⟨hUr0, hXr1, hQw, hRw, hR,
    posDef_hessianMatrix_agvTrackingCost Δ hQw.posSemidef hRw hfeas,
    agvTrackingCost_stackControls_eq_zero Δ Qw Rw hfeas,
    fun _ hz ↦ agvTrackingCost_pos_of_ne Δ hQw.posSemidef hRw Xr Ur X₀ hz,
    exists_ball_tendsto_and_isLittleO_fbdeIterSeq_agvTrackingCost hR Δ hQw.posSemidef hRw hfeas⟩

end AGVTracking

end Papers.arxiv_2411_01484
