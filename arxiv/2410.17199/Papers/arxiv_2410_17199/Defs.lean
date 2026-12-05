module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyprien Tamekue, Ruiqi Chen, ShiNung Ching,
   "On the control of recurrent neural networks using constant inputs", arXiv:2410.17199 (v1),
   https://arxiv.org/abs/2410.17199, DOI: https://doi.org/10.1109/TAC.2025.3615934. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Core Definitions for Constant-Input Control of Hopfield Recurrent Neural Networks

This file defines the canonical state and control carriers, standing assumptions, drift vector
fields, autonomous and controlled ODE flows, piecewise-constant step controls, reachable sets, and
spectral non-resonance conditions for the Hopfield-type recurrent neural network model studied in
Tamekue, Chen, and Ching (`arXiv:2410.17199v1`).

## Main declarations

* `Papers.arxiv_2410_17199.HopfieldNetwork`: continuous-time Hopfield RNN parameters
  `(D, W, B, f)` under the standing smoothness, normalization, and boundedness assumptions.
* `Papers.arxiv_2410_17199.HopfieldNetwork.decayMatrix`, `systemMatrix`, `firingRate`, `drift`,
  `controlledDrift`: algebraic and differential-equation operators on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2410_17199.HopfieldNetwork.lambdaMinD`, `lambdaMaxD`, `dissipativityGap`,
  `driftLipschitzConst`, `actSecondDerivNorm`, `secondDerivBound`: fixed spectral and Lipschitz
  constants `λ_min(D)`, `λ_max(D)`, `Γ`, `Λ`, `‖f''‖_∞`, `Λ₁`.
* `Papers.arxiv_2410_17199.HopfieldNetwork.flow`, `invFlow`, `stateSol`, `stepControl`,
  `stepStateSol`: autonomous flow `φ_t`, inverse flow `ψ_t`, constant-control trajectories, and
  two-piece step-control trajectories.
* `Papers.arxiv_2410_17199.PiecewiseControl`, `HopfieldNetwork.piecewiseNodeState`,
  `HopfieldNetwork.IsStepControllable`, `cReachableSet`, `scReachableSet`,
  `IsCompletelyCControllable`, `SpectralNonResonance`: general step controllability and reachable
  sets.

## Source correspondence

* `tamekue2024control.tex` (`arXiv:2410.17199v1`):
  * `\label{eq:Hopfield i-th neuron}`–`\label{eq:Hopfield nonlinear}`, `\label{ass:general
    assumption}`: `HopfieldNetwork`, `decayMatrix`,
    `systemMatrix`, `firingRate`, `drift`, `controlledDrift`, `dissipativityGap`,
    `driftLipschitzConst`, `secondDerivBound`.
  * `\label{eq::nonlinear flow}`, `\label{eq::nonlinear flow psi}`: `flow`, `invFlow`,
    `stateSol`.
  * `\label{def::Linear control notion}`: `PiecewiseControl`, `piecewiseNodeState`,
    `IsStepControllable`.
  * `\label{eq:step-function control}`, `\label{eq:reachable set nonautonomous}`: `stepControl`,
    `stepStateSol`, `cReachableSet`, `scReachableSet`, `IsCompletelyCControllable`.

## Formalization Notes

None for the definitions in this file.
-/

open Filter Set Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

public section

namespace Papers.arxiv_2410_17199

/-- Bounded linear input operator `EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin d)`
associated with a real matrix `B : Matrix (Fin d) (Fin k) ℝ`. -/
noncomputable def inputOp {d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  B.toEuclideanLin.toContinuousLinearMap

theorem inputOp_def {d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ) :
    inputOp B = B.toEuclideanLin.toContinuousLinearMap := by rfl

@[simp]
theorem inputOp_apply {d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    inputOp B u = B.toEuclideanLin u := by rfl

theorem inputOp_apply_apply {d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) (i : Fin d) :
    inputOp B u i = ∑ j : Fin k, B i j * u j := by rfl

theorem inputOp_eq_toLp {d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    inputOp B u = WithLp.toLp 2 (Matrix.mulVec B u.ofLp) := by rfl

theorem norm_inputOp {d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ) :
    ‖inputOp B‖ = ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  rfl

@[simp]
theorem inputOp_zero {d k : ℕ} : inputOp (0 : Matrix (Fin d) (Fin k) ℝ) = 0 := by
  ext u
  simp [inputOp_apply]

/-- Continuous-time Hopfield-type recurrent neural network with `d` neurons and `k` control
inputs satisfying the paper's standing assumptions (`decay > 0`, `C²` activation functions
with `f_i(0) = 0`, `‖f_i'‖_∞ = 1`, bounded second derivatives, and `k ≤ d`). -/
@[ext]
structure HopfieldNetwork (d k : ℕ) where
  /-- Positive decay rates `α_i > 0` for each neuron. -/
  decay : Fin d → ℝ
  /-- Connectivity matrix `W ∈ M_d(ℝ)`. -/
  W : Matrix (Fin d) (Fin d) ℝ
  /-- Input matrix `B ∈ M_{d,k}(ℝ)`. -/
  B : Matrix (Fin d) (Fin k) ℝ
  /-- Componentwise activation functions `f_i : ℝ → ℝ`. -/
  act : Fin d → ℝ → ℝ
  /-- Positivity of neuron decay rates (`α_i > 0`). -/
  decayPos : ∀ i, 0 < decay i
  /-- Smoothness (`C²`) of each activation function. -/
  actContDiff : ∀ i, ContDiff ℝ 2 (act i)
  /-- Normalization at the origin (`f_i(0) = 0`). -/
  actZero : ∀ i, act i 0 = 0
  /-- First-derivative bound `|f_i'(s)| ≤ 1` everywhere. -/
  actDerivBound : ∀ i s, |deriv (act i) s| ≤ 1
  /-- Unit supremum norm `‖f_i'‖_∞ = 1`. -/
  actDerivNormOne : ∀ i, sSup (Set.range fun s ↦ |deriv (act i) s|) = 1
  /-- Boundedness of the second derivative `f_i''` on `ℝ`. -/
  actSecondDerivBdd : ∀ i, BddAbove (Set.range fun s ↦ |iteratedDeriv 2 (act i) s|)
  /-- Dimension bound `k ≤ d`. -/
  kLeD : k ≤ d

section BasicDefs

section MatrixAndBounds

variable {d k : ℕ} (net : HopfieldNetwork d k)

/-- Diagonal decay matrix `D = diag(α_1, …, α_d)`. -/
def HopfieldNetwork.decayMatrix : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal net.decay

theorem HopfieldNetwork.decayMatrix_def :
    net.decayMatrix = Matrix.diagonal net.decay := by rfl

@[simp]
theorem HopfieldNetwork.decayMatrix_apply (i j : Fin d) :
    net.decayMatrix i j = if i = j then net.decay i else 0 := by
  simp [HopfieldNetwork.decayMatrix_def, Matrix.diagonal_apply]

theorem HopfieldNetwork.isHermitian_decayMatrix : net.decayMatrix.IsHermitian := by
  rw [HopfieldNetwork.decayMatrix_def]
  exact Matrix.isHermitian_diagonal net.decay

/-- Linearized system matrix `A = -D + W`. -/
def HopfieldNetwork.systemMatrix : Matrix (Fin d) (Fin d) ℝ :=
  -net.decayMatrix + net.W

theorem HopfieldNetwork.systemMatrix_def :
    net.systemMatrix = -net.decayMatrix + net.W := by rfl

section NonemptyDim

variable [NeZero d]

/-- Minimum decay rate `λ_min(D) = min_i α_i`. -/
def HopfieldNetwork.lambdaMinD : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty net.decay

theorem HopfieldNetwork.lambdaMinD_def :
    net.lambdaMinD = Finset.univ.inf' Finset.univ_nonempty net.decay := by rfl

theorem HopfieldNetwork.lambdaMinD_pos : 0 < net.lambdaMinD := by
  rw [HopfieldNetwork.lambdaMinD_def, Finset.lt_inf'_iff]
  intro i _
  exact net.decayPos i

theorem HopfieldNetwork.lambdaMinD_le (i : Fin d) : net.lambdaMinD ≤ net.decay i :=
  Finset.inf'_le net.decay (Finset.mem_univ i)

/-- Maximum decay rate `λ_max(D) = max_i α_i`. -/
def HopfieldNetwork.lambdaMaxD : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty net.decay

theorem HopfieldNetwork.lambdaMaxD_def :
    net.lambdaMaxD = Finset.univ.sup' Finset.univ_nonempty net.decay := by rfl

theorem HopfieldNetwork.le_lambdaMaxD (i : Fin d) : net.decay i ≤ net.lambdaMaxD :=
  Finset.le_sup' net.decay (Finset.mem_univ i)

theorem HopfieldNetwork.lambdaMaxD_pos : 0 < net.lambdaMaxD :=
  lt_of_lt_of_le (net.decayPos 0) (net.le_lambdaMaxD 0)

theorem HopfieldNetwork.norm_decayMatrix : ‖net.decayMatrix‖ = net.lambdaMaxD := by
  rw [HopfieldNetwork.decayMatrix_def, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg net.lambdaMaxD_pos.le).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (net.decayPos i)]
    exact net.le_lambdaMaxD i
  · rw [HopfieldNetwork.lambdaMaxD_def, Finset.sup'_le_iff]
    intro i _
    calc
      net.decay i = ‖net.decay i‖ := (abs_of_pos (net.decayPos i)).symm
      _ ≤ ‖net.decay‖ := norm_le_pi_norm net.decay i

/-- Dissipativity parameter `Γ = λ_min(D) - ‖W‖`. -/
noncomputable def HopfieldNetwork.dissipativityGap : ℝ :=
  net.lambdaMinD - ‖net.W‖

theorem HopfieldNetwork.dissipativityGap_def :
    net.dissipativityGap = net.lambdaMinD - ‖net.W‖ := by rfl

/-- Uniform Lipschitz / Jacobian bound `Λ = λ_max(D) + ‖W‖`. -/
noncomputable def HopfieldNetwork.driftLipschitzConst : ℝ :=
  net.lambdaMaxD + ‖net.W‖

theorem HopfieldNetwork.driftLipschitzConst_def :
    net.driftLipschitzConst = net.lambdaMaxD + ‖net.W‖ := by rfl

theorem HopfieldNetwork.driftLipschitzConst_pos : 0 < net.driftLipschitzConst :=
  add_pos_of_pos_of_nonneg net.lambdaMaxD_pos (norm_nonneg _)

theorem HopfieldNetwork.neg_dissipativityGap_le_driftLipschitzConst :
    -net.dissipativityGap ≤ net.driftLipschitzConst := by
  rw [HopfieldNetwork.dissipativityGap_def, HopfieldNetwork.driftLipschitzConst_def]
  have hle : net.lambdaMinD ≤ net.lambdaMaxD :=
    le_trans (net.lambdaMinD_le 0) (net.le_lambdaMaxD 0)
  have hmin : 0 < net.lambdaMinD := net.lambdaMinD_pos
  linarith

/-- Uniform second-derivative supremum norm `‖f''‖_∞ = max_i ‖f_i''‖_∞`. -/
noncomputable def HopfieldNetwork.actSecondDerivNorm : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    sSup (Set.range fun s ↦ |iteratedDeriv 2 (net.act i) s|)

theorem HopfieldNetwork.actSecondDerivNorm_def :
    net.actSecondDerivNorm = Finset.univ.sup' Finset.univ_nonempty fun i ↦
      sSup (Set.range fun s ↦ |iteratedDeriv 2 (net.act i) s|) := by rfl

theorem HopfieldNetwork.actSecondDerivNorm_nonneg : 0 ≤ net.actSecondDerivNorm := by
  rw [HopfieldNetwork.actSecondDerivNorm_def]
  refine le_trans ?_ (Finset.le_sup' (fun i ↦ sSup (Set.range fun s ↦
    |iteratedDeriv 2 (net.act i) s|)) (Finset.mem_univ (0 : Fin d)))
  exact le_csSup_of_le (net.actSecondDerivBdd 0) ⟨0, rfl⟩ (abs_nonneg _)

theorem HopfieldNetwork.abs_iteratedDeriv_two_le (i : Fin d) (s : ℝ) :
    |iteratedDeriv 2 (net.act i) s| ≤ net.actSecondDerivNorm := by
  rw [HopfieldNetwork.actSecondDerivNorm_def]
  refine le_trans (le_csSup (net.actSecondDerivBdd i) ⟨s, rfl⟩) ?_
  exact Finset.le_sup' (fun j ↦ sSup (Set.range fun r ↦
    |iteratedDeriv 2 (net.act j) r|)) (Finset.mem_univ i)

/-- Second-derivative drift bound `Λ₁ = ‖W‖ · ‖f''‖_∞`. -/
noncomputable def HopfieldNetwork.secondDerivBound : ℝ :=
  ‖net.W‖ * net.actSecondDerivNorm

theorem HopfieldNetwork.secondDerivBound_def :
    net.secondDerivBound = ‖net.W‖ * net.actSecondDerivNorm := by rfl

theorem HopfieldNetwork.secondDerivBound_nonneg : 0 ≤ net.secondDerivBound :=
  mul_nonneg (norm_nonneg _) net.actSecondDerivNorm_nonneg

end NonemptyDim

/-- Diagonal firing rate map `f(x) = (f_1(x_1), …, f_d(x_d))ᵀ` on `EuclideanSpace ℝ (Fin d)`. -/
def HopfieldNetwork.firingRate (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ net.act i (x i)

theorem HopfieldNetwork.firingRate_def (x : EuclideanSpace ℝ (Fin d)) :
    net.firingRate x = WithLp.toLp 2 fun i ↦ net.act i (x i) := by rfl

@[simp]
theorem HopfieldNetwork.firingRate_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    net.firingRate x i = net.act i (x i) := by rfl

@[simp]
theorem HopfieldNetwork.firingRate_zero : net.firingRate 0 = 0 := by
  ext i
  simp [net.actZero i]

/-- Nonlinear drift vector field `N(x) = -D x + W f(x)`. -/
noncomputable def HopfieldNetwork.drift (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -(Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix x) +
    Matrix.toEuclideanCLM (𝕜 := ℝ) net.W (net.firingRate x)

theorem HopfieldNetwork.drift_def (x : EuclideanSpace ℝ (Fin d)) :
    net.drift x = -(Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix x) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) net.W (net.firingRate x) := by rfl

@[simp]
theorem HopfieldNetwork.drift_zero : net.drift 0 = 0 := by
  simp [HopfieldNetwork.drift_def]

/-- Controlled drift vector field `x ↦ N(x) + B u`. -/
noncomputable def HopfieldNetwork.controlledDrift (u : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  net.drift x + inputOp net.B u

theorem HopfieldNetwork.controlledDrift_def (u : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) :
    net.controlledDrift u x = net.drift x + inputOp net.B u := by rfl

@[simp]
theorem HopfieldNetwork.controlledDrift_zero :
    net.controlledDrift 0 = net.drift := by
  ext x
  simp [HopfieldNetwork.controlledDrift_def]

theorem HopfieldNetwork.lipschitzWith_act (i : Fin d) : LipschitzWith 1 (net.act i) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ ?_
  have hdiff : Differentiable ℝ (net.act i) :=
    (net.actContDiff i).differentiable (by norm_num)
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun z _ ↦ hdiff z) (fun z _ ↦ by
      simpa [Real.norm_eq_abs] using net.actDerivBound i z)
    convex_univ (mem_univ y) (mem_univ x)
  simpa [one_mul] using hmv

theorem HopfieldNetwork.lipschitzWith_firingRate : LipschitzWith 1 net.firingRate := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hi : dist (net.act i (x i)) (net.act i (y i)) ≤ dist (x i) (y i) := by
    simpa using (net.lipschitzWith_act i).dist_le_mul (x i) (y i)
  exact pow_le_pow_left₀ dist_nonneg hi 2

theorem HopfieldNetwork.lipschitzWith_drift_base :
    LipschitzWith (‖net.decayMatrix‖ + ‖net.W‖).toNNReal net.drift := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hnn : 0 ≤ ‖net.decayMatrix‖ + ‖net.W‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [Real.coe_toNNReal _ hnn, dist_eq_norm, dist_eq_norm]
  have hsub : net.drift x - net.drift y =
      -(Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix (x - y)) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) net.W (net.firingRate x - net.firingRate y) := by
    simp only [HopfieldNetwork.drift_def, map_sub]
    abel
  rw [hsub]
  calc
    ‖-(Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix (x - y)) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) net.W (net.firingRate x - net.firingRate y)‖
      ≤ ‖-(Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix (x - y))‖ +
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.W (net.firingRate x - net.firingRate y)‖ :=
        norm_add_le _ _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix (x - y)‖ +
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.W (net.firingRate x - net.firingRate y)‖ := by
        rw [norm_neg]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix‖ * ‖x - y‖ +
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.W‖ * ‖net.firingRate x - net.firingRate y‖ := by
        gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖net.decayMatrix‖ * ‖x - y‖ + ‖net.W‖ * ‖x - y‖ := by
        rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM]
        gcongr
        simpa [dist_eq_norm] using net.lipschitzWith_firingRate.dist_le_mul x y
    _ = (‖net.decayMatrix‖ + ‖net.W‖) * ‖x - y‖ := by ring

theorem HopfieldNetwork.lipschitzWith_drift [NeZero d] :
    LipschitzWith net.driftLipschitzConst.toNNReal net.drift := by
  rw [HopfieldNetwork.driftLipschitzConst_def, ← net.norm_decayMatrix]
  exact net.lipschitzWith_drift_base

theorem HopfieldNetwork.lipschitzWith_controlledDrift_base (u : EuclideanSpace ℝ (Fin k)) :
    LipschitzWith (‖net.decayMatrix‖ + ‖net.W‖).toNNReal (net.controlledDrift u) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa [HopfieldNetwork.controlledDrift_def, dist_eq_norm, add_sub_add_right_eq_sub] using
    net.lipschitzWith_drift_base.dist_le_mul x y

theorem HopfieldNetwork.lipschitzWith_controlledDrift [NeZero d]
    (u : EuclideanSpace ℝ (Fin k)) :
    LipschitzWith net.driftLipschitzConst.toNNReal (net.controlledDrift u) := by
  rw [HopfieldNetwork.driftLipschitzConst_def, ← net.norm_decayMatrix]
  exact net.lipschitzWith_controlledDrift_base u

/-- Global autonomous flow `φ_t : ℝ^d → ℝ^d` generated by `dx/dt = N(x)`. -/
noncomputable def HopfieldNetwork.flow : Flow ℝ (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.flowOfLipschitz net.drift net.lipschitzWith_drift_base

theorem HopfieldNetwork.flow_def :
    net.flow = TauCeti.flowOfLipschitz net.drift net.lipschitzWith_drift_base := by rfl

/-- Inverse flow `ψ_t = (φ_t)⁻¹ = φ_{-t}`. -/
noncomputable def HopfieldNetwork.invFlow (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  net.flow (-t) x

theorem HopfieldNetwork.invFlow_def (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    net.invFlow t x = net.flow (-t) x := by rfl

@[simp]
theorem HopfieldNetwork.flow_zero (x : EuclideanSpace ℝ (Fin d)) :
    net.flow 0 x = x :=
  net.flow.map_zero_apply x

@[simp]
theorem HopfieldNetwork.invFlow_zero (x : EuclideanSpace ℝ (Fin d)) :
    net.invFlow 0 x = x := by
  simp [HopfieldNetwork.invFlow_def]

@[simp]
theorem HopfieldNetwork.flow_invFlow (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    net.flow t (net.invFlow t x) = x := by
  rw [HopfieldNetwork.invFlow_def, ← net.flow.map_add, add_neg_cancel, net.flow_zero]

@[simp]
theorem HopfieldNetwork.invFlow_flow (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    net.invFlow t (net.flow t x) = x := by
  rw [HopfieldNetwork.invFlow_def, ← net.flow.map_add, neg_add_cancel, net.flow_zero]

theorem HopfieldNetwork.flow_add (s t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    net.flow (s + t) x = net.flow s (net.flow t x) :=
  net.flow.map_add s t x

theorem HopfieldNetwork.invFlow_add (s t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    net.invFlow (s + t) x = net.invFlow s (net.invFlow t x) := by
  rw [HopfieldNetwork.invFlow_def, HopfieldNetwork.invFlow_def, HopfieldNetwork.invFlow_def,
    neg_add, net.flow_add]

theorem HopfieldNetwork.hasDerivAt_flow (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s ↦ net.flow s x) (net.drift (net.flow t x)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz net.lipschitzWith_drift_base x t

theorem HopfieldNetwork.hasDerivAt_invFlow (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s ↦ net.invFlow s x) (-net.drift (net.invFlow t x)) t := by
  have h := (net.hasDerivAt_flow x (-t)).scomp t (hasDerivAt_neg t)
  simpa [HopfieldNetwork.invFlow_def, Function.comp_def] using h

/-- Unique global solution `x(t)` to `dx/dt = N(x) + B u`, `x(0) = x₀`
under constant control `u`. -/
noncomputable def HopfieldNetwork.stateSol (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  TauCeti.flowOfLipschitz (net.controlledDrift u)
    (net.lipschitzWith_controlledDrift_base u) t x₀

theorem HopfieldNetwork.stateSol_def (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.stateSol u t x₀ =
      TauCeti.flowOfLipschitz (net.controlledDrift u)
        (net.lipschitzWith_controlledDrift_base u) t x₀ := by rfl

@[simp]
theorem HopfieldNetwork.stateSol_zero_time (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.stateSol u 0 x₀ = x₀ := by
  simp [HopfieldNetwork.stateSol_def]

@[simp]
theorem HopfieldNetwork.stateSol_zero_control (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.stateSol 0 t x₀ = net.flow t x₀ := by
  rw [HopfieldNetwork.stateSol_def, HopfieldNetwork.flow_def]
  exact TauCeti.flowOfLipschitz_apply_eq_of_eqOn (net.lipschitzWith_controlledDrift_base 0)
    net.lipschitzWith_drift_base fun _ _ ↦ by simp

theorem HopfieldNetwork.hasDerivAt_stateSol (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s ↦ net.stateSol u s x₀)
      (net.drift (net.stateSol u t x₀) + inputOp net.B u) t := by
  simpa [HopfieldNetwork.stateSol_def, HopfieldNetwork.controlledDrift_def] using
    TauCeti.hasDerivAt_flowOfLipschitz (net.lipschitzWith_controlledDrift_base u) x₀ t

theorem HopfieldNetwork.continuous_stateSol (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Continuous fun t ↦ net.stateSol u t x₀ :=
  (TauCeti.flowOfLipschitz (net.controlledDrift u)
    (net.lipschitzWith_controlledDrift_base u)).continuous continuous_id continuous_const

theorem HopfieldNetwork.eq_stateSol_of_hasDerivWithinAt {u : EuclideanSpace ℝ (Fin k)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hγ : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt γ (net.drift (γ t) + inputOp net.B u) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    γ t = net.stateSol u t (γ 0) := by
  have hic : IsIntegralCurveOn γ (fun _ y ↦ net.controlledDrift u y) (Icc 0 T) :=
    fun s hs ↦ by simpa [HopfieldNetwork.controlledDrift_def] using hγ s hs
  rw [HopfieldNetwork.stateSol_def]
  refine TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn
    (net.lipschitzWith_controlledDrift_base u) hic ?_
  rw [uIcc_of_le ht.1]
  exact Icc_subset_Icc le_rfl ht.2

/-- State trajectory on `[0, T]` under the two-piece step control `stepControl τ T u`. When
`τ ≤ T`, the control is `0` on `[0, T - τ]` and `u` on `(T - τ, T]`; when `T < τ`,
`stepControl τ T u` equals `u` on `[0, T]` so the trajectory equals `stateSol u t x₀`. -/
noncomputable def HopfieldNetwork.stepStateSol (τ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  if τ ≤ T then
    if t ≤ T - τ then net.flow t x₀
    else net.stateSol u (t - (T - τ)) (net.flow (T - τ) x₀)
  else net.stateSol u t x₀

theorem HopfieldNetwork.stepStateSol_def (τ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    net.stepStateSol τ T x₀ u t =
      if τ ≤ T then
        if t ≤ T - τ then net.flow t x₀
        else net.stateSol u (t - (T - τ)) (net.flow (T - τ) x₀)
      else net.stateSol u t x₀ := by rfl

theorem HopfieldNetwork.stepStateSol_of_le {τ T t : ℝ} (hτT : τ ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) (ht : t ≤ T - τ) :
    net.stepStateSol τ T x₀ u t = net.flow t x₀ := by
  simp [HopfieldNetwork.stepStateSol_def, hτT, ht]

theorem HopfieldNetwork.stepStateSol_of_gt {τ T t : ℝ} (hτT : τ ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) (ht : T - τ < t) :
    net.stepStateSol τ T x₀ u t = net.stateSol u (t - (T - τ)) (net.flow (T - τ) x₀) := by
  simp [HopfieldNetwork.stepStateSol_def, hτT, ht.not_ge]

theorem HopfieldNetwork.stepStateSol_of_lt {τ T : ℝ} (hTτ : T < τ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    net.stepStateSol τ T x₀ u t = net.stateSol u t x₀ := by
  simp [HopfieldNetwork.stepStateSol_def, hTτ.not_ge]

theorem HopfieldNetwork.stepStateSol_zero (τ T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    net.stepStateSol τ T x₀ u 0 = x₀ := by
  by_cases hτT : τ ≤ T
  · rw [net.stepStateSol_of_le hτT x₀ u (sub_nonneg.mpr hτT), net.flow_zero]
  · rw [net.stepStateSol_of_lt (lt_of_not_ge hτT) x₀ u, net.stateSol_zero_time]

theorem HopfieldNetwork.stepStateSol_final {τ T : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    net.stepStateSol τ T x₀ u T = net.stateSol u τ (net.flow (T - τ) x₀) := by
  rw [net.stepStateSol_of_gt hτT x₀ u (by linarith)]
  ring_nf

theorem HopfieldNetwork.continuous_stepStateSol (τ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) :
    Continuous (net.stepStateSol τ T x₀ u) := by
  by_cases hτT : τ ≤ T
  · have hf1 : Continuous fun t ↦ net.flow t x₀ :=
      net.flow.continuous continuous_id continuous_const
    have hf2 : Continuous fun t ↦ net.stateSol u (t - (T - τ)) (net.flow (T - τ) x₀) :=
      (net.continuous_stateSol u (net.flow (T - τ) x₀)).comp
        (continuous_id.sub continuous_const)
    have huniv : Iic (T - τ) ∪ Ici (T - τ) = Set.univ := Iic_union_Ici
    rw [← continuousOn_univ, ← huniv]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
    · exact hf1.continuousOn.congr fun t (ht : t ≤ T - τ) ↦
        net.stepStateSol_of_le hτT x₀ u ht
    · refine hf2.continuousOn.congr fun t (ht : T - τ ≤ t) ↦ ?_
      rcases eq_or_lt_of_le ht with rfl | hlt
      · rw [net.stepStateSol_of_le hτT x₀ u le_rfl]
        dsimp only
        rw [sub_self, net.stateSol_zero_time]
      · exact net.stepStateSol_of_gt hτT x₀ u hlt
  · rw [show net.stepStateSol τ T x₀ u = fun t ↦ net.stateSol u t x₀ from
      funext (net.stepStateSol_of_lt (lt_of_not_ge hτT) x₀ u)]
    exact net.continuous_stateSol u x₀

end MatrixAndBounds

/-- General piecewise-constant control on `[0, T]` with `m + 1` time intervals `[t_j, t_{j+1}]`. -/
structure PiecewiseControl (k : ℕ) (T : ℝ) where
  /-- Number of pieces minus one (so `pieces + 1` intervals). -/
  pieces : ℕ
  /-- Partition endpoints `0 = times 0 ≤ times 1 ≤ … ≤ times (pieces + 1) = T`. -/
  times : Fin (pieces + 2) → ℝ
  /-- Constant control value on each subinterval. -/
  values : Fin (pieces + 1) → EuclideanSpace ℝ (Fin k)
  /-- Start time is `0`. -/
  times_zero : times 0 = 0
  /-- End time is `T`. -/
  times_last : times (Fin.last (pieces + 1)) = T
  /-- Monotonicity of partition times. -/
  times_mono : Monotone times

section MatrixAndBounds

variable {d k : ℕ} (net : HopfieldNetwork d k)

/-- Recursive state at each partition node under a piecewise-constant control `u`. -/
noncomputable def HopfieldNetwork.piecewiseNodeState {T : ℝ} (u : PiecewiseControl k T)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Fin (u.pieces + 2) → EuclideanSpace ℝ (Fin d)
  | ⟨0, _⟩ => x₀
  | ⟨j + 1, hj⟩ =>
    let prev := piecewiseNodeState u x₀ ⟨j, Nat.lt_of_succ_lt hj⟩
    let dt := u.times ⟨j + 1, hj⟩ - u.times ⟨j, Nat.lt_of_succ_lt hj⟩
    net.stateSol (u.values ⟨j, Nat.succ_lt_succ_iff.mp hj⟩) dt prev

/-- Terminal state at time `T` under a piecewise-constant control `u`. -/
noncomputable def HopfieldNetwork.piecewiseTerminalState {T : ℝ} (u : PiecewiseControl k T)
    (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  net.piecewiseNodeState u x₀ (Fin.last (u.pieces + 1))

theorem HopfieldNetwork.piecewiseNodeState_zero {T : ℝ} (u : PiecewiseControl k T)
    (x₀ : EuclideanSpace ℝ (Fin d)) (h0 : 0 < u.pieces + 2 := Nat.succ_pos _) :
    net.piecewiseNodeState u x₀ ⟨0, h0⟩ = x₀ :=
  HopfieldNetwork.piecewiseNodeState.eq_1 net u x₀ h0

theorem HopfieldNetwork.piecewiseNodeState_succ {T : ℝ} (u : PiecewiseControl k T)
    (x₀ : EuclideanSpace ℝ (Fin d)) {j : ℕ} (hj : j + 1 < u.pieces + 2) :
    net.piecewiseNodeState u x₀ ⟨j + 1, hj⟩ =
      net.stateSol (u.values ⟨j, Nat.succ_lt_succ_iff.mp hj⟩)
        (u.times ⟨j + 1, hj⟩ - u.times ⟨j, Nat.lt_of_succ_lt hj⟩)
        (net.piecewiseNodeState u x₀ ⟨j, Nat.lt_of_succ_lt hj⟩) :=
  HopfieldNetwork.piecewiseNodeState.eq_2 net u x₀ j hj

theorem HopfieldNetwork.piecewiseTerminalState_def {T : ℝ} (u : PiecewiseControl k T)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.piecewiseTerminalState u x₀ =
      net.piecewiseNodeState u x₀ (Fin.last (u.pieces + 1)) := by rfl

/-- System `(2)` is step controllable over `[0, T]` if every pair `(x⁰, x¹)` is connected by a
piecewise-constant control on `[0, T]`. -/
def HopfieldNetwork.IsStepControllable (T : ℝ) : Prop :=
  ∀ x₀ x₁ : EuclideanSpace ℝ (Fin d), ∃ u : PiecewiseControl k T,
    net.piecewiseTerminalState u x₀ = x₁

theorem HopfieldNetwork.isStepControllable_def (T : ℝ) :
    net.IsStepControllable T = ∀ x₀ x₁ : EuclideanSpace ℝ (Fin d),
      ∃ u : PiecewiseControl k T, net.piecewiseTerminalState u x₀ = x₁ := by rfl

/-- Constant-input reachable set `R_c(T, x⁰)` over `[0, T]`. -/
def HopfieldNetwork.cReachableSet (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x₁ | ∃ u : EuclideanSpace ℝ (Fin k), net.stateSol u T x₀ = x₁}

theorem HopfieldNetwork.cReachableSet_def (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.cReachableSet T x₀ = {x₁ | ∃ u : EuclideanSpace ℝ (Fin k), net.stateSol u T x₀ = x₁} := by
  rfl

@[simp]
theorem HopfieldNetwork.mem_cReachableSet_iff {T : ℝ} {x₀ x₁ : EuclideanSpace ℝ (Fin d)} :
    x₁ ∈ net.cReachableSet T x₀ ↔ ∃ u : EuclideanSpace ℝ (Fin k), net.stateSol u T x₀ = x₁ := by
  rfl

/-- Step-function reachable set `R_{sc}(τ, T, x⁰)` with control active on `(T - τ, T] ∩ [0, T]`. -/
def HopfieldNetwork.scReachableSet (τ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x₁ | ∃ u : EuclideanSpace ℝ (Fin k), net.stepStateSol τ T x₀ u T = x₁}

theorem HopfieldNetwork.scReachableSet_def (τ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.scReachableSet τ T x₀ =
      {x₁ | ∃ u : EuclideanSpace ℝ (Fin k), net.stepStateSol τ T x₀ u T = x₁} := by rfl

@[simp]
theorem HopfieldNetwork.mem_scReachableSet_iff {τ T : ℝ} {x₀ x₁ : EuclideanSpace ℝ (Fin d)} :
    x₁ ∈ net.scReachableSet τ T x₀ ↔
      ∃ u : EuclideanSpace ℝ (Fin k), net.stepStateSol τ T x₀ u T = x₁ := by rfl

/-- Complete controllability over `[0, T]` with constant controls: `R_c(T, x⁰) = ℝ^d`
for all `x⁰`. -/
def HopfieldNetwork.IsCompletelyCControllable (T : ℝ) : Prop :=
  ∀ x₀ : EuclideanSpace ℝ (Fin d), net.cReachableSet T x₀ = Set.univ

theorem HopfieldNetwork.isCompletelyCControllable_def (T : ℝ) :
    net.IsCompletelyCControllable T =
      ∀ x₀ : EuclideanSpace ℝ (Fin d), net.cReachableSet T x₀ = Set.univ := by rfl

end MatrixAndBounds

/-- Two-piece step-function control `u_{sf, τ}(t) = 0` on `[0, T - τ]`
and `u` on `(T - τ, T]`. -/
noncomputable def stepControl {k : ℕ} (τ T : ℝ) (u : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    EuclideanSpace ℝ (Fin k) :=
  if t ≤ T - τ then 0 else u

theorem stepControl_def {k : ℕ} (τ T : ℝ) (u : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    stepControl τ T u t = if t ≤ T - τ then 0 else u := by rfl

@[simp]
theorem stepControl_of_le {k : ℕ} {τ T t : ℝ} (u : EuclideanSpace ℝ (Fin k)) (ht : t ≤ T - τ) :
    stepControl τ T u t = 0 := by
  simp [stepControl_def, ht]

@[simp]
theorem stepControl_of_gt {k : ℕ} {τ T t : ℝ} (u : EuclideanSpace ℝ (Fin k)) (ht : T - τ < t) :
    stepControl τ T u t = u := by
  simp [stepControl_def, ht.not_ge]

/-- Complex spectrum `σ(M)` of a real square matrix `M`. -/
noncomputable def complexSpectrum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Set ℂ :=
  spectrum ℂ (M.map (algebraMap ℝ ℂ))

theorem complexSpectrum_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    complexSpectrum M = spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by rfl

/-- Spectral non-resonance condition `i (2π ℓ / T) ∉ σ(M)` for all `ℓ ∈ ℤ`. -/
def SpectralNonResonance {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (T : ℝ) : Prop :=
  ∀ ℓ : ℤ, Complex.I * (2 * Real.pi * (ℓ : ℂ) / (T : ℂ)) ∉ complexSpectrum M

theorem SpectralNonResonance_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (T : ℝ) :
    SpectralNonResonance M T =
      ∀ ℓ : ℤ, Complex.I * (2 * Real.pi * (ℓ : ℂ) / (T : ℂ)) ∉ complexSpectrum M := by rfl

/-- Constructs a linear Hopfield network (`f_i(s) = s`) from decay rates `α > 0`, connectivity `W`,
and input matrix `B` with `k ≤ d`. -/
def linearNetwork {d k : ℕ} (decay : Fin d → ℝ) (hdecay : ∀ i, 0 < decay i)
    (W : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (hkd : k ≤ d) : HopfieldNetwork d k where
  decay := decay
  W := W
  B := B
  act := fun _ s ↦ s
  decayPos := hdecay
  actContDiff := fun _ ↦ contDiff_id
  actZero := fun _ ↦ rfl
  actDerivBound := fun _ s ↦ by simp
  actDerivNormOne := fun _ ↦ by
    have hrange : (Set.range fun s : ℝ ↦ |deriv (fun r : ℝ ↦ r) s|) = {1} := by
      ext y; simp
    rw [hrange, csSup_singleton]
  actSecondDerivBdd := fun _ ↦ by
    refine ⟨0, ?_⟩
    rintro y ⟨s, rfl⟩
    simp [iteratedDeriv_succ']
  kLeD := hkd

@[simp]
theorem linearNetwork_decay {d k : ℕ} {decay : Fin d → ℝ} {hdecay : ∀ i, 0 < decay i}
    {W : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin k) ℝ} {hkd : k ≤ d} :
    (linearNetwork decay hdecay W B hkd).decay = decay := by rfl

@[simp]
theorem linearNetwork_W {d k : ℕ} {decay : Fin d → ℝ} {hdecay : ∀ i, 0 < decay i}
    {W : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin k) ℝ} {hkd : k ≤ d} :
    (linearNetwork decay hdecay W B hkd).W = W := by rfl

@[simp]
theorem linearNetwork_B {d k : ℕ} {decay : Fin d → ℝ} {hdecay : ∀ i, 0 < decay i}
    {W : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin k) ℝ} {hkd : k ≤ d} :
    (linearNetwork decay hdecay W B hkd).B = B := by rfl

@[simp]
theorem linearNetwork_act {d k : ℕ} {decay : Fin d → ℝ} {hdecay : ∀ i, 0 < decay i}
    {W : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin k) ℝ} {hkd : k ≤ d}
    (i : Fin d) (s : ℝ) :
    (linearNetwork decay hdecay W B hkd).act i s = s := by rfl

theorem linearNetwork_drift {d k : ℕ} {decay : Fin d → ℝ} {hdecay : ∀ i, 0 < decay i}
    {W : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin k) ℝ} {hkd : k ≤ d}
    (x : EuclideanSpace ℝ (Fin d)) :
    (linearNetwork decay hdecay W B hkd).drift x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (linearNetwork decay hdecay W B hkd).systemMatrix x := by
  ext i
  simp [HopfieldNetwork.drift_def, HopfieldNetwork.systemMatrix_def,
    HopfieldNetwork.firingRate_def, map_add, map_neg]

end BasicDefs

end Papers.arxiv_2410_17199
