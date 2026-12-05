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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2410_17199.Defs
public import Papers.arxiv_2410_17199.FlowEstimates
public import Papers.arxiv_2410_17199.SecondDerivFlow
public import Papers.arxiv_2410_17199.LinearControl
public import Papers.arxiv_2410_17199.Representations
public import Papers.arxiv_2410_17199.ForwardExpansion
public import Papers.arxiv_2410_17199.BackwardExpansion
public import Papers.arxiv_2410_17199.ForwardAsymptotics
public import Papers.arxiv_2410_17199.BackwardAsymptotics
public import Papers.arxiv_2410_17199.Reachability

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic

/-!
# Formalization Notes Counterexamples and Non-Trivial `tanh` Hopfield Witnesses

This file constructs non-trivial `Real.tanh`-activated `HopfieldNetwork` witnesses
(`coupledTanhNetwork` and `tanhScalarNetwork`), verifies joint non-vacuity of the forward and
backward nominal-state synthesis theorems on `coupledTanhNetwork`, and provides genuine-carrier
counterexamples disproving five erroneous statements in
`tamekue2024control.tex` (`arXiv:2410.17199v1`) under standard
Lean axioms:

* **Erratum 1 (`pro:control synthesis in small time 1`, L513)**:
  on `tanhScalarNetwork (1 / 2)` at `x₀ = 0`, `u = 0`, the negative exponent `-T U_T(x₀)` fails at
  order `O(T)`, while `+T U_T(x₀)` vanishes identically.
* **Erratum 2 (`\label{thm:endpoint error of the forward nominal-state synthesis control}`,
  `\label{eq:equation for u general}` at L534 &
  `\label{eq:endpoints error forward nominal-state synthesis control}` at L542;
  `\label{thm:forward explicit nominal-state synthesis step function}`,
  `\label{eq:endpoints error forward nominal-state synthesis step function}` at L614)**: on
  `tanhScalarNetwork (1 / 2)` with `x₀ = 0`, `x₁ = (1)`, explicit constant/step synthesis and the
  exact-control difference fail at order `O(T)` (resp. `O(τ)`).
* **Erratum 3 (`\label{thm:endpoint error of the backward nominal-state synthesis control}`,
  L697)**: on
  `tanhScalarNetwork (1 / 2)` with `x₀ = 0`, `x₁ = (2)`, backward synthesis fails at `O(T)`.
* **Erratum 4 (`\label{thm:backward nominal-state synthesis step function}`, L720 &
  `\label{eq:endpoints error backward nominal-state synthesis step function}`, L731)**: on 1D
  `linearNetwork` (`decay = 1`, `W = 0`, `B = 1`) with `T = 1`, `x₀ = 0`, `x₁ = (1)`, the L720
  formula using `ψ_T(x₁) - x₀` produces `Θ(1)` endpoint error as `τ → 0⁺`.
* **Erratum 5 (`\label{ss:reachability via control synthesis methods}`, L799)**: on an underactuated
  2D `linearNetwork` (`decay = ![1, 1]`, `W = 0`, `B = [e₁]`) with `x₀ = (0, 1)`, `T = 1 < τ = 2`,
  spectral non-resonance holds yet `R_{sc}(τ, T, x₀) ≠ R_c(τ, x₀)` (and
  `R_c(τ, φ_{T - τ}(x₀)) ≠ R_c(τ, x₀)`).
-/

open Asymptotics Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

public section

namespace Papers.arxiv_2410_17199

section TanhHopfieldWitnesses

private lemma deriv_tanh_eq (s : ℝ) : deriv Real.tanh s = (Real.cosh s ^ 2)⁻¹ := by
  have hfun : Real.tanh = fun r ↦ Real.sinh r / Real.cosh r := funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  refine (((Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s)
    (Real.cosh_pos s).ne').congr_deriv ?_).deriv
  have hsq : Real.cosh s * Real.cosh s - Real.sinh s * Real.sinh s = 1 := by
    simpa only [sq] using Real.cosh_sq_sub_sinh_sq s
  rw [hsq, one_div]

private lemma hasDerivAt_cosh_sq_inv (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (Real.cosh r ^ 2)⁻¹)
      (-(2 * Real.cosh s * Real.sinh s) / (Real.cosh s ^ 2) ^ 2) s :=
  (((Real.hasDerivAt_cosh s).pow 2).congr_deriv (by simp)).inv
    (pow_ne_zero 2 (Real.cosh_pos s).ne')

private lemma abs_deriv_cosh_sq_inv_le (s : ℝ) :
    |-(2 * Real.cosh s * Real.sinh s) / (Real.cosh s ^ 2) ^ 2| ≤ 2 := by
  have hc : 0 < Real.cosh s := Real.cosh_pos s
  have hsinh : |Real.sinh s| ≤ Real.cosh s :=
    (sq_le_sq₀ (abs_nonneg _) hc.le).mp (by rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq s])
  have h1 : Real.cosh s ^ 2 ≤ (Real.cosh s ^ 2) ^ 2 := by
    nlinarith [one_le_pow₀ (Real.one_le_cosh s) (n := 2)]
  rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < (Real.cosh s ^ 2) ^ 2)]
  refine div_le_of_le_mul₀ (by positivity) (by norm_num) ?_
  rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hc]
  nlinarith

private lemma abs_deriv_tanh_le_one (s : ℝ) : |deriv Real.tanh s| ≤ 1 := by
  rw [deriv_tanh_eq, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh s))

private lemma contDiff_tanh : ContDiff ℝ 2 Real.tanh := by
  rw [show Real.tanh = fun r ↦ Real.sinh r / Real.cosh r from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun r ↦ (Real.cosh_pos r).ne'

private lemma sSup_abs_deriv_tanh_eq_one :
    sSup (Set.range fun s : ℝ ↦ |deriv Real.tanh s|) = 1 :=
  le_antisymm
    (csSup_le ⟨1, 0, by simp [deriv_tanh_eq]⟩ fun _ ⟨s, hs⟩ ↦ hs ▸ abs_deriv_tanh_le_one s)
    (le_csSup ⟨1, fun _ ⟨s, hs⟩ ↦ hs ▸ abs_deriv_tanh_le_one s⟩ ⟨0, by simp [deriv_tanh_eq]⟩)

private lemma actSecondDerivBdd_tanh :
    BddAbove (Set.range fun s : ℝ ↦ |iteratedDeriv 2 Real.tanh s|) := by
  refine ⟨2, fun _ ⟨s, hs⟩ ↦ ?_⟩
  rw [← hs]
  dsimp only
  rw [iteratedDeriv_succ', iteratedDeriv_one,
    show deriv Real.tanh = fun r ↦ (Real.cosh r ^ 2)⁻¹ from funext deriv_tanh_eq,
    (hasDerivAt_cosh_sq_inv s).deriv]
  exact abs_deriv_cosh_sq_inv_le s

/-- Non-trivial coupled 2-neuron, 1-input `Real.tanh` Hopfield network with unequal decay rates
`[2, 3]` and symmetric off-diagonal coupling `1 / 2`. -/
noncomputable def coupledTanhNetwork : HopfieldNetwork 2 1 where
  decay := ![2, 3]; W := Matrix.of fun i j ↦ if i = j then 0 else (1 / 2 : ℝ)
  B := Matrix.of fun i _ ↦ if i = 0 then 1 else 0; act := fun _ s ↦ Real.tanh s
  decayPos := fun i ↦ by fin_cases i <;> norm_num
  actContDiff := fun _ ↦ contDiff_tanh; actZero := fun _ ↦ Real.tanh_zero
  actDerivBound := fun _ ↦ abs_deriv_tanh_le_one
  actDerivNormOne := fun _ ↦ sSup_abs_deriv_tanh_eq_one
  actSecondDerivBdd := fun _ ↦ actSecondDerivBdd_tanh; kLeD := by norm_num

theorem coupledTanhNetwork_def :
    coupledTanhNetwork.decay = ![2, 3] ∧
      coupledTanhNetwork.W = Matrix.of (fun i j ↦ if i = j then 0 else (1 / 2 : ℝ)) ∧
      coupledTanhNetwork.B = Matrix.of (fun i _ ↦ if i = 0 then 1 else 0) ∧
      coupledTanhNetwork.act = fun _ s ↦ Real.tanh s := ⟨rfl, rfl, rfl, rfl⟩

@[simp] theorem coupledTanhNetwork_decay : coupledTanhNetwork.decay = ![2, 3] := by rfl
@[simp] theorem coupledTanhNetwork_W (i j : Fin 2) :
    coupledTanhNetwork.W i j = if i = j then 0 else (1 / 2 : ℝ) := by rfl
@[simp] theorem coupledTanhNetwork_B (i : Fin 2) (j : Fin 1) :
    coupledTanhNetwork.B i j = if i = 0 then 1 else 0 := by rfl
@[simp] theorem coupledTanhNetwork_act (i : Fin 2) (s : ℝ) :
    coupledTanhNetwork.act i s = Real.tanh s := by rfl

private lemma coupledTanhNetwork_W_norm_le : ‖coupledTanhNetwork.W‖ ≤ 1 / 2 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 : (Matrix.toEuclideanCLM (𝕜 := ℝ) coupledTanhNetwork.W x) 0 = (1 / 2 : ℝ) * x 1 := by
    rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]; simp
  have h1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) coupledTanhNetwork.W x) 1 = (1 / 2 : ℝ) * x 0 := by
    rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]; simp
  rw [h0, h1]; simp only [Real.norm_eq_abs, sq_abs]; linarith

private lemma coupledTanhNetwork_lambdaMinD : coupledTanhNetwork.lambdaMinD = 2 := by
  rw [HopfieldNetwork.lambdaMinD_def, coupledTanhNetwork_decay]
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))) ?_
  rw [Finset.le_inf'_iff]; intro i _; fin_cases i <;> norm_num

/-- Dissipativity gap condition `‖W‖ < λ_min(D)` (`1 / 2 < 2`) on `coupledTanhNetwork`. -/
theorem coupledTanhNetwork_norm_lt :
    ‖coupledTanhNetwork.W‖ < coupledTanhNetwork.lambdaMinD := by
  linarith [coupledTanhNetwork_W_norm_le, coupledTanhNetwork_lambdaMinD]

/-- Universal spectral non-resonance on `coupledTanhNetwork` for every state and `T > 0`. -/
theorem coupledTanhNetwork_spectralNonResonance (x : EuclideanSpace ℝ (Fin 2))
    {T : ℝ} (hT : 0 < T) :
    SpectralNonResonance
      (-coupledTanhNetwork.decayMatrix +
        coupledTanhNetwork.W * coupledTanhNetwork.actDerivDiag x) T :=
  coupledTanhNetwork.spectralNonResonance_forall_of_norm_lt coupledTanhNetwork_norm_lt x hT

private lemma coupledTanhNetwork_driftLipschitzConst_le :
    coupledTanhNetwork.driftLipschitzConst ≤ 7 / 2 := by
  rw [HopfieldNetwork.driftLipschitzConst_def]
  have hmax : coupledTanhNetwork.lambdaMaxD = 3 := by
    rw [HopfieldNetwork.lambdaMaxD_def, coupledTanhNetwork_decay]
    refine le_antisymm ?_ (Finset.le_sup' (![2, 3] : Fin 2 → ℝ) (Finset.mem_univ 1))
    rw [Finset.sup'_le_iff]; intro i _; fin_cases i <;> norm_num
  linarith [coupledTanhNetwork_W_norm_le]

/-- Joint non-vacuity on `coupledTanhNetwork` at `T = 1 / 4` and nonzero `(x₀, x₁)`:
`forwardSynthOp`, `backwardSynthOp`, `forwardExplicitRhs`, and `backwardExplicitRhs` are all
non-resonant, invertible, and solvable. -/
theorem coupledTanhNetwork_joint_nonvacuity_at_quarter :
    let net := coupledTanhNetwork
    let T : ℝ := 1 / 4
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x₁ : EuclideanSpace ℝ (Fin 2) := net.flow T x₀
    x₀ ≠ 0 ∧ x₁ ≠ 0 ∧
      SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T ∧
      SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow T x₁)) T ∧
      IsUnit (net.forwardSynthOp T (net.flow T x₀)) ∧
      IsUnit (net.backwardSynthOp T x₁) ∧
      inputOp net.B (0 : EuclideanSpace ℝ (Fin 1)) = net.forwardExplicitRhs T x₀ x₁ ∧
      inputOp net.B (0 : EuclideanSpace ℝ (Fin 1)) = net.backwardExplicitRhs T x₀ x₁ := by
  intro net T x₀ x₁
  have hT : 0 < T := by norm_num
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [x₀] at this
  have hx₁ : x₁ ≠ 0 := fun h ↦ hx₀ (by
    have := congrArg (net.invFlow T) h
    simpa [x₁, HopfieldNetwork.invFlow_def, net.flow_zero_point] using this)
  have hsf := coupledTanhNetwork_spectralNonResonance (net.flow T x₀) hT
  have hsb := coupledTanhNetwork_spectralNonResonance (net.invFlow T x₁) hT
  refine ⟨hx₀, hx₁, hsf, hsb, net.isUnit_forwardSynthOp hT.ne' hsf,
    net.isUnit_backwardSynthOp hT.ne' x₁ hsb,
    by simp [HopfieldNetwork.forwardExplicitRhs_def, x₁],
    by simp [HopfieldNetwork.backwardExplicitRhs_def, x₁]⟩

/-- Joint non-vacuity instantiation of `norm_stateSol_sub_target_le_of_forwardExplicitRhs` and
`norm_stateSol_sub_target_le_of_backwardExplicitRhs` on `coupledTanhNetwork` with nonzero
`(x₀, x₁)` (since `1 / 8 ≤ 1 / (2 * Λ)` and `Λ ≤ 7 / 2`). -/
theorem coupledTanhNetwork_joint_nonvacuity_bounds :
    let net := coupledTanhNetwork
    let T : ℝ := 1 / 8
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x₁ : EuclideanSpace ℝ (Fin 2) := net.flow T x₀
    x₀ ≠ 0 ∧ x₁ ≠ 0 ∧
      T ∈ Ioc 0 (min 1 (1 / (2 * net.driftLipschitzConst))) ∧
      (∃ K ≥ 0, ‖net.stateSol 0 T x₀ - x₁‖ ≤ K * T ^ 3) ∧
      (∃ K ≥ 0, ‖net.stateSol 0 T x₀ - x₁‖ ≤ K * T ^ 3) ∧
      IsUnit (net.forwardSynthOp T (net.flow T x₀)) ∧
      IsUnit (net.backwardSynthOp T x₁) := by
  intro net T x₀ x₁
  have hT0 : 0 < T := by norm_num
  have hΛpos := net.driftLipschitzConst_pos
  have hT_le : T ≤ min 1 (1 / (2 * net.driftLipschitzConst)) := by
    refine le_min (by norm_num) ?_; rw [le_div_iff₀ (by positivity)]
    dsimp only [T]; linarith [coupledTanhNetwork_driftLipschitzConst_le]
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [x₀] at this
  have hx₁ : x₁ ≠ 0 := fun h ↦ hx₀ (by
    have := congrArg (net.invFlow T) h
    simpa [x₁, HopfieldNetwork.invFlow_def, net.flow_zero_point] using this)
  obtain ⟨Kf, hKf0, hKf⟩ :=
    net.norm_stateSol_sub_target_le_of_forwardExplicitRhs (norm_nonneg x₀) zero_le_one
  obtain ⟨Kb, hKb0, hKb⟩ :=
    net.norm_stateSol_sub_target_le_of_backwardExplicitRhs (norm_nonneg x₀) zero_le_one
  have hsf := coupledTanhNetwork_spectralNonResonance (net.flow T x₀) hT0
  have hsb := coupledTanhNetwork_spectralNonResonance (net.invFlow T x₁) hT0
  refine ⟨hx₀, hx₁, ⟨hT0, hT_le⟩,
    ⟨Kf, hKf0, hKf ⟨hT0, hT_le⟩ le_rfl (by simp [x₁, hT0.le]) hsf
      (by simp [HopfieldNetwork.forwardExplicitRhs_def, x₁])⟩,
    ⟨Kb, hKb0, hKb ⟨hT0, hT_le⟩ le_rfl (by simp [x₁, hT0.le]) hsb
      (by simp [HopfieldNetwork.backwardExplicitRhs_def, x₁])⟩,
    net.isUnit_forwardSynthOp hT0.ne' hsf, net.isUnit_backwardSynthOp hT0.ne' x₁ hsb⟩

/-- Parametric 1-neuron, 1-input `Real.tanh` Hopfield network with `decay = ![1]`, `W = [[w]]`,
`B = 1`, and `act = Real.tanh`. -/
noncomputable def tanhScalarNetwork (w : ℝ) : HopfieldNetwork 1 1 where
  decay := ![1]; W := Matrix.of fun _ _ ↦ w; B := 1; act := fun _ s ↦ Real.tanh s
  decayPos := fun i ↦ by fin_cases i; norm_num
  actContDiff := fun _ ↦ contDiff_tanh; actZero := fun _ ↦ Real.tanh_zero
  actDerivBound := fun _ ↦ abs_deriv_tanh_le_one
  actDerivNormOne := fun _ ↦ sSup_abs_deriv_tanh_eq_one
  actSecondDerivBdd := fun _ ↦ actSecondDerivBdd_tanh; kLeD := le_rfl

theorem tanhScalarNetwork_def (w : ℝ) :
    (tanhScalarNetwork w).decay = ![1] ∧ (tanhScalarNetwork w).W = Matrix.of (fun _ _ ↦ w) ∧
      (tanhScalarNetwork w).B = 1 ∧
      (tanhScalarNetwork w).act = fun _ s ↦ Real.tanh s := ⟨rfl, rfl, rfl, rfl⟩

@[simp] theorem tanhScalarNetwork_decay (w : ℝ) : (tanhScalarNetwork w).decay = ![1] := by rfl
@[simp] theorem tanhScalarNetwork_W (w : ℝ) (i j : Fin 1) :
    (tanhScalarNetwork w).W i j = w := by rfl
@[simp] theorem tanhScalarNetwork_B (w : ℝ) : (tanhScalarNetwork w).B = 1 := by rfl
@[simp] theorem tanhScalarNetwork_act (w : ℝ) (i : Fin 1) (s : ℝ) :
    (tanhScalarNetwork w).act i s = Real.tanh s := by rfl

end TanhHopfieldWitnesses

section ScalarClmAndOdeHelpers

private abbrev Vec1 := EuclideanSpace ℝ (Fin 1)
private abbrev Op1 := Vec1 →L[ℝ] Vec1

private lemma vec1_ext {x y : Vec1} (h : x 0 = y 0) : x = y := by
  ext i; obtain rfl : i = 0 := Fin.eq_zero i; exact h

private lemma exp_smul_id_fin1 (c : ℝ) :
    NormedSpace.exp (c • ContinuousLinearMap.id ℝ Vec1) =
      Real.exp c • ContinuousLinearMap.id ℝ Vec1 := by
  let +nondep : NormedAlgebra ℚ Op1 := .restrictScalars ℚ ℝ _
  have hmap := NormedSpace.map_exp (algebraMap ℝ Op1) (continuous_algebraMap ℝ Op1) c
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    ContinuousLinearMap.one_def, ← Real.exp_eq_exp_ℝ] at hmap
  exact hmap.symm

private lemma ringInverse_smul_id_fin1 {c : ℝ} (hc : c ≠ 0) :
    Ring.inverse (c • ContinuousLinearMap.id ℝ Vec1) =
      c⁻¹ • ContinuousLinearMap.id ℝ Vec1 :=
  Ring.inverse_unit
    { val := c • ContinuousLinearMap.id ℝ Vec1
      inv := c⁻¹ • ContinuousLinearMap.id ℝ Vec1
      val_inv := by ext v i; simp [hc]
      inv_val := by ext v i; simp [hc] }

private lemma norm_smul_id_fin1 (c : ℝ) :
    ‖c • ContinuousLinearMap.id ℝ Vec1‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]

private lemma inputOp_tanhScalar_eq (w : ℝ) (u : Vec1) :
    inputOp (tanhScalarNetwork w).B u = u := by apply vec1_ext; simp

private lemma tanhScalar_drift_apply (w : ℝ) (x : Vec1) :
    ((tanhScalarNetwork w).drift x) 0 = -(x 0) + w * Real.tanh (x 0) := by
  simp [HopfieldNetwork.drift_def, Matrix.mulVec, dotProduct]

private lemma tanhScalar_fderiv_drift (w : ℝ) (y : Vec1) :
    fderiv ℝ (tanhScalarNetwork w).drift y =
      (-1 + w * (Real.cosh (y 0) ^ 2)⁻¹) • ContinuousLinearMap.id ℝ Vec1 := by
  rw [(tanhScalarNetwork w).fderiv_drift y]; refine ContinuousLinearMap.ext fun v ↦ vec1_ext ?_
  simp only [HopfieldNetwork.driftDeriv_apply, PiLp.add_apply, PiLp.neg_apply,
    Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_one, HopfieldNetwork.decayMatrix_apply,
    ↓reduceIte, tanhScalarNetwork_decay, Matrix.cons_val_zero, tanhScalarNetwork_W,
    HopfieldNetwork.actDerivDiag_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
    smul_eq_mul]
  rw [show (tanhScalarNetwork w).act 0 = Real.tanh from funext (tanhScalarNetwork_act w 0),
    deriv_tanh_eq]; ring

private lemma tanhScalar_half_driftLipschitzConst_le :
    (tanhScalarNetwork (1 / 2)).driftLipschitzConst ≤ 2 := by
  let net := tanhScalarNetwork (1 / 2); rw [HopfieldNetwork.driftLipschitzConst_def]
  have hmax : net.lambdaMaxD = 1 := by
    rw [HopfieldNetwork.lambdaMaxD_def, tanhScalarNetwork_decay]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i; norm_num)
      (Finset.le_sup' (![1] : Fin 1 → ℝ) (Finset.mem_univ 0))
  have hW : ‖net.W‖ ≤ 1 / 2 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
      abs_abs, Matrix.toEuclideanCLM_apply_apply, net, tanhScalarNetwork_W]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

private lemma div_one_sub_exp_neg_eq_inv {z : ℝ} (hz0 : z ≠ 0) (hz1 : |z| ≤ 1 / 2) :
    z / (1 - Real.exp (-z)) = (oneSubExpNegDivSelf ℝ z)⁻¹ := by
  have hg_ne : oneSubExpNegDivSelf ℝ z ≠ 0 :=
    (isUnit_oneSubExpNegDivSelf_of_norm_le_half (by simpa [Real.norm_eq_abs] using hz1)).ne_zero
  have hm : z * oneSubExpNegDivSelf ℝ z = 1 - Real.exp (-z) := by
    simpa only [Real.exp_eq_exp_ℝ] using mul_oneSubExpNegDivSelf (𝕂 := ℝ) z
  have h1ne : 1 - Real.exp (-z) ≠ 0 := by rw [← hm]; exact mul_ne_zero hz0 hg_ne
  rw [div_eq_iff h1ne, ← hm]; field_simp [hg_ne]

private lemma inv_oneSubExpNegDivSelf_sub_one_add_half_le {z : ℝ} (hz1 : |z| ≤ 1 / 2) :
    |(oneSubExpNegDivSelf ℝ z)⁻¹ - (1 + z / 2)| ≤ 8 * z ^ 2 := by
  let g := oneSubExpNegDivSelf ℝ z
  have hz_norm : ‖z‖ ≤ 1 / 2 := by simpa [Real.norm_eq_abs] using hz1
  have hg_sub : |g - 1| ≤ |z| := by
    simpa [Real.norm_eq_abs] using norm_oneSubExpNegDivSelf_sub_one_le hz_norm
  have hg_pos : (1 / 2 : ℝ) ≤ g := by linarith [(abs_le.mp (hg_sub.trans hz1)).1]
  have hr : |g - (1 - z / 2)| ≤ z ^ 2 * Real.exp 1 := by
    simpa [g, Real.norm_eq_abs, smul_eq_mul, mul_comm, div_eq_mul_inv] using
      norm_oneSubExpNegDivSelf_sub_one_add_half_le (hz_norm.trans (by norm_num))
  let r := g - (1 - z / 2)
  have hid : g⁻¹ - (1 + z / 2) = (z ^ 2 / 4 - (1 + z / 2) * r) / g := by
    have hr_eq : g = 1 - z / 2 + r := by simp [r]
    field_simp [show (0 : ℝ) < g by linarith]; rw [hr_eq]; ring
  rw [hid, abs_div, abs_of_pos (by linarith : 0 < g)]
  have h1z : |1 + z / 2| ≤ 5 / 4 := by
    rw [abs_le]; have := abs_le.mp hz1; constructor <;> linarith
  have hexp : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  have hnum : |z ^ 2 / 4 - (1 + z / 2) * r| ≤ 4 * z ^ 2 :=
    calc |z ^ 2 / 4 - (1 + z / 2) * r|
        ≤ |z ^ 2 / 4| + |(1 + z / 2) * r| := abs_sub _ _
      _ = z ^ 2 / 4 + |1 + z / 2| * |r| := by rw [abs_of_nonneg (by positivity), abs_mul]
      _ ≤ z ^ 2 / 4 + (5 / 4) * (z ^ 2 * 2.8) := by gcongr; exact hr.trans (by gcongr)
      _ ≤ 4 * z ^ 2 := by nlinarith [sq_nonneg z]
  exact (div_le_div_of_nonneg_right hnum (by linarith)).trans (by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg z])

private lemma abs_tanh_le_one (s : ℝ) : |Real.tanh s| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos s)]
  refine (div_le_one (Real.cosh_pos s)).mpr ((sq_lt_sq₀ (abs_nonneg _) (Real.cosh_pos s).le).mp
    (by rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq s])).le

private lemma abs_tanh_sub_tanh_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (C := 1)
    (fun z _ ↦ (contDiff_tanh.differentiable (by norm_num)) z)
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using abs_deriv_tanh_le_one z)
    convex_univ (mem_univ b) (mem_univ a)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at hmv; exact hmv

private lemma integral_tanh_mul_div {T L : ℝ} (hT : T ≠ 0) (hL : L ≠ 0) :
    ∫ s in (0 : ℝ)..T, Real.tanh (L * s / T) = (T / L) * Real.log (Real.cosh L) := by
  let F : ℝ → ℝ := fun s ↦ (T / L) * Real.log (Real.cosh (L * s / T))
  have hF : ∀ s, HasDerivAt F (Real.tanh (L * s / T)) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ L * r / T) (L / T) s :=
      (((hasDerivAt_id s).const_mul L).div_const T).congr_deriv (by simp)
    have hc := (Real.hasDerivAt_cosh (L * s / T)).comp s hlin
    refine ((hc.log (by simpa using (Real.cosh_pos (L * s / T)).ne')).const_mul
      (T / L)).congr_deriv ?_
    simp only [Function.comp_apply, Real.tanh_eq_sinh_div_cosh]; field_simp [hT, hL]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
    (((contDiff_tanh.continuous).comp (by fun_prop)).intervalIntegrable 0 T)]
  dsimp only [F]; simp [hT]

private lemma not_isBigO_sq_of_linear_term {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {c : ℝ} (hc : c ≠ 0)
    (hf : ∃ C ≥ 0, ∀ᶠ T in 𝓝[>] 0, |c| * T - C * T ^ 2 ≤ ‖f T‖) :
    ¬ (f =O[𝓝[>] 0] (fun T ↦ T ^ 2)) := by
  intro hbig; obtain ⟨K, hK⟩ := hbig.bound; obtain ⟨C, _, hC⟩ := hf
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  let δ : ℝ := |c| / (2 * (C + |K| + 1))
  obtain ⟨T, hT_mem, hT_le⟩ := ((eventually_and.mpr ⟨hC, hK⟩).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (by positivity : 0 < δ)))).exists
  have h2 := hT_mem.2; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg T)] at h2
  have hlin : |c| * T ≤ (C + |K| + 1) * T ^ 2 := by nlinarith [hT_mem.1, le_abs_self K, sq_nonneg T]
  have hdiv : |c| ≤ (C + |K| + 1) * T := by nlinarith [hT_le.1]
  have hlt : (C + |K| + 1) * T < |c| / 2 := by
    have h0 := mul_lt_mul_of_pos_left hT_le.2 (by positivity : 0 < C + |K| + 1)
    dsimp only [δ] at h0; have hne : C + |K| + 1 ≠ 0 := by positivity
    calc (C + |K| + 1) * T < (C + |K| + 1) * (|c| / (2 * (C + |K| + 1))) := h0
      _ = |c| / 2 := by field_simp [hne]
  linarith

private lemma tanhScalar_half_stateSol_endpoint_approx
    {T w L a M : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1 / 2) (hL0 : 0 < L) (hL2 : L ≤ 2)
    (ha : |a| ≤ 2) (hw : |T * w - (L + a * T)| ≤ M * T ^ 2) (hMT : M * T ≤ 1) :
    let net := tanhScalarNetwork (1 / 2)
    let u : Vec1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ w)
    |(net.stateSol u T 0) 0 - L -
        T * (a - L / 2 + (1 / (2 * L)) * Real.log (Real.cosh L))| ≤
      (M + 33) * T ^ 2 := by
  intro net u; let y : ℝ → ℝ := fun s ↦ (net.stateSol u s 0) 0
  have hy0 : y 0 = 0 := by simp [y]
  have hy_deriv : ∀ s : ℝ, HasDerivAt y (-y s + (1 / 2 : ℝ) * Real.tanh (y s) + w) s := fun s ↦ by
    refine ((PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt s
      (net.hasDerivAt_stateSol u 0 s)).congr_deriv ?_
    change ((net.drift (net.stateSol u s 0)) + inputOp net.B u) 0 = _
    rw [PiLp.add_apply, tanhScalar_drift_apply, inputOp_tanhScalar_eq]
  have hy_cont : Continuous y :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (net.continuous_stateSol u 0)
  have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hw) (sq_pos_of_pos hT0)
  have hTw_bd : T * |w| ≤ 4 := by
    have ha_le := abs_le.mp ha; have hw_le := abs_le.mp hw
    have hTw_abs : |T * w| ≤ L + |a| * T + M * T ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [le_abs_self a, neg_le_abs a]
    rw [abs_mul, abs_of_pos hT0] at hTw_abs; nlinarith [mul_le_mul_of_nonneg_right hMT hT0.le]
  have hy_bd : ∀ s ∈ Icc 0 T, |y s| ≤ 9 := fun s hs ↦ by
    let g : ℝ → ℝ := fun r ↦ Real.exp r * y r
    have hg : ∀ r : ℝ, HasDerivAt g (Real.exp r * ((1 / 2 : ℝ) * Real.tanh (y r) + w)) r :=
      fun r ↦ ((Real.hasDerivAt_exp r).mul (hy_deriv r)).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hg r)
      ((Real.continuous_exp.mul ((continuous_const.mul
        (contDiff_tanh.continuous.comp hy_cont)).add continuous_const)).intervalIntegrable 0 s)
    simp only [g, hy0, mul_zero, sub_zero] at hftc
    have hbd_r : ∀ r ∈ uIoc 0 s,
        ‖Real.exp r * ((1 / 2 : ℝ) * Real.tanh (y r) + w)‖ ≤ 2 * (1 / 2 + |w|) := fun r hr ↦ by
      rw [uIoc_of_le hs.1] at hr
      have hexp : Real.exp r ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
        exact (Real.exp_le_exp.mpr (hr.2.trans (hs.2.trans hT1))).trans
          ((sq_lt_sq₀ (Real.exp_nonneg _) (by norm_num)).mp hsq).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos r)]
      refine mul_le_mul hexp ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by norm_num)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [abs_tanh_le_one (y r)]
    have hgs := (intervalIntegral.norm_integral_le_of_norm_le_const hbd_r).trans_eq
      (by rw [sub_zero, abs_of_nonneg hs.1])
    rw [hftc, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos s)] at hgs
    calc |y s| ≤ Real.exp s * |y s| := le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp hs.1)
      _ ≤ 2 * (1 / 2 + |w|) * s := hgs
      _ ≤ 2 * (1 / 2 + |w|) * T := mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ = T + 2 * (T * |w|) := by ring
      _ ≤ 9 := by linarith
  have hdrift_cont : Continuous fun r ↦ -y r + (1 / 2 : ℝ) * Real.tanh (y r) :=
    hy_cont.neg.add (continuous_const.mul (contDiff_tanh.continuous.comp hy_cont))
  have hy_int : ∀ s : ℝ, y s - s * w =
      ∫ r in (0 : ℝ)..s, (-y r + (1 / 2 : ℝ) * Real.tanh (y r)) := fun s ↦ by
    have hd : ∀ r, HasDerivAt (fun t ↦ y t - t * w) (-y r + (1 / 2 : ℝ) * Real.tanh (y r)) r :=
      fun r ↦ ((hy_deriv r).sub ((hasDerivAt_id r).mul_const w)).congr_deriv (by simp)
    simpa [hy0] using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
      (hdrift_cont.intervalIntegrable 0 s)).symm
  have hy_unif : ∀ s ∈ Icc 0 T, |y s - L * s / T| ≤ 14 * T := fun s hs ↦ by
    have h1 : |y s - s * w| ≤ (19 / 2) * T := by
      rw [hy_int s, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 19 / 2) fun r hr ↦
        ?_).trans ?_
      · rw [uIoc_of_le hs.1] at hr; rw [Real.norm_eq_abs]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [hy_bd r ⟨hr.1.le, hr.2.trans hs.2⟩, abs_tanh_le_one (y r)]
      · rw [sub_zero, abs_of_nonneg hs.1]; exact mul_le_mul_of_nonneg_left hs.2 (by norm_num)
    have h2 : |s * w - L * s / T| ≤ 3 * T := by
      rw [show s * w - L * s / T = (s / T) * (T * w - L) by field_simp [hT0.ne'],
        abs_mul, abs_div, abs_of_nonneg hs.1, abs_of_pos hT0]
      have hTwL : |T * w - L| ≤ 3 * T :=
        calc |T * w - L| = |(T * w - (L + a * T)) + a * T| := by ring_nf
          _ ≤ |T * w - (L + a * T)| + |a * T| := abs_add_le _ _
          _ ≤ (M * T + |a|) * T := by rw [abs_mul, abs_of_pos hT0]; nlinarith [hw]
          _ ≤ 3 * T := by nlinarith [hMT, ha]
      calc (s / T) * |T * w - L| ≤ 1 * (3 * T) :=
            mul_le_mul ((div_le_one hT0).mpr hs.2) hTwL (abs_nonneg _) zero_le_one
        _ = 3 * T := one_mul _
    calc |y s - L * s / T| = |(y s - s * w) + (s * w - L * s / T)| := by ring_nf
      _ ≤ |y s - s * w| + |s * w - L * s / T| := abs_add_le _ _
      _ ≤ 14 * T := by linarith
  have hi_lin : ∫ s in (0 : ℝ)..T, (L * s / T) = (L / 2) * T := by
    rw [show (fun s : ℝ ↦ L * s / T) = fun s ↦ (L / T) * s by ext s; ring,
      intervalIntegral.integral_const_mul, integral_id]; field_simp [hT0.ne']; ring
  have hi_tanh : ∫ s in (0 : ℝ)..T, ((1 / 2 : ℝ) * Real.tanh (L * s / T)) =
      T * ((1 / (2 * L)) * Real.log (Real.cosh L)) := by
    rw [intervalIntegral.integral_const_mul, integral_tanh_mul_div hT0.ne' hL0.ne']
    field_simp [hL0.ne']
  have hI_err : |(∫ s in (0 : ℝ)..T, (-y s + (1 / 2 : ℝ) * Real.tanh (y s))) -
      (-(L / 2) * T + T * ((1 / (2 * L)) * Real.log (Real.cosh L)))| ≤ 21 * T ^ 2 := by
    let f₂ : ℝ → ℝ := fun s ↦ -(L * s / T) + (1 / 2 : ℝ) * Real.tanh (L * s / T)
    have hf₂_cont : Continuous f₂ :=
      (by fun_prop : Continuous fun s : ℝ ↦ -(L * s / T)).add
        (continuous_const.mul (contDiff_tanh.continuous.comp (by fun_prop)))
    have hneg_int : IntervalIntegrable (fun s : ℝ ↦ -(L * s / T)) volume 0 T :=
      (by fun_prop : Continuous fun s : ℝ ↦ -(L * s / T)).intervalIntegrable 0 T
    have hth_int : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.tanh (L * s / T))
        volume 0 T :=
      (continuous_const.mul (contDiff_tanh.continuous.comp
        (by fun_prop : Continuous fun s : ℝ ↦ L * s / T))).intervalIntegrable 0 T
    have hf₂_int : ∫ s in (0 : ℝ)..T, f₂ s =
        -(L / 2) * T + T * ((1 / (2 * L)) * Real.log (Real.cosh L)) := by
      change ∫ s in (0 : ℝ)..T, (-(L * s / T) + (1 / 2 : ℝ) * Real.tanh (L * s / T)) = _
      rw [intervalIntegral.integral_add hneg_int hth_int, intervalIntegral.integral_neg,
        hi_lin, hi_tanh]; ring
    rw [← hf₂_int, ← intervalIntegral.integral_sub
      (hdrift_cont.intervalIntegrable 0 T) (hf₂_cont.intervalIntegrable 0 T)]
    have hint : ‖∫ s in (0 : ℝ)..T, ((-y s + (1 / 2 : ℝ) * Real.tanh (y s)) - f₂ s)‖ ≤
        (21 * T) * |T - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le hT0.le] at hs
      rw [Real.norm_eq_abs, show (-y s + (1 / 2 : ℝ) * Real.tanh (y s)) - f₂ s =
        -(y s - L * s / T) + (1 / 2 : ℝ) * (Real.tanh (y s) - Real.tanh (L * s / T)) by
        dsimp only [f₂]; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [hy_unif s ⟨hs.1.le, hs.2⟩, abs_tanh_sub_tanh_le (y s) (L * s / T)]
    rw [sub_zero, abs_of_pos hT0] at hint; rw [← Real.norm_eq_abs]; exact hint.trans_eq (by ring)
  have hsplit : y T - L - T * (a - L / 2 + (1 / (2 * L)) * Real.log (Real.cosh L)) =
      (T * w - (L + a * T)) + ((∫ s in (0 : ℝ)..T, (-y s + (1 / 2 : ℝ) * Real.tanh (y s))) -
        (-(L / 2) * T + T * ((1 / (2 * L)) * Real.log (Real.cosh L)))) := by
    have hT_eq := hy_int T; linarith
  rw [hsplit]; exact (abs_add_le _ _).trans (by nlinarith [hw, hI_err, sq_nonneg T])

end ScalarClmAndOdeHelpers

section Erratum1Counterexample

/-- Exact evaluation `fderiv ℝ (net.flow T) 0 = exp (-T / 2) • id` on
`tanhScalarNetwork (1 / 2)`. -/
theorem tanhScalar_half_fderiv_flow_zero (T : ℝ) :
    fderiv ℝ ((tanhScalarNetwork (1 / 2)).flow T) 0 =
      Real.exp (-T / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  let net := tanhScalarNetwork (1 / 2)
  let g : ℝ → Op1 := fun s ↦ Real.exp (s / 2) • fderiv ℝ (net.flow s) 0
  have hDN0 : fderiv ℝ net.drift 0 = -(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Vec1 := by
    rw [tanhScalar_fderiv_drift]; norm_num
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (r / 2)) ((1 / 2 : ℝ) * Real.exp (s / 2)) s :=
      (((hasDerivAt_id s).div_const 2).exp).congr_deriv (by simp; ring)
    have h2 : HasDerivAt (fun r : ℝ ↦ fderiv ℝ (net.flow r) 0)
        ((-(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Vec1).comp (fderiv ℝ (net.flow s) 0)) s := by
      simpa [net.flow_zero_point, hDN0] using net.hasDerivAt_fderiv_flow 0 s
    refine (h1.smul h2).congr_deriv ?_
    ext v i; simp [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]; ring
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) T 0
  simp only [g, zero_div, Real.exp_zero, one_smul, net.fderiv_flow_zero] at hconst
  have hsmul := congrArg (Real.exp (-T / 2) • ·) hconst
  rwa [smul_smul, ← Real.exp_add, show -T / 2 + T / 2 = 0 by ring, Real.exp_zero, one_smul]
    at hsmul

/-- Exact evaluation `forwardVarphi 0 T 0 = 0` on `tanhScalarNetwork (1 / 2)`. -/
theorem tanhScalar_half_forwardVarphi_zero (T : ℝ) :
    (tanhScalarNetwork (1 / 2)).forwardVarphi 0 T 0 = 0 := by
  let net := tanhScalarNetwork (1 / 2)
  have hK : net.forwardKappa 0 T 0 = 0 := by
    rw [HopfieldNetwork.forwardKappa_def, HopfieldNetwork.forwardKappaOn_def]; simp [map_zero]
  have hE : net.forwardEta 0 T 0 = 0 := by
    rw [HopfieldNetwork.forwardEta_def, HopfieldNetwork.forwardEtaOn_def]
    have hz : ∀ t : ℝ, net.drift (net.stateSol 0 t 0) + inputOp net.B 0 = 0 := fun t ↦ by
      simp [net.flow_zero_point]
    simp_rw [hz, map_zero, ContinuousLinearMap.comp_zero, smul_zero,
      intervalIntegral.integral_zero]
    simp
  rw [HopfieldNetwork.forwardVarphi_def, hK, hE, add_zero]

/-- Erratum 1 counterexample (`pro:control synthesis in small time 1`, L513): on `net :=
tanhScalarNetwork (1 / 2)` at `x₀ = 0`, `u = 0`,
using the paper's negative exponent `-(T • DN(φ_T(x₀)))` fails to match `Id - A_T(x₀) φ_u(T)`
at order `O(T²)`. -/
theorem erratum1_prop513_disproof :
    let net := tanhScalarNetwork (1 / 2)
    ¬ ((fun T ↦ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) -
          (net.forwardSynthOp T (net.flow T 0)).comp (net.forwardVarphi 0 T 0)) -
        (Ring.inverse (fderiv ℝ (net.flow T) 0)).comp
          (NormedSpace.exp (-(T • fderiv ℝ net.drift (net.flow T 0))))) =O[𝓝[>] 0]
      (fun T ↦ T ^ 2)) := by
  intro net
  have hDN0 : fderiv ℝ net.drift 0 = -(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Vec1 := by
    rw [tanhScalar_fderiv_drift]; norm_num
  refine not_isBigO_sq_of_linear_term (c := 1) one_ne_zero ⟨0, le_rfl, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  have hdiff : (ContinuousLinearMap.id ℝ Vec1 -
        (net.forwardSynthOp T (net.flow T 0)).comp (net.forwardVarphi 0 T 0)) -
      (Ring.inverse (fderiv ℝ (net.flow T) 0)).comp
        (NormedSpace.exp (-(T • fderiv ℝ net.drift (net.flow T 0)))) =
      (1 - Real.exp T) • ContinuousLinearMap.id ℝ Vec1 := by
    rw [net.flow_zero_point, tanhScalar_half_forwardVarphi_zero, ContinuousLinearMap.comp_zero,
      sub_zero, tanhScalar_half_fderiv_flow_zero,
      ringInverse_smul_id_fin1 (Real.exp_pos _).ne', hDN0, smul_smul, mul_neg, neg_smul, neg_neg,
      exp_smul_id_fin1, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.id_comp, ← Real.exp_neg, neg_div, neg_neg, smul_smul, ← Real.exp_add,
      show T / 2 + T * (1 / 2) = T by ring,
      show ContinuousLinearMap.id ℝ Vec1 - Real.exp T • ContinuousLinearMap.id ℝ Vec1 =
        (1 - Real.exp T) • ContinuousLinearMap.id ℝ Vec1 by rw [sub_smul, one_smul]]
  rw [hdiff, norm_smul_id_fin1, abs_one, one_mul, zero_mul, sub_zero, abs_sub_comm,
    abs_of_nonneg (by linarith [Real.add_one_le_exp T])]
  linarith [Real.add_one_le_exp T]

/-- Positive repaired check for Erratum 1 (`pro:control synthesis in small time 1`, L513): with
`+T • DN(φ_T(x₀))`, the difference is identically `0`
(hence `O(T²)`). -/
theorem erratum1_prop513_repaired :
    let net := tanhScalarNetwork (1 / 2)
    (fun T ↦ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) -
          (net.forwardSynthOp T (net.flow T 0)).comp (net.forwardVarphi 0 T 0)) -
        (Ring.inverse (fderiv ℝ (net.flow T) 0)).comp
          (NormedSpace.exp (T • fderiv ℝ net.drift (net.flow T 0)))) =O[𝓝[>] 0]
      (fun T ↦ T ^ 2) := by
  intro net
  have hDN0 : fderiv ℝ net.drift 0 = -(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Vec1 := by
    rw [tanhScalar_fderiv_drift]; norm_num
  have hzero : ∀ T : ℝ, (ContinuousLinearMap.id ℝ Vec1 -
        (net.forwardSynthOp T (net.flow T 0)).comp (net.forwardVarphi 0 T 0)) -
      (Ring.inverse (fderiv ℝ (net.flow T) 0)).comp
        (NormedSpace.exp (T • fderiv ℝ net.drift (net.flow T 0))) = 0 := fun T ↦ by
    rw [net.flow_zero_point, tanhScalar_half_forwardVarphi_zero, ContinuousLinearMap.comp_zero,
      sub_zero, tanhScalar_half_fderiv_flow_zero,
      ringInverse_smul_id_fin1 (Real.exp_pos _).ne', hDN0, smul_smul, exp_smul_id_fin1,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp,
      ← Real.exp_neg, smul_smul, ← Real.exp_add,
      show -(-T / 2) + T * -(1 / 2 : ℝ) = 0 by ring, Real.exp_zero, one_smul, sub_self]
  simp_rw [hzero]
  exact Asymptotics.isBigO_zero _ _

end Erratum1Counterexample

section Erratum2Counterexamples

/-- Explicit forward synthesis constant control `ũ(T)` on `tanhScalarNetwork (1 / 2)` for
`x₀ = 0` and `x₁ = (1)`. -/
noncomputable def erratum2ForwardControl (T : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦
    ((tanhScalarNetwork (1 / 2)).forwardExplicitRhs T 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ 1)) 0

theorem erratum2ForwardControl_def (T : ℝ) :
    erratum2ForwardControl T = WithLp.toLp 2 fun _ : Fin 1 ↦
      ((tanhScalarNetwork (1 / 2)).forwardExplicitRhs T 0
        (WithLp.toLp 2 fun _ : Fin 1 ↦ 1)) 0 := by rfl

@[simp] theorem erratum2ForwardControl_apply (T : ℝ) (i : Fin 1) :
    erratum2ForwardControl T i =
      ((tanhScalarNetwork (1 / 2)).forwardExplicitRhs T 0
        (WithLp.toLp 2 fun _ : Fin 1 ↦ 1)) 0 := by rfl

private lemma erratum2ForwardControl_eq {T : ℝ} (hT : T ≠ 0) :
    erratum2ForwardControl T 0 = (1 / 2 : ℝ) / (1 - Real.exp (-T / 2)) := by
  let net := tanhScalarNetwork (1 / 2)
  have hDN0 : fderiv ℝ net.drift 0 = -(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Vec1 := by
    rw [tanhScalar_fderiv_drift]; norm_num
  have hne1 : Real.exp (-T / 2) - 1 ≠ 0 := by
    intro h
    have heq : -T / 2 = 0 := Real.exp_injective (by linarith [Real.exp_zero])
    exact hT (by linarith)
  rw [erratum2ForwardControl_apply, HopfieldNetwork.forwardExplicitRhs_def, net.flow_zero_point,
    sub_zero, hDN0, smul_smul, show T * -(1 / 2 : ℝ) = -T / 2 by ring, exp_smul_id_fin1,
    show Real.exp (-T / 2) • ContinuousLinearMap.id ℝ Vec1 - 1 =
      (Real.exp (-T / 2) - 1) • ContinuousLinearMap.id ℝ Vec1 by
      rw [sub_smul, one_smul, ContinuousLinearMap.one_def],
    ringInverse_smul_id_fin1 hne1]
  simp only [Fin.isValue, one_div, neg_smul, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.comp_smulₛₗ, map_inv₀, RingHom.id_apply, ContinuousLinearMap.comp_id,
    neg_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul, mul_one]
  rw [show (Real.exp (-T / 2) - 1) = -(1 - Real.exp (-T / 2)) by ring, inv_neg, mul_neg,
    neg_neg, ← div_eq_mul_inv]

private lemma erratum2ForwardControl_mul_approx {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1 / 2) :
    |T * erratum2ForwardControl T 0 - (1 + (1 / 4 : ℝ) * T)| ≤ 2 * T ^ 2 := by
  rw [erratum2ForwardControl_eq hT0.ne']
  let z : ℝ := T / 2
  have hz0 : z ≠ 0 := by positivity
  have hz1 : |z| ≤ 1 / 2 := by rw [abs_of_pos (by positivity)]; dsimp only [z]; linarith
  have hdiv : T * ((1 / 2 : ℝ) / (1 - Real.exp (-T / 2))) = z / (1 - Real.exp (-z)) := by
    dsimp only [z]; rw [neg_div]; ring
  rw [hdiv, div_one_sub_exp_neg_eq_inv hz0 hz1,
    show (1 + (1 / 4 : ℝ) * T) = 1 + z / 2 by dsimp only [z]; ring]
  exact (inv_oneSubExpNegDivSelf_sub_one_add_half_le hz1).trans (by
    dsimp only [z]; nlinarith [sq_nonneg T])

/-- Strict bound `Real.cosh 1 < Real.exp (1 / 2)` from `Real.exp_one_gt_d9` and
`Real.exp_one_lt_d9`. -/
theorem real_cosh_one_lt_exp_half : Real.cosh 1 < Real.exp (1 / 2 : ℝ) := by
  have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < 2.719 := by linarith [Real.exp_one_lt_d9]
  have hinv : Real.exp (-1 : ℝ) < 0.368 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have hcosh : Real.cosh 1 < 1.544 := by rw [Real.cosh_eq]; linarith
  have hhalf : (1.64 : ℝ) < Real.exp (1 / 2 : ℝ) := by
    refine (sq_lt_sq₀ (by norm_num) (Real.exp_nonneg _)).mp ?_
    rw [← Real.exp_nat_mul]; norm_num; linarith
  linarith

private lemma erratum2_coeff_neg : (Real.log (Real.cosh 1) - 1 / 2) / 2 < 0 := by
  have hlog := Real.log_lt_log (Real.cosh_pos 1) real_cosh_one_lt_exp_half
  rw [Real.log_exp] at hlog; linarith

/-- Erratum 2 counterexample (`\label{thm:endpoint error of the forward nominal-state synthesis
control}`, L542): on
`tanhScalarNetwork (1 / 2)` with fixed `x₀ = 0`, `x₁ = (1)`, the explicit forward constant control
fails at order `O(T)`. -/
theorem erratum2_forwardExplicit_endpoint_disproof :
    let net := tanhScalarNetwork (1 / 2)
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ 1
    ¬ ((fun T ↦ net.stateSol (erratum2ForwardControl T) T 0 - x₁) =O[𝓝[>] 0]
      (fun T ↦ T ^ 2)) := by
  intro net x₁
  let c : ℝ := (Real.log (Real.cosh 1) - 1 / 2) / 2
  refine not_isBigO_sq_of_linear_term (c := c) erratum2_coeff_neg.ne ⟨35, by norm_num, ?_⟩
  filter_upwards [eventually_mem_set.mpr (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))]
    with T hT
  have hap := tanhScalar_half_stateSol_endpoint_approx hT.1 hT.2 zero_lt_one (by norm_num)
    (a := 1 / 4) (by norm_num) (erratum2ForwardControl_mul_approx hT.1 hT.2) (by linarith [hT.2])
  rw [show (1 / 4 : ℝ) - 1 / 2 + (1 / (2 * 1)) * Real.log (Real.cosh 1) = c by
    dsimp only [c]; ring] at hap
  change |((net.stateSol (erratum2ForwardControl T) T 0) 0 - 1) - T * c| ≤ (2 + 33) * T ^ 2 at hap
  have hcoord : |(net.stateSol (erratum2ForwardControl T) T 0) 0 - 1| ≤
      ‖net.stateSol (erratum2ForwardControl T) T 0 - x₁‖ := by
    simpa [x₁, Real.norm_eq_abs] using
      PiLp.norm_apply_le (net.stateSol (erratum2ForwardControl T) T 0 - x₁) 0
  have hlow := (abs_sub_abs_le_abs_sub (T * c)
    ((net.stateSol (erratum2ForwardControl T) T 0) 0 - 1)).trans
    (by simpa only [abs_sub_comm] using hap)
  rw [abs_mul, abs_of_pos hT.1, mul_comm T |c|] at hlow
  linarith

/-- Erratum 2 counterexample (`\label{thm:forward explicit nominal-state synthesis step
function}`, L614): on
`tanhScalarNetwork (1 / 2)` with `T = 1`, `x₀ = 0`, `x₁ = (1)`, explicit step-function synthesis
fails at order `O(τ)`. -/
theorem erratum2_forwardStepExplicit_endpoint_disproof :
    let net := tanhScalarNetwork (1 / 2)
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ 1
    let u_step : ℝ → EuclideanSpace ℝ (Fin 1) := fun τ ↦
      WithLp.toLp 2 fun _ : Fin 1 ↦ (net.forwardStepExplicitRhs τ 1 0 x₁) 0
    ¬ ((fun τ ↦ net.stepStateSol τ 1 0 (u_step τ) 1 - x₁) =O[𝓝[>] 0] (fun τ ↦ τ ^ 2)) := by
  intro net x₁ u_step hbig
  refine erratum2_forwardExplicit_endpoint_disproof (hbig.congr' ?_ EventuallyEq.rfl)
  filter_upwards [eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)] with τ hτ
  have hu_eq : u_step τ = erratum2ForwardControl τ := by
    apply vec1_ext; dsimp only [u_step]
    rw [erratum2ForwardControl_apply,
      HopfieldNetwork.forwardStepExplicitRhs_eq_forwardExplicitRhs_flow, net.flow_zero_point]
  rw [hu_eq, net.stepStateSol_final hτ.1 hτ.2 0 (erratum2ForwardControl τ), net.flow_zero_point]

private lemma erratum2ForwardControl_plus_one_gt {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1 / 120) :
    let net := tanhScalarNetwork (1 / 2)
    let uPlus : Vec1 := WithLp.toLp 2 fun _ : Fin 1 ↦ erratum2ForwardControl T 0 + 1
    1 < (net.stateSol uPlus T 0) 0 := by
  intro net uPlus
  have hm := erratum2ForwardControl_mul_approx hT0 (hT1.trans (by norm_num))
  have hTw : |T * (erratum2ForwardControl T 0 + 1) - (1 + (5 / 4 : ℝ) * T)| ≤ 2 * T ^ 2 := by
    simpa only [show T * (erratum2ForwardControl T 0 + 1) - (1 + (5 / 4 : ℝ) * T) =
      T * erratum2ForwardControl T 0 - (1 + (1 / 4 : ℝ) * T) by ring] using hm
  have hap := tanhScalar_half_stateSol_endpoint_approx hT0 (hT1.trans (by norm_num))
    zero_lt_one (by norm_num) (a := 5 / 4) (by norm_num) hTw (by linarith [hT1])
  have hlog_nn : 0 ≤ Real.log (Real.cosh 1) := Real.log_nonneg (Real.one_le_cosh 1)
  have hlower := (abs_le.mp hap).1
  nlinarith

private lemma erratum2ForwardControl_lt {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1 / 2000) :
    let net := tanhScalarNetwork (1 / 2)
    (net.stateSol (erratum2ForwardControl T) T 0) 0 < 1 := by
  intro net
  have hap := tanhScalar_half_stateSol_endpoint_approx hT0 (hT1.trans (by norm_num))
    zero_lt_one (by norm_num) (a := 1 / 4) (by norm_num)
    (erratum2ForwardControl_mul_approx hT0 (hT1.trans (by norm_num))) (by linarith [hT1])
  have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < 2.719 := by linarith [Real.exp_one_lt_d9]
  have hinv : Real.exp (-1 : ℝ) < 0.368 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have hcosh : Real.cosh 1 < 1.544 := by rw [Real.cosh_eq]; linarith
  have hhalf : (1.544 : ℝ) < Real.exp (0.46 : ℝ) := by
    have h1 : Real.exp (0.46 : ℝ) ^ 25 = Real.exp 11.5 := by rw [← Real.exp_nat_mul]; norm_num
    have hlt : (1.544 : ℝ) ^ 25 < 2.718 ^ 11 := by norm_num
    have h11 : (2.718 : ℝ) ^ 11 < Real.exp 11 := by
      rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
    have hexp11 : (2.718 : ℝ) ^ 11 < Real.exp 11.5 :=
      h11.trans (Real.exp_lt_exp.mpr (by norm_num))
    have h25 : (1.544 : ℝ) ^ 25 < Real.exp (0.46 : ℝ) ^ 25 := by
      rw [h1]; linarith
    exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_nonneg _) (by norm_num : 25 ≠ 0)).mp h25
  have hlog2 : Real.log (Real.cosh 1) < 0.46 :=
    (Real.log_lt_log (Real.cosh_pos 1) (hcosh.trans hhalf)).trans_eq (Real.log_exp _)
  have hupper := (abs_le.mp hap).2
  have hu_eq : (WithLp.toLp 2 fun _ : Fin 1 ↦ erratum2ForwardControl T 0) =
      erratum2ForwardControl T := vec1_ext rfl
  rw [hu_eq] at hupper
  have hc_eq : (1 / 4 : ℝ) - 1 / 2 + (1 / (2 * 1)) * Real.log (Real.cosh 1) =
      (Real.log (Real.cosh 1) - 1 / 2) / 2 := by ring
  rw [hc_eq] at hupper
  have hgoal : (net.stateSol (erratum2ForwardControl T) T 0) 0 ≤ 1 - 0.02 * T + 35 * T ^ 2 := by
    nlinarith
  nlinarith

/-- Erratum 2 counterexample (`\label{thm:endpoint error of the forward nominal-state synthesis
control}`, L534): exact steering controls `u_exact T` exist
for all small `T > 0` by IVT between `ũ T` and `ũ T + 1`, yet
`B u_exact T - forwardExplicitRhs T 0 x₁` is NOT `O(T²)`. -/
theorem erratum2_forward_control_diff_disproof :
    let net := tanhScalarNetwork (1 / 2)
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ 1
    ∃ u_exact : ℝ → EuclideanSpace ℝ (Fin 1),
      (∀ᶠ T in 𝓝[>] 0, net.stateSol (u_exact T) T 0 = x₁) ∧
      ¬ ((fun T ↦ inputOp net.B (u_exact T) - net.forwardExplicitRhs T 0 x₁) =O[𝓝[>] 0]
        (fun T ↦ T ^ 2)) := by
  intro net x₁
  have hex : ∀ T ∈ Ioc (0 : ℝ) (1 / 2000),
      ∃ u : Vec1, net.stateSol u T 0 = x₁ := fun T hT ↦ by
    let F : ℝ → ℝ := fun r ↦ (net.stateSol (WithLp.toLp 2 fun _ : Fin 1 ↦ r) T 0) 0
    have hcont : Continuous F := by
      have hc1 : Continuous fun r : ℝ ↦
          inputOp net.B (WithLp.toLp 2 fun _ : Fin 1 ↦ r) :=
        (inputOp net.B).continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
          (continuous_pi fun _ ↦ continuous_id))
      exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (((net.lipschitzWith_stateSol_of_input T 0).continuous.comp hc1).congr fun r ↦
          net.flowOfConstInput_inputOp _ T 0)
    have hFu : F (erratum2ForwardControl T 0) =
        (net.stateSol (erratum2ForwardControl T) T 0) 0 :=
      congrArg (fun u ↦ (net.stateSol u T 0) 0) (vec1_ext rfl)
    have hlt1 : F (erratum2ForwardControl T 0) < 1 := by
      rw [hFu]; exact erratum2ForwardControl_lt hT.1 hT.2
    have hgt1 : 1 < F (erratum2ForwardControl T 0 + 1) := by
      simpa only [F] using erratum2ForwardControl_plus_one_gt hT.1 (hT.2.trans (by norm_num))
    obtain ⟨r, _, hr⟩ :=
      intermediate_value_Icc (by linarith : erratum2ForwardControl T 0 ≤
        erratum2ForwardControl T 0 + 1) hcont.continuousOn ⟨hlt1.le, hgt1.le⟩
    exact ⟨WithLp.toLp 2 fun _ : Fin 1 ↦ r, vec1_ext hr⟩
  let u_exact : ℝ → Vec1 := fun T ↦
    if h : T ∈ Ioc (0 : ℝ) (1 / 2000) then Classical.choose (hex T h) else 0
  have hsol : ∀ᶠ T in 𝓝[>] 0, net.stateSol (u_exact T) T 0 = x₁ := by
    filter_upwards [eventually_mem_set.mpr (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2000))]
      with T hT
    simp only [u_exact, hT, ↓reduceDIte]
    exact Classical.choose_spec (hex T hT)
  refine ⟨u_exact, hsol, fun hbig ↦ ?_⟩
  obtain ⟨K, hK⟩ := hbig.bound
  have hdiff_O3 : (fun T ↦ net.stateSol (erratum2ForwardControl T) T 0 - x₁) =O[𝓝[>] 0]
      (fun T ↦ T ^ 3) := by
    refine Asymptotics.IsBigO.of_bound (2 * max K 0) ?_
    filter_upwards [hsol, hK,
      eventually_mem_set.mpr (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))]
      with T hsl hKT hT
    have hbd := net.norm_flowOfConstInput_sub_le
      (inputOp net.B (erratum2ForwardControl T)) (inputOp net.B (u_exact T)) T 0
    rw [net.flowOfConstInput_inputOp, net.flowOfConstInput_inputOp, hsl, abs_of_pos hT.1] at hbd
    have hexp : Real.exp (net.driftLipschitzConst * T) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      have h2 := ((sq_lt_sq₀ (Real.exp_nonneg _) (by norm_num)).mp hsq).le
      have hmul : net.driftLipschitzConst * T ≤ 1 / 2 :=
        (mul_le_mul tanhScalar_half_driftLipschitzConst_le hT.2 hT.1.le (by norm_num)).trans
          (by norm_num)
      exact (Real.exp_le_exp.mpr hmul).trans h2
    have hBu_eq : inputOp net.B (erratum2ForwardControl T) = net.forwardExplicitRhs T 0 x₁ := by
      rw [inputOp_tanhScalar_eq]; exact vec1_ext rfl
    rw [hBu_eq] at hbd
    rw [norm_sub_rev (net.forwardExplicitRhs T 0 x₁)] at hbd
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg T)] at hKT
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hT.1.le 3)]
    have hKT' : ‖inputOp net.B (u_exact T) - net.forwardExplicitRhs T 0 x₁‖ ≤ max K 0 * T ^ 2 :=
      hKT.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (sq_nonneg T))
    have hT_nn : 0 ≤ T := hT.1.le
    calc ‖net.stateSol (erratum2ForwardControl T) T 0 - x₁‖
        ≤ T * Real.exp (net.driftLipschitzConst * T) *
            ‖inputOp net.B (u_exact T) - net.forwardExplicitRhs T 0 x₁‖ := hbd
      _ ≤ (T * 2) * (max K 0 * T ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hT_nn) hKT' (norm_nonneg _) (by positivity)
      _ = 2 * max K 0 * T ^ 3 := by ring
  refine erratum2_forwardExplicit_endpoint_disproof
    (hdiff_O3.trans (Asymptotics.IsBigO.of_bound 1 ?_))
  filter_upwards [eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)] with T hT
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hT.1.le 3),
    abs_of_nonneg (sq_nonneg T)]
  nlinarith [sq_nonneg T, hT.1, hT.2]

end Erratum2Counterexamples

section Erratum3Counterexample

/-- Explicit backward synthesis constant control `u_bar(T)` on `tanhScalarNetwork (1 / 2)` for
`x₀ = 0` and `x₁ = (2)`. -/
noncomputable def erratum3BackwardControl (T : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦
    ((tanhScalarNetwork (1 / 2)).backwardExplicitRhs T 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ 2)) 0

theorem erratum3BackwardControl_def (T : ℝ) :
    erratum3BackwardControl T = WithLp.toLp 2 fun _ : Fin 1 ↦
      ((tanhScalarNetwork (1 / 2)).backwardExplicitRhs T 0
        (WithLp.toLp 2 fun _ : Fin 1 ↦ 2)) 0 := by rfl

@[simp] theorem erratum3BackwardControl_apply (T : ℝ) (i : Fin 1) :
    erratum3BackwardControl T i =
      ((tanhScalarNetwork (1 / 2)).backwardExplicitRhs T 0
        (WithLp.toLp 2 fun _ : Fin 1 ↦ 2)) 0 := by rfl

private lemma tanhScalar_half_invFlow_two_approx {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1 / 2) :
    let net := tanhScalarNetwork (1 / 2)
    let x₁ : Vec1 := WithLp.toLp 2 fun _ : Fin 1 ↦ 2
    |(net.invFlow T x₁) 0 - (2 + (2 - (1 / 2 : ℝ) * Real.tanh 2) * T)| ≤ 4 * T ^ 2 := by
  intro net x₁
  let ψ : ℝ → ℝ := fun t ↦ (net.invFlow t x₁) 0
  have hψ0 : ψ 0 = 2 := by simp [ψ, x₁]
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ t - (1 / 2 : ℝ) * Real.tanh (ψ t)) t := fun t ↦ by
    refine ((PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t
      (net.hasDerivAt_invFlow x₁ t)).congr_deriv ?_
    change (-(net.drift (net.invFlow t x₁))) 0 = _
    rw [PiLp.neg_apply, tanhScalar_drift_apply]; simp [ψ]; ring
  have hψ_bd : ∀ t ∈ Icc 0 T, |ψ t| ≤ 6 := fun t ht ↦ by
    have hnorm := net.norm_flow_le (-t) x₁
    rw [← HopfieldNetwork.invFlow_def, abs_neg, abs_of_nonneg ht.1] at hnorm
    have hcomp : |ψ t| ≤ ‖net.invFlow t x₁‖ := by
      simpa [ψ, Real.norm_eq_abs] using PiLp.norm_apply_le (net.invFlow t x₁) 0
    have hmul : net.driftLipschitzConst * t ≤ 1 := by
      nlinarith [tanhScalar_half_driftLipschitzConst_le, ht.1, ht.2, hT1]
    have hexp : Real.exp (net.driftLipschitzConst * t) ≤ 3 :=
      (Real.exp_le_exp.mpr hmul).trans (by linarith [Real.exp_one_lt_d9])
    have hx₁ : ‖x₁‖ = 2 := by simp [x₁, EuclideanSpace.norm_eq]
    exact hcomp.trans (hnorm.trans (by rw [hx₁]; linarith))
  have hψ_cont : Continuous ψ :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (net.contDiff_invFlow_time x₁).continuous
  have hf_cont : Continuous fun t ↦ ψ t - (1 / 2 : ℝ) * Real.tanh (ψ t) :=
    hψ_cont.sub (continuous_const.mul (contDiff_tanh.continuous.comp hψ_cont))
  have hψ_lip : ∀ t ∈ Icc 0 T, |ψ t - 2| ≤ 7 * t := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hψ_deriv s)
      (hf_cont.intervalIntegrable 0 t)
    rw [hψ0] at hftc; rw [← hftc, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 7) fun s hs ↦ ?_).trans_eq
      (by rw [sub_zero, abs_of_nonneg ht.1])
    rw [uIoc_of_le ht.1] at hs; rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [hψ_bd s ⟨hs.1.le, hs.2.trans ht.2⟩, abs_tanh_le_one (ψ s)]
  have hftc_T := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hψ_deriv s)
    (hf_cont.intervalIntegrable 0 T)
  rw [hψ0] at hftc_T
  have hsub_eq : ψ T - (2 + (2 - (1 / 2 : ℝ) * Real.tanh 2) * T) =
      ∫ s in (0 : ℝ)..T, ((ψ s - (1 / 2 : ℝ) * Real.tanh (ψ s)) -
        (2 - (1 / 2 : ℝ) * Real.tanh 2)) := by
    rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable 0 T) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hftc_T]; ring
  have hint_norm : ‖∫ s in (0 : ℝ)..T, ((ψ s - (1 / 2 : ℝ) * Real.tanh (ψ s)) -
      (2 - (1 / 2 : ℝ) * Real.tanh 2))‖ ≤ ∫ s in (0 : ℝ)..T, (7 * s) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hT0.le).trans ?_
    refine intervalIntegral.integral_mono_on hT0.le
      ((hf_cont.sub continuous_const).norm.intervalIntegrable 0 T)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 T) fun s hs ↦ ?_
    have hd : ∀ z : ℝ, HasDerivAt (fun r ↦ r - (1 / 2 : ℝ) * Real.tanh r)
        (1 - (1 / 2 : ℝ) * (Real.cosh z ^ 2)⁻¹) z := fun z ↦
      (hasDerivAt_id z).sub
        ((((contDiff_tanh.differentiable (by norm_num)) z).hasDerivAt.congr_deriv
          (deriv_tanh_eq z)).const_mul (1 / 2))
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (C := 1)
      (fun z _ ↦ (hd z).differentiableAt) (fun z _ ↦ by
        have hinv : (Real.cosh z ^ 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh z))
        have hnn : 0 ≤ 1 - (1 / 2 : ℝ) * (Real.cosh z ^ 2)⁻¹ := by linarith
        rw [(hd z).deriv, Real.norm_eq_abs, abs_of_nonneg hnn]
        linarith [inv_pos.mpr (pow_pos (Real.cosh_pos z) 2)])
      convex_univ (mem_univ 2) (mem_univ (ψ s))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at hmv
    exact hmv.trans (by simpa [Real.norm_eq_abs] using hψ_lip s hs)
  have hi7 : ∫ s in (0 : ℝ)..T, (7 * s) = (7 / 2 : ℝ) * T ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  rw [hsub_eq, ← Real.norm_eq_abs]
  linarith [hint_norm, hi7, sq_nonneg T]

private lemma erratum3BackwardControl_eq {T : ℝ} (hT : T ≠ 0) :
    erratum3BackwardControl T 0 =
      ((-1 + (1 / 2 : ℝ) * (Real.cosh (((tanhScalarNetwork (1 / 2)).invFlow T
          (WithLp.toLp 2 fun _ : Fin 1 ↦ 2)) 0) ^ 2)⁻¹) /
        (1 - Real.exp (-(T * (-1 + (1 / 2 : ℝ) *
          (Real.cosh (((tanhScalarNetwork (1 / 2)).invFlow T
            (WithLp.toLp 2 fun _ : Fin 1 ↦ 2)) 0) ^ 2)⁻¹))))) *
        ((tanhScalarNetwork (1 / 2)).invFlow T (WithLp.toLp 2 fun _ : Fin 1 ↦ 2)) 0 := by
  let net := tanhScalarNetwork (1 / 2)
  let x₁ : Vec1 := WithLp.toLp 2 fun _ : Fin 1 ↦ 2
  let ψ : ℝ := (net.invFlow T x₁) 0
  let v : ℝ := -1 + (1 / 2 : ℝ) * (Real.cosh ψ ^ 2)⁻¹
  have hv_le : v ≤ -1 / 2 := by
    have h1 : (Real.cosh ψ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh ψ))
    dsimp only [v]; linarith
  have hTv_ne : -(T * v) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hT (by linarith))
  have hden_ne : 1 - Real.exp (-(T * v)) ≠ 0 := fun h ↦
    hTv_ne (Real.exp_injective (by linarith [Real.exp_zero]))
  have hDN : fderiv ℝ net.drift (net.invFlow T x₁) = v • ContinuousLinearMap.id ℝ Vec1 := by
    rw [tanhScalar_fderiv_drift]
  rw [erratum3BackwardControl_apply, HopfieldNetwork.backwardExplicitRhs_def, hDN, smul_smul,
    ← neg_smul, exp_smul_id_fin1,
    show 1 - Real.exp (-(T * v)) • ContinuousLinearMap.id ℝ Vec1 =
      (1 - Real.exp (-(T * v))) • ContinuousLinearMap.id ℝ Vec1 by
      rw [sub_smul, one_smul, ContinuousLinearMap.one_def],
    ringInverse_smul_id_fin1 hden_ne]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    PiLp.smul_apply, smul_eq_mul, sub_zero]
  change (1 - Real.exp (-(T * v)))⁻¹ * (v * ψ) = (v / (1 - Real.exp (-(T * v)))) * ψ
  ring

private lemma erratum3BackwardControl_mul_approx {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1 / 2) :
    |T * erratum3BackwardControl T 0 - (2 + (1 - (1 / 2 : ℝ) * Real.tanh 2 +
        (1 / 2 : ℝ) * (Real.cosh 2) ^ (-2 : ℤ)) * T)| ≤ 62 * T ^ 2 := by
  let net := tanhScalarNetwork (1 / 2)
  let x₁ : Vec1 := WithLp.toLp 2 fun _ : Fin 1 ↦ 2
  let ψ : ℝ := (net.invFlow T x₁) 0
  let v : ℝ := -1 + (1 / 2 : ℝ) * (Real.cosh ψ ^ 2)⁻¹
  let v₀ : ℝ := -1 + (1 / 2 : ℝ) * (Real.cosh 2 ^ 2)⁻¹
  let m : ℝ := 2 - (1 / 2 : ℝ) * Real.tanh 2
  have hv_bd : -1 ≤ v ∧ v ≤ -1 / 2 := by
    have h1 : 0 < (Real.cosh ψ ^ 2)⁻¹ := inv_pos.mpr (pow_pos (Real.cosh_pos ψ) 2)
    have h2 : (Real.cosh ψ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh ψ))
    dsimp only [v]; constructor <;> linarith
  have hm_bd : |m| ≤ 5 / 2 := by
    rw [abs_le]; have := abs_le.mp (abs_tanh_le_one 2); dsimp only [m]; constructor <;> linarith
  have hψ_approx : |ψ - (2 + m * T)| ≤ 4 * T ^ 2 := tanhScalar_half_invFlow_two_approx hT0 hT1
  have hψ_bd : |ψ| ≤ 5 := by
    have := abs_le.mp hψ_approx; have := abs_le.mp hm_bd
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg T]
  have hv_diff : |v - v₀| ≤ 5 * T := by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun z _ ↦ (hasDerivAt_cosh_sq_inv z).differentiableAt)
      (fun z _ ↦ by
        rw [(hasDerivAt_cosh_sq_inv z).deriv, Real.norm_eq_abs]; exact abs_deriv_cosh_sq_inv_le z)
      convex_univ (mem_univ 2) (mem_univ ψ)
    have hψ2 : |ψ - 2| ≤ 5 * T := by
      calc |ψ - 2| = |(ψ - (2 + m * T)) + m * T| := by ring_nf
        _ ≤ |ψ - (2 + m * T)| + |m * T| := abs_add_le _ _
        _ ≤ 4 * T ^ 2 + |m| * T := by rw [abs_mul, abs_of_pos hT0]; gcongr
        _ ≤ 5 * T := by nlinarith
    rw [show v - v₀ = (1 / 2 : ℝ) * ((Real.cosh ψ ^ 2)⁻¹ - (Real.cosh 2 ^ 2)⁻¹) by
      dsimp only [v, v₀]; ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hmv' : |(Real.cosh ψ ^ 2)⁻¹ - (Real.cosh 2 ^ 2)⁻¹| ≤ 2 * |ψ - 2| := by
      simpa [Real.norm_eq_abs] using hmv
    linarith
  have hTv0 : T * v ≠ 0 := mul_ne_zero hT0.ne' (by linarith [hv_bd.2])
  have hTv1 : |T * v| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hT0]
    have : |v| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hv_bd.1, hv_bd.2]
    nlinarith
  have hfac : T * erratum3BackwardControl T 0 = (oneSubExpNegDivSelf ℝ (T * v))⁻¹ * ψ := by
    rw [erratum3BackwardControl_eq hT0.ne']
    change T * ((v / (1 - Real.exp (-(T * v)))) * ψ) = _
    rw [show T * ((v / (1 - Real.exp (-(T * v)))) * ψ) =
      ((T * v) / (1 - Real.exp (-(T * v)))) * ψ by ring, div_one_sub_exp_neg_eq_inv hTv0 hTv1]
  have hinv_approx : |(oneSubExpNegDivSelf ℝ (T * v))⁻¹ - (1 + T * v₀ / 2)| ≤ 11 * T ^ 2 := by
    have h1 := inv_oneSubExpNegDivSelf_sub_one_add_half_le hTv1
    have h2 : (T * v) ^ 2 ≤ T ^ 2 := by
      have hv1 : |v| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hv_bd.1, hv_bd.2]
      have hv_sq : v ^ 2 ≤ 1 := by nlinarith [sq_abs v]
      rw [mul_pow]; nlinarith [sq_nonneg T, hv_sq]
    have h3 : |(1 + T * v / 2) - (1 + T * v₀ / 2)| ≤ (5 / 2) * T ^ 2 := by
      rw [show (1 + T * v / 2) - (1 + T * v₀ / 2) = (T / 2) * (v - v₀) by ring,
        abs_mul, abs_of_pos (by positivity)]
      nlinarith [hv_diff]
    calc |(oneSubExpNegDivSelf ℝ (T * v))⁻¹ - (1 + T * v₀ / 2)|
        = |((oneSubExpNegDivSelf ℝ (T * v))⁻¹ - (1 + T * v / 2)) +
            ((1 + T * v / 2) - (1 + T * v₀ / 2))| := by ring_nf
      _ ≤ |(oneSubExpNegDivSelf ℝ (T * v))⁻¹ - (1 + T * v / 2)| +
            |(1 + T * v / 2) - (1 + T * v₀ / 2)| := abs_add_le _ _
      _ ≤ 8 * (T * v) ^ 2 + (5 / 2) * T ^ 2 := add_le_add h1 h3
      _ ≤ 11 * T ^ 2 := by linarith [h2, sq_nonneg T]
  have hc0_eq : 1 - (1 / 2 : ℝ) * Real.tanh 2 + (1 / 2 : ℝ) * (Real.cosh 2) ^ (-2 : ℤ) =
      v₀ + m := by
    dsimp only [v₀, m]; rw [zpow_neg, zpow_two]; ring
  rw [hfac, show (oneSubExpNegDivSelf ℝ (T * v))⁻¹ * ψ - (2 + (1 - (1 / 2 : ℝ) * Real.tanh 2 +
        (1 / 2 : ℝ) * (Real.cosh 2) ^ (-2 : ℤ)) * T) =
      ((oneSubExpNegDivSelf ℝ (T * v))⁻¹ - (1 + T * v₀ / 2)) * ψ +
        (1 + T * v₀ / 2) * (ψ - (2 + m * T)) + (v₀ * m / 2) * T ^ 2 by rw [hc0_eq]; ring]
  have hv0_bd : |v₀| ≤ 1 := by
    have h1 : 0 < (Real.cosh 2 ^ 2)⁻¹ := inv_pos.mpr (pow_pos (Real.cosh_pos 2) 2)
    have h2 : (Real.cosh 2 ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh 2))
    rw [abs_le]; dsimp only [v₀]; constructor <;> linarith
  have hlin_bd : |1 + T * v₀ / 2| ≤ 5 / 4 := by
    have := abs_le.mp hv0_bd; rw [abs_le]; constructor <;> nlinarith
  have hrem_bd : |v₀ * m / 2| ≤ 5 / 4 := by
    have h1 : |v₀ * m| ≤ 5 / 2 := by rw [abs_mul]; nlinarith [abs_nonneg v₀, abs_nonneg m]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  calc |((oneSubExpNegDivSelf ℝ (T * v))⁻¹ - (1 + T * v₀ / 2)) * ψ +
          (1 + T * v₀ / 2) * (ψ - (2 + m * T)) + (v₀ * m / 2) * T ^ 2|
      ≤ |(oneSubExpNegDivSelf ℝ (T * v))⁻¹ - (1 + T * v₀ / 2)| * |ψ| +
          |1 + T * v₀ / 2| * |ψ - (2 + m * T)| + |v₀ * m / 2| * T ^ 2 := by
        refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg T)]
    _ ≤ (11 * T ^ 2) * 5 + (5 / 4) * (4 * T ^ 2) + (5 / 4) * T ^ 2 := by gcongr
    _ ≤ 62 * T ^ 2 := by nlinarith [sq_nonneg T]

private lemma cosh_two_bounds :
    (3.761 : ℝ) < Real.cosh 2 ∧ Real.cosh 2 < 3.765 ∧ (3.625 : ℝ) < Real.sinh 2 := by
  have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < 2.719 := by linarith [Real.exp_one_lt_d9]
  have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have he2_gt : (7.387 : ℝ) < Real.exp 2 := by rw [hsq]; nlinarith
  have he2_lt : Real.exp 2 < 7.393 := by rw [hsq]; nlinarith
  have h1 : (0.135 : ℝ) < Real.exp (-2 : ℝ) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 2)]; linarith
  have h2 : Real.exp (-2 : ℝ) < 0.136 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]; linarith
  rw [Real.cosh_eq, Real.sinh_eq]; refine ⟨by linarith, by linarith, by linarith⟩

/-- Strict inequality `Real.cosh 2 ^ 5 < Real.exp 7` from `Real.exp_one_gt_d9` and
`Real.exp_one_lt_d9`. -/
theorem real_cosh_two_pow_five_lt_exp_seven : Real.cosh 2 ^ 5 < Real.exp 7 := by
  have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h5 : Real.cosh 2 ^ 5 < (3.765 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ cosh_two_bounds.2.1 (Real.cosh_pos 2).le (by norm_num)
  have h7 : (2.718 : ℝ) ^ 7 < Real.exp 7 := by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
  linarith [show (3.765 : ℝ) ^ 5 < 2.718 ^ 7 by norm_num]

private lemma erratum3_coeff_lt :
    (1 / 4 : ℝ) * Real.log (Real.cosh 2) - (1 / 2 : ℝ) * Real.tanh 2 +
      (1 / 2 : ℝ) * (Real.cosh 2) ^ (-2 : ℤ) < -0.05 := by
  obtain ⟨hc_gt, _, hs_gt⟩ := cosh_two_bounds
  have htanh_gt : (0.96 : ℝ) < Real.tanh 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos 2)]; linarith
  have hzpow_lt : (Real.cosh 2) ^ (-2 : ℤ) < 0.072 := by
    rw [zpow_neg, zpow_two, inv_lt_comm₀ (mul_pos (Real.cosh_pos 2) (Real.cosh_pos 2))
      (by norm_num)]
    nlinarith
  have hlog_lt : Real.log (Real.cosh 2) < 7 / 5 := by
    have hpow := Real.log_lt_log (pow_pos (Real.cosh_pos 2) 5) real_cosh_two_pow_five_lt_exp_seven
    rw [Real.log_pow, Real.log_exp] at hpow; norm_cast at hpow; linarith
  linarith

/-- Erratum 3 counterexample (`\label{thm:endpoint error of the backward nominal-state synthesis
control}`, L697): on
`tanhScalarNetwork (1 / 2)` with fixed `x₀ = 0`, `x₁ = (2)`, the explicit backward constant control
fails at order `O(T)`. -/
theorem erratum3_backwardExplicit_endpoint_disproof :
    let net := tanhScalarNetwork (1 / 2)
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ 2
    ¬ ((fun T ↦ net.stateSol (erratum3BackwardControl T) T 0 - x₁) =O[𝓝[>] 0]
      (fun T ↦ T ^ 2)) := by
  intro net x₁
  let c : ℝ := (1 / 4 : ℝ) * Real.log (Real.cosh 2) - (1 / 2 : ℝ) * Real.tanh 2 +
    (1 / 2 : ℝ) * (Real.cosh 2) ^ (-2 : ℤ)
  refine not_isBigO_sq_of_linear_term (c := c) (erratum3_coeff_lt.trans (by norm_num)).ne
    ⟨95, by norm_num, ?_⟩
  filter_upwards [eventually_mem_set.mpr (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 62))]
    with T hT
  let c₀ : ℝ := 1 - (1 / 2 : ℝ) * Real.tanh 2 + (1 / 2 : ℝ) * (Real.cosh 2) ^ (-2 : ℤ)
  have hc0_bd : |c₀| ≤ 2 := by
    have hth := abs_le.mp (abs_tanh_le_one 2)
    have hcz_pos : 0 ≤ (Real.cosh 2) ^ (-2 : ℤ) := by positivity
    have hcz_le : (Real.cosh 2) ^ (-2 : ℤ) ≤ 1 := by
      rw [zpow_neg, zpow_two]
      exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
        (Real.one_le_cosh 2) (Real.one_le_cosh 2))
    rw [abs_le]; dsimp only [c₀]; constructor <;> linarith
  have hap := tanhScalar_half_stateSol_endpoint_approx hT.1 (hT.2.trans (by norm_num))
    zero_lt_two le_rfl hc0_bd (erratum3BackwardControl_mul_approx hT.1 (hT.2.trans (by norm_num)))
    (by linarith [hT.2])
  rw [show c₀ - 2 / 2 + (1 / (2 * 2)) * Real.log (Real.cosh 2) = c by dsimp only [c₀, c]; ring]
    at hap
  change |((net.stateSol (erratum3BackwardControl T) T 0) 0 - 2) - T * c| ≤ (62 + 33) * T ^ 2
    at hap
  have hcoord : |(net.stateSol (erratum3BackwardControl T) T 0) 0 - 2| ≤
      ‖net.stateSol (erratum3BackwardControl T) T 0 - x₁‖ := by
    simpa [x₁, Real.norm_eq_abs] using
      PiLp.norm_apply_le (net.stateSol (erratum3BackwardControl T) T 0 - x₁) 0
  have hlow := (abs_sub_abs_le_abs_sub (T * c)
    ((net.stateSol (erratum3BackwardControl T) T 0) 0 - 2)).trans
    (by simpa only [abs_sub_comm] using hap)
  rw [abs_mul, abs_of_pos hT.1, mul_comm T |c|] at hlow
  linarith

end Erratum3Counterexample

section Erratum4Counterexample

/-- The erroneous step-control formula at L720 from `\label{thm:backward nominal-state synthesis
step function}`, evaluated on the 1D linear network `decay = ![1]`, `W = 0`, `B = 1` with `T = 1`,
`x₀ = 0`, and `x₁ = (1)`. -/
noncomputable def erratum4PaperRhs (τ : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  let net := linearNetwork (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 0 1 le_rfl
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ 1
  ((Ring.inverse (1 - NormedSpace.exp (-(τ • fderiv ℝ net.drift (net.invFlow 1 x₁))))).comp
    (fderiv ℝ net.drift (net.invFlow 1 x₁))) (net.invFlow 1 x₁ - 0)

theorem erratum4PaperRhs_def (τ : ℝ) :
    erratum4PaperRhs τ =
      let net := linearNetwork (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 0 1 le_rfl
      let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ 1
      ((Ring.inverse (1 - NormedSpace.exp (-(τ • fderiv ℝ net.drift (net.invFlow 1 x₁))))).comp
        (fderiv ℝ net.drift (net.invFlow 1 x₁))) (net.invFlow 1 x₁ - 0) := by rfl

@[simp] theorem erratum4PaperRhs_apply (τ : ℝ) (i : Fin 1) :
    erratum4PaperRhs τ i =
      let net := linearNetwork (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 0 1 le_rfl
      let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ 1
      (((Ring.inverse (1 - NormedSpace.exp (-(τ • fderiv ℝ net.drift (net.invFlow 1 x₁))))).comp
        (fderiv ℝ net.drift (net.invFlow 1 x₁))) (net.invFlow 1 x₁ - 0)) i := by rfl

private lemma erratum4_linear_fderiv_drift (y : Vec1) :
    let net := linearNetwork (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 0 1 le_rfl
    fderiv ℝ net.drift y = -ContinuousLinearMap.id ℝ Vec1 := by
  intro net
  have hfun : net.drift = fun z : Vec1 ↦ -z := by
    funext z; apply vec1_ext; rw [linearNetwork_drift]
    simp [HopfieldNetwork.systemMatrix_def, HopfieldNetwork.decayMatrix_def]
  rw [hfun]; exact (hasFDerivAt_id y).neg.fderiv

private lemma erratum4_linear_invFlow (t : ℝ) (x : Vec1) :
    let net := linearNetwork (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 0 1 le_rfl
    net.invFlow t x = Real.exp t • x := by
  intro net
  rw [linearNetwork_invFlow]
  have hsys : net.systemMatrix = (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [net, HopfieldNetwork.systemMatrix_def, HopfieldNetwork.decayMatrix_def]
  rw [hsys, smul_neg, neg_smul, neg_neg, Matrix.toEuclideanCLM_exp_smul, map_one,
    show (1 : Op1) = ContinuousLinearMap.id ℝ Vec1 by rfl, exp_smul_id_fin1]
  rfl

private lemma erratum4_paperRhs_eq {τ : ℝ} (hτ : 0 < τ) :
    erratum4PaperRhs τ = WithLp.toLp 2 fun _ : Fin 1 ↦ Real.exp 1 / (Real.exp τ - 1) := by
  have hne : 1 - Real.exp τ ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hτ]
  have hne' : Real.exp τ - 1 ≠ 0 := fun h ↦ hne (by linarith)
  rw [erratum4PaperRhs_def]; dsimp only
  rw [erratum4_linear_fderiv_drift, erratum4_linear_invFlow, sub_zero, smul_neg, neg_neg,
    exp_smul_id_fin1,
    show 1 - Real.exp τ • ContinuousLinearMap.id ℝ Vec1 =
      (1 - Real.exp τ) • ContinuousLinearMap.id ℝ Vec1 by
      rw [sub_smul, one_smul, ContinuousLinearMap.one_def],
    ringInverse_smul_id_fin1 hne]
  apply vec1_ext; simp; field_simp [hne, hne']; ring

/-- Exact terminal state under the paper's erroneous L720 formula on the 1D linear network: for
`0 < τ ≤ 1`,
`stepStateSol τ 1 0 (erratum4PaperRhs τ) 1 = WithLp.toLp 2 (fun _ ↦ Real.exp (1 - τ))`. -/
theorem erratum4_stepStateSol_eq {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    let net := linearNetwork (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 0 1 le_rfl
    net.stepStateSol τ 1 0 (erratum4PaperRhs τ) 1 =
      WithLp.toLp 2 fun _ : Fin 1 ↦ Real.exp (1 - τ) := by
  intro net
  rw [net.stepStateSol_final hτ hτ1 0 (erratum4PaperRhs τ), net.flow_zero_point,
    linearNetwork_stateSol, linearStateSol_eq_add_forward_integral]
  have hsys : net.systemMatrix = (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [net, HopfieldNetwork.systemMatrix_def, HopfieldNetwork.decayMatrix_def]
  rw [hsys, map_zero, zero_add, show inputOp (1 : Matrix (Fin 1) (Fin 1) ℝ) (erratum4PaperRhs τ) =
    erratum4PaperRhs τ from vec1_ext (by simp), erratum4_paperRhs_eq hτ]
  have hcongr : (fun r : ℝ ↦ (NormedSpace.exp (r • Matrix.toEuclideanCLM (𝕜 := ℝ)
        (-1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (WithLp.toLp 2 fun _ : Fin 1 ↦ Real.exp 1 / (Real.exp τ - 1))) =
      fun r : ℝ ↦ Real.exp (-r) •
        (WithLp.toLp 2 fun _ : Fin 1 ↦ Real.exp 1 / (Real.exp τ - 1)) := by
    funext r
    rw [map_neg, map_one, smul_neg, ← neg_smul,
      show (1 : Op1) = ContinuousLinearMap.id ℝ Vec1 by rfl, exp_smul_id_fin1]; rfl
  have hint_exp : ∫ r in (0 : ℝ)..τ, Real.exp (-r) = 1 - Real.exp (-τ) := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := τ)
      (f := fun r ↦ -Real.exp (-r))
      (fun r _ ↦ ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)).neg.congr_deriv
        (by simp))
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 τ)
    change ∫ r in (0 : ℝ)..τ, Real.exp (-r) = _ at hFTC
    rw [neg_zero, Real.exp_zero] at hFTC
    linarith
  rw [hcongr, intervalIntegral.integral_smul_const, hint_exp]
  apply vec1_ext
  have hne : Real.exp τ - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hτ]
  have hpos : Real.exp τ ≠ 0 := (Real.exp_pos τ).ne'
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [show (1 - Real.exp (-τ)) * (Real.exp 1 / (Real.exp τ - 1)) =
    Real.exp (1 - τ) by rw [Real.exp_sub, Real.exp_neg]; field_simp [hne, hpos]]

/-- Lower bound `1 ≤ ‖net.stepStateSol τ 1 0 (erratum4PaperRhs τ) 1 - x₁‖` for
`0 < τ ≤ 1 - Real.log 2`. -/
theorem erratum4_norm_sub_ge_one {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 - Real.log 2) :
    let net := linearNetwork (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 0 1 le_rfl
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ 1
    1 ≤ ‖net.stepStateSol τ 1 0 (erratum4PaperRhs τ) 1 - x₁‖ := by
  intro net x₁
  rw [erratum4_stepStateSol_eq hτ0 (by linarith [Real.log_pos one_lt_two])]
  have hexp : 2 ≤ Real.exp (1 - τ) := by
    simpa [Real.exp_log zero_lt_two] using Real.exp_le_exp.mpr (by linarith : Real.log 2 ≤ 1 - τ)
  have hcoord : |(WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.exp (1 - τ)) - x₁) 0| ≤
      ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.exp (1 - τ)) - x₁‖ := by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.exp (1 - τ)) - x₁) 0
  have h1 : 1 ≤ |(WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.exp (1 - τ)) - x₁) 0| := by
    simp only [PiLp.sub_apply, x₁]; rw [abs_of_nonneg (by linarith)]; linarith
  exact h1.trans hcoord

/-- Erratum 4 counterexample (`\label{thm:backward nominal-state synthesis step function}`, L720 &
`\label{eq:endpoints error backward nominal-state synthesis step function}`, L731): on 1D
`linearNetwork` (`decay = 1, W = 0, B = 1, T = 1, x₀ = 0, x₁ = 1`), the paper's L720 formula
produces `Θ(1)` endpoint error (`≥ 1` for small `τ > 0`), disproving `O(τ²)`. -/
theorem erratum4_backwardStep_paper_formula_disproof :
    let net := linearNetwork (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 0 1 le_rfl
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ 1
    ¬ ((fun τ ↦ net.stepStateSol τ 1 0 (erratum4PaperRhs τ) 1 - x₁) =O[𝓝[>] 0]
      (fun τ ↦ τ ^ 2)) := by
  intro net x₁ hbig
  obtain ⟨K, hK⟩ := hbig.bound
  have hδ : 0 < 1 - Real.log 2 := by
    have hlog := Real.log_lt_log zero_lt_two
      (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)
    rw [Real.log_exp] at hlog; linarith
  let b : ℝ := min (1 - Real.log 2) (1 / (|K| + 2))
  have hb : 0 < b := lt_min hδ (by positivity)
  obtain ⟨τ, hτ_K, hτ_mem⟩ :=
    (hK.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hb))).exists
  dsimp only [b] at hτ_mem
  have h1 := erratum4_norm_sub_ge_one hτ_mem.1 (hτ_mem.2.le.trans (min_le_left _ _))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg τ)] at hτ_K
  have hτ2 : τ < 1 / (|K| + 2) := hτ_mem.2.trans_le (min_le_right _ _)
  have hτ_le1 : τ ≤ 1 := by
    have : 1 / (|K| + 2) ≤ 1 := div_le_one_of_le₀ (by linarith [abs_nonneg K]) (by positivity)
    linarith
  have hKτ : K * τ ^ 2 ≤ (|K| + 2) * τ := by
    nlinarith [sq_nonneg τ, hτ_mem.1, le_abs_self K, show τ ^ 2 ≤ τ by nlinarith [hτ_mem.1]]
  have hlt1 : (|K| + 2) * τ < 1 := by
    have hpos : 0 < |K| + 2 := by positivity
    simpa [div_eq_mul_inv, mul_inv_cancel₀ hpos.ne'] using mul_lt_mul_of_pos_left hτ2 hpos
  linarith

end Erratum4Counterexample

section Erratum5Counterexample

private lemma erratum5_net_norm_lt :
    let net := linearNetwork (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 0
      (canonicalInputMatrix 2 1) (by decide : 1 ≤ 2)
    ‖net.W‖ < net.lambdaMinD := by
  intro net
  have hW : ‖net.W‖ = 0 := by simp [net]
  have hmin : net.lambdaMinD = 1 := by
    rw [HopfieldNetwork.lambdaMinD_def]
    dsimp only [net]
    rw [linearNetwork_decay]
    simp
  linarith

private lemma erratum5_stateSol_coord_one (u : EuclideanSpace ℝ (Fin 1))
    (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    let net := linearNetwork (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 0
      (canonicalInputMatrix 2 1) (by decide : 1 ≤ 2)
    (net.stateSol u t z) 1 = Real.exp (-t) * z 1 := by
  intro net
  let g : ℝ → ℝ := fun s ↦ Real.exp s * (net.stateSol u s z) 1
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hy : HasDerivAt (fun r : ℝ ↦ (net.stateSol u r z) 1)
        ((net.drift (net.stateSol u s z) + inputOp net.B u) 1) s :=
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt s
        (net.hasDerivAt_stateSol u z s)
    have hdy : (net.drift (net.stateSol u s z) + inputOp net.B u) 1 =
        -(net.stateSol u s z) 1 := by
      have hB : inputOp net.B u (1 : Fin 2) = 0 := by
        simpa [net] using inputOp_canonicalInputMatrix_add (by decide : 1 ≤ 2) u 0
      rw [PiLp.add_apply, hB, add_zero, linearNetwork_drift]
      simp [net, HopfieldNetwork.systemMatrix_def, HopfieldNetwork.decayMatrix_def]
    refine ((Real.hasDerivAt_exp s).mul (hy.congr_deriv hdy)).congr_deriv ?_
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) t 0
  simp only [g, Real.exp_zero, one_mul, HopfieldNetwork.stateSol_zero_time] at hconst
  calc (net.stateSol u t z) 1
      = Real.exp (-t) * (Real.exp t * (net.stateSol u t z) 1) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (-t) * z 1 := by rw [hconst]

private lemma erratum5_literal_spectrum_avoided (x : EuclideanSpace ℝ (Fin 2)) (ℓ : ℤ) :
    let net := linearNetwork (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 0
      (canonicalInputMatrix 2 1) (by decide : 1 ≤ 2)
    ((2 * Real.pi * (ℓ : ℂ) / (2 : ℂ))) ∉
      complexSpectrum (-net.decayMatrix + net.W * net.actDerivDiag x) := by
  intro net hmem
  have hsys : -net.decayMatrix + net.W * net.actDerivDiag x = (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [net, HopfieldNetwork.decayMatrix_apply, hij]
  have hmap : (-1 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) =
      (-1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hsys, complexSpectrum_def, hmap, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hmem
  have hpi : (ℓ : ℝ) * Real.pi ≠ -1 := by
    rcases le_or_gt ℓ 0 with hle | hpos
    · rcases eq_or_lt_of_le hle with rfl | hneg
      · simp
      · have hℓ : (ℓ : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        nlinarith [Real.two_le_pi]
    · have hℓ : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hpos
      nlinarith [Real.two_le_pi]
  have heq : (2 * Real.pi * (ℓ : ℂ) / (2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (-1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (((ℓ : ℝ) * Real.pi + 1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]; ring
  have hunit : IsUnit ((2 * Real.pi * (ℓ : ℂ) / (2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (-1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [heq, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin]
    have hne_real : (ℓ : ℝ) * Real.pi + 1 ≠ 0 := fun h ↦ hpi (by linarith)
    exact (Ne.isUnit (by exact_mod_cast hne_real : (((ℓ : ℝ) * Real.pi + 1 : ℝ) : ℂ) ≠ 0)).pow 2
  exact hmem hunit

/-- Erratum 5 counterexample (`\label{ss:reachability via control synthesis methods}`, L799): on
the non-trivial underactuated network `decay = ![1, 1]`, `W = 0`, `B = [e₁]` (`k = 1 < d = 2`),
`x₀ = (0, 1)`, `T = 1 < τ = 2`, both `SpectralNonResonance` and the literal `2πℓ/τ ∉ σ(...)`
condition hold, yet `R_{sc}(τ, T, x⁰) ≠ R_c(τ, x⁰)` (and `R_c(τ, φ_{T - τ}(x⁰)) ≠ R_c(τ, x⁰)`). -/
theorem erratum5_scReachableSet_lt_disproof :
    let net := linearNetwork (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 0
      (canonicalInputMatrix 2 1) (by decide : 1 ≤ 2)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let T : ℝ := 1
    let τ : ℝ := 2
    0 < T ∧ T < τ ∧
      SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) τ ∧
      (∀ ℓ : ℤ, ((2 * Real.pi * (ℓ : ℂ) / (τ : ℂ))) ∉
        complexSpectrum (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀))) ∧
      net.scReachableSet τ T x₀ ≠ net.cReachableSet τ x₀ ∧
      net.cReachableSet τ (net.flow (T - τ) x₀) ≠ net.cReachableSet τ x₀ := by
  intro net x₀ T τ
  have hx₀1 : x₀ 1 = 1 := rfl
  have hne12 : Real.exp (-1 : ℝ) ≠ Real.exp (-2 : ℝ) := fun h ↦ by
    have := Real.exp_injective h; linarith
  refine ⟨zero_lt_one, by norm_num,
    net.spectralNonResonance_forall_of_norm_lt erratum5_net_norm_lt (net.flow T x₀)
      (by norm_num),
    erratum5_literal_spectrum_avoided (net.flow T x₀), ?_, ?_⟩
  · intro heq
    have hmem : net.stateSol 0 1 x₀ ∈ net.scReachableSet 2 1 x₀ := by
      rw [net.scReachableSet_eq_cReachableSet_of_lt (by norm_num : (1 : ℝ) < 2),
        net.mem_cReachableSet_iff]
      exact ⟨0, rfl⟩
    rw [heq, net.mem_cReachableSet_iff] at hmem
    obtain ⟨u, hu⟩ := hmem
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hu
    rw [erratum5_stateSol_coord_one, erratum5_stateSol_coord_one, hx₀1, mul_one, mul_one] at hcoord
    exact hne12 hcoord.symm
  · intro heq
    have hmem : net.stateSol 0 2 (net.flow (1 - 2) x₀) ∈
        net.cReachableSet 2 (net.flow (1 - 2) x₀) :=
      (net.mem_cReachableSet_iff).mpr ⟨0, rfl⟩
    rw [heq, net.mem_cReachableSet_iff] at hmem
    obtain ⟨u, hu⟩ := hmem
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hu
    have hflow : (net.flow (1 - 2) x₀) 1 = Real.exp (-(1 - 2)) * x₀ 1 := by
      rw [← net.stateSol_zero_control]
      exact erratum5_stateSol_coord_one 0 x₀ (1 - 2)
    rw [erratum5_stateSol_coord_one, erratum5_stateSol_coord_one, hflow, hx₀1, mul_one, mul_one,
      ← Real.exp_add, show (-2 : ℝ) + -(1 - 2) = -1 by ring] at hcoord
    exact hne12 hcoord.symm

end Erratum5Counterexample

end Papers.arxiv_2410_17199
