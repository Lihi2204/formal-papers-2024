module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyprien Tamekue, Ruiqi Chen, ShiNung Ching,
   "On the control of recurrent neural networks using constant inputs", arXiv:2410.17199 (v2),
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
public import Papers.arxiv_2410_17199.BackwardExpansion
public import Papers.arxiv_2410_17199.ForwardAsymptotics
public import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Small-Time Backward Asymptotics, Explicit Synthesis, and Complementarity

Uniform small-time linearization of `Dψ_T`, operator norm bounds for `backwardSynthOp` and
`backwardExplicitRhs`, uniform `O(T³)` (and `O(T²)`) explicit endpoint error estimates
(`thm:endpoint error of the backward nominal-state synthesis control`), repaired two-piece
step-control synthesis (`thm:backward nominal-state synthesis step function`), and the forward vs.
backward spectral-condition complementarity witnesses (`rmk:complementarity of the synthesis`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_17199.HopfieldNetwork.norm_fderiv_invFlow_sub_linear_le`,
  `norm_oneSubExp_neg_comp_fderiv_invFlow_sub_oneSubExp_le`:
  second-order linearization of `Dψ_T` and order-`T³` operator cancellation.
* `Papers.arxiv_2410_17199.HopfieldNetwork.norm_backwardExplicitRhs_le`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.norm_backwardExplicitRhs_le_flow`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.norm_backwardSynthOp_le`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.isBigO_norm_backwardSynthOp`:
  small-time `O(T⁻¹)` bounds for the explicit RHS and implicit backward synthesis operator.
* `Papers.arxiv_2410_17199.HopfieldNetwork.norm_stateSol_sub_target_le_of_backwardExplicitRhs`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.isBigO_stateSol_sub_target_of_backwardExplicitRhs`,
  `HopfieldNetwork.isBigO_sq_stateSol_sub_target_of_backwardExplicitRhs`:
  uniform `O(T³)` (hence `O(T²)`) endpoint error estimates for explicit backward synthesis.
* `Papers.arxiv_2410_17199.HopfieldNetwork.backwardStepExplicitRhs`,
  `HopfieldNetwork.isBigO_stepStateSol_sub_target_of_backwardStepExplicitRhs`,
  `HopfieldNetwork.isBigO_sq_stepStateSol_sub_target_of_backwardStepExplicitRhs`,
  `HopfieldNetwork.exists_piecewiseControl_isBigO_sub_target_of_backwardStepExplicitRhs`:
  repaired two-piece step-control explicit backward synthesis.
* `Papers.arxiv_2410_17199.linearNetwork_spectralNonResonance_const`,
  `Papers.arxiv_2410_17199.exists_forward_spectralNonResonance_and_not_backward`,
  `Papers.arxiv_2410_17199.exists_backward_spectralNonResonance_and_not_forward`:
  linear uniformity and 1D `tanh` asymmetry witnesses for `rmk:complementarity of the synthesis`.

## Source correspondence

* `tamekue2024control.tex` (`arXiv:2410.17199v2`):
  * `\label{thm:endpoint error of the backward nominal-state synthesis control}` (L690–699):
    `norm_stateSol_sub_target_le_of_backwardExplicitRhs`,
    `isBigO_stateSol_sub_target_of_backwardExplicitRhs`,
    `isBigO_sq_stateSol_sub_target_of_backwardExplicitRhs`.
  * `\label{thm:backward nominal-state synthesis step function}` (L716–733):
    `backwardStepExplicitRhs`, `backwardStepExplicitRhs_eq_backwardExplicitRhs_flow`,
    `isBigO_stepStateSol_sub_target_of_backwardStepExplicitRhs`,
    `isBigO_sq_stepStateSol_sub_target_of_backwardStepExplicitRhs`,
    `exists_piecewiseControl_isBigO_sub_target_of_backwardStepExplicitRhs`.
  * `\label{rmk:complementarity of the synthesis}` (L736–742):
    `linearNetwork_spectralNonResonance_const`,
    `exists_forward_spectralNonResonance_and_not_backward`,
    `exists_backward_spectralNonResonance_and_not_forward`.

## Formalization Notes

* In `\label{thm:endpoint error of the backward nominal-state synthesis control}` (L690–699), a
  fixed target `x¹ ≠ x⁰` makes `‖B ū‖` grow as `T⁻¹` and breaks the `O(T³)` remainder estimate
  for nonlinear drifts; under `O(T)` target shifts `‖x₁ T - φ_T(x₀)‖ ≤ C T`, the endpoint error
  is `O(T³)` (hence `O(T²)`).
* In `\label{thm:backward nominal-state synthesis step function}` (L716–733), the step-control
  equation at L720 and the accompanying spectral condition erroneously use `V_T(x¹) = DN(ψ_T(x¹))`
  and `ψ_T(x¹) - x⁰`; since control acts only on `(T - τ, T]` starting from `φ_{T - τ}(x₀)`, the
  repaired equation uses `V_τ(x¹) = DN(ψ_τ(x¹))` and `ψ_τ(x¹) - φ_{T - τ}(x₀)`.
-/

open Asymptotics Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

public section

namespace Papers.arxiv_2410_17199

section InverseFlowLinearizationAndBounds

variable {d k : ℕ} (net : HopfieldNetwork d k)

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  exact (sq_lt_sq₀ (Real.exp_nonneg _) (by norm_num)).mp hsq

private lemma driftLipschitzConst_mul_le_half [NeZero d] {T : ℝ}
    (hT1 : T ≤ 1 / (2 * net.driftLipschitzConst)) :
    net.driftLipschitzConst * T ≤ 1 / 2 := by
  have hΛpos := net.driftLipschitzConst_pos
  have h2 := (le_div_iff₀' (by positivity : 0 < 2 * net.driftLipschitzConst)).mp hT1
  linarith

private lemma exp_drift_mul_le_two [NeZero d] {T : ℝ}
    (hT1 : T ≤ 1 / (2 * net.driftLipschitzConst)) :
    Real.exp (net.driftLipschitzConst * T) ≤ 2 :=
  (Real.exp_le_exp.mpr (driftLipschitzConst_mul_le_half net hT1)).trans exp_half_lt_two.le

private lemma norm_smul_fderiv_drift_le [NeZero d] {T : ℝ} (hT0 : 0 ≤ T)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖T • fderiv ℝ net.drift y‖ ≤ net.driftLipschitzConst * T := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hT0]
  exact (mul_le_mul_of_nonneg_left (net.norm_fderiv_drift_le y) hT0).trans_eq (mul_comm _ _)

private lemma norm_smul_fderiv_drift_le_half [NeZero d] {T : ℝ} (hT0 : 0 ≤ T)
    (hT1 : T ≤ 1 / (2 * net.driftLipschitzConst)) (y : EuclideanSpace ℝ (Fin d)) :
    ‖T • fderiv ℝ net.drift y‖ ≤ 1 / 2 :=
  (norm_smul_fderiv_drift_le net hT0 y).trans (driftLipschitzConst_mul_le_half net hT1)

private lemma norm_oneSubExpNeg_sub_linear_le [NeZero d] {T : ℝ} (hT0 : 0 ≤ T)
    (hT1 : T ≤ 1 / (2 * net.driftLipschitzConst)) (y : EuclideanSpace ℝ (Fin d)) :
    ‖oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift y)) -
        (1 + (1 / 2 : ℝ) • (T • fderiv ℝ net.drift y))‖ ≤
      net.driftLipschitzConst ^ 2 * Real.exp 1 * T ^ 2 := by
  have hZ := norm_smul_fderiv_drift_le net hT0 y
  have h1 : ‖T • fderiv ℝ net.drift y‖ ≤ 1 :=
    (hZ.trans (driftLipschitzConst_mul_le_half net hT1)).trans (by norm_num)
  exact ((norm_oneSubExpNegDivSelf_neg_sub_one_add_half_le h1).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hZ 2)
      (Real.exp_pos 1).le)).trans_eq (by ring)

private lemma norm_oneSubExpPos_sub_linear_le [NeZero d] {T : ℝ} (hT0 : 0 ≤ T)
    (hT1 : T ≤ 1 / (2 * net.driftLipschitzConst)) (y : EuclideanSpace ℝ (Fin d)) :
    ‖oneSubExpNegDivSelf ℝ (T • fderiv ℝ net.drift y) -
        (1 - (1 / 2 : ℝ) • (T • fderiv ℝ net.drift y))‖ ≤
      net.driftLipschitzConst ^ 2 * Real.exp 1 * T ^ 2 := by
  have hZ := norm_smul_fderiv_drift_le net hT0 y
  have h1 : ‖T • fderiv ℝ net.drift y‖ ≤ 1 :=
    (hZ.trans (driftLipschitzConst_mul_le_half net hT1)).trans (by norm_num)
  exact ((norm_oneSubExpNegDivSelf_sub_one_add_half_le h1).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hZ 2)
      (Real.exp_pos 1).le)).trans_eq (by ring)

private lemma norm_flow_sub_le [NeZero d] (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖net.flow t x - net.flow t y‖ ≤ Real.exp (net.driftLipschitzConst * |t|) * ‖x - y‖ := by
  have hlip := (TauCeti.lipschitzWith_flowOfLipschitz net.lipschitzWith_drift_base t).dist_le_mul
    x y
  have hK : ((‖net.decayMatrix‖ + ‖net.W‖).toNNReal : ℝ) = net.driftLipschitzConst := by
    rw [Real.coe_toNNReal _ (add_nonneg (norm_nonneg _) (norm_nonneg _)), net.norm_decayMatrix,
      HopfieldNetwork.driftLipschitzConst_def]
  rw [← HopfieldNetwork.flow_def, dist_eq_norm, dist_eq_norm,
    Real.coe_toNNReal _ (Real.exp_pos _).le, hK] at hlip
  exact hlip

private lemma norm_invFlow_sub_le [NeZero d] (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖net.invFlow t x - net.invFlow t y‖ ≤ Real.exp (net.driftLipschitzConst * |t|) * ‖x - y‖ := by
  simpa only [HopfieldNetwork.invFlow_def, abs_neg] using norm_flow_sub_le net (-t) x y

private lemma norm_invFlow_le [NeZero d] (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖net.invFlow t y‖ ≤ Real.exp (net.driftLipschitzConst * |t|) * ‖y‖ := by
  simpa only [HopfieldNetwork.invFlow_def, abs_neg] using net.norm_flow_le (-t) y

/-- Second-order linearization error for `fderiv ℝ (net.invFlow T) y` around
`Id - T • DN(ψ_T(y))` (`0 ≤ T`). -/
theorem HopfieldNetwork.norm_fderiv_invFlow_sub_linear_le [NeZero d] {T : ℝ} (hT : 0 ≤ T)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (net.invFlow T) y -
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
          T • fderiv ℝ net.drift (net.invFlow T y))‖ ≤
      (net.secondDerivBound * net.driftLipschitzConst *
          Real.exp (2 * net.driftLipschitzConst * T) * ‖y‖ +
        net.driftLipschitzConst ^ 2 * Real.exp (net.driftLipschitzConst * T)) * T ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let Λ := net.driftLipschitzConst
  let Λ₁ := net.secondDerivBound
  let V := fderiv ℝ net.drift (net.invFlow T y)
  have hΛ : 0 ≤ Λ := net.driftLipschitzConst_pos.le
  have hΛ₁ : 0 ≤ Λ₁ := net.secondDerivBound_nonneg
  have hcont_f : Continuous fun s : ℝ ↦
      (fderiv ℝ net.drift (net.invFlow s y)).comp (fderiv ℝ (net.invFlow s) y) :=
    (net.continuous_fderiv_drift.comp
      ((net.contDiff_invFlow_time y).continuous)).clm_comp (net.continuous_fderiv_invFlow y)
  have hvar : ∀ t : ℝ, fderiv ℝ (net.invFlow t) y = ContinuousLinearMap.id ℝ E -
      ∫ s in (0 : ℝ)..t,
        (fderiv ℝ net.drift (net.invFlow s y)).comp (fderiv ℝ (net.invFlow s) y) := fun t ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ net.hasDerivAt_fderiv_invFlow y s) (hcont_f.neg.intervalIntegrable 0 t)
    rw [net.fderiv_invFlow_zero y, intervalIntegral.integral_neg] at hftc
    exact (eq_add_of_sub_eq hftc.symm).trans (by abel)
  have hdiff_eq : fderiv ℝ (net.invFlow T) y - (ContinuousLinearMap.id ℝ E - T • V) =
      -(∫ s in (0 : ℝ)..T,
        ((fderiv ℝ net.drift (net.invFlow s y)).comp (fderiv ℝ (net.invFlow s) y) - V)) := by
    have hTV : T • V = ∫ _s in (0 : ℝ)..T, V := by simp [intervalIntegral.integral_const]
    rw [hvar T, hTV,
      intervalIntegral.integral_sub (hcont_f.intervalIntegrable 0 T) intervalIntegrable_const]
    abel
  let C : ℝ := (Λ₁ * Λ * Real.exp (2 * Λ * T) * ‖y‖ + Λ ^ 2 * Real.exp (Λ * T)) * T
  have hint_bd : ∀ s ∈ uIoc (0 : ℝ) T,
      ‖(fderiv ℝ net.drift (net.invFlow s y)).comp (fderiv ℝ (net.invFlow s) y) - V‖ ≤ C := by
    intro s hs
    rw [uIoc_of_le hT] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hsT : s ≤ T := hs.2
    have hinv_diff : ‖net.invFlow T y - net.invFlow s y‖ ≤ Λ * Real.exp (Λ * T) * ‖y‖ * T := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ net.hasDerivAt_invFlow y r)
        ((net.lipschitzWith_drift_base.continuous.comp
          (net.contDiff_invFlow_time y).continuous).neg.intervalIntegrable s T)
      rw [← hftc]
      have hbd_r : ∀ r ∈ uIoc s T,
          ‖-net.drift (net.invFlow r y)‖ ≤ Λ * Real.exp (Λ * T) * ‖y‖ := fun r hr ↦ by
        rw [uIoc_of_le hsT] at hr
        have hlip := net.lipschitzWith_drift.dist_le_mul (net.invFlow r y) 0
        rw [net.drift_zero, dist_zero_right, dist_zero_right, Real.coe_toNNReal _ hΛ] at hlip
        have hfl : ‖net.invFlow r y‖ ≤ Real.exp (Λ * T) * ‖y‖ :=
          (norm_invFlow_le net r y).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (hs0.trans hr.1.le)]; exact hr.2)
              hΛ)) (norm_nonneg _))
        rw [norm_neg]
        exact hlip.trans ((mul_le_mul_of_nonneg_left hfl hΛ).trans_eq (by ring))
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd_r).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hsT)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hDN_diff :
        ‖fderiv ℝ net.drift (net.invFlow s y) - V‖ ≤ Λ₁ * (Λ * Real.exp (Λ * T) * ‖y‖ * T) :=
      (Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z _ ↦ net.differentiable_fderiv_drift z)
        (fun z _ ↦ net.norm_fderiv_fderiv_drift_le z)
        convex_univ (mem_univ (net.invFlow T y)) (mem_univ (net.invFlow s y))).trans
        (mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev] using hinv_diff) hΛ₁)
    have hDψ_s : ‖fderiv ℝ (net.invFlow s) y‖ ≤ Real.exp (Λ * T) :=
      (net.norm_fderiv_invFlow_le s y).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hs0]; exact hsT) hΛ))
    have hDψ_diff :
        ‖fderiv ℝ (net.invFlow s) y - ContinuousLinearMap.id ℝ E‖ ≤ Λ * Real.exp (Λ * T) * T := by
      rw [hvar s, sub_sub_cancel_left, norm_neg]
      have hbd_r : ∀ r ∈ uIoc (0 : ℝ) s,
          ‖(fderiv ℝ net.drift (net.invFlow r y)).comp (fderiv ℝ (net.invFlow r) y)‖ ≤
            Λ * Real.exp (Λ * T) := fun r hr ↦ by
        rw [uIoc_of_le hs0] at hr
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
          (net.norm_fderiv_drift_le _) ((net.norm_fderiv_invFlow_le r y).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (by rw [abs_of_nonneg hr.1.le]; exact hr.2.trans hsT) hΛ)))
          (norm_nonneg _) hΛ)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd_r).trans ?_
      rw [sub_zero, abs_of_nonneg hs0]
      exact mul_le_mul_of_nonneg_left hsT (by positivity)
    rw [show (fderiv ℝ net.drift (net.invFlow s y)).comp (fderiv ℝ (net.invFlow s) y) - V =
        (fderiv ℝ net.drift (net.invFlow s y) - V).comp (fderiv ℝ (net.invFlow s) y) +
          V.comp (fderiv ℝ (net.invFlow s) y - ContinuousLinearMap.id ℝ E) by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.comp_id]; abel]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(fderiv ℝ net.drift (net.invFlow s y) - V).comp (fderiv ℝ (net.invFlow s) y)‖ ≤
        Λ₁ * Λ * Real.exp (2 * Λ * T) * ‖y‖ * T :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hDN_diff hDψ_s (norm_nonneg _) (by positivity)).trans_eq (by
          rw [show 2 * Λ * T = Λ * T + Λ * T by ring, Real.exp_add]; ring))
    have h2 : ‖V.comp (fderiv ℝ (net.invFlow s) y - ContinuousLinearMap.id ℝ E)‖ ≤
        Λ ^ 2 * Real.exp (Λ * T) * T :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (net.norm_fderiv_drift_le _) hDψ_diff (norm_nonneg _) hΛ).trans_eq (by ring))
    exact (add_le_add h1 h2).trans_eq (by dsimp only [C]; ring)
  rw [hdiff_eq, norm_neg]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hint_bd).trans ?_
  rw [sub_zero, abs_of_nonneg hT]
  exact le_of_eq (by dsimp only [C]; ring)

/-- Order-`T³` operator cancellation between `(T • g(-T V_T)) ∘ Dψ_T(y)` and `T • g(T V_T)`. -/
theorem HopfieldNetwork.norm_oneSubExp_neg_comp_fderiv_invFlow_sub_oneSubExp_le [NeZero d]
    {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ min 1 (1 / (2 * net.driftLipschitzConst)))
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖(T • oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift (net.invFlow T y)))).comp
          (fderiv ℝ (net.invFlow T) y) -
        T • oneSubExpNegDivSelf ℝ (T • fderiv ℝ net.drift (net.invFlow T y))‖ ≤
      ((2 * net.secondDerivBound * net.driftLipschitzConst * ‖y‖ +
          6 * net.driftLipschitzConst ^ 2) * Real.exp 1) * T ^ 3 := by
  let E := EuclideanSpace ℝ (Fin d)
  let Λ := net.driftLipschitzConst
  let Λ₁ := net.secondDerivBound
  let V := fderiv ℝ net.drift (net.invFlow T y)
  let Z := T • V
  let Dψ := fderiv ℝ (net.invFlow T) y
  let gM := oneSubExpNegDivSelf ℝ (-Z)
  let gP := oneSubExpNegDivSelf ℝ Z
  have hΛ : 0 < Λ := net.driftLipschitzConst_pos
  have hΛ₁ : 0 ≤ Λ₁ := net.secondDerivBound_nonneg
  have hT_inv : T ≤ 1 / (2 * Λ) := hT1.trans (min_le_right _ _)
  have h2ΛT : 2 * Λ * T ≤ 1 := by linarith [driftLipschitzConst_mul_le_half net hT_inv]
  have hZ_le : ‖Z‖ ≤ Λ * T := norm_smul_fderiv_drift_le net hT0 (net.invFlow T y)
  have hZ_half : ‖Z‖ ≤ 1 / 2 := norm_smul_fderiv_drift_le_half net hT0 hT_inv (net.invFlow T y)
  have hDψ_le : ‖Dψ‖ ≤ 2 :=
    (net.norm_fderiv_invFlow_le T y).trans
      (by rw [abs_of_nonneg hT0]; exact exp_drift_mul_le_two net hT_inv)
  let rM := gM - (1 + (1 / 2 : ℝ) • Z)
  let rP := gP - (1 - (1 / 2 : ℝ) • Z)
  let Rψ := Dψ - (1 - Z)
  have hrM : ‖rM‖ ≤ Λ ^ 2 * Real.exp 1 * T ^ 2 :=
    norm_oneSubExpNeg_sub_linear_le net hT0 hT_inv (net.invFlow T y)
  have hrP : ‖rP‖ ≤ Λ ^ 2 * Real.exp 1 * T ^ 2 :=
    norm_oneSubExpPos_sub_linear_le net hT0 hT_inv (net.invFlow T y)
  have hRψ : ‖Rψ‖ ≤ ((Λ₁ * Λ * ‖y‖ + Λ ^ 2) * Real.exp 1) * T ^ 2 := by
    have hfl := net.norm_fderiv_invFlow_sub_linear_le hT0 y
    change ‖Rψ‖ ≤ (Λ₁ * Λ * Real.exp (2 * Λ * T) * ‖y‖ + Λ ^ 2 * Real.exp (Λ * T)) * T ^ 2
      at hfl
    have he2 : Real.exp (2 * Λ * T) ≤ Real.exp 1 := Real.exp_le_exp.mpr h2ΛT
    have he1 : Real.exp (Λ * T) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hΛ.le])
    refine hfl.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg T))
    calc Λ₁ * Λ * Real.exp (2 * Λ * T) * ‖y‖ + Λ ^ 2 * Real.exp (Λ * T)
        ≤ Λ₁ * Λ * Real.exp 1 * ‖y‖ + Λ ^ 2 * Real.exp 1 := by gcongr
      _ = (Λ₁ * Λ * ‖y‖ + Λ ^ 2) * Real.exp 1 := by ring
  have hid_eq : gM * Dψ - gP =
      -(1 / 2 : ℝ) • (Z * Z) + (1 + (1 / 2 : ℝ) • Z) * Rψ + rM * Dψ - rP := by
    have hgM : gM = 1 + (1 / 2 : ℝ) • Z + rM := by simp [rM]
    have hgP : gP = 1 - (1 / 2 : ℝ) • Z + rP := by simp [rP]
    have hDψ_eq : Dψ = 1 - Z + Rψ := by simp [Rψ]
    have hcross : (1 + (1 / 2 : ℝ) • Z) * (1 - Z) - (1 - (1 / 2 : ℝ) • Z) =
        -(1 / 2 : ℝ) • (Z * Z) := by
      simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, neg_smul]; module
    rw [hgM, hgP, add_mul, hDψ_eq, mul_add _ (1 - Z) Rψ, ← hDψ_eq]
    calc (1 + (1 / 2 : ℝ) • Z) * (1 - Z) + (1 + (1 / 2 : ℝ) • Z) * Rψ + rM * Dψ -
            (1 - (1 / 2 : ℝ) • Z + rP)
        = ((1 + (1 / 2 : ℝ) • Z) * (1 - Z) - (1 - (1 / 2 : ℝ) • Z)) +
            (1 + (1 / 2 : ℝ) • Z) * Rψ + rM * Dψ - rP := by abel
      _ = _ := by rw [hcross]
  have h1 : ‖-(1 / 2 : ℝ) • (Z * Z)‖ ≤ (1 / 2 : ℝ) * Λ ^ 2 * Real.exp 1 * T ^ 2 := by
    have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)]
    have hZZ : ‖Z * Z‖ ≤ (Λ * T) ^ 2 :=
      (norm_mul_le Z Z).trans ((mul_le_mul hZ_le hZ_le (norm_nonneg _) (by positivity)).trans_eq
        (sq _).symm)
    nlinarith [sq_nonneg Λ, sq_nonneg T]
  have hlin_norm : ‖1 + (1 / 2 : ℝ) • Z‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    have h1n : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le (𝕜 := ℝ)
    have hsn : ‖(1 / 2 : ℝ) • Z‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    linarith
  have h2 : ‖(1 + (1 / 2 : ℝ) • Z) * Rψ‖ ≤
      2 * ((Λ₁ * Λ * ‖y‖ + Λ ^ 2) * Real.exp 1) * T ^ 2 :=
    (norm_mul_le _ _).trans
      ((mul_le_mul hlin_norm hRψ (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  have h3 : ‖rM * Dψ‖ ≤ 2 * Λ ^ 2 * Real.exp 1 * T ^ 2 :=
    (norm_mul_le _ _).trans
      ((mul_le_mul hrM hDψ_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hdiff_mul : ‖gM * Dψ - gP‖ ≤ ((2 * Λ₁ * Λ * ‖y‖ + 6 * Λ ^ 2) * Real.exp 1) * T ^ 2 := by
    rw [hid_eq]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h1 h2)) h3)) hrP).trans ?_
    nlinarith [mul_nonneg (Real.exp_pos 1).le (mul_nonneg (sq_nonneg Λ) (sq_nonneg T))]
  have hrew : (T • gM).comp Dψ - T • gP = T • (gM * Dψ - gP) := by
    rw [ContinuousLinearMap.smul_comp, smul_sub]; rfl
  rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_nonneg hT0]
  exact (mul_le_mul_of_nonneg_left hdiff_mul hT0).trans_eq (by ring)

/-- Uniform small-time bound `‖backwardExplicitRhs T x₀ x₁‖ ≤ (2 / T) * ‖invFlow T x₁ - x₀‖`
for `0 < T ≤ 1 / (2 * Λ)`. -/
theorem HopfieldNetwork.norm_backwardExplicitRhs_le [NeZero d] {T : ℝ} (hT0 : 0 < T)
    (hT1 : T ≤ 1 / (2 * net.driftLipschitzConst))
    (x₀ x₁ : EuclideanSpace ℝ (Fin d))
    (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow T x₁)) T) :
    ‖net.backwardExplicitRhs T x₀ x₁‖ ≤ 2 / T * ‖net.invFlow T x₁ - x₀‖ := by
  have hinv : ‖Ring.inverse (oneSubExpNegDivSelf ℝ
      (T • fderiv ℝ net.drift (net.invFlow T x₁)))‖ ≤ 2 :=
    norm_ringInverse_oneSubExpNegDivSelf_le_of_norm_one_le
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ))
      (norm_smul_fderiv_drift_le_half net hT0.le hT1 (net.invFlow T x₁))
  rw [net.backwardExplicitRhs_def,
    net.ringInverse_one_sub_exp_neg_comp_fderiv_drift hT0 hT1 hspec]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT0)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hinv (inv_pos.mpr hT0).le).trans_eq (by ring)) (norm_nonneg _)

/-- Flow-difference small-time bound `‖backwardExplicitRhs T x₀ x₁‖ ≤ (4 / T) * ‖x₁ - flow T x₀‖`
for `0 < T ≤ 1 / (2 * Λ)`. -/
theorem HopfieldNetwork.norm_backwardExplicitRhs_le_flow [NeZero d] {T : ℝ} (hT0 : 0 < T)
    (hT1 : T ≤ 1 / (2 * net.driftLipschitzConst))
    (x₀ x₁ : EuclideanSpace ℝ (Fin d))
    (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow T x₁)) T) :
    ‖net.backwardExplicitRhs T x₀ x₁‖ ≤ 4 / T * ‖x₁ - net.flow T x₀‖ := by
  have hexp : Real.exp (net.driftLipschitzConst * |T|) ≤ 2 := by
    rw [abs_of_pos hT0]; exact exp_drift_mul_le_two net hT1
  have hdiff : ‖net.invFlow T x₁ - x₀‖ ≤ 2 * ‖x₁ - net.flow T x₀‖ := by
    rw [show net.invFlow T x₁ - x₀ = net.invFlow T x₁ - net.invFlow T (net.flow T x₀) by
      rw [net.invFlow_flow]]
    exact (norm_invFlow_sub_le net T x₁ (net.flow T x₀)).trans
      (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
  exact ((net.norm_backwardExplicitRhs_le hT0 hT1 x₀ x₁ hspec).trans
    (mul_le_mul_of_nonneg_left hdiff (by positivity))).trans_eq (by ring)

/-- Uniform small-time operator bound `‖backwardSynthOp T x₁‖ ≤ 2 * exp (Λ * T) / T` for
`0 < T ≤ 1 / (2 * Λ)`. -/
theorem HopfieldNetwork.norm_backwardSynthOp_le [NeZero d] {T : ℝ} (hT0 : 0 < T)
    (hT1 : T ≤ 1 / (2 * net.driftLipschitzConst)) (x₁ : EuclideanSpace ℝ (Fin d))
    (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow T x₁)) T) :
    ‖net.backwardSynthOp T x₁‖ ≤ 2 * Real.exp (net.driftLipschitzConst * T) / T := by
  have hDφ : ‖fderiv ℝ (net.flow T) (net.invFlow T x₁)‖ ≤
      Real.exp (net.driftLipschitzConst * T) := by
    simpa only [abs_of_pos hT0] using net.norm_fderiv_flow_le T (net.invFlow T x₁)
  have hE := net.norm_ringInverse_exp_sub_one_comp_fderiv_drift_le hT0 hT1 hspec
  rw [net.backwardSynthOp_def]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hDφ hE (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring))

/-- Asymptotic order `‖B_T(x¹)‖ = O(T⁻¹)` as `T → 0⁺`. -/
theorem HopfieldNetwork.isBigO_norm_backwardSynthOp (x₁ : EuclideanSpace ℝ (Fin d))
    (hspec : ∀ᶠ T in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow T x₁)) T) :
    (fun T ↦ ‖net.backwardSynthOp T x₁‖) =O[𝓝[>] 0] (fun T ↦ T⁻¹) := by
  rcases eq_or_ne d 0 with rfl | hd
  · refine Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.of_forall fun T ↦ ?_)
    have h0 : net.backwardSynthOp T x₁ = 0 := Subsingleton.elim _ _
    simp [h0]
  · have : NeZero d := ⟨hd⟩
    have hΛpos := net.driftLipschitzConst_pos
    have hmem : Ioc 0 (1 / (2 * net.driftLipschitzConst)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioc_mem_nhdsGT (by positivity)
    refine Asymptotics.IsBigO.of_bound 4 ?_
    filter_upwards [hspec, eventually_mem_set.mpr hmem] with T hsp hT
    have hbd := net.norm_backwardSynthOp_le hT.1 hT.2 x₁ hsp
    have hexp := exp_drift_mul_le_two net hT.2
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hT.1)]
    have hnum : 2 * Real.exp (net.driftLipschitzConst * T) ≤ 4 := by linarith
    exact (hbd.trans (div_le_div_of_nonneg_right hnum hT.1.le)).trans_eq (by ring)

end InverseFlowLinearizationAndBounds

section BackwardExplicitEndpointError

variable {d k : ℕ} (net : HopfieldNetwork d k)

private lemma oneSubExp_apply_backwardExplicitRhs {d k : ℕ} (net : HopfieldNetwork d k)
    [NeZero d] {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1 / (2 * net.driftLipschitzConst))
    (x₀ x₁ : EuclideanSpace ℝ (Fin d))
    (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow T x₁)) T) :
    (T • oneSubExpNegDivSelf ℝ (T • fderiv ℝ net.drift (net.invFlow T x₁)))
        (net.backwardExplicitRhs T x₀ x₁) = net.invFlow T x₁ - x₀ := by
  let g := oneSubExpNegDivSelf ℝ (T • fderiv ℝ net.drift (net.invFlow T x₁))
  have hg_unit : IsUnit g := isUnit_oneSubExpNegDivSelf_of_norm_le_half
    (norm_smul_fderiv_drift_le_half net hT0.le hT1 (net.invFlow T x₁))
  rw [net.backwardExplicitRhs_def,
    net.ringInverse_one_sub_exp_neg_comp_fderiv_drift hT0 hT1 hspec]
  change ((T • g) * (T⁻¹ • Ring.inverse g)) (net.invFlow T x₁ - x₀) = net.invFlow T x₁ - x₀
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hT0.ne', Ring.mul_inverse_cancel g hg_unit, one_smul]
  rfl

private lemma isBigO_sq_of_isBigO_cube {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : f =O[𝓝[>] 0] (fun T ↦ T ^ 3)) : f =O[𝓝[>] 0] (fun T ↦ T ^ 2) := by
  refine hf.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)] with T hT
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hT.1.le 3),
    abs_of_nonneg (sq_nonneg T)]
  nlinarith [sq_nonneg T, hT.1, hT.2]

/-- Uniform `K * T³` explicit endpoint error estimate for `backwardExplicitRhs` when
`‖x₀‖ ≤ R` and `‖x₁ - flow T x₀‖ ≤ C₀ * T`. -/
theorem HopfieldNetwork.norm_stateSol_sub_target_le_of_backwardExplicitRhs [NeZero d]
    {R C₀ : ℝ} (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {T : ℝ}, T ∈ Ioc 0 (min 1 (1 / (2 * net.driftLipschitzConst))) →
        ∀ {x₀ x₁ : EuclideanSpace ℝ (Fin d)}, ‖x₀‖ ≤ R → ‖x₁ - net.flow T x₀‖ ≤ C₀ * T →
          SpectralNonResonance
            (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow T x₁)) T →
          ∀ {u : EuclideanSpace ℝ (Fin k)}, inputOp net.B u = net.backwardExplicitRhs T x₀ x₁ →
            ‖net.stateSol u T x₀ - x₁‖ ≤ K * T ^ 3 := by
  let Λ := net.driftLipschitzConst
  let Λ₁ := net.secondDerivBound
  have hΛpos : 0 < Λ := net.driftLipschitzConst_pos
  have hΛ₁ : 0 ≤ Λ₁ := net.secondDerivBound_nonneg
  let C_lin := (2 * Λ₁ * Λ * (2 * R + 8 * C₀) + 6 * Λ ^ 2) * Real.exp 1
  let C_diff := 5 * Λ₁ * C₀ + 2 * Λ ^ 2 * Real.exp 1
  let C_zeta := Λ₁ * (Λ * R + 8 * C₀) * Real.exp 2
  refine ⟨8 * (C_lin + C_diff + C_zeta) * C₀, by positivity, ?_⟩
  intro T hT x₀ x₁ hx₀ hx₁ hspec u hu
  have hT0 : 0 < T := hT.1
  have hT_le1 : T ≤ 1 := hT.2.trans (min_le_left _ _)
  have hT_inv : T ≤ 1 / (2 * Λ) := hT.2.trans (min_le_right _ _)
  have h2ΛT : 2 * Λ * T ≤ 1 := by linarith [driftLipschitzConst_mul_le_half net hT_inv]
  have hexp_half : Real.exp (Λ * T) ≤ 2 := exp_drift_mul_le_two net hT_inv
  have hBu : ‖inputOp net.B u‖ ≤ 4 * C₀ := by
    rw [hu]
    refine (net.norm_backwardExplicitRhs_le_flow hT0 hT_inv x₀ x₁ hspec).trans ?_
    refine (mul_le_mul_of_nonneg_left hx₁ (by positivity)).trans_eq ?_
    field_simp [hT0.ne']
  have hsol_bd : ‖net.stateSol u T x₀‖ ≤ 2 * R + 8 * C₀ := by
    rw [net.stateSol_forward_representation_final u x₀ T]
    have hfl : ‖net.flow T x₀‖ ≤ 2 * R :=
      (net.norm_flow_le_of_nonneg hT0.le x₀).trans
        (mul_le_mul hexp_half hx₀ (norm_nonneg _) (by norm_num))
    have hint_bd : ∀ s ∈ uIoc (0 : ℝ) T,
        ‖fderiv ℝ (net.flow (T - s)) (net.stateSol u s x₀) (inputOp net.B u)‖ ≤ 8 * C₀ := by
      intro s hs
      rw [uIoc_of_le hT0.le] at hs
      have hTs : |T - s| ≤ T := by rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1]
      have hDφ : ‖fderiv ℝ (net.flow (T - s)) (net.stateSol u s x₀)‖ ≤ 2 :=
        (net.norm_fderiv_flow_le (T - s) _).trans
          ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hTs hΛpos.le)).trans hexp_half)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul hDφ hBu (norm_nonneg _) (by norm_num)).trans_eq (by ring))
    have hint : ‖∫ s in (0 : ℝ)..T,
        fderiv ℝ (net.flow (T - s)) (net.stateSol u s x₀) (inputOp net.B u)‖ ≤ 8 * C₀ := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hint_bd).trans ?_
      rw [sub_zero, abs_of_pos hT0]
      exact mul_le_of_le_one_right (by positivity) hT_le1
    exact (norm_add_le _ _).trans (add_le_add hfl hint)
  let y_x := net.invFlow T (net.stateSol u T x₀)
  let y_T := net.invFlow T x₁
  let V_x := fderiv ℝ net.drift y_x
  let V_T := fderiv ℝ net.drift y_T
  let P_x := fderiv ℝ (net.invFlow T) (net.stateSol u T x₀)
  let gM_x := oneSubExpNegDivSelf ℝ (-(T • V_x))
  let gP_x := oneSubExpNegDivSelf ℝ (T • V_x)
  let gP_T := oneSubExpNegDivSelf ℝ (T • V_T)
  have hyx_sub_x₀ : y_x - x₀ =
      ((T • gM_x).comp P_x) (inputOp net.B u) - net.backwardZeta u T x₀ (inputOp net.B u) := by
    have hrep := congrArg (net.invFlow T) (net.stateSol_backward_expansion_oneSubExp u T x₀)
    rw [net.invFlow_flow] at hrep
    change y_x = x₀ + ((T • gM_x).comp P_x) (inputOp net.B u) -
      net.backwardZeta u T x₀ (inputOp net.B u) at hrep
    rw [hrep]; abel
  have hyT_sub_x₀ : y_T - x₀ = (T • gP_T) (inputOp net.B u) := by
    rw [hu]; exact (oneSubExp_apply_backwardExplicitRhs net hT0 hT_inv x₀ x₁ hspec).symm
  have hy_sub : y_x - y_T =
      (((T • gM_x).comp P_x) - T • gP_x) (inputOp net.B u) +
        (T • gP_x - T • gP_T) (inputOp net.B u) - net.backwardZeta u T x₀ (inputOp net.B u) := by
    rw [show y_x - y_T = (y_x - x₀) - (y_T - x₀) by abel, hyx_sub_x₀, hyT_sub_x₀]
    simp only [sub_apply]; abel
  have hyx_bd : ‖y_x - x₀‖ ≤ 8 * C₀ * T := by
    have hcont : Continuous fun r : ℝ ↦
        fderiv ℝ (net.invFlow r) (net.stateSol u r x₀) (inputOp net.B u) :=
      (net.continuous_uncurry_fderiv_invFlow.comp
        (continuous_id.prodMk (net.continuous_stateSol u x₀))).clm_apply continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ net.hasDerivAt_invFlow_stateSol u x₀ r) (hcont.intervalIntegrable 0 T)
    simp only [net.invFlow_zero, net.stateSol_zero_time] at hftc
    change ∫ r in (0 : ℝ)..T,
        fderiv ℝ (net.invFlow r) (net.stateSol u r x₀) (inputOp net.B u) = y_x - x₀ at hftc
    rw [← hftc]
    have hbd_r : ∀ r ∈ uIoc (0 : ℝ) T,
        ‖fderiv ℝ (net.invFlow r) (net.stateSol u r x₀) (inputOp net.B u)‖ ≤ 8 * C₀ := by
      intro r hr
      rw [uIoc_of_le hT0.le] at hr
      have hDψ : ‖fderiv ℝ (net.invFlow r) (net.stateSol u r x₀)‖ ≤ 2 :=
        (net.norm_fderiv_invFlow_le r _).trans (by
          rw [abs_of_pos hr.1]
          exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hΛpos.le)).trans hexp_half)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul hDψ hBu (norm_nonneg _) (by norm_num)).trans_eq (by ring))
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd_r).trans ?_
    rw [sub_zero, abs_of_pos hT0]
  have hyT_bd : ‖y_T - x₀‖ ≤ 2 * C₀ * T := by
    rw [show y_T - x₀ = net.invFlow T x₁ - net.invFlow T (net.flow T x₀) by rw [net.invFlow_flow]]
    refine (norm_invFlow_sub_le net T x₁ (net.flow T x₀)).trans ?_
    rw [abs_of_pos hT0]
    exact (mul_le_mul hexp_half hx₁ (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hy_diff_T : ‖y_x - y_T‖ ≤ 10 * C₀ * T := by
    rw [show y_x - y_T = (y_x - x₀) - (y_T - x₀) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add hyx_bd hyT_bd).trans_eq (by ring))
  have hV_diff : ‖V_x - V_T‖ ≤ 10 * Λ₁ * C₀ * T :=
    (Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ ↦ net.differentiable_fderiv_drift z) (fun z _ ↦ net.norm_fderiv_fderiv_drift_le z)
      convex_univ (mem_univ y_T) (mem_univ y_x)).trans
      ((mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev] using hy_diff_T) hΛ₁).trans_eq
        (by ring))
  have hlin : ‖((T • gM_x).comp P_x) - T • gP_x‖ ≤ C_lin * T ^ 3 := by
    refine (net.norm_oneSubExp_neg_comp_fderiv_invFlow_sub_oneSubExp_le hT0.le hT.2
      (net.stateSol u T x₀)).trans ?_
    dsimp only [C_lin]; gcongr
  have hdiff : ‖T • gP_x - T • gP_T‖ ≤ C_diff * T ^ 3 := by
    let r_x := gP_x - (1 - (1 / 2 : ℝ) • (T • V_x))
    let r_T := gP_T - (1 - (1 / 2 : ℝ) • (T • V_T))
    have hsmul_r : ∀ {r : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)},
        ‖r‖ ≤ Λ ^ 2 * Real.exp 1 * T ^ 2 → ‖T • r‖ ≤ Λ ^ 2 * Real.exp 1 * T ^ 3 := fun hr ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hT0]
      exact (mul_le_mul_of_nonneg_left hr hT0.le).trans_eq (by ring)
    have hB := hsmul_r (norm_oneSubExpPos_sub_linear_le net hT0.le hT_inv y_x)
    have hC := hsmul_r (norm_oneSubExpPos_sub_linear_le net hT0.le hT_inv y_T)
    have hsplit : T • gP_x - T • gP_T = -((T ^ 2 / 2) • (V_x - V_T)) + T • r_x - T • r_T := by
      have hx : gP_x = 1 - (1 / 2 : ℝ) • (T • V_x) + r_x := by simp [r_x]
      have ht : gP_T = 1 - (1 / 2 : ℝ) • (T • V_T) + r_T := by simp [r_T]
      conv_lhs => rw [hx, ht]
      simp only [smul_add, smul_sub, smul_smul, show T * (1 / 2 * T) = T ^ 2 / 2 by ring]
      module
    have hA : ‖-((T ^ 2 / 2) • (V_x - V_T))‖ ≤ 5 * Λ₁ * C₀ * T ^ 3 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hV_diff (by positivity)).trans_eq (by ring)
    have htri := hsplit ▸ (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    dsimp only [C_diff]; linarith
  have hzeta : ‖net.backwardZeta u T x₀‖ ≤ C_zeta * T ^ 3 := by
    refine (net.norm_backwardZeta_le u x₀ hT0.le).trans ?_
    have hexp2 : Real.exp (4 * Λ * T) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    have hcoeff : Λ₁ * (Λ * ‖x₀‖ + 2 * ‖inputOp net.B u‖) ≤ Λ₁ * (Λ * R + 8 * C₀) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hx₀ hΛpos.le) (by linarith [hBu])) hΛ₁
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hT0.le 3)) hexp2
      (Real.exp_pos _).le (by positivity)).trans_eq (by dsimp only [C_zeta]; ring)
  have hy_diff : ‖y_x - y_T‖ ≤ (4 * (C_lin + C_diff + C_zeta) * C₀) * T ^ 3 := by
    have hop : ∀ {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {c : ℝ},
        ‖A‖ ≤ c → ‖A (inputOp net.B u)‖ ≤ c * (4 * C₀) := fun hA ↦
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hA hBu (norm_nonneg _) ((norm_nonneg _).trans hA))
    rw [hy_sub]
    exact ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hop hlin) (hop hdiff))) (hop hzeta))).trans_eq
      (by ring)
  rw [show net.stateSol u T x₀ - x₁ = net.flow T y_x - net.flow T y_T by
    simp only [y_x, y_T, net.flow_invFlow]]
  refine (norm_flow_sub_le net T y_x y_T).trans ?_
  rw [abs_of_pos hT0]
  exact (mul_le_mul hexp_half hy_diff (norm_nonneg _) (by norm_num)).trans_eq (by ring)

/-- Repaired `\label{thm:endpoint error of the backward nominal-state synthesis control}`:
sharp `O(T³)` endpoint error under `O(T)` target shift `‖x₁ T - flow T x₀‖ ≤ C * T`. -/
theorem HopfieldNetwork.isBigO_stateSol_sub_target_of_backwardExplicitRhs
    (x₀ : EuclideanSpace ℝ (Fin d)) (x₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (u_bar : ℝ → EuclideanSpace ℝ (Fin k))
    (hspec : ∀ᶠ T in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow T (x₁ T))) T)
    (hshift : ∃ C, ∀ᶠ T in 𝓝[>] 0, ‖x₁ T - net.flow T x₀‖ ≤ C * T)
    (hu : ∀ᶠ T in 𝓝[>] 0, inputOp net.B (u_bar T) = net.backwardExplicitRhs T x₀ (x₁ T)) :
    (fun T ↦ net.stateSol (u_bar T) T x₀ - x₁ T) =O[𝓝[>] 0] (fun T ↦ T ^ 3) := by
  rcases eq_or_ne d 0 with rfl | hd
  · refine Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.of_forall fun T ↦ ?_)
    have h0 : net.stateSol (u_bar T) T x₀ - x₁ T = 0 := Subsingleton.elim _ _
    simp [h0]
  · have : NeZero d := ⟨hd⟩
    obtain ⟨C₀, hC₀⟩ := hshift
    have hΛpos := net.driftLipschitzConst_pos
    obtain ⟨K, _, hK⟩ := net.norm_stateSol_sub_target_le_of_backwardExplicitRhs
      (norm_nonneg x₀) (le_max_right C₀ 0)
    have hmem : Ioc 0 (min 1 (1 / (2 * net.driftLipschitzConst))) ∈ 𝓝[>] (0 : ℝ) :=
      Ioc_mem_nhdsGT (lt_min one_pos (by positivity))
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [hspec, hC₀, hu, eventually_mem_set.mpr hmem] with T hsp hsh hut hT
    have hsh' : ‖x₁ T - net.flow T x₀‖ ≤ max C₀ 0 * T :=
      hsh.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) hT.1.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hT.1.le 3)]
    exact hK hT (le_refl ‖x₀‖) hsh' hsp hut

/-- Repaired `\label{thm:endpoint error of the backward nominal-state synthesis control}`:
`O(T²)` endpoint error order (`\label{eq:endpoints error backward nominal-state synthesis control}`,
L697) under `O(T)` target shift. -/
theorem HopfieldNetwork.isBigO_sq_stateSol_sub_target_of_backwardExplicitRhs
    (x₀ : EuclideanSpace ℝ (Fin d)) (x₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (u_bar : ℝ → EuclideanSpace ℝ (Fin k))
    (hspec : ∀ᶠ T in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow T (x₁ T))) T)
    (hshift : ∃ C, ∀ᶠ T in 𝓝[>] 0, ‖x₁ T - net.flow T x₀‖ ≤ C * T)
    (hu : ∀ᶠ T in 𝓝[>] 0, inputOp net.B (u_bar T) = net.backwardExplicitRhs T x₀ (x₁ T)) :
    (fun T ↦ net.stateSol (u_bar T) T x₀ - x₁ T) =O[𝓝[>] 0] (fun T ↦ T ^ 2) :=
  isBigO_sq_of_isBigO_cube
    (net.isBigO_stateSol_sub_target_of_backwardExplicitRhs x₀ x₁ u_bar hspec hshift hu)

end BackwardExplicitEndpointError

section BackwardStepExplicitSynthesis

variable {d k : ℕ} (net : HopfieldNetwork d k)

/-- Explicit small-time step-function backward synthesis right-hand side
`[Id - exp (-τ V_τ(x¹))]⁻¹ V_τ(x¹) (ψ_τ(x¹) - φ_{T-τ}(x₀))`, repairing the step-control
equation at L720 in `\label{thm:backward nominal-state synthesis step function}`. -/
noncomputable def HopfieldNetwork.backwardStepExplicitRhs (τ T : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((Ring.inverse (1 - NormedSpace.exp (-(τ • fderiv ℝ net.drift (net.invFlow τ x₁))))).comp
    (fderiv ℝ net.drift (net.invFlow τ x₁))) (net.invFlow τ x₁ - net.flow (T - τ) x₀)

theorem HopfieldNetwork.backwardStepExplicitRhs_def (τ T : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    net.backwardStepExplicitRhs τ T x₀ x₁ =
      ((Ring.inverse (1 - NormedSpace.exp (-(τ • fderiv ℝ net.drift (net.invFlow τ x₁))))).comp
        (fderiv ℝ net.drift (net.invFlow τ x₁))) (net.invFlow τ x₁ - net.flow (T - τ) x₀) := by
  rfl

@[simp]
theorem HopfieldNetwork.backwardStepExplicitRhs_apply (τ T : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    net.backwardStepExplicitRhs τ T x₀ x₁ i =
      (Ring.inverse (1 - NormedSpace.exp (-(τ • fderiv ℝ net.drift (net.invFlow τ x₁))))
        (fderiv ℝ net.drift (net.invFlow τ x₁) (net.invFlow τ x₁ - net.flow (T - τ) x₀))) i := by
  simp [HopfieldNetwork.backwardStepExplicitRhs_def]

/-- Step-control explicit backward RHS equals `backwardExplicitRhs τ (flow (T - τ) x₀) x₁`. -/
theorem HopfieldNetwork.backwardStepExplicitRhs_eq_backwardExplicitRhs_flow (τ T : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    net.backwardStepExplicitRhs τ T x₀ x₁ =
      net.backwardExplicitRhs τ (net.flow (T - τ) x₀) x₁ := by
  rw [net.backwardStepExplicitRhs_def, net.backwardExplicitRhs_def]

/-- Repaired `\label{thm:backward nominal-state synthesis step function}` (L716–733):
sharp `O(τ³)` endpoint error under `O(τ)` target shift `‖x₁ τ - flow T x₀‖ ≤ C * τ`. -/
theorem HopfieldNetwork.isBigO_stepStateSol_sub_target_of_backwardStepExplicitRhs
    {T : ℝ} (hT : 0 < T) (x₀ : EuclideanSpace ℝ (Fin d)) (x₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (u_bar : ℝ → EuclideanSpace ℝ (Fin k))
    (hspec : ∀ᶠ τ in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow τ (x₁ τ))) τ)
    (hshift : ∃ C, ∀ᶠ τ in 𝓝[>] 0, ‖x₁ τ - net.flow T x₀‖ ≤ C * τ)
    (hu : ∀ᶠ τ in 𝓝[>] 0,
      inputOp net.B (u_bar τ) = net.backwardStepExplicitRhs τ T x₀ (x₁ τ)) :
    (fun τ ↦ net.stepStateSol τ T x₀ (u_bar τ) T - x₁ τ) =O[𝓝[>] 0] (fun τ ↦ τ ^ 3) := by
  rcases eq_or_ne d 0 with rfl | hd
  · refine Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.of_forall fun τ ↦ ?_)
    have h0 : net.stepStateSol τ T x₀ (u_bar τ) T - x₁ τ = 0 := Subsingleton.elim _ _
    simp [h0]
  · have : NeZero d := ⟨hd⟩
    obtain ⟨C₀, hC₀⟩ := hshift
    let R := Real.exp (net.driftLipschitzConst * (|T| + 1)) * ‖x₀‖
    have hΛpos := net.driftLipschitzConst_pos
    obtain ⟨K, _, hK⟩ :=
      net.norm_stateSol_sub_target_le_of_backwardExplicitRhs (by positivity : 0 ≤ R)
        (le_max_right C₀ 0)
    have hmem :
        Ioc 0 (min T (min 1 (1 / (2 * net.driftLipschitzConst)))) ∈ 𝓝[>] (0 : ℝ) :=
      Ioc_mem_nhdsGT (lt_min hT (lt_min one_pos (by positivity)))
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [hspec, hC₀, hu, eventually_mem_set.mpr hmem] with τ hsp hsh hut hτ
    have hτT : τ ≤ T := hτ.2.trans (min_le_left _ _)
    have hτ_mem : τ ∈ Ioc 0 (min 1 (1 / (2 * net.driftLipschitzConst))) :=
      ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
    have hx₀_bd : ‖net.flow (T - τ) x₀‖ ≤ R := by
      refine (net.norm_flow_le (T - τ) x₀).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hΛpos.le)) (norm_nonneg _))
      have hτ1 : τ ≤ 1 := hτ_mem.2.trans (min_le_left _ _)
      exact (abs_sub T τ).trans (by rw [abs_of_pos hτ.1]; linarith)
    have hsh' : ‖x₁ τ - net.flow τ (net.flow (T - τ) x₀)‖ ≤ max C₀ 0 * τ := by
      rw [← net.flow_add, add_sub_cancel]
      exact hsh.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) hτ.1.le)
    have hut' : inputOp net.B (u_bar τ) =
        net.backwardExplicitRhs τ (net.flow (T - τ) x₀) (x₁ τ) := by
      rwa [← net.backwardStepExplicitRhs_eq_backwardExplicitRhs_flow τ T x₀ (x₁ τ)]
    rw [net.stepStateSol_final hτ.1 hτT x₀ (u_bar τ), Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hτ.1.le 3)]
    exact hK hτ_mem hx₀_bd hsh' hsp hut'

/-- Repaired `\label{thm:backward nominal-state synthesis step function}` (L716–733):
`O(τ²)` endpoint error order (`\label{eq:endpoints error backward nominal-state synthesis step
function}`, L731) under `O(τ)` target shift. -/
theorem HopfieldNetwork.isBigO_sq_stepStateSol_sub_target_of_backwardStepExplicitRhs
    {T : ℝ} (hT : 0 < T) (x₀ : EuclideanSpace ℝ (Fin d)) (x₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (u_bar : ℝ → EuclideanSpace ℝ (Fin k))
    (hspec : ∀ᶠ τ in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow τ (x₁ τ))) τ)
    (hshift : ∃ C, ∀ᶠ τ in 𝓝[>] 0, ‖x₁ τ - net.flow T x₀‖ ≤ C * τ)
    (hu : ∀ᶠ τ in 𝓝[>] 0,
      inputOp net.B (u_bar τ) = net.backwardStepExplicitRhs τ T x₀ (x₁ τ)) :
    (fun τ ↦ net.stepStateSol τ T x₀ (u_bar τ) T - x₁ τ) =O[𝓝[>] 0] (fun τ ↦ τ ^ 2) :=
  isBigO_sq_of_isBigO_cube
    (net.isBigO_stepStateSol_sub_target_of_backwardStepExplicitRhs hT x₀ x₁ u_bar hspec hshift hu)

/-- `PiecewiseControl` endpoint bridge for repaired
`\label{thm:backward nominal-state synthesis step function}` on `[0, T]` (`0 < T`). -/
theorem HopfieldNetwork.exists_piecewiseControl_isBigO_sub_target_of_backwardStepExplicitRhs
    {T : ℝ} (hT : 0 < T) (x₀ : EuclideanSpace ℝ (Fin d)) (x₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (u_bar : ℝ → EuclideanSpace ℝ (Fin k))
    (hspec : ∀ᶠ τ in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow τ (x₁ τ))) τ)
    (hshift : ∃ C, ∀ᶠ τ in 𝓝[>] 0, ‖x₁ τ - net.flow T x₀‖ ≤ C * τ)
    (hu : ∀ᶠ τ in 𝓝[>] 0,
      inputOp net.B (u_bar τ) = net.backwardStepExplicitRhs τ T x₀ (x₁ τ)) :
    (fun τ ↦ if hτ : 0 < τ ∧ τ ≤ T
        then net.piecewiseTerminalState (stepPiecewiseControl hτ.1.le hτ.2 (u_bar τ)) x₀ - x₁ τ
        else 0) =O[𝓝[>] 0] (fun τ ↦ τ ^ 3) := by
  refine (net.isBigO_stepStateSol_sub_target_of_backwardStepExplicitRhs
    hT x₀ x₁ u_bar hspec hshift hu).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_set.mpr (Ioc_mem_nhdsGT hT)] with τ hτ
  simp only [hτ.1, hτ.2, and_self, ↓reduceDIte]
  rw [← net.stepStateSol_eq_piecewiseTerminalState hτ.1 hτ.2 x₀ (u_bar τ)]

end BackwardStepExplicitSynthesis

section ComplementarityOfSynthesis

/-- In the linear case (`linearNetwork`), `SpectralNonResonance (-D + W Df(x)) T` is independent
of the state `x` (`rmk:complementarity of the synthesis`). -/
theorem linearNetwork_spectralNonResonance_const {d k : ℕ} (decay : Fin d → ℝ)
    (hdecay : ∀ i, 0 < decay i) (W : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) (hkd : k ≤ d) (T : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    SpectralNonResonance
        (-(linearNetwork decay hdecay W B hkd).decayMatrix +
          (linearNetwork decay hdecay W B hkd).W *
            (linearNetwork decay hdecay W B hkd).actDerivDiag x) T ↔
      SpectralNonResonance
        (-(linearNetwork decay hdecay W B hkd).decayMatrix +
          (linearNetwork decay hdecay W B hkd).W *
            (linearNetwork decay hdecay W B hkd).actDerivDiag y) T := by
  let net := linearNetwork decay hdecay W B hkd
  have hact : ∀ z : EuclideanSpace ℝ (Fin d), net.actDerivDiag z = 1 := fun z ↦ by
    ext i j
    rw [HopfieldNetwork.actDerivDiag_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp [net, funext (linearNetwork_act i : ∀ s, _)]
    · simp [hij]
  change SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag x) T ↔
    SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag y) T
  rw [hact x, hact y]

private lemma deriv_tanh_eq (s : ℝ) : deriv Real.tanh s = (Real.cosh s ^ 2)⁻¹ := by
  have hfun : Real.tanh = fun r ↦ Real.sinh r / Real.cosh r := funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  refine (((Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s)
    (Real.cosh_pos s).ne').congr_deriv ?_).deriv
  have hsq : Real.cosh s * Real.cosh s - Real.sinh s * Real.sinh s = 1 := by
    simpa only [sq] using Real.cosh_sq_sub_sinh_sq s
  rw [hsq, one_div]

private lemma abs_deriv_tanh_le_one (s : ℝ) : |deriv Real.tanh s| ≤ 1 := by
  rw [deriv_tanh_eq, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh s))

private noncomputable def tanhWitnessNet : HopfieldNetwork 1 1 where
  decay := fun _ ↦ 1
  W := !![(2 : ℝ)]
  B := 1
  act := fun _ ↦ Real.tanh
  decayPos := fun _ ↦ zero_lt_one
  actContDiff := fun _ ↦ by
    rw [show Real.tanh = fun r ↦ Real.sinh r / Real.cosh r from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.contDiff_sinh.div Real.contDiff_cosh fun r ↦ (Real.cosh_pos r).ne'
  actZero := fun _ ↦ Real.tanh_zero
  actDerivBound := fun _ ↦ abs_deriv_tanh_le_one
  actDerivNormOne := fun _ ↦ le_antisymm
    (csSup_le ⟨1, 0, by simp [deriv_tanh_eq]⟩ fun _ ⟨s, hs⟩ ↦ hs ▸ abs_deriv_tanh_le_one s)
    (le_csSup ⟨1, fun _ ⟨s, hs⟩ ↦ hs ▸ abs_deriv_tanh_le_one s⟩ ⟨0, by simp [deriv_tanh_eq]⟩)
  actSecondDerivBdd := fun _ ↦ ⟨2, fun _ ⟨s, hs⟩ ↦ by
    have hd2 : HasDerivAt (fun r : ℝ ↦ (Real.cosh r ^ 2)⁻¹)
        (-(2 * Real.cosh s * Real.sinh s) / (Real.cosh s ^ 2) ^ 2) s :=
      (((Real.hasDerivAt_cosh s).pow 2).congr_deriv (by simp)).inv
        (pow_ne_zero 2 (Real.cosh_pos s).ne')
    rw [← hs]
    dsimp only
    rw [iteratedDeriv_succ', iteratedDeriv_one, show deriv Real.tanh = fun r ↦ (Real.cosh r ^ 2)⁻¹
      from funext deriv_tanh_eq, hd2.deriv, abs_div, abs_neg,
      abs_of_pos (by positivity : 0 < (Real.cosh s ^ 2) ^ 2)]
    have hc_pos : 0 < Real.cosh s := Real.cosh_pos s
    have hsinh_le : |Real.sinh s| ≤ Real.cosh s :=
      (sq_le_sq₀ (abs_nonneg _) hc_pos.le).mp
        (by rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq s])
    have h1 : Real.cosh s ^ 2 ≤ (Real.cosh s ^ 2) ^ 2 := by
      nlinarith [one_le_pow₀ (Real.one_le_cosh s) (n := 2)]
    have hnum : |2 * Real.cosh s * Real.sinh s| ≤ 2 * (Real.cosh s ^ 2) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hc_pos]; nlinarith
    exact div_le_of_le_mul₀ (by positivity) (by norm_num) hnum⟩
  kLeD := le_rfl

private lemma tanhWitnessNet_spectralNonResonance_zero :
    SpectralNonResonance (-tanhWitnessNet.decayMatrix +
      tanhWitnessNet.W * tanhWitnessNet.actDerivDiag 0) 1 := by
  have hmat : -tanhWitnessNet.decayMatrix + tanhWitnessNet.W * tanhWitnessNet.actDerivDiag 0 =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.add_apply, Matrix.neg_apply, HopfieldNetwork.decayMatrix_apply, Matrix.mul_apply,
      Fin.sum_univ_one, HopfieldNetwork.actDerivDiag_apply]
    simp [tanhWitnessNet, deriv_tanh_eq]; norm_num
  rw [hmat, SpectralNonResonance_def]
  intro ℓ
  rw [complexSpectrum_def, spectrum.notMem_iff]
  have hmap : (1 : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hmap]
  let z : ℂ := Complex.I * ((2 * Real.pi * (ℓ : ℝ) : ℝ) : ℂ)
  have hz1 : z - 1 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp [z] at hre
  have hdet : (algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (Complex.I * (2 * Real.pi * ℓ / 1)) -
      1).det ≠ 0 := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.det_fin_one]
    simpa [z] using hz1
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)

private lemma tanhWitnessNet_not_spectralNonResonance_arsinh :
    ¬ SpectralNonResonance (-tanhWitnessNet.decayMatrix +
      tanhWitnessNet.W * tanhWitnessNet.actDerivDiag
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.arsinh 1))) 1 := by
  let zStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.arsinh 1)
  have hmat : -tanhWitnessNet.decayMatrix + tanhWitnessNet.W * tanhWitnessNet.actDerivDiag zStar =
      (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.add_apply, Matrix.neg_apply, HopfieldNetwork.decayMatrix_apply, Matrix.mul_apply,
      Fin.sum_univ_one, HopfieldNetwork.actDerivDiag_apply]
    simp [tanhWitnessNet, zStar, deriv_tanh_eq]; norm_num
  intro hspec
  rw [hmat] at hspec
  exact not_isUnit_zero hspec.isUnit

/-- Remark `rmk:complementarity of the synthesis`: forward spectral non-resonance at `φ_T(x₀)`
can hold while backward spectral non-resonance at `ψ_T(x₁)` fails. -/
theorem exists_forward_spectralNonResonance_and_not_backward :
    ∃ (net : HopfieldNetwork 1 1) (T : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin 1)),
      0 < T ∧
        SpectralNonResonance
          (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T ∧
        ¬ SpectralNonResonance
          (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow T x₁)) T := by
  let zStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.arsinh 1)
  refine ⟨tanhWitnessNet, 1, 0, tanhWitnessNet.flow 1 zStar, one_pos, ?_, ?_⟩
  · simpa only [HopfieldNetwork.flow_zero_point] using tanhWitnessNet_spectralNonResonance_zero
  · simpa only [HopfieldNetwork.invFlow_flow] using
      tanhWitnessNet_not_spectralNonResonance_arsinh

/-- Remark `rmk:complementarity of the synthesis`: backward spectral non-resonance at `ψ_T(x₁)`
can hold while forward spectral non-resonance at `φ_T(x₀)` fails. -/
theorem exists_backward_spectralNonResonance_and_not_forward :
    ∃ (net : HopfieldNetwork 1 1) (T : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin 1)),
      0 < T ∧
        SpectralNonResonance
          (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow T x₁)) T ∧
        ¬ SpectralNonResonance
          (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T := by
  let zStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.arsinh 1)
  refine ⟨tanhWitnessNet, 1, tanhWitnessNet.invFlow 1 zStar, 0, one_pos, ?_, ?_⟩
  · simpa only [HopfieldNetwork.invFlow_def, HopfieldNetwork.flow_zero_point] using
      tanhWitnessNet_spectralNonResonance_zero
  · simpa only [HopfieldNetwork.flow_invFlow] using
      tanhWitnessNet_not_spectralNonResonance_arsinh

end ComplementarityOfSynthesis

end Papers.arxiv_2410_17199
