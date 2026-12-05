module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egon Peršak, Miguel F. Anjos,
   "Decision-Focused Forecasting: A Differentiable Multistage Optimisation Architecture",
   arXiv:2405.14719, https://arxiv.org/abs/2405.14719. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Egon Peršak, Miguel F. Anjos,
"Decision-Focused Forecasting: A Differentiable Multistage Optimisation Architecture",
arXiv:2405.14719, https://arxiv.org/abs/2405.14719. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2405_14719/README.md.
-/

public import PaperLib.Optimization.Control.RolloutSensitivity
public import PaperLib.Optimization.NonlinearProgramming.InactiveConstraint
public import Papers.arxiv_2405_14719.DffArchitecture

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Analysis of DFF Gradients, State-Path Adjustment, and Intertemporal Sensitivity

Formalization of Section 3.1 (`Analysis of Gradients`, Equations (3)–(8),
`State-Path Gradient Adjustment`, and `Intertemporal Gradient`) of Egon Peršak and Miguel F. Anjos,
*"Decision-Focused Forecasting: A Differentiable Multistage Optimisation Architecture"*,
`arXiv:2405.14719`:

1. **Stage-0 and recursive stage-`i` Fréchet chain rules (Equations (4)–(8))**: stage-0 decision
   and cost chain rules (`hasFDerivAt_dffDecisionSeq_zero`, `fderiv_dffDecisionSeq_zero`,
   `hasFDerivAt_dffStageCost_zero`, `fderiv_dffStageCost_zero`), recursive step chain rules
   (`hasFDerivAt_dffDecisionSeq_step`, `fderiv_dffDecisionSeq_eq`, `hasFDerivAt_dffStageCost_step`,
   `fderiv_dffStageCost_eq`), and inductive rollout differentiability
   (`differentiableAt_dffStateSeq`, `differentiableAt_dffDecisionSeq`).
2. **Unrolled state-path gradient adjustment (`State-Path Gradient Adjustment`)**: cumulative
   sensitivity adjustment `dffStatePathAdjustment` built on `Dynamics.rolloutPropagator` and
   `Dynamics.statePathAdjustment`, recurrences (`dffStatePathAdjustment_zero`,
   `dffStatePathAdjustment_succ`), direct-plus-state-path decomposition
   (`fderiv_dffDecisionSeq_eq_direct_add_statePath`), and unrolled subtask-loss derivative
   (`hasFDerivAt_dffSubtaskLoss_unrolled`).
3. **Comparison with conventional myopic DFL**: myopic DFL sensitivities
   (`dflMyopicDecisionSensitivity`, `dflMyopicStageSensitivity`), exact DFF-minus-DFL gap
   (`dff_sub_dfl_decisionSensitivity_eq_statePathAdjustment`), coincidence under vanishing
   intertemporal state Jacobians (`dff_eq_dfl_of_zero_intertemporal_jacobian`), and a concrete
   2-stage intertemporal sign-reversal witness (`dfl_vs_dff_sign_reversal_witness`).
4. **Inactive-constraint intertemporal sensitivity (`Intertemporal Gradient`)**: vanishing partial
   intertemporal Fréchet derivative with respect to state coordinates `s^L` entering only strictly
   slack inequality constraints (`hasFDerivAt_intertemporal_inactive_zero`,
   `fderiv_intertemporal_inactive_eq_zero`), plus an active-vs-inactive mismatch witness
   (`intertemporal_inactive_active_mismatch_witness`).

## Source correspondence

In `main.tex` (Section 3.1, `Analysis of Gradients`, lines 173–215):
- Equations (4)–(6): `hasFDerivAt_dffDecisionSeq_zero`, `fderiv_dffDecisionSeq_zero`,
  `hasFDerivAt_dffStageCost_zero`, `fderiv_dffStageCost_zero`.
- Equations (7)–(8): `hasFDerivAt_dffDecisionSeq_step`,
  `fderiv_dffDecisionSeq_eq`, `hasFDerivAt_dffStageCost_step`, `fderiv_dffStageCost_eq`,
  `differentiableAt_dffStateSeq`, `differentiableAt_dffDecisionSeq`.
- Paragraph `State-Path Gradient Adjustment`: `dffStateJac`, `dffControlJac`, `dffForecastJac`,
  `dffStatePathAdjustment`, `dffStatePathAdjustment_zero`, `dffStatePathAdjustment_succ`,
  `fderiv_dffDecisionSeq_eq_direct_add_statePath`, `hasFDerivAt_dffSubtaskLoss_unrolled`,
  `dflMyopicDecisionSensitivity`, `dflMyopicStageSensitivity`,
  `dff_sub_dfl_decisionSensitivity_eq_statePathAdjustment`,
  `dff_eq_dfl_of_zero_intertemporal_jacobian`, `dfl_vs_dff_sign_reversal_witness`.
- Paragraph `Intertemporal Gradient`: `hasFDerivAt_intertemporal_inactive_zero`,
  `fderiv_intertemporal_inactive_eq_zero`, `intertemporal_inactive_active_mismatch_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2405_14719

/-! ### 1. Stage-0 and recursive stage-`i` Fréchet chain rules (Equations (4)–(8)) -/

section StageChainRules

variable {X S U Z W Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Stage-0 decision Fréchet chain rule (Equation (6))**: because `dffStateSeq ... 0 w = sInit`
is constant in `w`, the Fréchet derivative of `dffDecisionSeq ... 0` at `w₀` reduces to
`Ju₀ ∘L Dm₀`. -/
theorem hasFDerivAt_dffDecisionSeq_zero (P : X →L[ℝ] S) {optLayer : ℕ → S × U → X}
    {forecast : Z → W → U} {z : ℕ → Z} {ψ₀ : ℕ} {sInit : S}
    {Dm₀ : W →L[ℝ] U} {Js₀ : S →L[ℝ] X} {Ju₀ : U →L[ℝ] X} {w₀ : W}
    (hm₀ : HasFDerivAt (forecast (z ψ₀)) Dm₀ w₀)
    (hopt₀ : HasFDerivAt (optLayer ψ₀)
      (Js₀.comp (ContinuousLinearMap.fst ℝ S U) + Ju₀.comp (ContinuousLinearMap.snd ℝ S U))
      (sInit, forecast (z ψ₀) w₀)) :
    HasFDerivAt (dffDecisionSeq P optLayer forecast z ψ₀ sInit 0) (Ju₀.comp Dm₀) w₀ := by
  have hm₀' : HasFDerivAt (fun w' ↦ forecast (z (ψ₀ + 0)) w') Dm₀ w₀ := by
    simpa only [Nat.add_zero] using hm₀
  have hopt₀' : HasFDerivAt (optLayer (ψ₀ + 0))
      (Js₀.comp (ContinuousLinearMap.fst ℝ S U) + Ju₀.comp (ContinuousLinearMap.snd ℝ S U))
      (sInit, forecast (z (ψ₀ + 0)) w₀) := by
    simpa only [Nat.add_zero] using hopt₀
  exact Dynamics.hasFDerivAt_paramStageDecision_zero P hm₀' hopt₀'

/-- Stage-0 `fderiv` formula for `dffDecisionSeq` at `w₀` (Equation (6)). -/
theorem fderiv_dffDecisionSeq_zero (P : X →L[ℝ] S) {optLayer : ℕ → S × U → X}
    {forecast : Z → W → U} {z : ℕ → Z} {ψ₀ : ℕ} {sInit : S} {w₀ : W}
    (hm₀ : DifferentiableAt ℝ (forecast (z ψ₀)) w₀)
    (hopt₀ : DifferentiableAt ℝ (optLayer ψ₀) (sInit, forecast (z ψ₀) w₀)) :
    fderiv ℝ (dffDecisionSeq P optLayer forecast z ψ₀ sInit 0) w₀ =
      ((fderiv ℝ (optLayer ψ₀) (sInit, forecast (z ψ₀) w₀)).comp
        (ContinuousLinearMap.inr ℝ S U)).comp (fderiv ℝ (forecast (z ψ₀)) w₀) := by
  have hm₀' : DifferentiableAt ℝ (fun w' ↦ forecast (z (ψ₀ + 0)) w') w₀ := by
    simpa only [Nat.add_zero] using hm₀
  have hopt₀' : DifferentiableAt ℝ (optLayer (ψ₀ + 0)) (sInit, forecast (z (ψ₀ + 0)) w₀) := by
    simpa only [Nat.add_zero] using hopt₀
  have hfun : dffDecisionSeq P optLayer forecast z ψ₀ sInit 0 =
      Dynamics.paramStageDecision P (fun i ↦ optLayer (ψ₀ + i)) sInit
        (fun i w' ↦ forecast (z (ψ₀ + i)) w') 0 := rfl
  rw [hfun]
  exact Dynamics.fderiv_paramStageDecision_zero P hm₀' hopt₀'

/-- **Stage-0 stage-cost Fréchet chain rule (Equations (4)–(5))**: differentiating
`w ↦ f (dffDecisionSeq ... 0 w) (θ (ψ₀ + 0))` at `w₀` yields `Df₀ ∘L Ju₀ ∘L Dm₀`. -/
theorem hasFDerivAt_dffStageCost_zero (f : X → Θ → ℝ) (P : X →L[ℝ] S)
    {optLayer : ℕ → S × U → X} {forecast : Z → W → U} {z : ℕ → Z} {θ : ℕ → Θ}
    {ψ₀ : ℕ} {sInit : S} {Df₀ : X →L[ℝ] ℝ} {Dm₀ : W →L[ℝ] U}
    {Js₀ : S →L[ℝ] X} {Ju₀ : U →L[ℝ] X} {w₀ : W}
    (hf₀ : HasFDerivAt (fun x ↦ f x (θ ψ₀)) Df₀
      (dffDecisionSeq P optLayer forecast z ψ₀ sInit 0 w₀))
    (hm₀ : HasFDerivAt (forecast (z ψ₀)) Dm₀ w₀)
    (hopt₀ : HasFDerivAt (optLayer ψ₀)
      (Js₀.comp (ContinuousLinearMap.fst ℝ S U) + Ju₀.comp (ContinuousLinearMap.snd ℝ S U))
      (sInit, forecast (z ψ₀) w₀)) :
    HasFDerivAt
      (fun w ↦ f (dffDecisionSeq P optLayer forecast z ψ₀ sInit 0 w) (θ (ψ₀ + 0)))
      (Df₀.comp (Ju₀.comp Dm₀)) w₀ :=
  hf₀.comp w₀ (hasFDerivAt_dffDecisionSeq_zero P hm₀ hopt₀)

/-- Stage-0 stage-cost `fderiv` chain rule (Equations (4)–(5)). -/
theorem fderiv_dffStageCost_zero (f : X → Θ → ℝ) (P : X →L[ℝ] S)
    {optLayer : ℕ → S × U → X} {forecast : Z → W → U} {z : ℕ → Z} {θ : ℕ → Θ}
    {ψ₀ : ℕ} {sInit : S} {w₀ : W}
    (hf₀ : DifferentiableAt ℝ (fun x ↦ f x (θ ψ₀))
      (dffDecisionSeq P optLayer forecast z ψ₀ sInit 0 w₀))
    (hm₀ : DifferentiableAt ℝ (forecast (z ψ₀)) w₀)
    (hopt₀ : DifferentiableAt ℝ (optLayer ψ₀) (sInit, forecast (z ψ₀) w₀)) :
    fderiv ℝ (fun w ↦ f (dffDecisionSeq P optLayer forecast z ψ₀ sInit 0 w) (θ (ψ₀ + 0))) w₀ =
      (fderiv ℝ (fun x ↦ f x (θ ψ₀))
        (dffDecisionSeq P optLayer forecast z ψ₀ sInit 0 w₀)).comp
        (fderiv ℝ (dffDecisionSeq P optLayer forecast z ψ₀ sInit 0) w₀) := by
  have hx₀ : DifferentiableAt ℝ (dffDecisionSeq P optLayer forecast z ψ₀ sInit 0) w₀ :=
    Dynamics.differentiableAt_paramStageDecision
      (fun i hi ↦ by obtain rfl := Nat.eq_zero_of_le_zero hi; simpa only [Nat.add_zero] using hm₀)
      (fun i hi ↦ by
        obtain rfl := Nat.eq_zero_of_le_zero hi
        rw [Dynamics.paramStateRollout_zero]
        simpa only [Nat.add_zero] using hopt₀)
  have hf₀' : HasFDerivAt (fun x ↦ f x (θ (ψ₀ + 0)))
      (fderiv ℝ (fun x ↦ f x (θ ψ₀)) (dffDecisionSeq P optLayer forecast z ψ₀ sInit 0 w₀))
      (dffDecisionSeq P optLayer forecast z ψ₀ sInit 0 w₀) := by
    simpa only [Nat.add_zero] using hf₀.hasFDerivAt
  exact (hf₀'.comp w₀ hx₀.hasFDerivAt).fderiv

/-- **Recursive stage-`k` decision Fréchet chain rule (Equation (8), )**:
given incoming state sensitivity `Ds` of `s_{ψ₀ + k - 1}`, forecast sensitivity `Dmk` of
`forecast (z (ψ₀ + k))`, and partial layer Jacobians `Jsk` and `Juk`, the stage-`k` decision
has Fréchet derivative `Juk ∘L Dmk + Jsk ∘L Ds`. -/
theorem hasFDerivAt_dffDecisionSeq_step {P : X →L[ℝ] S} {optLayer : ℕ → S × U → X}
    {forecast : Z → W → U} {z : ℕ → Z} {ψ₀ : ℕ} {sInit : S}
    {Ds : W →L[ℝ] S} {Dmk : W →L[ℝ] U} {Jsk : S →L[ℝ] X} {Juk : U →L[ℝ] X}
    {k : ℕ} {w₀ : W}
    (hs : HasFDerivAt (dffStateSeq P optLayer forecast z ψ₀ sInit k) Ds w₀)
    (hm : HasFDerivAt (forecast (z (ψ₀ + k))) Dmk w₀)
    (hopt : HasFDerivAt (optLayer (ψ₀ + k))
      (Jsk.comp (ContinuousLinearMap.fst ℝ S U) + Juk.comp (ContinuousLinearMap.snd ℝ S U))
      (dffStateSeq P optLayer forecast z ψ₀ sInit k w₀, forecast (z (ψ₀ + k)) w₀)) :
    HasFDerivAt (dffDecisionSeq P optLayer forecast z ψ₀ sInit k) (Juk.comp Dmk + Jsk.comp Ds) w₀ :=
  Dynamics.hasFDerivAt_paramStageDecision_step hs hm hopt

/-- Recursive stage-`k` `fderiv` decomposition of `dffDecisionSeq` into direct forecast and
intertemporal state sensitivities (Equation (8)). -/
theorem fderiv_dffDecisionSeq_eq {P : X →L[ℝ] S} {optLayer : ℕ → S × U → X}
    {forecast : Z → W → U} {z : ℕ → Z} {ψ₀ : ℕ} {sInit : S} {k : ℕ} {w₀ : W}
    (hs : DifferentiableAt ℝ (dffStateSeq P optLayer forecast z ψ₀ sInit k) w₀)
    (hm : DifferentiableAt ℝ (forecast (z (ψ₀ + k))) w₀)
    (hopt : DifferentiableAt ℝ (optLayer (ψ₀ + k))
      (dffStateSeq P optLayer forecast z ψ₀ sInit k w₀, forecast (z (ψ₀ + k)) w₀)) :
    fderiv ℝ (dffDecisionSeq P optLayer forecast z ψ₀ sInit k) w₀ =
      ((fderiv ℝ (optLayer (ψ₀ + k))
          (dffStateSeq P optLayer forecast z ψ₀ sInit k w₀, forecast (z (ψ₀ + k)) w₀)).comp
        (ContinuousLinearMap.inr ℝ S U)).comp (fderiv ℝ (forecast (z (ψ₀ + k))) w₀) +
      ((fderiv ℝ (optLayer (ψ₀ + k))
          (dffStateSeq P optLayer forecast z ψ₀ sInit k w₀, forecast (z (ψ₀ + k)) w₀)).comp
        (ContinuousLinearMap.inl ℝ S U)).comp
        (fderiv ℝ (dffStateSeq P optLayer forecast z ψ₀ sInit k) w₀) :=
  Dynamics.fderiv_paramStageDecision_eq hs hm hopt

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
/-- **Stage-`k` stage-cost Fréchet chain rule (Equation (7))**: composing the stage cost derivative
`Dfk` with the recursive decision sensitivity `Dxk` yields the stage-`k` loss derivative. -/
theorem hasFDerivAt_dffStageCost_step {f : X → Θ → ℝ} {P : X →L[ℝ] S}
    {optLayer : ℕ → S × U → X} {forecast : Z → W → U} {z : ℕ → Z} {θ : ℕ → Θ}
    {ψ₀ : ℕ} {sInit : S} {Dfk : X →L[ℝ] ℝ} {Dxk : W →L[ℝ] X} {k : ℕ} {w₀ : W}
    (hf : HasFDerivAt (fun x ↦ f x (θ (ψ₀ + k))) Dfk
      (dffDecisionSeq P optLayer forecast z ψ₀ sInit k w₀))
    (hx : HasFDerivAt (dffDecisionSeq P optLayer forecast z ψ₀ sInit k) Dxk w₀) :
    HasFDerivAt
      (fun w ↦ f (dffDecisionSeq P optLayer forecast z ψ₀ sInit k w) (θ (ψ₀ + k)))
      (Dfk.comp Dxk) w₀ :=
  hf.comp w₀ hx

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
/-- Stage-`k` stage-cost `fderiv` chain rule (Equation (7)). -/
theorem fderiv_dffStageCost_eq {f : X → Θ → ℝ} {P : X →L[ℝ] S}
    {optLayer : ℕ → S × U → X} {forecast : Z → W → U} {z : ℕ → Z} {θ : ℕ → Θ}
    {ψ₀ : ℕ} {sInit : S} {k : ℕ} {w₀ : W}
    (hf : DifferentiableAt ℝ (fun x ↦ f x (θ (ψ₀ + k)))
      (dffDecisionSeq P optLayer forecast z ψ₀ sInit k w₀))
    (hx : DifferentiableAt ℝ (dffDecisionSeq P optLayer forecast z ψ₀ sInit k) w₀) :
    fderiv ℝ (fun w ↦ f (dffDecisionSeq P optLayer forecast z ψ₀ sInit k w) (θ (ψ₀ + k))) w₀ =
      (fderiv ℝ (fun x ↦ f x (θ (ψ₀ + k)))
        (dffDecisionSeq P optLayer forecast z ψ₀ sInit k w₀)).comp
        (fderiv ℝ (dffDecisionSeq P optLayer forecast z ψ₀ sInit k) w₀) :=
  (hf.hasFDerivAt.comp w₀ hx.hasFDerivAt).fderiv

/-- Inductive differentiability of `dffStateSeq` at step `k` along a differentiable rollout. -/
theorem differentiableAt_dffStateSeq {P : X →L[ℝ] S} {optLayer : ℕ → S × U → X}
    {forecast : Z → W → U} {z : ℕ → Z} {ψ₀ : ℕ} {sInit : S} {k : ℕ} {w₀ : W}
    (hm : ∀ i < k, DifferentiableAt ℝ (forecast (z (ψ₀ + i))) w₀)
    (hopt : ∀ i < k, DifferentiableAt ℝ (optLayer (ψ₀ + i))
      (dffStateSeq P optLayer forecast z ψ₀ sInit i w₀, forecast (z (ψ₀ + i)) w₀)) :
    DifferentiableAt ℝ (dffStateSeq P optLayer forecast z ψ₀ sInit k) w₀ :=
  Dynamics.differentiableAt_paramStateRollout hm hopt

/-- Inductive differentiability of `dffDecisionSeq` at step `k` along a differentiable rollout. -/
theorem differentiableAt_dffDecisionSeq {P : X →L[ℝ] S} {optLayer : ℕ → S × U → X}
    {forecast : Z → W → U} {z : ℕ → Z} {ψ₀ : ℕ} {sInit : S} {k : ℕ} {w₀ : W}
    (hm : ∀ i ≤ k, DifferentiableAt ℝ (forecast (z (ψ₀ + i))) w₀)
    (hopt : ∀ i ≤ k, DifferentiableAt ℝ (optLayer (ψ₀ + i))
      (dffStateSeq P optLayer forecast z ψ₀ sInit i w₀, forecast (z (ψ₀ + i)) w₀)) :
    DifferentiableAt ℝ (dffDecisionSeq P optLayer forecast z ψ₀ sInit k) w₀ :=
  Dynamics.differentiableAt_paramStageDecision hm hopt

end StageChainRules

/-! ### 2. Unrolled state-path gradient adjustment and DFL comparison -/

section StatePathAndDFL

variable {X S U Z W Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Intertemporal state Jacobian `∂x^*_{ψ₀ + j}/∂s_{ψ₀ + j - 1}` of the stage optimization layer
evaluated along the DFF rollout at `w₀`. -/
noncomputable def dffStateJac (P : X →L[ℝ] S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (w₀ : W) (j : ℕ) : S →L[ℝ] X :=
  (fderiv ℝ (optLayer (ψ₀ + j))
    (dffStateSeq P optLayer forecast z ψ₀ sInit j w₀, forecast (z (ψ₀ + j)) w₀)).comp
    (ContinuousLinearMap.inl ℝ S U)

/-- Direct forecast Jacobian `∂x^*_{ψ₀ + j}/∂θ̂_{ψ₀ + j}` of the stage optimization layer
evaluated along the DFF rollout at `w₀`. -/
noncomputable def dffControlJac (P : X →L[ℝ] S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (w₀ : W) (j : ℕ) : U →L[ℝ] X :=
  (fderiv ℝ (optLayer (ψ₀ + j))
    (dffStateSeq P optLayer forecast z ψ₀ sInit j w₀, forecast (z (ψ₀ + j)) w₀)).comp
    (ContinuousLinearMap.inr ℝ S U)

/-- Forecast-model Jacobian `∂m^h(z_{ψ₀ + j}; W)/∂W` evaluated at `w₀`. -/
noncomputable def dffForecastJac (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (w₀ : W)
    (j : ℕ) : W →L[ℝ] U :=
  fderiv ℝ (forecast (z (ψ₀ + j))) w₀

/-- **Unrolled DFF state-path gradient adjustment (`State-Path Gradient Adjustment`)**: cumulative
downstream sensitivity at stage `k` induced by strictly earlier forecasts `j < k` propagating
through `Dynamics.rolloutPropagator`. -/
noncomputable def dffStatePathAdjustment (P : X →L[ℝ] S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (w₀ : W) (k : ℕ) : W →L[ℝ] X :=
  Dynamics.statePathAdjustment P
    (dffStateJac P optLayer forecast z ψ₀ sInit w₀)
    (dffControlJac P optLayer forecast z ψ₀ sInit w₀)
    (dffForecastJac forecast z ψ₀ w₀) k

theorem dffStatePathAdjustment_def (P : X →L[ℝ] S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (w₀ : W) (k : ℕ) :
    dffStatePathAdjustment P optLayer forecast z ψ₀ sInit w₀ k =
      ∑ j : Fin k,
        (Dynamics.rolloutPropagator P (dffStateJac P optLayer forecast z ψ₀ sInit w₀) k j.val).comp
          ((dffControlJac P optLayer forecast z ψ₀ sInit w₀ j.val).comp
            (dffForecastJac forecast z ψ₀ w₀ j.val)) := rfl

/-- At stage `0`, no earlier forecasts affect the state, so `dffStatePathAdjustment` vanishes. -/
@[simp, grind =]
lemma dffStatePathAdjustment_zero (P : X →L[ℝ] S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (w₀ : W) :
    dffStatePathAdjustment P optLayer forecast z ψ₀ sInit w₀ 0 = 0 :=
  Dynamics.statePathAdjustment_zero _ _ _ _

/-- **Recursive state-path adjustment accumulation**: advancing from stage `k` to `k + 1` pushes
the full stage-`k` decision sensitivity through `P` and `dffStateJac ... (k + 1)`. -/
theorem dffStatePathAdjustment_succ (P : X →L[ℝ] S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (w₀ : W) (k : ℕ) :
    dffStatePathAdjustment P optLayer forecast z ψ₀ sInit w₀ (k + 1) =
      (dffStateJac P optLayer forecast z ψ₀ sInit w₀ (k + 1)).comp
        (P.comp ((dffControlJac P optLayer forecast z ψ₀ sInit w₀ k).comp
          (dffForecastJac forecast z ψ₀ w₀ k) +
          dffStatePathAdjustment P optLayer forecast z ψ₀ sInit w₀ k)) :=
  Dynamics.statePathAdjustment_succ _ _ _ _ k

/-- **Direct-plus-state-path decomposition of `fderiv ℝ (dffDecisionSeq ... k) w₀`**: at every
stage `k`, the full DFF decision Fréchet derivative equals the direct stage-`k` forecast sensitivity
plus `dffStatePathAdjustment`. -/
theorem fderiv_dffDecisionSeq_eq_direct_add_statePath {P : X →L[ℝ] S}
    {optLayer : ℕ → S × U → X} {forecast : Z → W → U} {z : ℕ → Z} {ψ₀ : ℕ} {sInit : S}
    {k : ℕ} {w₀ : W}
    (hm : ∀ i ≤ k, DifferentiableAt ℝ (forecast (z (ψ₀ + i))) w₀)
    (hopt : ∀ i ≤ k, DifferentiableAt ℝ (optLayer (ψ₀ + i))
      (dffStateSeq P optLayer forecast z ψ₀ sInit i w₀, forecast (z (ψ₀ + i)) w₀)) :
    fderiv ℝ (dffDecisionSeq P optLayer forecast z ψ₀ sInit k) w₀ =
      (dffControlJac P optLayer forecast z ψ₀ sInit w₀ k).comp
        (dffForecastJac forecast z ψ₀ w₀ k) +
        dffStatePathAdjustment P optLayer forecast z ψ₀ sInit w₀ k := by
  induction k with
  | zero =>
    rw [dffStatePathAdjustment_zero, add_zero]
    have hm₀ : DifferentiableAt ℝ (forecast (z ψ₀)) w₀ := by
      simpa only [Nat.add_zero] using hm 0 le_rfl
    have hopt₀ : DifferentiableAt ℝ (optLayer ψ₀) (sInit, forecast (z ψ₀) w₀) := by
      simpa only [Nat.add_zero, dffStateSeq_zero] using hopt 0 le_rfl
    simpa only [dffControlJac, dffForecastJac, dffStateSeq_zero, Nat.add_zero] using
      fderiv_dffDecisionSeq_zero P hm₀ hopt₀
  | succ k ih =>
    have hs_k : DifferentiableAt ℝ (dffStateSeq P optLayer forecast z ψ₀ sInit k) w₀ :=
      differentiableAt_dffStateSeq
        (fun i hi ↦ hm i (le_trans hi.le (Nat.le_succ k)))
        (fun i hi ↦ hopt i (le_trans hi.le (Nat.le_succ k)))
    have hs_succ : DifferentiableAt ℝ (dffStateSeq P optLayer forecast z ψ₀ sInit (k + 1)) w₀ :=
      differentiableAt_dffStateSeq (fun i hi ↦ hm i hi.le) (fun i hi ↦ hopt i hi.le)
    rw [fderiv_dffDecisionSeq_eq hs_succ (hm (k + 1) le_rfl) (hopt (k + 1) le_rfl)]
    have hfs : fderiv ℝ (dffStateSeq P optLayer forecast z ψ₀ sInit (k + 1)) w₀ =
        P.comp (fderiv ℝ (dffDecisionSeq P optLayer forecast z ψ₀ sInit k) w₀) :=
      Dynamics.fderiv_paramStateRollout_succ hs_k (hm k (Nat.le_succ k)) (hopt k (Nat.le_succ k))
    rw [hfs, ih (fun i hi ↦ hm i (le_trans hi (Nat.le_succ k)))
      (fun i hi ↦ hopt i (le_trans hi (Nat.le_succ k))), dffStatePathAdjustment_succ]
    rfl

/-- **Unrolled Fréchet derivative of `dffSubtaskLoss`**: summing stage cost sensitivities across
`i : Fin h` decomposes every stage `i` into its direct sensitivity plus `dffStatePathAdjustment`. -/
theorem hasFDerivAt_dffSubtaskLoss_unrolled {f : X → Θ → ℝ} {P : X →L[ℝ] S}
    {optLayer : ℕ → S × U → X} {forecast : Z → W → U} {z : ℕ → Z} {θ : ℕ → Θ}
    {ψ₀ h : ℕ} {sInit : S} {Df : Fin h → X →L[ℝ] ℝ} {w₀ : W}
    (hm : ∀ i : Fin h, DifferentiableAt ℝ (forecast (z (ψ₀ + i.val))) w₀)
    (hopt : ∀ i : Fin h, DifferentiableAt ℝ (optLayer (ψ₀ + i.val))
      (dffStateSeq P optLayer forecast z ψ₀ sInit i.val w₀, forecast (z (ψ₀ + i.val)) w₀))
    (hf : ∀ i : Fin h, HasFDerivAt (fun x ↦ f x (θ (ψ₀ + i.val))) (Df i)
      (dffDecisionSeq P optLayer forecast z ψ₀ sInit i.val w₀)) :
    HasFDerivAt (dffSubtaskLoss f P optLayer forecast z θ ψ₀ h sInit)
      (∑ i : Fin h, (Df i).comp
        ((dffControlJac P optLayer forecast z ψ₀ sInit w₀ i.val).comp
          (dffForecastJac forecast z ψ₀ w₀ i.val) +
          dffStatePathAdjustment P optLayer forecast z ψ₀ sInit w₀ i.val)) w₀ := by
  refine hasFDerivAt_dffSubtaskLoss fun i ↦ ?_
  have hm_le : ∀ j ≤ i.val, DifferentiableAt ℝ (forecast (z (ψ₀ + j))) w₀ :=
    fun j hj ↦ hm ⟨j, lt_of_le_of_lt hj i.isLt⟩
  have hopt_le : ∀ j ≤ i.val, DifferentiableAt ℝ (optLayer (ψ₀ + j))
      (dffStateSeq P optLayer forecast z ψ₀ sInit j w₀, forecast (z (ψ₀ + j)) w₀) :=
    fun j hj ↦ hopt ⟨j, lt_of_le_of_lt hj i.isLt⟩
  have hx : HasFDerivAt (dffDecisionSeq P optLayer forecast z ψ₀ sInit i.val)
      ((dffControlJac P optLayer forecast z ψ₀ sInit w₀ i.val).comp
        (dffForecastJac forecast z ψ₀ w₀ i.val) +
        dffStatePathAdjustment P optLayer forecast z ψ₀ sInit w₀ i.val) w₀ := by
    rw [← fderiv_dffDecisionSeq_eq_direct_add_statePath hm_le hopt_le]
    exact (differentiableAt_dffDecisionSeq hm_le hopt_le).hasFDerivAt
  exact hasFDerivAt_dffStageCost_step (hf i) hx

/-- Conventional myopic DFL decision sensitivity at stage `k`, keeping only the direct
stage-`k` forecast Jacobian and omitting intertemporal state propagation. -/
noncomputable def dflMyopicDecisionSensitivity (P : X →L[ℝ] S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (w₀ : W) (k : ℕ) : W →L[ℝ] X :=
  (dffControlJac P optLayer forecast z ψ₀ sInit w₀ k).comp (dffForecastJac forecast z ψ₀ w₀ k)

theorem dflMyopicDecisionSensitivity_def (P : X →L[ℝ] S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (w₀ : W) (k : ℕ) :
    dflMyopicDecisionSensitivity P optLayer forecast z ψ₀ sInit w₀ k =
      (dffControlJac P optLayer forecast z ψ₀ sInit w₀ k).comp
        (dffForecastJac forecast z ψ₀ w₀ k) := rfl

/-- Conventional myopic DFL stage-`k` cost sensitivity
`Df ∘L dflMyopicDecisionSensitivity ... k`. -/
noncomputable def dflMyopicStageSensitivity (P : X →L[ℝ] S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (w₀ : W)
    (Df : X →L[ℝ] ℝ) (k : ℕ) : W →L[ℝ] ℝ :=
  Df.comp (dflMyopicDecisionSensitivity P optLayer forecast z ψ₀ sInit w₀ k)

theorem dflMyopicStageSensitivity_def (P : X →L[ℝ] S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (w₀ : W)
    (Df : X →L[ℝ] ℝ) (k : ℕ) :
    dflMyopicStageSensitivity P optLayer forecast z ψ₀ sInit w₀ Df k =
      Df.comp (dflMyopicDecisionSensitivity P optLayer forecast z ψ₀ sInit w₀ k) := rfl

/-- **Exact DFF-minus-DFL decision sensitivity gap**: subtracting the conventional myopic DFL
sensitivity from the true DFF decision derivative isolates `dffStatePathAdjustment`. -/
theorem dff_sub_dfl_decisionSensitivity_eq_statePathAdjustment {P : X →L[ℝ] S}
    {optLayer : ℕ → S × U → X} {forecast : Z → W → U} {z : ℕ → Z} {ψ₀ : ℕ} {sInit : S}
    {k : ℕ} {w₀ : W}
    (hm : ∀ i ≤ k, DifferentiableAt ℝ (forecast (z (ψ₀ + i))) w₀)
    (hopt : ∀ i ≤ k, DifferentiableAt ℝ (optLayer (ψ₀ + i))
      (dffStateSeq P optLayer forecast z ψ₀ sInit i w₀, forecast (z (ψ₀ + i)) w₀)) :
    fderiv ℝ (dffDecisionSeq P optLayer forecast z ψ₀ sInit k) w₀ -
      dflMyopicDecisionSensitivity P optLayer forecast z ψ₀ sInit w₀ k =
        dffStatePathAdjustment P optLayer forecast z ψ₀ sInit w₀ k := by
  rw [fderiv_dffDecisionSeq_eq_direct_add_statePath hm hopt,
    dflMyopicDecisionSensitivity_def, add_sub_cancel_left]

/-- **Reduction to DFL under zero intertemporal Jacobians**: when all positive-stage intertemporal
state Jacobians `dffStateJac ... i` (`0 < i ≤ k`) vanish, `dffStatePathAdjustment` vanishes and
DFF coincides with myopic DFL. -/
theorem dff_eq_dfl_of_zero_intertemporal_jacobian {P : X →L[ℝ] S}
    {optLayer : ℕ → S × U → X} {forecast : Z → W → U} {z : ℕ → Z} {ψ₀ : ℕ} {sInit : S}
    {k : ℕ} {w₀ : W}
    (hm : ∀ i ≤ k, DifferentiableAt ℝ (forecast (z (ψ₀ + i))) w₀)
    (hopt : ∀ i ≤ k, DifferentiableAt ℝ (optLayer (ψ₀ + i))
      (dffStateSeq P optLayer forecast z ψ₀ sInit i w₀, forecast (z (ψ₀ + i)) w₀))
    (hJs : ∀ i, 0 < i → i ≤ k → dffStateJac P optLayer forecast z ψ₀ sInit w₀ i = 0) :
    fderiv ℝ (dffDecisionSeq P optLayer forecast z ψ₀ sInit k) w₀ =
      dflMyopicDecisionSensitivity P optLayer forecast z ψ₀ sInit w₀ k := by
  rw [fderiv_dffDecisionSeq_eq_direct_add_statePath hm hopt, dffStatePathAdjustment,
    Dynamics.statePathAdjustment_eq_zero_of_Js_zero hJs, add_zero,
    dflMyopicDecisionSensitivity_def]

end StatePathAndDFL

/-! ### 3. Concrete 2-stage intertemporal DFL-vs-DFF sign-reversal witness -/

section SignReversalWitness

private lemma fderiv_quad_sub_zero (c : ℝ) :
    fderiv ℝ (fun x : ℝ ↦ (x - c) ^ 2) 0 =
      ContinuousLinearMap.toSpanSingleton ℝ (2 * (0 - c) ^ (2 - 1) * 1) := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x - c) 1 0 := (hasDerivAt_id (0 : ℝ)).sub_const c
  exact (h1.pow 2).hasFDerivAt.fderiv

/-- **Concrete 2-stage intertemporal sign-reversal witness**: on a 2-stage quadratic tracking task
with `x_0^*(s, û_0) = û_0`, `s_1 = x_0`, `x_1^*(s_1, û_1) = û_1 - s_1`, identity forecast
`m(z; w) = w`, and true targets `(θ_0, θ_1) = (1, -3)` at `w₀ = 0`, the true 2-stage loss is
`L(w) = (w - 1)^2 + 9`. Consequently:
- the true DFF gradient is `-2 < 0` (descent moves `w` right toward `w* = 1`, strictly lowering
  `L`), whereas
- the myopic DFL gradient omitting the state-path adjustment is `+4 > 0` (strictly opposite sign,
  moving `w` left and strictly increasing `L`). -/
theorem dfl_vs_dff_sign_reversal_witness :
    let P : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let optLayer : ℕ → ℝ × ℝ → ℝ := fun k p ↦ if k = 0 then p.2 else p.2 - p.1
    let forecast : Unit → ℝ → ℝ := fun _ w ↦ w
    let z : ℕ → Unit := fun _ ↦ ()
    let theta : ℕ → ℝ := fun k ↦ if k = 0 then 1 else -3
    let cost : ℝ → ℝ → ℝ := fun x θ ↦ (x - θ) ^ 2
    let L : ℝ → ℝ := dffSubtaskLoss cost P optLayer forecast z theta 0 2 0
    let gDFF : ℝ := fderiv ℝ L 0 1
    let gDFL : ℝ :=
      (dflMyopicStageSensitivity P optLayer forecast z 0 0 0
          (fderiv ℝ (fun x ↦ cost x (theta 0))
            (dffDecisionSeq P optLayer forecast z 0 0 0 0)) 0 +
        dflMyopicStageSensitivity P optLayer forecast z 0 0 0
          (fderiv ℝ (fun x ↦ cost x (theta 1))
            (dffDecisionSeq P optLayer forecast z 0 0 1 0)) 1) 1
    (∀ w, L w = (w - 1) ^ 2 + 9) ∧
      gDFF = -2 ∧
      gDFL = 4 ∧
      gDFF * gDFL < 0 ∧
      ∀ η : ℝ, 0 < η → η < 1 / 2 →
        L (dffWeightStep η 0 gDFF) < L 0 ∧ L 0 < L (dffWeightStep η 0 gDFL) := by
  intro P optLayer forecast z theta cost L gDFF gDFL
  have hL : ∀ w, L w = (w - 1) ^ 2 + 9 := by
    intro w
    dsimp only [L]
    rw [dffSubtaskLoss_def, Fin.sum_univ_two]
    simp [dffDecisionSeq_zero, dffDecisionSeq_succ, optLayer, cost, theta, P, forecast, z]
    ring
  have hL_fderiv : fderiv ℝ L 0 =
      ContinuousLinearMap.toSpanSingleton ℝ (2 * (0 - 1) ^ (2 - 1) * 1) := by
    have heq : L = fun w : ℝ ↦ (w - 1) ^ 2 + 9 := funext hL
    rw [heq]
    have h1 : HasDerivAt (fun w : ℝ ↦ w - 1) 1 0 := (hasDerivAt_id (0 : ℝ)).sub_const 1
    exact ((h1.pow 2).add_const (9 : ℝ)).hasFDerivAt.fderiv
  have hgDFF : gDFF = -2 := by
    change fderiv ℝ L 0 1 = -2
    rw [hL_fderiv, ContinuousLinearMap.toSpanSingleton_apply]
    norm_num
  have hx0 : dffDecisionSeq P optLayer forecast z 0 0 0 0 = 0 :=
    dffDecisionSeq_zero P optLayer forecast z 0 0 0
  have hx1 : dffDecisionSeq P optLayer forecast z 0 0 1 0 = 0 := by
    rw [dffDecisionSeq_succ, hx0]
    simp [optLayer, P, forecast, z]
  have hDm : ∀ j, dffForecastJac forecast z 0 0 j = ContinuousLinearMap.id ℝ ℝ :=
    fun _ ↦ (hasFDerivAt_id (0 : ℝ)).fderiv
  have hJu0 : dffControlJac P optLayer forecast z 0 0 0 0 = ContinuousLinearMap.id ℝ ℝ := by
    have hopt0 : fderiv ℝ (optLayer 0) (0, 0) = ContinuousLinearMap.snd ℝ ℝ ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv
    simp only [dffControlJac, Nat.add_zero, dffStateSeq_zero, forecast, z, hopt0]
    ext; rfl
  have hJu1 : dffControlJac P optLayer forecast z 0 0 0 1 = ContinuousLinearMap.id ℝ ℝ := by
    have hopt1 : fderiv ℝ (optLayer 1) (0, 0) =
        ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).fderiv
    have hs1 : dffStateSeq P optLayer forecast z 0 0 1 0 = 0 := hx0
    simp only [dffControlJac, Nat.zero_add, hs1, forecast, z, hopt1]
    ext; simp
  have hgDFL : gDFL = 4 := by
    have hcost0 : (fun x ↦ cost x (theta 0)) = fun x : ℝ ↦ (x - 1) ^ 2 := rfl
    have hcost1 : (fun x ↦ cost x (theta 1)) = fun x : ℝ ↦ (x - (-3)) ^ 2 := rfl
    simp only [gDFL, dflMyopicStageSensitivity, dflMyopicDecisionSensitivity, hx0, hx1,
      hcost0, hcost1, fderiv_quad_sub_zero, hJu0, hJu1, hDm, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    norm_num
  refine ⟨hL, hgDFF, hgDFL, by rw [hgDFF, hgDFL]; norm_num, fun η hη0 hη1 ↦ ?_⟩
  rw [dffWeightStep_apply, dffWeightStep_apply, hgDFF, hgDFL, hL, hL, hL]
  simp only [smul_eq_mul]
  constructor <;> nlinarith

end SignReversalWitness

/-! ### 4. Inactive-constraint intertemporal sensitivity (`Intertemporal Gradient`) -/

section IntertemporalInactive

variable {X S SL U κ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup SL] [NormedSpace ℝ SL] [Finite κ]

/-- **Zero partial intertemporal sensitivity for inactive constraints (`Intertemporal Gradient`)**:
suppose at stage forecast `u₀ : U` and incoming state `s₀ : S`, the stage optimization layer
`s ↦ optLayer (s, u₀)` locally selects minimizers of a strictly convex objective `J` over
`Optimization.paramIneqFeasibleSet C g s` (where `C` and `J` do not depend on the state subspace
`ιL : SL →L[ℝ] S`, and `g` models the inequality constraints parameterized by the incoming state).
If all inequality constraints `g` are strictly slack at `(optLayer (s₀, u₀), s₀)`, then the partial
intertemporal Fréchet derivative with respect to `s^L` vanishes at `0`. -/
theorem hasFDerivAt_intertemporal_inactive_zero (ιL : SL →L[ℝ] S)
    {C : Set X} {J : X → ℝ} {g : κ → X → S → ℝ} {optLayer : S × U → X}
    {s₀ : S} {u₀ : U}
    (hJ : StrictConvexOn ℝ C J)
    (hxOpt : ∀ᶠ s in 𝓝 s₀,
      optLayer (s, u₀) ∈ Optimization.paramIneqFeasibleSet C g s ∧
        IsMinOn J (Optimization.paramIneqFeasibleSet C g s) (optLayer (s, u₀)))
    (hslack : Optimization.IsStrictlySlackAt g (optLayer (s₀, u₀)) s₀)
    (hgx : ∀ j, ContinuousAt (fun x ↦ g j x s₀) (optLayer (s₀, u₀)))
    (hgs : ∀ j, ContinuousAt (fun s ↦ g j (optLayer (s₀, u₀)) s) s₀) :
    HasFDerivAt (fun δ : SL ↦ optLayer (s₀ + ιL δ, u₀)) (0 : SL →L[ℝ] X) 0 :=
  Optimization.hasFDerivAt_partial_zero_of_strictConvexOn_isStrictlySlackAt
    (xStar := fun s ↦ optLayer (s, u₀)) ιL hJ hxOpt hslack hgx hgs

/-- Under the hypotheses of `hasFDerivAt_intertemporal_inactive_zero`, the partial intertemporal
Fréchet derivative `fderiv ℝ (fun δ : SL ↦ optLayer (s₀ + ιL δ, u₀)) 0` is the zero operator. -/
theorem fderiv_intertemporal_inactive_eq_zero (ιL : SL →L[ℝ] S)
    {C : Set X} {J : X → ℝ} {g : κ → X → S → ℝ} {optLayer : S × U → X}
    {s₀ : S} {u₀ : U}
    (hJ : StrictConvexOn ℝ C J)
    (hxOpt : ∀ᶠ s in 𝓝 s₀,
      optLayer (s, u₀) ∈ Optimization.paramIneqFeasibleSet C g s ∧
        IsMinOn J (Optimization.paramIneqFeasibleSet C g s) (optLayer (s, u₀)))
    (hslack : Optimization.IsStrictlySlackAt g (optLayer (s₀, u₀)) s₀)
    (hgx : ∀ j, ContinuousAt (fun x ↦ g j x s₀) (optLayer (s₀, u₀)))
    (hgs : ∀ j, ContinuousAt (fun s ↦ g j (optLayer (s₀, u₀)) s) s₀) :
    fderiv ℝ (fun δ : SL ↦ optLayer (s₀ + ιL δ, u₀)) 0 = 0 :=
  (hasFDerivAt_intertemporal_inactive_zero ιL hJ hxOpt hslack hgx hgs).fderiv

/-- **Active-vs-inactive intertemporal gradient mismatch witness**: for the strictly convex stage
problem `min_x (x - u)^2` subject to `x - s ≤ 0` (`x^*(s, u) = min u s`) at nominal state `s₀ = 1`
along `ιL = id : ℝ →L[ℝ] ℝ`:
- under true parameter `uTrue = 0 < 1`, the optimal decision `x^* = 0` is strictly slack (`-1 < 0`)
  and the intertemporal derivative `∂x^*/∂s^L` vanishes (`= 0`);
- under predicted parameter `uPred = 2 > 1`, the optimal decision `x^* = 1` activates the
  constraint (`1 - 1 = 0`, not strictly slack) and the estimated intertemporal derivative
  `∂x^*/∂s^L` is non-zero (`≠ 0`). -/
theorem intertemporal_inactive_active_mismatch_witness :
    let ιL : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let g : Unit → ℝ → ℝ → ℝ := fun _ x s ↦ x - s
    let optLayer : ℝ × ℝ → ℝ := fun p ↦ min p.2 p.1
    let s₀ : ℝ := 1
    let uTrue : ℝ := 0
    let uPred : ℝ := 2
    Optimization.IsStrictlySlackAt g (optLayer (s₀, uTrue)) s₀ ∧
      fderiv ℝ (fun δ : ℝ ↦ optLayer (s₀ + ιL δ, uTrue)) 0 = 0 ∧
      ¬ Optimization.IsStrictlySlackAt g (optLayer (s₀, uPred)) s₀ ∧
      fderiv ℝ (fun δ : ℝ ↦ optLayer (s₀ + ιL δ, uPred)) 0 ≠ 0 := by
  intro ιL g optLayer s₀ uTrue uPred
  have hshift : ∀ u : ℝ, (fun δ : ℝ ↦ optLayer (s₀ + ιL δ, u)) =
      fun δ : ℝ ↦ min u (1 + δ) := fun _ ↦ rfl
  refine ⟨fun _ ↦ ?_, ?_, fun hslack ↦ ?_, ?_⟩
  · change min (0 : ℝ) 1 - 1 < 0
    norm_num
  · rw [hshift uTrue]
    have heq : (fun δ : ℝ ↦ min (0 : ℝ) (1 + δ)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun δ hδ ↦ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hδ
        exact min_eq_left (by linarith)
    exact ((hasFDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq heq).fderiv
  · have hlt : min (2 : ℝ) 1 - 1 < 0 := hslack ()
    norm_num at hlt
  · rw [hshift uPred]
    have heq : (fun δ : ℝ ↦ min (2 : ℝ) (1 + δ)) =ᶠ[𝓝 (0 : ℝ)] fun δ : ℝ ↦ 1 + δ :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun δ hδ ↦ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hδ
        exact min_eq_right (by linarith)
    have hfd : fderiv ℝ (fun δ : ℝ ↦ min (2 : ℝ) (1 + δ)) 0 = ContinuousLinearMap.id ℝ ℝ :=
      (((hasFDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).congr_of_eventuallyEq heq).fderiv
    intro hzero
    have h1 := DFunLike.congr_fun (hfd.symm.trans hzero) (1 : ℝ)
    simp at h1

end IntertemporalInactive

end Papers.arxiv_2405_14719
