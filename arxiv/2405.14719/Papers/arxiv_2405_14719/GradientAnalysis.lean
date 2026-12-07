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
   `fderiv_intertemporal_inactive_eq_zero`), plus active-vs-inactive and mixed 2D witnesses
   (`intertemporal_inactive_active_mismatch_witness`,
   `intertemporal_mixed_active_inactive_witness`).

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
  `fderiv_intertemporal_inactive_eq_zero`, `intertemporal_inactive_active_mismatch_witness`,
  `intertemporal_mixed_active_inactive_witness`.

## Formalization Notes

None.
-/

public section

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

/-- **Recursive stage-`k` decision Fréchet chain rule (Equation (8))**:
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
@[expose] noncomputable def dffStateJac (P : X →L[ℝ] S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (w₀ : W) (j : ℕ) : S →L[ℝ] X :=
  (fderiv ℝ (optLayer (ψ₀ + j))
    (dffStateSeq P optLayer forecast z ψ₀ sInit j w₀, forecast (z (ψ₀ + j)) w₀)).comp
    (ContinuousLinearMap.inl ℝ S U)

/-- Direct forecast Jacobian `∂x^*_{ψ₀ + j}/∂θ̂_{ψ₀ + j}` of the stage optimization layer
evaluated along the DFF rollout at `w₀`. -/
@[expose] noncomputable def dffControlJac (P : X →L[ℝ] S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (w₀ : W) (j : ℕ) : U →L[ℝ] X :=
  (fderiv ℝ (optLayer (ψ₀ + j))
    (dffStateSeq P optLayer forecast z ψ₀ sInit j w₀, forecast (z (ψ₀ + j)) w₀)).comp
    (ContinuousLinearMap.inr ℝ S U)

/-- Forecast-model Jacobian `∂m^h(z_{ψ₀ + j}; W)/∂W` evaluated at `w₀`. -/
@[expose] noncomputable def dffForecastJac (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (w₀ : W)
    (j : ℕ) : W →L[ℝ] U :=
  fderiv ℝ (forecast (z (ψ₀ + j))) w₀

/-- **Unrolled DFF state-path gradient adjustment (`State-Path Gradient Adjustment`)**: cumulative
downstream sensitivity at stage `k` induced by strictly earlier forecasts `j < k` propagating
through `Dynamics.rolloutPropagator`. -/
@[expose] noncomputable def dffStatePathAdjustment (P : X →L[ℝ] S) (optLayer : ℕ → S × U → X)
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
@[expose] noncomputable def dflMyopicDecisionSensitivity (P : X →L[ℝ] S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (w₀ : W) (k : ℕ) : W →L[ℝ] X :=
  (dffControlJac P optLayer forecast z ψ₀ sInit w₀ k).comp (dffForecastJac forecast z ψ₀ w₀ k)

theorem dflMyopicDecisionSensitivity_def (P : X →L[ℝ] S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (w₀ : W) (k : ℕ) :
    dflMyopicDecisionSensitivity P optLayer forecast z ψ₀ sInit w₀ k =
      (dffControlJac P optLayer forecast z ψ₀ sInit w₀ k).comp
        (dffForecastJac forecast z ψ₀ w₀ k) := rfl

/-- Conventional myopic DFL stage-`k` cost sensitivity
`Df ∘L dflMyopicDecisionSensitivity ... k`. -/
@[expose] noncomputable def dflMyopicStageSensitivity (P : X →L[ℝ] S) (optLayer : ℕ → S × U → X)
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
    let forecast : ℕ → ℝ → ℝ := fun _ w ↦ w
    let z : ℕ → ℕ := fun k ↦ k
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
suppose at stage forecast `u₀ : U` and nominal incoming state `s₀ : S`, the stage optimization
layer `s ↦ optLayer (s, u₀)` locally selects minimizers of a strictly convex objective `J` over
`Optimization.paramIneqFeasibleSet (C s) g s` along the perturbation slice `δ ↦ s₀ + ιL δ` of a
state subspace `ιL : SL →L[ℝ] S`, where:
- the base constraint set `C : S → Set X` (encoding equalities and any constraints on complementary
  state coordinates) is locally constant along `s₀ + ιL δ`, and
- every inequality constraint `g j` is either strictly slack at `(optLayer (s₀, u₀), s₀)` (with
  continuity in `x` and along `δ ↦ s₀ + ιL δ`) or locally constant along `s₀ + ιL δ` and convex
  in `x` on `C s₀` (allowing active constraints on complementary state coordinates).

Then the partial intertemporal Fréchet derivative with respect to `s^L` vanishes at `0`. -/
theorem hasFDerivAt_intertemporal_inactive_zero (ιL : SL →L[ℝ] S)
    {C : S → Set X} {J : X → ℝ} {g : κ → X → S → ℝ} {optLayer : S × U → X}
    {s₀ : S} {u₀ : U}
    (hC : ∀ᶠ δ in 𝓝 (0 : SL), C (s₀ + ιL δ) = C s₀)
    (hJ : StrictConvexOn ℝ (C s₀) J)
    (hxOpt : ∀ᶠ δ in 𝓝 (0 : SL),
      optLayer (s₀ + ιL δ, u₀) ∈
          Optimization.paramIneqFeasibleSet (C (s₀ + ιL δ)) g (s₀ + ιL δ) ∧
        IsMinOn J
          (Optimization.paramIneqFeasibleSet (C (s₀ + ιL δ)) g (s₀ + ιL δ))
          (optLayer (s₀ + ιL δ, u₀)))
    (hg : ∀ j,
      (g j (optLayer (s₀, u₀)) s₀ < 0 ∧
        ContinuousAt (fun x ↦ g j x s₀) (optLayer (s₀, u₀)) ∧
        ContinuousAt (fun δ ↦ g j (optLayer (s₀, u₀)) (s₀ + ιL δ)) 0) ∨
      ((∀ᶠ δ in 𝓝 (0 : SL), ∀ x ∈ C s₀, g j x (s₀ + ιL δ) = g j x s₀) ∧
        ConvexOn ℝ (C s₀) (fun x ↦ g j x s₀))) :
    HasFDerivAt (fun δ : SL ↦ optLayer (s₀ + ιL δ, u₀)) (0 : SL →L[ℝ] X) 0 := by
  classical
  let x₀ : X := optLayer (s₀, u₀)
  let P_slack : κ → Prop := fun j ↦
    g j x₀ s₀ < 0 ∧
      ContinuousAt (fun x ↦ g j x s₀) x₀ ∧
      ContinuousAt (fun δ ↦ g j x₀ (s₀ + ιL δ)) 0
  let κSlack := {j : κ // P_slack j}
  let κFixed := {j : κ // ¬ P_slack j}
  let C_eff : Set X := {x ∈ C s₀ | ∀ j : κFixed, g j.1 x s₀ ≤ 0}
  let g_slack : κSlack → X → SL → ℝ := fun j x δ ↦ g j.1 x (s₀ + ιL δ)
  have hfixed_spec : ∀ j : κFixed,
      (∀ᶠ δ in 𝓝 (0 : SL), ∀ x ∈ C s₀, g j.1 x (s₀ + ιL δ) = g j.1 x s₀) ∧
        ConvexOn ℝ (C s₀) (fun x ↦ g j.1 x s₀) :=
    fun j ↦ (hg j.1).resolve_left j.2
  have hC_eff_convex : Convex ℝ C_eff := by
    have heqC : C_eff = C s₀ ∩ ⋂ j : κFixed, {x ∈ C s₀ | g j.1 x s₀ ≤ 0} := by
      ext x
      simp only [C_eff, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨hxC, hgx⟩ ↦ ⟨hxC, fun j ↦ ⟨hxC, hgx j⟩⟩,
        fun ⟨hxC, hgx⟩ ↦ ⟨hxC, fun j ↦ (hgx j).2⟩⟩
    rw [heqC]
    exact hJ.1.inter (convex_iInter fun j ↦ (hfixed_spec j).2.convex_le 0)
  have hJ_eff : StrictConvexOn ℝ C_eff J :=
    ⟨hC_eff_convex, fun x hx y hy hne a b ha hb hab ↦ hJ.2 hx.1 hy.1 hne ha hb hab⟩
  have hfixed_ev : ∀ᶠ δ in 𝓝 (0 : SL),
      ∀ j : κFixed, ∀ x ∈ C s₀, g j.1 x (s₀ + ιL δ) = g j.1 x s₀ :=
    Filter.eventually_all.mpr fun j ↦ (hfixed_spec j).1
  have h_feas_eq : ∀ᶠ δ in 𝓝 (0 : SL),
      Optimization.paramIneqFeasibleSet (C (s₀ + ιL δ)) g (s₀ + ιL δ) =
        Optimization.paramIneqFeasibleSet C_eff g_slack δ := by
    refine (hC.and hfixed_ev).mono fun δ ⟨hCδ, hfixδ⟩ ↦ ?_
    ext x
    simp only [Optimization.mem_paramIneqFeasibleSet_iff, hCδ, C_eff, g_slack,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxC, hgx⟩
      exact ⟨⟨hxC, fun j ↦ (hfixδ j x hxC) ▸ hgx j.1⟩, fun j ↦ hgx j.1⟩
    · rintro ⟨⟨hxC, hfix_le⟩, hslack_le⟩
      refine ⟨hxC, fun j ↦ ?_⟩
      by_cases hj : P_slack j
      · exact hslack_le ⟨j, hj⟩
      · rw [hfixδ ⟨j, hj⟩ x hxC]
        exact hfix_le ⟨j, hj⟩
  have hxStar : ∀ᶠ δ in 𝓝 (0 : SL),
      optLayer (s₀ + ιL δ, u₀) ∈ Optimization.paramIneqFeasibleSet C_eff g_slack δ ∧
        IsMinOn J (Optimization.paramIneqFeasibleSet C_eff g_slack δ)
          (optLayer (s₀ + ιL δ, u₀)) :=
    (hxOpt.and h_feas_eq).mono fun δ ⟨hopt, hfeq⟩ ↦ hfeq ▸ hopt
  have hslack : Optimization.IsStrictlySlackAt g_slack (optLayer (s₀ + ιL 0, u₀)) 0 := by
    intro j
    simpa only [g_slack, map_zero, add_zero] using j.2.1
  have hgx : ∀ j : κSlack, ContinuousAt (fun x ↦ g_slack j x 0) (optLayer (s₀ + ιL 0, u₀)) := by
    intro j
    simpa only [g_slack, map_zero, add_zero] using j.2.2.1
  have hgδ : ∀ j : κSlack, ContinuousAt (fun δ ↦ g_slack j (optLayer (s₀ + ιL 0, u₀)) δ) 0 := by
    intro j
    simpa only [g_slack, map_zero, add_zero] using j.2.2.2
  exact Optimization.hasFDerivAt_zero_of_strictConvexOn_isStrictlySlackAt
    (xStar := fun δ ↦ optLayer (s₀ + ιL δ, u₀)) hJ_eff hxStar hslack hgx hgδ

/-- Under the hypotheses of `hasFDerivAt_intertemporal_inactive_zero`, the partial intertemporal
Fréchet derivative `fderiv ℝ (fun δ : SL ↦ optLayer (s₀ + ιL δ, u₀)) 0` is the zero operator. -/
theorem fderiv_intertemporal_inactive_eq_zero (ιL : SL →L[ℝ] S)
    {C : S → Set X} {J : X → ℝ} {g : κ → X → S → ℝ} {optLayer : S × U → X}
    {s₀ : S} {u₀ : U}
    (hC : ∀ᶠ δ in 𝓝 (0 : SL), C (s₀ + ιL δ) = C s₀)
    (hJ : StrictConvexOn ℝ (C s₀) J)
    (hxOpt : ∀ᶠ δ in 𝓝 (0 : SL),
      optLayer (s₀ + ιL δ, u₀) ∈
          Optimization.paramIneqFeasibleSet (C (s₀ + ιL δ)) g (s₀ + ιL δ) ∧
        IsMinOn J
          (Optimization.paramIneqFeasibleSet (C (s₀ + ιL δ)) g (s₀ + ιL δ))
          (optLayer (s₀ + ιL δ, u₀)))
    (hg : ∀ j,
      (g j (optLayer (s₀, u₀)) s₀ < 0 ∧
        ContinuousAt (fun x ↦ g j x s₀) (optLayer (s₀, u₀)) ∧
        ContinuousAt (fun δ ↦ g j (optLayer (s₀, u₀)) (s₀ + ιL δ)) 0) ∨
      ((∀ᶠ δ in 𝓝 (0 : SL), ∀ x ∈ C s₀, g j x (s₀ + ιL δ) = g j x s₀) ∧
        ConvexOn ℝ (C s₀) (fun x ↦ g j x s₀))) :
    fderiv ℝ (fun δ : SL ↦ optLayer (s₀ + ιL δ, u₀)) 0 = 0 :=
  (hasFDerivAt_intertemporal_inactive_zero ιL hC hJ hxOpt hg).fderiv

/-- **Active-vs-inactive intertemporal gradient mismatch witness**: for the strictly convex stage
problem `min_x (x - u)^2` subject to `x - s ≤ 0` (`x^*(s, u) = min u s`) at nominal state `s₀ = 1`
along `ιL = id : ℝ →L[ℝ] ℝ`:
- `optLayer (s, u) = min u s` is feasible and globally minimizes `(x - u)^2` subject to
  `x - s ≤ 0` for all `s, u`;
- under true parameter `uTrue = 0 < 1`, the optimal decision `x^* = 0` is strictly slack (`-1 < 0`)
  and the intertemporal derivative `∂x^*/∂s^L` vanishes (`= 0`);
- under predicted parameter `uPred = 2 > 1`, the optimal decision `x^* = 1` activates the
  constraint (`1 - 1 = 0`, not strictly slack) and the estimated intertemporal derivative
  `∂x^*/∂s^L` is non-zero (`≠ 0`). -/
theorem intertemporal_inactive_active_mismatch_witness :
    let ιL : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let g : Fin 1 → ℝ → ℝ → ℝ := fun _ x s ↦ x - s
    let obj : ℝ → ℝ → ℝ := fun x u ↦ (x - u) ^ 2
    let optLayer : ℝ × ℝ → ℝ := fun p ↦ min p.2 p.1
    let s₀ : ℝ := 1
    let uTrue : ℝ := 0
    let uPred : ℝ := 2
    (∀ s u,
      optLayer (s, u) ∈ Optimization.paramIneqFeasibleSet Set.univ g s ∧
        IsMinOn (fun x ↦ obj x u) (Optimization.paramIneqFeasibleSet Set.univ g s)
          (optLayer (s, u))) ∧
      Optimization.IsStrictlySlackAt g (optLayer (s₀, uTrue)) s₀ ∧
      fderiv ℝ (fun δ : ℝ ↦ optLayer (s₀ + ιL δ, uTrue)) 0 = 0 ∧
      ¬ Optimization.IsStrictlySlackAt g (optLayer (s₀, uPred)) s₀ ∧
      fderiv ℝ (fun δ : ℝ ↦ optLayer (s₀ + ιL δ, uPred)) 0 ≠ 0 := by
  intro ιL g obj optLayer s₀ uTrue uPred
  have hopt_all : ∀ s u,
      optLayer (s, u) ∈ Optimization.paramIneqFeasibleSet Set.univ g s ∧
        IsMinOn (fun x ↦ obj x u) (Optimization.paramIneqFeasibleSet Set.univ g s)
          (optLayer (s, u)) := by
    intro s u
    refine ⟨⟨trivial, fun _ ↦ sub_nonpos.mpr (min_le_right u s)⟩, fun x hx ↦ ?_⟩
    have hxs : x ≤ s := sub_nonpos.mp (hx.2 0)
    dsimp only [optLayer, obj]
    rcases le_total u s with hus | hsu
    · rw [min_eq_left hus, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [min_eq_right hsu]
      exact sub_nonneg.mp <| by
        calc (0 : ℝ) ≤ (s - x) * (2 * u - s - x) := mul_nonneg (sub_nonneg.mpr hxs) (by linarith)
          _ = (x - u) ^ 2 - (s - u) ^ 2 := by ring
  have hshift : ∀ u : ℝ, (fun δ : ℝ ↦ optLayer (s₀ + ιL δ, u)) =
      fun δ : ℝ ↦ min u (1 + δ) := fun _ ↦ rfl
  refine ⟨hopt_all, fun _ ↦ ?_, ?_, fun hslack ↦ ?_, ?_⟩
  · change min (0 : ℝ) 1 - 1 < 0
    norm_num
  · have hJ : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ obj x uTrue) := by
      refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
      have hb' : b = 1 - a := by linarith
      have hid : a * obj x uTrue + b * obj y uTrue - obj (a • x + b • y) uTrue =
          a * b * (x - y) ^ 2 := by
        dsimp [obj]
        rw [hb']
        ring
      have hpos : 0 < a * b * (x - y) ^ 2 := by
        have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        positivity
      linarith [show a • obj x uTrue = a * obj x uTrue from rfl,
        show b • obj y uTrue = b * obj y uTrue from rfl]
    refine fderiv_intertemporal_inactive_eq_zero ιL
      (C := fun _ ↦ Set.univ) (J := fun x ↦ obj x uTrue) (g := g) (optLayer := optLayer)
      (s₀ := s₀) (u₀ := uTrue) (Filter.Eventually.of_forall fun _ ↦ rfl) hJ
      (Filter.Eventually.of_forall fun δ ↦ hopt_all (s₀ + ιL δ) uTrue)
      (fun _ ↦ Or.inl ⟨by change min (0 : ℝ) 1 - 1 < 0; norm_num,
        continuousAt_id.sub continuousAt_const,
        continuousAt_const.sub (continuousAt_const.add continuousAt_id)⟩)
  · have hlt : min (2 : ℝ) 1 - 1 < 0 := hslack 0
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

/-- **Mixed active/inactive 2D intertemporal gradient witness**: on `X = ℝ × ℝ`, `S = ℝ × ℝ`,
with complementary coordinate `s.1` entering an active constraint `x.1 - s.1 ≤ 0` and inactive
subspace `SL = ℝ` (`ιL = inr`, coordinate `s.2`) entering a strictly slack constraint
`x.2 - s.2 ≤ 0` at `s₀ = (1, 1)` and `u₀ = (2, 0)` for `min_x (x.1 - 2)^2 + (x.2 - 0)^2`:
- `optLayer (s, u) = (min u.1 s.1, min u.2 s.2)` is the feasible global minimizer for all `s, u`;
- constraint `0` (`x.1 - s.1 ≤ 0`) is active (`= 0`) while constraint `1` (`x.2 - s.2 ≤ 0`) is
  strictly slack (`< 0`);
- `hasFDerivAt_intertemporal_inactive_zero` yields zero partial derivative along `ιL = inr`, while
  the partial derivative along the active complementary direction `ιA = inl` is non-zero. -/
theorem intertemporal_mixed_active_inactive_witness :
    let ιL : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
    let ιA : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
    let g : Fin 2 → (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun j x s ↦ if j = 0 then x.1 - s.1 else x.2 - s.2
    let obj : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun x u ↦ (x.1 - u.1) ^ 2 + (x.2 - u.2) ^ 2
    let optLayer : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ (min p.2.1 p.1.1, min p.2.2 p.1.2)
    let s₀ : ℝ × ℝ := (1, 1)
    let u₀ : ℝ × ℝ := (2, 0)
    (∀ s u,
      optLayer (s, u) ∈ Optimization.paramIneqFeasibleSet Set.univ g s ∧
        IsMinOn (fun x ↦ obj x u) (Optimization.paramIneqFeasibleSet Set.univ g s)
          (optLayer (s, u))) ∧
      g 0 (optLayer (s₀, u₀)) s₀ = 0 ∧
      g 1 (optLayer (s₀, u₀)) s₀ < 0 ∧
      fderiv ℝ (fun δ : ℝ ↦ optLayer (s₀ + ιL δ, u₀)) 0 = 0 ∧
      fderiv ℝ (fun δ : ℝ ↦ optLayer (s₀ + ιA δ, u₀)) 0 ≠ 0 := by
  intro ιL ιA g obj optLayer s₀ u₀
  have hopt_all : ∀ s u,
      optLayer (s, u) ∈ Optimization.paramIneqFeasibleSet Set.univ g s ∧
        IsMinOn (fun x ↦ obj x u) (Optimization.paramIneqFeasibleSet Set.univ g s)
          (optLayer (s, u)) := by
    intro s u
    refine ⟨⟨trivial, fun j ↦ ?_⟩, fun x hx ↦ ?_⟩
    · fin_cases j <;> simp [g, optLayer]
    · have h0 : x.1 ≤ s.1 := sub_nonpos.mp (by simpa [g] using hx.2 0)
      have h1 : x.2 ≤ s.2 := sub_nonpos.mp (by simpa [g] using hx.2 1)
      have le1 : ((optLayer (s, u)).1 - u.1) ^ 2 ≤ (x.1 - u.1) ^ 2 := by
        dsimp only [optLayer]
        rcases le_total u.1 s.1 with hus | hsu
        · rw [min_eq_left hus, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
        · rw [min_eq_right hsu]
          exact sub_nonneg.mp <| by
            calc (0 : ℝ) ≤ (s.1 - x.1) * (2 * u.1 - s.1 - x.1) :=
                  mul_nonneg (sub_nonneg.mpr h0) (by linarith)
              _ = (x.1 - u.1) ^ 2 - (s.1 - u.1) ^ 2 := by ring
      have le2 : ((optLayer (s, u)).2 - u.2) ^ 2 ≤ (x.2 - u.2) ^ 2 := by
        dsimp only [optLayer]
        rcases le_total u.2 s.2 with hus | hsu
        · rw [min_eq_left hus, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
        · rw [min_eq_right hsu]
          exact sub_nonneg.mp <| by
            calc (0 : ℝ) ≤ (s.2 - x.2) * (2 * u.2 - s.2 - x.2) :=
                  mul_nonneg (sub_nonneg.mpr h1) (by linarith)
              _ = (x.2 - u.2) ^ 2 - (s.2 - u.2) ^ 2 := by ring
      exact add_le_add le1 le2
  have hg0 : g 0 (optLayer (s₀, u₀)) s₀ = 0 := by
    change min (2 : ℝ) 1 - 1 = 0
    norm_num
  have hg1 : g 1 (optLayer (s₀, u₀)) s₀ < 0 := by
    change min (0 : ℝ) 1 - 1 < 0
    norm_num
  have hJ : StrictConvexOn ℝ Set.univ (fun x : ℝ × ℝ ↦ obj x u₀) := by
    refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
    have hb' : b = 1 - a := by linarith
    have hid : a * obj x u₀ + b * obj y u₀ - obj (a • x + b • y) u₀ =
        a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
      dsimp [obj]
      rw [hb']
      ring
    have hxy : 0 < (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
      by_cases h1 : x.1 = y.1
      · have h2 : x.2 ≠ y.2 := fun h2 ↦ hne (Prod.ext h1 h2)
        linarith [sq_nonneg (x.1 - y.1), sq_pos_of_ne_zero (sub_ne_zero.mpr h2)]
      · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h1), sq_nonneg (x.2 - y.2)]
    have hpos : 0 < a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by positivity
    linarith [show a • obj x u₀ = a * obj x u₀ from rfl,
      show b • obj y u₀ = b * obj y u₀ from rfl]
  have hfderivL : fderiv ℝ (fun δ : ℝ ↦ optLayer (s₀ + ιL δ, u₀)) 0 = 0 := by
    refine fderiv_intertemporal_inactive_eq_zero ιL
      (C := fun _ ↦ Set.univ) (J := fun x ↦ obj x u₀) (g := g) (optLayer := optLayer)
      (s₀ := s₀) (u₀ := u₀) (Filter.Eventually.of_forall fun _ ↦ rfl) hJ
      (Filter.Eventually.of_forall fun δ ↦ hopt_all (s₀ + ιL δ) u₀) fun j ↦ ?_
    rcases j with ⟨_ | _ | j, hj⟩
    · refine Or.inr ⟨Filter.Eventually.of_forall fun δ x _ ↦ ?_, ?_⟩
      · simp [g, ιL]
      · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
        have hb' : b = 1 - a := by linarith
        change (a • x + b • y).1 - s₀.1 ≤ a * (x.1 - s₀.1) + b * (y.1 - s₀.1)
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hb']
        linarith
    · refine Or.inl ⟨hg1, ?_, ?_⟩
      · change ContinuousAt (fun x : ℝ × ℝ ↦ x.2 - s₀.2) (optLayer (s₀, u₀))
        exact continuousAt_snd.sub continuousAt_const
      · change ContinuousAt (fun δ : ℝ ↦ (optLayer (s₀, u₀)).2 - (s₀.2 + δ)) 0
        exact continuousAt_const.sub (continuousAt_const.add continuousAt_id)
    · omega
  refine ⟨hopt_all, hg0, hg1, hfderivL, ?_⟩
  have heqA : (fun δ : ℝ ↦ optLayer (s₀ + ιA δ, u₀)) =ᶠ[𝓝 (0 : ℝ)] fun δ : ℝ ↦ (1 + δ, 0) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun δ hδ ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hδ
      simp only [optLayer, ιA, s₀, u₀, ContinuousLinearMap.inl_apply, Prod.fst_add,
        Prod.snd_add, add_zero]
      exact Prod.ext (min_eq_right (by linarith)) (min_eq_left (by norm_num))
  have hderivA : HasFDerivAt (fun δ : ℝ ↦ (1 + δ, (0 : ℝ)))
      (ContinuousLinearMap.inl ℝ ℝ ℝ) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).prodMk (hasFDerivAt_const (0 : ℝ) 0)
  have hfdA : fderiv ℝ (fun δ : ℝ ↦ optLayer (s₀ + ιA δ, u₀)) 0 =
      ContinuousLinearMap.inl ℝ ℝ ℝ :=
    (hderivA.congr_of_eventuallyEq heqA).fderiv
  intro hzero
  have h1 := DFunLike.congr_fun (hfdA.symm.trans hzero) (1 : ℝ)
  simp at h1

end IntertemporalInactive

end Papers.arxiv_2405_14719
