module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Caldana, Paola F. Antonietti, Luca
   Dede', "Discovering Artificial Viscosity Models for Discontinuous Galerkin Approximation of
   Conservation Laws using Physics-Informed Machine Learning", arXiv:2402.16517,
   https://arxiv.org/abs/2402.16517, DOI: https://doi.org/10.1016/j.jcp.2024.113476. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2402_16517.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physics-Informed Machine Learning Loss and Training Algorithm for Neural Artificial Viscosity

Formalization of Section 4 (`\label{sec:physics-informed-machine-learning}`, lines 439–675) of
Matteo Caldana, Paola F. Antonietti, and Luca Dede', *"Discovering Artificial Viscosity Models for
Discontinuous Galerkin approximation of Conservation Laws using Physics-Informed Machine Learning"*
(`arXiv:2402.16517v2`, *Journal of Computational Physics*, DOI `10.1016/j.jcp.2024.113476`).

## Main declarations

* **Closed-loop differentiable DG-viscosity rollout**:
  `closedLoopRollout`, `policyRollout`, `hasFDerivAt_closedLoopRollout_succ`,
  `differentiable_closedLoopRollout`, `contDiff_closedLoopRollout`,
  `differentiable_policyRollout`, `contDiff_policyRollout`.
* **Discrete error metrics, regularizers, and PIML trajectory loss**:
  `vecQNormPow_eq_zero_iff`, `vecQNorm_eq_zero_iff`, `stateErrorMetric`, `stateErrorMetric_comm`,
  `stateErrorMetric_eq_zero_iff`, `gradErrorMetric`, `gradErrorMetric_eq_zero_iff`,
  `jumpErrorMetric`, `jumpErrorMetric_eq_zero_iff`, `overshootVec`, `undershootVec`,
  `overshootUndershootMetric`, `overshootUndershootLiteral`, `overshootUndershootMetric_self`,
  `overshootUndershootMetric_eq_zero_iff`, `overshootUndershootLiteral_ne_zero_exact_fin2`,
  `massVariationMetric`, `massVariationMetric_eq_zero_iff`,
  `abs_mass_drift_le_sum_massVariationMetric`, `viscPenalizationMetric`, `pimlDefaultStabEps`,
  `supervisedViscPenalty`, `viscPenalization_denom_pos`, `viscPenalizationMetric_nonneg`,
  `viscPenalizationMetric_mono_visc`, `viscPenalizationMetric_antitone_gradNorm`, `pimlStepLoss`,
  `pimlTrajectoryLoss`, `pimlTrajectoryLoss_nonneg`, `pimlTrajectoryLoss_self`,
  `pimlTrajectoryLoss_eq_zero_imp`, `isMinOn_pimlTrajectoryLoss`, `pimlPaperStepLoss1`,
  `pimlPaperTrajectoryLoss1`, `pimlPaperTrajectoryLoss1_nonneg`.
* **Decoupled AdamW, minibatch partition, plateau scheduler, rollback, and adaptive horizon**:
  `adamWStep`, `adamWDefaultWeightDecay`, `adamWStep_zero_weightDecay`,
  `adamWStep_params_decoupled`, `adamWStep_secondMoment_nonneg`, `adamWStep_denom_pos`,
  `adamW_defaultParams_admissible`, `adamWStep_init_zero_grad_params`, `numMinibatches`,
  `minibatchIndices`, `numMinibatches_eq_ceil_div`, `pairwiseDisjoint_minibatchIndices`,
  `biUnion_minibatchIndices`, `sum_minibatch_perm_eq`, `defaultPlateauPatience`,
  `plateauSchedulerStep`, `plateauSchedulerStep_pos`, `plateauSchedulerStep_le`,
  `iterate_plateauSchedulerStep_of_le`, `defaultMaxLossThreshold`, `checkpointTestStepLiteral`,
  `checkpointTestStep`, `checkpointTestStep_of_unstable`, `checkpointEpochRollout`,
  `checkpointTestStepLiteral_unreachable_rollback`,
  `checkpointTestStepLiteral_unreachable_rollback_fin2`, `checkpointEpochRollout_invariants`,
  `scalarClip`, `scalarClip_bounds`, `scalarClip_of_mem_Icc`, `adaptiveStepIncrement`,
  `adaptiveStepIncrement_bounds`, `multiStepHorizon`, `multiStepHorizon_strictMono`,
  `targetN_le_multiStepHorizon`, `avgLossPerTimestep`, `IsAcceptableHorizonStep`,
  `adaptiveAlphaStep`, `isAcceptableHorizonStep_adaptiveAlphaStep`, `unboundedAdaptiveAlphaStep`,
  `unboundedAdaptiveAlphaStep_mem`, `le_unboundedAdaptiveAlphaStep`,
  `isGreatest_unboundedAdaptiveAlphaStep`, `unboundedAdaptiveAlphaStep_eq_adaptiveAlphaStep`,
  `adaptiveStepIncrement_eq_neMax_of_avgLoss_lt`, `lossDrivenHorizon`,
  `lossDrivenHorizon_strictMono`, `targetN_le_lossDrivenHorizon`.

## Source correspondence

* `main.tex`, Section 4.1 (`\label{sec:loss}`, lines 441–524):
  closed-loop differentiable rollout (`main.tex:441, 452–459`), PIML trajectory `q`-loss `Eq. (15)`
  (`\label{eq:loss}`, `main.tex:463–469`), discrete error and regularizer metrics `Eqs. (17)–(22)`
  (`\label{eq:err-metric}`,
  `\label{eq:ou-metric}` as `Eq. (20)`,
  `main.tex:480–518`), and the `q = 1` `{o/u, vp}` loss specialization (`main.tex:519–521`).
* `main.tex`, Section 4.2 (`\label{sec:training-algo}`,
  Algorithm 1 `\label{a:train}`, lines 525–593) and Section 4.3 (`main.tex:663`): decoupled
  weight-decay AdamW (`main.tex:540, 571, 663`), minibatch partitioning (`main.tex:533–539`),
  reduce-on-plateau scheduler (`main.tex:572`), instability rollback (`main.tex:530, 545–550, 577,
  592`), and adaptive horizon growth `N_e = clip(N_e^min, N_e^α, N_e^max)` (`main.tex:584–589`).

## Formalization Notes

* **Parenthesization discrepancy in `Eq. (20)` (`\label{eq:ou-metric}`, `main.tex:498–505`)**:
  The displayed formula multiplies only `U^n` by the indicator before subtracting `max U^n_ref` and
  `min U^n_ref`, whereas `main.tex:505` restricts evaluation to entries meeting the indicator. At
  `q = 1` on `Fin 2` with `u = uRef = ![1, 2]`, `overshootUndershootLiteral_ne_zero_exact_fin2`
  proves `overshootUndershootLiteral 1 ![1, 2] ![1, 2] = 6 ≠ 0` while
  `overshootUndershootMetric 1 ![1, 2] ![1, 2] = 0`.
* **Pseudocode state-update and batch-index notes in Algorithm 1 (`\label{a:train}`,
  `main.tex:537, 545–550`)**:
  Lines 16–17 test `L_test < L_best` (`L_best = ∞` initially) without updating `L_best ← L_test`
  and place `L_test > L_max` in an `else if` branch, making rollback unreachable and overwriting
  `θ*` on unstable losses (`checkpointTestStepLiteral_unreachable_rollback`); `checkpointTestStep`
  checks `L_max < L_test` first and updates `bestLoss`. Line 9 also writes `j N_B` for the inner
  batch lower bound rather than `i N_B`, modeled as `batchIdx * batchSize` in `minibatchIndices`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_16517

/-! ### Closed-Loop Differentiable DG-Viscosity Rollout -/

section ClosedLoopRollout

/-- Closed-loop discrete trajectory iterating `stepOp : E → Θ → E` from `u₀ : E` at `θ : Θ`. -/
def closedLoopRollout {E Θ : Type*} (stepOp : E → Θ → E) (u₀ : E) (θ : Θ) : ℕ → E
  | 0 => u₀
  | n + 1 => stepOp (closedLoopRollout stepOp u₀ θ n) θ
theorem closedLoopRollout_def {E Θ : Type*} (stepOp : E → Θ → E) (u₀ : E) (θ : Θ) :
    closedLoopRollout stepOp u₀ θ = Nat.rec u₀ (fun _ u ↦ stepOp u θ) := by
  funext n; induction n with | zero => rfl | succ _ ih => exact congrArg (fun u ↦ stepOp u θ) ih
@[simp, grind =] theorem closedLoopRollout_zero {E Θ : Type*} (stepOp : E → Θ → E)
    (u₀ : E) (θ : Θ) : closedLoopRollout stepOp u₀ θ 0 = u₀ := rfl
@[simp, grind =] theorem closedLoopRollout_succ {E Θ : Type*} (stepOp : E → Θ → E)
    (u₀ : E) (θ : Θ) (n : ℕ) :
    closedLoopRollout stepOp u₀ θ (n + 1) = stepOp (closedLoopRollout stepOp u₀ θ n) θ := rfl

/-- Policy-mediated closed-loop trajectory coupling a solver step `dgStep : E → M → E` with a
feedback policy `viscPolicy : E → Θ → M` from initial state `u₀ : E`. -/
def policyRollout {E M Θ : Type*} (dgStep : E → M → E) (viscPolicy : E → Θ → M)
    (u₀ : E) (θ : Θ) : ℕ → E :=
  closedLoopRollout (fun u θ' ↦ dgStep u (viscPolicy u θ')) u₀ θ
theorem policyRollout_def {E M Θ : Type*} (dgStep : E → M → E) (viscPolicy : E → Θ → M)
    (u₀ : E) (θ : Θ) : policyRollout dgStep viscPolicy u₀ θ =
      closedLoopRollout (fun u θ' ↦ dgStep u (viscPolicy u θ')) u₀ θ := rfl
@[simp, grind =] theorem policyRollout_zero {E M Θ : Type*} (dgStep : E → M → E)
    (viscPolicy : E → Θ → M) (u₀ : E) (θ : Θ) : policyRollout dgStep viscPolicy u₀ θ 0 = u₀ := rfl
@[simp, grind =] theorem policyRollout_succ {E M Θ : Type*} (dgStep : E → M → E)
    (viscPolicy : E → Θ → M) (u₀ : E) (θ : Θ) (n : ℕ) :
    policyRollout dgStep viscPolicy u₀ θ (n + 1) =
      dgStep (policyRollout dgStep viscPolicy u₀ θ n)
        (viscPolicy (policyRollout dgStep viscPolicy u₀ θ n) θ) := rfl

end ClosedLoopRollout

section ClosedLoopCalculus

variable {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Fréchet chain rule for `θ' ↦ closedLoopRollout stepOp u₀ θ' (n + 1)`. -/
theorem hasFDerivAt_closedLoopRollout_succ {stepOp : E → Θ → E} {u₀ : E} {θ : Θ} {n : ℕ}
    {Dstep : E × Θ →L[ℝ] E} {Du : Θ →L[ℝ] E}
    (hStep : HasFDerivAt (fun p : E × Θ ↦ stepOp p.1 p.2) Dstep
      (closedLoopRollout stepOp u₀ θ n, θ))
    (hPrev : HasFDerivAt (fun θ' ↦ closedLoopRollout stepOp u₀ θ' n) Du θ) :
    HasFDerivAt (fun θ' ↦ closedLoopRollout stepOp u₀ θ' (n + 1))
      (Dstep.comp (Du.prod (ContinuousLinearMap.id ℝ Θ))) θ :=
  HasFDerivAt.comp (f := fun θ' ↦ (closedLoopRollout stepOp u₀ θ' n, θ')) θ hStep
    (hPrev.prodMk (hasFDerivAt_id θ))
/-- Differentiability of `θ ↦ closedLoopRollout stepOp u₀ θ n` when `stepOp` is differentiable. -/
theorem differentiable_closedLoopRollout {stepOp : E → Θ → E}
    (hStep : Differentiable ℝ (fun p : E × Θ ↦ stepOp p.1 p.2)) (u₀ : E) (n : ℕ) :
    Differentiable ℝ (fun θ ↦ closedLoopRollout stepOp u₀ θ n) := by
  induction n with
  | zero => exact differentiable_const u₀
  | succ _ ih => exact hStep.comp (ih.prodMk differentiable_id :
      Differentiable ℝ fun θ ↦ (closedLoopRollout stepOp u₀ θ _, θ))
/-- `C^m` smoothness (`ContDiff ℝ m`) of `θ ↦ closedLoopRollout stepOp u₀ θ n`. -/
theorem contDiff_closedLoopRollout {stepOp : E → Θ → E} {m : WithTop ℕ∞}
    (hStep : ContDiff ℝ m (fun p : E × Θ ↦ stepOp p.1 p.2)) (u₀ : E) (n : ℕ) :
    ContDiff ℝ m (fun θ ↦ closedLoopRollout stepOp u₀ θ n) := by
  induction n with
  | zero => exact contDiff_const
  | succ _ ih => exact hStep.comp (ih.prodMk contDiff_id :
      ContDiff ℝ m fun θ ↦ (closedLoopRollout stepOp u₀ θ _, θ))
end ClosedLoopCalculus

section PolicyRolloutCalculus

variable {E M Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Differentiability of `θ ↦ policyRollout dgStep viscPolicy u₀ θ n` over `ℝ`. -/
theorem differentiable_policyRollout {dgStep : E → M → E} {viscPolicy : E → Θ → M}
    (hDG : Differentiable ℝ (fun p : E × M ↦ dgStep p.1 p.2))
    (hVisc : Differentiable ℝ (fun p : E × Θ ↦ viscPolicy p.1 p.2)) (u₀ : E) (n : ℕ) :
    Differentiable ℝ (fun θ ↦ policyRollout dgStep viscPolicy u₀ θ n) := by
  rw [funext (fun θ ↦ congrFun (policyRollout_def dgStep viscPolicy u₀ θ) n)]
  have hPair : Differentiable ℝ (fun p : E × Θ ↦ (p.1, viscPolicy p.1 p.2)) :=
    differentiable_fst.prodMk hVisc
  have hStep : Differentiable ℝ (fun p : E × Θ ↦ dgStep p.1 (viscPolicy p.1 p.2)) := hDG.comp hPair
  exact differentiable_closedLoopRollout hStep u₀ n

/-- `C^m` smoothness (`ContDiff ℝ m`) of `θ ↦ policyRollout dgStep viscPolicy u₀ θ n`. -/
theorem contDiff_policyRollout {dgStep : E → M → E} {viscPolicy : E → Θ → M} {m : WithTop ℕ∞}
    (hDG : ContDiff ℝ m (fun p : E × M ↦ dgStep p.1 p.2))
    (hVisc : ContDiff ℝ m (fun p : E × Θ ↦ viscPolicy p.1 p.2)) (u₀ : E) (n : ℕ) :
    ContDiff ℝ m (fun θ ↦ policyRollout dgStep viscPolicy u₀ θ n) := by
  rw [funext (fun θ ↦ congrFun (policyRollout_def dgStep viscPolicy u₀ θ) n)]
  have hPair : ContDiff ℝ m (fun p : E × Θ ↦ (p.1, viscPolicy p.1 p.2)) := contDiff_fst.prodMk hVisc
  have hStep : ContDiff ℝ m (fun p : E × Θ ↦ dgStep p.1 (viscPolicy p.1 p.2)) := hDG.comp hPair
  exact contDiff_closedLoopRollout hStep u₀ n

end PolicyRolloutCalculus

/-! ### Discrete `q`-Norm Identities, Error Metrics, and Regularization Terms -/

section DiscreteQNormAndMetrics

variable {ι : Type*} [Fintype ι]

/-- Positive-exponent vanishing characterization `‖v‖_q^q = 0 ↔ v = 0` for `0 < q`. -/
theorem vecQNormPow_eq_zero_iff {q : ℝ} (hq : 0 < q) (v : ι → ℝ) :
    vecQNormPow q v = 0 ↔ v = 0 := by
  rw [vecQNormPow_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (v i)) q)]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i _ ↦ by simp [h, Real.zero_rpow hq.ne']⟩
  have hi := h i (Finset.mem_univ i)
  rwa [Real.rpow_eq_zero (abs_nonneg (v i)) hq.ne', abs_eq_zero] at hi

/-- Positive-exponent vanishing characterization `‖v‖_q = 0 ↔ v = 0` for `0 < q`. -/
theorem vecQNorm_eq_zero_iff {q : ℝ} (hq : 0 < q) (v : ι → ℝ) : vecQNorm q v = 0 ↔ v = 0 := by
  rw [vecQNorm_def, Real.rpow_eq_zero (vecQNormPow_nonneg q v) (one_div_ne_zero hq.ne'),
    vecQNormPow_eq_zero_iff hq v]

@[simp, grind =] theorem vecQNorm_neg (q : ℝ) (v : ι → ℝ) : vecQNorm q (-v) = vecQNorm q v := by
  simp [vecQNorm_def, vecQNormPow_def]

/-- Discrete `q`-norm solution error metric `vecQNorm q (u - uRef)`. -/
def stateErrorMetric (q : ℝ) (u uRef : ι → ℝ) : ℝ := vecQNorm q (u - uRef)
theorem stateErrorMetric_def (q : ℝ) (u uRef : ι → ℝ) :
    stateErrorMetric q u uRef = vecQNorm q (u - uRef) := rfl
/-- Nonnegativity of `stateErrorMetric q u uRef`. -/
theorem stateErrorMetric_nonneg (q : ℝ) (u uRef : ι → ℝ) : 0 ≤ stateErrorMetric q u uRef :=
  vecQNorm_nonneg q (u - uRef)
/-- Symmetry `stateErrorMetric q u uRef = stateErrorMetric q uRef u`. -/
theorem stateErrorMetric_comm (q : ℝ) (u uRef : ι → ℝ) :
    stateErrorMetric q u uRef = stateErrorMetric q uRef u := by
  rw [stateErrorMetric_def, stateErrorMetric_def, ← neg_sub uRef u, vecQNorm_neg]
@[simp, grind =] theorem stateErrorMetric_self {q : ℝ} (hq : 0 < q) (u : ι → ℝ) :
    stateErrorMetric q u u = 0 := by rw [stateErrorMetric_def, sub_self, vecQNorm_zero_vec hq]
/-- For `0 < q`, `stateErrorMetric q u uRef = 0 ↔ u = uRef`. -/
theorem stateErrorMetric_eq_zero_iff {q : ℝ} (hq : 0 < q) (u uRef : ι → ℝ) :
    stateErrorMetric q u uRef = 0 ↔ u = uRef := by
  rw [stateErrorMetric_def, vecQNorm_eq_zero_iff hq, sub_eq_zero]

/-- Discrete `q`-norm gradient error metric `vecQNorm q (gradU - gradURef)`. -/
def gradErrorMetric (q : ℝ) (gradU gradURef : ι → ℝ) : ℝ := vecQNorm q (gradU - gradURef)
theorem gradErrorMetric_def (q : ℝ) (gradU gradURef : ι → ℝ) :
    gradErrorMetric q gradU gradURef = vecQNorm q (gradU - gradURef) := rfl
/-- Nonnegativity of `gradErrorMetric q gradU gradURef`. -/
theorem gradErrorMetric_nonneg (q : ℝ) (gradU gradURef : ι → ℝ) :
    0 ≤ gradErrorMetric q gradU gradURef := vecQNorm_nonneg q (gradU - gradURef)
/-- For `0 < q`, `gradErrorMetric q gradU gradURef = 0 ↔ gradU = gradURef`. -/
theorem gradErrorMetric_eq_zero_iff {q : ℝ} (hq : 0 < q) (gradU gradURef : ι → ℝ) :
    gradErrorMetric q gradU gradURef = 0 ↔ gradU = gradURef :=
  stateErrorMetric_eq_zero_iff hq gradU gradURef

/-- Inter-element `q`-norm jump error metric `vecQNorm q (jumpU - jumpURef)`. -/
def jumpErrorMetric (q : ℝ) (jumpU jumpURef : ι → ℝ) : ℝ := vecQNorm q (jumpU - jumpURef)
theorem jumpErrorMetric_def (q : ℝ) (jumpU jumpURef : ι → ℝ) :
    jumpErrorMetric q jumpU jumpURef = vecQNorm q (jumpU - jumpURef) := rfl
/-- Nonnegativity of `jumpErrorMetric q jumpU jumpURef`. -/
theorem jumpErrorMetric_nonneg (q : ℝ) (jumpU jumpURef : ι → ℝ) :
    0 ≤ jumpErrorMetric q jumpU jumpURef := vecQNorm_nonneg q (jumpU - jumpURef)
/-- For `0 < q`, `jumpErrorMetric q jumpU jumpURef = 0 ↔ jumpU = jumpURef`. -/
theorem jumpErrorMetric_eq_zero_iff {q : ℝ} (hq : 0 < q) (jumpU jumpURef : ι → ℝ) :
    jumpErrorMetric q jumpU jumpURef = 0 ↔ jumpU = jumpURef :=
  stateErrorMetric_eq_zero_iff hq jumpU jumpURef

/-- Cell-averaged viscosity penalty `(viscIntegral / cellMeasure) / (vecQNorm q gradU + eps)`. -/
def viscPenalizationMetric (q eps cellMeasure viscIntegral : ℝ) (gradU : ι → ℝ) : ℝ :=
  (viscIntegral / cellMeasure) / (vecQNorm q gradU + eps)
theorem viscPenalizationMetric_def (q eps cellMeasure viscIntegral : ℝ) (gradU : ι → ℝ) :
    viscPenalizationMetric q eps cellMeasure viscIntegral gradU =
      (viscIntegral / cellMeasure) / (vecQNorm q gradU + eps) := rfl
/-- Strict positivity of `vecQNorm q gradU + eps` whenever `0 < eps`. -/
theorem viscPenalization_denom_pos (q : ℝ) {eps : ℝ} (heps : 0 < eps) (gradU : ι → ℝ) :
    0 < vecQNorm q gradU + eps := add_pos_of_nonneg_of_pos (vecQNorm_nonneg q gradU) heps
/-- Nonnegativity of `viscPenalizationMetric` for positive `cellMeasure` and `eps`. -/
theorem viscPenalizationMetric_nonneg (q : ℝ) {eps cellMeasure viscIntegral : ℝ}
    (hK : 0 < cellMeasure) (hVisc : 0 ≤ viscIntegral) (heps : 0 < eps) (gradU : ι → ℝ) :
    0 ≤ viscPenalizationMetric q eps cellMeasure viscIntegral gradU :=
  div_nonneg (div_nonneg hVisc hK.le) (viscPenalization_denom_pos q heps gradU).le
/-- Monotonicity of `viscPenalizationMetric` in viscosity when `0 < cellMeasure` and `0 < eps`. -/
theorem viscPenalizationMetric_mono_visc (q : ℝ) {eps cellMeasure v₁ v₂ : ℝ}
    (hK : 0 < cellMeasure) (heps : 0 < eps) (hv : v₁ ≤ v₂) (gradU : ι → ℝ) :
    viscPenalizationMetric q eps cellMeasure v₁ gradU ≤
      viscPenalizationMetric q eps cellMeasure v₂ gradU := by
  rw [viscPenalizationMetric_def, viscPenalizationMetric_def]
  have hden := (viscPenalization_denom_pos q heps gradU).le; have hK0 := hK.le; gcongr
/-- Antitone dependence of `viscPenalizationMetric` on `vecQNorm q gradU`. -/
theorem viscPenalizationMetric_antitone_gradNorm (q : ℝ) {eps cellMeasure viscIntegral : ℝ}
    (hK : 0 < cellMeasure) (hVisc : 0 ≤ viscIntegral) (heps : 0 < eps) {gradU₁ gradU₂ : ι → ℝ}
    (hGrad : vecQNorm q gradU₁ ≤ vecQNorm q gradU₂) :
    viscPenalizationMetric q eps cellMeasure viscIntegral gradU₂ ≤
      viscPenalizationMetric q eps cellMeasure viscIntegral gradU₁ :=
  div_le_div_of_nonneg_left (div_nonneg hVisc hK.le)
    (viscPenalization_denom_pos q heps gradU₁) (by linarith)

end DiscreteQNormAndMetrics

section OvershootUndershoot

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Entrywise positive overshoot `max (u i - sup uRef) 0` relative to `uRef`. -/
def overshootVec (u uRef : ι → ℝ) (i : ι) : ℝ :=
  max (u i - Finset.univ.sup' Finset.univ_nonempty uRef) 0
theorem overshootVec_def (u uRef : ι → ℝ) (i : ι) :
    overshootVec u uRef i = max (u i - Finset.univ.sup' Finset.univ_nonempty uRef) 0 := rfl
/-- Entrywise positive undershoot `max (inf uRef - u i) 0` relative to `uRef`. -/
def undershootVec (u uRef : ι → ℝ) (i : ι) : ℝ :=
  max (Finset.univ.inf' Finset.univ_nonempty uRef - u i) 0
theorem undershootVec_def (u uRef : ι → ℝ) (i : ι) :
    undershootVec u uRef i = max (Finset.univ.inf' Finset.univ_nonempty uRef - u i) 0 := rfl
/-- Restricted `q`-norm overshoot-undershoot metric `‖overshootVec‖_q + ‖undershootVec‖_q`. -/
def overshootUndershootMetric (q : ℝ) (u uRef : ι → ℝ) : ℝ :=
  vecQNorm q (overshootVec u uRef) + vecQNorm q (undershootVec u uRef)
theorem overshootUndershootMetric_def (q : ℝ) (u uRef : ι → ℝ) :
    overshootUndershootMetric q u uRef =
      vecQNorm q (overshootVec u uRef) + vecQNorm q (undershootVec u uRef) := rfl
/-- Unparenthesized indicator expression multiplying only `u i` by the extremum indicator. -/
def overshootUndershootLiteral (q : ℝ) (u uRef : ι → ℝ) : ℝ :=
  vecQNorm q (fun i ↦ (if Finset.univ.sup' Finset.univ_nonempty uRef < u i then u i else 0) -
    Finset.univ.sup' Finset.univ_nonempty uRef) +
  vecQNorm q (fun i ↦ (if u i < Finset.univ.inf' Finset.univ_nonempty uRef then u i else 0) -
    Finset.univ.inf' Finset.univ_nonempty uRef)
theorem overshootUndershootLiteral_def (q : ℝ) (u uRef : ι → ℝ) :
    overshootUndershootLiteral q u uRef =
      vecQNorm q (fun i ↦ (if Finset.univ.sup' Finset.univ_nonempty uRef < u i then u i else 0) -
        Finset.univ.sup' Finset.univ_nonempty uRef) +
      vecQNorm q (fun i ↦ (if u i < Finset.univ.inf' Finset.univ_nonempty uRef then u i else 0) -
        Finset.univ.inf' Finset.univ_nonempty uRef) := rfl
/-- Nonnegativity of `overshootUndershootMetric q u uRef`. -/
theorem overshootUndershootMetric_nonneg (q : ℝ) (u uRef : ι → ℝ) :
    0 ≤ overshootUndershootMetric q u uRef := add_nonneg (vecQNorm_nonneg q _) (vecQNorm_nonneg q _)

/-- For `0 < q`, `overshootUndershootMetric q u uRef = 0` iff every `u i ∈ [inf uRef, sup uRef]`. -/
theorem overshootUndershootMetric_eq_zero_iff {q : ℝ} (hq : 0 < q) (u uRef : ι → ℝ) :
    overshootUndershootMetric q u uRef = 0 ↔
      ∀ i : ι, Finset.univ.inf' Finset.univ_nonempty uRef ≤ u i ∧
        u i ≤ Finset.univ.sup' Finset.univ_nonempty uRef := by
  rw [overshootUndershootMetric_def,
    add_eq_zero_iff_of_nonneg (vecQNorm_nonneg q _) (vecQNorm_nonneg q _),
    vecQNorm_eq_zero_iff hq, vecQNorm_eq_zero_iff hq]
  refine ⟨fun ⟨ho, hu⟩ i ↦ ?_, fun hb ↦ ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩⟩
  · have hoi : overshootVec u uRef i = 0 := congrFun ho i
    have hui : undershootVec u uRef i = 0 := congrFun hu i
    rw [overshootVec_def, max_eq_right_iff, sub_nonpos] at hoi
    rw [undershootVec_def, max_eq_right_iff, sub_nonpos] at hui; exact ⟨hui, hoi⟩
  · rw [overshootVec_def, Pi.zero_apply, max_eq_right_iff, sub_nonpos]; exact (hb i).2
  · rw [undershootVec_def, Pi.zero_apply, max_eq_right_iff, sub_nonpos]; exact (hb i).1
@[simp, grind =] theorem overshootUndershootMetric_self {q : ℝ} (hq : 0 < q) (u : ι → ℝ) :
    overshootUndershootMetric q u u = 0 :=
  (overshootUndershootMetric_eq_zero_iff hq u u).mpr fun i ↦
    ⟨Finset.inf'_le u (Finset.mem_univ i), Finset.le_sup' u (Finset.mem_univ i)⟩

end OvershootUndershoot

section ScalarMetricsAndCounterexample

/-- On `Fin 2` at `q = 1`, `overshootUndershootLiteral 1 ![1, 2] ![1, 2] = 6 ≠ 0`, whereas
`overshootUndershootMetric 1 ![1, 2] ![1, 2] = 0`. -/
theorem overshootUndershootLiteral_ne_zero_exact_fin2 :
    overshootUndershootLiteral 1 (![1, 2] : Fin 2 → ℝ) ![1, 2] = 6 ∧
      overshootUndershootLiteral 1 (![1, 2] : Fin 2 → ℝ) ![1, 2] ≠ 0 ∧
      overshootUndershootMetric 1 (![1, 2] : Fin 2 → ℝ) ![1, 2] = 0 := by
  let v : Fin 2 → ℝ := ![1, 2]
  have hsup : Finset.univ.sup' Finset.univ_nonempty v = 2 := le_antisymm
    (Finset.sup'_le Finset.univ_nonempty v fun i _ ↦ by fin_cases i <;> norm_num [v])
    (le_trans (by norm_num [v]) (Finset.le_sup' v (Finset.mem_univ (1 : Fin 2))))
  have hinf : Finset.univ.inf' Finset.univ_nonempty v = 1 := le_antisymm
    (le_trans (Finset.inf'_le v (Finset.mem_univ (0 : Fin 2))) (by norm_num [v]))
    (Finset.le_inf' Finset.univ_nonempty v fun i _ ↦ by fin_cases i <;> norm_num [v])
  have hlit : overshootUndershootLiteral 1 v v = 6 := by
    rw [overshootUndershootLiteral_def, vecQNorm_one, vecQNorm_one, hsup, hinf,
      Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [v]
  exact ⟨hlit, by rw [hlit]; norm_num, overshootUndershootMetric_self one_pos v⟩

/-- Single-step discrete mass variation `|massNow - massPrev|`. -/
def massVariationMetric (massNow massPrev : ℝ) : ℝ := |massNow - massPrev|
theorem massVariationMetric_def (massNow massPrev : ℝ) :
    massVariationMetric massNow massPrev = |massNow - massPrev| := rfl
/-- Nonnegativity of `massVariationMetric massNow massPrev`. -/
theorem massVariationMetric_nonneg (massNow massPrev : ℝ) :
    0 ≤ massVariationMetric massNow massPrev := abs_nonneg (massNow - massPrev)
/-- Vanishing characterization `massVariationMetric massNow massPrev = 0 ↔ massNow = massPrev`. -/
theorem massVariationMetric_eq_zero_iff (massNow massPrev : ℝ) :
    massVariationMetric massNow massPrev = 0 ↔ massNow = massPrev := by
  rw [massVariationMetric_def, abs_eq_zero, sub_eq_zero]
/-- Cumulative telescoping bound on `|massSeq N - massSeq 0|` by single-step mass variations. -/
theorem abs_mass_drift_le_sum_massVariationMetric (massSeq : ℕ → ℝ) (N : ℕ) :
    |massSeq N - massSeq 0| ≤
      ∑ n ∈ Finset.range N, massVariationMetric (massSeq (n + 1)) (massSeq n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, massVariationMetric_def]
    linarith [abs_sub_le (massSeq (N + 1)) (massSeq N) (massSeq 0)]

/-- Default numerical stabilization offset `1 / 100000000` (`10⁻⁸`). -/
def pimlDefaultStabEps : ℝ := (1 : ℝ) / 100000000
theorem pimlDefaultStabEps_def : pimlDefaultStabEps = (1 : ℝ) / 100000000 := rfl
/-- Strict positivity of `pimlDefaultStabEps`. -/
theorem pimlDefaultStabEps_pos : 0 < pimlDefaultStabEps := by rw [pimlDefaultStabEps_def]; norm_num
/-- Absolute cellwise deviation `|μCell - μRefCell|` from a reference viscosity value. -/
def supervisedViscPenalty (μCell μRefCell : ℝ) : ℝ := |μCell - μRefCell|
theorem supervisedViscPenalty_def (μCell μRefCell : ℝ) :
    supervisedViscPenalty μCell μRefCell = |μCell - μRefCell| := rfl
/-- Nonnegativity of `supervisedViscPenalty μCell μRefCell`. -/
theorem supervisedViscPenalty_nonneg (μCell μRefCell : ℝ) :
    0 ≤ supervisedViscPenalty μCell μRefCell := abs_nonneg (μCell - μRefCell)
/-- Vanishing characterization `supervisedViscPenalty μCell μRefCell = 0 ↔ μCell = μRefCell`. -/
theorem supervisedViscPenalty_eq_zero_iff (μCell μRefCell : ℝ) :
    supervisedViscPenalty μCell μRefCell = 0 ↔ μCell = μRefCell := by
  rw [supervisedViscPenalty_def, abs_eq_zero, sub_eq_zero]

end ScalarMetricsAndCounterexample

/-! ### Physics-Informed `q`-Loss Functional -/

section PIMLLoss

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

/-- Single-timestep `q`-loss combining state error, `w₀`-weighted gradient error, and
`wReg`-weighted regularizer powers. -/
def pimlStepLoss (q w₀ : ℝ) (wReg : ρ → ℝ) (regTerm : ρ → (ι → ℝ) → (ι → ℝ) → ℝ)
    (u uRef gradU gradURef : ι → ℝ) : ℝ :=
  vecQNormPow q (u - uRef) + w₀ * vecQNormPow q (gradU - gradURef) +
    ∑ r : ρ, wReg r * (regTerm r u uRef) ^ q
theorem pimlStepLoss_def (q w₀ : ℝ) (wReg : ρ → ℝ) (regTerm : ρ → (ι → ℝ) → (ι → ℝ) → ℝ)
    (u uRef gradU gradURef : ι → ℝ) :
    pimlStepLoss q w₀ wReg regTerm u uRef gradU gradURef =
      vecQNormPow q (u - uRef) + w₀ * vecQNormPow q (gradU - gradURef) +
        ∑ r : ρ, wReg r * (regTerm r u uRef) ^ q := rfl

/-- Cumulative `N`-step trajectory `q`-loss summing `pimlStepLoss` over steps `1, …, N`. -/
def pimlTrajectoryLoss (q w₀ : ℝ) (wReg : ρ → ℝ) (regTerm : ρ → (ι → ℝ) → (ι → ℝ) → ℝ) (N : ℕ)
    (uSeq uRefSeq gradSeq gradRefSeq : ℕ → ι → ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, pimlStepLoss q w₀ wReg regTerm
    (uSeq (n + 1)) (uRefSeq (n + 1)) (gradSeq (n + 1)) (gradRefSeq (n + 1))
theorem pimlTrajectoryLoss_def (q w₀ : ℝ) (wReg : ρ → ℝ) (regTerm : ρ → (ι → ℝ) → (ι → ℝ) → ℝ)
    (N : ℕ) (uSeq uRefSeq gradSeq gradRefSeq : ℕ → ι → ℝ) :
    pimlTrajectoryLoss q w₀ wReg regTerm N uSeq uRefSeq gradSeq gradRefSeq =
      ∑ n ∈ Finset.range N, pimlStepLoss q w₀ wReg regTerm
        (uSeq (n + 1)) (uRefSeq (n + 1)) (gradSeq (n + 1)) (gradRefSeq (n + 1)) := rfl

/-- Nonnegativity of `pimlStepLoss` for nonnegative weights and nonnegative regularizers. -/
theorem pimlStepLoss_nonneg (q : ℝ) {w₀ : ℝ} {wReg : ρ → ℝ}
    {regTerm : ρ → (ι → ℝ) → (ι → ℝ) → ℝ} (hw₀ : 0 ≤ w₀) (hwReg : ∀ r, 0 ≤ wReg r)
    (hReg : ∀ r u uRef, 0 ≤ regTerm r u uRef) (u uRef gradU gradURef : ι → ℝ) :
    0 ≤ pimlStepLoss q w₀ wReg regTerm u uRef gradU gradURef :=
  add_nonneg (add_nonneg (vecQNormPow_nonneg q _) (mul_nonneg hw₀ (vecQNormPow_nonneg q _)))
    (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hwReg r) (Real.rpow_nonneg (hReg r u uRef) q))

/-- Nonnegativity of the `N`-step PIML trajectory loss `pimlTrajectoryLoss`. -/
theorem pimlTrajectoryLoss_nonneg (q : ℝ) {w₀ : ℝ} {wReg : ρ → ℝ}
    {regTerm : ρ → (ι → ℝ) → (ι → ℝ) → ℝ} (hw₀ : 0 ≤ w₀) (hwReg : ∀ r, 0 ≤ wReg r)
    (hReg : ∀ r u uRef, 0 ≤ regTerm r u uRef) (N : ℕ)
    (uSeq uRefSeq gradSeq gradRefSeq : ℕ → ι → ℝ) :
    0 ≤ pimlTrajectoryLoss q w₀ wReg regTerm N uSeq uRefSeq gradSeq gradRefSeq :=
  Finset.sum_nonneg fun _ _ ↦ pimlStepLoss_nonneg q hw₀ hwReg hReg _ _ _ _

/-- Exact vanishing of `pimlTrajectoryLoss` at `(uRefSeq, gradRefSeq)` when `0 < q`. -/
theorem pimlTrajectoryLoss_self {q : ℝ} (hq : 0 < q) (w₀ : ℝ) (wReg : ρ → ℝ)
    {regTerm : ρ → (ι → ℝ) → (ι → ℝ) → ℝ} (hRegSelf : ∀ r v, regTerm r v v = 0)
    (N : ℕ) (uRefSeq gradRefSeq : ℕ → ι → ℝ) :
    pimlTrajectoryLoss q w₀ wReg regTerm N uRefSeq uRefSeq gradRefSeq gradRefSeq = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ by
    simp [pimlStepLoss_def, vecQNormPow_zero_vec hq, hRegSelf, Real.zero_rpow hq.ne']
/-- Vanishing of `pimlTrajectoryLoss` forces `uSeq (n + 1) = uRefSeq (n + 1)` for all `n < N`. -/
theorem pimlTrajectoryLoss_eq_zero_imp {q w₀ : ℝ} {wReg : ρ → ℝ}
    {regTerm : ρ → (ι → ℝ) → (ι → ℝ) → ℝ} (hq : 0 < q) (hw₀ : 0 ≤ w₀)
    (hwReg : ∀ r, 0 ≤ wReg r) (hReg : ∀ r u uRef, 0 ≤ regTerm r u uRef) {N : ℕ}
    {uSeq uRefSeq gradSeq gradRefSeq : ℕ → ι → ℝ}
    (hZero : pimlTrajectoryLoss q w₀ wReg regTerm N uSeq uRefSeq gradSeq gradRefSeq = 0) :
    ∀ n < N, uSeq (n + 1) = uRefSeq (n + 1) ∧
      (0 < w₀ → gradSeq (n + 1) = gradRefSeq (n + 1)) := by
  rw [pimlTrajectoryLoss_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ pimlStepLoss_nonneg q hw₀ hwReg hReg _ _ _ _)] at hZero
  intro n hn; have hStep := hZero n (Finset.mem_range.mpr hn); rw [pimlStepLoss_def] at hStep
  have hRegSum := Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦
    mul_nonneg (hwReg r) (Real.rpow_nonneg (hReg r (uSeq (n + 1)) (uRefSeq (n + 1))) q)
  have hGradNonneg := mul_nonneg hw₀ (vecQNormPow_nonneg q (gradSeq (n + 1) - gradRefSeq (n + 1)))
  have hStateNonneg := vecQNormPow_nonneg q (uSeq (n + 1) - uRefSeq (n + 1))
  refine ⟨sub_eq_zero.mp ((vecQNormPow_eq_zero_iff hq _).mp (by linarith)), fun hwPos ↦ ?_⟩
  exact sub_eq_zero.mp ((vecQNormPow_eq_zero_iff hq _).mp
    ((mul_eq_zero.mp (by linarith : w₀ * vecQNormPow q _ = 0)).resolve_left hwPos.ne'))
/-- Global optimality (`IsMinOn`) of `(uRefSeq, gradRefSeq)` for `pimlTrajectoryLoss`. -/
theorem isMinOn_pimlTrajectoryLoss {q w₀ : ℝ} {wReg : ρ → ℝ}
    {regTerm : ρ → (ι → ℝ) → (ι → ℝ) → ℝ} (hq : 0 < q) (hw₀ : 0 ≤ w₀)
    (hwReg : ∀ r, 0 ≤ wReg r) (hReg : ∀ r u uRef, 0 ≤ regTerm r u uRef)
    (hRegSelf : ∀ r v, regTerm r v v = 0) (N : ℕ) (uRefSeq gradRefSeq : ℕ → ι → ℝ) :
    IsMinOn (fun p : (ℕ → ι → ℝ) × (ℕ → ι → ℝ) ↦
      pimlTrajectoryLoss q w₀ wReg regTerm N p.1 uRefSeq p.2 gradRefSeq)
      Set.univ (uRefSeq, gradRefSeq) := fun p _ ↦ by
  dsimp only; rw [pimlTrajectoryLoss_self hq w₀ wReg hRegSelf N uRefSeq gradRefSeq]
  exact pimlTrajectoryLoss_nonneg q hw₀ hwReg hReg N p.1 uRefSeq p.2 gradRefSeq
end PIMLLoss

section PaperSpecialLoss1

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Single-step `q = 1` loss with `{o/u, vp}` regularizers. -/
def pimlPaperStepLoss1 (wGrad wOU wVP eps cellMeasure viscIntegral : ℝ)
    (u uRef gradU gradURef : ι → ℝ) : ℝ :=
  vecQNormPow 1 (u - uRef) + wGrad * vecQNormPow 1 (gradU - gradURef) +
    wOU * overshootUndershootMetric 1 u uRef +
    wVP * viscPenalizationMetric 1 eps cellMeasure viscIntegral gradU
theorem pimlPaperStepLoss1_def (wGrad wOU wVP eps cellMeasure viscIntegral : ℝ)
    (u uRef gradU gradURef : ι → ℝ) :
    pimlPaperStepLoss1 wGrad wOU wVP eps cellMeasure viscIntegral u uRef gradU gradURef =
      vecQNormPow 1 (u - uRef) + wGrad * vecQNormPow 1 (gradU - gradURef) +
        wOU * overshootUndershootMetric 1 u uRef +
        wVP * viscPenalizationMetric 1 eps cellMeasure viscIntegral gradU := rfl
/-- Cumulative `N`-step `q = 1` trajectory loss with `{o/u, vp}` regularizers. -/
def pimlPaperTrajectoryLoss1 (wGrad wOU wVP eps cellMeasure : ℝ) (N : ℕ)
    (viscIntegralSeq : ℕ → ℝ) (uSeq uRefSeq gradSeq gradRefSeq : ℕ → ι → ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, pimlPaperStepLoss1 wGrad wOU wVP eps cellMeasure (viscIntegralSeq (n + 1))
    (uSeq (n + 1)) (uRefSeq (n + 1)) (gradSeq (n + 1)) (gradRefSeq (n + 1))
theorem pimlPaperTrajectoryLoss1_def (wGrad wOU wVP eps cellMeasure : ℝ) (N : ℕ)
    (viscIntegralSeq : ℕ → ℝ) (uSeq uRefSeq gradSeq gradRefSeq : ℕ → ι → ℝ) :
    pimlPaperTrajectoryLoss1 wGrad wOU wVP eps cellMeasure N viscIntegralSeq
        uSeq uRefSeq gradSeq gradRefSeq =
      ∑ n ∈ Finset.range N, pimlPaperStepLoss1 wGrad wOU wVP eps cellMeasure
        (viscIntegralSeq (n + 1)) (uSeq (n + 1)) (uRefSeq (n + 1)) (gradSeq (n + 1))
        (gradRefSeq (n + 1)) := rfl
/-- Nonnegativity of `pimlPaperTrajectoryLoss1` under nonnegative weights and viscosity. -/
theorem pimlPaperTrajectoryLoss1_nonneg {wGrad wOU wVP eps cellMeasure : ℝ}
    (hwGrad : 0 ≤ wGrad) (hwOU : 0 ≤ wOU) (hwVP : 0 ≤ wVP) (hK : 0 < cellMeasure)
    (heps : 0 < eps) {N : ℕ} {viscIntegralSeq : ℕ → ℝ}
    (hVisc : ∀ n < N, 0 ≤ viscIntegralSeq (n + 1))
    (uSeq uRefSeq gradSeq gradRefSeq : ℕ → ι → ℝ) :
    0 ≤ pimlPaperTrajectoryLoss1 wGrad wOU wVP eps cellMeasure N viscIntegralSeq
      uSeq uRefSeq gradSeq gradRefSeq :=
  Finset.sum_nonneg fun n hn ↦ add_nonneg (add_nonneg
    (add_nonneg (vecQNormPow_nonneg 1 _) (mul_nonneg hwGrad (vecQNormPow_nonneg 1 _)))
    (mul_nonneg hwOU (overshootUndershootMetric_nonneg 1 _ _)))
    (mul_nonneg hwVP (viscPenalizationMetric_nonneg 1 hK (hVisc n (Finset.mem_range.mp hn)) heps _))
end PaperSpecialLoss1

/-! ### Decoupled Weight-Decay AdamW -/

section AdamWConsts

/-- Default decoupled weight-decay coefficient `1 / 100` for AdamW. -/
def adamWDefaultWeightDecay : ℝ := 1 / 100
theorem adamWDefaultWeightDecay_def : adamWDefaultWeightDecay = 1 / 100 := rfl
/-- Strict positivity of `adamWDefaultWeightDecay`. -/
theorem adamWDefaultWeightDecay_pos : 0 < adamWDefaultWeightDecay := by
  rw [adamWDefaultWeightDecay_def]; norm_num
/-- Admissibility of `Optimization.adamDefaultParams` and `lr * adamWDefaultWeightDecay < 1`. -/
theorem adamW_defaultParams_admissible :
    Optimization.adamDefaultParams.IsAdmissible ∧ 0 < adamWDefaultWeightDecay ∧
      Optimization.adamDefaultParams.lr * adamWDefaultWeightDecay < 1 := by
  refine ⟨Optimization.adamDefaultParams_isAdmissible, adamWDefaultWeightDecay_pos, ?_⟩
  rw [Optimization.adamDefaultParams_lr, adamWDefaultWeightDecay_def]; norm_num

end AdamWConsts

section AdamWStep

variable {ι : Type*}

/-- Single decoupled weight-decay AdamW update built on `Optimization.adamStep`. -/
def adamWStep (cfg : Optimization.AdamParams) (weightDecay : ℝ)
    (st : Optimization.AdamState ι) (g : ι → ℝ) : Optimization.AdamState ι where
  step := (Optimization.adamStep cfg st g).step
  params := fun i ↦ (Optimization.adamStep cfg st g).params i - cfg.lr * weightDecay * st.params i
  firstMoment := (Optimization.adamStep cfg st g).firstMoment
  secondMoment := (Optimization.adamStep cfg st g).secondMoment
theorem adamWStep_def (cfg : Optimization.AdamParams) (weightDecay : ℝ)
    (st : Optimization.AdamState ι) (g : ι → ℝ) :
    adamWStep cfg weightDecay st g =
      { step := (Optimization.adamStep cfg st g).step
        params := fun i ↦
          (Optimization.adamStep cfg st g).params i - cfg.lr * weightDecay * st.params i
        firstMoment := (Optimization.adamStep cfg st g).firstMoment
        secondMoment := (Optimization.adamStep cfg st g).secondMoment } := rfl
@[simp, grind =] theorem adamWStep_step (cfg : Optimization.AdamParams) (weightDecay : ℝ)
    (st : Optimization.AdamState ι) (g : ι → ℝ) :
    (adamWStep cfg weightDecay st g).step = st.step + 1 := by
  rw [adamWStep_def, Optimization.adamStep_step]
@[simp, grind =] theorem adamWStep_firstMoment (cfg : Optimization.AdamParams) (weightDecay : ℝ)
    (st : Optimization.AdamState ι) (g : ι → ℝ) (i : ι) :
    (adamWStep cfg weightDecay st g).firstMoment i =
      cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i := by
  rw [adamWStep_def, Optimization.adamStep_firstMoment]
@[simp, grind =] theorem adamWStep_secondMoment (cfg : Optimization.AdamParams) (weightDecay : ℝ)
    (st : Optimization.AdamState ι) (g : ι → ℝ) (i : ι) :
    (adamWStep cfg weightDecay st g).secondMoment i =
      cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2 := by
  rw [adamWStep_def, Optimization.adamStep_secondMoment]
@[simp, grind =] theorem adamWStep_params (cfg : Optimization.AdamParams) (weightDecay : ℝ)
    (st : Optimization.AdamState ι) (g : ι → ℝ) (i : ι) :
    (adamWStep cfg weightDecay st g).params i =
      (Optimization.adamStep cfg st g).params i - cfg.lr * weightDecay * st.params i := rfl
/-- At zero weight decay (`weightDecay = 0`), `adamWStep` equals `Optimization.adamStep`. -/
@[simp, grind =] theorem adamWStep_zero_weightDecay (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState ι) (g : ι → ℝ) :
    adamWStep cfg 0 st g = Optimization.adamStep cfg st g := by ext i <;> simp
/-- Explicit Loshchilov–Hutter decoupled parameter update formula. -/
theorem adamWStep_params_decoupled (cfg : Optimization.AdamParams) (weightDecay : ℝ)
    (st : Optimization.AdamState ι) (g : ι → ℝ) (i : ι) :
    (adamWStep cfg weightDecay st g).params i =
      (1 - cfg.lr * weightDecay) * st.params i -
        cfg.lr * (Optimization.adamFirstMomentHat cfg (Optimization.adamStep cfg st g) i /
          (Real.sqrt (Optimization.adamSecondMomentHat cfg (Optimization.adamStep cfg st g) i) +
            cfg.eps)) := by rw [adamWStep_params, Optimization.adamStep_params_eq_hat]; ring
/-- Preservation of second-moment nonnegativity under `adamWStep` when `0 ≤ cfg.beta2 ≤ 1`. -/
theorem adamWStep_secondMoment_nonneg (cfg : Optimization.AdamParams) (weightDecay : ℝ)
    (st : Optimization.AdamState ι) (g : ι → ℝ) (i : ι)
    (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 ≤ 1) (hv : 0 ≤ st.secondMoment i) :
    0 ≤ (adamWStep cfg weightDecay st g).secondMoment i :=
  Optimization.adamStep_secondMoment_nonneg cfg st g i hβ2_0 hβ2_1 hv
/-- Nonnegativity of `adamSecondMomentHat` and positivity of its square-root denominator. -/
theorem adamWStep_denom_pos {cfg : Optimization.AdamParams} (hcfg : cfg.IsAdmissible)
    (weightDecay : ℝ) (st : Optimization.AdamState ι) (g : ι → ℝ) (i : ι)
    (hv : 0 ≤ st.secondMoment i) :
    0 ≤ Optimization.adamSecondMomentHat cfg (adamWStep cfg weightDecay st g) i ∧
      0 < Real.sqrt (Optimization.adamSecondMomentHat cfg (adamWStep cfg weightDecay st g) i) +
        cfg.eps := by
  have hEq : Optimization.adamSecondMomentHat cfg (adamWStep cfg weightDecay st g) i =
      Optimization.adamSecondMomentHat cfg (Optimization.adamStep cfg st g) i := by
    rw [Optimization.adamSecondMomentHat_def, Optimization.adamSecondMomentHat_def,
      adamWStep_secondMoment, adamWStep_step, Optimization.adamStep_secondMoment,
      Optimization.adamStep_step]
  rw [hEq]; exact ⟨Optimization.adamSecondMomentHat_adamStep_nonneg cfg st g i hcfg.beta2_nonneg
    hcfg.beta2_lt_one hv,
    Optimization.sqrt_adamSecondMomentHat_add_eps_pos cfg _ i hcfg.eps_pos⟩
/-- Zero-gradient decoupled contraction from `Optimization.AdamState.init θ₀`. -/
theorem adamWStep_init_zero_grad_params (cfg : Optimization.AdamParams) (weightDecay : ℝ)
    (θ₀ : ι → ℝ) (i : ι) :
    (adamWStep cfg weightDecay (Optimization.AdamState.init θ₀) 0).params i =
      (1 - cfg.lr * weightDecay) * θ₀ i := by
  rw [adamWStep_params, Optimization.adamStep_params_of_zero cfg (Optimization.AdamState.init θ₀)
    0 i (by simp) (by simp), Optimization.AdamState.init_params]; ring

end AdamWStep

/-! ### Minibatch Partition and Permutation-Invariant Epoch Objective -/

section MinibatchPartition

/-- Number of minibatches `nProbs / batchSize + (if 0 < nProbs % batchSize then 1 else 0)`. -/
def numMinibatches (nProbs batchSize : ℕ) : ℕ :=
  nProbs / batchSize + if 0 < nProbs % batchSize then 1 else 0
theorem numMinibatches_def (nProbs batchSize : ℕ) :
    numMinibatches nProbs batchSize =
      nProbs / batchSize + if 0 < nProbs % batchSize then 1 else 0 := rfl
/-- Ceiling identity `numMinibatches nProbs batchSize = (nProbs + batchSize - 1) / batchSize`. -/
theorem numMinibatches_eq_ceil_div (nProbs : ℕ) {batchSize : ℕ} (hBatch : 0 < batchSize) :
    numMinibatches nProbs batchSize = (nProbs + batchSize - 1) / batchSize := by
  rw [numMinibatches_def]; obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hBatch.ne'
  have hdiv := (Nat.div_add_mod nProbs (b + 1)).symm
  have hmod : nProbs % (b + 1) < b + 1 := Nat.mod_lt nProbs hBatch
  set q := nProbs / (b + 1); set r := nProbs % (b + 1)
  split_ifs with hrpos
  · have hn : nProbs + (b + 1) - 1 = (r - 1) + (b + 1) * (q + 1) := by
      have hmul : (b + 1) * (q + 1) = (b + 1) * q + (b + 1) := Nat.mul_succ (b + 1) q; omega
    rw [hn, Nat.add_mul_div_left (r - 1) (q + 1) hBatch, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · have hn : nProbs + (b + 1) - 1 = b + (b + 1) * q := by omega
    rw [Nat.add_zero, hn, Nat.add_mul_div_left b q hBatch,
      Nat.div_eq_of_lt (Nat.lt_succ_self b), Nat.zero_add]

/-- Zero-based problem index slice `[batchIdx * batchSize, min nProbs ((batchIdx + 1) * batchSize))`
in `Fin nProbs` for minibatch `batchIdx`. -/
def minibatchIndices (nProbs batchSize batchIdx : ℕ) : Finset (Fin nProbs) :=
  Finset.univ.filter fun k ↦
    batchIdx * batchSize ≤ k.val ∧ k.val < min nProbs ((batchIdx + 1) * batchSize)
theorem minibatchIndices_def (nProbs batchSize batchIdx : ℕ) :
    minibatchIndices nProbs batchSize batchIdx =
      Finset.univ.filter fun k ↦
        batchIdx * batchSize ≤ k.val ∧ k.val < min nProbs ((batchIdx + 1) * batchSize) := rfl
@[simp, grind =] theorem mem_minibatchIndices {nProbs batchSize batchIdx : ℕ} {k : Fin nProbs} :
    k ∈ minibatchIndices nProbs batchSize batchIdx ↔
      batchIdx * batchSize ≤ k.val ∧ k.val < (batchIdx + 1) * batchSize := by
  rw [minibatchIndices_def, Finset.mem_filter]; simp [k.isLt]
/-- Pairwise disjointness of `minibatchIndices nProbs batchSize` across any index set `S`. -/
theorem pairwiseDisjoint_minibatchIndices (nProbs batchSize : ℕ) (S : Set ℕ) :
    S.PairwiseDisjoint (minibatchIndices nProbs batchSize) := by
  intro b₁ _ b₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]
  intro k hk₁ hk₂
  obtain ⟨hlo₁, hhi₁⟩ := mem_minibatchIndices.mp hk₁
  obtain ⟨hlo₂, hhi₂⟩ := mem_minibatchIndices.mp hk₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmul : (b₁ + 1) * batchSize ≤ b₂ * batchSize := Nat.mul_le_mul_right batchSize hlt; omega
  · have hmul : (b₂ + 1) * batchSize ≤ b₁ * batchSize := Nat.mul_le_mul_right batchSize hgt; omega
/-- For `0 < batchSize`, the `numMinibatches nProbs batchSize` slices cover `Fin nProbs`. -/
theorem biUnion_minibatchIndices (nProbs : ℕ) {batchSize : ℕ} (hBatch : 0 < batchSize) :
    (Finset.range (numMinibatches nProbs batchSize)).biUnion
      (minibatchIndices nProbs batchSize) = Finset.univ := by
  ext k; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true]
  refine ⟨k.val / batchSize, ?_, ?_⟩
  · rw [numMinibatches_def]; split_ifs with hremPos
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right k.isLt.le)
    · rw [Nat.add_zero]
      have hdiv : batchSize * (nProbs / batchSize) = nProbs := by
        have h := Nat.div_add_mod nProbs batchSize; omega
      exact (Nat.div_lt_iff_lt_mul hBatch).mpr (by linarith [k.isLt])
  · rw [mem_minibatchIndices]
    have hdiv := Nat.div_add_mod k.val batchSize; have hmod := Nat.mod_lt k.val hBatch
    refine ⟨Nat.div_mul_le_self k.val batchSize, ?_⟩; rw [Nat.mul_comm, Nat.mul_succ]; omega
/-- Summing `lossOf (π k)` across all minibatches recovers `∑ j, lossOf j`. -/
theorem sum_minibatch_perm_eq {nProbs batchSize : ℕ} (hBatch : 0 < batchSize)
    (π : Equiv.Perm (Fin nProbs)) (lossOf : Fin nProbs → ℝ) :
    (∑ b ∈ Finset.range (numMinibatches nProbs batchSize),
        ∑ k ∈ minibatchIndices nProbs batchSize b, lossOf (π k)) =
      ∑ j : Fin nProbs, lossOf j := by
  rw [← Finset.sum_biUnion (pairwiseDisjoint_minibatchIndices nProbs batchSize _),
    biUnion_minibatchIndices nProbs hBatch, Equiv.sum_comp π lossOf]

end MinibatchPartition

/-! ### Reduce-on-Plateau Scheduler and Checkpoint Rollback -/

section PlateauScheduler

/-- Default reduce-on-plateau patience of `30` epochs. -/
def defaultPlateauPatience : ℕ := 30
theorem defaultPlateauPatience_def : defaultPlateauPatience = 30 := rfl
/-- Reduce-on-plateau learning-rate update halving `lr` when `patience ≤ badEpochs`. -/
def plateauSchedulerStep (patience badEpochs : ℕ) (lr : ℝ) : ℝ :=
  if patience ≤ badEpochs then lr / 2 else lr
theorem plateauSchedulerStep_def (patience badEpochs : ℕ) (lr : ℝ) :
    plateauSchedulerStep patience badEpochs lr =
      if patience ≤ badEpochs then lr / 2 else lr := rfl
@[simp] theorem plateauSchedulerStep_of_le {patience badEpochs : ℕ} (h : patience ≤ badEpochs)
    (lr : ℝ) : plateauSchedulerStep patience badEpochs lr = lr / 2 := by
  simp [plateauSchedulerStep_def, h]
@[simp] theorem plateauSchedulerStep_of_lt {patience badEpochs : ℕ} (h : badEpochs < patience)
    (lr : ℝ) : plateauSchedulerStep patience badEpochs lr = lr := by
  simp [plateauSchedulerStep_def, not_le.mpr h]
/-- `plateauSchedulerStep` strictly preserves `0 < lr`. -/
theorem plateauSchedulerStep_pos (patience badEpochs : ℕ) {lr : ℝ} (hlr : 0 < lr) :
    0 < plateauSchedulerStep patience badEpochs lr := by
  rw [plateauSchedulerStep_def]; split_ifs <;> linarith
/-- `plateauSchedulerStep` is nonincreasing for `0 ≤ lr`. -/
theorem plateauSchedulerStep_le (patience badEpochs : ℕ) {lr : ℝ} (hlr : 0 ≤ lr) :
    plateauSchedulerStep patience badEpochs lr ≤ lr := by
  rw [plateauSchedulerStep_def]; split_ifs <;> linarith
/-- Geometric `k`-fold decay `(plateauSchedulerStep patience badEpochs)^[k] lr = lr / 2 ^ k`. -/
theorem iterate_plateauSchedulerStep_of_le {patience badEpochs : ℕ} (h : patience ≤ badEpochs)
    (k : ℕ) (lr : ℝ) :
    (plateauSchedulerStep patience badEpochs)^[k] lr = lr / (2 : ℝ) ^ k := by
  induction k generalizing lr with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, plateauSchedulerStep_of_le h, ih (lr / 2), div_div,
      ← pow_succ']
/-- Default instability loss threshold `10 ^ 30`. -/
def defaultMaxLossThreshold : ℝ := (10 : ℝ) ^ 30
theorem defaultMaxLossThreshold_def : defaultMaxLossThreshold = (10 : ℝ) ^ 30 := rfl
/-- Strict positivity of `defaultMaxLossThreshold`. -/
theorem defaultMaxLossThreshold_pos : 0 < defaultMaxLossThreshold := by
  rw [defaultMaxLossThreshold_def]; positivity

end PlateauScheduler

section CheckpointRollback

variable {ι : Type*}

/-- Unrepaired checkpoint test update testing `(lTest : WithTop ℝ) < ckpt.bestLoss` before
`lMax < lTest` and updating `bestParams` without updating `bestLoss`. -/
def checkpointTestStepLiteral (lMax lTest : ℝ) (ckpt : TrainingCheckpoint ι) :
    TrainingCheckpoint ι :=
  if (lTest : WithTop ℝ) < ckpt.bestLoss then { ckpt with bestParams := ckpt.params }
  else if lMax < lTest then
    { ckpt with params := ckpt.bestParams, learningRate := ckpt.learningRate / 2 }
  else ckpt
theorem checkpointTestStepLiteral_def (lMax lTest : ℝ) (ckpt : TrainingCheckpoint ι) :
    checkpointTestStepLiteral lMax lTest ckpt =
      if (lTest : WithTop ℝ) < ckpt.bestLoss then { ckpt with bestParams := ckpt.params }
      else if lMax < lTest then
        { ckpt with params := ckpt.bestParams, learningRate := ckpt.learningRate / 2 }
      else ckpt := rfl
/-- Stability-guarded checkpoint update rolling back `params` and halving `learningRate` when
`lMax < lTest`, and otherwise recording improvements in `bestParams` and `bestLoss`. -/
def checkpointTestStep (lMax lTest : ℝ) (ckpt : TrainingCheckpoint ι) : TrainingCheckpoint ι :=
  if lMax < lTest then
    { ckpt with params := ckpt.bestParams, learningRate := ckpt.learningRate / 2 }
  else if (lTest : WithTop ℝ) < ckpt.bestLoss then
    { ckpt with bestParams := ckpt.params, bestLoss := (lTest : WithTop ℝ) }
  else ckpt
theorem checkpointTestStep_def (lMax lTest : ℝ) (ckpt : TrainingCheckpoint ι) :
    checkpointTestStep lMax lTest ckpt =
      if lMax < lTest then
        { ckpt with params := ckpt.bestParams, learningRate := ckpt.learningRate / 2 }
      else if (lTest : WithTop ℝ) < ckpt.bestLoss then
        { ckpt with bestParams := ckpt.params, bestLoss := (lTest : WithTop ℝ) }
      else ckpt := rfl
/-- Explicit rollback behavior of `checkpointTestStep` whenever `lMax < lTest`. -/
theorem checkpointTestStep_of_unstable {lMax lTest : ℝ} (hUnstable : lMax < lTest)
    (ckpt : TrainingCheckpoint ι) :
    checkpointTestStep lMax lTest ckpt =
      { ckpt with params := ckpt.bestParams, learningRate := ckpt.learningRate / 2 } := by
  simp [checkpointTestStep_def, hUnstable]
/-- Multi-epoch rollout of `checkpointTestStep` across a sequence of test losses. -/
def checkpointEpochRollout (lMax : ℝ) (testLossSeq : ℕ → ℝ)
    (ckpt₀ : TrainingCheckpoint ι) : ℕ → TrainingCheckpoint ι
  | 0 => ckpt₀
  | e + 1 =>
    checkpointTestStep lMax (testLossSeq e) (checkpointEpochRollout lMax testLossSeq ckpt₀ e)
@[simp, grind =] theorem checkpointEpochRollout_zero (lMax : ℝ) (testLossSeq : ℕ → ℝ)
    (ckpt₀ : TrainingCheckpoint ι) : checkpointEpochRollout lMax testLossSeq ckpt₀ 0 = ckpt₀ := rfl
@[simp, grind =] theorem checkpointEpochRollout_succ (lMax : ℝ) (testLossSeq : ℕ → ℝ)
    (ckpt₀ : TrainingCheckpoint ι) (e : ℕ) :
    checkpointEpochRollout lMax testLossSeq ckpt₀ (e + 1) =
      checkpointTestStep lMax (testLossSeq e)
        (checkpointEpochRollout lMax testLossSeq ckpt₀ e) := rfl
/-- From `TrainingCheckpoint.init θ₀ (1 / 1000)` with `θBad ≠ θ₀` and test loss
`2 * defaultMaxLossThreshold`, `checkpointTestStepLiteral` overwrites `bestParams` with `θBad`
without halving `learningRate`, whereas `checkpointTestStep` restores `θ₀` and halves `lr`. -/
theorem checkpointTestStepLiteral_unreachable_rollback {θ₀ θBad : ι → ℝ} (hne : θBad ≠ θ₀) :
    let cand : TrainingCheckpoint ι :=
      { TrainingCheckpoint.init θ₀ (1 / 1000) with params := θBad }
    let lit := checkpointTestStepLiteral defaultMaxLossThreshold
      (2 * defaultMaxLossThreshold) cand
    let rep := checkpointTestStep defaultMaxLossThreshold (2 * defaultMaxLossThreshold) cand
    defaultMaxLossThreshold < 2 * defaultMaxLossThreshold ∧
      lit.bestLoss = ⊤ ∧ lit.bestParams = θBad ∧ lit.bestParams ≠ θ₀ ∧
      lit.learningRate = 1 / 1000 ∧ rep.params = θ₀ ∧ rep.bestParams = θ₀ ∧
      rep.bestLoss = ⊤ ∧ rep.learningRate = (1 / 1000) / 2 := by
  dsimp only
  have hUnstable : defaultMaxLossThreshold < 2 * defaultMaxLossThreshold := by
    linarith [defaultMaxLossThreshold_pos]
  have hCand : ({ TrainingCheckpoint.init θ₀ (1 / 1000) with params := θBad } :
      TrainingCheckpoint ι) = ⟨θBad, θ₀, ⊤, 1 / 1000⟩ := by rw [TrainingCheckpoint.init_def]
  have hLit : checkpointTestStepLiteral defaultMaxLossThreshold (2 * defaultMaxLossThreshold)
      ⟨θBad, θ₀, ⊤, 1 / 1000⟩ = ⟨θBad, θBad, ⊤, 1 / 1000⟩ := by
    rw [checkpointTestStepLiteral_def]; split_ifs with h
    · rfl
    · exact False.elim (h (WithTop.coe_lt_top (2 * defaultMaxLossThreshold)))
  have hRep := checkpointTestStep_of_unstable hUnstable (⟨θBad, θ₀, ⊤, 1 / 1000⟩ :
    TrainingCheckpoint ι)
  rw [hCand, hLit, hRep]; exact ⟨hUnstable, rfl, rfl, hne, rfl, rfl, rfl, rfl, rfl⟩

/-- Single-step monotonicity: `checkpointTestStep` never increases `bestLoss`. -/
theorem checkpointTestStep_bestLoss_le (lMax lTest : ℝ) (ckpt : TrainingCheckpoint ι) :
    (checkpointTestStep lMax lTest ckpt).bestLoss ≤ ckpt.bestLoss := by
  rw [checkpointTestStep_def]; split_ifs with h₁ h₂ <;> [exact le_rfl; exact h₂.le; exact le_rfl]

/-- Stability bound preservation: `bestLoss ≠ ⊤ → bestLoss ≤ ↑lMax` is invariant. -/
theorem checkpointTestStep_bestLoss_le_lMax (lMax lTest : ℝ) {ckpt : TrainingCheckpoint ι}
    (hInv : ckpt.bestLoss ≠ ⊤ → ckpt.bestLoss ≤ (lMax : WithTop ℝ)) :
    (checkpointTestStep lMax lTest ckpt).bestLoss ≠ ⊤ →
      (checkpointTestStep lMax lTest ckpt).bestLoss ≤ (lMax : WithTop ℝ) := by
  rw [checkpointTestStep_def]; split_ifs with h₁ h₂
  · exact hInv
  · exact fun _ ↦ WithTop.coe_le_coe.mpr (not_lt.mp h₁)
  · exact hInv

/-- Positivity preservation of `learningRate` under `checkpointTestStep`. -/
theorem checkpointTestStep_learningRate_pos (lMax lTest : ℝ) {ckpt : TrainingCheckpoint ι}
    (hlr : 0 < ckpt.learningRate) : 0 < (checkpointTestStep lMax lTest ckpt).learningRate := by
  rw [checkpointTestStep_def]; split_ifs <;> linarith

/-- Multi-epoch invariants of `checkpointEpochRollout` from `TrainingCheckpoint.init θ₀ lr₀` for
`0 < lr₀`: `bestLoss` is nonincreasing, finite `bestLoss ≤ ↑lMax`, and `0 < learningRate`. -/
theorem checkpointEpochRollout_invariants (lMax : ℝ) (testLossSeq : ℕ → ℝ) (θ₀ : ι → ℝ)
    {lr₀ : ℝ} (hlr₀ : 0 < lr₀) :
    (∀ e : ℕ,
      (checkpointEpochRollout lMax testLossSeq (TrainingCheckpoint.init θ₀ lr₀) (e + 1)).bestLoss ≤
        (checkpointEpochRollout lMax testLossSeq (TrainingCheckpoint.init θ₀ lr₀) e).bestLoss) ∧
    (∀ e : ℕ,
      (checkpointEpochRollout lMax testLossSeq (TrainingCheckpoint.init θ₀ lr₀) e).bestLoss ≠ ⊤ →
        (checkpointEpochRollout lMax testLossSeq (TrainingCheckpoint.init θ₀ lr₀) e).bestLoss ≤
          (lMax : WithTop ℝ)) ∧
    (∀ e : ℕ, 0 < (checkpointEpochRollout lMax testLossSeq
      (TrainingCheckpoint.init θ₀ lr₀) e).learningRate) := by
  refine ⟨fun e ↦ checkpointTestStep_bestLoss_le lMax (testLossSeq e) _, fun e ↦ ?_, fun e ↦ ?_⟩
  · induction e with
    | zero => exact fun htop ↦ False.elim (htop (TrainingCheckpoint.init_bestLoss θ₀ lr₀))
    | succ _ ih => exact checkpointTestStep_bestLoss_le_lMax lMax (testLossSeq _) ih
  · induction e with
    | zero => simpa using hlr₀
    | succ _ ih => exact checkpointTestStep_learningRate_pos lMax (testLossSeq _) ih

end CheckpointRollback

/-- Concrete `Fin 2 → ℝ` specialization of `checkpointTestStepLiteral_unreachable_rollback`. -/
theorem checkpointTestStepLiteral_unreachable_rollback_fin2 :
    let cand : TrainingCheckpoint (Fin 2) :=
      { TrainingCheckpoint.init (0 : Fin 2 → ℝ) (1 / 1000) with params := ![1, -1] }
    let lit := checkpointTestStepLiteral defaultMaxLossThreshold
      (2 * defaultMaxLossThreshold) cand
    let rep := checkpointTestStep defaultMaxLossThreshold (2 * defaultMaxLossThreshold) cand
    lit.bestLoss = ⊤ ∧ lit.bestParams = ![1, -1] ∧ lit.bestParams ≠ 0 ∧
      lit.learningRate = 1 / 1000 ∧ rep.params = 0 ∧ rep.bestParams = 0 ∧
      rep.learningRate = (1 / 1000) / 2 := by
  have hne : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num at h0
  obtain ⟨_, hbL, hbP, hbNe, hlrL, hpR, hbPR, _, hlrR⟩ :=
    checkpointTestStepLiteral_unreachable_rollback hne
  exact ⟨hbL, hbP, hbNe, hlrL, hpR, hbPR, hlrR⟩

/-! ### Multi-Step Pre-Training Adaptive `clip` and Horizon Growth -/

section AdaptiveClipAndHorizon

/-- Scalar clamping operator `max (min b c) a` in a linear order. -/
def scalarClip {α : Type*} [LinearOrder α] (a b c : α) : α := max (min b c) a
theorem scalarClip_def {α : Type*} [LinearOrder α] (a b c : α) :
    scalarClip a b c = max (min b c) a := rfl
/-- Whenever `a ≤ c`, `scalarClip a b c` lies in `[a, c]`. -/
theorem scalarClip_bounds {α : Type*} [LinearOrder α] {a : α} (b : α) {c : α} (hac : a ≤ c) :
    a ≤ scalarClip a b c ∧ scalarClip a b c ≤ c :=
  ⟨le_max_right _ _, max_le (min_le_right b c) hac⟩
@[simp] theorem scalarClip_of_mem_Icc {α : Type*} [LinearOrder α] {a b c : α} (hab : a ≤ b)
    (hbc : b ≤ c) : scalarClip a b c = b := by
  rw [scalarClip_def, min_eq_left hbc, max_eq_left hab]

/-- Clamped horizon step increment `scalarClip neMin neAlpha neMax`. -/
def adaptiveStepIncrement (neMin neAlpha neMax : ℕ) : ℕ := scalarClip neMin neAlpha neMax
theorem adaptiveStepIncrement_def (neMin neAlpha neMax : ℕ) :
    adaptiveStepIncrement neMin neAlpha neMax = scalarClip neMin neAlpha neMax := rfl
/-- Bounds `neMin ≤ adaptiveStepIncrement neMin neAlpha neMax ≤ neMax` when `neMin ≤ neMax`. -/
theorem adaptiveStepIncrement_bounds {neMin : ℕ} (neAlpha : ℕ) {neMax : ℕ}
    (hMinMax : neMin ≤ neMax) :
    neMin ≤ adaptiveStepIncrement neMin neAlpha neMax ∧
      adaptiveStepIncrement neMin neAlpha neMax ≤ neMax := scalarClip_bounds neAlpha hMinMax

/-- Multi-stage rollout horizon starting at `initN` with increments `neAlphaSeq`. -/
def multiStepHorizon (initN neMin neMax : ℕ) (neAlphaSeq : ℕ → ℕ) : ℕ → ℕ
  | 0 => initN
  | s + 1 =>
    multiStepHorizon initN neMin neMax neAlphaSeq s +
      adaptiveStepIncrement neMin (neAlphaSeq s) neMax
theorem multiStepHorizon_def (initN neMin neMax : ℕ) (neAlphaSeq : ℕ → ℕ) :
    multiStepHorizon initN neMin neMax neAlphaSeq =
      Nat.rec initN (fun s cur ↦ cur + adaptiveStepIncrement neMin (neAlphaSeq s) neMax) := by
  funext s; induction s with
  | zero => rfl
  | succ s ih => exact congrArg (· + adaptiveStepIncrement neMin (neAlphaSeq s) neMax) ih
@[simp, grind =] theorem multiStepHorizon_zero (initN neMin neMax : ℕ) (neAlphaSeq : ℕ → ℕ) :
    multiStepHorizon initN neMin neMax neAlphaSeq 0 = initN := rfl
@[simp, grind =] theorem multiStepHorizon_succ (initN neMin neMax : ℕ) (neAlphaSeq : ℕ → ℕ)
    (s : ℕ) : multiStepHorizon initN neMin neMax neAlphaSeq (s + 1) =
      multiStepHorizon initN neMin neMax neAlphaSeq s +
        adaptiveStepIncrement neMin (neAlphaSeq s) neMax := rfl

/-- Linear growth envelope `initN + s * neMin ≤ multiStepHorizon s ≤ initN + s * neMax`. -/
theorem multiStepHorizon_envelope (initN : ℕ) {neMin neMax : ℕ} (hMinMax : neMin ≤ neMax)
    (neAlphaSeq : ℕ → ℕ) (s : ℕ) :
    initN + s * neMin ≤ multiStepHorizon initN neMin neMax neAlphaSeq s ∧
      multiStepHorizon initN neMin neMax neAlphaSeq s ≤ initN + s * neMax := by
  induction s with
  | zero => simp
  | succ s ih =>
    obtain ⟨_, _⟩ := adaptiveStepIncrement_bounds (neAlphaSeq s) hMinMax
    rw [multiStepHorizon_succ, Nat.succ_mul, Nat.succ_mul]; omega

/-- Strict monotonicity of `multiStepHorizon` when `1 ≤ neMin` and `neMin ≤ neMax`. -/
theorem multiStepHorizon_strictMono (initN : ℕ) {neMin neMax : ℕ} (hPos : 1 ≤ neMin)
    (hMinMax : neMin ≤ neMax) (neAlphaSeq : ℕ → ℕ) :
    StrictMono (multiStepHorizon initN neMin neMax neAlphaSeq) :=
  strictMono_nat_of_lt_succ fun s ↦ by
    obtain ⟨_, _⟩ := adaptiveStepIncrement_bounds (neAlphaSeq s) hMinMax
    rw [multiStepHorizon_succ]; omega

/-- For `1 ≤ neMin ≤ neMax`, `multiStepHorizon` reaches `targetN` within `targetN - initN` steps. -/
theorem targetN_le_multiStepHorizon (initN targetN : ℕ) {neMin neMax : ℕ} (hPos : 1 ≤ neMin)
    (hMinMax : neMin ≤ neMax) (neAlphaSeq : ℕ → ℕ) :
    targetN ≤ multiStepHorizon initN neMin neMax neAlphaSeq (targetN - initN) := by
  have hLo := (multiStepHorizon_envelope initN hMinMax neAlphaSeq (targetN - initN)).1
  have hMul := Nat.le_mul_of_pos_right (targetN - initN) hPos; omega

/-- Per-timestep average trajectory loss `lossOfHorizon N / N` at rollout horizon `N : ℕ`. -/
def avgLossPerTimestep (lossOfHorizon : ℕ → ℝ) (N : ℕ) : ℝ := lossOfHorizon N / (N : ℝ)
theorem avgLossPerTimestep_def (lossOfHorizon : ℕ → ℝ) (N : ℕ) :
    avgLossPerTimestep lossOfHorizon N = lossOfHorizon N / (N : ℝ) := rfl
/-- Nonnegativity of `avgLossPerTimestep lossOfHorizon N` whenever `0 ≤ lossOfHorizon N`. -/
theorem avgLossPerTimestep_nonneg {lossOfHorizon : ℕ → ℝ} {N : ℕ} (hLoss : 0 ≤ lossOfHorizon N) :
    0 ≤ avgLossPerTimestep lossOfHorizon N := div_nonneg hLoss (Nat.cast_nonneg N)

/-- Acceptability of horizon increment `k` from `N` under threshold `αe` on per-timestep loss. -/
def IsAcceptableHorizonStep (lossOfHorizon : ℕ → ℝ) (αe : ℝ) (N k : ℕ) : Prop :=
  avgLossPerTimestep lossOfHorizon (N + k) < αe * avgLossPerTimestep lossOfHorizon N
@[simp, grind =] theorem isAcceptableHorizonStep_iff {lossOfHorizon : ℕ → ℝ} {αe : ℝ} {N k : ℕ} :
    IsAcceptableHorizonStep lossOfHorizon αe N k ↔
      avgLossPerTimestep lossOfHorizon (N + k) < αe * avgLossPerTimestep lossOfHorizon N := Iff.rfl

/-- Largest `k ≤ searchCap` satisfying `IsAcceptableHorizonStep lossOfHorizon αe N k`, or `0`. -/
def adaptiveAlphaStep (lossOfHorizon : ℕ → ℝ) (αe : ℝ) (searchCap N : ℕ) : ℕ :=
  @Nat.findGreatest (IsAcceptableHorizonStep lossOfHorizon αe N)
    (Classical.decPred (IsAcceptableHorizonStep lossOfHorizon αe N)) searchCap
theorem adaptiveAlphaStep_def (lossOfHorizon : ℕ → ℝ) (αe : ℝ) (searchCap N : ℕ) :
    adaptiveAlphaStep lossOfHorizon αe searchCap N =
      @Nat.findGreatest (IsAcceptableHorizonStep lossOfHorizon αe N)
        (Classical.decPred (IsAcceptableHorizonStep lossOfHorizon αe N)) searchCap := rfl

/-- Upper bound `adaptiveAlphaStep lossOfHorizon αe searchCap N ≤ searchCap`. -/
theorem adaptiveAlphaStep_le (lossOfHorizon : ℕ → ℝ) (αe : ℝ) (searchCap N : ℕ) :
    adaptiveAlphaStep lossOfHorizon αe searchCap N ≤ searchCap := by
  classical
  rw [adaptiveAlphaStep_def]; exact Nat.findGreatest_le searchCap
/-- Every acceptable step `k ≤ searchCap` is at most `adaptiveAlphaStep`. -/
theorem le_adaptiveAlphaStep_of_acceptable {lossOfHorizon : ℕ → ℝ} {αe : ℝ}
    {searchCap N k : ℕ} (hkCap : k ≤ searchCap)
    (hkAcc : IsAcceptableHorizonStep lossOfHorizon αe N k) :
    k ≤ adaptiveAlphaStep lossOfHorizon αe searchCap N := by
  classical
  rw [adaptiveAlphaStep_def]; exact Nat.le_findGreatest hkCap hkAcc
/-- If some `k ∈ [1, searchCap]` is acceptable, `adaptiveAlphaStep` is positive and acceptable. -/
theorem isAcceptableHorizonStep_adaptiveAlphaStep {lossOfHorizon : ℕ → ℝ} {αe : ℝ}
    {searchCap N : ℕ}
    (hEx : ∃ k, 1 ≤ k ∧ k ≤ searchCap ∧ IsAcceptableHorizonStep lossOfHorizon αe N k) :
    1 ≤ adaptiveAlphaStep lossOfHorizon αe searchCap N ∧
      IsAcceptableHorizonStep lossOfHorizon αe N
        (adaptiveAlphaStep lossOfHorizon αe searchCap N) := by
  classical
  obtain ⟨k, hk1, hkCap, hkAcc⟩ := hEx
  refine ⟨hk1.trans (le_adaptiveAlphaStep_of_acceptable hkCap hkAcc), ?_⟩
  rw [adaptiveAlphaStep_def]; exact Nat.findGreatest_spec hkCap hkAcc

/-- Unbounded adaptive step `sSup {k : ℕ | IsAcceptableHorizonStep lossOfHorizon αe N k}`. -/
def unboundedAdaptiveAlphaStep (lossOfHorizon : ℕ → ℝ) (αe : ℝ) (N : ℕ) : ℕ :=
  sSup {k : ℕ | IsAcceptableHorizonStep lossOfHorizon αe N k}
theorem unboundedAdaptiveAlphaStep_def (lossOfHorizon : ℕ → ℝ) (αe : ℝ) (N : ℕ) :
    unboundedAdaptiveAlphaStep lossOfHorizon αe N =
      sSup {k : ℕ | IsAcceptableHorizonStep lossOfHorizon αe N k} := rfl

/-- Under nonemptiness and `BddAbove`, `unboundedAdaptiveAlphaStep` is itself acceptable. -/
theorem unboundedAdaptiveAlphaStep_mem {lossOfHorizon : ℕ → ℝ} {αe : ℝ} {N : ℕ}
    (hEx : ∃ k, IsAcceptableHorizonStep lossOfHorizon αe N k)
    (hBdd : BddAbove {k : ℕ | IsAcceptableHorizonStep lossOfHorizon αe N k}) :
    IsAcceptableHorizonStep lossOfHorizon αe N
      (unboundedAdaptiveAlphaStep lossOfHorizon αe N) := by
  obtain ⟨k, hk⟩ := hEx; rw [unboundedAdaptiveAlphaStep_def]; exact Nat.sSup_mem ⟨k, hk⟩ hBdd

/-- Under `BddAbove`, every acceptable step `k` is at most `unboundedAdaptiveAlphaStep`. -/
theorem le_unboundedAdaptiveAlphaStep {lossOfHorizon : ℕ → ℝ} {αe : ℝ} {N k : ℕ}
    (hBdd : BddAbove {k : ℕ | IsAcceptableHorizonStep lossOfHorizon αe N k})
    (hk : IsAcceptableHorizonStep lossOfHorizon αe N k) :
    k ≤ unboundedAdaptiveAlphaStep lossOfHorizon αe N := by
  rw [unboundedAdaptiveAlphaStep_def]; exact le_csSup hBdd hk

/-- Under nonemptiness and `BddAbove`, `unboundedAdaptiveAlphaStep` is the greatest acceptable
natural number. -/
theorem isGreatest_unboundedAdaptiveAlphaStep {lossOfHorizon : ℕ → ℝ} {αe : ℝ} {N : ℕ}
    (hEx : ∃ k, IsAcceptableHorizonStep lossOfHorizon αe N k)
    (hBdd : BddAbove {k : ℕ | IsAcceptableHorizonStep lossOfHorizon αe N k}) :
    IsGreatest {k : ℕ | IsAcceptableHorizonStep lossOfHorizon αe N k}
      (unboundedAdaptiveAlphaStep lossOfHorizon αe N) :=
  ⟨unboundedAdaptiveAlphaStep_mem hEx hBdd, fun _ hk ↦ le_unboundedAdaptiveAlphaStep hBdd hk⟩

/-- When no step strictly above `searchCap` is acceptable, `unboundedAdaptiveAlphaStep` equals
`adaptiveAlphaStep lossOfHorizon αe searchCap N`. -/
theorem unboundedAdaptiveAlphaStep_eq_adaptiveAlphaStep {lossOfHorizon : ℕ → ℝ} {αe : ℝ}
    {searchCap N : ℕ}
    (hAbove : ∀ k, searchCap < k → ¬ IsAcceptableHorizonStep lossOfHorizon αe N k) :
    unboundedAdaptiveAlphaStep lossOfHorizon αe N =
      adaptiveAlphaStep lossOfHorizon αe searchCap N := by
  classical
  have hLe : ∀ k, IsAcceptableHorizonStep lossOfHorizon αe N k → k ≤ searchCap :=
    fun k hk ↦ le_of_not_gt fun hgt ↦ hAbove k hgt hk
  by_cases hEx : ∃ k, IsAcceptableHorizonStep lossOfHorizon αe N k
  · obtain ⟨k, hk⟩ := hEx
    refine le_antisymm ?_ ?_
    · rw [unboundedAdaptiveAlphaStep_def]
      exact csSup_le ⟨k, hk⟩ fun j hj ↦ le_adaptiveAlphaStep_of_acceptable (hLe j hj) hj
    · rw [adaptiveAlphaStep_def]
      exact le_unboundedAdaptiveAlphaStep ⟨searchCap, fun j hj ↦ hLe j hj⟩
        (Nat.findGreatest_spec (hLe k hk) hk)
  · have hEmpty : {k : ℕ | IsAcceptableHorizonStep lossOfHorizon αe N k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun k hk ↦ hEx ⟨k, hk⟩
    rw [unboundedAdaptiveAlphaStep_def, hEmpty, csSup_empty, bot_eq_zero,
      adaptiveAlphaStep_def, eq_comm, Nat.findGreatest_eq_zero_iff]
    exact fun k _ _ hk ↦ hEx ⟨k, hk⟩

/-- Strict decrease of per-timestep average loss from `N` to `N + neMax` with `0 ≤ lossOfHorizon N`,
`1 ≤ αe`, and `neMin ≤ neMax` makes `neMax` acceptable and saturates the upper clip bound. -/
theorem adaptiveStepIncrement_eq_neMax_of_avgLoss_lt {lossOfHorizon : ℕ → ℝ} {αe : ℝ}
    {neMin neMax N : ℕ} (hMinMax : neMin ≤ neMax) (hα : 1 ≤ αe) (hLoss : 0 ≤ lossOfHorizon N)
    (hDec : avgLossPerTimestep lossOfHorizon (N + neMax) < avgLossPerTimestep lossOfHorizon N) :
    IsAcceptableHorizonStep lossOfHorizon αe N neMax ∧
      adaptiveStepIncrement neMin (adaptiveAlphaStep lossOfHorizon αe neMax N) neMax = neMax ∧
      (BddAbove {k : ℕ | IsAcceptableHorizonStep lossOfHorizon αe N k} →
        adaptiveStepIncrement neMin (unboundedAdaptiveAlphaStep lossOfHorizon αe N) neMax =
          neMax) := by
  classical
  have hAcc : IsAcceptableHorizonStep lossOfHorizon αe N neMax :=
    hDec.trans_le (le_mul_of_one_le_left (avgLossPerTimestep_nonneg hLoss) hα)
  have hFind : adaptiveAlphaStep lossOfHorizon αe neMax N = neMax := by
    rw [adaptiveAlphaStep_def]; exact Nat.findGreatest_eq hAcc
  refine ⟨hAcc, by rw [hFind, adaptiveStepIncrement_def, scalarClip_of_mem_Icc hMinMax le_rfl],
    fun hBdd ↦ ?_⟩
  rw [adaptiveStepIncrement_def, scalarClip_def,
    min_eq_right (le_unboundedAdaptiveAlphaStep hBdd hAcc), max_eq_left hMinMax]

/-- Closed-loop multi-stage horizon schedule advancing from `cur` by `adaptiveStepIncrement neMin
(unboundedAdaptiveAlphaStep (stageLoss s) αe cur) neMax`. -/
def lossDrivenHorizon (initN neMin neMax : ℕ) (αe : ℝ) (stageLoss : ℕ → ℕ → ℝ) : ℕ → ℕ
  | 0 => initN
  | s + 1 =>
    let cur := lossDrivenHorizon initN neMin neMax αe stageLoss s
    cur + adaptiveStepIncrement neMin (unboundedAdaptiveAlphaStep (stageLoss s) αe cur) neMax
theorem lossDrivenHorizon_def (initN neMin neMax : ℕ) (αe : ℝ) (stageLoss : ℕ → ℕ → ℝ) :
    lossDrivenHorizon initN neMin neMax αe stageLoss = Nat.rec initN (fun s cur ↦
      cur + adaptiveStepIncrement neMin (unboundedAdaptiveAlphaStep (stageLoss s) αe cur) neMax) :=
  funext fun s ↦ by induction s with
  | zero => rfl
  | succ s ih => exact congrArg (fun cur ↦ cur + adaptiveStepIncrement neMin
      (unboundedAdaptiveAlphaStep (stageLoss s) αe cur) neMax) ih
@[simp, grind =] theorem lossDrivenHorizon_zero (initN neMin neMax : ℕ) (αe : ℝ)
    (stageLoss : ℕ → ℕ → ℝ) : lossDrivenHorizon initN neMin neMax αe stageLoss 0 = initN := rfl
@[simp, grind =] theorem lossDrivenHorizon_succ (initN neMin neMax : ℕ) (αe : ℝ)
    (stageLoss : ℕ → ℕ → ℝ) (s : ℕ) :
    lossDrivenHorizon initN neMin neMax αe stageLoss (s + 1) =
      lossDrivenHorizon initN neMin neMax αe stageLoss s + adaptiveStepIncrement neMin
        (unboundedAdaptiveAlphaStep (stageLoss s) αe
          (lossDrivenHorizon initN neMin neMax αe stageLoss s)) neMax := rfl

/-- Stagewise agreement between `lossDrivenHorizon` and `multiStepHorizon`. -/
theorem lossDrivenHorizon_eq_multiStepHorizon (initN neMin neMax : ℕ) (αe : ℝ)
    (stageLoss : ℕ → ℕ → ℝ) (s : ℕ) :
    lossDrivenHorizon initN neMin neMax αe stageLoss s = multiStepHorizon initN neMin neMax
      (fun t ↦ unboundedAdaptiveAlphaStep (stageLoss t) αe
        (lossDrivenHorizon initN neMin neMax αe stageLoss t)) s := by
  induction s with
  | zero => rfl
  | succ _ ih => rw [lossDrivenHorizon_succ, multiStepHorizon_succ, ih]

/-- Linear growth envelope `initN + s * neMin ≤ lossDrivenHorizon ... s ≤ initN + s * neMax`. -/
theorem lossDrivenHorizon_envelope (initN : ℕ) {neMin neMax : ℕ} (hMinMax : neMin ≤ neMax)
    (αe : ℝ) (stageLoss : ℕ → ℕ → ℝ) (s : ℕ) :
    initN + s * neMin ≤ lossDrivenHorizon initN neMin neMax αe stageLoss s ∧
      lossDrivenHorizon initN neMin neMax αe stageLoss s ≤ initN + s * neMax := by
  rw [lossDrivenHorizon_eq_multiStepHorizon]; exact multiStepHorizon_envelope initN hMinMax _ s

/-- Strict monotonicity of `lossDrivenHorizon` when `1 ≤ neMin` and `neMin ≤ neMax`. -/
theorem lossDrivenHorizon_strictMono (initN : ℕ) {neMin neMax : ℕ} (hPos : 1 ≤ neMin)
    (hMinMax : neMin ≤ neMax) (αe : ℝ) (stageLoss : ℕ → ℕ → ℝ) :
    StrictMono (lossDrivenHorizon initN neMin neMax αe stageLoss) := fun _ _ hab ↦ by
  rw [lossDrivenHorizon_eq_multiStepHorizon, lossDrivenHorizon_eq_multiStepHorizon]
  exact multiStepHorizon_strictMono initN hPos hMinMax _ hab

/-- When `1 ≤ neMin ≤ neMax`, `lossDrivenHorizon` reaches `targetN` within `targetN - initN`
stages. -/
theorem targetN_le_lossDrivenHorizon (initN targetN : ℕ) {neMin neMax : ℕ} (hPos : 1 ≤ neMin)
    (hMinMax : neMin ≤ neMax) (αe : ℝ) (stageLoss : ℕ → ℕ → ℝ) :
    targetN ≤ lossDrivenHorizon initN neMin neMax αe stageLoss (targetN - initN) := by
  rw [lossDrivenHorizon_eq_multiStepHorizon]
  exact targetN_le_multiStepHorizon initN targetN hPos hMinMax _

end AdaptiveClipAndHorizon

end Papers.arxiv_2402_16517
